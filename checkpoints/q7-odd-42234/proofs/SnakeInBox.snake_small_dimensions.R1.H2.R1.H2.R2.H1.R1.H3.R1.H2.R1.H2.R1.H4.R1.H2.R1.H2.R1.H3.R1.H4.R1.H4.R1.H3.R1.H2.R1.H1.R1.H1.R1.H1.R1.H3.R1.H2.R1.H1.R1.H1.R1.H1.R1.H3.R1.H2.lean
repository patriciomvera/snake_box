import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2458313 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3506497) (lf 286739) (lf 286739)) (node (lf 56628003282983) (lf 139652204838996) (lf 56628003282983) (lf 56628003282983)) (lf 125908377247941) (lf 128108474179749)) (node (node (lf 1187857) (lf 3211631) (lf 1187857) (lf 1187857)) (lf 3288719403) (lf 120410416455883) (lf 68726792478765)) (node (node (lf 118209782145171) (lf 16643981317) (lf 118209782145171) (lf 118209782145171)) (lf 105015777091763) (lf 5839151171) (lf 1851570)) (node (node (lf 8117414157133615939732) (lf 17046683665) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228309039) (lf 120960977551514) (lf 3162383))) (node (node (node (lf 172037) (lf 3195211) (lf 172037) (lf 172037)) (node (lf 26940786647049) (lf 136354743648356) (lf 26940786647049) (lf 26940786647049)) (lf 98530627489893313900199942) (lf 128108608413863)) (node (node (lf 5570224147) (lf 3449251) (lf 5570224147) (lf 5570224147)) (lf 16040452263) (lf 5167996997) (lf 15906676941)) (node (node (lf 119307280507029) (lf 12482723847) (lf 119307280507029) (lf 119307280507029)) (lf 136351858475160) (lf 120960776315028) (lf 25502392380)) (node (node (lf 14966579351) (lf 12482723880) (lf 14966579351) (lf 14966579351)) (lf 140200551833775) (lf 122610245099679) (lf 3277079))) (node (node (node (lf 1122313) (lf 3424599) (lf 1122313) (lf 1122313)) (lf 102815948431523) (lf 1646665) (lf 16712016101)) (node (node (lf 10182981046450943836164) (lf 3441023) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 11289668611578869858322) (lf 1695823) (lf 13503584176538449985582)) (node (node (lf 87421711769747) (lf 16643981319) (lf 87421711769747) (lf 87421711769747)) (lf 105015911276715) (lf 118761685827734) (lf 17114718399)) (node (node (lf 1335331) (lf 125356540198966) (lf 1335331) (lf 1335331)) (lf 175925887369248) (lf 6913040483) (lf 3227941))) (node (node (node (lf 918828892453732484) (lf 3391845) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315267629) (lf 128107132035269) (lf 131407546245323)) (node (node (lf 30238650343447) (lf 12482723845) (lf 30238650343447) (lf 30238650343447)) (lf 12416491669) (lf 8781650092566125297862) (lf 140203773452463)) (node (node (lf 1946378261) (lf 14227767313) (lf 1946378261) (lf 1946378261)) (lf 8389107757) (lf 1117012018962432152) (lf 3326211)) (node (node (lf 15235113123) (lf 116561655005256) (lf 15235113123) (lf 15235113123)) (lf 46734412128323) (lf 15772442819) (lf 3277107)))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 128657222615126) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8412670172895966150788) (lf 1044961022799544484)) (node (node (lf 663569) (lf 3342703) (lf 663569) (lf 663569)) (lf 3154468903) (lf 129207314784459) (lf 13429788191944845393964)) (node (node (lf 7896026202252887867526) (lf 17046683653) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 105015642841255) (lf 1744981) (lf 3080313)) (node (node (lf 4228128799) (lf 102264782405656) (lf 4228128799) (lf 4228128799)) (lf 8523341855) (lf 121510733455517) (lf 3293455))) (node (node (node (lf 1220741) (lf 3211601) (lf 1220741) (lf 1220741)) (node (lf 1333091880732491784) (lf 136354877866086) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 118211393167559) (lf 1071984270166999238)) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (lf 3288719405) (lf 7315497029) (lf 139104127590605)) (node (node (lf 7969714099905612644488) (lf 14227767303) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638576115755) (lf 1761367) (lf 16980484317)) (node (node (lf 2214846493) (lf 14630469672) (lf 2214846493) (lf 2214846493)) (lf 1144019321196298398) (lf 140202699579551) (lf 3473689))) (node (node (node (lf 900799099506311300) (lf 3359067) (lf 900799099506311300) (lf 900799099506311300)) (lf 129204361715875) (lf 44535120437257) (lf 1117020816129425608)) (node (node (lf 117108257235091) (lf 1105925) (lf 117108257235091) (lf 117108257235091)) (lf 1466515) (lf 5302214727) (lf 16040943823)) (node (node (lf 120407060603027) (lf 17046683655) (lf 120407060603027) (lf 120407060603027)) (lf 7010609527555859234970) (lf 136903762043093) (lf 17114833145)) (node (node (lf 2886000675) (lf 138550679928886) (lf 2886000675) (lf 2886000675)) (lf 5033746499) (lf 7181492323) (lf 3457321))) (node (node (node (lf 647199) (lf 3359079) (lf 647199) (lf 647199)) (lf 90673421238059478307651620) (lf 8560262142083443769540) (lf 131407411962027)) (node (node (lf 47832447049751) (lf 14227767301) (lf 47832447049751) (lf 47832447049751)) (lf 101167016476820) (lf 5436448841) (lf 1958097)) (node (node (lf 4093878293) (lf 14630469649) (lf 4093878293) (lf 4093878293)) (lf 12685107357) (lf 190221619183690) (lf 3482023)) (node (node (lf 55528357404707) (lf 126457259802696) (lf 55528357404707) (lf 55528357404707)) (lf 55531042054213) (lf 59930162520133) (lf 3473719)))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 125358956118106) (lf 127005875298467) (lf 127005875298467)) (lf 56629748359235) (lf 1612349146651181126)) (node (node (lf 1712273) (lf 3424627) (lf 1712273) (lf 1712273)) (lf 11879702699) (lf 129207314768067) (lf 15906726093)) (node (node (lf 18143619768341) (lf 1105937) (lf 18143619768341) (lf 18143619768341)) (lf 855785096552530070) (lf 1531270608053633044) (lf 16712016089)) (node (node (lf 10805829787) (lf 119856968712216) (lf 10805829787) (lf 10805829787)) (lf 69823216705583) (lf 139103053717661) (lf 3178773))) (node (node (node (lf 73735) (lf 3375445) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 138554169589866) (lf 58827831877675) (lf 58827831877675)) (lf 127007486173379) (lf 1071984270166769830)) (node (node (lf 12013756563) (lf 3416479) (lf 12013756563) (lf 12013756563)) (lf 11879702701) (lf 15906480331) (lf 69826438324327)) (node (node (lf 7969822190145161560200) (lf 14630469639) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11584834534455804051498) (lf 1540278906820018198) (lf 2089087)) (node (node (lf 2214830105) (lf 16643981352) (lf 2214830105) (lf 2214830105)) (lf 4228358177) (lf 1144036915530023070) (lf 3195163))) (node (node (node (lf 630813) (lf 3318163) (lf 630813) (lf 630813)) (lf 1053937981860438178) (lf 1477224663142137864) (lf 61030211084331)) (node (node (lf 10537345173) (lf 1089553) (lf 10537345173) (lf 10537345173)) (lf 12550824099) (lf 14027448519) (lf 16040911023)) (node (node (lf 120409073901723) (lf 327697) (lf 120409073901723) (lf 120409073901723)) (lf 846779546229620890) (lf 136903762043033) (lf 17047716088)) (node (node (lf 11208532131) (lf 117660227125306) (lf 11208532131) (lf 11208532131)) (lf 15235326147) (lf 7181459491) (lf 3260715))) (node (node (node (lf 1695889) (lf 3506535) (lf 1695889) (lf 1695889)) (lf 15906218155) (lf 8560262142083443769480) (lf 1071986469458493610)) (node (node (lf 87421443301523) (lf 14630469637) (lf 87421443301523) (lf 87421443301523)) (lf 34638307680295) (lf 14027448521) (lf 1908945)) (node (node (lf 12684861595) (lf 15435874321) (lf 12684861595) (lf 12684861595)) (lf 16980091053) (lf 1558295504352788506) (lf 3178761)) (node (node (lf 125905692565667) (lf 139651399532616) (lf 125905692565667) (lf 125905692565667)) (lf 117111478853827) (lf 1603336999258325028) (lf 3391803)))) (node (node (node (node (lf 1597603) (lf 3424585) (lf 1597603) (lf 1597603)) (node (lf 1035927981061849222) (lf 138553095848026) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 47834057990211) (lf 13208364209366475784230)) (node (node (lf 3422724115) (lf 3252619) (lf 3422724115) (lf 3422724115)) (lf 11745452199) (lf 1053962173263995074) (lf 130307900350637)) (node (node (lf 1261021641035644936) (lf 327687) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12416639129) (lf 119311307415701) (lf 136904768684216)) (node (node (lf 10671579287) (lf 136349643374616) (lf 10671579287) (lf 10671579287)) (lf 105015911309471) (lf 1135028616763637916) (lf 3326229))) (node (node (node (lf 1122439) (lf 3490133) (lf 1122439) (lf 1122439)) (node (lf 10994736874783114616866) (lf 139654889193596) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8486430125394151096454) (lf 128108608659657)) (node (node (lf 46730922074131) (lf 3539325) (lf 46730922074131) (lf 46730922074131)) (lf 3691405347) (lf 14832738501) (lf 69826438324271)) (node (node (lf 50031738740763) (lf 15435874311) (lf 50031738740763) (lf 50031738740763)) (lf 11584834533905444192282) (lf 122610110881943) (lf 210015244632126)) (node (node (lf 88521357631641) (lf 109963377180726) (lf 88521357631641) (lf 88521357631641)) (lf 175926021685296) (lf 23622975520) (lf 3522845))) (node (node (node (lf 1679505) (lf 3490145) (lf 1679505) (lf 1679505)) (lf 3288703019) (lf 110514274869385) (lf 13355938164705535475786)) (node (node (lf 7822122132367603810436) (lf 327685) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12685041813) (lf 16040714443) (lf 131407411994831)) (node (node (lf 981886983952629915) (lf 12482723857) (lf 981886983952629915) (lf 981886983952629915)) (lf 4094124061) (lf 136903761928345) (lf 3219847)) (node (node (lf 11476983971) (lf 128655343566906) (lf 11476983971) (lf 11476983971)) (lf 1017924579749298371) (lf 15369789603) (lf 3211569))) (node (node (node (lf 1433759) (lf 3457387) (lf 1433759) (lf 1433759)) (lf 15906218149) (lf 58829979639883) (lf 68726792478821)) (node (node (lf 118208171548823) (lf 15435874309) (lf 118208171548823) (lf 118208171548823)) (lf 1396149973036711974) (lf 6107603027) (lf 811059)) (node (node (lf 14832378013) (lf 16643981329) (lf 14832378013) (lf 14832378013)) (lf 4228341815) (lf 122610245001371) (lf 3244301)) (node (node (lf 1368103) (lf 126458065109076) (lf 1368103) (lf 1368103)) (lf 125908377182403) (lf 128108474425509) (lf 3350935))))) (node (node (node (node (node (lf 548883) (lf 3522881) (lf 548883) (lf 548883)) (node (lf 56628540153895) (lf 119861129461846) (lf 56628540153895) (lf 56628540153895)) (lf 7822338331541218279556) (lf 130307497435301)) (node (node (lf 139273) (lf 3244399) (lf 139273) (lf 139273)) (lf 3288719399) (lf 129206509478091) (lf 68726792429645)) (node (node (lf 118209782210711) (lf 16644087928) (lf 118209782210711) (lf 118209782210711)) (lf 105015777091751) (lf 5839151123) (lf 2039929)) (node (node (lf 1302559) (lf 17046839422) (lf 1302559) (lf 1302559)) (lf 4228309023) (lf 122060489179290) (lf 3211535))) (node (node (node (lf 303109) (lf 3244363) (lf 303109) (lf 303109)) (node (lf 1333091880732508196) (lf 138553766936676) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 98531217785703672605851654) (lf 131407143526599)) (node (node (lf 3422773267) (lf 3473785) (lf 3422773267) (lf 3422773267)) (lf 16040583343) (lf 7315497035) (lf 15906676909)) (node (node (lf 119309428007063) (lf 12483354682) (lf 119309428007063) (lf 119309428007063)) (lf 1531963) (lf 118761551593620) (lf 208915598770236)) (node (node (lf 14966841503) (lf 13422362664) (lf 14966841503) (lf 14966841503)) (lf 140200551833759) (lf 140202699612367) (lf 3375385))) (node (node (node (lf 40134926082057) (lf 3473751) (lf 40134926082057) (lf 40134926082057)) (lf 129204227498147) (lf 44535120453701) (lf 15638241481)) (node (node (lf 10182981046451145187332) (lf 3473791) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 1499315) (lf 5436465227) (lf 13503584176538181550126)) (node (node (lf 102815008792731) (lf 16644104312) (lf 102815008792731) (lf 102815008792731)) (lf 105015911276699) (lf 999917878962077846) (lf 17114587327)) (node (node (lf 2617548835) (lf 126456051843126) (lf 2617548835) (lf 2617548835)) (lf 1597507) (lf 7181475939) (lf 3227943))) (node (node (node (lf 253969) (lf 3424613) (lf 253969) (lf 253969)) (lf 4094009381) (lf 114912455598217) (lf 130307900334283)) (node (node (lf 47830836387863) (lf 12483338298) (lf 47830836387863) (lf 47830836387863)) (lf 12684927125) (lf 1712209) (lf 9372022478413690945710)) (node (node (lf 4093878299) (lf 14228267092) (lf 4093878299) (lf 4093878299)) (lf 8389107741) (lf 1117012018828214424) (lf 3350935)) (node (node (lf 8338730055520019054755) (lf 117661166649416) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 55531042021443) (lf 15772442787) (lf 3359031)))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 136353804124246) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8412670172896167501956) (lf 1062975421309026468)) (node (node (lf 1187977) (lf 3482023) (lf 1187977) (lf 1187977)) (lf 4228243495) (lf 120410416439491) (lf 13429788191944442740780)) (node (node (lf 7896026205551489900678) (lf 17046741118) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 105015642841239) (lf 46734814781461) (lf 3080313)) (node (node (lf 2080595991) (lf 109961363914776) (lf 2080595991) (lf 2080595991)) (lf 34638576148527) (lf 139103053766861) (lf 3326223))) (node (node (node (lf 1351813) (lf 3244369) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 138553901154406) (lf 1400875) (lf 1400875)) (lf 127007486189767) (lf 1071984270166999206)) (node (node (lf 12013707411) (lf 3219847) (lf 12013707411) (lf 12013707411)) (lf 3288719401) (lf 14027432139) (lf 139104127590573)) (node (node (lf 7969822190145161576596) (lf 14228185172) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638576115739) (lf 47834326425623) (lf 16980484285)) (node (node (lf 2214846489) (lf 15301640232) (lf 2214846489) (lf 2214846489)) (lf 1144019321196232862) (lf 1144036915530088654) (lf 3490073))) (node (node (node (lf 237585) (lf 3391835) (lf 237585) (lf 237585)) (lf 129205167055019) (lf 1477224663142154308) (lf 1925227)) (node (node (lf 10537312403) (lf 1089543) (lf 10537312403) (lf 10537312403)) (lf 12550856883) (lf 7449731147) (lf 16040943791)) (node (node (lf 120409073885339) (lf 17046757502) (lf 120409073885339) (lf 120409073885339)) (lf 855787295844221098) (lf 119311441764505) (lf 2089213)) (node (node (lf 3422871587) (lf 139650191573046) (lf 3422871587) (lf 3422871587)) (lf 6644392003) (lf 6913024067) (lf 3522857))) (node (node (node (lf 9961593105864873607174) (lf 3408231) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879686315) (lf 7969930299079227113608) (lf 129207851638955)) (node (node (lf 84022336846697872777953286) (lf 14228168788) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103366039732372) (lf 12396576851988690042896) (lf 1941737)) (node (node (lf 10478020867438799962132) (lf 14630920282) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 16980091067) (lf 190221619183642) (lf 3514795)) (node (node (lf 55528357437477) (lf 128656283091016) (lf 55528357437477) (lf 55528357437477)) (lf 55531042086981) (lf 59930162274341) (lf 3506487)))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 126458467762266) (lf 127005875364007) (lf 127005875364007)) (lf 47834058006599) (lf 1612349146651181094)) (node (node (lf 1204243) (lf 3473779) (lf 1204243) (lf 1204243)) (lf 11879702695) (lf 981897982156300482) (lf 15906726061)) (node (node (lf 18143619768329) (lf 1187975) (lf 18143619768329) (lf 18143619768329)) (lf 828762948696850582) (lf 186922681532436) (lf 16712016057)) (node (node (lf 10805829783) (lf 125354526933016) (lf 10805829783) (lf 10805829783)) (lf 69823216705567) (lf 1135028616763703500) (lf 3195157))) (node (node (node (lf 188423) (lf 3391829) (lf 188423) (lf 188423)) (node (lf 58827831894059) (lf 139653681234026) (lf 58827831894059) (lf 58827831894059)) (lf 127008023044291) (lf 1071983720075411622)) (node (node (lf 801725406134829203) (lf 3441021) (lf 801725406134829203) (lf 801725406134829203)) (lf 97318457409680) (lf 14027432133) (lf 61030076833871)) (node (node (lf 1269787) (lf 14630838362) (lf 1269787) (lf 1269787)) (lf 11584834534455804051482) (lf 188022327394326) (lf 25636626542)) (node (node (lf 2214830105) (lf 16912449576) (lf 2214830105) (lf 2214830105)) (lf 4228259873) (lf 1144036915261587614) (lf 3244315))) (node (node (node (lf 9887797121271134814212) (lf 3375457) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1053944578930204834) (lf 114912455614661) (lf 59930565173323)) (node (node (lf 117108525703317) (lf 1187973) (lf 117108525703317) (lf 117108525703317)) (lf 12550824083) (lf 14966989007) (lf 17114718415)) (node (node (lf 120409073868947) (lf 1187880) (lf 120409073868947) (lf 120409073868947)) (lf 855786745484361882) (lf 136903762026697) (lf 3162371)) (node (node (lf 11476967587) (lf 119859250413626) (lf 11476967587) (lf 11476967587)) (lf 13624729795) (lf 15504023779) (lf 3309867))) (node (node (node (lf 1302663) (lf 3539303) (lf 1302663) (lf 1302663)) (lf 11879686309) (lf 8560262142083443753096) (lf 1062978719843958954)) (node (node (lf 100615582834835) (lf 14630821978) (lf 100615582834835) (lf 100615582834835)) (lf 34638307680279) (lf 14027432137) (lf 1908913)) (node (node (lf 14832345243) (lf 15436226662) (lf 14832345243) (lf 14832345243)) (lf 16980091037) (lf 122610379350219) (lf 3227913)) (node (node (lf 15369281699) (lf 117661971955796) (lf 15369281699) (lf 15369281699)) (lf 125907571876035) (lf 1603340847750348836) (lf 3440955)))) (node (node (node (node (lf 873787397950718084) (lf 3457353) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663461) (lf 139652607492186) (lf 26940786663461) (lf 26940786663461)) (lf 56630151012419) (lf 128108608643271)) (node (node (lf 5570207763) (lf 3375481) (lf 5570207763) (lf 5570207763)) (lf 12819226795) (lf 1053962173398212802) (lf 139104127639757)) (node (node (lf 1261025489527685128) (lf 1105960) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 16711622839) (lf 121510330671253) (lf 2072701)) (node (node (lf 12819095707) (lf 138548666662936) (lf 12819095707) (lf 12819095707)) (lf 140200551866551) (lf 1135028616360984732) (lf 3162391))) (node (node (node (lf 1237127) (lf 3539285) (lf 1237127) (lf 1237127)) (lf 96218878664867) (lf 8486466154191170060422) (lf 16712016103)) (node (node (lf 46731190509587) (lf 3359103) (lf 46731190509587) (lf 46731190509587)) (lf 3691405331) (lf 15906480325) (lf 69826438291535)) (node (node (lf 50031738707987) (lf 15436144742) (lf 50031738707987) (lf 50031738707987)) (lf 105016045559979) (lf 122609976533143) (lf 210015244632126)) (node (node (lf 88521290514576) (lf 116560447045686) (lf 88521290514576) (lf 88521290514576)) (lf 175926021685280) (lf 23622975520) (lf 3522851))) (node (node (node (lf 1417373) (lf 3514795) (lf 1417373) (lf 1417373)) (lf 7315234859) (lf 119311039013063) (lf 13355938164705535475754)) (node (node (lf 1237015) (lf 1089576) (lf 1237015) (lf 1237015)) (lf 12013838485) (lf 14966972615) (lf 140203773485263)) (node (node (lf 981886983818403986) (lf 12483436602) (lf 981886983818403986) (lf 981886983818403986)) (lf 8389107771) (lf 1117012018962530504) (lf 3227907)) (node (node (lf 12013854883) (lf 136351925076026) (lf 12013854883) (lf 12013854883)) (lf 1613893) (lf 15772475619) (lf 3244337))) (node (node (node (lf 1695903) (lf 3178861) (lf 1695903) (lf 1695903)) (lf 15906349229) (lf 58829979607107) (lf 59930565189709)) (node (node (lf 118209782161559) (lf 15436128358) (lf 118209782161559) (lf 118209782161559)) (lf 1396149973036711958) (lf 5704933443) (lf 679987)) (node (node (lf 12684861589) (lf 16644186232) (lf 12684861589) (lf 12684861589)) (lf 4228341807) (lf 122060556427466) (lf 3260685)) (node (node (lf 30239321546787) (lf 128657088397396) (lf 30239321546787) (lf 30239321546787)) (lf 117111747322053) (lf 130307497681093) (lf 3375425))))) (node (node (node (node (node (lf 548899) (lf 3547567) (lf 548899) (lf 548899)) (node (lf 56628540137507) (lf 125358687682646) (lf 56628540137507) (lf 56628540137507)) (lf 8412634141899923931268) (lf 1062977070778040516)) (node (node (lf 270353) (lf 3285391) (lf 270353) (lf 270353)) (lf 4228259887) (lf 120410282221763) (lf 68726792429613)) (node (node (lf 6715326495144419672198) (lf 16912449541) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015777091735) (lf 6107586627) (lf 3080313)) (node (node (lf 2214846491) (lf 10200875032) (lf 2214846491) (lf 2214846491)) (lf 8523341879) (lf 121510733455565) (lf 3244303))) (node (node (node (lf 565253) (lf 3342667) (lf 565253) (lf 565253)) (node (lf 1333088032240467976) (lf 139653278580836) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 118210990497987) (lf 131407143526567)) (node (node (lf 82814444134824463330082835) (lf 3506553) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8781505959783715651750) (lf 5436448837) (lf 16980484301)) (node (node (lf 119309428007061) (lf 13422362631) (lf 119309428007061) (lf 119309428007061)) (lf 33539064487979) (lf 120960574849172) (lf 208915598770236)) (node (node (lf 8191210140627843104918) (lf 14227767336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 860289795624386718) (lf 140202699612319) (lf 3408153))) (node (node (node (lf 79791760533807327459983364) (lf 3490135) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129205167038635) (lf 40136939708425) (lf 136904835899593)) (node (node (lf 86321931657363) (lf 3506559) (lf 86321931657363) (lf 86321931657363)) (lf 1532083) (lf 5436465223) (lf 16040943847)) (node (node (lf 120407194837147) (lf 16912449543) (lf 120407194837147) (lf 120407194837147)) (lf 105015911211163) (lf 122060220711062) (lf 140203773386943)) (node (node (lf 2885984291) (lf 128655075131446) (lf 2885984291) (lf 2885984291)) (lf 4765294659) (lf 6778806339) (lf 3408169))) (node (node (node (lf 385041) (lf 3457381) (lf 385041) (lf 385041)) (lf 7315234853) (lf 128107668906181) (lf 130307900334251)) (node (node (lf 47832447000599) (lf 13422362629) (lf 47832447000599) (lf 47832447000599)) (lf 103366442500260) (lf 5436465229) (lf 1958125)) (node (node (lf 2214830101) (lf 14362001425) (lf 2214830101) (lf 2214830101)) (lf 11658900734477227884572) (lf 1794139) (lf 3416479)) (node (node (lf 1351717) (lf 119860189937736) (lf 1351717) (lf 1351717)) (lf 46734412161093) (lf 8634112179769926238370) (lf 3408183)))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 1597573) (lf 1597573)) (node (lf 100617059360931) (lf 138552827412566) (lf 100617059360931) (lf 100617059360931)) (lf 1630279) (lf 1062977070777794724)) (node (node (lf 1319057) (lf 3359091) (lf 1319057) (lf 1319057)) (lf 7449468967) (lf 129206509461699) (lf 15906726117)) (node (node (lf 7896026205551422750854) (lf 139271) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015642742935) (lf 186922681647172) (lf 3080313)) (node (node (lf 4228112411) (lf 116558433779736) (lf 4228112411) (lf 4228112411)) (lf 34638576148511) (lf 139103053766813) (lf 3424531))) (node (node (node (lf 1613957) (lf 3260753) (lf 1613957) (lf 1613957)) (node (lf 32438747504683) (lf 139653412798566) (lf 32438747504683) (lf 32438747504683)) (lf 127008023060679) (lf 8781695141208057757862)) (node (node (lf 10403111059) (lf 3375485) (lf 10403111059) (lf 10403111059)) (lf 3288703017) (lf 13758980293) (lf 9298226494919463764140)) (node (node (lf 7969822186296669536392) (lf 14362001415) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638576050203) (lf 188022327492678) (lf 16980353213)) (node (node (lf 2214846489) (lf 15435874344) (lf 2214846489) (lf 2214846489)) (lf 1144019320927797406) (lf 1004422578034032798) (lf 3522841))) (node (node (node (lf 368657) (lf 3440987) (lf 368657) (lf 368657)) (lf 129205167022243) (lf 1477220814650114056) (lf 61030211084387)) (node (node (lf 117108525670547) (lf 139269) (lf 117108525670547) (lf 117108525670547)) (lf 12282388643) (lf 7449731143) (lf 17114718439)) (node (node (lf 102815008776339) (lf 10200743953) (lf 102815008776339) (lf 102815008776339)) (lf 855787295844221082) (lf 136903762043081) (lf 2089209)) (node (node (lf 3422904355) (lf 109963645616186) (lf 3422904355) (lf 3422904355)) (lf 13356277955) (lf 6913024035) (lf 3162411))) (node (node (node (lf 1302673) (lf 3424615) (lf 1302673) (lf 1302673)) (lf 11611234469) (lf 8560226109437932765320) (lf 1071986469458690250)) (node (node (lf 84023517438318590189256710) (lf 14362001413) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 103366442385556) (lf 114912858317001) (lf 1941713)) (node (node (lf 10805813403) (lf 15301640209) (lf 10805813403) (lf 10805813403)) (lf 139100906021037) (lf 190221619118106) (lf 3547567)) (node (node (lf 10773096719422698307588) (lf 136352864600136) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 97926090784102505085681668) (lf 1603340847750594628) (lf 3522871)))) (node (node (node (node (lf 1335443) (lf 3342663) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 128657491050586) (lf 819750800901554310) (lf 819750800901554310)) (lf 56630151028807) (lf 1612345298024710182)) (node (node (lf 1543675923) (lf 3506547) (lf 1543675923) (lf 1543675923)) (lf 12819243183) (lf 1053955576194228418) (lf 139104127639781)) (node (node (lf 10330320810210796666888) (lf 10200743943) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 855785096552431766) (lf 121510599237829) (lf 16711884985)) (node (node (lf 12819112095) (lf 126454038577176) (lf 12819112095) (lf 12819112095)) (lf 69823216672799) (lf 995415378645057692) (lf 3227925))) (node (node (node (lf 319495) (lf 3424597) (lf 319495) (lf 319495)) (node (lf 58827831861283) (lf 138555109113976) (lf 58827831861283) (lf 58827831861283)) (lf 127008023109831) (lf 15638257893)) (node (node (lf 1220629) (lf 3473789) (lf 1220629) (lf 1220629)) (lf 1466419) (lf 14832771277) (lf 61030076833839)) (node (node (lf 32437673631771) (lf 15301640199) (lf 32437673631771) (lf 32437673631771)) (lf 11584834534455803985946) (lf 1540278906820018198) (lf 210015244632126)) (node (node (lf 270365) (lf 17046683688) (lf 270365) (lf 270365)) (lf 4094042145) (lf 2883664) (lf 3277083))) (node (node (node (lf 1286289) (lf 3408225) (lf 1286289) (lf 1286289)) (lf 1053944579064422562) (lf 119310502125765) (lf 59930564976683)) (node (node (lf 14295441557) (lf 10200743941) (lf 14295441557) (lf 14295441557)) (lf 12685090995) (lf 13893198023) (lf 17114718383)) (node (node (lf 837756402579759250) (lf 12214255633) (lf 837756402579759250) (lf 837756402579759250)) (lf 1548349) (lf 119311307448473) (lf 3187075)) (node (node (lf 12013838499) (lf 125356808634426) (lf 12013838499) (lf 12013838499)) (lf 15235342531) (lf 15772459235) (lf 3440941))) (node (node (node (lf 1433735) (lf 3359083) (lf 1433735) (lf 1433735)) (lf 12685025453) (lf 1663051) (lf 1071985919098699946)) (node (node (lf 118207768879251) (lf 15301640197) (lf 118207768879251) (lf 118207768879251)) (lf 30239992635415) (lf 941365585509941392) (lf 1071986469257216176)) (node (node (lf 10805813397) (lf 15704342545) (lf 10805813397) (lf 10805813397)) (lf 1135011022429847708) (lf 122610379350171) (lf 3178765)) (node (node (lf 15369347237) (lf 119860995244116) (lf 15369347237) (lf 15369347237)) (lf 117111747289283) (lf 130307766132963) (lf 3522875)))) (node (node (node (node (lf 1089541) (lf 3539273) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 126459138850916) (lf 22542605918217) (lf 22542605918217)) (lf 56630687883331) (lf 128108608643239)) (node (node (lf 1812127763) (lf 3408249) (lf 1812127763) (lf 1812127763)) (lf 16040452267) (lf 1679437) (lf 139104127639725)) (node (node (lf 1261025489527668744) (lf 12214255623) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 136901614297241) (lf 120960776315076) (lf 25502392428)) (node (node (lf 14966579355) (lf 139648178307096) (lf 14966579355) (lf 14966579355)) (lf 140200551866543) (lf 122610245099727) (lf 3211543))) (node (node (node (lf 1368199) (lf 3359063) (lf 1368199) (lf 1368199)) (lf 102816082665643) (lf 8486466157489772093574) (lf 15638257865)) (node (node (lf 46731190542357) (lf 3383707) (lf 46731190542357) (lf 46731190542357)) (lf 3959840803) (lf 15906611405) (lf 69826438291503)) (node (node (lf 10404224882845128286226) (lf 15704342535) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105016045559963) (lf 122060287959238) (lf 210015244632126)) (node (node (lf 88521290481808) (lf 117659958689846) (lf 88521290481808) (lf 88521290481808)) (lf 1441185969645944864) (lf 23622975520) (lf 3178789))) (node (node (node (lf 1679517) (lf 3539297) (lf 1679517) (lf 1679517)) (lf 3288703013) (lf 128107668906183) (lf 13355929156955920744490)) (node (node (lf 30238247673875) (lf 12214255621) (lf 30238247673875) (lf 30238247673875)) (lf 12685090981) (lf 16040714439) (lf 140203773485231)) (node (node (lf 1286173) (lf 13422362641) (lf 1286173) (lf 1286173)) (lf 68723570860077) (lf 977398781112287384) (lf 3252619)) (node (node (lf 15235080355) (lf 138550948364346) (lf 15235080355) (lf 15235080355)) (lf 46734143692867) (lf 15504007363) (lf 3309873))) (node (node (node (lf 1695919) (lf 3309933) (lf 1695919) (lf 1695919)) (lf 8707709976289488486564) (lf 12175256455500821782594) (lf 59930565189677)) (node (node (lf 100615985488019) (lf 15704342533) (lf 100615985488019) (lf 100615985488019)) (lf 1396146124410372118) (lf 5704933395) (lf 203416228479026)) (node (node (lf 14832345237) (lf 16912449553) (lf 14832345237) (lf 14832345237)) (lf 4228341791) (lf 122060556427418) (lf 3293453)) (node (node (lf 56627600613411) (lf 136353669906516) (lf 56627600613411) (lf 56627600613411)) (lf 125907840344261) (lf 125909316706469) (lf 3408193))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178821) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540203047) (lf 126458199326806) (lf 56628540203047) (lf 56628540203047)) (lf 8412670170696942895236) (lf 1062977070778040484)) (node (node (lf 401425) (lf 3309935) (lf 401425) (lf 401425)) (lf 7449485359) (lf 129206375243971) (lf 13429720636300764741676)) (node (node (lf 7895918115861830975622) (lf 16912523388) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101717107859607) (lf 6107586579) (lf 3080313)) (node (node (lf 2214846487) (lf 100065759117336) (lf 2214846487) (lf 2214846487)) (lf 8523341871) (lf 139103053766869) (lf 3260687))) (node (node (node (lf 1122437) (lf 3178833) (lf 1122437) (lf 1122437)) (node (lf 1333091880732508168) (lf 128658296356966) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 127007083520195) (lf 131407143297191)) (node (node (lf 10134659219) (lf 3539321) (lf 10134659219) (lf 10134659219)) (lf 1450033) (lf 7315529805) (lf 16980484269)) (node (node (lf 6789122479188201341064) (lf 13422878792) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33539064487963) (lf 990910679573102740) (lf 208915598770236)) (node (node (lf 1318945) (lf 14362001448) (lf 1318945) (lf 1318945)) (lf 1144019321196298414) (lf 140202699579599) (lf 3424537))) (node (node (node (lf 684626317392527492) (lf 3539287) (lf 684626317392527492) (lf 684626317392527492)) (lf 102816082649251) (lf 44535120453641) (lf 16712016073)) (node (node (lf 10268876947) (lf 3539327) (lf 10268876947) (lf 10268876947)) (lf 1466531) (lf 7449747535) (lf 17114718443)) (node (node (lf 102814874558611) (lf 16912539772) (lf 102814874558611) (lf 102814874558611)) (lf 102816351084699) (lf 119311441764553) (lf 140203706269886)) (node (node (lf 3422855203) (lf 136351656640566) (lf 3422855203) (lf 3422855203)) (lf 5033730115) (lf 6778806307) (lf 3424553))) (node (node (node (lf 647185) (lf 3506533) (lf 647185) (lf 647185)) (lf 7315365933) (lf 128106595131529) (lf 131407411962059)) (node (node (lf 47832446984211) (lf 13422862408) (lf 47832446984211) (lf 47832446984211)) (lf 103366442500244) (lf 5436465225) (lf 1958121)) (node (node (lf 4093911069) (lf 14362484822) (lf 4093911069) (lf 4093911069)) (lf 12685107373) (lf 50033349713947) (lf 3449251)) (node (node (lf 55528088969251) (lf 125357748158536) (lf 55528088969251) (lf 55528088969251)) (lf 55530505183301) (lf 1876069) (lf 3424567)))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 1204359) (lf 1204359)) (node (lf 127005338427555) (lf 139652339056726) (lf 127005338427555) (lf 127005338427555)) (lf 47833655337027) (lf 1892455)) (node (node (lf 1450129) (lf 3391859) (lf 1450129) (lf 1450129)) (lf 7449600047) (lf 129207314800843) (lf 16980484331)) (node (node (lf 1253401) (lf 1187847) (lf 1253401) (lf 1253401)) (lf 855785096552530086) (lf 186922681647124) (lf 3080313)) (node (node (lf 4228112407) (lf 117657945423896) (lf 4228112407) (lf 4228112407)) (lf 69823216705591) (lf 139103053717709) (lf 3490067))) (node (node (node (lf 1105927) (lf 3342673) (lf 1105927) (lf 1105927)) (node (lf 58827026571307) (lf 136355146301546) (lf 58827026571307) (lf 58827026571307)) (lf 118211393151171) (lf 1044962122311188646)) (node (node (lf 12013723795) (lf 3391869) (lf 12013723795) (lf 12013723795)) (lf 11215841098488869093392) (lf 14832738507) (lf 1957999)) (node (node (lf 7969822190145161576584) (lf 14362402902) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 94902964506261946789871642) (lf 188022327492630) (lf 139104060407996)) (node (node (lf 270367) (lf 15704342568) (lf 270367) (lf 270367)) (lf 4228358193) (lf 1144036915530088606) (lf 3162395))) (node (node (node (lf 630801) (lf 3490139) (lf 630801) (lf 630801)) (lf 837765199746654370) (lf 1477224663142154248) (lf 61030211084363)) (node (node (lf 14295408787) (lf 1187845) (lf 14295408787) (lf 14295408787)) (lf 12282388627) (lf 14027448523) (lf 16040911055)) (node (node (lf 120407194820755) (lf 10201735192) (lf 120407194820755) (lf 120407194820755)) (lf 855787295844155546) (lf 119311441666201) (lf 2072825)) (node (node (lf 87650737709102135901454371) (lf 116560715481146) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 13624713411) (lf 7181459523) (lf 3244331))) (node (node (node (lf 1433745) (lf 3457383) (lf 1433745) (lf 1433745)) (lf 12684992683) (lf 8560262138234951729288) (lf 1071986469458690218)) (node (node (lf 84023517546408279781031942) (lf 14362386518) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1499191) (lf 14027448525) (lf 1941681)) (node (node (lf 10537361557) (lf 15302008932) (lf 10537361557) (lf 10537361557)) (lf 139100906021021) (lf 1558295504352788506) (lf 3383707)) (node (node (lf 11611185315) (lf 138551887888456) (lf 11611185315) (lf 11611185315)) (lf 97926681079912863791333380) (lf 1603340847750594596) (lf 3359035)))) (node (node (node (node (lf 1597587) (lf 3375433) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 136354072559706) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 56630687899719) (lf 1612349146650951718)) (node (node (lf 1812111379) (lf 3539315) (lf 1812111379) (lf 1812111379)) (lf 16040468655) (lf 1053962173398221003) (lf 130307900350669)) (node (node (lf 1261025489527685140) (lf 10201653272) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 855784546461073558) (lf 121510599237781) (lf 136904835801273)) (node (node (lf 14966595743) (lf 128653061865496) (lf 14966595743) (lf 14966595743)) (lf 105015911309487) (lf 1135028616763703452) (lf 3277077))) (node (node (node (lf 581639) (lf 3473749) (lf 581639) (lf 581639)) (node (lf 10994520702001000833058) (lf 139654620758136) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 7896134315035445444742) (lf 136904835916005)) (node (node (lf 15944596496403) (lf 3506557) (lf 15944596496403) (lf 15944596496403)) (lf 3959873587) (lf 15906513101) (lf 69826438324303)) (node (node (lf 50031738724379) (lf 15301927012) (lf 50031738724379) (lf 50031738724379)) (lf 11584825526706189451290) (lf 122610110881991) (lf 25636626494)) (node (node (lf 270361) (lf 102266795671606) (lf 270361) (lf 270361)) (lf 1441185969645944864) (lf 2883616) (lf 3490077))) (node (node (node (lf 1417361) (lf 3440993) (lf 1417361) (lf 1417361)) (lf 1417261) (lf 128106595147973) (lf 61030076801099)) (node (node (lf 14295474325) (lf 10201636888) (lf 14295474325) (lf 14295474325)) (lf 12416606373) (lf 14966972619) (lf 140203773485287)) (node (node (lf 981871590655615122) (lf 12215001142) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094124077) (lf 136903762026649) (lf 3195139)) (node (node (lf 15235063971) (lf 126456320278586) (lf 15235063971) (lf 15235063971)) (lf 15235375299) (lf 15369789635) (lf 3457325))) (node (node (node (lf 1695879) (lf 3391851) (lf 1695879) (lf 1695879)) (lf 12684992677) (lf 58829979623499) (lf 1941613)) (node (node (lf 100615985504407) (lf 15301910628) (lf 100615985504407) (lf 100615985504407)) (lf 34638307581975) (lf 5839167571) (lf 811091)) (node (node (lf 12684894365) (lf 15704662122) (lf 12684894365) (lf 12684894365)) (lf 1564735) (lf 121510733373595) (lf 3195149)) (node (node (lf 1026915284114751620) (lf 125358553464916) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 125907840311491) (lf 128108474425541) (lf 3277117)))) (node (node (node (node (lf 73733) (lf 3162443) (lf 73733) (lf 73733)) (node (lf 26940786663433) (lf 128658162139236) (lf 26940786663433) (lf 26940786663433)) (lf 56630687948871) (lf 131407277777095)) (node (node (lf 3422740499) (lf 3424633) (lf 3422740499) (lf 3422740499)) (lf 12819226791) (lf 5436448843) (lf 16980484325)) (node (node (lf 101715094462613) (lf 12214919222) (lf 101715094462613) (lf 101715094462613)) (lf 16711622809) (lf 990910679573102740) (lf 208915598770236)) (node (node (lf 12819095703) (lf 12214255656) (lf 12819095703) (lf 12819095703)) (lf 140200551866527) (lf 140202699612375) (lf 3227927))) (node (node (node (lf 1630343) (lf 3408215) (lf 1630343) (lf 1630343)) (lf 129204361732267) (lf 8486466157489704943750) (lf 136904835915977)) (node (node (lf 10182728842672787832836) (lf 3408255) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3959840787) (lf 8707854109071898132676) (lf 13503516619794991923246)) (node (node (lf 10404368998033204142098) (lf 15704580202) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916399648923) (lf 122060287959190) (lf 17114718431)) (node (node (lf 88521156264080) (lf 119858981978166) (lf 88521156264080) (lf 88521156264080)) (lf 175926021586976) (lf 1859683) (lf 3195173))) (node (node (node (lf 1679533) (lf 3375461) (lf 1679533) (lf 1679533)) (lf 4094042157) (lf 119311039013061) (lf 13355938164155175485482)) (node (node (lf 47830433718291) (lf 12214902838) (lf 47830433718291) (lf 47830433718291)) (lf 12685090965) (lf 16040845519) (lf 140203773452495)) (node (node (lf 2214830107) (lf 13422960712) (lf 2214830107) (lf 2214830107)) (lf 68723570860061) (lf 1117012018962530456) (lf 3260675)) (node (node (lf 12013887651) (lf 139650460008506) (lf 12013887651) (lf 12013887651)) (lf 55530236715075) (lf 15504007331) (lf 3227955))) (node (node (node (lf 927837191354318982) (lf 3342701) (lf 927837191354318982) (lf 927837191354318982)) (lf 1433647) (lf 12175328513094859710530) (lf 68726792478797)) (node (node (lf 118208171532435) (lf 15704563818) (lf 118208171532435) (lf 118208171532435)) (lf 1396149973036613654) (lf 6107619411) (lf 1859763)) (node (node (lf 14832607389) (lf 16912621692) (lf 14832607389) (lf 14832607389)) (lf 8523341883) (lf 999920078253801626) (lf 3326221)) (node (node (lf 30239724216359) (lf 138552693194836) (lf 30239724216359) (lf 30239724216359)) (lf 125908377215173) (lf 130307766132933) (lf 3440961))))))
set_option maxRecDepth 524288 in
private def p2458313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xddc22c88ed0e12227444f87650ece20cc3ff8b2311d2035409582e7034e2ce222cc0db05860c4c188829f166a11644748b07119e232456288f10a8214fc2d084db00fd2ee655f8b3516fa235406d88cf11920074384889b113a227c3b787650ece22ec4198857177e2c8c47480d5025a012455f8b7d11aa2cd4384889d0eca20cc44d876f1176227c3b38857177e2c8c47480d510c223643c588f9177a2ee25dfc0db11da2efc4748ac511e214fc2cf8ba712112efe5be88d501b6035409581a70b6d11665be88d501b6233c464801d01aa04b4291854108b2012255fcb3516fa2354012801f0632237446c8bc10f161c2447c889b113a228c3b787650ed222ec419881b177a2afc4768b2311d215545df4bc1966a2df446a88d906322374012801f0f161c2447c889b113a228c3b787650ed222ec419886110362afc4768b2311d203545de8bb9177f23942268b0b081a07e43184bbd8d5e1b344848bbb870a1cd25dcc02500462edc47a85f1161616fc0fc862a976f0ffc2914abf966a036c58581f9157d2ed60fc831297671dbc5d8c83d0a592ebe38e8bad95e222b25d5c5510e312ea645887c4966b2cd44804ba7870a1cda5d2c41717471cdc5d0cacf0a592e764508840973329f42964b57917a20f259acb57166a2e7406d8b990e6e22ec3b7885f17292e7e2338048973b2d5c5be88d5063e036c5cc87190aae23a45918b9b94ee1cda5ccc377070a2c8446e4b578e9a242259ac8ed16fa235418f85510e32036c59a88dd157a07e45ab4b9790d2217a5abc023003e2d5c46c4b958c7619045c9cb9311f12cd646c8023003e2cd45abc63b0c82089447c8b5711e92e4e5b188f4972317245c7c4170c212e362ea87009717009401085128f17080c585476380d61d8c3c54b8989fe15aa5c3c6ff0cdd2e160a98582970720cc458885497031bec2884b7f879a10e25bec021003e06dc5bdc11d16f31e9c5bbc76710ae16da5bac6bb0e652dce3b288330a252dc618d871896df06dc08e4b5796ae2d8a5b6c15306a52dae35080608f971db43e54b698d1a1bd23e3c8a10f8d2d9e578885e96cb2be455c4b63804a008c56f4b6187fe18125a1c6a516852d7e523883496bb17043084b5b8b8218525acc2cb07360d325abcb450f892d56216862896a716dc5a8c733169f2bc44294b4d853e01fa41cc8390e421dac45b4a7794ee22ea5a5c5bb1693131c3994b478f561dac4528708968b22c44304b438d4e01825a0c8a5167f216c3d54b3d8d6218623fdc7e3117a1fea59dc767113d1ebe45487ae96730d541dd4b37913e22843ff4b358c7623e410188d89667068c1d64b31858a0d323d8c8ab0f612cbe3848af30e6d2cb629684cd0e652cae3b78b2991761cda593c36b06992c8e012802116452c962008060964713dc2884b2185860c6c1884b1f86b61c823e4c7690f912c762ce848f0b050fd61fa851c96371aac0304b198ede22ec3994b178866151258ac72116272274588c8b1115d2c3e3b288af0e412c362a48718958b00940108ac49617008c00f8ad195a2089256ecadd0f912c262d0854494c329843f14b07960620ca582c8bb0e692c0e3b28b01913a1c2257fcaf30e112bf63b5883895f710342a04af98a222196432888b106d2bde458883295eb1c3c39a8af391362bc645e88ba95df17045754abf804a007c55f88e50e16228c3b4881b089a103431785bf0ba62bac47a4aed90d2226a575c02500462ba62f88ae7952e1c2a572c6ff05c92b8e2cf854495c310543084adf8b8217c256ec88b11452b6e16782cd00351f0e44c87c28fdf1dbc3f74ad9856a1bf256bc63d0d9a18c256ac42d15852b4656887c895a70ffc2394ad18ed22b06451870e957f00940118021157e10b444e8ac30eca23a441988610a221bdc2f88ac0959f210445088c0902722644094abf95762afa566c41708992b2e27f8ac9883e14b2563c40d0c212b1627c85109587151c2a04ac191ea174c31c862e957f1c3c4804abd85860c6c1894abb885a15342a047d18f6a22143e84869917a21a255cc3e90be12ade2e085ee956b152429f4ab3850208da403c3c7094211f41f7881f1152201a558c6090c0e12ec3518060955f182430384bb08052a9626e8aa4955b093433a4aab8d8a19d2554c5c30cf21962553c8ad10eb22f443a4aa5854601fa551c5df00352a862e1865e953f0cfc2be4a9d847a0d3a54dc3db0a192a662ec8700952f2184458889c952b03a40738a4e95271fa4548c88b10dd2a3e05a850e951b0e7c2d487469517068c2be4a8982a615f2543c40d09c12a163b488649507039417d4a8187d2143253fc20305f129f653b883c94f7176c3804a798eca20cc2874a778ede20c253ac58b00c129ce16882d300351e0e337867504f612c403047778f061d6602987590eed29c63a9800694df1784248867294db17842f1801a94d7001c029875311521dd2534c70b05f2299e44d8a65917a1f8a52fca5f0f01298e41e8a618ede226c3824a5f9152209a52ec76f082e21a43084a5b8d3a1a6c0304a59891e295e2d1857a94ab0e3c39a4a53885a14f2528c48b07b1293e1028207149b001c035875711561e0a525c78300d5292638e8a478ece22ca522c3d1079e19b2521c40d0c29290607d8540947f033c2914a3d81aa148a51dc029015205bc0aa806d00c1) (q (ReplayFast.packedGroup 6 0x794092836b0df6256c1bc82f904360ee2089cc1d12f61d744a98c070e16228c3b4881b11361dbc3f18b05115e223c0f289770b86044c4a780d506321554175895712be0ad41628ad912b613fc1bc8c3b12d60bec17c897f0a5608742c38c470899044e60e897b0eba254c38588a50ed61eac44d876f0fc62c1428481e7111e07944bb85c3121e233c08982eb056a0b0c56c89570a02140c07282fd000e306410e8bff0ea5044e60e897b0e1622943b587ab016a044c5b74c4d87ce17b2625c3df081e1132089cc1d12f61c2c452876b0f5602d460c889f0ece215c08985b6989314045384c3d8e96260a60cc1b7022d301e5828c1d12f61d74294895303ca30644a7870b113622943b7876b0fc61eac60382e505da0ad416180b512ae039417e821d023130ce15a82c312ae30b60728c2586f20bea603c35503ca254c3ae8529160a30644a78c1d12f622bc6198c0698330234045806d12260354174812705920b0c0864c07988a25da582cc1d0eba22bc447883312ee170c4b184f715b214a40f2855f0a1a143c2f580b505d20bac0928355180d0496092831905d630644ab475d92a630744bd81e703d6218441989770b86259c3ae854b186a258c33d85eb0e12227c3b38857121e233c04085130a1a026c27d80070ea61d543ba80530f3706d42db475d915e25dc61e81e510c2254c0f581e7183a259c582875d12c6253c4bd883312ee0154469879b01b2024c617890f119e0204384889f0ece215c61283e3000e1d4c3aa877500a606ce0d985b68f3725dc4308c1d12f6254c0f281eb12ce2c143ae8963185e253c48788cf01021c2444f88a50ece1dac3ff87ab18920d54616836b064202e405e895b036e0bbc02983bb07821dd41be82210eaa046c3cd80ee98930bac16183208ebb253c4b3895312f6151c4af8709113e22943b3876b0ffe215c3d5875d0641311e1ed8524988b25fc621c6790e3d1d76021890f01020bbc16181b7023a046c05a809505d60d541dd83c1031e0aac077879f0eba1e140358c4189ce16f261fc2030c292c164578977160a30f64bf8c3b8cf21c7261cc3550e4930d62a7854b12be2fa44b14b05983a25ec41981e5160a253c2a7854b12be258c1f48c35186f02d42894c35811a022c09382ed05d2036c07d836b056a255c4ad83790e1630ae53382fa960b254c60e897b10c207944bb8c2b160a0d54619c36b185a256c05a81b705d21c3c161889f12ae1d9c1bc87ff07752c164bb806f12260b9417686ff058e0b0c28b8957042a1cbc38786e50dd61d2c44d862b13061dbc4b986b1070a2c12616c355185930ae08781e703d607944b18c2b06aa30bc616891311a602d461082e9078630c616382c9003530be2e1867b07d617b2616c1b70e1e227c45287670ed61ffc3d583c104420472615c05511a60b9417682c901b130962e185ed0a26143433d8c2a983b21844bb85c3183a3092615c4fb184130a608d8c278fc622f43d14c258bda308e33c8c1a9843243c4678081017202f45354c1d8bd622bc60e4c1f8e9e1ab260ec71d18371d3c4bf4c1986d6256c60bc2b70df9304e037806d182530563a483aa98271d241b583aa98230e1417f4c0f86ee0c5a3abc8ab0ead30360db83c0981706d43bbc77700d53026131825d0771301e38f897e980b03942984c038122023c02c80570d9a1d2c35686f49803098c12e83c097ff046c3aa81b10f2203025fec0e505f92fee32f865b094611f25fcc6b117752fde0d78383077d2fd60db85ba97e706dc08d4bf18eea014a5f7c72117db2c4c3844beb9492227a5f4c3e90bd92be657c85ec94e31d545384be7882e14b25f2c8a515fa143a5f1c3e90bda21942864be180d61afc3c48851110d2f7e11882350ad615a409b813b08f611dc535481f9152207a5eec3cf095a10225edc1d1060e0ba25ecc5c10b8628a43628a2e97af02bc08244b7896e12cc3024bd58da2083c31548d9886a23625e9c4b908052f462198bcf0c52151436886cf020601fa5e7c019086618a431786d104292f3625c8408978b174c3044bc1808604725dfca0f0a9228025dcc5830af61514056858d02a92e7e29f845b0a8929d62c68a74966b10ac3144b0b8a961502575c63d0c552afe59d870491cb222c40d48d98d9e18a23c5c6770c09116655f8b3516fa2354012801f08b21c3c44e88a30eca1da4419881b0f162c8c474855511ca2b3422688f9081a18d437388f511b22bac58585bf03f218ca3c5cbc108b32cd45cf88e908b22c1c5914459957e23b459a870f113a1d94419878b113e1d9c42b889b0ede22ec22c8bbf11b92e7e55f8b7d11aa036c46788c9003a03543c5812d173e148a3c5cb350e0e228c3b4881b16fa2354012801f0632237446c878b161623e40fc86e70c6a18f447a88e515d611342df840d0c652afe5dc8abf166a2df446a8bc10e12226c44e88a30ede1d943b487e3117620cc457881b164623a406a855511ca2b3447c8bcd178a23725e6cb3501b60b0c18981f9161623625e2cbc5056a1bfc16288e1178e24243668bcb8c562f261bc81f905f12f1e1c78736978b0b9c1aa8ba712121d2c482871f0e0229ec2e98bc391fa19e447a4acd804a007c5664bc196fa2354476854b11d22cd4012802116e71c245b9889c977b2bdc44e4bb9957e2cd45be88d501b62ee446e82c30622) (ReplayFast.packedGroup 6 0x15ac39b82b502660ddc1958ca495a702440458ad29a0f29cc1274d0587b6340e3828bbd0a193406164870099ff0dfc39a4cfd81ca318c1c28c7d05f50bde17b861699f70bec54a82f88f0b1e140354c4f8d5e1b3466a8c4e982b18d4302470d92d6015402c85950b32305461e855712f6152c4b3810f19f613fc57f8737031e1ccc147890f01021c3444e889b116222f4425883d0ad215ac29684c9013a01ac3c388850f422e9c0754c159972305267dc54b0aae259c4bd8c6789fe319a5a7cb4f0b6d33e62de8cef90b621623b2c05900aa1664659874d12f61c244bf86ff1226234c44e8765115e33e44bb871d0e4219e41aa896f19de17642eb835102a6006a67cc89d0eca22bc37f897f10c2244c4698a6d02a6160c3358cd906a133de00b8153160933d6235895e99e71b1c3a34cf1858a0d2a677c06f00ae09440f08ced83be1c02553caa70cb5338e3b28ce299d70c841734ce996261c9a673cc770c2533962488a6f068e160a671c8af0e39187e1fc86050c3e0f62670c08d01160c7c2ab8cce99bf0bac66ec1e50bdd2ea65d488ae99b706dc6318cd799ae16da669c05900aa1662664c2c5171932ce162870090c321844bf8cc9196601c403687430e9a16b44bd85750e1222743b288af19a533661aa872099af2d5c4294cd58d9a1b1c4b985c912ed2186659886100e201b42c385ac999332cc038806d0b6532ee2e08c3e996733246598cbb00e201b42d8857512fe1dbe4ab898300de01b41d68ba711761dbc4568cd38e420d541ad8b3112b533463818750999f03540984ccd975a1c82665cbad0e6533266598cbb19921d425f5cbeb0e0d3326659898310c2152465f894f06361c643b3c64712a6257c02181b70b6e214c42b876f0ece22ec3d387370236331e1bb80db164133162db8cc38e4233065888854997f023404580fb197b0c740974cbb90c201c403685870b6132e65bb894e955b178c5564afb81b62bea62cc40d18b132de06782ea996b0c841744cb380aa01642cf874b0b3132c607d8b0a995f0ec42db4cad81aa0c8263fcc7b0e01218602c805518fe21842cf859490c332044b1805900aa260c2ca85730aea21843aa4cab8cd20d4a430c8610d1e01bc02b872d0dce1d3c338866d12f6078437f8705049e226c1a68b298ede0ddc594486199521abc3a7897b0eeb2bfc399475592ee260c48788cf0102329c39987370d5e0a3c35b86b112e61d3c4bd8705113a227c3b287671066218442b85b7031201ac3c087550eea32a431a863d12de257c2e18c2f07d22ae45f4851304ca05940294ca98122023c39486f4994f22ec3b7889b0e0a3052652c34d12b5328e436876711821cca650c6770bd9327e3828c9b113532764298c9b8ede22ec5d34c99885a18fc2a68470992f153438c4c95929e324e0db85b69923080c3094c8f863a253a646c8c10fcf22843f34c8b91823226450886c990f231457e850c97cb2f9438546579092223445d85690dfa1ccc23a85bf0cae1abc3368976990b176c3364c8380aa234c07d810101b1320602c80550b3531fe038806d0b66016402a874b0b352ece2068bb298fb211442d87ea98f7005400b85e498f320fc458888e98ef080c4a94c7590aa16da639c4f7082e29f61f4852d14fa1432638c091011601c4489805911a610fc204846c9547244c46985dd15452e665cc8c5498df036c6344c6d863e04c2635c96718d313dc633ca630a5d31965ab889a98c703942974c61906203943b7883d0a5d317e1bb8b2112ad30d6048808f00b2015c61a4c5d8d5e1bd262dc4f70a193166357861098af10342364c358e661abc60fcc1f0de9304e1bb8736980f044c4bb80b5180e253c609897f0e9e25ec4bb8113180e253c06a89630b8630d44b3854f12be314e5738ab8986b25ec603894f01aa02d44b18c1d8e0a22743b2883318a9304e2e186791826258c2ab8c1c98271c744598767106a218c62a8c3512cd301e6038c1318a5315627b850e98a725dc2e1811312fe17bc524ca4910c531460d685ba989f2e3c4b94c45842218ca619c2110c5d30763d5897a9827304c60ac74f12f5304e5738c07022625dc2e185ee980f25dc33c897f0e9e2ffe4bd8b77836e1c245bb889e960b12542c14b0386fe1cda56cc0a70a89291e1bf881b836e0eea401c5c30f572b9c2f7476d8bca1c023b5c8c707761d4e3b68802876f1ac4308411392ee079408987650f4a1f943fe875312f61dac4a987ab058a0ba417280b506aa0dac40d897f12ce19e4523894f1832036c072895706220ddc0db83b6948f155c2ac896312be13dc1f4851116be1c923d5c5c303ca254c02b805512b61eac05a881b12ce291c4a785570ab204844b1895f09ee0fa428888310ede223460b8ad912ae0b941888c1306e9291e4a9895b0f5602d440d896703ca01bc036805700aa306461980db01ca0b944ab8375182a0c421dbc11d04420eda40dc54d0aa2257c4a787e3836e2f023d5c1e5011a022c17482ed056a0b0c1aa895706f20bec17c80db0436049c1db81b7129d1dae3a9871512f51da652388628ebb0c6c16182e48ea72c0c08941258d62184a089c977111e22bc4a98c1d12f6301c0898125129e0d54385889f0ece1ffc621897f06d6256c0db83bb06fe30f2092c3550e16227c3b387ff11361dbc3f185c3188a0c644ab82d506aa))) (q (ReplayFast.packedGroup 6 0x2bb43824d599ab218426adc4ff13e9356637b85309aaf138c2384d5587fa18123c1c353069605c43c14b6b8d462daa407c8a9101d21b6450886d0c25354e15b838f06650ea61088316874f0ea403c83a69aa3105c6a7c70518ca14ca6a6c8b310ae346c3904d4b872a1cda619c5df186521be437886c9a930a741284d478b22163c0304d458b7613142964d4383460eaa6a0c70715da185269fc2e905ca05ec06c4d3586b62762557caaf005a18225f1c5c117c534be15b8d1786f20be267ac2b50e01223e44786fc969b00f45a64ce5805200b42914c8f89f22a02640c6410c1931e62a4852098bf250c03f4c35833e151260bc5c10b86289a5d8cc1718f2318a3c0c8a90f012e5e1e7849496d3285c2a989e4913f18445cb85ec90cb1bf463c852c906720cc4c1875512fe015469a897a90671d5402a87310ea11d564b7875500aa25ec32b89730c46161c4b184f70a5202440458d0310660f6c1f4855f12be20f631e84729067188c32b858712c613dc02a897b0e0a340c44e889f11360fa41f188b1114222f44198857107a143c087890f119e14b429785b50b6e025426281650846219440847558c46195c2c3896309ee01544bd87551a1522ee03580eb0f0e22143d0475580aa25ec53186230cae161c02a852912f61d542ad855f12de258c27b87051a0622741f588b11066143c4bd8705113e228442b841f021e14bc2da85b7012a06d42208081119e13ac414886591561e4c05f48598a1a21942f847558eaa258a420c39b062d1d5627b87051a06226c1ed88bd06022ec202ac74f1902188c02a89730eaa155c2a9894f12be105c3a68983036e16dc42b88591142216c42088c50a661cdc5d380db18bd1d5645786570c46015464087550c8225cc2948b6912be105c4bf8091011e0234045806f00e21cc461a86f50d5e1b8c39985d5118222ec30288a1117a146c42088530a6616dc06d81b71a2d30d633b868d12ee30c63588a6d975e1cca3aac97f0a5225bc4b985c116d2257c20b875514da18425b4c64715e529b643688a111821ccc457c74d13051dbe61d89768ecf19dc38e47558d5e1d344c1896f12e617042948091011e1d5457986f512be19dc20b871d116622b445788a1117a22c4420886d117621542998615174e1cdc2db80db03f2255c1bb81b7191e0c523aac6af0e9a260c358897700de015c46989130ece1bac3aa47678c8e1d344c188d31226016453685e1080a148c06480a9129e1d9c3b74adb83f21852539ca490bd90c06048808b081a105c67a40558cae015461a85db10c21c0418084910b0634bc3948ce48603234c4898c3080ab18ec61a85db0cae188c430805511a6244c02c897f0b361c045b48a7315b634bc69f85530e320c043b74d3f8bb614a44898071086e34f6362862896d3176c24885831a5e0d1c55547658122023c3628b68860330d42ed870110c201bc03686d70e8e1d9418083a49a23154c6884835914220d42864d3b96be143269cc8a1106932561a38700986b18ec02a80590e9e166c61a88bb117a214c6708c94986b1d344c18737174e30d41bf89570ba634de4ad8ca985961c02431c8a110c51e9e45087a68c47188c4bd874f19512ee65dc88c2995332a4311897b12ce015402c85490b3532a632b8c810c4625ec43089670a7e32a4037806d122601c402c8ce1129e04145eb80ad1a6e260c3808d390b06199c3a38765074934de29f80ad12ae01c402c8d3b06ee0e3c69b895a9a7714fc05680db12fe255c398806f00da01c402c83ad036e34dc4ad835b056e0eec3fd82fa9a6f33dc1a987011a5719ac2c14d238df6143a654c9670c4625ec430805500b2166c2a48ab50a7a04046544d1d8c821c62654c549122601c4691831b0e32191c21c83d51a49206645088188c47188c6544a538a8e294a68dc1670b6d341e2e486b1192132a669b8cd08c4734dc4c186231a3a2cba641c8c10e6d1fb640287ec90df228446087348eab1c04336866f0922077c683462392ce21843aa85450a7e21bc2198adb0e02186c3118ca890df195c430891300e221bc2a7843907aa34aa437c973081a195c2c387030ac61c2c212845d11462b6c654888b0e021abc43785bf0c211d5632b858712ce234c489810119061d5439682c31a352ee654886108eab195c4b38d370b0e258c3aa865710c2040403688d3122629b45dc4d378e9634da69cc017015a2c1269bc97f1a6b1c1444e88b1115e347e58f8d1e9a6719ac1a94d31870a260a697c06d00aa34b605881549a570f4c2c18d2b0e012ee65dc870095b7234c4898ada9a5701b402a82cb059e05525dcc54502020b2c1668bb90922006a694c5d31a49349e00b8433020a1512692c2c30e01348e469891308662a8c00d82cd0e013486469891318621c0268fc76512b534761c289569a371c0417583d503ae006a68cc41719a714b43088ca59522210a579c0910116244c038847108e60fc421f470d95e61cca32bcd1912f6334c386896b10c21cb4394874b130632944b386570e0932966528b2e9a331d3c6694d178252253a68acbed163d2c561aa8b149a271abc39a4d118c8a2b4a687c4ff17cd195e27f889d113e226c45888a1117a212c46086569a1b13fc685ca630a5934262ec8a9903aa182a652c37700da01541c2837f12ae256c165834d02ae02b429f46578cae) (q (ReplayFast.packedGroup 6 0x2b3c3994e038e6e206c700c753118d37fe3f38dd09bfb139c3bb4dfb8b9234626fcc6410c0d37de3ca87b29beb0e3c17d4df38b921ac440288bf0e6537c626e84369bdf174c31b86289bdb1a7c3034deb8ba618126f4c6ff0621379e3af879684d307ac1ab82ad046209a26f2c13b14d5378e3ca87789bc3022404285ba92d725ac009800f00222122003c3ef000e20325efc7e110ea2f7c32d4ddf830e02740af813c84d319f41344ddd8b82171c6eb4ddb978e376640288be9baf00dc2648423000e20526eac3eb0a19374e27f852e9ba30adc17c4dcf847e19c26e6c523079a15026e5c5a70b52004a6e4c24d0f05117e22f84650de9371e44888511b0e22326e2c0e50a65370e4e28679138137065b580610802182a6dfc20f0c6536f61268d810cdd36ee6c0866c9b7301f426b8db78cea22ac1274db58c7a18a26d9c03f007615026d8c1a1021536be26d843e824b17240924d9f9606367a6d4cda91b5b28cc33c8a249b5706740aa4da99466366c5124da7980e25ba6d2cc171b4719e42f64da186b6310a6cfcba7136d367644688511b37170c2f64cbb944a26d45168cbb1395366603c85b29b2f00ac01482e89b2b178c2d7c2c70e0116ae2d7807b0b55361603b80730b652f4637386eb0cd92f3e2f08700929706840834947834204324a1c5dd0c5124fe163870103ae0b9249dc2e705da0b1c0fb40498116012249bc5210a3a035c5cb893382aa1602497c99101ca26fa495c9270b321472493c52302fa1472489c8610b0a244a491c1010621244600a82c91221247e02e8154923700fc01e8632922f170410188050c2a14ae29582fc922715cc2c488ab00c12446067890785d20b9c47fc27703ed23ce0c3878091cf154c31fc63f0e31234e2ea83f9119312441ec48bd8aa622c63228718915719b41388674915307ac55b48a18bba2f4244cc5dd179d006e477801a912f23ac44c489591be225a449c907112922464818892911f242c448488d91fe223a445c8e71119221646b888a90b723ec442485191ee216a427c8db10a1212e471884e909323cc425484591a621223fcc8d1108900e60138038805f232c017407f803a1fe2024c0270091011e0138046803f020c018801e8027004c03f4011802201fa007c00f00fd006e497801a913324ac00d4897923e006a44ac9470035224e4a1801a9123252c00d488f927e006a446c9270035222e48b801a910b24ec00d485b926e006a428c91b0035213e491801a909724cc00d48499226006a422c911003501d603a801a80e701cc00d403f807e006a01ec03d003500e601c801a805f00bc00d47f99192006a03bc077003500ee01d801a80a71fe402940078ff2001a3ccc7f90f3101ae428806a8ef722143bd4761910a1d823afc8850ebd20b6442882c8f1b22643c6475b91321d6a3e0c8990f811e7e44c879e8f2b22643ca477391321dca410c8ab10411efe45587be8f2722ac3c947cd91521f323dcc8a10f71029645080a4900b22c444747f59162212a3f8c8b10fe11ede45e87b68fc322f442441cf900a073a0b5c80502d51f7e40287f48f5b20143d6478790b61e1a3bfc85b0efd1f5e42d884e8fab216c4224269911609a237ec8970df91eee44a86fc8f73224437e47b7911a1bf23c7c8930df90b063f082c08f1b1f7c16042698fae09a23c4c7d504d1073e3dd81ce82d71ee40b547878f6e05aa052c78d01491dfe3c780a480d71e24035477b8f0e01aa029c77f00a51de63bc80528ec31dec02940078ec2001a3afc75f000d1d6e3ad80068c3f177430f489f8b82227a5e8c01317a12f3e0098bce952b00cc54a4a4f806a293a63fc0b118fd349e0098d269a8317046a04bdb8baa36125eac2cd17b52cf62e48b3c87530b341d44b27858a2c9a555c5df17a903b601980ec900f176c55542af810e0aba060c021018107b601181ec81df00cc07740eb806603aa105c0350415082601a8208884300dc2104423806e108a1f7c02507dd0fb60128806808b00941f6401f803e0112061c021018513ae04484ea817f008405f4d938c8a325a65fc551197d1d9631a876496ff00fc5bf4bd3805a2f4a5e6c02d17992f5e01d8bd6887f00fc21f4437807e10da21dc03f087510f601f843c887300fc21c4407805a101a024c039009113d604884f481b300a406c42b3811e0aca0dec08d0379011e01c8046837f02340df4ab384b22aca552c03f1549041601d8104820f00ec083410b8076042a084c03b0211085601e8214821b00ec0864403805a100a0ddc08d0375086601e8218842f00f410b4409805a1022202c02d0809102e016840a83ef00ac0fb4b97895a2e5a5eec02d17b93646247857a9b1f10d43194d8d85f2323439a4d8b891e13826c4c3cd0c5d21e644588789b0f2fb46214877916221da6c2c6970cda12b43024ce999d21c226c1c19d06993606348869300c135fe122834a8f031e040354d7d84e209426bdc4b90c1535e6147828d05f11df602988510ef935de27f852c9aeb1bdc2f64d73962220fa3abc757000d355e6ab85ba970f2e1c1a5480b9132202a6b8c6fb18c5202641488ab101135be0ed81d9069535b637f85d50bb209441a54d6b81ca26326b4c26d0695359e10285cd0c253596358873294bf13ac52f806a9ac709341a54d61884a14f26afc59f0e8d35763d1811a95db) (ReplayFast.packedGroup 6 0x39c2974fcf8d9a1d1a7e6c129032e14fa59cc75316713f2e2a585229f931d2c4494fc784960d4a7e2c74d1f093f0e15183ac9f83092c1ce83529f7f09441a84fbd882614b27ddc19302193ee61f1875a9e7b080c79e4fb794ca214a7dac2150c653ece35b87809f63025c09e4395872a038417d4c658e1231942984faf8e6e15ac1bb8fad82660d323fbc7610fed3eae341871c9f530f1c23e4fa799b20d327d2c7ed05f93e8e074852e9f4315142a384389f3f1c1c7cec7b711353e6e2a581049f33129462d4f979f2a0eec0b28c549f2b05a462a4f938a9e14fa7c8c1af0b6d3e061ad871e99cb152c67247278e4e3e044854f5d912a0dfc165884a8e4f3d7444e8b110e4d3e3e125866e8e4f0024005800d0e961c9c4494f8d870a0be27c5cb111f0e1c727c4c6c51cd13e1e57b88050bd214327aec00d001600247ae8f858e1222427c0c00d001600247ae88911f021c24425889b05962bc45d388de9f07068c0ce834e9f030dfc006800b00123d7459788909eff06dc7bec3bb1ef72afc3ff47bd9c521ef40f64f798c523dde31786d104293d7616188df058a238c1bc800d001600243a7874d1126242c72e8b111eb93dd6098812d01f206ea7b9c5c50b8e29c27b8c20304453dbe18f88d69edb04c4096819303753dae347866c9ed31d3c4494f67970616da7b2c8b71ec733bc6494f618c2a038c70a4f5f87d60f8c5354f5d801a002c0048727963e1c9a7adc7211eb31edc4564f5789ae1602393c2c51095065e0cb81ba8d331a141b087268d2f1a6434b80609eab080c2e582fd1ea7039c3ad4f5181aa0b9a7a7c05d00b61ab27a6c35505d53d2e2988ca5994a18527a4c20301ca105c0218c051086211c3e487ad0fda089c08d83b305fd3d1e32384729e8b107420f8a4c9e870dc41b980608dfb1fb437e4f418296160279fc3cd087d3cf643586129e770d34137835285130a240e482369e732cc41a8829b1af93cde18d8abd061e029c1cc81069e6b0e6c1a54d3d8bb634f2799c31b061d3cc62a4853c9e5f169c36f87469e5b06640824f2b8bba177c4464f2985f60a2c17e4b258a42148c0bf8b249b6f1bfc6db4f2787f63b6a792c011002600ea1c8c40f08260e42791c6c50c553c862a084db16fd3c7e1ed851c9e3b100460a4f1b8112020c228895c9e3313e42b54f158fe6230478a4f1782361eb44234f158662194439a4f1391822e747204f118f5e3a3a787c8ad0fc215a23efc7df11713c3657e87ba9e17115c1e684049e13105c4f04b1b8d522c6a783c037006614c2782c771003d3c0e2e488049e03014c4174b558ba62d5277cc37f1df21cda77fc4171dfb184437b852c9df718ec38c4ef9917e3bde5888b1e9c7f38fc525435f86be1c8277ac8571a9a383a088cb9d1a7239040888c549de70f6c62d4ef199821c72777c1b7077d3bb61018dd09dd717340fe86129dd30f3c773c4ad08093b963ac81af0556292a771c553176d35ee2ea8d7b0baa182c30386e70c8629142014ee189f2143276fc40f1d8d3b761ff8edb8a8e147276cc54b0a413b5e14282269dab161c2904ed38ab222c2768caf116053b3e58887e49d9b181c305864508053b2e45c8ec98ea63a4a5dcc6bb082a2ee45ba4ec78a0214b2762c68517e13b0e27b852c8c7f156431f4cbd81f6154465e4ec18fc2214a755ceab0af53afe38d87509d7b1a3430243918eae0e4275dc2cf0e0137b631a85d31bd93ae651785c314413ade1668eb58bc61c02759c2cd15313ac609b856a9d5f010c2264ead833a02ca755c19d0b013aa610986329d4f11d43364ea58fe21ff2533c2030e0e299c6e84b558c722d52751c6950e5d3a86206844f12b93a7e34a860a9d3b08ac337435d86ba1c7c12d833087230e4c1c88a4a9d371a144544df5856e37d274cc37f1d253a5e06681809d2b12ac27a4e9386b6206a748cbad0e6d3a3e0c5809d027d3a362738413089d3a2e0c7818902353a26008884e9d0f00444484e858fe20cca741c70912813a06299852d014203aa73fc0950a0614ba73ec6b1145139ee2a48557131d39e61ff860c9cef0ffc28e4e758a0602742974e73831216da738c7af17e139be2a88e188f1f2a443c74e6d899a14b25d0cba116e939ae05e811c81771e045258e6517ca14341f583e317e202ec3ab4e698c7a2d52733c5c70b8a1d5a732c4fb09fa1d5a731c5d50c0d39862e98def08662aba1f0c7810f0a1d6c1f08bf09cbf07641274e5d917e1cda72dc4f7141d39661bc89ca9caf03ec72ac54f085a1502729c211086a38ea728c083010e08a2727c3e90a1a1bdc55c4e4d850e0a341114e4b8f022fc41f5851287c313ec1f0850c9c932d242da4cbf92ae253c65f89668fa304fc3e882389c8f15342394e4589f6173c3dc4e438bc6090c3374e4189ee14ba71fc1af077538f627b87b89c77004c007803c9c67174c3468e329c73175434c860a9c6f010c2284e358ba638ce31a86069c63135c5cb4e2f8fbe231a285c6f70a1617c2716c079042d38ae1f488349c5313ec27e8a709c4f141c3ad4e2586fe2cba711c68900a621fa710c97112721dda70fc04317e5387622185b49c37152c70cc0fb0a7d385e2e785051009385610081fd1499384e2a5851c9c231ac43ba4e0f97e2383627485b4896f12dc27a4e0b81f60c42704cb830a19381e67785b49c0b)))) (q (q (ReplayFast.packedGroup 6 0xb940bd9022a0530b14172902786ce0da40305025858e176417482e50c0e18240bd84bb204709ec030502185a20b4c44a501f873a1b743a34f6190d22d5c77e852d0a661aec37b85010a063d8277ec86916ae3bf280ec31f008d406e2ae804708d940663eb88c4a02f152428e5015897a05fc0304e278a0a389a733c42d15aa39a4318894301ea177c01e477b8fea15a478c87370996063404b8161051e1dec3c28a4b0f6a1d6c733813d20270af440250118e0a227444d88a50eea340c3fa8af119de0fac1f48f190e6e39242da818d051e297a807c7b5027931363418c4ca01b38342da85b709ce059c3bb500b92ae00440078013112940262eb85d91129401e4ee8d171391401601280230be5400631590010c51400e31e86c51a7a18ac800c427042200fa7ffc62d05721d6a7fec05310fe1a1a7fdc0cf01ae055a7abcf570af93fe64a780110026003c4424ff7940e3bb44e84f4388ca2f4a763c3c51d8d00260048f429e4b00247924b1b80122c6a34bc0090d2d2c960048b249ca700247294e3b801238ea6e0c0091b8136f60048dbc9b9300246e44075801201d26c2c0091b0936ee0048dba922700244894073801201ca01dc009007501de0048076807b002401e4db3801236ca01fc009007d246e004891a9a8f00246a34b6b80122daa3c1c0090f0536060048d809a7f002469f4b4380122d0a53ac00914e92ac60048ab080c300240304a5b8012296a7fac17f02e60d3a7f9c4bb08093fc62e18f9e9fd315540944f5d80123d727f3c4ad09253d762a48db2977b1d2c3a78bbd11213d360b88154977b223c59783851eb9242e136824e91d7176c36b863291c707dc17548d78b8200a400e872711ad007655b88a90039235e70a8a4b044609843ac472784023934309402b81c614ba014c1eb003b079c535400d81ca045a005cbbd0a21002600e88eb00120c6446b4009836e23ac00e80291fce238c7f4800d0016002418d88910e1e229c3a983bb06fe242c3a580298e4e00a40158f4d001a002c0048893001a002c00488eb003a0c6c5f788909fdf06640834fed887215127f5c46b0de211ba7ecc2ad03d6088a65ac04319693dbe1b187209ed30a641a94e9f82060c5a746c6b10e69365e27182a70de92ed606d8bb499cb2c4466c4cb58822113247dc1af0eed23de1c4877691df2ddc44248eb8e4e365a46fc4f70a61236e2bd84df0cd9234636d85a30e8d232e0c487368fb70c342a2450b8dce1d1a141c29f042d086e58887fc8417085c18b40dd85160a0c1dc402d8baa3a7a00ec8db001a0024005801d10b61c9c014802b05d60d5446f82031fd5007600e88f7005a00ac013c635178900767b7800d001600247b488910e12229c3a98fe907760ee410d8261114a33bc468801d036a009c3bc84a70b69009e006800b00123da444888df0e12227457b889b14ca2d5c7b788a70ea63fa41dd821b0416222c06e802711de213c28588eb036a1f6c27b88a30f92232c00e87730f2a007c05f85110bd60f8c11281fb0eb51f6e27b8c6311bd009e013800d001600242a78fd881bb3dbc46f800d0016002401382bb05f6037407388d70a9e006a316c2bb09fa201210dc00d0012002c105888b1ede237c7b48891004e1c2445387531fd20ee4153889d168a3a340fc884f0436080c2f788fb0b7e170c31e888d0d8a33a4316889308b61a3c37a450b9ed2009c39380290056155465a420b9ede003400580091ed2224438488a70ea63fa41dc889d168a339474682831fda142c1f385f30bda070c10d85c104160abc3e187da9fdb003400580091ed222447f48f6f0e12229c3a983b9055a236a746c8df001a002c0048f6911221c2444d8a651ede37444258ce91d1933967b7800d001600247b488910e12229c3a98fe90772098445188e51fd6142c1f384a708a2087c46d450b801a002c0048f6911223fa47f58f6f0e12229c3a983bb0772228c472850b19ca225a7f5c8df001a002c0048f6911221c2444d8a65113a2c447b78dd110961c84746cfe7112533960da8283035e1c9c014802b05d23da446888cb003a2fc43ac87810fb20abc10f832119ca3a34477450b801a002c0048f6911223dbc46f8709114e1d4c7f483bb1136299444e8af7168a2344465801d07d2144c28681650df613f427d850b0ef20be40e1875a9fd31c9c014802b1e993f8e20b84ea9edf0024006800b11be0de44258fe71ed222444498709113a2c447f14f69804e1c9c014802b0e2a0ba2481c3770775009e004800b001a237c01382b710963f9c4498727005200ac7b4890b070a0ba417583550e4222cc45c8b3b0ea61c241dd8903036e3dba7b4c0090016003446f8027056e212c7f38f6911253f9e393802900563f961b582ea9ed33da47f1c727005200ac7f0cf4d0e413f761f1850c804f237c3938029001a002c004802b004e0de442582eb06aa0dac449872111be009c1c2890b1ed322cc59d87090e9a240a013c7270052003400580090056009c3f387ed0ffe229c3848fdc804f00340058009004e1ffc59d8f85004e1c9c014802b05d60d54006800b00123da47efcb0f0ff93f7648182e905d60c7c1aa881b11093f6e6f180be804f237c17d80db0e4e00a4013800d0016002401582eb06aa0eec0d381291fb306dc4424fd789f2143a7eac8c1174d3f4e0ff82f89fa3) (q (ReplayFast.packedGroup 6 0x227445180b515ee2c44548850d0e421c74254835504ce19dc17585f90dea254c3578eeb0c220f1461050638a9e03d47f65061a0c23f862f085e3108a1ab44bd8705113a2bdc8318b110dfe015c0fb8fe0a0c72d4c037806d00e202d405480cf0afa258c7eb896aa0c325bc356897b0b7e25dc08986790f552d4e3568b531d7d416e048808f00b241442fb85fb0de9346633b8bea96a71ab44bd8705113a2c443b38b52983f1494064856096a71ab44bd8b53183e1d0c68c89730bb6174c4bb896f1e0319e45f54d198d5a25ec220860f0e0a22745888b1f12b61c84356806f00ae0d546b68648983f1ab44bd8c1f16a6257c31e897312a6190c4b78d1912c614742aa8cb89a331ab44bd808100de01b446780710e0a227444d88a5168a2bdc5ab8cef1d3616d42db8d1912d6167c4b384f718aa3e6456481651b4f3c042754d198d5a25ec38288a519de16d444e87f516222cec04088cf09f21c746a68d030ad212a43ac84c319a720a42754c718d5a2afc4bd4c1f87a20f6c356897b0b7e016460f896f20b210145a984650a421c1444e8b45184717b433c89771807178c6014c1f8bee2d4e048808f0e7e1bd2536ce0711891ab63568a6d12dd1b8e2ea89770ba635944b946ad8d5a015402c85e716a61b8c6d38c1b8bc61784601c0cf10892d4e60185e70d5a0244045805912c641645a9895f0a9a191c6384b53a0b62d4a5f1c4f71a312d4e60189730b7e2d4c4b384f7082e2f8c3578cd297c7024404786f50cee2f8a5a9c6ad0b7e02440478551129e306c5a986f50cee1a3c539897e96a71abc3638983036e2d4a60dc5bf12ee308c5398c1a9807179c35685bf0bb618ec4bb81131806307c61189830d5e17bc58c885e983f0244047805700b2307a638cc7107aa11b282dc7110d59199e333857a8dc7154c82885248d5b015482d89630a3a0244047806f00e21d34356896f0ba617542fb85fb0dc51ab602a905b12c6148435680cf15451ab602c805520b6258c28e83d10bce1014323874d0e9e1484048808f00de015c03880cf108a178c35686e38dc61bd210dc21b0775416e2df8091011601c402c850914da25bc82c874f0e9a3d1c4bf898312be416c4b98c7314e6259c33c89770bc6178442284390a82040407a8957129e417e5d3905d836e2d3a82dc97f12de0244047805700b2176c31d89770d5a308c37a871d0d5e332a82cc3d1081129b62ea89770ba625cc048808f00de01c43a7874d0c8225fc4c186e30dea1ac433b8a6ca0af054c2c04ce790de339a82ac6c712ed29ce1f48a72a0a71e9c05a811ca0a30f44202504f968a20fa823c3d11fe540fe27f8dd99bb21cda78fc08d011613dc5f280b502520e4606d852e86033c7c18089730c6a0e42569c2b903f63e321c8c70511362bc45d3895712de1c1444d8af115a622744af839115ee228c3e48a8112c61cdc1bb88a5167e036c1618317062207e418c8953129e40fc0218227016a0ecc08e42c18ebe0b0278fcad312be0c044b98091011e0164384889d11362d1457890470b7e174c2ee896f1066101428e873312c61abc78f8be8a08f2b4c4af830112e61c2444d8af1113a2bdc2948071208e25bc4198a8112c61ccc3578629086e0f3428e4a8189ee2a02826ca4b06c21d62825c4370c51411e823897f0e12226c578889d16220244047871d0cee3174399504987b61812823c69f15a60c044b983910e12228c3e4889d15ee181c0f2860507b6036c4af808d011601640f98953208e258c20184f70a220f3405a8129129e010c11281f90c5d411e1fc8845019e148476a865687230e446348962a08b04c409780a702191e2e1ed878b0e390e468228ad3060225cc531852f0a661bdc281840d0e121c34357862912a6174c1c85045860225cc31a8ad30e0a226c5ab85330a5e390437b850312c6254c1c8c70511362bc44198737113a2d1428e895f12de243c04088cf00b20f6c20285f107a2079c1c88cb312b52b4e18089730c7a2b4c4b78091011e022c2388473081a0f6c384889d11362d145788b570a5a1bdc39986af0bda3c7e33b86f495a70c044b98091011618e4569847112c6103451dca631d850c06048808b0e0a228c44d8a9116ae0c04579895f1476258c27b852d081a190c2384af396ae2bc44878081119e105c5f385331dfa1bdc28185010d761cdc30a818f1c2a254a180c96f06021d54820897e9477183c294864315e50c06382889b16ae227457b8a3b129e40f41804a3b92de1c1444d8b57113a2bdc398852900da01c42d983010a423c7c38288a519de226c578889d168a2cec2e0890f010201bc03688cf00e217b42f8867704ca071c4b58a3b12fe1ccc6a6868316ea1cdc35e80530eb220bc525818f1196354427585ba9477015c02c872f0afa0dac51d41c78e0a226c5ab8af1113a17044878081119e13fc39b8dd30eea2014296828f01c6037c0e38f448603258c27b852d15360c02821c57b12d541064878081119e1c1444e889b114a2cec5888af119de353438e873316ea1cdc34286830d7a39cc3bb503f8bce20cc290503d81aa148279fc4711e7e11ca81dc3d30cd940e61ed8300a06f0b14161903586b626da819c36b19e114ae37d852a9dcf29147735031936e277c68389d8a05f0c4c1418310a05b05f45e9801701b13a967528330a0570934339502385d2) (ReplayFast.packedGroup 6 0x2d4e4878081070e0e245254a81870e1af439a476f918222fc69c8b110f1614320e3c491038d1d561b083b88dc70b1417546ad870a2a0a1c8c4910af5071e0e088448227071c4b186e312de044c4af83e90d5a25ec1c889730bb625dc3b7897f0b7e243c04088cf0e1e227444d88a5168a2bc46778c2f0bda19f43a589830f361cdc3998bf1070e0e247d9411382260e444b980590dc6071c82c8091011611cc30d846a82271d544a786e3072225cc2ed8a8112de044c0e389630d5a25ec2df8709113a2d145a98e551572257a5a9c6ad12f61b8c1c889730e12226c5ab8059038e41644b180910116259c2ad84f70c7a2a8e62b852c95030e444b98aa3038e258c356897b01b603d46354755872225cc02c86e3038e416435680910116043c2af8563085a18f423643918d5a25ec3aa8705114a33bc1c8879b1502257c2a78cb895031b8c4b786ad12f6071c4b187550e0a2294677889d168a1dbc2df8081119e2ae45f48e0d022609943258e228eab0e44371896f0d5a25ec30781c712c61dbc4bf87550b7e01c4382889d11362d145328b5312be199c5f485410cee036c3978a8101f6255c3b7897f06d6256c603c2b71849300e17480a71a7d2d4e356897b038e1b8c38288a70ea6228c5488b530722016482c876f12fe1d542df8091011611ac206853b0c2a07e4603872f1836253c1aa876f12fe06dc1dd8c0306d6256a60dc08d011604bc16f8128980f1b8c0e3805920b2024404586eb08e52d4e5a98a80835b06b42db4b538b7e1ab44bd83910a7a103438288a31522185470c8c7712ad2a064a786ad17fd199e1ea843887231b8c4b786ad12f6071c4b189670e0a227457b83911502257a1c8c0710c1e10fc37186ad12f6071c4b189670e0a226c5ab84f700b24164048808b08d60e44333443f87aa10fa419c3130622077414146678d5a25ec0e3896312ce1c1444e8af70cce316c419876f12fe1b8c3aa86770e5e0d54356897b038e258c4b38705114e1d4c1b5895b18060ee4130889d15ee3e5c2df84f716a60afc4024c038dfe0ddc1bc831712ad2d4e0e389630dc625bc1f183eb0ede25fc3aa86770e5e0dac4ad86ad12f6259c382889d09ee16fc4878081119e1de4809875a926f09841dc48338dc625bc356897b038e258c38288a70ea6227457b8b450dfe16fc2f68ab707d60f8c419831712ae1b8c4b781130bc6178442280930d5a25ec0e3896312ce1c144538753113a2bdc3b7897f121e0204467895300521d2c6988f9690671b8c4b781130bc617844228093038e258c1f183eb12ce243c04088cf06ee254c7cb80288ccf183c03781dd042d071e371876f12fe1d545a983d1038e148460189770cce259c49b86e30d5a25ec02c8b5320a2071c048808b08e210b44b9840d15da1dbc4bf85bf106524de33389670ede25fc3718755038e148402c8b5320a21ab44bd8457158614f40538ae7038e2d4c1ed86e312de1dbc4bf87550b7e01b403885ed0cee1cbc3a585b106d624da333c6ad12f6071c1808c071305071e3718b5307b61ab44bd896f0b7e071c0898ae8838f1ab44bd80590dc62d4c828854712ce15544a7846507b625bc3b7897f0eaa16fc048808f00de01b403885db12e61c1444e8b450bda17c433b8c07130616cc0e3896b0cce1bd2603c76f0e9625fa5a9c76f12fe1b8c3aa852512de147460d8c068caf161c32b486195da1842371cc7111821b8a419c3b718791b8e3b7897f0e961b8c4c1476f8ede21842e9883290c31dbc32b86ad12f62184038805912e62d4c4b785d50bae17644228cf71a2a256a5a9c6ad12f641043828983113a2c445a94c2182a60d425a9c76f0e36347a3b7c6ad12f62b9c7ed8c2112c614745a98f1f12de0f441ed876f0b7e308a78fc51d07a21ab44bd80710ba639dc21c853d0e0a259c4518a9120b530863b780b516a61ab44bd806f00da01c402c8c210baa175c24a857b12d62c1e5838fd698431ab44bd896f157e22cc81c871c907b19e42f7476f9e3e253c5a98fdb0a42258c356897b00de01b4038805920c2259c27b8709113a2bdc588850d0ede418c41e85d518421254821483d9fb6258c83183db0122022c4b783e91fc2257c41e85e4a0c70f6c048808b0bae0f544b7846b07d2257a830c6ad12f62c045a98fdb0a7a0f5429f8f1f129e14844b1806f00da01c4588876f108a02b42be896b18421c744b790398cf23f844bb4f1f96a602347ed852112c61ab44bd808b0252036c78f8aa312e61c2444e8b112072259c29e83d5108a1dbe2ec85e30ede25ba81cc6ad12f61c2444e8af709ee319481c8c5a9e3f3f6c356897b01ea259c5318f1e9fb72d4c356897b00de01b4038805920c217542eb85d9092a21142bd896b20c6259c833894f1fb6258c064852515da416a7edc4ff0bae176442280930baa25dc356897b0102233c3848be5113a2bdc5888c5b0e421c742548f950d023f6a833c06d00de01c45a9805920c217542eb84950af625ac83189670d5a25ec2ec88450e12308445189631522416c832c0cf0a49416e2e989730b7e0ffc4af84170c221abc82d506380da01bc0388b5300b241842ea85d7092a15ec4b586ad12f6174c2ec88450dfe418c4a78709184222744b18b110a8e10e42a28721014e0d5429285fd05d5308627c86ad12f6174c4b986ff0b7e0244047870917ca))) (q (q (ReplayFast.packedGroup 6 0x1492040c08d010225ec02a895f0122022c27b870911362d5c551807180ae25bc02a807112bd023602b896f00aa190c4af406d810225ec02b896f00aa257c384889d15ee190c820867700aa257c02b896f0226181403683ff12c50206653895700ae25bc02a895f1a2219144b1808112ce13dc0468ed3129e1d3c4bf8c6100d9023602b896f00aa257c32281130e9e25fc82086770c0e0b5c6ac408180ae25bc02a895f0c8a0244045854d08e601c61f9901280db015c4b78113208219dc02cd04918b5015602b896f0226421c180897f00da25ec32086070e9a07944c1805512ae0c6c161895300b206dc021806f0ffe3a6469b406f8f4e1f1c08d8bb50449016602b896f00da25ec02a8641060225fc843874d1306023c04886f50d5e044c4a78cbf19c21ccc4b184f70edd015602a896300da25ec4a9908700de23046448d39117e023c048805712de190437a86af011a0f6c28680590dee32444b9405580da25ec4a9806f11821e9c670894f036e010c02a406f80da25ec843874d1306023c048805712de190437a86af022633fc39a895b070a421202cc30112fe410402b896f0eca25dc340867f00da25ec843874d13062c4404780910c821bd43578081119e1c8458f835506c6256c3ac82c500de253c0db80590f461e9c57888570e6a31045a9406f80da25ec180897f16222c7c4ad82c50e420d5457b808d07b6338418f8963186e0b9a02cc081119e0c044bf904100ae25bc3b289770d0219fc3b0879700da25ec4a990870226190430381f3011a110403780590086047408d80b5012a0b9c060831b0a1208546c4840280db1c1444d8a65210e015c4b781130122023c38082b500da1bd431a895312e6329c4ab820305f20de4162895a80db087c4b38c3d022611040468705113a1c0415a8623210e015c4b7806f00da01c43668cd50d8e2dfc5cb88050dce1cfc30385450af60754057896b108a13e41fc8962987b0c04668421f86021c0c3a8908700ae25bc048808f0e0a228c44d8a9116ae313c37a863512e6105c10f8c3d0c29087e180897f0e0a228c548889b16ae229c3a9805712de023c8438091189e1bd44a9863512e6239404683db082e112c77f844d0086139c82084a7051a080c10f8d511d0206bc0c783be987b015c4b7808f210e024437a863512e61bdc5f34301987a1d3c4bd908708821c1444d8af106021cbc1b58b0312b50c064bd86230cae14a4180509185a21c02180c55b0601302e0d78c0aa11f19fc3bb408d811a015c4b78113210e1812846c55115e70c7c38c408d80ae25bc046864112f5023602b896f0c6a0232487c2cb07360c3a046c08d12ce25cc20b805712de044c8438953194e255c579860b03ca1c3c101890f119e228c44d87c9152229945ab86150c2e1bdc37c85c90b9a39b472686c11eaa220a579c70f1146226c5488af2a0eb14cc3fbcacf0e6d0236843805712de19044bd863512e6254c089806f0c1607cc10b87f72116255c1018113011a036c83a408d80ae25bc08990870c160234045870105b60b5c093508b858603ec18c83128fef015c4b78113210e182c0f2897b129e010c56882030fed421e02b896f0cee1a7c8435089858634fc6018015205d421e820897ea10b32a44ab5083802e0552820cd5920820b1438e88ad15e20b0c3a68d9f1305139627285b4a103326c456505584c6097c1114ebf8e623afa0edc1db0e0129ce7d2887280ab015408e811b016a039463c8966915f17045394057915e015a5ffc0db1ba51fde653895686cb074c0fb412f86d61cba02bc12f13061d2c02b41c78fee0d9202bc97f20821a14341867912ee044c82a8bd112f61c3c44e81c716221b9c375866f0bce015c3908b1f06aa256c12682c511c5071e5888af717fe253c487808100de01b44678071016a035406389631ede143c7eb8bf11c52071c4b5507f816a0bb283ec0d50a4941ee126866ea0ab410409789830122023c33b867920aa1bd283cc0d505d535d657b8b451ae90a161dd83c1050a0aba5ffc12f13061d345ff4d21884a348283bc2c314f535d66ba850ca0eb1c2444d8a6519ea0bf2839c7f50ad122be09788aea0e30b1453d4aeb8d9a2baa145c6bd0e6a0a2c81c4b15962a1c12837c1e50f552b6e6448ada9de33bc42db506d8aae3bea835cd730e393f8e83087809d03243c04087850ec61e7c4178fe31d0141a61f58d0284c3098413383c0a0cf129c2de506386320b92830c3890e6d416e05a90438f4a047281cc5c10c253cce1618f329fab19e42e18c430bde0d540f282e499cf07440fb412f825e329e1618d5890db0e142e0820310de184a097c12f194e2e9c4ab412f92ae254c1c287310122023c4bf9039208619e44bb886d0dea1d44388863b0e26191c4b9895f0b82080c67386bb0d7a3f541c2890f011a022c04088cf0fce32247c682ff0c2a0ae415d80db082204bc3ad894f01c21e12673c63b19ce25ca821c9571fc225fa81cd03912fd41065f5897aa073255c33b8fe090db1abc362873512e623042e0820310d9404e0898d209fc32ebc5d34fdb87a610e278fcb9d1fa931f65418c7d1b89356608987009a63105c6ac4d1f802a055265cc737031e14ba63bc18f0eed31c627b8d0298d70f942864c578ad21c74612c4750cee19b2611c4171ec2205a60dc1d906a52cb65ab8af11659) (ReplayFast.packedGroup 6 0x442c1d491350a89372e01e83169b1f0e841d187411b1e448479280770bba372c18686329e4b3c9488e47df8fbe0cca8a0c2cd00e544fe5f8913d8f5e04f2740c35305320c5a3eec5471d010a163ee82849b97004c2178dcaa2770e8c07e8316a1a71b7c86951398e96283289bc4910cd944d6219803ea217040c885512f9d3e0c5c7f7910b222244d401d4e9f87463a7a895d12b225d44d62198632a26711d42b4513196ee2672897c1a309be0a8c896c00f0026223a895c4df03460a8c0084e6b836239aa894c1010a89449e36786d118811f063e08778a24b16a408186270a89448e2489048a24310cc21a800f007d363e10885df00221b7c6c7511f8026003c008801aa23b433c048861b0a89446e1098e530a8903be04a80eea2331d2c5154fdf86b63f7c74951178daa1b4c79251158db61d1a889c9e713de310c4f551118bbe177401d510f9a7e036402d81f68233010c3878b41023144360218ad0a2171b7c3708c409b97372c2a251098092156c096510787361d1a882cb510b71440e16482c7111d440627b8864a1ff19c433681e1049d3ece35c8fb29bf71ac46fd50fd89ee319287dc0d105cd43e65f687210e12226c4528af119de32be6578736a1ef018487ac6f30dd609f2879c57d0af6052c2448060a1e31f9c3dc85cb19f535fe1b68d7e9c130fa470485b4a1df1ac465181249be318ac6f8862e9b7336e4456424984920042876c6330c5618e421b50eb86a2066c0ab50e98c72087a873c36f06da0182872c4770eed438e1ed8526a1c30b9465682ea9ff73fec1754aa78b86310c33c8aa6926f099c49b50df917e1fc46a950dd82ae01840cd836d04820d2a86dc3452025436636486cb001d405680a85e10bc6213a80ac66d0ce60a743648e8880ab015480a501d80aa4072811c055204540a602a9028a037015480d502580aa4092004c05500113c9602a8f249637015458d469780aa1a5a592c0551649394e02a8e529b8301546e04dbd80aa36f26e4c0551b9136ee02a8dba80230154008400f80aa003a009c0550025372e02a8dca9a8f01546a34b6b80aa2daa3c1c0550f05360602a8d80914301544504b4380aa2d0a53ac05514e92ac602a8ab0808f01540234aa580aa2a92030c05500c1296e02a8a5aa1af13dc7cf4a69840629a286ac63d0d9e434e2158630a1a31cdc51c50cf80aa02340078013002200fc31850cd8d9a2bac314842b011d432e3478670a19301542c4858500c1431e06a90c582f21482859c31901aa42ca09ac779026a1e1241ec5c31079430e2ef85dd112143062eb85d9112142fe13c82ea9d0f01540098e8698bf01542d185a518bd42f633c88aea17712ec25e8524a17314ec6d850b790d2299461f86f905f942d62ec85d30431409e02a9026a1673d4417490b184ee42be0bf8374a15b09ec13c82eca15716d43cd8da6a153015452d866ea14f14f42a2854f0209429602a806114ea12142bd4e8980aa004c74450a380aa002434f8d54969b0154189862f169a18aa850c4d9213f160c571857b213b05cc630509b8e0a271a84cc53f212f029c0824d838346360a84ac41509ce113a150c6ff0c5e250c1508214a12725ec3bc50878e76322c81c50858b0a1602824c6730cda0a74127504780aa00440078013109540ae336902b0ce141061bc8cfaa057178c809c29b049d40460be82e69cef01541ff8e770c0a182449384bd04f20182756c6ff03423ab2801c4d507a6124a7ffc019091a09427f7c101062d3f6e03c807d086e3d1600b81069e6f1b843a34f3589f24042630c19918c13cb60d18f1c9e5718d43154f1d833615f277fc14b06a13a06214853c9cc313dc5d14e5f9bce02fa71dc203040a07b207fc0ff00e538864598d3918b538560cf80b29bbb31cc27b88c1117e231469c8b9d162233bc62d8c550a5a1c7439085b507d605a420f86851b4d375e07880729b7f09ac1594bad99fe2eb47c04db995e233fa44fc3e9113d3696109862a9b471abc6654d89900a22fc39e4ccb999630ea6bdc6b110d92f8657887e10e6e1ccc2b4828f09962f826acc5c31b4534de20b889e9a430adc66a4d11895e1252670c4f719ab3d6438e4cd1833e0e9265fc5830af605cc0aa4ca780b6166a630c0ad02a9313e1bc8e92988301540078f24987b17042f64c3797ba160c2bd81730972166a5aac0550022004c007889296a711bc23884b308112d360cf8aa4966b0a840464aa3820614fa046c0550119260e02a85a91b960044007900b007a00ec18b49638c6e258a4bfc64b1b49248e16789228b2f01540b780608b27164c02e859692f71be47ff4029804600a24bbc0371e8925ce3468d7a92df00d470a496785963cda4b1cb551cc1257e47c8e2092b71a8478e49578792375a1e5c3cb1bb9254e26f8db8876f17241db494f8bb6400a485c5df1b7d233e2f1902a908b0b2c79a483b8532397a3b2c4d51fb517ee2fd90468caf074c4854623815a3cb2180c5db1e550b6e02a8011001e004c42d421f966a0242089c0ad1fdd024602a800f0026004448d408f80aa2d32046c0111c75022e4ff8e41141902060c78e4080e31eb441d406d863a3b4a02bc6fb1f19015602b896f00aa257c321806d12ce01544af81130122022c0388d2108d901b602b896f00aa257c089806d12fe0234040896307fe356432b860905b6)) (q (ReplayFast.packedGroup 6 0x467c2fb91bd22a9477e65483aca3bb2244597888ea3b7003c26b9056a3a7223c44b801b111a222c8e9885aa3b32a248e3857a996f0b2465b51d193d626bc5138a0923a2265a8ebca31139228ac68389b2a3ab151429e85510c45474e27b8dfaa063275c81889a0a39312b41e78402885f14fc217853c9fef26f47fb89a6a33f47246ce85f7233e0e9c1d5807d172e474c397858102e23aec0aa51d39b3a19048cf8750a3a3105c75751cf946e28bc4f68a0b14523a3420b8c8b076d47365be88d4a33f1d0c8cf51cba31a27446318988a39301ec5cb919a9d0b3a1444e51bb82520c1409851ab80fa0e928cfcd9d0bee078c380857d0af602c48e34d9d9b3a467c0f1915502a6471c2bd833d0e5e0d0c79683db237647248d583aca39315ec1ce8a5700262d5444688510b8619e42f68a8511461c042f287050c76317a8ddc39b23761c041e88f5d1b09471e5cb83cf00ed467e6ce8f2d06ee467c397915506aa43dc76a84650e223ba42bd8743075601f42d9854b238e1cdc46088c716761d4c387881b1331471e8988a36a34f0b0c174442f820210bc01f519f9b3a3cb48cf83ab234e01f42d9875118f243dc8aa51c593aa28944c98e019c022c0a8d3c07d172e469c2bf51c3879a10da8d3cd9d00f243dc290919f234d470651886b11455469e3888750a33f1d0c6ce9155033643dc2bd84ad079e465c2024d9da33e2f748d38d9ca37f36cc6c251b7807640ba6cec1e3233e46dc6ce8bdd0c8e101c1e88581237b0d0c3804d9d9b3a46ee1bb91b587b646d28dcc705152e25fa6cecbdd23360f6c52b8013001e2d54203888d10a219e46ce8a8511461c143238e86a36f467c5ee81e30b02054c1a191ab80ea0f44380519f97ba466c8d583ab17ba466c52b919f123f004c007891f081146d68c38737118222fc59d8b110e0a28845178c3b146946ce7a6872ea35701e45ee8581236615ec3a191ab08ca01f449f85b30a8231840b8872ea3672f742c091b30af543de05490f6a36701e48d586470e861d428d7c5410b6546b65128a0113e228e45168dad115d36a66d48a38a357101c2058017123d462623084b308154616574919c995b017402f8374927f115c1e6840683c732b4796801103c646148c4893ea30b176430091aa927f078c8aa833d230a1c4c49f518583c6455419e872f195a3cb4008839d06ee0f6c8c281e312670b448b941e3995a3cb400889330c02023c008829b0bb20b1c0f14933a31224cc03c91ad08ca00548d74e019c023a628d8c8b51f0146be29090f722a946b603c8019002a101402e815522a946262f191a2926732b400c89332312176430091ab002205440d1857f172e12248ca51ab85a20a7c12381e2a3530e741cf8010a31324cc656801907b62f74203857b0c7a191c0d18011073a46248d3c72f067a16028c4c377119e46168c48b2f230946764d58a1d143e27047468c8b1a0d24ce8ce86431265469638389daa3470a8c14d866ea34326d45168a3714d2272a499c01908122f748cd805d126546268c48a36a33f1d0c2bf519d8032100c02e84ad1266466e0d1819b0afd24ce00a8932a3330e8c1d08010a31f01f41d550f782de0552656c07b195a01f41d590f7195a01f403d80150b4615ec7ab848102aa05bc8c7919788ca14828c7c019080a17648c7870083b7076c319518f859a0e9287bc01921ee463c24091958c86100a005c00b0e09464e2e48612a32327ec2e489f8a31f32b403e807b14ae0eaa8c6c9d109ee273a8c5c4570a7945e63828a2ea1ef32b403e807b003200542048bdd00ba05541d585a30afd32b61688a9905a232b48bc90f6a2fb27c44da8a33147228945078a2d1396267420b897f0406039485b885ea1ef3d5c19e82d10e260b92656d17d1eae0cf439790f709ae233c1ed8cad230e0ddc39b88c110c62cec39783db119e1c145178a211ab228d287bcf57067a052c1a2857b090201840f790f6a31328bc5108a29146a3a345b3897ea30f28dc8c2ca390e0a2a5c6d44e7d9cfa28ba8c1ca1f0d622872656cf570296006452b8481080a11941cd80610a4232b40f79028a2fb00648be86470c82101a8bed17517ba45f28c0c12f0ea145f62c0857b067a168c8be517f95d228928bec72f0ea145ee10190eea2f3075c3804c17982e287c2e48a1ca2ef283c62d8a00a2eb176484851738bbe1c028b8c5c315d10dbe1b78060a2df12cc201516d980a02fa8b5ca4f05f145a625e866ca2cf01842448dbaa2cb0b1433786911b023bfe8138efea2c7067c0cc8352a2c30a7c1d6515f833202b4086515d95da40e21c6c64316c10e2e1c5838d1495456e2e985410a7e136c33351598402455e35a8612a25b00448964fe5858a3f928aacf57172e16028a9d10305d5454662d850d09f2280a8a7c2bf0f6d453609d8956a2971b5c3a351498e020b1c164803ea28f02d409851458dfe0ba28a1c54b207944be06a8fca9bcb04dc6f2510b8b52442a733c63d1ccd44862ef85dd1129442e2d3808c9a770fa469d50e98ba643a25dec2cf059a2ef27f7c19d05960d4c6c1826f04a1189e31385a90b4e1d0c39f8f2513061bfc0484f258b52169c6c782131e4a1bfc16691350c653c961098317225e14ec4854d8f859e003c1098fee8c4f363c00a91290c4e0e841d191208c4f44a416787470c4e3fba6c7cd8f0e8e) (ReplayFast.packedGroup 6 0x160c0b9859a8e8b0f441e78673234629141a2858303461d1257ec9f715fa2812913c39d0b46004a8ded1bd0b0546160f191850b0e48862308467079e0f343a886f1243d461623383d1079e11840f1922114ea4614912c2450ce54616910846103c629d425c840b0c7a462423383d1079a0f3c1ed91f506da487c8ef837705360a541cb827d03ca46145108a37145e26c45148d7b138d461660b918522fd488e2708012a443118423383cf079a46243a8921f873a0e7c00985a30da6138290ec59d1881485e1d691f5834647d2233c1e308ce481490b446788c2078c90b84670a3612e43008fc488cf078c90b84610b120e7c0dd839b2192146c7a184b91e16101423392191f8a09dc13682c505ce0d44190915f1fd1362e2d186db1b15486e363866ea433167c29e4fc5858a3f1290bc1e324022f328c5c01b2412224249fc59f231511860f184610bee24fc8d1921712a7006489589530346004a7a1c5151e85485e23085f7127e34948d1918f074948266388896a31f1c046ca82c900e544ae00b84912255462e5e98f43231524fe2308641242e24fc0d1918f08c2482449f81a303c618042ce801305360a5490c8a750e5a09f290cd2170ea148262308641242e078c9029208a42f1d0c49f521593fe13dc50651f1858e0b246d9493f83c647c449f521385d60b9418c80d8a42305f40bf82ea927f24fc0f1920908c21904902520f93a203944c4493f83c611842fb9209127e483a8f4d1e914cd483e2c491f5074a01f45cb8583241b34040aa520b9a5a160a904c46103c648063218bd2a3ef273c8c68d02a3df0b0c175493f874224fa8f4c7211dda22ca8f0c319234d33463a084e0927f47dc8f987008e8b137c0094461927e078c2308573233e4782230c1e30e8a47a42308587240111860f1893f0e8a1184233846509723c2c1ed86c7148a102428d85872192362c721874d23de48241d28cd1032a04a4190891100e5482631e8377234616fc37f8eed11664824533c9dd139228ac51a8a6713654826390835505d6079490385f1150a228c3838b1f13b5481e58f89d49ddb1f9c59d870713b626c45148eed138d47be1d183a123bb2d548ddc00f208e345474347458972102c77484050b12160c00b8744927f46ec8ee81a3231e078c25c8f0b127e145490385412376191c82891eea3bb481c323920723ba078c25c91bb080a006431d828307560e9c0cf8abca40f46ec0f1893f240b161c3a8520380f60eaa401c679100547760f1807d172e47740f1893f097246ec2c384052403191c3a851bb8e8646ea8ffcb5518be47f60098011001e2234428867915cf2b9c6cd51bb83c646ec8f8c017079e44aa8ddc93f23ea078c86485870a2a146c2c484b907b6101423391f10c8e46ea8f9c2cd059e01da8ddc377074a06ec8f991bb0c7a17940f081d70de609f41aa91f91442276c5178a3523f719e48d88a8512fd47e6382889d16221c847bf899aa3ef47d45cb800f225547d603d819b172e160a8f9c377074606ec38091bb059a0b3c442884b112622441ad8f7ea3e3078c49f858900fa01e45cb858302aa47ae31e8c7e927f078c25c8bdd127e2f3482c840b002e119457a91eb0b05463e8c785b2a3df1c0418583a6a3d71d0c0d183ab034601f42d983a70e020c2c2a04afd98e22882433c867150a2bf4451870513fa316c50551e997ba2f348eec01722572bd42c14ee7856e435a6cec9ff141a31c451a4af582e61d160cd815483c70ddc0f18d9d1dce2bd42fb91a322560fe4796874523ba476c03b91e88e8b47743a2866f23cb0d0438051dd8afa0d0c5c6512b9b3a2bd42fb91a31dce078c1bb912b23ca068c8ed91eb0c8a0fcc8ee51eba3ca068c7738d9d15ea17dc8d1912b03c60ddc8e491ed09be004c8f4c64123d5479657a857b0c864722895caf50bee3b9c6ce912b0e8a19bc1a08b8ca2573b9c1cf839b1b3a2bd42fb91a30c02078c1bb83db07222a242bd889700ee00f401d803f112a12244758ae31d9a0b6c00d8e87109e13dc534800b056a02d47e2d02705d52bd68f491ef1e5a3b9c57a8fc523b636740f1837722560fc4323888f00ee4792895cf2d23b60ddc77491ed0b021abc26f912b068a004c339888b23d616fc2ed82db0e7a23046448b8f1eba447a8f4c74315e93f167738d9d03c60a8c14d91a323d247b437f81530912409c1a84af59e5a3b9c6ce81e307b60e4454490f30afa15ec03a885100ee091419e8ee91f8a2bd433785bf0c8e3a1c57391f095eb223c03a807706ee1abc3238af51d0d3f160f18d9d1dce2a241c8807500ee3cb42be833d007e43cc122803d07b623ac16d85c123e22a144518fc4a3e317c40f290f4a3df3b9c6ce81e306ee2f748cd90570af647a48f6874509be004c203864723b947b633883450b0147a61518a4500e93b9e7738f2d1b3a17dc8d191e9075547ae00791dca3d33cb46ce8ee70bee078c3a191a30afa36440aa805b202619bc3a083aaa3c3068c8f04d919b22003a8f3cc71003547863a183aa9dcf3b9c79691e1075547965978e86a3c3078c6ce91e11e5a1d0c8f1c57b0afa3ba487b91969dcf078c6ce91e11e5a01f4151919f148a3b9c03a846508ae148487b80a70afa2b0c3a185b2a3c32f748cd919f123e15ec4a984df20b2017c815491f97ba247c2c0519f8546373c8154d9d9b3a))))) (q (q (q (ReplayFast.packedGroup 6 0x475c46088c710c632243a99031255e25fc96752d584260c3a969d277205d4b464608d9ea59f27041c7919ca59b475c51c52cba4ca45545cb92c980f643da963c5f70e014b167748405097249943888520a5871da42f652c19d9e2c7a95fc2c30636469c38081d7120d480632080b09d9b02c47668647080d216627b88589d9b02c432285f717a647243008ecd00ba247c380493f85d60b9418f80d8923f16047558d2c8163247c058893f0b0e4802944c9f923ef269495d89ba927f247c31a893f0162247c300864317a6146c8fb928913b54af64f68a37174a282a944ca371df228d28fbc705113a2c448fb89dd1c4a28e28fbccd905d60b2416192889b7336e458f51e99a2a47da49fc1e3123e17dc49f89db146a4af44e3835b06f247a295ec50b0e02317c16682cf00e94aee1018d2e927f02c448f893f0a3618042fb92bb246a1c0416682cf11254aee382889d1622336469292b985d60b2494452b7a432357c26e8438927f12e430083db0b3624fc95b9211058e0b2444852b7a4220b1c164920900354ad67108b1ea52703dc62040b1923e02c4397929308020022949c6430bee47242c08eab25254ace8818700a49f28046388a0e977b2ef438051d7a3ae322c927528b882e4a2a52ac9db145e26c451489c70d62341c6458a54a56327644d7926913894a2e945870a8f1f276c51789b1145227f44e38a0b056e341c2e484f70f1d4abe4ec8a311d32265a956c18f14954aae94c8a36a5530dfc4e652a79412316c4fd52a597de28c2951c737254348f43589242a53f0d5405a82eaa53b277c68a8a38a53702b401d4e599cb2277a94cc9db06fe473a2bfc1a1033215fa72dce5b140102c6058875091b7123c46d5269856e49a294bd047160644b294ac1711a594a4e0b8920ca5230cdc198818d027d4a3e5038c63132902c605892578b4a495a946c00f0292372e9368060816302c448f85f70d8e296412486350e020ad469282c91b9502c648f91550bee02c2945c8a3152230fa058c6350e0202c46929289856a0b1c6e55287882e30fa7fbc9d1137a0de47fb528593722f9c4e152839d0e00446818896a50327e44f98be713c149fe5158a0d1aa227ba3e0c05b029201d412741ed8f8207b293ec379137549ee15b89c6a4f30adc4024cfd89ee0adc67e51cba39626da93bc0a7007549d61908906a4e719b414e8672a4e319c403e824ea4df1b746e7526d8dba08fc3375141859e45028f1c7471d0a15ea8d7d1e322aa3e142904e8589b22e5a717c37f160638bc19a491f9d0a498c22b8465123e48c43a5872f0dce46bc1fd8008a4d70e144db51afa46210245ee805d00be15ec2c08eab21fe36ac056807d235d49a61c78a688493178c124866ea48f05140a7924700c1247e48f8750a4cf150438081010bc600ea932c57b1f0a1602931cee90c9249863628c84a4bf20ec18b491f9d0a247c3638bcd2192146c92b89130ae61bfc338826d24bb09bc175525783c6142a923ce4300e5247e92b8465123e3a1492386c724ba1bfc15a8bd10cde2f740ef85210156372a92ec1e31d0a142c2d29257248e247c23292350e02178c92e8521207a033c442884b112222540db835b06f23df292ec40917ba017c656858103ee496e87b82ea9b97216c427884b112222541bc8a68923f0b0c0f18e850a161694363925708ca115c90c8a590e02178c92d891f0a4240f4067894b1b95247e5ee891f0ce2160414c8c61062d496e02e840924b3035c29052579d0a491c3245255941a28ac5f389eea4a70de44e452478c7a176c7748bd0a47748f439b51eb86220c3c01d820d18813b561c789ba9d0b48ec91892471d0a119476a840917ba160402e91eb1b550e2e4c08909129228944ef8a37145a26d44e58a01056e080c385889d1146226c5a28805152229942f884fb197640e417c81e70eae13341c54ed5a2aa3b547c2c19d21ed3a1691d9231248e3e140f18ee9080a160402e872f026636ac63083550162494c7428d9f118222fc59d87f10e1e276c6a989c69d0b277c51b89cb0e0a0adc1bc8e84a4a71924380861d062d14ae295861496cf276c5108a2f146a271c33c8bc716ce366a928c213062d492e92589dd071e2722925d249071e492a7ddc13112223eec0964da9944a28cc51c8da90ed230ea927c9dd145628c44e4924d8d622952925d24b13a9492692489c0a49735644ec5249938a370c6cd52478af6478c5ee524586fe2752921c37f13ad49067748405097215ea91fc37f13b948f61bf89d8a4771d447c2c74b1f0948c62c38bcc9f0b48c40f18f84a473168c2d291fea443003c0aa4f85a442142c2d285a3246648d4230870111662cec68082c71f0948de00a81f6a46b27744e4837914cd478e2bd91e300f62e5a918c1e32442142c2d285a324661d2c91852338bca078400881dd0daa1bcc152523187b61c048f982cd059e224403a807323fa224a917c67912fe48b654288a323624692910c63d0d9a3ba420284070e8e017402f90850de616942d181551a5a00540078253054a18743804461a40e1c8461d8d3483c711840f1921d87a232ca233c6470815078e23381e3097246128efcf31243a15028c2c6410c8e1012668d22719a1119e23384610e8a47d48c2860103c6488453a836d24560f443a591dea4570a6c14a827c9f7f0e5c1658fbea453) (q (ReplayFast.packedGroup 6 0x28a44f692a30b922ee44628cef1c1a1e6c47d85b696cf18d416a80b1232a078c08f857514ea1e3c48f8a9d2556216431a82d50c02078c08f857514ea02c43c7891f153a12e44da8a2d13be1c145bb80091136267487a8a6505324aec84589ca953b0db454e478f90b2047c16a858d14ea04ac8ca80b10aea12e40f1878e90b31d2c16a478f802e0f6c6ff840b0c7a305c5b3918113fa282c51b8a2110b21e3c00481e50586484a8c0c70511362bc4951924e9bff0fcc31a928316cf0db459842d5a302047c25c812b0b3605fc0bc817d232a02c42ba81e307b60b54205863d1b3a2bf4598922e85ab0f4400b860107e6156c0248d2505da251c13ec129064104ae90e811f0b0e145405883f9232a0f441e683db025648646928b67230d04ae8ca811f0b0e487405883f92192146c2c4851507e20f441e6801703c60f6c91692390daa0ac40cb87010586251c13e826f05aa0a9409581f9249628d44ed89c708c20de46ff88b284fb0ac4324863300920a64094827d2496079451a8a2f144211843b4883ca4971c1444e8b1108c248c65bb899aa45b0fe48da521d83c6047c902c5752192479e1628f3aa33b481408f519581620f4408f8f438ae62f42058c11f0aea078c1ed80b11e8646748ca923114ea161c963924b05a6225c4488db323cd465625c921d232a102290ec5751e8643249258f3b05a60f6c90e922ca4970b441208352a45b01d491c91bea43b0ffc963863505a20b2c810885b111a22446d9884f111617248efd28b0035467608f81e301623d0c2b983db233a477c37f82d30ce622446d982450036432490451df8aea0d4c963824521922f32880c9dd13de28ac50689c913fe105c15b9100923f16742d08012843315248ef411f84321d3c08f83cf243a086432386410032005c916840b00ba017c656891f03ee24fa916c2190e2248b28bed17d16424b3a916c219023e0f3c1e888db243a19048d74219823e0f3c10c857aa367170c9618c428433047c1e78017243a08642c08eab236546d61ed9187236a491491f923d0b8619e491685ec96cf2d9c382889d11362d14578924b0e6d4aae57f92a2a50736ac44d8705255536ae5788b57254627c45078a2d1cb62f9a10cc7510b46047c1e78eab0026167c00c83d111b6487400b85811b56016c12983cd03c60f6c10c92e707e218f457e8d9d245f48bc69a9282a5cf1b541ed86490c6607e410992e713b628d45178a210cf246c45428d9aa5cf1c1444e889b1622299438082b508c2401a10cc6d507a2006431a86f3054a349410c517d93be28e41ad917ca5474a8c3995263a4c627aa972c70711362bc43ba87370d6215fa90ed21d023d4b76149827ca5b7409c1a552d9974e270295bc9eb14c6498e4fd8a271412495e27b8be6a3a32e9c4e248db9d56236c9398012a3730784380517ba2f6225264acc950ce54676467857908ad34ce37f85791a65358e1688d6288af0b4422b518b8b4a0b4c0a98fc123b545f65128a33254a28e280ac4f71be5371e5178a35254a28826bdc57b0afa12b40a580609ad30e144e24c238c7a498a479c2d30e0115fe1c289c28a334a144de4457849a0d4a08fc0b103c60b1408f84570972146c86490271ad23f1222bc4570e22115c31d811f0a42033c81e80b108ae4b6c16281e30a323ba42029241210a23cc2bf8c231b0915fe2ce84390afe188c2a04c2388ae0f6c058811f025e4b6c81e81e30a4214649208ee911e6233c06782c51d9a2c848be8cb303c20d2c1aa8dc51af6308c95289b3145645ec4e44c2392ea24f44f58a2711fa265c4d78c2323a137164e08385233923ce7558521019e40f416292b70b461c042bf85bf11e6222c42d88850036179444a84171b8a210c5488c3f202923ce46792328a33035c96d82c507f6409c030834b0e02090412285e488af02c4097811f058a078c22b84650a3223cc774840520ae017c3248a7b126601d4449825106960d546e351818b3e1d42861c6af0ee923ce30085f788023f1222bc0b1025e047c0f183db0a42035c067845725b623cc7748eab24c632cc2ef90c300ea17da479c2c507b60fec813806106962cc41208245047a054444885f7912601dc8fe4457823e148406780d7016a40f4058812f03c60f6c22b85f707f619222fbc2c5204e01841a58241048a22448dc885088af0b142fb860107fe10046e0902704ae0d2c12082451122222c017807f0ff2224c442885b109e223438785c90086046445188a5167623945488b3f1dea42548ac88f30239047e05882c503c60f6c8c084b91e862f345e990270c02115c322834b16620bac172921102a615d42cb80d9023e09042a1918aa3034b74203864725ba101c31e80b124ae4602952c97f0ed2310a941d2a5145d495e96e81e301624b641ed812f20ae102424e9283119e295c92b923319654a0e4488897109e216c03a8851005e1fe4449807700e617043829283113a2ba427d84fd15ee2c44014851302d21c82971d1eb062e0c6476651b9911a46e44494d7b940e269c5048d7b13794b864fc89a513f635ec4dd52df870a271a2bfcb21063615fc8f552dd81624b6e16292c6a2cf1b1c8b352d9858a12b45ee90270c020d2c5988fc502a6165c1228241238d4b167208a069d9b15fc08340b181623b3490086472589366603e8d98a5af499429052cf9b3e) (ReplayFast.packedGroup 6 0x422c969cc9313314ad61c9869f10b24aaa8f3d0311916479a34bc58302e61a5a959c0df12ed4ac62aa8a3ca4ff03cc01d4f558586182c17485d70bb24b4a698c54508ba14fa17bc41705ee34c21c9d27f258e0e4c2ea868d1eaa182c0fa81f3209212449594f5587261a342ea927f258e182c0fa81f3209212447aa8d0111213d5696383930d1a175430581f524fe07cc7aa92698baa34927aad04909223d5495892b524d2340442752b59a02216a958cd0111294a7606b92529eab34044254f1594de224276bc5cd1ea929561008ed6872749fc1c9929d146d102658f89de872749fc204927f0c864b1c1c98a5513da276c5148a2f0d6226c44bc8901228a349418c90c11332024c67f835b06fe23044638c890ea6047c09283bb082a10440d5896e94ab1c1444d8af114aa3c528a2c2c31a4a175c2ec85f925a6451278ad2430e6d295644d8af11aca22745888d350e410e4e52a8705113a228c44d8b3b16222a445789031256a0e4c51389c3056e0e3c1ad8f150e3d0e4e9588d070d620edc0928e8d11ba25544dc8b91082a10441c989bd12de0afc78184fd013602847a18119225e261a963c5ff07154ad64d689af249a267a204ca2b146a2774518837f081149fe3758858a3bf4b7c51b4d73a19215f26b6c50b0c86167c2d285a30bf217642eb86ff0b7e477c93f9201256a35b41aa92c71ae60d4a96dcd511c8227e2963c1530af200f49714d6d8bb21bfc6b6840aa56b016c79d836702a6484a93fc50b0b3e308c2ba857306aa409c1b38353210a35ce1288299062e036c93f8a3513fa282c3908d731c8149fe382889d16221c8493f51df8b3e477c0a98f3b069a0d54963920125694b3e20b8be70c2a13dc7a152c7a1924ad695a8a29146a26c44f689c714161c8420b88b3191230fa95ad2b70e0a227495a8b110e424b1a8efc5a50b4601d474351dba3b62a22743c01320160b6c7438e8918822234445803f0b922b8c8ef5059a0b2295a611cc2306994b1e51592c393de105c50652b591462a4444e8b110e4228ac4d989c90b9230fa8e7c48b0b05308e2ba850a90b302c43a888590baa4ad2594c399072e004242cc7510c864b0c2eb85d90bf2216451b888f025e3f942c380b524ee031c5008be50ac6456c72d4859a58617e42ec85d70ea2190c42c90c102a604bc7f28b270b0e49dc06383770ac6456c8e74859a5861d44321812f0e1e226c57888590aea304c59348598bb2175c42c807702a62ca459348598cce162c2c38cf710b2308a961c75101624ad6945860a98430b4c610528b825e07d453a48fb8e12226c57888faa5072ebc39a5253a19214923c7c2c502a61e3c5445239a4ee148a917c15315123cec1a68583219205fc916c4af0b3548a60078e86a0430b2c8104f8f8d963e3a911c7650a893fb60098c411fd9487624786c90cd948666518b90a403147429280d50ac1474e162801502a62a24067878f0b0a46d60fa8fc4a31344a442c51819e76432282cc48b00ed3c2e24580129adb054c6b64ca780be329a6b6c5d70bb201d46b64c238bae17648e94bdda422484a42cc1e30a891e3e2c184af204e102e598835105360942204caff1d19078e2eb85d90075047e51483b7145d02c61c5863b0162078c285811e8807004c0a88582823f0e2c08f84090b0e12e4201863d081510261c584030812308c8da44098812047c25c81e32192146c8be4409a302100e31a838b88061e3c1c5811e88071e3c2018bdd023e12e420480b12402160c00b858d10b2055403c8f0b0816119429e8a7520b22f44204801907b6305c12a8867001243d40f285f115f921663c7840317ba047c25c8409016248042c1815114ea0db48c48f0b03c61b9c42c8cf0a4031e3c2019181816230da1c5c4b9071504ae095821692e705cc2c144038f1e047c8c084032402180400c83cf14ea005c2c680b10b06055403c89730c02095425c800921e948260049212a3d30dfc72c51e793b2277c4eb8bf9136d46768f489fd13b64ad45055195934e281c50489bd0406464a8c3d1e91b392d9e5b38a08a30b3a1c0089209223d100e300878f0162047c25c86432392100c1e6858302e60544030918106da1bc4373885921e946063c7811f0972190c8e480b124513d0e4d2820313752d9e5178c7113f51e3e05881e30a162d9c058811f097219048c280170c8e012477485872192146c2c4851503c60f6c2c18f4322fa31840aa81910f1d45f67e282c504da4b6a7a1cb670c82191c774811f097241445e84dff8b822e3a6e6d25313b931b63638a4496cf078c8ce80b10a152a762e4861491f74b948e84859847a488a233c03f0076150a1c5c64108cd02c6058811f0972190432391850816012400b85150b12146c3a6838b0b42373495f8105032e31b21c5c11f0162190425c86470816161c864851b0b1214548c28017009218ec2ba81e307b60e2c8f392bf128e065c3c7c12922f90e2e08f80b10c8212e432390511e850b564e689a313d24aec4dc412b85324b72058d19510b2078c08f857505aa29d4058878f123e2a7409583d1079a12e447d840b08ca18f41c58a2f146e28a451089b10d6221b469289c68717305c1ed92ab1402340c5bb84fd133a29041c548fba32a21640f1811f0aea0b5453a80b10f1e247c54e827f04ae0fcc31a8b67120225044bc8a2f146e))) (q (q (ReplayFast.packedGroup 6 0x358c09580bb1709358e5448391111e09341688d6306a2066c0a58d81265d1b8e51c8a25146e2e1458f86e313bd4d3e05d8abf146d2e1651c8a371b5a2faa371cb850cee36040be87ab03ca1b8a5c2ceff26a24cbc9a7888f091e2e129a8c15126a235cc1228c2106a20b44447535182a20b145988351033e093444780b30b0605f4916534fa65e44b4447824b18414d361688350a697091477f8e431842223a14dc29b06994d2605a8c54a68f21cc9a2c7ed05fd4d0e11e834aa6831f9417c533f89ee26ea99ecd810d96373a479cc7b11e54cee6308544a6731a3c058933307654cde82b889686db0db412292250dfe0d4289bc1b7017d3d066e4913711221a4c6c0849121923d02999c48926654cd6044808312ca105c2275313a626160a999c6f1097d4cc603b8494a65f178c90e932f002141fe0f2907ea24700642f09122a65f1b2c1244c598bc212441ec8c591b754cb62f0849111554cae58f89d6a6532c7c4e65327859202a41755325963e212a467c489119d48be0be80609c2b0b4c9178e15001d3c5610084890ce53bfe2f08491243a3e3c201441b80c2409c0be82ec84030b1477f8060823f178c7c7801081771bac05d8a290256192405887511e2a28bc358932513b61ccc4638753023e161c397851d06aa15545238998823f28bc51486b10e662304644811f10c626c487781fd0402276c510844113fa30bc4fe86b10e66231467788c11a72230c4bc8941120209a43cd8bf10ec21de471487971be60afc3ad83e30836144462880bea64b1d449928587025d4c9605d8a291e2a28bc3588751136204ac32490ef0e66080446088c510c63224677811f13fa2884617844112f22504480812f14ea095c991c79b262b16d43ac84c5261320a498b4f15817604ac3248a290ea202c498489b1262a276c58188c1118a00241d987e719de29d437392bb1c86271c96982c306320b9c17280c704da3c5298ac12b0c9202ec3a880b1261200241d98a750dce09147218a6f26294c8605e8116a63f054479d8d72a26f372444885e1226d37262f182d11b914c76169922e91ef0e1c47b4c5180a61d644178c50a6371aec20f861098a3292c2758c50a63313ac2da5317949613ac0d785b8a62b30844485313919e054c44853118d062924972530f9d361da434c5213a19243ca05dc12b0c92484c05d92b50ea2161c34783b2a32f432494e80d7232d4c2e162902726014ad6348848909e60fec2c284be9943095c03048cb810a021c1df436fa192091498586708177484c09586490176287495a88f9127225c42208a2b06de1274382889d1136229459d8d4d16222bc4677871d0e661cdc72488ca86df0dbc51548cb8d0a0a3c650436f8e0a389444e889b13ae2c44578873706ee15fc1658cd9260102ee09592130c921d4434780b1261202ec382889b15e21cdc1bb92d906de491205dc44101762694382889d113622945a28af119de232a986c00f1d11232e4a889190b821ccc5ba86bd119502ee34780b101752d8e26285b481774c2405d8b62a61715dc1a84b638e0a389444d89cf15e21cdc5d3837706de26ea05dc5c10e0a1dd444e88a31136229435e8b4515ee1f245488af119de2d8c9768de101754c26347848909e6162c25f48cb8b6e16d44658781104e13ac1f584a70bd902ee39b8b750d1e11041c480bb07664c1e244877189e612fa1b7c2cb260235fc1b743b380121cba05dc7810ee229d42db8b7704ae0ecc00f80bb03ce08a2982c82709d54c0e1488670a6030d341a5814b25e94bfe5378896a5fb24dc2f752fb914a33bc44e8b45036e419c2de84a5187923262f088c8a5f3080435e9038a5cf229c3a9889d168a4b9a97bc9ff07d6367297ac24500c14bce1228e4314de2252978c89d16223dba977cb111f554bb601b80350c294ba653a90f2a5c7122425f4755855a1d52909c12b0c924b8c50f89af242645e444d8af125d2161c3758b03025e2762974c89b15e228c451387330d7a2dd447e893d12ea110444e88a516762d145888cef1d3635347d58ca180a61d644178a4b09d6232c2dd438b87b632841c55213935e289c50f8c170e0a226c57892e9160627649098b2e9c7f1d640e38e3ea4270b141b583771ad240cc593814b02a6484c975c26d06c94ba6382889b15e227ec51887370e661af45ba88fd127a25d444e8b4516223a6c97288f79ede23da973c93711514b961f586830bd94b8e0958e11143a2c0442c8a2b256b2cbc1bb857f24860b0c1b59033164e054c0a58b43025e29d42c3826d17b94a665a28b111fa9482640680449d4726ac64889c090b32c4461d439393ae1ac44ec412ba53228dc1c992c70d3e216495a812a98ef4b8c751412b945a26d44ef864313e21c3c44d8a652576272c4538753114a2cfc4518a9111ca1a7c9638a330b924564095872f001212748a28355129224244c0831905be26742928043036e303450090951cd60eec08d82ad18ed04ae161869f0b1629d42c68587001207d490490f505d6005400b825524ee04ac14d83169d4707d453a8ea2a5c709dc34a85d503e600242449048a5bf07d453a872ea5bb21e4461529987264b1c34f885925324ad62ea860b03ea07cc53a90491d4612240045299a56a0e4c34f88590c8628a44ed89b1145e4a641bf8e8d118223143f38c8919de4aec09289c703f2) (ReplayFast.packedGroup 6 0x448c0588365049e106c00a82c7265e169469f850b23320c8220dc0470c92016c80992b8849f09bc02d80bb0d8e245c33791852246017420d874b049e4cbc2d292470af9093e068805b049e1f0403a857d0592167c05980db01e61c1491a889d11362c445328b5714ce39044fc91f7139d299e58f89d0922f4614137805b2246106c05880bb0e961b1c37f85e314b202ec32489170e0a011c44e92b916223c749ad800f01960e8493a491780b607dc32480bb01a24d4c17591e125fe05c438280b3113a228c44d80db152229945ab8ff71c8214bc4fb89f9134a26ec37d891684df106c058933301764c1c382889d1622461420d8a670d8e390c3a5826e94cf1924220804701761b1c72182570e961c1444e9185083602c42df86ff0bc2296495c8f1d06ee2c449ad8093001e0e8438383211dda228c44d88a5120e1ffc3e48a9114ca2d5c054857d0b3e472c7fb8a6725114ae605d850b1abe36bc37892b89e3b169478e5307a30a106c05880bb0d8e192498380611c864c9c4fb89f9139e26942e087051146226c5488a65257626ec1618319205e03cc62c8896a64f02ec36380b10836192498380611c86095c8c2874b0e0a2274588935904df4874337866d24da09bc1368491264e4d6e9928892a64f4c9c00785a50af94d6605d874b0c921c144528cef11362d5c532889d16222bdc5a284410b7e1bfc2f0935325fe031c48383191fee2c8c27b92352656481c56492e5230f37848554a6789ee3c1c57b8b2319de2c445a28a67230e4cac903935925ca0f8c2f588cb163e3e5c00e89a0a6b313dc7838b232656481c56492e511962c7c7cb93510e4e268297fc89323db34544255185883602ec3a586c7058a4bfc02e815d00b60da40a5930b04023f045ac8377073e47b412691db091e1244449889710b600bc03f87f910a200ec01f88950e0a2b8c44e889b003646145888a6516ae13dc1f583e30d322b243bc897b19f54bfe162841b01764d6412283672672211497f80d919d54d660589333a666018297fc41b016202ec3638649260e01848138e43048a4ce497f80bb0e96192438288a519de226c5ab889d168a110420d86c71c8609141b3933922ca29bc82c889310b621440398075109e16fc9a992e5223e4d5e27b9356883702ec3a5841aa6530e7c8d48013001e225a20dc41b0c91308e99489ee8dc703d401d441b994e02ec3638c2308364d640be817f26b64874337866d06ca15cc17683210a164664809441b994e02ec371935900ba05cc0bf841b16b20c829acc6f1008e329c05880bb0d8e459c2cd85e30bc2122433890db0a16357c6d792b98abe11aa611c0bb1846329c89186c726b205f40bf893b06324d6c337836525714d6e37f85e303ee48429accca722461b1c8b3859b06ea1bfc2f1848903ee19c4175824f018e01d2611c705113a2c4465386e3058a02ec363921122ce166c2f184890ce2092c86d88d10a16308c2d283550e422d529abcde115de3a6c56490aaa1b71d0c86d8582a6a7167c2a7846701ea34c23b5c76b1d194ce61228c20a3e3054c03b50ad8b821eaa6baca5b0e5d17ce1ed85f29ac70b0c70c908b1c1616742d0808e9ac322ac9094bdda15a43223c3cc6313950e2e0ba817705cd0db66b091f08257262458f899a817702ec0958a370ea219245128a2d0b821c1c44e88a5168a33bc1c5836d0b0e14742aa8409992626721b6c12b017628945168a370ea21924383889d168a28041b689df08124ce45198c2f1ae910263a8935317b90db63a8840906d6358c53a85730aea1e1c353836ca6ab13f405f533b8d662a52927ca91197545fe2aa903ca29f2fc4852ce29229e29c278ac40d16b5233e34888ce8dc707dc0eb81d31e29102605d84090dc645fc9a98355146e00241b883730d4a42940589103249e15f42928c6101aa43dc16f899d1e5a1c140db88a70ea60eec1888e58a49f1b8c2048009017604ac5128a2d22fe4d4c35280b10de212fc1b9849d267228cc4ef8a37140235d44f8876507d2493c99d857c9aeb1c144518a250b8226d41348d74a6a7162c004517f88120dac371c4090dc646845eec0bb13be04ac5128a2d0b8228dc2c38a751402095c382889d168a2f7461786491aeb1c144538753114a33bc4518a91129224244c08441136a45649a79351036a0d642de8d7507752f7651b825713be1c6c5168a010e0a2294677889b14ca227457b8a250b8225244848981136a4aec4e58bdd07d64bec8bf8513133a079405a91e097bb1e6c5ee4d7586fa297a5eec2c3168a1df443e86891aea17bc1f181e50052024c5ee46e3881202ec371878723431bac3974d638dd604ba3c3c0bb1466161c2c58a75017628040958a25146e1c1444e8b45185e229c3a988a519de2bdc12b83230e360b146b1878716620d441bb826d1f8a40a405a850f07761bec0db899d063246823c3c0bb145a04ac51283231402095c51b8705113a22946778b45185e358c2e081330c921c144538753114a33bc4518a9104ae25244848981088226d48ac934f26a206d43c383bb016a0ddc8be53518eb24c229a7c6b3264618429a5c24103de43d26b1c90913021e6c0e346e38d1e358c53a86e72695102605d934f1166102466c8a3888131b8c05d8a39269e22cc2044b8580020af40e292908dc704ac05d8a25145a17049a788b30dc6)) (q (ReplayFast.packedGroup 6 0x362c2be4255a1ea176412a445d8baa468c33786570c15093e05d874b049e02ec22e897318be245c517827f0b3e28d45148a2110b233c442a883f0cf2282c2e08979120227f427b8c3b1c8214b42db8cd51166027c0c3886312ee20f40f389b0922f1bac12586d5073a3e3c48b86709e83317c36a839d1e82462c74ec2d3230125ce05d8e9d0a1520a6247882912e629626b0c48f1ac13a7605d824f08ba0e741cf92290da613041bb8a35145228842e08979128224043758e9d13fa3a245178679187622bc45988b7117227b44318d39191233bc3a992e5107a26c40f59159264e4d447cb8a0a9d3b1bac05880bb0de2093c22e839d073e48a43698afd146a28845148e89145e3a745058f9b056a0dbc380914f0bca45e48648061090215ea8bcc3672695453e1eb83d5243d3e6e1ce839f24521bac7448a2f09820ddc57e8679138e17044bc8941120230ec66a88b30a021f9c67d4e9d81761f7474e8585187622cc431883d03ca3f14897924a9d3b2a242bd87651f353a262478eff2625117605d874b08b920a66c0921c88bb093c5148a210176117451a89fd0b82276c1ad87211166218c97288b719de2e7469c88ad128224043738e891abe282c62d84f718aa0fa41f187b71592026415e875710524c62744c6e70dd628d44fe85c113b60d6c39088b310c64b9445c8753116e33bc59d8c890fce25e44a0890106ee1d0c0e289b125763a6c4e383a3074248a42608e8922f245649a881b507753a26247902b194e15ea0e2c5c10e4222cc43192e5115a1fbc69c83e9157222bc28685130d0a1bec27d8333066205840e2914e98b34aec4e3445d88ba093c51a8a2113b60d6c62188b719de4a941ed864925624b4a477c35b16221fc47c083310cee3a7222ec0bb049e28bc5148a210b821bac05892f710d611742d28c5f265e192495a836f11de316493780750ae6419222ec0bb049e28bc679824f145e1bac05d92f70fca02c437886c713b628a474490c92256390c44886491362117495d89c707460e8491452e38ac2148a744c8db25c63a2297bc9db1dee28d2956c2b7100a140454a8d5092e325c4919d33512b93a8e61d8a0c9b3b0044009885095fb0e6c285424f9b3a0c8c1278c1701761d2c751859f19e21c1444e88a3113622944538b4516222a445ab8cef0ea63784324844124662bf448289451456288c4ff8a0d25ee26cc3cd84f71c82456456488a90eb24ab471f48a98cfa22a257ecc3b11ea24d450e89ab13ee2bf4502915909ee3dbc2da87210e3a2b24252826726a148ce999870499e30b1405d87430b3e16942d186eb01621bc4380923307ae004c8c09201097e23bc813823d19e146062ba9180a673293c30a5307802e1252751c0bb0e961b9c6ce824f182e441c3248441260e1c1444e88a31136229458887c915222d5c677932726664ce447a896d126a28744d58a2313ee281475189c122b2080c27b87210e3a39b482a8f6f0cfe4d4299cc0bb114a33bc4518a910f92227437391070e962164482894512fa28ac4ff8a0d25ee27244d982030c2a3f6420e90d712f61e6c3bc5333914a33bc44d8b57113a2d1460b8a1f144e28c44fd89af14124b949ab5327a20e2a346af8d31073a310421490a7002a4c865448ca70f1d4c1e16286e7220e1bac058874b0e0a4ac444e88a506422d145888b3f12224c1c98b80b5230a4a247ea929ca62f149448382e903de4322983d107151a041469852f38c2a0bd43db4f9b9e3a14f48838f9aa5cf1ad43c052b9840a0be294eca05138244ec4c952899392283489d899aa30b4614504524b8a2e4262910c9d713a227348c68be6960b48840098b04a3ef0adc19950138b3e067c0cd8f1d0b0536761278c1701761d2c6ce859f20261c1444e88a3113622945888b5719de11841378de1120a25145158a2313ba28c44ff84f725ee1e6c3db852d057a0afc20e89b30eb609a43bc519787d2340a8c2c997138a44ee0db800c9b3b093c05d874b182e404c382889d1146226c4528b4516222a445ab8cef08c224144a2897d1456288c4ee8a3113fe30bc89d8a0d1b3a13dc1f483e30f6e2b2415e82bf214a1d5c4d9882722b24c5a89dc24f01761d2c8098705113a2c442308a31168a288c4ff8c2f145625f44a28905114a33bc59f88a31522305c28583770c92110469892351366036c07d92e722b2266c9a781b726424d42809c24f01761d2c37580b10c924ac49254f1d9a62488a784c39d1b9201d2776c00f00264d6a744c57d248e362e87b852488bb02c46c5848f08ba160c05485229a7f28ac92b89fe91b7178424888da9a57288c55c89fe99db054c6958c2094cf178c676866e922f34cc285424f8dd6093a1b7c05b2539093e1278649256a0dbc477d19700c10dbe05d824f0c9202c4382889d16224ad43638e4306de245c958852520ca499424888ee922f1bc405d86c71c8602c43a5891711a2142c2d289130ae61784937800f26b5245e32492b101761d0c141912b26b6244406783210a460b2489d83a108ba362c007436f9c864ac4162930b204e091499c836f06ee0e741cd839f14de41649798e891db61c1c42d801b110a039410187c19136299417f424f8dd6093a20dd35b01961f049ad82c90afa02cc2cf80db04de39042998f0913f109be5338a0c849f02ec36389170cde48748c2826f00b6) (ReplayFast.packedGroup 6 0x4bb4916921f13d64aa4746521fa43e27644ba8d35247a0712916ca1f248a3a3290fc3e9149319e4524897e975b27fc4e789fb13ee28048a286791759487600b8104a3ef3d2c29881f9107e0c3c15a88049dab3b544e751f38a7a1d9484e51cf941e1ac450451ab93d61ac44f85169a30628928a2c9fb0d622802850c74d023d42762bd909d0b0541064e387df856e0d6c7c083790fbd38f671e8a0aa03f1aac0f8860aa027136424a4eff944e271495d89ae9def06dc4cb4c2b86f230aa744c9b713a244ec4c44e8780f646aa6b6c3a10e8d316603d8017091605542c14afd84ee05c40304acd9ce23a3a3e8c3b907760a040c287d0922f137485046978722329c24883910d2e448a455c249251a01d2379c48f1155106e15b904084ab12248b4425393ba27fc50689c909ee0adc3db424f897a15ea08fc0bb049e4b1c08f82530e96095462f839d122e35b212ac24f04a6047c05d874b0dd61b9c12a8afd0baa407c77f866f245209348c542558dd602ec3a58e8923ed094e05d874b049e047c51480bb04aa4b1c51a86430b3e282c4ed89ed04a627f492b8ef7107d094e3a186f30c8627b42cf8a0b082e317c36a89db1362159420d8a2f0b922a4c4e3825303f21854435887110e62a4464487f10faa33bc5f38edf1c1a1bec281835b12f2250448091b11a9a1a045f887af14e208d45c281ce84a70a9469286ff0bb217e48608253019e497212ac0bb0e96047c51a89db136202ec58f88b30fce10bc12a9012885f31645144255823e28a4127807d04aa02ec51a89db13fa2c7c4598b9d0c8627b4285842f24ae282a12ac0bb0e96047c05d8acd2026271c514824f258e095451785c913b6190c4f689b11d0e282c20b8a92a027404c28583a32451404e1d0850a9d0f047c4ed8a3501760d6c3738acd1452093c9638255145e17244d88d5f06ee404c91483a1138e0adc95d87e50fd22c443f88a910e460cc43288c90959b02ec369807d00f6047c51a8a29049e4b1c12a8a2f0b92276c32189ed13622b3450584171d0e271c549d2bb152630fa743c07b0a1633c42c48e870e0247cc69691ce9d0f190c2fc90c1019e148c8f08560959b276c6af8377074a386c7ef899884ab190c2ea86c70d1a2b643058d5f1f35047e12780bb04aa1d2c56685a30b4a167c8a2870511362d5c74386430d1a245c08f8013223e003c16d889724ae222a8a2c0bb0c864b1c20d8e8781761d2c96387431adb35b46594acd849e095456680bb0c86451490e8afd81762bf432192c71966175c2ec8d6d23160e740078e86a43b02ec127864304aa2b348a291f7959a32cc2eb85d9233b4c8403b51458baa1b1c346901f1dfe19bc51f824d228a462c88f800f05b61c144458897113613dc5ab8be6a3170e7c98e8072a28b2a347f64acd81761d2c05d8acd15fa190c9638cb30bb235b48a291d3073a0e7c743514f8d462dac0a58d72a28b02ec56685d70bb2474c03b4acd8baa1b1c346866f048a484a51fc5d52439095605d874b04a9106e2cf85d50d8e244c900425581762b3412786430b3e4b1c37586e70e86106c51f82550e0a4adc44e88a3113622945888a9116ae33bc611826f25b6036c8a2932b0b924b3a8a2cc2305860c5c0fc8d250b7e46749958e1d0c2928fe5158a31136627bc50685c9082e1c3c451889b15222d5c30a8c3f0a6607e44e480db05860c5a12ac24f01764b1c3218acd0dd6167c382889d162209547cd860b0e421bfc1aa90e084ab02ec566824f0c86167c382889d16224b1c37586e70836480469282552166175c2ec8561147e01d220dc59f0b4a168c2ea866f0cda0924248857324021c1497f889d1136003c5888b57047e106c8b34acd81761d2c05d8acd0a153e6e0fa90c924013c764eb89c306b647da6c5c4af0b052bd64e78f431ba226ea56cc6c70d1a1172566c24f0c8602ec6c58705113a226c5888b5718462b3491a83a1085e34fc1374acd8176093c96386eb0dce362c321845d06ee2bd4566807d07421c1444e8b111846226c5ab88a315224cac3908d350b92453c1aa87051136299444e8b110af62b6478e870101b60ad417d9036959b2bd46c580bb049e4b1c37586e70c861174382889d1622308c45188e5085e09bc4b8870511462a44472889d16222bdc99587210e3a105c566835504ce34d433f85c917224bb430a86b50d6645141d182c30e0217e492d857c95eb362c05d824f258e1bac373864308ba1c1444e8b111846226c5ab88a315224cac390871d04ce34d433f85c91f3601f41d08af5229f4b3c1374af586aa1c1444d8a65113a2c441bb8ad90e020ad4164903715ea0bec2c180db1e392b6637f85d70bb217e4333935b15b20baa7cdc24f0c8602ec6c5870511462a442e492ed113a2c4461188e515ee1b9c378842f04de25c420b8b8f159a185435a86b31f3645161d28f4303063e543bb4f9b87460b0c38085d70bb217e421d8eed242248b4270442f8176404c1d28fed1a4a45142ec83190ac610ba6c5c377049e190c9638cf12192362c51589dd136627bc387889b114a229c5328b3f0ea64aec4e48f9b133642ce16190b29f3706dc02183bb023a07d4161929e9b17093c9638cf121921bac6c581f5162a48aa6c5c24f258e33c437586e708ba2fb412a4cf18afa14940cd90f684ab1bac864872103ea0d5412a860a92e7)))) (q (q (ReplayFast.packedGroup 6 0x231469c8b9d162233bc62d852d0e4216d4252841f06c242aa8e2c711238a480c18d8afd858620ae4158afd0af9480e0e2874d269e475c2ea86970e02380488151d7963e3e964568fa515e20adc92d89caa02340448e2c55915e5404650089cf06fe1cdc4628cef192626327d2c8b3115a2bc492d8e5b146617243dc4ed3863e3b4a7acce870e8d3d5638081d50c0d3b2e93e89f31376263474987fb185b0adc6164bcd881a138c2344bad91721d4c6274afd8b06329c25790af2022166a0e2c74d03890d962ac8718838b2bf40e2836506360c7c7d2857d0a9a188c29f4afd838a4c9c18d831f25ed0dd645f8b02838b4c9c1b28375038920ae06c82e705d232b457e43ab84ee01821bac7110e3215442a683751f4907162b281c513ba24144a2897d13fe288c51c8a0d247e170427b8b03118222fc4628d39173a1ee43f88cef1baa022c29682b7057a0afc3cd80db083a107c4e48b21157a1d7c3ad829f0f6a1de41d58e8f06ae060c19a822d0f0907161b287110e3207141ba92f68bf320ac27543758afa036495f41c5a66615641ba8909129226044ef8a25141e396c4f88f5906b6170420b81c506ee2b921bacef924dd0366054816f01b10d9699385f90e220dd429f853d0e32036c206836513be275418d89a1136e0e14101934716b50d962fc871106ea1c6429e8ca7215e407418d91f306da10945e68f470dda1ba425a859b02fa484447181e506ca075c33792cd08c222cc45688630fce2bc477f883d23890dd62fc8ca7215e1c542a68375139e27744ea89cd217a22bc4ec86772246365442582c905ce1c0493b92231ea90dd62fc85510a9a1c5465390af175a480c1ba8a39121225244c08a251cb227c45c5c35b03890dd62fc855106fe0dd451192071d96264a1bacca7215e17e438a854d0aa2480c5c5854d0e2a0dd48eb4b8b994e42bc2fc87150a9a0dfc5d6835b163e36e445988ad0d6234e43f78b8b151e0ccc09993131b2a160c3b284910a8a49dc01d82c911c54c4e8d5893d12ea0712547c2b50df62a3c173520385860b9c0be80d9002e44a4080892308722af414f9202975b17e42a6871506ea2eb2880c9770a5917e62fc871122022dc497bd33326264ccc97b8f58a20317e418f87110e3117e699987150bf24404470895913a2277c4ee89d51bba4cd46cf5101a2024cd665390af05860b9c172817d246e03622fcc55924de15649999101266a0ad437d8559194e42bc17382e5016a04840be80c70a1e2af42cd88311a72074425c8b57116600f492a85f908c14cce99989cea69f3be44ce5335a6664cd49a78ef914454d3e9998ef9141a4d2e63989eea68b275c5158a2d24862654765932aa2034ccc9938f592202156497b4f59947228944e58e5b1eb14bde77c89c9141a33f667e899aa2034ccc99392f7056e440499aca251cb627c42e083e9256d44069938ef914461704880533393fe3be4500531391c2256498989d0a64f275c5158ef914594c4e4ef89dd13aa26dc97fcddd174d3d6658f85c1056e3d62937d26f13a94bde4dc89bd18e62702809c0172026160a96dc101205d17d696385f4a56f3c342864711823e1d3c388527189ee2e92916cd3918a947de4fd8e41141117d618d85f51a4947560078850a38b48b45124fa58afa15ec3b291d49eab178c84e85450cce137493845af8bb216ba6cec07300ee01d458245f99192316421e45f58bf217d47aa4c7d87d227c25cac27304ea0baa572cb2101b647da49dc00f1b391c5e0f280b5234d1c463888a2b023e1d345168ef913ad1c465ca811f0e9a191c02486410e2227c44ef8717256e283c20b8a0f136a42844e58fbb19760adc101899d10e603947d24717823e1d343888a390c82277c32389f10e2e22cc58f4717940228941f489b51a721f9c28992bb016a4afc4e54711972a047c32086470e2227744f78717256e283420b8a230b8226cc8508ae513911c5e388811f0c82288c2e08647172a428488091f30e2e0dd2388cb95023e1d3432380490c821c4495b893b238a42847dd493b8c82191c2e08c7d13a226844e68417214226dc49d8d9e98fb01248508fbb25b631f4700898aa5b7269c4de898f1d3241fe3fd92ba98fb0dfc20b907f133e261415b8c7ca0ff105c2e08e0120fd3eee06a831f0aae3eea967cc8d05fd4ade2a491f2a53f30140729345108d41fe549898696cb0fa45b282b50f6e217c4188ab920fe14425b2c3e905ce0b9405a81e516c94a360e8803c8e23047c32086470e2247cc9468ef913a94a363238ef924df27444e78c7313992b965e3893b991630fa1bacd95214224ec3b285830af605cc6538d8106ea07dc5729048a3e747cc29f50a18636428249dcd95186e15148ea88c9213a15f493b8489194e166c0bf893aa143365416192bf0e0240bc2f09276972b047c320864721421c4437580b1172a275c50e8a2d144e27a4515867906b63e0495288b907d21d4c4fc8e99147a26525cac11f0e2242843208c170c8e2e544ee8a39146227bc8e08cff118232241db8b8f081a14f45064b958dd602c408f8711214219043238b950a4602d493789b513e228945198c3b11661e9c51e87e3133949be23088ad15e2496e6b2923aa497328c5c7521f8cf20fa43b4cc3b0ed2366a5cac11f0c82428432391ad175a305c23088b3115a218c6448af1172a) (q (ReplayFast.packedGroup 6 0x942187c2cb061d2eee5dd8a38a6b303cc0f153578c823af263dcc7b1d754d1e1cf92fea653475497f893b1e133c2416981531f814bfe0a8845725bd47561ce91a9073e004c8ea52df80f216948c592c78922100a784c6dd04963c242f092bd892219d2855c39d2651428e24786c9179e2ab403b4ddb8e6e1ccc1bb86af1b9135ae18e83649aaf2d5400782db2626004c008911f2016214403f87f925fd1e2e07480e7149908b615b8dda81772bdc588878b18b5016602c89db1452282c4fe90ab017608b42e085c91f3228845178d6b146908b65058a37017628a44fe84f706fe4af458188bf11821f9c5ce852d24f20b0c2068e4101b62314677879b118e1d4c69c8565267a28d411690a30bb2355c18c902e9aaf26642af8047036e355a851c69f0c0e428c96f422d883a1fc44fe84f7128225e44808a211baa201415f82bd14e21d6c5f887b306ae3a3c19a8259045a0ef40d78976a157016451490ab0b7e17042e48a21145e4b1c6929346a58f1a5463b8d6b258e182a9a3c9db146a4cce58f88b3264f1f9c93c50ab80b242ac9a34c27836e30b4613800ca59713542bd5279885e26c2878cd9503ed42ae02c89fd13b64cf45054ebd8baa3af2808c86b187d016602c90108fef13148c340598fee16fc02c8d252155016602c87f69f3317342e585c10dee0d6c39088b3116e34e45ce8cef18b62c8c62a92571e0e39042da80951f32001a02cc5c1038a1d346cc8d430e9e4ccc93c864121e24d5c02c50f1a596283202cc5c124f21be437b901f0c820164482897d128a28e44e48b03174243c4460527994463be451247f7838a1fdc4fc8a0713ae13dc9938d99145a350c58188c1117e2e7472080db164249e44e1532793f2275c503933d264d40463a790108fef07143fb90ab063627444e7918d0e9e27743a68d991a862c8406d935d1c8142ae4db89d1139e46343a789dd0e9a277c1c28ba521551fde3fb9358a6bf49a4850535d907e4d3e57b8b11100a3364547533d89ee2c7c45988b71a722e743dc8cef1646316c62a8f071d8e0afc15e879b0b6e29c40db8bb18f2202fa572cf65163d1fde0e2874d0e9e36646a18bb11642036c5728a39247e1fdc0454ae59642036c79982c306364b2c27b933d0a5e20fc5888c23082e2b9299ec6470e3215646018cfd83a2085a5d8cbb119fa49c618f83658c8e0d9267ed01f19fa283451c927113dd33f6965933d056e4d725d8cbb1141a28e467e89c897634d3c96584f717624d7677c89caa6b31d343a79332a6af0c6c7998dab042d4d4e0fc8f32a68f1d2c51a533d89ee1eec40287d5117e495c58189f0a66b195c33753278e9228aa3c3c78713394c4e007801326254c8e00780130022222a989c011112d4bde3a789dca5b7175434691a2a5973be450748658a021074432500d806e40323bdc4f90ef5461e010918699a3122c66850dd802a4372947c015251d3c961d08f249fdf068c7f750a38c86428a94ac4f90add45ae17d80e901ce45aa71fc8cb1c7d40366f093228ef700843bd4c519bc23142802cde120190076802801ca35f46bc28e4e1582a63852668c39f19a1382627b8e08a1bb43740ad4ba1883e2e82947c2cf25b51ef601187bca4e70b142054f258dc23c920edc5df03b54476620911c9fdf01e47f749838b4e260a85bc203216d3ce61628f389053168c414517d80be45f2937c51b2595254e2f08952a2b317248ac42a180320a8284fc59f213d433631e90cca4b70c8c6cf4d638632358a913c05b26793c2636e8f08a25744ac1c851e98346489a622c5df1889394e1098e529b7b178c6de501f864647a27ffc5d9203d3ea603e8ffe894312847d4502d8a3640b24adc5d312b50cfe19f92949fcf0f3c7f3405584f601527bec37d035e3df28ebc085010e0f02731c6951cc541fe3ea852ca09317047cf4eff8d6a081c8c94a3f8d1a28fa6b5c5d50d2a31dc3034afda51e270a0e2c74f038920ae3d7813e8d2f35ac4f941c595fa1c5418d882b038a1c443a68697259a1c440e2882b15fa1c5434b874d0a7e036c18f831b1dfe4c9a34bc69703a93bfe77f89df13b226dc4d0838504064b3c7464eff88ce38048244467933a39644e589b520fe3a4a0eac53f0baa1a343808607015e07542334afd8e9a20ac0e287110e3215446c98fa51dfe277451c91c119fe23043f38afd145640964e492bb13653bfe38881c510561c642a88d930e9a3e9477f8afd23cd3bfe388882b0e3215443a693450e22071441587190aa2364c7d2902515fa36e66dc8eff0ff64aba824c9971b731ac46dc50258e2220ac38c85510e9a267458f88b90ea6313c57e89ca9893140c6244dab83e6409267dc4b90c0920ae6d589dd145627fc50684f70e9a28e491f8b0311821f9c5ce852d083a107c4158cfb139120ae6d5874d1456283451c89ff09ee48fc5d289ef1056071267dc97d128a241415b8cfa9b5736ac808c74d264d36ae3a69011038a1c447d28dab13be496c56792209b571c440e290111f4a1d3458f8dab11593e962ea868d0c0a181c8e481f503e6412202ccfa500b22c7c4de88b30fce4aec4d34fa58baa475a02ccb1f11663e9469c868d00b1488e1c28ba4a40707cc55751c5a4e6195c3395011838a1c44220874d202247144ef90ab10570c6c161806d105542ae4e8918d12b223846cf88c1117e) (ReplayFast.packedGroup 6 0x23c59050938c4634462c18d110af9421e0ee831696a711bc1e88b529f7314f429f83d31e27188c2c14e6f8a7a1d942bd4e15859639bc07d831d1c161674594902e9aaf023c1894cdd807600f41894be3a6c2489253bc377210d1e3639b8a7718a91d167898d648e27052c2cd40f18e9a03c2100d01b25be447a078c201140e283c0788a09239e1d3c506871319962812389c20113e61d3c5068a0f01e2282450385c9125a25944769223137a0e1474688c1117e34e43f38c89162218b438e8f6f0cfe1a043bc8bf1134e080c5698b3d0eb638a41e2850c81e308045078a0713e624b44b288ed0e9e28340788a050b8242844de89a7261e080c9888ba7118222fc3f38b111f1a3dbc37d87790beb34e43dc850d05760ae47dc40f184021c0c02c874f058a17543a48641147e4d5c3468713242e4d9c303911f02a217d400d8be301e20b8470a45f587ee1d1498542018e06016416282010bea1d3c3c689f913ee27ec4ff874d14024b846b2831b253222fa3c6c74d04021d3c2fa870300b20b1419185650f1a2eec66e8a1d145a289c75689c299bb2eec27b8c1719ba0c7c4818d5719c21c7445988ad10c634e45ce8af118b6375462a8f0707c602648068981136a267405e801ca01b35948e84d578cf236b447e89751bba47425ddca39238248ba481c9c126d6264a3c6c74f0bea13dc1008c170e06016416283230636355c18d82ef0aca240c27b8c170f1a2eec670871d269e22cc41f8d391e0e2c8c62d8c5507c602d404c890703820b02756c6791fc1337660b89031d5a403438e88b310c634e462a80b519ba0ba2806c4f7120a28e44a28a3113922e9c8e08ba11be6230445f8d39173a21dc6ea852d0cb2107423e897b10453ab648184f7182e1e347568dad0cf24da48e84ead89ee241451c897d128a28c45d38df30cfa19ec46088bf118a2e74677852d0f3610748494d57945a28ac9a7883f117e39046638736977713dc4828a39128a28c48e08df31aca230445f8b9d10ee3904296865b013e10740e682c08f1b240c27b8c170f1a36b433c86830d0a23f44ba934f18e6377441f885515024034296478d89ee241451c897d146247045d087331be619f433d88c1117e23145ce887719de3904296879b013e10743bc8bf10f1a207c0e68bfa920713dc60b8a25144645a49b48732919f240c3a3483985761d6a3c3c2e306a117d638180590e261d342fa4713858a178c126921722ca1b24008815106a2233c81345f58e9e08043818059058a17d48508d5719da36643818059058a08043a785f52142355c3c390d919da054c1d6800f23b63cec1a684d300aa0acc1aa86f52456191c3898bbb120e02d441c8c548f0f33b40a982c5030603c46c18ead06aa409c05a849d24561e1c27b8b9918aa105c4188b5715f933b60a98ced1aaa160a5ddca2b2696288a3c3c4f717762e6462a8037099a20c457b8b5710aa1e1c6f08afd0d7a1e044139318973313dc5cc522f9456288c51c89b310da2722915ca01137627fc6668ba6977731544188d3915e222cc5dd4be382a60b1403d80f11c2a0b8c6108d8317c538560a980b31b623852078c0c701e202ca90bc6cb049645925ddc721177543ce0db899c97772eec4e44d57979e428c447807500e6355a80dcf09002246a497f4d558912409a5f1c153058a43cc98e85830676122491782e684031d3410048858d4235522fac70319660162100c70300b217d416292170c82488c5f1901b040217644428153266e3cec35181f5194e0d9c796922b23b522162ec85d72012221444b936b89ee336a99bc2c50f1e054c6d8927305be02ca100c2c526ce4cdc00c81f3156201749088369029608045988247075a01ec24a919aa66f4d9c99b9358a6cf016c0fa8ab0a6b3409c030814b24e5406e5f192172446190438180590bea36ac9b5805f266e175c38c855d07fa13cc80d8daf0f1e00fa99bc6a10c0a4d9c9ac9336a6d70b14813902905ce07d406c9272a6b31a849ac4be3a42e488c5f189f9140227ec4dd8ba7118232247698f4313c2105c59e5337895a0fdc25c933697c71c0c02c831f242e488c2fa84f717c628b451c8a33139617249a7886b1da626d494389f0a6cf12b41fb84b920ae223a5f1c70300b246dc3508641063e36ac90b92230bea4d642df8ed309ee2f8c9b38a2b174e4da69a788bea6cf13dc1c28ba7174a22fc9a789ee97c727144e189b90d622f8a9acc4f70c0a12b41fb84b920ae2254449876f174d488e320870300b20b1418d8dab0e3232a42eb92230aba4d640fa85fd008e40bc08981e324e61e3c8138daf26cb13cc2365359a0524a2e35083fd1901488e320831b1b5632a41629359205d485e38180590bea0b142ea87490c8228fc9ab868d1f1e181c0f981f5242e4c2c81380610e8a0eb46c180730196385290bc3fd09120fdc25c9057112e2254447888b10b613dc91151b7863e2a2e162902720520b9c0fa80d100c11d262ea831b1d762f3c3208dab236d17d6162836b0e924d8c2fa8a8b0e52162c2c68a75251624fc814815318421c4c593823d242e1832545c36b025e2c6c35486ab029608045938f39048e2a2c1d645f5a6c60dac162831b0bea36ac172928b1636052c79c53638baa1a54945860b0162181a9b0c577069d210604680131882402c8108840a1b7436c33a535d9e76))) (q (q (ReplayFast.packedGroup 6 0x100e2ee84df08054e261628fc506ce09b41a853878e8e066c6888583270b0f4c4a14fb59a22160c00c85dd07a63ed29c1c6df1eb1462e00b82d302a6462c0858a890a2e02ca928c3a124a13c2e16691729b1732fc7858d8b26614e060db8988a6ff30344c9537d859646029bdc5a30b4a004a9bcc3cd248147c62d186db091e35842c185e123e14dde0078013007143160dd817521894dd62ea8e76a6e703242914bdd8aae40f406a831f17ba155c18f8a3d01621c62767cecf18594dc65d68f80a6db3ba49b68670a6df23248328074a6db3ba42fd867494e729cc37d8f488ff72a0c3fd8e92a6c3264c4e089d5184e28129afc5fb016129ce20b820301ca29cc61f51118c7644429aec43722f5443e8878906a697124465f4c598b0615ec0b98c58a68b05441cf8079058a4b3299fc74d0079444636690ce9217006400884370dc2242a7dfc31f0c7d363e3708075084e250a6c2c38b037514de1ce8f3689bf1b7c2188628807b015c9478cb30bba177c2ed803d02a2068c985403d8a6e1d3c02b863b1966176c2ef85dd0dfe4a3c26f859d007a003c1cb8d8e807b177c2ee9111007a2af226fc5b31b32361426984df02a6476c9668ca705663efc99bc0550de94cae10986308a6f1d3c02b863b1966176c2ef86ff251e4cdc0a9932b00fa1b446cc829b0a6e18c4047931c8a6f14ec29b80b305be1c6299bc5d30bbe17741809121111e21447568892a6570eb4966531d85322db2985c07900e60b4c96652ff95560042666cccd0e654b861c289c8a5bf26f46dc852ca5bb136c26f8628a59b4d741a94297852e0a4c31552a5848a1a4c337528f80ae18ec3a78cb30bbe176c9908da299ef054c67b8a88a517123c36c8aac95f30fa42e18af89b17136426a8c44848309041a84cf79b1633da917d17b011e2a94315522b8cb24b7439a5223974e26ea6d1c5dd0bbe174c180888f007a00fc44988511b4618c290bc109037e06928f3c03d007e18ba8d6c3d3007d29462188a50a357004c00881c497c717742ef81c49207240c4fb42a1884e0a8253ac58b21ce29d42c68a5b048a2f8a54fc70125d22a7c34e872ea2f718bc59a8628a2cb136426a8628a2a718ac26e862ea28f160c0a9834321261c024f4d1ab13d1451626a8468a1b3172432d50b98bae176403a50938bae176403b4b6d85a62db2848ca0513ce28744e092871355409608983529f4b0e146e14e5d856609ac13a834a9c2b355c30284b100c136e699f89bc9aaf182413c86049aab2eec0a8931d08ae01ca5ddc07900f64b1a5c5c1f505d5015e3a6805695eb45144fc48b1911e213c446917b10b514e647e893d12ea1dda233c8f5126a25b43bb41c5807e00ec2a240f181f60c746ab8e0a80af015c078874f038a14e432088b1211a4d148f392cd1b72119a29ccbbb0c8e012429c8d9f118222fc3f38b1105aa34ac5c58551063e2bd2695d32b14552bd66cf88c519de22fc58888c10fce34e44d18af5240e16dc1f481a7228e144a5ddd08d268a2eec5c58ced88ce277a5ddca391717367c4628cef117e2c4459ccc930255268e81289dc916319042ea868d1f4a1c04303854d05ae22c229cc9df1cb228b45008909129226044f88a39171628920e2c74f01e2015c0e285a10b3a0c6c9af89a3182e2ce484481e522ca14e438c864717764a8c8d64bbb918222fc4318b1108c234ac6114b398aa2358a4d1c2c3063619046d587190a7240ba3a4c749214124fe37f831680af015c32380f10a9a1d3c38c89a3058a407418f870116722d4c214842519ba32544798bbb0bca168400881d7127e0d5481384f31c8e0f6c8498a33254a289249fc2c5127e052c14d4cdd858a1c0475a803f02a633b42d090b9001e02cc16f829a96730c7c162854d0baa16bc2eb8c95237e16742d08153001e0a6c81382dd25150a6e14d8350949314fc29e80f5084a078c8488db2934703c402b891f8a9a1e1e3238b7080af03c43a782c50e021e1c02b891f134628b44da89f1147226748d689cb036e010c2eb82030b6e215c42a87a70f8e2c4408e82250e4202d40f2835522a5268e48f805701e21e1c78988c1118a32246778cdd0b6e06dc77b89951a0e261a48fc05701e21e1c16287010b7e1d3c48f8eb5179e39742ce85a1134629245168a0113e2223c5128d5522592926524898d13764c4c44b81b7070a2e9c12588c716723082524ca491c2a15fc4ca8fb9a0ba1cda70accdd1c2a2e9c10188c1118a34e43f38c8919de3e3461f86fb1c3a143270ac9c1112a402c6aac8af21b2092c33b8c211aaa19c266ec99f20be2612524c9b920be262a4d1d22f11262d54357824b1842409c34884890ce1015e0788787058a1c042df874f0aa20c7c38c864119ba2eec8d68dc525c237144d183e900ae292451340579b8a268c7dc88af0cf226bc1018ba7118222fc3f38057269d268e4f491ab134621b44dc4cdd858a3ad45e78e5d120e031c8df4787858a1c0470a831b251e42240eb8cdd0bae4afc97580d90f0d424e39088ad1fdb2bc47894e5d858a2f3c6ca870119da428c03a80731fd92c3e5878e5c9f7327044dc8dc3115d3ad61688eb49f1f20bc2754f13a01a15fc39b4c958a7a14fc7dc842921252f4e29e853f0eca3c4a48fc5d526ae1a348e48f8f192a160c2c0891f17a53b565b5860495eb3b5457a5165957a) (ReplayFast.packedGroup 6 0x223403f802f0ff21c1444d88a516763bf46778ef50d661ad47c887808527168c36a839d266d034e149874b0b4a168c2cf81d50e9a047c2859229146a276c1ad8a9701a645541fc8401026613d442d867716d605244488eb320812a5e90083db1b8d142e0ea874d023e0a4c3a5859f0a164804937915507f210042908561021e16942d1859f152e0b6c88f800f264600448238b551aa2105c446807f005e1fe41ad87050b922274451889b1efa2a445ab8efd0c2a2f9c35986b5255a140c45d4a978b4613d442d8b6b0c06052403a8171058e0baa42dc6d50dea0ac4030814921723d5403a450b85261d2c3a6859f03aa48041ed926f22aa04cc29085610a16216c50e8a0513ce287c4ea841706b61c1444e889b16221fc45ab8efd1f022f9c32886fb066d216e60b885b144e23f449e8975141227ac4ec8705082e2274451889b15d22d144728a6516ae3bf40f2844b1dbe131c8f0841b2491216e33c885b152b1c1454b8c3c90b747ec4eb450b982e25f451187051146226c5748a9116ae07948f0850a85271d2c2d285a30b3e07543a6829324520e7442d85a50e9a168c149922903aa047c2cf917501a638c41fc905700e9034e292851d0ac2034c0648b6b2182181242dca35145e28849c789ed1452282c20b85c912f22404162920110b20f6c41f886b1a6e3b7c29986150d66036c0fc8a95062e271a149c74b0b3e16942d181d517c638c48aa905702960a4c1fc840122ea1fe40308075111a006c445807f005e216c44982571082105c6a8870901d2226c59d8efd1dea1acc973429387b607543a5859f0b4a168c162870105260f442f281dd073a307c8f583170632252a60fc705114623944b8889b16ae2a4444e8b45182e42442858859092a49225f1c74d0bff167c900450b982e28ac4828a0d13de28c451189c9082e35445c78edf26762d6a24aca27141227ac94389ae867b0b44008824723520d2a149c5a50b464dec00885e483ab0a4c2cf833d2296125489585ff0a1618d456c851503a917fe149833d0bb6167c8a5849522561b5c92085ff0b1243246c08e431a0207122ffccf12295142e8a585db14b215f4678819b0bfe48ba24ac6d70bb6167c29b8d61151a447219ec2930b3e0cf42e986cd0c6a357c46c9085245d0cf6149859f0d9a357c19e8079183d0cf6149859f067a1b346af850b0b0a43246c5911d09ea3d3c24a829517c61bd47dac27904f632da6c5c59f00fa10d49c191291b1512562c28f4f0bba186c24a909e9e9f357c04785890b3e18cc219920d1a21142e19e82930d9a357c2cf857b1dd233c219ec2930d9a167c29b931f151a447421a85450a7a152c31190970afa35cc2c2938885270a4c36b85db067a142c8a5912b105210dc4758629011e0a7c375819b074619bc6b982430429142e14986d70bb61d342d1840312260c247a7938a86131b5c2ed8309092210dc47582990dd619ba184c5db17a10a4e19e82930a163ed42e987010d9a1d1c842862b061243d27dac50b05263ed49bc92410d9a250a7dac6cd20de161c2c2874d0a160a4c19e8747210a3ed487a83a11b16433a87ac747270643d42ee922e9f6b005c7da90f58e8e0e949c1829f086e18c2842c07b270d41be149833d0af63ba46788fce9bfb17742ef80728a1718d428545ff8bfe02c2285c293067a1d34366874b0a161bac0588cf10b1243242c282571bfa307c58283a51b163ed685980cf25c5307e03d819b07463ed248dccf10e8d0a4e149863512350a4e3a586cd0e9a16942d1833d183e433c14990c904ae37f2149c5a50b461b3460f90cf0e9a3d3c21b8631052648042028ff309661bd27a7c943079a480260fc74b0e9a168c2d2890b067a307c86482571bfa317c9bd93969bfb09fc74e8705120225044bc89ed145e288451a85c308c222cc45b886319de31342db85b51f2206d46fe4e9d913a22945888cef184611846f08905128a16dc2da8f91036a13a46fe4c1f8e96168c2d2833d0e9a307c0078e9c983f3d3c60f8ff30161307e2d185a512163d3c03a874d067a307c8d74f4f8e9a1d2c2d2833d002e3a7690080b122aa3d3c0aa491b8ba64e341fc938a867b246c19e44038b461694048433d8e9a100c3668e9d0a6e142c3a5839f0dd602c484290c90b0a29448de85df067a15dc99880cf27110cf630d85bf0de218d42c184e102a60cf41a2893b16aa48a418090f50cf241ba8dec6cd1d3a100c285839f0a6e4c7c04891bd09aa18cc0ed8214a37b3a7420191bd0a1529462ee8a5100253a7620186350e9a168c2d2890b272643242c3857323d23a7462f9397801e4e5649d8b551e02223274ec39d1d3a01d28f4c6cd0bba47a49bd823d05621bac15280b10c420f629c9c4030e9a421637580b12401100e9c993951dd2100c2d185a525fe470c366917b219e250c828807502a642129cac5d307f245d49ca8700880714dc9208ee908054e4e9c98537263e1b343a3839f219e137c867893300ee054c2c184d5042a18c226fc5dd09bd4c7e29b82ef220e0e6c16586df263e21029cac2d323cd4e4e3a685a30b4a1b348678743266e48029c8c4f50de94e3e5178a210cf228d299bd0c90b0a15d411e82b109ea4cdc1a7538d8e9a174c7cd8608a58f427424a8d1100ba318248dca7b0dae176c75a8f0905a647c448d937b258d4e2e2d185a526b9)) (q (ReplayFast.packedGroup 6 0x219405680f30d8e17fc0ea87111116162486485851b02234c1499228911702b407985ff111522ae9a3922890cb03cc05681d50e9a1b1c08f85ff09ea21942ea868d147e3af49b38bdb0c0e19bc6368d731156195a27ac07b119e162486485851b02390c27a86f504d609d41398a6f196e01ca432c5ff015a1b1c079888b0b1243246c0886511a7390c03e848f18b201dc3388db7019e195c92e48cf872215ec2be8489028a360492348658e0a227458885ff03aa1d3408f80ad01e61d2c363888b0b1243246c08e431dda02b436380f310ca1d1a445c391248225ca432d12b052a490467885890b0a36049c8485b8d1a4cd430345ff83aa1d3408f80ad01e61b1c909843d220e017c34992a509ea1bd437f827504e64382225c1f51c7110f636d848f155a47c213ec5cb10c9071637d833281e71d3405685a30d8e075408f80f318be28a47a089db0e9628d442d859f0b4a48041ed81c511b64cbc448827d0baa340213ecee9080a19c4259827c838b19dc34691b114422a1461e40f383aa167c2d185ff07b6169421e88d30e0a228c07988e5001e4c8c04680111882447c4b8807f038a402c1618743062d03ce225889b14ca227458880ad0b3e168c2d2874d03aa1d2c2ff83db11a626b421e86c7023e216c46789cd1f0219dc997888b0592033c290856101e60b52225c74d0b3e22946778de11136299445188e5113a2c445a280ad0b4616940ea874b0bfe0f6c46989ad087a1b1c08f885b119e293c33b932f00ea0b2406785210ac2112c0798ff68897105c6a8844b01b6138c05986f50af24c0a527cf81187a23844e889d5038a175469289b6935b24144be89ef141a2d5420b8d51038a1c1406d89c9114649a416183a11522288c18b81f916b5234e382874b03aa28ac056874d0b3e168c363811f10b617fc1ed88cf13ae169416d843d0c96159444e889b114e2cec58887f114ca1d4c6a68f810cee4cbc03a80930592033c2908561135a234c4e180f3874203cc0f848d393ae0d6c1778379056e37440fd8f1d06ba1f44198443d83aa02b43a6859f0e96168c363811f10b617fc1ed88cf087a124446d88d30b0219dc0998bcf0586293c382889d168a30f451189d50fbe2702527ca2b13ae1f7c4e148cf8b4a168c2cf8f092036476c9bd932305b6447c3fc807f038a21022ffc0ad0b461b1c0ea874d023e17fc42dc589219216142b98d8109ea1efe338826b0de909f614886f483e30c6418841c58e0a226c5ab88a31522239420b8d511dbe2f9c2258efd014203a437b84c72671034e1c18a4e815b07c43a680ad0e9628d406981d5038a47cc4ed854b06b609f44cc46a383ea1a8c306427d836e331451a41c5838a07c60ea874d015a1d2c08f89ed1452282c20b8a35145e172406981f113b6216c2c490c904ae09f45b581f50c1a0f6c3df87ff119e271c859899913623a4c0218377089a1d1c40b86af14b9233e54989b08f7f276c51484170fce206493c90b313323abc4d8427d946a276c1ad89ed1452282c5178979128228849c7846104fa46c445c89c715221d4c8598dff13321abc0db88ce83e302b43a681d50e96047c5058a35145228bc4f689791282034c0f890c904ae2f8c4e3827d14424d9c8e990c084fb105c61d88b3116e218c6448cef107a37fc5ad8f910d6a1acc71d87bf149502b613e81d501a62f4c8f9854b015a1c442c38d3724612f4e13e81c5858a1c040568585204e432406981d50e9a047c5f181c520a244bc5e9851719d507168a79175184207142eb83f91aad36761d78f7097c70e6c5f14d618d5e32444d944958dca357a13ec1d501a609f438880ad092a34de5f68c5d8b0a43242c484610e424d9c0fa85d90bae0d5465b8d9c892b075405690c90b0e09f40698257145627bc24a8a3089d3138c62e44958b92283420b89dd128a25f44828705113a228c4528b11152233bc5c786151f221abc35a86b3255a1e044e490b30e8e04ac1bb81b723f216f41ac84e917e109f60568585219216243a684950a2a146c162902722fa4e24173839f0736457c0dd804904f930860a98cf72026160c26786f504d609d461044958e9a02b42c385852192034c0ea811f1a6e0e741cf839b092a453c7cd860c892b1c2460b8257113a228c4528b11152233bc6b08dc71cde305c24a89c49cdf1c8461d871d06c628144f3893b0cfe3e445c884c10d6a119a6e3ca27187628726b0ca2b141a27bc4e48417187e26ca69bc74d01a62f8c1629027069609b48704be385de0b2c8838f3b0daa1b4c0a888408e4728ac50689ef172228c2056c0d303aa15ec2be87650e462f8c73785450a9602b40cc8c410c46445c82c910712e63acc7744c1f8092049a5f1c1f110b71d34069857b10b649bc7748b970a4215848f18e871a4a17f48f04adb8e122a5e44e8b1108c107c60ea874d023e034c2be857b0296216c77491d91af62dac2ec81f10c0d216e3a692008e47034c2bd807d172e01e44b9850b8daa0e743a3429385624e42069c5a301a6161427a90c90e961d340ea859f0b4a047c285922913da282c5178a3514521b541588293082e172437a89db06b61d0c33b82710e460a9456d88b28a1707543a6811f0b46034c2c284f52192095c2c4874b0a1609fc36a82b105261bd45b58e9d0e09142e2d285a30b3e4dec16d911f001e4c8c0088b55082e) (ReplayFast.packedGroup 6 0x1c2444e8b451622481c2f881e519b232da153c5470a7a14fc2299238832f02ac00686c71e1201e405692b5072215f487b89730a4221940a4846482ab01e403e914b0bb648ba055c5a50b461d3405680ab18be3104008937716ee3fe406a8555218a04a2055c00d08b61694056917f037a1d342cf800d1e1208ec95a86c70e9615946ca846307b60ffc1f880750126033c68080ab0a4216fc432815d02aa05241aa85810cc6117c1538197133230347b18800832f1c2444e88a3114a229c5a28b110fe22a4467787531bc236bc6ab92ed123625c49bf91cd15d209943418bf10ef21ebc8e683c1170a06dc3ad898f0a02065a4b8cc0d1335246e61e8f81144521966c080610562117a231cd951e12167c056852520ca4dbc9328d8f10c9116e8648573244d08366c08dca832f107483f415582923a5a006c1970e9a02b411d800d0b1243242c2815507fe0fc428d8273041a0b0c6928d37172a116c3668e850da6179484e9199210d116e0568d6d0e8e1bd48fa84f1160908360cb800d0b1243242c280ad02aa0fc428d82730e9a1d2c1ff820d032e00342c490c90b0a02b40aa83f10a3609cc3a6874b0476116c366923518ba22cc3f38b3b0e0e49e44ed445b832e00342c490c90b0a02b40aa83f10a3609cc7ac8197001a16248648585015a05541f8851b04e61d3411d845b23ea1d1a22dc3f1258e344428d8585219216240dd8d2d160a3fa469b82b108c61bd2139c0ad0e9a0b148138be31f8a4e244b882e703de054c0dd8321007200ec7f44155801a43242c4874d015a08ec0aa8b6b1b41055613980ad256200342c28589032e1d3411d845b1a4a055436686d50da62c143748293135a10fa0aac2c30b0a16240568d6d0e8e0e8c582815518f6033c8698303262d05562c484f1256232fc0aa8b410525116e3a6874b04e602b49588197041b083471c4273815a4ac400685852192065c3a6823b0e960b148138be312e2293c22d8a5d12361b4c1394a5da29e3682139c2c5204e293c48d84f114ba3f1469b82730de9297628b804708e5246e19e8013272a48a2006c1970e9a02b411d857b0afa00341ff8b9700f601f448d926f14ba478c63f83a5238e3d341618d2503ae0baa52ed26f015a15ec5cb84d500fa3a141ff8bd3188a434c8f182c30606241a48dc74d015a065c2bd800d1d0a0fec16291d91af6441c81381ef21c10036056917f032e15f42bd874d04761d2c832836f0a4a3b6c05a8113001a1b3436a86d311b633c448d8e150bb2175c52e933092372f6c1618d25062e0f5c0ee85e4801b065c48d8197015a45fc2bd874d0476003427884d505250036883857d02a2149405a80ad1db645fc3a68747073a3fe4914911f001a402a551c2b30de926b62a38aa292972d042c1445b8e9602b44d6845a8d470944422445b99ee054c22d858289eb0e7c3a3445b89e24512106c0ad0a8e32520cbc74d015a08ec0cb85a30b4a003c10686d51c621a8c22d8db707fe167c3a584f51c711a8e1fd915520ae4b5c0a4806105623ed422f44f5832e033c164874d0e9602b410683ff0b46169400786d5047645fc8648db7056234dc27a86f488b7432415880ad07fe1b541d08c7b042618c4152845304e309c437a423b8c7a047a106c197015a083432182c920ca033c8648d371b4108362d185a5032e003c36a859f015a0b2483280cf256243242ba8523016634dc1588db118f618f4109820d15ad083e1098aea841b116c37a41978b4a168c3a580ad0e9a083c1ed83ff23fe02b410783fb07e20ffc2d285a30b3e1d2c3a686d500ea0b1c19e926f0d46162486482b1047634dc10680b10dea065c4a384631fd238e2351c5a30b4a02b41fd83f100ea0cf493782c70b3e1d348aa917f1296244c7a68cea841f16942d180ad0e9a0dbc107937b011a004401f9377111a2b5c08f846d09e601843518cc09b4307d43064cc18b4616943a58b550e9a317c780893a841f0dbc056820f21722dac1c6420f815a4ac42cf874d0b461d2c6d08573041e047c6db8e391a4a10fc023846d09eb138c27a8709146a16d466084609c73381c4ed8a351416271c4cc8ecf08c1381e383889d16222ddc0954db7873a48126d0c525016a02b4958859f12961d343a58db724ca2f6c692891307ae01d25edd36117b61c1c44e88a516222cfc8c292891b423a226dbc0b5073a0b146db8311062e0b7c14c834a9b6f36dc5178a21146a282c4e38999227621643d24db78e0e22744528b3f253a461442c9288841b0e8410682a492270e8410682cd062d13d670388a4841f075427a8aeb041e01d2232cd9500e902ae2d185a5001e1b7405685db14f6244c05584650a4136be60689889aaf30344ca446588aa11943144d3780aa42fa62cc1e51f8910f621e9347001d308603d848f197d236e3a6815111b648a25edc9db138e282c613899897a7478c8fa83a4968313541e98d1094bb0174242807302a9293e1ce9342935b02b42a38555002a462a4b8c39f02a23cea46dd11f1ff22104006c1b70e122d0400648d38ba61c02445c87721b10cf6813833c90cb0f4c6d745ff894a16d228fca310b86288a27ac42707b10a4e023846c83ab17742ef807481e7155428f40ad815a1b1c0ea80f30bfe1c4414985d50d1a28fc25b866f0c0e1bd41488656852702b407986c70bfe075438884f50e9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f42107c41b041b2c7c4e441e9808e2d4a0cbc4f70e0a226c5ab80931cfe01d400583db1191034e73f88ba815b00342cf80ab0dba3c242d185db0e9602b450589fd13b628d427b8b1f115a034c1078213061218aa056c0ab032e10343a58f090b3e1dfc05641978bb61b742d1859f1a7a36d418440ad8e96176c36e8f090b46167c00689ff139e0d6c3848ce9113619dc532926d0cde02b4891829915d610da069cb5714ca282c4e3852d06f2103447581f91ba102b62ed86dd11d63aa40fc89bb24fa3742055c74d0b3e003405580ad00b2034c3a5816c81a702ac2cf800d015a01642b2874b01a61c1444e889b114a1da45888b5719de34ac7208de1032e27645188f992679065e20f8af7164600dc58884f704fe1724402819718b61c842ff879b1f2241320cbc09f056a036c13f89dd04a60af41d089770622038c18c899a81a723a44b0892913f646444fc89cf13fe1c241ad889d11362cec58887f116ae35347c086810cfe2fc40cb88050a5a0afc15e80d2832f1ebc37d8503189208d494840ad815a11042cf80ab023e003413f874b03d225044bc8a2f141628a44fe8a3509ee065c5108c3b116622dc69c8b9d19de375476185b51f22107c52f41e98e9602b4055811f0b3e07a45048a0d032e3c0450241e9801a1d2c05684410156047c0cb8705073a0b1410684f7182e09fc44e88a3113622945a28af716221f245ab8cef16463b0c7208f071bc207a46e3841f054e287c3cd92e50d324c52153cb1115ee21647b78c5b0e423e442ff836108cd07a606d8c1704fe28c45158a230f36107c61781e913920c4418b89b3063207e47ec8c51133507a620f80e701d2292c4bb87590cfa07a2106c9fb13fe3c044fb4197841a16942d190b9110a4d9c19e935881a7107453840ad815600342cf874b015a0164069816d97da09ba069c565001a167c055874b015a016406984f70e0a227444d8b1116ae308c5f38d2a81a723a44b089f313f627e44e789e113fe0d6c6a884170e0a227444d8b3b16221fc45ab8efd1a9a1c7c94086510d021bec19b8f111de902b63a580ab0b3e09fc05680d3120225045058a2913da28d492b883f173a2c4442b816c81a71d2c2cf827f01a623b449689e3141a1c1444e88a5162233bc0b6c7210b6e0d840d7900481a702b4006874b0b3e02ac38484f7113a226c4528af716222d5c67792631d86495462d871d0b6a31542ff8e1d0d021fda056c39d001a1d2c2cf80ab13fa23a44b089f313f646444fc89e113fe354420b870501b62274451889b10b22a445328b571dfa27dc30a92811dbe1acc06980ad137502ae2d285a30156065c2cf80ab0c6a1b542e9862b042600342d185a50e9645ec20691c30e022f1416282d702da08ec3b487071416271c9b589988477273c76589fe815700342cf874b015608ec5558d8f041a116c21e82a7145e282c51a89db0b864cf2153c6d5054e084c56b840d0eff1c243b4c89d11362c445ab8ec304dd0a9e153840d1b6a16fc56d870504a6226a153ca3b141227441538a0c841b1b541ce815316da2cc4148902709e61bd402a84b120ad02ae3a5800d0b3e02ac106845b94422b6c511420d887a15e4382889d11362c445ab826f08c2390428f80db041a094a21ec9fd13f6273c4fb89ff054f0d6c6c340ab887a084c4878319015628845bb8992815700342cf839d0e9610f4109890f041a0c640898b3106aa119436a8fdb1d5202ac2d185a5121615e4384845b113a0a9c504457993da28d49c783e90ed228ba232c9fd13f627dc6c389fe887b0e743a5859f001a10f42328a21140a279c27b87091a06226c4528b5719de38747614465801a167c1ce874b087a11944f583e916cd11963a5859f08ca282c3828b131d451196006859f0b460e743a5843d0b4a242c36a84650af2116c4f68a3507d2388461d4579a38602ac8bd4465801a167c2d1839d0e9610f42d2890b0daa1bac058845b13da4e3c1f488671b35116e27b82c50e0a227444d8b1116ae390476180db081a116c0a980b3166202d41aa800b07d2444a22dc1d500ea18cc1ec82990af20d4a21ec9fd11d2258449489f313f627dc4f089a513fe26ec38485c30cf2227444d88a5167633a43d58b4516ae35341aa826303ce313476f8b311dea00a40998c491cfe039c15d877e880f1d2c51142b193b6463468589d082db01242cf800d0ab616942d19045037605b40ba805d02f244242c09307128d0a9e5888ea284e73bdc2db40d38a061bec069916a83d307a43d5420d858649420cbc5d30c7245ec2139148815b0b2c38090b9263a0c5a055c3d1080d003610690c9001a1b1c2c48d811c864cb405580ad256a065c03992470592033c059819f0e8d065e13980ad001a1b1c3a6823b041a43242c48d81054e065c3a591dc84e702b400686c70e9a08ec10690c90b1236041538e43265a065c05592b50e964d1c21e827326ee00fc28d851708dd0a9e278848f0f7d083600680ab0d8e233c0cb8a5900221d34914874b0e1222745888eed015a45fc00680ab0d8e233c0cb8d9114b200441c88c41007e2b8c2be92b52426052c46d80b504e5065e055874d015a08ec00692b50d8e1d2c03c8f091ada05540cb858921923604106932d244e0ac499785bf0dfe17542bb86f500ea0a9c06780b302164ac41ed923508b6118e99989da88b7) (q (ReplayFast.packedGroup 6 0x292c3c985c90e12227457b8b2311362d5c27b90d70c5a0ae44bb916c84c7034c00e8b55268a05441cf82d10bb20d4c1a6857d03a605fc558425d84ba27244e28f011381097622d8c170e12226c5ab850304ba1c2444e8af716462294677889b16ae228c5488b1109ee2b247d18c5b17ca098c50f8dd50d320fa48c3464d9f2e137a131cb1115ee3c0c77f8c3b0e4218b47b782b912da0d841f0425d8e12226c5ab8503113a2bdc59188a70ea6228c5488b4508b6305c27b8323003a25f45188a230ece3e8c6178eff0f02098c32686d30e8e0ddc7cb83b91c7e097433e87aa8c9b305c069801d16aa0e7c6b087468b9f1b4c3a34281801a27e48c8828086131c8438e8f9106c2423a140c00d13f626ec38488a315223bfc1844253801a1d2c00e8565050205b4366874706ee1b842e78709113a094c31a85d30175173e4ee89c9056e1c2444d825314ca2f242d242818e960a045068a090e1222745888c3b10022812140c00d0e961fdc00e86cd0e8e0ddc382833d113a226c4538af714ca1d4c591828112ea28c44e292a718aa3e5c26f8801143d137e5888af709ee375434c83e30ec21de43cb897b05f62a0c07380be850300343fb801d0d9a1d1c1cf80d3050218d487485a5219e137c2e9920304290a06382889d15ee2c8c4538753114a33bc44d8a65162200743668747073e0ddc069856510ca316c7b78c3b0e4231547c8871d138247544b683610cfe130402987610ef2119c41287970942193414086f90b9e17447a98f288503229c3a9889d10ee18b432f80bf05023bba326c64d050e0aec89b83be90cb13dc5118d0316aa0fa44f790cd21aa177c10a47f78e12227458887f71003174c65947f7801a1efe4fd89ff187627da3bfc26d04a11da62e48ee68ecf107c761464d8c9a435a285c2c301ee07c2281c0370066237c496441b9fa229c219ec037006643f4496400b87d2314c00581e5043b02d47f2420fa27626320aac9ed07d22882069c74d003a106c1d080d30e9628d400e841b073a276c58f88ad0fde22cc3f3835b06ee271c15b83330266083c0aa9278841f0e744ed829f054601e403e8d11041e49e207ac0170679034e382889d16220074281874b043a034c0b680f5163e1b746af81551ada48d207ac8a519de2274588801d0dba357c0aa871113ba1d9c14a807900fa4cbc8cf86f50a163a542718b9f0b7a03d49c046d5801a0a9a0aac5db02aa1bac8d1421d8e12140c00e821d0e221b54069874b02da357c14a8d6d0ed222745888b1f24691da64528cef113a2c444ee871d0cee1bd427185b48dc323a44b089ff139e27ec4dd835b0e120adc44e889b25e233a43f88a650cfe1a041998acd05f50876006801d01a6140c3a5816d0daa357c14f83771ada01f403c820f258e34445718133081a10b42d284030dc21c1444e88a31136229c58887f111ca29943a98461184625144e48a230a3e0fa415b832f18a620142269007038608743de46e193ba27644e6921f13a916962e98f2a8a1701e49a58074867b109485340d3803a003429480d3067a142c02c45a383e64d622cfca35145e172427b8979120228849c78c3b19c222cc15d82b9173a3e8c880433d81a600343a5801d0a060a9c36a8d6d06ba167c68a852904fe0cf22cfc4f70a5209fc4be890513ba272415b83790e12226c5328b571a2e0bec7d1820501ce25dc3bf452b9d1e0cba281c01d0a15116e5f6845a84c71c1444e8af716463e545f8826704c61eaa22dcdc71455106e36a8746861326ec384889b16ae29944518a91113a25844748309100a0ae415d8fa312ee319417a8614861326ec7a1852a81a700343a5852900f201f400e8f370a6e1b841d0829f041e034c18482530e1227f44ed8a2f144228d44e3938f09ee170c69043099e6e0a7c03e85db02aa2bac1844253913a226c58884610a3e094a201c9ff139e26ec1ad8709056e119444e85db11dd0cbe1ab83b904b20cba107c0170bba18cc1e98cbe81a7174c876401d801a168c2d2801d01a6444402b41978c6e174c8bd40d38b4a168c00e937b0b3e447c62f80d3001a4c4c16d8011001e00fc01c8709113a226c4528af716ae33bc62d92570b6a0f6c99184e3023e11b2069c01d18be00342d185a5262600449bd800f007e0234475874b16aa2b5c36693230806174c49d83e923f902b627b8b770e122f9444e889b114a2cec57b8b1116ae33bc6a68c5b0e4239fc2da80bf094a0d846f140ab806622ea00ec74d001a167c056874b01563c2402c816d001a167c05680ab1e120164382800d0b3e09fc0558f09015a01643a58565041e0bbc20d835d01a62274451889b114a1da45a28af716221f245ab8cef006e103420e8e4101b6244c6f08b2309ee0e840cb879b163e036c32582c324d226cc18b8a2303f237547ec8e23003910f63ad888281a71c145bb89591242227444d88a50ed22bdc5ab8cef083e31547208f9101a5106e006859f01563c2402c800d01563c24153c9cf1a2a27fa107c64b054e05b413f833d06ba1dfc01b841f083a1c1444e889b114a2bdc5888a6519de2c8c6f0820e86bb2fb4695433d924225644eb8709113a22943b48af719de107c20b8c5b1f2216d43b185ff1f1d0a9e4f989ff139e26ec1ad927d0e120adc978889d1136229c58887f114ca2d5c3a9835d06620ccc6e881c91cea) (ReplayFast.packedGroup 6 0x3e47c942a78036007406980ad02da357c12986e900b21c443a5800d054e427c584853d1d0a036c07c85630e0e11b444e88a500822c4459f8bf302550a9e00e801b01a602b40b6874b1abe094c02c86e50e221abc20682a708061094688814f0b5e00fa201c40d054e0d763338b7f0c090a9e1ae8c1710c10a06177862684a7006c00e80d3015a3f3c0b6c19f0336252c57140ad801e46aa02cc01b01a6007467b82532355006e00680ad003605b402c86d7054e02b400d801d001a05b402c914b22560ddc36b85db13b6034c10089c7056e1d2c51a88ef05021f945e5416d803602b400e874b02da2344184c48f0db600346108a590b06329c0a48d8120550a9e24785db100e1bcc5e8883b0c5505b60568309001a1d2c00d801d02da0a9c20187110e12227457b8c5b07b63af2201c0ad00360c242ea80d30dae18d442d4309803a034c05683090e96006c679912b23320e8c5aa800f23d90c262b2800d01a6006c3a5840302da0c241ae43e1856e4122184c2a7061213dc384889d1136229c57b8b110fe229945ab87531646083428187671f460adc1bc8d1711963e5c17d8207040a292c07387b10a560f82184c8e1124225644ee89b7208e27543848183113a226c4528c7116222d5c67783eb0d321d9c184838114961e6c3ac4403801a1d2c00d80ad01a600748a586d70bb60ddc895840302da0a0431581f906121c2444e889b162229946e8820c861313dc470892112b227744db89d50e12227444d88a717ca2bdc53287530c9a316a140c5db0dae18f437584370cde23ac12ac1d9042908068a586d70bb60e8c048401b815a034c00e800d0036080445586db091e2ab452b8583194e052c0a9806104aa2242100c30924522eec1cf841b09e9006e05680d3003a00343a5845b0502080436d848f155a295c2c18ca70296054c030801b04ab178412a445b85de0e6c4688d5510810a06056801d0502123c41485830dfe054c851428188b60e7c3a5801d01a602b4140900b073e2d5400690ab0e12227457b8c5b07b60ddc45387531f2e226c53284f717ca003c00880130ff200bc03f811f09be3af4994445b803a33cc05643098db60c2220dc15108ae106c039866916d9106e53a8a9e8613123c52b92e90e5209143384281a2961b5c2ed839f0122123c94586f321b5098e8c98a3084bb106c5f840ad8e96007400680ad050228a402c825d138e441c369826284bb003414080ad13fa00743a58a0b04ba20fc5148767145e01644358855146a25e44a089010aca11a418488b31a72316c1ed811f08b64d9c30286090d42168a22dc00d08b64302184cf6f1dfe0c22234ca2f0b9228d427b8941120228842cf8c3b0d6a22cc45a8d390bea21e462d882309422aa2131c2c5146a28bc069801d24524d140a8839f04c60d4c1aa83690456074c0f08721116a1d1c43c86e70d5e4364558938e85030074069800d0e9602b4505825d0fca28d451789fd1f9e0ddc14089db06b62c7c45988ad1a721fbc62a8c5b016a11a41d192291a5205542e7830321a9173e16183a302aa1b5486644699416250448089c7185a0adc19983311c8a058404b82351cbd0a0600e874b1f9e0ddc00680ad141627f4069825d10aa3e443fe856507360e7c4e392290982200451a8a2f09ee25e44a0890114424e3c61d85c3116622d42fa8d3910f2208c3c28c5b1f2e37542508779045e197212eca35001a27f457b8b1118aa316c390871d163e02d41ed83550cee4e3c4ed82c505d607cc0fa878f11a6430408f8604815b1d2c12e816d0e0a0a04234825d003a173c388874b015a2274370800d162211841618af701a6007462a8c5b0e421c7436980b507b60d5433b80bb0e8e1c8c1739093060a329c05982b302921bd4277859a8dc32c4423080d3003a02ec2eb85d91a224d6c0a78eec88d31c2400e874b0502173c506825d13ba11a4369874706ee13045188a2b0b9213dc44e88a3114a229c57b8805152233bc3a982bf057a1b82391cd25212615f42bd814909022dac6d080608dc32514482897d18aa3e444d991591f2e1e141f0879506ae3dfc05f44698e120074069874b001a02b414085cf141a09745aa83a30e8e1ba43578711113a228c57b8a910a16157c7798a31145617243918ac708d1173e12e874b02da097405685cf1a522b6a36ac5df120d173e140874b04ba02b4694801d0d9a1d1c1bb8a310a3e288c4ee8945120a25f427b870921ae2274451889b114e0af457b87531baa316c7cb83e3214a2fc413489b285031d2c36a825d815a0bbc069801d220e1b4c4208253a68a054400c8d10815b00343a5856504a609740b685cf06ba02b414045cf939e49f4370428193fe2774518876913910976129800d0e96047c069825d11da259449689f3141a26f45048a070e12172444e889b114a229c588862d14ca33bc3a987211ede1c74162835506c219dc33f877917e21e7c131911f09821b4c14087810702081c5bb80ed05fd0a060d78bf71b2e16f2131c151073e0d3212ec2530e96047c00e828104ba098c4e485cf01762c022e7c00d2012116e2ec932084c71d2c129811f0502097413180ad8e1222946778de1113a2bdc59180ac84c728c451582630e12226c5ab897d0a06227457b801d0b9e0ddc62a8709113a2bdc45387531f2e226c5ab876709ee3e8c4518a911dfe))) (q (q (ReplayFast.packedGroup 6 0x43409381a70b6e21544298b1115e2367c51c8f8113bd1e3e2768d5a8ed3109c1fb435d8e9a0e2c2e9863b26ce256c1fc80610c0a249c06b836f08b61b942a487150aae14946f78055081a0d7417382c31b3e23044628b9d19de1cfc296853309fe24ba39fcc93131d1c8e39189bf13ea26442768385253d1c8e27f852d107e1fd42b547139472272c5078e5b133a41ac60247119396283c72d899d1cb24a7a379c99b13fe48fc27b929e8dd31f9c5ce861f131227448c68c048c3f407c6e843f78ba63ddc277419789de1b3c0cb438b8c76174c68091e68693272c4e489871c0226da0ddc369069101c6038811c81ef1b142e9863b0c0a3a1436886cf26ce0f341f983f7002618bc0248061042a2dc418d82c3071603dc0dd88a10206068c59040f781ee187a0dcc0f70372187e06881268377187c1f9855c83231b845bf807b212d05de0bb8191037519a62a0853d034219a2120c2d104811b862a48f21156919a684b81050a42005c2c784048c4f155c9b945d19a1e286a20ac1f500c1104620884151499173e2e888048b6704847998bd5120d16b697582e48b471c5c288459f8ec6205427b8e410a5a22ec00184228b3714ac4fe446d89e611b436784bb0de915e62d6800d0b6514ae28784ed89f213dc501446d885613b423644df85560dec77744a183ca47142df85f0890302640b48a6a88b7035c77180d713e2116c4ce84810942137c17581f3136a010c2908173036e249c1fc888f0166036c27acb790235137e25080d700b62c92250c48108b626744f880d700ba06dc25089cb063626d417380430012409c51c89df0b6e215c42e87a70ea6046c6638e928943128422d899d0a122efc07281b7090227c402d805d136a010c08d87a314ca30b44ef8b8d22ea4d62250c509177e116c24ac99d091711a450d448188b6267428482c32206272c1fc836f124e286c5df846989fe336a22dc0490263035c18f8557218e04c221bc6f714e5106e27c8a1a86bb0b14173902901ae09e403043098a52396c66d42a7943600f40678cb31266177444742538dca1cba127c00d13a5080627f8c6283131cfc3a081a482f306240c382fa82db0ae44ab4155940231f4512414982aa27f209fc1f50c0d03d615b8c2a81a73c0c9a040ad8cfe1a043bc40918026003c008888c801b1d34006405980264d7200ec109242e06940bc857c80370f4c21b400d803600743a580f501a602b402c800d24520244571819f19e5003600688d10db6123c58e8a5918420524653859b049e40aa048c0f5015a034c00e92290836034c0569229012203d43a58a3500b2276c00d801d138e1b1c4678cf312a62c7c21c88b908061d4c6278998812303d4056800d13fa1d2c51a805913b6006c069801d0aca452c36b85db086a10b41bb80910402060c0cf89c7163e0d6c467853f056e22cc4568ca70ac634e43f79167021e0ccc198815d045619bc34681550a26025c09f814f9bee02fa07ac0ad0e9628d402c89db0036007407a89171abe0ddc0a78ae309422c7c07d88b91d9226620a7c01b00b203d40568a2f001a27f43a58a35085210d44f68a29217a0a9c51040f5815a28bc02c801b01a60074914816d1abe1abc07a89c702062b8c29f825314521c4424a830914420d7421284551a224504306814f251a3a7a184c00d0e9602b44fe8a3500b2276c58f88b719de22d443c835b030625e44a0801b003a42f45538aa913da08cc23a84030af6160c4cc8ca7028a06dc03085bd093a130c52f40f58036034c05692290e9628d402c89db01ea2b8c07c899905272eb458f40f5815a01644ed82b7003a1d2c51a8b1f06b60de445687ef066604cc4a54059803a03d488386d3003a034c07a874b08b601620edd1251d3d03d605680d30e9603d40ed8a3f1155076e07a874b0036122c02c40f58e9602b400d80d301ea22ac36d848f163a2344556814b02a60d140ed889081eb02b4510800d13fa1d2c51a801b003a4e3c02c807b05260c2451488af13da03d4853801509bd0c2600e80d3003602b400689fd0e96288402c829300f630dc52884df002a429c2bc4293944210a42bc412382a23442056c01b003a02b43a58123122e357c27a8293054e2b8c8c4830b0e010a9e00e89171abe0c24240871100f6034c00684d509a232fc2bd8583194e05245b58aa28527048c00e801b015a245c6af84f50e960c242408711001a30dc2348ae3213e03ec2678293054d11a648b8d5f0612120403d84d508d1120603d84351b16120484f44f5803a006c05684a1024702b400e81230da6441a091c0ad024628fc00d81230e9602b4245c48b0da6357a245c01d228e45d424584de89df174c31a8628824702b400d81230db6123c58e88d1155a052c0a9834500ee076e6c08a6e824702b4369801b003a13d429e8ae3015a01ec0ed88f3020a0484091874b1abe13bc168870103ae0ba2277c00d00ee41642458cd10b0613bc38944f583b600343a580ad01a6007426e84d509a215ec2c1811f194e052c2cd84bd1545076e006801b0e96007461b80ad00f6034c21a86df14a2076c26fc01d001a4672250c9171d0e357a234cc7b197d106e1d18cf2854f00342b191f2815b1d2c00d801d01a602b41538cf3268e44ac20d819f15c610e42018e0688370a9c00e80d3003602b43a593472296176c895918e8807) (ReplayFast.packedGroup 6 0x1c5c2db81b71326266c4c5899109fe1efc45988c10e420ec439b47bf8b6e218c5ce852d081a387469e8d591ded1c5e161885710a61e9c5ce8af10e6e0ddc7998b210422036c4838dd3016a219a24ac2c3136a26744f88431836e010c2db82a790ae1e9c037871702390296052820d9396125450740a58a12083405289bd193a1cfa052c4ff102a04ac5ce852d081a075445f88c50fea33bc2b4856b0b6e16d424f815f036e02944c341d58e662e9c35791210c5104ae42b88c10b6e2e9c0db8986803b3bec2a4906d0c761d3c3a68059003a075435786c5054e177438082b5058a0b0c37483010e6a22fc4638b110ea64abc0958ea3140904ae230812b06df20a44e443018dd2272c51c8a0f133a1fec4ef42a792220a9c2ef8301111e224c6658850854f24441b741d592220a9c0ea836f8186479a153c549003217744a1862b079a10c41b782a70af21c04162920a854f24442a48079042a0b0c4468517262d007602c89111df61524473863b003a4e140ea9165209507562ef8dfd03aa01dc867401d80b2239c774836f08ea244477d854920da1d3c3a686af0d9e1b4436288a1054e0e9c3df80b50a4a15dc2c28573003a2c12153c8e71dd211d448882c5262e145c15347bf8a9222444e587bf141d0a9e2b282c510b60a9c8b98cb3070a16fc2ee83012456224c33c885091431abc4738ee908ea15241619317016a22844b386251965228644889b5144a28e44ce89f1146606dc02192992085224639988c1117e231c3d388770ea64abc4488aa913263a644ea4891933626cc3f189ee911b3b348cd8b2090cf30644c84865920e029c887485b858a1c0489090651dd2415a414ca390ffb1ff45d34815933626cc4e48a1913de28340db82010086039478b47fd91821f9c5ce86ac872b17741ca40c3858e45ca052c385174e230446288c70fce2e746778753239a37843568985122a262c56987551dbe1de45f887950eb6312406182bb01ce39d405246ad9ae21ab23dfc99d184e277a106ca1b037208321cac3cd1ef108365b48a1b140626444d4892f00862cac0db8d5c83771d3c093c63b024e42340238059072a19340dd8a01133a286c0db84f9041a2c7c38e89df20e20d72106ca01116622dc69c8cef0a1a16f40aa84e3193106ee02c863b211a06ec4c3898d132626445d384f91fc222fc33b86790fea08344cb41bb80b206dc82f89bb137e13e42db885516221fd438e85690cee06ec1fb464d9336272482f8a38872b18ec02c8127211a226499f8793072a22cc460846113922e9c51c43958fce2064326897d120a25144cd89b3139227fc51c89dd0a3e2b4c15b87b91bea187c1ca8e6501b607fc55d8a4b13de083c2738e368c9b193423089b72102277a3c9c63b1a7a176c6ca8d01007d193677c89cb05262672106c5690377176c3628ea6824f1e4c106933f00b213b40938a0513e6263c50789bd1f7e2e9c4f18e2b1181049e02c820d267e1d3c3c984ed0c9a06ec48e88dd12aa26ec4e089c9130e3efc09389b90e6e1ccc1f48e09051e0e242638c5b0f0234e477a88b30d31193631d8059140226747df815518b636a44188bb31a7906ee02c84ed174e0e1446088bf118e34e43f38753024e24544a688d5131a264c4cd8c5b0c9a143a093c8c519de22fc58888c1173a34e402c84ed0c760c7c7df80490a5e14b42db80db081a069c69e8127016a06ec7eb87be8fef27dc61d89fa8f27083499f80590e9e13b411dc1b70b6e214c578823b141e1bce5d389bc847706dc08785b710a62bc442a8b1110ae34e44818cdb123a23744aa89bb139627245968dd50d3223dc39b420d8e9e01643c986f31f7e08344ce89891df2266a106c23b0dd21fdc481820d1472272c4ef8c4f056e3e2c3fe420d8e6e230445f8b9d1622472c631820c8fef28345078e0113a11e4e3a79215231a3be43b446f380b218ec3a786f30f1e28e2379c7930dd21cdc46088bf173a2c44296840d1a7a1bcc230851f045a27723c9ca0513e6278c69d826e8f1f05544ef917716be2c7a3b4ce5b001a13b2379c6f30e4740d44e4471386a20d2c0cd8fc28e230ddc1a586e883770c240dd4697937627cc500869713ea374c567873489db1e3c27689f28de726ec4e089c5137227241fb83e923651ba672c901f24d50fde6e189c88717374490782fe86bb36b451c43099422286433c8a14841f27bc1f48a228377280c3c78a1113ea285457c89e483730e144df405980b207cc71a81b90dca13ba0dcc40d00b207cc71a86a10d3e19dc31d8dab063e0c6c2e98ab1058e484455580190e9a1c5437285a503f207640dc896301ae31e20dcd21124b2174c30483db155e43a40dc86e91f8a050c05a81bb06ee1cdc46088c51a721e9c5ce8cef0a264b7c107873e8373272c50780f78612267202cc5d30c760e2c00b835d07ee2dc418d80f71bde16948008433079a10c4109855d0092181402c81b916d503de1c586e501ed0fde1c583f708660e2c1fb83cd0ba618ec30286e50b4a085403c81f916d619dc5e2874f0e9a10341ae87691df60c7c16e82e11b3206f4389928f0e221ba637489c90de62832374c71d06921ba445947138b261c4c0c081330e4628347f089bc87ef18ec1fb47698c760e2c3b4835d0aba1c543a6874f002e174c30280490cee2dac35086e501a246dc2d2821500f2)) (q (ReplayFast.packedGroup 6 0x4a5c0098011001e31040468ba70e6e22548108c0e8f1717247ce403d9c0a374a01cc0130022003c01c8f5d0f1500e60098011001e212401e93230c8e00e401f85530fd52126433900b223e0044009800f007a4c8c44b84f71092156466d8ff890930044009800f007e00e401e93230c8e1fae433900b08e2138c3a6912d14da2e9a3c5c03d26460044009800f007e310455d854d00ae21942a145cd81ca3c7c720403d80260044007884f007a22347fc8557001e00440098f5d223e00fc424893b032e0b6c20b864110ce402c3a6912d0b9a2a4c4258a3d080246da2e6c203082e004c008800f0ff201fc01785bf0dee1be42e685c90b963e3404887e90fd61a343e48a910faa181c30b85311f7a0794726878a911b0044009800f007a3d74446911e911f29cc37b8f489093003c0088013007a3d7488f88491ff222363a6912d10ce1ff480548498bce003c0088013007a155c6d9886700723eea095c4f907d2223a01ec0110026003c44b888d10a20fa4433900b0e9e1d345aa912d1122212402b803d0255224627c888f990e2e9a446c0110026003c01f8197111a4d5c43380130022003c3a688b0911b0044009800f112e00fc0cb805712d6219c27c900b07b614344188af10e9a2e9c89648679882023455e48658e9a16c242dcb771ff120a6320935726ea1b8240ac523097231e2153c2a714191fee1078ee114311fde80389dd056e27223dfc53b034245ea3c9c0bd0a1d1dee3bd87328f1f0ddc9a9478d803a0c6c0dd47398a920c7c09880d51ee9065618f82c3197a382c0ca8d848e2f2d3c74645ed9caa39a407c91268bd312e417592110a3616521c5c38b0fce320a2d9cd93203a391a2cfc4790d6619622aec3f90a4a0154305452b92d200344c0400396222bdc27c87210e3a1434133816909521d840298797101a21fc29580bf000602647c583ee8a572bdc27c850d09521fd41f48687017e026404b88050ca64a52281c0971e31125663c852308021662180c9cb13be0adc18041d583aa016424a874d144a06dc2db885516222c7c61d89df20e228ca24ac01d063e07543a6899c84770d7400683088437016c2cc41d580b2007418d812b063e41c40ea821b130e3ab44cb421b8436370c052421b83aa2e9c45f88c5162233bc61d827283ab264c82f89c08257007418d812b00b218ec38e84610cee34f42ed86c520761e4a095c7310dd23a4207bc21b0e41007602c874f003a18ec07b812b13fe27cc846898d036e16dc42a8b11163e1fdc83889ce825718ec02c8efb0e9a1d3c00e80f702560754507908d0a9a26740aa81b70b6e215c42a8d391622143458f84f913be4cfc50d41d58c76016477d874d0e9e007407b812b04762bdc69c8855116616dc2da871d094e0754137908d1671075631d80591df61d343a7801d01ee04ac69c88b30e42099c1aa8af710aa378441887e115e20b1499f82e703aa423483883091dee13e42b484791876193c49a88f511ee1ce20eacd3911662bdc42a8a050e7e3a8c06880c71412368c0ea423b8c76016477d874d0e9e007407b812b0476281424a82c5267e454429583e9016a278c1738fbf06aa330c39f44959df2274211dc63b00b23bec3a6874f003a03dc095908d0a9a1254289823b016a22fc588872106aa0b9c16282c70592118489a8d3c892b1254162933f0aba0fa44c98503142115764c589e50a0706dc7eb85b7016a215467282e6892b0dbc1f4898b1eca308a1b7c9931eca481a11dd08d0a1a144c27c80b50e6e0ddc11d8d9f05862c84799892317aa443a11dc2c5267e0b9c17481b906ce15740fb412b94722834846854d1336083c0db85b710ae214c69c8af10a1a2c0c27c89dd267e286207bc0590e9e007431d874d0a5203dc7df812b13fe28e45119215041e316c418883715e22d5c3f08a8516063b0c4ee840d267e34f450c851f14621ccc2b4864f0bd904ae07b8fbf0a5201643a7801d0e9a04ac50081550ed21e3c62d933f106234e450d87e1116615a438e84750cee49841ae412b80b23bec00e80f7021e183c09588b3115a22dc69c8b9d15e233bc72487330e6e378414783770476488c16185b3164108ee73985291d86316c2818e1d070a167a095c63b00b2007407b8fbf0256118469e840d1df214a44ea89cd139e463453e412b8c7601643a7801d0e420d543a68efb01ee0b1417380b501a2031c0908da303aa04ac3fb41d59a7a1b146de91ad1b7504ae62a8b990f1a20c4206837715e22c840ea40f780b21d343a7801d01ee14a40958db90476261a095c63b00b21d343a7801d01ee04ac161836f0b6e06dc4ce898d1df2262424a855d8bbe08445a6830e892b0b0c4328907164202d41bb878c86df14a477d801d0aba01643a6885710aa34e45888b1f06de289450089df1876315451980b50bb61b144a792a5246e469a1b7c85315e2215458882c30e421cdc1aa837705ca3ccc59081d110c904ae4cd89c913fe06dc16185b710ae34e45ce8c551d8602d420691a705ce30cc47f40f785de240c07b8829133503de07b82ef02561ff47f08ba71a72263445f8c5b09ee17a49a742a786de266a052c1b71de10076381863b00b23bec3a6874f20da239c2a48911003a02941618495134e39ec4f1873f008606dc15344958e0618ec02c8efb0e9a1d3c83688e70a92244400e80a5092a) (ReplayFast.packedGroup 6 0x26ae57e92850a5e2f9c072898a92f734045e7807292473aec75b8072906705f45c6462789ee2cb2169c51b171643220bec2d105a5004e0be8d470b0e033c136801287571bfc41942c99146226c0c78a9114ca2d5c85b8c3f01d21bdc37c8ed71cda35e43c2419380920652096c5c91e064042086c0d5063e155c0248131199e04b40c986270e7204347dd82c908023d441d582e88c4f04b418f8557199e064c313912f0219154606a91e08a7717041018721116622e44318c890ea63a6c6488b5b07760ee426681b51dc903c62b5856902c20f1c535408f863a154470c8a41086a14ec0d1808f0dfe03c229dc9230a75023e2a88a41086a38640d180f1154a0b34167808e92e748bc8a992dd061a446a29dd1350a760ea242cc05717ba00344ce89f10e321d3c51c8a3310b20b0c0db89b50c821bac0218a2501624a6482d85228b2f432428e852122aa0fec2cb4859801a27c4516897b144a28cc2e489cb0e9e28e44da897310b23cf24bdc00d00ae2f744ce8509145a25ec4e5497380ae2f74006899d13e2142451689cb12e625ee3208719136a223c5df4973801a015c5ee899d036e28b43a78a39146645a467682c5253231d24b8c00d036e26d43a78a39146645a402b82c306364a643d2896713d2010c08e80b5257d259e2a986fc858f0b1c4b3496f8866250a4b5ce6b14f21e924b4c6db0dba003a4b3c2c3059244d47bc496388f243924a9c417194a2f9a151c3790545253e347866e9297038c4b746698a7a150433481a1212e148a4a3c9bd09fe26fa49dca0f09fe286a499c37f13a502ce059807281fb18c431481dd042900ee07e803a8837106c50048858c862212497c9af0cf226aa48dca6d1605245e80c856a922333bc39f490b8ba63052481c7e7085d23fe16382c900e523ce06888ef86320b9a2f4c5e90e5d032e06580728d571aac09f48e788a645ba46fc41505c9236e2ea868d1bf123460f2806e85a70b4c03948cf8bfa149237ec6470e311b2e08d811d012a0302364c6c90d96003a048c07b0121188e162835085470adc37e8dd0811b0b141518a7b01190a8e162807d04960a6c1a583970546188c46782eb05ce3ad438088d103ee09e42f0854900be373c99f849291a301f41628eb50e0215040fb82790bc2337402f84931b9d233e162829b04960d2c1cb8623073a02a406c8549179e2ad475a91be811b0b1404682e505ce4bac1a583510336233c007408d858a0c6c46d92eb049a0bac38085e100e649dc054834d11a2003c0d1808d00ed234603d88d10759236e1a583511156066c311800f11a3169c38a853e919f02a40b780d902ae15242ce90a12131232681382df0a4222ee25c852291630e5c7e3412d8aae0c7c06a812c91570d441a5819b075922867388dde912f0e7c1ce800e8b5316a40074445888a144a2c4c58900ad0336066807289772f741b382c50c461c042c183510cd6252a1c8c391151201ca0f1ca2d139626d495d89de82430b0c18d902f00f2067c10b8f32814f36ac16191a7097640bc09080a724ee300c0f1889587f2182225dc5d3178a181c25d9022912709349a6488d9e1e1c72330c6070c0a07d4200806084f309e40fb44b18bb612c48018660811f44d43198077011d21f62a2853f085a158a03bc1a3186901d627f8ba280e701cc03b8075001d1986330862890cf3edc2de486582aa45da0a2c1450b011b4636886cf001d10ae2158db490b7176c7914851a0561d1a425c3191c1521063668e688ff311ec2b447eb95fe367a393c1d104291a1e27c8cd48c271cdc5678dd28b971f84456443d8dee2c443fa871d075f194c2b442db8e660a3c39b42ab8746003a048c07d0759023629f854d0ccd01fe5c1850e807f0c6c173402f8bae1c02009c2c506d643ac819401195e21f847d7400f8fd644b40088013001e3f2401c9229011a1fac89680110026003c01f802f05b61b3427788510e16227458888eb18760242017c0130022003c620808d005e44b403f889510960aaa17bc5ff0a190aae01c9229005e2cbc896407f807248a40178c9f225900be620800d12d600e491480130022003c385889d005e13fc88f84f9112e00fc585885a805f00e49148ac10026004400783af10a217043a58b55100a2d14398930d00fe00bc3e48a91055620f456f82f70b82080c64882bb05721c9c5ad84cd078a10f436042ab8026004400783af10a21704006896b0e962d544028b45261a3a6c5888af70ff201fc01781e70b960aac44b42f790820bda2e5cfd725ca14341f185eb09021c921d7c0110026003c7e4803924520044009800f0e0a227458893250022004c00783af112e00344b5803924521c1444e8b110e422bdc7eb81690e3a099c03f87f909f2340c254877d10fa1de43fa85e7005e21042b483c712f63c0c34343af8e962d54155c2f710820bbc01c85cb06aa0aac0f282c521c10aae1b1930d040600e4914870911461f2482a88a519de2a4444e8b110026004400787f900fe00bc111822505560ebc1da8a690df2324430a871d0b7a1334833844726a1172e01c8bef24510bde01c91ba831f226c532820311462a4430986f905fa0be40c785cb0c2e3bac5ab87c905ee0394073897714e23c1452a484f89fe15a429683c908fd212e1bb837f1096408418b48499a2618c23f5c03924521c2444d8af10e62)))) (q (q (ReplayFast.packedGroup 6 0x1b341ae90c3271d00ee552863d007a00ec368932b001d08ee56d938e807718f4619871b10524e3c01d870911362bc411d88b1152d08ee1bb83a3060621241ae403b8e3620a49c780cf00760c441bb83a301432cbc1ae403d819e2a94206803d00762b34554863f0e364e3c384889b15e22d5c6bb8309001a0d7439b837703e100f62068aa5159a2aa438d892f10524e3c384889b114a2cec5788b5719de473451d8d4d0a6614b411d8de10066028437b85010d0a1a0c014805324122ba201dcacd15521c6c01d840d007a0c1e414938e807b036c6a7403b959a18f46198b09007617744a1862f0d5e1b3418380db15521c6c1ae870d007a1c24184938f12ce2b5a584c63d0da236d431886ff14aa0c1c36a4acd8c7a10b46198b0902062b32584c71b085a395c54985410a9a2c165bb938e95fb287433c8a2695f332345e34a9f8e062be438d831d153d2be638d938f15d73714571c74d06b92b5e006896d8f1a015a11dca1f0cfe1a044b688f50e363534029882f0b6a13ac2628b491aee08ea566c6d112de0402563c433086a040c97f81008b9f0ae42e74ac18e12226c4528b3b15e233bc6a68e0d1c921c2444d8af105b62aee8308aaf955a287c3428538955b1a0433c8466955719e434289750516289a554ca090cf22812553c9fb0cf227da552c9eb0cf2279a54fc3650092279c50e8c170e9a0d748b4819524962812098c0d50aae04c47b64a93932e19e44c94a89856e3fc2542ca8503322902542d29b0332055a541c5b50b6e129c6054a7d8972101253cc6bb15c129b62068d768c7f0c7431f4a6b90aa324a074c74f13ba075407449238bb6248a414c31b00391a661618f0b0e02177403943939b2a01ca1c5c8ff0e0103a6074805713a6273c3a789dd0e9a277c34c883115ee34e4578824f90aa22cc39b85b707621c82074c393139a0e2c07489d714d6155c2a4898913a206dc52c8829049d29ae074864107161d3438c89df063a2624414c1b714d90e4e1c580e900da154c1ff86451312011c23981b709c61d349ab89df072644121c5c74d134226dc4ef80e90c82275c101838b0aa622f41ff901d26ae11bc4ec840d14d62cf21c5c9a1136e1ba44ef89d7040603a44e6810d13120e2c02181b70a9229ac818882901b630a417f4a759aca23045ce8c890a662ed459e4a738bae01ca536c5b710a62bc493492a281d31d340744a5f8dc2148a52cccd71a1d03a652f8a5913aa268453989d7136e080c4e889df11c225643f38c8925f229b456980e901ce25dc5ad4a7393be297c968494b973a3224296853316b602844a54a6f91823f8c77a4a6d93ae26dc10189df0dd229b252cca5913aa277c4eb8a5f136e268410185490dd229ac5ad840d0a82036c536d2cf1b3d29ae54888c31b3d297e4ea874f13ba277c85089d90726332a52cc9cf00ae274c52c8989036e16dc42b8d390d31296602b874d13be273c4e989d514b2297c5d388c11a72423464786471399297e52c89b714bb0c741b2819294b3275c4e789d513a231cc4e68a591ad626da52cc9d7139e1d344ef8ba725ee275447089591bb9295e69c87c70bea37542878fd9017a1de20c2c18513b920b62ab8718901b27342e989d50bb6276433c89591242177c2ee8093134207544ed8ae710060f9c1ef8ce906c600a2127c24f13bd1dde47f82ea878f13e47cf418591c213e4287872102d2143438e84a912b2099c5f8881f0f5e15ac2b48097078e04f4281818d030a193c2db885710a62cec578873b13be1d348d246998a1213e428683db0a1e23844ac874f13ba07544eb8699139a0fa463589d50c824d5c4ec880d244242344c481b70b6e214c5788d650eed203627c883f173a2c443fa88571a9a1c8438e856b0b6e099c04b8185227d1a6627c874f13ba1104470895903aa275c34c883115ee34e43f08855116635342b485b50e421c7425184c304ce369a34cc74f09f2143432384410d32203445688b70fc233bc2b485b50bfe0f1c261880987de2024275480d93aa277427c850d07b63f5c22088e112b22484390871d04ce05a433b84a900a6181440685d90bae0fbc7698093000a2ce476080208d331d3c4ee84f90a1a3f5c284844111c225646ea83e3105a30ec7b7869917e21ebc40f85030fea215445f91870e9a2dd44ef450389f215ac2b48503027a01a423f482d939e13e445988ad116e34e43f08cef1fae14341f483eb0ad615a404b81611f2216d409e84c309d620b43da47778e9a277a145d2ef05161dda001caf700063f5a52ac5dd0bbe49da528c5471ced20d627c8834949f110c28640f18b82254a038c0710a1d008601080f0897712ec99f496b817a25aa4d5c52913551206010848091e7033c933448b8ffa122a30fc2ef0c3d0e5600c83948b3f17242cf48b1829a4c2a425c2c311e50b3e16588b0859b0b0c425415b8dae3212067c2cd02b501ce0678072828f051c0394141828201ca0a6c14d00e504060808072818b031403940c9819201ca063c0c700e5054e0a98072815f02bc03940a9815201ca0adc2cf00e5024e0498072802f005c0ad4157802e055a084c0170211005600a815a948300540ab4105802a0412083c015020d28fe4d9910d13dd16be161884b01f6422c1d183a12216446c2d782168a8710a42a78542947b4b8451c49e9836e266a4d6cbe713c9) (q (ReplayFast.packedGroup 6 0x43401ec31d06ca04c201dc71b01624e3c01d8a93007a49c455242758c8e2bca01dc275154e06dc01e8aa50e3602c49c785530e9a0d742db803d154a1c6c058938f0c8e00ec1fb428b90ce0bfa13ac03d154a1c6c058938f0516153413a835d0076191c0db85b707ef2dc47f6885285171c6c13a835d01624e3c01d850900ae0c2427c8c17155206dc2e685b707ee215418d934e84eb1c6c13a80b196ee02c20b2c4ff005502c611d81650e361c2444e80b106ba00341848bc31526000c1458aa682cb0594031806500ce2aba145c71b00761c2444e8b1101620d740068309007a2a9460b8bc302ca14045f7846115520d54162828b228644bc14d84b902e61662145c5a90fba100c007423b86c62fba058c4590e0a226c5788a81113a2c440b28b75051500f601e871b06ba02c411d403d8e360034184803d088200ec058938f182e2f0c0b28f9f0e0a0ad444e88a50a0233bc5548de10c5e2a4c0018aa70863450c8978701060712e4828428d8c2a0a34308428b8e420d8c55d403d8e3602c49c7843107ee0a2c18484f9154e2fbc1aa835b007a0b2c31083028c5f1c6c0588b048c430c647a8428b8e3602c49c78bef0e3600341ae80b1271e116413383630e1e226c5788d6508b200ec38d80b1271e305c38788a3152229e4976889b15e222745e18975143e4184145443180761c6c058938f08b2305c5e18709113a228c44d8bef15222bc41b192ed08620c24006835d17f22dd46a58aab143d10c638d80b1271e2fbc384889d1622118416286fb09f22a9c18183550e3602c49c7870911461f2422c80d505d624bc0f28d9d14d10c0e38d80b1271e1c244528cef19262a4a058c71b060602c4549843106c606c43a6835d1f4a03da218c71b06060fdc22c892f040602c454981650862287c342874d06ba21b47d286bd0d7614e407092cf174d10c601d871b060619e4575412ba56e143415c82bb106e29c44728cb481631c6c18183f701620c24220803b153e04343a68aa702560d72181c62115521104161831b125e01240ca8431152502c63108aa90076015c2a480b10a4624bc05a83031ac62a4c0db804316f518a62a48b7086070c0c38d800d06ba403422c40b18c422aa438d800d06ba0c0c0588ba707ed02c601d80570a9219dc0588b708607230431487a70c422aa401d8057088224bc31783030dc118be3108aa90076015c2a488c10c5224bc3d38523016a358c3f18a928c531c6c006835d1f4a0fdc64487e708b21884554803b00ae152460b892f040630fc57d82fe8c43116401d8c170e36105c31083f70c5e0c24006835d1f4a18a44608c89187e24ba314c71b001a18a2317c71b0c420fdc22c84171aee2e744608ba715c5188622c8417088200ec60b871b0636188418484ff1aee296441f81b7269e2a4c5538131809204c2310c71b06360b0c22c84170076305c5e1800d00ae2f741ae8a9314ea24f44ba8a1f0d0a492c5dc86bd14de24bc40c894b0086312a280c89d113622945888b5719de1c8413385008b53169c2d445018fea13fc2978d1b0b6e3784402856b030e027c5f883272279116601d8afc889f13fc7cf403b8e3600ec0ea938e884f054c05943a38c760c1e18f882c84eb1d349c7403b8e3600ec1fb870911362bc41d18adb06461c6c38488a519de226c5ab889d0fea2c440b2800d06121c846f0826706c609d455484ff1ba616dc2b58459114109d656d871b001a0c24162803b07ee1c2444e8b110e420d8c1aa82750da22294677889b14ca2bc43fa81650b6a16dc27181af07620c1c007862f098210d42708aaf08ea15a449786fb1fa50c1e0b2827f05362abc09984c30ad909d638d803b07ee09d4554870911362bc418383a3974e0d72183c6cd151909d6384889b15e222743fa8b110e362e9c1ae800d061213fc23087210ad60b141cf83551f5900f64ec867913a900ee38d803d06ba00ec414823b95824e3a0b2c6830cfe287a08cc4db259500f638d803d07361d3411d403d8e9a1c6c0068309007a2aa49c78b7715260b0c18c83110143036c633403d807a1c6c0508433019e0c1c08c835d0e8e0bbc79289828233028421980cf060e04640818317125e1884206803d007620a40678103062e07e433b871b271e1c2c45187c911ca05941668a9282cb010c1138d97089d046613a8307014210cc0678435081a00ec38d8e53001e0c5c13f80db158e03ec31d8a93271e24bc021870b0232228c44d88a511ca2bc459f844f02363a2c2538b4902ca2aba183c0a10e3610d4183800f0746109a183c71b07420d741bb82758e362cbc18340a1807a00ec220871b04ea0ddc03b830d0a8a028428086310c764e3c383889b15e218bc1d0839706ba2c0c406462f8e36003c2d386298e6e0d72280c03d04ea0c342a2871b0426442c213c8290ea1028601e8275061a151403b83770e3625cc3198ea90c76442c050938e861b3114080830d0bba18ca13ac03d188a1c6c13a938f0c7625bc31481011bd21c542a042758e3600f4497803b05de109c383835d113a22945888b3f0606151413a84610596260a213cac100750c0e06d80fb1c3e2a4a13ac213127e3aa201ec8290e3600f201dc677154a18f401d807d0d9e13c437a88290e364e3c384889d16223afc1ae82b304d609d4422846080772a9401d88290e36109c31e8943007b) (ReplayFast.packedGroup 6 0x1f240438083044e07e438588a311ca12ea24ac2eb06aa125225dc5db01060224362863d1d4218ca24ac707166e475a240c3f10a4504fe2ea813e88e33bac0fe8b5b099a1082235c5db1f111186390871d06c61a0c3be445ba536151222cc101016511364a089011499110e2ea921a886f176c38a42838586422c1418e0a882b1acc64843fd879a250a1f9c17d06a10fbe00482eb016a2dca1f2d1d91c621602058c547225e3b6c2918927008e01cc030842501610f7637180b28603202c1f742d38c5e41f20bdc5c7057a1eda0a2c17f02f6051424880b285474b54949831082cf059c0b4811c85430324291428b8032178c26c420da5f21af41c3886e8257316c1ed85b5179a3b0a082c5d51cc61a548e286051fce0ff41f9807d0cae1362038c071020a1914095855307fe22f422d901d16d611cc64084f3082904ae0388105041a01b4095899c841b04140388ed300e2041402c805708361d3c51c8a01145a1914023899d041a33b42a682710a1e143405a83db1d7a16cc23784f3084a409c7e281f503e601840a3927284e306dc7b34197881a11ba082c1050e9e075451c411985860a8447f4105944a01c44da8a2d0b82041416182c51396078c10187e91522185408c92710e9e0c0208cc40d058615341b68541034249c45eb4105945a01c4082811902ca065c67688a0832f065c0388a2d020a272c4da820302320594023854d0e9e1bf4138827591920232138ca390a9a28942e0803b1b52191c67183db10d6290c237419780e2289451685c1020a272c4da8203023205944ce898112122524500805708360a8c074874f1472295c4598c3b0e4228cc0c8c355011905962a68274823301c49388a0f136a04144e58a2d040601c4023899d036e039410680570aa61d3c180811909c613cc278902702ca0ddc1454165a6020d2c1a68597047a054400741198c8e015c2a98f471e7e11c41fd807d0122046426e90271cba22ac13890c8820b289451685c100e20c6c082874f1472259c37e8a010ed215649a78a6b1339049e42b885d173a1d4c6bb81651ba6137c95941058636118403840b1896a11aa038c0b1133a27c40388a0f136a06dc0828059145a296421b8a1b0636015c22d926910b219045b580a70cc207d42fe863f24a504163a78a3903aa01c408289b5144a02c44ce81b713e2010c5078a2d082e296421b8a1b06360b0c09388691bfe42844b841278f46205c08e844d016a0f6c98b4105941e27c4432883116ae1e3409340b181620434087807113e21e340824127945a015c2e840b18162043c03889f1105204163a78a391402283c4c08909145a015c50d8d0f000620fa047c0d50d7501c60248071011e1ce4500408f80e2023c320908c811f2894284874f147227c4038808f145a015c2e08a1b0836323c69c831f11661c841aa8b64811f14243a78071011e049a038c105133a01c4095c19114d501c608289b50e9e28e44ce81b7140227c40218981121225244e5878d145a015c20d8ced12d601c416280b902562e3451985c9032e0f741f282d316223c0c39082b906c21202169c85510d62fd42218c3e832f172428692b710622bdc15c886910aa30fc77f81ad082104ae50089f1130224244a48a2502aa22bc2e0812a83231d3c51c8a0115ee2c4458f80e9267e286c390878f1fad04164da89f1133a010c2a481050a82036c0db84f4820b26d44f8899d008610340c883db020a1b8406d844d103a1eb45f941918322041641481048323152429180b5020a26d44f8899d00860c6c1618191144a1d3c51c81b7023a1e9494c90a1146506463208628820b152422c81050a46249c31f86411da904161698105032e064463c42d380b211620cbc45908020fe40828549205a1d3c51c805908b628b421c86e1092a018467684db0975041622c85490a823cc40d090970a46100463c8105243a02bc3a78197147228b4676845b204e0b4c24a44598a9211643d48f310a82068484b88148f5311644da899d0a9227c4021840d10ce405c291858f016a28e40db811d0f5207549274867881a27c44ce83db0972113463c881d016a1eb45b7445990ce1524798854103421162433c40d0e9e28e451281d5145a32ec676886b204e2c440468c3b146504ae09586831d89211e06485208fdb0fe441944379396283c21b8a0f1396039420b8203180a3d2c42386f90fda219a26cc66f0ce6136424948cf86960e641cb800e81c7038c06f8a4c8a6f01f403c85790a6d22863a78a38905b0c744164867941e2ff44e548498a9231e41818522906f4184567802a901b17742ef80728be3215c46082ad0e1a06cc70745a3968a2bdc2d185f08fbb0c6c1fb439185962f3c6548eb70722054c16785811eae003c7968d328c6f18dc6f5478f816a0d5401f47158d8a19ba386d0611f661cca35dc55d03ea2c9429182e707f223fa2aec2e90aba0bb201fc2c3007d157637f855d11fd18be6a383710c5d18fe2ec8a728c5f16446a38b1b03ea18bc17586ff11fe0fe4305462f9a8e07d42c88b1b0a3618ba308c2c50c22351c2c3872903ea17a4175862f8c163ffc5394611858a04bc58d86a901ae3f1446787008b9b05f438044618a9a1bf222cd097243a1014291440384560d421fbc2c3253221ac45f81250f1e3a321aec9c5007607544e1874d1862272a098d2710163))) (q (q (ReplayFast.packedGroup 6 0x17d23c2c0270f791e06013804b26111df60138c508ef3009c02588f68eef009c0258de48ec7009c7b94761804e012c7d941358096009c09a475f809637723aec02700962f820e3c04b038d1d6e02580271e691d66013804b17bd1d5e0138e268e73012c0138f608053009c02580288e2b012c01388d68dfb012c77a46ab809625da34ac0271cc919860138e288c77012c0138e4a8c2f009c3af4609804e1d5a2f6c0270eb517460138a708b67009c0258a4a8b2f009c02587848a67012c01387808a57009c025876280d7009c025806a89eb012c3b044f380961df2029c04b00a513c6025877889bb012c3ac44bb80962fc224acc8b1bfd12063fe898a88cf19045b58660867b105c5cc42c1804e0b02181c86315bd0b260258027082e0b2438542c78d8e253a0c2d27b13b5050e87d806080c7153c2f6842d113215042ef86e2806f075c06385d703ed00d64e98185139d00ce198833902c63a3a018c8ff0aaa03542404027804e0b1c4a08031123a12ec01a803305fa018c48a80d505fe0e144a4800d12620ad401b8939028624b436691431f96234c3808e670605050e27f82c702862502018c2c712820cf448c8027058e250401a80310e0e228c3e4822503ca154219ec0631229009e49482c712820cf416389410e0e125448e8031114a2cfc44d8af1004e25240198c13059a119a24ac03511362994013894900663042013c929058e250401b8939006a00c4019800d126213e448c8027123a1254492870b15a2227444d81e515ee2c44532850d0a1e0bf41ed83e9016a0ad415b89351242174c3058fe509b9125624a892d006e24e421680271252003449884f9058e250427889350ba618e47bc81f31a0a2f12278c929058e250448c8027123a003449884f9006a00c40198707113a226c5688af714ca0794286850f05fa17ac05a82b712423f945f58944804f0b1c4a08707092a24b40138925114a2cfc01b8939006200cc72b8466804f2464494800d126213e41638941006e24e401a80310e162b4444e81e515ee143464783db004e24d226ec2eb0cee30e44a244bb858e29844a044958a5224a4163833d1281119e5f98914858f1d3c4a2803703aa24e2150c5d3058e1c02031c031006606dc031411f8bae349201bc035006600dc08f88a311362a4453282a1123a0bf437c861485e3151c5db42a1823e228c54892ed0b7e349208fce830e9a25241508935006a00dc17886b1127a2d6c3a78945129221ac5488b111186047c58f8920823f0b1408f892d1d6a1c042f08ba70e6e24741bb810116410bc62e08035006e328c30c42a185421d3c4a242a185421d344a442a18c82047c496908d122a00d4877893d0baa32cc7008920823f047c49884ff006a00cc01b8535107e210c3fa8a9116b6185430b89350b7e1724357893d0d1a089a126c04b0e3a1c842b4856b04ce128c0b18ffc844f44cc336411f806600dc08f8d4f1281047e3078057001a252408f8227173a215c460824d19262452126c82d174e2472113c033006e14ca08fc035006600dc08f893516b621c43ea8532823f047c3208940823f183c381811f126213fc0a1ca631e0d04562ec85d70541030615c8838814f1fd478c409b849a09140a68143090e0182044c07900f6233c45540878e9e285a042c62f0a4a10041fc80090eed020e31f852480cf18fc3044065828e0182031cb470235012e4a880850112012c67c88a48097012c3838978809713d404d804b23ae232c1aa835b06ee25640278955070a1d344c0404f858a1d7479981d1042e01f414c88ce8097012c3ff404d8636029c5b8404b90321f1c3d3806300ca0134033804b009e026c4af808701060214728822703ca07e4101895505860c6c55e82e901b602d408a894d06ca422c919409b8136125417882c312aa0b140608958878f0fe4169409b85e20b144ac82c312aa026c4be874f12f20306043808506f23dec1df409b83aa25344bc82f111fe0f0c25d82b5009a019c02780650096018c29c890d010e020c46684f30e0e227445188a5168a1f2459f82270386137431a863d08ce25742e18f9f078e026c5568be91bce030226ec2c312aa1bfc0418085058e13c44b242f185e213744bc42f189760134027806300ca019c02588d308ce0bc40f2804d00ce013c032804b00c614e472887c5168a20f427a44dd89ba0bc227ac74f12f90bc617889790e9e13d224ac979063e00721e3cb470106021408e42f1809a013c031806500ce012c1e3846709760bc44be84950a721c146c3889d114a229c1aa8af7167e1d4c17280b50106021408e894d1196035418c896112aa3f5c2cb43c7892a02d404180850ba618d438488a5167e2ac408e80d112990bc624a80b5009a019c02780650096018c25d8539010e020c04285b308ce170c38288a3114a229c3e48b3f0ea6089c08e894d01aa25842e882e50632255446582f1070a0f1c29545d186aa475a2d9c5d3016a020c0428709114622944728b3f023a25340688b1b0c16181c1ed86391e35165e1c2852a89e3039408d44dd83ca13ca25dc08709e225e404184bb09b913c627884f583aa25f2279c70715ba3942082ce6309e61aac34a8605238a041425691c91a8e0eca279d36318ed13c63a789790976021c04184dd8e0e228c3e4822703f2216a25dc4bb0c7625e225dc7071146) (ReplayFast.packedGroup 6 0x16fc65442a785de01b446441d195f237d2086c5fb0e0101b61d18a2b0e9a01b418e804d17ba0b0c06a855100de241c0e8908b157a3ccc50680db06ee13fc86888c1173a14d44b392c280db0c1c02cc647021901360268a0d00da27bc3a68a3900b20a9c3af8a2b0f460b2c5c68a31238248623d1c06d009a1d7c51592c30e9a01641538a0d0c8228e491f907501b60c6c1618dab205d1d7e02c89e90e9a01341538a390ba632a4074833d969e2c0a02cc74d0c8201644e4882d0f1a1d34026921513fe283403689ef147228ac02b8d3f174a2e84037883f173a0dfc1c48387067a1fd442b85b30ad61ec43cd8fb080b31d3451c83850e9a0134506806d13de28e4047921500b22e94515404d8c8242344cd89e9119219044d9806d13de010c64988570586013418d88d080db01b43228c9706363b4c464406d80b21d7c0368a2b141a1d3451c89e90f46154c4ff85b710ae214c69c8af118b635941ed881c8f471d7c3228b708ebf3b4c3a682a684ab0a6412a47178bae32ca1e7c5d7079e181229dc6a119f5138e0b88a84897f138c25f43f78a6620e20b7c04309be05bc07742ff9dfe1aaa145c26d1a8d09062c78d470b0e439c86e8240822b0ffc08a838c8377163c6a3858704860a2a0b7c79f0b2d046e3a6806e810f0b1417382e525d6188c04480d902de29040ab80c680df00744fa806f02622642037c0710e06021c50c806f1c0203a2037c0710e06021c50c806f03aa284c0dd8a15214201c400e89f50e06021c50c806f03aa284c0dd8a15137e046c2a98967063e09d44c887fd1405046e038801d13ea1c0c0438a1903aa284c0dd8a15023604344c841bb935201bc50886b10fba21b44df411b858a01bc3818087143201c40ea801d13ea2f3c85085cd1b2a26fc03987fd1092280a00ec703010e046c501850900e2286400e89bf00de284447881bb14261d7c5d3411b80e22864284801d137e01bc50889a911e206e40dd8a130b824c3c43693110d6214ec50a8ba706aa0d6c1b188c1117e03a42788d390fce18b4046879514fe2b4c3d2810f017e2e0200ec11b127e286452e899100e206dc70080e90636007418d806f14221424509908907ee2854046835506ce03dc6738928825734e45ce812a8237280c038806f142223c405d8a13127e28643af8d652142285205dc5090f1901be037874d00e101be02c864100de046c84680ba8237023c03740bb927e286403786410176280c39b88c1173a13b476987fe81770ddc0dc8933063a20b41658bab13ea0c4450180db1c8220fc05d85d90ba62492037c05900de046c4c842d78baa32a208dca130e6219040db811b137e06e42458a030a922c3417f86ff11fe0b5c44a42ff9352080c38b87e719120bfc06d8b8d0a8228542068b3c8e2f230446d411b942626a438188f106362dc41618b0d1b5640bc5b48a0301b6010c20b811b0e721e8a037c93f0e6219044c881b7143227d470080e90f1a0b14509871700de07cc49e831b0242325c8178f451406036c4198745142901be4d48991127e1cc40db8a190f1a284c38b81e51c0203a416289e5008624f418d806f11822e346b28a14927b24fc50c8e0101d20b140db81b9169e236e746893c8e2f190402688db03721c5c50a493f8e06021a49ecb8d142924e60db8cc48f8701f403c85788413165c3e182088a631bec4348b570a6124d63fa883e8317062c3d647bf9cd2294c56a863d0d9e1efa077c1b717e603bc08e4931945638044ca48139026165a465c98711962652497d025164124b60678101205d11ce03981211e8910fe1ff846f08e6134421f8e76811f155c18f808e91ef23dc23f492986ee0c3a465c203119524962eb927f0755248603e86d31545086e02f821a923b0b0c310491980e6148248ac07d00f24d72486c58f0d4a0fec3b848f7904216ca46cc995142611a44e148d78baa19b2466c9871372387c4cf48cb974e32347c648c98e9a193235dc0d50632152c35d48bd941a49546bb86cd1157103427742ab87420aaa450c9b51606268244cc8d90da23694007486f8c8639e21dfc1a117ad097e1df825f038d0f966928747062e189410b43d782a60f9213dc5d70bb2031a0d1c2cb10de003a091c07902a2048c00c827b058a4b340d1858307ae1c0213dc123177612442f08eab21920914912827b1f0521be1cc92cc88af2fb40a2c03b0e39048e0a881450afa161c006875102a205142be85871ae600340be8f3b0246091404483550732067c1bb80711d6a02cc0648b0f0c990516091817d034606848c081451d55048e0be807b0246068c0a88353237222c20a2c151069a3cec2448457028a0182433c313062207e453b486582a6160242cc0cf03de210e18c927f205d20e6340867f097520ae0da81af105612ea298d2f30a6104ae677812a903b4d5c51847ff935a284a3f4c48113c511862e884ba818314cc25d4027804e0302025c04b08c11136025844c8f8b012c7fe40038096000a093c04b024d038e013804b01c51ef6013804b15051c36013804b0e1917c602580270be11eb6025802712c51ea6025894a8043009c02580208a77012c013853a8823009c0258410831f009c025818e8ef7009c025877a8f4b009c0258f5e83db012c0f6425d804e012c12e40ad809602b2055c04b0155001e01380068f1f012c71145f5804e)) (q (ReplayFast.packedGroup 6 0x26e4021870b113a22945888b3f19de1d2c4e4871d0e4206b4342868302ce13743ce80ee80cf00344df8059138e26f44a38067088215544c3870711362d5c6e9852d01be1d2c44e87f5162223744e4871d0ad21a0c1e5850080cf00344a389bd0d8e26fc033889b16ae35dc28c840d0bb623ac12a82c70cea19bc4e484750cee2232033d09b00b301643a689ca80b3162403386d5060e270c1ae89c1133e01644c388dd032226e42a986470e324c3c10681b71c0203a413a89bd0b8216dc662885710aa214c1b18c8916222bc498d8fab20c203020c8c067060e270c1ae89c1133e01644c388dd05c226f470080e900b2261c0db806703223312170c0430b82105c925873917721af442f8853102e3a6c62587a90dfa06b4299406780b20c1c36a874d087e26e44c38067137a270c20b899f139623743af40678c821b541838059087e019c37080db00b20c1c36a843f130e06dc5bc88cc80cf2c342a4852305c2019a21fc0470c8a154c1ff843f08de10948a4863f176d0c1e3a781d51391016618380590dab26ec00e85898e9e2722183c74f1392007418389ba8ab31bdc2df8b110fea315a08ac5550229153620082d28a731ec40ba44cb8e3a1c847b7826709521f1222fc20707020be221ec8a70ea6226c532838302f20eea1f4c2030f821c1a1d8c2cd13e50e46371854486df034413d8ab0869311dc2b4430d926e302485642c1836a3312159c2cb02463ad43648391179e16243c390c8849f17b4411402b8b8221a45ab87e10e724be498d802b0ad2107447b401ba2ca006a126c5df0bba031c36a4095812a0bea0cac3e91b35058e57887e1165a083c2b587b1027904ae3ca8596823f343c001883e817712342e6408b9e4a16a2037c435061a151202bc7770581013e08f892c803b1d3400e80710116046c18d804f02561cdc39982db20c21abc03788550b6e39241d885970e421e5402b406f89f22c443fa934f0e3a05142b485bf1849013e18d882909f2190402788bf0ede16fc9a7404f9df203a439b82db20c20ddc02783550e4222dc02b8cef0f223924299405789f222cc45688b71a721f84677850f0ad6324c3cd8097017d0076284805712da007202bc06f118a33bc4608d39117e13e402b850d0c822c4438e84f90fea15a4251872104ce15ac0b186770bce00941ed84bb049a320430287af087a075c2eb87b901260c9c09e81ad000501be03884f900ae01bc05d850d07b64d5c7894175812e058409e406f80e213e44188d390fc222cc38e872104ce15ac0b186770ad2128c23a87370e660b6c0c686af0c9e132c46b853880af015c037808b003901be037807125b205d46478af71a72093a0bacba7137101be045806f0235022e284896c80df01c445f8b11028a192c390871d04ce1fd427c85690ad6128c0b1808b1df201bc074408b91ea1f12037c509117e2c442b2872106aa231467788c11a72323c649813f1315015e0388ef900de02ec038850900ae046c27c844101d2022c45988ad116e2bc43f08cef0e661cdc16d92d90ad215ac2bf84cb031a17042d987b90f62028c09e805102be05963d185b8811749c4045413f863e021a045c5090176015c08d80710e420d54037814502561cdc6ed82c506ee1c441a6824501b2238a037c06f0176191c038850900ae046c769808b0256367c39987371e260b14357837726ae1a342ea813f0f06117c12582b28257230445f88c51a7233bc56281118b6e06dc001408b8c8e01c404588c502562442045cd9f19923c4a037c647211a01bc38d8071017604444c3834919260b144298af10115044603780bb00e2142402b811b02223be407441118bce13e4162808b117e2c443fa871d0e4215a42b5905d04ce128c0b188d5130a1f1427888cb08f6009a045cb8d1e2501be038816500de2704045836e80df02ec0b280710e3601bc4e18931022101be05d816500e2142402b811b09f21704037822d022303a4045cba71fc222fc01d8b1119b20232037c1650e36261c1a481b71926331442a8355162202340a2406d82ea06fa026c74d00da1e3403689ff0e9a015c03784f9032a191c0268a2314721534506877b0222022c39b80db06ee2c8451e454d832a15343238b71211a2322088c8c519de23040ca806d13fe04ac2db85590222266a3bdc83f173a2bdc4608c5b0a1e0f8c3bd412b918204ac46245a387d6316a153c8bf0fea230469c850f02c215aa107d06105b616ca0cac2a70092083c4f7806d13fe0134511874d0f1a28ac0ca8c731419083e1538829054e0c6c03689ff0e9a1f2c03784f9009a083c5118a2b0b82168c42a87fe903b323c4ff47cb854e01b44148056854f0a9c036864d8e9a1e32153c9c90e9a01b402b806f009a27fc1078891147101b6036874d054e19323c3cd81048a054c33882cf091e003a153c06d1336207450689e913661e1c4f78849008607e4153887110e62cfc3e5811d044a02d418d81e5234d0a9e3a682a7145601345118a39207242848e047878a921e1a424c06d0e9a27a451c8b4f0e6e0ddc799481d854e28ac40e85530e9a28e429492c300da266c48289b30ebf06dc39c875e903b1d3451c8529054e28ac036899b120a26cc40e88530e721e1c961481d80da1ffe4f485b68fbb1d8425d42a7854e20a44e447a396920e8a3afc8530b6d0e8e2999304863b) (ReplayFast.packedGroup 6 0x324c4ca42d7822620a4850411385ae00fc320862900e2007c01f8641105a20a4165831b1b5640bc06d847302260b9c1b4902716d6100429284b503261ccc39b86af06ee1bd449782912599064e46081931189075645988b703272e746778dd30e7d04863a68308807f1d3c026803f059607543a4403f8e9a1d3c01f804d00e200744fd891f003a064c4c681b70b6e214c57881d51aca27e201fc2cb267e1d3c026801d00e213b44fd831b03aa27e457a8d651996333446089f706aa2e743208dab007e4a04090902f24ee0d947a244e5a58a27e2271c5e10cca051c1a844dd8bc224b226ccb75041d11160d783890775106e07489da879718fc0dc430980e228da170c47b08ee1182143c5c3114609a44538753113a1fd444d81b709be0eec1ac81290eae1edc19382bf0bda07c623d856e8253170c4528cef113a21dc44184f109ca19ec23b86c30cb103b64528b3f1136299444e89b50aca0adc6038e17100a036c27c84ff0a0e24ec20d86090c2e2b543ce879713e201240768043036e3dfc1ac86ca81db036c4ce80ed01aa152c09481832189079e97588448373149404284010c060eca08dcdc9058a1e0c34683cb0cda019459840d189ba334a04ac5e320f5021e2e98ca8803f007c31c40378132025200fc01f006e06e417040378236285c01b8a1921f2007a01bc31903e2274c0438a8b00be046c50b82c506d61aa42a680d105ce04bc4fa81f3006e02d429d8be50c6a0a0c2764087863207c44e982c5003e1cc40f3836b0c42021a0f3c11b142e2844382889b15e222745888b45063207c44e982c5003e28640f380d51faa241c6ed8a1483cf28640f3872084230c6416180091096237a104c211120e2c5c06341f18236285c712801f89c62864104889d16222c7c4e98639003e286c2718a19041222745888cd9050d007e00f84e309b1007e4e98cb3137e138c50c811b142e07c450888f10b7e1bfc2e985d50bb2175c5098a150126082444e88a311362bdc58887c91522299418489f51ede2c7c390871d13a60d5405688390ee61e5400f80b504f603646918be5166219841bb92b8803f046c4df82e705d607944d483210406043c30a8225017e111400f43098ba6284c10488a31522227458885d70bb21bfc2df89bf023618fc184872106aa33aa21ec63f0bfa17da184c11b142e23c44d482030c2a10341848a03059227941dac555176d0c263718b0a810718bc200808285fb17642e9884285f70adc1bc889d1136229c3f88a650ea6301c198833307760ee412c809d1055095616682ab01f6169c2a140d186d60b1417580d104f62c6c2f4860a83e3046c50b81f116ee2642106cf63114907c608d8a17143608340f88ce904a90a1e16283190736212c5ac8a85062107c650d82870236285c18489f50e0a22740f886f70df23e1a143c68304a907c650d830913ea083408d8a170e0a227458888a70ea607c427683b509f613dc27e86fb113629943f8810f11e20a1c1dd8937035e20ac27883330f3e274c07682fb137e0e6c16642879136299408788f106ee0b344df843d050e13c43cf85ed01da0bf40fd89a8876b3dbc12a41f18612046c50b89f50e0a229c3a988a519de226c5ab889d15ee083450d88f1100a0ad40f889bf0c5a0ae4143879b04510a1e342825484531e9468141f18236285c6ea88f103e20c6450982291406422c16681f906ee0aac8ae83bb077224dc26081af036a0a1c060422983e2284c08d8a171baa23c4564808104520ddc18880db1c8108a61dc89371f2e12ec29980dd050e4572040c1af01020eea106c3090a32079e4fa810f0236285c384889d16221c744d4836111e20d8c34184f10ee6046c50b8709114a33bc45187c9113a2bdc5a2822903ce0832114ce4f0b6e007c1da82288613046c50b85e709c628641848707113a2d14588863901aa19141aa835b13a60b142f582eb142607940fb8adf0436311a322c11b142e138c5f78a188c73264408d8b77142d17ae2718a190bce41c40a243098bce138c6ca83091432046c5f58a1688fb093c23e458994763e4435545199432138e3a58a1a88b7178c2f0866b09ae135422d86228847204c21140f58cfe2faa070c0e101ea1c3a120c591048111760b88a4083e3138c4e9839b0596046c50b845d01161c2444d8b57140614644fa8e4116ee036c0f889908a33138c4e9839b0596146450a85db0dae37244bd451989c6274c165811b142e11743a58a190e12227458888011422310c401835503ca360c7fd8b5889c71d2c26cc11b142e1c2426c889c88bb1d2c08d8a17160211744e984d996222c7c50c445d8d9a441a1fac1ab01c2045a1e5d02708020ebe30582e30a490d7618c8b2701b23f921a0c2cb119e0c1e271835285c3046c5978a1681374bd426c40658496091404d800f09063ea403242c787ea246213ac3830b650996271834a84ab1d2c50c420d91e2099425d811b142e17ac384889d15ee1984286420982361c2450b41df945a003450940559a5218e42e98b6116d639dc2aa855307fe046406b852500aa33aa0d6c1ad07ed064644e87f516221c741d7850080cf019c4cf40af8e021d1c33783410cde19b422e81df0eca0fe4057854482cf17045ad828d0411019e02c89c700ce27042ea874b0e02272481b8bee80cf01644e388dd00ce14a42a58547130e))))) (q (q (q (ReplayFast.packedGroup 6 0x28c4006813304160a641a5817102ae02a4165839b062e084c515807d03f21f0c1a1840d08722a74178886b0fea0c7a1a1c01d146a1c3c44e87f5063e32c4918431f801a007c78c89fe84170b2c1cd830f047a441c0f0800f09b613bc105430f87360b2c0068473047a0ace8838d250bae04043e14263a46228d211ec1e107360b2c11e826305664b3414e835285670034542805b02e235244224263803a1abc51a839b05960c5c0fc8b350dbe28ac5768262847b07841cd82cb001a08f4126c34b08ba0d4a11ec1e1053a0866369800e83c30e6c006807b00f208640d081990682441c0d1803903c21b94373860684330e6c16583170432441c7f7819d1835086600e82cb07360c5c0fc8a3514621abc10c88b1075228ac576919284331b341658019073638b418b41d38cde0194336414d818a02ca0a2c52b111102f6286850f017a1e9202bc0a308f611dc02b413f803a24044ed8a2f027604dc1704131803a148c17382eb07a2075c37181010641048e1b3823d0c45048600e90e0821700744cc8fdf146903a665482cb01d202cc0a9814d001e0e5c18b82130b623e8429f40e985960774594831681931c24184408f86d61842046c37f1c0501c63bb856c803b1d3400e4059801a007a026c8ff06da10941df8ac2803b007407480710e9e3be4026403d8dfe093201cc1d30efd00763a7804d007200742f3803b01190076381812102620acc4608b9d0432007401c803b027e023c21f803d0072086401d8059056623045ce801d011e0b1406481450fd2042c01e82b3118204fc5ce8219003a00e401d808f0192007c09188d9140d048e6448039173a1cc40648d0f239e048a00ec0390076007401e8059070a1cc4064813f267e13b49408039027e2bd499f80c9007a3b4c34b4219975e0aca091c13f007a032401c8059011e10fc8ca87fd090208645c889948217048c38091750216175c21342b3827e00f401c8f128433287c0478996828b035c31f8466819300e43a68071027e00f410c857f0e9e03240a2804c843300e43a68071043203243a7804d007600f43588ce3117e474210cc74f009a00e4064803b007a1d340388059070a4a0a0bfc7010dc6456a064c74f009a007401e80c9027e27e47a1813f003a27e401c89fb0e9a43bc03840c98e2e45d4159817d0a9200e406492770a42086402d817f081508660649277043246d403040c9856605f42a4813f156a150405984db019210fc21c42b38a9204fc8ba80a925360bc452f413f827e19dc15985d30c9a18dc1fc85cc85af245410a42b3827e00e401d8130827f1d3c026808d8e3a22b4578803d00b21d345d3807080731d343a7804d003a00e4474933f003e192c01e8059064601c47f08ba7118222fc5ce8b110fea1c841aa836106c60b1404684ed1b2a27cc2b58569091604cc251898d069a0a6c25d831f075a1ebc40f82e70306031c09e83c301ce11fc2648534811b1d3c026803d00b201c45d388bf16221c841aa8cc900724cfc09f808c807f1c0437f84e2807300e475a803f05660534364403f807e0b5c01c4189831225a216bc2b302fa32ac2e642b3858a2f3a01cc2c5007107563368a45090e249c0304193a0d635da089c51d125612f4257866c807300fc6e48bcf0072246401f8dc9179e0d0c08983930165044e2a4803f1b92044c187801f007a2f3c01c82d701b6042c0d0874700e200f402c8193174d00e601f8343069a0d546e48bcf02260c3c00f824b048a05fc6a38061009a0acc01c83450166086406d8dd703aa1c821a2cbcf07250ace01f8dc9022609141a1834d02fe01845e7803d00f60e4c15980b28687044c01f8dc90e02176c3358bcf061e092c122814701520534030800f04320d1425c84b50a46154c1a14345807e372438085db179e02a40898245028e018410c824b029a003c335830f0a4214942a984b3068710ec270874d0b550c3e12582450246484c864800f09ae3d5c4328347179d044e01f8dc902260c3c37f92bd02f90c3e5e7815306a5044e01f8dc902260b145e780a906a5044e1878113067712f42578670822700fc1878ff502250c3e29085250aa61fb49b6411380c24a9401f80610dfe17546bf85990a4214942a9936c807f00f401f834506862f3c75a81530152051c0cd81131b0219c4187831b89263f9c2578524861f1d3404842b38432042c2ab88bb05ad08662a48814807f0b145e7803d1d6a32cc66483930166067c01f81130432091419d88e28433188c33890bb204d044e4b48fc2807f19ac3119027095e12b4292403d859600fc089803d179e248c159403d863600fc4b382cb022600fc380803d161a4d7c80b90c904320f5430d91791259086601f811302460864798839726f900f601f811305961c0401e85d90ba6175c1d58d1d24ee0c3c28a83d6861f044c165803f0e0217642eb81530a4a16149c490c8807b044c3a7804d05961c040068071007a177c2ee8153061e0ddc0a2430f85964b54966403d82260b2c01f870102460eac28c8377061e07742f2803d1e891466089874f009a00340388145965622b40a24473a59a2a1402d81710d45044e3a6811286cb07641838d6e8227044c09842d78aae211a139c7af097504c63a7804c8227044c414803f05ae04c4038803b19c622fc42a873322d209cc0388c3b115a22dc5788cef1aca) (q (ReplayFast.packedGroup 6 0x1b1c2ed866f015e0a640ec8215058625ea0aec01d146a276c0ee85cb163d056e2d487db0e8d02be01f815b0bb623ac1e9838a807f0034349803f015e1bac258885b1076201a057c03f0cee1d2c057815d24622fac0aec01d018b28d44ed8ae5133102be00e800d003e006c3a58677007e031405782ef1b02043c0ae8901146a28844ed8a2914161c741ad85c109fe338c66288b3115a1ee40bd883f035e0afc6bb8dd301d703ac20e86170f4105765f5815d13ba288c5068a2b0e0a2a5427f85c1113622948568f9f16ae33bc15f8ec70bfe00a44d940af83322fac4ee8a0d09fe02ba0ccc01d146a28845148a0b030a17040a0c4ff19a9031600e803f0d261a4433b874b00361b1c0628141034228d44ed871d11661f9c93c803f0d261a4436381988343003400f819917d6288c51581a1152a0f6c89741a193ba27fc27c80ae833303ec00682cd21161d0c41d8675200615120a0c01d0e9619dc131810b99c6215444e870501ff007496940cd8a4214942a38ff28197007408540c5803a1b1c6c0803f0dfe178c2f080cb0cc61bb40cc85a70e8e13847438429020217ec29f80c5016605c40b985251096158a062c01d019a03142b140cb81fe050406580b28333007437786650bc2178c37f803f0d2636043a5801b0d8e003c0cc81a12469066600786ef0cca17842f186ff007e1a4c6c0801b0d8e06640d0c3a102020a9467380cb05d605c40594199803a19dc38e88b90ea617842f186ff1a32276c4e387df189e032c09983dd133106066868a0c807f36043489027058a365401f411b88ea15b205dc0d10b6902be51589c907c2288a032c7f50ad62c442ac8721064e201201ac5c50b8e097200dc0af0342092c363868d0baa19b400d839f0176003a00dc01d015e006c0d086c70d1a02542ea866d00ca00d40c08ebd0c16190c0248b3105ba409c1b482e3095e3db408d855a83031b1c34685d50cda00347f384d72229006e00e86c70d1a02bc2ea92a5006a006c1c6856103aa20ca04dc1810135006e0068731006a1da400d85d50d8e1a343368475003e15a455f884c815f1b1c2ea868d0cda00d400d84750e96003400f8705113a2c443fa856909fe09ba01ac01b0baa1b1c346866d08ea0684006874b015e06640f0807d1fce00d42a58112806b003400f8705113a2bdc58887f5006a15a427c8b1f13fd0786363868d034217543368199001a16a43a381e11fce2b620f0c6c70e8e1a340d085d50cda066410c84d51d0e32c48e48ad883332a3404a824b001e16a40f040af8d8e17540d081990e8e479436381990e8e4b6c34685d50cda068432b86070c1638cc32180af239106663a5801b034216a41258e06803700742ea86c70d1a19b40d081991332006c0db823d04161bd431a89b1049a16a42db824b10ae276c6928902849b0074363801b03321a342ea866d047a082c37a86430c6a1d9405785630a79082e10581a0847b003425584cf0de208f200dc01d12021754363868d0cda11d42f3800d0c961d2c51a81dd003621343eb838d1a7222dc12389fc83331754363868d0cda068410c8198848f132c8a842198c86003410c84ab099e08f61e7849284331bd4105c2911b7d06662ea86c70d1a19b40cc801b803a27b423a800d003e282c27f801b14522f9c49a81dd803a003400f8a0b09fe15a200dc4ef0c6a006a0ccc01d0d8e06841158199138e1d2c51a81dd0b52092c14c89db030a16941bc835b06624c9c3f941dd8baa1b1c346866d0e8e077496d841b073e025400781e1891a13541c841dd803a1b1c3a3874b146a0d6c4e382b706ee003400f89ed0e4222cc4568d390fde0cc411581a114424db4647912f13f90686346844283330074363800d003e1d2c51a81990e8e441c70d89db13fa0d6c39084f9116634e428683db15b205220ccc7430599042e08589da820f0fc41ec40a3801a007c2d48dd314190286050839b059600340518079020e0c5c489829904260d2c1a9876d02e2055a083c0a1020e03ec0cc84572461066600e80a1020e03ec51a938f014a2662083c0a3001a01f41cd8341053a0782051c2cb001a0e6c05181992372041a0ccd2cd03320992051c2cb07360c5c00680a3034207641268353033a1b9488341a1803a0284051867705960e6c1888317001a007c39892cd042e35f409986cd0696441c37586ef06aa3fbc2d4857906320b7c8138047217611b43b484650ad621343eb8d39116e1c7c3fd40a385960e6c18b870103ba085c30e85dd0c4a22c488390cf09a6397437a40a181460b2c1cd8317014235bc422829905960e6c0d083168143007405080a306aa0b2c1cd831106322fbc49c899883c31f0c88341a1842e1b342778635220e136c7f790ce81470e6c165800d01460c1c1a540a381460e6c165800d03320a741594199a59a094402d8a8481470e6c165800d020e091c0514107a2c60932051c107220e028c08182188147028408391070382036c0518709113a2c44390835516b21b4c0cc800e81470074006801f120228bc50584ff1ba620fc5ce87f519c615ac2b486810ca620146a680a305c1041e165800d07360d9448781a10b520c6408340a1803a0e6c165800d003e28d40f0823d220e082c126824703b216a418b80a11419082e1cd82cb061e0c5c1058f692599082e165839b061e0c5c11e910703c2) (ReplayFast.packedGroup 6 0x19fc671442789f23d6a031c63d00c500f62e9803c853f422c14f82cc806b1bdc01a440b8df615a21f4c6f90a6101362a3804c80c7395c03142fd8bae0bf21f0c5650b310f762b285b087af15942ca40178aca005a00ac56500290f4e2b28a4082af15940ab43d18aca164a1e7c56509310f062b28496877f159424943a58aca126a0acc56502b10e762b285aa803f160400f43918af6007a1c6c57d003d054e0a9801e871715cc00f43798b0a007a1b6c58d003d0da62bb801e86cf15d400f414b8296007a0a8c151003d0d962c3801e86c3121400f43538b16007a1a4c5a1003d0d1e247801e868b167400f43438922007a1a0c489003d00160028470864f153c524409d813a04420c0c18102210136018804c854f13e41534321947e04420dcc62f03710c7e2528808863713e41a4428386320a0a071cb7d01c507b601287a48047008c0f6430f80be4e22003c025000d0bf647f82fc820b1754082430b8596233a183c6cf08550c0e36685a485a3163c793424185a20902159caef03a90ac61e688e6854b160c00f42138dfe177c10985dd05210a762eb85d902010a560db85bb1b2e0f02148c101062d0536371814c803b007473e4273803a49d20c2c01d030909be00e887c84d700742264265803a0ac2131c01d1d71052600e814884bb00749c7424d803a10ba123c01d1c7908f600e91de8437007491a420b803a2f620fec01d0641079e00e89b083ab007448041d3803a157a0dec01d145d068600e89c6822700743a84111803a28d2078c01d13d902ee00e8560815f0074505409b803a158a04ac01d13f9024e00e899880ef00745144067803a2882032c5db0ccd012e00e800d0ea1011683082db0a6500fe27b8721198a22cc45681b7035e34e45ce8af1165a143c2978e7f174e006e16d80aa801b1b1c00d874b007e02bc03b8045003a1cc43b4800d003e192c0258901146a28845148a0b01e227f44d8820b0b820864639930f097613c499e87af103e1e5420d8095012601944188af716ae215456480ba80cb00744fe859b22a202fc1f18c931d82140a025c00d003e1cc4382889d1146226c4528b4515ee1fd43e48a9116ae33bc5c9804b1446283451589ff063e26cc7c88d771596168c3cd8e75083a1c52025c705113a2d145c988a519de2c4457b864b00ca012c08889f880cb091c4fb404b97de0d54382889d0fea1da42e08f9f056a15a423a866d0ce2178c2f092eb05d6031c0324045815e01dc01f874b00361b1c02283c30bc231b4336847501e2003400f81d5001a007c033804b0342281a033c00d003e0684502404b801a007c398864b0b821c145f7889d06c60d845a28b1117261c7402586831a4a221c278811300ce009c04d40f1803a1784336848d08ea0064006801f146a28845148a0b03ba05742e084ff109a1f5c0e988970f7222dc15a8fa6808b006c3a580af00ee00fc3638044813b4b0c0c04065a46201945bb898e80cb13fc5bb88d513261704382820b113a14046714045803a003400f81bd0a12027451a8a21141626c400e84ff0b822404022809303c2025441f806513b5011627f820b261e086425d87af008a10746bb883f173a2c443fa8857163e15ac7c8813c808b13c440584ff005217b40fe80f1008a079c56f904f159508661b182c084171a0c671888d10aa127c2da41e7805213c4068880b0b6a0114181885683c3374c27f809f1cea1eec3eb856a813b1c1444e8b4517262294677889b16ae228c54887c90fea003400f81bd03c2288c50689b30b6e13fc6bb8ac91ba63e442da81b50ad215ac20e809d093e1c520f0c01d11fe00345f7835503c2381c04a807324ea079c17540c580e603120f0c8ff01aa188409092eb0cde19c42f1831b03ee120c10d852522fe10120dec01d145223e45158a1d140e13fc3828beb17de227444d86850d060d8c3fa8b57097614042b58e750ec5031648c8a7d0a45026e383889b14ca228c548880508be1d5c1028d671a8213343604077803a00fc3a586c7001a007c03b809b018a092c5c3866f0ce20d5437f84751f8204cc2b6884d0fae2cec45b87070e4228d2062c01d0136006c3a580af00ee06f41668e07018906f600e827f246a067c68a870717d623844ea89d7134226dc4528685040633bc6a0915d099a1ef20cfc01d08c5026e00e807700fa00fc3638079049202bc3a5801b001a0e748d183a1052a467c37f85e1092632b425586f50e86192469886e324ee33aa03bc01d015e006c36385a90e8e01dc04d800f033e06f46988648837b1b1c2d4874700ee026c007819f007e00340de900300be12ac55141bd8d8e1d1c44b80af007e19b4338902b0cce09ac5cf86f481370074057803f00361b1c21484d509a2192433886f504d6248203bc01d0d8e16a43a3803f0036026c03b8095220e225c2a281bd0dfe178493b86e324e906f601f86c70cda4a940de40778d8e16a43a380770d8e1d1c0578545060a0c2c38085e309b906f6267892081371b1c057803f0e96006c3788a67013501de03b83a48137007432485a90e8e0ddc0068d310a7a01dc06d854f0a8e06f4007859309c21234080929b24ee0e940f0809b145626cc1f489c881371234241809b17dd078600e848d090628d44cc81b701ee026e1aa845b0135075650681a18e0a13fc839889c833309cc09e40af807e))) (q (q (ReplayFast.packedGroup 6 0xb3481992eb06eb0d74844428980d20c5c27d84fd037a170c0d983090002063403b801d039619f40ea8e8d118222fc644887703ce3bac81c8b5d0bda1f3c4118289154213245fd43178366063418481bd1be601da137c5b31042170c5508bfb07920eda0e5c4f91be506360008069037a06cc0e584f90b863c3427c83090cfa19ec2e181d50a1e1ee44268f1902c213d43da84f90f72213446085691e32193c04b813d031a1cf20e5c069037a06cc184867d0cf6170c0ea81cb015e13dc3dc8857118241843cd81cf8fba1cca0e5c5e704ba000420d80690a1219dc091c12f058a030c380836d06a617740308153061e048c0638a55041209ba09ad0610ec21cd2045c23504d500060de85e7036601a404585c30396000409a830906fe0c8c0e78fb9012508261a48345001d01fe27c807f1925073e1618319059a0a7c84580fb1a86082209ac309015e13dc1bf8dd880030c240d0867d0cf6170c09a8235045a00041c781d509f22f1c45f88c50fe233bc19c882b0b6d04d60d0838f039e1adc35c8651045a075427e84fb0cc217b425d813506b238ba0e7c1d51b121cf433088c5097633bc3cd41cb837a19ec33e81b300d2022c18485c303aa01dc00e8317034249341c788c1117e231c6c48c890fe21d4c4368375039e1a5433087d909760d640da81cb0661073e11a81ce86eb359c3c241cf840a073a18bc1bd03660c24034801d00ee0c241618d65118223145ce8cef062d022e045833f861200741918185056a33fc46088c5173a33bc184801d00ee0c5e07f8309063205c4433431183aa02bc730879b083a11820b8c0db01f605c2045c323030a0ad41848b03118a33bc04580fe855f177401e810104dd05c672080ae820f06740ac40698bce097404a81b30cee01a41b2872f020e0a2c157852503b60e4400f819d02e2347c841833f0ed90abe184841b06fe06f403b8e8d118e1d4c1aa828704921474157854b042d0abe184837f037a01dc74688c70ea602bc03880f10aaa085a145c3650e5e0764184841b06fe1cdc463875301aa0d5410b428787223e1400f42499c622e5c964838c83b30c241b2872f06aa14940ed8391003e06740b8908308360dfc0ec87370342231c5de8753007a085e523809283b712b41d941d986ca007c09990df0e6d041e1b2812e80e306f403b801d092a3592034c5e704ba06cc184867700e2076403483870e7623146778107192609fc00780950836024c097836b058a41e46a3826d0111041e18483870e762314677841b012a324c049810703330b2c1b58620820f024c04a8091025e0dac1629079051640ca034c1d90bce097404a807103660c240de867d0cf6170c0ed81bd0e6622fc3fa847900d2106c0ea85690ada041c28381b50331041e0de847909821ccc88288bf09ce1fd443b80f10ad215b432f84ff026608ac05782d121ce0f041a886ff02fa109408341db83b2076a060c1b5035e03020edc1b3061206f433e81d516a21ef20ecc1b3037a19f40ec864f06121ae435b81d50ada1fd442a87bc83b306f40d983090d721adc2f3825d00e2106c33e813303b20ddc59341d98612075439b88c519de1ef2038c1b306120dd40d9830906fe0c8c0de867d0cf6170c0ea87f10fea0764038865503b6085a038c1b3061207540de867b0cfa076443b87f50b8601c20ecc7f503b1085e2b5813f1b11076e37d8567067101c632f8569046a141403841d98d6e1ae4327856d027204dc06041cb877a08cc15741c58fea1fc47588137038906ce2f3874b04b904fe20d82bd027d066e3fa87f90365027601d91390076101c01d8c17033644643a58a31014202744ff8059007602844ee8a310cfa19ec48284ff0e0a31c444e83e30365027602c891d0aa2035413b81e5215e02748b8855521c506ce3fa88051e320af43bb419b80761c1444e8b451726066c3a5899a83371c144528cef11362d5c4518a91113a01646e98d7701be066c33d867d223206cc25d84ff1a1e107c20e8f030efa1ad42e881cb2071066e3a58a30817302e40f6407d874201e403e82c300b21b7412487010bc204044968317053240cc33883bf00ba12bc0ac872f05be02ca02dc72d151d00562d482c300b200545e78eb70726040405983e50a8a066c155839b0e8213540ac805b10a10056161805903b61b6c4b487411d3e142c081831119fa085c1ae80190bc6076433983bf00ba06fc00a818883b716a43a382ab05863adc38085e10202151429f84290506026a0c0cbff0621056e36f84ef09a2056a051c5c309fe1c1444e889b1f3e1fd45ab817b057e3ac476f82e100e1022e01e870080df1d2c83b80a100b2022c155874100de028c694825d0076288c1838a3113ba241428f8a0d13de19f433d8181089e1c1427f840f057e0af444e85d10fea3ac425d415b8c6a4d9c49040a387420aac21a815b0c6501be3a0874305560ddc30785d3007a01bc01d899b120a02844ee8a3104ba288c02c8731141a13fc4d9870b050e05ec44d403d863200f2045d0770586022c69285d304ba00ec38386cd113622943a38b5719de1f0c05180db06220c643ff408b81163cbc3a38f3703b6003a19ac03b1f010cce2e98cf483530df409c833506660ee41dd8259046a1bec15f81a905c215c206ec5c901ba455a215c5c90d662b82205c2e10815064627f889d0322) (ReplayFast.packedGroup 6 0x98202ac0770b9201544608d6480ab0b0c1238a99009d014e00081bd003604d4029805500ee00746b288c519de22fc3f888c119122e743f385c9012604440338677011e04fc20d811501e2062c39790e70802384c5c780ae831703c41b28d0f015e152c65480fb22b504fe08880670c5e0dfc088806703aa19dc397835506620454119825b01e2246c27387bc811f1cc411e81a114fe079a02ac053012604d4088800100aa019a042c0f103aa02bc76f8e0d0eed015602a85d301aa15341e382d30c5e021476c821103e6180416b8df080a704d4088800100ce006c0de8677011e18bc20d805300ee256c1d9405386fe06dc3b58e8d06b223140298cef20cd014e0ea813f04ce014a09fc37f03aa014c523825b1d4904d6398825c803700040de801b012604fc184818b036e1bec03381d5026a0dfc1c4841b011e0b040888681169e324c42a8b110e420d8c0e74135836e1bec03381d5064e106c04782c102221a0407b836309762d3c09a4327836e019c0ea8323030a0c9c46288c719de1d4c8338260864f3a34694807684c306dc1308e9307760d6402942c18cee127425384a30cfe0444873872f06ca16e47608568831700040338333031509c6138850c8317006c049813f061206f403b818b20ba3a320c5c13f061200740008067031607d433b837706fe106c089812f164e04cc0b980690791062e00080670036025404981e7027e0c240db86fb0df20ad40de81d50cee38d403b801d06ea190c078809b00860e6c11e832702220b0492583db015e062c305439b8ed63a341aa88c120a60baa1bac077012a0c240ea86770c1a0f6c1608111064e321c746432786120ddc1bf823d06ea106a160c6810cfe14344188af71a722bc442a88b31c921de4746418b853a456a0b4c36d079104fe000813f0342061400d816900b2024c15a80670cee079c0fe816102220edc18180770406062c38080b10c7e03c42ae82e7008607941aa822517521c820c5c093036e1bec37c8095269e31d20b0c08f06d60b9c17280d9007104fe0b4813f0036000403381bd00de01dc02c867703ce0584058c54707fe3b6c68489270c5e02c402f83e082c3016404986fb03aa03c402181b70b6e215c42a885d0f4e32243fa8753023a387c8ac856b0ad209840b0818a827f016400d8093036e1bec04a8c9310aa21743fa87531e3215a40998261027e02841cd8b2682d3016400d80930df6000403380af02d202540e98c9308d2215c0d08d39173a01bc62d852d008e01dc1ed840d082e03c4321846e82d3024c057815d011e061431783cb1a49057602c81b7022211a466281a106b6028420d401b8002019c0de81d5003602540b4832700b21aec0d9811101421a0420d815d057e0af41ad82c105c10c9e0b4801b012a000403381130367153410841698036025415a800100ce06f433b81a1030a0ae415d808f02221a0433f8115022603c408881d500b2051c057821909e20b842f681b303b9051e06a8701087a3f2a00dc001064e04440a3830900360ad403381bd077a05a41d283c310622bc474688d300ed0f0e37d86770a1a0f6c48580771d1a231c3a98936877b1bec37c82b50002019c0de849d094612a4286883115e221d44698077003a3a3467f865f06ee106c11590e7069505a618483a50df60754345805310f606d409a88c1118e34e43a9850f02d20eea1d2c377059a08f2193c14704bb1c6c089414780360004033825d00020d9c02c810f03aa06f4001886b10aa142438d83d100361bec37c82b500ce19dc05081a105720aec1de8fd70a1a02d41ed8d090e2e1b8c05981470e0206840f383b7060601dc19387430a8a103461f43279a121c5c371805922fa018419385a70b6a0e9425f43278e8e151419386d30ccd0ef634088311a721f844598f6f08150ede85a8cb286cf1d2c088425d8b5e061200dc25d02220c5c12e80010222019c33b801b11822e9c58187330342106c00e82fd042204bc31a853a803702bc08786fb173a14bc04f83670b6a214c64d801a86cf2e7429684c51a7214345278ec7063d006e05786fb10ae214c5ce8af1165a32e400d43178e960c22022caf1165a0112029c05310fe1a2a12ec0af037a0754340867f043220e402984f509e220bc3cb8219021e075412e81a10576009c05f8c5517322bdc207841910aa4c6212ec31708361c6c0de80a106320c2412e870c862f1be499e401b8df602bc00d852e84bb1bec37c9368836724d476f418d8c6a0ef2027cd29009d01a637d89170e6500be0178152800319dc0de867b0cfa179c12e81b300d200040c683170df6106c1848679025e0edc1b38fe5016a2e6c287436788360dac28482b50bce06f418481d5074200e40b983d307860c640fb80930512017c0db830507ae0d9c0a987010bba0f5403b85451d1a1dac05788c1038e05a491643c387a60f0c18443d382e60f4c0f783c986a601821e1c1a102e6179c28481d503ee017c1eb81530786009c2788737036a2d3a1dbc0010836179c12e836b036601a40c68317076d00e6311829b00710ede1db8308877b341c03b43b797362a3a1d0c0790072022218bc2b50836179c1bb823d062e0dac18c85ad20650c5e1bb8509056a106c2f3828986d640cc59380d925d60baa0c6c5e704ba000420d80690a1206cc0c6831709ee02bc1448377047a)) (q (ReplayFast.packedGroup 6 0x19c29283db1dd2128200ac085123a024c03882c303aa06dc015805905ae019c028872914f604640f392eb00ee211420d8015015e13fc2db885302f6049a00ac07d00290146161872f1aea1a7406b90f105d500ae042891d012606dc04180710c960754184868f05ae1cbc0dd806706ca164483b81e700ee170404680af09fe20dc2db885710a62e74578802b03c22c0c0288162811b0b0c2a38bcf072623cc080842901d202cc083853e8107021403880f1123a024c3a5868f06121cbc0db8d470b6e079c42b885300861e9c578811d16061cdc05a841b06ee45f2038c071010a351c1b8891d012606dc0f3862f04c6019c0de836500020b0c3a583090106110404680af09fe20dc2db811f10ae214c23d8479173a2bc46bb8d6505b6108a046c085058600040388d4706e218bc0338263123a079c04981b70e96020c04681310f7d023618481bd00ee41746b24083812603c402185b710ae218c3d3811d016a337a03ac0090d52100404183ae80e3021403a855101aa066418c891d03663b6413b8009015e03cc078806708360214161874b0d4a0c2403881d90562036c14b407581261d2c184808d05ae1d2c1848093036e0214161872f0d4e2d0c35280d705d607dc9758019019a02bc19e841b04a61bb418586232066052c1bb83cf073a2a1c03a408d86aa0dac046841a82370d041434119979e0e4c17540858516192c16b81a10e961a3c184823d064e03540e883651a8e16443968ba704ae079c46088bf118a1f9c5ce87f10fea33bc569811b030a106c12685db0d8a42a4336822b04da0ce409080850c7a0462042cee9225e021208dc2c5048a0c3c38981330236432a0e8c0d5034204bc1d9872f1db2061420d80f306aa02bc92d81d1118222fc46288c701ce1f9c5ce87f119de1d4c17c8d5306620eec1dc81c9036a096404287d0864f1d2c1938308862f1a3c0dd872d058a0484009827285170a2c18b41318a8e04c456a4333901a1c02145c1a1070a0b5c131828b06ca351c5d388bf0fea0ccc05787fd09fe40fc049856b030a0354099830e866706845d388c110c60b5c00081bd00ce0c9c171c2e3225d0c9e0d08ba70603231467780fe82632034098428b83420c040578ba71182218c3fe809301aa000416b806705161bac39586e5064e00c42aa90790a4e07942f94327815e019c07880710627035429283fd1fe50a2e0de81a1060202bc5d388bf0fe223045ce87e70ffa024c06a83850e620b5c03381d5025e0ecc39781850836127407983551f1a03c46a9833100e23b7c0e482310eee0a2a180c2d703420e1439b88c70ea623044318001037a019c8a18093036e0eec1aa872f1686035c29282e387b6366a16bc69f0c5e0ecc0dc83cb0e5e017402f82e31b810b4e597899c85831b2486542b186fe184a079c3fb01e50a5e673831284fb1cbc13ac0d7168509861d0815684470e0413a415d86fe1cf40ae88bf0462222a0e5c203187e45641128223088e0ab40e5425d8296096c6de815284b70d0c2f0866c84331bfc2f0815306a1067e2ed86d9033d0846108866c842b19b49528211868201820e7c73309d216d20a0c141015d068e1048390833f0d1c336419b86820e420c6c14b003d05fe0a9838c82fb18d42778e5d05621bd20aec4f906fe1cf445f87f50636066a0a6c319151504b62ee843307b1032e2e986351131014e0c681e680370f6c4854001837a068c03b85c900a60c2402c801b0002019c33b80ad0e96044406580af09fe1edc3dd88ad0faa1f5c58f87211a1e15ac20d835501e204cc162803910dd032e0298309000202b40d186770195047e2b48ec10b6d045689783f911fe152c897903d09720f84908817303e60532065c0670e960444065811f022a067c2a591750e2e05f40bf411f83421d2c08880930526106c38b81a101260a4c20d9175036e05f403980d306aa3312069c1fd05cd032e02c80670e96028403b81e70222106c58f88b90ea622cc40c87a705de14a435d80b10126032c078804306fa42540b740ad80a60c241b380530612016404a84f9037a068c03b85c9003600040ea871b0cfe034c05792b704fa057410c811f060202b2069c6770002006c0298309034606f402c809509f201dc2e4806701a6190c0f380f1039e068409687b7256e214c70e40d3837a1c6c029830900b2068c00d800100ce034c050841b163e22dc67780ff063236ac14140d38d02025427c80770b921eec40284270fae1f941b181a1012a13e40ea81e70406034c22f83830f5a15a20e7c0950e36016427c80a108362c7c45988b71a7233bc28683db1a120a0c07f41cb818216f20d1c00100ce014c184818b8cee01bc0adc5d30c6a38d418186cd0c0a07cc10a84ef02b60a5c37a8453096d014e0c5800100a6019c33b82c311fe174c31a83950c09062e000805311a6019a047c2c506d604bc01c853b02e60f5a029c01d00ee014c04a81bd00360004033808f083604fc09a81cb195245d42eb892d22ea32a42eb815305960a7405982df005d04d60f38731034208f409a402f859632a48ba802f0536068c1049189054a10a43b2413fa02a02ba047c1e700ee007400d808f03420e3c09ac2031b1a0682047c1bd0036014c04a801d0002019c67f808f118a01542538cef06322fd4049408f80ce075402a8319012633fc1bf88c70ea6) (ReplayFast.packedGroup 6 0x1341bb808322620e241c3837f248a48f44c48daf036e2d2c03587d32542490c092826f03922aca041c00905861c04352858f0032084c292820903b60e42038c7010d4a163c1a085e3179e0e44080834904120b048cf925e802f00ac00980090b1e12741b58355002a02ec16381c1002e1c24038864b11362d5c578889d0fea0134024808300831ccc1bf8041099a35dc4e8407191362d5c57881c1009a0124038808393be27c4507837b1aee374c76f841301c501c61bb92a306fe0ea45ff89d0809b226c4538af10ea6206c02440178b1e005c08d852080932624581899c80830e241c3837f0b662744410884e80571d2c01540318dd22cba015c01306d61ba41aa80151efe0b4a00cc2d90665005e015852080271d2c00b80190062004c06a81b905d64bac48e8015009201c41b28d470b22163c3948091086e1c3c44d8af114ca1cdc0f140178e9600540388013002e0b0c6a38707114a33bc44d8af1113a1fd439481bb0b220d9400c808d0e7e44c427f87330ad21abc23a867104da046200bc01300e21ca40dd8591037e18bc6a383650032010409381630dfe23fc0268017019a04240c490a904da07f417640418e96004c0388729037601cc28b851b016a18bc00c8015019a0c5c212808300823faa041c6e90e0e226c4528af1167e1cdc5b7899c80e30384009c74b0032005400980d5123a1554018907905ae4bac0f2852307b60124597808280930ddc81986e88027006400982d700e20d946a380490a8e148c1f888ff05d6058c0f78101158614fc0598429033a0f72024c0711a8e0d9400c8013002a02141618d37172a44c4384889b15e20124951863d113622945788cef039d02161b28015023a03ca041ca3322e22892038c01900260b5c00a872f04a6468433b86a701060b0c17581e504f2339c0eb852507b618ac60b870700e21eac44d91831631020e29283f111fe034a03dc01f1c620e32009c015003201ec009827d01061c1c44d8af105861c0404292a32261004e00c807b04fa005400991312556020e40687be80f7006400a827d06ca146c28b8047226201ec384889b114a2bc45ab8cef25461cfc31e81971aed01ee00a827d06ca44c43878049913a226c45287f515e233bc39f84ff0e6e0ddc2b58133166100ae14382490a3900663a5802b1a8e006412b862f0b1e16441b2801500f6035448e804901220314897854b080a020c07c8fcc818b1ba4387889d113622943fa8af116ae33bc39b890913e2289450789cb13be13fc15b8e0d1d6200d42274091858a35fc122830f011202440ab83bf058101ee00c802b1a8e1a740dd859106ca03b406280e905860bac4bd8bcf04da0404059810d00cb041c0ac854500f60192086c2c301120c2c22d82c0818b351c34e81bb0c5e163c05d8523018a414477480cd244a47148f740ed803200ac6a3869d037601cc2f08d2501d300ac00c862f002a0c5c3748709113622945788cef0e6e1022066c365073a351c2c88083037e18bc18b8109074e005c0d240838bc21b246dd90a9091a08fc00740198e960062009c2c50026048202bc39f02ad0066015862f0b1e16446a38365002a006406a891d00ae44bc1ed840501061c1c374889b15e2299439b8909146628944e589df03c6170c30f80ed038645c2041c2c51f8a098418740578e1e227444d87f515e2015c374873700fb28cc51289cb141e277c27f8a8880af0c3c8be813306ee1cdc5c48a0e803300ac00a8d470e1e473444d8af104ae006402b9131114a33bc44d8af10e6e392495482db1c1a03042db4057a2fa0ddc39b913080330054015862f1a8e0064387889b15e2095c1b280b500ae01f440680852546020a042c517058616441b28241002601cc17283d50a7a15047f7830502ae2cc203ec019002a1c3c654807d010727c4066899c80af005438788a5239a33bc44d8b57113a1fd41778699182e03a439f85b709fe374c77b81871fe207842b4856b08ee015c0af84f502f6403a00cc02b0c5e163c00c80830a2a02142024083803200ac317858f1a8e0d9400a810d023a058c47f81310105058e17581ef04e504c609683c100f6135c693411d8c5e0904093410d802a00ac1b2862f0032351c28b810d010619a421988ff00e607bc090410d802a0434384889b15e23c4c8984019805618bc2c78365002a047428d8405003203cc093c2c504e5047600a802b06ca047405d8523021a03ca08ec709113622945ab8cef0e7e13fc4d540f38e12226c5788b5701e50436162833281e71ba439b82d31396080450740e993ce28146878a1c805700ac070c68f0e5d00ae3a5802a819b1c3c4528b3f11362bc40db8bc1114101f64528b3f11362bc439b92a906fe26843f18988805701f4161872f021a00aa03ec2d7002a1cbc33b807d144a28cc57383db005501f603e82d70e5e2d0c06b80cd0dca1bac00a831311f5033605d8520810b0f3433440838e122274451889b15222bc453291cd0106272c4ce89f113be28cc5168d2f056e038477f842b040a3c0c3ab859681071ba439b407d802a0b5c397867700561a9437586e507b610144b788fb00e3289454a8a2c805709d42924015810a0b0c038801506aa0dac004872d00ea1cac01583fb179e0e4c292405181aa03ca015c74b08360c241bf8737118e1d4c52380930aa2035439b88c110c6)))) (q (q (ReplayFast.packedGroup 6 0x1d4c4518a910b86242438d85bb017a010406d80d1082a272a040c89d002628045128a2d114a33bc3cd889b0b8624243b48a0f100a31a404f808113be02ac0bd81af017a08a2040ca2d0026280451d841d18d2027c44d8b570ece22745a28a25185e2294677879b114e1d4c4518a910f92242438d8323136a22a4040871480cb004c0228a01114a33bc3cd889d15ee2d145128a330b8624246178065041a267403189f102aa2fa433e84f50f2e340c27e80bf0a25019644e8b45140228cc51288a519de1e6c2e189090ed2283c4028c69013e01944ef82bd136a038c1144065944a170c44e8805013e280448480651396173c17980ba81d313f427d88a3152222745a284bb0052203c3308ab9000902f64538753113a2d1405e40db838e13cc14240418e360c8c020837701b502f633e8c01156d02ae2e180e911362d5c3b3889d100a228c548887715ee2d1415f82bd01da43f41468167015622a405e40ed883a1aac2f682330d6a208c5fd40e9913a20144518a9111360fa431685cf05fd01965008a25113a2bdc6ea890900ca002c0748399072e27c44ce86d10c7a00f410f40e38b8619f407140e9914e1d4c44e8af70e360c8c03283771f2e06dc12f8f7e8177227457b88a70ea63e5c5a285c3017608a2022c0450e0903862da809901bf11e427580bf0f3220ba046c7f50a1e05d478c4045808a226c5788733113a1fd457b801320c22c0c06f89f7143e13e435b808d0a1d037e022801301be1d6c4fd40df91362bc4399889d0fea1c3435b882701be0c6c4528cef113a2bdc647931881bf226c5788ba716061cdc1bb8013139e01944dd4045808a1c12035c5d117621442022c04511362bc40358a1f1aca287206dc30d038e0eea035c0e111362bc40228013182e036c47d92a301be01ac39b40e191362bc40228013182e036c47d92a301be289c54088a519de2d5c44e8af705de28248fb84f70ece495c6ea80e08103071c04040e1a0c220143d1809f0b7606dc05540df914a33bc44d8af1113a0bbc39b837700822bc439986b71aca23e483082db0f362d5c57b8b45140e139427b80de81b727ec024ce1113f1011638280450092004c44d8af116061cdc06689d480932bfc96c40458e0a036c070889b15e20114009873706ee0b0c059870104260822022c89b0c1e01145048af10e660b6c83086270091011644e8af7114a33bc3cd889b15e22c0c5a280130e6e1ccc83083770ec2170c0428065134227448c68dd5008a12ec071c1eb0bdd0386382889b15e2038400980a31b3d0386009870511362bc48e888a519de1e6c44e8af7010a226c5ab8af1168a170c39982db174e418437986b71b72390406fc8051baa027c02280ab17d206dc0b240db8e0a004c64f89bb11362bc45818737139e03361bb806585960dac03240c5a11603ec0fc8f150a8902ee33e8c090bdd02ce06182c3055e1c02051c0c302460dac5a1814b1e7102461a9819a811b3c6429c820e810b2c8c47640458cfa011425d4083837a172400081d502b901f633084ba80f73a34503407594b6013402f83b280e3004c1bb8041047901ae00983771ad20106162804080cb40cc14492eb20c5014627c8dd4809b296c1084049828a1afa020c2cd051100ae0fa821c8033305c7cf40178682007c00ac25d02a21b22009c74b002600242c78015002e450c02880d506e20dac1aa801905860c64384889b114e2bc45ab8753008200ac02687370776283c0d38dd301b6307a020c015002600242c78075002e01448a180190e12226c5ab8af10aa2079418c82c3093a0dac0208049009b0ddc0c08a0f16062742024c89d1136229c5a28af10ea61cdc4848a2513be27c45078a330146170c97e4041802e006418c80130012163c02880d506e60dac292807b02ee318460f4019802600242c78017002a450c03a849d06e20dac1aa86e9003200ac3848035913a226c45387f115e22d5c3a987370772242451289cb13be283c15b833109fe07147cf8259006900ae34d858f06820e4400f87c3033a1b2487f401980260dac37480090b1e005c00a914300ea0064597807c8033004c0048015093a0dac1aa870911362bc46cf890913960bec4ef40178e9600640098009002e0b44220858f00ea12741b58355002a1c2444e889b114a229c02687f515e22d5c6778753009200ac325804113be283c1bd8f7d09fe06dc6a283a30b7500ae57882d1005628944ef8a0f1466170c27f890d0f6e11d4195857080571ccc95186af0c7a1a9414a40198026002400b82d107f600ac2c7836b06aa005429280b505be0a1c1a0836100e6070406187091146226c452801915222bc459f8377239a4a8c4ce89df141e28cc0ef837b1efa06dc08b80db01be0c5435581f91539006644d88a715e21d4c1dd92a321e5005e009802b002e01ac03280150e12229459f91cd114e1d4c44d8af111462a44472889d0fea1fc459d836b06aa01c4041899d13be27c451981a9002600242c7836b13be14a41778019145a10ac0b788a080330bbc00c88a10a4a010c0b783db09ce1142041d2a9247a0dfc4c48daf0be22282032c2c306e60dac75b8bcf07261c040808065016501c644d88a715e21d4c1dd873721e501ae009836b00120dc401582c3002e01c400a858f00ea1c244538753114a33bc44d8af111462a4444e887706aa) (q (ReplayFast.packedGroup 6 0x1ee415f832505ee0c440278209053e085a015c01b000e06f41848013015a025400285e7010e01dc00e802f0b9202bc6b284f7118222fc6fd8ba11a7221dc32c83ed18b5006e00381bd0612004c04a801b118200ac0c28e45083600140d088c70ea62e743f38d39047a075434f81e7049a2b4c603890b00fa0f6c0578f970d5a13dc073806a8057001400381bd03420c2400d88c11912014c162804503fa058200dc00703422e9c18440078056001434f8013000e006c5008a330e1213e44ef889d1146229457b87f5152233bc287850d1f220f6c4858a2d1e060afc4da915916ee15a475880bf08f204aa00dc0070056001434f801300621c1427c889d11362bdc578850d00364a8a018ce25139d001e38480310056004c500800709f2227457b850f016a1fd4165836b1fca00e40998f1880630c8c0158049006201945138aff00a31364830805080e313e457b808c80cb2bfc39982db0d6e41842d980518e122c1c3d8889d02ea029a024c01300622bd43ba4031800e0b2c002869f002618d42e9890b0e12226c57887370e660ddc3578da502f9001e01580050d3e004c0038031140228cc4e589df09f21c2415b889d1e062bdc0288a2c800f1c2444d8af1000e47445194007800a1c244528cef11462a443e4889d0fea2bdc015869f0bce004c03289091402272c27c80490b9e28b42868be50b923c0c05a862d056a0dac0978fe5007205cc4da81e502660f5c2b7849d08f611e40e5800680cb00ac384889b15e2227457b801324463c4c024c4f900e20012022c69f025e0db41a9806103ea0dbc7f2402b805628cc0228aff24750116022802b000a1a7c097835316ee05344cb4045805628cc4e2870911362bc40228bc713b10116015801300ca27ea015c04900561724022800500f64aac516404980920c74015407d8c6a0a8203dc709113a2bdc37b80718d3e014654d890a805701440028049005601c47598283226100ae0288049008a283c03d8a2d0056277c48489b50e12435c45188a5057e0af45488cef22b21622015c051008a283c002869f025e0db41a98c1d0056018203dcd2900090146024800500a201c4384889b15e24a8c017ceb3059632a42eb829d02a600bc0bf8209072e3a02017c72d005d013e692829d05fa3acc34f85450a7e026c3218455009e183416e81f502d21cba038c8d30196033c1a48103162d0146024800500a24aac1618045000a1a7c009812f06da0d4c0a6806102c207d43848fe506ba227444d80b506ee2bdc5788c5500f50146009870911362bc404387331606099435788aa8093011402480510e12226c53281e300cb001434f82c506d604bc1b6835300c207d47f282e507de07f41ed827b0c150146384889d15ee001434f80130c6a242c1ed82a10ed21432024c8fb008a001434f890b07b618d4150870911362bc463886f2808b01140098a01000a34a402440458026280464f89ba800b001402881bd04c6011202dc09509f206dc03f8c9304e2047c05a885507b6052423a87f5025a18f42168f19186604cc22c40458026025427c830900ce011446088bf118a0a9c69c87b90fea33bc6ea8c8f0a1e15a464980e080a3001400980ad037a019c02880770612007402d807d012a1bec09f8071053e08240324071800a0c240de801300a2007403b809500b61bec09f830100e101f637d81350611019607d8e190a8a153c206889f01e1016e00980050612025405681bd04c6019c0288077003a019403e8071118222fc69c87b910ee196423a808101260c6414f805b034502060028309037a004c056826300a2007404a806700ee019403888bf10ee196423a88c10f7243640e6822b1a7201f43c9808107220d14044833f083502261b5830a81030db41a9850d0a1e018412b80b880e30c2467f873500e2106a03ec30900ce068443681e680cb0754057813f0e8a35945d0809f118222fc69c8b9d10ee375476190d90cb210740e6847c80a30014009809500ca13dc0578067037a02b41848045118223144318cef00a203fa032c005002602b40de826300ca0c24033809503aa011405188c1117e230c46288c70836218c69c87b910ee33bc3a98dd5030a1e6c05980510412024c13f81e7148e09a40ca83250efa1adc32d4065815e0c240338013012a011446088bf10c62e743dc88771d860ad42068065032a03c431e8701007a074c0f44065881a004c04a8e41013e0ad430781d50342061415c836b032a03c44ab863d0cba196411586af206602248b0863080a3018c0ca80f0808b2e9c0d08b030e6e033420d4005808a032400980451402289451985c3113a229457b87f519de001427c8c8f00a22014287809909f21e6c649856901be16d2002c013008a28044528cef0f36229c3a9889b14ca228c548889d168a2894519890900ca28b46178081000a277c055820d133a01044e586e90c3e0c34102807c8157228c548889d0b86201415b89cb041a2674020c0c500170a7c10440058a5222745a28a01144a30bc4528cef0f36229c3a988a31522170c484871b064600142158be9001619f407481c701b603740604005864614a444e8b451402289461788a519de1e6c4518a9110ee170c4848041035e26d44549159097614cc3e6880f0d660014430823709922a82020c323113a2d145008a25185e2294677879b114e) (ReplayFast.packedGroup 6 0x28c201bc005139100d60028110806700144cd4031800a27fa016c005145500ae00289ee804700145064021800a288a00fc0051365006e00289dc802f00140894015800a0c24088803f015d004e3828003113900463e38224801f0a7c67e908a800b1d2c002400793f6001c4dd400982f216da003c709114e1d4c4528cef11362d5c44e87f5167623a43b489f30b9e3e8c6bb8dd30f362e242da856901ce131423d82e10c12185c2d98223126e302411787b505521e241ab813c800b001400885d5000e004c007809509f20c24004841b020a2c0c5e888bf08ea41ca008c00f00ce001c009800f012a13e418480050c96002420d8b031236230445f88c5054e34e43fa8cef0a1e14346ea8f190ad2324c1f18097098611fc05f8799104900260038013001e025427c830900120b0c1b580111062214c2878c93016a23bc049400f80120b0c0028b8d000e004c0078a0109f21c2444e8af70a1a229467787f511362c1c48480050c9628946ea83e3002a277c0bd85691e3216d4261847f012e093a00ac013001e001c5008b07016a0024161836b05ce0c64898400f8012001c002864b00261c2444d8af120c2003c44d8af1113a1fd439b8b0306ee273c593813316ee2e241d8898c801f13e43ae8b0300a1002600280090baa001c00980150612025411e81a103ce2e9c27c88c1117e23143f387f519de15a464984751ed61b14364824d001d00560028009000e1a3c00980151402272c4da84f90e1222744528af719de14341ed802d12163af40f28a2d0c86080c4f88ad1089216d200ac015203e2cba00ac005000e192c009870911362bc4911906109f201443ae400b8b660f143044009800e0014347801300160024184809500ce068458184f9045a005445f4009a03e0c8c0048a01144a272c27c8709056e465c5f2889b114e340c7cf89f114ca05ec3a983eb0b8200dc0178a2d03da11ac1ab8034802b1fd42df820b044d002e003801300160c2404a823d0342106c27c8ba706d60b1445f88c50fea33bc2b58c9302662c9c14d83ad001f060c46087e71a7222fc27c82a70a1e01c401b814e8017002c00380050d1e004c1b5812f058a003c50084f917ca02d47f292eb06a21c4c0b9833b07ad003e003801300132bfc911875b25b1001e002800700122e3400785d50d1e033c12d8343238a1b9c7314009800a001c00980150011002e4ef8c9f136d00262ea868f020a190c5e8834123920ecc2258022800f007c0338005000e41dc03b85c10612003c20d837f05de1a3c0098737118e1d4c00483530e5e0d54523844501260244005873711822e7403b809503aa02bc12384f71cc214bc15f82bd01d5002600f8309000a001c83b800f08360dfc39b88c519de23045ce82c300260254347800907660db46498061012605c418c83ab05ca21641a191c4802b00143478017000a1a3c00a90e71126006c0108b33049608648d14021a1ce0d3c12280230e5d006e347801521ce00ac152824506860fca003c01f0612001400d841b00ce001c03b85c1030a068411e8013012a07543258737045a230445f88c5118e13ec27e87e70fe233bc3a9861f1bea117c3cd82050bda1ecc3e780331d1e0cbc11c401f8062004c5008005144a1c144528cef11462a44010800f13be41dc516804106ee0df41bd879b003e013402485b5098e2d7200fc68f076601141a0804f0d92067400f404f8d1e0ecc1a0805f001e013c87f8299219501061618a01144a1c144538753114a33bc4518a91113a2bdc5a28a2d001e277c017830d00a61cb4649899d063201041739349141d014e51289090d1e192c38d83b3093a0d043c78c3d07b61dc40aa4031800a00840078013165e4914007837f139e0dfc007907713ae1c144528cef11362bc41c4838706ee1e6c018404f87660d0402f805d0586096c03a90ff0bc60a443e1404d8e0a2294677879b16c60122018c2c3001e1a3c5ba87750d5e096c02483b30062017402f834100ea43fc86585e30f860a64148404986da0d4c65085330f221c2444e8af7056618ec25d906925f64d52022c68f006302441d9400f8d1e0054007801786a6005a007c2cf0596439c1a68351073209140078061068e0db40c6402b81220e34011c36d00c10086002864b00261c6c0108909140228944e58709113a226c4538af714ca1d4c0038a2d00361ba44ef830d0c3e4aec102802f00563754011402f836a0d641dd402380461e3c856402b8b8219843c2887b215a2ba41f586888043001400d87ea803b1bec7ee802680371a3c00a836b025e188c1b6835325e9001e002868f0d8a176c0cf8f6b04b619bc1a088ff00120ecc1b6838b06d2013410a824304da08fc1d382eb001e031c93b806d034900160038013015a0254002869f0036008404a84f9061206f4161802b00ee00742e48d65010637cc03488bf083604cc43b836b0806196a015c09509f21a7c6f686350ba6242c04783db083614347688830804313e418481bd03aa08f40d087371122230445f88c507b634e43fa88770b9e33bc485850f1e320c6c2b48f9100ee007404b802108f211ec2e4865b0c1208bc2d9401b800e004c0568005003600ac184841b06fe06f404a8d2900ee00742e48e8d118222fc46288c710ee33bc3a9865b046a08c401786fb00aa0c6407f402f9a7234a403b837f012a))) (q (q (ReplayFast.packedGroup 6 0x234c00180210066004c0188009002e0034032870b114e1d4c4528b3f11462a4444e8af7006e00fc016805900320ae400e8ee1000e007a009c0210012005c0258065006e00b40058003003e004c0fe8203204e10043508d09004e006c0114027801600240258013204e1004010802d002e019401b801f0406000c023803f0b9200cc02c84ff01ca223c7a5802b081a190c9b2401b800600cc00580090e2e006c039805303ca1572010c0030012005c025806500420164162870b113a228c45288a715ee2c445488b3f0ea6473458a80d3016a03647eb8b3113f226344dd89fb112e3bfc11d801d098214cc03a40218012005c02580650041004e004800b002e019400181fd0026016416280d30242035c0f980270072015c054402780b20b141a5834d04a202a403c81568043000c004800b058a1c0431f8b1501a500760018009058a06ac1c183f507760d5405a80d28027017c0fa90288017022403f80038006002400e8017001a01940058013005a0c0c31a853702b61c9c350836f1f89004e00b80590006002c01184ff0012007400f800d00ca00dc01f80410b92080c38789531146226c0c7802b15222d5c35986b5005218547d1859700321074013400b80060024162801d003e005c0068065006e00fc02c8147006213e4384889d1146229457b85cf152233bc7708f91000e234c0164007808200642e48eff0406324415d86150d66002a001c009002e003403280590e62043c0098709113a2bdc01080850006001a010c0130012007400b800d00ca035401083030a6e256c3938fc4804300740148009002e003403280130e12016403e8021140e23e40c84021802e0164004800d00ca004c162801d0e12226c5ab8029007601f42e488a519de228c548889d0fea2c4438e87210d020d5483c803902662e244d388ed004100ee4dc8d0f1379004e00b801d0026062c5f54013802e0164004801d058a051c0068065021e2fac3838bef114622941338a9119de004c47489a5137646444fd89f90043456464886b30f7900760048017001a019402c8089008200fc01b804f003a008c38484ff113a228c44d88a5100a173c5a28a9116ae33bc15d8d771f461e6c20682ff005a1b3429b80210082007c07e80e30c7a00ac76f8e0d08c100760448017001a013c0048065006e008402c82c5003a00b4031802b0e0a227457b843100c10076020800906461c1c44e88a5168a2bdc677803b006213e47cf8f91003a1ecc038403b8012035476c8fcb07b612e462c8ade802713e4009402f85860c1c15582a2804b20d445940139a060094009401b81060202004c03b005e002400b801b0046016427f870b11362d5c02e4009802e00ec017802300360024384889b16ae174c02c86cd14da36d2017c0090076005c00d828106061c240fc889b14ca011200dc03b0036002400b804d006e0adc01080590e620104307800d007e013c383889d1136229c5a2880514ca1d4c00f80e3008a01a40ff81fb0eae00bc094404d8042013401587071136016444e8b45114e1d4c140802309fe05ec5ab887700de1cc4020860f001a00fc0278d9b17d2113c2f783e707be00c415f81e50c1217b42a888810066014460484f106b206c41dd40518652196c1478e6d0d85013601080590082183c2208707113a226c3fa8b570502008c27f817b09fe35dc2b5914d0ad1012602c80168077002400b800d00922fac33b815b00750126004801700de2faa014c0d50769006601880510e150026004807f001200b400b8059003200a4015870b113629945ab804d1a1e16bc01140298032002432180490032002400b82c3063216bc02a8dab004600c4637902e8033002400b805900421c1c024889d15ee0064007825500c200aa00cc707114a33bc44d8b570042007c016800d00b2008c04e84ff1ba61e6c54a90ad00323b1c2ff809f0051014627c878a8013005c006800900a2005c02c8707113a2c4403591cd1a2a1c1c44e8b1113b2274438e80f50b921402028c0090112005c0068707113a2c4403580511a2a1c1c45291cd19de228c548889d162227644c489cd13421c841b1806c80a301643218087239a2ddc047400980a2043c044801700b21c1c44e889b162229945ab806b011a00240028ff71a1e0b52046c10f00b2023402ac3190586154448e80d503e60154817852507f249fa028c089002e003402c8707113a228c44d8b110fea2a445328b5700d6024404b8ff70e421c7427f8dd300a234d4781856905ea193c8c940978c860b0c17e8319110a4d9c66c81428123005c02c8707113a2c440878005011b2c7c046408f80262632036c42b22b201b2004c017001a0164046870b114a33bc44d8a6511462a4444e8b1115ee00245628012801323a44fd89bb13c20adc1af8008811b238400989ce8113005c0068456810b0214474408794a218fc17840839dba12f4058408186f23c9a007c00f0aa1002677f842b001101fe5bb803280fb289c47e8a09138a27ac16489ae80f708d419b85670cb9005600a809480eb20e438e406d835a1c72004c71d00120fda002c0050229012e002804a80d700146954069800a3732032c00501410186002881c80bb001445e4055800a42c2029c005064101460028722809f001428f404d800a268a024c0050435011600287f680830014482403f800a) (ReplayFast.packedGroup 5 0x2c03281a10e3a22b445c87e10ea6079c008814103ba0aec15c847908f61824111875505c20d8c0da80f68023002c162800500c6450c897870109721774202400b800e000c00b800d04c600040de805900ce1c7445988630016061417181408017000c00380670aa2079441e40058006001c00b800d000206f402c80770016179c00280af09fe338c41f88551a1e03c40078029012a1c7444685b50ece22cc23d8d39063e316a007c00301fd00160038003002e016403b800d037a17240008005012a1c7445988b7191233bc00781a10d0e0ae415d81e7002200242e48c3f1dfe3e4420840118006005c02c800d037a0004002800f03420254294801300ed003e0018007002e0034000805900ee06f4002871d116a21e42cf88b90ea622dc67788ad0fc21fbc04a84f90016172403285af0836079c049835b09be30340db8f9101ee0ab400740058006001c00b800b00b200340008077000a024c00c81a10036106c1628cb303ce07f431f820305d20b9c17881e506aa03c43928043002222ca00dd371000d00660018007001206dc00b805900ee00340de85c90002019420d81e71f020d6c45a88ad117221e43f787e10ea6167c74984df181a06a42cb82ad001e1bec03d8756801f0024001800f003211ec3d6813702d60cdc05b808a803315bc196865c801f000c15f82bd065607c4135400b800e000c004801700b201dc00681bd0b920004033871d116622d445b8d3910f233bc2cf800b012a13e4457800f0342006405785a30b6a17d42fc40198006001c00781a1002e0034000807700ce002c04a88af00b206f42948013800e00242e4868705760ae427c871d116a21e42cf88b719de22b43f088b31912223418d847b0c1220443c084210d6a081c30c400f8006001c00b800d000201dc033800b012a22bc07881bd0b92019420d800f04aa4cf4057400f8006001c00b800d0002003a005c0070012000c00b800d0002016403b81bd0e3a22d443c859f116e33bc45687e1116632245ce85c90016068400980af03ba0504687847708f60ae415d86090f0245640f34013800e000c00b800d037a000438e88b310c6019c4bf83db225e042c003400f814a024a005c0070012000c00b800d0002016403b81bd0e3a22d443c859f115a1f8403385c900ca106c00580af03ba13fc5c4875908f605ec09c813b0d6a09aa005c003000e002400b800d00ca106c1ad82ef0002016403b81bd0e3a22d443c859f11721d4c45687e10fde22cc3d3886300ce14a40f3800b107a024c26f8c0d0352165c110879f01dd002e001800703ce003c960824c8013000c0ea4007806a000e0058009058a)) (q (ReplayFast.packedGroup 3 0xc024800b012a012c000871d116634e47eb80b500ce00340d08fe10612003c078800500c6210437f85df04e50036003800300160124008800d02920254012871c801f000c00380950e3a2d7c647400d8022004c003871d115a22dc5788cef00160014007800d063200f401740138006001416180490016395c02d80928023000c0258000801b000c1848caf0029002e002800b0c6a005c02c86cd031613bc20682a10006001c0c980ae8017001406180070006003400581a1000a024c149841b058a0ccc139400d8006001c00b800b001a019420d8335116e33bc007400b80060024003801700b200340de800104c6) (ReplayFast.packedGroup 2 0x380030012002c04a80050096000438e88b3173a005c36684ef081a003476180ae801b001400b80090d9a18d44b788ff11a500260038003001200340d0800b012a012403380050c1e012c00082630e3a003c7f088b3115a0c245ce87e1002202bc0a081dd03c205b47614011800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458313 : (runProg 6 (evenMask 217) (s2458313,get4 s2458313 0) p2458313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  intro h28 h32 h44 h46 h47 h48 h52 h58 h59 h61 h84 h90 h105 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458313 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3618,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z905,Z4122,Z905,Z905⟩,Z1736,Z2583⟩,⟨⟨Z315,Z3820,Z315,Z315⟩,(R u7 Z1113 7),Z1880,Z2762⟩,⟨⟨Z516,Z3933,Z516,Z516⟩,Z1349,(R u57 Z2078 57),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z682,Z4013,Z682,Z682⟩,(R u32 Z1539 32),(R (R Z2327 u105 105) u125 125),Z3382⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3663,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z963,Z4150,Z963,Z963⟩,Z1768,Z2630⟩,⟨⟨(R u1 Z383 1),Z3861,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1155 71),(R u6 Z1912 6),(R u120 Z2791 120)⟩,⟨⟨Z557,Z3951,Z557,Z557⟩,(R (R Z1426 u84 84) u96 96),(R (R Z2166 u105 105) u122 122),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z730 71),(R Z4034 u84 84),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1578,Z2421,Z3427⟩⟩,⟨⟨⟨Z141,Z3719,Z141,Z141⟩,Z1035,Z1799,(R u120 Z2684 120)⟩,⟨⟨(R Z446 u26 26),Z3883,(R Z446 u26 26),(R Z446 u26 26)⟩,(R Z1237 u26 26),Z1958,(R Z2830 u56 56)⟩,⟨⟨Z607,Z3973,Z607,Z607⟩,Z1465,(R (R Z2220 u105 105) u123 123),(R u128 Z3246 128)⟩,⟨⟨Z792,Z4070,Z792,Z792⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u57 Z2490 57),Z3491⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3776,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1073 6),Z1837,Z2729⟩,⟨⟨Z480,Z3911,Z480,Z480⟩,(R u90 Z1309 90),Z2005,Z2850⟩,⟨⟨(R u6 Z638 6),Z3993,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1496 32),(R Z2274 u112 112),Z3327⟩,⟨⟨(R u65 Z837 65),Z4102,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1698,(R u121 Z2531 121),Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z919,Z4127,Z919,Z919⟩,Z1744,(R Z2591 u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3825,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1122 7),Z1886,(R Z2777 u56 56)⟩,⟨⟨Z524,Z3937,Z524,Z524⟩,Z1359,Z2117,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z694 7),Z4018,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1544 32),Z2362,Z3388⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3690,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z977 u28 28) u52 52),Z4155,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1777,(R Z2641 u123 123)⟩,⟨⟨(R u65 Z399 65),Z3866,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u32 Z1165 32),(R u6 Z1924 6),Z2796⟩,⟨⟨Z575,Z3957,Z575,Z575⟩,Z1439,Z2170,(R u128 Z3198 128)⟩,⟨⟨(R u32 Z742 32),(R Z4039 u84 84),(R u32 Z742 32),(R u32 Z742 32)⟩,(R Z1583 u96 96),Z2427,Z3436⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3733,(R Z190 u84 84),(R Z190 u84 84)⟩,Z1043,Z1812,(R Z2697 u84 84)⟩,⟨⟨Z451,Z3896,Z451,Z451⟩,(R u121 (R u90 Z1252 90) 121),(R u7 Z1971 7),(R u120 Z2835 120)⟩,⟨⟨Z613,Z3977,Z613,Z613⟩,Z1475,Z2252,(R u128 Z3291 128)⟩,⟨⟨(R u1 Z804 1),Z4075,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1653 1),(R u57 Z2499 57),Z3512⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3784,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1079,Z1846,Z2739⟩,⟨⟨Z493,Z3917,Z493,Z493⟩,(R (R u90 Z1319 90) u122 122),(R u48 Z2022 48),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R u6 Z650 6),Z3997,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u90 Z1513 90),(R (R (R Z2297 u46 46) u47 47) u61 61),Z3335⟩,⟨⟨Z852,Z4107,Z852,Z852⟩,Z1707,Z2547,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z939,Z4133,Z939,Z939⟩,Z1749,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3837,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1139 71),Z1895,(R u120 Z2782 120)⟩,⟨⟨Z528,Z3941,Z528,Z528⟩,(R Z1371 u123 123),(R (R Z2141 u44 44) u58 58),(R u128 Z3095 128)⟩,⟨⟨(R u71 Z714 71),Z4023,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1549,Z2374,Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3707,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1013,Z4160,Z1013,Z1013⟩,Z1784,(R Z2645 u123 123)⟩,⟨⟨(R u65 Z411 65),Z3875,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u120 Z1193 120),(R u70 Z1941 70),Z2817⟩,⟨⟨Z579,Z3961,Z579,Z579⟩,(R Z1450 u61 61),(R (R Z2194 u44 44) u59 59),Z3211⟩,⟨⟨(R u32 Z751 32),(R Z4045 u84 84),(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1590 32),(R Z2432 u112 112),Z3443⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3756,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1053 u69 69),(R (R Z1825 u44 44) u52 52),Z2704⟩,⟨⟨(R u90 Z459 90),Z3901,(R u90 Z459 90),(R u90 Z459 90)⟩,(R u121 Z1260 121),(R u71 Z1991 71),(R u120 Z2839 120)⟩,⟨⟨Z622,(R Z3981 u84 84),Z622,Z622⟩,(R Z1479 u125 125),Z2259,(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩,⟨⟨(R u65 Z821 65),Z4080,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1676 65),(R u57 Z2506 57),Z3522⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3791,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1093 70),Z1850,(R Z2750 u125 125)⟩,⟨⟨Z501,Z3921,Z501,Z501⟩,Z1333,(R u120 Z2043 120),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨(R u70 Z667 70),Z4003,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u90 Z1525 90),(R (R Z2302 u47 47) u61 61),Z3351⟩,⟨⟨Z878,Z4112,Z878,Z878⟩,Z1721,(R (R Z2565 u52 52) u58 58),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3654,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z948 u84 84),Z4138,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1757,(R Z2620 u59 59)⟩,⟨⟨(R u1 Z376 1),Z3854,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1148 71),(R Z1903 u69 69),Z2786⟩,⟨⟨(R (R Z551 u28 28) u44 44),(R Z3945 u84 84),(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u90 Z1404 90),Z2158,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z723 71),Z4029,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1572,(R Z2379 u112 112),Z3420⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3713,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1027 u5 5),Z4167,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1795,Z2676⟩,⟨⟨Z425,Z3879,Z425,Z425⟩,(R u57 Z1231 57),(R u70 Z1949 70),Z2821⟩,⟨⟨Z596,Z3967,Z596,Z596⟩,(R Z1454 u61 61),Z2203,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨Z766,Z4065,Z766,Z766⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64),Z3458⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3762,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1060 6),Z1829,(R Z2721 u61 61)⟩,⟨⟨Z469,(R Z3905 u84 84),Z469,Z469⟩,(R u90 Z1301 90),(R u71 Z2000 71),Z2844⟩,⟨⟨(R Z630 u69 69),Z3987,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u32 Z1484 32),Z2269,Z3320⟩,⟨⟨(R u65 Z830 65),Z4085,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1687 u105 105),(R u121 Z2523 121),Z3546⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3806,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1102 70),Z1866,Z2758⟩,⟨⟨Z507,Z3927,Z507,Z507⟩,(R (R Z1344 u28 28) u59 59),(R u57 Z2070 57),(R u57 Z2927 57)⟩,⟨⟨(R u70 Z674 70),Z4009,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1535 32),Z2317,Z3375⟩,⟨⟨Z898,Z4117,Z898,Z898⟩,Z1727,Z2571,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3619,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z907,Z4123,Z907,Z907⟩,Z1741,Z2586⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3821,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1116 7),Z1881,Z2770⟩,⟨⟨Z519,Z3934,Z519,Z519⟩,Z1353,(R u57 Z2080 57),Z3052⟩,⟨⟨Z686,Z4014,Z686,Z686⟩,(R u32 Z1540 32),(R (R Z2328 u105 105) u125 125),Z3384⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3665,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R Z973 u28 28) u52 52),Z4151,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1769,Z2632⟩,⟨⟨(R u1 Z385 1),Z3862,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1156 71),(R u6 Z1915 6),(R u120 Z2792 120)⟩,⟨⟨Z563,Z3952,Z563,Z563⟩,Z1428,(R (R Z2167 u105 105) u122 122),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R u71 Z732 71),(R Z4036 u84 84),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1579,Z2422,Z3432⟩⟩,⟨⟨⟨Z161,Z3721,Z161,Z161⟩,Z1037,Z1800,(R u120 Z2685 120)⟩,⟨⟨(R Z447 u26 26),Z3884,(R Z447 u26 26),(R Z447 u26 26)⟩,(R u121 (R u90 Z1246 90) 121),(R u7 Z1962 7),(R Z2831 u56 56)⟩,⟨⟨Z609,Z3974,Z609,Z609⟩,Z1466,(R Z2221 u123 123),(R u128 Z3247 128)⟩,⟨⟨(R u1 Z795 1),Z4071,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1640,(R u57 Z2493 57),Z3501⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3778,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1074 6),Z1838,Z2732⟩,⟨⟨Z481,Z3912,Z481,Z481⟩,(R u90 Z1312 90),Z2011,Z2858⟩,⟨⟨(R u6 Z641 6),Z3994,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1497 32),(R Z2275 u112 112),Z3328⟩,⟨⟨Z840,Z4103,Z840,Z840⟩,Z1701,(R u121 Z2532 121),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z921,Z4129,Z921,Z921⟩,Z1745,(R Z2592 u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3830,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1127 7),Z1889,(R Z2779 u56 56)⟩,⟨⟨Z525,Z3938,Z525,Z525⟩,Z1360,Z2126,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u7 Z697 7),Z4020,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1545,Z2363,Z3390⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3691,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1004,Z4156,Z1004,Z1004⟩,Z1778,(R Z2642 u123 123)⟩,⟨⟨(R u65 Z402 65),Z3868,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u32 Z1168 32),(R u70 Z1935 70),Z2797⟩,⟨⟨Z576,Z3958,Z576,Z576⟩,Z1440,Z2185,(R u128 Z3199 128)⟩,⟨⟨(R u32 Z745 32),(R Z4041 u84 84),(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1584 u96 96),(R Z2429 u112 112),Z3437⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3735,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1045,(R (R Z1820 u44 44) u52 52),Z2700⟩,⟨⟨(R u90 Z453 90),Z3897,(R u90 Z453 90),(R u90 Z453 90)⟩,(R u121 Z1255 121),(R u7 Z1974 7),(R u120 Z2836 120)⟩,⟨⟨Z616,Z3978,Z616,Z616⟩,(R Z1476 u125 125),Z2253,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨(R u1 Z806 1),Z4076,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u1 Z1659 1),(R u57 Z2502 57),Z3515⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3786,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1086 70),Z1847,Z2745⟩,⟨⟨Z495,Z3918,Z495,Z495⟩,(R (R u90 Z1320 90) u122 122),(R Z2034 u56 56),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨(R Z656 u46 46),Z3998,(R Z656 u46 46),(R Z656 u46 46)⟩,(R u90 Z1514 90),(R (R (R Z2299 u46 46) u47 47) u61 61),Z3337⟩,⟨⟨Z858,Z4108,Z858,Z858⟩,Z1710,Z2560,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z942,Z4134,Z942,Z942⟩,Z1751,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z368,Z3839,Z368,Z368⟩,(R u71 Z1142 71),(R Z1900 u69 69),(R u120 Z2783 120)⟩,⟨⟨Z532,Z3942,Z532,Z532⟩,(R Z1372 u123 123),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u128 Z3096 128)⟩,⟨⟨(R u71 Z717 71),Z4025,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1550,(R Z2376 u112 112),Z3413⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3708,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1019,Z4161,Z1019,Z1019⟩,Z1786,(R Z2646 u123 123)⟩,⟨⟨(R Z417 u105 105),Z3876,(R Z417 u105 105),(R Z417 u105 105)⟩,(R (R Z1210 u84 84) u96 96),(R u70 Z1944 70),Z2818⟩,⟨⟨Z580,Z3962,Z580,Z580⟩,(R Z1451 u61 61),(R (R (R Z2195 u44 44) u47 47) u59 59),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨(R u48 Z752 48),(R Z4046 u84 84),(R u48 Z752 48),(R u48 Z752 48)⟩,(R u32 Z1595 32),(R Z2433 u112 112),Z3445⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3758,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1055 u69 69),Z1826,Z2706⟩,⟨⟨Z460,Z3902,Z460,Z460⟩,(R u121 Z1261 121),(R u71 Z1993 71),(R u120 Z2840 120)⟩,⟨⟨Z625,(R Z3982 u84 84),Z625,Z625⟩,(R Z1480 u125 125),Z2263,Z3317⟩,⟨⟨(R u65 Z824 65),Z4081,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1679 65),(R u121 Z2516 121),Z3524⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3792,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1095 70),Z1851,(R Z2751 u125 125)⟩,⟨⟨Z503,Z3922,Z503,Z503⟩,Z1334,(R u120 Z2049 120),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨(R u70 Z668 70),Z4004,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u90 Z1526 90),Z2304,Z3353⟩,⟨⟨(R u90 Z880 90),Z4113,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1722,(R (R Z2567 u52 52) u58 58),Z3593⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3656,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z952,Z4139,Z952,Z952⟩,Z1758,Z2623⟩,⟨⟨(R u1 Z377 1),Z3858,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1150 71),(R Z1904 u69 69),Z2787⟩,⟨⟨(R (R Z552 u28 28) u44 44),(R Z3946 u84 84),(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u90 Z1405 90),Z2161,Z3158⟩,⟨⟨(R u71 Z726 71),Z4030,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1573,(R Z2381 u112 112),Z3422⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3715,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1031,Z1796,(R u120 Z2678 120)⟩,⟨⟨Z428,Z3880,Z428,Z428⟩,(R u57 Z1232 57),(R u70 Z1950 70),Z2823⟩,⟨⟨Z599,Z3968,Z599,Z599⟩,Z1456,Z2214,(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4066,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3486⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3763,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1067 6),Z1830,(R Z2722 u61 61)⟩,⟨⟨Z474,(R Z3906 u84 84),Z474,Z474⟩,(R u90 Z1303 90),(R u71 Z2002 71),Z2846⟩,⟨⟨(R Z631 u69 69),Z3988,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1485 32),(R Z2270 u112 112),Z3321⟩,⟨⟨(R u65 Z832 65),Z4087,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1693,(R u121 Z2525 121),Z3547⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3810,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1103 70),Z1869,Z2759⟩,⟨⟨Z510,Z3928,Z510,Z510⟩,(R (R Z1345 u28 28) u59 59),(R u57 Z2072 57),(R u57 Z2928 57)⟩,⟨⟨(R u70 Z676 70),Z4010,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1536 32),(R (R Z2323 u105 105) u125 125),Z3376⟩,⟨⟨Z900,Z4118,Z900,Z900⟩,Z1730,Z2573,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3620,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z913,Z4125,Z913,Z913⟩,Z1742,(R Z2588 u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3823,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1118 7),Z1883,Z2771⟩,⟨⟨Z521,Z3935,Z521,Z521⟩,Z1354,(R u57 Z2081 57),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z688 7),(R Z4015 u84 84),(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1541 32),Z2360,Z3385⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3670,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z975 u28 28) u52 52),Z4152,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1774,Z2633⟩,⟨⟨Z391,Z3863,Z391,Z391⟩,Z1158,(R u6 Z1918 6),(R u120 Z2793 120)⟩,⟨⟨Z569,Z3955,Z569,Z569⟩,Z1433,(R (R Z2168 u105 105) u122 122),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨Z735,(R Z4037 u84 84),Z735,Z735⟩,(R Z1581 u96 96),Z2424,Z3433⟩⟩,⟨⟨⟨Z163,Z3722,Z163,Z163⟩,Z1039,Z1803,Z2687⟩,⟨⟨Z448,Z3885,Z448,Z448⟩,(R u121 (R u90 Z1249 90) 121),(R u7 Z1965 7),(R u120 Z2833 120)⟩,⟨⟨Z610,Z3975,Z610,Z610⟩,Z1468,(R (R Z2222 u105 105) u123 123),Z3257⟩,⟨⟨(R u1 Z798 1),Z4072,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u1 Z1644 1),(R u57 Z2496 57),Z3509⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3780,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1076 6),Z1839,Z2733⟩,⟨⟨Z484,Z3915,Z484,Z484⟩,(R (R u90 Z1317 90) u122 122),(R u48 Z2013 48),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R u6 Z644 6),Z3995,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1506 u26 26),Z2276,Z3331⟩,⟨⟨Z845,Z4104,Z845,Z845⟩,Z1704,Z2537,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,Z4130,Z935,Z935⟩,Z1746,(R Z2593 u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3833,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1129 7),Z1890,(R u120 Z2780 120)⟩,⟨⟨Z526,Z3939,Z526,Z526⟩,Z1365,(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u7 Z700 7),Z4021,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1546,Z2365,Z3405⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3692,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1006,Z4157,Z1006,Z1006⟩,Z1780,Z2643⟩,⟨⟨(R u65 Z405 65),Z3873,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 Z1174 32),(R u70 Z1938 70),Z2804⟩,⟨⟨Z577,Z3959,Z577,Z577⟩,Z1442,(R (R (R Z2191 u44 44) u47 47) u59 59),(R u128 Z3200 128)⟩,⟨⟨(R u48 Z746 48),(R Z4042 u84 84),(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1585 u96 96),(R Z2430 u112 112),Z3439⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3737,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1048,(R (R Z1823 u44 44) u52 52),Z2701⟩,⟨⟨Z454,Z3899,Z454,Z454⟩,(R u121 Z1257 121),(R u7 Z1977 7),(R u120 Z2837 120)⟩,⟨⟨Z618,Z3979,Z618,Z618⟩,(R Z1477 u125 125),Z2257,(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨(R u1 Z809 1),Z4078,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u65 Z1670 65),(R u57 Z2503 57),Z3517⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3787,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1089 70),Z1848,(R Z2747 u125 125)⟩,⟨⟨Z496,Z3919,Z496,Z496⟩,(R (R u90 Z1321 90) u122 122),Z2038,(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R u70 Z661 70),Z4001,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1516,(R (R (R Z2300 u46 46) u47 47) u61 61),Z3339⟩,⟨⟨(R Z866 u26 26),Z4110,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1715,(R (R Z2562 u52 52) u58 58),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3651,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z945 u84 84),Z4135,(R Z945 u84 84),(R Z945 u84 84)⟩,Z1752,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u1 Z370 1),Z3840,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1144 71),(R Z1901 u69 69),Z2784⟩,⟨⟨(R Z548 u28 28),Z3943,(R Z548 u28 28),(R Z548 u28 28)⟩,(R Z1373 u123 123),Z2154,(R u128 Z3097 128)⟩,⟨⟨(R u71 Z720 71),Z4026,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1553,(R Z2377 u112 112),Z3415⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3710,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1022,Z4165,Z1022,Z1022⟩,Z1789,(R u120 Z2674 120)⟩,⟨⟨Z421,Z3877,Z421,Z421⟩,Z1216,(R u70 Z1946 70),Z2819⟩,⟨⟨Z583,Z3965,Z583,Z583⟩,(R Z1452 u61 61),(R (R Z2196 u47 47) u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),(R Z4047 u84 84),(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1601 32),(R (R u48 (R (R (R Z2456 u44 44) u46 46) u47 47) 48) u64 64),Z3446⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3759,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1056 u69 69),Z1827,Z2710⟩,⟨⟨(R u90 Z463 90),Z3903,(R u90 Z463 90),(R u90 Z463 90)⟩,(R u90 Z1296 90),(R u71 Z1997 71),(R u120 Z2841 120)⟩,⟨⟨(R Z627 u69 69),Z3985,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1481,Z2264,Z3318⟩,⟨⟨(R u65 Z826 65),Z4083,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u65 Z1682 65),(R u121 Z2519 121),Z3530⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3801,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1097 70),Z1852,(R Z2752 u125 125)⟩,⟨⟨Z504,Z3925,Z504,Z504⟩,Z1336,(R Z2059 u112 112),(R u120 Z2908 120)⟩,⟨⟨(R u70 Z670 70),Z4005,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1531 u96 96),Z2306,Z3372⟩,⟨⟨(R u90 Z889 90),Z4114,(R u90 Z889 90),(R u90 Z889 90)⟩,Z1724,Z2568,Z3596⟩⟩⟩,⟨⟨⟨⟨Z35,Z3660,Z35,Z35⟩,⟨Z954,Z4147,Z954,Z954⟩,Z1760,Z2624⟩,⟨⟨(R u1 Z379 1),Z3859,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1152 71),Z1905,Z2788⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3949,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1411,(R (R Z2164 u105 105) u122 122),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z727 71),Z4031,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1575,Z2419,Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3716,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1032,Z1797,(R u120 Z2679 120)⟩,⟨⟨Z434,Z3881,Z434,Z434⟩,(R u57 Z1234 57),(R u70 Z1951 70),Z2824⟩,⟨⟨(R Z601 u5 5),Z3969,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1457,(R (R Z2217 u105 105) u123 123),(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4067,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R (R u32 Z1611 32) u64 64),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3488⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3764,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1069 6),Z1833,(R Z2725 u61 61)⟩,⟨⟨Z477,Z3909,Z477,Z477⟩,(R u90 Z1306 90),(R u71 Z2003 71),Z2847⟩,⟨⟨Z633,Z3991,Z633,Z633⟩,Z1490,(R Z2271 u112 112),Z3322⟩,⟨⟨(R u65 Z834 65),Z4088,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1695,(R u121 Z2528 121),Z3550⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3816,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1105,(R Z1874 u5 5),Z2760⟩,⟨⟨Z512,Z3929,Z512,Z512⟩,(R (R Z1346 u28 28) u59 59),(R u57 Z2074 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u70 Z677 70),Z4011,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1537 32),(R (R Z2325 u105 105) u125 125),Z3378⟩,⟨⟨Z902,Z4120,Z902,Z902⟩,Z1731,Z2577,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3632,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z916,Z4126,Z916,Z916⟩,Z1743,(R Z2589 u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3824,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1120 7),Z1884,(R Z2776 u56 56)⟩,⟨⟨Z522,Z3936,Z522,Z522⟩,Z1356,(R u57 Z2083 57),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z691 7),Z4017,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1543 32),Z2361,Z3386⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3689,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z976 u28 28) u52 52),Z4153,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1775,Z2639⟩,⟨⟨(R u65 Z396 65),Z3864,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1163,(R u6 Z1921 6),(R u120 Z2794 120)⟩,⟨⟨Z574,Z3956,Z574,Z574⟩,Z1434,(R Z2169 u122 122),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z739,(R Z4038 u84 84),Z739,Z739⟩,(R Z1582 u96 96),Z2425,Z3434⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3724,(R Z188 u84 84),(R Z188 u84 84)⟩,Z1041,Z1806,(R u120 Z2690 120)⟩,⟨⟨(R u90 Z450 90),Z3886,(R u90 Z450 90),(R u90 Z450 90)⟩,(R u121 (R u90 Z1251 90) 121),(R u7 Z1968 7),(R u120 Z2834 120)⟩,⟨⟨Z612,Z3976,Z612,Z612⟩,Z1471,Z2251,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u1 Z800 1),Z4074,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u1 Z1647 1),(R u57 Z2497 57),Z3510⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3782,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1077 6),Z1841,Z2738⟩,⟨⟨Z490,Z3916,Z490,Z490⟩,(R (R u90 Z1318 90) u122 122),(R u48 Z2016 48),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨(R u6 Z647 6),Z3996,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u90 Z1512 90),Z2294,Z3333⟩,⟨⟨Z849,Z4106,Z849,Z849⟩,Z1705,Z2541,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z937,Z4131,Z937,Z937⟩,Z1748,Z2594⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3835,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1130 7),Z1892,(R u120 Z2781 120)⟩,⟨⟨Z527,Z3940,Z527,Z527⟩,(R Z1370 u123 123),(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z703 7),Z4022,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1547,Z2372,Z3408⟩⟩,⟨⟨⟨Z88,Z3696,Z88,Z88⟩,⟨Z1008,Z4159,Z1008,Z1008⟩,Z1783,(R Z2644 u123 123)⟩,⟨⟨(R u65 Z408 65),Z3874,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1186 u56 56),(R u70 Z1940 70),Z2806⟩,⟨⟨Z578,Z3960,Z578,Z578⟩,Z1449,(R (R (R Z2193 u44 44) u47 47) u59 59),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),(R Z4043 u84 84),(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1589 32),(R Z2431 u112 112),Z3441⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3739,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1051 u69 69),(R (R Z1824 u44 44) u52 52),Z2703⟩,⟨⟨(R u90 Z457 90),Z3900,(R u90 Z457 90),(R u90 Z457 90)⟩,(R u121 Z1258 121),(R u71 Z1988 71),(R u120 Z2838 120)⟩,⟨⟨Z619,Z3980,Z619,Z619⟩,(R Z1478 u125 125),Z2258,(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨Z814,Z4079,Z814,Z814⟩,(R u65 Z1673 65),(R u57 Z2505 57),Z3521⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3789,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1091 70),Z1849,(R Z2748 u125 125)⟩,⟨⟨Z500,Z3920,Z500,Z500⟩,Z1322,(R u120 Z2040 120),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨(R u70 Z664 70),Z4002,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1517,(R (R Z2301 u46 46) u61 61),Z3341⟩,⟨⟨(R u90 Z876 90),Z4111,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1716,(R (R Z2563 u52 52) u58 58),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3652,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z947 u84 84),Z4137,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1754,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u1 Z373 1),Z3841,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1146 71),(R Z1902 u69 69),Z2785⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3944,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1374 u123 123),Z2156,Z3098⟩,⟨⟨(R u71 Z721 71),Z4027,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1571,(R Z2378 u112 112),Z3417⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3712,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1025 u5 5),Z4166,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1794,Z2675⟩,⟨⟨Z422,Z3878,Z422,Z422⟩,(R u57 Z1229 57),(R u70 Z1947 70),Z2820⟩,⟨⟨Z590,Z3966,Z590,Z590⟩,(R Z1453 u61 61),Z2201,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4063,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 (R Z1608 u28 28) 32),(R (R u48 (R (R (R Z2458 u44 44) u46 46) u47 47) 48) u64 64),Z3456⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3760,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1057,Z1828,Z2712⟩,⟨⟨(R u90 Z466 90),Z3904,(R u90 Z466 90),(R u90 Z466 90)⟩,(R u90 Z1297 90),(R u71 Z1999 71),Z2843⟩,⟨⟨(R Z628 u69 69),Z3986,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1483 32),Z2265,Z3319⟩,⟨⟨(R u65 Z828 65),Z4084,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u65 Z1685 65),(R u121 Z2522 121),Z3531⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3803,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1100 70),Z1860,Z2753⟩,⟨⟨Z506,Z3926,Z506,Z506⟩,Z1339,(R u57 Z2067 57),(R u57 Z2926 57)⟩,⟨⟨(R u70 Z673 70),Z4006,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1534,Z2311,Z3373⟩,⟨⟨(R Z894 u84 84),Z4116,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1725,Z2570,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3661,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z957,Z4148,Z957,Z957⟩,Z1763,Z2626⟩,⟨⟨(R u1 Z382 1),Z3860,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1153 71),(R u6 Z1909 6),(R u120 Z2790 120)⟩,⟨⟨Z556,Z3950,Z556,Z556⟩,(R u90 Z1417 90),(R Z2165 u105 105),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z729 71),(R Z4033 u84 84),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1576,Z2420,Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3718,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1034,Z1798,Z2681⟩,⟨⟨(R Z442 u26 26),Z3882,(R Z442 u26 26),(R Z442 u26 26)⟩,(R u57 Z1235 57),Z1952,(R Z2829 u56 56)⟩,⟨⟨(R Z602 u5 5),Z3970,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1460,(R (R Z2219 u105 105) u123 123),(R u128 Z3245 128)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4068,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2488,Z3489⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3775,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1071 6),Z1836,(R Z2726 u61 61)⟩,⟨⟨Z478,Z3910,Z478,Z478⟩,(R u90 Z1307 90),(R u71 Z2004 71),Z2849⟩,⟨⟨(R u6 Z635 6),Z3992,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1491,(R Z2272 u112 112),Z3323⟩,⟨⟨(R u65 Z835 65),Z4089,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1696,(R u121 Z2529 121),Z3557⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3817,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1110,(R Z1875 u5 5),Z2761⟩,⟨⟨Z513,Z3930,Z513,Z513⟩,(R (R Z1347 u28 28) u59 59),(R u57 Z2076 57),(R u121 Z2943 121)⟩,⟨⟨(R u70 Z679 70),Z4012,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1538 32),(R Z2326 u125 125),Z3380⟩,⟨⟨Z903,Z4121,Z903,Z903⟩,Z1733,Z2579,Z3616⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458313 ok2458313)
