import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2470979 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3473717) (lf 155655) (lf 155655)) (node (lf 125906229502117) (lf 136351925076026) (lf 125906229502117) (lf 125906229502117)) (lf 8412670172896167501956) (lf 1062977070777794724)) (node (node (lf 1302663) (lf 3375461) (lf 1302663) (lf 1302663)) (lf 7315365933) (lf 630853) (lf 68727060930637)) (node (node (lf 2080563219) (lf 11274616837) (lf 2080563219) (lf 2080563219)) (lf 29140480991253) (lf 118761551593620) (lf 9445818464107210014928)) (node (node (lf 2214846491) (lf 12483436602) (lf 2214846491) (lf 2214846491)) (lf 4094074925) (lf 8523604059) (lf 3178761))) (node (node (node (lf 73733) (lf 3408193) (lf 73733) (lf 73733)) (node (lf 127004935774371) (lf 131955623329876) (lf 127004935774371) (lf 127004935774371)) (lf 127008023060679) (lf 1044962122311188646)) (node (node (lf 1204243) (lf 3211631) (lf 1204243) (lf 1204243)) (lf 3154468903) (lf 7449862223) (lf 69826572574823)) (node (node (lf 1261021641035644936) (lf 15435874309) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 846777897163571348) (lf 118761685827734) (lf 3080313)) (node (node (lf 8191210140627843104918) (lf 16644186232) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015844126878) (lf 122610245099679) (lf 3424531))) (node (node (node (lf 1630343) (lf 3424585) (lf 1630343) (lf 1630343)) (node (lf 101716168335525) (lf 139652607492186) (lf 101716168335525) (lf 101716168335525)) (lf 1477224663142137864) (lf 136904835899593)) (node (node (lf 801725406134829203) (lf 3539315) (lf 801725406134829203) (lf 801725406134829203)) (lf 3288719401) (lf 5436448841) (lf 132507192058031)) (node (node (lf 50031738740763) (lf 11275395112) (lf 50031738740763) (lf 50031738740763)) (lf 136351858458776) (lf 1117012018962432152) (lf 25636626542)) (node (node (lf 2886000675) (lf 10201563160) (lf 2886000675) (lf 2886000675)) (lf 5570617411) (lf 6778806339) (lf 3195163))) (node (node (node (lf 1286289) (lf 3408215) (lf 1286289) (lf 1286289)) (lf 12550774955) (lf 8560226109437932765320) (lf 15906660555)) (node (node (lf 117108525670547) (lf 3506557) (lf 117108525670547) (lf 117108525670547)) (lf 3959857203) (lf 5839151171) (lf 1657386792662171728)) (node (node (lf 1946378261) (lf 15436144742) (lf 1946378261) (lf 1946378261)) (lf 105015911211163) (lf 745501) (lf 3162371)) (node (node (lf 55528894275619) (lf 116560312827956) (lf 55528894275619) (lf 55528894275619)) (lf 55531042086981) (lf 55531981545509) (lf 3424553)))) (node (node (node (node (lf 9518817198302440767492) (lf 3408183) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113556504708) (lf 117661166649416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 47834058006599) (lf 61029808136231)) (node (node (lf 1695903) (lf 3506533) (lf 1695903) (lf 1695903)) (lf 15906218155) (lf 13758980293) (lf 13429734148748914294828)) (node (node (lf 87421443301523) (lf 12482723845) (lf 87421443301523) (lf 87421443301523)) (lf 1387137825643986964) (lf 52232641372183) (lf 9445818464106941382832)) (node (node (lf 6375596059) (lf 14228267092) (lf 6375596059) (lf 6375596059)) (lf 8389107741) (lf 6376054815) (lf 3195149))) (node (node (node (lf 1122437) (lf 3522881) (lf 1122437) (lf 1122437)) (node (lf 1035920284480454790) (lf 119861129461846) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 7896134315035445444742) (lf 136904835916005)) (node (node (lf 5570207763) (lf 3342703) (lf 5570207763) (lf 5570207763)) (lf 11879702699) (lf 16040730831) (lf 69826572574767)) (node (node (lf 119307817394325) (lf 16643981317) (lf 119307817394325) (lf 119307817394325)) (lf 3422871575) (lf 136903762043093) (lf 141303956054201)) (node (node (lf 270367) (lf 17046839422) (lf 270367) (lf 270367)) (lf 1144019321196232862) (lf 140202699579551) (lf 3227925))) (node (node (node (lf 79791760533807327459983364) (lf 3162443) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128104447385737) (lf 15301836900) (lf 128104447385737) (lf 128104447385737)) (lf 119311039013063) (lf 136905372803241)) (node (node (lf 46732801122323) (lf 3424633) (lf 46732801122323) (lf 46732801122323)) (lf 62125695672361) (lf 101553901283135817486237712) (lf 16040911055)) (node (node (lf 120407194837147) (lf 12483354682) (lf 120407194837147) (lf 120407194837147)) (lf 1414163272303001642) (lf 6107586587) (lf 210015244632158)) (node (node (lf 11208532131) (lf 109962437656616) (lf 11208532131) (lf 11208532131)) (lf 15235326147) (lf 13060754226330580041762) (lf 3178789))) (node (node (node (lf 1679517) (lf 3539287) (lf 1679517) (lf 1679517)) (lf 12550758563) (lf 1486237360290627659) (lf 16040878251)) (node (node (lf 117110136316053) (lf 3408255) (lf 117110136316053) (lf 117110136316053)) (lf 417827) (lf 102157552558725185994768402) (lf 132507192107241)) (node (node (lf 4093911069) (lf 16644104312) (lf 4093911069) (lf 4093911069)) (lf 855787295844155546) (lf 8389353501) (lf 3227907)) (node (node (lf 55528894341157) (lf 126455917625396) (lf 55528894341157) (lf 55528894341157)) (lf 125907571876035) (lf 1603336999258325028) (lf 3162411)))) (node (node (node (node (lf 1204359) (lf 3522871) (lf 1204359) (lf 1204359)) (node (lf 3154452519) (lf 131954818023496) (lf 3154452519) (lf 3154452519)) (lf 56630687883331) (lf 1612349146650951718)) (node (node (lf 139273) (lf 3424615) (lf 139273) (lf 139273)) (lf 12684992677) (lf 15906480325) (lf 16175177933)) (node (node (lf 711652314142883974) (lf 14227767301) (lf 711652314142883974) (lf 711652314142883974)) (lf 101716973740181) (lf 1540278906820018198) (lf 679987)) (node (node (lf 12819112095) (lf 14630920282) (lf 12819112095) (lf 12819112095)) (lf 103916399665325) (lf 69825364451415) (lf 3326221))) (node (node (node (lf 1105927) (lf 3195205) (lf 1105927) (lf 1105927)) (node (lf 26940786663461) (lf 136353804124246) (lf 26940786663461) (lf 26940786663461)) (lf 8486466157489704943750) (lf 132506789404873)) (node (node (lf 5570256915) (lf 3457393) (lf 5570256915) (lf 5570256915)) (lf 11745452199) (lf 14966972615) (lf 13503584177088541343790)) (node (node (lf 7969822190145161576596) (lf 17046683653) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 20804059158) (lf 136903762043033) (lf 140754200232120)) (node (node (lf 88521290514576) (lf 109961363914776) (lf 88521290514576) (lf 88521290514576)) (lf 21475328032) (lf 1144036915530023070) (lf 3211543))) (node (node (node (lf 7379382255801213173892) (lf 3342675) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118005452542083208) (lf 15436054630) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 119311039013061) (lf 9150666052579048063144)) (node (node (lf 83417800140907063963435012) (lf 3539321) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 97318524526761) (lf 941365585509941392) (lf 140203773452495)) (node (node (lf 102815008776339) (lf 14228185172) (lf 102815008776339) (lf 102815008776339)) (lf 1414162721943142426) (lf 122060489179290) (lf 140754603065566)) (node (node (lf 11476983971) (lf 125355600674856) (lf 11476983971) (lf 11476983971)) (lf 1613893) (lf 15369789603) (lf 3326245))) (node (node (node (lf 385041) (lf 3375457) (lf 385041) (lf 385041)) (lf 3020251173) (lf 14698520779) (lf 130857723248810)) (node (node (lf 7822230220957683957892) (lf 3539327) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550840499) (lf 5704818709) (lf 132507192074449)) (node (node (lf 499741) (lf 17046757502) (lf 499741) (lf 499741)) (lf 4094124085) (lf 1024077) (lf 3326211)) (node (node (lf 99517145063587) (lf 139650057355316) (lf 99517145063587) (lf 99517145063587)) (lf 117111747322053) (lf 130307766132933) (lf 3522863)))) (node (node (node (node (lf 1597587) (lf 3522875) (lf 1597587) (lf 1597587)) (node (lf 6912532515) (lf 117661971955796) (lf 6912532515) (lf 6912532515)) (lf 118210990497987) (lf 131407277777063)) (node (node (lf 1187977) (lf 3178861) (lf 1187977) (lf 1187977)) (lf 1433647) (lf 6376005711) (lf 132507057823949)) (node (node (lf 18143619768341) (lf 14630469637) (lf 18143619768341) (lf 18143619768341)) (lf 103916265447589) (lf 119311441649815) (lf 2039929)) (node (node (lf 14966579355) (lf 15436226662) (lf 14966579355) (lf 14966579355)) (lf 103916332482716) (lf 69825364418639) (lf 3260687))) (node (node (node (lf 581639) (lf 3227975) (lf 581639) (lf 581639)) (node (lf 10920688686960707141640) (lf 126458467762266) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1477224663142154308) (lf 128108608430249)) (node (node (lf 12013707411) (lf 3359091) (lf 12013707411) (lf 12013707411)) (lf 16040452263) (lf 1712209) (lf 16175194319)) (node (node (lf 1269787) (lf 1187975) (lf 1269787) (lf 1269787)) (lf 136901614280857) (lf 136903761928345) (lf 8389500989)) (node (node (lf 2617548835) (lf 125354526933016) (lf 2617548835) (lf 2617548835)) (lf 1597507) (lf 663585) (lf 3473689))) (node (node (node (lf 630801) (lf 3473749) (lf 630801) (lf 630801)) (node (lf 1342097980676988962) (lf 139654083887216) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 119310502109321) (lf 9150666052578913616040)) (node (node (lf 86321931657363) (lf 3391869) (lf 86321931657363) (lf 86321931657363)) (lf 797232803100295312) (lf 6107603027) (lf 62129856946257)) (node (node (lf 837756402579759250) (lf 14630838362) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399648923) (lf 122060489179290) (lf 141304358969585)) (node (node (lf 8338730055520019054755) (lf 11275305000) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 55531042021443) (lf 1859779) (lf 3309863))) (node (node (node (lf 9961593105864873607174) (lf 3490145) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4094042157) (lf 14698504387) (lf 1941613)) (node (node (lf 47830433718291) (lf 1089553) (lf 47830433718291) (lf 47830433718291)) (lf 12550824083) (lf 118761551593620) (lf 141303419347121)) (node (node (lf 10805813397) (lf 11275477032) (lf 10805813397) (lf 10805813397)) (lf 33539064504365) (lf 12839492371139302883356) (lf 3482023)) (node (node (lf 125906229436579) (lf 119859250413626) (lf 125906229436579) (lf 125906229436579)) (lf 7822338331541218279556) (lf 1062977070778040516) (lf 3309873))))) (node (node (node (node (node (lf 286739) (lf 3506485) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 12483264570) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1630279) (lf 1892455)) (node (node (lf 1433735) (lf 3391845) (lf 1433735) (lf 1433735)) (lf 11879686315) (lf 7315497029) (lf 68727060930605)) (node (node (lf 5838659603) (lf 11275378728) (lf 5838659603) (lf 5838659603)) (lf 33538661720085) (lf 1761367) (lf 9445818464107210014896)) (node (node (lf 2214846487) (lf 13422362641) (lf 2214846487) (lf 2214846487)) (lf 4094074909) (lf 6376087583) (lf 3211529))) (node (node (node (lf 172037) (lf 3440961) (lf 172037) (lf 172037)) (node (lf 127005338443943) (lf 136353669906516) (lf 127005338443943) (lf 127005338443943)) (lf 127007486173379) (lf 1071984270166769830)) (node (node (lf 1543675923) (lf 3244399) (lf 1543675923) (lf 1543675923)) (lf 7449468971) (lf 14027448523) (lf 62129856897103)) (node (node (lf 1261025489527685128) (lf 15436128358) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 828761849185206420) (lf 999917878962077846) (lf 3080313)) (node (node (lf 1318945) (lf 1015825) (lf 1318945) (lf 1318945)) (lf 139650796044462) (lf 140202699612367) (lf 3522835))) (node (node (node (lf 1122313) (lf 3457353) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 126459138850916) (lf 92919941079177) (lf 92919941079177)) (lf 119310502125765) (lf 136904835899561)) (node (node (lf 1220629) (lf 3252619) (lf 1220629) (lf 1220629)) (lf 62125695688745) (lf 62127843418185) (lf 140203907735759)) (node (node (lf 50031738707987) (lf 12080021511) (lf 50031738707987) (lf 50031738707987)) (lf 136351858360472) (lf 1117012018828214424) (lf 25636626526)) (node (node (lf 3422871587) (lf 139648178307096) (lf 3422871587) (lf 3422871587)) (lf 97322144410151951708749891) (lf 6778806307) (lf 3244315))) (node (node (node (lf 1417361) (lf 3424599) (lf 1417361) (lf 1417361)) (lf 102816082649251) (lf 8560262138234951729288) (lf 15906660523)) (node (node (lf 117110136283283) (lf 3539325) (lf 117110136283283) (lf 117110136283283)) (lf 3557187619) (lf 5839151123) (lf 1657386792662171696)) (node (node (lf 4093878299) (lf 16107044871) (lf 4093878299) (lf 4093878299)) (lf 102816351084699) (lf 8389353557) (lf 3187075)) (node (node (lf 29140078370853) (lf 117659824472116) (lf 29140078370853) (lf 29140078370853)) (lf 97926090784102505085681668) (lf 59930162274341) (lf 3457321)))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 119860189937736) (lf 1368103) (lf 1368103)) (lf 56630151028807) (lf 1612349146651181126)) (node (node (lf 1695919) (lf 3539301) (lf 1695919) (lf 1695919)) (lf 11879686309) (lf 15906480331) (lf 13429788193594314162220)) (node (node (lf 118207768879251) (lf 12483338298) (lf 118207768879251) (lf 118207768879251)) (lf 1387141674136010772) (lf 1540282755446358086) (lf 9445818463007429755056)) (node (node (lf 6375596055) (lf 14362001425) (lf 6375596055) (lf 6375596055)) (lf 68723570810925) (lf 8523604047) (lf 3244301))) (node (node (node (lf 1220741) (lf 3547567) (lf 1220741) (lf 1220741)) (node (lf 1035923583082487942) (lf 125358687682646) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 8486430125394151096454) (lf 128108608659657)) (node (node (lf 1812127763) (lf 3375473) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 13893198023) (lf 69826438291535)) (node (node (lf 119307280490633) (lf 16644087928) (lf 119307280490633) (lf 119307280490633)) (lf 20804157478) (lf 119311441764505) (lf 136904835801273)) (node (node (lf 2214830105) (lf 92369177608216) (lf 2214830105) (lf 2214830105)) (lf 4094042145) (lf 1144036915530088654) (lf 3277077))) (node (node (node (lf 79791760605864921497911300) (lf 3211601) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6789194545579406164104) (lf 139653278580836) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 114912455614601) (lf 132506789159081)) (node (node (lf 29139004497941) (lf 3449251) (lf 29139004497941) (lf 29139004497941)) (lf 7583703085) (lf 132505178595533) (lf 16040911023)) (node (node (lf 102814874558611) (lf 13422362631) (lf 102814874558611) (lf 102814874558611)) (lf 1414163272303001626) (lf 52232909905947) (lf 141304358887647)) (node (node (lf 11476967587) (lf 116559507521576) (lf 11476967587) (lf 11476967587)) (lf 13624729795) (lf 15504023779) (lf 3195173))) (node (node (node (lf 1679533) (lf 3277149) (lf 1679533) (lf 1679533)) (lf 837765199746654370) (lf 13893214411) (lf 16040681643)) (node (node (lf 117110136348821) (lf 3441023) (lf 117110136348821) (lf 117110136348821)) (lf 417811) (lf 1744981) (lf 141303419363565)) (node (node (lf 270365) (lf 1015815) (lf 270365) (lf 270365)) (lf 846779546229620890) (lf 696397) (lf 3260675)) (node (node (lf 88253503491431971867082756) (lf 131953475846196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 117111747289283) (lf 1603340847750348836) (lf 3244331)))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 136352864600136) (lf 56628003282983) (lf 56628003282983)) (lf 56630687948871) (lf 131407277777123)) (node (node (lf 270353) (lf 3457383) (lf 270353) (lf 270353)) (lf 15906218149) (lf 1062963875027697860) (lf 16175177901)) (node (node (lf 963857191877664902) (lf 14228168788) (lf 963857191877664902) (lf 963857191877664902)) (lf 103915996995749) (lf 1540282755446259734) (lf 203416228479026)) (node (node (lf 14966595743) (lf 15301640209) (lf 14966595743) (lf 14966595743)) (lf 103916399665309) (lf 52232909938719) (lf 3162383))) (node (node (node (lf 73735) (lf 3227973) (lf 73735) (lf 73735)) (node (lf 22542605918217) (lf 14362312790) (lf 22542605918217) (lf 22542605918217)) (lf 1646665) (lf 132506789404841)) (node (node (lf 82814444134824463330082835) (lf 3482023) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819226795) (lf 16040714439) (lf 13503584176538181550126)) (node (node (lf 7969822186296669536392) (lf 17046741118) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 170427658059798) (lf 136903762026697) (lf 136904768684216)) (node (node (lf 88521290481808) (lf 116558433779736) (lf 88521290481808) (lf 88521290481808)) (lf 175925887369248) (lf 1144036915261587614) (lf 3227927))) (node (node (node (lf 7379454313395251101828) (lf 3375445) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034123400) (lf 139653412798566) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 128107132035269) (lf 8855486620552901755048)) (node (node (lf 83418980732527781374738436) (lf 3187075) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132503030849709) (lf 1080978823360118928) (lf 140203773452463)) (node (node (lf 120407194820755) (lf 14362001415) (lf 120407194820755) (lf 120407194820755)) (lf 105016045559979) (lf 14899962010) (lf 140754603065534)) (node (node (lf 12013854883) (lf 126455112319016) (lf 12013854883) (lf 12013854883)) (lf 46734143692867) (lf 1892579) (lf 3162407))) (node (node (node (lf 647185) (lf 3408225) (lf 647185) (lf 647185)) (lf 4094009387) (lf 120410416439491) (lf 130857723052202)) (node (node (lf 7822230220957885309060) (lf 1105925) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12148170915) (lf 1531270608053633044) (lf 132507192074417)) (node (node (lf 10805813403) (lf 10200743953) (lf 10805813403) (lf 10805813403)) (lf 4094124077) (lf 1024029) (lf 3350935)) (node (node (lf 125905424130211) (lf 109963645616186) (lf 125905424130211) (lf 125905424130211)) (lf 125907840344261) (lf 130307766132901) (lf 3178801)))) (node (node (node (node (lf 1597603) (lf 3277117) (lf 1597603) (lf 1597603)) (node (lf 6912598055) (lf 119860995244116) (lf 6912598055) (lf 6912598055)) (lf 127007083520195) (lf 1071984270166999238)) (node (node (lf 1319057) (lf 3309933) (lf 1319057) (lf 1319057)) (lf 3288719403) (lf 7449747535) (lf 132507057823917)) (node (node (lf 13745439023113) (lf 14630821978) (lf 13745439023113) (lf 13745439023113)) (lf 103916265447573) (lf 122609976533143) (lf 3080313)) (node (node (lf 12819095703) (lf 16107044881) (lf 12819095703) (lf 12819095703)) (lf 103915929829532) (lf 69825364418591) (lf 3293455))) (node (node (node (lf 1122439) (lf 3342663) (lf 1122439) (lf 1122439)) (node (lf 1333088032240467976) (lf 131956025983066) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 12101424440460528091144) (lf 136905372803301)) (node (node (lf 10403111059) (lf 3391859) (lf 10403111059) (lf 10403111059)) (lf 16040583343) (lf 5436465225) (lf 16175194287)) (node (node (lf 32437539397651) (lf 10200743943) (lf 32437539397651) (lf 32437539397651)) (lf 136901614182553) (lf 1117012018962530504) (lf 208915598770236)) (node (node (lf 2885984291) (lf 126454038577176) (lf 2885984291) (lf 2885984291)) (lf 4765294659) (lf 193520355377184) (lf 3490073))) (node (node (node (lf 368669) (lf 3490133) (lf 368669) (lf 368669)) (node (lf 1342104577880981547) (lf 16644014200) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 128106595131529) (lf 16040960227)) (node (node (lf 99516071190675) (lf 3416479) (lf 99516071190675) (lf 99516071190675)) (lf 1080961229026328720) (lf 5704933443) (lf 62129856946225)) (node (node (lf 981871590655615122) (lf 15301640199) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399583387) (lf 745557) (lf 17249059064)) (node (node (lf 1351717) (lf 139649252048936) (lf 1351717) (lf 1351717)) (lf 46734412161093) (lf 1859747) (lf 3326247))) (node (node (node (lf 1302673) (lf 3514795) (lf 1302673) (lf 1302673)) (lf 7315267629) (lf 981897982156300482) (lf 68727060930661)) (node (node (lf 2080579607) (lf 1187973) (lf 2080579607) (lf 2080579607)) (lf 837768498751226002) (lf 14497259668) (lf 132507057660081)) (node (node (lf 12684861589) (lf 12080021521) (lf 12684861589) (lf 12684861589)) (lf 33539064504349) (lf 1826911) (lf 3514795)) (node (node (lf 99517413531813) (lf 125356808634426) (lf 99517413531813) (lf 99517413531813)) (lf 8412634141899923931268) (lf 1062977070778040484) (lf 3375413))))) (node (node (node (node (node (lf 548883) (lf 3522869) (lf 548883) (lf 548883)) (node (lf 8412490009117514285188) (lf 139650460008506) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 47833655337027) (lf 61029808365607)) (node (node (lf 1695879) (lf 3424613) (lf 1695879) (lf 1695879)) (lf 11611234469) (lf 893005) (lf 68726792429645)) (node (node (lf 5838725143) (lf 12080021509) (lf 5838725143) (lf 5838725143)) (lf 1387141674136125476) (lf 52232641470487) (lf 8892402629997261095088)) (node (node (lf 6375612447) (lf 13422960712) (lf 6375612447) (lf 6375612447)) (lf 8389107765) (lf 6376054863) (lf 3227913))) (node (node (node (lf 303109) (lf 3473729) (lf 303109) (lf 303109)) (node (lf 127005338427555) (lf 14228095060) (lf 127005338427555) (lf 127005338427555)) (lf 127008023044291) (lf 1071983720075411622)) (node (node (lf 1812111379) (lf 3285391) (lf 1812111379) (lf 1812111379)) (lf 7449468967) (lf 14027448519) (lf 62129856897071)) (node (node (lf 1261025489527668744) (lf 16107044869) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 846776247694688404) (lf 122060220711062) (lf 141303956185305)) (node (node (lf 2214846489) (lf 1187964) (lf 2214846489) (lf 2214846489)) (lf 139650796044446) (lf 140202699612319) (lf 3178773))) (node (node (node (lf 40134926082057) (lf 3490121) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402149) (lf 131956697071716) (lf 128104447402149) (lf 128104447402149)) (lf 128106595147973) (lf 128108474212521)) (node (node (lf 29138736029715) (lf 3375481) (lf 29138736029715) (lf 29138736029715)) (lf 7583703087) (lf 7583965261) (lf 140203907735727)) (node (node (lf 10404368998033204142098) (lf 12080701492) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1531963) (lf 1794139) (lf 210015244632158)) (node (node (lf 6644129827) (lf 98967321215016) (lf 6644129827) (lf 6644129827)) (lf 13356277955) (lf 6913024067) (lf 3277083))) (node (node (node (lf 1679505) (lf 3473751) (lf 1679505) (lf 1679505)) (lf 11745452195) (lf 8560262142083443769480) (lf 15906463915)) (node (node (lf 99516339658901) (lf 3359103) (lf 99516339658901) (lf 99516339658901)) (lf 3557187603) (lf 6107586627) (lf 1657386792661942320)) (node (node (lf 237595) (lf 16107233392) (lf 237595) (lf 237595)) (lf 855787295844221098) (lf 6107602973) (lf 3195139)) (node (node (lf 55528357437477) (lf 119858847760436) (lf 55528357437477) (lf 55528357437477)) (lf 97926681115943859833552900) (lf 1603340847750594628) (lf 3506473)))) (node (node (node (node (lf 1335429) (lf 3473719) (lf 1335429) (lf 1335429)) (node (lf 2751782947) (lf 125357748158536) (lf 2751782947) (lf 2751782947)) (lf 56630687899719) (lf 1612349146651181094)) (node (node (lf 927837191354318982) (lf 3359079) (lf 927837191354318982) (lf 927837191354318982)) (lf 12685025453) (lf 14027432133) (lf 13429788191944442740780)) (node (node (lf 118208171548823) (lf 13422362629) (lf 118208171548823) (lf 118208171548823)) (lf 103916265447603) (lf 12617996332616565440534) (lf 811091)) (node (node (lf 10805829787) (lf 14362484822) (lf 10805829787) (lf 10805829787)) (lf 68723570810909) (lf 8523603999) (lf 3260685))) (node (node (node (lf 1351813) (lf 3490115) (lf 1351813) (lf 1351813)) (node (lf 1035923583015338118) (lf 126458199326806) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 8486466154191170060422) (lf 128108608659625)) (node (node (lf 3422740499) (lf 3408241) (lf 3422740499) (lf 3422740499)) (lf 12819243183) (lf 14966972619) (lf 69826438291503)) (node (node (lf 6789122479188201341064) (lf 1015813) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 20804157462) (lf 136903762043081) (lf 140754200363224)) (node (node (lf 270365) (lf 98966247473176) (lf 270365) (lf 270365)) (lf 175925887369248) (lf 1004422578034032798) (lf 3326229))) (node (node (node (lf 110512261243017) (lf 3342673) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123428) (lf 131956831289446) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 128107668906183) (lf 136904835670185)) (node (node (lf 46732801155093) (lf 3473785) (lf 46732801155093) (lf 46732801155093)) (lf 7583703081) (lf 132505178595529) (lf 17114718415)) (node (node (lf 120407060603027) (lf 13422878792) (lf 120407060603027) (lf 120407060603027)) (lf 1414163272302936090) (lf 122610245001371) (lf 141304358756543)) (node (node (lf 12013838499) (lf 117659019165736) (lf 12013838499) (lf 12013838499)) (lf 15235342531) (lf 1876195) (lf 3227941))) (node (node (node (lf 918828892453732484) (lf 3342685) (lf 918828892453732484) (lf 918828892453732484)) (lf 1417261) (lf 120410282221763) (lf 15235375275)) (node (node (lf 6641530511650192507012) (lf 3473791) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959840803) (lf 5704933397) (lf 132507192107217)) (node (node (lf 4093878293) (lf 1106044) (lf 4093878293) (lf 4093878293)) (lf 855786745484361882) (lf 1024085) (lf 3285391)) (node (node (lf 88255274378863047984037892) (lf 136351522422836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 125907840311491) (lf 128108474425541) (lf 3260715)))) (node (node (node (node (lf 1597575) (lf 3391803) (lf 1597575) (lf 1597575)) (node (lf 6912548903) (lf 13422788680) (lf 6912548903) (lf 6912548903)) (lf 98530627489893313900199942) (lf 128108608643271)) (node (node (lf 401425) (lf 3506535) (lf 401425) (lf 401425)) (lf 15906349229) (lf 1695823) (lf 15906676941)) (node (node (lf 963857191810515078) (lf 14362001413) (lf 963857191810515078) (lf 963857191810515078)) (lf 103915996995733) (lf 122610110881991) (lf 1859763)) (node (node (lf 10671579287) (lf 15302008932) (lf 10671579287) (lf 10671579287)) (lf 103916332548268) (lf 69825364451407) (lf 3211535))) (node (node (node (lf 188423) (lf 3342661) (lf 188423) (lf 188423)) (node (lf 26940786663433) (lf 139652339056726) (lf 26940786663433) (lf 26940786663433)) (lf 40136939708425) (lf 136904835915977)) (node (node (lf 10134659219) (lf 3506545) (lf 10134659219) (lf 10134659219)) (lf 16040452267) (lf 16040845519) (lf 16175194343)) (node (node (lf 7969822190145161576584) (lf 1187847) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973658265) (lf 119311307448473) (lf 1153058409375531192)) (node (node (lf 88521156264080) (lf 117657945423896) (lf 88521156264080) (lf 88521156264080)) (lf 21475229728) (lf 778321) (lf 3375385))) (node (node (node (lf 237585) (lf 3391829) (lf 237585) (lf 237585)) (node (lf 8560118009301034107016) (lf 136355548954736) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 114912455598217) (lf 9150634525732254580904)) (node (node (lf 83418980840616371454885892) (lf 3219847) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 132503030849705) (lf 1080978823225868432) (lf 9372026984762097385646)) (node (node (lf 120409073901723) (lf 14362402902) (lf 120409073901723) (lf 120409073901723)) (lf 105016045559963) (lf 122060489179290) (lf 140754602934462)) (node (node (lf 15235080355) (lf 131952670539816) (lf 15235080355) (lf 15235080355)) (lf 55530236715075) (lf 15504007363) (lf 3211559))) (node (node (node (lf 253959) (lf 3440993) (lf 253959) (lf 253959)) (lf 7315234859) (lf 13893198019) (lf 129757540335786)) (node (node (lf 1237015) (lf 1089543) (lf 1237015) (lf 1237015)) (lf 12148170899) (lf 119311307415701) (lf 141303419347177)) (node (node (lf 10537361557) (lf 10201735192) (lf 10537361557) (lf 10537361557)) (lf 4094124061) (lf 8389304397) (lf 3416479)) (node (node (lf 99517413499043) (lf 116560715481146) (lf 99517413499043) (lf 99517413499043)) (lf 125908377215173) (lf 128108474179749) (lf 3211569)))) (node (node (node (node (lf 873787397950718084) (lf 3350935) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88859811084653856798556166) (lf 125358553464916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 118211393167559) (lf 1071984270166999206)) (node (node (lf 1450129) (lf 3342701) (lf 1450129) (lf 1450129)) (lf 3288719399) (lf 6375989319) (lf 1080994217999302828)) (node (node (lf 18143619768329) (lf 15301640197) (lf 18143619768329) (lf 18143619768329)) (lf 103915996881045) (lf 122060287959238) (lf 3080313)) (node (node (lf 14966579351) (lf 16107315312) (lf 14966579351) (lf 14966579351)) (lf 140200551866543) (lf 122610245099727) (lf 3326223))) (node (node (node (lf 1237127) (lf 3375433) (lf 1237127) (lf 1237127)) (node (lf 1333091880732508168) (lf 136354072559706) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 1477220814650114056) (lf 132506789388489)) (node (node (lf 12013723795) (lf 3424627) (lf 12013723795) (lf 12013723795)) (lf 8781505959783715651750) (lf 62127843434569) (lf 140203907735783)) (node (node (lf 50031738724379) (lf 10201653272) (lf 50031738724379) (lf 50031738724379)) (lf 101716906541208) (lf 977398781112287384) (lf 2089087)) (node (node (lf 3422855203) (lf 131951596797976) (lf 3422855203) (lf 3422855203)) (lf 5570601027) (lf 1859683) (lf 3522841))) (node (node (node (lf 630829) (lf 3539285) (lf 630829) (lf 630829)) (node (lf 11745468587) (lf 139654620758136) (lf 11745468587) (lf 11745468587)) (lf 128107668971721) (lf 16040960203)) (node (node (lf 117108257235091) (lf 3441021) (lf 117108257235091) (lf 117108257235091)) (lf 1466419) (lf 5704933395) (lf 62129856716849)) (node (node (lf 1286173) (lf 15301927012) (lf 1286173) (lf 1286173)) (lf 105015911276715) (lf 745549) (lf 17249059056)) (node (node (lf 29139809902627) (lf 102266661453876) (lf 29139809902627) (lf 29139809902627)) (lf 55530505183301) (lf 1876069) (lf 3375401))) (node (node (node (lf 1433745) (lf 3539297) (lf 1433745) (lf 1433745)) (lf 4094009381) (lf 1679437) (lf 62129722662989)) (node (node (lf 47830836387863) (lf 10200743941) (lf 47830836387863) (lf 47830836387863)) (lf 1482805) (lf 118761551593620) (lf 141303419314385)) (node (node (lf 846764701413228692) (lf 12080783412) (lf 846764701413228692) (lf 846764701413228692)) (lf 68723570860085) (lf 6376087639) (lf 3547567)) (node (node (lf 125905692598437) (lf 126456320278586) (lf 125905692598437) (lf 125905692598437)) (lf 8412670170696942895236) (lf 1044961022799544484) (lf 3391797))))) (node (node (node (node (node (lf 548899) (lf 3359031) (lf 548899) (lf 548899)) (node (lf 8412526037914533249156) (lf 116561655005256) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 56629748359235) (lf 56631493189671)) (node (node (lf 1433759) (lf 3457381) (lf 1433759) (lf 1433759)) (lf 12684992683) (lf 14027432139) (lf 68726792429613)) (node (node (lf 84023517438318590189256710) (lf 12080685108) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1387141674136125460) (lf 47834326425623) (lf 9445818464107209818288)) (node (node (lf 2080595991) (lf 14227767313) (lf 2080595991) (lf 2080595991)) (lf 8389107757) (lf 8523604055) (lf 3178765))) (node (node (node (lf 565253) (lf 3506497) (lf 565253) (lf 565253)) (node (lf 783718705347707014) (lf 139652204838996) (lf 783718705347707014) (lf 783718705347707014)) (lf 127008023109831) (lf 132506789404901)) (node (node (lf 3422724115) (lf 3309935) (lf 3422724115) (lf 3422724115)) (lf 11142328842871013457958) (lf 14966989007) (lf 69826572574799)) (node (node (lf 101715094462613) (lf 16107217008) (lf 101715094462613) (lf 101715094462613)) (lf 846777897163456660) (lf 119311441764553) (lf 141303956185273)) (node (node (lf 2214846489) (lf 17046683665) (lf 2214846489) (lf 2214846489)) (lf 139650795946142) (lf 140202699579599) (lf 3195157))) (node (node (node (lf 79790579942186610048679940) (lf 3539273) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716168335497) (lf 136354743648356) (lf 101716168335497) (lf 101716168335497)) (lf 110514274869385) (lf 136905372803273)) (node (node (lf 46731190509587) (lf 3408249) (lf 46731190509587) (lf 46731190509587)) (lf 3288703017) (lf 7583965257) (lf 17114718439)) (node (node (lf 102815008792731) (lf 12482723847) (lf 102815008792731) (lf 102815008792731)) (lf 11584825526706189451290) (lf 6376087579) (lf 210015244632158)) (node (node (lf 87650737709102135901454371) (lf 102265856147496) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 13624713411) (lf 6913024035) (lf 3522851))) (node (node (node (lf 1417373) (lf 3490135) (lf 1417373) (lf 1417373)) (lf 12550791339) (lf 8560262142083443753096) (lf 16040878283)) (node (node (lf 117108525703317) (lf 3383707) (lf 117108525703317) (lf 117108525703317)) (lf 483379) (lf 6107586579) (lf 1657386792527724592)) (node (node (lf 2214830101) (lf 16643981319) (lf 2214830101) (lf 2214830101)) (lf 855787295844221082) (lf 8389353549) (lf 3219847)) (node (node (lf 55528894308389) (lf 125356405981236) (lf 55528894308389) (lf 55528894308389)) (lf 117111478853827) (lf 1603340847750594596) (lf 3522857)))) (node (node (node (node (lf 1597573) (lf 3506487) (lf 1597573) (lf 1597573)) (node (lf 56627600613411) (lf 126457259802696) (lf 56627600613411) (lf 56627600613411)) (lf 47834057990211) (lf 1612345298024710182)) (node (node (lf 1187857) (lf 3408231) (lf 1187857) (lf 1187857)) (lf 15906250925) (lf 15906513101) (lf 16175177957)) (node (node (lf 118208171532435) (lf 13422862408) (lf 118208171532435) (lf 118208171532435)) (lf 101716973740197) (lf 1540282755446358038) (lf 811059)) (node (node (lf 10805829783) (lf 14630469649) (lf 10805829783) (lf 10805829783)) (lf 95509714816837451367415836) (lf 52232909938767) (lf 3293453))) (node (node (node (lf 1613957) (lf 3178821) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 131955757547606) (lf 1384489) (lf 1384489)) (lf 8486466157489772093574) (lf 136905372803303)) (node (node (lf 5570224147) (lf 3441009) (lf 5570224147) (lf 5570224147)) (lf 16040468655) (lf 16040714443) (lf 13503521126143398363182)) (node (node (lf 7969714099905612644488) (lf 1089660) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 170427658059798) (lf 119311441666201) (lf 140754200363192)) (node (node (lf 270361) (lf 102264782405656) (lf 270361) (lf 270361)) (lf 21475328048) (lf 1144036915530088606) (lf 3162391))) (node (node (node (lf 6198790635083801870468) (lf 3277139) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560081976655523119240) (lf 136354877866086) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 119310502125705) (lf 9150666052579048063176)) (node (node (lf 46732801187861) (lf 3506553) (lf 46732801187861) (lf 46732801187861)) (lf 91882494582086001678942224) (lf 132505178579145) (lf 17114718383)) (node (node (lf 120409073885339) (lf 14227767303) (lf 120409073885339) (lf 120409073885339)) (lf 11584825526706189451290) (lf 14899962058) (lf 140203773386943)) (node (node (lf 15235063971) (lf 119858042454056) (lf 15235063971) (lf 15235063971)) (lf 1017924579749298371) (lf 15369789635) (lf 3309861))) (node (node (node (lf 253969) (lf 3318163) (lf 253969) (lf 253969)) (lf 3288703019) (lf 13758980291) (lf 130857723248842)) (node (node (lf 7822122132367603810436) (lf 3506559) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959840787) (lf 46734814781461) (lf 141303419363561)) (node (node (lf 237589) (lf 17046683655) (lf 237589) (lf 237589)) (lf 1548349) (lf 696349) (lf 3293443)) (node (node (lf 95119098552483) (lf 12080611380) (lf 95119098552483) (lf 95119098552483)) (lf 125908377182403) (lf 130307497681093) (lf 3309867)))) (node (node (node (node (lf 1335443) (lf 3440955) (lf 1335443) (lf 1335443)) (node (lf 56628003266595) (lf 139651399532616) (lf 56628003266595) (lf 56628003266595)) (lf 98531217821735768159698950) (lf 131407277777095)) (node (node (lf 663569) (lf 3539303) (lf 663569) (lf 663569)) (lf 8707709976289488486564) (lf 5436465223) (lf 15906676909)) (node (node (lf 1253401) (lf 14362386518) (lf 1253401) (lf 1253401)) (lf 99517816152213) (lf 122610110881943) (lf 1851570)) (node (node (lf 12819095707) (lf 15435874321) (lf 12819095707) (lf 12819095707)) (lf 103916332548252) (lf 69825364451359) (lf 3244303))) (node (node (node (lf 319495) (lf 3162439) (lf 319495) (lf 319495)) (node (lf 1333091880732508196) (lf 125358956118106) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 44535120437257) (lf 136904835915945)) (node (node (lf 10403094675) (lf 3539313) (lf 10403094675) (lf 10403094675)) (lf 12819226791) (lf 8781650092566125297862) (lf 17114734831)) (node (node (lf 7969822190145161560200) (lf 1105937) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614280873) (lf 136903762026649) (lf 1153058409375531192)) (node (node (lf 1335331) (lf 119856968712216) (lf 1335331) (lf 1335331)) (lf 175925887369248) (lf 778273) (lf 3424537))) (node (node (node (lf 368657) (lf 3424597) (lf 368657) (lf 368657)) (node (lf 1400875) (lf 16107143280) (lf 1400875) (lf 1400875)) (lf 128107668906181) (lf 9150666052579047833768)) (node (node (lf 83418980840616371656237060) (lf 3375485) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 132503030833321) (lf 5839167571) (lf 1974385)) (node (node (lf 120409073868947) (lf 14630469639) (lf 120409073868947) (lf 120409073868947)) (lf 103916399648939) (lf 14698496154) (lf 140203706269886)) (node (node (lf 12013887651) (lf 136350717116456) (lf 12013887651) (lf 12013887651)) (lf 55530505150531) (lf 15504007331) (lf 3227943))) (node (node (node (lf 385055) (lf 3473761) (lf 385055) (lf 385055)) (lf 3288703013) (lf 14698537163) (lf 130857051963562)) (node (node (lf 1677910035) (lf 1187845) (lf 1677910035) (lf 1677910035)) (lf 12550824099) (lf 14497259716) (lf 132507057856721)) (node (node (lf 12684861595) (lf 11274616849) (lf 12684861595) (lf 12684861595)) (lf 8389107771) (lf 8389304349) (lf 3449251)) (node (node (lf 125905692565667) (lf 117660227125306) (lf 125905692565667) (lf 125905692565667)) (lf 125908377247941) (lf 130307497435301) (lf 3244337)))) (node (node (node (node (lf 1089541) (lf 3375425) (lf 1089541) (lf 1089541)) (node (lf 96218610196643) (lf 126458065109076) (lf 96218610196643) (lf 96218610196643)) (lf 127007486189767) (lf 8781695141208057757862)) (node (node (lf 1712273) (lf 3162479) (lf 1712273) (lf 1712273)) (lf 7449485359) (lf 7449731143) (lf 1957999)) (node (node (lf 1261025489527685140) (lf 15301910628) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 846777897163571364) (lf 122060287959190) (lf 3080313)) (node (node (lf 14966841503) (lf 16643981329) (lf 14966841503) (lf 14966841503)) (lf 140200551866527) (lf 140202699612375) (lf 3358995))) (node (node (node (lf 1368199) (lf 3408201) (lf 1368199) (lf 1368199)) (node (lf 1333091880732491784) (lf 14630748250) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 1477224663142154248) (lf 132506789388457)) (node (node (lf 12013756563) (lf 3473779) (lf 12013756563) (lf 12013756563)) (lf 1450033) (lf 7583965263) (lf 132507192058063)) (node (node (lf 50029859659795) (lf 11274616839) (lf 50029859659795) (lf 50029859659795)) (lf 136351858458792) (lf 1117012018962530456) (lf 210015244632158)) (node (node (lf 6644080675) (lf 136349643374616) (lf 6644080675) (lf 6644080675)) (lf 6644342851) (lf 6913040483) (lf 3162395))) (node (node (node (lf 9887797121271134814212) (lf 3359063) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11611234467) (lf 17046683772) (lf 11611234467) (lf 11611234467)) (lf 7969930299079227113608) (lf 16040960171)) (node (node (lf 99516339626131) (lf 3473789) (lf 99516339626131) (lf 99516339626131)) (lf 434227) (lf 6107619411) (lf 62129722499121)) (node (node (lf 2214830107) (lf 15435874311) (lf 2214830107) (lf 2214830107)) (lf 105015911276699) (lf 1024091) (lf 17249009904)) (node (node (lf 55528088969251) (lf 109963242962996) (lf 55528088969251) (lf 55528088969251)) (lf 55531042054213) (lf 59930162520101) (lf 3408169))) (node (node (node (lf 1695889) (lf 3309923) (lf 1695889) (lf 1695889)) (lf 7315234853) (lf 663629) (lf 62129722662957)) (node (node (lf 5838675991) (lf 10201636888) (lf 5838675991) (lf 5838675991)) (lf 33538661834789) (lf 14295793812) (lf 141303419314353)) (node (node (lf 1302559) (lf 12482723857) (lf 1302559) (lf 1302559)) (lf 68723570860077) (lf 6376087631) (lf 3383707)) (node (node (lf 125906229469349) (lf 131953878499386) (lf 125906229469349) (lf 125906229469349)) (lf 8412670172895966150788) (lf 1062975421309026468) (lf 3424565))))))
set_option maxRecDepth 524288 in
private def p2470979 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x221e6038be30e4a1e7447e833901ea23dc479801f177a23943bf885311022db46048911124a03a444381330a02116c0294be38f3a23f419c892d0e6614dc5f14b81970208ea603c9150f3a23f46038bdc98170b3411f4bbb95a622025b2c6410c6a2eec5b24c098c5e18ec5ef4c078a62301607484fa910f190c31b891d12422f3435088870e821de44764bbb92422eec48e4c038c921d72600c40d0c152ffe2e6867097fb173438b4bfb81c6055c0604bf9870a24b25fbc02500462fd616f8b2e97e707fc31f8bf18b9a1a3c2fd4ba586ee0d2a5c7c49917492c56013802116291eee10a8b488f3b2e3c494802300421c7c467877b0f762f5a3b9c0790ee61e725c7c0ff171d2fbe3a38bed876a1b742dd4beb86fa0d2a5f4c4c70b752f9e38a867097bf24845e6891c964f009c0108b26971f24545ef8b8e973f1c442794b8d907e1f7c013802500422e3411d8b9e97b316e42204b8f81ea24545ec802300422e3c3bc87b917ad2e3e39685210806009c01087e3108610f44868b8f16c92f961e2842a97c715b44884be18abe24625ecc91517b22f7e2948bdd922215b44964bd9804e008c0108bd912621d644968925035e04943db87b90eee1de44118843076a0ec41668385120224145c48b1512192f6648a80f517b12f6e2bd85ba97b3008c01081af024a1ed43bf88e516ae147a5ebc1af02492eee5dd8bcc97ab055c1b64bd38d3201b23f3c77d0fcd2f463478704979f1aac39f47e191961f825e6c027004a2c125e5c3f50bf12f2653587fe978f1a845e2c5bf0c152f0e2df860e97832db44884bbf8b7e1a843064bbd8b0e1d0a5ddcb9d0fbd2ee62d38bb78da21d425dac4210c352ece58b887097630adc0464baf8c5e1cb25d6cba310412eae3dd8ba98ef6233c38f4ba78b1616ec5d2c49b0e7d2e7e48084410c922e7a5b2c025004219345b24ba391b61ff25d0cb310e7d2e360138021171a11045cfc4c712492e3e2968b8e973b236c4414b9b90f61eea5cccb910e392e5e40388e7103d2e3e3968ad9171d2e563bb88c88f7f234c3df4b9386de0ec25c8c8c91196208a5c6c62f0c922e344904b8f924219345c6c21512012e2e10a8920971319345924b87833e0e9a5c2c74309421d025c1c2f106cd1e5603c81450f2a1f0646a87c0970300940108215047e2484166862f12492dfe33d8ace96fb2dcc3fd4b7b8b0e2de638f8b1996321d0a5bbc50b093e1cfa5bac6a70e7d2dce3bf88e50e852db6013802316d92dc60ff86450bf52dbe4668aab0c192db626b84f296d71de43f14b698b3a2d9e23b855896cb08ec4804b638efe239439f4b618d7a1d4a5afc8db11b12d76294873296b714a43984add804e008c56e4b598c521cca5abc57b0e852d1e403877f168d2d56296872c96a7009401182df06120cac5a8ca810ff52d3e2cf8552969b16043a14b4b8af6147a5a4c02500422bce579823a96032c043f14b478fba08ea5a2c5a10a492d0e1958b4195f6201a59fc69f0c392cf63f6830496770dc41a448058efa201259ccb3510a92cde3bf88e50e812cd63ba8b33918e1c7a598cb190e3d2cbe39088c711b61ff41844b2d8ef6216a595c4030a412ca646d8854964f131c35084410e822c5c41e4b25866e1cca591c5e916432a7c4004b1f8d422c763918b1b8e822c664628b1791ce239258ac4c708812c4e56988c49623009c0128b0f8bd22c3655987209617232446588ae9613167c292476d8eda0512583c40b0c152c162df85e89607210c580c8b311992bfe3b187e904b11f5e46187d695fb0d24409c77f10252bee3bf8af9918a1c8257bc02500460c2257ac42115b52bce57587e295e30fd42334aef8c521cb2576c6a70e8121163bd884495d71de456fc8cd0e412ac6013802500462b7c21088c715b61dd44888855110613cc38685e915612ba6299872c95cf218c46588ea95cb108431048398f2e230c41c4adf95b22b7a571c40d08792b8626f858f0826142a56fc72112512b7626c84f295b7149c2904ab1923a172c31586208fdb1c8455887fc8edb1f143b687ed04b12b66210852d0a412b5e170837d06092b5616f82150612183c3fd8ad391ce2232568c3df0bd12b3e2df85e6959b14a428f411985be2394475877f0eee1fec40f880b060e0ec408c832c959717f42fd84910d3601b2564c5fd0bf612441fc4abf89662afa563c6d309660232562c2690ced2b0e11086370c412b0635a8676957f0aec0464abd8eb21d4255dc5d700392ae62458556956f183411b8ab5911a239c3ee435986b2154a559c8831563236c4634aaf820a040c5384aad901a2aae459889295530c14553c1db0bfd2a961cf85a90ead2a8e06183089543055c2a94a9f8ef2221a54ec0ff06592a6e10a832a95331dd43fe8306952f174c38b4a958bfe17e43218202950f00240f48a86952719c433b8295091601b2548c2b703b12a3e3ca878980be1d9e3b38788951b1d8c06487618ec20022545c5d908f219d2544c009150f017c3b088d30f0d2a161958a83918a2a06473880694ff22343054a7d88ee29ee2d1854e94f319ec53bc3850e7529d6210851c94e711cc1e74a718432086c537c00900f21d9446a879494db1e5403c4a6b8eee2372534c7130e3a22e447388c494cf0f241e3866e94cb03a427e4a6383fe17f2530c02b016e05d40ac807b00d9) (q (ReplayFast.packedGroup 6 0x31c607f850e98df0b7c1834ba99752219a3bfc0ff0efe217c2874c6798ce0c1a636c2cd0dc531ae34f860a98d32d441964c6797161fea632c57b0d3e1d42631c3370e5d31860d385ba98bf2c342f34829835e2fa23bec77d105131762c3873e98b706bc08f4c5985ce0cb2535ca6b1109315e26386e098ab131c3734c53881a183a628c32b189f08c41d74c4d87ba1792625c3d5080a10f2624c4e10ec1311e1e884fe988b08543074c438ade310626d84dd151130fe541832c987b0bcc17a801c9877048c403c80711ce1ed261cc52d0a5226141ef8988986f06ac065811e8ecb23543b24c35835e0eda547ca8f00f130ce07f8510986309f413b83b6985f03fc1974a7f881a131c37088ab11ce29fa616c2df0659309e0d483b4984b0cdc12a4c2189ae263260fc0cb060d30761b883b09833093c34f820b0c19305e17083710609304e31c861a8f0f1e1c02f476387be17923b0c7630ec1303e206850a969303341834b3780f21abc3cd886f114d21264698848872f0f1c24483fe872b0e5c033839496232cdc46b4aeb817a0442571c48f091a17e256ec6c11193089430e4883884e307a42ac01b084a186c31086c1044d210e2e585fc8ffb011409247e3946a14a451347bb8a3e11242924779883e186a3bbcc0f0ff91dd63ce88fd003e23cc47b8aeb0f76014c07a877b1202243442a8915184224445fb890501d21dd409681a3004a008439088cd0ef21f8c11f82cd124a009c421843d08062b8c490823b041623243bb8823118a1dfc4728c13076218941b7871506411dd63bd8b1115d624043dd890d10aa24545fb8905004a008439088cd0ef21f8c11f82cd124a009c421843d0806110425c8ae312420afc11d820b118e1dd444188c50efe23943ce88fd1826188c3838b49186121563bd87bb121a1e7447e80f5004e008439188c5118e23343bf87750ef2239442a8843087a100c608891115ba246460b8524982314ac29047bb8ef61eec6124ab18c6218723ddc77b15d624043ce88fd004a00843dd89151842244429a80e90e42231446388cd0efe1dd43bc88e511061f8c11d823f042a0b3449089250c62304c60847bb8ef62bac48080f5004a008439087bb119a24843bc8ab10fc6082c11d47bb8ef62bac3dd890097bb08545794aeb8ef630943ce88fd066a2f7448a8c19121a2c443bd8c21122203a46108911004e0094010871f15d6231446388cd12421dfc3ba877911ca220c4218b15124a18cc60e891d0bd6110433c84b918261c0260ec8f3003e172c0ff83230bfa0bd417983ef00392f763ce88fd17ba30643bd80f5184d306660c8c1d120930663bd879d11fa306448a8c2f0a6a30b2618c6790bd62472617c77b183224543ce88fd066a013407a813301d230b6610891098331e7447e80f50a5e14843ce88fd01ea013419a852f026603a4488877b01b62cd4210892110aa220c60c8bcd010e247432288f711e6007c20e8419011a00740f8821f04a1309e613852096732ce42794c27921a100c6134c2b972a1c6a613c0270042309a614c8b310852bae5758ae2984f10f4575caeb10852c463bd8b11184b2fdc4824c1f8d7e186a60ecbf70ef5305633c85f8969300940108335120208fc11d82cd042a249431389209623307c3bd879d11fa009c0108c150e46231c46687750ef221544218c1d16da244429a890d15c610f458a89210806249431386ef0c6624744808b11169216f4611c20b0c49307660e8c1498432ce45b64c1f982a1dec3ce88fd183a1c7c46288c7119a1dfc3ba8779100e239442a884316da244429a890d162a24945718921152e0b7438a8bbd12621af430e820b06552b8e013802115c530763ce88fd122a2f762958bdc98370a7c1da4c1991ee23cc56e89190a42147c2d084b1011930563bd879d11fa1c7c46288c70efe1dd44728855182a2db46028910982b03d448a8c1512222b7448c851f182f167c2bd8743126130563ce8c0511f9304e34f86bd0e8224c2608c027004a2f0448e85e916922f862de820b0c392f061fa84fc97030ce43984b6586721cba5a9c5d30c35221e58b88d690b714c4399477b92522d4c3ce88fd110e24145f0891516ca0094011833b12020b7c18487fd10061dd43bd87df10b62e04396853717812fe635b8abc97c31e7447e85310e621e7447e8531110e241401280230676240416f83090ffa1dd43ef872d170300940108b8096a724a45f0879d11fa2d4c29b8bdc96a72d4c4438905004a008c16f83090ff61ff43ff877f0eea1ddc472882111ba2ef4498875917f224b44928733120229e4321891c981f236c3ef4b53910e24143ce88fd004a008c19d872712020b7c18487fb0ffa1dfc3ba88b911ca20845fc89310e8614145a987410e26082c10a869f0b7a18744904bf98eb224941668bf9075d2f864948be112293036590830a97c31e7447e8531110e241407a802500460b7c18487fb0efe239428f857b0e8624c42cf8be1125930262c38c07977a2f8e573850a971b232c4314b8b91ce217a443cc070f3a23f419c888716cb1cbc39885370a7224444868b6d10aa1dd45c64887980e2f8c392888712621d64492879d11fa0ce407a88f711e60094010801f18122404166823f0fbe1dd442a8b6d122203a409980530c6a2e2c5b24c098c8618dc5c4891d124224345e68b9d1719) (ReplayFast.packedGroup 6 0xfc1134115807a04521fcc02f07f103ce01580f285b7027416d41b1813606c2114c03f045108b601f822c87ff00bc1ff43fb805e0fea200c02f080108260168208840b00b41024207805a081a101c02d0405371e0158dc6872f00bc1cb4e198e1e0ba40f585e69c2f0a0c16d4e15835e0ec2709c06b0735384623b854e9c1f23ac5de4e0d8b3a153a705ccbd0e81382623b866e89531c0c254870a9c0f11dc2e986c90cdd381623b84b697672ecc2dd48d991b21c7a701c24308c1380610584030c4137fe33285569bfb0c143ffc8cb0ffd37ee2c38dd89bf31a5433784890bf1236646c88c69bef06641b34df58d221a4c0364df384c20d923c9c79300f137c62068d8e9bdf09fc18243e5887e11041dd83e49bdb0a941954deb8b1a1d0a6f4c5d30c49379e065838d060d37960b783068f1f017c437878e9bc7137c2854de1985622ba6efcc550cf217fa6eec55f1435224644888cb11d631726edc3d1087132fe2638cbf18b9223644688e71156315a6ecc2df01fe0cbc64185129baf2d7c43048419196210421f4d8b9b161b826eac6430e653496692832e8feb16fc50e47658eca00223b3c05f0ece1fd25f3cbe706c920ce46188329ba710845a94dd1853a0caa6e7c6a118b9373606183069b971c44638483191aa20c26e4c64d0e5d1cd632685390e69371e05b817501e137160e582089b8701340964dc183a607441b24dbf8d3e100c30d4dbd997a1b8a6ddc5b90dcd36e60268539026936de5738c709b6b221c39d48d991b6236439d4db38a721cca6d8c6c70ead36be2c38ba09b5b08642e3860c9b57193429687349b5309a41b24da7883214826d2c4190a39368e2cf87569b430afc6cfc20b049536763da81229b1f363c3054d9b8c861cba6ccc67b0e75365e33d8d8c9b2b1b8465dccbb1119364e3268c9a91671934399489391661a7c44986109b23137c50d4d8f8e1a14426c6c6e31b171cec6c4cb5f1159361e1b6836502ee2a4a5e9c6790dcd1a6e34d8bd2906f234c41b4d858bce17ac2e083e29b07232c448860c9b030b9c1a543a58336067c56643a3874a021c1d14d7f881a1c6c63985129afb166c3a14d7b997e1d026bcc6111a27344c4484d778852129425987049aeb125c2854b138e3a2c4c3074d7386460c7c0bd80ee95932b2401785fc9ae3123c2684d6f8eb21adc3a94d6d85ce0caa6b5c2dd0e2d35a63248c62917722ec3894d6783e617ea6b2c1970aa52ec601f8bb09ac71b141ce87529ac30b5436287088c0318ec3004d5f8ab628e26aec2fd0679356e29484fa9aab079c6aa8ca89ab325a40464d57833614923c9c8d30f25355659083049aa728f42998a0a9777182c5dd85e499031c4c640850a9aa300ac01784fe9a9f1d7c3a8489f91a6227a6a6c67f05961b9a6a5c2e10609352633f85e69a8f1d643964d458c8e3432472c8e711ca2ef26a1c2cd0dcd335e04f80990806103466b4d418b7e333a69fc2150c2134f6347870a910b232c1e888850bc930f647d8939187934ee62e89a897a3027c04e86b517a12bc62998af090af232c42b4d3986c61c5a69bc8cb11091ede46587b69a4f349c4764ad583ce2b5269ac33d0e6534ce33685589a632374697c8cb108129d62938a749a5b34043834d2b91ba34a6405832c902320ac4084d279556182a692c0f50a49348e18787169a4319b41b64d1f80f6018468ec0bf02b12c0e58184389a371b1c3a84d198b7e19ec3b14d178d3e19c268ac8fb127230f438b4d13919623ac3a04d118a16182c687caab10c9343604f8099127201fc232846707ce10c257dcafb1119342e2c08b7898ff192463f4d09978e341e64787429a0b027c04e86790d6a1c12644c69f1911340e110861c9a031a7c3a04cff85e22ff267ec6290c392bc6320809f01322bc2458c8b3116131fe63f860c99f71034263843899f30bc438b4cf785ea1c5a67ac63d179533ce31d870a99e3172c0ff862d0bf933be2068bc499db1a842068ceb97c61cfa674c0ff18e2320c1964ce78e1e0caa672c32d155e0caa3cbc79700f1338e206851099c3189c2fc4cdf8d3e2e82431c8751196218c638485f91ce217c66ec4df0afa31c266dc69f0e0d21e643d887899b301ec49c80e901c6044266bc45f1309335635b875699a703d41964cd188f22a2c1b18558999f19ec2f24cb78136026419c8537196d333633c85fa99972e2c4384cc98c9625e2663c6790d6e1c1a59acb3511b133162df8c44998701ec49c8127016a0442660c8e3100a0c1265fc6e1197b239465dc8e7115532e636a866e996f03a409b4cb58d422e82659c63712f12b162ed8ac499630b7c1824c6b880631aa655c0c3195532be0718324995b0cfc074834299570f4427e4ca983ce2b3a653c66906d932962988b80994718bc3844ca184621b8a64fc6290da920e633c85e4882b105441c8078993b027c04c84210c6a14b42324c9b8a5a1cca64cc0cd0611325e10a860c992b1d0c649c32b192323ac405c8cb1015323e4758c8d91962242645c1e7060a2c845684c898d422664643c5d30cdd321603188fb039a080a641c86710f6203a640c86111b622ea63fc21512f131f604f809900fe24e403288fb08620ffc2304abb927223ec2ea8aba98f71dfc38f4c7983ce2c1263bc6290c7626644ce821518eb0b3411e4c73971623123bfc77f1189))) (q (q (ReplayFast.packedGroup 6 0x34c3d487c29d4312cc2144e9f8b9618a430d4e9d9c9a296c74dcb7914bd3a661668c549d2f1c7c51e4e959c2a0c1c1a583491a960ebc09e81430376078c1608e9381a62bfc3d24e9181ce1402747c5cb0bf139967268e6513a2279c5258c5185c21d0c47588f10ffe202c3be837118a2352a746c2c30dc939967328e709d171fb44814e659c9a399451a89cd16fa278a732ce651482273c5be89e48ed7034c3b587aa9d1318bc3974dbb859a36ec1d94e878ed21fac12c4e659cca27ba742c8eb1d070b9c3d14e8182862a22732c4df05c23a044ed8e65127e240417084eb0b82170c1b88bbd11d623a447887ff102a1df41a58e15027a050c3b087a501a60c1a740cb7d14bd39fe24287869cfb131c21f4e7b8c6a1cb273cc097012616ea73bc2df103139d6515857d146d26464c880150022004c4154e73859a236a738ca251cdf156c51f4e6d85ce2062735c2e1103139a62ad8a289ccf1ecc3cb4e658e86398e40c88e89cc30b843898805120520ee004883a9cbf23a43a14e5d8b7e206272dc9e50afa278a72cc9f50ab627e272bca271cab156c5204b7d96fa240a729c7c114d939464f0855b13c9240e1b889029c9b3934727c5810b0e28a2726ca350afa2902725c25d0ce539262af8a3c9c8f129c25884649c8b0ddc1d74e4384d2361a720c4c5097e2a3a228c45108ae1c1271fc0ff0a2538f62af8a409c771a6c03683f70bfd38e615a82b903b138de11286249c6b09a46fa86709c6737d43374e31811612b4717c677051209aa716c6310c3538ae020803d0a4138a60ce81129c4f26f46a189aa9c4b12c42174e2383320562710c4c7008a10fa662ca4b13b633145294e1f896a1b5470ec0870b65386e2ed85af85e61c5a2d5c5af011216aa70cc085010216ca70bc6ef0dea19ba6b8c5d90e2d2f962ea861a80a7026402949718b9a0fbc23c84ff0cde0a242ab869514c125b62af8a3692d303fc4db49658abe28a24b0c01b03ae11ec33b495d8bb2176c00e495991a61cec1be89558abe27924a8c2830ce125361e383eb125d247e00b82f5123d252630e8625089a19624a2c37d0cf6248c4a0cbc90e7524f603481589273010401f8624926f16fc10a88190c1e141e283832e925f19bc144869c925719c4493c5ff11cf072c473492383ce2b5a48fc0e312370c8c19082910409245e23c8471121f0fec27b490b8a66241e31a873292070b8447fc1e7060923ee2e683ef11f311e41e748f58a6623ce3208732851319bc144867691cf0a1410148db85ce085419588d5972e0eba469c55f13f1232e10a823d18e20122461c1e5159d230616f8e1890ab175442a401d924e007245fc917118522f648988c0917724bc45f48b9925622f2452c933117521fe48788b890f7241c452486f91fe21fa433c92310f5214648f886e909f240c433482d92162142415c91b109d207647d882c807723e44154029805200ea018c8f50061007e00f881c805b00b46b8408d85522f92029c02900a5013e014804e80a300a4028404981220122023c091008d012e048804a809300cc02440478066011a025c0330095005600a808c8027004c04640118022023200ec9650039230e4aa801c9183254400e48bf92da007245ec969003922ee4b8801c9173253400e48a5928a007243fc93d003921ee4b0801c90df257400e486792820072428c9490039213e4ac801c905b24e400e482b926e0072041c08300390206040801c8083010400e403f807e007201dc03b003900c6018801c903b23cc00e4085810a007201ec03d0039017e40e805e8013207400447d1903a1f423edc81d0fb51eb640e87ac80f321bc03c476f90de1dba3c6c8a50f191dc645287708ed722943b5476991861da23e6c8c30f991ece46187b28f53230c3d4478591861e123e5c8d50f951e9e46a87a68fd3234c3f447d391a61f4a3d7c8d30f5d1e8e46587a28167232c059481991b622ea40ac8db10291e8647387a08f23239c3c842a790560a9a0e3c82b038d1e6641587988fe320ac40c47bd90561ef21e1c87b07851f1e43d88668e27230438947a3917a1c4a3d0c8b90e251e7e45f87128b9321fc2e444e9909e13a23cdc85109d10f0e41683c2854f1fc415341c78f8e071a059c7a101651e663d180b28f231e7c05940798f3601e23c6c79900f1017e3c8805e8f171e2c02f47718f1a017a004c77100111dbe3b780088ed71dac00447698ed200225ddc5bf1775215600a8854955f00d45574a71806e29c26bbc0411aed2c4e2df8b129bf317346fc4d458a66351239ac33b0e6936e619d8db895bb175c56e4ac780822b1a083c035020d2b062e98ac0859f025416740d38046034a06ac02301a907ae01281ea83db00940f6421d806e087220bc039082d0f8e01383e29587175c561404980420122023c021008d035e01180d68993025c264404b8042012a068c02301a137163208c9a9ae30a146e24be5813a385a5e8c09f1ae12bae3138bd089ab01045f24431807a2baa217c041086110a60208428885b0104216442b808210ba1fec041085500be01783fc80a700ec02944d3813e1352268c09f09a103b604f84d2805700ac07640ef805603ba078c02b01e10b6604e82d88367026c0d9404f8076013a0dac09b0369014601d8050957f010455f4111807a0442089c03d022508ae01f822a844f) (ReplayFast.packedGroup 6 0x356a7b8c5290a6e26d23cec02300421e740904f6f85c20df44cf89871e16264c04880970e3e231c4668ba318520c1c06184ff07a20fd47b6c44113053dae1fa84f69ed3352c7608f6783ba2a227b2c4e30156143a7b1c3ef09ed3d861708ec1060e1dc40528f5f8f8a05127aec003000e13a27adc56d02352bf6760827515fa1fea645c5bf19152dde2cc8b769eb3127c2854be38b322f8c5e7411b823627ba7abc9eb0d4227a27aac63117693c962df8ad096fb03d462c47fd81460cb22e4c5c30b821d921bcc5871e3d046e5be811b13b2297c79283791381136e26d84dd0ec90de606682e10b92296c1bc830710062e6c3fd8b17177a1d0c519857b0b6e1ff408f8a1501ea3d46296851e97e3200c5cd88011852033402283df17b21ff21bcc0cd06f60de45f88a331d57161c26b8db79b6e2ef25f8c1e714923aac0ed892d134625ac27582e10e5a14b47a88bf10e8223ac42b87a309e616f41e885fc97e31a7c7a98a510d422fc452b4f538b963a7c2128ac89ea315ac6204eab8c7618a452b8a510d420854755874086f3033417083090ff62c5c5408379125a268c4b587430e8216342c58ded1e65172606689a312d60b8438f88c7174617241844f4783a209aa3e1c769030e1f0c0a24f2593b20b842a28f4714b60dc47a7890314923d445198bbd11d623a447888150efa3c747924f518a621cb431d862914ae39cc5284f4f8ff62e8c58b8bbd14663d362988f4b901223a41968743169703d45a54f498fbe08da7a3c9a312d61c7c4638ba30b92305a107c0cf01921e1c3c587610f0a083c024823a9e8b0dc47914f298a723ca27a1c4d714693d060a2834a9e7f14bc21085209e7b024404a823e9e770d2c09c85529e730a7c15282369e6f0a8c54745c98e3e231458b87430b1616343a088c717463b7c40a8b2903c607740f3802505c215ac7798c410f1e29b440c86ad054617241df8349060613ca79ac3bf10313cce7798a6c9e632e5440b4e67865a37b473381069e5f0f442ff4f2d87be17aa795c52d1cf53ca6320872c9e4f14e473d4f258ffe3b7c1708371075e352c183834b06920b0416381dd01921db2791c0cd1c2a3c865d683069e33176c12f86709dc71d0c478877d11d2205447587ff06e224044bb85451a963c7478c8ee29e3f135c2874f1d86e23c6e0d483b09e330de4170827106913c5e07f89aa9dc723ac3ff8edf11d22054170837106960c1c05281450f8a15ac3b84edf85c20dec764c0cf060d394e478877d11d2205447587ff05c20dc41a58349060e0ebc05281450536394a08dcedf0236297a453c015002200fa08dcec913b2296c45385870b1616342bd871f118e2e8c76088c515022334614881505c23b8c08d837b060e05841a5411b8d3e28cc5d189d9125a268c4b58a251e320c24196832b1bda028c105821514da29443d387890b9629d431280d3142a100c08d8f169e331a7c4ec892d134625ac1958ded041608541198a6d14a21e242e58a750c4a28542018f17898210fa771cb1d14b5229e2c38a330b1616342bd89d914b61c7c4638ba31d8223145408b9d125a268c4b582e114923c2c1bd8b1b0d3e3b8c52885d3065a0cac6f680f5041601e428f8949114e1b5c3574ec38bfa17e40e48ec29e1f172c3478f0e9e2b173434b85fe9e2701142204f118b963c3e31385fa9e1b19f426286e09dc7079c2df8ca90d5a3b8a0afc2e106e2057a785c1e70fda352a784cb9d1e0f079c2f54f038a8a3a9276fcb7d0a8a28944ec8a5f1e0215ec2c38a331db22b3407a8f031dbe292431d86291e0b295c7768a509dbf0b8476f4f0385c234a44754f019d4a1d0a77fca570d422942752c8f10efa23a440a88eb0ffe0b841b88ea48f2b0a8c3ca415f860e0d2c1d78e15076202940af82c101a61ea43cb4efd814a3a8a77dcef506953be62e38a6e9def1ad430d4ef58fe223c25becb7d1ce13bce2b7856b0f113b061708ec09de30c2438684ef0bd13bbe298872d0c5218ec51c8a3b1ddb1a843a04c4183ba078c6204eeb98521ee2774cb5112053b9e2638eb89dcb136c26e87609db7156c4e74eb18af63a2e07a8acc96fb2df44f74e6589ce1da25beca5f1d62399476d8b7d1d16342c51b4ee38bd229b424187889dc31a2c02f889c96fb2df451b858118a12df65be82e10af6160451e8acd01ea3b7e63489029dbb0eec20b4edb85c2297c75884eb13a2273c2c083710e8623ac47488f10ffe202c40a877d06960d2470a813d02860dc417083af1a960c1c13b8dd103c23a4a76cc5290e593b5e4cb895f151d3b560f38caa9da706bc0914cab973a2e8c2f48cab06113ac67588ed194be160451f4ecf89ca2062766c213041e29ba758ceb114bd3b2e29584f69d633ac4764cb7914b53b1e53a8af5176a12d40ce85b09d8b17f42fc8ec38526080a571cae309a13b061bc8ebf83c60c12758ce650a521cb43148a3f13b2297c52885811d613af61668c349d77131c47688b11d730b343724e659cca39c2734ce6914313ade1e881db10853abe1138e9d803607245644e659cca393474e8a3f1466297c26f8eaf0e8623ac5c68c710e5a14dc4e04eb582322ef2759c77d11e13ac63a182151d553abe31d86290c82295c5288ead99da2852755cc911ad93aa631d85fa9d4f0b341d74ea5860e0d2c70a83b102be02940c08ea3828a)) (q (ReplayFast.packedGroup 6 0x57c1a28c510af616042c389cf139a14a4566855309f6065405d8fbd01ce0562628c4eb02be1d0c47588e911e21ffc3be8fc918a2273c1708371102a0d2c0a1813d069232546a58307054207041388e9298a313ac781415f9faa0b840af896b134628941b88f45138231442c0858d0b16161c5198f4f0a623b7c72987411e9620543ca4fe384162efa7f0c4d70a153f7e2ad8a3a920f14e44834e95841635b20afc2e109d6057c51f858106e21d0c47588e911e21ffc40a877d1d293f761b88ea69fb723c47c2c77d1f91307e0d38a8e82bf3f5427585451d4a268c4b584eb05c21d0c5de8b850af616345198529159a03d460f89c1065a3d2c7a78a81102a207c0af4c1f8e8616345c28741134625ac2a282e106e23f247dd882310421ffc40a8c1f060e3e141a44fd98a663daa7ebcd5b1f7a154a7e0cfc10a9d3f563ad811a9fa71a3c2fc4fd18f52034a7e7c8e70ce93f3647385fa9f973e341a54fc986e238527e3c4c71f8b05ac2dd4fc38bb61c5a7e0c1990aad3efe23f85ba9f7b05d405b802a9f770b841b88e1506963ee640a88209dbb011421f8edd08813ede170855302723ed61b8834a9cfb00e40198e7d12953ece10a8fb18e3a2a0c6b6437b85c20dea6f2c62b17691e56170830706960d2406481890f290dee1bd8de49f5f12143c44fad93063eae201843e983f0b841bd8c1e9e8b0b847a24eeb88760d225d2c2350c212556023843e8877095c338411b823610ec4aa843b0236151477588eb11d2202c5af881517493ea612c8350974b0b9c5d28fa786fe1cec13a8348974b15cc2b8897b120a1e1c3df82e7065a3e345d24f879f1a3602746c6a91d193bae21d811b13e215b44f08f870e8615ec2c385b70b6a278c2948acd1db2356c28e873109ee03d40618403024e0f4422289ad13be047c77584389f471a1c4614f8788763e1c4758b950e3627b27c3c43b13da046c4f8856d13c23e1c7d187429f4b03840be4fa3938a1c7c4668b6b118e20545af854512f6250c482857b0b1a162c2c389e30ae215cc3a08fa314da1f043c4837f0e7609d41a6c349069a0bbc0a24fa3853e1ab415289e9047a29d402289de9f1f14d47b54f87935a27b42b689e10e8615ec2c389e30a560b9c38f88c515020cb407a851e968708545a14f83890e13427bfc3771c2925664be8011002a004c43d443b823610ec71e843b023625642af89ce9ddf172c5e549598876046c2b9855f1232255c4c78f7f0e3e28f44ac87fb100a2c5c4718f830e8525662af898f12ae24642b982e106fa0d146a58ec11246077451b8eef136e3e1c3a188e916be20544ac834b069212147c74eef8abe3e8c46b8b17177a3bbc5144fa38abe263c4ab89190ae63e0c6284f5b8abe3cde2b68a1a88773d6c79b89db134e24c42a282e102360df42b9843b0ff62014540881311c60d2c1a4873b04ea15c43b887c5065a3e360c380ab028910ee51387ed14ba0df41708307018615cc4d3896f126215c46ad84fb09fe28d429b853307a2270c50b80c5008a3da4270840508763b043c787ef1a960774170834b06923e347b047ed8fda0df4170830701863b045138f0b149615cc4d389310ae230ac27f878b102e0fd43d4834b0e3e285c7b080a5119e061c0c080d3173601140914fa187a211027cfc40d1a7d3e7625d8409087d3e6e25d84388877205c6978b8d087616d42854f998ffe205a7cbc16f1edf1fb41834f379eb6151408d8f6f1e6e272a7cac5370e613e4e009884e9e6f24044bb82e106fa15cc79b874311d623a43ff88151a960c1c1a5834904e206ec05285710f1e1dc43f787c51f1a051279bc573127e25dc170837d0b1a162c79b88dd11ae1ffc4098b17060e0d2c1a48741014a1e5279bc587139a162c2c6857b0ae624fc480897705c20df439d85710b6a3cdc38f89d70a52356c76c84f70a3a030c1e88403088a0c1c4e48f91900230a421c4f3785c2231c4628ba3102a2c5c6a583490e8209fc79b4f81802622e27b7cf810a8a0b841be85731ede3e4457e4c698c523b6257ec57305c20df439d857115fa31a43a188eb11d223bc3ff881510f22bdc6a5834b0692077473c8f8f8f1e3e4a634c71905c20df42c38c691f1e262c2948d5b1e96030c54c4c698ef631a457b4f8f8b1a0df439d8afd0ae215cc1708f830ee2000401a87c5065a05144048f8b902a0d2a7b7c54505c20df47c8854505c20df439d857115fa3dbc7c58f8e9f273d843f78f8c9f173e2c5fb89289f23237446b87ff10262c5c6a58ec1060e0d2c1a487410e86077405282a30b1a1db27c7c74311d623a43ff881515ee352c1a583490f0e07747b087e91f1b01dc12c4f8b9efe3e0c7c4c71f12cd3e067c08f4d8ae6261c488854505c20df47a6874311d623a43ff880b102a0cb41a581870ae23d827a6c94f130e24442a282e10b0e3e0c7c38a1916be3d344d94f878b161634170837d1f06237446b87ff10262c5c183834b06921d047c2c0c50f293e0e2c5858d05c20df439d857115fa1e243c78a6d11363e0c3a088eb11d21ffc40a8f6106953e0e170837d05461aa41a48689102e1ffc4914afd85c22bf27c0c98712221514511871f1eff0b841be88c7118a2e8c40a8b170ae60d2c3a185710b1a3d827bec1bb04e209627bdca6b0e753de605184e30a1d3dde2e685fe9eeb12ec2dd4f738186) (ReplayFast.packedGroup 6 0x42ee540832ca17307a41c08304a16f37b43a050b584ce19c2859c6b51ea942c60f38c5ea15f067c0cc8368a15b2de445c50ab835e42a65cc83b0a14f1adc3a850a587be131c3a08d7b11d619fc69b8c8d0f4617a46d690a39dca42863e481eaa13f0b342638ff51e26209e4228826a13b186c84dc6210d82089a66dc5bf042a35b4404880d173a2dac6148aab0bca08f4220860d0cf20afc25c8cdaa13334bc22050978b82170c3b04bf183ce2fc4184509584a2095415582daa1270cec3985091859a08da847c215046d4236218808907f9422e38684f2a1130e14183494192820c1a843c8dd0e75319e26b80cd18ce31c2842c1e7059a411441183aea10716443a15081826e04cc0c781b09d9b082c6ec4d518d8e1d4a489c6350851003e30780fd1d99003633d801c80173544489800b001a003c2b688baa0ff0f8483ec3d9151141d60d8818d20ea154a83dc6c91c5d41e62568556a0ef154c0cb83a0a0eb064c0d850738d2e1a540365071842a171419781030ed141be0748320a0db1444687cd0f0c1d41ae10a80ff081a30cc834c86910220cc2833c411082629ba832c14f0aad418e1e2842ea0c3161471f505f9032202282ec0ff13852a6654c8808a0b70d9c143836ca0b30b7c1c28d54a0af276c82ac3771ce5414e6f086e0a0a307fc2fd504f8b7a413681485e4a0971c5c05c82f70081412616f8d2b14ed411e5ce88ac83570e240d583b6a08b34dc3ff90438bce410638783048f3f1e7c2f2503f83fe1a5c34a831f064605ec0364a8783c22a1a77bc5d31ded40f61c586870e7540ee2e182e31031328635087410d4216fc33d88eb11d223b469b8c8d16be22c456785e5179a2efc650873b200a09f40dc848102e21e3c3e78a7703d540e6294851ca06f0654088503589c210142885033818a0b941835031809a118a717c7151c5d40be0098015007940b635a861ca057148425884d4a0530f4427b4ce187ee33827b6c09701223db2813c3d11e9d40967be834899d71a9c2048ceaa04706fc0f64ccd83b63332810c123203f1ef4434501d8cf61b9a80dc67b0dc140662428e538f1e394a3f8c7f111c5405e16283aea02b135c4e55013888a0f141fd5011879612ac214500f991a2e34805500d881a281a3cfca9f0f3d401604b80950dc93fe635487409faf3cf40f3899287b70f6c21c4fd5915a1b826f2c039006a1442627c7930f020122546ca8d0f0d29861f0867d1e0d1fb62e58de48aa3240c51b411b868a1fb44f889c51ff23f5408d90050af616042c6858b0b0e27944f18a610ada27842948d5b159a13dc28e80b51fae0434073812702b2401c2a884ab09a929864bd8943189e14b43a0851d084227a43568a6d12f624141a285730ae215b42a785530f122784238826d14c2356a802c377138a1d0c47588f1101634bc3be856d13c2313c4ef8f7f135a14dc27b83d12009402e20690098c161c3428550078c5e1cca802c3b1075e35b42dc82350881313e4748b5f0ada27842b883770e7615cc478877d11d632344058d3712f624143238fd90a66279c27b868707a21e24803900513d216fc5828c4f0c19401632386b52009401e4bd89430d3e40144f486ab0d5a3c6c53650058ba63a5430e50039ffe400208dc75d0235307e26385710b7615cc60f50018ae615c43c34fff86fe3ff6341873a99432efc33d8ca1159d3fee1bf873a9ff31fb44f74d3f8d421d044758c8d1a7d3fde3c4867d0dcd3fd60d783b49fdf08546b64fcd8cfe1b8a7ddcfcd0ce13d861e38eef89120fea499c5531f7a13fa44dc62b1ddd1fb608d815f1fde276c3f68a5d06fa226c525894503ce248c52c8801100a2e8c54f88e310421cec33c89331efe270a499c56d144e24cc29b84fb09ee03741e88b0514a61ad42e9871714ce19c40eb89389137276c3f68a5d06fa226c4028ba311c6208439d856d144e19e44d489331efe270c29b84fb09ee037407383ef07ee229403685d103ee17ec31d875c9137226c6f3c56d144d226e44d89db0fda29741be82e109d6269c4988ff50a6e1f8c4e1857d0b12379c2b88f611f753fd61be82e11ed33fcc183489b8eba1b5c4ed87ed14ba0df4170830701863fc450b84eb1d8217744d3896f12623fcc29b87e31386379c06285710f1e3da444d84e1080a142c4308b5f0d121cea7f9c0c309f53fc62998bc08fdb15b42af87ec9fdf057c52f4fed881a10e27f5c7850f153fa60d780d28f2b1e5421c4483898a120c3704f2f83b63cba7f3c4051d253f961fa8f4c9e9f030c27f4f4d8a4e13da781c0a3020d3c062df8a529547076c5514efd8a5613ea771c4811e0d3a9629384fa838b071412c4afd8ffe0c1a479c53911e5057e0af8afd1d4a15b44e54ea595fa057c1be8fd505c2157c7528743177a15ec4e68acd01ea0cb454085b7103e0ec2752c4eb1d492bf60af8fd515fa15b42af8f4d14353b6e2fd85ff0c820fe257ec15f06fa3f5417084eb1db616042c68ee30ae62bf446e88d70ffe204c1838efd06953b8e2c08afd1dbf238c3be8f7e9db713ac2af8f009a4f1aac2058d27179d3a4e270850a9c83025c7204e5391361a22628c5130f2b2e2c41e415f9faa0b840af8977127e0dc462889cb1ca615ec2c0858b0b0e27347a289ab0a62147c07a8f4b065a2e8c40a88111dbe1e5447887409ca73b8c76d4c519faa)))) (q (q (ReplayFast.packedGroup 6 0x1f433c8ca9184225e263ec9990bba47bc2998c7d0c9a25e48fb8ca881e717748f7806501e62cb48f34c21845a463a596c53323e613fa079c889108a2cb44408ad305fa17748f785bd00c601842e985db133208248ff898501e614a429b898d12ea1034263860f087e082c022918f12f103ce03082fd23fe2614061898901e60f7c2988c2109e547fe29c853301e547be8f8898909ee0f242e6899523de267427d83d10b7a01f403d807f0bb620740718959134a19ec2f291fb953e237c53c51efa3d647c44c484f7079213ec03285dd07f6191c8f78abb1a0a47fa8f7c06523e2262427b83c90bba0fec32391ef0eb213ec6a291fb23fe176c40e51ff934a01f403d807f01ba038c4ba8959035e0e1453b91fda24e0ec28fdc09f013a01ec03f86790e0a199c2ed881d016e02d42ab85b10a3d47e61e483fea3ef19ec4d251f582ae155a823c4c707be1b8482385e498ff344c63f51ef8e5a01948f7899d0c76191c8f984f723cd47c62b689a4998f027c04e8cc6a3df17348f789a50e2a018c8f8897d0bb6176440e916301c647928f8c995134a1cb403291f112f219342b6898909ee47ce1e483faa3e319ec2de81e70bce2a7c46f8a76a3df2694398806300c20e6c18d91ed89f647928f5c5cd132947a61e4917e9cc7137c7319082a3cf26948f2c56d1311478e04d809900f647628f0c4031ded2dd658b8b74854f1aa41618211054d477e53683870f1147761058620a3b72bac4ce51d9826a04dc05a8114a3af154c4c851d58e3623148e9cb1721054746110824ea39f17a43878308a39b11948318466a39710bc1e683cb0cdd467e316919e8a0f1c442834eef94ce3bba8e4c2e7075e3ee41a451c784d219d28dfc323063e05ec8df51c585e20c7c8e1c391072601b28e0c2f30ba20c8c18f85fb0bfa05ec24891bf852a01b28dec77311512a462ed865d05262a446c351bb873a1b3c3ab51b98c6e2c92007cad31716402428585130d561c3427084e3001d40265698b8b201146de19b8339009d1a2613f830100be206444e85df0d1146d62d091b382a6154a8d8c52909ed39962728e64a35f0bc483751ad8c6646ae111861ca3531a1462651a794ea2bd40ce8110a34b16dc85451a38e822e140c2829f14d9468617a85d305e624e41788e2f09160f1c1e5861b0c4a089c678919f8c661a728cec027004a17aa8cdd12305d21da28ccc5df2081308e3a0832b0d3e308a83cd0790aa5465e4ba8013002a00444375195a3220cac196821501fe26ea8c9c9c513d227ac73989dca32328b47f789f6a31f027404c824f231b1cac125518b85962a3a8bec3d109fe06bc38f88cf173645f2749c3bb1d254626105918785be0caa817c6c70c35002e005902ea0e7002c839503f801640fa825c00b2095229e00588a69c77002c71d4e35801638d2721c00b1c85020e00580829c33002c70c4e33801638ca040c00b010100f6005803c810b002c042403f801600fa715c00b1c55010600580409273002c49c469b80161a6a6c3c00b1b0d37d60058df49ae7002c6b94acb80162b2a54ac00b152901b6005806c9527002c5495185811e23dc8c1c0cd035e454c0928ef30f06012a8c0c71522d545fe24883faa2fb030c8ab517b859a3fd28bcc535025d45d60059174a2ef122423d50c1850e43028bac5291c5545ce0bb8158a2e30a141355165801645928b7c2df167945b62e9916b8d8e18928b4c2cd22cf3fd443751658d3e1a8449c8866a2c70c8419283370409458635084c71af5166e2cd8746a2bf0f841ec8a868c3f174c35a861ea2b72b3c461915aa2bb07948adc1df151145660f082e30611455e07f811ea2ab174c36590b4a2a70e040f4830aa2a310348a7c4df0afa142a8a6c5a10a3d452e1fe8524a2930b1c0f28236a28f0dc41708d54a28b328400e513f89be44fa8a1c3d50b8217a28a0c2bf075d44fe2c8850ea27b1e04023513b89be15f4287513989ae144289bc54f226b12d433751338d9a168c3ab4185830a1d0a898c2ad05b544be3ab86ef0ea944b616683851b1944ae1d791298e76449e5af88208387070c0dc8304a24b0a741d7512385d6137440c50cda19a0c92890c0a31511422e1ef908b0ec5447e36f83b6a23b202c7074d3f881a34fa75fc3811d7d446e1c08305223309dc1d751178446188a88ac383035a42a2889c6b70ebd2e4e3be8b92a22314ac27e510f8c661872886cfeb008d442e24e860aa2131f5c10e510784ce19da882c2bb074d440e133839d06d944061c282df11d623c43ff880b0efa0c14195823121ff0e141d750fd85be43ee082832c9ecf078c7b34ec987063b2287cc5990812142a0c7c18f022943de31b8732a1eb16147ba50f381fe06bc16f80cd023e42ec3da50f18e621cb4321833c97e303345f841218242201c19750ef842a43b62068dd8a1d72a0443850e9844e1892873c32d21cb062c3a150e38d0a3b8a7fec38b1ff9438607d832c98e71c7c639851090371dc440d50df8b22203c3e38c70a1bb204419750db89be29a286cc1050a1d435e540832ea1ab149429383fca1a716943aa50d18b7a1c5a867c5a50a9d43361b788d896df08545b7871ca1971a9c2cc874682d30ed40b483aea1930b146f686e4a18f05c4862c16b0761430e0f084daa1830d5c13550bf858a37b43714ceb8b3233aa85ec37d11b1) (q (ReplayFast.packedGroup 6 0x14b4592897c8dbf06bc117808f11ee1d0c47588ef11e234dc40588790efa15bc2dd83b1076a131425f82790dbe487c3c590e10f9a23028f1c5dd246a26244c6858709ae478c6db8974a4772e3470751e38bba48d44c4898d09ae08bc08b833b23c614e44c283df247a48ea91fcef30f0548f62c380f3162e2e2c3a38c0f0a161a7c4cc84030c6e186a91dc4c70b0e24d404788711156207c41e90c70b7615ac22084390352011c2048781243e1e4c35486e4a46b48d44c284c719b2263491d89750a6e0cec8f1523b8b0e06bc5b9923990e216ea66cc09d013201f40318065236214a46ad83fb00360f142908cc319b21ccc10492378c6e45f291ac0f3013e026403e807b00c201fc2998b890c9a2564232873305be100c19d8975245e26346ad9233805648c605c8716a45f161c54e8c831c7d2a9e33c8aa6a45b030c18380e912f91d9e3b382cea45732dc4ba5229870a31ba913c5690ace1e224a6c3ef1299489636a8670a44744043a15221813602640308137026a02d4078521f926a023c47b918b858a462a90eca710c1d486e34789949947027c04e86bd19454866314872ea42f0e1c34188d89eb312847ac4b7797162c5c5bb52158d5a1d02605c045181530561e88c14a42703cc2a9871705e2347a908c1db0475483e05f8d1f241b0bdc40e520b86ee1cea904c387075d481e17883248933126425086e0a40311e42a751ed8d5229b28f5c26b0ced457e0258124a23f03344ba50d587be2c3a079c0f3134939de0d7911f0b7534ee07d81a7024534362ad899099930f341fe4c198176154a55dc27b075d1a2604f809907ea1182107c15706d503ce07989a1161a0194107856d131213dc55d85cd23e626541e483d10d1216f403e807b00fe17a42f2867b133a174c2ed881d016a038c28f89591a1a079c6644689a3da083e2e68abb01e6268403e807b00c601fc4ca85d30bb617644cc881d0e3602844638ba31a7625641048c191cee26242ba820f131a1a244ba80cd0ac62644550898105c241f61be83068d1314bc085914a841f03cc4d0871b118e2d7c81e8ba3165241f406680f313421c6c4638b2917462d7c81e907d019e135c4668b6b126a023c47b868907be0f648af9207041e25e2344c0cf173a16f404788f70bca17a433d8688a0fb135c49a808f11ee456427985770aea41f273bc07f00fa01ec69d895900c6176c1048c1901e6268438d88c70bb2207455d84ff016e02d42a9899121aa39dc4c650d58bb2174c86a4e778b7a137c73b4c19932a03cc4d085d313321c6c4668aab118e2e742de809f013a026403283d123e617942f484570cf219ec0f3899d12f230643824d3b932a03cc4d0871b118a2c5c4638b9d0bb2176c40e85bd013e0274032920123d613fc1e891f30bca115c29386790cf626344ce87050d3e1adc69d51eb8bb2176c40e89950ba626649008abb0e2a01f403d806300c201fc032898923f2482410291eaa413480455d871500fa01ec031806100fe481c0ed91eb864a0e6455091eaa40f03cc4d0871b119a2aac4638b9d0b7a027c04e809916fe317c568899d0cf22614325846118d61c12900cabb00fa01ec03f80b701c6154c4c491eb8ac6264212dcba3071a05bc18541c7926a023c47b878b0f0e1da43f482e304b6071a8bec22d04952aee07989a1157626a42bd8b7898431c6c4d04abb9576174c8be8c21130a47ac2ec85db103a03cc4d089950cf215ec2de871b118e23145ce8b5f171617941e89205131a3a4c90051eb813e02642e7863d0bde118423385151c4945f603180650b9a1a72610c5cd01e610cc03291f30ada176c2ec8989103a4814596c4f709fe03742a04abb965a30842bd92050ada262427b84ff01e626844c6871b118a2e2c4638ba3018610cc03e807b00fe150407480dd12b22aec4cc8c0f0e224222596cc2123d6267459680f3134201f403d807f130a18f4318864b132a26644bc92050ada26344c484f709fe14d44ba871b0bb61764463881d173a038c4ac81e722fa2c128f5d1eb240713dc8f251eba3d64814079853b0a8213fc06e9202a40b01f403d807f0b3e47be2af8990a3d747ac07989a123de26342bd85bd0cf61c6c46388c5173a2d7c5c585e50bb61764749881d24031204219808f00fa01ec47b807f0ada15cc4c483e309fe038c41a8959207a017a8f7cf4d23c930861e483d101e626842de80650b9a26548fc83fb18422674596864b08ae25e427d871b118e2e742f481e712fa176c071881c984303cc4d083d10b7a19ec58685e4965b027c04e87050e961c2a079c0f323d519863be8ebc81e747bc2de807d00f601fc03285dd01e626742e9899923ce14a42998b2d131a2614061840d0bb6176440e80e312b21984900864915aa25e2330c07f00fa01ec8f3806523de177459685db0bb220740718959016e174c4cc8533130a14a44c6840d0cc230842ab888113222e2c8a75201813e0274382869f0d6e182c44889a8a3e31ca412940f38bba0194079897d134a48048f991f1131213fc07192038bb6176440e5201a3de31f629991e481e747bc07985d318fa26642968529130a262468c89a4a3ff1ca4392825498fb266407985bd126a023c47b85db0bb220740508c7d130a269433d91a916fe17940f481e107aa47de3b485730f1530864cc85db00c60bf42ee820923de) (ReplayFast.packedGroup 6 0x18747a3904b09f5047665985dd082e26a40318065086634144ce811d134246844bc86370d3a03cc03e806300fe019436386710cde187430d83cb04423d1c214881d08f6055c5a751a1808a0b3411e8b6b104a3fd2632cc650b750476682899d134a19ec263871f119a22c482986e7053e34144ce867b098e32cc30184170e3e233446288cf18522a045cd8879023a10fc24f8d3b247904762638603023a0cbc16e8a969a0b32cc20b89a9022e027c04e809900fa018c35e8ca31342269439188c7118a2e745af8a8124ba25e431987051a0a497c93281db04aa0d048d08a96a4cb24d404788f70bd6179c8a1873b07ba1c3c2e18389065e1e1c07b8760a4bf0e1c39d525d882e26a465189a10e46233c5cd88cd16d606bc4d28cb3008a452409181250476028c0f3856d011e23dc2b885730ee21eac06a4ca38eb2328a659d25d130a082c079925f0c4a18742018cb30c6618bc4bc89a1041a08440228721119a233c6148b9b087e10f425d83d51da6498649a808f11ee03ec07b8a6e9967497410580f3082e26a492f862500fe019465986790cde19c41e5842908f6167c8c28552a48f170c0dc85e6a47b24d404791bc9967105c92e8985133a131c6598875115e48f44d0820b01e6497c31284030e3a23346149053054a208c21c83dd248d047649a808f01f604742dd8499237b46f435952478dce180c04788f7035e0b2c2dd84990d66228492383b0a47b267465988af24ba497c930923d1349498610580f30c3a18dc4bc8e99130932ce92e8985098e082c079925f0c4a100c30e8d2f172a10fc38e80451966268292fc4170d8e26a28b5c0f3082e45ac4d4525d81e6105c4d4820b24c2497440888d10e3a497a930c417135203cc10580ff24c1497620b89a901e6082c196871124ba268438e88c5171645ac931c403084214444c65261931a10848b5525d81e6105c92e89a8a4bf268492ec6350d8e1872558c6bd1561496e07a80ff15ea263292cc4bf0d4e414a90fc0f3243d495e46385bf173a17925a3cb47065d495616f8a9c921f00644875253803200aa928cc8f0e8d493e0798716a49b01140d782cd098e16ec43a88770fc234bc458823f1e26178c62a524580fa01ec03f857b0b0226449228552a49709ec14083b6a49309e41674f758b163dd2923c1710f11491623c9184a48716fc306523d8cf626743178d04a46b07241024cd98cfe1e1a63fc5bf042a344c30648378a9e154c23c920f0e2d105e20b89790e7a027c04e807d00f601fc4d28837246a19ec4ce8cd90e0a1c1c3ad87250c5e1c9c3238999130a16fc10a8c7f0d561ab491e88eb169a2ef43a18991131a15ec2a78e8b0a3948f649a809b0132023c47b880b191a0cac198860f05d20bac07a8407026a1da44ba80fb0f2d31fe3178c7f133148d603d807d00fe26942af8991106e105c4bc80f3246a267491e869f191219c423c918523c60b3447688f111621df46a192418b720ed291ece0b18d948d603d807d00fe26942af8991082e25e46c1897d106e03cc66c866f243f11e468a4837934a177403180650d3a105c4bc86791b0625f466c807b00fa01fc2af899101e620dc68a4d8383ce0b7c1c28cc1998229da66cc69f0d6a1d044cc88eb0b7e2a8e10a8d82906f03cc030801908f2153c33b85571a72388a36fc0f31a29105e079809f013a026403e8063082e267441b869f1546268432487050cf2269436f897d066e094c66c822d23421c5a36fc6df11ba29da66cc09d013209540e482529547105c4ce88370d3e1c7c4628b171502231c5ce87190e7a24d404788f7154626642df86ab0d5a33643258985134a46a46f587430f2646941c383890f0d478e5ab8552a30b01ec0309185002e09a40ac518580fa018c40e815704d53a2e1e583fc99b3027c04e875b0e112a8e07986330c3a082c6b5832a906f20dc58e89a0906f1d0420b899d0c92027404c807d11d6202c5c68e8b0dbe25f419b825504a607c41168837131a461466c89888dbf202c3ff809d01320b7c8c386df23c6082c4c4898d049e2a8c6ad4e8b9016192403e807b00fe15ec2c38581131a2644909895905be1b7c1968e8b1311478e04e809905be461c54e820b12ea0cec1295185996e25d47d5cdcb153933665c6864909ae2fbe8f0850a906f177464e8cd923cd1b7e40587ff013a026416f91870416093c12981db067632644ba4417845e24d404788f70dbe268438e88c7118a233c4688b9d162e2a0443c877d15da105c0d7883707620ed413c82c50f261e5c53687c90fae1d0435086db11820cb419580f7043a17240dc8c5e882f268438e88c5162e2334614841713121d044ba8aed045e24d404786a9177a26342958bef130a37ac3a184c70f2615ec3c0851d008e3eaa20bc9a1082e2dec4c644178e3a231458b822f0a06105c4c2874117df03cc34f86a1133218e45da48378b1a06a45f744178e3a231458b8aed119a30a44638b9d098e0f7c2208439008e1e043c18837230a2c7c20b5185811e23dc2e091430ec609fc77946df8dae1cf42ee923523c61b7c4ba833b0a62488460cc75d17011b7e8f185dd246a262449a808f00fa01ec47b807f035e1b7c2bd858b0b1a16044c88c1910460ec41da8279058a3cca60cc11700f634bc8c284c707be10e42018525183204428c2c7ff0f6e08bc4c291850c9a))) (q (q (ReplayFast.packedGroup 6 0xb346a188b719671df41da4bd99a8e26a44bc811d132a2bc44c28975008a01f403d807f035e35744be8bd90f6a2c5c5a68743132215ec9094bd9824a048c06180ff1ab6263220bc07d00f601fc65b853712b229dc1c288dd0ffe13ec16f922c84b70e144a0411da49e096c20b89a9023a269433d8cb30eb2267208ecbd905e635cc18b8d4512f20bc44c084171352096c08e89751c5e2e043ac89a5133a0ddc90591271d4d38be5ec82f300fa35cc18b8d45044e030c08e897504b632dc4c48c3d05e2105c4d485310a7226344c284d707be13cc42c8a9f0bca16fc4cc86c723020f2c7174d73823a25d412d8bd906720bd404d809900f604b409b8531022933060f38f071642352a5ecc25b082e26a44d28cc10eb2267433d8bd8998326946598bd980fe01f403d895905ba1774031838517b2260417b82091a8a25e40f38cc09a8b096c08e8975013a026403e833b246e09525ecc38505ba096c08e8975013a026403e920b11ba1ffc481830512f2076c19d8255049618dc0e9822c9037072c102438f90360e3a12dcd4504b61b5c3af425b84b626744d28d45023a25d407990691c2e1bbc37a85dd1ae615b45ec8989169e3bba6b9c11d12ea03a48f24bd98ada262407484fe84b7269403e807b00fe25644ce90691ae626841c2825b03ce25e432589850bc61c8c468877d119a30a43428687023a023c47b85730f121e0c1d8804717b1096e4d08723118e2e8c3428687023a023c47b825b060a0c2c3b882e50ada1eac069516b94ee25628afc2690ce141a66b984171352027c04e86790d6e1c126b9c9a10e36231c5af873b13421c6c4638b5f241626041c28d7312f935164d089a51a8a1c8c65988c716be482c825c9811ae70bc49274d45934a32cc03e807b00fe34ee4ac8cc7870a23625a7c53509f5071e5ce8ba3208504765a789a5196601f403d807f023a071c1c28958823b2d3c4d28cb31ef60472659c417135219ec663899c993b19ec82c4b4f823a2a7c46f88cd082e26a403e807b00fe269438d89a10eb2267433d81c714f225620e3c0f3193a1c5a08ec11d133216fc20b89a9038e26744d28b4f19661d644d0871b11a21df469d8f7f130134ee20b89a9169e04744cc85bf038e26746598759134203cc6828cf912f934164d2838522dd32ce20b89a9198e179a61cc41320c12d3e20b89a9023a071c4ce91e7134a06bc079807d00f601fc61c8717193a25640f481e1070a32cc2b883b110461ffc5a783b9241e154c902857b171a263461589a11fce35144c24cb380fa01ec03f91ee993b06bc178898106ee47f439d4c39838e267420b89a90d6e03cc03e806300fe019433c86710cde30e44be921f08f6006c6b882f104d530e60e3899d082e26a44d28cc70eb22684487c71b11a21df4446c1af0c130e141d841c7823a26642df89a50cf617941e88b7f03b61b5c07981c70ebe1c5c30489792406027404c91fe8c13079c166897d05e226041bb88da838f04744cc85bf134a19ec2f283d1082e26a403e807b00fe22344d081c70ada157c4c4899109fe030c304859f2425182638d88cf173623145c58a81131a03fc08f85b70b7231c428990530c12141a0e3c11d1332269438d88c717462d7c2df867b0bca2dfc03e807b00fe256481e81e10ae2071c1ea8b4e838f269408e89990e36231c5af8573207a233455585bf0cf6179404788f700be20d448781c70c160eec1f1490f934a19ec08e899919521c6c4638b5f0ae623dc047903d0f121e0c0258787119e2e6c49a86a50d4634ec3c9488d823a26642df89a50cf617945bf81db022e01f403d807f111a2564654890f12f12d3e49a808f11ee0e1481991f6911b04744cc85bf134a19ec2f283d116fe076c04f8099035e22344bc82cd169e08548d089851872117c201860f112e31f63be8ff498730f4408e89990b7e027c04c8c390e5614cc4c68461131203fc20184d720d92d3e36b811d0bba1cbc3988c7d0ca5223620b89a90b7e027404c833704961cbc398820b0c9a30e44c2898d098e10343078895111a21e4632490f969e177404e809900c20194127918f0c9a26141ef898909f6243c0154b4f823a03cc03e822d0c2f074c38b41c7823a266438d88cd1556490c45885bf0ec61b8437184bf053a04744cc871b019a233c5cd8935011e23dc6548acf03d23bcc7998783034e457a08ec117023a26145a781c712fa32744d08d050c721c744628b8b0c2e35cc2108cb3131a1c4407f9262996732744d0811d130a1c744628a8119661084617898c9ae703cc312807d0686089c00b81d3039235ca30cc01b044d185e30c861722d5341664e8b4f023a261420b89a9022e17743638d04993b105c4d486c7169e04744c28cb30c6a03cc30d8989193a263426b80ff20d2498a0e3cb4f131204744c28cb3082e26a407986c7038e268464e8635131a186c26b80ff05be0cbc6419262838f105c4d486c7169e2624066811d130a32cc08b85dd0e32341431c863112f226740f3871d118e23344688b9d17462dac53091cf0616326411b83d904f21c3c17082e5058615bc0e34d0581e6027c04c80650c362ed420d853f07fe119a651c2df065d2d3e5a789a1023a26146598a9705ba496c5a0832e969f04744c285dd082e26a4079809f013201f403180650c6a328c299846708ca0f9c34e86c70ce2) (ReplayFast.packedGroup 6 0x17ce08e899500fa018c4328b8b155625f42f948a380fa01ec03f857b0afa484c4c846b18136268408e899501e61ac408e89950c86321492745f3881a131c41e843f115603cc338869f174a1b9204dc061131a04744ca809b0c5a228c2f98bc916f626a25e4c11d132a03cc03e80630d8e19c447381cb12fb33fc13548a3823a265407986b0813704744ca80f301361ac62ff83178cf22f2204dc09b023a265438c84330cae07fc0ed807f00fa01ec6828958813701844c68999081a04744ca80f30dae18fc8c0897916f617fc0ed8723042a24d447b88cd118a2dac5558a811716183c308870d0e1e171c7ac8f390d6241c44514099a476144a030c061133a04744ca863b1342189c4cc863f12f245ac4be8bdd042a03cc04c80f50e4223145408d6b065d026608e899501e646042ff809b01321c5c18b830f02592f7608e899501e646042ff81db134225d40228bdca2d701848b55181823a486a8b5c11d132a267431d89a10c4e266439088c5150218fc4bc8837842a461a030c11d132a03cc03184c7106e2684321862912f2018441188af22d60b346a186e50cf21a7c54a85ff039619c28b5c99912f246c44c484c722d625d449a808f11ee0b340d78d430dca309c92586a322fb1a94799516b823a2654079809b01320ce429881371a8619e42ff8d5d862e1c5a030c837134204744ca86430c5246c40308c8d10161f8442b91b1131204744ca864312f2357463bc975008a31da6aec11d132a190c4bc86291332085404d8099067214c409b8135018603d4197870f0e22183c279843518ed0186405899912f210cc04d809900fa01ec030807f12b20b7c10a8d5d065e25d407a8531025e03c4290801907f920de61584c710ea269441b85bb0ada06bc4c48ecb12e920de079807d00f601fc2bd855f106e2642610c8eb15da21d449a808f11ee15cc2dd873f0f1206148f64bc9801e269220bc37d1281003e00791e4846b0ddc753400f823a265420b89a122d6003c11a84ff07de01fc03e807b1842256432180f3013a026438b917d103a08b417c824f1302076c56b8bc914ed45f608e8995013a02640f981d3049d45ae20b89a1001e41a461080f300c248ca834c11d132a40be3218d449ae704643a14c21823a2654321809d013230925fac58b179d105e59a807f00fa01ec20b916a8dbf03a4344c3350645105e36f8235001e04744ca80f3013a026403e80610032006c1f7841709ee13fc295802b03fe1c5c188917c882f04744ca83ef0e32003c07984f709fe105c0ff80e90bfa19142a04417823a26541f784ff09ee006411a807d00f6018403f802b0a6a10ac47d91ee846b003c08e89950d1208d400c83ef082e268403f807d00f604744ca8cf112b203cc31685fd03b613fc0618bf4882f46c46b94235846a1a24007811d132a18b4079807f082e10a48174417801e08d4610881d023a265431680f320d2268420b902ea0d348c46ad4417801e1a242018c21103a261438f88cd1852105c4ce84c708720f4427f80b9152d308608e89950c5a027404c81f323a108d608e89951352493c03f807d00f6003c834895923021a2431691d711ba46845ca82351841475e03f807d00f645aa8d0c019023a265431680f311ba235c5ca8b170e7e1a7c30d84251ae630828c7c07d00f601fc2bd858123ad4606907918113020be4906518180fa01ec03f8e2f11ae157c58b91e3132141a608e8995187a0fbc6784c2583fe3092717c37d0e7535ce08e899500fe35cc27f83ef103a10a45614d73823a26540308d730a6e13d4678802a9ae704744ca862d00c22d64592833b0055351629b8bd986761cca344c00f023a265431680f300fa01ec03f8af107ea1a244d085fd19e2106c0ed81f312b2207438f88c717462b5c4c08aeb85f21c5a11ac57b0b0e26346ad85290e66330c566400f801e268411a871d118e2d7c03e807b00fe1cec2af899101e61c5c5ec811d132a03cc03182f905ee0bc440e820307de23ec2ff85fd09ee1a3c2268656846b2bac4d486c700fa03cc08e89950e2e347c16e800f134225e438e88c51502233461488b10c3a1894313862b080626744c284c718aa10fc11a832a9a3f074c1134bd99302347c1be8557243e25f2575c00f13421c744628b17118e2d7c49a808f11ee37ac39d85710ae6105c4ce92591ff2477a20bc11d15d62652007c979023a2654079807d17b2003c4cc8629082e100c3108d3d8c2e089a59fc1c9044d105e4bc8bd9001e266408e8995082e476a420c20b167d18660618b9b0249105e4bc8bd9001e266408e89950c5214a45788985082e25d402280f300fa01fc263843f1a5e22bc370869f1d3e187430c8428801f14a44c6811d132a2bc44c2841712ea0114206800f133a131c4208d44801f14a4007898c99af437444b400f823a265431d8af1130a105c4ba809f013a003c4d487591a79003e0d7840d008a24d404788f70b0e003c3da883d024a409c21e4bd9823a26544bc8bd916b2266466b899d0c761cca66bc11d132a2bc44c2841712ea01142638d451a5e3c4c21f83d119ae46c44c64d45898e22bc6a14bd992f2105c4ba811d132a2bc44c28bd90c7635126aec21505be131c02287e1101634bc11e823b065e3c4c21f82c303ba0eec205926097b304744ca8af1130a25e420b897517b235164ce84c7035e)) (q (ReplayFast.packedGroup 6 0x22028edc7150c422f947fbc2b9044d26761668ff513820ce41d7836f02d2268c4b5892d0b7e08547fb8a0305e246bc18f8a2503b608dc3ef87dd173a2b4c5408acf0bd2183c195867d0cfe0eec4ce878a9fef16fc61383af02d235b41b9880d11622aac307860d093e1a947208ff714d9475e3a391d1991e490a8e3c6a124a22efa8d6c6750cde0ad41354fcd85963f328d0c00f0026004400a882ca31f19bc8c78672a3371e9c3d85193801e1adc71986730ea6463e2ed8dcf856609aa676caab11da373a3ccc70d0b0e33b209dc4ab079611ea063c7890eca031c09d879895cb18e4572518585f20bdc43d51818da61d5a679c19519e545c62df8762a2d7067c6b2515d8c4e187288fc62b0c3943260a7836aa183107428e47d38fa61f22834c38705960eba261c4c307ba10e257fc8d10efa231454088c7102a2d7c1bb82e724163ffc6b6834b069212140b28787224a070457f50678d861d42825c20b248540de08780809fdb128c7c1433385ce0cca7a9c11b13b93d1e14182d8910f221c9054ed784420942745d20b110e1d0a71bcb5f241538c623c84289ad70b9c4ee4d5d93fe27ec4e38c9d13f934b64fd81e7138d34564ee8377232534164ff867b13f533ce05d81589763003c3aa8bb10ea133864d68f7f13b9002e00780110015330e2df85e4996f153c644c4a3090e03b2642c3970a9d31de086851e98d306c40d98179009a04ca1cdc17b0735319e26b8c810e26104c208881119c931064818bad1fb930f62d386cd0ea11e5626b840d07be131c3ca8c0e95332a6454e4c23801e004c00a8011117530862318465091a0ffa5eecf4513812f2615682529763066c55f4bab945628bc4e683850cf635525d2c2b900f7003c03d4af18cf61adc51749a985ce308a4ccc22f1331057e17e815e934b0b7c63349858c5226124d0c00f02ea01b24cec70f2335266639e811a932b00948ae498d8072419a4c4c2fd0235057e39e815e930b1fb47a9494d879225324b0c71512c126064908ed692f31a646704975896a38c249ac6c12359229e2eb8e3684eb176c8e341c584ea07123bcc2b11e8d17be2558e8a86f317bc8f4431783ae43020e5c1cb22e1047605d903681e7003c0098011002a219a04ec779011f003c0088015002624e203fc0dd018101f60078bb080f7004c4534061944a297c1bc8a32801f01844c2811d132a03cc00786410c8a18f431589a112f226744cc82cd0e3a23345b58317042a08dc0ed85ff07a20fd422b807a801f003c4d2407b80fe01f403d809d12b226844c4871f118e25e419f808f2442447a47bc7dd11472a04195481d9746352a2f9c3f509fd023e5d18b2900fe01f403d809d12b224d404788f709e61c442b5856f18820c2204fc1af01fe2eac08f409d934a02744d0811d132a01844c2871f11a21df400786450c7a25e44ce82352095003e007867900c2261408e899501e617e42b683f51311027608e899500c2261457891e680c317cc4d08061230203cc08e89950c7617ec0ed89a500fa01ec03f809d11d61ffc04f89590f970e14658409f8be6268404e88f10efa269400787390ada0ec44c481af245502762f989a100c2460445187591352027404f811d132a18ec68087048be71c6c4628a8100c2460408e899501e6027c04e871705ba17cc382863f0c4e25e454d89988be717cc38d88c5162e1c640309181013e02744d4875b1a5917ce35b806080cb161c2068439201220f2031c2f70e2d01864ce87cb023a2654030806307de26a418b807f00ca207423d8c890be520764ce89a5001e1a0c34087cb0eba04744ca806100c60fbc4d48317098e10cc07985f30d3e1a843388999230a463c40e89a10e362e54610481d823a265403f86291d3e3b6421445f38f9626a4031899d134a1d7418b84c7103a26842f9807d00f601fc39f88ef10f216ec0d78975196e41a44ac910112f117ce08e89951352161c2f98c69131920763e58b1d1351018e03d807d00fe01844c4831700ca10cc1fc83c70ab6264400d80f300c619d4135871706c6155a3e5c9a523ca04744ca806107de0c5c3e589a1134a26745d2899900fe10cc26a84c707a203cc03e807b0e2e345416e8959070a260440e8fed13192076079871700fe01942948d5b0a42147405c8cc30b3e2074398874b12c1260608e899501e620fc4238ba30fce0c1418381db018617ec27d86430a6e31dc4bc47cb862e2e944cc899d0e32131c03083d1086604744ca80f3126a023c03e807b00fe2f2400d81b7249e0b7461e81d705ee07344ac8671130217ec38d869f06e2195c46688c511a2414c8b7822f116230a4540877d04fe07b486484391e3a1f2c2058a6c9793479c030811d132a03cc1f78717103a028418b8ba51332267403f843300c2135426383d101e624d4047807d00f6018c47b806505ba30f417c80bd12b22604135871b0cea19c446688c511a211ec34f88b118522aac540877d1612432421c8dad1e3a419c4c64ba580c203cc03e80630d8e299c3388a9703ae207417c826a914704744ca809f013a33ca358c30506160b9406945f381e601f403f89a90daa19c4922866e8137011411f406180c204744ca80f3062e17e2030c11d132a03cc030898d0136268431d86430c5226744bc8999081a1ac418b85ff03f2228c2f9850b09ae26244becd5d09fd) (ReplayFast.packedGroup 6 0x149428e853102394dd650282e726314d869b08a02a6e712241e383f8a6e3297c5288a5b26df2c7c52b536d93fa1a844ff536b940229740af89eca32346444e65369940227b49b3c2e106954d9607180e1072a4d8e14b806ca6c3057c4f7535f93ee057c4f1479d8f3a23f29aed2f913ee31c44d7535b91764d662b688bc9f6b0b847da5357823628129aac75b0e0e193a9a9cc0509f6478c0719351a52a1482696cd2d13b94d3e0718082a69b11149a3534ba67213ea9a4c9fb149626e4992d3250e854d1e1e28428a68b4d0438387250eb54d0e19a8320a683114c24684d0a67f1bfc3258207072a0a5a874c63721d14cf64058c2c927b0054008893d07fd4cee2069272a67302dc986479f8bca1e7c54f92f9266f237c905533594d6482a999cca114a94cc6598931ca65f01a40358398a65b11141e2802ea6570e144f3532383ea0a5a937d26f22d64c8c00950ef949a275450889bd21de28ba994c51508514c9e3ae8730a64b3acc7bf53238bb64c6a131c26303b14c861ce839f00254c7e08d871f14014c763a1874125ba1a8496f531b85760acc338531993b6294c5a18a5ca62f20545f553158e3a2972989c77d22f54c460cf81970aa94c3e985811b140a27ec4fe8ca113fd4c360ba8158a617046c5014c53946a294c6298a16a613115c27d530785c22faa660c37d19814c1630b8624a4df49bc981c08b01120e82980c9d313fa3f744f440f1826604d40bc80f0a5ff27f44f48fc913754bf64ff89eb1e8a26f297dca2109ae28ba97cc9f709ae27d297bc457088a147297ac56d14394bce2448274a5e31c6c977c56d14454bb66f38a5ea5d74b9452852e983ce2c3a973c2d90eb61c1a972c56d143d496619b92589147292452889d913de0b7c45152e394be161c51952e18b0e28aa96fc58714594b7652c8587145d4b6e526840d14214b6611581d8a5af1744031526fa4de4b4a96ac58714614b4e0458089074d49be2d1801720f2053c937854ea5a315b451052cf8bae1c5a966c2df16854b2e40488c70e3626fc92a8a30a2cb459435085d310cd4b261788fbca58f29c41955145a28a2142962c06d08e238ca961c2f10ce21a446fa90c9a3864322960c1950176045295fc1e704752bee57d9242a527004c94952bd89fe030c7b752bb8e0e1c0415482830c7e0b6276bc1f11dad4ae60aa8552966b2cd453c52b78e2e0bcc17a8040a56b1c54191529b8b96088494d52b38b96186c312862d044d4ac62e5862d255f07cc5644de1859a3782956c2f505e64a5260ac8b118521b8460a8438a557147428f8427021a002a886c1ad035e4432954c52b18094a9e07491109bc3378462a4e818b9618b430e413d827a3a0291eca7515ea16a42d3800a913b172c91e468d80be227434652a59382388452b52a386fa38bc3f8c7f10695430629390c0a54307843b0510f8d7a443a94fc4790cdd4a562128040a5234a4494a529d974a188294dc62d0c414a662128624a52f0ab43835295833e12d415d9293802200544525291896a067c15d8012a51f1b2c364800aa51b1afc360800aa5171c24380828f05b14a263e6878aa50f11e48d65285884a109c0088040a50700540088013117d1856907808f0c2a1492940c75f0ea92e665cc917aa4ff094c128828b05b549f63668756a4f7175c2ea803c95e70114579527980a604d23e9c6bb05aa1c12138c1b9054209c43e9527783a60734127527585ea0bcc452527389ae32021edc47f07b549c626b8c72a4df022423b815aa4db1bfc37a8296a4d7356c8d8817b092201b2890c5530a9e053c238806c84630e1489283af060a446c11887d3843a1f4c0f64faf8c0a1714890416b870a208c46e88eb21fe0ec453b827b234605ac7d7526990161e8c2e28ce4a4cf2d945c085390ca549961d78bad0609498e29986471a8d44861c282df0e8223ac47488f10ffe202c5af877d06560cb453b911b060e070c0b784852241498662a8d8924150a9e16691c906ea0dcc3a088ed11e222c43be82a70dca49766138e40a4b707cc2fe525983e20c7a750c61d1d421882913c8c5162e3fe44638b5f1ffe1d0c5c28597244e29b2132c265002549463698752a49f157c519524592ca28ca91ec62b013948de18f8cad06492cde206859114152aee3a08b85166d0a061408abaa23309f488c523385d208341955231902a3602916c7530eaa0ad425a8010a4570d846e752218d721aec008521fa43e17642ed884ea43f19bc33a82b50d723e4a548c0dd169d003e0078a90a36f003c8db51bf801e46fa8e2c00f2389470600791c0a0e7003c839503f801e40fa71dc00f1c7538d60078e349c87003c7214e33801e38ca009c00f002500460078010802b003c00a469b801e1a6a6c3c00f1b0d37d60078df4958f003c5634acb801e2b2a027c00f009d01460078050957f003c55f406d801e01b2549c00f1525486e26b8a68a42707a456782810609483e007807b0022005400980410c4548361488208a40b173c2e888b89f03003c00a8f809ab3003c2d185a51ab1480e3b2878905c63afa8ffc00f03fe41442fe8491237d47f628d8e28a3ef2b4c5408c450e1e0cba8e1c00f238547b67bf9127241547a657f871e9f27003c00a8f92a3cf12bc2a751e58a3e478e05a81109bef067c6fb51df881612ec21f48a3842a16fc0f385e91146))))) (q (q (q (ReplayFast.packedGroup 6 0x19b42ab4f3187a20e5c339855704ae04e4977871f118e20546b58f3106a24e2a9ebd3d309f63014071886f105a22e49eac1af06ee42a29e9c3ff072e01ac9978557040a4f4699c8324a77701a41ff84fb01d603846b590cf90ce213c5a188b89f370a849e586b707a23d841fd802f2786195433786730aae433c034857b0b3e16f438a82570272388c99c80a109f6150499793431ad64eec4948967133e28045098a4f146210341a88c81102e13844058d2f1f3633929ddc71b118e23344628b9d174620546148b8b1eda4eea9e7ca3314a2303c50a53bb9ad60d446b58909128e27ec4f989f7140627744fe93bb24263f9c10c93cd8ec240026b5c2df1ad54f2e31885d31aa23d8470b53c99f66276a0c7c199267104de09b891f031e04ca9e3c815278b0ddc6c053c39ec2153a9e0c1e713dd4efe00881589e6327ec52389e705c20ddc38d8f31069d4eee50089fb13e627dc9dd89fca77b292450a8a5114b628cc9ddc40d16254ee650189ef1f9227029dbc80b172a1c7c6b68a00a74f0bc49d353b58c76191c1fd53b385660ab414b53b1873a168c00a53af84c219d2667ca4b14b2333c52f53ad8c7e192c1fd53ab8e2e4ea617c82f71c554c664f882df26314e9e17b8206a74b28cc4f79255138138162d186cd1c094e8e35b8670a743167c28e474985e21d229cfc19b001543b608d89c7140a27744f989fd13ee26bc10a858721d94d7e9af8a34a73b34544f7534d8bda381c3168a970d8e4d3468f8624a7370e849ccc7171c360bd40405397944a135c519539585e60bd4715538781064e1a9c9c9f701fe26ba9c8c2bb0ea14e3e0ec8082a71734b4587538594662ef452f531194064a5e4f7929186e20ea2937ce1b010145a65018a5114b63ecc4ec516790162e5438e8a0113ae3bbe7f78a4e993f0aec94b43a99406294452b8e7313b10a8693782a1075217b498d8c9f07de45ac8b48eef270202149c4863b0c521b548b351699dde1d3c338835d0e2d3bbe2a9835f17f9327e1d485ed26360a849378eef22d2067c9c08c9f0c820fa48564c9fa2d2067c15083a90bda4c6c777926f26e621dc25a8015193e4e228b4ceef075217b498d85f5054249bc9008aa10a9e359404288a508e24dcc76d862b0c7a3e040798b1f00393bbe1d485ed05423bbc3a791678ce20d745fe4eef85420e7c1d485ed263617d493783d124022a842a788bd010a00fc01e804108e24dcc8b68b091db6191407988bf1f02213c26b8b4316720b7416f80c312b21d268e1832487533bbc988916b05424e141d4938124de1d241f38851010a229445d91670c8e18d400e8ca101e5459e45280850af6459a3a4d16b270215ec7b088770aae1a7c25a929106c2005433a887f271216f42e980f30e9223ac6468c0122ea4a0a777d31122d60a849c283a9270249bc1e8874d0e9e167c2d18a6710ee4d3403e93411ec245b422b80f310a216fc6118eef1172191c326801d109e19ec64e85e512b2222c602877d22d13bbe6118eef10a10ea69c2931122d60a84937808b05760e741d488771ec2115c2228a9109f6478c56d85b2a70b4c448b582a124de0f449008aa12242154c2a7808310a2021413083551ec2115c2298c23271622949c786710b7a174c0798ca1003a191c7c08eef161a4e129c7c8a50106021434f893d271b2c747c0538ba4de0a845509201010602148b5855306aa308c020803d08ae148c1af912104c2019c01f80290a9e0f448b680f30b7e1c5c3338751270a222c54f877d119a1c7c45c8bf90c9a1c9c4ae884f036247648b45385a09e17a433d81db24da0072988c2a124de0e5c98891f50a9e0ea443b874f096a00542bd802f010a4e0c49ec6470c6a1b5243bc67306c2155a1d4c2bb14ce020a150c93d270a0fbc93783f522d617b498d83d1054225d400888bb10ee0ea29c4c011215921de9c2916b127a17b498d926f07a20fbc1fa82a112ea4684008887f008200c401d801f00fa15ec3a6874f0b3e45b433888bf0e2e4d04079825704d6103416e826d05061c1c00e84c7087220fc41e8c29102a2e2c804887706a2144c35186a50ae23f1c0c38a8e85434c6c2a9933302720564416815d00ce373c33888bb05420ea264fc63b193d0a8634f933310fe00f401f8041006200ec00f854f08ee2c248b686b7117e03cc00e8717081a0b742638439107e20f4697881515a640244578351069618442c285890dc20a8413987930d021e1a9c2c93d0bda4c6c9379385033e25d4611819f270f004400a9358a70b24f42f6931b24de48049b2cd6526b64cce7088010a5974dcc9c383f8a2cf2de47c0493da2d624f41d04eef802a0044587871b118e23445ce877d0bca19ec00e87070c960afc42781e712b230148b34aff8a9e154c7b09339261124f6937893d22d60f4404582bb26364e145338eef0b7a11c40418457088a114c27d9339016a154c56d8aff0b6547e65238a5d14b64ccc5274aff81c62a4415682b305761d34383936503b6081c3268aff148e27b42f48b9d25952bfe587871b123a264c4fd8a4915fe291249ec39726224e1449e854f12ea12d48fc806b231d24f61cb893d0aad4e1e03591aca70b0aec725918ea15b22942bd90aca70722e45bc88a4a703004425691f4a6ff00549bec01126f74d646114231838608c2657c2f5195d4de617092a2a6ef) (q (ReplayFast.packedGroup 6 0x4cc6998938480cb0224a1493eb0aa615ec9c28064a26f11dc89b536d9c36020a706c18d07ea191471d9169281a508c9b684771c194db671d818d07e60fd43229169281a508ca14942d0bea17b497b857b28764d5c08d936d27b950eea15831f064a0d0c07280db00da433c12e938ea87309949c7543584ca076289ac47722694cc69719331286950de2c389f6a86b1c6c4638815140a4c1c4f840659426293c52e8a551462131c3508064a8674fac99c42d1966615340be806d04ba0b4414b54319742294c51a8a17081a40228a2d37307f24b2c3378675166601a400b914501121b529c2c723119a23146148b171eda4e14a17c743126228148f48a58a8570bcc17a9399285550b61ca818d0bda1c5c17982f527320214a15c083219d50a604493eb284f16842a9538f8ce22e949c786d4a84b4bbc52d5423a6624bb2a10ca03283f15b44fa541d9426293c5188a55098e103421c883f102a4da2203cf6f08720cac051840b080e29c2a0dc0510682092aa0cca2d18e226eaa0bc6e504f61b82a04c9b31d7a272a9c5c14900d938ee71d85a505424a042d2938aa76f00440a693e900d92c0e00e88bf117221fc433871b098e103458150cf9f02004c8d08c23003a007c01d91e89c7738eca048a7d031a0fd4150875f219d480e57b8904a19f35443aa87530af6167c34f86cf00223564009928301e621fc38d840d2012231271dc18d0bda1adc3388257281229f479883f50c7e014c31385f505420f4438b912f1b460b742bd90cf014202e417a80bd002213ec19f829927d215048b4812d1c76068c0ae92031402275c52789ed042a30749db8822a4071c7c46388cd118a233c5d1881518522a045c588791eda4644a0b8909128e27cc4e389dd1fce15c487a90fd240629b2a0bc377069150561bb8e730039504e50f8a19181e281aa08c067029a020c1355409831a29f4a04875f14fa0a843a986cf281f004c9bf540d9402275c527905514a9502e2b68a18a81317b431e86b71e624b2a9c3c5a3270e22eaa03c5ed0e2d501694481eaa80705bc59c5401859a27429ffc08f114e24e29fbc21b020626329f1c5db27c302d401e53dba7be16ca9ddc343123545160ac8265096a1552667ca1d27762892599c66f056a19d20c6c18d07a24f6c9f093e30af62ccc8fc871b118e23145ce8b170e86333a780c0112289333e5258f01199d451661180f30026451494953f587fe0e5c034806b0aae3f046798e23002e148470f85b327e719cc045826aa45b2c346a04b3387a206349ed93e10c9e115c9f1844508a63814150922d27ea0fc42d284fb27e62cca9fac5a51402291c6ac8a5b149e295436785bf0cf63cc42f284fb11722a7c07188df1c5e27b2599c0c327ea01b49fb8b32a7fb087c0ec53f785420f445ce8ba31a821b3c168825d27d20af412282971ad60dbc9fb93fb27f20c1c4f753fb860e279a9fcc67b209d4fde18389ea9a8300446a053f581c21c6c4638b9d1a821b3c7988082a7e713ec07180eb00da1c6c4638b9d1a821b3c9f8cf190105350661180f3002621446a0801ca45b16941ff839700d2155c71193bf0d9e19cc3af922ca7c706349ed93e127c6193c64283f108ae4cfa9f7c1ef03b14fb60d89178a7d7021c36a8caca67f153c23b84fb15fe4cfc04386d4a7d31b3c12e8670a7cf054c04053e58cf638ba9f1c18d05424a029f0c6391c0e174c7b083fb278619bc2ab80690d9606649df53dfa7ca36c29edc18d0cb2194422b844527b64f7c15083d127c64f949f08e070b66174c9cc53e58ba6381c6a885a50e9645b433882b1011d4f8e2a9818d0cb2194422b93db07e20f4427d8aff267e02dc04086c71c364f8698f930b0236231c68289fb1a5a2e742f553df8ba6381c28e8af50b42002c94786710c4a09743bc53db8ba6381c1ff839700d619d47e0826523594f5e2f293d394d638ba9e3c6d3044618929ddca211942287a9c1c2f3259d4dd61438324a68b3bd41a4434f86fa0d3a973c521016a38aa798c5db04ca19c20c6cf31031a4eb4325806900d6122401793c30aae063c7e08e23002e4884339826b09f6022c16a93449f373f042388087195a154c0ce80c11f364b9a656c14902a63e6c036418d9e624f2c22d845726ea4e0c34f8fc1072e199c27d8cad031a15ec9cc93dc831b154c0ba80b719e6063409a939900554e0e9ba93cb0c62114c22b8f3127060fc49ed84faa707021c1ff806b25cd4dd69e5863126ea1a7c35d92210d72004c7c980f31f02214410a8afaa6eb4f2c3188f3122d2111422b82a126ea0fc427d8aff031e15ec23b938327ae176c33693bb1e1608a403682d305794dd68b483ff072e01a42a785570cde15ec09c8d1d19e616f42ed852127a64dd46b5874311d623a43d193c725f14f7608d8a01174228129edc3d1267e15ec9c1811b140227ec69689fd0e3a2ace5598b04a7af19c49c1826527ae09749eccf0b18454f5e036826b01c2020a9c1c0eb01c601b478c9382831f153c0c78556a7973d8432a86b5190d4e2e150912e9e1700447c991a11f02256442883771e154cfe2a98aff134202dc7cdcf1901013cc67cd84570c960a849e586b70ea63cc438a82dd1c2e19c41cb81d709f602e48674f31854244bc2d286b70ea63e6c32593cb08ae45a438b85bd0bb64eec9eb8f3107e213ec0369339267e) (ReplayFast.packedGroup 6 0x2aac9fc8c45003a192490f533f81d64cfa6f9c02f00ca0bc41e88df308ae13d49a98f612786155c8fa8a970af6195417882751172010401e885110ce16fc58781db064a1a241ad85410ce62c24a03c69f27b72e8445253538bea0fdc3a452cf8f7a222a6f9c06509f603ac150802f1be64f74071933f27863d847e092cf008202149a993daa59f0bc496753dd85e2501a6f9c06509f6038c0758c05005e0a846f9848907e23f042a7857b25e622e443793dd27e738ac70c53dd90ce0214041887f268a4f7494152f3805e019415084fb01d64bcc6f9c2f11be54f7607f8d7ea67f0bc41f88df3a38637cc0364e2385b6092a032c02f054201948fa827526b5387e97a8a48998322e40418085010248b2591d215151d098e13180128c271adc962426b8cde2ccc36a406585e212241cb91c30bea0d945c1874904c22682017cb230c260194017826b0c5e18dc70f83d11982046c7a189fb138e280c68289dd070a421270fc6351ec20fec03493dd0c6e50cc27a872b259e246a135c065005e2c8c3098e1f0c8e4ed47b0806900d650cc294854f0aae3f0471185b3002e022c35c826a9c3b022c70e4e1f80ca00bc5918613267e3d841fd806900d650cc294854f0aae3f0470f8e230b66005c9f9426b84d619caa19c18f09f550c6041808501023c0299fc0650c9a184c591933f261d50be5288a4914ae2764a14c6a118fd4fd665089faa67f00bc1f8845709f603ac03680e3088a2c8c309933f27ea386c97353f59c32387c78c5057a0ae297a660ca4b140a297c52c89db198227c2996ce1b114900be0328b23005e18d43238457265a0e5c30993f50a9d4efe6b58a5114ae27649afc215252f1a84876cc930e8134fe9ab935f023627cc4e389fd1a7e27fa76dcc9713892c8e5918edb07ee019432086430c5218ec2f68613226e0ff487685291ab650a429087170eba10c40938730a1db4a5c29b90eca52f35ac89b84fb2866154c2bd871701720bec0eb86710d3e4a5c52889d914be085464a5297a6be415c3a188eb10164a5c4f9900f13f94a5e0af89e91fde271265ccb33226e32e2591c0650bda18ec31486431645415e5028a5320ae2962591ccf71c3650ea309c06505422c8c31486351ec20fec017806927ba063c38b84fb0c2650c2591c2a100ca50bc94b8b23277d512e6ae89dc998319ec66054418cce1c5a9dfcf6107f64f0c03485570b4a168c0c793bf09f61b3ca18c7250ea52c8e94b82a100ca50bca25944107a219345918a03149250c45284b2380ca0a84a1792971645303652189d3120627a2591c64d08ae512ca2083d109f6030c59189fb1a5a27f44ff89dd16fe0e146064b23964629349ebca4313a625144f44b23a7ae29144ea8b2313d54f5e9ce94450b7e19ec9eb544b8c8e4ed43ac912f1ec201a42ab87530b4a168c36293bea88351047b083fb0ca601a4997833727ba063c19054418c9a51045018a4914a2295ca24c9d91fde510e40588231339510632683d12882510aa22d05513a1510e4fd89c713fa27fc68285bf0bca2e744568c6d0d3e1d4c3938e1b123e20b2a20c64d08ae13ec70d80e3109e505443350efa1de27aaa1fc6cf00254a5e032942f0bda18ec3218717054250fc32083d1288a0b749a284fb01864a5c4f98a0313fa27fc4ee89f7081a131c1c29440a52f4a5c06182dd06ee510c52689d513d60c1c3fd8a811fdd510e1bb80c305ba510c4e989e9060e2e8ca23c8211d4d511639287550ea616942d186cf0022004c17d544386ee030c16e939d288639cc4e654439ce6272420684c728833e44183543f99ee0bcca1dc84f105a00744339055117550be03283d11db60ffc01783970c8e1934a10942f287628745128a1f144250f64e589e10cf6451aa1dd41d0ada2924a18c9d913de2c8e2df81e71646240aa17d32f00d24f740358717031e0c940e79162a85b288482a89ca9db7019432085ed26e617d476d806927ba1c5aa15d40b1465508e2b68a56a83b15b452853eb864a0c7c19c80eea7bb155c7e08d1ca71b287c9b1cfef13954d169d08da309660ff29a0ca511466295c67d8a14a6630ddc1c289dca19f0204867531fa68a1d0a8a2d14514b94b2e0618324a28b269c4988a0514b247a452f4f4393fe057c4f540bb817600f271dc8451169304696f874285a330a478942a7a5aa29720c6cf43144d0196153818d0bda44dc71d806526824512153c18d0bda0a9c89b83f71c7601942fa93410c7e189c043822b1f8218f43ad8e0d0d3e1bcc33582d10aa615ec2d08c1085a3054c1688081072a0bcc0ec5145a28a1d6c70651458d3e1aec910938d2525383695d8670982330443a088eb171a32345ca871b1426293c8058a309823297438d943111890a9e0c680650c7a17b49b992cb0cde19d435c8fc104c901960c685ed0bea38eca1680650c5a381c31582a718224c7c985936b118a2c5c08d897f13ba50bc1c291a4982350ac91b42d1995a05243359362854f4dcc33786750d3e095c9768b1d1252259c50089d7054e2952032ce3b285a06342fa85ed07a2383432b914507ee44dc03283fd266216cc38b942b27ba02e405e801105a230440d953dd85f6433c0eb81d31e620abc14b941b00da14ac9c2c0e709f54cc61fe80650aa64ce427d93310a560474292533182721c5ca1593311402296c4f6837d2839))) (q (q (ReplayFast.packedGroup 6 0x303a1acc22727810d5e7e091371666005218bccbd0e8d0a866768c0080cb1d646b1402f862e00bc150806506ae2a842a7855322420d640aa835b05220e5ca208756872f12249da8477005e0e5c2ed935328710e5e24493b508ee020c33486710bda17d21abc2a1005e2c4c1cb857b00ca0dbc18b83d106ae4f742cf938f10ce22fc00e88bb19be21442df867b1ef617921abc2a1005e2c4c229835723ea4e9c2fac5d328610d5e22982a1005e2c4c18b84ad15663d8431a83570e2d114e150802f16260c5c2f68629226e0d5c5fe439780ca0c5c017863b0c8e3d842ab835b0ce61adc1cb4065862e00bc03282a11606114c2fa8aa10a9e154c890803d010602040148085008222ec0a7826117ce1494334875520ea1c9439391d9005613ec9ac46698daa24f43148f608beb15ec22982a1005e2c0c18b80650bea4f742cf938f10ce22fc00e887b007e020c01488bb19be214469c85571a421c541b2802d04c219a43a98c9d0e4e388c4274d6f86c619d269cc8511ec2193464e884e99bf0f443218641109e21fc263840d042a10e441e8ad317164d322fac453054200bc58183170bea337c8fa85572862174c690cd390ce9337e2a68f6106ce18d417c94308beb114c150802f16060c5c2f686290c8244dc65c93730a9a0d9c17c9175010216ca229c2a1005e2c0c18b8d6f072f0c5c31d802f0c8e3d848fa864900ca021404193c31f82513a18bcdf3005e0a841e89185062e2c4c1cb84530bea0f449d38489162642b49c78cc08beb2acc2fa44539be60c5c1cb82a1005e461458983d108a617d68fa8cc088a737cc18b8397054200bc8c28b1307a215341b382f919810e5e150802f230a2c4c2bd839708a64eb424491f50aae22e41ad86730d3e1adc9ed4453872e0a84017918516260c5c6f980650caa114c2fa4b1384ea15340e745f586de17d455991f5117221ec784884e95671c542a68d208beb0f449d384890bea4e9c2a6857b19be0db413082670cd601b40bd8ab31f364e021cbc317230a15ec6f9802f00ca0a841e88b03072e4eb4325847d091247d47e088b910f6007c01d808310ce21fc45d8851010a16fc38e88c7119a23145ce8c29162e2a045c585e50d0e3704452859f250610346bf8fe7162610e425d8aae9b830b7c2df803b003e00c4693921521ce36a63c985730f0d2c0e17b8da8872f0c5c8c2802f00ca0a841e883970b7a1c541b283671bee19b40ab921f117221ec9748850872f37cc18b8655088a115c8c2802f00ca0a841e883970beb4e3c55943978af64fe42a6839706ce13ec17c92e71c310c5e8c28df3005e0a841e885ed0bea44dc18b863f0c8a37049d38489274e15340e78b03215b4e9c2a681cf226e15ec1ab836d04c2099c036817b215a4e1c9c050ad9172219c00e8cb511490d5e17c8357010648926e0cdc11c722c0e2cf938f160538e62bd826b0a9a50ec1b343178bea17b48c28df3005e0a8418b8e390c7a42b46e0c2f704d237040ec50ada26e4f7c2bd93f90a9a0d9c17c90aca7f347d49fc866ea7bf15ec35b85a50b3e4e3c79888bf1172219c427887f081a1c6c46688c515562e2c622870d181d0c5e2f69185005e0a8471c8317274e15340e7857b17fa337e17c83571172229466f8670a74f155c1ad8674862f17b489b802f0d6e16949c786711e62020c18b8bfc9c7317d42f691851be600bc150865707ea44dc71c826b0a9a4f7c0e7c2f7039d4e1e0ce80c09c7316949c7938705ee38e29c7c5a505f2055c8819380a30b37cc01782a107a22a842a785532242122423b815504c246149d393ad271e0d9417b88b9010648b29c7c26102aa2a841ac8291289a4e3c2ed9430a89b05548dd922d1f014e9e8c28065005e4484130855302aa153c23b8df305420f44328944d06ca2f9c9d386f3052d5136550835905222acc2ed8e399c8638e40094ab3917221ec4288867109e1c7c0f38ab2a30b0194017912104c22a8415085ed0bea51341b2829705ee461415f88b911761c741c288d10efa0ebaa26c3590e2d4f2e10f82bca69b303c386860e9c0f153c2a98489029e01b26f9c02f0542381c8aa934d279637cc17b82690026501e0aa836ca79718c431993ca9be74f749a6802f0ba637cc31c8f61278647d4337857b27f3501c45c4df3a7ba4d3401785d300ca0f446f993df8af62bac9fc4df3954237ca9eece0705424f7c36384451b4610a29a6c02f25ae00bc8aa934d0c4e4f742bd944ca89f15ec9c089592526308c9118f92a89b2ff4a1dc2f927f322e400e88a522ca2e829eec02f22aa174c9a68aa12242010445c803d114a098438f8671118a1a7c58b852518ba22fa9a6c2a10d8e368c9a653c1896212d431240638bae018a9a9c5d704c60894009533f848a0af2979d3c113b13c2642881e722dd37ce45c887b10a222ec00e884f0e3619ec78488c69777508c51041cf84d20db2032c065005e0bc415083d11be64f74979845709ea14a4392872b1ec20fec9e183230e2e47d47e0806b039e081443f808310a222ec04288bf1c3218dc32480f30ea60074206869f0cf62eea979c02f05e22a5c03284fb01c630140178df327ba0a8499f8f612786155c9a993f925e638629fcc59d07fa047429053538af63f0427d80e3180a0bc49a287170b7a09d443f88511176219c43788bf081a38fc4308865173a) (ReplayFast.packedGroup 6 0x154c4d08b0d0b7e20e427f5483918e23145af945b162e423ca40d2151b5151fe598871b005e09eca3d85bf119a2aaca2c88c7173a2f34468877d172a1d0434f947d28fe046c985816b13b951fe2bd930ca8fb024c04a83b4a61b154c900892b09fe32b4986547b805e105432a827b0e821a7ca30c57b154244847a6858728c109ee13d8b78a8f300447c94497892e182aa3bc471099e124aa3ac0b7064951c61548672a8df470c178945786ce0d940a7946484f709ec975525f9e721d0213dc27b139615b44ec508f8d0e497a13dc71b28ae23344638b9d16d651c44d18a2528de230c0f2827b211d51ce07a811ea8e351ac4638b9d1f46516c4668aab042616fca2c8bcd1b5123e62ec88f8a8df233455582130b7e51644638b9d179a51b62c5944ea8d715b44c34da98b1616346d4421384261ab49215469890a1792a33c0950122085411e546584c201b2a31c6790bcd51861308f19151622faa2fc8d10efa51761c490c4a8b72e7434284811985516601c80370c1d515e20a8e1ea8ab11c42495209858e4822a29c05f0f12213453684c9030a16ea41cc3d1107200baa28c2851035513e2c68f32a2cf0f8434285e4a28b0e0c185503f9d2620d41f1492b81c613fa378c2e71f6a0cb40c380ab14e1105649584150de2451277fc79320052cf62bb85750f0d105620a8a4f1256295435086f11402296c2f8874111d623a46468b5f102a36b459e8eff03fe17342ff867924153bfe5008a5b14aa267c49489ed1ffe173471793072876121433c816504ae19c433a878f08ee1fbc36a829904b12cf620a8a4f1256295435086f114021d04475880b1fde275a58dc53514c91e6e0ff85cd207e17fa20acb3d0de224ac2f8879b0866191420a871b118a2c5c78288c5162e2c6c3a184a10d3e23145408b17118e20545af82e71f4e3bfc839815d2882459c35086a9143e15d48738980a2cf27545a18a4c9dff0b9c4628a81118e20542e693190bfe19c4337820103f2095c0e5847106a2020c036813905ea037c5be80c096df1714305441593fa27fc4e386a116de1c7438788cd118a2aac58b8a8108291e6e59e86f1125617c432b81ff0b9a17fc839944128421e6c68bd36f14a11e6e0ff85cd0bfe1c6c33c85099c6e231a004c0090f351136292844d0a3d10564a3897f13fa271c3508b6f042a3fe4873873f0b8a0cbc3088509093a1052553cba316be38bc5538ad6967b24ac3788d17167925563c289549a2f35ac2e6871b118a2c5c3a08f571dfe231c5af8b9506fa38bc33c8d16967b1bc44fe892b163e27fa495c6f10be21734347892b167a17fc10081f9235a11e493a8716967b297c502868f0b9a17c44f882e106fa17fc52e89f103b62cf2495c68f0b9a1bc42f8892b0bfe08040fc91ad08f2459c67b88b8a2cf17c4495868f0b9a17fc10086f103f218fc8d6847922ce51347d98cf7109d513667b8866a88303ac27f516799ee20b2495c6f10d1e18fc4958a5b13da2804170837d0b9a459c68b501982de406268bc81711d60d243a082571a2d24ae347863f0be224aaa1dc37d05c20d22838c5c720e124ae38f88c5162e17343a0869f125517c62f8802ea7bf04e49b446f18de21a5483993df029e4fe617891c31bfe0daa9efc6f10d2e4f7c33c93f9149e295452e8a5b13da1a8452e8b1114ed4fe633c871d118e2d7c9fc8a5f287329dc4f853f98e3a231458b87430af644829efc68f0de14f760728342a7034b3450a52e9881a303c30784d71f353e061cf839d00223e02966c56d140d44d69c08aa09f030e741cf8f8094f74ba453d4f8181e63e047c992cd12b142b62d190669eef28542068a329c73239c338420f85f2083a378c5cd0de23ddc89a826b08f238e498d819f00264e2271cd13504d611e42a68471039e42b471c4f77805e1bc47bb85cd15424f740fb9120a7bb00bc98c808501061b549edc67104c2448298cc479079e19bc259826a9f3f10641e7446d8aa6153c0a7846d00d91bc631f86f119fe4c62378c5cd216a4d4c31f802f1f3e4f6c9e88155033e073c9ee82f11706416c37853dd833e17fc90fc8e7243e080a9edcf9f0b9a18fc01793db05e217fc10081f927ba37dc378c39323864b1423886f109254f762e690b526a600549c453db8b9a249c338869f0af62e827cfc63f005e3e7c67f85cd26a642d49e885ff02aa239c5459121052207dc1b582f911714f460088f809f3f33fc7cf53ad89ae338a7cfc5cd216a4d4c31e863f005e4eb42e6871b0bfe233455588e7151619c434f92b901e6004c0089283109e3e7c43f50b58d7642d29d6c63d0c7e00bc2e693ad0bfd4ed6292810d0a854eb69a988e70ce21aec95c9386a74f17bc2925387802a002c8a5535388ee1ae4337534d89ee13fc0748540a5d311cc04252738ada297a926ca5113b2296c96689eea44b21ec43388b9259a213a90fc29106d1461600a81550ab131e652789d7148e31e44f65173870a27b283ac4c7140d3e6e10a89ca9ef71ffc3e54f098d6e299a711c21f27dd37ce020803d0a4510063148635080137065568fee9a7349344e04cdf93e627247f78a0e96270ad41588624927b280c50a8a5114662894206858705ce49ca334c537180917d62ce85a1002917b62d18065002912268b993d088a730bc4d9402f805e0f1c1e48356872f4f1c32c435b89ae)) (q (ReplayFast.packedGroup 6 0x23ac4748d37191a2d7c40a8839235222642b9878f0ee21fbc00389ed09fe24ac075818f18d611c40368df51172097c2ed82f32095001e3e282e1260e50ec3d180b1028a13a403b800704b1098e345827b0c96284c2828a5b149e105452385bf1a4e267c4b389292442528447588e91a6e2e346468b5f107246a4a3d826314624d348058c0f1fce27b435684e30ae640f43c587870ed21e4c0db817f117244d470e8aa084c71a2c5278415148e16fca5088eb191a34dc41c947b04c6518445c86e9253d098e34582630d721aec9e8819f2571098e13d841524421a2c52d94a111d22d7c5278a470b7e23ac6468d37107251ec32582631172055c55091b523ea2da49c4847109a20b5498b935513da528e33c8a76a94314143a1549f8a8213da94fce43253e22e46fa906588f24192a4ecb8d191a2f0c7f38aaf0a2552663868aaf0c1d1ba60e786e92923055471942638bb609a456282f71c6a19c423b80670cf2448456785a103b601f4131547b88f2419463553f9812e02444c5840d087d4fbe2068e3ea62f3184a3790c900da0d84a2093f9005d48863459424a14715dc0f087871dca1e847fdc30109e51a2e5bc85058d16296c20a8a47149e16fc2bd827b214648844f6850514020b847fd85532402153c09c847100da05240a688b91c6619e49514ffb949e09b44f68a0105c2267c4b389290af615c42a9948102724c5c474450593da296c4cf8967125215ec32591210d260b5c01794931ff60dbc14882df02d64cf43ff880b0f46141418391871462030c105911128354886851857b04f6192c20a92210a9e4f0c2389484a4431a2c52d8415148e293c13685710ae616342c5899f12ce24a4a40878711d61e4c64686ad22e3086c92150a38d165092630c69318c13fee130820f293222e27afd47b0ab134061c881fb05e20c7a44cc6871ff51a2e2bd827b0c9610543458df51132340470f48998d1637d433c93ef0af6105413d864b045e2264680c5530a9e05d47b084fe9133057438d88c7173a2d7c44c91711c5e508244cc71b118e2e748ce88c5162e2d7c7af92210e760dfc2c5858d0ada15c450f894f130e2c8a345d3ef0af6105468092870d16154c2a7847100da05240a68e3310a11a2e680802f27de15ec13d864b045e1b5ca4d9491125a25ac5288a15144a280c2df90d50e36231c4628b9d22e209fc7af82e103c21e84772848511321a2a7afca25142a29442df90d50e36231c5ce917104fe2334555881507be280c4d1896b125a1b5c2a2858b0b1a3d7c2b594031dc13d7e38884dd214606e40dd92430d5a0d441a4878d02c63d7aa4dc5530a9e11c44d084fea9231c6c2b68a1f129e261c48894829c67176c9a98e3300254a1e00d85d9250d4886484894712fe520c4fe4e338d763cc2680c02f27de15ec20a86d704da524448e8993149227ec38d88c7118a2d7c58b85731c6634044f38e2f0ae2394a680c06b1a024c32719c41524422922635c5d908f20f3c6358e32a92315ec9f79491005e09ec2a9949d293602dc27f549ba4020b5c033949b072a5262a4ec06b261a1a7c58e549180ce4fbc2bd827b0c961c6c46388c5162e2a04a48896b1346294451292e3140616fc2c3858b0b1a154c2a78cf30bde148c2a1811705ce1d048918e66a9231c6c4628b172443480413d82d700d61054325949d0aa6153c0a9847724425242a4ed3591a023c62a4dc08102b2154aa4cc1ef04be0a5aa4bc5d908f20a22a3ac2f528e94fbe2bd93ef0d264482a47ca4922e3294450a917114494fbe2bd841529264fbc55085530a9e523c428549588e209d29f7c57b292609ec9f78aa10aa6153c433948f82aa11dc82c53ef8af6448413094950bb60bdc78c948f27dd52562bd912104da524c5508031003e00ec45d858b0b1a1c6c46388c528b62c5c2b98b22a927176423c9353216a4612a48c4d126a9432617890c900d9412e78c93ef0d3e412aa47c69f2917082c57d50598bb642d40094c6187220b5c13081fb052d09ee13d8a5b18c219e44eb8415148e293c32a8df5284a4c2482c89eca07f0b7c3d14c61882a09ec630903ea53f390c45c85d9253d51860ab82f915422da41b685a104ce0042721c5db05ee390a81fc9d7148e27b40f38a5b22e6267c4b3892919621ffc0b54c6184f6296c20a802f148e293c4eb865529162c6c4df903f14025184992484d80be1e244268c60a91b1aac209860a98c329b42648c60a8c33d34153503f8b7e51843a188eb11de23c469b8b8d10f21df47d18b1b137e13ac4cf8929086606bc1d883891e9a28c47df873900be40fc2f25461a8c21a7c63f548b84f65092a44caa311d551ee13a8157117129ae4048fee899f3e8c535908e84f7105432a827b099e51ec33c8df514924c2466389e6a8f71c744628b170e86105426794890e3a231458b811b28f627ea7cfc5d908f23e7aa44c415099e09ec017865516361c6c468877d118a2c5c4dc8a491efe27eca3d8742a90f277485889c6a61351040759308899f133c5bc5485a88201b2a3fc049047d514e38d88c7118a233c5d085730ae22d7c58b88790d561ab48479452899f105432a827b092615eca3f92df0a4e133c3498553134213ea267c4150caa09ec249947f14a2133c4fe83772349133e38d88c5162e51ea249c69108e2133c1f88492a8ff09ec2bd947f0d26) (ReplayFast.packedGroup 6 0x3c7c50f481b81be52bc0c7432784920c9a29fc64b0d6e0bc40a7946f2192440c134845f873e24dc3a890ad0af64ec400883ffa50603cc45e835b10fd05de00386b702261bd434886931bea1bdc33c86551036386c49b871b040a21dc027853f07fe11e40c7855702ee52921ffc3ff08be29f4217487790ee176423c8677201b373c3a949378b3e1d4243bc0e5118e23145af8b8b26b60bd40a680c10aa603d4085857b285645a4287920b25f1206e34886931bea0bc41c990c9103646fc9ee832488a7528c0364113800e1adc43b845300d2019c94381130ce252cc325871b118a2e2c1228e330b4a150e6568552848b4d6c06f941126b60bd42a980c10af6167c07a942b1e3e144c8068a1e822721dc2298067250e001c35b87150bb629f42a1864b26b6037c0a685530aae03042d2859f0cda004416a8f830e9a0af412294b50225150e2a1935b01be4eea2a1c067040a195400380e529420c949ad81770e36154c06088c7119a23142bd80f515562a045c591911e3e143c50e8a1f13961c4449b445390ee00bc003845300da11c4a2a86fd2325114e00394750e3623145c58a8110ee1adc78c94b10b7a17649c68a7d26b6192c0fd82d71992150c9d090ab225e15ec2d2801104ba0af4105935d277a50ac2b682e708a542ae9ad826d296e004414c93b306de4eb485589b2a75b1c6c4678b9b0f3a23145c588cd155630a4a0e938128564fe4a2c93ad18020d6c0c584a11e6552c635b8f1929614e3600386b71e3221dc38a85d926b61c7c1a188c512362a045c580b70aa615ec2cf935d28ee4e32a5bc5a51ac951d643b8007296651d4309806d07321c54238818f268551d635b8f1903f652d49a986710cde4fa41439474a96b0cd42ec92b501b64d6aa59c8772966287c4fa8fb3139552ce43b9476a9634d4c338866f27d20a1c142947588f24d6ca3a80110b4a154aa3bc56d22d121de00386b705e251dc0348067029e51bc8649103073e21dc1349135295f11e49ad5477800e52b46309476a95b00bc35b806d08e2515443b86fd0ea551de017865528ee01b400386b71e3209841c8947b15164d6aa55c39f2642005400888bca95328cc7bf89f6a94f042c01e54a586860c9aa51c471232548ae3a6922b0ab152862cf852f1be6042c226549181ce2d3a14ecaab11621a94921829d0dc5456633e878722b20c2477285e309e5522e0c784fea9073ef427d547b84c2083aa29caaf177d4d9e4758746a6ab055c042532d8a6a13da991c47901054c5e148828d049537fe2df8c5e9b4b053c6ff90c8882b0a2489040079b4a001c52c84151496297c33d91f9262e331c4f853179b4a001c20a8a4b14be294c2df91f90c9e4c5c4e181af0e36231c4678b9d173620e49918a350ada289c7a79156a64715b47a68a26a62f369420a8a4b14a616fc52f800723f2193c38d88c7173a20e458d8de686030c042f44eed84d207626d2c007082a47e43278da5148a2c7c5214da59b4a29345bc8a511242257c4cb871b0cf6231c4668b5f1162423c2da85710dc21aa46d44da5a6de1c6c6508963124a266c219948328a530ae7768a56909736949ca46f39442328451244c9945e328451941c39efa50ea003c0070992192c50b84151496297c52985bf14ba1c6c4638b9d235220e4468877d119a2aac5af86f31262269c97684eb038628142b98377241619e4343878b0f52212c4f882e1111a20647b780a98152034a425d34d09fe24ac2d080eb1095070e003841514961bcc2bd84c90c96285c52e871b118e297c52985bf173a1d6c41c88c5171623345558ba316be25bc49889a7185627c41c2903d262e28d46298c0f1fce070c27193cca62f16742d0929305aa1aec13394a31f071c1c7c186729857292c52e871b0b7e4bb44668aab125651ec996484b98d638cc45244c9882a1954219800713b6297c379857b1496294c2df8a5d1262269c36b8c2b0e4621d446388cd173a2e8c55588391f46379c24b89c3163614d44f8838503ce0c2c06184f8892f06bc2b885730b761e2442584c90936125a602c535180943562018bc2a1471a44a4a46f3800e10545258a5d14a6297c61588dd0de60dbc86a932f21460e5439d86792402153c0179275261a13fc495869f0cd6199c18e88a52916076286ad1210d26524c550855329222292379cc2b11ba205c0038a5f262e28141bb920b0cf2428c2a981390de64d9c4f846f38a9e11c42a99201005e4c34379866b09fe24ac4d093231149428e20a80071496297c61588dd140a482c343868506ee205c52985bf14ba25bc49889a7144e15dc3c587cd26aa195450b822f07be435438d88c7118a2ca49e490a303d54f26176938983760d229aac64b27914c5e0038aa12402229413482f716060dac0cb814f244337d47194c2b800e30ac52e50c385ee0daa825c2a90e0d2c862f48b2119613bc6159836698870b843d046e9973a2e8c77888188d170b840f08c43103114161808b3889d32e7440c90c30bd109ee1b883ae84c7161c50440078a0a105413d864b24421a2c4948967133e293c5238a1314b616fc69382631402001c518840d0e8623ac4748d37171a32345af8815107246a48058513113215cc9a686ad0f1227b45368187260d001e3458263140209ec3258a130a0a296c5278415148e16fc4cf8929244213ac2a285030e86)))) (q (q (q (ReplayFast.packedGroup 6 0xd5c66a46ff94621bfc37a864b142610345e1820b057a09749438a7a8dfb1bd4003802f0dfa1dd243bc6f5005e1bf435b8a0114b60ddc5d1881506ae515480688770b4a1d346ac8e33117229ec4eb8903125627b253dc6fd0dea00bca2a864b269a0e5453d487786ae00bc35b8876a01b167c2a9930d27bd3e4e173881909c2138c5578a710b1235fa785c99727f2260a69dc013002a2142699c59f1a7634ca194c60f06521e826d2ca3317ce270269dc937089a42b489786c5273d310e5038a0913be135c6214d338b3e24dc856912f0d8a4e1c124c59f0336065c124855897cf06bc8ab4aff940627bc37bc37105c24af2124c44d274d044e1248df50dee053c00386b70d2619e4089912114fa155c2d2938f08f223fc69d8c2291ff0e7472180828def09246fa815d000e1adc37a89370cf2044c38d88c716be1d442bd86f70c96219e433920b22d1219e4fd89fd0b7e521a37bc71b118e23144678b9d17462e2c43c8e790a8624b44b58a511492280c50a89ef279e28cc2df8c5f19860b8490984e109c607841ee8a888a87231c5af920b118e2d7c53b89dc88bb2bfc1ff445388ba13da1ffc6f70aa5092608980070d6e150c49b824907fe192c1ab87510af616949c78e330e3621fc01d887b10ce00c4428801f117e22ec46388c5070a0b7c2df8b9d17462e2c1828f6f242646a47f381e102de3de45444249800e044c124854311fe0d5c2d28e330b4615ec22f86b7126e00bc699864b27b238cc103839506ae020c6d28be708a536961ca86b727661d4a699c65509a21c6c38388c7118a233c16a8b5f17462e2c43c8c231cf2369247fc007214e150e124802f0226001c35b86fd0a860e5447f86551a6615ec2d185a50b3e1d34719871b118e23144678b5f17462e2c43c8e7906ae515453d8da5184529ee0418a7b00da038427f4a7b8dfe29ec12e933e9b4b00448d0895901e64a0c43f803110a2007c56b8fe7181e40f480081e109c61d82699c5430dfa092401780070eeb1adc900855328aa1dd247fc0070226150c1ca8249005e192c47f85a30b4a38cc103835727b23356249808314f601b45f3c14d01c213e40be8535036529ee12e926c91ff09242498543005e001c35b920110ef154c3baccad0def4ce427f4543800e044c1ff822f0c96150c2bd85a50b3e38cc38d88c7119a23144678b5f17462aac5c588791cf24e3c1ab887f10f6219c0188851003e22fc45d840d181e0e1416f903d0b7e3f9c30784e3060a06e49e645438d6e1b5c89091bb292609b478c82610ce219cc66a85bd08ee0e7c611871b12b203cc9c392830022445446388cd118a23445fb838510fe00ec4288b9d15562a043be8c012352461c1d782a50ecd0ffe08980070e3e0ffc463912117464e3c1ab85a51c6621ec428884f11760e1447f453fa14e168c268445f80d201ac2294249800e1adc124845f0a7e192c85385a30b4a38cc1ab935b00220b543838f8309a2097403484528493117c29f864b0226001c38d88c7118a233c5af8ba3171621e49c08249225e15ec2d2859f1cf238cca158fe710ee00d43ba835726b6028424b942125ea0ddc39d86870ada278456b92a12001125e528835b14490d5e2ec847906ad092600386fd005e1adc3a69455240209242a18e328493001c3a681130a7e192c22f86ff24021bf401794550e36231c9c088d10efa2e8c5ce8395296e125c9ad808b26360acc1fe85530b7a371c0a68cf300da06c458482970a76076c124812f28421bdc5248ad114491bde56b8ce088bf14fc32580070d6e1bdc38d88c517161d4c35b839d073e38cc22f46f78d6e1bdc5f38e43295a053c7858267225e168c2d2938f14f52f9e1ce839f0e9a38cca49913526b5206e0ab8d33041d1bde35b8f1904c22a2c338867308ee0c9c1ce839f26f914fe089871f118e2e8c29f88c5150250846068d6d28ee3e6a29fc1130e3e231c5d1853f000e1adca56814f0dee168c40d80071b4a1bdc9c785a50b461adc5f3874d06de3c2c133801512b23e4c42888ff85be23fa785c6710e2a0db26d2ce33073e073a5f3c0070d6e1bdc2d185a5271e1d345f3826714f700549bd481b9f021d4a37bc007225e2d9c7c0453f800e0ffc35b8f19040e0e5429f90ad0ea21d4c2d293b326fd14fe00383ff072a1adc78c820724da097424b85a30b4a308c00a8f0a892f48049b2912e87ff001c35b8f1904c22a2c338867308ee0c9c1ce839f00224892193cab3225d044e00386b702260c9c37a8df50d261a44a2093091b4a0de47b083fb0cee006c8064327822600bc19394410c9600bc00383ff00d611c4a56948a87ff1adc0368c61269a167c9864327822619542498327261201b2193c00702261954017871b119e21e44668aab09261adc1368f19064e2c6c24984330d6e1b5c27f892b261a063c2bd84791cf221bc45d801f10ce21442df8496864f3c6458d946f23860984a3d839d073e2a2c53d8f931e9a1c7c43388bf10de03fc10a88c502ef2a041984133802200541ff4113800e1adc08986f5126e1c6c4628b8b118e2d7c5ce86910d2637d437b867902ee192c29d853f2702523c39d836f0266006c17981f10bb610b470287530ea2169403e94348267206c49b942b0ea61d446e7857b0b4a21dc07a8133036605f42a6814d0cee17649ad4133866a0c9c09948779afe) (ReplayFast.packedGroup 6 0x1794677827f22f943763098a4904c6295c5019449018d3a0ea44873e8c27098c06386130c9a508474192f49a77004469d4e83866e16fca058a6b09ae2eec33d93529b434cd468c4a6b9442281c263867b081a482c46e88df1a6e34bc64688b116fe10fc5e18c5503b6010c6d04613a842098c30994451489184e13185bf285a184c33d920b11ba202c8c885bf09ae3a0a309c9d50c2629aa647d3f513fd24f697a856d0de5098e06386470c7619240298bf904c627f44e98a53127a4d8c96f811b026e1d0c17388eb1016465249ed2eb04c7031c5fc86470c92014c31d8263142e281449e9363146a10349ab8a3513b604dc66282e7042a270c44b80ff21b924f60638bf925da098e06386490c76191c1318a15127a4d8c519840d149216fc64789d8927b098c063863b149216fc32393451279098e0638bf90c8e1924029863b259a4d8c13189fb25c2046c09b934884c7192431d86470b7e098c4fb89c713e61034647426380a6046c09b93ad245e098c99289b0a75b27344da93a79efe4e7e5cb8feea45f10349cf89ab05ce48ba9cfc40d0b7e09129c7c587264904de07483390a6e04da9bfcc9106614d8e294935a995732ac44752cd818e191c9b1937f284216fc32492cd271e502c26b912ea71f502c604c40d1811323e5de8c8f1889405680a89cca71b0854199537f818e191c9a25365823650829a2d34526ee154a9b1c0c70c764bd2448c89118014d7600c8110a6b714749a2c5ef0a9d0c9e5018a15064e2762897ca07064e272a063d3450be2031c003912f0d9a1b3c9e892010aa6153c0a9814908e222e403681f71e294d4e9058e8311b94d160638a470226295452d867b1402154c09c87f185ce0ddc3f8920a9b2f0b143528d96a67f1fac7be5309840217fa95ec9ff18da271a950ca4d253f3fbc4ea527193ee2f9c4d744738112006423981590ab11db64ac8c1723410a6e0528181875e0ec414d81810ed9489624094689f67279c2df89e89c130dc44f543d38d9a3822063d22514a2031c1e9864513b23ecc5015225a44a031c89780070d9e1b342e685f124e24a7c2ff81cb15161c5c0e692a0a4e300548555225800e031c2f8811324e20ffa32bc28515150f4e00380c70be2044c32b8497045e44bc36786cd244a0f4c2f880070d9a1b3c0898657092e489421588f90b9a42ac94f85ff03e64a868d98080a53f41cc32e81490aa949c63af926d9aca1d52912c007270e092490083fd276a4d1224bd49b03fa3c521e9ca1514a228cc2068a57098e268c4b5892d144a1c6c93888cd118a041407f810318522aac5c59341087e125c1e980470b0a29c43c0860f0b8e1d82103c5cd040d46ee79893b7010542ae009864f80224d62144c477051104ce8398a7a818f04cc089864f000e42ac52b892d12d6268c5288a49140616fc8dd8a250e36233446288d111622aac5c592250d3e3c34921860b05ce36b410d8c9f1466135c2098411155e3c7c2c480c714d9327e64f8754a44b1c6c46285bf126e114a8ddd0ab1406044c3278007225e1a7c38d8a51149216fc4d1896b125a23344628aab1502182c20191bb1466104c2088398a377149c9d0512f82661d44003492f88ee24ba855c11321561c6c46392eb173a2ab45e6856d177650844c391e8a157001c09990598eaa39b66b2845c993f0aec124844d23ce002a1ccc2e719c90a1e5498287073104d68ec8191033604d2556c91d132629148f489fa924f4684006920a818f031c33f8c5f04ee1b8a006c011002600344284613a5f639b2229ca03144a114c51941338ebe044e00381330c26327c08989270c27044c0998007215617c452d92ef0c7a18fc3094327881a09167f78aad188904ce0898007048a44bc2bd85a30b4a167c8dd871b118a2e2c31e868f064e416409951bb800e18f431f85f10c2544be0898927048938365508080924f001c2e686b70ddf1a3c9ed453f8b9a4d4a122c007022618f4122845f8b9a1adc347845f0a7e3832309c59f0b9a1adc347912f0ce1091600390ab022618f431f85f10dea1bbc2cf85a50b461734338866f1e6211e4897871b26b623140088b8b04ba184c1228926a25f4d3449350ab800e42ac8975193a78a27f2855c0072156044a864d36313e942ae2f8900ca14f25641be91a0a01b1adc3478a7a9ebf15b44f04cd58aa613fc0cb933894f7173498d82078ce2072c2ff4113840e044c0038a7b193f3564193c3270dea358a193c2670d8a0e7485a83270ce531ae6ac86c5073a4e3c94f4a7b800e44bc0898007040e0e741cf93d114f642b220ac477082929ee0038113040e0e741cf93d10dea11dca498f5e90ef1b143a946ff85ce0df46aa46fd89c6162453842078226296c10392ee88a7135c17387a0840f044c50080070d6e081c85384530ea510ee1bb8b5f102a482c1a486790875114e08980071ab2168c2bd8d3314621adc52d8a47149e267c4b38929055a0acc2298809104221844478fef13ae192c5098f83081a303c7f386791bea15c45e184e3266e057410c8a9f0ec2391456782770f0d114e08980071ab20acc15685a30d6e296c5278a470b7e2e745af8839241619e464f84531f05081e00381130d6e293c52385bf0dea00bc43b888f0dfa16942cf874d1ab238cc37f8655040e510463587759256020a103c6f50b4a38cc0178395040e)) (q (ReplayFast.packedGroup 6 0x184c063813513fa2944535864d278611ca535ca4d148619ec32989d32416238c3be917b180a26ea309c0c7026a27f452986130c8629ac0af89e894d7184c2f8845b2882098c9cd461384c604d45288a5308b629344fe80c7148619ec30989e902be38bc32688d7162e4d8c608461388b64e346ef845ba5d604d606381350c2617c499a845b04c6031c09a86432622098c06393530269235646a9186904f295c16689c1254a209c61a4613818e04d4320861326c6116c06381350c864d92309c0c7026a190c320845b04c634fa124ce3b087d04d60638613026a14a4535824925ee13da535c0c708b6098c535864d261d29ae063861326c604d6063845b04c604d4326931104c6031c09a864d1cc2098c22d80c7026a193430985330b7e29ac33d8d6b28963454905837711ba34dc41c84fd01862502535c9ff13aa27ac6cf9146826b116c13181351406295c5248a15146627bc263837114d633bc4478895191a2e8c42288af19624d042f186e094d7184c6768a6a826b031c3098a6b04c6194c117845b026a312c48e895b132627ec50689e7145610341708ced1a5630043868e871cda1c9482c4e8791ba235c9348585201139b64fd8e2f1b3f19e486b4ced8d3e33b2695c4c713f6264c4ad891d111e22546468b5f108a21e445785731ffe10e421f86e509061e2488682c508ba43d40bf8a6c989704d4063861314d6098c32984eb08b615142df867b1ad6312c4fb891512a6278c1be873b11ba34dc3d187f116fe17941de80b1191f07840044c4b8cf6312c4f984c719da1a7c6474ced9cda1d5a625cd6b0cf616fc90588dd11be235c69b880b191a1e8c458829d10264674a2c84e109c6312c677860b0c1a40144ef84130de1312e46e8d3716fe19ec8ce88d710261a7c3a88727189650ec0f081e91d0d323e6ca8cee9897237469b8b7f03b6237c4588c8d1a5e19ec2df89df098e3154206843f057e183c0218d9e826b184c535845b04c6291450889eb145e27fc1be82e10b7e151409a869f19de223c44b8b5f1746205440c877d0ae640f46588fb52876138c0f08180826b27ac0638a2f13fe0b842df899b12c624943a887570e4e1c946478809104220fc92a8c1d137a068c09a804318963e746724c8f973a20e466a4a6b84c629ac52b8a49142a297c5198c53881a33b45e34a6b88b635ac1318c8f14d629145068a4b14564eec67693d90e1a3002535cd6b0b7e29ac33d8ca11262269c4f88a35142e38bc20688dd171a32343d18c0118a6138427186a3155e29c42c4851294d729644f592dd06fa1d0c2a988e9027248c2309c45b04c6031c3098a6b0492193422680f5273a4a446958e60a5234a445014d2b9ad6512c5dd867b150f34ac90542498492031a535c45b1ad6098c0638a6b0c9a2a1c5018a4913b227bc10a8ee906552a1e063864d150e39869d68a44950f031c3268e610cf615b437fc9f513c21bfc4e54a6b84c64ed497a845b04c62eeca1085bf14d60ddc33d8d6b1222261c4a789e1140e29e43f888dd0f3e411420b80a502c20f541ee8a869cc316fc4ff92fb13aa39844f5499580222142177d2f50c9a34645dd94210cf616fc326920b11ba34dc5bf85e522ce0f6417789e305c22eaa177cc8d0b7e516426b87a305de0b844e2897b0ade265268cca21287a27d2621d2f5281615b449e4a6b8cf616fc90588dd11ae34dc68c8c42927b29ac4fa4613818e184c3268263018e4d1449e53d99326256c48e874111d633ac934493da76a24f46f353cd9e8629629e2c2b704594ef652b86a114bd4eee52286a114954ede5018a2513823d144f753b5949245f4512461388b6098c987445b818e184c22d85f1266a098c22d86130be251049cd53b38ba216ba9cdc5f120e6081a22dc613018e116c326939b27864cd627b8cd50e4a1d52239c0c71c364cd43269441125611cc04083fea737116c309938d818e19349e180c70c9a4d8c131944108e624ac9c6447391f211cc215445b8c26031c131865327364cd422d50d7805e13da22dce1b27660f4401783f107ce116c33c869d052a0a4c09b8caf117e2144427886f105a16fc2f280ff05ce085486b8880a76714cc27b53ada88a27ea9cdc6131bbf098c3298ddf005e0fc41f3869d052a0a4c657938d9c3650c26efc263018e194c29984fd01c6386ca188d7106224c9a309c0c704c6184c9c68a0314ae190c4ec8641142a17c42e682cd042a3fbc40688b116d608dc0ed8ddea71b098c30980c726a7190c2b692cca6932abc308531981064e6a966d42d13e9081e2e685ff263208040fc91ad08ee081c67b8082840f1b5410350a5991a2e3450c85872015184e30992cd144a4d24063864d142a08bc52485bf04c6295c99a8a5f0d4225ac4968a0305fa0b9c8525349a59a29241318a570c264cd452f86a11406031c32989d90a5a113428e80f508062f1444b881127194b363099335259a4bd299ac0c7266a1934124d35b0e4a1d543a88249187a0aec9c35335818e098c329852d089a1474425841917621c5c39385db27c2246a966c26317763284976522f87be285a86ec28b051a0c926e0cdc1192d368633d8ca1144e368450b4cbb98da32ec64b4c8f991e2812309c263018e184c5248a2522fa193486e517d946616fc52b89a312d624b450a83df0f2a4d042c28589107e20f45ce8ad315a2) (ReplayFast.packedGroup 6 0x19fc2638741164e1a2c47688ef128625ec4d688b110f206bc37285bb1eea0b14a27468b8d4216fc823867d0cfe0f7c3a08b2711d623a469b8d2f15a23db473e868aa29704742a94ef58e823bd47da513186724e6a695ca271a562812254c70b09521342608cc1113c52fae7e48b9724a9114e3df8144888f4e7c2298beb088e44c4394935b10962ff2898c453018e1cb4296934508a534a64e193a713b5111e9cf8d29088e3a165128e8513dd111e2298beb018e111c2e692010e2e2b248a581cd26b134a60638beb259a111e2298beb018e14b4396851f0a3a03d420c8d290eba153c2e6871705ba02f46f981cd03a617f42fd84470cf21a5c32e87572262093c9ce9291273a4bac9ecca8713fe271c9ebc3851f97085416688d49a53114c29680c70e5a4e7c3ac8d2914063f2c5124d2988a6147c07a92ed0ada27d44888987129e34a44f0514b817e02f45b4914aa76b0ff4584539f88a62fac6e293449893138c62451c183f247029cdd0a511e6281a852c6a121492a660668a98a71f41ac4ec52cda59a1f0a936c21519ce325a7e7c5fb1b67076c65847c38b9a1a3c2fc85fb26e63f3a302c33b0e6d114e6d98a0314a2289451984d708a6297c971874311d6202c5c6850b0822104c4d1896b125a0e62229c0c717d636cc22986050f86295c5288a030b9a48049368ac913b2076c1668fef042a20349a9cb6b046d1f0e52b8a3314061f0c612c1af01fe323c407880b1736208c091917b076a010c4ec82bf184949b62e6938e8f874c444e04605957a1b14361926d1845114e6d98a251466135c528896b125a280c2a289ef05c2114c52f92e30e8623ac4748b8d0f4620542b780610b8a171c7da80ab0f85114e5f580c71b6628944f78a5117f23a143998a57146643cc4e085390b9a28cc50189ef142a1034263837124022b240ed8cb110021fec60a8a8108a618148c34db39b664baa71dc5cd0d1e17e42fd9373040207e48d64db39b6650842b68e3aa59b173434785f90bf64dcc0fe81f3235936ce2b68db317d64d4c0638bf90b9a4b349c7c1ff24022b229a9cdb326a62faa9c6cb33039619d29a9c9e11432281c20689f5018e2fe451090752402173494fc2e106ee2b240ed8ad724ca20043ff8c1511ba1b6c53b4db3818e4a7c2b693530a7236ca9a9d23113e94a7ea10929f018e046c9a9853917b138ee71d8a18a6a715b499aca19144e2784759c9b31f923acc5de5311867223ca94fd29f28414c3e232846720c612cc980d3030ead4a7e5f5929f0ada4b9297ecd650ead4bee0be819103654bde0e685fa9e770ddc79d52e5a85a48c4951c33b11e54a7e3ac8755157a1b1483b526d8eb249b2918ca19136645f67bf90d7972e323a6d9c3390e6534a61738d28838b202c1738d810f460d247c681c504360cca647c2e715392fae5f58c8f140629445128a571b663a144f78337067227644e0905fa73e45ea742ca0306e23d144e0833b075136ce6478a49144a280c5f580c70e6640cc4e08db31d0a0b9c52881af14ae268c4968a3322fa2a7407f8433101e202c5cd88230ad6048c4ce83b1218e012c1b98feaa0672944298853922f936ce50189ef1e8a2892647cbeb191e36cc19b856d259a287a6d9cdb325e93e167bf89b89b6736cc2b680c70e6614e42988beb143e286449e92cc9b6715b46d94edf9efe26d26d9cbeb13ea28844d983770cf63b7c39d4c8f97d6323c9728d158ada27d450e89e11442346453c833b11c63e144d94c8fa5ca15b46d9850317d615144fa8911129e28744f08a2106ee19ec2df8a7905c2345446e89b31a6e1ffc3d1903316fe17941de8c8e9b674bac5f580c70ada27d450e89e1144234641bb8a791886238c6d9877d20b338544d94beb97f22faa743c2e720be3fba6efc67b082f0b8420b4d15818e216a379c6f314392fae9758d151bbe2fac5018a2514923a1c7e5c9ef26163d1419d89c09d0f16fc501833713b23fbc10a880d1556154c307840326ed2fae68a8ddf1d0e15b45f58a269d0f0ce49a285530a5a047428f4d159bbe34549754e6d8f4605aa68ace6d1a2a15b47434d15866e0ce4a10856d1a2934a6694816a9f3b033457ecafd02d52fae4fa8911130e253c50e89e105c2154c09c8beb25462054342868711d252043a14efb89ae3ba63a18e6b11d13a1e6f389f5143227841708377177a23a440a8f3a9bbf4bac6ef8e85818e1ccc29693449bbf377c736ca03144a292452f8a3325c616fc26b8e619d0a1d0a6efc0c70a8a5084a1592f50ada15cc2b88a270b0e0ddc74586871bbe1cca71dc5530272367a6efc911130e1e1c3df8a272856161c3a188e9102a23ac5c68ddf0a7233b26efd42b2702504c20687111f96144a6cfc56d144e0b9c5de83771df503be05b817501dd34fe2988bd89a57270c7a289f09a2b28944d990c9172e3dfa676ca25144e28649c789b2989727d450e8a190b7e44ba608c9f714323d144da4a6ba6022eb4606461393aa27fc5268a4513d63ba494f4473a01222ac372445ba5fa2882131c9fb13ce28747a289b8826b277c7a289b0818f031c1318135149a294422d85f10c8611cc4e989e913fa0df42e68aa7288d11ce22d8135276648042e6944c88b7184c063845b026a29441318a4d13fa290c33d847313d238bc46f88b127ae193450784c719da1b82239c26308b6))) (q (q (ReplayFast.packedGroup 6 0xe74a554d97870a16fc50c894f130e244453c8d9711ba34dc5bf8fcd83c244ba2cdc5bf09ae344420988af11d615ac9ed859b0f263f343c34ccf9bce15b4667512f991a202c16f90fd0f461384271898d0ed2182c351879698cf11dc35c8d71158a02122f6cdc90bda44bc633513185f237dc82d839b018144be6f3942b0ada287c50e85bf070a253c4c3891105be2ef473681190ae623ac27084e321571ffc3b54c6798ce29227e9c80b171a43f48c3832d27ee142a633ca510b7e319a736c2df1cd917b638c80d900ca1d648568bf90b4a17b48558c2298cf28cc5288a25125a25ac4d192e305be319a7d7c47904d20202264c4c914551bce3798a269d5b04140818a6e9c774dcc1354d158c864142177c1ff238230aa06cc0d905de296a615c25504a20aac116479b835e323c403915685df036497741c58b9a3f4a06cd2eb284207141778d150f36372406c942b0e1e1c342b6892d134625ac52f8e3b18551e6e68a8dc9088e16942d1857b28563ab47d7870d0ada308c52b8ced13820ce498893cf142a10ac4328869081a131c614881108723fbc1e889d90f3623e417a903f85e6020a7d7c8771f5e2892756c5bf1c3d3456223857b1a2a372406c942b0e1e1c342b6892d134625ac52f87431c772f8c93488ea9b934b344f04d15888e15ec2d185a51b921d646b485bd1c763ab468a92829d5b1d6431d8b650e1a16f468a8ced232d38ee2df870f0b7a29244e886b71fde10ec4044dc98b7a3ecc68a8958838b4bac0e29420927b2abc30641c5927a07126cfc3371b9133b66388c83191d24f6223857b12790c9e1938a32927b15b4519892d134625ac1738c66838b0bbc4f0893d01b3289c223857b0e8623ac51280d914421bcc898923081b3111c0e28a1d0c76173471d868f0a7e17e42fd85b307e60fa40fc820119da06740c9808100da0ce429c80d9026107165128377144e111c2bd8a190e8623a440a8b5f11d624444c38545211e1cec2b984850f1e1e1c3f787bf06ee202c4a789111b3e0b9c0e28f8d069231240e08332927b289422385a50b4621dc756893d143a3ebe36785cd14422864a168faf05ce190c0ff8a0720ea10ec2fe840d107e376a49eca19246250b47d7833512793ebe918942d0a722e22756ca190eb235a491886ff225d0bbe177942498972b9c1ad4bdd9f5e0caa54ad03f11d513c62e68fce85df4fd417784f125d526963868a5f1d5a295a278d421285613c417e811b0e1a26945ee879f0e1a15b452f8c09142926964fa8a19144e046c99a879f1812281a278c9a5152a15eca10942b17ba16fc2b684f114912f762b68bdc934b2a542d285a30af650843ac85bf134a312c36283a9055a34642b68a489a3318ec7948bd18e122f443814c4b8eb2004400a8013189621424d2c56d146626944e04a958b4a168c2df870d0b7a15ec4fa8a1d144a21dc68a8a210d9e286417e92e520ea281ca09840d10c221945af8c2914ee10e433c83d11e624fa454a4d159a320ea2177c2ef25d521de008801523950ea63ac887685df4fd41d482ef14051e7e29c804d0c9a391c2d9819d032636e21d4d3f51a2a1e7c177857b267628cc27883a891e739cc4e444f186e2135c17082fd1d0a23cc9e7886110ca2e8c614830709e24d02a22c011002a004c43f43a986e20bf41d447958ad6446c88643a994ae3a1452483a90f2a40cc4598a14a6774fd41778bdd0f3d26961b889a4a53f0cec6cd51cb802622f23b5ccb1060e07843b54d15a7ea0bbc68a8a029df7173468cc68f263534569fa879f05de15ec68a8a331df6297a68ad3f505de1e7c5ee86ff0af60bbc170879f14664cec50a4c43851a1c1a3cfc2ef14491bfe32385391a8d0bbea1094450ada168c17086ff05fa286491882ef0b9a4b94503840d0e2e2884503907505fa50b4321929f08cf006400d82fa85df288468a8a1d1a3219ec621879f05de14e439a804d07a21d2c23184672396123e24780ec8dff508437f94458ada0b842bd8545144e261c50c89110e863a2c242857311d623a43d18b5f102a138c9838fa702721e1c2ab87bf095a05140bf85b28dff168c2d282fd0ada1bfaa1ec4d728551bfe3ac86b70ea648c41d082ad0dfe312e794845e8dff287437f86490c8e312a37fc7030e1219e45e887350dfd50d63e28f8ca82319fc0f48acea7eb111c511856d088e296a7cec3851f394fb602693eca63b1cf498e4a9985be2a62886c0932219003e17b800ea58f1b1c49b85d31aa22ee43a885a9011e0acc33b931b091601f409d8624a3470cb40828103258d456633f9158909b39e4426515ba33a456a465cc0f1195350600a8d409f5f00dc7d74d85812a468a5bad19d1b0916662cc8b7497c7104c5f148c1a33a2302780c0151e014436010910ca60b175c9824615801618528fbc21523ed003e134800e93330bf44cc400d802a0032958c01b2561476e00d91da91ff1b3c47f434f85c20d3a9d8c19f276149661799258a4d70a54935511f8b96447a71ac5db1c694ca6258932892f3172c4bc5177878e45da10bc7890f0e29b410b87609e3f041478f53df835242a29eec093012a0eda10bc6a5042e1832234c6a314d90f0e3e383c30a16161423453db8d5a1d1a9cfc5bf14d114fe347853ea737034c052834aa6b348c451252cd8ada27ba593c56d13811a2e35085bf208e) (ReplayFast.packedGroup 6 0x449c61a464f863a0daa030c71901b20184178864f164e2acc47f875917f235c485685a526f92c9e17885db04d2388496186b9002605541b590a323852ace030864f0e3203641788ce9164e206c70e864f0e32036403082f119d22c9c89a881b033e2acc8fa481b82ae206c62785589cdb29445248a5f18fe2762710c6bb04ce4b0a706c1af13852c9e6b88c6701060204a07464f8e32036403082f1164e23fc6b893f514fa3794972864e9bcb23fc009932125dd2c9e59380610eba1bcc6f2856d1b1d379637983371b3e1cc46f2853c8de71bcc50f4de58ada40cc5244d8fa85e297a674c71901b233e40304c4f88e2470a55ccab90d3930562d28e0c96df173417881f91dd91a6603382011595180634c83f30c012c9e030871919fe03624aacb9706611bfe19c859b85e2470c8e283210402039403643db8bfe00bc2fd43d38b9a23fc278839f2506168c1e984770d9a1d4434b83da89e323fc89992ef25050186a15806125d50a262e688ff077e0e7c07985a30d9a0a2423b83db0ea10efe47f913325de03ca030c71901b201841df84f10b3615b437f485d91fe1d5c3a8839f12b20a2423b83da8dff1a7c37f8a5700ca1d6455e90ad0b4a308a37fc96b134624b44f784d70d4a1a8c16f92690dfd1e7e1c08e408dff208c4f790f313820b7c4b589a3125a15ac2b7879f0dfe27641668215184e29b47798ebf03c64d4c40046ff90ea08bc5b784c70dfd1e7e2c485b723160ed237fc40d06b616ec43281a9185225543cb459b89e215b438c80d900c20efc34f84f109ae27bc9de92e30c7637e42e68dbb0d1e14fc85a85fb14ce19c461183f911ce4ae43cf82df19d227021edcac5245619da1dfc71901b2018442e83db077e22bc37f89c5214a31b433c85cd11fe0f4c2cd46ff87b613c437f82df0ada10344ec8a07842a184444b881106551bfe030885d07b60efc278856d125a27644b58a150c82281c52b87590dfe0cf43974a07915e208c63682cd184e1b942b785b924962164720485d89e20efc4758c4e87b70f6c96684f090b30b141da43db80c2190c27883bf11d622bc4118a0708660f6c29e8e211a8e2164429885d15a61ef43ce8c1490b3190c5b68b2718290f6e20686430e32388494f875907b6214c42c8ad317164024614823f0c22363c2c293f90ef62aba1edc40d09ae2db42b78c15112a225c42287c710224fe41ed8de506b643f42c28d9728453056206823f1802184460a835b1b1e1614a3e8aae982b16f4432856d182a295a6cbc4c71b2d388662e9272989f15b46274c15898e3052503c06109e22dbc5034d97a3161b92627ca5f25c61d1a5b7d2a327012c9e44a8b9b189d281e593856d140e1ed416f80ff217508fe2088b6e80931e043c3804903c608fa1dfc4f1077e4b323e1c40d1c410efe03087c30dae13c46cb83bf1f9e27621dfc9a3125a32345c68d2f0f6e135c50392a3142a4f3c9a0840d1be216141df93489b2f15b4278460b87a210f21dfc411077e182a3e1c4f1259a13c43e18d969b7718ec0e247c38e32036485280611cda13c46dd856d14ae18ec37f87c29f9f202c41b4dbb9b7613c2736c4f1259a3f3c6cb84f097bb0b7c5ee8e6c9b2f215c5b68b8d1016135c2b689a325c6365a7e7c4f100c21c6406c8fcf214b27ac0328759215a256483ac5a520b30e7c3aa4fcf9b764a7c3ac94229b771edc627c56d140f27040668da489e3018438c80d9143e27847e784f1104621d445788eb189e1a8c3508a27225e28942b88573070a281c82c8dbb139541669519058940f253c4c38911140e41d462a918b035236362c485ba989f3f3c62789cb18da44bc62e8a26989f3174513912f189e26cc37092a320e9313e0d789e10c122892278c71901b201847e789e10fc2202c6978b8d191a13c438c80d9143e1a84513912f144a1a8c3528d8d13960b341c28a1f214a313c5038c55116e44a43be85b7076d44a65038a1f28261c349744c4f822e272c4a7898708663e6c87e8c4f047942961c291292811363638c80d90c86287c3508a2711fe173436b8d8d06764a8c5039075081a10fc21c804307a249fc2fe81c90459363692a89b289e3018438c80d9143e3f3c3ff8d8d144e42945038641144e2784512838518ba23a45af8a770cf213c26c6cfcf1b1a2782869c5730ae2462a6c6d12f144a363489689ca9b1b28941c28d8d0ae6434a897c6790b9a23fc1e9912f25de21da6c6c2cb0d063632869c3850ae208bc4c389110bba1e3c3e78c8d0ffe32c46d681ec9f9f278451090d3144e383c5108a25070a18ec3ff85cd0d1e3f3a869c0650eb242b489790d310ed511e45786e5058a51b49b3542d835216ea9fbc74314a5460e7eb8976909b06bc7df884c9b2f142c209841105be468a688c7b70ffe460a2f6c2c50dc501862f6871901b201844f489e713de27ac65089f111fe29f42cdd33b12b101862f68d97199e28cc5288a25125a25ac4d193bd1492295c52f92e309ae16fc2b78d110b36104c2088b8d191a514c0304d978e3203646cb93f594fa23fc611933b873e4bba99ac99525de34ec47fc8ff05f2055c88152ef82aa073c9724995873a4c841cf80151329365e2f6856d1b2d4b9604385a5230a3832918c539239719345ec518588f246126cbca1d1b2e288247fc6cf04ce23fc2ec84790ced365e6cb8a1ea25f)) (q (ReplayFast.packedGroup 6 0x206c2d091fd0022030418d864e8c030ce4178852d2766173c85a93f30b3a16840ab80110c9e470c18c86008c9f3bc41b543e194a227bc41b89d8821f018422d852d0012191c399810f067a1b5c55c8d210e1615ec43b8e2b05f2055c08587170a4203042de840301860f8452989db13e22b5452543e18c9e0f8243bc5d908f217d435d91068e17321428f8f9f294d0f865128a51125a27bc4ec89a31146292416f821507c20cac4048b9d174632a47648ebf1dc1145e3858701055e0b6222dcb6900c2043c28b82f10012116c6908d7118ce15ec2ce85a1178e379c2b689b310ee22f40d7874304ce23c45c9820e978f39b445d8c230d3e099c10791c30d2211c43394b6980c2043c28b80090a620ce4399863b05e234846b88c671236036c9f945178012043c28b89db13e2297c1c28a53142e289c16f8c8b08b6292a42bc2df17e1145e004845b021e145c85d857b0c9f15b44e5922313c1145e5128a49142a0f7c451410fa5da215c03080090c92145c2968b25086608bc69f8d21021e193c2bd87430ada3422426ce2b0222369a327ccb9154237ca087c6d7144a294449689c113de29244d1896b05be3444791887511d60dbc1c08383021e15ec9ed87470d562132087c51f197237cc0879461226a0acc1074517a5da00243248061178e2c9419b8d3f00a20bc438b8e1b1ae230ac5b48c670b3a168428b856d117a21dc0ab80c104ce193a633c2f11ae2386c38b881b18ce020c040938696d322eca30815710362da42d0807d18460b541294bc7801201843248d3f217615ec2ce85a100a22f1c3a14d2185ee3f0a42bd2ed00c200243248d3f10ae14b45c490b50af616742d087430c922f1c02188eb0f6e34242b689c113de06bc0668124978f23ac5e38d09936628944f08c99870a04625e3c80b0ffe15b44e089ef18460b7c8c382d51932082c0ed824e957314b46dd8bfd07d24ea242bc45b0011119628e851f0bde2ae222dc5cd1b761a3c9b98d210aad081e16f8f9c8013215c004845b040e28145298a5913b6417c4e142078012081c22d8857088e15ec3a188eb11e2202c3be8cd31c121a845e38c191942363a103c00910ae415c004806110ae111c2bd874311d6202c66982070a5a190474240ed88ca118c24680ec840f215c223857b0e8623ac405800919be018422d88ed11623424478877d1c121a846d08e850be2315c33c82069b43215c004845b088e15ec3a188f10efa382435088eb1016337c03088ed116234242ce851518ae19e470d85cd1c763682742c75d0e5938264e9917b137536862e688f9040e1c5c33c82f5257a3fbc4274d09a79a098c19e90f31b8a1a848a54cd3a54227fa60ccfef13a12f1e4e38c7f13f5116e004885708b6415a5d9c33910b5116e03085311832215c00484470af61d0c475880b04c615b49df4263a192287a004c857088e15ec03080090a5a2e2409a845b1a561d0c47588f1101632343be8bc71766098a5e3c061001214b45c481350eba43c25d9cd6b09d243cc5e3840319a61482274c9b313c23f244fa41358c9a34fa004c857088e15ec0308545001201446848bb30a8a018442b84470af600240288d090b3a168478086f30eba08bc3a188eb1a6e32349c084e9026a386c19b87310e5e145497585bf15a220e40ed88f901060bd418f8323265e05ec03693171fc6508a684c75d0c861a2c6cd92ed1d0a1d0c47588e911e217343ff8b5f0efa3384a108ccd95ae333453b40098eba08bc28181170a624a7c5c08009176728145298a5914be368452544e994864eec52284e913711a2e321833705dd13a65068741035e131c5d9413584c6116c87984e90d1604d23cacc2d13c113a635089f313f60f7c26385bf0e8e4d9c82388ef1a5e19f433f8879238a1102004c4e9143e24444a78a1d144227844fa85bf238e1a8477482191dea34241e080b1001113a66b584e914861d0c5268a0f13d223ac47788f107be131c3ff8d2f10f21df42dd8795088113a66b58eed13fe2914704899b12c6249450889eb0e8616fc1ef8d2711d623a447884e910161df48c38f1d224a29b2776cd6b0d423bb43a188eb11d223b447788f10ffe202c6978c8d102a22c443c877d22b2277c4f383df098e15ac2209417238b44342dd51598d420dc477a8349183a30b46588dad035a02ac88c81809ddb1a84484894712fe27cc4fd85bf1dd9452e08d912f93e63b9c4e3512980f649fa879c9bb13d23d144fe50bba68a018285ad14b0a3d0f2623183c9184142960668120a1470f2c2a74cb98a3a147c1e58ab9823a156242bc06110ae0bc470d8bfd0e2e35c4a18946102ae206c5b485a100224414133820f23860e442388ab90ce5215e65c86f30ada215a819c2af04a536ae14a8ab890af32e46c78cb900c236ac3ae8a4914a227bc4968a5f134625ac52b89c10b7e4ef40668857142a14b45cfc64d0e59215e1ef84c7208e19fc2b7944710ae1ffc5cf91589b5708bc08b833b0eba2924528892d14be268c4b58a571b5616fc9de8a151ddb0f7c26390470cfe511c6978441247e011a65ccbfd05ba1d7465c8a1f13c228845128a270d420e1487687411f36046494f89b2997315b45fe82f905ee22ec23c85cd19723bb42ab4fcf94964eec62e4eed829e41ca710ca7d1bca4b949414ce980ca1d6485690752505313e3ac8d689567) (ReplayFast.packedGroup 6 0x3a8a898c72d0e5e14dc19e425b84b614dc898872c84b74e749488d6b067a1cbc32985f109fe29ec061867904b53e0e1938c9f1c363e0c8ac4c9f9db2167c3a88529193e4d6a8acc7550ea644cc2d286cf184603cc0089479002a50548d04f839c360c9c7c185330e5a031c2d2874f074242b627b84fb129a4d3a7c1d3031c3610ac7c185cd11f633dc98c4f839a664f0c66a4d339c3616943a783a105661dd468ccf6123fa19ca3bac8f90ee90c9e85692631a661adc5fc85a5064e313c3248d4717a214dc16a919718464a0c4ac8ce9835e03fc4cac2df172d0c9e35b875317f216942bd8d3324c642b4029832700ca33a4611944501e651e4206821508be25641c28dd9230e23548cb880d057e2aac68c8bc31329117ea3c82f10e2e2ff42de813723b6465a193d26308be1adc3a98d33215a471c15982ad1f0619e46fa91fd288213dc27f80c30a6e46ac8db91590b7e0c9a8acd1ab236e16fc8ac920b244727dc4e389f323b626ba8acc8dd22b234dc4d58ca9135947f67b083790ced47d629b90929a030cdc6804d339a663b625cbc32d172e18228edccd70e2241aa8e3cabd0ea616941d051b7937227ec3cd8a2aa35726ec516879b13f9456646e88e30f6e1df47bf9270864f0c9c5284c0d981a27f28a5c379005d44c632985f109ed44b61c283049fab190c345927705f52e7e2998b9e9b2b2e742638fd495d319045744b678b462d9a600cd951801441e66b840d0e1a30ca66bc40d042a03fc66b8c44a1e71b2c8d5492f8d9224ba564c4291dd90fe65648ec5040601ac1fc50c99de20f2c776440180c210040174f018d9619da1aacbd517262f5403083550b3e168c7808635114e43248794d3993b234e450a48a78036004c21486d3114d43ce5ea835500c2168c47f80151e4b01ec020916c9e032f541aa85a300c23c0479290c991fe004285dc339120d3c062eb82f700264c843698f00a0af088c7624f2597aa0d542d1806111fe371e00a8d358ba63e72642c6d30106106c5f2435597aa01845db8aa106aa018c03086290ba62a840308bd5176e3214363808e990b01840428c8514e52ede1ce918086ab3c9400980610bae2f5436887570966072477882f7176e0d542aa482793b2209c50a4355829e0d549f54bb79e4a004c03085d717aa1b4430d8427022a12cc110809d00a63bc45db8d350aaa053c6e3905703621ca40965057829e371c0d8812e9a6b14f469a4f2597aa01842e98f9d1a7a2afc8c080149a7b1b44211861a97ab01842e98bd495bb2b740094bd59e4a018469e862f1b562f5456e801302aa067c0e74bd580c23c9469e862f1b5633e435a8ef71ea64b140a790bb157e2f549074db5a30e27ba6d5c4b1096a186a200c491080134f6030806300c233e469e8f25219218dc3148dab1b6a055482b905f010136d6008801521e536ae8aa86cb04ce19dc2a684791b5636d2879c959011e308ca3c801d0d3e003489650c99a7a3c9403090c90b663bb455f9461252943260308cf91e4a055485dd0571f3a417e23c8fc0a0af06740cf913097ab1b2c133867717aa11e402042ab855e0aac30e42b585620ad430e4d3d9e4a018404593c1096212d430d86371a79411e4f38a2b24aa26e27f1ca3513e249544e14f5384c21a4c3384d9996be3662709c0691c252afe776807d157e1872792cf251ea61c5c1af85529f872ef450c4c07a5c6301c5194f9d807e01043104a73884629ca7a9c0611f3a3d4a087c0150026043a7cecaa10aa63e742ea85d7021d3e7638b82f7252a4dda7a9c0611f3a3d4a7cfc2df13cd3e7655086c92402390c0424f5380c2174c550806116d248047a986351f3a010472186cb00253e7694e93fe9ea710a49ff86cb281d3c962e980609e47106c8ed4f018c3a08940e89407241d3bb63108ba50c352b0e31b842915863bb277ac41b07d223e2778c4af0956186a259c61d09661882776c429007e1882774cd5528f139b61cf839d2642005469d801101e6308ca3c801d0b7e19ec65d4e3b873e0e744ac9321002a00440798c2328f24f5c00e4c8b99162702384d1050e120e9a704ca5314b227c49eb89da9be7294452f89ef13b24ef416f821521d936d6327820f05ee020a5eac2f917a9369e16f935e9b4336d43a14d8f851a0daa384c2ad0e1134a600d8ec49a2327ec4fe8a0513fe32845014d0997e217e4245806c899313245164cb985be2d22645c9bb137a32844dc4c67830a0ec25f8c5fd052617e25e3ca3314a228549c789c096d32da40aa8aa1039e02025b4c08701124612223c33b1ba9018603080090b3e111c5b4852d2742147c20e8b9311fe002a5c9c08926752da603080090b3e4d1256aca590cf6292a55cc06900ce1a72300c91d12b6264c547410f808200f42924009821e111c2bd80090c0121de52f83c9106f32443a14601a5da4bac3a188eb10160f242b690c889d334a450243c994063fbc4ec400980120f24030810f088e15ec3248b2508b60cdc29692ed0e8623c43be84e9136628947bf89f489d301441778743270223ac69b8e1b1856076c2b68a511e4a29221e4c061021e111c2bd80090792116c985935702363d4c91189c688b7192469f43c9a5da4edc3a188f10efa15b4274410f8012116c32380610a5a1ccc08782f1236e0ce438b86010792107420c870b85e21c5c690804102ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10e441f884716be2e8c40a877d1ffe184a163c385149a275466988db1012202c1638ba3102a208c309c3050c260c1a0eac08d03aa14a485a4613870a1824a1d9307035a0a6e0dd829a83ab023406381870eb207545018a5114ae270451981af191e03fc125880f101630945cd88231492048c4ce804313b21d3c48b41d5811a07542998613077e520c2a946138a66023406381870eb2013c65b930e84134c0c89941d5811a031c0ea8617041217344aa8716841302340c380c700a2075410486130eae1d6402891e7018e240443646139aca184c480c7292696154a104c617030e1d64193808d018e08249ce83850b9a1c5c48086cf0d9a25044aac5530b9a05240a9907325ee0bea4a0d4791ce64682480c5cd0eb23eec6b5867927b2154c09c93792725185e0c38759064e014434593b30412173467b84f1226610ac47d884f20aa20b2278c5cd19ee4ecc981842b11f64c620eac1870eb20c9c028808d018e2fac4aa84f10eae1a7c48b8901010e4f0c0ea89f713fa27cc12d89fa83ab35ac1bb920b11ba238c3ff877d19c2250456b80c303b613f4394927f1856075430b4901830e1d640468051122e1d5c480872923ce1d5c535920b0d9e4682535cd3301864f0c27e4917818e0cdc480808724fe386c11649018eae031c8f3886da2522e9481944f197d6031c3a78d651ad64c0c1d0807d055a093c0ed84f1241627dc4d789dd100b03fc3d6c1af172d1d3e06383371aca184e98183a100fa2f22046c1870eb2168c2d2874b011a184c334853713de4a4422391cb0e9d184e3348537022e13ac3d691cb273a3f64065cd6b0c26512c1bb8a6b275a39cc2df867b14f2240449f87f1150e23740558d370f46032c1de85e48f5b19a429b87ad0b9a1c5c27d80dd01ce0bec8398f308f5b14dc3a7c9172865032e1bb8e2f12821fc446e8161215502360c387590af6167c2d185a50e96032c7ec808d1406295c4e08a33142a06bc64784c721d616ea046c1870eb2167c193857b0b4616943a580cb1fb21d3c0c387590b3e0c9c2bd85a30b4a1d2c06585cd1fb2014438b82dd12e20ddc3d686791e6219c412b808d0692204c40f8f7f1d4e465c43789ab056202e427d864323e11eb61bb80510b9a1eb44dd89b512e623f44d884c7081a10ec6c58809107e218435191a31d2610e23d6cf7f104620844058b5f191e38bc8c8868b13c5032e27585450196280c4e08a33035e323c1258ced0f36203c17e84e310f23efc0b7857901aa1eb443640cb864e2fac54588051212251c4bf89f713fa26bc4fd91a1035e16fc64f89dd0ae229e446e88e31a6613c469b8b8d0efa032c0628c3103c217947498a88993f14cc70d90ac900b14cc1bb91ed137626e473985bf13560efc4024beb864e341433d89b922fa28aa545ca8b0e9e0ddc8f6920b137626d44b988fd1276465c4dc89ad11ba0a642df8fcd20892a2e70d842b15161d3e4fb89fd13e61d3c4d74a8ba3da465c3f881390eea3d842ab4955864e08249d685bf0cf6488c905837711ba237c479880b1162131c8c88c8f1c4d201690588dd11c634cc69b877d018613f41e885e51f090efe2998b88864f26f4517917d13fd08264dd89d3145a27f486b8234830f08240c391f5173e0c9c83a88ff1a4220143aa875322660efc2bd859f0d3e00448cb9445002a06bc941801d098e403c43a85ba900b348447f9075030e47d45cf8327100a1d44890869f0d9a34040798011232e511400a938712b222fc07f9255101a203c55587c71be120162bd859f0b464ec40798011232e4a0ca22801d0e9f06bc20684c71c7e1cae66585ba841308243aa87510d9e41da278cd6b11ba238c3ff877d225a3382104cc9f030e47d45cf857b0b46169410487530d3e1b3c8d08c2301e6465c94194451efe403c4114209830e47d42d281b309e20e545cf80510e9e0e8410482b3055a173438b86710cee3f54839854d017205f2104c4f1193e061c5cf82090497280c4e089ef17d628ca104c74f0b4a0e8464f8e29030e4c0c03e82b3055a01444aa83271aba082433c8d0526362a2c33987150106153406080c3236e19ec4de879b145d082602884f11ad6327c0c3872b0e5e092c0ed820905264fa401785bd09fe030c8db85e7111620143be830919c11cae02884f1193e061c395824f03b60824149806b27d22a2c1fd85bd09fe030c69991b72416179c96792709abb245c33991fd09ed34ce6b588dd11c61ffc3be8cbba11233824aac5db1e621c5c8fe9277039a463427b44f1993e061c1938e1b1b3e0cdc6318d9b018e168c2d2842b1a661d4c34f86cf184603cc00880152506511469d800d003a096e2df8a7e830f0c9c0c3907511fe348412d89550eaa1d4c89983bf0af6167c34f8c23002251e400a895909e200741668c9d266a2ba4a228473881a131c239495584b6061c19389550ea21b3471d49558b4638ea12dc1871a4223fc83a832705e21c5c6b88bfd0b7a499c12d875322660efc34f8c23002251e40068cbb0039096e47f907512aa096c3a849558d3e1b34736425b8b3e168c8cb928301e60044a3c81af01fe0074166821512aa0ed20c3c3271f0644c406385a5030e168c3a9943f22b1061e7c19131018e0c9c9ce92911ad613ac2a2874f04b614cc57487311aba184c19e8a6b022e4eb433d9379082e4f640b080a5030e) (q (ReplayFast.packedGroup 6 0xfc3af845d291611c45c987530e36231c5af842b11f213fc57f80dd01ce150c099806d0cf24fc44934b938d9e2b1e8d086f712b11056526841513f911762d285a30b3e15ec47f8de501960044a2280f325062564611803b003e00c400e840d1afe1c7c16f845d098e233446288cf014605bc2b88aab1716402443c850b1fce1a8c2dd870d03522b1a203c71b119a30a478588d10efa231454088c7174635ac90180af145e27dc4f18c2d098e3c741b88406815f1c6c4628b8b119a2aac614840d1afe3f9c6078439201202bc082870d093648725b3c40d18661c4454e4ac7a42e085a545d3691f723852544c2d703f609520fbc5d103ee17ea543c1a9231529ae2a1871e90f74d3427f84f7031e150407380dd1a12173c2e8882d0dee21ea4b8d2570e35235627f84f70a82039c06e869b240a17e230ac33523fd1056490899723d229421cbc9e906fa294208ac115082a167c1cb8db10ba629f42a98cd5032e17c455f4397822a167c1cb84158d8e174c2cf8bb7082a2a9430a486d949227bc85889d882e74f0c1ff411582e6235408a8db124021b1c2e98a7d19aa10a42f8861a822b2a5c36385d311aa168c2d2811512e210a49ff85f1017213fa0b9c8d502e60e5e9e18cd51b6105ce36385d311aa00fc2d185a5011e0e5c49a894102e621b24a0c6c70ba6250423c842922da01f41588d510dea19c24a0c5d31e02385c1598d50872f168c2d285d30d8e023c46a803f12820e5c776494188520f144a084f692bb1d4401f875e89f31b4c6a7417380a600642ea90c917ca063c2ab83c509f20564960934d067e15040b9812c914f482c4fd89c71b06277208ac5a30b4a229c2e5811507de21b24aaca4714b6275c500894513d9250699483c50796522a047c5a30b4a023a48bcc49200108b62b9822c920331544ef48f7a38a10fa368c5cb07de4b5c368871691e7175469e46d185f23e7222ec3851edd04562d285a3007e172c5f885fd10da3bb49a6820301962b1c046c2231d0100fe08a8533011a18d42e986c7152e186c30e841b03a600fc05c84fa822b0234368859f2072109c08a85d31b620e9455f862908b91b4604685d30d8e23cc36885a30b4a23dc047934716263a7c8fe86708da31b1c2e98db10da24804214916d0c364c1415b90e891ef23cc0468a970d8e174c2d185a5114e023c27f818f01724c8a479c08d11ab2a5c36385d31a4223fc17c82c71272032c8c2486d8b461694564485d81720bea142c2f10e920e44142836a900b28cc4ec8a031382435c8bd46d18da24c0230bc7591d11184e69c8a48864f0c9c52b445f8d7a2af21e9c5d501090a2629b84f6846727645248a03188227ba0c3d06301d9032e2d185a50029023604693f5011a032c08ac59f159a2e4c47f8d21058e002a065c0cb1fb2023406592d7030e23fc5fe828907a608cc16382dd05e2511440d8385022a40bc4029196822b4b5c11988ff058e1d645fe82f9002a007426383d3081a0bc440d84d3022a0b742e69479059a184c4378537085a4764097872701863b1418383d11f2108b662487868197032c299808d030e1d6447f8d21046608b440d8385058e4cd40798011001a005426982df008203b43268ee8845b061c04687590196348411988ff0a660bc433483bf0e2e35c422f933501e60034941919728f203fc10a833110122e7482740cb811a032c29b88ff1a4208cc216822d0676476426982c78b461b3423b84150ab217649aa422d830e023406586691a42206c1c286170a6e08b452189d30cf64212116c2df070a348411988ff0eb22eac163867b045a35544e442c7a8020b1c4e8422d881a08b453e9478903708cc47f874f12b217642d186cd0829185e0c38537011a3484119842d11fe19a43ac8a4d145e4b6c52289eb045a275419d91d909a6168c3668477082a15640ab895c89a7004400a8028885b06c40bc84fa84670224972422d8b7e0b7c62281e71955032e04681870eb2014406588ff1a4208b42698617085a08cc4d88a0919d2277a119c8ff046629f49729196846723fc71081af01fe08cc33d89e71f3e2e5a119c0ff035e26540d784c71f66279c4a1890512f63004119869f173a17941e8874f0bb211e41e7885d096210aa3a7c8ff182a21ec4ac815716cd185e4de8a2f19d227aa269c2f1066e1c5c93f8725229613da119c4c710e622b487a85bb18aa162486941d58f0e078462440cb811a061c3ac81d50466032c216c9bb145a33a44f440cb830e1d64065912100d6134c21689ab139a33a44e2442d9a420b34216871705ba185c30989df193a283230bc9ad193a26e2309c215008a23dc11e442d91fe16f42ec8c15085a3814941919723b65112065c8ff0b46169499a9283232e511406594788467014404682f10e2e23fc6908d71182a117c11980f288bf168c40d808484674a0c22f944483ab29344de8a2f142229144ea80cb8b7e476a046c1870eb213ac04680c703aa045c29b86690e660cec9ce929104662b349b1812722220fd4065423383aa023406385370e660cec0c387590cd24e749488385046627f44ff8fcb138d0b1e10a88d48467075404680c70a6e1ccc19d81870eb219a49ce9291070a13ac08b80cb1fb235ac2a282c709ee0f4430989d3141e0b3411a84c724ca235441182332131184e1c28d6b11e6131c73989cd081a) (ReplayFast.packedGroup 6 0x400c0ea8a2b0cf61b8414e86a30f2512ee38d88cd185212ea46ac1150722105240dd283288a004400980f3002a103400e84c70e362334614843907a20ffa203c03f0266045438d88cd185206e49a043918266150c050811522420bc4035839128ae51ec1cf890d058e379400a801d270e0284890839100d60bc4a2b839f058e5114263803f0e3623346149283081a101a163c6cd08ee2b141634195a402154c1fe81951611199e624881887ab38bc33c866f2402154c2388cac8267028408a803f0ebe2354366866702661d54900819b07fa2d12099c0a110361c6c46388150266277c7db89f282670454050881b11aa105438d88cd18523c2c55588c716be199c0bf869f018e0f54099920b0cf248042a7855308e205240a9806d010207dc5568cef15e104ce38d88cd116224244a389f713fe04cc2b885850ae6365a1eac1150142206c01f88d5082a1c6c4628b8b119a2aac34f89ef125a28cc50182e107aa402a333c1150142150c40d88d50d9a031c8d08c2312b2153c38f90bd0cce231c0068b5f1746333240dc543022a243446a869f0d9a379499d881b0016005400882df00624ed4a22871b119a23146148aab15022e2c785928317ee402c11f858519c9243608a88d50d9a4cec07948d58142257243fc6cf007e1d7c49b4543807e0284278c6cf1a9d125e240843887ab1c6c4668c291e162314540896b14664d048b4858507a2125c67283d5149112ee4fb89ff03ab1034263840683730f449a6418384ae0d22099c71b119e21e44628b8b119a2aac4638b5f1212251c4fb89ff13ba15c42068d7f2012303c7f38fc7098e1a8c38684e30b763ff40c18216814300fc2d181330d6e045408980a11ab2293c6358a0114b6167c2d2857b03724d341e884bb06ae38cc45c81d50b9a33da0eacf6107f619cc24689168373044c5278a1314621034500842b13da07541e88a0113da0ddc5278a13022612ec1ab84f11002209446f81b9087220fc5ce85430edb1734666454387a20fec63c848d0fa513c654f8c29087212e438287d305522ffc63c44bb8cf21a3c99b8a47153e330a0eac2e1142628c4206899f12ce24a447c88d5148e16fc640876d0cf2075499b8a9f2351075633c8df5266e057454f85e703d207520dcc4b90b72283c38240a1822a167c2d184f107a216942bd890d01421c6c46681b918520044a22801325063c2c25d41b994d6231454088c716be15ec2cf85a5007e045409984f107a206e40508997121a150c4f9920b0cf238cc43f82f501c613ec2a08b9319bd29ae01f859f0af6233c43c8e79118a2a044668c29118e2d7c2d28115026613c41e881b90142265c48686b70226150c53586791c66020c17a80e309f615045c991910af610346bf843901ea12e406087050a9a51c2535d20b121202bc4fb40a18e3604cc08a8a51007e167c2d184f107a2150c4fe85a501e624340dc8545118e23144688b5f102a2a043be8573241619e4719808301420bd407184fb0a822e4c4e989fd06ee0b9c6b6820d23263e9c0c08348921b04542cf85a309e20f442a1842b08f20d5c47d85570cf204e443d871b118e2e746618a490fe227ea43dca510fe227f22a1c5a50b46167c2bd88ff1bca44d4065944501e64a0c01d84bb803e02ba0dcc4f107a2168c0998115007e044c2cf842b0b4a15ec0dc8a6b10f6265c25d94452506429c206871f119a2344614877d087216e41d844bb8a8a0a6425d890d130628244ef89f30e3e0dc417088c7118a150c9ef8573174620545c58c17060e15c413f8f790f1e1dc43f787c51efa05141a744bb8d6e1c6c4668c291e1623443be88c71746150c14c857115fe24544a989f713c615cc60b827f1e3a1e2453684bb081610e257fc6790e3623443be88cd1852103421c84b90e0a1ce42dc8a0f857e0eda4cbc92d134628540578a3290f724844af8997141e28b44f48a5113fa0e5c079887b0e3e19e446388c50ae638cc5d188151716020c60b8fe70ae2028413f878727921d82535c35711f619e443d871b118e150c5ce8cc3149121ee5358a50837316942d1859f0af623fc06581b889e3168c0998115007e167c21585a50af623e49a681b9085623e438d84f1142a51142a186790edb38cc59644f1822621ec278871b119a30a478588c51716231c5d18b5f085623e457f85430cf238cc59680112506256469d876d0ae615c400f8031181e40f40ea4b2d965a020a48bc2a90e0913c64f486f713f906e647f8de500225114079928312b2308c16f803b003e00c4206871f070a231c46688c517462aac5c58305181e1c3446c860f04fe06e448b4133807e167c08a857b026624a44cf8a131ab2293c5188a5511fe10342638a0108ba10fc21c83d114b65034117934d05ce296c4cf892913da15c42b984f10f1244343c18b9701fe011a278cfff224e41a222ec40d107a2b4c5c59009181e3f9c28986a3293104ce2cf803f02664d3422e84f0972703a49a18689265e07fc1fd44f18b46169401f859f0ebe386c27880cb0022433a278c1150d9e25343a984f105663d848bf867288bb00fc2cf85a50b46045447f8de501960044a2280f32506007420684c70e36233461484079bb64d32099c1330b3e045422e8415172615ec1e88406826700fc2cf8133293d2e4e4868a11142a260c8f489f2826704542cf85a30b4a))) (q (q (ReplayFast.packedGroup 6 0xfd4708815307a24f445868d40830f02841f383f11c220fd404388ff0d9e020c79882f30d3a0a4c2448552822b0034050813307e2167c2d185a5022a0bd407180110d9e2a4471480c10a9a05340368e4b052a0a4c65741158b4a168c050813307ce0fd41e8803f011e04549168d58822b028409983e726da00360c38115001a06e436691b3002106e608a895c830f00fc08a84f082a702841f883f51b62174c3638a7d22d601f455f90130c49045609983d101420fd42d1800d0b4a004447f803f0b3e054c08a81b90e36231454083270a0e411c33d824a822b168c2d280110d9e04520a9c0a11522003208ac0a10ba62a5c05c84fb0886115c30d400d801a384401f80a102660fd4006811507e20f9c1e885432676020412380670372061c0158ea502a5061e050813307ce150c040933b001a045401f853518ee061a0dcca55148e296c33d844482a70fc412380c707ea0f4438d88c7119a23145ce8b5f15562a040dc83d50d3e054c105825f03de116427d425f9ad608544e68a9d135507be0f7825082a735ac921815284a30d041284247a716154a0c3c0c707ea0fc41e885352922061c036804d04be1c7c4638b9d16be06e41ea869f048e030c5a742478e3e231c5d18d6b0ca2091c4f346518e3e233455588c7173a35ac2df8edb0bd23dbc696837d25e50f562ed8f190cf2330c4f389fb07aa29222a1c03f014204cc1fa800d022a0f9c1e88cc109e2004a283c71b118e23145ce8a81208e330c51689bb24aa27a208ac0a107e20f9c1fa8db10ba61b1c53e916b157e404c9ff400d807e04cc1e880a107ea0f9c04781150b4a168c00686cf01063cc433c84450e36231c5ce8b5f0372330c4f389fb217a2922222c9ed1402291c52d8a4f27a6330a08ac5a50b4623fc6f293351ab203cc611801d0cf625c2047c5a50b46174c36393ff011e24e42228114872329245e28a50858f0b1c99d801084bf255452a424793f629241be93fa83ab00fc278415986820932099c133014200fc53e92010a9e154c2388c8903aa3014a20892b1e9a13fc03680c302b2027c1ff8cd5010236c42ed82f303ea097c063842f1e2a4b640ec84610416091c8df930d0d3e46dc40d8afb0829027e01f8155013e4f420acc08711fe05620eac1330a8602820a9c9b9153a28aa006c5a50b46356461191a112b2003485e4133834e167c05081d507223014a20892b09fe063c23c8471191207dc03681330b4a168c050803f02a6141c6ac8c230e36231c5af89268a0f020c12e85db05e6388a1c8c1a70b4a168c01f8391158e3562203c64524b50e4636781a709fe063c23c80c3014213dc29a803f0b4a168c2cf83910b9a1c5c05c80831e6219e4203871b118e233c5d18b9b07810e462cf81a709fe030c05084f70a6a00fc37b8a5513da28045238ddf14b5075605085d30d8e023c1c881d51256386c49c41d58ba61b1c04781a70b4a0752203c9ed1402105c52d43c19ad61944938907d1b490e4600c84790721075636385d3014200fc27b84ff152e101c0c780b908f2020c0ea81d31291069e2d285a30b3e15ec01f88ff1bca3564065807b00224a0c020803b003e45b447f80f30e36233c5cd88c517162a0405084f709fe14d4061919718e238fc8ab84e30782141c20981a714e121fe06186f710372804518879b137d1bde38d88cf173649c437b8651935a2f9c4f14543a65a24ca25dc39f02aa416a04fd283013e465a215c5cb0e2d0e5e1cb89fc880f18ac421911f039218ac2e5911f20ae227208ac11511910e4608a819483ef0f2c71241d58c72088c64285d70c3906e60dc8a50832b106c1e7417396be229a0a9c651009e118208ac5d50bae020a057c22f246d028605786b7022a02841c880c702a61734347853f15c619c42fd87050552072a0a9c0a1015e1adc1468172815f00fc0578391022a028406381d5032a48042a7855308e205240a9806d20e607dc45c4195822a00fc0578a4f148e16fc0ea80891426295405081951462101c34f8a7f0cf6296a203c0a125f9075653e8173007e02bc5098a55098e045452793d110fe28c4215840d11f604540508391018e00fc05793d10d9e37e452d85cd1402284c2a983ff23760f440ea8679087227b46988e2e82e705cc1c8c0af007e23fc163933b27a107562e691bb20e617dc0a6903f091106e652689e913fa4f9452140af8142045401f80af0d6e044c0dc828d03aa1734347853f038a37e42fd86711e12154c8dd81ca853b072c9ba428da402153c2a98471029237d465641d5815e06e40b9c0a102e506e608a803f0226028435b9121058e01ac3498f5309a21c1438a828d05160b5c3ab92371f0104ce1008f14815f028408a8543015e06e40508115007e04cc9c341b981120652099c75f187902be099803f01420e4408a80c70a8629f4203881b02fe10ac38d88c7173a23540578a11037228342e688fb273106e633d81b9198502be0ea85cd03721c6c4668c291e160a74517892525b602bc2da8438853b1c6c4668c291e16231454088b1118e2d7c14e8e7d162a131c8018439081a102c3c986a50dc2464433c9050853b33ec4fb41d58e3623346148f0b118a2e2c55588c703aa28bc4b1892513fe4b6c5228bc30b7e0b9c7c98215043220648ef9061189244f20eac71b119a30a445888c716be12ec73e8b15098e) (ReplayFast.packedGroup 6 0x94600694208497003451289f50e3e0b9c4638233902a3cea116c5d302a61bd498d41f7819613c206cc5cb22b9027e006850303ee027c47f80d8813f07dc0068545045a08cc975856d09ae140c14c89a3125a25ac50182e70e3e231c46288d1102a2a045c5877d06560cb40fd90c70432040c4c6809f0b0a07d63c9878d0ad61f143c38f8d03e908ce2818113944a27d41bb91a5022508b6065839d045a1b143ab422d81960e74940421f959607f403641fb8b1243620fbc503019613e48c082b7010e022c2e98153156225020fac373075e09bc1a341ef8baa428c31241b18f0a0b34a3f41098c52172c77640cb8b4a168c084801301960044006937a826700440098f24821304242b681b0821306c4084800d00c205cc0998d510752174c36788ff0b3e15ec52b8a331406276417382cd100a07bc2018fe110d220443be832b065a3f741da820b01ea27bc0d1861d21760ce4392927883df04cc1d4800d00c2295c0b985d30d9e23fc2d285a31d3e3bb4119840119ee23e49ff41b1801a04240308133075228840b989cb11fe27d451283770ba61b3c1738ea7034f10ec41041738ba618dc8794133801a01842e986cf0b4a168c2cf82b705662afc8b686770c6a38c2084c00d0b3e04242bd88ff01b21514089942b28424bac04f80390826104438f88c7118a233c5948a8110f22db473c83988227286451289f506ee1c7c173945f118e23144688b5f102a2a045c5877d1f4e0d241a58d6d03823d940c04109801a044ca1281330806167c2bd800d0212027e04f871e8267174c36785a50b46167c77b8e2d128104262e986cf11fe168c2cf800d144a27d41bb871f11b2231433c8a8127d219c4084928705622ac421441138ba600342cf88ff0af61d7c6a882b7263645b433c840302261c6c5188a231402296c26b850b06ee375c39d4113918e027c5af8a25241627d2084ce9522d902869ac89f4813f23145c58fe12855023e263840918aa2a1c2dd407f8c72445a01fc10900fd00b62e9809c801b00b400686b7051a023c53e80a1022630148cb803f27a2308c38f88d10efa027c7bf91a0813f02840898c05005a003435b828d011e4ccc53e80132402002c0208b090aa6124c890814f013e030c0d8411394fa023c016800d0d6e0a344ac8c23007e4f442a981390e3e231c40a8113260e4682089ca7d007e023c016800d0d6e0a349e88c2312b20e14999920100260b7c005871f118e2e8c18380c3060a076c014807b0142044c9078553029e04cc3ab82511f01023e016800d0d6e23fc04380a1092648042a99339011e0ffc27d8173029a4db2047c8ff010e00b42a993390142069c752808e834f00b42a981392402003447f8087014200fc52d824b03dd023e050808f007e0034016855324021adc089815311fe0fd41e88087267204e4249824b09f61c7c0b988c7118a05345ce8a810106411c7198679198621ea0a9c087011636c42e98abe811f23fc04383ff005b16942d1859f0af600fc050800d02261adc016808f1ab2032c907800b1846004c2698e2502a6465c0748535030f10b409741538026134c90780f3035e1c7c46388cf11a22e7443c877d0b7612e423091cd07a20fd469d8cc30cf21ce45078450811f00b40508c05007e167c006811309261adc70d808f07ce020c17a80e309f605cc0a6815282e737d403682d308a1023e70d88ff0b3e028427f892b0eea063c64281f6805b00b405081a707ce0fd41e8803f001a16942d1859f02261adc6ac8959241e00446118013250603cc69d82df003e00c401d871f0b7e25c458788c70d0a1a1c0f0822d103100b600680a1007e044c24986b7005a097ca48800d0d6e0284249803f022600b412f81fb072a069c1f383f50b4a168c2cf81b3068207d404780831c66176c13286790cee15340be80c3236e46ac2df81731ac20b5410f845504a505ce0b9818684bf37d403682d30e05091e37c82a90ce100b63a6800d03f60e5405081a707ce0fd42d285a30b3e1adc01f8247049606cc0168a011462097c0fa88b9011e38cc13293cb0cf2061a12fc0a1001a0f9c125803f137e1adc6fa845109f6030c3cd402d8b4a028400681a707ce092c0d981fb072a091c3a683f50b3e00fc08986b704be07d404780830bb600b212fc59f014200342d281a707ce092c0fd839507ea0f4424986b71bea01b4228825d27d213ec14b85bd0186076c58791b684972a44a4892210105091e24986f905a638cc0368083292206cc0fa41fb8142069c1f383f507a216942d1859f0af600fc00681130d6e151463588ff1bca0b1c99a874f241e308c94180f3003e00c401d871f0b7e0b7c1c288c5119e25c47b7916f17161a14343816f1ef207843c388490ec2312420883c2805b0d041ca871b118e233c5af8ba317360f04061817d0a9a19dc59982b10cf200b443341f5829a3e920d3c1f5034e167c01f887f09fd07d699680a08363028401f82f123861d2414284bb064207ec0fa815703620d0c014803d22f107be8b98a8b137d04ce0d885350265075629a90308373013412741138c62044a0c3c9ed1402291c527914713ad05ce38f886d02e6231a0a9ce29018104ce9f6833f026100b6126802d057904568c1897a801b0454006813323664cca099c11503a900360508133001a0f9c9378133001a04540c3803f0142)) (q (ReplayFast.packedGroup 6 0xc74189829112360a1491a801b1d410c362e9862f12720aac3948153123e0c3418a8716861b0c8c95a82f309fe42741e28f9c855724e429981530c5e1cbc18d830d0a2e0aac8bf8379003612a61e2909c85570aac03590dd0951145e27f89388557145c24684a923e60aac16c4939831a167e006874e831b06343a7443b8c5e3bdc2e992b6831b18bc1aa818d176650842cf880b1a5e24e44aa82e71042174c35a843a927318bc0a9818d176627044ec8a2518b203d456c93810aaa01148f0843c8b3f208c4758955144a297c4e089d90b3e25ac49689a3127237ac1b98b851e6525562b68f7f136506360c684e386aa1d3a0c6c15312aa40549cb86510a8a4be40c68711287a28647e18a1d06ee138c2c388eb11d223c4745931f101620543be86870ae648cc0c0834a92ab18bc976942b0b0e2ef44758b8d17dd25462c38bbd15ce3f820c6c18d001a19424a0c36b06ca065c882465192ba194450c49279ada4e4c198474992d228a22aaca1507be29220a9c92703f23c3a050d2ed0142030c077874902a615ec2aa8e4e82a71cfc47587b70ada054c50c4749a5c636945b987b481430c943a4836f01421d04478877d0ada24e2499d2e30e85249e4998927084a24cc49383c512a1249e2e5862f064e249c4a0495192a218bc49989550eb2172c67885f912821bac06c82271c3a428c3a7495d8ca236424aac9330b9618bc34c897907de52124a8c9330b9618bc631872f12820f146918842929329042b18a269283172c84d8326927338544e04937864e1afc08449338c5e172c67b8f9c92574dfc3a049279ad21bac82849178c922c9226ac89d09aa02248f148b985be22e2489ca5f277a1cfa417c82f106a1e4c02f849f282d0e6e82d839b06cd23ee8e183f1254d23563a1933d11d5229e6b588fb0af62b3407a8d5b018623244538b5111a923ee2948ff311f5223652f89c113de280c4648fc8805714a401584fa816b067428e402b8a5222342bd9039159a02d427b802b078a01a41fd488d922e1fec58b888d0e86297a446c9170ff62c5c4898743138622344f849178186244c47f891700a231bc1c289c1035e0b7c18483b503b60afc127820b1929245e4a1890512f6279c4ef89ef135a06bc3a183b111d623bc1c383891a6e1edc43c8125023e16ec7df843701ee1ce43c390970bc9244e06188230ffe23fc486cb73103d23fe4f8922914bd23ee6b588c90e8623ac3ff93b911ab35ac65d48c9903e2c5c411880b0e863ac419648678a42219c28e48b986e23c8460e48a79ad60cb2452c52910cf0674433487f8a5221fa44ec529113921fe27b887f113b40ac566487f8a52219c43dc089033a135481c4867a3c613ea424cb95262a0b7c5258a5f0ffe21241c2830503ce276c32487329093292c3ff833b13b6079c40dccb1070a297a403c67d19b120165c6880b16cd1f4e41e8b8b22a11e6e0f3867b20891dd6275853720ba1f8a3a7cf5b1ce11d362ad8a248e4b0e1457e46f7a4aa201c5f346cb8c6e1cba34eca0513ee27746fd89ae8caf06742d6446188360fa423043cf8e2a0f3a2d6c5ad001a16ca003c00d000d194626c84d71451169638d8a5a8b473d6c73744c9899228d22cfc2c11fe916162e5862b0bf1150e5fe80eb24ea141e1f784fe89f345f450244f1842a2ada269c33b21ed12ee25d90f700c112ee72b833706762f5469544b9944e28d43f191b10be21cca249c3551cad12260618457023e407c89d445794822f540718cf900c61754452440f843a1f543ec876500f213842c2840f0a1511467f189c31016208c70a444f953a1126405816a888b14a48d88f612865074e0e9871509661874365865d1f82004a209ca01082e27b21eac51d0a42169c2d480bd007a002c367896087871b3436383fc8783195c94343a9808611021ccca27245e292a1cac69312a21c0a1a3c2010bf50d0e38e82e7187d044e3169050819720645f0832a813f172c95b400d801a044c1aa809f0196018483b8db0868318dc631433f879610a2193c5cb0c4e186a15ec4ab0a9d044e53e81130196027c0878d65052d082619a824c821f00440874113801a509408982bd0411092e7ff8b3c8227003415e8545064e044a0fbc6a522e1044ea15811325d507d6173939e8227044ca1084d70e3e231c46288d1165220545408b8b0efa2db412581f703f60b9c195947d218e0cb410d81f4864f003415e809f01961b1c2e9875124021d7c193861d04163ec4a1043278ba61b1c31886330dea10a4338916d05a7074411342c793c23f244d942bd94fa0af41cf800d013e503a15ec0cb052f1d5c8898754852b1e2c3b4810306590a162eb891a84e305a492e425f83fe0cd418f41f7882607da129d00516da1b8c370847f2315094616f921a849700e401a913912a508b6138834883ef16147f041ef87be2ce20a9cbe71365027e065800d013e01841aa91810da60acc55e875103de174c0a9931b0cee18a4392848b0d3a147c2a9806719e507be065800d013e01843699181056e07bc0458153122645b204fc09f001a509204fc1f70d9e003404f942b1b463bec38d80cb11fe003436781f7013e50ac6d1824b0ea208b497582510ada231454088c7173a1b3c6d18751045a031c90082ad056e022c524916905ce16fc19680f51612147c1fe844f0892093c3e981db28c5) (ReplayFast.packedGroup 6 0x34ec49b80f3081a18ec4469293042a24e41228c45105a225c408918712b229941fb86fe9273085420680150026004401d801f006216f4386870f0b8e1714195880d101e1a3c5b58aab0f8e17ec308851121f2076c79c8eac923f004c00a80110dee45d448f9282924f476c386906a826f004400980150dee45d49418137232e247e44683132525113e16f844e826f177444692930dee005400980110a6e38ac9418c23177a04dc3248bd8826f004400980150dee14dc715802928f204dc8808958911b005400980110f3f22ec00691ee8def004c00a8011117a1e7c31780610dee26423cfc88d0f3e2642446c013002a00440208ef700c11e7e00a801300221e7a43bc06113221e7e45e86f78ac622ea368c62f1ded184e10a82df01fe441c6418ca288cb25641f0c2df0e490c4640588230769083e61388590f3e0eda0c6c4650e6100ae015874f00c22f549db91b900561d3c5ea93b700c22704512828513b2063452b875d1e562bbc50a8555213d00ae142802b07c2083c803831109f5083e30189d90a06270452f896b125a295c3ae917b1e562bbc4118a150c26131c2c582aa805700ac19b8917264d00ae015828514be27bc44690f10eba18ec399833d0da2083c4058c2d01ea10ee6dd8f6b1139083e4e0882311d638545a6836f147e10ec107402b8056294487b863706761cb4368875c805700ac27cc33b212611966018732805729242df89ef13820a140d7888d0056086423282df14be268c4b5892d147e2d347a58819023239941c083830aba1e2a232c60313de0b7c21d820f06de0ec441187ff1ee60c1a21dc3a50b422da2107c43b08ca34846118267041e13dc426811111391196258841d08c900ae142888d1382292452f8db5101a202c555882311d62efc70a8b4d14ae0dbc51f86491a4200ac21d84191176083ca308267074a0e9a21dc51d0a4216842ce811d001610c432743e194a20a1429489c113b2085421d89ef067a0f846f98733101a191c31d8b6b142a292402292be88770a14294843b0b9a13e221dca5114921bdc1788d7108751bde4ec821510ee0f242bd880d20722aac86a443b8a52348421d88ba8da318bc19b89ef123e14a437b8d4709fa297c44689270da200aa493caf514ea03d42bd88d4923f0cdc4f782df138228cc142800d147e22fe66e886910222a7237bc62f06220cdc37b85291a8e22342948717275602e48d384f707de00aa446c9ef05be223237bc311066e27bc06185d50bae172c9f086f70a522bd46a3802a8def28cc37b89c086230c44071833c86230c442ea85d711750c4619e83110e2d224629b91ca850b0a14519486f82062abc308860f0d4a3be241dc32b05ce280a22bcbd108ae4a2a01ec10d02162b7401e451b8a36067477647ed9b563bb40ce8520841b0b340f3874305be32544759265041a34dc3ff87a307020e0c53083090b822a3205ac2f308624a5405a47d38b963a7c3cccff70c411dd679f8f55021a4a322d5c9f7223a249a28bc98f001a269a27cccf727663d8c71544d58a5246c427d889d09aa478c2d0851c89a31f4c3e144a98d421e644484489a08a421a236ce9f084a1fb42e58629130a072412083f888af134403582d88877038c27d43d38ba633e2160cef70d6a04ec3374285850a2702148ce3d14bd02ce31780b31dee109421d40b3816618bc5928c4f052214dc160830d94be4e5c8f08c06858302cc627862f164a0a4429b874f06aa5084a15856d144e0ddc2c3830d1b410a4631780b3189e0a4416084e3066e0efc68080511dae115c1e989c10abe26dc2368aa110dd115e519855f145211b455088be87a70a142af831308ae290470384fe850b297c971828485830a440598c4f05820de652f8a3509f2270a160c2c1136a27044d78bbd0abe0b9c4748233136d0b06160831593ee0c4e2c3828485830b9c1608a332952157c410823314510b065de8c91191d0a46714862f0166313c19b829114be28d44e1856d144e0efc0288ed7058213e2148c57b0e86313c70e85ab0af618bc19b8291138215b44d983bf00a23b5c16089af1d160c3633c835708750b062d582f10e2e17545fd8e18852323c43be88eb171a202c2bd81af1f560ec4a54836f05e249646fb87170b5a44d41e940b38c5e24e4059800d0c2e1d646a386bd24c60ce476c828b001a1c642af8d53136e273c5148045035e03fc09187b515022e2c55e832d0af6372a145c9c113b228fc50a8a33035e337402280ff20410a163a188eb10162e347d540b3927202cc31784f7270610ec06bc5d5095102ce49c85370a5214cc142828b052214cc29b84eb0166276c3f189c3142e1dd40d7804502461ed45408c8f140a122490340b38c0615c42b985330a5214dc27582fd0166262c4a98915139a3dc4504804501ae16d42c582ab104648247fa82c11b510aae02281af0f6e202c6978123246610fc7898edd01ee0eec41d40d7835e1d0c99288eb13ee1edc17892cb024902ce5de858711d623bc47887b710162e3443c877d0f3a39e47d589ab127626c491992091fce1e2c3c387a90ed2312406b82eb02063d9405942919382276452f92e3146628540d7804501fe2dcc6ce428b927214a4299862f02a60a2c00d85d5213a0f144be428b8ba63a8491a81c905160a4c6bb909c850b24e4299852902a618bc1558729061a)))) (q (q (q (ReplayFast.packedGroup 6 0x17e48398a5f20ca38f21ebc7330e62191c3ae43658966188475093471a510c8635c86bb00510aee2df85c304390a4e3b283d70f1105663258158840b0bc41b54175910e1d02077c2e705be280c1c989ee81130bc40778a97011103be178808b04ce193c1b282bb023a03bc19283211a421c5c0ba820505261764294806b1c960d5423d42db8ce219dc245847a82eb022c1788d210e2e148410282930bb21c2c035847b1c9503be178864f04ce0d9408e839d016e03bc2948d71159a34849f9408985e2022418f832128a20d941b5819702ea00a2044c2f112b2514413483250e2e176404093e1016e0d9c0448029033e0b6c042408981121ca41d3495986ca0dac4ac8197023a00a4394c5a7187a1ca428f4175816e05d4077815b0a5216748f24961952a1d0a25cc7510ea6358c0cf802886370c6c27d442f884e36ac81c40f1897238f204dc2cd1a8619e404d40ed944e018472a404d8a72013432680f11b7200646348089085e03b24aecd9300a125661b58365032e0e9a49ecbb9127a25561cf839d005124f65dc875524a216a4014435b93be0d6c4f1493981c20202489c58d1dfd1d9e9008aa101011c264898a508df70fbc2fe46ef84d2430a284c5cd0ddd14062e28ece880f0fd420343598a42146c28e42d78bf617e410083f700d902d62e5842b19ee02d2160c35900510a4e1498204832336ac77640b5816a06420d3c5d301161b248f540e58ba6122c09d80e483230bcc9a84085833e355a041c5d30052432483d408181020214041802881cb197430d403f807e19e452f80e5140a142498a40e5807e297c6fa86910cf21ad42e9822f262a231c5af855f1482053c07281910cee099c39d838513e251bc0d383a68323297c34785d30d6a292c98a88c716be157c52088c5150237d40ae86d7134e24c433292c313e20b7c81e8dd10ae21d9a072c03f1bea19e42e986b5262a231c5af88d10efa1a443ad86330582064452f855f148219dc133873b070a27c4a3783a701ca02245e842c1807e37d452f8679262a231c5af855f1482053c348875b0c661bec0c8873b070a27c4a378709034f067c2ac41918ba61ad498a88d10efa297c3328e3d258643fc4f8403f8eb618cc35a85d30e021c0c15f8a5f032224e401f4191940a0b9c0d38e44807f1ad4319875b0e060b5c0368a5f14ba0b5415f87010ba619c433784a31fda00a40a3871f11a21df4072819106ce0dbc0bd83b7035e15b44e18a270a6a00fc2808faf22ed06462e986b50cde19c417c8faf058103960cd8191075e0ed41c281af13e2270c19a80e51b8524e6243866e926f05242ab42c18ba60b02360c6c10d7e00a2497c41f1c591dce53687730f1222a4342945b0d5e247e23f8d429183174c81648bd801a28a245dc9fd191e26ea446c633044d21de51d81b98abe295a0acc1b902b112467b0854f1f8216b489b8491125d063e0c792c90aad21be17389f690a3082c876484f96963162416c7790ced0bbe19a804d0c8a07fc30a91c105de210c17a83e91f3920ae006882b0ce219bc6e7806b027520ae00686950d2e04ec6e786768f3f16a42d380288def00d401b8ca28c3f18dc0af45518c8a2f2a291cb6b185231d4700843c893b15444e74465a6061d4c25a875487e30f9c27b42db8a3e14b4664423f9abe287a09bc55b143104ce27b84fb09222682087c529084218d453a81099c8e03b204dc09b1e5e3c4a079cbcf0d561274308407b918a2a0410a88cd1556339c30640418c5a172c310402980522234949403b91822062018c28f05b500a600593d10e362c642bd8587021e4a0a00fc3511b0209cc12c401d95c2137c607840d19c6164c43740158c66187a009c2150e8243b4008c8eb0e1e2a8a005c015002600443cf807b288a004c008801500160074949802901e61a840088013002a01eca228029003e03ca014c6351a69007e01892832526161c03d94450e7e23ac69b8029191a007a014c0312506002c009801500220104014870d09ae137c45e882b0a6603b43208851107213da00fc031250608fc2c3807b0026004400a803b003e1cfc5f188eb171a143c49e944500624a0c0058013002a004402080290b7e34ec32080ed0a7231c48cb407b80624a0c0098011002a002c00e807b01e62234254929280f7004c0088015086600c403d884f0ba62b0a03dc109252600c4941858700f5042600a813280f7004c00a8011001600748b2873f0026004400a800b1d760072018c01300220054005801d008201ec8ba88bd006214b42989445232e131c1f88137021218dc428947907be3c4c41e916d021e2c5c5ab929287e3004c00a801122ea22f429180110026371a09bc013002a00448ba88768063004c00a80111c55002e00a8013002200c48ba800a8063004c00a8011008200a409b94450c8e16b437b853324c6118c94983a707e220b441580150026004401d801f0062154c27d80c3267251bc2328c22905b005400980110abe22ea37bd283002600540088137288a22f441685390dee465a416c013002a004445e8041005204dca228647184224dc291c0611a19002e09b94450c8e004c00a80110082002c56c852d00c2148c6a385b08def3aac949800d1a1904de00a801300221bdc09b8d3b123e465c416902f109d20b637b891f232e14dc0088013002a45d49418041026e) (ReplayFast.packedGroup 6 0x1a7c32e80a0882f482ca104397872e00340708b970b9a052467b93b3010248042bd92f1118a2c5c3a192ec829317345dc8148872f0034070868f14be296c1cb8a5116f20bec971439794be4ef458e42fb8b9a053423c9201084a17d40d3cb131e0105362e681498e2e4ecc4c840e1801a2e5c1cb80e1034e1ca452d40e18b9a0e5c0a48697172e2ee400690730c523f6438b882d03a60bec0a680e10aa613ec6ad8b110b65069e0a48b97001a41cc33c81a7270a14ac20b84d514ba4b545d544d58e3e42f446289f111ca278a20bca01198e27720d3c00d172e1a3c839815d0cf2069c9ab936b02363d0c484897f128e277438e88d9118a0e2c58b8deb15da3fe42b88a8e834f1a5c1cb8695233e069c0e9842a834f1a5c5cb814917720e5c83985cd034e02040a680e10aa613fc27d83f50a824ca48da8eec82932e5c33c84d51226052452d8a0113da288c20b89be829300345cb9365172e003434783971226173434b8629105a41cc0b9800b02922f545da94270a792ed6347800d072e2f545cb8679122614b45da8bc897ab1d745774bc994be4b8c3a18c9127492ed6976856d2856161c5da4417819a105a5a7c75d1e4d244e4898b97169d20b623b86c9105a12ca5a7c00d26c9244e26a8397172e1a5c34a85cd233e244c52d833b24624ac439981730e2e069c0058467162341cc0a489370aa619749948e9e834f11dc0d34913801a1a3c2b6891314450276879809c92271d7436544d59b9200341cb8b9709aa1ca69858a0314be1c7c4628b1715021d046b6869f04163a0226acb97283e19e485e43978d1e2e5c33c839709aa1ca438c800d26e11ca60068729140a27f435090530b6a2e82394c00d217a27c44f48943120a25ec38d8cb5118e23142c58b5f162e3fe448944d594ae2f244ff4397801a1a3c5cb8679072e295c52c8a5513fe27ac0048e2f02be235c3218b19162e4b743a14397a0e60e5c26a800d01ce4e145a785370a56284c52e8a4f095228c21cbc39709ab0184a124397801a1a3c5cb867916223f6426a800d0e522944529839725be3682394c00d17aa281452f89f11c5e1ca446e4bd59fb200341508bd517b10a8635092e30541269652f92e314a24ef4150ca33142a26941504bd9940a27cc25489f697ab1a847ec874111d223b45af88b11c5e315c4ef4b1194b629745008a4f13da1a845888e2e979342f44f542c39ff20b0c6de4bc5829a02025dcc47907de522a5d5ca5b13da29745d58a00976b27d44f08a2717570df46d046b98d7227c25cbd073029e155c23c82f997fa0bde17b82f8813b00a4364809c95cf140c2be8b9725b91cde94d92b28b5f2334462807b15562a045c591f7188a0414386870f20e23d646f68796837316bc0dc8ae6851316446259082837316bc526899b12c6249433489eb051206e451d800d14b21cdc2f88a450b7e20e469b816b14ad1cde29b85af149a19a44f581b91476003452c899b12c6249452b875d08921cdc10a833b13a92e9606183e0972f003451d4b938a6e1cca5b3cf6116cd2da6017894d22fd2d9e4a6917f0cdd2d4616f85bf1da92d2e10a92be889311248c348fb85e223ec8374aeb85be2baa599c53907ad1dde75f877722912b9e5998a208b5f16bc573875c8b5f2b9c2d7897d148a2d2c19d8339124a258c4cd8a5913d60b7c4ea81e7168a295a5a5ca571f2a4b42575c1e7168925f6577929f0c52172c794853716ca25f474e83648b5f16bc573c00d10ed221e2af8a3a8217042c93d45af8a62221c5d985d30cd228842ad8a3b0b5e1c5c2008cf7272a4a5447c48878a6229644438f4300c6174c57592950a3a14842bd80f515cd2d160b583851bf92cf67b983e08fa7006c21287d290a318d42108bb50c421a7c4284abf833e2afa599c0611fbd2cb629983d696331d7476c4afb81662bea58ac9ad0626278a586c53709a52c26298810d22992bfe0308afd816618dc57dc75d18c52bc638a8a9585e62a52573ca5911aa27aa572c9db1d32285a571c42517c91b2e19d86ca95b30e7c014486390c616ea15bc2b70455004e30189c513e23d5c0094ac785be180c6f990ed1f3608542b189ce95870b7c932479b94f20e143cd88dc9547190c5514ab79916270a558c5a720cd213636686cf0051006600d80190a5a106428e8521033a2132551c5d1255d25763218d3f0d160cdc4ae4aa184422b9254ac2f5252a1e62232cd511a36067c23285ac9523046c4e34a8d881a343c60747138fce1c4a545c58114352a1e388870d09be282c4e789b719ae28e253eca3509be2902535c80d15562dac4048b9d0b7e085462281e7257e10d45824a6593ee26d44f18fdb0e85030606080808d8b00a42d686c51579284651685911471240616689008f331e6430d428f93c6396c2c3800d13e109562e5833703fe044c12a828f03fe4252084c1090a39027e212809e941f067c2d649bb8c86318a4d5c2410081268616c8704932f0bcc4c8c2f50101037e06f8080930b100c020497d8b963b14397833d1e4e1f4c1fc8423268d12d625a85ac92f317343478ea892b3382c77348878c6e34fa17cc2f901011ca640582fd1fc51ae650289890b9a1ae4385c5f90bf60fdc1f781fd03e601b404080e109f51ae6502867914be38bc471877d14be40bc4e18f7f1409122e52585cd1a422ff417c808107de)) (q (ReplayFast.packedGroup 6 0x72410143e585f622444fa8315161a271c166887d0efa234a18ac901112227d4455873d0dae0bec4d783e50c6e2c6418a43e5898e10cc484897f128e271c8978d43008a1aa45b1887d108e186421f8613105e0f925b1c045059a06bc3de87e70efa04946058c3524960c0c39c838e920322444fa88ab098e24244bf8947115e22d445b8d2f10f21df430c918b11a626bc0d785bb0af6161c4fb91b120720f44201843891a722444fa866913ba43fc50148ab88661a9c469912f11561a9c2c58b6291a7162c263873d0dae0bec31b8b0d163226bc4fb81af0b3248e2448c4eb284118662c6942c8c27131c8c58d970dce1aa43c988068b57265c38b4523808a172c5b585231d6e302a17dc2fb175510ee3208bca85f70bec44889fd087627fc2d58fd9138e08544f98669135e011449381af18ea27dc3f286191ab516ae4fe82fb138e10ec4ff89dd1622369c502443b85f6271c44889fd0c7610ec3ac92631a8e3b6448089f30a6e27dc4ee8613135d10ee448843b07ea36ea21dc2fb138e234c4ee8a0513fa085444889f30cd226bc2d58045035e14a421d80f518760cc2480c8910c7627f417d89c71db22ba44fb89f30cd2249c4d748d3940627f417d89c7042a2814484897f128e112217dc8910c862e244fb852914060bec4ff8d47114e281217dc2fb066e27745019331067626bc4fe88d3140a1a844804b8985f60cec4d783131622281217dc8910c8627f447a89f317822d744fb82fb0eb228141898c09135e137c5c489f885f722443218b5d13ee27fc44888f50a062f2400689f9205e0bea5e4c50313fe2f644fe4bc19b3622425dcc5cf01012ed65d8903891232c444484709842a1c22448cbb513f628145d58bc913e622444e38bc113fa08544fb8a050b0e24244bf880b191a084c5dc9233020a040c4c68bc2912327dc4488313135d2f265da89f7140a161c4fe89fb0b7e24244bf840d1a4e52745e0ca05176a383c4fb4bb59a22280c5028bab114e2ed44e348a78a52116c4534bb5976a27e4502858113fa08545d58529140a27ec5dc80f50a42100c6838bc2977327f410a8bc114092ed65d589fb1a2228144fe8bb5138e08542948bb91786100c81c85210af603d45e0d37f0e852ee644b8aab102223b41988eb10e852ed62948a03140a2e24453c917114d2eae0308e58972f4e341ed4b8986760034030853703192de633480608c0f1c3c303832e8dd30784374903a962712845894b23898e315c373849916270a7c3c941e58cfe07947964b119406234e00688d295e714b45c4804f0c6a10840844ac7a62623c2551d45b16452a1e33f838103d2410a4dec2e501920c22374c70d0e221ba24c8c7d9043925262e485e70bca07841494271859a309c0b482710f26201c6a1482b8baa175c9f042d7a0e60b5a3bfc19d251d1c262df8a8c8d2b131c52b4217a8b2085a2d1c73d180d0a861508a5e897713ac2d143fd8e1e41c2041c01b010502662c3809887ab0c4c71e40d78036035a179c01b15450abe00684ba805b1b1c0164247855e091a0ecc2f303b1056e66882f681c71b1c643408181c602020a5c14b010105460a8808081bb037404040db81b602020abc157010102fe05f8080817302e404040bd817a020205bc0b70101005e00b815a8223005c08843c393b22bcc50a4207840e28940048e6e840f1a3c43b8a5b01ce295c0048679040e14ac293882d0ebe28542638723119a231446788b1162e21e462b8c650e11081e07380090d2a1a3c33c85cd09ee0fd41f782070e2e0f5417c83fd07861dfc2d3927c8eff002434a85cd027620ac0eb867681cf002447288771466039c4e08a3f09be1dfc2d240e790ee296c00488e5147e28cc26f90730e4623145c593cf0e9e039c29a8bc08b5f16bc39049138b263c7a480c1190e81239651f857d14651c26768870890ef00243a787ad8292190c00486950d1e17347ec87ad1a7e14a427b83ef113a2c6438b908d07a91eb60a4902f1fb20bd4004868f10ee491417d89e5147e1d244db85f585be1eb217dc4df0afa0bec5c6887511ca17d450a48e58afa131c2dd855f10591ae624586b88cbb06e44de43178ca228fc9d289c121be28ca103ca5714be294451f93bd142a160418b8c568293002432e82f50d1e19e41038df31c1205244928963133629344f589d5042a11220a4ce090292004e00989e8829329dc824838511ae03d46d08b170af61d045668148840f081c6f9894911ca1a8411f48e5847e2b1c0094207924a258c4cd8a5714b206e44f589bd040e288232ec0090cba1d3a005c79f20b2002a416c1af13811ca66078a0a8cbb0bd4839865d11ea14cc1fa8e910679197600486950b9a197438b852909ee22741f780bd22ea0f540eb813b078619da32ec68f20e6002417a865d0a6e4e1232ec679248a2a1c5e3865d150e2f1c2fa857d139e28e483589b68cbb43bc54382fb10c221945af88b114ee24044e245f58abe282a17dd4190a1e303c07f89b085eb2ff417982f5010241cc17d80eb0a0d07660fc81d88b6714cc3a744d59bba28921cbccf71ae2020217dc0090e9d05263508a1081c3297c5198db71381028652883c919223c12004c00d172e03841cb80a102920022050cb9701c20e5c0a485cd19ee18a417d800d0d1e1a543ae897d0e5a14f477a808105e607e442184431d3e) (ReplayFast.packedGroup 6 0x230416e820b04761f7454089dc8da3100c20686d114a5200e52f8045134e24c44b78a59098e25141488203100621143e18441087e294c1e884030ba623e44d648038cf6079c44488b51006450c2f38f07059215cc38785c307ba1e2c18480c50ed1212650b89db164e2b9235cca950fc910d697685370cd227c44498a5f26ae10d42ee884911ba0e1439d867905220d5c27d84f701ba52541fd4435a5da224c525866913e2276c0788a5f0a6e28d450b86b90b9a1a3c4bc8a5303b6239c10a840d086a1f2a449d2ed0cd227c44ed853701e2285c51a89a71262296426382cd1126294c10a840d0326292c2e68149114a17fc1ed83d11c9a117421c4bc187de0be2452c9db059a076c47382370ce21f8434f88af1dcd224e976866913e214dc35c85dd178110d63388893100103c60788a5e832708540f38b511e9103c64528bc9144e19a49ab80f1114a2f24513866913e214c421a85cb084e4eaa097c0c3032604ba21ac531178218bc42a8baa81e322945e48a270cd227c44ed8531142e294c0788a4b03ce16fc5a887df111e2d2c6628385086a2c82078c8a51792289c28180f12362356c5eac12711392f262758e5706aa01841e79356914b22949764bbb97d22962452c529177640e445285209777276c4e18a17008a100c50b89c32362356c1e880c3087a211c3de8bd6977314a481c8521033a2f225d0cba114a51ae652586290d712ede06e84fa974328d45d0870d0e22335a5d0ca3501fe103410a8c3320da21a4387881113b9005e0cb801697330bc42ed831b01020c925acc2f1072e09a454986ee895f19c433a84af08f52d5e62b8a5881fb0cdc6ea40f981fa03e45374b27952a22d258ec3d103a52bfe1b78ebc865b022c04385ad176d069643288b11a862764586874e81ab03fc3c587870f521e4c19681a505d603548ab4829941220a44da4ac79aa620a44db4a95808a06bc2638b9b108a04948138f1294fb28d453e8e4d10c527766178a34935b0bdc38b490b95c64eaa164c2c90d063152216c537085a037409748bf93ca22fc4d648e191be2384458887918aa0b2460f48f581fe44fa3e9d3bd14a1119e5938b570ecd109e31487d283a718a474740bf8a5214b405f8f5b06aa080c03083cf023502fe7ad8061017e05d631b85d302e61ad44418427051a00a205fcf5b15fe4bb45dd8f5b06aa080c03086370ba605cc38b84270aa6153c233847708e202fc01492b103a632b497a869f0cf605d21e7c5d30e2e265c54a8479084a10041e748678d6a19c230bc3d90bd117f606f80c08b2b3ef41cd43e587ca0c8a2c9c58f0b261e5a284c6a70b2a2e82283d46f164e11c4348855706ae055a0e4cec50bfa17e40e486eb19f911b617b842a87cb141c4cb439d8ba22ee20c3c53115de2d642e5851f0b521e7c3a58cfd085611b411280b9030d03ce07989ee85571d443a9839d0f3d03ce4e2802f13da0aac4f48215135a25ec48289430e3e231c46688c511a222c45558b1715021df47f789dd0abe279400689f1163a004c079921528be4824198869f0e8603ec2bd87730a12279a155c65313ca00bc4f689c5001a27c458e89ad13ca0aac36b8723118a2a0458b800d13e2180c4bd89430ba61c5c16e8ded21c22aea155cb9913d500be19e802f07ca278c5e782ab13ca174c38b811b04060d5417b8529084a219a155c33d005e27141f289e3179e27c456389ad0a8a0aac4f5900713de14a47ad42ab8d4e23d44ef8603120a250c5a684c7055623aa1f2c9ad11ea277c485800d0c2e27944f584df0afa0f92485c9ad062627c247ac90b1b9100be01780611ca100be4e289e9067a23d4017853313ce1ccc32389eb285227c45e7c00d13ca194e2af89ee805f271419e88f513d208544d689df124e278c29484f7113a1ccc39880f50ca61bd43ac802f13e227949bf8b4c91eb27a410a89ad11ea277c022892713c614a427b8b5d113a18ec07a89eb02ef31d40bb87dc958f26b44e28bd5179e27ac563874097ab27144f4821518fe43b44f382dd17f9004e39e8012979f0cf480389ef0a523d7a5e0ca5f14962f0452c4bc9a3c64d741fd84fc97831e6c4ed4bab8ba64eaa5d2c17b06d12e262b4878a88d31a942344b7f94a227642df8dc096c733b44e04b118cf6482a56cceaf06c9283e4db80cd143527ce361890195b21d52469c57b207122ae26f859301fa143a005c75900ca2ac400548918a6e2eba258c2cf07690af625882bc80fb1b0403e8622884f16842ce8028821b046c101410b8a421474086810b032100f621284270079133631884cd0e0120be3c3880703d217aa3b1cbcf0d56442a34ec3df0e1a2c3c3b181e903c23b9473f46138c5a001a2cbc5970e850bfe2df8b9d16be20645bf82ff0e750bee2568a0e84db386c0404203912227d417d820313fe02cc501855f13f20034309852904d9184e10189ff1406157c4fc800d140a22444fa82fb01662774484897f128e2e9427d426d85f618bc29b8ef704da2302101cb11140a184c10185711405184e2b98a0287cb131c0d78862862b14cc73d426d8806082c34e42038e7a1b5c44889f505f6080c4f986350a663a12101c89113ea0bec26388ab12020c54586853707ca186417d8433225e174c26389c71a8619e4354869f121225fc4a3861314da27ec3c4862916b233f42fd826d0672))) (q (q (ReplayFast.packedGroup 6 0x2e8c481873d05fa0d14548881516be29dc1de83dd05c23cec2bd9307027241e42a286792876095c1d983c102ca12147d382d717462e741be82fd068a229c3a188f10efa3da429b85ad25fe05fc2df8bcd10321e1c058845287bb2d7c53b8679102a50ec12b83b3077a0f0498383dd0bba2e8c17082fd068a127460685491cb90f761d98345114e1cf472692450e8623ac40583bd16be2054983816514ee1214a1d82e11f4e0b5c5d1837d15ee2b5c8cc86f70f0e06ec33343c18ba6219a1dec3b30dae2d7c40a930702ca29dc24282e11f4e0b5c5d18af71ca50ece5af8815260e059453b848528760b847d382d717460df41838023014a1e3c3c387cf0fde1efc1d983c114f2352c0dd83bd03d90f065108b490cb90ef60b282fd068a08bc7a18fdd1efa207c03b86a9162e05142a3874487672d7c53b8485102a4c1c0b282e11f4e0b5c1be8ba328760c1c011878f0f9e1e1c0618d5b15ae06ec4cc81ed04f219ec4b18667145d0b5e16b83998abe145a16bc56d130e0b5c4cf809501260df41d9881f162e0e6406188b88733356c5de898a85af2e8c1be82e11b9a0b5a1bcc54910310b5e16b82ed8abe263a16bc56d130e151428b84fb09fe0f4438f88cd119e30a443c8f6d1cf2149c2c3898a84f3177c811426b801a255a12ec3bd1e69062e0ab836a800f0034003818b01d909068aa80288317190c003411f9f8216b42a740af8e362c2c373409b8136285c08f80af1496062c1fa92ec8317292c52f8a5d0e36231c5af855f1482062c53b89f125da13fca20839d05ad02be52c809b023e2974057871f119e2e6c4628b8b119a22c44638b5f14be4bb412085710ae615b41e88a17134e24c458d89c31e9a13fc0d78a350186423c092878b0f0a20cc02583e31a8616d474940af94be297438f88c716be482c5028b9d134e24c412085e50bd60bf417885c303b61cec1b7817104fa4bb42b880af2809090659a89f0823f026c52c8a5f0cf6292c2e68a17023e4bb20c5c62b000d047e52f867b149619e444d8bcb000e0a4204dca5d14b2047c525818b0cf2173412e89f10482173433c871b119a30a45b588b1098e076c0ff89db059a3b9c04d82370d3e270c105829125da03a42e684330cde11dc27f92a9268e0f442f88a350872188c2068a5284bb297438d88c71746297c1c28db304830f6c148418b94ba1c6c4638b5f14be50e408f8a4b14ba296438d88cd116210cc57288c716be297c2af8a410c26482c50282f103fe062c19a86890c2a47042e780da8317047c5258a5d14b21c6c46688b108662b940ff8a5f0abe29043098c55057e233c43c88c51502269c498896f00a2270c12781af04162eec2b985710932462c0c58330823f297452c871b118e2d7c52f84330bba131c46688b10cf62d5c6f08c55058a0b2c120839907ba0f4446788791736269c498896f14ee1cec4f8817107561e1c5dd934d09fe2c8c95380c30316047c4e142418cf61c6c4668c29118e2d7c5ce84390bca330c2f5849f0b861acc53b81eb0fa222a2100c5c305da1e820d8c71505ba2aa2024c1e70362352413c9097009106c60d8878a83fb05ec49b8479018107ce06e84fc81e717341ed83c101e61c5c0e680b909f503ce29482130b9a10ec1ed938d08ee0f042148537040611c4006824103e60de40af80f3040207e412e41f383e607f412ec06d178a154a120c5cd07b64e3423b83c1001a38742d681cb0ce21b5431492190c424e64120833c842700343ae41938d7619c412e92c48143084c3568d12805f02840c980ed005e057c271820281431904050814984762ff2050c5cd029219042fd85f9040207e413583f300da0fa496980a12386052c5c140a180c203b47ad80a084d701848bb826a832719042e681932176052403085fb0bf20fcc1f486ff095e4e341ebc1cb011645da0c9cb4f0b9a19040a480610bf617e447383f307d212ba078c64116a903b607680f11fb24bb2076c0f101da27c421a83d70a66064c3238a5f070a292c52985bf13b6079c3e58b2110020f445b58aab16963314021840308c5064e07883d70a66292c21a8a5313b603b44f88a59059a064a21ac0f10c6a03b42e987170236080c69082f708361e621ebc0ed09264d5a18dc0b315e503b607680f10c6a2a5c11dcf23132d03b652980f1047610d407684e914bd03b607680f1047610d429683d70636022221ac52d06720f5a11dc0f104760ce4599423b946a276c529821501e2270c07f823b00c214cc198880f17363fcc5f3423b938628d41ea8a5e81e308ec4f884351386285c07889db0c162e842e5862925da150c16b460b94be08ec4f884351386292c976860b0166296433d88488c1703c44ed843513862e8450b423b847617344ed843513860bf450b804501e2200c33c860b108e1f9c5d0862906ca17ec10592108c1710d44e18a1701e228d44ed860b14b2131c3e188931e25182e4ed8a17086a270c02280f10c1628d2401c23b13b6285c21a89c3008a03c451a8803108a2294305c6d10c1636ea452ca59098e0a443e18f130012224e58e8a52900708ec2e682fd142e22d44018a590522315c004869f1c720f6a401c23b0b9a276c21a89c305fa03c450b868f12f2239c33886b5174108ee50b89db086a270c0788a351496200c5d089db03ce10d44e18a17008a03c42e9862f0e2e) (ReplayFast.packedGroup 6 0x15402c809128ce260204ac355131d024605785d30472267c0488993012a266c3478f1103b60aa204ac095012e0aa438e81db119a17ec4588bd2812308e44cf89a3012a025c39188cd1162024480e899a8123025411c899f012202bc39188cd16d60d5c11e4239847202cc4cd829128f908e64d1809500e601c4037805900aa025c02b823913360ad4300867b0dce25ec15a88af0fc23f5a15ac2d9134602bc2e985fb00120bb211cc239015e174c11788c1056a0b4a11cc97b015e01cc038806f00b2015402b82af0c020c0c16b834704720d5e10588c0868f0dbc04a809316d620941d6430380ae0164037807100e6015405782af0c02268c77b88c115820f2c10582f7047225fc00087de85af015c02c806f00e201cc02a80af055e180435a897b1346174c181820b04721f7c16b897f06d62b043388df5029e039211cc1e7012a024411c4303815e230216cc1db134625ec04a8093070a0edc7bd8822855f1a3c1e042a98e3a2c0479e4291815e174c04a8091104620943f088b1047a210480241bb812a024c38e8cb311a104563388703072a0aa416c40af812a0244057820b047a2dac412947c815f02bc4cf8635130618bc4cd85d30122025c08a87e50fc22114457843f0806189434f9004822b02bc4cf805700b201bc038807300aa06ec3008f3d0c6a18bc4cd81151a5e22bc4d18095012e407208ac9830ba6024404b8f6d087e178c201862522da01d434f8d7a815f1c744668b6b03761c6411780950122045411e8f3d0416076c0578721119a23146148b1715020abc32c8303064a0dbc14843038ba60bc44cb897f083645b44d489a6855f174c04880970d6a18c47d6862485231c745c893dc84f30f9c27e41c38ba6070a057cf3d037608bc08a805700b201bc038807300aa180454b80af132d070e21286250a3a1dfc29040af818602440498721118e233c5ce8b29173604944b980e9130e02bc33c85e309e613641ab898e815f025404b908b130618c4057899a837718a431589830c4e266c4cf85d3012a024404b8721119a22c45b58c291e7a11040ed83d117a617fa0c1c075013505962e6834681db174c859407581da01d40b281830c6e3a120c1c18300ea03b40dd8a4b0c861eb42e6870a8377059452c8a5f0cf6294c2df81bb146a060c03a80ed09ee0f442f288891736211467d8a1703861d7439a41c3830601d427d80c3146a2f9c4e141bb94a6060c0b28a5900ea03b458c86430c9a297c5258a170cf616fc14884f716d220e434f8d94830701d407682af1cad0596976807501da059427c89c282cb01d427d80ed00ea030c52f891713e20e1447f8ba31042385203ac0ed25da13ac29b85330fc6270c50b81650c6e060c4f8807514be45f41ea8a0500c61d9c46086d10af63b3203ad2ed0a6e270c0d781650a66285c27587e30a5203b452c84c70ba629f438b8a5f00ea45f42488a0509fe26b423c818e830703b457e8165a5da14dc0c1816513e1060e9768537138606bc5298533142e13ac3f180ed14be157c520818322fa201450288751a0244842bd8bba8307297c076864925da14cc29b8051066e2a2427587e31386157c520852922fa281489085071c3a2e1a041c4791f82020a0b2ca53138624c44d384eb0a5214cc3f18a1700ee1fec3da881b13860bf45f3830308a102c6260849680ef103407f8a811716328c619903527de30e437e40759bce14dc4e184eb0fc6190c2ee917d09162812000c183000201d45d1837d05c20c1c21d89db1d82248c012816505ae2d7c80c8e2e80eb01dc117843b004a0b5c5af82e11c5e121413c8075103101de5d1837a80eb2054983854900e900065d1837b16be38bc1be8485087609fc01282d7102a0b843b887c502be08bc13c8819000206ec03ac43b16be38bc13f837d090a0b5c012878f0fde1dc43e2881505c20d2c058814500ee070a000c00100ea157c7a04463962e37aa0ddc43b16be38bc13f8485004a0b5c0dd8b8882cb060c17e8165045e046a0b2c43b102a118c0b2930688c700945af8e2f0cf60df42428ffd05ae2054170878f0f9e4e240f6443b86fa20720ddcb5f0ad238bc24282d7102a0b840dd8279103110d6510867b14390ef62df8a2a857b259c4948a6e851b17349d141bb8a9239940dd834e83072d7c006837d0e9e0a344b68e2f0cf2205417085cd154e0fdc1f78183095d0a36006800705ae20545d18b5f06fa0b842af8a3d123215cc717903d090a15b43c587a9060e243c9cd4007877a001c5af8e2f051a205415e86790852221c33d896c84f309fc944827888531d649318bf90d6e1d4c0cf943b04ae19cc68c84ad23621b121dec28d06f238f215ecf5b051b001c1bc8ba316be0df400680ed086a0ef41578a27051a10a4525428d801a03b40b986370d6a3bdc15e8cb92526270c7e0828d0a7211e499443bd801a2e8c1be82e1077910d60068ba306fa0b8403083bd9ed20de41de4429a7ca29621dec537138613ac8be87e2800f2e8c00383bd06fa21dc2e683db07bb076c6a543bd800e00341bc80ed0c862e8c2e58ad703b600242fd40078abe001c3a785290a6e49148be89b6876736ac55f400797462d7c3b6837917460df41708629000e0c1c7f9874e86f320545af82e114ee19e4a1d930704ae0ecc1de856d07820f7450f80610b7e0de450d43dd877a)) (q (ReplayFast.packedGroup 6 0x7602a8033003917c602a80332379083e019820e8bd700cc02a907e881f00cc02a840e87c300cc02a83e08bc700cc02a8724889f0154019844e841b0154019820c8bbf0154a0242958066015414a408f80aa00cc04742538066094a125c0550495117602a845c8b9301548d145af80aa3f4a2d1c0330ed5085e02a82168a8f0154770454380aa1a3229ac03300aa2f72297c03300aa462a28bc0550de1143602a80331b51141e02a8033157504f60198055027905ae02a803302d513e6019909689d301548f444db80aa00cc913438f80aa0e3a260c0331cc912760198d84892f0154019915a87fb00cc1fe449380aa400a248c0551319122e0198055183d119e01984da88a300cc772443d80aa3bca21dc0330b910f7e01980551e650eb60198e40873300cc02a8e6686f700cc3b7437980661d921a3c0330ed10d060198760860700cc02a8a6c85db00cc02a879685b30154019879285af00cc02a878c80f300cc02a8078856b01543b842a980aa1e3a02fc05500bd09e602a878a84d701543c4423980aa1e1a0f9c055155d06ee02a8a7082ef13241898ab682eb32345c693ef19de26e20b1c9d914a23ddc503414d96fe2922090c055006610342d7410b85ce280204ec6390ba60272066c52f0eea108442a85210bae529a00fc0550066205417387410e86316485b90e70942399c03c80ab0fde007a057c34906a2058c7c64039932e14d40748278806700cc11c8966806f137c63940358c721084297810a806700cc5c580cd0072254a019c7b50242252c0668953015e257c01b8035006624ec85d894305be0cbc40787c7007300d401c85132276161c0a64033806600d47694121819a254c090896f02ea10cc01a80390b0e314473e412182ea10cc0668953006a00e4006895709be15f4286812110c905d60ba80cd12a602bc4af8033006a00e44b1817712de00343ac89571122137c2be893b0a1a07cc4344177819a254c01a803901310536135896e819b02bc4af8033006a00e4066895b029a3cac4a58177127606ec4a783df087a211c0f9c7bd1da506ee0bb893b037624fc057895f029a3cac4a58037006614a45d789630d7231d20ddc177127602bc4af814d006e00cc01a83410c6e250c76c82a9129d05de057895f029a03344ad8037006600d42988ca512860b7c0dd8177127d06ee31b860482ef079c5a3414d829a14a40bac96b0ada253a0a6c96b015e257c0a689630eb202cc4b7894302ee255c0dd8175127d06ee3ac896f019a256c057895f0166250c317803700664afc3ef83790d6a174c485820282ef00d42c088d4829b25ac36b81bb0eb903364b5814d12ae03344a186f710122e8c2b192291ee6253a066c0cd066e24fc057895f02a6258c01b8033006a05da0a6c0af12be00dc01a800d12de07cc0a6892a83e725ac4a186f71012001c10181f306a90536314869f15c60532066c0af12be18a401b80351b8a2d7415a895706aa251c066894302a6258c199880d024330a473e40cd815e257c3148b5d056a255c1aa894710b624ec4a780cd05c200dc019803502410ad6057895f0c522d742ad894e85530b7c85242918ea61d4498d879e847300dc01a814796820cc2057c037006a00e405788cd118a2aac540832f0e1e183a057cf890472051c057895b006e00e44a1829112c62f0c4b78037006a225c555881111da0aa419989468553119c5a689568523051c4b780af12b600dc3508d13177d0a1e5498269050d02be057896f028f00340a340af852202bc39e893f0c060aa44b1863b0236080c43b81c512f2239c2e68675078e0be2154c037006600e43508611156a31d2148c96b0ada253c334893b006e00d4198880b10463dfc67f8202815f02bc4a98603047225744a14239815e254c4b5860303e6253c030856312ad07ce4b585290dee0b7c404838517463da20ddc00d0abe255a057c0af028f255c2af896a815f00344b7923b001a25bc2c380350072144a04bc5d10b9e07ca04aca2b186626e2049c26904c205440a3846f00d902469cb85a280b30164586859e80e3045c32e8a3311ca285434a81a50a15016631b85d30d8e05cc30e822100b2082c30d8403001a01c40488a33147e239426f806f19da27bc67c8202812301c431b86c70ba618740b9822100b200342af8a290e9245f410185f519f22792038c00d136e157c4e0406f8afa376202cc5d30d8e186c006879f250a36c41d2874e80971e7c955402180aa00847f5804a80af01540108033151d015602c851700ae0154057405980ae01544c58093012e01c202bc97300de268c2af80910376267c4c78b7912f614dc7f989a3070a4f745d6922880ab268c02a89770376267c02c833712f60b7c19d8973070a015c41187ff060e2d240618d5b130d01660dd899f00aa25dc0378529134601640c6406f812206ec037899e8123024439e805512ee06ec4cf8637012a2bec4bd4095812208e44c589a30376267c02a8977012618244ca8821103e03fc1bc8b1712e625fc8418b0d012908e64d1805512ee06ec4cf863704722c944bd82df00ae0e1441187ff0ada3da44c34239934606ec4cf852928d502be189898a81230e644d1407180e2137c4314073829601b2038c57d0b0e145a037c061131e156c4c340598e7a0e6202bc38527b90156a3e88230fc201bc038805700e6) (ReplayFast.packedGroup 6 0x1a8c51f87510af609dc5e18ac7035e21d43958d37171a138492380f90a2509de4478895191a2e7443c88af159e122c13b8c5484b728ec002825b146d0f560028a370cf628fa02ac00513ca28dc0958b9f14160bd451c811707aa28ec43f8a29035e131c2df8117123225a402a888110e2207c3da9411244a43d42dd8859186e048c2c4805687ab04ac08b8649147e3b643a485f485eb04ac31b8ed905e904ae29189e5077e045c09583d510fe28a21eac005146e148c4f2833705e604ac51c8919147e15c42b983d5189e28ec0d78805098e19ec43a88af21ea31546c6852e8257045c29189e5066e0bcc31b8b5d14521d2451f8005146e02cc51d86370cf6016403a8cbf0d3e174c095861a85eb28a418982f48a47148c51f81af022e1dba291c9192362356c51f83d10186148c51c861114761d641f080748c23001451b867b23f6330a291c91907c20bd602c807485e71c645058d53116508f68e8874083bb3a3465e8ff88257100c04c4005800a282c008cfd90e9d001600289e508661d3c334805102561a2c00882fb00ea1d6451d812b147200144f2874f0cd226dc4e78045059a085435c823c82570bec03a800513ca1d3c33489b7086601440088759147618a412a89cf008a148c3dc8ed3016a1d2207ec2f3066e07fc07e872500a204ac95a82f51a2902e62e6864300b21eb42fc83ef1359001651f8005017228a2002c1dd11ba1ffc30889b705be28fc48c85710e9e15b42b9902f139e3afc00241dd8c2226dc00882fb00ea28fc3ac8a3b12323ff42b985710e9e15b48178537139e3d8c0028823046a0be41014005856a1eac16f83850ffe202c9148cb101a6077400282948c2328fc08b81af0c221dbe3a489948c2328fc05cc56d143614a405c88dd061f1ffc7f99228817314a453b85cd0cf213dc6ad8f630e2e0fdc25781d701710bee48c8a3f05f6273c3c48a3b061e054c4f2910108921d04105869f01b10c3e51c8611061e0bec4e78a3f0cd21dba3c4c0110e7a113e36b875c861f28fc39e80110eba18441878153089e2792187c611136e0bec4e78a3f14720c3c3b7c9e512321bee10a8448861f004439e875d0c7628fc1ea8a2916ba2ff438a8997061e1bea392c1ff0c860cdc12a8c2a85f70bec308ca1b0ada28fa17dc2fb205e014451f844f0e4a2792227c9b71232113c3088a2885f728fc48c923105f627941f080c31fe2283a17dc3bf0e9d004600889b705f628fc3b783d514511dbe3b78a3b0c760bec51f80bf817e1cb23b7c2fb00ea28fc3b78a39002226dc350874111d6202c646926d139e26ec64c89e48edf00444db82fb00ea1dbc1898a288edf18a476c874e802300443b78a3880233ca494f89cf05f601d448c8215147e11244f28b65194a19a431d801114750196101806513e61d423b7caef0a6225f2362d17b0d8a207a239ca29042a249c54689b70a6e19421d9cd5314350bee1d988770b9a0bec14886cf0f3e1dbc3a743b38b9a18a41d98d1a85f728a451f8a3905f62fe43a8875514761b3439a839f04060ddc8be8e73136e4a7c4e742fb90ee28e45148a3f0b9a15ec17d869f0d6e28ec3c48a0b081a131c2399009059a0b2c438883d0ae223da3c4cae91e6d0bee3a982fb0cdd0ece1d98d508e571cac60747878116021c2d641b98e222b4c5c581b88eff197411c451b9eaa29d457a86310d7e146a3bac9b122fa28223b9c87b11391dc66ad91b1018651cc44e41118a522ee4005852100d64cbc08891e30862458a22bc759157a115c253928a8b6342bc2d8476f976a2b323b6c5a721811dae10a870a8d87022c36189a08ed300245cb4765810213ea05ac6690a5202d23b0c08b010e2b223a2cae7145d12ce04587171a3e12ca39fc3ef05ed1cd62d6802927221d52394c5d503290f96074833503fe0f9228cc51901811c9627a868a8e17324c5a646ff9a8e00aa0e4c5cb039113d60ff91b9066e33c427a83e48be337b42f8439d81d60e74984806c8dfb1d0c4f8419d833a10c237bc1a90a5d0f6e2e583da8717173c2e880da83c7078c1c5916e83fb1d0c03a41cfa0be05542a982f7033e06747e0815506ce416c23881cf03fa01b2378c3b9010117b635285ec8c1b055c2ab4453a06e0302153ca31054e15f40068a3c87fb06b40d4845304710ca638788c5150201ec1fe8ded05d908364628b8b119a2aac0dcc3290a2101365a88808802701d4726874311d62e343288e690a1e03d43d180132826156c3948a38802706e403a804d005e004c30685bf0419013619d804c8dcf22ec51646d587064312368c7f5143d0ef61de8a2c8d8b2b4c540926c8a6b05ac405853485130d0411c407785b208e2008c6a100ee273410a929700221d0203bc2890d4208546bc8b3700ed083632889211422287c10689d28513273c4e482891395183652189d11b4e279a03bc2150e7e23ac646860d0e1e43b202ac05500ed0af602a82bc80930154729403380aa00cc024469d8066015434e4593806601542c940f98066015407c46bb80aa20ba06ac05500660352346c03300aa2382234c03300aa11a2333c0550066252232ec05500662c4a138c055006609c2312c05500662a8a30ac05500662baa224c03300aa1122309c05500662d12308c03300aa2cf2305c055100d0a4e02a80330525182602a80331ecd181601980550ee5))))) (q (q (q (ReplayFast.packedGroup 6 0x12c0388a4914ae00342e980590d8e34e45b391b111c9012e006874f009602d405c815b1ab617642ed80dc82b746c45b38773109902e629b804b017219a42e689ef0e2e4a447b182f6816b14dc50a8a57009629440068005146645444328c29205233ea025c59f009614dc2e986c716ce13da038c0b913b200344e0882d00e2012c3a74071942a295c34a800d000a2944268874f14661dc48d887b907a20b42025c0b913b2285434a80b50c52172c0068005009628cc1b28ec307a201c44e08f1310be20f2038c6290b96012c05c80b506ca3b0c1f7876104162854519800d000a137c47289d914ae1a544f7892d167e0b342fd867918aa01c40d288af116a101489d87e110f2040c11b8fc70aba1822025c0b513de18a42e580b900a614a42178359080610949d5820306e2209c0c3804b294e08943698cfc816b02e4006859f0cd202d414540b9801a1d3c006800502b628cc26f88e50c8635145b180b882b7190c6a2805910fd02e605c8a02800f001c002857d000e259207ec1ff0c6e2c9412a884309ea116407e40c78192033c1444007818e00343ae845d0406056c324823301660a3c0038809063f0d5c8c34233818e00343ae815b0c92117410180611a8a08cc147800710420f5476f423382b6031c006875d0c9201846a2845d0af60efc028868b1c3648042a993c327ce0ffa0adc45d04060b9c0068075018e1d741d9811b01664b7c7f78809102a15ec79d40c78af6031c0ad8bf91c9a08cc10183550e5a14cc18f423382b615ec5fc8e4d00ea0e54173869f0e8208cc474439582b615ec5fc8075018e1c6417383c1076635a41478007072a202441088e925be31646b690e7170a1dec10d82ed07c21ecc1ea8f7f1e050f060ad857b17f20ddc03a80c7072a4b7c46d8fef057e20241ed8702872b0d142e988c1072a082c3bc8d6d078220241edc6791c6d0ece1ea89cc850f0dec4c8415b8af60a1c0ad8d1b1c99056e14383d50e8a0ecc101815b001a01d41ed92e106ee47b412489b50d962732143c3d507660a1c72684c901e60182143c3d5050d0f6e00481d307b62bbc221921881e7002407943b38af610a42bd83b288871734231800d01e64e340309373005e110c4d544638af611ca0adc679018e15ec3a2867b07aa28ac0ad85cd0bf617e423184739c9a1d449c686cd22ed118e079940a87ab161c2be8075001a00120adc57b1456056c1d9ce4d0eaa1d441cf86cd0e69031e2bd83b31c9a01d41ea874508c619e433d92e10c52031c0adc15b17f9118e3a280750b0e39342bd84630406031c31b8635139a2824166926088c7393422ec57b085334843b343d5876639342bd862f0c8e0c7c06343b3801a157c002431f839e448469083210d260984a4b815b0ce6062c7f68c4285eb231c462850115021722164ca75084216840c8409787ea025c67a42a985521fe2161ca3309920a1e2af88bc80cb079c5974047870e492c46c40179d2e001651f80050e9d002e2ed8286800b011c4e78005146e002c51d879b13ca19a402389cf000a28dc0058a3b0f362794166867b0e3224644db82c30d3e01946a18c55098a354c16483770406005c63e888a85932acc39d401785e235c4275836f070e0e2413c883316ea076c18f8325173203ac0408b59002e2c0a032c2cd00c90b0e1668c6d00cb31f445b400b808e273c00589e5000a28dc0f38a3f01421d6435b8bf900ca080c6b184b9094e4a2c16f87cb0c5e1fec51c8a81153501964918d830ff63d6c33c88130851002e03282030016191c5058005146e02cc51c85bf147e02843ac8047139e4e9c12289b7081a329451440658016191c5058005146e02cc51c85bf01421d6402389cf068a358c032857b0f3e28a44938473170226da005c005146e02cc51c85bf147e02843ac8047139e1c645b2872d136e4e9c1018065001615ec239856d076509de35482c2849319ec166912a8143011c13b8203023612ec50d82c900ea001451b8249147e28ec0598a3904ee080c02389cf12324c9426780a105e7162c2c685710ae601da13bc075147e09dc4f28005146e011c4e789190c2909de25d8a1b04ee0b2633489b684ef0bc403a84bb143635c470d80810626356c51442498976286c03a8047139e001451b86d7147e328451c875d0f360c544f283d31416131c0238075000a28dc51f867b0976286c4e78919040609245148e4d197e077435382770cd226dc346848b092621c423182d884ef0b246c488988493131c0028a370cf6011c4e789190a5219a44db804504922d7c7ff85730ae209ac0ee84f707a2110441e8d2f162e22bc6f58c5704b71a9c1814249808a131c41f8873115a10fc62b82c91d1a100c24f88d3091503e658b8b8b0e8e36fc7f040558b6a1d0a023c74f00aa26dc6a286491476001451b8b0d147216fc19d82f3147e19ec0238a7f18ae28a445788852361011e02a89b71a8a192451d8005146e28fc33d85730ae20cec17984c7161a28e49188537045e246434f86a50d4603e413b8a29081a096c2c482d90a5e1e0462a8047049109de8d88d5b113a2d9c4a693e284b7131c20685bb08ba10fc0d4804702571e1417640f9800a28dc33d85bf10ea34dc8264055800a28dc38c8919022e04ac5cf8a0b05ea28e402a83371ad22d6c3988a3b1452131c206831300ea0f5412d869f0d4a) (q (ReplayFast.packedGroup 6 0xa140058043007a4b8c52f8a33005e285403e89ef009e27646a293970e860244604896111d6100c52885bd10164624310407d8016010c01e8a33005e285452f8b650cd21d749cb815318122942027c22f008600f4017800b009e29442e5897d06ca1d740e480d70ec22b6459f8537270a2b2a027c9ef05be08bc005803d005e180c02781630d3e17340738e3912f1013e1508a56808700f4017800b0c7618a44d28a56807b010c03e8153007a27044f7863b00fe013c022c045144901fe3a78043007a18ec027c5290dfd00f6021807d02a627bc017804f00a6002c52f8531175e0b7c01e80a11da22d3438588d511d6082c07a87ff01b21b043758f110ab6076c5128309025e2b3201ec4270a6218ec2e5888302a6014c584835915ba00f421683f880fb013c4ec80430c76002c52f8a5100fa14c45d989ef05be1dac51f85cd0d1e14fc03093851612064c014407d808618ec03e404f808618ec22d804f00fb1bfc294806e809f010c31d845b02a61bfc29484e3276d010e021806f0c52013c69f807d06aa03f49db407d80861d3a037c0610e9d013e021874f06aa002c1e7930a808714a452b802f142a002c52f875d0e5a2bbc32187d312b22762017c00b005e03c43ae802f0c8214b437f8f6b262227bc16f923113b2002c52f802f144a046c501835505f63b443b584d912c229442de8850805f010c01781531fb2013c005811b0095013e00592a3050900be0058fd9008600bc95189c1144a002c52f8a3301fa27bc18b8a9906aa0dc4101404b8e9e0d54501404586aa3d14101404394a2002c52f80110a7248c498889d91be627bc10a82df0e1628fc03093850d36025a008c285001700340228011008a003400592630e9d002e022800d0b6601fc0378a5114ae010c351869f001601140068005125a20b40258b2513de167c16f807d009e080c60e88231042202c40a85010a2e20ea03ec82d138224b44728a3309be33742b0886310d21b743be820e809f00643b68aa505ee3484014807d2205012e037800b0e6601fc4e08a511492295c022800d000a2764027804b067a085408480b9080602245e1836f0cc2225a03fc06f001601fc022404380de002c0228043138201fe29c92310e660ce405a407d816e356a021ca5701aa045c416806f008a2924528807d0016326c19b89ef0b3e08bc0068005125a010c2018391111e225444b8c8d173a2e6c43c877d115e504442c807f1e1a15ec2bf85831ea20c0c07a8c3704d501fe0068005125a15842dd83ad01f63efc03f40438a5a045c28e8adb021216a43cf80f5023a10c402191030246080c3da8a8118b10356524806f14a216fc00680051466337407f886110ca21a45ce88b115561ef47868c970ac21d3c03fc9d9022e29240378a51008a10cc1df89ef105a5044010812280df0114037800b246200342e986c70c3a186c20f841b05b601c615882d280df01c43ac8a57008a003400289c100de2bcc519859f077e276466e931310d101be038804500de167c2108759207248f4087874b00fe013a037c9c11466174c36389ef00160034002861d0c36082c201806e80e3011400683150e9d002e0068005001628cc26f88e500e2011432689d90c8e295c166863514a208543208a490b7e24b405a80b905e2035435186a50222183c208812b1046207c3f08b8d2122232c0ed81df0f021e0c191837905b2030c08082eb027e1e42095c0450c6a29443238a570c82292432689d9133a02d2088c895112e1f1c3f3877d1196309c09540d58b7e325c44b877d1339002e03880450c9a27643238a570c6a29443208a49001a002c05a80b911f61d3a05cc215288620ea05ac9d914ae0b345288215149216fc49689ef25e60b7c27890910eee1a8c3ef87dd16d6228c5ce8ba315a62a044128ca919620c243078ca3184e19f41c183bb0146085a005c0450a5a01c432689d90c8e295c166863514a208543208a490b7e0034002882d00fa1a7c05a800b13de4bcc848855b0fbe2d44512400b81120bc4552836f07260edc0058823123632348f18b2b0c1d01f64e089d9059a294452485bf192e0534278889714064bcc3be8aff011101c6022864d13b2191c52b82cd0c6a294410a864114921c9c038807d24ce270441680b90d3e1b1205cc2ab016b0c4441d407d93b2295c1668a510b7e27bc979929109e21a7c1554071808a19344ec86470c6a294410a8641149216fc52b800d000a28cc26f804b067227bc97982df0e264242025ca3309be23944ec8215125a270419e882d19ba0bf4431855b0ac211fc4328869097e2dac55587bd102245240fb80d4808b0114519800d000a137c472804b0eb201c403e8c4f016a4f3c3978869067620449d240b580b201f603880451466003400284df009601f45e3804b0eb21cb400685370e9d01f635e845f0f0e115a038ca15008a28cc006800509be239402586490c7618bc4ec8a490e122942022c04b0d6e012c0388a510eb2285455e8ab10ea60aac2d4879f04060ab45e886490c7627641e48a49101e29ac2df8b9b13de09146528403138220b40888045024a3a1c51284ef19b501c63ac862f0d7a2ebc0388abd156216a428a807c80e31d645b0404b80e228540258695001a001441680b91466137c05a40b9801a012c3a780710c0621fa05ac8e50e5628ca038ca510b3e) (ReplayFast.packedGroup 6 0x44342dc89b701d2301427f8fa11415035e1178a3f000a28f448c80d70e36231c46288d116be2054540877d036e27e417385731c8a3e9c6e882cf0ae20aa20dbc19307a627920dac0c301d2316c4db41b18cfa19fc0d683fd0c160d440e08340834f12041f14193832628fa0d2d18922d9065630385108327001451e871f0ae215cc1c28f5b09d62464051418f85ca0d1a0c5c0011cbd06266f58302814b03ec1a1401b8bb6006c4d680a513f1061e0028a3d16f628a2052ce1b014a27920bcd1c307ee17fc18e84fe82cf0fc43b24163870a112416f823082bf519425740f798b2438407b81ba81270b7c85b407384ce0984049802908d611d4039415b841a1c820a9c68504d505467fc82d9049505362df87630c49051e0ff80d505dd035e0a380d70cf6053454f8acf037a491c5428016829b001456f8a3c828f28e40028a3d0e3e231c5ce891909d227e433d85d301ae06dc2e185e703c22794178839681af24640028a3d09d21c7c4638b5f173a27e433d8a7713ca0bc406b90d12449035e48c8005147a13a44fc871f118e2d7c33d8a7713ca0bc439d838706de05c446688b1118a2a040a390bf173a09ac3ea814d159e035c10e832a81af001451e871f119a22c433d8c6d1a86126c06b4147800a28f438f88c716be2e7433d891905ba1c3c16f873b0bce48944f2817106de0e1c0a640d7800a28f438f88c515022c5c46688b1118e2e7448c84e913f219ec0a3838507120e1c4f282f101ae3fe43a1815102a61c3c912850c82a70cac873860522120bb20a8d24705d20caa06bc71f028e0e1c1c4838506de231454088cd1162231c5ce867b01ae1c3c17485e7244a05362ef81db045e48dc7ad40d78cf642fc35988a1115209ac3ed832b01ae0526923821c828f366446340a586e2005c468877d07620b844638ba3060e059c88d8c17102a0d2414d8fb4808b0dc4170882310421ffc40a830706923ed41518189014a05840224145835e26da09fc8c5171623344588f59093235d4829412f89e6500c068412b8e3e23145bb857500ed048e2108524822313542b693b6821315b40054041808211b408440418c560fd4088812b1086106c09182430081042608883f519e204242f9885d085504ae31585cb1796044434d81090256106c49c85f28257044431583f51086172c5e5832700821bb470141118c560524088412387ea18ac2e58bcb08c20654251848e822318ac2e583f510863b140e6842a821f392452d41098ba2101a05ec7170eae19c41ae86710cde29ec0eb85ef07de02f42924101932e0e5a07ec73f036103c60c780f081f319246a240f188f2174c90084ff12ea0f140d3802881cf086c19540e1842a051a06bc681123d03561c592b48173018411f40a385be231c5d1830711a21df44628a81223630b470a827901463f4205acb31234a1d0a050c6cf0f3d025e2af8a5081230a0488c8dfe811301d41c2856d0122022404b887f000d025e2b6838500ea02440fe830f11d5024603089b3151635ca044c0750112001c27d80c30e8623ac3ff922881131934396875d00ea0bf4453801980320bdc326872d0eba3f646908089278a4b4c1d2802906420b5413380910c9a4834935824f0e0a112c22a92e709f902460c5864f0b6202ec28f40898b2a13ea03fcef1067d01f63388f470e0d018e16f8f4a809f08a411582b70572390a025cd6315621e7c480400980c2172c0044045828a1f04181400986aa00243b4937303a500ae0bc81b480230d1c3f5400b805601144e092310016297c0318011009e02cc4f7815f009501160318011009e02cc4f780450e9d018e01580110016018c037875d1e55018e008806300c2002c9cb802b25c62d3c070404d82a20d9a017c69f16a500ae0178011144a155450a800b1492297c015804d13b201fc2988a33272e018c0308089016601f452b40898022018c1aa8203009a002c08d407f805e292450a8011144a01344ec89c110ae27bc015853d00c60f3c030406380221d3a026c0110e9e0044026804f00160d5457e93b6809b0044037802b001614c49718011272e28cc08b802f144a155450a8a4914be24b431b806314ae156c2e98a3f06aa080c0268e6101f2040c440885310e213e4279856b1f8e1e9435d80d080c718dc008800b061900ae015804f00c6134c4ec406380160044512806306aa156c050406380c608bc00589890405018e117804f002227bc0318a3f00fe0f3c9cb407f8022002c0598a57045e297c0178a250aaa285452483cf146601f66758a3314ae297c34a92e3177a077447588ef1a6e34bc5c6887903ca15ac22081fb1f8e015a031c0110a8a1d3a027c00b002201843a680a0807b1aa410890ec80230044294803d0057002c015404d8c6e002c52f8203177a0264475840310160ccc2e991dc802300f40084043a23a316201ec03d00163514324875d23e900f6021803d0cd227645288215001600bc52489ef1be6461c3238a6b1429010e33489ef05be276401e862f14ae00bc52492f30016297c29b892d059a4d842e98ac3135a0e0402187df104222b44749091041608440e18a33219609c2021cba31fe60c2201ecb93067227bc16f802f0a6e2764524803d14a2013454d403d97260ce429b800b0e5a00f452b811b14064e1403188c11bea4554113403d8016113a017c03d0016))) (q (q (ReplayFast.packedGroup 6 0x14400c80751ad6174c42840f980a227a400c820325fe2084000800a81133acc50c4063826e00641018051023601d4005856d0032080c028808913c2000441088e9058e1d0c003853100c502260448b0d00ea006400588a70219022600c800b00a201bc09b807501e203e46b5810d0a5223240448ce0821b014400c8203000e062c58a40f1826e01440864069801a0012028c06900a201ba059c997109610640ce8ada80a301442998e1b02cd014600580b300d204dc08f8051031a0722028c13700ea002c05981bf0032080c005813700ea01a400380b300a203c4345874311d220545af88eb10161dd41738a9d0ae215cc7d388fd04d61b9c5c6840d02ea144c35586ad020a0c0a078c00b000e01a405980f100e9047e03a8069066e072400380f1906e073205fc1ad0ded02ce034866900dd020e27c860a80d3020c00c8203001615b403480bf1432001c33480b306ee26d4517882910e621f45af877d16223af451584f5139902fe05f863700d2002c0dd83cf0c52006422240bf816604dc005875d017d01a685d831b001615b40418a19062a02cc034408381e21d3c07885d30a061c5c4cb847903a6047c0b98082823f140c259811e83a711e42e9840114e6047a078c1b7003219a42e993830e2e265c23c8fc101e10636294818c81070064041410d803204320e7d2c708c9072600581c900c23d6a0e4c1370391073600c820305ce465462c8f172321072600c820310fe19a408d41bf936a00641018377000e243470a419796b614a427d91b117aa21fa0c9c06702d904de033800a8267174c133915501ca3c02083c9e10f2a1b540538e1501a6466c08340198032138a009c22f000a04dc32880750e8623ac5c6880b0a1e040c08287190ef623c43be87ff0ab6278416f8cb112c2461c00981bf224a103a009c603000a01d400985011cbd049e38a819280273934328807500261d0c47587b710162e3411f879d1cd20cac2878be303e500666908019032e06dc0e784b50ecd01a63ae8067801a06ea00cc19700323484033806902960732034c52909ee01a41f383ef078a4e145dc406780ce34840cb8019024e01b46ad81330392073617b8ca713590726093806d07d646c2099c0b71ae217642378d6e824f019c69085290032098427b8d5b03921c5417b83c7275d019e29481970032196c32f926b19f226b41b480671bea14a427b8d5b078a3ef4290851d024e0284993406780ce04ca0daca6709ed065e0cb80191c8606dc1338261039e448401484ad20f218341b18d70832f00647218197036a07266b880b706d906d60cb80190e2a0bc417b8677078e13dc29b92531f7a2e920cbc4fb09fe14cc5e08d18803300641af8361032e35c469080b717fa06d427d84ff0a6634620e1d17709fd06ee2af8004803300640dbc0050abe002a0dac84d2209006600681cf074e00641598205238611c42ab40199a42003496985530aae11e44d681b50ba6073c00685ad10fe14a400c833d165906d629b8bb683271764331814b06d5061e0118025061505e61018a0082db01d452e41259f8a061a058ce4305e2361c34781790cde01cc5c1401b8d1e17343388cf50cde3fb495d40178bb6457a002c01b000a28f40588a3902da16fc09289e5002e231458b8deb242a2fd416c88d10efa231c5ce891901221b540c3d225047105b600d8017118a2c5c3a0801b02da161c09289e5002e231458b8deb016228e490a8bf505da1ecc16c87f30f9223443be8a81118e2e8c35082df230e30b454d911b04320b3c0f683b5061206bc781416d802e231458b8743003502c600d812513ca005c4628b170e8615ec5de8a29170a23443be86d51bd62a044668c29118e2e8c48c82df012630b488d82d9060603d411c80b1087a286a058ca750a4a282c20180b0824b001451e812515f105162b98fbf0471049658b801b024a26dc3a18741147e06bc0028a3d0036246438f91a511a20e1c3be83b5053e0bca068c1450f4a029c068816d2189029e05387fc828b1ebc16c8f03054a0cc2097c71109ba0e62092c74f00364aa40c3401f893a0eac3e0826b04de0d32001cb8505ce007c00183988037006c51f8005147a24641bb871f11b21214090401b832627944fc8cf90036173451b412185ce231c46288d1102a2a043be8c5906920d2c1d883af04de02ac1fe401b80361d3a06bc70d0bc22ce2010c2790bd61ea4097401b800a28f40c989e5147e1c744638b9d003603a4010836f06ee27e417881b7064a28e40ed8c47160900860c989e5003603a40028a3d147e00844e7871d118e2d7c2ee8a4112321cec33c8c05255213fc5058a291ec2038c0908a388037001451e871d11a21df44db81af076228fc0028a3d0e3a23443be81af008e233c43c8b9b118e2e7400d819313ca13ac48c836f06ee0e244fc82f1036e28e42df85710e7209e46ff85e51066076c0da83250de20f8a010c19313ca28fc0028a3d01ae28e40dd89f905e2005c468877d119e21e45cd822f003615cc2b8814507a206d427f80c301d226dc0d78125008e00820dac00508660f4427f934d018603a40da80810e2e26dc07a83cd035e0494292843717b505160dd89f905e2005c468877d118e2e742df8cc30bd21ce40ed83b10dbe05120ddc01711a21df44668c29118e2d7c117920b06ee15c434383b1035e) (ReplayFast.packedGroup 6 0x157c5018a4913b21c6c4638ba3120616ac4f74037801a1a4c01b8073039e1bd407288c10ef22b02039c037005e0034002807300ea157c5018a3309be016203ac007021d01ce00380371bea19e4017800d00e6043c08b815d001a00142af892d14062924528807500b21c6c4b884eb09ce139446383d105ce2e8c95389ef06e2168a03aca03144a136402c4073806e19e4017806f801a0014037871f118e231446788d115022e6c3be855f0f3a280c5248a51105a20ec04885bf04320b9c60e80b11bfd01be0038072806f0034002855f006d012e2e9806e806f00dc02586f50d6e37d4552805102ba19e4017800d149201d405c806f14a102e6496800d000a026c67c89ee816320642808a9b09ce0d04850409b8e3a231c5ce85bf0bce0b7c0f081e9103213042ae827880eb001c01b804b0df237d402886910cf200bc2de87150bb617642e98663024e052c1b691c302f648349e2886d01820564a53941a806f01446fa800d000a00dc38a85db0bb2174c331812702960db44aa855f092a1c7c4968a3314a203bc17a403780a237d40ae8679005e003400280370abe24b45248a3314a225c426f85bf0e3608346ff8a6911a210440de82eb0efa0d042408091047100de02886b7001a001419680750c36100c01b89550eae15ec5d48de3249d00de35b800d065a01d40728ac50c36100c0288df5000a23cc17b814b0e9e491449c80c101ea00da044ca331752453a03ac6b70c661bd43a884b90ea6067c2568ac5058101ce2af8a5a80df04cc441802880c325b4524405994a207d452440538b82170c14a404d881a056a017c04d005e099c35b868f0b9a19bc029839f005211d44d64053800e0134030802f0d6e1a3c00b85cd0cde01cc02c806f038a17fc31e863f00a6487c5c1831907260c7484080b10a7501be35b868f0b9a19bc0069177095a49f2030c0070d6e1a3c02685cd00b2167c67a8541036a0be2026c5cd0d6e1a3c337802f001a013431e85fb07ae0712026c6b70b9a1a3c3378059009a0144030871b118a2e2c031c00d000a491426f855f279d018600680050abe239202cc5cd0d6e1a3c337800d00b2018404591771d96167a030c6b70d1e00bc2e6866f008600343cf875700c245dc80640618d6e1d5c347802f0b9a19bc9818043954a005c13380290f3e010a02cc68f0d6e1734337802f001a01643ab8efb00c20e7c1b08353005206cc23a84ab08d614940af91e302f9018635b80590eae3bec34785cd0cde00bc0e585fb0bfe3c3c31e80bd26e5016634786b70b9a0a44028866f005e0034002879f0b4e099c12382b122ee036402c863d038901667f687050c7e1c6c4628a810abe0f245284051800e0034087404d864e189c03f404388ea12aca538524805f1a3c146401985ee0132009c67100e619ba005c0070b49002600386d70135001e38c80f900ea0064101837101e201640288d6b00c6001c40b882311d60d247e4931d177a1d0412b89b50c3e1a7c017833b0ba6241c03f8676800f016400480070015002602c8063002628bc03a8051003235ac405832b0406316407a800906e21ffc6a581e103d20c1c05380c3030e34bc078874314ca23c408c833b0efa3c7436a8c1d224a3c0c1d681a324621ec40968a0905260ea2009c0750012006410183710ffe352c0f0880b00a235ac18380a70656061c078822f00b20f5475a8bbd11d223c43be86d50026022427585a309c21704735401380ea0064101806306e22ef4478877d075e0afc60e81a30ffe352c40580511ad60cac1ea820b18b203d40ed830701861cf40788059067604c412685370c6e018400940098012018c03a801904060dc4078822f00b201446b58a2b148a4b8448e8313177a010c64a89b911d623a4478810502062e3440a877d069244940e09231141a103c350900e801301bc004874301e623aa004c0590e7a03c402880191c9a02e40049231182103ce03a8051003235ac405832b04161ffc037820306e203c402c874314ca23c4079877d228101be03a801904060dc4078822f00b201446b5871907aa2ef402188eb11d223c43bd8105020632543ff88150efa082c8928349075e070415f80f3011202e400284df171a01ba044cbbd11e21df41b8912511d62e340218103020a022426b806e81e7190c00c820306760f74126407580a201644f1828f003203c46b580f313ce041c03a86fd162a3254475902f2462082c5c689e106b63f844c289e8820f014402c89e301e200646b5800d117e40bc08489e081e71c6407980f9826e05b2079c05100b2278c147806313d6241400c820301e235ac58a8743192a010c91888eb11d223b4477810313be2e3440a88b110f2131c6298fe71f8e16ec4f48b0d13c2156c4a8856b0362023a05cc063003203ca037c5af081d016607c80590c0601ba02cc0f9017203c402c800b00ea006410180f90a0601446b5856d2662278448880010bc6202441088e921ce041a07cc10d00c603e430181370eba065a07cc529021a044408f81c9088e03e208fc1110a522bbc0db8063042504460318051022227a408f86370016019c58c411f80a2279c03189eb138a002c00c805126620922088c019040614a40288d6b0e32002c0008f4b0325043609b80510032080c08d810d00c6193458c410d80320144101811b026a04340308110821b)) (q (ReplayFast.packedGroup 6 0x8ae34f81de8453265c21540cb8656206406582bb045e00ba113c8090d3e205477541cb8272072a0c7c2e3031d07ee1708815103215247da41e18b7e02fc35284c7044e07ec0f041f58aba08e20f0c1b70ac216ec13581f48353078458741258e3e23145c5850b082223443be88cf10f2231c5ce812503522fb2113c67d189908968a78403034907ce0be81f2844305ec00281e583ca0554190421f8c660884311421d89fe3d84002421b918e231446788d1102a2c5c5cd877d0f3a0ebc1d88e0d030a06bc0d6801f135d084e204858f1bc5083e52c9083145d08364e18a05191e28d2101c0390e2d02c62df82e70161068e0d1867683fb147c5d8851c83f716fc3518b0681a7029c06941f58b060c0a0f9c3e70e51061e0c3811083e31fb428e41ed82f619d20ccc0050222066468e41e5829e077c71a815683bf05f42ec866e83bb1ab410d823c83b3175c6814135839e05ec8d680050222066409a41d78d52096a0e7c5d30d92073a0eac66f1ea605ec03641d3838607240e640dd81ba030209ac02904ca04d20e8c6d30119073e0c3866e839b055c0ce41cb8af606720e4c5d11acd070e2e783ef0bf106fe6f581bb970a0c0a066c631019906060c58181005106e66378062836f06b40d4807682e705cc4e041a782d206da092c6a50d4611a416c8831034e330c33f86d9024906de3058c5481631c74463881909ce1404468877d118a2a045ce832b04320d040588acf0ac2182a058c32b0432446405840bf898e1b8437281b7081602fc2c184850ac214ba0dbc4c70dca0b14a0b8eb9087e10e4241910d17d2160c2bf856100ad02fe26385bb0aba02fa00ec8c50b8a2e2c569801c836b041419441b38e1e06e201cc5270071004e00b80128363023439b41a38a8a11ea002c557000906762a98004832f4f9c002415782ae00120c9cbc5000906362a68004829f053c002415582aa00120c5c5a10009061e23b800483031674002417d88f200120bdc4710009014e387805282ef05dc0c140898112021202cc059010902ce8ce8666807300e4059417585923b1a066c035019905ce1e1808482cf1054025416590da02120afcaad006d056e31f821e818f008c0634159804e17aa0a3c0250bbd04ee2ea9298826f1afc26641358ba63c02099c335028d04c634b8164825b17440ec41278bae2a8201fc00d007d044e2e58112823f2fdc04d41118a9e0012087c559000904360e08180800f001c153410b800e042a084c007057900fe003803e820f001c20940f9800e0a5a079c0071ddd03c6003924c81df001c8b940e5800e4d3205ec00723f102ee00391688173001ca0640b7800e48da056c00713ad026e00389288117001c52a4087800e1d6a042c00714b501fe003875e80eb001c5094073800e28c2037c0071445018e00389ec80c3001c4df404b800e293a01bc007148d00be0038658805b07c49fe4019800e5092006c00d0e9e00640168037005e1adc006800500961764784866f079601442af800d248a001436b892d14a2021403080730c960752025c007001a043c025800d000a00bc00c802d012e1b5c4cb806f00ea01fc0748c050dbe076c38d88c7118a2e745c58062810b3ddc0444063801a018c27f8e7507a22c1203fc00d000a00b403a92450abe01ce006800509be239463d89c080df001c006810f001a001404b871b118e2e745ef92450abe018638d88c51716137c468877d118e2e7452489d90ac215748a7913b0b7e104453480ad092e0a042a3402d8b3e00b403082f10d6e00dc00b8aa5005e35c4136806f0eca13fc1fd8f611a321234133879f00521d5c25b83610a3101be00b852702cd0186028804b803200bc00680050dae019c4968a4914a227bc2df82df0e3a231c4688b9d17462064280877d2426012c1c1809b0aba151a025c4e709b20b7c1d881ad035e168a016c051003200bc0068005005a35ac033892d1406292452889ef06e216fc38e916f118e23140f0881510322a04260834901ce4cfa016c067005e006401680510dae003400280610e3e231c5ce809717be16fc468877d118a2a041178a0305ce0cac40c80e7043213642608a250fee4aa4037882d050212c2016c0370d6e0034016808b010e3cc402582670ce219cc38a85d9220602dc0e1874e809700640068005000e157c8b4402d800e006401786b70f3e1d5c016804b0052066c039844d0ca901ce35b879f0eae00b40258029033600dc0068073027601ac24389a080e71adc3ab8955003200dc3378673231e332414187bb0e09012e0038019006e00bc35b841d0956129432a86730e0a0a0c361402d8d6e1e7c3ab8037005a01cc00b8aa512aa149402585d901764f84a5381b300fe19cc25b835304c2132c0be806c80ff012c38a80370d6e128c33687051b1e1b0a025c0370d6e19bc7a9804a80e71adc3cf8757010a0e82025c4a30d8500b600c802f000e19543cf800d0a3a149c3a74019806e1adc0068073002e455400c8aa5250a00b40254019806e1adc03980170ba64554071801900fe4044016c633044e45b200cc03700e6455435b801701c6174c006892f0c6238b4016841b12aa04ec17b8019072e384a03fc07f0c3501ce01b80e30d6e174c338800d00e61de415881d100d604ec4468ef680e7001c01b80e30ba600bc006916d221e0f2c087800d000a) (ReplayFast.packedGroup 6 0x19e4340860102fe033a08fc00f00462cd408dc00b0046003c301892d14921c7446388cd118a23445ce88b1162e2a043be8aed023608bc08f8a151ff237ac03c82d90fb20b7c19581a70e821b6c0a4411f82ea24ca08dc02314921c744628b1715da342c4638b9d0ba623443be88cf10f2233461488b117461b5c496800b001e13ac4ec92f30236285401786951d1a047c51981270a5607c420184c3087e0b345438deb036e0edc1c18056824f28544ec81731c024a9208fcaed125a161c7e38be9030a0b5c16c886b0c163b8c2bc411ba6c2342c00581f3023628cc2938baa8237161c74d4111848e280a019ca81162e213c3a14023801e008c52f8a590066285c38d88c7173a2d7c5d18573007e297c525903d1262276c0f390e3228609e40c7912c8067008c52c8433007e008c4988a4b14b2297c007800b09d6276c0f3871d118e2e745af903d0ae6438c13c883300662dd2011c00f0046295c06bc3850169033e0e7824081930324380405d8e3e047c5ca816a802707cc35a85d3026e07540098017033a24e432b80c0808b50dc3a14023804618cc007871b118a2a0418f401f925a280c170837116621d043a18b85008a09ec63383b1053e19743f982cf00b6017488d8f99003d008e0118a49148a4cac46c8033810e01f2011c023001e033c52b8925279a275438e81e7070a360c46388cd118a19e4343868517462dac58b8b8b00664554820830524be09e408e8b0f031e14347498a2e819f003c04380cf198e01f633c85d30d6a19c433781150c623fb4825807c819f008c005800f13b24bcc38e88c7173a2e8c0f280cf02ca3c1c38783d11e9e0c22067c11b140619e48aa811c8047008c685803f14b103267f6866e818f146c2938af5105613ea011c0230abe2922011c02300ab157c52f40238abe008c0b2871d0e1a1c3c1214023801e015438e88c7172a2e745d1802302d5015600792f30e3a231c4688ba30efa12141408033125a151a019c16f2289003e4f7890513ce27c402a822f018e19ec38e88c7118a2d7c58b873b00661d0c99887410af6174c34f8111033a05540bd817d029e055c009800f00d900ce33d871d118e2d7c39d8171118a2c5c7fc88cd116214242b380c904d6165c01940c98e3a231458b8ff9150219ec13e8c5f0e1e439c17687d705760caa02ac9f113ce27bc4e2871d119a23144588b17018e19ec02a8d42818f279c38e88c5162e231c5af8b9d13e224144f789eb0ca6423c3a18741170a517c2bd869f018e1cec998819d029e0324912826b037e0a3c14c811c819316f46fa8012818f2a0458b86030d0a08e444f86af053242dc0aa8d6a8017002c00c40938ada01ba019c30303ae2e3c80d400b818e002c0198a2500ce1bca019ce1f0066031c005855b00d20192005c00b144a28744f080c71442244438e85710abe15cc46388c500d22d7c58b8a81144e40f4576826b01260622005ce1f001600ce06b92cc8017156c03480c7259a002c46386e9118a2c5c5d18a57125a060c57680cf05be37ac7fc830308ce15ac2b780c9103215540938032819f002c0e688c480cb1c744628b170fa61d0452f4033886624b452b89c10e3a0b7c01a88c7119a23143d089d925e62e745d18b6b2082298403289bd019e00ca063c0190496387c0ac92cd01ae1c7c4638ba3173a24b450a85550ade1ba434e81ef0ad608c438785c12172031a06bc71f118e2e8c5af903d01ae2e74011818a81af1c3c06b41cd839a297a0acc159049728944f089110e3e2e54006816b144d056670f800d0e3e231c5d18b5f259a09840ac871f118a2c5c4968a5f14a248546f5824a84c31c7c4638ba316be2ca49668261207a03b412482650e3e231c59480ed04921c3c0c54159a07a0564901826581ae062a0acc71f118e1c3c388815881af170c06b426181da079652f871f118a07369718b7281af17042ba80d682b32e745948b5f0dd2206481e857705ca056418084f283530e347cb405f80be08e441a834107c606a20c8c14f1bea07920c5c721118e1ba438d88c716be40f45ce857722ce08e42288a6905ca05642828b0e82571c7c4628b171afa04aa0c3c11102fa073209fc9af11ea27da064cb9d165220642b5856f0191049e21d826b018a07a41844123918a2a0446688b1027e17c4371409d8ba6027431c84210316064208ec18102a902760938123013a047481b817d021d05560c38029833a0554014425b8c72374a0bac6390ba605d212ac2f70836304a064c0c909e5094e4f58a4d05be3972064c6bb019213e2021c0430ce10946128871f118a2a0446688b1118e2ca409f85f104a509462428543070237ba06bc0c701ae0c22127c5cd0d8e038c089867100e245b41e58228849b156c034414385ce405c753834b02860a1a121c8c7118a20642df8242804f1d0c38f88d10efa009a06cc6b501b1092e2df871f118a2c5c4668aab118e2e743b1824b05da0f7c0c781e90c2d06b60d683750761092e2df871f118a2c5c4638bf50dd229a42338302804f162c2c680790ff216dc1194025851e1d0a011c027004600948e78904823f047c482424996da2452123c2e106e2409460b4243962e2a042cb8242848b439c121d0b70a0d08fe319807c847b0b7c12885010b8e0d1c0818194846f10846f44233876a49241d84231973a2ca440c8ffb15a1)))) (q (q (q (ReplayFast.packedGroup 6 0x1d04105869f02763a0417c930a803b019c02e80010305004604b8051012e2f3c034801d018624b45288a250e3e136416f88c7118a2a045c580e7002228cc57090fb047a0bb200ec009012e2f3c0348001018624b45288a570e3e0b7c0088a3309be007410385cd00aa28542a889d88023030c04b8bcf00220dc40548a028023025c5e782df1ede030c5288097179e0b7c38f88c51502039c03488c70a0220545d1892d0152280c41d8247014e086400840c380ce025a054c001002701fc00940978002060c04b80850136018c077808b009602f4350853507c21d0406184ed023201bc0308efd0002022c350808501de018c03980070952317403a88e911de23c47c78b5f10f21df40308e7714ed025e0008183012e01740008d16812f00044f48b1f13d501ee57683030ae209aa02ac215118e231403d881915021a8c0da832e803b436c00e8720805301a452b8a51125a11a42ae826a803f08646d6832f01f611a2000c00d003e05b4031809b010a002c00082df0c26076c787401f803e0154685801e804f1ad408a401f80160004013809725da025c05481e50002025c05489ef0dae08bc00f800b0c4e172c01440a980ba3d7a014c883126a060401440978002032401f4027855e239c78740018002006400092ed0dae002c2ee8001004e025c2b680f0804f000400c800125da1b5c00580010bba025c2b68a510dae08bc01340a3977a28ca013c71f118a2c5c90a8026812f1c7c468877d118a2c5c4638ba316be27845128911143e29dc2b98bf5070a48546f5857105b201243d2804704fe06bc35840018016025c042809b00c605b402580010df602b2000c16d000203140bc4001810a00044748bbd0151025e00586d7012e032452f89f10e4615cc2b88a5f118e2d7c53b89db126217740f180488143231458b80a2812f002c043809701a627c44f180a11b5d034e04b871f118e2e8c5af800b0c7e032452f8001070a29dc502855f0cf2074c0e481c301fa055c00284ad0b5a195c0cf839b0181032638f88c5162e021c051800a818b18fc3478bfd03860bda051c74101431a7c00d4097810e002c31f80a113e2025c4f793310169028600580870c7e028452f8a510e36231c4628ba3102a2c5c5fa92151bd601e43f78111012f025c0e240a18016177436b805d12620b7c1c2916f0352236413f85710091025e7f283f707de0bdc31f85cd0d1e03240ad81c90642052c49c845280170024028800a802730f41558955014203e2005c009006e004c05e800b02da02140778063011629e446b8b17012e02140b6867b14f2237446b8b171ff2238c3be8f1b11be22c469b879b015a328404d817500ea315c35382ed0fae05242244097800e1d0a009c08700120214077816d00c600dc04d800b012e001c03980a3009603144748b5f00021cec0bc86790abe174c35a80b300fa095400940c580e62ef40b640a38b7e1d0c47588e911e232345af877d291a028c78d83030d5a44948eb4097810e00240b68063012e031447480d2818b00dc04280010189034e0048087012e140c0b68063006e02a4062c179010a026c07680b30cf2360c05686331182082c22440b38d6a174c8aa866f01923fb411f40a99bd6021404d82e100021d043a18809104212847e485e3014e0e6204bc00902da00dc00584eb0096025c04280ef00c6026c27580a911d623a447887ff10162d7c3be903d0ae215cc15a87ab0372385406940a982da1d0c2bd858103220672051d03d0ae215cc13540978b7e018c042809b02f20b84000837d111e23a43b192151bd60bb403c83030f521fbc04b80a30e76041c24488dd11ae3df43d18813069e058405440a38ae6017a04bc08500c605e41be809b0ae6017c39d81070912237406281e91a6e02ca02fc68702a500260048a4900ce0024524932b016a292a004c009014601a404b80a3179e01a4004800b09d616fc06b871d118e233446288cf173a22c46148aab171621e45ef812714ae504403f81e1142a053c1618561229e137c2be8411103204941728f0d00bd053e034852703fa028415581fb1405049e00480d70e3a231c5ce8bdf01462f3c034871d118e2d7c2b485bf173a008c4628a810ae209e409387110982086419540d7801a028e00480a313d2294c06b8a508147002400584eb0e3a231c5ce8bdf029e297c4f885730ae2297c1c280a2829f1c744628b17119a2aac4638b5f173a16fc0a789ef004605666f581558ae605320a7d1150e3a231458b88cd155648542df87631bd60c0c3d388d10efa231c5d18b9d09d6053c1c081e92426454c0e382e51fd2492a0a7c71d118a2c5c4668aab242a16fc3b18deb0606231c5ce922504d504de3488220824f094c33d82fe82371c744628b17119a2aac90a88c728b616fc5ce8b5f004623443be811b030a517c1548232823751740a640238d0e1cec13e85e680130024034855f00461b5c0048bcf01ba046a08fc5d322da4f1c105879f1a49046e38e88c517162a0403482251465037603f92c6819f100c36385d3118a2e2c54088c7102a2f3c0348a332022137c33b8de30a22095c2bd80f51b62033c501895506ba2b141b093a508460372067c2e11675008e01180670011008e004800d14ad002601180090046003c685811b023e1c7446388c516be000458b8ffd0ae627ec5768ff914ee) (ReplayFast.packedGroup 6 0x50d201fc55f0002002c01f867920e603ac27f83ef0bee265c866403f8002000c0058059007e0fbc1144041849e000201fc001073a13fa01ac627008a0abc3bc80d880531c744628a81162e00a4001402b92220122005c55f001500a630180288017002c0158003157200042e993830e2e04040be81988057002c38e88c5162e000c00080690ba64e0c0c1810104561d02005c00b000601a401280768017000c034800b0c660e8c00a803f000218cc35a85d316a62b8c49a81d9250a265c0c09037032e147c0d080c1025200aa00ac0010d6a00d46fa869301d613fc8bf8d19078a1de400a40358002009435a85d30cde19c40ef9011132e087c00a808104460a743bc402985ce0912012c0010d6a174c70d810102762b8c0be863300e22b02005c003004a002c007c00100d218ac2e586c7026237e488f861b0ef2107c20d81a28017157c0008003004a18ac0988041006a01ec38f823b118e23145948b171502002c03580010006009431585cb0b0a17ec1f983e903f201b406f819302ba03045be8003004a01040148a05001e27fa03dc00100060094020811300d719e404b4035800218ac215803515e10096033802900d6057c33d802480d701ac04b4035806a0272035c00100d6028460280290e3e231458b8a81041e08348ea891500f5028600080030ba6080a04bc71f118e2d7c20b400f93ea27dc97c9217001d009601489ff0052009452c408d800218e42e986c71826076420d81008093289c02489f480f723145c584db027d01ae00080030ba607cc2d540598ba601ac09a404989b62882022c0010b961a62014c067000618c40148049007f1c7c4638b5f082e19e44628b17008a23443be808700061ad438182bf1c8900a600080590e3e231458b8045119e2e6c001804100ee301401f879d177a00a203bc71f118a2c5c02288c716be021c001807d241501160228a0480b3031c001404981da000a014c71f118a2a0458b88c716be28d4515886f113237ac2b88573216e09ac0dd40118e42231c462881915022e2c0ca4003800601a4008874d002201640018049140627044168a5114ae1c8c468877d119e21e44628b8b119a30a4458892d00d201dc66e80a5076206b451983731fca00a405f8a1480ef002400880030092280c52b8a51125a01a40588a4880c72dc400040598092000c0348011125a294452b807f00b2018c50a8723119a231446788b118522e2c43c80bf22a21a7c51982070b9a0a42031c001026602ea02cc01114a2012452b892d000601a4524871d118e23344678b9d116230a4555887900b2285434a8d4d03c10166501806900be0164512405f980a000202cc4d900b1012600680028023019c001c01114a2297c9b780010022000c5f980ba802300440248931140a13a452c40498022059c00880030bba2c7c4ff892500910156000868f0b9a077c2d540118006004438e88c51502015402ecbf3000101562b6826280230004001801114a6281417393d51686270c1f289da8023021c00180a10e39002e12489108007000c0f2800b140a292c529871d118e2e742df922506ee24c42af81208017002c5218b1f0e3e247400889fa80932c7c38e8011918e2344a2f8b5f0efa482c14084850091002e005892113fa0ddc38f90a911b22314468945f00be2c5c3be849d075d000e0018011149627ec012c3770169004600180250022294c5138a050b7e0ddc17385630e3a231c46288d128be2e745af881522462a043be802306920d2c0868d6c8023000c012801100ba248402a8a1e80bb000c005c0110e3a231c46688c5173a2d7c5558b1717be002a008c9fd1212004438e84cf01c2231c46688c528be2aac58b90e50299000e281800280ab0ddc38e88c7118a2344a2f857516be2c5c3be88990e861d04633877f075d00962818003004a1c744628a8100aa01745298fef13b5017638e88c7173a2f7c4628a81162e2334555805d1832290a02ecb5f113201749fb85710ae637ac17390b70b1601da02ecb5f0015015638e88c7173a2f7c4628b17119a2aac4fe8a05138e27ec7d18158800724b45288a0314be29242df82e703ba1c7446388c5102a2c5c5408b4d0e822e146f58d6d18b201e416b800301ee1fbc3e2825d015e3df45874025845e00442af800106ee1c744638b5f2552482c242821a803b143416c8144802334444fe8909140a27ec36b811a801722640ac400985fa0006004800100a205b2000c0010012022c031809b010a0044301800b05be0f840b585dd0ffe202c0b18821103e2d7c58b8a771ffa3fe45c290e70d0205bc03b400f9ff204aa004c009000227ac00789c5059a2f3c4f8871d118a2c5c7fc88d10efa27bc482945f20d20ed40c2807a801f00245e789f10e3a231458b8025002200240008bcf001e18b44f589f10e3a231458b8ff911a21df44f789050e82517c834869f011a06c40ec928502fe01ea004c01d00aa28cc38f88c5162e2ef400e805d144a000402a8a330e3e231c5d182df1d92231454090fd272e295c49680090bba0044301825080bb007402a80090022010438e88c5162e2a040518a5f019e069202ac05d003a01540548a5e80bb007416f800114ae0024008871d11a21df44628a81118e20545d185dd0c06280c41d83711d4e08b460b405580220074004871d118a2a0458b873d230e)) (q (ReplayFast.packedGroup 6 0x1e8426f89b5145e007c516402d800200b40028176805b0004008822f0dae008438f88c7118a159c2b48b9d16be2c5c0218bdf0e7600b41c38a4b146a09e42df84df0f9a00ea000c067007e00045228a43163e292a000c0110e3a231c5ce8bdf09d6157c5af873b06de000c281822f00ee0474026864f04ce16f44a08677000206340c3404d96be1cec0b88b9d0bce008c91280a7056a3d740de8818807f000c2af80168023001401f86810d0619ec4dc891d14860134515871b119a23144688aab162e2a045c5877d009e01a426f88ab15c2025407f86070822004417482eb042e124416281aa809f19ec52186d71f9d013601f867b14861b5c0268b1f15a900fe033803e809b000c009c00d002500b608d802c808728b48e98a52807f157c1178021149a291456a892502350086001800500ee028c09b8191012e01b41b3808325f5005e03b81370322025c327811c800b0014004c03900050016002802114ae00244ec871d11a21df446688b1002e350c1669240802f008400489d9000a1c74468877d1492295c33e867f0042001452b82cd125a000c1a28ea702d20272004c021009e1d34010801714660024027806b000a1c744678879119a22c452b892d000601dc046805f012e022450a847d0afa158404740178012013c117800500421c74468877d118a231c524892d000600a451284d9002e00fc528807f127900fe5ce85bf159e330c3d0912307b20ba41bd87cf223201e200bc04f004200fa004c04f00421c74001867900b60024021801714a1010e02780211466137c002871d118a2e2c4668aab1492295c49685bf03ee01343d08a1505d20bac02f8a25122612440d9400980421c74027805b000619e452480090b7a16fc52886c70086038a004c00500421c740278029144a136452b8a490cfe19f44638b29118a24b408b91230f420ba42b2800880b7231458b80210069013e010871d118a2c5c0348a5f0e864b8c00280210e3a295c4628b1700d2297c58f8a510e821a7c468877d1492096c014805a805b420c515401780ee174c3638017019d008600180c9000a008438f88c50abe2c5c034931d030500862af8003005a008402780a5000a01a40c1871d118a2c5c3a1857b030d0086014802d000601dc035802100e2032c05f836f019a028446c86790bfe4dcc1f68275016900b62af8029000a01a46674001805a0002067c3970001008612f80008013002401040cd81aa0002065c133000103261e98000818f298c00040c387ca000205fc59b000102ee57880008103020400040b7825a000205ac0db000102c64cb8000815f081400040a982260002053c009028d02965b780008147318400040a18d12000204fc0b700010276004838e812f470c0004091a35e0002046d06f0001020e075800080f703a40004079801207aa03bc2f1000101c60ff800080d70cd40004005801a001202cc00105e217340278b6f072d00160018005007333fc0004005800a292438e88c511a21df401c805900b700245128a1515022c5c52f81171bd62ef45c2874101a204bc0f740598012001401c8a2514921c74468877d118a297c4968003068a0734066856f016a15aca0e8091071d00e600080050e3a231458b8a5f177a4aa45194035969a297a002c55f006a00040018039255203947b08191000900e601c805f25d900e66858038809315b438d88c7173a2f7c4628b17119a2aac4e58a1d143e37ac2678154806b379c001802b006300040c880348057000438d88c5162e000c0c882f1006208143278b83170e0e9c3a0810f03361a7c01540398002000c0c880350002000c0c882f1006208143278b83170e0e9c087819b0cd600ae336817d0cca00ac0ea403584d21bbc2ed91c30d2207b2018c001000604dc8e1402b8bfa0002014d2a90001002e01c80008007002c501892d000600a40348049006a28cc02c8a150056295c39188c511a22a045c5877d042620ec6478c5904162704082803113b20b34753821102d20dcc16c81f480630004316811303fe0744018820880b3000c024800f0051012601480690016280c49680030c062924173802b14ae1c7446388cd118a234440a88b115022e2c3be80491466137c86d82010b8220ec62c820b0286040c8b6837509f20d1c201860b217e164c6f1404980020124015800300b200bc5788a9680b3000c005802914060b9c38e88c51502000408f92ad152d01260058a490056295c38e88d10efa231454088c71406000c01482e700d21cf44968603006a28cc26f8819011a276462c8ea7059a041408183750106048a01ac02b00060374014402b801a00a60058a03000600a452b802b006a00fe6858a5e806b297c01f8a330e46231c4628815162e2a042cc8ff91afa35b462c82d700f21f143f78034807f2cc400085cb14be027c3918a83135100ae005802914ae00ac52f8a03125a000c524871d118e231440a8b1715023fe417387430e8235b462c90e7170a1a7c16b807905da1f143ec87ef006a032c2a584c103820d4201ac2e7015e070412c827300b63e1a015c00b0e3a23145408b1714be280c00187411ada1a7c1058237014500a60058a5f0dae00a4501400b80ce00fc01a871f0016158c015400b807e025c000800b000619e401a871f118a2c5c0c187410d3e077c1144035801600d40014045856a) (ReplayFast.packedGroup 5 0x3dd442c857300ad0056001800100a202f2009c0030002022a001c00100060062008c0050002024a006c01700d1000e00280670026000c00680c900250036002800102f20034030801322fa157c0128072801b0034002855f003a0054008401d800a000400a816d02f20ddc043801300fa482c6d088d7000e14ac0194015800a0004035816d0026017c0438015012200a41b780071b4219e40594015800a017c009855f0029004e0068012803700141bb81410695004e00080190002012c00f8013018a02b400e816d003616043b5869f0e1e3a0a00ec01d0072004a00ec001002605b40bc805d015a008434f801d0e81006e043801a80430154009401f800a00040b6817906ee004c02585cd0d1e0174056810b01e6085411390ec8027004c00bc55f0009004e0008019000205b4009801700e6007c1898060803f01ec02f81910439005e002855f002e004e000804b0026006200ec8eb101603ca009c00102da00dc0098001000a0024030817902163dfc8f68823103e1214343857310162c5c13580e7037d004e0008005001205e40b6855f06ee00dc02f80750ae200a40398007177a10346048e8b0ae623a404c87110d0e01147c540098002026a002c0010109000e2e5862700ba1a3c0438026800300240008003144a09340008a5f00062894002871f118a2c5c0098a5711a21df4496882d1ff22bb46f58303076a0b2c21e40138dae0004002871f11a21df44628b1714be20b46f580130e82306c28340138002297c0018a25000a1c7c4678879118a2c5c4168ba71bd623443be88c7173a2924496921505b21fcc00989d90ade15ac11c924b1185004e11782328007007c000801d00ca1c744628b8b00d200144e0800300263374519401d80021c744628b17001a00d400e40018002007e0648002803b000c01080108003019c000871d118e231446788d1173a2c5c43c877d17be001455b8183035e37ac0238ba7003a48547fc8a4c803b15c400e4001803e4bb400f80010091007e00180010abe004603b81370322025c0579451013d000600880690ac60004008800d00d208bc00289111366288421a8a1d0da2287c38f856718be231c46688c50ad22e745af8aab1502008c13580a7037a007a008c0110002333a008c001045e1b5c008871f118e2e745ef8563144e287408d8a1e8023000c000803100564bb2000c02d00d20004008822f000a003438f88cd118a22c45c585670ad200ec4dc8a45148628ac45592170bda2b84300403b8e3e231c5ce8bdf00d215a42b388c5150223345558b5f007616fc1de8a4d242e014a01dc0690ad2159c54080050bce008c053826b037a))) (q (q (ReplayFast.packedGroup 3 0x42c13b800b00e616448418e631b4215a42b388e90b82170c1bf8239102a04f43f48fa8801700342e9800b0e2d006600681f301622a5a00bc00100a200142af800d019200040b68005000205e400b8e8b03961fc2003c0071d15005e0098005001a000433c867b015200da00ac603001b0014000809300060014000800d0172016400a400d801a00542e68017000a000403a80670002004c025916102d9005e32283f5018d003600080050006005400680590171003600080150cf2173403885ff07a2018c03a80c300c200340008013000a06bc26386810d06012c0b686a10e8223ac47788f11a5e21e43be84410c32) (ReplayFast.packedGroup 2 0xb3411a803d2392208c410881f04ae202c5af8815162e48cc62c832b1b022e1487380f5041604e40558151016e042403783b9016202040604003800a019c00680c90022004c00180050002005c005802f02f205b401b867b000e003400b80bb152d002e0098001000a002400c817902da00dc33d8017015a)) (q (ReplayFast.packedGroup 1 0x24085823510462084412880b102a22c400d8d4318da12f42f84009801a000c00386790081001e0098005001200040bc8003002e02b40b6810b06ee) (ReplayFast.packedGroup 0 0x34064800d0002001400a80130006005c0568179000e1cf4034800f00ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470979 : (runProg 6 (evenMask 217) (s2470979,get4 s2470979 0) p2470979).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h31 h32 h44 h46 h48 h52 h53 h58 h59 h61 h64 h91 h96 h105 h112 h117 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2470979 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3568,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z889,Z4087,Z889,Z889⟩,Z1745,(R Z2593 u122 122)⟩,⟨⟨(R u71 Z308 71),Z3775,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1077 6),(R u46 (R u6 Z1923 6) 46),Z2767⟩,⟨⟨(R u27 Z486 27),Z3905,(R u27 Z486 27),(R u27 Z486 27)⟩,Z1277,(R (R Z2169 u110 110) u122 122),Z2906⟩,⟨⟨(R u7 Z688 7),Z3988,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1492 32),(R u48 Z2385 48),Z3351⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3615,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z928,Z4119,Z928,Z928⟩,Z1780,(R Z2644 u123 123)⟩,⟨⟨Z368,Z3820,Z368,Z368⟩,(R u7 Z1122 7),(R u7 Z1978 7),Z2811⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3927,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R Z1318 u122 122),(R (R Z2220 u105 105) u123 123),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z735,Z4010,Z735,Z735⟩,(R (R Z1581 u91 91) u96 96),Z2421,Z3405⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3654,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z979,Z4139,Z979,Z979⟩,(R (R Z1825 u44 44) u52 52),Z2687⟩,⟨⟨(R Z417 u105 105),Z3841,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u32 Z1168 32),(R u48 Z2022 48),Z2839⟩,⟨⟨Z596,Z3946,Z596,Z596⟩,(R (R Z1424 u91 91) u96 96),(R Z2274 u112 112),(R (R (R (R Z3233 u31 31) u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z804 1),(R Z4030 u126 126),(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1655 1),(R u57 Z2496 57),Z3443⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3718,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u117 Z1039 117),Z1848,(R u117 Z2732 117)⟩,⟨⟨Z454,Z3878,Z454,Z454⟩,(R u57 Z1223 57),(R u57 Z2078 57),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u6 Z638 6),Z3968,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1468,(R u48 (R u46 Z2333 46) 48),Z3317⟩,⟨⟨Z854,Z4052,Z854,Z854⟩,Z1710,Z2551,Z3510⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3574,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z896,Z4103,Z896,Z896⟩,Z1751,Z2613⟩,⟨⟨(R u71 Z312 71),Z3782,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1093 70),(R u70 Z1938 70),(R Z2776 u53 53)⟩,⟨⟨Z501,Z3911,Z501,Z501⟩,(R (R Z1293 u28 28) u58 58),Z2188,Z2910⟩,⟨⟨(R u7 Z701 7),Z3994,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1497 32),(R u48 Z2389 48),Z3373⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3619,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z948 u91 91),Z4123,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1794,Z2675⟩,⟨⟨(R u1 Z377 1),Z3825,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1139 71),(R u71 Z1994 71),Z2815⟩,⟨⟨Z566,Z3933,Z566,Z566⟩,(R u27 Z1336 27),Z2252,Z3097⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4014,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R Z1586 u91 91),Z2427,Z3415⟩⟩,⟨⟨⟨Z163,Z3661,Z163,Z163⟩,⟨Z993,(R Z4151 u126 126),Z993,Z993⟩,Z1830,Z2691⟩,⟨⟨Z431,Z3860,Z431,Z431⟩,Z1176,Z2034,(R u117 Z2844 117)⟩,⟨⟨Z610,Z3952,Z610,Z610⟩,(R (R Z1450 u31 31) u61 61),(R u46 Z2283 46),(R (R (R Z3237 u31 31) u59 59) u61 61)⟩,⟨⟨(R u65 Z821 65),Z4036,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1676 65),(R Z2511 u53 53),Z3488⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3724,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u117 Z1048 117),(R (R Z1876 u5 5) u53 53),(R u117 Z2739 117)⟩,⟨⟨Z463,Z3882,Z463,Z463⟩,(R u57 (R u27 Z1231 27) 57),Z2086,Z2886⟩,⟨⟨(R u6 Z647 6),Z3974,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1478 u125 125),(R u46 Z2339 46),Z3321⟩,⟨⟨Z863,Z4057,Z863,Z863⟩,Z1722,(R (R Z2565 u52 52) u58 58),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3579,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z903 27),Z4109,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1760,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3787,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1100 70),(R u70 Z1950 70),(R u117 Z2782 117)⟩,⟨⟨(R Z521 u91 91),Z3917,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1298,(R (R Z2194 u44 44) u59 59),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z720 71),Z3998,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1512,Z2394,Z3380⟩⟩,⟨⟨⟨Z88,Z3633,Z88,Z88⟩,⟨Z952,Z4129,Z952,Z952⟩,Z1798,Z2679⟩,⟨⟨(R u1 Z386 1),Z3829,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1148 71),(R u71 Z2002 71),(R Z2830 u53 53)⟩,⟨⟨Z576,Z3937,Z576,Z576⟩,(R (R (R (R u27 Z1347 27) u28 28) u31 31) u59 59),Z2259,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4020,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R (R u32 (R (R Z1610 u28 28) u31 31) 32) u64 64),(R Z2432 u112 112),Z3424⟩⟩,⟨⟨⟨Z189,Z3706,Z189,Z189⟩,⟨Z1001,(R Z4156 u126 126),Z1001,Z1001⟩,Z1836,Z2695⟩,⟨⟨Z442,Z3864,Z442,Z442⟩,Z1190,(R Z2059 u112 112),Z2849⟩,⟨⟨Z618,Z3958,Z618,Z618⟩,(R (R Z1454 u31 31) u61 61),(R (R Z2324 u105 105) u110 110),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u65 Z830 65),Z4041,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1693,(R u121 Z2523 121),Z3496⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3758,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1063 6),(R u117 Z1886 117),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨Z472,Z3886,Z472,Z472⟩,(R u121 Z1249 121),(R u46 Z2135 46),Z2891⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3978,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R u32 Z1482 32),(R u48 (R u46 Z2343 46) 48),Z3327⟩,⟨⟨Z873,Z4062,Z873,Z873⟩,Z1730,Z2579,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3596,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z913 27),Z4113,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1774,Z2627⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3810,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1110,(R u7 Z1967 7),Z2791⟩,⟨⟨Z528,Z3921,Z528,Z528⟩,Z1306,Z2205,Z3052⟩,⟨⟨(R u71 Z727 71),Z4004,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1531 u96 96) u126 126),Z2399,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3645,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z974 u52 52),Z4134,(R Z974 u52 52),(R Z974 u52 52)⟩,(R (R Z1820 u44 44) u52 52),Z2683⟩,⟨⟨(R u65 Z402 65),Z3833,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1155 71),Z2011,(R u117 Z2835 117)⟩,⟨⟨Z580,Z3942,Z580,Z580⟩,Z1417,Z2269,(R u46 Z3178 46)⟩,⟨⟨(R u1 Z795 1),Z4025,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1640,(R u48 (R u46 Z2450 46) 48),Z3436⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3712,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4164,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1840,Z2699⟩,⟨⟨Z448,Z3874,Z448,Z448⟩,(R Z1210 u96 96),(R u57 Z2070 57),Z2862⟩,⟨⟨(R Z627 u69 69),Z3962,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1460,(R (R Z2328 u105 105) u125 125),Z3295⟩,⟨⟨Z840,(R Z4046 u126 126),Z840,Z840⟩,Z1701,(R u121 (R u117 Z2531 117) 121),Z3505⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3762,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1071 6),(R u117 Z1895 117),Z2753⟩,⟨⟨Z478,Z3901,Z478,Z478⟩,(R u121 Z1261 121),(R (R Z2165 u105 105) u110 110),Z2900⟩,⟨⟨(R u70 Z670 70),Z3982,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1486,(R u46 Z2354 46),Z3335⟩,⟨⟨Z880,Z4081,Z880,Z880⟩,Z1741,(R Z2588 u122 122),Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3569,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z892,(R Z4088 u126 126),Z892,Z892⟩,Z1746,Z2594⟩,⟨⟨(R u71 Z309 71),Z3776,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1086 70),(R u6 Z1924 6),Z2768⟩,⟨⟨(R u27 Z490 27),Z3906,(R u27 Z490 27),(R u27 Z490 27)⟩,Z1286,Z2170,Z2907⟩,⟨⟨(R u7 Z691 7),Z3991,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1493 32),(R u48 Z2386 48),Z3352⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3616,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z931,Z4120,Z931,Z931⟩,Z1784,(R Z2645 u123 123)⟩,⟨⟨(R u1 Z370 1),Z3821,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1126 7),(R u71 Z1988 71),Z2812⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3928,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R Z1319 u122 122),(R Z2221 u123 123),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z739,(R Z4011 u126 126),Z739,Z739⟩,(R (R Z1582 u91 91) u96 96),Z2422,Z3410⟩⟩,⟨⟨⟨Z141,Z3656,Z141,Z141⟩,⟨Z980,Z4147,Z980,Z980⟩,Z1827,Z2688⟩,⟨⟨Z421,Z3854,Z421,Z421⟩,Z1170,Z2023,Z2840⟩,⟨⟨Z599,Z3947,Z599,Z599⟩,(R (R Z1426 u91 91) u96 96),(R Z2275 u112 112),(R (R (R (R Z3234 u31 31) u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z806 1),Z4031,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1661,(R u57 Z2497 57),Z3445⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3719,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1041,Z1849,(R u117 Z2733 117)⟩,⟨⟨Z457,Z3879,Z457,Z457⟩,(R u57 Z1225 57),(R u57 Z2080 57),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u6 Z641 6),Z3971,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1471,(R u46 Z2335 46),Z3318⟩,⟨⟨Z856,Z4053,Z856,Z856⟩,Z1715,Z2560,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z898,Z4104,Z898,Z898⟩,Z1752,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 Z313 71),Z3783,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1095 70),(R u70 Z1941 70),(R Z2777 u53 53)⟩,⟨⟨Z504,Z3912,Z504,Z504⟩,(R (R Z1295 u28 28) u58 58),(R (R Z2191 u44 44) u59 59),Z2911⟩,⟨⟨(R u7 Z704 7),Z3995,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1499,(R u48 Z2390 48),Z3375⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3620,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z949 u91 91),Z4125,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1795,Z2676⟩,⟨⟨(R u1 Z379 1),Z3826,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1142 71),(R u71 Z1997 71),Z2823⟩,⟨⟨Z568,Z3934,Z568,Z568⟩,(R (R (R (R u27 Z1344 27) u28 28) u31 31) u59 59),Z2253,Z3098⟩,⟨⟨(R u32 Z751 32),Z4015,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1601 32),(R Z2429 u112 112),Z3417⟩⟩,⟨⟨⟨Z164,Z3690,Z164,Z164⟩,⟨Z998,Z4152,Z998,Z998⟩,Z1832,Z2692⟩,⟨⟨Z433,Z3861,Z433,Z433⟩,(R u32 Z1178 32),Z2040,(R u117 Z2845 117)⟩,⟨⟨Z612,Z3955,Z612,Z612⟩,(R (R Z1451 u31 31) u61 61),Z2289,Z3245⟩,⟨⟨(R u65 Z824 65),Z4037,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1679 65),(R u121 Z2516 121),Z3489⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3746,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1051 u69 69),(R u117 Z1881 117),(R u117 Z2742 117)⟩,⟨⟨Z466,Z3883,Z466,Z466⟩,(R u57 (R u27 Z1232 27) 57),Z2117,Z2887⟩,⟨⟨(R u46 (R u6 Z648 6) 46),(R Z3975 u126 126),(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R Z1479 u125 125),(R u48 (R u46 Z2340 46) 48),Z3323⟩,⟨⟨Z866,Z4059,Z866,Z866⟩,Z1724,(R (R Z2567 u52 52) u58 58),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z905,Z4110,Z905,Z905⟩,Z1763,Z2621⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3789,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1102 70),(R Z1952 u110 110),(R u117 Z2783 117)⟩,⟨⟨(R Z525 u91 91),Z3918,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1300,(R (R Z2195 u44 44) u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z721 71),Z4001,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1513,Z2395,Z3382⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3635,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z954,(R Z4130 u126 126),Z954,Z954⟩,Z1799,Z2680⟩,⟨⟨Z391,Z3830,Z391,Z391⟩,(R u71 Z1150 71),(R u71 Z2003 71),(R Z2832 u53 53)⟩,⟨⟨Z577,Z3938,Z577,Z577⟩,(R (R (R u27 Z1348 27) u31 31) u59 59),Z2263,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4021,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R (R u32 (R Z1611 u31 31) 32) u64 64),(R Z2433 u112 112),Z3425⟩⟩,⟨⟨⟨Z190,Z3707,Z190,Z190⟩,⟨Z1002,Z4157,Z1002,Z1002⟩,Z1837,Z2696⟩,⟨⟨Z443,Z3866,Z443,Z443⟩,Z1193,(R Z2061 u112 112),Z2850⟩,⟨⟨Z619,Z3959,Z619,Z619⟩,Z1456,(R (R (R Z2325 u105 105) u110 110) u125 125),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u65 Z832 65),Z4042,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1695,(R u121 (R u117 Z2525 117) 121),Z3498⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3759,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1065 6),Z1889,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z473,Z3896,Z473,Z473⟩,(R u121 Z1251 121),(R (R Z2141 u44 44) u58 58),Z2892⟩,⟨⟨(R u70 Z661 70),Z3979,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1483 32),(R u48 (R u46 Z2345 46) 48),Z3328⟩,⟨⟨Z875,Z4078,Z875,Z875⟩,Z1731,Z2580,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3602,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z916 27),Z4114,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1775,(R Z2641 u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3816,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1113 7),(R u7 Z1968 7),Z2792⟩,⟨⟨Z529,Z3922,Z529,Z529⟩,Z1307,Z2214,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z729 71),Z4007,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1533 u96 96) u126 126),Z2401,Z3388⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3651,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z975 u28 28) u52 52),Z4136,(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R Z1821 u44 44),Z2684⟩,⟨⟨(R u65 Z405 65),Z3835,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1156 71),(R u48 Z2016 48),(R u117 Z2836 117)⟩,⟨⟨Z586,Z3943,Z586,Z586⟩,Z1421,(R Z2270 u112 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4026,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u1 Z1644 1),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3437⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3713,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z1028 u5 5) u53 53),(R Z4165 u126 126),(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1841,(R u117 Z2727 117)⟩,⟨⟨Z450,Z3875,Z450,Z450⟩,(R Z1213 u96 96),(R u57 Z2072 57),Z2863⟩,⟨⟨(R Z628 u69 69),Z3965,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1462,(R u48 (R u46 Z2330 46) 48),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩,⟨⟨Z845,Z4047,Z845,Z845⟩,Z1704,(R u121 (R u117 Z2532 117) 121),Z3506⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3763,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1073 6),(R Z1900 u69 69),Z2764⟩,⟨⟨(R u27 Z480 27),Z3902,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1263 u91 91),(R (R (R Z2166 u105 105) u110 110) u122 122),Z2901⟩,⟨⟨(R u70 Z676 70),Z3983,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1487,Z2382,Z3337⟩,⟨⟨Z882,Z4083,Z882,Z882⟩,Z1742,(R Z2589 u122 122),Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3570,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z894,Z4089,Z894,Z894⟩,Z1748,Z2607⟩,⟨⟨(R u71 Z310 71),Z3778,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1089 70),(R u46 (R u6 Z1925 6) 46),Z2770⟩,⟨⟨(R u27 Z493 27),Z3907,(R u27 Z493 27),(R u27 Z493 27)⟩,(R (R Z1291 u28 28) u58 58),Z2183,Z2908⟩,⟨⟨(R u7 Z695 7),Z3992,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1494 32),(R u48 Z2387 48),Z3353⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3617,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z937,(R Z4121 u126 126),Z937,Z937⟩,Z1786,(R Z2646 u123 123)⟩,⟨⟨(R u1 Z373 1),Z3823,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1129 7),(R u71 Z1991 71),Z2813⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3931,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R Z1320 u122 122),(R (R Z2222 u105 105) u123 123),Z3095⟩,⟨⟨(R u32 Z745 32),(R Z4012 u126 126),(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R Z1583 u91 91) u96 96),Z2424,Z3412⟩⟩,⟨⟨⟨Z161,Z3658,Z161,Z161⟩,⟨Z981,Z4149,Z981,Z981⟩,Z1828,Z2689⟩,⟨⟨Z424,Z3858,Z424,Z424⟩,(R u32 Z1172 32),(R u48 Z2025 48),Z2841⟩,⟨⟨(R Z602 u5 5),Z3948,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1428,Z2276,(R (R (R Z3235 u31 31) u61 61) u64 64)⟩,⟨⟨(R u1 Z811 1),Z4032,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u65 Z1670 65),(R u57 Z2502 57),Z3446⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3721,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u117 Z1043 117),Z1850,(R u117 Z2736 117)⟩,⟨⟨Z459,Z3880,Z459,Z459⟩,(R u57 Z1226 57),(R u57 Z2081 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3972,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R Z1476 u125 125),(R u46 Z2336 46),Z3319⟩,⟨⟨Z858,Z4054,Z858,Z858⟩,Z1718,(R (R Z2562 u52 52) u58 58),Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3577,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z900 27),Z4106,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1754,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3784,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1097 70),(R u70 Z1944 70),(R Z2778 u53 53)⟩,⟨⟨Z507,Z3915,Z507,Z507⟩,Z1296,(R Z2192 u44 44),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z714 71),Z3996,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1500,(R u48 Z2392 48),Z3376⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3629,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z950 u91 91),Z4126,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1796,Z2677⟩,⟨⟨(R u1 Z382 1),Z3827,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1144 71),(R u71 Z1999 71),Z2824⟩,⟨⟨Z574,(R Z3935 u126 126),Z574,Z574⟩,(R (R (R (R u27 Z1345 27) u28 28) u31 31) u59 59),Z2257,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4016,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 (R (R Z1608 u28 28) u31 31) 32),(R Z2430 u112 112),Z3420⟩⟩,⟨⟨⟨Z187,Z3696,Z187,Z187⟩,⟨Z999,Z4154,Z999,Z999⟩,Z1833,Z2693⟩,⟨⟨Z437,Z3862,Z437,Z437⟩,(R u32 Z1181 32),Z2043,(R u117 Z2846 117)⟩,⟨⟨Z613,Z3956,Z613,Z613⟩,(R (R Z1452 u31 31) u61 61),Z2317,Z3247⟩,⟨⟨(R u65 Z826 65),Z4038,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u65 Z1682 65),(R u121 (R u117 Z2519 117) 121),Z3491⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3749,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1057,Z1883,(R u117 Z2745 117)⟩,⟨⟨Z468,Z3884,Z468,Z468⟩,(R u57 Z1234 57),(R u46 Z2124 46),Z2888⟩,⟨⟨(R u6 Z650 6),(R Z3976 u126 126),(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1480 u125 125),(R u48 (R u46 Z2341 46) 48),Z3324⟩,⟨⟨Z868,Z4060,Z868,Z868⟩,Z1725,Z2570,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3591,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z907 27),(R Z4111 u126 126),(R u27 Z907 27),(R u27 Z907 27)⟩,Z1768,Z2623⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3791,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1103 70),Z1958,(R u117 Z2785 117)⟩,⟨⟨(R Z526 u91 91),Z3919,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1301,Z2201,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z723 71),Z4002,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1529 u96 96) u126 126),Z2396,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3641,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z957,Z4131,Z957,Z957⟩,Z1803,Z2681⟩,⟨⟨(R u65 Z396 65),Z3831,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1152 71),(R u71 Z2004 71),(R u117 Z2833 117)⟩,⟨⟨Z578,Z3940,Z578,Z578⟩,Z1415,Z2264,(R Z3103 u123 123)⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4022,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R (R u32 (R (R Z1612 u28 28) u31 31) 32) u64 64),(R u48 (R u46 Z2437 46) 48),Z3432⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3708,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1003,Z4162,Z1003,Z1003⟩,Z1838,Z2697⟩,⟨⟨Z446,Z3868,Z446,Z446⟩,Z1196,(R Z2063 u112 112),Z2857⟩,⟨⟨Z622,Z3960,Z622,Z622⟩,Z1457,(R (R Z2326 u110 110) u125 125),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u65 Z834 65),Z4044,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1696,(R u121 Z2528 121),Z3500⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3760,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u6 Z1067 6),(R u117 Z1890 117),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨Z474,Z3897,Z474,Z474⟩,(R u121 Z1252 121),Z2158,Z2896⟩,⟨⟨(R u70 Z664 70),Z3980,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1484 32),(R u46 Z2346 46),Z3331⟩,⟨⟨Z876,Z4079,Z876,Z876⟩,Z1733,Z2583,Z3546⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3613,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z921,Z4116,Z921,Z921⟩,Z1777,(R Z2642 u123 123)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3817,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1116 7),(R u7 Z1976 7),(R Z2805 u126 126)⟩,⟨⟨Z532,Z3925,Z532,Z532⟩,Z1312,(R (R Z2217 u105 105) u123 123),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4008,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1575,Z2419,Z3390⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3652,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z976 u28 28) u52 52),Z4137,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R (R Z1823 u44 44) u52 52),Z2685⟩,⟨⟨(R u65 Z408 65),Z3837,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1158,Z2017,Z2837⟩,⟨⟨Z590,Z3944,Z590,Z590⟩,(R (R Z1422 u91 91) u96 96),(R Z2271 u112 112),Z3211⟩,⟨⟨(R u1 Z800 1),Z4028,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u1 Z1649 1),Z2488,Z3439⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3715,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u117 Z1034 117),Z4166,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1842,(R u117 Z2729 117)⟩,⟨⟨Z451,Z3876,Z451,Z451⟩,Z1216,(R u57 Z2074 57),Z2869⟩,⟨⟨Z633,Z3966,Z633,Z633⟩,Z1465,(R u48 (R u46 Z2331 46) 48),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩,⟨⟨Z847,Z4049,Z847,Z847⟩,Z1705,Z2541,Z3508⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3764,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1074 6),Z1905,Z2765⟩,⟨⟨Z481,Z3903,Z481,Z481⟩,Z1269,(R (R Z2167 u105 105) u122 122),Z2902⟩,⟨⟨(R Z682 u110 110),Z3984,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1488,(R u48 Z2383 48),Z3339⟩,⟨⟨Z884,Z4084,Z884,Z884⟩,Z1743,(R Z2591 u122 122),Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3572,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z895,Z4102,Z895,Z895⟩,Z1749,Z2610⟩,⟨⟨(R u71 Z311 71),Z3780,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1091 70),(R u70 Z1935 70),Z2771⟩,⟨⟨Z496,Z3908,Z496,Z496⟩,(R (R Z1292 u28 28) u58 58),Z2185,Z2909⟩,⟨⟨(R u7 Z697 7),Z3993,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1496 32),(R u48 Z2388 48),Z3372⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3618,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z945 u91 91),Z4122,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1789,Z2674⟩,⟨⟨(R u1 Z376 1),Z3824,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1132 u31 31),(R u71 Z1993 71),Z2814⟩,⟨⟨Z556,Z3932,Z556,Z556⟩,(R Z1321 u122 122),Z2251,Z3096⟩,⟨⟨(R u48 Z746 48),Z4013,(R u48 Z746 48),(R u48 Z746 48)⟩,(R (R Z1585 u91 91) u96 96),Z2425,Z3413⟩⟩,⟨⟨⟨Z162,Z3660,Z162,Z162⟩,⟨Z985,Z4150,Z985,Z985⟩,Z1829,Z2690⟩,⟨⟨Z428,Z3859,Z428,Z428⟩,(R u32 Z1174 32),(R u48 Z2028 48),(R u117 Z2843 117)⟩,⟨⟨Z609,Z3951,Z609,Z609⟩,(R Z1449 u31 31),(R u46 Z2280 46),(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨⟨Z814,Z4034,Z814,Z814⟩,(R u65 Z1673 65),(R u57 Z2503 57),Z3486⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3722,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u117 Z1045 117),Z1851,(R u117 Z2738 117)⟩,⟨⟨Z460,Z3881,Z460,Z460⟩,(R u57 (R u27 Z1229 27) 57),(R u57 Z2083 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u6 Z644 6),Z3973,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1477 u125 125),(R u46 Z2337 46),Z3320⟩,⟨⟨Z860,Z4056,Z860,Z860⟩,Z1721,(R (R Z2563 u52 52) u58 58),Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3578,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z902,Z4107,Z902,Z902⟩,Z1757,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z315,Z3786,Z315,Z315⟩,(R u70 Z1099 70),(R u70 Z1947 70),(R u117 Z2780 117)⟩,⟨⟨Z513,Z3916,Z513,Z513⟩,Z1297,(R (R Z2193 u44 44) u59 59),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z717 71),Z3997,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1506,Z2393,Z3378⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3632,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z951,Z4128,Z951,Z951⟩,Z1797,Z2678⟩,⟨⟨(R u1 Z383 1),Z3828,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1146 71),(R u71 Z2000 71),(R Z2829 u53 53)⟩,⟨⟨Z575,(R Z3936 u126 126),Z575,Z575⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2258,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4018,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R (R u32 (R (R Z1609 u28 28) u31 31) 32) u64 64),(R Z2431 u112 112),Z3422⟩⟩,⟨⟨⟨Z188,Z3703,Z188,Z188⟩,⟨Z1000,Z4155,Z1000,Z1000⟩,Z1834,Z2694⟩,⟨⟨Z440,Z3863,Z440,Z440⟩,Z1186,Z2049,(R u117 Z2847 117)⟩,⟨⟨Z616,Z3957,Z616,Z616⟩,(R Z1453 u61 61),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3257⟩,⟨⟨(R u65 Z828 65),Z4039,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1687 u105 105),(R u121 Z2522 121),Z3495⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3756,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1060 6),(R u117 Z1884 117),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨Z469,Z3885,Z469,Z469⟩,(R u57 Z1235 57),Z2126,Z2890⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3977,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,Z1481,(R u48 (R u46 Z2342 46) 48),Z3325⟩,⟨⟨Z872,(R Z4061 u126 126),Z872,Z872⟩,Z1727,Z2573,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3593,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z911,Z4112,Z911,Z911⟩,Z1772,Z2626⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3792,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1105,(R u7 Z1965 7),(R u117 Z2786 117)⟩,⟨⟨Z527,Z3920,Z527,Z527⟩,Z1303,Z2203,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z726 71),Z4003,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1530 u96 96) u126 126),Z2398,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3642,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z973 u28 28) u52 52),Z4133,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1812,Z2682⟩,⟨⟨(R u65 Z399 65),Z3832,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1153 71),Z2005,(R u117 Z2834 117)⟩,⟨⟨Z579,Z3941,Z579,Z579⟩,Z1416,Z2265,(R Z3104 u122 122)⟩,⟨⟨Z792,Z4023,Z792,Z792⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u48 (R u46 Z2439 46) 48),Z3434⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3710,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1004,(R Z4163 u126 126),Z1004,Z1004⟩,Z1839,Z2698⟩,⟨⟨Z447,Z3873,Z447,Z447⟩,Z1202,(R u57 Z2067 57),Z2859⟩,⟨⟨Z625,Z3961,Z625,Z625⟩,Z1459,(R (R (R Z2327 u105 105) u110 110) u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u65 Z835 65),Z4045,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1699,(R u121 Z2529 121),Z3501⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3761,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1069 6),(R u117 Z1892 117),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R u27 Z477 27),Z3900,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u121 Z1260 121),(R (R (R Z2164 u105 105) u110 110) u122 122),Z2897⟩,⟨⟨(R u70 Z667 70),Z3981,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1485 32),(R u46 Z2348 46),Z3333⟩,⟨⟨Z878,Z4080,Z878,Z878⟩,Z1736,Z2586,Z3547⟩⟩⟩,⟨⟨⟨⟨Z35,Z3614,Z35,Z35⟩,⟨Z925,Z4117,Z925,Z925⟩,Z1778,Z2643⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3818,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1120 7),(R u7 Z1977 7),Z2806⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3926,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1317 u122 122),(R (R Z2219 u105 105) u123 123),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4009,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1576,Z2420,Z3401⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3653,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z977 u28 28) u52 52),(R Z4138 u126 126),(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,(R (R Z1824 u44 44) u52 52),Z2686⟩,⟨⟨(R u65 Z411 65),Z3839,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1163,(R u48 Z2019 48),Z2838⟩,⟨⟨Z593,Z3945,Z593,Z593⟩,(R (R Z1423 u91 91) u96 96),(R Z2272 u112 112),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u1 Z802 1),Z4029,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u1 Z1650 1),(R u57 Z2490 57),Z3441⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3716,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u117 Z1037 117),(R Z4167 u126 126),(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1847,(R u117 Z2730 117)⟩,⟨⟨Z453,Z3877,Z453,Z453⟩,(R u57 (R u27 Z1220 27) 57),(R u57 Z2076 57),Z2875⟩,⟨⟨(R u6 Z635 6),Z3967,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1466,(R u48 (R u46 Z2332 46) 48),(R (R (R Z3316 u96 96) u112 112) u126 126)⟩,⟨⟨Z849,Z4051,Z849,Z849⟩,Z1707,Z2548,Z3509⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3773,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1076 6),(R u46 (R u6 Z1920 6) 46),Z2766⟩,⟨⟨(R u27 Z484 27),Z3904,(R u27 Z484 27),(R u27 Z484 27)⟩,Z1274,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2903⟩,⟨⟨Z686,Z3987,Z686,Z686⟩,Z1490,(R u48 Z2384 48),Z3341⟩,⟨⟨Z886,Z4086,Z886,Z886⟩,Z1744,(R Z2592 u122 122),Z3566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470979 ok2470979)
