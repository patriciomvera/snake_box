import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2466076 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3506473) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 102265856147496) (lf 125905692565667) (lf 125905692565667)) (lf 8523341855) (lf 130307766132933)) (node (node (lf 1302673) (lf 3457357) (lf 1302673) (lf 1302673)) (node (lf 837765199746654370) (lf 16912466044) (lf 837765199746654370) (lf 837765199746654370)) (lf 12101424440460528091144) (lf 68727060930605)) (node (node (lf 2080579607) (lf 3424627) (lf 2080579607) (lf 2080579607)) (lf 1080961229026328720) (lf 16040845519) (lf 141303419347177)) (node (node (lf 6375612447) (lf 10201653272) (lf 6375612447) (lf 6375612447)) (lf 11584834534455803985946) (lf 999920078253801626) (lf 17249009904))) (node (node (node (lf 73733) (lf 3309873) (lf 73733) (lf 73733)) (node (lf 3154436131) (lf 131953475846196) (lf 3154436131) (lf 3154436131)) (lf 4765294659) (lf 136905372803301)) (node (node (lf 1319057) (lf 3473749) (lf 1319057) (lf 1319057)) (lf 11879686315) (lf 129206509478091) (lf 139104396091621)) (node (node (lf 6789122479188201341064) (lf 3416479) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12550824083) (lf 6107586627) (lf 1859763)) (node (node (lf 14966579351) (lf 15704580202) (lf 14966579351) (lf 14966579351)) (lf 846779546229620890) (lf 6376087631) (lf 3178761))) (node (node (node (lf 1630343) (lf 3522875) (lf 1630343) (lf 1630343)) (node (lf 101716168335525) (lf 15704342600) (lf 101716168335525) (lf 101716168335525)) (lf 46734143692867) (lf 13355938164705535475754)) (node (node (lf 12013723795) (lf 3375461) (lf 12013723795) (lf 12013723795)) (lf 4228243499) (lf 7315497029) (lf 8523751535)) (node (node (lf 102814874558611) (lf 1187973) (lf 102814874558611) (lf 102814874558611)) (lf 101716973625493) (lf 118761551593620) (lf 141303956185273)) (node (node (lf 2886000675) (lf 12483436602) (lf 2886000675) (lf 2886000675)) (lf 8389107741) (lf 23622975520) (lf 3195157))) (node (node (node (lf 1286289) (lf 3211591) (lf 1286289) (lf 1286289)) (node (lf 1400875) (lf 138553095848026) (lf 1400875) (lf 1400875)) (lf 1026932878448541828) (lf 1062978719843958954)) (node (node (lf 99516071190675) (lf 3178861) (lf 99516071190675) (lf 99516071190675)) (lf 8781505959783715651750) (lf 7449747535) (lf 131957436268718)) (node (node (lf 4093878293) (lf 15301910628) (lf 4093878293) (lf 4093878293)) (lf 136901614280873) (lf 14564368537) (lf 141304224522429)) (node (node (lf 1351717) (lf 16912621692) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 1053967672365564066) (lf 3277083)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244331) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229469349) (lf 125355600674856) (lf 125906229469349) (lf 125906229469349)) (lf 105015844126878) (lf 1062977070778040516)) (node (node (lf 1433735) (lf 3211601) (lf 1433735) (lf 1433735)) (lf 1417261) (lf 1663051) (lf 110016824881924623630434348)) (node (node (lf 10671546515) (lf 3252619) (lf 10671546515) (lf 10671546515)) (lf 3959857203) (lf 5436465225) (lf 9445818464107210014928)) (node (node (lf 4228112407) (lf 12080701492) (lf 4228112407) (lf 4228112407)) (lf 105016045559979) (lf 139103053766869) (lf 3219847))) (node (node (node (lf 1122437) (lf 3473717) (lf 1122437) (lf 1122437)) (node (lf 783718705347707014) (lf 12482838586) (lf 783718705347707014) (lf 783718705347707014)) (lf 5033746499) (lf 136355549880548)) (node (node (lf 1543675923) (lf 3391835) (lf 1543675923) (lf 1543675923)) (lf 11879686309) (lf 120410416439491) (lf 139104396091565)) (node (node (lf 7969822190145161576584) (lf 3539325) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 29140480991253) (lf 46734814781461) (lf 3080313)) (node (node (lf 2214846489) (lf 16644104312) (lf 2214846489) (lf 2214846489)) (lf 4094124077) (lf 8523603999) (lf 3195149))) (node (node (node (lf 79791760605864921497911300) (lf 3375425) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 128104984289445) (lf 1032264) (lf 128104984289445) (lf 128104984289445)) (lf 55531042021443) (lf 131407546245347)) (node (node (lf 29138736029715) (lf 3506533) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 14832738507) (lf 69826572574767)) (node (node (lf 120407194820755) (lf 11275378728) (lf 120407194820755) (lf 120407194820755)) (lf 828761849185206420) (lf 16577716441) (lf 1153058410315186360)) (node (node (lf 6644129827) (lf 14228267092) (lf 6644129827) (lf 6644129827)) (lf 103916399665325) (lf 6778806339) (lf 3211543))) (node (node (node (lf 1417349) (lf 3408201) (lf 1417349) (lf 1417349)) (node (lf 58827831861283) (lf 136354743648356) (lf 58827831861283) (lf 58827831861283)) (lf 1630279) (lf 68727060930667)) (node (node (lf 117110136283283) (lf 3342701) (lf 117110136283283) (lf 117110136283283)) (lf 62125695688745) (lf 7449731143) (lf 62129856946257)) (node (node (lf 14832345243) (lf 16107217008) (lf 14832345243) (lf 14832345243)) (lf 136351858458792) (lf 1794139) (lf 139104060407996)) (node (node (lf 55528894275619) (lf 98966247473176) (lf 55528894275619) (lf 55528894275619)) (lf 8523341883) (lf 59930162274341) (lf 3522847)))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 1204359) (lf 1204359)) (node (lf 8412526037914533249156) (lf 138549740404776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 4094042145) (lf 1062977070777794724)) (node (node (lf 1695919) (lf 3162451) (lf 1695919) (lf 1695919)) (lf 7315234859) (lf 58829174300739) (lf 139104396091627)) (node (node (lf 18143619768329) (lf 3449251) (lf 18143619768329) (lf 18143619768329)) (lf 417827) (lf 7583965261) (lf 9445818464106941382832)) (node (node (lf 10805829787) (lf 1105992) (lf 10805829787) (lf 10805829787)) (lf 103916399583387) (lf 139103053717709) (lf 3326211))) (node (node (node (lf 1105927) (lf 3408183) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 128655343566906) (lf 1384489) (lf 1384489)) (lf 13356277955) (lf 136355549880488)) (node (node (lf 1812127763) (lf 3318163) (lf 1812127763) (lf 1812127763)) (lf 15906349229) (lf 981897982156300482) (lf 9298240007368015970476)) (node (node (lf 50031738724379) (lf 3441023) (lf 50031738724379) (lf 50031738724379)) (lf 1387137825643986964) (lf 1531270608053633044) (lf 3080313)) (node (node (lf 270365) (lf 1106046) (lf 270365) (lf 270365)) (lf 33539064504349) (lf 14967070927) (lf 3326221))) (node (node (node (lf 237585) (lf 3506497) (lf 237585) (lf 237585)) (node (lf 128104984289417) (lf 131955623329876) (lf 128104984289417) (lf 128104984289417)) (lf 55531042086981) (lf 130307900137643)) (node (node (lf 29139004497941) (lf 3424615) (lf 29139004497941) (lf 29139004497941)) (lf 12819243183) (lf 15906513101) (lf 69826438324303)) (node (node (lf 981871590655615122) (lf 12483338298) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228177943) (lf 16577716375) (lf 2072701)) (node (node (lf 12013838499) (lf 15302008932) (lf 12013838499) (lf 12013838499)) (lf 139100906021021) (lf 811043) (lf 3408153))) (node (node (node (lf 1679533) (lf 3539273) (lf 1679533) (lf 1679533)) (node (lf 129204361732267) (lf 136355146301546) (lf 129204361732267) (lf 129204361732267)) (lf 12027628456416746422278) (lf 59930565189709)) (node (node (lf 117110136348821) (lf 3375473) (lf 117110136348821) (lf 117110136348821)) (lf 7583703085) (lf 14027448519) (lf 1657386792662171696)) (node (node (lf 12684861589) (lf 16912523388) (lf 12684861589) (lf 12684861589)) (lf 34638710399019) (lf 1558297154224209946) (lf 210015244632126)) (node (node (lf 55528894341157) (lf 119856968712216) (lf 55528894341157) (lf 55528894341157)) (lf 8523341871) (lf 13134568224772871192612) (lf 3522851)))) (node (node (node (node (lf 1597587) (lf 3178801) (lf 1597587) (lf 1597587)) (node (lf 2751782947) (lf 116560312827956) (lf 2751782947) (lf 2751782947)) (lf 1441185969645944864) (lf 196819964149798)) (node (node (lf 270353) (lf 3342675) (lf 270353) (lf 270353)) (lf 4094009381) (lf 12175328513094859710530) (lf 130307900350669)) (node (node (lf 1261025489527685128) (lf 3187075) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12550840499) (lf 131955422773392) (lf 679987)) (node (node (lf 10671579287) (lf 14630838362) (lf 10671579287) (lf 10671579287)) (lf 102816351084699) (lf 1135028616763703452) (lf 3482023))) (node (node (node (lf 581639) (lf 3359035) (lf 581639) (lf 581639)) (node (lf 1333091880732508196) (lf 12483280954) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 15235342531) (lf 59930564976683)) (node (node (lf 10134659219) (lf 3473761) (lf 10134659219) (lf 10134659219)) (lf 3288719399) (lf 5167996997) (lf 7584211051)) (node (node (lf 10404368998033204142098) (lf 1105925) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101716973740181) (lf 119311307415701) (lf 136905775456473)) (node (node (lf 1335331) (lf 11275477032) (lf 1335331) (lf 1335331)) (lf 4094074925) (lf 23623090256) (lf 3260687))) (node (node (node (lf 368669) (lf 3178821) (lf 368669) (lf 368669)) (node (lf 8560081976655523119240) (lf 125358956118106) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125907840311491) (lf 129207851638955)) (node (node (lf 83417800140907063963435012) (lf 3359083) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040452267) (lf 8707854109071898132676) (lf 110621361578709332567638062)) (node (node (lf 1946378261) (lf 14228168788) (lf 1946378261) (lf 1946378261)) (lf 170427658059798) (lf 135254830153878) (lf 208915598770236)) (node (node (lf 15235080355) (lf 16107315312) (lf 15235080355) (lf 15235080355)) (lf 1135011022429913260) (lf 15369789635) (lf 3522841))) (node (node (node (lf 647185) (lf 3260747) (lf 647185) (lf 647185)) (node (lf 102816082649251) (lf 138554572243056) (lf 102816082649251) (lf 102816082649251)) (lf 40136939708425) (lf 68727060930661)) (node (node (lf 7822230220957683957892) (lf 3482023) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 132503030849709) (lf 14966972619) (lf 141303419363565)) (node (node (lf 1302559) (lf 1187847) (lf 1302559) (lf 1302559)) (lf 32439015923739) (lf 121510733373595) (lf 1720444884026638398)) (node (node (lf 95119098552483) (lf 136349643374616) (lf 95119098552483) (lf 95119098552483)) (lf 8523341883) (lf 128108474425509) (lf 3375401))))) (node (node (node (node (node (lf 286739) (lf 3522857) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 11274879016) (lf 125906229436579) (lf 125906229436579)) (lf 105015844126878) (lf 130307766132901)) (node (node (lf 1433745) (lf 3490125) (lf 1433745) (lf 1433745)) (lf 1053937981860438178) (lf 1477220814650114056) (lf 68726792429645)) (node (node (lf 10256524826167014998022) (lf 3473779) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1080961229026295952) (lf 8781650092566125297862) (lf 141303419347121)) (node (node (lf 2080595991) (lf 11274616839) (lf 2080595991) (lf 2080595991)) (lf 11584825526706189451290) (lf 120960977551514) (lf 3162371))) (node (node (node (lf 172037) (lf 3375413) (lf 172037) (lf 172037)) (node (lf 319523) (lf 136351522422836) (lf 319523) (lf 319523)) (lf 5033730115) (lf 132506789388457)) (node (node (lf 1450129) (lf 3490133) (lf 1450129) (lf 1450129)) (lf 11611234469) (lf 120410282221763) (lf 132507057823949)) (node (node (lf 7969714099905612644488) (lf 3441021) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 837768498751226002) (lf 6107586579) (lf 16510632114)) (node (node (lf 14966841503) (lf 16107044871) (lf 14966841503) (lf 14966841503)) (lf 855786745484361882) (lf 8523604059) (lf 3211529))) (node (node (node (lf 40134926082057) (lf 3178813) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447402149) (lf 16107044936) (lf 128104447402149) (lf 128104447402149)) (lf 55530236715075) (lf 13355938164705535279146)) (node (node (lf 12013756563) (lf 3391845) (lf 12013756563) (lf 12013756563)) (lf 7449468971) (lf 12249124497688531386436) (lf 7584211023)) (node (node (lf 120407060603027) (lf 10200743941) (lf 120407060603027) (lf 120407060603027)) (lf 103915996881045) (lf 120960574849172) (lf 141303956054201)) (node (node (lf 3422871587) (lf 589841) (lf 3422871587) (lf 3422871587)) (lf 68723570810925) (lf 1859683) (lf 3227925))) (node (node (node (lf 1417361) (lf 3227975) (lf 1417361) (lf 1417361)) (node (lf 58827026571307) (lf 14630764634) (lf 58827026571307) (lf 58827026571307)) (lf 1026937276495052932) (lf 1071985919098699946)) (node (node (lf 117108257235091) (lf 3195245) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 5302214727) (lf 131957436039342)) (node (node (lf 10478020867438799962132) (lf 15704342533) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 136901614280857) (lf 16711884953) (lf 140754468831452)) (node (node (lf 29139809902627) (lf 1032209) (lf 29139809902627) (lf 29139809902627)) (lf 516155) (lf 1876069) (lf 3440925)))) (node (node (node (node (lf 1204357) (lf 3260715) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 128654135607336) (lf 125906229502117) (lf 125906229502117)) (lf 12819218590) (lf 1062977070778040484)) (node (node (lf 1695879) (lf 3244369) (lf 1695879) (lf 1695879)) (lf 3288703019) (lf 43435877294147) (lf 110016824868412175078228012)) (node (node (lf 711652314142883974) (lf 3375481) (lf 711652314142883974) (lf 711652314142883974)) (lf 3557187619) (lf 7583965263) (lf 9445818464107210014896)) (node (node (lf 6375596055) (lf 12482723847) (lf 6375596055) (lf 6375596055)) (lf 105016045559963) (lf 121510733455517) (lf 3227907))) (node (node (node (lf 1220741) (lf 3506485) (lf 1220741) (lf 1220741)) (node (lf 92370185240710) (lf 116560715481146) (lf 92370185240710) (lf 92370185240710)) (lf 5570617411) (lf 1117024664621449384)) (node (node (lf 1812111379) (lf 3440987) (lf 1812111379) (lf 1812111379)) (lf 12685025453) (lf 129206509461699) (lf 139104127590605)) (node (node (lf 7969822190145161560200) (lf 3359103) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661720085) (lf 186922681647172) (lf 3080313)) (node (node (lf 270367) (lf 16912449543) (lf 270367) (lf 270367)) (lf 4094124061) (lf 69825364451407) (lf 3244301))) (node (node (node (lf 6198790635083801870468) (lf 3408193) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160357) (lf 119860995244116) (lf 128105521160357) (lf 128105521160357)) (lf 46734412161093) (lf 131407546245291)) (node (node (lf 46730922074131) (lf 3539301) (lf 46730922074131) (lf 46730922074131)) (lf 91277957943850287122169894) (lf 15906480331) (lf 8523735147)) (node (node (lf 120409073901723) (lf 12080021509) (lf 120409073901723) (lf 120409073901723)) (lf 846776247694688404) (lf 14967054487) (lf 1153058410315055288)) (node (node (lf 87650737709102135901454371) (lf 14630469649) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399665309) (lf 6778806307) (lf 3227927))) (node (node (node (lf 1679493) (lf 3424585) (lf 1679493) (lf 1679493)) (node (lf 10994520702001000833058) (lf 138553766936676) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 4899528771) (lf 62129722712141)) (node (node (lf 99516339658901) (lf 3285391) (lf 99516339658901) (lf 99516339658901)) (lf 7583703087) (lf 7449862223) (lf 62129856716849)) (node (node (lf 10805813397) (lf 16643981317) (lf 10805813397) (lf 10805813397)) (lf 136351858458776) (lf 50033349713947) (lf 1153060608667254972)) (node (node (lf 29140078370853) (lf 102264782405656) (lf 29140078370853) (lf 29140078370853)) (lf 516143) (lf 1603340847750594628) (lf 3359011)))) (node (node (node (node (lf 1335431) (lf 3522861) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 11275321384) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1441185969645944864) (lf 7449894951)) (node (node (lf 927837191354318982) (lf 3195219) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288703013) (lf 58829979639883) (lf 132507057873101)) (node (node (lf 18143619751945) (lf 3473785) (lf 18143619751945) (lf 18143619751945)) (lf 417811) (lf 7583965257) (lf 9445818463007429755056)) (node (node (lf 10805829783) (lf 14227767303) (lf 10805829783) (lf 10805829783)) (lf 105015911276715) (lf 139103053717661) (lf 3350935))) (node (node (node (lf 73735) (lf 3424567) (lf 73735) (lf 73735)) (node (lf 26940786663461) (lf 131953878499386) (lf 26940786663461) (lf 26940786663461)) (lf 13624713411) (lf 1925227)) (node (node (lf 5570224147) (lf 3375457) (lf 5570224147) (lf 5570224147)) (lf 8707709976289488486564) (lf 1053955576194228418) (lf 9298226494919463764140)) (node (node (lf 50031738740763) (lf 3473791) (lf 50031738740763) (lf 50031738740763)) (lf 11363464594523139899412) (lf 186922681532436) (lf 141303956300009)) (node (node (lf 270361) (lf 10200743953) (lf 270361) (lf 270361)) (lf 68723570860085) (lf 14967070879) (lf 3162383))) (node (node (node (lf 368657) (lf 3522881) (lf 368657) (lf 368657)) (node (lf 128105521160329) (lf 136353669906516) (lf 128105521160329) (lf 128105521160329)) (lf 97926090784102505085681668) (lf 131407411962059)) (node (node (lf 46731190542357) (lf 3457383) (lf 46731190542357) (lf 46731190542357)) (lf 16040468655) (lf 14832738501) (lf 69826438324271)) (node (node (lf 981886983818403986) (lf 589829) (lf 981886983818403986) (lf 981886983818403986)) (lf 1396149972701069334) (lf 16577519767) (lf 25502392428)) (node (node (lf 15235063971) (lf 15704342545) (lf 15235063971) (lf 15235063971)) (lf 139100905971885) (lf 7181459523) (lf 3424537))) (node (node (node (lf 918828892453732484) (lf 3162443) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102815948431523) (lf 138554169589866) (lf 102815948431523) (lf 102815948431523)) (lf 13893165251) (lf 59930565189677)) (node (node (lf 6641530511650192507012) (lf 3408241) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7583703081) (lf 14966989007) (lf 1657386792661942320)) (node (node (lf 14832345237) (lf 1032197) (lf 14832345237) (lf 14832345237)) (lf 33539064487963) (lf 1558295504352788506) (lf 210015244501054)) (node (node (lf 88253503491431971867082756) (lf 125354526933016) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8523341855) (lf 1603340847750348836) (lf 3178789)))) (node (node (node (node (lf 1597603) (lf 3211569) (lf 1597603) (lf 1597603)) (node (lf 3154452519) (lf 119858847760436) (lf 3154452519) (lf 3154452519)) (lf 175926021586976) (lf 196819158614054)) (node (node (lf 401425) (lf 3375445) (lf 401425) (lf 401425)) (lf 7315234853) (lf 12175328519692063703115) (lf 130307900350637)) (node (node (lf 1261025489527668744) (lf 3219847) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12148170915) (lf 6107603027) (lf 203416228479026)) (node (node (lf 12819095707) (lf 15301640199) (lf 12819095707) (lf 12819095707)) (lf 855787295844221098) (lf 1135028616763637916) (lf 3514795))) (node (node (node (lf 1122439) (lf 3391803) (lf 1122439) (lf 1122439)) (node (lf 1333088032240467976) (lf 14227767368) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 15235375299) (lf 61030076801099)) (node (node (lf 10403094675) (lf 3490145) (lf 10403094675) (lf 10403094675)) (lf 4228259887) (lf 7315497035) (lf 69826572574827)) (node (node (lf 10404369013426501148690) (lf 1089543) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103915996995733) (lf 121510330671253) (lf 136905775456441)) (node (node (lf 2617548835) (lf 12080021521) (lf 2617548835) (lf 2617548835)) (lf 4094074909) (lf 23623090208) (lf 3293455))) (node (node (node (lf 630813) (lf 3195205) (lf 630813) (lf 630813)) (node (lf 8560118005452542083208) (lf 128657491050586) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125908377182403) (lf 1071986469458690250)) (node (node (lf 83418980732527781374738436) (lf 3391851) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819226791) (lf 5436465227) (lf 132507192090831)) (node (node (lf 4093878299) (lf 14630469637) (lf 4093878299) (lf 4093878299)) (lf 170428463366166) (lf 135254427353238) (lf 208915598770236)) (node (node (lf 12013887651) (lf 16643981329) (lf 12013887651) (lf 12013887651)) (lf 1135011022429913244) (lf 15369789603) (lf 3162395))) (node (node (node (lf 647199) (lf 3293515) (lf 647199) (lf 647199)) (node (lf 129204361715875) (lf 16107159664) (lf 129204361715875) (lf 129204361715875)) (lf 44535120453641) (lf 62129722662989)) (node (node (lf 7822230220957885309060) (lf 3506545) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 132503030849705) (lf 16040714443) (lf 141303419363561)) (node (node (lf 2214846491) (lf 1105937) (lf 2214846491) (lf 2214846491)) (lf 94902964506261946789871642) (lf 122610245001371) (lf 141304224751857)) (node (node (lf 99517145063587) (lf 138548666662936) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705583) (lf 130307497681093) (lf 3408169))))) (node (node (node (node (node (lf 548883) (lf 3162411) (lf 548883) (lf 548883)) (node (lf 99517413531813) (lf 116559507521576) (lf 99517413531813) (lf 99517413531813)) (lf 12819316910) (lf 128108474179749)) (node (node (lf 1695889) (lf 3490127) (lf 1695889) (lf 1695889)) (lf 1053944578930204834) (lf 1477224663142154248) (lf 68726792429613)) (node (node (lf 10268893331) (lf 3506547) (lf 10268893331) (lf 10268893331)) (lf 1466419) (lf 1712209) (lf 141303419314385)) (node (node (lf 4228112411) (lf 11275395112) (lf 4228112411) (lf 4228112411)) (lf 11584834533905444192282) (lf 122060489179290) (lf 3187075))) (node (node (node (lf 303109) (lf 3391797) (lf 303109) (lf 303109)) (node (lf 385063) (lf 138550545711156) (lf 385063) (lf 385063)) (lf 5570601027) (lf 136904835899561)) (node (node (lf 1712273) (lf 3539285) (lf 1712273) (lf 1712273)) (lf 12684992683) (lf 129206375243971) (lf 132507057823917)) (node (node (lf 7969822190145161576596) (lf 3473789) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1482805) (lf 12470404363979179180050) (lf 2040055)) (node (node (lf 1318945) (lf 16107233392) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 6376087583) (lf 3227913))) (node (node (node (lf 79790579942186610048679940) (lf 3277117) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104447402121) (lf 16643981384) (lf 128104447402121) (lf 128104447402121)) (lf 46734412128323) (lf 13355929156955920744490)) (node (node (lf 801725406134829203) (lf 3424613) (lf 801725406134829203) (lf 801725406134829203)) (lf 4228243495) (lf 14027432139) (lf 7584210991)) (node (node (lf 120409073885339) (lf 10201636888) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163571364) (lf 990910679573102740) (lf 136904835801273)) (node (node (lf 6644097059) (lf 1187912) (lf 6644097059) (lf 6644097059)) (lf 68723570810909) (lf 827491) (lf 3277077))) (node (node (node (lf 1679505) (lf 3342663) (lf 1679505) (lf 1679505)) (node (lf 58827831877675) (lf 128658162139236) (lf 58827831877675) (lf 58827831877675)) (lf 8412670172895966150788) (lf 1941613)) (node (node (lf 99516339626131) (lf 3244397) (lf 99516339626131) (lf 99516339626131)) (lf 26941189365801) (lf 6375989323) (lf 131407344681134)) (node (node (lf 10537361557) (lf 15704563818) (lf 10537361557) (lf 10537361557)) (lf 136901614182553) (lf 136903762026649) (lf 140754468831420)) (node (node (lf 55528088969251) (lf 1187966) (lf 55528088969251) (lf 55528088969251)) (lf 4228341807) (lf 59930162520133) (lf 3490077)))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 131952670539816) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4228358193) (lf 1044961022799544484)) (node (node (lf 1433759) (lf 3293521) (lf 1433759) (lf 1433759)) (lf 3020251173) (lf 50033081294923) (lf 110016824881924623227781164)) (node (node (lf 1253401) (lf 3408249) (lf 1253401) (lf 1253401)) (lf 3557187603) (lf 5436448841) (lf 8892402629997261095088)) (node (node (lf 6375858207) (lf 12483354682) (lf 6375858207) (lf 6375858207)) (lf 103916399648939) (lf 139103053766861) (lf 3260675))) (node (node (node (lf 1351813) (lf 3522869) (lf 1351813) (lf 1351813)) (node (lf 95668787273862) (lf 119859250413626) (lf 95668787273862) (lf 95668787273862)) (lf 6644392003) (lf 131957033566376)) (node (node (lf 3422724115) (lf 3490139) (lf 3422724115) (lf 3422724115)) (lf 12684992677) (lf 129207314800843) (lf 139104127590573)) (node (node (lf 1269787) (lf 3383707) (lf 1269787) (lf 1269787)) (lf 1387141674136125476) (lf 186922681647124) (lf 3080313)) (node (node (lf 2214830105) (lf 16912539772) (lf 2214830105) (lf 2214830105)) (lf 8389107771) (lf 69825364451359) (lf 3260685))) (node (node (node (lf 684626317392527492) (lf 3440961) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 128104447385737) (lf 125358553464916) (lf 128104447385737) (lf 128104447385737)) (lf 55530505183301) (lf 130307900334283)) (node (node (lf 46731190509587) (lf 3359079) (lf 46731190509587) (lf 46731190509587)) (lf 11879702699) (lf 14027432133) (lf 7449960527)) (node (node (lf 120409073868947) (lf 12080685108) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163456660) (lf 16577667271) (lf 1121531562716496056)) (node (node (lf 11208532131) (lf 14630920282) (lf 11208532131) (lf 11208532131)) (lf 139100906021045) (lf 876643) (lf 3277079))) (node (node (node (lf 1417373) (lf 3457353) (lf 1417373) (lf 1417373)) (node (lf 10994736874783114616866) (lf 15301853284) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5302198343) (lf 62129722712109)) (node (node (lf 117108525703317) (lf 3309935) (lf 117108525703317) (lf 117108525703317)) (lf 3288703017) (lf 100949364644900102929465414) (lf 62129722499121)) (node (node (lf 12684894365) (lf 16644087928) (lf 12684894365) (lf 12684894365)) (lf 136351858360472) (lf 1558297154224275530) (lf 69826438225983)) (node (node (lf 55528357437477) (lf 10201137176) (lf 55528357437477) (lf 55528357437477)) (lf 516127) (lf 1603340847750594596) (lf 3391779)))) (node (node (node (node (lf 1597575) (lf 3359023) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 102266661453876) (lf 1368103) (lf 1368103)) (lf 175926021685296) (lf 7449665575)) (node (node (lf 1187857) (lf 3227987) (lf 1187857) (lf 1187857)) (lf 4094042157) (lf 58829979607107) (lf 132507057873069)) (node (node (lf 1261025489527685140) (lf 3506553) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 3959840803) (lf 101553901283135817486237712) (lf 811091)) (node (node (lf 12819112095) (lf 14228185172) (lf 12819112095) (lf 12819112095)) (lf 105015911276699) (lf 1135028616763703500) (lf 3416479))) (node (node (node (lf 188423) (lf 3473719) (lf 188423) (lf 188423)) (node (lf 26940786663433) (lf 136351925076026) (lf 26940786663433) (lf 26940786663433)) (lf 15235326147) (lf 61030211084363)) (node (node (lf 3422773267) (lf 3408225) (lf 3422773267) (lf 3422773267)) (lf 1433647) (lf 1679437) (lf 9298240007367613317292)) (node (node (lf 50031738707987) (lf 3506559) (lf 50031738707987) (lf 50031738707987)) (lf 1387141674136010772) (lf 121510599237829) (lf 141303956299993)) (node (node (lf 88521290514576) (lf 10201735192) (lf 88521290514576) (lf 88521290514576)) (lf 68723570860077) (lf 122610177917086) (lf 3211535))) (node (node (node (lf 630801) (lf 3547567) (lf 630801) (lf 630801)) (node (lf 6789194545579406164104) (lf 138552693194836) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 97926681079912863791333380) (lf 131407411962027)) (node (node (lf 46732801155093) (lf 3506535) (lf 46732801155093) (lf 46732801155093)) (lf 11745452199) (lf 15906480325) (lf 8523735119)) (node (node (lf 1286173) (lf 1089608) (lf 1286173) (lf 1286173)) (lf 170428463464486) (lf 135254830153926) (lf 208915598770236)) (node (node (lf 11476983971) (lf 15704662122) (lf 11476983971) (lf 11476983971)) (lf 139100905971869) (lf 7181459491) (lf 3473689))) (node (node (node (lf 253969) (lf 3195211) (lf 253969) (lf 253969)) (node (lf 129204227498147) (lf 15704506474) (lf 129204227498147) (lf 129204227498147)) (lf 113263053914246) (lf 68726792478797)) (node (node (lf 7822122132367603810436) (lf 3441009) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 91882494582086001678942224) (lf 16040730831) (lf 1657386792527724592)) (node (node (lf 14832607389) (lf 1089662) (lf 14832607389) (lf 14832607389)) (lf 34638576115739) (lf 122610379350219) (lf 1720444884026638398)) (node (node (lf 88255274378863047984037892) (lf 128653061865496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228341807) (lf 130307766132963) (lf 3195173)))) (node (node (node (node (lf 873787397950718084) (lf 3244337) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3154452519) (lf 125356405981236) (lf 3154452519) (lf 3154452519)) (lf 175925887369248) (lf 196819963920422)) (node (node (lf 663569) (lf 3391829) (lf 663569) (lf 663569)) (lf 7315365933) (lf 113813212455107) (lf 139104127639757)) (node (node (lf 101715094462613) (lf 3375485) (lf 101715094462613) (lf 101715094462613)) (lf 12148170899) (lf 5704933443) (lf 2023651)) (node (node (lf 14966579355) (lf 15301927012) (lf 14966579355) (lf 14966579355)) (lf 855787295844221082) (lf 1135028616360984732) (lf 3547567))) (node (node (node (lf 1237127) (lf 3440955) (lf 1237127) (lf 1237127)) (node (lf 1333091880732508168) (lf 14630469704) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 1017924579749298371) (lf 61030076801067)) (node (node (lf 12013707411) (lf 3514795) (lf 12013707411) (lf 12013707411)) (lf 7449485359) (lf 5436448837) (lf 62129856929871)) (node (node (lf 102815008792731) (lf 1187845) (lf 102815008792731) (lf 102815008792731)) (lf 99517816152213) (lf 120960776315076) (lf 136905775325369)) (node (node (lf 2885984291) (lf 12080783412) (lf 2885984291) (lf 2885984291)) (lf 8389107765) (lf 193520355377184) (lf 3326223))) (node (node (node (lf 630829) (lf 3342661) (lf 630829) (lf 630829)) (node (lf 8560118009301034123400) (lf 131956025983066) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125908377247941) (lf 1071986469458690218)) (node (node (lf 83418980840616371454885892) (lf 3441003) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16040452263) (lf 5436465223) (lf 132507192090799)) (node (node (lf 2214830101) (lf 14630821978) (lf 2214830101) (lf 2214830101)) (lf 1396149972701069334) (lf 135254830006422) (lf 141304224653533)) (node (node (lf 15235113123) (lf 16644186232) (lf 15235113123) (lf 15235113123)) (lf 1135011022429847708) (lf 15772442819) (lf 3195163))) (node (node (node (lf 647215) (lf 3342667) (lf 647215) (lf 647215)) (node (lf 129205167055019) (lf 138555109113976) (lf 129205167055019) (lf 129205167055019)) (lf 44535120437257) (lf 62129722662957)) (node (node (lf 1237015) (lf 3359091) (lf 1237015) (lf 1237015)) (lf 132503030833321) (lf 14966972615) (lf 132507192074417)) (node (node (lf 2214846487) (lf 1187975) (lf 2214846487) (lf 2214846487)) (lf 11584834534455804051498) (lf 122060556427466) (lf 17249042680)) (node (node (lf 125905424130211) (lf 10201579544) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705567) (lf 130307497681061) (lf 3424553))))) (node (node (node (node (node (lf 548899) (lf 3195179) (lf 548899) (lf 548899)) (node (lf 125905692598437) (lf 119858042454056) (lf 125905692598437) (lf 125905692598437)) (lf 12819316894) (lf 130307497435301)) (node (node (lf 1302663) (lf 3178833) (lf 1302663) (lf 1302663)) (lf 1053944579064422562) (lf 1477224663142137864) (lf 110016382146554406048989228)) (node (node (lf 10671562903) (lf 3539315) (lf 10671562903) (lf 10671562903)) (lf 434227) (lf 5436465229) (lf 141303419314353)) (node (node (lf 6375596059) (lf 12080021511) (lf 6375596059) (lf 6375596059)) (lf 105016045559987) (lf 121510733455565) (lf 3195139))) (node (node (node (lf 565253) (lf 3424565) (lf 565253) (lf 565253)) (node (lf 96218610196643) (lf 12080627764) (lf 96218610196643) (lf 96218610196643)) (lf 6644342851) (lf 136905372803241)) (node (node (lf 1204243) (lf 3359067) (lf 1204243) (lf 1204243)) (lf 15906218155) (lf 129207314784459) (lf 139104396091597)) (node (node (lf 7969822186296669536392) (lf 3506557) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538661834773) (lf 1744981) (lf 2039929)) (node (node (lf 2214846489) (lf 16643981319) (lf 2214846489) (lf 2214846489)) (lf 4094124085) (lf 8523604047) (lf 3178765))) (node (node (node (lf 79791760533807327459983364) (lf 3350935) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 101716705222821) (lf 16912449608) (lf 101716705222821) (lf 101716705222821)) (lf 55530505150531) (lf 13355938164155175485482)) (node (node (lf 1220629) (lf 3457381) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 13758980293) (lf 69826572574799)) (node (node (lf 102815008776339) (lf 11274616837) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163571348) (lf 14967054535) (lf 1153058410315186392)) (node (node (lf 3422904355) (lf 14227767313) (lf 3422904355) (lf 3422904355)) (lf 95509714816837451367415836) (lf 7181475939) (lf 3162391))) (node (node (node (lf 1286277) (lf 3375433) (lf 1286277) (lf 1286277)) (node (lf 58827831894059) (lf 131956697071716) (lf 58827831894059) (lf 58827831894059)) (lf 1026937276964839556) (lf 62129722712165)) (node (node (lf 117108525670547) (lf 3309933) (lf 117108525670547) (lf 117108525670547)) (lf 3288719401) (lf 6375989319) (lf 1974385)) (node (node (lf 12684861595) (lf 16107044869) (lf 12684861595) (lf 12684861595)) (lf 101716906541208) (lf 136354006204568) (lf 140754468700348)) (node (node (lf 29140078338083) (lf 92369177608216) (lf 29140078338083) (lf 29140078338083)) (lf 4228341791) (lf 55531981545509) (lf 3522845)))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 1597573) (lf 1597573)) (node (lf 8412490009117514285188) (lf 136350717116456) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 4228259873) (lf 1062975421309026468)) (node (node (lf 1695903) (lf 3342673) (lf 1695903) (lf 1695903)) (lf 4094009387) (lf 58829979623499) (lf 132507057873125)) (node (node (lf 18143619768341) (lf 3424633) (lf 18143619768341) (lf 18143619768341)) (lf 483379) (lf 62127843418185) (lf 9445818464107209818288)) (node (node (lf 86441664369572614550798358) (lf 589831) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 103916399648923) (lf 139103053766813) (lf 3293443))) (node (node (node (lf 1613957) (lf 3359031) (lf 1613957) (lf 1613957)) (node (lf 95668720124038) (lf 125356808634426) (lf 95668720124038) (lf 95668720124038)) (lf 97322144410151951708749891) (lf 136355080077480)) (node (node (lf 5570207763) (lf 3277151) (lf 5570207763) (lf 5570207763)) (lf 15906218149) (lf 129207314768067) (lf 8855504637150434525356)) (node (node (lf 32437673631771) (lf 3408255) (lf 32437673631771) (lf 32437673631771)) (lf 1387141674136125460) (lf 1531270608053633044) (lf 3080313)) (node (node (lf 2214830105) (lf 1032199) (lf 2214830105) (lf 2214830105)) (lf 33539064504365) (lf 12913288357382577569822) (lf 3293453))) (node (node (node (lf 756683911430455428) (lf 3473729) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128105521225897) (lf 128657088397396) (lf 128105521225897) (lf 128105521225897)) (lf 55531042054213) (lf 130307900334251)) (node (node (lf 46732801122323) (lf 3408231) (lf 46732801122323) (lf 46732801122323)) (lf 11879702695) (lf 14832771277) (lf 7449960495)) (node (node (lf 837756402579759250) (lf 12482723845) (lf 837756402579759250) (lf 837756402579759250)) (lf 3422871575) (lf 14966907031) (lf 1153058409375531192)) (node (node (lf 11476967587) (lf 15301640209) (lf 11476967587) (lf 11476967587)) (lf 139100906021037) (lf 811075) (lf 3375385))) (node (node (node (lf 1679517) (lf 3490121) (lf 1679517) (lf 1679517)) (node (lf 102816082665643) (lf 131957099724906) (lf 102816082665643) (lf 102816082665643)) (lf 5302181955) (lf 68726792478821)) (node (node (lf 117110136316053) (lf 3342703) (lf 117110136316053) (lf 117110136316053)) (lf 62125695672361) (lf 14027448523) (lf 1657386792662171728)) (node (node (lf 14832378013) (lf 16912449541) (lf 14832378013) (lf 14832378013)) (lf 1531963) (lf 1558297154224275482) (lf 210015244632158)) (node (node (lf 55528894308389) (lf 116558433779736) (lf 55528894308389) (lf 55528894308389)) (lf 1040447) (lf 1603336999258325028) (lf 3457315)))) (node (node (node (node (lf 1335443) (lf 3440943) (lf 1335443) (lf 1335443)) (node (lf 2751782947) (lf 12080185396) (lf 2751782947) (lf 2751782947)) (lf 175926021685280) (lf 196819964149830)) (node (node (lf 139273) (lf 3277139) (lf 139273) (lf 139273)) (lf 7315267629) (lf 12175256455500821782594) (lf 139104127639781)) (node (node (lf 1261021641035644936) (lf 3539321) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 3959840787) (lf 114912791199888) (lf 811059)) (node (node (lf 14966595743) (lf 14630469639) (lf 14966595743) (lf 14966595743)) (lf 105015911211163) (lf 995415378645057692) (lf 3449251))) (node (node (node (lf 319495) (lf 3522871) (lf 319495) (lf 319495)) (node (lf 26940786647049) (lf 138550948364346) (lf 26940786647049) (lf 26940786647049)) (lf 13624729795) (lf 59930565173323)) (node (node (lf 5570256915) (lf 3440993) (lf 5570256915) (lf 5570256915)) (lf 3288719403) (lf 5436448843) (lf 1957999)) (node (node (lf 10404224882845128286226) (lf 3539327) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 101716973740197) (lf 121510599237781) (lf 141303956299961)) (node (node (lf 88521290481808) (lf 11274616849) (lf 88521290481808) (lf 88521290481808)) (lf 68723570860061) (lf 6376005665) (lf 3244303))) (node (node (node (lf 368645) (lf 3391811) (lf 368645) (lf 368645)) (node (lf 8560118009301034123428) (lf 14228111444) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 117111747289283) (lf 131407411765419)) (node (node (lf 46732801187861) (lf 3539303) (lf 46732801187861) (lf 46732801187861)) (lf 12819226795) (lf 15906611405) (lf 8523735087)) (node (node (lf 2214830107) (lf 14227767301) (lf 2214830107) (lf 2214830107)) (lf 170428463464470) (lf 122060287819926) (lf 25502392380)) (node (node (lf 12013854883) (lf 16107044881) (lf 12013854883) (lf 12013854883)) (lf 851282596235411612) (lf 15772459235) (lf 3490073))) (node (node (node (lf 385041) (lf 3244363) (lf 385041) (lf 385041)) (node (lf 129205167038635) (lf 136355548954736) (lf 129205167038635) (lf 129205167038635)) (lf 44535120453701) (lf 68726792478765)) (node (node (lf 7822230218758660702340) (lf 3457393) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 97318524526761) (lf 13893198023) (lf 132507192107241)) (node (node (lf 8117414157133615939732) (lf 139271) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 34638576050203) (lf 122610379350171) (lf 1720444884026638398)) (node (node (lf 88255274414894044227608580) (lf 131951596797976) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 4228341791) (lf 128108474425541) (lf 3227941)))) (node (node (node (node (lf 1089541) (lf 3260721) (lf 1089541) (lf 1089541)) (node (lf 335911) (lf 128654940913716) (lf 335911) (lf 335911)) (lf 1597507) (lf 1612349146315407398)) (node (node (lf 1187977) (lf 3424597) (lf 1187977) (lf 1187977)) (lf 90673421238059478307651620) (lf 120410416455883) (lf 139104127639725)) (node (node (lf 119309428007061) (lf 3391869) (lf 119309428007061) (lf 119309428007061)) (lf 12550824099) (lf 5704933395) (lf 2023603)) (node (node (lf 12819095703) (lf 15704342535) (lf 12819095703) (lf 12819095703)) (lf 855787295844155546) (lf 1826911) (lf 3383707))) (node (node (node (lf 1368199) (lf 3506491) (lf 1368199) (lf 1368199)) (node (lf 1333091880732491784) (lf 15301640264) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 1613893) (lf 13355938164705535475786)) (node (node (lf 10403111059) (lf 3539297) (lf 10403111059) (lf 10403111059)) (lf 3154468903) (lf 7315529805) (lf 62129856929839)) (node (node (lf 120407194837147) (lf 1089553) (lf 120407194837147) (lf 120407194837147)) (lf 103916265447573) (lf 120960776315028) (lf 141303956185305)) (node (node (lf 6644080675) (lf 12482723857) (lf 6644080675) (lf 6644080675)) (lf 8389107757) (lf 193520355377184) (lf 3178773))) (node (node (node (lf 9887797121271134814212) (lf 3162439) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034107016) (lf 136354072559706) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 954875284410613892) (lf 1071986469458493610)) (node (node (lf 86321931657363) (lf 3457387) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 6376005711) (lf 131957436268750)) (node (node (lf 4093911069) (lf 15301640197) (lf 4093911069) (lf 4093911069)) (lf 101716973658265) (lf 16711885013) (lf 141304224653501)) (node (node (lf 8338730055520019054755) (lf 16912449553) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1135011022027194524) (lf 15772442787) (lf 3244315))) (node (node (node (lf 9961593105864873607174) (lf 3391821) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167022243) (lf 16644030584) (lf 129205167022243) (lf 129205167022243)) (lf 1477224663142154308) (lf 68727060930637)) (node (node (lf 1677910035) (lf 3391859) (lf 1677910035) (lf 1677910035)) (lf 797232803100295312) (lf 16040714439) (lf 141303419363505)) (node (node (lf 4228128799) (lf 10200743943) (lf 4228128799) (lf 4228128799)) (lf 11584834534455804051482) (lf 122060556427418) (lf 17249042672)) (node (node (lf 99517413499043) (lf 98967321215016) (lf 99517413499043) (lf 99517413499043)) (lf 8523341871) (lf 125909316706469) (lf 3457321))))))
set_option maxRecDepth 524288 in
private def p2466076 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x316e48e879f12562a7262cc0c10215134626884cd0c11315e57884b098ab134c22f4c5389a61192628c06300ca02943598712989f010c08d4c4d8abe295a562c58f1589312e2b0855a98930f8c20b4c478b3e1ff2622c89d0f2a22d42dd4c4396d614ba436c8f910d931063328608987f258c337895e982b1cb460a890c987b0ab40394c3b87de1dc261cc3630e9530de1b1874897d71d4c5dccb3d12392dfe3608b7086a30d444b5486f925a23021a8c7bd1286158c1a8894b01fa009401183070662208c3cf892b0e4a15642cf87fd12e520061de87568ffb0fbc3b94481843e08ea1a8c9730e4a1ef44a183630ac61d2c3a6872501fa00940108bb907de1dec4b38351128e0bcc11f87f90ffa20043cf87970f3624ac426886f0ee6120420d43518c4a2fac4af83510b8a1b045bf8bf8986b2c5c4604c338c4230725f5c62512be2fe43608799918e1dc43cc8932977330c44a3877f004a00845dc862104762fac4af4c318c4e1dfa617c2090c46182a613c3d507a6309a616c5d70e4530ae0128023060e2d82614c2090c46175c347860a89c3137c2704c278d4e01ca60bc027004614ca240c0270042167c2db855d08d212023decc170f79303e1f78bba8f7b25ac01180210e5a24543cd87d7181d1e4e03f87930f79309628985be98472334496886698431c8432e4c1f829a161260ecbf912bd2f7e5ef85329837227449088b4969b009c0108b4c98331c642974c178e4a03f40138023004206cc08d87d10fa61e543cb889d116e305c586853312ad305e2cf85ba982b1e5444e85329827167c3b94c11886211d2607c1b302352fae5f58bf8981b1a8c0394c0b8476200e3ce8802981324443fe4c07967a2302602c6d50edd300e5fb875698032f6c19a4bff96b22c4a5fec5a70eed2fee417879f0ff208ea5fcc027004a2cba5e8c6a717a12fde547882697eb2a3c44f4bf38d822fc62e2861697df171430d4bed8b8a1b0430c4beb97a61fea240c48112a52fa62dd8be78ede2f9659e88b297c72f5c3e84be185b6024a5efc89f0b822f763cb88b695932b244954bdb97ae212a5ecc5a70b7e1386270876e97af24844124bd596c61dba5e9c92111852f463548072979f24545e6c8bd0fad2f2e3928b0c97932c943b84bc7962e22ca5e2c6cb0c3d2f0e417892d10912f063cb890e8fb724643ed4bbf874a105a5dec90f122221325ddc6c10ee12ee6313821f128d2ede4268bb58f2e243c3954bb38346102a5d8c3a50ecd2ebe18c839c975b01fc09c87b50fbb246c3ee4bab80fe1ed43c487dd0b4604e25d1cba310452ea63cf892b174f1b043b74ba58e5a2cfc3b94ba38f3e2e864958772973f0f341ce4b9d8686183a5cdc92b0f3e23c43784b9988ba01ca5cbc3ad0ead1ffe3cc87fe972b16c4256858497271ab40394b918f3e24ac3b74b8f8e5e1d5c5c6c90d1717248448f4b898f2a247c3ab4b878abe1d325c2c55f0e952e0e41287950ff608ea58fc02700462c7a5c0caa710452dfe461861916fb1e544674b7b8b461dca5bcc59f0ab12cae595823a96ef16cc2ae4b75954a20ba5b9cae706592dc63cf8b6f92561dc25b6c4af0b0920b63ce882c96d72d9c44e4b698d421c4a5b3c79516cb24343964b63967e1cb25b0c72f121a2d7e490882506612d763cd88a296b711a42ad4b598a5e2d5e46388f911412d561988b5391462d4645e882a969f248444e4b4d8a261b042438771167a219a5a5c3610e992d262f78b4795a220a25a2c6d50ee12d0e3608b418e621dc459fc90b167b24b44954b3b8c2e2ce658b890a966f2ba43974b35921e244447a4b338e420d12598c46d0c2d2cbe2e285ee90731e7c41c4b2d804a008c1984b2b8ffe1e64489872e96531e6c4374b278d2e1d92592c9111261218e48488629647173438d4b2188d2185a58fc51b0a5d2b9e3978ae710492c763f0880b91d6202a58dc30907660cb258cc307043e0cc430d8823162f24b44664b1589a601ca589c44f0bdd2c462e285ec961f146c38d4af189922bc2586c55f0ab12c2e183892b12621e7c3cb8823109220cc1978417021e0d5a584c2b704d52c1e439891910b12c16306860b09aa1a940394b038c1a182c26a845e960309fc3314aff8b8e199c3204afd8b8e19bc54c863f15f7247446cc92d11b12be62e3864695ef132c2c14af5919a2bce49687f895e3132c3b14aef871e15fa576c26f073d2bae2ed872295d3230c573c92112192b961aa861915c720d4570c8f911a52b7e063852c95bb07843074adb87d601fa56cc0c706612b5e1ce8ad5834615fa569c14d0afd2b463cc88c6959f087c1aa4acd8f0e0022565c795113a14b2564c79f11352b1e30786090c4a0832556c00903e22ab2562c58d00e52b0e1e88a9e95830c7c190801c957f197433182b1099601ca55ec7b51577017c3c487a895731ae430c4ab78f06002255ac5dd095e1982559c5dd0bbe0072558c0d7155f0024556c05f0f0624643d34aab8e5e0d54554c90b154f24b44174aa195421eca552c79f1547242c3944aa19232221a54fc69f0d3a01ca54ec3f90ee12a6e33c8a99877a1d5254bc223044a2a56004807f0f0e246c3da4a938f6a01fa548c753151f1e5c4914a8d8e361cac47e892d12152a2e21a84330cb52a260748540950f07ec1a44a8581de1502541c02b017605940a7808100e5) (q (ReplayFast.packedGroup 6 0x2da26abc633014a028c04280830b8e2714372844f1a9a1c3a6aac6b70edd354e468879712621dba6a8cd4517532ea44594d4b93ca167c6a54d4f8dc6196a6a6c6650bd52f765ee87289a971b046a4c76f12561e7c4598d451389351e06a83309a8b144c2dc4b7d843e1c6c30c8b7d11fd350e1f787fd1a830d5469fc931106724444194d3d926234ee48888d09a7307bc1968b47162534de49a8d3596ba14aa699c6910dc931de63b872e9a631b044ec4d2f8b3e34aa696c06500c21672695c72d15b7242c3c4c79f12561ff23c3c0090f0e1e243da8ada9a530e9c1bf4caf995e0d5447f89211061349e1838d258f3e23f438d4d23802e00642f04d2183661cb42dd8bdd97ba243a68fc3e10ee534761d287569a3718844ec821f1a330bcc11e489d913a1e5445a8d17836616ea68ac3630255344e183832e98f3199c63c89d89a230bcc3784d0f874a0cb2686c44f0a55342e35b861697032e041ab4d098d761dba683c5890af934161c7814e98f319bc63c877b13c11e6e3cd89b50ac627744ea84130f3626d42b089c90b8e271467dcb371625321e1d287688f37321c3cd8cfa9a070d843a44cfb93aa171c20989e118d217b2660c5130d721bba3cdc9d50b8e104c6608c8719f6031c3b3853713921e6c4ee8ca30be234065ab8532984b06cc6124cfb93ca33042f189d500ca018c0308cfb139a168c68086af0ed214dc2cb4d018ef6277467fc72d12161e7c4958cfd8d961dba67dc9d513ca330408685e3010a020c032806300c225043cd89dd0ef6276435786bb0ed206cc29b80fb01ea005c00c831d01760a0c25983a10b0a27042cf85bb17ca1dd23cdcb37190e1e6a67ac5c70bd9321e660810d13aa0214032806112821994337866713c22764643877b13ba06cc396890f0f2e22dc3b485370b2e16ec07a859f003202ec679c4b30b0933be1f48b7a990f19944ea866713b2029405180850106321a660c9d5074a33bc4ee8cf30cde27846608cf499f30fa467bc1b3082d33d667789dd074a031c20989bd15ce0cd2679ccef13ba104c4ea85c719e32cdc2f64cef821a01844a087250abe03ec07a833b002e00642f185e10e4533b649b8853882e1e763ce885299b71b943884b67843e26e2434c21f0c31216e3658616882727542e381e110b61e543e888311096233c5b389dd10d2336c4dc81ef137a104c18c8ced0691104e2e381e119b626e40f789bd1382104c676c0c719d7158c4e289b50366313a209c1e10142027c1a4834d060a0e941f1835706aa03f41198121082633960d989b490d32d9c4ee885b0f2a20c467289bd06c226e443489c119d30f8c673c30f159d31465478cb690d3216c3ca883116ce277467289bd06320d8c4da836113721d143a188690fa207842f180a3194627140d98043090e046c28980c713b20d2c1e68c5099cb1d140f080a3013e07bc4dc8259042a0c1c1aa8ce387de2792670c6670d76337e3778cdd8a26271266dc0a3013e095412f82150c4e2ae44ec4a8f951e231266cc5130ddd335e28986f496cf2d9c42d4cd58d961862669c35519a308cc20a4ccf889a17aa666c59f0af9332e0d9811499930f8c1ab4cc7843e186a662c0c70a65330e28e851f155d327e3978aa995520d5a42dc85b193e2772660c3cd138206cc398890f0f2e0f8c4268416993f327c4ea4b6f8f3e1b2c1f78b6e997f0c6c18e801c997b171c33884510bd5216e42d89b903ca07b4461889d13aa171c65185630abe26d44e485eb0ce214cc295851d196932ee08c8cb9905e24b43e74c79814a028c332866718f132de3378754996b25e449e80950196034c5574cb3843e0d62658c77b0ec532be187871a995b171c655c6670bd532a648d8786994f06cc20e4acd8f1211245664ca583622af655e807e991f0a64149841c90b727542e38c8f13b2199c35c88c30bd6328c4ee87291216243c3cf8797119a23d430c86f103760a4c42d4ca3938a113c2af89c890b722744bc893d012a1ca4485890f0f3e1e5c46688f50c2e1bbc21084bd08ee137465187890f0e1ea442d800900be114c066851f0a59328e4bc886108e1324e1838356991f07846478c929943191c32084bb092d323e4ea8c8f0e86277464fc72912161e7c49589e5193b1b2c61d4c9b83560fb420d4c8f8b8e028c04f825504be085439f89dd0e52242c3cf88cd191d32661b0825e9927029405180850106324c3328c86992f03441974c9391861e6e4ea85c70f3617aa552caa51199323e64986188faf06cc2df479b93aa171c4e2844f1392157c4ee872f122a1e6c3eb890b0f3e23342218c93191d32561d3841699271b2c4f24c8f8c2e186423c846d0ac226d46478c9183660462647c979127a025407f8101152d323618483a70659322e58989c49913146c2954c878dca1c3a3d3c7a700bd2ade2cf85a3156d32161de8b8e99070e945c74a919522243a640c72913b931fe06a852c98fb113c2f54ab78afa27323c2c785156d31ee337875298ef31dc48a4c798e26276263bcb5d0a5931d663289dc98e703541974c718b8e31be3378c6d889e31ae2f58c6995222312633c66918cb1d4c631cb67123d318622785eb16ae14aa439c26504d215bc2b68131026a12542478aae8eeb0fa43ba4465923221ca1edc433098e11921ecc3db00da0f6262fc7670eca164c5e84c5d8eae) (ReplayFast.packedGroup 6 0x35b2469c79f121e27743928d2d0ab215541f7874b08d203f4040897d1c22042c1b18365137a26e4183821f06ae20d447c88d30c3a37c46984e1192fa021400c84749a5b34b448789dd00c201942af859c9a5b27846968e111379386e1f18dce9c23243c4ee879f0e4a156407e89e51c0f0fbc6e74d2d9a6634b448789dd0f3e1c942ac808112fa35fc4da810b18b227943928559017e02140328e1107c20fe470389c09c231c942ac80bf01fa27840418081010a019420581b31c0e27041d6830f082e2f0c1ab4e0799be0e8c3918dd18cb216126e7c3071c0e2002435c91110d5243e6e789e513c237444ec8e110e560294051890d121e2484488891f12621d4c3328e198e1e385e35b8c3a9c2b057c2dd4e138b9a1b2c4344e118e4e1df2707cb7506b5381e491883306ad373e4f28dd113b234cc04180810b1227246e7871d0e3e1cb4486890f12162484488892d107623fc498882f08160fbc64e89d50d22381c3b08e0f06ae1dc4183830f0d6e26f44e0865b0af22e7a707cd3312f2025449e87710d6e1b5432d865d0af209841ce89c1061e0e143b98355030e02c43098a970a3a1c6a703c9e507de383a6e7cdd113b22794699879f1c0e157407e83ef01060204031894112fa383c3b0875d08161cb4487890b122224b4498882f193a1dc41ab89d50d6e0c3c6e789c1156604146b64e0f93ca37c45a04e0d90aa20da703cdd11c0e276259dcb3b0e51381e4f28e070d6e37aa705c9310ee138262eb86089c0f11a469987291226243c47c891111a624c4703875d0d4237c45f889d09c0f020c031894112fa021464e89d51b9e177423a4dcf8e46196c32e84af03b6373a59dc5c5167538160858cf3803202fc6794e038412183a700c659074537fe67183569bfb02040308dfb8186053a6fcc3bd065d37de2e2867918f937d635b865c9be725044be8cbf0e4537ae3948de1921e24444988c3a9bbb0f843b84d6d810225f40858c59017e0e726abcb3f0edd34ce69989dd1bba27326a4c3230e4534ce4f28deb139a168c6b68de113a235244ec8df10b8a1dbc498891111a22d9c05280a3010602146ab8d330e252d9e3138b669be3029405186b70e1e1a446f7c6cb13a937b62e286c1164b1c6c3b78b25120135266a489cc9adb37ac4f2877b13b237844e88d6d0f3e1c941f7855508d227342d18de98ee637a44984deb80c201942cd4de9922223445f94de180c201946f0859a9bcf1adc3b84de5863230b25bfcb7f1239378e6318b969bc327346e589dd1bbb27946eac5a31a5537464f28c0f8e52243c4888931181d352636085a31a91372e6e589cd1b9227646e889d51baa1ae44ec89c50a2618946ee89b89bbf0bcc3794ddd93ca168c3b78ddb85e6376649986f31baf23e447b4dd58e4a35b43cf87470eba37544be8085182215526eac97d010a18242ec84750aa92d9e5b386189ba7144c23f4dd18106018c4a0808500ca1a5c2eb865d0cb612c400d8433050218245638319079a1c8c39987649b9f2b041404dcb810a372c04186e29b9b0c743914dcb8d6e27344f28dc91b8e27726e4c6a1014a028c3bd86210e25371e2d18bd496a3228c5a8832e9b8b10fc29547b587c22d0a3d4c07f0f6a246c17887a900bd370e2278dc196d614aa6dfc66719e936f6553889a9b771c5c1aa47b78f6e01fa6dccb3b0e5135b64e6806100ca35b42cb4db791f2234c30b4db58a2636ce0d985c09b63168c68b4d6d8ac227942d18d6c9b5f1adc3874d6d8abe35b44ee4dad97ca16ea6d5cd3f06ad327e1838c9e9b5317046d3c8bd11753696040897d01de03a40854da38cd21d4a66fc019029a33ca3cac6b90cd21d4c48f879511e6337a6d0c6670bd92bee57d86409b3f2e343ad4ce599ca17026cec0fd06ad366e2578ab5073216126ccc6790bd535fe050809f06c615946bf4d97871a19826cac3b30ead364e4868d918f2a247c4004a918e5219945484af38f2a247c3a948fd8e3608ec57988fc970b1c945c24d8f8e5619e45484d8d9a7a18726c5c5c5198d36263fe8d87877a35f26c2c08112fa047405c810a97231d5c0f78929105a0cb23cfcb910b3e021404085b50aee1e7a6c1c6ef125724ac6c0c92d11e11e7e4f089e50106020420587fd12561e7c48e8757074a0ef41d689bd175e27026bfc0ef025535f65dc87569af71d4c6bccbb90edd35de3608bd49aeb16ec3ab8d73971622d25c8cb91010a02042c485b49187230c5884d718d72173430b4d6f97ba35126b6cd2113692c062ef8b0096b703f45ad4d6b860e0cb2685c4691a151e5e45a88b70f2a1e5c412886b0662121c6afc0c71abd35a6074834a9acf0da4077836c9acb1e7c46688689abf10fc2a04d5b9a461c8a6acc1ef1621352e21c847490df21bc4174b919a5a27242cf806500c227942cb85750aee352c4ec8b911ab12e862b189b497232e8405180a50d221c3c35b8d5b1722357a6b1c3ef0eed358632a83a29abf22cc460890b0e52277439286270c4227144dc89d1089e17142dd85ef036607bc4da89bd1abb158c61c4ba19ab61a4404180630ec21bec3bd865f0cb627740ee87210e520a04485839d0f3e0f845d04d5b8d2202940518d570d6e1c4c3bd8bd513b935664ea89e516d233f26abc0a501461c443ae870c96d30294051892b0f3e2304485872913ba1dec6ab89d10c42))) (q (q (ReplayFast.packedGroup 6 0x63a0b1c85502c5210642a88408fb321543ec44ed917a13b23f5c8bd0fd51ee645e87b890ff22f445644c391f2130a3f3c8f90fcd072e47c81ca8e37241c38d4857920a1c6a40bc9010e352056481871a8a4b225c292481391261492408c8910a491fc644c85248fdf225429244ed910a13b2261c88109851fb643f84c28fd7220c261442f90ae10ba165c81505951fa640b82ca853f204c14f47e790220a7a0e5c7ef03951f963f681ca8fc71fc40e547bb8fd6072a0c7c7e9031d058e3f381628f731f940b147b18fc6058a03fc7bb00fd1eb63dc807e80bf1ec402f47ab8f56017a3c8c7ad00bd00263c880088f1f1e3c004478d8f1a00223c5c78b001130d62e28c34952f00dc54b4d5b8186356a753c0251d4d38e62e28e38984f1a846134bc58b9a2f125cfc319173d040e01a810285eb026c17a40db8046036a06ec02301b907ce01281f283ef00940fb41f5804a07d2238c03908e11156013845488a7009c22940478042011a022c0210089145604e85148093008402440d980460362736c2a31cd9101e39284069d47028c7514c118082304262ac02f18a9314e0178c5298b300f462c4519814a146223ac04108e9118e0178462809f00ec0274517814a145a079c02b01e503de01580f681eb00ac07a40f9805603e217fc0a305fd0c0e0518302836f02840db404b8076012a026c03b00992c261458b08821700f4085422d807e08b222fc02f08bd03ee01580fa8603028c18041b5814206d2115c03f045508be01f822e845300fc1144461805e1182233c02f08cd084e0168212841f00b41074211805a0842106c02d041939be0158e6e9a97131c6a543db805e0f6a754c6250e993a9e2e285cf0ba21e0e00481f50f0624643f94ea58e2e0c440f985ec9d470a841804ea182ea167474fc07107bd3a762d18ba49d372fcc5264b2392561dc247fc92111fe2c8a27ac70b09ea1c4a74ccbe50b7d237e47c88de9b3f367c3964e978ca2160a413c911104d236e49088da9d2b06741ce4e9381920452748c6930d2a01ca747ca9f0ec93a3613b839a8f671ecc03f4e8b854e0a0a1e2c3c50ead3a2616482c706a93a1e2008e858b521dca3d7c05f11621eba741c7150bd53a06334875491ef23dc47c88b89cff31043774e7d81fa0d6273dc6c114a1397672e85549cf317145264ca999520022610cc21073539de15d82b906a939d61d28e73818e0cba738c667149d39be05d816501f139b60e782129cd7075c0ea839a923f248448f87549cd30a8c1cd4e67873e0c7c1414e658446174430c4e638b4633f2550c515154201fa730c27f0735397e2cf8bd49cbb167c3b74e5b86320e6a72cc1e10659395e392874c9cab19a45274e538b3e1552728c1a50b7d393e31287489b031bbc466cd8111993936255843c9c9717345274e498de21d545c588f2957f0e8c1cd8167157d30363528c0c90bf246442f48d19222234430c4e47861e0fe41bf4e4580de01b43574e438b121d9c586c57f0afa0ac40b38af100e5101e0cf81a316191016203808d0809385649188b71c2a1d5a6c1cd831539390630e8bc99792234271fc5930b2201ca71ec06f00e20f5a71dc5130d7219a43774e398e562ce430d4e3786920d140b880f49c6b0eb45184b03960638ce017860c98c317146304e31861e0f8c1aa4e2f8c4e340a716c8ff0e35389e2af8e269c5711dc2dc4e29889e28f2572c21f0b9a2b925f0c1fd0c152c3e01f8be09147228c58788bd1209389e62f8e25805600bc2a04d0d8a363432711c1ef089e2d5a710c6210c21387e19283669c3b157c29f4d9983de36646ac4e11833e1572702c019003635226dbc1670b051ece48c87b29b332d1c1964d4b886612ca61ac617186a17aa698c02b02e22f42613c961184e2872696c02b005e150a461c92111853386184832c96af14ac5ab85ee997f2b8c1aa4bbb83c22c425b4c1b30b7622ee45d88bd126a1ff2560cc7b13a92ace3328752921f0bcc37a48c78b8a3662462c617119a24b44788dde913f25044be8cbe906f244444f482f92222312412c90f13ba20dc2b18725105e1c8c4be879f104a15740408c58905f1e7c48789dd1a66209441b8ac10f3e34cc696890f13ba1c94412855d0e42170c07e8837138a158c4da8589139225044be8ab30bae02e44e88ca319c620bc58981e1118e26f418380d506ae36f429948c78f3e243c4ee8725104a157407e88370ac626d4696834b06920e941e68361138226e40d98417061e2f0c659482f9182231c49688f9105e2284295871906ad2b06392855d0ac602044be808500ca3812412c97d010a352c234890f13ba34b469987250f3e020c4a0897d010a1c8c5dd85851bfa0e645608319086226f44128663156a1a44371482593ca243c4ee88370ac626d46998d2d0b12272406a87250e460c144e289d50d9620945b48c3a904b279436585cd13b2144c30b88cf119a2484496882511e20cc43778ce103c2199430789d0977725f4042843708e9234e49887d392221f4a41bc9e50f3e34cc48789dd1a5a1c942aa84690ab21624050809f010602040318061128225f4032840b07de234c3b0877b13b220dc69887230b862eec3608d6d9b6e24ca698c0c118b204ac07c831906362a0c00e84370b0920de4ec89e501fa34c41ab883710aa24dc5dd4d31860e0c3c4de89c106c6) (ReplayFast.packedGroup 6 0x315c798496d9d6a24c449b88271a762f043ce872d074e0fa44b689dd141e315c538841519c208cc66a4f5d8a1a16e27adc1e10c213d663068609055e08327aac3af1e3b07ac196476b8ed629845128a11150223162d18f268ed7157c39287470c4238943b5859f0aaa11a478e89e5142629ec5248c570a2629d42e686b911893c762d189cd14ba1b0462b8a5b0b9a376e30b8dcb95c224cc54e4c578d2e315c71f87628ed7157c39287470c421dac51389ff1442285c75a86c10a26376a3cbc5230a4204cc54a476b8612157c39287470c4238943b589e5142629ec52485131b9638fc2dc8c57116e22e453a8d3b1bae173435c86190de608cc11a87969b97157c39287470a7a18043b1476b8612157c39287470c42389475a8931125e24d441388811b4e1dac6e58e3f0512315c2dc8f1d14ba144c51e4f1d8612209c5968d3b0c42149c78985b90b763d5429185211eae335401b83a7036606c41978ce101b606ec78e4f5794de144c5204c578d5a175c3b282ad054a183c32e866108b613ec62b4f55902e15b42b78b250b9e12dc26d8131093211943d3476b8abe1c943a38e1d0a7a031c300832f074a1daa7a9cc1b0a553d466d385b89e9f287c35b8f498bae1a5c32d87630eca2bc47a44f4d907a22ac439837c9e97175c34b87630eca18242698f4982ea165a7a3c79d126d3d160d988b70b753d0e2848abc9e8324c44198ce69e7f18843054f3d85e6105279dc931125e24dc413883b0f3a3ce6197837f19ee105c0ab80ab02f63cde09c80db1e6b1f0c3ef4f3387f20d5a592c5cd0d962c92798ca1f1e5f1b2c6e34f2d94920bcc66b4f2b8b9a282a794c72b14bd13c627885169e4f0c2475a8931126e209c419879d07d20e9c6698ce09e4b17345324f238d962992790c3fd07f62af278fcae712f93c763c687c49e3724c418788169e3304d45574f178f861eaa78ac51309093c4e04e80990b7d3c4618388829e1f273400a801100262252786c95b132e272c5038a5f03de1cb477a890c9e170e9c48dc2f312353c2622a800910b93c1e2e28d249df70c242e28efa9e0b0c244414efd9dfa24c2781c67312213b9e2dc8ee711653c063e587b69dff220c4974efd8b8a205a77dc71b1df320b44be4ef78012219277ac309169e2f5c441833119c217242e580d7019e0ebc3c287a71de711442954ef189321e2c43b4eef8e5224342e2888297470fa45d1897c9ddb1f745494eeb921a24545a788811106369c296856f0ada17242e585b90156136c54a4ee98e5a242c773cb3d1d6925f61d3897c9dcb0c3c1aa4ee384e2197a770c5410862156a76fcec90872156a76ec3e3075a105276dc27f157d3b66288850b15793b5e0ce81509dab021404085b49da73034039845d0c1d3b4616c82dd03bd3b3e13f8e910cb93b36748865a9d9713f427c843c9d93010401e855a9d8f27dc71d89ec9d8b13cc28c4cd58b9a335275ecebd1d8729d43378a6c9d831ae431f4ebf833a053a75eca751d6e29b275dc5c50cde17aa75cc8bd114e3ade2e385ea97ef2fdc537866f14cd38ce0168e329d6b0fe43b94eb393fa284c5248513008612126c5ca6d1b16284a758c5010b6a3abe04686e29d5b177c755c31b0e453a9637d87010cb53a8e2ee87229cdb0c6c39181d3068938b61a3834d0636083a027c09f009d2fde334867914c926c62ee85df003926b62a081730a7926a6150865c933b10cc22b899c934b2fdc3aa49a1805a00ac1a6499d8cb624b435a49998cba26563078921839e24824c8c5d70cba182c0ed8920931b07bc58d498986920d1c156820e930b05f43d9498188c214f24bec30912f707bc196497187c6105249cc4af087924b632d82a70cc52486151820c92370c3c1f1821f06aa24665e18414922307b458849098b7a23de47b86f4920f0c1c7524905904a32c200ec969003924064ac890091f325c447c48eb92da23aa471c97511c522f64b288bc9163255445848ad929a22b2454c9451151229e4b088a69133252444c489792a2225a44ac95d1129224e4a08892912324fc448403b805200ea018c93b0061211e00f8846920700b47364093859a3a8a027c029009d012e014804a809b00a40264047812e011a022c0970089012604b8048808f00cc023404580660112024c0330091005600a80928027004c04940118022024a00ec9a5003924064ca801c91f326b400e48eb93520072471c9b1003922f64d0801c9163264400e48ad93120072454c9810039229e4ce801c9133261400e4897931a007244ac9990039224e4be801c912325ec00e408981120072043c08700390106020801c807f00fc00e403b80760072018c0310039211e49c801c8117022c00e403d807a007202fc84700bd00264238008901f211c407407f916201fa3c7c8b10f1d2236458888c90f722c443d47ad91d61eb23c8c8eb0f211e36475878c90f323ac43c481f91d6207a3f7c9090fdd1e2e484878a8fef24243fb47cb92121f2a3e1c9090f851e9648487a49027246c40948859236238a43ac91b10e9201e48d88068feb246c3fa47c192361f02408c9191021201648c88048f8f24643e348179222205a441c9211c591fb649087ec885f248421747e592421f92440c921115120ee490883a859724b416547bb925a1eea42ac92d114d0a7e42a829e8fc721543f1418f90aa)) (q (ReplayFast.packedGroup 6 0x352a1bac5890ece1d8c158836f00c20f5a1b9cef506fd0bbe2c487670ec60ac46968e4305de05c40398af10b0602ec75f42ef85621624696854309aa118403984331b6d06fe3b581bf144e28644ff894b130e26ec5128a1b05de288c1b98a1d0e52286450d851b0b4624344858881167a15bc2b687730ede0dd435b88831e9218ec50f43738a36168c394890d1216220459e856f0ee604cc1fd83751dd50bbe50c8a1b0a36168c1778a1d06f20c3c1b943799436168c67e8f4f0edd0dce4988935106e205c6d3852b0b8610fc1bc86090d420dca1bcc62106e7285c6a28a2085df168c4dd898712963bc475a8317062a146c498892f126624d441b88811b4e14ac2b7856d0b721124228844f06f204c41b984db0f0a221c3d3851503da19f417787e69de3168c4c3894b1d6a146c498892f126a20dc40b88811b4e14ac2e485cb0b8e15bc2b685b908a204d426d8ef09e1717346924ef5908224da0dfc3090ed606fc4b989af13c6284c5408a5714c6146c7858a7f0e5a24344898915169e2f5c44088831bae369c296852b1eaa170c06b80cf084e3c342d085a51dea29b4646843f13c626bc4b981e103c6183c3c2878b0cca1a5c35087a70f6e29d453d84bd0d7e1bba77ac1ef1de93c36213856d0b7212e426d87a708ca1e142ea84989e17295c28d8a1306123bec53682e513fa03547b042e58e4a158c3a386211e1629ea0dfc3090ed63de41728ee90b4616a42d38a4b12b6265c4e58a611e1a2964396890d12162d3c5eb8b3d1f021edc7c188830a5614b421380cf0f1606fc6464f5586123d527c1ca4b132e256c28e851f0f16078c6464f0d8e5a24345eb8bd30e4e0c240f78f0d1ec70cc4294c7150a5217ba172c2e514aa298453e85a31d6a1c942d1851b126224dc41b879d18fe27ec2b18ba314d61d1c31083e9074e10541798a7885cb0c241728eb50b4616a42d38a4b132e272c52f8f6314b23e045498f8713e203547c18f6198fe22944168f609f0716a42d1851d0a3e3e0a7c3c7250ac61d1c3108a5d1f0b1b0454e4f83932e256c65481e30fba272c18480d50662208c415883916ba2f3451e8533189e112c0d78abb02720ebc7234f8187f61dc435b86d31e92296a7bfc1e303d6330a7b1c7250b46167c1848f7f13e2158c7b185589eff07bc06a833110562d747148532968f2d1c1984b5581aa2d5463f42e5925e2204498830906de3dfc529896b134e276c52f851b0b46205c2b7856d0b8604c409a813309122e8c534829f14e23d2434b87650ec619840ba82a505b2165c14084d3039e183a14fc42d125e220449b88730baa123c249863719521e143d38a93075e07ac172829e9eff24cc6eb89311e4e168c5258f7f14b23e043108a5d147a1b046efc5131bbd3e064e5899712b61c94413883706121d1c2b189f1147a0354198832f03c607ac1d88c7f0a663df422587a69eff24c4413897c9efb147428f87849ef735144fb4f79940e281428d85a31306251c18483e9074e1dcc498892f126e20cc40b883b11021e741bf837d0ada33dc09a8133039210b465487c902060d5a7bbc59f01fa2f2a4aec6cb0ee11dae4ae876b13fe286c2d183e91e833d043b94f1f8a461e2a462c3f919cd204650b851314411dae4ae876b1022231478f8a591eeb168c7744f738d123dbe02f88e8918b3dbc4628a589ee324c449b882710661e741f483a7082a33841198ee49edf2e8c184859f0b46297c5e58f6381fa2e061f48b8112f92046408830912ba1dac2938a09140e168c1f483a70ee624c44978937104e20cc41d879d06fe0df467b8131026a3d8a7b6c72b141d3d8e1d38309082a338419782931cee07a406d8ef984da202c3e2481192ba1dac4088a09140e168c7978a0f0e4a157c2e383090d961dbc49888331a76185c234855b01fa3cca408c95d0ed60c244088f270b3e168c52c8a5f0b8e07bc2af87250aaa11a44b688cf10b5389e2af87250e8d2046184852719fe168c52c895b1396171c0f7872b121a2f4c5eb88830bda17bc1968331015e19c43398425076220443d349cd83de25b24aec76b14da284c5318a2712ba167c4be8829105a2b8448b872b14fe157c392855508d2362a4aeca2706122a0450989e5135e25cc536836f12ba29fc4e6897d074e20a4411882b15a22b846d38a490abe1c943a381ef0b8a36643168d250bde199426086e71c4e148c290876302ea0f5c1448e2b0d12186c47082190f0927364e68a489abf1ae468849cd8abe278c4d78973139a3be446549cd83de0c242e3896d119e22d42f685ef087e15040638331104621546928e2b0c2e186c3678635043215c4366879692db2f4c5eb85ef1abe0cc24aeca6d1e3e284a3b5c96d0ed63d8c2d18a6114be25744e68c5714b63dae396890b167a3da63658a9c9ec725b43b5897514fe25cc4d789e313ca284c5408a63144e315c2d085a514ea1cac4868f6312253d9e2e98f658a42220a7b1cae10612173444185230a423d1430c86cf0f6e1e2c13481e303953d1610e8219152925b63b5896d12ea29fc4f28a8114c6289c62b830914ea1734395890d1106148c2908f449ec30e9c1974f4594fe284c39589151b4e24345eb8bc1061226bc4b98527074e32347a2832f03c61e143df80db1ebf06c42dd4f318ac214f24b6c76b12da3ba453e496d92da25344de8a231436) (ReplayFast.packedGroup 6 0x1e2c22287a683ab07541404fb794220c242b48fb714fa0fa41d38fbf12fa29ac39285630e8e188448d8a789f7f2f5c7dec7250ac63eee418892f06ae1dcc7dcc0fd16f11fee3fd82389f6f277c4d58fb18e5a24345eb83e91f473e8c64643af86ea06fc1d7830907c63ec44fe8fb5874e3e327d8c3e314263ec453f830905ca29b44be8fb390462a9c5674fb193c626bc4b983090ad21cb44868917169e2f5c41d879d1dda3d541d38c8d065e078c0678fad07c61fb47d7c13906fd3eb63ef87e10f1611143c84fab97a63ea62e28b129f4f113c295871516253e9615e82c704713e76396890d169e3e727d1c72d12162cf43b985a70b521dc44868bd71dda20ec5a781e3004a0c247c88fa30a3a14ac213c42711053e8e3c6878b0fc21edc09c82c307093e7e3d987a708a214ca7cec7b30f6e1e9c222878b1f23147c0678c76888b1474222852a89172f0441e43af86120fa41d38f8d0ad2122c1d78f710ee23e442d385a91f3e338441689171f393e7e2b4848b075e3e442d485a707d23dc43b88309074e3e346698f9d8e5a3e6e18489a713b63e6c4118aa710720d5c78080b106fd3e6e1848eed065e033c7cd4cd39216245c553879d19a53e6e4d389db1e023e6c4184f0186ae3a2478081029f3720ec1bf8bad06f93e4e286847e9f2315a47b88eb489c313842dc4f719262209c7aa8eed06122cb449b879d125e20ec5e083e9074e1fb420a837f06fa338419782e7037a033c3948139134e202e3ef87e10f16202c7c7826c875f0c242b489b71306283c1f483a7075e1cb43b88773121a16a42d38bd710763bb4197837f06fa033c5d6448b89163e447b8836f1f3a3e4c2cf876d1f363e543328309074e36627cdc36f1f3a1adc18487650ec60e9471e858f19c20f5c4118bd7055620e4425837f025a3e6c35b8cf7082a0bcc7cf4f9b8e1e145c27785849f27122c7b88f9312623ad27b8cf7103de0dbc75a859f1f3a16a47ca8f9a9f3b0184031882507ae1d9a7cacf991f2a1ab45628b0c9f2b3e64586858f17a23e527cdc36f0eca1d8c71e858f07ae1d9415587630b1e20941d2876d0b3e07bc35b836f1f462f5c4258cf7082a3e6c1798f9d1f3d3e8e3b282ab0ec6163c41283a503d6078c0f786b7061215a41b78eed065e033c06a8f9b1f3a3e7c17986bb0d921054425883b06fe0df47d0c139163a09b27cfc0691f1227da7cec6210e153e6e0348f8913e53e664b086970d42259435d89689f2b2a7c53386bb14c93e467c88f9515393e5e22785329f2b24c47c9c82719193e4654e848b1f22169c2d483e91262209c77681ef0ad23e4c49b879d074e105c20a809905e618ec4cd86a113453e4e49888271dda24bc41d81eb03c60c242b48765074a0cbc1bf837d019e04e43f0880b126e1e744988d3b082a0b9c1198cd504d93e462458f710edd3e3e28e85d3102d122e4dc8949103e167c5868ac50b1e1634184836f09161adc3b683a71f12279c7c6c0d519ee3e2e5ed832e9f131c942b185590aaa041c082814f0b0a13dc21b84b31d923e0e54f8f818bbe09d432e448b9372252440f859f161a2b1414485a91306251c4db856907d2122c3b8481f87d21dcc1d7c9370f3a24bc41d8931104e0e9c1f48983128e26dc2b48ce10fda0ebc24547ed874e06ac20b43af875e0c2414683e906f9122e49888271dda24dc3ce892f10760c241f483a70c7610541bf837d19c20cbc03e80ab037a04e43ef87e10fee1e2c40f879103ea112417a848b0cf614443f64eed86120ec43f3c0d7065d18ee49b879d125e20ec498882706120fa41d3837f06fa0cbc20a80ab02720adc7764375837e0dd431d87e715013de600a8011007d3d86197815906fd3d3e32084bb0c8d1f9e53e8a110ad21f9a7a4c7dd100e09b41c180ab02713cee2eb869b0c1d2e0602184868fcf277c4d583e909e21dc43b984eb0b52390a31dc36f0fce25d44f28a1314ae29fc2c487670ec62c341d282b11e6e29b434b863b07ad1f9e5c087e714a53ce633d85110ddd1f9e5028993138e1f9c2d485a71c871cac486891717ae20ec3ce815786120fa41d3815697032e042c487670ec60ac41d28d2d06de3bac75a859f1c8615fc2be8065010a27745418f370a86274434b8d4a9e6f07bc5738ce09e1b07bc2f94eeb8ad213c25c0ca0f16c6162469689b9161a167c75a4375837e15a41ba8a5514222a04775859f1c4e2f2c07e84f1170229ac3108ef19f0a29e25c0c30917013bae2788eb49b6f1b0453c44f1926e1e74497883b1262209c18483e9074e3ce21bac36f06ea27941778a5686eb0c242b483751392256450289c713261f9c2cf85a90b4e2c342c68ac51b6e293435683e9074e3bac2788771109a212c413883b065e0dfc1be80ab02b22eb61618bac9dd70e9c1848931125e24dc413883b0f3a055e197837f082a33dc20b80ab02ae0b9c06d87c30f6d36de4e489590fce167c5868ac50b1e16346db884d11ea24c42788665153e2f445278a510d763442278c7250eca0e9415583e9082a33dc3b882f313de1adc52885630e1e13c42aa4b0d8ece2c343b14db783de25644e4882f104e33841d287650ece19942c78a9f19ea293a3f3c3090ad20fa41d38f3b0ee51dae0558f3686eb0dbc1ba82ef8b121d9c3b182b11a5a390c17786970d5601cc31dc16702e2160c2a1837989f2)))) (q (q (q (ReplayFast.packedGroup 6 0x269c29389370f3a24bc41d89311a76209c1848f5507d20e9c3f6815706fe0df420a8ce1065e01f4098813503c608cc06d8cd51df140b653885c714d140ae49b879d20530fa4813c3a719ed40965b182e4a0470b94775c5271dd5143e287866b0ddd40862ef8722a03f04c42b742e585ca3ad280ec6cb14e540560ce85829f67059405d80f285cb0b94184836f0b3e168c80a8a0f14fa297c2c4857f025a0fa47d9901b86120e9c67b837f202f20ec4254fb38b46297c2cf89f90ac23ecc80b5019843e08f278ac03900663c544c750178b1234b429e853f0afe15f406381650176053c21984c7065e023c04083a509662a7c3b4501585ca168c80a9003140d405680a9003142140562cf85890afe04b4396890d1076404e1d38e46975b0c24197837f06fa033c0c38bac85cb0b9475a8fb18b46265c4e58a0714963ec452f4fa38d2e1da2721c43709ee11d2172ceb5061216a42d382e5136e251c4c18a0f140a1cb41fc8a9d1f2224344858b4f17ae2a9c7808ee51d12035463f8a93066206ec7e242e58b4e16a472182e52006294a7cdc72b12162a9c67342e585ca169c2d485691f460fe454e83a71f353e8e184872b12162a9c1f48fa3202300d401b835c9f471cac4868bd71f45403e34b860e9c8740344e389931c86294a64bc3090762325a806c3e91f6b0c247da500984c21972172c09d0132276c5ee85c0837f0b9451389ff037e24c441988c493230ff41fd8a92837f0b940df8a27201226444f4900b972e24a43ce8fe69e670c3c7994fe787d23fb24c8c3f91d6a2a744c88b8b1fcd40261729005a00a289a803c37d07020c5c09c5005944627fc801c30f07f22aae10f8aaaa00318f467749918eae1d4c1da83b7132118f631e892e9fff131428b4fef9fce27a47f6c3ad19ed3f9e3928563061e3eea7e5c9bd0022005400988ac93231c942d385a90cca26ec4c3894b0d6e1b5c5498abb0d0619fc33a8a1d1442287c31085d713221c8a7c3c1ed0d0a2c424c6c90d0c7b2e2c5cb44819f4e113c34181e5198614aa172c1bf0902284c6ca8fcb14ae249c6d38923178221ac413898d14da1cac53f82e51a2e18f2759cd1713f90b96509859f05ca1c942af8e270aaa18842348eb2890312040df8f87140e0fa47fe4f87890206fc1f48ffd1fce1cac52f8ffb1ffa272c4cb8f61131a29647c389f11fda3fba7c3cffd1b2a247459e8f869ffb168c7f74ff797721dca4bbc49910fa017c4bb8008890312042b481bf07c63fdc7fdc82d125236527fcc183016204e27fbcf6106120ecc1978d9512462474494883310721e741bf8cf70156036c3df87db06ae060c09c4eb39d6629ea7facae7065d3fce00988989fe3004c4754f6186120ecc7b04fbd86120ecc7de8f61878a248c48e882710723d827decfbd1fdf1dcc7f2892e9f7b264c4e38569061236547f68b8b1f7a27ba7f6c5a70b520c241d98d95124624744138839167a0cbc1bf837d0ee23fae0648bac9e2f3c5c06d4fe98e563f9e4868fe5971636527f1c9271b4e16ea7f0c5d70c1d3f7e00180da9fbb1b2c5384fdb8a1216fa7ecc50915251ef601180210f7a045a7ebc48713853f564158bcd022d3f4e6708f551fa3078c5574fcf88b614f27e6c7e1027112060df848114263f2e6ca89231782209c18483b30e5a0cbc4c68a7f01aa29b431ec2e513f912060df83e9090107261848923123a209c40b883906fe0df40e4863d04da01640f58139019e0cca270c3091246247441388391e820dfa240c3090766365448e8839167a0df43b88773058613842404fc98c7a09b2270cd95123a2cf43b985a70b521dc41d9830910720df4161837f124e369c4918827106e2e2c2b48c171a7213844db89830f5a2a4c3f0813901ae0ccc29681bd1f893db606b833289c320dc69c87730b521dc41618827061233847768f55065e078c06a8fbd09c112062d48d9512462f042408f6c9e830c24776832f019e04e269cc51f019e14b2240cd95124620dc60b89271b4e247459e8bc1104e0c241d9872d19c23bb47aa832f134e276c0f180cf090120462e28d3889c326cc4bf8481888a0dd62d384e0837f0dbc0df8375144e26f4512848105de2862240ca2513fe120451183e910223d027c4c3170f0920464de894d0b3e2c342c78ac51f1227a40d98fc9109220445b84fc9937a253420d841705e60e945108bd10ec9204635b8fc90eca0e94155841710a2369c2e085050e1e20427e4c69f0d52287c35d8a209f1326f44a68b0d158a163c2c6872506de158c7c485590d6e0c3c54e80fd1b553eae069811a9f4b1b045104f958ece1d943568ac4890328944dd8987129627fc1b783e91f2a1ca448689131216245c5a787ff167a1e743b8877309d616a424081e503da1b5c0664acd88d211fa066c7b315263f1463b852b08a211243d380cd195112065a78bd31376261c4a58fa50f662a4c3d08fab090227a40d9841707560ea47cf80cb0a522b32240c10d008e12027dbcfc51b813e564de894d13fe1cb44858917167a1e743b887730d6e167c7ca87650ec60e9471e8ac5082a0a9415582f314421c3c28b84ef0d96197c50f4acd875e34942f7831515990ebe2e585c919510dd618481bf06ea0ebc5408fb713f60fa47da4fc798fe3f1628e851f19513f0e4158b5d10522b447d34fc18bae182a222c7b30f6e) (ReplayFast.packedGroup 6 0x2154491883705ce103c22284e109b6146c2b64c499ca23fa453f8527189a2c6c1d98309065e031c5248a130a82365421f8923125221ac3ce8971046e121c2db8c489ca3284c5248f551ca13dfe7f18d949ca30ecc50989e3135e25cc6ca8947124e24a428685091b4e1e747af85bb12e2334e55d81ab05ce2a4a47bc07d037e2a046698a130ef629ec17983a71f7e0e9c184832f018e23dc2cf877b14f6394452b8c7313fa3dfc42688331f7b1c942b1855901fa33227bfca131e170bcc4b84e518b3e284c17987250abe15544b8854108d2213421f886b1ba6292247bca130ef629ec17983a711ee29b47df897c994f1e943d548f794261dec53d82f3074e3efc50983a719c20784184832f018e23dc52b8c7313fa1dec53d82f3194e29d434b85d70c161cfc3a08971009e2924428812b0a26369c7284ca794263bb41d3830919c2329c1798f0b1f79329e50982f3074e278c4d789731efe14442dc8ca712e13f4e0d980da91ef284c3bd8a7b05e60e9c47b8fbf97ae212c4b848f78a4e284c3bd8a7b05e60e9c4f189af12e60c2419780c71c3a162453188f703623d7c20e8ca78f3a22fa47bcf5505e60e9c65388f7116621242dc85bb082a142c28881ab07ca2af247bc30910aa15b4692856f085a04d47e98511097623dc2dc4ca7874e33840f18309065e0bcc29185211fa61e3428887c50b72036c45f879d194d3ef642489709f0716e40c085c09ec3144426086ee9e83174c3c54cd380fa284c53f8309074e1cac4868bd7191a0f8c6694d2d8152040a56cc1e115b113c62b0853e82af162429f407d8612055c1d9807d136e260c2788a051b2a248c48e882710722cf41f48ffd06fe0df43b98b450ee2061c1618a930fba3d020e4cb8b106101f60ab83b300fa0c2427883e91ffa34b46ca8923123a24a44198839167a1e741bf8773168a1dc40c390110392026c4b84d2d9ffa3ef452541c98612247441c837d05860dfc49188271a5a01fc3d68a93101a1f840e4851f1f8a04e40f18f6c8ed7117c30744f182ae0ecc184852709e2168c2d483e91f063d846ca8923123a209c41c832f0ed60dfa7c1cd951e9324a43ce8fec9e4f1b542368d6d180913c629383e91ffa13c43b94eeb97ae3eea76ccb8b1f7534b6011802506652e8e04d86f2928f36546b985b8903f027476c463b8d0a1e9a0abc07d0612055c50889b713060fa41d3863b140a207c2cf85a30b4e1c947da89e70ac6156407e8fbb06ae2f5c41d8e0d1dda2eb449b8770903f0e9c1f48983128e26dc1848773126224bc41d888106fa098440f8a070a36205c2b688730b86122450586610d2e1714504480b824e04a40b581b48c7701f40ab8a1106de18ec2cf85a3140e16242af8bcb0afe14fc0cc80bf1f6603b40a7463b8a4e055c1f48983128e1dcc498892f126e209c3ce90291dd6281c18483a707d220ec1bf813502620df46a18ce1065e0afc0e0828d1f05055e03e8309037e055c40589ab13be29541f483a71f6a27ec79385a30b52169c7df87250ac63bb431d8a9d1f7620ec5d64a838ac6395a405c3090ef6202c54183e9074e0bcc20a884d10962124413883b167a0cbc6708f5506fe1dcc3b88b4502b2078c0c385a30d921aec4cb89cb1e922a4a541c30914a229744d1896713ae34b42d1851b07d20e9c4978ba3110620ec4408a670b860df4439856d04c229bc24486970cc1202e2b48a83204a24c4497893710761e74811880aa05f2184238480b904e0c2452889a312ce0fa41d387ed082a0cbc670837f06fa3d5417380ab03c6202c7a050258ad20c248128ba70b520fa41d382f30ee2105436486bb109a212c413883b1eaa0cbc670837f06fa02ac0ac81e31f4140962b4830914a2268c4eb89f707d20e9c3b98771168a1c942b18fbb17ae20ec7768bac95072a0c8158f849fd7144c3794a83a01a29420abc3090a4e055c54189ab12de29842d183e9074e1dcc498892f126e209c41d879d19c20cbc7aa837d06fe40a420a81e3026204d41738f829b3b21544594a838a4e01f40df877b15063674498892f126e209c3ce8feb20470fa480dc3a71e793fae41d830914ba268c4b383e9074e105c20a832f19c20dfc1be8f5503620b9c05581e31f07036c3df88050f0a3d9c1364d9d837e01f43bd83091a5a0fa41d382f30ee610542cf884d179620cc6ce4d2d99de2972541c1bf00fa40ac3bd83e906121dcc3b88b450b4616a44cb89cb14ba0e9c814901b0d9221343d688270fc2325c19780c90271055e03e85270ad20fa454184f113be26ac29383090ee62d142cf85a90e4a157c5e580fd1a5a27ec1ab8fbb1f7e2a9c41d884902ad34b63b985a9168a1dc44ef89ab0ad20c241d390292036213442588271076325c1978feb06f92a0e1f485690a4e2a0c2788770950701f42b4852706de1adc27885891a5a1dcc2cf855f0afa15fc29f853d098e10cc7d980ed01c62a0c0a78063011e021c7c18d4aa02b167c2bf4fb1874a0cba7b8d0150af901f60df807d0ea21df277cc68f0c110b96307829f9242198203ec07d037e0b945b18a5313b6269c4b58a7d141e24bc4408931104e0c247768ef91f62297c28d88830ada15bc2e18489026a04cc14f8ba314e229a434b86610cb6248430586fb0f013be6172807d16c6283c52985691ee101f61729023204a283c52f902b13b6)) (q (ReplayFast.packedGroup 6 0xcb41dc84e11182232c5e98aa70f3a23cc1ab841b0de605f43638f0089c307bc49f893b003e13846fc8b129acb17242e587849a031c7c1828eea968f07bc1828b471ac901ae4b290ad12b21c8475c806b0e7e2554719844f12c101ae005800d001e22c475c800b001a003c4bd88f912ca42b44ac81b301aa25d43bd801d0e4201ac016844f0a262584680876b11f619947cc86eea17707bc7e1cfc306613ee60348029005a096c12f82cf06013ae6856895900160034007897b11f2259406a81b30ef6007481c89549a031c7c5e68da7022a3ee42df49658e3e25943a3800f001600342b188a9215a25643908e3312c203544aa844f0366340481c801c9a031c7c4b290ad12b21c8471989610e8e003c005800d0ac622a406a897b11f225542278d01060a25d41f78f8d074a1d9433286911d7140e62898bde9acb25541828b5183de35924b2c00f001a002c5a889610c4a2264310801d12f623e4390802d00d642b43b5869712ca1ae42e6866505e6087c83286189acb113c58983310e2a40e25a8c955215a2564227800b001a003c4bd88f9060a2d444b490cb0c4e25d41d288990eca17140f78691165e259446086cb1ac92d464aa90ad12b2113c005800d001e25ec47c83052176171486688a901aa34042f586650eca0e945a88532a19b1c7c864c563217f0d943a550bb8dce178c316497b801e003400588b121a225ec8568959060a019c01580292176258485f8741219e035486450bfa1a21c7c3a583bd215a256485d896112f60c1485f800f001a002c00e90ad12b242ec4b0844f12f618b46fb8365119222a45ae80d52199434e0478474a17742b485d800f215a1c84016806b0ed6199483650d192f642b44ac83050e42003c006806b001600b42b189551152035486789610ed6199483690ad2175433e007800d0016113c29988a1114a2b44416833103de25243138df700394336856853312b125ee4bd8827124642e26fcc5c90b962aba4bdc7211c66258485689590e3e0c14007800d001637e406a89450ac61d341b28899077a25ea6fcc3051bf126964d2832ea197188485f8960a19325140c9c12b024e064c0da50c78d22196a862c21f1131430e6d38db28eb706cc1de85c11ae61d6a860c18d003942ee390802f005a183485d862112d142fe007800d0016189c44c881112a942f62288449155d42ee390802f001e0034035800b005a1dac30686650c4a255466b82f3113142e6007800d00162e5c44b8319216f200445650b59a4a2472859c1b50322065c2bf50b189f2160a857c94d0632225a856c55f1c4942ae23a855c832f065c0da50a98d0a0efc3ad4cf583e233d2853c69b0d3201ca852c0ef068d428e1d2834a9847308c24250a187a60f540394b158eca1d8c1e983d5162930f63b287630c1605d461e509f879e0f4471f807309aa1d8a84ec2ef0b121d9c3b183cf07a21354039509b8a3631fa84cc1450b05247e1de891ea12f248c3aa4d359a6a20aa84ac923105e17aa849c88310612d261838b490659424617a841ca11f0f8c51c508d8e3e0e741d182a507bd422e1838df8a1130e7415283a2a10f248c54d4d99860e0ef46cc5085875a246a59ac6ef166a1caa841c2bf038209aa840cbaf07420b5c745507f8412182a83ecd1120f72f4c4795079905e209c83bc5ed20eb1c5c19650738972114a81ad0350bd52ab60f48aaca0df0f0c835c6850ea941a62e5830b1105063633c85c50d8241bc3b8818d0c2e233c69d8b8b11ea1d5420686f0831b19e4836818ca0cf00e4835418d8d8241bc3b784e720d200e43b89067031a171433c8ba30f26219463584e720e31084238506f8cf22faa834d0690cf241b657988f2a0d72aec82f50698d82171433c86ef08ee31aa833c6c10cf20b1415d8bed20cb23343785063954e34941ab83550b9e03fc0808a9696a70cbc5a9852ca0c30664085505f89ce41760c68a92a0b70d5c1628358a0b30ef4413882f066a0cb406880c90e2e0c2c2f685ef0d061a142218aae973314fc2a0817517312ae62e68ab8a0af004c00a803ca0ab156c27e8c10a0a713fc6084fd7813a025c7eb505191fe2d92827c51b0add413635b8bd4a097031c7fa5049a08a0df2823c0d51fe941160de828d04d93fbe7f7892496e32dc448e47b982621ee2821c0cf0f153f56011802106a22cb47ea894290832104494504196ba215a81fc2b107ad40f62188460a0773bfc3b84dbf83de36fa81ccb530a5d40de6568c071a1140d656888149fdf375c3774ba3813a2e8a5c9c6ab17253db62278cac9e1b1aec3b848f786120ec47b644e188a219ec78641bf89c2289c0df88f707d22e5c4948b8b0f3a3fba31ec3e90c7a1dca819c67f0ea540c61db8756a04b22dc70a8f5d0f4d408e6b98752a023110c65450058cee1d520dfc4e1144e27fc0df8a2511ee1dec51083e905e6285c28990051bb21dc2802c77b14421b045134fe38366106a7dfc30f06ae3c047dec51f015231da7d6c5d1043218627bfc53d1eab10cc728c4c708c131267d9854292e33e943b748f7a00a138603e84e111ed251e6b985bc89c33fec27048558c421dfa270cfe914fe312452b8d95124620cc18483b318e627f4270859f1f7913864b98a131636078c6ca8923106e3bb44f18f55135e0ecc184832f019e3eb4494879d128e3dfc0d58971123a) (ReplayFast.packedGroup 6 0x245c553879d21be0d5420d821505c63a12165c307001e003400582cb11f22de47dcc3bd21d52de68568900859725d45bc895521be42b44ac80d50e4a06cc1838069127e007c8778f8d020203fc1d283b907763ee43b286650e46170c87889690d4225842278f9717be226c45085090a1a349456887a7059617c2878c51321e617027dcc00f001a002c3bd873f0e8600747dc889905e6313c20d8bcd10a12de6005800f001a42b44ac90df060e43c47c683bb077225d43bd801d01aa1c940d990ef01fa040407f90f316f216ea879c307127e24ec00f88b7116622fc41b882710662cf43ce833106aa1b1c20d81bb05d61112878c00b001e0034856895901aa1c940d9810d064a43b43a5874712c20d9c313801d12aa40e62279038a1df42b44ac80d503660c1c08a87cf154e437c1ab50ed8e961d1c3128366a1d70354874c32f104e439e4918800a177035485d4cb9822e32e41ac50e586b22a9c45950e38da21eca870c40106ae062c3b950cd815604da862c40102020d5a017c02f005a188c30850af8b12150a165caa7127e24ec00f8f7d0f6606ec0de83ff1cee3a2416548458f222112749c3f9127e24ec396890b167a2a9c1fe8771168a3efa742c255218938ce34187529c4b108c24b4bfd9a3a0d2a5bec6b90fdb17345be46f587ce1fb21fec3fd1d091b1e3638bfc89c3106c0af841480d3003c006800b09c20074870800f001a002c03488eb1c6624546d38e2512b242bc182890b154e437c1ab80fd06aa24345eb8b4f1d26138400e8721127e24ec017802b0052007c01685c10b7206940c081b30362251409086f51cee0bcc208894906be22b419681bb088a13ac59a81030cca43343e446f5801e00340058e3312162a9c4898dd709c200741828721127e24ec017801f005a1bcc37a8e8909d6199454990cd8c1e2aec33d8960a15f437c007800d001638cc48b879d09c2007417890af0829389671285c103664332870c5131161437e1f78974a1bb24546d389131bae1bcc20785c0a1b71b1c2d3876ea1b307a47e250af801e003400583a9077242ba86bc1ab0b7542e61d687549d73144c2e04e93801e00340058e9301fe251475c8fbd92023bae2b08e249d73003c006800b00d223ac7de8e939d262564182800f001a002c03488eb1c66242c55383571f22253418c83e312a13a4e182800f001a002c719890b154e0d5c48a8bcd1c4a0f8c44b8319115a158445481b31d251386007800d001601a4475830512ea1cb44858aa709c225641f783571d723bac7de90b89dd725d4005800d001e0fbc03488eb1dd61cb275cceb912c213844ac800f001a002c03488eb0e5a242c182851d0b92349285cc9750016003400783ef00d223ac396890b154e2cf4182893f1276007c6548e870ee22d147448a929d73002c006800f1d7223e4390802f005a42e2868c1f107720cb2775c90b154e0c14111835489c3003c006800b00d223ac75c88f90e5a242c59e84e112e93ae6007800d001601a4475872912ea0c1449f893b003e2434485891517822e2c59e8aa71b4e1d5c3a98eeb053a258434183751d7216a486b895120622aec79090d11525435e4ba8bc112162cf448a8da7121a2e2c3a98757053a3bac4b086831d7216a41ba8aa7001e00340058305127e24ec00f8319115a0f1455d8a9321ab0ffc868ce890ee13ae61ba876f0ee624fc49d801f0eda0b2470a8eb90b75433e13e865ca19b15844a250cb87de0d5285cc6a10c1d3e665c58753169e220c2f2852a9dd71c84017800f001a002c016860f0cca1a843a988f89d7305fc55e44e189c21ff2719c00f001a002c0348d018e5223aa5dbc72b16de242a4d0c1ef19e125960d1819d073d1386017802b001e003400585430b12168c44a406b83662edc20b406980d6253418c895109c226844b280691a020fe44ba406980d2019c3bd83dc9a032594270806b129a0c644a890ad12b21c7c007800d00161d243a58e2f0c42158c4aa889912c23404454496580d62534270831912ea2544007800d001600748568959060a24ec00f896512923ee4312896112aa17143608df9889e144c54e8d83126219f44178d3b102e17bc7328daf9efa1fcc0f9496580d6253427089a1063225441d2891a89c301ac4a6831912a242b44ac8721001e0034005836306c222a444c83e309c21d144aa8e3312c2113c4b2801d05e6144c7f18b81165221424b2c4e112aa42b44ac87210e8a38cc4b0844f001e0034005806b129a0d8444c83631152010c3a1831912a20f8c5a344e180d6253418c895107c6003c006800b06c222641b188a9215a2564270874112ca25a4310895512c23406021844f168f171410f8ee5106220d45e987ff10da2b842f5823d090e186433282e30a0a36ba4b2c06b129a003c006800b06c22264179831912a20f8c1b188a9060a087c1aa88350ffe08f402188b089c342b44ac87211c66258438f874700d6253418c895107c6003c006800b06c222641b188a9060a13843bd88f912ea3eec5c590b889c3003c006800b003a0bcc4aa8fe30a26010c227884d10d6121a035c96500d625142b1897b0e8213844aa497b80ce00ac014819289c342b44ac800b001a003c4bd88f912ca1dec00e851300d625142b189750e3e0c14390893f127638cc3a6896106ca22640f782f307de2d1c06780d71a02))) (q (q (ReplayFast.packedGroup 6 0x315e0058c569d9f002c7674edb80163b6a044c00b01113b360058ecc810f002c043403d801600f2045c00b011500fe005803e9d93002c764404180160102748c00b1dbd38fe0058e3e981b002c6064abf80162afa73ac00b1d2138de0058e3698bf002c62f4bd180162f42562c00b15892c160058b04958f002c5634073801601ca54fc00b153d2b0e0058ac2809303540d98b5902363f1c3d180488f3f160c3cf8584984b05d40b4839e867744740058e7506761d9c612911b2242150c01f910d114e1994044803b0e5224345e98b1103c2448c03680f1115a356444c82590e060c02891c00b0e52244c6eb88b1184a19944498bd1153e007466088bc8677002c73a8c25223644842a180410e3e00f40b8833b189603ca886d123223639d461291250aca1cfc890910d0ecd449673a91250ece446c6128893224e18a2886c54302e24432893c6a71a6211842a15125a23630943808628a247446c73a8c250a7a448626a8460a23f2cdc656511ba236447688988eaa23722c461286a1003a1a5c45e86650e52244c6eb8cc0a233132c2595117921a2f4c4a8510d867603ca612c00b0e3e00f4020910d003a444c4758729122a369c612511380161c7c8895115898e12c2889c55f1d914436005871f007a010473a87630ed21dec1d288e311d60fbc625806b1151442e0b3814e9ceb002c04585890e3e021c01e80411ce930962ae8c4b0b3e22a461288b09a0324c45e08d00a1ef0a8c14050df8d521d92856c16902a1428e1838b72a0bb137c82e500f8a36168c5924ffb868e0d2c1b0820e9dd7144c6c14e758b6a1572556c45108922ab2613c58917571da473a85428303060408a41ed83da07945574b5983d20c2c198495581aa25525a8cffb163525562278b5912a90cd61dc81f1066925a62d98558831f04cc1f3818e92c3375c688494980862522114c22905ba43da4aac1ef16a21c5c589494d8f0a01144a4c46b090525060d58abc927f3ee438c8c7e9277171430c42b987e62af2034c57d00cf140432d402f82fe06043b9402d8cca2a62015c2f3077a3922014cb8b1095003e162800e803f070c0dd832c801f0ae420a400d8bae403a005c069128200ac007800d001600b4033894d12aa23ac0148969003e25841a583a5127625240178665184e367c47c493b80ce2534034802b005a0d2c1d2821f1275007e007800d0016007c45841118626147c441401f801e0034005895511d61cb44868bd3022224fc00f844d12a317142f5493f801e0034005895511d62eac08890df0e5a245c3ce8415121a2f4c294c2931621044686f800f001a002c4aa88eb0e5a245c3ce8bab082a0a5c20b890b154e244c4368067129a01a4015802d1276007c22684bf0d06121c47c8235221625241a4895106be0c3c454811106ad007e007800d001625544758bab1276437c39689170f3a105c20a8529003e240249dc00f001a002c4aa88eb0e5a242c553890d1716437c033894d1dca225c3ab910b11f1007e0d882b900d200ac0168067129a0d240148955127e007c55d881b05ea08c4775836c8a53003c006800b12aa23ac86f872d122e1e745d5841712162a9c4868b4f17a624fc49d801f089e14cc295815d0e32147c28e85290f560d540dd878a9757019c4a68069005600b4851497583760d524acc5c109be14524a2c441155d00a6007800d0016255447590df00ce25340158029005a1cb44858917154e1e7488683a5082a105c17182f3034a06cc4a4894506be048412a80fd042a0d6a428c1b30a26105c6d4885092ab25d4033894d00d200ac016834b00160034007911311f20f344a8830f07de0d241b188a906c222641d2893f127642b44ac89550366010c67c884d109621243e9883310762cf408c811b1dca43841bf8b450ee603fc069821b1755444e1f7800f00160034033894d00d200ac016834906c622a41a583a5036644468828416a21f0e9467b510d80ce2534034802b005a0d2a885c069005600b4884c3cd0695441e224852aa20b2e2442551038a3614b278ed0a3082d3ae61dc8f1c9d270ee41968cb3852610524bdc0590776107475c82f485970c1c659406785962514775895900ce440c4ba4067859625144bd810700ce00ac0148123032e1564165894512f6041c014802b024606440ca81a51dd62564034800f001a002c392897511d60fbc749872d112e245c1ce8bbf8f3a2efa7dec5610a8125ee1658945001e0034005897b1f79440e1f782cb220525ee4ba83ef0596440c005800d001e25d41f78067036a0b2c4a28307005600a409180fd06ae20c44198e0d1262245c3b987710b3e34045e982cb128a25ec4ba830700d2003c006800b0e4a0d9439185551132170c23488830d9622f4616896103de14a458c5103928a0c1c49f893b001e0034005856311d61cb47c8890b167a2a9c7438771168a3c02880c80111f1329e6538044a1ff1fdc0fa50fd89ce185a87dcabb0f91334618389231252209c419879d065a33441a950f99b22212a87bc2d50cb9382e4198e0aa1eb0b7c20550f3877a0fbc1838931126e43c641388330f3a0cb41aa823321d543be36b8778a1d70ef420a4fd187d608941aa4e8583d63f423f3c3bb0fcd2ef65de8416992b0f8c64a4b798b9a215a165c00f001a002c16588eb064a04341b58307005200b40d9872d1216) (ReplayFast.packedGroup 6 0xd2c2fc82090e1a26e435b8fad0c2e108465a4c6b974212044ee80830102021463585df0bba224c394890d169e2f5c63c8fcb1902272465189b501aa440c7878ad313820c241d9832e99471c7408290aa9903021463585df190217744498ba10a8602e4645c5dd0e3a42aa640c06522c531e624089dd18d61ca44868b4f0bba177c449806518f246045fec5dd0bbe224c4e889c909022774394890d169e31e45c58721190207845fe4c8189022774394890d17a6170c6454c799742020c0408085018e02ec074857f1392440c7874c6f845e0952635c9d1090227742e189d5082619bc6784ba193ca167c56d8ba097d3175c6f74ba1890232024c0c8890a2924162408bb513b9234e28d8dc08ca719e46354481938a279432989d90a2612044e885d713aa1ae403280850bb212cc4128ab70ede23267a889348ca712044e885d70c42194c3328dc913c21d4c48e8b3d13ca0194042848113a2175c2ec84b313aa20943658ab70edd194e05280a301060214372870c890326042af89c9138a23244ec89810b8612044ea84131626230459e88d90ca6241463789e08ca7275441285c30cca2794365876f0c7e122455b44819192276446989810e7e170c05280a309022fa438744819192276446986271372260439f844f104a170c4bc8095127a1adc37b865313ca1d8c4f08c6d156e1a143b7916b126220dc2b185330902034c4da48d3919227644c085c3014a028c2b189b511a62e843868be98cca1a4463689e09743209435b865313ca2adc0d98be891a723244ec85c3014a028c041808513aa31e463689e10ef6336a464c981138a157c4e488c9137a170c46988c1167a45fc41286650cf227843b483cd13ca3e144e048d39302157c4e489c5194623244de88250e42170c051809f0bd617bc6fb866503c227843b187690e861cfc1e6834904be27944e080c713721b0454e88d319d523262f18981104a170c051809f00c60c944648ba10bbe084c2af8ca3138a27242f585ef1bee19940f789e113721d8c3a1873f04bd2e864ea84131b4123264e289811742019441285e31cba46044e4844f11922d7406a8532a303458c2a14e5d9302157c03083250ac603ea4c0c065104a26044e4853d086a3974230517b95a2249454d4e5d904a26044e4853d086a14fc38e80850bb611d444980b90ab5321e014841693032604412871d0b86021464389d11cba27643bd89e113ca27148bd8c6d0cde27542ef85dd112611d42ad810516d226d28b9c1b31b59397664389d11cba45ca8bfd17122fb1b044f2517b8e3a020c040808500ca167c2aa85590b462adc21c8f0f096615fc2ef80bf1125397664389d1104a020c04080850cca19e433389e113aa1da42ef85dd13ca0e9444986c11cba2fcc5708933153a27043b7859f0b462b4c7874e5d8e3a11a42aa855b0b3e04144da83ef036633b43bb4c878bae27542ec89810e3a02940518083010a321c4ec877b0c4227844f286e50e1a1b2c332875308ea397448e5175829a160a643c5d713aa45d438e917b0e9a279464389b922fa2712643c5db104a028c04f8083010202141b08365045e3f2c4da83ef060e09647c685fd190d45f628985d713aa1ae42ed85d91126029c2e18979012a24f417986f311ea23c469d8b3d10b61864684846b08da16a47a2517b8bae275435c85c30c4a27144dc917985e6144c37988f522ef34ec4344981904a1c743a389810bae18842fa89d513b21d8c8bac9c513c245b671d88f322d32e2c6d14981904a018c032916922da27843b186af0bba45d44c089c8a2eb27448b489d9104a45b44f087630cca45ce4f286c10b8627148b8c513089e1bbc8b7d07b0bd545b64f2916913b206344e8516993a2279438e8747104a170c05280a300ca27148b1853d1392113c8b489e118da199438786b707de2d9e5e48b66a2d7230458b8b66a2d3279438e88250b861d8c6f88665186a17ac23488c11cbb2cf472e51679b4e35128b2c7190a59458e21a8460a2c310d4890515f87fe1b243bb515d8afa3c3a8adc0ef0a7d456634c84590cb613fc21e5157879a396a8aac6670c7d39465458e50a2a728e47098a30a2a305cc62a801901e9405e80b837ca29f09fc330514786920d140b89146a29b0c641a2914b87920f2c03951498636176c1a483450c1618340b884d5228f0ac403951458e3a19728a1c27d07360b7c32e51418e3e0e741d18175054a01ca89fc36106c6012a89ec14502ed44ee827887f90fe24d289cc5b3029215fa89bc55f0a7944d626b817500e53c7e2908f1ea2670c648524aa18b461ca4486890b122a371c6e08881167a369c228844f209e1dcc1ba85b9030a0b245505131879e1d92897c7670ec60f445e8512d953e0f543b3512b8a86181c1a55075905e209c83a85ee999f1a0c667415f9eba16e42dd850902be2af2894c1a10215449e18d831d222544963b88b45005e0af454945f3804e00942f9512382220c443c5511d80be23a434350b1a16215fa43cc49910f21f8288dc9b50026005400888a8a21b0c1c1aa50a78d72287a850c9ff1442246c50a4b1584b21d1412a400b80162c5284ec00b2139427e005909ea0af002c8504fc78016415a5c9c00b17253e5600590a69d1f002c7474c3d801630f25ccc00b17312c360058b0c9ef3002c7ca4edf80163de2769c00b1da5)) (q (ReplayFast.packedGroup 6 0x204042859f0b463c3c359857e98d70a5c14e841c988f12fc2e04b67852a0bd2591c5a71fb5241e1f987728d6712bc44941d583aa26e435986f987de241a359c6b30df224c45e0872b13ba1b044ec877b1be11be60408083010a31bc78786b30d6e07544dc83ef0816104c36086cb043e27644ea8df10d221dec32d865d13ba12bc395889312162a9c8868ee5137a2e7c4e046b383aa26e41f780a50146020c040808513c21acc37c867913b2311c386870f0efa1cfc41287330e8227142e2821f16ce1b5436b8b23126231bc3fe8f0f0b3e15f4635855496470fbc4bc80a1013e025449e88331a76432c1ad861b06220c4c07e846b02521e2c4da81010f6d1be64f081d513720fbc0418081081636644de86f913aa171c3658771125e2e2c46d87550c820e941d682611cb6270255bc6bb156d1be60ea89b907de1be44ec86c1156f2c8c68846f98102020c04289e11b0a3c3c0ea89b91b3226f435983ef082602940518c470e1a1c3c32d877d095e1ccc6f946b393c2178c03180650cca1ad435986f918e9227e17387b28df307544dc86651b3226f41f78c470102020c0428d851e1e178c20980a50146019441286f90e2227142e28c6d13922adc44f84610e461ce429e46f98102020c04286651b0a1be47874da58b3e1c946fe4c478d6e241e3b889310b8a45da37cc6f9120e2ade412841300c20064257857d0cc6160c75f83990dd9241e209889f0ddb1c9439141d5814a028c04f808303aa276455b86b7188e277431387110e1a1dec33289e10dda241a6c2cbeb18dd1bb61f786ed12462a62623c1d513b22adc35b872b12162cf44868bd312f2025449e88250b8a1b5436b86cb13aa271462389e1199e3a1c3d98b8f077e0f043d34c478102020c0428c6f1e1e104c348865b0cba12bc4498c470afd224e04080611126005c13f814e9127020c0318893029a0a02637c5a30ff931ae21b8474956f2adc6f589dc956f0fbc55b877095b31a443b14ab783aa276431383ef0146027c04189310dda241e4de836104be09740fd822e8ddb20cc41388250146027c183910d0dda08544e4825915b23872376c833104e028c04f8307221a085412c825d03c20d946a389b483ab07543608deb0e4a27720eac1d5181e27720eac6e70bc6104c05180a1013e020c0318085104a31bc4e486ed136a0d942b1812b230230e43bf89c50dc61b042e291710cca199c4ea865d0ed20d0c1e681d504a91bb62f18c6f1392020c040808503661bb42cf85a31e1e241c45b8ab6920f0434412808110d62714289844f08fe11a42ae8c6b02151bb60d9823107de025449e8ba7126224d449b882f1066369c3ce8f5f0b7e105c20d85110a160a54376917f0f5643143fb890698df2094051809f0106018c03291370abe3874230801b0862156c6c28da5042631ba627cc4f05e9267622d899ca30f0f043ab5185889614aa8c1d0f30ff94606050809f00c204ac09480b901f145fe4bc8095127a1ea617587a8a2d73e6422a46c98d920ffc3b84f5184060d2a76ac3f11cbb1b5c3b84c41887e31026fec4130afe1c8c18c8dfc9bff030c6fe8def863e224a6d0c3bf082934ce18c834a99d7137c27586ee99bb12bc2be4c7996c63422560c6c9152524162e28c7c8c9b1b8c32e44818b9a1902209c9e509022774394890b167a31e45d389151b4e3d7c4e2890513a212044ee864d1392337439489151b4e24345e98c791582170c04a893d162631f47ae8413053618cc7b94cdd920a274424089dd0c9a272456089e1104a1c742e1808301020214394890d12162f4c55389c5191631f42ad866501fa1da466e8fcb060e37fa66ecac113c20f344e08cdb861e332265ad04701aa3062651c1a90b7531e62cf890513a212044ee864d13921c742e180850e5224345e989c51626322c63c8554991710e423a4c798c9a24144e88481010a104c2b385df0bba328c4494c6b817e15fa613c29708291e6e3948ae90bdd1936032890522c6193448288250a86274429e879b0bbe1774449808501723b54645464d9582278448288250a86274429e879b0bbe177444980e3136a12044ee8085010602040748fcb0e52245c3ce890d17ae02ec39085830c9a1964613876906120e944e083a317fb0f8467b4be98b1234ca55bccdd0b8124164828931104a019404285d70bb212cc4f28ab717d21dba560c82515812e860a683a0958331ac56089c9174214f421a871d010a11d42aa4ac19582031c5d0848113ba020c040808500ca2ff42eb85d9096615f47878b6b96d6440a5fecac1018e12044ee8c77090227745608ba10a4e27445da892301060204042851b0ea63c3c337857f13aa2ff47374ac1890227745b2871d174231ac2aa84390ab232d44da853f1392020c0408085169e2e2c5608893017e15fc787851b18f21d4c63f89d10cde26f45fe89d4996b2e840508c6b0902277438e809f02460414396890d1716155421c88931583176c2ef8ac113a132063e180d898d7020404180851742019463585d70bb212cc2be8f0f090227742ed889300c60a0c390871d194626d43968c79121a27245c584750aba1d5c05c80bf074a150c1d085ff13820d2c6ca8fca98f3146c2eb89d50902277439085c3014a028c3968c77121a244c06380d5169e2e2c57089bd0a561d5c3a98da309820e9414e866513b2) (ReplayFast.packedGroup 6 0x27482e49b98072417a4dac5df229d224e21190728bf717ec8b04825839e43da209c0bf20c10cf60308b0e83ab004c76f40a5841a183a04fc7d9114902561fc8ee4810b0e94041c0c7068d020638c90ca80c3271441289dd00c2027c20981d513a2188430581e1067a27840418081010a224c4988827012a3f2c051c3bd1ad502564da89c9104a277464c89b900c2027c44989311a7620dc05180a503aa2744310870d0d6e025421f852b0e2a21a24dac82513ba32644dc889312621f4c6bf89b50366010c8d64893904a2774030809f13ca028c05281d513a2188470b870c904b0cf4394890b167a1c9c030809f014a028c4f2877d1c311e7e4428a92867b27940ea89d100c237244ee809f012a104c0418081010a1ca44858b3d067a20943b483cd13823ad454e859f0b461adc787857d0afe352c21988930cb90cf60ea89d100c237244ee872912162a9c0418081010a3f2c19e862313721ace1f7821f22190cf60ea89d100c237244ee809f0826182c0f0882500cb1da41d290a280c7459c49a4061810a025460881d513a20cf4359806517d21d8c3c0876908b6157c70e841300c60184392855b0e4637cc05c8def07ad1e5618f87228d6727644f286c113ca01944ec89e10f2a275419e85130f3e27743598083010202143b789351b4e16fc0d989b51afe46bc7e590f313711ace41286b28f3f27644f285130e5243745a04065812a019422f8433003227244f2833d13b2144c21f8413010602040428c751e1e26f44ea879513c22e0c3cf87230e4a27643ca89e1067a1e0441287628f3f02040308d050f3d26f60418085012a0cf403289bd08bd31d62d1851b1ea616e25c1c8250ed12b060d58ca4937b1b8c5454979a0623c8249ec7570b760a74017815e921f144c59a46b38826020c04289e50dc61974359865a812b104c0ea89d1012a182404f833d93b2144c19e89d50cca20942e689d90d72020c040808513ca1bbc47988f111b62cf431f8d090912167c2d1915c8eb322dc6a2433d83aa274433286970eb1025604a89d9013e07544e8862113ba188c4dc88250826183c0f0821f165627943988913121624545708aa71b4e0cf438b90ca867b33544ea84130c32186c35b847b0cba196c35985b885d3010c10f8b2a813f07544e886650d421d6204ac1d513a2104c0318513012a277431289b905d222dc47a809f05e6243c37986650d6e1ae4563860f13aa073c32e40a180862e0c6a3409f9372144c672872503aa274420980a1013e0d8c2b1812b121e1994307833d0e450ba604a89dd03aa27443128825226e0ba469d8833181220dc4129137139207544e88625137224f44da80431a3524f60ea89d10c4a26e410f80a1013e0d8c2b1812b0252031c07e83590e2e1c6430d852f08f2346a174c83313721c94050809f0106020403080851f960c1c10f82e906b226d407e8563024603e42ad801908e902565da80948eb31d644f040958e4e144c3738825137a19944f287810ec62784334867f0d02275437388250826020c0408085012a167c2d18f0f0afa1acc32640959262436c45b8979012a24f470a85bf0ede2aec0178ac0937b23d4289917d0ddd1d6663289dd23561d6463a49a5876626923acc305137a27240418081010a321c00b8019017a0c84060831d13823f2c1d987591246209c6688c73136933460ea89d10826028404f80630242048c1b28745041a2c0a643c1d513a237fc4dc8cd1063227043a989290f3a321c3108e58990f321c6684e5993b20eb47854c87990e26d4671c3631505334666889b5137a2724042808301023f2c1828fb899a326f403080f91bfe021404180811f9626e4050809f077a2a6466885630245334607e8ce319a137fe0428083010232647e581d513a2189418289bd13920ef454c8923104e37fc1b28fb9136937fe18280a3013e396412f49bd98ca27744128e1d18ca27744de8dff235f07544e886251c3d37fe4f28085010602044de8c6513ba32647e5806101e600646ff91aea3630fbc58587fc993307544e886250146027c64c51af98ca27748d5c4130dd940560778ffd86be0d226ffcdff1ffa27041908dee9ffb020c040808523160fe448e8ffd167a3c3c3b98825202932661048c98a3170ecc3aa4e1f8aca0d9472b4da587de44324decc750abe07544e889b9137a36944ec86211cad36964e291ab136a20942898da510d62e0421f91369b4b144c47a890e85d3087c183851300863024419886b047a08ec1ac8b81090a0ba40f1842108da462a4ded1ab13ca26e44e289b5008620940418081010a06cc70f89bd235a1f3c59e8c6f0ffa369478751ad904a046c0638e1ca35720940418081010a35fc2b291ab1f9531b62e28c6ca35714fc8d4c307018e0ef44d251a7839e083a8d2c3cd0ed1211642283c6a347031c1a651a181de150a8cfc27f0cb94676077834aa3370ef46cf4e83969e2f4c741519997a62f5c83b51978cf236620eac1d513c946561f18fec990f06cc18c89c1075a0f8c6438754a327105c20e82bb05e946465c58c7a9d073a0c295518f860e0d628c6c44f0ca5462e4bc8095127a040407f8a94a313172c0dd85eca303169c602517f8dae445e3b882c5127541ae1da906a91871ca4461890c9fb7445c3944bfb97f60d6272dc01901e537f669e87769be335f43b846b38106))))) (q (q (q (ReplayFast.packedGroup 6 0x14fc09183071202411c88d5275a44e00444f28ff1114e211c44880310e522434489890b17162b8459e87530eae2d14743917f0d060a7455e527184ee09f413f871d00de129c938926f0cb61a6426b8a9f0b06052c0a69227002a2794860d0c1114d49c625382770b6249c4909927389ae196a938c4a704ee09fc5ca85b109fe0534909808b09a610f2937c073094e3b32936c3190cba1a4c73a926ba296448a934c2db0815499e2c58e1ca4cb04ac754804ea4c707bc11d4aa5954a24ea930c3210745497e1fa83f7152549762ad855909fa322a0d4c1a90b76062c08c525b843a49663678618a44f004c9135257889e2f4c5a78cbd15632c4c69c8533156214aa86fc3d321bd442618c9108a4ab0c14187834b079a28e2929d0b11a96160a928d21d0695412e8258542a49f16247bc87630d2e2e4c0b38171249b42c42c18d4b0a85492e36d86dd194949263878709059a0a8431182fea48f052c2bf51478c46451a922c3171a49490e391831b063a0102920c0c7025548fe3908348a47b04242ae523b83fa2c0a620cdd710da1bbc620847ea47315848ad52378ac241f4077853f09a638fc82b9235840a0d32653c1b10366329a83ec0ef1f793c660988f18805719a40154dbf9b7e199c83e48418766462c420837ea46720848c94a9b83660ef454d9192a46315044d680f2a45f0774745522d895e196a915c8630f5548a6168870ea44f004400a88e2a44b32cc176823e9f5706b47d552238fee1eaa882c4af22f939261798e48979f0eb48828fec8603097412d82a90601045e0218731179e045a910c0431655487e36e82fb0e192f9e5f385bca43b0c7418d88e2a1c71b4c871521b81d60d1a90cc3cd234a0d1c0758bd0a42f1c1c38082b2a42b387489b817109aa01ca909c57f0afa05142538072a4231cb4534520f87de184c6c3520d882a2f6c196520b8e4a157c2aa4e8d879e3a328ffcc5f23fe48263b287630b22415a6c3cd870ee1481e1c28381062a0c5c1db83b5155d354e3658d5319a94026804837ca40b0bcc7f1520383f60d12900c7670ec647fe35390569e8f33e47a38c6ea3fb0c3c82851fb84f6004a573cae7191947e62e691d4a3ef0e840cd8150a3eb0e946b551f38ed247c61e883cf00e547be3b3876307a22e4a8f6c48f15793abe0478eae9acf0d146b3834a95f7171c65b866f15f5309e14e8c2699670a6465942178622085c86551eb953a47a6497883b1c8d479e0a8807303360f3c8f2c27307352cfe59f8a9ca3c71b6c36e8010a26b44d42ee85df113144d632d866105b21b6c7f9406180c244d289fc061227d45060309140a29b01848a6512f80c244ba8a4c0612291002e030800aa13b018484e509f80c2427a82bc06120ad2e4e0308b929f2b01847ca4e8f80c23a3a61ec06118792e660308b98961b01845864f7980c23de2177c06105dd3b4e0308ed298af018462b4ecf80c23b3a76dc0611db53b360308ecc80270184009401180c2004200ac061002938fe0308e3e981b01846064abf80c22afa73ac0611ce934c60308d3098bf018462f4bd180c22f42562c06115892c160308b0480970184025404d80c20132039c06100e52a7e0308a9e9587018456150ad87420e6c0cd90aca3c3147428f8a96a3bf07c4588829d06594776348865ea3b701842c5858700e5476607791d782de14fa8eac3091519474e3d5812f0f6d47462ec85db11d5473e03090570eca4736157834a9fe3018400a8ff0a397135426b8542a28f0184104907f0c1a13548a351c987de29ea8e3cb17154e331c8e2c71706b1470e1f78356a38335c45718356a29701848a551bf855a46f60ba83dca3770ac4157834c95d71c8438e8aeb0bb222628dcc061153e19728dbc06100e62b14251857c9fe7018400a8ff2a36b05a468251b38172042a74ac1a31d29232e23685090909200e10f85c503de17bc46088cb154e200c41683550472103419651af8eee46b669e893a9bfb1b046fe8beca357161c2c1517d8cc2196c16c8280a2cf01840098011002a225a8aec65b22ba197a8b0c7c10f9145762ef82d705014566030858d0b1e415c747512d80c244b43b15155803612ac141514f86420c7c4564aa19b8e146c3608aa09a0b066468250dd83464372891c145074143de5108a1d031a289286ec19b0afd436e1788414a19b274444150a78ae615b40c390cca0e7085449d50618212021a82fc19f018941762778ffe9f8f0fe4187835c9ea706fc50a4f458ea62ee65dc87fc9e172a745dc90b89dbf220c49787789af335e463d4e91944e39663658a1e9c332e2c85c4dff8d961be26f9c30f142937be26484b29ba742d43a94dc9945e07bc5004d7f942a0eb48504d1b80da1672682c0bf029d33d64f49195142933964008a1c99a3113c6e94ccb944228646fb8a16994b01840088fc68ca717143294c99a14e2882643c5c523192ac628e81e9156131d61ed85850afa05a45f4c4d30b392e0e0d98c4518fd2c3e06a8cca955b05c41ef49e580c2004c00a801111f127867da89fa93bb3ee44f349d985ba075603081d480fb0c9403e449d8bba12724eac67319e91b8638e8e908dbf01840b280728b331b7c04886e08b2b1654037859893a31c5c89141ed804a07b24e4c0251559271601b8f44893b12748ac499d886a26724e0c5c722a9216e2e6885a937b) (q (ReplayFast.packedGroup 6 0x4dd61a2834d063a03d29b9c7231d5a0c74043537194ae289c5c189fc80c729fc5228a7700c61dca9b7c71f06360c74764536d949e257452b536b9442368c50f5369924624745e08b3d0e521dc453f536782e605d41a5536598aa100a9b1c1df01114d865158a5700fa28629afc30f16f94d762808014a6b703140434f9b946e29f47cd8a10a6b32e5c5174ce790662f043958a3519ce283a914c2df24514d5e2ab8d050b094d5651b8a79123628429a9cb371d6d4d46201931589a6118297fc08f0336352c2c25203a0ae35228aec4030813134c233440387c2480c98a8403081217dc30292cf22ba116c86e845d25fe4d0c045934f0c421b8c32e8277072601cc93b8c2ca5ff4b3c56992130afe022c13b838b0cba0acc37e86e2a2bb4bfc0d18403262a10242fb92cf24060f8499a93510a0200548ae934ea5ff4cd42be52c9a2960d2a204c40908064c1c9649315240643749a183e11eaa4d442c18501072e0054330934f0e3a4c42964c403262a0b7c7aa9350a32f465c53d440988064c5490183db259245d42be840926a2140497f53518cbe0e5c2c1440985be2a2c04444038806437498a85f7259e10229a7c0111a014d2e43688b91a89457631086e29ca34cd49a5845e88074374201931505be39448ae52b594d229fc95a8a7ca69b1ca4517898d14d54d2e038917ca2bb0b7c771915c9a03238c2cf8d00a68b4bf4991cd3d12b9419697e82f30d7219a48325315a4064c543028405268a4c8a9a4c8eb174a238a9a3c729257e242a680cd010ee54c8e991840aa68b024416b82d11a9645d42c180890716051422c932aa687004427c9174a6832b4c987857ca67f1cac53f4d69863a35a299ed3390ee624c44978d3b17161d5c99dca731c26284299cca75150229248b68a7aa66f15742aa856308254ca6538932914f9319e5408a7514fe319c53d5153a2a6280299ac4c70866117a999ca8114fa4cc65a18a78a65f3294608855ca65b28d4511830906fd4cae1598072a65329148b68a76a64f378c51c47bd8f7a250a992ca750cd229ea991c08f1a964b22694c3091a514c862e68eff12b94c7e960931b263a01f45188a2922da28ca98eca21142e45b450f531b837e28e298cc7230afe15f4061930ea62b10149019253029a0e2c3b4839521ba102c87a809105a2022421a9314a62f1b2c3bc5315a6121bb4989c77d0e1e18a2988c55f1d914c3e6a5843301154a56540929514f537266e48a14a61b4c24387873f0ef94c2e1af8346a613133428b53079eaa15f2982c01100394c0e47c90c111c54c0647c88eb117a229c3948ae91d754bfe00a8462a5fb087c55c52b79e4a1cac4868913121624545e9886d167a369c7eb8773006a29b452b8a750f3627547af81e90f4e3df43c280a91885327e64f92b725f720cc6494c9f993e29fa97cc7330e4546365368a5714ea29245408a7b0b8e463297bd10b0ed14bd60b38d04995b29b453a8cad14f54bce05d92c2a5e33c9496f877325df24c4497882f171632ac5fb8752995729ac5398cab14f14bb65fb8754a5d32a3c85c52e3906e24fa96fca6d14ae29245408ec318d94ad60c68a769d7b3af454052b180de01c41ee5203a51a4374009840525124b8c90152898bb6181496f5203880a4a3486e801324a60e2c3b48d4b0afa167c18f82d105be0f8421f92b1240645ee79292b50c4e45ec5358a8114e629e43b98667251145ee5fb917b0ee624c4497882f171617ac3aa83bd143945ee5368a2714f645ec75e52b5a5264b9c3b992d5126220bc95a52e794da289c5098ec31b31480e00d92e725d2480c31652eb83fe0aca974c70f099a1182973c7410e6639b2958c40524a60e2c3b4928d1a9615f42cf83e1087e4ac2972c77f0e954b6e5fb92db14d54b8e2ef92cea5c301bc23052df863e0b6c96ec27903bd4b6e539866714f14b6653f92d794da29d488f8a7aa5ab2824532895d25a734f470952d1949e29345288a050d761be2967c2df05ae1972966ca13155629fa965d2ab14fd4b260d1819b0b014b1e96081bf258b28e4517818d14654b0e0b2814ea58306fc51b52bf967a257295ec5cd0c314aee5198a211f6a27da95ccd53149d4ade4988772a56b3c94959c5ef1d76287c0f78a0aa5634aa45d292aaa55f1dc47918ebb255b439c50f52ab94e229a453e895d180e3aea954ca7f15021ca45748ebca4233c949088f230f363f72953ca7f1b82295a952cd5314e148463b88931105e2f042f79210a5471e6c53652a183de1e6a94fc2ff253b1df4387529b8c4a4a3a94cc21f1aa5480e1b09202a52f0d841a25295949229d475e907b1c754a4e5358a11144a200e1838802a32f284c5369197144d4a4653d8d5314dd3b1e76389f49e4b1714792528f845a077a946c0912517023c2055289980e17aa943c7810ec54a161a2834b06be03d2941c5c70f354a061838aaaa4ff0f44039527d899a117a93dc14502e20e82938c011002a1c7c38e86b70d9622f455f927104ee01cc8ed9276a4f301bc00a801102d21cb44868b8b24f22e5c8a08896a4f3100c396922700da1c7c0ba816907420a0c037914107c2242c59e890d1716005438e87530ee21dcc33286b70b3e196c258806f028a15fc2059140a4ef0514392871f0afe16cc2a8854900223fc493b840b073949de008803b074a452c0b681711f96) (ReplayFast.packedGroup 6 0x4fb61f48a28a7d71b2c9f4cb8f14e54f862c093e0a7cf13f423a53e1a7b24e2c6f0872d146a29c45228a7d14ee144c3348d829bc34e2c6f053d9a7b229fa9efcb6321614c6638f831b263142c675a90b114614f761d280c706954f6651c8de315014d1651a83f926894f4e519807d14414f06518807d143d4ed605f803ca6572ca447d4b399672454a8fdd3c10edd42c66848a329ca31fbc3db45819ca20e042fb806926561602728c3810bee3944034845d0b0218149848623011a08b47b8877d23f61bf432b93d9029242c404383d90636077a995d30926564e9e3be91faa6571adc36e91e322ce489c7f88b63153947ee924865c9ca30e042c085f7266a394432d86610db63dc48fd50b1a75e04fc32b932a8b0342c41c086050bee18c42c0845d00d24f6c23a93df276a1c7c9d393d3017a030400893e1189606da9e9c32327a6076c0eb931505a60acc1b580730ac203b429f53b58e464f742a480110a7e4f1407393b500e6195c16982b2a7bf11d49ed857f25e614fc2b084130aba1c7c9ee801102864f7a9eed3e527b901a62568068a7cb47ec9b14067895a019a9f1cb9714714c3698692f2a7c34f142bd817727bf01cc13882f70565160699a845f1ca2196c33093c500de005c2c0808f0dc54f460b38dfaa74f1c7c18d831d26e64f72858c3d925620e0430285f708be42c438f831b063a4dcc04593dca1630f6495883a50e464f6c85880e90a7e15242bf812d02ce0f74152865d0d6e4e9c51a91eb14fd4e9e394890d274e242a858d10b21624f429eec08927a54bd62bf92f50aad4f6e047930d27b316cc2bf53d1a6c647ec15293d0a6c719744ec93630dc506161c1837d030a04e21b5c04d06d609529ebc9f516fa279a9eac6f3052e1bba160c38306fe0b0413653d39fe2459c6f189e4965b2cb44a5412186d204829e8c08905014f3e51a8a0f210a29da911d22303e54f361878882a79702e401e53c986da26222c0c14f23f614042c053c7949a2ef65de8a54a76b4f1425393150cba09c49da53c58cb60b6433053c3953a28ba9e0c6c11d6a28ca860c01113ca004c8609226a77f197c0488280918f2cdc00889e50026229c463801ca77b07e40ef53a797162cf43ab9399946e2a74540530d811a1b8c9d74381870218a2983c2050689314e6039398977b06345284403a60e494c0ce853e87034e9c9868c530c5e4e5403784c708c64b2c2c193b31ee21da42cf812d1d7e055c1d291e30cbe09842b08403070228d44f5872903660fbc5de438187d23ad477a8380880728e453f8729061e100a9ddcef506f94ee61d98382a62b177c8fd865ca61b4c5498653b78bbe09d4330530da74e18bc9ca806f00e2131c23192cb0b064ecc7b88ebf002e478c32f82810a7e024417d930ca75f04fc0a493af00e52ba65748b2ea76b01cc14080e701114ece2be819d0b054ec66e48b2ea75f3e040434df3860e37ca9d6c6e5253d4eae9298157033b067497953a98b3e4e929d3d3a718a64c1c7aa846108c6160c0378ebf0176055c2a48d5aa74f4b2c7cdc59f087e3e6c95453a58e52242c59e93a38ee61dbc365917a9f373e6c394890d12162f4c59e939b0ee64e661fc93989d7b29b453a8a811d7a2a3c63d539b946e3da45395399945e3aec518428584560a14170535d945e28c46e485c70bdd4d461f48a2ea5973d5423084d30af94a261f48a36a2f70fa45184f9b946a0fe49654c538b12314a245ca3707c63e6a201c48b0705092e9ac875718f638d2031c40309a61014031928908664d7497f824b0c0a116c310862522f64d44205538b8d821b2c5375351a742452c1e78ea0a2f70f845628073028a05cc2c292c92672167c3b9915d926224bc69d8b8b26fe4cea125c40525124d7497f84310866018c20184d3087e457429d85350b12476c9a893930efe18b48bd824b0e4a1d2a8bdc3e125924e848bd838b0b3e16129a8c40500c64a2421a840322ba476c9ae92ff0816189c168938b25f208441c3528980c6101420184d326ca4a249a885f70c0a1dac9c291daa5134bfc944840aa727482c39293930ab54a2620184d326a217dc302876b23b614ec9444211863208429b2c62108c1018e9b2840526ba4bfc9cd86050806018c56283cf2742102a031d3652736116c202935d0866100c269939900c54e8616b82d10565018e1f0859d028a16142cf8c67174a018a9ccc40526ca4d749cc539f8b0a4e760b4859ca7374e6c314535d886a10cc33092cf15160e5c2c281a326b94e6e9b2843508661014201915d23b64e5c201915d0b124e6697f877d2716102a9cbc2770cc14e1e2818014a6cb101420184d326f24d9429d91db270e4e549a885f7270a434c944c6050bee101420184d301220b449448089070e05340628cdf0aa21c8a9cac62308c14e4e2d88ca4a70f4e1c318539188164bfe0d192fea71f1cac4858b3d0ee239644ae938da502282a966ca27060e4b329c3c40326ca16249bc877d2716434e9c390d308154e2e048930924514e26453879b11d5084618f8210a6b71c842ef935aa70f102c0cf81a30aad4b2618c92c8a70b4b3c13b865d0cc212b43715383958a0f3c9c0c7811ef14d1653f8a71141e4d1453b537f90024daa9becac5079e3de21c3c393070e0aca9bdc5750cb6140437153798a6a31526bfcd7f14494dde51a8d951445))) (q (q (ReplayFast.packedGroup 6 0x4d042cf837922ea23ac9f788bca847508c0395427847a484ca11c3cf0ed14e262cf93431f96489c4f291831fe534265388a65143e282c0f790a29737342435d8b9aa5ab09cc0ef4f4194da284c4018a269cd3090c170498594fa29a45118a71077a314229ccf410f6d0f6e13f83a2822f08f4031831907b6045c269853b23b6452c73492c8822f0f6c08b855f07b6456c11e81170a723d5423092cb23561c942d884750826156a39dc3ef25a914e618c85f70c0a1174391873b2299045e11e91a507b610fc08b8539130a3d5423092cb235645d4266859f063218bca118f25284e07840fd9388a84f18bc2cf8349049e4c4c95494258d6e2f549555423863226d447588a70b8a1e6c0f0834b26030e4432f92718d6e2f5447149858c0a232e22e92c8822f0f6c29f80e901e2031c8ad823d234a018c21f81171196131c7b8857d0b3e2614475808901161ca44858b3d244e3b24938876e930b08f41ed843f00c646948ad853f01e203a406381171196131c2be804d0c5e3dc4a1285b12845232e18c914b00e60e6c13982772601045ea1283190bee181422e86231da6452c144839b04e609dc47588b10062211c44888f9268222a444c88bd0b3e1cc42e68043022e244c48a8bc110da2b845e690251196496c4c2811aa84b18a418c845d229601cc1cd827704e623ac45888f9003a22f428986b90cd22cd2a11c31903f6004c13c822705f60e6c19f8254a7df33fc47143db98aa0f6a75dd3ef0af9047e1a5811f06890f6e1ed846298a3314475d542199fe29f29f4d3e914e1507e7918bd4a83b004c94f8ed1059e1c3aa0dc8eb0112022c04388c6a83345fc55e5415940a37fc52752ab87de4aaa1edc23d063217dc37683daa5bb24c469d8cd4a53f4b7400943db8c0a17dc11e806307b645d48d283192832188c22f806f00e21334a0a857d0b624a7c3728ed101114a7e3be9249253e1c3ca0d8088a82b45d493789b50d6e23aca0a88e2a8370b3c0ef5419847a46942fb806307b645d4a09941798ce4e2c99494159cbe15f2a09c9b50116504632d93c50dc53a0674089231a762ae21edc319098e0f6c8a5860507362ebc964814d0dbe09dc139930ea81f4d4496a53c1837e4f049e98a2f1402285435d8dbea61b24c469d9152847b08f49868d7f1eaa1184269855f281b4ecc29f540b94d629e450894098d821be2a02d40915014c366bf84628ca729b4540865314f5314e62990b09aff08f42fb86210c4a013c6bf94050b12493c3b4845d25f21cfc3a083a520ae0c1429f93db02e202f4034807321660cec079930d02523e042bf80fd2142246c35b859f2816280410f8d6307de34fc886540b953a24c46fdc8331991246e51c8a7b1236284a6bfc23d0c0a17dca028dfb0a76502c31086251afe4c6c03e8a01146e28cc36090f31875502ea0591270e45390610f83ef1c81502e38f873b06914f4643489fe9bf737eca02845d047a189431085f727a24c7aa03d39b15014f6e9d992531a96023c97953d180d211d4392855f1c3a4f6c2ad87230efe316408e874a9bf7501411e86210bee37ec98c860524a63dc49d9940727a214fc3a2834ca6334f140348d4e9bf708f42fb8621280a18946fd8d4b011e13e498c9406a81328e453d90851425501e2fb92530e464bcc39c853e9bf71c946e68ead1bf5501611e86050bee1dac99a8c550bee01bc1c086eca8073514a00ca4125fa280a9ffc82320372a9c6744dfb9132225c00e908511f137861a5834506c603d21c0c5831ee237ea11ec23d0702162462a4dcb8f3a406a1c0c23d26f20e043028de10c46315429d8dcb146a283c53e93fd972e4fee491936f906633a26e5d36f1b954fde5c58580a6df4dbc1a583a50e5624345c58757091537866f08a7f14ee4fce3608a7d273328d4778cc5b172d378611e9379070218142fb8c550a76476c6f08729121a242c5c58b3d0b0228dc7788a809bc34f649b7834b054a1cb45e08de1124624c432e8d1d24ab1adc9cc4dcb8e5624345c58581258133369b3859c8b031d5c1b9c3ad077a285211ec581070208f43b483a5199a28d45388a7f0d96372c22e925320ae04b4511830906e5372e53f8a710d9628d499a92550c46372c5075255946a0e9453b85830afa04b42cf91e91a1133362c08381047a1d8c3b48ccd08ba415c3c0862316710dce1f4837315393336302933508be1e043118e3d199a284c9d9908f24aa2aaa9f7c5490e454f869e9872b122e1e749f793e114014fbe03e89ff07d23cf29f0c3ef1e7916061c0823d0ec6160431187808b031d8c3b483a50c0a17dc31886fb1d4a1974263933504c20a9482b8ed302ce05c42bf81570b3e160451a8a7f14460fa418493bb1d69160639589170f3a06fc51c856113d60fd61f78cf6847b0e0421f858127c2188c9f7823d07ea4fe29cdd33b1a7a4e6a59cc1bf16721caa1fac43f1ed608f64f18973135e28e453f8a81142629240df9239043e0c3c39489fd15562434489804324420fdc1fa8b8b0ffe21b4465823d090e2a4c81882930a1a2aea7b5c72912262b848a98f6b27e54fbe1c093e10c46160430293ef27ee4fe651a8a71141e1b2c6e5cdcb1c254fde9f79335199b33349faccff27e728c48018a0aa7df10fc53f931b243a4fba9f8ca3114e63f9c4fa53ef9502295c394890d169e2e2c29993dd0ead) (ReplayFast.packedGroup 6 0x90e2cf82fd09e600541378243056513ce27985010e1d15461d294331a5632d2121c243284a0b821b4c1450b3e0064302845b0c46116402780730b62005413782f905660e948a5838f01f2276498493e9032e1c3c2a4855102461adca0e8bd50ede508451190f3141d0c0e7b88069278a00520f5c1eb047a0c0c1b488c70afa15fc9a0942d15de352c1c882ad01224b2c2fb929a918f0da41d2830303d608f4031843f0b3e0de48ba85831ee20e3c1c888c70ec61ccc39f877b25f227642e18ec903b216642d8801305c20b8c6ec8ebb149229b453d85130cce1ae48b786f29d7737649c5876f126624dc6eb879d1d762e6c37986670a2628fa75dd1c90829376653a8f5714de4e2c6ec876e9d3f21a450449d98bee1c8a463c23d03d60da418183790b060e3c1d2859f087e231c4ec8cab9e4a50cc9c5876f126224bc4178b8b25da32aa4ecc5f70dd9231e181823d022e07ac1b483790b06051474f936486d30c0c0f5823d00c61da41b49341285a0c7c8f2436986f23dc446389d906f245d42cf88bd260645d4471862506d1231e1bc8f710b3e231c4ecc31f2871231e31391750c9b22f44718369a5322262181c1eb047a0da41818ad30afa15fc909942715de052c1c882ad098e4d94256864d0bbe4f92326c4c726ca12b404486e30cba17dc981430386d207ac11e80631c020c0c1e883cf0ec601cc399873f098e45d4764430380c608f4700830306d2018c11e8e010c9a3aec7aa864d80c608f470081eb022e17dc03488c7266a0e342bd83a3185a09dc39c908d02e22e62181c36903d608f43108f5508c6160c1c8865f0df642741814369847a018c625876906d22b4c909803d008209dc1cd871f0ab90e661cc866086d30da4031823d189619344ec8ebba2ea4c0a730c66107321c8a4ecc57b073a0c84981464d86d2018c11e8c4b03d6045c2fb862500d24c642bd839d073e0c8413e808727110da6031823d18961da4181c1eb0c4208f47aa91750c4e045c045808925963dc49c441eb86d208f403183031c0227640f5864d1aee45d42c1808901160e44371865e83d707ac4ec8063047a0da41818e01087e39846bb876922ea506a730c9d906d201a4a08836903d62764031823d0606380421f857b0ed20e74190941a93b3018c11e8369060638042cf89d91cc24e5426391750b064c044754e6183d618ba700c9b50af60f6a6bbc7210af638024ecc3030b3e0da411e8063189627649ca84c722ea23ac395890b167a1ff44714d55a4de35549134c4b863e39824ecc1eb06060da411e811700c610fc4ec85c30e420e6c1ce8e950cb2053489a88eb115a4a8445349d983d60c0c1b4823d022e018c2cf843f24e215ec1ce832113b107ae1818369047a018c2fb860500d207ac3118c4b0c9b231c263862b918e15ec1ed80690b3e0e341d1827704fa01cc0b88d770c564d0a1c6c321071a02243264c4b989639ae2cf94110af60e741908d7791d600746bb88e283d718142fb830306d208f408b80631d763e8c0f58c4b863e09fc73581de83d701a423a859f24e215ec99a839d0e3e0c848a788eb007a00c442388911132238c45888f90e56340410f840107fe2f045ea86d50f66312c454902503d64882938d1750cb649c44754ebb8bee0c0c1b4823d00c6231c263857b07b6167c75d8321071a23ac471904d0cb93aee463857b00d230b41d1827704fa49dc03948c78b060e4433043db863e0f6a315c1a101890c0e1b4823d00c610fc569857d0afe484ca1384c7095a052c13b83030c564e5475d839b063e23ac04488c69d7709dc0a58ad315de0ab49b185df260518ae181811706d208f490982770afe052c2be84ad00c610fc3158ebb0736308410886fd05653aee5698aef055a27642ef8edb1da2004a4ecc8eb115a229c44c872b03de2ba2181c369047a484c13b857f029615f425680630bee1814181862313b20e6c159871f05ee4cba4ecc57d095a15fc0a5921304ee2b4c5779362860708f41b4921304ee17dc32e860513b20acc37e82d3060527661b4823d0afa12b42bf814b242609dc2fb865d13b21814a138ad3074a2bbc96a88eb171e23e21b4cebb27de0da411e8063285e0de42c18f71286a4a3c2318769213e0e4437d8707287a50da3cfc2c90d96267c34483f30f3d50f611382e0a8771b2c5055435847a50bc1bc8f7127de0c7c031943528730e6c13c94378b62004aa1acebb251e4e540388117047a50bc1bc94350b0550ce5368a7518a22a02a17c3692595342639d929318a234226abd38b1aad4a969c5876ea51f0da43174ebb86d218a265aca7114fa31445344369847a045c21f85f70c0a4fbc00b831f285e188c027928f0ed20e941e783d11da650b40cb933501f2160c1c881df042a167c18f83691d7604aca0e92a50e5624344898b4f15c2335450f8a4f196a27d2a0ed43314fd4a3e2fb860527de50bc311823d251e0de47b8831f0b624c243be941ca86b05141ef53eba7d62f52a19ca2714ae27f41839046a8634c24a0e528f863e15f4a168d4b04e60244947542f847a4fbc08b8063250e17dc18f86050c6250a4a1683791ee250bc2d8929ea85f089c2d881d4a85b15f42bf84c7028a01caa14c31f04e64b541cd8215074a3a04395890b17822cf4a14942ba71630eaa14ca2721ce2a02740ca7114ee3a0453e53ef847a)) (q (ReplayFast.packedGroup 6 0x244c39588011445133610f8a04847b200450f4117822e08440f584d31962045c0f58ebd23b614d410880630bee116c11e838d099a0534392908d063e276275ec117042207ac2698621196340f490548c7a5920c6415188c68487173430d4117848618a412181eb0b12476c29a821100c617dc302845b047a045c1c69429099a0534846438da72e09dc2bc84ad196a42241c6839e848707ac2c491db0a76162c29a821109a610fc121903d0aaa1c74658843326ae4e5c3178ebd040a4b2275ecebd25561ca4486890b17822f4c59e913522bb3274539513587de4aba684c26f270d32c610881eb0a6a134c121903d0aaa1c7c38e858923b6018c21f823d022e4e548a0814d0af242349cb82731d7a0e6c1d28d08848707ac2c491db0a6a084426980630bee1814311845b047a32c42c2814d0296090c38f908d04e6077c116877d012250c2846c041007a155a658c5791c8645042aa44cd8b0a32d48448321261d090e121832113b1100e1528660842313342d985b104221c9420181eb0aee15d42cf84d300c6119c22f85f70c4a0054a088cb1158a2bb4740908d213b284c53a8a3925fa2b8c674508d9d021ff4821c931126a20cc6d38d4512814096502821f25713a06506821f252132c6312902526724a94498892f1a762e2c99d8801196113360f585890422100c2ba84d3087e410c81e91631d024f1426650758a26291a266d2951e4a167c266504383d6476c2d882110e4a15dc03189d908b6304411e8e81196a0c840444d15a7824c6a266d2ef2549100e10881eb0aee15d42cf84d300c610fc310862726ca40f48b18467009e006429a858b0a76476c2c487250b664e4c7708723278a1334201810b032e3452201c4031d791336137831925260e7c97383a50e761d5c62884cd1246282c0f790749cd327f40218b46928328a46748a028423410c108859f128229dc5228a7f1a8a2f9495249418aa21ca44858b3d254a35bc524455195de29ea108c1eb0aa2134c233904300c607ac2bb8e69158a084475f8aed056a0a242cf908d12d6269c4ed8a7114fe29149d185cd1e4e24d46d38f5d1ebe25042dd508d9cd2188c108904300c607ac2bb8ac51d7e2bb42cf93f51cd2188c03181eb0aee2b141088ebf15da406e5098a391d771ca480d890a95db0f3c5764e69a086167c75d81eb09a615447348466a09b1b2c6bc4e698b624c2482182111d7e07ac26985510b3a05d42bb859f00c6188c734839f059a0b6494e4f9b98c616022a8c55103d61624108845b20863e6a2a8c06303d615dc8ed85890422116c821859f087e3afc1378551073d410e108843503d615d49e28ebe842307ac031823d09a6117c269857722824de48ed8cb50422422265ac31f04e60e8a121c9d9063e3b22108c3211d9107ae0f58019086610d412182f9042215f21c0c3811449314e2b2915a85f31da43b185831ee24be41c7910a84230be4108859f03d610cc21a8303048632d4821843f231a1ce462992f08e734b6c39c8a78a0871894812d339273642c44988d3b22a60fa41d6933c996b10cc00c8cb49d7f16c42d980149d0316cc2af9392996b160c9d992671d7d32c698e8cab86321c8a1c0ca4714aa284453590bb13f50be60f584330b060514108859f086a0c0c1218063087e32ac17c87251962463496d92f123921ce40c68380996318944ec9339063245743fe4cab88663dc42d880148e7329cc5238a55196a29aa1c0ca650d7635ea17cc43f08b6115c039862d05ee16641b483a5195508461218cb103d610cc21a83030422090c31386210b3e006c00c843f05f2119c037807125620e0410792df1bc2100e9d181bf126220bc9ae42f98486157c12181eb086610d418182110c42100a108c2431962090c31386210b3e07ac21a8433087e0c0c1088e810e721c8c18c82f925bd3a061218621042207ac2198583086a0c0c313859f086210fc96f87250ab6104c17c831925f230e217cc73b1e4a4a4c959878911810846121855f03d610cc2c1814508ae01cc21a82431ee2189c31084310e4a4e4c39182f904de0e3c10882b2848707ac219857d03d610cc00c82431d02160c7b892f69d774ce457793289d0307ac1218433086a0c0c7cd8e810b3e4ce49d293289d03167c3118e69a7b24fd46abca350c7a29f265ac5c70d7645c264fca1903de2812577cd570e51090e0f584330b0605141218aef234a10d4181859f083e10fc7928cb5096a115c73483a5193e25ac4d389db14e229fc5348a4514a6288c365876f126224bc49a882f1b4e2c4c4ea8f5f03d21eac088878a993f3c942cf872b121a24545e98da7193e278c4b989af14ea295c5368a2725463d7c4ea81e9060e1eac8218ff4993f33fc50f896307de4adc64f4e698ed2090a6ecca1f149e2c3c4fa4cb583d610cc2c181452846090a577c4592845231e8a5839a8487090c0f58433086a0c0c2cf843f118e4ad45da8931254a4b62463c1eb086610d418182430b32160c0a28f710b3e018c22c86310b6201cc00a82f706d209bc17083a5042a3a049f5933884871df412144f3802a08ac17044cd943a28946288a1e86d309bc73482b2848707ac21985831ee210d418183690b3e10fc31792a904860e9465a85b1002a4c2417d904d0e1d090e21f8369255218bc0a2859f00c6090c03984cd0b62005417d94250e1d) (ReplayFast.packedGroup 6 0x183a0afc0630c46057c2eb854d1652062491385b30bae153459492270296355418c860f0416080c2bf8c2d0b0a129c2578073228239444714d558bae15345949227029626541ed8d54932b0f84966418982be175c594854d031226542d9893c9aab183c680c92124e208324cac18902be175c3118063132a183c10582030b66167c2eb8b290a9a00540088d0107c21ca44858b3d1aaa05141e58bae932b175c4ca865d0d6e397a0c4c15f0bae2ca42a6862300c6062449e814b1fe20c64307820b040615fc2c28c2d23b6129c25791410b3a23ac728c19f1ca13fc62eb854d165224f4307814b0bae248455a86611fe2129c90989211fe20834039831f02ea0e827f8c2ad04020e8419088ea927b00447f8418982be175c31180630312183c0f0820b04060c642eb8b290a9a484c394890d121624545c58b3d1b4e24f45088a4713ca052c10f85852442129c25789fb00e6021c0838e5182e603120c4c18902bd2ca636e90ce927b484c18c8c2d0bae15342f187530eae0a741d29143127a052c2c283a1094e195c28b93a6927b476c31986e7002a004493c889100620dd4743859d24de12d435b86870ee223841ff87b28313188c031872912162cf40c447ef802a3294855454d895a1b6c32d41898bae183c4908e170cb9057e2a68a490c4629d40c48a130b9a29fc394891315c2496c48a8da7121a2e2c54089af12e6278c2cf87570ea616ec33b81ab02bd0f0e1e190048a9b188c0c4859f0a9a283c94c8a708a9b1ca4486890b122a2e2c59e8da70ede1b2c3b9876f05923c4c4cf896314e6290449e87528313188c031854d0fde284c53a85cd14fe1ca44898ae124b6242c553890d1492149c2b4821f198e11a4236846b031241f494d89fd24ee2b7491041899426087c4d789e3144e4b34183918f11fe06240598e5091ab1b5c3d947ef8a9a018c3f7929b165215fc2be854311aa4a8294dc319002e053456980e9252a161c891c20b25912ca618c858723b6452c105834b0c1e14dc38e92ae91ab153403187ef20fa188c39888d51482282c4fa821f2442078430785d90bb622f456980e90b0e4b2246ac90b167a244c57087ef0632216c4ae846907c2235400b814d15a6422494a48d58a9a018c31192770c1e082c8ed857f0afa051489147ef8a9a149c31185692536269c4ed8a0f148a29c451185cd060e087c7098d53119e235446b85a70b52220c5948e0d231e0d5405983ff0f6e1f2c3f78103084a252294dc54d0c46018c94d52afa4ce156294dc72912162cf4951895d25360f84190814d15a64aae84491daa547287c1f7938ca537242c59e891315c2216c4ae846907c249dc307892125564a8c2b0929b0aa94aae2bf839f25530ab48ed52a388264a6c2ae52a1a3a2183c10582030dbe128c47549c59a7211ac4e247bb83c60c2c10c87baa53b12a400a4d1b80e2346a94dc71d0e3e183c3958921121a244c5c58ae126761d5c1d2839b1c830f849c7454d8c46018c2a68ad30afa15fc72181451c82448c30792778e3a499c2ae51238416080c039849f0946131404493ac8a9b188c031854d1c820c6439185d90bb617e49b3859d00e24a540a6926700821572720c53514fe2a045f4cc85144d14d65f48a0f14fa29c429a8e1297d31cac486891312162e2c5708b3d2676327411e454d809e1c7438f8be90c1e07848918203252a05340a5854d0216159c2ab84691c820ba61748a7e9c8349dc5078a710d96390294ac5850992452c846cbaf0742154e16b82828a9b1c740a681690af2052c03981b5099e154c2a6843d0112022c9d645538e3a423421e855302460d04094527786da1cb4486891317162b8499d8757074a0d1c0b9807301ea132460f51238e3a183c38f8ea124ee248489142e99426292417489fca523087c050528f8ee239644ae90e714e549de38e871f0c1e248493b839b07c243ce8799281942229f49408a24a1e74b349478a0f14e2288c879895ca51f4e3c9665277855a0f7a938c2ad073d499e2ec85db00792fa638e871f0c1e08041058921055a0e841cd814d0af2066c1f08be914e629f49a38a809aff20045134be987c21c7420592cd0a6a022421e846917d2396465886cb271932c642d8a7097d314d49668cb110b608f22fbd32b1701102600a814b0b0907ae5248feb14f5045ea078a6c80c7045c031840903d508461de8a2280c707ac5f480631afe084421885f70b1e10cc2c28d0523d71c942ae45f783d6134c2fb860500c635fc2198be90032163c1088585029e023c0c88d05025a10c408b855d26ae1c7c2b3811f01f237cc090862328221e043b283a523ca29fc53b8a350d8247aa8f2c729121a242c41d8b3d22de0dfc8c6c3e9211d45be5188c9d147104860278120823f415c08f4be980c635fc21982110b0a07ac0b4811717d134269cc8a7e8e67144c51d40638c0a17dc08b821103d6134c031876b266a10c42c2816900e64e741e78f790e664cda031cd0903d64e0c10881eb09a6018c8b78073028a05d48a0839d063e0c842c2930f095e4de4764516f83d6045c2698d1aa2bb29f489aca81181e29e2684c605022e08440f584d3266a117c218858502d2052c0399135079e3de438286fb1a12485a89ac11703d6134c99a8211273d3af6540933b1a7a4572658c923123a2f0459e8c3b267d14d64678ae11716)))) (q (q (q (ReplayFast.packedGroup 6 0x28cc5188669121d0ed615486010c460ed42eb868f133228e45098a4916e6183c0f0820b040645f425384af00e64874471814301ca031407e830f043e04145fd804313f92dce5408a390d1e175c3008a2706120ecc3078a7f144e07845b94999876a1a3c2eb8623055218044cc860f03c2082c101917d094e12bc0398cbf141e291451a88eb063a050c07280c501fa0c3c10f810513f2010c5fd4cbf8c0226641da868f0bae183c10582a90406188c0f0917d095e129c0398cbf19ce226418783f9063a050c0728729018a242c07e8aa706ad339e8be84a700e612bc0f09003197d337e0789294997f28a45008897063a050c072821f0e56031448987ff020a08ec02189ea93330aa41da868f0c46266453e8a23146a0c241d985d707d2339c633c83d12620df43b882611be9266615483b50d1e188c300899896e30ecc184837c93331cac4858b3d16e2175c4cc8a9c96e337cc395890d17ae2cb44858aa712262b842eb898b137e280450a821f15560d641ff8b7113331adc4cc4b7197aa18647d6861d1372173c65480a915ba0cc21dac2a90c460ed451c8a131d7629fa1dac2a90c462dc21b8c3b5076e0dc47a78f2096e33dac9fc46018c02018a575d0e30f4d1ac670989fe8c0737cc5388a0f146a384c10f83f9197d0aa603286030d621a647ca82a9028a0c648a59367123f3a5c1d042a980ca0aa4332891f14ee29fc53e8a230d8229fc3dd8b711531247e332872b121a2e2c5758665123d2e863b9876f0d824722575ca811532289a48fc72b121a2e2c3a98a4714f21b0448746b1923e0aa40328aeb0d62132c26b941695d70c641e482a707360f845758a7714fe29f45388a4512ba24ac71d4aeb8e6224344858b3d15c64a645404ae3a7161dc24cacdd71c7510062e686b91b4635ec6e98923124a247428e851f1a76375c59e8cd519d61dc42008a96923f01941548665123e45743aa82110e5624344858bc125322cf41f7928e923f248c48e8bc1167a4cfc9c587710e5a1eea1c6d1690e550aa603286030d1e188c3518c0d071a0aa4964914d01d60db2154c59f0cca43cc3dd872b05522434540891f144d1eee1f78a7e871b05141c6831926ce15fa29ad1db0afd0e36332853514fe2a048cd8a2682bf200410f892310664432032c06302be01942eb860f0a0608a425492a1071a2b147d183d100e6129c8ba9412871b175c1569385071a3e8a254c5d70c461bec490865c84534df43b1406580ca057c9c19286841b081c562928680cb057c31180650b861c7439085d90bb617e410688e3045229fc524873112262b8448588e3029a26545138a1314ea496c47180a7135e25cc4f183a304c21eec966821f198e0fb495e84e908d62a52106c0650bf2176c2ec871d02be188c10691d115c608a68d291090b124f2c070856724b9083603285f90e42057c311820d234a0f3488483450e62242c59e82290b3e15dc68f8b9e8453176c2ec8229011603841b6420d80ca057c311820d0b3e0aa667f92a2841b176c2ec8721041a08a45698aeb117a271445642299916163466f9276841b023c048808b029a2b4c562840b211101960af80630c1e078428184a9144e29fc1068201158a0192106c15f0c46018c3078503124208341568f790c561c1437d88e305523b2c11442a992420834156862b11c6265415444a982be018c30785030c4612a4571ca71141e288c4e2c21f1c2613ce1838ae3219512a6311806302be183c2818921095208040e68ac50ec61da438286fb0e0e0f4403984d9093e13cc1f0838b0afe167c5d244f3863e0e8c170814b002512a6311815f00c6183c2818921041a0ab43b4862b09e6167c2bb8d0107c233fc254462b86422e82281d1a504162b12279c06302be183c311820d055a1da47bc85890e0a1bec395890d1226242c48a8b4f15c22cf46d384f3117a22c44488847113222b4480885b19aa25741f98375138913ce1148e41055112a69c68a1e8553083415489211a02052c2794229895211cc281415f80c6057c63385d71fc239ac11492a111c63944033862b259e068c9134e6b9cd6019c31592cf034624f27f0c5d7063e26d413f929b094e12b432e820100e61b8c0a292cf07b539ae9508e5111d508a663385d702be018c73583190c1e0824105820304524a847f0859f00ce504425385750af6452c8a18e95175e4d0c1f093489fc3175c9508e51185a42dc90994130116021c04491db094e49e42ce4e6b98ce175c0af8fe100ce5044257862b07c24b3c0d18013269d18ae0339411095e15ec2ba84a707b618ac7354fe19fc21ca285bc5d725423944a0988f9094e12b418f827f255e077a7f0cc670bae057c031890b167a3f849508e51216e23e4a098a7904fe080425386c1242601cc3b883e1184942de031815f18ce3f844868b8b0bae4a847289413216e129c256827f255f080432e921300e61b8c9678c249ca30c840a68e5f15a616149c292cf094e12b40398e51002142de03190b7254312bc21e865b09fe504294dc9b504fe077c256865d21570b743714c6782be42ac633516994ea29ec8b4890ca53329d48b48a7a97d72fac3b85295a3b6150a938c319029a4a5456950cf94fa38ec53850ab82be3fc499450058afe15f40a284a300e53fc69c58dea9cbf05345699089073a16148ed81751aab13242ce418980c6) (ReplayFast.packedGroup 6 0x129c0b98072819b4ac4066859f255e09dc978859f255e4b9c17e827700e20a241279073029a0c8472f862b0b0a0ab4256877d0a2e48a482f80e3045e0daa839c8ad0062211c44888f90b4e16a4394890d1226242c5c5901b15c22cf4124c3c52831033695880650b3e1ca44868b8b12262b84839824924261ca44898ae10b8a400c4868bd317f2242c59e8b8b169e167c127927504fe09f4880859d094e16140a688ad120222c444888f90b4e16a467d917f20de07a4066510182e605142c284ad2202417e1908e5f20be004293ac72912262b842e29003121a2f4c5fc859f049e49d497c859ca4eb05540a28175184a0e8431583e10e420c7c2a68b29010e49d2124d2b10b3e1ca44868b8b12262b84839824f0492484a97bd26b094e1982127c5dd095e1534594840884930c64958872912262b842e29003121a2f4c5fc859f171641cc97b8249049e4c0499484a7068a0e442c2532980e6452c0b9834c9bcf0c64935839b094e0f846f3865ea5ef4ac4394891315c21714801890d17a62fe42cf8b8b20e64c0413e827f0efa4ac4394891315c21714801890d17a62fe42cf8b8b20e64ca425384cf0b0a1c3c36d92f6a65301cc994932b828a1612994c065095a195c984c51726254c062cf926b25f3129c4da865f0db61b742c292f7829a052c4f2889122d149ae18c926b00e541ce68d92e719ba2b4c13b91010bbe0c7c7c093bd0d6e41ca880d10111594bc62ef81f9063e3e040ef86b7042a2a92977c045097e121a976c2b30c5607840fc8cfb11614b9e1e482fd04ee081415952d9a0ae1d9a48fc3192296247a826d04d14e148b676d88eb0bba48b296ac14d0642397c5ca83a3259b16cc13e80109db7177c18f8edaa5870c8472f52b987e23aea95bc9b5029a23aa6eed1a71bba276c4d3896b0d6e1b5c5498abb02aa01cc2ce8f8115a623aa634c68318d2372a959cf87151e42a2958c0650c5d4abe8ed9212a547337c039529b878a2af294cc0990136106a94ac57f19ba243c2a193af25854a3e0df8a2e9fe700447f944dd89ba185a93fc5bb0b7200bc3d988870a2a114425f85eaa337466c746927ea3ab415c3b451d1980a3c843b951a7a2960c648cdc39d07360514867518b9716406c75d4e6b8b52169c54987c1122e1e744858b3d121a2d3c2708e6b00b6000c8b780d91f3d13863b886d715261ecc55d881905ea13828b7c9151b4e24345e981b3188e170425e8950a2d32434489890b1716406c5708b3d0ea645fc34290f29273177449c515d813a02642e050f38b4e16a454991871575087610e86d71275406604d80972031433e13b8072a16f24345c59186a0372e2c7195003807200dc30d4fe18d223dac13b83cf156a18ac45385df063e312c2a68b290742066c0094f6b958a484a775c4a709b136861768da09a9b10fc6a680629d970a8c8d34ebba30e0ae2735c5a90199372e22886830bd533fe0d885c095cf139471243f7a32224321dac4e7085611c2154d0830c8d08363658a3080cb083453f82a90c020ed42eb869700ca183c51c81e111be2b9c51343b5876a0aa41fb8cff17260f549c0490f81d2150a1fbc20d149229d42e683b514f61ae453f89af12e6278c513872d121a244c485891717ae20ec5708aa70f3a35c455c846b08da243c51c8c8d23aa0c241d381bb1fea003c0578ca915260fdc70c490f841a29fc0328665121d33fe9c090570b1a4a1a1dac20d14fe0aa435080650769237e7358eca876b188c80d420d855218041da88df19fe175c34b860f1d7629dc360820d141e28d453b9381153a0fa473589371b96288a75dc601055233fc34b85d70c1e0ed41068601055233fc34b85d70c1e0ed446f8eba9d97082c5628fa29d774e041d293e11cd70ab434b85d70406415c253917c9ca32a745154e4994de3d5c3774e41953a285267fc3b52716237c154860119fe29dc51a934514e20c3c1fc85cd153a2914498892f126620cc69d883b11b6375c65886191cca143c235846d044a390472486651dd539261048a7713b6269c4b585690c1e4744053878b10ee125c31f866d23a60dfc1d293809c8328d44ed896b144638661878d291992060c0588a9699ff0ed446f8cfe9beb1ccc3774d1f96c6347a6dbca9d1465347e54e916e99ff1ca44858b3d15c60fa48b74b399a22282a46fc2a900ca2e4c1e883b52701180e244863e8953237c49943b5855218043508065076a12a42eb860f0416080c562917d1f46129c82b44a989520aa435080650c464fe2254c2a90d4201943118f6a876b0aa435080650c4618041da86a10bae183c25487631ef20ab456243b59672180a154c3b505524f62673c5d7095e4a8466e8b738b0a05a47ca4999875a39221dac999076a29dc36082a9146a29f43008a9d125e2e2c6738cff0412347c2eb8b730c1d347e5228a350d822a744998dd7219d33fe9bb8a7c99cf26641da82a9279e29f265fca790d82319e944877096e7199485c4b3f99d6139c47a8d3b10b526664cc82a9076a180431882091fe2175c3078665167e2dcc5fdca7925122d0a5b9c2090bae183c39486651c32243259fcc65146d1fc600487f093330ed44cc82a9167e37cc2eb872907d2242c59e87711f4a36dc4868b8b17820ecc8c5866518cd2cfe15483b5181e28ca4ccc2a9076a2664394938b167d26669c58a371452)) (q (ReplayFast.packedGroup 6 0x2f4c5708b3d1b4e45fc602927e819b01940668a69030206bc538427b93aa2a3c83741af8d9629f48c8892f0f761dc20c0c0cd14fa167c9588181035e288c1b58a3506120ccc8ed853519ba15f409684a7095a01cc09f8143127a23ac36e82fb04f650f412483e10cca2102199ca351446019453485c5148a4ddc491882f199e247441c8923104e16a42d382890c66276c4d3896b1e420c241d983f918ba391c5b886d702b201fc199880d20890dae5118a7d0b3e4abc34a82fd00c6093c15483a5055a0c1c3dd90e7104e20cc197910d018e08547de836a835f06042cf8065035e476c66e857d2596129c95141af819a4ac42cf81811b2a28d453e806514d2171452289db134e25ac144869505fa018c2d385a920fa27e41b88923124e20bc6d38ccf1e4206bc62d85c10d6e141403293129e431e9c79087b30dae4da21b8ce33206216a42d389db134e25ac1b887a712621ecc69d86d71f27089449d4d9591aa4aba0c0c0cd14fa019453485c5148a294c22781811f26288c6ca906f0d0a42526cac96b134e276c51a83090b8a3654491882f106e205c6678b130a3e14740f4878b0f56035c7cb4d959b2a28d27c9c0cd030228d45298a7d256229140328a6913b6269c4b582310ad20c946eec44f0b8a31a463686851f260dc4491891d105e20dc69d88391bb93e4e22785c5126224bc41788371a7620ec6eecb130a5636bc28e81bb037a24ec3b684eb240e061c6854181819a294c53e8a4500ca29a44ed89a712d606045118cc3889e17142d385a918d231b4661868512462ac641788371561330e2e2906f078a1e9c3d986d71676233c49791169677113c5e98b4f15612cde299852b01ae330a0c0c0cd14a629f4522806514d206043328c6c83030c640668a4500ca29a4529844f14fa17146348c6d0d0a0604498892f105e20dc5c58b130a661d5c0f093dc91ab1a5497343718b4e16a481889790f4e23543b842a984ee18ac0fc88ea8303167c12785a70b52377425392b70b0903360328569019a3c9415480cd00ca3c942b4818113be29cc523901d0e520a36486891312162f4c46d8ae1167a335442d895d058a139c4dc846b100e21d465083f9210619cc14685ec83030dc406680652562060439443f78792081418c834483033c944868bd31a9a06044869191121a2e2c518906b12162cf44898ae1121a2e2c4e9899f12c628c480d917f0b4e16a48188abc8303242c59e891315c224345c586e72322274c4cf8963203645fc1fb91db0302287c8378b36830324345c582310a86031c07790a903010fde48691910dce0fdc144890b167a244c570890d1716274c4cf8963143e406c8bf8b378b4e16a494d43f780e20a244868b8b0462081496480c701de31ec0c0c9170f3a24545e6890b167a24344e9899f12c60fbc4fa901b168a13840c5818086e303340328f250ad20fdc154c95f139e266c7918a3f14ca29ac394890d1226242c5c588db15c22cf466a885b12ba0b14273846b1372201c43a87530eae19dc33a8371092e0aa2482cb3712090fde06680651e4a1ca4489890b07ee2b8459e896f1356277c5398a4714aa335442d895d19f6113c59d43f7921a0fdc5c58b4f18f6305c4e9899f22d10fde1fb8a4e96770b140dd8fb7137105261029284819b01940668665029231945354149819a39d434a86650b3e01940a491db0a6a15f40b2898d9eaa150a0a4c729121a2f4c5c58753120903360a480cd00ca4d320a4c14900c60334319859f256208c43738b3b131a291c52a85c519f61ca44868bd3120a0a6c7c9832525dd3e4e52a8a470b8a33ec394890d17a6241414d891315c220ec2278a3713be26ac4b785690b4e16a46e08d0b8e32147c6d781bb037a24ec3b686d7070a0df43d6815b1f992cee8ed85350afa129c36f8542931b1ca4066898d167509262ef854d0492004a64bc1e12345319e00d85dd22092cee4a7898b137e45a2124c6dd262905260668065269a01b41448063019a4ac40a48249148e17142d385a90e522434489890b122e2f5c4368ae1167a2a9c3ce8ce51676289463388f9014e28dc18489df135625bc9448a9d06aa3c0436b8c970c2a2a5c54984431f262aea633cf810d6e319a59dc20520fa27ec59d88f9063a03a41a59289221d33962ee84af087a342c7664b3ba4aa3e02124c0cd02920a249588b3b0e522434489890b17162b8459e87570ea61a0c2d385a9049236541db89bb1296261ca0c4249929e28544c589bf04912cee1028729121a2e2c68e8d6905fa01b40318ce50bba12bc21e8ecd08d21adc59d414980da03342cf8d1b0e5224344858b3d154e05244d589df14aa28dc2e285a70b5215fc2be8d051c86155c2b39289021a0c3c54e81111e010526394890d1716346c66e92b105fa01c40328ce50afe15f40a484ad23c64c22672cd1d19ca07e60fc827505654bbe4b789ab148e295451285c5089e33ec3948dc103d22434489851f0a3a1e2c7be8b4f1d0621b447287a10a661a2406a92eea4eb011424352298bba12bc496510181c23ff26f3cb97145133965cb8896819b167c03280cd0cca1a549578729121a2f4c5c58ab314d62416523890514a9033603280cd14d64ac4394890d12162e2c59e8de719c941ce25389b49bcf29ac2cf824f25ce1d5c1d292131bce09fc13e88a7029a16145ca905f1cbf) (ReplayFast.packedGroup 6 0x15fc2be84a7095a390c56c86fb275e092449e88eb028602fc039855d04e245121b8ca450b3e0ccc529844f13b6269c4b582310ad22b1414485a70b520aa451a837107d20cae2e28771126224bc41788371a7620ec2f785330a5624ec05787190a3a342c0dd878d0656035c3f08fae86e3167c562833314a629142d485a7051216342e2844f13b6269c4b586910c661d4411886e70d6e1db436b8f810f5a1e4c03f8a930fc21f14474880d10420bd41b8883d107e20bc41b8da70bde17ac299852b0d1202bc7e2805b188e07a424dc1b301b10dc61548a35051229141998a53089e269c4b586330ad20dc45118309074e11fc1be884b04da000c1d38d29083206c409c447f97a6220c86c85ee86e30aa451a856920ae437c102921704c209c4187838506fa04b41d58b950b0a04e449e84af014e021a154c2fd0d22093c1e782a883030194066859f06664ac40c08a4d0b3e3f84517872912162cf49e185a90b4e1db4553899b139e257c18790cb23c2418c7df41818b3e0604199c69100c616242bf857d0ed233743b18543094e1bec36f93af079e4bca0c0c3330e52242c59e818086671a44031833285730a6c7b941819876167c2be84a70d22475439482b90b8a06044898ae1200624345e9886d107618cc3a886e70eda13ac36b85a906e2113c67d8c7d1fae0a6c3d6879315261f14474811286e315fc0968a2b1a522862199c7290572167c2e2818112262b844858b3d0b1e339461d8ac50e5224546d386910c661adc3b684eb0dae3e042d4915d158a0a242e2872912262b84801890d17a62fe4436890b0ea21b9c2b487ad0f262a4c3e288e9022628ac48080a7066628641848d250a4a110c23585eb08fe14343444333958a0a242c689170f3a242c59e82310dce415c102831d068a0d7c270916f13dd044e2e2872912262b84801890d17a62fe448a8da710da2d3c2278cfb18fa370429986890a3e3f1402d850d188e07a4243811301b10ae62cf85c50302244c5709003121a20ec48586910c66270c51d8a290b4e16a415c857d094e475450b83091a4a0ccc3b683fb0c2e1e4c43283b4866715fc0968d28857328a44858b3d158a0ae49f6877085730a242d485a7138617144898ae1200624345e98bf912161d4437386d70f262a4c43288e90572285c1848d25076a3f145f781bb231217bc260868885731b5c3b68289138608c437383251cd50606348824f1ed60f3c17e827703f24bb43158900819b01940668181066629a48268a7c83030ccc0c080cd1aad06060c0833300ca29a42e2891f126234ec4178d4d06e20ae496a88eb0dee241215cd2b100ca06041998a7d123e24bc5c58a690b8a24c469d882f1a9a0dc454782b90db61b7449e81a3248d0ae61f092b100ca06041998a7d123e24bc5c58a690b8a24c469d882f1a9a0dc4547849b11d60534569913922ea2e549a784a70a2e0bec15c9313005a288a547d1db0eae1a5417e83a50551247e1998181019a1dbc3b986b707c24b54482cedb245a23ac34a8e75095e476c84c48419d6a285237bc3db0dee052c124449b8bbe09fc580831f1d9e1974256806d0cca4abc58885b303c20cf494f4371895e33940a2858b0b050cce0668d2a857323548ed91a724d601cc1cb8cdf123e018a0c0c633019a01949588569030225ac4d389db14d2291453e8a530b8a3c9c15c8a2306e224bc3b787730d6e0ccc217ceb514690cce1f08a5314fa2914636866506650dc622785c517a62e2c5898dcb20de0f140f487a70f5611947be849b11060c343c5846b085d0ae653e8a53057218f451a42b994fa0ae4497876f0ee61adc1f091a70d260cce96a922c857329142e28f27089e2f4c5a78b8b1626372c2f581e105360ae449a8da70eae16ec29983a5018e0d340d9835f13f10ae64ed89a712d61dbc3b986d71d7506060668065256208c4373818105720ccc31985c506e221044828a2b1fd228624bcc1e9058124162e28f27089e33ec3948025121a244c4858bd3169e2e2c80d886d15c22cf463e8fd720061dcc342836b12f22852420c953131e270c5148a170e5224344858b8b20362cf483583c523a10ae615c8a6b0e5224344858b8b167a1dbc3b986b707c23b6c96a88a70bba12bc559865a857318cc11886e70b8a0ae41b8ca4714aa289467d81f125dd0ae62e286e70e522434489890b122a2f045e98b8b20362b8459e8da717f245fc8018c050ee63c4c42083711432385483782b886e32cf43b98c0517a6171467d837118f9210693f8a3a86e30a6c8c5436b878a07a43d38f7d1a4a06be194852e830303340c081af0e52242c59e92890ee506be0c080cd00ca06bc199cee9145d06be0c080cd0b8a0ccc7938729121a244c485891517a62e2c80d8ae1167a369c5fc917f20061dcc78981af145641ac4bc41af8ee62f4c2e281af18f90cce0c080cd1dd228a20c0c0650302291c52a8729122a369c4858b3d14d624142e28cfb0536277c4d58633019a1b9c793876f0dae3d7434488e10f660b2601785ba83034ac446a80cd00ca0604394890b167a1dbc3b986b707c23b6c8d3806f24de177496a88a6830303342e281811e4e1ca44868913121624545e08bd31716406c59e8da70ee62b843b782c91e262fe48018e1521520ae20d7c6852315060606687291476270c4c785c50dce2434489890b122a))) (q (q (ReplayFast.packedGroup 6 0x2a040328a6d0b8a29fc4b989e3183e312c51c83ad217232dc3328ec30d061a141b585270afe04b481887a70f562aec40287c310361bf45138f3706123fd454d8fdf05811bf62be84a70afe337403192950dfa195c2a1890f0dbe4bac471436b80ca03345368a811962248c51c90b90d0a1a0c1d6883d0b8a29fc4d7897313c615a452b91870f4e1eac3ed87f70c5e2924118844f19f61ca4486890b169e06141b581f2830b000c18a81bd0309312e03280cd14da17146588923183e092403280cd18b509265698cdd11c609fc18f8c4b0742066c0a28e750491307e5408a6d14fe316c5cb8c1f147132c60668bb5976a29fa62dca8114fe3b0c6324c1f9502307c3328e7502e61ca44868d9119e2289c0f08d32983f093c62d82491756238c2568c1e98b7052c62d853504ee18ac1d0831f11c5316e0a58a810e5224346c88a2706322ebc1d0819f04fe238c062858502e635525d5c249244e238c5b8c27d0c552a3e18f83a0932309dc1278f810c56238a48fc2d7073910be2c48c5f051b2b643b18bd11a62059c926415d9cea1b74771411397a62f5c7b18882819b0194066815d02262914538828d0b1210bc2cf8cfd126224d43e98d3b1b4e32c42d9879f123e018c9d592530e0215246ad910b18bd247e2cf853d0a86158406389f9036616fc23d811a8f3f1624897870100c61da48d2853d0a860f442a4856101e61bde69184e186421c8a217c0cd051a16240ae811314e201942bf857d161a04b47aa87010ed20e942178a3523d21382217c5890afe150c29e91a5076b15847d9428d82ba044c53892b1148a019453489db134e25ac79280cd0462294c22783b5051a167c67e8d53126224bc41788371a7632f45898eb7196206ec332867308d610bc37b8a34885f276c4d3896b085d0a3603292b102ba044c5228a6914a6113c53889db134e25ac7928231051a28d42708931125e20bc69d8cbd16263adc6588cd5037619cc23586f7967607cc6d787f31f12220a270cf6914690a3603292b1019a0574089828c885f469459b8a22851b294c52283b514d2113c53889db134e25ac118857f028a2f448d28a230f7648440f8828c876b294c5388a4514d2276c4d3896b04622b1414487bb051b113c792895d242224c4497882f106e34ec65e852b19aa2cec0c0c1bb1b5d044e032815d019a4ac4089859f283e4ea42cf8f250ea21b9c0c08589225e1c0403191a50ed2150c1d291f1018e12d4394890b167a0ed439489151b4e3c4c4858b3d12262b844868bd717a633f45fc9003143e412c5ac8335061a1dcc3b78c0507e60fc43cf8a93202225420c0cf2504620604394859f12162cf41da89151b4e244c570890d17a633f45fc900313a6293c1468cfa876b33f452041818ad2163456282890ded044e0ae80cd256201940898181076a2994394890b167a4d444ae43b586de1ca45328a3f1e46273c7928569121a244c48588db15c22cf466a885b19fa257416284e708d626e440388750afa32842449083052218fa0c0c15d03020ed43658d1e876b05740c08065256203340898a310afe2c3409687290e0224343b4883b074a391a0c0c0cd00ca4ac40ae811315a606042bf857d161a052c38086fb0e0e1da41e791f107220e2c3949005093e242c59e8cfd117a50f4009428d98fa199414d91a5143e3d7459d4181819a0194958815d02262b4c79281810afe15f458681451eaa1c0429e8543234a15840794181846215a40c08729122621b41da86cb051a271c2278fd6876b24345e98a4f19f631f414d842e8303263c394891312162b8459e818082273c9411885690b1a2b142c482890e52242c59e86f702260cce79193c2822724546d3890b167a244c570875104621b9c2b4900306663c4c67e8773180a29045278a3102262642199c90b167a244c5709003030213844898ae110da24342278cfb1fae37041da871920062f4c5fc883b14620ccc2d385a9064a342a37bc72912162cf44898ae1121a236c792836f0dee273c7918a3f14ca1dc495e861719fa169c162846b1372201c43a8905a106328237bc9151b4e242c59e891315c224345a78bd317f2400c2178f1319fa29045278f5d089e33ec59d853303c2287c06392c8885f244c570890b167a400c0c0842f09c3293c4e383b4885f244c5709003121a2f4c5fc886d169e113c67d8fd70a6637040f080c70e32442419983b58d960a32199cb4f089e14cc50f8b3b01aa11fc154c50d0f4649d20c0c9c3148228ec4ae885b19aa169c2d482c50f26219423883b5089237020aec0cd0ea21b9c03286330d22018c0c084e114d229142e282a9066628d40ae842f126224d44138da711d6288c18486f71756294a37bc82f089e2c4c37b85ea91d71a4403191d5225a1c1477546f78536269c4b5830903d2205c7be88e11eba1a22217c333085d05762c4815d14a50cce3488063107e1bdc348883f23e50aa695884e1148a01945348181019a1a441998a53055228d40ae842f125e20ec2bf857d025a129c8ea90131445057622789db12d618cc3a886e7158a0a2475a8931125e24d441b8e831b4e14cc7ae85bb02ba3dca154c2a91ed520fe56285750aee149237bc4a709b21c143b14525879e09dc9cb8721074113860c08d2a86e30ca462141138f822214089418180ca060453480cd0b3e1a44958837119ba) (ReplayFast.packedGroup 6 0x113c5a34bff889e2ffc1828d251182226c5898c970a5d2ffe2278347068a031c0f08bfe9c5b073401f4b33a28a00b431083330c4e1c9488287450ac60f740df894f137e262c5148a151b9227ac2c0905912450f763928ead1c5a390c2c2857d02d2346c73a83dd041e2ccc8be5105a20a1562716c7251d5a31d48f59337127241cc2bf93cb094e346c2ce81751c59451601686210c4e282451790d9a7f64d62199c333005a30ce5e590d924150cce01686210c4e4b7c9cd802d0c424b7c89c8f250496248c48e882f1a762cf461990030666451452093ed12b945166388a3113a638d48bd849e968f010c1fc8b46a27329545158a4f149a295c84a866f1e15445e58b8d8aa21f0064085510b87f228aa882c55521b3390c83950b994821b2c5244f239e4629b284aca4f0d96295a60fc6ab183d41ce2be91b50b09418e3ce871aa09b0f8c7da4d5b81ae356a823c8d911e1404e35682010c1d4046562875d0416183a802c4fb09652e765ce87689fff33a45064fe999d2282a142c01b050a4a727f0c1b313e92aa61f18aa89fbf059c0394fa1882a105c15b817b1f412c7658e81389f9b171450e4fbf874e2882679c0bf19e61614264857e96e7337468d84af19ba2dcc6334fb78e4217e41a24f838bae3e0a760c5cd1d813ebe25392728a9b175c2a64f89945613347724f85843e27fa7c1c65d104a183a7c0cac50d5244c27b4ce750a99127e2e28757124620bc6e5891d107220dc2278b1318da14ac29986850e3214741bf837d02b206f424f4f638aee4aaa6c8c7291b22243279bcd1b24e10d3e30d834f1a4925d64ba8dae9b2329ac6c88a1c9a93006400d843b1a913c866748a089def004c93c4ebb921a2e2c85c890d17162a6450a43038bba12bc1814b1b963633d274bc7231ba305346e8862a9cd7177c32e81db0e45337e0368cde86730ce47514de79bce291a70ac1050079365636286e91f062a4a6adc0cf1391355e33d8b368c5316243b38763079a415c26a84cb00cb4ecc2a1402d80ca00b43144d559dee11c2676cced12b934ce38c87e69a1717146854d23953e163c68fcac30ecd342e58889c90bd5339629f853d1f66494a65bc2770c55312e2c691f10ec92eee33392a51aa62e6c498821505c620bc5dd8254983f16343b14a9b855a0aac12a494d967a2e823d2ca9f0ed11e7e34f809305ee46e4330870789f61b8a382c1451d2e49aa146c20526e909268ac912c844f081403941dfa376476a0c2c27f03bd05264f58f8513ed03364f58b9713f500b6066802d0492019453f81850b12312c1d2828d0e021c140318149144e412c1848a3923e23bac3cf4149805a06142c48c4b051a1c0403185430e0e4ac412480cd02920d0c48791d501de0cfc9d985b10b66013412a84a3244e089c01f428d8b120a320c2c0cd2562292411882490b3e019453685c514fe26bc4b989e314ae113c67d8729121a244c48a8bd310da369c63e8f5f1eba0a6c3d387ab0f4a061451381e91efa310c06780d51299061603280cd14da17149588a4914fe295c124802d0e5224345e98c7d0b3e24546d38f5d19f60a6c4b989e31ebe1eac3fb87a70fb620ec1188569064a05240f98a39153606141d28c4a95372a6c0164149805a09241e68c1f158a15d42bb81490d521492016c0cd150229fc394890d171600b49f14c5b815e036a016c0cd00ca29b412492b114fe1ca44868a810b8a2f4c3be8d4d1716316c51383bd196e29d42d885b3244e0bec36e827d005a1c3c7ff865e98b729b42cf8a4914fe1ca448689151b4e2a042e28bd3199e316c83e8cb19a4227f262dcb8b169e29fc540897313c6295c7af844f1b22348485487ab254e14cc3e18bab8a3e0362475c5b10b662eaa2b3cae11b15127e3d383919efa49143c242c188d22fba154c69320e50926066806514da171416082490722127c51c83a514fe159c51383090e563fd448680c717a62f5c6a691df0a860aa22b3c0cd00ca29b42e282c104920e4424f83a514fe415c35380630ace150c07789fd0e5206cc48b879d211e105a2b3c2490582415c066806514da17141c8849f0d4e018c3b1870509b20f541e991b7243a23ac1d28a7f14ae18bc5248e43089e33ec0f092f50afe159c0968ffd018e310c38c91e4893f29fc2c4858d158a415c14482a887230b0412483d1079e46dc0668ac515a6238c8f880650afe15f458683910716052c317849f0df61c1ca1e922684930b041248a9b1897312c3b34a9b819a019453685c514fe1624562828915360aa652b8729122621b44868bd7169e28e44d7897313c6289c1d383091a7225f46468eed208e27240f48a4908fe0aa459b4a9b94fe295c394890b154e0a2451c8a6d0b8a26bc4b983250c5e2924118844f19f637048478daf03763b92124c2c1019a01941248149183e2a6c62f8c4b8e021da254dca5714fe29d4395890d17a629b451389d50b8a26bc4b989e31535307e8d28701225d05260668a7500ca29b42e28a7f135e25cc4f185890b1a2b142c78a5705121ca44868149144e2a6e92b8a488293033452b806514da29fc394890d169e0c640a483a105464b240638a9a8293019418c814d029218ba54dc5331323113c52442498d22092456289910df61d92160c0cd150232c44918d1d05811bf63ab8a8086d7347454042c19962248c426883d019a)) (q (ReplayFast.packedGroup 6 0x40340c68c7096670d841b18b329e9306043bf80a124853c6e7da836513f53c161b289fc96672ccc5cb8923125220cc3ce8fe719d2279a666c81721cd31c652b8b1ba1b2289a4f0ceb51e0a24ba24fc2691b5d06060c0899487bb3c6c75a42978176059407a41818e4a441468d8ccd237a1d0c2b18181145628dc5178a2918e231b45188665052e278450a429798ce1c947568897063a0d1c39193cb1cd641ca0c0c5630ad22c6c14b922d0ac60fa40c08a6b26b23d244f94181999a158c14b83250b8a127c4b789ab13be291c4fd844f061e30cc1ee823115be20bc41985eb1626432c14d818095bf06cc1f4884d116e24c467c841b06ea17041fe8a9d07520eac15e850d15790f763a183dd2735127e6668d1b237a1d0c1f482970e4a0eb45cb8ef11246247436588371072305c294837f025a127c75685851c8612bc8f593cb007a0c747fd449fa172267c4e9849e8a530c1438c8adf068d0a5e2b18ccd0e861b9c52a89c71326293452b913913de0eb45cb863d07d23bc41ee81b3124624a427585a90dae08c4417879d0f66106440c82f5052e14a2922c3091f7143667dc89fc93c327845158a3713d61604661cbf5127d27869228cc315024a244f04cc3861216044918837182e3ee44bf89ed136627f4661863c999b028492187250e8e158c68d856921b228ac51c8a37145e28a44f58c7118da28c43328c67199a0d846f98fb9142933365178d1b14020d9c37c8ead0d6e083c44b8709063a133c66650d9a1b20d8458dd00d0b8a491458d8b1da11e27f47da8a2696370fa458d89fb1f6a289258dc3e91be616041d68923123a24a44138817167a20e43ce851f12ba0ff43b8837d06fe33d458d86d7208a3bb458e524594aa00a652b89ef143216040149028a1b3491486c922d950225cc4d789e3245a29b286cd0d914d628445238b4713f5436692390d91411491e1f485c5075a2e5c4918929105e20cc69d879d17f225048019299093d491652a8a5707c627bc7c48bc31fcd490e3928748a42f171490b522da11e2924177c3ad093d0a3626b84cf0e25028601680a1051a0bbc2c4873f0a7e15fc29e816500c62a7c9ed5217889e30ca850ca1d0cce287a808d2bb14a1246e2c68ac520ae0abc3b2428d814200b414686250c42180439291050e7e3de454d8b0d074a2b141568f3b123642840df8fb7940227145184bbd8d2e2ef255bca9b20221d847db4a9b9ef2307c82b428d851a02840168725156e189c4ca9105158a1d1439f8563240e403486f86c1153648465158a1907c627bc54e83a71615481e52891c925752ade0168725051a44142b18ab6a3cb289c5248a13217627f2806ca2f143a29b4526900d13e5437e5138a4914ae27f472ac44f0a2603540d98bde95932b247cb4a9b809a2a6c6e4ca291b6f285c9f68fb513d92a6e36085c50dce113c8b886650eca2a6c10a8bed119e2b845a789330a66390406a8148956f2adc9474c33a08214aa55bc5c5037e3d4c5158a01145237244f5844f21761c645ab428d956e00b41b080a10e4a2654882858d0b1e2b142b1905705192b76524917114ad2ade01680a1066618b24ccca7b271636da48cc667156d0cce3bd90df158a48020ebce551331043e48c910c814300b4619802d03ae189408792c1021e37cc016872503ae18943008333263e4c6c0df8f530e724d842eb86c1140228a4882821f0a26158c7f789eb0cca2b7405041d7805a30cc0eb4e1987c638628c5c1e91f41075e0eb8995005940d62279034932b1c942bf857d1c864cda39cd3d314f5075e0eb83330ca74b6c99c87390ea6194c4928a67147e265453241d783ae462a8e8c2db045d37ee53c86c1150124b653386c114d9053e2c2892d01863abc0a741d7805a043c1998d1b22da1c9488287450ac6075c8398e4323d603f46fd91bb946e295454091b593f628949448fb49bf737cc96285811bf6248a839c5df20e647ac64584ff277d075e39291050ac601348b68c670e46075c981917d018239ae72191ea83af076c0e88e6b03ae198427d825505a61b8a665cccb143945b626b86b49d57176c75541d9863639b439181d91535043e0168c33021d3e0e9c586b914e937e60099304821f00b408786251bf2501c6fc802d021e189419984018802427453d4401a71636dc7c18953138628ec5148a410cd20c3c2004f83a71636dc8b68f82a3471ccc6c14f839de228c26dbca6f141a4b4c6db4c239846185a6fcc02d021e18041998ce78bae1c948828ce726e61c8c2b1924318b247aa6eec6c11e152ef62eb860f2542082c101917d095a2ef46e68088977b1b8c7c1410f821e29548c58a47046229ac2e2833314f22a0436089ab12de28dc192830f1bf1043e19992c5021e299c53686c11de229b2329d339031a2ef46368a42821f00b48c5836104620ccc96287250ad244142b1810f031a194c4c88a56821f17141928a7b12ce268c4eb8a51148627dc2278c6d07f20c3c6348ddd093e1a143b983a5076e24c449a8bff0f4e20dc4198da71efa14cc2dd8223021e0d728c5c3330c5945eea058a80a2d319e40c68a5722d229227f7cfef0ea526664cc8a04a2d34ba46fb4b339666248c5cb4b33a6de284a199c02d18662ccc0168621146e0ccc31381bf0e4a44143a283dc966700b46198b32a2b33f9c8a2cbc319d1325e69f835a968f) (ReplayFast.packedGroup 6 0xcae36782252579053e17a8418822f1a3c2a640a194aa321450c4083a16a1602014c0a10052100408b872518ce092448d8ead220a158c3a189950ec21d740a78975065628ac4f58a29145e225c0d9844f0a260c74041432b8052045c0508c6712361c941249105132a2b144ba8d150ac6463478a8725220a158c195408381062f7a195c0a10d822a744988935106634ec6d3832b248a27ca195c6c1153a24d46d389331bae24c469d886b106620bc14480a10ad217145fc924317e6400c5d1844f0a262c4c6a2846d090e1bcc2d4823706553c564f787330d8206cc2e08e5597ca2a724bac029022e02842008c671236345439291050ac60c945198a5114ce27dc521844f07d217144eb89a312ce2654562830f15be30cc144882f10662c4c67489749a2b00a408b8c67049202842008725123644143a185631d5a295c53d8a6d1492113c28989fd0366345466e857d0afe238c05f8e6a9a2b09243b0875d17be053c063921d068d319e05080290802045c39291051dea158c8068fb71a2a424c51589eb142a39545144b4d836603542278bde96770fa436085130ee22cec49a90c313d1053e2ee8cdd095e319c391858f029d2cee36085c522e219ec33e844f0ee22d34498892f10d63f5c78a8b3aa1271004014811701421c9488285631f6e345477a900d132a06fc5628231051237cc36085c5153a24c44998937105e20dc69d88171bae1e745fc8bed20062e8c9089093089e2c4c2f581bb0cf62cdc6d75093942e40a44f64fb78e4a44142b18b1d94ae2c7451c4ef58bae1a5c30490930c15345668a8a329237175c34b88df0c15127e1f48a9d1dea34a208bc9950142246c671891b022e00a43ae8ac50b1a028424f820b2289127e48d811700522b1420080a11e4a2b749c5849f145628bc89f8a32893f2b749c5918d1f6e479454e89351b4e24bc46d89311a7620cc79283250512127c922c1b30b82144c51f92438e4a2fb45f9821508d215543a1804d1282081412d449f905e250c4bf89f513e60c3c37c866715fe205c24f85eca3cb4e2c5278a4d2347199c8d14fb7a7162a7449a8da7126220cc4978f2512ce275c52889f714de06cc1878f8f022216ec1aa90c50b4e2a5a56ecf2514da29d453d8f830cce2b7268ac3e92021246e0148ac5022e1d742c684010142246c68a8fb7040e451630586110bb2117a68acd151bb30d94541491b822e00a43ae8ac50142376448d82071f6f4c6c0df8fb71429246e48d860a961b0fa4676411780522c3401480a10b1a163c56281171ef22e4c1568c3d1237184408fc5d918a9045e014858d0802028408b914506c630dc48d874f0e3e047a8a2cd1506ca490a08bc0290b1a10040508dd91236415c8a290570eca199479291b5022e266484e938b23ca1dc48b893eca3cb24c449788331d06113c4a051b5a5a2295a8a2c361252e1c7c3a450bb94ce28844fb8a432176283286fd1e514d937667928401240e403486f938b1bb228ac89fca31145244e633391709bb310049c58725240e2a74498892f0fa634ec46d8bf308d24cdc8f5858501fa12244e08dd89c371dec6fb8ad883031dec7bc86a103021d8c2ec8ac5055a0aac710927d0e251006014877b014210046fbc58d0b1e2b145e8876519cf0aac5b9c71309ea145a200c77b1619060660f86a11879030e3ed8138805300a4061836116e60604a0380c316e60604014836108010606673818096e70604050802901860d848de9407014206040618029227e46f4926836106c63fa45a8c9fd211e284c8a28fec818700a43928e1b127e030c3a19104927f29546fb8a248187060405087250e8e158c49f85d716e61c8c58180c303c2074444b8b511159386e0148181014244e48da87431c3546d6050818122721c943a385631c8224fc51b91b514a924fe720893f145627bc52783ad07d23c6e0d98cec821f0ef410f82f3021d386e70d8a3714aa289454092c125123c6a70dc0290e4a156407e8e1b06ca4c6c7038f529c3724fc5158e1b143139069228a5699cf2dcc4ca8c5519cd00a60148725030202843a48e570ac601343bf91bd1c8228dc540901d153a24c4419924724ab33a45084e418142060472b8563009a1c943a480290efe46f4720924d946228e492383ef261a2572720c0a10302395c2b187250e9200a43bf91bd1c823fa60269247249a3fa45e193f0a49b1b2c7784e418142395c2b18ccb13f9030e06180c1172a11d48f540298e4a060405087491cae158c014877f2272491449f91b5146d24fe9228581124624744948837167a1e749f886cb1c823bc449f89eaa48b289c5408a39248a27f2916cfb913ed00a652a8a2b0142395c2b180289a3b347429451498406452289cd139245936ee10f8dbb10d1491e10483612292097c12d82fb045d00ae4f489f713ea00ac4f3522d8bae1a3c304860b266a0a7a8dec5d70d1e182430593350416080c8be51398bae1a3c304860b266a081c0fe917ca1b3088c7d05093a66a41ce9e288250cc141361b287489997332c5cb4fb5903e17020cac5d90c1105de0bb8195036d3d268a292049bef28dc1d3904d13f60d949aa4ccb92521e748ca4c71905e20dc665893f13ee37dc4f64b33861e424c674418183023d245998a3714aa2a049448c71258e3c6c5124c7186c2502a599d2c516664b1c1b28df3240e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x348c6cdcd9b0f2a1c9427093029b371d442578c750cca49cc66e85830b3e3afc0a2827d0cc60b7c6cd839b060a20fc58d4d9b85620f7a6c3d30325aa05345ca84750aaa156c2d98ca504fa4b3c31582b10d69348e23187510efe312e39290c8907f1d4c4a6891c8af309fc4da865d095a390c37182df1c021552233c4d508cd118e0b7883f22f615e428c8721189605342318b9507424b346e84c4b8bbe17744d888991896238a2bcc9610a321c9439183052176437c2bc8321063e2264625d409114d258628c87250ac6258241fc16f1b0e084c5358a2514f227ec06a81b32072291a109c2130a33348c62544638ec247c42539174842705bc10985df0bba1c940268463107e1d0c764814d172a14646458d9b0ab6155431581a104fa329241fc5df0bba1c8441f814d172a14646cd862b1ba20e7448180930b6649a412a4d9b8ec247c43af8eea907f1c94764803f01121cfc18042138e4a1c8c18f883f0e7e1d0c026825b1206084c036869f272e1e7c8dc84ad215609726c3cd8714d628944b78a8113be26ac53c85c51bf649fc5234d878ac61c9485f8961907e1c8c75185df1d9204140a6855b172a11d241fc31f06423b242bcc4af0af22a7c3ae90988af30c0c41f8d9a82df1c9461683050af21dfc0b78a1914a2295452b86c1077a0fbc6a08771099a2c2c90c89ee82df25842bc877f0e4a30b41828d8702de2c6c91689ff26262882916d22d13ba4c4e360821f07de35020b7c725185a0c8418f85d70ac6013c3a38ec90c0212bc21e92a126263e540b7814502e616142a781229b0f25842bc877f0e4a30b418292191636361c5108fa5142e27a41f7851325a706cc3b88be50b81361e91683ef0d82361a4b0c5790efe175c3928c2d06420c7c96988f9150229e42578dfb262616740a28585172a167c98f941117424864332893312c2284298fca250e4a43b44fd80d50366291c2898bdf087e151c21e53138bae4c6498985828af34b4c2eb869723e215e43b4531588b218226a0cd410ee141068208c7ea62705147ca530d84124a5a429c3ef1d0e1ff454990f3157624a40d883c110a5053e1f78771168a3a1c3fe86d721e62a4c03f8929157620843ce81b10782053a984ca81203a4bd2982c3130f154bc639d8a6ca4db4e2c3bb42a98632177c13f92f124da1b6c009814b07420aa48a55301829a374457b8584a5f31be450252f594d62a0437c8a10a5e31b7413e926ca5d706cc4fe4cb79d96083c156862a8e0b0c641e68705196e3a3404492eaa5df3ebc0394af7894e452a35ac6b522da2bda63ac4af26324a849e2937b18e94bb639b8722a5d7021c2054705958a469434e8704a0cb176c2ec801d117a23e48328898830b175c18c820303094ba6036820b16094b9e8a58073028a4232466d2fd119a344256ac36315a94b4e2eb8699094e4f14a08931926f612742c2814d28252b5618c914b229a0d1c10580eb00e5140e34c926a84f30c6454d83cd25a609e43ae858d0b1e2b142818de1229a05343158741173e09bc9c8861084f30f348d28b930d561ab40a2926b173e420413c8ad508154b4e2eb86970a064b4630780630c154b2e1358f4e8af32b1413b9397270a15e41cf52c78772207a95dc6b703024b1c53d938b0bae1a5c95d52c78d6e178c35c86c11f06495c2eb92bb8cb6197499a827704fe2b1a95bd08905054ac61b38748a557200454052a787d60bac20d529d8a264a72951cdf7225d4a7e4f189af12e629ec3d481eaa53b1ea4379529b8c423be2907c307241e4522639c30718e54a562668da4983f3de460f91f0a50b1ea43ce841aa4ff144c8b8867b0cfa2ac467fc8b711ea1bcc20785a90b4e33fc3d4440f926223d445b840f0b7d2ac622785c51561103e3bb840f0de549f667f8abaa4f320dc3e988270091312e6258762881312bc2045275895e198a939cd1b22d93e063bd8f81225d49c625686db1d462c04045525b860e0fbc8a48e8706ae1dc45a280b31e01356e6ad832ca29320044918307102d3fde7fb8a989ed312b49958f68a0ff12bc13f808692374f1c52b48df8c4a41fa167c2092292096a0c4c69711be062448d425b84be096c167822e9df3175c77c4d1d969e2e2c68e88829ae735cc6a2525794da1a5c53a520fa41e432a922cc7313e548560088015242925f69ff897ca4871ae489c52378022005400988b0a4330d94727521580262402901c6b9149d06063108180a09b1dec313904ca3cf1e9c3c280cf065d0f9e1f38d28a3cb035c29651cf8cfa07c45884153802e054a653c099194d149634f8524a38f17749ad518d86be48da8aac51b0ae53e0e3738f82a16b018485a4c57a49e315a4bdc1b112f52eb62758baca2a347c490147058e0a01ca82fc14d20bd449604d912482a7479c0a94daf804a36ba846c3192119430600a90c0994f0084653514f863248628a2c071239d44fe10f91c6a1030c6484048c780e2231a88ac53b27b544163929336a1df173492d49a586122692664c30719913d2e62b8f4a82bb01b40ae50c386124ee285ac2b12429424e38e925c9d9f177c767501386de46327ebc5db20253f062c4853c95cf12e45734fb781224552712c4b91c493c5629d91509a2b0c648a74c6788664452030c2b100c125d628585b88d9f026404d841c8a9b1a5c7e0417b82f604e2200c3f121dd) (q (ReplayFast.packedGroup 6 0x158c0268725220a1574085808d033e0e7c65a88c71206024c1178b1481ef05bc01f872501ee0bdc2cf85b30216156c2348add254a24c469d938b06bb3c9430b42f78ab2118c209810b0b0a15fc0478dee81f34c8c42d40f7807e05bc07b8a4d14a2295c52790950cce0fbc9b689331bae37d207bc16f007e03dc07c42798cce3442128c6f9141506de7c18dbe81f33c94392862d04f21d349c5836307de03e42cf92a5126220cc69d93d10c2e2d6c64940f987de156407e80f919263e141ad40f9a716382a07bc16f007e3c941b787250ad20d9413c938b01ee0c641e68e6d26161c8c94b8ec90dc203ac0f08205083e03f456292e7236e469425a859f0cca4a940db8931125e24cc417883311b6375c724864107de03e45888a6681f31bc437782f109b6125c43e880f21062c240e3835c81ef05bc01f8f2506ca2a0c13c938b0e4a42fc2cc80f70e4203e400d843b086a10e4370855501fa167c75f8ec5254a24c449988331bae0bdc12886651c920be61f782f885ef2b142bb876104de0e82128c76909b247c207cc72104f24e2c2cc85e103a6077407c859f0b6216cc9528013191624c4499855b1066375c07e82f704a22b142bb87610eba4e8484442519e4a160c7378145036a04ac128943d07c20e2c3b486651c920be66498a21142e490c50e42f78b3e4a9449888331e4a12242bd81b7074609141f08c92848b428451040f98aaa15646918475020e1d84048840b073503de9c5836515061c9485f8f250e460c7c76480f70b3e16cc75f92a5125e24cc46d8dd705ee1994722875d036e392407c90b309121904095858304c20944122839505c10bde1b282f90b1e2b142bb80f9036a2bb417b8387049a04aa13ccf2514da29ec524924314e906de9c592a5125e24cc46d8dd70c7e392207bc31f1d9215542ac8d23086e11cc0838ca50b1a2b148a8875d0b0a0bdc1ca8368807f05bc3928279007e17642ed88a91d921d7c0db814d1432295c84a80f70b3e1dbc498893710661e7494a8725029a03dc2d885b3242a27bc31287470af20fbc8ba8cf709660e943558768915300fc2ed85d90e4209e40b787250ac617d4454858d0b1e2b1462a91f117263de4315873f05461842454c14d15a645d42d8854b0966031403780fa907f081c30845f5917a0074471808b0112021c45488b10fde06cc289859f08bf16fc5f28cfc836f00fc2ed85d904f205bc3928ec9029a03dc2cf85b10b66004422f875f06ce43b472b8579212617d407e8769074a06dc5138a13149227f4183821f0086035465c475f8e4a17642ed8ec9020a424a22fc72502de00fc2ec85db1d92053407b85b10b6600442cf872104f21894754874706ca15e48ba911908bd15e6562876104de18aa22fc14d22ea1da46a583a507a2184407d81e1018a03f40db8a2713fa35ac5f18b0e836f4a9449881b7060e287c4f4822987de3c6a0dbc833238503de2aa855919e613dc2c2403f82de1c943918305063e0c8401f8a5114ae240484a83ef0ee2350449984cd1bae189435a875f0cca37d201fc7250e460c8418f830504f205bc01f85790ac603dc22f85b3036e233475f82291726163c41f42298b3e08a44b0873f158a15dc3058aed03c20f845d848cd86420c7c45e8d1511322714471445f8e4a26542c691511ef21cfc7ac930f08be161421891048af300fc392872306420c7c182827902de3b242bc859f1d7e23342c78ac50aee2e4c5768b7107c20b441c381e117632ec45138a1314924a444fe4bb1a4da24c449a8d3b1b4e500c6384b7182de00fc13c87250e460c7c19085790b3e2dc4466c7250e460c8418f8ec9060a09e42f189610cca2e4c0a28583086e156c07e8bb114f6284c92b92bb11992ec69c58bb098e3288450689c514dd2ec66b183ef1b552dc601f804f0e4a1c8c190831f1d9209e42bc8ebf0b3e0c140b7858d0b1e2b148a8857701f2065c137839f02460f8407e82791b5649b453d8a1314924aec1ab8ddf1bae20d24b0c75f05f30be43b484a323e115e63928ec90aaa15642318431086e041c7ac857d0b0a16342c791511cde06d47bc874124c900fe3928723064209e431285790ac603dc01f86b5132a16cc0db875f172620fe1e8913c8ebf18243b4845923e11ad62c78ac51726081c305403f809a1894190831f060a2c0c68a803f11c60224454820707de0c047c68ac50e862ec22bcc6250e4a1c8c190831f1d521d1c764836501ee118c2d981b70216156c218860917261d7c3ae913c88c715542ac84370427104c2c2416f8e4a05bc18c8ead185a1c8c751870526064b540a69301172a16cc00890f504fa18ac8a583c9094e1ad432f416f82de118c5268a511236295c360896104264be2231c16f08c61d4463885790bba177c9819197107e37447508ad2907f05345ca859f0b66380400883a516e115e60b784630ea21c942bc85631b3515e60b78c7108c61d443928c751b0e15e43329273107d348e2aa8e430af920fe8cb883f132931d6638816f08c61d4463a866524e633748cb883f8b3e20fa638c4630ea21dfc0b78d230e4217742ef9303029a2e546458c710ac63bac2d9854b0022031413e927b01f53bae4ca8ea11ba131c60a68b950ea21c9485f85550ab6167c2d98ca504fa18ac1d28e01144e29b49558c71124538066be8ba09a47118c0b787510e4a) (ReplayFast.packedGroup 6 0x8bc37f825c805700ac05b8189070e28e48478a7b14263d244fe4387816e00ac014859f23f624c4419835d031200ac05b80290b3e47ec49888331266375c4a089351b4e1b0428985bf1bbe06cc4f3435d9ffe28ca142ca010df228ba0c4c563016e00ac3928285280a4c6c53d909d06c61d3431685d703110a1605b802b0052167c142862d19c647ec4988833128220bc0fe928f089e06fc9d84285805602dc014859f23f624c441989411266375c0278ec50ac610142d9872506ba30e41b1877f1cae18047558bbd156e26642cc938b0a261bbc379866505c61da48ea83d507a613640da828502564f2c094435d805602dc014859f23f624c44198941126a369c6a2873883fb442c7c441498fe607d205bc02b0052167c3928569029202dc026842b03fa05242b48725005600a42cf80b7009a10ac32985b10b66430448d877f04622e84498892f105e20dc5c58de7070e0d7475683610e961d242a3844f0b8a2c4c6a681e11272022418e8cc5069110ae3bf847f1c9e390449f8ba105f34fdc49740b78efe08c43928563243230e43298633016e07f651c8a7b150245a45364149805600a42cf81fd05f205242318adc870f24b4533842b13e50be602682f9070e11fe3128361059d0e1e9038b1d216224dc3ce838713de286451581b319290e1e85889370f3a24d46d389331bae24c49c5847f0af20e1c6e4447f904e37cc4f589e9128626cc4bf89f513da0f8c6a183a71d261f9c28782231f1e479a0a4c02b05f207f401482310b3e11fc0a48a39211e295c4b989af13c629ec4fe8a4914da06cc187844f0a2617142df88b7117e20bc419886b0f3a17ac1ab8cd1082e106c33d810108da0eac3d44149829229444f78733145606cc74c8eb48293052451989f7060345cc75a4149864a05240d983011b5a3ad2215ca3f278606cc2898e9882931b044f5814912fe27cc4f683e3085511fe58e920706ba1b04908435da01a481c1808b3b1b6d0be63128ef483fb00ac01482310b3e1c942b4856306ca2a0c75481fd15ba4a949c589311a760d74234855b01fa0be4192847f149a294452791a3145511fe9c592a5126234ec7328f25200620bc497847f1466299c5218a6f061e113c58988831d6e19cc6d7447fa54a24c44198f3306010be6952893110663c9405b82f922160ae66498a1883fb1d4411885690c6607f475682b914ae29ec5248a6d0b8a351445b882f10d6353466884690ab624e408288e28857113c28991af1b06171449882230cfa0f744178daf0bdd0ae615c910b149a29443998a2b0d82360c3328de900c611a42ad8939020a240215cc633085628cc53389d712ce290c75a85c5089e24c449a882f1b4e2c4c2f58f5d1ebe0ae2215c6330d820c0475a83e9126224cc49a882f1bae369c21585c51bd211a42ad8105007a353449c442b9746257c51f85131eba3d7c6c193d51ede1a2a180c6c1145228bc22785130b8a358c2079171126a21ac33d867d1b4e17e424341fd816e28e48478a5712e626bc4f18a7b1492289c53681fd0d860c04419886b221a18546684301874e213445b86f5082a3d747af87a883fb0e9c2e28a49089e2d240f88a7b0a26278c4d7897322e219ec558884d116e23d464a86f51ebe4a7c653846d184502de0fe89571326442c5268a51143228ac2e28dfd0d822784111849f1bd210ac05b87f083fb37cc0fe8a3314ce0f8c7df89d71346259c5218a211d6a17142278f27126224bc49b847f10661e7488686f5001e2a4a0fecdf30d8207f475a8931125e24cc49a8937104e20cc4358d3b1076375c6d3879d0602285c50e844f0a263d7424393d50bf3329c2df430187d21b041d3849f06fa32546648d6b1cca06c40588cb31f4107f6360894f131626fc5148a15145e171493f416f836603de1d38b0c807f0754180402b8e4a05bc01f80f70ac64ce432981fd00560c64755872320ca17dc2cf8ba1126224d469d8da728063a022fbcf37132900ae01585f5949e28144e28a1880574e2c2a9931d26fe330c015455394e628944e28a1083fb05bc01f86530efe1c94727836103fa167c2fb41fd807e1dfc392816f01ee194c72783610ac6265468d8ea103fa005c96185530c5507f64ca86250e4a17e47358585028a01cc26b84d30c2218240fe85d90be917e6209926702161c8c046819f1ccd17de99c8ba1125e24d45c58da726fe16e483a8a7881ef00fc0b780f70ca515ee2c28def0afd0bde1838b1a81ef05bc01f877f0e4a1d1c312933901ee167c9528931125e24cc49b8d3b1716375c3ce933b07de4dfc18c8eab18721c8c76385d90bf2424c0d993cb1e3903de39287470c0215542ac8d231c86346c2c28145029a104c03992671872135c391831f158d00fe0b78725007e3c9437b80f70ac62b749c582f7236a4bc437c857b141a490c50142f78ac60bdc2cf8463a54a24c44978935105e34ec6d384628af729bc52089f514163d5c22785f71bbd118e9c5804d1e4a118c30b90031cca15e42bd8a5113de1ccc0d9845e8af73c4c0888cbd17f23d7c2bd8a43089e2c4c23585eb05362aba2bdc66724862eec6858361142d15e67f08f570b7d118e5338a6513e628fc1c3c1b30a26117a17bc5630e4a1bdc4ca858d0b1e2b141c391f101ea11a417b43879e4a4e2c30b8bc7070e0fbc07c43879fc20da67ab85c085ef))) (q (q (ReplayFast.packedGroup 6 0x29b219fc7fd126e1e7419f89ef14aa4654515433f809a0b3c3fe892f1716379c498882f1d5a096c0f0865303033ea4535415d810200a42d8859f00561c9419f81810ef6057421d858d0b1e2b146fb851717a2189c3b282ab0e1e1adc98d81bf050910ee3b387631c7a2f440b385831a9212ca19fc33f07024b0498d81bf1ea6460c50043818c4e376219fce4123760be617c87fc82bb020401485b30b6200ac3bd8e1b15b2189c562857502ba06fc8b3424f86321c8c0e48041029a4c042d9854f0022031419f818883c7505452641dd8bb61e520c4c91f074102de51286b31421020605b802b0e4a3e040f183190e4602040c481dd1426292454089fd25be06cc02185d9049e087c2cf85bb116e22d43e98c091716046c11d8757018e078419ec3a524a107760158f810312020405b81e30e4a0c643918381067a1c9437b83190e463e044ca81cd1a3610ec2f081d303ba38dc93587430e8a135c26784638e261c2416982fe887710ec21c868a8703093c19ec59f0ffa24c449a8d3b1b4e0cf42dd8e131fc1093e2ed85d90bee010493b423d87de4c8a0c4c081016e078c39283190e46170c0158f810312072475184630b3e16c42d9823d049e295c52488e314da0e04913424f849e27bc90a890103660fbc3fe827d126e2efc315424f849e0cf43fe821f126224d441b88331a76369c8658cc70e3238ac295438198da478c13e86650c562bdc32f433d96d2279a127cb6913d908f697a88f913ca1adc13e862b22961a4c253865e810302dc0f1872506321c8c2e1802b1f02158c1b1874d0c4208f498492df0e76505439d824f18da31a4337868512c6267c4e98a0b04a2087c36a86d710a624c4497883301023472127d0b90df2280a11ec31903923a8c4c480e11d91078e0158f81016e08f45098a2715020ef452489e3135e25cc52b821f060e2044536818914ea17343ab90e91246033c06b8837104e20cc69d8d6b1d724434877886903c60fb43668444847b00ac7c080b7049e08f42a985f5016e0fbc19e89ff1d22287c10f92dd0ee10cf621589e7138a27d211ec0b700563e041278553067a167c3fe8931125e34ec5c5823d10021ac219ec0b700563e0412785530ac61c944ca85550ab2346c2348e4301fa04142c2814500e6135c269833d0af217e448e913f13fd0cf631092670c11093e05b802b03120cf42a58381049e255c4e38993149a27bc51d8a19193e4164873424f83120cf41c087250dfe167c4ca8ea10c06166450b854718da19941274599860e10ac1de89dd102227b21c0ca5513f60e045128a6b1422291c38c89548a9700ac19e81890e4a072405b854b0b32167c37f8a052306286237fc3ef0ffa3d14498892f126e20bc69d8b8b0f3a20048c39299130e27fc50e8fcd142e1a0c0888cc7162611ac0f645998ac61c944ca85550ab2346c7218105020e492c01e85850bba0514937454b94aa29ac523844f25250cf63bd851883f719bc50f414f8b3e345a05bc0b70056189c3928599029e295c54092df14da2924636866503f60c645a583611d5a37642318ea30a96013447188eb04b605341a180c483f700ac3138599029e2a0452b8dd905ed053e01586270b3202dc392814f06320d846ec8723067a1bdc71b820503f64b9c2f0806f087610e407a8347074a08a4345859f17721d5a345d1050b0908a64fd822914e50cf602683190e463ab4751833d08c6167c2d885b30ca71ff449789351716369c3a985b90b76199428281b3243e446a231c3191d463ab4391930124e2022404387ee867b23e496a814d26022e542d9833d13ca0bec12e414f816e00ac313859908c637640a745f9860e0ef426cc3ef17123eea0a7c14f149e27bc52a8a19077a08a20a7c02b04621b9c26c814f125e2e2c2bc44d993f628945358a47203a03541f78ac90ee1118e31385991bb213644ab89c7132629344f78a3b14aa28642e283ef08c6439c5a2877120b220bc36b81f1199e214a26cc6271bb2166411884d90c661b9c39289951d4217e40a7892f17161d4c332824f1002151e0e48d151d2e22b20e4c31f2041053e30185c50392151c6368c690d0a10ac4dd89871296053a0e4c9e9136625fc40081c924b5180e4f9842b143917e64b789fb144a29ac52389df01aa0c1c2e2844f03660fbc7cb8bdf1f1a228428683b907762b447b985ea8b331dec95145798ea6200411e866f1439151e4c78953142e28fc93c90e6816f00ac31381811bb202dc52b8a8105ee013492342f785ee289a26cc59f0ffa24d46d384d9125d118e4f78a551432084e1de8b0a816f00ac3138dd90302013492380b7042624bc49a89371716236c6d3879d08c6167c26ccb8b0a8d118e0c481810e4a07343a184d907de170420d850505c61c4c3888665181a1adc3a9814514e616142e68602842700ac0c48462839b15542ac8e430425062639285d725361a3c99a8b291cc216142c18ebf18a902de0158181016e189c6ec804d248e118c4978935126e2e2c6d3879d031226542cf8546831307343658188839b3a8402684d907de106c171825d04be08540e68d41045e0c1416a82db0735151e2dd84d9836627a440089fa88c700ac0c083ef26da1dc44ae8e91203a27d4215c3071f710e1e6068608831308f480e40b78e4a393c3138dd9009a175c94d868f185a4cd4594831f0cb6) (ReplayFast.packedGroup 6 0x1c946cd4dab8abe1c94713874b120618941b08d5b1afa366e82a8bca9afb157c6be8d87811e0684608920a9afb46cc085853f003216442304d638c4e1dec7134d5b8e4a150491880b90032352e5e593e70ab524b62b2892c976b2ed463c8a57106e35262958a570a3600a45314d238efe389a68ac0fd05952656190899499e7323c6b5429388d611b454a423396221bc48c482930466488a667ca1d14b2146c5c145d39aca174c3434cc5a0d20c2c3438cc38baa220a65cc061241132d64958a9c887b1c8421e4aef89ae165a541c2e707ca3f8a4f0c0ad02c22aba471c72501e229244f089fd15062a14577834b261a080c50980430a7e05a40d989ad08b6238c06280fd02321f3c3e988b70b76167c2aa8469227d2bbe07881751c392a162938c4c9507149c90e845b189a26b24f0c939009e04ae07883630aca476409549a98a36298a4a1c8a1169e21b445a8943090d269601483610e4a0d945318a570a361d1c4ccca27060e27f452b89af12e606cc7dc909b15024dc45aa88a5169e1dec2d2882d0f3a22d453d87e7254e323c7da497586320d1c8a680f1055e01ca407c5d70d2e203c27f86e31c864f12407c5d71c86196a37fc527005115461de83ef1002439c8788928896f20cc8734497946a269451143b58bae3e54307820b040645f4264807282ff16242d18a2c82fb05fc0be8356825f04bc1da8a7d0b3e29fc95289351b4e24cc6eb89311a76209c53885cd14ee1ae43dd80f91cca29dc53f89db134e25ac3c0924f183e2a6c5298a35144627847768974876b167c2a8812f0b3e0ed45778a80876b167c3c0924f183e2a6c65a8df30d721cac82885cd17aa244c48a8a5712e626bc4f18dd715c2369c6dc8f5f1cca25d2097c59f0ad20ed44b589a713b629c453f8a770f7629a435c8667254a03e48d78b9b0dfe24bc499822505e2138c214883b11b6375c57f86ef096e125c43e880f0f26017c841812f0756391a1dac59f0aa226a41da859f15de3c942cf8a5712e6278c53a8a6d25ae1ca47c192431b7226642288449122624542858dd71b4e11c45c48f5f24550ed63c08589150a18a43b38a8323e23f048578af1076a46aa65aca7527be29c263cca57132229b2564cac914a52a163c08589150926a65408a7d18f229ca0ebc1d714a11a5634a89a90e15329e105860a98eb00546fc4aa98e560c3c5544c71840e2c1261cc6750cee1eaa45ec0150022004c45e4905901221dc4824c2384064b420ebc1d714a92f969b38de097c73cd406c457b829615ea352c6a50e192ef61f18bbc978f2d3c5eb8d5b0a551b163628f92977f0c3c7774bbd9432409c4f74abf85de279438f871d157e09dc9098ef71f5e16725ddc2090c212ee61518282976308241af834497130bc433686f096e306cc4f64b51889e33ec62181e1018e4422564ca45089e29a212bcac904ad23b647686d896772c1410380728a1f143c94e437b87521054145837a966b0ea455d49758a3a3df47e28861166a25d42384b358a263d749ea87a685c30b8c17047038e662942166c703059a197227bc4f70b090cee03091cc817b02f419d4b1d94e63b0453c44f789ee10dc2bd4b078c1e07845b0489391262c1c7124b1ba3aa415c8e644bd897a16e258ace3d0ed12c361058f3a95ef21a45064aed8bae1022568c71906fd097e17e820504bd2b2612c835f009908062ed82010c152ade5c980730ed20ab43054ab19d761ca2542c7630ece18a4722903e9507427c3b349dd8a1a3d0a4ccc6671669265618f833a931329c4534866f14f925860d8841692ab0c6496483c905460e824a1cca70b8124fe5108333877a0cca49cc56502b905ae0da816b23ad0c8e00c801b06463a8a496c0e30a81077e2b2915b01de0d8c0ef856506c62a14031874c923f013423f45fb9eaa197c7aa85fb0cc5240e2b290be87ef0d841fb48eb877a43a2466d07b0ddd1ce639c8a1c9163171c89c48ad88161d7a454c08d010e0c843af48119afa1dba3f8cecb07411e566d28a248ebf4adc1d14739949a180c922471184ee1a5432e46ff8b8e1aec25446b384e60e82358cf3d14251a2e0c4905e8ca71aec33385c7095318fc25487708c070c1c50e45478a8e27ea2fcc48114dd043e53d8a27021e284a2fbca81144a28446fd83070beb087c6a045e1831218ac18f80888b330c1c77f457987de0c1c015c21f00550b8613082e08aa745042bf454f8d1e175c594454b945e28e4519818d146d151e4fb818d13e5102630682af0c110cce18390e885df092c0a592c307b6021a125c08d011e10220c0c20b069505761b28ea8819b29ec33c8a6c810343dc513404b92c6267c4e98abc8083257c4cd89cf157900f6020803d0ab900ae3608d4080530204014859f005605741998181019a18841258ce3009507f6540833f1a7e1ff2025c04b0c424934a038b510c423fa2066c04f05de1ff44988833128203342b183630ffa24d46d3892f171624c44198837067e07f49ac85bb089e0694920853288772d4451c40cd8ffa24d46d3892f1716345c066433fa4aa28da125c62123790606015815d06660c9404080290b6616c42cf87250462189c1c08361009a0b3c17787fd067e24c44978f25105e34ec5c5824b1bce295451b89ab203a08a40c083dd075239946d742ef9472423c52b8973135e278c5248a8105de)) (q (ReplayFast.packedGroup 6 0x48c40fe8431039a11d2246c30715020fbc4ef89ab12de29846df8c6f1f76220c3c48b0b110202cc78f810107720eec3ef87b70f5604dc24685709cdf289418383ef196e18ac1d28417109a209c419832f1926031c07e8df79b36150265bc4070b660bba315c1fd039a279413e862b2462042c6cd41cd89fa0732652ca6b15021e5441a8ae117da29e431380b883fb15542ad85b30b62104c6528c59031102de2af872513f62a041f78a11043e07f45128367016e17dc3a688350c421ffc5238a6b0086498a0fec55f0e4a07f475e85d7185a449c6fb845b135907f62af872514d64c240fe831903923a8c65b88f901d20b062a084d31c3907f6508821f03fa0cfc2cf883524162b841604cb78abe1c948a581c9196e23e2079ca25060e03ca736cbf5100139ae5248a170a4e27b40148a3d0a36399e2d18b829cc3034c2964d5d8e4a3572720c55f06c604ac0778192990f292c6438a609c6f1c848a592c90dbe0e840c4864f245d386e38f80f122553316269834b26ce14ec2cb468789261b3431f440380c205d42ee84028c6f01840ba85dd0c1e100e2698433080601ca2e9c45b0a860184307400597162d3c28d87570ea614ac14e816109821e9c3c8805f0f8a21744748637000a03641938cc50ba6220a002c005015a45aa31bcb4f0a3614ac2608881089e11043438cc501b202b405588830c6e4552662cb4f0a56130469c8cc50f09382e00280ab22aa413c6fec4e5093137e670e854108ba166a6fbcdcd1d5632ac764845b076a3f3a6fac55f0e4a44dc29f8d9b159a46cc2d985549bdf0bcc28980430366170445b88b9181221ac6eb8d19090a18547f54de989a6166a6f3d079212d32de18c801701d232dc2a0853f1ff6134c6edc06d0b3537464f98dab14b132de65b8d68966b0eac59a4dbf9502168c5304adf95061f3a4eec9ef14ae28ac7a38a4a843735b44ee8a63132e256c52c89cb145a281c51e830f15be113c41b883310d614ac7728217218a2e047e2821b1fb1277628d81b31ada361c4ee4db191662a0e59e8c6e93bb25cc4d789e3142628e45248c79008614ac45088a5169e1ffc43687d90f3a22d45c08fab150648940d489dc913f24c44978935126e20dc5c58da70f3a305c8c387530b7617048ae841b097e31ac2d185a70b521e9c4cb889f140d36b64fd8a8114c236ae0d98d878b4636b46374d8186321dec89783cd0eca2f449b387f182d21fc26bec3a10736066c87a4d6d87de423a64acec31501304652c8a610cde296a5e1ca47089e29aa17fc09105fd027e04f811a96431dc44988935106e369c2998a4b1b6227ba58ac62716952b366cd8c11011e46ca359c3070d6524265408dfb0edd23368448aad07391e263fe83ef05f34bec498428785f2167c5e580fd0b020a1c49140f3950227ec5128a3702fe40a205cc55f0e4a02e429f854109a6118400c84311dc2042c0d085548173157c3c4859f24162f2c05c923101e610c497047898f1220ac6d38823167a1ff475947898212031c3c4879f119a013468983bd13f606cc18383ef0662106c0f082e304b208546a148cd96d227a23c4c0c7109a209c3cf878910911e7e513908b15010c8e2d18d4482ff212459e884d10661ff47bb91c28213157c392817f169637646d58d6306461e7c22d8d9b02123874456cd872365042620980fd1c7e1d843ae82070402182c2a68ec90e42042441f8189115920fe41f89fd144e28e40d98c951786332241fd38b187624c4143c833050d1e7e0bf8dab226e38fc3ae883e8d670e9c7c58c94864705fc6ec87250abe2d2c0ec42879be6470a122c189081507662af8d7d1ab505fe6d58d630c4a07648c6855f0e4a05fc71f91371c3a10fc6cd80ed01c603f403984d508ae3b24143824514f629b45248a750a263e0c33388cd12a10a1e0e48b14848b3c9414382450f3d0a1e9c5883510662b8449892a50b3e2c849054245a7161acc122851311ea23c44358b3d254a167c566920a82ff157c392817f0ab6155407e8105020e167c143832327164a9449889331066375c35982450f3f47246498a20848b091466c46b38d66285a122c2450d670fbc649432394f629b41918a48850f01b454f828707ef018c7e0428780da2a7c76b85b509f2149414343238b8a144c53a8f830cce1bbc47a88fb105e34ec6d38eb71c56185a0bfc071021a157c39284691c8640f44968fbd226e031c3ae817f07ee3c941918a7b14da292453a85131f06185c3338d8087ef4edc9cb84391d910c8e792938b1ada30ea12ac31f0d6505fe038903d226e1d742af8e4308d21c9412a828727163c940bf428786464edc76442559be626bc4f18a7b14da289c51c908f0b8a0e9c197882910462f5c5708aa71a4a212c30b8cc901661bd43618f0083b336ac3a086251ac6157c392804d1b7e44dc6ad8fc11c7e1d843ae83f703b20814983872104aa2f2c2ad859f09fa3ac42348e430b6a196c0468f25050e0acc171879f1ba229ec5368a4914ea06cc2898667121137469c58de68f3f27f44f989f713d6404c6f442559b7e44dc71f855f1ab636ac3a08761260e0c1439082050e4a01340ec83f7135a18946b180fd18b202340d0822f24160954234879f1e4a37449c5817f9bce376c0bf4de79ada1ff26e8ca7b14ea423c8e04dbf8c4a35f66be8d9a9b6f20bc4a84d9b8abe) (ReplayFast.packedGroup 6 0x21e043808b0112004209fc13f0b051fbe06a81ef060e3f0a3a1ca9320362aea39bc3071dfa1ff239ac4950ad91c1626981750b351b7e1878aa71f8e184c1118f1f1a491abe0f4800316b20cb40b08f168bfb32a47e284210a5d01968ed80648bf3116c9184545806a00dc8c744d58e3e1d2a139c5131fdd09763b1860909a630f207ad20314a102fe26a853c81270f3418c88910126005c00c80bf01ea03a41a38ffb0e8601c40e9c4610a8103d605f80f50126211c18c83cd04ba0a5c0c487250e46102c0478e95191648f205fc3cd0632074c0ca8093002e22443928723185a09cc05f80bb068e1d0c849427386320f341d0908d00da01c41538597234909760ca8093002e0c641e68ffb00e201b42cb8b1a83a7024c4488319079a03a46b4834704161d0c71f853e832b024c00c8017005222645699175121e1c141bc40f58126005c18c83cd173e02ec4638ffa812722443bd884706320f340ca91a5012609740e9834701ea0a5c72283a103122ebc327840b1d2a067c13987350e4509ce392855883a7224412e8093005206548d2877b06320f341b0873703a63784037806d1c6e1c8a0e9c319079a0abc765820f22ae0e846be86950036074c0cd806f1c8a102c33180910961097612e8195234a1a5c1e68319261a024c33288910ef6211c14b83a1175e09841f0827314f629d45098f830902411c6af4273a7161dc4497893311b6375c2408b390bf109761e68319032a4694448834722121cdc2fe8722812706548d28891079a024c5c986ab01e225d488487430c0e1512049c273032a469436f8093112246943bd825d0fde1aba12eca9f01e214fa049c8910ef6024c4238319079a1d0c39f834512ea01340e78ecb0d3a0a0c16a825c8dbf22441398195234a0f3436f89750fdf135489b46df86320e843a184398a7a14fc26a86de84e706548d2889106320f34038806d054e1ab44ba86950e861cdc7e091630e450656448884706320f343ae8899215a065471f8593054609cc1a287ef0e6e20943918e950872482a0cacbe5039e0a8c3f7819502e622541a385d925d906563f780f500e60d1c7fd84d30e820652448c3cd0ece225c44888998b1200a244bc3cd0eca1d9c26b82e50632005c44a8e8f00e6420405d9144912b01b40b98ffa91230f343b2876709ae0b9418c90ad054e38fc0398be502e6073c7fd484786320f341b19133068a0d1c01480eb01c21a541518073108e1d9426b8766908f0c641e68363068e03ac899802901c21a541a281cf054620940468283153e1fbc2ee8073011e1dec2528d4e904b0c640a8818908162eba3f7c08b0112021c00e46e186321c8c37085dd020e0544846469586320f348fb9156897b351460d8d0c85cb0c641e687650ece2c9c5c986ad02d24d9c101908c807728fc3338a40806339c452640158cea1d4a009c4bd0a55004600e893d00763fcc913873112162a9c59e891315c2004c00a80111122211c018821f07de085c1ad90cb0e2e0c4c3fe82810ee2186c0c586d7152632a423592368503301436a84e70c3908a638c871510d21db455541d58d2e175c172403b8076489a01ec4e709d636e201dc01d127a1ca44858b3d0ffa2264114890b167a1adc00e80150026004401d81d50b3e168c3b68895007a00b420587ef193a1c7436088bd18ea1a4432d865d094e466c140882505420962114c90b167a1adc00e893d002a004c00889e50efa2b6c2cf85a3112a00b420587ef193a1c743608b8f117a31d41d686950452225a44cc3ef003a2d0449e403d8e3e005400980110ee6167c01e464d8a362d5201fc21f0ee23504498871722ed007601f801300220054326801d246e144c55f890100523c3c28d8c3111321894453844f18c214ac33e87458cf6250a01fcad90ac6446c91b8013002a0044326801d007e37bc7f9403f8026005400887450c9a00ec01f474595b2004c00880150c9a007491b85130ac6446c55f89010e4a1d143a181b3005230c478788991a0617047e588b7106e426a618cad90ac6446c91b8013002a00443268def00392b660098011002a1c94764464da46e004400980150c9a2afe392931091f324c463746f7889e1e52326c013002a0044480864d114e113c91386f70f2b146c69b8c6e8def00a444a464d80260054008803b0c4200a478786f71f96491c3ca929b002a004c00892270b4619323cac013002a004448080291e1e146c21f852b11362cf463792268def004c00a8011120200a4787851b0c421bdc47c877b0d421e54183871b186620b421f861103c247d43b247958d4200542e185cd0c1222f462a8ad88def004c00a8011120200a4787851b0c420ef48a485c30b9a2c0c45e81e1253635ac21f8d34891b01b413b91b884534abc55f41fd99364a9c963841c839b07f43a540b7816e03ce0148dac816f02dc39280f306c22c5497240f3839a1c944fd81b315020fbc4ef896f144a03cc876830706de1dfc37386211cae0d9c118848d10661e546498223044a03f45e5859f0c5629cc80e82290ffa17347dd83b9077624dc46d879d08360bd440c881b100a4b2c55d462b9b364a6a246c72513f60fbc426893119ee31bc4ae83a514c229cc65b862a839b1c940e68365217e07f6618874c839b29ac2e28a25150227ec0d980f306de32941118225091a39bc11486f7074a)))) (q (q (q (ReplayFast.packedGroup 6 0x91e3bd86210d420a3412e871d0e921d8c3b28175055601cc26984cf1c42091c231425d8d4218843bd825c851b1a84310877b0ec60a345b94ae786320f3488483a10176059434a487b942e3db450c44e589ca09ac406887b00fe16b45734d3d941619bc5044c1ba72e123427d8c6695df1d9c577876491930f5460d476b99de168c464469d8d3a1daa69bcd3d10d121fe43f856e9a6b2b3c5034d0993d628046f78a289a07168c6a84cdd8c4a340a667c31b063a021a47cc83311f132de662876880170b9434b912d164e002c0ba83b481cb03940434ca78d5a329a65ac4cd2195117e4f7802914961c0c0d98a570b46117a657c725195532961b1921a9937175c3478f3e8ed7175c34b8b270ec605d403982ad0c6e1daa645c5d70cc241cc49091f1081e3e8a643d1f11f4531d665a8dde8d3b1a743b18af109a607522f0c5e10312076c190c321010d31ce2ff8542987b175c304860b20e6248463384fb0cb917e6192872514da30f4192872514da149c49c81c9185a0c840438c4d0bf130f62eb81c9185a3d64190845b010d037608c811b0152037236dc6db0dba004226ec6c309ba1bba223cca9088e2aea437c3071ab221bc5674ba386320e825bcc30f195d2b6e32e84fb0cc1093e56d87250632024413e818907360b7c2098b7906960d1c0e48723049e083c44a85dd0abe01c4771802909612e6e32e8663099612c2127c09106320724391855b041e22542ee824f00e212c47714b798632062439280bb052e157c75181c91d912b6e392831910f23b2c13f834b0e46177404380bb073a4a2c0088c8b01112ade2cc87fc92e303b40ba853e929b47c43bd8591225d21de98c84c7156e3d52439c5c5089211440138d3b0a362fb43608bf3102e400c3b781c3125e24cc44088db1bae413c2b68ba3016a138c3c5880910ee12643338b9b15fe21cc5844233a39e19f41194085916e22d441b8b8b220602143ab48bb8b2a289a3ebca1b144a2c8428d88b7116a20dc5c5852b0ea64dac21f86651c11165639280290b2a168c50d8a5d01260d843bf8e4f147a321c04545958e4a00a42ca809306c21dfc6258e4f0fae22765218a47031a28fa3ebc7d71aa227dc44e8ba88faf29746438a588b2b288461e88b3167a25c2207c0290b2a024c56d877b081e288450d8a270b4622ec61e440f8fae00a42ca8adb0ef6024c207899916f22da428d894d170627da5b4cb6913e12536014859501262b6c3bd87d7081e26645bc851b129a31fc622cd5113d925364a6889a9333298c28d899896f3168c52e89f10eb303542d181b3132e272c4ad85a90b4e1b041f783071f1a0eec1dc87590a5a22945a7879d116a4a9c7da4759a3c23502207c7d70e4a00a42ca8adb0ef608c41b285631d52103c04587590b46256c4e5899714ba28f43608513089e17148b8867d0cf633fc4a1882f18891d665318a7b149231e428d8d0d0a2617145ab8c6103e21d12207c029081e29ec5248bb50eb1103e5bc895b1396265c52e8a3d14b21b04289844f0b8a45c4207867d0cf620bc41b8c459a762cdc58981bb17d92de65d08931106e2de45d4ca431a1a299a5bcc51b125e22042b689351b4e24c469d8d45131e254c51f85c517e641a440b84e308520c346aa47d78e4a00a42ca8adb0ef6264c4e389571496294452b85a30fae0d942b18a3b0e063aa452685c50d823c9c5f3876f035606c44998dd71e724a723ebc0291496165456d8a570b461dec5288ba913de06cc2d18957138e264c3eb85110a160fbc6378789126e04043ce8cf716f2106a61ecd45142d21e61d0839b0336102a26dc4db10f12b6e014859501262b6c5f2cc4b17ca292c4f78a5722e631ba5f2cc4b1cd62f941f787fd126224d449b88370fa6209c4198da70f3a1ef47af8f5d1e2616ec0d981ab13d20c1c6498d391d2643ec08144bd987a12f47354c3d999e27ca25ecc3d144212f450d4c3d889e30f44fb84bd13e130f606a81b3188a14ca618c9e913ee27c44f6851b1a8a22dc6d38837167234344f986251e95306e722876497cb298c28d937096f30eec3d44adb80522b6c5258b558b46295a59ccb3913e92b4e2e68ad2969b29bc59cc30716f12c8651089e91b6a285a287c727060e31fc8f28fd513e227b44fb89f5136625fc2d288ff11e6143a56dc0290b2a024c56d8a63144e146c62589fd21362bae5a788b5114a20b452489fd163631cc1d28aeb0ec92c6e6da8a7a95d7199452486a118c229b256dc0290b2a024c2d18ad9943628f42d485a7132e272c4ad872507de0c1c56c8a5d209a27c406a81b31f1a0e941dd83b90eca1a443508a5b1ba2113c5ef8b210a1a2baa56cc3ef147a265c4e5895b0a262b641b289f101aa06cc7c68db317be0eec45f844b25092b6651e87250e96393c2b18dd1169a27c2569c30720812afe2d18d7a951f162c01440e781ce021a544c3071a8d0f260ef83c90632104c39185850742196427b49e599ba2b4c04349758ffa25165098ce91471183622d860c927b146c881852b230a034c0658944921f09fc547454f8bae045c347854f0e22196c32e801124de41fc5698f6b02e6417a1fdc6d707f61dc2480c5cf1ec922f66848a7c914f118454480869133182c304820b08ba01ca44bcbd513f92256157820e91231d4c54048258b462922045ca6d0b462962044c1a31c21) (ReplayFast.packedGroup 6 0x13423f81d916422ce40ec86251bb2013423f8b4f116a2c845ae8b4d1b6a39aa0c7c241031e189408487250bae153471684e11de909063ac818f0c4a042412391d1048218946ec804d105a063c0848029045e021c12d8091011a0b540f084750b6a4414930842f0e350906416818f0212076401487250c4a37641208b030bb608bc8e880870122023416a84750b6a157488280fd24c220fa3acc82d021200a43128dd914ae27f44d48a7515a6289a0c7c759031e021a3acc1090c9b1894123c5db2475063e3128dd9105a1d6438d8df30212076401480a7009a3bd41b4818f03c22c0c12c85c305c6091c3538a211932285c7f58dd71029091e12389dd13d60f8c1d390630829091e0d980d5048e1acc51642479146426a0c7cdf3031e29744fb864d1441063e6f9818f104620ac5ae824707c61dac2e686a71a49063e6f987ef1a8e063c50b442f83b200a49c58d6d187640444988837104e10ba416c6251bb2247a38dc6251bb204240ec871b03c2153422fc45f149d1d6608481d9005218946ec840f012620b42eb91ef0eb2294450c8957138e264c4f78a4f1496295c18383ef18de2c2c5aa8d43125e0e941dc83bb0f12089446d87690202078c3328ec08eb304240ec802901260da445d88bf10de29744f88a630eb22da4531486f82120764014909b10de27dc2d18c44917f0424014889b167a22fc4f88e6313f922fe44d8b3d0126042401488bf193a298a45fc51b1cce21be084899886d307647f089f514b6287c84d8b4f116a0da2416c1090e4a1894270923b010d1dee2408a4e831f37cc6a38a1507c6144c0d98a1b0ef617042d28101031e22fa3f7c9e9191a27aa3bdc5131be62cb40d98d470d4e26ec4c38a151436287c2e08851116e22d445f83a9075620dc440879d0a56106c953844b03c61ea42d0856c8ed72f5c42583a70d9e1bd44158bcd0f7a2d744118839104e409c808920d082e0df44bf89f113ba27d417582f1036209a47a685a108891c6e50c8a2b074e2ef45ed8ce0885f091c6e485130ed627c45448a1a848f28b451589eb213628520f1c49323d904663e9811883b325d40ec842f03c6189c123877b149a28ec5028d5d14ae2864460929483b307643bd91ff03b2024c217871b03c6189c1238a4d145613342e2894d16f10766217871b03c6189c41681d90fde28ec50289ef1432327c26685c500860c1c47e41d99be620b4217871b03c6189c2e281d9147628144f78c9f099a21ba0ecc24703b121be02188fc905b10bc12381d914991ce61f18b78885f10bc39c8a3d149220b44f68825036639ac2dd8093116628a459e8cee905b078c39c82470c4e1c6c3bd882d1b0221ba416cd5d10591ce63bd894111f23574217809303c6189c29382470ef61ce247cc941012635b45f288f9089e078c313877b186e284c7348a38986f250437b88f897cb25043bd8d5c91f3024c21781e30c4e091c5368a2f14b223e47904941848e078c313842f17ca25040458c370b46289a61bc1e30c4e113c1238c370b46284a61bc307043e23048658f4097cb29645038a6314360c1c10f8be48e3710bc0f18627048e1dec38c897513522b645758b47043e1c6c6ae86a717cb2304865471b97ca146c0f1842f12ea189c123877b0e36024c39c4be583c610bc4ba8627149626a438c88f919692d5e2d18a4a968f28f428d8a3a95d7296428d8a4c95b3281c28d8a0493bb27bc28d89f092eb25d42b282470ef61c946ae874b1282167c5e58555023a14fc2a08591207925d63bd824723fe07624a6d10b14ad250621781e30c4e091c4a08a1d14122964536821f07de23e48864941928225342e281e30c4e091c4ba89450fde31e47a04975860e0fbc567842f03c6189c50381bf156e280428d87ef140925363bd824703c6189c437842f144e27fc50d8ce9142a1fbc37b8a18928310bc41989311282289c6378a1a92831dec12381e30c4e21bc4198931085e078c31388c1140e31bc50948c1906a2b843ff883117a6171410f8cc703de498c23c8b2e90df28fc50b8a0314920c1c0f7821f07de432c43788310cca2f5c6878764905b28fc50b8a291df6280a217c77b085e00a23f7c77b129a317a39cca6314b228f450389f1145a2d1c525471b94b228f45038a1b13e21fbc52546a79436146c50c425d811e023437241e38ef61c943a3874904ba078c900856306cd0976392877b04ba078c3b38d31240244bc353824711821c6c3bd81e3240200a44d489410ef6078c900802917c9031606280868e3709743bd81e30ece44bc348904d240208c41d28665048e358c7928df30e3620b439c8d6d1be600a438d88570fb220b47068b5d0f7a27741ab8035206a285c02489ec9183150c89091631c09078e12e86a91c7e2b14123877b0e4a078c460904d17ca25045138a57135231e4575852a92831dec2d18ad91495230639281e30ef61d1c2b192b0843728e41848a2683c71dec12e86a91c7e2b14123869117a219940498e2f186e086c4ba830526ce07840f1830f1471078e79281e31ba217b45ab88c1089e2a9c4a0421b9352078c28d821b13e126a64d48a5692eb3c946b6871b1c1a25144ba85a31a6925d679288170e3624c4706897499cf0fe498b428d86c20d1a12ec7250ef61d8c3b2817504ba339c039425d8ef605d40388591099e118c2078e2f07ad)) (q (ReplayFast.packedGroup 6 0x1cb44858915167a2a9c6d3915f060e16ec2dc817d258d0c862cf89df13562a044b781550e5a245c3ce890b154e2cf44868bd707de0c1c6b5915f221a1b1c20b8e93037606ac7ce41739f2a05140b9890f02ea15fa0b9cf95028a2db418e869b0d2e2794190808700c205cc34540679f2a051434d85030ca216147ca81450d32452c18c81891d2a019c00845038bae140c97b40678bae019c34c928d234d0c864f284ad0b0a05a40a68073093a021a0c0c53b0302476a18ec31f064104ae0b98e3f0b1203a41518694820b158c53d8105025600a452e8a511486472463787951262113c18e883314ce2884416884706b9117e43d892301ae033c41b8817230a173c742431d860e29ec52e845f0b46283445f8772820b29ec095802914ba294453c851b14860c74510836323921c9435c81051742380431e892f074a28cc4408319209e0d1c652812d01c22e8c48782770dc2021a082ca43025629440148a5d0a3629e48e486b914f61c9418e8a2113ae268c4b3859f0b5616b42ac80fd020a26c46558a331de21b7c36b87b68dbf2e5c77886df12391ae653d89d71346259c537938b15c603e49908df117d624bc23583c113a230e218eca7b025600a452e8a5114f2146c40089231066483a095c5650256288418e86b914ba135438d80630c02299c26e85c51a9a2a7c41790e714f11c6e2b2812b1442472438d8a790efe12dc3a7821f06ca283238dc5650d72297426a831d02ae06542c48a9f01c626c443b46b994f60c740958d9b01fa168c38d44d581da162c29f431d8aca135453c8fc114ba04ac510831d141a0c1c53d85a311f113560958a210666031c7de431d8aca1504063831d021229e218ec93f025715940778541132a0c7407783630aca10fc35c871f063613548ad8b4b010e134c095834d074a1d842018a7914de31447548a6682570814126812b00e51ae607783630aca405485286b9040a021c22b897100e50c762b2801700320c74496910122b6082426988a6932b013c72049939eaa2674890865a92eb0c1c2e289cc92d3087c931494d8b8a087c3ab8923125220bc69d879d1f0e21a45f78417082a13a40d88cd2896f12dc8864941811a21e247ec56f0ada05642118aae91f329ec8e48ba1117f34fc56748bb91460f3c5618e3f0ec5228e3b385931d1d224e1de8307172121ee601832c88bf117c528802914ba146c392856302ba299c5d4889b0b8a349a22fca5113ee0c9453d842b005229e452e818f08bd21be0848d2290b3216442e88050f661e1402f8b090b4a148c80f483f8e9a065442a874a90570d840ef856501de456c38f930b25520d2240ac55f0702356c407c7250abe2c5226ec029032a4b6c26e87531246249448e8d3b1bae2cf44078a7514f63304524480fa5b64e2c72487d199fa1f4442d44dd832a4b6c79284dc90070fbc7fb47ef8efe240a26eca6b032a2a042938569100629e480e8a73174e40dc498892f126634ec46d8dd709ba1fba401c19514f22a0480e8a730a4e15a42cf8b3f241611a45f98c35119e34ec46d88f50fdf2c74377851311251f462cf846924151dae2af81cc8eb30fbc513473f8ac6041c4b4471b94f61e2451041978ab2065c0914195832a00a2383cf2d14251ae61b08a86832b06542c49136836f05c4156834307ad06560ca8589222a38720cac589032a06dc50f8a750e36159429e8157018e03b435c8a650e4a042450581ef07de0c1c5af8fba836f065438381b703b21cfc5338195144216240848a0d0aca14f421f88028e7f162438d85650a7a055c07686b88e370654383c55f0b1233920dbc55f036e16240ec853d087e494c0a286b902124bc433383ef12a2301c57141b7832a16245138a850a7a494c0a286b914da04240db8a128d7311745c991f28d3b0e840c482828a8f47bc71f86ad2261143e50d8579140d0b6e16d822c807f27fc5138fa507de00fa270c3070aa112f66d885be848f091c5c188011ae627da22fc5a3097910be4fe92ab17ea31fa1dac54713f90da67d58acb0fa10b564198827106e0c1c6498545159e0b541de8d6b065e2004054881712523a9c3ce8cb285ab27ec63f8a54853f294450289ef1bde28ea123c9fb144a2e0c52a4241944221ec50e41db94ba168c74041d1831e1c940ec85d70d2e02f40e8802903b61a7439f81d584821a5c2eb8e4303aa414c32d42418aaa156c0d08eb10b6a13e432d41db817a1c940ec800b0e7e203c61685550ab60c7489441d18d2e1c940ec855f185a074489b8d5b135a024c1da41d18bae116c6cd80c12226076c08586610cba023438340bd8d2e063c392854d0482091c2af874d185a0cdc0e880bd132a055c61e42478bae1a5c304854d1dea4cd4049829e8483175c34b86090a9a116c22c84331dea024c645418f821218946ec818f0bb20134120847f0d2e153430484590866322a120c10903b218946ec845f03b204243128dd90052063c2ec804d08fe0da412089dd0a361a9c5a38a5d01aa1ae40d985131b6a2f7c45b88b90fa6310423c811a848318946ec810903b200a40c785d9009a11fc1b4824105aa091c4fb89f10d7221bc61885a10a1d0b565108c99142e144c590852b117210fc6eb8e7e848f06cc84d80d514ba28f429786b90a2610fc30486650dde23d43e98d3b023611e46b84241969e22d45ae86251bb2) (ReplayFast.packedGroup 6 0x27842b180a303f62c544ca892b0dee3252051c9e10ac63c945fb8aaf087e113c2f4892b014620542a088291a7a031c3ff8b1908f225a2557c3bd13c23c945fb8b4903de0e0469e4a918ea232545579181187e2a241f78a9112ba1dc4426899f13a61b5c6138852955f24c4548c02917ee02e43a88c9507de34ec41980290abe1c947928d3d043e331c5ad835a8173189c407838101712a3e33b8cfd12ba419c42d4a898d0619d453246e58b6616c400844f58e1613d43724a878fc2429a514c0d5013d24f641b8817062224f24f0c7270ea226244f083650e75278654387511312158c5328bf713c200a457588ff0e4a28a458a8602950f1d444c48a87125e1d444c48a6513c200a464a808b19f92a1e4678f2506ca3c8c74f4a298ea21cea4f0c72517ee1d4445f86270e771cec64a49d18622330a49fc93f14ca1a14025493f8cee19bc020492b949e19bc5264907948219bc51f41fb83f6287247ec9f50cde27ca3ebc923123a2f0459e872d0ee6168c52f47a18f42066400b47a1a76a066400c46c38b7216ec25f8ac08c571b0c374927d1b29121e0578fd286e7301436a90fc808b113c38a879b18fa07bc0f881e91efa1e843d384bf0a66121c06a8044850f1ca45c683c4850b1b5459841a58b5a241a0c9c3ed034e106a0b6cead010d020e1438a2b005228b428d828502da28546f981931466076451b8373010618ac43d4193850e00a45168a291a0628e20b6c7d71471049e29680c706c649940c98127034a05b407e85c10a5243923ebca29050e28ac0148a2d0b46340c6378a33126220dc3eb462b8b9a078464d8a30850f0a1c3158a3311fa0a1c500862b146628542bc8a388c570a1c500893f142a35b451c821f050a28a44ca89eb008606cc49591530c5603f465d835a927f076451b82871402087c6b684b6850f042451b893f14660a1c51c493f93a20d840848a3706e60d944f5893f0ead274614286251363157c72b49998bb2021a49fc9271b4e36d451441198232248a47ec9951a1123e64518cb922590a1e2af8725050d0a1647c8a2f050a28e447e8a01043e157c3928d6d12562fbc234920b0ab6167c07e892d992e1ff2495c8d715c23834499890986b63ddc3fe48fd8abe1c940ec8a3714720a1e58a8286850b28e451992c50d8228dc47c8109050923e60148a39145628b45178c6f126220dc6868a28917f15943a648a98c4a3762453c82b00511bce6eb8ae10de611dc6b8411383d2044c834487789d60af43d9467d889e19f41788e8311e6335a423cccf06951f5e28d852b087e28a42278a2f0c424a6c5188ce313d606cc2dd88b3167a33f451c47878a3615bc2b68e0b026e01ec24c475b818e03123a7d187002a1e9c95c90e30ee11cf680d94188c8719f41dc81f120ed0b262d482c8888f16a46514005969e001488141138e2a1c6408943af875e17b42f581e9088d14e632186450d7e1af429c468788d2394a04fc09f0a59193601188fc84673bb45d6405d80ba08ca1e4c3c900510da6069836885a7008c4f042cd803619320ebc5cd0d0d054616982cc81d3051c454408781d2021a0a0c141010d051e0a3808681bf037c04340e381c6021a070c0e1010d05360a680868183030404340bb8176021a053c0a7010d006600c8150802f005c0a8410b802e042a07aca2b01ea075a38dca112442291a370cdfb0d361dc236fc0650d2e1a3c3328a4714f237ec16a86b992563362123cd1713dd07f635c810f0c4a05cc0328f9502aa1a5c3478dd9048e25bc53c89ab13be28945308a5513f6146c84d88a5169e1f643ce88b50d2a2c3c5c185c10316168428887a903f90b566df8908848f043c3128dd90bae1994347869700ca05cc35c87250e4e1c8c1828247143227bc381875a848f1f5c7ea82d50ea6091c49192e313d90b567dc89f0848f146c3a98dd31246249c12385d10b9e20dc41982d51b4e16942d08d390a8a45743c346c7863a30b235cc10f0c4a1a3c43745f7820a27da0bec9ed02fa3dea0afc0c7220500ae0158a06821f1a5c0b9868f0cca043c8e487590d36057c54c89251bae1c1a0afc6970cca1a3c0b983ef021f17dc0878a2102be2832087c10f007e2dfc54c469b87de2a0234ac1b313f51a2e1f18bcf13cd0d7653c8a33199627da19fca5514562f3c4f7417382e60c862eb8cae82e71c9434b868f0cca1dfc66e817282fb168c4f841739ada50140b9875317d6248c41986c106b905ce19f8d3f197d019634d8f9500ce05f40b98029151e337c07880650c0e14fc38f873d069105ce332868f00ce1a2c548817314ed01962eb80651b9a0c82345c6970d1e019c5408bfb14f915269988a8082fb1a5c347806702fa15243328ab08a932fec540417d8d1e019c0be8a7b14ee28cc510802900fa1894437417d8d2e019c7ca817d0a9200a49f98a7e8a93158426a417d82fa1a5c033802914fa29fc51a8a230d82140e1d98c5c82fb1a5c033869b0cca476c6fa817c86433aac043417d94fa05ce53f8ddd1469050e0a1808680cb12bc22d806480cf019c0be802880cf1a3c0b9859f0cca019c1908a770ea6247459e8ba714fd0c86548806682fb05cc7ca81450d360c82033c0670d2e1a3c0b98f95028a1a6c53c8a7d02fa2954190d1db0b0612bc328831d074249ec6168549173105f64d58a81144a25bc2cf81550642))) (q (q (ReplayFast.packedGroup 6 0x177c27d43878b121da21b4c675151d0bde36e865d04e249ba10ec21d0dae0fc45e441d58116049c0c68dbe824f168c52e410f863a1c8a085c45b0d8d030607785d2817b013c060810b14ae390451385631426049c54081d914f6241c179863303aa29b492b80bd07ee043a0eac21f03de25d43fd4127809e03040858a571c82284c10f8127144d06a608e8d9a824f0c1c1998801018e248c7de88331259042e0608a491426278c4b989af0a4e042c5408127005226a40d48a271aba215467141a9866620041de830708bd049e5098a6d0a4e042c5408a49018200a42e28a631352388c6868a27106e0d8c4918757074a2ffa085c0c114261c942938a4903b229ec28989070ac6013c0858029043e26a40878093024e36f44a2410f8bae1a5c0ec872503a9042e2938c791a92076453d8a4914da19f450989e312e626bc4508b4f1bae22d46ef87070cf618aa060c0c11426042c0ec8a8113fa06cc52b8a4900861c944f18973135e0bdc01489a908760da404f83190196043c6168a750b9a06a4220844b070e2e2c47f875706220efc1694387916a233c6d98477198d06a62e680430a5630cc44d88a5169e0c4458b87d9116a331c19581a90525043e52b8a4913c625cc4d78a6d18f231b42e2863a821727f45248def14f503062af89fd1492284c2b380c108d2087c0858541135a356c3a5810f0c420e1a087ca13008629ec4838513021e1214307887103c2302a085c0c110ce159c22e845b018211a4509855f0e4a3c5408581d926ca2a043a6836711c611d46cd8df900e610ec27e83c8821710fc52489fd0086120c43688b90ff103062b3855f149227f43928a132416156c2cf81a12366150421f80c114f6144c9a58b808183157c392855b241606848d9854108ba3874085910f018207649b28a810e9a0d9c21d88e3229606046fc45678abe1c9437b85672416156c0d091b30581159e37b8a1313fa157c524804308d225242a080c70366046c2b387d49293134c433cacd1c391bde37b81d38abe1c94905855b0342074a37bca1313fa292402184690dee29ec2898485222e219a37bc469142629b42af86f7144e362c4ba88ce8def07645408a6d1b1610ec467914b1716093c63d8a748c771bdc341863a927f038c29f44fb8cba198427d84b08dc73b44371493d8b322b8a495c07109ae118a483c90714ea29ec540892b124a375c71d8a48920f24f4483492d9cfa366a495c92d14ea29ec495890794ae241c0848a12920f29d442785cd14f645e452448fb9bbe241c47d492d94ea24b449eca750b9a149c53d884f14922b740c79179142524b653d892b9b462a02483cda71b6923f60438346830f157c70e81870a8122ae8158cee909f3e0c9c58a7a90531c0415483e1182627923fccb1b14911d7622485ee8e87039406244f98e8606242bf858309f200423a1c14b15ad174e1a4820b173215041a3845b199d0d261a485d306991c068d382a9094e1a4c2c38583060605322e9c7210ba6333a1eac3d5091b38fc1e9848c87ab1c045c980f107aa150c303845b108d1c063a18701173a1d2e2ed89988e87150c380c45d23a912362c98e3f1726082c246834b0e42333c355c45b0c1d123671f820b0b262e4c29d848c8503151c18c82811c7e16243ae820b196e0d2c246c60f1fae2662140c319234a2e4c35580f11c364b246398722814b01c435580a48327064c511828106b2286a140c281144a064c51189ff144e205472c8a27102a1adc3ac821f0e5a2aac489890b0e2e37cc5708b3d154e1ff430d835b0b3e11a407e855d1ed61c74246428193fe064c511821f13d226ec4a589870e5a2434489890b122e2b8459e8aa70f3a33a450a87011436289c3ac8815007e0a0476a8e59216e36841ad86b70ffa04042cf87430a9e2872380ca2306b31d6474e8a268327285c4f489ff032628640148a1b036637bc51081d9144a289c3ac889f18dd064e4ff83670326087c392855f1ab6366c3a6874b01fa18b43808063144e1d6450d8c9718dd064e10f89e91376252c4c38a170086157c6ad89b11b36188407e8a2105e634643fc87ff154e44fc427835b06b2064c1f5831306220a4a40ac759168117de52e85f7213628820e9d1b3221e074a39dc171073d1c3e153839e8cdf4c4c4ff44d993e2035452541fb883a0b8c387404b8096241a0d6c3c1171d012e3a88c9500962624394890b167a3a1c3a88c9512162cf476a8f2512262b84142890d17162a248c3893e830f134c8b140a38c360b1c30b404b8ea21c945488c11009607ec1de8307030e146c495855f0145061e0fd83071e4a3332025c75115223044792804b0abe24ac0c3851b06c2347464a892f18dd012e3928bf7162a012a051c4d91929012e3a880a311fa012c1e081ad192a0fbc888404b8ea234f410f80a311fa2a446088a890cde29943428c950df20fbc36b86d5009616b4080892c8cdf1d44337873a830f028c47e8d3d00861d445488c111e4a30fc544892b0a360da440a8a651336273c33b8c390f4e1bdc2208187219a233a0c3c751152230444958c3f0a36028c47e8a891a7a010c1b48815139e3c944cd8a650cee24f44558cc710d243bc2368635127e15b40c385728def1bdc61948158cde1a142279217133e274c3d386f78a560c4418988a10f0a21b44a440a38ea22a44608872517ee) (ReplayFast.packedGroup 6 0x145c352418194fe1cac4858aa712262b844868b8b0806175c53a87510e42170c2f18973135e278c3a987570cee19d41d2818123b6295c17582f114720c3c1db888318721e9c55d851d0fee0e44134822303960d540fb925f081b1b34434418197161d442018757074a2acc390807100da16746bf820b03021842201c403081a02bc014890723b6019410392d0881b02f40574403880629fc23b8a2725d2476c52b872d121a244c5a78b8b0ffe2acc61792d10c12284c0f0843f043e08e45c7852b0e3210345554403817a100c0144477877a11dc0148b8f14fd11de2c58403160a02f40f090a314fd11d6562811f0811100e8ed858b18e10f9618e83a08493189401641eb823e2e4c30841b5a0ae0d2c0638c14823f06d42c4811e836b180456286b5194e02f45138a7f0e5a24345a783250b12180408f86b52636162452b843f0a6603544fe80c70c022b143568201036a1c842ec8248836b2b142c4843f14ae29fc2958719064a1804356820125a21ad450981b503d634020dac589087e295c53f86010d6a284c396890b154e14cc06a89fd018e0c942c7814b036a34540904317a6820de42c142f1805202bc1758a2715022e2c3a98665192a0bc42ed8c2285e300a4016877d05e217640a684f91a364232178cc2f25d2118c26892e685d72a040148c8514fd0a9e28585a10b7109260a68e15018902be0578a4883d70f8455540af815e2a0453f8a7b0e52243448a8b8b1b4e07ac53682490cca4c942eb82a7144e0bac968860f14c61bf421f87f9172e0e9446989fd1472295c91c831919890bae39489131bae08245098ddf15021a0433f8729122a369c4f18973135e18aa153ca7f0e5224345c592aa849329fc0578729121a2e2c44841eb94fe02bc53d8d8f150102be3c08a7f14f607ac0578a49054e178c394890d17a60bac52b8c79195a234c1248a6285d729fc5248a7b0f0207ac05782a70e5224546d389131bae23e453a86670e0e1fe48c689fc854f28e44f18973135e29b40058a9b14ea298c1538f8305d6295c24682f10a8627f43a580f111f62e4c7018a1285d7173428d872911a636e46b78a8d1226169418a83170de60bac14942f1891a4682153ca9b14c610fc4698a57091a117496c41bb8b4a435a0a4c47109c6139c2b640af8f0207ac513931b14fe086c0a48a5714721cac4868bd7191a02bc62b88a31c7a0e9c19780c7122a369c0dd87f90ac227f20ddc53f0a82100c23040af94ea07ac3c08a27263629fc10d814914ae28e41d38a7b13c625cc4d781bb14da1cac0f4911f0cce171c7fa890d1226245448b82f1087e220c0638dd71b4e1e7405784250dea15046548a930ac21fe435e8ceb112d06ee11885e3249e298c53a83a712e626bc7c1872d23f2243448985230a422f5c6eb8ae117124af400f8782829308c451c83a714fe29ec4b989af0a4e1cb4486891317ae375c5708c8d065e078406782a714da06ec19d8a751f0647e45c48f7d02910cee34b8b27001a1d8c31b8c54837729b40f085d103762ae430c8a7524ae1adc006876315163152178c9170f3a2f04175800f07ca1afc13387e8854f28e453f872d121a2f5c7768c8d17a629ec4f18973135e190c0f489c9169e355c74141eb8f020a9c53a8519117626a452b8a7f03d629ec5368729121a2d3c296833b12160bc40568f06867722ec52b815501ae3a3c1e68a2685e3146445d89a914da295c6e08a6308be0dbc4f18973135e1cac486891717a62d3c5eb88810f3a3bcc63b80c705e20e943b28aef02d2243c19d8643022610ea19dc3a506de1d444f18973144e211418c9109173e0a5444a83e108364c2c97542f19352295c63b80c70e56245c3ce890d17a637044f18973135e0bc451383cd22121d9457781e10cca05a42f68b9f0b960f8486d90bc85e32f5c5a78bd30c862f1c38c830b217a14aa0f5c2a714ea1e041b78a7f14f6278c4b989af23de307c34b8c57164e175c0058a6314ae26a41d291f1144e1cb425a8af109a637047c88c77121a244c32d800d01ae2f5c4408dd70d6e07840f5832d05e20c2c21d42a78f020dbc53f8a7b13c625cc4d782a714da307c2a382e514c6295c4d48a270e5a3e4463b890d1216035c5a788810a560cec19383b91ece34942ea843b0f1a12e4543433b8a8e295c60f89a905ca1cb44868b4f0a56245c3ce89131bae22045138c7701ae3e44531836f13c625cc4d7833b23e212d423a843b0baa0c2c54644758c663e0c5c4433b91b6307c2a389a914c647bc4f18973135e1d9457786650d5a05a419d830511fd0cee319839d03120e841f0828304c2105420b81b905d60bc40d581e30a710a9e3198a7b0bc611d45138319079a23243b2876709ae01cc157833b054e45345739157074218a41f0872b223e0a5c48b847706be1e743584475860e11d223bc3a5132211dc52b44758e5624345eb890b0b8e0dbc4f18973135e349423a80af0a46147c1978a6314ae0e9423bc5890ecd11d688f85c70e56242c6928425122e1e7448a8da71226375c48688db17ae199c67881e903e226843c78009101a208442e847508ee0eec3f381b108a61074175897a88eb3d8425c847488ef171c3d787ab101a1e2c21189c108eb191435f826a88bf347c3b1443b8f221eac3f0878b0846429a09fc17502e204fc25780c487ef038c2a043c98036)) (q (ReplayFast.packedGroup 6 0x3c6229cc0331ac91466019804121c5141e020803323a513f602091e089f7010442244f9808200cc55044f380663c7a25cc033224907b6019804103d9126601980411391121601989bc890701044dc44778082419a23ac0331f8911c60198f7c846701040198232888b00cc0208f9c885f01040198f9e884f00cc0208444884b00cc40f44038066010478043d980661e3a004c03300110ede019878c872300cc654436b806601043cb436580661e2a178c0330f090bae019804115250b3e01980410f6d0a3e02080330f650a3601980410f2509c601980410f5901fe019804100fd097e0208790849301043d7405f8082017a0fec0410f5507e60208aba83ef01043d3418d80822a5a09eca1d0c0628242a88a6a82330c3c51a40f994fe28d4534809d8b8a0f7204dc04b18c900e63d0855a806f0104019883b061e2a7475a83f91e66435487084eb1e0201fc05980b1101a220c7238385051e3f2201ac37d070a056c7fc40338066269c01b80350e56244c4858ae101f100ce04d8033133626bc01b803909e62fba04dc9af0066266c01b8039130e026c4d1809d0d96267c5f789af006e00d446b8ae11c1a24cc08c8fc71315046618c872503921c8c2ee811918de265a08cc02910520534043858712aa476a04ec1d91356171401b80390c3e233c5708933153a1dc43b7808307c2168c4cb802923221c044cf409b935e00cc4cd8037031a1b045f689ab15c2024c4998a9d131500ce4d7809d0136260c3928037007200cc4d18621037e020c08c8bc5133e07f477c8c9b1242175c33084330d8d04664c388d71c1a1512019c037006600e4360861d15ea346204ec037007202744d581d90126268c4d7898b0d82363454e409d813a26ba07ccaa7238a400a04ec725013a265c01481df12fe1c9401b803500720fbc1ad883510662b844268bc51fce267c6f28082813b168c07c8621013a268a07cc033006a338c4bf8adf192102766a8898e813718946ec897f031e26ac0198035036620b44c381191001026602087530eae15b42b7829d0976056c88e40978bb617641fb407986224c1203bc143018901d636580f9085212a202ac27f04ee051c09e84a500e5014e52e81d914bd014643e8498804301040108033157901060fc89db013226dc020836106ca26ec4d9805113be042401480971395014604c89b703f2276c020836103ee26ea020c1f913b61c9404c89b7013601e403b807500aa0144029809d170e0424312862713be270c02089d70cf241b466b409d83f2276c04c89b7138e00a44e589c3013a45744e788b7116a063c41b8b8b13be440c5cb87571002031c4df83a513760c64146409d889e014c02a8099013a250c686422f891a150c22e845b20ae211a10cc14100e507e65ee915c813345740fc88b6812f025c04c89c70a3628a20fccc09203107de1de90f90d9d047e2a68ca70d2e182483984c7266a38fc8ea40bd9f5a08645f784e908e102164ac85ba80d301a453d80bd023e21bc524862514da042454086790e4a021457988b51b6a3c140e6411f80d229ec04280bd0462295c0148a63023e26a4392815d14da292463c85131a1a318433e8744823f27f408f8725010a02f44d2874c823f01a405e8625176a22dc3fc4069810a02f40ec806914ae00a44d4822f085e289c3928b1480d302f43138dd900d102461b280ef214a456c415854112e237a2034c11f010a01a451381f7012233920fbc0bd13fa0c1c0ec8a81010a0ef40d9806914ea1b9c1188973135e278c53181f903ee1bf4888887b01a2249c49483eb07da1e7420e8c8f0a820bd40f1843f1032206c3d98abb0a0e19d43f54069817a076454086270dce08c44b989af00d2298c11789fd023e07dc0d98a2701920ef44009111123a24a46b683eb060e1e7443d841d191e0bd42fc8819103a07a46b28f1f1a4d08be1c080bc83f3031c0fbc1d91502047c1998a26823f203c05e4069817a0214048853f018e01a451c940d094e12bc0fb89fd03661acc51380f100e60d8408f41f783b220ac26a80e307b239d403982fd03f101a604280910a7e02f40ec81f713fa0d9426a81cd1cea1c7438f830300d22ca4071801d04fe052c86e83a283ef0244042853f0e4a02f4042810d018e02440ec8a81162a07245138fb313ca0ef42c1879f095e2f5c087884b17fa35da042ca8514ae02f40fb8a27045e0d8445b88b5106e2e2c1248a81172e28e418c8029010a298a124c0bd031e31e46a48a5683ef158c05e81f7116e22d45da8b8b031e4aaa117c563149227f40268029017a289c1b08a5714c626a458d81d90c4e0b3c5368d0d0b8a20dc5ff892306d507de4fe8a4914ae00a44d4842f03b22c6a0f5c2710021072e4d3896b152902e621284268123024453680bd017229ec0148589150219e40e5882b0aca289c0f5882f12a210fc8d4854083d7024453680b914f602f401481cb1056289c2c490871501072e04880290b12161c29380bd189a1c940e981cd207a0d846ad40b9817200a20c0d1db1ec642242098bca8173024405c80bc823f189c415804d04bd02460c0809115021624562858f023e3f5c0f584750052082c10387210bb229fc5138a13060e2aac98d83e1029a42220c0c02d049202f2048c4030e3a176c2eb8181017a00a448391db0b0e24e410382fd009a0964117809105ba) (ReplayFast.packedGroup 6 0x177c2ee83f684b7157c89b89ad0b3508861098a4b00f229643928361147a04244078b8714c229741108db513e2390483e80ef18a60934269859b02ea0d32110c6792045084e1668a5d0c4e096c530822113e201e452c895b0b8a28f463686850d06084c2278801124620bc41b8b1303d2159a166c25b14c201e452c867918da28f212dc22113e21c9c0298a3d00d201e452c85130e4a256c2e286c122e2158c33d863710d633443438d508443096c50d822114c2024c041872700a628f403486c11caa36d2110ca3d00f229644ad80690b8a31b46348685044222dc45a88b31a762e2c59e83730e9e174c74387710dae0a3a110cc6d0d0a171463481b3089e111c68b8b23059a14cc29580cb01a614740fb82f1051e0fc436b8221066f46b43b842cd913620dc59e89230b3a174c72e425b81aa01e452c8727147a3e5c5a788b51cda29846da80528427338c50d407980d201e452e86210426096c50384b714c2338c19b407984b600ae3608a0707de087c01580790ee1084e16684b704b6281c5308213066f138450d4213842612dc3bf86210e4a0fbc2af8b8708fe1c8466783370c1911fe12d8a07043e1c9423f88331a760d6c07e8c2d0ab6296c2348bc488ff1c94498875e859b27c41668a4a86d343bc1b442cd896e29842158a1b04b6402c041831903661c941f7889f0ebd096e23f82cd09b2286c454804d041218941b0825a89b318946ec847f096e298426c833288ff1c9449c804d096e29842bc847f143515e61f78725060e157c76c8800842701a410984b7831e15e2109c72504262974310874900d212dc530870f14360d844f883ef1c4e292c80581b30106227c18c875f92ba30b452d470f8666389c26c421380d2298425b89f107de1c943608771126220cc69d8dbb140e33741098a1a896f1c9490c8a0700d20fbc10f857914c212dc6ae8a1a8af3281c393805303b21aa42bc8083012600fa371c2f10f091aa618783f9005510f621e831c83c7099c13281e28d4709a4178461f9c3a22b46cd457b91ea23c469d8b3d0fa1154e2698537a07a074a060c56506c60302232c46503ed14d64b285b489ef03bc71f876108c5132e10f82aa894701c46ed446386be48d2204c367170d0f6e3b482b31c7d0c5e2cf85a31a0e297a181c0ef06be08241a442ff88c62dcc17f8516825f117409742ab98de34fc86541b7836e183a150c841144d09760d5861e840317343608b3f0ede24c44978d3b11b6185c2718ec0834317642ed80e0825f1a8c30840e992e61b2c4b1402d811a052c074801b034200b418c875f0346067c2bf853509ee161c4aa85370aad00b60d080e90036052c01687510b1206547b8857f062e128c097878d23e21aa43b4402d8342052c046802d00cf1b9427b920a805b068403380e90036052c046877d0dca15fc29a84f70b0e080438f855307c2097401682ab07423a2c150830285570684033814b011a1b9427b857f040200b412e85870aa60f8429a877d05560ac4181c70b25b64ad4632933284032ddc07e82010e5a24344858b8b154e04fc512869b1925080653e8a230f76373a0d0c0e9049612bc2ee8f7123b609dc9cb82b112c904fe025875281d3052c09f857f0b1214d418e80e904ee250415582ad00c2161c04781a10efa080438e865d060600b45b986e28607052c09f85350afe0c74844819f011a031429b90d28403052c09f857f063a14d484480e9033e072406285370ab106860a5813f0a6a0c742039088827f03a418e81a303423d8c09f8f7081d3023c2d9857a80cf052c047870f0402019c18e878f21120e8c38e91db0a6a3dc40d0813f096603a426581cf25a104fe0a5839d2112129c1ed813f00e5019e2048067156a0c0c13b91da8813116c2ec801b0e1e08040a5808d0ebe0c64204878d0a69102601684088f1b006c04691db05063dc42a18965094647c4556470f8296023439281dd0e1e476c29a8f7103461e342a1878f094612bc039828302e225923c7c1dd0d8e03a23c6c45b0d8e494a387c72502961c3c22d831d0d8e4bfc844470f8e4a07740a5840721121c8418c84090c4a340430782b10e1d08060a581a30a6a1e3c3c6814b034614d40cf860125fe116c033831d040203123c7c14b034615fc29a853b0f1b00b4047840915da17642bd478ba0c203123c2c6770cea07da3c1ce150ab1030e0d881ab018607da3a7d0a9230e07da3a6c1ab02051d161dd89608e031d442e287008e7b2c5c5538dba8e0f0bc40fb470194ce076453546fd851e07da0e5d14310f101e6498871711a100ce0198078808301040e546f78082447221dc033008210ea022c033008201121b4c04106d11b0e01980410d851bce019804110b1078e020803303c50ebe0208033075d1b3e020803310ed1afe02080330e79193601980410c991af6020803312990016019804100091ad601980410e9d1396019804109c90176020805c8bfb00cc2fe46b380822cd2357c0410d5d0a4e019804105250b4e019804105a51ac6019804121791ab602092228cfb01040198bc68c87010461c463b80663c2231bc041006633fa315c0411ee518a6019804110a5187e01980410f51180e02080331a15012601980488bf3010470c45d5806636ba2e9c03300824ae22cec041006643ca2b3c04100662cda2a8c0410066497a2a2c0330082))))) (q (q (q (q (ReplayFast.packedGroup 6 0x242c48b8b3d154e1e747438771168a12e463b80d9858e1efc05680d902c22582056c0ad04590b1e3e3828f1a5a0b1c1ad44b98e3212e231bcc7722ca12e628f8402847f00ac52f8a6307de0c944ad8a610d92292c3968c650fae18dc164890b216e08fc3ab8b3d077e1ff45a284b88d9300ac52f8a6307de04341d48a2d063248e483e84d322961cfc50380790dd216a430f44b98d6a167436486f6847f298411f8756875300ac52f8a6307d21cb4486890b122a245c1648b3d154e369c3ce8a9d1d6a0ea401b441187d212e420887dd03f20a2c80343a987d2256c0d98cf9083617041d483ab0d9e07dc2868a3c806f2d1418780370006100a3afc74b0bfe232a3a7c30f07c62434485891710762a9c3ce8cdb06fa0dfc20b8415051602c4061474989be16ba2f3c7150bce310a3a3cb4f17a614ac29987150a3e03643e2825f05320a742f8423f821a00ac52f8a4b12b61cb41df83c1121a2d3c5c587530d0607f43e18e290a562eac29940479f4e02140238411047d1cfe077930a8d571da41d2904a8a23176435542f18b9e184c17886ef0a2207da39cc30d06c916be2d78271115d1c3e33a8c648e0b040455441538b26054a37fc1a70202045200fc3e3074e0c1c486890b17ae20ec55387e7199238c4197801f06fe033c0c1813911061f7c28e836485c30c3c1d68e311dba0df410a82e08dd300ac5d28a5e84333ccc86280ff0319015613e827700aa00442508fb704311b1e34181f88d7b0ff4354c5c506e61afa343c3ed05d519ee8c4831106a919e640c82f48c6f00ac52f8c630056297c31b8c85143518de0158a5f0e5a24345a78a630c6e1d4c00a903314b219942608a5b14ba14ac2eb8c2f0e32281c1f78aaa8c6f1a0c22887531b6e248a2f5ca55190a294a221c4430bd5189e3138e1e8c531f7425b461f92162cf41f78b451daa183455582cf06261f2c081460d843e383a2dbc1a1247d15ee28685b70d66105a2bcc0eb03422c122b3c2a913c91566247856c859324546d3890b167a0b22287cb4f0e2a392c295852d0172112c2e883c889b3309c65988c2897b06c46ba42db80d21c9416d859f0ab203f47034413805227bc5ab91b085bb00442da85592366104c29f85410e0a062216dcd8900d108b60548356845708ac11682db05ba3b6a22ac027004614c217bcb9701050b56501935f148108763e485a10b4a0bac081905a82b71b5403240998a4e087403482f7125e2e2c3a985a30a3622042b684bb0eae0a742b7815b126a369c4988d3b05aa178c25e80270846017c42e84551a8a38ac42d8098897b0bdc4988837191112de0558159026d0b5629382d5043911fe3ee82ea85ab0b5417bcc6f00d10b5637f802b00d224bc5c5813f0c661d5c3a9829d126a369c440851b0b4615b42b784bb02b60bdc31e82d501050bde51f895f1a8a1bda16ac7510a4e01a44978b8b0b4615a43ab83a5126a369c49888371a1a22741de8d17142e27b41c0805386c6014a10ec02904390a9e1f18bcf00c60b540c782a685ab0f8c5e7806303b20c3c28d8a43031e485c53342a785aa28fc4a981b307c60c3c28d85c5279a215c39c8831109622d45ae822504460d5c20b81bb054e03fc1d483ab084d0b561f1830f0a3636d442888b71b4e0ea41d588370a5614b458f84410896032c0fe83650ba2215a120cb570979045e4f689ef13e6277490b40f3943e1e6412040b7925e220449888370a5a05642b74065834a1004175406380ca00a4015806314aa2f0c3ca8a8080cb01942af80b680cb019470f86270e4a1fba032c9951422087c540806314d628946d288c1148d018e0798a110e4a018c3108a8100ca158c6718a25060e27142658a7314c2175c34781170052135439f82f7002103ce031838100cb02dc2af80f280c7291c53c8063150200a46df8d5080c7157c53c8a4715021c943bf87470c4a37ec5088c751bbe28dc478857b167a29cc16a85d70d8e019403192a088e712c432f444f872240ba223c72503b90fde2ec84330c110c6e18d8f5087eb1ba42e043c9819e035c38342cd9a22336450141278d82049a13ac4731c9909561518e3e8427164c5e841538b2238fc2c491f102a609520c8c5911c7e162413a83c8830f0924410416583de2d82094c191033204a2070c3bf18d6367a03cc02b1e51014e18c8347068a3b2c5d18941052e059400b801901c100ae1098079010606fc10e8a4b04260fd403487270056014c53080790106084c8ac8a0680f31c9c015805314c2061c50d807914b2084c4498a06830f01a4166818714b50fd64ca89f0859b084c50380791bfe29620c3c31900f2087452587251d46043c7568087030d00ae0348213005508760348727043a014c10982cd01261aa404142cd80d21c9c10e80530426143a10ec06914c201e452c8213140e256c1f784e114361714959821d0df231a436586d50d7a296c31483a5075a0f04498892f010607f441b88330222093c3e18acf042e1ac408680d91831096e3b9840107e60a3a110c61f226d084e1108a1b0426292c12d81d90c4e298403483bd100224a43ce8e1f07ea27c212dc2131496096c0848a6084b7297403c8a590cf2088450d821314962a644918925124e20bc6eb8da712a210fc51e8a5d00f2296433c87511c7633646da8a5b0d6e27c42af913704b6128c8b684c90cb6) (ReplayFast.packedGroup 6 0x3abc04580bf0b5a11a43b78931125e24cc49b88371a7622046eb879d0bee042c74d408f811e140427f80be823b0b5c5618a9f0dda0226390864e803b2a7c0aa86970cca00b4044827d003a05e404981d900521c943918305011700ac034811d024e2d5c045851b07de171481d411d974224c44978933126e20bc41b88331102375c3ce85f70216255c50c8a4d1fa2473c37484250ddd042e41b85f7104e20bc015851b102e3f3401585d1183a0fbc3c48d430ade3a4c05882f0811300b40148ac30e4a2e6c29a8663086e1c8c0449105073d02263928089017f1c942aa91eb0ac6316201cc53f0a82115c2cd402d821600b439281c9007202fc0a0816c817f157c4d6806f0e4a116c21881d30ab6155426a81070a0216d201cc0bf0e4a0724085802d007201cc160811d027a05b618e8d61021d04f639281c9017e00e403982c1023a042c35b8ea30bba115c2528319226e10f413a8ac7278a46ac72d8e3f08d200440838bcb0b3e01a4758876f070224c469d8bf10279047605d8ea30bba12941cc4039817e1c940e4855f005a09dc01c853d1c3a0abc390831d08664e5a01cc725005a157c05f8039079e09dc038811d21120c7455a859a823b1c94016855f017e00e41e7827700e207241c7819b0b3500e613b839b073e1c8418e9397156a10dc01c40bf8e4a157c085802d0c9202fc32590b51956043c1cf816d00e62a7c73a8f9500c6047416e8541018e0ccc04042dd8abe1c9421885550aee128a08ec55f0e4a14f470e84311f66156c08e92e482db01b461284388217042c13b816d0e420c6418e855f05ba199405f8073135a116c21881d300d203b42788e3f087e018c4c983810ea6248c6db813c817f135c05f42dd8cb62a2c25289ad00e505b6392802d1db605b475185e082db1c94016810b04ee38fc16e839d02ea01cc75182c102da233216ec10b0e4a00b476d8ea304ee050405d82c100e5042e0168edb0e4a042c0cd872124ea0c720cdcea3029a0e8a085c02d1db61c94085819b055f3a8c05d83a28337066c085802d0e420c6418e8663086614f42b28e5b1f661cea0cdc10b005a30940ea819b153e166a0cdcedb184219748a591f10e42177405d88cc8217042c0cd81d589ae132432f419b805a042c612819a82171c942a1810b0bf5066e39280730336043c8dc8711133a166c2a1419b805a01cc39085d71d1a166c157402d8e4a00b41ca839703363a8c16b814d0176050461690f5055e075454f8591251a11ca0eac02d072e0b5c39283951d4602ec616819b21ea0abc0a0814d03aa166c25091cb0cbd0abe2fd854283ab00b41cb8725072a3a8c16b814d017605040cd90f50712018c616838b00d20b7432f8665239601cc157834b0102075440143899cea197c94682dd8962319c264854285af1c940e4402d8e4a072401640e3942e377c4ff402d805a1c940718ea30bba0e4c20390f50cc610dc25585b52415091655f806881c70c74392810f048a19641d080e3117647c43b084c7226d091632a8725021e0c7494680e30a4a38fc1228011033e471c0738a9f0f4a0e2432f424585ae0624561865e81c74a34392831d0aea00b4071855f080e0b72071c31d01c61c1c06284a3033e0f7c12246558e4a043c18e83e10d6e195487a83a11d5e0e9403481d91be2018a160c55f058115d639283191d4607246558de502da03140cf857521ea1d2c13b83891ff51d2e5d1865f2396452a2bac6591746452c26484c70a8500b639281c9005a102c87a85750b0612bc2f0c707044115d639291db245217840308ee30aea157c721855487bf05d41ef47078aca24fa375c7db03ed1ba636085f78bee2942327c5dd0c9e05041d046c983560fcc20b461f9266375c1664615810628d2303c74b045d14560348a7e897312542478706878f1cb401286e703e207a40f7890b1e0e245c3ce890b167a24345eb851b09e61484291881d07220edc3e283c714720e9c8c9832f036606c406d43c78b46056e0ad876e87530f3c13b82b385fa0aca1adc3bb065d08be2a1822f08ba181c8ea42c783f2260211fcc8103f908b634781f58bae197432d905d249101e62ef919e8057298c1168a1b00f2242c5538da514c601e44858b3d0ffa07d4531822d143601e44858b3d1d0e3b548c082eb121a00ac001800720d2044c409402b94c600ac52f81f50b8a08b450d807912162cf47438ed523020bac14789170f3a2a9c4898ae1121a2f5c5e9895b057a08fc3a2877103ee18548b7830719260d3c059c0b308050af62e291df09b207c4186876d0f360e442108bf083eb298c03c890b167a30ec53182bd045a286c03c890b167a3a1c76a9181059e1f2c14788190fe6245c3ce8aa7121a2f5c3b686c1060e36946498acf1d26088c17a81f508360cc40d98d2c857b01e44858b3d0ffa298a116c02b14be08b45514295852a16ea116cb3d045a08fe1f78a62845b298c743822d13e20ea43b98771168a0af411f8a60857b06cc0158a5f14c6256c3968b8f0fae245448b83bf1b4e1e7420d82bd052b16746238752847f06cc0158a5f064a1d443968915122e2f346d3879d0836105c15e86cf052a20644218887078e016c0b085c10dd6313c28a422d875228b418c832514c600ac52f810d07de08fc1e6822d0e7e281c397890b167a3a1c30f422d8056297c5318a4b0e5a)) (q (ReplayFast.packedGroup 6 0xac00d808300d220941ee408b909e018c96d809904e628ea01cc06706c61c9472088bf0aca03bc0ef804f049a03ec048834d199e25c401c406781160d8405f808f00ce014a05fc08b0036020c0ec880f00c60296034802901322d5c31e408f923e022e01f808b00c60264004801b0106213c07a80691ada0c3c6a0817f043e46544f3408b801206540ec884f014a01a2004c08f0012022c0e8806c811f002404580290036020c015830f022e023c036801b01060f8c28d81d9061e0a9c05f884d116e03043808b33141903069028db5140502fe41988170b8a3c82047c08b001200a403681d900561c9c4f78a510e6606cc120851480a700a401580690b46006c041808f23f624c449a88371b4e014c5d4408f94a21ccc773408b80121c9404781d902120744756862d01162e1c19c8086811f02fc0048b8506c200fc04740bf8efe02fc033803e817f0d8401f405183620972004c01b010601a400480c1005200ac2d180e3003601a400480c10bae05cc46f802903b2041401585a3208647ea004c01b010601a431980bf114e00ac2d187fd126224bc49989351a7622046eb8da701e6076408280fb02160f7429085230a362d1c57589570d821b147328f271e720dac00480510ae1042e6a285c5147d03ee392890309ee314a079c72506c6158c0e640e38c7a018a05fcce3007e18b2052c02b0b46006c041876f126a369c180817c8077065401d83230055024e32081e30c7d023e031801b01060d74842868a80db018c04c801b01060f8c19f40678e4a04243b5403f83b2018c04c801b010600fc9fe8a04807f01a400d8083061e157c1fc87251f762e2c0ec806300360bda018c55f170a389c6258361006218942a98d5a8063157c29f91370352088200ec1cf1771006e01f801d00ce01a4036943b0062006c0ec80630096087c1f78af3106224bc484406d80ce0764031801d0036012c03483ef17d5019e036801d109e00fc0338063032a00ac03481db04a231bc333861e80db006c00e803f25e1019e00e801b007e012c57988f3119e213c0258f25059a2bda01fc01b0062042401f801d09ba00ac00e884f00c6012c122403f807e006c018801d0212018c025855f0e4a2c5474880690eb22faa01fc0310212018c2af82da806300fc00d8029005601b400e8a510062213c51d8067143209cc049806280db006c00e81d900c601a40258d8480cf0c1c526801d149e255c014802b1e4a0dbc4278a510e0600c437788f511e620bc69d881711b63d9c8e7893b1cca148c3bd83d9009b2034841403f80360264031801d03b2213c04980290056146c0348f2507de24f4079401b809a00fc00d8029003a019c0ec806300d202645ab902480cf00a4015801d109e019c0498193060e01b45288a6f141a146c3f6406d83260c1c047851b27ae410405f8f2a80cf018c04c829e809b00fc00d8727031e20b4031809914320ef42098514807f00fc392856300ce018c0528459063a07740268722807f00fc037806d014b2b54392856302ba006c05281d9020a00744278029005602fe05f851b011d02fe04780bf01c6377c1838b7d148102fe47a88f3106e209c69d845510d24bf4a008717143e3ae428740a5803a2b54392815d005200ac3938a0b15b227fc2e68307110624bc6378514807f00fc036408f9c9628148bc8a3a80db018c033c7250ac6057404c801b099a026400e8a4f005201a45ab8d52807f1c942b1815d0036077401f85d9009b3854849403f9726024c0148ac7014a0f3c2cb876880370074392855f009a006c2ec845b135a15040638067018224e47ac8621009e00fc0ca854717261c8c3a0860f060a01a40368129080e3402036c01d020a19bc00d80191016340407e83e105f22b8a01fc7251272030401f806280cf157c026845b0a8226b42ec87251956396a026c72503ba013201fc333007d0136047831d0abe007405f93cb0a7e013403681750d39013605f93cb058201cc89180bf27960b04039804d0abe150470a831d0e4a019c4ec87250811019e2af81091bf1013605f8e15279601342af853f0a820b04047831d003a1c94300883f0302019c391895523a20b442ff825906cd02fe2af87251a95023e2af844701764ed46fb408b8abe0b0429b854080a716e42dd851316e100b68b08102803b00740318099005a00a40348b570ffa24bc5c5880114321d5c1d289351b4e022c19080530702091a029c02d0052014c127408b80c602644008a190efe29446ae89ef1b6a28ea00ec02d00d200740ec808b011e1da42078ba1126200a40ec8093106601a41b78727007e00ac0448da50a361332047c08b005a01a416b801d0126076439283a507a2023c05f810f021603ec5d0410b9c2a042a07dc92f110224c4014802b01f604b482784131431042e392856324b903ee419831d01f6031407e83ef0f12165415c40bfa3e21c942ee84a51b2e1c8a047c3a5011600b4034809303b22e84014836f0e4e24c449b88370f3a17dc01583ef082a0bcc4ff8ad90111022e3938515005a00a42d1802a81130c1c3fe8789156e350c498892f06a2071441388810ade15b40588183085a0d943ef84b706b604da00ec2d715862a7c0448697005a047418e808b003a119c13a408b823a0c140168029005601a454f81550d2e2b0c332809303b21adc325808f0a6a) (ReplayFast.packedGroup 6 0x145408286730ce20a7c08285a30ede24bc440849300f6042c2b68571055e148c0d880ae855f168c5f3850901c90a7e28a85a3020a19cc0858cfd126a369c3614131836206ac37e40538012145201dc515053e14541f4836f0b46041433986710b8e042c41d8881026200ec31c82af00a500ee28a85a30216041433886730262236c44085c7007504c644085a30261014e2b780531dbd0abe38c856b070900ee323856d04d2148401d41318da21b4c31a8571026604c437e42a98832099c17a42a7910220ec80f813115a10a7e4978cee80a7185418a80528503220439a88811106413c18a854483a7074c4fd4275820a19a407d42738b9a003c92c425d8b9a1b345984259840e0aca02ec2b700b9015e02c805680030c2c000405580f20152129c5690b3509462b48596802f15a400b40198ad20062127c569096100ae2c1802a849b15fc015414d829a00aa0a1c1430055092e2c3802a848f162c01542458b1e00aa120c577005505160a2802a8297052c01542338b1200aa117c58d005508862d9802a843b12b401542118b6200aa0f1c4af005502f6253802a8047008c21d405d85161bca02bc05700b9001e00380bc83bf1524079400180021aba0eecb17069d076e33e8b5283b317cc1d740b78a3602da0e9c71b01e5074639680e2839f188c59d41cd891a08ba0e4c51b0ab106e601183c88353133c49541a3804e1ac2012c0250d59066e0388954832b009c31d411f8bae047a0c9cc2b0215054e18f8152831f15f401541818b0a00aa0bfc0fb1fd60392092cdf30c2a037c75a83a70f12350c497893710761e74092837d0e8a1054058828b21b1023e70a808e82fb0e9c9dd400980123f720b9c0090bd505ae004831682cb00249e4415d80120ba208cc00902310106004804081f3002407c4157801240b20aac0091179051e0048496827b00244c4413780124a0209ac0090f7504a60048210824f002495a412580124cb2091c009091504860048d66823b0024943411780120db2087c009141d042e004896a821300243c04105801229c207dc00914ed03d6004877c81e7002453e40e580122912071c00914a5037e0048a22810700244fc4077801218c2036c00914d101a6004862e80c3002453e851501be167c2d1802b00c21adc36d88bd05de052c1f085850afe37c425386571a3649ac1084061801229f452980df0a2a168c01585a90b4e167c4b58069124624744948837104e20cc41c879d00c228d445e83e9075a01b4041812d0b0a15fc03b84a71a3606e4039815501c61b5c17540e38fba11d409c80ab0a59020e0048a3502320dfa03bc0090a2a28d41f48a7d172a16145b6857f094e333c68d807301ca01dc8308011080a0b82036c00914fa28d41d6851507d2168c1198a2280c3038c03089e5010601b468d83df16da0c741ce40618bbe01e4767827f063e1c440a283a100c2484a036c9e50106346c1ef8b6d063a01b2071c3190ace0aa468d80830b0a129c8d3914b00d9020e0a28083029901b65ca818916da01b40084069801214542d1802b0b3e29f44b58801172e1d5c5118615077e0c642b382a90a9e346c5348e330b3a0ad4034801105de052c125806c81bf14543fe800914a602fc4b586330dce24bc49a8b8b1b4e20043a987571a2e16e41df84bf0dee1d1c2f18ac8818300145b240a388f6028a05fc3c1097902be3758136814b12242b84099807248e204bc2f506ca2072048c0091309015632e80550cb5023e06f80c481171b6414688ee8107177491492ee80db068c0cf85851cbe0312034c6e5172a3da42ee814c80c714ac29680d30d61014e004896b146a29c409a8131097100e683e84d30e7e40548c6914b237d00a6540802914f627f428a8973007229b40298a27060e019c4868bd711b6434403180c701da05941988b59065e2f4450981e1074a0eec1c38769005638fc1d482b314ea09842e388830a4613cc25c81fd0ce21912031ca81005229ec4fe806709e2084c03140678e561452031c9151b4e242c553890d17ae2a044fe84f11c7e0a242b0815700563ef421f802914f6014c5138307007229b428a89730a4e018c20f8435183629d49a985c70ce22a34357852309e60e440fe821d1ebd018e54089fd09e23ef42c8802914f600e42304053807229b428a8319247241f41e68589087e331439781e115d100e601c803f879a0a0201cc5150ac2289c183872d121a2f5c01f80c71f6200e201fc0090ac213c47de85910b26116c18e81531c2a424c062814702d60494091812104a62cea01cc0c701da2e4c3b4853b012e2c1a018c009015d00a600486e7015d006e24687668013002400d8083037e00a40188625031e376403640298036020c0188029005600246f9803900d2014c2d181050ffa1b04498892f126a20bc4198d3b107624046d3810b0c32205c30b8b4715d61a9c2368bf90bf100c601c803f02121dfc018403f8036020c00481be807715142b84039803607640318009007201a401f86271be6157c0bf82db19e900e60ec806300360294041400980ce00241c0803e8013019c671803b007200a40048067020a006c041808b168e0b52045c039005200ac03381051a0601a201dc62500ce04140478513001200e4014802b0116213c00d808300d2168c3ba89351b06369c01d408f807200a45a380091e4a))) (q (q (ReplayFast.packedGroup 6 0x1f0c02180dd0faa1f3c5708b3d06d1008e0d9810b01be04a46ba911121d216a42d383f101a21bf2010c00f020a00ec0418515013e043c01081c107de0c9429381b30e3201b408582c10c2a00fc01180f30cd219dc88883c103fa07dc02f87c30546223c49889350fa6369c06e804301090b060d9810b12ba24d449b8da70f3a311c0d98c6b240a3fb420b83ab02790a6e0d9813519d90a061d283bd0ed203ca06ac3b9077604f2011c665096a12fc25d867501e647c43b482330b4616f46ce856c804300ec041809f0366003c08280e30502037c0df80d50046008425f84c117bd008e14d829d180231aa010c51508560c3438c802100450a0607185150e2e003c03681050cca0b0413a80fb021203cc336866b05010b06373803b01c6020c04f810f0a2a06cc38c800f020a042c09a8ced12ba0a74498892f126a24dc41b8b8b1b4e1e74623841b05ce0b04730813c8583167468b409f8a2a00ec0418719001e01b4082810b0cca027c13a86770cea188c16080e30856037c1048611087e14ac44d8b4f106e2cf445a892306ea174c4ae42c1801e01b404f82750c46199408c81c1053f0824617875f0c21027e007806d01e60a7c0e080e3001e03cc38c806d020a082408c85152212031c09a809e857300fc1e68347068a0a5c00e429f823200fc0e0403b8076038c007806d0cca046418380df060603bc01f80f304ea03d483e811d88ba4b24302820b05fd00ee007803b01e61454082829f023a04d44ae89370f3a309a14fc7190e2e0c1408284b509761304295889b167a2364004895d153a191c1f0861504c247c41cd411d81e6145438b806d0cca04d401180df023a1b9c084828185ca0a0430a411d8e32042c346813d11c2239c47281b1054622344988935106e369c2958085088200ca011c0f30a2a1c64085866506120c2c18680230dce257409e8931106e4792011c6150a2a03ec084811d1e1a1d94498892f23e220dc4408023045d00ee28a8719001e041408586770cea00ec185830d1002248c48e8927106e2cf46d391e51d0e25741ba83f1084d00ee28a830500da041406f8009026a00ec6f8810f074a2ec201dc515026a0c4410f803b12b9070618380de8047479429680230a55058e004876e827b017c474868c82771444043403b8e3224c449788371a762e2c296852b178a1d5c21082d2802f1c642d1887f0edd003e0e08719053e00ec08285150ce619c42e3810b026a005c185895d126224bc49b88371a76236c3ce852d064e035c0dc86c9082a105c12481f70a3220345848647092210a4098800f1789005e33281050ce219cc2f1813d00760a7c0e081350e32185428a866701be469409d80172212031c04fc09f0a59005e30a80df079a0c1408285c70682023400e801702d204b428a816300e608bc2d1913b18dd058e28a88c7040a102c15a8162802f05a400b81ff041f08bc039416386260c440b481e10bc6149c085820f00e209440a6841f00660e4444581fd02c606c44988935105e369c589808482770a7c30a85e3027a041401d81c1026a04ec28a401d9746062400e41639d0e2d14175413b879a14a404fd2bf11350236046801d128100861f983f1170600842d185a708fe04ea010c0d503660fcc1f88b8318fe027c2d388a500420eec0b141c1826a00ec0e0851500120a7c08286730572169c3bc8931125e34ec46d91af0a2a147428f8009020a042c11183651012420c57c84e310b50ae628e851f0b8e403c339810b057216a43bc892f11b60b04111836512090b062d491ae8573042c27e932319a9070628a829f0076041433985c7102e24c44ae8515020a002459285a70b52171c44188cf102e237480783f105d6201c15b826b0382335215bc2eb10ea171c57c8ca10852216a151ce870a321dc214fc03b020a19cc338829f05450abe08582eb008207e40f488f6853f14542d385a90b460a7c08285c702160fa4004895d126224bc40b8f8f1076236c28f82af04ce09a402042af86fa32841d5846485530884108801082fb0fe40be87fc8547041433386710ce600ec14f85150b8e042c0048ce707f224c449789371dbe34ec41d879d055e0c9437c82b7054611d4238881b03ee0eac0d882a906f90a8e13482a2856f39942ea42af8b8e339c4988f8f104e0fe476f89370ce619c408580df055e11c40dc81f707620952157c5c704d207a4151c2230fc50a7e1b7811885030c2406f871902161d9482b8763045e168c6778281125d01ee67383f9125e3b7c153883b1ece148c0fb86a306f900ee2f1813d01c6041433986710cca00ec03d419d831e0674015416b846600ac0b5812d23d21dca03dc2330ed20e94082807b015e020a12acd1301bd02be11985150b8e178c08585610a7a03947aa818f02d608441108011056a33f449b8f27026a1e74098841680f704d403d4053846604140298cfc80f706cc0828ced0a29014e2cf816b049a131c624403b8bc604f408285150ce619c433285a30076014c03d83f10eee24d46d380af1a2e0ad400885150b460fc43bb80e3126e1e7449888270c2a04142e38083000246941e68319233a38fc1518940815f14542d183f10eee24dc3ce89351b4e24c441386150b8e345c04180e30a2a4a3400091a5079a0c648ce825522ad00062d1810b01be2adc000874509e607f203dc0530076) (ReplayFast.packedGroup 6 0x242c59e8aa716f62512046c319259202340cd406f803608cc02e816b01f201ba052c34b03fe029207cc48d0b2238fc0a980f882d7017400d823300de031c00d805d046612340a980870e5a107c4858b3d02ca1ff465841658e5a24545e687bd1b4e168c2d285a1104a29b44fe81b31b66045408d80ff08f6063471c40a5814a0d2a07cc319259202961028164812f0c64964873f1129006e00d876911f21a44084406f8e5a2434489890b122a2b8459e8aa7179a1ef403789fd149228e453a8e31061e1c14195825d044623fc27982ce80df35b45bd401b80ba006c3b387690212199404b8bd1087e3d5403780a51ada1cb44858b3d27462dec14f40a59baa080a037cfdb14d9006e00d806f0211025e2a180f105d9024e0db854280bb024c02e810911f1024e02e88f90a2a024c0779239046638fc3b084f718de168c0878931125e20cc440809719d2185204bc31904ee066c6be812d014a4772049c1350a2a017434886e707aa042c04181b3012608cc71f8c6f0b460a24498892f126e20cc3ce841b0256046407c82ab120239dc26585230446025a095c691032223e43b08e3f06322354090812b02c9024e8d291d50ed2046430a83a519f2212c424883b167a0dfc637812d017a00aa02ec515039a213c1ea806d01f604141f78f0d125e236c57f89370f3a24d46d38881126220cc4178919021e194c244800f02ae042c293810901261d9c1198e3f00ba020c077846280bb1254249848f036636d420d8eb70cf60174229409387de042c1d283cd082e1b2430a81b1012605aa0e6c2f9046631bc498882f07aa003c082806d0426073483e421385f208cc63789370f3a24bc46d8e3f04260fbc1ea806d010606cc20d82e307a60414007800909021be4130810f040a0f6a17cc3d507de04144ae89370f3a24c4417800f020a01b491c80830366105c1d2876917a203c42a181cd887e3ada038c21f021d01be350848d23aa0734303876900de01c41a18ed285ef3a744fe42f18db64772177c76705db2f44084408d811a0062174c3d308c5036e05680da85cb169417542e187d61a1a16fc0731c7e14fc0b8876885bb398c28a42db96f608cc0848c1305631d8c3b382b1031e09345788fde847708740c7408f843e331c877823b047211ec176808e85b3188c5dd42d78e42177c2ee88fc85ab02f433042d3828a0b44767814c85a3078c2ee865a844b0ffc36b8225066d0b3605e941085831c842ee814d07410ad673282b50b9e0d9215ace650c32185c11282928547251c1e2429f8b3e063a14dcecf05221c742ee87828523196c38880bd00e50a0e35c8770850305141264267817a063a12cd06f078a1afa101c145005503de084876681ab053412640c58c46384c08740c380da188c01f860b0e421764062408f82621702011d07d08b6333c2b0907d22b6134c129936702d2080c0474021868e0d2c1048116801f14540118021001e01b4082810b0cca002406a80f70186070407980f504ea19dc33a862304ce0ad417d871304b214141d288110eae169c49381311b51099e004810500da03dc0e080f30502188c07a84f505fa0a0c13383a504dd0a060368623007d099e133826f826a37c2133c129063221e212cc6230e2613d438582df05b20e7c1cd81450e4213440e741c18b9a014c0848623007e05bc2cf82a919fa0bec49788db02f60704122822f0ec201cc103826f056507063b4802b23e212241fb84c50c8e0c74386826105be0e8a0bdc241029a1da42ec931523e105be311803f027a05140a685d907ee18240e784d3031d04f6311824d0302091411783f70966401403984ef05fa1a92061c00f0042008c06a80f70012038c082861504621734036810b0cca055454e8751126224bc49b8f8f102e20ec46d81110f3a030c1d283a7053a0eac3b4876501be09141178109041201cc37382b3027a09847a740c387f2391c1be816f04ce0a44134866b06ca030c28385a70a162f9a0b7c51f06fa0dfc133829104d211c41b2881911c21f7c17a868d0832016c0bd40f7820a403c07140d58012008403dc10f026a17d2029d1ef0eca08bc8f8403f8bb62f8201dc5d908b61822011c00f020a0084011803b0012327449b879d126a24bc46d8881107624c4419808301e601b40858665026a00fc30a8ce9021e0c0c06f849f221a324c3a283a71fa2309c37a80b1044610541be863900a61d8c08486e7027a0bd407284bf10320a4c14785a709d9014e2e6810b0466168c2b680e500f60dac14984bf09d900fe09a85cd01e601b40858665007e151c06f81090e8a309c56786e7027a043c25a8f4f23e209843b482591c7d00ee01180f3001e01b401081050cca014c06f803f2412185408483e9036633b44ae83ab126a00ec6d38c4680a7014c06a813519ed035601180f3020a003c03680f70366042c33280d5050212fc11985a300122f9a029c16f0c2a008c0798325021a19944248b3d020a398c119805323e505be0b7810481ef06cc37381090a8e03dc30a403b8dce042c01d829d027900ee1f4810b0dce04f467c8291202d008e082800f00da008401180830076037c4008b6f123900ee0828303021e002409a8ae480471d4408286750cee09d4007806d0a4e008408586650366008c192800905360f040aa80e50076043c04fc623053d00ee33b867503fa)) (q (ReplayFast.packedGroup 6 0xb430a8309074e0fa40278cef125e20ec1be82610cc2197456d86fb0076182422e824e809f006401480df005a18541d38309000200ac62b81090bae1a5c28a82331f4638f4049845b009e043c1f48ce900f6017641886b710764022027c5d70d2e188c0e7854d007e050c839824d20ba487c154402d800200ac62b81090bae1a5c01485150032037c01683070996043c311854d0c12081c22e8e3f190d00ae01485150032037c0078105009e185418483e900122a742e6849f095224c440b812d091215ac119802a809f00a428a810500ba00a400c804f01bd017601485150002151c0848009001e04142e686a100ba398c49788db0c7e006406f8623007600fc05385151cc624dc3ce89311066209c0858135221a1d1418382231d2612e202ec00100520024082801901be0704027c9c5021d00a601480af0002013c35086e70032149c02e8dd512e6292451c931b04360e9c1188623007e1ca47fa803b014e2434489891717ae20ec4808ae10f3a323405481e10a9a29d447f827304ba0b3c03f87c306ca208403781e72121017601480af0002013c35080190bc608cc3b483a51c7a1cac4868913122e01ac5eb883b15c21e745248a392636086c64686f50462188c35581e10a9a01740438a7500e604b4139825d05120e0c16781bd21fd01ae00c80290466000402786a10ed238f43b1890b167a2a9c035859f04420aa41088eb527461b6c28b85d702a21c343118a011be635b4567406b9c7a0e94126818f02ce390c682855d0aae1c742b081cf1ada06fc03589ea805303b4057804f0dce1d443958913121624545708aa7179a369c0998973149200a40d980f7029e0c1c7e880ff022a0fb40808c92822b0b3c03f88ed056903fe06480ff0229053e09987510052348409980af01da1cac48a8da714921d440148973122e1e745e6890b154e244c570890d0b4a17340d980f717ae0c1c7e8890111fe0a3c291818d1b66186c286847b023603440fb83b919e504ce395890b167a31bc07640f986161ce2076c0af0002013c35082330ed247c422e83070d5502be00c8a27015e28547ba80af0002013c00c86a104661da41d28a27142a0fa4398806b121627a459e82a10b3e09340c7856109e24bcc0cc8e430aad02be00c8359003200b47488815144d013e00080310212315c2a380af07d22d8c02740af946228cc35d8dc717aa08cc2cf82b0815304cc1f3406f8362121a016c23311760424348876902d647c2000c019000200b45138515043628e4536803100ce243448a8bd71b4e32341e38233015e03e40a789fc805b000403780ed0a4e00642d1861507d2037c1d387fd02e222ac498892f126e1e2441982a70f3a02a406d86f5005903b66ea806e815f08cc2788f311eaa0672037c019046603e42cf80011be635b40c880df0c2a0e9c75a8b0b1262020c4138e7309e1000600c875100de00045138029015e145452481b30e5a24546d380f712162a9c4868bd700621b9c5368973060e43442e28fd122de16ec396890d17a604342d282eb110a07e434480d108860592057c0010ea200a40378019144e145439681b3122a369c2dd851514da171c396890b060e3494291890d1ece292428a872d122a369c6d9850d0b4a0c1c4868bd314da27540d980f712162a9c4898ae1021a25cc0b28fd1031a034488684770485000600c806f02c602bc03680ed0ac2043406f88bb02121a4409a8c6f060e24bc00084b523e20b7c13b85c5139a25b408781e10565000606f8c6f126e1e741838931104e3a4c29385c50001058e03780190a4e02bc072806d001e04140ab8163021a037c09a8c6f060e24c44998937104e1e747498001089a123c28684c282c701bc05780ed9b56020a057cb630ffa168c037c0190ea208cc07c859f00de1454690802880df006411980f904420aa40cb859f032201b4007810502ae058c4988935105e369c0378d17010501be00c80df046613c479880ed087e01bc2f883a523e207c425a80ae832f08cc45d827d02120bc434880bd23e5064600c82331a5e03e607c824d031e15847d9898c82e30954541882282d702f4015815385a6052c36d412b9506242a07ccf7f031d01760b88167010e150a00cc01920ae164491c805c81ef14242d085be80bb00641e68d6d074a017407b80f9020f35b474e40f781ee006482b83cd1ada16441d2805d017a063c2cf8ba501f103de00c83cd1ada0e9402e80f700d60bda07bc05d00320f3482b84b5074a1cb448a8bcd0f7a245c3ce890b167a243441d8d6d01ee03e603589fc81ef1ff43b885a9041a105420b81b1082102361f091571ad9021e0158379049901be07b8bd10ed1013e16d803080370bbc8d24019803638fc037869f11f212342c885930466042404380ef05d2013c00c907d0ac2458c7aa846120e602348ce81070e3e065a00cc3191d1a09dc0cd8941251a006412782f0810f006c03780870b2623e4084848d1c7e08cc02e80f9014a35b41828ccf011a05e4396890b122a245c59e8aa7179a369c3ce8b7b0f7a29244fe8a391a4236cc7e885a10af60baa043c01b00de38fc34f8191010e107c06388f902121234119805d025635b4396890b122a2cf46d3816516f63aca046c5dd0db63b348dc84ab03d501be00d848d0b22164c71f823300ba01bc07782e920fa1184046872b1ada) (ReplayFast.packedGroup 6 0x240368105001e006c00080e30a3e1c6428a810b00561b9c09a801900f61be4498892f126e20bc41988db0f3a1204028810d0112037c649910d1fa2088c23a87c91036040c0d5802881130c94084861504ca09a42ea8b1080a31c640858083036635047e88029044611d440d401b809a145400481570036037c28a85990031006e0268515001e04140ab80090a2a01b4015800100321be4498892f021e205c46d8305023212041e6810904c20e840a2829700360294107404d8e5200040268a5714da24345a780511a1a2922035c1b102c2021420e8417110e0aec1474051922a369c4868001009a295c5368a7512e602247af806b144e2f4c02889d5169e171c08980d280d700040268a57122a369c0448f5f122e1e744858aa7121a2f4c5368a7512e600ac65e806b147203dc6b68e3109b2088c05340f7921a171c9e6406b921a2f4c52b8a6d197a0c9448a8da71ebe245c3ce891315c2171c4b986e70ea20dbc035825d18fa2d44339812509f603dc139813080d70dbc4868bd314ae29b465e89151b4e3d7c4898ae111b6171c4b986e700d606ac0d989fd0212284c78190ef03ee0a3c402885f0d9a001c6dc826b09c62be2035c36f121a2f4c52b8a6d197a0c9448a8da71ebe245c3ce891315c2171c4b987510b7e01ac07b840d058d02260268a6d121a2f5c5a78bd30002295c53a85c712e6022451381130266275402880d388e2220c18681a30a5e0ca49414089809a29d44868bd30002295c5368cbd12162a9c4b980890a3e03fc51c80d319b61d3c0c581030d661f22069c04d14ea000404480ff14721c644868bd314ae29b465e89170f3a24546d38bcd12262b845e085c712e606cc0358115142643bc09283ab1f56034c2e0841d082e1ec411a8237090a0ddc3f18474824b147c28e891315c224345e981f703da217c2388b13000d0456000804d14ea29b40d9802b011203fc4868bd314ae32f437382311472245c3ce891315c225cc6b6832b0e9e00a4359881a81ff1c64536891315c224342e3800114ae25cc01586e701fe27f40848d8b1426139c555821f05c2023423a826103ca1f92084c319079a0d7c985914f068a03ac117822681ff0dbc1928a570ea229b40d9806b121a2f4c65e89170f3a244c570891512e60cac07f80f703f208c455584831b1501ae48b879d121a2f4c03540ff8366369c5e680d30b821bfc3a440f789f60924919408994ae29d453685c7121a220c1878a3916a22922035c673191e2c42032c8810a5a12dc827404d9a56168c2d485a700020194026872d12162cf40358c9d14c901ae057872d122e1e744858b3d12262b84486806b168204543ac406b815e1cb448b879d121a03dc748404d949e293484a806b14322a941b7872b121a244c5a08bd311b62b841f889d500fe013415b406580561b9c000875100ae01946f5407580fe04c4410802880cb0c94791876d0b52169c365872d0dae24344858917169e2a9c3ce8065021a01be06c863680cb1cb448b879d09b2169c2d4828d111e01fc4738821122a369c4898ae113ea3f848b78029010a1a241148c6080af42546f54051997a01ba015c00100620424028806501c600ac00580df00ae0dbc029851b0b46022202bc051021200ac34b8763164e05d40058001029d00ae03281430002038c07d810b00a218cc018806d02a201d428d876f1bda24c44978933002e02d441788371a7621cc4408dd717da2fcc298856d1e72015c0e1802b02b210a44bb407582a201940288633021200c403a80ff0c2a0fa409240ff80a2042407f415180ca01b40a1800101c603ec02881090062167c2d185a70b5201d406f81510c2a058c0b28245050105968f8805102123a3a0b1c22f04cd05462e283e9153a0c241d38931125e24cc40b882f104e34ec41d8dd70a3a147c8e78bed06fa3ce415f82ae8287019407d86c100610196084805100ca050c35b800100161a5c3b18b2702ea00c46e38053029f0f5c156833a82871a5c3b18b2702ea175c32e865b054a2bc403941339a664792032c03100ca37aa08ac5c51b722f5c5a78bd302261dc476a848308ea0af48f28ef308ed019601886c100ca00c47d280011cf60144395890d17a6307448b879d12162cf40848a6709f203dc75a8a3301ff117c122822f23e23a3a07bc6d70daa16a43b681130e8a1364222406580a20424018800100ea019473d8dc680cb1ca44858915167a369c1ba806481db1a5c32e865b12424cd400640658e52243444080751d0e33bc2d18b6b209e18a403240af8326252a03ad12d048a08bc82b8e8e80a302bc00780fb0062213c084810500a203b44998dd7125e24c469d800101c6173408581350222173466c82011ae201d4732844e81db0b7454e80530c29014605781050b9a00c4427800f0002038c07d810b00da22c410080ed126224bc4998935105e34ec46d8dd71d6e32f42f68d711572120476082790de22e240de907100a221843fa880710ea07e40f990831c4a035c1dd87b881db50ac01840af9fe200c2029d1ef00a609145c9401b879a006a054c309074e412464640a788e207da049c30d034606bc2f7406f93aa07da035d09516c63942027ca5714ea28e428d91fc805b33a4087402b8b56138c2b6402988362d9c20b4019826a1dc2000c0290a2a006406f800100561a5c62b85d70212)))) (q (q (q (ReplayFast.packedGroup 6 0xac00080250016007c06f85150c2a00f403e401f800200ac0018017004a002c00f81bf007b188c77a401f9be635b401586e7000228e44a78a2b0e5a242c59e8aa721960d5c5558fd10ffa006e39689170f3a169c2d484fd00e1002e2eb86910016047c75280bd266a4754586801e802f006c036800101c614540018633026a005c06f8307008a009430a83a70ee605f4498892f126e209c41d879d0b8a35ac3f38e931c8e04448c540258056000c348803d000600ac348815323e2243c0128051176609f416092ce80a347c41cf8277003e1da2022c01b002e037c183813500da000407185150216000c01586e70b3e169c2d480450b8a009430a897d074e014441e884d12620df420a8a9d05860a2c3678678804b1a440a991f1004a060413b81e307c901162cf8162802f006c28a802b0006005c30a806d0b8a046409a800101c6042c31980450ee60f74498892f126a24dc28e851f106620ec6d3879d1c623ccc7e88f5f04460d943ef8809006a3fe41bd826c808b006c28a802b0006005c30a806d0b8a046419281350002038c08586910c66167c2d385a902c6475412280730512014441e884d116e24c402283fb0b8a0a3c17587bf0fba201c0fb84511866147c27e8139012a0e14418904517a62d3c2f8842f0936311a028c833102e13f4718404989d6022a020c1330b8a1cb44858b3d12262b844868bd306e6044c03a82cf088a03e40f8875c807b08bc0b5402582c6093400fc24500e5006e001863300561b9c0008751003625cc52b8a6d0e5a24344858917169e2a9c3ce85c5007a35b451c84d91c6233a41118045003e01047798024808b06c41d58416804b009431588c28083171423885d511c2230c3cd84510d1100f62e2872d122a369c4868bd7169e2f4c4b986330dce1d4400b8a27060e04cc8ef811102262a34020860308ea18ac25f82e1007a16e2020c3070e5a242c553835504462b3c1ab890d17a62f5c8ef8b4f0266171448a8da7179a244c4368111151a180c23a80450c56311c3e480490e99006e01586e70002014c0328d6d003637cc396890b154e2cf448680af18763a1c5a2804100a2220c27e835480eb1714396890b167a24348c08113151a11d417540718b4e16a4138807f0f9a208401481b31a5a31da032c00300561cb44858b3d07de1a443b887730d6e167c168807901aa09141178073052247c413b82c080af169c2d4807480a71ca4486890b167a1ff4000802b0dce000c00b801b1ada010461d86910b3e0c3c0b191d5048a01cc1448052800f001c0f28cfa80a716a42d38ed5051e20643968aab1216245c17a8aa70f3a106c0d9803680a3184c5ba8e30808328bc4a7872d0b8a24344858225174a2d3c55385a70b520b3c0168a8d09fa432a016c719220e00ca00dc1d107de24344858917167a2a9c3ce8a2b1ca23ad467483fb07fa13ac01b828f0081005e3488153079a46945d18245045e433a001c0030002003c07180170a3614542d18105021604d43b98795126224bc49a88371102236c4e88da70a5a413c0e4856d03760024055864d092612542e686410722098c1754017800600ac00b86a10bc604d402b8931125e209c419883b0036185408c802d01be06fc1d38d2919920cb4197812d01fa078406380c2805b000c08285150002038c02b89310036046430a8017005634ec06289370f3a20cc49781350d4200b43738231041230bc00485c30e42220c02885791ff9006e00b802b0006145402b89311066209c00d80df1b4a014c038401b802e00ac00181050a2a015c4988d3b018a24d46d383190036020c15c8d17022e167c03d40578006013e28a8009003101362d1815b034a1f745b2801d8a362d3c03240038006000400e8107009d0076001872d12162cf400e8c6f14e9007600b872d122a369c4898ae10ffe24344408b4f000600ac35085e300022edc4b98a570a3627442958c770b9a23fc21f80c702220c141838a27079a469416c9109003a05a450981e1025a09442b984b5092a124c047819480371a848d28245045e01cc10585792211000e0018a7500561b9c1f7872d121a242c48b8b3d154e1e7400d8a3118762d14743830f1d1200dc1478aab008306cc40c80288037000c0158a7507de1cb44868bd7002e006c50f830700a62aac505401b800600ac0008a4f002e1a8402080570551000e2e6801b002e00ac5db89730e5a24345a78bd7009a289c0998003003e28e2001c72d12162a9c1838fd112262b844868bd712e602240298a1305962aac75c886907da1b3416784450f963484001810280a7014c350816f0c4600fc154817b014a1da40c48245045e1c840e740a5874a1d846b580871eb502262cf807b14260b2c434818b09d616ba03dc6a102dd0136396890b154e005c026802b0d420aa402b8a39128a38c4311820905f6085412b405786320f348d2824103110136396890b154e243441d802b002e1a840208a39128a35b41878623185e082401f813d0bb204b405d833d06fd010601580170d420c641e691a502de09141178073041644241a281b5022e10fc0d0860e8037000402b8a56802f013400080e300361454036802b001e1b9c28d85a3020a042c0048e63164a318400b8931125e24d405b80b5106e236c6d38ef30a56075c24081bb0b72112416381c704c6010200dc04d0a2a) (ReplayFast.packedGroup 6 0x2f5c41d8b3d23023b54743807f101a010405b8c9d00a2023434780528047117422d803f00a619946068d850045014e22e845b007e188c5b982fd00e63754011403f863a188c2eb868f004a073c01f86db0282039c3c540519df24d1c0464023828a091c043400d80a2029c045800c803f3a1c04483091fca2a741f48eb51062212c275902711d602b4201400d80a20224094851501be01b4006852700460dbc00f800f020a00240488a991bce09ec57e8afb124624740f48d3b167a45fc2728cfc803f022409480df0216149c00f8931125e24dc413883317161e748378e33078a097c3e2813504aa33dc06d401f8dce145404491811d0e007c6cc8a991bce248c49481f11a761e748bf828f10320bd409a90ea803f1b9c28a808902161a1434180530b3e168c026802b049a060412381e3100201cc18e89231252422469d879d07c245fc00f805680a71a0c34286651d0e4604200876f04b604c417586b703ee014c15189290a0a1e740fd4053a0de38cc1e281f88047037c044861500a61b2c28140018002008a069c00103a503460008252819f00042a5406180020182048c001012103260008172818b00041da40c38002077a05dc0010d2902de000869a816b00040aa40b380022242058c001123502ae00081368153000480e40a78002049a052c0012675028600092da813b0004091409380024a22047c00112dd02360008a728117000407a4089800203ca040c001144901f600089fa80f7000452a4075800229e2038c001150101ae0008a6a80cb0004508405b800228da029c0010b8a037c079810b0c2a0c247f283b3119e24bc1b9917f07fa0b3c03f82eb0f862034029805b0eaa051c6f38923123a411440b88392186056462d405b87660c243428059078a2474874887b107205644bc4053800203cc06f86150766042c02980590eaa051c6f38923019207c441781d880b31a14363405387660c2406890e880a300046c8800100a21cac4868bd3183a242c59e891315c2020401885c506e63a1c3708b8b04b10146000800d0e5624345e98b8b183a01446bf8a8080a30004395890b167a244c570890d17162f4c2e28051144a0114024ce87009101463738c8500a21cac4858b3d12262b848bf85c506e63a1c147881905d6221416789170f3a24345eb8bd300b2016c1dd81b1232607bc6ac8b2f065a1a2407c842110b50146395890b167a244c570917f0b8a0dcc74382eb0f82245c3ce890d17ae2f4c2938051077207c48ef833523320c347e98c6a80a31cac4858b3d12262b848bf85c506e63a1c17581f922de1cac4858b3d12262b842e28373154e2434788871907de1dc40598c9280830004944895d0081013e3418c64809b092c349816a805f1cac4858b3d12262b848bf890d203617145e98b8b008a245c3ce8049005e0fcc85b8187005101260d686a8808b1a143aa82990bd901060008a37251202a2012c70920ba196a006c001004a0034093403d800244d2012c001001a03cc06f8801123a2cf4030804e801b00040508001008a00346428a6a801b1cb44868bd717162d3c022800d00021cb44858b3d121a2f5c5a7896f15023b547438040801b41bc01e8b2d001a009201ec72d121a1c5c38c803c801b1c542e585c91de60032022c001144a252c50e8a2718ca1cb41648685121a244c485891517162b8459e8da70eae0dd41e086be807b2f4c5a78b8b0226220c83783c5012500ae0a28e7502a50096397890d02261ca44868b8b20de2f4c1438dcb03ee11c4546830d03460dc43cd401f8002224c079401d889614ca00bc2a90021004e0f18180802308ec126814b002100360dc85e70661002e2d082e48007168c77485a30a360134498892f126a20dc4408da7002614b4295856d209e06ec2dc842309b612da000c00b00020074001810b0a2a038c06f85a318de146c1838b830f122adc49782ab038a22042b6904f085a02c40c183b70f9a040a001c01d0006007c2eb800b005600040128a57144e146c396890d169e2f5c295843f001a3be40f086231ad603b41d28016803b000c00f85d7001600ac0008325185200f428a80e3026a043c2d18c6f0a3624c44978935106622046d3856d1a2e122486386db19d2007201ec02b0006007c614800b0c661b9c000802514ae284c28d872d121a244c48a8b4f0ffe2b846d3852b037610fc00681e1043e2924595823908f211f4173861d009216e2012cdd50015007e005802b000600043a88025003e00f428a80e300da168c28d809c807b375452b8a6d0a362efa012c0250a2a038c03680df0b46146c39b40258c661b9c6ea897314ae29b451380670a362dac183890d01ae033c0ed8dc109320ee4228862b03ee14e4678401f80160004192801f0a2a038c09a86150b46146c63783cd063224bc49a88811b4e15bc68b812d173e0624205801d82f224c44198837125e146c05b852d003a02b45f1401f8016007c6b68e9d1471007e005802b00061a4400083cd234a0c6400f802514ae146c6908c7713fa031c884930b1d960e846be816903aa0942012cd2b003f00ac0018319079a002c31986e700021d4400f897314ae29b428d85a10b4a1cb46e08c771b86245448b8451018e369c3ce9109068e01ac0f088c30c561364635808d03663b2c1af89fc803f168c00540178df62c9a005c003002e)) (q (ReplayFast.packedGroup 6 0x2942000c09f0006004404e8025000213c47de8077048e02a463286650129027e04f8003006202c439482c9121a242c48a8917169e2cf45538da70f3a0dd400cc10d07de1dc400c8636813f000c008801d004a00fc2788fbd18ca134c33280a10e56019c040890b1d9600c459e81cb18de177c160400d813e0032056c2d700190086010800c80030004006403980720032055cc290019006600c80d881531d7c006409d8606003204cc3490019025e00c80dc812b2264006409397460032048c1850019021e46a800c81034b24006407582420032037d251001901a683e800c80cf452c0064045975e003201dc0f100190096077800c803b0c64006401384120032001c01d004a004c00680010005004e006801106320094009801d0e62242c59e891315c200ec0458071016e02943b885d70d6e011200ec00d003a0094395890d12e61b9c0868067000a000452b4067801a00744b98a4900220c6401280130e56284c10f89151b4e242c553891315c224345c5803b230e31945c783a5053a016c53a870f21de0974321824303f21b0c175846b0906062c019835280b7003404583190bae00ac594804503960aa432b8180803b375400e403b801a1a3c60683cb028a03ac18d9080803b003400c801106320094009872b122e1e744858aa7167a24345c58b4f0bc61b9c086808b00760fbc5a287710d6e016c84a943b01d242e48c38c651d0e368435a86f701b2007202dc68f0bae011201dc00d00220c6400980ef20fa48e408e82471819004e006835f041216dc00940258032009401d807b0e56245c3ce890b154e2cf44868b4f00e2043474380b700cd00ee006802501de00ec395890b167a244c5708071002202dc74e87710ee61adc2cf907d247215847aa824704960294580829b2296025a028c071016e2dea023c1a500a10096373810d008e01bc006803b0e52244c570890d171603bc045806900b629b450987530b8a21a409f86650d6e13c483e80250352458a02dcdd5008f00ec373805b0e522434489891517a62d3c5c587ff1b4e01fc0868a6d008e284a02dc00d002203bc394890d1716013c0068247049604fc039802b0335013e91c800c808f013c4b98a57016642a45c7918700b207dc3d18889008e17a40f284711b8101461e086a880770144038803b016e3a72028c00d00760d7c373810d00220c6402d8b8f00a20e948528a5680b700ec03a86e7021a014402d4075801a0d7c008831919064292037c05100b6295a028c51b00a100ee01d800d003201c4086801106321ca4486890b122e2d3c59e8aa70f3a3a1c05b8771168a036401f863700f5019e3b88b4500dd00ee086807500fe019c4868b8f078200ea03fc09b0022012402bc00d0056015a024c00d0e52242c59e801100560c646418ba303122ebc1f08bb308161dc40c0819f0d6e012203ac00d06be004418c90a5074a452c026804b1b3d016e394890d17a630744858b3d12262b845c58a4d147639e48548e33050a3a1c8bf86bf0b3a02fa024c65903c61944024829080af09fc48785df22961a4c16a405382760032028cdc1004e0302024c7430019011632d865d017a087428b9248807f0264006403b80322f4c60e8b8b169e29b463c8a570b8a011408885331b9608fa01ac181031e05a47664013a28e0032008c03500e2024c009800d006a01c4008809d185200de0548dea806b4c9c01a8d6d1686378c5194035a64e00440458d6d0e5624344858b8b167a1d4c61d895d0cca1adc5c781f51c69000e03d80711e5e000a008c03500761cac4868bd3183a242c553891315c22e2c01b801114da284c6c585c5061e013c8188f8710d22b3c0fc84e90aa10046395890d17a630744858aa7167a244c5708011118a2822008cb8b20d6004201bc72b121a2f4c60e890b167a244c5708a39140228bc7c38048806b023c02d807100d6024c2e2830f044a1cac486890b10762cf45538b7b0ee22d144ae83fd012a3ccc03f8271006e086440687e1017200d4822879a807708c46f180cf129e28e451786e7005d0066192800d801a00c400c8089025203ec360826e803300340188019190a003400dc0b70025006600687591686288200acdfd0f0d004e5a1807480232e2c81886bc801b006c006808901be006428a400d8026004400d8015001a02dc055401b8022006c04480238a2a018400fc00f001204d45f5401b8026004400a800d0dce08c4396890b167a3b54040808f154e02dc3b9830706aa006c649400d8e5a24546d3890b167a24345c58b4f001a178c3738c65182e0b243ab8375053a364c8c38ed50d6a0a3c37b87bf0982311c295853303662eaa00ac0c91431004600680110112037c28a80150033138408740158a2a005430a808b0a2a022400f800f00122a6448e8b3d0031007e311868f1df200ec22e803e802b02247f2892f003d0046008801397d201c2008c023037e0144006872b0116242c59e801100263274046401392162cf45e087fd015e4ab44868b8b002a242c59e891315c21734365895d0c2e1d6495e83c507860b1423b4011845a1adc36e876f0ee2167c2d183e1002201340159141002605b2028cf9b00b5010612380728047022c00686230082289c0408729121a242c5c58b3d00a2008c64e8ef9143d01462c08080808300340458623190a01c4394890d1216) (ReplayFast.packedGroup 5 0x32744fa4017921a2e2c5a78001002200740068757074a057c010400d8d1e175c594802b00b6005c15481810992019a002c0050e56242c59e800d14ae0fbc9b6400d8e5624545e68003000200440058117001a27f45098a4902ba06cc02181e10236031c04c400d80021cac48a8bcd0f7a245c3ce8da712162cf44898ae1121a2e2c00a89f51c26279a005c0130c4600340978c0d00760202002c00301561cac48a8bcd12162a9c59e891315c200043de800514ae27bc5028ed5099a0fbc10b87fd219618341148717062604040ee829314750016001868f01561cac4858b3d0002004411580910016320c002400b8116385c116400582ba0784288805300dd000e0028003000f02dc06140038dce0014038800300f6000403e872f122a369c4858b3d01762f6474389170f3a244c570890d169e2f4c035808f0b8a45fc147828d05d62064432800b00ca001c23a8e611de607dc6358910801708c405b80288007001401e8003000a00dc0384003800a1cac4858b3d00a200440018026800b026c002800a802b06cc0708ed50529001601686330e562434489890b17a62b8459e8c1d000a31945c7829d002a295c0238a4c800b0014000872b121a2f4c60e89151b4e2e2c01686e700fe295c5098a6d13fa4acc2e28d21036645bc8c381250b82370c26f82c6804f0074026802b00ce009c049402d800a000408b8011003a31945c78665074a02b48a18879004f3b2c03a4019803a013401580670312024c00b82770081005628d801106de1ca45c78dc1121a0f041df8027169e2e2c44091030ea6130402f825f10fa1f8485384230029001604d800500171cac4868bd3183a24546d3890b167a244c5708b8b0ea62e2c00080c5019a2e841f791870b52169c3b881b307ea0062002c633001608c4373802d0e5a24344898bd3169e2e2c4408ae1183a00bc28d87570ea60a7400291031912461c06584c10dee018c0fe8dc31f32179422481c310c6052430d402f94ae00bc526402d8dce004400582310002007401580570e522434485891717a62d3c5c58aa70f3a30740248a5714da27f485485c51b96461c5c781b303fa09241d2802d10420e747e883e10051002e632800b0dce303c066400b8e5624345e98c1d00961cac48a8da7179a244c5708527000204ac53689fd0d0a1a0c2e28b8f078201640fe87c3111206cc6908097010a1704051800a8097012c118800314ce03344b3802e80070044000801d010e0134015806700e60e7401d824702ed000600180010079006653386850d7d0006001803100021cac486890b122e2d3c59e8aa70f3a2e8403b8e870b4e006203bc003181e))) (q (q (ReplayFast.packedGroup 4 0x145400780091e1500560008515002a000400180832016185200ac0010006185428a90010002000c30a8515009e01a401c8f55016a18f439086b70b3e00d2008cd370edd001e00080030a2a04140048d78800b000408540038112000600280070002001403e801500f61cbc48b879d122a2f344858aa7167a244c570890d169e01c404780030022007405b8ed5193a1ff40108771168a0b3c175808d0d6e175c36f80ab00aa01e40328217155618341148717062600cc07e81dd0bfa107c3ad4015800a01c400d800500e2000c00080110016045c00a80110016019410f80010dbe08ac04880d303c2014c04c4015811a08f405240058e56242c59e8005002a50ac00a8005071900560028031002a0014395890b167a168c5d04015800a1cac48b879d122a369c4858b3d121a2e2c00180111742167c00a80270f6a005a013c5d7017a1a6416689b5030212740a64015800227dc4b38014802f019c00e8045073605148674005800a1cac48b879d122a2f344898ae1121a236c5c580030002005c013897313fa29d42e691870656044401080290d9a36e473284e308de1b8c31f4029851e1e1463240218002004400e81a707da1bfc0108416804f1cac48b879d122a369c5e6890b167a24345c580010f7a00540134021874a031c01040278002) (ReplayFast.packedGroup 3 0x2afa003c001002a001c005810f001a145400b85a309961adc38b8010802f022c116400d800600040038515002a003400f40158002185400b80030002145430a83e9075a001c2eb868f0156043c08c8ce9043e01746a040078002001c04181b30a2a361c0008015026a006c00c806080370004001801b0a29001e0008015003a01b428a80210b46001c0308025009e01a401f84d300ce03443f880808043000400a806d0a2a0084087802900c2009a014c001021e0064013c0090df100860008003002a007428a8135007e018400dc00f00122faa00ac0010c2a005c030801500021854000800327fa043a00bc0010006)) (q (ReplayFast.packedGroup 2 0x7dc23888370016199413a85d700263714307401181ca00040048515026a1b04141400d801a003e00480070002043c1798515026a1b0439e88f102fd0036000800b01ca027404180010012144c28a81350d824b4a005c001000e029a004c007000203ea003c0010006008c0018001001a1454003800f0012) (ReplayFast.packedGroup 1 0x10022003c003800100120014001800d01c6145436081350ee224c469d8e650d0219fc4978b8b230e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466076 : (runProg 6 (evenMask 217) (s2466076,get4 s2466076 0) p2466076).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h28 h32 h43 h44 h46 h48 h51 h52 h58 h59 h61 h64 h91 h100 h105 h107 h115 h122 h125 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466076 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3514,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z878,Z4034,Z878,Z878⟩,(R u27 Z1553 27),Z2579⟩,⟨⟨(R u71 Z301 71),Z3675,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1051 u69 69),(R Z4167 u127 127),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1821 u44 44),Z2768⟩,⟨⟨(R u27 Z480 27),Z3837,(R u27 Z480 27),(R u27 Z480 27)⟩,(R Z1213 u96 96),(R u71 Z2004 71),Z2896⟩,⟨⟨(R u7 Z695 7),Z3944,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1452 u61 61),(R Z2326 u125 125),(R (R (R Z3315 u96 96) u112 112) u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3550,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u51 Z911 51),Z4059,(R u51 Z911 51),(R u51 Z911 51)⟩,(R u1 Z1644 1),Z2684⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3712,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1086 70),Z1881,Z2790⟩,⟨⟨Z574,Z3875,Z574,Z574⟩,(R u121 Z1261 121),(R u57 Z2081 57),(R u121 Z2943 121)⟩,⟨⟨(R u71 Z730 71),Z3970,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1479 u125 125),(R u48 Z2384 48),Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3596,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z979,(R Z4108 u100 100),Z979,Z979⟩,Z1695,(R Z2722 u61 61)⟩,⟨⟨(R u65 Z408 65),Z3775,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1124 7),(R u6 Z1924 6),(R u51 Z2811 51)⟩,⟨⟨Z612,Z3902,Z612,Z612⟩,Z1309,(R (R Z2167 u105 105) u122 122),Z3096⟩,⟨⟨(R u1 Z804 1),Z3988,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1497 32),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3413⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3644,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1004,Z4138,Z1004,Z1004⟩,(R Z1742 u100 100),(R Z2751 u125 125)⟩,⟨⟨Z450,Z3810,Z450,Z450⟩,Z1158,(R u7 Z1968 7),(R (R Z2854 u115 115) u127 127)⟩,⟨⟨(R u6 Z650 6),Z3926,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1416,(R u107 Z2253 107),Z3200⟩,⟨⟨Z845,Z4012,Z845,Z845⟩,Z1534,(R Z2537 u115 115),Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3521,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z886,Z4041,Z886,Z886⟩,(R (R Z1584 u96 96) u127 127),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z309 71),Z3690,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1057,Z1852,Z2777⟩,⟨⟨(R u107 Z513 107),Z3854,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u57 Z1223 57),(R u48 Z2016 48),Z2906⟩,⟨⟨(R u7 Z703 7),Z3948,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1456,Z2361,Z3320⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3568,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z947 u115 115),(R Z4078 u100 100),(R Z947 u115 115),(R Z947 u115 115)⟩,(R u1 Z1653 1),(R (R Z2694 u100 100) u115 115)⟩,⟨⟨(R u1 Z370 1),Z3735,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1095 70),Z1889,Z2794⟩,⟨⟨Z578,Z3879,Z578,Z578⟩,Z1277,Z2126,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u48 Z746 48),Z3974,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1483 32),(R u48 Z2392 48),Z3373⟩⟩,⟨⟨⟨Z164,Z3614,Z164,Z164⟩,⟨Z990,(R (R Z4112 u100 100) u127 127),Z990,Z990⟩,Z1701,Z2727⟩,⟨⟨Z424,Z3782,Z424,Z424⟩,(R u7 Z1130 7),(R u70 Z1940 70),Z2815⟩,⟨⟨Z619,Z3906,Z619,Z619⟩,(R Z1319 u122 122),(R u107 Z2202 107),(R Z3100 u122 122)⟩,⟨⟨(R u1 Z811 1),Z3994,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1512,(R u57 Z2496 57),Z3424⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3653,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1022,Z4150,Z1022,Z1022⟩,Z1746,Z2755⟩,⟨⟨Z457,Z3817,Z457,Z457⟩,Z1170,(R u7 Z1977 7),Z2862⟩,⟨⟨(R u70 Z668 70),Z3932,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1423 u91 91) u96 96),Z2276,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z854,Z4016,Z854,Z854⟩,(R u32 Z1538 32),Z2560,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z895,Z4046,Z895,Z895⟩,(R u32 Z1601 32),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z313 71),Z3697,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1067 6),Z1864,Z2781⟩,⟨⟨Z532,Z3861,Z532,Z532⟩,(R u57 (R u27 Z1231 27) 57),(R u48 Z2025 48),Z2910⟩,⟨⟨(R u71 Z714 71),(R Z3956 u100 100),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1462,Z2372,Z3327⟩⟩,⟨⟨⟨Z88,Z3574,Z88,Z88⟩,⟨Z951,Z4085,Z951,Z951⟩,(R u65 Z1670 65),(R (R Z2698 u100 100) u115 115)⟩,⟨⟨(R u1 Z379 1),Z3756,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1103 70),(R Z1900 u69 69),Z2803⟩,⟨⟨Z590,Z3883,Z590,Z590⟩,(R (R Z1293 u28 28) u58 58),(R (R Z2142 u46 46) u58 58),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),(R Z3978 u127 127),(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1487,(R u107 Z2419 107),Z3380⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3618,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z996,Z4119,Z996,Z996⟩,Z1710,Z2736⟩,⟨⟨Z433,Z3787,Z433,Z433⟩,(R u71 Z1144 71),(R u70 Z1947 70),Z2820⟩,⟨⟨(R Z628 u69 69),Z3912,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1339 27),(R u107 Z2215 107),Z3158⟩,⟨⟨(R u65 Z826 65),Z4002,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1517,(R u57 (R u51 Z2503 51) 57),Z3433⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3660,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1034,Z4159,Z1034,Z1034⟩,(R Z1768 u43 43),Z2759⟩,⟨⟨Z466,Z3826,Z466,Z466⟩,(R u32 Z1178 32),(R u71 Z1991 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u70 Z676 70),Z3936,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1430,(R (R Z2300 u46 46) u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z863,Z4023,Z863,Z863⟩,(R u32 Z1543 32),(R Z2566 u58 58),Z3486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3545,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u51 Z902 51),Z4052,(R u51 Z902 51),(R u51 Z902 51)⟩,(R (R u32 Z1611 32) u64 64),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3706,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1074 6),(R Z1875 u5 5),Z2785⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3866,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u121 Z1249 121),(R (R Z2062 u100 100) u112 112),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z723 71),Z3962,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1471,(R Z2378 u112 112),Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3589,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z973 u28 28) u52 52),(R Z4089 u127 127),(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,(R u65 Z1682 65),Z2710⟩,⟨⟨(R u65 Z396 65),Z3761,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1116 7),(R u6 Z1912 6),(R u51 Z2807 51)⟩,⟨⟨(R Z602 u5 5),Z3896,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1298,Z2158,Z3086⟩,⟨⟨Z792,Z3982,Z792,Z792⟩,(R u32 Z1492 32),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3386⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3632,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1000,Z4133,Z1000,Z1000⟩,Z1725,Z2745⟩,⟨⟨Z442,Z3801,Z442,Z442⟩,(R u71 Z1152 71),Z1952,Z2830⟩,⟨⟨(R u6 Z638 6),Z3918,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u107 (R Z2219 u105 105) 107),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R u65 Z834 65),Z4008,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1529 u96 96),(R u121 Z2522 121),Z3439⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3666,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1041,Z4163,Z1041,Z1041⟩,Z1803,Z2764⟩,⟨⟨Z472,Z3830,Z472,Z472⟩,Z1193,(R u71 Z1999 71),Z2887⟩,⟨⟨Z686,Z3940,Z686,Z686⟩,Z1445,Z2311,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z872,Z4029,Z872,Z872⟩,(R u27 Z1547 27),Z2571,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3515,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z880,(R Z4036 u100 100),Z880,Z880⟩,(R (R Z1581 u91 91) u96 96),Z2580⟩,⟨⟨(R u71 Z302 71),Z3677,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1053 u69 69),(R (R Z1823 u44 44) u52 52),Z2770⟩,⟨⟨(R Z496 u43 43),Z3839,(R Z496 u43 43),(R Z496 u43 43)⟩,(R Z1214 u96 96),Z2005,Z2900⟩,⟨⟨(R u7 Z697 7),Z3945,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1453 u61 61),(R (R Z2327 u105 105) u125 125),Z3317⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3563,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u51 (R u27 Z913 27) 51),Z4060,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,(R u1 Z1647 1),Z2686⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3713,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1089 70),Z1883,Z2791⟩,⟨⟨Z575,Z3876,Z575,Z575⟩,(R Z1263 u91 91),(R u57 Z2083 57),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z732 71),Z3971,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1480 u125 125),(R u48 Z2385 48),Z3352⟩⟩,⟨⟨⟨Z161,Z3598,Z161,Z161⟩,⟨Z981,(R Z4109 u100 100),Z981,Z981⟩,Z1696,(R Z2724 u61 61)⟩,⟨⟨(R u65 Z411 65),Z3776,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1126 7),(R Z1926 u46 46),(R u51 Z2812 51)⟩,⟨⟨Z613,Z3903,Z613,Z613⟩,Z1312,(R (R Z2168 u105 105) u122 122),Z3097⟩,⟨⟨(R u1 Z806 1),(R Z3991 u100 100),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1499,Z2488,Z3415⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3645,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1008,(R Z4139 u127 127),Z1008,Z1008⟩,(R Z1743 u100 100),(R Z2752 u125 125)⟩,⟨⟨Z451,Z3811,Z451,Z451⟩,Z1163,(R u7 Z1971 7),(R (R Z2857 u115 115) u127 127)⟩,⟨⟨(R Z656 u46 46),Z3929,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1417,(R u107 Z2259 107),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z847,(R Z4013 u127 127),Z847,Z847⟩,(R u32 (R u27 Z1535 27) 32),Z2541,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3522,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z889,Z4043,Z889,Z889⟩,(R (R (R Z1585 u91 91) u96 96) u127 127),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z310 71),Z3691,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1060 6),Z1853,Z2778⟩,⟨⟨(R Z521 u91 91),Z3858,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u57 Z1225 57),(R u48 Z2019 48),Z2907⟩,⟨⟨(R u7 Z704 7),Z3951,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1457,Z2362,Z3321⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3569,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z948 u91 91) u115 115),Z4079,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R u1 Z1655 1),(R Z2695 u115 115)⟩,⟨⟨(R u1 Z373 1),Z3737,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1097 70),Z1890,Z2796⟩,⟨⟨Z579,Z3880,Z579,Z579⟩,Z1286,(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3975,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1484 32),Z2396,Z3375⟩⟩,⟨⟨⟨Z188,Z3615,Z188,Z188⟩,⟨Z992,Z4114,Z992,Z992⟩,Z1704,Z2730⟩,⟨⟨Z425,Z3783,Z425,Z425⟩,Z1132,(R u70 Z1941 70),(R u51 Z2817 51)⟩,⟨⟨Z622,Z3907,Z622,Z622⟩,(R Z1320 u122 122),(R u107 Z2203 107),(R Z3101 u122 122)⟩,⟨⟨Z814,Z3997,Z814,Z814⟩,Z1513,(R u57 Z2497 57),Z3425⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3654,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1025 u5 5),Z4151,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u51 Z1749 51),Z2756⟩,⟨⟨Z459,Z3823,Z459,Z459⟩,(R u32 Z1172 32),(R u7 Z1978 7),Z2869⟩,⟨⟨(R u70 Z670 70),Z3933,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1424 u91 91) u96 96),Z2294,(R Z3210 u122 122)⟩,⟨⟨Z856,Z4018,Z856,Z856⟩,(R u32 (R u27 Z1539 27) 32),(R (R Z2562 u52 52) u58 58),Z3477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3534,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z896,(R Z4047 u127 127),Z896,Z896⟩,(R u32 (R Z1608 u28 28) 32),(R u51 Z2607 51)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3699,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1069 6),Z1866,Z2782⟩,⟨⟨Z538,Z3862,Z538,Z538⟩,(R u57 (R u27 Z1232 27) 57),(R u48 Z2028 48),Z2911⟩,⟨⟨(R u71 Z717 71),Z3957,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1465,Z2374,Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3575,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z952,Z4086,Z952,Z952⟩,(R u65 Z1673 65),Z2700⟩,⟨⟨(R u1 Z383 1),Z3758,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1105,(R Z1901 u69 69),Z2804⟩,⟨⟨Z596,Z3884,Z596,Z596⟩,(R Z1294 u58 58),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3083⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3979,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1488,(R u107 Z2421 107),Z3382⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3619,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z997,Z4120,Z997,Z997⟩,Z1715,Z2738⟩,⟨⟨Z434,Z3789,Z434,Z434⟩,(R u71 Z1146 71),(R u70 Z1949 70),Z2821⟩,⟨⟨(R Z631 u69 69),(R Z3915 u100 100),(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R u27 Z1343 27) u28 28),(R u107 Z2216 107),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z828 65),Z4005,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1525,(R u57 Z2505 57),Z3434⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3661,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1035,Z4160,Z1035,Z1035⟩,(R u107 Z1783 107),Z2760⟩,⟨⟨Z468,Z3827,Z468,Z468⟩,(R u32 Z1181 32),(R u71 Z1993 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u70 Z677 70),(R Z3937 u127 127),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1434,(R (R Z2301 u46 46) u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z866,Z4025,Z866,Z866⟩,(R u32 Z1544 32),(R (R Z2567 u52 52) u58 58),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3546,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z903 27),Z4054,(R u27 Z903 27),(R u27 Z903 27)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3707,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1076 6),(R Z1876 u5 5),Z2786⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3868,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u121 Z1251 121),(R u57 Z2070 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z726 71),Z3965,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1476 u125 125),(R Z2379 u112 112),Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3591,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z975 u28 28) u52 52),(R Z4102 u100 100),(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,(R u65 Z1685 65),Z2712⟩,⟨⟨(R u65 Z399 65),Z3762,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1118 7),(R u6 Z1915 6),Z2808⟩,⟨⟨(R Z606 u5 5),Z3897,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1301,Z2161,Z3087⟩,⟨⟨(R u1 Z795 1),Z3983,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1493 32),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3388⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3633,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1001,Z4135,Z1001,Z1001⟩,Z1727,(R Z2747 u125 125)⟩,⟨⟨Z443,Z3803,Z443,Z443⟩,(R u71 Z1153 71),(R u7 Z1962 7),Z2835⟩,⟨⟨(R u6 Z641 6),Z3921,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u107 (R Z2220 u105 105) 107),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u65 Z835 65),Z4009,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1530 u96 96),(R u121 Z2523 121),Z3441⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3668,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1043,(R Z4164 u127 127),Z1043,Z1043⟩,Z1806,Z2765⟩,⟨⟨Z473,Z3831,Z473,Z473⟩,Z1196,(R u71 Z2000 71),Z2890⟩,⟨⟨(R u7 Z688 7),Z3941,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1449,Z2317,Z3301⟩,⟨⟨Z873,Z4030,Z873,Z873⟩,Z1549,Z2573,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3517,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,Z4037,Z882,Z882⟩,(R (R (R Z1582 u91 91) u96 96) u127 127),Z2583⟩,⟨⟨(R u71 Z303 71),Z3686,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1055 u69 69),(R (R Z1824 u44 44) u52 52),Z2771⟩,⟨⟨(R u107 Z504 107),Z3840,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1216,Z2011,Z2902⟩,⟨⟨(R u7 Z700 7),Z3946,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1454 u61 61),(R (R Z2328 u105 105) u125 125),Z3318⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3564,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u51 (R u27 Z916 27) 51),Z4061,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,(R u1 Z1649 1),Z2688⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3715,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1091 70),Z1884,Z2792⟩,⟨⟨Z576,Z3877,Z576,Z576⟩,Z1269,(R Z2086 u43 43),(R u121 (R u107 Z3028 107) 121)⟩,⟨⟨Z739,Z3972,Z739,Z739⟩,Z1481,(R u48 Z2386 48),Z3353⟩⟩,⟨⟨⟨Z162,Z3602,Z162,Z162⟩,⟨Z987,(R Z4110 u100 100),Z987,Z987⟩,Z1698,(R Z2725 u61 61)⟩,⟨⟨(R Z417 u105 105),Z3778,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u7 Z1127 7),(R u70 Z1935 70),(R u51 Z2813 51)⟩,⟨⟨Z616,Z3904,Z616,Z616⟩,(R Z1317 u122 122),(R Z2169 u122 122),Z3098⟩,⟨⟨(R u1 Z808 1),(R Z3992 u100 100),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1500,(R u57 (R u51 Z2490 51) 57),Z3417⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3651,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1013,Z4148,Z1013,Z1013⟩,Z1744,Z2753⟩,⟨⟨Z453,Z3813,Z453,Z453⟩,Z1164,(R u7 Z1973 7),(R (R Z2858 u115 115) u127 127)⟩,⟨⟨(R u70 Z664 70),Z3930,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1421,Z2265,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z849,(R Z4014 u127 127),Z849,Z849⟩,(R u32 Z1536 32),Z2547,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z892,Z4044,Z892,Z892⟩,(R u32 Z1589 32),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z311 71),Z3694,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1063 6),Z1854,Z2779⟩,⟨⟨Z527,Z3859,Z527,Z527⟩,(R u57 Z1226 57),(R u48 Z2022 48),Z2908⟩,⟨⟨(R u7 Z706 7),Z3952,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1459,Z2363,Z3323⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3570,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z949 u91 91) u115 115),Z4081,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,(R u1 Z1659 1),(R (R Z2696 u100 100) u115 115)⟩,⟨⟨(R u1 Z376 1),Z3739,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1100 70),Z1892,Z2797⟩,⟨⟨Z580,Z3881,Z580,Z580⟩,(R (R Z1291 u28 28) u58 58),(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u32 Z751 32),Z3976,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1485 32),Z2398,Z3376⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3616,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z993,Z4116,Z993,Z993⟩,Z1705,Z2732⟩,⟨⟨Z428,Z3784,Z428,Z428⟩,(R u71 Z1139 71),(R u70 Z1944 70),(R u51 Z2818 51)⟩,⟨⟨Z625,Z3908,Z625,Z625⟩,(R Z1321 u122 122),(R u107 Z2204 107),(R Z3102 u122 122)⟩,⟨⟨(R u65 Z821 65),Z3998,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1514,(R u57 (R u51 Z2499 51) 57),Z3427⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3656,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1027 u5 5),(R Z4152 u127 127),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u51 Z1752 51),Z2757⟩,⟨⟨Z460,Z3824,Z460,Z460⟩,(R u32 Z1174 32),Z1979,Z2875⟩,⟨⟨(R u70 Z673 70),Z3934,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1426 u91 91) u96 96),(R (R Z2297 u46 46) u61 61),Z3231⟩,⟨⟨Z858,(R Z4020 u100 100),Z858,Z858⟩,(R u32 (R u27 Z1540 27) 32),(R (R Z2563 u52 52) u58 58),Z3479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3536,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z4049,Z898,Z898⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u51 Z2613 51)⟩,⟨⟨Z315,Z3701,Z315,Z315⟩,(R u6 Z1071 6),Z1869,Z2783⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3863,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u57 Z1234 57),Z2034,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z720 71),Z3958,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1466,(R Z2376 u112 112),Z3331⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3577,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z957,Z4087,Z957,Z957⟩,(R u65 Z1676 65),Z2703⟩,⟨⟨(R u1 Z385 1),Z3759,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1110,Z1905,Z2805⟩,⟨⟨Z599,Z3885,Z599,Z599⟩,(R (R Z1295 u28 28) u58 58),Z2154,Z3084⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3980,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1490,(R (R Z2432 u112 112) u127 127),Z3384⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3620,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z998,Z4121,Z998,Z998⟩,Z1716,Z2739⟩,⟨⟨Z437,Z3791,Z437,Z437⟩,(R u71 Z1148 71),(R u70 Z1950 70),(R u51 Z2823 51)⟩,⟨⟨Z633,(R Z3916 u100 100),Z633,Z633⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u107 (R Z2217 u105 105) 107),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4006,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1526,(R u57 Z2506 57),Z3436⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3663,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1037,(R Z4161 u127 127),Z1037,Z1037⟩,(R (R Z1795 u100 100) u115 115),Z2761⟩,⟨⟨Z469,Z3828,Z469,Z469⟩,Z1186,(R u71 Z1994 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u70 Z679 70),(R Z3938 u127 127),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1440,Z2304,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z868,Z4027,Z868,Z868⟩,(R u27 Z1545 27),Z2568,Z3489⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3547,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u51 Z905 51),Z4056,(R u51 Z905 51),(R u51 Z905 51)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3708,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1077 6),Z1879,Z2787⟩,⟨⟨Z556,Z3873,Z556,Z556⟩,(R u121 Z1252 121),(R u57 Z2072 57),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z727 71),Z3966,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1477 u125 125),(R Z2381 u112 112),Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3593,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z976 u28 28) u52 52),(R Z4104 u100 100),(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,(R Z1687 u105 105),Z2713⟩,⟨⟨(R u65 Z402 65),Z3763,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1120 7),(R u6 Z1918 6),Z2809⟩,⟨⟨Z609,Z3900,Z609,Z609⟩,Z1303,(R (R Z2164 u105 105) u122 122),Z3088⟩,⟨⟨(R u1 Z798 1),Z3984,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1494 32),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3390⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3641,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1002,Z4136,Z1002,Z1002⟩,Z1736,(R Z2748 u125 125)⟩,⟨⟨Z446,Z3805,Z446,Z446⟩,(R u71 Z1155 71),(R u7 Z1965 7),Z2836⟩,⟨⟨(R u6 Z644 6),Z3922,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R u27 Z1348 27) u59 59),(R u107 (R Z2222 u105 105) 107),Z3198⟩,⟨⟨(R u65 Z837 65),Z4010,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1531 u96 96),(R u121 Z2531 121),Z3443⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3670,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1045,Z4165,Z1045,Z1045⟩,Z1812,Z2766⟩,⟨⟨Z474,Z3833,Z474,Z474⟩,Z1202,(R u71 Z2002 71),Z2892⟩,⟨⟨(R u7 Z691 7),Z3942,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1450 u61 61),(R (R Z2323 u105 105) u125 125),(R (R (R Z3313 u96 96) u112 112) u127 127)⟩,⟨⟨Z875,(R Z4031 u127 127),Z875,Z875⟩,Z1550,Z2574,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3519,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z884,Z4039,Z884,Z884⟩,(R (R (R Z1583 u91 91) u96 96) u127 127),Z2586⟩,⟨⟨(R u71 Z308 71),Z3689,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1056 u69 69),(R (R Z1825 u44 44) u52 52),Z2776⟩,⟨⟨(R u107 Z507 107),Z3841,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u57 (R u27 Z1220 27) 57),(R u48 Z2013 48),Z2903⟩,⟨⟨(R u7 Z701 7),Z3947,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1455,Z2360,Z3319⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3566,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z925,(R Z4062 u127 127),Z925,Z925⟩,(R u1 Z1650 1),Z2691⟩,⟨⟨Z368,Z3733,Z368,Z368⟩,(R u70 Z1093 70),Z1886,Z2793⟩,⟨⟨Z577,Z3878,Z577,Z577⟩,Z1275,Z2117,Z3052⟩,⟨⟨(R u32 Z745 32),Z3973,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1482 32),(R u48 Z2390 48),Z3372⟩⟩,⟨⟨⟨Z163,Z3613,Z163,Z163⟩,⟨Z988,(R Z4111 u100 100),Z988,Z988⟩,Z1699,(R Z2726 u61 61)⟩,⟨⟨Z421,Z3780,Z421,Z421⟩,(R u7 Z1129 7),(R u70 Z1938 70),Z2814⟩,⟨⟨Z618,Z3905,Z618,Z618⟩,(R Z1318 u122 122),(R u107 Z2201 107),(R Z3099 u122 122)⟩,⟨⟨(R u1 Z809 1),Z3993,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1506,(R u57 Z2493 57),Z3422⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3652,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1019,Z4149,Z1019,Z1019⟩,(R Z1745 u100 100),Z2754⟩,⟨⟨Z454,Z3816,Z454,Z454⟩,(R u32 Z1168 32),(R u7 Z1976 7),Z2859⟩,⟨⟨(R u70 Z667 70),Z3931,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1422 u91 91) u96 96),(R (R Z2275 u100 100) u112 112),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z850,Z4015,Z850,Z850⟩,(R u32 Z1537 32),Z2551,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z894,Z4045,Z894,Z894⟩,(R u32 Z1595 32),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z312 71),Z3696,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1065 6),Z1860,Z2780⟩,⟨⟨Z528,Z3860,Z528,Z528⟩,(R u57 (R u27 Z1229 27) 57),Z2023,Z2909⟩,⟨⟨Z709,(R Z3955 u100 100),Z709,Z709⟩,Z1460,Z2365,Z3325⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3572,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z950 u91 91) u115 115),Z4083,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1661,(R (R Z2697 u100 100) u115 115)⟩,⟨⟨(R u1 Z377 1),Z3754,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1102 70),Z1895,Z2802⟩,⟨⟨Z583,Z3882,Z583,Z583⟩,(R (R Z1292 u28 28) u58 58),(R (R Z2141 u44 44) u58 58),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u48 Z752 48),(R Z3977 u127 127),(R u48 Z752 48),(R u48 Z752 48)⟩,Z1486,(R Z2408 u43 43),Z3378⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3617,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z995,Z4118,Z995,Z995⟩,Z1707,Z2733⟩,⟨⟨Z431,Z3786,Z431,Z431⟩,(R u71 Z1142 71),(R u70 Z1946 70),(R u51 Z2819 51)⟩,⟨⟨(R Z627 u69 69),Z3911,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1336 27),(R u107 Z2214 107),(R Z3104 u122 122)⟩,⟨⟨(R u65 Z824 65),Z4001,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1516,(R u57 (R u51 Z2502 51) 57),Z3432⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3658,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1032,Z4158,Z1032,Z1032⟩,(R u51 Z1758 51),Z2758⟩,⟨⟨Z463,Z3825,Z463,Z463⟩,Z1176,(R u71 Z1988 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u70 Z674 70),Z3935,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1428,(R (R Z2299 u46 46) u61 61),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z860,Z4021,Z860,Z860⟩,(R u32 (R u27 Z1541 27) 32),(R (R Z2565 u52 52) u58 58),Z3483⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3539,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z900 27),(R Z4051 u100 100),(R u27 Z900 27),(R u27 Z900 27)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3703,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1073 6),(R Z1874 u5 5),Z2784⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3864,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u57 Z1235 57),(R (R Z2059 u100 100) u112 112),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z721 71),Z3961,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1468,(R Z2377 u112 112),Z3333⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3579,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z963,Z4088,Z963,Z963⟩,(R u65 Z1679 65),Z2706⟩,⟨⟨(R u1 Z386 1),Z3760,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1113 7),(R u6 Z1909 6),Z2806⟩,⟨⟨(R Z601 u5 5),Z3886,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1297,Z2156,Z3085⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3981,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1491,(R u48 Z2444 48),Z3385⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3623,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z999,(R Z4122 u127 127),Z999,Z999⟩,Z1724,Z2742⟩,⟨⟨Z440,Z3792,Z440,Z440⟩,(R u71 Z1150 71),(R u70 Z1951 70),(R u51 Z2824 51)⟩,⟨⟨(R u6 Z635 6),Z3917,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u107 (R Z2218 u105 105) 107),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z832 65),Z4007,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1528 u96 96),(R u121 Z2519 121),Z3437⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3665,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1039,Z4162,Z1039,Z1039⟩,Z1800,Z2762⟩,⟨⟨Z471,Z3829,Z471,Z471⟩,Z1190,(R u71 Z1997 71),Z2886⟩,⟨⟨Z682,Z3939,Z682,Z682⟩,Z1442,Z2306,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z871,Z4028,Z871,Z871⟩,(R u27 Z1546 27),Z2570,Z3491⟩⟩⟩,⟨⟨⟨⟨Z35,Z3548,Z35,Z35⟩,⟨(R u51 (R u27 Z907 27) 51),Z4058,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,Z1640,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3710,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1079,Z1880,Z2788⟩,⟨⟨Z569,Z3874,Z569,Z569⟩,(R u121 Z1260 121),(R u57 Z2074 57),(R u121 Z2938 121)⟩,⟨⟨(R u71 Z729 71),Z3969,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1478 u125 125),Z2382,Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3595,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z977 u28 28) u52 52),(R Z4106 u100 100),(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1693,(R Z2721 u61 61)⟩,⟨⟨(R u65 Z405 65),Z3764,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1122 7),(R u6 Z1921 6),Z2810⟩,⟨⟨Z610,Z3901,Z610,Z610⟩,Z1307,(R (R Z2166 u105 105) u122 122),Z3095⟩,⟨⟨(R u1 Z802 1),Z3987,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1496 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3412⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3642,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1003,Z4137,Z1003,Z1003⟩,(R Z1741 u100 100),(R Z2750 u125 125)⟩,⟨⟨Z448,Z3806,Z448,Z448⟩,(R u71 Z1156 71),(R u7 Z1967 7),(R (R Z2853 u115 115) u127 127)⟩,⟨⟨(R u6 Z647 6),Z3925,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1415,(R u107 Z2252 107),Z3199⟩,⟨⟨Z840,Z4011,Z840,Z840⟩,(R Z1533 u96 96),(R u121 Z2532 121),Z3445⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3672,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1048,(R Z4166 u127 127),Z1048,Z1048⟩,(R (R Z1820 u44 44) u52 52),Z2767⟩,⟨⟨(R u27 Z477 27),Z3835,(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1210 u96 96),(R u71 Z2003 71),Z2894⟩,⟨⟨(R u7 Z694 7),Z3943,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1451 u61 61),(R (R Z2325 u105 105) u125 125),(R (R (R Z3314 u96 96) u112 112) u127 127)⟩,⟨⟨Z876,Z4032,Z876,Z876⟩,(R u27 Z1552 27),Z2577,Z3512⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466076 ok2466076)
