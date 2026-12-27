import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def s455821 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 17114816731) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1324083581831888902) (lf 1753270) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 106115691421881) (lf 68725718556701)) (node (node (lf 1187977) (lf 141303419248833) (lf 1187977) (lf 1187977)) (node (lf 15906218149) (lf 15436873824) (lf 15906218149) (lf 15906218149)) (lf 1646665) (lf 9445746397716005191840)) (node (node (lf 101715094462613) (lf 3187075) (lf 101715094462613) (lf 101715094462613)) (lf 103915996881045) (lf 14966972619) (lf 1080992019110461640)) (node (node (lf 12819112095) (lf 13422960712) (lf 12819112095) (lf 12819112095)) (lf 35738222026797) (lf 122609976631447) (lf 140203773485287))) (node (node (node (lf 1122437) (lf 139105067049149) (lf 1122437) (lf 1122437)) (node (lf 3837174991453258285064) (lf 15436562490) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 1597507) (lf 9298167940976811344028)) (node (node (lf 7748434236364146507923) (lf 3195149) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226791) (lf 17047617648) (lf 12819226791) (lf 12819226791)) (lf 8560262142083443753096) (lf 59380608049220)) (node (node (lf 50031738740763) (lf 14228168788) (lf 50031738740763) (lf 50031738740763)) (lf 105015642742935) (lf 101553901350691461164236816) (lf 8781713157805590528170)) (node (node (lf 53330676293657) (lf 92369177608216) (lf 53330676293657) (lf 53330676293657)) (lf 106115557187765) (lf 53332287234073) (lf 4722875450107926020144))) (node (node (node (lf 79791760605864921497911300) (lf 141304358887647) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560118009301034123400) (lf 123158724870216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042021443) (lf 140202699612375)) (node (node (lf 117108525670547) (lf 3227927) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849705) (lf 5167996997) (lf 131407277777095)) (node (node (lf 2214830107) (lf 11275395112) (lf 2214830107) (lf 2214830107)) (lf 3825541145) (lf 14698569923) (lf 68726792429645)) (node (node (lf 12013838499) (lf 98967321215016) (lf 12013838499) (lf 12013838499)) (lf 9298023808194401632412) (lf 1008925627771322520) (lf 9445818464107210014928))) (node (node (node (lf 9961593105864873607174) (lf 70926889525345) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315234859) (lf 14631485530) (lf 7315234859) (lf 7315234859)) (lf 8412670172895966150788) (lf 4722803383716452892704)) (node (node (lf 118208171548823) (lf 3350935) (lf 118208171548823) (lf 118208171548823)) (lf 12550824083) (lf 15906480325) (lf 7047258185)) (node (node (lf 14832378013) (lf 1884295) (lf 14832378013) (lf 14832378013)) (lf 34088887476266) (lf 121510599237781) (lf 139104127590573)) (node (node (lf 88253503491431971867082756) (lf 105565196386356) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551866551) (lf 9224362949183415074970) (lf 1126034062429536434)))) (node (node (node (node (lf 1204359) (lf 16846119099) (lf 1204359) (lf 1204359)) (node (lf 127005338443943) (lf 1884342) (lf 127005338443943) (lf 127005338443943)) (lf 106115691389105) (lf 139103053766869)) (node (node (lf 1204243) (lf 1157564758318907584) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 15436906596) (lf 3288719399) (lf 3288719399)) (lf 3837319128084159971336) (lf 15504023779)) (node (node (lf 119307817394325) (lf 1187845) (lf 119307817394325) (lf 119307817394325)) (lf 9002839869819446395028) (lf 16040845519) (lf 1080992018976014504)) (node (node (lf 14966579355) (lf 14630920282) (lf 14966579355) (lf 14966579355)) (lf 33539064504349) (lf 999917878962176150) (lf 140203773485231))) (node (node (node (lf 73735) (lf 141304224653501) (lf 73735) (lf 73735)) (node (lf 92919941079177) (lf 17047175226) (lf 92919941079177) (lf 92919941079177)) (lf 13356277955) (lf 1826911)) (node (node (lf 46731190509587) (lf 3326221) (lf 46731190509587) (lf 46731190509587)) (lf 1450033) (lf 58829979607107) (lf 130307766132933)) (node (node (lf 102815008792731) (lf 15033475168) (lf 102815008792731) (lf 102815008792731)) (lf 855785096552431766) (lf 132505178579145) (lf 62129722712165)) (node (node (lf 106113677910169) (lf 105563317338136) (lf 106113677910169) (lf 106113677910169)) (lf 103916399665309) (lf 119311441764553) (lf 141303419363565))) (node (node (node (lf 9887797121271134814212) (lf 140204578824383) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831894059) (lf 131954818023496) (lf 58827831894059) (lf 58827831894059)) (lf 55531042086981) (lf 140202699579599)) (node (node (lf 117110136316053) (lf 3195173) (lf 117110136316053) (lf 117110136316053)) (lf 132504104607913) (lf 7315529805) (lf 131407143526567)) (node (node (lf 4093911069) (lf 1491079) (lf 4093911069) (lf 4093911069)) (lf 106115288719529) (lf 51132995510293) (lf 139104396091627)) (node (node (lf 15235080355) (lf 116559507521576) (lf 15235080355) (lf 15235080355)) (lf 35738356244527) (lf 51683154018330) (lf 9445818464106941382832))) (node (node (node (lf 1302663) (lf 8657969217) (lf 1302663) (lf 1302663)) (node (lf 4094009381) (lf 15705227370) (lf 4094009381) (lf 4094009381)) (lf 118210990497987) (lf 141302345490653)) (node (node (lf 118209782145171) (lf 3227975) (lf 118209782145171) (lf 118209782145171)) (lf 270246767524872212) (lf 5436465227) (lf 62129453998121)) (node (node (lf 8117414157133615939732) (lf 16912539772) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559979) (lf 9003002018649834406084) (lf 9298240007367613317292)) (node (node (lf 99517413499043) (lf 119858847760436) (lf 99517413499043) (lf 99517413499043)) (lf 140200551833759) (lf 53332555817037) (lf 16443547861)))) (node (node (node (node (lf 1597587) (lf 68726792364093) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 2080950) (lf 127005875298467) (lf 127005875298467)) (lf 106115557171377) (lf 139103322218709)) (node (node (lf 10134659219) (lf 3195139) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 17047519332) (lf 7449600047) (lf 7449600047)) (lf 128107132035271) (lf 15772475619)) (node (node (lf 6789122479188201341064) (lf 11275378728) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107957927) (lf 62127843434569) (lf 59380809154602)) (node (node (lf 8191210140627843104918) (lf 1884177) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738221977645) (lf 1777753) (lf 9372026984762365821102))) (node (node (node (lf 1122439) (lf 9445872513900345131196) (lf 1122439) (lf 1122439)) (node (lf 128104447402121) (lf 119859653066816) (lf 128104447402121) (lf 128104447402121)) (lf 13624729795) (lf 123710025195735)) (node (node (lf 46732801155093) (lf 3260687) (lf 46732801155093) (lf 46732801155093)) (lf 35737416605737) (lf 129206375243971) (lf 9003074085041039229124)) (node (node (lf 120409073901723) (lf 15704563818) (lf 120409073901723) (lf 120409073901723)) (lf 35737953542169) (lf 8855446076609906966672) (lf 68726792478821)) (node (node (lf 7084274890716363292816) (lf 119856968712216) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557138605) (lf 119311441666201) (lf 132507192074417))) (node (node (node (lf 1286277) (lf 1153061709118554302) (lf 1286277) (lf 1286277)) (node (lf 102816082649251) (lf 119860995244116) (lf 102816082649251) (lf 102816082649251)) (lf 117111478853827) (lf 9371950412022486253726)) (node (node (lf 7822230218758660702340) (lf 3227943) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12282405043) (lf 14027432139) (lf 1071984270166999206)) (node (node (lf 6241624093) (lf 13422878792) (lf 6241624093) (lf 6241624093)) (lf 106115288703129) (lf 48384216432660) (lf 139104127639757)) (node (node (lf 1351717) (lf 125355600674856) (lf 1351717) (lf 1351717)) (lf 140200686117051) (lf 121510733373595) (lf 2007251))) (node (node (node (lf 1695903) (lf 141304359002337) (lf 1695903) (lf 1695903)) (node (lf 11879686315) (lf 123159932829786) (lf 11879686315) (lf 11879686315)) (lf 127008023060679) (lf 141302345490641)) (node (node (lf 1253401) (lf 3277149) (lf 1253401) (lf 1253401)) (lf 103916265447603) (lf 7449731147) (lf 128108608659625)) (node (node (lf 4228128799) (lf 11275477032) (lf 4228128799) (lf 4228128799)) (lf 138001528610971) (lf 9003002017000365523092) (lf 1648378493627121710)) (node (node (lf 125906229469349) (lf 128654940913716) (lf 125906229469349) (lf 125906229469349)) (lf 9371806279240076607646) (lf 68725718605901) (lf 1056873)))) (node (node (node (node (lf 73733) (lf 68726725247036) (lf 73733) (lf 73733)) (node (lf 1384489) (lf 14362820666) (lf 1384489) (lf 1384489)) (lf 9445602264933595545760) (lf 139103053717709)) (node (node (lf 12013723795) (lf 3350935) (lf 12013723795) (lf 12013723795)) (node (lf 16040468655) (lf 2080998) (lf 16040468655) (lf 16040468655)) (lf 7969930299079227113608) (lf 15772442787)) (node (node (lf 7969822190145161576584) (lf 1491077) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107859607) (lf 62128917192781) (lf 131407411962027)) (node (node (lf 53330676293663) (lf 16912449553) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311901) (lf 5973385289) (lf 62129856946225))) (node (node (node (lf 1122313) (lf 9445872510601273245884) (lf 1122313) (lf 1122313)) (node (lf 6789194545579406164104) (lf 138551351017536) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1613893) (lf 123710025162911)) (node (node (lf 83418980840616371454885892) (lf 3227925) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 91880723694654925561987088) (lf 129207314768067) (lf 9003074083391570215076)) (node (node (lf 981886983952629915) (lf 2080901) (lf 981886983952629915) (lf 981886983952629915)) (lf 3825639449) (lf 14295916691) (lf 62129722662989)) (node (node (lf 2617548835) (lf 128653061865496) (lf 2617548835) (lf 2617548835)) (lf 139101174472861) (lf 123709622395033) (lf 132507057856689))) (node (node (node (lf 1679517) (lf 2105473) (lf 1679517) (lf 1679517)) (node (lf 837765199746654370) (lf 128657088397396) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377215173) (lf 53332555735073)) (node (node (lf 1252017190627065862) (lf 3277117) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 12550856883) (lf 14027432133) (lf 1908841)) (node (node (lf 12684861595) (lf 14630838362) (lf 12684861595) (lf 12684861595)) (lf 864792845495894168) (lf 121510330785989) (lf 132507057823917)) (node (node (lf 29140078370853) (lf 138549740404776) (lf 29140078370853) (lf 29140078370853)) (lf 140200686117039) (lf 9224371956933029675210) (lf 2056371))) (node (node (node (lf 139273) (lf 141304358772929) (lf 139273) (lf 139273)) (node (lf 11879686309) (lf 131956025983066) (lf 11879686309) (lf 11879686309)) (lf 127008023109831) (lf 141302345441441)) (node (node (lf 3246879176145877778440) (lf 3342701) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 103916265447573) (lf 14027448519) (lf 132506789388489)) (node (node (lf 6375596055) (lf 1491089) (lf 6375596055) (lf 6375596055)) (lf 9224218816401005428890) (lf 122610110881991) (lf 132507192058063)) (node (node (lf 8412526040113556504708) (lf 12483739706) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4722659250934311747632) (lf 53332555767837) (lf 16980599019))))) (node (node (node (node (node (lf 1204357) (lf 17114816699) (lf 1204357) (lf 1204357)) (node (lf 100616656707747) (lf 14631223386) (lf 100616656707747) (lf 100616656707747)) (lf 106115691421873) (lf 105181121517887267174711324)) (node (node (lf 1319057) (lf 1157564759124345056) (lf 1319057) (lf 1319057)) (node (lf 15906349229) (lf 128657893703776) (lf 15906349229) (lf 15906349229)) (lf 44535120437257) (lf 9445746397716005126304)) (node (node (lf 119307280507029) (lf 3219847) (lf 119307280507029) (lf 119307280507029)) (lf 6936804533563976614036) (lf 16040714443) (lf 1080992019110461608)) (node (node (lf 14966595743) (lf 14228267092) (lf 14966595743) (lf 14966595743)) (lf 35738222026781) (lf 118211661586583) (lf 131407411994831))) (node (node (node (lf 1220741) (lf 141304224719085) (lf 1220741) (lf 1220741)) (node (lf 3837174995301750325256) (lf 128655343566906) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 4765294659) (lf 9298167940976811278492)) (node (node (lf 1220629) (lf 3244301) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 17047715964) (lf 16040452263) (lf 16040452263)) (lf 1663051) (lf 59380608049188)) (node (node (lf 50031738707987) (lf 1753093) (lf 50031738707987) (lf 50031738707987)) (lf 855785096552530086) (lf 123709085573321) (lf 9224435015574619766954)) (node (node (lf 87045020344130017658339344) (lf 98966247473176) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557187741) (lf 6510288921) (lf 4722875450107657584688))) (node (node (node (lf 6198790635083801870468) (lf 141304358887615) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034107016) (lf 125357748158536) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 46734412161093) (lf 122610245099679)) (node (node (lf 117110136283283) (lf 3162395) (lf 117110136283283) (lf 117110136283283)) (lf 132504104607919) (lf 7315497035) (lf 131407277777063)) (node (node (lf 1946378261) (lf 12080021511) (lf 1946378261) (lf 1946378261)) (lf 106115288719541) (lf 14698569875) (lf 68726792429613)) (node (node (lf 15235063971) (lf 12215189544) (lf 15235063971) (lf 15235063971)) (lf 9298010295745849426076) (lf 51683221266506) (lf 9445818464107210014896))) (node (node (node (lf 1302673) (lf 70926889525313) (lf 1302673) (lf 1302673)) (node (lf 3288703013) (lf 15034138720) (lf 3288703013) (lf 3288703013)) (lf 8412670172896167501956) (lf 4722803382616941264928)) (node (node (lf 118209782161559) (lf 3178821) (lf 118209782161559) (lf 118209782161559)) (lf 6863008549520194945170) (lf 15906611405) (lf 7047258153)) (node (node (lf 12684861589) (lf 15704580202) (lf 12684861589) (lf 12684861589)) (lf 34088887476250) (lf 119311307415701) (lf 8855504637150434525356)) (node (node (lf 88255274414894044026257412) (lf 109963242962996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 140200551866543) (lf 9224371956382669815962) (lf 16980549861)))) (node (node (node (node (lf 1335431) (lf 2072701) (lf 1335431) (lf 1335431)) (node (lf 127005875314855) (lf 15704965226) (lf 127005875314855) (lf 127005875314855)) (lf 106115691389089) (lf 139103053766861)) (node (node (lf 1543675923) (lf 1157563658807279808) (lf 1543675923) (lf 1543675923)) (node (lf 7449485359) (lf 128658162139236) (lf 7449485359) (lf 7449485359)) (lf 3837319128084159954952) (lf 15772459235)) (node (node (lf 119307280490633) (lf 1089553) (lf 119307280490633) (lf 119307280490633)) (lf 9002857884217955877012) (lf 8781650092566125297862) (lf 1925227)) (node (node (lf 12819095703) (lf 15033573472) (lf 12819095703) (lf 12819095703)) (lf 68723570860085) (lf 972895731106496662) (lf 140203773452495))) (node (node (node (lf 188423) (lf 141304224522429) (lf 188423) (lf 188423)) (node (lf 97318121824393) (lf 109964048269376) (lf 97318121824393) (lf 97318121824393)) (lf 13624713411) (lf 53332690034767)) (node (node (lf 46732801122323) (lf 3162383) (lf 46732801122323) (lf 46732801122323)) (lf 35737416622121) (lf 12175256455500821782594) (lf 130307766132901)) (node (node (lf 102814874558611) (lf 15301910628) (lf 102814874558611) (lf 102814874558611)) (lf 855784546461073558) (lf 132506252353737) (lf 68727060930667)) (node (node (lf 106113677893785) (lf 109961363914776) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021045) (lf 119311441764505) (lf 132507192107217))) (node (node (node (lf 1286289) (lf 140204578693311) (lf 1286289) (lf 1286289)) (node (lf 58827831861283) (lf 138551887888456) (lf 58827831861283) (lf 58827831861283)) (lf 97926090784102505085681668) (lf 140202699579551)) (node (node (lf 117110136348821) (lf 3227941) (lf 117110136348821) (lf 117110136348821)) (lf 7084346957107568115856) (lf 6241755205) (lf 127008828350631)) (node (node (lf 6241394717) (lf 12483354682) (lf 6241394717) (lf 6241394717)) (lf 106115288719513) (lf 50583441154116) (lf 132507057873101)) (node (node (lf 12013887651) (lf 14362673192) (lf 12013887651) (lf 12013887651)) (lf 35738356244511) (lf 122610379350171) (lf 9445818463007429755056))) (node (node (node (lf 1433735) (lf 8657838145) (lf 1433735) (lf 1433735)) (node (lf 7315234853) (lf 16107880560) (lf 7315234853) (lf 7315234853)) (lf 127007083520195) (lf 123710025179345)) (node (node (lf 118209782210711) (lf 3162443) (lf 118209782210711) (lf 118209782210711)) (lf 32989107363876) (lf 5436465223) (lf 7047028777)) (node (node (lf 1302559) (lf 2080775) (lf 1302559) (lf 1302559)) (lf 105016045559963) (lf 8117540287063797563540) (lf 1957999)) (node (node (lf 125905692565667) (lf 123157382692916) (lf 125905692565667) (lf 125905692565667)) (lf 7084410014100092207262) (lf 68725987057755) (lf 16443547829)))) (node (node (node (node (lf 1597603) (lf 70377133670492) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 105565599039546) (lf 127005875364007) (lf 127005875364007)) (lf 141300197728441) (lf 123709890928797)) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (node (lf 4058562945784431853606) (lf 15705358442) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 128107668906183) (lf 15504007363)) (node (node (lf 7969714099905612644488) (lf 12080021509) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107957911) (lf 62128917192783) (lf 60480320782378)) (node (node (lf 1318945) (lf 1884305) (lf 1318945) (lf 1318945)) (lf 35738221977629) (lf 53332287332425) (lf 9372022478413690945710))) (node (node (node (lf 1237127) (lf 9445872513900345000124) (lf 1237127) (lf 1237127)) (node (lf 128104984289445) (lf 125357211287616) (lf 128104984289445) (lf 128104984289445)) (lf 15235342531) (lf 140202833862875)) (node (node (lf 46732801187861) (lf 3293455) (lf 46732801187861) (lf 46732801187861)) (lf 62125695672361) (lf 120410416439491) (lf 9003074085041039229092)) (node (node (lf 120409073868947) (lf 16107217008) (lf 120409073868947) (lf 120409073868947)) (lf 4362543157) (lf 14430150867) (lf 59930565189709)) (node (node (lf 8264866511433774596240) (lf 123155503644696) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557138589) (lf 123709622493385) (lf 141303419363505))) (node (node (node (lf 1417349) (lf 1153061709118423230) (lf 1417349) (lf 1417349)) (node (lf 129204361715875) (lf 123159530176596) (lf 129204361715875) (lf 129204361715875)) (lf 125907571876035) (lf 1843297)) (node (node (lf 7822230220957683957892) (lf 3309863) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12550840499) (lf 13758980293) (lf 1044962122311188646)) (node (node (lf 3394471143134332141588) (lf 14228185172) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 101716973658265) (lf 414379549934518292) (lf 139104127639725)) (node (node (lf 29139809902627) (lf 15436415016) (lf 29139809902627) (lf 29139809902627)) (lf 106115691372719) (lf 122610245066955) (lf 2007219))) (node (node (node (lf 1695919) (lf 141304359002305) (lf 1695919) (lf 1695919)) (node (lf 11611234469) (lf 125358956118106) (lf 11611234469) (lf 11611234469)) (lf 118211393151171) (lf 123710025113761)) (node (node (lf 18143619751945) (lf 3318163) (lf 18143619751945) (lf 18143619751945)) (lf 103915996995749) (lf 6375989319) (lf 132506789404873)) (node (node (lf 2080595991) (lf 12080021521) (lf 2080595991) (lf 2080595991)) (lf 7010609527555859234970) (lf 9003002018649834291348) (lf 132507192090855)) (node (node (lf 125906229502117) (lf 131953475846196) (lf 125906229502117) (lf 125906229502117)) (lf 1581121) (lf 68725718605853) (lf 1056857)))) (node (node (node (node (lf 172037) (lf 141304224768237) (lf 172037) (lf 172037)) (node (lf 26940786663461) (lf 119859250413626) (lf 26940786663461) (lf 26940786663461)) (lf 9445602264933595480224) (lf 139103053717661)) (node (node (lf 14161207443) (lf 3211529) (lf 14161207443) (lf 14161207443)) (node (lf 11745452199) (lf 131957099724906) (lf 11745452199) (lf 11745452199)) (lf 8560226109437932765320) (lf 1876069)) (node (node (lf 7969822190145161560200) (lf 12483338298) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015642841255) (lf 62128917192777) (lf 131407411765419)) (node (node (lf 35736342732825) (lf 16912621692) (lf 35736342732825) (lf 35736342732825)) (lf 68723570810925) (lf 48933972287513) (lf 62129722499121))) (node (node (node (lf 40134926082057) (lf 141304358985967) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123428) (lf 17047224384) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734143692867) (lf 140202833862863)) (node (node (lf 99516071190675) (lf 3277077) (lf 99516071190675) (lf 99516071190675)) (lf 91882494582086001678942224) (lf 981897982156300482) (lf 9003074085041038983332)) (node (node (lf 981886983818403986) (lf 1187847) (lf 981886983818403986) (lf 981886983818403986)) (lf 35737953443865) (lf 14698602707) (lf 62129722662957)) (node (node (lf 23092294615075) (lf 131951596797976) (lf 23092294615075) (lf 23092294615075)) (lf 139100905971885) (lf 1008925627905638600) (lf 141303419347153))) (node (node (node (lf 1679533) (lf 8658067569) (lf 1679533) (lf 1679533)) (node (lf 1053937981860438178) (lf 131955623329876) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125908377247941) (lf 53332287299617)) (node (node (lf 100615582834835) (lf 3244351) (lf 100615582834835) (lf 100615582834835)) (lf 12282388643) (lf 14832771277) (lf 7584161893)) (node (node (lf 14832345243) (lf 15033491552) (lf 14832345243) (lf 14832345243)) (lf 864792845361676440) (lf 121510330785941) (lf 139104396091597)) (node (node (lf 55528357437477) (lf 17047027752) (lf 55528357437477) (lf 55528357437477)) (lf 140200686117023) (lf 8191345281055680184474) (lf 1859795))) (node (node (node (lf 270353) (lf 141304224686305) (lf 270353) (lf 270353)) (node (lf 12685025453) (lf 138553095848026) (lf 12685025453) (lf 12685025453)) (lf 7896134315035445444742) (lf 141302345375905)) (node (node (lf 3246879176145877762056) (lf 3211631) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 134702859493557) (lf 14966989007) (lf 132506789388457)) (node (node (lf 6375858207) (lf 12483436602) (lf 6375858207) (lf 6375858207)) (lf 9224227823600260169882) (lf 122610110881943) (lf 132507192058031)) (node (node (lf 1368103) (lf 12886392896) (lf 1368103) (lf 1368103)) (lf 4722659250934311747616) (lf 68725987057741) (lf 16980599003))))) (node (node (node (node (node (lf 1335429) (lf 16846250203) (lf 1335429) (lf 1335429)) (node (lf 127004935774371) (lf 15033876576) (lf 127004935774371) (lf 127004935774371)) (lf 106115691421857) (lf 123709890978005)) (node (node (lf 1450129) (lf 1157564759124345024) (lf 1450129) (lf 1450129)) (node (lf 1433647) (lf 138553498501216) (lf 1433647) (lf 1433647)) (lf 3837319128084159971396) (lf 9445746397715736690848)) (node (node (lf 101715094462601) (lf 1089543) (lf 101715094462601) (lf 101715094462601)) (lf 9002857885867424759972) (lf 14966972615) (lf 1049465172316979368)) (node (node (lf 10671579287) (lf 1753105) (lf 10671579287) (lf 10671579287)) (lf 68723839311931) (lf 122609976533143) (lf 131407411994799))) (node (node (node (lf 1351813) (lf 141304224719069) (lf 1351813) (lf 1351813)) (node (lf 3837174995301750308872) (lf 131953878499386) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 5033730115) (lf 9298154428528259072156)) (node (node (lf 29138736029715) (lf 3260685) (lf 29138736029715) (lf 29138736029715)) (lf 16040583343) (lf 58829979623499) (lf 486445941139210276)) (node (node (lf 10404224882845128286226) (lf 1753221) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855785096552530070) (lf 132505178595529) (lf 9224444022773874507946)) (node (node (lf 87046200935750735069642768) (lf 12215058456) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139101174472891) (lf 5973286937) (lf 4722875449008145956912))) (node (node (node (lf 7379382255801213173892) (lf 141304358756543) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 15436677192) (lf 1400875) (lf 1400875)) (lf 55530505183301) (lf 140202699612367)) (node (node (lf 99516339658901) (lf 3211553) (lf 99516339658901) (lf 99516339658901)) (lf 106114751766697) (lf 5436448837) (lf 128108608413863)) (node (node (lf 4093878299) (lf 12080701492) (lf 4093878299) (lf 4093878299)) (lf 101717107974313) (lf 8043744303020015894674) (lf 110016824868412175078228012)) (node (node (lf 11476983971) (lf 102265856147496) (lf 11476983971) (lf 11476983971)) (lf 9298023808193998979228) (lf 51683221266458) (lf 8892402629997261095088))) (node (node (node (lf 1433745) (lf 70926889394241) (lf 1433745) (lf 1433745)) (node (lf 4094042157) (lf 15302574180) (lf 4094042157) (lf 4094042157)) (lf 1630279) (lf 123710025212121)) (node (node (lf 100615985488019) (lf 3227973) (lf 100615985488019) (lf 100615985488019)) (lf 1482805) (lf 8707854109071898132676) (lf 7584161865)) (node (node (lf 14832345237) (lf 16107233392) (lf 14832345237) (lf 14832345237)) (lf 34088820228122) (lf 134704738771093) (lf 9298240007368015970476)) (node (node (lf 99517145063587) (lf 116560312827956) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866527) (lf 1810525) (lf 16980549845)))) (node (node (node (node (lf 1597575) (lf 70926889492573) (lf 1597575) (lf 1597575)) (node (lf 100617059360931) (lf 16107618416) (lf 100617059360931) (lf 100617059360931)) (lf 141300197744825) (lf 139103053766813)) (node (node (lf 1812127763) (lf 3162371) (lf 1812127763) (lf 1812127763)) (node (lf 4228243495) (lf 131956697071716) (lf 4228243495) (lf 4228243495)) (lf 128106595147973) (lf 15369789635)) (node (node (lf 119309428007061) (lf 1187973) (lf 119309428007061) (lf 119309428007061)) (lf 9002857885867424645268) (lf 1712209) (lf 60480388161610)) (node (node (lf 14966579351) (lf 15301640209) (lf 14966579351) (lf 14966579351)) (lf 68723570860077) (lf 999917878962077846) (lf 140203773452463))) (node (node (node (lf 319495) (lf 139104127525053) (lf 319495) (lf 319495)) (node (lf 128104984289447) (lf 116561118134336) (lf 128104984289447) (lf 128104984289447)) (lf 14161584323) (lf 53332690034719)) (node (node (lf 29139004497941) (lf 3211535) (lf 29139004497941) (lf 29139004497941)) (lf 62125695688745) (lf 12175328513094859710530) (lf 128108474179749)) (node (node (lf 102815008776339) (lf 1884165) (lf 102815008776339) (lf 102815008776339)) (lf 1515577) (lf 8265082710607389065360) (lf 62129722712141)) (node (node (lf 123705863938201) (lf 116558433779736) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021037) (lf 123709622509769) (lf 141303419363561))) (node (node (node (lf 1417361) (lf 140203773386943) (lf 1417361) (lf 1417361)) (node (lf 96218878664867) (lf 17047289928) (lf 96218878664867) (lf 96218878664867)) (lf 97926681079912863791333380) (lf 8265145767599913156766)) (node (node (lf 6641530511650192507012) (lf 3162407) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8855234388183685070992) (lf 7315497029) (lf 131407143297191)) (node (node (lf 4093878293) (lf 12885426183) (lf 4093878293) (lf 4093878293)) (lf 101717107875993) (lf 414379549934518292) (lf 139104127639781)) (node (node (lf 15235113123) (lf 119858042454056) (lf 15235113123) (lf 15235113123)) (lf 1432179320012783646) (lf 121510733439131) (lf 2056437))) (node (node (node (lf 1695879) (lf 70926084087873) (lf 1695879) (lf 1695879)) (node (lf 7315365933) (lf 16913186940) (lf 7315365933) (lf 7315365933)) (lf 118211393167559) (lf 141302345490649)) (node (node (lf 6715326495144419672198) (lf 3211601) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 32989107363860) (lf 6376005711) (lf 132506789404901)) (node (node (lf 2214846491) (lf 2080903) (lf 2214846491) (lf 2214846491)) (lf 103916399648939) (lf 9003002018649834406036) (lf 62129856929871)) (node (node (lf 125906229436579) (lf 125356405981236) (lf 125906229436579) (lf 125906229436579)) (lf 9371810785588751483038) (lf 53332555816989) (lf 16443416757)))) (node (node (node (node (lf 873787397950718084) (lf 70377133670460) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6715398561535624495238) (lf 109963645616186) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7121298999747529801888) (lf 139103322218701)) (node (node (lf 12013707411) (lf 3227907) (lf 12013707411) (lf 12013707411)) (node (lf 11879702695) (lf 16108011632) (lf 11879702695) (lf 11879702695)) (lf 128107668906181) (lf 15504007331)) (node (node (lf 7969822190145161576596) (lf 12080685108) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015777091751) (lf 53331750395977) (lf 131407546245291)) (node (node (lf 35736342749209) (lf 15704662122) (lf 35736342749209) (lf 35736342749209)) (lf 68723839311925) (lf 6510288981) (lf 1974385))) (node (node (node (lf 1368199) (lf 9445872513899808129212) (lf 1368199) (lf 1368199)) (node (lf 128105521160357) (lf 15436611648) (lf 128105521160357) (lf 128105521160357)) (lf 14161633475) (lf 123710025162959)) (node (node (lf 83417800140907063963435012) (lf 3326223) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 62126769446957) (lf 129206509461699) (lf 8707908163813707907236)) (node (node (lf 837756402579759250) (lf 16912523388) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339638497305) (lf 14698586323) (lf 59930565189677)) (node (node (lf 8265006124671624773776) (lf 125354526933016) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472885) (lf 123709622493337) (lf 141303419347177))) (node (node (node (lf 1679493) (lf 1153061708313116862) (lf 1679493) (lf 1679493)) (node (lf 129205167055019) (lf 125358553464916) (lf 129205167055019) (lf 129205167055019)) (lf 125908377182403) (lf 53332689952801)) (node (node (lf 7822230220957885309060) (lf 3178801) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 12148170915) (lf 14832738507) (lf 1071984270166769830)) (node (node (lf 10805813403) (lf 1753095) (lf 10805813403) (lf 10805813403)) (lf 106115288604825) (lf 119311307530437) (lf 139104396091621)) (node (node (lf 55528088969251) (lf 128654135607336) (lf 55528088969251) (lf 55528088969251)) (lf 106115691372703) (lf 122610245066907) (lf 2056419))) (node (node (node (lf 927837191354318982) (lf 141304358904033) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992683) (lf 15436824666) (lf 12684992683) (lf 12684992683)) (lf 127007486173379) (lf 141302345474265)) (node (node (lf 3246879176145877778452) (lf 3342687) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 103915996995733) (lf 7449862223) (lf 132506789404841)) (node (node (lf 4228112411) (lf 12080783412) (lf 4228112411) (lf 4228112411)) (lf 9224227824150620029098) (lf 119311441748167) (lf 140203907735787)) (node (node (lf 6641602578041397330052) (lf 138550545711156) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35738356260913) (lf 53332555767885) (lf 1056825)))) (node (node (node (node (lf 303109) (lf 141304224768221) (lf 303109) (lf 303109)) (node (lf 26940786647049) (lf 123157785346106) (lf 26940786647049) (lf 26940786647049)) (lf 9445602264933327044768) (lf 9298167940976811344076)) (node (node (lf 12013756563) (lf 3227913) (lf 12013756563) (lf 12013756563)) (node (lf 12819226795) (lf 17047568490) (lf 12819226795) (lf 12819226795)) (lf 8560262138234951729288) (lf 57731139018789)) (node (node (lf 1269787) (lf 12885991488) (lf 1269787) (lf 1269787)) (lf 105015642841239) (lf 101553310987325458780586000) (lf 9224444023324234498250)) (node (node (lf 53328528777241) (lf 2080785) (lf 53328528777241) (lf 53328528777241)) (lf 68723570810909) (lf 5973385241) (lf 4722875450107926216784))) (node (node (node (lf 79790579942186610048679940) (lf 141304358985951) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560081976655523119240) (lf 14362935368) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530236715075) (lf 140202833862815)) (node (node (lf 117108257235091) (lf 3162391) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849709) (lf 1053955576194228418) (lf 128108608643271)) (node (node (lf 981886983952621714) (lf 1187975) (lf 981886983952621714) (lf 981886983952621714)) (lf 4362543145) (lf 14430134467) (lf 68727060930637)) (node (node (lf 11208532131) (lf 138548666662936) (lf 11208532131) (lf 11208532131)) (lf 139100905971869) (lf 1008925627905638552) (lf 141303419314385))) (node (node (node (lf 918828892453732484) (lf 8658067553) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1053944579064430763) (lf 138552693194836) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 7822338331541218279556) (lf 4722803383716721393744)) (node (node (lf 118207768879251) (lf 3277119) (lf 118207768879251) (lf 118207768879251)) (lf 12282388627) (lf 15906513101) (lf 62129454227529)) (node (node (lf 10805813397) (lf 15301927012) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 117112149942421) (lf 139104396091565)) (node (node (lf 55528894308389) (lf 12215287860) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309487) (lf 9224371956933029675162) (lf 1859763))) (node (node (node (lf 401425) (lf 141304224686273) (lf 401425) (lf 401425)) (node (lf 15906250925) (lf 17047437402) (lf 15906250925) (lf 15906250925)) (lf 8486430125394151096454) (lf 9445746397716005191888)) (node (node (lf 88520954929301) (lf 3285391) (lf 88520954929301) (lf 88520954929301)) (lf 101716973625493) (lf 16040730831) (lf 128108474212521)) (node (node (lf 10805829787) (lf 12885426193) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 119311441649815) (lf 140203907735759)) (node (node (lf 10846892702916925472774) (lf 13423263816) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 4722659250934043246624) (lf 68725987057693) (lf 16980598971))))) (node (node (node (node (node (lf 1597573) (lf 16846250171) (lf 1597573) (lf 1597573)) (node (lf 100617059377319) (lf 15302312036) (lf 100617059377319) (lf 100617059377319)) (lf 141300197744829) (lf 139103322218715)) (node (node (lf 1712273) (lf 1157564759124213952) (lf 1712273) (lf 1712273)) (node (lf 3288719403) (lf 17047486560) (lf 3288719403) (lf 3288719403)) (lf 3837319124235667931144) (lf 9445746396616225063072)) (node (node (lf 119309428007063) (lf 1106053) (lf 119309428007063) (lf 119309428007063)) (lf 9002857885867424759956) (lf 16040714439) (lf 1080992019110232232)) (node (node (lf 12819095707) (lf 1753233) (lf 12819095707) (lf 12819095707)) (lf 33539064504365) (lf 999917878962176198) (lf 140203773485263))) (node (node (node (lf 1613957) (lf 141304224653533) (lf 1613957) (lf 1613957)) (node (lf 97318121824421) (lf 138550948364346) (lf 97318121824421) (lf 97318121824421)) (lf 40686628405315) (lf 9298167940976408625308)) (node (node (lf 46730922074131) (lf 3293453) (lf 46730922074131) (lf 46730922074131)) (lf 8781505959783715651750) (lf 58829979639883) (lf 57181383196708)) (node (node (lf 87421711769747) (lf 14630821978) (lf 87421711769747) (lf 87421711769747)) (lf 828762948696850582) (lf 132506252353743) (lf 1941613)) (node (node (lf 87046201075363972919820304) (lf 102264782405656) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 103916399665325) (lf 123709622509781) (lf 132507192107241))) (node (node (node (lf 7379454313395251101828) (lf 140204578824415) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 58827831877675) (lf 128656283091016) (lf 58827831877675) (lf 58827831877675)) (lf 55531042054213) (lf 140202699612319)) (node (node (lf 117108525703317) (lf 3277089) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607917) (lf 6241787981) (lf 131407143526599)) (node (node (lf 2214830101) (lf 1490951) (lf 2214830101) (lf 2214830101)) (lf 101717107974297) (lf 1744981) (lf 110016824881924623227781164)) (node (node (lf 12013854883) (lf 105564391079976) (lf 12013854883) (lf 12013854883)) (lf 1564735) (lf 50583642390554) (lf 9445818464107209818288))) (node (node (node (lf 1695889) (lf 8657969249) (lf 1695889) (lf 1695889)) (node (lf 7315267629) (lf 1884374) (lf 7315267629) (lf 7315267629)) (lf 1468216364241534982) (lf 123710025212113)) (node (node (lf 118208171532435) (lf 3211591) (lf 118208171532435) (lf 118208171532435)) (lf 33538661720085) (lf 1695823) (lf 7584161833)) (node (node (lf 14832607389) (lf 16912449543) (lf 14832607389) (lf 14832607389)) (lf 105016045559987) (lf 121510330671253) (lf 9298226494919463764140)) (node (node (lf 125905424130211) (lf 14362771508) (lf 125905424130211) (lf 125905424130211)) (lf 140200551833775) (lf 53332555817045) (lf 16980549813)))) (node (node (node (node (lf 1335443) (lf 70926889492541) (lf 1335443) (lf 1335443)) (node (lf 127005338427555) (lf 16912924796) (lf 127005338427555) (lf 127005338427555)) (lf 141300197744801) (lf 123709890928845)) (node (node (lf 14295127719955) (lf 3187075) (lf 14295127719955) (lf 14295127719955)) (node (lf 7449468967) (lf 138553766936676) (lf 7449468967) (lf 7449468967)) (lf 110514274869385) (lf 15369789603)) (node (node (lf 119309428007049) (lf 10201636888) (lf 119309428007049) (lf 119309428007049)) (lf 105015777091763) (lf 53331750412361) (lf 60480388161578)) (node (node (lf 14966841503) (lf 15302008932) (lf 14966841503) (lf 14966841503)) (lf 68723570860061) (lf 999917328870719638) (lf 8855513644349823500462))) (node (node (node (lf 581639) (lf 9445872513900345131228) (lf 581639) (lf 581639)) (node (lf 128105521160359) (lf 14362869824) (lf 128105521160359) (lf 128105521160359)) (lf 15235326147) (lf 1576312102422429726)) (node (node (lf 46731190542357) (lf 3244303) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446959) (lf 113813212455107) (lf 134705543946405)) (node (node (lf 120407194820755) (lf 1884293) (lf 120407194820755) (lf 120407194820755)) (lf 35737953542185) (lf 8855378520966094717072) (lf 62129722712109)) (node (node (lf 123708011454617) (lf 14362542104) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021021) (lf 123709622509721) (lf 132507192074449))) (node (node (node (lf 1679505) (lf 1153061709118554334) (lf 1679505) (lf 1679505)) (node (lf 102815948431523) (lf 14363033684) (lf 102815948431523) (lf 102815948431523)) (lf 97926681115943859833552900) (lf 9371954918371161129118)) (node (node (lf 7822122132367603810436) (lf 3211559) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8855301943827497320592) (lf 7315628109) (lf 1071984270166999238)) (node (node (lf 6241361941) (lf 12886007872) (lf 6241361941) (lf 6241361941)) (lf 106115288703145) (lf 50583441154068) (lf 130307900350669)) (node (node (lf 8338730055520019054755) (lf 123156577386536) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115691405495) (lf 138003542139083) (lf 2007267))) (node (node (node (lf 1433759) (lf 141304359002353) (lf 1433759) (lf 1433759)) (node (lf 3984766962290204688420) (lf 2080982) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 127007486189767) (lf 123710025179297)) (node (node (lf 7895918115861830975622) (lf 3342673) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 30789882642452) (lf 7449747535) (lf 128108608659657)) (node (node (lf 2214846487) (lf 10201735192) (lf 2214846487) (lf 2214846487)) (lf 105015911211163) (lf 9002984002601856041108) (lf 62129856929839)) (node (node (lf 99517413531813) (lf 15436513332) (lf 99517413531813) (lf 99517413531813)) (lf 9371810785588483047582) (lf 68725718605909) (lf 1135041811574325428)))) (node (node (node (node (lf 1089541) (lf 70377133539388) (lf 1089541) (lf 1089541)) (node (lf 8486285992611741450374) (lf 116560715481146) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9445602264933595545776) (lf 139103322218653)) (node (node (lf 10403111059) (lf 3252619) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 16913318012) (lf 12819243183) (lf 12819243183)) (lf 8560262142083443769540) (lf 15772442819)) (node (node (lf 7969822186296669536392) (lf 1490949) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015777091735) (lf 62127843418185) (lf 131407411962059)) (node (node (lf 53328528793625) (lf 16107315312) (lf 53328528793625) (lf 53328528793625)) (lf 68723839311917) (lf 53332287332377) (lf 70926084202605))) (node (node (node (lf 1630343) (lf 9335178535360133824700) (lf 1630343) (lf 1630343)) (node (lf 128105521225897) (lf 128655746220096) (lf 128105521225897) (lf 128105521225897)) (lf 8338874188302428700867) (lf 140202833862871)) (node (node (lf 83418980732527781374738436) (lf 3178773) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 62126769446953) (lf 129207314800843) (lf 9003056068993060733092)) (node (node (lf 981871590655615122) (lf 2080773) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825639465) (lf 14295916739) (lf 68727060930661)) (node (node (lf 1335331) (lf 15436283928) (lf 1335331) (lf 1335331)) (lf 139101174472877) (lf 119311307448473) (lf 132507057856721))) (node (node (node (lf 1417373) (lf 1148555359906676926) (lf 1417373) (lf 1417373)) (node (lf 129205167022243) (lf 15436775508) (lf 129205167022243) (lf 129205167022243)) (lf 117111747322053) (lf 53332555800657)) (node (node (lf 1237015) (lf 3211569) (lf 1237015) (lf 1237015)) (lf 12148170899) (lf 15906480331) (lf 1071983720075411622)) (node (node (lf 10537361557) (lf 1753223) (lf 10537361557) (lf 10537361557)) (lf 864792845495992488) (lf 119311307530389) (lf 132507057823949)) (node (node (lf 55528894275619) (lf 131952670539816) (lf 55528894275619) (lf 55528894275619)) (lf 140200686117047) (lf 122610245001371) (lf 2056403))) (node (node (node (lf 1187857) (lf 141304358904001) (lf 1187857) (lf 1187857)) (node (lf 15906218155) (lf 128657491050586) (lf 15906218155) (lf 15906218155)) (lf 127008023044291) (lf 141302345441489)) (node (node (lf 3246879172297385738248) (lf 3309933) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 103916265447589) (lf 14027448523) (lf 128108608430249)) (node (node (lf 4228112407) (lf 1490961) (lf 4228112407) (lf 4228112407)) (lf 9224227824150620029082) (lf 119311441748119) (lf 140203907735783)) (node (node (lf 8412490009117514285188) (lf 17047126068) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 35738221944865) (lf 68725987057749) (lf 17114833147)))) (node (node (node (node (lf 565253) (lf 139105067180253) (lf 565253) (lf 565253)) (node (lf 3837174995301750325284) (lf 125356808634426) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 9445602263833815416992) (lf 8265136760400524181660)) (node (node (lf 14161240211) (lf 3178765) (lf 14161240211) (lf 14161240211)) (node (lf 16040452267) (lf 138554572243056) (lf 16040452267) (lf 16040452267)) (lf 8560262142083443769480) (lf 59930162274341)) (node (node (lf 50031738724379) (lf 13422862408) (lf 50031738724379) (lf 50031738724379)) (lf 100617327796375) (lf 101553901350691461298487312) (lf 9224444023324234498218)) (node (node (lf 53330676293661) (lf 2080913) (lf 53330676293661) (lf 53330676293661)) (lf 95509714816837451367415836) (lf 6510288969) (lf 4722875450107926216752))) (node (node (node (lf 79791760533807327459983364) (lf 141304358985919) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8560118005452542083208) (lf 119860189937736) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 46734412128323) (lf 122610245099727)) (node (node (lf 99516339626131) (lf 3211543) (lf 99516339626131) (lf 99516339626131)) (lf 106114751783081) (lf 1053962173398221003) (lf 128108608643239)) (node (node (lf 1286173) (lf 10201653272) (lf 1286173) (lf 1286173)) (lf 4362543129) (lf 14430134419) (lf 68727060930605)) (node (node (lf 11476967587) (lf 17046896664) (lf 11476967587) (lf 11476967587)) (lf 7084401006900703232156) (lf 1008925627905540248) (lf 141303419314353))) (node (node (node (lf 647199) (lf 8658067521) (lf 647199) (lf 647199)) (node (lf 4094009387) (lf 17047388244) (lf 4094009387) (lf 4094009387)) (lf 8412634141899923931268) (lf 4722803383716721393696)) (node (node (lf 100615985504407) (lf 3309887) (lf 100615985504407) (lf 100615985504407)) (lf 12550824099) (lf 14832738501) (lf 62129454227497)) (node (node (lf 12684894365) (lf 1884167) (lf 12684894365) (lf 12684894365)) (lf 34638710399003) (lf 134705007239381) (lf 139104127590605)) (node (node (lf 55528894341157) (lf 102266661453876) (lf 55528894341157) (lf 55528894341157)) (lf 105015911309471) (lf 9224371956933029609626) (lf 1728691))) (node (node (node (lf 663569) (lf 141304224555201) (lf 663569) (lf 663569)) (node (lf 12684992677) (lf 125359358771296) (lf 12684992677) (lf 12684992677)) (lf 8486466157489704943750) (lf 8302034753247350751392)) (node (node (lf 84122774184073) (lf 3252619) (lf 84122774184073) (lf 84122774184073)) (lf 134702591025317) (lf 13893198023) (lf 132506789159081)) (node (node (lf 10805829783) (lf 12886089792) (lf 10805829783) (lf 10805829783)) (lf 35738222026805) (lf 122609976631495) (lf 140203907735727)) (node (node (lf 1324083581899038726) (lf 14228570196) (lf 1324083581899038726) (lf 1324083581899038726)) (lf 4722659249834531618848) (lf 68725718556749) (lf 17114816747))))))
set_option maxRecDepth 524288 in
private def p455821 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd344c0897f12ea2ecc21e81d713062adc4c34bd5833602b407a4ab792de164449d890900ee012c48685a70a66262c28d81a10f4a1e743318661055e1db42f285710146033407a808902f22ada5e9c001119e2246481889097a3067c456c8ad00c12f3e0e88993010a020437a8bb7976e08f25e6c087010a013c026877715ee1d9c3e24bcb84d2098c1ff4bc78d36021442c8bcb132e1bd45e38b729797216434d84ab009e01343ca885b10d2219c3b1899b12fe267c4c587f7105e19945b68978975302140418333175225fa5cec0ad05d912ae2558b9d13252f26199837f05d52e763f1898f173a1b6436d8997178f267c57bc087010a21bc57b4b9d932a1f8c4c787e513061f9c4ba8087010a267c4bc8bc70d461c9c3948997173a21bc3e54bc7810a02040e881dd12e2082c11e86f50dee265c4c08bc58e522eca5e1c5e70a952f063bb87c6977f227c0244bb589e221425cec6d90de61bd44c0897111d7077457844f187ae25e2255c7d30f9a26544848085010201dc032804d13362e744c58bb513061fa43f6898f12ea21743988813102a17ac2fd85fd06fa0e6c1ca838b009225fc4bd889f111e23ac5dd8375048a096c388870f038a06fc27884ab084a1a8436c86e3047a25c25ddc3cf12f12ed65ce898b133617dc5da87eb12ea2e7c4bf899f132a266c5ce898b0bee2ed442e87eb12ea2efc5dd837d102d2efe1e8897b177b0e2c40b4bbb810a020c20d8877172a265a5dcc3d108352ede1058978976b266c4ca898f0e622e745d7c98b0bee21744094b9d933626545ce89870b5a16bc2d3898112de260c5d7898f0e622ece3708b92975f1fac4ba833901621fac4ba8995175e1cac4cb888112fe2ec61ca82ec975f1fac4ba8859102a0e544bf8879133d2eb61e38374973b2e7404380830d06261c5d5c637133d2b3e4478ace973b266c027804b0bca157c4c186270cea2e744c085ad130d2ea65d18978974f02c42a74ba58f96265a5d0c6db132d2e760438085173a1b6437286e1132e263c3e587eb0e4e2e825cec995173a2e5c4c787eb17432e844ba4ba387ae10725d0c08501062e7c4bf881906fa0e2c4cf841b07a225ea5cec995010e0214393872b132e2e743e54b9f872a217c40b4b9d932a2e5c5cdc98f0dda264a5ccc0b105d92e5e3988b92972b1cac4094b93888e1a82254c247049617142e1811f024612a42528aca972302c40ee833505dd2e3e48088ea971b10ac2698460971714d42ee4b1f8fca21f45c48b130eb62c7a5c4c7e5106620c430d8b48970f02640764b858692082c1204b1387722c4a26cc4dd09b21ac25c1c77b041e1b425c0c34906452dfe5bf86150ebe20ba5bfcb25105e20c430b8b1296fb213c42983db15c52d7e23c8b5e96f7137c2304b678ef61f22374c6e9128201d43c589d28dd32dec374896516ce2a525bdc95100ea1e2c5224b798eee264a5b9c04d009e021c3b387ca8c172dcc3af87610c152dde34486b696eb2dcc3ae875b0c17182c02e83b910652dce4178831076e182a5b8c335007603ea306c53b0bc617642c780970c1a04d2305c60d0c152dbe1ec877f10a92db61eb87f710a52dae1da830696d311bc3674b678f1601d258ec5ab16392d9637986d0967705842718b3a96c71f9c41b4b6188da16325afc7790d9d2d7639386b096b708441934b5988ca1b5a5abc58f0d961f825aac27f00b92d4e15b822491bb22c447e88dc8acf1ae42b3830a955f2abc3f048b585a60e84182489980c2226445a4b518a36198259ec53b16791d5e3ab805c969f0ed44194b4d8e4e20525a5c4590d612d263ad8b3a968f0f5c58c4b2b879e2caa5a2c20b0da12cd616c83e116692d0e324878b109d2d0623886ce967f0a8403a4b3d8c62162259dc75d00b92ce622c86b6918724044614b3786fa0fea59ac80306ed2cce16c83a506ed2cc62578436965f0ed41a18418965b0eac1bb4b2b85b20c92594c45b00b92c9e1c28816964b1d8402e4b238eee2142590c4770b1d2c7e30c882e963b14cc2c54b1b8ff6177258cc2d106860c9258bc5330b4e18dc2c44b158b4e1622589c3b700b92c4600e801b05dd2c3e1688345064d2c363fb883096171b4c2328486961319042c74b078bd6205a582c2dd05b60052468c8ff11a12c0e1a18326960321cc4174aff88e22bea57ec4710da523a647f88e895eb0d0c57a4afb8a6616a42c54af98dde1b4a57bc7770f912bd61da841e95e70e2c1754af1888e1a9a577c0c30ad92b7e26a8ade95db1adc35984e10eb20172575c6b70d66138422e4ae38a0e2b8a574c78d0a0e01d2573c2570e492b96394870e95c70a9403a4ae18d2a005256fc4d7105d2b763f1868f0fc12b6e3be886f109d2b66051854e95af07441754ad587ca192c42b4ad38d221f82055c0ab0a9d2b2600081df1591182e305805c95a307440e748ad915a2286024889391262282567c88d00012b3634b869900292b2e0008ac980922234480889e958f1d4c3a8805c958b12dc32285d895871f9441b4ac185a60e841bb4abf8fba2aaa55ec73715770e5440a4ab988e2161a1b7c7d10f9a213c42b882506de177255bc00100c2224448188ac956b22b40304ab3823a028c0504ab1885e10ac38e4aaf8a7a14fc00a4aad840a1b4a555c20b0da52aa6531859f14792a9e54486db15292a96527859514c5) (ReplayFast.packedGroup 6 0x2b365ca89948e330e5440b45678ace17361f089788acf30f44018859176e013c02585cd10de21dc43a899b0c4e159c3ba88568acf25fc40185e50ace0dd41698b9f12e9159e4ca85e500ca013412d81cd039606fc4098b9f0e4e1cc44ba8567131d173661e8803176e0194031804d0096215c622837506ee173409b8bff001e1c643f045cd8b9a04cc56687e0988b0b644bc4c4388aa1ac4360843698831cdc3504c3f8e3612f2566c06700ca24f44868ae1159a1e3a61ec82b13360df442c85e5102d1c6638c825a987707744b84c3983a21a8a61bc08501061054422841e986b1bfc4b84c33932a1dd43e34bb7930e2edc4cf4c318e4e1f1a080c063127a040404880ec985f0b4c1bb4c01810e020436c86e11801307e39b8812976f307c2f2804f009618dc3208623176e25e44cb87f70fca18dc4c58629132630bc6168980974702140418873174530be2d48533010e020449e890d08e22bfc24c80e908a2005457082db0fc130b6433851b0b3e1972615c37d0e4e20c2611c0a3184530961e38c250f3d30a606b858a984f0f1c612c76b10a12f8e0418081065a0cfc4bc896f01c616ac08c4bb78096013c31b86410c462f8c612804b009e18dc320862310de2ff43fb8c1f0fca262c29986290bca1c9c3aa898f176e25e44c98af70eee1bcc37a86d910a226044b883d70b3e25fc35186a10cbe077421c81a112ea15bc064896e980b168c6024bb782ee2eda1abc35701920d62612c04b009e18dc320862310de262c5f1882d010a020c435897912fe0f5c20d4be390de021c0428be2984710e42b74c218872126260fc04f0096261c4cf86370c82187a60ec1dd0d4d306e032804d00261a5c39287e105b2096260cc4711325305e05882ee982b164c28d865c982707741754c1181c60d2c08c4c0f8b3a2e9a605c08301020cb419c8c0a981b0214041806500c62bd41f8841a981725bc071811895eb02140418af4821b043408380a0981302c44ba4ae1927a24343498ae0980f2de43e44c058342197a601c2b704453006250898097ff018c025809f813e04da5fec087010a1dd43a487c697f70adc3cf4bf9888e152a5fbc5e50d052fd639486a285f305dc17c896f17da260c4c385b117e726045f8c6e115e12fbe21c855097db16ac4c342f982ee0be44cf8bb78d361a8c36c86db176d2fae10886d297d3179c2a74be78bca153a5a8c1a116a10be617c84ab132a1c9c39887291336265c4cf8be58fee21bc41842f9932a021c04282f90e4e1cc4394899b132e267c4378be396f21f1a5efc7f710de20ba5edc7f7105d0be61be80a302ee0be44ba833905d10be618082f90d46021404086d90dc6090c4b84bd78bee153a5d2c80310a12ade28d879c913f21b428d87a4911f0214040820b0471223610881ce8437086c1fc4821888a1a82382c0870106019c031887b105e1a0c3fb87fb0ca11a7642f889682ef1a744b881dd12ea261c55b817705e30d1c4bc4177930e2adc34e897103ba07444ca817713060bc44cd8731176626042d68bae85e3074434e897103ba076c0ea8987156e05dc4c186e312ea265425585910096243417880a305f2033c0448705131616b44c08bb3088e1c9c394854b132e179443d88388e0b1ccc49d890900ee1c142208001111a223c44f80490bf2153a382c6a10a961c9c2f285e7106e1fec4c442f18d3a25c40e881dd130e2adc0bb898312ea0bc4410898a85e3265434d84ab0b22021c042808300ca018c2d689811766111c39387290a96265c2f2887b0d062f6c5d287c70af618dc17883b507561c141f683590d860caa410c9950d3a25c437181d103ba076c4c38ab702ee260c399896f065a25d434d84ab0b2224ec484807710422f6c1be83b517ae0eac4bf80a7015e25ec0d0886b00920fec1ff889f0796087444780f9117a03625edc04f009a0c2c3ec82d1106620dc1ac887d0ec520862c8869d12e207744ba8ab703a212ac410417792de261c4b884ab0b22151c2d485a71302262c0bb8978979f1a842f284390ae1225e398881482ef00ec19689751276242403b834305a225fc0d0886b01f603e4051808b06160df41fd83ff02ee0aac06c88bd1182223c44b88b7115e02e4030814f0a1e198a410c5e512de0cb45ed830b06fa0ed4410882b12fe068443583fb0cbe0f1c3148853133d2ade34e897103ba25d40e8899509562adc4cd8731179e169c4c5885d102a0df45ef4bcf97c6260c5e78bb306fa260440c85ad0bee262a5f1c5b10b5626045f0cbb313052ade2c88ab712de16c42d589811306111c5f080a30aa12f8604180810222038c4bc4ab78d3a25c40ee897503a212ac2c88995156e169c4c58be117ae028c5ed830897c312ac5efc30517b70b444bc4bd786fa0ed45eb897e956f03c437181dd12ea07540ed81d113062f3c1be83b512fe1ccc5ed893d121a028c55b830908422f7616a82d700291cce39984490d412f6e2c88bd7131616b44c08bd9888e15425ebc341034221ac1ff821d01f52f3e025890d060a0c3416b80ce974b021c04287270e522e925dbc993179a265a55bc93b121201dc05380af15951a764c981d1132a0214040869d156e2eda5e3c7290db61a8255bc6d90dea1a8439489968d3b264c0e889950956021404084390d3a1a7c5e38bcf132e25e4105823d04721bdc1968349068a)) (q (ReplayFast.packedGroup 6 0x31ae02c805b077d31a6184830502c6033a62cc3d501be0c92629c801101228a2627ca7d1006286a575caeb1897009c35b4b3f806a2cfa61ec77f07c6214261dc023004e15ba605c59317f122ae48088aa97bb10ac25e4b978046058c5a44b798046009c2b84b5790ae213c1e8888a960b0f841954acd8e62204a3c8c2b70f491836486893d17b9181616c87e08b9b16a461e4567810e021439387c70f961dcc37689950e62263a2a9c987133e07060e08997176e154c63289928aa7266c2b3898b10ba154a2b3c101100207044cb8bb710ea313a2a9c1c1132e2de45db81010382265c400899b0bca215c427887712fe2c9c2e6897a838304042f285530c0a18244c5899b10ba2b344cf89930d22040440281c10aa618244cd8605131621742d5855f0f2a14ec5db8063127a17943c0888f10ae222c2b383d712f6302c60f898f17c62ef44ba45538aa625e204ec0630096027409a4553932604042a9860713161fec4c181c10b2214ec5db8067009e18342d880e31302163c372851b08ca11dc4128b050f221f842f1869109792c163f1898f155f111c2424825921a24f4582479181c614ec31387e116ae2b8434483270266263c196834b068e0d344bd897f12ea25c41bf8c128c4f018c02582d905ba04d2306c1010aa61fec3038983038214ec5db85e512de1704238858f01d22b8430688250fc20b44557460d976e040429d81c10aa6181c2e084710b1e03a4570896f0ff6260c3ca8063121a24f42f286270c1a1f843f38aae8c1b14ec2c780e90ff60b6416d860d09720052313c06500ce12ac3f0831f063a1b5c42987908aa7260c0e08591020214ec5db804b009e17944cd862710b619d42d685af130225bc4c989790aa6201456645538dca154c4ba87ef131e2e5c4ca888f133d1fbe344861e8aa7216c0588553172a111c4ca898f0d221fba605c01108ee03b42c7488f8f02213a3f7c61f174e25d230fc2d10fd61f820e0c99312f22edc080853b0b12038c4b780e901ae161c30f899b10b607043ca804d121a24f402785e508e211dc5708981002a169410882db111e2e544ca88050fc2302c4ba8bbd12f6095c0e787ef0fd218144c7876913161cdc38f851b18331dac3ce47ef92ea260c3f780b103ce03dc01d897098172f8c3f6898f17f2260a447c32d18160d044ba897103ca223a5f1c90d127a1fac5ee87e08c3f040429d8bb70bca181c304898b1306165430f4af580c624f40768b870f27025c1bb461f90ce16242c3899f12f2264c2388c5301c626044bf8c4b12dd07063728c19130104065db80870106012c02787930202187c3128c09133d04064c38c59176e1e4c57a898f133e1fdc3f280850102243449e804f0a662f8c2c38589132630f423b845f0ade028c0488ae1002a1f840e382db05aa07040808975047230ec1774c6783ba0bba632c86f0eee316a23fc087010224f4033849f0942114423f4c59976e021c3c980830096013c311868513362bd44c785e518b21fb44ba8859183e265c440871912fd31665db80870f26020c025804f0c461a1442c899b0bca316257ac793176e021c041804b009e179457a899b0c46189434287e910b23162631c03b0441318601d8c5f8872121a62ec68b100e1f8262cc99f10f2159c4bf8b2712f5306604380810db2306424f4af598b2207457a87e30f262edc04380830096013c4cf8979130e264c60488570d12187c2998589063a1f8262ccaf518b1316e3fb884e988f146c2424af595ea316c4cb876b0f262edc0438083010201940258067009e311c39388270e9a1a143c8878f1316187c62f8c5d13021bbc2504c5d90ce317262fc86708b2260462ecc45156d316e03280670d161a243c74c47933e1e4c3f1804f0096020c0438bb71812187c4c98c470d621b0462bc81f130d311e3c987e30fee013c0258083010e2edc604861f1326243449e84550ab21f844c385870b121b0404c86b303820052604c8710d092bd64c98777133d207e29985868f27012c0278c470cea261c2d3862518b2267c5bc86750bca16442d389830b5a26042d7896f176e2bd462b898f0f26267c429806500ce265c40f874d0f1e152c2a784391811303e34481f10de21ada604c3c718a625e44bf83e110d230244bd481f8b5e25bc2d38983103e2abe6078974903f1f8c4188997078e16bc4b78af50b4e260c2c8806500c6019c1da83ab12fe25ec1f588690a96153c21c8aaf18121a2c3c74793810e021403280670fee1fe440f87910f261bb43e54c5998b21fdc4cf4c59976e3162557c7e3121a24f441886b905e607b45574c59909e267a62bc59117f1151600780130a8930263b587f70eee1e044cb84ab181231544c78c5712e230ae15b879f18560fe262bc08501021bc41058241047a0d140e88bc912e931564ca87291899302636c86e50db61b9c4c0898f12e216e45bb896f03e23022457c8af00c12bd619f833912fe25e457a897498a31ddc1eb8854988f012c027861f0c462fb44c58bb7133e31444358c46980f021c04286d9180d31464cf896f13162edc2f28c51132e16444c385a91302146c33181a1188d314e5b6897898a3267c3fb8bb710de313e5bc884e989b05dc3514c4b8a3606843314c49834221ac32f4be397c6311e4bc8b6d12fd311636c86e513262bdc4cb4b6d90e62db261ec5331571) (ReplayFast.packedGroup 6 0x33d63fc8cf50c3618645638b13106126264c4800d0012002c4654cf789521c3a137c73504dd33d63fc882f10660ee45634cf385b6085a56fcadf086e138426f882e99e31fdc5364cef94d21e045334ced99da0cf419989c099db271c19b89e099d7270c19b89dc99d30dfc4b24ce78ade10a42c54ce58c92192c0064ce38a32144c4564ce18fda032c1d9830699bf282c3988a0699bb062409b4cdb868200ec1124cd995221b8c4ed4cd7830606ca66ac75700ba334e22d86b899a30a7c15181ce841f083c36b4ccf80e61404392895d04b1333637986ce999714142808436999301a4036864c998f00dc019858a95370be44c74a8d8d4223ca545ca8b15361cc45464c4b804a312a662c51b00761222661c02500460c22660c2d50fc132fe3d687b50e391a5e29b86970fc132de0c680ee935726ac2cf85a5136526ae52085a31355325e228849898ef1a4c3674c73860e0c3416a81f6808f02040234a8b8e561cdc5454c71800600141714c598bd6298a603cc0714c531562b781650ad1310e16b85390fc130360748324980f168c4d74c05919617ac49e496d8fda003c16b896c89271b4436b84930e112dfe1718033006a0ca25bac037006a1b5a574c71d12ba1da2139c1bf04e52af60ee8af292db030c4b4c309060e09fc0fb4965865e304a4b1c9fd05b60b7448149618d1614d422a84b9086d257638e82770e49256e0d0833b07fd09ce13981f492b321f460349578fd230124a9c87f16fd254636d8c54929f1fec5ba494b90c62af200ac933002925264928950928b24844a74941923a252a49fc919129124d649a8944927b24a44a04927927224fa486c9311279240e48f89029203245448048ff921e23fa47ec92f11f923ce49588f291c3244447048cd92362332465c9271195241e3fe8ae883fb0f3c0fe4075921a01d2464c90d119100c60108030808f008402340438042010a022c0210089006603c8018807b01e401e404180f2010200cc029003100f6014803c808300a40204075920e01d2006c00d00e9002e00580748013002403a401592ca00524a8c9570029253e4a980149297253c00a4949929200524a2c969002925064ad8014927f25b400a493d92c60052481c951002924064a2801491ff24fc00a48fd92c20052479c95d002923864a08014919b252c00a48cb92b20052464c93d002901ae035801480d301a400a4037806e005201ac035002900c6018801480db01b400a403380660052024c8e1009101864798060914b23f4452489591fa2252000c8ff0001230647f88ca917b23fc46048b991fe22e244ec8ff113922ce48188c89163240446648a9920222f2030c8b300c122964588060809322a402448a39146012244ac8a50091000644a800095cf1a644038ae6980f1ff465b4c058d26310a59dc08316752f5601b8c72975321ac6024b7d806e2df25bac87d16e92e0e1da8c0c86630cc45ea4b73810a2dca5a7c7e7169d2dbe01b8c7096670b6c63b4b2d86963162574c2d316592b6e4378c06911f1ffc447446790ee2dba226c69517050aee1968ba883fb1ff459941a7806e2ba20d1c07d057501ee03d81a2834b01ec0d340b780f6069200dc01b016d02e600d80b883c700740f141e1803a078206cc02b01b100b601681fc83ff00b40ff4201805a0802017c02f08cd007e00f844c8897007c225444f803e113a28ec07f0a392b163fb8ada807f20145624019803200fa01ec0190079147e03f851e8a4301fc29040418032010205ac01b01692b4e3ff8ad2981f1fac6074bfd90de2ff25bdc02716f52e1e0198b8688f700dc23d447d806e11f2023c031008d2b564018ad48a5b021c2964531810e14c2297c0870a5d033601180cc81a3008c06840cf8046033a069c02301a50b3604282cc8597021416541b1810606c2021c0310085011601880448367020c0d94ae3806e2b8a076c03301d903be01980ee842b00d410a445d804e117206ac02301a90b3e04282ce836b020c0da4217806a085a230c02708c1117e013845e88c7009c23141f9804a07e20fbc02503ed07d601281f49917020c6454c538046325a5eec4d317b9313e6298c4e971b009c5c64cbd83ca07bc12d4cbb85b231ea65cc1a106620fea65bc3a51676107a65ac4790dad32ce3e184fd0f9532c625b86910f061c72657c7771749125e23885ad092d32b623286d2995706241bb4b3b90622cec41948ab91560182654c63b10a9329e31b8852994b12242458423089d0e762fe839d102d328e056839d05d932860a782ec914f012447988a6993f1c9c35c4c9d8e562052528c5c10b1123762f58a508c171f8c30548d791ba0182448c8910001224e2f58b9485730ae4024889311ad239647f88e496ff1f8c5bf4c9b86fa0dd264cc0a305d9325e049815701a51e4e0e381c506e90dce00782e1012e1e4c1b9880704b51aee3b588568d6b1ad43e786ba992b1f5c2c4479385c21e4a649c4690b0d32463208856991f14ec3f04c8d8bd6307a645c17d02aa06ca644c1930cc1321e1be8814990b1cdc40a4c8388e6161a640c5eb102531fe3ff871e8eaf1d643ab4c7d900a1c7a63dc20b064531e636f8bfa98ef08441954c7580b2015c3b14beb8d2a2faa04fc2d90fc20dd41bc83df013d31ce23d84f90a0e1f12638c3df15c531be30d861900b931b630a861700b9))) (q (q (ReplayFast.packedGroup 6 0x38621fac007000a000c6fe80151216241400b82b507ea02cc6714e0b86da09626fdc8731061379e0038005000624d47058de7000e00140018dfd002a216c40a838b1bf62452712c2d1000e001400187d9127224bc4a4887316da31c4325864910a2388e3c680749c430e2c40a4e11800e001400187df0fa6009c01185910b3a384270fc0050006001c1688901066e244419c890f1bd225041968939125e2524638820b01c60ca270ec20707a60ca270dc007000a000c6fe80150fbe1f4c01380230ae21794308893510b6379c4094c4b800e00140018dfd002a1f4c3ee86d90db6312a70cc90f0b56252270bc5af0b11379e0038005000637f400a87d30fba009c0128de69bd3001c0028003066637a270ac007000a000c3ef87d3004e008c2c885951c21384e25b80749c2315bc4a24e0f84aa1c7a702c007000a000c2f285f716f225126fecdfd10b2001c00280030fb224e449f892f129221d4437887705a21ddc49a891d1202381442b8641180a1c62702c003000e00144a4892f127e24e43ef884507ce0fa418e858f08f201d2625cc4b125537f649c8dfb0fb2383c6fe8e050fb21df442786491249383e0018007000a1f64428877711f931c61e883d718e12c8e1eb8b229bf300840128df89c1b14ac2504e0b919a0b6448c4e098dc6381e0ee86a29c0b01d461e83e718e1380e31d8ac49c032144429877f0efa37fe31e80749bfb0f941f48c709bf70b4448c4df98592090a6fbc9210bde232a6fac77f0efa01d26f9c6d1052a0b2a6f8c0530042009411f8243052a0b3a6f7c2b7043d37b6428864b0c920f6403a4deb804600846aa4d71804e008402a849d1ae212826f4c93f05a224526f3c7270e6e1ae44954de58a0217826f1c1111bc3060c0da4ddf836a04426eec5a71b29376e0ef86a29bb3016402b87669baf0eec1de805c96ab20c441786b302ce2d526eac56f14bd374e3f581f10d65374615b86e70f45373e1cc819b07fd147640a881307320e5c263851c9b9b200c1f083749b97262c0058009127937266dc8ac983ae2b22690c6911a41371e1cd8743102937161c582ec9b8719246e0c78b10ad36fe43c8ca69b7b06140764dbb82f62ad26dcc0a505d936de21e8aca965315b42b781671651139635586ad09c936d6005800d006536ce0e88af29b630cdc6094daf8046009c2b946158c221854303810112422c4c5164dad90f620ca6d5c0b101e936a619c89a0974f06bc1a58ba69b4f05740664da586fa0baa6d1c4ff08f536860ee8bf49b3f18e431a8d2a9b3b07741104b258106021c2a98682931b1d7c592407980f207744c64d9b835e0d2c20c468b8d161d3401280270d7136660118027124218442b94d978fca18446cac5330ad930460d785af1821182e49289870c162982691c7f91a45364e3e885868c171fec305451d8a3a364602488ee9b1f2c4c4194d5f8d12357a6c6c37f1a0d362e39388369b1302c42a84ab98b5a2ae268dc5a11a350e361c68d89177e17ec39e88129b1317f41c788169ac30b6c6b0438d871a1cfe39f88149b0f11643f486b09b0b1fa42964d83867606841fe44d389a6117a5a5c6ef1695227644e88a29b03144c28c8199079222b26bfc519099a1e726bec4591af135ee05185709af314cc2d485689aef228c4728ca499431fe46504335866a2e62159c2b30e7e1e7a6bac07f19c535ce16e82db1281353619a8b9d1a9933fe1bf8cfe9ae313e42984d6f86fa0bb221fc0ab087d35b62a182dd0fc1047e2f6811e9ad7145c396879c9ad303342b7411f823e17126b3c661098e197a6b2cd13136d358e251871c9ac30834191409382ae024c0664d1b8076122468d848a9abf1bbc5a04ca18fc61d3441b4389871232826aec1d305dd2e761c48b9c84c30e3440a826106c1356e1c281a107f535664ba8009001a002c48048dd8bee23725a5c6891695355e00680091173002c470401b9172006a28ac5fb0a29355607181169aa71fa422c85689aa30bac1c381d31595353e22a85689a9b0e1c4504d4b993215b26a4c5f7177910fe455843f1569351e05780fa815316544558ab50bea153c2a5844908822efc05488909a8b111c2434d438de62d0221fcbbf087e2242046c08d01b1350634586b29a7f071412c4d3d8872152a69dc37f197134e616d82dd124d34de071828e9a6b14ec03e82110b1e18fc695428f8b6211c42c5407d842211e4695407980f201f4112428b85160a3c10f443f887e152a2a6c4470a9934ce3cf879d055a338a698c37f03320fea697c389016702cc1764d2d869626f2695c00d001200d2389c03b0445130e38784c30e2534a601d848a9a4f1a2437686b29a4b1ce428c879c9a472b1c4184d218ee61b3a2fac5f90bea228268fc337070d34762fa851499eb146c2d0865c974f038c08a45978b2e2e9a45ec7e519e922be45788bd01b1346e211802e9a3326444af88ac98471a9c61182ee9a2f028c2b74d158a6616ac689c0e30b1134460518d0f86fe0bb2471c1971156238a686c5ab0ad1342e0e88bc89a1317a428ac5150cb914b635b86b1050207d226cc4d90a59341e15b83f89a0b038c1924387870e340e0ec82ea9a03089411181b9040112a6254836099ff0adc19783f899fb1b9c67dc2b7113d33e615688ac84df14dc22a8436848f076c1c082b1048e09ba45cc8b91145) (ReplayFast.packedGroup 6 0x30b209dc027004a24bc34486b916ee1bb4187813b0baa1f8209dc05300a20154001871502761fec40287648e2b014c02a88070ffa1d922eac7d70baa215c49c417d925e00940138b770dde247c003800500061bb434486b91232389447083f51bbe0c3c029802306fa0c2c4808e67121a1a2c49a83950716250446683cf100e31741ba837704aa1c54166817d0baa215c73488828bab014400185d519b939a60038005000638944708ddf07ea24644978025004e2ddc37686ef123e0c3c011837d0616240434486b91cce24343458935072a25041c588cd079e201c1bb837500a60954166817d10f224e20bec37d1232014400380050006106c20b817d069606cc47f85a51b35399e0028003000e0c3c011802506fa0c2c4808727002a24641fa805300aa1c2c3b289051cce2504734879f0f3a0aa428d892910fe366c735c3d71271366e1be8919061e001c00280031b36106c47f8193007603ec07c82e701ae08840fd832a9cd324643b5893907ae1fdc43988509ccf2464003800500060adc1bf889f0f3e2334494876b12720f844388ba49ccb0df448e891900a601441e383e107ce0fa41fd83c100ea068470189289cc71f5448c830f000a21444298df50efe0634730c2170655086e172891d000e001400188e1123207ec72f83c70435397e48c830f06460cac071835a84370f8448d837f04362f2272cc8771cb1397649285911232386c490859d121e0d2c6f54e5b92320c3c011802506860c221fac30f065a0cdc1fa4e25800e00140018e2511f937e670288128df724641a486fb1bf139661eb88509cab0a3472a4e5783720baa72ac28907f1389601380251c49394e3768b769ca313ac28f4e4f8e6e2eca706c43b1595188e401830f00a2015431185cb0c8e191470680749c9b18ec4274e4b861e008c01287e707560c2a6ffc63b1bfd392642f89349c8f17bc40b4e458bde153a681c3911a05390e1c882eb1c83098c1fc4e3f90ca35226f0c051004600842d58533022637842c44e3d8dea1b4244ec89d007922fe45088be9c471e2c7114e3b85361c7a706c25507c60dea059c39301651bfe01380210dfe38326d7c027004636ba71cc0270046169c299856a9c6f06e45654e059252001c00280031c0a30122cdc7fd106515362cd854c9c6b02c46334a8d9256001c002800312621cc45464ddf804e009436c8dde87370e6c39f4e33888a131c2424e31804e008429585ad094138be3f280270046182429a857091b3225446c4e2d8006001c00289450fca16d46cc4e258de22dda625c7e71895386e2998c3a9b5f36bc3e8856a9c0b001c00280030bee381429a89449c33095403a4e15804e008c2b88665187538460118021080a10040884ded90e61fdc6f64dfd900217726f4c7d7109d377e5bb892e9b03191c2ec4ce38c7a214a36fc6df1b41327e0588dc498e30f441d2837498970c3c0118025076a0c2a482c5910b32167c6cc892887eb330c48a430f800e00140018dfd002a0c3c4348ddf12810c3e6258007000a000c6fe80150fa61f7401380251c2224a41878c9f12220fd449586b70d721bf43938ab7123d0fd6003800500063844494893f05b2246c16889011bbe24745e4837f1bd20c3c6258dfd002a1f7c3e98905002e077c6c082af18e21e7428d890319c60fec1e583f51aea25145ce8c3b0b6e243a671c90b120a005c0cf819919c531c60028003000e24fc16889011c2224a470a82d91236377c48e8bc903be36046fe801518e2179434f879b1c32152c4904d81800a000c003893f05a2240416c891b1bbe24741bf8de9061e38444948c4b1bfa00544858905002e0ffc3d183f9033e360264fcddf123a0c3c0038005000624fc168890105b2246c6258dfd002a1f4c3ee8027004a0adc674879f193e24aa6f3c2990599377e0018007000a24fc7128de6861f1dac63885e51c2224a470a8003000e001449f82d912360b444808de70fb2389449c891d06fe0c3c47f8cb918920f1c70d430f8006001c0028949125e24e449f8de71c4a31c42f28e11125237f400a87d90fbe038c69b8ddf123e0c3c70fcc2d1c3718a442b4c718006001c002893f1bce386c4878e1f1c4a24e44a48e2d01c61dac6384e2d9c2224a40018007000a24fc16c891b05a224043e987df16f224846978de7189637f400a87d9120a014c0288017123a0efc41b87270f3a1e7c15782b51aea34c61e58d3098e3000c0038005127e0b6448d82d112021f4c3ef8b79124234bc70d890f1bce1f64029805118e20efc6c58e2c98e3379c3ec887318e22142716ce111252000c0038005127e0b6448d82d11202312c6fe8015120a005c48e8ddf069a238415b8d8d1a3e1e941e483cb1ae9377e70887d900a2008c0108ddf0222378442b4ddf9c22000c0038005127e0144011802107d20c746ef4e1b8fa61f7c5bc8921000e0014001893f05a2240416c891b1bce0ce405882ed06fe38944a04e1786722e62708c003000e001449f8de705b20b4402980510fa61f647088e1b106638941df4e118006001c002893f1c22243c0038005000624e44a480e30c6e385a70dcde710e224e2708ce1b1242001c0028003127e0b444808e1101622f9a715c87316f938a61fe814907f1389e4388c5a9c2f1f7c70b4e199c2a1f7c3e980270046001c0028003187615c42f286630342)) (q (ReplayFast.packedGroup 6 0xfe2441c883123137fe187805300a2008c012830906061f9c1e045259b36009c0108525093611b449245d39b360c3c01380230042001c0028003004a37fc1818901129238b44818e311252174c733852508da126a2e9cb79124224741fa8919061e174c1924e6792320f7c1ee80749c5b366c003800500062de4490813b1256246401080250dc238b4488823f041623f26ffc919061e37fc3fe893907c221bc192885110a606346fa45d39232001c002800301ae038c2e988fe9bff37fc49c4e638e6224c26ffc003000a001c49a8b79124237fc6cc89289ca7037c03a4dff90ea37fa6cdc007000a000c48e8025061e008c6cd891506060df409d892b06121f9c49a869d121a2de4490813b1256205439b8933102e17dc4948e39800e0014001892f129224e431b8875111d366e003800500062de44908d9b126638e448886f511f938e636c8007000a000c71689030de623f2716c13b11d624aa6cdc3f5000e001400186d9027624ac48e8919061e366c47081dd056e33a410f88cd03f60c8c1f089389b371e540038005000623f448c830f00a600840128d9a9bff246418783e110062e941918853054637fa700c19911592de60028003000e388c480891d16f2249471c8c3b8bca18447294b79800e000c0028e2d11fe24744948b79000a000c0038e23120224641878c3b06492de649480070006001471688ff1c46240448e8b7918770f1c48c8007000a000c49c8d3b07c223325bcc9190006001c0028e231c5a24a44a480eb0a6623fc48e81a11c0224d43f28c3b16f216a42bd85e5123e198c28d89391266397e3fb886f10a538060028003000e240448e805300a2202c1e28e01180a2e7a700c395027624ac1878007000a000c44b890d100a397c466837504aa01d470089389cbf0144001835d164e04d449c85e50c822e2a716ce2d0b562492716c0050006001c71189010a8e247402880230042046c08b8daf02fe17940da8e2d1ca72e7c49a43f5800e0014001832d07ea251471189011ca60ccc48e4e53800e001400183f5128a0cb472f8e23861e008c01287ed061105f60028e2302f9100e284807487eb0cb41878023000e0014001802507ea24a4201891d0666245418487e71ca5100e1fa89290806398a70cce011c31398e19680050006001c012830f00460c0c72fc901066e39764888c8592320c3c497893907ae31ea201ce5d121e0cb448c830f000e00140018c8512020cdc48884031c2331ec47e44039232008401284031c220c8411c4c8586fa001c00280031896321449a4e5d865a0c3c0118007000a000c012833f0672250448a8c4b1ca70c0c49a8d9986fa32162fb881687eb001c0028003190a24cc47e832d1232008401283f5123a0cf448886f5041608fa1face5b11022464196830f000e00140018c7b11c20fd46cc8938990b04ec495832d12320c3c0118007000a000c0128795125e394c72e8c7b11c20cdc6424e5d8f2a394c72dce6b1231394e1968919061e014c0108025123a0cf44888d9b841631ec6cd8238990b24546258303126a0df46424e15896e205c40a85e50e4e1764284871c9c031e1c3228856827738040038005000604ec3e687cf12320c3c49789491272385419580eb1c46389636b858510ad38560018007000a04ec4a4892f0f9a380449c8dc30fa2246410980750c9603ac42b86cd0b1d38060038005000604ec3e887cf123224bc4a4893907ce0fa403a8e2308f219246fbc6d71bbf0c842c74d9b852e0b3a6ccc7cd1c012c8e0718b2a920b038c2d78b3c90330f8442b46fb90ee1f34591413b804e001c0028003004a04ec482893510b624cc7298007000a000c09d8905126a216c499885f12821bec47083f51bbe396c480891912720f5c72e885d1252216401380251cc61ae435b87270f721e9c37c885110aa247c6cd87d7100238546fb8818920b001c00280030276009438a89330eaa349c47e488387ce0fa403a471590b224641878007000a000c4348867128224e449487f716da0f5c6ff863d0c6e2144151832306560d2c077461583621a122eac2a1042d174e0d08daa82fb0a8c10b413b82760f1c0be892f004a009c5bb8007000a000c37680151c4a23841fa891912720f5c683891c8277174c0138025125e1a2435c872716ee1bbc48f8007000a000c3768015123238944708ddf061e014c02a813b0ed61b0c6f38323065617543b287811271175606b83f51232001c0028003120a1e7c3ce82b70a1a146c4a089291cb60d2c43f890111fe00ec07c80f7032602c420d89451b3218542d38cb70d05174e4978689061e1f842e987f71271174e0138025125e1a2435c8b770dda0c3c02980550eca2b4c49c413b804e009449786890d722ddc37786ed00a6001c00280550fae04ec2ea871504b21d94392893910ae333c2e984ba8e2b24bc3448025004e2ddc37785d50fae1ae4393891f000e001400186ed002a38944708ddf1272215c4288dff10e624a467d891c8d17246418786d70656160c49245d592320c3c003807304261b5c195858308f504ee09d8027004a24bc34486b916ee1bbc3768e25061e014c003800500aa0dec1bb85d50eca096c1d283ab00e60a6c36b8e5f08f5175609d830f06f6009c012892f16ee1bbc48f8007000a000c37680150d16095449a893910ae18a46ff89291c0a) (q (ReplayFast.packedGroup 6 0x1044a280f1151a24d471788cb07ea0c3c0108025034232e41ff83c705520cac11e80d70dee03e44a4891f090614cc475866298770e440018007000a01044a280f1151a24d43f283f305ca2464497807507ea0c3c0138023004200941ad820b0dea08f415483ff07f2064c0d083c712520cac46b887b0ae237743ed87d7196e1b444178c1d8f561a0a546c3f305ca24bc03a8abb027624ac48c8007000a000c39b8731126624343b9869106b61bd45a243918006001c002813b1256246403a83f512820d2447081dd05d6001c002800300820e444a244038fca1f821c8c37d000e001400180751232250409d892b069223843718391126a1f9420189390e4e05f46fd45c790fa20c2201c13b1c0e24aa1c8c3f5000e00140018075123204ec495834911c21b8c0ee892f157a23341e786a30006001c002813b12562af4466837d061e1c9c40887370e62100c499890d06ee0dd43b98691023a095438e84a30b8e232c0988e12808304ec495807507ea24640038005000602c402089410692319c4704041816204ec49583f507220fcc17280f100ea010410c835a808324bc1fa8911016204ec495890b004e00840038005002e000c05985510892111c450890311361bdc4a4804108e203ec24e81a10b5a24a21c8c39103be0ba2475c0270046001c00280030bca17ac2b887e51269235e0038005000630ea33ac8d70799174e15881db043d17463298007000a000c70285f70fda25122e5c6750bb915361bf8915061e008c0038005000600941be838506161f9c49a452592320c3c002806f01d63982201c13b1256001c0028003157a1cc44668807121908b6075832a82fb04ec4958007000a000c3ff87f712621cc449a40758a4a0fd409d892b12320c3c0038005000608b4201893907ae0c9419185cb11c201d42a6817d0f9a200c661891b157a24020bec85110a606340be454d92320f5c09d892b000e0014001887710f2005439b85d111fa35c4013802100aa153442b86cd0f1614c424d454d8af6249203ac525123224e41eb8007000a000c20185cb061e0c94191813b1256153443b8879002a1c0c39b82130d86174442b818d00ea370c49245d18f9a37e22a6c525123224e41eb8005045a100c2e5830f0646202c02980510ba224cc379821705460a545d284170a9a0f0a2e8c919061e0f5c191813b1256014c3ca87370e06084c1668c87082d172e0038003000a0c3c292891912720f5c708454d827624ac201852512320c3c0118007000a000c01283090606388c3e787cd0fa20df44908817102a225c2f78727121a232c70a854d06460f4c1ea80748a9b23ac10b44038a4a001c0028003126a24e448c830f07ae2db4201818d0649100e48c830f07ae2db443987f7064621441518402845b249448f85cb1242174c29289190ba237ac49c80070006001447f813b1256111c36c8919061e01441eb8325064603ac54689290366153449a88730fee214420e822d02f9153609d892b061e008c0038005000600942fb8d990a9a0c0c0588900951b24641eb813b000e001400186371519174609d892b123e172c49084470ba61b6400380050006149448c830f0ba20c94071857b0b8224e4546cdbf16da1ffc546893491d70a8c71d45d19cb614922e5c3f50ba6149448c89251cd6172c2d38b791c4624641878051064a03ac2bd81b3127224641878323000a000c0038901027624ac0298051183a2db4475891a8b9714cc0028003000e388c4808919061e009c0118daf0ade17943f28935177a23341e78b2b064603ac0018005000e009c01185330ade1f9449a87cd0f9e36bc2f2813b12560c3c028881710260df4393873106ee0dd448681370b96174414d881f0e3a141c03a4b7996f2246260ec80310a6215c43b86c30e0123ae49a83c3157a105411689108ba7149472e813b1256247c292830f0046001c0028003004a174c475891518960c0c711893506fa24846cc8897125238e448648eb923e174c1fa813b12561b8429281dd11d61a8c09d892b03ba247c3708919061e001c00280030e4e30744988731126a21f44978e5b064a0c8c0fd8213043e0aa4659841d02fe01d260ec003000e001409d892b123e111c4a286e111fa247c48c80070ee61a4469086d103f6087c11082a900762f544878b798b5637aa475c13b183a24aa2e9c3f5027624ac3708525000e001400180150ba62514711890103ba368447587270e6e24d43f28b789b3710f43534b798006001c002890d126a1fe40018005000e24d448082eb06fa20c4439893891d7001c0028003027624ac37080150ba625147118e071201174e09d892b0dc214945d9813b1256001c00280030e6e24d462588eb1201149609d892b061e008c0038005000600945bc89210a4a00542e9891f1c5a245418487e71c9e24d22e9c91d000e00140018d9b0a4a37c44708939124a001c0028003002a0adc09d892b0db6009c01080550ba6126c24e850d0b5a16c43d28dd1125214c447f87290e6e1dac6c184fb121a24d41e387f910ad174e0038005000611c447e45258ba6246c48e80050006001c6ff890106fe04ec4958b7912420fd448c830f1c5a240c2928db1064a0c8c67482ed122202c41038e53121d36c648d891d000a000c0038dff12020dfc6cd813b12560fd40108025078e36c448882430552) (ReplayFast.packedGroup 6 0xc9c47083c7068e0adc6c188fe82fb21cc493413b8d221b5a03ac2d1127d014e4388bda80a311242208ac88083216442d8869124e24d44a087f7169d009e0ed81d51595008e00188c910b621a4493893512821f8c3fb8d8e802f0d241e78cba800f0f5c002c3490651000e00b8007000a000c4a480231252009c42e8934804f000c00380051292008c4948017004e21ac48e40278006001c0028949004e24cc48c893916da192c6fa8dec804f008c4948867002d008e00380050006008c00a8017000e0014001885b0e2a24d2011c919000e001400180231282009c48883491909009e10c8939000a001c00180231282005c42c89190c6e0f5c01385251bea2152013c005000e000c0118941002e216448c863718a1008e00b8007000a000c7248939002e21643fb8ca71c06220a010c3d71b7d005e48c8007000a000c00b8591004e2454010834711fe16744a289490fda386a010c027122a005c2c889190046008400380050006388c490859d121e35544a44027802e009c19685911232008c0108339121e35544924027802e164448c8027004600840038005000601042cc859d0b2a240c48789291292038c089892f08e2163433984988083000c0028007002e251402089350b2236bc2f28813002e000c0038005128a01d402089350b2204ec49589190e6e24cc02881dd12221bfc48f85a51292243c1a68b7880a3000c0038005128a005c2c88daf00a22434020893500a624e203ac919000e001400189291292168c4878b7901c60d2c6f040418b22001c00280030081014e0be813b1256202c39b893300a62bcc48d40538eea24641f08ba510ae21d431140518b2204ec4958007000a000c398893500831f9470d8948802f005c49c4025900e1a443c28e0e802f000c0038005027624ac48c8075002e243c1a38901069a23840ee834b123a2f24466892f061e014c02883e1100600944998777195e215c4378935078a0e546e68b3519ba06240208e6310290106401891907c23862012c003000e001409d892b123201d400b890f068e24041a688e103ba0d2c48e83f50dc60adc10f821b1249005e48c892f00ea0fd409d892b000e00140018041122a0d0c1a2891d11c2005c725891b0a9a08740d08929058224e40be802510e2005415b872907f224341e383698f022142160c93900ea246402089150686247410e81a11252005c725891b0a9a0fd40038005000604ec495834511c21fdc0128871002a0adc63c8c2707f1087603a8919008224541a1891d002e392c48d854d07ea001c0028003068a23841ff82b7127224cc012c0170fee010448a830f004600943f3830b07ea01d448c8343125e1ddc732805590de214200bc055000e001400180751232010448a813b12560d1447086e306862474497830f1216008c00b8025126a08741be839906161fb449082c106d2240c27585d10bfe24a445088ed07221e4449986f31c622492275c2c100060014003881312690e4609d892b1216005c290851d09de31e21b4c2c1008224541878023004a08741be830b0fda248409d8bb312550b060208915061e008c012821d06fa0c2c3f68921000600140038935027624ac3988811121a2fe41608902843b000c0028007126a01541fa80751232010448a813b12560d1447086e30686247448580170d3a24341b4821d1b9e256c40a87370e821a7c16088a1123e23b401d8d291ca2121a160c92f0d22246403a8041122a0d141a1813b1256014c393873712661dcc3798df30e8508760038005000624d403a8919008224541a1891d027624ac1a288e10d3a243449782a9056e24cc3b988150e4e08743a18902843b001c0028003126a01d448c8041122a0d0c48e813b12560d1447086e30d3a243415b8369043a0c3c02980510046009434f8d29090e13ac1c889450fda0c2c1e0880705810e4609d892b0e82015402089151216005c40b85d10c02364428f42c1925e001c002800300ea246402089150686247409d892b0d3a2434348830f0fda0b021b4c92f000e0014001893500ea24640208915068624741fa813b12560d1447086e30d3a2434348830f00a601440118025102a1c9c39b89330ee60e4415486a70e86247c223803b128a08843f681fb06160f0440387e10e3e0da4345474380ea246402089150686247449786f30f8a14342958929034217443314391827624ac3718007000a000c66d821f120607ec5b24055800e001400180751232010448a813b12560d0c48e8055126a1d0c1cb881480ab001c0028003123201d40208915068a23841a1891d05620fd409d892b125e392c48d854d048e256c1fc890d12520f1c3fc89390f0221c44284041872201540018007000a01044a280f1151a24d43f2892f061e1a443fc82c18fc214cc49240558006001c002839111d60df41bf88cd0006001400380f10082251454689350ffa1f9471783f305ca2464497807502760c3c029805100aa0d6c10588d7125206841608763106222241f08b35065624c60c2813685832464497820b07ea0c3c0298021000a009437a823d05520b041fe825b1759235e3f2813b00a6015446b8837106621ec3b148eb827624ac4988003000e0014020894501e20e4454689350fca0fcc1728075004630ec00a835b178e23ac49488d71bba2492475c919125e082c0018007000a))))) (q (q (q (ReplayFast.packedGroup 6 0xa84392885709ae0af632084ba806314ac379897908e216b424b8031057a24ac4978461171a138449989390ff218e433f817f0b1924e63bc86350a1524ce3bd86d5052a1f12497c9790de611c42d6852b092e24ac15e853315fe17340c686350ff21dec2268d43127e1f3c048856c857b00c44bc86f308e216b429584971256137c5bd861315fe173402e818d0cd218d43fc82bd16cd00c64bc86f308e216b429584971256127c3448d5f16be1b4c3bd87f90c72163407080e700860814018492b802614f42178c770b0e1b4c3bd882c925320843fe86170a4212f41d6883090431ff4419882f075e12f23a0c6f504121b4228ac7411041052628a865d0cbe143c0a488ac924b1fdc4398b4312421fe432583db10a5248643987f70f1a0f6442847f992f2002c004800d127d144642d879d05661e7c6b5851119f112c6551885f14750c3616b82d50ff21a4438e871f0c4612c41fa806500050c0e18687d30605247e06487ed060d246e368891b0d9d247637987731a421b4448dc46b042200da48cc5351bca2e2a48ac96f0016003400488fe8bf3067c2fc865e92231f7c1918327031603ba487c1630199242e5358a1914c628bc4368cfe91db214c65b832a91d7013402583d707c20efa46bc55310d20cfc0d08d3b07f625d41be8b62917b2b6c5d0488392a2265a001c0031bad20b60018d9e8f77000c6da475f800626323abc00311791d460018b548e87000c594407d800601f238ac0031a551bfe0018d348d3f000c66a406b800601aa345c003199101a600180688067000c019467180062dfa036c00300d900d600180348ca3000c6634037800600da311c00316e917460018b3a8a9b000c637452580061d5a290c00318d914760018c6889df000c5c444bd80062d22224c003163d0f1600189528723000c58942f58006253a160c00315d90176001805c8467000c563421b8ed61c320b0c7d90fbe17845db85e28047000c3ee8035006e0584001821b00460b0411987d90fbe1f4c46483c510660bd424a8571172e058c563839085eb1f4c3ec82c1078a20cc10d802304661c9c3ef88c9097a112449e85b509d615c40b182f489d7138422f44bd8fbe1f4c3ad8b9708be15c2224c00312061b643ee8035006e0054380886708910f1600186d90436008c11987270fba00d4019803710b21ed400a83c50cda24f44a48afb12061c04224c51b18321b5a10dc003004623cc16082330fbe1f4c46485690872086c5a48ac7002a2f1c486421b800608cc3ef87d3058215a4270802308be10e42b688f30e4e1f6401b803102c620cc10d849f0db21a8210dc003046601b43dd85310ce20f12011c00300da08cc3a6875f097a23244c682c10fb21f7c3e98033006e0f1410d802315f611642d985711992055c2f0421b800601b4119874d0ebe12f4464898d05821f643ef87d300d2331c2b6815702c617844198cc910e21942011c003058208cc3ef87d30fba00d401b80230ae21aa40b0402380060b04119875f0eaa00540118591078a01b43a684bd119226343ec87df0fa601a40ab80c702c61784419866d127a16fc327821b10e62502011c85900450f1600180330fbe00dc2c7894887230a0c3ef87d30ec631d422b85690ae216dc17ac2f501990b060018033006e0b044818afb12910b0600182331192209c3ec882d17120054308893d0bca252400187df006600dc2c78629185908ce00187df006600dc119801505821794308893d1292163c57d8629185a240a160c7d90fa620dc41782c1128221641198015078a16441c889490fa6377410d893c87eb09d4705427b84f60b3a1f8c0030fba00d401b86d902c10f163ef87d30ada0e461be80a305ea240419982ec8583000c1da840708260e945bf42338fa608cc5ef89268467000c3ec88c90bca08cc49e8b1f12821f7c01980371292163c6638b1d0c52164462488fe84671f643e9861110f620ba10dc0030fbe00cc01b858f163a2bec31488ff16a2240a0bec84d0b1d01060be804082c31b4c47e40418582000c0b0821b0fce0ed403588c9072208cc3ec8831008209f427182cd00ba1d8c0b281f1061908ce00185e50fce00dc035803111920c14183827902ca0b346368c6f00ba08cc0f8893d128a2dec26d88f30936302c48143918fce0ed441987f7124d058600187e7076a01a401a803300d60f140b088330fb22c0c1c84161800600d401982c102c20b44193416180060ed4160841f0fce23240b08d23078a086c034806b072220c44c684e30ec60a04182830d0fbe0fc40848cc712910fc60d98611019d05861e283b502c20b0420f43918fee0e420b0c7e7076a102c0b0815d10661f6418343c5876a0b0420b43918ffa0fc2187c1610365086e10d82c1868624fa10dc0030fce232443e83b500d200d4019806b05820b24163830f10621ff43ec821b065624fa187c0030fce2d243aa81f718e60c140b287d910650b06001887d0fce0ed44ac8417083e086c59d8b490fb208760ae830684372f9441887d9064e0fc203ac4ed1b750106493800300ea1d3447988c9158e0ef43a887530e921f9c01b803100da01042f2861b18da05944a28461127a14c4183830b0b2a07dc11a854b0936111c4814041800601d43a4801511922b1c1de87f90fce0104419817d10e2250449e893f000600d40198b0f0656) (ReplayFast.packedGroup 6 0x90419186f5078e0f841eb899712f625fc43381a101ea356c1fd80a313360df43f3830698a30cb41a0833f067225c44bf897507ae0b4463d4c4d83f6312e6248c21869e267c5b28997010e02046104c4988e2261a610c6d70f0226544a88c21178d30ee21c84a0986b1b6c5fa4b658eee2d92619c08501060d241e7841497071ff440d8b82984f099c13683fe984b133c26486629833054445044ab897211dc2558586981714d44c44809869e30043028809133530063fe860497e7068419f8daa97e31cc444b86a306fa074418248098c02262c032806300ce201c404899513122f6e2f58acc8a87150c2a088c89783018c0258bc1001e095c09a4bc180ca0134464813304b12dd6218847c8c03267c3008983130e169c5ba46c780ce013c29a85390a6e12ec57388c88c031b1c4cf43998732180440b45ff8bfe110c2a54ba181060204025811b0232024406946c797421b1a5ddc6f112e12eae1928cf306512e864c385af16eb021c04189870aa618dc33f4b5d8d621ae411a870696930f5c4294afb869231ea40cc43916b91b1e40c86c7131d20e639b8b628d8f261c5d586c70aa6261c04380830cfe16b44c0899f1072266c43a8e4f132d20664b7806300ca019c3638987175620644c48afb133d02761a7809d0bb92bee36389870a762eac2a9883913360d3c43c880112fe177456c89750fd602763f082d30139206642c8839133617bc4bc8993133e21d443c899712fe2e54593899512f61ffc3c0881895c307441104ad9872a385a555c3851029220e27684f50f3920e63638871133d20d63788aaa8e0b30941fc46c795f6267a117c1110dae1b3c117870887df20e43e68834869f2b644c18b75131e1b1c4c08447009e2d241f78c01069e266c2a987cf0e0a265c350872717be267a382cad913062dd44c786c71302264c3488bc513291b1e1f78993009e2dd456c8b49010e020425086bd09310fbe1f789930d222dd44c78177009e2b645a48983069e266c04380850102220c5f889810e0a1a8c36c86db0936265c363887b0f911c164c98691132a0d3c4cd8b750aa6263c3e787270e521c144cb488393261a445ba898f02ee2b644c185ad17e50fbe5ba89930d222a6c4c78083010201940318067110625bc5708bdb022225e41a6834712e235641f78c1295c3264c570808301020cb45e081109107264c348804f16ea2b645a4898f010e020407885bd0b8211c424d86f311052e2618480910a392dfe2f38988963f099c1fc47998e4e1e6441b837d07f12b663e787db16ea154c5bf856d009e2b6458f8993130e2b840488afe96ff013c5ba8ad9163e2b6e2d4898695b31f3c5ba85530fb615c44c7856917760be23b3c60902011a3e043808108b2126a23fc51b13010d3e2a9808701062dfc1a7867f131611fc2ca868f130e260c2e6899288ff0d3c5bf880b0fb61f3c0278ad9130615a45c4898f163e11fc36d8993132e1d9c5d0447f809e1f6c1a787cf15b2260c2b48b7f17122c7c4c7842f08722b6c032806300ce1a9c35087370e62265c4ca86910d32232404880c30b12356423f81dd18692e263ed87cf0ad210bc03386891aa611f462b4ad996fe020c043834f0cfe262c2fb8ad915b72dfc1a787db0106021c33f898b0f9e15b44c185f715b62e225edcbc115c2264a5e0c0dd130d0d3e5ba834f17771a444c94bb98e6e265a1a7c80b069e263c4ca817717271cc4351434f931e021c0428081009a013c36c86db0dc21b8c4cb8981132625c4348869517261d9c5b987c50d921b1c120823d093607e45a4834f0b66221a5bfcb7f133d2eb63ee834906491a3e4c087db0f9e013c2cc85a5130625bc2b4856d017a10bc58f868f11912e86043808501021b643e2849f0d8e264a3b3c04d009e1a44344876697271a443448bcc96ff2b6c5bf8b8993261a443448995159a263a5bfc98700ca018c03386410c6e26242f5898a96f317bc5ca4b758d12264a5b1c5ef10252d56061857096a317dc5ca4b49885e118259dc087010a1c9c3988c3296531dd44ca4b25814603ea58fc42f08bd2c4e042808317712b6e4cf885915b6265c4338afb13152b6e4c9808510b2021c3bb87c70e4e013c34986891626266c5fe8bcd0de6117c4c0898f0aa62b6c3ed87cf163e15a45f04b1f989a263a589c859010e0214026804f1016267c4c986910d121d9c42d8bc1132d2bee4c3863716492bb620e83d107850fbe02686950d120b940fc869100ca096c2a9898f0fba1f543e7837d010a0204031804f15da266c41988370e4e1d8c43e886f0f6a25fc1bf8e0912f625c41ba823d04160fba576c7dd0faa0df41ca838b12fe25ec5dd837495971cac4ca4ac9810a0204105834d04812b1e16c88070d2e1f8429c88c8951b0d0407bc03b01ed26360eb8aca92b31fb4064856c92a7081411e494f85a60b444fd838513f124f61d582d306e90da63ff836892731ca438644d39562134a2eac3270baa0c92499c80704ae1c8a25bc309060a058c25b45d78fd60b543478309060a1acc35b816309c212de141805c85bf0b7c170893e84ab175c2ec85dd096e04c43fc825506ea0a9463e45d79266095449c85d7096e0ddc0c787f892731c742f0850902621fe2499c3790bae1c8a497c7dd0faa0dd41bd815919b924ae3948b9289af150c321812f0bb9125e3ff80730536)) (q (ReplayFast.packedGroup 6 0x1686300898b10ba388440a897b06fa0e544bf8877162510b64cf869b010e02143e4877516e50dce6408988857325ec1be8b1282f71fdc4398b4e805b03c4016898102f60ae44ba83730dee1bcc2d086c713361da44cb834f0dae10b42fe4769805a31244c045fd8c020d3c04380810dae12642de85fd12a11b1e300898b005a26041b986f3132e219c0bd89830d2f17dc60f45fd933e01943f381f90bfa0d6410a800f038e06f428e45fd84220b4456985fb8a7e14f446444618bee152a216c997133e1a6c1a78065009e10e42308b8d178e004c2168995042a1ffc57487e71835168636186c118410dce0bd802d1302267c078869b010e02042d087770f02265c1b989948573267c15c878102f6260c016898101e21a6c19c85a10dee38d44b845a18c020d3c0438081009e1b3c5a0846b0b7a118425042b9805a26044cf869b010e02044ca82b912e21bdc5e6899706e71b6c39486a112a230ea15cc02d13021b8c1b9417b805a26042a9806500c6019c15c899512f2312c108820b12e21b8c0bd8d5906e707744cf8087010a368435189970e4e1ddc37987c482f7267c34d834f00c6012c16887ed02f6232429c896d1886030c18c8803100204e4050417b8a6e11440bd42b9857218044c587e513362174016898118920dcc3f2899b133e1e043ff869b069e01940268067009e1b3c666813b0dee265c57487690e6e12ec38f8bc11a7e071410a881506fa2cd21b9c087010211ac56d8c9686df17ac2e142b9933e1e043ff802d1302154c078834f00ca012c15c8011002614dc228846b0d2e15c4367813b019a1bdc16882148573267c3c087ff005a26041a78067009e0ae456985350a7212ec4648725038a312a15cc82512f105ee2b48a9b0ae100b6300898b005a265c28d86e1133e219c15c87f706de25fc439817b0f3a1dac5da417b933e21cc394817b13290dbe4cf82b90fee18044c5802d132e219c28d85a10aa60d3c032806300ce068419f86630cc218a41b987270e5226543c0871f10ae0f1c1fd88d706fa25ec41b8ac306de2dfc4c1437392f218044c5802d132e219c28d81a10b421b8419f86610c52267c15c87f70f3a1dac42b83c70f4a0abc3c889710cc61a6c1a7804d009e082c1f086d712f6119446b8e3306e61d8a15cc601131600b44cb88670a361b842d0899f00ca018c033899b0e6e0ae44bf888b03421e7433186610ed617ac314898909e3200442742b98bf626541f9869b090200b427887090432265c4cd87370c02262c433851b0dc22f1c3ce84450ede0ae43d245fb8d36120401684f10e1203c44cf89790f021ffc1a7806304160f5c00386d715f6215c04c858501dd0ae6300898b10ce01dc4848c35159a098c2fe82b889e318044c585a10dc200b44cb88670a360d3c4cd87370f3a1dac3678465091200ec2558970805b267c1a78777005a25c437a84ab968a25e2016c6e1095621644cf887712fe0cfc300898b034221bc4cd87770b4200b401d85d301f203ec110808b03ba25d427889830fda17ec5938acd12f62654169868b8d8e2b4a2fdc601131601dc48485fb0bfa13ce44a88bb017113c6300898b0b4213b62fb8bf88957267c3bb86e1090200b434d834f010e0214032804f0f921f1c37a872712e20d0401d84ab0dae13b410a8013038e117c1108be10907267c300806300ce120c29985350c9a37a2276c085010e267c3bb87c90dea25c43e387270dc2180410886a30d422ecc0ee8439130625d416884830a6614d429c85370d1637a2255c03b0dc218044c585a108ca25e424387270dc210e42238983130e14cc23b88250d46120e2a9899f03ba25d43f6856915a605da016c02d12f10dce3d2899f0ffe1c2c300898b00ee24240d082b50cc2198c314888310ae1dc41e388fb18320fea0fcc99f10e605ee2788368805b154c4cf806500c6019c628802d02f625fc1b982d105b235640fc897a86e700b4033806500c605ec4bf81fb133e0f5c19183431ab2077410c8c51189a2604370855301e207e44bd837308260e94657899b17721a8a1b9c99f10060f5c195869b0aa60d3c0328063009a012c033804f162637341bb837310ee04dc07787090c8214ec2ec86d10c0a12ac61f41f983ba267c55e82eb1c6a266c1be89830fca21cc3fb883282f731344c0802d007608644cf8c510c02262c2d081fb0aa603c41f981a110d603e406b817b06560c9c1e383e106b60fec1fe897b06fa0e1415b899b132e1f9c3fb886f106505ee032806300ce0b4416c8d5919d225ea016c99f18a207ec34d8601131624ec042808100ca018c026890900ce25c40bd82d1104a0b6416d8d59084225ec0fc8239069225fc435837f1b72395c72a8bd3005905ee4b881fb133e05ec4bf81a387ae2e020bdc06700ca018c4b88c571ab2267c6288c4d13021b84300898b0b4207ec49d8077121206844358c690656035c07a80f9066202c44c18809051a07fc46788d31162234446a88db090605ec1e6806106fe2f2427a84f309da0ffc5e58485034635fc45044838dc218044c58077121219846b384831146077c3534809933e31a4300898b034203c40328063009a012c69d83fb12f60df41ca880306ee0dcc4cd813701de1f9429d880898d318044c583c707c234ec4bd4c57933e3144300898b189a26042d081fb010a0204587834501ae) (ReplayFast.packedGroup 6 0x7e438f81bf04b20f442fd8c5d06da0b4c20a823504e507e61a7802d131e1ae40428083009a012c3c0870716ba07c40f381f90bf6210c20a83c30c0a25e21a9c553005a263c3f1899f06a31fdc58041c18c02262c433851b0aa61b64016898f012a1e743d2899b0ed61f8c0e0899f0fee05ec4398851106608be4758978838300b44c7897f056e25c4378899282c3021c04085b109410276016898f010a02043788b84812b02544c18601175d02564c98161005a263c4cf80950022115429b8c0f130e00b44c787e9009607042b485710b56033204ac161045e267c4c0802d131e1bc4405860113160d3c42e80950d9e1ddc04e86e5132d02560b0822f133e0dcc36684650aa60d4c4648351130200b44c786f10fd2202c300898b069e0134027859f073e265c28d86e5090a10e435885710eca0254569439f8c02262c42e802d131e0d3c04380850f9221dc4bf85a110262aac4ba85eb189e2f8a1b9c981005a263c37887e9101618044c5834f009a013c36886d30f021ddc23289970eca146c35884390b3e1b942424353805a263c37880850102079c4a94351805a263c378834f00ce14e429988c908f62ab2117c161005a263c378822e85f3200c3f0422f98921a3a0b0c161132505de1348265043d0586016898f0fd2202c1a7804d009e25e417c8177045e209416d862705a211540b081f50a5a12e435c86ed0ec90be6300898b10ba1b1c409422f869e1f840bb8801133d05de300898b10ba0194031806706e50276016898f0fd218044c5804d009e1dac3c087770eca265c5a5847f0f3900f60e38214805b00b44b7899f0d360d3c0418081009600f404e886f12f2264c4c380e302ee1f7c41282d105ba34dc23b8b1d0b1e034c420822e82ef00b44b78979130e038c4cf803d013a21cc4bf886f132e05dc032806300ce0be41968347069a35644b881dd056e2f2410f897b03f62c1217cc02d12de25e44c380e3132600f44cf809d10de1fdc34d834f0106020408c8111064a0c9c17c85b11086082c178870910461b3c2ba8ad285e30d3c032804d064a0c9c42183e11a7e1c7a15cc8d9073d027601e802d12de18041788795111602741a58978813b00f430082f10f2a222c016896f013a25e45918986813b019c0328063013a356401e82f113361cdc42c8e2112f5027601e860105e21e54445899b0e6e2164016896f133e262c032806300ce0d4460f8815057217942f586c706fa1f4c3ec8989186e0272178c763132e266c382803d005a25bc1b3834f133e10b439889950ffe0d4c65f87ad0f6a1a6c300898b0ee20bc42f285f70d8e1da44c184d30fda16dc2b642f1807a21644cf887712fe10b43988995069e1ffc1a9802d12de0d9c3b887ad0f6a1c7c34d804d102e2c9c1be897b04ae07dc17883028ee300b44b786011316028c0648bd713051c164cd89970e0a0d4a3b4c601131617942fb86c7130603243f685708ec700f44cb899b06a6267c43b897f00ca018c0338d5906660e5417581dd12e21c1637a89928d17095c38f442d933e00f443b897f10b200b44b78979157625d4168868a86a7267c01e887712fe216434d842d12f2264c4c38bcd1a421ffc23b8abb104a0d4c4ba442d933e021c04287270e622ca43e24177805a25bc36c86e3132625c45648978807b267c01e86d90db622f4216403d805a25bc300898b010a020c01e899b0ed221740bb870506a2321c20f4705805a25bc300898b10ba1da440a8979129e1a2e1a382b886cf18044c585910b2a154c4c1898701921fb46ca4353902618044c5834f0bee1b1c4c187ed0fc10aee29d8b08857300b44b7860113162054409837d0bee247c4c141778c02262c4cd885d0ed2019403180671ab205dc55d897e82ef267c033806500c6356415d86011316266c42e802d12de07e41aa817712e107e60428083009a012c576841e82ef1da44cf8abd0572205201ec03d130207e41a9897102ee25e4016896f133e0d2c5d1417780ce01940318d5902ee265c4cf8da1132a25fc674897912f60f841b4899286a700b44b78353069a25e21a9c1f902ee25e41a9899f17461fdc34d8553069e0134025804f0fca20bc419876311d60efc16c8ac704060c8a1a9c02d12de0d9c5d041f982ee265c4cf87f70aa61f9c0bd882f106625fc393837d03f225c4016896f06a60214040868b0602090c37b89928d17020c016896f06a6020408d83678b62261a0fcc6011316219c4cf833d056e1c1201ec601131605dc4cb8867133e1fdc2a9851b007a20bc39381f912e2381c4ba817b0f2225fa0fcc99f0fee1a6c2a9803d009a05dc027882f0ec61c9c300898b132e146c4338771130620243ce876b1326267c3fb855310660134025836903f20efc1b3868a90131dc44c1802d12de020c040835301922fb408d4771933e1fdc2a9803d105e120e3938bb2807b18044c5859f02ee265c28d802d00ee0194031890900ce1f943f389831ab2111c2458bb30e762bc40ee803d113617d42a54177933e021c042806500c6019c4c98af70eee1bd43e389710e4e05dc3f38e071ab105de4c9899f15ee1bcc4c08085010e1ddc3e387270dea25c45fe85530d422ecc3518439130605dc2b487df090510b621689968ed3267c39b8b3b132d1b1e300898b00ca018c03385f70bd6302c4c1402d805a264a2fec5eb1751))) (q (q (ReplayFast.packedGroup 6 0x13402585430202027c650825a845f1804040806700ca018c0278d59012a25e4043899b07e601dc4c0802d131e0d3c35986b706a6114c5e48553104a25ec3fe82eb06fa20cc4448b350fc22ffc0b0c1c1130d02564bc802d131e01dc4c0834f03a21adc2298825010e09cc4cd4087812a1c9c04389830c02262c2fb806700ca018c0278d59173e020204ec3a50b3502064bf808112e225e404e89928103019c0328063009e3564300898b066e08bc040899b012a1c9c04389830b2a0af4300898b012a1c9c04389830bee00b44c781611a7a1ad20b0c0950e4e021c4c18077130200b44c781d10d5e0bcc4b78161130d0bce033806500c6013c60b8d58857b18044c580950e4e021c4c185f70b2a00b44c7834f1a7a1ac2043c077130200b44c7834f1b0d0206117806700ca018c0278d59066e25fc03b8981005a263c1a787e3133e21cc3fb808108b21d9c35b8833010707446d2408180ce0194031804f1ab20cdc4cf87f710e600b44c787e31306154c419837d05da0cd4051896f130e013c03b8981010e020c04085b11742127c08984010b0a214a117c077130200b4178898e809f00b44c7807713020bc44c3802d131e1fac03b8981069e013c15e84530c1a1f8402782bd087200b44c787eb045e260c17986011316019403180670a760d9a15ec077130200b44c7834f010e02041df422f8aa601dc4c0802d1afa263a027c02d131e0d3c3f582bd12fe013c35981ed00ee26043588453119225e415e897f01d22d1c4cf404f809a013c1a9822f0eca1fdc5c142bd857a25e21dfc4a1093615d42348be286cf2f0c4c442bd857a0bce300898b0b460d9c4b742bd805a263c3f58077130218044c5834f10d60af422c82f31336025439386b10d721bf437c81ed12e2265c15b842d132a2b1c4bd8385164e256c3b4896e85e700b44c787eb00ee260422c87671af2261a15ec2bd1336025439389830c02262c2fb82d1005a263c3f5834f130e0bcc35884390c0211844c542f3812a1c9c300898b10d601dc4c0802d131e0d3c033804f0df2265c2168995164e25ec62e85fb0a7614f425d8932857b00b44c7807713020af4178c6ef13250b86168830706460df41e383f8857b0b44016898f0fd609ce4c3807713020d3c4cf89930fee11c43f08beb0bf507063fd8c8e810b1fac00781ed0a3901de03b8353005a263c0438085133e264c37683c280ef267c15e8077132a264c3ff81c1090200b44c7834f00ca0134033804f0f020efc38e871f08ba12ec3f4853505c22b4a03bc2bd132e00b44c7842d13361f8c3fb80770aa620da03bc9970dca0bc4396872f0c02262c2cf802d131e09cc4bf851b038210e41a7837d132601dc4b886f112f2082c656848480ef18044c5886d127601dc48482b71ba20cf41ff876f0eda06645e842f1932618044c5899704e625fc436851b005a263c17982f108fd0bce4cb842d13361fdc15e802d131e1f8c2a988370c02262c28d8273130e00b44c787e30c02262c4bf886d069e14cc17986b305e31e445dd42bd8c02262c4cb851b038210e4016898f069e1aa42cf86e5057a1dac178447f8382013c240845d08521b94300898b04e625fc436851b0f3a1dac63b8992885b1cac04a42e1839623241708258877f10ac009834f00ca01345588721100e09621aac5330fc109ce139899b133e00b44c787e30c02262c2cf81c108720d3c622855306a20d4c35482bd132e1dac28d82f1890a11943678992857b18044c5872706a6265c28d88670f3909ce04a899f04e6265c43b8567132509ce0e080950e4e1cac4ca87ff069e019c02789791326261c1eb878110ae1c7455882bc83830704016898f077e1f8c4cd80950e4e18044c587e9130617dc033806500c61fac6ac8087010a2e7c4bf8273132e1f2c43b899e84e70efc016898f0fc6266c033806500c61fac6ac8601131621743f489830bee070404a87270d6a2e7c4bf8bbd12f61f4c3e887cd130e12043958c2d132a18a44cf83d110a60bc41ba835504e50bc604a872706fa104c70b896f12f2038c17843bf838200b44c7860113160d3c026804f0d621c9c1a9822f132e1d9443386e5132610b460783bf12e110b64c9834f005a263c0e086b106a6265c37286011316219c28d87270d6e1e743b586d1037a12ac296433b80760cec11243c38eee1f120e0c1c1130d0efe300898b0a361e743c8876b12fe267c0bd88730fee2edc427422f805a263c393874d045d0e7e16c83e1064507060e08997005a2e6a1b9c2d101c60d1c193436d81c60d2c5d54353805a263c3938755045f02544cd41c18382267a0fcc7e3105d07060e081f906a61c9c2a9802d131e0d3c026804b06da1f8c41b86b905e61f7c29d85fb17fe07b40df83bf045e0dea179c02d131e1f8c1a7804d00961f8417983bf180225e21b6c6011316146c2cf81c103f225fc43387950aa600b44c7899b11161cac4ca836d185a19842fb86c70342260c4b787e91a190db6314888f13250d4e4cf87f70ffe2b2c4cd41f983821c9c1a9899b0e5626540fc87ff133d07e60e0872706a6266c39589950c02262c4338481005a263c032806300ce07e43f487eb130635642fb8c15177a18a44bd899f07a2215c3c0899286ab18040428083186610541aa8af514a107e61a98795005a263c1a780850106019402686b9133e) (ReplayFast.packedGroup 6 0xf3c0648a2f0ec60cf44e547b7865a06f410188b513960cf451747ab8616279a295c7db0a4e19ac3db87ab08f637a43678a9888bf21ec30887e50ae615b434385370a56117a4bcc26d163d25d61348e4092e7111c62349718a5616b42c5849f01ba010a25bc7db157100b601684b6925300b44944821805a20822ebc02d0bad25be0168e2a800700b4001482d805a20b23ddc02d0f751d7e016875e8eaf00b43ab4751805a1d423a1c02d0e8501f6016807c8dff00b437f469f805a1a7a005c02d001500260168008801b00b40064957805a33922a6c02d0a991496016852492a700b45b74521805a14824a8c02d172d13be01684ee897b00b425e46e9805a1ba2224c02d08910f1601683c4928700b45be4391805a0e4217ac02d05e9069e01681a6858300b41604043805a010a022c02d008924f60168ae280bb00b402e4233805a08ca49dc2eb05de1a9c0a684cd114524ce23786d4923b00b40258009001a002c01b86d4922714cc2d5856e8ec71fb43ef85370a720c240f2803288c71f5c3ea8a970ec629b2020c3b5060e024407780410b0e10dc2b1846300b2033a484c02d0472203402248fb82b204da475c34d1a09238e43a8ca6900b201438e48dd90a217ec19544e1805a07c43f58dd30d6e138425b44db8d021a1426d852e85070a0c140830291b717dc56642bd870a2aac72387270e5627344ea8691057a018a46cc9db1002391c4e648d7824e028246ac02d10a2213c5a1818f07ce355a468c02d04661c7a3d4c7a9183922e6016800d1171180601683270da6180436848c983e21472363c53b0bc60aec2ec815b0d8d22f604880ec853f200c1f18375053e215a444c18f1955219665288e30cc11c8e36c86e30dd61b9c5478a4b153e2a5c34487771681183e016860f0c26017212cc7230e3a0a7c12c4863805a002c004800d1199218601684591aa61ac435b8c5509c60a0402e482589fe10c425d480d8dee2bf2404c0e90655201e0f38cd08f9701bc039847b002203ba3dac78d10ad02a605487d30f9a1f3c4ee89e713ee082c1958dc301d635643c68e248d8f061436347a582ba06c23cbc18f0f2d1e662cc86e1155d02a605489f68f2f061c58d477188da161a3b3c21100d91c561c28e46815302a438a864913cd02a64f787670f9a02a44f0887307b60f64427878b1ab102a6054871593ba174e1f483e71ab102a63b387e313da31944f987e513ca0f1c3e687cf00e61e2c62d882310e227ac3cb80a913e21c7438f82bd09fe27a436786d70bce07142a5844713c61bdc3b8821481531f944f287e313da1b6c38a84e707e625cc48989430f9e30d45e2872913c611bc36786d70dee07ec67689c1056e174c63c81d507fa1dbc0cc80a88ee31f443e687cf0e3a13fc36b83210b1e279a3b3c7150fa227d43b389f313ba0f841f483d707ce277c6ac89e115562c9c39b872b0bca27b44f8803f0fd227a42f789e4872f0e5c15a83f88ed3145c22284848ecf1d9c3b483e913b91da63b887691ab11e5e4f587d10b22168c4f3859f0b12268c2c389e301c211b46ac477187ce27723b4c7d10f9e27744f789e70ec711e46fb47158f9a21644fb876313ea217c42d885d13c227cc4f5871507b60f646ac863b0efa213a3b1c9f710b21e5c62d87710ec61da23cbc76913ee27740c783d707ce27846ac886b0c7627aa3b4c9f710b21f34428876913d6219c3b8c76713e51da642c87cd13ee329c4f3476390d21d8c4f0471593ee21643e688530e2a21423b3c77713dd1d8e4fb83d713b91d063e9818d031e0c9239ac1991ae91c860c787cf0da21b3c282804c8e2b142431e877f1ab11c16350880d0a951be60c583ea8dbb1f443e685e30bb2056c09a46c7812e04d235ac02d10a6180442746af805a00243dd469991ba294c2f78a708a6313dc26885308d1f081c191462187ce1882313c37f144d18863c488508c3b19242368d928c1b00b4005800d001224d2302c7270e3a2a2a300c18b15c517ee151804a8b4303ac2c4404b805a012a2cdc7310e6e29a43ba8a6a8b2700b43258ce5001600243fc803500660caa2b3c7351bb5154e16e8c0c8a87187402c862089a71e5c3cc438d8dba2ada013c8610719007600e80268957218c5fd4051803a0142250c8651ab511fe29b8ce688c324b468c432f865e340a22ec8691ba110b62c98d1c87eb142466743c38dd6336a1dfc53712ad0e96348891c86cf1dec3a0407f900631c203ac07f00e9083e34a820e86a71fb4621434f900630f2179c7fd12790bc634c8932857b201465842738f0204ea137c3491c3908be3f48b4a8397169c6cb417385b23732046c17301190586346826e82030a6c69f409f89fe2dd204ac1cb07e9021e04b8dbc810300b40058009001a23f203bc02d00160024006894080cf2da403140658f021c7a031c02d001200340058622809f0d344e5404d805a2cfa025c00b0e290066197848100320892016c06700c60194300898b005a263c0278d590102012c3f187e91336260c43285f70e31012e03b8981005a263c178808100ce0194031804f1ab20ccc033806500c6013c6ac809505d625e4040806700ca018c0278d5906fe25ec16c808713361ff41be822f069e012c02681bf02c2027a026c9790102019c0328063009e35641bf897b05b20d3c043899b0ffa1f841be802d131e)) (q (ReplayFast.packedGroup 6 0x4a60f681e7037a1aac53386d10da6280453781a707d22ccc191818d01be25bc1ad409d8a6602740a9874d14ce14cc04e81530ec2016c29c853712921f7c3ed8129039e08445004129838a04a412e41538fae1f443ed88370ab21ae2094c07319a21b5c36880f38dde11ea04ec53300b6286404e89e70a7214dc4a487df0fae1f443ed815300ae0ee451780f314d604a43a68829049e299c12b81cf04ba0a7453787d70f1a214212bc333040a36344e5424f878e29bc500885110a63344284825d111a1e3a094c5330fb61f4402d815302ce03cc53585b500ae14e429b89490fbe1ae4359843908b228f409481cf14de014c5318aa90a3612142328a6704e61b5c3c6825c81e71d5407941538a6614e429b89490fbe1f443ed875f0ae61ae4359827508b2073c0798129940208441018706813b02741dd83bd0ae502763ef87d70fa20c2c174855b0ebe20da02dc05b0a661f4442c812914d6219c434885b14c628bc5368611013904a62998a6f10b214e429b89490fae1f44094845714d904a642c834f10ba217c5318a2f07a22e94429877d00ff18f4005405b8a6629bc03f853302a6299429c8537129214d453087df0fae1f4402d8257049e0174352837506ee094408e815b025220840058a6d0efa215c314863b18b21712174c7df0fa2032c18542578a6624a41be853302a6299403f805b0a7214dc4a4853514c21f7c3eb87d10fb6095c1d7816702b2057c536837b102a205c0df87270bd61ae43598a630aaa21d45d287af0d0d095e4a4852500ba07ac079cd2714cd016e29985390a6e252429a87df0fae1f443ed805900b61a7c0de81bf14020f84195893106f501fe299815314ca1d8c29c8537129214d4530898512aa248c3ef87d70fa21f6c53585b700fe29b407985b505d21c9c64088151026298c1be85e502a20bc435b824f04ae01643a784dd14d20de412883a306ee04dc66e807102d6215c3c7876b0de21bbc4e5851114790e8e29985390a6e25243eb87df0a6a0de412887d107ca0f440058a2f0c762aec4f3830b0192155c0d8867e84af1d9412b81731401093e02b824f06f30dd41bc83e5026d0bc6393853314da14e429b89490fbe1f5c3e8845b0aba0c2c4f38abb145e0f441ba8257049e1d92174c7d70fbe14d429c85330a6e25243b1815314ca29ac2db807f14da03cc53087d10fb61ae422d855d05d228bc1788a690e56327455d837d0f550bc612b871f05e21e1c25d42e994d6299c1e887df0fae1f6c1748b95193a17ac1be8a6306ea21e43db825110a6222400542e994d233bc34540f394c2261449181d1037a06fc0f381ed1396279c37380f3145e0f441ba837b074604dc0c2832b140103ce1cd8abb056e0e5438c873d044a0fe41ff82e90bd617cc44a817101e6231c05b407f8b6e14cc535815314ca1d8c29c8537129214d43ef87d70fa21f6c388807f145e1d2c53183ad037a079c0f589cb0a9a1b9c15b85f1106e0df41d783f912b60f1c4d78a0106f60cac06f81368be31c9c355879f0ed61b4453343ad8a661d2c53187df0e2201fc51785390a6e25243eb87db039e16d41d687270ebe24442f883af0a361dac1bc8375147a299c0c383e300cf1bbc03343ad8fae1f443ed86b908b6156441b83af075a0172488c5330a7214dc4a487270f22272c1028a668e971f5c3e888710c2220cc41783af0ebd1c4629985390a6e25243eb87d10fb606fc12781c50a9a15cc1d7883710661c9c438887314c628bc2da85f10ed6299c36886f10dde272c37eccfb147917c629987d10fb61e743cf851b056e28f44e586fd167116d629987d10fb616d22dbc53314dd16d636c86e5122115ce3e887db00ba1d7c66941538a6629bc29987d70fa216d4536815310de115e41084ef075a15320a9c5330be21f5c3ed8a6b02a61c9c3948a6919de1c7a0a9c53314d61b6c2f887df0b6a29b403f8a2f0a6a29844aa89230a721f5c3e886a506ea0dec179837d075e0eb408e89e700ba337409b854d10a6215c0b588710ed6298c3ce879f0a360ad41578a3d1aea115c0cf85ed02a6028c05685730b6e26ba352c533125116d62f885330a7214dc4a4853514c21f7c3eb87d10e2229ac36d8737102a204c640837d0bca298c1bc837502e6061c09b815707a228bc4a589e706160c1c0e881e506b21a942da84390ae51c463ef87d70e221df43bf859b001620541f28c9a8e2329843ef87d70fb61c44534871f0e962b9c39384bb0a0232046f488b590ea298a388c8970e620df4640837906ea298c0c383e310ea393400545f18a6614e429b89490a6a29843eb824504a2095c5348a6f116a29b444b8731159a320438787110be617c4531876b094e25ec43a8ba5109e0f9431d800a92f729a4398898512aa248c5358a670db61dbc3518269177e22ac0b5800b0f6e24a61f08a00916b14cc53785390a6e252412b8a69038a093c12882450fbe1f5c3e8854d104229ac572876b14020f8449488b513952086437882092530f841cf885706560d3465b48b58ed61f5c3ed8857174a21bc53586df14ce279c45a89070312018a43dc87b1251244659c8a3c916b1f5c3ed878b10ae141436b47b78fae18ec6e047638a66280419685330a7214dc4a487df0ec6279c19b8333139628bc10183cf06451d8e19685330a7214dc4a487df0fa21edc19383231222) (q (ReplayFast.packedGroup 6 0x299c2ea853f0c920284689858f0b5e13e42838457046208a41158303061205643e687e7109e222c1e082830f8910161a382d101b60c9c19283a907d201341f380bb001e04ac105878b080a117c3ed87d100a625a403380470976045c0888de90cde16ea25dc047022e044433c85ba88bf0d1c16880db064e0c941f4804d0f16082c5a380bb001e028425d845708be11bc02344bb87d2212c32287ef0272015c0ac81f70605117e05d80db05a2028408e8b47068e0c9c19283e707d201342028a2f14321e2c10583c7001e115c023845f0faa1f3436786ef12d1117e16887ef12d21f9c536838506c5115e08b811102aa06d409c867909e1101629f807d0c92163a1d4c12b068e0b445378a991a0a0dcc0718213041608441d380350a7e02ec69b80a1008e061c08886ff07da06ae0d58138874f2a641098a6f01c61a4c23b853d163a162c2c78a5f0b2216bc0c78a87009a1bfc66583a914f904ae1a382d1074e29bc54c8d0506e6038c109821107be013437f807d14fa2c7452f812b124e1a4c29e858b0b1e16442d78ccb150e0ea621c8bc282570dcc1a382d11a0a0f7c109807d079e082c071853f017634dc2c5858f0142011c2d7812b1bc50e9e1a382d107c2200c1cf83251a0a037c06d8a67042631ec108804b006611d43c58693076e2e9463b86450c76140420283a707420ea41d5813711160dec65f825a880b200c1a38173166a04dc02b80c504b60c0c38e86ab03ed0ef650285a714010ede1f0880310ad0ebe14a82cc875b0d2c595421d8fb21f34597834304390e8e1ed885086f3082c193434f87660ec402e41018fae1f6c392895d02010c062ca805314ad0bc63fb8871194d0ba64d2833f13f509d627787e500b609d213bc37d06fe2cd45104275906220bc30c8002813b1f7416e82db00c61b5c23a894881070f9c10987b50fb20c8a03fc86d056e360a02dc75b0005014e2998a6f0a66014c53685390a6e2524041805b10ba216c531809d14d5016e041853300a629b429a8a6100b6286429c853712921f5c3e887db00fe29ac04e8a630bd62c1c6408bbd06fa279c13a872710ee214c42885090efe166c0058a65030607b420d87b10d65027643b87d7013a1dfc3be800b07b6338a03fc0830a6601fc13ac3d7140101fe2998a01010614cc0298a6d0a6a298402d8a190a7214dc4a487df0fae01fc64088151c42298c1be89e710f22d1c1a18853123e32da03fca190fbe1f4439b872b14ca29a403f8a630bd62c1c5de837d13ce0d0c0f6830480ff1f5c43c809d10a61884284807e810714cc50085330a7214dc4a48a670422020c13a887514d6014c5368a2f10be016c50c83850fae1f6c40a8c9d0e4e1cdc5348cef14ca1c7409d822f1b4509d62998a2f00a629b442f805b14320e1429a824f84662982041c533145e014c536885f00b628641c2853514c2020c119cb0714c5020e2998a2f00a629b442f805b14320e145a6853300a629b402d8a190a7214dc4a4808314d21f5c1198a6b049e213c3bb8a66849f18ec31e800b0efe21441f38a00846728bc42f8129870a3272041c7d701061e243c3800b0c7a214c1f48a0081071f5c3ed8de90e3e18ec31e82530015014e299808314de216402d8a190a7214dc4a487d70fa21f6c0948a6b089213bc517886b14c6184470180530eaa1d6c25e895114ca000c0af89e708be16cc295868319d218f44e5800b06ce299a094c533010629bc42c85390a6e25243ef87d70fa21f6c433886914c628bc308805310661c9c1dc83910ebe137453286db013a04a442985090c7a002c61c8cd0825310144268682813b1f5c6f48851031e18ec1ec800a810714cc3ef87d1010608cc517809d076a0c2c2ad82f0813b14cc02d89e7046628bc041812914d6027453285390a6e25243ef87db14de21cc3ab8a6914ce248412781cf040a1b7c4e5424f8fae1f4412e83b704ee20c2119c53314de020c299809d14ca04a4535805b143214e429b8949049e279c5008a67042214cc50c85390a6e252429a87df0fae1f443ed81cf04ea0df4174830b0ab620dc4198277046621c412e807300de334414e864d10ad09d629985390a6e25243ed87df039e09143eb8361078e28041918345068e272c4d788ed056e21c44ad8a62849f25243ef87db049e073c122837f049e1f7c3eb8a01179207745338361078e0c8c599804f196e215c3b58ae519dd020e299805b1432074413a89e701062f2451740838a661f5c3e880830a9a0edc140834f1061020e29982750fae1f44180808310660d3e4398a6e8107020c4f343018a6609d44f385390a6e25240de87df066e272c5008b8107ae29ba13ac5330a7214dc4a481e90a9a09d451782f182f629ba13ac5330a7214dc4a481e5139607a42a681bd013a29940948a6b0db61f5c3e8833d03a209d441b87270d4509d615b82f706020b8450041298a661f5c3e881290eb612f430d827513ce000c419886f14dd09d629981290e921d743eb8449145e016c29c8537129228641278d0b0fbe1f6c0e7825d19a20a7453782578fae0152094c5330a7214dc4a487df0fa21f6c094854d14de2f9413a827f039e093e500821114cd054e3ef87d103d20eec18541298a661f445ef8a6e813b14cc29c8537129202740f689e703ce272c19b81d10fae07ac2a687d10fb61f7c0948da5106d) (ReplayFast.packedGroup 6 0xb443e787d50d221a2442b8a6914ca0c5c190896906121b540e886f50455031609082d1018a1f3c3ea868910ae0c5c190896905ef1bdc36a40c5824204ac16886d700ce0c64190820b10ae1f344b440b594ce048405a8a3d018a0a4c285812b0d5d0a4e533812104ae0edc50c846f0d5e084c1f387b50faa1fdc3ff8b6514da29a4141c12914d5031605a8a3d14ce0484062846f09221abc084c21307ce1ed43ea86d0818b02d451e8a670242095c04f83b7143203bc04d80970122003c168812b018a2b4c53482830dae019c18c820b12d102d6533812104ae027c1db8a1901de026c04b809100220b4424080c515a602d4534810905061f8436b86cf0fee0c845368855070a32743de8a6a85070b443ea8689109e215c532831706420c2436a81d10f7a08ae351872914d504ae10983e70f6a045e3ea86d6821313e423d40c58f9a1fb43f385e3149e29b438a8a60816b027c4d78a670242095c19f85a501de026c04880d705a22b4c53480b506120c2c1a2831706fa272c42b885500761fdc07c8a6d03423274531887514d502d6533809f01de026c1688ad314d226bc090825709020fcc048801103a2042409183070d5e0df413f80c50a16293c05a8af114da29943fb87ee8213169419f80d7068a0c5c4e58855078600ec15b80f914d6068445a40c594ce027c077809b05a22b4c534812104ae12041f9809100220df413f82f702461abc28580b514da316c41588710b7e15b205acbf1102a3274532872714d607c437682cb17a9027e168834702560ea4115809f0212037c071812102461eec05a806d04221a5436883230dae1b641eb846f09f2141427f8a2f147a031409a8a6504ae045c52780530fda247c56983090fc209fc0f287f7107e0b2c1e087091bb21f1a08bcaf103a20c2418187e70dba045a12bc85910be07ce62d8a6c826b1fac0f68308818b286405180c50192040c07e8135149e16640f98685181219fc42c8a6d0bca2c9a0f9ca4f050629844008be70bbd02d608480df04560b441a383a9013e048c3dd812101c61a4c23a80b50dae028c06280c9020603fc190820b04ae293c23a8c770d26215c3eb880114c207cc1414257949e18ec3228a63154a115a091c21307ce0c8a05ac09f0d260ea408480df02421b5c10580b482431e2c3c686ae816b027c34980130212038c06f822b075204ac1a382d118ee1b5c19082130f7602d409088570f9a1f5c184830712d20d3c3568b3082430b441a3812b0752027c08480df01c631dc34986d70642084c11587bb016a004c28081210fda05844b441218c8a18ec28084fb05a2046453686d90d26004c2a181210fa21bec3f58ccb14d6299421c8c4082430c24183896909ca0d3a08cc7e716d5040642c885d19e2214205ac4e70db2272c349801312aa261450c80f105ca28bc1fa8a4f023218a431d86450202298c53083cb0792179c14188a51176171408f81230169046642b88550f9a1fdc4008859060e045e5368a6106fa391a080ca4f067a139c0fd8955130a286417286290c7614043228a63154a298443582830bce152c59385c5023e10e45368121024602d466587e704ae22dc080830914d622ac53481d1056e092414582928213027c11583a902560d1c1688b47064e0c941bc81fb042608441f48035009a1a4c23a878b0d9e042c50c8a2f02120fd452781190c761914531811714c221ac03385e712d21f9c5938a6c87eb014c3f6891f0fc20c244b4827f0fee1ab41e081670ae1046608c8117199a019c4b487cd0fce222c4274117808e16ec08b4119939628bc08c84bb008e213c62d81110f9a06b4184830704fe0f0208cc33d0d9e1b6466685b914d6045c15b8039044504261d4809f068e0b4419382130456084401a832507d2013423a810b06f21e2c05180c9021210d42a08a61050618ec6f4850b0cf6148c33b804702310a0e5278a63154a2fa2084c0c90752027c1a382d1064e084c1158211006a0c941f4804d08ea042c5278b47145e1a4c09581090c76212c32283f514c61fbc3f08a6114d221ac53287e70bce2b34536410981920ea404f834705a20c9c109822b042200d419283e9009a11d40858a4f018a028c1bc86930f161b3c1418591021210142dc849514c610dc259845797d22982202c591149e16ec20284f7096610ac257805d005a1c2456288750c4a1a0a141c3a9013e0b441a38379064e07ec109832507d208ac1088035009a11d40858b47145e03241418a4f018a028c349878b0d9e04640da81f386e628f42cc81f3080b2fbc21b41f389ee12cc21584af00ba1014384802d8fd607cc01686b8880b2b1443a86250cf90dce03385230a162e3424c428393960cf4349878b08ea1b3c36c8039008e33346018a6a8217255c29e858e813f08ac1d4834705a2299c682837301c60f1c1f383d707d202043248d1514ae027c3e8853d006a080c0de89d306120c14051837d0506011c0858b60850728d419e8a670a7629d432482830b5e163408c8507032637a442c83fa85072a042ca8be8813f299c1d4834705a234141f483e70102192468a8a5707ae038c1b9822b0256344c2c785910b6216bc239809f150200d410181bd008e0a0c05180c50a9e04d42f285e70bb629d2141c3030222057c0da422b875204ac1a382d1001e036c05d8b47064e0c941f4804d080a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26c07480d705a20f1c1f083e707ae0c5c51087bb146a192419f82e100ba08fc5408a3510d6068419f85a311160fd43f38281860e028c07a405d946a21ac0d0833f1442128454b87e707ea0c1c18288331062059414084e300b90fd651a833f166d0b861eb8a35067e0f8451083c70fee2124250846284ff288411fcac502cf128454b40cb813603a404f82d10c6e08fc43a8241076e215442783e707ae0c5c3e687bb0a4e032c62d82bd060e09fc1e0815f02ce1a0a15ec7a50d0a1a0c2d38165019d032e5c483090b4e032c30a42418efe1df43dd423f813e00b44db809b01d2035c1688a95048216442d685a7148a295c11f82f1152e216c15e89d30e0e2a3405182e103a20fd47278a8887eb1fac185837d193a205454987271a810b86372834100760b44062822503f60adc191834314690af60168a950136027c07482410b2216b42d3823f05e22a5c42d8a570aee18dc1688345022e0c8c3dd8203068e00cc54982bd0a3a07c45448c1f0bca17bc53a88010966176215ec5a714ae16b452287eb178a2a2211fc045148a2a544db80d705a20f1c1f383d7062e0c8451a827b13a608fc38087eb119109ee43486e5067e00ec15b8a8d044a0fe405181d106fa0c0a120c02d152a026c31b809f01d20b44120827b08da18742918587103e14f403682bd062e147404281e50e06010c24f42bd8c6e11b440f8a570b0e14ec53a87d705e20d1c4298a97152621645bc427b805a2a5404d863705a21abc1f382f1152e216c15e8a3505c21e24549872b04f50b8642d83b710ae28843ff8385193a2a4a167c6af07ce03a42fd820d10ae00cc3eb8c92857b0b441a18879064617ec42a427b902a2aac1be829f144109060168a95013e26dc04d80d7148a01142d2827b15121c0412086af07ce0bc408b8a9713a6216c39b8a8d01462ecc4098a570bca014c3f6856c84832a5431b80e905a2090415e82e113a60d141918203006614f464142bd8f9a364c2838856848301cc54a809f136e0f1c1f083d7062e0c845108a35067e21a411f89d305c20adc3f383f9070a2a5a11fc241047e09e4167427b813e01140168a45152a026c31b80e905a21fac15e807305c2274c1a281f1060a2e2440f847300da080c191823907ae09ea170c09f136e169406b834107ea0f5c18b8321146a0adc4348a8d01460b821fac03b06821b942d2863705e22a5c42d8a8d014603e40c9834715262e542f28ddd0cfe295c28685491a510d1e3ff878710ad0af63f5869b005a2a5452286e5013e26dc2d2809b0c6e035c16882e50d5e0a141f382f1152e216c08b89d3068200ec54680a301f2064c26d8879146a0adc1e182231a0207440dc88cf061622cc1be873f03c5045e16883450d1d00b604d80e901ae027c1688121005a0a4c36886d70afa11dc23c84710b06161401986af076e020c1f387b5065a0d141a188550f9a1fdc08b81ed0dda073c445824d057a0c2c1a381650c1e033a1a3c22b019e017422d8568845701640ae822a857b0f0402c815f02ce08ae297867e822f21643ff88010fee1f3438487bf10ea0a9c4d5824d037e045c051830b06fa0f040b3856d057a0d1c115803b01f20ea454281a114710ea634c8816868f272446c89d8857b290c5258a470d3a28aa149c6950d2600ca016c121013603a406b809f05a207ec18c83210426082c10887bb00fa00cc6e1864918ee14f43e687f7100620043ff88550b0e164401689690146045c2e6851d03ef033c02b81f6822f21643848875022e08ac5468a43149628fc5238bdb148108ae4da89bd136226e45ed89b2822f27444ea89cf13b22f6c4e6402d8c9214f42c3885918ee1b643498d5f0dda02d401685a710f2045c4e389c9138a276415e89d6822f169c28e81d1022e03144dd402d91161704670816108aa12bc016805c822f169c43c851d03a203144d4833d1bdd03161a08c62816b216450a8a4b147e291c524872b19022aac52088791455026e05a8629013e03bc04d8097012200440078a67024226bc16880c5145e045c1f383170642211442586af0fde18ec282864514c61b5436b8a6117520d1c3e785e50bce29b44b48a4f105e1bdc2758570822f027c4d780c5145e02d431480ef0136025c048801114ce048406b82d104560c641498a6d10be0d1c5318117075221443f7887514ca307c53543a990be200c5938a18822f18cc530863b0bca17bc52787ed0ada16cc336847b022e21421a3c629175217942f585f714c2293c40086450bc21fb42b88ad317b90a4e4d7833f05a21f9c3fb8ad310a21fbc534886f10e229945358c0714c62ea40d085e5178e03d421c85490ae2293a115c62901360b440918c7b0d5e18ec3228a6314c22ea42f585e714da293c3fb87ef12d9031605a8629013e03bc0488a6702420b441eb8afb068604640918a6d0d5e18ec3228c0714c6298408085eb102e197c1be819306060c1c20a86fb04f20b3205ac09f01de02440078a6702420b4406280b5145e0f5c1a1811910ae215453687cd0ffe216443b830714d229ac1be8c9c818b048436c822b147a0424062846f0d5d08ae36c82d10dc21bac53289cb0d120d1427040b5813e03bc00880b5045613fc149847a8457299c090809f135e0cfc0778091001e0b440628a3d04561b5c0fd83190642082c42b89cb0f9a00ec57083088457) (ReplayFast.packedGroup 6 0x238449a876b0eee210c374801510d230aa0d8c2110d2a002c3c58cb482bf2c5c31b8a351442020452b820d0576163c1418a750fa21f5c29f8295152e21c471384fd057a054c29086831066057c0d8429590be1c52106cb1714ae18dc1e3893d09fe389c54b885f070a083429d8e4714e9083631b8e27152e217c58b8a570c6e0e145938e4706c6179453a811d0bb5059e02e83e707c20f1c0138b47013e08344db8a67146a2a045108081067e059c3248b47146a2a0443589b7067e068416887e7158a2a5403f89d3068a2c3c101828308da11cc47e853f0b12170406183fb06fa0c1a141c10b0b1e14fc47e420d80ba0f9c1f083c7004e2d1c04f820d135e28bc531833f04e2272c03f8a6b052a1ddc141862910960b845368275149e0d3c3228a610757179c5d4434f801a0024005894885c30cfc2508a188507286462d8282852b0cfc50c83c7108a3194141c4a114d909c6168834506f1083602e83e7004e08344218845047e11e4085858f0fb614fc3b386d6847f247403186bd0fb6163a106c027168e01741f383c7013e0834587823f044e24f43c587770216372c00480771172002c48a807f002908fe01382d100ba0834193832d161e2d1c1f383e1078e027c314884d10961924320895711aa372c004886300ee002c48a898900fe12845d48015126a179c13a8944844f213c6f487d50b1e11e4031420d809a1e2c3248de90195045e517886b14c501760138b47013e0b44195805d10b2083408b821300961e2c42a86490202298a106c85902ae299c51a82f1037f217c54b41578426012c3c58ca880bb0b440138325068a0cac5a3805d02ae084c025878b0c761edc1db8855068e032c50c887110ea29a4517828314d9055e5338a3513a618dc1788a970136238c42b8a950ed617ec37382b7068e2a4c395879e8137299c58b8a5710062004510871514e901761688027064a0d14196832b03f62d1c04f82e500ba18a40ab89b714ce28d44e98a810c92190402585fb14ea0a1414d81bf0fee200c04d8a96837f06842d18851037e2a5c04d820d06e906fe0d085a312be24b443782f3152a288403f86e7056e0f2c5d4817b8bda087c3308bcb1ae9055e31481fb0426012c273878b0c9219144d78923130a255451789cb14c629840d0817b10a2055c405886f14d601fc37382b7175217b42f4821f07fe2f2c15c88a107960f2455a415794c6055c517417b8fee055e2fe8a6c80bb0b440138325068a0cb41958b47013e0174109804b0f160edc42b87d70fee20040658a1914c229b45318b07070a28ba065c21300fa163a02ec9b7146a2a040168a9700ba200453a880301370a04510405d90a6215c445877d0bf500b60d089d312be24b43fb8e5f10ae2a543b582a300fe1b9c15b8217038a0bcc510879f08ba0ffc1e583c9184e0e0c6ba4027813e0b9406b809b01d200b44db892d1322032c54085a300ba045c013835d100605ec51a833f034206fc1a289d302ae214c1db876b04822a5444586e7056e202c1ff879f01ea05346128c270571055e40186290af616043208a75041a30bc09b815702b6197c2f585e7152e295c3f3856c841b0eac54b81e18bd6197a0dfc80301d20b4419181bf0c921904357829b06f623ec0b941bf85a20c8c4018853076e09042fd82a311160d1c3f382f307560c140df8cbd042d05ee40180e905a20d0c56083a10646322c1ba8793082a0a6c13880330f76096c4ab8346822f2a0442e886b152e28d41a1817a804f00b402e80cb1502027c4db809b01d20b44013832d067e0d041918a3513a605ec08b8a970f7619240f08a95044e083441d82e0841b08fc42b41e190ee090442a402780ba032c016809b01d2027c16881e1146a0d0c191802710ee090442a86490d5e0a5420b841d076606ca013c02d013e032c02e81e1146a0d0c0bd8a9705a20c8c4db8a810b46026c54a8a21132224b40748027171e08fc17086290c9219043578a75041a17ac64085c300662e5432e873d09d21084256423f90021ffc11f42e190ae17ec2838503068e1b1c11fca93112629d2113c2d106860c8c074823f07620ecc1a781b3083a0a541d787bb0406089c324803310a614f423984af0faa1f342c384370a3a158c184423f8832105c0d9829500ae05741668227060505ee1da817b10e60c3c20c41e1805a288402e809f136e032c54085a312be24b404d80e907e6068411f83cb0792101454a843505c229d4320827f10a61dac44587e703c20ffc1be8381070635d433187a10bca362a170c02d01962a0404f89b70b46068404d80e900ba288411f83cb0792101454a843512be24b417087e703c20ffc1c083831aea1984331862b0bd211820f0c02d152a01744c8895f013603a416882e5056e0ad44e98345022e0c8c3dd820309ce19241a38033156a215c549853d11661dac3f0868d15122a9c3948ae50496078435142e194420b84540443594421fdc4008a97050229d2202ca21048209fc53a83f50fee0b821faca2110a221bc170ca9705030e14583423f805a288402e80cb1502027c4db809b01d208fc357811713a601fc54a824109422a5c3fb805484ff2004648423f87e6017401680cb1502027c4db809b01ae0b44324827f152a01fc4e98345047e1f343f3888b10a508fe0d085a307f60df4140405d805a032c540809f136e)) (q (ReplayFast.packedGroup 6 0x161c074820d154221a442d886714762a8c5438343013508363bc877b0d5d07de16884790d9a0cac19186af06861dec0c9ca3b02cf21a45504119804e027c4df8a6f15321f5402e89db05a2046419583230dae1b4406b834308ca15f42388a4d0076169451d86d90fae1f341a08a8d0146122424380f90a1a10e40c981a10ade2a1c52f867f0d0a111c40e88850dda2a4208cc9bf00521f5c3e687d500ba276c16881fb01960c64109821101d201f436785870db204644b483091abe07440628a4c8233164406b89db137e028c5468a4d0b52019c0fb8b8881370ed408c85a7043a033a014c7d700ba276c16880eb16320cac64a858f03f6119423886c50d9a00a4526402d8f921f0413e82ca8057088c24482a90a1a1f22014c03b0dd6164451d87cd068203140e882230912121c15482b70a1a10e455087c916ee1f14548881b088e221c2d38a5e804f027c168802707d2059c075864b168e0cac19281fb068a00a44a6897d135228d44e38b3303922b5442a8857142621643ea87cd0fae1fdc3ff8c950b1e28e451b859108ca11dc23886c50c4628ac04486eb007603140e88489090e10e42628b771466225c21e838f003900a6168802707d2059c0758325068a0cb419581fb168e192c037809f05ca00a4015802d041a026c429885711161dac0e48b17125a26444e98217152a295c37382b7036e0e64159879f043e1cf439b81e383c62304451409b841a0fa4325802b01d601bc03887ff050e1e3c04d888b10a90a1e075864b0fae163c3ff8801100608341f4802b03f60724238885511162c5c13cc279134e26c438a89ac84f309e45128a790e2a296a13cc233138a04a44ea42338dce0adc38980b4841b0fa432581fb01d62a7c54b89bd13b21b9c15b81c910aa215c4458c950b5a1c4c525402d85a20fa40758325068a0cb4195864b0fee0bc442b81c9136e00b454041c98c9603ac1f4806f16661b34085858f0a7e01a2015c85910d2217c42987f7153d00a601381670c960fa472f802910b2217c42a8777152d00a601383e902ce192c72f82d101d60c941a2802913a627643bb8ad504fe21544e289cd10ea0e1458389ce8053009c1f4816701d6192c04f802b005216444d585890b1a11c41808a808057397c43a88e310aa1ddc04d8a968053009c1f481670c96397c16880eb065607ec04f802b005226cc50e8a81150a2ccc3bb838510ae1f543e687d70ffe32546a1858f1506170452084770d8a1bac062806903a2030c050830b112e05641608a7e8057009c1f481670c96397c16880eb064a0d14195806f10060edc3bb8217152e07243c981c506fa0bec1bd835502620ea2014c02707d2059c3258e5f05a203ac19581fb013e00a451089a7144e2ccc3bb827f10ae286c3ea87cd0fae32546a1858f142a170423b86eb018a01a40e880c306160df45834029804e0fa40b3864b1cbe0b440758325068a0cac037809f04f200a44de8281136100a6013806f07d2059c16880eb06560c9419683450c96397c13c809f034208cc106802b005203e213cc8010a7609fc3bb8775042e2a5c54981c9070a187c130c69d151108ce1f4864b1cbe0b44075832b03f629d453d8b330eee0e1442b87d50f9a1f5c3ff8c951a86163c53b8a3f0b8211dc36286eb018a01a40e880c301420c2c34e8159058229ca106c1a1004e0fa40b3864b1cbe0b440758325065a0cac0fd816b041a18ac1408a9713321c8c599877710ae1f543eb8d430b1e292c23b803b00d2088c07c8089055622ba106c167004e0a041f4864b1cbe03ac54b872316661ddc5d488570bca179c3ea87cd0fae29746a1858f1496119423b803b090e01a421c8b5482cf009c1f4816b013e0b444d7892314ce255402e80431396059c53687e70fee08345178233065607ec1308629031218f43238907180e298c08b8a61143205ec535877700a905ee0d083410dce0adc03f8ba9079205ea130c7f718ca214c42b8a6b10e21dac36486cd0d86298c3f080530b7a1174286851b093e28f2119c20d145e1fdc3f389af07d201744e5834112aa248c0b582d101ae06340c280e518ca214c42b8907052629ac42c88710ed628643f086e7056e301c5318053034201fc52783c908ba1e7c07a8c27015e35d2106c3e9163206345b64167804e0fa4533805d013e0b440b38a2f16320d0c0c680e502fe0c8c1498211006608341be83b107420964535885b046509663bb887710a908ce53583af083a21e45318815193a2c1c3938a6914c21ffc25c8258841b106420a8877075e015c13c8303060a1fb40674167804e0fa4533805d1396027c4d7885f041a059c314863d0c8e301c5318a6103c306840f0420d90be299c3b5877719de29ac373872b17f5059e01383e910aa215c1db88010ffe29845348a1910be0e140b38a6b10ea08ca0b3c85f1939057e64e8a6a80bb0b441a28c7a804f027c0138b4700ba0f1c1f083e702ce057c4d7892314ce26144aa8a2f14320d3c19f84e70f1618ec12b8e2714da06561c28b27155609841b083f907f6052c2678287032a22b20afc16700ba0f9c1f08027168e027c31b815f04e206c414a810b0b1a163c2d687db0a7e188c47088ff12821dac3c087770dd208344868015057b1cac255420d852a0cfc106429588ee11e40048036841b0f1c085858f0fb61f443eb853f0c46) (ReplayFast.packedGroup 6 0x14c1a985710f8e153444340b98d2a08441a2827103ca062c35782971211029e19f85a512d6267449b8a6f05ca00ec5468487091203e40518439098a066c0d08a8704ba2efc44a88bb0172029c52f80530fda169c2b740b9959e10ec05c425d92ea0ac411240d9813e009c4df802914de2a640b3847905f628ec19f8471149a169423b846500820f1c4b5899d126e0b44493808901d214fc138858913b61bac01d8487091210e4262825d14be1704223843b0ca62a443f780d900be2a3407c80a3014204740c38371052a28a4142836307020fdc5df88b11a0103660cd8d4680bf00ec02f83f904460cec1348e3680bf0adc1588bbf009222a447780d900be147a12ec03b0a7e25ac4ce89370fda169c0618a870ae206846c1850f0bca03e407d865f07f60ac41558179029a22b20b3c029078e009c54c8a6f013e26fc1708167147609ac49386930a7a163c06b818b062e0c840dc86d70da62a84152821704ba1abc54e8a9102a7140c0a9426b813e009c4df816714760cfc0208029078e267454c893714de0b940db82110d2a2fac36b86d90ed609ec138858f0b1a276c299838f0d361bbc3768a4d154200ec15b845d044a1e7c71484c904d6078a1c7c9bf0b22297c15283c7153229bc54882b315421eb437987790f5e29342e0800b088e06045fb854a8567276c3ca807f074a1c2213dc02715322fac36c809f137e059c51d8029078e29bc16880d703160c5c0dc8aa104ba064e0c98a9084bb1bc437789db149a169413d4167804e29bc17080291532027c4df82d1079e0d0c1ea83d305f6059c1c782b30fd61a243778a4d0742249c10881ed064e1b5c0e78305042e0ec412e43a18b4a1a243f582d1071e14f42c780d706422a3436b80a30a060c243568436871f0b845f5806d0d2614f46ef86008567009c54882d114de2a64014834307aa0acc55081670dce086417d82e10e12064c03686930a7a163c2c3832109261254281843685c303a429f858e8327084434a83270dae1dac10b8a9d0e522b94351824515a1059e01382d114de2a64014834307aa0acc55083cf05f60f4c04f89db041609c407482930c021b5c37882170a062a740b3806d03ca24240e782c504b9059e5488a6f0a7a054e21b80cf88722f1a020c029004e2a64537809f05a20b843f380cf13b60d141058271031603a4149880d0c021bc437a8aa110d228ec1da82fb060a11e40f286d7124e140c29e8040819f009c5378a9900520b843f387f30fe2027c4df80cf0d12054c232847908e2293401d82fb147621a455086ed0eaa317c35841538d120b843f382d102a6163c2c38c01031603a418b83210372180436b8aa1054a219c35783ed150e140c1da85a7060a02143568437124d054e16885330a7e14f44938beb010a1bb41a18192819f08640138a6f153200a417087e710b2027c168838f07661f6c3eb853f0a7a249c1088beb0dae033c5a7882f14761e9c0b340cf85a229bc17083b30fb614fc29e892704221b5c5f5804307422dec1dd8327068628ec4358a870c2e1484067815287770a940c581b90aee1abc38484fd09310ece2c78587031603a418b832103720a4c3008aa10e12219c1d2c5ad150d0e863f382d100a6207c2a6858f0ac20eec18b8306871f009c5488a6f153200a417087f30fe2027c4df847906f6297c1c78611150e21ac51d82fb87aa0bea1c7c027013e26fc3f887f314de2a6401482e10fce2a441bd8a5f00a611c4526803b08ca317c23b82d10ad215c42be85a701862a1c493886b04222c0c51d437b953229bc2388a4d007611946a2435380a62c5217dc04d05a20d0c1e986af064d0b861688aa30962216c1a183d507a62a8415984790597002c14a42b38372163c193853f0a7a07de1088926837303a4190820d01370a4c36b4029804e2a64537809f137e0b4402e89db0052026c0fb80d701d603a414981b90fde1f842c38a9119b21fb43f3859114be2a8c13e81fb0426084435789270566217454385ad149a111c38242b3884216440138a91013e26fc4b5899d153229bc1438a4d0b5a2a1c46d85f7153a204c1d28783096a1812143ca8d018a145405780a7003909f6551805d1522276c16883230dae0d0c3b5820d042e28ec2588aa1151631e20dcc0e9052603ac06b805d13b60b4417285330a7a297c493859d04222fac19186d70db20d0c3b5820d042e28ec5508a9d10d20adc22e879f099206e20fbcb330b1e046629f853d124d026e02e89db05a2119423b8471149a1694375803b01360cac59986cb124e14fc1a987ef14be3514548409b80ba276c2388a4d00761bac2d2846505a203a42c182930fde1f8454887ed1a8a297a014c09f004e26fc54c805d13b60d0453782d10faa1f343eb80290232026c0fb847908ee11c43668a4d0656202419186eb00760834357892706862a846688a3b03a22d4a0fbc76b137e01744ed82e50b1e161c06b80e9041a164455086e703ee0d0c18c8a3b0da60adc22e879f0992085c54e872903722a4452f86ef0b4e293410ec51b150d085e3c287830d5d06e615b83410dce267449b872f0e522a443778a4d00762a3419d8223015e06e40f141f7937e01744ed820d15421b9c168832303f617ec108806d0f06140c54e843708722f1c548845302c229345c481d10189026e4df80290fae0b4442c81f70b1e))) (q (q (ReplayFast.packedGroup 6 0xe9c0fb405b90b228ec258886910d62a8454385af0b12162c08986350c7211dc0d68673124e12f4599800b011a0a5c3e3402984322a64537800f014200a469b804700b628ec4358a870b5e24142c4858b0226062414a81ad042604e41ee880880b70d2c02d83268053003c10c8859153229bc013802900ba20241938187079e10041e98009052a0b8406c86350c7e1b5c54381390f9e1f5442e815b10662a8a02ec02714de2a6410c800f005226fc00887f513ee016c18a805d0b1e162406584710d9a1b14365812d024e28a4045835314be02c460b8c9f18ce02fe0e88aa31522027e3f18aea8117216454385c110ce21745508aa3097a1f0c16384110a9a0fba02ec213001e21640c4882d0dfe002403e8a87191613ec284858b10ce21745508aa300ba04e425e87fd0f82017e22486f30b8101760ad815907de106c3dc86cf00831f3c020405b842621641928b2b030e013437f80cb00fa142409c882d00ae056c0ac8155150e107c42e83af15460fbc3dc86cf0e4201063ea8832805328ec1ad886b064a0c9c5438187042620b4065402785a2027c01389bf14de2a6401486290082046402d846508f215e42c2847708e219441388a4d13b61694375803b068201741e3818f05f6013414a8a3b064e0f740458a870c62017c42c886909622a8405f80a1039604e452f815b02b20dec1f78755152102fe3f38a9914de11c452686eb0b4a030c17e80bf14be12f41bd8d271521017e53e8a29068200ec37585a5011225ac4ce8937090e122412e84c502ce028405180c3151a03ec52f819b0876017a0b3c4c5023a04e41b285c9027e10942748bbf171e2b3c12584ac811716940d08ba90bca121c07d8439014615242b58a5e80bb161413889db068211c4526803b0b4a11dc08c85790ca20b441958b19042620b451d807d150e06840c48b250141016e0138a6f0082046401486291532027c4df82d105ca016c02e89db02ce249c07488090b162c640fd8213105a164451d8a8701162bfc52f82010012062432180a114fa028c5f442018c5218fc1d58a7c82cf009c54c8a6f0082046402d805d13b600a44b5899d013e26fc16884210d26059c06b818d040229342d286eb04d61abc280850919961b5c63b81fb063209ec548827d12d21fb43f38a5f050e2a8a13ec9bf0b4a028c546427b8fd605843568b8884d72a6402e89db00761bac2d280d70682267449b82d1050a084c19186d706861dac106821714762a8454e82b710d235ac3cf8d0101f21cbc458819b177d08060148167031a009c54c869314de010408c805b00ba276c16882010c6a003410983230dae1b4c1a1876b041a085c3778a3b15422a7454888690e5231e2131cbc71272089621c84a3086d0806014802714de059c2bd818d15321a4c04f89bf0082046402d805d00860b4454381e9001a193c10986d30dde09f43f381c083d3168c54c869314de13ec31f8ccb192e29f421c81e59786297a0b3c027153229bc020811900b601744ed80290c52027c4df82d105ca0cac2c58b1903f6084c51d882d150e059c63b8509001a190c53e808b15fe0eac52f408b937e2a1c0d0886b0b220d0452686eb0115059e4df8a87034221ac2c881fb068218a436c86c317520794526808b8076031411180fb01f2098c045816683cb1a4c57f849514be332c2f38063028b190c53e405b813e009c4df8a6f0052063c02d804d0c6a2a1c2d183211532084c37f8a7d04160c5402080d905a2162c0a28c770d9e1c84493868912d225b40518be914bd05164df8a6f0c6a2a1c2d189db0682139c0fd862915321afc0a28aa110ce079457f849514be332c2f389270a9e2acc2e241e595421b6454389db12d6267449b89bf149a1c242e0803b0a36342434d854704460ab443241458dda1bcc2e087ed12da25a449385631995016e0138029008203640c783c70c522a64537809f137e0b4417286d70daa1f3c3ea87db0d261a2436c89271522022407482710b160c9c4ed832d068628ec1598aa10de6016c526803b04ba059c31a8145052e00220b3c9bf0b22267449b8a870b8206845d4854701f6359c0a784f2828b169c336866b14be120c3e3405b94762164258886b150e1994417805b1b5903660c78509054a02e6004800d124d01060148027153229bc1088695008209c402e8585014f023436b4041804e2a6434a8211005229bc16889db0082029c52680b908f215e42c2857f06560c9c0c7800b053a073c0e881ed05fe0bf454886a715e210e46ea40b98d2a08441688beb0dae14240468b33031a1abc1068cd103da1c22053c02714de2a640208695042200a4168847117d61b5c37786f30a122a44550808d16660634357821719a22a740e88bf4811b14240c782a50015010636c86eb17d611c45264029804e2a64537809f0052059c23c8471149a036405c89db0dd6009c54c8a6f02ce11c4526809f137e00a423c80d90172276c01d8695042206dc17d8a3b067e16942328041078e267449b82d1014e121c244825d01ae1314286832703ca05ac1ef8a2903d2073c122836506c202340a288be83d300ec0db896b133a29bc0e881ed018a089454882890402111c4698a5f00c20d4c2878a8683cb10e454c869514de11c45268479127a002c3688297053a073c0e881ed05fe07a417e8a910e12111c3518a5f0e4e) (ReplayFast.packedGroup 6 0x297c4fb80e905ba027c08789bf01aa276c2ce81651c8a0cd453e838b0c62313c2ee4029953229bc0138859005203040208aa110ce21a45438a3b00af016400780e905ba027c08780d500ae05740b180f7059a106c1ea8009052a18d417040f785ba084c1e9880880b3034406980e31a6e16bc0d7805902ca162434386350a5d010606080290fea216454c8a6f004e010455184b110ba2a1c07b80d101a634dc1a581af1822058c20f82c9008d03de62980a3001e004407482dd013e035402b8163021e03dc23886f312e1043e1a4837881ef27dc4ed81f518ce2a4434486ed15d61f346e28a29079e0dda04fc2dd01d234dc1a58c1106f2011a020c0c114be00a405187f317ce010202fc6890dda027a020c02901461fd442c802713ee01044ed815b1ade0fba020c0c114be00a442c8a9914de009c10586f500be34e407b8927029a20241a6834901aa28ec0ae816310d60fbc543810f00821b42087c0d90f51030601480a30fea009c4fb80c1147612c4434886b0fca2a84543887b1a1e28a2060c02901461fd43f88859004e27dc54c8a6f021e2a1c433885d15422a8c22487d50fb2044c4ed81ad069603040b3815b07de243c200880882b71d540ad416782ca1584066800f01d220242c583d507a60a52060c4490faa1f640d6834b0226276c3f282f50eae028c4fb81fb0422059c18c81b9018212f46b783ef0ac215342c482c719ae106a0dcc9bf15fe293401d89f7019a249c02c847701f6163c21b8ccb097d06b608989db014627dc09381671a0a154c48780cd02ba10620b3c21307aa012c0b38b5e824f0c9c19180eb07a606e423c86ae8227082c1a486f5024d043e54c8a6f021e038c69b8b1d0696304423b80471a720de2087ca6f0b4e00a442c8a99004e043c089820b0692066c0d68d39029a2bec193800f03160f4c066800b02ba059431a8680835b004423b80cd0b0e1b4c02c815d02ca18d437a852f0d0d053669c814c83371f7434a8693029b0c9c07489268227009c54c802901461fd44fb89db02261a240ad4113804e29bc54c802913b6028c3fa87f30fe227dc089814d02cf1bb40ad414d93b621640878a4d137e169c05189f716be0534369846518c2056c3f485690a5a1adc0f5860e82b7319c548414d84260844025882d0b41044e4df802714de2a6442c8029021e29344ed803b0b4e1fd43f987f113ee2a8442d8aa30fca18442b4843902262c2c0fd8213042203ec416892701d21622089c7090d52116c1c883ee821f11c457f85cd01d603a431a86af0526243c066821307a6203436986d700ae057420d86f31bcd00a654c8a6f0052276c105810f02260534551885d10b62a1c55085a70dea0b245c28ba7008a203457f80e90525053608983490416072c543886715421bd422487d50fb2049e3008afa822728ec258886b03962a1a087ca990052276c105802713ee29bc52f805f1a7203dc49380e9014220241bc811d078e061c1a48a3b096221a44358aa1150e043c3e7887b14520dfc1b1410f8dea0d9c5af800881ef34e452f8a99041629bc34a880d01ee2a4437881e717d62d14575847919a21f8c00584b107aa2bea07bca9914de082c34a880d149a1fcc01389f7088e043c07180f6821f2a643f9802713ee0de41a680f79b1226fa02fca99041629bc009869308ee203436b86d3149a1bc437a8a91154221a451d805b0b1e0364002405b81d6085c5e28a9c80531fd43f987f1004e27dc54c8a6f043200a406b80e301d603a414989bf00be07ec1098211009601f449380f71522043c52f80b117de10dc02d85030fc61b3c55186ed10b62a8202dc219004e27dc54c852d0dde016c526410f88aa1fa4296856f0dda169c5508867150d03de210896b133a24dc0ee86a70d462e4417582ef0872133452f880f04da05340528437177e2a8c25a8acf0fca2a740dd8c01049628a2053c5cd0b5213ec64b405f94de00a407189bf01d22a6414980eb0fea1fc401389f700be2a8410686d70da215f43768a9103ba38d452f8c230d460bac3f2880f1545017e537802901c626fc0748a990526035c01389f710ce216c5438aa30396297c02f808b97222a4202fc02713ee2a64537805b149a11c457c405b81621fd43f980f6805308643fa802713ee2a6453780290fba1f6416e82db05b234e451484770b1e162c04586d70da60364194805f06b6043c02d405f8a1221641a589bf00be18e42d3866f0b5a003452f877b0532327c384841b15460ee41e2405f950e219c42e8aa100be2a8a045cd3908ee0b6c3ec87d30fba2164188831b042620b4543886b10ce217451d8aa115462b7c1c885d1083100a610c8a9914de009c014808b014e28ec1ad886b064e2a1c1098211105a2c8449340a7953229bc08982110d2a2ccc1ea83d3001611e4053858e82270864014808b137e009c4fb8a9914de249c34984770b1e162c089832b03f6084c4168a8710ce2a840938aff0de6297c5af800d0c8629f40aac5e70b2d049e543885d1546219c5508a6f153211dc34989bf0fea1fc442c8a4d0b8200ec22487570fca1fec07d8ccb086e15c426a84be81f7115407d411394de2a6423b8693137e1fd43f8802713ee0f541e980d9001a31dc36b8ccb0c6a14040fd84950b8229340b0803b01f73674548408b953229bc69b804700b60d2c192832700bb)) (q (ReplayFast.packedGroup 6 0x249c4df820d058606dc22685a5054e1bb454682531522029454e81dd1b36159c3518001127500ae23c83d507a60b2a00fca9914de11c452686eb004e27dc19b84771a7211944b5899d126e07ec109821100fa1b2c36286cd124e2cb404489bf0b4a00ec062802b03a2074c0ec81dd10fa2204548848709122a8c5438439098a0e7435b8bbf0fd22b3c21d8a5e800b009c4fb8a9914de2a8400f8005001e03a416e80f715fe043c52689db0dca00bc2328295165a0f544df832b0b4a00ec0fd86cb0d8a03140ee8487152210e46c2402f804e27dc4ed8337154229bc54c80e915fe293437282dd001e151c014899d126e0b8458e858b0c5226fc2c885a700762a1c28d848b0cc2197421c819d0bca132c03d80c505de07ec05188090ae203643e787e90925001600f8547154200a44ce802713ee2a6449b8a6f008226fc19c802f05b234e45148477014e016457f858b0b1e001452685910b4e18a410586e5150e276c28d803b018a122c5ce865d099601ea02cca6f153234e423b842105b228a43e987dd004e27dc4df83390a8e2a84014899d126e03ac18f83130da61b5c02c86d90ed6085c2c385cd153a16442d38a4d150e146c3ce8b9d1ad61cbc39488a315222394378844f1a52276a053ca6f153200bc69c847705b228a43e987dd004e27dc00f8041137e0ce42a38aa10052267449b81fb0da61b5c36c876b000a03ac1898217153a01642c385cd0b22169c5268a870a361e743d18b9d1ad61cbc3948289177e228c45888e503fe00ec652405981ae2a6453784770da61b6436b89bf067215ec28487bb053201643788909152207446114059937e010c02c8451192e35e421b86670a6101664ed8a4d0e12169454684551a2d00165378a99005e34e423b87dd0dae1dac36986d905b228a416d802713ee007c02089bf0672151c5508029133a24dc57f858b0b1e29342c885a701b22a1c002851b13b61c24694803b0d362e741c38d7f1aed00be01389f714de2a6400f8041137e0ce42a38aa1005225ac4ce893700b200bc57f858b0b1e043c52685910b4e18a44ed86e500762a1c28d8d290912198432e8423033a132c03d80c505d60bbc1e181fb04ca02941958bbf011e06dc567408f924e1a4c06c86d680f707640ee8d76805f016401389f714de2a6400f8041137e2a844b5899d126e035c075807b124e108404781fb0426082c02589db0086139c05386e7149a1694546803b018a02b405281d303b22b3c4488bbf11ce145c0178488811f0a4c07580d7008226fc55086d30dae085c047804301a217342d48451014e325c21b853109a218c425f40d193b6293438485a5151a1fa422a816101461f842b884d50b9e140c25f408f81d60a4c36b8217153a1b4c57d86f107a62a440a987ba80f72a6453780eb00b2009c00f8041137e2a84014821117d61b6403d83490de2064a03dca9905261b5c10b8a9d0ed61b6406b89f71542267449b8a6f13b601ec66881cf0f76091427385090b0e17342c885a7149a2a1c546851b015a1e8c38784c31a36099c47488a280f7276c4fb8aa1153201ec37786df152101ee4ed8aa1149a1c242d28a8d0fd207ac35680a30ae217942a68b95154501665378a99003e01044df8aa10052119423c847708e2249c52682110d2a1694372805917020cac4ed80d70afa00ec5468487014610e42b7856b0fd21f942f28a91183e2a8a02cc3d507a624f4031404181c62c741a5808e803f2a840148a9914de297c020807b00ba34e423b801f137e038c69b834b0b16163c52685910b5e18a402c8a87008e146c6448110803f29bc54c8d3908ee108416c8a290fb21f4c3ee8a5f133a009c4fb893701e20ce4058859d01a2276c2a78551066a2e4460b8d2f070e1794265843906fa0e2c54881d111461adc55188e50dde20cc00f887f151a170461440d18b3a009c4fb80b114de2a6469c84770fba082c4068abf149a1bc4060cbd9152101761f98a9914de017407180eb052626fc04f89db04160d2457d880d07a6180452687bb0de211e4548805b0dad01761f98a9914de043c4ed809f137e0d2c193805d1a09027e01389f7066e267454c893714de02c42ce854f0aa20cd45c88c17099605441348a911146228434488e5118a027c5268a8d16e205bc0d285f70bce2a8c53e87e30381027e548848108e21bbc00f8beb0842249a03dc96b133a009c4fb8a99126e29bc04480e905ba043c4ed833700f626fc02180b10b3a153c2a88051066a2e4460b8d5d0996054421c8a8704d22a445df8acf0876293423885ad0dde127203dc0e905ba043c07b80a10022003c69b834b075a2cb4023814d02221bfc0d5405192d62674028404194be2a844b5899d004e27dc54c8a6f01460104543859500f6022407482dd021e276c19b80518a9e154417782ed0bee05442f38051154629f454887e30d12070203dc0a314be00a454c8a6f004e034406980e31a6e0d2c09f8a4d0a3601ec2c7808f88ee34e45ad892680f729bc07183ad145203c42ca83f312d6267401389f7153224dc314805913b60cdc2a785511aba0e1c21686610bea10ec5df88c5159e01ec0b7816d011d01661a580e304160de4002819b05b634e406c805788ee1b5a020ca9914de009c02b887f1546010406880e31a6e16bc60885890b16011c31a863904de0b2a020cc530146) (q (ReplayFast.packedGroup 6 0x2a1c36c8ba903d2179c5268a5f007603ea02cca9914de023c526847100b1023e0148a9914de03a414980e3137e03ac06b8005004e27dc0008a3b0b4a023c02c847908ee1abc69c892706460d6c1b38aa10dca0cc404d86d1042e33444038a9d03a22fd4548409b8dca06dc23285a5066625ac4ce89370d8208dc37882a715220944129876914522a741bf8567178e36e46db405994de2a6401389f7000228ec0028029011e03a414980e3137e03ac19986d7041a026c16c80591452297c04fc37f1731026e54c8a6f005203ac07482930dae083455080050b0e14243578217153a1dac36980e30002009c191835b00f608d45488cd1178e24e41128926811f03a414980eb063a023c2c3808d0dad023e23c84770136249a014ca6f000a162454c858b08ee34e4014832b031e11e401389f7000228ec199809b011e249a04dc69500160f7414e8a291a16073a047c3c700120f74514805186fe0bb4559836280532a6453780050b1611c452684771a72162401389f7000228ec19982130416084403e882d124e063c0c48a8701120c94050859f06b6028c05e805114bd001601389f7000228ec1998029153229bc002847708e215f42bc8d39011e276c04d8213042201f436586c5124e027c192835b0b5616bc0868a5f150e04b45148ce9179238fc05f409f88ee34e4020818714523444050409b93ee28ec23889db08ee34e42bc857d064e0cac1ad83c7008216ac2d78a2914be2a1c6748cff179238fc548805f9542074402f8aa2811f2a64537800508ee34e42bc857d004e27dc0008a3b066600a4105837906560d341e389bf008228a41bf8d3b150e169c5cc8a5e808311e44a983dd07be08fa002c02713ee000451d8029153229bc00280d701c603ac074857b137e0a4c02089db0416203403d86d30dae293454886d90dea1dac10b8aa1153a016c3948a5f0f3a169c10e40418b220ccc5378041149a00ec54680b114be03e42d381a1150d01062c88a9914de17342d68a5f17e62a1a002c02713ee2a64537858f000a2a440208a4d0b622bfc4df8a5f011e2e444ed408f8dee026a020c005152229bc2c7802713ee000451d8333005225ac4ce8a99126e1b8402089db0416026c37a8aa1013e1f7416e82db05b234e436b808f145210843b5832906fe2f241a682ed03ae077c4df80ad016202945678a5f177e169c6928a86813f2a640028a910082276c537858f01361bd4550820b004e27dc0008a3b066600a4370862912d6267449b832706560d341e389bf1c86023409d86d7153a1a543948bc7178a023c351843d088a297c04481d70b4e2b3c5438bbf1752054465c408d811a036204dc20b17d61b5455f80d90655010601389f7000228ec3708a6f0432077467480b915e228a40fd8a5f05b22c741ad8326800b29bc2c786290b22009c4fb800114760ccc014896b133a2a6449b869b0d1201ec4ed80051a6e2c742d78a4d14be2a1c19780b3085a2efc45388f700822a843768b5f1a421b3c54e876b013617ec369409b926e267445388f7177e230c314896b02d6190c53e85e70e3202ac2e2874719ee0492020c42d0dd60adc28d8c2d113e117433085f70e8a1db43b781991155001654c807b13b61a24537858f0b22009c4fb800114760ccc4df800515420d6c3738041149a2bfc3778b4114be1b4c28480b10aa2305c2fd843903a21d0435b407b8d1220d2020c9bf1476276c1ad82b70076088c0fd83270dae0ca416d80d8800b1a243768b5f0da62fac3678213041620b42fd80d906b6154c3a089270a5a114c22a85c0800300a40138a9914de0014000804103f6084c105821100f6026c0688b5f013e012c59680eb137e162c2c7882d0312190c54380d30a5a029c2e084550ac6028449340a794fa27dc57f80a681a7009c4fb89db153229bc5488cd90172293457f8b9114bd034654c80410416276c0fd8029000a000436c86f30dda293454880b9804e27dc0ee8a6f018a26fc0718b1d15e2297a04fc09b00f6009c4fb8a990082082c4ed8211042607ec014800500020fcc5378b5f1a42012c59680eb137e010c2c5858f105a06243218a8714fa02e4050892701a22a4466c81dd013e031452f8aff149903463f485c108a610dc24d8529097d02e64fb8565014f055452f409b804e27dc54c80410416276c19b81fb000a1a4434486c90d7e2a745488cd903ba1a8c5c9821f0e4e2a8c154887d0f8501ee54c80410416276c108821300520014000802713ee29bc3ee87d30fb20b6469c831f1452162c2c78591105a2a1c03d8b5f01360514025407b866e2a6436c86ed00f62a4204dc9db01363364375852d08a6293204dc9f713b60cdc03d8a910a5a10e422a81e480f707743518abd05d61c9c551837d0b8d0106014800500022a6453780410fba1f6416d86d30dae1bcc37687b10ef21dec3b987ad152202e454e80eb07aa162c2c783290c72060c1a585c1083611241be8897154501060008a9914de007c017804101720f4c3bd80f701360caa020ca99000229bc00f802f024e0d244ed802713ee1de436a86d70db21bb43498a9100da077440482e10812103427d8c310d4500be34a86d70ef21dec005401f81d60f54195400192d6267401389f7153224dc537847908ee11c469c8a4d00562bec4ed83370dd6007c093832b10120d2c06b80eb0f76) (ReplayFast.packedGroup 6 0x21640608a811a922a5c72f8b6d152a28d4372851b06fe0bac3ce897303a21c9c35c8a8881830bc42d78a97193e26da05cc2db0406001204fc017015a000405c809f002e299c0008637017e0f9c103826f05e20cac51a8a970fb2217c4718857152a1e240538a928173299c2a38001150202e447e853d017e0f9c1038329069a26dc2e085890c82165c2f38a74817f0034239810a81730b6c101800706560c9c51a83c707c20d344358a211a7626da056c01700020264056809f91fa0b6c101800706560c9c51a83e1069a288404f89b6815b005c53380010a7e0274056864b0b1216b454083e9002e299c00082dd11d6154c4db8349146a2b6454b87f70b2e17942f384d714e902b6004846d0081027616e83e7040e202204cca67000214f4234858b057616c42d68a75136e055454040178002082c00b86f7011e026404e878d069e0fa4056832b16660b7455f846b129102b60008017011e082c37b8099013a1e341a783e90eee29ac677801f01ae063406f80e5135e0a4c369846b12920b6c5c08a2f014e29b405687f70d6902b62ce887117e6298a04ec0010416005c37b8099011e007c10c86d50da211ac3ea87dd0d2a1a444a48a6901360d3c1f3812317020cac428804f145e035c4d7809d14c621d44388a6b14da029e3958aba813b16745f9409b87d2039419540998f1624ca047c6f7041611c44068beb157e1b543ed802900ae05f200bc20b0a8e000400b8859003e023c04c885510a21f543ec86d70b0a0caa04cc20b0f1a015c1958b3306521f7c3ec82dd069a214c65389570b821942047c20b07ce0f5c1f481b1052a0104017808b0dae1e2c006807d80ee21a400a402f87d20f9c0d8829500821f74017401f90b2007c1f383d707d228bc08b834f10be1e2c31d81f2803f2164105801f14d61ddc04587d510a1007e42c820b10b621a44338a6d145e298c3fb8b6d000e214431e8120802f082c000801f147a005c517807d011e0fa4195818501be26bc0588098811f007c51e807d002e28bc10582190002023c1958323009e26bc07780b1012e0266176837d06fe2cd450c408f802e28bc2cc820b00020f1c1f083e714320d3c1bf878b011e1f3c348868914d22994370844712562ecc2a5889714d61c9c2f28bdf14d9023e2cc808b0dae1b4453584650db21bc453284470d4212143cd83f880fb005c5178599041600043ee87d905ba0b6c16c894914320dfc0458a6b0dca01f453682ed016226bc1a6808d011e0f9c04e878b0019023e105808b14d60ca409086d70da2214423286f110e229944b98a62811b0fa406f832881171ddc71e407d9c8e327455d8a6114d233bc39384b91009005e105800107ae001c00b8afb01320a4c50c87d900ba1ddc677812114d606345b68a6d00bf1cac710405d8da2214437a86f110e621e45358a6514da1a5c531401f8416000402182db000a06c41f38afb0002010c10582db000a06c41f3878d04fe1a5436b832b0b0a1ed43fb86d1024608d40e782530de20d9c00f8a7314ee313c5188a7914f61ca41bf8814803f0004021820b05b600140d883e70d2a1e3436b832b0b0a1ed43fb83b711d6007c4d480b11426371451c40438002010c16e805900b711dc01b405985ba1f7c3ee820b00f609cc55f86d70dea1dac3c5878d00ae042c2c7896300d223cc48680150c6e1ca41c68dca80af03ac09040438416151c000800500520f9c14a807b04e6010401786d30dae1b6437a878b001a240c479890d12560052020c2e10c920022017c6930fb6082c002802907ce0a541498651064e163c1a686370b8100ae002802907ce0a541f088630f16192436b82e10d262332014c00506562024090829300ae00ca00fc20b00020b6c34a800503620f9c19588eb0f1a1b5c2c287b50fee002c1db83950c4d002e72382ed016226f2002c3e9045900060138a6f153227dc00087df0a66046452f8211000a0c9c195832d001615fc0158041147628a41bf801f13b60d345cc89be803f009c4fb8a6f1532000408c82110fbe0014195800b005628ec2bf804114520dfc23883c7064e0cb429d8a7d0a6614f43eb87d10fb6304c548801f10b221a42588aa10eaa1bb43a88c6b1061007e1bf8a5f1c8e2f246c6805e80172a645378001023208443ef8005064e0cb419581b70a7629f42998a5f0fb625ac4ce802713ee24dc36b808d0b1a164400589bf0b620d2c1a685af149a28ec4ed8a870bce152c055832f0166110c706400b94de001454c8001023208443ef832b0fb61b5c046858d0b2214cc52f802713ee03c40588029149a002c03d80c0801703c453780051532000408c82110fbe0cac3ed86d7011a163429980290b82009c4fb8a5f01620a94193832d0fae276c1ad8c67003e0f3c205840d1522002c51484fd193e1a0c5518617078900a653780051532000408c82110fbe1f6c36983270a66297c29f8027101a1bcc1ad805d1541001654c8a6f00020464108853314be1f6c01389f701c6160c4df86d3000a293440686ef0116276a002ca9914de03ac00081190422160c0178aa10fb6009c4fb853314be038c4df80b10b3a1b5c06b805b152201ec54689da8003009c4fb8a9914de000451d8333000a00a407180eb01d226fc149805903f6084c105821100fa012c4ed8043124e161c284863f0c6a31dc665862914fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee53a804387162c1a017c3e707d20032015c00705b22884533842908e6004400b8a5700a6009c4f78001003e26dc19c808d0afa15e401585710146024c066815d032202041378d0f146900ae3ec80110852007c046857910a6215c4f789b7067211a402282d9144229142f2804300f62a04017802b152902362b78c55019901ee2d386131ad100be3d687b310de00bc11e4043803e26dc19c82d914421f6418f820706222c5c4ab8a8110ae214c0158a950f5a1ecc4378243005f36cc54b402b90b2169428d8bbd0cc62a5c0d088731469007e0718d15069a255c1038328800f005c00080270416010c015801f149e014c01787dd0fa61f6416e82db05b2022c4a48a1914d6108404d8a3d00f6119423a8429011a0d3c0d383e70f6a026436888510de2299400389af069a0ca4047864d014e17943048bbd14d9029e2b881030ad1023e336808e800f1b944aa8985124603c419c80ef000e28bc5ce876906fe37245e4408d805e0b6c0138001002e010c01582dd129201ec214820b0fba022c535809b147a0b6450c87d90fa6293c029801f02d60fa404689af06722e7405388570c5218f453185bf19ea02a62f28568814f10a421886e512aa2614491876b19de1b046b580a914ca0efc5bb872703a21c3c386879d05d6097c05340a98e522b9449c85670f3a029e12484e9115901ee0138001002e010c015820b005e1f740458a6b05b60b744a48a4f00a601ec13986d714ca29a43b5826281371bdc2358abe811b0d3404640998b220f9c3c687b50dae214423584291552023e3348568809f18ec713402f8086009c00080170056082c0d18a2f003e293c02787cf0faa1a44534802f0d2625243448a65011e0f8450c837f078e0ccc02982eb05da0d8c1fc81d10146047415480a1062e036c11d82390dee0112047c0010136014c19580db012204844d7885710a218a402e8a6d10e221bc5318a6b17521794067857080bb0e5444b404f804e000400b80430056293c029805914da082c0458a6b003e0e540478b45193a33ba017c017004e0004021802b149e014c00f8955130a248c10582190d2a00bc02c8a6d00ba0c9c003832b065a013c51783c707c20fa44d78a19069e139c0ca405d804e000400b80430056293c029869500b229b4105808b14d601741eb8317145e1804047c6f1011d01760138001002e010c0158a4f00a61a5402c8a6d0416022c5358afb145e017403d808f9296299202ec00f004e000400b80430056086463d804f01de01c457d8a2f149e014c34a805914da082c0458a6b0026007c23d86f7168a029c67740598fee100a017c00f00de0f9c0918b33009e03ba015c20b011e0164002802b001e1a540d8808b00e60f9c3c6812316662bec47586d70da208d42be85850b061bc40e787b5076e2154129824d0f9a1fdc445802f145a297452a8a59142e0dfc34e402f8c1e15b411580cc8057082c02c8005011e00a401583c707ce0f5c14a804100ba1b5c36a8693005e0a4c37a806d002a250458b8b1d10d20dfc6e58cb911fd01761f3829500821e2c02b884d001a163c299894480b3082c3ee82dd05b6016c36b878d05b60b743ef87dd04161b5c3c58057000e0aec085858f0b1625044658069128a18a431b85ab122a008c6e585fd0c19010e1058001004e279c02187dd05ba0b6c48084770dae1e3402b810a8087009c00089e7002e279402980a90416001456989f100860d5404582f90fee27cc4ef89f50e56216c02881b107ce2bec55589e080a3001401483e710920172021c0050d2a1a4c014890107ce0a5406940178002009c2a3801713ce27bc047820b00b2010c34a802f0051010e0008027002e279c4f780590416001402889e1011e278c054808b13e621a4372804303620f9c3c68b33168a1b5c378858313da2b4c49589f080bb0a5436b4059804e005c00089e713de01444f0820b011e1f7416e82db011624044f9847710d20162028c20b07ae0d240038b810132015c3ec885910a1005e0008027002e0cb43fa83330672014410580ad145e26bc1eb8007170202343ee87d902420172056c20b011e02644d480e3064e0b6c02c84771ae50266047820b073e0f5c5c0855305b6016423b867080a3005c19c8333065a151c000802714ce28d44db83d701c60eb42a988eb065209bc5d687d30fb20b6c3388099017e042c2148957148a06a44a18b6d032221dc54b8c53152a393c0888a89045208c435b40178002005c533805101c626dc2ce80ad013e2a5c06a80d115010356000801714ce014407189b70b3a02b404f8a97018202c40108bb11469030640180c081a302c42ce8bd6815b02c431b864115022fa453a409f94ce038c4db80b101ae00045b68a35013e343c510409f80022db451a859d14ce0f841788bf31501014600b8a67000202b404f801105ba14fc04e80d308fa03443248507152e0edc3fb8b6d1442215c51a83c700a1034e170864b0081034600b800114ce02b404f80d1150217dc42e801108fa192428383b7177a2882068c53f002218dc170858908fa16bc28389b71c4e0edc54b80c1993e288204fc017015a291453385470002027c03783e90c9602e447e82830a7a119421984290b12030419288eb069226dc2e08a3501620bc45d88a968183299c000864b07d216643e987d905b2215c4298a210ed6) (ReplayFast.packedGroup 6 0x2a54006886710e618844288a930bf6004c4db85a30dbe2a243f180170bca0d4441983b90ebd005e4c8895f125a17142e1865f023a129c252819703fa2ad46a68a208027038c1a58328801b001c4e9800114ce1924325808107ce1fdc3208a750c6e2a0401389ef066e28d400689b701c6026c00b85e714ae1f9458e8013011e11f200bc02713de000453386490c96020451a800d136e038c00389d30c6e2a04142864114ea18a419b8045002e295c3f28b1d012611f204dc37d06fe288416c837505360caa049c64114ea18a42e2811d04ee023e176896501462a2422c891280f721ac19785c50cbe19740a0816d1ae9005e4358337002d01563fb877f00a9011653380010c6e2a0451a886b0c92192c04082850c8229d4314802713de001c4e983370026295c00bc5950a960cbc05985c50b86197c32e84c102da13a423040138022299c00689b701c6000451a8641004e27bc00389d3066e1f942d5847f0146031c66e827705d9003653380010c6e2a0451a8629000e009c078835b1752000453386490c9602041f385531ac223f431b8a810b4621ac3fb864114ea18a400389d312be24b42f285e714ae014c3f2800d05b22884009832903f60a8c1fa8a9500fe0f2c0bd401393a6035c2bd85690ada11440518a8d148900363f2832500b215ec2178568800f00040138017000e27bc5338a5700a6003400986290c6e192c32486411502020453a83e7040e027447e82db11d6068c191832b136e28d4196857b008a2a5c3f28059039a24bc510837f175217946a5404590d6007e1ca8b068027003400b800714ae014c533802713de000468a8013003e29142d4802b0b0e162407580e901020b3c47e82db034628d40228a97072a01ec42b87cd0ffe0234549845904c101ee42f83950f121dfc03d8a92808b1fdc3f2805910ae02340e18299091e123411e401f801a001c53380010902007c038806f01d602e423e8282803f001c533801714ae34542408045002600340298001003e11f404082e1040e23f416d81a3011e1fdc72f805915ba215c0e18701053208f2047c00714ce005c52b881f0b4e2a0451a886b00a60b840098001011e200c21a401f8026009c00389ef14ce005c52b800d00a600041a38a93003e2c5c2d382f101d2161c54b88fd0a0e0b6c101827f10aa0edc0d1813d10b221d451a827700f7327454a401f8026001c0008a81003e216442e88530fee2a5a00fc007150200040098347152601cc533801714ae0034029801f14420b6440183b710a61dac283877d00822a5447e86e50a36080c0d1888b15ba1e743948a88803f001c0008013068e2a4c01389ef14ce005c52b8d15136e007c54a807b146a2db402f8a9680f70ce43728b9d06ba0d1c54984e703422f2469d8d31086a2f2c1e4885708c21dac6b5401f94ce1df4562827f00f62a5a009c027000e27bc533801714ae34544db8001078e0f841eb8a21146a007c0038a67002e295c68a89b700a600041f483e70102139c1eb8a3507c228841e3802713de0ce44c8895f125a161c49e80131502013c54b885f032900ae2d48770801b005c0038a5714ce009c4f78001005600341e383e107ce0f5c5108957146a345440f89b7003f169c540801390d634ea006c02b002e001c52b8a67004e27bc000800d0fee200c4008a97144229d41c5801f103e169c009401f800e000400687f7152e009c4f7880314420e2c4008a7514ce18dc009ca8110ba2c1a006c001000e299c00b8a57003e024c51a83490042003454b887316da029c325895707720afc0d9841c801b001c0008a67012628d41a4802713de005c52b801f136e0ce40088053001a255c103826f057e068c1cf857b0fa628840468af308a207440228238801b00040038a670136009c4f7801714ae024c51a800d00422a04015801100a6163c42b80eb04822a5440b8815193a17ac39b8a9314ea2584544400d80420d2400f801306fa029c54b838b14420b641cf817316560ddc10380eb1916255c006841510ae1e1c162825a814f00843f2887316da20cc20c864b061d024e013800713de0004533801714ae007c4db802b00a6264449680a705e21f9454085a310d60684049858f10ae207c72f80d70ed616a454a8a450dca146c3d1879d0662198c15a8727184a17945df8ac306fa0332049c017000e295c3f2801100a6299c01389ef0002192c32080ad04ee024c09e81371802186c2178570815b26dc533864114ea18a40d0886b0b461f9419c80531ace197c2f285ed019e0bb417580a303be02b42b840cf932224b45df80cd86721084029895f125a0bb46dc82eb01462b3c2b881d7015b115454440a787e6001c0008a67002e295c00f89b7005600440298a970136023c31486370c822a0453a85a303c1023e2c7885710a6207c07585a70482222a015c421002e001c52b899112be24b4533802713de00042398469148a00bc00f89b7067200ac3e687d30fd21f945448a970dc2026c04c8a210a2a371c6518bbf014e215c0568a35072a36e404782ea815b0d245c08b2b01d617ea053c473005e16144ab82070655026e42c885d194e2a0204cc38b0dc20ce428a8dc7173a2bcc6dc898c811f075c567402b804e001c4f7800114ce005c52b8473005e007c21984290022014c015808d00b21f842d38a9710062004540885d1442)) (q (ReplayFast.packedGroup 6 0x313c5098a270bde1c6200ac6d910b21644588842100021ffc40088030fee003400a86ef0dda02d42e0845500420064015cc4f144628944498a1c8043259c54f8a85137a146c68d80c5151a239c0e980a5112100663eb87cd07162ef417685e51af5005603c801514e6287c53f8043151d005658881dd05d6088435386a302ee133449d88e5002a269c55e89bc802b2e4401d844a8027004c3258649002a211442080170b261f7403140178c96192400b821300321f7416d805b0dad0066109832b00521614107401785ba00241098808802b004c324864b002a03a416e800907ce237200ac0130c92192c00a885111aa0f841f383d70ba600bc43181b100c601dc3448ce911e5005600986410c92192c31b86290ed61e343bb8781109a069c2fd89570b2606c46ac88b9002a372c3ee83f1121a219c36986df11e61bbc4818c2d0a361794602879d0c1a1c9c0fc40138032005c42787770025006600782e100320f9c1f4829480330b8416e88570d9a202200bc01710ae1ed402b8b3300b6163c08587df006a0caa00bc3e707d2210c0d88295002e01b434980bf06421b5a00bc7bb047d004e0098b431692214c0178ced078e0f841f383e90ba6218c0d8800900ee23846c68014802721645a18b4910a6213c01783e707d21ddc0d8800900f90036000802714ce00340098017152e006454a802b0042216442f8b49146900ae2f287cd100229d42f585ef1502295c43a8d15162e169c6ee80e91b4e1a02010c019152a005c54b8013001a299c0038001004e0084471885710a62a043bf877d10ee17dc0408a5701d634541ad8baa8043003400985e50002299c00b8a9700322a5401f8a750a76177408e802713de0084549802b10220f1c1f08363144100fe2f585ef1502295c43a88e3162e213c1f480e9048100ae29d85d9094600ac10d885680570f847108a20804317943ba8857109e0f9c1f4887501022a042f58a750a7600fa00cc017152e004c2f2800d004e27bc00389d314ce000442d8019005628d40108a810bd617dc53a8a57100214ec2ec827f09461dac022837d07162044510870d02e61c6c54940458a0614ec4008c9d102a2a4c39b871709721e2454480810fd2135c3f082db00d1008601088030ffe288402f8a928057000401389ef000e274c19b8017152e216c00c8795002600344c8892d14ce0fcc1ca82b707f20ffc64e8abb073605c40a58a93099e1ffc1a388a110ae214c46287891116020432980eb016e2eac078835a80330f1c1f083d7144233fc51a4017801a009c4f7800713a600045b68a35002e2a544348019078e0f840494019801a00045b68a35000e274c00b8a95056e21a437387f70026179401389ef066e26444968a6705e2215c540876b065e11743cf84c70cb2146c39383ff148a0df41c98837158622843f18a5711362a240ee8b910031004e006800100562a5c0098a95002f397c1f3808e80270274006800100562a5c5b68a3501362a040228a67002629d429d802713de001c4e98337056e256c1fc83ff136e05c468980170b6230b4522409d801a00040158a9716da28d4533801314ea14ec400802713de001c4e9833706fa09dc1bf8a2105b20edc14f81310102141c281858f0bb2027c3048a5680570004006809b150201140098a751002009c4f7802b146a0f5c5a48877152a2ef440b8b9514420df454982d906ee0a7c1a38131010100ae000800d013600ac540409b8002004c53a8801001a009c4f78a67004228d404d809d0e322a5a04ec53b10020bc43038e270f2e0f9c2ec85030101026e05381be8027003401389ef000e274c19b8a670002004c540809d10b2026c4db80a7152e217c42d8a35152a0f5c010846710aa03043be8a57010203ac58b40a785e22db41f38a35011e21a454a409d80262a04006802713de001c4e9833714ce000404e8a9705e22db41e383e107ce28d4510808f1b1a2a5204ec0131502299c01389ef00022ef438c8a21146a200c010409b81c616bc64a858d194e213c1f4893c802700040068045002618b43158017013628d41eb8a67000e009c4f7809d06da26dc0aa8bbd1902295c510805305b2200c5a48877152a2e5439b8a9315121fa462e409d850a119c54a839d19020e6c39e846081370004006802b808a009c38c89ee802f00040068045004e27bc00389d3066e257c4968a970fee2db451a8017050a0f9c72f8857152a1dac15b832f08ba35d432a839307fd005e0068001152e2db451a87f7008a299c00b802713de001c4e9808f152a00ac42b83b7078e024e67f8a2080570cdc54a86e7065e0adc4c8895f125a299c3b5845d0f3e146432a851b07fe0ff452283931aea229c14688f7043e077417387450a9e1c2c52b878f00a600aa022c85d10d62a5c5b68a348027299c0068017004e27bc0008045002626da047ce5f158a0fa4040401380262a5c32f8b6d034228d2022ca67001a005c01389ef000e274c19b899112be24b40008d1514ae004c2a780ab0a9617142e18a970cbe19740a184c5023a05b42128b6d146a09dc1978d51177e230c09240178b22168c1808d64801b009c4f78a67000218a431b8641150229d40068a9710ba17ac009c817177a17141be8a21023a2cd2006c00114ce1924325808107ce0a143208a750c6e2a04314802713de001c4e987f700aa) (q (ReplayFast.packedGroup 6 0x1c4e58a6b0dce000400580130c5200a45368e0714ca1a240108a63002a008c0298a4f005e28f403386470a8a0062011c005004e279c00389cb14d61b9c000800d0016004c314802914da381c532802114c600540118a4f005628f4017c51b182a1e442f38a2f10e6182a015c6890fc61bbc3f082dd1235008e00380051396009c4f38001001a002c53586e70c5200a45368021002a00ac01786a314ca1a2402c82dd05b60b640118a1908aa2f246658a2f069e21cc1d1402f8fca272c4f381d103ba2994344805905ba0b6c0118455199614b435c834f005e1bbc3b0875f0312060c42885bf0a9a031c414816880571f9400380051396009c4f383370002003453586e70042298c01a81dd14ca1a240158059147a0b7416d8c2d004617946a740358fca1a8c1778a6501461a242b7805908aa0b7416d8022805300140108a63000200340058013004e279c0148e21102a320450c837d14c20b644448645069d00a64058021002a0014000800d0016004c01389e700e601bc10983e70c9a21444458e21102a28641be82d9073e2cd4195834b026603ba010c015000e00144e58a6b000200340058013004e279c01080290c760d3c10983e710a221c443c8a6d145e2aec016c7270e561cdc5348a650d2209cc38e86d1086203ca014c84f10ae0edc43c83c7143233fc517402187d218f442b4015800e00144e58a6b0dce002c00680010ed61e2c3c68cef069e0fa400a8853004221c443c8a6d057a28ba010c00514d60054000800d0f1a1e2c1a7816b19de1dac00389cb0dce002c009802713ce25544c2892314c600845b68a6d0e5600a2015c7e90d121bbc4304029873a0e6c699402180160004002800d0f1a1e2c1a783e914d600544298cef0ed6001c4e5802713ce28bc44580170dbe299400c82db04222ccc19180df06b5006600686ef0fc61a240058005000e009c00c852d14c2114c6b68068803300343448018802b0004002800d0f1a1e2c1a783e919de1dac00389cb0016004c01389e70c8e18f40c68a6114c62ccc4498a6d002a28bc36f8a650d12005c00cc6ef0031005e5318a3d0a36117200ac00d000200143c6878b069e0fa40c68b330c7a191c53081890c5233bc3b580071396002c009802713ce07f450c80150d86005c36f86c914ca00660028a63000e009c3f1852d087211645278aa51785005e53186e7147a146c36f879d185a299439385e50fc60d4200ac00d000200143c6878b069e0fa40c68b330c7a298c3238a6102d633bc3b5800713961b9c0058013004e279c19b8955130a248c19583290fa61f7c16e834b00d226bc36f81551a3e2e745328a4f1a661154393808d045e16fa009c85900261e2c3c68777069e29ac1f4886710a618f4531401390b2214442783e707ae0fa408b863b069d002e002800d00021f543ec87f714da004c425883d108e002c080885b10be298c5358a2f0c7618f41a7815702461b5c1958b6506961f2a005c027000a279c000880314321fdc536838b0ffe29a4006800b0002004c42387d5001a1b4436782130a0a018c31e80168027001400087ff14d2200c50c87f714da009c4f3800d00261ddc535872b10b63882009c0130002215442c80050002005c43a801514d5005e013800513ce00044018a190fee29b41c58801049d0056013800513ce00044018a190fee29b41c587ff193a29a2009c027000a279c000880314321fdc536838b0ffe29a43ea8007001a0f9c1eb83e9109220fc517834f04ae004c36784f9005a057a009c38b0017225c64e8a650dda29aa002c00d000e000401380130faa1f5c3ec8005001600541f383e91092089c0d8832100a1005642a805706560724065400b8faa192c324884b108e005c03140058002009c003800d00261ffc40088030fee1f6442c883f107a20ec002800b042604ac041810906561194238857d065a1b64071835b04b221e44d580b5002a00644ec40158ffe200440187d70f9a00ac00a8bbd071617946a58698802b1ffc40089f113d227ac2f58014803326f454f8cc5150900160008027000e0034009883d107e21643ff880110061fdc3ec87d70f9a1f54075800516663254192858f03f61b142c8846508ee11c400c802113b21c8c5138a4b00522f240628d2d147100a652589d903a20774547852d15d610e468a8487007626f2010c0270002001c00680130fee200c40087ff10b220fc41e80eb003200846278a2300521c645ca8a1304b22892014c5ef0bd6285c58b8a1c8043009c0008007001a004c3fb880310021ffc42c883f107a03ac3ec8325065a1f5c2c78019000a1b143e687d507162ef4710872700422a2c56b86b28043096443a835b1a2a1a6200cc9f113be27a44fa80150bde17ac4f28b1713d5002e0138001000e0034009883b107a20fc42c87ff1002200c3fb87d90fae1f540d88063052a00a427380410b1e161c36781fb006a035c071800b13e2277c4f489f5002a17bc2f589e50b4e27aa00acb27172a278412c89f28017001c00583371b51002e42c8001004e001c00680131002200c3fb800b134227144e689d9193e0e2c4e48b070b4e273a005c001004e001c00680130ffe200440187f7002a21d443c85ad0b4e002c54f8a39046626f2005c0270002001c00680130fee200c42c80190ffe200413c838b1462002c5164019942e) (ReplayFast.packedGroup 6 0x44a38977122e179c254402b8002282400f8691002a27740028a011422001c66f8aba803f000400a89dd001600145038a09140228443bb8d4301161b4436b89fd13861b6423b81dd15e20bac67489ff13f2014c16f839500b2283a00ac001142228243bb8a01002a00ac2f2801f140a18dc43a8c65109e215450787cd1002280c2f789ff077a2c5c6ee8681031603f445e402b80022824500801514221ddc0028a07000e008c502863710ea31944478a0f004f2b3450540238002282401486d7140e008c0138a0280531a54349893e804f00045038a1114022824238805b13fa1a5416a859f17f227fc02987ed00b22b4c5078cdf1901008e0008a1114022824400853b004211c402d89fd0d2a0b542cf87e10fda2fe44ff401f8eee007c50188010c82319450785f713fe1fb4010805b0d2a0b541aa40218dae0a4c15d401f8bce17ac4ff8a0f0fee007a00ac001141228045088777002e1b5c36a87d50de627f400a86290c6e19045028a030032179c2f589ff141e007e437827480330b5c0008a010a7e2ea42e289a5023a02ec06e80a0802f0b5c0008a010a7e2824508847113fa005431486370c8216142bc8a051406005c5d485c5134a047405d80a0802f17942f389ff0fda2bba00ac001000a281c3708a09140228440038c65141e004c4d285a5002a27fc2238bb30a96337c44785f710ea281200ac2d70002280429f8a07142228243f680c315a6282c66f8bcf1599004e0008a010a7e03742c485910b5616bc4ff84ed1409002e1f98001142228243bb8a01065a0ccc19e82e913ba270c37a800b0da21b543e787d50fb61f7434a805b017603740508309060e07bc0ac801318ca215c1b583c0802718dc3258579036a0452005c001067a270c19989dd07e60ba45088a0114120824102800b0fb61f7434986cb127e02ec06e80a10b1e0624006c6490095002e000833d1386282410282090dea0ccc4ee83f305d2280450880070eee1b3c14a805b0c962b54070853f01760b5c63289f90b12028450783850b5616bc09783a8800b00045048a011422001c3bb86890dda1b443678477000a0cb4199833d13ba270c270820505ae24fa003c85f10d6283c502863718c900160008a0914021a243768b5f14221ddc3688d5f13fa251c4bb8917000a18a431b864b0c822814031804d1406167c1428055141e17ac32f8813102e06641368148800b00045048a010d121bb45af8a110eee1b446328a0f000a013442b827f10aa200c501887513f20a045024005800228045048a110eee1a2437686cf08ee1b446af83f3000a24fc10281c7037a001c4ee87eb0bae2bac359835906ae014c3ac85ab0e860c2a003c0011402284450487771abe1a2437686d10d9e11dc002893f037a2b544fc8c65141e001c3f486b30e4e2aea003c9ff15d61f3442788751c7e2812002c001141228446328a0f0eee280456a89f9070a01bc34486ed0d9e11dc3688d5f001e14fc07382150b12001c4ee8005140a0ef417685af13fe02c44d240078dda1a243f58c0f03e20b5c57582c10ac6235a002c001142228243bb8a010d121bb45af83670ff22b544fc864b18ca283c1c286cf08ee1b44102893f0a7e039c2c48d5f05d60bb40e880a3000e001442b40078f9a1f6446b82c0800b039c29f83c7030e32e405089a50fa616ac5754001804e0004003800d000a279c4e5800b002600543bb80171cb228bc00c802110a221bc43a8a6d14c6008c53286ed0da21b3c1098505069e191c00f8a608047009c00289e70002002c00a800d0eee396451780071396005c00c802110a221bc536839512c900863bb83e107ce0fa450c834f0a0a1b3c3768ce914c90066013800513ce001c4e5800d0d1229940ee86e30d2229a43e78017000200543bb800b00260cdc35187270e6229b44378be510a20df41e383e707d20fe41a782a909f61f1a00bc001001a00543bb80050016004c01389e7109e319443b8a6d145e005c348868914d201745324017800a000400680150eee0edc50c8c6514da001c4e5802713ce0cdc00b8abd14c9005e00380051396003400080150eee002c42b83e707d20d3c01389e7076e28646328a6d0716213c43b8a2f078e004c19b86ed00ce1b3c23a8abb07f21c9c1548bd4802b0004002800b000e272c01389e7002a008400b8857076e0f1c1eb890a802f008400a800514d6002c00680070002009c0118727002e299439b872914da29a4348871f0e3a140400c864d069e12e410983e71242094c03582dd06560c8c06d835a80330034002802314d6005c532872914d21a4400a800b0e4e1c7439b8a6d004e279c00389cb03ba1b9c19b800107d206344288b3310e628bc15b821f03f61b5c195843105ba188a00bc0230e4e18a4002802114c600545358001001a002c344801714da1cac534871d0946140401682130096191c1b78a60802f0034344869b004200543f180170dde1b4410982110032019a00bc80b00461c9c31480050042298c00389cb14d60004006800b0026009c4f3833712aa26144918a3d1552146c61686610bca052c2678351106e28bc1be82b7002e0cbc0cc83f9177e012414888f911561db43a24023800a00845318015000e272c53586e70002003401389e7005229b47038a650d12008c10989210da228bc37786fc80470034002802713ce)))) (q (q (ReplayFast.packedGroup 6 0x2413f8a030bd60014506885b172a30b4505862900371ffc42b4019800228045088a09124a283c0028a0d10b6323450340118002001450689c314222804504878d001209fc5018285128e245c434802b0036281c00f87f710e2215c5028629005e00444fc803f13fe16542f3807b13ba0bcc00c829b004500fe37382b7113e27f4238820f00fe26942d8807300a61f940038029127e1b5c228829b1af2315421b84d511a212fa008c001142228243c68a01000a28344e186e7067a0adc015801f10e2281400d87f7005e227c4fe886900fe269400488570c52281c13f8a03050a251c48b835d0022282c15b8247023e1e4439a83fc80231a4443887f70f1a11c42d886d7041e0a6c38f8725092e208c41487530a62004429e842b15a60a3c24c82e3020a03fc639402f940e1e3450687270e52282c348871f004a0a6c4fc86d708e200fa00fc0010056006c5038005141a283c39b801e805700040028a0d10d200245088a090f1a009e4288ba506d21fdc01789f8803700045008a1114121e346af89fd000a283415b86e70012006c00f8871113e281200fc001000a283443483f300122844504878d1402222c50786370056215a00dc3f3141a006c4458a0f0c6e1cac42b87ff1415006e19e87f710e21f8c42b8a050c52146c22e8c2d0bca134a004c001142228243c68285000a28344a38977122e28041e382a107b20f8c4fd89f910d20024422883f0036270c19e86e7056e007c4fe803108ca00fc0138a0f1c4e1f8c502851b0b3e1e4422e848507fa38a44bc84cd09a606645df85e5115613d46164027800200145068385004d00fe4e18a0d140e1c2436887db0d2200a45058729000e28144388a0f070a1a72018c6d70daa1a24384401f88e2357c36b8273140e1f6c01484b714162814394800680370a840008a1114121e34500801b00022844504878d001221141e382a107b20f8c4fc883f0026281c0188a0f1c4e28140028a0d13f621a414e8285128e25dc48b8a010a36167c0208447088a00fc1c1837f07022efc44a89dd11e2007c4d281a10cc61984301862d0c5622aa020c001000a283436d8a090d422f1c3938a0b0d221c7a01fc001000a28344fd8869140210e422389ff0fca00d41fd81a1134a007c4898c9913b900d64fd833305d2007c4ee40318002001450689fb10d21cdc55540138d121bc43684009800200145068a1107b227ec43483e313f20a7415083c714121e3450080090da21b5c0098a050c6e316c447802f941e00b60948a0a804f21a419e8d06802700045048a0108e227f423286d913f60014506851b0b3e004c199833d05d227744e186f1140e121400fc439088e27fc00bc053019216ac3f6856e802700045048a0108e227f42cf8005141a146c23286d910d2284424284390026281c37889c3056e1e4467f83f90e4e27741be83850fd62c345074013800200145068a09140211c44fe851b08ca21a4508869b0f3227fc0298013002e283a009cc5b0fca18a42bc80a9185900260008a1107c627e41ec89fb05420f1c504878d00de00145068a010f9e1f543ed87dd0d221a24014884f1416281c31486370c821ca45028a03000e270c0098009003727f400ac47105ed004e4fd832d06660ba44ee80dd01760c1c0508159027100260008005141a1b6c0448869003627745e38bc5003210e44ff85e516a9001e36d82b700fe269406e828f113e27f2002c001142228045048777000a27ec43b80070faa2d0c42883a307b21fe2003c00114022844504800513f6249450788770eee001c12c8467111e37a41ed87f91416089c23c8b5f0dae161c37a86ed042a281c00780ed0b5e16ac50289ff10ba236a003c0011402284450487771a8600144fd88770c6e192c3248641140a1fe450183d9058621441b487cd000e1bb426c8b66800f00045058a01142228244fd8925141e17ac42e8acd140d00160008a1114121ddc5008007000a002400986370c961924320800d140a0134501829b00aa283c00f80151901007e2f58001140e28243488026802700240008a1114121ddc009801f0faa1a5442b82a10429007e0098001141228446328a0f0012001450080070eee007c10a82a10536215c00a802b90062aac4fc401f800228045088a090eee31945078009000a001c0e381c5002a2aec4ee8aab102627e4401884f10ea28142fb89ff0fda0d5200bcaab002b1c9c63f8cde802700045048a1118ca283c0048005140e28040038777128e25dc48b86f5040a005456a89f9070a007c29f80e70b1e119423886cb002e27f44ee8013134a026440a843d0e4e337c21387ff1ac5007e014805b0d9d005600480011412081410486f5142231945078015000a281c500800700960a545af8d210f9e1f6c3ee80291416337c2c780911726205455d81d106fa0c2c4ee4015801200040028a071412280450880070db21b8c37089c313fa082423880311a422814505800b13fe003463288db141d0036325800c8017173457f864b0c921aba004c001000a281c5088a090eee280400486d90dc21b5423889fc8013000400a89dd1422007c3ea8a090eee00ac507886f10a200a45008c650c92192c00483e313f20f1c3208a030c6e281431480890d22282c0058005140e001c00dc37f005a00044a38977122e12a42b382ed071234ec2f4801a805b) (ReplayFast.packedGroup 6 0x1fe43258015005200045008a09000627f4238800914221e2c3fc864b002a1dac00386f70022282c4fd8005141a2034102893f0a7a042c07089a5003a098c503401d800228440048a09140211c408580d7001627fc2ca8453181e2fcc4ee40178dee004450584710e4e1ca43958a07141e1a246af87e3101a1e2c2fd86b1001a0814229893f002b14fc073858e80231a443c08b40800f00045048a011422002400189fd001627fc2388005141a27ec43489c30dce0adc0088a07000e08540e28695002a1c9c39b8729141e282c3fb8064802b00040028a0d13861b9c4fd8869141228045088009000627f400589ff067a0adc2388011140e001c0fd82230072003432987910f3e1a84286876b0872009c24c83c70b6201fc4d240078002001450686e710d2165415b894712ee245c5088a01141209cc5058729178e1ccc35187910f3e11040ea876b0ede1b5c3ed80290112001c00e889100ea17e2008c4710d12357c377876b0f021b4c3cf8a0b042a1c9c39581bd141e1f8c35940038ca600040028a0d13f621a44a38977122e28445008a0909021b9428d859f0006281c34480110fa214cc29f853b0a7a27fc49f8a03036e179c00989c3067a33f4393854b0a9e11743318c2d0872051c3b581990c5213d435c802703a207b41e3828b13ba25e421f40138d121bc40f38aea802300040018a070b3e0014506851b0dca194c4fd8869001228445008a090022119423c87f90c96004c507888b111e282c3958cfd13862aec24289dd0872303a009c4790ff2192c23b84650d12283437289fb10d21fdc3f187e105be27e40098027078e121421c80150de2270c67f89dd05ae0b5402d40158d121b4435b803d03a207c45e489dc8027119434486e513f621a43b586c10f3a206424240118b3e283428d86e50ca627ec434894712ee245c00887f902d6192c2c780d701c206140c589a505d2009c0d0876b0f02282c6b587a30f3a03d43318661056a0abc395814f0bca22845078b1b156a18ac50140118d121e2c32480270dae1b3c2c786f90de2200c5ab8215007a2b72001c00113f600240028a0d142228045048011065a0ccc19e82e9006a27744e180030bca004c4ff8e4f0bce283c50187f70fce14ec32085dd0bb200542c780e10d5e025c09084b30042081449f40158a7611e423b87f909ae00a4660893e8027014c2d58958800700044e1859f000a28343728a011882283c5fc89ff00a61f9c2d58017019215b426f854d000607bc18140118b3e00040028a0d0a361b944fd88690012280450480110872111c22289ff00a6004c61686630c5206844d285ab0b0e162423c80e10d5d004e28d8a110bca004c44f82b5055e00543f687e513ba2aec50740158bca251c4bb89170ad215c42d580a3134a068407a866102f2220c4558899177e23d42f6862e80271c9c39b8729141e282c3fb87e50d221e0438f8ac3012a2b4a008c001000a283437289fb10d2167c34d851b090200244bb89171422280450486a1178e121424587270e6e1ce439d8a0b08ca283c3ff86910f021c7c13986cf001a1c2442b8219078e004c1fd866306fa1794008883714061f443e982550f2e0faa009c19f03422272008c5e50bce27fc0298ac3012a0162004c001000a28345088a0114121e34004827f140600441048013140e1b6c00a89fd004a27ec434802b140a146c2cf80270c52007c507865d0cc217942f381a113fe269402987e50b5615b42b480bd087200a45ac8484803f00045048a0114221e340088209002a27f4015801f1409009e42a88570fee222a012c00900022844504878d140200940178a04804b00045048011041228443c68005141a004c5038a01124a283c39b885b001209fc011cc81140500460008a1114121e340028a0d140200ac502801113f6249450780250e6e1cac5038a0b1abe1ffc01189fc804b00045088a0114121e34004827f140600ac502801113f624945078005141a219c640401180020014506802b140a219c0048a1114121e340138001000a28344e182b707e600ac50286e714222804504878d001209fc501888b0fee215c314801114161a4401287271046209c44f89fd08e209cc14d84970e4a10ac2518d7913fe179c2e140258d221fdc3c6871f0e3a009414d86d10dae11c42bf88250e1213543f18ca115a60c34635401180022844504878d00121fdc42b8629000a28344e182b70056281443386e7140209fc5018285128e25dc48b8011140e357c4fe851b0b3e227c396872f08ba30b4330876d0bda3802008c001142228243c680090fee215c314880b000a28344e182b7067a00ac502886700221b9c500827f14060a144a38977122e1ca43c88519007e1a8c36f81db005a06641e583ff0cbe054415c402d8a2635d4030811f005900fe0008005141a00ac502851313860adc19e8867002228445008a090f1a002413f8a03050a251c4bb86570cb617141ff817506be19d2016c8df079900ae0008005141a00245088a090f1a280431b82f110aa215c507885910f2200c3ff89fb005a27e2008c00900022844504878d140200444fd802b005f18dc43c8854805700045008a11141200444fd8925141e1e34004827f1406281400c8d5f003e27f2011c00114222804504878d001209fc50185eb000a387c506401f800228445008a090f1a)) (q (ReplayFast.packedGroup 6 0x62c58b8a04802300440028a0d14020024508800b1412001c4ff85cd13fa1b940298013077a1a8440984390151004e508800f801e2004011400f801a284450080090016282400389ff0b9a27f4002800f14190046006800914022844005800713fe001450687cd0fa61f943f68a0f13ba216c39b894b1026205471089fb06fa27e41ed83771b7e04c450285eb1405003e37280030a360f6c35d879c801b00145068a01001228440058a09000e27fc02987f908f2005440f858f0006219c2d58925010e003c5078a070e6e00343e6855f1716008a006c005141a28045088a090012002c00389ff0ff211e400a8003124a283c029858f103e16ac0078a070e6e2e1c043886715a6282c5668c810bca280c40089188017192432587f8800f28440028a0d14022824004800b08e211e43fc801107ca0f6c0c089f913f6000c4348a05000e14ec2ba8a0309b621c438a8a0e800f00245008a09001611e43fc8a1100220f6c0018a05000a28344fd886907ca27e40c3847113fa11dc2a38007001a281c0098a0f1c4e1fdc36080170fc62bac68589dc802f1fac3f082d505ae00da009c01f164d00465048a01000a28345088019141e216c00880130ffe20045058b791405004e42b8dbf0f0228145a88a0a802300145068019141e216c00b8a091402002c23889fd0dca11dc2a38a1113f6000c50280110b5e2cf42c48c9514061f4429f88570bde016c3b58781183e282c503872b002612ac4e14011800628140028a0d0032283c5048a01001611c44fe8599001211e43fc847714222694003800d140e0084058801113ba00dc3f5853f05ae00743f08801140500862a78e450bca280c29d827f100236043b587810946282c395870c8033284450080191411005e0048a011412002c23c87f91422062c00b8a0f00330bc449280031409005e0048a011412002c23c87f901c2039c01484770afa160c3288185031611c44fe8599000a2834508885b003e307c503854f002326942a380a3016227743f582d503da004c575813506161b041ac841310a9002e5088a011412002c4928a0f002e161c6c9858d0fb61f5c3ef853d0a7e14ec0198a03002203840908de90dae215c43c840d081e08140de83d1080e281400c89f9060a357c4ee8ceb008e3714051811a802328045088a090016249450780170b0e14ec50185ef0a7e16343eb8005141a216c00880ec802f00145068a01142228240058925141e216c00b8a070e6e009401082bb16c6280a012c5b11c9e27f2010ca010aee00145068a111412002c4928a0f002e281c39b885b010e204c00fc5e50bde37f45014017800a28345008a111412002c4928a0f10b6151c00480170aee0084043800f07b600946af801f10a900963b5878114161cac5ca870d0bca17bc25185db1405003e34480ed0242003c36786d70de20852010ca090d1216440028a0d10b628445008009128e25dc48b810701c2040c2d785b1024228144fe86cf0dae17dc3788215007a06dc09a89dd0a9617fc055839d0736383200bca090d1200145068a011422002c4928a0f10b6151c00482bb0b1e042c50187d10fae14fc49f85ef002e16bc2d88013008e00843fc801187b60042010ca010b1e14fc5088009021624fc3ef87d70fa228240058925141e00143c58b431b861b5c5ab840d080e103c0de89f9060a04444ee8ceb0146371200bc925141e0aec50185ef0b1e1f5c2a3801707b61fe43c58b431abe007e43c85c0802f2494507801190ae1e045ca8a0a8017151c5088005141a2804504800913f6000c0058a05005200442d685af13fa269417486e5002e281c00f858f02161f443ef893f0026270c1ac82b70076021411189dd03f60cd436b837f072a1e2c4fc8a0f0ff20f94178401f8006281450085af142215dc076808703160bc4507801d140620042e58852803b001450689fb10d2284450485ef1c8e2e7c5ca89dd1416253c3f58ad2802328240058029000628140028a0d13f621a42a38a11140200242c38d930b1a1f5c3ef853d0a7600cc501801d0022281c00f80e10f7604841b9804f0dae03fc0828a0f037a0c2439b8abb13b9007e0018a05000a28344fd886914222804076818b05e220e450740119412000c5028005141a27ec4348a1114021bbc6af80110242282c0c582f116f2283a00ec00b006606dc06b8547140228244fe8599002e281c00989c3003a03844d28359151a021405889dc803b001450689fd0dca27ec434859913860cf415b8017000628140058a11140228240048977122e1eec090804f1b8600c450783c703f617bc2ff8399072e087c5cf81e2802f0004001801513fe00345024015800228045088a050c6e0ef440f400d800228045088637000a28345048bc51766282c39b87811c4e283a005c001140228440018a050c6e001450680091412003c29f80150b1e161c3fc81210b5a0ef402789fd13fe283c00386d70d9e08543788e4f140d001e0008005141a1b9450486910d12282c4958a06800700040028a0d13f621a40048977122e28445008a090ca6000c4fe8471001627fc2ca80070dee00445058017003a1b546af8b41001a281c3ea87db0052213c01386db0b1e222c1e380d70df20374405835d134a0ba40d087330d4603d45f983fb179602bc15c401d80022824500800313fa11c40048a110f16) (q (ReplayFast.packedGroup 2 0x3a003c00914022844005800713fe004450387e9000a28340098a0f10b600340388a090b9a014c50283bd162e039c0c5817f0052136c43c89fb002a1cac50580178f02006a00acaab157627e44ee82d305f100460028a0d0026283c42d87370021004e006800914022844005800713fe282449280190006) (ReplayFast.packedGroup 1 0x1001200145048a01141a2844005800d0026283c42d800700060f6c00b8a0b0e56)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok455821 : (runProg 6 (evenMask 217) (s455821,get4 s455821 0) p455821).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h59 h60 h188
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s455821 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z3143 121),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z924 u27 27) u51 51),(R (R Z4067 u27 27) u43 43),(R (R Z924 u27 27) u51 51),(R (R Z924 u27 27) u51 51)⟩,Z1614,Z2348⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3310,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1102 70),(R Z4141 u51 51),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1799,Z2484⟩,⟨⟨Z556,Z3866,Z556,Z556⟩,Z1312,(R u71 Z1999 71),(R Z2694 u124 124)⟩,⟨⟨(R u71 Z720 71),Z3992,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1483,Z2209,Z2843⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3194,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z975 u148 148),(R Z4084 u51 51),(R Z975 u148 148),(R Z975 u148 148)⟩,Z1640,Z2378⟩,⟨⟨Z417,Z3373,Z417,Z417⟩,⟨(R u71 Z1153 71),(R Z4164 u63 63),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1851,(R (R (R Z2562 u49 49) u58 58) u178 178)⟩,⟨⟨Z596,Z3918,Z596,Z596⟩,Z1365,Z2037,Z2749⟩,⟨⟨Z758,Z4015,Z758,Z758⟩,Z1508,Z2241,(R Z2883 u184 184)⟩⟩,⟨⟨⟨Z164,Z3245,Z164,Z164⟩,⟨Z1002,Z4105,Z1002,Z1002⟩,Z1701,Z2420⟩,⟨⟨Z454,Z3425,Z454,Z454⟩,Z1196,(R u6 Z1912 6),Z2626⟩,⟨⟨(R u6 Z635 6),Z3946,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u60 Z1395 60),(R u121 Z2107 121),Z2770⟩,⟨⟨(R u65 Z826 65),Z4032,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1531,(R Z2275 u124 124),Z2906⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3278,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1067 6),(R Z4123 u43 43),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1744,(R Z2460 u176 176)⟩,⟨⟨Z507,Z3613,Z507,Z507⟩,(R u121 Z1261 121),(R u70 Z1950 70),(R u60 Z2661 60)⟩,⟨⟨(R u70 Z674 70),(R Z3968 u51 51),(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R (R Z1450 u25 25) u61 61) u157 157),Z2156,Z2797⟩,⟨⟨Z866,Z4050,Z866,Z866⟩,Z1573,Z2327,(R (R u121 Z2945 121) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z3150 121),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z931,(R (R Z4071 u27 27) u51 51),Z931,Z931⟩,Z1618,Z2361⟩,⟨⟨Z368,(R Z3315 u124 124),Z368,Z368⟩,⟨(R u7 Z1116 7),(R Z4147 u51 51),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1824 u164 164),(R u121 Z2516 121)⟩,⟨⟨Z566,Z3900,Z566,Z566⟩,Z1319,(R u71 Z2004 71),(R Z2699 u124 124)⟩,⟨⟨(R u71 Z727 71),Z3998,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1487,(R Z2219 u123 123),Z2847⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3199,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z980,(R Z4089 u63 63),Z980,Z980⟩,(R u65 Z1670 65),Z2382⟩,⟨⟨Z428,Z3380,Z428,Z428⟩,Z1163,Z1869,Z2579⟩,⟨⟨Z609,Z3924,Z609,Z609⟩,(R Z1373 u123 123),Z2049,Z2754⟩,⟨⟨Z771,Z4019,Z771,Z771⟩,Z1513,Z2251,Z2887⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3252,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1019,Z4109,Z1019,Z1019⟩,Z1710,Z2425⟩,⟨⟨Z463,Z3489,Z463,Z463⟩,Z1207,(R u6 Z1921 6),Z2633⟩,⟨⟨(R u6 Z647 6),(R Z3950 u27 27),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1406,Z2135,Z2781⟩,⟨⟨(R u65 Z834 65),Z4037,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1536,(R (R (R Z2302 u41 41) u61 61) u173 173),Z2910⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u60 Z3282 60),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1074 6),(R Z4127 u43 43),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1774,Z2464⟩,⟨⟨Z516,Z3645,Z516,Z516⟩,(R (R Z1290 u25 25) u154 154),(R u7 Z1962 7),Z2666⟩,⟨⟨Z682,Z3976,Z682,Z682⟩,Z1456,Z2164,Z2805⟩,⟨⟨Z876,Z4054,Z876,Z876⟩,Z1579,Z2331,(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3178,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z939,(R (R Z4076 u27 27) u63 63),Z939,Z939⟩,Z1624,Z2367⟩,⟨⟨(R u65 Z396 65),Z3319,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1130 7),(R Z4152 u63 63),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1831,(R u121 Z2525 121)⟩,⟨⟨Z574,Z3906,Z574,Z574⟩,Z1350,Z2017,(R (R (R Z2725 u49 49) u61 61) u181 181)⟩,⟨⟨Z735,(R Z4003 u51 51),Z735,Z735⟩,Z1492,Z2223,Z2856⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3206,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z987,Z4093,Z987,Z987⟩,(R u65 Z1679 65),Z2409⟩,⟨⟨Z437,Z3386,Z437,Z437⟩,Z1174,Z1884,Z2588⟩,⟨⟨Z622,Z3930,Z622,Z622⟩,Z1387,Z2061,Z2758⟩,⟨⟨Z786,Z4023,Z786,Z786⟩,Z1518,Z2258,Z2892⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3259 u123 123),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1041,Z4114,Z1041,Z1041⟩,Z1721,Z2434⟩,⟨⟨Z471,Z3501,Z471,Z471⟩,(R u121 Z1246 121),(R u70 Z1935 70),(R Z2642 u123 123)⟩,⟨⟨(R u6 Z653 6),Z3956,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1413,(R (R (R Z2141 u41 41) u58 58) u170 170),Z2787⟩,⟨⟨Z845,Z4041,Z845,Z845⟩,Z1564,Z2311,(R u121 Z2933 121)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3293,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1086 70),Z4132,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1780,Z2469⟩,⟨⟨Z527,Z3746,Z527,Z527⟩,Z1296,(R u7 Z1974 7),Z2677⟩,⟨⟨(R u7 Z694 7),Z3982,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1470,Z2168,(R (R Z2832 u51 51) u63 63)⟩,⟨⟨Z886,Z4058,Z886,Z886⟩,Z1586,Z2337,(R u60 (R u59 Z3057 59) 60)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z951,(R Z4080 u43 43),Z951,Z951⟩,Z1636,Z2372⟩,⟨⟨(R u65 Z408 65),Z3328,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1146 71),(R (R Z4157 u51 51) u63 63),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1847,(R u121 Z2532 121)⟩,⟨⟨Z578,(R Z3910 u27 27),Z578,Z578⟩,Z1356,Z2025,Z2739⟩,⟨⟨Z749,Z4011,Z749,Z749⟩,Z1497,(R u60 Z2237 60),Z2863⟩⟩,⟨⟨⟨Z141,Z3210,Z141,Z141⟩,⟨Z998,Z4100,Z998,Z998⟩,Z1693,Z2415⟩,⟨⟨Z446,Z3415,Z446,Z446⟩,Z1184,Z1895,Z2592⟩,⟨⟨(R Z630 u69 69),(R Z3938 u63 63),(R Z630 u69 69),(R Z630 u69 69)⟩,(R u60 Z1391 60),(R u121 Z2100 121),Z2765⟩,⟨⟨(R u1 Z795 1),Z4027,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1523,Z2267,Z2898⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3264,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z1051 u69 69),Z4118,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1733,Z2450⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3602,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,(R u121 Z1255 121),(R u70 Z1944 70),Z2647⟩,⟨⟨(R u70 Z667 70),Z3962,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1426 u124 124),Z2148,Z2792⟩,⟨⟨Z856,Z4046,Z856,Z856⟩,Z1569,Z2323,(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3300,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1095 70),Z4136,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1789,Z2480⟩,⟨⟨(R Z552 u140 140),Z3817,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1307,(R u71 Z1991 71),Z2685⟩,⟨⟨(R u7 Z704 7),(R Z3986 u27 27),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1479,Z2201,Z2838⟩,⟨⟨Z896,(R Z4063 u27 27),Z896,Z896⟩,(R Z1609 u160 160),Z2342,(R u121 Z3136 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z3144 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,(R Z4068 u27 27),Z926,Z926⟩,Z1615,Z2354⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3311 u124 124),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1103 70),Z4142,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1812,Z2485⟩,⟨⟨Z557,Z3868,Z557,Z557⟩,Z1316,(R u71 Z2000 71),(R Z2695 u124 124)⟩,⟨⟨(R u71 Z721 71),Z3994,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1484,Z2211,Z2844⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3195,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z976 u148 148),Z4085,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u1 Z1644 1),Z2379⟩,⟨⟨Z421,Z3375,Z421,Z421⟩,⟨(R u71 Z1155 71),(R Z4167 u63 63),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1852,(R (R (R Z2563 u49 49) u58 58) u178 178)⟩,⟨⟨Z599,(R Z3919 u43 43),Z599,Z599⟩,(R Z1370 u123 123),Z2042,Z2751⟩,⟨⟨Z760,Z4016,Z760,Z760⟩,Z1510,(R u60 Z2242 60),(R Z2884 u184 184)⟩⟩,⟨⟨⟨Z188,Z3246,Z188,Z188⟩,⟨Z1003,Z4106,Z1003,Z1003⟩,Z1704,Z2421⟩,⟨⟨Z457,Z3441,Z457,Z457⟩,Z1198,(R u6 Z1915 6),Z2627⟩,⟨⟨(R u6 Z638 6),Z3947,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1402,(R u121 Z2109 121),Z2771⟩,⟨⟨(R u65 Z828 65),(R Z4033 u27 27),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1532,(R (R (R Z2297 u41 41) u61 61) u173 173),Z2907⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3279,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1069 6),(R Z4124 u43 43),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1745,(R Z2461 u176 176)⟩,⟨⟨Z510,Z3632,Z510,Z510⟩,Z1263,(R u70 Z1951 70),(R u60 Z2662 60)⟩,⟨⟨(R u70 Z676 70),Z3970,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R (R Z1451 u25 25) u61 61) u157 157),Z2158,Z2802⟩,⟨⟨Z870,Z4051,Z870,Z870⟩,Z1575,Z2328,(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3158,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,(R Z4072 u27 27),Z933,Z933⟩,Z1619,Z2363⟩,⟨⟨(R u1 Z370 1),(R Z3316 u124 124),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1120 7),Z4148,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1825 u164 164),(R u121 Z2519 121)⟩,⟨⟨Z568,Z3901,Z568,Z568⟩,Z1320,Z2005,Z2700⟩,⟨⟨(R u71 Z729 71),Z4000,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1488,(R Z2220 u123 123),Z2849⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3200,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z983,Z4090,Z983,Z983⟩,(R u65 Z1673 65),Z2384⟩,⟨⟨Z431,Z3382,Z431,Z431⟩,Z1168,(R Z1874 u5 5),Z2580⟩,⟨⟨Z612,Z3926,Z612,Z612⟩,(R Z1374 u123 123),Z2054,Z2755⟩,⟨⟨Z777,Z4020,Z777,Z777⟩,Z1514,Z2253,Z2888⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3253,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1022,Z4111,Z1022,Z1022⟩,Z1715,Z2427⟩,⟨⟨Z466,Z3491,Z466,Z466⟩,Z1210,(R u6 Z1923 6),Z2636⟩,⟨⟨(R u6 Z648 6),Z3952,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1407,(R (R (R Z2138 u41 41) u58 58) u170 170),Z2782⟩,⟨⟨(R u65 Z835 65),(R Z4038 u43 43),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1537,Z2306,Z2911⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u60 Z3283 60),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1076 6),(R Z4128 u43 43),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1775,Z2466⟩,⟨⟨Z519,Z3661,Z519,Z519⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),(R u7 Z1965 7),(R u60 Z2667 60)⟩,⟨⟨Z686,(R Z3977 u63 63),Z686,Z686⟩,Z1457,Z2165,Z2806⟩,⟨⟨Z878,Z4055,Z878,Z878⟩,Z1581,Z2332,(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z3179 u58 58) u61 61) u190 190),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,Z4077,Z942,Z942⟩,Z1626,Z2368⟩,⟨⟨(R u65 Z399 65),Z3320,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1132 u151 151),(R Z4153 u51 51),(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1833,(R u121 Z2528 121)⟩,⟨⟨Z575,Z3907,Z575,Z575⟩,Z1351,Z2019,(R (R (R Z2726 u49 49) u61 61) u181 181)⟩,⟨⟨Z739,(R Z4004 u51 51),Z739,Z739⟩,Z1493,Z2234,Z2858⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3207,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z990,Z4095,Z990,Z990⟩,(R u65 Z1682 65),Z2411⟩,⟨⟨Z440,Z3388,Z440,Z440⟩,Z1176,Z1889,Z2589⟩,⟨⟨Z625,Z3932,Z625,Z625⟩,(R u60 Z1388 60),(R u121 Z2093 121),Z2759⟩,⟨⟨Z787,Z4024,Z787,Z787⟩,Z1519,Z2260,Z2894⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3260 u123 123),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1043,Z4115,Z1043,Z1043⟩,Z1722,Z2435⟩,⟨⟨Z472,Z3505,Z472,Z472⟩,(R u121 Z1249 121),(R u70 Z1938 70),(R Z2644 u123 123)⟩,⟨⟨(R Z656 u142 142),Z3958,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1415,(R (R Z2143 u58 58) u170 170),Z2788⟩,⟨⟨Z847,(R Z4042 u51 51),Z847,Z847⟩,Z1565,Z2313,(R u121 Z2934 121)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3294,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1089 70),Z4133,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1783,Z2470⟩,⟨⟨Z538,Z3756,Z538,Z538⟩,Z1300,(R u7 Z1976 7),Z2679⟩,⟨⟨(R u7 Z697 7),Z3983,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1475,Z2169,Z2833⟩,⟨⟨Z889,Z4059,Z889,Z889⟩,Z1587,Z2339,(R u60 (R u59 Z3058 59) 60)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3186,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z952,Z4081,Z952,Z952⟩,Z1637,Z2374⟩,⟨⟨(R u65 Z409 65),Z3352,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1148 71),Z4158,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1848,Z2541⟩,⟨⟨Z579,Z3912,Z579,Z579⟩,Z1359,Z2028,Z2742⟩,⟨⟨Z751,Z4012,Z751,Z751⟩,Z1499,Z2238,Z2875⟩⟩,⟨⟨⟨Z161,Z3239,Z161,Z161⟩,⟨Z999,(R Z4101 u63 63),Z999,Z999⟩,Z1695,Z2416⟩,⟨⟨Z450,Z3417,Z450,Z450⟩,Z1186,(R Z1900 u69 69),Z2593⟩,⟨⟨(R Z631 u69 69),Z3940,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1392,(R u121 Z2102 121),Z2766⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z4028,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1525,(R Z2270 u124 124),Z2899⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u60 Z3275 60),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1053 u69 69),Z4119,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1736,Z2453⟩,⟨⟨Z503,Z3609,Z503,Z503⟩,(R u121 Z1257 121),(R u70 Z1946 70),(R u60 Z2658 60)⟩,⟨⟨(R u70 Z668 70),Z3964,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1427 u124 124),Z2150,Z2793⟩,⟨⟨Z858,(R Z4047 u63 63),Z858,Z858⟩,Z1570,Z2324,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3304,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1097 70),Z4138,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1794,Z2481⟩,⟨⟨(R Z553 u140 140),Z3820,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1308,(R u71 Z1993 71),Z2686⟩,⟨⟨(R u7 Z706 7),Z3988,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1480,Z2203,Z2839⟩,⟨⟨Z898,(R Z4064 u27 27),Z898,Z898⟩,(R Z1610 u160 160),Z2343,(R u121 Z3137 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z3148 121),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z928,(R Z4069 u27 27),Z928,Z928⟩,Z1616,Z2356⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3312 u124 124),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1110,Z4145,Z1110,Z1110⟩,(R Z1820 u164 164),Z2486⟩,⟨⟨Z561,Z3897,Z561,Z561⟩,Z1317,(R u71 Z2002 71),(R Z2697 u124 124)⟩,⟨⟨(R u71 Z723 71),(R Z3995 u43 43),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1485,Z2214,Z2845⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3196,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z977 u148 148),Z4086,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u1 Z1647 1),Z2380⟩,⟨⟨Z424,Z3376,Z424,Z424⟩,(R u71 Z1156 71),Z1860,(R (R Z2564 u49 49) u178 178)⟩,⟨⟨(R Z601 u5 5),(R Z3920 u43 43),(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1371 u123 123),Z2043,Z2752⟩,⟨⟨Z761,(R Z4017 u27 27),Z761,Z761⟩,Z1511,(R u60 Z2243 60),(R Z2885 u184 184)⟩⟩,⟨⟨⟨Z189,Z3247,Z189,Z189⟩,⟨Z1004,(R Z4107 u51 51),Z1004,Z1004⟩,Z1705,Z2422⟩,⟨⟨Z459,Z3470,Z459,Z459⟩,Z1200,(R u6 Z1918 6),Z2630⟩,⟨⟨(R u6 Z641 6),Z3948,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1403,Z2112,Z2778⟩,⟨⟨(R u65 Z830 65),Z4034,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1533,(R (R (R Z2299 u41 41) u61 61) u173 173),Z2908⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3280,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1071 6),(R Z4125 u43 43),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1746,Z2462⟩,⟨⟨Z512,Z3635,Z512,Z512⟩,Z1269,Z1952,(R u60 Z2664 60)⟩,⟨⟨(R u70 Z677 70),Z3972,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R (R Z1454 u25 25) u61 61) u157 157),Z2159,Z2803⟩,⟨⟨Z873,Z4052,Z873,Z873⟩,Z1576,Z2329,(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3172,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,(R Z4073 u27 27),Z935,Z935⟩,Z1620,Z2365⟩,⟨⟨(R u1 Z379 1),Z3317,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1127 7),Z4149,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1828,(R u121 Z2522 121)⟩,⟨⟨Z569,Z3902,Z569,Z569⟩,Z1321,Z2011,(R (R (R Z2721 u49 49) u61 61) u181 181)⟩,⟨⟨(R u71 Z730 71),Z4001,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1490,(R Z2221 u123 123),Z2850⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3204,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z984,Z4091,Z984,Z984⟩,(R u65 Z1675 65),Z2386⟩,⟨⟨Z433,Z3384,Z433,Z433⟩,Z1170,(R Z1875 u5 5),Z2583⟩,⟨⟨Z618,(R Z3927 u51 51),Z618,Z618⟩,Z1375,Z2059,Z2756⟩,⟨⟨Z778,Z4021,Z778,Z778⟩,Z1516,Z2254,Z2890⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3257,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1031,(R Z4112 u63 63),Z1031,Z1031⟩,Z1716,Z2430⟩,⟨⟨Z468,Z3498,Z468,Z468⟩,Z1212,(R u6 Z1924 6),Z2639⟩,⟨⟨(R u6 Z650 6),Z3953,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1409,(R (R Z2139 u41 41) u170 170),Z2784⟩,⟨⟨(R u65 Z837 65),Z4039,(R u65 Z837 65),(R u65 Z837 65)⟩,(R (R Z1560 u27 27) u63 63),Z2309,(R u121 Z2931 121)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3284,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1077 6),(R Z4130 u43 43),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1777,Z2467⟩,⟨⟨Z521,Z3690,Z521,Z521⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),(R u7 Z1967 7),Z2674⟩,⟨⟨(R u7 Z688 7),(R Z3978 u63 63),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1459,Z2166,Z2809⟩,⟨⟨Z880,Z4056,Z880,Z880⟩,Z1584,Z2333,(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3180 u58 58) u61 61) u190 190),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z945,Z4078,Z945,Z945⟩,Z1634,Z2369⟩,⟨⟨(R u65 Z402 65),Z3321,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1142 71),(R Z4154 u51 51),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1839,(R u121 Z2529 121)⟩,⟨⟨Z576,Z3908,Z576,Z576⟩,Z1353,Z2022,Z2730⟩,⟨⟨Z745,Z4006,Z745,Z745⟩,Z1494,(R u60 Z2235 60),Z2859⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3208,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z992,(R Z4096 u51 51),Z992,Z992⟩,(R u65 Z1684 65),Z2413⟩,⟨⟨Z442,Z3390,Z442,Z442⟩,Z1178,Z1890,Z2590⟩,⟨⟨(R Z627 u69 69),Z3936,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1389,(R u121 Z2096 121),Z2760⟩,⟨⟨Z789,Z4025,Z789,Z789⟩,Z1520,Z2262,Z2896⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3262 u123 123),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1045,Z4116,Z1045,Z1045⟩,Z1727,Z2444⟩,⟨⟨Z473,Z3545,Z473,Z473⟩,(R u121 Z1251 121),(R u70 Z1940 70),(R Z2645 u123 123)⟩,⟨⟨(R u70 Z661 70),(R Z3959 u43 43),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1418,Z2145,Z2790⟩,⟨⟨Z849,Z4043,Z849,Z849⟩,Z1566,Z2315,(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3298,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1091 70),(R Z4134 u51 51),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1784,Z2473⟩,⟨⟨(R Z550 u140 140),Z3757,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1301,(R u7 Z1978 7),Z2680⟩,⟨⟨(R u7 Z700 7),Z3984,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1476,Z2198,Z2834⟩,⟨⟨Z892,Z4061,Z892,Z892⟩,Z1589,Z2340,(R u60 (R u59 Z3059 59) 60)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3187,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z963,Z4082,Z963,Z963⟩,Z1638,Z2376⟩,⟨⟨(R u65 Z411 65),Z3353,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1150 71),(R Z4161 u63 63),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1849,Z2557⟩,⟨⟨Z580,Z3914,Z580,Z580⟩,Z1360,Z2033,Z2747⟩,⟨⟨Z752,(R Z4013 u63 63),Z752,Z752⟩,Z1500,(R u60 Z2239 60),(R Z2880 u184 184)⟩⟩,⟨⟨⟨Z162,Z3240,Z162,Z162⟩,⟨Z1000,(R Z4103 u43 43),Z1000,Z1000⟩,Z1696,Z2418⟩,⟨⟨Z451,Z3422,Z451,Z451⟩,Z1193,(R Z1901 u69 69),Z2623⟩,⟨⟨(R Z632 u69 69),Z3942,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u60 Z1393 60),(R u121 Z2104 121),Z2767⟩,⟨⟨(R u65 Z821 65),Z4030,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1526,(R Z2272 u124 124),Z2902⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u60 Z3276 60),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1054 u69 69),Z4121,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1741,(R Z2456 u176 176)⟩,⟨⟨Z504,Z3610,Z504,Z504⟩,(R u121 Z1258 121),(R u70 Z1947 70),Z2659⟩,⟨⟨(R u70 Z670 70),Z3966,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,Z2152,Z2794⟩,⟨⟨Z860,(R Z4048 u27 27),Z860,Z860⟩,Z1571,Z2325,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3305,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1099 70),(R Z4139 u63 63),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1795,Z2482⟩,⟨⟨Z554,Z3823,Z554,Z554⟩,Z1309,(R u71 Z1994 71),Z2689⟩,⟨⟨(R u71 Z714 71),Z3989,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,Z2205,Z2840⟩,⟨⟨(R Z919 u27 27),(R Z4065 u27 27),(R Z919 u27 27),(R Z919 u27 27)⟩,(R Z1612 u160 160),Z2345,(R u121 Z3138 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z3149 121),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z929,(R Z4070 u27 27),Z929,Z929⟩,Z1617,Z2358⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3313 u124 124),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1113 7),(R Z4146 u63 63),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1823 u164 164),Z2487⟩,⟨⟨Z563,Z3898,Z563,Z563⟩,Z1318,(R u71 Z2003 71),(R Z2698 u124 124)⟩,⟨⟨(R u71 Z726 71),(R Z3996 u43 43),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1486,(R Z2217 u123 123),Z2846⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3198,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z978,Z4088,Z978,Z978⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2381⟩,⟨⟨Z425,Z3378,Z425,Z425⟩,Z1158,Z1866,(R (R (R Z2565 u49 49) u58 58) u178 178)⟩,⟨⟨Z607,Z3922,Z607,Z607⟩,(R Z1372 u123 123),Z2045,Z2753⟩,⟨⟨Z763,Z4018,Z763,Z763⟩,Z1512,Z2250,Z2886⟩⟩,⟨⟨⟨Z190,Z3251,Z190,Z190⟩,⟨Z1013,Z4108,Z1013,Z1013⟩,Z1707,Z2424⟩,⟨⟨Z460,Z3472,Z460,Z460⟩,Z1204,(R u6 Z1920 6),Z2632⟩,⟨⟨(R u6 Z644 6),(R Z3949 u27 27),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1404,Z2117,Z2779⟩,⟨⟨(R u65 Z832 65),Z4035,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1534,(R (R (R Z2301 u41 41) u61 61) u173 173),Z2909⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u60 Z3281 60),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1073 6),(R (R Z4126 u43 43) u51 51),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1772 u43 43) u51 51),Z2463⟩,⟨⟨Z513,Z3644,Z513,Z513⟩,Z1286,Z1958,(R u60 Z2665 60)⟩,⟨⟨(R u70 Z679 70),Z3975,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1455,Z2161,Z2804⟩,⟨⟨Z875,(R Z4053 u43 43),Z875,Z875⟩,Z1578,Z2330,(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3173,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z937,(R Z4075 u27 27),Z937,Z937⟩,Z1623,Z2366⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3318,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨(R u7 Z1129 7),Z4151,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1829,(R u121 Z2523 121)⟩,⟨⟨Z573,Z3904,Z573,Z573⟩,Z1349,Z2016,(R (R (R Z2722 u49 49) u61 61) u181 181)⟩,⟨⟨(R u71 Z732 71),Z4002,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1491,(R Z2222 u123 123),Z2855⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3205,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z986,(R Z4092 u43 43),Z986,Z986⟩,(R u65 Z1676 65),(R (R Z2408 u43 43) u63 63)⟩,⟨⟨Z434,Z3385,Z434,Z434⟩,Z1172,Z1879,Z2587⟩,⟨⟨Z619,(R Z3928 u51 51),Z619,Z619⟩,Z1386,Z2060,Z2757⟩,⟨⟨Z784,(R Z4022 u43 43),Z784,Z784⟩,Z1517,Z2256,Z2891⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3258 u123 123),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1035,(R Z4113 u43 43),Z1035,Z1035⟩,Z1718,Z2432⟩,⟨⟨Z469,Z3500,Z469,Z469⟩,Z1213,(R u6 Z1925 6),(R Z2641 u123 123)⟩,⟨⟨(R u6 Z651 6),Z3954,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1412,(R (R (R Z2140 u41 41) u58 58) u170 170),Z2785⟩,⟨⟨Z840,Z4040,Z840,Z840⟩,Z1561,Z2310,(R u121 Z2932 121)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3292,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1079 u150 150),(R (R Z4131 u43 43) u63 63),(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1778,Z2468⟩,⟨⟨Z522,Z3696,Z522,Z522⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),(R u7 Z1968 7),Z2676⟩,⟨⟨(R u7 Z691 7),Z3980,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1468,Z2167,Z2810⟩,⟨⟨Z882,(R Z4057 u51 51),Z882,Z882⟩,Z1585,Z2335,(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z3181 u58 58) u61 61) u190 190),Z35,Z35⟩,⟨Z947,Z4079,Z947,Z947⟩,Z1635,Z2371⟩,⟨⟨(R u65 Z405 65),Z3322,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1144 71),(R Z4156 u51 51),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1846,(R u121 Z2531 121)⟩,⟨⟨Z577,(R Z3909 u27 27),Z577,Z577⟩,Z1354,Z2023,Z2738⟩,⟨⟨Z746,Z4008,Z746,Z746⟩,Z1496,Z2236,Z2861⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3209,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z995,Z4097,Z995,Z995⟩,Z1687,Z2414⟩,⟨⟨Z443,Z3412,Z443,Z443⟩,Z1181,Z1892,Z2591⟩,⟨⟨(R Z628 u69 69),(R Z3937 u63 63),(R Z628 u69 69),(R Z628 u69 69)⟩,(R u60 Z1390 60),(R u121 Z2098 121),Z2764⟩,⟨⟨Z792,(R Z4026 u51 51),Z792,Z792⟩,Z1522,Z2264,Z2897⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3263 u123 123),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1048,(R Z4117 u51 51),Z1048,Z1048⟩,Z1730,Z2446⟩,⟨⟨Z474,Z3546,Z474,Z474⟩,(R u121 Z1252 121),(R u70 Z1941 70),(R Z2646 u123 123)⟩,⟨⟨(R u70 Z664 70),(R Z3960 u43 43),(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1423 u124 124),Z2147,Z2791⟩,⟨⟨Z854,Z4044,Z854,Z854⟩,Z1567,Z2317,(R u121 Z2940 121)⟩⟩,⟨⟨⟨Z315,Z3299,Z315,Z315⟩,⟨(R u70 Z1093 70),Z4135,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1786,Z2478⟩,⟨⟨(R Z551 u140 140),Z3816,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1306,(R u71 Z1988 71),Z2683⟩,⟨⟨(R u7 Z703 7),(R Z3985 u27 27),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1477,Z2200,Z2837⟩,⟨⟨Z894,(R Z4062 u63 63),Z894,Z894⟩,Z1601,Z2341,(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3192,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z973 u148 148),Z4083,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1639,Z2377⟩,⟨⟨(R u65 Z412 65),Z3372,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1152 71),Z4163,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1850,Z2560⟩,⟨⟨Z590,Z3916,Z590,Z590⟩,Z1362,Z2035,Z2748⟩,⟨⟨Z755,(R Z4014 u63 63),Z755,Z755⟩,Z1506,(R u60 Z2240 60),(R Z2881 u184 184)⟩⟩,⟨⟨⟨Z163,Z3241,Z163,Z163⟩,⟨Z1001,Z4104,Z1001,Z1001⟩,Z1698,Z2419⟩,⟨⟨Z453,Z3424,Z453,Z453⟩,Z1194,(R Z1902 u69 69),Z2624⟩,⟨⟨Z633,Z3944,Z633,Z633⟩,(R u60 Z1394 60),(R u121 Z2106 121),Z2768⟩,⟨⟨(R u65 Z824 65),(R Z4031 u63 63),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1528,(R Z2274 u124 124),Z2903⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u60 Z3277 60),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1065 6),(R Z4122 u63 63),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1742,(R Z2458 u176 176)⟩,⟨⟨Z506,Z3611,Z506,Z506⟩,(R u121 Z1260 121),(R u70 Z1949 70),Z2660⟩,⟨⟨(R u70 Z673 70),(R Z3967 u51 51),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1431,Z2155,Z2796⟩,⟨⟨Z863,Z4049,Z863,Z863⟩,Z1572,Z2326,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3306,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1100 70),Z4140,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1798,Z2483⟩,⟨⟨Z555,Z3854,Z555,Z555⟩,Z1310,(R u71 Z1997 71),Z2692⟩,⟨⟨(R u71 Z717 71),Z3990,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1482,Z2207,Z2841⟩,⟨⟨(R (R Z923 u27 27) u51 51),(R Z4066 u27 27),(R (R Z923 u27 27) u51 51),(R (R Z923 u27 27) u51 51)⟩,(R Z1613 u160 160),Z2346,(R u121 Z3142 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p455821 ok455821)
