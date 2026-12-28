import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s1866941 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3457321) (lf 155655) (lf 155655)) (node (lf 101716705222821) (lf 102266661453876) (lf 101716705222821) (lf 101716705222821)) (lf 113812943986883) (lf 9445746397716005191888)) (node (node (lf 401425) (lf 3408215) (lf 401425) (lf 401425)) (node (lf 91880723694654925561987088) (lf 117661971955796) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 5436465223) (lf 62129722712165)) (node (node (lf 1269787) (lf 12080685108) (lf 1269787) (lf 1269787)) (lf 9150449853405433594024) (lf 1777753) (lf 2072789)) (node (node (lf 87046200935750735069642768) (lf 10201735192) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 105015911309471) (lf 123709890978005) (lf 141304224555201))) (node (node (node (lf 1122437) (lf 3359031) (lf 1122437) (lf 1122437)) (node (lf 102816082649251) (lf 109963377180726) (lf 102816082649251) (lf 102816082649251)) (lf 99135754527523827993837576) (lf 7315693637)) (node (node (lf 46730922074131) (lf 3408225) (lf 46730922074131) (lf 46730922074131)) (node (lf 11363464596172608667668) (lf 16644751446) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040714439) (lf 138554371571884)) (node (node (lf 1286173) (lf 819205) (lf 1286173) (lf 1286173)) (lf 33539064504365) (lf 123709622509769) (lf 70926889492541)) (node (node (lf 11208532131) (lf 15033573472) (lf 11208532131) (lf 11208532131)) (lf 96718788228420168508112928) (lf 69825498701855) (lf 3449251))) (node (node (node (lf 6198790635083801870468) (lf 3440961) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15906250925) (lf 119859250413626) (lf 15906250925) (lf 15906250925)) (lf 8560262142083443753096) (lf 130857387475110)) (node (node (lf 47832446984211) (lf 3309933) (lf 47832446984211) (lf 47832446984211)) (node (lf 101167352037526) (lf 138553498501216) (lf 101167352037526) (lf 101167352037526)) (lf 132506252353741) (lf 140203907735783)) (node (node (lf 14832378013) (lf 11274616839) (lf 14832378013) (lf 14832378013)) (lf 139101174472861) (lf 9150562459341049888920) (lf 141304358887615)) (node (node (lf 1368103) (lf 100065759117336) (lf 1368103) (lf 1368103)) (lf 4765294659) (lf 122610245099727) (lf 3260687))) (node (node (node (lf 647185) (lf 3490121) (lf 647185) (lf 647185)) (node (lf 12819243183) (lf 12885770304) (lf 12819243183) (lf 12819243183)) (lf 6241755205) (lf 136905372803273)) (node (node (lf 7896026205551422750854) (lf 3441021) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107974297) (lf 16644964464) (lf 101717107974297) (lf 101717107974297)) (lf 990910679573102740) (lf 111225898279995991998988336)) (node (node (lf 12819112095) (lf 14630469639) (lf 12819112095) (lf 12819112095)) (lf 69823216705583) (lf 1810525) (lf 70926889525313)) (node (node (lf 1384489) (lf 100066832859176) (lf 1384489) (lf 1384489)) (lf 55531042086981) (lf 53332690051105) (lf 3490073)))) (node (node (node (node (lf 9518817198302440767492) (lf 3260715) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8560118005452542083208) (lf 117659824472116) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127007486173379) (lf 9445746397715736690848)) (node (node (lf 1450129) (lf 3178841) (lf 1450129) (lf 1450129)) (node (lf 132503030849705) (lf 126458065109076) (lf 132503030849705) (lf 132503030849705)) (lf 7449731147) (lf 68726792478797)) (node (node (lf 50031738707987) (lf 12483338298) (lf 50031738707987) (lf 50031738707987)) (lf 1414164371881811994) (lf 53332287348809) (lf 17249018089)) (node (node (lf 123705863954585) (lf 12080783412) (lf 123705863954585) (lf 123705863954585)) (lf 140200551833775) (lf 121510733455517) (lf 141303419248833))) (node (node (node (lf 73735) (lf 3178809) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 123157516910646) (lf 1417261) (lf 1417261)) (lf 110514274869385) (lf 13134568226422339960868)) (node (node (lf 46732801155093) (lf 3514795) (lf 46732801155093) (lf 46732801155093)) (node (lf 1387141674136010772) (lf 14630551642) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 53331750412361) (lf 62129856929871)) (node (node (lf 2214830101) (lf 1089642) (lf 2214830101) (lf 2214830101)) (lf 68723570860061) (lf 119311441666201) (lf 1711438235534327868)) (node (node (lf 1351717) (lf 868369) (lf 1351717) (lf 1351717)) (lf 106115691389105) (lf 69825364418639) (lf 3383707))) (node (node (node (lf 368657) (lf 3178821) (lf 368657) (lf 368657)) (node (lf 8707709976289488486564) (lf 12483117114) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12175328513094859710530) (lf 62129454243881)) (node (node (lf 84023517546408279781031942) (lf 3342703) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35737953558581) (lf 16107044964) (lf 35737953558581) (lf 35737953558581)) (lf 8855446076609906966672) (lf 140203907735727)) (node (node (lf 1302559) (lf 12214255623) (lf 1302559) (lf 1302559)) (lf 9298023808193998979228) (lf 1558297154291458074) (lf 140754603065534)) (node (node (lf 56628540137507) (lf 116558433779736) (lf 56628540137507) (lf 56628540137507)) (lf 614467) (lf 140202699612319) (lf 3178773))) (node (node (node (lf 647199) (lf 3342667) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 139650862661696) (lf 16040452267) (lf 16040452267)) (lf 14027432139) (lf 1080992019110232232)) (node (node (lf 31338296188949) (lf 3359103) (lf 31338296188949) (lf 31338296188949)) (node (lf 136902151184567) (lf 17047683198) (lf 136902151184567) (lf 136902151184567)) (lf 12617996333166656798742) (lf 141303419363505)) (node (node (lf 14966579355) (lf 1106020) (lf 14966579355) (lf 14966579355)) (lf 96111964126363120197550110) (lf 68725718605909) (lf 141304359002353)) (node (node (lf 57727649128485) (lf 116559507521576) (lf 57727649128485) (lf 57727649128485)) (lf 112713432342723) (lf 53332287299617) (lf 3244315)))) (node (node (node (node (lf 1335443) (lf 3211569) (lf 1335443) (lf 1335443)) (node (lf 32438613270563) (lf 126455917625396) (lf 32438613270563) (lf 32438613270563)) (lf 8486466157489704943750) (lf 827459)) (node (node (lf 1812127763) (lf 3440987) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607917) (lf 138552693194836) (lf 132504104607917) (lf 132504104607917)) (lf 14027448523) (lf 62129722662957)) (node (node (lf 120407060603027) (lf 13422862408) (lf 120407060603027) (lf 120407060603027)) (lf 104466222637226) (lf 53332287332377) (lf 16712016057)) (node (node (lf 7084274890716363292816) (lf 12885426193) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9371810785588751548574) (lf 53332690034775) (lf 3162371))) (node (node (node (lf 1122439) (lf 3440955) (lf 1122439) (lf 1122439)) (node (lf 7315234853) (lf 131953610063926) (lf 7315234853) (lf 7315234853)) (lf 128107132035269) (lf 13208364209916567142438)) (node (node (lf 99516071190675) (lf 3375461) (lf 99516071190675) (lf 99516071190675)) (node (lf 1396149973103861782) (lf 16644784218) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 62127843418185) (lf 69826572574767)) (node (node (lf 6241361941) (lf 2031749) (lf 6241361941) (lf 6241361941)) (lf 68723570810925) (lf 123709622493337) (lf 2089087)) (node (node (lf 55528357437477) (lf 2031633) (lf 55528357437477) (lf 55528357437477)) (lf 106115557171377) (lf 123710025195727) (lf 3195149))) (node (node (node (lf 630829) (lf 3162439) (lf 630829) (lf 630829)) (node (lf 3154468903) (lf 139650460008506) (lf 3154468903) (lf 3154468903)) (lf 120410416439491) (lf 62129453998121)) (node (node (lf 118208171548823) (lf 3482023) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558553) (lf 15435907174) (lf 35737953558553) (lf 35737953558553)) (lf 48933972254741) (lf 1974385)) (node (node (lf 6375612447) (lf 12885426183) (lf 6375612447) (lf 6375612447)) (lf 69823350956091) (lf 121510733373595) (lf 2105473)) (node (node (lf 100617059377319) (lf 10201366552) (lf 100617059377319) (lf 100617059377319)) (lf 111063963566275) (lf 8265145767599913156766) (lf 3162391))) (node (node (node (lf 1433735) (lf 3211601) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 123158724870216) (lf 1450033) (lf 1450033)) (lf 14832771277) (lf 7315742795)) (node (node (lf 84628054252200188107194376) (lf 3473791) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136902151184565) (lf 1540282755446259734) (lf 9445818464107210014896)) (node (node (lf 8191210140627843104918) (lf 16107044871) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691405471) (lf 68725987057749) (lf 141304358969537)) (node (node (lf 89464347826477860678582308) (lf 11275108392) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 954875284611965060) (lf 106390194929471083827036192) (lf 3211553)))) (node (node (node (node (lf 73733) (lf 3424565) (lf 73733) (lf 73733)) (node (lf 58827831861283) (lf 138550545711156) (lf 58827831861283) (lf 58827831861283)) (lf 48933703852103) (lf 843811)) (node (node (lf 10403111059) (lf 3277151) (lf 10403111059) (lf 10403111059)) (node (lf 8855301943827497320592) (lf 14362116182) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 13893198023) (lf 68726792429613)) (node (node (lf 120409073901723) (lf 14362386518) (lf 120409073901723) (lf 120409073901723)) (lf 104466155389082) (lf 12691792317210304249880) (lf 141303956054201)) (node (node (lf 2617548835) (lf 14362001425) (lf 2617548835) (lf 2617548835)) (lf 1581121) (lf 53332690001999) (lf 3227907))) (node (node (node (lf 1122313) (lf 3309887) (lf 1122313) (lf 1122313)) (node (lf 11611234469) (lf 105565599039546) (lf 11611234469) (lf 11611234469)) (lf 7969930299079227113608) (lf 130857454854342)) (node (node (lf 30238247673875) (lf 3506533) (lf 30238247673875) (lf 30238247673875)) (node (lf 101717107859607) (lf 126458870415456) (lf 101717107859607) (lf 101717107859607)) (lf 101553901283135817486237712) (lf 69826438291535)) (node (node (lf 12684861595) (lf 139271) (lf 12684861595) (lf 12684861595)) (lf 106115557187741) (lf 136904298930329) (lf 1720445434923434046)) (node (node (lf 6641602578041397330052) (lf 17046683665) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9445602264933595480224) (lf 140202833862871) (lf 3326221))) (node (node (node (lf 1679533) (lf 3375433) (lf 1679533) (lf 1679533)) (node (lf 7449468967) (lf 119859653066816) (lf 7449468967) (lf 7449468967)) (lf 5167996997) (lf 132506789404841)) (node (node (lf 118209782145171) (lf 3219847) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339638497305) (lf 16107044970) (lf 31339638497305) (lf 31339638497305)) (lf 1531272257522401300) (lf 62129856913489)) (node (node (lf 6375596055) (lf 14227767303) (lf 6375596055) (lf 6375596055)) (lf 69823350956063) (lf 122060556427418) (lf 70927023743073)) (node (node (lf 127005875298467) (lf 16644243480) (lf 127005875298467) (lf 127005875298467)) (lf 46734412128323) (lf 9371950412022486253726) (lf 3375385))) (node (node (node (lf 1695919) (lf 3424597) (lf 1695919) (lf 1695919)) (node (lf 35737416605737) (lf 131954818023496) (lf 35737416605737) (lf 35737416605737)) (lf 15906611405) (lf 61030076604459)) (node (node (lf 7969822190145161576596) (lf 10201636888) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136902151184553) (lf 122060287959238) (lf 9445818463007429755056)) (node (node (lf 53328528777241) (lf 16912449543) (lf 53328528777241) (lf 53328528777241)) (lf 140200686117047) (lf 68725718556749) (lf 141304224751857)) (node (node (lf 97318121824421) (lf 16644374568) (lf 97318121824421) (lf 97318121824421)) (lf 56630687899719) (lf 123709890961617) (lf 3227943))))) (node (node (node (node (node (lf 286727) (lf 3162411) (lf 286727) (lf 286727)) (node (lf 101716705222793) (lf 105565196386356) (lf 101716705222793) (lf 101716705222793)) (lf 127007083520195) (lf 8302034753247350751392)) (node (node (lf 663569) (lf 3424599) (lf 663569) (lf 663569)) (node (lf 91882494649641645491191824) (lf 119860995244116) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 6376005711) (lf 68727060930667)) (node (node (lf 32437539397651) (lf 12214255621) (lf 32437539397651) (lf 32437539397651)) (lf 1531963) (lf 53332287348821) (lf 2072757)) (node (node (lf 87046201075363972919820304) (lf 11274616849) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 140200551866551) (lf 123709890977997) (lf 141303956250849))) (node (node (node (lf 1220741) (lf 3408183) (lf 1220741) (lf 1220741)) (node (lf 95669055742114) (lf 116560447045686) (lf 95669055742114) (lf 95669055742114)) (lf 99135754527527676485877768) (lf 7315693605)) (node (node (lf 29139004465171) (lf 3440993) (lf 29139004465171) (lf 29139004465171)) (node (lf 1387141674337476644) (lf 138552827412566) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 16040845519) (lf 1957999)) (node (node (lf 2214830107) (lf 1089636) (lf 2214830107) (lf 2214830107)) (lf 33539064504349) (lf 136904298930391) (lf 70926889361469)) (node (node (lf 11476967587) (lf 819217) (lf 11476967587) (lf 11476967587)) (lf 106115691421881) (lf 69825364451415) (lf 3482023))) (node (node (node (lf 7379382255801213173892) (lf 3473729) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12684992677) (lf 123157785346106) (lf 12684992677) (lf 12684992677)) (lf 50032947060803) (lf 1908841)) (node (node (lf 47832447049751) (lf 3342701) (lf 47832447049751) (lf 47832447049751)) (node (lf 855785096552431766) (lf 139653010145376) (lf 855785096552431766) (lf 855785096552431766)) (lf 132506252353737) (lf 132507192058063)) (node (node (lf 12684861589) (lf 11275395112) (lf 12684861589) (lf 12684861589)) (lf 9298023808194401697964) (lf 1794139) (lf 141304358756543)) (node (node (lf 30239321546787) (lf 102264782405656) (lf 30239321546787) (lf 30239321546787)) (lf 5033730115) (lf 140202699612375) (lf 3293455))) (node (node (node (lf 385031) (lf 3195211) (lf 385031) (lf 385031)) (node (lf 16040468655) (lf 131954281152576) (lf 16040468655) (lf 16040468655)) (lf 7315497029) (lf 136905372803241)) (node (node (lf 1253401) (lf 3473789) (lf 1253401) (lf 1253401)) (node (lf 136901614297269) (lf 138554572243056) (lf 136901614297269) (lf 136901614297269)) (lf 1761367) (lf 111225898279995991730552880)) (node (node (lf 14966595743) (lf 15033171975) (lf 14966595743) (lf 14966595743)) (lf 69823216705567) (lf 53332555817045) (lf 70926889394241)) (node (node (lf 26940786663461) (lf 102265856147496) (lf 26940786663461) (lf 26940786663461)) (lf 97926090784102505085681668) (lf 53332690018385) (lf 3522841)))) (node (node (node (node (lf 1204359) (lf 3309867) (lf 1204359) (lf 1204359)) (node (lf 8560118009301034123400) (lf 119858847760436) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127008023044291) (lf 9445746396616225063072)) (node (node (lf 1712273) (lf 3227993) (lf 1712273) (lf 1712273)) (node (lf 132504104607919) (lf 14227947604) (lf 132504104607919) (lf 132504104607919)) (lf 6375989319) (lf 68726792478765)) (node (node (lf 10404224882845128286226) (lf 12885426181) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1414163272302936090) (lf 53332287348761) (lf 17249018073)) (node (node (lf 123708011454623) (lf 12214255633) (lf 123708011454623) (lf 123708011454623)) (lf 140200551833759) (lf 9298154428528259072156) (lf 9482770506747171569856))) (node (node (node (lf 188423) (lf 3211577) (lf 188423) (lf 188423)) (node (lf 7315234859) (lf 12214632502) (lf 7315234859) (lf 7315234859)) (lf 128107132035271) (lf 1892455)) (node (node (lf 46732801187861) (lf 3162467) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 126458467762266) (lf 1499191) (lf 1499191)) (lf 62127843434569) (lf 62129856929839)) (node (node (lf 4093911069) (lf 16107044869) (lf 4093911069) (lf 4093911069)) (lf 35738221977645) (lf 136903762043033) (lf 1711436585126035516)) (node (node (lf 29139809902627) (lf 1187946) (lf 29139809902627) (lf 29139809902627)) (lf 141300197744825) (lf 69825364418591) (lf 3211529))) (node (node (node (lf 630801) (lf 3195205) (lf 630801) (lf 630801)) (node (lf 1433647) (lf 131953878499386) (lf 1433647) (lf 1433647)) (lf 12175328519692063694914) (lf 62129454227529)) (node (node (lf 100615582834835) (lf 3375473) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772813353) (lf 2031716) (lf 31339772813353) (lf 31339772813353)) (lf 8855446076609906933904) (lf 140203773452495)) (node (node (lf 2214846491) (lf 12214919222) (lf 2214846491) (lf 2214846491)) (lf 1564735) (lf 1558296054712582170) (lf 140754602934462)) (node (node (lf 56628540203047) (lf 117657945423896) (lf 56628540203047) (lf 56628540203047)) (lf 13356277955) (lf 140202699579599) (lf 3195157))) (node (node (node (lf 647215) (lf 3457357) (lf 647215) (lf 647215)) (node (lf 12819226791) (lf 116561655005256) (lf 12819226791) (lf 12819226791)) (lf 13758980293) (lf 7449976939)) (node (node (lf 84628054252200188107210772) (lf 3383707) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 101717107875993) (lf 139654889193596) (lf 101717107875993) (lf 101717107875993)) (lf 1540282755513507862) (lf 141303419314353)) (node (node (lf 12819095703) (lf 15435874311) (lf 12819095703) (lf 12819095703)) (lf 96114251527134608588390430) (lf 68725718605901) (lf 141304359002305)) (node (node (lf 57728185999397) (lf 117659019165736) (lf 57728185999397) (lf 57728185999397)) (lf 117111478853827) (lf 106390194929471084095537232) (lf 3277083)))) (node (node (node (node (lf 1597587) (lf 3309873) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 12080463924) (lf 58827831877675) (lf 58827831877675)) (lf 1646665) (lf 827427)) (node (node (lf 1234000593027235859) (lf 3195229) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 132504104607913) (lf 139652204838996) (lf 132504104607913) (lf 132504104607913)) (lf 14027448519) (lf 68727060930637)) (node (node (lf 120409073885339) (lf 14227767301) (lf 120409073885339) (lf 120409073885339)) (lf 104466222637210) (lf 48933972287513) (lf 16711884985)) (node (node (lf 8264866511433774596240) (lf 13422362641) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9371810785588751483038) (lf 53332690034767) (lf 3187075))) (node (node (node (lf 1237127) (lf 3506491) (lf 1237127) (lf 1237127)) (node (lf 7315365933) (lf 16644489270) (lf 7315365933) (lf 7315365933)) (lf 128107668906181) (lf 131407277777063)) (node (node (lf 7822230220957683957892) (lf 3391845) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1396146674501730326) (lf 138553095848026) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 62128917192781) (lf 69826438324327)) (node (node (lf 85837127663781805736280084) (lf 16912449541) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 68723570810909) (lf 136903762026697) (lf 70927023726687)) (node (node (lf 55528894308389) (lf 2031761) (lf 55528894308389) (lf 55528894308389)) (lf 7121298999747529801888) (lf 140202833862875) (lf 3244301))) (node (node (node (lf 9887797121271134814212) (lf 3211591) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4228243499) (lf 109964048269376) (lf 4228243499) (lf 4228243499)) (lf 113263389532354) (lf 13282160193960349040712)) (node (node (lf 118209782161559) (lf 3252619) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772715033) (lf 131956831289446) (lf 31339772715033) (lf 31339772715033)) (lf 1531274456747122756) (lf 62129856946281)) (node (node (lf 2080595991) (lf 12886007872) (lf 2080595991) (lf 2080595991)) (lf 35738356211743) (lf 122610245001371) (lf 70927023841393)) (node (node (lf 127005338443943) (lf 126454038577176) (lf 127005338443943) (lf 127005338443943)) (lf 1613893) (lf 9371954918371161194654) (lf 3211543))) (node (node (node (lf 1695879) (lf 3342673) (lf 1695879) (lf 1695879)) (node (lf 35737416622121) (lf 13422592072) (lf 35737416622121) (lf 35737416622121)) (lf 15906513101) (lf 7315742763)) (node (node (lf 101715631349897) (lf 3506559) (lf 101715631349897) (lf 101715631349897)) (lf 136901614280873) (lf 122610110881991) (lf 8892402629997261095088)) (node (node (lf 1318945) (lf 16107233392) (lf 1318945) (lf 1318945)) (lf 140200686117051) (lf 53332555767837) (lf 141304358904033)) (node (node (lf 89464347790445215167578120) (lf 126455112319016) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1630279) (lf 106390194929469984315408416) (lf 3277089)))) (node (node (node (node (lf 172037) (lf 3473717) (lf 172037) (lf 172037)) (node (lf 10994736874783114616866) (lf 139650057355316) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 44535120437257) (lf 876611)) (node (node (lf 84672462880915) (lf 3318163) (lf 84672462880915) (lf 84672462880915)) (node (lf 8855301943827497287824) (lf 126458199326806) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14966972619) (lf 110016382146554406048989228)) (node (node (lf 120409073868947) (lf 14630469637) (lf 120409073868947) (lf 120409073868947)) (lf 1548349) (lf 123709622509781) (lf 1153058409375531192)) (node (node (lf 303139) (lf 14362484822) (lf 303139) (lf 303139)) (lf 96718788228421268288241712) (lf 69825498701911) (lf 3326211))) (node (node (node (lf 40134926082057) (lf 3350935) (lf 40134926082057) (lf 40134926082057)) (node (lf 12684992683) (lf 109963645616186) (lf 12684992683) (lf 12684992683)) (lf 8560226109437932765320) (lf 130857454854310)) (node (node (lf 47830433718291) (lf 3424615) (lf 47830433718291) (lf 47830433718291)) (node (lf 105015642742935) (lf 15033253984) (lf 105015642742935) (lf 105015642742935)) (lf 123709085573321) (lf 69826438291503)) (node (node (lf 14832345243) (lf 1187847) (lf 14832345243) (lf 14832345243)) (lf 106115557138605) (lf 136903761928345) (lf 1720445434923302974)) (node (node (lf 810740302977712260) (lf 17046839422) (lf 810740302977712260) (lf 810740302977712260)) (lf 9445602264933327044768) (lf 123710025162911) (lf 3162383))) (node (node (node (lf 918828892453732484) (lf 3408201) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7449600047) (lf 123158187999296) (lf 7449600047) (lf 7449600047)) (lf 7315497035) (lf 136904835915977)) (node (node (lf 118209782210711) (lf 3375485) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953443865) (lf 2031722) (lf 35737953443865) (lf 35737953443865)) (lf 1531274456545656852) (lf 62129856716849)) (node (node (lf 6375858207) (lf 14228185172) (lf 6375858207) (lf 6375858207)) (lf 34638576148527) (lf 999920078253801626) (lf 70927023743041)) (node (node (lf 127005875364007) (lf 138548666662936) (lf 127005875364007) (lf 127005875364007)) (lf 55531042021443) (lf 1843297) (lf 3408153))) (node (node (node (lf 927837191354318982) (lf 3490133) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 62125695672361) (lf 16644636744) (lf 62125695672361) (lf 62125695672361)) (lf 8707854109071898132676) (lf 7181262891)) (node (node (lf 7969822186296669536392) (lf 11274616837) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184537) (lf 122060287959190) (lf 2072825)) (node (node (lf 53330676293661) (lf 16912539772) (lf 53330676293661) (lf 53330676293661)) (lf 140200686117039) (lf 68725718556701) (lf 141304224751809)) (node (node (lf 101716168335525) (lf 138549740404776) (lf 101716168335525) (lf 101716168335525)) (lf 56630687948871) (lf 141302345474209) (lf 3309863))))) (node (node (node (node (node (lf 286739) (lf 3195179) (lf 286739) (lf 286739)) (node (lf 8560118009301034123428) (lf 109963242962996) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127007486189767) (lf 9445746397716005191840)) (node (node (lf 1187977) (lf 3490135) (lf 1187977) (lf 1187977)) (node (lf 106114751783085) (lf 123159530176596) (lf 106114751783085) (lf 106114751783085)) (lf 7449747535) (lf 62129722712141)) (node (node (lf 50031738724379) (lf 12214902838) (lf 50031738724379) (lf 50031738724379)) (lf 34638710399003) (lf 48934106603593) (lf 1745077)) (node (node (lf 88521357631641) (lf 11275477032) (lf 88521357631641) (lf 88521357631641)) (lf 140200551866543) (lf 123709890977949) (lf 141303956250817))) (node (node (node (lf 1351813) (lf 3424567) (lf 1351813) (lf 1351813)) (node (lf 102266259734699) (lf 117659958689846) (lf 102266259734699) (lf 102266259734699)) (lf 99135754527527676485861384) (lf 6778560549)) (node (node (lf 46732801122323) (lf 3473761) (lf 46732801122323) (lf 46732801122323)) (node (lf 1387141674337476628) (lf 139652339056726) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 8781650092566125297862) (lf 62129856929895)) (node (node (lf 1946378261) (lf 15435874309) (lf 1946378261) (lf 1946378261)) (lf 68723570860085) (lf 123709622509721) (lf 1711438235534458972)) (node (node (lf 11476983971) (lf 1187940) (lf 11476983971) (lf 11476983971)) (lf 106115691421873) (lf 69825364451407) (lf 3514795))) (node (node (node (lf 7379454313395251101828) (lf 3522881) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15906218149) (lf 12483067962) (lf 15906218149) (lf 15906218149)) (lf 58829979623499) (lf 57731273498665)) (node (node (lf 84022336846697872777953286) (lf 3285391) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 104465886920854) (lf 15435874404) (lf 104465886920854) (lf 104465886920854)) (lf 8265082710607389065360) (lf 132507192058031)) (node (node (lf 14832345237) (lf 12080021511) (lf 14832345237) (lf 14832345237)) (lf 9298023808194401697948) (lf 52233044189211) (lf 140203773386943)) (node (node (lf 30239724216359) (lf 105563317338136) (lf 30239724216359) (lf 30239724216359)) (lf 565315) (lf 122610245099679) (lf 3326223))) (node (node (node (lf 647175) (lf 3244363) (lf 647175) (lf 647175)) (node (lf 11745452199) (lf 16644571200) (lf 11745452199) (lf 11745452199)) (lf 7315628109) (lf 132506789159081)) (node (node (lf 18143619768341) (lf 3506557) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115288719529) (lf 139654083887216) (lf 106115288719529) (lf 106115288719529)) (lf 52232641372183) (lf 111225898279994892218925104)) (node (node (lf 10671579287) (lf 15033491552) (lf 10671579287) (lf 10671579287)) (lf 69823216672815) (lf 68725987057755) (lf 70926084087873)) (node (node (lf 57727112241189) (lf 105564391079976) (lf 57727112241189) (lf 57727112241189)) (lf 97926681079912863791333380) (lf 53332689952801) (lf 3162395)))) (node (node (node (node (lf 1335431) (lf 3457325) (lf 1335431) (lf 1335431)) (node (lf 8560118009301034107016) (lf 123157382692916) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127008023109831) (lf 843877)) (node (node (lf 1543675923) (lf 3359067) (lf 1543675923) (lf 1543675923)) (node (lf 106114751766697) (lf 131955623329876) (lf 106114751766697) (lf 106114751766697)) (lf 7449731143) (lf 68727060930661)) (node (node (lf 10404368998033204142098) (lf 12885991488) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105016045559963) (lf 48934106505241) (lf 17249018041)) (node (node (lf 123708011454621) (lf 12215001142) (lf 123708011454621) (lf 123708011454621)) (lf 7084410014100092207262) (lf 9298167940976408625308) (lf 9482770506746634698944))) (node (node (node (lf 319495) (lf 3359035) (lf 319495) (lf 319495)) (node (lf 3288703013) (lf 126456051843126) (lf 3288703013) (lf 3288703013)) (lf 114912455614601) (lf 7449927751)) (node (node (lf 83417800140907063963435012) (lf 3195235) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638441930791) (lf 14630600794) (lf 34638441930791) (lf 34638441930791)) (lf 62128917192783) (lf 69826572574823)) (node (node (lf 6241394717) (lf 16107217008) (lf 6241394717) (lf 6241394717)) (lf 35738221977629) (lf 123709622493385) (lf 14020102025498287898684)) (node (node (lf 55528894275619) (lf 16107044881) (lf 55528894275619) (lf 55528894275619)) (lf 106115691323553) (lf 105784551419033653416149022) (lf 3227913))) (node (node (node (lf 368669) (lf 3227973) (lf 368669) (lf 368669)) (node (lf 4228259887) (lf 16644522042) (lf 4228259887) (lf 4228259887)) (lf 120410416455883) (lf 62129454227497)) (node (node (lf 118207768879251) (lf 3408241) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772813337) (lf 16912449636) (lf 31339772813337) (lf 31339772813337)) (lf 1744981) (lf 140203773452463)) (node (node (lf 2214846487) (lf 12482723847) (lf 2214846487) (lf 2214846487)) (lf 35738356244535) (lf 1558297154224209946) (lf 1153061708313116862)) (node (node (lf 88859811120685952352403462) (lf 119856968712216) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 13624713411) (lf 140202699579551) (lf 3227925))) (node (node (node (lf 9961593105864873607174) (lf 3490125) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 16040452263) (lf 117661166649416) (lf 16040452263) (lf 16040452263)) (lf 14832738507) (lf 61030211084363)) (node (node (lf 84628054252196339615170568) (lf 3408255) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 136901614297257) (lf 1540279456911376406) (lf 132506789224625)) (node (node (lf 14966579351) (lf 868359) (lf 14966579351) (lf 14966579351)) (lf 106115691405495) (lf 68725718605853) (lf 141304358969585)) (node (node (lf 57728186064937) (lf 119858042454056) (lf 57728186064937) (lf 57728186064937)) (lf 954873085387358340) (lf 106390194929471084095537184) (lf 3490077)))) (node (node (node (node (lf 1597603) (lf 3375413) (lf 1597603) (lf 1597603)) (node (lf 32438747488291) (lf 131953475846196) (lf 32438747488291) (lf 32438747488291)) (lf 44535120453701) (lf 876647)) (node (node (lf 10134659219) (lf 3277149) (lf 10134659219) (lf 10134659219)) (node (lf 7084346957107568115856) (lf 119861129461846) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14966989007) (lf 68727060930605)) (node (node (lf 102815008776339) (lf 14228168788) (lf 102815008776339) (lf 102815008776339)) (lf 855787295844155546) (lf 53332287234073) (lf 141303956185305)) (node (node (lf 8265006124671624773776) (lf 14227767313) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9371810785588483047582) (lf 69825498701915) (lf 3195139))) (node (node (node (lf 1368199) (lf 3522875) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651620) (lf 138550679928886) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 128107132035209) (lf 128108608413863)) (node (node (lf 7822230220957885309060) (lf 3424613) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1396149973036613654) (lf 139652607492186) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 62128917192777) (lf 69826438324303)) (node (node (lf 10805813403) (lf 16912523388) (lf 10805813403) (lf 10805813403)) (lf 106115557187765) (lf 136904298930377) (lf 69826438225983)) (node (node (lf 55528894341157) (lf 16912449553) (lf 55528894341157) (lf 55528894341157)) (lf 9445602264933595545776) (lf 123710025195679) (lf 3260685))) (node (node (node (lf 1417373) (lf 3227975) (lf 1417373) (lf 1417373)) (node (lf 7449468971) (lf 116561118134336) (lf 7449468971) (lf 7449468971)) (lf 1679437) (lf 136905372803303)) (node (node (lf 100615985488019) (lf 3449251) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953542185) (lf 138553901154406) (lf 35737953542185) (lf 35737953542185)) (lf 12544200349672429617172) (lf 62129856946257)) (node (node (lf 4228112411) (lf 13422362631) (lf 4228112411) (lf 4228112411)) (lf 69823350956087) (lf 122060556427466) (lf 70927023841377)) (node (node (lf 127005875314855) (lf 10201415704) (lf 127005875314855) (lf 127005875314855)) (lf 42336097181763) (lf 9371954918371161129118) (lf 3227927))) (node (node (node (lf 1433759) (lf 3375445) (lf 1433759) (lf 1433759)) (node (lf 62125695688745) (lf 126457259802696) (lf 62125695688745) (lf 62125695688745)) (lf 14832738501) (lf 7449960523)) (node (node (lf 6789122479188201341064) (lf 3539327) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614280857) (lf 119311441649815) (lf 9445818464107209818288)) (node (node (lf 53328528793625) (lf 2031623) (lf 53328528793625) (lf 53328528793625)) (lf 106115691372719) (lf 68725987057741) (lf 141304358904001)) (node (node (lf 89464347826477860678582280) (lf 11275157544) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 47833655337027) (lf 123710025179345) (lf 3293473)))) (node (node (node (node (lf 303109) (lf 3506485) (lf 303109) (lf 303109)) (node (lf 102816082665643) (lf 102266795671606) (lf 102816082665643) (lf 102816082665643)) (lf 48933703852041) (lf 876579)) (node (node (lf 1220629) (lf 3342687) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 14362165334) (lf 1482805) (lf 1482805)) (lf 16040714443) (lf 138554573168844)) (node (node (lf 837756402579759250) (lf 15033171973) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738222026805) (lf 136903762043093) (lf 2072701)) (node (node (lf 2886000675) (lf 14630469649) (lf 2886000675) (lf 2886000675)) (lf 96718788228421268288241696) (lf 53332690001951) (lf 3350935))) (node (node (node (lf 79791760533807327459983364) (lf 3375425) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879686309) (lf 116560715481146) (lf 11879686309) (lf 11879686309)) (lf 8560262138234951729288) (lf 1071984270166769830)) (node (node (lf 47830836387863) (lf 3309929) (lf 47830836387863) (lf 47830836387863)) (node (lf 104465954168998) (lf 131956428636256) (lf 104465954168998) (lf 104465954168998)) (lf 132505178595529) (lf 110620845065368920025317422)) (node (node (lf 10805813397) (lf 10200743943) (lf 10805813397) (lf 10805813397)) (lf 106115557138589) (lf 9150593986187843240136) (lf 1720444884026638398)) (node (node (lf 810742502000967812) (lf 92369177608216) (lf 810742502000967812) (lf 810742502000967812)) (lf 9445602263833815416992) (lf 140202833862863) (lf 3211535))) (node (node (node (lf 253969) (lf 3424585) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 12885721152) (lf 11879702699) (lf 11879702699)) (lf 5436448837) (lf 136904835915945)) (node (node (lf 6715326495144419672198) (lf 3391869) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11511056563710617616408) (lf 16912449642) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 12544200349672429617172) (lf 111225898279995991999184976)) (node (node (lf 10805829787) (lf 14362001415) (lf 10805829787) (lf 10805829787)) (lf 34638576148511) (lf 120960977551514) (lf 70927023611969)) (node (node (lf 6715398561535624495238) (lf 139648178307096) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 46734412161093) (lf 53332690051161) (lf 3424537))) (node (node (node (lf 139273) (lf 3539285) (lf 139273) (lf 139273)) (node (lf 62126769446957) (lf 138551887888456) (lf 62126769446957) (lf 62126769446957)) (lf 1695823) (lf 13355938164705535279146)) (node (node (lf 7969822190145161576584) (lf 11275378728) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614182553) (lf 118761685827734) (lf 2040021)) (node (node (lf 53330676293657) (lf 17046683655) (lf 53330676293657) (lf 53330676293657)) (lf 140200686117023) (lf 105180088500219139439820828) (lf 141304224686305)) (node (node (lf 101716705222823) (lf 139649252048936) (lf 101716705222823) (lf 101716705222823)) (lf 98531217785703672605851654) (lf 123709622460577) (lf 3408169))))) (node (node (node (node (node (lf 548883) (lf 3244331) (lf 548883) (lf 548883)) (node (lf 8560081976655523119240) (lf 116560312827956) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127008023060679) (lf 9445746397716005126304)) (node (node (lf 1319057) (lf 3539287) (lf 1319057) (lf 1319057)) (node (lf 106114751783081) (lf 14227898452) (lf 106114751783081) (lf 106114751783081)) (lf 5302214727) (lf 68726792478821)) (node (node (lf 50031738740763) (lf 12482723845) (lf 50031738740763) (lf 50031738740763)) (lf 1414164371881812010) (lf 48934106603545) (lf 138555109834932)) (node (node (lf 106113677910169) (lf 12080021521) (lf 106113677910169) (lf 106113677910169)) (lf 140200551866527) (lf 121510733455565) (lf 141303956119745))) (node (node (node (lf 1613957) (lf 3506487) (lf 1613957) (lf 1613957)) (node (lf 102266259726498) (lf 119858981978166) (lf 102266259726498) (lf 102266259726498)) (lf 128106595147973) (lf 59930162274341)) (node (node (lf 29139004497941) (lf 3490145) (lf 29139004497941) (lf 29139004497941)) (node (lf 1387139475112755220) (lf 123159932829786) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1712209) (lf 69826572574827)) (node (node (lf 6241361947) (lf 868357) (lf 6241361947) (lf 6241361947)) (lf 68723570860077) (lf 136903762043081) (lf 1711438235534458940)) (node (node (lf 93469629776035) (lf 15435874321) (lf 93469629776035) (lf 93469629776035)) (lf 106115691421857) (lf 69825364451359) (lf 3547567))) (node (node (node (lf 237585) (lf 3547567) (lf 237585) (lf 237585)) (node (lf 15906349229) (lf 126456320278586) (lf 15906349229) (lf 15906349229)) (lf 58829979607107) (lf 62129454243913)) (node (node (lf 84023517438318590189256710) (lf 3309935) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1515577) (lf 868452) (lf 1515577) (lf 1515577)) (lf 8855378520966094717072) (lf 140203907735759)) (node (node (lf 14832607389) (lf 12080701492) (lf 14832607389) (lf 14832607389)) (lf 9298010295745849426076) (lf 1558297154291458122) (lf 140754603065566)) (node (node (lf 56628540153895) (lf 109961363914776) (lf 56628540153895) (lf 56628540153895)) (lf 581699) (lf 140202699612367) (lf 3522835))) (node (node (node (lf 385055) (lf 3260747) (lf 385055) (lf 385055)) (node (lf 12819226795) (lf 138551351017536) (lf 12819226795) (lf 12819226795)) (lf 100344827939109294114947140) (lf 136904835670185)) (node (node (lf 18143619751945) (lf 3539325) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115288719513) (lf 16913465468) (lf 106115288719513) (lf 106115288719513)) (lf 1540282755513507910) (lf 141303419363561)) (node (node (lf 12819095707) (lf 819207) (lf 12819095707) (lf 12819095707)) (lf 69823216672799) (lf 53332555816989) (lf 141304359002361)) (node (node (lf 31339370061861) (lf 109962437656616) (lf 31339370061861) (lf 31339370061861)) (lf 97926681115943859833552900) (lf 53332555735073) (lf 3195163)))) (node (node (node (node (lf 1597575) (lf 3178801) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 12080414772) (lf 1400875) (lf 1400875)) (lf 7896134315035445444742) (lf 876645)) (node (node (lf 1812111379) (lf 3391835) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833321) (lf 16644735060) (lf 132503030833321) (lf 132503030833321)) (lf 7449862223) (lf 62129722662989)) (node (node (lf 120407194837147) (lf 13422362629) (lf 120407194837147) (lf 120407194837147)) (lf 105015911211163) (lf 53332287332425) (lf 16712016089)) (node (node (lf 123708011454617) (lf 12482723857) (lf 123708011454617) (lf 123708011454617)) (lf 9371810785588751548590) (lf 1826911) (lf 9482770504547611443392))) (node (node (node (lf 581639) (lf 3391803) (lf 581639) (lf 581639)) (node (lf 7315267629) (lf 12214681654) (lf 7315267629) (lf 7315267629)) (lf 119310502125705) (lf 7449927719)) (node (node (lf 83418980732527781374738436) (lf 3228003) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1396149973103861798) (lf 131956025983066) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 53331750395977) (lf 69826572574799)) (node (node (lf 4093878293) (lf 2031621) (lf 4093878293) (lf 4093878293)) (lf 68723839311925) (lf 136904298930389) (lf 1153060608667254972)) (node (node (lf 29140078370853) (lf 16107315312) (lf 29140078370853) (lf 29140078370853)) (lf 141300197744801) (lf 123710025195735) (lf 3178765))) (node (node (node (lf 630813) (lf 3342661) (lf 630813) (lf 630813)) (node (lf 7449485359) (lf 138550948364346) (lf 7449485359) (lf 7449485359)) (lf 120410282221763) (lf 57731139051561)) (node (node (lf 100615985504407) (lf 3457393) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558569) (lf 17046683748) (lf 35737953558569) (lf 35737953558569)) (lf 51133264076821) (lf 1144046262788145326)) (node (node (lf 4228128799) (lf 12483354682) (lf 4228128799) (lf 4228128799)) (lf 35738356244527) (lf 122610379350171) (lf 140203706269886)) (node (node (lf 127004935774371) (lf 123155503644696) (lf 127004935774371) (lf 127004935774371)) (lf 13624729795) (lf 9371954918371161194702) (lf 3277077))) (node (node (node (lf 1302663) (lf 3178833) (lf 1302663) (lf 1302663)) (node (lf 16040583343) (lf 119860189937736) (lf 16040583343) (lf 16040583343)) (lf 14027432133) (lf 61030211084331)) (node (node (lf 84628054252200188107210760) (lf 3441023) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 136901614297241) (lf 12617996333166656798742) (lf 9445818464107210014928)) (node (node (lf 14966841503) (lf 1106026) (lf 14966841503) (lf 14966841503)) (lf 106115691405487) (lf 53332555767885) (lf 141304358969569)) (node (node (lf 89462576903014139050622984) (lf 123156577386536) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 954875284410613892) (lf 106390194929471084095471648) (lf 3178785)))) (node (node (node (node (lf 873787397950718084) (lf 3391797) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 58827831894059) (lf 16644472884) (lf 58827831894059) (lf 58827831894059)) (lf 57729259987013) (lf 843843)) (node (node (lf 10403094675) (lf 3342685) (lf 10403094675) (lf 10403094675)) (node (lf 8855234388183685070992) (lf 123159664394326) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 16040730831) (lf 68726792429645)) (node (node (lf 120407194820755) (lf 14362001413) (lf 120407194820755) (lf 120407194820755)) (lf 103366643761306) (lf 12691792317210438467608) (lf 141303956185273)) (node (node (lf 1335331) (lf 14228267092) (lf 1335331) (lf 1335331)) (lf 9371806279240076607646) (lf 53332690034719) (lf 3219847))) (node (node (node (lf 1630343) (lf 3277119) (lf 1630343) (lf 1630343)) (node (lf 11879686315) (lf 139650191573046) (lf 11879686315) (lf 11879686315)) (lf 8560262142083443769540) (lf 131407143297191)) (node (node (lf 1237015) (lf 3457381) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 15033204832) (lf 105015777091751) (lf 105015777091751)) (lf 101553310987325458780586000) (lf 69826438324271)) (node (node (lf 10537361557) (lf 17046683653) (lf 10537361557) (lf 10537361557)) (lf 106115557187757) (lf 123709622395033) (lf 1720445434923434078)) (node (node (lf 88255274378863047984037892) (lf 16912621692) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9445602264933595545760) (lf 123710025162959) (lf 3293453))) (node (node (node (lf 1679517) (lf 3342663) (lf 1679517) (lf 1679517)) (node (lf 4228243495) (lf 117660629778496) (lf 4228243495) (lf 4228243495)) (lf 5436448843) (lf 132506789404873)) (node (node (lf 118208171532435) (lf 3187075) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953542169) (lf 139653412798566) (lf 35737953542169) (lf 35737953542169)) (lf 1531274456747122708) (lf 62129856946225)) (node (node (lf 6375596059) (lf 13422878792) (lf 6375596059) (lf 6375596059)) (lf 69823350956079) (lf 999920078253801626) (lf 70927023841345)) (node (node (lf 127005338427555) (lf 131951596797976) (lf 127005338427555) (lf 127005338427555)) (lf 46734143692867) (lf 9371954918370892693662) (lf 3277079))) (node (node (node (lf 1695903) (lf 3391829) (lf 1695903) (lf 1695903)) (node (lf 62126769446959) (lf 13422641224) (lf 62126769446959) (lf 62126769446959)) (lf 15906480325) (lf 7449960491)) (node (node (lf 7969714099905612644488) (lf 10200743941) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288604825) (lf 122609976533143) (lf 9445818464106941382832)) (node (node (lf 53330676293663) (lf 2031751) (lf 53330676293663) (lf 53330676293663)) (lf 106115691372703) (lf 68725987057693) (lf 141304358772929)) (node (node (lf 89464347826477860678565896) (lf 131952670539816) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 47834058006599) (lf 123710025113761) (lf 3227941)))) (node (node (node (node (lf 565253) (lf 3522869) (lf 565253) (lf 565253)) (node (lf 102815948431523) (lf 105565330604086) (lf 102815948431523) (lf 102815948431523)) (lf 99135754527527676485877828) (lf 13060772241828668260386)) (node (node (lf 29138736029715) (lf 3375457) (lf 29138736029715) (lf 29138736029715)) (node (lf 33538930286613) (lf 131955757547606) (lf 33538930286613) (lf 33538930286613)) (lf 14966972615) (lf 138554573168812)) (node (node (lf 981871590655615122) (lf 15033475168) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723839311931) (lf 119311441764505) (lf 70926889492573)) (node (node (lf 352291) (lf 15033171985) (lf 352291) (lf 352291)) (lf 96718788228421268019740704) (lf 69825498701903) (lf 3416479))) (node (node (node (lf 110512261243017) (lf 3408193) (lf 110512261243017) (lf 110512261243017)) (node (lf 12685025453) (lf 117660227125306) (lf 12685025453) (lf 12685025453)) (lf 8560262142083443769480) (lf 127558852591782)) (node (node (lf 47832447000599) (lf 3457387) (lf 47832447000599) (lf 47832447000599)) (node (lf 104465954168982) (lf 16644833376) (lf 104465954168982) (lf 104465954168982)) (lf 132506252353743) (lf 110621361574202983892762670)) (node (node (lf 12684894365) (lf 10201653272) (lf 12684894365) (lf 12684894365)) (lf 139101174472877) (lf 8265118743802991411352) (lf 141304358887647)) (node (node (lf 810742502202318980) (lf 98966247473176) (lf 810742502202318980) (lf 810742502202318980)) (lf 1597507) (lf 140202833862815) (lf 3244303))) (node (node (node (lf 385041) (lf 3457353) (lf 385041) (lf 385041)) (node (lf 11879702695) (lf 126456722931776) (lf 11879702695) (lf 11879702695)) (lf 7315529805) (lf 128108608430249)) (node (node (lf 7895918115861830975622) (lf 3416479) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11511056563710617518104) (lf 17046683754) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 14832804037) (lf 111225898279995991999184944)) (node (node (lf 10805829783) (lf 14362402902) (lf 10805829783) (lf 10805829783)) (lf 69823216705591) (lf 122060489179290) (lf 70926889525345)) (node (node (lf 8486285992611741450374) (lf 98967321215016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 55531042054213) (lf 53332690051153) (lf 3473689))) (node (node (node (lf 270353) (lf 3359063) (lf 270353) (lf 270353)) (node (lf 62126769446953) (lf 139651399532616) (lf 62126769446953) (lf 62126769446953)) (lf 5436465227) (lf 1941613)) (node (node (lf 7969822190145161560200) (lf 12080021509) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 7084382990303170461848) (lf 122060220711062) (lf 2039989)) (node (node (lf 87045020344130017658339344) (lf 10200743953) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 105015911309487) (lf 105181121531399715726917660) (lf 141304224686273)) (node (node (lf 97318121824393) (lf 100067638165556) (lf 97318121824393) (lf 97318121824393)) (lf 98531217821735768159698950) (lf 141302345441441) (lf 3424553))))))
set_option maxRecDepth 524288 in
private def p1866941 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe3a633c8e1114615dc394812b0bd931961b385ab0e75318e4f78abd1586290c13f835107353186207849309421bca62fc5990be212042734c5d82de0e4a62dc50309a531661bb80cf057d315e524831f14c1315623984c498a71d8c60e4b7b806a2dea628c6c9070a1d22627ca3d1476290c626c50f17c9312e1c5874a9893195461ecc431879311e4bb807a988b05ac27f4c3f8d8230fc621c60d0c1e2b423ddc8d70f7531061e68452987f1b0461ecac50c2a2b1a61dc06d018a1f0446287d698730e0c162485b90b6134a61bc7670e8d30d63438724986709fc3724c318d1a0f7c617c7251722134a43cc8d510f113962728422985b2e845ef48b591aa22d23eec8d50fb9309660e82c9184930ae19780a905ae3074614c8e1181f23546074c2791c2217646a885c984b238441282b0908b004c04c88449847004c20580dd09fd30860d982a68ed31da43608746983f2ce44214bf18a122fc260ec32f0e51306e47886e316732344467441f896a107a43dc87b16720a9260cc3510e71305e05f82d110fe0d545f682b08f7f1efc0364c158ed62eaa453c8a9114d304e34187249823004c08d8844981f20641524b95972a0a8a606c3250e51302e0d28222981306cc603c8e7103e0a8a474c6dd119723a447588ca980b2e7c3944c038e4a30065cf873697ff17b43948bfd96ae22825fdc087010a034c17780fc964f2c9c0364bf98a222fde0be85ec97eb02a41534bf38a1e2fc625a85ea904b235441248bb91aa22ea5f7c0d305ce03f25f6c8851152209a5f5c4e7162a134a5f4c50509ad21fe05f84ea8f5321d405f87a910fe13aa5f0cbe105492f9e13f86de97cb0f7c2694be38ebe1c925f0c83710292f7e353873697371d745cd4bdd83b219025edc1d90c7d2f662298554908b114c2af47a78f4e21125ebc59b0e6d2f5625a875f0dc92bce57988b497a712d436e4bd18eca12d43724bcf817e0d3415848218d0e1c9a3ecc82111d61f623cac8d90f292c46588806c979b029c1524bcb815213623d7c7af00a52f262c786068f2702a426b47918f261e424d5c0a90549231e4d5860f13491af603686bd0f86226c4634bc7842608642a48547020a0424223844516110d161e6846b07dd0d0e1a2805506852f163078ada97871ca446d87a911d22c121a0c1d504150cfe1a0833e97831b140eb863a977f0b9415e4bbd8e8e1d2c1be8b1e974b10345d24bbb956e148c54c4bb9977229c42918a6c9773149c29a8a96976f11d41f74bb197622edc4f3864d14e52ede328864b13e12ed636286f697632ec45644bb385b200ec0784bb194f2193c4fb4baf82be05ac1dc4bad893a124437b4bab86f21d2a40bc4050c711ff63fe88169753195c31d4ba78df2098c377485f91a2217a5d2c6c30c712e8e0e0863a97431c945cfcb3511b5240e37d89331242190c00f801d12052e76490860f124d240e48186290d1a24aa3fec8df0ff92e6e2cd8b7586aa1cea5a9c59b170e2d1659584e696872354441483791d621fa3d2c7a5125d0da603683690f82231441b490f8fa2235c3f747c589062dd226ec01f003613723cec06d0f3a1f12481c65516891e9605b87a50dfe248447f82cd05b2240c47d8b53168521de43b88df11411e9648787a497331c3415f4b6d8d721cda487cb6d121d2e5e08d8318921f24bc48b80b7168a140437e84fd1226101c48747ff91aa1ffa5cac72917272bcc40c4b9195e621e25c7c68d0c512e361fc84e697170db415f4b8983aa18ea5c3c59b0e752db62838b6c970b172c5c1c6cb0e8d2e06203863896ff007400d801901e20a845becb730fb52dee135807a96272c4c4744b7996e620fa5bbc5f116eb121439b4b7391be205a5b8c5af09f52dbe59a87389167237c4594b6d96da244a3f0c8a90fc12db637e892e8f4323bc3d08825055d2dae41088eb10791f9646b87e4921f144c4874b698a4613ea5b3c73b091e1ce25b2c355055d2d8e2dc874a96c301b408687bd0fcf23643f34b5f89ce123439b4b5d85260eea5adc2e3057d200618f87288f471e8c40044dd8ae213725acc6c10e912d5e46f88dc96ab2cd440a4b5385da2d460ea82c0969f007c00d84d88f4b007c00e801b0dfe23fc153881d0f4a21ec26c8b4d8dfa244a5a5c58f09f52d262e284fe903f1e9c40f4b4785f20a4c105433f867e016a5a2c921168718344924b418f4a21ea59fc4d9167b0a9c59dc87b167322a440e485b90b62cde46f887690b3216459ac8eb11d12cce2e184fe9663159439447f991a61fe2597c307105b1ea44164b2d803a006c15348618f4a2182595c88311aa23ba594c4070c7d2c9e3df885591a62152404c8c510112c9619282a2963f128458f4b238d9a128403d4b21839e197431f4b1f84de01ea58ec76d0e8d072e19787570e4d07260e481cb15ef2bdc0044b1b870e17343a74b198236156245bc7a3116d2c5e05f82b0962b2c4c43f479f8f3e205c15247978f2e02943ca800896271ea443a4b07801206d45834b118f7a2c3e0298b0d8f2e1ec2585c793014a1e463c8800896130024583c0530f22235c3d74b0586be1ce2581c68d16030cbc3934aff880e13e257ec3df14e12bee3a98ac10df62afa200c40115f311441e84af780da1e5446c87bc95eb1ef40364af38f422382578c0d309f92bbe0ea863e95db2a3c5508503157d) (q (ReplayFast.packedGroup 6 0x33ae307844896ab0d4446f8b550e7533a63f38af499cf184c57b4ce5908e1122671c3050a91237e18e88de99c333846718aa70b462a5a671c5950b362a52670cac3154a164455a4cdf957e15945584cdd892a127c21f4cdb869a0c7c1cd4cd993ca19345314cd7896612b45884cd5945e1a1c5154cd39586159455a4cd184d209b40d34ccf83ae190264cca33149a257c5744c9398862b2a634cacb10422b6a630c6570c71316601b803309f931564e1895f13812fee55d8565155925a65fd896898470d441af8a1e97f71cec4af8c6897af2b7c3438ace9607257c5188bdf145d25ee0b4811c92ef2b7c4b9c60f159d25be56f8acf14d20c7c410496994722dd450e4965911a183c41d4947928e2b643438ac892bf0d7c39d45d380ea175a2e7c5d300ee173a4adc07300de175a4abc16d01bd254e0b680e0929f19345654085810a01124a5c94b13c20b444de494b85b60b3c4e049478d061a345634943926226cc02d493f93f2293450b89011595245648689150d1a24b655b85651551247e51588eb13fd24464e680bf144d234e46989110e49246606c82be922b2434488c727064a28342b28a0a921b3034484c725120b1a345074901864a1a344758b930e4d23f602b811c91f300dc01a86408373068c0dc48eb83662c92469c8d30e49237e16a81b3054523661a682cf073508e60be82db074106e611c81b891af2dac1cd48d39486159452048d18ec22c0a462c75517ad005e4968016915f246446848ad922a2312455c90d115d22a648288ac913724d44554893923e22a2447c93111352236494889291172444447488592022232436c8f9111520ee491888480f723f44364031921220ea010c0210061011601080448083008402040438042010a01ec07d005200f2007c00f00f50036006807a8017002c03d401792e6005a468c95f002d23164ad8016915f254c00b48ad9296005a455c97b002d22a64b28016913725dc00b489392de005a447c957002d22364a38016911724fc00b488592d2005a436c943002d20ee4a7801680e301c400b406f80de005a01bc037002d00d601a8016806300c400b407380e6005a019c033002d014e41d8052801320ec004406d913601b23fac89b0fe91ed646287b48f3723143cd4867918a219a3e0c8d30f811e66469879890d7234c44547f791a61fda3eac8d30fa91f3646987cc8f5b234c3d6461f91b2187a431c8d91125211e46c8862900b236440247cb91b21f2a3e1c8d70f85200e46b88028fa3235c3e8483591be223a417c8df105d2036475888c8127211c04947ed908e20d23f1c8470fc51ee645487b8826722a409947c791522212233c8d108cd08d646882348c3f22b430f47c39156187a3e0c8af0c3d119e43584668f7321b42334235901a08d2099c7ed0265024e3e3809280db1f0c03647b58f8201b2029c7b900a51ece3d980528f371ed402940098f3600223ccc7990011072601681c8977b00dc6304bb7801e308a591c03717792c7e17e8c9295f70b9c62c44cb806e2c8a063c02b018d0a0e040828282ff01fc0bf418380fe060a0c0c07f030102be00d80ae8503020414041b7803a06da064c02b0191031601580c4839b00b40e643ff805e0ffa1fec02f07f90f9600f83e487c7007c1f144b7810612da01ec019007912e604184b8815b006c056408b81163152264c52b17f5009e0138bb6898f022c2654411806e1042207c037081d0fb601383ec808b00c402244c58116131214bc08b099102ce04584c68047008c059408981120a5a14ac08905290a6e044829a83231d6457d4087810e0642020c0310081010e01880428327021c0c94299806e2c7a06ec03301b9037e01980de83bb00d40ee40e18066038205ac023016906fe0448298804b00940df4195810e06520efc03503bd0fbe01383ee87e3009c1f841bd804a06f20ddc025037506e601281b89903021c6404c4180463262235c46b18810d160138344999b05f416b839c9997051c2c68cc980b20d22663c4930c71232e4658738998b128c24a86f699871bc424b86f899830b3458b48bf91a222fa65fc03f01fd32de59a8bde91ab0a8c40cc8d510311ef609a83b68f6332e435a806d0f7a23643d88cb70d161a240294cbd82d20c4a65dc09f01d51eee3dd806c87cf108c21283c107cd32e62bb83330e5132de393872506660cc42ba8052996b096c12c82ae99670d9c658c5a10e7532be0538333054932b609882a48f6f014c44d87b69957168c2734ca98d061c9a653c565150517f62fe86f888e71bc423986f691d31d4c25a88e917ad233e46788d1114932960b183ba994702fc16682b317da13ba650cb571101327e5cf8c12993b2a4c643cc8715191e563ca8008961b014c5868810909b234c4264c9b813a0a92425c8d91095326604b81370165325e0d28310992b232c36f4c93807e14ec07e4c918aca1c92647c0bf139132365438c8b8c1e2a2a644c4030c71237646f88dd0e4d321e3538a8a990b1acc39b4c838d062a2a640c15d026a064a63fc1730be131f60c5811902e131ee34687269107235444184ea98f31b7c63bc7270d3f2d5c466469d8d3a016434f485191ae214263ac6290c220f8a639c1d5057931c63068a88977f07545df4c6f8c9a2f9a636c35f061131ae582873918d30d4450f439183b20b121c7c39100ea) (ReplayFast.packedGroup 6 0xcfc64c8d308adf15cc2b78b0e993332645488ab315ce165469b873b12be0d2c1a88d39146a299c4ed82e91a2534de2ca8563126625e447788ed11e621e441a88a71a5a151c2a481050212041c69a8acc993334dc64c85951a7534f61e283e48fbf217c3ef4c99993234ee37d8ab099331cec1a8834b06061bec5478c9914ca34e44ec80d305ce0afa69cc56305b202a4696887510fa203440f8549060a0a9259ec2d901522cf46964d3791de23b44798879106a229c37d8a8f125e25d455885630b2a34b42a48547020a04240838acb1a6b0f245aa860f0c261e5400487f110d205fc2f7845708fe1122699c4b50a2a17aa698c9fb0df627e2697c0d301f134b628887929a5702a44de4ced99da2ada692cc4f141d1c063808d249a53183c4f84d278c1e2b32692c6fd15cd348e3078aa89a431a0468fc4b50d4e1b724d3c9a712d62c422eac49f15f6175268ec60f15bd346e11c88d913ba0bbc51b451f8a3e346606984fa9a2f12bc2f54d1584fe0e6a689c0d3057d34460fb81f503320732687cad9096a29da520c50311de23cc43c8b431481343643b84d29a173424542850514e13426281850914d52cae59587369a0f1e9c47a4d0584fe0b541cd4d03854a0c24666839d0246023c0a5810d015e1f343f44bc58942103a2e7c61b04350cfe2e78303067e2f143808acc978b173c181833f0dfa2f1267ec36306c22c42679c60d142133c60848b08991712d42114907805e0d8439b848d164e0ff2432c08300fe17c219fc33f0696241c432890f948a183c524486590ca243c59dcab715321644554490f921e2cec54a490f99da1644678486590ca243c5654a41914e139c42885ea921f2bb45478aa1157e285c558890f13f121964328a41150e2adc2818a989483322c679850319d921965208a87159a24844b38ab7141e2a645548c370ac6340c59b883509ae134c2a383c9014a116467e84e7106e227c2f5847f1a0a21945624d0592ce24843b48ac9158e2fcc30e83e50012213a67ec56309a6116426b80a50792259c4908cfd10a2121c4528b3910ca0f243518921158a1da45648ac70c3a19c467b84170db9340e44088a109ce33f62b185eb0902259c49083c710a221d440685490a8e042422b8cfd10cb186430a886499fb0f1c4908ac50ed22b245638bf30c3a33da428c3c70902135c26980a5082a11744284a4199162904674c60f153929066788ced1482313e3078a129483243c4a6c60f13e9241e6708907129a2bb4574873b11de23b443c8b43157e2ac45658aa109ce13ac5478835169e158c26b854719d2134a483cce1148628f45288907148a28045208a3f0ac6140c39d8d0711de2cdc41a8b43189e316c26b854708260f6c0528d08929b32346708cf3129a33e66788aa8929b25344908967156e283c56785630a061cec47788ed11e621e45a18835114e134c26b84e7078e151c2f58459082a0294681494d99fa253450d8a0d11fe1cec2b188ef11da21e45a1883509a6135c27384eb0a8e33a61ef83db011a34124a6c94d0e762b0c48789fc929b23bc4768879168620d45a784e719da158c2a3848719e90cfe19f874b1299263e566860f15b925366708cf9148628f45288907129a263c5228a01148228fc2b185031a0e2cdc41a8c4f09a6135c2a4854708260f6c05580a51a121f1c41b88f3113e1cec39b85ed029e122412d8ce90215342668284e69a0f28f452185031482158c4c7894d1102228447684e709d617ac2f6873b0e6e12040a6825b0f3a1ed442b88730fd634242a4889110f2313c2698d0708260f8435684b89a13053404881230215341e51e8a411486158c62784d308260f6c1fe4cf999f21bec50c4ce78912339a682c60d0c2633da67ccc8d19f21bec5664d03890e21461f2884910a21e44680c61907f930ee1b08c3a99ff1f543df4cf999e233e437d89fa99f333e46798cfd8a061bec5604ab98c1a2ae267ccce119e6243c676c60f1575243e2b18cf91102228427384eb0bd617b42408b9d19da0b2c16a82d9121e1524448887919e9243e0a68105021205fc48780c499db020c240802f036618443098cf510ea21f4406881f0a92151c15181050212115c6764cf58c261844306802f09a6135c1ef80a519e933ee0bf879b0fe533e62b18b3716e620d45a784d309ae237c2a485470c1a1844309860f07be0f8405580a9014a041c67b84e7106e227c2f585ed08fe219e0bf844910ce1fca67bc02f090e33d61fe800910ad33ce37d8aa299e3183c5564ce3966e2dcc15382a30c22184c05580a506421e443d7856f07c2134a19fc74b067d2196224879910c92cee3078a9d0b222aea19fcaed19c22ba4547892f157e27e44ba8acb156229345738aa1142e158c5aa833f11de23b44798879106a229c67184d6867f29345aa8a650ac606cc4d88975136624c44978c99067e0b1c17389d901520a9c59d84d699df18446734ced86422c22671c6110c2615242f6808f024a02a43c8810708ab1fbc0bf433f96aa158c0d9873b0e6e0d8c1b0833f05b2115445188a110f22d0c41a84d709ce18443098549011e123457b44558ac617ac2f687c50f6a1fcc0bf81230252152426b887911210cfe39d833f1146228440c883519c60a8a19fc73b06c20d8c2f585ed0f8a05cc57a83b7108e0c6c19f82a308aa205440685470c22))) (q (q (ReplayFast.packedGroup 6 0x27844f28c3b1a62140c28889eb1b0a26f2698c9411306266c3dd88291a5a0b7a61dc35113ca0d7c4f082e9128223ec4c2898306c20d8c1518d4d054a029405489bd1876140c6c289ea98772cd469881ad036a30ea5c7c571181a239445388db166a238440c835106c20d8c1928d87058e2e3c52e81b3055202946c585010a1e1c6c529860d0cb6297a6c5c90b12a226444cd8cee971f361c16c82c70ae230344708819116a0d841af8363064a362c28085030a1e36244e889c703661c6c15486430cc213445c789d69b13132428088e1103222d41928d8303661c6c1548643120602ac05284d11b1218a403080650c26184434c86971611362e6c382d9058e15c460688e5114e236c59a88e1103221e41b08363064a13744cd8d8b12fe24f46c8caf513a2363e0d982a91b1b029435d4d8b91b62cd447288a7133623845a1881910f20d841af83631a6206cc15480a51b16166c27588650056214a6c5c4c91b1336244ae899919dd36266c28949131633ba698cd310b3613ac2f584e700562142698cd830e1e34c26c3c571181a239445388db166a23845a1881910f20d441b0835f06c60c944758b2d054635346ac82a5035602940548d870a02140c4e88a5d1b07358c2648d311532360c5154d879b12361c4c88951187536262cd84eb10ca00ac61d4d879aea13246c08d85145536064ae8999187535d64bf893d187534c638d852b153131fe4fc8c7f157d32d610d830a98ff0d441b0835f06c60d2c38e83030ae2303446d88e5166a229c63f82c705b225d44d88a65146627646ba8cb5024317b439b85eb02e612141db83bb0f7608fc3f78347024205fa65ac34b0b36344c5504c7f8ae2303447288a711b62cd4470881910f20d441b0835f06c60d2c19282a31a9a356459682a5035602940548975136228cc4ec8c3b14ca0b9c6ba4c3b87b2266e2cf899a87b31eec1ec8af4853f0a7c6924b3d8d4e284a380c17d137d10861ef842087b31ebc1ec87948d77184c3088794891f166c275429f853e33b213cc27911be2ada13cc2d5063a0d4440a881d16e620b459a8b41107e0c2418387390e760e741cd815704aa123c09182790f761e743f787af113a06042d680a90a0e135c23084d88bcf2af419fc6a715750a7e19f8d311ae227ec575829f13b60b642f38a6706a22de22f3ccb501520b6457386bb054a20743f08815166a206c3d185110bce2e1c39d8aa30b1e1c045d980eb14fa02dc29384fa8e03178459e4645812203222f3c2d9136e24d4181834b06be28d417482bd057e2b340e080b701d605cc1db83bb04e208fc12f81f1068e19140a3813915aa15742ac81d902da126c6a44425903a1f845a0881b10be02a4288803b07be2f945d985e708491aee65a832106460c6c05482d90a2224cc4da8979054e206c40a881d0f462cd45a088a7159a1c045c3873b0e722a8c2d0859f0d46135435d86b1049e096456a8ae303de195401d8b8114f91c0649989b512f20d2c1b1835f06c228d426a82e90b3e1f1463f83b6853f27ec4db893312f2150c38082c705960b5451a8ae714ce0a7c6c28afb159a2a8c0d9859b0a0630ec5c388ef11da20645a1882f055213ac3098611061202ac052879902a61fa40864c3b936e24cc49a89b512f20d2c1b18361057a0afc05b84eb11022dcc15486130c1a1844052879515aa361c57a485386c630ea14fc9fb0e022b9c1658a3505aa299c16389b7126624d44da897906360c8c190829f1b0a2bec5668aa30b36140c6c08b8711de21e45a184d709b2139c275860d0c2215bc1ef80b715aa214c1fe82c11b0f076c0ec847d1a913606281859b06960d8c1b083b7057e05cc05b84eb11021f1c41b8b3711e6227c5bb84d48e0327ec573870114ce0d446c088df1599360640a8b73166a2e1c39d8aa30b1e14ac27d8b4b01a628d265ac1b315991c064fd8ae705f626dc49989b512f22b346c08cb5154614ac6c2871b146a2d2c380850f0c1a29f432d8ad49697208c47682b10e7602dc5a54cb58a0632d45c34d8585f614ac6c1871a9b0324cc4da897906960d7c6c08a3515460afc2cd8503016e1c0444084ea9b072bec06984fb09fa0afc16085c10c6a0dd400681de9b030d2c1af8d1314692de618e8b789aff29a41a68a369afb21ec26b4d7b81a614a420384fc9af307642068d489aef1a9c56d4d75899a344c5764d7387be13626b8c6fb1a7d35be03e808103ed35b635a8ada99ff0ac45194cb58e0223b226ac7bb15ea1ebc2b783e109a90f661ec84d2818f0ac465a8cff018d35ae68c8a3293371f142f544c9931a2604264899a9ad30f7c3144d6795921a9c5634d6594c21a9c5314d6385f60ba44e04d6187be13526afc35114b935766a28d5b8c361e626acc321035e0a8a0f4c6dd03d21b826abc5270881355636f86dd04ea335a6a9ca611aa3183c52e4b79815233345bc82a49a9f1a9c4fa4d4d864602ac1524d4b929a27c2698cd311a7d3526007800b0069351e1528125061135163f3880504360c2c047810c9a8700ec2124d4182fe17ba69fcadb1a77183c5654d39836618a269bc1b3159534c637d86fd1521340e47a87a711da20bc477881906a20c746814b6184aa2d82673cc9906110cfe19f8a190df6285a671c61119cd0cfe19f8cec99331fb447a433f867e2bac37d8ae88e0306cc671433f8e02) (ReplayFast.packedGroup 6 0x32ea00cc01901cf1bf44ca40198a8600640fa8dad064a2064152809f195e0a8c0d588eb1ab22cb43ff836106c6167446d88e5105a2cd445386450e6e039c41c87af0616200c6d487ba81cf1cdc1a8836106be0d8c1928575133617b42f5806d15ea039c66b84af0ff6204c45e86531a8919161b08363064a167c3df8d5d15e916761928819195e23ac6ac82a3165a0d841b18c0d0e4e15d441c87af0f6e1eec460859f0b3a0c2c3f688f50e6e1ec4357869a8b3b20645968caf0aea1ebc40181ab0b3907d640c8325054a0d7c2a1864511ca229c6d681f50aee04a46d885ec83eb191447288a711b62cd441688191ab22cb41a8836106be0d8c0fa87a58b3e266c3e2857519f617c20fac32510320a8c0d588eb054a356459687ff0f6a01b43df8af50fe61fec40988bd0f5a2c3c6a2817f0aea17cc66b84af0c2a0a0c01e81f48c8b0c9440c82a303560a946ac8b2d06a20d841b18c0d19721c9c2ba88390f5e2c3c3cd88030fe21f3c0bf80af00021eec2cf859d061620cc3f688a711ea2dda2cec673043500662a1883111c223bc6d0881d0fc216746d68019181a15d419287271972150c3228cba8033006c00c87a501d932ee39b836106c61ec437e8a8a8c8b0d841af83630b3e166c2f087b515ea2dfc3f587d7161e08ac185810d0c8a32ea2cecdad11c230342ba83250e4e32e437e835106be150c4cb8913144629544e4859d1b0a2a026d8c58f0b361bf46d7ca23139236545404da191c22cb46d08dad8dfa25626d1cda31b5736944704da98d6a086a6d3c7b515ea1f3c6a280af011e19dc18546538d660a0c0fac653039a07d26d1c9b11b46369640c88eb1595368e497897511de0c943938c0d0aea32e41b083630fea0d841b1859f15ea2c3c3458ada9b4323bc4188c0d0aea32e41b08363064a0a8c6ac883903562c3c3db830b15ea202c2cf821b0f621cda6cfc2a31ab236460d58b088b3b166c418835106c20d8c2ce84c9161e35641158815061620dc0868d89812213aa4ddc1cd03e120e66ac82a50f36023c3f5810c8feb1cdc3d88ada899323bc45187f109922bd22cec8ef11461fac3f287b50fde167c264c7c502fe17c21b5c543053e0c942648ac3126e25f44dc89bb13fa15c460688e111b6239443c8b43105a229c4c282cb05aa0b6451b8ae914d227746c28aa50a06316c26b8b8f078a02ac1b58309060e067c3cc87e9021a16740a585ec86d7140c1b5815b029e17b21b5c50309ae02ac62d83c5171e0dac129830b021a1fa43f287d50f321fbc062861302fe13b442885f286d70dac41c87f500da05fc62f49858ae23034470881911d62b3a264c29f064a2614264891d133e26844f78abf1b12019c6cf82cb05aa0b645148a5b139e361454b85ab1b221cea6cfcd9f0e7636744774d9f864a055c18488311b3b20644758ab69b130c946c48d9b0e7223b45ab882f0e4e0c1c3398aba9b371adc55d4d8993de267c48e8543064a36246c8c8ed16ae20bc6068727060e15e42bd8673033e08ac3db880b043536264b1891d133e0c9439c8b670f6a01b43dd87eb101635d460687270af215ec3d78699156d35d647088db103220b41848307033e19dc10d804d035e043405282a89ad70c944f98b6711de23b440c8b57105e35346ac8c0d061215e46c987e50f5d27ce19287b50f761fac4f98c0d0e4e15e42bd87af165f35641158b2f102927ce47088db103220b46c983088993150c1928571181a238446d8819105a2cd418483070e721cec5c382550b1e16842cf8d6b0992140428785111aea260c4a089eb13ce1ed43f584f91b26101c16389f30e361ab433089f69aeb095447088190a860c946ba82c705960b546c4897f127a23dc6c84d979b1e2bd26c4cd89143e361e6ca8a569aeb095440c82a31ab2364c0d588098fd6202433b821a899315c460688db166a1cec2cf85a10e720c94416830704aa0c2447288a711c221e45ab854309ba2e3c26489831282361a264c879171e1cec2cf85a10b1e1ce412a8b871032150c6ba82cb05aa0b64264897f127a361a264c4c9171e150c6cb8a1f1292262c51287b50a561fac6c1810d0366366605582a89b2f2e3c2a18d8b1b2a26646c3c7b50fd6361a6cac52b1a31362e4a88d8512b935d643c8b8f0e7616842c7873904aa2e1c40c8543054635346ac82a51b2606ac05487e90fd635d46c088090a56086c5a584fb0c36034c4a487989ad7167c2d0858f13f215c460688e1103213342a183251b161404576851112ea26c44ec8af50fce364c1658d6a9b27353415280a50219362e2b88c0d11c221e44ba89b115ea1f9c5c78d87821a31fe05584d6971f029426b4985899a0a7c1b1835f06c20d4463f8985134227bc5148a5b05d22e3c16c89cf1b0a2a5c6c385011a161c6c32d8ab995722ada6c3ca97133e24744b18325156e06cc6c388e110322d0c15486130c2202943ca87d315ea03142d484ea9b0f208455d4b8f94b60ba44f78b8f0a021c6c55b8901157a195455c4b8f94b60c945c789cf01520a9440e881f1682239c39384d90c422ada61dc6610e352e3e4f789a1133e24744b18325156e23ac40a881f106e2cd44738c0d0e4e15e42bd86990f5e1eec6c28a9716bf16a45af4b458b522d145b6498586a20d841af8363064a15c460688e111b6239443c881916862cd44538b8f130a)) (q (ReplayFast.packedGroup 6 0x66c40441f5973e30320a9c00905b20b2c00c829f06c60d840a98963123a267c5538a29157e273c37e8457150a15a460688db101a2cd42a385490e6e12240848af50d762ada0a9c00905b20b5416582c700320a7c0a986fd03e91f26516860d145507d600482c705aa0b2c16c829f0032054c0fa836106c60d2c181871d1562337c4978975136228cc53289d9181a238446d88e51686203459a88a70e6e04846898aa10a12151c2a484890792042457a87bf10a61e5442a8d0109e1054e1b0836306960c0c38e81530336303447088db11ca2d0c4068b35114e1f242ca8737111e26544ac8a2314aa272409085010e360afc05b80d315023424278865b0c5a2a22447c59510f222d41b1834b0a8e152424486750792041408488670a02140c287871b120622544478a98912b183469a896b0cb62552447c9d11a2628aa433c4d30bda17ac22e88668f9325844ce8a83144e29644e684570242140c6898a9488af163c6ca8ce0833715c4653415386c20d8c5588cdf12ea26c42ca8c0d11b623944068b35114e151c2a48737091219d41e481050f3a1ed443487f3089205fc22b85ee8013006414f8325001227bc4c188fb128227b42b28595106630341b1836111c2236c40c880d166a0a8c152873713f2054c37e89e882a702942a3819b02a5002600c829f00122a9c55f87c90dfa2a123e4c5690f923032004c019053e002437e888e88ab21944cd85ed0f7604a422a488f956215946d58c0c80130c940048833123625844ce8a830ae2303446d882d166a0c1c39c873b16ce09542d089f2906715942ca8809981a0dae5cf873a801300245418565181a20cc470400986a20d841b183250ae2303447088db11ca20644068b35114e2cb41518d4d1ab20a9447581ab014a02a455485950e6e151c244867507920dac224886900a624e4004436b8096115c2f7817f0fde259c3dd415389120f2457b409182a60244086401986d600643feca930dfa2ba22ccc15b0b322bd23e6c155107100661b580190f991fd61928c0d0e4e1194597857d024e04c418482a5103220c23e6ca850dfa2afa3e4cd9d11c1147e1928c0d0e4e119428f857d025a04c46578b7d01e115f62be879b1129147e0d78d59045e1ff40fb401986d60a7c00c851f0b391e96033821a8a3f0c943d2851f05960b640fa873b11de23b440c882f06120c1c5ab8325181a32e4393857504561bf449789b10f661f3456581b30552023c05745e1801a223a0fac6fd146607d44ec451f8f4a177437e851e8bbb0c94498451f8a860c9428f85dd0a860c9460685751362178439d88ef11da2064412882f165a0c2441c815319fd178649787c88a3f150c192851f0bbb238446d8819105a2cd41518d59054a0c2418387390e7606ac04782550b422024086451f8a8626c428f873b1b4a23ba28fcc0d064a163c2cd85dd0bc21f245bf89170a3e23da3e4c9750f911e962a18325132e244c4ca8a8f0f4a0b1c16582d505b2288c52a89c91b0a2a042cd8b8711de23b45a18b57105e303465c8727061215d43fa87af0fca2d842808d09150e1c6c346866115192d866c4810d02a613aa3d2c3250f4a288c45e89319972238446d8819105a351a45ec9951226150c19288bd0e7623bc4768819104a2d5c41782b1181a0c240a98575107122f64ac89951226150c2cd87c90fa22a045ab89c90a562d2a3d2c959132a244c2a188bd170e1cec3d288130fa122f64778833903223ac543481399722e4c65747d18b3e168419287c911c2236c40c882d166a0a9418483070e72027c5b047c98b3e16841928c0d0e4e15d45978b0f0f6e2bd446087c90e7223bc4768819105e20e418447c9864a1adc12a86b1060e1a6c418881911d51e964e482ab132e150c6d78a810b1e361439d8d0314a900661b580190b3b27a437e89f889df239445385ec899315d468b401986d60a7c2ce86fd00320b64163835106be265c5118a551392361454084c90a02342438d8a870cb631c2264c59b06a229544ca891306be36b41b0836306960c9438e83030992238446d88e510322d0c59a88a70e6e04842ba85770f4a06bc15487b1015e1f243e887bb018a123427747b1811a13aa3d2cb0f0f4a2bd2264c59b06a226544898dad06c20d8c1928c0d19721c9c2ba87f5161e1fc42648af502fe2d0c3d888f3114e317a3d8c99512261cdc3d88a8a8feb1a64543459d853e0dac00c82d9058e0d841af836306960c94547892f12ea26c451989d903ea16743fa88e111b6239445a8819105a2cd445389310ac2344c4198aa1009e1424409879d109e21cc56581b3055204a42f784b9129e1a3463a483385b227641af8a33151e0d841b18833117924c62808a331a262a842848a7b159606cc154809d09c20fac15f82bd0196223c0ec8c92917b07d44d88975136624c449785870b12016c1148b0f10262bd2419c051151e0d7c51982d913b207d439b8819136225d41b083630a86204c3fd8d370551204e6b687368ff71ed46d387cf000a02ba3fac32518d1167614f836b00322a3c1af8a3305b227640fa834b0b3a2d0c16c89d9058e344c55082bf016e13aa329c1af055116761af8a3313b207d44d88975125e0d841b188e111de1fd20fac58f0b36147c55040199b46039c6d1801903ea206447584af8dfa2a1a0fac8e111de30342ee8b4d1b5a) (ReplayFast.packedGroup 6 0x2dde4e9860d13a12d5613d86950dbd2a5600d801d055126ee0508cfd10aa09ec34a881b16721b824cbc09f03561912259c0a1100a211c2598123046912ce2f784b30a8e0f242244989810601fc2f749078e760d8c4af890710a613c2094cc0d17fa17aa091c04d0252048c1548985861606ac10d493995a61acc56c49318c1a2b2248ac2d716f1240e69f88d38df6263a44ac65b1701223e5aa8ac890d3034c29580fc8adf2bd43da856f0fe60a7a433c52715fd215616c81871ab22c3a415c31d1a0920a61a8873a9013297c3068a5c8ffb183c53046538642194a35bc6fd1a7d1ad6571868597be2b7216ec2dd0aa9159e2b98c7e88b7159c22d459d879233da2a6c31d199913564a789f888ff12c434286dc88b704142a443fd815e001c04683fd09e10c16224854c85bb05a42ae429f99ae350211ac17f04571ed43f941f5905e20fa0e3c02f0052322c4aa41c5864632b20e1c465161d06c6402821a830f0c8c5e6407d810601fc03e85f301e21f74451417997be2b6a0a9c3270e4e08ac18341218dfa281a050c36306c22bd200cca110c1a283a004c009053e286c00c8a070dfa0282074c35108bd02860048a168033261c47f8a0d060615c400c8a0b0b2a285c05088ed11e62d5c41a88a711a61ca440085490a8e08cc22d8329020e014c3cd88690fe60f24338844908fe17ac2f7851102fd02865058a0d0b2a15c44c3894511fe0c0c4af873b0e6e27fc1a5836306c20d445018a0f0172234c39480a10466054c1948305137e2c3c2a4851115ea203444f899a8173236c40685490a8e042467140a185d2261c4a288ff0606234c39489150466054c18d8329142a0edc1da8b0f0516061c57a847d03850066506857113be028450b80b90a220b4c4ff80e911de23b4479887916ae229c3948725003208d418d832706520712074ca17014202e4506812111c2239445385710a2221e40bc85ed01d2135a0bcc87909a904864ef80a101720b4c4ff8a0d0a22285c00c82350e7502e650b80a1058e28342b8898711fe277c4df80b913fe0b3c09088ef11da23cc43c8b4316ae229c3948725064e0ca40bc8a090b36140c62d84eb0bda118c0618cfa82f315c4295871b121a06c450a850f0cc22812090c0a113be283405c89ff06be26fc50b82c70ae22e1c39c873b1412163c29584fb0e3602dc507812111c221e441282b5038e284432d8c4d140904863948725064e0ca40bc40b9937e285c2b8898711fe0aac05c812111da2d5c394872510020c9c19482dd02a62c3c4154121970e1cec504858f1b2902e62b8871d06060d2c1b1836106a2006446d88e5166a229c09040a1941a285c05080b911c2236c5ab8879166a2e1c39d8a090b1e05344df8a0d0a2228242c781f488bf0c7c0be839c829b36542958b4b13fd02e65068a17014215c4394872506360c9c194814d0a2202e439d88ef11e621e441288a70bda07144ff82b101cb039426b41c591fe261c2b885eb08be2c3c43885ed02e6200450182e9076e0dd41bb81c308fa283c4868be50971070e4c4800b001e003444240b9941a277c50b814d0a2215c43948329064e1c940508987128a23fc2d0859f046a27fc0bc873911de21e441282b1055e02e40e181c507b105e6506859f0b42261c4a288ff02f22bd40a98b0e846b28342cd8a090b3e16842b8880114061c943948329064e261c4a288ff05d2054c5878af502f21ce447788790363283c4868be5142a28142938c3a82f31adc509414d8ae2200450189bf05f60534280850f140a1c6c4868661142905364df85710e520ca419388010e4a02844c388ff02f228242cd8b8711de23cc43c8b43114e316c27585ed08c61e6c3f9814d02fd05e64008a0305f626246c2852b13fe1c6c507890d1696285459b866117ca2812050c571130e25144ef871d06060d2c1b1835f06c20d444ff8a0305d2006447088e311b6239443c87ff166a229c090851113361efc3dd87f910de13542f687370bd605cc1db83bb063609c40508a0f00a206c434c8be5046a12e4108864d0d5a26ea050c5710a2217b40bc8945130e266c05044d58a22163c2cd8a0903eb15c45078be5140a149c27c840719e5028647f8a0f15ea144426a80a10d75048650182e9130e25144c489bf1b0a28242cd8503024100661a88a0306be27fc174836106c60d2c2b88987128a23fc394872506360c9c19483b702e600642888153161e2bd42cf85ed113e2cd439b86b51425054e34b8a0e80330d44501835f13fe15c44c38945131226fc6c28a090b36140c2f688a3113e21e45a18b3509ae13ac27388c50f6212344294009853e0c9400c800913fa334c60688db105a054c18381f50ff9115e07285ec85bf110c2a341f599a6303446d880d156a26e44be89371586261416582d9146e2ba44ee8457178e2b7a0a9c9fd06961ff46698c0d11ca229c46d880d11c221e455a897d126e2b0c4c282c705960b5416c8a3715d2277422b85470a920414084810702a6140c6898aa482a70f242f685eb02fe11fc3f788670c3a1e42004c019053e00240a989ef130625044f68565106630341b1835f06c20d4447088db10f2203459a859d0b2a1cdc696854709121eec41482de82a7002400c829f05960b640a98809154e28a455f89cf0dfa115c542873b0ad207d2404c833144e2ac44e686fd08ae)))) (q (q (q (ReplayFast.packedGroup 6 0x139a000c0091a7e00044b1891d133e27bc0d88ac1064a0cfc3c28a5b06a20b5437e8a8507fa1cec5b387391b36121413c88e111b6239c40c882d0f4e3534184839d02ae08ac0c04279923a267c4b18c0d0ad209e21fec2d5064a23bc47688f510322d5c41787a71a9a3034184839d0ad215e40a58838867f00040048d3f03622b0455e83fd08aa0cfc39c4485864a0b640268815103e20b44738309181a055c2b489f288ab0c9422a43fd801234fc00081b1157a2b044f7835f14521adc54283fd090a273c2f188e10bbe20644b1891d133e2a1405083251b1e2ada35cc0ab07ba33f2322c36306c21eec43785790af633f45aa869504f6194425b86e08bbf163c2ef45e38b1e0d7c5148325133e24744b18c0d0e4e15e42bd869519fa177e6ca85a9152d0ff60008d3f001206c41fe45dd864a01341af85790af633f432984cf014a214c275456f8f6e202c19287cc89670c9440a881f166a239c39b8c0d0e4e1abc2bc857b0d2a33f223fc36106c6028467e847f1a89121616c8901156d0ff6560832507fa11564768b570e4e1a0c55d43fd97be2aea0d8c9ef133e258c181877b0ef2296c55e8351063a0b546318841107e20f440c882f166a35641518309060e1cec03ecb670e7206ac0ab825515ea1a9c0d840019a7e002448183250002260c4a086b713d215c460688e111b6239443c8819105a2cd4453807d10660c24183873b170e2d9c39c815704aa163c4f58af50fce364c6a789f70f0a279448a82c9137a36544f0407d86c60d7c1b0835113c227943c289f700fa163c2cd89eb1b2a26f405485111a620a92108cb57104501f65ef89f48003240c1928d3f00121adc000883304221e1403e84550ae2303447088db11ce20944168b350f4e0c2439d8b8716ce1ce40ab858f0ade12e4040899111b20ff222ac07d1066295454182d51a06177439d8b87117a163c6d7407d864a115416c883314aa01f4681873a842320cc1928211090a163c2d0859f0b3612cc2b88c0d11c2236c5ab8825166a1ce42b784b912fe26641fe852b05962d2a2b7c02b005a24f44ae82b51b2a252225cc8db105a0c1c12a806d0f6a202c3f58d7489670844242859b0b1e20cc5418daf0596177445e4485864a1cec4768b5717990846419832504221cec03e84558ae2013414fcb93181901f616c807d102620cc48989590fa1084616c807d10260c9447788ed10322d5c4178a95009a2c946ac8c0d0e4e0c241838a8d035615d434187b71072202c3d24001864a0d2c1b1836106a2000452a8c2312a215c460688e111b6239443c8819166a229c02689c50422135c22a858f0b36361a108c2ef0a06344c52b404d85b226aa000c35f0f0a00042c7859b009a0a7c6d783fd042224f44a48d9512b90ff64bf898b1b2a2662108c35f0b1e16542cd84b3064a30344708819152a236c41688e3167221e439a859f06c20d8c05087bf0fce0ff424280a50156043418584b90d2a09ec10886e10f32178c1e284d28973303446d882d064a0d8c055859f01421f9c2ca80a5021a0c2c4708819152a067c32244b39462275c6ca8a9e890b0aa40f581e70366135c2f186e315910ff61928a950b2a2c941528d591a9a06ac0528644853f15c46d7404d864a0b6403e804d12b215c40548c29181901f64ca85710152144403e404d85b2204c2ca8325009a303447088db103220b454a8b25054a35644cb404d85b2204c39a859f0aea15c42ef891313762a32000c35f064a26146b18c5f11b6239459a88a7131200042b2804d12e22f7c4b6417f912a2572026c8db166a1cdc4708819152a2394453880d105a0d441b08363009a116c05c85470ade31c41e4867500a23394050404d8e6e20641a8836106c62a345ef86af0965000662f88db166a0c944708819152a23944538b430ffe21e445a836106be0d8c1a5804d005e00040158003005200b44ac893d12e225244b385710d1a06cc32682a903e634e468980ab09e209ec2688d80809b317c47288a71312236c59a8737105a23845a188190ffe0d441b0835f06c60c940bf804d00a206bc329829f08aa0ff405285030a1e1214050879d0f7e08d43f388730f5a1fe42f7810d007a12e418586ad04f61b6410881cd03e5121635786b91462275c53c8a9f1af62b4a1fec35106c20d7c1b1834b14462a344e486af0d5a02843ce82350f96215c2f78d13096a0ff4540429f86c20d7c1b1834b0ae2288c54689c90d5e1ab4050879d0f96215c68980af15020ff428487b082ff317c47288a71312236c59a8737064a238440c8a95105a21e445a8c69053e05fc02780ab055206cc24286d518e2028236ac879109634f426d44858a1e135a0bfc737064a206454a835106c20d8c2b781b30552029435d87f1014205fc24285ee8adf31c42b78ac8853f1cdc54a835106c20d7c1b1834b14462a344e48bdf0d5e02843da880510961fcc6898a81053e2fc402781230bde1b6436a8a87036631d2634c57718d126264ca8571131131c63578ac898d315d42b88cfd0d5e2a3262fc325179b3034393857119062a324c2c32505b22614470881911d60a940548a86930b0b644098361064a303439385750ae21594489899512b22a34341869519fa1edc357880b0e6e23bc4768819105e1f3659287cd13090016002808f0ca6086a5e3c1e70dc52dfe54d860d1531) (ReplayFast.packedGroup 6 0x1204154433f814a133c19f448183d606ac0f3821b0dc60c2c240809109e1011639b8bdf0d5a1abc329809d014a03fc429804508261a3c4708b4309e20f1c483468f981a0c9c2f4465381420c9432982a9035606cc2f48c0d11c221e426d83c50c3d17a62bd857919f914664768b5708971c9c3468aca87930d841b1873717be1ab435787bf10d60f2404e80ff01f2011405b84130a3213ac4408b57181a0c9c22543c981420c9432982a9035606cc2258c0d11b6203430f83c90a8d112e2b5856d19f9110e4ba844b1362110c4768b57181a15a454744438e6e1abc59281ab1ab20c941528b2d01422a3c6a680a50ad233f43ca8c0d0886177646d880d0a8d112e1b08d59165a0c9422588ed16ae20bc606872713622a3c2bd85790d0615ba225c97513621cdc3578bdf06c20d8c59281ab1ab20c941528b2d0142112c4408a8f1a9a17746a28c0d0bcb1fb4473444b864a0a945ab882f181a07146a24179902a2cd40bc442b860624fa057c109020a02ba16fc56b05bd10861738d2e807b00f46a543fd831e1812081c2d7135500f669f800107fa040c37d8979136a2b8c5338351063a0b5401e401986a20062081c58f07321bec57187b1159a06cc326810315461bf427c8a9107e60c8c4ed82d901520a9c40d885f0c1a2b542038a7d0076144c21043238f0e063c17d86050c121c6c238842b092602ca081c78707321ec4566864d036626dc4998935136a25e42c785ab0b52168c55986fd1522179416c89db031e181430485610b0a160c253805b04520fd4402844b0646139440a882d166a1aec30785df0c26040c65a43f595ea02841fa444b8c9a211c587868f06520f8445c87b90c1e184422545e58f0e2b343268933136a25e42ed85e51036205440e88b7166a2d043f083290bbe1834309861115ea2b543ca8863014a17a44ed818f05f6181438d85610cb6135c2828a7c8bd30294283879301761dec07545e58c9a06cc49989b512f20a9c2f280a915ea02844ed818f0bd20fd23d8c933136a25e42ed85010a7214bc291853513b62a445518a7d030e02a42d585a911de177c57a87b50fe61eb440e8b410fc21e4c5d9812d03051eb632880a905b2353442a818309620f745d987df1a851eae4e887a58c1e27523bdc12d0afd1de651586858c1e28ba1fec3fd0d09061e01d80a905b221e43ee881909b203b415381871ab20f741e280bb1b211a163428d5302430b540904685911e298a1fecd3f00021bec56681b307fa140429c852f0a6a276c54886d914f90ff63488acd0c9a06cc49989b512f21e1c37e8a910d0a23bc45a881916860ca430886130ef20ff40428a7d058e0b6416589db146a063c07e84ef016e2a8c28284ea8ef306cc49989b512f21834308861315aa0ff432d82c70e351b6616c80a90dab0f7c59f469195b2183c564403d807a00622f4c4a70c1117960d98d8d054d178e04180810dc5177e1b085998d621ce22bbcd6f0366268a2bac861103913be0c7852517dd13961918d9887fb35646a682a716161eba194c3e10d1e34e213ccd19143d053603e8ae114ca04861a880191a0e1cea074c187007635642d585a901d21ce435887b515ea1fcc42a81830962139407740e98e6a33f425886dd08c6350a03ec2d514c900f6420883f107a20644178b351ab20a8c184807d060d006618e8d148013148457f40018012000450d89df141a0ff401e80190f0a280c1a882790b1e166c50481211002239c5ab87a701d226fc6ca814c824315c4090414d829a0b3c4ff42798f0a280c1a882790e7503a616d80e884f31e1450188ed16ae0c7c50788211425006601e83fd0002286c4c3894511fe28344ef8a1504f2163c2d0859f0b36282400c8a050ca212d427783f50f760ca446d8b35167a1ce21fac6b104ea0fd2277c4b50ca2167c2d08987128a23fc1b087350f760ca44718b3909dd0ca619383290f5e15d43498724865315dc194872889df241436e42798002286c4ef8a0d07fa00f413c8a14864f0c9c34a872684f309e439d88ed16ae13ba072cb4310f2039427544ef8dfa281c2b8890c84f3261c4a288ff06c609e459e873711da23c45ab8b3916aa24342bb89051aa9115e43c8b43114e135c22b84ea890b2ff439244558f761efc40787f91a220a0e141822f064e1c9a1fec00114321bec01e43f598361ce21cfca15167a286a00cc52709f2101c00c433f818a13aa13cc64d141d06c616d817d073d00f650b80018012000449b897d137227f40d8832515d209e416a82d914d21e145728acf03661934346872711c2238c45a87ff10322ce43068d3905522b5c30886130dfa2a4c1ef83e11b1e02ac0528a7f0f561e6432d803d0f662d5413d86a3174607ca13cc9fd15d22b3c48088eb15ca207c3c288e712dd08ae5fe85f283ef13bc60641b1800227f44dc897d126e2b0c0048aeb03621dec3bc8a6915ca0c7416a827f04562b3c0d988df0c9a206c5b98b390f4620fc0fb81f111b208e41d08d1b073600e412b8a3713ba05cc0bd85e510d21b94552868f0d222c3c2cc422b93fa1dec534877915ca09fc16a831d137224dc56781b311be193440d881516e62ce43d18837107e07dc0f888d904720e8468d839b0072070451b89dd02e605ec1a5886905862a9405b84eb0bd21424372803d0d1e1a443d687b283630004574418187ea)) (q (ReplayFast.packedGroup 6 0x12dc20a841909b10016034806b000a0432022c09102f2238c59c8045010602044d1864d0d1a1b92022c09102f202bc46d8b3517be0c944708819152a2d0c0ce82d906be04840228569017200bc01589511292259c49e84f10366063c4ae82a9013a108205cc8db166a1cdc1b0836301722b1a022c17911c22d0c0ce82d906be0484022802f127600ac4a88961129224f43c384f11b1501160bc80af11b62cd439b86af064a238440c8a9506c20d8c57a8d8f02f202bc46d8b35064a238440c8a95033a0b64163835f024229744d289d115521e1c0c780451b0502be46d8b350e6e1abc3568bdf11c62ce40ce82d906c20d7c1b18325095e19343468dad015e020c04086e4815f238445a864d0366184469c881905522a5446d880d105a238c59c8af5038a1f2c42380b9015e118418241c5916a19340d986110c2634e440c82a9152a1ffc57a87bf10961aec3fc80a3039a1fec028827b07c61b9420d81f282f30c9460687270d1a05e4090835f064a1c9c34689a31242259c3418693064e30340ce82d906c20d8c257857b0bd212cc3cd87b70d5e1fac3eb880b0e6e23bc47688f1168620bc59c8a5d155227443c38d83067e12020cec36106c60c9448089671242268c0ce88e111b62064416880d166a2c941528d590e6e2f7c0d586af15ea201410d830b024a023c5878d4505be1e520cec3250e4e1a0c3498c0d064e2404490896706c2053467e86af0e6e23bc4768819105e15bc0bcc569095d054e1928c0d0e4e0c9c341814d0d260d842f484b30d5e15bc64c8736829b0d841af8363038a049c40d88150f4620b459a830b0e6e1ab435786d70da6053410d880b100e0f1c036414d835606740f84091864a24ac4d689af018a1cec47788ed10322d0c5ab882f181a1c9c0a983070612049c232879b0fd6053416a82d90596298c4eb8a310f0e1bf4546856915922abc04881b31b0a0aa454f84cf09d5053609384650f6e230440c88eb0ce61a6a062c9ad12560d2c1af836106a228c453182e90f0e1c6c37e8643057a2a3456481c1018a0b644eb818f07760edc12f823f011103160d9832511d6206c40f87a311ce07c46068727045e0a0c2bd85791619027e01e832500020314570892f12ea26c40a6850102f2110c04f82d913b214dc292853114f62a8454785ab0b52085610a88db0a3712e45b74215864a303439383270af615e434686830f361ecc58787eb15ea177c47788ed168620bc1838309042a0434048800709da0fe43e0444382f226c44ba892f064a168c2258aa111c2149428d881913b20134547409f82f226c44ba892f064a110c47088db103220b459a8229164a0a9418485df16ce2a3c0d58157013e2bd2221c179136225d449783250bb630343fa857b0af208a440a804d085627642d58525154105e628089b112ea24bc2ed8735088605e416c89d90a6e14942988a7b15422a3c32885a90d1e2384471887916722d5432284d30d72135a23fc0ab19f9110e1a8836106c614044d88975125e176c2d285a301421eec55087ef0a42149428d8a7b13b22a3c3d68b930d1d05e639a89b112ea24bc192817911c2238c46d8819167220b459282a51ab206ac2218a8f009a35344ec85370a4a29ec55086510b5211fa221c51b088616a4550417986a20d8c28089b112ea24bc19285db181a1c9c193869302f21a3c2bd85a90f362a843f985210a4a060c53d89d90a3302a40268b7d176505e628089b1125e176c547852d0a6229ec4ec86510076147a0a6c14d15c205e446d8b351aee1ce2225c5a70b4a0c9460683270a8a15ac2b68309161e1fb457a88f50bbd10ae1928d6b1072339c2ef4229864a20b459a83090bbe2d9c0ab89f2829b2b842c7835f1466053416c89d902f2238468c88191542168c57082d913b205e446d882d11c62ce4470835114ca063c1af8a330e6a26c44ba892f0b1e0c945588d19154216a4225842b045207b4349869503d733f427281eb178d08a64ba89b101422ac443c836106c624bc2ed84a70c0616142c189430452138422e804f09b6186c30e879689c30d841b187bb10de33f425b80ab17d1013e3f3804f08ba136c0528d45021a067c18541ed8dba07b4370442b951e1604215444b8ac210ae30184a71596253c34686dc82f30c94225414d88562b82083c3070cde1ce2062c03d064a00040a681070a022b844978975136205e439d88ef11da2d0c5ab882f181a1c9c193830706121a4c0938b0f0f5e1f4c3f2842b05b20b2c4ec8525154203145b04179936225d4497850102f20b644ec85370a4a14c453d8aa1151e0fde1e488ef11da2d0c5ab84e707ee1a3a1e4c4b306be1cdc5ef86ad0d5e194c34780a511c2214c44141798a020c940bc8b25054a06ac1e4852d0a3614c453d8aa113b2194401d84430d5e12ac1fb873710b2108a221c36106c626c44ba80a1013f027c3df43c9864a2a3c221804d154214944ec409f936225d44978501064a14b42988a7b13b2194404f88550f321a4c25883d50e4e309c6a14107807a0c940008ae1020e1c7421582c705b227640c7870713b20d7c519834b057e034c55089b112ea26cc49783250bb61334565894f03661a3439388e111b622d440c8b351a720f2415483d3156202742c084e0878f1fe40148d10820f146439d40c59686041c08480c5033e13c41e387908903) (ReplayFast.packedGroup 6 0x1a8c6cb802f005625ac4aa84ed02fd006600c82d90596014419285db12ce019447088e311b621e43ff8b39105a2cd418383090bbe1ce45b381570d4e1ab425c8af50f761efc2d18545100a22243fc819f0c3e086c0e683c5035e1a5413d84d30a2e19440f9841d0dc9019600c82d50596259c16c80510b1e0c942ed8c0d0e4e0c9c22585790af61a0c3cd8053161e1ebc3f5887300ca16ac2d48af50d6209d42ef88ef11da23c445d882f16720c1c184819f04a2043400387c30c921b8c31883f9096d01964e8810704f2295a028cb4d01ce36b419285db009e23b42ef8b67095e06cc346872711c2236c40c882d05520c1c184819f0c22055c0478af6809f0c945ab882f181a1c9c193844b06121a4c093857c803324044d1804f12022e74192805100da013c5ce8003107a205400c8064800730342bd83270af21edc40583250e4e1a0c2b4882d166a08a418385df0006086a032c04f181a15ec1938901173a15e43cd8899064a15a402885db009a0a942678065107210ac2d68309005e00ac4188b4309d901960ab85ab02b20c2441888250562041c52e405180d2019403585a51ad5013e5ce8051009d028e41f801880a324044d1404f92020c942ed804f00a201b647088db103220b459a8b251ab20c1c18485df0e7206ac0ab86a70436202c4b3806c80a31fd46d6844a809f16945b38b9f0fe900a60228005064a176c39a804f0a0214e429785230a6a02e401482d9139224f447b89c701221a3c32888e111c6236c43c8b39105a2cd43228b5500a2135c349847e80530c9428080b906a22e7403180910146207440f87e111ce1a3c0158029127a02a407640a386c20d8c192804d1a9a2c941528d59127a06ac05285e90d1e2e441ec40918a0216a424584831772272c328803b009a15d42114063864a02e44e48959150229ac2d186510076147c47088e311b61f7440c885d16722cd4074404f800a1cd402283250bb6018c06280a311c2238c46d88b510322ce459a8a95009e06cc326868d09ca178c1948b5503da34e458787c507be21c425b404f864a028c4708819152a236c59a882d11c62ce447280c505b20d842ed89671346274402886930d2a1a0c048804f0b4a028467e88050156048c0828132809f176c06280a311c2238c59c88db105a2cd44b389a300a21a54349832510322a5416c87350b1e04842d4804f03d504861af835113a2041c6118d1914ad041e4e887871b062aa2048c58f012101461928819152a21e416c873506c20d8c0f687c5014219143dd886f1112013c2d18051096e194463c8b5503ce1394587405188ba12c428b84d2809f0d8c1b0879d113a1efc1928819152a1cd432280a110f216b4028845d009e136c30d861d014a1e62028c36106c61eec4378325152a191425b865116aa1382027c051009d028e19287270d1a028a062c73506c20c942ed89011242259c4d180a311c2238c46d8819167220b459a804d1a9a2c941528d5903560294062810703d21a4c3418cfd0b4a15ba083c87906c20d8c3e280a10f7633f41ec8795111212c430d85170b463512062c32510320a940528d591a9a15a42bc856f0c36367a051c35f1346259c490834b0b1e0c0c606868f0ac215a42d48d5f0f0e18140c5818d14562aa454c82e90ab2246408e4063808a001403180e71b5a1cd419284af03661934346872718f2238447188db04f622d440c8b39166a34e454a82a903da1f1422e80a1161e028c35d40918ac2357c3c383fc80c7011448084ae808b00144b8892b135a011403185390a5e275c54682d90121018e4d6892b12e2163c192806301220b5416c8a6313ae1e1c0c786050646158427c8c0d153e236c2d585a90b46146a048c3250122238446d8819105a2cd459282a51ab20c1c184873916ce06ac052815704aa1efc03687991016173a048c325181a1c9c2bc857b165e1edc58788c101221a6c4758815105a2cd418383090e722d9c0ab825515e9024603388190c360a940528d9e80cf20c4477810680c71bf45464045935a24ac4b88005064a176c1b1836106a2031428085390a5e148c29a89d7151a2a7c53c804d015216a40c3881d0f7623843f087ef181a2ecc2bd8182800b0c9400285010a7214bc2918535008a02e4048873b11de23b440c8b4316ae20bc54a8c0d0e4e0c9c18383090d261a0c093879b0fd6018c16c89c9139615a45b04063864a2a5409387b710161ecc59282a50356023c10d806700c620e43cc8569150206045354091864a02e404882d9127a23dc4e489cb07ee271a048c3250172176c4808b9d0122238446d8819166a2a1c026893d0792272a05cc07f12fe265428c899281230c9439386830d260c9c6068901029a02446068569064a1c9c3418327029a1a4c1b181210f36054c3f9802b005224f44ae818309d603bc057c7e3110d02464e48959122629ac3d98cfd0ca200ec42686af09561cdc42c83e6808b0c944b8892b135a275c5468a9f14f20b6402680a9030e00ec40d8815103a238447787a3106e2d0439d895f0e6e139c26c836306c20d44316848d082e1152002c3250bb60244022873b11de23b443c881911762d5c4178a95181a1c9c193830706121a4c3468683024e268c3cd87b7161e1ebc3f5880b10e2259c2578569000a067c10d80670d6209440868007014a1f0c324863107ea))) (q (q (ReplayFast.packedGroup 6 0x120e05482d70905204e0a183488fb30bec1db40eb8592140c05f80a902fa2c5c3ec80ea888702fc0548507059a2c5c4118827166e1f843e384d70ac2110a091c123162d202e463800d001e002c44d45b98ede2d8c46385230b7213ec3a384f9100f05ac14c4805807e082a3fdc26d0add1fe650f83e7138115be463856e8feb066c5f1427985b209e2001c73100051fce3aa88328db30b4436c47c38eb21f0a128c2d504a109e6327827888bb1d8422e40b9803a02e2072c50701c9000e14e800284ab0b3412a445f8ec6117a11ac07f04691fc649289a689931b1426447ef8eae3072048c09901211fb66188a208fd7231c006800b001e22aa3f2c8170fad1f7e46386cb09961f4431f44cf8132133a3ebc8c70016003c00685448fa728d437d8a328fa3231c5bd456f801a15ba3e6c7e310f91f2e19782c905451f162ca85650bd51f0e2cd8bde8f830e0c15e445791c2115c47247b98ca2347a3dbc32506cd1ed605482cd0549167e2cf8b6c8f630c9439347ad8022008a35fc3730e9116662cc86be8f53005420747a38d822ea23cfcc050e711e761e583ee8f2f166c2b884e719421c923c9c0a918411dee01281a687cf0b5c1f3476b85de037a247c503091d1cb635388cb18dd1c1e3ae859516e9106e5a1841a87bb15ec39442778af20f74269419d84ee06722d5c2d101520cbc09186d8817b02f42d584ea8dc720dc59a8b5e8dc30c7c39346d986aa2c5a0bac1750bd91b5e08d83168dab1a0c61746d38ad21c9235cc45507391a962b88c128d43046c2ae469596ae304a347cc9703b9025607f80fd012a03820a6c43f029a1102337c2930de111fe160847f057d07d61a688d903ea0c1a2ccc79d1191093612685988ca709bc1cb80770d9d19263b08c788c8b11e40a3805a8c5b1d7c4804621906a151c2a4873b09120554047825b19dd132632c84a983a618ea095c4c90bd617b4254812b1621187e1be874a8c071dac2f4c6cd06f61d222f1c98d001a002c00788a8829f1ce45b3814f049e2bd22e7c4c30f12182a2d4c63b0b5218e22d6c403006d16a620181d9006d05ee28180ab02f621dc26b458193020034007800b10d915f616482ae82f705ec2b985ec84fb1a94509419d84fa2c42062c19d018901a60ce80688aeb06746bc456f833a3522038c19d00e115b60ce895a80df06740374033833a00ca039c19d00e500d60ce80348ad7067462c4037833a00da2a2c19d11f1016e0ce805a8a6f21241f24531828e04ec18a45258b461cda28fc1410325146e59c8bd08a33166c2f543e1865e1cb205cc3e107b602e228bc4c30cae10ea245c4ed091613aa221c4eb088603aa0d6c1ad054d13c6054803c89c314d41e244d18cc61c6a14fc29f1649133e0b280de897319645c444b78b8a13ea083c10711c112ce06d82c4814f0ccc05382a08957168c275448d897e1bba241c17d01d505462f68bfd183901ae32e806a829f053c0a8873a890301d406f447f84d6077a22ec27f065e31e222acb57107d06660cc82a288970234584444382e62f22215c50710fd10962b48728884315a426b441d966a2e6a20dc8ef173508b619582a3045a0e6a049c0a50125105e32c863a882320fc5ab8c1c87fb0cbc1aa82c911de23d40f1c819104a1e9c15182af03c60fe21b5c7570ad2168c1b58c1c87f30cbc3ab839a86a7088c18b40c385920d4c06182b087ef06bc6c843f586920c4a1f3c32f015215c42888d7c87c702a4283887b0f250f662898d608793141c3c985a30f5109e60548278878f15c426943c58f0a30ea1b3cc290e4d0d8e0ee864082b30d9c15881590e750d862ca873b0a920d2c080831280cb14e4032433f8152027a194c36319610c9e2c88bf0864716cc3a541838b22060a182cb570e4a0b7e59b862109a50a0e31c863f0d8a077213dc6110c261e4213cc1b3084a0a9a13ac6990c22184c58440af815e03b212bc27f11b1095628380a917c221fa128c1b304fe08a646a8841073508560be879310ee17b20f9c65b081d07c61b987710e9507b65a184e683d7059c2af41e787c20f6c58441cd8a0621fc58a8d2c838b183c446419f82ce0e320cec9230c1e24a20c3c1630329060e3b28bf08303015c02a86a082ff198422041798a0e2f2a0abc507015221ec26c4153898610fa0a6c3cb082104ce261860a824f141c3c941238f3e208a090c31304760c62083c32f05aa06cc46a40e982c6021a073c9a1001a002c44940c58ab2157c0a3846d00b502e60d68b0681470b8c15e409f864a15a46be409182ca0372036c2b104ae0aca035c1d505da0822034c00d001e00ca032c18f01fd018e0a3834680a316945b6404f87be2b32022c60f13a100f60d986d4805306cc36c40198b462a62002c18f05ce03fa001cd4b007a00042ed809f000a011401480190a7214bc2918535173a0c9428080b900060b6449e89c91396271c04885ab0b460852001c3250a0202e402780910006238446d8819105a2cd402683090e7224f44e581570b4612e2001c325181a000c2b485790af62054026893d139616ac215404f864a02e44ac8063009e028a00cc32500a200640418081134619343468c770dc9014654a8921103e1a34473872680330144192801903661934346872711c2236c45a8819168620b459a860d0c520aa418485df0e722d9c1ef84d102ae) (ReplayFast.packedGroup 6 0x6461a28c271886003c0058964826f0d146138431185e322c2ad8cad0726329c63b88fd08660e9c2aa84a3026e1c0c37d81910cbe30f20c8ca4d15d2064457043a387560e8c39741378efe04dc1d2872e995b0d146138c4311fa15722adc345184e109c1a5855b194e31dc47e85550b621bd4330865b0cce2ecc37f8858994f0d142ae455b868a310c47e855a9887171c2aa455b8ab6155c007800b0fa21d1441d8641188523f6007800b11fa0fba64cc001121d2f863078a448deb163c2d88ae917c21cec4768b57151e2b2c56d8ae7126e2afa1d3c7810e5e0e9c30541378efe1bd204bc097026d324e5718a670eca2b02645c26b04de109c3208c3c97672ecc5758ae30eb22b02641c9470e4d31fe5278a1914ce237c4fd4c7787da0fc400988fc886310c423783f0884f109c1e583ec985f1adc6174c7598ea2bac571875b14cd31d65d4897698e329741978a0e98d313cc2074c6384fe2972623c947188e2b3262fc221034d31661c28387001930be00a83ed185e30f25d4c7531751311e56e868115c530ee186855c985f196c69f49978f4e265a613c16f02ce155a610c38b0712003242cc00110b104de09b811c98372f845744a4d8002293260cc0fb01fa04f40114bef9496298c50a8abd122a275a5c9cb93150d156e2e3855a97d3312469f4be197c22b9a5f1cac70d662b125f0c755157d2f365758aa30b362b025cdcb9b15312f265728a9f0b362af25e3c3ed178b196c61e4bb397662b943aa8abc97671d4c5d94bb995862a4c2818aa497671d7c5614ba995ca1d5c53148e98d4e23a25d1ca0f07ce27425cdc59b156d2d864ec8b61166e2f2a5c9c571156d2df61a2855496f71d843af8a5a96db2db45bd89c90a162a125bdc5030a0e273a5b6ca97150214444e54b638ae21b52486c90d15cd2d7e4a38b5e96c3208c51989d919822a825afcb5716ab2c043928a550ae2296a5a6c1650132038256acad50ad22aaa1a3c05700b20d1a1aec78911810d6e1ad835d15e92cfe23784750c152cf61ba83ba965f13e427d840d01a201a2596c10519e118be203862e965317342e5856e82d305a418c89070476088a415c45510552c8e4db8640935f076c16289af09ee333a58ac3250f622c362f283089617158c6964b0787120e2c0074ab18cbe256a54ac38b01aa0b124adc6cb12b527ce06782c2882f1b0420b49bb815228e404f8a66936f102c01b49b381b611924d7c4b3058a236423289af006512ce1c584b2873b0cbc1ce49a5881a0ddc1ba89a4935f102c32049ab86da0c4a4d3c0d909fd269600688ae93431bdc3778241052923d62e680db0c6e13fa324c27f0c9122be205840d001600da064c00f00160034457408d811a03220dfc20b041208f40df462f8cbe18f22ffc493081d152e0ed83890579119636586cd00d1112e042853d01f50cf607d80f5026a06542ff874686770e0c3a742b185f20ed41db828d0282016a117c37d0e91070e2b4854a829f0cf419d805a82631d5c1aa862f0c2e04c2096c32f0eae210447088ef07f20e740e58c1d045e053c09681c2845b0bbc176804081d3182c07486008333158c1ef8d0d10bd04c619782c90e7223bc47688f5103220945ab87a7055e0ac460e8b01045a0a940cc813108ca112a4ccc3891195265e3b2827f0361263654e860f1531262631d8bc50c7d261e3668748930b0ce419b805a93030db415e48c78e921d2c13484a3001519164638644818b231c062497d918e36122bac8c70ae90036463800c8017231c005400f918e003a4bcc8c71645132e46384ca8083231c0204043918e010a14cc8c70531016e463805a92eb2b3437d8aca92df195c361895b880a18f23d1c8c70ade002c007800d006e18f22c4c6c10f4618e420287d08b0f231c2c4858700b5253e12181bc8bc3231c00785e0928b231c2e385c9188d250e572835514c524fe302860908e202ca49dc4550dc124de2b88c34926b231c32d843b086e14ec0204807918e0b0431f88070c7524be34f86dc92531274491c55f1666155448fc13b1095243655f875f15c1241e0b78cbc920b18fc31c826d03b900c6463800d0016003c01844d185f21e1426848ff8cba18ea47cc65f1651236606c82c491ab01d403c840f0026037a465c6cd0e9d212e0b2884a9193044c18b48c1831e1822401c8030f5d22f6363874681af035c03744858dee1bc4253867f090a17aa101c8c70406010245cc505186122ae38787090c0122a608b839100dd22763928b9f16e9226e0b6816f057d226660c8b9f0dc1223e06b81170135222629184f8910f076c31d4883980230d243dc16f0c7618e424f87d090ef2e7c41446bd966a203439d87370a8e096c24486bc90e7075c0d348718d0e284a437c8c70cc2130c29a83c50c020bec17c804102fe10fc1e5802690d71bfc50986ff10d3183c50748638cc214d421b486188da114a42fc5030b2217aa42cca450c1a291a42bc91f13c1215616482d513c1214e2af855502760472426c0550b19212e04c811c907b280c4ff89bf140220e6168834d08bd20ce3468831941e307452e441f8c960f7c287841e80d3231c005806884fb285413e8a108337066c5428569154d10a6214842d08f5206e110831088d311a42af8555027611c42c64469892211a414b4817868a157c2aa813b08ea163210ac5110429)) (q (ReplayFast.packedGroup 6 0x261a68dca7d152227ec5668ac104f2276a1e3c3c7086234241e6855d02260b7469f807d1a361bf41a280790bae061c1e58013178a0fc404280590e1e1c4437f84fd00460d2407f831101ba099415e4d1b868a0f3416e800f094617042ae81130dfa061c00a80130bc21c3c38886ff057e0af40118ce303be03fc68bc65b01090f1e68483cd05ba34fc03e83c70b8e1dc435ac00f130e30f21e3c4311a120f3416e8be90b1e34fc03e86b7078e0d141e986430e121c4437f8bcb063625dc6238691131e1ad46418af3116d342e5148571144530b668d8aba8d6b2b1c5c98c2c878f163c00784a30b820d1400a83d30c86178417482bd0dfe077c623898f0cb60fc44bb855b00b2088c188831b1906238446d88b510f22cd445b83c70e6e1a9c56445e1879600542f0443197d234fc03e832308621ad44bb4c4f951a2a7c518825513ad1ad668b8690886334241e682dd0b62003c03e8d3f06462fa435a86fd068a0f3416e85b1001e0c8c2ae81130b1e0f4c32184310e1e1bfc45889771a8e342c6ad4b139ab625da458cc4711de23b445a8b57116e2b344588ac8916f35ac62748b1958e283c6978a5c8d6b0d144bb86fd0862311c3c3858f07a6190c38787110dfe21ac305818f187a196c5898bcb063635ac45888b7166a238c64186b49ad7183c69c89f497970c4412e83b489e329dc4fa8a9d14262a2c4ea8d6b09e12c4e5638a871592283c4e88d6317be2c4c5e54d6f85160ee2375c6eb15d62b0c3b18a689adb35ac5368513139535ae2828507138d358e5398a870a262742568cad11489358650381b313d1357e5098a8b14c22aec24189d49abb0c6c1244285866e0a126adc73b16ea2f7c4a14285843a0a125baca6116ea28ba6acca15157a2a7c5468d05146207344eb4d558ebe005a6a7c76d18a135265178a9d04aa27526a3c9390e6d3516517835514c1350608c8318992b2f7c3538c949a7b127c251864098bf317c0eb800c95af087c0d34ad395a61d4c56b4d3780e201cc037856a9a6b356c3df4943928628c2698ca5f06aa28b2682cd05151934be1978ca89a3f29743438a609a3715c45454c5f98be0032671cce301bd174e03c85d29a2f1d4c4c74d158006283a685cd0b1a23076c15e4d0d864a0132685c71705de03a2684cd3f187a196c37e83ec9a0f185453b4c93826e324a2adcd0b14da156c5404cd399a62a8a682cae30ae22af2191c76f064521de43b88009a071ca43978a5114021fbc51c4d018e521cbc5218a0118a628e267fc72f0f7a280267ec0cf00d133ee394872518ae1a0c525880114c533de51d835114a50f1e56e8abb078e2a2a670c56f00d20b0a581cb0319c22922679ca4b00062852678ca490006284a677c0990065339e6bf8a5099cb293c52185711479338e0b681650aad291e523873699c32f7c5254285850a0922184c5590aba171c2354253953621fc4e9421b86160c24129821a8f7b0cbc51c413982721ef266fca21171a28b266bc865133d334e54b8571150133366668a2298c7318c4f845458fae333c2a24ccd869a2952523ca470d5a28c44af8a4a948f291c4af8a2c997b2a4450c8bcb13b532ee5258c0d142932e634687b089bf137c0134cb594720d5450e45cf8316173a645ca9d1576322c5c34cb183b60b12657ca4f06be28d2656c35f121d329e527835114cd322e524835114c130ee005811c95a30d3452e46f58dea1ca461a8c56907b20f4506493992721ab43538ad080fb01f426f8d3f00fa11d4617cbc507e1309e133826104910d4e1bf8352978f1b2c61e46e782de1b9a5bdcb7b15cd2df65518a19146a33044ed4b7b94ca1d8c55f4b6182d601a23bec72f0efa30325afcb5f16c22af43ad8a5a96c31d643ae8a6296bf2b0c572876514d12bb60008a5095d3161402d4a4d981a24264848a14872f01dc1cb49f99826292247ec26f0e8d230655f8ae10eca29923dcc77711811e3e5738ae10ec229923c0c59b18051dfe0b58167013601ba3bec5e5060d1cbe192831f14051bd6522880114b91bae3758ac10eba299a375c7570eaa296a1cbc079072d1b9e03b816708d6157a332ca3113ee298c1fe8a148cb3002c24d86a0812313fc27c852b012115ae36787d6886728fc0018a08875f2b7c3418ae4874f01e41c643a3801e25921a2c65d187906465398ac713e22adc3dc8ac880fb1adc03e413796f6298c3b18abc80fb0d1409b8191074e1c2409b8345032215541d387430e06322c6138c2f06960f4c03e8a8f0cb20db41d18781075e34942ae811b188215ac00785c1169a2bb45b080f9086614f22b5c3ed0ada10cc2b546598aaa0e9c3a18c270f1e16c41c9407d826e0d140c88555074e1d0c3818c8b184e30bc3bf86e70dd61df41ca86f5001e15742e0830f061a044c62081951a4a01f41f4866500b6109e0dd824880fb2bb4213853d187a19643208085057603dc5478acb14f627e44ec807d09e11bd61a283ed0866157408d83ab8ad615b21d3cc3b0e5d06466458137068a309c2138c2f074e0eac5be8191178e003c25185e1987a0d8e32e836288ff002c00b419183220e9c5be858f068a309c1a5836d08fe003c2d8886b1766263c5af897711da1cea2adc50f152d11fe1a283ed0cb6199c2ae811b0e2200cc23f43ab985e322c62483a783220d14613834b0aaa1bd41c9c00b0bc1) (ReplayFast.packedGroup 6 0x93e127825b04b2235a034c56f00d230e42f14dfb818213b26fcc12104452d365a680fa9b7f044c18c4131859204c2115c22b07c130b61c28c59070e003c6df48c98c1e30b209fc195027e23226fbc075023215642af846d1996213418b8453002a088a697c539012925163ba8df7117a25145868d2e9bef1dd43a588bd16192fb643f8bed179d2d9617c86670e3504c60988b649bcb198c6f241338a6a04ca6facaa50ea62a7a0a6c041029917f617c85fd09a12e9e3c1866109862e9a6f9ca5d02062742652c78505f20a4c66285d702de32926f8c6f70117022c3784dd38016003c006888c878b0bec29d83c499c30ba41bc8ce08fef002c00787f69ab71db4697c6c90e912c7e29d803f0cce33742eb816d02c62c7a67bc2d713811fde00688ac836f1ebc3d987910fee029415282a905aa06da396c32f1ba5066628181988d031a04396477d853a1df263bc7611a5d22761c4889c82d305bc0b44bcb8d9a221a432c6670a763792310c01b0c4104ae432812a83232ec40c8433d812e0cf2242c755090917f63c485fc968b1cc46ad4131805a04c2428c02f10a1235e16488d68f2f1d543cb43fb87f62d124d7c36f179521de3ab8876913b1b344d7416980ea05a2437c78510dd15ce3ab889c82f715cc0bd40298a2600a23e2c7550f89217e2b1885e9247170c49145898cae1622494c5bf1251196632c8b1890c7130c431457583b615d2634c30318ed0b461cc82d097531cc45d44645893e31a2040c2470c8901fe03f8081074105de0bb85ec922b33dc5388a53140a24544e3448f941a26fc4ff80bf091d094e1298a2c9bdf2a0452a89c9179e288a6e2c35117dd330e37c8cc309892dae6e28a148a9b15345b58cc096f3288c4ff8a2916f22702647cc8f150137b654287551525373e5498a6914362bac6e78ac29bd71fec105457f981a2e44093446188c215fa091c0a9059a048a6f4cb051451379e29c8de585fa1c6a6efc3511bbd0b466ed82d1137d33361d3874e88bf33345118a5513920b445428a8114aa288c4e4845f16d62f3a6f1c7870a720bec38d4de1864a0b340ab4ddf863e374a5e7c2d1179d37761f984a7086d17f6149820b041a06844a781bd077a09142fe4ddb85920b344e24dd98f6a273a6ebc53b007e375640b84690881374e16b80a9181f303c0964dd185922d2a6e7c3e713b937361f389c29b97294c4e280a907b137266e48dcb0b19372623c8dc89b97051c0a083bc9b9311c437c4dc7988203d26e2ca030eca28325f7cbef1519370e52e8a45141e2b3c5438ab713a20d4448a4dc185960b644e048d791ae15f26dfc00b107536f60d982d5053d36ee1ef8a7892631d4c4984db995921ab45674ca7949e2a445758ac113b6299c50c8ca71229368e6d189da9b6f29fc45c8aa49af3363c6bc8c029b6b2a4c6d9c3df14fd24be49787249b3f002c6cf4c9f95922b1c55b8b931532327c3e14db185b2055a6d7c755000122663ab88989b5b1d5c52e46b394ee1acc53f491f8aaa247c2af40b9815602e2586c37b06fa0e4a370c31f0dc20d345864dab94aa280c5fa89c49b5312742294da7957605f44ea4483957a2a345318a150906275a1d3c077074d32ee5148a2313fe34b44e04a4d894212741e880728eef1ddc5d549298eee187a422c4a11251026604c88450abe11b42ac49f9949a27e465d4d978e9609bc6cb4da582c205ac07e4da395222a8c0938a189877057409a8c3a9b4311b42af4d9f801a003c41d4d9d8026114a6cdcc2d15b936661c487489b2f0e2c4054d9594ba1b845224d938dea33945c98c2d0d0e1b8452a893714b53646397872690032a8c6698a57100228fa05cc0a50171225e08d80728aff014c44b857e91932324089826784ce0c4a073c00f01cd0ee64c2836f0771363e536859b14e1020e041807f0be5363650983251491362e03984529b13160c23d43dd86660f726c3c15d026a021a6c2cad91576343c36e4649863e19226c1c0cb00653606192830699c726144d542e7858a0af41738ce29aff35e453e46a188a61a82650cca118a535ee2a983d100e135e6535857114e122f62e388bc9aef0e041bf800c97432e8439c4d758ab21554089844f00b5161e08d8b1902420c4c2af858715d2051c236858c818b04840624401880201ca6b7c337192e2b5a062c0c506252ba62c18ae89a370dbc6b7445188a2003a426c0591099342612183488323238447188b5167222dc0c84cf3801e04642af4cf18b362a0263bcc2319cd30be54284b514d52fa656f8a130fde29824bdc68714b923a655d876514c1216623a83f08bc327dc5718ac9149628544eb81b305b20a7a219c985062901f669f807d08ea1adc61743cd87721c5c1d943c784d2099432043458b8e17244c3800e80fb34241e68d3f0df601f42aa430985de338a0efcd1b143101f66848d3f00260f1c03e8bc5061225ec02b86fd07e101f61e38be91a120f3469f807d03be1bf45e2807518ee15720efc4310d6a23a41a28643176600542f084330cb6077c05188588867263c37f843291d317042e2800e8867311c5d98aed000210cc6788cf3147623a452146b589461b3a218c5b10b6a003a1e3cbe91a120f3403e82dd08620f1c3a88bb30b8e1ad2334cab70ebe2b221e3cd09079a0b745f48d3f00fa0f1c2e3800f068a2f143348d6b8e12))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c9446d88e503222cd44538d8f07be2a045428a8d185e1462561cc47176632741f984030ab625dc6f5881a90e70be40e98287040914c61848c3d16321bec5d9853100ee01e460b8d370d3a2d8c2ab81131bae196c3f28d0b0d460f4c7108a9315862ee44394e21988e38263c08deb9a4e37663078c9e8f032aec54e8add1b361e026ebc6fb0d3a2ecc4bb83ed1a1619743e18c970622087c02d847b092e124c32047c3931e327c623831b066a381c46d8191166a363c1ef8a81150a2a343e18a8a9b1f29b45388a790f8629da685c4a1192e261423d8497198d2d8e03c849d1622113424c8bdd0cba26143478640891f2db440d848f15022a1454888c5173e32a2247cad71952238446d887910322d0c59a8bdf16c6123c54b8cd3139634b4504448f8b3637642474b639a1632ea56bcbcd154628d44ed82551431206e40d8a8a8a630c2437d8bb3163230f42aa8559023215ac2988d3708a61bfc62f8059004a323432e8ad31642375c1f98b6d12ee311c40d860f193e25d240dcabb153a1e5c56e45319bd635d419b8310861330f41848ad70df6161c40b881b00ee103427c84ff0a6214ac06e870f17b5206e61e83090df6161c40b8ad70a621bfc6fb8ccb103615aa298c84d1a6e26dc1e8846d0b1a14c41e3822284f3003c006827895af2c642aa855915ae103460b849d01222f7413c4ad79632156437f86fb022604642b58deb0622342462f85ad936e13e43878c9c8803342462f43098b5a01e403b8c3d0612196c20287e5092e2b5c37d85870802005459080271269100640b840095af16b461e83090cb62c442aa487395ca2b7c5b18aea8c4b284c5308ad91a8a27d413f88d6861316b403c8077187a1bec37f80c5022631040ca8309109a332c1888223034a128432e870f0e22021443943098dfe1bec61e85ad12ee2d7c4c78c9f0d3a311c60b83ed163201cc18485ff093211ec2ab811300b6087c188831b1a12381c56b88db039e076459a8191168a09646c7873507be30e2184c97716be263c64f8c47187a2c841848bb104b20e7c5aa88e1032222d43078625151635e66b48a7684b3311c5d88259131e327c6bc8c8d1aa60f7c1aa88b10e71305e03c807708a21552439c0ff057a305a12cca251452166c12c430983b22f741c882bd093a0c222d6cc3d0df61bfc2c38df71c12196c4398ccb062215ac64e82210b5921ce61e8e090cb6031408986fb0dfe37dc2c3856b193a37ac2018037062234244394e098df61bfc6fb80c50226065461e8e2119960c442b5826504d223fc704863a9c431bec37f8df7018a044c0ca8587187a15542b58deb0622342462f8d37079e32744b98e098e1e1c440428d11012a305a64ec63f0c7209b436749738cba074c31f485b8d9e0d8a20fc41f1939179e2f38ac2883f1a4420f86a712e5107e53b8ac707be216c20f4d418c76075c0d28d410f45120632d85a903b212022a2c6410a8a06946a0448187220af436782ef0901252e530894b09e1305e6468c171c12296a70fc60f156d305e4a584f10ab6183c60b4e139792313c50a4c1795322b3c5cd8a2b182e274267bc60f145532f620f8a76991f18fc3fd863895a719742078b2115a52c4624e84990c71128631d84a10c7d2b4e20780350c7d29d65118c8f16210b461688cf6900b199c17e88048d671acc53a49b58f06198c6f34933807e0bf460c414d8f0e14d45b28de3029924c64988ad288c331d45758acd15c6299c4fd868115b90cb65498aa514d228dc50d89dd065e048a195caa3152224cc57589b514ce28d450c89db1c263304283832d0656208c59b8da308c232f270eca8b153a05e44ea4e1394ce0d547094dbf94ae287c21589c49b5b36fc68444f189e22b1a2fec7830cc617f46f3804297d32fa439587290d0e36b24bdccd51a8a0d544bd4e1b95222b3453e8a1913f600a44ed4e19852a08dc11f8310848b09140de4e1795d235d270ac07500f209a43fd83190622081c0898d089c272a8c5488a190246276a706ca93154a28dc50d825513b937ae58c8221043a35d40384d2f85f6063c6974c258ea62e82588ca551522309450348ad80ee37da449c78505f2134414986630a5637c40218dea910b02a415447a1859a1e82436ce0d0e6d20ee493896d13522c421d5c92112ce268c5884279806e00cc27f407b875614ac456807b111620ec449886d04f22212708c94f0621383e1668bf49bfb01dc03a811900de33cc111846d0865344e06982ef1bfa344a0e8c28903a2082a61acc3514b938365cf8e06926f15c449b426784ce0c5a705c6f90dde098c14a4e0994a627144f28a5d04f2280a703c7290e4e366c3438b92990b02442af493797d224dc6428a5c9a63372c52e4c858e4a1fbc5f48687141d10f621e8d310e7527064e08a6b0a22271a4e0c50f0a2a2722396ca85123a258c4cf8a5b158228a44e78a0d06aa1cb2237c9c107ce27fa21ecc8516e90a5e21f843d08de0a5a48ac9151475369e6d38a609c0b296c55e8ac1157631dc50648618abe21842ac4da79576369c68785f0859f0b2416789de9c0713e427d80990932157a683cd0714e909665178a1f146209644f04e01848600926ffc37f070215bc1604247848e0d226fec7d105811e863d08738985330a43944c3994aa2a1c5468a9315161a044f445e38dd61cda12cc27f1929) (ReplayFast.packedGroup 6 0x4403a83710d9e1512059c259073e18940598db3116d068e0d081a30c76147c18840b388e21a9c342857d14c5009611d801501fe1bec61e86ff10d6311c4308119001a317c11081a90562190c32e865b0e121c3c3888025127e0164121856f01660c444d788ab069631d42b084610e4a238446d88b510322cd418a8a690f9628da18acc390e7218943078d78856300544308119001a075c1108c5f0dfe1bec64e85311a82098c18882b104861e1c6f1802505f2082c38d842f00850ac600a889708a615542af85850232100211dc0ff0df630f4158869d0cba1bfc0cb81bb1a6e216c11d8e1700b20a1419b856b0232338c18a485b936e222211dc23b05610c560cb8d370cba1bfc0dd86fb0d3a157c2ac83cf15d2216c10e8c27062908ee11d8c3d0dfe196c32e808501fe1c243878711127e15bc4568c41169a361a456c0c504ce05842b5456f915a15bc06247d384b2250c36f8c630c1e351456f423b987a196c07f86fb0dfe225c059831b18ea311c32e86430e121c3c38888ab127e1584574823b0fa622b418c856f857a344408c856e915b147c1bf81610fad0ac607f86fb187a327437f8197136e00dc19a83cf080615842c18ae919e601d429888ad0d3a23543c38285130a0ac40dd48d581fe1bec574821d0b0a158446a831093372bac51a8a6706aa0caa46acc3d0c761a8c37f831b1a1208141d682c5057a0bbc46a420584c6385410282fd008522b610e86ff04be076c0e98c470d3a06ec5d88249050a0c6c63a87d3875a107c39488e111b622d459a8625116e199461c83df14fe1cd653c86a714ed19964a186331b6e2a4a319c735168918966b38ace883f2bac3e98a6706aa11821d6cc751762311c646898f04b2250c4c68c7918c622e41d2c60f14ed096612c8a1b074a283a12cc259074a2b94534825113f90e9639c88ed0cca2d5c63d425994ba2b3c515863313e1065e08d8259163103fe61e80ff0caa065c3128011002a2f0420f80770d862e9425087e50c72073c0ec81a50bfe02141ca80e10dfe1e1437b83ad07520e9438d83171b8e14fa3bdc77b1521225e02b8cc88ef72b042818aa28e5b296c514857d141918ce1fe87388c4b30f407f8655083e1b0c58886390abe102444b441f81fe1bec0cb8c3d0caa107a2d6c84d0b1a088c0a386d686a72ecc4bb872d131e37646cd40ff832e18941b686fb17660d4c07f834b187a1bfc234877b0cba196c3878977131e16b424c84f9193e1cb43078d9a8b5b30f432e85ad0c6a18cc252477b902e11a461e84a11622073c2aa855f0ac22014396840d01211cb66238bb312ee263c64f872511b6064459a8d8f0e721cec1ef8cf10bcd189637d835301fe01e403b8197187a0e540ec846d094219742d6c6ff0aaa157c426830f0ef511b624e849917b90d4e07f8079032e30f41a9836d08da1274588848f89320d8a236c0ff0df6157c08d848e86a7065c07f86fb0dfe01e403b8395091e046c58c884d19960d4a12ccda1182103fe0cb80ff04b20dc41b7800c84b31bec61e846d0cba03fc00a8c3d0dfe096462f802500b221345ec446d832e1bec61e841f8a620dc412cc6ff1bed03fe0cb8c3d01fe0dc41b7856a81ff1bec61e85ad0cb625dc34e81970a3e19740428bb30dfe06ec23681190226046c1868c410ad61f440ca8d3706fe309c320870f0e2235d41f989b701fe15842ad872d083e0962236cc3d0dfe065c2d6851f0df6157c2ac846d109a332c2298353079e0c2442d45ad8df6065c61e85310dfe22b2298cc8f0fa20a6431d451f84de1b3a238c625145d0c261358640832f30f40cb865508e22e941844471832e1bec2c38c3d0caa11c403b80790d86128458887e50c7210242498073039e069464b83190226147c3c289850dde11e42aa451f8caa38645de86ff048d106e5e68ac11546299c51a841b09cd11c661e865506130c2423887850df6161c61e8655006a0cd44268dfd191e003c201828b0d8a37c2184cc3d0caa0c24238cbc1001a0f3608c80c486131bec2c38c3d0caa00d419a8309079e33cc2af86c5022618ec2c6825f08f211c43794035806a00dc31f43358aaa156408c8c8f079e00da184c6fb109a30f432a863f0c721b143fd822302321bfc125cccb0629065e61e83090df6161c19a819700ee103427c84ff0a56037417482bd0e1e076440b8a4d0c71065e61e83090df60cd437f8bb3079a065c43580c5020204642b58c5f049608840eb831106360cdc0128c8d05f22efc47c865d16420a1c105897707e6010c4c7852b1c0e13ec47088db11ca239c05b885d166a229c04985190c1e2adc4908967134628ac5398b930c36143c659899b15ed146655d8ad9197a2b1a1e6cc3d0df60cd42c385ac866b30f418486fb0b0e14c4426833500ee01e42478ac30942197432d80890a320f3428f82fb0e120ed2561c015004e1bec64b81cf130a11c428c8805880a24d228ccbb30f8625da247cc3d1a6e205c240c40915f10cd62988c3d06121bec2c38bb30a32005419a865d0cb625dc20787c30a8a0c4413486ce866b005461e86fb109a311c2b08bb3193a35041f9840f0d4618dc367826319a209a4240831106360cd4012886b191a20145b68e1315ae1c94470887909ae123c05489dc8a3330f437d85870a62311c2b08bb31a6e1bfc561865d0cb6156c4bb898f193e)) (q (ReplayFast.packedGroup 6 0x1bec059813f178200342da85c5023205bc0b68907063235041c8831b034a1a8c31f83f312ee1bac2f188ed16ae381c3bd841a82d3139c512413f987a009401c81690caa1bfc05986fb0a6204fc01a800b034703fc5cb413f8caa02cc2988013001e0c3c36280ff04461e0c3788181048e0c42059c49f094618e201cc6fb0071024e28c8a8a807300e4012858f187a1bfc049813f0c86197432d87110166226c10240b3987a009401c86ff012604fc32d865d0c8621ac2c7800d18be088470083111aee02ca09fc13f00ea05bc3678d40827f14c40068c5f044236b40d140938656024c012869d00fa05a461e865b0cba021437f8039004a175c2b5831509e626dc27b811b01361c4409f8267028603f405a4315862a30f2195c0250b6a30f4049865b0cba190c37f80390b1e15ac1958635040a1c441bf82bc840b31d420f8205190631c40598a151436284c4ff8a0313be0d5434040b3883e31d41028c8318e2311c5808a5514d202cc5a2432b812630f434e807d062b00e401283c706122e5c6bd83188613147c184430f8bae26dc647430d8bae22bc6474093812600e40128c3d193a0c3403a85d301fe14c45cb89b6861b30f401c80250ad604640b782b19bf20c62120c5b50862002c01a4093987a00e401285b50a6216bc2b580ff172e024c1208d110ed632c2120c02518ea163c102841f19060c6c188422384c6097c31d420591b62cd458940ff84ca09a431d4093804a30f42da80390ad614c464786ff03a623fc1348b97006e100c1348e11040900e637d8c3d004a128c24f86390cb6197469e807900ee1bfc01c81d9072a024a01ccc3d0dfe009424f84a30c7217042d8807900ee1a7403e84810ada19644268ccb04461b5a012c0ff187a009401c86550f061b0c25f8b110dee1bbc1208080845b2a645158cc113a1087e5528a1b146e33044ee41a1843a2852059cc4711da22c45ab83df0396294a049c1c1192e2ec418d8c75188e107c39388db166a238441288b5012602cc31286331b6a22da059c72711c62ce43e94093976202ca01cc02501fe06841168c3d0342197432d80850c86024c07f802504b21bec01c8c4710d61bfc03b85610b062ba44c2821f06220d2c1b68d2f1c3608741588c2512ed0ac610e86251a3a1d4c6438725061e238210eca8d1592275c4fb802914f1068607f80930f0e30f401282590df600e434e8c4710d61bfc00a84a11622378c0e081cf03b206840d285550ac2160c57484df130a35bc10e824906962ec470d83a90e3614042fc830d05621a8c312863907e6321c18788e10e4a1d4c6fa87331462328c4eb430f916a21e445b83df14da049c4e3430d95262a9451b844313b90ac65d087531bea2a34518844313ad024e01280ff0562024c116c555092222aa049c02500f230f4158865d0536196c32180ff0df631d412c803910d61bfc2b08ae9043e08b40d38e0106220d2c049422d8d3a07040ec81a11aba08b2158cc3d01fe009412c80390dfe005403c80770df6128458881c1039e07642aa83950ac2137c64b821d063608b212cc40d111108b65d88c75188e0eb420f86250e4a238446d88b5104a2cd433280b3816630e210ec4bb100900e661e80ff004a01e437d8039043a1a7403e84811a6e046c2c3855f06da1274247421d987a2c442aa855f0b06046c039840907a218e424b83f103df378c3c38535087e2d940204039987a009437f86fb00721a7403e84811a6e046c61e865b0cba190c37d886b0e1e380c63a858716320d2c2b080939872024c31281ef154a2b9457588b914fd07be3128c751872311c63a84610e4a238446d88b5166a22dc18a83df0366279a049cc4718ea263c39288e311b62ce459a8739056229a201cc0ff0df631d461e80250dfe11f403c80770a86128458881c10aaa157c2b0858315d2040408d807310b60efc20483d10c720f4c3518497061a087414d81dd10d6263c623869d07e206ec6468725049214d421f88e111c6239c1878039045a22d459c82bf04b202dc19782b1012607ba10ec56103aa03840ea83d30bb621ac1f88535087e24cc10e899b065e1ff4638430d8c721a8c1e98101038231d437f85db06360c344358c4707e214d421f8039043a01040ee8c8d131e0bbc39482bf11c2238c47380b7116a2ce40498259056207be0f7879e85632b944fe8c6f159d07be45a825910f2136c1ac81ee84b3297466c88b683df006c3ff835704b2259c4d18ac913e2318c3df82d503de06ac3cc42598036184c307896d13522bda10ecc7503aa00fc4cd872911c221e440c8e1d032f183c062cdf3150d02065748554804b30f40128655010200545e0800d02322182040cc3d01fe00943c18655032e00d419a8e170b0602044c28291043a003c1b88baf18f9020607f8c3d004a19540cb80351c2e020410e8cf308d60f3c43180c4843b195403a821d0a620c42062c081187a009432a80ff032e0cd42b0885b0df61bfc2a18639191e18fc35186c50232176c189886b06960e040ee89b513360cb406282438eae354a062c79f0e7229d41978c7111de21e46e54081987a009432a80ff032e0cd42b080351c2e216c37d86ff0f06176c2a1831b047e020437886f90d461b14261800f19e604641e7886b018a18fc1a5838103ba26d4195832d17d21e7c470875710f234c452a423b802a) (ReplayFast.packedGroup 6 0x8e65648ab713a227c4631823914b90b9e24c83cf10c1047602b844f00de0472116ca2b15a208b2125c5c300f2103417389a704950f3608b8860877f1d3c173853087731d3c1dc838903aa1e8c24c863c87730d8c1c643ad8c962b2a1d4cae313f62f9c53343a3988e2d5c4c78c8318ae183c6ca43958eea17a21bfcb7316ae1bd463f8acc86df1d442f48b7a86c71b3425443578902003a1a9ca0d142a2f44502434595b62b2c3438ae6866b247c229886100ae212a195c6550d820caa196c1d30c790cae0d187470e921724298431f8e9e059c430855f062b0f3c31c430f80ea1d3c0b388610abe00541e78362861b2ec437a88e316722f9c6948d848613103c31c42e78d963332171c1d311fd0a8e3608b1c84ab09544668b5707c22422142c389130d099e11384268497092c42942559762361436f860f18c5092e228846d1b15090616a89bc8477171c2e4800e84432a5c5148a43139e2f3c18f88dd1045084654b8a291486273c7028211179d075e47088e710321e9c0eb883c83e3293c5338ac1146a276c50c854d1545075e19782a28347171c5c140358caa00d20cbc7710b92187a0c8c0b31622157a08dc40f191d04660ea82ed100e31ca089ca01147a28e450e85ab138503263538a9d117229da062cb11079e323a03ec65d03aa0bb447f863f053231ca034ca3f147a287421589c2806f36fc52a4021804a00842e48387079900860128c3d004219543b68d4f117a00d636087a28043009461e802100fa00d4155838301920314009811b04422e5c18985c7118e01a43b3854b05c600da064c3830722076423287c10c761c5c3a440c5804a008401a8383055630f4062823b0b8e01a42a58717130d031601080350556009461e81190b8e2f2c0344021804a30f43b883730df607c43a4898706460d142c785c30b8e1194064806901ce1fdc006800b002e0084446880b0a0615c43af8c1311c2239443c8b43114e135c2158bf10bda02742c0888b02e614ec07b4035804a30f40c885c30b8e00d432d8113018a002c1c28d6a82270054006840f0d9a333a062c0250322170c0708c3d006a196c32e80850b8e163c03e83a3070a261c3a887670e2a1c5c37f8c191ab2386c4a580c50c1e31c2062cca911c220643078071818a283a01ac0250322171c61e8071006a002c1c281a280e3003462c86cd1a8100d601281910b8e30f40388767006a03d61c2898680e301f401281910b86090407085c7187a00d4366838500e218e43a483cf0c7603fc37f81d3010a044c07a81968227092c2ae40f5822631040eb818701e9065e6238c931c36252c435831116aa0c6c4708819032d090601281910b8e30f41208035801e00d2120c6cd191201c20c8c07d004a30f410e8221032208ec0068709170508ee03e8221187a009410e823b074507160e28d9e8477009461e86cb00e6120461b8816844330f4012821d0022046c58c800b0abe1b2c2268c370b5908761c288ca83231bfc0c842058d3e30ca0f9c7251862239c5388a5313ce265c4e341918232003461e80250d9618e420680e10942073c3f2874f069630dc5888191170503d638c80f483af044c620819501ed064662380850ea221ac385870d0aaa30642b08e1b12961c9447088250c1e08b208cc025187a00d408c85311196003a08cc6cb081218e203ec025187a1dbc2d98323170601ee1c28c59001e002c446860f185900e60ed863c806f225c66586a0804b30f401c803700f601d401285b50b8a04640b7865500fa064437f80b30df6163c0dd8d41120e0c64351886b0636069431f840f078a38340f981d710d907ce56b8a9083af37b43aa8a97145209544e741bb80ea0ac20c8c015056101ee61e8025006e1954059807b027f2f04006407b807230f401b86550f0a00940598c8f027e175c2038893081614c437f830d034601ea09fc0b3027e0034120413f8d8a0a2c5da84730bee0ee2049cc050e6d01f6174889a806f009401b816f0232171403a8039187a0ac403a80770d9e005411d81f31a8100de37d8c3d006e196c32e8039004a1bfc03e87090e22024c03c8d3d0b6217040ec8bb312ee1f0c347834b06a5024e2b58c5f1c0226ba03ecc3d0dfe00dc34e807d188e196c32e8039004a163c0dd8bb312ee263c09f8d370236075c2e0856b040a099c1f9831b1c0e238446d819110ba2cd4049873717be18946dd8c86840b0c2410241d792ee2ecc2eb85d30f8634f44d581dc827f004c240800f027e26dc2eb41bb987a00dc32e86ff03761a7432d8039004a16bc2d8856b06de0a140eb8d37081e08161e38b9683af2ba401c8c3d004a16c42b580370d3a01f4009813f0c6a0f3c2ae811300b611ec2fb8039187a00942d8856b06de1e1c2d786ff006e311c32d865d010a190c2c782e710d61c44697821d135e0eec70d831b04e238343a98c79192a3524643413f86de0f1c1e88553089e10ca01bcc3d004a02cc298856b01fe2e5c1118c8f00721bfc01b801518be075c18c83110a9e154c4c2869d1c020be4105842915a60fb42d784c708f500de61e8025016614c42b580ff172e323c01b830f136e0f2c20183cf062230f407f8b97004a00e46f189570f0e1bfc2c7831b130a0cdc4358cb1037a1a747068c4f10e6362470d85f50ea61c6c64182c711b632dc2784039804a163c61e80390caa))) (q (q (ReplayFast.packedGroup 6 0x26e00b806f16f62514486401780de1d440518111013630f40d18285006a002c007800d01ce005c3b28ce10fd5026e05180eb01363052075c06f0ea2044446088bd01d60e4a088c5c9189503ae3648d98814701bc3a880a3187a068c07581970c060712075c06f0ea2028c61e832b00de33b434888e90eca3542051c0a301d630f4037875103462c343a540eb8146026e61e85c90b8e026a051c06f1182028c3b48c3c81471c0c61e806f1182171c2e483930ea2261c135834b0d6e162420b8301026a03aa04dc603072501ce5218dcd140101be69f8c3d03d201cc037832102220c2c35b8d3f187a07a4039806f02221b046b8877906421d2c0cb8021121e354c11c834d02020b9c59984f9016e1c541d1863f1046070415a406f9a7e1adc61e809b0cb600846b88073032e07a4037874b07161d1c3608d5302ce0d2c373846905ce10ec49a863f007e1bfc0e083a3032a08440f8882310d615f43fc409b80e607a4037874b02ce026c2b0855881371adc69f8c3d03d201bc3a386c11ae201cc3a5838b0d461de401081971aa6059c1a582e70746208c43582c9055e07040f9863e80df06843a0806f1ae234fc3b680730d6e008461e81e9102e11a4051809a823b310407c40a380ee028c19a88a910c1028e32d8403023224d204dcd3f0eda07a435b8d7108d2205c0378073032e01dc0108c3d013621840808d53188e263c48786e10ef1026e32d876d188e100c21b853b074620fc6a98221121e263c3bc88390f5501be0d087411a7e1db4039819700ee35c435b8021187a0efc0f488170136028c2b0855905ba01bc087c3cf081d028e35b8d7103d2205c351855b1a7e01cc0cb8077004230f41df8d53014601bc430855f0ab2113c1d1858d0fb605040b880b7019e043c37f8482821f0e8c4668c47021e18fc37f81d504aa263a087cc470c86197418683a880df1a740b28117021e2d6c1c8834300de0f4408e805b04ce197457740a39a7e01cc0cb86a30d6e35c40108c471aa630f40f4863705ce028c0b282c305de0bb42f0825503bd026e6b88d3f0eda01cc0cb86b7004207a404d856119ca156408082398496354a04dc6b71a7e1db46b88c4703421a8c3bc87410ab601cc0cb8077004230f40f482390136110c6a9824b02020b9c2af85590746208c430844f069a163431f8141038205c405b82b48497311c3bc86e1131d026e5488a8d150e100404d8a6a84731adc6b881a10d4634fc3b68073032e008461e81f38c8619746a98c47074623341d4830d0d21068669f807303d204463a7838b00ee30f4187831e80e71adc69f8021187a0efc21781110ee21d04039824b0fad044661e83bf03d22e0c0e24073885e34fc61e83bf0e8201cc065c65b0fc901ce35b8d3f00420efc2178771071a1d043b68d71187a07a440b835700e615842aa811108da3082039c6b700e6323204dc64b125d01ce35b8d3f187a0efc6b881e9102e0d5c3b684690ab6311c010842f0ee20e343a0834b088606845ee811105361294039844d0aa216340a286ff01360aec065863d17de19741bf81df107e1cbc0f982388537002c430833d10a5044634e86b7004215642aa833d00e61134088805b05361bfc1a1826685371adc0108c3d0cba0ee2133c29b04cd0cf6005811d08a5068635b8d3f004235c43b6855b088630f41df81e9102e0d5c623842f0ee20e343a0834b081e0b9c24c891f0dfe0cf417782ed034227440ef8a990afe283a19ec1011ae234fc35b8021187a07a45a88085067a21ac58a81de8343156c62382ef05da06840f981de8887292c5228a4f186228ea217cc3d077e07a4217874e849701dc206824b089a248a190c16b02ce0b9c599430b936623d4599839111b226da13cc00b04f1084e0d281dc80db1ecc3d7879908860304036410d8f221e643d787e904260c84086830a88bf1b043ba874687731d3c1c583b9188511461c58c21160e11fa017c02f005613b44ae444b83aa2ac2221c7bb0f220304245443394920d3451740eb957e03ac547442f8d96071600581c48853073c25040eb954229945198a1701d627621d6c3ad14f5109e5428afd156d071600781c4877f1adc69f8c3d03d2008403a86cd11961d1c1c4837b0e120efa20fc6cd187908ee5ab8d93131d07a60f4823b0b92171c00581c5801a07120f4c1e91a7e30f43b885e883d307a43648d3f187a356c20dc65510f50d8e2b88d00832b28f422f8a90826b02142e186b70a7a17242e38095032a04d409e80570282112c2ae8d9d12a5095e54c864d13d508861108ac084a3336452e41e98d221adc69f8021187a07a456386ff14922984509825106c627d2128c27f063a06cc16a890104522b741a58767130d07a620d86b71a7e008461e85c30dfe1b340f4855b0cb60b8c4438257083e282452b8a9913d6289418e834d04a1107e2818cec84af290c2818a3e83d31b342c781e90cb62f841b188871aa233dc1a6860f0c76283c63181c1063a235a0f4c36304ae1d9c14281e884af095c5028a7314a628ec4f38d7f1b7a29f212bcbe10c1e33b45078acd096a2e4c09441e983d207d63078a7283d335445f0860f141e2adc4f88c6314560c7442a84b5069a095c0fa8229108619cc33b8b3903d1106e35b8c8c86c719741b1432d8cbe0cb2200cc2f15190fc60ea895a87c3059c173c2e70abd) (ReplayFast.packedGroup 6 0x2ca435a436394ce295452d86eb06c5099e4de83df04cd163626683df085e29bc5858a048b13289c5548a6f13da282c4e6803d1505161e0f68a088b0b2adc54c8a5d0eba2e1a038cd2500e2183c53089d502062a2a09dca1f145228743ae8b7881ab243c09d83128067035401945838c1e2eea136c0190c1a2a6c2d18aaa80330064554425f84da097c37845818a4e196c20388670aff128c23f435384fe1b44502865106a515ce3b886be8adf27d434389f08abb15743a4456d85162cf22b5cbab125215aa217c42f139115ae2de81c48aa716f42a9455d894606c22a9c5bf0389153e24f816d03890bae17589f28a9b1774392454b9416280c50d89ff1412281c2d185690ae5151639c8b9f1b21087e47088db104a2cd439e821e8a832a9c3aa8ab48a7b1d1c3a48c5102de0712296c4e709da164448845198b2a183455544d594f2313456444c78d5a1492262ca571406287c0e689c480f72e14254838700f512a65c2874b130e17340e244a5919e17aa24ccbc7038910463b28410892f28544df8a0d16d6280c5028411896a1042248c7550b2a300a057c507015e13aa13ccc4104f1123e369848b9722108221bc5650bba32421f5c40307d610da241c40b090313e42db847f89fa0e4c27c447d93ba1a9c4ea447b8166323a239cacf156e165455443bd936e18e45268c9c872f0ef41cb83b5050e07e431d84a10d9d0e5e0b083970a610ef61de83b703f2194c31d447182de311201ec0a90a260b2c01e446d85f611ae295871a889714ac06984fd0baa13ea1d6c6c50d86071212bc6070c0a130c2a04251880a31820f6c9cb13d629b4540802915310546321863907e62e242358bb10b522e043f283ad0716035415f8b5b05d20bbc3a4825100161d443b7876702a211b4225847104ae11cc2b2850b03d911ce4e8864d137911c655b864d13dd112e554864d13d907b62c8844b03da2382236cacd0c9a27ea225c41b106105465578a9f142a275c55e8ae30a1616440be856502a10eb657083ad09aa07542258a95038911ae3218bca846f172c2e68407065a0712044c237011104ae2ca8cb304b604aa232ca69001629621f8c38907160fc40e242b38b9a172c0e2402b805600b4159894884b71cdc12d873a85ef0bdc5ae4463896a1d7c2b2892e88c31e1c38d445393ea0bb4517445182061ed450f444d87160712221c3a70e92128c3a5442f87be271a14bccdd052d106e3af868d192110460be85150be5054e2968152881f08d42f644018fc21f1c07784eb02e6163c49f43cf8956168c59543bf8cc62d1a1dcc535077107ce1aa82c903e50ee633081528753051c2c542959be20a544d040cd81a2033409f803281170b0411186c501150e4e27b816d191d08ce2938221880e196c27c80b3191e05b427e421194fe281452984cd0bb6271c48a802514de158c2ca82148387188439b412f9276336a056ca37154a2a4c4ee8a6914a2141c5f640878c0218240a0808680a71e1c29a8b64800f2d5c59b84250e4a134c119812f08c61ebc3cd80530f9e213c46181c3000e02b41108210800f001c18283e483872cdc2698463106a0f7c1eb869b042202b404786710385084659b84d308c62e3c1088790860f1c945798d38852b131402c8294842f085c183438d966a1c1a1bfc01513110a0e00a83cb05050dce3438aba847708ec476434f86960c4419e430b881e17fc03c830a867b339c6348cb4865729145288a4f14922084191ca390eae293a190ccd514690c7e5eb8aea861f2aa455986871559013e21084d9009e29f2186ca2706aa2962185c6c313410c064e58a9717ee295a16eca670ad22952161caa30eae295a0f4c1e915450b061118bb4856b16ec5b4429b8f9a03c213dc7b70f7a0d9a13cc12110260c4a139cc6b196a1ce2133c0a90a26136212ac19b15662b042b18a90849727045388513139d08e668c82c1057e16ec2db87d0844309ec30d869a8423184c30e869a83e70cbc60741f18cba04620f4ca25147e1b8452b41e39622114a0dbc16d0363174400585d6834709cc1a781b08343125c2518608833f0334591419792d22e7c6814171865e09fc3b08411073504b619783550fde04b40f188e6826b0b5c1aa86d90223209409640eb943a1ec44ff40e7801617042798c9c8063002c2e08407193900365498db3159d002e00585b31a7e30f41518691001a00c448187611aa500c60068d3f001616cc3b787470d461adc61e81a300de0a8c01086fb064603ac0888d9701ce11446e987fb00620a64341863f00fa190c0b8400d9a7e002c2d9876f0d6e30f40d1806f0042065c00640eb80161adc69f80210b6630f437d80eb06461dbc037819f0696068c151886105ce005431f83a3038207744118de710d61de46ed82ae81d7002c69f85b3187a0a8c3488903026a03aa0b8c6491a9504d635b800b1a7e30f401085b30df60a8c3b787470d46190c32e8c470746233436f8c631aa6183c32489f481d71adc69f800f8042243a006c00b0b66003c006829a81cf002c2d9877702221faa04dc31d1a9a06da037c6cd0e8d005e3978a00801701bc3a886b70016170c3a3874b04de0c8413c8845117a00841b988c0801701bc3a88017013630f40d180a3001617240cb82a31925002e005800f001a039c01a8d551015028e3a885e9130e1b34649841b1639)) (q (ReplayFast.packedGroup 6 0x9437d80310086003417681d500d60d041bf823d037900360068a55122626544ac8a9115262a044e48081140d0036692833d00d229444ee8aeb001a2a946f08a3680d3263c034807314aa244c4ca895915022724040c135144501ce6a982d10f5602a40398cd504f501ce19780a9020616ac13d8819153a019c51f406986460b0c3ab832514aa27140918a1e80631bec18a80310486263a018c6fb0dfe0c5400b8c3d0cba002c01280310a6a1e0c261871b03e201a435183ad04e616d44c788ed0c022d5c2b08d0280d318ec0fe86f68063370c6538d9311b62cd43078c8a802f1bfc61e800b004a1bec0408031002e07c44bb8c470132263c056807300d202a46b282d704f502664eb809913b502b652a8a93147a321c1a885448133277423e89c311322712039ca03073e286c44c8a00802f00c404080170dfe30f403985230b5e2dc403ec259013101ce37d8c47187a002c01283871b9e370c65382331b26238c59c8ced042212d432586dd190e0e7c23e83e71ac900c600b80110dfe30f432e800b004a0be403e803100e602b4073820d10e6010c0e285c510cd039e17c80110dfe30f432e894f037a015405a888f0a62064c1d9403185f219743c38053008607c4018820c815b020400b8c3d0cba170420689a701bd01f6143807d0f0e020400b86ff187a197400580250df607c406280ac81bf002c37d89770ef2263c6238c3d004a1034588863901221a8c2ab8561195a2e82062c011018a071445780b301bd03162e280dc815b25dc24e898f015a363203ec28705f2020400b8c3d0cba002c01286fb0e3607c403e80e70a7e127418d80c5102e11a406e81c5080a12840ff843a81cf004407380dd038a22bc06fcb111909037600980770799031605985d702de058c1db407d85f2197438d80130016014c291807c8103005c00980110dfe30f432e800b004a1bec3a88bb318ea0be402981f10e36010c2918031041a01f603e80b30c8a327203ec28d15d2014c009865d010215645888117023500c64a78396802f30f432e86fb001600c406280dd00e6005c31c88ff0796074c1ab843100fa1d4463a82f9032901f60058025187a01f400b897711fe070437f86fb01be2b744ed8ae3146a32bc50c86a70f41037e00580250062005461e801711fe074c11380dd00e610c403e865d0c7225dc1e58357018a1bec34e8c470dfe037c08980690f0e06560c5808103d60eea034c33d0a8a01a2089c6ff0df6311c34e8c3d0cba00c4062800b01ba01cc00a807d002e23fc0128639080625dc0e98431044e037c021839f022608341388081067a359458082d108aa0fe2040c28d0101044e1cf865d0352253c0898d650f0e0e5a089cb01065e0b4460340df8016009437d82f903f607f41a1833d04922ba42ab810103d2044c2a28b15073d005e0058c3d00620374039807d004a1bfc37d8c470cba1a8c06f897303a6088c201804312ee082c10382c705f206a463a833d04e623bc4768819104a2d5c6d58b7d19062c0400b40df987a1974062800b004a10c4367807710a501f661e865d001601f45c4807700ea1b3a06ec0150cba26dc0f289730c7e07542d440738df6002c61e8c470cba2db403983f312ee263c40d80ad97663762039cbb3188e18e43518e0912ed00c661e86fb188e1bfc32e800b004a259421481cf164218ec36782630a3e01d401880ad1766037420380df0722127418d807305f20ecc640886080e7354c0ca8ca70e5e01ca06ec6fb00162ecc61e865d0852073c31d86cf04c61bfc0128043131e082c1038119058e0be40d481d71192370a056cc3d12ca073c32e80ad0a4623e45b8804301ba0bb410540ad987a19744b281cf0c761a8c214800b004a2b4c06f8053072231d44bb833d0e7223bc476882516ae2df46c88069822628fa018cc3d0cba2594214800b039e18ec36780750a3e1a8c37d8c470dfe00942c780310b5e2b4c06f8053072231d40568b45067a23bc10f882516862df46c880688063163c61e865d0852002c0e7863b0d9e01d428f82630dfe009437d8bb30bae00c41c9897700860e4410582f9060d0316005844f018912764bb8c47093a2f245e6872711b62cd42bb859b0bce37a45214577944a2a7451f8cd30d4e2f0a24ecb0311da2d5c641898e870f2d7c5318ae51b8a292a18ac00b12ed0c1e19e8bef1b862d1447888f31672229c67689c10422369c3258d2083c7183c31240c5818a0c540f141e5881618e2062c49d0d9e36a403a80c480df1d2c5c1806f070e07120acc50f1861031e32883df060d00b61aa827f0596138c19785e307fa0fe42f988d716ce1ce4420802d03ca1ffc40c88250aee0a940ac80c7014a2a1a096c2d5025917d62f18ab68be70d543ad82288bc70b54468832f18110c1e34683068917066c2458c1c8bc328f44e18a3b13c600a452245dd86be1fca2eac9c11a5a134c21789d08ba701dc0c585bb127d17465578a7913ae28545258513067d172e0b0893e8483172c4e28241137d172e2e582d905ae27922e5ca0305b6277a2d9ca55138a294c28985b28b932ff421245c794aa296c69689c48b872b8c53389db1582104453e45ad8b5a2aea2d9ca55138a280c4dd8a5883af354c4c781d719f5011658580448b5b16b45454211842229aa2d6c9d5155a2c2c50945a98b521b3c03b8bb68b53) (ReplayFast.packedGroup 6 0x243c08f8021063e0c3c00c8569015e0f2405b832105d22e2a033c56f0e3a0a1c1468507158e1a2434589a31242259c19f8325061e01341f1800b102a206438f857b063e2c3c37180a100cd027e4a387890e3a19fc17282e7081a102c203828b03160bac068816b09ea098c304860509820d1437f871b0dfa09ec25782c71ac60264054830f0b160ea404f80d485d71c7415a834485cf19fc4a382e50e3a22241a240b1875a079405842e58f1216dc2dd828b875a071414586f085bb102c20680db027e02c216ac4fd09f2034423d40cd8816103406642d186e62ada161c2c3158e1a6441d42c38d161a1c1d542a789c6166c1534287850e0d12153c37317350a3654e868715310a1e37f898f0ade0a341438c470cfe09ec1658321068a1e1461e865515f60eb437788870c72124c0e2429b95161a1c543429194ee1a1c53940f989de25f407c844a851f0dd41bb81c4851b263c2b7828f051a2972147c56f0d0e2984146c2d5068a0a2637f827a850f263c131856f05b221ac1a2427b90e2283a131c9d50d0e27420a7c789029e0edc1da818d0522016a129c7750d82331c377411f8eea1b0435f4011823e0594008411f99de059408f424b95161b4c55642498b4e0d6439d4245865e1092121cb81080e15fc57f41fd880e07f211ec775072a1b0411787e484770dd4688423989861e2416083ad0fc908ae0ea8bbf05ca201a113c2e908c108965ac887b0545087e3288c32842f101c2d784f8842316442b4875f08ae106a083c107160108360ec80328417025c61e41758b4205d2003cb37000d05e61ef81788413029415342078bca3602100c67d0d561aa469a41ff8f321e543df835b042d07f6290848083f7105420c84d283f31d9c3a441eb8536135a06fc01b01bd039e16480e681931d4c06441e98e6224da0ebc669193d06f65a78cf4823b138c08e41bb8ec608aa0b8c2d502e1028e051836f1835036606c81ba822b140c3cb40d9822a2592058c0d912c9008e05889648027004c011411f8026047a008c011023d038600880e0834f0b7452c41778ac605da0cacaaf15661d4c55a419395662b042c88aa2832327041258a8482cf1a7c5ea413b97a62f9c529413593de117452d411d84a6337c2758b8d017e271a08dc5a3144a0d5452b411795aa2a22089c5711a59034e0698238800f001c26b41118aca124207cc2fb0ee20de415e874b0e922bec25187fa81cf04442be40df8a92151c09283c3161103762cd875510ea2cdc43c8b350dc622846338c6504b6103a062c53905f6378c0c7865b0cba17a449480850ad60252056c53b0cb61c6a04bc2ef0a56346457880ad1232025a056c52b15e2103468c816f1a25025e4db84f7072102460b7853081031bf40124069875a18f2012cc3d001a01a401286a305c60242012cc3d001a002c4bb81f1002e009437d80c5136a0202048c65d00e6002c3f2863b0c72073c201896501ba16d458f4069987a197404882e3171230f432e800d05fa005c005802501be071404b80690dfe1bec375833d01222e9425086390ab602b44bb40978cba0bf429c8de70b622c440c88555123e025c2fd80f881bf003417e8c3d0cba002c03b80df0a7226d40c485b50dfe327417381650239037e0058c3d001a037c04880170cba009437d86ff00161bac4bb855b067a18ec31c80ad83820fcc05688ef11da20945ab872d16a62002056c6eb12ee0cf4645860f0b09024600b800d187a002c01286fb0d4602444da86c5075a02b406240df8a56034425b40c58dd625dc11d8272815b197400581d505d62bbc62e83e0812330f40f88017001600944bb808180161bec63a8273074623b203ec5af09062dc412c833480d3002c37d878d08d601a200bc00d187a197400580250df6378c00b852b08da25dc43584d103e21d44623898f00fa1a8c040858f09f213ec06f840b066902065818c0311da33945ab87b080fb30f432e8017001a01cc0f8852b09a2002c0f2863b07da073c0e980c5077901ce2c08b80802f30f432e800d1bc61bec005801700e600fc29d8b1f1ba901ce37d800d002e30f432e8de3001601a65d98977131e327c623860f15b2366c54580c90f01005e61e865d1bc60bf400580250f0a0a4c6e48ca50aaa15642648bad187607140b382f6801b30f432e86fb00161bfc00b800d05f21e1414984c900d201cc0298ca51b9215642aa8c81175a0eec0b381c480e713442fe853e80d330f426481f105261e1417c84d10cba148c2938ba51b92010c0e28df1077e171431b80910ab1003600b8c3d001a020403488670c5e17141d64069987a1bfc00681f1002e197403e828900e601f402180690402005c144800b004a0a3c1128081034d01f602180810dfe30f400681f1002e1974105820700fa0054214813f0b8a026600580250e260cd427d407d987a06f412280590132148c2d78b7100fa216a04cc2c70016009419e86fb0dd6373c6538d93198604ec5ab87191695020661e86ff001a07c400b865d039e074c0394069987a1bfc00681f1002e197414480690412073c039cc3d0016009437d80c5174a26dc0e28b4908fe02dc28085230dd6370c6538d9311c21f743078d5e80d3005c0058025187a1bfc00681f1067a197437d81f911fe1a8c374871b0a461bac6e78ca71b2600c65b788da801b1bfc61e865d0016)))) (q (q (q (ReplayFast.packedGroup 6 0x18ec4a3871d005d019e37f890f001a09ea01cc2bb0c8100ce4a380070e3a18e4017c6550689001e38e8345128e0eb4003828d01b6025c37f826304f60ad4168800d121e0e0415f82c505d218dc68f84fd07ce147414d40078e3a251c360831f075a007420984e300c61bfc003802700661d5c68f4007928e018c37f827b0e3a1b0418f86a3003a0b441538755118a142447788ed11e621e45a188a719ae1bf416884e3128e1b4438e829b01aa15c40898b4f005e001c1874033928e018c37f827b0e3a1b0418f84e3075a1a8c00e84130dfa009c68f832f03e2008e20980850046033c29c82ef031203f2013c9470dfa195438e80e70bfa378c343828709e1008e14d856f08261c74131802900ce1784010830f003215a4049401d928e0a4400e86c304a10076148803301360a3400e89470cae1c7401184030c72323c35186c1063e018c37f802705a20a9c0958755118a243c47688f307022d5c45382bf05de0ba41318d1f03d2142c0be829b0be214cc25383ea804f0ee409f80408047251c1488657004e008c1d680390389008e00e802300821c74034827b01b20d144a383b9121e003416840d9928e195c5ed838101b101a638e86ff0689008e4a3865717b600cc034802305c20afc3bf811e80d3251c01980690e3a053c15f82ef0689053e04d828d003a251c32b871d06960a3c0a98d1f19fe0b443b1811f07160c7c5c3800111da2d5c195411f875a1f4431e406980d237fc15f40698cae2f6c03482c503b603640e24069856e0e04034402785221c744a38027029e047a0a9c71d128e053e1a2813f8f060bbc056411f8066251c32b82d100c61bfc177827b057e00342988381121d018e38e8344804f0fcc148871d04c6009c1a2809b051a0b4437f827b0dfa018a058c5651942139a031c00d121e142c4a3871d053600842b88113061e21d443c883711c232ac629831f023e347a013c01d0082251c33f871d0986009c1a28ba70a6a1e0c37e81c502fe058c59f83ee804f251c00e80410e3a0d1426185350f061bf4013403381361c7400e89470cae19fc01983f3080a100c0318d1f0162098c02084cf068a1bfc13d813f174e14d426187830dfa153c013c17f004e180209fc0b7051a1c7416881b70a16218418785910aca328427440b1819e04fc6c140638066100c202871d128e195c33f8345051e1e14174828b041a0af2019c0b701360a3438e801d128e195c33f8bdb0162033c0af816b02da00cc13180410c7218fc35186c105720c7c115806305a21d5411240638cae0ee426181530a2e1e241f483b704ae1be40a7823f130a018a115c71d04c602dc146894704560ee41a2422b8e3a0c7c68f875705a2089628583cf061e0d140e8c6fd01a902c64a383ad18c1026e4a38657080e2f6c04d80db0161026e38e840709fa149c1a2401d8e3a19fc4a3801d05da0d1200ec1d512de195c6398b5102d607141d6826103a20cb421686f2801b251c624801d1a3e003414e85db0e3a04ac4a387850cfe30f4129828b0d8208ba00ec71d001a0a1c2b783250bb6251c3b18225061e15945988b9511c2236c00e8231036606ac40c880d158e259c4d18689187a1bf414d809b088e151c2c782a308e50896006829d0bb61c74005812a801b1c74115831f05ca0a340068d1f044a0b9a006c71d04560c7c172828d0eaa251c331867f05261e14268846d0df21bf428084a7053600342b8830f0b2a04a2115c9470cc619fc3b6822b0ec60bda115c9470eda198c33f822b05ef347c61f866e84571c74005830f128e1db433183250606089417b828c844b08ac11282d704c50bde38e800b061e2cc446d880d0aca251c33f85910a8e30f433886c1082e1bc425c81c104e20c8421988d685cb176c38e8755054e0b942b282e781020c3a172c9470cc60c9433f809310ee1a8c68f87850cdd089611282910456098c28a833f02f508ae4a3871d0a56082c6f283210eda177418f4225928e198c2938243187905ee37e829a806b19543b682850d820a8c5ac86ef0716125401a412b85a236bc18f40e780ea251c32a86ff04f60a6c05782e906ee08ac57d82bf057a098c06d84cf03b2019c158890e815f02bc13182fb00d902be05082d105361c7419080af0522143c4a386ff172609ec563868b1242259c05482cd1a5a21d443e8b37166a207c45082a50e420c94487811f00420c7c095830e815f02845c9829b128e1bfc13d82d10e3a0f141198263051a02bc0e640a1928e19fc61e8655013e0282036c71d0642251c61e865501c62b1c344868b134624844b386fd0dfe0a6c13d80e70a0214e4295853b05a22e4c1468291015e01b452e878502f61d5418f86c1044905ee14d8b9305a2251c32a89a31242259c368871d01aa0c3c00388811142139c2f583f303f618e406e86c1063d01b6164876318a605ec47088251686186c061861d00d9039e4a386ff04f61c741908655134624844b3871b0ea21db43c18785063e2e4c52e8c71025a039c4bd89f103821e7c35188fe81cf297438e8321134624844b3897b01cd035600586ff0042009464c40af8b362cec005831e81431e241d6848d0515027e04f89470f1219fc37f8de30dfa09ec131829b01420a44029886f09c2130c03386f9121e0ec448340a18536251c37f827b01520a3438e84130bfa0a1c2b7803b00ce) (ReplayFast.packedGroup 6 0x2c37e86fb0e9624a44bc826f038a12ec0d086010f720634020858b08ea10e2011c0e900fa02bc13780710ede30f436086cb0cb6071438d816107160b1c30285610df6311c435890f0dfa1bfc4698cff00461dbc39588e110320314475860f10ca27d2062c5b90046206441282a51bde02fe05487a4815f1dbc3a5409b84de2d8203ec6ff187a01f4011876f0e8e154c142868480fb01f4011876f0e921d1c43d865d129901f6011807d0b7233a203ec1e105561dbc271807d059e036c16580c5140501f6692809b0df6138c3b787470b7e16f443d86550cb601f204dc76f0e9101f6011807d121e078404282ab00e21dbc04d86910f4a263c3078d2f0bc6298204dc0bf131e183c4758a77103a00ec2868400804702bc011837b06fa07145e3802306f6154c3b7874680471dbc01180af0712154c04d8746813f1d844158c768137008c057838907161262011c09b01aa027c01186c71859035604d876f088630f432a8b5901220a8a04dc97515921bfc5078a5d14560b243b78c710ec203a44878c3d000e320c09788e118c6209432e85b91bce08b2038c6ff187a03a448780af0a6a14e429785230a0201c41bc83890716154c0e286cb186e019c120800b1c3613c404d860f150e2aa419f8a0e8137273406a89c880e330f4074890f015e14e429785010ede21ac387877901361eac166834b017e2c5c41188271a4a2dcc3e3887f09da163c1f98b83191e0df46a9831d00e103a603e8c3c81cf02a44e940db9b8226fc16989fe81b3277c4f689e9067e26f206ac60f141e0cfc4e840cf94de2814535833f138d02c65568a8b13aa284c4fa82d9067d02be61e80a18ede028204fc76f1a9e027a050c987013f154c3a5409b8a462a742ed858280fb1dbc03780f50aa501b64878069800621aa033c65d1711018e1038c0c80af19d421b403394e6279c5298107140900be35c8728804f015c260847501d1007602985fc801b30f4003c9470e3a001c19083450caa003436083ad063e007438f87210eaa1d5c1688d1f0dfa1bfc04f8de3053609ec13180a9059a0f8c3da828d103a07f45a083d90521007638e8947068a195400e80331a3e009c1318de303a1009e38e8007068a00cc68f86ff04f6009c4778819003a0204143856f005e0a6c3c980ae8067009c38e8345003a02042b78947001a1b0418f8007064201a41fe827a805f1c7437e8344804f007438e80070642251c00686c1063e1a8c1a28b050136243a00ec71d000e0c844a3800d0d820c7c1d681490d460d14019830f003a347c37f827b004e098c01788e111de1cdc39c85a506ca0b0c37e83dd053500be38e83450dfa206443c871d068a1bfc13d800706420b3414d80af015215a45fa862709b5009e38e8007068a251c32a830f003a347c3c2800d0d820c7c3518de30dfa0f14236829b04aa02bc146855b05be23b4292401d8e3a001c1908947001a1b0418f86a3068a0d5439c88ed16ae01a413d832f084a05ea006c71d068a1bf438e8345128e00343c182d10f0a347c3a880070642007418f829b0dfe03540f4830f071a236a006c71d000e0c8400e831f128e0d1432a867f0de21bbc13884a7001a243c01382d10eaa00bc37f827b0dfa0a6c06a830f0c760704031871b05f6347c4bd832f11ad018e38e8345000e1c4c295853b00da0a340cc8290805f1c7418f83450512098c168871d068a018c1488515005e033a031c2d10eaa1c740038321068a08cc37e828d0536035412a82a7039900be38e83450f8a228c43c8b0b02f5009e38e8345001a243c4a386550cfe1bc413886ef000e0c8400e831f0dfa1bfc261829b004209ec148830f0ad2009c1318513059a02a4210887d10f2207c4708bf50fde188c0508d1e804f1c741a289470dfe09ec0038321003a0c7c32a8de31a3e25ec31d8757065e00ba006c9470e3a0d1432a867f0de209c437780070642007418f835f001a0b4437f84c304f60a44192802704c6378c68f863b0eae00be0e088d6804f1c741a289470dfe09ec19286fd05360c0c32a80070642048c28982cd051a0cfc291807d061d003638e800d068900764a3871d068a195433f876d0dde0074168802700cd0036006886a804f1db403784950a7900764a3871d068a195433f876d0de2088c00e40238ee6314400ec5530e8d001e38e834500460ba411d8023005e001c00e8413128e19fc37f865505d21e14377871b0dfa18e424981c5004e2bec29f40238e3a008c1a240338d2e1a2456340238e3a018c143856f00660c7c68f8757005e001c00e89470cfe1bfc32a827b065e02c444381c501b2243c1a8812b0f061bf437882710452008c0d9866b158d036605889470caa001c00e8413005e018c06c8887038a005433f83810caa221c70c82b10de205945cc40d98caa0c22058c9470caa001c31c89470dfe09ec32a80631a3e00bc146871d00660c7c00e841307e61024185878305a20a9c09585090162243c067c30f01371bf40104063800e12e44a34033928e19fc01a8062805f00cc04d802f01b60b140ea8635057e01d42068007003a104c4a3806305d20ad43868294805f026c01989470e3a15d4162802f05b9026e4a3871d005e00cc4d2871d081a026c0e2838b0702001c00e8413128e033c0ea80d905a20a54033878a81b3036c17540cf800e18ea04dc00703b6)) (q (ReplayFast.packedGroup 6 0xbe45d882f1058e18ac34880070d460c540c889770b12027c2b981df121e036406780b10d561aa406b89cf13a218b44df40d7827a387a06acc3d005a031417d82e904660be4178800700461bf43128a7f13ba2a4c51b8a1b007a27f2062cc3d00d21a8c5c08069187a00b435181e5000e25dc3b8871b0c7219144bc402d800e25dc0168069018a30f443586fb0dfe1a8c31c840d112a18ec37e86910016008c06a85cd05660e4c2ba81d3010a035c07480fc81af095462381050b1233b42d6804501d5035631c840d09f61d3c0b58530818b30f4351889500d218e40f280070c8a1c2c3a38976805f001c4bb402d8dfe00bc01180c500161bf412a802d01aa30f434886a3188e035c0718869020a33b42ea80ea820b324c59b88791142238439285c281d7064454889c914aa30bc0be81ba81c708dc43340d7805a0314017800b0046324c37f8c4701aa30f434880690d46010417f815119da059c2038527052e219a038c07110d503160348c3d0d4600bc04fc767186e07e45c28090805f078c06a402d8df60bd417e8007018a1a8c61e889505fa0bd406a86910016008c649802d14ce296c52989e50d0619440af402d81aa349c01182f505fa1a440168a0d0bea27ba016c0d50d221a0c0118c9300160bd417e86a3187a225404b86a9058e00b44878cff01ae027c47d8983128227b44f389e113be159425a8c770efa2c54017812f11c6236c33c821902960424082819d105a07fc1ea8466813f1a0c13f809f0736307c1a9402d81aa1a4434180231926002c17a82fd0d4630f444a802d14de27b432881530291035e487834d13c203ac510827f11c6194428d40d5987a1a440038adf14c2002c0118aad1576035404b82fd05ea27d450986fb15ba2fec016843302e10356348800715be008c61e80690dfe035437d8adc81ab002c53086a317f62e0408f40c9983a31dc5fd402d8d4601a431c86a31636008c649802d01aa002c2068407038a08741c284f309ee01a435186910c761bf438681d304f2311c5d8808501f6059c4ea402d8aca1a4403486a301c60324016827d01ae045634a88a081af008c5c08496805b1a442b280c91826238447288e710f2229c3d38b0b005a1bf452a402d85ae00b2064ca1314c2307416b88e511ce229c3d3802d8d460cbc0be839d07420d2c36d874f0b1e17ba007c875106e12aa003c6910312001c35386fb15ba24e439880690d46003c4fa802d153a21ac62386250c72178c1f98d65022a378c55d402d8d4e003c4fa84cd000e038c37d8add030e24e439880690d461bfc04b8895073e28bc39a802d1aca378c2f38d9b02b21892007c0070d4e1bec56e818712721cc403486a3001e0794295889505aa02041718735081a04dc31d8625038a15a40e780d702b20ad455d400f899a1a9c37d8add030e24e439880690d462a740f88c470c4a020431c824b026e0fcc46d85690b46045459a80c91576014c5ba40078dfe1bf464386a70e6211f437d8add030e0e7c05480070ad22ab4010890f188e02043db82d913e9001e37e8c870e6211f41cf80a90d4e1bec56e8187001e0b640038d65065e30a2003c731073e003c37e8c870d4e001c55d847d0df62b740c380690f0e05d438d82e9188e189451787250366238440c8e0e82eb1a9c0038abb0e6211f41cf800f05b2078437e85350a4613c2007c6fd190e1cc423e80a90d4e001c55d86fb15ba061c03489f5001e30ac6b2878700a61c6c31285230191003e35389f50df62b744d4892712da0be422981f31ac9001e35386fb15ba061c2ed86ff000e228c450887916ae1bf456e8d9b0b5a00844fc40078d4e1bec56e87310dfe0e7c23e85db030e1abc35889390dfa321c6cd8511015205d400381f1145e0b34614800f06660cc4349883a800f24e435386fb15ba061c398847d0dfa321c28886ff073e02a44fa82d9000e003e24787b7001e2ab20c4c6fd190d04de55786a71559031e2b184d480d31bec063800b0c4a183c61e80c70cba1bf4010890f15b22b740c3800b00d22b7a063cc3d0cba2f1409b8ad915ba2b1c53b8187018e008c37e8bfb1576056454540c7955a2b7c56c8187158e27d453b86fd0dfe321c5098569018d061e3af87531576008c56f4137931e04dc0f187710046311c351860f0cea2aa43348ab7086e163c3a3413d80761d7c25a856518262384472885d114e108c6a181c7064e34cc04183c1027a0ffa09bcc3d026e008c312865d0c1e008c3128ad915ba27d4530817b8bc621aa09bcc3d188e19745e28643192604dc56c8add158e29dc4fa8aad14c22aec20d84b5040904de6498c3d188e19745e286430d2204dc0b38ac113de2adc52d85e31419059e694815f8292349c0a9c5651a45053e52c856514cd05266a8827f1a4e00cc09fc167182504de61e8bc50cba190c70f8d29188e263c09b8d50827b165c593413784fe1c143fa88e316722f440fa412b864a1ed2091c0f50f1d047e4ea8abb14ee284c2088bfd18a5041e2c8859b08c903d638e8c75004604da045c08b052903a607d813d030d03563a38749070a0aca062ca1b00e32bac5348acf00e22b92050cc6318f101f63a98ac880e3178c4fe4023804601f4038876f187a1b0436686cb0142154c0e280770b95008e03e8023083e154a057c31b064a0c44487402380fa008c3b7807116ca) (ReplayFast.packedGroup 6 0x1645b98b57166e22cc14e80b500d6041c0758de30e36140429a80ef11ee24f421789d7138e17f426989bd04ee13642bd864f1a72029413a40ef96e602d43c3832501d61c6c29a8501166e0a74054812b009a03bc08c85fd146103be6b989e681d71954348406b80fa30f45b980b5053a01ac32a865d15921d4c68a406b8f0e0c946f1871b13a214d40958885009a010c51581a900d627c205ac325058e0be417d82a5016202a44e8407d987a03ac3988b7316ae2cdc192871d053a0c0c1b18a5514ba041c53186550f0601f438d82c7054a23ac05489e5016a271203ec5350a4614e45298a5702f22712002c0eb0e622d5c192871d053a0c0c00281a714b20d8c52a872b181a176c07a80f901d6242c4a880f2800b1cc45ab83250e3a001412a80ef0e5630343aa8ded12c624740798ab6800b044c3988b7316ae0c9408a811700fa0b1c17c800501630c941528b25053a23ac6958d6080fb2d5c0898731022a045c3c38325053a0014083807d09c219542fe871b0a02183c05841078ea632e203ecb57064a2a3449589710ad2041a002cb57150e1094002807c822f0c946f186550d221d4c3d884250d1a12ba08acb7316ae1c7408a8de30caa2aa45578195197104565418325139a04ac0268a2703e227b2089c113022a2aa2077c71d04aa03ba08ac113150e03ac5ab8325084a1d4c3aa869101f30c9455b8a5d000b2d5c212875116e62cdc14e811514560ba42708a730bfa27c4042804d13a214e407c8005153202742828420822b1ed44e882fb078a26d404289f100ca0b2c64d411396ae0c9438e860d124a2a244b58aab022e041e39580f38d0e1a5c34c8059105e2dcc19286130c22188c596821b09ca200a077c541181903ae5ab800d0395016602c89950dfa26c202cc9b116ae01646068b3701d6267c3af81130ec61a444bf8991078a264c62689a281d7018402f805d0096011c02480eb0fe218344d140eb96ae0164606802313721d4c4d687ef13222dcc19286551bc625fc026812b130607c44c5405996e615c42b4899f133a26c461e8059013a02a44bf89a30a722dcc5ab829d016a260c47588df058e0b2c4c8898b00ca345c11340b58cba379c4da8de30ea21a443468d9080b3018402f805d0096011c024832505520eac0d980811305015602c80550b15004e05a80131b060afa074c59702ed038e6888cfd057d035e29d8082806f001c62381d711061e02018ca57006200da061c73701861ce200cc01913a228ac2158a9881a31524346872511b62cd447088790e6e1cec12d86af02aa2bd442380d108b20f6c22440d189b6023c35d40c99572146423940c382360c32041cc5b0a060f4c2f58ddd09cd01fe0be82db01dd01c606882b480cf196c29a802709860f140f780410472100c22084df0b9d016e6f182fb031e0eec1db8347047e016c0a381430c16019421a80848063168c52c402f8a6a110421f83cb005d009e3308783098600c4013805908ee382a013c0310dfa009c29a86610f061c6c033813301e61e741dc4067806214d433087830e36009c17784df050630f2018c6fd004e14d433087830e36130c37d886302fe03cc3058609093e00c461e82c1038a16d42c580550302382a018c05908f2382a013c4c30f06198429a8041077211041e58027005f1bf41f7402d8ea60d540188c768057001c015802312ed00ae016898d0056001c0178071075e2b7c3488ced0ebe03ac0408ab4805701a461e806700e233b4017802d0d22001c0158069187a1a8c06a800b0d2200bc676875f000e251c06b80eb14c100ae435800b0dfa066c04f875f0c560a74064832f11c223944738879104a229c3d380e30592030c015807f0106093c5568a8b0b3212b442f40838ebe1a0c307808281c7289c5118cbb0a06134c42f853b007e0f4c2538440813f0fc41768c7280e300bc61e80690d4601c44a3809f0bce035452d409f8d2200bc3af8007013e1bf400580210dfe2bb204fc691005e01c461e800700d21a8c06b809f15be035453040d7956a035452c4071805e1a44003807113ea27f44f7800b13da1644341876100ad01c601786910dfe01c42fa8a0c80e300bc38e8c47005a01c4005802f0d221d840bd808395522cec02b8ac680e300bc1cc871d000e01c2017c6a300d230f4016898f01c600ba033c02d187a1a4403486a301ae00bc005806701c6324c37e886b0ab60954623810901d2263c39288e5114e33b40418107064e03ac53b4107923625845568107144d04265368aa3150230c454c41078d061a8c06488e111c620945a188bf0c3a19d433b80c30c7208041f98dfa81d7164402b40e994c2296452d8a5314ce053c19388a116ae30d2071cc3703f205bc05981b080cf1bec3518c3d005a035c37e80670ab600bc0058691192609540718ac115762a1421386d481c709540718a6114ae294c5338107022a2fc2071c2550ab6038c0748a8b15ba30c456340e984aa03a44f489eb13da27ec3528bfd030503a625a827f0ca203a45518ab30326060c45088a5106a2ce42a3866d043d03a6341813e81c729dc4aa899314d629b45378a7d0d561aa436a85910d061a942a688e5088e111445381770f76183c29b40d7800e1a8c0348c3d12ee03563b880c58e9221ec3a3409f8b221d7c02b402d8dfa035461e802d018a0bec03482e90466))) (q (q (ReplayFast.packedGroup 6 0x203439d803f0e6d005e2ca87550ae213343f7832f11c2236c0498879166a203412d82490a8e1524244811f025a21243f38847002e122c26d850f0786116467583e4808f25dc266890f004233e42ca886b0556297c52e804710ea227c2e38c4d0416294c52b853b0cc2023e28181490105011e2ca8b35101a1cec12d859f0a9205540234073899a243c0108cf905560e643c280eb0636109404988db166a203439d803f84b6151c2a481550912011a000c00f19da25dc3aa86ff000207c461e403799da15c4435800f006e238443c8d2d0d2201cc487832511b620344bb84cd0dfe00fc3aa85df00020ca40f8802501922ddc67c81531052116c10586af02722dfc2818bfe80e733b44bb84cd0eaa15c40108cf90b2a015a01fc7550ae213344768b57106a0014394890f0636008467c86910b2a152406181011355005e04781250215003e007803f19f2005c67689770eaa15c40b78ced12ee1d542b8807310f20206470811880e725dc67687550b2a1cdc2b886b3189a2f8a00bcced12ee00fc67c8595001e1d542b8862b00e61b4400b88e111b621e459a880d0a8e00340408cb3022219d409f408194423134515407392ee16543aa857100af00ac6008118807f25dc2668021121e33b43aa86ff0102000201bc9770eaa15c408c40178eaa0462007cc3d0cb601cc4bb812b006e04ac00b800f19da25dc3aa84cd0ae21bfc1e28001121e008467c800d0232238446d8879166a16b402b8736802f08cc007841319da04ac31589770eaa1c7426685710dfe044c08381970a06008467c814919562e7400684370a96123c05286130b39003e67689770eaa1c7426685710cce21ac14e8017004233e406b800f01ba059c29d82fd007e21943c684c90232057c46d81c5166a20340ae8da506c20484158827901c20d2206ec0d719da25dc2668017004233e42ca80f5006f33b43aa8571099a1c7401b400f81ae33b44bb84cd002e008467c859510d6199c3aa857102ea0e643e48b7f0a060f2400780dd16ee2b1429d8149060a228404140f581ae33b44bb84cd002e008467c859510d60a7433387550e3a15c426882930f0a0f1428084850d461cdc47788ed10f22d0c07a417599da25dc2668017004233e42ca87550ae204645cf843c81af33b44bb87550ae2035c0b7c8ed16ae046206bc0d70a4e33b44bb84cd002e008467c85950eaa351c268843c81af149c3338242802f21ac67689770eaa1334487800511da005c06b8595010233e206bc52712ee035c268896881af25dc1198a46802f33b44358977002e238443c84cd000a23b44508881053a199c3aa85710256257c65d80d7144905ae1088a0e82cf0a744bb8ced0ae204ac2628c5307ce11bc46d841d1395059613389e680cf014c033414991022d0c59b88ef0292135a05ac0b5187904d6132821280971b0402540c18eda195436080c480d701ac4ef8649140501ae03588cd027604d2055c0a501560302095cced131a166c2c88977001633e203fc03b034604ac03f413b82762f4c4f340e1807e32fc07d818501c104ae3ea812a82bf101425e843e82bb05740b280fc81d70ba45c5836d01d626aa078c787031e1f62046c56d038901fe0be82db00fe023407841538eb21cda0a8cc750046324a0a7c4b5094a2f4a09bc1b1038a23f43a5412f8712113208dc4f9081a24fa08cc00d0e49003e00783fb0c2e037426e86190c1a046409b8c6504b604aa044c3bb01120c62060c12f0235011e060804706d1037e060804701bd037606080dc8297011c06083f68293030402381c2828f030402381e6821b011c060810c8263011c09841438182011c6ef40b9808e030405c413f8182011c35e413d81821aea09cc0c1046904de0608798825f03043c8412d8182011c57a412b8182011c3df411f808e03043dd411b808e1eba08cc0c11481045e02381c8822b26d41e280268227011c0608917141227ac52b8aa3025a2892083c0470182283c515892114ba27c40968acc8113097404440d1808e03042b4868d0a9a1c9446d8b35101a2f7c06840f98cbe101c29482d48183259c307896c80b32b8c50a80590ba1003e5c780c1001d03d612a8b6d1b463234182801881e71d4c348405d80ba28d2077c0c3034e234405840c390661c92030c0c3004209ca02fc4e717d622045a1842716ae228c5f88a6f083629ca02ec7ed1455012e3b680c480930acc597404780920184025805f008e017441d860f134503ae09c801081b7093414040b58a42085a058ca870ad22aa2048c6ef0de218ec31c84bf0986088c3d481dc80d702440358d3a81232b6c035cb57064a01ac048802301622fec307892c800b00144bb80b116ae0c9438e802304aa01aa058c00506290246002897680fb02cc048406b801a1caa02cc29d01b6278416689bc800b1bf4002401d801a1ec2002cb57003a01640028ab7002f15c43aa8c0c800b007403e873116ae041c00b878516ae1cc400e8107000a005e38e8d0517663032002c005187a01645ab810701d6007403e806b0eaa02c400b89ee81632dcc59b88b3064a23ac0d9804d058e273c38d83c50a0229c42138be50c9e1c7c314406b864a1c747034059803a1cc45ab83250e3a37b4703401d80b22a1c02c807d187a2dcc5ab829d020e2a3432a8de3003a272405882d913d1016603e8787187a) (ReplayFast.packedGroup 6 0x21ac0798037921e000c4bb40338002008c4bb84cd0e3a00840088033006e014c01c886b008603cc01f40438f0e003a01fc001004633e42b489770d2200fc47087250d1a2a6451583c913a100fe2b4887910322d0c005801901a2168c4e589eb144a06cc7074039800200dc5e28de2806f1c7426680010046004401986ff004233e42b48977175200dc34880c311b62cd4015826d00ad00ae4bb81f10056018201ac001004625dc5d484cd004233e42b480350072282201bc001004625dc38e84cd002200cc5d48691006e21ac01cca9913d6178c52b40378e3a133400080110066008467c8569004625dc01ac5a300ad00ce0108535022a130c3c186ff005e00cc3008609010e01546c3814102c20fd2019c535022a1e0c330871b00661bfc01080230bb2241c0b18897075204ca019c4c300ee021c662820319b900be33084c300ce21bc0f7849f0299006e01781c508ee2e9a00bc3551ba100460008535044230f2007c2e906da03ac15f82bd066e0ce4008831904ca302a005c01f0036136a000cc3d00721bfc01984cd002e04ac00780010e3a00d4005804b1ab1002e0078001001a1bfc01b8033099a005c5b6812b001633e467685710ebe1fd447088e510f22d0c45384d30bd60f4c253893507e614b44e58b0b141100d601c86ff002e04ac019800f0002002c67c8ced099a1c7401a40398dfe00dc01984cd002e2db4095800f0002002c67c8ced0ae21c7432a865b1ab2161c3af805d007207340b540398ebe15c44e3815913a100de37f8033099a005c5b6812b001e33b42b88037098a1d8c5d1811911c2239443c8819114e135c2698cbb17f226fc05c87ca806f000400680370cba005c0958033001e002c67c8ced099a1c74435823d1ab21fd44708879008a16b201bc0010cba005c0958033001e002c67c8ced099a1c7437f8035809635643af803710d5005e0198001001633b401a865d001a08cc01c80d501821bfc00b4039807200cc00080350466010c006865d001633b436086cd099618dc01f81bf05e6005a01fc77106fa12a201cc00104660034019800b19da00e436086cb0d9a071423886ff002e1dc42544017899a27042b8871d0246041400b84d30b1a2e8a01cc0350cba18e201ac001006600d4060877100f608cc37f800d121e33b426689c1001e00040058cf90e3a00ac02c8bb10ef2118c4e38a05059a033a01ac001006608cc0058cf919da0304015871d024615c40068bb10232041447180c7167204ea019c05f006a00040058cf919da21ac019812b00721a443af803680731db45ac4037899a156c00585710e3a00e4084800d023210dc47088e5090e21e45a188a7037a011a019c86b0dfe00d4000800b19f233b429584a9009203043a887710e121b3417188cb01fe1a442c780af00e600340194035800233b42b8871d00be00d4295804900f201d41bd80a30a62030401b8690806b017c000800b19da15c409580350ea21db43a08709007e1a4201ac05f099a156c095886b069600040058cf919da15c401a865d00fa031400682a300de1f7c348890f06fa1d7c3be8129086e19ec687403580be13342ad812b10d6003c0008ced0ae2021401a86550e221c3c3488da50ebe04dc04a86cb02e607dc5ff890f065e15cc00b40358dfe01f406280350d461f7c3488bb1001a0df43af814f0065017e000800b19da15c4266865b0a7608cc025812b001a1a443fa875f11c2239443c8b43114e020c4c6403f8c720fcc01cc4cd0ab61c7402f8108806f197401581190d3e1d7c321803e806b01bc360865508be0e9c045400f800230f40078035007200dc1c183790e86243c177800d015a1c7437f80c503e2190c32a80690d22048c0354037806a003c1778c3d006e1c2405980e2806f000461e800f012e0bbc01b4039812e0bbc39f8745006d00d661e800f05de000401a86cb025e038a01acc3d000200d40978b83000200d41bc833b187a266467685710ea21db40f88cfb11ca229c01c403f801a04ea01cc751001e00043b6869119da30f404b812b0ae22fcc1c583790696032c52989e702e21bfc50240358e9e0002007cc3d000200d403f803f001e00e43b8874c80ff2274159400f899a000461e80350dfe07c427182ab001633e4676803f0676243c44a89c1001d00fe36586cd038a23d42594039825e103401c84fe806b1bfc6768571000230f401f807f011e00d40058cf9084a1a4420d8c70806b1c9433f8034811f00fc38e80c102a101fe2668001007e33b42b888e110f201fc3b185c70dfe280a03fc001007e30f4000807f01821a4203fcced0ae2239445384cd16da04ac18085eb094e17b400088e1187a12d443c84d307a62d0c07284e7138e0fcc32d809f126901ce2b8875f0b922fca023c50309ce2d3c428885e807f0de41748771006f1d2c44d855c802f15c45318a5d02b2294a007c4cd0e3a09042d98763099a0364067871d0b6633fc2b88d0111c2239447388790fba229c3d3800f09ba134c13b80e90b260f5c03f89bf053e2e3c2b3814a801f15c4007870117fd003e2b884cd048a0cbc10a848b11c2236c5ca89bd138e029443c880d035e06ac13b80df09a5000601b800f055633b44bb8755099a15c44358001121e008467c859500e6005c52e80470caa00fc43a889f0b8e31341058a5314ae14ec047403f966a)) (q (ReplayFast.packedGroup 6 0x1c3a88003099a150c0078587121e0c9439588e110f2005600e812713a1002661e800919f215a40088001004625dc00180070ea61a4400684cd0caa21ac6f1822703da168c00a889111c223bc2a4872b02020c6c1928017121e0066189831706e20a6409a863a802f000401189770c72241431f86a3034a1cf41a580ae802b2d0c00e80188013000401189770006001c3a986ff0d2200440068751099a30f40108655121e21ac38d8de3044e001419282c71102002431c86c3120a00540068c8f031616d443086050aa2005a004cd6d064a0fcc00480170b1e139c0b48a6d153227ac01e89ca802f157c2aa81010ac21cac47088db103220b46368856802300040118977000e1d4c3a884cd0a46004461e85af004a1a4427c86550816026438d401190d633e40008523004625dc00387530ea230f401280110d22195438d8de3058e1c74000802312ee000c00387530d2215a43a884cd002629cc4f88d6313a200ec054833f03d6013c6be890f02e621f418d8d1b0fc6071407680b70569004e30789d513ea00a453b401185f2197438d400b8b4604744408b370842002c30a80e71421002e50980a913a90026588810e800f1bfc001871d099a0004011886b001214e40058085000e1e0c0088013187a195438d82c705de006c048863b002e19fc0e0826b04ca02bc39388e103022064412824706220d3c48782af10ad006e00080230022002400387830a7230f432a871b05de1334001800b010a004c43589770d46018400688ed16ae0014369890f004233e200bc63b0c72077400a830a80271e0c29c8de3031e0bec07e8013002e36940b683bb0dda0d7200bc2fb031e1e0c0468d2e802714e40c782fb01fa01943c18077097e34bc1ae860b0936127c42c814507a21eb46c14011987a00040048071000e1e0c001800b010a14e443584cd0e3a19545d283ad1bc61c6c2408531038a18ec16380cd0582097c27d85f70cfe03dc04e82790f6e243a003c001001221ac61e801300e200940e2801105f61c4429880ff015e001a008c0010012004c0388c3d004a071400880030016021429c886b0046133438e8017003e006c107826504d2009c0cf80fb16e209e467c890f067a15a40314027800200240098071187a009400d800b03721c742668003002e317c67f8007801a001a012c5b704b1006e435801f015e0034000871d099a000c004800b187a004c00b80078002008c3938b570006002c5d8801300220024348853910d625dc003801b0141007e38e84cd0002000c004800b187a004c00b801117621a4429c886b004625dc1c7802101de238c5ab800d000e2ce436f801b18c5005e04285390f0e063c2e98065023603f462085b709ee07141e3801701361f4432040178f0e14e418c805a8027004400486910006002c04280010a7221ac0118037006a34bc3c3818f05f636940ae8088802330f400486910006002c04280010a72008c4bb84cd05de034c036803513020db4078806503b20ce4009400b8002002429c886b00061334011897703c200944da82fd19f21a442b480110c1a1a3436988e111c6236c5ab88b510f22ce459a800b003e341c1ef864b1172136c6b48b7f014a184c30881b501a604f40558a2d102212c400b80db0dc9007e000802312ee13340128cf9001226d434880110d1a1b4c46d8b3516ae14e443581f10cba378c015801b8c1e1de400b8a608023002400089b50d2213340128cf905fa078429c886b0006008c4bb8a73001a004456281f10cba001c5638a2b1bc600b452e40118da6236c59a88e31672238445d882510f224842b48db90c8e01442638c250e6e1b7436f8a9902b607ec12680d30c62047c5158617101e04c408b82ad01b602941988366801321ac00184cd0022009467c801b13a2358c054800880371334008802519f2000c00d801f001a123c28983a4803f006c2668011004a33e42b4886b0006000421784db10f2238412286d3138a1a342fe89d6803702fc435401190d6000c008801b19f215a4040801d916a21e440c800b02ca06cc00e80a905b2136c0d682a10412029c1988146803b002c26689c7085e193c69c84db0c22007a00dc01110d6000c2668021121e0c9400e88e1116a206400d88f7138e26f4217864f036634e430882a9003f1a6434b86130155006e00e801b11c100762668021121e0074435401b90d61334010890f064a00440018879103201340b2401190d6000c26689d11ac627c4054801110f220642108cf9004234344874011899a238400880b1023100464f8886b13a20b6405484cd0042243c00687b6801300342474003800214d40118977099a00cc4878003022a1e0c330871b10d6001419288810012009c1768c230022009467c803106d6007c4e540098cc2130c08a805310de00bc02085b70b76006c6ab40038066243c000802312ee00e40048053046621ac4988002801300040118033121e25dc5d4886b000600cc4358001007202d467c80230a6a1bfc67f89771752109446d8b3511c220645ab80091012040c5bb801705fa034c3e44009804625dc00480f903e2163c2288c548073000401186ff0066243c4bb8039007e283c50a8a030d1a001c44c403f899a00040118033007225dc5d4890f000a00dc476802b1879007e0a182d7003e055c48b40398002008c019897700a6) (ReplayFast.packedGroup 3 0x1a7e1bf437d898f191a00040118977000e1d5c6a98001004625dc00387530006001437f85fd0d21001600080090a72000c37f84cd004625dc0088005001e1c3c4358501001a161c00a889111c223bc395831b064a243c0108cf90016168c2a4801702020062002c86b0dfe000429c8501000e000c266802312ee15a42bd85790e4633e4010890f000a1f6c4408587002624845398ac713e227446d880a90076013405e82d907ae03b440a80bb105a1874086400f90d61bfc00080090a7200440068003099a003c67c8021121e0c9439588e1002b21e426680150b0d003e43586ff0002002429c8011001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1866941 : (runProg 6 (evenMask 217) (s1866941,get4 s1866941 0) p1866941).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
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
  intro h49 h60 h114 h117 h122 h123
  have u49 := posOk (f:=f) (i:=49) ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mpr h49)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u113 := (R u49 Z2488 49)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u49 Z2916 49) 57)
  have u59 := (R u57 (R u49 Z2920 49) 57)
  have u61 := (R u57 (R u49 Z2923 49) 57)
  have u41 := (R u57 (R u49 Z2926 49) 57)
  have u25 := (R u57 (R u49 Z2927 49) 57)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866941 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3512,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z988,Z4049,Z988,Z988⟩,Z1773,Z2482⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3718,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1184,Z4113,Z1184,Z1184⟩,(R u7 Z1965 7),Z2754⟩,⟨⟨Z580,Z3908,Z580,Z580⟩,Z1423,Z2223,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z761,Z3980,Z761,Z761⟩,Z1572,Z2356,Z3306⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3572,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1041,Z4065,Z1041,Z1041⟩,Z1823,(R u49 Z2547 49)⟩,⟨⟨Z425,Z3759,Z425,Z425⟩,⟨(R Z1290 u25 25),(R Z4129 u60 60),(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R u71 Z2003 71),(R (R Z2804 u114 114) u117 117)⟩,⟨⟨Z633,(R Z3925 u114 114),Z633,Z633⟩,Z1486,Z2254,Z3173⟩,⟨⟨(R u65 Z821 65),Z4000,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1613,Z2392,Z3333⟩⟩,⟨⟨⟨Z188,Z3616,Z188,Z188⟩,⟨(R u70 Z1099 70),Z4081,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1851,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z490,Z3816,Z490,Z490⟩,⟨(R (R Z1372 u89 89) u123 123),Z4145,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2051,Z2837⟩,⟨⟨(R u70 Z674 70),Z3945,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1523,Z2273,Z3246⟩,⟨⟨Z898,Z4017,Z898,Z898⟩,(R u1 Z1644 1),Z2419,Z3386⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3658,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u71 Z1144 71),(R Z4097 u117 117),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1923 6),Z2690⟩,⟨⟨Z526,Z3876,Z526,Z526⟩,⟨Z1404,(R Z4162 u60 60),Z1404,Z1404⟩,(R Z2165 u105 105),Z2883⟩,⟨⟨(R u71 Z720 71),Z3961,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1549,Z2329,Z3279⟩,⟨⟨Z951,Z4033,Z951,Z951⟩,Z1710,Z2439,Z3437⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3522,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1001,Z4053,Z1001,Z1001⟩,Z1784,Z2486⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3725,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1196,Z4117,Z1196,Z1196⟩,(R u7 Z1974 7),Z2761⟩,⟨⟨Z599,Z3912,Z599,Z599⟩,(R (R Z1451 u25 25) u61 61),Z2228,(R u122 Z3089 122)⟩,⟨⟨Z772,Z3984,Z772,Z772⟩,Z1578,Z2362,Z3310⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3581,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1057,Z4069,Z1057,Z1057⟩,Z1829,(R Z2567 u58 58)⟩,⟨⟨Z437,Z3763,Z437,Z437⟩,⟨(R (R Z1294 u25 25) u58 58),(R Z4133 u114 114),(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z2016,Z2809⟩,⟨⟨(R u6 Z644 6),(R Z3930 u117 117),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1491,Z2258,(R (R Z3181 u58 58) u61 61)⟩,⟨⟨Z845,(R Z4005 u117 117),Z845,Z845⟩,Z1618,Z2399,Z3341⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3632,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1105,(R Z4085 u117 117),Z1105,Z1105⟩,(R Z1875 u5 5),Z2654⟩,⟨⟨Z500,Z3825,Z500,Z500⟩,⟨Z1376,(R Z4149 u114 114),Z1376,Z1376⟩,Z2061,Z2841⟩,⟨⟨Z686,Z3949,Z686,Z686⟩,Z1533,(R (R Z2299 u41 41) u61 61),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z913,Z4021,Z913,Z913⟩,(R u49 (R u1 Z1659 1) 49),Z2424,Z3412⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3670,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u71 Z1152 71),Z4101,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1935 70),(R Z2696 u114 114)⟩,⟨⟨Z539,Z3880,Z539,Z539⟩,⟨Z1408,(R Z4166 u60 60),Z1408,Z1408⟩,(R Z2192 u41 41),Z2894⟩,⟨⟨(R u71 Z727 71),(R Z3966 u114 114),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1555,Z2335,Z3292⟩,⟨⟨Z964,Z4037,Z964,Z964⟩,Z1720,Z2453,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3546,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1009,Z4057,Z1009,Z1009⟩,Z1798,(R u57 (R u49 Z2496 49) 57)⟩,⟨⟨(R u1 Z379 1),Z3737,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1204,Z4121,Z1204,Z1204⟩,(R u71 Z1988 71),Z2766⟩,⟨⟨Z613,Z3916,Z613,Z613⟩,(R (R Z1476 u89 89) u125 125),Z2236,(R u122 Z3093 122)⟩,⟨⟨Z786,Z3989,Z786,Z786⟩,Z1583,Z2383,Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3593,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1076 6),Z4073,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1837,(R Z2619 u59 59)⟩,⟨⟨Z450,Z3775,Z450,Z450⟩,⟨(R (R Z1345 u25 25) u59 59),(R Z4137 u60 60),(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,Z2023,Z2815⟩,⟨⟨(R u6 Z651 6),(R Z3934 u60 60),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1499,Z2262,Z3211⟩,⟨⟨Z858,(R Z4009 u60 60),Z858,Z858⟩,Z1624,Z2410,Z3373⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3642,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u7 Z1122 7),Z4089,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1889,Z2666⟩,⟨⟨Z507,Z3830,Z507,Z507⟩,⟨Z1381,(R Z4153 u117 117),Z1381,Z1381⟩,Z2132,Z2859⟩,⟨⟨(R u7 Z695 7),Z3953,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1538,Z2311,Z3264⟩,⟨⟨Z929,(R Z4025 u114 114),Z929,Z929⟩,(R (R Z1687 u105 105) u113 113),Z2430,Z3422⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3690,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1163,Z4105,Z1163,Z1163⟩,(R u70 Z1946 70),(R u49 Z2706 49)⟩,⟨⟨Z553,Z3884,Z553,Z553⟩,Z1414,(R (R Z2196 u41 41) u59 59),Z2907⟩,⟨⟨Z735,Z3971,Z735,Z735⟩,Z1563,Z2341,Z3297⟩,⟨⟨Z973,(R Z4041 u114 114),Z973,Z973⟩,(R Z1745 u114 114),Z2460,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3566,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1022,Z4061,Z1022,Z1022⟩,Z1804,(R u57 (R u49 Z2503 49) 57)⟩,⟨⟨(R u65 Z405 65),Z3754,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1213,(R Z4125 u114 114),Z1213,Z1213⟩,(R u71 Z1997 71),Z2771⟩,⟨⟨Z622,Z3920,Z622,Z622⟩,(R (R Z1480 u89 89) u125 125),(R Z2249 u60 60),Z3097⟩,⟨⟨(R u1 Z795 1),Z3995,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1587,Z2387,Z3321⟩⟩,⟨⟨⟨Z141,Z3611,Z141,Z141⟩,⟨(R u70 Z1089 70),Z4077,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1847,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z477,Z3782,Z477,Z477⟩,⟨Z1356,Z4141,Z1356,Z1356⟩,Z2034,Z2823⟩,⟨⟨(R u70 Z667 70),Z3939,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1510,Z2268,(R (R Z3233 u59 59) u61 61)⟩,⟨⟨Z892,Z4013,Z892,Z892⟩,Z1637,Z2414,Z3380⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3652,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1129 7),Z4093,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1912 6),Z2680⟩,⟨⟨Z516,Z3868,Z516,Z516⟩,⟨Z1389,(R Z4158 u117 117),Z1389,Z1389⟩,(R (R Z2141 u41 41) u58 58),Z2865⟩,⟨⟨(R u7 Z704 7),Z3957,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1544,(R (R Z2325 u105 105) u125 125),Z3272⟩,⟨⟨Z939,(R Z4029 u60 60),Z939,Z939⟩,Z1698,Z2434,Z3432⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3710,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1174,Z4109,Z1174,Z1174⟩,(R u70 Z1951 70),Z2716⟩,⟨⟨Z576,Z3904,Z576,Z576⟩,Z1419,(R (R Z2217 u105 105) u123 123),Z2911⟩,⟨⟨Z752,Z3975,Z752,Z752⟩,Z1567,Z2346,Z3301⟩,⟨⟨Z978,(R Z4045 u60 60),Z978,Z978⟩,Z1754,Z2472,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3517,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z994,Z4050,Z994,Z994⟩,Z1775,Z2483⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3719,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1187,Z4114,Z1187,Z1187⟩,(R u7 Z1967 7),Z2755⟩,⟨⟨Z586,Z3909,Z586,Z586⟩,Z1428,Z2224,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z763,Z3981,Z763,Z763⟩,Z1573,Z2357,Z3307⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3574,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4066,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,Z1824,(R u49 Z2548 49)⟩,⟨⟨Z427,Z3760,Z427,Z427⟩,⟨(R (R Z1291 u25 25) u58 58),Z4130,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u71 Z2004 71),Z2806⟩,⟨⟨(R u6 Z635 6),(R Z3926 u114 114),(R u6 Z635 6),(R u6 Z635 6)⟩,Z1487,Z2255,Z3174⟩,⟨⟨(R u65 Z824 65),(R Z4001 u114 114),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1614,Z2394,Z3335⟩⟩,⟨⟨⟨Z189,Z3617,Z189,Z189⟩,⟨(R u70 Z1100 70),Z4082,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1857,Z2647⟩,⟨⟨Z493,Z3817,Z493,Z493⟩,⟨(R Z1373 u123 123),Z4146,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2054,Z2838⟩,⟨⟨(R u70 Z676 70),Z3946,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1529,Z2276,Z3247⟩,⟨⟨Z900,Z4018,Z900,Z900⟩,(R u1 Z1647 1),Z2420,Z3388⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3663,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u71 Z1146 71),Z4098,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1924 6),Z2691⟩,⟨⟨Z527,Z3877,Z527,Z527⟩,⟨Z1405,Z4163,Z1405,Z1405⟩,Z2170,Z2884⟩,⟨⟨(R u71 Z721 71),Z3963,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1550,Z2330,Z3280⟩,⟨⟨Z952,Z4034,Z952,Z952⟩,Z1715,Z2440,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3524,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1002,Z4054,Z1002,Z1002⟩,Z1786,Z2487⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3727,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1198,(R Z4118 u117 117),Z1198,Z1198⟩,(R u7 Z1976 7),Z2762⟩,⟨⟨(R Z601 u5 5),Z3913,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1453 u25 25) u61 61),Z2230,(R u122 Z3090 122)⟩,⟨⟨Z775,Z3985,Z775,Z775⟩,Z1579,Z2380,Z3313⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3582,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u6 Z1067 6),(R Z4070 u114 114),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1831,Z2594⟩,⟨⟨Z440,Z3765,Z440,Z440⟩,⟨Z1322,Z4134,Z1322,Z1322⟩,Z2017,Z2810⟩,⟨⟨(R u6 Z647 6),Z3931,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1492,Z2259,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z847,(R Z4006 u117 117),Z847,Z847⟩,Z1620,Z2401,Z3352⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3633,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1110,Z4086,Z1110,Z1110⟩,(R Z1878 u5 5),Z2659⟩,⟨⟨Z503,Z3826,Z503,Z503⟩,⟨Z1377,(R (R Z4150 u60 60) u114 114),Z1377,Z1377⟩,Z2062,Z2849⟩,⟨⟨(R u7 Z688 7),Z3950,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1534,(R (R Z2301 u41 41) u61 61),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z916,Z4022,Z916,Z916⟩,(R u65 Z1670 65),Z2425,Z3413⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3675,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u71 Z1153 71),Z4102,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1938 70),(R u49 Z2701 49)⟩,⟨⟨Z550,Z3881,Z550,Z550⟩,⟨Z1409,Z4167,Z1409,Z1409⟩,(R (R Z2193 u41 41) u59 59),Z2903⟩,⟨⟨(R u71 Z729 71),Z3967,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1559,Z2337,Z3294⟩,⟨⟨Z966,Z4038,Z966,Z966⟩,Z1721,Z2456,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3550,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1013,(R Z4058 u117 117),Z1013,Z1013⟩,Z1799,(R u57 (R u49 Z2497 49) 57)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3743,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨Z1207,Z4122,Z1207,Z1207⟩,(R u71 Z1991 71),Z2767⟩,⟨⟨Z616,Z3917,Z616,Z616⟩,(R (R Z1477 u89 89) u125 125),Z2238,(R u122 Z3094 122)⟩,⟨⟨Z787,Z3991,Z787,Z787⟩,Z1584,Z2384,Z3318⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3595,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1077 6),(R Z4074 u60 60),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1839,Z2627⟩,⟨⟨Z472,Z3776,Z472,Z472⟩,⟨(R (R Z1346 u25 25) u59 59),Z4138,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,Z2025,Z2817⟩,⟨⟨Z656,Z3935,Z656,Z656⟩,Z1500,Z2263,Z3219⟩,⟨⟨Z860,(R Z4010 u60 60),Z860,Z860⟩,Z1634,Z2411,Z3375⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3644,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u7 Z1124 7),Z4090,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R (R Z1901 u69 69) u117 117),(R Z2668 u60 60)⟩,⟨⟨Z510,Z3854,Z510,Z510⟩,⟨Z1383,Z4154,Z1383,Z1383⟩,(R (R Z2138 u41 41) u58 58),Z2860⟩,⟨⟨(R u7 Z697 7),Z3954,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1540,Z2317,Z3266⟩,⟨⟨Z931,Z4026,Z931,Z931⟩,Z1693,Z2431,Z3424⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3696,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1168,(R Z4106 u114 114),Z1168,Z1168⟩,(R u70 Z1947 70),(R u49 Z2707 49)⟩,⟨⟨Z570,Z3885,Z570,Z570⟩,Z1416,Z2201,Z2908⟩,⟨⟨Z739,Z3972,Z739,Z739⟩,Z1564,Z2342,Z3298⟩,⟨⟨Z974,Z4042,Z974,Z974⟩,Z1746,Z2461,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3568,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1027 u5 5),Z4062,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1812,(R u57 (R u49 Z2505 49) 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3756,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1214,Z4126,Z1214,Z1214⟩,(R u71 Z1999 71),Z2776⟩,⟨⟨Z625,Z3921,Z625,Z625⟩,Z1481,Z2250,(R Z3103 u123 123)⟩,⟨⟨(R u49 (R u1 Z802 1) 49),Z3996,(R u49 (R u1 Z802 1) 49),(R u49 (R u1 Z802 1) 49)⟩,Z1609,Z2388,Z3327⟩⟩,⟨⟨⟨Z161,Z3613,Z161,Z161⟩,⟨(R u70 Z1091 70),Z4078,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1848,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z478,Z3787,Z478,Z478⟩,⟨Z1365,(R Z4142 u117 117),Z1365,Z1365⟩,Z2042,Z2824⟩,⟨⟨(R u70 Z668 70),Z3940,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1518,Z2269,(R (R Z3234 u59 59) u61 61)⟩,⟨⟨(R Z895 u114 114),Z4014,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1638,Z2415,Z3382⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3653,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1130 7),Z4094,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1915 6),Z2681⟩,⟨⟨Z519,Z3873,Z519,Z519⟩,⟨Z1392,(R (R Z4159 u60 60) u117 117),Z1392,Z1392⟩,(R (R Z2142 u41 41) u58 58),Z2869⟩,⟨⟨(R u7 Z706 7),Z3958,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1545,(R Z2326 u125 125),Z3273⟩,⟨⟨Z942,Z4030,Z942,Z942⟩,Z1701,Z2435,Z3433⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3713,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1176,(R Z4110 u60 60),Z1176,Z1176⟩,Z1952,(R u49 Z2719 49)⟩,⟨⟨Z577,Z3905,Z577,Z577⟩,Z1420,(R (R Z2219 u105 105) u123 123),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z755,Z3976,Z755,Z755⟩,Z1569,Z2348,Z3303⟩,⟨⟨Z979,Z4046,Z979,Z979⟩,Z1763,Z2477,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3519,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z999,Z4051,Z999,Z999⟩,Z1778,Z2484⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3722,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1191,Z4115,Z1191,Z1191⟩,(R u7 Z1968 7),Z2756⟩,⟨⟨Z590,Z3910,Z590,Z590⟩,Z1431,Z2225,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z766,Z3982,Z766,Z766⟩,Z1575,Z2359,Z3308⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3575,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z1054 u69 69) u117 117),Z4067,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,Z1825,(R u49 Z2551 49)⟩,⟨⟨Z431,Z3761,Z431,Z431⟩,⟨(R (R Z1292 u25 25) u58 58),Z4131,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z2005,Z2807⟩,⟨⟨(R u6 Z638 6),Z3927,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1488,Z2256,(R (R Z3179 u58 58) u61 61)⟩,⟨⟨(R u65 Z830 65),(R Z4002 u114 114),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1615,Z2396,Z3337⟩⟩,⟨⟨⟨Z190,Z3619,Z190,Z190⟩,⟨(R u70 Z1102 70),(R Z4083 u114 114),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1860,Z2651⟩,⟨⟨Z495,Z3823,Z495,Z495⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4147 u114 114),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2059,Z2839⟩,⟨⟨(R u70 Z677 70),Z3947,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1530,Z2280,Z3257⟩,⟨⟨Z903,Z4019,Z903,Z903⟩,(R u49 (R u1 Z1650 1) 49),Z2421,Z3390⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3665,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u71 Z1148 71),(R Z4099 u60 60),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1925 6),Z2692⟩,⟨⟨Z528,Z3878,Z528,Z528⟩,⟨Z1406,Z4164,Z1406,Z1406⟩,Z2188,Z2885⟩,⟨⟨(R u71 Z723 71),Z3964,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1552,Z2332,Z3284⟩,⟨⟨Z955,Z4035,Z955,Z955⟩,Z1716,Z2444,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3531,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1003,Z4055,Z1003,Z1003⟩,Z1789,(R u57 (R u49 Z2490 49) 57)⟩,⟨⟨(R u1 Z370 1),Z3733,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1200,Z4119,Z1200,Z1200⟩,(R u7 Z1977 7),Z2764⟩,⟨⟨(R Z602 u5 5),Z3914,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1457,Z2232,(R u122 Z3091 122)⟩,⟨⟨Z781,Z3986,Z781,Z781⟩,Z1581,Z2381,Z3314⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3589,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1069 6),Z4071,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1832,(R u49 Z2606 49)⟩,⟨⟨Z442,Z3767,Z442,Z442⟩,⟨Z1327,(R Z4135 u117 117),Z1327,Z1327⟩,Z2019,Z2811⟩,⟨⟨(R u6 Z648 6),Z3932,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1493,Z2260,(R Z3184 u58 58)⟩,⟨⟨Z854,Z4007,Z854,Z854⟩,Z1621,Z2404,Z3353⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3635,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u7 Z1118 7),(R Z4087 u60 60),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1880,Z2660⟩,⟨⟨Z504,Z3827,Z504,Z504⟩,⟨Z1378,(R Z4151 u114 114),Z1378,Z1378⟩,Z2117,Z2850⟩,⟨⟨(R u7 Z691 7),Z3951,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1535,(R (R Z2302 u41 41) u61 61),(R Z3262 u123 123)⟩,⟨⟨Z924,Z4023,Z924,Z924⟩,(R u65 Z1673 65),Z2427,Z3415⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3677,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u71 Z1155 71),Z4103,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1940 70),Z2703⟩,⟨⟨Z551,Z3882,Z551,Z551⟩,Z1410,(R (R Z2194 u41 41) u59 59),Z2904⟩,⟨⟨(R u71 Z730 71),(R Z3969 u117 117),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1561,Z2339,Z3295⟩,⟨⟨Z969,Z4039,Z969,Z969⟩,(R Z1743 u114 114),Z2458,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3563,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1015,Z4059,Z1015,Z1015⟩,Z1800,(R u57 (R u49 Z2499 49) 57)⟩,⟨⟨(R u65 Z396 65),Z3746,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1210,Z4123,Z1210,Z1210⟩,(R u71 Z1993 71),Z2768⟩,⟨⟨Z618,Z3918,Z618,Z618⟩,(R Z1478 u125 125),Z2241,Z3095⟩,⟨⟨Z789,Z3993,Z789,Z789⟩,Z1585,Z2385,Z3319⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3596,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z4075,Z1079,Z1079⟩,Z1844,Z2630⟩,⟨⟨Z473,Z3778,Z473,Z473⟩,⟨(R (R Z1348 u25 25) u59 59),Z4139,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,Z2028,Z2820⟩,⟨⟨(R u70 Z661 70),Z3936,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1508,Z2266,Z3231⟩,⟨⟨Z863,Z4011,Z863,Z863⟩,Z1635,Z2412,Z3376⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3645,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u7 Z1126 7),Z4091,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1905,Z2678⟩,⟨⟨Z512,Z3861,Z512,Z512⟩,⟨Z1386,Z4156,Z1386,Z1386⟩,(R Z2139 u41 41),Z2862⟩,⟨⟨(R u7 Z700 7),Z3955,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1541,(R (R Z2323 u105 105) u125 125),Z3267⟩,⟨⟨Z933,(R Z4027 u117 117),Z933,Z933⟩,Z1694,Z2432,Z3425⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3707,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1170,Z4107,Z1170,Z1170⟩,(R u70 Z1949 70),(R u49 Z2712 49)⟩,⟨⟨Z574,Z3886,Z574,Z574⟩,Z1417,Z2205,Z2909⟩,⟨⟨Z746,(R Z3973 u60 60),Z746,Z746⟩,Z1565,Z2343,Z3299⟩,⟨⟨Z976,(R Z4043 u117 117),Z976,Z976⟩,Z1748,Z2466,Z3473⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3569,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1032,Z4063,Z1032,Z1032⟩,Z1817,(R u57 (R u49 Z2506 49) 57)⟩,⟨⟨Z421,Z3757,Z421,Z421⟩,⟨Z1269,(R Z4127 u117 117),Z1269,Z1269⟩,(R u71 Z2000 71),(R (R Z2800 u114 114) u117 117)⟩,⟨⟨(R Z627 u69 69),Z3923,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1482,Z2252,Z3158⟩,⟨⟨(R u1 Z804 1),Z3997,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1610,Z2389,Z3328⟩⟩,⟨⟨⟨Z163,Z3614,Z163,Z163⟩,⟨(R u70 Z1095 70),Z4079,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1849,(R Z2643 u113 113)⟩,⟨⟨Z481,Z3799,Z481,Z481⟩,⟨(R (R Z1370 u89 89) u123 123),Z4143,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2043,Z2829⟩,⟨⟨(R u70 Z670 70),Z3943,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1519,Z2270,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R Z896 u114 114),Z4015,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1639,Z2416,Z3384⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3654,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1139 71),(R Z4095 u114 114),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1918 6),Z2682⟩,⟨⟨Z521,Z3874,Z521,Z521⟩,⟨(R Z1398 u60 60),(R Z4160 u117 117),(R Z1398 u60 60),(R Z1398 u60 60)⟩,(R Z2143 u58 58),Z2880⟩,⟨⟨(R u71 Z714 71),Z3959,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1546,(R (R Z2327 u105 105) u125 125),Z3274⟩,⟨⟨Z945,Z4031,Z945,Z945⟩,Z1704,Z2436,Z3434⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3715,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1178,Z4111,Z1178,Z1178⟩,Z1958,(R Z2724 u61 61)⟩,⟨⟨Z578,Z3906,Z578,Z578⟩,Z1421,(R (R Z2220 u105 105) u123 123),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z758,Z3977,Z758,Z758⟩,Z1570,Z2351,Z3304⟩,⟨⟨Z982,Z4047,Z982,Z982⟩,Z1769,Z2479,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3521,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1000,Z4052,Z1000,Z1000⟩,Z1780,Z2485⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3724,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1194,(R Z4116 u114 114),Z1194,Z1194⟩,(R u7 Z1971 7),Z2758⟩,⟨⟨Z596,Z3911,Z596,Z596⟩,(R (R Z1450 u25 25) u61 61),Z2227,(R u122 (R Z2998 u114 114) 122)⟩,⟨⟨Z771,Z3983,Z771,Z771⟩,Z1576,Z2360,Z3309⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3578,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z1056 u69 69) u117 117),Z4068,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,Z1828,Z2560⟩,⟨⟨Z433,Z3762,Z433,Z433⟩,⟨(R (R Z1293 u25 25) u58 58),Z4132,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z2011,Z2808⟩,⟨⟨(R u6 Z642 6),(R Z3929 u117 117),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1490,Z2257,(R (R Z3180 u58 58) u61 61)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4003,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1616,Z2398,Z3339⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3620,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1103 70),Z4084,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1869,Z2653⟩,⟨⟨Z496,Z3824,Z496,Z496⟩,⟨Z1375,(R (R Z4148 u114 114) u117 117),Z1375,Z1375⟩,Z2060,Z2840⟩,⟨⟨(R u70 Z679 70),Z3948,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1532,(R (R Z2297 u41 41) u61 61),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z907,Z4020,Z907,Z907⟩,(R u49 (R u1 Z1656 1) 49),Z2422,Z3410⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3666,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u71 Z1150 71),Z4100,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1926,Z2693⟩,⟨⟨Z538,Z3879,Z538,Z538⟩,⟨Z1407,(R Z4165 u60 60),Z1407,Z1407⟩,(R (R Z2191 u41 41) u59 59),Z2890⟩,⟨⟨(R u71 Z726 71),(R Z3965 u114 114),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1553,Z2333,Z3291⟩,⟨⟨Z962,Z4036,Z962,Z962⟩,Z1718,Z2450,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3545,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1004,(R Z4056 u114 114),Z1004,Z1004⟩,Z1794,(R u57 (R u49 Z2493 49) 57)⟩,⟨⟨(R u1 Z373 1),Z3735,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1202,(R Z4120 u60 60),Z1202,Z1202⟩,(R u7 Z1978 7),Z2765⟩,⟨⟨Z610,Z3915,Z610,Z610⟩,Z1468,Z2234,(R u122 Z3092 122)⟩,⟨⟨Z784,Z3987,Z784,Z784⟩,Z1582,Z2382,Z3315⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3591,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1073 6),(R Z4072 u117 117),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1834,(R u49 Z2607 49)⟩,⟨⟨Z443,Z3769,Z443,Z443⟩,⟨(R (R Z1344 u25 25) u59 59),Z4136,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,Z2022,Z2814⟩,⟨⟨(R u6 Z650 6),(R Z3933 u60 60),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1494,Z2261,(R Z3208 u125 125)⟩,⟨⟨Z856,Z4008,Z856,Z856⟩,Z1623,Z2409,Z3372⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3641,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u7 Z1120 7),Z4088,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1883,Z2663⟩,⟨⟨Z506,Z3829,Z506,Z506⟩,⟨Z1380,(R Z4152 u114 114),Z1380,Z1380⟩,Z2130,(R Z2856 u117 117)⟩,⟨⟨(R u7 Z694 7),Z3952,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1536,Z2306,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z928,Z4024,Z928,Z928⟩,(R u65 Z1679 65),Z2429,Z3417⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3689,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1156 71),Z4104,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1944 70),Z2704⟩,⟨⟨Z552,Z3883,Z552,Z552⟩,Z1411,(R Z2195 u59 59),Z2906⟩,⟨⟨(R u71 Z732 71),(R Z3970 u117 117),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1562,Z2340,Z3296⟩,⟨⟨Z972,Z4040,Z972,Z972⟩,(R Z1744 u114 114),Z2459,Z3469⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3564,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1019,(R Z4060 u60 60),Z1019,Z1019⟩,Z1802,(R u57 (R u49 Z2502 49) 57)⟩,⟨⟨(R u65 Z399 65),Z3749,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1212,Z4124,Z1212,Z1212⟩,(R u71 Z1994 71),Z2770⟩,⟨⟨Z619,Z3919,Z619,Z619⟩,(R (R Z1479 u89 89) u125 125),(R Z2248 u60 60),Z3096⟩,⟨⟨Z792,Z3994,Z792,Z792⟩,Z1586,Z2386,Z3320⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3610,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1086 70),Z4076,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1846,Z2639⟩,⟨⟨Z474,Z3780,Z474,Z474⟩,⟨Z1353,(R Z4140 u114 114),Z1353,Z1353⟩,Z2033,Z2821⟩,⟨⟨(R u70 Z664 70),Z3937,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1509,Z2267,(R (R Z3232 u59 59) u61 61)⟩,⟨⟨Z868,Z4012,Z868,Z868⟩,Z1636,Z2413,Z3378⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3651,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u7 Z1127 7),Z4092,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1909 6),Z2679⟩,⟨⟨Z513,Z3866,Z513,Z513⟩,⟨Z1387,Z4157,Z1387,Z1387⟩,(R (R Z2140 u41 41) u58 58),Z2863⟩,⟨⟨(R u7 Z701 7),Z3956,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1543,(R Z2324 u105 105),Z3268⟩,⟨⟨Z937,Z4028,Z937,Z937⟩,Z1695,Z2433,Z3427⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3708,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1172,(R Z4108 u117 117),Z1172,Z1172⟩,(R u70 Z1950 70),(R u49 Z2713 49)⟩,⟨⟨Z575,Z3903,Z575,Z575⟩,Z1418,Z2214,Z2910⟩,⟨⟨Z749,(R Z3974 u60 60),Z749,Z749⟩,Z1566,Z2345,Z3300⟩,⟨⟨Z977,Z4044,Z977,Z977⟩,Z1751,Z2470,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3570,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1035,Z4064,Z1035,Z1035⟩,Z1820,(R u49 Z2511 49)⟩,⟨⟨Z424,Z3758,Z424,Z424⟩,⟨Z1281,Z4128,Z1281,Z1281⟩,(R u71 Z2002 71),(R (R Z2801 u114 114) u117 117)⟩,⟨⟨(R Z628 u69 69),Z3924,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1485,Z2253,Z3172⟩,⟨⟨(R u49 (R u1 Z811 1) 49),Z3999,(R u49 (R u1 Z811 1) 49),(R u49 (R u1 Z811 1) 49)⟩,Z1612,Z2390,Z3331⟩⟩,⟨⟨⟨Z187,Z3615,Z187,Z187⟩,⟨(R u70 Z1097 70),Z4080,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1850,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z484,Z3806,Z484,Z484⟩,⟨(R (R Z1371 u89 89) u123 123),(R Z4144 u60 60),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2045,Z2832⟩,⟨⟨(R u70 Z673 70),Z3944,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1522,Z2271,Z3245⟩,⟨⟨(R Z897 u114 114),Z4016,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1640,Z2418,Z3385⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3656,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u71 Z1142 71),Z4096,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1921 6),Z2683⟩,⟨⟨Z522,Z3875,Z522,Z522⟩,⟨(R Z1400 u60 60),(R Z4161 u117 117),(R Z1400 u60 60),(R Z1400 u60 60)⟩,(R u122 Z2160 122),Z2881⟩,⟨⟨(R u71 Z717 71),Z3960,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1547,(R (R Z2328 u105 105) u125 125),Z3278⟩,⟨⟨Z947,Z4032,Z947,Z947⟩,Z1707,Z2437,Z3436⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3716,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1181,Z4112,Z1181,Z1181⟩,(R u7 Z1962 7),Z2753⟩,⟨⟨Z579,Z3907,Z579,Z579⟩,Z1422,(R (R Z2222 u105 105) u123 123),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z760,Z3979,Z760,Z760⟩,Z1571,Z2353,Z3305⟩,⟨⟨Z983,Z4048,Z983,Z983⟩,Z1772,Z2480,Z3510⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1866941 ok1866941)
