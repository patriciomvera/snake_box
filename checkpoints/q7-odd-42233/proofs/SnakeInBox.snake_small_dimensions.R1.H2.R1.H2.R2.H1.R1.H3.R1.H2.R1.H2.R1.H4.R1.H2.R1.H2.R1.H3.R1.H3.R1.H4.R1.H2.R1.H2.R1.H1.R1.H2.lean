import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s1650216 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3473717) (lf 286739) (lf 286739)) (lf 7315267629) (lf 99135754527527676485877768) (lf 128108608413863)) (node (node (lf 118208171532435) (lf 3514795) (lf 118208171532435) (lf 118208171532435)) (lf 4094058517) (lf 7449862223) (lf 69826572574799)) (node (node (lf 2080595991) (lf 117659019165736) (lf 2080595991) (lf 2080595991)) (lf 4362575931) (lf 122060220711062) (lf 8523800631)) (node (node (lf 127004935774371) (lf 1884262) (lf 127004935774371) (lf 127004935774371)) (lf 141300197744825) (lf 69825498701903) (lf 17249067201))) (node (node (node (lf 630829) (lf 3350935) (lf 630829) (lf 630829)) (lf 3288719403) (lf 8560262142083443769480) (lf 15638257833)) (node (node (lf 6789122479188201341064) (lf 3285391) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 105015777091751) (lf 62127843418185) (lf 140203773485287)) (node (node (lf 1318945) (lf 128655075131446) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 14564384969) (lf 1007707)) (node (lf 57727649128485) (lf 6644392003) (lf 140202833862863) (lf 3416479))) (node (node (node (lf 3422724115) (lf 3457353) (lf 3422724115) (lf 3422724115)) (lf 16040452263) (lf 981897982156300482) (lf 109412288176133265261609034)) (node (node (lf 120409073885339) (lf 3219847) (lf 120409073885339) (lf 120409073885339)) (lf 4362543129) (lf 1080987069898670280) (lf 62129856913489)) (node (node (lf 1008894837821505688) (lf 123158187999296) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 96111964126363120197550110) (lf 122610245001371) (lf 1711434935858593852)) (node (lf 101716705222793) (lf 1630279) (lf 106390194929471084095537184) (lf 3260687))) (node (node (node (lf 10470228117) (lf 3424599) (lf 10470228117) (lf 10470228117)) (lf 106114751766697) (lf 15906480331) (lf 7315742765)) (node (node (lf 6241361941) (lf 100065759117336) (lf 6241361941) (lf 6241361941)) (lf 34638710399027) (lf 1531274456344330260) (lf 9445818464107209818288)) (node (node (lf 3020234789) (lf 1753174) (lf 3020234789) (lf 3020234789)) (lf 140200551833759) (lf 6510321741) (lf 140754602934462)) (node (lf 129204361732267) (lf 127008023044291) (lf 7181492323) (lf 3178785)))) (node (node (node (node (lf 1597587) (lf 3408183) (lf 1597587) (lf 1597587)) (lf 11879686315) (lf 119311039013063) (lf 127558852591782)) (node (node (lf 963857191877664914) (lf 3359079) (lf 963857191877664914) (lf 963857191877664914)) (lf 1387141673934684180) (lf 16040730831) (lf 69826438291503)) (node (node (lf 6375858207) (lf 126455112319016) (lf 6375858207) (lf 6375858207)) (lf 4094124077) (lf 5973401625) (lf 2105577)) (node (node (lf 100617059360931) (lf 128658296356966) (lf 100617059360931) (lf 100617059360931)) (lf 7121298999747529801888) (lf 69825364451407) (lf 17248952545))) (node (node (node (lf 1679533) (lf 3522881) (lf 1679533) (lf 1679533)) (lf 7449468971) (lf 58829040083011) (lf 15638012073)) (node (node (lf 7969822190145161576584) (lf 3408241) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104465954168982) (lf 12396716465226540220488) (lf 140203773485231)) (node (node (lf 53330676293661) (lf 109963645616186) (lf 53330676293661) (lf 53330676293661)) (lf 69823350956091) (lf 123709622395033) (lf 8523833403)) (node (lf 89462576903014139050622984) (lf 111063963566275) (lf 122610245099679) (lf 3547567))) (node (node (node (lf 10134659219) (lf 3260747) (lf 10134659219) (lf 10134659219)) (lf 35737416622121) (lf 5436448843) (lf 109412288167125515646877738)) (node (node (lf 120409073868947) (lf 3441021) (lf 120409073868947) (lf 120409073868947)) (lf 106115288719529) (lf 679955) (lf 111225898279995991998988336)) (node (node (lf 2885984291) (lf 131954281152576) (lf 2885984291) (lf 2885984291)) (lf 140200686117051) (lf 120960977551514) (lf 69826438225983)) (node (lf 8560081976655523119240) (lf 56630687883331) (lf 123710025212065) (lf 3211543))) (node (node (node (lf 47832447000599) (lf 3178841) (lf 47832447000599) (lf 47832447000599)) (lf 864788446912544936) (lf 14832738501) (lf 132507057873101)) (node (node (lf 12684861595) (lf 117657945423896) (lf 12684861595) (lf 12684861595)) (lf 94905178124558541550600218) (lf 103367511432038939215151174) (lf 974947)) (node (node (lf 11275640994) (lf 139652339056726) (lf 11275640994) (lf 11275640994)) (lf 9371810785588751483038) (lf 123709890977997) (lf 8658083953)) (node (lf 102816082649251) (lf 1035945575462789314) (lf 7181459491) (lf 3309861)))) (node (node (node (node (lf 40134926082057) (lf 3522871) (lf 40134926082057) (lf 40134926082057)) (lf 11879686309) (lf 128106595147913) (lf 62129454243913)) (node (node (lf 18143619768341) (lf 3506535) (lf 18143619768341) (lf 18143619768341)) (lf 31339772698647) (lf 14966972615) (lf 140203907735787)) (node (node (lf 14966595743) (lf 102266795671606) (lf 14966595743) (lf 14966595743)) (lf 499757) (lf 6510288969) (lf 1908921)) (node (node (lf 819750800968704162) (lf 139653681234026) (lf 819750800968704162) (lf 819750800968704162)) (lf 9445602264933327044768) (lf 105784551419033653416149022) (lf 1157564758318907584))) (node (node (node (lf 647215) (lf 3227973) (lf 647215) (lf 647215)) (lf 11879702699) (lf 12175328513094859710530) (lf 61030211084363)) (node (node (lf 50031738740763) (lf 3391859) (lf 50031738740763) (lf 50031738740763)) (lf 1515577) (lf 132505178595529) (lf 9372026984762366017710)) (node (node (lf 88521357631641) (lf 1523770) (lf 88521357631641) (lf 88521357631641)) (lf 69823350956063) (lf 1794139) (lf 8658051181)) (node (lf 89464347826477860678565896) (lf 5167947843) (lf 140202699579551) (lf 3195149))) (node (node (node (lf 1220629) (lf 3342673) (lf 1220629) (lf 1220629)) (lf 62126769446957) (lf 6241787981) (lf 130857723322570)) (node (node (lf 2214830107) (lf 3359103) (lf 2214830107) (lf 2214830107)) (lf 12416639145) (lf 6107586627) (lf 141303419363505)) (node (node (lf 3422904355) (lf 123158724870216) (lf 3422904355) (lf 3422904355)) (lf 140200686117039) (lf 6510321755) (lf 115457138711704186097745982)) (node (lf 1400875) (lf 113812943986883) (lf 141302345474209) (lf 3424537))) (node (node (node (lf 10256777031044749778962) (lf 3490139) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1080969475564863656) (lf 1695823) (lf 130307833036972)) (node (node (lf 14832378013) (lf 126454038577176) (lf 14832378013) (lf 14832378013)) (lf 105015911211163) (lf 103367511432038939215052822) (lf 1007699)) (node (node (lf 56627600613411) (lf 128657491050586) (lf 56627600613411) (lf 56627600613411)) (lf 35738356162593) (lf 1826911) (lf 70927023743041)) (node (lf 837765199746654370) (lf 44535120453701) (lf 61029808365607) (lf 3522857)))) (node (node (node (node (lf 13423018121) (lf 3440955) (lf 13423018121) (lf 13423018121)) (lf 15906218149) (lf 128107132035209) (lf 16175145191)) (node (node (lf 84628054252200188107194376) (lf 3457387) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 93696104730989123407855638) (lf 1712209) (lf 132507192058063)) (node (node (lf 12819095703) (lf 119858981978166) (lf 12819095703) (lf 12819095703)) (lf 105565801365676) (lf 12691792317210438467608) (lf 17248755897)) (node (lf 1035927981531652258) (lf 5033730115) (lf 123710025195679) (lf 3219847))) (node (node (node (lf 1695919) (lf 3342663) (lf 1695919) (lf 1695919)) (lf 11745452199) (lf 129207314784459) (lf 61030076801099)) (node (node (lf 10404369013426501156891) (lf 3539315) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 35737953558569) (lf 132506252353737) (lf 9372022478413690945710)) (node (node (lf 123705863938201) (lf 139650460008506) (lf 123705863938201) (lf 123705863938201)) (lf 69823216705583) (lf 104576584825607806998102042) (lf 1711438235333132380)) (node (lf 97318121824393) (lf 112163609419970) (lf 9371950412022486253726) (lf 3326221))) (node (node (node (lf 204821) (lf 3490133) (lf 204821) (lf 204821)) (lf 106114751783085) (lf 100344827939109294114947140) (lf 130857655943338)) (node (node (lf 2214830101) (lf 3473791) (lf 2214830101) (lf 2214830101)) (lf 12953526425) (lf 6241853461) (lf 141303419117745)) (node (node (lf 11476983971) (lf 131954818023496) (lf 11476983971) (lf 11476983971)) (lf 140200551866551) (lf 6241869853) (lf 141304358756543)) (node (lf 58827831894059) (lf 127007486189767) (lf 9445746397716005191840) (lf 3195163))) (node (node (node (lf 100615985504407) (lf 3408225) (lf 100615985504407) (lf 100615985504407)) (lf 417811) (lf 5302214727) (lf 69826572574827)) (node (node (lf 2214846491) (lf 100066832859176) (lf 2214846491) (lf 2214846491)) (lf 103366643761306) (lf 122609976533143) (lf 679987)) (node (node (lf 56628540203047) (lf 126458870415456) (lf 56628540203047) (lf 56628540203047)) (lf 96718788228420168508112928) (lf 53332690034719) (lf 8657838145)) (node (lf 1417261) (lf 48933703852103) (lf 108203214782563847118569510) (lf 3178801))))) (node (node (node (node (node (lf 548883) (lf 3506485) (lf 548883) (lf 548883)) (lf 4094009381) (lf 99135754527527676485861384) (lf 131407143297191)) (node (node (lf 118209782145171) (lf 3162467) (lf 118209782145171) (lf 118209782145171)) (lf 1387141674337452068) (lf 14027448523) (lf 69826572574767)) (node (node (lf 4228112411) (lf 119858042454056) (lf 4228112411) (lf 4228112411)) (lf 4094124077) (lf 1777753) (lf 7986798679)) (node (node (lf 100617059377319) (lf 1917034) (lf 100617059377319) (lf 100617059377319)) (lf 106115691323553) (lf 69825498701855) (lf 141304358904033))) (node (node (node (lf 147339658756124) (lf 3375425) (lf 147339658756124) (lf 147339658756124)) (lf 4228259887) (lf 8560262142083443753096) (lf 128108608430249)) (node (node (lf 7969714099905612644488) (lf 3309935) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015777091735) (lf 62128917192781) (lf 131407411994831)) (node (node (lf 53328528793625) (lf 131953610063926) (lf 53328528793625) (lf 53328528793625)) (lf 35738356244535) (lf 119311441666201) (lf 1007675)) (node (lf 31338833158153) (lf 13356277955) (lf 140202833862815) (lf 3449251))) (node (node (node (lf 1812127763) (lf 3490121) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 1053955576194228418) (lf 109412288176133265261609002)) (node (node (lf 102815008776339) (lf 3375485) (lf 102815008776339) (lf 102815008776339)) (lf 3825541145) (lf 712787) (lf 62129856716849)) (node (node (lf 1008911880453079196) (lf 1572928) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115691405495) (lf 122060556427466) (lf 1711438234393477180)) (node (lf 128104984289417) (lf 47833655337027) (lf 106390194929471084095471648) (lf 3293455))) (node (node (node (lf 1237015) (lf 3473751) (lf 1237015) (lf 1237015)) (lf 132503030833321) (lf 14027432133) (lf 7584194637)) (node (node (lf 85837127663781805736280084) (lf 102264782405656) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 34638710399019) (lf 1531274456746983444) (lf 9445818464106941382832)) (node (node (lf 1315075283132653602) (lf 126458199326806) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 7084410014100092207262) (lf 6510321693) (lf 1153061708313116862)) (node (lf 102815948431523) (lf 127008023109831) (lf 6913024067) (lf 3277089)))) (node (node (node (node (lf 1597603) (lf 3424567) (lf 1597603) (lf 1597603)) (lf 11611234469) (lf 114912455614601) (lf 1071984270166769830)) (node (node (lf 963870386419859607) (lf 3408231) (lf 963870386419859607) (lf 963870386419859607)) (lf 1387141674337337364) (lf 13893198023) (lf 110620845065368920025317422)) (node (node (lf 10805829787) (lf 128654135607336) (lf 10805829787) (lf 10805829787)) (lf 4362575917) (lf 53332287348809) (lf 2105561)) (node (node (lf 127005338427555) (lf 131956831289446) (lf 127005338427555) (lf 127005338427555)) (lf 9445602264933595545776) (lf 69825364451359) (lf 17248952513))) (node (node (node (lf 13691617436) (lf 3547567) (lf 13691617436) (lf 13691617436)) (lf 4228243495) (lf 58829979623499) (lf 1080992019110232232)) (node (node (lf 7969822190145161560200) (lf 3457393) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101167352037526) (lf 12396716473473078771788) (lf 140203773452495)) (node (node (lf 53330676293657) (lf 117660227125306) (lf 53330676293657) (lf 53330676293657)) (lf 35738356211743) (lf 15101272217) (lf 8255266907)) (node (lf 89464347826477860678582308) (lf 1613893) (lf 140202699612367) (lf 3383707))) (node (node (node (lf 10403094675) (lf 3457357) (lf 10403094675) (lf 10403094675)) (lf 62125695688745) (lf 5167996997) (lf 131407546245323)) (node (node (lf 837756402579759250) (lf 3473789) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288719513) (lf 6107619411) (lf 111225898279995991730552880)) (node (node (lf 6644080675) (lf 139650862661696) (lf 6644080675) (lf 6644080675)) (lf 106115691372719) (lf 122060489179290) (lf 115457138711704186634747998)) (node (lf 8560118005452542083208) (lf 56630687948871) (lf 123710025179297) (lf 3227927))) (node (node (node (lf 47832446984211) (lf 3359067) (lf 47832446984211) (lf 47832446984211)) (lf 1080961229026328744) (lf 15906480325) (lf 132507057873069)) (node (node (lf 14832345243) (lf 119856968712216) (lf 14832345243) (lf 14832345243)) (lf 94905178115550791936065562) (lf 103366625961301253300994070) (lf 974931)) (node (node (lf 11544076450) (lf 123159932829786) (lf 11544076450) (lf 11544076450)) (lf 9371810785588483047582) (lf 123709890977949) (lf 8658083937)) (node (lf 129204361715875) (lf 1035945575865450695) (lf 13060772241828601151522) (lf 3227943)))) (node (node (node (node (lf 145140366901257) (lf 3178809) (lf 145140366901257) (lf 145140366901257)) (lf 12685025453) (lf 128107132035269) (lf 62129454243881)) (node (node (lf 84628054252200188107210772) (lf 3539303) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 34638307680279) (lf 16040714439) (lf 132507192090831)) (node (node (lf 10671579287) (lf 105565330604086) (lf 10671579287) (lf 10671579287)) (lf 499741) (lf 6510288921) (lf 1777849)) (node (node (lf 1035923583082487970) (lf 139654083887216) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 9445602263833815416992) (lf 123710025195735) (lf 3162371))) (node (node (node (lf 148439304618014) (lf 3342661) (lf 148439304618014) (lf 148439304618014)) (lf 11879702695) (lf 113813212455107) (lf 61030211084331)) (node (node (lf 50031738707987) (lf 3424627) (lf 50031738707987) (lf 50031738707987)) (lf 4362543159) (lf 132506252353743) (lf 8855513644349823500462)) (node (node (lf 106113677910169) (lf 126456320278586) (lf 106113677910169) (lf 106113677910169)) (lf 34638576148527) (lf 52233044189211) (lf 8657936477)) (node (lf 97318121824421) (lf 5167980613) (lf 8265145767599913156766) (lf 3244301))) (node (node (node (lf 1677893651) (lf 3375445) (lf 1677893651) (lf 1677893651)) (lf 62126769446953) (lf 6241755205) (lf 130857723322538)) (node (node (lf 1946378261) (lf 3383707) (lf 1946378261) (lf 1946378261)) (lf 12416639129) (lf 6107586579) (lf 141303419347153)) (node (node (lf 6644129827) (lf 1638472) (lf 6644129827) (lf 6644129827)) (lf 140200686117023) (lf 53332555816989) (lf 115457101795695841518534718)) (node (lf 32438613270563) (lf 118210990497987) (lf 123709622460577) (lf 3490073))) (node (node (node (lf 87421443301523) (lf 3318163) (lf 87421443301523) (lf 87421443301523)) (lf 450611) (lf 5436465223) (lf 131957301805228)) (node (node (lf 12684861589) (lf 128653061865496) (lf 12684861589) (lf 12684861589)) (lf 104466222637226) (lf 103367511432038389123694614) (lf 1007667)) (node (node (lf 56628003282983) (lf 131956025983066) (lf 56628003282983) (lf 56628003282983)) (lf 96718788228421268288241712) (lf 53332690034775) (lf 70927023611969)) (node (lf 1053937981860438178) (lf 48933166964805) (lf 108203214782563847118798918) (lf 3195179)))) (node (node (node (node (lf 13423149193) (lf 3522875) (lf 13423149193) (lf 13423149193)) (lf 15906349229) (lf 8560262142083443769540) (lf 132506789404873)) (node (node (lf 101715094462601) (lf 3195245) (lf 101715094462601) (lf 101715094462601)) (lf 93696104703966975552176150) (lf 53331750412361) (lf 132507192058031)) (node (node (lf 14966579351) (lf 123157516910646) (lf 14966579351) (lf 14966579351)) (lf 105565801365660) (lf 123709622509769) (lf 140753059381432)) (node (lf 1384489) (lf 6644342851) (lf 123710025162959) (lf 3227907))) (node (node (node (lf 13825851550) (lf 3375433) (lf 13825851550) (lf 13825851550)) (lf 12819226795) (lf 120410416439491) (lf 61030076801067)) (node (node (lf 87421711769747) (lf 3252619) (lf 87421711769747) (lf 87421711769747)) (lf 35737953558553) (lf 1008921229322191048) (lf 1974385)) (node (node (lf 123708011454621) (lf 109964048269376) (lf 123708011454621) (lf 123708011454621)) (lf 69823216705567) (lf 122610379350219) (lf 1711438235333132348)) (node (lf 101716705222821) (lf 13423386818) (lf 1843297) (lf 3162383))) (node (node (node (lf 237589) (lf 3539285) (lf 237589) (lf 237589)) (lf 106114751783081) (lf 14027432139) (lf 1941613)) (node (node (lf 4093911069) (lf 3506559) (lf 4093911069) (lf 4093911069)) (lf 12416524441) (lf 1531274456747098180) (lf 9445818464107210014928)) (node (node (lf 93469629776035) (lf 139651399532616) (lf 93469629776035) (lf 93469629776035)) (lf 140200551866543) (lf 6510321741) (lf 140203773386943)) (node (lf 58827831861283) (lf 127008023060679) (lf 9445746397716005126304) (lf 3244315))) (node (node (node (lf 118208171548823) (lf 3440993) (lf 118208171548823) (lf 118208171548823)) (lf 3959873587) (lf 7449731147) (lf 62129856929871)) (node (node (lf 2214846487) (lf 102265856147496) (lf 2214846487) (lf 2214846487)) (lf 104466155389082) (lf 122060287959238) (lf 13651140118577370775602)) (node (node (lf 10847144912193109418018) (lf 128657893703776) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 106115691421873) (lf 53332690001999) (lf 70926084087873)) (node (lf 3020251173) (lf 48933703852041) (lf 108203214782563297027211302) (lf 3375413))))) (node (node (node (node (node (lf 141841429446674) (lf 3522869) (lf 141841429446674) (lf 141841429446674)) (lf 7315234853) (lf 128106595147973) (lf 130857454854342)) (node (node (lf 118209782210711) (lf 3195235) (lf 118209782210711) (lf 118209782210711)) (lf 1387141674337452052) (lf 14027448519) (lf 69826438324327)) (node (node (lf 6375596059) (lf 123156577386536) (lf 6375596059) (lf 6375596059)) (lf 4094124061) (lf 6510288983) (lf 7986798647)) (node (node (lf 127005338443943) (lf 1966192) (lf 127005338443943) (lf 127005338443943)) (lf 106115557171377) (lf 52232909938767) (lf 141304358904001))) (node (node (node (lf 1417373) (lf 3408193) (lf 1417373) (lf 1417373)) (lf 7449485359) (lf 1663051) (lf 16175145161)) (node (node (lf 7969822190145161576596) (lf 3342703) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015642742935) (lf 62128917192777) (lf 131407411994799)) (node (node (lf 53330676293663) (lf 139650191573046) (lf 53330676293663) (lf 53330676293663)) (lf 35738356244527) (lf 14564384921) (lf 8523833451)) (node (lf 57728185999397) (lf 13624713411) (lf 122610245099727) (lf 3482023))) (node (node (node (lf 5570224147) (lf 3162443) (lf 5570224147) (lf 5570224147)) (lf 8781505959783715651750) (lf 1053962173398212802) (lf 109411845445267746617638954)) (node (node (lf 120407194820755) (lf 3391869) (lf 120407194820755) (lf 120407194820755)) (lf 35737953443865) (lf 745555) (lf 111225898279995991999184976)) (node (node (lf 1335331) (lf 126456722931776) (lf 1335331) (lf 1335331)) (lf 106115691405487) (lf 999920078253801626) (lf 2089087)) (node (lf 6789194545579406164104) (lf 47834058006599) (lf 106390194929471083827036192) (lf 3326223))) (node (node (node (lf 47830433718291) (lf 3490135) (lf 47830433718291) (lf 47830433718291)) (lf 132504104607917) (lf 14832771277) (lf 7584194605)) (node (node (lf 10805813403) (lf 105563317338136) (lf 10805813403) (lf 10805813403)) (lf 94905178124558541550665770) (lf 1761367) (lf 9445818463007429755056)) (node (node (lf 95119098552483) (lf 128657222615126) (lf 95119098552483) (lf 95119098552483)) (lf 9371810785588751548590) (lf 761933) (lf 140203706269886)) (node (lf 129204227498147) (lf 963883583378350274) (lf 6913024035) (lf 3178789)))) (node (node (node (node (lf 13020446866) (lf 3473719) (lf 13020446866) (lf 13020446866)) (lf 12684992683) (lf 128107668906183) (lf 130857387475110)) (node (node (lf 963870386419851410) (lf 3424615) (lf 963870386419851410) (lf 963870386419851410)) (lf 1499191) (lf 14966972619) (lf 110621361574202983892762670)) (node (node (lf 10805829783) (lf 131952670539816) (lf 10805829783) (lf 10805829783)) (lf 532541) (lf 53332287348761) (lf 2105529)) (node (node (lf 127005875298467) (lf 139653412798566) (lf 127005875298467) (lf 127005875298467)) (lf 9445602264933595545760) (lf 69825364418639) (lf 17248821441))) (node (node (node (lf 385055) (lf 3178821) (lf 385055) (lf 385055)) (lf 7449468967) (lf 58829979607107) (lf 1925227)) (node (node (lf 1269787) (lf 3482023) (lf 1269787) (lf 1269787)) (lf 855785096552431766) (lf 132505178595533) (lf 140203773452463)) (node (node (lf 10625612834976808796184) (lf 119859250413626) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 69823350956087) (lf 14564270233) (lf 8255266875)) (node (lf 89464347790445215167578120) (lf 42336097181763) (lf 140202699612319) (lf 3227913))) (node (node (node (lf 10403111059) (lf 3178833) (lf 10403111059) (lf 10403111059)) (lf 62126769446959) (lf 7315497035) (lf 130307900137643)) (node (node (lf 981871590655615122) (lf 3506557) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953526455) (lf 5839151171) (lf 111225898279994892218925104)) (node (node (lf 2886000675) (lf 117661166649416) (lf 2886000675) (lf 2886000675)) (lf 106115691372703) (lf 1810525) (lf 115457138711704186634747966)) (node (lf 8560118009301034123400) (lf 12027736546106405347394) (lf 123710025113761) (lf 3277079))) (node (node (node (lf 47832447049751) (lf 3391835) (lf 47832447049751) (lf 47832447049751)) (lf 1080969475564880044) (lf 15906611405) (lf 131957302051020)) (node (node (lf 10805813397) (lf 123155503644696) (lf 10805813397) (lf 10805813397)) (lf 105016045559963) (lf 103367511432038939215151126) (lf 974899)) (node (node (lf 11544101029) (lf 1785946) (lf 11544101029) (lf 11544101029)) (lf 9371806279240076607646) (lf 121510666272924) (lf 8658083905)) (node (lf 129205167055019) (lf 1035945575865442498) (lf 1892455) (lf 3424553)))) (node (node (node (node (lf 110512261243017) (lf 3359035) (lf 110512261243017) (lf 110512261243017)) (lf 15906250925) (lf 128107668906181) (lf 57731273269289)) (node (node (lf 84628054252196339615170568) (lf 3359083) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 93694038668630720082395158) (lf 16040845519) (lf 132507192090799)) (node (node (lf 12819095707) (lf 109963377180726) (lf 12819095707) (lf 12819095707)) (lf 106115557187757) (lf 5973286937) (lf 17248887001)) (node (lf 1035927981128999074) (lf 1597507) (lf 123710025195727) (lf 3187075))) (node (node (node (lf 1433759) (lf 3162439) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 120410416455883) (lf 59930565173323)) (node (node (lf 10404224882845128286226) (lf 3473779) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3825655849) (lf 123709085556937) (lf 9372026984762365821102)) (node (node (lf 123705863954585) (lf 128655343566906) (lf 123705863954585) (lf 123705863954585)) (lf 34638576148511) (lf 104576584825608357357961290) (lf 8657936445)) (node (lf 101716168335525) (lf 1459208065542299714) (lf 9371954918371161129118) (lf 3260685))) (node (node (node (lf 172051) (lf 3391829) (lf 172051) (lf 172051)) (lf 11215908654132681343016) (lf 7315497029) (lf 1071986469458493610)) (node (node (lf 4093878299) (lf 3408255) (lf 4093878299) (lf 4093878299)) (lf 106115288604825) (lf 5973368853) (lf 141303419314385)) (node (node (lf 11208532131) (lf 126457259802696) (lf 11208532131) (lf 11208532131)) (lf 105015911309487) (lf 761947) (lf 141304358887647)) (node (lf 58827831877675) (lf 127007083520195) (lf 9445746397716005191888) (lf 3522841))) (node (node (node (lf 100615582834835) (lf 3342687) (lf 100615582834835) (lf 100615582834835)) (lf 483379) (lf 6376005711) (lf 1957999)) (node (node (lf 14832345237) (lf 131951596797976) (lf 14832345237) (lf 14832345237)) (lf 104466222637210) (lf 122610110881991) (lf 811091)) (node (node (lf 56628540153895) (lf 139652607492186) (lf 56628540153895) (lf 56628540153895)) (lf 96718788228421268288241696) (lf 53332690034767) (lf 8657969249)) (node (lf 1053944579064430763) (lf 57729259987013) (lf 108203214782563847118798886) (lf 3260715)))) (node (node (node (node (lf 368669) (lf 3162431) (lf 368669) (lf 368669)) (lf 8707709976289488486564) (lf 8560226109437932765320) (lf 132506789404841)) (node (node (lf 101715094446217) (lf 3309933) (lf 101715094446217) (lf 101715094446217)) (lf 93696104730989123407757334) (lf 62128917192783) (lf 140203907735759)) (node (node (lf 14966841503) (lf 1490998) (lf 14966841503) (lf 14966841503)) (lf 103916332482716) (lf 15101272279) (lf 1040507)) (node (lf 26940786663461) (lf 5033746499) (lf 140202833862871) (lf 3326211))) (node (node (node (lf 1543675923) (lf 3408201) (lf 1543675923) (lf 1543675923)) (lf 16040452267) (lf 129207314800843) (lf 61030076604459)) (node (node (lf 120407194837147) (lf 3449251) (lf 120407194837147) (lf 120407194837147)) (lf 31339772715033) (lf 1080978823360118984) (lf 62129856946281)) (node (node (lf 123708011454617) (lf 117660629778496) (lf 123708011454617) (lf 123708011454617)) (lf 69823216672815) (lf 122610379350171) (lf 1711438235333001276)) (node (lf 101716168319113) (lf 13691822274) (lf 53332690018385) (lf 3211535))) (node (node (node (lf 86321931657363) (lf 3359063) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849705) (lf 13758980293) (lf 7584194667)) (node (node (lf 6241394717) (lf 3539327) (lf 6241394717) (lf 6241394717)) (lf 864792845495894168) (lf 1531274456747098132) (lf 9445818464107210014896)) (node (node (lf 1351717) (lf 119861129461846) (lf 1351717) (lf 1351717)) (lf 140200551866527) (lf 794717) (lf 140754603065566)) (node (lf 10994736874783114616866) (lf 118211393151171) (lf 9445746397715736690848) (lf 3277083))) (node (node (node (lf 118209782161559) (lf 3473761) (lf 118209782161559) (lf 118209782161559)) (lf 3691405347) (lf 6375989319) (lf 62129856929839)) (node (node (lf 4228128799) (lf 105564391079976) (lf 4228128799) (lf 4228128799)) (lf 1548349) (lf 122060287959190) (lf 8523800679)) (node (node (lf 96218610196643) (lf 131956428636256) (lf 96218610196643) (lf 96218610196643)) (lf 106115691389105) (lf 69825498701911) (lf 17249067249)) (node (lf 7315234859) (lf 99135754527527676485877828) (lf 131407277777095) (lf 3391797))))) (node (node (node (node (node (lf 1335443) (lf 3359031) (lf 1335443) (lf 1335443)) (lf 7315365933) (lf 110514274869385) (lf 130857454854310)) (node (node (lf 819742003801809042) (lf 3228003) (lf 819742003801809042) (lf 819742003801809042)) (lf 1387139474911428628) (lf 14966989007) (lf 69826438291535)) (node (node (lf 6375596055) (lf 1376296) (lf 6375596055) (lf 6375596055)) (lf 499771) (lf 5973401673) (lf 7986667575)) (node (node (lf 127005875314855) (lf 2080894) (lf 127005875314855) (lf 127005875314855)) (lf 141300197728433) (lf 69825364451415) (lf 141304358772929))) (node (node (node (lf 1679517) (lf 3440961) (lf 1679517) (lf 1679517)) (lf 3154468903) (lf 50032947060803) (lf 16175145129)) (node (node (lf 7969822186296669536392) (lf 3375473) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104465954168998) (lf 12396644407632502292552) (lf 140203773485263)) (node (node (lf 53328528777241) (lf 105565599039546) (lf 53328528777241) (lf 53328528777241)) (lf 35738356244511) (lf 15101272265) (lf 8523833435)) (node (lf 57728186064937) (lf 13624729795) (lf 140202699612375) (lf 3514795))) (node (node (node (lf 82814444134824463330082835) (lf 3195211) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1450033) (lf 1679437) (lf 109412288176133265261412394)) (node (node (lf 120409073901723) (lf 3416479) (lf 120409073901723) (lf 120409073901723)) (lf 11511056563710617518104) (lf 680003) (lf 111225898279995991999184944)) (node (node (lf 2617548835) (lf 128655746220096) (lf 2617548835) (lf 2617548835)) (lf 106115691405471) (lf 122060556427418) (lf 70927023595583)) (node (lf 8560118009301034123428) (lf 56630687899719) (lf 106390194929469984315408416) (lf 3522835))) (node (node (node (lf 47830836387863) (lf 3539287) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607913) (lf 15906513101) (lf 13429734148749316948012)) (node (node (lf 10537361557) (lf 109961363914776) (lf 10537361557) (lf 10537361557)) (lf 94905178124558541550665754) (lf 52232641470487) (lf 1007735)) (node (node (lf 94569275629730) (lf 131955757547606) (lf 94569275629730) (lf 94569275629730)) (lf 9371810785588751548574) (lf 761885) (lf 2105473)) (node (lf 129205167038635) (lf 1035941177416278210) (lf 7181459523) (lf 3227941)))) (node (node (node (node (lf 1122313) (lf 3506487) (lf 1122313) (lf 1122313)) (lf 15906218155) (lf 119310502125705) (lf 1908841)) (node (node (lf 1253401) (lf 3457383) (lf 1253401) (lf 1253401)) (lf 34638441930791) (lf 16040714443) (lf 132507192090855)) (node (node (lf 12819112095) (lf 139649252048936) (lf 12819112095) (lf 12819112095)) (lf 4362575917) (lf 48934106505241) (lf 1908953)) (node (node (lf 127005875364007) (lf 131957099724906) (lf 127005875364007) (lf 127005875364007)) (lf 9445602264933595480224) (lf 69825364418591) (lf 141303419248833))) (node (node (node (lf 647199) (lf 3195205) (lf 647199) (lf 647199)) (lf 7449600047) (lf 12175256455500821782594) (lf 61030211084387)) (node (node (lf 50031738724379) (lf 3359091) (lf 50031738724379) (lf 50031738724379)) (lf 104465886920854) (lf 123709085573321) (lf 9372026984762366017742)) (node (node (lf 10625756967207516225564) (lf 123157785346106) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 69823350956079) (lf 1008925627905540248) (lf 8255135803)) (node (lf 89464347826477860678582280) (lf 4899512387) (lf 140202699579599) (lf 3178765))) (node (node (node (lf 84672462880915) (lf 3211601) (lf 84672462880915) (lf 84672462880915)) (lf 62125695672361) (lf 5436448837) (lf 131407411765419)) (node (node (lf 1286173) (lf 3539325) (lf 1286173) (lf 1286173)) (lf 101717107875993) (lf 5839151123) (lf 141303419363561)) (node (node (lf 3422871587) (lf 119860189937736) (lf 3422871587) (lf 3422871587)) (lf 140200686117047) (lf 6510321755) (lf 115457138711704186634616894)) (node (lf 8560118009301034107016) (lf 12027736550504854511682) (lf 123709890961617) (lf 3408153))) (node (node (node (lf 10256632915856673923090) (lf 3440987) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1080969475564880040) (lf 8707854109071898132676) (lf 131957302050988)) (node (node (lf 12684894365) (lf 1245208) (lf 12684894365) (lf 12684894365)) (lf 103916399583387) (lf 103367511405016791359471638) (lf 1007715)) (node (node (lf 1368103) (lf 126458467762266) (lf 1368103) (lf 1368103)) (lf 1581121) (lf 123160135041180) (lf 70927023743073)) (node (lf 129205167022243) (lf 1646665) (lf 61029808365639) (lf 3457321)))) (node (node (node (node (lf 11275534473) (lf 3391803) (lf 11275534473) (lf 11275534473)) (lf 12684992677) (lf 128106595131529) (lf 62129453998121)) (node (node (lf 84628054252200188107210760) (lf 3391851) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 93696104730989123407855654) (lf 8781650092566125297862) (lf 140203907735783)) (node (node (lf 14966579355) (lf 117659958689846) (lf 14966579355) (lf 14966579355)) (lf 106115557187741) (lf 53332287234073) (lf 17248886969)) (node (lf 1035927981531660455) (lf 4765294659) (lf 140202833862875) (lf 3195139))) (node (node (node (lf 1695903) (lf 3227975) (lf 1695903) (lf 1695903)) (lf 16040468655) (lf 120410282221763) (lf 59930565173291)) (node (node (lf 10404368998033204142098) (lf 3506547) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825655833) (lf 132506252353741) (lf 9372026984762097385646)) (node (node (lf 123708011454623) (lf 131953878499386) (lf 123708011454623) (lf 123708011454623)) (lf 69823216705591) (lf 104576584825608357357961242) (lf 8657805373)) (node (lf 101716705222823) (lf 112713432342723) (lf 9371954918370892693662) (lf 3293453))) (node (node (node (lf 1946361877) (lf 3424597) (lf 1946361877) (lf 1946361877)) (lf 11216124835161333678124) (lf 7315628109) (lf 129758144315562)) (node (node (lf 6241361947) (lf 3441023) (lf 6241361947) (lf 6241361947)) (lf 12953526441) (lf 6241804309) (lf 132506789224625)) (node (node (lf 11476967587) (lf 128656283091016) (lf 11476967587) (lf 11476967587)) (lf 105015911309471) (lf 6241869901) (lf 141304358887615)) (node (lf 32438747488291) (lf 118211393167559) (lf 8302034753247350751392) (lf 3162395))) (node (node (node (lf 118207768879251) (lf 3375457) (lf 118207768879251) (lf 118207768879251)) (lf 417827) (lf 7449747535) (lf 62129856929895)) (node (node (lf 14832607389) (lf 139648178307096) (lf 14832607389) (lf 14832607389)) (lf 855787295844155546) (lf 119311441649815) (lf 811059)) (node (node (lf 56628540137507) (lf 1835104) (lf 56628540137507) (lf 56628540137507)) (lf 96718788228421268288176160) (lf 69825498701915) (lf 8657969217)) (node (lf 1053944579064422562) (lf 40136939708425) (lf 108203214755541699262988326) (lf 3309867)))) (node (node (node (node (lf 630813) (lf 3277119) (lf 630813) (lf 630813)) (lf 1433647) (lf 8560262138234951729288) (lf 15638257865)) (node (node (lf 101715631349897) (lf 3342701) (lf 101715631349897) (lf 101715631349897)) (lf 93696104730988573316399126) (lf 53331750395977) (lf 140203907735727)) (node (node (lf 8191210140627843104918) (lf 126456051843126) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105565801250972) (lf 123709622509721) (lf 1007723)) (node (lf 31339370061861) (lf 6644359235) (lf 123710025162911) (lf 3350935))) (node (node (node (lf 1812111379) (lf 3424585) (lf 1812111379) (lf 1812111379)) (lf 12819226791) (lf 129207314768067) (lf 58830516477995)) (node (node (lf 120407060603027) (lf 3187075) (lf 120407060603027) (lf 120407060603027)) (lf 4362543145) (lf 1080987069898670284) (lf 62129856946225)) (node (node (lf 864779649745649816) (lf 119859653066816) (lf 864779649745649816) (lf 864779649745649816)) (lf 69823216672799) (lf 121510733373595) (lf 14020102023849020457020)) (node (lf 128105521160357) (lf 13691846853) (lf 106390194929471084095537232) (lf 3244303))) (node (node (node (lf 10470203538) (lf 3408215) (lf 10470203538) (lf 10470203538)) (lf 132504104607919) (lf 14832738507) (lf 7315742797)) (node (node (lf 4093878293) (lf 92369177608216) (lf 4093878293) (lf 4093878293)) (lf 1531963) (lf 1531272257321074708) (lf 8892402629997261095088)) (node (node (lf 2751766563) (lf 123159664394326) (lf 2751766563) (lf 2751766563)) (lf 140200551833775) (lf 6510321693) (lf 140754603065534)) (node (lf 102816082665643) (lf 127007486173379) (lf 9445746396616225063072) (lf 3490077))) (node (node (node (lf 100615985488019) (lf 3490145) (lf 100615985488019) (lf 100615985488019)) (lf 3691405331) (lf 7449731143) (lf 69826572574823)) (node (node (lf 6375612447) (lf 109962437656616) (lf 6375612447) (lf 6375612447)) (lf 4362575931) (lf 118761685827734) (lf 8523800663)) (node (node (lf 100616656707747) (lf 139653010145376) (lf 100616656707747) (lf 100616656707747)) (lf 106115691389089) (lf 53332690001951) (lf 17249067233)) (node (lf 3288703013) (lf 99135754527523827993837576) (lf 131407277777063) (lf 3424565))))))
set_option maxRecDepth 524288 in
private def p1650216 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x184432e86c49693141455c4b47869a01e41544b4588ce12ea5a1c77916112d0615c827b06460a5a458c8b10df52cfe38289f112392cf6512860a96771a7c1ad875e967316c401d4b3786a600ea59ac27504e62442599c35100752cbe01d89cf165d2cc601d8361165f16c43b04b2d823214023ddc8bf0f752cae1d28442957f1bec55f84e8965300cc03787c111421f32593c27505052c3e3818b0e964b09cc4e24aa58e3a2a92591c71d0e712c8639c8b1f946e136a42bc8bd10ad2c763bf8b1b8d421d723e8c8bd0fa12c5e58b88d8963309cc58482b3163120fe45e883e963323244058298902320ac4084b17911e17ca414c009009a20a258ac7250e992c4e00483e1010e1402588c2d507112c3e27485f3161b223c4314acd8a162b32585cac70e952c26186873c960f23643658a03915a22aa42cc85914060a12582c3290e992c0e33f83c71603291c3a54aff80d20aec42e832d15fb2b0c14c49cd8532273414b47bf8f7e00ca43fc88110fd2bee38f865d0e712be600480c910512bde4ed864295eb04ac42e8af390ee1702578c2fd0e792bbe39183070e791fbe39187ee90ef290443b4aed82b207ca575c8cf100a0a0a574c6c511a32344453c8d3114d2b9e35b865095cb293c39e4ae3949e1d2a570c5c10e7a2b7e462887895bb19dc2f085f295b709cc1414ad98cea1d7a55ac72515692b5e33a874a906f20dc0194ad582561702569c059050d2b460ba85f4959f1444566c4a50b7d1e860ba86fb0bea1e844584acb852e2b2646b880b917a202a563c8d7111b22f44464ac580fa0b2c0544ac390ca22044074ac180c2013a55fc85f118e22c2521ca4315612176383806909d91eae429870700d21eac42e84ec956f2adc1424abd84a61b1a55dc7750e712ae626184da956f29043fd4ab58cf21d2a525c77314952ace16882aa9563130c26e4aaf831a1832556c18d0c112aae22185429053110c2a547a98f5220a2554c4430a912a9e34285f2954b15f43a54aa38986157426e8a370e812a8625287750d992a7e25286c4953b1dec25286cc95370f1c2fb4a998d0a17d254bc32305310fde27783f701291e5e46087968f631ec40194a9580ae0a1250bc059142d2a4e17f83748f5f1ebc0114a918ae2176a547c4c3151b016426e49b386420bca3cac79513652a2e1e384e891470164142468b80661a2c3e1887311452a260ea81db0a6e14d405780b3085a10ac4d747518ee20ca43a84845917e211218dc3a508ba0ef218cc31b004a0c62543c71d0e7a230c3d588d113512a160c381cc95071a6c540c18b0c0d29fe16482a694fb1d743b0835313d1295e1f18a5694f7021401d4a798c0a182434d819094ef25dc53ac51d12c129ce53989510a3a2532539c5210a4e257a538c469077929be4c289530c2e241a536c69b0dc529ae1618011013129a60868119071d299e24784830dc5299609e80a894c714a42ee4a6187b2181252fc6ab0075277e34d89de94bb1c9c5244a5b8dca08dc36d4a5982fe0aaa420c8ad1081295e34c860494ab0cb43a64a5382de0aaa528c739149f27f44614a4d8d22275a525c57d14931c04196874e948f27d42744a45917a2182521c9c309d12906469885c903f00cc1a087c11142207a510c3c70be51f1623a8a208f3f00cc3cf87c4947f0c1c173483b9112234c41d485590aa231c43c4a3d8dfa1a1c3a54a3b81920bea3f8c7a90fe11fb645e87ec94731cf43d1c7a30ffd28de3d18856946b0d0c1544a33830e181a518c35905e928be2be86ff0e9d28b62d78a2b8d561d72514c3db0c09289e4fe8876944b08fc01d49bd937a2342511c7fd1049288623b874a8ffb231c3fe4a1f8b2613f23e9c8810fa5287634285fa900f201c46988228faf22fc3eb44818e9e12043a647d991821f6250dc4e908fe1d2a50cc2670721285e26184de8fdf0c0439e47a58f4a1fba50ac6fb0ff6234c4574a138b4a10f42a54a118d2e1d7a462c8c7118926ae4d587fa8f431e844454a0f8ae213f2506c5a90a01282e21f854a900b1ea44024a0985ae099c0e647a78f4e2162503c287140b2164501c8811005280641e89ff918e21524fec8d311a127ee2d3850093f3154439e47eb91761faa4fbc2e5102b1eac40a48438f4e210a4fac861117a235a4f9c3db0c1120de3df88bb106d161638184cb0b0a0f2c27449f186c20d7c01d49ef8fba1fd645087f493db09d4183828293d7234c444442f8732112c21783b5108a22fc41649e9892627624f3c6ad13cb124c01d49e383de19624f0c1810c4218224efc69900752776347865893b7230c44ac8d311292766121803a93af1df43ae49d5861a1db439d49d388c215224e8c0c70075273e1ae835b00752736036806b13952036406888f915a223a4e5c17702f2267e4cf800493930d742d88764938f03242a349c580d20a624e1c9bd10b927061e38950937f16ac01d49bd8f56214a4ddc6530cb2086c230802a937308fc0ad49b7887200aa3dec6a700751ec63de879980461e643d849b58cee17d24d9c793000926c621f8656935f00140118793117e1eba4d6c005109a22fc3c949ab91a6201a4d4c701066e1d324d3c30d0e7526961ed84fa93471c0c2f949a188760ea24cfc0330f2e23043de499d8f7a00ca3d1c7a31191266e1d2865093330f042fb499780fa13fa4cac1870c11) (ReplayFast.packedGroup 6 0x250a628c30302c22c9a0d0c6c503421b22627c5210845313626385e70fbd288e02c8bb514460a120f2c1e50ca5312e26184ec98930bfc0928374988f09d4182805b050931163f3816298871f643f981dd05d6310601f80b6880700442014c3f825a170a61ec48d0fc930ee61a82e6987317944cf4c378d1e181261ac81b11b9156e2af855b0f3130ce1cd83b4940f01645038a8c9863131c2648794985f2b3c47a4c2d894a145c2df4a8d8a262a32615c57712d930a625286790d89309e2488b470b690fce1f983f10b7d309603e84fc89a313444364c23825a171a610c17302e2267a24fc49f0b7d307e1298372983b01f415441b1836206bc0a3817a89a705d454c40b189a61344058899e98370b4c4794c19931e12944ab4c17886221143d74bfd8a0a130c46b88db10ae29145fe87de982b14142838950982727d43a54c118f522372607c3c7161d303612982bf06e5302e46a874a9813124c1f24c07890a12ea602c33b06721ec2601c0630551300605989ae879b0ce43a5847f106e0f325ffc97712c215cc4b64bfd90fe13a441a85be97f725dc44dc50512c120ce129889a800b0ed40028832906b0e7c23984dd09b601541f8844f10692a2613a886c912b20ac44a8a890c852fa65f480b497f31e6c3ed4bf7930e2fd637f8960906b0ed441688350f2a17941e64b2986722ca23e5c7cb0f7d2fce43688d497e304b45f7c79d0fc52126096843110921f8a41cc479079a001441c4bed92ca1a844b14beb8fc204b25f4c7d913392f9e423843097cb1ca4393892c97c71ca45ab4be197c22f8c4b5858712bd2f8e2bb857d12b92f864bf89690ae625d25dcc27b052d2d5e5ab8bb897bf16bc59c4bdd890e12442104bdb86460c041b94bd983de19ba5ebc4a3093a1ec25eac11701992f4e11e824102b52f460c5860c979f2e843284bcd8072123432c88ad03e12f2e30d860497931c8c38f89348117046c0454a998bc21bf454c4bc792f615444b84bc5810e13fa5e1cbb916ae2edc37e891e97830ca419b891296af1d3c5db8b56977f2edc4918ab512412ef633b86409777045c0654bb9924e292448848d391a626125dbc701066e1d3a5ccc0350b6d2a96391871d12712a8e08d8088943b2b0c14d48d38cba260a463c977118315444b648bf91d601a448c48bd81060aa245dc7210e4624b245cc26b042a22de1048652916b009c06548b38ca222b4339416782ae059a458c91d05a623ba457c43f075122b6328820f0cb1226e382889a914304ac162837882cf082c0b3489b84f60c8c15c8175052e221e4038372910b141455148838ed62a92439c6fd143920861188bb680472084011400590420012019c87300651ed645087b48f3b22843ce4849914221223dcc8bb0f711e6e45d879a8fcf22ec3f347cb91761f2a3d6c8bb0f5917ae46085ea9103230444d48479182211a3f9c8c10fe51f0645f87c0903b22fc40e47df917a1f7a436c8c7116121ae463886c902f231c40b47c791a61f1a415c8d310d5011e4158046903720ac40d47d590561f52071c88101c521c6440887090cb22044324459915a116237dc8b90df5212e45b86fa8fbf22cc37d47c7915e1bea3e1c8b50df517ae44285ea8f83220c2f547b9910e17aa22cc84b08b1038e3ef80e2808f1f1c02340338f8600ca3dac7c10065008e3dc80228f671ecc011479d8f6a008a002c79d00091e6e3cd8004939b1c144e64a898e5a2a22455c6ff11552bfe3838afe962f1bb458b4b7f8e022e625a7c701169d2d2e3ba8b4a969b1c1c5a64aa58dfe2a923a8c7290ea128762f08a1c96f70b6c5bd4b4785962d1a4d4c7291351275638e89d49657082c5bf47e588ba2caa3c9c5e30bca00140b18793117e1f925dbc20904d92ed609582c106e92ece07b856f176300a418f4baf802a02a25d6c495090e1b8a5d5c6dd09121b92513c43d0d4619422e2ca270b8922664568898975300540554ba793fa2ad23ffc8bd0ffd225e4638896974b03941c64ba3822e0bd25d0c6690cd600aa3ddc7bb00652e7e2ce8760973b158c189873c973708bc116829697330cfc5cbc5830e9d015e02b831305092e5607082848f6f008c43987b68187030c0064b938e3e2e4632e873a8ba7174c3724ae98dba119c37148ab8ed212945748aa490fb22ac456887c971f04441c84b8d918a217a5c5c0f100552e265278afa95830c5c5604b878e3a1cea3cbc797000920c645d8830970b07b41794b8380a20a12417c8c1105d218645e886109d92e0602580e700bd2dfe0ab816a96fb056417948d191a21b1a5bdc0150a5a02a25bcc7210aa21ce25bbc1cd02aa05ac10b820b05e52dd638281770bca17d25b9c6290a421c6a5b8c6850e952dbe0f782f296db125401d4b6b87a613fa5b4c2fd07152d9e08580e50281229e09b80c7023d2226453888896cb0e441c580ef02812d8e08d803a96c31b1c39d8b5f918a22a2337c2fb05e603a44dd466d8cda00a43374835917e20d25aec187054d29fe0c38a7e96b709ec19b82e696b326a43a68b578652244a5aacb550e021c1c4b44b55922e1bfc4924b53931a1bfc4b14afd831a0aba1b3cafd16990d961b3803506c92d46464887b0ac61cf406d85c0969f0cfc2c7874e969b01a428784ee962f1bcc37b8b170e9906fe1f2848509261b7a0dec1bf037a108a5a5c4a50cee)) (q (ReplayFast.packedGroup 6 0x21443d687eb0b8602dc00984a905d619fc12786c103a605ec0d648138d021a1c49188f512b2259c631898a83473314466887f0e52230c4fe874b04ea0c1c46487ff107e215c2ae8cdf003e016c14481a50346057c409882f19b62122417c857105e31cc3ef8c3309c1204e394851110261374639884899bf1ca43a5832906720cec2ad4cdd992e17022adccdb0ab6261264accc50e52230c4fe874b04ea0c1c46487ff1056205419c833b13da0a14628815f19ba154464a4cdd860e09d43ff828500b61ca43a58275060e0ce419d805519b621246218c4d0f2d336e340898499b30c1c13a82c3198a335e46487ff114533162ae8aee992327b46488cc499ab13342744001800200fc64681dc99a7067c3654cd1849e1994363405380a6057c21443cd8e521d3c19d8bb7079a2ca42794ccf8cca3012666caef15be16fa665c55115dd33263948bb71239331e3db87f681a3007413a80d901a20a24662c2eb02be0772661cacd12a533064c2867f130132961608ca4997f130c2744c3f8c3e28a22adc99d0f6a156c3f18c3e997b14844d24cbb8652303617f8c0c996f0ca43a74c8d84ea0c0c6464cb3874610141dc4bef9966150a2a9c553196d128e2e085bf01f604b42518bee99730ca45dac2ff176932de0578536996b10fc0064cb3822e152261fcbd7187d32c60318094995f06241534cad902e20925cac275060a2e52655c4570f3132a64ce8ca78fe6077254ac275060a2a52652c2751445328e0e8865298472f5c6114ca186121cec0fe82e490930cec19c899c90271f1423f840088ef116c25d4449860204ac1ba40cf819e261a213c0910b810b1e2138534819f11dc16f8aa50892033c48289030aa2326c577833b066e0ce419488c91186215c41589fd0aee1d2c2628a8d0a6a11ec3dd8813058d033e224847705be2a9415a82c3019e328c4b5891b11da32843a785551091328e16f8aa5193624644758ca11933157464c4849949e2bba067c97708920b0c15f82b5056211dc19c833b06420b7c552855d15de232446188cd105627f443f80cf0aee1d2c2bb885706760c8413a84c50fbe14d429b847b0c720e8405788490a0a25844778c1d1239212626d85c10b7e113c42440cf923224fc4758ca1019e141460e895c994315c46408be0889311dc13a830705be2a942248905120615442bb8c9b15de0cec19c88c911861ffc41589fd164e0a143a58c95898a01543ef853502963252224c97708ee0b7c5528448993f31742e08beb8f7603645f54c9d91de24744b0895318c62602224c275060e112464d855d15de230c40a89fd05ca1d343a784810452160c4fb4c9b8aa215dc64ccaef182f293c3a7444986520ce419d8275060e157457788c9118623343ff882b13fa21fc6238c51050a01644b68577098a1d2c29a87df08f618e41d08c170892170c64bc12d0f761f8264ac47b0742267a080c101008602da649c1090af62672648c1030fe9311662287b280af2e743d180568ac3233443f85c0893f158424f4c8f807a133c2764c8d82c20a22214c339067609d418385810e921efc4ce879b0f32310c214865f0bce190231bc63703b9322e3db889d0ccd32265938c51190b057c4d747f584ea3144142879d007e1f7405b4477930e0b7c55284770fea25da63dc2751192230c3ff87df102a0b9c17281530c76077400e8161016e01541444c4184ea0c1c4fb848111ae23543ff88c5102e311c6288aef05ce159462087d70f5d27de13a83070f6a1eec3ee8c7b15de1cec2b285670f5e31440fe89f70ff531ee13a88c911861ffc40a8c4105cd1fd62988275060e157457788c911861ffc40a89fd05ce0b943a6874f145e08a42b885830b02321428185110a261fd448088ff0f6a1f7427d8c4107b60ac4484871b0cfe189448647f5919214c418387f5056a0afc4778c7b1226321e640893c8feb08a43ff8275164e31441428c4102be13543ee87df0fea18ec0ee4c858aba2bbc46189fd0e9e16042c1874d060e09d440a82e504520b9c46487ff10ae14c463e87b5133a1f7405b805b051213740a48c729907016c1444c818a4a3092620c275188e31041424c7f851213740af8c7298fb132402a84dc88ef0b7c552847712ed31b644787c29437163450d4a478b1a291c51e4477920e0ca44a18c6d05860cdc23b850511de31ee2818c5488ef31b416182b10aba2bbc47788c3119a21fc4648a4510ae0cdc13a84770afa130c2df84e9106a1f1a23bcc550e1e11da636c55d15de233443f88c313fa23243ff885706520ce419b833b04ea0c1c5938c4718a20a140af805500b231ec281850511de250c62acc5512c231b448e44778e3614944b040cf8b821d2c2df812108ee0e341c887bb04261f8418e80cf025931ee1d88c5d8b0231721d8c7bb133a1ebc1d8879698f315f46254c7792f21a144bd4c7592fa19e44bd4c73898e13243cb4c7182b207c2594c33b1651283e40488d505321d3c0318a0e98df0b642928c6d968e01f427e82a90b4a31ae1a5803a94470bfc5114c69898625a2633c94b06462492632c8591561318e03e852307b613fa630c3e30075317e4c089f312a52e6e05685468763131c1d884da8f970a645cd87cb00e131763e285be98b719fc4a249ef816e27bc0ee4c59930a19e44c14c57928e19e44a44c5585b20b344704c538652) (ReplayFast.packedGroup 6 0x15342aa858d18a61e342ec8137027624744b68961059a151c45e80ca83571534629878d1921053602a8c8881631ca440c88d70c650006183872904ea0004281852b0a3a149c058814d0e9e235c46a87ff148a231440b8aef0e760c2417282e70cc6197406b879d0fba06ac16188e90aaa1e8a0a6c14d058623a427988e6829b09d4183814d1192230c3ff89fd003a136447441b18faa219a058c3070e5209d447a896712b20b0c00e805909860a1c00888010ff6200c3e388c911ae1e9452087a70e9e2edc3a584e909be0cec19c83290bde11fc1fa81b080030c1c39482750b762614058874f11ae235442b87ff111a231440b8aef0e760c2417282e70cc6197406b879d0f6e1e643d787dd0fee213c2aa800103a60774618802d0d06089c3ef80b7000601543e086130bf21eb425383f107f2137a0e9c7ff02be054c14484d70fbd00060178031000202da0d5c30713da057c06b87b70fee077401685550fe902c64c281ab0e52230c4fe874b0d022ad40588555098a230c39482750f8e20ac29a83a1084a27f43a5867506720cec4ce88470862111c4598982816306ac46189fd11921ffc05882c305620cdc5f3894311de25b409e839f18a906ae577855517ce0cdc39483070e761974331830915de02c41618339067609d42b38ca704521e743db86810fba1f343fb874b11ae235446c8a45102e280c4a1896d11de31542618473079902c619c833b060e1ca413a814d1192230c3ff8815105627f44f6828518a21d2c55a815f0d0226743f981dd05d6034c01f879918861e5c2ab80b1058d053639483070e7619743318aef06120ce40a68c050d021d2c46b88d50ffe205c2aa8428829b0ce419d872904ea2e5406b88010ff61e9440a89fd05d61d2c34086bf0d7a32a40af814d035504060e984c3060e1ca413a8aef0e760c242b385650cba1e743d987990fba267463988d711aa29143ef881705ca0b9c0eb80b70202000c27783c70f712ca602d8c048ab3162c2c483070e5209d457783090a66155c2ac82e70f32206c4ce88dd18e527de183872904ea31043fa8c3b18e52186183872904ea20544fe82e718e6120408289f6834b301418281a519a51b2619c833b0f7621344248275180a129c02d850718fd007e3ec8275003e113c2708055188602dc0a982ea834f1b140d386c88c670b94319874c8f47040462544f38986136446b88d5148a231427483c5199d136611484c3066e1ca43a58ab50cfe1a046468ccf00aa23245948860879b0f3414444738986015426c87a2879b09d40d2815f033e077436582eb08e60404279439f89861ca413a874b156a19fc3408c8d00a201540558b2900360fbc66788c9148a1f7c279839f0799333e3948aef0612329a646c849060e1ca413a8c8d0512057c6538aef1192215c3ef84e1073617aa653c5670aca301264fc8c3105614d264cc81b119d32563d3884a992304f42ec48a38582228a583c329160d1eb6394899d10921eb254ac5e7133d0a1e00884c300b20b0c13a88570fa21ffc3ef84df012a0a1c54a8c5107660e6c0328c8497cf0afc5f34c878e962ad433f8988990721342534c7b8b3600ea171c2e30e9931ce394833918c71a0c3a64c339086200a611c3b307f92b1609e851f1589307e2f0886c860b09d41828c82982330944894be78e520ca45838c110e9d2c1e17f8c1e906317cc37a84e88f5b1a0c12587ac905f20c43d943098612204e332873a884f291442b8c4b01222ac212bc8d711b6215c522887f1562109c62541b18f761efc3fc87eb0362095c10083090e751eb6583874c8f4701bc27646c1874a11741dc46378ac22bba2dec87f0b85004e00989868b07054c31b455b8ffe0a1226ac33b06721eec42685650ace30146688665049e185c25386c888531edc3fb830704ea3242114c3070e521fec40289fd119e1d2c577873b0d0215942b38cce8027004c4bb41a3933a19e465340cf918a2022009c907019e004c3948c9b060e068c2c185810aba2bbc0e9c8c313fa1d34019c27511862054172822905ce23243ff80330f6a26743fb87dd18f6132463980b702be320a0d1c7291931015e3d18aee80270c1c394827506420cec19c832900262f042ae8aef1192230c46688570ffe27f443f801d11ca015c62e884918fe327c2b8857d190d015e1698505183a24f200ec2c31145004e3c58013003a157419b85710aee15f42ad8275060e2bbc46487ff1186205446588991406215c3a4858106720cec39488490f7e1f6402b81a300aa016c05b82eb0852199412781d30d9231cc3cd85bd0fbe0e6c26d442984ea2bbc46188150e520c1c19d805b0b0221243ec857700aa02dc17583390f6a1f8c46488cd10fe232c44c83290852308c0a984d50fbd156e49188f51902259a0d1c289034a067c0af8c7309ba16f4365898480af09d418385770e5227b41428c51188e057c02a842880a71e8c142401d8e5209d416180570aee0c1c2ae8aef1192232c46187ff113220544f6828518a2014a009ccd9198a325400985510e52230c4fe874b04ea2324466887f10560ca419c833b098a154c3ef85350ab6336c1d0863900422f9c4244013998a233443f8729118627f43a5881511921ffc3f6832906720cdc19d830704ea068c00e802102c232342ae8c9f00aa1414288881310921e7c3df8c970fb2))) (q (q (ReplayFast.packedGroup 6 0x314639385870e9d3126265857309d90f161e383c49887157455c4c418dfe31e20cfc621033d30ee2a184950ca130ce35385ab0ec930c607e80ff0e9d1b3e3b286cf0ec1308603e8c118a3e287a586cb0d09dd2f9e37e8012972f08fc0c94b9584a60c345b04b07918a2092582c34f0ebd051e0a7814705052c0601e89ae952304845484aff8e3e307a55bc50910b92a4e2aa87210e792a2e262855509b90c2e185828303ff07fc1b9404780aa011a0fdc1fb135d29ce3bc8cc494d718743034a0583da0bea4fbc825118a2c224dac2390ca526ae0f686589347090c1b5487783da0d6c17d48758a9a1762434c30d065a09cc15988d711ba1ffc40587a905060a5c0cec19d10b121863b6871d0aaa161c60b85ee90b30c343b68372909f07cc17c406d8e0e09cc159832b00da0a620b0c161190920ee15983231525200e18f82f48f4f0c3402c855d0a260a1440187ff0f4e232426e86f116850fde261850900b20ce414287fb100629043e983f6902701642848859151d1eae2628509151e161c3d547f58f16189438d47f380a61cea3f5c1910c0d1f760c8860c8f9b0c4440947c58aee1c9c3a78537064202b417a47c18aca1ce23dcc9ab0509052e295814a844f089c3dd47ad90220a6a2c8c591101d1e8e26287a28f4b031c2a5864f05f51e8e02c81aa8f4319dc2f087a08f3b08dc1354327864e312219dc72906762e5a3a4c5731599114622784511571007e2c6801e8d9b096c12246c98b2e1d82239c57308e51afe0f686528d7b0cb414b46338e522c122f7c71d161106c60d880948bd70f1c008860f00b2142426188010ff6200c4208a410f4e1f4c200842909ba29ac24c85710a9a04842ed87150bad16464328b4c87f70f1c2f083fa8b13130c2848059156e21722acc50915fd155e38389c48a33130c2148877159d13ce1a487810ec1137e2fb80671841136608a854a89ab1f1c46144a78a0a130c42e89c31519128608a836288ff04440a144738ef62b32214c70315150fee33b89a287eb05d42f1829b00d61e6a1e6c027004a19c21e2c70309de0f0e58685f686e31c0c1e38615002217dc41d8400853b05d40348703078e18540088b4d10c6219c3d287d5102206bc04b837105390ec63128422873f0f241e5899e8737204437d43398986142402c885909bd0c1625c8420858f0e8c1f642878972177a127c6750db9092e17a820d05f508ae18088328453044409f41d38a8e06b62a580f708be00aa0d5c3070aaa069e1428a0509b90696089808683470a64115829a834313341e184ee833f061c16881ca82f717844da414b827a02aa082c58914790406347860681c7161c4b040d1827a0b2c0554033898a14da017c001120d00860a481fb03b9007e34083c51601000e0a581628003004c2dd8001130a007c001852b0a3a149c13a83070a061ca401082c311d2239c068858f0b0e0402010c275060e1ca406880211192230c3ff881513fa0074173874d11d204142c3803280430c1c13a8aef033e15542b285670ff60074474858f13ed000e01082c3056a0c1c39482750b76000c46488cb1186215c3f68a03102a27f417282e718e61d3424081050cf219fc019899d0f761efc2c38533098a1fcc43487eb0fbe054c2f581dd02f60e6c0b08665049e136c28c8617035a0fec366400380420afc15a82c30ae20c1c39482750b762bbc39d83090ab215942b3865d0f3a008c3cc87af0fba2144017858f0b1a130c4ce8683049631cc46b88d511b222343ef881714060b9417381d3044e02dc00187c10c261b2c2fc83c7094d00be47781a7182224f2010c3070e5209d40178021033e208c3fd8b0701c5067e577855510c1038e57785670aca0c1c2aa8275003a27dc39481050b1e041c173881910160a640d38942805f1ca401780310b123102010c8c911861ffc40a89fd13da314417282e718e61d340af81050345007e4c28001060e09d42dd8749003e140c295851d0a4e038c16188e701a2333c42486171192232c46188570ffe280c40a89fd09aa33440108c7f0cc62ca2071c275060e140c06880e3100a233c66740e386720cec1838275188e27b41428c5102be01546538ccf146e0ec2068c5030b1a11f423a8a7311d2185c008801d1866100200fc001130a0c1c11488c90ffe230c4fe88151196280c46681a105860ce439485bb11de008433186650cba067c00f8589109230143f9805b01a202bc071401f8b76068411488c91196280c461881513fa008433286630ffe0b0c3a485710356163400f81a483570cdc19488ef034e2f04612893c834f23bc62a896c833f15c40d54021860e1ffc42b82c30e920ce419d8729034e1f1442484d50f762134434801f0b0e131401084a70c2e2d84668819f060a1e62010c44f0942146426d401f86760ce43cf88750f7e09d418387ff0e92135442488570e52164426187df0042113c00f84e1189a17a402a879a80430ce419d87bb109a0c1c26a84a70c2e3344364401f8042007a0d0c74906720c1c39482750b7608a446488cb11861ffc501881513fa007462389ed050a31440af8055050e0b1c0d086630cba30142c48428858f215c19c833b0e521f1442487bb180a0ec43cb88690942313428c858718850a1e13a83070ffe0a1402a8c51188e15542b28429189a3222114c337064215c416f8aef199e) (ReplayFast.packedGroup 6 0xf5c1e98d79007527963b3898112ee26144a98cfb1306194426f89e49af300341ad8d7783d20bca6bacd730a96150c07584650add35ce241845b097d35c618d854b0a8603ac234856e9adf1cac56ecc6d15b935b60c182a698f301641608c788cdf07b43374d6b81e60c7a6b4c2d105f605640c94d6783a219626b2c11b1a1d358e1af8d5c9ac316bc6afc6a70eb93576354875e9aaf0b641c64d5584861aca6a6c3d709f5024e13984c300d2016428482b70aae202440789ff0fa6219426e854d01251ee63dc8556967f107c2108463077916763bf859d173d225644a86ed1a9a2cfc2d789810e0a35542ce875d0d4e1a7424984fb0a4a14844bb8d57130a356e4c18d598eea33ea6abc91511ce0d3c3d3893a9aab16bc3bf87810e1625dc4a1891d0f4e30944774d538cb619444694b3386a62cca59fc895167e26022cec51d0b3a13f43ae84fb1aa304644f44d4d912a2c744b048959a9222544b08d4b8b5e1d843b2870b092613ea44ac9811a9222543bf87810efa1c346a58d4d0eca1d9c6a882a9023600ec0c481831aae258460e89430dda35546a94d578cb626d44694d55861a1bb437389a711921ffc00e88ee9aa724143d388de9aa31c1448e4d4f802a073a6a5c7051a95353644a870b0e1a1e043bf87050dda1d545ea8d0f1a970a9c48e4d3d802a0732687c2410075326e04284fc97ab2f5427e808500f6246c60dc9130f4e23825eac91712be24f415480790f4e23a244ac9610ec22ce43af869f130a1aec3b085a7173e1d7c33a86e70d5208f412088d3112a25dc55dc55d157522564bb88c9118620ac42b86bb11a615c438286eb0aba2f54498889512422a3460d82a6912b230c37586e9112a25b25eac5710dd61b9c17d82f3015a03a429b8bd51232013415748358dea20d21a0c30d06811e8630987a08003066c000429d8a1e0a720d5c4c5035500be3a2802e972b1dac64d48698e0221a22c4c2730b112c963b78d0e954f0adc59246b18dfa2a9a357c6af00721ac21a0c31306811e8638287a080031d140004b218e3e2c8215cc77717290a7615c829c835709d40d544278a12109a650c7231941326e3918c9a977f1ca45df4d078cee341a50dc6ff14351e8e13a87a290c31bfc43043718a1e0dc22c4c2b70b1111263bc844897c70b7c5f14b598e522d62687c6ff1a7932e637f8d0e996f1ca465b46bd8e021af2592c70716491e9e16087a686131c8c18448398ee632e22a9c72f0aa50e761ce8838979b12545e64aa78bc22a9a699c7231a650fee30883fa93731a144dc449f8d36127a628c6ff18a1321637f8c84820b1c9c08245ef8eda17ba5dbc729176d2d6e3948b5a8b0707f42c14c71847231c268bc48b1a2d082e0ab820a834b01340d24d498e06260258ec70313021c1c48e832106c20d3c1af83591a92352c58e89429a970d7c1b08a5e963b0c34373803b1a96241c49889850eee303441288c514e6269c549897711a625b42ca8b1c9a97275c30c84910c092986530803a9a93061c3108a3313ce1822654c04d1951351e3ea885a9a8b0cdc5dc4d438aba2d226a0c30d15b70acc56d4d3f8aee15442df4d3d8afa2ad269dc359054d30a630b8c289a731dac5914d378e460c1c3f94d3580b20adc1424a3d8b0228f2699c3070e7534c61968ce48f5b1eb44494d2f82fe0a9a696c00700bd34ae34887851a530d243af48318c52108a346c8310d19349e00583e49a4b2b943a64d238aba2c8a690cadf1645347e37f857d098615742748b8d16450b1e1d882c7084134760b6815a98ab0b0462a4d1b85a60222620c5051881346646b8a45189529763b9857714b9345e1d383e69a2b132c2c384289a27159c39e4ce18aca0ecc26d424d849a3382688c34f0ec1271615d8059061a09cc3dc89c49a1f019c2c784ec943729044fe8a1a9a1b235c3a54d0b8e460c0439d49c5865a2712684c43f0a85341e30885e11039341606482f8964319745904d03911e23644414d01960e0dd267fc55d15f533f6064854899f72d2c2ae88a9118a2bea67cc27b18d933de436880913892fce2658bf318a133d605580a900920232679c421058e108a631c2670db92e5e488893909a624d24f5c2ab172e0aa24dcc6fd162922960f7865690631e7c45246878c9608644dc866e89bf0d6c35487648447088c63144cf93d6290441884e909e21a1c37a84cd099e137a418c9eb148220c2547c509151d33c6121836d006e1ad25f4c77716c120762878c0e8c3b11b407b802a8a7314e429a810301ae2fa224fc61d093706143034341860e0c441a0881d0f5d036e24f85bf0b82126c06d87b099df00ec2d88ced86a61d82675c6ad06a21d7a44ac72b112933a63a68481186208944ce4ce789721e3c2ef4ce38a0a016c67188551561339613982b3052d338e094855f0b81338612887b099ab0e5c66a4cdf905a0ed266dc0f701d60bda66cc7270b0e1d2a669c0e90195082e10581f099a303b41c74a9d94062a72548c30d0e8511f6277847d09d9024e2768a910125333e29387f493db189c38d405780ae27b235fc6a50d7d3316350875e9953044c0444ca78c3a28ca648c5a909f9323603182ae99130214157458d8b1a28f24dac193048226d2642c4cb1909294e0318a528db31b640e74c858b0e13b263fc4b30db531e6095809298ab15743d386f91519)) (q (ReplayFast.packedGroup 6 0x39d64bc857d12c539ce4c989670afa25f2738c3c712c939be4c9898b1532263a736c98b078e25625a9c6fd16a539ae4c185e1130139a673189930ed625f2733c97f0a0a25a2732ce611cc71da43ba897e9cc3264c3b689489cbf1c7438f89909cbb1c0c5a948ab8cf222aa72dc57d12ed396618d85429caf1ddc3ba89409cab3954282850911d939564af851311d1394e2ae89769ca3257c4b389650aba2c82727ce4f0e0e1c144b14e4f922e1c0c48f4e4d922a248c490891f1696246a725c8d3118a391c724c71f1305391e4d387390aba2502722c46d0ca1390e23483a89c8300ac21c8bce9c7f046408982fa9c7b08fc1b54dbf822601340464db18e0236c218ec02700520c7219ac78f1b7d0cce1998335133938ee23184690bbd2b762f08adc9c730d2c1c84a638972298a71bc6a10ec9020604085009c6b13ec27e83e300f600ea600c0af180138061ed8e009c670c6c20e4e3180b22382717c65d057138b608b82fb174608340f94e1d960e30325e8c18f055e387427c8bd09c570c1c6998e2999320b9a713c54f151938961b0803a9bd71aac6f54a6b8d2e29aa711c0590356249a710c3e10019387e0428dca9c3b32246e38dcb1c3738540064c8986c2322270cc30d06e9385e1aa8357007538561f0860c9c270d0c17a4e11892a04744ec4e0f81061402706c34d18d5382e37186db042a09a2704c7e70f65381e2d880850c061402702c25317d110ce219849708c60ea2701c1cd039608441364e018c46182a6ffc48507c937f60c7835f054d372e35586ad007533a61ac8764999716646e54c2389861bfc55f4b8b85ae0e2c1c68261171511462288c2299570d4c3af4b0196761d7c34e803a936f061c15545f18a8e150c06089b681c31db438e832d0e0217c42f180e081bb0c343b6871d104e232446b885906ea2754584820119d203746554875861a209c46483751612048443a49cd90161f7c2f189cc925b0b4c16880168453177c11485d486171cb4395892c828f1de466540e1861a0acc139874d11ae235446e87ff101623143d4829705322c244d3830b050a051c070845716012c2e1af8dc295331a145858a989813181c604860883d707ac01d4dfb8d5a1d7a36ac6d50bb137e618b8315005537de1a182a683ff080c0ff4df583c60bca6f9c6930d2a00ea4fcc531117627e26f8c2f305ea079c6f7c0c1005537b630d86991bd70f643054de9899615cc2144de7842e05aa6f2c5710ec1378e3af8d0f055d37864c9832d1291022e27c808a9bbf17642ee8465097937765838d0a9bb7187c20e841b0a5a005a691c76b1a45354615586091aa2181a6eccb5f0d89375e247854b13f6150c6eac0eb17a92e8e08e8ba29ba709040c84dd18e3a1c844ba41f1847607c26e7c1750c2a17da4f6c2d70f1627b26e6c48b074e11026e5c439005615ac05e85469b93188430349f38c4627ca6e3c083055d371601a803907ca00240444dc38d5a1d925eac11317a91b4e2ec86d30bad37062aa8b22861f030417c4251861e09441b94dbf827a17726dec69d0eb936ee040800c9b7304640274d218dc61b7424c865b1a4216fa163c2c71b6f070400b4db585b62ea26d9c6db08ef120c23b4db1866e09ec14f407380e600326d7c70f0e1217526d6c0c515fa00326d5c71d16461c045714da9823604741544da7841209a26d2c7110721368e38981cc9b43148468b4d9f8c66293c6854d9d810203140274d9b8a3a13ea6ccc18f0c0d269629089a49b2f0474303860509222892366c1550d9a05b20a8c15103b9365621f84390182032401586870019364e6858d91949e32da345c9fd10561d3c3a58535045e11ec3454d8f887a10fc1f24a6585b229926c6c6250972149c3fa85d505b20b5c00b8d8b876210841d18a709b131894293841a9b0f117c22149a5934a11126c2c5050ae616fa54bc2b3152d36062618d7f89aa1ce26bcc2b3057e23e26a5c11906c527962a5854301d6032a222c4fb09fa137c38484451ae235d44f2848b1a2e0e9c2118d4b0eca046451289f1007608ec11a8d7900ee0054006815b02da00a410c8d81088535e627d83a7091613f426f870d0e1235e400b81a5000e071c2a3816b08be35ee012856e9a9713ec27e84df088a27941d3848b0f021d9c3ab8d4b006a01ec08986b30a8e193c2a682fb12622bbc46488571af5352e01d86a9047a110c013802908be0c7c2a382f317ab013406544df8ec235443ae4445918e13ec44a87670f021c346bf88c9088a352c26f4445918e1d9c6bf88c909fa018c27d84e509160e9c2228441004e00a4230831f1b021d5c32786a912ee0bcc01d808500f62f526c1c2bb064611226c0c7650ca6046411d803a9aff250c4b687211611352e469889510ae352a5eac8bb0ffe215c4638b3517aa35fc472893f098a2a326bfc30d16320acc191828500b2238a6a5c8c709fa018c3c08767128625b46bd8721184a01ec48e8b1906421d946a586a90075137e3b3878113ca231c6bf88c910ae230c27e8063112a26044a1896d1af61c842628c2500f624741398b190f8e0c8419185e11a9624c44c184df007535fe39c8721152224fa6bec979128a31544784d7b92ee250c62a88ee9af300ec0068d79010d101e203840b08dd35e64f88cae93cb13f43c0854b0a86044c02680eb176615bc065846d13ca) (ReplayFast.packedGroup 6 0x3d045774ba5861a249a074c0e917493d0e48a8429123d33460798cd09e8315744af4f3f8d8e3ac675889069e7b15744bc4f3b8ca208f432b4f39926226a448e4f379e6e19fc4918bb7126d3cde4998bb7123d07860f0800d02fa056a79ac16502b53cce01a86b703c93cc601a86b69e5f1cf4796c72312613cae57789369e5303140064e5980760b3e0c182a7055e0b3c72c4f238eca3c8c2a14f2784b60e2a791c48f0fc93b362cc8ecc9e3b249c196891099cf04dc67341e5817a031401581e500193bf6153800d031200ea77ac18f055d3a9e19b89308827105420985d498a7314c498499b8646250a4c7c98f0cfe19e44c4498f93161a144c746fb91b621fc77a8acf1275105e20b8f2313363bec1d183a500161bec234854d0c1e0efc75e86250c52187c78e86af1d4e00942b78f2706420d141aa8eb91df93c9e01d8f258b2a125a77eceb51cbe234c77e4ea7864200ac060856b01ee213c7348ea69e3b002c1ad83491e3a09bc2a580eb05e20bb4728802a9e4729c437d4f219cd6232c44c8983130a260438f8bbc877318941dc4f1f847608d410e4b6d8cba2522427c355109d266e1d286571d46266c178854b023a2db278ec35b137d3c6e0f386569df7047477d4f198b4e3c5c4f4875c9e2f169c27d4f159d46079c789c6530cae10f435b4f11823200ea787c11d00753c3629d8651092a1ada784c723060e3c245774ef7801210fc77b4f0b921e007447b4f058ad600aa67dc94d12be25944b18cfb12cd0db601b836c8703090c3ae437f86fe0e042ee4eed82b6003220bc4170df63c1429d8eed023a29c40058bcd00753c1678286fa9e1332641724f07809e0032782c31b14e2002477b4f0392621fbc4a14f0188d20efa77fc76d0ed625021b6c03906d93be64698ef89def3bdc2a54efb806e04543f2854a882f1bec23483bf082e10545388ebd06360eac77d854d0c4a187c4c38ebf11a62f2419080e71dfb1ce446189fd130e39f43a64efb9792002477b854d0a9604743ac875b0b4e16ac2cb803b13e215bc11a8351011a03d407886e10146234c72a8e570e72232442b8ab912c13be646287389def03ac08a80ca9deb248c486886912913bce4348a489c23271c00646fb8df60c6c2a18e110ca13bc6312861f0d6d3bbe08a85469ddb090c32849b9958e26e276ac9c71daa150a775c03b091a33f2774ce691322256c4c9898d19f625fa773cb35005e24d47458911126623ec3d089369c5709d47154ee58a0213ec29281a4972f24cc5cb88fa9d9f13f476784fa9dc725f44bc897b123605ec4824ee1805e24aa76fc95b0a0e25a276ec9910cba264a76dc93d127625141fd89489db309d417f82e69daf00e41b14ed5874a0032769c701123930a650189531306241c4bb8c2913090126024800c9da302b47494ecf81063b2e1ee800c9d3b020c0064e8592861db44c34e59809a0222728c169043931de2618b0e8df73a1437d831b1d3a0c847288e5f18ee39642b88ecb007616942ca8b551cd23b0a3eec6210fb93b362ca803a9d97394472c85711cbe0c6c74e832107560d0c01d85a50b2a39a4725898711aa1d3c72e86ff176a187c764c94d0a22257a754c31b1d231524746c0c9001931de7428e511cbe0c6c74e83210c1e189430c803b0a8616942ca85711cba31da0bdc17502f53a1637d831b0642090c11f834506b608d41aa85431d7a10143078ea90ae23a34748860d130e3984307898716aa397c7424e919cbe15c42c98e690c1a3ad47614e8d8e121b8237dc6fb1d19394618d8e9d1ca13a3618d8e9d1d1a3a4445a803b0a8616942ca86250c3e18a47348ec79cba3a6a748c31b0a913a3618d8e518076308e2d58542976b1bac37f8e50947f0f1c611481b90361ca43928934903724e439689908df700d418d8549116a150c190860f1d8e1bec40d834b0c3e18a44c38ea701cf1da44c2404b8096039a40dc31b0a92150c37d8bc9006a22d420a8571015a1014190861f0c52261c40d85931cba39845e4874f11aa2314748481b86ca00d401c83210b6e39a427f807d1d361bb437e8bb48df72f2401a88b506420d7c1a885a70c3e3b247278e6b015a3a344988b35147e206c37d4e8d9d1a130c3bb893c9d9302b44698931166a38aa763c0350c4a22d2762c9850ed2261a761c9870e9e235446288d31d0d3b06469873a9d7f1bf44c048b587760efc00488b49d7b104c23183be9d77118c3704405880a0e8c1dd4eb99cc2261a75bc30d12853ad675089250e0a2632656c16504392ed64998bb5195a28fa759c4f507c93ac612989429d5f08fc756c1e902b53aae1ae803a9d53187c3148625130e3a9c730c7691cc13a9e4c38ea5920e26044c1891d13722b1c2694ea3848608ec3294ea18dfa1c0448f4e9f8c5205b272bce5713093a7608e81150a893a6e009893081cf039c0654e999cba25a44c68a9b12b53a5e4c38e958ed625da749c275147d3a464698d3312613a3e05380a901da017a5dac979126625145da88f09d1b130c4b34e8b898624aa744c415080a13ea743ce530e7131de4c38e8111ae1d3c3a9876b18ed3a163a78e8391ae3a064468e7f930625844c08953078e1ac272ece5d16a625a273ec9830d0a2602731c6250775321e72f89851cc6261c5a98c8711ae22344c18e7b92c226041fd89529cf3261c73bce5b12c1)))) (q (q (q (ReplayFast.packedGroup 6 0x27f4621874b1e9319e44c24f238746002c3ee89871cbe3bfc46a88c511a6394c5914a178772105c3648ec5142d3b9e4b389230b1223d250bc1eb074a2fbc2ca803b0456105c36485930a9203041dc8a17074a2fbc2ca803b0d92397c2c98549018215c475e870f16d2261c77f8ee716aa30ea77fce5d1f1d3a565b48e639876261a5b4c8d5118a26144c18f7f1285285e2b8878d142e188416b825b16d23b5250bc9871d7a1e342b8800b00120eac38785df02d204f45248aa30c3e3bd45aa8a16956b0bcc118838a942f260c4b0898511de3aa455a89bd142d29263158ed5076e0bf45244d0d9bf22926524802a916b097c1c743b983d60e941dc862500120efc0138bbb0a911b5677f897f0ef2252a1dcc1eb074a2fbc45a898707721b5474a43b98c4a0efc01481eb074a2fbc45a8549018208ac36a84171a1a3c8c2d2803b0e120ee47314f23801616dc01c81f31cc5343636a86190c4a07ac1d2822b17de22d44c38ebd1cbe15240608571082e183c3c58d0d0b4a00ec12f83b90e221b8417986751a1e0bf41538eb51d3f1d2c46a88c51beb394c39e4d0d930e397c2b88df4916b16ac7ca803a8dab07ac36a83a50b32189440ec8b50a911b560f583a50b32165401d8f3b0b26105c36486190c4a183c68686d51d0a173472f87890ae2097c09e86e10cea261c7358e9f0df22072790cebb129a14544744ebb8a0e1424473481d92a625844c0881d11dd3a7e74f8ea992a614544774e9f9cd628fe4a98961147e2602748c76d128534360f585990b2a00ec3c483a50a9203041dc84170d923cec30c85930c4a15c430786d50b9a0efc0148d0d1cc70c7c1794d0d9cbe39743c4825f0dc219d44c38e811a191b563c48ebd0e1e177a2ebc6d50bad266e4cd893098ef0f1c2838c769bdf0bf410e4c3d862a292261dc74f08262ad46f04a4983be3d22360c9431492247222ec4c308510ee611883b88827251c52489208773077c11e8ebb005508ae5f78c3b1e7600ea0f5c41703d61d9c115854308ba0ee43b08e6908261b02115c22b082e3aa461e8cfd17de37bc2d5800d007607a47ca8e9f05e537be0f58e631d8907ae20b81eb1bde0bf47488543084a11747b583b911a63c847918e5f1d813a461158def03d630f45f784171d223e442d5803b1f2a3a7a7c1c91d15a2241a74fcf6b0e123e0c10b8e9f07753e563be8b3a9f2337bc0f582fd1ed615c47318ed59cbe261c4c78e871d7e1d2a743c8d5118a3b02708c92112ca16244794df59cba38426f7c1eb0456105c7438ed51bea37ba743cc3d19fa2fbc74385ab001a35de6bb803a9d0f30f45f785711cbe398c7488b7d05e607a401d8491092a16942ca860d1cba234c7c88e869d2330f47484e119d02235c73e874a83d708ac7088ea9138e150c2a385f1018e085c21e81eb00193aa620b822b1f263aa2708c22b082e2dbc708841704562dbc748854105e93e4e45285411ef93e4646189fd130e3e3e4c7874a9bdf150c2a3845d1bdd3e3606382fa91a32ad433c88d09f17124424a860c9f133ab40c5803a9f0f078c0ad4f85931e2b8a57bc71f0cba2bdc5c84f838ec21d7c2d58bd30d6537866f089229f032514196891e9eff0c345c84f7d83de0bea752c91d12860cb47524ec99cae234c4c08985120e250c4c18e530e3e19dc1298ef91d913dee01d81891d593de606385990a893dde4c589891e7a2c82756cead00753dd6452800c9ee3194479d86b69e9b3d340444b9980722e62643c9871cee321a7b6cebf130d3d9e7b389309dcf3db4202c18f054d08ae20283bb0c4a18a430f822b130e3afc744ce691d3508ae1dd861f0c5218941de8027063629c4202841704563a247b8898715ce3b9a7b9c02f12613b9e5528e5d01ce3b9a7b8c2cd1ee108ae1dd861f0c52189420a83bd004e0c6c75e8a71080a105c5738bc90c1e3ae41158f6d1ee30aa45ea8548972f2324461888d13fa24744d48b969c5f248c47c8c0d122529564348a5491f7004c49c422b9d6a08ac01788fb126624e449b8927126a19fc7174ae79e7630ec573422b927226344c9890f129608ac4924f6f860e00727b6c71705a608a27b5c61f07753da64c2877512ed3d9e4c28f65920e250c115891c9e2f255c0bd88fe880b105c36483ab077a0eec20280270052105431286291e2e3d943c087610ebe0c742d6879d07160e3c16c81409ecb1b247b2893112ee395c3918f5b1192215c5a489609ecb1b247294ec991521b1a500cc15125224bc4998937140224aa60acc151d913d8e16982a88d931dfc3644d919b221fba7b0caa50e793d7e3f78a4f0c653d76552873d060e24e42f78926968305d45a04f5b8e7a0c1c4978b43124d3d661838ba49d3301e401d4c5b8e5232dc62d874a8f8724e44c8898d121e2494634827b02ea178474c87c29e971b5c1c84c4392ca310c4bd4bbf977e3d2c49a4e898b263a227abc02f126d3d5601789349ea701340064c6798ce24e274cc88f1d313d462ae892e9e9f24cc19489449e9b046c08985449e6f3cdc3a54f4b956a24da61dc43d18753d2612c821c83d707ac7384f4783d6056a62dcc5b12913cce01b8f330b52151a776c43d0b2a150a738c6531a1e3bb21fec98912ae306473883fc8fcb151c2a485ab0fc9258e4b1885d11e1080636582010d89280625283c7188628041fe4f459256) (ReplayFast.packedGroup 6 0x150a406cb41101a373a7f0c35d035a00327efc5470bb63f76085803a9fb7117c2a540ff8e4603fa7ecc53d04953f5e5d086929f571cb47d54fd586b22c027e9c9531fa3260422e89608d9f169c7df8e4b0d9e1a7c7e3803a9f9f0d7c3af4fcd9286342c4984fc78b4e046408a8fc70a953f2e7298f029f93241c4a18b4112393f1e2068b0e9f8b0b541c84fc386b63e7e5ec800c845710fc1154e6f9cde3e7a7e0ce4b13e13efe2d3875c8ec70d4c2d687629f7b01dc00644a38946312a7ddc1e71a09302e3948c0b15131ca45444fb989f60f4c1648fb7917a34bc0064fb586960b3a7d9c51b09f53ec64d188b29f5f15a425a85d4861f0c3c0608fad84760bd27d5c2750f8d3ea60ef82f29f4f202414b438f9bf20d141c74b718e4a2dc2602c12718093e966fc8df09f470b5409e83929f4324cc3f789449f3f24a43f7893a9f3b10e44524db9835a36e401d4f9b887e1a4c5cb83a49f3303042a54f97819206b450982fb0b5207b401d42e9914a2dbc21c8df882a30ba40a882e6988710fc62140b98fae1e5405c80469a270c4c6894f8782163dde072813e9ed709cc4364f5781060f4c0064f559c1a0aa27a6c4b700553c4e61089049e0b24cc34289349dff12944ad4e058b32151a5cdcb9b1d2521461808e048f3f01d400644ab936a12ac0c48f12881b140420684fc820f1e7c42883fe812f041c04b44ab82b226d207fc30704ea0b9204bc0ff012d0ffe1ff8401089e12aa77ccdf91c253b8638e874f0e96378433f8f8085970abc15382cb1e993b5618a820f841e0bca764c44319f93b1e060831e9d872e345a14ebd8a8239ee1d4800c9cdf15744a84e4b8b5636f26d2c17509a609cc40686bc9af70bec12289d099a710fc1d4865109263dc2659c8a503de056c21e865304821ada643ca510e99310e1e983a89853151c2a180c1086e00aa0d6c0c9138e092c0d682f49777092c5dd4c0f862a2df47c34bbb83a60bd25c2cea317092ed62b48f048a3f147c19a4b979d462802587cd170a01280634a866e8d2710f43498650916b0d1445a47e58a0e303a3cec685161d105e21d803a882b00a46bd43fd842e0c7a0f5c54b0192078c0ef800d07ba0e92065c1eb08d20ff406543b99852232a1d2c03b018e152a065c3b9082e032c3648d7081971e740f58469077e18a41d283bd0016002420a8ebd06360ee42a684170c1e35c42a5856b17aa032c01b803502163dc40c985dd0ece1c5c3c68987055a263c5cb8f028f3b07ac23483bf0c520e941de8ebd063632cc1dc854d082e183c6b8854b0ad6366c063802b1cba3c6c35784970076077c5da86af11a6397c7358eb9130e3be44c78981111622a42fa816f048a091c36389848b932f04633453b932217bc4a343fd8c3e0efa1dcc1eb08d20e941dc841707fa1b241df86290ade395c01280f101ee1e721fec1eb08d20e941dc8767082e39a42b585c91d7200ac76682591b490ee60f5853b0ae211a420b83b907fa164c2d385a50b522804314861f00763dc4621860f0ade03c407b8cdb1d9208c43f24a019e0207aa455ceb5121a262c49181751cdd20766fc82f687fb0ff42d685ab082e1b241dc81eb0a7611a4307856f004a03c407b83bf0c52187c01d879d1e763b221fec3b903d611a420b83fd17320ef41df856f001618a430f80251e1a07cc66d88aa8fcb0e3c38b838887fb0ee40f5853b0ae211a42a68ecd077e3cec30f89871cbe3bfc77c88d4877307ac23483a58c4a0efa170c23d047218320f5c1eb074a150c1dc81eb074a08ac00484170c1e0ff417086c90fca16b45dd8cd3004a039440e86290c3e3b243cec781071e1e743af481d8fca2eec01383be85c30ff41dc857103d60e9411582e1140239a440e86290c3e310e4c38ed51d121bf4183893294030b841d280091d7a207420a85491776039438485de903b00d440e42e1979215c41d5860f1d9a39a447d88ab0c5218844c38c151cd6397476a8a011d860b8451f48ab8c1e39a4455861f1d8d23ee2d285a9007522ae4698e6917ee23ec0098ee11eaa3d5c49488ab125d292624a86b4942f166401d43fd8772285c7b48a1703d60e945f783b90456105c1d5860f1492321c2d585a700763dac3148621182a392c41e8c4312ee1c7c1fe4c43982a392c44588d3130a391c46488571cf6310a7b5c60f1eee18ac791c7091bf53b6e76d8946990f292450b81eb074a15240608bef077215c41158417190e3c8c3108f6b05a235b27b5ce5f130e234c75a8ec31ed63782791c0390b6e11fc1d180090c1e3c8c7bbc61f1d913c8e1df801b00521c3c38884ff00be0c7c05582f3010e33ee11c82a6990f0e945f7803b0b4a321c2b883a517de00ec24a85a50a92030423f800b00123c8c387871105520a9c02f8f4d032602ac30f801a9493285c0f583a50a9203045f783b90ae208ac20b83ab0c1e29242d585a70f021d7c01d8dfb0cea39ac5da8629182a33ec2618f77161e34361e38952976b002c0b4862b076e3432524ca1703d60e942a480c117de0ee42b8822b082e2ed4524862105ae096c76a82fd1f231c241c54a4980161c440b48a49130e101446989851ed7260c729891d0cf236aa5dac571007612542d28bb5190f18a43108c86976b397c00583ab1e460b3415381930c3e0efc4c38c1500522ed40f982f305fa3b0446488c310ae)) (q (ReplayFast.packedGroup 6 0x1e9c47b4fb39eda3ecc0a6871b201324c436a8013200f0b6c3de4fb38daa3ecc7fec5250f793f1e51b8c549f6715347b34f6d9eda05347d982d719253ece67c8267192531b6636897688931b54499898d12f225147a788f11f422c1c2244e758daa24cc4c68e751b2225127b3c9311aab1b546aa898699f3329467c856e994b11b46524cf981ee03c41c94ca588ca1b92649c977126231b60098c658ed6261a594cb81014127664a989cd8c2a241a3bdc92b12be24f43bd88e8910f1a9c4f8477b8ef63292041c08313d5214673287bd928624c44c3897711de0ca4652414d829a2602273c2b505862382228c88719c910363c6852b027a0b646ef803719e90c9e6368a2083f3139c4e6414d829a07e4193845113b218a4206852109f6137c3b387811ecd114619381f9029a11443148b3512621c8c4c28907123a258426187a113062e244a18777162d11460a683271c9e2cd40fc860f0a6226144988953123a258439183c7060e130c56e89831712250c159806f0d921dfc4f7875d0d520d8c0878ddf0a5623bc03483f6864f07e40a6860f0a622c9422883270d921dfc3ae86430c5219d430789851262241c4a1872310a2234c6af8fe88c870d841af89851262254c4b08723078e09d438184c315ba1ef44c1445188a210342908083010a13ec1eb83d309be00ec006871706be32ba228c6430f861c543b08d631ac23892193c4510c52395c4c28931120e25dc4b08e5312863c0c183872304ea141438184c3057e232446787df18ca29143d48055064b3034193832519251146307806f982a395c4c2893112a625dc4b08e5312863c0c2618723078e09d428c8703119215fc42b883f148a1f7c558845109de178c03741f999f218a40a6860f1f6624a472e82e31ede2ca400fcaa5126226144a9898712c23fec3b484c3078e141c00f81f8965336bc77684bc83f3141c2a68bb515de07e446488c310ae20fc4fe8ab108a22ca43a642e3979224c472e88d3130e263c4c1898512a60b8c4b04fb399f218a40a68ffd0e1e1f0a67cccf91d6a401a67cc14d0c563f1c2938f65059a40247d98d4d143e0f4c041808519f1402672e9007829a24c4802c9850003241c4c3876900010a464988aa512a624744c389611ff6130c19b85070ed20f1c48e8f3911ae007c1484fdf8a8e150c68b8ee49f6b3974552898512a6261c4b084c30a0e0f1c113cb03003e163c1134f739ede151c77684bd1fbe00d47da4f659eca3ae47b95003805e261a7fdcffb13093cc601b8f30912f230c4fe8896a0031e341c54fff88da19ca7fec6cf130d3dce7b989869ff719fc4c34fc7829a3a247b2c6fd130d2e461358390962f3d9449848979e72261a414c98f0cee2642321c7c30e2a20a2171c7690bc20fec445888f118a225c46c8b9105c6190a4ecc7c30e2a1d84414875d1f8e35844ec4291948a22344e684ef052217e2113c7690cfe24c4391894318a60c046cf86331ebe2c5c332866311ae23542b3888d102e1ebc2fc822705c93fe63bb8d0a9edf10e42b485429bb3376439c4b898f021d843ae835106a61ef2592c7811a211b3e3a28e69182a254c4c289771ca639dc28c896089a726144c189771ca625845c48b24829b05344c0433985860ce20a6c4d3149a05344c345eb84ea3dba0a6c62509a61b3c4948a4d154a1bf431389531262241c4b084c30a0e09d418385eb11de3d2c4a18c53057e037442b87ff0fbe33841428c470bc605327a5cff91e9517ae2f5801c9e971e24312862700360b6409e852b0152177467a81191e953fe616686250c4e006c09e852b015202ac2eb80750ad6017a782c155001939fe7298d55928639dc6c84cf99c1a3bf23e1c7c309f91b3e2698a4d0dfa189c4988cf912ed134e4c084d30d9e189c4c3893112ee1bf467cc76b0025134e4c084d30d9e1894307892912a639747358bc9130e25844a18fc91cfe314c26183c70eda222c58b886c8d0b1db46cf44d38d9e189c312860f12521a144b089811cba134c4a982cd1cd60f1c7e48a21112221942618507180613ba342c60f0c4a189c36789291ff61a144b049298a3a287c3e1c4fb1a2e3752342ce0d1302134e2728e5d1cd62f243e186851aaa23fc4ab8929122a130c67c84d29aab288444584c3166a21b2342c4e51cba3fe4782868509860f1c4858d5512413fee7fd89610a3a287c27d848b1ba93fee36786250c1e139472e8e6b130e24c473f84c31512222a7fcc9570d0a256a7e4ce7d130d1b3e313860f0efa1d843678e4b0eba19d434f803b06c20d4c72789811cd624c47c1889310223f22414c75d10521d823b1cdd70ec53fde1e38adc9aab09ec6368dce905320a46aa4dd58a8637542a5406f807a130c18087230e7a232442b88c304ea2a3c02d87c70bca1e6c3cb87db0f661f2405b86651c5201ba6c0c55d1b0138a613d87230602342c1918e289feb2b4c4724ff3891e110a7f8c4c312c13b5e4be894918f223d24f7c0371dad0dd6191855684430dcc1ba822101f227ba7f7c91b151a23827f6c493091e39ea6ebc037006a1aca3c3c78719d9332e5da8ccb0a8520a62498dd6809b0134414854b08be151a649c5e30bca1e5c1cf8c9309d12ef62f08bbc9fd710f44564b3784862cda7f4c761048638927f3c43d11653f9608781190151391621c8e449c571c8c7154fe388da) (ReplayFast.packedGroup 6 0x314c7af8d9f0c6615342b385650cb6234c32e866511aa34247768f6f0f6e205c799803b0a8e1fdc10f80ad02a1007e28e84fd1b361dfc26f400186ce01bc0a682270f1a26044c2893112c21c0c1bf89530c220a4459282e3003e3dcc000429192c2254c1e389850c22130c38189310e46247413d829115ba2e244c1437f930a1e34293837f0e36261c16b8769005d133e3c6852b05b21c6a1bfc78d0a4e1c6c364878706a20dfc257803a844f0d9c0378981130a24c44a189610e461ddc38184c30e8e140c29389530c220f1c267891d0c861dfc1138986899f14ac4778943126209ec4cd82bb099d1d1e4c087031262250c1b389850eee1c8c03787470efe261c7fd8c530e9a3d7c46a854d102e2e6a3a3c93112860c041b389850eee1c8c4c0806f029a1c6c158880d051a0b443a388b1120e1b2413a801d06421ffc43a480d8562250c3bb89310e46247458b827b13360b6c4778557101621d20fdcd0b118620541808723064638a4172803f03f5190e1b386431d723ed2321c06f0d92190c3ae4801860209d42ad437584f60aec1ba474785a23d922c8c3c10932106a1b3c06f0f120d9c1588591059a363416c8929166a393c498891d12c223bc4a98069060e0fda2c8c36700de1e240a685910a3a13f449484b90d9f0ffc2ee85d501e2043409f4591926226041b38591060e1c8c168828d128622c44b089070e06130c13a801d0ff61f1c7358a4d130e314c2ad4591926226043918e4f00de0d9c158814d128624744b0832304f6130c267859105b60ffc483895316820f1c405880d01ba39ac52689868b230ac44b084c3099e23bc28480690aae2024407886d10ca39ac2778a4d078e0b1c4a944cf8a4e14ac4a988ef078e16442ab43ff8f1212e453185d5013e362a163c789097217742ea80f1176a04fc01b8035058e1b94371866b0d710d9e498806f029a1e2438d852b0a4e006428e85bb06ce1b3c72e83ff0ba6260418382750e46140c53b88ef12a6261c48383c70c2a0b0c00e88130ff6153440a84cf0a8e1d1c76843ff80de05343c4871b0a3a0d9c3678e5d0a56149c00c85bb0ba6260418382750e46140c35d8a7711de254c4c3890709860f1c30a8011003a0ce41618a4710021fec1d783f710821f1c03283ff0bca26b22e9c267039a073c0aa8de702d60e4c10c85d28d9f1e243648e4b16650d9e0378367029a1e2438d852b0a3a1b3c72e8275060e250c47789870652156a367c7891f821b221b3c06f029a1e2438d852b0a3a149c2dd8e4f1302250c53b891d11de254c19182bb098601a413d83c706cd080615982b711c901be3678f69126208040378307134a230c7298f2e934b1c8c3c0876106421d7440a8e93015a152c2478b3692671e9c47147c3926625e44a28fb311e101be03782010d9e26943e1852512ee24c44a18fb311dd01be037889793020c96381896080df25dc4c08f2d0d9e395c0a6855d1eb623244678857148a1ea444b86f50dee250c4c2893112c21e9c28288ef18fa01bc48382bf064901be4c285311aaa01bc3088952912f1b3c44b82751261225e72b855d04ae3d6a376c5210076045408c8b0f0a951b3e10089d70d3e29347358bc90efa392c3b088950076045408c835306c2152c2a38b3508be3fcc1d389fb04ae138e7e589430ef225da12bc8c91fe21f7a100c6ed04020ecc12b8fa11ce9095e1d98e69200e3d92100c981029a1bb44bb82010f221c6c7348ffd0dda25dc1008f65029a397412b43b385ae0b3475a8e88840326043768e6904021bac72e8eb50dfa24c464088f70aba2a3451b8aee84031bb4744814d04ae0ecc4c386ed126239a42ae820109c619fc44b8aee89c72cd449188f51e560c1c15b8cd6876705342928d550f850806376855d12622a947448e6919021b3c4c2867f15de232446588c3119a254c4778ea910ae280c4fe887f094a184402c874d09c631742e3820107663012367c52109fa13ec7dc808507ae31aa12bc9870d9e355473482569aab14b400a8d711aea108a12bce550aba3fec4b088ef1cee095c44146ed9eda35548098fa10dda25da7d0c2b10daa263479e8f4f1f42112455288c51902149475a8b35141e247a376d0131eda1bb46aa8f6d20113d9e3ef80dc9ceb397473a455b858201642ad80dc9aab25dc7b686d51ece3554499898d1e7a25147a78fa104ea2a943d388c511e232042928eb5123e0acc5074d559ece3db46aa86ed8dda3ad437e8c812017402c4a54d559ece3db436a8d55202a13f42a387c317022f54072900ea02b1b547fe4e759e7a39d2544ca8911a93d9e72e8f6d0aba3d9a809ce531cba3d9c7b6cf6d05ae0b34806ceb519253db64bb8d55201a3db2808c675110540360a6878b0e3614842a385431fbe345c280808517aa009c01280e9069600ec21e848f090619c436d4f6d9cba05346aa85470a86394c7b68b67130e02b43b58931154a1e2c6368275060e2bbc13388c30722205419082e69edb1e2c4c38aa512621dac056801304ea0c1c57782671186299c40a82e716b60c8448e8b471cb135562a68f6d0ece1e2c8068f6d0f161d9c6aa870b0e1a1f0c27e8dd508be15bc07a80f1201f24c40098ba90f7935564988f6d0f1615346aa4fb384ea1e9a7b6c54d1eda1b547d9900d8dce1bb472e8eb51eb6320446488571afa1bf44a5897f2017))) (q (q (ReplayFast.packedGroup 6 0x258475d8b8c8b971e3472e84cf168a0b5c38d85cb0a4e006401d825b072228940e64b8d84ea130c55f83c71cda302c4ad4b458e460c1c13a802f15af31a450a8f0a95131c8c26382751cba174c4b084c31096219422e8a890c4a254a544ca5b1cba130c75d884b10ca3f4a52dc527097227b44e0c01719e5174e3c684cf027a0b642958e890c4e006c67a80ab015201d401d805f04be0d2c66844e38c4e132616b85d313d9131e13a8e5d09c625a449e87291b1a0ca417f876d0aca159c65b88d711aa1ffc3ef88c5102e132426384d719420b9414487b302921e6a271ce85098609d472e872310961f1c43688651186235422e8d330076196c2718a890b1f1e2431284b914b5138e49d8cb712b50b1e4a188a311dd095e12e84e280af000412b898112621ba402b82c715ae1bbc2b88e690b1e25a44b3867f15c63d122c7c6e900ae0b1c56b8e69002615c42c78de913812b5e56b86251d1225442c7801312d21dac4af4ad78ae2270660a89871ca625dc7e983070ed62e347b049518f160b5c1338bad0b6e04745c7458f930e394c4bb88ef0ed6163a163c93100ae1ba436a8e7f130d015e2d585ad00ae1e0401d83510ebe1aa4735405780ae15c449889611cae25dc37a86e90dde14142ae8f5b199a232442b8a45106a13a202bc5ad0b5615c4498803b1c4e0d7c4bb805712c107ee37181f9968a1b7202bc55d060e141419085e50bc61bdc37a86ef1cd6250c48e8ea30ef20acc0fc865b19c60b1c3f98057089e07ea12bc9810002095c4b08931172639744e0857115ae15c473480131bd230544a84ad79cba130c7348ad712fa302c4bf4b93912a24c44e085ab0b5a258426182750f0238b44be803b060e1c8c1a887c70ebe230c354897b1ed22e4a716c4c304ea1e0418387230aba1f1c46187410076234c6aec3511ab92b5e13a84c30e461f1c429855d09aa2a3c3ba88f493831e2c4e08e5d1c9638b24e0c9310f1615c473a8e611d12305456b8951898609d439189c1157e0f1c4ad876b12a13a2616c852d0fe939d63c585711caa398473a8ad792d2257c7a087290ed63d14666801311861264133862713fa2b5c3714e7592ee130c13a855d0e4613543e3876b10a62a3c47b4e618b5638b62d6803b064b0d447134257864a095a713c77d0d3e1d7a544ca89130d37a629680150c522f742db811b02222dea544ca8918b5368626b82849b230b04470425784ae24c24e0c72304ea130c26a89c1157d138e31386dc899b13341e48abe84af1c8c13a82571b22130c3e388c309c536464af87791279095e391827504ae3f2a3f3c7af0f661e543f38055050a0a2415f81629b17016c2af84dc981719fc6054cbb8ef213522adc30d0ab50fd62f283f497e71da46d046cd8d9a05aa393c72717e5291e3818a468d9f09cc3674083800e020a5e8c7771b212a661af8bd08ee304746c547258e4a2a6213cc771197505ee309817a808f09e402348298d7620a26dac6a11f7e3314516875d0b6236d26e7c6290a5a0d9a6dcc6a10efe1d742cb85a10ebe04746daca250c1a00ec11d86591d4611846e641fb84f607ea251c50509451bee3b586fa8d171c9c3454d218ed634821fac70707e9283e3808a0e849f1c741274da59cca3a6a2e9c78f0ba50c9e38183269b431aec0174c3b8e8a30ea6cfc0c91b7135be2f08d6e81271c1c0494b038dfe2c0a228c2b308a1365613a8f088d9b2cac3664d1f8ed6347a5f9c6ff17e514662888518948f0f2c52346338e5218ca6c9c2bf1b49364638f8f7e956b0d1455a42cf806a0b3a6c6c76d1b212f463568bd08ab3130c2ac4d8b806a38b254cc6fd153119363268d949b131e2c6c644458b3a11126c2c76d1b251a1e0f7868699c7157c67149c58e0e2712568c70515a105ee382817a9a9f04747774a218e062882128c77704a134fe3828dce98f3144c63c4d378ed634fa685c54f1b09335e13a8d36952f09cc54b40478992011a5b8c6fd16e11176283845c98d71aa47e147878b461e1a414c5ed105130d677589c6980b3bdc6844b418e0a2d025cdc7231d252d4e2628e26966f142c6f44b338972362258fc18f18c1172616f85c896330dbc100401f8b26007a58bc7451cc12c3e2488eb295bb1d145524a638e8a2d4a30ec21b0c39135613a855d0e4613545774a2385aa353a4d6c57f134b04942e0496389aa3d6a319c3290c6630d476c492989fa3684280490d92c6247a43ac52109fa3d5c27d48418dca2eac25d480d9236288c47048078eba1d84725869f0dd9200640086150c222432400c9590c2623fa3dcc94b127225fc7d988f68e8f343c0e6458f95de0fde51b8a8e817301a415b85090ed219fc261861116060f1c1fb83270b1e2d3418883130bc6179442f8867017227fc67087ae8d9f016415b87b88c8714b46da44df9352246a180c52b06cd093e194876d0602209c46488d706e6342c3a682470cb6093a1ffc8e10566037440587df01c233921bfc5db1eee15121b3c2db0e350b8e194880083f30acc13a87790e061c8c7ad8ccd163223242bd81f8858f2c7c7ad429193de1d92113c0f1023d05464038374829b1e2425c86cf0e3501be3c485270e360ffc163400180de05341b380010a3a24c400f81510f1a1c6c16689291d6a0dfa0a8c06f0002007c1b389310e4626044c289430eee0c044c38ffb0dfa) (ReplayFast.packedGroup 6 0x3b822bdc9771cca00c42bd80191112323c5e287130e1e325456581ef000e32cc45286531e0a10f435b8d19846e073264acfb702fe0d547014bc5800e00c44c48b45192a3f7c2d285a907ce2f1264ac1ef05a23edc0bf8e171e6a16942f84c8f801a2fa47cb80c914261c4c3878e170b962cac6f38d04911310fc4448b451a12152447d80c103da19641218c4185e630ce10d831e97d300347cb80c914260f9c27d891f8b5200ec0f68ea31a0a1e9610d89ac8af725dc73280310a4a0b6c3d2857b123e2624565c65b168a29667ef8571130e28fe75a8d23118627f4770498983de2294329843d1a2e1adc1218f9309f5247e03e8a588f4b10fc4448b451a1215245f788fb170203bc05284f9115e11ac1df46b38d6632023b1c03111121d8c0f78cb3114a194c0b6843d0d6e085c5c24763801a21d447d83551f2d1d0e64082d30d6730742d28e168d132894155457b801a01dc06484ff14260f9a1faca03157900c6018896087972b2c3a6405380a61cf21a0cc95151900c61a0805715862604018834107960fd44bb43cb92ee015c0188343059a0aa403183cb1cba14144c189870afa1dac5f443cb92ee00c41a083cb13020fd62ae85051cba1e2c48e898707ea09cc38e857d0ed6099c3138bfd202234821fac55d0a0a130c72e891d130e241c139871d0afa1dac15a8a4717fa129c4418b4f11de1a243df8e891fa628fc433881107e90f2e018805706860b341538fa5004e00a43348f9d1c8226d46f9862712a21e921a0c03100ae0d042bd878106921d843b1875f0b56343c3598c33043e08f44bb88d31c9e1e041a487610ae239ac1b7891f05e60bf47b4855d0a0a130c3a188c9119a215c522887f1b162a3c62584e90b8203ec1e58c96923f262c4c4891f0eea1c7c1398d808af70d0472e88d312ee39a472f855d0e72230c4fe8c8f130d0d0602b857b006225dc7348e5d00ae0d044c38e5d130224744c2857d0e3a157433f888304e62ff21a0c9771cd20a341a182cd146a3e940318447130e1574282871d0afa310442f8a45118a21ec46b873d0b82220c5178c31045e0d02647c57d1f1d30ce1668d3a97d334645b84b4b9302250c48389830c26094c38f867717d12b9e614800c931b26144c089771ab6254a116c22d1319290e4c08985130e241c3098ea493a7130c52149ad8ce63ffc4e94889887e2b9c6698f3b1e1a35c2414c239038d08b64a58993132224944878edd1052184c0bd888915790896112822f045a1142442c06b09dd21de12581f28d2736fc053455f81820bea070c2730566038456b41278abe049c2e040318d2600c44bb89870aba26044b089431ff617bc527888280631a4c72b80570a6225844a189771ca626142618505061a15ec469898315221c7c59088c9006222122bdcb4b0af500c64c289830e3e2f4446588cd1406226443f89ad006115ee4e7839f007610be61980c910ed0e7e0638f7d191d00c652289810e0639ac21787df006215ec13b839e991f00d42d68fe118d710fc1d24c338d5207b46358bbd887e19625a5c5ab186610f43538c230a9610547ff82f10ca90e7e38184e9191e0e7a217c9851306234c5a5842f177935a65c7803a968b10547ff47cb9746092c6b5804e89030aa46b482ae808b1c74139832d05662b5c5bf82990e9a120402287ca96071d3c3a583210cea2f6256bc71d04e60cb41598f668d272b5c6c28b45130e12342b886d51cba015c5818fd70d26030432d854917660bd41908c178e3a305c7234d8595ae2d1402b8cd11606261a668c43d1f323f5a605c2731afd2d1656b8057181616dc5cc8ba3022e046c08e8bb305f6092c2a4831f004e03cc0278b4498172b5c02b8b8f130e00ec5c98b0393021b544a18e771ca6260c5818b7097e709cc48e4b93972e19ac5d085f117660c3a077c14301de0c3a5c7c035018e151c2a5845f176610542b782f901ea367c5a2cb450886002c0f94b45887e07bc0064b03949e17ba56bc05715873e543be8e4b158616b401d4ac38efa3e547558760951314ac67a45cb839e072c11981988ac314b438d44e390ba2b0c1ba44c782561582127c35f1c4d015e0008057098e24c42cb85950b3215c412789810dee261c2e584e30ba71bd43778961130a254c3b485071605138e2e9801912c2254c477830708ba217c3fe801d09c6241a2e5c78d1cba149c2e58a5b17e6261252dc2d713eb18a438d424f8dee1bbc2cb8e5d0b2a16642b8824f007626344a2821f1e9e36346c2876d0e9e15942b388d5118a205c65080ff0f6e1fdc2c1424f8ae2165c72e86ef049e261c629894312c2254c3b6874f13ea1172127c5710b2e39741278eb9130e316c46b88d50ffe231440b85e50bc61bdc3778c5312862bbc1838d13194215943f3424f8a4e1e24312871b130e0ac437b894305c6093c458880b01c3038435e44c7898e26021b3c62706cd131e2638930850f149c14344c78002131c02b45cb8ba6189452d44c78b3216542cb8571098e09d472e87230b962a245c684c31096219422e8ad7168a256256bc72304ea0c1c2938ad70c52401256bc78d099e2b5c38d4b8d92d21da44b34b458ed2256a56bc2d7059a3b9c3b48ad68b971c8c2cc85950b2e15c4263878d1cba2a242e58b45171e258472e84c3171a141c76f8c0b12b12e3e6e79002968b39743918b450c52)) (q (ReplayFast.packedGroup 6 0x343c77e8233047219bc17982fb1bf215045b383a907220edc3c5898c808b3a5c022804306860b340188c1d146a021416282a704e239ac72f8bbb16ce05bc4c689870f163afc1c8838d04be0bf46fc803b1bea10d425688c9111a260434484f7092e19d44ec85f48d131c6c27d860f13310b1629088751a9a32bc01d42719f4a00a421c85f108da22944da40458062010c1668a35010a0d0c45e8851137234bc01d800d08760f742a58543018215bc232846908da125c45786af0f16099c31386e4808700c402280010ae209c436a85a900860b147e5881b1d6a1b5446189fd0d110b1675a86d5154a0b1446a868996ae261a162caa50daa231440b8e471eba196c7a885c901fe07446f9865284e31b540188045000216a42d2868908921ee4162827111561bf45e2801311c5112603e82d308911a2636a8031008a00042d485a50ae20b4401d8183054e1a24155807d0f722dd47e54689864200ec36a86890f723a8c32d87c30dfa305a359c25d03060732344c07d08931a2460e42c5928a24244788f3d058a1122319c8d5082323147e54045808600c420886d50d663ad40228571130e18cc72f8977038a293c56346338b5216942b88742808b1acc75a86d5006218cc2908411008629ec27d846312ee0f040478987158e23244468045128a244c47e894702ea21ca022ce6b09ca01125bac8c91186215c4fe8d7d16e225ec4798c55128d2b1e2ae8ac693173eb417c48dd887e23ec34a89aa8c67104402180310daa1acc75a88dd1cbe25dc4c38b750a4a18ca46eceb50daa23742b885a50b52261c3a1c98b17251ace01887430d66261a5f3c35514012f8e37286db046e09a2319c4111286290c2ae863311e2239c46f88f30c2a364a5e2c55d0c652e4e38e894112363bcc4824a7b972635346b449798a420b4442889791372353453d4b6b801a021c5b54a438aba18cc47044118822261a2e2cee50a9510462e28eb500861b540188a431cbe10442928b759cd624744a18b4184e60c3419682b3141e23143fe886d1b421cf2022c8c313fa232440580451239104675a8410958f17bc4a14a43806223742b885a50b52262c4a0891b00760cb45cb865b182d262e2ae89430e3a17bc46189fd0e9e00ec1908a0091bb2e4c46e4411882207fe4a1891d03fe23ba2e2c0310b8a1ace359897692f321441688ab30a0224a4154817f0a960d5c51280c91d9523766688d6890a30b444dc88fa8d67250c2ae88ef0c673f1c2f745c585a21aca0e2c1c51f021d3a25fc15d0391118e27d84fd08ce0f5c563441f8a22144c47341bd89f613f468b81bc8823250448d88ed065a0886139855a83ff09cc3d341c596e2104a094c421083e118c25f40819262250c48e8b41120d010e02181c501023ad46d240438102399402187bd0f22373a021c9871cca14c40188081000215c40e2804312ee3ad477088d5118a39bc288812880871e4475a8e650a4a0b6c38d8977131a183c3168043130d04a64c08ffb130a23bc4a189531e7204ac25285c48087250c4c08985166a24c45f188d711aa23743ff880b111a205c3d483290e5219fc17f863305ca247441d8a9715b62dd41598129008607fc11041c5810200c43c881c510a210447b287c28823148403e82d312f213fc208871a90a300c44c58525010221424c5c1c500360204018897910a107163c88031010200042d485a505a2296401d898d03060aac03e8019054e08ec11a82431d4619640e282190a8226b24bcc07d05a6020e0418e8e915724bc5f3897884e3249c5f38944810300c404082710a422632400c8011316242430b895489573ad472f88ab0aba12aa3e8c94112fa2f444bd42718102399413887d114852b1e0d28a3f8a96361c2a347d19cca02044c6897704e21e440188dcf0fa215c451f892504e6402a51fc8d3147d1f4627e8d4d009a323a138c0810f221abc7328031131a29643a182710ae2169470b87d1130d09c627d84fd10ea0f5c0428e17007607a40c482f304e2091252cc2d116e51f464c0894312ee26144c1890711de2dc430988d70e4a1f440b78c8d18f11c964c08725130509c6109827093730d546b6498993721ac248fc98113061bf43588ac71629222627d84fd009a122c2a544ab959e3c5c4aa446789f613f41d381bd834a152a040c1bd12ee399401880810a42247c233800d0956261c44485710b4a16a451f803b0cb63252444c91f09fa3534647807b00761d8c5a285430c9a151a3b1ccb3170a1bee10b816c895700c42908763168a356c27e8d4d0a86151c04286fa810306f44bb8e65006226244448081001a1c4c25585a50b5200ec64a865b168a296470b8efc895700c45658cb3095605b420a8fde95972d142a38543018e10f437dc64d007512ae0f784ab114a194c153843d04861ada040c031111206f44bb855d1cca3e5c0648a1307ce385c75a8987010215c45658ee1061a1bea040c0310192284c7ef8081178926260de89771cca00c42338be91312196c5a28a590af6356e2d285a91ef6348e10c816c8af713ec68b854288cf222401841bd8f2200c42bd85211b9e2dcc1688889123e00340f78c8f0b4a16a401d817d1e6a056c64a867308ce11ac0de4c959d463e4a647c4fd1a9a2e3c043491f9f2e0324509891f0192284c4e38b8f178b2ecc5a28b8500752b2e75a871d15ca) (q (ReplayFast.packedGroup 6 0x3ea253dc035007208f468782fb05e6072406083fc844324f411088e8944708d437149d992d224942c488f6936b176c7c385469333271c0f481df15cd096612c838e931b341400649298f1a133c16c813d0a5633d448fc62b03860e4246ec2d71e4d22ae16c813d1511174e48e8eb91cba3b844b0871d11ae130c13987df0ba626021f3c3e71f1d214648e89871cbe0b7c72e8531017326044b088ef12a6261413980b89053130c48b48078a9a15a45da8df90e8e0d1c1a2803b10030c8472e8f151fce196c33a8985130e1d8e3b4871d190d1d1e5da8fbb16de12aa3a1c2731a691a1e4e385431dda17c4255803b0d0e2e1410b8cb28e4b2ed42f846ed887e34245da861d1e3512b619689428957003421f8d090ad20efc45988af1fda0faa233c98f0e9911164c7874d07cf235c46a888d118a275476d43b79e2a079c30e82f88767031c2a3439f84e60acc02942e9858a031c0d68f7d00190b1601a803718d504a6063835704962ed4702404591a62d2c4c24031806201142d3800109e604a40c1877d100e3c643b041d386921d82094c5a7088a074c3858fbf0ec20d6c1ac89e902521bb20e9c03713920d741cf8dd6830700dc5c74129891e1712022c0310086011400085a50b520b14290812903a627b480641298ae20ecc01d8129130e3ad44bb8e6915ba3cdc46a88c50aba0ba2094c52108920d2c15482a709f2060c119801702521c245b242c58062011400085a90b4a010c16281d31d6a324c3c582d713da099c313852503f600643a341d38f160b3422481d2858b00c402280010b5216942b88043076600ec4bb898d076e0b141ebc51112a50ede1a588bd054e3bf411c824117790b164bb8e69154a157416282e995de24c2162ceb5118623344fe887f1e6e16fc77f8992848b016414441d38076097c1a58b64832b009c01286728093090432c4045808600c402284ad0092065429081d30ae216942d482450f163a243128017058a2dac01d81e9068a097c1798df9062a0ba457442c58b52169400480c900762cfc4c584f9158109164bb8e5f1d6a39a4469855d130e3e1469c41d38062065429080491cbe12b40228eb50086118c27d84fd1d1201ec1e083d707a6013401d8e691cd6234c006834503d20bcc17e831502da3ab40b789870e76263c464888d0bf626020cac049095a011402180310036074c2b885a50b520b143c58977095606541f3800911f60d1412f83b7048a07ec3878711156a0e446fc831705de050421b805f014e152427c8e42876f3ad433a823d05e60bf463283b687cf0f9c233800c895725dc162803b068a097c0f482f3062a05b47568bd302de07ec3078c650e4a261a233c78b019200ec4c5834504be0c5c17d823d03f61c3c38884ff072201dc0a043b79cbe3a7c4c342c59cbe3ad473488011dd23e3c46b88d911b62234501887f1dc612ac72641d3895a011402180311fbe10540b681d3000e0b141a38345032e056c178854b1252345c043852509f50b160e9800b009212b40228043058a1e2c0188fdf17760304772856f07820f9c2498485088e11b423886db0c1e25dc4c3876b1302261c48e83b70e860c4c188833f067a1ec20e9c031008a3f7c20a80490086119c1a38345007607cc0e9800d082e0f742e241d38192074c6824467809212b40228043058a1e2c0188fdf082a06b42fa8bbb001a0304772856f07820f7401d825f194a183c3888ab505fa119a3a1c9871312260a233c98112ee31941dbce6b1cbe3ad44c38df5123a232444685f70d6205d448542c5931a0126022804300620b1429083b71d121d0c27e8d4d08ce06940248bbb000e0d1c04343b780620b1425680430ec616942d483b700760d140f6866f1f4a343c014843902da195c756846b188600323b1c52109f613f41eb83d3009207bc71f803b068a1d8c3378ed505d305b45e94049801a01247cb83451b3d0b162568045008600c417482c50e8716942d4803b068a28021dbc5a90b4a1a247cb42c580623f7c20a83b7058a002c0f78cd102da0f9c0ad8ee5032e074c4c542c5858a19a47cd800c85d3011402180310e860ba2162c031058a3f7a40dc987131e247a256c03100860b5c02284ad0b4a16a440d88510a4218a43fa86af00760d1412d88ab105207a40be8d7a90532dac064824b05f605ac41448ab802a2ddc511485185ae26344f682670c4e149400c81cd039e289401d823902fa379c179481b806212b42d485a50ae2010c16b804510a214845b987f50ece25dc01d83450cde3e9433a84391ee2196c40d4851806212b42d485a500860b5c022874313da099c31388dd0a4a00640e681cf144a3e5c78247438b5216942b88977007622ac1a2866f10a23e4a256c03100860b5c02289991fbe12b43a149998062010c16b80450a4218a46a687f509fa35540d28bbb0d6f0d1c344c345007512b6018804305ae01147ef868905d3010c2568acb03de22941748653087a0d1435b4909856e2b4a455c97700760d140f68f97001a10fc4d8865910a3196c33a8e69103715744c387c39b5624723a1c98d0d131e2c133862719f117d601b8035018e0e940f9845f103912b60188d71008a010c7ef8b4519a600341dbcf9701920d1c1a28a1300750b162b78271818232d42a5404580860d0c01882cd146a021445e82a7183a01142d284f90076) (ReplayFast.packedGroup 6 0x2474139818906420d1c0e08e5f1cd6261c4b084c30fbe235c07384668383201c3434189806201bc26482d702fe2eec06380c1125206246fc802b04c240020c4c43b10a105fe018878d06860b3451a82a703123b34166834300621e341e8817f027a14a47d78df90719062611c823305f60e4409e8ca882ff0b341a180310f1a2eec1e88b81099e04f42958f4b123e02aa037c03103c21e2403785950b3206240bf85270c4a12e438d8cf31446070416e809f050e3f645da41c18c4a288c64681c082ff0624018806f0ae2078472e817f1d9a27344c38e910e3a2dcc5008b970642196c5d08b7505fa0c3a0bfc189006201bc2cc85950ae207843c486270436006401d825d044205fc5118e3d134612dc0e48257043219c20bfc25d0c4e29ec0bf83cd04ad088672e8a01064208845b64189806201bc2ca81e10f120624293862509721c6c4968cf2831300c403785950b3204a42b881e11d9a2f9c4e68e6b12c2254c4c08fc918ed04a6115803a80df078401882cf00de04a40c4820f939a2b9a0c4c1290062078403782cf1cba086c00c818906422db41e2854d041d0f1610d86270f12151c0638f8706d638f42ec825d1b45062610d86270f122eec06380c11f0e05fc01d84b3136a17745da871304c6073c10c8baa82ff097453d86dd15d22a2433841298062078403782cf02fe04a40c48321078a15344c38e5d041d0f1625980390f12150c6d7848f1c15083e4a18eb71f921db42ac418980620784037812902fe00e41ff820f05520b3c0c48bba841f1e243888713041d06260318ca905a60f14153406f8c4a01ba094c031025200ec1aa81ad177607843c483eb07ce0f447c38ca90e2617742ec82af096e14fc0c483bf1cf50f9e0bf82cf006204a401d835505a632bc4f582a700c60f160b78953139a39ac4b089810986141c1e2417f806204a40f087890c4e08ac10d806f007612cc1f380c91f0e32a42ed8ab30ad22ed40bf83bf04c63fb437143e78a8e152c5da826314cd0f465dd83b399520aa2167c1e11cba00c4668872503ce19ac5cb86530cea261c01d80c705d2151c17c83210a9a0bf4569421b8f12189c18041e19cba00c40f085710436397c75c898716d23e3a115c2d11371086e2cc859500760fa40f6822b18f231ac4d1821a84570bcc17d80c10a7a1504619822a83c30ecc0f0891d04e6261c48e8e6b1cbe3ae472e896109861f7c25688d708cd07861d98eb91cba07841908c5483c300c409483b30d5e07845dd81ad059e0f9c01c83d1001a174c2458543176a078c61445d3895e149c792831b0a7e36bc20d43e7825200ec1f38bb503be30a21f3c99918510b3e1688e59059e34bc1e8800c876700c41f3843b088a0ecc6358243043719cc10d88b3095719344c5444588762eec0d680c11be21bb461983fd1966003221dc0290ad217c2219c01505b63a3a1f3c0311d7239741f383211c2e3bb421e8569176a22cc78a86750cb6310a1f3c031025207845dd80c117020f9c2198eed087a15a45da8df118663c6a219c03b03da19bc1798d0f17790f9e293862905a2396438d82a91dda17443218ca883c33ae472e803103c215c42ca8599130e00ec38e85d307d2234c1f343e986aa19bc0f68d0f14760abc15382d31545078675c8e5d03c21abc4c38e5f1cd6234c4b0898f088a130c4a18321065a0c344d38bbb035a247446480c7148a223402282d107d20aa415383c100c605bc27785fb0a0e25521f4c2d11cb234bc006843b08660efc1d441e180621d1c0f083e907d6200468441e183c212ac63c83b318d60efc0f686730432086c4578eaf131912ae0d68bd309561a1c5b78bd91002343c5c941e1992631e41d98c6b077e07b43398219043622bc68281e0992706b45e984ab0d0e07bc5ec8bb51002343c79a4747806204a4343856b176a079c4008e170e8e06b461983fd0dda39c2400cbb503ce15ac2b4854d100210f43a38c330cad2dde6f98ba10ca908b65bb822c938335ec17982fb04263b1a29dce5f1d7224744c38eb5095a14ea1fbc3f70cb63c5446944b58f1a149c52d84cf1381096625a85cd1bf20964187802a991f2cac0158c0f187a00341e8803a964725842c488ee87ef3b144c3896111de0fdc59141c18c4a070401d86e30dca08f4620c3cd1881288e4d18a2306d5323631281c100761a54371422d9d7208b263cc56908723de44d1836b04761962115ccfd04563dd21dbc61315790ece1b58599018e0ecc1db8cca98d73a8c78a836b176a16642f84b6d92d2252c49288f7061a1b3a29dc46711aa231429d8b2316122db262ac98716ef234c4c78b769887261c5bbc71d0e9a23544628b7687a312bc1e884171e4930a617982fd0089305e49e891311ca2fa62618ab697a716641744bbd835a00e4376800d17273ab45c3c1670abf157c1fe4327864e27364e68952864f397c4c38e7d12a639ac48e89611302130c139832689931e2431384c9060200624e6c9cd13012dde75b8b8696eb1c743a78a4f170d2dce74181c496d732a417d4ae795ce261a5b2ce8111912d5e748873c9697367c0064ae792861db47524add895a24724dac9b50a561752569ce910ab31c7469243ff84d2082410982f2841f12cc5d585d5176a18741074221923a0884139894309861c742ac83ff11e12b2e10c816a95832ed46144a899866)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf4406489c7082a2ecc42743eb944e10f45a2854287d33f6c57c4183828a1adc00083e90c42060c1f5800b00022e3c7c4816d0052105455543eb80020fa4310818300022e3c01d8f891a461afa1f4c14500020dde1388347171d060e0a286b700020ddc4c38145045639a40c180c7019228943068e2109a5060e000814503060ddc115854b0a8e117c20a8bb30886213c1d381bf041d0dde0a2837701920bc40068d09168a26c21bbc1450a96151c22f843f168a15bc75180f51695060e0a28001030609c60bf8a2513d2181a115c2430d6906fe11f860c828b00040a28619037e295c11541bf828a06b4000861904e200dc01c86990062015c530860507be1214006818102b22df417d80c1037e1e2c6fc8fe30db506fe30c83ff186606fa193ca45031109c60008619045708ac193878b035a000430c8271001a0b7420a85f502fe00ec1ea825f0d3607ea115c0010c3208ac193ca8300760c3e0638bba845706b4000861904e2003416e822b074e0e942a5869b0182181c2b7823308da119436f42dd8a86151c063817f074e0032138c1ad04b209c45d0422b882a000430c86090c0a1a6c68781f3018e087e5d982f6828b000411581ad05ba051401b83e309f614042928087059a0a9c387818d1ae23fb43024145800208ac16e8e6906de0c3c72f88d3064e05145dd80ad018e00ec7c4821f03d2062c0ae82f305fa0c540b686cd05ae29fc4f9862104b619d40e689870032023c2928df509fa232446588c3119a233c03187ff113227f443f804713060ddc21285430a9a25dc4c2891d17e6254c2888b7f094a2b3c14485c70b022faa1bbc64112ee24744a98e530dd2179c2888b7f18ba267a193c00105ba06b41bb830f835a000412c8b450a8634243258f9e85bb000416e8327061e0b3a1f3c3d91bb50f46000800d1ae20f161ef89a0864f0c9c167437f85ae061412d81c6864f0b740008b4504b10b3e73482ce85bb39a4167822b138e34242f8831516de0032115c00104560b740d68b451ae20dfc01b83e3144e13ec28083270a4a021c3878aac86ff000411581ad1ae20b745a28259064e2e3c5d98d76864f10540068e210752117c2b78cdb05c207ca16ec9c70a86151c19383e305ba123c7728aaf00190c9e4e385470182031c193803b13320bcc1fe8f8906ef388427d870f04ad0c9e2a380c1018e150c4e38d09087200346f8828b87fa3e22115c22b1cca000414582cf061f2d14513428b800208ac14589871cca134a16ec039006e105c2a1428b938e1a8c6848f9e845739941158b45051508ae732822b059d0a2e14582cf89a6261a145c00104b30ba435f803a84af182430282410d6908b631081850c1108ae0d6800105d23424006822197b21a9401d420f8d6a1f720f5cc7512fd0706303818b02b23e3401d41bd93063d244c3418992c2261c73b8cbe82ff1824687860480df0f944f0800c80af123c24586048063181c2498608800300c402b859700022b0c037417d9c9600ea037c0570062165c00086c90efe1d741ac84f3003e01bc29389cf095e1a9c24785dd0a9603246df8f87086601164a1830d008901be02b80310b2e1dfc3ae80010d920d6419084f3139e01bc353848f091214ac469866d0a86152c2ee89430a9a15a45da80c905e20bb4090830d130a0efc7f687771522233c3d48e1906ee35e41238cac80df0d642cb875d06ba273c353848f0912234c336837f128615345da8985061a1ddc54888c9119e1ffc3d480b900de152a0a6c05911dd01be19082f105da01ba05ccb191b2101be1b98247043a057456d8e310515015e018806f00ae164c000406f806201bc2c9851d1b3613f40e080b90f1a05346a68d891f5e00ec1a28188829b164c27e81c10af6345c2b48bb51bf207ac1798343068a06f401d813d090a177205cc03100de164c28e84fd017205f4312814c82fb01bc018851d0b2602e46a684fd038200ec0bf8eb51b360f4c75c817d064238f44d18235041e118c116862905b634f2107c43b0e4a3c544598025186612aa0bec59309fa070401d81ad088a003435781e905e6270417e817d008907060638119177505fe43a8979010a385c7bd8167170e0bca05cc06f0062164c6cd851d0af6345c2a685690ad62ed42a581eb018e02e40de817f04362ddc107417f8a96031c29d8fb1088902e6018806f0b26366c68b854b018e14742bd8bb503d615ac2a683c1190204fc05c878916ee177472f84b3007604a41aa82f305fa261c4e68b571192223473589811f921bf42f940b9806201bc2c98d9b1a2e152c063851d0af62ed40f583c109fa3ae405c83211c2e27a41528ecf115a3cd44e6881a8173164c6cd8d170a96031c28e857b176a07ac179844505fa0114168812907ba3eda037c03100de1e340bf80b90ae216542cc81c10a4e247401d8259096a1c4455a82fd1bf215a42ef813d1645070634481c1099200ec500832683831e3448e803b12522584477858905fa0bcc46e81ed064d02e603780310f1a02e42938d891f5e06241a38345007612bc2ea85dd0a9a2ed409e83f6831337e45dd81ad03820bcc06380c10d5e19b464740b980de05fc018818901720c9c66887250cd607045cb81e1868e00ea0e0c43b1f4902e616f806f02fe062400d8e5d006214c448e840d130e1c7405c418980de05fc72e80310992) (ReplayFast.packedGroup 6 0xdc0a28a2711662d142358c35078a00320a2c595007200dc33680cb078a003461a8415176607cc682400f828a00040c1800f0c321e2434c84b300ae1b8c36d8215038d06b64b0891d154e23ba049c969124a2a9c47b404785d22df2007c183028a024c1458001008e05140c1826503be003c4698e5f0a9a15a45da8df903c60bcc190834316aa26140de89870ed2321a049c145008e1e34000818304ca077c007866d11a6397c0188057099e06340aa81590a8615342b48bb51bf2303c10e832106fa1c6c2e78093037a06b2049c969124a024c47b41ad96aa321c3b48b8d1246024c47a4047830605140d680470517150c2418dae808f060c01c8001035a1884137861f028a099400781df0a9a2ed40f1828b02b61bec1798321008d0a2e336818d02aa37bc16241ad800205140c18265001e002c0ef8039006e00c402b8181031a150c1b58a7116fa06b4174426587c6366a0d6c4af07cd003e00081450306077c01c800f04ca19b406583c5001a03240d6854b0686123c20b42658002015c2a1854b0ad2032400683df0752181424483bf0353133c3c685270842296c00b400f8002060c0a281df001e19b406583c5001a03243878889035a271c190854d008f06f44698eb91cbe1ce446189fd130e2fd43a6400f828a3ae4000818303be397c23880390062015c0b785430a9615342b48bb5015a03240068259072a0f7c1d486050cea12240d4826504de0644469866d077e05a439c821d0a4e108446488cf05e2003c49682a91286018c186804684cb15341df852708423adc13241a98c0a19d4056816f1d72397c17e82ed077e149c210800f04ca005c0c882d30e7a0aa446488cf00c6011e023898703522fdc2ac41a992860cc43f6832f130a241c75887bf057e06a40af879a84cb3ae472f8187002a1cf410cc8c90ffe085e5f982c683bf10f43518feb038f2ed42a14183828a00040e38619042e060c0058a830076031c51f4183800205140e382170f1218640c1800d05ba2b042b482191bf209940ef803b068e29a44534219828a00040e3821703060034560821903be0e941d3828a83bf186401a81df04e20bca145c2190002071c30c8145042e060c16e854d04b218140bf86090cea1a6c06382f506420d5c0c88b5504362db47488eb70ab1086600081c70c32051410b818305ba15340068ac104b21e2417e82130c3a1b7433a869b00760e9406383a717761824190835703222d5410d8ad316d9085e3478725041f079c3358652841b05540ab860704560bca0e3c1c70016051410c8e5f0002234c51f80c700763e240f4815d041a188430f87090e1e1c440b68ddf0052085c1bb84bd05e62ad46d783211d72153439c88c911861ffc4fe820f12963504492420f9da606f43a6420d801628fc063803b031607a47c4825704e2070411b82f3041a085c3c684cf02da0b5c0e6871b081e0062106c00b08be110c2a1854b0ad6031c14541c7828a086400081c70cda18840c18169001a09641068ac1005230f418a803b018e3be410742599c42366a106c20d038d083e0c1800d0c4205a4336854b0a8e0e9c5da820f03be3c7c17b420d841a000430f862100360514384870f0e22377c1bb825917021a4c7c342599776262c12c437786ee0dec5dd420d8002187c0a2845f097a0bf410c86210e121c3c3888daf1bbe2ed410682c506ee0bec1bdc40513a10dde1aa8259821e00ea0e3c219028a000412b81831c42003416e83a707aa15a45da83a5006a09c41bb866d038e1e3461e8df9171605a20e3c145176a077c2b582f30002181c33a82fd07fa071c12c82af054e0b4c6e241c7846e29ec0e382db00310dde0ef8233031e06143368169043a30f4174c2fd058b06f412cceb914de234c5aa8e5f05d23784110ceb116c108660a28001058a096430f82210e4a1c243878ddf021e00ec7c482190d7d0ba64a18987123a241c38e844484430ba41104259858a07bc0a280010e4a009412c832104e20d5c1a380c71d72151c17c854d05fa26ec10b867502b6180c6cd8b5506f50966174825904323e22162c00106ee187c0a2843b0e4a12f41628383138e3eec01d861d0d7d0b163928025006a0b145e9800d1b3e043c03087090a5617721bbc145000210ec392802507d200d41628bd3001a367c08c834700c230441bb43e984e206b41c1c00d087e00ec35288b286ef00040a2843b0e4a00941bb8b551d72079c1628bd3001a353c1908fbb0a9a0bf44dd867506f715644c3437786ee09c412c8c331be10dde1ab8bd2830703241f489c6828b00040c18619028a10cc003800b15060ddc01b869914ae00c45308605030206340ac8dff00360dac046878b0dc60e0c1be837b0e360be4594852e88bf009c5d8444590d21d32219c001030618641bb869900ae18142a583df1d190dde0c18145000218641bb43f7882a15bc0f980f71a090fae21e84448307051422f83431cd20fdc0c18d7507d6118c38789870866122c27d84d28867000431084330c0217fc24b44638002015c2a582cf07c63b9222fc3f7030600e401b814500020dac0c6840d0062188421944458d46278a219c5430a9610541788d1c881b123c2458aae87ef060c01c814500020fdc1a1840d091e015c20bc48b0fb910360c1854b01920f421f5c3eb00010fde0008145030600e401b836b07d6)) (q (ReplayFast.packedGroup 6 0x36620a1c00f00021e041a484f31bf626fa050c00f0002078c2d580a100760d6c79140a1801e078c2d580010286028401d835b037d050e01d89cf0d5a0702060c35b1bf502860b4800f03c6169c174808d0b56000401d86ad06b610bc00686050ebe0e9c3038145030a006c06080a105d9030610f8548814303045c0814308fe0282176c8d31cae260c38f82f31c8e0bf410c42e9801e078c2d5800100761ab400683d50c09078e0b4800f00020a2c16281e300761c2451542cb82d20b14000800f05160f4401d42c58002003c14580070192271c01d854b087a10d41fb428b86b6370a0f1c18b0076000400786ab0c0a0f8c0468031030229843b2832107d6015c0f18a2a81431c64050414381822e040a180a283c7234c00d87670e161c342a18e8f0a9a260c38f87391192202c0d6418b801e0004006818b04e2370c01d418b8d560f7c3024169801e1b2400085970efe032e51589ce818f063c305404788be2ecc764400f801e05a42cc80010196186402385a912a20474063803503c6062c3478f7d0fd5062e0008047019605a401a800f0b3216a4063811d0c3225440f1818b16aa03bc2b88e5f041e07045d182fb0cea0bf40ac860907ca3a244ec8e9f0ed6257c48d858911d9083e01a81f28317186400581910c0e1a3c0f941698002003c065861901de05a40c1ca83007505a60238001019618643c5800f01de05fc0b485b707c209c416281bf001905a60778a170d36097c5368ae90b9a0e3a065c00f019604740638001008e044401a81690c42092c3848711172105a600780cb0b52011c0f18b5502d2166401b85710306083c1e083e5074e2fbc20a8fff0ca219d40c5420f801e032c2cc85a90306305402381e316aa047406381691efa0004734811b0ae2181433a820f001a28ec0278ba30c9e014417e8bef0a9a08344b4897f1326256c55888551599083e21f83a91e022fba0c1c00f019616a402381e316aa047406381691efa00042cc8e69023615c40c1800d009e2e8c7d2824b00a203cc17e8439135a01845f786511bd2153453884650cea376c1e0820d12d2399c4e9420d8e3a2b943a541e3859a36a20c5cc151cd2261c38e874b064e235a0c1c169087e003c0658001008e04745f783d5075211a47d24169801e032c2d48599059d032e065800f00020df40b483eb007505a6000800f008e032c0b4837d00760df43108f8b091a12545138feb0322196445c89ad06860b341778f9082d303bc1be803a819700040c18621008e003c06587090e2205a42ca85a5059d05a601d8f890df62ad2065c001030619b406588d30c3e188472f8047001e05a473489870316003406482cf0b4a00ec4c582fd077237d20c5c009078a00ec0c58e210b6d05a600081830c4205a4336861f008e003c2c9859500760d1461e81e3001a0f941708a3a83c72ed40238001001e165401d81830cda032c004818b0c020e9c2a480c1005611bc2e680470002003c2ca803b068a1e342c9818311a6187c310801b0c1e15c4165871111562d544c28ab507220bf412389d90ed22344708418b868a0b841d48541086e20720c1c001001e03bc138803b028a28ec0ef817f008e060c0058f8903160bec179853d0a8237e433686fb05ae0734203806f0776164c260846e8307000400780ef04e200ec0a28a3b02fe0a2c71082f30002051451d800f008e133c5518e5f0ae20bf477a8b5513b23b9c3b48ec111862e9c4c14047801e0004023861901de060c0058a8300761664063811d17463df45d9845f1551060e000800f008e186407781830d1e083c72080c103c6166417641e9922e20a427441e384e2078c01d41838002003c02387710c3203bc1388183001a00ec0dfc1451475060e30c80ef04e2002401d828b0d3605140ef878918821b72077c491092a1812023c047001e15c400080ef03061c440df85a9018e04746d48f7d06f506fe000800f008e03bc0c186210ae200ec7c481e906fa1bec1798e1706ee3b4c4c34183830600d4063811d1efa1ad40e0418384e200ec7c481e906fa157c10640ef8002011c007818305e203bc1be803b018e0ba4006843f17de2d1432880cb0bfa22ba077c2f10306003c33680cb0ee2000430f86210036011c00785b7007606fc27a8e2109f20324027871101de262c07980a900c106fe0df800085e30004023800f05e2285c1bec6bf0d4a07b432c85410f4a262a178c00f0b32164c0008183008e15c401d82f10c020dec3888355054d0dee72f8eb916aa3a521bbce5f1d723a52178c183000219b406581bf808e003c17081bf14763af417d41bf845606fa145c5b71c4205fa0c1c183008e003c000828b05e216dc0bf82711f2e3882178c28b0306003c06382ed823a0ba4006843f17de2ecc17a42e9823604743e542dd9d6e1cf2162c5b718c205fa145c183008e003c0008257051600d45cc814504e228ec710428b808e003c01d80c7023a07ce43b82fa83070004023800f0b3209c450b818303c71a940f68659147632d20c1c001008e003c2cc82710b2600ec0a28a3b0306101468d8ef48307397c00785931d7215c45aa81831d820bf417941df846e08cc3034183918627f47314145847208f430340478002003c24a84910c0a187c31085a51f1600e401b814507d606341b58046828b00040078491092a181424685950072) (ReplayFast.packedGroup 6 0xe3c4c2804f000236e40238597071e1dfc3ae86750c1e1884469840711523cfa181c04712610bbe33588b70db90a7e57f8fa6852b0d643b042918cc61f0210fc2ff188e1f9a0dfc6ad0eb9013e027876700020ba40a8803b0b5a087c1c78e5682a31d9c6758dfb0d5a395c24189d6819f04cc7e240bd926624ba027c3f70002013c350875d0f0238dc1c78047085e033c2508d4b017a151c27e81510e2a181a05ec047085e0fdc000804f1c6e1a843ae8781071e033c25080bd0c3e181c2a38151882a2d146388652819f0c0c21e8a271fc606fa05ec3f70002013c350875d008e38dc60280bd07ca1c2430240bd808e000417487810521013e00083f7009e02f42798363099a00041fb804f017a0d8c34b891d09e61d8410f80471262250c1d2832304f602b423189fb09f6018c03d8715080e1824404816f16320a5205ec001053e187c023804f043e0fdc05e876106c21d7434b8943022a0c8477d8d7508c610746ed8609002a05bc2038151019e1dec59a8809163a339460d429f809e0fdc05e8761022a0a7c2a68546853f00041fb80bd0eba1a5c027876106c219d448e8047126209ec10f8943022a0c842f684630a961094203880905fe0acc137829702de0e54304426f91a619d43748b1d088a2fb205ec37d0eae02f43be804f008e00041fb8d711aea0a7c13742ed9702029214fc037053e0f446d68a3e853f187c1ea817d1bb509be3be83f71aea35c405e804f043e00dc023800104de28fc056894311a60ee2137c61f0efa0f5420d852d080e20944a1897705de24c205ec37d0eae1df4027821f006e011c000842f07ee35c414f826f0a9a151c5f780bd055b0e9c1f2426f87ee35c433a8c15009e087c01b8047000210bc4a182ad017a28fc2a58547086e101c2b787cf01e2047c03180791dae234c1378609030e0dea137c8d31792188417640bd8cda044c06280bd15fa0c6400683a9089e00ac137862113290ab6027821f0cea234c4a1800107ee180c2318113055a0b441bd8984853f1df4027821f008e0fdc14f854d1ea2151c05683a587fa250a14fc77d06fa24743ab804f043e00dc023800107ee0e94498894307fa02b4231854b0a8e101c4048a3f086e09ec191856f0c1203c40b7811f00c60fa414f43fd91a638a448e43a586fa19d43be804f043e011c00083958c42250c4698bc905da26121bec04f07ee0d8e3b28361006e00041ca83a4809f013c000842f07ee02fe515803a80eb187c530404f808e10bc29d878106c61d5c3be800107ee35c41e2804f0a9a150c05f840d13e1013e000842f07ee35c41e2877d1aea011c29d878106c61d5c498853d155e02fc01d8497001a10d429f856f01ea013c15280750c1618841fe8825060e119205fc66d008e151c2a1803b001a10d405f802b06fa0c64137437d808e0004310841684df09bc1be453d808e1df449883f711a614ec1908463015a38aa29dc001085e0fdc52f87648a53016402944f38232045423189fa899b387c70389fb15fa371c710447d82b20642181ce251c6d0bae3d987af0f3611f403581a283ab1e543cd87af0fb6075418180b705d5130634b87850eb9105e3b28361082e308a23ec7bb0f2a01ac23e44bd926a0c8c49044af93362472256c181006110be00083f7008e10ba255c7071b0110be01a86ad1b861d741af83510e1210ba24dcd731c650fde2d585ad07ee00ea0e0c62103810fde1fb80010f0233aa1fbc3f70d3e000471384838c32365a1fbc985008e00042d38bfb0d5a15c4241861f12620fdc6cc8943123a258419187070c0e3ac40b782ff08a1120e4a9893112ee12947298ccc88df06146e443f78c420fda1dfc623077d119e0c38dea88c7118c2a54465930a25dc47789071d6222844a1446389160e9c51f445385aa2eba227c4370019111638f864113b63b02219c4330c8d048e0918bd6887f114c22785be835b24744cd81ac83cb34242a18547087202f45d081e48613178c266425186122c1c128443b818a28fa219c6ef0c8910be3b2829104e1105e3b2841706be061c01d848b0c15105e1fb8362880f234c4628fcc87fb231478143f78d5a126a1e2c3c500750fae0998b1087d31c1c4b043d19baa110c51f802717a90efe0c2860a877324747148930874b1d9408a8a3f0a960e7e1d38604872b00d43b28115147e152c00583a70fb90bb653782ed1196280c55e890685231aac148415182a225221c7c69713ad0dee1bd88a9118a2a421c1c35f1bf50df60fb8e5086f729bc79f437799ae24c2193c2bf11bd0c3e186839e85e300ec6878d18819f257c48d892f11da1f44067837485df23bc6c1891c82a323d4491897d12ce24dc0a88d82858b0b1437c829c85db3d6439f42e98b5628aa165c21f00750b161e3870302ea0af403487ad1a7d087e3c085ad19d9078e07780570a950706352849a837f1a8c7f3418b87ca05fa0bec18705a235445ae4169924e24444e288e28287015c1d3817e819318840c382d11b9218244f48b5c814324ac7458911156e238a023c00f008e16b41ae830e808f003c023877d1f2a05f2023c00f0002050c0b480a106b206fc0c5800901920b1417a85ab007610bc02341bf86b206346e58d3b0c0e1c5c3af418b801e050c05083590002062c16585ab007637f438b8dfa8317050c050800f0002062c2d5803b0d5a))) (q (q (ReplayFast.packedGroup 6 0x24721cfc01f001e1ef20a1c143073e0fda247c3e10c09050e24786b51fe600d40a1498d803e261a065c0cb0ec1065e11f8196931709cc15f870101b925ee46387a58f4a2c224b9c3371729256654688ee926f00dc09b859f1bbd23d64b9895911ea24dc28a87a2864f25ec19388e492f70b0c16088fc92f316bc6de48bb91763d6a4b3cadf1525257e4a08a8d11c9256e20f8976929325244bd46cd8e421b324aac8e51c4624fa4a4c8f316a625c249ac9350d6a00dc589493597be2922499ccc50d422c6c08e83a50d0e2f342488aae925315c452643c3878e0f0c214492786460e6a488c29505a60d64154811b1601203648b84cb12310c2e735830b10d91dce59a8913123624443b9880c8887110c492469f80760e9434f89d68d27260449889610e0609d43494923926203ac17a407f80fe0032490c701130d0c2e18589350e5e25c2071c0e312d902060408980923f090411986dc9213148430f88e387b632f424a874691bb1e0469448d1827a1e3c1c942f78e422314435873d0a6e0bf405682f6914322843af48bf84be38e23c3cd110f0e22fa271c4e30c09048e2e081230b7d22fe2d0803a916f076c60048ad9ac2358c59845198ae61462453c11d074922262d08888914312541d2489f8cc63002444c5a3007521f62488b6290ef002c6044875993e1ce242ac55512d919c601b8670873709ec1cd8bb881272324461880b13fa1d4c04944418ca61964230844090a31d743af8b3b1e1d213e27484ef0ae622fa1aac355140920e62728e4f130a254c4c088ef130624741e383fb00d22c32418c4c512d920764c288db10fe206e5678952900f0be4179811506d5200633f8cd88fdb24f448984a711c91fae4af88ed151e270c55b47e5945a1f923f3ca2d139e1f963b08dfb16711f7643e85be8fa31dac2bb8daa8f9709cc48441b18a1206c462547c19cbe3e3a241cb8109051eb66e087a5946e2a2a3cec1ef05f119062a88c9f16f113462f184d085e3380c01a82f082cb05943208f348ef70f843b8c4fb0b361d1e27f85f109f51cfe077817e8e57261c392cc2b12ed1c761a382f283e3070401d41e183e208ec0f0438b9c4218147f6825686db1c741b6838b04b606cc30380310d690db6087836d04e11c761c9838d036633c4303471797ca1d2a38ac11d1659116e34780270cd21b7c22d8bce8deb19a425b86da8ddf0b64263c5250e3510f6292807d09fe309c27e42e7942610f42d2854301d61a8c51388ad1fae3ffa0fec3d91795054e390881910de232417382e50a6a1d040a983a1089a07f4600426b92ee2ffc2634209841209aa06dc57716fe08bc06d453984fa09fc3cd842d0a711bb64a5801f127d119e1af836108ce00ea117c74b045e1d3a374c6190c4200ba16ac2d514311b3625287750aa23762364c7870efe357435bc03b0b42357a357c4c50b0e1f92353c5870f391a6e3c6871a8d2715ec3e387fb12861a2617f82c68103202c040468793de1d7c24a87608ce300e41b5464f8a1a132c57a464d802a20c2323c011020d19163958c1e842b085413646418412072230ecc5d19b917fe2a784c5140d0b1637f8c850b0e304a14ec2c50dea0a722fec62714110c162938625060917d607b856c84d307ec1348e0a80ef01ec03b8183001907e626681df0d3607e22f8c4f9023605fa2f3c5210bb70f6c30f84fb01de05fc08d84fe8ba737745ed44e39ba6182222ac8d70ea51056492896911ee252c49c850909c51036679803717ba04fe2ea85dd01e204fa140c4930841037e3c6852714b5008e46289ff0e421314549873909b6081c06f84550f5e008c44f8281081a1054436440d93fe136c22a8c7d081a1e522e7c57d0ae6249400f89188b931e046ae8d6119dd16ce6818a208b5b2384489850905c601640b48a8b008e2462134c4bb005209a22d5c987003e25b22d3c2fd041907660ec82e4898f250c47784c71e05165e4fe8a5c8b130e8c53c45818b0e32fa2bdcc69003e0df22b5c32105e615a229ec3e51bfe00e429e456998ce172478e455f8eda249a2a4c8bf12b915063a6874b01c62464196893e8a7b1a64705453b91d2257c56a893c89e71db449e44cd83be29b2250c59f0a3a13f204ccd470131125e66b8ba50fe5120e1258d6b05e9113e48d85771231104e61d84130e02248c48989110cf21d42221c42f123510d65ac8f1d0e9910be47089131072244220dc0690e0e14346244417984a0aac154859f0b36289220ac5e70ccd103613b86670bd221b20bec62102f90ff648b892b1c5224f21fbc05708850126638804887d3046c1d243b9839a072c130816a874b16cc00f85b6872b0df446384dc86fb1314261895c86f731244b04373918e3cba1b1c489092a1772174c0771c35067618682530eee27dc1b940dd861a0cb42f780dd119e1ffc40587a90506067435e42cb85820c342aa88128533202c06e426f9a6624420dfc01f0b4a13d412b404f803e013a07ec0fd01f60a62027c5a507b6095a00fc04f0b2e00041c78985037e007c3bb8942803f06fc02785970efe1d7400082e91fd2007a0dfc04f0b2e1dfc00082e9037e0b2a00fc04f008e165c0008db906c61b243bf81bf09420c0c3ae832105d20e3c2f6801f147e152c231800b084a1824203816f032220241808b35060e09bc48e8201052d0d8e02785970002) (ReplayFast.packedGroup 6 0xf5400680bd0b3237a2025c0010c42024c2378a33003e003c000862100620b6c02681150076012c0378093003e295c050404b8c420b6c29583010b2a015c0f185431baa012c2e880a4822b00c416d80010c42007c01b81150a56086c09a859904ae118c08982ec822b007c00080310192024c0268621001e007c050cc150c0a0f0436a8b550822217c0c44093809a00c4000801f001e392433a80930436277c05080b90193149403d8c9081731b545aa89870c6610d2050c2db00f226da049c00102fa013401882db0002188400f800f00de14ac4c38089803e3ae4724808716aa10d420388d4810f164c3bd8a1f04ca0f42037c01f0f22131c167404d80620004310801f001e133c02685250dde261c4f6817d0ece234c48e806f0cea021c2b884fb09fa02841f083d0810f1c045df8dab11aa3d444628d3280df0004310804d0062013c0be852513da007c2478607077606040c280890715013e4848a28809b00c402680010c42133c037404d8002188426782db003e1e2c1338cf912a2150c2a3849f14ce3f7401d811505a900c60008621003e00c402682d70f16099c24f804f010e037c4a88cf90a8e150c5b38a670722045401d408793da1324297404f8002127c0be82670f160b5c4f686210a3a148452b8cf9003200ec0fd85fd0b52180c7728546809b00c4000804f0172013465e8e010b52277a026c001009e05f40188621009a0974049804d0032021c0dd803104ba007c007826303ea02e40ad404d803202e4000804f02fa00c431081cd0392013400584ad030616a4062c01f001e1c4c1e884fc809b00040b58acb0052031428e8593143e013412c40c58562007c0078569166a392436a87b91f9621043b988c50e32283a05cc001009e05f401886210302061404940878002013c0be80310c42097404381cb0302024e000801f001e022452b8e210e8e147436a87bc810f00c400f800f0002013c0be85690c4239240d98dc90cea1b4438d851d0daa1ee47e588c3119e25dc4fe87a9085e1c043a6404f8002188400f800f1c92013c00c808705a2061c0cf8a8510ee08440b540878ad22d544c38087166a250c05c88ef123a0c3402c88a3138a125c3ff8965016224aa043c55f09e61db418388e50d9e244a027c98d1d22263401880010c42007c0078e490f7a149c3c484b90e3605f45aa804f0cea277c21a859911aa1754462854d1eb9013e30381b70dc500c6027803111a6007c0078987128606f45fb86851261013e0188093009e00041cf851d0b26287c026c265009900c602780070002188400f800f05ae00c4043806f018a03240e7837f003200ec2d48cbc81930b5c00380010c42379c0b5802500c2367413881410711021e16b86210f1a037c00c817d010e073a062c093009e000431085a507c6383c050403184b600c43c6804f0002188400f817d01120b3a050c01f130e247438088d30002003c72483e300ae181477286750a8a15347538c868113022401d8c6101de0312044c5a9017900c612d82d70126013c0008621003e003c724871b02fa0224064852f09be0bf40508d711aea02f401d83d9006206e420e40c9837e02f401d8c61018b015c2e240bd801200dc21d40a181de16dc08e81110719022616b86210e36002400f80df0a3a0222049c04f0012001c0008621003e003c3b38e691d720b5c06f817d0e36006428e8087039e022604480ef161e095a044c261176a037c004862102d2151c02b80c50315021e6f3836c809f0004310801f009e050c043806f014218146e483a3030a0f1476680890ece3ae416b81b48113007c007804f001600040508dc9030a07dc043806f1d9a392404486210c0a261c1d183c5028619b446980bd0192024c3c681b5826e05a426c83908193234c33680010c42013c0a1801f010e01bc005808901423724724800f0c0a0f544c381851d9a07dc05e80190192073c12381690ad2315c4d380b9160e21620b4c261038d032659a86211c9205746f380c918ae1e341b640c9934e0c3405c8aea817b007c00782d7036a06dc18c8569043a2ed42a280ad07fa38ac0b440a1803e0004027808700de02245aa800f166a234c3108e490cea0284116818503be0f5400c8987039a072415882d702ba3ae421a88d711aa1ffc46289a71fe9028600086210286007c0078ecd0d6a00dc4f240898002188400f80c9146600dc01a86b4810f002c3108e21091e08b43048187126901be00f82ce809f00044698621003e003c724800d095a06044f086070d6a08dc1158035009e01bc734808707b6022457e84df05fa028416b838916ce28fa050cb3512860c1c05e4087803e39a40008621095a060430386b5046e003c21b406f800200340c0862100de14744f98a1f0032021c16881cc80df0004310800d0302181c33a84ad003e003c037808901be2bf475c8987012715a45aa874d11aa231469981691255013e0008621001a12b400f81810c0e1ad401a822b0cea234c0078e490ae2013c2c9806f0112037c57e8eb9082a104c2b48b5511ae024c5228d330141013e0008621095a007c0c086070d6a00d411b800f1cd216dc02784378032073416b87bc8287007c21b814289bf261c5aa88d3131e39cc39d88c313fa19e42be81eb09be24ba33cc91712ca24ac7a08679150d263e7438bbe882b15ec20a43f796b6)) (q (ReplayFast.packedGroup 6 0x53c041891d036627b41b389430efa00044188ad7130d020e0a78041000225b42aa81710106250c186829e810705c47e4898705a600044b68041130239ac46989ed1d1227344a980830d5e25820b8c2d30082234c3be836702e10a7e4c38fc90eda08342b88c2501c506ce483838b029e260473589830e3e234c48e84f702ea0b644a18bf30316261c00f877d12da20c43e3829f118615541908b430ec2389c44489768317250c48e8add0315068600f883081070104469807d02d6006c041416b84360d9c3be8410829f260437e8895130d01064c08e6b1306197c330871f0a0614ac292852d12ee394c4b0800112a60e1438184c3078e25b426384ad13a6217c431804113fe21ac4478d430a6a05ac318814f0bf505c6469877d02e2183c2b089cc82e300044b685551062260473589070716260c38f83bb02de05c40d085030a5614942968bff098e25844a9885f18ee21ac3188534834334ec49888d30efa000441889811cd6260c32f866103661c6c4a188950c4a0aac13a8fab12a6018c03e8aff0ff6258442f821f0a0e06821ddc8d30efa000441889811cd6260c1dd81b30e36250c44a86251222254c4988cbb04ea25dc57f859d11162a6c4b043bb8a0614ac292852d17fe25841dd895289ef000441889811cd6241c1c5898311a624740ba84f7130e1df428785030a5614942968bff12c2254c4e683ba8a1f1c1438d8bf30c1e2bfc14f888b06422b647c144f7930224743828001106239ac48389830e3e234c73e84f71d122734568888b17e621b227bc907123a00044b685551316250a278c01f008e003c74d43858afa26345ff41b18f1e277c63f84de835706ac469878f0cb6133c47781b112a6037c6c48ccf097202c43728931070a2e8a0d8c8d300b225841f784c90716241c00880b112620334023898717ee25b4071855503621eac031891d059a28d2058c9070716258426185091306197c330871f0f460c1c13a896d003a204c00f87fb0ffe1ccc2b3898717ee1e6450d8849016106ae469878f0cb613c428783e307c20f6c26f8137094201ec08c84f711de17742ec84b70e360ac475480c500b225b42b685f50356248a287c65b11a613c46cd44f393be123c74e44f18f1e166c2cf84df93be00ec12f86dc89b30f841f1808503063a72269c4ff09f601ec39f407787c20f8c03b44c18cc21ec2256cc1506fa212c43284c68717241c26084ad11a6196c15a891d0f160e2c30c8b4713be1b6c6cc8605090a00ea1c5c4ad0982234c48382b5123a3a244a9801b087a2734000896d06fa260c4b089810a0e0f1c1c581b3130d131e5ff8fd2887b2b1463781b30879130648382bf128512b647782c3120d126e3c286970db6121c26040cd8f0a1a5c6944007819a044c00340cd9ea6044c06644978d1e04041778c7088df162c198874e88c70c34549444591c628a21a5c34b080910ee25c878f099a277c53042c9830e29fc1648d50886f01644bd44339b6a33141a78932885f0b3434d4429891a229a20eca111b2e0e3a20bc3db0b2613ea20ac54f0a31084610881f688271c0c5b888d7148a22342788a5310e5041e2a8857315e62cda033c50f078e132c381883d10be13bc2c28067020d01fe0c6807e84831dfc1668787069e3f3c12082a688230b4c08a852500fa307400084ff184a124408e85b4804727fc0118a8a87f334cc64c80fe866710cc324867d0cf62a520ecc27b0f361e5c3df833303b10fc61f883f909b5101e41884dc87fb214c26e409981321372175c70705d50f46379853883ab1cb40ea421f84ea087a06ec2b501b9038638280e083170acc0c543cb8c5a11121e2c36f0d110a7e382829e87873da4269421589ca08521ddc70307850e7e3a287c087171784353437f9d423cda0e2cea103890db638083ca833b0afc0ce431980161622184c703061109463bb825085db1bf440042e78e0225ca16ac6ff0b01083e061820e824f144c09342cf8b32332a15cc5051a3d02ee37f8cd88087007c021405f8d421942006c0bb0019017602e800c8013002402f40cd80120332003c00701990236003808c85330d8451242638aaa240a12ec555127d096e2a789a484b316b448b425792ba25a447480590f5907d647388ed03ea30ba119c4c5127d08b65af8aa084572a7c55e893a843b241415c8940842b393c4868f4309da10a403488e68423358c1b086b684031dfc0fb835d06b61ada0fbc77f0ec21d7c354888883eb23b42bb88ea83e315744bf41e38aba2a320e4c93911ee243c161805919ad071e528874a837f00ec3518a60837701f420b41b58aa21f420d9c2d90f020d3c15387610ebe2d1c24a8d0e83170a6467241899a760d643bf87610ebe168c2d08d0e82d714dc29a80d3073226ba0b4c57d0ed6214c4ff885713fa286c43c8b51169e08bc66e41438a5a187c38d414194720a0a08ac2d30a4a30944cb8141117a04520a0c525132e0f8c612811d0891045671084f915f902f608e827081730004064800f05ce07c2050c1cf03962084119826d042a00a432b8dcd0935024e43b83b88113277c305406f959605ac0148840809b080447082c11225012e48d85cf122d003e00080310096003c33a846f00dd003e00086210062012c027801f0a5a261c0be804d001e392405c821b011101be310804f003e298430386050302) (q (ReplayFast.packedGroup 6 0x60e54c8bde818f031c0c1818b010a0abc0c38601055200d41f1802301120fbc46982cd09421c34134418b8306031c4698b1f055e186426c4183818e0f8c0c1803b06ae083c04284a08307008c0c786070c32234a0afc03112610336152860c818f234c01186190c09008e46989df004625840428697130e045447784a112ee00c4498835705520b345e289428047234c34b898713be008c0b48e91018d008e4698697130e1bfc33a808912ee1dac441850b11aa25dc46986bb09e21574011896c818f234c34b89870dfe13944ef8675011205a44a1830d02fa02c61f7801b016201e429582d3026a02a2058c8ef016224c4023896d01c61554106408991a6022434c81fd12a502264a98183031625840af88d30c3602241ea860502fe19d434b89870dfe031c4bb8c6d110624c446a8357118a0aa41668ac6818f0c1410f80168113234c4a9861b019a02244ef80c7007502260af8089002e06cc4698305041f24c401889768367234c30d8aad06ae083a044c8d3030602247b1818b12c2057c469861b1c1a08d44a189770ef206cc1b089870dfe3a6a0d9c9df167902260448e170551022630d8aad01120abc0c7820f007502261508357011103364a988d3019a087c0d9423591a6087e3c482d3028506ce0c188d30c3625dc16982a9006209c41ab8930819b0f044a988ef0366062c4b080cd12ed078e26585511d8613a2066c0311262392428688d3008e130c2ae81e312da214c42b8a4111920b545a18987019a250a0d9c15f002e234c32d84b90366163c293878900760ec40888e3b077906ce469815f002e12e42938789053d060e0c5815f11a6186c32d81b307820f641ea821f1286060c4778017046a163c29384b90f1221f414fc3b114e2175211ace4900c625844bb850d006224c4023896d0ae6132c2a88ec309d5060e03c81830f3d087e0d983d507b2234c30d865b1c1a1e2c16684df00fe0a9a0d9c063031625840af88d30c3606cc03c88ef002e181433a8697130e397c37f830512ee1dac28682c509e225b20d9c8d313be2f2a0c5c8d30c360f6c556818b010a13ca0c5c3db0a4213fa0afc65b11a60b440c38ded0c362d744db81190076277c11a86b3077e102c36f404381ea15ba018c8d300861864000896d11a6010c30c862512a600c41c585110f46033e02088ee8087010c4a18031071616ec06788ef02be007c4b682c9069a254a0afc5bb0062010c4a180cf11de0e2c183827505be2f244c3876b0aba14a2067c8d30f160e2c37789610366234c3c586ef12c2196c00f896d053e126c26f86971955010e018838b120e0c1c13a85bb11a60b7c5e48779008625b42a889f902822324461820502be1ffc41589830cbe033c0c5821f085a14d42b8838f0e55033e13a80410789010e01882750b76007c4c38c6d0dfe1c044b0891d06de16ec02187a7022a23ba018c0cf130e0e0c4b0803112860b9c007896c8063033c4c3838312c21dac46986270cb6099c3c589ed0dde1b942818499006215744b685771999033e469862704ea196c16f8bc9003e1df44b6855105d61de44a1826718c62eac1928697007639ac44a8353098a0d0406788ee85d7007c4b688d30efa189c32d82eb1286318c34b8e6b112a131426a42eb803e25b4469877d0c4e0c1c13a82df05ce25841dd8707123a05f444a42e785ce0bac16088ee8777007c4b689f9118620ac464855111a6196c5e484cb0ae61f7c29a8e6b0c6a1a5c53586dd194e05bc123891d097a11421c1c5bb0ed6396c37f8e5311a6189c183865b041a363433a89430f16318a175c2eb12a60b9c477834d8a2e1e8a173c8d30a4a05ac1b3891d0efa0b9c4c342eb91a6189c2a8830704ea0b7c5e485210592250c3bc805300b223bc6e7816b088a1df448e8eb51cd62d044c342c991a63a2447785130f450a7e4bb8551060e09d446982df09960a7c16489531d12204c47742c984ea132c4c18981166e1c0c322885e853f39ac4bb8bc912861de46a489628367261c37f8c6c836318643be83830d2e0e3c50886db06c2121c01d4169806a234c30c80db059a0d341648b4705520a9c47780851952063405881f31261036e06d88ef05b2020a06dc14f12ee24740b489530a22234c5f9818b1ca6260c330871f00b20adc546885310b627fc4fe880510f20a1439a83071262033402389871242036c4b6418b92ee1bac418801f18ca13c20b4c14f1ca6234c4bb8e890bce23bc4b08385094d053e469865b029e18640d581b0829f260c38f88d31cd6260402088ef000225b4418855500b2053c48e8bf30e0a1f1c4298a8b09c2140c75483ab13da12e400b83b0829f234c166814f199e13244e6414f800225b42aa8831008223bc4c08e6b0b76234c1668ccf12a63aa412089871f921abc53b89ed0716241c02c87a300221374498885b146a1f546584083923a234c0208619011e260c32f866117e6020c281852b0a4a14b44bb8e5312c2254c1c2814f12861e2c0b4876b130e05c634b841c82d31c1c2618e5312ee234c30c89830e3e1aec278896d0046217c43c8cbf0b7e0f041f8860502d21a5c4c3414f8e0e130c38f82b30ef22d0c67188c91016291462687df00da17a4175408391a6247430c871b0ece1df43c4878b130e394c4a18eb70e02262c0c58add120e05bc2ac86751b9101064698e6b0082) (ReplayFast.packedGroup 6 0x5a653a85e10efe1474295852703ee39240b485ed0e8a147429582410d2505a62f087450af6140c59a87030bda212c4328de50429057e0ba892681b71dfc7ca80da820f37ec06dc8890ec103063bf80cb01822222067c93101631d145fb802e810f188451940838aa2132c32086391afd00c6018816911dd00c60418031130e144c28489770b3a2582018c031123a021c4a1876d01b61bf404185031c92008c735850916822582018c7450106140c018895311a61894011865b0a2625dc3c484b90b1e1c6c36d892d0d72124c1824083811e00c44a988d30c4a008c32d80830162148406787890972163c38d86e50db636dc14086b8819f021c4a18083130e1db4011800112da392421b40b1810e250c04189870eda008c000896d1c92234c0588789086d02c604389430106261c3b68023000225b4047803112a6234c724865b086e189425c85270161020e047803112a6234c31280871286008c32d877d01061de44bb84b90a4e1674058c6e50e3636dc2064083804600044b685551c92021c4a180590f4901062cf8c9a806301044b6803102d2131448e808712860c3447780db1c92008c7358082812f340439e40678efa3e544bc8b2e806300c40334089804e12dc2348228806301044b6803112c2392404389430a06149428e88ef12ee1de421b4067806225841f788d300ce05ac61282d300fa265c00d80a9092204442244067808225b401889611c92021c4a188ef00b2155428a8a8b10ae23245a185ef12ee16744c34031806225b4020c023000100c6018891d01b6021c4a180230082241c14e80ce808301044bb84cb0062247406d83c70e0639240118e6b11a6086c4778b4d1ed6217a020c0db078e1c0c7248087128608d42be85730b5500c628380db078e1c0c04389430046019c168804111de0b040188977001e25b402c85550f46274c4988587011100c606d898300ce0b4428383c709ca021c4a185bb0ef200c41c28413130d00c6018893101b60f1c3818e49010e250c469801f0efa0d644b68de5046902260c4898680cf141c06d87031c920fbc0438943004639ac46986bb120e2734044817302d223bc0088983012e02c44bb8107130e007c4b684cb00ce21b413a89311f2a222414a4107878e1ac43b689891122223c198884311b2163432340b1810e250c06d80231cd61de4095810712da007c4c38fc90b65025e06d80231cd6234c3be8789130e3f242d989768113008c2838e490112033c01183ef139a0e2c48380db078e1c0c73585f711261fc444888430fa6222c4628087128602c446986bb00220dc404b81af08ea260c12484c10c8e158c5a1408981b60f1c01183ef139a1c0c73585f71122219422e40878316021c4c38023000225b4262855502be234c3c58e4901b639ac2dd8031126223747ca834903a61a74044869f12c20fa408b85050e06120448e84a704e623bc55f8e891a19021e011800112da13142aa815f010e036c0a78977130601045b889bd12b1057e011815f130e00044b685770315057e0af818b829e25da0afc8d30ae21e2c0e9815e82d3008c02040db80462602043c0230082021c4774089864a25e46774087804600044b684c50e6a1cc4399876711a6053c4bb876b130e00c4546893110a6216c46e8b3b0692074c4158805092a379429b8743007602b448e811b0901020e3828273142a1d0a011c8d30c32020c34b89df130e008c3b5876d12ee06ac4a140238046022406d8087001e241c46980830d2e261c01188691239036e0438023123a234c0418697130e19d44d48302810f008c4b680870113036c4a140878046247446980830d2e261c38086751c920cb43a688d5118a118a041c8d301061e244bb878b12861d9c011891d0112261c38084f1158e25b42cb88c28107008c48e8089130e1c0446986190cb61b7436d82470932021c498816912ee1dac0c5860702de020c38d82d912862b7418684508107008c38980828317261c47789770366254c28b818b031d06ce4bb876b0046247438085e712c213c44638e5b094d062e69b887b030f215c5a94169810e24c446986190cb61b7412386db0112261c25c804712a625b42aa816911de145402c8a8b10ae23242f7814f128505a64698023123a02244c387010c32133c4a18add0c0e1db41868168810f234c30c865b0dba091c36d8023123a02244c38701066e00c44bb84b912a60c1c04388ef099e250c303876d02d305bc228408791a60c1c16f8619004624743678515056e25843d1851d010e25b2044c8d30c32196c3be86db011225dc0af877d0196121c428408991a6186432d877d0dba077c04440c78f062cec044c8890eb9008e04482cd0696022401188d30cb618643c586db0c0a12140b4803a8163197c4c1408983160e2c0c3898712861db406389610dfe397c011808911a6196c30c830d0366366401d81fd12620ca463682750f121b7412384c310b202c441387df0c5e260a0fec1b311a61864011808907de031c0c581fd1b3200ec005865b043d0a7e2aa89d2846b142c0f1421f86ae18646cc83ff03e61b74089820f8e1a0aa20fec61907ca18120d9c8d30c32008c30288d30c32062c4a180c712c2061c4c386ff1cbe02241f783c107be14f43c489771cb631b428581e3036324c40c7c04712d9062e0118ca711a5061e469865b0361))))) (q (q (q (ReplayFast.packedGroup 6 0x1eec66f418598b219d40d081ad130e05ce3c081078ebe365c3ae4097840206b404b810705b2179c16b8a6f056217b44c28c590cea26344ad898712da2374498818f031605cc33e867b035e23ba083c1ad034219d451481a1035a025c33a848f18b2261c3c0871b0c0a2c3c53e409798b2261c04b81a103b606b433a860507c630fc3038e49003e008c08c8bdf0be2061400d81d9020e02a20ecc8c703b1046630283e309fa1d9408c827083b706b433a8c3f034218142478c59161e1c2c3ae8986812f06f4011801f118e025c72481d991a6061e05780c192ee20c44ac40af9cae215c4648738812f31644c38675035a30fc16d8983130a007c0118e57012e250449d88fd0cba077204bc02312ee260c4c2865d0046395c00f82db0cea06b461f81150cf60ac4724818712623d6411680c1120623fc47c8551094a2f446ca8e2b012e174c46588c30c7a076c07c80b3015e093440a81d9075a11620c3c983130a19740118e57003e0b6c33a81ad187e061c4a7890303bb185c0ee422d92620c8c47c826f122a094c4658617153907965848bd1178d061e33a81a10c0a19d44e480231cae061c06d801f07c60f6c01d828b06b613d427c81a10cea2614303870d030a120c4698a6f0036029c0f288f2830f26147248551045a2bec0c388c8845b251c58482c1119a233c43f87a90cea0c340958e1906f20c8436187650ae2170a10fc781160908462b9864e83ef214c5208c84834306244c181ad0c42241c0d0895303ee06f401181ad11a6392410889850cf619f44bb896d06de1dd4252855115762324466851110ae21fc2df85c7151615e45f54211930a19ec33e896d0422008c28b89768423008c2f6860f035f25dc0088775094a154457d88c9119a20fc43f840108061d246168397035e0f3a0fbc1f70403008c0de41f79306395c0d688d30c420684307898512ee079648381dd9182250c1298953036708b457d41af8af220da0d6c985130219dc4c141a1930a260c30f86771301062600f81bc82f7123432c4179860e1d0a0bbc8c910ae101a0b4c62103821a3c52b88fb03ca00ea0afc68f0ca5054e2b9857d0dd9053e75c80231cad041e05380ed08fd036e3ae875f06b62f7a034c0691239031e76986e8817f008c4c340698e0200ba022c2fd060e0bcc498403d84863c42011c77f008a1d7c02281f71306008c00f896d007a1dfc120859d03421d840838bf3123a25847278555029e15c444489811cd621b43e38325046e217c44588c3130a2fa40bd874111de241c17e8fa2808b008c00f896d007a01a43bf832106920d441a78353166a222448e803b171201141b184930d56068409e84fb1cd623bc4b082b704690116011835111121dfc3ae40238efe008c022835f111202fc3ae40c18eee38745e840bf804601141af83610076222405f893104ea1dfc1088943003e25b401e80690d3a1aac24481a1130a39ac2ea854d11a622543bb8d7e808b1dfc02285a10ec101163bf875f00461dfc3b080450b460b4c68782a6808b23bc3bf80230422260c03481a10ec22e7c0838571111225844c0824f130a341c4a9804505a227d2022c77f0046084402240bf8efe0d640c482950ebe2e7c16985a31112168411e81b28047008c05f80db018e1a744e740bf804624745f98943003e25b401e80690efe16740d0868712c2155438382cb11de0d9c05f8619142202f41c740bf920e12bc4988eb7128624741598bf3003e25b44c0808102be39ac4948152807b392439782011261008e4c28943123a0acc00f896d0efe1c8475b8777017e24c4257803d1b72008c76085d311923ac440586210b3a0c040d6403d930a1ddc05f8931123a0acc128801f12da1c845f989810e0a20cc060862d034205a42f185e502ee1ffc405828505062a5c01e879282ef1ddc390881911923b6444f89a682d31c1415982510eee0e6c43687df0f8e05e40bb8825103223243fd883b05ca269c14280d903ba198c66340c193020acc4c282510eee260c0188e6b0cee0f2c1fc8e29085a10ac45b40bf803e25b4390891d17e6030410089811cd63b0438288c910621f7a034c21f02d21dfc034835f06c2222405f4069843e06bc49881690a561474281877f0e1e247453a88ef056e01a211ac70719ed01a659a83210e8a15ec38380690aae202440787fd10ca21742778571078228ac0bf835312860bfc10b421f94ea05a410f835f06c200ec444877f04220d3c0d785271b7a08d44698931130a23147fc8942846b222c4c0895313060fec4c242298aaa1ddc3f7421f8a3a393c0d789310e8a15ec293852b003e254c4c0891d11de0f1c13d8b4d10be219c185881106ea1b244a141d380b223c20d7c527018214740b4835d06b600ec3bf88890eba1a7410085bb0a561d142bd83590a0620e453b41698a3a149c29585030efe07dc53a816901821d7c06d87611bae22242d0823d035e06ce5b58de282d329d40fb87450a3a15ec293852b0a06007c4988169020e260438181b31c9209d40e9895711ce17840fec55500b21f1c1fe41d38e0606cc0e983c71ade260a0d9ce49129e09d40d981d38c2226020d9c96f1fee25c20d7c7450af620e20d5c4e7120d063e48187a311bd062e4a787a311cd05ce4b888f312160b0c3d141078efe041a0b4c98503ee260c0b489810efe28420b5c05911d5) (ReplayFast.packedGroup 6 0x1df408340d18c421a843b3810680bf007c4b688ef004618843508173010e18141e0860702de070408c801f02aa0344406804b1226246c48b8551025614342e08879118a21ac29a842516f2196c02f40d18c421a840b9894301a223bc31081c102321544108896082ab055439088ea82ab1c840aa893f057624620aac6f30de21b9c390897712ba152448c88eb0a1a287442741198d422f7c6da870b023105265ef8e3481430054050400392d613144be82b70e021d144638e691516014c3d6885310b60c4c33187c7100a000c3e540e981d2001a0a3c22304a901be16b878b04ce189c2fe81cf02aa01ba08ec51b082d035e36d86dd0c0e181425984b903be349c0c840b1804626144a186910b9202c2068c02312ed02de4a18977028e25b2001c2051c12000a058c0b70eb9008601089870162205c4628723060e008c463874115de196c01887671ed21a443af8321194603fa05bc75f0642047407f83a503a2123432a40b180422632034c0ef01790086462802112ee00b62ae876b15dd0086010802d00021ff405b830704ea034430c8621130a241c3b4801d016223bc610806881a31e341838275099e1c6c477852702f2091400e8019123a05740cf8906816f0c1c13a82b105b2053414240218042250a016c96d004223141838a930ed21dac4c2830704ea25dc4a187fd13fe00b448e82cd199e254c264890700360074477852b087a03444b080510a0e2a2a016c74311de0b64744821b0036241c0a582b51705008601086bb118a17bc40b83291736035c4ea845704ea1db465087b7113a199c3168030804323142f7881706522e6c06b89d508ae03fc13a876d19420dbc3a287fd0e460c1c0ed803f0f6e1ebc3f487f70fae26140108b27057e0b041148a7309ae02dc016858310da1bfc0a482631af20c9c789890082932fdc47780b912d900860a481630bde035c194876d130a2f446068021104600b434189fd016e14cc3a841db850a0a2415f81491889076601480250ad907267de8a1e837b0184004879f055106ce24e85750b7d06be4ff88c51a261bc46c541ad880a3a64154418f8a5a03aa04dc93d0136305a0c4c8d7030b29140b6c0e311de24745f4896082a7231c1be88d710ae137207bcdd1008e2a92075cb490a0a0eac2df8591197d02fe4988aa5060e014a04fc07b0941027630f8527009212e474481a9002e10ec1ea842314e2339a015c4cf05b204f41c8838d063a084c01580f701e6177c0a584190035026e2c3893e8113033c4c340818a4e108c04d8420809318943c484b900920204014846b17c5020602480890a4e18943c4871b01020a1c04f830501370e8c1de40818092149c31287890e36022416984b9004629c418c83a300020c146e885f50136027c27f85dd010200e41b18e0a8093022429386250f121c6c25c8b330762027c2ef85dd092202fc02484cd1c1600ec34785990ada00941e68be2809318943c484b90a4e1c6c04483b1013e177c05f8b330bba124404d809d05a6008c0008dd11b9a17d42b6802501d62f8c0b683cd01020f4c2cf8f070076288c7be80491e8d020675a85710b7200d45d18e0b130e19d404040bf805211b45f140818ad2020422a408989721e243128527002e0c1421183a301120ef204bc7010ed20cb45e88a4f162901fe75a8c0a80db316405f809712c201b462c81ad02a601fc0be89251dba26444c289770eea0fbc04b85ed1c9215ec73381af001e25d2036c1a1035a054c03f8977012e261462c806d034206b40a9807f01b219d40b9801f130a25dc3ba83ef0bda316472488d303ba251c0ed891280db007c463857b01b21dd42f68e4903ca0c3446488cd10ae202c43f81850e0e01b40c4822512e21a3424e8d0a83131dd4724865d03b1061648c8fef0a0a2ae4685852d002a0eac24c842281b3119c1688b5c80ff06b40d086750366234c03f81eb02e6250203fc1a118b226140d6809702a606cc33a8e49031201fc4c8821f128d01fe3ba86750cfa19ec2bd8185129607c439c8e671192230c4668b2110ae2914415887f07562ac40c78047037a15fc3da87e300fe12642e380d9025a023c0e4407f859a376c1f383d51c1a101415382a900fe00ea0dec2cd0b7e12646ed83e70782383460184ea831f1dd4590867b0cfa0fbc33a81dd17c2190421f85370b8210b407c818e831306244c281b3035a31640d086751c92077410081bd132205cc4a34201924a05cc48941dd92ea05cc49f41bd8ae61c1c3ba81bc83b7132c0ed41bd84e6020a0d9c97711a6025c0d981bd003e26143bb8e4903b1076e28281ae83b325b45ff8bf3123a260c3838082836731644c38153035a068433a8185820e3664530870d06c236a43b24153812e06b44c28c59034239240c281bd003e054c72b857b182a231c4698961128617b439c88cd10fe25dc0d9874912ae06bc48a41b392e22464383865d0cea079413988c911961f7c4058a45113217a431c863b00da181419983c1110906be2b9870716f2020c32088c904fe09f4522839d09d1054e0d68097030a05f462c857b037a007c4c28e5712ee231c0d78947127a24ec0a98acd15be2bea0d7c8c7182a39240d78983118e06cc480890319fe2b7c23941b384a6185c32e81b2835f255c4a6894f0cfa19ec59085730cba33fc43a88cd085a10ac43f825b031f)) (q (ReplayFast.packedGroup 6 0x4cc0398452809b037c7348b5501ee261c02680df1cd22d5416b80f7130e18845f0874b11ae2354522816d002a04cc7f2805d0c862e0417a81548097003400c80df00be010c734817d00062d5407b89870c42373c03d86050cea012c0238be1017b06243a5407b8c42003416b871b0032373c06f805f008639a40e081bf02fa000c5aa80f7130e103c05e86750c060ee40e5816502ae030432b8425009a39547348b5506fa2f84463874b11aa054c435807a818319d4734865b0c963ffc5f78be1118e071a05ec0190782000c00680df1caa017c0218e690c4207040df817d16aa0b5c4c38607030207740e78261014a196c7ff867308c22fbc1be8be1118e02e6086825705721faa052c6210c0e060400c83d50006003406f8e5500be010c73481c1037e00dc07b86510ca610940f08c71008e030c1be8be1118e0bd417e873d1192230c42b882b072a01ee29a816a8087006400682d70c421a3c3fa878b186e099c20486e28033003431080190d1e1e2c61b8267099207ec24286e28033188400682d700861e34267801900be05f4001898703820294766807a814b25844b68555012724743d588ee80f7024c0c08f6f00f61a8c01d8137059e09841c98de7039d01ee3028fe7055a22ca021c00300be261c73b862100be261c0be800d06de000c02186750c0a0f0460a8b5500f6217c050ccbf12c101ee02f8e69130e05f40018b550c4200341b780430cea18141e08155182a011c1be88c7130a076c4b040439cd22d5407b8043009b011c025c9310096008446a404b9352012c3a540439cd2305407b837d17c2231c3a588d711aa236c42b8a45118a21fc04384dd011e26144bb805b0e7a0c4425189608007003416b805f01ee05f44c381c10c42013c00186ef099e14943b384d301720f8c463803b00f604cc27e80a9014a15c405e8043009a0bf45d1806f860e24c2026ced30419010e02888c70cea181c0dc83eb05fa1cf40bb83d712ed000e310804f001a05f402f89870382006402683e107c600ec0378003008e16a405080c1019219d430381811e52152c2a38f070872010a064ce691262008446a8f388183017c0068621009e0064037804d07c6070401d898702fa000c2d480a11cd2011c59a893107c20b5c0d28dbb0a8e06042a68dc9039619d40ae830701822a1c47040c195de0c1c46487ff0489028609b80a080df13240374003800604dc2cf80a18a3a1e346ef400381ee066c734898501421a0c463895b010e216c4ff880510f207d402c8725123a09cc3a187cb0006080c09381228143021c42989fd0e4a3b4c3a54087918e030202ec387039a073c0c08de6809b1884027805f01ee05f44c381c113c230dc304860502de19d4351803b0e8e1c5428e8e69009a231c4c2805d1062028417e808712b225da050cba31dca0bd202ec931060e24c4463805d06e6018c46488c30a02215c4fe857113521d2c3758fee810f215c464873c80bb231c498837311922334405887f1b62238448a891b089e30b2026ca0d0b5206945058dba801b017c07b8987038218840068c370c0a1a8c01d804d009e1d1c28e85250142021c2d48d71115d0136310800d0c0a19d4304816f02fa017c61b8eb901ee261c5aa80d111aa23140f2400d80be05f44c3862107820174026800d16aa0324080816f01da011c086811f11ca24f449f825d0f55047e1868d3110121ff410b410d922e238448c80590a12161c14f40c996aa013407b89871d72032433a860702de03b402381191192215c4058a45013634c412c40ed96aa24c42b48b35004220246a289130ab62382064ceb916aa03dc0bc400d80ba070431083e107c6013c01d8019001a021c2cf851d094236ec08681811bbe1c34701408782fa017c75c8621009e006402680f7130e07040508047010e2cd47ac818102ca394c0a0826d097d02864ad8eb9118e0b74466817710fe01640fa40879b76013407b80471e522cd47ac8f071ca60144029400d838200ec0be805f0c421a3c08081811b76128400680470b5205a479483651c8a089c2b7400d9b76128436a868f009e013407b8987118e021c27e870b014200345e78ba11b6502860fd82471e0e018401380ed0976047c36d83210cb6391c46488cf10ae1ea442c823312bd021e6cb81171e0e01442418b35017d01761e0817d00be070431082db010e077c303816f0302028410d81e9091e318429280c900f613f408b81111e0e02a402e81b9179e116c6e641e9930e2d5460a894303d6202442f8d31009607a20f5c8c5004217bc4988047118d02864c38eb901422d540f288c910162474698894283cb2d5407b8119008e24c42b480211012250c672891c8143028463041df81ee261c33a868f0d463ae401d80a116aa05e606888d5118a04640238155804224c208cc85505b903462a0804708690286292807b0e3612843c8408785b6188400a83d507b2021c347860305e1021e00a82db0a5a18840e081bf1fca373c02f8607030201cc5bd80a7026204d42418791179e2e8418d86530c9a082c36c405f8382188400f80230d4205cc04386050c0e0f040c0811901a2017c16d815502f202840eecb2b1596194a0bcc7450af6007c0118c1502f225820edc4e9148a25dc43d8cc282f3067c5ff817909d1067e383891c82f3217c462816392860c34549896c82ab) (ReplayFast.packedGroup 6 0x211c44084310a6a19044388667119a081c39e402792ee261c021896d0aee1314013800d0ed603dc2ae85ed01061aec04588c9118627f44158535084a0234018891d0e022dfc5db81b50e9e08bc345847b0c721efc1e887de811b1e2c30c898700061a3c61b81010ca219a460384cd0322278c0e5408b8f1618643b58d390182196c001868f02021b6c48f84770322056432a4083930e15dc3b580f71da6022c3a5822f010626143b5855d0e7a34e41038681052224745bf8b9d0f61020e4c385770ed6157404188cc8117157440e408390fe206c4c2405d80da2b8c0604043930e24743808047126200044bb876b0026003e001800e804f00344bb89870ed603dc2ae802700ba25b40238043126215a446788c5145e1ea448e894312c209ec6c188ef0a4a01ee1598a0e80bb009c4c3876b01ee15dc3604027930e1dac2ae88d5118a010c013896c8087011c781402781ee15744c3876b11aa2314060862d0e7a34e410388db10fe21ac26285770a6a14dc22680d5002b254c5678c8a801b25dc0068015000225b42628eb5130e1dac07b855d004e247448388ef057a004c5f9893100b22a34029885305fa27f441587c4804f009c4c380011d6a3a240454027930e00044b685771d6a1dac07b855d123a09cc013808f130a241c15a89810cfe05d406e87c3041a1d2c1b686650cc60c4c46d833d067e2fc45eb85bc804f24741398577098a3ad43b5855d11de06ac2898059151a17fc3d6805310a627fc102831313fa21e40918984802b187c02780150c3e00344bb89870ed603dc2ae80ed16aa009c1e180cf008e010c1ec83d500ba1d2c58186750c0e11040f6819080bb25dc4c3876b001a009c067804716aa03b430f855d031214b405c89608087138c302860902b219d43518d0f0b4e1c72013cb5501da005430f800d12ee261c3b580f70aba3a240098e551262011c4b6837d004e30dc01880c104ae23244618857148a27f47f789490e96010c041402787820f641ea80270cb600c435f81010d1e06440ac8440804f1dac15c8256802b179c006897716aa261c2ae8060801b25dc4c3876b01ee15743148027008e25b4262805d16aa003403d81690a5a0b6c00a8dcf00061e4424f80c10226230c01d89fd1056042c7f287c5049607cc241808d063d01ee006805d130e02f400183c2801b01745aa8977130e009c023896d0aee1dac07b855d00f60dbc48e89610a0a00344c040bd80ba2d544bb8987004e011c4b685770c521dac07b855d13da099c3c58e890a06348433a80bc80f701744bb8987004e011c4b685770c521dac07b855d02d214b416d801500f6030452781c480f72d54262807b00162c0c0f78b3f11aa0fb433882f680f7172c6f38acb165601ea02ec977130e009c023896d0aee13143b580f70aba01740c788d711aa215c462886b16a62d0c69c80c1152614d432d82fd084a229431488ef12860b6c00a83b9170a06620c7c05d1d6a14844bb8987004e011c4b685770c520fbc3b580f70e961d3c33a8321031e2c0c0e6866f130a066433f8c5e839b261c07b876b0aee14844f686c0831f0e7c4f681c480bb14843148444804f25dc4c3876b01ee24c4010882511aa063c013857712da179c00040278a4224c44c38bb700ba27b45e180270885017649889870bce01720c7c977130e00b446488570042235443c885f0c521dac2ae80ed16aa2edc4148fef031e245a0e5ccc9126105a607b898712ee157407687ed16862f1452188c302d223a2091c22f024506de02f81b682e31df40b841c791ba1e0416682951bee28d424a8d64838325ec4b6409d81be02720dfc59b1a9902e646b80b911b506e60be8000823b047400041b7803e1a84303860507b20f542208181847211f20bcca570c0e07e40fd81b704d105de3be861902e105b601088a902620872076c0ed1cf104c61158a9f11fd023600a8ba9014e04c4046411387b212c4210410b8216044c05440e9859a28d41a180e91c2505ae3c6813d1aad02e642b8a45017105a64fe8a4a82bb0e9c0ae411786b2093c7ea811b022e12020abc295149a055a0b2c75f085219420aec3dd1ee1055e6b1875d02a61d820aac8bf0075054e4438f3106d103760ba80dc82671dbc38b4127920e0fd44a1411f894a1f7454f410d874a00ec1c0876081db007c5ff40dd94ba2b2435e40c994ae277c6cc803a818713ec1f18dde818300c439c40b990fe03aa014c8d711aa1f7c462886b09a2179439c873d0a6a1e6c1898311089a1eca006c00d0996291c1398309005217945fe879b169e08bc3df40298ed6132c393886d0fbe0cfc42f887911aa106c01440a58722012c17d408b90aa018203dcb85100d01ce10d8e890091018648e8bf312860374483405d8e520dfa026c5710b3e166c1cf874f007607b44d9404b84620822021c6f90afa28bc14984ec805308bc5a8861c804f188c1ed852309a500963af875d1d462f7a00cc1ab11e9003663e806b03ed000e02f8987038218840be800d00062d5400c80df037e010c734804b0e16013433a86050c0e0f041ea818100ba39540128061004e0df45f088c700e600a4052865b017101ce6e688b2804f011c7948f07011637542a384390add009600680190c4207040df804b0e16017c0be80030086013433a860507aa181c0c0805d004e009433980a480bb))) (q (q (ReplayFast.packedGroup 6 0xb4c009806f0e1203bc0d6406f801a004c00a811505a6020a025c11505a61d543ad8082807f004c00a82d3001a00fc35589f1035900fe009800d007e27c4515800d007e0d3c6748013161625dc2ae876702fa3c0c466887f0095013e018813080971d9c00a800d0efa26144bb8013022a03b42ae8acf06c20d3c190801f12da1c8403a893b033a23fa01fc76500190056009800d002a060c0068013002a012c01f876480971aac356803b1c0e322201fc9f107c603342804015801a004c0428015007e007c0b1403f810a05dc0a74015801a021400f896d098a25dc2ae88c910ae00543bc895e802b00340428013001a00540bb8984802b25dc2ae88cd10fe3954076853b0b7e12642e0800d003e25b426288c910ae137426d83ab148a004c25288ef0256024449d84eb0782187c06c8dda802700344bb855d002a03b40278503007e01bc04280130ece012c46488cd10fe170429d842711dd012e02780130e3200343b3801500de021400f896d12ee157400f8a9311760bf41ac83b31461004e04682d1009e0ac4006801500de0214281801f12ee1574025801312aa1de4135408d801a00540378085003e02341ac89311eb209d405988c9016d02ce3ff82c6811b003400a808280df013c2968953009e14b4281801501da003400f896d12ee157403780af130a3f4c42f88c5011902be2ae877512ce2b3a037c04f0a060054076800d12ee157403789850eea2b3c43d8a451fa101be009806e811b1df400f896d0e421d0432d8031149a1a440b2403f802a225a002c721098a15743ba8a9315c2232446188cd10ae20ac43f84dd09b614d429b81b3087e2b3c01f839901f20ed4002882d0fae21143dd8027086219f40eb8af681172584043c505197e20d4685404f809e003400a8085029e03b400f896d0e4213144bb855d112a022c0438eb71526230c40a882b0a6a1094046832106b21d5c49884d501fe359c735408d8552018c44d8a93119229141bd40878116005400680870105022e0068015010a013c16982d10095021e0068895009e0054042814f003e25b426289770aba0c841ac89f106be24c426a8d951cd607440ab815302f502161a782cd0f02020e3b08da91141013e006801312621df400a828d003e25b402786250e360ac41698e550f4622c2027c9310042217c0768c151fa5012e4a1814f001a007c4b689770aba00b446787a9061a1192016c14f0e420b7200ac015001a007c4b68721098a25dc2ae8895005a1c2c45689591cd600c442987c704ea24c40e38013015d00b6006801f12da1c844bb855d005a2c94043885711922d0c4a1402d809600340168085003e25b42d78bdf13e20a9c11c8d0f008a3f3c3b38a931192215c043404b801a00b400f896d0e4225dc2ae870d059a0a8c456876100622f7c1278186805b13f42d785b113e2083c6f14015801a0b4c292807d184a307415585af0531004e3be81170529003600a800d12ee261c3b580f70aba004c498804712da15dc016804b128615dc262876b0aba17bc18688c91186083442b89fd105608bc23785350a6e11ec3dd899d105a1f64013897b09c214441cc844b0769012e498804712da1314146836f0f1603a417e8a93041a230c4fe882b0e9e08bc29a8537020611ec40f402d802624c4023896d002a00344bb89870ed603dc2ae86fd005a012c5e28b53128a215c3c588c915e203a2016c00d01162fdc00a8619002624c4023896d098a00344bb89870ed603dc2ae80c9009e02141ab89590552215c38682cd119205e434780c0802700344bb89870ed6157401688c910ae020c4ac800d12ee15744c3802d0ed6020c00a86bb004223544618013011710445fb404b930e1bf4531841111e1004e415827501ee261c009833b0f8e05f40dc8e6b12da18b42bb85350a6e1a2c11783a1016628f461c4015801a25dc4c3876b009624c400a80838dd6131400981b912d900560258977001a00544648857130e1dac2ae8a8d0106022c20888ee8117261c72e817d019d020e4bb855d001a00544648857151a26140258931060e230c415898701ee020c3b58c7300260cec0dc872b11de25b40998cb70aa610443408c9712c21414570404b92ee003400a88cd10fe230c41588c910ae261c07b8083051a1dac2ae82df008e25b44c284c50aee2d4c29a8537159e1094045804b00ba1d3c3a5822f020619d434088b3103e0dbc22f404b92ee003400a8987008e25b42bb855d0ed6233443f88c910ae26145678b53051a012c4c3408b930e011c4b6828d0ed61f14025c6ff0dfa327200ac98701ee26140168931008e25b42bb855d0ed60304316873d06220bf45ce8d3905ba0a441668a350686384c0748045015a2e04003870b00660394437886b0712215c43c804b16a600545d488ee81071dac2ae88d5118a21ac010873d12620bf4023896d098a15dc29b82dd015a384a021c05911cd009e01f80d301690036006804312da009c75a891d12ee261c2bb84c50ed603dc2ae808311aa236c462886b10fe34e4060873d0a6a14dc226862d01aa081c00a408392ee261c2bb84c50ed603dc2ae874b0cea020c42988571056232429a8d390182109432d86508107261c4bb876b0aee03dc3a58cc112ee15744c3876b0aee03dc3a58e7d0c5a2dfc11784c50d76254c4c0851119c228f426d899d075e) (ReplayFast.packedGroup 6 0x2d5403680d080972a3c4774041800a0034016803f800a008c4c38b17008e25b42aa84c501ee0b7446189fd105625842c386ff18a202ec02e85350a6e0c8433a8425015a194417a8195186500d642b88ef151e2582016c0470a4e01cc25c8789004e00b42ea85dd027e07647c380f1021e200a016c52700e61e24312871b005a011c01185b91746044422f85f5050d00b625c8037027e2eb46db8bdc804f189425c809d1b1206a424884b4801b011c4b680050a4e003403984b90f1218940df801f14b6362400b859f07620096040803b08d6163a00fc0050046007c0398987128615542f7830d0431007e29386250f121c6c52c82cd00910036002804712da1554293802301ee261c00680df162e250c2f788c5037e006448e804102510066139832d00f5003600285270bb6011c4b6855507de001401180f7130e16ec00680050a4e06fc023896d0aaa131401180f7130e1e340098007123a3ad413989850ed2241c15a801f00320b6401281a50f3a0bd417c81e703c10096023896d0aaa1314002802301ee261c27e84a10ae2013401d88d5068a07b417b40198f1a149c011871b156a0064250803a803f0bf46fc873d00a6050422388c900b601540b087df0bc6260200ccab51de200ec45c8a68800f0b341a180e905520a9c18b80071efa0d540c94013800a1e34023896d0aaa131401180f7130e00540738012802b0b341a180e905520a9c18a8317000e0bec11c8aec802739ac018807f1239003658b8943130a17bc46189fd1196280c4838253033a26047fd8331065e184c1db81050f761b2c3318c82800b001427280150026003400f896d12ee006401287670f021c84262855d130224745f989430e0a00b4159830f0f4e232446188cf00aa202c3ef882b0f52178c2f287970f361f243ed80350a6e009c07e832b1c31009e0388a97004d00d63e485750af2267403881a2804b00640028013001a007c4b68977004a00d44a989851ab2260c2e48d611d6e07fc05785250ae237943ae803d09f900d601a8005002625dc2908a5b1b9e07fa01ac025000a0064009800d003e25b439084c5123a2fcc4838f69130a1e844c185c91ac23adc4a188331262036c3548b2e804b00544c04019801a001400a89770aba007c4b684c5004a004c01a8019123a1c144c0403580ce2cd2012c77d003e25b43908e6b0b922934348857117be036c012875f04763d6432d86590e82109464f4019801a1df435d801f12da1c8426289770aba1f7c40c88c91686019c49883070e82196c0588030800b0054009800d003e25b44bb80ed1c9e00d4047801912c214143ba8721098a157400288c91186233442b8a45105621fc26e8d4318fa312429b85c119aa021c07d87df09aa009c13b8bf8800b1dd4390855d1686260420a80048033258400c8035130a004c00a8e4f001a007c4b684c512ee00fc4c08b3710be2fcc4a180210c8a24c46958982807f254c7448942803325844bb85050ef2004c00a8e4f01da003400f896d0e4213142ae8b43061a07040f188c9118623345708857148a20ac43f81251a8614d429b8d0b07e610fc23c808b095232ec42687d7004d00163ba85050e4213142ae800513fe231443581af09b61f341488535073220bc1da40058eea141439084c50aba217c43c800509ba215c4648b510f9a128a002c7750a0a157443c85c110be312407d8cbf0792016c02a84a3025a0c443f080050bca1e5200ac015003200d6076801312ee15744b0891d094e23ba00cc015002600344bb80190c4200d40b981fe806b00d400a800d002625dc4f381ff0f020d4c3f24035801a00540098977006a1aac356803b0e2a07fc3c087e4806b006431086048033003400a803502ee1e043f385c90bce00c44988977083e004c006801f12da01b400c8a6f123a1b3447382b7031500d6009801503fe25da00ac0150c3e14b422280ed12ee003400a861f0a5a05c44c28775002606dc00f896d0e4215744b080c11192233442b8a4510fe067c0754015802a004c006801f12da25dc2ae803501da305402789850eea00fc3078709198a2b64025404f8efa284201fc721098a15740278961123a0f040cf82730c0a1a8401880c1095623244668857148a21fc0434035802a003400f896d12ee14943f2814902ee1c246e18145130a15c402280af12a50056006801f12da1c844bb855d00ea00fc2928149007200d4356835102a208fc11d827102ee38542208015130900fe03a8013001a007c4b684c512ee1574076803f0ece1df43ab870900de261201fc075182a03b41908013001a007c4b68721098a25dc2ae803f0c42017c0348031071e032c4c28931166a1dd448e89611b2a333425586410c7e306201fc075182a03b4009800d003e25b439089770aba006c01f86190e221c3c4c28fe50eea043467a86ab024218dc5708931061a23744a1403f80d2041c1c78b1b0cea261453780310eea00fa03ac013001a007c4b6872112ee157430f852d0bce06dc0b880ed0062261455d87751192233442b8a4510fe258458e80ea80df18141e0804f982a24744b0870703b50056310806d01822d7c00a404b806200fe08f8952802b1dd4307804e802700340098015007e012c0378359069e1d64498843305a600c40a1801f12da1c84083817d0c1e18640d08985029e05b2037c03f002a)) (q (ReplayFast.packedGroup 6 0x14f402283a70e76196446483cd101630cc179856b166a0a5c48e4029800a008c0098017001e1e2429580190c321c6c1698b55000e000c00d801f01ee261c33a868f01a200c446a88c5004237040d840258c0e18140c8800b0a7900660028007002e000c00d800f0026007c3c4852b004603dc4c380011cba25b42aa801905a61c6c0128029005637cc01c84b3005a2e8409c80ab01ea177a016c6531b4e1b82015c0250b7200ec01381390d2a2e847518cfb0ca500a64e68b650181009e05585d70bba076407a8f4c804b04d403c80a8803f1e2429584cf027a0b64054801f004a3f9408d83910dae0cd2012c2d9027a1e240aa88aa803f14ac09e82d90152052c3c48037096622ac19a85df091a124478080f5075234b43cf4013800a003c3c480070006006c00b8023130e027c009800112da007c03e8eb500320b640a58009007612cc2cd851e801304f403e825f11a20e4437d80f3032e08ec0ad80091f79007e009800112da001400b809f000e000c00d852b0046261c27e859b08923ad453280198aaa0182009c005002e027c0078789000e000c00d852b0c32295c4ef84cf0e361dc4138803b0c0e0ac403b84cd123e13f42e6865b014601442418376801f000c00280170a56001c01180f7130e261400780130032027c017803b003e0b64388877b04e20514022802d004e00a454081c90881007e00280170032027c007802f0076004c0038003003614ac011801f004a00ac0e88239047a00f417480a7143e120c4b689310ad215546ca403d800a005c00c809f001e00bc01d802b0472000c0b38007003e3e247a38f59006200a2017c59b04c900b632d80310ca6241c4a1891d0cea1c0452a402b804a01140028007002e000c0078019003e261401180f7004e00ac32d8653006100ae0028023130e03dc00380170006261400780130032007c01380250e76233c3d480290cde24c42b4802f0e0238ba014c005004603dc003800314de26144c38c590441009e53786750d4a00c41104025800a001c00b8003001e006400f801314de261400d852b004603dc4c38fe50ce2268c71e836506d63854023823b02321104465803118b2049a00fc01b0a561e3409e89370296030c0548b810b3613e401d82e1003e00f4512860c803f1e3429582fb005500660098017000e000c00d80050a56008c044803f11561e3409e82d91fca042c0524013801e005c0038003003600142958023130e0b4c0dd80cf007e37dc1a1816b0296063418b81bc801f005c4c28003011e001c002802301ee261c000862b120e25b426785550232250c461819d065a22c44c089fd064224741768c1d12c1000e00b800504362614007896d05b6066c2958007004603dc4c38953002600644c0800302fa188462c8983123a133c04b89428033370446189fd1196280c464888d1016215c2aa84c50dfa3fec308810505da1d8c3a586c50d8e258408483f1044606ec2f985f90f762fcc48e85e30ff203844e5828f028e015418887f28027005c002821b130a003c4b682db0a56001c01180f7130e196c018800313021bf47fd8013118627f4176874b12c215c40dd84fb09fa3ce468b815d114a3ef2009c0310006003c4b68555002e001410d82db0a56001c01180f715de1cf416e893105fa1e34267813d156a05ac7d18013068e070c455803b0b360d8c27d8d171aa5005e0038005004603dc4c385bb002e003c4b684c50aaa254c4778ea900b21eb426e865b0062214c42b800313fa2904464898115de1cf437e8d1512620bf475b896114ee2e143c684c9126e013401d84fb0926122c6a94017800e23bc754890700b2005c42b87ff151625b402385eb1261005e48388ef05860164003895300223aa4002802301ee261c2dd88c911ae344c00c836f0f1a005c7698bf3123a007c4b6883110aa1eb45458a9301321eac06080bf0cb6216c4ff82fd1862258453b8b850faa04bc50780950fc20cf403187bb094211c401d401f920e23bc1618059000a008c4c38001008e24c40638cd7005e196c018849702bd0066002802301ee232468988271032261c4a184630bde27544b685650062011c316893118a609d413c8ca11915005e02c82cd0026215400080471262008466b87cf0cb600c404a8a2700c63d52009c005004603dc577873d12620bf402380e8801b1a3c0808c3705de31c46c789dc800f00142938023130e001c498800d00e61e24312871b0042217c009804905a22f0400b8b55001e25b404d886105c623a2007c00f0001005e002800d0026047400f896c8027189425c807301be362401380170b36167c0128c4e801b001c49880050046261c006801301be179c0738ebf005d004e002800d0046001c4988987162e004c01786fd0bce2602009c007126209d4002800d023a25b401185271eb2261c58b8a9311921ffc46280f71286228c477801905b606ec48e400d800a008c003800d130e2c5c49880f70042022446a804f000239740718c5a801b00140118007130e037c0738088800f0014023800d0082004c01480df0f1a149c21780150c3e001a014c005004625b42aa898701262582009c0050082037c3c68023001a00b4023896d0aaa131407b8987099e261430f876901c639744b089070026260400382ed123a235c5f982b502ea202c14d806b0051013e4c3817d0006) (q (ReplayFast.packedGroup 5 0x8413a87cf10be005c4b086ff12a6260c48388ef06720164008801d19720b0c1d780950ff6019440a87c70bd20752004c005000214ac00c800d0062008c07b801512da011c0044017898629da00ac005000214ac00c800d0062000c3b3802301ee14c400a800992c224c418387411192215c0254001803200340028023130e000c3b48767000e03dc4c2800112da007c7358e5d0012005a00fc00112da155400c80050046261c0018769130a003401880f70c32133c21789611da6161c0c2886f1192235c0198741015a0bf4183800b1262004e17a82f9068e27a40c086068017001401180f7130e181427186090cea05643a98321008900060028023130e001c0018769130a006400680310ece03dc00080470c3224c4267842f00420c1c42f80130c0a1a64271800b006205fc09b8599147e176429f801e80273b4c79083070782004c00f85710141007e2a58543015a15343a088c3102a0fda00cc00d000a008c4c380030ed21d9c28e80190002164c017898509f618641f080c50e3500664b68005000e14740068023130e000c3b4876701ee0064017801f130a186438d84cf085e0ac47698025000a008c4c3800700061da44c28555098a1d9c37b8953120e3aa4477801100b21e8c04c8a8b034e24c4090885b05fa22d43ea803b012a018c2504025898a3aa44778bf303f9007e16b86210e35006600c801b8992261200cce6b12da1d9c01180f7130e261400489810dfa005e00b8bf304ea00544984017898a23bc3e3805910a63aa4545400f86fa161c10a885f10c627fc4478a8b0086005c0e983c7001d005e02c88f2801f1ac4322861504e623e2006c00f000a008c4c380030eda1da43b38007130a003400b8943001314ac000801b05b2052c267813d0152009c08d801f001231ea00bc0050046261c003800f00061da44c2800d000225b44c085bb12a63aa4477890700b200441618a8b0f46214c42d893114821f5468a809512c229dc03184ff09fa128468b859b1be626ac01d400d801a000c3b38007000a008c4c3868f0c320404302871b07820bbc281852b0a3a004c4ee8c71008e25b42aa89610dfe161c0a689d28027015c156400d800a008c4c380030ed2261400b82cd001e000c3b38007000a1a3c30c81010dea18140c0800d1b9a2772006c68f0c320b3408081810ca62e8409d866b008e2ed400687130025005e0028023130e3a4400140138b261b4a007c0050046261c001876d000e003c2648942801f0014011898701ce000e0038005004603dc00b852b0006006c00787890026007c00c86190e360ac41698b550052035c3038605004a196c0b7823f0472) (ReplayFast.packedGroup 2 0x28023130e000c3b68943000a008c4c380030ed2001c00d8005000214ac0038023130e006400880091da61c3c281800d006203dc4b0803510de232446b874105fa0c1c498804712da003c2c38033001602b40094011800a14ac281800d0006001c01180f7130e16ec2aa85670aca1cdc4b680471262)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1650216 : (runProg 6 (evenMask 217) (s1650216,get4 s1650216 0) p1650216).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h50 h60 h114 h122 h123
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u124 := (R (R (R Z4150 u50 50) u60 60) u114 114)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u26 := (R (R (R Z4056 u50 50) u90 90) u114 114)
  have u42 := (R (R (R Z4116 u50 50) u106 106) u114 114)
  have u62 := (R (R (R Z4151 u50 50) u114 114) u126 126)
  have good : Claims4 f s1650216 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3568,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1073 6),Z1824,Z2630⟩,⟨⟨Z513,Z3763,Z513,Z513⟩,(R u26 Z1275 26),(R u7 Z1978 7),Z2814⟩,⟨⟨(R u7 Z697 7),Z4038,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u62 Z1485 62),(R (R Z2222 u105 105) u123 123),(R u57 Z3012 57)⟩,⟨⟨Z928,(R (R Z4147 u50 50) u114 114),Z928,Z928⟩,Z1620,Z2390,(R u124 Z3297 124)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3613,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1113 7),Z1850,(R u124 Z2682 124)⟩,⟨⟨Z574,Z3823,Z574,Z574⟩,Z1353,Z2023,Z2843⟩,⟨⟨Z739,Z4072,Z739,Z739⟩,Z1534,(R u124 Z2257 124),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z964,(R u1 Z1659 1),Z2416,Z3331⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3656,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1155 71),(R Z1900 u69 69),Z2721⟩,⟨⟨Z616,Z3868,Z616,Z616⟩,(R u26 Z1387 26),(R Z2062 u72 72),Z2865⟩,⟨⟨(R Z787 u72 72),Z4094,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1555,Z2317,(R u62 (R Z3183 u58 58) 62)⟩,⟨Z994,Z1746,Z2458,Z3386⟩⟩,⟨⟨⟨(R (R (R Z473 u66 66) u90 90) u106 106),Z3719,(R (R (R Z473 u66 66) u90 90) u106 106),(R (R (R Z473 u66 66) u90 90) u106 106)⟩,Z1200,(R u70 Z1941 70),(R u62 Z2762 62)⟩,⟨⟨(R u6 Z651 6),Z4017,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1429,(R (R u42 Z2142 42) u58 58),Z2909⟩,⟨⟨(R u26 Z856 26),(R (R Z4125 u50 50) u114 114),(R u26 Z856 26),(R u26 Z856 26)⟩,Z1579,(R u62 Z2343 62),(R (R Z3260 u123 123) u125 125)⟩,⟨Z1034,Z1786,(R u57 Z2499 57),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3574,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1086 70),Z1830,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z522 u67 67),Z3784,(R Z522 u67 67),(R Z522 u67 67)⟩,(R (R u26 Z1294 26) u58 58),(R u71 Z1994 71),Z2824⟩,⟨⟨(R u7 Z706 7),Z4042,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u62 Z1490 62),(R u42 Z2227 42),(R u124 (R u122 Z3089 122) 124)⟩,⟨⟨Z935,Z4153,Z935,Z935⟩,Z1634,Z2396,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3619,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1126 7),Z1858,(R u124 Z2693 124)⟩,⟨⟨Z578,Z3827,Z578,Z578⟩,(R (R Z1371 u89 89) u123 123),(R Z2034 u8 8),Z2847⟩,⟨⟨Z755,Z4078,Z755,Z755⟩,Z1538,Z2267,(R u57 Z3118 57)⟩,⟨Z972,(R (R Z1687 u105 105) u113 113),Z2421,Z3339⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3666,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1168,(R u6 Z1909 6),Z2725⟩,⟨⟨Z625,Z3876,Z625,Z625⟩,Z1406,(R u57 (R u42 Z2074 42) 57),Z2883⟩,⟨⟨(R u1 Z798 1),Z4098,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1564,(R (R Z2327 u105 105) u125 125),Z3231⟩,⟨Z1000,Z1760,Z2465,Z3424⟩⟩,⟨⟨⟨Z484,Z3725,Z484,Z484⟩,(R Z1210 u72 72),(R u70 Z1949 70),Z2782⟩,⟨⟨(R u70 Z667 70),Z4022,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1452,Z2191,(R u57 Z2920 57)⟩,⟨⟨(R (R (R Z895 u66 66) u90 90) u114 114),Z4131,(R (R (R Z895 u66 66) u90 90) u114 114),(R (R (R Z895 u66 66) u90 90) u114 114)⟩,Z1584,Z2357,(R u62 Z3266 62)⟩,⟨Z1041,(R Z1796 u67 67),(R u57 Z2506 57),Z3495⟩⟩⟩,⟨⟨⟨⟨Z161,Z3579,Z161,Z161⟩,(R u70 Z1095 70),Z1835,Z2653⟩,⟨⟨Z528,Z3791,Z528,Z528⟩,Z1330,(R u71 Z2002 71),Z2834⟩,⟨⟨(R u71 Z721 71),Z4063,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u62 (R u26 Z1499 26) 62),(R u42 Z2234 42),(R u124 (R u122 Z3093 122) 124)⟩,⟨⟨(R Z945 u67 67),Z4161,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1638,Z2404,(R Z3314 u126 126)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3635,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1139 71),(R Z1875 u5 5),Z2703⟩,⟨⟨Z596,Z3835,Z596,Z596⟩,Z1375,Z2043,Z2854⟩,⟨⟨Z766,(R (R Z4083 u50 50) u114 114),Z766,Z766⟩,Z1544,Z2276,(R u62 Z3160 62)⟩,⟨Z977,(R u42 Z1698 42),Z2427,Z3373⟩⟩,⟨⟨⟨Z421,Z3696,Z421,Z421⟩,Z1178,(R u6 Z1920 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u6 Z635 6),Z3880,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u124 Z1410 124),(R u57 Z2081 57),Z2894⟩,⟨⟨(R u1 Z809 1),Z4105,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1569,(R u62 Z2332 62),Z3235⟩,⟨Z1004,Z1773,Z2477,Z3434⟩⟩,⟨⟨⟨(R Z496 u3 3),Z3739,(R Z496 u3 3),(R Z496 u3 3)⟩,(R Z1215 u72 72),Z1958,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u70 Z674 70),Z4026,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1468,Z2195,(R u57 Z2924 57)⟩,⟨⟨Z902,Z4135,Z902,Z902⟩,Z1595,Z2382,Z3273⟩,⟨(R Z1051 u69 69),Z1800,Z2607,Z3515⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3593,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u70 Z1102 70),Z1844,(R u124 Z2678 124)⟩,⟨⟨Z553,Z3806,Z553,Z553⟩,Z1345,Z2011,Z2838⟩,⟨⟨(R u71 Z729 71),Z4068,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1529 u90 90) u126 126),(R Z2248 u60 60),(R u124 Z3097 124)⟩,⟨(R Z950 u67 67),(R u1 Z1647 1),Z2412,Z3320⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3651,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1148 71),Z1886,Z2712⟩,⟨⟨(R Z604 u5 5),Z3841,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1380,Z2054,Z2858⟩,⟨⟨Z778,Z4089,Z778,Z778⟩,Z1549,Z2302,(R u62 (R Z3179 u58 58) 62)⟩,⟨Z983,(R (R Z1742 u66 66) u114 114),Z2434,Z3380⟩⟩,⟨⟨⟨(R u42 (R u26 Z437 26) 42),Z3713,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,Z1191,Z1926,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z644 6),Z3884,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u124 Z1420 124),(R u42 Z2130 42),Z2905⟩,⟨⟨(R u65 Z830 65),Z4109,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1573,(R u62 Z2339 62),Z3247⟩,⟨Z1019,Z1778,Z2484,Z3443⟩⟩,⟨⟨⟨Z506,Z3759,Z506,Z506⟩,(R u57 (R u26 Z1226 26) 57),(R u7 Z1971 7),Z2808⟩,⟨⟨(R u7 Z688 7),Z4033,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1479 u89 89) u125 125),Z2214,(R u57 Z2928 57)⟩,⟨⟨Z916,Z4141,Z916,Z916⟩,Z1613,Z2386,(R u62 Z3280 62)⟩,⟨Z1057,Z1804,Z2619,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3569,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1074 6),Z1825,Z2639⟩,⟨⟨Z516,Z3765,Z516,Z516⟩,(R (R u26 Z1291 26) u58 58),(R u71 Z1988 71),Z2815⟩,⟨⟨(R u7 Z700 7),Z4039,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u26 Z1486 26),Z2223,(R u57 Z3013 57)⟩,⟨⟨Z929,(R (R Z4148 u50 50) u114 114),Z929,Z929⟩,Z1621,Z2392,Z3298⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3614,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1118 7),Z1851,Z2683⟩,⟨⟨Z575,Z3824,Z575,Z575⟩,Z1354,Z2025,Z2844⟩,⟨⟨Z746,Z4073,Z746,Z746⟩,Z1535,Z2258,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z965,(R u65 Z1670 65),Z2418,Z3333⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3658,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1156 71),(R Z1901 u69 69),Z2722⟩,⟨⟨Z618,Z3873,Z618,Z618⟩,(R u26 Z1389 26),(R u57 (R u42 Z2067 42) 57),Z2869⟩,⟨⟨(R Z789 u72 72),(R (R Z4095 u50 50) u114 114),(R Z789 u72 72),(R Z789 u72 72)⟩,Z1561,(R (R Z2323 u105 105) u125 125),(R u62 (R Z3184 u58 58) 62)⟩,⟨Z996,Z1748,Z2459,Z3388⟩⟩,⟨⟨⟨Z474,Z3721,Z474,Z474⟩,Z1202,(R u70 Z1944 70),(R u62 Z2767 62)⟩,⟨⟨Z656,Z4018,Z656,Z656⟩,Z1430,(R (R u42 Z2143 42) u58 58),Z2910⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z4126,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,Z1581,(R u62 Z2345 62),(R Z3262 u123 123)⟩,⟨Z1035,Z1789,(R u57 Z2502 57),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3575,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1089 70),Z1832,(R Z2645 u123 123)⟩,⟨⟨(R Z525 u67 67),Z3786,(R Z525 u67 67),(R Z525 u67 67)⟩,(R (R u26 Z1295 26) u58 58),(R u71 Z1997 71),Z2829⟩,⟨⟨(R u71 Z714 71),Z4043,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u26 Z1492 26),Z2228,(R u124 (R u122 Z3090 122) 124)⟩,⟨⟨Z937,Z4154,Z937,Z937⟩,Z1635,Z2398,(R u124 Z3308 124)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3620,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1127 7),Z1860,(R Z2696 u114 114)⟩,⟨⟨Z579,Z3829,Z579,Z579⟩,(R (R Z1372 u89 89) u123 123),(R Z2035 u8 8),Z2849⟩,⟨⟨Z758,Z4080,Z758,Z758⟩,Z1540,(R u124 Z2268 124),(R u57 Z3122 57)⟩,⟨Z973,Z1693,Z2422,Z3341⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3675,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1170,(R u6 Z1912 6),Z2729⟩,⟨⟨(R Z627 u69 69),Z3877,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1407,(R u57 Z2076 57),Z2884⟩,⟨⟨(R u1 Z802 1),Z4101,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1565,(R (R Z2328 u105 105) u125 125),Z3232⟩,⟨Z1001,Z1763,Z2468,Z3425⟩⟩,⟨⟨⟨Z490,Z3733,Z490,Z490⟩,(R Z1212 u72 72),(R u70 Z1950 70),Z2783⟩,⟨⟨(R u70 Z668 70),Z4023,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1453,Z2192,(R u57 Z2921 57)⟩,⟨⟨(R (R (R Z896 u66 66) u90 90) u114 114),Z4132,(R (R (R Z896 u66 66) u90 90) u114 114),(R (R (R Z896 u66 66) u90 90) u114 114)⟩,Z1585,Z2359,(R u62 Z3267 62)⟩,⟨Z1043,(R Z1797 u67 67),(R Z2511 u50 50),Z3501⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3581,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u70 Z1097 70),Z1837,Z2654⟩,⟨⟨Z550,Z3792,Z550,Z550⟩,Z1334,(R u71 Z2003 71),Z2835⟩,⟨⟨(R u71 Z723 71),Z4064,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u62 (R u26 Z1500 26) 62),(R u42 Z2236 42),(R u124 (R u122 Z3094 122) 124)⟩,⟨⟨(R Z947 u67 67),Z4164,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1639,Z2409,Z3317⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3641,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1142 71),Z1879,Z2704⟩,⟨⟨Z599,Z3837,Z599,Z599⟩,(R u26 Z1376 26),Z2045,Z2855⟩,⟨⟨Z771,Z4084,Z771,Z771⟩,Z1545,Z2280,(R u62 Z3172 62)⟩,⟨Z978,(R u42 Z1704 42),Z2430,Z3375⟩⟩,⟨⟨⟨(R u26 Z424 26),Z3707,(R u26 Z424 26),(R u26 Z424 26)⟩,Z1181,(R u6 Z1923 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u6 Z638 6),Z3881,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u124 Z1411 124),(R u57 Z2083 57),Z2899⟩,⟨⟨(R u1 Z811 1),(R (R Z4106 u50 50) u114 114),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1570,Z2333,Z3237⟩,⟨Z1009,Z1774,Z2479,Z3437⟩⟩,⟨⟨⟨Z501,Z3756,Z501,Z501⟩,(R u57 (R u26 Z1220 26) 57),(R u7 Z1965 7),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u70 Z676 70),Z4027,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1476 u89 89) u125 125),Z2196,(R u57 Z2925 57)⟩,⟨⟨Z905,Z4136,Z905,Z905⟩,Z1609,Z2383,Z3274⟩,⟨(R Z1053 u69 69),Z1801,Z2615,Z3519⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3596,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u70 Z1103 70),Z1846,Z2679⟩,⟨⟨Z561,Z3811,Z561,Z561⟩,Z1346,Z2016,Z2839⟩,⟨⟨(R u71 Z730 71),Z4069,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1530 u90 90) u126 126),Z2254,(R u124 (R Z3103 u123 123) 124)⟩,⟨Z951,(R u1 Z1650 1),Z2413,Z3321⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3652,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1150 71),Z1889,Z2713⟩,⟨⟨Z607,Z3854,Z607,Z607⟩,Z1381,(R Z2059 u72 72),Z2859⟩,⟨⟨Z781,Z4090,Z781,Z781⟩,Z1550,Z2304,(R u62 (R Z3180 u58 58) 62)⟩,⟨Z988,(R (R (R Z1743 u66 66) u106 106) u114 114),Z2435,Z3382⟩⟩,⟨⟨⟨(R u42 (R u26 Z440 26) 42),Z3715,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,Z1194,(R u70 Z1935 70),Z2753⟩,⟨⟨(R u6 Z647 6),Z3885,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u124 Z1421 124),(R (R u42 Z2138 42) u58 58),Z2906⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4112,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1575,(R u42 Z2340 42),Z3257⟩,⟨Z1022,Z1780,Z2485,Z3445⟩⟩,⟨⟨⟨Z507,Z3760,Z507,Z507⟩,(R u57 Z1229 57),(R u7 Z1974 7),Z2809⟩,⟨⟨(R u7 Z691 7),Z4034,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2217 u105 105) u123 123),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z924 u3 3),Z4142,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1615,Z2387,Z3284⟩,⟨(R u6 Z1063 6),Z1817,Z2620,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3570,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1076 6),Z1828,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z519,Z3767,Z519,Z519⟩,(R (R u26 Z1292 26) u58 58),(R u71 Z1991 71),Z2817⟩,⟨⟨(R u7 Z701 7),Z4040,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u26 Z1487 26),(R u42 Z2224 42),(R u57 Z3014 57)⟩,⟨⟨Z931,(R (R Z4149 u50 50) u114 114),Z931,Z931⟩,Z1624,Z2393,Z3299⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3615,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1120 7),Z1852,(R u124 Z2690 124)⟩,⟨⟨Z576,Z3825,Z576,Z576⟩,Z1365,Z2028,Z2845⟩,⟨⟨Z749,Z4076,Z749,Z749⟩,Z1536,(R u124 Z2259 124),(R u57 Z3116 57)⟩,⟨Z966,(R u65 Z1673 65),Z2419,Z3335⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3661,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1158,(R Z1904 u69 69),Z2723⟩,⟨⟨Z619,Z3874,Z619,Z619⟩,Z1392,(R u57 (R u42 Z2070 42) 57),Z2880⟩,⟨⟨Z792,Z4096,Z792,Z792⟩,Z1562,(R Z2324 u105 105),Z3211⟩,⟨Z998,Z1751,Z2460,Z3390⟩⟩,⟨⟨⟨Z478,Z3722,Z478,Z478⟩,Z1204,(R u70 Z1946 70),(R u62 Z2768 62)⟩,⟨⟨(R u70 Z661 70),Z4019,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1450,Z2170,Z2911⟩,⟨⟨Z872,Z4127,Z872,Z872⟩,Z1582,(R u62 (R u42 Z2346 42) 62),(R (R Z3263 u123 123) u125 125)⟩,⟨Z1037,(R Z1794 u67 67),(R u57 Z2503 57),Z3488⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3577,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1091 70),Z1833,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R Z526 u67 67),Z3787,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1322,(R u71 Z1999 71),Z2832⟩,⟨⟨(R u71 Z717 71),Z4044,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u62 (R u26 Z1494 26) 62),Z2230,(R u124 (R u122 Z3091 122) 124)⟩,⟨⟨Z939,Z4157,Z939,Z939⟩,Z1636,Z2399,(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3632,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1129 7),Z1869,Z2700⟩,⟨⟨Z580,Z3830,Z580,Z580⟩,(R Z1373 u123 123),Z2040,Z2850⟩,⟨⟨(R Z760 u8 8),Z4081,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1541,(R u124 Z2269 124),(R u57 Z3123 57)⟩,⟨Z974,Z1694,Z2424,Z3353⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3689,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1172,(R u6 Z1915 6),Z2736⟩,⟨⟨(R Z628 u69 69),Z3878,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u124 Z1408 124),(R u57 Z2078 57),Z2885⟩,⟨⟨(R u1 Z804 1),Z4103,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1566,Z2329,Z3233⟩,⟨Z1002,(R Z1769 u3 3),Z2470,Z3427⟩⟩,⟨⟨⟨Z493,Z3735,Z493,Z493⟩,(R Z1213 u72 72),(R u70 Z1951 70),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R u70 Z670 70),Z4024,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1457,Z2193,(R u57 Z2922 57)⟩,⟨⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R (R Z4133 u50 50) u114 114),(R (R (R Z897 u66 66) u90 90) u114 114),(R (R (R Z897 u66 66) u90 90) u114 114)⟩,Z1586,(R (R Z2380 u106 106) u126 126),(R u62 Z3268 62)⟩,⟨Z1045,(R Z1798 u67 67),Z2594,Z3510⟩⟩⟩,⟨⟨⟨⟨Z187,Z3589,Z187,Z187⟩,(R u70 Z1099 70),Z1839,Z2657⟩,⟨⟨Z551,Z3801,Z551,Z551⟩,Z1343,(R u71 Z2004 71),Z2836⟩,⟨⟨(R u71 Z726 71),Z4065,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1509,(R u42 Z2238 42),(R u124 Z3095 124)⟩,⟨(R Z948 u67 67),Z1640,Z2410,Z3318⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3642,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1144 71),Z1880,Z2706⟩,⟨⟨(R Z601 u5 5),Z3839,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u26 Z1377 26),Z2048,Z2856⟩,⟨⟨Z772,Z4085,Z772,Z772⟩,Z1546,Z2297,(R u62 Z3173 62)⟩,⟨Z979,(R (R Z1716 u2 2) u50 50),Z2432,Z3376⟩⟩,⟨⟨⟨(R u42 (R u26 Z431 26) 42),Z3708,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,(R Z1184 u8 8),(R u6 Z1924 6),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z641 6),Z3882,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1418,(R u42 Z2121 42),Z2902⟩,⟨⟨(R u65 Z821 65),Z4107,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1571,(R u62 (R u42 Z2335 42) 62),Z3245⟩,⟨Z1013,Z1775,Z2482,Z3439⟩⟩,⟨⟨⟨Z503,Z3757,Z503,Z503⟩,(R u57 (R u26 Z1223 26) 57),(R u7 Z1967 7),Z2806⟩,⟨⟨(R u70 Z677 70),Z4028,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1477 u89 89) u125 125),Z2201,(R u57 Z2926 57)⟩,⟨⟨Z907,Z4139,Z907,Z907⟩,Z1610,Z2384,(R u62 Z3278 62)⟩,⟨(R Z1054 u69 69),Z1802,Z2616,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3606,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1105,Z1848,Z2680⟩,⟨⟨Z567,Z3816,Z567,Z567⟩,Z1347,Z2019,Z2840⟩,⟨⟨(R u71 Z732 71),(R (R Z4070 u50 50) u114 114),(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1532 u90 90) u126 126),(R u124 Z2255 124),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z952,(R u1 Z1653 1),Z2414,Z3327⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3653,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1152 71),Z1892,Z2716⟩,⟨⟨Z610,Z3861,Z610,Z610⟩,Z1383,(R Z2060 u72 72),Z2860⟩,⟨⟨Z784,Z4092,Z784,Z784⟩,Z1552,Z2306,(R u62 (R Z3181 u58 58) 62)⟩,⟨Z991,(R (R (R Z1744 u66 66) u106 106) u114 114),Z2440,Z3384⟩⟩,⟨⟨⟨Z448,Z3716,Z448,Z448⟩,Z1196,(R u70 Z1938 70),(R u62 Z2755 62)⟩,⟨⟨(R u6 Z648 6),Z3886,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1422 u90 90),(R (R u42 Z2140 42) u58 58),Z2907⟩,⟨⟨Z845,Z4123,Z845,Z845⟩,Z1576,(R u62 (R u42 Z2341 42) 62),(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z1027 u5 5),Z1783,Z2486,Z3446⟩⟩,⟨⟨⟨Z510,Z3761,Z510,Z510⟩,(R u57 Z1231 57),(R u7 Z1976 7),Z2810⟩,⟨⟨(R u7 Z694 7),Z4035,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1481,(R (R Z2219 u105 105) u123 123),(R u57 Z3010 57)⟩,⟨⟨Z925,Z4143,Z925,Z925⟩,Z1618,Z2388,(R u124 Z3295 124)⟩,⟨(R u6 Z1067 6),Z1820,Z2626,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3572,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1077 6),Z1829,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z521 u67 67),Z3769,(R Z521 u67 67),(R Z521 u67 67)⟩,(R (R u26 Z1293 26) u58 58),(R u71 Z1993 71),Z2823⟩,⟨⟨(R u7 Z704 7),(R (R Z4041 u50 50) u114 114),(R u7 Z704 7),(R u7 Z704 7)⟩,(R u62 (R u26 Z1488 26) 62),(R u42 Z2225 42),(R u57 Z3015 57)⟩,⟨⟨Z933,(R (R Z4152 u50 50) u114 114),Z933,Z933⟩,Z1628,Z2394,Z3300⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3616,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1122 7),Z1857,(R u124 Z2691 124)⟩,⟨⟨Z577,Z3826,Z577,Z577⟩,(R (R Z1370 u89 89) u123 123),(R Z2033 u8 8),Z2846⟩,⟨⟨Z752,Z4077,Z752,Z752⟩,Z1537,(R u124 Z2266 124),(R u57 Z3117 57)⟩,⟨Z969,(R u65 Z1679 65),Z2420,Z3337⟩⟩,⟨⟨⟨Z391,Z3663,Z391,Z391⟩,Z1163,Z1905,Z2724⟩,⟨⟨Z622,Z3875,Z622,Z622⟩,(R Z1400 u60 60),(R u57 (R u42 Z2072 42) 57),Z2881⟩,⟨⟨(R u1 Z795 1),Z4097,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1563,(R (R Z2325 u105 105) u125 125),Z3221⟩,⟨Z999,Z1754,Z2461,Z3410⟩⟩,⟨⟨⟨Z481,Z3724,Z481,Z481⟩,Z1207,(R u70 Z1947 70),(R Z2776 u50 50)⟩,⟨⟨(R u70 Z664 70),Z4020,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1451,Z2183,(R u57 Z2919 57)⟩,⟨⟨(R (R Z892 u66 66) u90 90),Z4128,(R (R Z892 u66 66) u90 90),(R (R Z892 u66 66) u90 90)⟩,Z1583,(R u62 (R u42 Z2348 42) 62),Z3264⟩,⟨Z1039,(R Z1795 u67 67),(R u57 Z2505 57),Z3491⟩⟩⟩,⟨⟨⟨⟨Z141,Z3578,Z141,Z141⟩,(R u70 Z1093 70),Z1834,Z2647⟩,⟨⟨Z527,Z3789,Z527,Z527⟩,Z1327,(R u71 Z2000 71),Z2833⟩,⟨⟨(R u71 Z720 71),Z4047,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u62 Z1496 62),Z2232,(R u124 (R u122 Z3092 122) 124)⟩,⟨⟨Z942,Z4158,Z942,Z942⟩,Z1637,Z2401,Z3310⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3633,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1130 7),(R Z1874 u5 5),Z2701⟩,⟨⟨Z590,Z3833,Z590,Z590⟩,(R (R Z1374 u89 89) u123 123),Z2042,Z2853⟩,⟨⟨(R Z763 u8 8),Z4082,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1543,(R Z2271 u106 106),(R u57 Z3124 57)⟩,⟨Z976,(R u42 Z1695 42),Z2425,Z3372⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3690,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1176,(R u6 Z1918 6),Z2742⟩,⟨⟨Z633,Z3879,Z633,Z633⟩,Z1409,(R u57 Z2080 57),Z2890⟩,⟨⟨(R u1 Z806 1),Z4104,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1567,(R u42 Z2330 42),Z3234⟩,⟨Z1003,(R Z1772 u3 3),Z2472,Z3433⟩⟩,⟨⟨⟨(R Z495 u3 3),Z3737,(R Z495 u3 3),(R Z495 u3 3)⟩,(R Z1214 u72 72),Z1952,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u70 Z673 70),(R (R Z4025 u50 50) u114 114),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1462,Z2194,(R u57 Z2923 57)⟩,⟨⟨Z898,Z4134,Z898,Z898⟩,Z1587,(R (R Z2381 u106 106) u126 126),Z3272⟩,⟨Z1048,Z1799,Z2606,Z3512⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3591,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1100 70),Z1841,Z2666⟩,⟨⟨Z552,Z3803,Z552,Z552⟩,Z1344,Z2005,Z2837⟩,⟨⟨(R u71 Z727 71),Z4067,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1510,Z2241,(R u124 Z3096 124)⟩,⟨(R Z949 u67 67),(R u1 Z1644 1),Z2411,Z3319⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3645,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1146 71),Z1883,Z2707⟩,⟨⟨(R Z602 u5 5),Z3840,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u26 Z1378 26),Z2051,Z2857⟩,⟨⟨Z775,Z4086,Z775,Z775⟩,Z1547,Z2299,(R u62 Z3174 62)⟩,⟨Z982,Z1720,Z2433,Z3378⟩⟩,⟨⟨⟨(R u26 Z433 26),Z3710,(R u26 Z433 26),(R u26 Z433 26)⟩,(R Z1187 u8 8),(R u6 Z1925 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u6 Z642 6),Z3883,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u124 Z1419 124),(R u42 Z2124 42),Z2904⟩,⟨⟨(R u65 Z824 65),Z4108,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1572,(R u62 Z2337 62),Z3246⟩,⟨Z1015,Z1777,Z2483,Z3441⟩⟩,⟨⟨⟨Z504,Z3758,Z504,Z504⟩,(R u57 (R u26 Z1225 26) 57),(R u7 Z1968 7),Z2807⟩,⟨⟨(R u70 Z679 70),Z4031,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1478 u125 125),Z2205,(R u57 Z2927 57)⟩,⟨⟨Z913,(R (R Z4140 u50 50) u114 114),Z913,Z913⟩,Z1611,Z2385,(R u62 Z3279 62)⟩,⟨(R Z1056 u69 69),Z1803,Z2618,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3610,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1110,Z1849,(R u124 Z2681 124)⟩,⟨⟨Z570,Z3817,Z570,Z570⟩,Z1348,Z2022,Z2841⟩,⟨⟨Z735,Z4071,Z735,Z735⟩,(R (R Z1533 u90 90) u126 126),Z2256,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z962,(R u1 Z1656 1),Z2415,Z3328⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3654,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1153 71),Z1895,Z2719⟩,⟨⟨Z613,Z3866,Z613,Z613⟩,(R u26 Z1386 26),(R Z2061 u72 72),Z2863⟩,⟨⟨(R Z786 u72 72),Z4093,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1553,Z2311,(R u62 Z3182 62)⟩,⟨Z992,(R (R (R Z1745 u66 66) u106 106) u114 114),Z2456,Z3385⟩⟩,⟨⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),Z3718,(R (R (R Z472 u66 66) u90 90) u106 106),(R (R (R Z472 u66 66) u90 90) u106 106)⟩,Z1198,(R u70 Z1940 70),(R u62 Z2761 62)⟩,⟨⟨(R u6 Z650 6),Z4015,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1428,(R (R u42 Z2141 42) u58 58),Z2908⟩,⟨⟨(R u26 Z847 26),Z4124,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1578,(R u42 Z2342 42),(R (R Z3259 u123 123) u125 125)⟩,⟨Z1032,Z1784,Z2487,Z3456⟩⟩,⟨⟨⟨Z512,Z3762,Z512,Z512⟩,(R u57 Z1232 57),(R u7 Z1977 7),Z2811⟩,⟨⟨(R u7 Z695 7),Z4036,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u26 Z1482 26),(R (R Z2220 u105 105) u123 123),(R u57 Z3011 57)⟩,⟨⟨Z926,Z4146,Z926,Z926⟩,Z1619,Z2389,(R u124 Z3296 124)⟩,⟨(R u6 Z1069 6),Z1823,Z2627,Z3566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1650216 ok1650216)
