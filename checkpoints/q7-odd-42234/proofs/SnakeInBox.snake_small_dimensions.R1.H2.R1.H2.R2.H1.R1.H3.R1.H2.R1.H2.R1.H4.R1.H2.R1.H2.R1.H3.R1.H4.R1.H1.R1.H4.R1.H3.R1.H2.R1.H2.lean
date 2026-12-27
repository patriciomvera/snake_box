import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2398580 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3359063) (lf 286739) (lf 286739)) (node (lf 129204361732267) (lf 138552827412566) (lf 129204361732267) (lf 129204361732267)) (lf 7449731143) (lf 128108608430249)) (node (node (lf 1695919) (lf 11275378728) (lf 1695919) (lf 1695919)) (lf 11363716797751741530148) (lf 48934106603593) (lf 132507192090831)) (node (node (lf 119309428007063) (lf 11274616849) (lf 119309428007063) (lf 119309428007063)) (lf 12752076954) (lf 68725718556701) (lf 16711884985)) (node (node (lf 123708011454617) (lf 105565196386356) (lf 123708011454617) (lf 123708011454617)) (lf 125908377182403) (lf 7181475939) (lf 3326221))) (node (node (node (lf 303109) (lf 3424613) (lf 303109) (lf 303109)) (node (lf 11879686309) (lf 139653010145376) (lf 11879686309) (lf 11879686309)) (lf 123709085573321) (lf 61030211084363)) (node (node (lf 10403094675) (lf 15436128358) (lf 10403094675) (lf 10403094675)) (lf 35737953558581) (lf 66526963769369) (lf 132507192107217)) (node (node (lf 14698127515) (lf 15033171985) (lf 14698127515) (lf 14698127515)) (lf 16980025501) (lf 1826911) (lf 8523735103)) (node (node (lf 55528894341157) (lf 117659958689846) (lf 55528894341157) (lf 55528894341157)) (lf 118210990497987) (lf 107598678076773038304034852) (lf 3440925))) (node (node (node (lf 79790579942186610048679940) (lf 3391859) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12819226795) (lf 136355548954736) (lf 12819226795) (lf 12819226795)) (lf 51132995624981) (lf 68727060930661)) (node (node (lf 6641530511650192507012) (lf 12080021511) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35737953443865) (lf 119311307448473) (lf 1007715)) (node (node (lf 14832378013) (lf 92369177608216) (lf 14832378013) (lf 14832378013)) (lf 12819292335) (lf 140202833862875) (lf 8523620417)) (node (node (lf 56628540153895) (lf 126456722931776) (lf 56628540153895) (lf 56628540153895)) (lf 128107668906181) (lf 13208337187768711561254) (lf 3506485))) (node (node (node (lf 1417349) (lf 3391869) (lf 1417349) (lf 1417349)) (lf 132503030833321) (lf 120960776315028) (lf 1135039063399416036)) (node (node (lf 100615985504407) (lf 15301640199) (lf 100615985504407) (lf 100615985504407)) (lf 136902151184565) (lf 122610379350219) (lf 7852433461)) (node (node (lf 14966579355) (lf 98967321215016) (lf 14966579355) (lf 14966579355)) (lf 13624713411) (lf 1843297) (lf 3260675)) (node (node (lf 89462576903014139050622984) (lf 139651399532616) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 120410416439491) (lf 62129454227529) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (node (lf 11745452195) (lf 126458467762266) (lf 11745452195) (lf 11745452195)) (lf 14966989007) (lf 136904835899593)) (node (node (lf 270353) (lf 12885426181) (lf 270353) (lf 270353)) (lf 11363716797751741415444) (lf 66526963769431) (lf 140203907735727)) (node (node (lf 101715631349897) (lf 12214255633) (lf 101715631349897) (lf 101715631349897)) (lf 2072769) (lf 123709890977949) (lf 8389615723)) (node (node (lf 3422871587) (lf 119858847760436) (lf 3422871587) (lf 3422871587)) (lf 1026937276495052932) (lf 6913024067) (lf 3260687))) (node (node (node (lf 1351813) (lf 3359079) (lf 1351813) (lf 1351813)) (node (lf 15906218149) (lf 136354743648356) (lf 15906218149) (lf 15906218149)) (lf 1008921229322158224) (lf 130857723322570)) (node (node (lf 46730922074131) (lf 16644087928) (lf 46730922074131) (lf 46730922074131)) (lf 35737953558569) (lf 136903762043093) (lf 132507057856721)) (node (node (lf 1286173) (lf 15435874321) (lf 1286173) (lf 1286173)) (lf 35738356211743) (lf 69825498701911) (lf 17114587327)) (node (node (lf 125905692565667) (lf 126456051843126) (lf 125905692565667) (lf 125905692565667)) (lf 8486466157489772093574) (lf 129757943210180) (lf 3227943))) (node (node (node (lf 6198790635083801870468) (lf 3539315) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040583343) (lf 139654620758136) (lf 16040583343) (lf 16040583343)) (lf 51132995510293) (lf 68726792429645)) (node (node (lf 1237015) (lf 12885426183) (lf 1237015) (lf 1237015)) (lf 106115288719541) (lf 136904298930329) (lf 811059)) (node (node (lf 1302559) (lf 109961363914776) (lf 1302559) (lf 1302559)) (lf 9371810785588483047582) (lf 123710025162911) (lf 8389533793)) (node (node (lf 96218610196643) (lf 138551351017536) (lf 96218610196643) (lf 96218610196643)) (lf 8560226109437932765320) (lf 1908841) (lf 3424567))) (node (node (node (lf 385041) (lf 3506557) (lf 385041) (lf 385041)) (lf 8855234388183685070992) (lf 1761367) (lf 1135039063399366828)) (node (node (lf 7895918115861830975622) (lf 15704342535) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115288604825) (lf 120960977551514) (lf 2039991)) (node (node (lf 8191210140627843104918) (lf 116559507521576) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 46734143692867) (lf 123710025212065) (lf 3449251)) (node (node (lf 89464347826477860678582280) (lf 126458065109076) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 119860593516738) (lf 57731139051561) (lf 3457353)))) (node (node (node (node (lf 1597575) (lf 3440987) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 138553095848026) (lf 1417261) (lf 1417261)) (lf 16040714443) (lf 136905372803241)) (node (node (lf 1319057) (lf 14362001413) (lf 1319057) (lf 1319057)) (lf 34638307680279) (lf 66526426882073) (lf 9372026984762366017742)) (node (node (lf 7969822186296669536392) (lf 13422362641) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 2072749) (lf 139103322218709) (lf 8255266907)) (node (node (lf 1351717) (lf 128654940913716) (lf 1351717) (lf 1351717)) (lf 56629748359235) (lf 57731139018789) (lf 3277079))) (node (node (node (lf 319495) (lf 3506535) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 131956831289446) (lf 4228259887) (lf 4228259887)) (lf 5704933443) (lf 1941613)) (node (node (lf 46732801155093) (lf 17046741118) (lf 46732801155093) (lf 46732801155093)) (lf 66524279136297) (lf 123709622509721) (lf 8892402629997261095088)) (node (node (lf 6241361941) (lf 16107044881) (lf 6241361941) (lf 6241361941)) (lf 12953575607) (lf 52232909938719) (lf 8523849841)) (node (node (lf 125906229469349) (lf 138550679928886) (lf 125906229469349) (lf 125906229469349)) (lf 99135754527527676485877828) (lf 129757741613220) (lf 3522857))) (node (node (node (lf 368657) (lf 3424633) (lf 368657) (lf 368657)) (lf 35737416605737) (lf 102762974708232082422267924) (lf 132507057873069)) (node (node (lf 47830836387863) (lf 14227767303) (lf 47830836387863) (lf 47830836387863)) (lf 106115288719529) (lf 9150562459341049888920) (lf 8121131109)) (node (node (lf 6375596055) (lf 123155503644696) (lf 6375596055) (lf 6375596055)) (lf 106115288670369) (lf 140202699612375) (lf 8121098305)) (node (node (lf 127005875314855) (lf 119860189937736) (lf 127005875314855) (lf 127005875314855)) (lf 1663051) (lf 57731273498665) (lf 3244351))) (node (node (node (lf 1302673) (lf 3506559) (lf 1302673) (lf 1302673)) (lf 3691405347) (lf 12617969311018801217558) (lf 69826572574823)) (node (node (lf 1253401) (lf 16643981319) (lf 1253401) (lf 1253401)) (lf 7084382990303170461848) (lf 68725987057755) (lf 1892567)) (node (node (lf 87046200935750735069642768) (lf 125355600674856) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 55531042021443) (lf 123709890896033) (lf 3383707)) (node (node (lf 101716705222793) (lf 139652204838996) (lf 101716705222793) (lf 101716705222793)) (lf 6241787981) (lf 66527500509225) (lf 3342667)))) (node (node (node (node (lf 873787397950718084) (lf 3440993) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879686315) (lf 128657893703776) (lf 11879686315) (lf 11879686315)) (lf 8781650092566125297862) (lf 8855486620552901755048)) (node (node (lf 1812111379) (lf 15033475168) (lf 1812111379) (lf 1812111379)) (lf 11437260579666835947542) (lf 66526426865737) (lf 9372022478413690945710)) (node (node (lf 1270031589472165906) (lf 14362001425) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 16980123829) (lf 1008927827197329564) (lf 16980484317)) (node (node (lf 55528894275619) (lf 139650057355316) (lf 55528894275619) (lf 55528894275619)) (lf 56630687883331) (lf 107598678076773038304280612) (lf 3473689))) (node (node (node (lf 1368199) (lf 3457387) (lf 1368199) (lf 1368199)) (node (lf 11879702699) (lf 131957099724906) (lf 11879702699) (lf 11879702699)) (lf 5839151123) (lf 59930565189709)) (node (node (lf 117108525670547) (lf 10200743943) (lf 117108525670547) (lf 117108525670547)) (lf 66524816023605) (lf 123709622493385) (lf 1007733)) (node (node (lf 1286299) (lf 16912449553) (lf 1286299) (lf 1286299)) (lf 106115691372703) (lf 69825364418591) (lf 8523817057)) (node (node (lf 8412526040113556504708) (lf 117660629778496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 99135754527527676485861384) (lf 61029808136231) (lf 3375413))) (node (node (node (lf 9887797121271134814212) (lf 3539321) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 106114751783081) (lf 119311307415701) (lf 139104396091621)) (node (node (lf 84022336846697872777953286) (lf 14630469639) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 136901614297257) (lf 52232909905995) (lf 8389566549)) (node (node (lf 12819112095) (lf 131951596797976) (lf 12819112095) (lf 12819112095)) (lf 5570601027) (lf 8265145767599913156766) (lf 3187075)) (node (node (lf 8486322024707295297670) (lf 128656283091016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 58829979607107) (lf 66527500755017) (lf 3547567))) (node (node (node (lf 1433735) (lf 1187845) (lf 1433735) (lf 1433735)) (lf 31339638579221) (lf 14967038103) (lf 69826438291535)) (node (node (lf 84628054252196339615170568) (lf 17046683655) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1564843) (lf 68725718605901) (lf 2039929)) (node (node (lf 123705863954585) (lf 136350717116456) (lf 123705863954585) (lf 123705863954585)) (lf 55531042086981) (lf 1013431976714698912) (lf 3178765)) (node (node (lf 8560118005452542083208) (lf 126458199326806) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6376005711) (lf 132506789404873) (lf 3424597))))) (node (node (node (node (node (lf 548883) (lf 3408215) (lf 548883) (lf 548883)) (node (lf 11611234467) (lf 139652339056726) (lf 11611234467) (lf 11611234467)) (lf 7449862223) (lf 136905372803301)) (node (node (lf 927837191354318982) (lf 12080685108) (lf 927837191354318982) (lf 927837191354318982)) (lf 11363716797751741530132) (lf 66526426882133) (lf 132507192090799)) (node (node (lf 119307817394325) (lf 11275477032) (lf 119307817394325) (lf 119307817394325)) (lf 1581237) (lf 105181121531399715726917660) (lf 136904835801273)) (node (node (lf 7084274890716363292816) (lf 109963242962996) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 125908377215173) (lf 6778806339) (lf 3162383))) (node (node (node (lf 565253) (lf 3457381) (lf 565253) (lf 565253)) (node (lf 1450157) (lf 126459138850916) (lf 1450157) (lf 1450157)) (lf 132505178595529) (lf 109412288176133265261609034)) (node (node (lf 84672462880915) (lf 15704563818) (lf 84672462880915) (lf 84672462880915)) (lf 31339772813353) (lf 66526426767385) (lf 132507192107185)) (node (node (lf 120407194820755) (lf 15033573472) (lf 120407194820755) (lf 120407194820755)) (lf 1135012671294636188) (lf 53332690034775) (lf 14093884496544365527102)) (node (node (lf 88253503491431971867082756) (lf 119858981978166) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 127007083520195) (lf 130307766132933) (lf 3211553))) (node (node (node (lf 79791760533807327459983364) (lf 3424627) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16040452267) (lf 138554572243056) (lf 16040452267) (lf 16040452267)) (lf 46734814781461) (lf 62129722662989)) (node (node (lf 7822122132367603810436) (lf 12080701492) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 66524816023593) (lf 136903762026649) (lf 1007699)) (node (node (lf 1286293) (lf 98966247473176) (lf 1286293) (lf 1286293)) (lf 17114325175) (lf 123710025195679) (lf 8389599345)) (node (node (lf 56628540137507) (lf 128655746220096) (lf 56628540137507) (lf 56628540137507)) (lf 128107132035209) (lf 13208364209916567142438) (lf 3522869))) (node (node (node (lf 1417373) (lf 3416479) (lf 1417373) (lf 1417373)) (lf 132504104607917) (lf 118761551593620) (lf 1080994218402152620)) (node (node (lf 118208171548823) (lf 15301927012) (lf 118208171548823) (lf 118208171548823)) (lf 101716973658265) (lf 122610379350171) (lf 2089209)) (node (node (lf 12819095703) (lf 100066832859176) (lf 12819095703) (lf 12819095703)) (lf 13624729795) (lf 106389051217826615441096736) (lf 3326211)) (node (node (lf 89464347826477860678582308) (lf 117661971955796) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 129206509461699) (lf 62129454227497) (lf 3342663)))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 1597573) (lf 1597573)) (node (lf 15772016811) (lf 128657491050586) (lf 15772016811) (lf 15772016811)) (lf 16040730831) (lf 136904835899561)) (node (node (lf 401425) (lf 12885991488) (lf 401425) (lf 401425)) (lf 12416622741) (lf 53332287348761) (lf 131407411994799)) (node (node (lf 6789122479188201341064) (lf 12215001142) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1482925) (lf 139103053766869) (lf 8389615707)) (node (node (lf 11208532131) (lf 123157382692916) (lf 11208532131) (lf 11208532131)) (lf 1026937276696404100) (lf 6913024035) (lf 3326223))) (node (node (node (lf 1613957) (lf 3408231) (lf 1613957) (lf 1613957)) (node (lf 1941677) (lf 138553766936676) (lf 1941677) (lf 1941677)) (lf 1080978823360086160) (lf 130857723322538)) (node (node (lf 46732801122323) (lf 16912449541) (lf 46732801122323) (lf 46732801122323)) (lf 35737953558553) (lf 119311441764505) (lf 132506789224625)) (node (node (lf 1946378261) (lf 15436226662) (lf 1946378261) (lf 1946378261)) (lf 69823350956087) (lf 53332690001951) (lf 140203773386943)) (node (node (lf 125906229436579) (lf 128655075131446) (lf 125906229436579) (lf 125906229436579)) (lf 8486466157489704943750) (lf 129757943210148) (lf 3375401))) (node (node (node (lf 7379382255801213173892) (lf 3252619) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8781505959783715651750) (lf 139654889193596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 102762974726248130400632900) (lf 68726792429613)) (node (node (lf 30238247673875) (lf 12886007872) (lf 30238247673875) (lf 30238247673875)) (lf 101717107974313) (lf 136903761928345) (lf 679987)) (node (node (lf 4228128799) (lf 116558433779736) (lf 4228128799) (lf 4228128799)) (lf 1581121) (lf 140202833862863) (lf 8389533761)) (node (node (lf 100616656707747) (lf 139650862661696) (lf 100616656707747) (lf 100616656707747)) (lf 8560262138234951729288) (lf 62129454243941) (lf 3473719))) (node (node (node (lf 647185) (lf 3383707) (lf 647185) (lf 647185)) (lf 3691421747) (lf 48934106488855) (lf 1957999)) (node (node (lf 7896026202252887867526) (lf 15704580202) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 136902151184553) (lf 122060489179290) (lf 2089191)) (node (node (lf 1318945) (lf 117659019165736) (lf 1318945) (lf 1318945)) (lf 55530236715075) (lf 123710025179345) (lf 3482023)) (node (node (lf 89464347826477860678565896) (lf 131955623329876) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 128656686538946) (lf 66528037642313) (lf 3490121)))) (node (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (node (lf 3020251173) (lf 139652607492186) (lf 3020251173) (lf 3020251173)) (lf 14966972615) (lf 132506789159081)) (node (node (lf 1450129) (lf 14362386518) (lf 1450129) (lf 1450129)) (lf 30239992635415) (lf 53332287332425) (lf 9372026984762366017710)) (node (node (lf 7969822190145161576584) (lf 13422960712) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 2072733) (lf 123709890928797) (lf 2072701)) (node (node (lf 29139809902627) (lf 131953475846196) (lf 29139809902627) (lf 29139809902627)) (lf 47834058006599) (lf 59930162274341) (lf 3375385))) (node (node (node (lf 581639) (lf 3539303) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 136354877866086) (lf 4228243495) (lf 4228243495)) (lf 5704933395) (lf 62129722712165)) (node (node (lf 46732801187861) (lf 139271) (lf 46732801187861) (lf 46732801187861)) (lf 66524279136281) (lf 136903762043081) (lf 1085498367919390896)) (node (node (lf 10478164982626875818004) (lf 16107315312) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 12953575599) (lf 69825364451407) (lf 8523849825)) (node (node (lf 125906229502117) (lf 139650191573046) (lf 125906229502117) (lf 125906229502117)) (lf 99135754491495030974873608) (lf 1892455) (lf 3178801))) (node (node (node (lf 630801) (lf 3449251) (lf 630801) (lf 630801)) (lf 91882494582086001678942224) (lf 102762974726246480931749908) (lf 139104127639781)) (node (node (lf 47832447000599) (lf 14228185172) (lf 47832447000599) (lf 47832447000599)) (lf 106115288719513) (lf 9150593986187843141784) (lf 8121131093)) (node (node (lf 6375858207) (lf 125354526933016) (lf 6375858207) (lf 6375858207)) (lf 869299194036617376) (lf 122610245099679) (lf 8120967233)) (node (node (lf 100617059360931) (lf 123158724870216) (lf 100617059360931) (lf 100617059360931)) (lf 50032947060803) (lf 66528037642343) (lf 3350935))) (node (node (node (lf 1433745) (lf 1089543) (lf 1433745) (lf 1433745)) (lf 3691405331) (lf 12617996333166656798742) (lf 69826438324327)) (node (node (lf 13745439023113) (lf 16644104312) (lf 13745439023113) (lf 13745439023113)) (lf 9150449853405433594024) (lf 51133398294605) (lf 1892535)) (node (node (lf 87046201075363972919820304) (lf 126455112319016) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 46734412161093) (lf 1013431976714764496) (lf 3178761)) (node (node (lf 6789194545579406164104) (lf 119861129461846) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6241755205) (lf 132506789404901) (lf 3342673)))) (node (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 11611234469) (lf 131956428636256) (lf 11611234469) (lf 11611234469)) (lf 1712209) (lf 9150634525732254580904)) (node (node (lf 3422740499) (lf 15301640197) (lf 3422740499) (lf 3422740499)) (lf 11437233557518980268054) (lf 48933972287513) (lf 1974385)) (node (node (lf 10671595675) (lf 14362484822) (lf 10671595675) (lf 10671595675)) (lf 16980123821) (lf 1135030266232520860) (lf 16980476124)) (node (node (lf 29140078370853) (lf 105565330604086) (lf 29140078370853) (lf 29140078370853)) (lf 56630687948871) (lf 107598382910851810972958756) (lf 3490073))) (node (node (node (lf 1630343) (lf 3285391) (lf 1630343) (lf 1630343)) (node (lf 11879702695) (lf 136355146301546) (lf 11879702695) (lf 11879702695)) (lf 1744981) (lf 59930565189677)) (node (node (lf 117108525703317) (lf 10201653272) (lf 117108525703317) (lf 117108525703317)) (lf 31339638497305) (lf 136904298930389) (lf 958563)) (node (node (lf 14832345243) (lf 16912621692) (lf 14832345243) (lf 14832345243)) (lf 140200686117047) (lf 105785658228184424664121374) (lf 8523817025)) (node (node (lf 1368103) (lf 119859653066816) (lf 1368103) (lf 1368103)) (lf 119310502125765) (lf 13208364209916567371846) (lf 3391797))) (node (node (node (lf 1286289) (lf 3187075) (lf 1286289) (lf 1286289)) (lf 132503030849705) (lf 121510330671253) (lf 132507057823917)) (node (node (lf 84023517438318590189256710) (lf 14630838362) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 136901614297241) (lf 104576584825608357357961290) (lf 8389566517)) (node (node (lf 14966595743) (lf 136349643374616) (lf 14966595743) (lf 14966595743)) (lf 5033746499) (lf 9371954918371161129118) (lf 3195139)) (node (node (lf 1384489) (lf 131954818023496) (lf 1384489) (lf 1384489)) (lf 12175256455500821782594) (lf 66527500754985) (lf 3457347))) (node (node (node (lf 1695879) (lf 1089553) (lf 1695879) (lf 1695879)) (lf 29140480991253) (lf 999917878962077846) (lf 69826438291503)) (node (node (lf 84628054252200188107210760) (lf 17046757502) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1564827) (lf 68725718605853) (lf 13872496542763149099064)) (node (node (lf 123708011454623) (lf 138549740404776) (lf 123708011454623) (lf 123708011454623)) (lf 97926681079912863791333380) (lf 1013431976446263456) (lf 3195149)) (node (node (lf 8560118009301034123400) (lf 128657222615126) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5302214727) (lf 132506789404841) (lf 3473749))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424599) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 129204227498147) (lf 123159932829786) (lf 129204227498147) (lf 129204227498147)) (lf 14027448523) (lf 132506789388489)) (node (node (lf 1187857) (lf 12214255621) (lf 1187857) (lf 1187857)) (lf 93091568007182266614972436) (lf 48934106603545) (lf 140203907735783)) (node (node (lf 101715094446217) (lf 12080021521) (lf 101715094446217) (lf 101715094446217)) (lf 1581229) (lf 123709890978005) (lf 136904768684216)) (node (node (lf 1335331) (lf 116560312827956) (lf 1335331) (lf 1335331)) (lf 954873085387358340) (lf 6778806307) (lf 3211535))) (node (node (node (lf 1122437) (lf 3506533) (lf 1122437) (lf 1122437)) (node (lf 15906250925) (lf 128658162139236) (lf 15906250925) (lf 15906250925)) (lf 132506252353743) (lf 109412288167125515646877738)) (node (node (lf 1220629) (lf 16107217008) (lf 1220629) (lf 1220629)) (lf 31339772813337) (lf 123709622509781) (lf 132507192074449)) (node (node (lf 14698143899) (lf 15301640209) (lf 14698143899) (lf 14698143899)) (lf 1564735) (lf 69825498701915) (lf 17114718431)) (node (node (lf 125905424130211) (lf 123157516910646) (lf 125905424130211) (lf 125905424130211)) (lf 127007486189767) (lf 128108474179749) (lf 3244321))) (node (node (node (lf 79791760605864921497911300) (lf 3473779) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12819226791) (lf 139654083887216) (lf 12819226791) (lf 12819226791)) (lf 51133264076821) (lf 62129722662957)) (node (node (lf 7822230220957683957892) (lf 12214255623) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 66524816023577) (lf 136904298930377) (lf 1007667)) (node (node (lf 14832345237) (lf 100065759117336) (lf 14832345237) (lf 14832345237)) (lf 17114325167) (lf 123710025162959) (lf 8389599329)) (node (node (lf 56628540203047) (lf 131954281152576) (lf 56628540203047) (lf 56628540203047)) (lf 8560262142083443769540) (lf 13208364209366475784230) (lf 3359031))) (node (node (node (lf 94568470151300) (lf 3441021) (lf 94568470151300) (lf 94568470151300)) (lf 132504104607913) (lf 120960574849172) (lf 1135039063399415980)) (node (node (lf 118209782161559) (lf 15435874311) (lf 118209782161559) (lf 118209782161559)) (lf 136901614280873) (lf 122060556427466) (lf 2040039)) (node (node (lf 14966579351) (lf 105564391079976) (lf 14966579351) (lf 14966579351)) (lf 111063963566275) (lf 123710025212121) (lf 3350935)) (node (node (lf 89464347790445215167578120) (lf 119860995244116) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 129207314800843) (lf 66527500738633) (lf 3375433)))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 15771984035) (lf 131956025983066) (lf 15771984035) (lf 15771984035)) (lf 13893198023) (lf 128108474212521)) (node (node (lf 663569) (lf 13422862408) (lf 663569) (lf 663569)) (lf 12148056213) (lf 66526426882121) (lf 140203773485263)) (node (node (lf 7969714099905612644488) (lf 12885426193) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1482909) (lf 121510733455517) (lf 8523833451)) (node (node (lf 11476967587) (lf 125356405981236) (lf 11476967587) (lf 11476967587)) (lf 1630279) (lf 1876069) (lf 3490067))) (node (node (node (lf 73735) (lf 3424615) (lf 73735) (lf 73735)) (node (lf 1433647) (lf 139653278580836) (lf 1433647) (lf 1433647)) (lf 5839167571) (lf 129758144315562)) (node (node (lf 29139004497941) (lf 16912523388) (lf 29139004497941) (lf 29139004497941)) (lf 66524816023607) (lf 123709622509769) (lf 1085498367919587536)) (node (node (lf 2214830101) (lf 15704342545) (lf 2214830101) (lf 2214830101)) (lf 69823216672815) (lf 52232909938767) (lf 140203706269886)) (node (node (lf 99517413531813) (lf 131953610063926) (lf 99517413531813) (lf 99517413531813)) (lf 1646665) (lf 1062977070777794724) (lf 3408169))) (node (node (node (lf 7379454313395251101828) (lf 3375481) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1450033) (lf 102762089264516544363790356) (lf 132507057873125)) (node (node (lf 47830433718291) (lf 13422362631) (lf 47830433718291) (lf 47830433718291)) (lf 101717107974297) (lf 8265118743802991411352) (lf 13651140117477859147826)) (node (node (lf 6375596059) (lf 117657945423896) (lf 6375596059) (lf 6375596059)) (lf 35738356162593) (lf 140202833862815) (lf 8389402689)) (node (node (lf 100617059377319) (lf 116561655005256) (lf 100617059377319) (lf 100617059377319)) (lf 8560262142083443769480) (lf 66527500755045) (lf 3506487))) (node (node (node (lf 647199) (lf 3441023) (lf 647199) (lf 647199)) (lf 3557187619) (lf 12617996333166656897094) (lf 62129856929895)) (node (node (lf 7896026205551489900678) (lf 16107044871) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 136902151184537) (lf 1810525) (lf 2089175)) (node (node (lf 35736342732825) (lf 119858042454056) (lf 35736342732825) (lf 35736342732825)) (lf 46734412128323) (lf 123710025113761) (lf 3514795)) (node (node (lf 101716705222821) (lf 136353669906516) (lf 101716705222821) (lf 101716705222821)) (lf 5167996997) (lf 66528037642281) (lf 3539273)))) (node (node (node (node (lf 1597587) (lf 3342685) (lf 1597587) (lf 1597587)) (node (lf 3288703013) (lf 125359358771296) (lf 3288703013) (lf 3288703013)) (lf 16040714439) (lf 136904835670185)) (node (node (lf 1712273) (lf 14630469637) (lf 1712273) (lf 1712273)) (lf 34638307581975) (lf 66526963769429) (lf 8855513644349823500462)) (node (node (lf 7969822190145161560200) (lf 14227767313) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12953493677) (lf 139103322218653) (lf 8389501021)) (node (node (lf 55528088969251) (lf 136351522422836) (lf 55528088969251) (lf 55528088969251)) (lf 56630151028807) (lf 64328208785445) (lf 3408153))) (node (node (node (lf 1122439) (lf 3391851) (lf 1122439) (lf 1122439)) (node (lf 7449468967) (lf 138553901154406) (lf 7449468967) (lf 7449468967)) (lf 6107619411) (lf 68727060930667)) (node (node (lf 86321931657363) (lf 1187847) (lf 86321931657363) (lf 86321931657363)) (lf 35737953542185) (lf 119311441666201) (lf 1085498367650955440)) (node (node (lf 10805813403) (lf 16643981329) (lf 10805813403) (lf 10805813403)) (lf 12953575583) (lf 69825364451359) (lf 8523849793)) (node (node (lf 6641602578041397330052) (lf 109964048269376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 99135754527523827993837576) (lf 61029942616103) (lf 3211569))) (node (node (node (lf 630789) (lf 3473785) (lf 630789) (lf 630789)) (lf 91882494649641645491191824) (lf 102762974726248130400518164) (lf 130307900350637)) (node (node (lf 47832446984211) (lf 14362001415) (lf 47832446984211) (lf 47832446984211)) (lf 136902151184567) (lf 1794139) (lf 8121131061)) (node (node (lf 10805829787) (lf 126454038577176) (lf 10805829787) (lf 10805829787)) (lf 4765294659) (lf 140202699612367) (lf 7584096321)) (node (node (lf 8486322021408760414342) (lf 125357748158536) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 58829979623499) (lf 62129454243913) (lf 3375425))) (node (node (node (lf 1695889) (lf 1106053) (lf 1695889) (lf 1695889)) (lf 1482805) (lf 12617996332616565440534) (lf 61030076833871)) (node (node (lf 84626873552489231146975240) (lf 16912449543) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 9150449853405433594008) (lf 68725718605909) (lf 1761463)) (node (node (lf 123705863954589) (lf 128654135607336) (lf 123705863954589) (lf 123705863954589)) (lf 55530505183301) (lf 8302034753247350751392) (lf 3211529)) (node (node (lf 8560118009301034123428) (lf 123159664394326) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7315628109) (lf 136904835916005) (lf 3375445)))) (node (node (node (node (lf 73733) (lf 3375461) (lf 73733) (lf 73733)) (node (lf 1417387) (lf 136354475212896) (lf 1417387) (lf 1417387)) (lf 62128917192777) (lf 9150666052579047833768)) (node (node (lf 82814444134824463330082835) (lf 15301910628) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11437260579666835849238) (lf 66526426865689) (lf 7584211025)) (node (node (lf 120407194837147) (lf 14630469649) (lf 120407194837147) (lf 120407194837147)) (lf 16980123805) (lf 1135028616763703452) (lf 2089087)) (node (node (lf 55528357437477) (lf 109963377180726) (lf 55528357437477) (lf 55528357437477)) (lf 98531217785703672605851654) (lf 107598678058756990325784612) (lf 3522841))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 12819243183) (lf 138554169589866) (lf 12819243183) (lf 12819243183)) (lf 48933972369477) (lf 68726792478797)) (node (node (lf 117110136316053) (lf 11274616839) (lf 117110136316053) (lf 117110136316053)) (lf 66524279119913) (lf 123709622493337) (lf 958547)) (node (node (lf 10805813397) (lf 17046683665) (lf 10805813397) (lf 10805813397)) (lf 140200686117039) (lf 123710025195735) (lf 8523751521)) (node (node (lf 56627600613411) (lf 123158187999296) (lf 56627600613411) (lf 56627600613411)) (lf 128106595147913) (lf 13208364209916567371814) (lf 3424565))) (node (node (node (lf 1417361) (lf 3219847) (lf 1417361) (lf 1417361)) (lf 132504104607919) (lf 120960776315076) (lf 139104396091565)) (node (node (lf 100615582834835) (lf 15033171975) (lf 100615582834835) (lf 100615582834835)) (lf 106115288703145) (lf 104576584825608357357961242) (lf 7852564565)) (node (node (lf 10671579287) (lf 138548666662936) (lf 10671579287) (lf 10671579287)) (lf 97322144410151951708749891) (lf 9371954918370892693662) (lf 3219847)) (node (node (lf 22542605918217) (lf 136352864600136) (lf 22542605918217) (lf 22542605918217)) (lf 12175328513094859710530) (lf 57731273269289) (lf 3490115))) (node (node (node (lf 1433759) (lf 1187973) (lf 1433759) (lf 1433759)) (lf 31339638464533) (lf 1777753) (lf 132507192090855)) (node (node (lf 84628054252200188107194376) (lf 10200743953) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1400987) (lf 68725987057749) (lf 16712016089)) (node (node (lf 123705863938201) (lf 139649252048936) (lf 123705863938201) (lf 123705863938201)) (lf 117111478853827) (lf 1013430876934635680) (lf 3244301)) (node (node (lf 8560118009301034107016) (lf 131955757547606) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6375989323) (lf 136904835915977) (lf 3490133))))) (node (node (node (node (node (lf 1204357) (lf 3473751) (lf 1204357) (lf 1204357)) (node (lf 15772000427) (lf 125358956118106) (lf 15772000427) (lf 15772000427)) (lf 14027448519) (lf 132506789388457)) (node (node (lf 139273) (lf 12214902838) (lf 139273) (lf 139273)) (lf 11363716796102272647188) (lf 53332287348809) (lf 140203907735759)) (node (node (lf 119309428007061) (lf 12080783412) (lf 119309428007061) (lf 119309428007061)) (lf 1581213) (lf 139103322218715) (lf 8523849851)) (node (node (lf 2617548835) (lf 117659824472116) (lf 2617548835) (lf 2617548835)) (lf 1026930679425286276) (lf 7181492323) (lf 3244303))) (node (node (node (lf 1220741) (lf 3539301) (lf 1220741) (lf 1220741)) (node (lf 1417381) (lf 131956697071716) (lf 1417381) (lf 1417381)) (lf 132506252353737) (lf 130307900137643)) (node (node (lf 29138736029715) (lf 16643981317) (lf 29138736029715) (lf 29138736029715)) (lf 66524279136309) (lf 119311441764553) (lf 132507191877809)) (node (node (lf 14698111123) (lf 15302008932) (lf 14698111123) (lf 14698111123)) (lf 35738356211759) (lf 53332690001999) (lf 17114718399)) (node (node (lf 99517413499043) (lf 125356540198966) (lf 99517413499043) (lf 99517413499043)) (lf 8486430125394151096454) (lf 130307497435301) (lf 3227941))) (node (node (node (lf 110512261243017) (lf 3506547) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040452263) (lf 138555109113976) (lf 16040452263) (lf 16040452263)) (lf 48933972254741) (lf 68727060930605)) (node (node (lf 7822230220957885309060) (lf 12214919222) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 66524279021593) (lf 123709622395033) (lf 811091)) (node (node (lf 1810589) (lf 105563317338136) (lf 1810589) (lf 1810589)) (lf 17114325151) (lf 140202833862871) (lf 8389599297)) (node (node (lf 88858040197222780681601030) (lf 136352327729216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7969930299079227113608) (lf 131407143297191) (lf 3408183))) (node (node (node (lf 253969) (lf 3473789) (lf 253969) (lf 253969)) (lf 7084346957107568115856) (lf 990910679573102740) (lf 1135037413930598572)) (node (node (lf 6715326495144419672198) (lf 15436144742) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136901614280857) (lf 122060556427418) (lf 2040023)) (node (node (lf 14966841503) (lf 109962437656616) (lf 14966841503) (lf 14966841503)) (lf 1613893) (lf 123710025212113) (lf 3416479)) (node (node (lf 89464347826474012186542088) (lf 125358553464916) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 129207314768067) (lf 66527500738601) (lf 3408201)))) (node (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 1053937981860438178) (lf 136354072559706) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 14966972619) (lf 136905372803273)) (node (node (lf 1187977) (lf 14228168788) (lf 1187977) (lf 1187977)) (lf 101167217803412) (lf 48934106505241) (lf 140203773485231)) (node (node (lf 7969822190145161576596) (lf 12886089792) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 2072757) (lf 139103053766813) (lf 8523833435)) (node (node (lf 93469629776035) (lf 126455917625396) (lf 93469629776035) (lf 93469629776035)) (lf 47833655337027) (lf 59930430971941) (lf 3211543))) (node (node (node (lf 188423) (lf 3457383) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 128658296356966) (lf 3288719399) (lf 3288719399)) (lf 6107603027) (lf 130857655943338)) (node (node (lf 46731190542357) (lf 17046683653) (lf 46731190542357) (lf 46731190542357)) (lf 31339772715033) (lf 136904298930391) (lf 1085498367919587504)) (node (node (lf 6241394717) (lf 15704662122) (lf 6241394717) (lf 6241394717)) (lf 11732696719620923834398) (lf 69825364451415) (lf 8523849849)) (node (node (lf 125905692598437) (lf 136351656640566) (lf 125905692598437) (lf 125905692598437)) (lf 40136939708425) (lf 127558718357668) (lf 3457321))) (node (node (node (lf 237585) (lf 3408249) (lf 237585) (lf 237585)) (lf 35737416622121) (lf 102762974726248130400632852) (lf 139104396091627)) (node (node (lf 30238650343447) (lf 13422878792) (lf 30238650343447) (lf 30238650343447)) (lf 136901614297269) (lf 9150593986187843240088) (lf 8389599349)) (node (node (lf 4228112407) (lf 119856968712216) (lf 4228112407) (lf 4228112407)) (lf 11806208975238511067168) (lf 122610245099727) (lf 8121098337)) (node (node (lf 127005338443943) (lf 117661166649416) (lf 127005338443943) (lf 127005338443943)) (lf 8560262142083443753096) (lf 57731273498697) (lf 3522871))) (node (node (node (lf 9961593105864873607174) (lf 3473791) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3557187603) (lf 12617996333166656897046) (lf 69826572574827)) (node (node (lf 7896026205551422750854) (lf 16107233392) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136901614182553) (lf 53332555817045) (lf 2089143)) (node (node (lf 53330676293657) (lf 123156577386536) (lf 53330676293657) (lf 53330676293657)) (lf 55530505150531) (lf 123709890961617) (lf 3547567)) (node (node (lf 128105521160357) (lf 138552693194836) (lf 128105521160357) (lf 128105521160357)) (lf 5436448837) (lf 62129453998121) (lf 3162443)))) (node (node (node (node (lf 1597603) (lf 3277151) (lf 1597603) (lf 1597603)) (node (lf 7315234853) (lf 126458870415456) (lf 7315234853) (lf 7315234853)) (lf 16040845519) (lf 9150666052579048063144)) (node (node (lf 1543675923) (lf 14630821978) (lf 1543675923) (lf 1543675923)) (lf 11437260579666835947558) (lf 53332287332377) (lf 9372026984762097385646)) (node (node (lf 1269787) (lf 14228267092) (lf 1269787) (lf 1269787)) (lf 12953493661) (lf 139103053717661) (lf 14020088513050675347548)) (node (node (lf 29140078338083) (lf 138550545711156) (lf 29140078338083) (lf 29140078338083)) (lf 56630687899719) (lf 107598678076773038304280644) (lf 3424537))) (node (node (node (lf 1237127) (lf 3441003) (lf 1237127) (lf 1237127)) (node (lf 7449600047) (lf 139653412798566) (lf 7449600047) (lf 7449600047)) (lf 5839151171) (lf 68726792478821)) (node (node (lf 117108257235091) (lf 1187975) (lf 117108257235091) (lf 117108257235091)) (lf 35737953542169) (lf 136903762043033) (lf 1085497268139327664)) (node (node (lf 10537361557) (lf 16644186232) (lf 10537361557) (lf 10537361557)) (lf 17114341567) (lf 69825364418639) (lf 8523817073)) (node (node (lf 8412490009117514285188) (lf 116561118134336) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 99135754527527676485877768) (lf 57731273252903) (lf 3244337))) (node (node (node (lf 630829) (lf 3506553) (lf 630829) (lf 630829)) (lf 132503030849709) (lf 121510599237781) (lf 139104127639725)) (node (node (lf 47832447049751) (lf 14362402902) (lf 47832447049751) (lf 47832447049751)) (lf 101717107875993) (lf 52233044189259) (lf 8389566565)) (node (node (lf 10805829783) (lf 128653061865496) (lf 10805829783) (lf 10805829783)) (lf 5033730115) (lf 140202699612319) (lf 3162371)) (node (node (lf 8486322024707362447494) (lf 126457259802696) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 58829979639883) (lf 62129454243881) (lf 3522881))) (node (node (node (lf 1302663) (lf 139269) (lf 1302663) (lf 1302663)) (lf 31339638579237) (lf 14967054551) (lf 61030076833839)) (node (node (lf 84628054252200188107210772) (lf 16912539772) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 9150449853405433495704) (lf 51133398294557) (lf 1144050660230742198)) (node (node (lf 106113677910169) (lf 131952670539816) (lf 106113677910169) (lf 106113677910169)) (lf 55531042054213) (lf 1013431976714764448) (lf 3227913)) (node (node (lf 8560081976655523119240) (lf 125358687682646) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1695823) (lf 136905372803303) (lf 3391829)))) (node (node (node (node (lf 172037) (lf 3391845) (lf 172037) (lf 172037)) (node (lf 15906218155) (lf 138553498501216) (lf 15906218155) (lf 15906218155)) (lf 101553901350691461298487312) (lf 1925227)) (node (node (lf 10134659219) (lf 15435874309) (lf 10134659219) (lf 10134659219)) (lf 1515577) (lf 66526963769417) (lf 7584210993)) (node (node (lf 10537361555) (lf 14630920282) (lf 10537361555) (lf 10537361555)) (lf 16980025517) (lf 1135030266232471708) (lf 8523735135)) (node (node (lf 55528894308389) (lf 116560447045686) (lf 55528894308389) (lf 55528894308389)) (lf 113812943986883) (lf 107598678076771388835266596) (lf 3277083))) (node (node (node (lf 40134926082057) (lf 3359091) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040468655) (lf 139653681234026) (lf 16040468655) (lf 16040468655)) (lf 48933972369429) (lf 68726792478765)) (node (node (lf 117110136348821) (lf 11275395112) (lf 117110136348821) (lf 117110136348821)) (lf 66524279119897) (lf 136903762026697) (lf 958515)) (node (node (lf 1319069) (lf 17046839422) (lf 1319069) (lf 1319069)) (lf 140200686117023) (lf 123710025195727) (lf 8523751489)) (node (node (lf 56628003282983) (lf 125357211287616) (lf 56628003282983) (lf 56628003282983)) (lf 128107132035269) (lf 108202919607636519910162470) (lf 3473717))) (node (node (node (lf 1286277) (lf 3375485) (lf 1286277) (lf 1286277)) (lf 106114751766697) (lf 990910679573102740) (lf 139104127590573)) (node (node (lf 118207768879251) (lf 15033491552) (lf 118207768879251) (lf 118207768879251)) (lf 106115288703129) (lf 104576584816600607743361050) (lf 7852564533)) (node (node (lf 12819095707) (lf 139648178307096) (lf 12819095707) (lf 12819095707)) (lf 13356277955) (lf 9371950412022486253726) (lf 3227907)) (node (node (lf 31338833174537) (lf 138551887888456) (lf 31338833174537) (lf 31338833174537)) (lf 12175328519692063703115) (lf 66528037642341) (lf 3178821))) (node (node (node (lf 1695903) (lf 10201636888) (lf 1695903) (lf 1695903)) (lf 11363446580124630417428) (lf 53332287348821) (lf 140203907735787)) (node (node (lf 119307817394327) (lf 10201735192) (lf 119307817394327) (lf 119307817394327)) (lf 12819194011) (lf 68725718556749) (lf 16712016057)) (node (node (lf 123708011454621) (lf 100067638165556) (lf 123708011454621) (lf 123708011454621)) (lf 125907571876035) (lf 6913040483) (lf 3260685)) (node (node (lf 11745468587) (lf 136353804124246) (lf 11745468587) (lf 11745468587)) (lf 7449731147) (lf 136904835915945) (lf 3539285))))))
set_option maxRecDepth 524288 in
private def p2398580 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x244c1bb89170976248c3718b0a8f97172c0c8847d0126023c36886df0dba165449b8907122e0b9425f84a9097607cc489891b124606ec1cb841d0b7a2bbc1d842d9812a024c047807500e622dc259861503ee07f41e482d916950bd61358298829706440a58093011e1b4436f8937120e184417281fc829716cc3fb8191125e160423e80950126023c03a807315b2052c31886370b261acc35b893b0cd61a643088613126e1c6c3e581f3037616f44148771109a1bec17a8b55120e0c6448782ad058a1d4c48588ff12462d442588b57922e10b448d4b558126024415c82a7165e243a17ac4ed10821fdc0c8844b122e142c17a891f16a21c4448382770d991f2e49b87f715b2160423e829f0df621343b888290f9616ea5a6c0ad05051f2e3e5891295b3064423e8093011e17242e685cf0b2207f449b891305ca12fc25984cb120e245c48d88ff0b7f02c456c414b903e06444978581012602442cb8367169a244c1bb89170b7e24dc0a5829f05ea2d4448382bf057223fc48784bd06a6248c19d8b538e7224fa5a8c29f0126024414780bd11fe0b14487835306320cec593893a85eb0a7c48582a705660bd252ac90f0f370c6448342f5920e295447f414b925e16040c88367169a244c1bb89170b7e24dc23e8093011e1bec42687711052052c0f981bb0b7a170433983970b7224fa0a5c47d125e16040c88367169a244c1bb89170b7e24dc37d88570eda1e6c4268771105220043e2836b0b1a0254049805d029619ac33986b3127e199c17a85c10f970e5c2dcc6ed12350bd6339893f0cea11f4377890b0b720c9417a82dd05d2241c47f826b0f960a622dcc5b90ce624fc33a866b116a21e4042872d0dda148448d8a8d08e50bd619282f5072b0c3c48342f5921622d443c808504ea09ac17a829909562a3448d414b88fa16ec2de8397075e0e5448d84a50956248c47f814b12160b445a7c753121d052e3e580fb029605bc48382dd121d1f2e45a8879010a032c0678a86829709ac45a8879010a0a6407d80f90296029c54345bf812a024c04784a90986184448d88ff0d6a07dc0fe83970cd606ec14f82d905ca16fc4858907105e09ac069876b0f960a6a5a6c5b308fa0254049808f00ea01cc45b86130d6a07dc1e481fd0cd606ec1c6829f0b7e20a43b8884d0df624dc16c84b31697076400b83aa955702540498aaa96931cec49f47798ef20162596c095012617242ef8b2c968f1d1449b4b458e9224ca5a1c42d168302c42274b3f8e8a248a59ec601058e240a59dc5e516730ddc2cb4b379586165a536c75914d92cd61cb846c9667213c598c76710c21c5a597cb2312152c7658e87f896532ca442b4b2d8d6e24ca595c5df12652ca6563844e964f1cbc49f4b25921624fc591c33b06a52c860588282963f165c4108b1d8ed2219438b4b1b86ee165c560844a96330d841c44b1785a207440fd431b8a2a0c6a58ac0650a2a199a589c5dd0bae1744513842713a92c4604880951236248c257857a961f1a144954b0d80ba025433386b6961724cc39e893e9613280c25489f0960f2c1c4eb85e912e52c1e2e785d112cd143e287806488471a1c21186b4960b131c2bd4b038d6e08fc35647e9907a1fa2580cabb109d2bfe113806495fb1ff42cf876d10490a1e135828695f71dc441485c0900b214c4024af994f211b257bc86b10012bd6551881c95e706c430385aa95e30e5c2dd478b80de1d943c54aef905221ac3f247b18ede1ec2576cac3153d297652e87bc95d715fc2dd4ae9872e16862bf85c08b37166c35d85a095cf2b8c3ca4ae5860e0c140324ae390c61eea570c7e715bf218c40f465d8cba019256ec81b0f35214633985c488ab1da4428444d889a1af422a4adb84ca0d4a56cc42d08a12b5e3df81e70f5f1dac3d74ad58d9a1ee4435883e8cbf197c0324ad38ede1ffa568c31d06352b3e4318860959b299c3dc43218ece20aa18fc31f06420192565c50509cd1f0e3b787c295930bac13281fa86370c6c0324ac78eda1ff2562c59d15871144560c823107a1fea55fc285157b1ff440d87c09577218c3fb4ab995021efa3d4c3950b750a2642587a884ff09fc35f8288956f0e0c1e74ab58eda1faa559c39b08da100c2dd4ab18e462014429886c955f10d4296839b08d92ab627684da95571a1435a4aa9895a151c2bd4a8f951e1eea553c6d50df52a9613582a303820a142e087b9154721ac4144aa188c2051c0324a9f8dba0ddc2ce47ef8afe16623efc711085e1b321f6c35707da0f6c1bd87ef10b61f7a54ec5ab1537196c0324a99870a16ba54bc20d0c5d2a562c086370c452a4e225838d06ce0d92548c81f151f218c4274a8d81ae03545434a8b8f962a2641e882e950f070c0e28a6194c2001228bc51700c92a16193806e9507049c2734a818ed6208a53fc0d3053129f60e0829694f711bc2278a7990021dc43fa4a69800a06845344a77868a0c02532c31314c929d6189865694e718ac115806494e31e143bdc0590eba1dea537c66d0b7929b63ab800494d70014534c0590eae216c3bc4a6790d61f12532c31100c9195e32b806494c71b541404a6180de1d6c42e878494bf1e140374a5d8ed2219252dc86b109929661b0862894af02f42314a55817a0a3a529c2b9133529461618962949f29344cd82b912fd293615382ad1301) (q (ReplayFast.packedGroup 6 0x11f416089370e8a248c25884c71236244c216879485831b5c23e82c10f76132c491891b122613f41bb8afd16a310b422747bb8582248c36b847d09522d5c48b859f09fa1eea592caf112552aae54885988faf17242fb8b511255198e02d86628f772b0422647698b920f22160c4af09760b0448d466388ae1462063c3eb09d5030e49780c70c6e24ec18780c7018624dc36880a5029611f448382bf04fe1eec3b3884f0df624bc145c633126617245ad40c7818624dc36880f1014a052c497858108fa016c43e828b120e031c15f827f0f7e1dac41185990b9217342ef85e5125624cc4898aab097224fc146c73912450a2e368892f0b020a3414587d70b32207c41087670ed2213c4328b250cc624ec27687090e2d2c963688319121e0b1437d47d78126023c2e485e703fa240a3cac6d116760ddc56140c381861b9c48d40c3925e025404980c30c6218cc49986fd0d6d0b0616086dd122d030e3ca80c30dbe0e523b7c76f0fad030e07886fd08d2163404a808f00ea22dc02d887d164a244c25f80c3002a0e2437283ab07912c960a5892f0b022c942cc881d0ee220a437286e3125624fc5a8c397165b19cc2dd4b258b9e2c76372892a8f2b02940a5892f0b02163402e893b0cce1b5c31b82c11246025404980910e9a1d24399890f126624fc35b870306b30cdc1a942c188fa131425d8913122e10b41bb8ac30b3d052e49785810322052c3b387951056074449b8b25121e2d441ac8903033e241c14780a5061e2d7449d891b0e1218dc58e88ff05822cb45afc0d30dd2242a58ec6d708fa130c26484cb122e248c489842d06ee13f458e845096bb11f425784b3096e248c48988ff02de00fc16080fc96a307443808936965b11f407c80f7007e05bc48984c512452c960e88937164a0bac1708903033e241a592c1d1126e052c3b3882b032224bc2c083591206067c537c303120d0d66049808f03e607f40dd85c90c2217fc4998a6f1255074623e814b0ece20ac4278359121e1b440c8892f0b02024c04781d11256173437d829f058a0b0c3a988ff1206248c0f984b1098e06ec48d8913072e17020e8c6d1164a1bec14f82ad058607444854b258b92177c4998aab169107464818093011e07440f9435986120d621edc6730b790d660c8892f0b02163402e893b0cce0f6c1ac890287b71b4459680950126023c37d829f0e8607cc0fe8933037617ec359892b0cd616f21acc6d1012602442f386fb053e0ac43978b248297052c481819f120e171c0a5890307b624dc0cf89070e8e0d623abc3750b2d198e2c680950126024402e893b0cce1d143a3872f0e86248c487893f126615e41a9872b0d6518e60e085c089b3160431c83790b2d0f6e0a58903033e241c0ca819d103e1fdc0c8892f0b0211f41ed84d90cc6246c25984b70952244c47f89170bd21b742cb86310c6e18e449d871b09da11342258431015d198e23e8663122e12fc48985e90eae1b5c1ac4a7181f61d663e2886b0f251d5e49785810b2e18c431b893b0e36115c14746638dba10b422880a5051d1366170890f0e0613622cac92b155624ca26cc58d01260c3c49d8b0d0e9624ca1edc14b1206067c4838195033a1fdc23e859516ae246c1ed8913097e13142658917124623fc1bc8371085a02bc22784fd06b102be45a8879010a02a40578a6a87b72d5c48d85930296240c0cf8907032a20d40c8892f0b0211f445a8879012a024c1bb837506d6245c25d84c3124623fc01f84d91266198c14f8703059e0b8435a890b121e19ac069816f01f61e4c3b887c510021d5c36286cb04e6188c237800507fa148c1ed87628eaf0a6c14c81c1065624ac555893e8cc7163402e8663061e199a331c4bb12460a3c22b871b12761d342e3c303121d13660a5890306ee245c25d8923033e241c3a48359861e24ea0a5c841032224bc2c0858d08fa22d443c8093011e021402e814b1256171c49b85ff03ee07f40dd81d1053e0bac17282ef1216243c48388ff0dbe06640d0826b09b224cc331863314e20d9c5ab891b01a62d4414d8359085a10e43e28917000a1dc425f87570f26244c3ac885d06ea1de25abc4b30952244c1bb891696a323fc23e8095011e11a4069829b0d9a1f3438487110eda24ec48f88090e3611c4283850b071a0f242664a718dbe207c3fb847d0b2e178448984bf0966245c2df891a89b3210441a892f0b02163404a809315562c3435a86b7127e19ac318870d0656188c366829707a21f243b4886d0e46148426c8741123e248c28384e48b8f052c4958841103e064449785810126023c36885c714e207dc0e8890b16a207f44998aab127e1c3439d8739121e248c16e8b5b120e165c13585e50d9a244c25684b916ad2d6e04a80930c621ada5acc2dd120d2d4636885810c66177c2cb4a718b0217242fd85970c6624ca2e3c14b125606441b385910b26171a1d7c471075e03e242ec16d015a03da3e5c85d0eb51d96538806e87b70f6c3b287f08b8f1b4440f892f0b0211f404a8093011e2d2c49985fb0d6a07dc0fe8aab037607442e3829f127e242c1e4873b0e72244c37d890f12462cec42682dd05d2245c3b8890711fe12943e2826b12360b66069829a8297207c0c8892f0b0216cc0a589330c6619b42e587cb0b2e0b6449b8b4b8e861d4449d8ad98612243a16cc36705b2) (ReplayFast.packedGroup 6 0x18c45cd8913091a2ccc37d4b9b8bf21814495857f124d2e663718b94972f2e3404b807500e2142c2888558972b2e3404b807500e21574282855e971b1bb449f8b8d12761cbc3e44b938cd618c43594b918f6207aa5c7c73312452e3604b807500e2142c288855a9717024c0488b229713161c2dd4b8784d60a0a5c2c11709b92e060528b80970709ac14042f785e602f417b4b8186ce118a074c6df033e1fba04bc05b012e03a42a385510a312cf604a80930d692ca62fa869695a718c42cb4a9388962a8c3fa4a8581620a12416c1c10b7903a604b80e90f931b9c49b432183821b342de832110811f16436878590a61f223b6c85310591d9e106862c8ebb1b740cf828115722a7a074c93f01d21d6e39d8ad88acb193c34c44cf812a024c37d85c90e6e2b4a16dc6d3093a02c459486fa830b0ab43dd40e9812e016c28f853d0a39025e03a8071012e24fc2ae855f0aca141c16d893b0e5e24da04bc05b012e147c2a0851c812f245c48d842d0a4213b403a807101d2248c2ac876d08fe138427186e30dde1bac3948937099e242c49586d3012e1d6c4268771100211bc06481848eb7024c048875b06a6243c1568b6e8eb70a7c16f8b6f121d0616369847f0122023c42787670fee2d44052810b05be2d3a04bc9370da6242c23f842d0a4213b445a8879010a22dc43e8907054e09ac59e884d109e2a4c3b887670f8a20043fb846f08da112c5a880c9012e035c1aa839b014a2a1c051829700320614002875b0eba0c243c28a85121d2dfe14f8b54952710b4426884f0ee21d9c40087f7152611b25bec92716d624aa5bdc80916f3206c3e64359812602441ac4b779006218c4204b7581620b3c4834b718eaa24ca5b5c42d072e0ddc2368a79089503a648b891b085a14842768091011e159407482db16d624dc48786d309062dc45b7884d109e1dc43b388010fee2d44052810d16e72d8c47f4b6f8e761d1c49f8b6f12752dc6048808f053e0b1408988fe96df025404986fb0b921d444998b6d8d6a1adc3428659125617344934b6b8eda0b6c49b805b16d61504184851c96d701d4038893f0abe141c5b4c72f12750b2624186d3085a024c048884d109e1dc43b388010fee2d745a8890b0162241c164833106a51db648b891b05b624dc24186d301d210b429084ed00ea01c402d89230aba147c3a9890f0eda23fc5978b3d16cf21343b8880116c72d745adc6ef12152cbe0498091053e0acc5974b3d812a024c37d85c90e9e2b4e49987fd8e321ada3b6c4830da610b404a8091011e044c08682df05d20a7c052890712062d443fa87f70ee21d9c400884f08da2a9c1c685c90be22d6a16dc917011e03a404882db022623fc48d8485085a1484276807500e21ba4371890b127e15742af8b5d0a0e200449d87710db21fd45a880b1120e1cd42e342db81d2246c48b852109da0254048808f00ea22dc02d887d053e2cf448386e116c623fc08682db05de0bb405280c51216240c487801504d61db437286e312560eac49f81c1079a0cac489829709021f3c5698b508edb245c370891b012a023c03a88b710fa2d9c4938389033e0a143e0876d0ffa2d4424089130bfa0eac1e34b67885a18242fa8913125612041cb8af995f22d425b1cb3d120e1b842168485169302c45a887f50ee220045764b3d853e10b437482e705ca0b8448588ff1206243c069848508de20243b687cd0dca1b8c495893f03820cac14e4a7b8ffa1db43e0828285971b8c49b40e98192245c48d842d0a4213b404a80930122023c07489070dc20b2c49b848308de29ec40080a501621dc447f87f5109a0454225829f06ce2a9c2e483cf122617c42f585d9120624cc49582e90d6a243c3428b488597245c276852101d201c445b82cb0dd203b2165c9070122023c02d887d0596037416d80c502290b2e0648917123610b404a8091011e01c445b887d121603bc1358015013e045414f82ef12060b2c3e6876d101211bc23a8481071a244c1e6860907120f1a165c29b03822c72074c091011e01c445b8b6701d224dc37480ed05ce0452074c0c9123610b404a8091011e01c445b86d3090611bc40087710fea2134225836701d203b408a829f05c62da2074c3671236120c36980e9002a037447f82cb167a244c1bb8927051e06c448182c716c52cf604a808f00ea22dc1e783c70b920eac59e86fa85970254047829f05962da637d89030b9217c41e7891281d302440478071116e03a407782cd02292d9e064891b00e222dc052809f01de1ba449b848314f710b43698a7a96cb2bdc4264b638be21bea5b0c6e116852d76069846e96b70f344894b578fea034c3b8880108dd0b061608282967f0254049867f0c9e1aca576cb5f08dd1dae2a0857888af10b422542c195ee1ee2145c741121d030e0a5892f0b0211f405280c311fe0b0448b86dd08ae12dc265891b122610b41bb84510ff61dac411859f05162a7a22bc92f0296030c47f82c1122e1b74052858108fa24dc22b89230962131c48d8913085a17941bb8aec8f770c644874457926e030c47f81070126024439c8753127e0d6448742c1814a0b0449d81070b0211f426184bd017a130422b89371246241c48986d10bca1eec4278767103e166457ec6310e351eee553873916aa24fa160c5810c6e0b0448b84c3097a1e5659f89368583))) (q (q (ReplayFast.packedGroup 6 0x3b61458937125603b4493857f0b9a1b4428d85111246247c3dd891b103f1bb45a947bb8e7224fc3778b3f121624bc0c28711169e10d42448a6f14b61bea145c28b0cc71b8c49f428b8a36144449186630515159604a809300e601d459e85650d6d198e184851b8152025c04a809100b6146a076c0a9012e0254048805b01da146e2bd851a8bd717242ec87bb122503b6331893701da02a404b8095012215ec49185eb05191eee04a808f156d17ae04a80930bd5198e16f80a9012e025404886e30af62c2c49140ed80e601d40768663126e1b8c37286968cc702a404b80950122016c33185198af61462331c0ed0a22248c146c74f126503b60548097012a0244076867f127e0b7c49b857b05190b7e32c80950126180c35b40ed8cb2025404988710cb202a404b80950126024403980750d3215ec35b89230b92180c3028607126e244c481849f061e241c15e8aa710aa20f441786630b7102a648f809700b603b42b080a912362c4425289370a3a13b42528917095a244c25888ff05be10bc52a87bb124e2bb425689130b2a12c447f8a55094a207c48b4aed885e24fc576873712652c3e1b3844a95db295404a80930cb21adc2e4881e90e317cc35b481f85b60e523ddc47d0bca0ddc225879b8fee218c3c3c84f0df51c6623e8aec8a5b18cc14a40a9815224dc02d80ed0976147448b852d0dc20e52381c0d305562d741958b7b053114b6054893700b603b425d851d099223fc48b891f086a11f4276852d127e14bc5a483948a5b02a416542c994ce1fd2054c91f01da025c02d84ed05be0b24297852d0a6224fc38180a90a390a562c0859883a30a542e140a9922e02a439686ef0dd6242c49581d109572db42e9893283a3074425541ef85322a3414b4185853e2d540c241d188fa02540498b3f0d6624bc31886590b0e249c0e88599103a207c411886b10c620f441f884f0ff61f7c37d8b5104f206160c289068153245c21a847d0122023c05484c7122616540f7829f16aa241c0c2890b1716243c3a889330d0a198c495882b105e0e5c431883d0fee201c5a887bb08e107be48985950df21bec4278855109a218c41e886b0fee20bc4008b51089602941b38377124e198c37581ee8d2b1e1c03741ef92260244047807300ea24ac34a83970ca611c42d485b1019218740f7810a815319ac48b86f9086a11a423e88b5012a023c042887911fe134452a8719121e1d445b78933109e215459f8b6d0d0a2e74431883d125e24ac3fb8841105e2d4422587df0b7616f4054836706aa0e340c4800507921d7c309884b12061e1c0df806e8e331e6c499887114aa1c623cdca5516da1c6616d879a8e07247c164852f127e03b416f847d012e025404984b90a22244c49d87030e861d1c499890f0e321ff62e48b0e8e331bec42a883d105e0cdc39686638cd61a145ce8b24899f0e5c23842c981da247c21a8663127e1c6416f847d09da1cdc39d872f1266243c49d8511122e133c26388ff0ffa172416486fa8ffb025404987fc899f245c23e84ed1226133c427884d10c621ac3fb8801089611b41b38377072e249c49586590be616a238cc663127e03b416f847d012a024c2768b690a22245c52a88ff098e244c39b873b1266243c38c83190d6e241c15e89030c0e17ec5be4a55858a0afc52a47bb814a0324085466381da0254049805b0f76198c2e48b33127614743a184b91266244c587c6b50bb22c3a599cb6d126621c62e987d68f770a7c5aa89070e0606145ad470381da016c49d851d0e8e12f44878b2f11fd198e076891f086a11f416f86fb109a21ac400846d10e2244c2638b72895724cc3a887ba85bf1b3c369893b0a22245a076c47d123e0244047805b1246146428d866301da1c0c08584ab0982130c14f891b122624dc21a8523166624fc2ca8b8d154e1d4c48382df121d2e36426886b100211b4438c3970faf1bac495470392462e3449b84bf0952244c48d84350a461b8c49f870f16162e5449f847d012a024c495839708da201c404883d103620bc4388703167a1acc301864f124e24bc2bf87d68e0724fc04a8093012201cc03a866b0d321c8c3278741064a1adc487870306a52e5604a80930bee1ff25c6c8ff124611f4146893f0ea61d3c4878933165e2db45c6884d10d6200437786ed1216246c21a852316b92e36553879a96db025404985c916d91eee19b890e820305bc3dd40ed820224fc0768b3389861ce449b40ed820224fc3878525019211f404a8093012201c445b8b33123603b421a846f1012206c4388739126e1d04585890f05aa0d4c19287190e4619ac3594b3389522d4c49b45eb8cb21aca2cac5c90bb217ac2ca4101819211f4049809100e222dc59986e30dde1bac3768937121624ac48d80ed086a148c260810108de244c1a9830f100217644838a4d10d621345534b3380e222dc19b8343121e2ccc07684c30ee12cce19b890f09521dc63a98936818f005409380c686b324bc33f86b2812f2e5c49d8b95171a246c04b84ed173224dc3a387450e86243c49189330a0a247c3858359173e1dc45ad870b086a1b3c5998a6e973f0a7c36780950126213442f87170c621adc35985c90cfe1bec497848d0c6e244c302892694df20fc366826b14dd2cce5998b9d8d0a19fc4958587125d2cce14f86cf012a024c35a86b30b92) (ReplayFast.packedGroup 6 0x34c23948fb8486091c0c748f7841a2e5c31548f3972e18a2477c413075523ae385870914150f6e2c383da91cf28fc31b8a2c8187030c49348e390b618dc2cb48df8b02165a31cca2d12fa28dc4d9857f0c71236e03e855c91af00a4013828e91a70594077404d811e0132467c8a9126e0192465c94f01a6268a463c3e90c5d230e231814508b922fe10c862a9177211c244886a84370d845d1418d831a086a0dbc28f044e06da270c3e709c20e1c22e48ad833e0a021b2c3e706c9087e314821f0c5d086e10d81b4833b06743f747df8dba1f7a44bc5d115d921f636e8b1a90eb12045a64019914a0062435c89310d5218e447886290a7222c429484b910e212a424c8ad1091211e44c8846908b22a442248439162210a420c8a3108120fe446883e907b220c41e483b90fe20ea40dc8a11035204e44e8812901f220440747d3912e1f4a041c87d010500d60128034809b00940264049804a0122025c02500950076043801c8083021c0204045810e011200ec02d003901060168040808b00b4022408390ea020a008c0110105003e0078082801b0034041401991de0062435c8d70031218e469801890a7232c00c484b918e0062424c8f70031211e46f8018908b23cc00c484391f60062420c8eb003120fe4678018907b230c00c483b9176006240dc8e70031204e4718018901f22fc00c47d391b6006203cc079003101de03b8018807700ec00c40398072006201ac035003101ee03d8018806f00dc00c40598fa60162002c7d3000901be41d806e8ec720ec3b1476190761d823afc84b0ebd1e9e42587a68eef212c3bb478d90a61e32406c86310812026431880e8f1321ac3c447d990d620323cec7d90f391dfe40d877e813b206c04e47dd9036204a3edc81b10110d7641e835c8d9b212436647a1908e1b323c6c8430d991e2641f86cc8f032114366435d8fb60d723bfc7dd06b904ce3d08132813b1e3404e406f8f1201ba02cc78100b11df63be80588ec71dfc02c40058ec600123b0c76100091d7e3af80048e3310b438c47df8b021f7a3aec5e90eb92bb636f8aec903f1b7440f482f8afe20ba58dc5cf16352a360178a8c950f00c454342db857e0b6a5a6c6dd16d52cee36d8b4c90bb0adc42e4b0d8dba2cea428c093161913662c3885081d3174407443ed8dba136206dc02f01b50956045825484a7022c1294173811205ca0b8c08902e1068e01081a2838f00c40e3439d80660e721bdc02306f5010e01183ec803b00740214041803a010220fc08d083d011600e8044952b1c2454a43ab80760eaa1d4c03b07510e9e01d83a6809b00d40264429812a10a2215c0950855030601380c0818b009c0624269812609a2133c09304cd060e0488182809300d4024404b806a012a073c03701cd03ae01b80ea83af00e40eb40ef806e03ba1c2c02b0709075601c81d483b300e40ec438980560e221c3c02b070d0e2e015838a837300a40dc41b7805206da0dac02903692dde0138b76963300ac58c4bab828e147a5d4c04702252e9e20b84090d692e96357840b0d6d2e8e3178629040e19a25d0c047079920e641e88388f7b214c3de4b9f8a5e279241ac863106907fe0ff824a973310d44f14b978ca201923c1c78300dd2e5610f820e97130e5c5c44237846e08d414b4b8d8a5e10d423647cb8f9600125bec231045e0a5a5bcc0a505052dde050813701892dce069894a96d3070c2c585bc96bf109c35b4b5596aa16ea5adc43513c92d56363847096a7109c35a4ae5922e223c5724b49860204e45394b3d845604e40324b3381a6123c23845158a2a019254cca99005616ba58dc57f1635210642086cc95c32b841da4b2584b61a2435a4b11804e00ac2314ae795ce0a0a3efc3770fbe165c540884496171f0c1414aed833e29bc0744ad991e6020a55bc6e30dda27fa42dc57f0b0228ba3c1c85b0f0529be55c828090c30d841f5482f8b762bd42cb4829804e050c32e48238d9a2ddc2364821804e00ac23247918dd624fa06cc06f01b21e2441d87908fef02a40768507126e1fdc4914185853e06145c5890a903f112c560859c8fef1d4c56c456590e211b2076c6e301da02a4283892316161b8c05480ed0a16245c16f89270dba146c283892308fe1b9449584ed127e1594294860f16d6244a076c0a9127603b428289230e66198a323c26b14fd03b649d851b0dca24ac04b80950122016c27689170a3e10b42bd847d0992131447f8913072e03b449985d51042208c2dd86c10b12162c32388631006207a323c6d90fee2184225844f06e602bc3238716904719c43314821885a20bc41e8807103f2d7c23840ed925610b41cb80ed124e0254049807300ea180c35b86b50c9a1b8c34c40ed8db20254049857f06ee173c22587f50fee1fec4358863107a20a43f388230b760ed4076866b007e24cc48186110d692006435880108e11fe642987f88fd7214c41047cf81620e523cbc8530f2d1f265bc87ea8a37246c3e4891b0dda24fc28d8b688bd71f643e7451b923602a4283881f124514662e685d9124e244c25385ea8517248c3a2893a81db15fc3208b388153025c04a809100b602a428c851b0a22248c145893701da0a3252dc45b021903b614589370a36144449180ed0dd62d4a45bc46d0b7621c654488068f77025404788b700ea0f341e7837d0755)) (q (ReplayFast.packedGroup 6 0xd9c36d8c1905d6272c4d982ef12be034c1358701146e1bfc628806f05061ee45338299064a1f0456e8af70f7a06840cc893d11f222bc324812907be27841cb848f1666217421c8c5887bf0a7c37486e50dce280c62483670db630640ed83ad008a03d20b6c641189904ce1af83aa81eb1ba44d9829f0dca1b9c5018c4906ce1b6c60c82eb13960bbc4af80d304d60a0c3dc8a6705320ca411987bd10ca1f0456e86ff0e0224f447c88af026603d407c816b02de121451089f107be18c43208649148a1dec0b683f714bd0f7e14f86e90dca1b9c5018c4906ce1b6c60c82eb13961c04626877f148a0d76213857c80df06840cc80d30afe1b6c135893d11f222bc05280b1015a029c4f8846100de21a43e688310efe08cc14c86490b1e0ca43be877b0ebe297c21b83990b760ffc201835d100e11d2037c0d30afe24f447c88af0fb631643bf886510ce1fac3c28597053608cc14c85b7065201bc1e98a2102e6284c38584350f190f4e2458527141501be3ed80d307be01bc5438817086e0d7423a847107a6122c29d477f89da1c5c385874d1426141451043df80b21df43bc87f10ebe310c21b83990f8e1dfc40687090e160f7a62cc7db0afe18dc32480590efa1de43f8875f086e0e6423a877f07fa310c1ef87c70e162032628ca0301a6292c4e581db146e15fc36d836704d60a7c49e88f9115e0a043df87b90f821ef45408a6715ee2b742cf859d053608cc14c86310c82192c32485cf0b6e070c1928329148a2784094804502661dec3bc8a5f07ee05b40538a6d086e0d741fe847482db280c14f80f501f205bc2428a2113e2109c1be86b7075607c41e64133815a05b407a412984ea1dd43bd8129015a05b462a81170e2a04ca60cca370afe16344d9826b127a23e44be81c1033e17445f6881d104e2a8c53387b10c7216f414d81e7072e0e6c11b80d701a63062624c6e9136609ac13a86e5146e1bfc14f8c531496312436d82ef05da25f40e08c5105021efc3dc87af1512299c14b832518b228b42bf88970ba218c432081e30b7a2914126866b0d5d31662d78bb5035206341808c5782720c8a629c93f11622992628c191033e16bc5164c498e02257c62486e714061ba44d980d304d609d43728a370dfe0a7c5258c530f72314453389f105360a6423188c303820c945fb897d05d63156180821d0645314e36d86e9136609ac14f828298a3121421687b90f822bdc56e847101f20e341cb803d07962782627c21d0601313637489b30dca28dc14f8c4712fa0bac625c74b1395312605280b108c627c2623c26b112d31160d885aa98870a6411983290f053106364828089c305cc2828bf709ce1384274415b82b6060a61fc6dd06ee10bc61ecc210b2d30ee491800f001a211a534c19914d130e62c2826d1019033e533878905320a5c2c480cb019e2a1a61bc283157a113a119c29904660a6a61ac437071e11c2619c0a704de0a0a618c00f002200da617c181022930b61428ab917d930ae0c082d3022930a621784dc951f2a3c1414bcd89062f325ddc18105a62eea613c451184b2b1c3d04b21830215da2f1c2b7164105ce2828460825f04bc0b9452d8bc6067c2964c23957a1142610ca810f01146e04880950a3615e260fc13d0af930761b983b0812f025c60e4467804e00ac447851108cd025e0488095012e15f218ec51108c10c6e18d831c983b024404a857a983700cc017847098331e0c12ac773003908be0f581e7045e095260bc5871019305615e82b5138d304e0588450982316ec363846c981f0e0c2d441bd8b1606f42de4bff97fe18aa606c361070d302660483b0894f129c22e4231846207a2605c5ab0b6218241c24c0995ee1f92603c6e50dd226a2602c42d08d92fe65fc84e4980719342d44c01831a18b25ffc18d0b552ff651d858114512fee01f83b497f305842744bf7826e0284060441d806600b420e88cc97eb192c0ce4bf38c0a16aa5f8c37307712fbe483800d0022003c41e415382a6149c52f4bed8afe17442ce4beb801e203a5f4c00f10892f9e131835297cb0e0c2d64be3870611725f0c19314d52f7e1c0845c96f32de42304bdd886602ac2274bdb95121e023aec57f0eb91006200846c97b3192c3248a6a86db1e0c52f877906da1f2a5ebc5850b061f2a5eac42d14052f4e3c4881d0b312f46540859886db10c41b6844a979f0ddc2cd48a3913a194c32c88a30cde2292102c2050c552f36216846e979702cc14140398022003401c4bc9833e166a59ec71b167a139a5e3c40f10c12f1611381b4978716242c58a6088870a1436384430b391e663f4879897832ae41424bbf957a113255fc0b1157e2d025dec431086629b25ddc0e5021d2d0624b8b40977324a447287648be317c44ea4b8195be2b8c2ce8b8105092ede0df81bd14c12ed62d785a9045206d25d9c6590d592ec60e083da975f10441f44bad872e22da48fc6030b551f8e17687048fc317242cc441d883a0eda32bc3f70f050fee48f8011001a003c3e9437b86f600143f0431d8e360c7432b439d80660fec1ce80050fc52e8e2bf880c96d72dac16182b912c12dae4b282bd1301281650282b1057a25fa502c961054e258a292cb6b0a4a281429789f48a4b149429489f296d72884501852314252d3650e84f1141d2c6e204841307992bb61068b489417) (ReplayFast.packedGroup 6 0x3122638c57f01620a9436d826b033e07042e882850f7e1ee45448a670b7a1c8414b4c6f83361dea636c0990231319604e88b10e5e3192634c02b004a109c25683ce98cb002c004800716f1164636a87a10d9a203456387c3109e11441428591154d318e01580270a16119262ec57f1045308e1768c2288cf002c004800710c612ec2334c2f959a0a0a611c027004a30ba46bc4c9185d0276003800900160c244248887013a1b8c42286cf11ae1bac3768b691036224c4698c5d0df6213457b8c230a42002c00480070a821f4c21a8b5d166a21fc631883e985b17ac14d409d813a0cdc396409d98d2002c0048007013a0cfe376886a813b027419f4b698016002400386eb18de206a19fc0090016001c37188450012002c0038c2316f108ce2ab84e4822f1d3c00c409d910e31b4616800b0012001c37188450daa0a9c19f866b0a9a1bac40d8c6f18ba1bec4268af7013a218c58884bd097220ec44683971665027644386d5054e1bec42a8a8916d2213457b8a6710ae05ec234826b029221ec439800b0012006c0038c7118ca20ec07580d3016205a41198471022e02740b64c65804e0094263888d072e11c42e180c9038231940854c718daa0a9c37d884d15ee299c4278abb04d621ec4398027004a006c2bb84ed05b62f7443f810d019208cc0b6847098bb00ac013800b0012001c23e848318b931be01580290b9217342d7889c985b00ac013800b0012001c37186ed108a224c2168c2c98db31bc3448c6c98df020c3438c6d801600240038c6d0031235e14f82a711ae220a636c00b0012001c5bc874318d71b8c4544c698606220a633c66d0b0e0c82632c2e91101318e01380250302131c0864c618da62d4262fc3ef07e2115a62ec46310c5316e105862a98b31d1c4244c5786560a5a629c7531131312601280291891314621383ce989b1cec4224c4984ca07f2621c6890d0e020a616c43510c61f4c232850b0a0a2124611c745113130662c1858514d9304e0cf8c2c97ff1d044584b798612212257fc3770dc22a7c14286c7184521c639880188b1f0e5c2c3858e85831b84216848501620b045ae4869890a1c0a42ec73f0031205e1bb819f103d1f262e080d1176d1e76059877f86f20dc453547018b0e22da360c40f09d1163e33685ba852b068414a453b8caa0192293c1c10b120a6c06a875e87bf018c333437f88e20d3643885c085932bbc1db42518382034c1cb85dd007e2ccc403880b0f5e1e742f581e901f60d3414e41e18c1e0f3a0b6c399073629820a9c71b0b56051c57f406f98a601ba094c5eb0d9901be62483670dd226cc13586e5146e1b9c50186ff0e020a7c52586db00de28b409486310b56054c4af80d303c20bac0b6897d13c207041c1829b13e21f1c216848501622aec22841e192be064436d8367136609ac13a829f127e22c417881a5035e03d414089f10f720e0c1c08af713c201944218397166602e421a84610a1a284a0a9c06f145a1bfc09486310b56064452586db0dd226cc13582750dca28dc14f82ef05da25f40c681c105021ee45338297064a0c041138c568253292c0948a4504a207843e3806f145a292c36d8c4906ce1ba44d9826b0dca28dc3738a030e020a7c4af80d3053607044be82eb1396054c07a89e1070627c20f0c06f145a292c36d8c4906ce1ba44d9826b0dce280c380829f15760b244af81e1139605b44f0838313e210b42428c1283c31b6c0f080f513e10b260948a45149609461768c4a825301bc5168a4b0db631241b386e9136609ac13a86e5146e1b9c50186ff0e020a7c09489e1072e05b44e5815305de25f40e085dd04a220ac4188abb03c22ad43ed89f1085a120422b83b108da13b427e841b0a4215cc51042518b8617043358587147e19345ff4153872e1b6c1358275127a23e4457895f01a6123c07a89f103c21f1c401829b04660a642388c351416070c21a84390f9614845098153144205cc2828bf709cd078636d8acf15c61dfc5bc416d8dce280c3728a37072e31241b386e9136609ac14f82ed05d6257c4be80d3091e07042ee803f05361f241da412980de28b452586db18920d9c37489b304d61b9451b86e714060a7c1c189f1085a04a44e582ed05d6257c4be80d3090a02c40e0829b05921142094c6e7140631240378a2d070627c4216837f14961b6c1b386e9136609ac13a86e5146e1bfc380829f127e22c407a895f05de25f40e08129014a02cc1ef8191031a0a043df87b902da1ebc533821104a20a6c14b806503c20324192803d021a04d418043df927e22c42d58a9d0c9a28fc38485870f1a219438b874d09da2884213817d0af905b6216893d11f222bc3df87b90f821ef45448a6715ee2b1c432829b052e035c193816d089613b427f84fd0ef6288452f8427073615cc290846c82db11ac222847f0e2e28843608709084e171451f866b0c9a1ab2094c29f140603d44af842d05061f04563845108a611fc2768a21084e15f42b9810911de0f3207ac42d090a02c453d845080df292c36d8c4906ce1ba44d9826b0dca28dc3738a030dfe1c0414f893d11f215fc60c82eb05de272c4af80d318a2068403782830f7e1ee45408a6715ee0a6c0b68a450252165c2e785b713c203d41ef803d0ee6310c1fb83d3026628841ffc427079904a6525829f0dd21b943738a031892)))) (q (q (ReplayFast.packedGroup 6 0xeec58b891711fe16bc48580b103220a1a32bc2a3188d124e0a184608917001c5684467800e299218fc007063d0e4e40687868637001c18d433f86f20dc4534409d8fde06740ca8a6a803709ac377884a800f006c003888b067e006c39d809c800f0c24003400b96021142004c0b105e5001e00380090016212400d839311621cbc19f43f9898a31c21c9c6ef00350e3e3088704867f1ba445443298d4215e2179c6df0bd20ddc561819a84a717441cb837717f50856056827e82e310d40b8419b833e2bfc3648a9e830f0dac2c1859c82e314bc237416f8ee60102041c0830ebd05ae216847081ef139420b8628813b1bbc45840838312061c140401b8036220c04e888b00160024003830f10921cd43a38c6b116101863848c1680bf12145ae4025885e13d4227401b813a222c00d889917fe1b8c003800b0012211404e888b18a6006e04e888b004a22c4003800b0012006c43586e7189900a61248348804b001c0058009067e006e00d802502dd009e1058a76804b027413a806100be0c8c04e888b110e0cac0058009000e03dc43f801b08d2132423382ef101e124c447842d0dc209ac1508029004a1f4c387852f0dca206c0e082970f8e1e14406886d0afe1c8c44e88a31815009600d809d1116221c195800b0012001c07b887f08d2132423382ef101e124c44786e104d60a84012829703821b9445040258a0e1c6c0058009000e1f1c5718281033e227432c885c8037124c44788870ac203dc43f826b013a222c150800b0012001c4228483004a131c4468083116205ac553884f109a21645718a670ede08540cb801b064e2df41a781710f461e943bb8026832f09ac150832901ae0a6200dc09d1116221c150826b0926223c0058009000e211424180f710fe00942638083116205ac553884f15c608544268af710aa1fa4446842d10f621cc0cb877514be0e4c236847107f203541d883b706e60da40208a6310f621cc00d819b17c1065e04e888b110e0a841358493111e002c0048007108a120c07b887f004a131c04188b102d62a9c4278ae3042a213457b88550fd2223421686e110f621cc00d80270ee61ddc3c1839308da11c41fc80d507620dcc1b4877d0f96065c14042158dc22f2a013c483154e213c55d802682d722342ec86eb1141009e24186e1154e213c42a8ae30fd20a0c14080ab0dc221ec439801b02d61f2c0c981970082009a0b5c6e110f6006c1b4838f08ae0ec41da83f118de0102041c00b0012001c245402b8a6e0e4c23640278ef6317c5f8402584ea027407b887f08d2119c17981db0926223c0058009000e2114241842d0dc2221c135888b05421d4439d88a5116200ac446802502d605e46218027064a1bac40d8b69154e213c426885915c6299c3b78299052e035c0e28325111621ec4398281069e0d1410a82530106195c3d9402780160024003872d0dd62da4290881b154e2d9459a4025804e009400480070052043407788d300fa058c375857b0e5a076435286a703ed00ae01580250c263142249c0f710fe12f45884467804e00940038111022a055c07740f7813a222c44382a104d6002c004800701ee211423384ed0daa222c01580270e7622c43768b6908ca224c447848301622a3c5534467800e0024005809d1116221c150826b01ee2114233888f0daa1cec4588493067d161617d84e68917211404e873b1115119e23388990016002400380f7108a02744458c590a222082233c00b0012001c07b8845013a1d4c44540f7813a222c0038009001603dc42484670e9a226207bc00b0012001c639809d1116119c44c888704d6002c0048007091603dc4318c630fa610d4291870302df1b8c45840f7910e034c245809d111605bc13582a10dc202c457380f688cf221c135809d11160a840058009000e1b9c44980d30b0a119c37080b1090a0b042498283075e148427687c1107e2b7426280f702d615da1d7c42d090a02c437080f505061ee43e08af715ba0eba2c2c09d00c2017c13a8322892702c42428a7b168502760058009000e02745bc447f885e1b842428b430a5e2d5a04ec009000e002c63288a9013a22c423f8863110200ac01384bb08c511fe63288a9013a22c42c2847d0926224c23f84851079124e00580070012124c41f8c751076125c44c8bd918d221c25ecc00b0012001c456c60f10e1124e23e8493093620f644c8c2310fd16160048007001631944548303107a221c1358585113a22b441d82a501622f644468c490c1617d4407881b007e07043ac80d318e71b9c435475981f21d6414d4c4997b210ec005802915312f6601580290c1216ba456cc65115202744588bd911031ccc44c45858012001c0058c6511520c0c41e86db013a22c4443826b0b0a209c3e18881101e0a8c45648818016002400382eb18e516160048007001631944548303107a02744588887189221fc1768c75111a16144408c7398e621c25ecc4c9184516161bb826b10f621cc00d82a3033e17a454f8aff179216142c180b301562f6263ac2ed0016002400384cb10e231c630787049893221c0048007001631944548303107a09ac04e88b1054a02c463888a11892203c57f883f0bfa00ac01287330e62226445284c518a12bfe0cf85e915fd31260058009000e0bac2ff8c4910e131c639888a518e222041758c738c22) (q (ReplayFast.packedGroup 6 0x132449b851b085a11f402d893b012a024c07686b30c6221f416189270b0e1934497439580b624ec04a809109da29942bc42c3812602543598631072e172421686d910fa249c3268607125e240c1ca88031056213c59a85c10df614840e082c30e5a242c19d890e872b1c2436c8b3081db010c04b84c71226146c1cb80850b92132449b842d08fa016c49d86d9012a0244047866b173a22dc2dd8521105620c4544857915761f6c42a84ed08e21bec22780c9053e029408540858a36010c04b84c9126e131c489842d08fa016c49d86d9012a024c04886b70d6a18c433586850cfe2e74495892f072e176438488b70b7614844158579159e13b438b40438876016c49d8093072a11a404b8085126e13443a1872f126624fc021892b0bf21a145a9404391fe016c49d8085126e1cbc49f8747121e2cbc3a18933072a10ec04b846909a2121436c807300e201d402185c90c0a2e6c30986fb124e240c427835915be2aec3f78597033a06541b88379015e009463083fb09da0172021c8ff00b624ec04289370e5e24fc3a3890f165e1d0c499843b012e0e5423484d1075a10b424286d9012a024c048808f16a61adc335867f173a18c449788510e121634076857909da02a426a86ef1216034c2cd80430f8e200c42784710df60e342ed85b70792240c14d85a704d62d640fe4043957620d4225862307fa010a2cdc70916ba2cc440140ed80b624ec04289370e8624cc397893f012610ec04b839508d213445a9867f125e1c2404a86b70c6210b447f84850db21484532871710ca20145b14085812e0e5421688ff090a016c49d86d9012a024c048807300ea03b4262857912261484371893f0e6224cc04286b70d6a18c4372892b0d322cd43268803124e2b7c2bf85cf1671094e34e85c2810b17241ca88ff090a22d40428879098a180c30885f71226249c481892b04a60e5c3e487e4875f0a941d742cf85561b64058826b185e0b3a201c0d10a7211ba200c403080112ae1b385a8872b246c1ca88a9126d0e5602d893b0a362c9a167c32b14fd03d61f384e480b703d449b875b0dd629dc28d807100e601d453a805d07f610d407a8937012a02442bc8521012e24ac25582cf124e19643298933125e161c33688f7122612e4263891700b60e52167c0f5126e24ac255851b00e201cc03a8a7500ba0fec21a8095012215e4290809708fa1b4416784bd097223fc4898a55166a2d9437d42cf925615fc28d807100e601d453a805d07f610d407a893714ee18c404a80910af2148404b847d122e0b3c2638913166a22c458642cf925603d449b86d10956146c038807300ea29d402e83fb086a025404885790a42025c23e88ff14aa2d9c37d40f58dc6025c25d8917095e246c21684c911fe13144898a770c6202540488a750af2148423e8093011e24fc53d89270dba0ddc2cf864f1266178416787190b2e166c2bf80f5032224ac48185ff03f91c662168825158e1f3c22840f580e601c403a86c9061e2fbc15d80f4859f1b74216829f0e32165c36480f5120e0c64167890f0e06242a38cc42d103a209457b8ac716ba11445ba890a8b3f249c1bb86dd0c6224bc0a585810b3e207457b871894f724fc489891b05be194c499892f0cde2c742ea858711011d6e3ad893e94ef1c6c53ac5070151129e25383aa94e718dc2cc4a6986ee244a532c07300e201d427e84f5124615041fd48f7891a2eb2479c5210a4613941fd48cf824e13a21acc095012618c431b835891632b7c40148a9895e025a452c3091275146e48d85470a35228e40687c714fd0b36048808f059a044a04fc1150226027c07748a1817a118244ec3cd02660f3a44cc2650d5d224e52c8386911b2234147430d86160c34032488f851e16ac446c14304560192445c301028e087403247c995462bdc445846d08e619e4363843708721f22445caa315ee3042443c2e505ce0122441c48516c122062478bac90ff051c032487b90e60c4428a48738e360c4c1dd4871885e126442ec80d109e2a9a425c7eb0f7a1aec2ce483d884e12e42b947578dae19243ab483b8dae2fd2410c90b001e0034008884a901f1f4c4e4873b14951f4e397874713951f0601180210b351b0636084e68f6723fc0078011001a20ea3d1c26b0dbe3172060c14301811aee35d8c408f0b2db45954007800e30c232fc0070cbd14ee003853a82a7001c0a94777800e2a823b7c007167900e600380388ed7001c47b4769800e2bb203cc00700f11a9e00388f280ef001c03b4037800e00da03dc00700f500ee003803a8a2f001c28b465d800e2a6a28ac0070a2917b60038b488b2b001c5cb450f800e2c521ddc0070cb90dee003850e86ab001c54e4065800e0192143c00714e503360038a7480bb0254048876a80b710ec02e805b119e0a1c03a807100e60fec21a852116fe11f436a8469012a023c26888ff01620eec2368b5d08de242c066835507920d9c2288abb109e1bec5b785ed121e240c1688b8a86ab02c41d6843516fe1b542e486fb05b6213c27984f715762b8c2288355116a021443c828304fe09b419f837a8777025404788030fb62aec42b84510df60d9c3b4428780ea01c403983fb086a11a42ac852116fe11f436a8093011e0e3423688030fb62b8c42b86fb16de17242ca85d30bbe17b448789131256249c48184b9098e) (ReplayFast.packedGroup 6 0xdee021837a86ab010c1aa404980860122025c04300950a1e0218286819b010c06649138afe17342cb40658086143403244cf891a133a487c58114e506e611381b892170adc6194907808600445f449038db6029c14148ff808615542ab8ad891ef010c0d8888d188923ce5518a670fc21b2414d48e3934a070450b48c3885615ea186c043061922d6021806488cf010c23348b1808600445f548a991521d0c3a28a1a915328743a48a40914b1d0c3a389c490f30a8c2e8857f0dbe067c537859c90e33024238485388c2119425c838690a3010c2898064907720ec525870b142520ee383870f142107be15681ee863f010c18f480f901e291a40dc0430cb2054a3fec6150e091fde02183830b5216bc461822900c9122e02186e313320e3c4c987310916265a3f0c1c10bba17021c7c2eb071d1f5e00b83e3041d1f3e02180650a12047427347bb827a060a3cac4990bca0ddc1d847918ce62642250c61309411e160c0857a829b137c26d814d18d91dc630986b68eb716041c947198e5e1cec4cb830913011a4e021848a8d2318c420d86ac86e70dcc342c04303e20122331c405085105760ae81630601191e39989988c3f1cc44c945ff90be1c5a2f4c22b0ccd177e1bb8481085a15fc59a85b91005171e1bb8481085a15fc1cb85cf0b72200c4158b350e3e16ea2dccadf1576165c38a844a8b6f0ddc2d3c3970b9e20ba2c7c42d090221f2296c60f098a0f12003c043001a001a28dcc2f14fd1466021800f0022003442444a7808e07f2250c04703f5125e1238039808600e2206c5d718cd09462478250858309ac160435b8c3e0d6a203c2a50c8d0a5631d829487db1b7c29643ab8d22020434943a78dbe2e0219fc6e110e1066e2f4819a8043008419f4251855209420b6c03302d90e763708abe86c700c45db42c1854a0b021adc6d711c50d6644f8bb885bf1b8454242958dbe0a52166c6df18710b2e3708b40851b0d6c1ce428b8b0e2cb20eec5d1107506762ea858e832b120c63040258db200920c2c6e117b901be371806e81531034054414b8796101c1e741018086003c0068011103501ce021800f001a00444294039801e00e2038c0170369010e021892300e6243c038874d127503a636d80e585422e0a038c0e500e6243c03889270086248c16f877081cb010c491807316e2243a039c07311490256370803f15ae2a12049c0b1054a0a0a039c043124601cc5a34075985a20ca039c071124e010c49180730c062d12039c04312462d140388927012a024c03980750dc61b9435b86b50c9a1a62038c3a7127e1b8c03840c3841a18aa038c937074e24fc03885c90bbe1e140ca4071926e01c4021828a80e324dc021892300e20a32047c013018901c6038851b125501c61d3893f0086248c03884890b7101c62d983a7127e2cfc49785810fee067403888ff012a023c0c2884f10aa213456f8a8915ee030c4898101122e1c6c31885970b320d9c0a583c7079e0e341b186130b82240c07481c1120e242c07282cc81870e9c49f8b3f030a213c56f892f0b0216343fb819d0e3618c42cb8b0d06ce030c48b4185833a0e9c49f804312461bec0c28b4e80e3067403841958cc624ca038c3a7127e010c491807112761d1416540af8c82195a038c0711502215428d892b0086248c1d589370942173452a86fa80e302bc038851b125615fc2db893312761b5c1d3893f06b21f843314071815e24ec2db89330086248c039807100ea198c0ca8bef033e240c3088b46832b171c057893b00861d3449140af815e16dc499851b125615fc1d3893f0b1a1fdc59f871b0c62040448985cf033a06542cb419d874e24fc36882ca832b0d9c0614101874e24fc3fb871b0c622cfc4958101029612fc49b86d10b9a1fba080c101074e24fc3fb871b0c6224ac2bf8095011e1b8c1e787bb126e0d9c28c86d10b2d04062c687f7074e24fc59f85a70e3618c4495857f012a023c03a85c90c1e24dc36887ef0b2e052c1b384a7078d02be2ff87f70086248c48b84970b6e24cc1d3893f0bfe146c495857f075624dc52a85cd0dba1bec42b8add10aa2a2459f892f07da0254047868512262bf43f7859702960d9c1b883cf078e184c1c689030b8203a40ce819503ba241c057810101f91a1648b85ff0a3624ac2bf83ab126e2bf458645ff922e1b742db89330a3624ac2bf83a7127e24ec2ff83590cc617243078a690b2d198e1d3893f0b1a025404986b50cfe21422ffc0430f2916de5a5893707570e9c3314363923610b41c68043124601cc038807512360eac236836311e5169e1be80c28b3f09ac14d40c388ba030c232459b86ce0f3a28dc3a70f2112963dc8280874f0e9c48788a500862e3a1d3c0430e82248a1cac35f07110dce0f0813307990b0e2bf85bc843707f40fd818b037102a61b183a6812f193c38d40918db62e1a042c4350a5e2cd202ec3810435016e1cb8b54808702a4021891700b624ec04a809100e601c403a809708fa12ec25e84a5097224dc47f891b12261b3c39787470e8624fc4878933165e021437d884d15ee01742bc83fb0a4210d45b140a98086245c28280a8810b025404987fc8087016c49d8043010a24fc3978097099224da076c6d909fe0dcc22540858086016c49d8097099224dc0428743126502163eb8085072a010c04b84c71226))) (q (q (ReplayFast.packedGroup 6 0x30be50089971362101c4ae4c239846271c3a68a1c98471d143a389bc940b0be41c483850c0a28146178c2298632db4103862b0c5a0f9434b4c2f8a0e2afa611cc1d1755281617c8389070a181430685c90dda281260fc467065928162768367183e141c1a18337061a22944f78a01148e120c5028b28983f0cb460ec31106f53046316821d11691d563aa8c1114361cfc4de4c118e7a1d044e24755944229143aa89ca981314fc2b3824900212ffe39d873713892fee28488b4970f27bc2168a0097032d0c5c04b838902115a5bac49d090625325abca1d14821d544e34b298da61e6c22b4aa191fe22964528a410e96271a47fc9c9148e1d4452148ad882e0042124c249154122a64548a1f0e822722454c7350e6626f2393c51911fe00443a28c3a8aa72d5c51486d7148d057e03f815f10c213aa215c23d04921acc55f42f991522e0c17c8b6d08ce22b41c08b7507061c9c2c28bfb00f62e5c30185f508561a5c3158207116a154c37e855d183e1182393c7291276081c393862a915b2e0c17c8b6d115222b45c38167165218245cb4b29970e059c5c182f916da22b44548b4f0c52105c5948b96970f22b45c182f90b4a03d42728b4f1816181455f48ad8e520d1c19b8b8305f22db42d288a901ea2a0c272807b10922d3c6058605114a241a395c30d17dd0be6233872b05f22dd42c28b8717f62e0c4548bff06fa210c42488ad172d2ffe60684e905fe18b2395cb750b0a2e1c5c183370e5615542a0807314b21c6c61d874d0a3102be0578a4485f32e0c58c82f90c592ca63018b2897872a0c5e184e497f7003420788ce97eb2fd44f786e1132d2fd636d86d913092e5e5a4853f153600440068b970a312fc6246848313992ce65f889f0957f2afc59c4b4f86c20e125a1cb43169e312a5f8c9e10902280a5f5c6d30d9e27ba5eec34317b92fa654d851917c31cd40394bdd8dd2203a5e1c86106c201ea48dc91b17851e463c8898e8f8b28f44d88997140228d44ae8673080e1f143914bd9945a292c50189e111ce28dc5e5c397105d2f0e51586df132d2ee651e867314692cde59b89c50e9a286a5dbc3bf08512eb621688b6973b003400c4b9b8c1e0e2a5cbc72f1089294e52989af0542271a529ca4d14a52e3e29f8b48957f2afc5c78a48968b290c4e48755143d28965a28a24971f1cc45204b8b877e0e2a454c8a916ea003c5c3cb6d170509162d2824497070bec5804b819496290c39f89c896ff28b44cc89b312fa28dc4738656957f1cbc55f4b7d96fa1b3c36d899496fb291c36a899696eb059c0af84e696e31b7c2ce4b6f8da21672487c6d7121d0916122818f8412063a5a7c73116852d065a08b4e96db0924120862a96d31b3c36c89ec969f2d5452549e793ce28ac36e89ee96932d245a746478c8e262a0ebc18f0dde075a5b3c111022604f40624b638b0e16f25b0c9eb085a27f2471c8e312dd0d6e4f0897d147e292c5168a03146e26cc4af839706b6070406982af11e620725acc85b123616741ad8991033e25d25abc6cf0da228aa5aac7070e1a28f25a4cb551692291a5aac72f0e72287a407c7d3101d2d3e5248a4b0e8a28825a5c55509c92d263998a1c944b28945214879945628d44bd89b1132e09ac43c4b47949628042948a1e815f25f45168a37133202bc4d94a2594961cf450f47018ce61c0242dc85b144a161c5114b45968a29143998a1a968b1cc43a48a209687291439a89c496831c1c3848a3e967f1c6c1964b3d93fe14a450e4b399486292c39b8a46966f1d2c3a489bc93cf1b5c36c89e691530bec360432d9152290c523874f143d033e0678789065a2f0a598ca87052d154e09086e709ce14f42a98a9b001a30ec39c8906965f09141a44b2d8c66160461e4b2b946a13d45044ab5872e10b41d88ab50f412c9e3028c0e963b0afc2ec86fa962f15242a28a9b801e2a6a58ac2650bf607ea588c6dd166d2c1636886fa96031b0443084e895ff1b04274886108c92bf635986ad0472086430382669127165444947d38fa6271c39a8a4895db109c582446d886a148c244846c95cf069454c4ad9860625fa107c301043a083a56bc75113252b463a389c094ef29dc4e04acf893a12644a44ac38286031255fc74314892a8611e86b2953b1a4c5254a9b801a00444214a8f93961d445224a858d6a1ab411282668f4f1e9c3be4a7b827e060a435c011001a003c4354a778e8e28d253ac743146929ce25e885108c11f3e2a187ce94df0ba40c0810e94d3173415386fa94cb10b44114a6398be307226fc4f509bd0c5618b8315116929560a188b4927f02ec45a493b89ce0b1609088b485670acc4a382ad12890ace16282b31335056e2be815b0ae524de1838933860a22d2189c3130cbd24be11586689257119c500492784d61e243dc8a6292470c4445a491b8dae1b6c4c64917922e25c42ed8a22922f17342f3897290ff28ac2f3897a8087010c43f48878086221a445c04311152236021888c90f7010c43d4873808621ca447c043111d0c6e021831a8cbf010c32f453b808614ea0a9c04302a51dde02187768edf010c3b7476b80861daa3b4c0430ed11a9e02186a6801f010c007400d80860032008c0430021145e02185168cbb010c32e4515808614522f6c0430bd9165602185949053010c414450f8086143a1ddc0430775) (ReplayFast.packedGroup 6 0x2d8a09dc13b0dc603d460e81d503ff24dc550413b83aa17dc10180f503fe18245a784eb027622d418882c483ff03d460e8abf03ab17dc10180f502be180c303860510c20e1400b86ef11161aac0ea813b024a004445a868904ae07fa430c5f7040603d43028b4f09d604ec45a8311031d211e4b481c1133d17de42386e30bed211e07a8505108b142c3a7c93706b51d362bf8af08d571a1c39645f781ea142c28285a5926e308a271c03b006e11ea254c603173510463a789c4840703d40af811789c6222a07ac117002e0d8407b871b1786080c07a86e305890f6e1ed88df13210f6e46f8bc912e9080e38d820286b722a45258a210e9a272a101c0f50c06183c1c5811701ea0d845fc86e309d2048407b83db0bee1844307860306ce172437488b50822130c254835b0aba080c13188a88823045c1b080f50dd21b8c07b83db0bee1844307860306ce172437389371152292c1ad88a116fd0f6e38d811706c2150c29f8011082214f40af80f50dc617dc308860f0c061724274812107b615b42d2838a8caf1cd44df89b7137227042ef89b48c37120424289488b4b0d9c37488b5126e095c0c186b316ba19ac48d887917b21cd44df89c3133627044b289810c6e195a1edc36109d204842a1853f0022180c1ed8b8b0dfa15f21edc5f70c22005c25d86e90afa22d40ea86ab0d4a07fa07ac11707b6005c07a8bc285b3267c16c894a8a9f2ffc5474479872e12045d643db822e0d8427481211246045c1b08bf9031e074c2aa85410022308c5db81d686f710b459a42fd855a0ac44b241c9891a26e207bcbf901ee10440084117822e1b8c0e442f9926e2cda0e4c71b03920b1649b8b8084971ccc50c88e307b6285a102c14318a9072623c8117822e072449d876f060a2a820e9c1d3157d045e08b81c909ce24ec3b782fd060a047440741c988ce24dc40785411845063e49b880e823b19fc315411788ce04745e384e90242045c499880e823b045c0c7838705fe119c5a44117822e063c1bd815f115a049442281c90c3604741df85550a82003c0eb8873184507263098c0d1696003c34482090392096c12541d78d120be208ec93b044e04720e9c5410659063e1bd85a5022e211c303811d03ae2f1c2748bf9058a088c0c786f703a6080e20484170d65063e5c7854f031d075e272893b10c2081420282230d65047608e81d70aaa15040c7cbb7031d075e272893b10c2080c04081d6908f211438d8abe908b057c21584e50a822cfa08bcbc3178e233c5fc8079022e211438d8b96908b2114439854110921d14423411797862f1c467884518822f0c4568541024e211c08b884486f72fac6198c450bf217ec1bd4c4588ce1bac55f4c39892622d2619c4670dd617ce2f98abe97d730e45f58c329883006439b8842987317cc619cb01024222d43758311157d1036522897d136609ac2064c3194621cc451b42fb85f625ea605c20d060130264df863713852fae2fc8386831f003c0c788fb04761aca0e9c00f03a6063e0c7800e97bb15042b948db8102236a5a2c2270dfe0a3a59bcb3716892f56216846b08952e3e29e84e496eb1aac1a94b5d897a228259ecb3d149129665ea89f0947302ec53940f787ca03da502c3e50a7e1392456c4e709d2155443047a793f22d744aa4233846627fc4f6848512b508ce5ba89e30922252a08ec55700fe08cc27388610cfe0472337c67f0e5917d64ce8b35135116fe3a285188a3f2da45f58a468857218410285550e59068e3d381a2882318a4121862c878328044f789970b7e2572091c12300ed08162088860823b0474091820511690dee606861b0cfa18a2102c20500ed0d0e5008a35166a277a17fc3c1077e15ca17dc19f132d0be612e86b2848b14141c4415f85f210ac12282ff02be0bec30186e90dc60d0c1bd88ac87570eac338866f145d0eae518867314710dee199831117010d0e1bd88b50a12289217dc42b05f20bec282850b06861b8c51243438856091417c82fb0dd2019428282ff02be1b8c61988ac85f7091417f815f06be0d8421582f907162e2c30785fd05f6010c03183ab0622147c5c08333002214fc20c424588560be423c8245068616942fa8c0b00ca1b8c618424585f210ac1a185a5181601940af86e30dd20914456c3050691091621582f90686169460586e308b614141228c3886870be4215847906ce0e241c385050a1618542fe830d144a0d0c19b8b3710f111e6301860f070d10ae17c8c1d140a0bfc0af836108562afc17dcb8f05f510ae50282ff02be0d8417c842b18120bea215c42b05f228141c08baa8857281417f82f908f210ac282850b06590bfe1b0862d16da296417f84eb02ce22b2215c2f9183a28140af8b8b06c20bec2158b8f868a15540084479940a0d8417c8b8f00ca31145c782f918820be45c78a0506c20d7c282850b02be11e45ee8c33069111e61a284790022102417d4c45840e18b25c7cb8f183a0be25c7ca0506c22e3c17dc2fb09d52e3e502836106be2e2c23c842b82ce2e3c215801088f30d141a380110aaa1a1c20c42458102091403c8127014611e40634c438a0a2d22620c30500c9057e0b3815e9873020403e82450aba031c03c4c3381022edc1244a0585f22814032830505f230cc502850b101d30ce17c8a050a0a142c19b8c239846287c52387531391)) (q (ReplayFast.packedGroup 6 0x155c423815f87ce057a07bc68f041603dc1f3862e995b119c371835a9957132404f4887898a109c38288871139223e0d8888f047707f40fc823b03b132a641587e08ffb0bac3fe4ca7898a182464f41ed898a183c382842716061adc2d5800f044207b40da4c8f8c22323a652c7050dd20bc2651c4c506b93286024889c83730bac0dc4c9f80de1c125f0cbe115352c0e307842716052e8612d8ba0993b10a435a4c8b85da132c6384c49801a0044624483f801a0044007883e9893003c4314bff8c9a2db25ddc1850fdd2e8630886ae886f10dc1cc882281271b840494b75898e109c5d04395872a0f3a5aac0b3089d04c636e8130813b174404e47c596aa1f12293c58b0a4d1e6e3708c4880b7176402d45df8b9e177a28dc26b0a351b4e369879a94d31b44534481b8c0a206a3a6c5cf0e992c7636a8b1c89bf10bc26f466d8d3619b2598c6150996323a3e0c29901ae035459841318bc204c204ec7c101392ad62408ab48fdf1b7c3f744438dbe110a348c6dd0d2116e636b85b89653018c5ff43c197ea0f02531c48114c5177e36b85de812b0aec04a451b8dc2146a50ccb7519050ad615a8a1890d3120c59446d9885a21a22e3c6d90b8d23ce0e088f290971b7c42545e38dc2178a2dbc6dd0b6d0de636b83788013126c0044b1d89462c7226fc70b09bd240e1378902902b12f440a437b89020dea07bc68f01ed19b62d9866c960b173458244b189622eea489c6d1122514b6213852c8a070d2c64544118a061042529c27514a52c5e2a38b168faf02043eb4c9b86c20fa2021c22b0085129e17484a69933196438d46ab8c9a1aaa3d3c7a71351325e35b8ba508512dce5b989e28baf175c2ee85d512ed175e4ed85d712cd223e0d5888e875f034c1d7451b81620a9428d4c958992323a5cec9c1136e26e44cd8947136a2e744b24c9383620b944474c9189920b9c3824c018c9a16a42d58b4f1801323e1778704991b139c2758bfb169e196c2d44c8b98fe0aac4a14c898e6a257a643c4c5084e1c142bd857306e605f45fd8c8586aa197411086b68d231204216857f0d2109162628705048a0dca641c4c90fc509162138aed0ae604240f083cd06be09121b9c4270af615cc0a08bfb030601fc03e837319031adc35a86510d3131f606981c106fd2f6e0dd8adf18fa07e2004c2bb001106e613281fb03fa062c0dc469197b61a4263fc2a1054a251a63ec191153d1a46216857f0f022a041bb85cf0e9a2ad42cb866b0d2131be2bf85d118dd31ee2bf837718ed31e62ee897098ef30942254817933227844be8a59102d207e1bb881e98eb0a8c15d894498e72f6c5784c6f833e02c4552466d875619b451f4c478a0a2f2e25d845c973b0e5c21681c1188d19160078b9c85930b242dd464386ee2782098c42d06ee12043a68bcb105619143218130836f00340db4c6d874e20aa623cb3301a60abc623880a96eb183c308804d05da060426481130af6027c0b18b7482632aec098845696b31cd44df4a1b86ee2d62073c01501cd04c609884508f231e444cc479b89061e6c0ca49bd8a161dba281c7510ea6286a208c411137904c6098850294eb29d45184c6b97b61f82634c0d3055e0a6a633c98d0afe263a632c17d0ae9318e0ac8163022531864f78a011106265a543c689067a1cb2423c347126601da16cc9e9108e0b62083c103020e0d4a295c30d132910e621c852b150d317e2ca86aa98bb27bc2418a00925324a46218910836f003c0088812834f11940db828f034e019262dc5c105261e2262cc17f0af1315e174835281ef0d143b4807881bf0f9c07b403781be00da629c22b11691fbe2bf87ef0042165a628c12700f5205605d81728a07016440a8502989b0c0c4c949eb93d61cc44f74c4b93fa1cc4500482990521c6a624c26b0e1a15fc0cf82a31762110c4154c478bd60a72622c7c7052d2bfe28580970e360eec414813915fd30ee0088c3a88872b7c5718443101930ce3ba8c32988702340438919072e0eda620c27b08a130ce02083b8843f0f9c10f4bff97f604fc2bc4beb920e2f660928c4f167d2f1e33c839b0b752f0e032893a916300344584bb78446099a5d6c937136d2eae186898097370c344cb4b97863e2612569c315121904ee2e4836715a604ea1bcc3790c92165a0aac18115d904d60aa8135030512b621384ad0ae52d2e282883c959f067c4874449833e112413f478b959e252c25189cc83a3150c27340dd81ba00da02dc48d072e074402d43ef8f161fcc1f74231857a0b1c4a141bf837e08c21f7c3b5076e0fbc20f4b498b4604ea332c22b0cc92cfe03284e6966f0fac4674b19885a0942547c9df072e2802545c6870d652a0e233818e943307045d8826b1516315a4e2c88b09cd24ce0938a83189e01945fd8baa920f00344834923885a133a46fc00f00220034435848d107d230e5fd893a916f1a0c62d48ad89621e12355c3e50d0218a22fbc937138117ce1868998895319cc45b43e1844e22d21c5c3e100210b160d988b48407089c19140f582761b9409d86eb01e9057e008812509d503d607a8c1d02be310c07a415f82be04ec1c585f9157d057e2f9813b81ea307409d86e30bee04ec25482c48277057c2fb813b0712080c0c78b1909d604940ff86ab002222a6344872c90c31bf446141d592d627e44fd89a10382) (ReplayFast.packedGroup 6 0x6b41a0824119760a8411186a902d218ac0ea422386820a841248691048d06b60ba85c9018e02041d480eb198632b443d82091266088c5c581ad0dd232ec150824799ba090e5ac8735138225944c089c30f36266a111c07d106a2fec12b824682eb031c075804d198632b443d82090dd232ec1508175047a1abc0b4822303ab075466e42238b2a1944284893a83ab2d645838735196d05d665681750dd201f443d893301de075428485710ade03140868ca483ab139c09088b504ae1c020d6c76906ca01e20bac07d0d6a095c5fd8834818f0c346568cc310f6088c0ba81ad018e1a94374834902b21bf42bd40c7835a0c946568cc310f6082407582230dd232ec1a48159048603ac1048cc3195a21ec11181750dd232ec15081ad069205640b1807f064a0134354889b0a122fec2b783df018e031408681d487bf081c3154243854232b42bd84c903ab1cd45ce41ad995a330c43d820901d6088c0ba85c913ce090c33586a5035a20d427686e919760a845f0868104b633745ac8377143620744128aa3158e2e0c0ea4243995a330c43d820901d6088c0ba85c90dd20a841218bb707bd0a8651b89f113c2272c51689b3133225f4150826b0eb90f7e65d89e7195a1c1c1ef841b084a06dc435883f189204044108bef0afe0ddc1358ab487bf32b411186b30d220c8e1ef8322906b335426485728d232ca42ca424381d608246618cad10f6088c3748cbb02be2dfc656887b048632ea12dc7351369091e02186b2844714fc2a18be882eb0c340758209198632b443d8247194a096c3748175069201fc09284e717f615bc1118c8082eb24cc5db8175035a2f842128ba50086335212dca0113de28ac4ef899712f6096c4ae42b58f6622c40db886b107e31245f7825b885a0022123c0eb198632b443d820909921ba43828cbb00de090e39a89c1137226d44df82038b8e26da0fbc0430ae506b603f815f0d3105d654286af084a27140928121116201cc008800f036e040454d882117de16542e882b5108103ae6618cad10f6184464a804b01d614fc2a18be904b605d4172870503f615ac12386b482eb330c656887b0dd2184464a80eb0a4214fc2a18be904b6012c10481ad064a00a435a841b19be30040b4817519b6186c21688350e0e1cd44e089b50d2226fa0d6c87b04b618441018ba1196a3154180820b07bd03ae6568cc30c22325402580eb04b607dc17281fd035a230a0fbccc301d6096c03e8cad0c22325402586e9048600a45978ba103ee08a44614243998603ac6568611192a012c43d8242980326dc5a7c73513dd2c664dc88b78e6a2802121c25b0c22080c5d08cb51389080e03e80810486125c18081f70242080a075c30d195a330c3088c950dd221ec0758ccf084a33542848bfb04c20c8c5d2470186461aba075ccad198603ac192812500fe184464a86e9041221ec27387cf04c2320420d856f0e0a1c04037c06f13311c060b4817519ba336c30d842d0e02146c438c735128d20d613587019286260c4c7898d01a60e5c1bb85cf10e117be39a89c082eb28044f789970a3625720b4ccd9136103ae0928611192a1ba443d893301d605a40ba8c54841332b466186e9191a14fc2a185ef0e022c6418685430c0632942b5820900521f1611e86b48e0317bc6568c8d0a8614fc29086e91986180c6488c010e020824014823d0d6a1abc2b3865d024213a45a783eb002e2ed2104c87b19a631541808509041213a45a78bb48e0321ac41f8c4909021c022f7ccc3195a21ec3748c8d0a8614fc3018c95009617bc66788b71682334409085090a42337c3e28c89005220d45d04c89998632b443d86e9191a14843018c95009617bc2a1853f199e22dc66f87c516823344090850919ae20d631884e907a2322466e86c9106a09ac670c735130120d64d089a9133a26ac1bd86730c4620d44014cdf93e2280c4d989990582257a644c7c51912337639a89b6991333646448cdb8e6a26e2644cc89128e0b044c04c898db2322266cc73513351f164e489b106561f1266bcba104860c0245bc64d116d335653d8578991b32b4661830d19192c66039886b107e312408088210f662c644584c8d8c0621ec6468cd38242080c1aa4cd184b6180c32e88b5174206bc24b81f6999f01cc28c886b18922a6c41087b3059e2fba380cc4915360044006800f10d620fc08088b1108210b41cb85dd0e0132ae1768181195533364fe873f1371332e4ed873f136903963dc80e49993012c0fe4cc785da0604264810e881b28fc2068998812709ac0494cc58e622562661c9371983119c5c04c0b940228d44ef895d12f609444d8415f82be04944998c0b00ed057e03e807f02bd226e09281d08c3f266430f89968ecb226c47089250ec932fe4cb89b104d6265c4d8895d197b0a9416f4cb984b607340fd4267946a28ac2bf8cb8847f1adc356823f04cd2ec62ee8bb0997727bc51589df06ee21e265cc5cf153d223e21f82828bdf182c172888e8baf175c51889730bde275a65bc9c1130225943cd89c285430a84154896085eb0a8417a4cb582420c8e1158322995b24dc6564af9885a2be2467c06303660d52421c8cf1085324e3058c92996716c407a85aa9963119c4e44caf8c06300a423c46713dd0f9e019802f00620dfa07bc34707cd009e07b8127004d0f9e0928c0b00fa))))) (q (q (q (ReplayFast.packedGroup 6 0xf7e20584170af50f4e30484bf0fed045605f82e7098604fc08a4399885e284a10fcc831701083e172806e826b0c0c4cc41279372120c4db4125861e2662083c9f10c8628b207bc65713d9009e0838245024e083c2d280f7024e009c09a40f7824e083c2088541024e049407b812708ce2a8433f84110a82087a07bc0f7066e19ba07bc4110a82119c1e980f703dd0c1632888bf0d5d087e11e88c2824b049c2338027024a0f7a107c3e50d1a10442a08a97118613ac10f8c5083df00443224127882215040f78127041e2904343872d064a041c4f68ab7085a1694523851f0dde26bc3758a3314760cdc4e3830512f20704154852b00c23112182c127041e29040f78687082210942c2826104561aca107c69b024e16945238937114907be0938689024a241a093c6ed024e0e640f789c2824f049c0f7c3050b09049e107868903de041c5b48399024e1bac20886ef0e26229453b89b71372109434384830b0a1ac44df868f1609161620885411185083e34481ef020e2da41cc81270dd61c2420885410dde1c4c427820f0d0e1cb419b8a77136e26e44cd8587085a20341358baa841f07bc0838b690e861bac3778713114a29d45b089ad00c209ac62641278e861bac0928411020e04044358c49024e0044006800f00e610b42418019066e083c090830317de006c1538061109e1bec53485c90bb617640db88b1107e19741328b5e87331d1c0f7c6ed08ce28f434481070dd628d42c38c5d140223d4455893913de10442a081250a320fdc0ff84250d0e1bbc39689b1064a0cdc4e482ad0b0a13b45fd86b114562c14355884d0732299c34881ee8d63196c65982210d651aae21685cd160a21a442a884d06e22a2457b85c1151a11c22c2c4110a821a1c2c2872c824b10442a08347024a2712354c30900e51a461358b9a8d1310442a083450e5a169434481fe8b4b10442a085070edd14ae135852a88231b8c20845a382ee315a208c5a50612041c12285a3082107a63ed847083b307040f4418b83160762347c30d149d05ae019802f02d6235232bc9dd06ee28a231bc355035e22d22f6c2ad14a1178601780d88b7f074c4eb85e51445168e60e88728aa3119c51a4107820e15442d185411695168e2a88aff0dc616922b5ca150e8a28aa2abc7c70b3d155616b80471971154637185510a8226f40ff45518dc6307a285c0471139134e5158aeb146910de5298a4f132910ae1748ba8885328f42c08a2a879301241e443d3867a1a3c396413581ee241a083c135020e10a433f83d2885304d44de86e303fd0f4e11e8bc28737277c5008ae914550cb61cd83d2826b1b8c2aa85570a8204d4349832d0e4d0fae2c48436865b009c08341358a82041c3718c230a16025c20841278dde2082083c107065a049c083832d137a1b8c09a8aa0865b1b8c08389bd065a308c2148107137a1b8c611832d150e0cdc396868717b215aa1c5c4bd1641049e28284e515960cdc093842b08ba119425e8303018104d656581250a0a139409a842507d60e2c1a288a8826b2b2c2828bdd0af212f409a44298dc62a1c19b872d0d0e2faa0d4c1a90b55074e2e685d913a9041e37185550aae15040e98aff020e10a461187270086075a083c1d315fe15042ab85550dc61c9c0e98aff0a821b8c61185550aa21bac2d1810701ea0c145a48666820f0cdc371825d08ca117408384d28b471a2412e8c9c8adf09840fe82290d610b8e17188f6882310445ab41d38dc6119c0e9456d8b4603d22b5c5bf18750f7e3a18518875328ec5148637148d0dce2f285e712cd0d962bf826b0fc2067c6364341981a18ba191c0750d960942178c075072e1b1c5994075872e070415780d300ea1f82150c385176906b60d689b684af0c245124247948a28b42f089e0848b1b940ac4243990613141e687fd009109061bb819f12cd08f610386510c5507c648781f0841324dc3aa41f1979e27620f6c98d04d6269a0eac30d05e1056637181588373184464a415f948a272c3a58a4a82b31b9c0144117898a1ff46418ca0818f33144ae4029926e32b406384c51982183c21387050dd200a408b8887192214fc1b940298052150c0ac857a822f057c65680c7098a3304307870510f6109c0dc82450a7e227408b860f03e20c8c35b41b98c1e321c29f854303da196c32e8bfb027e328a0afccad018e330430786e9084e057c0dc82450a8600a601487c5069106e63078c870a8606e20afccad018e1314660860f0dd21c1443d842702be06e4122853f113a075408bcca50212045c65141d58c1e2cc40f88ccf0d061ad20dcc6ab0c9a07b20d6c9b91336251c02fc42d00bd057e2a1815e81d72c1c07589d4818f24dc06341758c2206e464a804a818f0c3406340eb98f2288a063c0c701d6330c656887b041205d434186e919760a8466e8243160e2d620bac0c701d6330c656887b0412279c0ba8521035a0d0411e8cbb054207542e4865683ab32b443d8cbb0a42279c35a87350cae27045898964835b05d429080c701d601346618cad10f608244f381ad0ada159c2b581d50102329437482230482005459b424191a62b0c0864223841617b20d6c1750a42031c0758cc3195a21ec10489e7035a07562e486e91976195c15041ad8d6a1ab411c82570cce1654090830082eb031c0758cc3195a21ec10481750b92) (q (ReplayFast.packedGroup 6 0x91401388430976311c07a8b8105d61c12421c0270411140e281894512fe0adc4cd4841948a159c1238a2d020e2cb241fc83f004e119c5a0483f88ce1e2a41ac34700191e2e475878b147920a64bd873512c920864e088138e6a28d23d9c60b15cd1eb6233835a858728844f88a1312be0b0c4d9479b986228d2063c0c712bd1e2e3888a10858709ac16145038a0631fc4c0434d872e0d3459a476f92da14bc4be474180ea261a395c6cb0d8e10d44e8896d129e268c03a8a088dbb268421a89a28d53280c21a8a12863b1444414831c8d3f01fc03e86988147028c03b4399873227c233dc6e5131e09ac60345bd93f214bc504433d84ba0cf41a94589926e2daa13ec789103a1fd454f827d08a115a60c084c70af906262c5880d031217022a6c54b0a99105e20b851e8acf119c1868bf48acb193448f454d8a9a00320f4c1e90f41156e25d8c9e8a8f1a04341800c82db01fc0b645198e6a26ea1b7c7cb06de1dea277c4c5193d138e4ed873113bd12a656f8abb1775127e1a383450019125625d88b508c22f7c05c807688b709ac65e442b96ee08121ffc959092227f2162c2c50b5502fe05f83358a26118203dc78b12b627b424d89dc80f30cd4006407780ee01ec03c800c8403080445a43fb8302131c215419b8162126c0cf82a304d60b7c55c819a8317184426186e90096062c0fd43cb8dba31ea1e3c9ed09ea283a1d3c52f142100264a6896b139e278c00489f684d30864134439d89722f8a15ac4c7008e0ad21b2c30f13010b8e30682e286c700bc018859f11890d261748ada864718346074313886a31ca12ac313094d06fe29784a8837b32445ae80bd168a21420a9c65302a505b6040834880e7179c567405b8d9209b4137875f06c61a5433d85bc80231c4460b400f909a299c0e082b110aa2a242ed85bd0d920a6c14b814f0b12170c0de8af70f5e016c06980d502da29b412a81be801b003c008800d0f3624dc03980070e8e241a161c4ef085e0e72005cb1d0162002a15ac4270c260f3201cc4cf16ca2c7200cc2650c262d4a003c011001e003400380190dc62a6c39f80388543033425341e38f5a20ac0f1869f058509463ed846e836f15942e14101833e0e9a01cc0730e622de201ac3230d8e0942003c6e3001e0044006800700e62a6c5f088490e8221ec61d40078dc600e4008800f001a00d401d80070e5500ee3088ac8800f09d454d800f00220d9412283fb0076001c435852f02020a840db410190d620fc0078011001a218c3748275006a163415a8cab187613bc43a86e50201001e01d883f001e0044006836510c609141fd842f116209d401a8007078e204c00487b305da12dc5b343c7801e0044150c603054100ee54d8365048a0fec0078011001a218c3748821007600d40f78c8b1876156c3d984ef08fe21ac25984e286cb1ba441088b10546003c008800d007600d437286e70d260404435851903821b6c1b2883f0c1e322c25f83cb07a61ecc1b38813033e17440798bec86cb1ba441082a30bba0e5c17887b305da130c38283650c0606da178c1c1054609ac06982f105ff2dec2cf41ef898a07ba17bc511012d07be30783fe8037003c00680110036006448387430ea21aa4424401b920e11f40078011001a00ec01a82f70036218c24a8499187620fc302838905fd006e483847d00361bc441a401b85ee241c23e8011001e0034208801b1176138c376855a803711f40078011001a00ec01a801b05fe07bc46f42ff884e0f1a00dc47d001e0044006801b0f6612440f7886a8037040400d847d001e00440068035000e144422d8519021a06043a3807280370d9c23e8011001e00344508bef0daa127c46f86050c26204c45882bd033e2fb441387c305fe157c00d8280893f11f40078011001a07be27181ef162d0bde483847d001e00440068035000e1dbc41f88df0932127c25184e30de2218c61d87b30a8e1bd417b88410ace118405d88b5044e0d522b3c56914b50bde22e84630ad221442b381131902098413182f6908300441c3476f920e11f40078011001a00ec01a83cd084e22ec376876e906b003c008800d007600d446f88bb084e17e41e647f799062fdc3e2c2e10e0907be0068011001e1cdc39c872f03de30ec43d88488f37119c424476f98762a6c39c89068ebb1d7450f418b831607f23aec56106b51d560a3851c8e9727c427e8a4a8d7b1b2c35e82bf05051c9e37386e91906060450c8cab00fe21820c1c89d00fe2c6c2b9857b0282060a1ebc3d70cea188a384c4c50ff90d86021814706c23042380c5e70df62a4448743fd81be210a04cc91d004e24f2001c70b0006026426f8c2907fa0f722b6c56d188d1ac60b281128d57180c3f14173897605ca348c52f1809190e52c802704b3190c12c89e28d1f239c525468d919627ca344c9df06ee28aa32bc377162119164d1832b1375190e12c8b5a8b4b272427a89b6884314fc21085728b0b1b7c141455d93e210bc2acc245142515063728a368a5707042cf40f384d620744138a670f621f0c2cf81e701e60a121dec3bd00990cfe153826b0bca0cfa253c71b062214520e7c04705d2073c1328b15094e00e4113804704ca0ba40bb88b50b46058c0a1810a8a3f1564013855c8823009c5414259885e10b44f941cf839e09640fd440b9896280a1f2c01501dd) (ReplayFast.packedGroup 6 0x13143078705084e07846518573021205e40be8b1b03de00341af8b030cba0e220f0c08108ce1b940ac8754820b14b421384c50c1e1c140c181e1021215ec209857d01021b8c37286e702b2157c0b38161111502060c184c50c1e1c14213808108c604140f040818c1e1b9c3728183098a1c1421386e306fa0eac0f78105021205cc539857b0432020403e855e84332a141ef83e919021a6435182190c590eae0998081082a2a120c1c4270c1e131402486e50dce060a10fc24510750676092850d0e7a04942868731033908261358788833b182410f8a1e824b119c09288650eda28fc52286e7140608240ce83f4841328941048999024a21943f58a3f13c20eac6538a2c875729141f6897d0e122e02104c30f06062e02092c125062a119c0af412589de119c330812513e2082425d8999147e327c3d38a130b921ba44d9826b109228b42c083ab107e1b943738a3714061aa4189840d0c2a2782277c20904aa04944f88209097620fc525830d13321b6c3748c9f0dca15b43058a37081a1b9c3544125841210ec2ac891d14960e640928255087628fc41f830f133213bc37489b304d62102277c30f0876159c41f85fd0c2a28dc374840c824b049437382550b6d049627781248b6f280c51f8a2d148a18cc1d589e10b6e15022acc43b0ace28fc522883f0c6a1c5c21d8558923b009c487c4671495241e60288031576115a3a4c4670e92292a358ca0318d226ca336c7f515ee05c21d5c6e50d620eac48386e30cd9241e3718a368d630eac358455989ea156247fc3710b3923de37c8a828f0f176c008878691d72a045b848e7891e02121b2c6cf0daa0d944e448df872e123c50548d3872e26d2465c7531315230e3a38996917f260439f8992917728ac3988a26916311741858850915309545c0474188ce25ea2ffc97f1306250c3a08960869f1e242ff424f849e0d3a452c46714552286233895c910f31d44a182af12fd21ae2dd84f50b1d218e2e48b62902f28b43998a148f3b1e742dd89a713561b5c40b886b0dca12ec4d4838f0092258c2e886e3136619cc431899d084e07bc0f0838d06ce20ba431c94510d612ec1c789630dca26a42e880490dae218c37389a090c71b944d48673091e218c2d3883106ce1f6c6238085134521ae4d286e30e6626ca431c67305162e241c681ef1339205e40b899a907b12ec38248178e6a1b8c4d9479d8dd21e743718c8b19b226ca3cec6e90dca1e744cd84c3191e1b8c05e873516fd1e7637184dd13661ade39989a48d1f183c21384c50d6e1c14342c68503050e861d083888b7724dc60487130d1e1e7211ac5c1046a16ea3d3c0f5188d1a3e38987a70d1d044605b81108ee309943b8481590a220f23b8c4270ee10e2e428838a872710d424683928f67109454547218ba209ac0cf82810f7e1ee45448a67105a1c8453e409384d62b54049454989ea2be22a2c5450a9200323d3c9370e6a30223cec74707511a3e371868e8eef131c1ae46798a9a1cb21fac6e50dc61e6a1f8c477125d0dbe3c281d70a99015e02b83f507e20dbc5e48c32869319e43d442d583020d220cac195089606143ce41b385aa1c120d5c5ab058a06cc0d582ca8eb72e4441347578c12303a393c4c30fc5061e36f85d10afe2b7c3ab81870e4d1d2e2478397086a1f9c4018471155e03441f7472795be2b8c0ee8215120629aa26ec4bb071e322c026811487bb066422182cc82330604169835280db184c5924003885e1c2c26e84db0006046403683dc8d8709bc055828488871b0c36386cb08850dbe36f8bd70b32165c0cc836e8e3b15fc1a64311803e0c42380cb39102d039636f80e48b971b7c43141e38b96078a079c2af01e5149e3648526880311a4200400b893a002a0dfc587037d0ff601383fc87af1b3c380411f802e1eca077c58707ad0316288883c8053009c0144077823e01da05ac0b500ed02de05b80768143028403b4015802a0312009c01301dd195600f842d0876159c01184508ca725b427a89688c4f16944dd445f8ca624dc326847711fd02ee05d85130706117a2fac9ef0e16279229dccbf13dd13f652589371685094612c8a11136227bc617895d14021f3406984850a5e094224ac4f508fd11de49b86530dc619345c0446f98162722200c7a70bea11bc59a80d312910b2e2898494856314bc4d0832b13710a4e59589e882431d2c51040c189fa0b2a05cc53b061a0a4c1228121102a05cc05c80c08527009c329864d157d0486149853b0242195403284e90d82189c180814302ce1ddc23b851e852714ec09080270caa194c3268b3f048a2afa11bc5e70da21d6a007c2b110aa21340078a8914ce2bdc47987e101ae1b1c3648527080208dc34a40d98dc62e0204dc6c909020e5c217880310560dec557847115e21704298809b052608d406c450d8a1a1ac63718a448a2f0e5c21a8587002232a2286c9370e3a33021f0c0bb0a1a1182147c66b0b4d045637382ed030232ac3588726817b02f4173804d022a0f84147405d80ba0e1a080c26b0afe0a8c2e881008623137426d812b06ae29aa066c311019a145c38d40e584d6067c3c480e490c709ac0cf8bd290872af444142ef9086184412284bb0e0a091417782e502e6311c2828bf71601218630882eb071e099425f818b01023272424ca2d0dae292a421c4670cc2))) (q (q (ReplayFast.packedGroup 6 0x43c3f6892d0f6215940c881e48617183c15886e3061510e6033806900a201ac0278053043e0d643b2857f0ba21ba448481c112221b9c48c8c43072e2bec3f243f187e21d1c49c420f8e761cbc107440d8d2624e21fec6e31985083e1078938824b0ff449c872f02490ff6372893507e30eac498887b12420c241d7c75312190eae3a8820e865b119c49c430b92421ccc49e43078e6a0fc2161c6d10bce1bea0c1c74703050a863a38ad281f7034c07d42579262091e2338120848b24dc486421f88ce24e437286eb126a1cbc49e420f86122432104c90d062a24120e8c731000d06ce4908487034b1b9c48c4183863e24e209ac93d0e5e24e2092c6eb1279048e39b893082431d0c49c41098a6e14cc4f940c194962ee4269407582460742037c3070b29001e003807501821c2423384c5026a2e02003c06f08ce292c00380750c1615744f889e10182048464a86e908fa12bc4af89b314061b946498a3702b226641cb8a1301622ccc53c802480df001c51689f113c2030403a86e70dca280c51b8159142601bc3088a45024a06cc27a86410b1d01be51686e5146e001c3738b390c86280c37489b300de27c40608075192a15fc4f085cf072e257c02580d316660dfc5ed880280bb16ac0d281af0541001e00380c1041204940c18109148a12ec4f080750dd21b9c372806f1366280c3548a370e0a17543058a2d0afe01744cc86df04d631cc33586290c56303422e821d10a101765168209148a1b9c50180c109760c7c52588490c8201744584209818212ec09ac20f00e9048603787048213001c0c186e5000e04242c682470dce1aa4090899902121634233830b0cd104860848a370afe18c406086df0dd226cc1358c3d06ce010c5e54109945a01d430581090181001e0608075000e28b4305810980de20f2003c0c1188e141403a858d05de30345028bf9171e119c0038a0310920424318876707f9030651080c10e922912060c0c1075601d2060c6e50182130c18689990dd2095a060c7ad0242119c10f8a4b0996257c259864313e2288409a8a2d062a266406087f50dca190c2b38a370afe1ba41044135826a01d2090c0750f5a048409ac693026a292a090c2c3096e280c4f089f1145a119c12281210a4a21d42a042c38dce133209ac3af0269095e51b895f136611f451088af127a10ec25f8b0913c20cb43dc82570586272c074890e84af06443d68075081a095a161c9b3058610ec25f8b0913c210e436d8a9c858726cc4af82a502b20b0a21cca3712be0a94135847d144222bc49e84a5065b0e5c06982a514ce2bdc2cf8b33186a237c1968438875f1c4c3a786e9136609ac3058c9f194e325425d84af13c2257c4f883af140517ce32e865b14710b2625c835c821f17742c382c88217042c08784c700990ca62128ba50d6a2e9c02183288ab3156447845b7950e1a1c194817b0019169e47888a714c1156e5078747137515663a388c8883328ec3a389c286bf0d7c20c451f8c0e226227ec40f193616c2107c611041e1c1219ac4bb0c060cd41aa44ef84ea221c4b182a51281129e0c8819f12de10361c7861105d6099426184bf19910fd639883f18dc624f21f6c5fb11310b261cb867305910cee15e82a7057e240448488fd04ca0cec08c424984ba06041a9804304910fa6031851c87570e3c3d6438794e2167a1b0cbf90a3e13921abc46108c60d841c3414d8ec61df43cf875f06ae05321a0c50511350b2e00b82188403089c52a41e18d06080431541ad937207840d642bb881614bc3988a10856313143e2428f856219120d3cb9f13c501d603a8187926e1eb205ec0a506ce069a057c221192d020e36f86490c961df4481808280eb25f405789e105961b9451b85dd030e1ba405e895f0dce01d20c3c0af13c225f40af8a4505961b9451b85dd08ce292c02689990ab6180c516819f0dce280c1cb818712be1ba44d9828f0c72272c4158ae301d1061e52286e5146e280c1cb855b0c0628b42bf819f08ce292c36d85dd0ac224f445788f9007e123c15d831b06ce311c5098399050209b40c3882b06810e661cb87bf15c62a241a0c2350e950c6e2ee8ae117d90b2e37282cb13e2057c5228467149602bc51b8159142613d418d89990dce0d045168603193d0d064f0897d0bba27c42bf8700841308244d9431b8dce057c52286e913e2119c5258159142613d41cc80af13c225f451b85dd0ace280c59c8075072e257c6488603020e2a4c31c42cb815e27844be84af0992257c3728a370bba1ba403a42a1859622d2147c4bb022901d64d98a03091e0a3c36386cb00e90a3e50189b301a60e5c0e08b3306fe202c36485eb0d61057e34d812502be06ce1508a4a80bb0d9c2c6812513c21b9402e828f146d057e34d871309f904261b3858d13c2082c1a0866b0d16169c51b40af8be604243078125015e0a840af40af8212183c092831b0dd21b9405741098dca28dc26281090f8a320c0d9899912be01244d9897d0b66119c52586db015e183c2ad81ef194e27c41c68c6f145902be5258275194e02ba10cc62b175e18b20c1c6e3019a20ea084c1830211078629789ba833b23ec34b406f861a01ba0c1c081033a1b8c23383f1030506762628081194a0c7c49784770cc9060e0ce86608213129c04080d8820b131437286e71139020608280810306) (ReplayFast.packedGroup 6 0x201c2c3857f0fd223a447083b502b70d9c601413d830212f421382c906de08ac42840d5926e2322048c09111e2009c47c80d5027723d439d81358d262322087c3090ea2232206ac09111e2009c39788f88123009c47c80c50b66043c06a815902e602942828467107a23d414f86e9118a04d45ae88c106c62b34048413582b21ba4462883d053e05cc0528469006200b4017803311720494466848f0eb203e436588010f2504960ac850502e612ec2138ca3084204f408b815a821f009c47c80e391ba119c39988f481ab119c476873111e903162d98031005e00cc2e480c511e2038c470857f0b4220ac4188adf0fb6043c47684670c1e23d446686d701aa234409288d9004e04ec47c8c4711ba121c2948472824b031447880330062172407188e10b4220c43ed802f086a11d4091c52f0dc6001a087c0c5024623c2071c0c511e2172401880330c06182447688cd021e237424380e30fca2a8c57b85c10d8e306a087c0c511e21824466860311da1724018802f00661b8c0af86710b8620c43ed80d511a215b408741238dc623e4398846711e9043e46c84350a5e11d2071c8cd090e107206ac469090205aa062c5c908d200c401780330df2104446c8435024611f424684830912124446688d111ba22e406a88e10b4220c43ed84750a4214bc47c80c50df216cc47686170ea223240c082e900a20e2c12f8b2281ab048c24888b90906234424688cd08fa043c46086050c1a0e0c06a80e28247043c46086d50df2104446c84350b9200c4016802f0066306c1bf80fb100e15fc15e87e91512238445e85c30c0e183447688cd0d3a0eda062c427018a1e1408dc55911e9043e37c830f11ea0c542ac40e391da1be420888d9086a1724018802d005e00cc071860d119a133c24688070fd22a2412983b681c71b5447685b30df2104446c84350b9222f430e82bd070603ec23e84890922237445c80bb01c616c207dc6fb16ca306a071c65f0e8623d206ac5c90322035452b88c081ab22f44768031005a0af40f387ab14ce0d8c39b86ef11f1027e5f889cf0932278a04cc207023622d2046c18501aa19b2045c43b00be200c55d8467061a3182043c7310a1901ae1d38a0080d326844a2899f134602c4242852f0a91019e186898880370cb400d8935060e0912029c4250019013e132804e80a3011c174818107f6027c0b281630716097c2d1401b80360fc4486401b80360cdc107893c809f0ba4250401b824a006c10781a48037019c034805100d6013c029835901c6095c107893d0dda246404c80871032006c49c887b10e62484276808c8037083c49e801b12021d1c3a2890d1242022600c87710e4a010c2db4087886a022c37c801b12021fe43cb8455010e2c1447e892505c6022440d893916fa03ea071c0e312420ebc07181351241038e48880e3021e243418489391222006c480806b00d2019c029804f00a21d0c3978931127a1bac16a86ed06b223f448c85d9010e1e64494410f8e8e1d4408740e3834a128c47e80e30036240416a8122834b006c480893d0dda24642448491124223f423389390e8624c416a87471219043e49c887b126101de03b88b481f7006c48083230c1a24542d484f5161d022600d8901048e24c432c89390e8a1d1c49082d51219021e08789090116021c04480fa830724fc539410f926e243439d810e826b1d14206408d811202342b187390a460262090c5e50df5038e39d890c81170484486808b01c50486206808b0e8a2482045c08b12120a9c15682088117022c48282b9121a0484498833b127a1cbc20641218e6e043e377893c8117060c48686ef063204d200dc01b021e083c49a401b821e24d4045890d024224c400d89390ea621ec49040e38ea62482045c40d003724f4033806900a201ac0278053043e0d6408789350bb61b3c0d28905057a022c37d81b3003623f2045c1a5120a043c49a893d00ce01a4028806b009e014c10f83590bb621543d7808b0dde242200dc10f126a069448282bd0e8e243449e806700d20144035804f00a6087c1ac85db116621dc00d82d312120704135808b0f562a8c533859f052e0cbc37687d11232149c23585c0803711f408789350e8a24843a3890d03020484498893d03b60cf42a681550f0a24440268425091a044c00d80e3123106ce49a84910dda24620d2c10f054224d2090c10f126a048408783ab1269043e196810f07ea24c2087c307121a019c034805100d6013c029821f06b2043c48281a5036624442ee81d90dce24a20ecc06700d20144035804f00a6087c1ac8307121a043c48281a5036624442ee87ed0f62022c37489088117019c034805100d6013c029821f06b2022c04382a303b106ce033806900a201ac0278053043e0d64043808919161b9c37488fd18ea246448480d303820e1a0d2c90500ce01a4028806b009e014c10f835908fa1ba448482a30382069464586e711fa246424280d3122a167c1e987c702021d920d2c6e9120a24440d2890900ce01a4028806b009e014c10f835905e2120424388fd122a1374490410f860e24340ed86e906162444026810f08fa06cc37381151232123c47e410f80ce01a4028806b009e014c10f8359060e24343748909061624440e0843900ce01a4028806b009e014c10f83590bba022c043808d0dc61b9c49e89191886)) (q (ReplayFast.packedGroup 6 0x2e9c35682250ccd027623386e70dca00a437183d301422894301809d08ca2c0409c865d06aa02bc45a409d8172119c37180a1144a180c37386e50052116404e40b988ce1b8c0508a250c061b9c37280290f5a1c9c22e84610e0a2c041708bf68143119c37386e500521b8c0b98c47097615b458087f7014204dc32e8b80814304dc5ef88b50352028203ac6e50dce059c502802906820034105806b02e6119c37180df16da24dc315820504020674050406b8dce1b9401484bb02ce01ac05c856d17be159402e81ab031a01d2035c6e70dca00a425d806b0372184441e812505ca1382035c6e70dca00a425d8c4702660f840a9806b112504ce37386e50052311c0b38a05026612ec02481ef09c2303405f8bf90a8e1a9a08dc75d05c231c204ec2010b5d01a6374811b0dd21b8c00380690d6d020e430838f05d6099434184bf031501a63748159135a01a425d8083013a057e0af865c813b020c3748159135a01a425d879d02be1652041c6e902b226b403486e70dca02740418757084e054c347879d0d5a1a0408b4083813a01a404180858b5612ec1138851187101d637386e5043218ac0b3854700ea06a43e740838dd2267404e8159135a01a43ce816901060c1445a4083980e1ba44d385cf00d205644d6879d0dce2684042897f0976158437180070a8e0d0466c89a30dba1f8c1c7808282d312ec0afc51309250276374808512fe05644d6856100d21b9c4d08c070dc6001c2e486110c06183c3d389a70f3a26744d186dd010601ac11e8a39013901ae37486e500d6151a04ec893047a21445e54083803600b429783970afe258c0cf86db0e0e22142778945007e123c1cc831b0e3a208c3e4821506ea0dac137881d01060272042c6e902b226b403484bb0dc6001c38386e71342301c05f81bd128a056c4d3879d0afe16540af85c90c1e1e9c4ce89a30dba123c29780851102200c33588090d4e224c1e88aad1795057e3748069097606f441e87c505ca07520adc6030cba0b120acc6e303a1054e0dc8c8b010101a637486e3000e159c389816915b21ba44cf86e502b21c4c37389a1180e1b8c003808702d21ccc4d28153133a0e5c2e38069134e132435541538e6626943898169010e322c307842700d20e3412140718bba2bc2018c603194a01ac37386e300e20f7c2af803080e315c40a08c85116900c630184670af61a842d485ab00620fa4038838480d7132402681150dce119c371807f0d3e05e40ad81530dfe057c2bd85770d42059c41d806b0aca16a40c68c9b0c59059e282802880d7119c371800702c61b9c58c81650cd601aa0b2c25b13bd058e4df8735145501ae410891b01d60e5c3a68a8910de05a40918357014a058439a832b00d61c8a0b0c57f130225940cf8aa482bf1bdc264804d022a05e40b3816502c20814086415382f2132408981530e09056e0bc84c905ce324408981538d4a05942bd413d86e617c44b8413b95ea166209ac4c70791003e00d802d091a0e5c17e800f0df5048e58c80eb04b2048c39a8a3512f628ac4ef806b13de07042bf84810699048e4e089bf1392080c4da411b88ce26c207dc6130789038e317840f118d013e0c084b5009e0d7206ac23904d1031650086d313dd02460b3855e809f109c3c282490a8900ce0c087768063089c428402d81aa0d2c0168467023500b601686e511c900b601688d50dce23c401688d500621bb447c40318e5e04ea017c19101d100b601680310dc623e2016c02d0122236421a802f006623c42e985d90b9a23b446688e1009e196c0628c1b08ea11b4241852111ba205446840c5805a23c42e688e10ba623b404888d9006223e42ed88bd01c623d4027864d11d21b3c21a880300220314460826b0dde2312062c1b1111a0b742ac404f81c623d401685cd11c2176c45e85d9119a174c476803111f2024446c80c5009e303c468404f8d9e11a4241816b09ea200c55d845706ce16b40d888c10e8e220c46488b91132099419b804f0d0e168c24b40e3805a173447085d9119a174c40d88ec806300b401888f10ba617642e688ed119a2384397881b11e900c607180330062024446c8435005e14bc23a88071512136447480c5024617142bf80fb026a2382091c0330062024446c8435005e14bc23a880715121364474802d018a11a42d9866b0ce223b408788e10b9e174446688bd098a109c0dc87fd0e0a1a1435a410f88ee32bc3568425193618a207dc0330062024446c8435005e14bc23a880715121364474880b0bd60314364857f11c211dc398873511da232464186e91172231414d82a5055e230457988bc805b024446c8435018a00c4016802f006603ec478846711ea048c23a88070fd22a242d085c10b8623842c3866b11d211dc2d483670dc623e433888ed0e662374356841b084e0ecc46640fb8122236421a80c508d203ec2b388d1090605ac1f388030b0e15fc55d88e911c2043c09ac15311e9043e241874309ea23b40ad845681f703ec46e87450ea604d447a40fb8122236421a8031005e00cc07d88f90a5e1cbc39b847511ea23b44038511012e2a2426c88e881f703ec47a810f10f623b2087c0fb021e23d207dc6f90122236421a86cf0e861564476815f119a022409e88bd1172124416380fa82bf1d0c476809111b210d4062802d005e00cc24684cf07ce) (ReplayFast.packedGroup 6 0x239c4c140eb8d921b2c13589871312250c4c189610f2214bc2ee8880817f12ec1fe838f010a1ba426e8083010200d41e986e7017e26442c385fe817f17ac3d884bb07fa0e3c37484dd010600d4301883d053e0f4c03486e70db602fc4e7894912ce034c29540bf89760ff41c780690dc6021437484dd010600d4301883d053e0f4c014846710761b9c372809d129a25ac01f81c10bba079c0c8833502860d5204ec72b072e02741788c6b0b0e255a04ec397128225d4069848f0b0e07a2042c3fd006a180c23b808481071b8c23380070dca0272040c03507fa12ec05f815a806b119c37180070dca00d451a85ef062a020a01ac3fd0106020418a8034817b0e5c0e080d3091e0abc599837f10161b2461640818c220b9441e403588ce1b8c003882907fa020404181bd00d21b9c05e89f7137e254c01a89d4817b01a437283fd01021ba404181bd0dc600a423380070dce033439580bd04b611ba066c4670dc6001c3738b18817b15fc395839708de1f8441887db166621c2041c6e307fa119c25d80070dce1ba43728083037213740a981631632059441080bd19c2265a05ec39700d21b8c00388290afe0404654408388ce1b8c00386e50106027651a87350bed020e041885107fa119c48d86e3005220ec25d8069000e1ba437280cd013a0d2c1c78263017a0124297843501e603ac07a898318ce250c4b08397091e31f207ac26b09de03d44a4895312820e5c2bf8c6a81eb09ac06980f50afe1b3440685eb10060a6c46f81c112cd03d64b882f113a903ce307842703de2d4c20a8104813b12ec1fe80cd08ce1b8c003809d0afe058a04ec6e90a06020c42884ed08ce246c3718029107601a400386e5013a02f44c089470a5e10d413588a30f1a0c944088b85189d0276233809d01a61cd44ae409d86560272066c46712361b8c00386e713ee261c4a68b1900d20a942bf86e70dc6001c1c7872112d5020e1fe846712361b8c014883b097601a400386e70dd21b9422e8367010603344fc89f71372261c26e838f129a25ac0e0819f0ba203cc5f640cd8dca1ba437386e3000e01a401483fd08ce20ec25d845d06ce11840528083123603340dc84dd02a627044df80eb029a26d2066c6e50dd21b9c371800700d200a41fe8467107612ec22e836708c2029404180bd086a246c49b89c1130226fc281826b0afe1b34034826b161502f61fe84bb005201a437386e90dca281c50489bb131213741c784ef0d1a25b40e081608107119c45b832b08ce020c04ec735123628d45158a11132e15fc21a826b02520bd2041c46701a61cd44ae81b910f101d650089df12ba0bc44cb406b810e001a032c40b0a5e0aec50640298dc6001c37386e5005202740668065097601ac5c08075017a0bac0418704817b25dc398897a81071b9c3728029013a0334032806b0ada02f203ac09d00ca01ac37386e50052076c07a80750ada186203ac09d00ca01ac37386e50052033437181db01ea059c5c0808309761f14270847700e903d637286e7005201940b3809d00d603343718b8103b6020c3cd8069038212ec003839d0816031c06982af01ea0ac430f859f0f8e040445d40f58dca1b9c014806502ce027403580cd073a02f649787a6810712ec6238c83030215b430c83bf0af9019637386e50052027406686e3000e28943d6808301f202f426182ed0e4e322c1f0804d18be16540f080f5001a11740bb8c6317ce019207cc97b0e6625ba05ec6e50dce00a404e80cd0dc628943d6808300d2001c374811b0e6627d450b88e312a2034c15780bd13a60f4c25f8c71142a0b840b0898a817b01a415786e713ea034c3728a170052027406686e3144a1eb404185dd072e00fc178848f11e6262c3c987e5062e0b8407c83b502b602f208dc6e30f5a1b9c3728029013a03345128069146a28045a3895d0382034c157811b13be177446f82f1100e265c544831702b60e6a08dc0690dca1b9c014809d019a28d40e086e3144a0f4c25f811b1456265c0b0c1010aad028606982af0539027637286e7013a059c37188450051027623386e70dca00a403486e3000e1ba404e80a106b62e0458c8173188e0bbc052836701020c34075891b10f2096c39a8b59138205361cb81608037006c2d3402d805a006c0a64057805a006c02b4195803600b40ca409b805a006c04d41e5805a006c18841d9805a006c254405b803600b402d41d5805a006c3bf41a38036068a0e8c01b0f8106ce00d85e08263006c09841b1803600b43f741ab803600b41f741a5805a3062067c02d0036033a010c02d003600820cec02d1779062e0168bd682d700b400d836c800b00b40024169805a1d820acc02d0f9504ee016875e827300b45364137805a006c52f4133805a006c34a4125803600b43c140598036016206fc01b0ef902e600d877a815f006c3bc40a18dce1b9401480a108ba118458080af01ea1c1417082ed17ed02be37386e50052028422e846116020d9c04e84670dc6001c37486310cc20e3c181891b17ee21e426e8c8b0e66191c05784a71429028604e84670dce1b9401486e309761bf425f8a250142119405c86c109ce13a446d86630d321ab40a18c5281731b9c372802908ce027425d86fd097e1b8c51280a108ca130c1818bf6815f03ac42d88170276092a050cc0d06c22fe42728409082e)))) (q (q (ReplayFast.packedGroup 6 0x17c1e187550ad1017e009803b1916060417684c50006076c04180310dce1ba465588d718c62ddc1a980d5060100ee00280a100d2000c0e081db0106004c01486e3000e1b9c37486e50092221c01d80650c3e102c06380d305fe017a01dc4c50c1e109c1fc81ef01e6045c20983510af5001600181db01061b8c01480130dce00c412c8069000e1ba437289e3034e261403e826b054600145b9804905b21f343ed8475071a07bc6614005991627aa001c01300622b94050808300261b9c014803104b201a437180070dd21b9400189f3142225b44c482eb0e1227441cb8005023e182c641804b129e08ec599819110062b8c22d40058e1205d404340038106004c018802900d21b8c00386e700061c244b0896b12f6194c23f89411916021a001c0a101061b8c00986e70062159c0038003130e265c4c189610a5e13d41cb848109160dec43a89070dfa1324403898d06ce012c54485a90e6211dc4c98991007606ec26c40038106004c01880690dc61b9c37486e5000628044b582eb000a047c3058705190611f4025894d047602c40c88025157a116a002c1750815000e03486e3000e000c4ef896709ea11fc4a481b909c5000e37180070a5e01a413580a1010600a441d80130dce00c412c85670dd20e5c240837b0f4629941f588030b0e162c5718003145628f44bd84770c1616ac64181910a75000e2408abb0caa202429784f5004a03b404680b3000a05a43f8879f0005028604186e30052004c0188069000e1b9c37289f9141227a4149867b131e11fc4aa80a112e606e43cd40a19412001c4f489f9052611fc4aa82ed014212044eb83f90f35028615181db1412001c4f489f9052611fc4aa818105da13242de889f107609642b3808d01421fd43ff8af70fb21f0c0b88b8d09b603246638113014a013414283ad03260a32050c1db19060bb41498a3513d2282412c8567004a112c052836711ae0ef4026852d0f35022e297876f13a20216040894e80cf004c374806681070c0c009407d8dca00c44f480130dce00a412c80690dd20134041806789920452009c0310dc6001c00989b708ce2d3a009c01308ce1b8c003802913761cd45084013802600c401480690dc6001c3738067065626e4233807c80cf119c37180070dce019c4dc8013005200c4034807d8c4e0c344c0847f00fa251a033c30d00cd01f60a98b8080cf119c009803100521b8c00386e70dd203640a9807c806b04e405740138dce00a401880690dc6001c3728013006a27e42de89e91382255436c867b061e204a01ac0130dce00a4018825900d21b8c00386e90dca019c0418085038200d44e789b513a2252430d832b0a5e02845bd8400810b1b9c034802904b21b8c00386e90dca259419580bf0e6a0c3c60540358dce01a4018802904b2004c3718007006a02044a387351141020e4b4894b13c62734040c5dd0179019e00986e7005200c412c80690dc6001c37481db019a020404280671296069c4e6848f0e061cd41358b9713dd019e03486e3000e1b9c014803104b2186c033894f12a62524387852f072e1e8c39a8943063e2572033c61b00d21b8c003832b0062146c03481db0dce00a42b386e3000e019c15580d306561c3c29781710db2200c40588050e6a1b241388adf157617ac436808b0caa0a7439184f309ee16d445280830123119c4ef408386ee2a7c0418596810b09642b381ad111226ec4a389b5136e26fc40188070e1e14bc242839706ee15fc2e7871d15be2aec3f488750f46165c2ce81c314c613dc041c217034502060668013005200c403486e3000e324c04089bb128e26dc4c0852f058102066498013006200a403486e3000e1b9c374832b04aa01f639a8250806b119c58c40138dce1b8c00380130372333400981b90a1a1b8c0038031006a1cfc4db4035802606e437180071996004c0dc850d0dc6001c01a8671005201a437386e90baa01f4195828f115226fc2bf847880fb12041cb81b90a1a1b8c00386710052158403e8b810e260204387852f15621a42040c8950262281a03ec60b192900d600981b90a1a1b8c00386e500f9004e2648031005201a437180070dce1b9400982e7006a119c38286030245017609280ae806b14342eb807d0ce21cfc12c89b9137625944da89b70a5e07041cb8481036d004e018802900d21b8c00386e70dca004c28685d7117e22a401a805d00fb1cfc4e0405d8afe19c42b3826b0e7e26e44dd89b50e1e0c4a01ac73f137d004e3738029006201a437180070dca119c091804d0062180c0098a9906aa15942d5817d08ce132401880290dc61b9c3748035021a0514215857702da024201ac0170dce1ba41f2807d172a0572009c03504020634264804d0dce1ba432e865b02fa06d4086815d002500d630180310b520e1400b8bc4806300a437486e509760ff401a83d30c060204041805d037217cc0c185a90b5606a41c08221016e1abc018846080bb020c04083fd006a180c25d8ca502be0172041c6e700d200d41e9808101061ba41fe84dd09760e3c233808500e902fe4b5876f12c225044b3840716f6237a03ac07512f5021637286e70dc6001c0348029006a0f4c04080830dd20ff426e84bb071e02140758467107602fc405883301f21b6c08089cf13b21cac2c386cc820302744b58bb113f503e64c389891286) (q (ReplayFast.packedGroup 6 0x40415f811f138204745b5894702ca040c4e58169091a176434d8561005a05b44db8097100e2cd4267802b0a42054438f8001045a017c0bc85790836032c64c89be81971d34577879480bf00b400684250af205f41dd871a8003032c0d987e500022a8c02f85c2812f040c4e58a890516025c4e1416d897a0c720b4c42d086a26dc06a84bd063a040a0b3c5c1046a017c00081b282cb0e3437a82b511a626e202bc467002d015602a8056800b1b24002416389aa1472032c54300c9058629f806482bf14f4032415d8a120192016c50700c9007e00f802c80af0fcc02b415b8dc230da028c4c100a1024e370809280d7130403540c5818a00ea0a9c58d10d5002e36a800a829b10d40df414b8c0e18da043c01f010d04d609a83c4828f18040e74023804607520a2c6e10d8502ee26080ba81df1c44077414180260442093c12701e504fe2b58026826729dc026413198ba00ea094ca750099049643f803a8247162407f411d823a045a08fc6f3022d0476377854e823713ac03240378dde1eb43098555008e00dc2138b75001a105420986ad176615bc2b9864f0a1d022e3098555011502de4cb803b05722722001c003016d01f6001807c8023000c0084117800610da00dc0030035045600184188227000c5fe411180062a0a03dc00300f503de00180f6821f000c1d4410d80062a82084c003046504160018b7c8207000c40741018006305207fc00312f103e60018a1c81eb000c45340f38006271a076c0031475038600189ae819f000c52040c38006277205ac00313fd028e00189ec80ef000c4ca40678006256a026c0031465009e0018a288027000c026846700260d2c61140138006019c4e3806f000601dc23380671452271c3758a330afe009c03286ed13fe10d402680130cfe1bbc4d78a47169a154c00b8303132a18a413583d10f421f7426d4067810a013633f8067009a127a03fc6130a15002624683970011013600180b50cfe1bb403b807f0a96109406185730af2033c02684d10f7611944298c0d06bd013633f817d01fe040c3b585950d4e01341f180a2819f01fc2638a7a818719fc11e887b10a2051c013851c816b0cdc0614077816a020c33f864d00ee2bf421280cf17fe20d2067c083018719fc03340b58cfe19340618629004e0cdc28f83030cde2f1427e40838006020a03bc64d0239005e00b878b004e2d0200bc003002e038441d867f03fd005e00180e11076005c067862b04161534032870b010a291a026c62b00ee18a200bc0e1002e1cb441d40178006033c31580e1002e18a403b820b00ca1c2c41d86ef136203b45158a470d720c941a38337001a27241f18405055a013437686eb140228d42e680b50bd6216437d8c2308fa31742898572816b1b1414c8a7f019202d44ae40ed81c2033c314862b041620ec0768347001a101449b800315fa2a8205ac0b5014503b6070883b0e5a038441d80cf0c56082c2a680e3926e000c61140cf81c20194385845f125e000c07080650e1628ac3188a47115620ec36286b90ca21bb450086ef13621bac51a85cd00de272461182ad00ce0c941a283470e5200341fb80cf13be20542fa8c5d0df6213c4268adf14ce244c1b881d0819f173436286b9091a1bec427884d15be299c489836b03a1005e070883b002e083454b876901c6231c2028337019e0a1c09f80030af2308a075c8f7000d03860018027031d022e02382d7004e109c263854d006e15ec2b981410116147206ec003138e251c1598491160903660018365138d03560138064806b066401a40cf841a010c1654007800e292201ac3d907aa00d2066c26f027500be01785aa819704940b781aa80cb019449b84670ab62842063c4270c0a1ab204cc2c30bce067c55540778416081c04c800d0fae01da03cc33300f1002600486fa81171304309808a817f15fc2d0823500bd02f60ac818b06d6165a008c56713da10bc00840b78ace1c5c3e98027078d02860e28327052d027605886bc812b109c25c81d70a9a20542bd826302f61ecc00640498c0a0e0c25c8427011a0f3c0d78048811b12e44288be2811701ac2aa800c806f05e40708112802b005401b4087815602cc01a40858df2020e49b807d88ce308a03ac66b15d501ae02382d7116a052c1be806b03960374088406b83f208840fd4069808e184c1ca8b7480cf088c33c40658dc6001c2338a11126e146202fc1330512071a002c6cb0d7e1b145518af70009013645a821d043100fe1868467123500ee0018a4680630c3448d40298c0a2f92009ca1d13fe2cf42918027141d00264268af710aa2a24002cc5b08e1000e371818700260c2437380290062096403486e3000e020c050800303b6001401d804d00ce01d401f826b00be177400484f5010a27ca02fc9cf13a212544a4403f930e260c040894280131b9437486e70dc601a401480830142000c01d81db009a019c00380311076001403a8887007e017c0e082590ace00244a689490c3603d41cb809d0c0606dc335810e801301a40e081db0dce00a412c85670dc6001c37486e5016201944e780090936025422781910fea1594551810080cb11fc04089d080bf076c0358074807f07040ed82590ace0424045889113e6273c4c3894d09ea14d4135849b016200fc3ac844f0196033c3fa403b8052004c018803b1906) (ReplayFast.packedGroup 6 0x116397846700ae0424455895d170e28d450082bf016217342bf8b0502ba1b4c4278855109a215c136826f15762a2457b8add07822f1c201837100b602fc0ac87a50eea1cec022812f01f9012e13282d1025a012c2a381cd00a61aca008c6eb0021005e23381028023119c00886eb08ce05b4378846700e21bc400b872f01d5005e233805702ca04d400b80f1006228045158b870de626c4135806513be1a242f280d710d2213c42a8adf15762b8c166880d0fd211442c180b30156015404381a10d750196233806502ca04d437989b10cfa005c07883ad0bf2131c21380cb08ce015c1358a2b115600c4092897b05f61bec427885515c620343d78145034a1dcc00e81eb049a1ad2032c0650de2119c038c48302621cbc5014065826a1bc408f806508ce047c0b28017013204f42fd810304ca01c209ec4670b7600c409e86fb109e2b7c0f8824107b50266233801701321cbc0b4411f88ce059400b8a01147a10a45c3811f026b1bcc02f411f88ce015c515803100de04d434489df0bca047c06b413588ce026615a83a5028e040a037c46700ae28ac4558031024a25ec17d86fb013208dc427863b04da2b7c55d8ae3032a11245b740178dd61bc400b401f80ae309a00bc4670de6017c00f803b004e01dc0518067000e02d407082cf01e604d433e801701fe01bc1f6401788ce09ac01d819f0336058406184f5002d04d62338027006203b40898134828328ac032c72f1459007e379814102d5005e33e85f9084e2d4c182825d116a007c0bf8c59002e01920b5c46702ca05ac0b6c9f10e5e27ba0b5c05700be05b43978a2d147e190c4af89b30b0205aa0b6c46700ae26c4515842912ba2e1c0b5c26b02b905a62338a4b145a25f451f819f07ad059638c899882c3210c16f415d893a02c42c8415b85a6013a0a6c85b0b7e217209ac70d016a019c13580a3016210b436687c30b0904b60bd833906a5048e1188122825726b44c98a3104d62e8a090cae30d79047e063884e81a710bc5cc4039886a034c01c411d8166056a08bc75b0b310416571888f101903a60cf8711085e16045538237109e09b41378adf15760a545b7802301b310bc27b8b5481af126409040cd8c26011c15a83a1079d032e02382b5079e0e8c1c440c795be2aec4068c41153d0196032800c817f09b406640a9815211ea03ac38d00e9026e1c680be80030ae4000409784d60e4a047c5cf0fbd012e0f981f50c26012a038c07105a902060238613043608a40fe407988ce0412038c181065201e200ac08f0029017e49b8116809309d415e8122805f09ac37789b0800b119c00286ef00230044003402b80c6058a008c0110075007e0ae88b480370f3420a889c800b24dc0024017884a05842bc400580d6001406a80070106005c12a803a802f1cd407940058106001401d801704aa017a00bc005007621ec04140118e6a24dc0794005800a24dc3898102800b03b431f80490b761c4400b80a30ace038404180f50c621bb437580b5009a004433586750cee188406380c3000a03fc579851f00ee00bc0794005872e12042c384f5085e070428b85dd010209c4139837f000a026c06b87f5101205ac012812b09bd004602480830dd6013437680b5002e028c27a85bb085e03840768631002209ac04b807715e60c0c00d88110ff21db443180ca803703fc070826b00ee18c404b85870c7a18fc38880f30056006c5518b6300e2172406188cf084e08fa00dc0f301fe09ac03b827304e2028c27a842f0ace18c43fa87d501961724302882d018620c4240839708f21f6c22b8025155e11c4298801f06d20a44096824f0035032e0518567119e16a411f8367084e112c24080c280231bac02685870dda02d405184f5085e1c442b380e100221e243e3882b0fea1ee406580f301b201dc57980ff0056070419085c5053617242558bd481b30384074802f03222fcc06140cb8dd6013437680b501460cdc06582d5062a019c44180768197028c06a842f0ace03fc0e083210b8a17242ee838d0186109c063813503ae1a1c1b3854d001a31dc0aa817b1552042200bc30d01da18c4041806b126e032c43d803b002e03cc06c80c300ee041439a8007005f0354070826b0dda1bac05a804d086a145c2c3878901fe1ee4303802e821f161c1cb81e881b3020c06c810f10f6017a06cc083097200a41c180490076144422e40cf86ce31da065c049011502ee00380f30e6a022a04bc26b038201dc57980fe811b09ac37780e08117119c01d406b88ce043a02fc0ed019e18cc013404981da18d406740378b0e19d43d44029805202ec32e8b2680530124046865b005100b60168037126e260403b887b119500de49b8981118601da016c077126e2b5c4c0402b8bda038415480fe8003045c00086f51371000603e811716d6047c4e08981057e251c08e8165053e11a400089b50c26011c15a84c7084e0f3c44e8415073e23bc01b856f06ce022c4e5802d0056017c035885118c9017e23480d9024e26dc2d289068057131c015402d928e109c263852f005722d40be815d0ae9000608b86ef00fa260415f8947023a045c08f89c116d605940b4848d0bb203644e5810300021c3c297814d171a270c401880705ee2aec40487e9151226dc5318189012e13b428a8b510896061410881e4800301f408b8a4d1302))) (q (q (ReplayFast.packedGroup 6 0xb5408c80ff049a067c08b4033821200ae13586f501c10096233826d04de03d4051837102721dcc05f87b7088e09ac07083ad00761a6c318864b0b2609fc3df87af0e6a03cc3b880ff045e007407880238dea0422010c46700ee1b2c003804d0afe028c01d80210046165c4128ac708a61cd427680f3006600dc084402380ee028c026857f00421b2c0038631004602ec019877109da03fc229819f11d61fea011c46704d6038436580a30076042401b84530ff62a042ce8735005603ca010c05708ce09ac070800708fa00ec07a869b014a02cc058844504f6019c5b8884b104e21943d887170e6a18c43258649020602e43b88c2b0f6a03fc01e822e803f119c0008027002201342bf80a300ee00c401280c301ee173c0248021003e017c011842d008b1bd405a402380ae09f2010c46700760354009842f09ea001443e401f88ce01342e7857f007603d42b0869b000e007c2198431004201140cc813b0096068401184ff01bd012e2808bbf0b0901165e08a9e805700143188191033e012c07f402188ce015c34d856101ea00ec003801f085a02d421884330b9e15fc22086f501c22c7c02b80b10166192c32480b9010e1e3c1ee81c30f8e167c14b814f01b5007e02b85cf0afe01141e5802b0f1230f400f87e7105613fc40e864b01560d2454f8199004101262e7857f0146013c024808d000d013e365827704f22b12024c4670b9e15fc05186cb008a20ac1a487e704d6038401d869b00920bcc32b8ac501fe18c400281910e6a03cc19882d500950126233805704d60384137826d0d96173c2bf80a3007603d42b080a5016602c413d8067103e212c27f88650042192c00185c7096202d2012c4670002009c00880a300ee00c408880250dde017a012c46700ae004c04680050076035427a842f084e01342bf802b004a02c402480670b92174426380ff008e033c1e7402588ce015c04680d5085e00ec61280248093015c06a842f009a15fc0558c210361010613282e90101008e219819d004602bc2268ac106f100de27684f5008100ae280811c8003000423389ef0e8e2eb2010c059015e1fcc09c841f06d60e441d8400188ce015c008803100420354009842f10b6000451584f50b760d3c005c6ef03d9000600880210002002c376809e80171bb406a802d0026002c27a8747085e16fc16d85bb10b600ac01b887d136a0604027829f00be01241328b22809f119c02b80d5002600b4005842f0b7e13d416d802b0e8e16ec42d803710fa26d40c08031029a04f4135826505d22c8c4ce403780ae10bc4eb89f906ee195c61f827910d100ae4a4894d02a62552005c05708ce16fc42d80d5085e00c44ef8689146a28f424c833f00160114401882b109e1bb41a18037160a28045478531057a059c267400188ce00440108001122e173404481328003119c0108013009e16ec008803100021bb4233847d0026109c06a81090e8e049c2b4836f0056143a000c02d01aa10bc27a82db0e8e015402d80010df6213c55d80d903b1016e009802d01aa255c4a38089024603a44a04055802600b406a8a2f12aa2704000808901d225ca027c4670042004451a85cd0dda015c2338021009e004c008885b01aa10bc016803102621bec029c84f005e2032027c467005a02dc04480488043119c01081408083057c256402188ce05940088031004216fc027804100aa15fc39789e1020e126402d884f00a62c1202dc49915be2aec0228379161a2a7c218864b0e2a0664043844c8083119c2df89df0d1212640818041154e014e37a805e8083119c51a857f093222ac018884f10aa2b7c57180450fd2099c21784330862067c0cc815f02721dcc04e895d008222b420d83b8809f119c2df8031013e013c02a857f0e5e280c32189e1020e0e5c2ef800b008a1f9c401882b109e0ed44918ab30b422a9c534815103be059a027c4670062292c5c389df0d1228d4500857f008a200c4158b350e3e1d32022c057018d00860088021008a013c2e685e700c9013e2338057006200440b28021008a016c213872f146e15fc0818155009e056c0af854505d226cc217825d00a625f2032c4c7084e03344b9405b88ce015c2138a350b9a15fc0818155009e056c0af854505d226c4217825d12f6014e13585cb17260c82022c1650042000426384270022011402985c9122e010e02382b500fe0f3c1cf83888003010c000405380ae119c018872f115e28dc50186430afe120c582884f15be2aec1ee880d04d6040c4d98033066213b416a819503ba25f2022c4670042059402280b70087012401980430ee1011602b8467002228d42bf85cd14022e1c0988a4b004205940188b05109e21544268adf07ba20345448af704d62f1c4d8804500a6052429c854702062f340c0803305a60064064810b09da0294062405384d6014c0ed809b0569014e233857f115625ec17d88ff00b5011623380c1147a0e3415a806e80430eb40b280110ac2008437a805f008a014c2e680558e5e28da029c057008a1cbc4578a3712be26cc2bf849d016209ac5828591109e10cc218844315be2b8c1ee813b03420de459d80de808b119c02b895d146a26c424e80b10afe29a4135884f02420572010c46700ae04240228a4b146e257c32185cd0afe0afc05882db02ba2c14280826f109e16e4571802104fd) (ReplayFast.packedGroup 6 0x3540008079000e32c4495801f0036154421a8587006600ac04887b9084e00a402088470f0e1d04036854d0012178c45040098052109c2638aed0ae605f40244007806a24dc088802d0026035403c800701a6002400586ef0e8e045402289b71372266c4a38587110609ac56380308013044406a8035000e034c49b801300f200540068747008604544dc899b136a161c2ec8008801b044406a8013005a24dc01a8007002a003c041800d0001003e06980790e8e010c08a899b024e00744b2400d898e109c03f814b0a9605f42bd4007806a020c49b8111005a004c06a800100f200a400386ef004e1d1c0218947136a00344e089b91336161c21a826b0049001e0418001005200d449b8079002a060c031814b0e8e22244e089b9133626d44b28007001d00d63768110806717640234027945e27ec4d589d90072255a00ec26b0f0d00563778110801b213c58e400b95a21542003c5db0bb2259a000c1110dd6002c0458111002601ac0768077011a00ec06a802701ea000403c804d006a03fc00385c90b9e030c21384b900da15342b9857b102a13b410882610d6a108c335800d003a05e4033400780160134045893701e60444009806b022603b403b808d00760354013800100f21bbc37680e1016a10d4003803700c200bc019881d0f720d9c3e3883703320054050819701de00fc09b4035811a225a00ec011003a219443380a7015a1ef441c8281006a2a5201fc0f5097a12e403380c3121602f2019cbd1006500ee0058077030e00ec009800501f2022c06a84f1007e1bb405a8435000e217c008404b80ae043a024c46702c5002602b80088007015c001404780ae0e4a022c4670b49010e23381328083119c098403d88ce043201dc46705f100de02b8c3c8067015c3c0403180ae1e82017c0570f1900ae02b8788804b015c406402380ae208a010c0570c49007e2338a3c8033015c311401180ae1c5a005c467002228ac0058743144d002e23380111456002c3a389be8017004400c8013002e216c0058a230002007c0108023122e02240e9402380ae119c06a8013006227dc010839313aa17a404a402188ce04fa00fc6ed0033119c0a080118022021200ac45d08c613b4052801c8023119c008810d02221bb40118015022200440008017005a0064010884f160a1d0c4fe83ff091a007c4ed402382221bb42338057002a004400b8111005a00642bf80d500621d0c4bb89fd033e10d437789271359008623380150222004400b80d500621bbc01084350e8627f2010c0570e8604aa00ac467022200440008017005a0064018801b002a1bb402b84670afe173406a8a01086a0e4c40689df109e2c14248895d003f1bbc028401588ce00b400d8a4301aa25ec17d80210029006e233802e802b015c233857f101a1bbc4d881c103c500462338017022200b400c857f0b9a00c40098937002a16ec00d86ed00ae15fc2e6802d01aa1bbc00f884f160a11f43a389b90022266c21a80dd084e184c1358c3d008e166a00fc0570afe007c40684350e8e26e200fc26b0e8e266a00dc057002616ec06a874712ca1bbc376899b003e26e200ac467126e04440008017005a006401880230dda119c2bf80d5140210d400a8b0508fa123424889df12ba109c309804700da006c35a854d04c22052011c46701aa0084233805712f627242bf802d0dde03944d84021886a1bb4500401988ce04a42338133066e0064427802101120b544eb85bf12aa128c553402188ce015c0098a350b76216c06a891712e61bb437789f91352007e21a85ca8033119c02b8013145e216c51a80d500622b7c03989730dda1bbc04489f91352275c2df8096802f1bac088401580ae119c0294011839226d2003c46700ae00c4089808d0f1100062338001126e0432000c46701c60004051801f000e017c00880c309020112008c427000e017c00f847d0002004403b893701e6040415b80ff00ce184c010400788ce0044000804d014601dc0138031000e0354009800501da023400a80ff002e023c061401788ce015c03b8013011a001401d80a301aa10bc026857f0112000c3c68864802b004c0468005112d001e233801f0002009c0088031000e03dc08180570146030c24080b5009a01ec23e857f00ee00ac01280ff05aa0c9408287c7002e02945bb81430b0a00543dc8789085e057c054811a802f29bc25880c905320382003c007002e0004008804d004e174407f8427003e11f405187710066042403386f501c20064217815f03ed007602b858514ba1c5a00cc057014601dc2bf8092800f119c02b801d084e00040038011003e11f4013804d0afe028c03b803b0062008c1b3843d088e20343c4882b0f721cd414280f3033e03fc00c807501f5008e233801d084e004400f847d0002009c02680a300ee00c4011802500d203fa019c0410ee1009602b857f033e2fb4609881d087e1e22011c467003a0004008801f08fa009c02680a300ee00c408480670162304c07f810308ce015c213857f00621dc400c86310cd630f4417842f071a057c07d847b0af60e240ab86f501cd00762338001002201340138031003e00742e880ff0b9201dc13580e1084e11f401180218dea010a00ec46700ee09bc13683ad000e01342bf80a301ea00841b881390ee6009401980f1003a040c13580e10662)) (q (ReplayFast.packedGroup 2 0x6000801500bd000600b8007011624dc0888013000a03b4016808d01ea03540008079009a161c01a80b5086a00ac017885f0f7220dc001801105020a0c077807d09da13e427d80a50052030c1cb846108fa12f4025802300ce034426b8019004219dc109805c800f044437580350222020c49b802d0026) (ReplayFast.packedGroup 0 0xc3400089370079))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398580 : (runProg 6 (evenMask 217) (s2398580,get4 s2398580 0) p2398580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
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
  intro h64 h93 h94 h102 h123
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u29 := (R u93 Z1428 93)
  have u30 := (R u94 Z1481 94)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398580 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3716,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1034,Z4130,Z1034,Z1034⟩,(R u7 Z1977 7),Z2683⟩,⟨⟨(R u71 Z313 71),Z3906,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1291 u30 30),Z2225,Z2835⟩,⟨⟨Z563,Z3981,Z563,Z563⟩,(R (R u93 (R Z1480 u89 89) 93) u125 125),Z2348,(R u123 Z3088 123)⟩,⟨⟨Z784,Z4050,Z784,Z784⟩,Z1727,(R u57 Z2493 57),Z3380⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3778,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u70 Z1095 70),Z4146,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z2042,Z2703⟩,⟨⟨(R u65 Z399 65),Z3928,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1376,Z2242,Z2888⟩,⟨⟨(R u93 Z616 93),Z3999,(R u93 Z616 93),(R u93 Z616 93)⟩,(R u94 Z1526 94),Z2382,(R u64 Z3220 64)⟩,⟨⟨Z863,Z4067,Z863,Z863⟩,Z1774,Z2567,Z3454⟩⟩,⟨⟨⟨Z162,Z3835,Z162,Z162⟩,⟨(R u71 Z1150 71),Z4162,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z2124,Z2764⟩,⟨⟨Z468,Z3947,Z468,Z468⟩,Z1392,Z2264,(R u57 Z2923 57)⟩,⟨⟨(R u70 Z674 70),Z4015,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u93 Z1571 93),Z2411,(R u64 Z3274 64)⟩,⟨⟨Z907,Z4096,Z907,Z907⟩,Z1839,(R Z2618 u59 59),Z3569⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3874,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1202,(R (R Z2166 u105 105) u122 122),(R Z2800 u102 102)⟩,⟨⟨Z506,Z3965,Z506,Z506⟩,Z1414,Z2304,(R u57 Z2956 57)⟩,⟨⟨(R u71 Z727 71),Z4032,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u65 Z1673 65),Z2435,Z3323⟩,⟨⟨Z972,Z4112,Z972,Z972⟩,Z1889,Z2659,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1041 93),Z4134,(R u93 Z1041 93),(R u93 Z1041 93)⟩,(R u71 Z1993 71),Z2687⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3913,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1295 u30 30),Z2229,Z2841⟩,⟨⟨Z570,Z3985,Z570,Z570⟩,(R u94 (R u93 Z1511 93) 94),Z2359,(R u57 Z3110 57)⟩,⟨⟨(R u1 Z806 1),Z4054,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1744 u102 102),(R u57 Z2502 57),Z3386⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3784,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u70 Z1102 70),Z4150,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z2059 u102 102),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z425,Z3934,Z425,Z425⟩,Z1380,Z2252,Z2897⟩,⟨⟨Z633,Z4003,Z633,Z633⟩,Z1540,Z2388,(R u123 Z3256 123)⟩,⟨⟨Z878,Z4071,Z878,Z878⟩,Z1797,(R (R Z2588 u113 113) u122 122),Z3501⟩⟩,⟨⟨⟨Z188,Z3841,Z188,Z188⟩,⟨(R u71 Z1156 71),Z4166,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z2135,Z2770⟩,⟨⟨Z474,Z3953,Z474,Z474⟩,Z1402,Z2268,(R u57 Z2927 57)⟩,⟨⟨Z686,Z4020,Z686,Z686⟩,Z1585,Z2415,(R u64 Z3278 64)⟩,⟨⟨Z925,Z4100,Z925,Z925⟩,Z1848,Z2647,Z3575⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3878,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1212,Z2170,(R Z2805 u102 102)⟩,⟨⟨Z522,Z3969,Z522,Z522⟩,Z1418,(R (R Z2327 u105 105) u125 125),(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z735,Z4037,Z735,Z735⟩,Z1695,Z2465,Z3333⟩,⟨⟨Z976,Z4117,Z976,Z976⟩,(R (R Z1900 u69 69) u102 102),Z2663,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3737,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1057,Z4138,Z1057,Z1057⟩,(R u71 Z2000 71),Z2691⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3919,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1334,Z2233,Z2853⟩,⟨⟨Z577,Z3991,Z577,Z577⟩,(R u94 (R u93 Z1516 93) 94),Z2367,(R u57 Z3122 57)⟩,⟨⟨Z845,Z4058,Z845,Z845⟩,Z1749,Z2557,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3791,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1118 7),Z4154,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u57 Z2072 57),Z2753⟩,⟨⟨Z437,Z3938,Z437,Z437⟩,Z1384,Z2256,Z2908⟩,⟨⟨(R u6 Z651 6),Z4007,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u93 Z1561 93),Z2395,(R u64 Z3266 64)⟩,⟨⟨Z886,Z4075,Z886,Z886⟩,Z1820,(R (R Z2592 u113 113) u122 122),Z3515⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3860,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1174,Z2141,Z2783⟩,⟨⟨Z481,Z3957,Z481,Z481⟩,Z1406,Z2273,(R u57 Z2948 57)⟩,⟨⟨(R u7 Z704 7),Z4024,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1630,Z2420,(R u64 Z3282 64)⟩,⟨⟨Z933,Z4104,Z933,Z933⟩,Z1852,Z2651,Z3609⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3885,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1231 57),(R Z2194 u59 59),Z2811⟩,⟨⟨Z527,Z3973,Z527,Z527⟩,Z1422,Z2332,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z761,Z4041,Z761,Z761⟩,Z1701,Z2476,Z3341⟩,⟨⟨Z994,Z4122,Z994,Z994⟩,(R u6 Z1920 6),Z2667,Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3760,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u70 Z1086 70),Z4142,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z2005,Z2696⟩,⟨⟨(R u1 Z373 1),Z3924,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1345 u59 59),Z2237,Z2858⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z3995,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,(R u94 Z1520 94),(R Z2377 u102 102),(R u94 Z3204 94)⟩,⟨⟨Z854,Z4062,Z854,Z854⟩,Z1760,Z2563,Z3436⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3806,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1139 71),Z4158,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u57 Z2080 57),Z2759⟩,⟨⟨Z454,Z3943,Z454,Z454⟩,Z1388,Z2260,(R u57 Z2915 57)⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z4011,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,Z1566,Z2401,(R u64 Z3270 64)⟩,⟨⟨Z896,Z4092,Z896,Z896⟩,Z1825,Z2613,Z3563⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3864,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1194,Z2158,Z2790⟩,⟨⟨Z495,Z3961,Z495,Z495⟩,Z1410,Z2287,(R u57 Z2952 57)⟩,⟨⟨(R u71 Z720 71),Z4028,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u1 Z1649 1),Z2430,Z3318⟩,⟨⟨Z950,Z4108,Z950,Z950⟩,Z1869,Z2655,Z3620⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3900,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1272,(R u123 Z2215 123),Z2823⟩,⟨⟨Z551,Z3977,Z551,Z551⟩,(R u94 (R u93 Z1456 93) 94),Z2337,Z3052⟩,⟨⟨Z772,Z4045,Z772,Z772⟩,Z1710,(R Z2485 u128 128),Z3372⟩,⟨⟨Z1001,Z4126,Z1001,Z1001⟩,(R u7 Z1967 7),Z2679,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3718,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u93 Z1035 93),Z4131,(R u93 Z1035 93),(R u93 Z1035 93)⟩,(R u7 Z1978 7),Z2684⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3908,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1292 u30 30),Z2226,Z2836⟩,⟨⟨Z566,Z3982,Z566,Z566⟩,(R u94 (R u93 Z1508 93) 94),Z2353,Z3098⟩,⟨⟨Z786,Z4051,Z786,Z786⟩,Z1733,(R u57 Z2496 57),Z3382⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3780,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u94 (R u70 Z1097 70) 94),Z4147,(R u94 (R u70 Z1097 70) 94),(R u94 (R u70 Z1097 70) 94)⟩,Z2043,Z2721⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3930,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1377,Z2243,Z2889⟩,⟨⟨Z619,Z4000,Z619,Z619⟩,(R u94 Z1533 94),Z2383,(R Z3237 u59 59)⟩,⟨⟨Z866,Z4068,Z866,Z866⟩,Z1775,Z2579,Z3470⟩⟩,⟨⟨⟨Z163,Z3837,Z163,Z163⟩,⟨(R u71 Z1152 71),Z4163,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z2126,Z2765⟩,⟨⟨Z469,Z3948,Z469,Z469⟩,Z1393,Z2265,(R u57 Z2924 57)⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z4016,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,(R u93 Z1573 93),Z2412,(R u64 Z3275 64)⟩,⟨⟨Z913,Z4097,Z913,Z913⟩,Z1844,(R Z2619 u59 59),Z3570⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3875,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1204,(R (R Z2167 u105 105) u122 122),(R Z2802 u102 102)⟩,⟨⟨Z507,Z3966,Z507,Z507⟩,Z1415,Z2306,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u71 Z729 71),Z4033,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u65 Z1679 65),Z2457,Z3327⟩,⟨⟨Z973,Z4113,Z973,Z973⟩,Z1890,Z2660,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1045 93),Z4135,(R u93 Z1045 93),(R u93 Z1045 93)⟩,(R u71 Z1994 71),Z2688⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3914,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u94 Z1307 94),Z2230,Z2845⟩,⟨⟨Z574,Z3986,Z574,Z574⟩,(R u94 (R u93 Z1512 93) 94),Z2361,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z821 65),Z4055,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1745 u102 102),(R u57 Z2503 57),Z3390⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3786,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u94 (R u70 Z1103 70) 94),Z4151,(R u94 (R u70 Z1103 70) 94),(R u94 (R u70 Z1103 70) 94)⟩,(R Z2060 u102 102),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z431,Z3935,Z431,Z431⟩,Z1381,Z2253,Z2904⟩,⟨⟨(R u6 Z638 6),Z4004,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1541,Z2389,Z3257⟩,⟨⟨Z880,Z4072,Z880,Z880⟩,Z1798,(R (R Z2589 u113 113) u122 122),Z3508⟩⟩,⟨⟨⟨Z189,Z3854,Z189,Z189⟩,⟨Z1158,Z4167,Z1158,Z1158⟩,Z2138,Z2771⟩,⟨⟨Z477,Z3954,Z477,Z477⟩,Z1403,Z2269,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z694 7),Z4021,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1587,Z2416,(R u64 Z3279 64)⟩,⟨⟨Z926,Z4101,Z926,Z926⟩,Z1849,Z2648,Z3577⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3881,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1220 57),Z2179,Z2806⟩,⟨⟨Z524,Z3970,Z524,Z524⟩,Z1419,(R (R Z2328 u105 105) u125 125),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z739,Z4038,Z739,Z739⟩,Z1696,Z2466,Z3335⟩,⟨⟨Z977,Z4119,Z977,Z977⟩,(R (R Z1901 u69 69) u102 102),Z2664,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1063 6),Z4139,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u71 Z2002 71),Z2692⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3920,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1336,Z2234,Z2854⟩,⟨⟨Z578,Z3992,Z578,Z578⟩,(R u94 (R u93 Z1517 93) 94),Z2368,Z3158⟩,⟨⟨Z847,Z4059,Z847,Z847⟩,Z1751,Z2560,Z3432⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3792,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1127 7),Z4155,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u57 Z2074 57),Z2754⟩,⟨⟨Z440,Z3939,Z440,Z440⟩,Z1385,Z2257,(R Z2909 u128 128)⟩,⟨⟨(R Z656 u30 30),Z4008,(R Z656 u30 30),(R Z656 u30 30)⟩,(R u93 Z1562 93),Z2396,(R u64 Z3267 64)⟩,⟨⟨Z889,Z4076,Z889,Z889⟩,Z1822,Z2594,Z3545⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3861,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1186,Z2142,Z2784⟩,⟨⟨Z484,Z3958,Z484,Z484⟩,Z1407,Z2274,(R u57 Z2949 57)⟩,⟨⟨(R u7 Z706 7),Z4025,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1638 u128 128),Z2421,(R u64 Z3283 64)⟩,⟨⟨Z935,Z4105,Z935,Z935⟩,Z1857,Z2652,Z3613⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3897,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1232 57),(R Z2195 u59 59),Z2817⟩,⟨⟨Z529,Z3974,Z529,Z529⟩,Z1423,Z2334,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z763,Z4042,Z763,Z763⟩,Z1704,(R Z2482 u128 128),Z3351⟩,⟨⟨Z998,Z4123,Z998,Z998⟩,(R u6 Z1923 6),Z2674,Z3696⟩⟩⟩,⟨⟨⟨⟨Z35,Z3763,Z35,Z35⟩,⟨(R u70 Z1089 70),Z4143,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z2011,Z2697⟩,⟨⟨(R u1 Z382 1),Z3925,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1346 u59 59),Z2238,Z2859⟩,⟨⟨(R u93 Z609 93),Z3996,(R u93 Z609 93),(R u93 Z609 93)⟩,(R u94 Z1522 94),(R Z2379 u102 102),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z856,Z4064,Z856,Z856⟩,Z1763,Z2564,Z3437⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3823,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1142 71),Z4159,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z2117,Z2760⟩,⟨⟨Z460,Z3944,Z460,Z460⟩,Z1389,Z2261,(R u57 Z2916 57)⟩,⟨⟨(R u70 Z668 70),Z4012,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1567,Z2406,(R u64 Z3271 64)⟩,⟨⟨Z898,Z4093,Z898,Z898⟩,Z1827,(R Z2615 u59 59),Z3564⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3866,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1196,Z2161,Z2792⟩,⟨⟨Z496,Z3962,Z496,Z496⟩,Z1411,Z2297,(R u57 Z2953 57)⟩,⟨⟨(R u71 Z721 71),Z4029,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u1 Z1653 1),Z2432,Z3319⟩,⟨⟨Z951,Z4109,Z951,Z951⟩,(R Z1874 u5 5),Z2656,Z3627⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3901,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1277,(R Z2218 u105 105),Z2824⟩,⟨⟨Z552,Z3978,Z552,Z552⟩,(R u94 (R u93 Z1457 93) 94),Z2339,(R Z3076 u59 59)⟩,⟨⟨Z775,Z4046,Z775,Z775⟩,Z1716,(R Z2486 u128 128),Z3373⟩,⟨⟨Z1002,Z4127,Z1002,Z1002⟩,(R u7 Z1971 7),Z2680,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3719,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1037,Z4132,Z1037,Z1037⟩,(R u71 Z1988 71),Z2685⟩,⟨⟨Z315,Z3909,Z315,Z315⟩,Z1293,Z2227,Z2837⟩,⟨⟨Z567,Z3983,Z567,Z567⟩,(R u94 (R u93 Z1509 93) 94),Z2356,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z792,Z4052,Z792,Z792⟩,(R Z1741 u102 102),(R u57 Z2497 57),Z3384⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3782,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1099 70),Z4148,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z2045,Z2725⟩,⟨⟨Z421,Z3932,Z421,Z421⟩,Z1378,Z2250,Z2891⟩,⟨⟨(R u93 Z622 93),Z4001,(R u93 Z622 93),(R u93 Z622 93)⟩,Z1534,Z2385,(R u123 Z3254 123)⟩,⟨⟨Z875,Z4069,Z875,Z875⟩,Z1778,Z2583,Z3471⟩⟩,⟨⟨⟨Z164,Z3839,Z164,Z164⟩,⟨(R u71 Z1153 71),Z4164,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z2130,Z2766⟩,⟨⟨Z472,Z3949,Z472,Z472⟩,Z1394,Z2266,(R u57 Z2925 57)⟩,⟨⟨(R u70 Z677 70),Z4017,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u93 Z1575 93),Z2413,(R u64 Z3276 64)⟩,⟨⟨Z916,Z4098,Z916,Z916⟩,Z1846,(R Z2620 u59 59),Z3572⟩⟩,⟨⟨⟨(R (R u70 (R Z280 u69 69) 70) u102 102),Z3876,(R (R u70 (R Z280 u69 69) 70) u102 102),(R (R u70 (R Z280 u69 69) 70) u102 102)⟩,Z1207,(R (R Z2168 u105 105) u122 122),(R Z2803 u102 102)⟩,⟨⟨Z510,Z3967,Z510,Z510⟩,Z1416,(R (R Z2323 u105 105) u125 125),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u71 Z730 71),Z4035,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1687 u105 105) u113 113),Z2462,Z3328⟩,⟨⟨Z974,Z4114,Z974,Z974⟩,Z1892,Z2661,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1048 93),Z4136,(R u93 Z1048 93),(R u93 Z1048 93)⟩,(R u71 Z1997 71),Z2689⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3916,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u94 Z1312 94),Z2231,Z2846⟩,⟨⟨Z575,Z3989,Z575,Z575⟩,(R u94 (R u93 Z1513 93) 94),Z2362,(R u57 Z3116 57)⟩,⟨⟨(R u65 Z824 65),Z4056,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1746,Z2541,Z3408⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3787,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1110,Z4152,Z1110,Z1110⟩,(R u57 Z2067 57),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z433,Z3936,Z433,Z433⟩,Z1382,Z2254,(R Z2906 u128 128)⟩,⟨⟨(R u6 Z644 6),Z4005,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1552,Z2393,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z882,Z4073,Z882,Z882⟩,Z1799,(R Z2590 u113 113),Z3509⟩⟩,⟨⟨⟨Z190,Z3858,Z190,Z190⟩,Z1163,Z2139,Z2780⟩,⟨⟨Z478,Z3955,Z478,Z478⟩,Z1404,Z2271,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨(R u7 Z701 7),Z4022,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1595,Z2418,(R u64 Z3280 64)⟩,⟨⟨Z929,Z4102,Z929,Z929⟩,Z1850,Z2649,Z3578⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3883,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1225 57),(R Z2191 u59 59),Z2807⟩,⟨⟨Z525,Z3971,Z525,Z525⟩,Z1420,Z2329,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z751,Z4039,Z751,Z751⟩,Z1698,Z2470,Z3337⟩,⟨⟨Z988,Z4120,Z988,Z988⟩,(R u6 Z1912 6),Z2665,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3749,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1069 6),Z4140,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u71 Z2003 71),Z2693⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3921,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1339,Z2235,Z2855⟩,⟨⟨Z579,Z3993,Z579,Z579⟩,(R u94 Z1518 94),Z2371,(R u64 Z3172 64)⟩,⟨⟨Z849,Z4060,Z849,Z849⟩,Z1752,Z2561,Z3433⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3803,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1129 7),Z4156,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u57 Z2076 57),Z2755⟩,⟨⟨Z448,Z3940,Z448,Z448⟩,Z1386,Z2258,(R Z2910 u128 128)⟩,⟨⟨(R u70 Z661 70),Z4009,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u93 Z1563 93),Z2398,(R u64 Z3268 64)⟩,⟨⟨Z892,Z4090,Z892,Z892⟩,Z1823,Z2601,Z3546⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3862,(R u6 Z260 6),(R u6 Z260 6)⟩,Z1187,Z2143,Z2786⟩,⟨⟨Z490,Z3959,Z490,Z490⟩,Z1408,Z2276,(R u57 Z2950 57)⟩,⟨⟨(R u71 Z714 71),Z4026,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u1 Z1644 1),Z2422,(R u64 Z3284 64)⟩,⟨⟨Z948,Z4106,Z948,Z948⟩,Z1860,Z2653,Z3614⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3898,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1269,(R Z2196 u59 59),Z2818⟩,⟨⟨Z548,Z3975,Z548,Z548⟩,Z1424,Z2335,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z769,Z4043,Z769,Z769⟩,Z1705,Z2483,Z3352⟩,⟨⟨Z999,Z4124,Z999,Z999⟩,(R u6 Z1925 6),Z2675,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3775,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u94 (R u70 Z1091 70) 94),Z4144,(R u94 (R u70 Z1091 70) 94),(R u94 (R u70 Z1091 70) 94)⟩,Z2028,Z2698⟩,⟨⟨Z391,Z3926,Z391,Z391⟩,(R Z1347 u59 59),Z2239,(R u64 Z2867 64)⟩,⟨⟨Z610,Z3997,Z610,Z610⟩,(R u94 Z1523 94),(R Z2380 u102 102),Z3211⟩,⟨⟨Z858,Z4065,Z858,Z858⟩,Z1769,Z2565,Z3439⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨(R u71 Z1144 71),Z4160,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z2119,Z2761⟩,⟨⟨Z463,Z3945,Z463,Z463⟩,Z1390,Z2262,(R u57 Z2917 57)⟩,⟨⟨(R u70 Z670 70),Z4013,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1569,Z2409,(R u64 Z3272 64)⟩,⟨⟨Z902,Z4094,Z902,Z902⟩,Z1835,(R Z2616 u59 59),Z3566⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3868,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1198,(R (R Z2164 u105 105) u122 122),Z2794⟩,⟨⟨Z503,Z3963,Z503,Z503⟩,Z1412,Z2299,(R u57 Z2954 57)⟩,⟨⟨(R u71 Z723 71),Z4030,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1661,Z2433,Z3320⟩,⟨⟨Z954,Z4110,Z954,Z954⟩,(R Z1875 u5 5),Z2657,Z3629⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3902,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1283,Z2223,Z2833⟩,⟨⟨Z553,Z3979,Z553,Z553⟩,(R u94 (R u93 Z1462 93) 94),Z2341,(R u123 Z3086 123)⟩,⟨⟨Z778,Z4047,Z778,Z778⟩,Z1721,(R Z2487 u128 128),Z3375⟩,⟨⟨Z1003,Z4128,Z1003,Z1003⟩,(R u7 Z1973 7),Z2681,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3721,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1039 93),Z4133,(R u93 Z1039 93),(R u93 Z1039 93)⟩,(R u71 Z1991 71),Z2686⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3910,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1294 u30 30),Z2228,Z2840⟩,⟨⟨Z569,Z3984,Z569,Z569⟩,(R u94 (R u93 Z1510 93) 94),Z2358,(R u57 Z3106 57)⟩,⟨⟨(R u1 Z795 1),Z4053,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1742 u102 102),(R u57 Z2499 57),Z3385⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3783,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u94 (R u70 Z1100 70) 94),Z4149,(R u94 (R u70 Z1100 70) 94),(R u94 (R u70 Z1100 70) 94)⟩,Z2054,Z2736⟩,⟨⟨Z424,Z3933,Z424,Z424⟩,Z1379,Z2251,Z2895⟩,⟨⟨(R u93 Z625 93),Z4002,(R u93 Z625 93),(R u93 Z625 93)⟩,Z1539,Z2387,(R u123 Z3255 123)⟩,⟨⟨Z876,Z4070,Z876,Z876⟩,Z1795,Z2586,Z3491⟩⟩,⟨⟨⟨Z187,Z3840,Z187,Z187⟩,⟨(R u71 Z1155 71),Z4165,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z2132,Z2768⟩,⟨⟨Z473,Z3950,Z473,Z473⟩,Z1395,Z2267,(R u57 Z2926 57)⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z4019,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,(R u93 Z1576 93),Z2414,(R u64 Z3277 64)⟩,⟨⟨Z919,Z4099,Z919,Z919⟩,Z1847,Z2639,Z3574⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3877,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1210,(R Z2169 u122 122),(R Z2804 u102 102)⟩,⟨⟨Z521,Z3968,Z521,Z521⟩,Z1417,(R (R Z2325 u105 105) u125 125),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u71 Z732 71),Z4036,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1693,Z2463,Z3331⟩,⟨⟨Z975,Z4116,Z975,Z975⟩,Z1895,Z2662,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1053 u69 69),Z4137,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u71 Z1999 71),Z2690⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3918,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1319 u89 89) u122 122),Z2232,Z2847⟩,⟨⟨Z576,Z3990,Z576,Z576⟩,(R u94 (R u93 Z1514 93) 94),Z2365,(R u57 Z3117 57)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4057,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1748,Z2554,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3789,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1116 7),Z4153,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u57 Z2070 57),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z434,Z3937,Z434,Z434⟩,Z1383,Z2255,(R Z2907 u128 128)⟩,⟨⟨(R u6 Z648 6),Z4006,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1558 u29 29),Z2394,(R u64 Z3265 64)⟩,⟨⟨Z884,Z4074,Z884,Z884⟩,Z1803,(R (R Z2591 u113 113) u122 122),Z3512⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3859,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1168,Z2140,Z2781⟩,⟨⟨Z480,Z3956,Z480,Z480⟩,Z1405,Z2272,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z703 7),Z4023,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1608 u30 30),Z2419,(R u64 Z3281 64)⟩,⟨⟨Z931,Z4103,Z931,Z931⟩,Z1851,Z2650,Z3579⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3884,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1226 57),(R Z2193 u59 59),Z2808⟩,⟨⟨Z526,Z3972,Z526,Z526⟩,Z1421,Z2330,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z758,Z4040,Z758,Z758⟩,Z1699,Z2472,Z3339⟩,⟨⟨Z992,Z4121,Z992,Z992⟩,(R u6 Z1918 6),Z2666,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3754,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u6 Z1076 6),Z4141,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u71 Z2004 71),Z2695⟩,⟨⟨(R u1 Z370 1),Z3922,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1344 u59 59),Z2236,Z2857⟩,⟨⟨Z580,Z3994,Z580,Z580⟩,(R u94 Z1519 94),Z2374,(R Z3183 u30 30)⟩,⟨⟨Z850,Z4061,Z850,Z850⟩,Z1754,Z2562,Z3434⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3805,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1130 7),Z4157,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u57 Z2078 57),Z2758⟩,⟨⟨Z451,Z3942,Z451,Z451⟩,Z1387,Z2259,(R Z2911 u128 128)⟩,⟨⟨(R u70 Z664 70),Z4010,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u93 Z1564 93),Z2399,(R u64 Z3269 64)⟩,⟨⟨Z894,Z4091,Z894,Z894⟩,Z1824,Z2604,Z3547⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3863,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1193,Z2156,Z2788⟩,⟨⟨Z493,Z3960,Z493,Z493⟩,Z1409,Z2278,(R u57 Z2951 57)⟩,⟨⟨(R u71 Z717 71),Z4027,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u1 Z1647 1),Z2424,Z3317⟩,⟨⟨Z949,Z4107,Z949,Z949⟩,Z1866,Z2654,Z3619⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3899,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1271,(R u123 Z2202 123),Z2819⟩,⟨⟨Z550,Z3976,Z550,Z550⟩,Z1426,Z2336,(R u123 Z3050 123)⟩,⟨⟨Z771,Z4044,Z771,Z771⟩,Z1707,(R Z2484 u128 128),Z3353⟩,⟨⟨Z1000,Z4125,Z1000,Z1000⟩,Z1958,Z2678,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3776,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u70 Z1093 70),Z4145,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z2035,Z2700⟩,⟨⟨(R u65 Z396 65),Z3927,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1375,Z2240,(R u64 Z2868 64)⟩,⟨⟨(R u93 Z612 93),Z3998,(R u93 Z612 93),(R u93 Z612 93)⟩,(R u94 Z1525 94),(R Z2381 u102 102),(R u64 Z3219 64)⟩,⟨⟨Z860,Z4066,Z860,Z860⟩,Z1773,Z2566,Z3446⟩⟩,⟨⟨⟨Z161,Z3833,Z161,Z161⟩,⟨(R u71 Z1146 71),Z4161,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z2121,Z2762⟩,⟨⟨Z466,Z3946,Z466,Z466⟩,Z1391,Z2263,(R u57 Z2918 57)⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z4014,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,Z1570,Z2410,(R u64 Z3273 64)⟩,⟨⟨Z905,Z4095,Z905,Z905⟩,Z1837,Z2617,Z3568⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3873,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1200,(R Z2165 u105 105),Z2797⟩,⟨⟨Z504,Z3964,Z504,Z504⟩,Z1413,Z2301,(R u57 Z2955 57)⟩,⟨⟨(R u71 Z726 71),Z4031,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u65 Z1670 65),Z2434,Z3321⟩,⟨⟨Z959,Z4111,Z959,Z959⟩,(R Z1876 u5 5),Z2658,Z3632⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3904,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1290 u30 30),Z2224,Z2834⟩,⟨⟨Z560,Z3980,Z560,Z560⟩,(R u93 Z1468 93),Z2346,(R u123 Z3087 123)⟩,⟨⟨Z781,Z4048,Z781,Z781⟩,Z1722,(R u57 Z2490 57),Z3376⟩,⟨⟨(R u93 Z1032 93),Z4129,(R u93 Z1032 93),(R u93 Z1032 93)⟩,(R u7 Z1974 7),Z2682,Z3715⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398580 ok2398580)
