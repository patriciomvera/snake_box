import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2223214 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 833265998702641304) (lf 130307766132933) (lf 3441003)) (node (lf 117108525703317) (lf 125907571876035) (lf 68727060930661) (lf 12215001142)) (node (lf 11476967587) (lf 123709085556937) (lf 8389615723) (lf 119859250413626)) (node (lf 15906218149) (lf 122610379350219) (lf 3522841) (lf 128658296356966))) (node (node (lf 1220741) (lf 35738221977645) (lf 128108608413863) (lf 3416479)) (node (lf 84628054252200188107210760) (lf 8486466154191170060422) (lf 62129856929895) (lf 117657945423896)) (node (lf 8412490009117514285188) (lf 102762974708232082422267924) (lf 14093884496544365527102) (lf 16643981376)) (node (lf 3691421747) (lf 139103053766869) (lf 3522869) (lf 3691421747))) (node (node (lf 7379382255801213173892) (lf 35738356211743) (lf 66527500738601) (lf 1089648)) (node (lf 981871590655615122) (lf 58829979607107) (lf 958515) (lf 126455112319016)) (node (lf 22542605918217) (lf 1777753) (lf 8389599329) (lf 126458065109076)) (node (lf 101167217803412) (lf 52232909938767) (lf 3457353) (lf 101167217803412))) (node (node (lf 270353) (lf 35738356162593) (lf 61030211084363) (lf 15033491552)) (node (lf 10805829787) (lf 14027432133) (lf 2089209) (lf 139650057355316)) (node (lf 129204361732267) (lf 119311441764505) (lf 3416479) (lf 126458467762266)) (node (lf 31339772715033) (lf 1013431976714764496) (lf 3490139) (lf 31339772715033)))) (node (node (node (lf 1204359) (lf 94905178124558541550665754) (lf 129757943210148) (lf 3391859)) (node (lf 7822122132367603810436) (lf 117111747322053) (lf 130307900350669) (lf 917521)) (node (lf 55528357437477) (lf 5704933443) (lf 8523833403) (lf 12483166266)) (node (lf 7449600047) (lf 122060556427418) (lf 3227941) (lf 139653412798566))) (node (node (lf 188423) (lf 139100906021045) (lf 57731273498697) (lf 11275378728)) (node (lf 7969822190145161560200) (lf 99135754527527676485877828) (lf 69826438324327) (lf 10201464856)) (node (lf 56627600613411) (lf 118761551593620) (lf 140203706269886) (lf 117661166649416)) (node (lf 3691405347) (lf 139103322218709) (lf 3473719) (lf 3691405347))) (node (node (lf 1679517) (lf 69823216705591) (lf 136904835916005) (lf 17046683653)) (node (lf 10805813403) (lf 129207314800843) (lf 811059) (lf 139649252048936)) (node (lf 89464347826477860678582280) (lf 48934106603545) (lf 8389402689) (lf 138552693194836)) (node (lf 11437260579666835947558) (lf 123710025195727) (lf 3391829) (lf 11437260579666835947558))) (node (node (lf 1712273) (lf 13356277955) (lf 131407411765419) (lf 15436144742)) (node (lf 10671579287) (lf 15906611405) (lf 2089191) (lf 116560447045686)) (node (lf 129204361715875) (lf 123709622493337) (lf 3383707) (lf 138553095848026)) (node (lf 35737953542169) (lf 1013431976446263456) (lf 3375461) (lf 35737953542169)))) (node (node (node (lf 1597587) (lf 105015911211163) (lf 61029942616103) (lf 3539315)) (node (lf 47832447000599) (lf 7822338331541218279556) (lf 139104127590605) (lf 17046683665)) (node (lf 88255274378863047984037892) (lf 5839151123) (lf 2072701) (lf 14227767360)) (node (lf 16040452267) (lf 1810525) (lf 3162411) (lf 139653681234026))) (node (node (lf 1237127) (lf 139100905971869) (lf 62129454243881) (lf 1089600)) (node (lf 50031738707987) (lf 128107668906181) (lf 140203773485231) (lf 98967321215016)) (node (lf 56628540203047) (lf 52232775721031) (lf 8523849793) (lf 13422690376)) (node (lf 93089501971846011145191444) (lf 139103053717709) (lf 3391803) (lf 93089501971846011145191444))) (node (node (lf 1302663) (lf 140200551866527) (lf 136904835899593) (lf 12214919222)) (node (lf 10805813397) (lf 1679437) (lf 8121131093) (lf 116560312827956)) (node (lf 128104984289417) (lf 66526426882121) (lf 7584096321) (lf 125358687682646)) (node (lf 1515577) (lf 140202833862815) (lf 3359063) (lf 1515577))) (node (node (lf 46732801122323) (lf 55530236715075) (lf 130857655943338) (lf 1106032)) (node (lf 14966579351) (lf 14966972619) (lf 1761463) (lf 126456051843126)) (node (lf 1417261) (lf 136904298930377) (lf 3195149) (lf 138553498501216)) (node (lf 66524816023593) (lf 6778806339) (lf 3539301) (lf 66524816023593)))) (node (node (node (lf 172037) (lf 104466155389082) (lf 13208364209916567142438) (lf 3449251)) (node (lf 7896026205551422750854) (lf 1630279) (lf 1067481769849749676) (lf 100065759117336)) (node (lf 99517413531813) (lf 51133264076869) (lf 139104060407996) (lf 15301640256)) (node (lf 1450033) (lf 105181121531399715726917660) (lf 3391797) (lf 138555109113976))) (node (node (lf 40134926082057) (lf 35738356244535) (lf 66528037642341) (lf 15301910628)) (node (lf 120407194820755) (lf 8560262142083443769480) (lf 62129856946257) (lf 116559507521576)) (node (lf 8486322021408760414342) (lf 12617969311018801217558) (lf 8523751521) (lf 117661971955796)) (node (lf 93091568025198314593222676) (lf 1826911) (lf 3522881) (lf 93091568025198314593222676))) (node (node (lf 1695903) (lf 1144019321196232862) (lf 1117020816129425608) (lf 14227767303)) (node (lf 14832345237) (lf 6241787981) (lf 8389566517) (lf 126455917625396)) (node (lf 58827831877675) (lf 66526426865737) (lf 3219847) (lf 138552827412566)) (node (lf 66524279136309) (lf 9371954918370892693662) (lf 3490135) (lf 66524279136309))) (node (node (lf 117108257235091) (lf 55531042054213) (lf 62129722712141) (lf 16912539772)) (node (lf 87046200935750735069642768) (lf 8781650092566125297862) (lf 16712016057) (lf 138550679928886)) (node (lf 11611234469) (lf 1794139) (lf 3211535) (lf 15301738596)) (node (lf 101716973658265) (lf 1876069) (lf 3506535) (lf 101716973658265))))) (node (node (node (node (lf 1204357) (lf 1531963) (lf 128108474179749) (lf 3457387)) (node (lf 117110136316053) (lf 117111747289283) (lf 62129722662989) (lf 524305)) (node (lf 93469629776035) (lf 941365585509941392) (lf 8389615707) (lf 125356808634426)) (node (lf 15906349229) (lf 122610245001371) (lf 3408159) (lf 15435956326))) (node (node (lf 1351813) (lf 35738221977629) (lf 1908841) (lf 3383707)) (node (lf 101715631349897) (lf 8486466157489772093574) (lf 69826572574827) (lf 123155503644696)) (node (lf 8412526040113757855876) (lf 121510330671253) (lf 17114718399) (lf 16912449600)) (node (lf 3959857203) (lf 139103053766861) (lf 3359031) (lf 3959857203))) (node (node (lf 7379454313395251101828) (lf 69823350956087) (lf 66528037642313) (lf 16643981317)) (node (lf 1286173) (lf 12175328513094859710530) (lf 1007699) (lf 11275206696)) (node (lf 57727112241161) (lf 53332287348821) (lf 8389599297) (lf 128657088397396)) (node (lf 103366241058964) (lf 69825364451415) (lf 3490121) (lf 103366241058964))) (node (node (lf 1187977) (lf 96716463925156082222497824) (lf 109412288176133265261609034) (lf 15301640199)) (node (lf 10805829783) (lf 15906513101) (lf 2040039) (lf 102266795671606)) (node (lf 129204227498147) (lf 136904298930391) (lf 3482023) (lf 128657491050586)) (node (lf 66524279136297) (lf 8302034753247350751392) (lf 3342685) (lf 66524279136297)))) (node (node (node (lf 1335431) (lf 105016045559979) (lf 127558718357668) (lf 3424627)) (node (lf 7822230220957683957892) (lf 125907840344261) (lf 130307900350637) (lf 1187952)) (node (lf 55528894308389) (lf 5704933395) (lf 8255266907) (lf 136351925076026)) (node (lf 11879702695) (lf 999920078253801626) (lf 3211559) (lf 15704391786))) (node (node (lf 319495) (lf 139100906021037) (lf 57731273498665) (lf 12080685108)) (node (lf 1269787) (lf 99135754527527676485877768) (lf 61030076833871) (lf 136349643374616)) (node (lf 30239724216359) (lf 120960574849172) (lf 8523849849) (lf 119860189937736)) (node (lf 3691405331) (lf 123709890928797) (lf 3506487) (lf 3691405331))) (node (node (lf 1679533) (lf 105015911309487) (lf 128108608659657) (lf 17046741118)) (node (lf 10537361557) (lf 129207314768067) (lf 13651140117477859147826) (lf 100067638165556)) (node (lf 89464347826477860678565896) (lf 53332287348809) (lf 8121098337) (lf 139652204838996)) (node (lf 11437260579666835947542) (lf 140202833862875) (lf 3473749) (lf 11437260579666835947542))) (node (node (lf 10403094675) (lf 13624713411) (lf 130857723322570) (lf 15704342535)) (node (lf 12819095707) (lf 7449731147) (lf 2089175) (lf 117659958689846)) (node (lf 129205167022243) (lf 136903762026697) (lf 3178761) (lf 139652607492186)) (node (lf 66524816023605) (lf 1013430876934635680) (lf 3391845) (lf 66524816023605)))) (node (node (node (lf 1597603) (lf 104466222637226) (lf 13208364209916567371846) (lf 3252619)) (node (lf 47830836371475) (lf 8412634141899923931268) (lf 139104127590573) (lf 17046839422)) (node (lf 99517145063587) (lf 6107586627) (lf 16980476124) (lf 14362001472)) (node (lf 12819226791) (lf 51133398294605) (lf 3309867) (lf 16643981424))) (node (node (lf 1368199) (lf 851282596235411612) (lf 66527500755017) (lf 14630469637)) (node (lf 120407194837147) (lf 8560262142083443769540) (lf 1144045712696983758) (lf 100066832859176)) (node (lf 88859811084653856798556166) (lf 52232775720983) (lf 8523817073) (lf 136352864600136)) (node (lf 93091568025198314593337380) (lf 139103053717661) (lf 3440955) (lf 93091568025198314593337380))) (node (node (lf 1433735) (lf 860289795624386718) (lf 136904835899561) (lf 524295)) (node (lf 12684894365) (lf 5167996997) (lf 8121131061) (lf 117659824472116)) (node (lf 8560081976655523119240) (lf 48934106505241) (lf 3162371) (lf 126458199326806)) (node (lf 35737953558581) (lf 122610245099679) (lf 3408215) (lf 35737953558581))) (node (node (lf 46732801155093) (lf 55531042021443) (lf 1941613) (lf 16643981319)) (node (lf 14966841503) (lf 16040714443) (lf 2039929) (lf 128655075131446)) (node (lf 3020251173) (lf 123709622395033) (lf 3244301) (lf 139653010145376)) (node (lf 66524816023577) (lf 7181492323) (lf 3359079) (lf 66524816023577)))) (node (node (node (lf 303109) (lf 1548349) (lf 13208364209366475784230) (lf 3473785)) (node (lf 1253401) (lf 47833655337027) (lf 1135037413930401964) (lf 10201071640)) (node (lf 125906229469349) (lf 51133264076821) (lf 139104060407996) (lf 15435874368)) (node (lf 35737416605737) (lf 123709890978005) (lf 3424565) (lf 139654620758136))) (node (node (lf 79791760533807327459983364) (lf 35738356244511) (lf 62129454227529) (lf 15435874309)) (node (lf 120409073901723) (lf 8560262142083443753096) (lf 1007733) (lf 117659019165736)) (node (lf 8486322024707362447494) (lf 12617996333166656798742) (lf 8523751489) (lf 119860995244116)) (node (lf 103915996881045) (lf 53332690034775) (lf 3547567) (lf 103915996881045))) (node (node (lf 1695919) (lf 1144019320927797406) (lf 1049465172316979368) (lf 14362001415)) (node (lf 14832607389) (lf 13758980293) (lf 7852564565) (lf 12080513076)) (node (lf 58827831894059) (lf 66526963769369) (lf 3227907) (lf 139652339056726)) (node (lf 35737953558569) (lf 9371950412022486253726) (lf 3539287) (lf 35737953558569))) (node (node (lf 117108525670547) (lf 55531042086981) (lf 62129722712109) (lf 17046683655)) (node (lf 123705863938201) (lf 1712209) (lf 16711884985) (lf 139650191573046)) (node (lf 12684992683) (lf 52232909840411) (lf 3244303) (lf 136354743648356)) (node (lf 136901614280873) (lf 107598678076773038304280644) (lf 3539303) (lf 136901614280873))))) (node (node (node (node (lf 1335429) (lf 94902964506261946789871642) (lf 130307497435301) (lf 3482023)) (node (lf 117110136348821) (lf 125907840311491) (lf 62129722662957) (lf 1187904)) (node (lf 1351717) (lf 5839167571) (lf 8523833451) (lf 126456320278586)) (node (lf 8707709976289488486564) (lf 122060556427466) (lf 3178785) (lf 136354877866086))) (node (node (lf 1613957) (lf 68723839311925) (lf 62129454243941) (lf 3408255)) (node (lf 7969714099905612644488) (lf 8486466157489704943750) (lf 69826572574823) (lf 125354526933016)) (node (lf 1368103) (lf 120960776315076) (lf 17114587327) (lf 17046683712)) (node (lf 3557187603) (lf 139103053766813) (lf 3408183) (lf 3557187603))) (node (node (lf 9887797121271134814212) (lf 34638576148527) (lf 66528037642281) (lf 16644087928)) (node (lf 2214830107) (lf 120410416455883) (lf 1007667) (lf 136350717116456)) (node (lf 89464347826477860678582308) (lf 48934106603593) (lf 8389533793) (lf 14227996756)) (node (lf 846777897163456660) (lf 52232909938719) (lf 3244363) (lf 846777897163456660))) (node (node (lf 1319057) (lf 4765294659) (lf 109412288176133265261609002) (lf 15301927012)) (node (lf 12819112095) (lf 14832738501) (lf 2040023) (lf 12214337590)) (node (lf 129205167038635) (lf 123709622493385) (lf 3514795) (lf 14630649946)) (node (lf 66524279136281) (lf 1013431976714764448) (lf 3318163) (lf 66524279136281)))) (node (node (node (lf 1597575) (lf 105016045559963) (lf 129757741613220) (lf 3473779)) (node (lf 1237015) (lf 125908377215173) (lf 139104127639757) (lf 16643981329)) (node (lf 55528894341157) (lf 6107619411) (lf 8255266875) (lf 139650460008506)) (node (lf 12819243183) (lf 120960977551514) (lf 3457321) (lf 136355146301546))) (node (node (lf 581639) (lf 139100906021021) (lf 66528037642343) (lf 12214902838)) (node (lf 50031738724379) (lf 128106595147973) (lf 61030076833839) (lf 138548666662936)) (node (lf 56628540153895) (lf 990910679573102740) (lf 8523849841) (lf 125357748158536)) (node (lf 3959840787) (lf 139103322218701) (lf 3522871) (lf 3959840787))) (node (node (lf 918828892453732484) (lf 140200551866551) (lf 136904835915977) (lf 11275395112)) (node (lf 12684861595) (lf 981897982156300482) (lf 8389599349) (lf 102266661453876)) (node (lf 128104984289447) (lf 66526963769431) (lf 8121098305) (lf 119861129461846)) (node (lf 11437233557518980268054) (lf 123710025195679) (lf 3490133) (lf 11437233557518980268054))) (node (node (lf 10403111059) (lf 111063963566275) (lf 130857723322538) (lf 15704580202)) (node (lf 14966579355) (lf 14027448523) (lf 2089143) (lf 119858981978166)) (node (lf 837765199746654370) (lf 119311307448473) (lf 3227913) (lf 15033303136)) (node (lf 66524279119913) (lf 6913040483) (lf 3457381) (lf 66524279119913)))) (node (node (node (lf 873787397950718084) (lf 104466222637210) (lf 13208364209916567371814) (lf 3375481)) (node (lf 47832446984211) (lf 8412670170696942895236) (lf 1135037413930598604) (lf 92369177608216)) (node (lf 125905692565667) (lf 1744981) (lf 16980476092) (lf 14630469696)) (node (lf 16040583343) (lf 68725718605909) (lf 3457325) (lf 16912449648))) (node (node (lf 1630343) (lf 1135011022027194524) (lf 66527500754985) (lf 15033475168)) (node (lf 120407060603027) (lf 7969930299079227113608) (lf 1144045712696983726) (lf 11274813480)) (node (lf 100616656707747) (lf 12617996333166656897094) (lf 8523817057) (lf 138551887888456)) (node (lf 93091568025198314593337364) (lf 8265136760400524181660) (lf 3350935) (lf 93091568025198314593337364))) (node (node (lf 1695879) (lf 1144019321196298414) (lf 128108474212521) (lf 1105984)) (node (lf 14832378013) (lf 6241755211) (lf 8389566565) (lf 119858847760436)) (node (lf 8560118005452542083208) (lf 66526426882073) (lf 3187075) (lf 14362214486)) (node (lf 31339772813353) (lf 140202699612367) (lf 3424599) (lf 31339772813353))) (node (node (lf 46732801187861) (lf 46734412161093) (lf 62129722712165) (lf 16644104312)) (node (lf 1318945) (lf 14966972615) (lf 13872496542763149099064) (lf 12214730806)) (node (lf 7315234853) (lf 136904298930329) (lf 3326221) (lf 126459138850916)) (node (lf 136901614297257) (lf 6913024067) (lf 3408231) (lf 136901614297257)))) (node (node (node (lf 565253) (lf 35738222026805) (lf 16040927463) (lf 3187075)) (node (lf 84628054252200188107210772) (lf 56630687899719) (lf 1135037413527748780) (lf 109961363914776)) (node (lf 125906229502117) (lf 102762974726248130400632900) (lf 2089087) (lf 15704342592)) (node (lf 62126769446953) (lf 139103322218715) (lf 3473717) (lf 139654889193596))) (node (node (lf 110512261243017) (lf 69823350956091) (lf 62129454227497) (lf 15436128358)) (node (lf 120409073868947) (lf 58829979623499) (lf 958563) (lf 119858042454056)) (node (lf 8486322024707295297670) (lf 12617996332616565440534) (lf 8523620417) (lf 123159530176596)) (node (lf 103366442524836) (lf 69825498701915) (lf 3342661) (lf 103366442524836))) (node (node (lf 927837191354318982) (lf 9371806279240076607646) (lf 1117020816129196200) (lf 14630469639)) (node (lf 2214846487) (lf 14832738507) (lf 7852564533) (lf 136351522422836)) (node (lf 58827831861283) (lf 66526426767385) (lf 3293443) (lf 123159932829786)) (node (lf 35737953558553) (lf 1843297) (lf 3391835) (lf 35737953558553))) (node (node (lf 117110136283283) (lf 97926681079912863791333380) (lf 68726792478821) (lf 17046757502)) (node (lf 725166411895472272) (lf 62128917192777) (lf 136904768684216) (lf 12482773050)) (node (lf 15906218155) (lf 104576584825608357357961290) (lf 3408153) (lf 138553766936676)) (node (lf 136901614280857) (lf 107598678076773038304280612) (lf 3359083) (lf 136901614280857))))) (node (node (node (node (lf 1597573) (lf 94905178124558541550665770) (lf 129757943210180) (lf 3359091)) (node (lf 6641530511650192507012) (lf 125908377182403) (lf 139104127639781) (lf 15033573472)) (node (lf 55528894275619) (lf 6107603027) (lf 8523833435) (lf 128655343566906)) (node (lf 7449468967) (lf 999920078253801626) (lf 3178789) (lf 138553901154406))) (node (node (lf 73735) (lf 103916399665325) (lf 66527500755045) (lf 3441023)) (node (lf 7969822186296669536392) (lf 1646665) (lf 62129856897071) (lf 126454038577176)) (node (lf 30239321546787) (lf 120960776315028) (lf 140203773386943) (lf 116561655005256)) (node (lf 3959873587) (lf 123709890928845) (lf 3424567) (lf 3959873587))) (node (node (lf 1417373) (lf 34638576148511) (lf 62129453998121) (lf 16912523388)) (node (lf 6241361941) (lf 129207314784459) (lf 811091) (lf 138549740404776)) (node (lf 89464347826474012186542088) (lf 66526426882133) (lf 8389533761) (lf 136353669906516)) (node (lf 1499191) (lf 123710025195735) (lf 3375445) (lf 1499191))) (node (node (lf 1450129) (lf 5033730115) (lf 109412288167125515646877738) (lf 15435874311)) (node (lf 14966595743) (lf 15906480325) (lf 2039991) (lf 109963377180726)) (node (lf 102816082649251) (lf 136904298930389) (lf 3547567) (lf 136354072559706)) (node (lf 35737953542185) (lf 1013431976714698912) (lf 3514795) (lf 35737953542185)))) (node (node (node (lf 1335443) (lf 103916399583387) (lf 1892455) (lf 3506547)) (node (lf 47830836387863) (lf 125908377247941) (lf 139104127639725) (lf 16644186232)) (node (lf 88253503491431971867082756) (lf 5839151171) (lf 8255135803) (lf 13422362688)) (node (lf 12819226795) (lf 122060489179290) (lf 3522857) (lf 138554169589866))) (node (node (lf 1122439) (lf 139100905971885) (lf 62129454243913) (lf 524293)) (node (lf 50031738740763) (lf 128107132035269) (lf 140203773485263) (lf 139648178307096)) (node (lf 56628540137507) (lf 1761367) (lf 8523849825) (lf 126457259802696)) (node (lf 1482805) (lf 139103322218653) (lf 3359035) (lf 1482805))) (node (node (lf 9961593105864873607174) (lf 140200551866543) (lf 128108608430249) (lf 12080701492)) (node (lf 14832345243) (lf 1053955576194228418) (lf 8121131109) (lf 12080119860)) (node (lf 128104447402121) (lf 53332287348761) (lf 8120967233) (lf 123159664394326)) (node (lf 11437260579666835849238) (lf 140202833862863) (lf 3539285) (lf 11437260579666835849238))) (node (node (lf 1220629) (lf 1613893) (lf 129758144315562) (lf 917511)) (node (lf 12819095703) (lf 14966989007) (lf 1892567) (lf 125356540198966)) (node (lf 1053937981860438178) (lf 136903762026649) (lf 3178765) (lf 136354475212896)) (node (lf 35737953443865) (lf 7181475939) (lf 3506533) (lf 35737953443865)))) (node (node (node (lf 73733) (lf 103366643761306) (lf 13208337187768711561254) (lf 3408249)) (node (lf 47832447049751) (lf 8412670172895966150788) (lf 1135037413930598572) (lf 98966247473176)) (node (lf 125906229436579) (lf 46734814781461) (lf 16980345020) (lf 15033172032)) (node (lf 8781505959783715651750) (lf 51133398294557) (lf 3375413) (lf 17046683760))) (node (node (lf 1122313) (lf 1564735) (lf 57731273269289) (lf 15301640197)) (node (lf 120409073885339) (lf 8560262138234951729288) (lf 1144045712428351662) (lf 109962437656616)) (node (lf 127005875298467) (lf 12617996333166656897046) (lf 8523817025) (lf 139651399532616)) (node (lf 93091568007182266614972436) (lf 9298154428528259072156) (lf 3408193) (lf 93091568007182266614972436))) (node (node (lf 1433759) (lf 1144019321196298398) (lf 136904835670185) (lf 13422362631)) (node (lf 12684861589) (lf 5436448837) (lf 8389566549) (lf 125356405981236)) (node (lf 8560118009301034107016) (lf 66526963769429) (lf 3195139) (lf 136353804124246)) (node (lf 31339772813337) (lf 140202699612319) (lf 3473751) (lf 31339772813337))) (node (node (lf 99516071190675) (lf 55530505183301) (lf 68727060930667) (lf 16912449543)) (node (lf 35736342749209) (lf 16040845519) (lf 16712016089) (lf 136351656640566)) (node (lf 90673421238059478307651620) (lf 136903761928345) (lf 3162383) (lf 128658162139236)) (node (lf 136901614297241) (lf 6913024035) (lf 3457383) (lf 136901614297241)))) (node (node (node (lf 1122437) (lf 35738222026797) (lf 131407277777063) (lf 3219847)) (node (lf 84628054252196339615170568) (lf 56630687948871) (lf 1957999) (lf 116558433779736)) (node (lf 6641602578041397330052) (lf 102762974726248130400632852) (lf 8523735103) (lf 917568)) (node (lf 97318323159184) (lf 123709890977949) (lf 3506485) (lf 97318323159184))) (node (node (lf 6198790635083801870468) (lf 35738356211759) (lf 66527500738633) (lf 15704563818)) (node (lf 837756402579759250) (lf 58829979639883) (lf 958547) (lf 125355600674856)) (node (lf 1384489) (lf 999917878962077846) (lf 8389599345) (lf 125358553464916)) (node (lf 103366442524820) (lf 69825498701911) (lf 3375433) (lf 103366442524820))) (node (node (lf 139273) (lf 35738356260897) (lf 1925227) (lf 15033171975)) (node (lf 86441664369572614550798358) (lf 15906480331) (lf 7852433461) (lf 138550545711156)) (node (lf 10994736874783114616866) (lf 123709622509781) (lf 3326211) (lf 125358956118106)) (node (lf 66524816023607) (lf 53332690051153) (lf 3440987) (lf 66524816023607))) (node (node (lf 99516339658901) (lf 117111478853827) (lf 59930565189677) (lf 12080783412)) (node (lf 2885984291) (lf 123709085573321) (lf 8523849851) (lf 117660227125306)) (node (lf 12684992677) (lf 104576584825608357357961242) (lf 3490073) (lf 139653278580836)) (node (lf 136901614182553) (lf 107598678058756990325784612) (lf 3391851) (lf 136901614182553))))))
set_option maxRecDepth 524288 in
private def p2223214 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x182c24e46098202182203ec07d038206fc0bf81208c1b068c0f3810b0365182e235817d08e118260bc811e854b136c15242a388560a8a14ac4db052909f61a2827c802b190400a46078c621832302c62d0c15179e32386088bcb18d430345e18c8a18122eec64b0bcd176631f85e48b6b18ac2f0405f8c7a177202ec6390bb100be31485b4803f007c0174043803e010a01fc01f007d010600f8040802f017c0138016801b003402e400b80160172004c00900b9005633880148c1b195400a460b8ca20052304c6790029181e33080148c0b19d400a45e78cfa00522f2c66d0029178632780148bbb19a400a45d98cca00522dac64d0029014e029801480a3014400a402f805e005202ac055002901162da8044800316d4000455b8bca156a209c6130825162630985888adb184c2b645918c3a16422bac6190ae9172e31086088b7718842ee45b18c4216c22b9c6230ae516062dd85808b2b179c2f0458d8bce17620bbc60502ed132e30884ca8b07183c26545758c16132a2b9c6070995157e30684ca82ef16540bb40df8b06037a022c575008915762b980448003157c000455b8aba0002209c55b00010c0e2868808854b0fbc3eb42a389ba18da150c3ed08250a5621485ca852300ac3d7427d89b620820cfc3f30b1903e6215882a80c3018407c410f8036043a088c01b022104ce01581328077007413e4017802e00ea012c025100504ee0128800806b00d415240fd806a0a8204cc0350545021e0128294808700bc021406980d20c0a010c021010d0226010808881170084045406780ce067a032c06501f900fe017803e808300bc0204033806604ea018c0310131048e01282908047008c0914139806604e209ec03302790a5e01282968527009414941218046048208fc023023d0b3e16d82ce900f0094403485f85920e12301c6050c05217601e80a88b3718642cd473b87861cea2ffc6210bfd15de244846b05b6101a027c577009d216e0be816e831306240c381c88aaf155c0004859843601bc0da43f7825e0fdc20a4857861a1cea24bc28b080d125624a804b092d215602480470931214e1d08517106b0e241c28183019a1f4c0264257898212fc048883510a1095612b805704a9214604883530671213e1d983b1009921361d683af0099212e024804b046521261a1881e8b970fb42e5484783b6069c11c81c88c13182426547f380661fca422c1a303421b8a3ebc2790fae0fec3e6860c8c6f042c31b882a908719d402e484187da0fbc3c0483f819a0e322bbc61d0aed18de3f381b2859f09ac1674413882618dc1fd48238996208c19a483d80420094195483b834606ca41cc68f066920ce0d087ca902310941fd45ad8b7616b23f4c33508261a3e2fb85d68b9b17343f481b48d1711d4419468590221a3c342868b09c21a4a41bc09103ba17441218835904a072a419c3ef07f915ee2bd804e9063020c054482f89420fcc209482d834206ca415c4dd02161f62414c449096d209e09684148ac304b426584150ac218222d3c6190b4d1a2e29d868a904b17642f385aa9047174c310860890430c1414e8279066a1f1c18e45d181220cda2b4c5c7012215a42e88336903b20740da481f860a0c7240ec63b0b2d206e182831e8b730e7428b45678ace16e240cc1a70395205e2548414902b0c3c2a948138472072a30fc12d082d155e30f85568ae315c402748118d0a1534345456f8ade0112407c30500e60c7a2aac27907f5154e2aa8552901b0a7419a480b80e606d22e5c27907f6172c18e480982b205741bf837d015a02c416082bd0f71201e13582db052d20163e982cc90070b94148480185ca0a5a3e2c3a50f891ffe0c0804c8b8318142e047fd8b92185a3fdc17f0099175630c85d48c77188c2e8414b833a052a31bc5f30bd106e631d81b90c6d1fe614e84128fef0c8c0e1458f8ace163a0dcc01d003606e23fac3ed082d1fce0c9805c8b3318842cc45eb8c4217aa2bfc5e70afd1636254841a8ac7158c2c647f18996165c31186068fdf145c28a83b107661fb6249804c8fd7168c2cb45ed8bd610542b0c5610be916862b385a08acb15942e645cb8bda18142e547e98bce167a2e4c6210b911f9e3e6859c83730fb41ff41b1836213040dc45af8ad216ba2e1c5650b851f9624385148fc714842ea86190c4d1f8618683c1053e0cd23efc4d309e917ce31185f28fbb0b9402647db89b609e41ff47d987da0ff23ebc50b060e132a3e9c2dd0fa51f561f7847508c917f631185fc8fa70b7c28947d18b5217de30285f68f5f04bc09887af00011f3e05e83888f9b158c2f647cb8122072a261c4c3097609e41a2831c8f9304b40e447c78ba215a42e347b7800204343db47c5874601323e1c22d0f691f06116822b00991efe236847103060b7c02647bd8f6a14522bcc7170a9a1db22b8c5790ab301142ac85708f77128420a45538aa600023dcc0010f6f01142a9861d0add168e31185a28f6b123c246804c8f670b243d8c3d507091ebe02785570c3e15e23d6c579009d1eae135846a8f5301f41944113822607023d3c1eb0dc91e9637287a383e21aca3d0c1d90dca07ac36541d983b2077c367479f8f3e1dec3c284250f251e7e3cf8775085a1de23cfc42708721e0a1abc79f06ae1ce41a6873c86af0d5c1a3874e8f3f1d1c3ab83430edd) (q (ReplayFast.packedGroup 6 0x6c62d684ca8337213c02682e70a25062618b83a10a2e144c115822d05ce01320bbc09104de0684349864b02ee1d2c17e828d051e1e4439b83f3053a0d4c0c4830d0ed60c5c3e0856c83131a4c32583390ba616642e5850b0ed615b442c866882ef02440d086930c960c141a48073022a0c8410d821d0b8e145428b870d0b4619f406781cb046e08520a3c4dd09be1dfc146874a82531a2c3ce411f87720f843b94115860a0d2403985cd064103e63ce809f8d161e5a01dc2690069005e3c483ed07f21bec0d086910cf61b24096810b085618f42f485f10be6168c2c7834f082a07340a3829d053e062404b8091002d00de27386fb034206bc271878909f2074401b879d0afe13640ff86c90e4a04b40d882250366165c2d181c9046e08e4386803b0efe0a8c24087968077102c08f81150c12084c10c80cd046900de27386fb0342138c3c484e50eb613e427d81d102ee027c364812d036200dc38680f908e600ec28b81290efe0a8c10e872482531a4c32584930fca15b442787910ed607c43cb874b07e60c1c2e58431094217d420a403b825a068410d81b30b2e168c01d81c881f31b240d887890df604b40d08515080e086c3bf81b3085616742b185f7028e202c1a7403789f2027c36481b109c61e2427386fb025a13ec0bb81a1035e13943ad81d10d261a4433d864b0c9200dc28a8513080e086c115822d07221c94100877f03661f14426884f009a026c215859d0b3e1dcc1de874b05a2158c2b28343109209f40a2881b04e6066c0944037813e1b2427386fb0342138c3c481d10d26192c2398037043608b4151867d0efd00de04f84fb09f205dc0d784e30f1213943ad84e703a21a4c3258517006e15f43a5877f06b609b43de87970bda1e4204fc4e30f12139c37d84e50eb613e427d81d103fe027c3924037872211cc18286fb034206bc3c486930c961b2409681b10afa1dfc1f6842b01f217a42f785f10be615cc2b2858f069e130c0a38299006d15f6205867d0c12033c10b41b1820a042c40b409f82ee06840d786930c961abc048880503621c34410857d0b4a072c11b88090e960d2404f809d04be06d2410c6af100a06bc349864b0b9216640da821b0a2a145c1c8826d0e960d24407426d8652213c136817d042d05de349864b09ba137c3bf81770e9506c60d08239043a072c2d28599036a06c426e8105102f102c3bf457f89f61abc40284e50eb6139c37d8091034206bc271878909f207443ce857f0b2e027c2d1874b03960ca41ad823704da205c39282390e19205e10a821902f608d22bfc4d909ce1bec0d081d1036a0894392409f86920c142cb859f0c7615fc19c809f10170a6414e8037806e0adc39b480986520c94136884f042a05ec10c480580de01cc194874a8d17151c39245ed894210941f781fd03fe07dc37086c90df61a2c09685ec9007085410b818f10b5200608d84088fff13240d940e787c20fac07380648fdb136c13c83070faf19fc1fd46878d0e002c00485e48f6f041c3db430f861e0a6c19c47bb8f221e241bfc3f30f750d761ae83530ead05ce183837e81ff03fc0b9815e8f5f10e435f475d814216042ed41e983d2202a351c183046510f621e868b82161a2a33fc7cd0abd19f624887ec81a303441f5427584ea0aa233cc3a9064d15ae01680290671005e027856b002d19d61f985ca8ce309ac16d82928cdb1eac091466987420c9a332c2db07191986204840d08a2048a32ac30f0669194627184e70de1193e18283348c9b1034304846e8c8f1e341f7877a84db032c0358020804f00b4013826d0cad191624385188c7f121c20645b58cfe0024006800b0b6918f61f6842b07fd00be005802e8c73002c2f04637851a0c9231ac5f70abd15b628b851509261f12094c07500e215bc2ae85530ada04a400b81468c5b1f9424384510a2610240bf87c48c570c143ad46298e4a08e437d4623894a1c6a0b1c16308d9184e03a81b48bbf145c41a8512862f0e8428b8513030620f44298317090e124402680cd01ae0e3419582f1059d0c5e1d085170a26060c41e8853062e035c02687d3071a01ac309431783060e8441e832706560dac1738293009a09ac41f430b836e131c18b83fe86130c24185855286270c4c2e5411f8816101c0c0811e8b7b121c2de884f0a25092609682488b7b124c28a817f02f61034236846f050e0bcc402447f8b66177c1818206876b121c2898515080e0b9406d83b485fb121c20485130a2a05fc427421f853a1fa20bbc40b080e0d6c24887fe8213042410f819b02b205da155c0b10f7109b617e82aa807708e43924001807600042de417788fe05da0f8c5090a1e1daa0f6c7d304da0b9c172851283d707b40f881eb0d6107b635a81ed0d9d183610e860c8c4314242838700877b18841de875d07861d3a1dec3bd077e1d32310c7730eb60eec3b542f5834e0722177c2ef05ea0ae230fc5e10a86181a30ec0910675186602d82f108e2182c0b6424987e6205a11ec23d04921b9223ec4450f2211f43bf461381da02fa222c7910efe0fbc1fd434f8efe1b243c486fb07da187a1a6c34d069d03c6078803080c710f4222877a8087018c021434d869a1d3c1aa86a286b70ca406c8324869b0d341ad86a08c1f09ac141860e80fb003c03e434f8ede1d5c1a786aa8c23012405f460f88d6) (ReplayFast.packedGroup 6 0x1454289886b87620272434c60d09ba0fb43f8416982d2002a433c54d0ea904de1d48512826b04dc09a845c90cb085c07580c090c708b4115804c8d0b145c289822d0c6115c615e85708cfb1a1433e467f8d0a19fa334c6850cd11a2e342868a80071a1400141898d0a06220cdc68503350276342809c8c631a1431841478d0a051a316c6850c5905de34281768bbf1a142ef456d8d0a15b218bc685062d16f634285bc80171a1400540098d0a0022006c6850019187e342861e8c271a1430946098d0a182201fc685007d01063428040809b1a1402645fb8d0a17ea2f8c6850be117b634285ec8b1f085c10980eb0b1d0d861b0832890c3034c320485d8d0a027428a88438302070a31cc685001a18e2400c68507aa0f5c42146818d0a046c400840b05ce1a020e2c18303020712017c685001a00ba42dc85b0a7e15043b6485b8ede15143c943ab8a7e150c38f43a78d0a0e9c1d5804c90b31e7429c877090a71e543ce884f8a761c8a281c84f0f3a140c3b5484f89fe141c3b4416d88de11ac0c8816c8d1f1a1433485128cab19543cc46378d0a0a3431b840708160d6c174818100990cee0968437082d03a614e835305fa1a3c19d406d81d201b2426c6dd10931b6c2a686ce907f0fbc2e647fd8ffa13d241ec1ff10b920d62e586250a4120ce13c882d853a10a41504295860a0d1414a482b8d9a069c365481383a6204a410c1d303ce1aca036c06d017d20461f68810903b18d4417481b8ee2154439143df87be1f2a40cc6850016003400485e68f8715142a38716869f10c41a740a186a602822bec1dd0f850bee0d082fa896b075c419443d89ba10f2259c4b300b612d200dc01b0af902860ed80a085f7075c17d47b787de1eda2b4c1e70ad1186617b861885fb10bc17e455587de1552120c4d70481183626e860c902f0d7c33c401789c2005a2e7c1010b9d017e342800b0012003402f46078d0a002c004800d0c0d1fce34287f2901f0a34195480b83a620b2404c07303ae06d2402c08303f307e40e047ff845214623fdc23910311fbe1f684148fbb008c08147c5890a15ba307c30d07862032112c2870c1d07be0ee84d700e608940d083df0f85052e223803903de052a3e1c2430f951f061658384843f0c1410f455589b610ec2aa47bf817a0e323dec5cb0b4a1f2a3ddc083064d00ee15c803b05751ee611482128f6f11d423147b580220222349c16b08dd1a060e081bd01ae1a02345c1c1037a102420580d705ce1a060c1804c8cff07ec0fe803e8aab11d42aa467d85d2036c026466d84561452334c5f10462145a302c6810016002400686048cab192c39185370f39192e29585430e49190604181be84bf097c1c4444583421374222402181ae008231ec4bd0ffd09961588024806f099432a4003800600da0c4c0030311066e001819a813b000c04e4631800619f20a3c003028d18b600187bc82ef000c0bb45df8006177a2b6c0030ad916f600185bc80a7000c02940518006014202ac00300a9187e001884e8c27000c426460980061f12026c003009917ee00187be8be3000c3da45ed80061f0a2f0c2e70525173e0bc816c8b9b172c2cfc61709e9163e06780c08b0303642bfc1bf038607ec090457d84f609cc3db45778a6e181a2b4c21d03460a8a1f8c30d0ad109c613883f107fd15a61e183368ac30c1419c448b8c3e179a145c3490ba109061838395063d0016046800482231624088400380060904270864a84830a2c31842238342074c12080970395001e26f82230c25001607a80a48007001c0028003091513ee2a3801489f3029c05484c381c600c2245c5e10c6215343204489860e137c1a4880f078615a2222c3ed10450f7e3f581b4839b16b40e643b587ae0e121a7c4a107e6158216cc307063d0b5e16b82d9103d0d0e12181c88517001c002800305150cd6296801485fb0a7441742fb89be0c141a48073103a174214fc349106d0a2e29d801484db09ec13987b884c30fcc3f4425f85e20e3211ac551002905261af8326828f122c244804c823f0ce408ac68f082d02860968091053a10dc01c88510bae176c2b185810b5a05240508261039d02761178231009900de28a8513045e08c43ee401789c61e2427386fb09ca1d6c27c84fb03a21a4c32581a1006e09bc07c809d0d5e07fc3648725025a04543a5830509be005c3bf811f0e6e0a2c0a3879107e605dc33e879708621eec2fa85cb0a161dac2b6850d045a1c320bbc5150a26102406d87fa828f18b424387e5076a144c204817f1099047e3a5826f054e0a7421b811f082e10641f9849f0f2215dc243866c823f0d1418285f50bf217242e1858d103e0aa419a839105f60f7c08f41158f121bec364812d04de0684349864b03121dac1868115002e1dfc17e828d0f221cdc1f9850b053a10dc2e585f5082d045609681a10d26192c25e84dd028e1dfc39b829d086e105c2fd85ad022a072204ec0f9006e138c3c484e70df613943ad84f909f60744349864b0e4a027426e84df028e1dfc3a58737053a095c08ac2390e1a066c3f7409d812209bc0d08177046a1d2c182834900e6045419085c70b9e168c2c081cb04be027211ac77f07da09bc349864b03121dac18682350e1a066c28a851708e6213c3cb848f084a1e44222850b0cfd066e115822d033508d611c81f10396))) (q (q (ReplayFast.packedGroup 6 0x48c05f80cd019214642f38123070a0b24034801507ce151434340fd816e02f432a802302d603cc30c800d001203f42288015077e144c40c43bf81e6002429f863882d702dc05e865500461f0407e845102d6048c289848a8247217c00440fd8eee03f409140bd8a2606340c98259031a02dc0c987b31032008c05b80bd032606343d9800d0012093c142c3cb0a91093e1c283890ce2032c297418d8caa02da0c2c4d3099e1b5a05ec8070a5602f40c2861907090616403841e81fb012c0b640bd832a11aa05bc513004603f42ee80b7050e21fc0c280bd0a4a0cd205bc02301fa100c2ee80b70c2206342288777077e1efc3d88607001a13ec40c418d8046093c2ee41858f9e15dc1c240b780b6063c0c682cf0f7e0e34029820d016e0a140c2424f849e1172178c00905e21efa127c611049e1e9c1ea88010c0e150c40c47a7849e18443e785770f62181c40c85430c711d0e3a1874a8eef0b6c13581228bbb144c2ee4185830a01322eec5dd02051d0e39b83450eb51ba63c887370f2e1d6c3c4829d060a0fcc25087e88d27134426687488bbb14942ee40e98e861ce437487270e821a7c07487448c971c4c387871b05fa1c7a308c059059e14aa2f2c1a3043a08222eec4ed07120e1407582cf00b6094a07ec0fd004621fc05e8577041a14640c98103070a093c3d883cb001a20642a4c6070a9217922bbc2cf04d6015207ec51301f90a8614e82a081fb040c29280fc89b31f0c38f85490ed9059e39686ef0eee1dd43a880e90d4903f607e887f01d6032c1c282db04d6059a23ec3050fd1112e0048014866b179c19a85dc829b053443c800d001215dc31c437f825a0dfa0ecc1d90dee074c39041d983b21e9a210c7970ee6152c3cd441f871a00340048611052d05361e4814c81fb144c07e42e189b613443bd424d849a14242828706849b1c342868790819701ac06540fd900e0e142928102804703f40c9800b0caa008c07e81930016093c43f820d0a32040e429809f8f1e027a011c0fd0326002c0c787f30046100c08140e9812203a2125c24b099a136436e424b8f32134c36f419381e605ae07583888047195402b80230026003c43f80bf019601240b3c52f0525008e07e8013083e008c201824b02ce002c05d80f3070e0b3c163816b024611b422584b682cf064c0b381028497093c128800a8047107c07e801304de108c14b8807010e012c170869305620934079800b0fe6059c127824b0046192c22b84210ffe1f72210c42108fa1e3c42787948f1f14b412f464b81e6002c127864b08b91dc60d0829e8c971464106838c8047059c226844f0206008c3ff845c849b09341c380bb0016093c1f082c48a6b1e0c277c53b0e3511f6364879d0f121e443cb86fb08fa04b42f485f306fd04d609a84ee883f03f429a82af0562192c2018451083e0b3c32a800b110a206a32ac195031e11b220fc41f0ee203cc32a477d899a135c3a34771870e02cc32ac00b0fe6063c081464b80260a5c4038049083d170e27382548a83144c22e44ef89de1e72210c4210efa136c3a445358026048c02482db083f107c295c0f301d60e1a20fc00f017e0e3217cc05b04b1032e06580be81fb016407e805b0a560962162c2c505f105360a6841e8a5703f402d80590a5514be15883268a5713b41294033820613b4019441587e61052280c745060a1d5227fc4cd099e1df2277c4ff0a0a1e3a0a6c4ef029a1e62277c52b0a6a1dc222ec64b0ca9107e3cd879d0a821dca0a6c52f0edd03f607e814d00b601641dfc4e704b50e2e3cb8755077e1db2130c7550f2e1e0c3c58383095209821c1c783053a1cc217cc8590f290bb6420877707e61dd2162c2c50f2e14bc3b642c58a5a15143b9425f8f2e14c438f413589fe14043c840fd829a0164176840301fa097c1468211020604d42e140fd910e0bb417c8889058a100c0a68013024603f416d8693071612cc108841f02050b16201805b002613c41c2838909de0b1410881230206115401942ed8026097c44582c507060bb414982b108b922363ab83bf0edd222e12f820d0a320e141e4885a910f0f2440dc51310b5117617c8886829b0f5417c84e10299116640d87948843135426b873e85f3093416288630a3109361c5820d0a31053622c8403049a097c146828f0422083405b84e908ba040c026814d0309093622c840307aa093402d84e905f21154019810304220e2217cc01302460b6c1c240fd8806004c09182db05c20e2c17c821101fa1084081445987aa13a422c8889855e0ac4443c3e110b7216c3ca87990a961dc2442c3cd01ca0f8a148c29103910f4e05b84e507120f1c1e9887900121a1c29a86388b87064c12d42a988ea0fbc3eb4247853a0c1415485c30b05091612282470f5921e6005887891070b8417283ea903b0fcc40e4881899e13d243fc25f059e0e3243ec3a10ada144c2438631019a035c12f838d059e0caa325c64b0e4214c43cd41ad835a15ca43dc08306c10aae37a854d0dc902b605682aa90f3002400685dc90ef1c942a6879690eb16242ae42d785ae1c4a439c2e900991d3e2a6871a85af153c3a7427585ae09d2438c07f037d1a661c48385016e0b1c02641f583ee07d401f41f38752145a0f2c1e50d36077c34c41e583e60794372486f8f261c842a8876e8e031434285870090db) (ReplayFast.packedGroup 6 0x1bd2179c2e907090bc628682e081bb069c2e5405d8016003402e406181ba0182065c3a10a2e144c114809d05ce0b7c065832a80370fb400d42db8be20e942f6851680371f6400d83fa808b01142f18398835b0c240d685528493068428283ed0216075412482db0be90b860d1857285b717ac2cc830b0b95089e113811903790b5e04e8516805f00240174219813a146200ac40100290856096824903421f441a140bb8432065c05d800a831f002431c416f842a085c0c7816e858f00cc0774015802a0b1c077423d847a0582167c3ed0ff10056270801502d60b2e1ce810285931e2436487910e4a1bec386837f0fa20632163c015073a0b1643785790a9e152c38f424f85c2093c3a340158a260052158c64b0e3900560198014855f1d143aa86f505f61aa2151c34506921a7211ac1a10545005600a823504d60e1205fc0bf0e050ab60a6879b0f2614ec390414d829a21da143c29d068a11f2142c3051019064e3d281df03c61ad200ac01509c2144c08140258e86064a00ac015046a009407742358a2608d200ac0150a81082e37982430e39005600a820b070a0f2c40d4025804a1a64115851882cf1e5c36486fb03420d3a07ec1670ef103ce05d83cd070d00ce2708102804b009407980fc804b03f443e80fd00661144012851283271ba43a540fd81fa040a091c7750d821c6c30686d881fb13840194089838606f40fe8088806700cc077839d02d603f401980ef0742009422a839d0722108c2758122831b04b442340338a2600ca0b1c19306ba0d5439441618c521c32070c88d0f3502e6315874a816b188c38f403388ba144c01940b38ea617443534033816a0f5c07e816109d2015c02c8403076a0e2416d80e1017202cc02884690066115403483e710b505861eb8059059e0e1205ac0fd002a0634147885b07960e2414287b302c6002405a816100990a161e5820b0709058e0b1800b103213ec30342658dce2034378418d90b60f2c1c2818d0eed09763be86930f31082e167820b07aa14a212cc875021d095638f82390de9094e0d386f6849f133c39f40fd81fa03ce079851281fb216c07e845c832311ac0c8846e81fb03941e580fd070a0e2415882af100e0f8c070824e82c712c40b1805282c312c40b0846c846b216c1e5845c842314b438f420b85e60b3a0f5c77b09ba1b720cac6fd04861b8a0b1c16908d902ce05980b902c60132065c38501960e320b1c16300a103b6422882a819703b406541938d420d4434e407d815201f426180a6831b0ac415783e081fb19c414982e5070903ce1d0813a81cb0e6c09d40bf84721c62011c023094a128c3c040238f0612a43c54015804602fc00a82e509c20394336810281cb1824026839f058902fe00a802301de021e336860880db1d6436f86f9096a1ab2011c01505ca021c201806d0caa039401180fd017e1982011c01300461864079800c81fb0054072816b073a1172072c06d002a03f427080e481fb0e04293846a81cb01b400a802301fa0e6c0128265055e13b4072865504a5039607283e881fb0054036802301fa0e8442d40fd89d6021c00a8423004a11541c8812310b5008e00882cb004501b607e85c300d905ae05e81650eda14ec38b41658a7214f438f40bd8ee61e5c2a8872480db03f403680f3002a059422e839d0179059607e806d078e10840a687930a721dba0a6c5370a661c7a07ec52500db0054036801104d6008a064c0d901b6070a036c01500da02fc03684e101920052036c087080600541728391084600941328661055a115407e845d073a0e94036812281fb0b94330839109d603f41ce812386ae09bc001814d10de0b5c0f58122829b1d1439e85510e21048e26887fd103d03f6172866101df03443cc87930a8e1c82068c3ab0e4615343ca40c987420e6c42d40bf87420e6c162406d80da13c419f82cf01de016c12e406d867e01b41c74087802a021c1d0839b09b2116205bc4ff0ef613543cc402380460e3a043c015100e04ec0088023010e02dc1c740bd85f20f6205bc52501e60964079839d00b60f642788254810f005409d8807020600440118525071d008e06780eb017d005601180b7002a021c32a80c9017a0a1c0c9828d051e03f409182f100aa05342248069096e11b40b2804d07a613dc1ec80d1064d048e07e86550f9e1a6402a816508da107425b40fd8a4a1a640b2852308d90326322822b045a082c02682db08dd02f605b80870caa008c05e80c901e603f4228814c81fb032407980b7010e195405e80230eee11ac17b88290299032605e80b7010e100c3e08385058e198422e40bd8a4a005412880b7010e195420180230f821f3c1c280550bce0b1c33083ab0c71021e00a80870a3208ac116820d0cca0132043c0c9010e064c00a80bd031a0bc405b802301fa09fc19a40fd8ce20e34108846e8193064c00a80bd031a0bc405b80230a4e0f541e586070f5608d434340bd870a19c401180b7002a1f3c3e0805300aa064c1c4820d0a32206415882af07c21362043c015016e008c403852b0f7e0e1405e846b0a4e0bdc006808708de082c28c4087810e01540a6844d096d02f60ca87ab00a5005628980bd01fa0a1c011828d032602dc32a828f002a186400485e704b203f40c980b7017a19540118287051a0a3c00a861900120a1200ac6550712)) (q (ReplayFast.packedGroup 6 0x65e28b81970a2507a60f4872f08861e0a0a9c03d02a506360c68702841f1104361420d80be1b5a0f6c403108507660ec87a10db9017e37780bf00bd07a621684330e61065e42a86a28313066c28b415188861cb209cc43b0ef5048e30687e708790016037800480f301e419440fd880606043fb40cd83f6089a063c1230e0902ee0c4841c80430e8406585170312008419540ab81fa1c4204cc7d30f7d021e271802480cf1e5c3bf843b0e6d017e3a886ef096a1a9202ec0a3007d00be36b81a10ddd009627083d500120f1c1ec80cc80130f54279802507aa0024081839d0452145a00fc3f308c900261ea800902060e7428b851310c6083416f838c8013007c1ea81510206002402d84e7018e0f5400f8371073a145c28982db0396086c115886308e612cc179806706020b9c05d81970272004c01a82b3084600bc3c487250efe1bec37086c9079608d2017c00b005e1c440558718805f14ec1cc400b8dca14ec37a4009803e0f540a884e7018e007c1ea8103010e0b6c0e583c9079a16d443c805f0016002402e802f085602620a8c10306e20e7428b822d10c6053e18080e6818f0f54063810281fb1c4c372869b01e30c1414540c7873a031a05dc20f071902ae38d86b50d9e1c7412486e4813300bc303800d00be181410a85d88117005c370401f87aa13cc00f802583d202aa00fc3d50596040c1f383b90896009425984e708160f541e480990a2e144c116822910c611cc16f87bf01e2022c07e837503da0e34106820f003e0efc22c802305da11541d58345060a098410f84ee803f07fc27e80a702a2053c05d801e81fb008c07480fd08aa0eac213853488b3116438844558e6214ec387444b85b6040a205c0c7020500963c487370f2e10bc01240c7818e145a0b3c79102ce1b821f1c1a107c50f9e1ea83d9810e040a079c40b0302101a050c7590f0e1cd435686c701421be2043c39d0b72021c116886305c61f4c1f383e101e60dd403243d785d2126a19fc33f0e11063638c86ef031a1afa09ec45303f604f21dfc3bf0f061b04223872e8797074c0ed86b0876b1bbc37984750de90e663c186db0d8608543c542db85b6021a157c049008e126a0c5c45302af07ec34040c7818e218a043c0870a2502ae05586fd019a0f2c14240ab82ae02ac1cc83b4815703341e582af02ae03341e583b903160ed41ce85170d1e086c04e82ed049a1f4c1eb802309ce0eac18282030a4218942d882f707b2130410480ab07190f6610185210c4e15d40d3853b0dc90f5e12682ed0efe1e5c212802509ce0f5c0e583d8876b112c066418b819a0f2c23441578d9e03341e586e102ab14ec36d413d82360ed40ab8155031604f21abc5d1104a0c22185c1a706ae17420f4c30b07aa07a41e5844b073a144c15783ed07e6115423f83ed08f911fe243878b0a761c7223ec7190a761de222ac77f090e1e4219ac5310f0d07a618583d5079607a4157c5350f1107a618583d5079607a437e82858e1a14ec38441e986160f541e583c9077211541ce85130a2e060c10d81a3035e212c11980d301ae11a4157806907d60d041ba847d066a142439b828503d111f63ad83ab8e2614ec3aa433589be068c1828823053a0e0c387853b0e6d0abe2348371066a0abc05c83050a0214ec389433588e614241268725090e1dfc2b486c908ae1002157c46909be068c2b984cb0b96165c2d68625055e0eac273820308fa0cd2100c4fd09ce08021d5c7250d92139c0c686fa855f068c1d584e703d2080c157847d894a1482234c7110e96116629d874488ab0c2c1ea844b8796040a200c01709f907a639281e90d5d0a162cb863b05090f8e26f88088617100418583e2863f01d418f439f890a04343ec404589b601121cdc5090735092626f824883af06840eb429190fa16f20e5c45706ee0e7a04bc1cb012e0254148404588760112218c50b08fd091e1a282468037137400d4275868a09d20ebc4df03ad08560f38214853f0c1414f404b809621720f4c4df03d1109e26d8832884306844094285868a0a121c0c40f070108f621388808407080c11e441f87960c2a20ec3a1064907660d781d882c713cc0b144158a3a1e3a201c1830cf91006066886e87c7033407743df895a04c420a4191890e101c0c8840885931e2416484310d910bde3bc84db05ed02ce05986f087b31dfc3ad874b0e1a1abc39280b90df6136c0d381b106110bce16f8498819b00cc1ea839d05e616e42898183019a08ca1ebc77f084a0b221eac4e102d50f4e0da82f10b2d0efe1df8437085e1b0a1dfc73108621ada188c31110290ed608b868a83af01cc0eb83de87570ddc41e43a586ea0e7a1d1c37503fa13f21cfc1ff09f906463bb81910b9e11ba184c1a703ba0c221cdc1a70b9616942be438982fe01321c3c6c30e121e0c3bc86db0e3e0e1c19a40cd819a0e221ccc56d018e0272179c39d0b72144c04e82df05e50e3e31a87f8870f1fac306438585d212721c0c02309421e421bfc39b06bb0d9c19242cf8016112a150c2790e6d01161828279068a0b3c15085f5090a120c022405d8012017203ec08303fa0dbc03e43578b1a160a022c5c9103e011419040c789220e8c2894045818e01121aac5b304110cfe3c183358e3e1bd40c686c286170e742ef430984721f2a17cc71f043a1b6a17bc50101ba) (ReplayFast.packedGroup 6 0x17dc05384bd06760e0c24640178e3e1bd436181d50f0604b40d08343002d029e04f879500621b6c27386f500ee1b0c0ea81a106de0ca403781b5036e0be4085870909261de204fc4e104bd01f61b084f880ef139c37a80310db60dbc004873109c61e0c192835b00ee1de427284e100fa027c3ca407d8eaa0a743cb83a9083a1db41c5876506960c34283844480ef114c0798873080d00c61b7808306520024273803100ee020c0fe836f100a1904089811900a20a0c185804c80ef0dbc007801100f201dc3dd811b05ca0482018c08303fa010c054803109ca01f4147864107120702018c0a703fa0dbc41880e300f221ec018409b8ce208942f0846a8013122c20a848d0f2a1c7c15384e30f06026c19780090db6102428080250eca072c0b784e710421bd4096848b00ff1b6c0d0824f0a0e0d0c2d285cb03220fb43c5818f0ef1002619784e30f060b2c3bc83ed00fe1c240fe83770396139c19f84e10b4a0f2c00481f105ee1d12204c4e707321de40d7871f054e138c3c1809b0dea072c0b78387085608ac3c58215091508ae18b822b0bda187c28943178a2e0ecc31642a98efe13543ce41fb8516040c010c021010d04d63cb824f00ce1dfc15082a8822707ec089402180420c5a067c0d702fe06ec119409988120a2c09a824d0043033c04380bb0a2e0dbc431809900411026270840889271a1430f84930cd9102620487910a161daa1a7c6cf03421ad41a7871c84230844391400d895e12c400640038522000c0c7449b851605aa15fc2bf0ae1045614e81151019125e35e83c30d91123e11c8312890b1d6c186876a887b1b843bf870d0e4a1b243c481f108850ef63a886ff0da61c4c35d84430ea50e3638681a30dc10dae38087070a1e1d8a19cc38d0e95097627186d90342194206cc75307861d82063c0ed0b36036406341f98dc21a5c36786d50d9a1b4c36583c306ad01de03b81f8849f0ce4162843d09a20ce412784df0dba11fc12e41818462060219cc339087a136c38c8339087a136c242853b09c21dfa0c7c18f06d50ce619c843d09be1384370843d09be121429d86ce86731384247810285971144165833904620ef2247c48f0a3a11fc0b5448f88fe138405e4485887a136c26b84df0db61de43ca848508fe1db2246c4e50ea9122e2708796890b10f4268879302cb13840b28796890712f425d847b02b2119223fc47d045e08c431881478c26144a001c0c9090e1a3c3f2800301b6051a23ec5150a2e124c309446988961c4221ec43d0e210b2e24982ca889715343a2443d8e8a15341fac74709c211a21e4c53b0e210ef60fe887086d7121c3f2851301b601340bf826b0cc1063e24685130fa60b940c7433988a20f22124c2490b050c4e0d381b105e90c2e04080db064d029e1b781fd0106029a0abc31308ae07ec02584e50e1a1d6c27181cb09ce13f43c486af0df60d041b583710e9602e40128157077a07c43bf84db07da0c2a189c4570dc205ac12dc3710801084e347833902a903ae10b821301d6096a149c4e70de9060642a851480f701ec028416387ea0c4a090c2930f52014202ac1630eae1aac1a9873280a70604090405180a20154029800c87431c1438d86f106121a9a174c08306d219e2116c5090a1e1c941458714837f0c341c741bd879a18c41d7822d0a2d063628e840082f3121c289840705ca05da0b7c7310d52072c36141558a2e0ebc31641178a260204351410182aa1b3a06cc5a70aea0fb40c6408985921e5a025c2290a2e012c04480cf8742021a025c2290a2a145c17480c9001e011c316804d100601ac0254047808e1602044c2290a2a145c17480c90b1e05f430f804d01120364080857e80ff08a40fe8641037a06fc043807f00ee033c0bc804d0a2a0ba428b40cf845221943dc40c98452145428b87e50c62124c06780c9022e05ba0c8c50b0ce9063e243864c801b181c0c8818f0a9a00321ecc3cd0bda0f6211ac58d066d064621e84e110f1037e2298487079a0642047c50f015e03dc11d83c5011e08d406f4443834621a221fc839083110f6303853b001910ce0f983a90306144a1e3c6fd0a9a1c2206ac6270a4101961f083e901aa01921bfc2bf0956118a135c40301b61034172826b009a05ec2374015802a0dfa159c15b040d08de1e1864e817302e414581948417082c12182b2840708dc1098160832b10cc1e3873882c30584101819488771bb4121871488670f1c42b441f8e460e54388440b87520622204c5050a0e1d8a03cc36f00f10f9e24187c487b3145c2478612879b1454289822b0c250f2e320886b0f750f260268631092d0f1e18383050e990e66228836b0c6d02a604281fd06de2184054438d860e1daa1acc5150a260ce61d6809c85e71cdc3a583590e8613943cd42dd89fa05b60fd808a82af115c0ab4147828e103408e811702da0b7402642df83e6144c06b863085b71c4c1a3871085431d2c150877e8517138414542cf83ba1aaa165c11d0811003600682ce851703bc20f828a85670fbc38c428b89c20b12044c0c9011109262c68338846b16c42f2420583460874102420f894e04c43f74151805a00a42b0865a80c7018c3c9820f0ef1018e03187af0d8904e609c87930ef210fc398413982a204e4399415188720542113c1df0f45087e0d3882282471bbc36581230d65)))) (q (q (ReplayFast.packedGroup 6 0x154c2ad80d70b0a164c119806102e203140af8204807709bc1fc80410e6e138c04d80770f1100d601a86e10082084c0814035808200d427183710d9206bc39281e701f2015c1ec816509ce011c01d403588a200d2029c3d90081011e27080410dc201240238451051a00c4203404989c207c4281822b0241011e270877f0f121b24392804101f20ea4115811902ca1214221403b83e2093c1c38047020200ec10d821d0016055438d807f069d011e19c843c8077040429d800b0e321ad438d83ed031d00d61b884e109fa074401d8301006a138c27384e500660f341ac805702ee144c28a816502c20e1c0458613075e0ea4284804902f6093c0ca80c70bf60ef4313849f0a76148401fc3c30e2900d601a837109fa07dc1d181d109c2138c272808b008e040c272800900ae014c1ec809902ce093c01f405781760092029c1650a1213942708009009205542f8840301f60c2c1f2824f032a0ee409e404989c20584272802302ce093c0ca80bc808f00241cc8031049e009404c803f832a14ec005834f0e3500d601d830106e2138401a820105ae040a01ac403007e00ec17f837109c608042728049056e00d402380f3006211f41eb40478026100c270804700a6070c0fe87b48093138c201830109c2015c02484b30062055414b80fd0709015e2018013050209fc02380530f6a070a024c4e30092022423f813a80930bfc1808049073200c401282af076d012624a838501ca0b34305403b86e2012401f813500ca016401d404989c61384081837109fa01241f083eb00ba0352024c4e106e213f41d1808b09ca00240fb804903a2100c309839d07520ebc316847d02fa06541278023040602f4075805b00ae00ec1ed80a307d102f6176809902ca0ef405e81230626125c09680d880930dc427e84e1009206241f083e900ba0aec15c826902060ea40bb813a831301241b884fd026a00fc33f80a307d607d4271800907720dc427e84e1006613941e6839d0752022c310824f032a05dc09ec0bd0a7602d209ac37101a901261b884fd09c2012415d803f01460fac1d68102809301241b884fd05ca220c1f080e701460356177803b86e2138c272803a817b058406380d4808303e402081350e9602f409e816787520d740c48196827b02f409a874b01130ea41ae81f306b20b9c04e4041826a1d2c05e80f9037a0e64271816705d2139c020813d0111059e27381350e9602f41b380f90dc2100422981bd09c6022209ac16b062a1e5c10c82450f3a1dac19c81bf04b60c543c88797004602643bf81ad0dc2059c27386fb034204d20b3c0230f2e06b418a824f0132113422b878909ce059a0d6c7910132012c0d68737089a115c12641ad809605941f78315049e1a44324867b054e155413c82f30bd217bc2fe85650faa1edc18e815902ba0b541608397035a15ba12dc1bd0892114c126c4e7059106fe18a876b049e1e443cb80230132096c39b84e50eb609340de84e308fe1e241c683f3085e06fa12dc4e304b6055c37084e700960222126c75b0f221dfc3cb847500461cdc21384e30f11091614580210f3908d63ae83f0845f1d942518762804708bc2718022845f1384117412382461bca117c79709c60e043c44225886a06442cf421f899a133c26987230e32082c36742198a2200ca10ac3c1078a15ea107c29d06a61872105c20b023b187c117811c8417082c3188085810a08c419584050385082e107820b037710340dd851a841f0cac105c28f0431047630f811d0386187c08e83b30c620c8c20641ff909a138408086e083fb0ea408141e3837a040a002c21d0b4216b42b381b50ff6001413141d5861a1ef2091c1230dc9071e1d48196838304b424741b7861a0d442e6418f8856068408581b30b3a165c2fb85a3104e147c3e4418d83421fc41f14017834e078c00b416f862e21ac34741658dfa13841424115822a0daa08dc3c70235048637e87090a761534386811b89c21c2a08cc81702aa144c08bc0d70be10456145824c8227069c20985570af6091415940e387da045203ec32f00f9033e1f9837e81830a2c16e40b3838e082a054c425073d029e1d482de80d71094107405180d60142008c0110181003e00780c0803300641828315049e0074190409f883e1c52040c0090d5101b60ca87690df21d2403686ad0eb216ac0488349078608d203fc715060e1c4203ec0b304ca0cdc40680910d3900c6270803080f30f0c37582430e2500c62438102802f1104267883e801300241ba81650ed9002614984e10f2e00cc00b874509c600943b283070f06002427e81d103fe07f4361871f025a01fa004c4e3002e00943b284e10f2e141c0198745060e093c00487310f06108c2728755053a0d1430783c304c2176c2d681c70f0605ac1ec8709067e087c22983ed0ef1005e01886db002e0dbc03c807d0eda06341b781030752102c193811703e501f603c80310db61c7c1b7853d080101e603c848a80d30f941f583cf00d101e638f801700621b6c27386f506de0024271851d02d6040c1d4840b00f2114c33c80810a2617c40cb407988461e0c361845b042a0a443c54077893e20b200bc36f013e1e5427380770012010c03c84e3002e01f404084fd08b618c4249840d019e145200bc0770d8600c436d84e70dea002439884e30f06005c2d285a90b32) (q (ReplayFast.packedGroup 6 0xc427384e30d6a1aec35e86950486125c151809906ae06bc298816500020324050404589ca002c04481fb032a0164270803107560114051869a808f1ae434f87390e4e011621b80968033016427281fb0112065400584e10062139c09f809b013e029400c869f008e1c9c1a9883706ae14c40d081650e92012c368401989c200c405182a300161384018824309ca07ec044819507ba139c00c81af034207bc0eb806d106e086c1e181550eca08bc022872a8033002c09f84e503f6065412784e1006200043af86d507da0e6c0b2804b0a621da2000c1dd0122090c28383c307e20a7c2e985db0baa14ec26481a90bd617242d68627000200640e7852107260e5c20887790e6209e43ed807307f502960ca824f007e18bc38a869b0e1e1c4438c85d30bae141c1e18349053a09e41f6842901c617ac2e485c104fa11141fd83ff025e09d41cb807382ea01ca04fc09b00b213940fd8089032a093c00584e10062139c0c580a5007e1c5434d87110d9e174c1e184890342064417d8391013e1c7410d8644814b062c02c808903f6002c270803109ca139c12180a50a6201b2052c18b0136016427281fb0112065400584e10062139c27181bd08fa037c10d80a5008e03a2052c03104860a8c0fc81d7014714ec040409b89ca13841d5803080b31394270803107560024270803101120f24270803108aa028c00484e10062029425281fb00161394273842f014e090c02c809b0e320fb414340a7868a0a7400484e1006212940fd83dd014e040c28880450a0e0f0c3f18236808b18cc022875e814f114c1d240a58012138401884e309dd028e04481fb0016138401884e509c600241df84ef094a14ec0ca87130e2a1ad43878711078604b414e8345087d026e0f1816081331aec24b86b10d2a1adc25a8825041d025e14e812d01220d4c0f08851023e176c26481cc81131384081809706ce19e404483a90a26145c08b8166812f0d9c01980a70cf100ee04881e1039d005600a803b0429022e00a803b0225021e01d8015057d01fe01d83e680f3005401d826c80e700ec12c40678076025a032c0150621011601d8044803700ec00a801a80c3005401d80ac80af00ec00a843080a70054209404f802a154a024c01500761eb2021c03b002a013a01cc03b0ab900d601d8558805b00ec2b7402b802a00ec181400b89ce1384005803080530f54162402784a61c2a012c22903e500861b48433075207cc17483250616066c1194015804200542718666802b005432d84e5004300e4339401580420054270867a804300d40128672802b00b401580210cba0c3401483c3067a175c2fb819f0cd60054021841b07da01240138662809314b4337403580421974186802b005200b401c8673006a0cf42eb85f70832138433d8043894a19ba01ac3c309c200c2013c1790ced00860108673051619ec299866e804b10b43374021851619ec207849b0cde00842968676804300941b38056802b19bc016802b0846005433187f50bf2163401c86730052138433d852d0cee00840244015807219cc211802b005a11443378657002a197c1a580270b7e17cc31d8417098e15aa00ac0390ce6114432b866f08a6108c0158029005a138401a84a5083217e42c680430cb20054024c65d061a0f0c19e40278cae0d2c0134043865e0d140a840398cde153432940018a7614dc1828315049e0d2404881dd01e20a7c2e985db0baa131426481a9035617ac2e485bb0b5a189c18e8019039e14840008765010e1e4a000c03b030e00ac1be82eb05a6099c20985570b8a15ec2c582c301ee12a42308235026605040a1803907fa0002020c27f064900ee34486830a9a14ec032868c8063010c0188157020500c601d80410f3a00c4021845300a61d2c39b816b00920e94273834106c61abc37d875b09c6062c3c480250dc20a743b5807310a21f1c12040418086114c0bc804080a705ac021833901720d8c060404985ba010a01dc03105421dfc3a5824f0e6e05ac27284e30eb602e43c4802508520fb43b58797008200ec3ce83d904261c341c681f1048e0e3c25c87ec80770e542408294806307ec0b58041009200c43cb83670e6e010c27384e509c6018437d875b090a1e2427e842f08a61dfc1f6803b0dc213740d0838f093e11ac3388079064900ee27187890efe0fb43cb8737085e13943ad829d03f6121427386fb02d60104024803106ce010c1ac879d05521204045803b034e0c9438680cd074d00c60fd816b009200c41fc879709ca019c24284e300fe1b8402982a9011b0ea433440538e6e07ec3cb803107f2019c272875b090a01fc370878900a6139c37d405380620fb414e847302d6010c04581a70e1a014c081408b8ae6160c2f4858d07fa214408288050d5d01fe018878907da11cc0b584dd09ce1bec0d087d704de0d7403cc3a9025100c63bf8031008101de1f6875080cb1384348406182da010a02ec28b08b900fe389803f0155016e354871f0dea0c243aa405980f210ea023c73b0e71010e0b58797006b010401a877f0006040a01ac04108be00d439b86c9088e010c1ee86490cf608643ce83d902aa084c0b2872504361b840ce810b09ba079c306859d0b2e16643e685630b4616bc2db82710296051435784e706ea139437d81610eb61084093812b04c6023404a80f5014a) (ReplayFast.packedGroup 6 0x1534028406780e6019c05180af09d602b427480a508520a7404b84eb015a0c3405b850b0032013c0ff80b3103a13b4071406780ce00a202fc5a50c2e017c11e800a80cf01dc03981f3043613ac1d4801903fe021402780a1032e0084276840b00aa1f7c30b80870b3206840da806f065500ce05e8031016e128401940598e121d543c186f500da143c3f0816300cd011e03587d1010100ee05d81f304360ea400c8021012e02dc28580ad061a07fc0d080af017a0154053809100761a1408d830904720d5c04785a50b560f042d8858d0412081c18780b102ba022a01dc091012e02dc285830d03fe068402780e909d20292012c50f0241006601280390031009601483a903e60b5c01d80588033082c01483a902de011c039809703e60094174835900f60b5c0c0821b023611cc17182d101ce0d7c04381a7010602dc06480188107069c063808301361c64389870f01121c72041c54d047204543bc87090f161aa437a8755099e069c1f781d480db09543844059813a0ec4118805880b720bc38d405180b61c2201dc0830075006605d82390a1602f405380e706be0d9405680af061207542d2801904ae16c42ff8467053601b4104403b851200ea023c039013e0ba4014403f81be064c05d403989da01ca018c03109da00e2018c031007e02ca001c315049e0e4416c8002807f14ec05d40118022014201cc039005200fc02381bd01c100e608a80eb016e02ec07780cb01c202cc23d847900e60fe404680ab043a02d411c83f5049e02f404b830709d202941f980d505e20364189859700ea04bc01c880a81df0384014803f08fe011a075c02908e600fc09b804681d30fcc14e824881cb0e4418e40e3834202d2070c0b7016611d4051403f816e11dc0594037861a161c2c48043002a0cdc01b803e81bf089c05a81db018903660d183d281af026c11682e0800b068400240d583b60702025c04b026d003e1bc800e80230de400840d186f20b32001c39d000500160e980048117143404540338a1600ca025c04b03e501e626f818c802f143400b406589b6019200ec01d00f1033e28580ce81531374054405d80ba02ca066c2db0175021606584ed029900060008084819700040ec404f8002013a031c00100c5008e0008022804f000401340c98002191a063c001027101560008054818b000436240c180021dba05ec0010c8502ee0008720816f00043c640b580021bda059c0010f2502be0008732815b00043ab40ab80021b72053c0010d5502960008784814700043bd40a180021e7a04fc00103ca1bdc167872081370004390821f049d02660d381b10ff5025e145800280671194019846280db05640364093834602bc2ba8354811b0594385403180621e6a020c61f008101ee09b81f3011a08a408a4041808201ea001c71500061d9c2a6876480f70c94193828900f60132044c3ef036d021e00082ab0ded015e285857500ad02161278747060e0642040c131047e072201cc1110071019613d8393103d00b6032802c80fb185c30a81630b46019a02ec71f03be1bd2016c2770059013e0c281ea80970ea406b8183009a0b9c192400389c2000c018403382b6056404340198002093c00c824b006604dc16240338066093c00c81eb04960a443c684930e16013c3b380770f0a190c25d84730c62030c1d987930a2e128410d80d70e420b140a48757101e1ccc17e85f50bfe012c0ae801e8097128415e82c1098212ec2d885ff0906007c030815b041208ec0434019855a00cc390824f009602dc43682c507520b5c1738033009602dc12781f304521c2c1d484ed05d20c941a0835f00661aac37b804b016e013c3b384bf0eae00641bd83568097012c077404f80ba00cc127804f019607aa027c87d049d006601986ab0dee1d5c26084bf097608e418485a50b5616c42c682090436013c00c834d0ba101de274807380020ab2036c15d00c101661b2814e808f00043cc403381a2011c127803309a62122027c1f3049d012e12780338066093c08e804b0a3500ce04e828f092200ca025c631010a093a023c4cf008b1c642a68778807f024c027403b86da0cb2019c24f023a06ec1954023804e15ca00cc76f0eae03841dd828b0ecd0006270800102d5002e1d08752801301dc3a9400189c200c4044845903f61384018800100071c5429d876480030024000808903f6002c270803109ca139c2838003048605841088243032a093c02583d9037a1c7c36780b3069e06842e581cb0ba600fa001c4e10062141c004800109ca07ec0448195049e002c27384e300461c4c1e18033003202d436785210342189c31288350baa06441f680ab0e3a1c640e58002806713840188211004700cc270803109ca07ec04481950016006429d875501021b6c1e1877080331384018850709ca07ec0448195049e002c271847f0096084c0b2802305da069c41a83c30755002604484e30e36138401884e309ca07ec0ca874100321a9c29d8008803313940fd84e309c200c406c875300160d2400c400189ca07ec04481950016138401884e300b200043a980d90e821c6c35382a300330a7c1ab825d02ca012c19a400180b213940fd8089032a002c270803109ce138c00c8047000204b402287290e1e1cac34e82a304860f0c01d882500f90006272800b03f60654023824f09c2))) (q (q (ReplayFast.packedGroup 5 0xc6c02b4015821a0884405400980e613b403984eb00420022008c00b09d6005a004c077000601cc04280970a3a002c00883d901da009427580a1049e13d430b85eb0372185431d85a30172016430a863b0c2e172c00480150dde1dd405f87e100f900561f6874e802301cc2758077000601cc0ff80970a3a002c05c82ed010a093c05084f50c2e18542f585c908d2006400885730a161e2c2a6871c8023028401781a1034a0ed400d86f0801f002c2344003802200e401a8073012e002c00183f5060e01dc06480b70a16093c00780270abe180c2c18595014a00042fa80230bd2023401880a3002a02f401680b3014202b42508811105e1f5418c83310055003e03980290302003a00ac07309d601cc2768003015a00a400180b500e6025c00583f5060e02ec05e824f06b211fc109818108e6028c05b80c9001e142c04680270472172c2b985830abe16942e3859500ca007c01f80c500c60bd404c8127025604243eb80950029007e001800b07ea01cc10980b7016611fc05180c9049e025c28583070302003c01385730bd202d404685cb0aea18042fa85d306b211cc05e81af027e01dc05280a10fc20f7c25083f71022007c1fe803702b2043a01ac2130051000e001802d89d601ca001c0030043002c00bc0cd08960d1c43340038006004623f8028800700a4039804509da01cc04b800b042611a41838181001e046c08a835908e6093c008854d08721c7437283ef034e005c2e58573054a1f5c35a85f50c2e171c387826f09ea074404f8373007a0084180849905ae000c0e2402185760ad4227829900b5004603980970016084c23483070302003c08d8115049e0174008861709ea13a405040118f161bd41f780dc801f0d6404b82290a2e184c0be81ed0f72085c128800f0021007624385130fca036c236846b02f61f4c026401584e600740298061072e00540b9400380de000a00cc307072e0c7a009c46f01a205fc135400d8092010c01a807f04f62042005c019007608ac18b884b00e6025c01483a9086608cc069800b06ca0f9402083cf07a2004c0b480d1001a11c2005c03b062e08ac00c8073005210cc11980c30752144c23984ed01da032c27484eb03fe025c10d8291009e0084043800b0176028c04680ad014e029411c850f07da0752005c055018e03b4065804f00be1f7c2f585990c2a06e40d985a30016014410683ed0a9a204405481070e1e1bf4389802d01ad00ee014803b00320ea41b2804b065a0a3420581c6807700a40338493003201cc0ff83a903e610cc275884b0466034c034834106d213a401c80cb010e00ec0f487df0c3618542fb85a30562) (ReplayFast.packedGroup 4 0x12003c1bd0001001601c8005016602ec2a880050002000c0398097018206f423e884b0012001405a80bb00e6030400081bd011a08e423e821b012e009400181ff0342032c059800b07ea0c1c12780b700ee02941f9855f01b2024c30180750065001600283dd0051001603b800300e607fc0428001012e002c12780050e221c5c38d871f060e06f423e842d004a1bf410d84f50346185c2e581910b92166431e871d020a001a002c07309da00a403b800300e607fc0428001012e002c12781bd08fa03b4012821b1096003c2a686f50e1201b4002878b0013121c00e8513028e12bc0bd8012800b1e0c18383f3044a0644178848f099601e436186170b2e049435487df0366108c0f4810502a60dcc01e81990009001e243863f0a2609bc0724001805201cc2768073012e002c00483f5060e028c05d80bd000607fc12780b501960684000845f09d20f6405980a1014a0234012804707da15cc2ba8239043a17a42cb85b3036a20ec103800700e203fc00d859100fd0006039800303fe002405a81a10196025c00583f5060e028c05d824f006202dc064850b00ee029400085730abe16942f485970c0602040038015019e13ac052800b07ea02ec05e800303fe093c0568223001a02ca00bc21d0a1602d40d08307017a02b404c80d90666)) (q (ReplayFast.packedGroup 1 0x40018073012e11f4003884b0012003405a80bb000e023411c8077014a01cc00583f50006032c00281ff012e093c05b83f309d6005a006c0730022) (ReplayFast.packedGroup 0 0xb1c03984ed0052)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223214 : (runProg 6 (evenMask 217) (s2223214,get4 s2223214 0) p2223214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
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
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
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
  intro h64 h96 h120 h122 h123
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223214 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1422 u96 96),Z2579,Z3805⟩,⟨Z460,Z1722,Z2764,Z3986⟩,⟨(R u65 Z824 65),Z2048,(R u57 Z3110 57),Z4081⟩,⟨(R u70 Z1102 70),Z2304,Z3439,Z4153⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1492,Z2630,Z3875⟩,⟨Z552,Z1796,Z2807,Z4022⟩,⟨Z894,Z2141,(R Z3237 u59 59),(R Z4099 u96 96)⟩,⟨(R u57 Z1220 57),Z2361,Z3570,(R u57 Z1220 57)⟩⟩,⟨⟨Z189,Z1540,Z2662,(R Z3932 u120 120)⟩,⟨(R Z628 u69 69),Z1869,(R u57 Z2918 57),Z4042⟩,⟨Z954,Z2223,(R u64 Z3276 64),Z4117⟩,⟨(R (R Z1319 u89 89) u122 122),Z2393,Z3656,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1595,Z2703,Z3964⟩,⟨(R u71 Z714 71),(R u70 Z1944 70),(R u123 (R u121 Z3026 121) 123),Z4062⟩,⟨Z1034,Z2253,Z3331,Z4134⟩,⟨Z1383,(R Z2482 u128 128),Z3739,Z1383⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1451,(R (R Z2589 u113 113) u122 122),Z3835⟩,⟨Z469,Z1730,Z2785,(R Z4007 u120 120)⟩,⟨Z858,(R u57 Z2072 57),(R u57 Z3118 57),(R Z4086 u120 120)⟩,⟨(R u7 Z1130 7),(R (R Z2325 u105 105) u125 125),Z3491,Z4157⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1514,Z2650,Z3906⟩,⟨Z579,Z1820,Z2817,(R Z4028 u120 120)⟩,⟨Z902,(R (R Z2167 u105 105) u122 122),(R (R Z3261 u125 125) u128 128),Z4103⟩,⟨(R u57 Z1231 57),Z2367,Z3577,(R u57 Z1231 57)⟩⟩,⟨⟨(R u70 Z278 70),Z1547,Z2675,Z3937⟩,⟨(R u70 Z661 70),Z1892,(R u57 Z2927 57),Z4047⟩,⟨Z976,Z2227,(R u64 Z3280 64),Z4121⟩,⟨(R Z1344 u59 59),Z2410,Z3708,(R Z1344 u59 59)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u65 Z1670 65),Z2742,Z3968⟩,⟨(R u71 Z723 71),(R u70 Z1951 70),(R u123 (R u121 Z3036 121) 123),Z4066⟩,⟨Z1043,Z2262,Z3341,Z4138⟩,⟨Z1387,(R Z2486 u128 128),Z3775,Z1387⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1468,Z2601,Z3841⟩,⟨Z484,Z1741,Z2796,Z4013⟩,⟨Z868,(R u57 Z2080 57),Z3158,(R Z4091 u96 96)⟩,⟨(R u71 Z1152 71),Z2329,Z3517,Z4161⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1526,Z2654,(R Z3914 u96 96)⟩,⟨Z599,Z1839,Z2847,Z4032⟩,⟨Z916,Z2175,(R u64 Z3268 64),(R Z4109 u120 120)⟩,⟨Z1290,Z2372,Z3591,Z1290⟩⟩,⟨⟨(R u71 Z308 71),Z1576,Z2687,Z3950⟩,⟨(R u70 Z670 70),Z1905,(R u57 Z2949 57),Z4052⟩,⟨Z996,Z2231,(R u64 Z3284 64),Z4125⟩,⟨Z1375,Z2418,Z3716,Z1375⟩⟩,⟨⟨Z431,Z1696,(R (R Z2752 u113 113) u125 125),(R Z3972 u120 120)⟩,⟨(R u71 Z730 71),(R u71 Z1999 71),(R u123 (R u121 Z3041 121) 123),Z4071⟩,⟨Z1057,Z2266,Z3373,Z4145⟩,⟨Z1393,(R u57 Z2496 57),Z3783,Z1393⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z1480 u89 89) u125 125),(R Z2619 u59 59),Z3861⟩,⟨Z526,Z1746,(R Z2802 u120 120),Z4017⟩,⟨Z882,Z2128,(R (R Z3209 u122 122) u125 125),(R Z4095 u96 96)⟩,⟨Z1163,Z2353,Z3564,Z4165⟩⟩,⟨⟨Z161,Z1535,Z2658,Z3926⟩,⟨Z619,Z1850,Z2862,Z4037⟩,⟨Z948,(R Z2194 u59 59),(R u64 Z3272 64),Z4113⟩,⟨Z1295,Z2382,Z3619,Z1295⟩⟩,⟨⟨(R u71 Z312 71),(R Z1584 u96 96),(R Z2694 u120 120),Z3957⟩,⟨(R u70 Z677 70),(R u6 Z1920 6),(R u57 Z2953 57),Z4057⟩,⟨Z1013,Z2237,Z3320,Z4130⟩,⟨Z1379,Z2433,Z3722,Z1379⟩⟩,⟨⟨Z451,Z1707,Z2756,Z3976⟩,⟨Z761,Z2005,(R u123 Z3087 123),Z4075⟩,⟨(R u70 Z1089 70),Z2276,Z3384,(R Z4149 u120 120)⟩,⟨Z1415,Z2541,Z3791,Z1415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1428,Z2583,Z3806⟩,⟨Z463,Z1724,Z2765,(R Z3989 u96 96)⟩,⟨(R (R Z840 u89 89) u113 113),(R Z2060 u120 120),(R u57 Z3111 57),Z4083⟩,⟨(R u70 Z1103 70),Z2317,Z3462,(R Z4154 u120 120)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1493,Z2647,Z3881⟩,⟨Z570,Z1797,Z2808,Z4024⟩,⟨Z897,Z2161,(R u123 Z3255 123),(R Z4100 u96 96)⟩,⟨(R u57 Z1223 57),Z2363,Z3572,(R u57 Z1223 57)⟩⟩,⟨⟨Z190,Z1541,Z2664,Z3933⟩,⟨Z633,(R Z1875 u5 5),(R u57 Z2924 57),(R Z4044 u120 120)⟩,⟨Z961,Z2224,(R u64 Z3277 64),Z4118⟩,⟨(R (R Z1320 u89 89) u122 122),Z2394,Z3658,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1608,Z2721,Z3965⟩,⟨(R u71 Z717 71),(R u70 Z1947 70),(R u123 (R u121 Z3027 121) 123),Z4063⟩,⟨Z1037,Z2255,Z3335,Z4135⟩,⟨Z1384,Z2483,Z3749,Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1456,(R (R Z2591 u113 113) u122 122),Z3837⟩,⟨Z472,Z1731,Z2786,(R Z4008 u120 120)⟩,⟨Z860,(R u57 Z2074 57),(R u57 Z3122 57),Z4087⟩,⟨(R u71 Z1142 71),(R Z2326 u125 125),Z3500,(R Z4158 u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1516,Z2651,Z3908⟩,⟨Z580,Z1824,Z2818,Z4029⟩,⟨Z903,(R (R Z2168 u105 105) u122 122),(R u64 Z3265 64),Z4104⟩,⟨(R u57 Z1232 57),Z2368,Z3578,(R u57 Z1232 57)⟩⟩,⟨⟨(R u70 Z279 70),Z1571,Z2676,Z3938⟩,⟨(R u70 Z664 70),Z1895,(R (R u57 Z2929 57) u59 59),Z4048⟩,⟨Z977,Z2228,(R u64 Z3281 64),Z4122⟩,⟨(R Z1345 u59 59),Z2411,Z3712,(R Z1345 u59 59)⟩⟩,⟨⟨(R u65 Z399 65),(R u65 Z1673 65),(R (R Z2747 u113 113) u125 125),Z3969⟩,⟨(R u71 Z726 71),(R u7 Z1974 7),(R u123 (R u121 Z3037 121) 123),Z4067⟩,⟨Z1048,Z2263,Z3351,Z4139⟩,⟨Z1388,(R Z2487 u128 128),Z3776,Z1388⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1476 u89 89) u125 125),(R Z2615 u59 59),Z3854⟩,⟨Z487,Z1742,Z2797,Z4014⟩,⟨Z873,(R u57 Z2081 57),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z4092 u96 96)⟩,⟨(R u71 Z1153 71),Z2334,Z3524,(R Z4162 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1528 u96 96),Z2655,Z3921⟩,⟨Z610,Z1846,(R Z2853 u120 120),Z4033⟩,⟨Z921,Z2177,(R u64 Z3269 64),Z4110⟩,⟨Z1291,Z2374,Z3593,Z1291⟩⟩,⟨⟨(R u71 Z309 71),(R Z1581 u96 96),Z2688,(R Z3953 u96 96)⟩,⟨(R u70 Z673 70),(R u6 Z1912 6),(R u57 Z2950 57),Z4053⟩,⟨Z1000,Z2232,Z3317,Z4126⟩,⟨Z1376,Z2421,Z3718,Z1376⟩⟩,⟨⟨Z437,Z1701,Z2753,Z3973⟩,⟨(R u71 Z732 71),(R u71 Z2000 71),Z3052,Z4072⟩,⟨(R u6 Z1063 6),Z2267,Z3375,Z4146⟩,⟨Z1394,(R u57 Z2499 57),Z3784,Z1394⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1481,(R Z2620 u59 59),Z3862⟩,⟨Z527,Z1748,(R Z2803 u120 120),(R Z4019 u96 96)⟩,⟨Z886,Z2130,(R (R Z3210 u122 122) u128 128),(R Z4096 u96 96)⟩,⟨Z1174,Z2356,Z3566,Z4166⟩⟩,⟨⟨Z163,Z1537,Z2659,Z3927⟩,⟨Z622,Z1851,(R u57 Z2915 57),Z4038⟩,⟨Z949,(R Z2195 u59 59),(R u64 Z3273 64),Z4114⟩,⟨Z1312,Z2383,Z3620,Z1312⟩⟩,⟨⟨(R u71 Z313 71),(R Z1585 u96 96),(R Z2696 u120 120),Z3959⟩,⟨(R u70 Z679 70),(R u70 Z1938 70),(R u57 Z2954 57),(R Z4059 u120 120)⟩,⟨Z1019,Z2242,Z3321,Z4131⟩,⟨Z1380,Z2434,Z3724,Z1380⟩⟩,⟨⟨Z454,Z1710,Z2757,Z3977⟩,⟨Z778,Z2011,(R u123 Z3088 123),Z4076⟩,⟨(R u70 Z1091 70),Z2291,Z3385,Z4150⟩,⟨Z1416,Z2562,Z3792,Z1416⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1449,Z2586,Z3830⟩,⟨Z466,Z1725,Z2766,(R Z3990 u96 96)⟩,⟨Z845,(R u57 Z2067 57),(R u57 Z3116 57),Z4084⟩,⟨Z1105,(R (R Z2323 u105 105) u125 125),Z3469,Z4155⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1494,Z2648,Z3882⟩,⟨Z575,Z1798,Z2811,Z4025⟩,⟨Z898,(R (R Z2164 u105 105) u122 122),(R u123 Z3256 123),(R Z4101 u96 96)⟩,⟨(R u57 Z1226 57),Z2365,Z3574,(R u57 Z1226 57)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1545,Z2665,Z3934⟩,⟨(R u6 Z635 6),Z1880,(R u57 Z2925 57),Z4045⟩,⟨Z973,Z2225,(R u64 Z3278 64),(R Z4119 u120 120)⟩,⟨(R Z1321 u122 122),Z2395,Z3665,(R Z1321 u122 122)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u1 Z1644 1),Z2722,Z3966⟩,⟨(R u71 Z720 71),(R u70 Z1949 70),(R u123 (R u121 Z3028 121) 123),(R Z4064 u96 96)⟩,⟨Z1039,Z2260,Z3337,(R Z4136 u120 120)⟩,⟨Z1385,(R Z2484 u128 128),Z3756,Z1385⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1457,(R (R Z2592 u113 113) u122 122),Z3839⟩,⟨Z474,Z1733,Z2787,Z4009⟩,⟨Z863,(R u57 Z2076 57),(R u57 Z3123 57),Z4089⟩,⟨(R u71 Z1144 71),(R (R Z2327 u105 105) u125 125),Z3512,Z4159⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1517,Z2652,Z3910⟩,⟨Z590,Z1828,Z2819,Z4030⟩,⟨Z907,(R Z2169 u122 122),(R u64 Z3266 64),Z4106⟩,⟨(R u57 Z1235 57),Z2369,Z3579,(R u57 Z1235 57)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1573,Z2681,Z3946⟩,⟨(R u70 Z667 70),(R Z1900 u69 69),(R u57 Z2947 57),Z4049⟩,⟨Z984,Z2229,(R u64 Z3282 64),Z4123⟩,⟨(R Z1346 u59 59),Z2412,Z3713,(R Z1346 u59 59)⟩⟩,⟨⟨(R u65 Z405 65),(R (R Z1687 u105 105) u113 113),(R (R Z2748 u113 113) u125 125),Z3970⟩,⟨(R u71 Z727 71),(R u71 Z1988 71),(R u123 (R u121 Z3038 121) 123),Z4068⟩,⟨(R Z1051 u69 69),Z2264,Z3353,(R Z4143 u120 120)⟩,⟨Z1390,(R u57 Z2490 57),Z3780,Z1390⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1477 u89 89) u125 125),(R Z2616 u59 59),Z3858⟩,⟨Z490,Z1743,(R Z2800 u120 120),Z4015⟩,⟨Z878,Z2117,(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z4093 u96 96)⟩,⟨(R u71 Z1156 71),Z2335,Z3531,(R Z4163 u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1533 u96 96),Z2656,Z3924⟩,⟨Z613,Z1847,(R Z2854 u120 120),(R Z4035 u96 96)⟩,⟨Z926,(R Z2191 u59 59),(R u64 Z3270 64),Z4111⟩,⟨Z1292,Z2377,Z3613,Z1292⟩⟩,⟨⟨(R u71 Z310 71),(R Z1582 u96 96),Z2689,(R Z3954 u96 96)⟩,⟨(R u70 Z674 70),(R u6 Z1914 6),(R u57 Z2951 57),Z4054⟩,⟨Z1001,Z2233,Z3318,(R Z4128 u120 120)⟩,⟨Z1377,Z2422,Z3719,Z1377⟩⟩,⟨⟨Z440,Z1704,Z2754,Z3974⟩,⟨Z739,(R u71 Z2002 71),(R Z3076 u59 59),(R Z4073 u120 120)⟩,⟨(R u6 Z1076 6),Z2268,Z3380,Z4147⟩,⟨Z1410,(R u57 Z2502 57),Z3786,Z1410⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1482,(R u123 Z2625 123),Z3866⟩,⟨Z550,Z1754,(R Z2805 u120 120),Z4020⟩,⟨Z889,Z2138,Z3211,(R Z4097 u96 96)⟩,⟨Z1181,Z2358,Z3568,Z4167⟩⟩,⟨⟨Z187,Z1538,Z2660,Z3928⟩,⟨Z625,Z1860,(R u57 Z2916 57),Z4039⟩,⟨Z950,(R Z2196 u59 59),(R u64 Z3274 64),Z4115⟩,⟨(R (R Z1317 u89 89) u122 122),Z2385,Z3641,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1586,(R Z2698 u120 120),Z3961⟩,⟨(R u7 Z691 7),(R u70 Z1940 70),(R u57 Z2955 57),Z4060⟩,⟨Z1022,Z2243,Z3325,Z4132⟩,⟨Z1381,Z2435,Z3735,Z1381⟩⟩,⟨⟨Z457,Z1716,Z2758,Z3978⟩,⟨(R Z786 u96 96),Z2028,(R (R Z3104 u122 122) u128 128),(R Z4077 u96 96)⟩,⟨(R u70 Z1093 70),Z2297,Z3433,Z4151⟩,⟨Z1417,Z2563,Z3801,Z1417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1450,(R (R Z2588 u113 113) u122 122),Z3833⟩,⟨Z468,Z1727,Z2784,Z4000⟩,⟨Z854,(R u57 Z2070 57),(R u57 Z3117 57),Z4085⟩,⟨(R u7 Z1129 7),(R Z2324 u105 105),Z3488,Z4156⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1512,Z2649,Z3883⟩,⟨Z577,Z1799,Z2813,Z4026⟩,⟨Z900,(R (R Z2166 u105 105) u122 122),Z3257,Z4102⟩,⟨(R u57 Z1229 57),Z2366,Z3575,(R u57 Z1229 57)⟩⟩,⟨⟨(R u70 Z277 70),Z1546,Z2666,Z3936⟩,⟨(R u6 Z651 6),Z1886,(R u57 Z2926 57),Z4046⟩,⟨Z975,Z2226,(R u64 Z3279 64),Z4120⟩,⟨Z1322,Z2409,Z3707,Z1322⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u1 Z1647 1),Z2725,Z3967⟩,⟨(R u71 Z721 71),(R u70 Z1950 70),(R u123 (R u121 Z3029 121) 123),Z4065⟩,⟨Z1041,Z2261,Z3339,Z4137⟩,⟨Z1386,(R Z2485 u128 128),Z3763,Z1386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1462,Z2594,Z3840⟩,⟨Z481,Z1736,Z2788,Z4010⟩,⟨Z866,(R u57 Z2078 57),(R u57 Z3124 57),(R Z4090 u96 96)⟩,⟨(R u71 Z1150 71),(R (R Z2328 u105 105) u125 125),Z3515,Z4160⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1525,Z2653,(R Z3913 u96 96)⟩,⟨Z596,Z1837,Z2846,Z4031⟩,⟨Z913,Z2170,(R u64 Z3267 64),Z4107⟩,⟨Z1269,Z2371,Z3589,Z1269⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1575,Z2683,Z3948⟩,⟨(R u70 Z668 70),(R Z1901 u69 69),(R u57 Z2948 57),(R Z4050 u96 96)⟩,⟨Z987,Z2230,(R u64 Z3283 64),Z4124⟩,⟨(R Z1347 u59 59),Z2416,Z3715,(R Z1347 u59 59)⟩⟩,⟨⟨Z421,Z1693,(R (R Z2751 u113 113) u125 125),(R Z3971 u120 120)⟩,⟨(R u71 Z729 71),(R u71 Z1993 71),(R u123 (R u121 Z3039 121) 123),Z4070⟩,⟨(R Z1053 u69 69),Z2265,Z3372,Z4144⟩,⟨Z1392,(R u57 Z2493 57),Z3782,Z1392⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z1479 u89 89) u125 125),(R Z2618 u59 59),Z3859⟩,⟨Z493,Z1744,(R Z2801 u120 120),Z4016⟩,⟨Z880,Z2126,(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z4094 u96 96)⟩,⟨Z1158,Z2336,Z3563,(R Z4164 u120 120)⟩⟩,⟨⟨Z141,Z1534,Z2657,Z3925⟩,⟨Z616,Z1849,(R Z2857 u120 120),Z4036⟩,⟨Z939,(R Z2193 u59 59),(R u64 Z3271 64),Z4112⟩,⟨Z1293,Z2380,Z3615,Z1293⟩⟩,⟨⟨(R u71 Z311 71),(R Z1583 u96 96),Z2693,Z3955⟩,⟨(R u70 Z676 70),(R u6 Z1918 6),(R u57 Z2952 57),Z4056⟩,⟨Z1003,Z2235,Z3319,Z4129⟩,⟨Z1378,Z2424,Z3721,Z1378⟩⟩,⟨⟨Z450,Z1705,Z2755,Z3975⟩,⟨Z745,(R u71 Z2004 71),(R u123 Z3086 123),Z4074⟩,⟨Z1079,Z2269,Z3382,Z4148⟩,⟨Z1411,(R u57 Z2503 57),Z3789,Z1411⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1483,Z2627,Z3868⟩,⟨Z551,Z1763,Z2806,Z4021⟩,⟨Z892,Z2140,(R u64 Z3220 64),(R (R Z4098 u96 96) u120 120)⟩,⟨(R (R Z1215 u96 96) u120 120),Z2359,Z3569,(R (R Z1215 u96 96) u120 120)⟩⟩,⟨⟨Z188,Z1539,Z2661,Z3930⟩,⟨(R Z627 u69 69),Z1866,(R u57 Z2917 57),Z4041⟩,⟨Z951,(R Z2218 u105 105),(R u64 Z3275 64),Z4116⟩,⟨(R (R Z1318 u89 89) u122 122),Z2388,Z3652,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1590,Z2700,Z3963⟩,⟨Z709,(R u70 Z1941 70),(R u57 Z2956 57),Z4061⟩,⟨(R Z1027 u5 5),Z2250,Z3327,Z4133⟩,⟨Z1382,Z2437,Z3737,Z1382⟩⟩,⟨⟨Z459,Z1721,Z2760,Z3984⟩,⟨(R u1 Z798 1),Z2042,(R u57 Z3106 57),Z4080⟩,⟨(R u70 Z1100 70),Z2299,Z3437,Z4152⟩,⟨Z1421,Z2565,Z3803,Z1421⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223214 ok2223214)
