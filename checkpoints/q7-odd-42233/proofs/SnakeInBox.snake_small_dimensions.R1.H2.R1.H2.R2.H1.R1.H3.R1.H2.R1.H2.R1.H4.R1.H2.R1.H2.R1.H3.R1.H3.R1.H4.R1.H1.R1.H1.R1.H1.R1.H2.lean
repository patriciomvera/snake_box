import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2223612 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3391845) (lf 286725) (lf 286725)) (lf 7315365933) (lf 8707854109071898132676) (lf 136905372803273)) (node (node (lf 1695919) (lf 15301910628) (lf 1695919) (lf 1695919)) (lf 103915996881045) (lf 103367511432038939215151174) (lf 111225898279995991998988336)) (node (node (lf 7969714099905612644488) (lf 16107315312) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16980091061) (lf 16980386013) (lf 2072701)) (node (node (lf 55528894275619) (lf 131955757547606) (lf 55528894275619) (lf 55528894275619)) (lf 118211393167559) (lf 130307766132901) (lf 3293453))) (node (node (node (lf 303109) (lf 3457393) (lf 303109) (lf 303109)) (lf 4228243499) (lf 14966972615) (lf 1941613)) (node (node (lf 945840594210685075) (lf 11275395112) (lf 945840594210685075) (lf 945840594210685075)) (lf 66524279119913) (lf 48934106505241) (lf 9445818464106941382832)) (node (node (lf 10805813403) (lf 138548666662936) (lf 10805813403) (lf 10805813403)) (lf 96718788228421268019740704) (lf 15101321375) (lf 2097390)) (node (node (lf 6641602578041397330052) (lf 126459138850916) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 99135754527523827993837576) (lf 128108608643239) (lf 3211559))) (node (node (node (lf 79791760533807327459983364) (lf 3375485) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 62126769446953) (lf 8855446076609906933904) (lf 68726792429613)) (node (node (lf 47830433718291) (lf 15436144742) (lf 47830433718291) (lf 47830433718291)) (lf 106115288703145) (lf 14564270233) (lf 111830139851395718072385586)) (node (node (lf 10671579287) (lf 119858847760436) (lf 10671579287) (lf 10671579287)) (lf 14161584323) (lf 9445746397716005191840) (lf 17249018049)) (node (lf 127005338427555) (lf 8560226109437932765320) (lf 66528037642343) (lf 3391797))) (node (node (node (lf 1679517) (lf 10201636888) (lf 1679517) (lf 1679517)) (lf 8855301943827363070096) (lf 14832836819) (lf 62129856929839)) (node (node (lf 84628054252196339615170568) (lf 12886089792) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1548349) (lf 999920078253867210) (lf 113643749955258445950812216)) (node (node (lf 8265006124671490523280) (lf 136352327729216) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 125907840344261) (lf 15504007363) (lf 3219847)) (node (lf 128104984289447) (lf 7315497035) (lf 132506789404901) (lf 3342663)))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 1335429) (lf 1335429)) (lf 15906218155) (lf 7449747535) (lf 9150666052579048063176)) (node (node (lf 270353) (lf 1089642) (lf 270353) (lf 270353)) (lf 101167217803412) (lf 103367511432038389123694614) (lf 141303419363565)) (node (node (lf 1269787) (lf 16912621692) (lf 1269787) (lf 1269787)) (lf 106115557138589) (lf 16980353229) (lf 114852565098911132447113276)) (node (node (lf 88255274378863047984037892) (lf 125358956118106) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 127007486173379) (lf 1062977070778040484) (lf 3244303))) (node (node (node (lf 1351813) (lf 3391859) (lf 1351813) (lf 1351813)) (lf 11879702695) (lf 62127843418185) (lf 62129722712109)) (node (node (lf 10182728842672787832836) (lf 12886007872) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 66524816023577) (lf 14564384969) (lf 958563)) (node (node (lf 10805813397) (lf 117659019165736) (lf 10805813397) (lf 10805813397)) (lf 869298094524989600) (lf 14967038159) (lf 1949918)) (node (node (lf 1368103) (lf 138553766936676) (lf 1368103) (lf 1368103)) (lf 119310502125765) (lf 131407143526567) (lf 3408169))) (node (node (node (lf 7379454313395251101828) (lf 3473789) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 106114751783085) (lf 5839151123) (lf 132507057823917)) (node (node (lf 118208171548823) (lf 16107233392) (lf 118208171548823) (lf 118208171548823)) (lf 136901614280857) (lf 136903761928345) (lf 8121131109)) (node (node (lf 35736342732825) (lf 12080463924) (lf 35736342732825) (lf 35736342732825)) (lf 15235342531) (lf 1859683) (lf 141304224751857)) (node (lf 1384489) (lf 1663051) (lf 66527500754985) (lf 3277117))) (node (node (node (lf 385041) (lf 12080685108) (lf 385041) (lf 385041)) (lf 33538930286643) (lf 14161584277) (lf 132507192058031)) (node (node (lf 101715094462613) (lf 14362484822) (lf 101715094462613) (lf 101715094462613)) (lf 68723839311917) (lf 999919527894007962) (lf 141303956185305)) (node (node (lf 2886000675) (lf 15034024008) (lf 2886000675) (lf 2886000675)) (lf 1630279) (lf 57731139018789) (lf 3416479)) (node (lf 8560118005452542083208) (lf 7315497029) (lf 136905372803303) (lf 3162443)))) (node (node (node (node (lf 1597575) (lf 3506535) (lf 1597575) (lf 1597575)) (lf 12684992677) (lf 7449862223) (lf 9150666052579047833768)) (node (node (lf 1319057) (lf 16644087928) (lf 1319057) (lf 1319057)) (lf 12349390998) (lf 122609976631447) (lf 132507192074449)) (node (node (lf 14698143899) (lf 117657945423896) (lf 14698143899) (lf 14698143899)) (lf 139100905971885) (lf 52232909938767) (lf 141304224522429)) (node (node (lf 125905424130211) (lf 136354072559706) (lf 125905424130211) (lf 125905424130211)) (lf 8486430125394151096454) (lf 1892455) (lf 3277077))) (node (node (node (lf 319495) (lf 3408249) (lf 319495) (lf 319495)) (lf 16040452263) (lf 132506252353743) (lf 68726792478797)) (node (node (lf 10537312403) (lf 14362402902) (lf 10537312403) (lf 10537312403)) (lf 12416622745) (lf 123709622509721) (lf 974947)) (node (node (lf 14832345237) (lf 126455112319016) (lf 14832345237) (lf 14832345237)) (lf 1153027619828400288) (lf 141302345490653) (lf 70926889525313)) (node (node (lf 10847144907794593103878) (lf 138553901154406) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 114912455614601) (lf 1044962122311188646) (lf 3522857))) (node (node (node (lf 9887797121271134814212) (lf 1105925) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 132504104607919) (lf 1794259) (lf 139104127590573)) (node (node (lf 14429708439) (lf 16912539772) (lf 14429708439) (lf 14429708439)) (lf 136901614182553) (lf 104576584825608357357961242) (lf 7852564533)) (node (node (lf 106113677910169) (lf 109964048269376) (lf 106113677910169) (lf 106113677910169)) (lf 55530236715075) (lf 6778806307) (lf 141304224555201)) (node (lf 89464347790445215167578120) (lf 120410282221763) (lf 62129454227497) (lf 3326271))) (node (node (node (lf 1302673) (lf 13422862408) (lf 1302673) (lf 1302673)) (lf 93089501971846011145191444) (lf 14832672917) (lf 16040911023)) (node (node (lf 101715094462601) (lf 1835153) (lf 101715094462601) (lf 101715094462601)) (lf 11658630518499183001628) (lf 1567303803656044572) (lf 140754200363224)) (node (node (lf 15235063971) (lf 131954818023496) (lf 15235063971) (lf 15235063971)) (lf 56630151028807) (lf 107598678058756990325784612) (lf 3547567)) (node (lf 1342097980676988962) (lf 14832738507) (lf 136904835915945) (lf 3408215)))) (node (node (node (node (lf 873787397950718084) (lf 3342701) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433647) (lf 16040730831) (lf 109411845445267746617638954)) (node (node (lf 10403094675) (lf 1187975) (lf 10403094675) (lf 10403094675)) (lf 35737953542185) (lf 972895731106496662) (lf 9445818464107210014928)) (node (node (lf 2214830101) (lf 126454038577176) (lf 2214830101) (lf 2214830101)) (lf 1581121) (lf 123710025162959) (lf 1153060608667254972)) (node (node (lf 99517413531813) (lf 1835114) (lf 99517413531813) (lf 99517413531813)) (lf 44535120453701) (lf 108203214755541699262988326) (lf 3522841))) (node (node (node (lf 1368199) (lf 3506553) (lf 1368199) (lf 1368199)) (lf 62125695688745) (lf 132506252353737) (lf 62129722662957)) (node (node (lf 12147957909) (lf 1835143) (lf 12147957909) (lf 12147957909)) (lf 16711688377) (lf 15101272265) (lf 1007667)) (node (node (lf 6375596055) (lf 138549740404776) (lf 6375596055) (lf 6375596055)) (lf 5033730115) (lf 141302345474265) (lf 17249050849)) (node (node (lf 11745435815) (lf 136355548954736) (lf 11745435815) (lf 11745435815)) (lf 128107668906181) (lf 62129454243941) (lf 3211569))) (node (node (node (lf 1286277) (lf 1187845) (lf 1286277) (lf 1286277)) (lf 132504104607913) (lf 14430134467) (lf 1135039063399170220)) (node (node (lf 18143619751945) (lf 11275477032) (lf 18143619751945) (lf 18143619751945)) (lf 1540250) (lf 121510733373595) (lf 2039929)) (node (node (lf 123708011454617) (lf 125357211287616) (lf 123708011454617) (lf 123708011454617)) (lf 13490495683) (lf 7181459523) (lf 9482761497348356702400)) (node (lf 97318121824421) (lf 119860593516738) (lf 66528037642313) (lf 3547567))) (node (node (node (lf 1433735) (lf 14630821978) (lf 1433735) (lf 1433735)) (lf 93091568025198314593222676) (lf 118761350267028) (lf 70926084202577)) (node (node (lf 101715094446217) (lf 15436226662) (lf 101715094446217) (lf 101715094446217)) (lf 12953559197) (lf 14832853149) (lf 1153058409375531192)) (node (node (lf 1017906985415508131) (lf 15034138710) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 98531217785703672605851654) (lf 128108474425541) (lf 3178765)) (node (lf 95669055742114) (lf 15906513101) (lf 132506789388457) (lf 3277149))))) (node (node (node (node (node (lf 548899) (lf 3424613) (lf 548899) (lf 548899)) (lf 11879686315) (lf 5436465227) (lf 136905372803241)) (node (node (lf 927837191354318982) (lf 15435874309) (lf 927837191354318982) (lf 927837191354318982)) (lf 846777897163456660) (lf 103367511432038939215151126) (lf 111225898279995991730552880)) (node (node (lf 7969822186296669536392) (lf 16643981329) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16980091053) (lf 15101304989) (lf 114852675792889672658419804)) (node (node (lf 55528357437477) (lf 136353804124246) (lf 55528357437477) (lf 55528357437477)) (lf 127007486189767) (lf 128108474179749) (lf 3326221))) (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (lf 4228243495) (lf 16040714439) (lf 62129722712165)) (node (node (lf 1220629) (lf 12080021511) (lf 1220629) (lf 1220629)) (lf 66524279119897) (lf 66526426882073) (lf 9445818463007429755056)) (node (node (lf 10537361557) (lf 98967321215016) (lf 10537361557) (lf 10537361557)) (lf 96718788228420168508112928) (lf 14967070935) (lf 2097374)) (node (node (lf 8412490009117514285188) (lf 15301689444) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 99135754527527676485877768) (lf 131407277777095) (lf 3227943))) (node (node (node (lf 110512261243017) (lf 3391869) (lf 110512261243017) (lf 110512261243017)) (lf 91880723694654925561987088) (lf 1728595) (lf 110016824868412175078228012)) (node (node (lf 47830836387863) (lf 868359) (lf 47830836387863) (lf 47830836387863)) (lf 106115288703129) (lf 16711884953) (lf 1859795)) (node (node (lf 14966579355) (lf 15033860148) (lf 14966579355) (lf 14966579355)) (lf 15235326147) (lf 9445746397716005126304) (lf 17248952545)) (node (lf 15503515811) (lf 8560262138234951729288) (lf 62129454243913) (lf 3424565))) (node (node (node (lf 1679533) (lf 11274616837) (lf 1679533) (lf 1679533)) (lf 3557187619) (lf 14564352197) (lf 62129856897071)) (node (node (lf 84628054252200188107210760) (lf 13422362641) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35738221977645) (lf 999920078253867162) (lf 113643491687329514818043960)) (node (node (lf 1335331) (lf 138551351017536) (lf 1335331) (lf 1335331)) (lf 15369576645) (lf 15504007331) (lf 3227907)) (node (lf 128105521160359) (lf 5436448837) (lf 136904835916005) (lf 3457353)))) (node (node (node (node (lf 1597573) (lf 3408231) (lf 1597573) (lf 1597573)) (lf 11879686309) (lf 5302214727) (lf 9150666052579048063144)) (node (node (lf 401425) (lf 16107044869) (lf 401425) (lf 401425)) (lf 103366241058964) (lf 119311441748119) (lf 132507192107217)) (node (node (lf 10671595675) (lf 92369177608216) (lf 10671595675) (lf 10671595675)) (lf 139101174472885) (lf 16980353181) (lf 114852675792886373586534460)) (node (node (lf 88255274414894044026257412) (lf 126458467762266) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 127008023044291) (lf 1044961022799544484) (lf 3260687))) (node (node (node (lf 1613957) (lf 3473779) (lf 1613957) (lf 1613957)) (lf 16040468655) (lf 12396576851988690042896) (lf 68726792478821)) (node (node (lf 99516071190675) (lf 13422362631) (lf 99516071190675) (lf 99516071190675)) (lf 66524279021593) (lf 16711885015) (lf 958547)) (node (node (lf 12684894365) (lf 119858042454056) (lf 12684894365) (lf 12684894365)) (lf 1153027620096901296) (lf 14967038111) (lf 2105473)) (node (node (lf 56627600613411) (lf 15435907174) (lf 56627600613411) (lf 56627600613411)) (lf 128106595147973) (lf 131407143297191) (lf 3424553))) (node (node (node (lf 237585) (lf 3539325) (lf 237585) (lf 237585)) (lf 132503030849709) (lf 6107586627) (lf 139104396091597)) (node (node (lf 14429659287) (lf 16643981319) (lf 14429659287) (lf 14429659287)) (lf 106115288604825) (lf 9150593986187843141784) (lf 8121131061)) (node (node (lf 10625473221738958618640) (lf 131953475846196) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 15235375299) (lf 6913040483) (lf 141304224751809)) (node (lf 26940786663433) (lf 58829979639883) (lf 57731273269289) (lf 3309885))) (node (node (node (lf 647185) (lf 12885426181) (lf 647185) (lf 647185)) (lf 31339638579237) (lf 14832836805) (lf 16175194319)) (node (node (lf 119307280507029) (lf 14630469649) (lf 119307280507029) (lf 119307280507029)) (lf 68723839311901) (lf 1810525) (lf 141303956185273)) (node (node (lf 3422871587) (lf 125357748158536) (lf 3422871587) (lf 3422871587)) (lf 47833655337027) (lf 107598678076773038304280644) (lf 3449251)) (node (lf 8560118009301034123400) (lf 7315628109) (lf 132506789404873) (lf 3178833)))) (node (node (node (node (lf 1335443) (lf 3359083) (lf 1335443) (lf 1335443)) (lf 15906218149) (lf 14027448523) (lf 9150666052578913616040)) (node (node (lf 1450129) (lf 16912449541) (lf 1450129) (lf 1450129)) (lf 12349390998) (lf 122609976533143) (lf 141303419347177)) (node (node (lf 14698111123) (lf 119856968712216) (lf 14698111123) (lf 14698111123)) (lf 139100905971869) (lf 52232909938719) (lf 140754468831452)) (node (node (lf 99517413499043) (lf 138553095848026) (lf 99517413499043) (lf 99517413499043)) (lf 8486466157489772093574) (lf 108203214782563847118798918) (lf 3375385))) (node (node (node (lf 581639) (lf 3424633) (lf 581639) (lf 581639)) (lf 1071953480082866342) (lf 123709085556937) (lf 68726792478765)) (node (node (lf 12147925139) (lf 14630469639) (lf 12147925139) (lf 12147925139)) (lf 16711622837) (lf 136903762043081) (lf 974899)) (node (node (lf 14832607389) (lf 11275157544) (lf 14832607389) (lf 14832607389)) (lf 9445602263833815416992) (lf 141302345490649) (lf 70926621089857)) (node (node (lf 96218610196643) (lf 16107044970) (lf 96218610196643) (lf 96218610196643)) (lf 119310502125705) (lf 1071984270166769830) (lf 3162411))) (node (node (node (lf 1286289) (lf 1089543) (lf 1286289) (lf 1286289)) (lf 106114751766697) (lf 1728707) (lf 1135039063399366860)) (node (node (lf 7895918115861830975622) (lf 10200743953) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 9150449853405299277976) (lf 122610379350219) (lf 8121147495)) (node (node (lf 123708011454623) (lf 117660629778496) (lf 123708011454623) (lf 123708011454623)) (lf 55530505183301) (lf 7181492323) (lf 141303956250817)) (node (lf 89464347826474012186542088) (lf 120410416439491) (lf 66527500738633) (lf 3350935))) (node (node (node (lf 1433745) (lf 14362001413) (lf 1433745) (lf 1433745)) (lf 93091568025198314593337380) (lf 120960776290500) (lf 1080995317645164718)) (node (node (lf 119309428007063) (lf 15301640209) (lf 119309428007063) (lf 119309428007063)) (lf 11658900736126696652828) (lf 15101305051) (lf 140754200363192)) (node (node (lf 11476983971) (lf 136352864600136) (lf 11476983971) (lf 11476983971)) (lf 56630687899719) (lf 107598678076771388835266596) (lf 3383707)) (node (lf 11745468587) (lf 15906480331) (lf 128108608430249) (lf 3473751)))) (node (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (lf 3288719403) (lf 13893198023) (lf 109412288176133265261412394)) (node (node (lf 10403111059) (lf 10200743943) (lf 10403111059) (lf 10403111059)) (lf 35737953542169) (lf 999917328870719638) (lf 9445818464107210014896)) (node (node (lf 6241394717) (lf 10201415704) (lf 6241394717) (lf 6241394717)) (lf 35738221944865) (lf 15101321431) (lf 139104060407996)) (node (node (lf 125905692598437) (lf 16107962480) (lf 125905692598437) (lf 125905692598437)) (lf 40136939708425) (lf 108203214782563847118569510) (lf 3277089))) (node (node (node (lf 1630343) (lf 3539321) (lf 1630343) (lf 1630343)) (lf 62126769446959) (lf 8265082710607389065360) (lf 68727060930637)) (node (node (lf 12147990677) (lf 15301640199) (lf 12147990677) (lf 12147990677)) (lf 12416524441) (lf 16711950553) (lf 811091)) (node (node (lf 10805829787) (lf 105565196386356) (lf 10805829787) (lf 10805829787)) (lf 5033746499) (lf 141302345474209) (lf 17249050817)) (node (node (lf 127005338443943) (lf 138554572243056) (lf 127005338443943) (lf 127005338443943)) (lf 128106595131529) (lf 66527500755045) (lf 3260721))) (node (node (node (lf 1417349) (lf 1089553) (lf 1417349) (lf 1417349)) (lf 7084346957107568115856) (lf 14430134419) (lf 1135037413527748780)) (node (node (lf 48930482233365) (lf 12080021521) (lf 48930482233365) (lf 48930482233365)) (lf 12617859226) (lf 122610245066907) (lf 70926621024345)) (node (node (lf 7084274890716363292816) (lf 126456722931776) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 13758931139) (lf 15504023779) (lf 3162371)) (node (lf 101716168335525) (lf 1679437) (lf 66528037642281) (lf 3178821))) (node (node (node (lf 1695879) (lf 1835013) (lf 1695879) (lf 1695879)) (lf 103916265447589) (lf 120960373522580) (lf 111225898279995991999184976)) (node (node (lf 119307280490633) (lf 868369) (lf 119307280490633) (lf 119307280490633)) (lf 16980123837) (lf 139103053766861) (lf 8389615723)) (node (node (lf 1351717) (lf 125358687682646) (lf 1351717) (lf 1351717)) (lf 113812943986883) (lf 130307497681093) (lf 3195149)) (node (lf 1417261) (lf 14832738501) (lf 136904835899593) (lf 3318163))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457381) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11611234469) (lf 5436465223) (lf 132506789159081)) (node (node (lf 1187857) (lf 15436128358) (lf 1187857) (lf 1187857)) (lf 103366442524836) (lf 103367511405016791359471638) (lf 111225898279994892218925104)) (node (node (lf 7969822190145161576584) (lf 16644186232) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16980091037) (lf 139103322218701) (lf 114852675792889672658419772)) (node (node (lf 55528894308389) (lf 138552827412566) (lf 55528894308389) (lf 55528894308389)) (lf 127008023060679) (lf 130307497435301) (lf 3162383))) (node (node (node (lf 1122437) (lf 3539313) (lf 1122437) (lf 1122437)) (lf 7449468967) (lf 16040845519) (lf 68727060930667)) (node (node (lf 29138736029715) (lf 12080701492) (lf 29138736029715) (lf 29138736029715)) (lf 35737953443865) (lf 66526426767385) (lf 974965)) (node (node (lf 12684861595) (lf 105564391079976) (lf 12684861595) (lf 12684861595)) (lf 141300197728441) (lf 14967070927) (lf 17181819102)) (node (node (lf 8412526040113556504708) (lf 131956697071716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 99135754527527676485861384) (lf 131407277777063) (lf 3309863))) (node (node (node (lf 6198790635083801870468) (lf 3416479) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 91882494649641645491191824) (lf 6107619411) (lf 139104396091621)) (node (node (lf 10268893331) (lf 1106026) (lf 10268893331) (lf 10268893331)) (lf 101716973658265) (lf 123709622395033) (lf 1851602)) (node (node (lf 14966579351) (lf 125356405981236) (lf 14966579351) (lf 14966579351)) (lf 13624729795) (lf 9445746397715736690848) (lf 17248952513)) (node (lf 15503581351) (lf 8560262142083443769480) (lf 62129454243881) (lf 3473717))) (node (node (node (lf 918828892453732484) (lf 11275378728) (lf 918828892453732484) (lf 918828892453732484)) (lf 3557187603) (lf 14832787653) (lf 16175194343)) (node (node (lf 84628054252200188107194376) (lf 13422960712) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35738221977629) (lf 999920078253801626) (lf 113643749955258445145505848)) (node (node (lf 2617548835) (lf 117661166649416) (lf 2617548835) (lf 2617548835)) (lf 15369609413) (lf 1035953273856082082) (lf 3293443)) (node (lf 6789194545579406164104) (lf 6241787981) (lf 128108608659657) (lf 3490121)))) (node (node (node (node (lf 1204359) (lf 3424615) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 7449731147) (lf 8855486620552901755048)) (node (node (lf 663569) (lf 16107217008) (lf 663569) (lf 663569)) (lf 1507494) (lf 122610110881991) (lf 132507192107185)) (node (node (lf 14698127515) (lf 105563317338136) (lf 14698127515) (lf 14698127515)) (lf 139101174472877) (lf 9298167940976811278492) (lf 141304224653533)) (node (node (lf 95119098552483) (lf 14630600794) (lf 95119098552483) (lf 95119098552483)) (lf 127008023109831) (lf 1062975421309026468) (lf 3293455))) (node (node (node (lf 73735) (lf 3252619) (lf 73735) (lf 73735)) (lf 11745452199) (lf 114912858317001) (lf 59930565189709)) (node (node (lf 10268876947) (lf 13422878792) (lf 10268876947) (lf 10268876947)) (lf 12953526453) (lf 14564384921) (lf 958515)) (node (node (lf 14832378013) (lf 15033761832) (lf 14832378013) (lf 14832378013)) (lf 1153027620096901280) (lf 8265145767599913156766) (lf 70926889590897)) (node (node (lf 56628003282983) (lf 131956831289446) (lf 56628003282983) (lf 56628003282983)) (lf 110514274869385) (lf 1071984270166999238) (lf 3457321))) (node (node (node (lf 368657) (lf 3383707) (lf 368657) (lf 368657)) (lf 106114751783081) (lf 6107586579) (lf 139104396091565)) (node (node (lf 10671546515) (lf 16644104312) (lf 10671546515) (lf 10671546515)) (lf 136902151184553) (lf 1794139) (lf 8389566565)) (node (node (lf 10625612834976808796176) (lf 136351522422836) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 8338874188302428700867) (lf 7181475939) (lf 141304224686305)) (node (lf 89462576903014139050622984) (lf 12175256455500821782594) (lf 66528037642341) (lf 3162431))) (node (node (node (lf 253959) (lf 12885991488) (lf 253959) (lf 253959)) (lf 33538661834789) (lf 14832836757) (lf 16175194287)) (node (node (lf 101715631349911) (lf 14630920282) (lf 101715631349911) (lf 101715631349911)) (lf 68723570810925) (lf 68725718605901) (lf 141303956054201)) (node (node (lf 11208532131) (lf 126457259802696) (lf 11208532131) (lf 11208532131)) (lf 56629748359235) (lf 107598678076773038304280612) (lf 3482023)) (node (lf 8560118009301034107016) (lf 14027432139) (lf 132506789404841) (lf 3342673)))) (node (node (node (node (lf 1597587) (lf 3391851) (lf 1597587) (lf 1597587)) (lf 15906349229) (lf 14027448519) (lf 109412288176133265261609034)) (node (node (lf 1712273) (lf 16912523388) (lf 1712273) (lf 1712273)) (lf 1360022) (lf 999917878962176198) (lf 141303419314385)) (node (node (lf 981871590655615122) (lf 15033630744) (lf 981871590655615122) (lf 981871590655615122)) (lf 9298023808193998979228) (lf 123710025195735) (lf 140754468831420)) (node (node (lf 125905692565667) (lf 15302656100) (lf 125905692565667) (lf 125905692565667)) (lf 8486466157489704943750) (lf 108203214782563847118798886) (lf 3473689))) (node (node (node (lf 1122439) (lf 3449251) (lf 1122439) (lf 1122439)) (lf 1450033) (lf 132505178579145) (lf 68727060930661)) (node (node (lf 99516339658901) (lf 14630838362) (lf 99516339658901) (lf 99516339658901)) (lf 12953526441) (lf 119311441666201) (lf 1007715)) (node (node (lf 1302559) (lf 131952670539816) (lf 1302559) (lf 1302559)) (lf 1597507) (lf 123710025179297) (lf 17249050873)) (node (node (lf 11342766243) (lf 16643981418) (lf 11342766243) (lf 11342766243)) (lf 119311039013061) (lf 1071983720075411622) (lf 3195179))) (node (node (node (lf 1417361) (lf 1106053) (lf 1417361) (lf 1417361)) (lf 132503030833321) (lf 1728659) (lf 1135039063399366828)) (node (node (lf 1253401) (lf 10201735192) (lf 1253401) (lf 1253401)) (lf 12684976283) (lf 122610379350171) (lf 8121147479)) (node (node (lf 106113677893785) (lf 119859653066816) (lf 106113677893785) (lf 106113677893785)) (lf 11953832472922519257092) (lf 6913024067) (lf 141303956119745)) (node (lf 89464347826477860678582280) (lf 113263389532354) (lf 66527500738601) (lf 3440961))) (node (node (node (lf 1695889) (lf 14362386518) (lf 1695889) (lf 1695889)) (lf 93091568025198314593337364) (lf 990910679371776148) (lf 1974385)) (node (node (lf 88520954912905) (lf 15302008932) (lf 88520954912905) (lf 88520954912905)) (lf 12953559221) (lf 14832853197) (lf 140754200232120)) (node (node (lf 15235080355) (lf 138551887888456) (lf 15235080355) (lf 15235080355)) (lf 56630687883331) (lf 107598678076773038304034852) (lf 3211529)) (node (lf 11611234467) (lf 14027432133) (lf 136905372803301) (lf 3490135)))) (node (node (node (node (lf 73733) (lf 3408241) (lf 73733) (lf 73733)) (lf 3288719399) (lf 14966972619) (lf 109412288167125515646877738)) (node (node (lf 14161207443) (lf 10201653272) (lf 14161207443) (lf 14161207443)) (lf 66524816023605) (lf 1777753) (lf 8892402629997261095088)) (node (node (lf 4093878293) (lf 131951596797976) (lf 4093878293) (lf 4093878293)) (lf 96718788228421268288241712) (lf 123710025162911) (lf 17248936159)) (node (node (lf 125906229469349) (lf 16644833400) (lf 125906229469349) (lf 125906229469349)) (lf 48933703852103) (lf 108203214782563297027211302) (lf 3178789))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (lf 62125695672361) (lf 8855378520966094717072) (lf 68727060930605)) (node (node (lf 6641530511650192507012) (lf 15301927012) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16711622825) (lf 15101272217) (lf 811059)) (node (node (lf 10805829783) (lf 109963242962996) (lf 10805829783) (lf 10805829783)) (lf 13356277955) (lf 9445746397716005191888) (lf 17249018097)) (node (node (lf 15503532199) (lf 138555109113976) (lf 15503532199) (lf 15503532199)) (lf 8560262142083443769540) (lf 57731273498697) (lf 3309873))) (node (node (node (lf 1679493) (lf 1187973) (lf 1679493) (lf 1679493)) (lf 8855234388183685070992) (lf 14698569923) (lf 1957999)) (node (node (lf 84626873552489231146975240) (lf 12080783412) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12617859226) (lf 122610245001371) (lf 113643749955258445950943320)) (node (node (lf 8264866511433774596240) (lf 12885770304) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 15369543875) (lf 15369789635) (lf 3187075)) (node (lf 128104447402149) (lf 5167996997) (lf 62129453998121) (lf 3195205))) (node (node (node (lf 1433759) (lf 1835141) (lf 1433759) (lf 1433759)) (lf 103916265447573) (lf 120960776175764) (lf 111225898279995991999184944)) (node (node (lf 119309428007061) (lf 1187946) (lf 119309428007061) (lf 119309428007061)) (lf 12685058221) (lf 139103053766813) (lf 8389615707)) (node (node (lf 29139809902627) (lf 126458199326806) (lf 29139809902627) (lf 29139809902627)) (lf 118210990497987) (lf 125909316706469) (lf 3244301)) (node (lf 3288703019) (lf 15906480325) (lf 136904835899561) (lf 3514795))))) (node (node (node (node (node (lf 1204357) (lf 3539301) (lf 1204357) (lf 1204357)) (lf 12684992683) (lf 6376005711) (lf 136904835670185)) (node (node (lf 139273) (lf 868357) (lf 139273) (lf 139273)) (lf 103366442524820) (lf 103367511432038939215052822) (lf 132507192107241)) (node (node (lf 7969822190145161560200) (lf 16912449553) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115557138605) (lf 139103322218653) (lf 114852675792889672658288700)) (node (node (lf 55528894341157) (lf 15034171482) (lf 55528894341157) (lf 55528894341157)) (lf 118211393151171) (lf 1062977070778040516) (lf 3211535))) (node (node (node (lf 1220741) (lf 3359091) (lf 1220741) (lf 1220741)) (lf 11879702699) (lf 1712209) (lf 62129722712141)) (node (node (lf 29139004497941) (lf 12885426183) (lf 29139004497941) (lf 29139004497941)) (lf 66524816023593) (lf 15101272279) (lf 1007733)) (node (node (lf 14832345243) (lf 109962437656616) (lf 14832345243) (lf 14832345243)) (lf 141300197728433) (lf 14967070879) (lf 17181819102)) (node (node (lf 8412526040113757855876) (lf 136354743648356) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 114912455614661) (lf 128108608413863) (lf 3375401))) (node (node (node (lf 7379382255801213173892) (lf 3441021) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 97318524526761) (lf 5839151171) (lf 132507057823949)) (node (node (lf 10671562903) (lf 16107044871) (lf 10671562903) (lf 10671562903)) (lf 136901614280873) (lf 136904298930329) (lf 8389599349)) (node (node (lf 1318945) (lf 126455917625396) (lf 1318945) (lf 1318945)) (lf 14161600707) (lf 9445746396616225063072) (lf 17248821441)) (node (lf 8486285992611741450374) (lf 8560262142083443753096) (lf 66527500755017) (lf 3522869))) (node (node (node (lf 253969) (lf 12080021509) (lf 253969) (lf 253969)) (lf 1482805) (lf 14832787605) (lf 132507192058063)) (node (node (lf 88520954929301) (lf 14362001425) (lf 88520954929301) (lf 88520954929301)) (lf 68723839311925) (lf 990912328639266970) (lf 113643749955257345633878072)) (node (node (lf 2885984291) (lf 119860189937736) (lf 2885984291) (lf 2885984291)) (lf 8412634141899923931268) (lf 1876069) (lf 3326211)) (node (lf 8560081976655523119240) (lf 6241755205) (lf 128108608659625) (lf 3539273)))) (node (node (node (node (lf 1335431) (lf 3457383) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 7449731143) (lf 9150634525732254580904)) (node (node (lf 1187977) (lf 16643981317) (lf 1187977) (lf 1187977)) (lf 1507478) (lf 122610110881943) (lf 141303419363561)) (node (node (lf 10671579283) (lf 109961363914776) (lf 10671579283) (lf 10671579283)) (lf 139101174472861) (lf 1826911) (lf 141304224653501)) (node (node (lf 99517145063587) (lf 131956025983066) (lf 99517145063587) (lf 99517145063587)) (lf 7896134315035445444742) (lf 1062977070777794724) (lf 3178773))) (node (node (node (lf 188423) (lf 3375481) (lf 188423) (lf 188423)) (lf 16040452267) (lf 123709085573321) (lf 59930565189677)) (node (node (lf 99516339626131) (lf 14362001415) (lf 99516339626131) (lf 99516339626131)) (lf 12416622761) (lf 136904298930391) (lf 1007735)) (node (node (lf 12684861589) (lf 125355600674856) (lf 12684861589) (lf 12684861589)) (lf 1153027620096835744) (lf 123710025212121) (lf 70926889590849)) (node (node (lf 10846892702916925472774) (lf 136354877866086) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 119311039013063) (lf 1071984270166999206) (lf 3506473))) (node (node (node (lf 630801) (lf 57349) (lf 630801) (lf 630801)) (lf 132503030849705) (lf 1761491) (lf 139104127590605)) (node (node (lf 14429642899) (lf 16912449543) (lf 14429642899) (lf 14429642899)) (lf 136902151184537) (lf 52233044189259) (lf 8389566517)) (node (node (lf 106113677910173) (lf 138550545711156) (lf 106113677910173) (lf 106113677910173)) (lf 1613893) (lf 6778806339) (lf 141304224686273)) (node (lf 89464347826477860678582308) (lf 120410416455883) (lf 62129454227529) (lf 3309887))) (node (node (node (lf 9961593105864873607174) (lf 13422362629) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 33538930286629) (lf 14564237461) (lf 16040911055)) (node (node (lf 119307817394327) (lf 1835025) (lf 119307817394327) (lf 119307817394327)) (lf 68723570810909) (lf 68725718605853) (lf 136904835801273)) (node (node (lf 11476967587) (lf 13422641224) (lf 11476967587) (lf 11476967587)) (lf 47834058006599) (lf 107598382910851810972958756) (lf 3514795)) (node (lf 1400875) (lf 13758980293) (lf 136904835915977) (lf 3359063)))) (node (node (node (node (lf 1597603) (lf 3457387) (lf 1597603) (lf 1597603)) (lf 8707709976289488486564) (lf 14966989007) (lf 109412288176133265261609002)) (node (node (lf 10134659219) (lf 1187847) (lf 10134659219) (lf 10134659219)) (lf 1515577) (lf 999917878962176150) (lf 141303419314353)) (node (node (lf 1286173) (lf 125354526933016) (lf 1286173) (lf 1286173)) (lf 174826577051678) (lf 15101321435) (lf 140754468700348)) (node (node (lf 125906229436579) (lf 15436873830) (lf 125906229436579) (lf 125906229436579)) (lf 1646665) (lf 108202919607636519910162470) (lf 3490073))) (node (node (node (lf 1237127) (lf 3473785) (lf 1237127) (lf 1237127)) (lf 35737416622121) (lf 132506252353741) (lf 62129722662989)) (node (node (lf 10537345173) (lf 1835015) (lf 10537345173) (lf 10537345173)) (lf 12953526425) (lf 136903762043033) (lf 1007699)) (node (node (lf 4228128799) (lf 136350717116456) (lf 4228128799) (lf 4228128799)) (lf 4765294659) (lf 123710025113761) (lf 17249050865)) (node (node (lf 127004935774371) (lf 16912449642) (lf 127004935774371) (lf 127004935774371)) (lf 128107132035269) (lf 1908841) (lf 3244331))) (node (node (node (lf 1679505) (lf 139269) (lf 1679505) (lf 1679505)) (lf 132504104607917) (lf 14698602707) (lf 1080994217999302828)) (node (node (lf 48932092846103) (lf 11274616849) (lf 48932092846103) (lf 48932092846103)) (lf 1540266) (lf 121510733439131) (lf 7986798679)) (node (node (lf 123708011454621) (lf 15033958464) (lf 123708011454621) (lf 123708011454621)) (lf 112713432342723) (lf 6913024035) (lf 141303419248833)) (node (lf 89464347826477860678565896) (lf 119860593524939) (lf 57731139051561) (lf 3522881))) (node (node (node (lf 1302663) (lf 14630469637) (lf 1302663) (lf 1302663)) (lf 93091568007182266614972436) (lf 120960776290452) (lf 62129856946225)) (node (node (lf 119307817394325) (lf 15435874321) (lf 119307817394325) (lf 119307817394325)) (lf 12953559213) (lf 16980353243) (lf 136904768684216)) (node (node (lf 15235113123) (lf 119861129461846) (lf 15235113123) (lf 15235113123)) (lf 56630687948871) (lf 130307766132963) (lf 3260681)) (node (lf 11745452195) (lf 14832771277) (lf 132506789388489) (lf 3359067)))) (node (node (node (node (lf 172037) (lf 3441009) (lf 172037) (lf 172037)) (lf 3154468903) (lf 16040714443) (lf 109412288176132714901618730)) (node (node (lf 14161240211) (lf 11274616839) (lf 14161240211) (lf 14161240211)) (lf 31339638497305) (lf 66526426882121) (lf 9445818464107209818288)) (node (node (lf 6241624093) (lf 136349643374616) (lf 6241624093) (lf 6241624093)) (lf 96718788228421268288241696) (lf 15101321423) (lf 17181819102)) (node (node (lf 125906229502117) (lf 16913268860) (lf 125906229502117) (lf 125906229502117)) (lf 44535120453641) (lf 131407277777123) (lf 3195173))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446957) (lf 8855446076609906966672) (lf 68726792429645)) (node (node (lf 1237015) (lf 15435874311) (lf 1237015) (lf 1237015)) (lf 16711622809) (lf 16711885001) (lf 679987)) (node (node (lf 14966595743) (lf 117659824472116) (lf 14966595743) (lf 14966595743)) (lf 13624713411) (lf 8302034753247350751392) (lf 17249018081)) (node (lf 11745419427) (lf 7969930299079227113608) (lf 57731273498665) (lf 3375413))) (node (node (node (lf 1417373) (lf 10200743941) (lf 1417373) (lf 1417373)) (lf 8855301943827497320592) (lf 14698569875) (lf 62129856929895)) (node (node (lf 84628054252200188107210772) (lf 12885426193) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1392794) (lf 120410684874907) (lf 113643749955258445950943288)) (node (node (lf 8265006124671624773776) (lf 131954281152576) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 13758963909) (lf 15369789603) (lf 3195139)) (node (lf 101716705222823) (lf 6241755211) (lf 66527500509225) (lf 3342661))) (node (node (node (lf 1695903) (lf 15301640197) (lf 1695903) (lf 1695903)) (lf 101716973625493) (lf 1761367) (lf 111225344864161882050265136)) (node (node (lf 6789122479188201341064) (lf 16107044881) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12685058205) (lf 15101305037) (lf 8255266907)) (node (node (lf 55528088969251) (lf 14362165334) (lf 55528088969251) (lf 55528088969251)) (lf 127007083520195) (lf 130307766132933) (lf 3260685)) (node (lf 4094009381) (lf 15906611405) (lf 128108474212521) (lf 3375461))))))
set_option maxRecDepth 524288 in
private def p2223612 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a96337871e95470e142d64a47837a291a550c2b30de92a7e43d8a9d8a361c8a54dc8450f812a664228800952f19340324a9590722a4e3fe879695230d8c2c54a8f89fe0d7c2394a8d8ed620ca545c833106a1f52544c6c70dc12a1e17082d8950b1b2c3704a83864a0b62540c2fb05b129fe12c833094fb0c0416c4a7b8daa1b82386c85900361c3253cc64f0e2529de1b2806494eb0acc1474a738eda1eb2528c85900361b2436586c710fe219c44985010e721c5c389831106262942538c35b08e529be328806494db290c43d4a6b856a0a4a534c6650e41299e0de829494cb0ad41474a638a121c4a530c70714bf20c452ec8451085296e3b488430e0d296643582b9051d295e227849894ab0ab41474a53804200740e986e310af215c3d64a518c9e0192527c45109e6138a524c6cb14911f1e3b887c6949b199438f4a4b861a0192524c831108a1f0413b4a47855e0a42522ca030f89290e22784a70a36125a520ca1f105d28fe4198835103d28f62a5857094771f8c42bc823106d1c3638b82dd0e2a141c1ff870c8003215c000884f00de06c43c487a3905a1e8a356c1a904f302fc14a427184e21ab413c4a3983520a5251bc73b0e2528d615c86f494670e145144a318bee28be1b183c6945b0ddc24084110b2528ae36b84450a220ddc2404a25855a2892514c44f09521262513c6650d41282e50587c09447008c00e8a22944b0c2c1994a23874210141d24a218d961b8a50fc84d101128761fd80649433152c2b64a178e7e131c37a4a15816611da508c3f11429280622784ab092d086e10d81f093ff162c2c483fd0c9201924fbc6710846020a4f8c54d0c46185a409c841109a204a4f3c5630031272e1f9870d84120192353c6a713ce1ca2353c9e70e42266437d899f0e1a1bfc4c386a709b6044c45c887d0e6a1cdc4ce899b0d8a27dc4ca855d14311c364cc86ff130e1a9c50886fb133e272c38d46a7933222e447886ff130e280443e86a713fe07dc16f46a793321bec4cf887d11e21bfc4c38a1113ce1c8439b899b0e6a1cec4ab852312f2267438688310ed21f0435c86a709ce285c38d82e1060a0c04181894300ca0a741f789f0942f266437d899f0e1e0b624fdc65f132d279e4cc88b911e21bfc4c389e7140208bc29182310a4e0b7c08989fb133a0a5414682bf01a527ee4cc89e70dfe261c45c88f1140208bc16f84db0df6267c508871d05ae0c1443e830300ca1c4c32789950cda27dc4cd49e79422266437f898713ce27ea50ac3f30e2527ee4cc86fb133e1c8c39d89570e6a267450a87371336285c478887d060a019450886ff130e27ec50dc45109c527ee4cc86fb133e0c044a182e10cba1bfc4c388f1117221f416a8111010619c44cb8a1b0d8627ec4ff4a1b93321bfc4c38113142222e443e84e10d8a27dc1e889951433157c00c4a1593321bfc4c388f111720b5c16c822f1429285e4cc86fb133e1bfc4c388f111720c0c16b82d903e628560888082942707cc16d4a1193321bec4cf86ff09ee261a507c55f0d8928364008a0b908a20c2504c823101d27464e88004940f14ac3944a058226138a501c76d100928062938525010527fe22f845d003113ee27d806493fb1cd439149fb8d721ad435786a70e660a742e086df105e20c43b9876910121f042ca89df035205ec0bc47878f0e1dee02887610ef527de09289f693f3197c2ca49f785c2173435c86b50d5e1a9c478887d13321bec311899f05f60c0c180895700ca250c39984fb053a270441887690f82200413a856b01460d3c23d49f58eb600124f9c00500a21d6c41e877893e309d4051847a93df17342b649ed83ea0b5a3f5c06f08561fac3c249eb8e6a1c824e5c6b70d6a1abc08681130222188426688f1117221f4477845113ce020c38b872b0e761cdc39a8957133626744f584e10a1e148c4bc870d105e20cc3b9876b0fde204c40f82d703de07cc0fb80650d8a00641ed835b0ac2272c19a8473132e127432f84810c3219ec1bb8373079a10ac3f487eb907a1faa4f5c8f1021a21f41f9806513d3082416b49e788a223c445c887d13c610741e983cf1332138c37d899f0226043400c806513cb07d418182d693c7114429284e093c30bd416c49df8d9609ca4eec63513b70b9c38249d9870a12524ebc29d12ad275636b859293a70dec1e9834c93a301bc3af883f0f0d273e3c3806e93931c0c373c76b108d1b9637386a50dc9271e2e086d30dbd27160de85b093831b242e686de8e1b22e443e872b0daa271436189c708a6115400c870d0dbe17342ed8995125a06444e4470d8daa1cac36486cb132a250c0cb89c90dca127425189c1122a0d8c05c858d0e1a11f24e4c5b70bb2162c1b18968938f22e443e8297054e0aa414e892d122a250c2298455017200640c78288938b1b5439589c5052e0a9c154829d125a24544a186c51396271c36e86c9139226524e3c49d017211dc3888286938b1b5423f872b139e16dc2e685d90bb6272c4ca8969125a271c37089c506c61c342c349c78d96271c4a149cf8daa1b7c37286cb12861b244ca849d0946270448a8363139b02e423c49cb8b8217344cb855b132927260ce80b90511271e1b1819d0b15271624e847306c6270e4bc89c1893e25a24dfc9bf134e26bc2dc89b8937f26fc4d085c1134926fe2dd85cd1359) (q (ReplayFast.packedGroup 6 0x210c1808add8d9223f4049809112121bec58b872b0e5e2b7258fc30112112c7628b854296371cbc58b4b1985620a2258bc62b0e092c56180828a96270ab44704b1191f22c3e3ee8900961b1cc44804b0b85660a22579c3010e2d0f8e36b88f90bd21f72163c7350e25037e0bd8093011e0b1c47c80df120a17c457940df858e23e4400817b11fa024c04786c901be0f8c5794b09812a024c310862b0d461d3c48445698d92153431185cd0ad50f8e2a685b70bda15ac311890081bf0b1c47c817b093a225c42c8093011e02142b483e3037a079c0f285f3052e0ad415782bb11ca1b9447088dd11aa0d4c1a8882f107206040c387730ede1fbc3cb8b0111d21b5413c80df00a21de43ae875b000a112405284850736038206fc149014e037a3afc83f0ebd1e1e3c3806e8fbb0254049805700aa1994513865b0d390f8e2b380930e560f8c48085ed144e2ae21f1c72b0ace015c02a86750e5a1ccc32b8b08858f23f42a6856700ae015416389010cae188c32f87dd07c61cac2cb89050e5a1ccc584c90911c220ce17d87148fbb1b243b0c59712090f8e2dc8801093a15ac2cb89050da61b744178773101216540b283e28b2f12ec47843e38392216436986dd105e20cc3b9876b1012207c2ca85930cf619f419b83e30732165c3b087dd06a9165e10e88970f4206ba163c17b058e165c582c74311e12bfe2918728858f024c04786c90da2241446e8603058e07b22cbc17b11fa153424e80950126023c57f85970c421a7c351865d0c06181448286d3161207940d4859510121dcc4178afd15be2c1446e4adf8126024456f4b09920a1b4c4728aff0a9a127414b81e315fa20bc3b988090b260dcc4748295091e1c8a57fc5bb0b7a241425f88e48b2f20040bd88fd0a9a024c048856b15fe24142cb8297160a2b7c46e4b05852e024c0488289017223541548adc8b2f127447e854d02f60d3c2cb88e515fe241457e882f0ee620245828b078cba1c82582c6d30b260dcc581c8e91603129c4784aff8126023c30182bd03d9165e24e80950126023c30286a103ce0f040f6865d03520da414b859710121dcc4178afd057a241257ec6d30dc52bee2db85cd15f32404513c09501261cdc5134af78e6e1a8a57ac51b11e12bce0de81e695e3199434f4aef8ef20142572c095012616dc2e68ae4939327244194aed837a2b2a575c2ab11b12ba63a388e093eb1d744fa4ae786e61202572c6a312012b8e2db809311ea2ae4570c5cd12012b7e14e8add8662238256dc09301222b64470870905c20cba56cc2e70e5e1c1a3f4c83d0fd12b5e3a78ad51496298e3258a6295ab1c5c38a850b152d2b4e15a8ad1837a07aa525c30f14952b3e1fc83f50b0d2b3633481c10b5d2b2e15a828c95932b2453cc50514f12b2653787130e2a141c5254ac78cd21a82562c66511f12ae602a8057012a196c3514ab58b6e00a401588710b96175c554c88511022a7e2ad858a89fb13f44b685d7126113f62de85bf124d13ee27e84fa8e4f19b43934a6d86160a1a52cc3830b59295e361847894a70adc1474a51895a295a51ec5eb0b5d224e50686dc911706d4148486b90461f8a433c85703ad218e15f86f490a315e436247ad817e0a3a386c84d0fdd15ce16486f4846f09040eb40d7943e1ffa000c0bf0002223c55a8a6d0002223c36a80d7017e2164428823710d6295443386cb0ae629ec371872b10f61c8c39085210a3e020c336867111161704441457394aa219c010801f003a20c441b88390ed21db43b787c10f5a1e5c13880e505c2051c1478295056a06a443181cd03a608d42ed870d065d08de000888f14a229b4000888f01ae02fc11b872b0e5e1ccc449888b10f615cc43380230042007c28087170e260b84310864504e221fc44387c50a9a2b122b9c859003615cc282850700ca1f9632683110e2915ce42c801b0e2e1c4c18983110ae508de36a80d50042007c37088310ed21f04400887b0fca219c13b82710d7a0b8417388930e7208da511c6d50aa61704437c3730b251f9642c885100360a3c14a82af0352218c0228a530bb6177c2ea85b7111621bc43f84b90f5f10e4517470d8e8a222a2b9c64b00c90c6e17a8284800302fc5578a9f0186035c05f8ab9000212ec43d423790b2008c010801b0e1a1c5438b81270c420ffc03285730ca221fa000c00114b221ec0a38aa110ce008c010801f003a1bd43788aa9057a16dc4378863046e075c3d487af0ed21dbc3e087e504e20e941738427112614042a342378b6e008400f831b048209c444587c50bd217d43b6888310fe20143688a3c8003296400e801f01ca1e543b687e30f5a008c01086f50de22aa415e85b710de218c51183a103a6075c11b837300012b163b688050ae52b0e17d8716953f2ae454f887295830cf41c840d781ae29b255fc11305bd2af6323806495770c2c38b47b18ee21ec2536c873017e29b23d5c8350f552ae639f887a956f1ffc2b84ab585460aa44338a5510d528f6011802114792ace1b18586952f192c54b4a5194a221ea558c6e70f852abe14b828e955b152c2c945758a9616622b7c56f0d5215d2555c1bd0b5d035e24e84a30942035c447887b10de1cfc554c0230042007437a8aa10de20af415c88670b6e18042f785fb10c621ac445888310fe0904368854b03ae15c4553ca990f51) (ReplayFast.packedGroup 6 0x242404a80930daa1b1c390865d0cca203c47c88fd0df61fdc3518ab90c421c0c42187691062296c472849f0b8e1b7252dc095011e0d8c1e3849d098229ec15488d48fef1bec36386d50b6e296c2db86d50dba1b7c24f82a70fed296e41788310ee61da440488430b261c0c1b98b4c8fef239430288d88fdf1c1c3b6c6fb11f91346484809301220cc4197829705720adc170890511aa1b1c2518a7b11fa20c437d8a5a82131f5c4848af511d2143c275872b0eda241436a872f0e5a2384478890109e614bc47684450dfa2cbc56d87730fde1fdc2688109056e23542518483017e01cc02a82df052a05cc0fc4adb852e1b1c36a8095012620bc4208b0d11ba2b6c31086a30b6e1b8c47e849f169b18ac47285f711e92c3614b86d505860b0446a88d909461b8c2ef8b5111c9203e33288f90aa623f23b6c72b0eda165c37a476d8fae24242cb876c8faf2bd403a807109ee1404296476d8e561bc457a88e90eda1b5c47c82b90bd22c34470476d91e21cac37885b715ea23a428784f311da111455082b9057e0af446e88e111aa236439889010bd218042fa88f911ca23d41b984a10a9612043f787f30ee61db43ff880f0fae2d325aac6c7138218d44e44a2f945e23925a9ca1f10812d4604a808f0b6e17541e3836311e92d3e05c8106969b025404986f10b6e17a434f85f511f2188459b88f49697197c5a4c5530b252d1e583867c968b0c0416b4b438122023c14b82a911aa032c256810494a3032c5284b4194d223e259fc0b911a92cf60bb81f896770d3c23c4b39965a1b1259bc6d1030a286259ac1850ae1203641a880c9667032c15b810496631cec597c09301220cc2596c013002a1592595c34906860f024f3c89910ba15844f34b298ab61b12592ca7b0e5e2c944844b278122023c14b82a9020a2352592c6d5012a024c3718a7b0b6e1ccc4808b238d421a8c332864511f216ec47a4a25812602445124b218126024414b8330963f14c44784b1b84820752571c091011e01c444c8ae301a52c3e386882e960701c4029809f02292bee0fc82de95c70ac40834801848219f21f1c60107c623923ebc65d0b251de61a186c48edf0ae43bc47618cba1c7a3aec75d11aa12f4478475d8c5a12743ae876f15f61f5c3b043e380ae01542b3865b11fa153404a809315721a7c1f185e90cba21bc47c47d792121b3402b80550ace196c47e854d012a024c04887d70e561cbc3968ae311c224042b683330d3e200414b86650ed223e44188afc8faf1b343eb4893912615b2568c093011e0a5c56847d791fa15342b387d7012602442b688010ed220c4372829705520ca44704afb8ede1d7431688fd0a9a12745878b03120a2bec395873b0e6e238448082a9162717343728b11941a15b257dc75d15f52c3e364890516071cd457dc46d0e2d2b960e185b495bb070c2d849ef8d9227ba3b7c75d11fa1884315862312121dbc480480587aa13a23b7c7370e291d7647e876f0c562424180875c8f831cdc389475d91fa1dbc31589090c42165c48282e101aa028c3168567093a0154029885d11ba02f4151846d002609c40d287c10ed220c43ae86e50e561c4a3aec8fd0c46240431589090b6e16ec58488f90eba23823b7c597120a1b2417080a30c5a23f42a68567093a1dbc46e82a304e21f143b688050ada1f5e2db85bb0b9a2c423b7c6c905c223f42a6828104fa1f5c2b6880110061da43b58831108e2b74364830b11c20aa43b786e28faf024c04785b70baa07b446c475d8ede1d723cbc5650d891dc63b887d68dcf1b9c4014779812602443a083308c5b037c3b0417f85660a1206fc0df0ed220c4405817b11fa15342b3849d00ae01540bf88e10f2e242432d872f0fc623e43bc86c90c5a1b742ea88d88fc71b2436985bb0db91e5e24e80df0ed2202c418817f11c21b240bd88fd0a9a024c047876f0eba23e42dd86e3052e0aa415388d511b223c40f284b1098a06a447488e506e616623aec6c915f61d74371476f8ace1b4c36a88f911d21dbc3bcc7790dca16dc2e68b0e8ef31b4c47c875d852e0a9c3ae88d88edf1ccc48088f10cca146c395871e8ebb024c04781bd03c905fe049809102fe1d7446c873b056a0cc23aec18511ba0c2c04980910e761d6e156833282ff05ec47e854d0ace024c048805700aa242432d817f11d21d6c46c81850baa237452a82ad0662032c39588d505561b923adc093011e18b436988f9037a0ad40f2462d8d92024c047862d0b6e2b940f6872b052e1b820bfc6c90126023c36a817f11b218b42db8ae503da1cac14b8a7a8c5b0254049808f0dc61b7414b872b0e5a07940f68901035217b434f88f90cba16520bfc6c9012602442ea86e30dba0a5c395833081bf037c46c818511ba2c8458988fd1086037c46c8597120a05fc0c288dd05c22c7c1a9c6c90df62c6a0bfc0df11b22c840c288dd02fe0ac446a417f81be23640c288dd02f60a2c2cb89050d92127458186d501be23642ea8b21052e1b8c41c876f0f2e20dc3b687e3030a23740bf8183100223f42a6889710b202140518b2501820ab44708b2301ca052447884b911ca2c9c002875b0eba1de4028862d06a615aa593c35106d60e82591c0df16462362592c297093a0384591c03f11ca12e44784b2181be23640c288dd02f60a1417080df11b2061446e8597120a))) (q (q (ReplayFast.packedGroup 6 0x1e2c03740518f0601423bec77d00a11d9e3bf8050800b1d9c00247658eca00123b1c763000920263638808948b1b4452240d78a96035a516c6d71459037e36480de96ab1cb45aa446188be11824eec6cd13b92df63678bbc962f152c5be4ad98d9e2b62511c6cd162d1be632f8a2285a30b4437c4b7b856e2dea59bc5bf166d1fbe39b87ee95bf1d143934acd8ac62b324fbc29715bd091601d89f68487022c122414d811205320a5c089029502a600f80a88317022c12140218042062a0c4c021031106be01881ae836300c40d8437980660de21aac02306a910ae046842a808300740204bb3840a2eca5bcc09317a12b0604a8b78888300ec560443f812a11021cac03b07290e3e01d838e872700ec1c9439180760e42024c035009110ee04a843a887b025421f4261812a10f205ec02701790976049825c84b7024c12d421b812609820adc09102b5011601a804482c302440b04047806a011a0fec1fd04350576048815c81a700dc069425f8126097a0d3c029034d057e048815e838f00e40e3436780560d9a0d2c0290349068e01481a2834300a40d04ba981222ea25b5c3ef16d52f46101825e979f018c18a4bcd808604125e5c38d0b692f2634d84190d45208e02183c4902f208c40b484390861b8241ac043020d1f0e41a87c2902b211440a4bc782420cb25e2c1f30465210e42188309787050c16c47858f0a01ba5e0c20903f12efe28f872496930dcc5a44bbd814e0bbc13a478180a21fec3c04bbb888a12025dcc6fb176f18943824b9b973619ea3afc75f00092ed617082d68df3181c26486f8976705bc0d24bb182e60b5a421c84510861c125d7c20505ad2eb6219853e9757181c25986f8975304ec090815c974f290436e4ba5869e109c1df4ba38bfa1bca5d0c75708721a825cfc2b5033a0c6a5cec67d17371c145ccca5d10392e5e1b08586957b188434246558c922af2329c65300c619525cac09f16712e4e0de828c972317444004b8f83860a525c6c06100be195a508c4e1042a0494508806495bb158c56e4b8b845e07e25c4c6af0d721b8450589de970f142c2848064970b14142838064970710142404b81864a0a325bfc73d0de12df636986c90b761b7c520859896f7031c1474b7987f210ea414c8290d812dde336872096eb093c33686a096e7009c015847896e3113c2558476948b06145228b3696df23340414b6d8a9615344d54785907a1e12522ca4504e52dae19f83d481af164c06b856a96d3009c0978a9696cf009c015847a96630a5c5984b658d5a1212591c6d716452d8e07f88d496c31cac3914b5f8df618ac3814b5d8c422d6e1208684900720d44014b5986020a1a59ac54b0b7e2cd23b4c4a90ed12cf6039805516792d5e39b872296a31d0c3914b4d81360b62597c50111e12c9e32e8728964712042c98b1f94121fca586c095011e226403a83c5078e0d641ca4af9894a1b92571c6d515b71cfc4824ad185ce1b3c3834ac5888a2b9a410c82310412ae603980750ab619ca550c44f0d892a16322809501261d242fa86a294b7113c24a4a2f8ab606742f3858a944b188c4ec40df91fa188c06f89d98a9a15b24e4c7ef0b8224023c4c78900dd1fde2db87f69027272436e480f86e61212404c5d90a72297c36e480585520a8c4708a2511b91fde35085c7158914be2e085db0a5e23823f7c095012616dc59147d78bbe1b923b9c2a315091dbe1558ad111b11db62db85c70bb22be447c476b8e761c8a1f1c10907c61c8a3b4c44f13b114e637d86250e050f8e29c805700a60f8c39b87430a1a114416b807300aa07e40bb86c48e23204c30b43e38a720424039807100aa014c39482d705b20f8c08a801303f10f8e26b811307c61b1229cc711021201d402b805500a614e418a87450e8e1434228876e8a731c44170872b05ea238447885390e7e1d0c084872912122414363890109d613cc47686fd0e0e210c42387690ed620c440187d7089e23a43b687728faf2404482807500e61b141f180b308f20d3c47e86730ad2156c47a476f8e521b141f18461802a044c40243e380ea01cc4f3867282132c7c1f18109120a0acc57a807500e601c402a8aa1097611b4230852d05121354362817115f50f8e1f187d700e20154029831505b2135408a801300e60154268c1f905ad0f8e084876f1209042657a807111321344470810907c62954069809b13c114be3f788d887c7042426888e10122023c05c82c3020e14bc478410991ba23c426888e109d61f5c48481090d8e0f8c41887691086024c04884f30a6223b419786fd05c21c1a1f1c7d712121b1c57a88e907c624040848773052e2c7c56f47ef95a623e23b9c6d5012a023c53d89c10dbe127424f88f50b6e28ba268c7d712121b1c57a88e90daa0f8c480810909a2210c3b488310fde237414e8a7b13821dca3f7c7ef0a2e23c23f7c4d110861da441887d712121b1c57a88e90daa0f8c480810909d6015c02988ed0a1a1bf4297876d14f62d543b9c6df093e23d42db8a5b11c91db61548b2711aa031405c8ae289a31f5c48486c707c6240408484eb09a21c0c31288fc89a31f5c3b6890887c72c7c08487d712122bd447484eb09a223843fb8905101e16dc2fa88f50d9a2ae43f788410ee620241f14ab98fae242417082e711ba0acc550846d050d203e2cb86f08fef) (ReplayFast.packedGroup 6 0x153c2a889f4998f016c012802903d207b4114825e998b009c0128c2a99870dcc4eac55313a933060838103027a057a622c3c3188a0f1a65fc741108932f63a08722908318d400c45358d82210220ec41d09cd05860b085350e452b9e36b8ae693ab197c4ea4c5f894e317a65dc18713b132e6030805f0cb5276e36789da963f1b5c2428b1f0b3132de30083c6996b0d1c20a839493a30dd41bb89d099670c441898064943b1c54389831106262872658c303060a2e1c03283fd0e2532be16c820705bd32b633d8a3f0dbd087e10f816903e132ae0ce858899531b341738299030a329a1f2cb9115322072028c7050e060bac17483e500a1329e40187c30ada329635e8272994704fc0ad4ca185660ac451143dd87ba0d52634cc690ad5327e478800f001a20f264ec1a90519326e36682ed0c821c1264cc55104c61e6264bc2b3051932562948c938cde1ca2648c7471539323e2b0856310550dae223836b090932360de82bd03d1322e052826504e93226173829b0f86200c366827104e6029c05286bd04c615b42b8863f0c820d444f94a7788ee11e40998a7693f3154c4fc4c878baa1b7a642c00f002200da641c159020d28c62fb8a3106c6009423e858f0a061952640c027005611f263fc4a50942260a63ec4bb146931ee0468087074a238a63cc097017928c621c8a3098ef17344974c7582b21502639c3ab067a0d9a638c45109e611da637c5d1144931b62838716944b06145124c6b8a3a146460e4c6994061e0a633c02d006222ec0c281d298cb0234045868298c7024404a83e30a8529be3278a6e98bb30840c288f28213042462e4c61804e00ac280847c8213024404a81090a8d317e2278476966705642588b3298bb024404a854498b700cc01784848fdb0104121c1d703a60874121442b8aa61e62028c42b00a21fb20a6c79b0299316625c84f308a230a262bc5db0dbd31562c986bb0901314e2f486f698a318f438245578aae06ac2ca4c4f867e0fbc1b34c318bca30c2626c36b188d312e22784a908e51dfe3bf814a899313244544ab1956209d2624c36308f1311e2238480988b105421e4c43897e30a2620cb71186e286a61dcc3b09c130fe22f86c4987b10a4313867a9877050c273477f8efe1e6a61cc1c50b6930de0918099017930d63a7888c986723740068011001e209a618c55b156530be1b18a9e8ff304b408344f189e21d9c3fc401f801e20b200ec6e70e09000600f801d00020382616c3630b1d30ae065810298530d8c2394c2786ba11ca612ca0b0dc112de22b84b71811103e207848098471c5c38a865109f53086043808b03ad307e09f832e983b0044006803887c3185c1f0861e983700fc1d24c198ab617842c44c17830a15ba508c7170e2628442714c15883a2daa3cac86b0f29304e0b7858c9823178c54f45598ab21e64226c44d0ec5303e25586f0981b23dc45f87869817113c2568c098196125a2acc55908961e62603c2a10dc130162c5858704260682601c0cb051d06c60eb81d502ca06c2591c37316453006211838e97ff114c1ae834c90c7130c43142cf89860b3a5fec5ef0de123b64768011001a003c3ec4bfb8a9a2632167c2cf0de924ee2228482924724ec153829d124524ee49282a112752fe6294852b00212fde20b842107892fd649285d112bd2fce4bf898112fa1bec32f8616876b0ed41dc869c97e302ec184828697df050c08a4bed855600fc0eb4beb827e05725f4c65500ca2f9e1b2858c97cb08bc118817897c707042da4be18bd616b25efc03b006e126221fc417087d2f76210839497b71bf437d898c97b3197c30a4bd78eba23d25eacb6d0c5615aa5e9c82b0ff62f462a6856a919b23344d9862b13492ef6014802705112ece0a280d296f326744b484a512292b261af83be948b0d641df4a23919226724fdc5610b5927764fd899891a317442ed89a68093023c02448cd8c4a18d44d148c992f2128c48a48c588f204c423948c188aa1b1245ec0cf051d22e601d80390b6922960b788a4916b176c36a86de91630a241438211034522b625f85ef0ded22a62fd86f6914b08140d048098e5a2022450c5bf148922763a88ac881bf173406f48958e62277243cc6fb144500664468018909b21d4426484590da211241fc895107d20f643e883c905b2244416482b911220aa414c8711051209e43488269037218440d47fd910a1ff23fdc8810ff51fd643287f48fb321e43ec408390ba020a3e9c85d0fa500d60128034913300a45d94855844e2de2024c025009101160128044808f00940234041810e00b4020408390aa020a008c0110105003e0078082801b0034041401991920062426c8b1003121164548018907f234400c483d91720062416c8cd003120ae4628018905322b400c4827914a006240dc89d00311ff646080188ff722f400c47f5914200623ecc8b500311f4e44c801880f301e400c407780ee006201dc03b003100e601c8018806b00d400c407b80f6006201bc037003101463e98050800b1f4c00247d18fa61f42037c7fb00dd1d963fd87648eff206c3bf476790361d9a3ddc81b0f751dde40d87768ec720b43b147b5907e1ed23cfc83f0f3d1f3641e87cc8f6720f43d94799908a20a2360c84d0d811e363ec87988f171ff43fa46c1904e1b023c1c82b0d8101be3c6806e8eff)) (q (ReplayFast.packedGroup 6 0x90420588371076208450487710aae18842c6858f0a92184444483970cbe189c34185930b2a109c2028369035206b41df855905c20a2c146829501e60b4a2acc85b10a60c8c18e81370fd5155e0058009000e000c3fa82f315521b4c20588371042072c436837100320904694867c8817002c00480070dca1b7c24e8cf110790dc6001859106e20f7e00487210e46332c3368145073b071c14a43718e8621f219dc28d052a032c16941cb8da6002c004800700061fd455482f3005600a467b88270d96072c36f888d106220dc504839d1066155c1b885490d86164c2ca88890676163c2fb887106e6213401580271a6611e219dc81514ba1b2c0058009000e1884322883f0df61c0c421861505da0bbc205833b07bd0dc60058009000e000c3fa82f30da62aa467b88270d961b7c41b8a091066155c0e5888d073a20c440a8a5d005600a42c6858b0c4219142fb8889107e21c42a986fb0e06210c2c985950c2a0bb4177836d06e20f7e1ef85589067072c446865d0f6f1d14390439d90ba009c0058009000e00a424e839d10ea20f424f8a3110510e7624e8cf4839734ac369800b0012001c00187f5155233dc41386cb18ae20dc50482f30396348c2c941cb8396340c1b4849d005600940058009000e109c1ce83bf1051072e369800b0012001c00187f5155233dc41386cb18ae20dc50482f303961ad4695859503520a3414a82b711121bec37f883f0fb21dac2918bb28397002c00480071a52340c213800b0012001c00187f505e61b4c5548cf7104e1b2c62b88371412155c41c8a93104220c440a86750b221b640158029106619f411e82390396162c36286110f6e348e2a9882a8f6f110c42d88530056009400d80070b2616543cc8369035209941df828d052a0adc245887501a604d44e841cb8aae214c00580090036001c2a485930b2a22240d481cb0c2e18541468295043e0cec15b80bf0f6e1d8c40d80a501c120ce0058009000e20ca681c6d30016002400380030fea2aa467b88270d960bcc65688338c42346c41f873b106533de0138029055a0a22554c297054233a2001c00b0012001c67b87fd1a061b4c41386cb0006211415a8d231a5e006455486dd106e20845048d270bfe21c46988cf51a67129c43e4d3190ea1be44154d2f856a17e46664d2b801600240038d298cbe20aa693c00b000e002467b87fd00560094014858f03da188411a88890cbe19f2691c49d19ea344e24e800b0012001c43a883d0946341c43040038012001c0058d03104e1b2c67b87fd0da60a74001849d1a260aec68cc81b09463462689c009000e002c68188270d9633dc3fe86d3053a000c24e802b004e00a468985f914ae162a689c009000e002c681882706321b2c67b87fd0da60a740018ceb107e0b9c00c8cc71a36271c2ff883110e22974252849f0e0a21f4430884d1a26302a681c02700520f3615782888007002c003800919ee1ff401380290dc220c441b88151412348c170828b104e0b9c17182e5107e22242a9816900322aa432f80030b2905a63228d028007002c00380090ffa22242a9885b10a6016400d85931a56349c00181691a520f8430f8aef08161fa43c283cd026a1334696c11505b1349e0e48d270f4206ba695c05b001208642684d27800e002c004885b00361ed43bd821f1a4e0f82691c6e110761dc441b8a0910622a6c0058007001233dc3fe81c90ace214c015801b0052348c310858d0b1e340c2a485b70bfe006444488711a3618a432f883f0b2616541b68d1f104e05ac11181af0f421e7c3af818904ca277a111c2231a55156640a885b10a6006c3be8aef0f661fa410f861f079a1d8c132855882d705ac0b282729a57087418e4d25855e0a32691c6e1106e28244108831102a002c003800919ee1ff40e48d2300322aa4692883f111234a432f85530cfa185c2ca823b047e05a40d787a30f6e087a67bc02b005233da694c00b0012001c693c6ff1a021f62692c00b0012001c42186fb1055348e0058009000e340c3228889107e1bec4214d218bc22a7a68dc00b0012001c68d4d1f804e00a458a4d1d90f220aa68dc6251055333e28f8cce9a3333d44264d178dfa1c1a678c00b0012001c3638cf09a2b17b42d74cd98cde3362689c00b0012001c28b87d90dfe20aa66ac02b004a181466a4d118056009c253844f08e9343e39c87229a1b08bc16f4cf3895633d2558c0590056009c02e84791902114428647cb8d9e2ac438242f3805600a42db85c919e5080608e80070012002c41f831910b6006c310820105e61f2c3c08637111a1d3c38a4d0b8c7e305c1f387029a130bb46284d0785961f22682ca89161e1212681c02b005217e42c74d018056009c67fc4f719fb114423d4cfb805600942db8cd5156933e625e8c6099ef179c54f4cf5889e2dca641c4bb18c11f26013802519051036206833907990bc63b387c905e12aa62db802b005217342e08aa899e72a7c4424cf198c220fa677c2fb05ad33b6185828a99d71274630887c99d32ef44344ce7852e0792672c22b04b9338e0058009000e33862a6882a99bf1cec38a4cdd849a08ca66dc5170e453366338808299af06e41494ccd804a00a46664cd588720f1a588c6cb0baa061458886de99a71c843918cd18cda19ac667c5210105333612c81ec999719b433580829993) (ReplayFast.packedGroup 6 0xac0138029051611ec17084eb0a02345c41f4a1789762dca420c50f0e510b46001802b004a0b423e4c0590056009400583c7077e1bac1ca8bdd00fe10121cec439196d0cee2798b66840308040058009000e1fd42c88523073a1c8c394865d1996006419d887c8eab2e2c16b433b835a21b4001888100160024003873f0e7220b441f87e30c6a20dc4108b9085a30efc1e184390c150806003800b00121f642c8808318c2000c4408059073a0454168820110d20acc68f882d107e1b2436986fd150e210a168c00700b216441ce8115001600241688201104d0b46003800b0012000c4408d1f05a108061338cf3035a1644004833b038e08b416f41ad800622042a5808318c2002c004800705720ab415a882d104e1fd43698b11035a0804426439d801201f4068839c8de7034414a4677905212a467a4201800622040058009000e080429186768403000c440800b0012001c10082d190ba20fa100c059000e1dac5f78a80835b000c440800b0012001c04182b9105a1b4c2a582ad104e318415a87f516221b240c287e3106220bc3868837141229cc54d85bb056e206c23f82d10fb206b435c8b890dfa09dc170820085a3000c440800b0012001c16885270cef1dac391883f0e8a2102168c00b0012001c3fa80031102152c069829503522c2c2ca81cf0e4219dc3a2888c835b000c440854b088a32643cc8265035a120c06182d0835b143c0d6872285a3164442d88530012006c2418481017e274414a8219038d020e56c828f051a020c0d687210e46051458541ad8e8e21f2041c28f0106001c37988910c0e06b41688bab19ed1bce00188810016001c0048ad917261ff404186f3003216e42a5828d035228c450b8837141234ac2ca46f38c0a3332041c0830de62b643e48cf5051e123c14680030ea92176315882a8f932b6442e887d097a1f2242ec0070de6020c0018ad9051a0a3c5d987558e461ca43a285a50c111bce3a58ad887371d5463e40838106224456c87410de5020e4388ad918c2000c44080250016002400380290ba61b9441b8a090106219451881e9037a33340d487fd0032152c681408395b2009c014885d10e22ef463080031102174c372883714e620c454c86c915b20614690808319c615b2041c0031102061443885d3001600240038621111218ac41f874f07362214147828d035207140e7823517920cc409e80828737000c4408c9d0ba62c5c1cd81d299c7000c6718880998b12b46624d21800622040c2800b0012001c6708570977b002c0048007000622042e980190d923184372883115322ef451288269a3719b43944d078c5622221a9c35310552896512882a9a0734a42ca4ccf8e420a343918231199d33de5d9872295b32b6443e8cf18976336639f86f495b300ac013887d15b2113c253847895b3002c0038009105a000c4408bbd104e1b444368c6110ea29ec4188a5d19b2002c0048007105a21f456c828f1766343a50bcc610006220437287e30baa285c4424ad995b212f443e4cd9907e0b9c68e4ad980062204004800700162ef441386d110da318402c8027004a041c6628103190204f443a84eb02be29ec67c84f3106220fc3ec8a5d15b1331e41f87d915b31bf456c4c8d85ce05aa630c00b0012001c14b8c61105a2ef44138c8d053a21b2646c00700160024630882d052e2ef441382a110ca0a8c430887d097a341a630c297001600240038bbd104e14ec40d8c11853621143a5c74118fa21f229dc059004e009443184c3020e040c640813d0a762ac43a5815e97470dcc58f4b0b8012336426d41ad8e7a06b2554c025005217c46464a318da62e4c4424a179726219242ec86910670bd414147eb883e0f52257c5b509261ca21efc7290d1e1c8a179c74514d105a63958a68800700ac0058009000e00a400182f3105a05a441f872d111a34840058009000e0bcc416800302d220fc396888d0e5e211469783de82d3002c004800705e620b40018029081622340b486451832102c44683df8e560f7a205c72b001600240038733108a21f43b58ccf0a42146c3908231051a0a5415b80d2880b056c2a242f38aae002c00480070816006417980030e5620fc20287310bfa211443e82b9146a285c257828d0c4f0a3c0e3807d01a5102e17980030e5617d420586f285e700ac0148c1080070bcc00185599122155e641887c85e7000c448802b00520bcc446873d0bea1bcc54f840b857a0f7a179c00b000e002400188910cea10142f187fd0b6e0bcc3fa883f1a36102c41388890cbe1bec213884505721d04146872109b708c40e344278d9e09041738b9c8817009c0148b0a880b016c015805d005219642c742f3857a2e8c2fe81ad8e82331a001c02b005206b4442855b0b1a188454f85e510e2002c00480070bc2006400187f505e6016c02e84050cba169414682950cb202fc554800b0012001c67586e5106e20e44108a930cfa19ec1208427108a21f415b8751103600fc071814718c214042538bb30a851016202802b005206b4442855b0b1a2a7c2f285e100061b6402d800b0012017416f82d90cb207e417d8301010208b42da833b071d10160d688850ab61b143948059000e136c5f74371856e056419441cb8e721c820d6c00b0012001c00187f515520bcc36c802b004e009401485910da6072c43683710032)))) (q (q (ReplayFast.packedGroup 6 0x83412f401b825a0572005c2e70e1500260018039006e0a52003c72b0e41000e00185590052000c205888d0e5621f45ab8cd10e41000e014800b0012001c41f805b10da1cbc448887d0976000c4408009000e002c014883f00b621b4397889101060acc41382bd0fea061417382bf103621f4366885b10a6009c00d802510e2175c6448847190231c427587d90dfa217438440258052001c004800b107e016c436887d0e5e2244398888d005600941ce405b8016002400381390032016c3a58890827321f4014872b19a5020e43e80290e56333a02dc02900160024003872d081620fa02cc51b149900a60058009000e00a424e805910d2016c15982b11a3220b202dcce900b300a402c829700b62244041853b10c1020e02d8891001600240038c1080b70a5c24e8027004a002c0048007053a0a84151884510ca21846158d1280b3000c44086d1005212740058009000e32042758ceb107e21f427987d90dfa0164381884700b6224466c82b9057a21b43fa8ca90ba233ec446405b800e0024005802919d620fc24e8c8110fa13cc3ec86fd09d6000c44086d100b21c0c4238a8d1006020c432805b00322d544e386d5110a213428d8c0b0ed2206c252887081071b440c285d50ada1ac436f405b90fa12740058009000e3354438849f094a213443082bb198901660038009001600a4415849d1902000c440800b0012001c315883f0a0221f2014c007001600240018881010600a443082b1104e0aec3fa8185056e21b415f882d18c21754372883114ba2a643648139110a01644468a690e6e20fc1738d0700b50166003800b0012000c440808300522184158882705761fd415f882d18c21754372883115321b24512402980b221a468f8028814b1cdc390402980b221a40138029014a0b8414540a5800e0024005883f18c2020c02c8869056620b40018881055e1fd42ea86e510622974156835310d9016e38286b50ad9016663080031102002c00480070da2016c0c380a5108e01644368225107e22242a6862f0aae20b41b58b13003101660018881030e1b440418c610016002400382b9056a20b43fa85d50dca20dc5398059107e326c1768b8880b301640038d0105f62a0408a814102760a540d481cf046a08f461a832e814b020c63080031102002c0048007151a029442282b9056a20b43fa85d50dc9029654687c30006220402d8187000e002c00486d118c20894171883f04e61acc370855880b7001c0058009000622043688c61014a089441f805b151a155c223436b86d60b8433b468b8282034a02dc007001600240528225107e016c17085570cef001c004800b01aa089441f8d010632099c09c88850106016416981bd0a9f0b64168c29500bb050408a405b8006211c003800b00120294112883f00b601742a786570aae20b443e82d10bdb1ce4389454f800e002c00480a5044a20fc2ab836b908e1f54003800b00120354112883f0632099c09c8885010631840158027004a00a441682d3037a17b40f382350646051c43e829505a21d3423d8c5f0d862ecc2d7871306771a2c2a14225800622040058009000e0b9c11288471a39089609c888506d6000c44086d118c2002c0048007151a0894446833b088f20b43728a7b0ba619dc426433b8e02000c440800b0012001c55487f519522ad425f8cfb156108965468139110a3184001888100160024003822511222aa43fa85d1195108962e686e4814f17b455540a5800e002c004800311021b440418c61108a0ae415a882d0fea17540c286e510622a6452e8a9b014a09cc35e856d0c423474004800b000e211441f82fb04490296630800b0012001c0418845057220b40018881056a1fd42ea86e510622a6c0c286d1067609dc05380a505c231840058009000e020c42282b9105a000c44082b50fea175437288311532111c41f854f0c42337a2a7c007001600240018881030a1b44670856c888f31840058009000e020c15c882d0006220415a87f50baa1b944188a5d15320614368885b10a6006c1b5856d0d6a15442a78d0b13e50dae003800b0012000c42e888086770b84630800b0012001c0418845057220b40018881056a1fd42ea86e510622a640c286d10d7a15b4310885d044b00240058007108a337c41f42018a36343a09cc13910f906b61c8849a8273000c440800b0012001c0418201057a20b43f1882f0e1a20dc50488311536297436985bb0d920abc41382bb103607240d6886d0a96318442d885300360b446888c8110ea12e44388373162e164c112833b0fb2340441f82e7191605ac0d787a10f4a1d7c223836b145a2b9c09c806e86770024003800b104e21b442d8853088a28ac573850f0a261e2468787a3107e32340d742d18016002400384eb09e614046634201835a21b42c880830006220442d88530016002400d80070fea16fc100833b05a20acc15f88271036061422887d910fa12ec6418c81107e13ac37e8ad1108e322465488290c6a1f2421c888c85a321f40058009000e20b410088750b22285c1b48373105212e41684a178676110c0018881040221d43f1882f0e1a1b5c6308b65162d0cee43e81ad10da020c001888100160024003833b0fb2285c41687e310622974518882705a633e425e883f19021bf42758ad09463000c440800b0012001c50b882d0d92) (q (ReplayFast.packedGroup 6 0x1f74480865f0dca20dc504859306d22b5c47286f9150d2a5e2cb89050aee1b2c46e855f0d8612741f18a9708e503fe2cb89050aee157c2ae87d30d962374059829701fe0a2446a819d15d52b5e04a808f06c60f0255ac6d3093e2e9c37c45778aee2a1e478848d12121ce45704577891a24242ad85770fba24040418597120a23e436988fd0d0e23c45438109093a1b7441b8a0919862b62543c48d0e7224223eec0950126191457b45778aee123448483e30e261ce447840838ab623e424689090b2e24142e08082891b0f8c04a8091091a1f745434a4b8c5615b23eec597120a1b1c34386c3093a1f742ad855d0abe23e43e986d3160223a455a88d5015a11ec07f8a4b14821b8207fc091011e0a5c06280fe956b1f742ae855f0fa6165c4828ab5052e0a8c15588dd11b206740598288956b01cc36187dd0aba2c044748597120a156c47c86d30abe1f4c02a81f9093a1b1c34386e1106e2824525847b01320b7a525c597120a156c47c86d311fa15241b188e50b8e0dcc37c85931202197452547dd8fba23d424e8597120a1b1c343854911fa18b431588930ada1b4c50188f910922ad443c47dd91ea165c48285b70b9a16ec48087dd11f1292e04a809300ae1fbc2bc857b0d391236380805500ae292c57a88f9160a2b5c472865b012a023c2ae85f70af60f041e3848d17b92c1602a80570cb12bd602a80570ab6196a56bcb0514962b5c2cb89050b8e143c2a48095012601cc03880750aee1a8432e88f10a2e2b84476844515e12b5e525870100aa015c32d4ad5815a132a3eec55b0fb9292e5858a4b12022b5c4788ad50b6e143c2cb89050a920254049807300e201d428d85170e8623a4476869f088a19743328af111f12b5e5858a4b12022b5436188e50bee2b5c2394a4b8d8611cc2878597120a1b1c34386c300e601c403a849d149623942ec8af511d21b5436e882f0e1a23c428b88ed088a2b9c47c847b0ab62f5a525c07500ae2bd458988f50aba157c1ea87d30972292a589c597120a2bd447486d5093a1b1c34385cd0dba20c454c80de96172bd45854a858c6a2a142b54b0b8686015c58588f506ce2c4c4808ad507722c76478874302112c4e2cb890511d21b541a1834f0d8e1a1c36185490b9a18d42b58a03106e1b7436f849d09460a5c23b88d5015a1f4c0ba828c9617165c48288e90686143c2a4807300e201d42ad855f0af223e447e8b6b0fa62b54480865f0b82292c28b88ed088a2bc41b188e495e3127c5914a4b8d8601c403a8a4a95ab0254049869d0e3a1a8a525cab10a59165e2cb8a4b0e7e23c2558c11309cd2a1650188490e051fbe1a183668d0f1a1c02a80570e562b5448483e30e262ac432b46878e562b5448487ef120a0f8c38986c3150a001c34386f117ae12fc23d8ab9868600a23f7cad512121cac3f789010e6623841f18ac295632ae439047ef95aa242439587ef0c8a0f8c38947ef95e223e43698ad512121fbc39580950122023c039807100ea23d41f186c90e26188458588e1156212745eb862d11e2286442e8ae10a861ffc50188ed0a1e1c3441b844509062bf405f829705522d8a585cad512122cf46774af18e56015c2b0855b0fba17ac1b383e314961b0c56bcbd708f52b5639580950126015402b870115ae156c32d8ad5120a1cb4578890095af23e43958ad5120a1cbc47888e115ae2b86474851b18c52b5e084849d0d8e2b5c56cc4b911c92b5e59086d30a92171c1b986e3106e2824583859295ab1cac4788ad38976042255ac0550ac601cc0fc8bb495631cac5254aab837a0aec0f54aa98d8a11543e94a9786ba1f4c22a80b307c611da543c53f11e129de0498091011e01cc0388075052e1dbc46a8105020e025c05c87d3038630cc0f582a111b129be05c8476949b024c048808f00e601c403a86df0dba0a5c251849f11aa239408380b918660a7415088e111b217cc5694a4b821223c2518c2ad050d285e1448285025e285a516c285144b0bf417f8064943b157c14482850b12162c09783fd142f08540324a11943e1c3462a48b584821b2439988b5147e19f24ffc731173927de16b82df024a2fba4e5c44f139527ce2af858c939712ac239444d87fe04cc032444b88961132283c8b90a0e13ec20583030e2922e638b8713060a102a44ec439097214f20a7c753113a0cb40a78064913b1d4c448c2570655223639d88898ce21c82442c4f318bd220605c828690fb10e43ab854690eb27045068568883b114420e8a1a90e302745d9486d878e32d41e14869825e02f2432c6a9194921863918bb30529217639c805a90b71fbc5704853847e1e1a3aec47b0eba11ca19bc337188d000e0018a1c908b000c658481b800632ca3f1c00318d51f660018c848f93000c53747a3800629da3a5c003142119de0018c228cab000c60e45d780062fa203cc00300f101de0018076806f000c01b407b800601ea01cc003007115660018bde8077000c01d4557800622e229dc003170d14be001865489f7000c5c2444780062b52205c003152d0e760018ad686d7000c44e43538006292a11ec00309f5089600189ca8273000c4ff406580060192041c7ef1201016e04a8091163900ae03a807100e623b4222850f13ee127436a86cb0126023c1b484810f1620e43718b250b6e14ba014c3fd06cd009e26080bc804b) (ReplayFast.packedGroup 6 0x220c60648d98d9e3422005c6cf001523563688cba91831b4464c48978d96301a42ec5df17d9216e3668b5e90b3170c66148538ac62f8a1eec2b519ad0ce619c83dc883715745ff40538836014a2bdc57b1571204e1e18415078d2016015800f001a00443fe47f794b21a1a345c09b0d151f4e16c829502822d34069468780560034008800f0aad195649b81bd135d15460078654805700ac47844c9857e132225dc36308f5101e156828c87c7032c158829086df004c05e42cf97620a3213cc0b9058a0a2211cc2af050905f62f186f682131d041674101836a0a3206fc73b15750306180871a812b15440b2856c81271cec38b40918b9a1b242a686231125023e3328a3c810b005405e4083953609c203ac54b0b2901ce366862b0a9a21e42b682e102f60a12038c16d0345016e153805480af18e457740558d92321a029c345072100ae0428adb00ae00ac48486c701220f8c04a805311ca12e429f850f010a016c041808f00e601c403a87430e8e030428b890111c223b402a86fd088a037c1b48093078e16dc36f8831105e297454d870d0902122425180bf11aa040405180b918660b9c44a89db04e223d4310817b0b19024e042874711c201543a1890100a6239402b805b0125037e042874711c201543a18901012a014c47284b900ae016c04783bf01270d3c1b188f510ea23f202bc6d501810156048808f052e0aa414e88d511ba12f45a74053810a2b6c47e8055080e02441f180950a7e00ac48486c70df6021402d808300e2014c571849f0e86145c48086250bb21b744188a5d0e0a0b844608d2c80ab00ac48486c711fa1bec049808500b6020c02a8057093a12f425388d511d20aa453d8831153229743a189010cb2189406f870511ea0b8446086c508a2114c58184630fa6304c16e40c191d2129c203409395d202161f180950122150c28b8109094e23a425d89050daa00ac48486c70972239425e88d5012a02441f185430a1e127402d8897010a01cc038885900ea23b4222809312021a1c2ec8837105e29cc386848315ce120462680bf0186030447c836f04f206a40de88d9055600fc0e987f703aa238411c8a55139e30cc0be875e84f30424253809501220f8c2a1807500e212f446a849d11d201cc47684450a1e00ac48484bb120a1b1c02d86d501262404343882f0e1a09e424147f7835206f446c803f1635024e08484a711d201c4039807511da11140158909012a02441f185430976241436a86c709722394287849d00b6024c36e882f0e1a1fda02dc3e30056242404a809100e601c403a872b0212127425d84a70972241447488e50d8e1cbc36a872d11c2240459080930dc620bc386805b0a8623b428784450fef2b9c5a04093812a024c3fb47dd8476214a203c095012223a41f184068edf17ac3328ba08d0f1b742db86868c7b05cc16f441185d218f4421440f8822103a3b6c45f14091a1e53d86dd0ede170447c42378bba00fc15282368c5b18d42e68812880f146c29f43d7880e104433d402b8e720f8c38b8ae115a62414343862102121f7401583d7052e2cc447082a7172623621ebc8f510b61b2436a849d0dc620c454c88fd0c5a2762015c7dd0d0e2b84038807300ea0f8c42e88ed088a2b4c48286d50c42025404885430a1e042424e808300ae191448083d7097a12e446a88e5100a1db44e288e1061630cc0158a2117fe20bc3868483017e2e3c55449c58daa020c3998af9106e20bc410870d09022d1c1b4824111b2179c4e247dd8d0e2b84038807300ea0f8c42e88ed088a2b4c48280950122150c287810911f227243ee88f50c8a240447e85530cbe2bc456c47dd95a6241447c89c915c201c4039807507c621744768445012a02442a1850f0212127436484bd09722354472880515ce2c3c57e475d86821b12343c3e30bd9165e5938594872b0d241ca448d8e721c5a041c083091903fe14a81e3051d020e361808307c61d7423b805701fe1fbc2cb89050da61b5447c88e913ce025c519448d91fa1d7402b808301fe1fbc1a78597120a23d43648095011e1f744748a0d078a0da41c288f90b761234480865f0c46035a246c08311ea165c482805701fe1fbc3ae8095011e0f141c288f90b760da41a786c90d0e1524246880b14122a6441b856b0dbe2c245a188e0891b020c47a8597120a16ec24689090a92025404985930cba1cdc3504a0d8fba23a447e86c301060f8c3ae847700ae03fc3f78343069e165c48288f50d921a1c2db83ab1452025c4f387d302e205d4513860511b2283450188370dbe0a841558b3f11b9283607f834f0b2e241404188f50d92123448483e30a9215ac31087c08fbb23f43ae80ff06860d3c04187dd141a15940b88175163a289e04188f50b2e24143438093011e24043058ce710e928363ee808311ea165c482848d12121d7442d805701fe1fbc1a786c90d0e29342f5883112022a642b447dd8b2e24143ae847f00ae020c07f87ef06860d3c47a848d12121a1c5868a2714ee21d4480475d80ae020c07f87ef069e165c48288f5091a24243438549093a12a447486d50c5a216c37cc6c90dba15de506857081ff020c1f188f50d861d72041c48d1212165c48286c30aba157c3e985770d96237405980830af22cbc23d4083952e03fc2cb89050ab623e436988fd091a242434385490106))) (q (q (ReplayFast.packedGroup 6 0x261409ac50115850366227845508a621343958b7712f21c84391866b0a42003a02ec0d9089e04d44bd845508a6213402e814b13da019416b82d903ee042c007866b13ce1ca20ebc0bb0515052e170844f026a25ec06c805d13ee20dc504883114ba1154229884d08a225dc361814b060a04cc092812b130a0b7c37e870502de18842c6858912f2118c3a187210d22151a0a5c84d0a5e01940ca820712fe162460c817905be16dc4be81a917de1b4c2a9859680bb113c22a8453109a1144361806100c6175c0b6816f052a017416f40d9889e27dc4188a5d08aa114c426845112ee2f544c286fd01b2188438282e113da196403082d702e6153a06cc45108aa113c229884d16e627dc4188a5d153620dc539883b0ee204d44bd898117aa261406c89770dfa1b0c2c6858906c60d94234814b12a625fc3128bb713b60b845b7414b9302297436c814b0c22075c168c2f905ee01920ebcbb11595052e37e897f176e0b844bc82d70e8e2e1c0fb87231786003a06cc97711ce21cc0bd816d02de06440cb8929127e176c06c895305ae0b7c17c82d081b31bf446c89db04820b9c568863b03ae0c74191827109de1d9c09b80d90f36052a5eac44f026a25ec5ea897888cb1b0c2c6836508ca1c6c5ebc305060601925eac7390a021c5c38983050f912f2636180650f922f9a1e5c3030a7504d6227813507962614228845505ae0b7c1828bef177b1c8c5c2c73912f10f2e09a89f710622974227897f176a21e209ac9f71062205452e844f08aa114c426845112ee07bc0fb897f0dfe15345c2898510f218ac42d86170c3a13bc27689790cba0f2c09a87858e861c8209ac97f0c56153441888151532239c457887313022fcc2e686610ada07fc5778785026a2e1c0074b85889e11444bb845508a621344bf86ff03ea07bc4fb8831102a14ec5d58981170a27c25d5c73711712e16227845508a621344fb817310622a6432e8b8512522e9e1468729052a0aec5d94b85889e1154229884d12fe05cc0fb865d0d861ca439087371302197c482897d127e2e2453e81430d0d141e3a685069523153443c862b0e2127de4fb844f15222e144be4a918b6e113c22a8453109a1b0c2e385c90b762594494897b03222a425c2c5b7089e1154229884d0d862e3c0e18add0b5e2e241c78665048a26040a085cd05be25ec0b78a9093ef2dcc36c844f08aa114c42684510dbe1b9435786b10da612744be8b8f038627dc5c48a85028a050409e80c705b20b7c5118911170a081c252893f15d225945d68a2497131b0c3378729084216d24fbc1f713ee2b4a5c3c51f19252e161468b8512a6288c4308bb301a61ce43a18729028226144c0865d12fe0b7c173862503de1c443824b85856e288c3a3886096e70a5c227845508a621345b9893f054204044944b73852e113c22a8453109a0a3414b816d036a0c6c49482a712a52dbe145893e93cb27940324b698d9a1b3c4a24b678e421c8c117842500192d965b2892f0b9226825b2c5bb0baa24c20a7c9a90baa24e2015c02b029d1136015844c942f00ac50b4a2d805628b2283c02b0a0d22e601588b8943b00ac50e40038056000a422c02b1089206e015881a8fc700ac3f147d980561f623e4c02b0f911e8e01587a28e9700ac3a54677805619da2ebc02b0bad003e015800e801b00ac0064011805600425b1c02b17f114ee015853a8a5f00ac29744fb805613ea5afc02b16d1111e0158446881700ac205439d80560e721b5c02b06d50d4e0158352847b00ac11e424580560912112c02b044904e60158138808b00ac02240478056011a032c02b00c92d1e2f58667070616ca5a1c02b0aa20034008800f007616ca5a0c54b0b7615aa59fc02b09f213d403244ad889e12b423c4b3d88a61154144818f006d2cd639986cb053a271a407c49f101d292e2a68a4a9663113c521851b094e033c0688729092a108c5428aeb045e2cbe16f812502292c963a18a9c964715742af882c9643084c145401f8056004400f4b1d805614942938b6e962700ac29d865896231b0c1fe83ff08f52c36015819d1956162c1fe8a1684c315042a283f704c128960158a24961708541098282961302d4161828686771a2419d4b058eb22c0e3908b0193920a5233dcb990cf52bde3ac872295eb2674396899a95e31cb4397895e95d70b5c117872895d300ac27f850300c92b8e27a84e695c300ac1b18c290b0e162c46283ff0426019256dc0cf05292b660c88be495af00540694ad38ce21ca255dc5e50b5d2ae61c08494956b05642a2471f8cd61c7a351c6050d452aa60f78616952f05b466e81a6950f084416b45358a6a1c0a542c02b001a1f6253dc5bf0b7224d253bc3ad0762100252cc3f107a929360fb82d68827104c1f6843c947b0d3c59a4a2983720a32513c12f0629284615e82df02e6071a506c14513912816015800f0022003441f49e78a3e25e24ecc04303d9274614689c9846215424e2c0d1092d15460158550921300ac2958bf9001e003400448d5953a265a208c6c7082118b6366862c8c5f18bc46a49058da231ba480c02b02460192208c72d082123f63668a848c5b1cb431648938d92224a213c731084d23e636a8d0490871b1c42148f580662742478c5c715e123b636b8a1091d3171c55a48e58da2329a470c2a1162123763668bd49107) (ReplayFast.packedGroup 6 0xe5c0d8807f00fa03446038391177d06c636a86d3019a25f46058397008e006c02e86d903620e44402809d03721ff4565830f16ae1b14507872902e2182411581e6861f033436986d512fa017404e86d9185506c636980cd0daa25f402e830f094e06c424a430f8da603344cb42ff89522ae200dc6d50da603344be8b85181a256c15a8c9105fe26c439d876b003614ac5b1830f049a057419842ff8da6033436a897d181a256c17f8b63123306e456548d5808e079217fc6d3019a1b544be88d5007e251c606895b17522e1448c82a3183a005402e86a50d5e126c3948a5b01a20bfc25489ad12da176457c883114ba05925d4cc91056a2e1400b82e1051a0b5c16c81b917520ca412981f88037324439d876b0e2e0cb4295801a981b1b4c06686d512fa303418c80cd0da61b544be8c1d002a017436c8c131857126c394872314b6034425382ff0eb1235639588d4983b1b541a48c3297f311e446280bc970b032c60582bb19ae2d8a5a3c47b01d611ca358c5330d6129ae15d8bf88d6314c423940cd8daa30745a38a6b037a30ac5658953186a15842ad897f109a25ec06686d5052a025c5bf87210d622e144c246b1853a1b5417388790c56211c4018a8d0d6217344c08c478e8625e2358c6d500ba1ac435286e50ad6127459d4c358daa30ce02e86c498571b5402e8c238ac61b1260ec03f0daa2d1c49f4c138a36265a608c6d30daa25f4606c201132d301e0da86f2980306e414a40cd819a0a52535c72b14d629a44c04a6b8e5606f43968733130a254c4bc876b14d61c842908b7e97ff10843944bf9818e0a4a5e5c6651a292d1e5a381bd0de62f2c33885630b6a0a542498ad297e70e2c01d4bef81a22dfa5a3c1bd15531bcc14a8adb16fe2d1c554803697d7179c2d84aa9871616d212ecbeb065d0276067845b093500fe01f825d01a2295429586d9155202743918a430eb10276068828f055e0a542958729013a2ef629580d100fa2e3c2d58afb0936116c03b4aa9807e097429580d1051e0abc14a807d0e5219940e381751541097601f86d504ba26145de814314f9097601f86d50da625f45f38aa912a62954156813d051a0bd412e4bed8cca1d14392425d865a0ca43a2825d04160a12554c6d5007e1b4c4be8be712522aa43948b9d8a4225e2554c72f0daa1b4c4be86b10d4a1abc32e866512fe26042ed862504822e7433e82e1103a205455482d697cf0abc5c94bcb8386158c007866f17952f96095815a977f2bec24d845b0ff92e66008800d001e2132257c2010e5e26c21c0c1c50aa219bc5df403f807e0a541c084af038a2e1c2a844af8da61b54521897c870300fc14a86d30daa0e044cb81c50aa214a44bc4381807e0a3c157829514aa0e040e28c930aa10e0636c809d0e461ca43ac866b139102763948231038e05cc5a2403f8da612bc4cb809d019e146c01f872905ff19b433587d882cb2edc4d5403f813a129c04e803f02ca146c1c08a5a82cb1b4c25789ad013a146c5428201152a26c4498872d0bb60bfc4ad82410e5219744d5862502ca2e6433e485d93921ca217fc2ad0e8e0a344e4872482cb1a94357870505c22baa01fc6d3095e26b417f8919013a02fc36a86a50d5e25b425285d9007e26840b28a8504022a544d889310e5a18d415589e715f2028c4188a5d0e0613ac3cfc05d08ed059636989ad0a36033c0b241b188461ca201fc6d3095e25b44d6809d0a36033c01f816582ca24c41578a5b070e040403d416585fe1b4c48c80bf0556176425286d30d4a08044d8872d13ce2be4051883114ba26ac29c84eb18bd00fe2b386d3095e26b44b685d905fe2464252809d0a3602fc13386a50d5e2a1410c820113621cb454a8931055600fc4f38af9014620c441b883914ba29cc54980e3028e09843a3895b048221740ea81b102f605943d0828b0f3e0b846288020952b0abc51444af813a033c5bf8a95168e12ba5f1c06506ca11ca5a3c5630ac200da54ac09d019e071464a87d893cf0aac01f86e5152a038204ec6d30daa25f45bf809d0b6e2f944b289e712f6156c2d781c50fed279e5f289650baa17344948981055e06f45a38bc91509027617f86d513ce254c5f180d3013a025c369897d16fe1ac43578be7130a1cbc4bc8bed0e422ca429987430a6225ec4c088fd069e11d25f6c4eb08ee14cc3904be996d611ea5f3cb850e41279e5f186d50da625f41568bc913ce2a125f2c5b70ba6177c4bd89290ab60abc5864be38daa1b4c4be8b7f0e512f7e25e8ae908ed2f560cb8288979307141464b7f8cde19c45424afb96c6116424d42ff8da61b54158828d051e300c06380c512fa07140e185510cde1ca42928b7f05fa0bfc08a8afa96ff0b5c16c811500be07e212ec22904b92dce09382d896df2ddc390866b15092b0e05a828693ef0c24183806490e70afc15e80448f3712ac52d448d8a021232303c607097e0af437b469192360aa44ae463b8a8e328c29e454f888e153c31d464b897e18045bf463b8e2a1c4c284881a8baf06442c545978e2e1c4c2a7c64b103511a62d78c010b61118e28085ec85f3064c188828a83af16d42d785e5071d052e0a5831106262f2206cc7c90e350176227845508a6213406c805d0d8e1b24365898512f624fc18081970297075c3e4846481b3113c39580d913021ccc396897912a6)) (q (ReplayFast.packedGroup 6 0x308c41e44e588a211dc0ee88511222313c645845108ee02cc29284e4922302ec428835f144a019416b86c503ea15922c1ccd303bb114448883b908de160c627845f19aa337466f803703b9337e2288c22970b0bd45c24cdd8c1e33740c7883c99bb0f343074cd588a224441dc846f0b06313c22f8c1b094e33540ee4cd992b218ac4ae45838b060d94630491188a211dc05d80b3122233645948cdf189e30ec362856300f2337266fc35f144a019416b82d903ea07cc0888cdd80f631b266cc91108a211dc059883d08a229bc23b80bb0166244466d8cd907de0d7c023860f187633744f18cde99bb1144428860906be336641e8a2513da0192488c45119b6244428b8c8a922333642288477016602ec1af8a2500ca0b5c0fa803712213366228847719b2337266fc18f001e07dc0d9824f05ae09f40f24cdd99b602ec228860906be289403282d703ea145c19f4cdb88a2214266cc51707bd335e46e86e710f1139653a82b309ca3262606cc0d001d2db628b8b6c99ab13940694afd95fa267a669c73f19b5334633b8aff08460e42667c0c71509259614680e90529243e4878c7f0946259260dc4bd14dd046e08d8322852715445428292947728ec60d4ccd8c4a19f2665c09b006d13960a2814109c9331e05b8bde998b092410b4cc393920a4a65dc99710de25a25e3c125178d07860f08328996f06fc14a4687933227e44cb45578d0e214c2ab4cb5812e00da0c6c18d03c932ce6468cb183720a3414a82bb18a132ae33881bb0b69329e3948ca309c132960cc82848a2b145452d4ca3883e2daa64fc9a70da2253200dc295051a006c01b47d9801a1f6414a4c9b852a0a34158887099330a3c1468037037e2a120eec9110c1e0abc1e681dd0525244636285a10529243e488849f121d323600687d90aa20a52645cc4f06ce0fec2704c8984a21a7a643c5250a4e31b2642c5170e8613cc29e4c838aca05dc00781750cda1c8434b82328df3061437c4b53936a25cc4d789b9130626f429c885996a62162640c99f133a2fbe39789568cef148c5f7423d847a0c0c33b4c7d8cbe109a49ec93d129531c64db8975130a26c442c89ba95e331c457889b90e622582638c963137a1ccc4dd4c6f93ee0a1a636c011193d318e5ce89a70d9a26f2630ca2505152ac61dc847692a71b2c3648944867f1db419f84e088bf117c558485f892e31845f740018002217a4a8c95312a2256c42c895e867f2dac19f807a96d32da46314c6b855a22c2631c9a90da2253a630c0cf070e00ea62fc3ab18ab0cf41c74c518136034a57ecafd1335313629284e1188f117422f807a986b117422f8078986723343824c2b92b20b9c4a24c25984a1b1c367894c984b26f4365894e983b25d44db89b1130a23a44dd4c138da215c2608c6c90ae1301e4668c071351292e3668a4a981b07dc0bc4c07936e188c4dd493f938626722b4c9a9137615a44db493d928e24fc4a4885912792fce2a985949787001c5e1898297df115c24a4beb93ee2fa615682849787001c36b89ae977f15c446e8949030a24ca5d4c6dd173b1b1c36489a8970b0b0c4404b6d8e8614f25b1cb6d1346154c4d046f98a9a1be257ec73112ad2bd657a899e95f701746144af9852e0a42561c12f05b92ad60a082de92fb1d5c55a4929800e16ec03a8a410dbd1f3e2fb8ab286d71d44636836a8f97001c396863511251dfe12683308dab1b2457e46d388a2107620e8b6b09cd09d6365800708f611cc051849d184a09d2359c4f708a219dc38987c9024a04bc20e8be909cd089e34f8699044e080c2fc825a8d5f01944fb8ac28d4b12e456d452b8ab606dc5f544ad8f9e0c5a204c0b9095905962da85b30ab6184a09bc55b0bce16ba06dc769146614ac2948a84807f1cdc2a740078daa059435280070cca311c390401b818a0b4a003c6d50d4a25e436986d500361a9449489810bb60594003803f127e0a8445788e70d661abc4be87290a3e2e6410c87210e721d1c4c2895305ce090457c89db084e1f2c423884910962a3441087710dca2d6c18e83230812046406d81370efd2be6312897e92fb148439446d38daa006c35289291302176c01f893f0d5e19744bf897d0e461b4c39c8747130a254c312842695b7156c2f28ae09573241431183e492fb1b5435281650ce219bc5cc8145171e22160a182df1786081e10381f88da71b543528978800f1cac003866f0ce22e645ce87228d4b02740b244af925a176c4cd409d813a14a4257871d1212071414a8aa90926214a257c721013a14a43388908813b12bc04e87290b562b6a257c72915a62fbc5c78bf315f60c3e01c829482cb1b4c0b289ad0daa25f4592899682cb1b4c36a897d02ca256c648899682cb1b4c01f8947182226c439686a50d5e0b9c187884702c90c3e01f86d3128e30444d882e7003624c418784eb05421b544be86b30d4a1f0c13a80a318be265a187c6d3132e1b4c187898b007e251c00d893105421b544be86b30d4a1abc648895b095e08044d882e715a2211c3e1827501462212187c6d3132e133436a8b3112f906c63a28722819b08b414a40a58cda029200dc6d30daa03344be8c1300361b5436980cd00ba25f401f8c0b036225b425482ff092a125c06880cf100a21743fe86c50e522fe40b8822b075a0eac0f341b180361b5436980cd12fa) (ReplayFast.packedGroup 6 0x216c170817b09d60b6416b84dd021a1004032821703e61f625d3c60f08a232cc07f8caf05b20b7c5428b3f062a08b42738061174e00541ea4ce78d1e1ca2464cc63000e16dc5d488c9127e181438f824e89bf017c26f4ab19562019203aca091042198c03a821d0cf92bce27b8af299cb084410681e499c710f41df4b0b96162cfa639cc73167d04a6094812b050d33862608a6e99bf043416c4cdb83e60b5a5afc4f7088e1c4c2058b5f024a334e3698cfc998b020c4184cbf88a211ca642c08d010e239c1b983a298e70bf46524c5180f60f5222bc111195e115a558cb3f08a2137c05d8ab0989b206c38d43eb87d615aa61dc0330062166261ac4510972235260dc2fb0e31048609d812102b5305e67e84c1186d1f7e3ef835496a713cc44e4a87830a292a50dc0cf06fa00ea485c2a70552242a4f1c0b319f927364188815133218542a989968e3f13042bf40c5818a00da301c49d0afe288a2aac5550b2515fe22889cc89bf114405d89e289af11442798c1a834715fc0d144d385a20b6222bcb3f14350fb61ef85170bee148c1f686c3109a0f7c5a984d509a62b8c51243ed984a157c2ae85f70bf216dc1ef85250a4e148c28b8bc3127e0fb43a28b770e422dbc0e38b1d100a00345cc865d15f21b8c415882914822d221f6c55d0c06044c65782d9062a018409983d508bd0f4e0868314844f02942c68457032e067c26b871f144a0bd413d82270d2a10041e98c1705bd0f4e26f86c4844f0f4c16f81f9044e30d41f684e687a7044c08883d316ee0a4a38fcc1705ad115e052858d0bf2229454382d70e3e1d1422b810d05bd1c7e0d088a502da0b7c086811108ae2edc38f800e976f19b4128823287a70f4c626471f8a4a1c7a5a9cbb705b1135e052858d09ae1a3c5a9819f032e305c16f84d50e51305e0fc8c350d892f4e335869e89af02942c68b53033e065c26b8a2505ea0fdc11382df176f13541ef44d785b2135c3624b53967e2a1e2fc8a4d914a2a1a11ec23d0e2528d616f82331427044400749e3967e11ea22ec45d09c6138408683d100c90ee608983b90ed9274e2288b3f08f6009c239495193a601ea0bcc2f7176205e2357c2c30d5d007e006801e92472a1c0d041ad80222a140d648d589e611ca426c47308f602e426543d387a601ea413c3d30021089e5c582268c0715742af8602842f2ec410b445784220c521c3c45709d2044c0fa81f300760e1c3fa480984220b6a2abc55d0abe00da052c1a30aae1ca4651866f15a60294279845109d2044463647f588ba004408884e88c032584173894c842f085c0e343bb97e6166c1b9896e8347068c2ab80a507f6336c639879b0e461d0437584f3167e11c427c846b08a218041dd8caf0222057c0838c51051d1de62a5886e8347029427984f7167e155c1fd81a30ef218241ac8caf022620f40fa82d705a22bda0d1c0a509e613dc59f846b09d616dc1b1835d19a2068c5e1893f184a1de457a899f195e2d4c08986dd106229743fa81f505ae0b8435387068feb0064414880910551de62ab83de8dcf0b4416d46018fde1b1210bc22d042d17f61818a128beb14e44cc45e98dce292a2abc0a507df13541dcccaf167d0ede0fa82de86cf339439042cd92a22572163c2c717a22522163cbd1182e24ca0b8c2d102e201920f0c2b503c22b2a052c0a508ba1de210bc229042d05c60f98cc4814b0b1c3958723014a0b1c395871308a2068c60a845f09ce30ec0868cd30a4a1c844e4883d1846003c42881f7083a0b5c57e86c502e20b341dc8a34858f11440d183ef058e1db419f885119160ee423b86c510d205d44b242c7814a0b1c1f78451182a139c0868c3b08be0b8405281a3076e308c292800f10a21b140b88175083a0b341dc847712ca21a2166c3670c1a018c18a8109049a0b3446a441d8e7a2dda1dbcc1508be0d3c2db882b104e01ec41f86fb0d9e148c42683b70032107461986250dce2f4a1f7c0a508a2155c19f89ed07dd155e60a845f1876334c292883d084f2934007441d9056006431286fb00f216dc2f185fd0ffa19cc3fa865f0e42109c65f43b78b6e17d430085e90e7a1fec41487fd0e4218ac1b986d70cba035a1d5c51715e9055e0ab887c836706cc119424f92461b7a052cbb719b6114420e8111075602943028c4f13c6003c33681f70366093c11940a58756114420e8111176e336c2ab81a30c1e0ee41db86770a4a3214052800e990b321420e810d190e19b40fb82d719120c5412581bf046532263368745191119de2288ca68757114466d85570c1618241dc83ab0cee10740888ca70a4a32ca66ec9b5137a335c4d34bb788a22eda66ac517190d2ede19f8c151223117c48843ef89c2138c1f7810d00c92ebe08882de8aaf114436981110226155a4adc421084a16d22abcca70a46149462f89110ac6003c33885569223145c41e482d8ac630340e0800e82f307d40bc47118df618943888bb68df320b441387fb0fea1be441546e98e8e1c8a301c0390035160e40a861689cb1bec4ad89ad08df0b9c5db41a383460fec2388b3f03bb28945d78c60834711441a785b70182077442884e5077211bc25586e90dde313c1b382890d8a117c61d806302e2068c41480790ff620fc03d884d0be2180c40286cd0dae1c8400c83730cba18d406b44e58b06114423b80b309ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1cd4329800b0c0e12fc22886f7014a11cc1f7829a80732a5c00584bf08a200e45fc429b8e521b14146817509b5002e43087350e7e267c00588610e6a2d9c228830f02260ee416c852507de33d436989e280172d9c430872b0e7e1cf44ab873508a2301c329829b09860b2415f86f7128616dc30680a508e613ac0058847101a0d2c394828d0cba06a44cb83bb12f10a6e5b388610e561cfc39e89570e6a114401c894305360af41a5872916721fec069828e86971494293829394520a4a14dc2e7180e2e6c1a584e510f2276c48d89330d720a6c450434b8b86211c654892c8073114415986c5165a325c0ba80390696189c0dc8c7d18e6138263ec5250a4e0042615c6fb18f92e6e5b48c2b199d2c2e0068011006915fe37d865f17350b26261845114de02e41648b0b09860b242bf80a50ded330e22884bf18860d8c57084f5072a10f41de486190c21494391486190c2338a65ec57b01492186390886310c11bbe1ae8c050dde2fe2434c86905b5218603e89c9045e2afc391852310c12a962928aa496cf32f4690874116ce2afa65eccc30a4a32f2661c1091a421d0465e82b90a461c845d98cc29a431d045604853802e003c1c7867110a507062b1800f0ce2070268fc67100f20dfc4fd43898cde0e242d64d1d889a1a725fac07d15f12b36566800e979f13741e886e695f32be416f4baf845608a42d742c792b22fd416343f182260fc43b6446180c22f3a1f8c3f108c1104e01c803b0b6107062d781c102e62ebc5a1433f8eda138419f803b006a104c1e04d19857a2e4a68bc5b1139216b2656c41f141e13a40898cad1191345615e8a2887a728d416b82df041a0f4a689cce705ad344651289e90cb1342e2a986169a13171440043e5936226a44dd8963129e0f9449c49478aba157c03c44e5928e13944d54cad8aba157c03d4c83995a339a27ec4fd12d6320c4d04d07852a341634582de9a07096c101820d05ad340666d806499f71db40fb81f308ba01e267ac6c5061e1574089845f07aa32bc67a4cf999ee161c1f98064861f283c362855d0aae0c3a67bc58b0426161a67ac0610629333e6038ccf134933ce3fd8a06910f1c0c4cf4787910e230c47d878690ff21fc45d88f30f0d25b61ff8658806f00ec01b849a926318ac4a443c5878a0f0c1fa843c8b87170c4d689310bba25b252cc4e914b2138a5c8c9ad1262188c5c84cef8e3610045eb4ceb87a22f5a674c211034d339e10a83149117032c4454ce395823232667c9a112b224bc4d489a30b8a090437d865f13fd32c63b6845d105501de2938076995b018402f8658966f289466f8064945b28b4143819f016a0192584c65f136d2be665781f88aab1b5c1ba85549583149c39143e587ca2cda54bcb2d187d08ee11d867c94230a3c50882948d371a84560869a90530034008800f105129e6129819b124d208e262843910452176068885c93cf2a1457c41a5952e069245ac2a7116911be398846e8fcb12944f3477986122c222cbc5bd0ef10dae3a687e509f6165a1a9c75106d629e41a94051811a014260bc035182d139636784e495f3154457c4a9791322a5a45ac5d1116916e60038cac87d713dc1f540758b7201d21ddc6d70775093e003824e88df1bec2374c4780fa32c242fcc4710bd279e2ef89e6910b01f444249098a522422208c0070821224e00388929087001c4214b498dae2d223bcc6d70ef12546623895083bb018c0ee4ba9800e2ea2494c6c9125121be36b886e95231bec54847cb8b9a1f2a407c007101d0246003809090eb001c43a462d800e18b2470c00711c1315e0038c5696ab001c5aa4c038562300a65fc5210dd11456253851495cb158c5724bd9889e0bfa55dc55b15751dfe15a877e8dab16ec36a4b1387fe2c4a56cc55f15b12b8e2288ae296831b245a04055800e015202dc00700b5225e00388968ee7001c3b94a21800e2882544c00715111b8e00386e28dc3001c37046df800e1b7a36ec0070db9270600389c0974f157c5d34a1b89ee32fa4eccbd912ad243e36c890e90e31244438444d842a1132493c2cb13b1198e044808b0645088e33182230b29172e394828f0cda19ac66744b38966125c50d84948b87249c2e585c31269249e4b885c5124d28760cb8a1c904b1ec44124c858b7e292a641c5cb125d31be10987149433200c50c4c17807601ec671467b8cf61c0a206c00d081901ce54c8a5d00e51d2e22884f70e952f66399899a974f19440ca858c879b06741e6437786ee2d2a1f5cc17197d0f9e1f383ea95630ac406948dd883e19ca464c423083e0d3403d47fb80fe01f433947d98aa62f621f6c2c118dd08f63398728844f094c1944217842e0f7c29285270c3a08f40d1869307da089a11ec645047901de1dc8076847b1cdc11e43f187e213a212ec2f5170a097210bc21707be145c4ce40239532297440a8022842f085c3a287d90e451fa647b8c8511c5085e10b83df0fb31494293861d96de2c0a206c00f00221fea10bcce70fb2085a011c6fb10b6237443c862b1496008c1f382e1023e07fc16b8aef03de1fa430b840d0c391f6629185270a4a1a4c05286950e8611443628c83069600441f7884d08022ac45128cda842f339c29185270a4a1cdc34980a50d1e1a543a185b7119220c454c8a5d174e18144cc8995133e149c29288791496) (q (ReplayFast.packedGroup 6 0x107c39440f785aa089438d4023803e020403e802301ee2bfc39189c9045e03ee5c082d681ef114400f84e101022dac005884d00462b7c271802907e2043467d80fb128e33f42398cf9186e184407e80f7049a092422e883d15b206ca07dc00b127e007c01180fb15be114427083c9005226fc6038ba9106e282463887290cba266437d89cc81f71cec3a540238046007c68d40238016008c05ec759003e1c8a011c08108a2007c2708b6b09c633fc50d8123013233ec5a280bd01fa01f404089d10e51007e014800b0a4a149c28b80fb0716007c27c8b3f09ea10ec011872b190231b412b81e51912113429782090656183c0f18bb6804703ec014800b042e007c66a85170a4a19b416d401f8a2e149c2928c6d01f6007c3958b76803f03ec1c585170a46143c014800b099a05e40118527001614940bc801f01f600a410b85170a461144507821b182a0d7422f80788437114467e8473099602dc056852f1646161a011c9bd136a008c4d341e58cda1d14128869a804725cc4d785bd13060dcc2a98903127e2f0c01187f11016121c356859882f303ec005838b0a2e149c292852308a205e45ce8c250d8e213450286c5182a117c4a3417981f6002c2918517127e149c292850f005205e43a28b770e4220145cc88290cba0dcc2e388ed105e1b720bcc5270a4a11442e78c150da6117c0bc835d141e0b1a0bcc0290a46149c292845102f21b141a1856502ea326414a82b1176505e608680fb0052002c10b838b0a46145c49f8bc30a4e149430e8cb3191a1c7427e81e5087605e403241e5869e0d6c23084270df105e612581788347043409782d882f31a7467389e881f70fbc10d85170a4e149401482ff01f6068c60a835d06ca1b4c22f810d00ca20f40ca800f03ee157c0bc858905ae344467340fb843633f4291800b0a2e114423984cb015a0bfc4268c25075600a450780fb087e2c7207dc451141e33f4291800b0a2e11cc26580ad01f602dc07e80290a4a0e4c2938079128e0d2c1a683d119f21d6403286110e42066c12389c903c910fe29385250a4631f44028b99105220ac4748018869733f42288473099602b403c894709c90bfe10d8517087e148c0058451141e0bfc60a835d08be20f217fc45119fa11cc26580b7015a1f2417f8cef00f2137457c421b801600a44df85230a2e086c27584f707561a9c1a5421b801600a44df8b630a46145c49f84db0b4e173c1a783430aca07dc16b82e10436301c1d58c63133e337436e8831153229742b58c330df6268a10dc02909b6169c2e783430aca07dc16b81750fde018c2bd86d30a46149c2928845146e1c7451a8cb30435173e00585170a46114467e847309962d1c07e828e8b8727644ce45a78a4e149463e800f0ac91566192822d05191396228834d09ba0f4426944db88a21b12014c0290a46104a26ac6b50c3112de2ec896a8967173c4d344ab937617344d44457937624e4400896287171cdc5af434b927e301c631899d175220c452e8886805300a420941c181660a6a014c3ef0a4e14944298517038200a41a58c6d1756002c2288b7700f21d14349811308be029416c83d5109a11821a5c02903821994228856118fa29a434b86930d2a0d2c26e834505be08b42da434b814a15841a684e70802169c0868bc500c900a62098451165200a2124c2f704920ca217fc7c90e3633ac67740298a4a0704005861305fe317c0528cbd005232ac63e42ff8a4e1494646800b0a4e1494429851708a2222417f834b00f2044c6698ad508e50d2e228834a85ff2cfc27a84f709aa07cc3738758838311441c58b29189e0bfc292852703822b3462a86651a2e2d0c4fd87ef00f2044c57142ff95a6322c62783890fe907061c585250a4e145c60a81c118aa345c2b0855b05fe117c03c8c8687170e2c20943898ac20e22209cad30e5219bc22b8c8c87cb114459443c5936a269c31589bc85b72cfc27a84d503e6092c21d8d1d05b50e2e1f785250a4e0704005851708a2149c2928cfd08e6132c0568c6d00f20d2e2b086c4861f26e44d289b3129624d42a688e0807306144a6400b807212fc00585ef0de21cfc325845118460c3c649803588a20fc41a58359006a00ec1e2434b88a211cc27a8c17087a0dfc1de430f88a2002c6118039097e17bc37885250a4e1c745a18d1f02260fbc3698472807300e400585230f360e2c1c684ab08a2308c1f8855885ff13d427b87ef0ca6029468b429b98c20bf410282dc807311440058c2300720afc15e82b30536156c2f18c3f0dde104a14dc0390536313c228800b18461b142b087ef191613d448842c780f2323214dc2b3057e002c0be86ed154a2b044448c8c82fb11442398bf907de0ee201cc45100160a6c00584c302fa00e214dc6c50ac60a3c5e4868b15f100e600584510986218c62986f70e6a194c05284730016114436283ef0b3e1ca2005cb6708a22184395873f0e6a1cf40058523096e12ac50080cf01a200e417f84b30c0e21745428a0f15fe325c1178b63180e19745b48c4117f20b5c1f284eb069e0b845cd870b108e21244018821058e2efc4cc8a7b172100e600585230f3612ac22886c506923342005c8610e7a1cfc0058039097e22a42fd836310e6204c66140398016114414d82bf00720d64362856502ee05d468342c98d160a5214dc8610e7a) (ReplayFast.packedGroup 6 0xee1d7869c804f005400c838b003e044c22f82d907aa10d41f98c8908c1003e293852518da007c007835f06b2009c2938525048d003e01385270a4a006400f800b09be01e463e8551001e00ec58580f9042e0f0421a8065017a03ea088c19f0b1d03ee22885a70d8903e633285eb0b6503de29787ce80f30fbc0138cfd003e1c7c2918bb3051e0a5413e822d05ad009e293852518da006433687b7004e007c1ac8079003219b4292838b03ee06fc1e9402787de009c00f40a58baa24d204bc44d1641014e2ff85d68033007c005845100321cac02983ab15ea13cc25c84e10a7a10bc5b58c3480a71acc029401988a200642798517194e007c61a801880f717942ad8cf680ef1fec394402985962f3200cc029014a006201ac19713e50066005899d006a00a400f801906b20d7c33b8b3f08e20a6c6308113032620f200cc03500322cfc27a807b00ee044c0e0407b85fa27b203bc03500322cfc17e8cdb012e002c0148077003e1c7c636895100f60d24394841901ee00de0cc8238803300dc0058029006a01dc4df801f08a213842718c4b0222180c5d48831102a006403182fd01f2209c3f5872881f333ec16b401988a2138c08884e1079233f44f18c07001624041e78019084e0bd457b401988ba20fc65887fd00321bec3ec4037805200d400f871f006d01de00f800b08a22b4c3b486c50c06158c2b080f90e5201dc337859f081a0fc4502833f191e006427581e281f3114427b80c109c2278c1f98c50806b00a401a80a587ca007c1b184510e521b1465686730772251a04bc111195d00d60ee84f70ca62cfc014801f0016114404b835908d6029401a86c50e4615940ba875903ea03ea01ac01f08a22b4c3948ca30cde13a45098034812f077427b84f5167e00a400f800b012e03e43948a970e461fec0be875909520b440698aeb05ae0a5453281f5038d03e60148412812f0774014801f001611442608479012e03e43948673084610640d240f980521ca41188964812f007c26084f709ea2cfc00584510e5219bc21e809702222b042748a590eb20d1452286e705a2054407c820306510776014801f08a2138427181110e52107c65189c903ba30dc23a84a905910776228802909c6044439484e1083e2724651801f0982086a04bcad3048a003c58583be80530fbc0148451012e149c00f836313c6149464689470d89025e014801f06c633f42288c29098230dc5078af9003e00a41b181dd045a33f4124809705290926014801f06c6009a112c4d50c350796365827683bb2afc0f2402980162674293852518da007c01485270a4a114433881dd044a0d641af8c1504920fbc2734249972a091e03c8a25084d08961f781dd0a46002c00f80290e3a014c29384df0e3e08ac29289e31766097458241dd87de00a41178abf001600a433889bf16c6007c38e805318c6149c2928523044a0d3c1ac835f0da601e421382e105a207744188cb3049d07766038a9914ba15ac2b481dd134626942378958844b00a411781e5003d086e4b2847483cb11442398cfd098230dc434405389ee2bcc389871700a6085432b402987de00a20f1c6fb0c5906b64db854d135106961de83bf0086182a0d1c5490d8903de3058045078100a62938525191a03dc0148a2505ae07cc59b40298016148c228801f19c200a4293852506be278c5d98a55160903de0d280f705a2337c680402799fa068c01340f781ee06b400f41dd9292252c5dc894e835b0d7c031806108a22ce44e941a5801600a43ac8720804f1144239802719f903de01485270a4a007c00587210eb206b40d283d505a203da0d2c75900c60694416807902262afc2ac82d8835b11441ac837f0ac216d41a6822d179d00a60d6801f01821c6c5eb8303060a0d7c4e9802919fe004c55f8cb5019906b6291801f08a2194c5c681ad19c22d1453e868b019906b62938525003e00a402983d517ae03de22f842700f1014e228835f07e60fac2734029802a0d644e983eb0bf9008e4bc85971329007e00f8b61003e00a4228802309e613840298515003e008c37480f682e312f463a410d8b82171c4b840f78052007c011817101ee114427984e1021a0bf43948aeb11b9043600f802301ee135c527868b021a044422884f309c201941e78b010e5105c6527811108a213cc270874302e210dc21883d50e4e209a0b8c743149e13cc5b68543097a048207bc4510016007c01184f3149e13840888729083e328c4e4828d19660a5416980e9097a11d2011c00b0046267205ec19f0c92163a01bc45109ee1384271810d01ee1ca45a28ca3186e33fa011c0370436008c27a8b3f003e00a45128aeb017a06c457f81dd05ae19cc23681f510bd00de05e800b004613dc612821b09ea2cfc27c84eb003e00a422882f703622bfc1dc8cf3133e00dc24e849500a60e1c16b403783ca283c01b855d06ba232467b81ad0b6e184436e819b106205c452e862103c5086e05e821b170a27843458a548437002c014801f00462cfc27a80bd036213dc1dc82f7127e13ac6128c1d0e520b5c2698aeb0ce607d426c842300f6106c0f2c9bf180e2ea44188a5d03c71c0c37d8998817b008c59f80bd003e06ce3948caf02f319b43358111191902f6005802309ee02f207ec5bb0b8e25aa011c02308a2007c27084e30eda0444413883d001e))) (q (q (ReplayFast.packedGroup 6 0xd9c2e2829f02fe0e6e498894482531d4c18382570eb60e6c09442f5924224e41528963180e0aac1e28753053e253c14b82f5060e224217ac93912420a7c4a782a512c605fe17a85bd06ce05fc2e2c91b0c56245a2dec939124205fe15583c5192e01c40bf45b388ea1c922d3c5a70282004a2d3cccb028200522cfc74706610e36253838d09290cbe0a9832e8b2f25f464484748afb064c14545738c921f3a1f8c1590eae0fc22b7c43715c115ae15981c3051915a62ee8b5a8ab312fc5fe41a182da0682263c4c70ae5155e58683cd143a15462ae80088963056415b833087c711641f184b103721f8a296c5d50db90b8e15a832a8297052c0cb80b2830f18e4171818710ca27ba293c4a915c112c62588c088a4b16840e1852381661b120c0c6d10301026e005809a82a31b240a8435b8d8e0d6a03bc14300ed145e2e28c2a821f043c5fa42478a02091a237c6cf08dd14560058b3088ab114c613411580162fea059c453022900260598008821f043c00440cf819e0022056c0ad001102ae0558008813f027c004411588aa002204cc0990011005600a81148027004c08a40d38026034a22dc45b051e22f42ab86c488b70a3c22c845b001603441468173165e2ec2281c51b0eb113f605b850306c611f227cc14706450b5617082d489eb0564262853e896b0a3411484b489d3197426b44e781722c62261c4c30de913965ff85ac83fb07f43ed44e38172330200ec56f0d9a0072270c061171a313226fc00b09ba1cd426f8723111211d435344dd97b613744db44df88961cd404dc7230e4210943fd8673160608bc16b82df060a026c08a42c98532225417382c9108d069e0d38ce918dd098603f81530a3a098226ec6ff1325136e4ca89990c46266a26cc14516dd112e3a4844b088d0286050800889af1d0439044b796ee12d2193c69d064e1a621b3c9330c5624ba196c73b0ed62dec2438720841b0cb4106836684a3094419844b58e4632fc25a422b8ed632fc390851f04563232199c1590e9e0b0c18583330ef2095c20584fb096d13560ac84c50a8d134e1858be8819b03340fc44b786161d4438c44b58a3e3232259c0b50ff1096e12d869c8943128418883130f9213ec2f644a18e721c5438b865109f502be057800889271c8c23ac51f08e9121e212826c88eb1484646446b884205146464469802e158c23444618afa11ea22fc13d052911764238a8d0dbd116622d84590011073e55381ce88a306a458d41cf848217440e7444b97ae1d2453140b18162002221fc49f175105762ad8a9f0b120ff450b41298252057221bc45508a60024361805386c6014a1bdc49906f6125221ac90f1306247c2508972883f107c48f8b2908aa114c227800918fe065c4b985e5185d107e20f85e5121e113c594442d95d22f8a215c13d0a7d107e594845508a6113c004890f032e30ba209c9890b9a263a17fc2c117e227dc17f402982b2131401444058cd2199c6464345868a290c28d850301a21012206c4b91851000e001857b0d890fc61658a7e85f314ec23382f887df11cc23b83fd12010fb623483470b610fae170844687cb175454343d58cbe3422124c73904910f4e37f842a879f179c1e743d183320c4411c43cf8ab616c21e4c2590c0a2e821e0c67b174a23f21dcc48d0a0208542f643af88662b221d5c50108ed0e4e25c850118510e2e0a280d310e228521c3c4ff17590dee24981451a2d0dce02283c686b7298436f4357801623aa1a6c05f0a190d2e4c489930c5626321a4cbaf158d0d1628d853c867f32bc51382d886532f5c16c42ff994a019217ec7331381015e31b805685ef19143e742db86c612fc621847d0d86028c2c582d582f609c2164c1850ba218d447242c7828a09b214dc0650f922e5a075c54b112500461ab801106f603aa05ec0bd14a909b6005852c82ab055441a41d9937226bc4fc89b481df0dec1df40bd817a0b2c05c8b3d08f20fb41fd8ce081d710b41e040bd81de12d407582cb05ea0a0c16c8329169a05040ec80bc849b0934194425d831e06d40f441819532292c0c0862f14ba153442d887907ce09b417787990efa112c278424b8e260fe42a342498e2a1c4c282881a848f1d3444e423f841e085419741fd8f6607f210dc9250556243210bc49f0db9078e2ae86c483bb2ef437941d78ab617842d641c1836e2f2a0dfc007136e26ec2e08bf2836720dc5048595132d0546003854d0b9a05420d2c563116105f610281f882f308fc314867c82a31e6441886dc814b044c4dc80a51349044e4688c77126d044608889b9134a174c4b84111822212cc4b941118b9a12da07dc9970b82266a07cc1390336019205ec28d15620a5203cc55b03ad00ee50586e0804f265c2e38968803f174c4d0401994721a1a007c999132a250c482892c8017007c00c800b0a2e1d0c5a9400b80162d8400c800b0e5614942938b7718d900365b286de8017003459f800b03660062006c4510016138c00c81790e52002e005801f003200ec00785250a4e00340138c1508be006459f824b003e0d8c3368a97038a16cc11983a704121a7201dc5eb042d009e0078019003e00ec2fb802713c602cc59f8097022100ee00c85250a4e003c006866d003e114401389e301662cfc23c809704962a5c2f581c5007603e2013c3ef0a4a149c00780270019) (ReplayFast.packedGroup 6 0x156c14d46318c820a0c46982ab00b22a244188a5d0d8e0134035804f00d2012c03387870df60a2c170884317721884318802a8507016431988df05062c5448342838c720a9c544883b0ee2198c17082b1050518e63978639120d18ce161883281bb1b7452f887880b3016414b82ab11a60a2430d8c0311cd0166319864511c6016430d88e70146193c46f80b90db2021c035806900ce013c044804b009a234c20f887f1466016c05f883915260372327c6330c36239c32288e3070a12740e488ef01720114325c3af17d51916252861880b3186c473872b0c8a241c39688ff00b223ba322c63909a6237a319c6330c8318dc483828b0616237c31cc73311de0dac47f46378e561cb453488fe8c671b6431985b70baa23cc20f82b102b918ce24e8633120e0a2c170830b0622237c33187d5151a0154479814b0f4518ce026806b009e01a402580670f0e1bec36386df1062297414582e110f21c145dc88f30c4218c660c88fe8c5f0d7c23e46298c521b7a315c08b011a176c3158c5702f620dc2c48821157915ae2b58c568c5b0a8462b462b8bb6315c314c8571841189e39982fd1516198a30dc4a30c3302e4469460f893e0172306c17b0f950b06160831a8c0f14bc3248cc688c3129451d84608c0716f422685fd897221f22f8c0b317bd17ae2f588ca86772b7c335833b02a632322f7c9910e5e25522f5c72f114d15e636185788bc705fc47745c595da23da22ec45d0e0502161ac808508f1137e15d868a881302cc2548409189611e44628045001201941be84de8b5f1b742b5ca3f0d0915460a58323017211ea292c0ad08f113a6108812f00c90d862198361078d137e1fb83be87c702e41f142c982fe0692159c2b3157503f6040807d01f90ace25f8adb06c602cc0b68a9e834b13a432e85250aa227ac68c85c509be267c4ab81a50ab616bc0e180b31651069649689950592250c159856b0a46158c2b080090349175e2b085630011149632e89eb0cba135c0bf85510bc617c426f899b0a4a267c496899512ae0b244a145258aa2149464b45518aa217122bcc57908f117160bf899a8aa305fc4ee454793622c244dd410d893e04345738517961e1b7227ccc8d044e06e467243dd819610fc60583dd0a323232261c72d1771083615b8159041a12c2230c5df05561b8a218cc37067d0f8e144819f0f460a1a1cdc6c717de298436e40c181820c8e29d831106450d2e2af8550864714ec0cf832305150d161ae858c864714ec0cf850b0f9211c42c68ba70aa103060a580c10f92193c05d8c6108c21b1201dc6cb007609c2183c7c90e310bd644583e284bb189428b4219813e1e5a0bfc73f19e21c8c3908a9d057e148423a851f045e04a20a3c96f12e21cc45dc41299a0a2c0a084c425058d00ae380801f0bd60f1200fc02b01aa007c17a85d1119a042424e84a306ce05fc21c87430689042600f82f500560d9c25c8701119a1d0c21c80d5060e1b1c2e88cd90e5e10c42eb882f0e1a0974005834b000e04a4261834502fe28ac06181090432124a061c4450a26030c241402b803e0bd42e284c10e020c1c36385d119b21cbc21885d710761dc44188a5d0056002c26e801f05ea2334310836708721d0c2f7839b05ce2b44275853d0a8e11d40a3866d09f20c8a2f7c8cd06ce1d0c00f82f5087217bc275853d0bf72ddc23a45ef8e020c1c2e88cd90e5e10c45b2802b001613741ad82e10bd913e611a869e88630d9c466801f05ea181421c874316ea124a12ec70100160d2c26e85d119b21cbc363801f05ea0c1c466862105d613bc383884710962a343b885d70c0a0974544849d06ce10e43a18b75086211d411a84f90a89138e16284e284bb233400f82f50e020c1c36385d119b21cbc00584dd05d60d2c2778707108e2a342eb86050552171412e83668baf00ac006425d803e0bd42e88cd9119a0a5c14e839b0086097421c84c510460f1c19e80ab018a040a28ec51917b110fe28e89c4803f0e5c18387010bd60f1400f85d119b21cbc003812916c623341b387430bde05fc21f849f106e20bc504870d10de175c3b045ef86ce2c9446645ed856222022f5c8cd0bda17ac1b345ed8e7a23322f5c41d092517760a18a108ba317441b345d78a1e04a4380800b0a360d2c562817e8ba323342e7c757096d16f63ab8259086114de574889c886310e43514129860e04a20b8cae902e10a7e218829e898f14845f644c38c7e18c44d14307919a29a43a1836681fb09b4569401f81fa007a14fc74517a504a64d0862b1355042608489a30c821e1a084c6330c5621fa015c1090056300c0158129052e2dec6038745060e094414f89e686cf26543158998860f1d140ac87b7090e1c8a0bfc97f0c5625ea084c17f005604a41b3839b054204241e242f592de18ac4b5417f825200ac14b8c07127205fc4a782a1078a1d4c261417f8252301c3a28c07052e00ac094862114aa2dec1468c0302fe0a7e33587b682ff2724502872504a2322429b82c6825300ac60381291272258c1538299078a253c39e84c7133d04a60158367025225641538299078a0e6c0bf84c7132905fe39e8c0682530d9c01582970c5625741538299078a0e6c64b84e700e20844440402b85ea0d9c2e282a519b20bd42e28367053e0e6c15583c5052e301c0bf8063060e00ac094417f85ea)) (q (ReplayFast.packedGroup 6 0x21c0ea81a9080e237c33182e1051a0a5416c82b10d162c9447740af90761dc441b8a73004223fc0338069009a01ac025804f00b2220c2f189030b92022c04382a103aa06a414a80ab11be1d1426c87228043178c48180af120e1b1c01088db05420372010c0af120e099c01088df11de19d42f1890303921d1c0ae82ab041a234a0aec5e312061b1c06ec16511f500862f18903015e241c39686c700ce01a4026806b0096013c02c88830b92022c0438089011a0a9c4e38629106e20ec4108a730ee22d6c0ea83210c6a06ac01083170f9a1e72057c06700d20134035804b009e016444185e31206172404688ef0e7202bc250887f01ba237c153873300b6189c41b82e110422d7438a40dd815e23bc39c80df061613ec282871504262faa057c06700d20134035804b009e016444185e31206172446d82a1015e037414188fa815f178c48186cb054223bc380806700d20134035804b009e016444185c9015e18a446f818506a623ca057c5e312060a9c0338069009a01ac025804f00b2220c2e4808b0112023459a86cb106e20ec31488210ee206143418b5b0642197c32183170fa22062055c2e70cc502861ac847280b30134035804f00d2012c03387870392022c046805902f6028443f854d0bc6240c2ea80ab11fe188c4f7880715321ec440e8c210d0a0a9c155872b11be234c10688ee815702ac483804d009e019c034806b0096028443f85e312061754364805902f6072405788db054218a439581a6815f02ac483804d009e019c034806b0096028443f85e31206175436487870a9a01640bd80af0e5618e446f830b02ba30843d48a990ada188438c850111dd057631c88df052e0aac30c8a6c815f0134027806700d201ac025887f0baa1b2431482a70556237c469833311dd02ae026804f00ce01a4035804b014221fc2f189030baa01640bd87870116021c52588070f6202ba050c0b502ba037447f80ab0142238c2ef805902f6308453988370ab609fc371860f0d89057605088e30bbe156c02c817b02ba18a413fc6c70d96241c46d814b0d89057605088e300b20134035804f00d2012c0338787052e0a8415382ab11b6237c469819714aa2f245bd80cb018a32344738389093e0c1c5c3832d120d02ae2f080590ab60a5c15082a70556236c46f88d3033e065c5bd86af080a2b3c32385ad064e161c143833d0155028602c80a102ba156c1d2415d82f602d447f85e50ab6176c06e808b010e16c42d681a90cba07444128c648143028447f85e500b2156c045808d06c630c467b86211626057448182c90ab222b425f8c430e560a5c23e80b30d0209fc0b7881f11b61f0c5da82da82bb30c431080a111fe01640bd808b011a176c0ae87ab103e1a1406ec72d0e660374483415d8116021c057cc2103a20a5c64e40a18142240c2f2855905661a2461840a18bca156c17b8907062230c4297855b05ee241c1b1838511ce0dfc1b485e500b207241ab808f088a05b460280af016611e423d815d093a049c47c80bf0141057614b82a7050e0c2446f4059809a01ac02780690096019c3c3805911b6178c481815d120e0d2416188f2874b19945f04349854206142ea83e5154e3082161c04d00d6013c034804b00ce1e1c2f1890300b2236c15086cb02ba241c0b288ff0bc2306454f82c30bbe0d8c471431191de10e4395872f11be199426383490fed0b0e026806b009e01a402580670f0e178c481805911b60a84365815d120e059447f82c3106e1b7c39782f311bd0b0e1a7855b009a01ac02780690096019c3c385e31206016446d82a10d960574483816511fe022c0438a7310d607540d482c3011e238a161c087011a11841d288d30c1e181c4774165811602342ed86250e5a15aa0aec05911b6178c48186cb05420134035804f00d2012c03387870392022c043808d02ba16dc14d88ff0506156c2f288e3062220dc4108a7310d607540d482c3074631ec1b4834f0b1a188433f865d02c90b0e2f1890300b2236c150815d0b6e0a6c47f804d00d6013c034804b00ce1e1c14185e50586238a188c6e30587183c594415d82ba23fc14dc50711dd057636582a1009a01ac02780690096019c3c385db02ba0a0e035806900ce013c025804d10fe3174553890482bb156c315873301bb237c1a988ee80b3016405ac5e31205016614d89070c6e0134027806700d201ac02580b510fe175414d89070d8e0a0c02c87870a5a037441c82e115260a14051808701120a5c07282b111a502d614d89070d8e0a0c0518059009a01ac02780690096019c3c380870112156c161830702ba0a5c544862b107223fc549813901ca02d446943078d8e022c04685b70bc223fc31285ae8587156c39688ff0bc202ec09c429b8506028c02c808701120c4414d872b0c72237c18582850586234c0728a93107218c447980bb06460c1a318c6c90baa1b8a14dc3110506028c02c804d00d6013c034804b00ce021c044829b10fe1b24296883910762a4c3b880e511a618c415882848c630b84185866311bd0c4614b82a7050a0c2c46f429b8ab6028c0438089053620dc41c886b1526039446980b50f9216342c4834f0b6e179463d429b8dca1f5c2ed88e305ee23fa141c0590506234c15586410c62241c676828b11be0b8418883130cc61f5454680550dca1f5c47985b711c6) (ReplayFast.packedGroup 6 0x1e2c41b84890a1e05c421c82470c0a25f446785eb049d05c636c8591118e182c59a88a702b21d1c16581710263094c2cf408b83a2128c44d849f1156127404b88a30bee17fc1b1808b0261074604b88a30d96002c45984450b6e1b5c018802d005e00cc62d8b1f02ca1fcc3c5854b054221ac50488391176227c2cd86dd0bf217fc46388ab0cf20e8a04bc1d10b221b6400588b3088a16dc36b8031005e00cc24e849f094622ac45b889b012e22ec2ba881114121e2c41b84890a1e02bc305889f0872091c4be88cf114e17ac02d40978946226c45b849f115612742fb85ff06c6022c04b41d1801622cc22285b7037300c40178033163e069e2a988c28263231c00588b3088a16dc36b8031005a00bc01986cb026217fc455880f093e1fcc3c5886b141220e41d1859b0cf21b72098c6cb118e164436c800b116611142db86d7113e1844150836302ca127425188b7113613f4098858d03231b0c0c6c55f0aba14920b2c6e3161e316a098c0330f92233c461872d1696290436f4097817215e423e858d012e2ba2045c5b702f6022c4518197017202cc23c408b913e231c018802d00660a840e987a7143e022a046c6c308fe164424e88bb10da161c2c5808d016502d645b80ab82fe232a046c17b1176065c0c888a3113e011404684c91195023624e8031005a00cc15085c9116e074c27e87a70a5e287c463808b93aa230a044c49d0bca022445784a3116e226c61886a509fa2a7c21b80b30a5e227c0cb88c70c5a228a044c5e50ab60e1455185b1077a2a7c0b6841908b20dea043c6c1156d01ae18587148023004405a40698b82197c2dc40678d8611640b6858880b31b0c1f6404f864611ec1b2881b05150136302843916ea11d41e485bd04b219ac6468153065e11342a1404b8e862ddc2494021886e30a2008c0110042235c04388db0d96022446f88ef01160234370883b0ee2198c05582e1120e0b64025820101c9012e026804b11fd013604488df010e236c008808b0d960234370883b0ee202ac02c404b80ce01a4026806b0096013c01088d7037a220c0d4808711b6004404586cb011a1b8441b8a09000e17044fc88fa81cb0a3426f8294811b022c01088d7011a239c25188d305760394083c1010165022e477808911be1cbc399808b120d039624e88ef0112237c04388db0022039441d87710cc602ac17089070a021c6c16b82d904120fba072c02111ae023447384a311a60aec04388db0d96004436f80e5172623da072c5b70042235c04688e70946234c24f88e300861274477808911be021c46d85bb166a23cc3d788fe811b1454477402982b20ad426285ff0052010c41a8a79018e0d84032812f02620934646842f17ee13d2044c8ef0042235c3a389190925021e08388ef11a6059401088d7055e0044043806b00d2019c027808900960134046818d097206ac43f81a7148e220c36a85bb0a9620c441c8a9915260394051828902f6063c60880b31675069e026804f00ce01a4035804b0042235c0d5887f02ca00440438089017e069c0718883152620e436a41ab855e17fc2ab41a780422f9c46b418d91a6008446b8be711c60594008802111ae021c035806900ce013c044804b009a220c2e387e90fce21ac3c6883701ca1b5405183cd11e502360b28011010e01ac0348067009e0224025808d009a129c227843f031a146428e8a5b092e0e344718369017e220c2e383a30f2a038a0c6c02111ae2a5464641658042235c157849d020e234c25284a311de238c473805d087e147414941078042235c47780af81de02ba008c01111dd0376484848680230a5c00888d305460aa446d88df0b9e008446b8be711fe063401088d700d601a4033804f0096013444187470f0e037425a82e281bb0234170830b120e1b1c39686250afd0046008802111ae037446d829d0d96237c0ac810702ca23fc0c686dd106e2084632865d0e8e1dfc2d9418d8042235c2e085c482cb037446d829d11be00841f888d6820f0a5c06e88db053a237c0ac802111ae041c1f888fe820f1cac39689070456167a06ec02111ae0374077c279031e02ca06ec02111ae02be05c827903322f7a008c2970042235c00888df05520a7446988db05ea239c30d8279031e06642f84011893a008446b801111ce02bc471860f094a0f7446940af8022239c01088d7015e234c0218b32815f004424e802111ae0a8c46d82ff00ba2a3a008c49d052e008446b847f0946127c46988e3008605640148107016e031c06e816500222ba427c842f01dd004601088d7008600a40ac8107018e02bc16c8a2903c2089c008890082cb037465a81b502ca01941c38433075e0f1c2f98bdc82cb094c0c640dd86be0d640328cb504a606d40c640af8042235c168802902b2010c1c38433075e135423581b91701016614d8906804323bc02c89070042022e28388fe80b3178c481805911de1cbc46f872b004212dc47f40598bc6240c363802111fe019c034804d00d6012c02780591106172404586df052e0a9c15588df11a61d1439188ef08ea0564128408b80ce01a4026806b0096013c02c88830bc6240c2e4808b010e20dc53980af11b6037415382ab11be234c20381a903a205760bd84e681bb02bc46d883b0ee220dc539802111fe019c034804d00d6012c02780591106178c48185c90116)))) (q (q (q (ReplayFast.packedGroup 6 0x325a026c72b0b86153c64040338db21b8c08989350c622692018c055132900be3f08378805b00bc01680971196013445f803111360aac5f3889e806300bc0558b85114d00be01680ab114e025c465804d117e228c1508aed113d00b645b8073105e1c3441b8a73106229740368097119604d446786c70156229c003804d117e00c4016802f006612e40b8889f0112156c61883630bca069c56d8c590c42162c22188b302f6121437e81d3039a1b6c2518705046a226c1708370811305c444f8073106e29cc04b88cb006200b445d85d503aa08d405a808900da04d446780ab114e025c465804d117e1cb43b788c6816b04d446780ab0ba2229a044c073106e29cc0b8889f02ba228c05588a701122e1444d408982e2227c45d8073106e29cc0168031012e232c2ea81d3030605ec0ae88a300da12e405588a7009a22fc06a8045011222bc1c2864a811300440398839152620c454c8097119604d446786c7000e00b4017884f0946059407180e10d6e1aec222811908ba0f9c278407380da025c4658135119e1b1c02688bf00e602d444f88b7029a231c39685cd0dc2022445d414d80da12e405588a7009a22fc12c875708720f2420281530c06307c2a240b580e616dc03680971196013445f85d50bb622ec463855b156615cc29788b700da02ac45384b915d2055a039c097119604d446786c70dbe1cb40b488c680db22ac04b88cb026a233c3638007009a22fc016802f006602d439685d9116e06e4457849f042e20c441b882f1072297454d886b0e1a2a4c1d083a3090a0d3c21486b708861afc22288b309e6070425e889b00da228c67e80a30fca038444f8297145e22ec03988c280db004409a88cf012e232c39680ab005a01b4017884f11b20a8c5be814d01c5070646a88b6837302d445b84a70cea02ac453804d117e1d1c521851b04c22dfc39240b5816a231a0b4c04d02d222fa0d3c09711960174457804d117e156c2f28526826b02ac45388b70ea204d20b8c0ab114e013457688be82bb22ec04b88cb0baa319a044c363011103be180848c8157025c46580ab02ba0a9c14e82a9113e228c077889a82bb05c402688bf015602cc0e18097119601743618031005a069c24f84a31156226c04788c70356227c0ae85db18622aec58d86210cba1eac40f880083570aec08041a782e222dc02688bf015602cc0e1809711960174221802f006606ac47c889f119e069c39c8721113622243378a6b191905c604b88cb009a22fc395873302e106ae04b88cb088601740038c5b0f1620e431888bb005e00cc47c8897119e052c45141a78156110c04b88cb00ba001c2518c5b0f1620e438682a901661b0c02688bf0382231c39982fd035622ea055c097119602ac44d81a7054e0a7444f88a3015e22da0d3c0ab1136069c4578319116e002c4598445009a22fc04b88cb005e00cc25e81b9119e17ac47c849f11562b6c0ae889f037a0aec14641b9897a1ce4280848d108a11ca055c00b1166069c457844503720c6404b88cb000e0aa42518c5b116e1e2c41c80ab0dc106e604b88cb009a22fc3648b291175057604b88cb006200b445d80550baa20dc5398c6703a6057445141ab812e232c41787930ee606ac45140a78ab606f40538a6b080905363b3814c834f013404e88be815717ac39980ab119d05c653488c6816b012c45b408b92121c8a026c08b009a22bc54e88b6811702d40b888cf114e025c46580070e5601344578031005a022c45d81a70372227c2e48737118e2c6c3d38a73143e20dc61d86a918ad06e604588bb0372228c0b888cf03a306741808238834f0a5c22d408b809a22bc45381b91146025c465872b006200cc0458b1682e3229c0dc88a3012e232c02688af0116025c46586c7000e1cac0d3809702e2232a0d5c02d005e06740d583cd04f222ac051889b094a0382045c2a9011506e604b88cb037205c62e08171118d06e604b88cb0d96001c39580b5114e0a740d3c6df106e28240d38c3a816b1d1c45b408b9806226a026c097009a002c45984450dae00bc01988cb0b82171c2dd88c7115622ec0b8808b0c9202d4244850f0a6e22da05ac04d1196170446381711186154c05a41718e8622da045c04d0b7622ec2e4889f0b8e22ac00588b301161b5c5598c2d06c610dc2a4819b016a111462d849d116e231421640b58dae00c401987f314122c1c2ce408d985a066c29d404d816a22dc02688cf011a02ae28388c6811b0134467848d011a1ccc17d88a6809b023439586d9001622cc22286d70d8e1cb42f588c702e222ac02680ab113e226c25182ab02c905c600588b3088a127c0dc40ab82b212f421c85fd0b2e08fc574408d801622cc222808b0dae11fc2c8802f006602ac24e849f094622ac45b889b02e2202c4088a0915321e2c41b84890a1e023445d854b03a22d041a781e1119e1bf45ce8a5d0dbe0a5c382879905c209a444088a283c31ce4280854108e611f407a886c83a3188400f8463119d023624e808b0ace0d8c046818d15c105c624e808b0dae00c401985750b3222ec2a48363011a2b82055c00b1166111436b802f0066121428b8031005e00cc35486ab163d022e45b808b0155025e0bf88b6811716dc36b8031005e00cc36c800b1166111404b88a30d96074424e849f094622ac45b889b011622ec2ba88111412) (ReplayFast.packedGroup 6 0x113427586b901122dcc29740978a16102a02ac12d09d61b6405e8943003a0a843658a231386127402a86b90d7a021c4ca85d5030a0224284850b073a2f5c05480b302061494018834f0aed022600e86d9017a250c4ca81850baa19d415086cb10f6288c06a89c3072e267c084835b08ba00c417782ed05ce18fc41b8097011229cc3de87750fd902a628489e4810f0d8c0c887ce80ab04b433a801d0db202f44a1897910f6288c06a89c3072e127407b899900aa267c3538041132a0d8c52b87ce80831b2c003854d07ca1ffc40386c10f8e1124020405585421b2c00386d909ee261c22286a7010e11e436187cf073a26540c2854d0d821efc41789df00aa0b8408140878d96001c1a78363132a17540c2854d010d01060c285d505421b2c13b89df023a0bb417380a90f1e1e440ae87bb0eee02ac020863f04862a9c2b640f7825a1b6405e8943003a0a8451189c3014602dc05680f7132a06140f287c50f7e280c09dc999003a175405e89430d9625e40038a870a9a267c27b8987088a1a9c360412d8db2288c09680ad02761cac45c81098e56320415b8723051e042439040f78abe03da0c5c2a1030a292402a413b8db202f44a1801d05421b2c511849d0276265c2e486df10622a640c586c30abe11cc51e89948317270c36c86a7017a250c365801d0542288c09d89970b921b7c4188a9b14ba028c5d58965133e2ec417082710e0a061431087cf132904ee0e18964825b270c24e847d06c62654096854d133104b600e86d9017a250c4e1849d08fa0d8c4ca81850baa0d7c1a782a10d96288c2b88a03106e01540968c8117ae040a096c72b056e0b4416c800b178e169c14741038e56111c640401d893a1b644968103144600744e1813b06be019405b812d08ed057e361847682ab111435387988277127436c892d0206288c239812d835602ca082c2cb02a9024e15d80c5052100764bc892d0126267c353806303f612744e186d9020600844ca8a23008602f44a186cb000e002c4c384451332007c2a68105025a04ec4cd8af5188a17341a78c6910ea09ac134801c8277010c12a8aaa825b008400f899900c62654021812d04aa04ec3958bef0596249c108832a827700844ca89970b76266435380430d9621ec003802d10621b7c14b82c90b9504b64cb85bb0a9a1a9c36580070db2266c57a8c45069e31a443a826919ad04164cc854d0d4e24b4365887b000e1b642db86050be6266c57a899713ba00b4405881d106227545f98ccd166a0da410e818b07821ee427684ef0111024e0498957093a270c0818021132a266436c80bd12860a740828063093a04b44cd8875069e11cc0598bd713d904b632687c08127040c1868092820b1cac082830d0e2d041639585c30c9a1c4a081c6d914460aec27586d91446270c02180bd12861b2c4bc849d000e040c0828b3f0a7601944c3899f06be0fdc22286a7078e16dc2ff86050be626544cd8af5132e152c5aa86350e0614d4423826b14310416082800b047e0c34129873b05c5041624e89c30db2288c0818043017a250c3658957053a3304238812d041604140af813b058a064c1028808858b01fc031800713362764622843d0b6e17fc2f983bf0dbe26544cb8369106e28244ee8aac84171b6451189c3008612740818cc108e204b4031800b0b4e0ca411f41938c0a09540f6412d8db202f44a18957053a13ac4e1849d0a7601944cf8c8107ee1a9c173835b0b6e0f1a081c0b7025a20d205ec6d91446270c24e8193125a010c16280bd0416040a0c9c6d9144602e424e89c3039232842f68b19032608ac170817b132a1b242ea86a705b611f42758251133e0d9c4cc85e90e110b6e36c89c314460724353849d194208ac4ca85d501722c640bd85ed05c222c41a7835f13ee206c026899f06ce0072105c4b309c504ee09d81410209064e24e8a6f194208ac05c8881163222c423c813303260d7c03241eb8dfe197c3ec8d0b0cfa07f419c41e983d2082c0f542c997ee0b1c136813f02090b0e2f7850713250b065f38940856b18944c642b3914a248a14dc721084a107430e81450bb90a4e0bf89868507020403e826c84ff2fcc1dd897e84f30b7c1168af884c3033c147413d86c60f0c1e38415072a21b4570412b827a04ac18a8013076d096e0b6828c811b17fc28587c901190966059847a84a30be4059424f8a522f62126c0810cd6096a11fc063069908e6059800908ed08d614b828c845702e41f18bd50165089e0bf8afc8403016436241e188fa11e429d8ba70165040e05c82c50982010c6708b3d02050166059844f038601620dbc1b708d1036624e8323029611cc23b83650176206c06c41d585ae0b643458295176208b45e041d386be312a0e6c437097507060c782c08373245c251897a834f07fc0c1c11f029903a607980e908f10606015870282e326f443c89a68227283c08740b58d52185a02bc113016900460088056805b0044016818082d300b400887dc82cb0044178415d805a33220abc01111e9053600884f0826b00b43b24005805a001208cc02d0ebd044e016876281c700b44fa40e1805a00444e740b5805a00443c4406f805a004403740ab80221d9a04bc0110f010226008877a80e70044577406d926e269c4d78c851369013602680ef00da01340258af080db05fc026c04d02da)) (q (ReplayFast.packedGroup 6 0xa4c4c8872d005219d44e380a718ae262c0dd892a814f0a4c4c8898f0e5a315c4e386df1256262c09b8412809301242e7898e80d70a4c4c885df0b9217544b3898b011e2622024c049131a1894035898917b61d1c14989910e5a00a41568407096a0cc419582e10962054c4218913070204144c5406b8092099c18c898d052626443968029138220c452e8a990b9a1b1c43b84c30a9a292c42d811f03fe0f9c0b240499326134c4c9875101be01ac10984fa80630a2412d814c80530a4c4c882970052261c0988955006224ac155891302b202e425e822b09ce2d3c518821100e201244fb8ae9170210cc26a4031806200a44c3813112aa0bfc27f81c1029900c60f4898f0052261c053813112aa0a5c14989910d8e21dc24e84a7097200c44bb896704a617644188a5d05fe0f6c0fd87030e0a0b840c181ff050a06744c480eb048907ee0f482b5131d07a601489870262173c4aa414d816629c411c41318526264415382a9029a24aa053c98705262644395872d0bde12dc4c740318d6a00a414b829313222e7c18d860d131100a64a08987052626441518913054224ac14e8955052e1b1c0fd824b12ee2e4c1f8898b131e00a44b388e9131900a61498991053a255414b82a112560a8c48980311726262c1f8898f0b82297454c81fb097a2f6c3638029041a262431a856d04de1c12018c159106200c423a87470efd00c6125897703f612f40ac829313221b1c053898b03d2259c0188387026201920f4c5c7042d029e1258977052626440de81e912ce085c12985d3131e029c4c441e9897a056402185f300620e1c0f4806484a7176410b424b897a113c1ee424595da262a0fdc1590e561dfc249405b8526264439685cd0d9220dc02d892b03f6261a121c4750eb1087652e8a990526264439685cd0d9221dc29c854d04370f9c0c1413b820a244c24e82b10455041624e82931322128c252810512ee259c495844f0bfe31241a58526820b0a4c4c8872d0d8e128c252813b12ee259c418810514ba13ac29c898c841b15242a589890bfe15ba105c7390e42026c391867108e90816417870d106e2084003840f07ae2e0c2dc41fb8526264436f829d055225040a6c0af1225046e08d814c825319d464887470e4632fc390851f08ea08bc0948919041906861a98992811f156c362807b886e0d8c03d85e5153e07ec0d0855b011e179421b836300f62a7c0fd81a1114a113c0598205052a2ad40694205840a0d8c03d85e50ab62acc2608b1308f9081621b836300f6179454f81fb034225942f2843706c62a7c0fd88a501660dbc61b8ac283f70d8c0598197153d014e2af8052816f2bc46128601016d07960a2842a83c3171c5a441918322111a0c9c3650aa106461e58baa831b170c395808b19021c845ab818b8cd6121c1638143110a18f414a415d9216086a09fc9c710761dc441b8a0910622a6c2e0800704e621941318223035e165209dc2ab0b921b7a08dc2eb023501be03784ac823b10e425c8c8908ea14dc2a2825702a60a7c64641098bee0d8c25c843902120f1c0cd8044821317dc1b184b908722ba40108372820b12a457d4097886211dc04b847881ef066c616409787f6025c286408b96ee022a07ac4d70e820ae4391828d051e109450640e18e7a1c8c534829a81ab002c26e40bd8ce2303c48485a30f3502de4de89b5137226bc2a9865f0e2102ae141872881131ed40704055824a169a011c9690046265a020c953193d00c605b8104803f1c3c280812f042a019412583f90a7a04fc1fe847308a602cc00f8be501be0dba00fc53d027e04bc03280f5075e1c841228bdc803b127436c89c3144602f44a186cb003a0724150801f095e00c44ca83630082078405b87c9010e30a40c685090b1a13a404486df10622a6c02a40898e561c52043c1e101461b2c36184670b1a1c4c38d817b0e560b8466286de80ab0d8c05180b70f92015436184670b1a0b5438d405586c630a40c6853b149a1632020c6d9138600c44ca8363003e266c00e81c9095e02f44a182a10d96288c24e899f15ea1b7c4188a5d1536015402080a306c6115461480ad0d86021c310858d02f622945da8270810f1a9c4ed870512ae0b8415b82ce80ab1b7c4188a5d08fa010627585f48063007c4cd801d039202f42b386d91446250c36582a1001e266c36c8a03106e315c57a832d13b1007e36c80bd12860074150887b13860e5c511849d00820cd41ac84530112021c4ca8185003e11e405180310e56015440387c707d609c202ac01d0db202f44a1849d1386288c0448087132a06142ea8041066a1b2c43d839701561af402a856d07d2304a055c9c30db202f44a1801d008212745118089010e2654229835908f2028c239818505421b2c13b813b0f7d015635e826304ca304c00287de806306142ea82a10062062c41886bd04c6099454c88e11826038c1f487db06a9007e00e86d9017a250c24e89c314460224043899f132a1b644cc801f00a9025e0998b728113010422989c306b212744628621003a1b6405e8943144614bc2058995133201562a6810911c1010633a801d0db202f44a1897910f6288c06a89c3072e12740968055012e267c04486a7015614bc4ca8041133102ae04b83ff089a017c05b81270392196c1b185f708f21b0c2c588a505b902260968055012e) (ReplayFast.packedGroup 6 0x2f406689eb13fa14ec21288850606336c64640cd817a020c07a817f047e03340998115192e29d42d38278819b0b5c16c81270b4e033205ec08301c203d40bf8051047e03ac05e811505b201dc0938012822b04cc18a40bd992e015453a408382fe045429180bd0106033c1a189ca810702cc0418ccb0d160d0c5a3408381060b7a05ec523016602f407a817f14ea0a3c15f8431012e2dc423d86ed06861c8c390810f090d045605e80e101d6045414a8cb71762284409280770025045605e80e101ea01541468c97057e10c407b8b7101a503de3fd81450e5101560b98055176103ae070817f034a03d41138b8f0ac6070c6118aa1051a325c5c482c7057e04a439187d302de1bac641858901ed02f60bf873513d627f407580bd0cde121c1638b8f110904264cc899712f2154c65d41058e0a250c173895681ef266c4ab89951286266455c892c81d7112c39a809a809f0d2c02740218042261a073c6610475013e23d804f06ca161462640df82ae099406f40d99996299a056c2b1103628b2054c4a91891029e38d82e104e902862ae8344810f0a7436580e3026a1e7403987a503120b9409f4083995e2be45c580aa80e31d140d8805b96ee242202cc4eb08e5014628580a880931cdc0c8403d824a004a014c1a912510086038802116a2263a010c03d128201244aa829300a2264c2f789910d9600a401089670bb21b7c4188a5d08de2632028c0711a1d00f602489550526264401e872f0e66264c01f898e807b01444c480210052012c4c7805b1062297454c8967052626442ec803d010601244aa887701de264c31a8b550e0a0ba408a821a80a301644c580290096263c01084a100b620c440a8a5d0a2a01444bb40598096263c01484a113260a4c4c8803d0092255404384110042259c2ec805b10761dc443b855b16522a84059819700b2179c495824101420a2c05c81c30fa502861708a2506b60f6c08d40878042259c14989910942264c24f813b00ba2ca44c540838526264436386c9132612844c4405b92ce0a4c4c885d913821b9436f89890d8e03644c9403d81de2f6c4c9402d944a0d942c6819705020962014c04912aa0a4c4c8829d02610086016898b0092255414989910052263c39985c1004226242a5803d08c6264c26e805a807b188414989911312263c25c8071009225544c68653171a197c28083b90cae0e1c0e9835f12ee11cc23e88b5016624ac0da845f02b60aec0738290804300b4014898f0106008410a89e8804300b4014898f010618841b1898b052626442e0804912aa1ccc25c887715d200842068c4b08fa24ac05982a7007a021c4a084e7029602ec489899300ca041436384dd07b61044421818308b9021e14989910e662cd441b882107aa263201ec24105262644153898b0b8205ec0cb8581128221b459a803d10cd020e1b1898b052626442e084b9009225540508ae90042103423e892b0d8602cc05182a70b1a05ec0cb8941166a021c4188083132502861b1898b097201244aa8293132201ac49582a7014e02b42c6855f0aba15e465a80a1051d02b625c804912aa0a4c4c8817b032a067c05989410726312459a8993014620c4041c2e70105029e035892b009225545598c2d0d86067c4c68393128209744c9406b8bfe03da014c02d131612e4024829308720b0c05389890bee0d8c1e3802900d624ac010804315d204243248c2c805317dc1b1898d0aa610e425c83bd06d201c4123899300520a4c4c886c7000e1b7c41b8a090b2619743a1811f01d6083c29b40a780e2091c4c98bdb0526264402482c3005a262c2dd854b00b70a4c4c886c700521b7c4188a5d1532159c43b898d0302292c43c83e7034d00b6053808f13120a4c4c8898f08260a4c4c8804912aa1ccc038800710ee343c4c980290c6a016c17e882110621ca432e8801131a1374495802d0581029e3a18a68814302b400482d280f302cc050823880e301c43a185fa80e3146c4bb8293132211d403c849d0946244c05380711281029e4c68475052626440248955131e0474365820b132611bc52f80a680e32a5405c8b19056217b4108828d045601c203cc293132201244aa898f0e66146c4bb811d00f2262c3908739132600a4544883114ba2054028c99300520a4c4c886c7009225543998877131a1374312806911d21f64201805080f311d428f851b023a071409b855b00f22aec61c8c55068e1ac439041378092255409b8475038a0a4c4c8898f0e66146c4bb850f000e262436482fd106220bc52e870d02a61ce44c98295017e120c35b898d1866104410e4153823a1c8200fc48d08c612e400f83aa826304c44a0413785262644153829d058224aa094c2d700ab015416f411f887217dc350411d8cba01244aa82931322001c43b851b08ea25dc3368671131e262c4c687330b82082c4c984dd0d8e00a431288e90dbe16e4418883714ba28241bb805080930124094898e81bf11243cc404981be012434687570cda19ac23a8c8d0676113419740498092259c3ab811c8093047c02489930eae140460d4049852626444c485d30091047e06f8293132204dc2e3811e826f0684024c98d01be012408fc665131501260148757009225041498991023e288424f8a9d12ed047e06f865d106e28245a48b2512ed03ae21c85f70d31037e3a38720814f))) (q (q (ReplayFast.packedGroup 6 0x3fc15d8a6500ee30942c7858915e2047c05b8c8d0d861974212842309360d8c21a8a89012e20dc50482cd05ce24f2038c295016a03fc07c86c30aba044c646866b0e5201ae20b869c80cf00b414a806702e608b41034067805a0a3c14a806700d6085432c83fd00e22e3c0de80ed02162a7a038c00b00ce0b7c03b803d024a005404c809f00d6085432c83fd12da11ea035c067005a01ac03880ed851e0a542d281c50e420c9408f4071810600b4033806b01fe0b7c092828f052a002c03b8611007a00540e3809f010208c45818729064a1d64298840c80d7020c03382df024a0b84016828f052e0a540d48025001601c460081bd055e0aec53281b500ee309418a811f15e20054646865d084a108c04f849b00d610d404bc083012e26d44c189b9135e25cc42c8bb8812f2a24418883714ba28241668147012e26cc4d681e11301025e0418bc30986176413f89aa80e3019c16f8125005a0a3c14a800b00e2025c0768077007a00544e48b0302160264394826d0a6214cc0af858881db00b41478b8f0ab6042c2c44097801601fc040803d038e19bc2ad84e480e30b7c14a800b011600f40388081192a071a045c07703ba281a038c083051e0a544e48b030e520c94281406785be04940168295001614bc04b80ed00e202d44848017171e05b401e83df0b1e01fc033849b092e0ea41c840718106022c0388025005a025c092852f00960b84147829500160354040807d196e08c411481c5002a11641ec810b01e216dc2fb869510a20e4424c849d0262289420084eb07362672098c08314a20b4a078c69d0b1e0fd4078843b074e1262085c27b056503c61fa83b5087503b6025829501da02d4055c231015503b616f82950016157c0b6803d02860f7c2c440b5838e19940eb85e10e5210844428b42812f020c092852f00960a3c14a800b180206f415780ff057629940da81db0b1e0c5405a80b300d6132c04b40b59212116424b872909360ea43358440805b002c094802d001602d4117872901da1e1414180cf0922078a076c083001600b405a822f0e4208b407682d917020a3439481f30eb214c4299851b01e22a5415d833f10e21e8a078c0f108aa0312078c08300fa2b5c11c82d281db002c01680b5045e1ca4665855d01da0a0c24886c481db00b400585a7024e332c05a822f0e421ca42998454816b2be40fc805f0b4d00b6005807b03ee00b203dcab5007900b6041800b00aa0a3414b855f004a03540f781f501e2012c23a87290e461ba432e872b01da283c15882af0216050406880f705b2107c03d82e115d200b423486210b6e210c4da89b9126e25844008241103a27fc40a80b48217002c02a828d01da0ac40f7813501e103b60f780f108ea1ba439481f500160154146810b018e03b407981311919042e0f780f1009611d437488550e5205bc0fa810b0ff604d628a80d28217020c0058055051a0b4c00b8b7f0cde07741e785e70fa60e3c0f3811507620ecc0f240f18abe2a84041800b00aa0a34012810b0e521c8c09b872b01e22f0c09a4137810619945bf875902822a0a09ac00b00aa0a3414b80d502662a243638831105e297440a870d12f2197405f800b004224ec4cc8135099e187c11285530c4a265c332899a826b1c1c29c82e113360b643358141191904ce041899c81e3020c24e8a23127e0adc078808f027a1a3c3ac410b8106002c02a828d052e02fc2878145121211ac2438ae50e422f0c395899d0016008400e8a89105e1c3449d8978804b002c012810b0e5204cc01e81f7026904ce099829504f2020c099829502161c84394850f004a26f44db800b004204dc0e2822d13620b5c2a98125002a027c04c899f009614cc28d8547130a11144788c4912e904de0858729026b11d44cf4133801603340858729004a002c094822d051a04cc16c8ccb0b4e049c09a813915ad04d628d899e8267002c094822d051a07cc08587210e522e040998315056209f443886c5026a157406782828267042c390800b025208b414681f30e5204bc0998137018a04e60798454826f21c44cf81358a661e8a085c025021604d409b8d0d15f104de00585a700be04943aa4135810619744de8295051e06a44e48231052e19ac212866f13761c8c4d881c70e5606fc1578a09184a20dc4e3410b804a002c01e817302160a5201ec2d7007a0b7a085c08300160154146802503ea08bc646866b084a1c8c08580d3056e0ac407980ed0eb204c6070811516e6004c16c410b82161d1c4cf410b810614543ac40258106002c03f807d021605140a08129018e0344394872315f20edc16c80eb02ee1974395801700aa0a345c0811d0ff61d6401281310a56179c5f381e7071e320c1d6858e8263020c4dd8297137a261449084a312720b4c2ed86e515d220dc01688210c42115a085c29502161ca444281430c79042e14a807d00fe04c40878175171e05b40b9867305be050c08583df027104c614a807d002e15745fa810b026216ac2d281350b0e2f0416b821500ca0fcc20d41358aba1d72098c07f00fa04743394029810619744de8723051e0a5439582970051047e041872104861ca208ec04b133d046e260813c81eb002c01040eb82de05f2044c08903e1038621284190a7d020e0058083057a3454080828f019b2be42d380bd80be049426840838106) (ReplayFast.packedGroup 6 0x34019865f01ad014e254844f092e12541be8cb501d2014c550881b02ee0b5a029c4a9089e125c24a837d196a017c07a8c790192004c1db404380ca14ec23b812f0e3500ee01d84370d8900ee005808d039a014c2ae8cb5155e002c0468053039a157405887c90e360b84389872b0bfe0d8c2c7817b086e013c051806700860e4c04b80850076040a042c00b086e0e4c09940438bfe023c021811a80cf10dc2548053015217fc075855d196a125c6008908801b0034084806702661884231403586c603d422784a9006a283c46280ed00fe021413040ed895229441be80ec819f033c600890909350226110808881ff15741ae8586818b0f6c08783e0806b113c2548363189600d446283230812018c07f40ab81ea02ac36280b308ca01440b6816f0e360a5416f8305018e004a055c55b0aba157c062828f052a0aec05581c6815b064c056410f83de2f5c16b410d860217b202dc05b0217040c60386210492136a02dc05b00150426036862500d5041637f815080b71cdc02d8b568207002c025894281af1bfc5a580d71016203454c8815103e15b430a89f10cfa0ce40b381fc804f02dc01340ff899a1432009c4cd00250056266801481f713341ec40f99502002a013c027021103ce1cb810c810b114c04240f1853a061a076c0b30a49012e025820a81d7113c29340a9889e02a2074c50903a5009e013813281cb03ec09940e18d2201b206ec9d71285020e041818c81ab020c081404181060102052c0830149034e041811081a3020c21a40cd81060762065c0830b8502f6041884c8037020c00d40b781062f0a05ac083127d027e04186548133020c5bc40978106288a03fc08305a501ee041893680ef020c447407181062582036c083136901ae04189b880cf020c4de4061810625ca02cc083099501560418982807b020c48f403981061842019c083135d00b604186088057020c4d340298106184a012c0830c15008604189be801b020c025899c80170094005800d00fa008414a8cb7045a071416b82df0432049400a402181060034010872b004a318c00580d5025208b411781f7051a1ca414b8029019e2aa422c86c5091e146c1a1802b00b2267c0c08847151a00ca015c083001a002c0948029045e1ca428d899c805300340058129045e1ca414180210a6614c4116828d00520ac41c54029801a00a40058129045e1ca414180210e8e14cc298802b188e0cfc23b402b8106003401486c5001604a41178729050600843a3822d051a07dc00d82d3068603a2014c00b025207dc059402180fa02040058721160608bc094400d805200343908723028a11d406e400d8106008416c82e10052002c066807b02ee1b1401681ef00aa009463180d50e5600344de89a7078a24dc03587050cba211c394880308ea2424163895b00da326c01c400d801600a40668055051a008416c872b05c20a5c03d81770d8a00b40f7802501aa003415888710e52197401e8c8d01a201740158921029e128c033811d180d00f603f844f01a500360418007001600a40668055051a008416c83250e560a5c03d81770d8a00b422181ef02de07d400b80bf004a318c19f811505a6031c06580f3181a1e7c5c4800d007a20bc394811f0e1a143c23a812d09050086041800b0052033402a828d052e01ec0bb86c5005a07bc0b781f5017e009463180210282169c0938c0d00c232e40918b8918c200f439487210a1e11d44848871082e1cac5e182b701e61d6423e824d069e16dc038800d003a0174417870d127501c604189bd136a269c3008cd6807b020c0128c6301aa1974212866b0e46301c395803d137a04cc3a380b6807b2d8c0068831102a185c49989a311c22522016c00b005a0b6401e85a6805b040415d88710e461cac394865d055e0a5c0058055159601ec0bb81ef02de07d401280d505c204ac08a802d01a201ac02e802b023a248460384ab0946019a015c02b108606e42518a91123501ae04189bd136a2a444d340678106318c06a86df108620c44db81ad0b0500b60418c0d005a034a01ec08302020aec43887230e52002c02a8acb00f605dc0b7814101ca04840938c0d005b122c33580e10eb100a6012800b052a00b40de81b515f200a403b8219017a0052014c025051e0abc5328295036a00f40ef80ff009600a44428909031601ac136403d99722f046894029810629940258c81051e0abc14a81bd052e009463180d50e5200a40158105108e2a3409980338dbe26542dd8996805326a401489b0805b0a54012800b0066194c0168173007a0b7c0a187290d121c8a016c0250066194c65c828f052a071c5e0802d05e60b5c3628ce704fa2c44512403381060a3c14b8295004a318c03386c502ea2be40e385a10ac216a408780990e521c845a184751212105c3958071180e047c6358a53061e288c099803310622a64007407185e6340c34e406781060a3c14b829503520094005802d038e2d8c0b98bb1007a0b7c17080770286012c39487230cba1cac03389b5134e26bc49b81710b7e211c4068595089e2f0a033c08316c6318c003800d16ca06ca016cb8f01650096016829500ce2ec416b82d9045a2f040758025038e156c362858d0682027a012c083005a0a540338bb105ae08b45e081f900c6017c101807101d607bc16c828f052e06a401281bd055e)) (q (ReplayFast.packedGroup 6 0x176436f883714e6003459489690092266c22780b308ca00140bd892d046e02ac48a400d8ab61b2c4b480491336176436f882f0e1a20dc539882101ea001c3108b29089e02cc02e801d000a24b42b488010cba21045dd8369073e11442da40058bce06da000c001072e001422780490006040c020800d00e2015400c8005089e012c07e80f5001a01b4024806b005601c400080b300a2005c0018103001e0e0c07d8c8d03862e3c146846b018e050455a87290e461f4c03f8329113221542d1870f14ee079a007cae515ba19742f98ab900f50036002844f0096000c02e8049088602cc00e804101ba1b8441d8771105e1c3441b882110622a6400380f510f6255c4ca899b1332136c007800d0b9a08140738915018601bc0da80850fa5000602581330096265400180410096037402480d30dbe20c454c8005016600044cd800d8356003a000c0030082012c06e8049000a017422780b302c6110c081896901a602d44cd895701ea1b7c41c8a93000220bc38688371042001c4cc806709b624540828351040a039c061826500ad00160028009809604ca002c005001a03a45eb84a900920024021400d80960034024800301ba010406986df106e282426d8046801b0274002c00300260014038805500220e5c0248103008200542c886d7001900460258005009201540388013072e000c08180410022006605b800d805600cc2a5802101ea1114035800d00da017c37f837500320f4c3c18c69101620745018817019a02540f5401980da01ac019865f157203d437f800d0a9601dc131826501c604643ed87a10032202c40e80cd01ce06ba00cca99102a2f44062835480230124035802b00e2000c08180fd00da1b142b1856115f2332c533829500f606a40c281cf1209001600980030206010402580dd00220074370882f0e1a20dc5048007009203d44ca89791336173449d80bf0032007407a8979088a1a9c1cb80490b22001c4ca86e110622304417870d0902266c2e6887b1332019c26d8151066e08141328005005d0046025800301ba01244ab899b0a1e007402086e110761dc441b8a091062001c08180f510f61a9c4ca89790b9a144c22288c1003e265c2a5815504ca1ca432e8555155a038c06f822300ea0b94008401f953203f436285630ac2003c06c8af88027012c0098132802b040c14b8299013e0a32009c04b0d4e012c4ab80030082012c06e804901a61b7c417870d1062004c54c8007016a03d4020897912d2266c222893b01e602fc4cb8295037a003a009c50f0006010402580dd0092034c36f88371412004c59380228027001c00181030096265402080dd0092034c36f883101ea25e422288c10a22144c54d8a99133603c428788150026022439489990cba27c2009c04b0092266c28780030082037406986df10761dc44188a9900261b14394800f0ac615842d48092802703d44bc85110a2621ec2878915010a1f4c36285a90e51000e01e83010bda1234060803f000600b4133801302160a2c143817b055e029400f853b0a12094436281a30062025c00a40138182000c00f853b0a120944238846d091a00fc01b86c5008a175c009401f818200fc00f8002804b26644ab8997125a0f544cd4013804a3112001c5ed00260c8c01f80d304a2140401682670132000c08581a3051605ec00ac8931329000e016800300260c8c01f80d30a02026437288371412099c00a810b013a011a00ac0130a76094401b86c50bae14ec02887d319b6071a009c03f0182123438d84e10bda00a4550809d01ea0b6416b80150116004c5e04029805a000c01f80c101a60264372883714121884026804701661b0c10081c31a4a00a2026c6c50af602f2023c04700cd005607a808100fa0b6421380150ac9011e0698007133225a44ca899b132e1b245a5839900d100c62f68037008a12a4127809d087a00946228b2b08e215f42b2402d81de04ca00fc7170e3607540748aa10952195c0af80790412083c02981750e3a08cc4844009849e336c48480db0479000e14b801f00620134284810d02ba041c01f86c50006016408085d700120a3c07b8ad6800700c42848297003e04340ae81070d8a013c2a4803f009a018c001826700b603a404e809901a62a5412f80e1005a05ec02388930552245a02cc08d00b211da026c30106d614040188003003e0a5c2f6828502f603840ae819d031e053424e8047055224740488916808f257c04889588063007c14b881b0bda0a1c14280bb00ca06640ae4003852e1cac023881b0a1201840418289009a00c405984b9000611ea041c061008e206c28483130e560a5c05c846303960fe431d81610a86147c29089d080c300fc0654047891a0354065403d81de020a00fc29700e200f43d6801e805b011c01681ec807b02b401e82a503a201ea00fc07100c2007c03d82a5007a139c05c85ed0982084440d853b0c5d007e030829707a214ec083808d017601940748107003e04ca046c28708f60d7c40d4061814601ec03080af02650186051807b07a214ec14b8061011a02ec0808065029a129c0994061852e028c03d81070d8a152401f80d301ea018402a80d1088a08d40d48ba3013d028e03882a5007a02e4046c29716b102161708bd7063a0c7c1ed814902d1019e4cc899510ea266a021c6570085017e5b1802b00da) (ReplayFast.packedGroup 3 0x2c02480010e76026c000876b0e761c84212888d191a050c07c40018002012c02480ca80030024000804b12ad00060008049000a00ec04780030206001c025899b132e03944cc8b35106e2084504802513f218840d48035051a02ac03f40058096000c00080dd000a265c08186cb12d201244cd85d90dbe20dc50488211062205454d86a710f6001c4ee89990d0e2d240138179187a154c5a581a900ba0da41b68a0f001a003c01c80ff0035003e5078049133621ec0e4800f0a76066c05080ce801f1b2c2b3871b05c22f5c0b58365010e0994053400d8c421f2430b8117043e1ecc039400582061b2c4b480491336))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223612 : (runProg 6 (evenMask 217) (s2223612,get4 s2223612 0) p2223612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h48 h91 h93 h106 h117 h122 h127
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u29 := (R u93 Z1428 93)
  have u95 := (R u127 (R u93 (R u91 Z1573 91) 93) 127)
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u125 := (R u127 (R u121 (R u93 Z3144 93) 121) 127)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u93 (R u91 Z1255 91) 93) 121)
  have good : Claims4 f s2223612 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3776,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u6 Z1077 6),Z1952,Z2690⟩,⟨⟨(R u71 Z313 71),Z3926,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1312,Z2191,Z2883⟩,⟨⟨Z575,Z4008,Z575,Z575⟩,(R u93 Z1514 93),(R u106 Z2367 106),Z3158⟩,⟨⟨Z854,Z4128,Z854,Z854⟩,Z1777,Z2580,Z3378⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3829,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1124 7),(R u71 Z2002 71),Z2753⟩,⟨⟨(R Z417 u89 89),Z3946,(R Z417 u89 89),(R Z417 u89 89)⟩,Z1390,Z2232,Z2910⟩,⟨⟨(R u70 Z661 70),Z4030,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1612,(R u127 Z2418 127),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z892,Z4147,Z892,Z892⟩,Z1823,Z2624,Z3500⟩⟩,⟨⟨⟨Z163,Z3873,Z163,Z163⟩,Z1181,Z2062,Z2771⟩,⟨⟨Z478,Z3968,Z478,Z478⟩,Z1412,(R u106 Z2264 106),(R u57 Z2929 57)⟩,⟨⟨(R u71 Z723 71),Z4054,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u65 Z1675 65),Z2484,(R u127 Z3297 127)⟩,⟨Z937,Z1848,Z2652,Z3564⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3904,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1215,(R u106 Z2144 106),Z2810⟩,⟨⟨Z551,Z3990,Z551,Z551⟩,Z1481,(R Z2323 u125 125),Z3075⟩,⟨⟨Z791,Z4099,Z791,Z791⟩,Z1731,(R u121 Z2528 121),Z3320⟩,⟨Z984,(R u6 Z1915 6),Z2674,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u70 Z1093 70),(R u7 Z1968 7),Z2694⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3930 u117 117),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1319 u89 89) u122 122),Z2196,Z2887⟩,⟨⟨Z580,Z4012,Z580,Z580⟩,Z1519,(R u106 Z2372 106),Z3183⟩,⟨⟨Z868,Z4133,Z868,Z868⟩,Z1784,(R Z2589 u122 122),Z3385⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3835,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1142 71),Z2023,Z2757⟩,⟨⟨(R Z443 u42 42),Z3954,(R Z443 u42 42),(R Z443 u42 42)⟩,Z1394,(R u106 Z2251 106),(R u57 Z2916 57)⟩,⟨⟨(R u70 Z670 70),Z4038,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1634 u95 95),(R u127 Z2425 127),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z898,Z4151,Z898,Z898⟩,Z1827,Z2633,Z3509⟩⟩,⟨⟨⟨Z190,Z3877,Z190,Z190⟩,Z1191,(R u57 Z2080 57),Z2792⟩,⟨⟨Z507,Z3972,Z507,Z507⟩,Z1417,Z2269,(R u57 Z2948 57)⟩,⟨⟨Z751,(R Z4058 u117 117),Z751,Z751⟩,(R u65 Z1682 65),Z2488,Z3301⟩,⟨Z951,Z1852,Z2656,Z3602⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3908,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1270,(R u106 Z2152 106),Z2839⟩,⟨⟨Z556,Z3996,Z556,Z556⟩,Z1496,(R Z2328 u125 125),Z3095⟩,⟨⟨(R u1 Z804 1),(R Z4105 u48 48),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1746,Z2557,Z3331⟩,⟨Z1001,(R u6 Z1924 6),Z2678,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3791,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1100 70),(R u7 Z1978 7),Z2698⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3934,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2209,Z2891⟩,⟨⟨(R u93 Z622 93),Z4022,(R u93 Z622 93),(R u93 Z622 93)⟩,Z1525,Z2393,Z3200⟩,⟨⟨Z875,Z4137,Z875,Z875⟩,Z1795,Z2594,Z3417⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3859,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1155 71),Z2045,Z2761⟩,⟨⟨(R u106 Z454 106),Z3960,(R u106 Z454 106),(R u106 Z454 106)⟩,(R u91 Z1404 91),Z2256,(R u57 Z2920 57)⟩,⟨⟨(R u70 Z677 70),Z4042,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1638 u95 95),Z2464,Z3279⟩,⟨⟨(R Z924 u27 27),Z4156,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1832,(R Z2644 u123 123),Z3515⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3896,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1198,(R u121 (R u106 Z2096 106) 121),Z2797⟩,⟨⟨(R u91 Z519 91),Z3976,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1421,Z2299,(R u57 Z2955 57)⟩,⟨⟨Z771,Z4090,Z771,Z771⟩,Z1696,(R u57 Z2497 57),Z3306⟩,⟨Z974,Z1883,Z2660,Z3612⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3916,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1290,(R u106 Z2161 106),(R u127 Z2850 127)⟩,⟨⟨Z561,(R Z4000 u48 48),Z561,Z561⟩,(R Z1502 u29 29),(R (R Z2351 u42 42) u48 48),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u65 Z828 65),Z4109,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1752,Z2565,Z3339⟩,⟨(R (R Z1025 u5 5) u29 29),(R u70 Z1940 70),Z2682,Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3817,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1110,(R u71 Z1994 71),Z2723⟩,⟨⟨(R u65 Z399 65),Z3942,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1386,(R Z2220 u123 123),Z2906⟩,⟨⟨(R u6 Z644 6),Z4026,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1587,Z2413,(R Z3208 u125 125)⟩,⟨⟨Z882,(R (R Z4142 u48 48) u117 117),Z882,Z882⟩,Z1800,Z2618,Z3439⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3863,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1170,Z2054,Z2766⟩,⟨⟨(R u106 Z463 106),(R Z3964 u48 48),(R u106 Z463 106),(R u106 Z463 106)⟩,(R u91 Z1408 91),(R u106 Z2260 106),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z704 7),Z4046,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u1 Z1647 1),Z2473,(R u127 Z3293 127)⟩,⟨⟨(R u91 Z929 91),Z4162,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1839,Z2648,Z3546⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3900,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1207,(R u121 Z2104 121),(R Z2803 u117 117)⟩,⟨⟨Z538,Z3982,Z538,Z538⟩,(R (R (R u93 (R Z1477 u89 89) 93) u95 95) u125 125),Z2311,Z3052⟩,⟨⟨Z784,Z4095,Z784,Z784⟩,(R u106 Z1721 106),(R u57 Z2505 57),Z3316⟩,⟨Z978,(R (R Z1904 u69 69) u117 117),Z2664,Z3620⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3922,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1295,(R (R u106 Z2167 106) u122 122),Z2867⟩,⟨⟨Z567,Z4004,Z567,Z567⟩,(R u93 Z1510 93),(R u106 Z2362 106),(R Z3103 u123 123)⟩,⟨⟨(R Z840 u89 89),(R Z4124 u48 48),(R Z840 u89 89),(R Z840 u89 89)⟩,Z1769,Z2570,Z3372⟩,⟨(R (R Z1053 u69 69) u117 117),(R u70 Z1947 70),Z2686,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3778,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1086 70),(R u7 Z1962 7),Z2691⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3927,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1316 u89 89),Z2193,Z2884⟩,⟨⟨Z577,Z4009,Z577,Z577⟩,(R u93 Z1516 93),(R u106 Z2368 106),Z3179⟩,⟨⟨Z858,Z4129,Z858,Z858⟩,Z1778,Z2583,Z3380⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3830,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1127 7),(R u71 Z2003 71),Z2754⟩,⟨⟨Z421,Z3947,Z421,Z421⟩,Z1391,Z2233,Z2911⟩,⟨⟨(R u70 Z664 70),Z4032,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1613,(R u127 Z2420 127),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z894,(R Z4148 u117 117),Z894,Z894⟩,Z1824,Z2626,Z3501⟩⟩,⟨⟨⟨Z187,Z3874,Z187,Z187⟩,Z1184,Z2064,Z2778⟩,⟨⟨Z481,(R Z3969 u117 117),Z481,Z481⟩,Z1413,(R u106 Z2265 106),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z727 71),(R Z4055 u48 48),(R u71 Z727 71),(R u71 Z727 71)⟩,(R u65 Z1676 65),Z2485,(R u127 Z3298 127)⟩,⟨(R u91 Z939 91),Z1849,Z2653,Z3566⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3905,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1225 57),(R u106 Z2145 106),Z2813⟩,⟨⟨Z552,Z3991,Z552,Z552⟩,Z1492,(R Z2325 u125 125),Z3076⟩,⟨⟨Z792,Z4100,Z792,Z792⟩,(R u106 Z1733 106),(R u121 Z2529 121),Z3321⟩,⟨Z986,(R u6 Z1918 6),Z2675,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3786,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1095 70),(R u7 Z1971 7),Z2695⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3931,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1320 u89 89) u122 122),Z2200,Z2888⟩,⟨⟨(R u93 Z609 93),Z4015,(R u93 Z609 93),(R u93 Z609 93)⟩,Z1520,(R u106 Z2374 106),Z3184⟩,⟨⟨Z870,Z4134,Z870,Z870⟩,Z1786,(R Z2591 u122 122),Z3386⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3839,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1146 71),(R Z2033 u48 48),Z2758⟩,⟨⟨Z450,Z3955,Z450,Z450⟩,Z1395,(R u106 Z2252 106),(R u57 Z2917 57)⟩,⟨⟨(R u70 Z673 70),Z4039,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1635 u95 95),(R u127 Z2427 127),Z3264⟩,⟨⟨Z902,(R Z4153 u117 117),Z902,Z902⟩,Z1828,Z2639,Z3510⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3879,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1193,(R u57 Z2081 57),Z2793⟩,⟨⟨(R u91 Z510 91),Z3973,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1418,Z2274,(R u57 Z2950 57)⟩,⟨⟨(R Z761 u48 48),Z4059,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u65 Z1685 65),(R u57 Z2490 57),Z3303⟩,⟨Z957,Z1866,Z2657,Z3603⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3913,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1271,(R u106 Z2154 106),(R u127 Z2840 127)⟩,⟨⟨Z557,Z3997,Z557,Z557⟩,Z1497,Z2329,Z3096⟩,⟨⟨(R u1 Z806 1),Z4106,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1748,Z2562,Z3333⟩,⟨Z1002,(R u6 Z1925 6),Z2679,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3801,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1102 70),(R u71 Z1988 71),Z2699⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3935,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R (R u91 Z1373 91) u95 95) u123 123),Z2214,Z2896⟩,⟨⟨(R u93 Z625 93),Z4023,(R u93 Z625 93),(R u93 Z625 93)⟩,Z1526,Z2395,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z876,Z4138,Z876,Z876⟩,Z1797,Z2615,Z3432⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3860,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1158 u95 95),Z2048,Z2762⟩,⟨⟨(R u106 Z457 106),Z3961,(R u106 Z457 106),(R u106 Z457 106)⟩,(R u91 Z1405 91),Z2257,(R u57 Z2922 57)⟩,⟨⟨(R u70 Z679 70),(R Z4043 u117 117),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1639,Z2467,Z3282⟩,⟨⟨Z925,(R Z4158 u117 117),Z925,Z925⟩,Z1834,(R Z2645 u123 123),Z3517⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3897,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1200,(R u121 (R u106 Z2098 106) 121),(R Z2800 u117 117)⟩,⟨⟨Z522,Z3979,Z522,Z522⟩,Z1427,Z2304,(R u57 Z3001 57)⟩,⟨⟨Z775,Z4092,Z775,Z775⟩,Z1705,(R u57 Z2499 57),Z3308⟩,⟨Z975,Z1889,Z2661,Z3613⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3919,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1291,(R (R u106 Z2164 106) u122 122),(R Z2855 u117 117)⟩,⟨⟨Z563,Z4001,Z563,Z563⟩,(R Z1505 u29 29),(R u106 Z2356 106),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u65 Z830 65),Z4110,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1754,Z2566,Z3341⟩,⟨(R u93 Z1032 93),(R u70 Z1941 70),Z2683,Z3721⟩⟩⟩,⟨⟨⟨⟨Z35,Z3823,Z35,Z35⟩,(R u7 Z1113 7),(R u71 Z1997 71),Z2724⟩,⟨⟨(R u65 Z405 65),Z3943,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1387,(R Z2222 u123 123),Z2907⟩,⟨⟨(R u6 Z648 6),(R Z4027 u117 117),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1601,(R u127 Z2414 127),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z884,(R Z4143 u48 48),Z884,Z884⟩,Z1803,Z2619,Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3864,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1172,Z2059,Z2767⟩,⟨⟨(R u106 Z466 106),Z3965,(R u106 Z466 106),(R u106 Z466 106)⟩,(R u91 Z1409 91),(R u106 Z2261 106),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z714 71),Z4050,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u1 Z1653 1),Z2477,(R u127 Z3294 127)⟩,⟨⟨Z931,Z4163,Z931,Z931⟩,Z1841,Z2649,Z3548⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3901,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1210,(R u121 Z2106 121),(R Z2804 u117 117)⟩,⟨⟨Z540,Z3983,Z540,Z540⟩,(R (R (R u93 Z1478 93) u95 95) u125 125),Z2315,Z3069⟩,⟨⟨Z786,Z4096,Z786,Z786⟩,(R u106 Z1724 106),(R u121 Z2516 121),Z3317⟩,⟨Z979,Z1905,Z2665,Z3632⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3923 u48 48),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1306,(R (R u106 Z2168 106) u122 122),Z2880⟩,⟨⟨Z568,(R Z4005 u117 117),Z568,Z568⟩,(R u93 Z1511 93),Z2363,(R u57 Z3110 57)⟩,⟨⟨Z845,Z4125,Z845,Z845⟩,Z1773,Z2573,Z3373⟩,⟨Z1057,(R u70 Z1949 70),Z2687,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3780,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1089 70),(R u7 Z1965 7),Z2692⟩,⟨⟨Z315,Z3928,Z315,Z315⟩,(R (R Z1317 u89 89) u122 122),Z2194,Z2885⟩,⟨⟨Z578,Z4010,Z578,Z578⟩,(R u93 Z1517 93),Z2369,Z3180⟩,⟨⟨Z860,Z4130,Z860,Z860⟩,Z1780,Z2586,Z3382⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3832,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1129 7),(R u71 Z2004 71),Z2755⟩,⟨⟨Z424,Z3948,Z424,Z424⟩,Z1392,Z2243,(R u57 Z2914 57)⟩,⟨⟨(R u70 Z667 70),Z4035,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1626,(R u127 Z2422 127),(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩,⟨⟨Z896,Z4149,Z896,Z896⟩,Z1825,Z2627,Z3505⟩⟩,⟨⟨⟨Z188,Z3875,Z188,Z188⟩,Z1187,(R u57 Z2076 57),Z2790⟩,⟨⟨(R u91 Z503 91),(R Z3970 u117 117),(R u91 Z503 91),(R u91 Z503 91)⟩,Z1415,Z2267,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z730 71),Z4056,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u65 Z1679 65),Z2486,(R u127 Z3299 127)⟩,⟨(R u91 Z942 91),Z1850,Z2654,Z3568⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3906,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1226 57),(R u106 Z2148 106),(R u127 Z2837 127)⟩,⟨⟨Z553,Z3992,Z553,Z553⟩,Z1493,(R Z2326 u125 125),Z3077⟩,⟨⟨(R u1 Z795 1),Z4103,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u106 Z1736 106),(R Z2537 u117 117),Z3325⟩,⟨Z998,(R u6 Z1920 6),Z2676,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3787,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1097 70),(R u7 Z1974 7),Z2696⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3932,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R (R u91 (R Z1370 u89 89) 91) u95 95) u123 123),Z2201,Z2889⟩,⟨⟨(R u93 Z616 93),Z4019,(R u93 Z616 93),(R u93 Z616 93)⟩,Z1522,Z2379,Z3198⟩,⟨⟨Z872,(R Z4135 u117 117),Z872,Z872⟩,Z1789,(R Z2592 u122 122),Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1148 71),Z2038,Z2759⟩,⟨⟨(R u106 Z451 106),Z3956,(R u106 Z451 106),(R u106 Z451 106)⟩,(R u91 Z1402 91),(R u106 Z2253 106),(R u57 Z2918 57)⟩,⟨⟨(R u70 Z674 70),(R Z4040 u48 48),(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1636 u95 95),Z2430,Z3275⟩,⟨⟨Z905,Z4154,Z905,Z905⟩,Z1829,(R Z2641 u123 123),Z3512⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3881,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1194,(R u57 Z2083 57),Z2794⟩,⟨⟨(R u91 Z512 91),Z3974,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1419,Z2276,(R u57 Z2951 57)⟩,⟨⟨(R Z763 u48 48),Z4060,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1687,(R u57 Z2493 57),Z3304⟩,⟨Z972,(R Z1874 u5 5),Z2658,Z3606⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3914,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1274,(R u106 Z2156 106),(R u127 Z2841 127)⟩,⟨⟨Z559,Z3998,Z559,Z559⟩,Z1499,Z2337,Z3097⟩,⟨⟨(R u65 Z821 65),Z4107,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1749,Z2563,Z3335⟩,⟨Z1003,(R u70 Z1935 70),Z2680,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3803,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1103 70),(R u71 Z1991 71),Z2721⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3936,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R (R u91 (R Z1374 u89 89) 91) u95 95) u123 123),(R Z2217 u123 123),Z2902⟩,⟨⟨(R Z628 u69 69),(R Z4024 u48 48),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1533,Z2409,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z878,(R Z4140 u48 48),Z878,Z878⟩,Z1798,Z2616,Z3436⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3861,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1163,Z2049,Z2764⟩,⟨⟨Z459,Z3962,Z459,Z459⟩,(R u91 Z1406 91),Z2258,(R u57 Z2923 57)⟩,⟨⟨Z686,Z4044,Z686,Z686⟩,Z1640,Z2468,(R u127 Z3291 127)⟩,⟨⟨(R u91 Z926 91),(R Z4159 u117 117),(R u91 Z926 91),(R u91 Z926 91)⟩,Z1836,(R Z2646 u123 123),Z3519⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3898,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1202,(R u121 (R u106 Z2100 106) 121),(R Z2801 u117 117)⟩,⟨⟨Z527,Z3980,Z527,Z527⟩,(R u93 Z1462 93),Z2306,(R u57 Z3002 57)⟩,⟨⟨Z777,Z4093,Z777,Z777⟩,(R Z1715 u42 42),(R u57 Z2502 57),Z3309⟩,⟨Z976,(R (R Z1901 u69 69) u117 117),Z2662,Z3616⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3920,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1292,(R u106 Z2165 106),Z2859⟩,⟨⟨Z564,Z4002,Z564,Z564⟩,(R u93 Z1508 93),(R u106 Z2360 106),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u65 Z834 65),Z4111,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1760,Z2567,Z3352⟩,⟨(R u93 Z1035 93),(R u70 Z1944 70),Z2684,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3827,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1116 7),(R u71 Z1999 71),Z2725⟩,⟨⟨(R u65 Z409 65),Z3944,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1388,Z2223,Z2908⟩,⟨⟨(R u6 Z650 6),Z4028,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1609,Z2415,(R u127 Z3245 127)⟩,⟨⟨Z886,(R Z4144 u48 48),Z886,Z886⟩,Z1804,Z2620,Z3488⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,Z1176,Z2060,Z2768⟩,⟨⟨Z468,Z3966,Z468,Z468⟩,(R u91 Z1410 91),(R u106 Z2262 106),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z717 71),Z4051,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u65 Z1670 65),Z2482,(R u127 Z3295 127)⟩,⟨⟨(R u91 Z933 91),Z4165,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1846,Z2650,Z3550⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3902,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1212,(R u121 Z2107 121),Z2806⟩,⟨⟨Z548,Z3984,Z548,Z548⟩,(R (R u93 (R Z1479 u89 89) 93) u125 125),Z2317,Z3073⟩,⟨⟨Z787,(R Z4097 u117 117),Z787,Z787⟩,(R u106 Z1727 106),(R u121 Z2522 121),Z3318⟩,⟨Z981,(R u6 Z1912 6),Z2666,Z3633⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3924 u48 48),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1307,(R (R u106 Z2169 106) u122 122),Z2881⟩,⟨⟨Z569,(R Z4006 u117 117),Z569,Z569⟩,(R u93 Z1512 93),Z2365,(R u57 Z3111 57)⟩,⟨⟨Z847,Z4126,Z847,Z847⟩,Z1774,Z2577,Z3375⟩,⟨(R u6 Z1060 6),(R u70 Z1950 70),Z2688,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3783,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1091 70),(R u7 Z1967 7),Z2693⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3929 u117 117),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1318 u89 89) u122 122),Z2195,Z2886⟩,⟨⟨Z579,Z4011,Z579,Z579⟩,Z1518,Z2371,Z3181⟩,⟨⟨Z863,(R Z4132 u48 48),Z863,Z863⟩,Z1783,(R Z2588 u122 122),Z3384⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3833,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1139 71),Z2011,Z2756⟩,⟨⟨Z433,Z3953,Z433,Z433⟩,Z1393,(R u106 Z2250 106),(R u57 Z2915 57)⟩,⟨⟨(R u70 Z668 70),Z4036,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1628,(R u127 Z2424 127),(R u127 (R (R Z3262 u95 95) u123 123) 127)⟩,⟨⟨Z897,Z4150,Z897,Z897⟩,Z1826,Z2630,Z3508⟩⟩,⟨⟨⟨Z189,Z3876,Z189,Z189⟩,Z1190,(R u57 Z2078 57),Z2791⟩,⟨⟨(R u91 Z506 91),Z3971,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1416,Z2268,(R u57 Z2947 57)⟩,⟨⟨Z739,Z4057,Z739,Z739⟩,(R u65 Z1681 65),Z2487,(R u127 Z3300 127)⟩,⟨Z947,Z1851,Z2655,Z3570⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3907,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1269,(R u106 Z2150 106),Z2838⟩,⟨⟨Z554,Z3995,Z554,Z554⟩,Z1494,(R Z2327 u125 125),Z3078⟩,⟨⟨(R u1 Z798 1),Z4104,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1742,Z2541,Z3327⟩,⟨Z1000,(R u6 Z1923 6),Z2677,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3789,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1099 70),(R u7 Z1977 7),Z2697⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3933,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R (R u91 (R Z1371 u89 89) 91) u95 95) u123 123),Z2203,Z2890⟩,⟨⟨(R u93 Z618 93),Z4020,(R u93 Z618 93),(R u93 Z618 93)⟩,Z1523,Z2382,Z3199⟩,⟨⟨Z873,Z4136,Z873,Z873⟩,Z1794,(R Z2593 u122 122),Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3858,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1152 71),Z2042,Z2760⟩,⟨⟨Z453,Z3959,Z453,Z453⟩,(R u91 Z1403 91),Z2255,(R u57 Z2919 57)⟩,⟨⟨(R u70 Z676 70),Z4041,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1637 u95 95),Z2462,Z3277⟩,⟨⟨(R Z919 u27 27),Z4155,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1830,(R Z2642 u123 123),Z3514⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3895,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1196,(R u121 (R u106 Z2093 106) 121),Z2796⟩,⟨⟨(R u91 Z516 91),Z3975,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1420,Z2278,(R u57 Z2953 57)⟩,⟨⟨Z768,Z4061,Z768,Z768⟩,Z1693,(R u57 Z2496 57),Z3305⟩,⟨Z973,Z1880,Z2659,Z3611⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3915,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1280,(R u106 Z2158 106),(R u127 Z2849 127)⟩,⟨⟨Z560,(R Z3999 u48 48),Z560,Z560⟩,Z1500,Z2339,Z3098⟩,⟨⟨(R u65 Z824 65),(R Z4108 u117 117),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1751,Z2564,Z3337⟩,⟨Z1004,(R u70 Z1938 70),Z2681,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3806,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1105,(R u71 Z1993 71),Z2722⟩,⟨⟨(R u65 Z396 65),Z3940,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1375,(R Z2219 u123 123),Z2903⟩,⟨⟨Z633,Z4025,Z633,Z633⟩,(R (R (R Z1560 u27 27) u29 29) u63 63),(R u127 Z2411 127),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z880,(R Z4141 u48 48),Z880,Z880⟩,Z1799,Z2617,Z3437⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3862,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1168,Z2051,Z2765⟩,⟨⟨(R u106 Z460 106),(R Z3963 u48 48),(R u106 Z460 106),(R u106 Z460 106)⟩,(R u91 Z1407 91),Z2259,(R u57 Z2924 57)⟩,⟨⟨(R u7 Z694 7),Z4045,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u1 Z1644 1),Z2470,(R u127 Z3292 127)⟩,⟨⟨Z928,(R Z4160 u117 117),Z928,Z928⟩,Z1837,Z2647,Z3521⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3899,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1204,(R u121 Z2102 121),(R Z2802 u117 117)⟩,⟨⟨Z537,Z3981,Z537,Z537⟩,(R (R (R u93 (R Z1476 u89 89) 93) u95 95) u125 125),Z2309,(R u57 Z3013 57)⟩,⟨⟨Z781,(R Z4094 u48 48),Z781,Z781⟩,Z1720,(R u57 Z2503 57),Z3310⟩,⟨Z977,(R (R Z1902 u69 69) u117 117),Z2663,Z3619⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3921,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1293,(R (R u106 Z2166 106) u122 122),Z2863⟩,⟨⟨Z566,Z4003,Z566,Z566⟩,(R u93 Z1509 93),(R u106 Z2361 106),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u65 Z837 65),Z4123,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1763,Z2568,Z3355⟩,⟨(R u93 Z1041 93),(R u70 Z1946 70),Z2685,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3828,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1122 7),(R u71 Z2000 71),Z2726⟩,⟨⟨(R u65 Z412 65),Z3945,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1389,Z2231,Z2909⟩,⟨⟨(R u6 Z653 6),Z4029,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1610,(R u127 Z2416 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨Z889,(R Z4145 u48 48),Z889,Z889⟩,Z1806,Z2621,Z3489⟩⟩,⟨⟨⟨Z161,Z3868,Z161,Z161⟩,Z1178,Z2061,Z2770⟩,⟨⟨Z474,Z3967,Z474,Z474⟩,(R u91 Z1411 91),(R u106 Z2263 106),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z721 71),Z4053,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u65 Z1673 65),Z2483,(R u127 Z3296 127)⟩,⟨(R u91 Z935 91),Z1847,Z2651,Z3563⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3903,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1213,(R u121 Z2109 121),Z2807⟩,⟨⟨Z550,Z3989,Z550,Z550⟩,(R (R (R u93 (R Z1480 u89 89) 93) u95 95) u125 125),Z2320,Z3074⟩,⟨⟨Z789,Z4098,Z789,Z789⟩,(R u106 Z1730 106),(R u121 Z2523 121),Z3319⟩,⟨Z982,(R u6 Z1914 6),Z2667,Z3641⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3925,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1309,Z2170,Z2882⟩,⟨⟨Z574,Z4007,Z574,Z574⟩,(R u93 Z1513 93),(R u106 Z2366 106),(R u57 Z3122 57)⟩,⟨⟨Z849,(R Z4127 u117 117),Z849,Z849⟩,Z1775,Z2579,Z3376⟩,⟨(R u6 Z1074 6),(R u70 Z1951 70),Z2689,Z3775⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223612 ok2223612)
