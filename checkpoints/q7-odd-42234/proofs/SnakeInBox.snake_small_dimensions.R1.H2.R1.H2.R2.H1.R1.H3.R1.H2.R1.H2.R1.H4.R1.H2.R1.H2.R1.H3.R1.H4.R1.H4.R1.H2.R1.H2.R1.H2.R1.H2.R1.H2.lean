import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8855513644349823500462) (lf 155653) (lf 155653)) (node (lf 6641602578041397330052) (lf 3178833) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 9298023808194401697964) (lf 117661166649416) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 53332287332377)) (node (node (lf 1695889) (lf 16712016057) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 1089543) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595545760) (lf 139103053766869)) (node (node (lf 1253401) (lf 141304359002337) (lf 1253401) (lf 1253401)) (node (lf 132503030849705) (lf 15435874311) (lf 132503030849705) (lf 132503030849705)) (lf 128107668971721) (lf 123710025179345)) (node (node (lf 2214846491) (lf 3490073) (lf 2214846491) (lf 2214846491)) (node (lf 101717107875993) (lf 102265856147496) (lf 101717107875993) (lf 101717107875993)) (lf 16040845519) (lf 16175145129))) (node (node (node (lf 172037) (lf 132507192107241) (lf 172037) (lf 172037)) (node (lf 100617059377319) (lf 3342687) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823216705583) (lf 138552693194836) (lf 69823216705583) (lf 69823216705583)) (lf 136904298930389)) (node (node (lf 1712273) (lf 140754468831420) (lf 1712273) (lf 1712273)) (node (lf 4094009381) (lf 12885991488) (lf 4094009381) (lf 4094009381)) (lf 13490495683) (lf 9298167940976408625308)) (node (node (lf 119307817394325) (lf 141303956119745) (lf 119307817394325) (lf 119307817394325)) (node (lf 103366442524836) (lf 12080021521) (lf 103366442524836) (lf 103366442524836)) (lf 129206375243971) (lf 9445746396616225063072)) (node (node (lf 12819095703) (lf 3309863) (lf 12819095703) (lf 12819095703)) (node (lf 9150449853405433495704) (lf 109963242962996) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 132505178579145) (lf 129758144315562))) (node (node (node (lf 1122313) (lf 9445818464107210014896) (lf 1122313) (lf 1122313)) (node (lf 89464347790445215167578120) (lf 3342701) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 140200551866543) (lf 139652607492186) (lf 140200551866543) (lf 140200551866543)) (lf 51133398212635)) (node (node (lf 99516071190675) (lf 17249067199) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228259887) (lf 16107217008) (lf 4228259887) (lf 4228259887)) (lf 56630687883331) (lf 123710025195735)) (node (node (lf 87421711769747) (lf 3350935) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416639143) (lf 15033171985) (lf 12416639143) (lf 12416639143)) (lf 6241755205) (lf 1612349146718330918)) (node (node (lf 106113677910169) (lf 3408183) (lf 106113677910169) (lf 106113677910169)) (node (lf 855787295844155546) (lf 119858981978166) (lf 855787295844155546) (lf 855787295844155546)) (lf 118761551593620) (lf 16175177933))) (node (node (node (lf 630813) (lf 2089175) (lf 630813) (lf 630813)) (node (lf 8560118009301034123428) (lf 3539321) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 96718788228421268288241696) (lf 136355548954736) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1810525)) (node (node (lf 30238650343447) (lf 70927023808577) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040583343) (lf 12080701492) (lf 16040583343) (lf 16040583343)) (lf 1646665) (lf 9371954918370892693662)) (node (node (lf 4093878299) (lf 3162383) (lf 4093878299) (lf 4093878299)) (node (lf 35737953542185) (lf 100065759117336) (lf 35737953542185) (lf 35737953542185)) (lf 6376005711) (lf 66527500754985)) (node (node (lf 11476967587) (lf 3522881) (lf 11476967587) (lf 11476967587)) (node (lf 106115557187757) (lf 131953878499386) (lf 106115557187757) (lf 106115557187757)) (lf 14967038151) (lf 132507192090855)))) (node (node (node (node (lf 1204357) (lf 1974385) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 3424597) (lf 30239724216359) (lf 30239724216359)) (node (lf 9298023808193998979228) (lf 15705112648) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 53332287234073)) (node (node (lf 1433759) (lf 141303956054201) (lf 1433759) (lf 1433759)) (node (lf 837765199746654370) (lf 1187973) (lf 837765199746654370) (lf 837765199746654370)) (lf 1597507) (lf 123709890928845)) (node (node (lf 48930482233367) (lf 141304358969537) (lf 48930482233367) (lf 48930482233367)) (node (lf 132504104607917) (lf 16107044871) (lf 132504104607917) (lf 132504104607917)) (lf 8560262138234951729288) (lf 123710025113761)) (node (node (lf 2080595991) (lf 3244315) (lf 2080595991) (lf 2080595991)) (node (lf 136902151184565) (lf 117659019165736) (lf 136902151184565) (lf 136902151184565)) (lf 62127843434569) (lf 136905372803273))) (node (node (node (lf 1220741) (lf 132507192074449) (lf 1220741) (lf 1220741)) (node (lf 127005875298467) (lf 3473761) (lf 127005875298467) (lf 127005875298467)) (node (lf 106115691405495) (lf 126458199326806) (lf 106115691405495) (lf 106115691405495)) (lf 136903762026649)) (node (node (lf 1812127763) (lf 1153060608667254972) (lf 1812127763) (lf 1812127763)) (node (lf 11611234469) (lf 14228168788) (lf 11611234469) (lf 11611234469)) (lf 117111747322053) (lf 53332690001999)) (node (node (lf 6789122479188201341064) (lf 9482770506747171569856) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 846777897163456660) (lf 12482723857) (lf 846777897163456660) (lf 846777897163456660)) (lf 129207314800843) (lf 15906414757)) (node (node (lf 1318945) (lf 3457321) (lf 1318945) (lf 1318945)) (node (lf 33539064422427) (lf 123157382692916) (lf 33539064422427) (lf 33539064422427)) (lf 8855378520966094717072) (lf 68727060930605))) (node (node (node (lf 79791760605864921497911300) (lf 9445818463007429755056) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121824421) (lf 3441009) (lf 97318121824421) (lf 97318121824421)) (node (lf 7084410014100092207262) (lf 136354475212896) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1558297154291458074)) (node (node (lf 117110136283283) (lf 17114718431) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243495) (lf 16912523388) (lf 4228243495) (lf 4228243495)) (lf 113812943986883) (lf 123710025162959)) (node (node (lf 120407060603027) (lf 3514795) (lf 120407060603027) (lf 120407060603027)) (node (lf 855785096552431766) (lf 1916945) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832738507) (lf 16040927463)) (node (node (lf 123705863938201) (lf 3522871) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738222026805) (lf 131953610063926) (lf 35738222026805) (lf 35738222026805)) (lf 52232775721031) (lf 16980484301))) (node (node (node (lf 1679505) (lf 1761463) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034107016) (lf 3391869) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 106115691421881) (lf 139654620758136) (lf 106115691421881) (lf 106115691421881)) (lf 53332555816989)) (node (node (lf 47832447049751) (lf 70926889590897) (lf 47832447049751) (lf 47832447049751)) (node (lf 62125695688745) (lf 12885426183) (lf 62125695688745) (lf 62125695688745)) (lf 99135164195684672269221896) (lf 53332689952801)) (node (node (lf 10805813403) (lf 3293455) (lf 10805813403) (lf 10805813403)) (node (lf 66524279119897) (lf 116558433779736) (lf 66524279119897) (lf 66524279119897)) (lf 6375989319) (lf 62129453998121)) (node (node (lf 10773096719422698307588) (lf 3227975) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 103916399665309) (lf 109964048269376) (lf 103916399665309) (lf 103916399665309)) (lf 53332287348821) (lf 140203907735783)))) (node (node (node (node (lf 1335431) (lf 62129856913457) (lf 1335431) (lf 1335431)) (node (lf 56628540137507) (lf 3473751) (lf 56628540137507) (lf 56628540137507)) (node (lf 35738356244511) (lf 139651399532616) (lf 35738356244511) (lf 35738356244511)) (lf 119311441764553)) (node (node (lf 1187857) (lf 8389501021) (lf 1187857) (lf 1187857)) (node (lf 1053944579064422562) (lf 11275378728) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1450199766641705027) (lf 139103322218653)) (node (node (lf 84628054252196339615170568) (lf 141304224751857) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8855301943827497320592) (lf 16912449543) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 50032947060803) (lf 141302345441489)) (node (node (lf 6375858207) (lf 3277089) (lf 6375858207) (lf 6375858207)) (node (lf 106115288604825) (lf 15704850472) (lf 106115288604825) (lf 106115288604825)) (lf 62128917192777) (lf 9150666052579047833768))) (node (node (node (lf 73735) (lf 141303419347153) (lf 73735) (lf 73735)) (node (lf 8486322024707362447494) (lf 3359079) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 106115691372719) (lf 138552827412566) (lf 106115691372719) (lf 106115691372719)) (lf 136903761928345)) (node (node (lf 10403111059) (lf 1720445434923434078) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 14630821978) (lf 12685025453) (lf 12685025453)) (lf 7822338331541218279556) (lf 69825498701855)) (node (node (lf 7969822190145161576584) (lf 3162371) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 34638307581975) (lf 13422362641) (lf 34638307581975) (lf 34638307581975)) (lf 1679437) (lf 15839297700)) (node (node (lf 35736342732825) (lf 3309867) (lf 35736342732825) (lf 35736342732825)) (node (lf 1414163272302936090) (lf 136351522422836) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 1744981) (lf 132507057873101))) (node (node (node (lf 7379454313395251101828) (lf 1024085) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521160359) (lf 3539313) (lf 128105521160359) (lf 128105521160359)) (node (lf 9371810785588483047582) (lf 131956831289446) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 121510733373595)) (node (node (lf 117110136348821) (lf 1153061708313116862) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702695) (lf 1187847) (lf 11879702695) (lf 11879702695)) (lf 127007486189767) (lf 140202833862815)) (node (node (lf 120409073901723) (lf 3211529) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339772813337) (lf 16643981329) (lf 31339772813337) (lf 31339772813337)) (lf 15906513101) (lf 128108608413863)) (node (node (lf 8264866511433774596240) (lf 3522875) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723570860085) (lf 105565599039546) (lf 68723570860085) (lf 68723570860085)) (lf 1540282755513507862) (lf 69826572574823))) (node (node (node (lf 1679533) (lf 8658034745) (lf 1679533) (lf 1679533)) (node (lf 10994520702001000833058) (lf 3383707) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197744825) (lf 53332555767837)) (node (node (lf 100615582834835) (lf 70926889525313) (lf 100615582834835) (lf 100615582834835)) (node (lf 62126769446957) (lf 14227767303) (lf 62126769446957) (lf 62126769446957)) (lf 99135754527527676485861384) (lf 106389051217826615441096736)) (node (node (lf 10805813397) (lf 3178773) (lf 10805813397) (lf 10805813397)) (node (lf 66524279021593) (lf 126454038577176) (lf 66524279021593) (lf 66524279021593)) (lf 14027448519) (lf 15638257865)) (node (node (lf 11342749859) (lf 3424585) (lf 11342749859) (lf 11342749859)) (node (lf 106115557138605) (lf 123158187999296) (lf 106115557138605) (lf 106115557138605)) (lf 53332287348809) (lf 140203907735727)))) (node (node (node (node (lf 1597603) (lf 111225898279995991999184944) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 3440987) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823350956087) (lf 126458065109076) (lf 69823350956087) (lf 69823350956087)) (lf 136904298930391)) (node (node (lf 663569) (lf 141304224653501) (lf 663569) (lf 663569)) (node (lf 4094009387) (lf 12214902838) (lf 4094009387) (lf 4094009387)) (lf 111063963566275) (lf 8265136760400524181660)) (node (node (lf 84122774184073) (lf 141304224686273) (lf 84122774184073) (lf 84122774184073)) (node (lf 11363464596172608667668) (lf 10200743953) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 113813212455107) (lf 8302034753247350751392)) (node (node (lf 14966595743) (lf 3227941) (lf 14966595743) (lf 14966595743)) (node (lf 7084382990303170461848) (lf 139649252048936) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 123709085573321) (lf 131407411765419))) (node (node (node (lf 1122439) (lf 141303419314353) (lf 1122439) (lf 1122439)) (node (lf 57727649128487) (lf 3539303) (lf 57727649128487) (lf 57727649128487)) (node (lf 140200686117023) (lf 15705260122) (lf 140200686117023) (lf 140200686117023)) (lf 9150593986187843141784)) (node (node (lf 29139004497941) (lf 14093889002892771967038) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906349229) (lf 15436128358) (lf 15906349229) (lf 15906349229)) (lf 47834058006599) (lf 69825364451359)) (node (node (lf 50031738740763) (lf 3227907) (lf 50031738740763) (lf 50031738740763)) (node (lf 11437260579666835849238) (lf 14362001425) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7315497035) (lf 61029942616103)) (node (node (lf 87045020344130017658339344) (lf 3375413) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 103916399583387) (lf 105565330604086) (lf 103916399583387) (lf 103916399583387)) (lf 119311307415701) (lf 15906726061))) (node (node (node (lf 237573) (lf 2040039) (lf 237573) (lf 237573)) (node (lf 101716705222793) (lf 3424633) (lf 101716705222793) (lf 101716705222793)) (node (lf 35738356162593) (lf 16108044400) (lf 35738356162593) (lf 35738356162593)) (lf 122060556427418)) (node (node (lf 7822230220957683957892) (lf 70927023841377) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226795) (lf 10201653272) (lf 12819226795) (lf 12819226795)) (lf 8486430125394151096454) (lf 140202699612367)) (node (node (lf 981886983952629915) (lf 3244301) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524816023607) (lf 17046683665) (lf 66524816023607) (lf 66524816023607)) (lf 8707854109071898132676) (lf 66528037642343)) (node (node (lf 2617548835) (lf 3375425) (lf 2617548835) (lf 2617548835)) (node (lf 68723839311901) (lf 119859250413626) (lf 68723839311901) (lf 68723839311901)) (lf 122610110881991) (lf 69826572574767))) (node (node (node (lf 647185) (lf 17249018089) (lf 647185) (lf 647185)) (node (lf 129204361732267) (lf 3506559) (lf 129204361732267) (lf 129204361732267)) (lf 141300197728441) (lf 123709890977997)) (node (node (lf 6715326495144419672198) (lf 70926620958785) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 97318524526761) (lf 14630469639) (lf 97318524526761) (lf 97318524526761)) (lf 119311039013061) (lf 106390194929469984315408416)) (node (node (lf 14832345237) (lf 3375385) (lf 14832345237) (lf 14832345237)) (node (lf 136901614297269) (lf 138548666662936) (lf 136901614297269) (lf 136901614297269)) (lf 14966972619) (lf 132506789404841)) (node (node (lf 99517413531813) (lf 3195211) (lf 99517413531813) (lf 99517413531813)) (node (lf 139101174472861) (lf 136352327729216) (lf 139101174472861) (lf 139101174472861)) (lf 48934106505241) (lf 140203773485263))))) (node (node (node (node (node (lf 286725) (lf 9372026984762365821102) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 3211601) (lf 1368103) (lf 1368103)) (node (lf 9298023808194401697948) (lf 119860189937736) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 66526426865737)) (node (node (lf 1302663) (lf 16711884985) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 139269) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933595480224) (lf 121510733455517)) (node (node (lf 18143619768341) (lf 141304359002305) (lf 18143619768341) (lf 18143619768341)) (node (lf 132504104607919) (lf 15436144742) (lf 132504104607919) (lf 132504104607919)) (lf 8560262142083443769540) (lf 141302345490649)) (node (node (lf 2214846487) (lf 3522841) (lf 2214846487) (lf 2214846487)) (node (lf 136901614297241) (lf 105564391079976) (lf 136901614297241) (lf 136901614297241)) (lf 8781650092566125297862) (lf 16712016073))) (node (node (node (lf 303109) (lf 141303419363565) (lf 303109) (lf 303109)) (node (lf 127005875314855) (lf 3375457) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216705567) (lf 139652204838996) (lf 69823216705567) (lf 69823216705567)) (lf 123709622493337)) (node (node (lf 1204243) (lf 140754468700348) (lf 1204243) (lf 1204243)) (node (lf 7315234853) (lf 13422362629) (lf 7315234853) (lf 7315234853)) (lf 117111747289283) (lf 1826911)) (node (node (lf 101715094446217) (lf 141303419248833) (lf 101715094446217) (lf 101715094446217)) (node (lf 103366442524820) (lf 12080783412) (lf 103366442524820) (lf 103366442524820)) (lf 129207314784459) (lf 15906709701)) (node (node (lf 14966579351) (lf 3375401) (lf 14966579351) (lf 14966579351)) (node (lf 9150449853405299277976) (lf 116560312827956) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 132506252353741) (lf 130857655943338))) (node (node (node (lf 40134926082057) (lf 8892402629997261095088) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347826474012186542088) (lf 3285391) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 140200551866527) (lf 126458870415456) (lf 140200551866527) (lf 140200551866527)) (lf 52232909840411)) (node (node (lf 117108257235091) (lf 141304358887647) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449485359) (lf 16643981317) (lf 7449485359) (lf 7449485359)) (lf 56630687948871) (lf 123710025195727)) (node (node (lf 102815008792731) (lf 3416479) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416639127) (lf 15033573472) (lf 12416639127) (lf 12416639127)) (lf 7315497029) (lf 1612345848116068390)) (node (node (lf 123705863954585) (lf 3424567) (lf 123705863954585) (lf 123705863954585)) (node (lf 103366643761306) (lf 123157516910646) (lf 103366643761306) (lf 103366643761306)) (lf 120960574849172) (lf 16175177901))) (node (node (node (lf 9887797121271134814212) (lf 2089143) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560081976655523119240) (lf 3187075) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 96718788228421268288176160) (lf 138554572243056) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 53332555817045)) (node (node (lf 47830836387863) (lf 70927023743073) (lf 47830836387863) (lf 47830836387863)) (node (lf 8781505959783715651750) (lf 12214255623) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 48933703852103) (lf 9371950412022486253726)) (node (node (lf 4093911069) (lf 3211535) (lf 4093911069) (lf 4093911069)) (node (lf 35737953542169) (lf 102264782405656) (lf 35737953542169) (lf 35737953542169)) (lf 7449747535) (lf 57731273269289)) (node (node (lf 11476983971) (lf 3547567) (lf 11476983971) (lf 11476983971)) (node (lf 106115557187741) (lf 136351925076026) (lf 106115557187741) (lf 106115557187741)) (lf 14967038103) (lf 140203907735787)))) (node (node (node (node (lf 1335429) (lf 62129856946257) (lf 1335429) (lf 1335429)) (node (lf 56628003282983) (lf 3359063) (lf 56628003282983) (lf 56628003282983)) (node (lf 1564735) (lf 131954818023496) (lf 1564735) (lf 1564735)) (lf 66526963769369)) (node (node (lf 1695903) (lf 136904835801273) (lf 1695903) (lf 1695903)) (node (lf 1053937981860438178) (lf 10200743941) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 4765294659) (lf 139103322218709)) (node (node (lf 48932092846103) (lf 141304358904033) (lf 48932092846103) (lf 48932092846103)) (node (lf 132504104607913) (lf 16107233392) (lf 132504104607913) (lf 132504104607913)) (lf 8560262142083443769480) (lf 123709890961617)) (node (node (lf 4228112411) (lf 3277083) (lf 4228112411) (lf 4228112411)) (node (lf 101716973658265) (lf 119858042454056) (lf 101716973658265) (lf 101716973658265)) (lf 62128917192783) (lf 136905372803241))) (node (node (node (lf 1351813) (lf 132507192074417) (lf 1351813) (lf 1351813)) (node (lf 6715398561535624495238) (lf 3490145) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115691405487) (lf 15705227350) (lf 106115691405487) (lf 106115691405487)) (lf 136904298930377)) (node (node (lf 1234000593027235859) (lf 2089087) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 12684992683) (lf 14362001413) (lf 12684992683) (lf 12684992683)) (lf 13758963909) (lf 69825498701911)) (node (node (lf 7969714099905612644488) (lf 9482770506746634698944) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1499191) (lf 12483436602) (lf 1499191) (lf 1499191)) (lf 129207314768067) (lf 15839592644)) (node (node (lf 35736342749209) (lf 3522857) (lf 35736342749209) (lf 35736342749209)) (node (lf 1414164371881812010) (lf 126455917625396) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 8855446076609906966672) (lf 1639378441399271468))) (node (node (node (lf 110512261243017) (lf 1024121) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919941079177) (lf 3457393) (lf 92919941079177) (lf 92919941079177)) (node (lf 9371810785588751548590) (lf 138553498501216) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 1558297154224209946)) (node (node (lf 99516339658901) (lf 17114718399) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468967) (lf 17046683653) (lf 7449468967) (lf 7449468967)) (lf 118210990497987) (lf 140202833862871)) (node (node (lf 120409073885339) (lf 3547567) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515577) (lf 1917073) (lf 1515577) (lf 1515577)) (lf 15906480331) (lf 131407277777063)) (node (node (lf 123708011454621) (lf 3359035) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738222026797) (lf 136351656640566) (lf 35738222026797) (lf 35738222026797)) (lf 52232775720983) (lf 16980484269))) (node (node (node (lf 1286277) (lf 1144050660230742198) (lf 1286277) (lf 1286277)) (node (lf 1400875) (lf 3416479) (lf 1400875) (lf 1400875)) (node (lf 141300197744829) (lf 139654889193596) (lf 141300197744829) (lf 141300197744829)) (lf 68725718605909)) (node (node (lf 84022336846697872777953286) (lf 70926889590881) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62126769446959) (lf 12886007872) (lf 62126769446959) (lf 62126769446959)) (lf 99135754491495030974873608) (lf 53332555735073)) (node (node (lf 10537361557) (lf 3326223) (lf 10537361557) (lf 10537361557)) (node (lf 35737953443865) (lf 117657945423896) (lf 35737953443865) (lf 35737953443865)) (lf 7449862223) (lf 66527500509225)) (node (node (lf 10773132750418740527108) (lf 3342663) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 139100906021045) (lf 116561118134336) (lf 139100906021045) (lf 139100906021045)) (lf 48934106603593) (lf 132507192058063)))) (node (node (node (node (lf 1597575) (lf 62129856716849) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 3490135) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823350956091) (lf 117661971955796) (lf 69823350956091) (lf 69823350956091)) (lf 136903762043093)) (node (node (lf 139273) (lf 68726792364093) (lf 139273) (lf 139273)) (node (lf 1417261) (lf 12080021509) (lf 1417261) (lf 1417261)) (lf 13356277955) (lf 139103053717709)) (node (node (lf 84628054252200188107210760) (lf 141304224751841) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8855301943827497287824) (lf 16912539772) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 50033081278531) (lf 123709622460577)) (node (node (lf 10805829787) (lf 3359011) (lf 10805829787) (lf 10805829787)) (node (lf 136902151184553) (lf 131952670539816) (lf 136902151184553) (lf 136902151184553)) (lf 101553310987325458780586000) (lf 131407546245323))) (node (node (node (lf 188423) (lf 141303419347121) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 3424615) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691372703) (lf 139652339056726) (lf 106115691372703) (lf 106115691372703)) (lf 9150593986187843240136)) (node (node (lf 84672462880915) (lf 1720445434923434046) (lf 84672462880915) (lf 84672462880915)) (node (lf 15906250925) (lf 15033171973) (lf 15906250925) (lf 15906250925)) (lf 1630279) (lf 52232909938767)) (node (node (lf 7969822190145161560200) (lf 3187075) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1396149973103861798) (lf 13422960712) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 5436448843) (lf 129757942939812)) (node (node (lf 53328528777241) (lf 3178801) (lf 53328528777241) (lf 53328528777241)) (node (lf 1414164371814563866) (lf 138550545711156) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 12544200349672429617172) (lf 132507057873069))) (node (node (node (lf 237585) (lf 1024053) (lf 237585) (lf 237585)) (node (lf 101716705222821) (lf 3252619) (lf 101716705222821) (lf 101716705222821)) (node (lf 9371806279240076607646) (lf 136354877866086) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 122610245001371)) (node (node (lf 6641530511650192507012) (lf 2105473) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819243183) (lf 1105937) (lf 12819243183) (lf 12819243183)) (lf 118211393151171) (lf 122610245099727)) (node (node (lf 120409073868947) (lf 3227913) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136309) (lf 16644186232) (lf 66524279136309) (lf 66524279136309)) (lf 14832738501) (lf 16040911047)) (node (node (lf 8265006124671624773776) (lf 3178813) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738221977645) (lf 109963645616186) (lf 35738221977645) (lf 35738221977645)) (lf 1540279456911376406) (lf 62129856897103))) (node (node (node (lf 918828892453732484) (lf 8121032761) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 1342097980676988962) (lf 3408255) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 106115691323553) (lf 68725987057741)) (node (node (lf 118207768879251) (lf 70926889394241) (lf 118207768879251) (lf 118207768879251)) (node (lf 62126769446953) (lf 14228185172) (lf 62126769446953) (lf 62126769446953)) (lf 128106595147973) (lf 106390194929471084095537184)) (node (node (lf 12684894365) (lf 3195157) (lf 12684894365) (lf 12684894365)) (node (lf 106115288719541) (lf 15704719384) (lf 106115288719541) (lf 106115288719541)) (lf 14966989007) (lf 15638257833)) (node (node (lf 99517413499043) (lf 3457353) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557138589) (lf 126456722931776) (lf 106115557138589) (lf 106115557138589)) (lf 66526963769431) (lf 140203773485287)))) (node (node (node (node (lf 873787397950718084) (lf 111225898279995991998988336) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 96218610196643) (lf 3490139) (lf 96218610196643) (lf 96218610196643)) (node (lf 69823350956079) (lf 15705210964) (lf 69823350956079) (lf 69823350956079)) (lf 123709622509721)) (node (node (lf 1187977) (lf 141304224522429) (lf 1187977) (lf 1187977)) (node (lf 3288703013) (lf 12482723845) (lf 3288703013) (lf 3288703013)) (lf 1613893) (lf 9298167940976811344028)) (node (node (lf 119307280507017) (lf 141304224555201) (lf 119307280507017) (lf 119307280507017)) (node (lf 103916265447589) (lf 10201735192) (lf 103916265447589) (lf 103916265447589)) (lf 120410416455883) (lf 9445746397716005191840)) (node (node (lf 10671579287) (lf 3162407) (lf 10671579287) (lf 10671579287)) (node (lf 9150449853405433594024) (lf 100067638165556) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 132505178595529) (lf 130857723322570))) (node (node (node (lf 1237127) (lf 132506789224625) (lf 1237127) (lf 1237127)) (node (lf 57727112241161) (lf 3178861) (lf 57727112241161) (lf 57727112241161)) (node (lf 105015911309487) (lf 131956025983066) (lf 105015911309487) (lf 105015911309487)) (lf 9150593986187708924056)) (node (node (lf 46732801155093) (lf 1720444884026638398) (lf 46732801155093) (lf 46732801155093)) (node (lf 8707709976289488486564) (lf 1916933) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630151028807) (lf 69825364418639)) (node (node (lf 50031738707987) (lf 3252619) (lf 50031738707987) (lf 50031738707987)) (node (lf 1396149973036613654) (lf 14362484822) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 5436448837) (lf 57731273252903)) (node (node (lf 87046200935750735069642768) (lf 3391797) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105015911211163) (lf 109963377180726) (lf 105015911211163) (lf 105015911211163)) (lf 121510330671253) (lf 139104127639757))) (node (node (node (lf 368645) (lf 2040023) (lf 368645) (lf 368645)) (node (lf 128105521225897) (lf 3449251) (lf 128105521225897) (lf 128105521225897)) (node (lf 35738221944865) (lf 16644915320) (lf 35738221944865) (lf 35738221944865)) (lf 999920078253801626)) (node (node (lf 1237015) (lf 70927023841345) (lf 1237015) (lf 1237015)) (node (lf 16040452267) (lf 11274616839) (lf 16040452267) (lf 16040452267)) (lf 8486466154191170060422) (lf 140202699612319)) (node (node (lf 981886983818403986) (lf 3260685) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 31339772715033) (lf 17046839422) (lf 31339772715033) (lf 31339772715033)) (lf 1695823) (lf 62129454243913)) (node (node (lf 2886000675) (lf 3408193) (lf 2886000675) (lf 2886000675)) (node (lf 95509714816837451367415836) (lf 123157785346106) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 14967054551) (lf 69826438291535))) (node (node (node (lf 9961593105864873607174) (lf 17249018073) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102815948431523) (lf 3539327) (lf 102815948431523) (lf 102815948431523)) (lf 141300197728433) (lf 139103322218715)) (node (node (lf 7895918115861830975622) (lf 70926084087873) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106114751783085) (lf 14630838362) (lf 106114751783085) (lf 106114751783085)) (lf 128107132035269) (lf 123710025212113)) (node (node (lf 14832607389) (lf 3408153) (lf 14832607389) (lf 14832607389)) (node (lf 106115288719529) (lf 139648178307096) (lf 106115288719529) (lf 106115288719529)) (lf 16040714443) (lf 128108608430249)) (node (node (lf 11611218085) (lf 3260747) (lf 11611218085) (lf 11611218085)) (node (lf 139100905971885) (lf 138551351017536) (lf 139100905971885) (lf 139100905971885)) (lf 66526426882073) (lf 140203773485231))))) (node (node (node (node (node (lf 548869) (lf 9372026984762097385646) (lf 548869) (lf 548869)) (node (lf 30239321546787) (lf 3342673) (lf 30239321546787) (lf 30239321546787)) (node (lf 9298023808194401632412) (lf 123158724870216) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 66526426865689)) (node (node (lf 1433735) (lf 141303956185305) (lf 1433735) (lf 1433735)) (node (lf 129205167055019) (lf 1187845) (lf 129205167055019) (lf 129205167055019)) (lf 9445602264933327044768) (lf 139103053766861)) (node (node (lf 18143619768329) (lf 141304358969585) (lf 18143619768329) (lf 18143619768329)) (node (lf 106114751766697) (lf 1916935) (lf 106114751766697) (lf 106114751766697)) (lf 7969930299079227113608) (lf 123710025179297)) (node (node (lf 4228128799) (lf 3162395) (lf 4228128799) (lf 4228128799)) (node (lf 106115288703145) (lf 109962437656616) (lf 106115288703145) (lf 106115288703145)) (lf 1712209) (lf 16712016041))) (node (node (node (lf 565253) (lf 132507192107217) (lf 565253) (lf 565253)) (node (lf 100617059360931) (lf 3408225) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823216672815) (lf 119861129461846) (lf 69823216672815) (lf 69823216672815)) (lf 136903762026697)) (node (node (lf 1543675923) (lf 1153060608667254972) (lf 1543675923) (lf 1543675923)) (node (lf 7315365933) (lf 13422862408) (lf 7315365933) (lf 7315365933)) (lf 13758931139) (lf 53332690034775)) (node (node (lf 119307280490633) (lf 9482770506747171700960) (lf 119307280490633) (lf 119307280490633)) (node (lf 101167217803412) (lf 12214255633) (lf 101167217803412) (lf 101167217803412)) (lf 120410416439491) (lf 15906709669)) (node (node (lf 14966841503) (lf 3408169) (lf 14966841503) (lf 14966841503)) (node (lf 1531963) (lf 117659824472116) (lf 1531963) (lf 1531963)) (lf 132506252353737) (lf 1941613))) (node (node (node (lf 79790579942186610048679940) (lf 9445818464107209818288) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 89464347826477860678582280) (lf 3309935) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 140200551833775) (lf 15705309280) (lf 140200551833775) (lf 140200551833775)) (lf 1558297154291458122)) (node (node (lf 99516339626131) (lf 141304358887615) (lf 99516339626131) (lf 99516339626131)) (node (lf 3154468903) (lf 16644087928) (lf 3154468903) (lf 3154468903)) (lf 98531217785703672605851654) (lf 140202833862875)) (node (node (lf 120407194837147) (lf 3449251) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292327) (lf 15435874321) (lf 12819292327) (lf 12819292327)) (lf 14027432139) (lf 13208364209916567142438)) (node (node (lf 123708011454623) (lf 3473719) (lf 123708011454623) (lf 123708011454623)) (node (lf 104466155389082) (lf 126456051843126) (lf 104466155389082) (lf 104466155389082)) (lf 990910679573102740) (lf 139104396091597))) (node (node (node (lf 1286289) (lf 1892567) (lf 1286289) (lf 1286289)) (node (lf 8560118005452542083208) (lf 3219847) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 96718788228421268019740704) (lf 139654083887216) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 53332555817037)) (node (node (lf 47832447000599) (lf 70927023743041) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450033) (lf 12214919222) (lf 1450033) (lf 1450033)) (lf 57729796874311) (lf 1843297)) (node (node (lf 6241394717) (lf 3244303) (lf 6241394717) (lf 6241394717)) (node (lf 66524816023605) (lf 105563317338136) (lf 66524816023605) (lf 66524816023605)) (lf 5302214727) (lf 66528037642313)) (node (node (lf 93469629776035) (lf 3457347) (lf 93469629776035) (lf 93469629776035)) (node (lf 139101174472891) (lf 138550948364346) (lf 139101174472891) (lf 139101174472891)) (lf 999917878962077846) (lf 132507192090831)))) (node (node (node (node (lf 1597573) (lf 62129856946225) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 3408215) (lf 56628540153895) (lf 56628540153895)) (node (lf 35738356244535) (lf 136352864600136) (lf 35738356244535) (lf 35738356244535)) (lf 66526426767385)) (node (node (lf 1695919) (lf 1153058409375531192) (lf 1695919) (lf 1695919)) (node (lf 1053944579064430763) (lf 10201636888) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5033730115) (lf 123709890928797)) (node (node (lf 84628054144109948558278664) (lf 141304358904001) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 7084346957107568115856) (lf 16643981319) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8560262142083443753096) (lf 141302345474265)) (node (node (lf 4228112407) (lf 3178785) (lf 4228112407) (lf 4228112407)) (node (lf 136901614280873) (lf 123156577386536) (lf 136901614280873) (lf 136901614280873)) (lf 53331750395977) (lf 132506789159081))) (node (node (node (lf 1613957) (lf 132507191877809) (lf 1613957) (lf 1613957)) (node (lf 8486285992611741450374) (lf 3514795) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691405471) (lf 131955757547606) (lf 106115691405471) (lf 106115691405471)) (lf 123709622395033)) (node (node (lf 10134659219) (lf 70927023726655) (lf 10134659219) (lf 10134659219)) (node (lf 15906218155) (lf 14362386518) (lf 15906218155) (lf 15906218155)) (lf 14295834821) (lf 53332690001951)) (node (node (lf 7969822190145161576596) (lf 9482770504547611443392) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638441930775) (lf 12885426193) (lf 34638441930775) (lf 34638441930775)) (lf 981897982156300482) (lf 15839592612)) (node (node (lf 53328528793625) (lf 3195179) (lf 53328528793625) (lf 53328528793625)) (node (lf 1414164371881811994) (lf 15704948788) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 8855446076609906933904) (lf 16175177963))) (node (node (node (lf 6198790635083801870468) (lf 991317) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716705222823) (lf 3482023) (lf 101716705222823) (lf 101716705222823)) (node (lf 9371810785588751548574) (lf 139653010145376) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 122610379350219)) (node (node (lf 117108525703317) (lf 17114587327) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449600047) (lf 17046741118) (lf 7449600047) (lf 7449600047)) (lf 127007083520195) (lf 123710025162911)) (node (node (lf 102815008776339) (lf 3383707) (lf 102815008776339) (lf 102815008776339)) (node (lf 35737953558581) (lf 16107044881) (lf 35737953558581) (lf 35737953558581)) (lf 14027432133) (lf 15638257863)) (node (node (lf 123708011454617) (lf 3391803) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738222026781) (lf 138550679928886) (lf 35738222026781) (lf 35738222026781)) (lf 52232641372183) (lf 9298240007368015970476))) (node (node (node (lf 1417373) (lf 2039929) (lf 1417373) (lf 1417373)) (node (lf 32438747504683) (lf 3441021) (lf 32438747504683) (lf 32438747504683)) (lf 106115691389105) (lf 53332555767885)) (node (node (lf 84023517546408279781031942) (lf 70926889590849) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35737416605737) (lf 13422362631) (lf 35737416605737) (lf 35737416605737)) (lf 99135754527523827993837576) (lf 53332287299617)) (node (node (lf 12684861595) (lf 3358995) (lf 12684861595) (lf 12684861595)) (node (lf 66524816023593) (lf 119856968712216) (lf 66524816023593) (lf 66524816023593)) (lf 100949364644900102929465414) (lf 16175145191)) (node (node (lf 95119098552483) (lf 3375433) (lf 95119098552483) (lf 95119098552483)) (node (lf 139100906021037) (lf 117660629778496) (lf 139100906021037) (lf 139100906021037)) (lf 66526426882133) (lf 132507192058031)))) (node (node (node (node (lf 1335443) (lf 62129722499121) (lf 1335443) (lf 1335443)) (node (lf 88858040197222780681601030) (lf 3539287) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 35738356211759) (lf 119860995244116) (lf 35738356211759) (lf 35738356211759)) (lf 119311441764505)) (node (node (lf 270353) (lf 14020102025498287898684) (lf 270353) (lf 270353)) (node (lf 3288703019) (lf 12080685108) (lf 3288703019) (lf 3288703019)) (lf 13624713411) (lf 139103053717661)) (node (node (lf 84628054252200188107194376) (lf 141304224751809) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8855301943827363070096) (lf 17046683655) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 1486230763086635074) (lf 141302345441441)) (node (node (lf 10805829783) (lf 3178789) (lf 10805829783) (lf 10805829783)) (node (lf 136902151184537) (lf 136350717116456) (lf 136902151184537) (lf 136902151184537)) (lf 101553901283135817486237712) (lf 131407546245291))) (node (node (node (lf 319495) (lf 132507057660081) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 3457383) (lf 1384489) (lf 1384489)) (node (lf 140200686117047) (lf 123159932829786) (lf 140200686117047) (lf 140200686117047)) (lf 8265118743802991411352)) (node (node (lf 1220629) (lf 1720445434923302974) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 15033475168) (lf 12684992677) (lf 12684992677)) (lf 47833655337027) (lf 69825364451415)) (node (node (lf 1269787) (lf 3195139) (lf 1269787) (lf 1269787)) (node (lf 1396149973103861782) (lf 14227767313) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 5167996997) (lf 1892455)) (node (node (lf 53330676293661) (lf 3211569) (lf 53330676293661) (lf 53330676293661)) (node (lf 105016045559979) (lf 139650057355316) (lf 105016045559979) (lf 105016045559979)) (lf 121510599237829) (lf 16980484331))) (node (node (node (lf 368657) (lf 696373) (lf 368657) (lf 368657)) (node (lf 97318121808009) (lf 3375481) (lf 97318121808009) (lf 97318121808009)) (node (lf 1581121) (lf 138553901154406) (lf 1581121) (lf 1581121)) (lf 122060556427466)) (node (node (lf 7822122132367603810436) (lf 70927023841401) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040468655) (lf 1187975) (lf 16040468655) (lf 16040468655)) (lf 127007486173379) (lf 140202699612375)) (node (node (lf 837756402579759250) (lf 3178765) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 35737953558569) (lf 16912449553) (lf 35737953558569) (lf 35737953558569)) (lf 15906480325) (lf 1071984270166769830)) (node (node (lf 8265006124671624741008) (lf 3277117) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738221977629) (lf 116560715481146) (lf 35738221977629) (lf 35738221977629)) (lf 12617996333166656798742) (lf 62129856897071))) (node (node (node (lf 253969) (lf 8120901689) (lf 253969) (lf 253969)) (node (lf 96218878664867) (lf 3441023) (lf 96218878664867) (lf 96218878664867)) (lf 141300197744817) (lf 68725987057693)) (node (node (lf 118208171548823) (lf 70926621089889) (lf 118208171548823) (lf 118208171548823)) (node (lf 91880723694654925561987088) (lf 14362001415) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128107132035271) (lf 106390194929471084095471648)) (node (node (lf 14832378013) (lf 3211543) (lf 14832378013) (lf 14832378013)) (node (lf 101717107974313) (lf 131951596797976) (lf 101717107974313) (lf 101717107974313)) (lf 16040730831) (lf 136905372803303)) (node (node (lf 11611185315) (lf 3490121) (lf 11611185315) (lf 11611185315)) (node (lf 139101174472885) (lf 15705047104) (lf 139101174472885) (lf 139101174472885)) (lf 53332287348761) (lf 131407411994831)))) (node (node (node (node (lf 1089541) (lf 111225898279995991730552880) (lf 1089541) (lf 1089541)) (node (lf 100616656707747) (lf 3539291) (lf 100616656707747) (lf 100616656707747)) (node (lf 69823350956063) (lf 131955623329876) (lf 69823350956063) (lf 69823350956063)) (lf 136903762043081)) (node (node (lf 1319057) (lf 139104127525053) (lf 1319057) (lf 1319057)) (node (lf 4094042157) (lf 12483338298) (lf 4094042157) (lf 4094042157)) (lf 11953868503918561476612) (lf 9298167940976811278492)) (node (node (lf 119309428007063) (lf 141303956250849) (lf 119309428007063) (lf 119309428007063)) (node (lf 101716973625493) (lf 11274616849) (lf 101716973625493) (lf 101716973625493)) (lf 129206509478091) (lf 9445746397716005126304)) (node (node (lf 12819095707) (lf 3211559) (lf 12819095707) (lf 12819095707)) (node (lf 9150449853405433594008) (lf 102266661453876) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 132506252353743) (lf 130857723322538))) (node (node (node (lf 1368199) (lf 141303419117745) (lf 1368199) (lf 1368199)) (node (lf 89462576903014139050622984) (lf 3244397) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 105015911309471) (lf 136354072559706) (lf 105015911309471) (lf 105015911309471)) (lf 1794139)) (node (node (lf 83418980840616371454885892) (lf 17249067247) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1433647) (lf 1917061) (lf 1433647) (lf 1433647)) (lf 56630687899719) (lf 69825364418591)) (node (node (lf 10404224882845128286226) (lf 3285391) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12819308727) (lf 14630469649) (lf 12819308727) (lf 12819308727)) (lf 6241787981) (lf 61029808136231)) (node (node (lf 87046201075363972919820304) (lf 3424565) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 104466222637226) (lf 116560447045686) (lf 104466222637226) (lf 104466222637226)) (lf 120960776315076) (lf 139104127639725))) (node (node (node (lf 630789) (lf 2039991) (lf 630789) (lf 630789)) (node (lf 128104984289417) (lf 3473785) (lf 128104984289417) (lf 128104984289417)) (node (lf 70922862469153) (lf 16913350780) (lf 70922862469153) (lf 70922862469153)) (lf 120960977551514)) (node (node (lf 30238247673875) (lf 70927023808625) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226791) (lf 11275395112) (lf 12819226791) (lf 12819226791)) (lf 8486466157489772093574) (lf 8265145767599913156766)) (node (node (lf 1286173) (lf 3293453) (lf 1286173) (lf 1286173)) (node (lf 66524279136297) (lf 92369177608216) (lf 66524279136297) (lf 66524279136297)) (lf 5436465227) (lf 62129454243881)) (node (node (lf 1306066984232058915) (lf 3440961) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 95509714830349899516968988) (lf 126456320278586) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 122610110881943) (lf 69826438291503))) (node (node (node (lf 1302673) (lf 17249018041) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 57349) (lf 129204227498147) (lf 129204227498147)) (lf 7121298999747529801888) (lf 123709890977949)) (node (node (lf 7896026205551489900678) (lf 141304359002361) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 132503030849709) (lf 15033171975) (lf 132503030849709) (lf 132503030849709)) (lf 128107668906181) (lf 141302345490653)) (node (node (lf 8117414157133615939732) (lf 3424537) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115288719513) (lf 98967321215016) (lf 106115288719513) (lf 106115288719513)) (lf 14966972615) (lf 16712081641)) (node (node (lf 12148088997) (lf 3342667) (lf 12148088997) (lf 12148088997)) (node (lf 139100905971869) (lf 139650862661696) (lf 139100905971869) (lf 139100905971869)) (lf 53332287332425) (lf 9372026984762366017742))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9372022478413690945710) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56627600613411) (lf 3391829) (lf 56627600613411) (lf 56627600613411)) (node (lf 9298010295745849426076) (lf 126457259802696) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 66526963769417)) (node (node (lf 1695879) (lf 141303956185273) (lf 1695879) (lf 1695879)) (node (lf 129205167022243) (lf 1089553) (lf 129205167022243) (lf 129205167022243)) (lf 9445602263833815416992) (lf 139103053766813)) (node (node (lf 31338296188951) (lf 141304358969569) (lf 31338296188951) (lf 31338296188951)) (node (lf 132503030833321) (lf 1917063) (lf 132503030833321) (lf 132503030833321)) (lf 8560226109437932765320) (lf 141302345490641)) (node (node (lf 6375612447) (lf 3195163) (lf 6375612447) (lf 6375612447)) (node (lf 106115288703129) (lf 116559507521576) (lf 106115288703129) (lf 106115288703129)) (lf 53331750412361) (lf 15638012073))) (node (node (node (lf 1122437) (lf 141303419363561) (lf 1122437) (lf 1122437)) (node (lf 127005338427555) (lf 3440993) (lf 127005338427555) (lf 127005338427555)) (node (lf 69823216672799) (lf 123159664394326) (lf 69823216672799) (lf 69823216672799)) (lf 119311307448473)) (node (node (lf 1812111379) (lf 139104060407996) (lf 1812111379) (lf 1812111379)) (node (lf 11879686315) (lf 14227767301) (lf 11879686315) (lf 11879686315)) (lf 14295802051) (lf 69825498701915)) (node (node (lf 119309428007061) (lf 9482770506747171700928) (lf 119309428007061) (lf 119309428007061)) (node (lf 103366241058964) (lf 12215001142) (lf 103366241058964) (lf 103366241058964)) (lf 129206509461699) (lf 15637979301)) (node (node (lf 8191210140627843104918) (lf 3424553) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 34638710399003) (lf 119858847760436) (lf 34638710399003) (lf 34638710399003)) (lf 8265082710607389065360) (lf 68727060930637))) (node (node (node (lf 79791760533807327459983364) (lf 9445818464106941382832) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 89464347826477860678565896) (lf 3375473) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 140200551833759) (lf 131956428636256) (lf 140200551833759) (lf 140200551833759)) (lf 12765570287955624935450)) (node (node (lf 117108525670547) (lf 141304358756543) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243499) (lf 16912449541) (lf 4228243499) (lf 4228243499)) (lf 98531217821735768159698950) (lf 123710025195679)) (node (node (lf 102814874558611) (lf 3482023) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819292311) (lf 15436226662) (lf 12819292311) (lf 12819292311)) (lf 13758980293) (lf 1612349146650951718)) (node (node (lf 106113677893785) (lf 3506487) (lf 106113677893785) (lf 106113677893785)) (node (lf 1548349) (lf 15704965174) (lf 1548349) (lf 1548349)) (lf 1761367) (lf 139104396091565))) (node (node (node (lf 1417361) (lf 1892535) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034123400) (lf 3375485) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 96718788228420168508112928) (lf 138555109113976) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 68725987057755)) (node (node (lf 47832446984211) (lf 70927023611969) (lf 47832446984211) (lf 47832446984211)) (node (lf 35737416622121) (lf 12483354682) (lf 35737416622121) (lf 35737416622121)) (lf 99135754527527676485877828) (lf 53332690051105)) (node (node (lf 4093878293) (lf 3260687) (lf 4093878293) (lf 4093878293)) (node (lf 66524279119913) (lf 109961363914776) (lf 66524279119913) (lf 66524279119913)) (lf 7449731147) (lf 66528037642281)) (node (node (lf 1351717) (lf 3178821) (lf 1351717) (lf 1351717)) (node (lf 103916399665325) (lf 139650460008506) (lf 103916399665325) (lf 103916399665325)) (lf 1777753) (lf 132507192090799)))) (node (node (node (node (lf 1204359) (lf 62129856913489) (lf 1204359) (lf 1204359)) (node (lf 56628003266595) (lf 3424599) (lf 56628003266595) (lf 56628003266595)) (node (lf 35738356244527) (lf 138551887888456) (lf 35738356244527) (lf 35738356244527)) (lf 123709622509781)) (node (node (lf 927837191354318982) (lf 2072701) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1053944578930204834) (lf 11274616837) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5033746499) (lf 139103322218701)) (node (node (lf 84628054252200188107210772) (lf 141304358772929) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8855234388183685070992) (lf 16644104312) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1663051) (lf 123709890896033)) (node (node (lf 6375596055) (lf 3211553) (lf 6375596055) (lf 6375596055)) (node (lf 136901614280857) (lf 126455112319016) (lf 136901614280857) (lf 136901614280857)) (lf 62128917192781) (lf 136904835670185))) (node (node (node (lf 1105927) (lf 141303419347177) (lf 1105927) (lf 1105927)) (node (lf 8486322021408760414342) (lf 3539297) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200686117051) (lf 136353804124246) (lf 140200686117051) (lf 140200686117051)) (lf 136904298930329)) (node (node (lf 10403094675) (lf 69826438225983) (lf 10403094675) (lf 10403094675)) (node (lf 11879686309) (lf 14630469637) (lf 11879686309) (lf 11879686309)) (lf 14295867589) (lf 69825498701903)) (node (node (lf 7969822186296669536392) (lf 9482761497348356702400) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339772698647) (lf 12886089792) (lf 31339772698647) (lf 31339772698647)) (lf 1053955576194228418) (lf 15570862244)) (node (node (lf 53330676293663) (lf 3260715) (lf 53330676293663) (lf 53330676293663)) (node (lf 11584834534455803985946) (lf 131953475846196) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 8855446076609772716176) (lf 139104396091627))) (node (node (node (lf 7379382255801213173892) (lf 991285) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104984289447) (lf 3506545) (lf 128104984289447) (lf 128104984289447)) (node (lf 9371810785588751483038) (lf 15705358438) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 122610379350171)) (node (node (lf 117110136316053) (lf 140203773386943) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702699) (lf 139271) (lf 11879702699) (lf 11879702699)) (lf 118211393167559) (lf 140202833862863)) (node (node (lf 120407194820755) (lf 3178761) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339772813353) (lf 16107315312) (lf 31339772813353) (lf 31339772813353)) (lf 14832771277) (lf 15638257831)) (node (node (lf 7084274890716363292816) (lf 3440955) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723839311931) (lf 139650191573046) (lf 68723839311931) (lf 68723839311931)) (lf 1540282755513507910) (lf 1957999))) (node (node (node (lf 1679517) (lf 8658034777) (lf 1679517) (lf 1679517)) (node (lf 32438613270563) (lf 3359103) (lf 32438613270563) (lf 32438613270563)) (lf 106115691389089) (lf 68725987057749)) (node (node (lf 87421443301523) (lf 70926889525345) (lf 87421443301523) (lf 87421443301523)) (node (lf 62125695672361) (lf 13422878792) (lf 62125695672361) (lf 62125695672361)) (lf 99135754527527676485877768) (lf 106390194929471084095537232)) (node (node (lf 14832345243) (lf 3391763) (lf 14832345243) (lf 14832345243)) (node (lf 66524816023577) (lf 123155503644696) (lf 66524816023577) (lf 66524816023577)) (lf 14027448523) (lf 16712016103)) (node (node (lf 99517145063587) (lf 3408201) (lf 99517145063587) (lf 99517145063587)) (node (lf 139100906021021) (lf 119859653066816) (lf 139100906021021) (lf 139100906021021)) (lf 48934106603545) (lf 140203907735759)))) (node (node (node (node (lf 1597587) (lf 111225898279995991999184976) (lf 1597587) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 3391835) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356211743) (lf 123159530176596) (lf 35738356211743) (lf 35738356211743)) (lf 123709622509769)) (node (node (lf 401425) (lf 141304224653533) (lf 401425) (lf 401425)) (node (lf 3020251173) (lf 12214255621) (lf 3020251173) (lf 3020251173)) (lf 13624729795) (lf 9298167940976811344076)) (node (node (lf 88520954929301) (lf 141304224686305) (lf 88520954929301) (lf 88520954929301)) (node (lf 1482805) (lf 17046757502) (lf 1482805) (lf 1482805)) (lf 1486237360156401730) (lf 9445746397716005191888)) (node (node (lf 12819112095) (lf 3195173) (lf 12819112095) (lf 12819112095)) (node (lf 136901614182553) (lf 138549740404776) (lf 136901614182553) (lf 136901614182553)) (lf 101553901350691461298487312) (lf 130307900137643))) (node (node (node (lf 581639) (lf 141303419314385) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 3506535) (lf 26940786663433) (lf 26940786663433)) (node (lf 140200686117039) (lf 126458467762266) (lf 140200686117039) (lf 140200686117039)) (lf 9150593986187843240088)) (node (node (lf 29138736029715) (lf 14093889002892771967038) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218149) (lf 15435874309) (lf 15906218149) (lf 15906218149)) (lf 56629748359235) (lf 52232909938719)) (node (node (lf 50031738724379) (lf 3219847) (lf 50031738724379) (lf 50031738724379)) (node (lf 1396146674501730326) (lf 14228267092) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 6241755211) (lf 61029942616135)) (node (node (lf 53330676293657) (lf 3309873) (lf 53330676293657) (lf 53330676293657)) (node (lf 105016045559963) (lf 102266795671606) (lf 105016045559963) (lf 105016045559963)) (lf 121510599237781) (lf 15906726093))) (node (node (node (lf 630801) (lf 2089209) (lf 630801) (lf 630801)) (node (lf 101716168319113) (lf 3408249) (lf 101716168319113) (lf 101716168319113)) (node (lf 35738356228129) (lf 139653412798566) (lf 35738356228129) (lf 35738356228129)) (lf 999920078253801626)) (node (node (lf 7822230218758660702340) (lf 70927023841393) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11745452199) (lf 10200743943) (lf 11745452199) (lf 11745452199)) (lf 7896134315035445444742) (lf 122610245099679)) (node (node (lf 981871590655615122) (lf 3195149) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35737953558553) (lf 16912621692) (lf 35737953558553) (lf 35737953558553)) (lf 15906611405) (lf 1908841)) (node (node (lf 1335331) (lf 3350935) (lf 1335331) (lf 1335331)) (node (lf 68723839311925) (lf 117660227125306) (lf 68723839311925) (lf 68723839311925)) (lf 1540282755446259734) (lf 69826572574799))) (node (node (node (lf 385041) (lf 13872528070709319761976) (lf 385041) (lf 385041)) (node (lf 102816082665643) (lf 3473791) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744801) (lf 123709890978005)) (node (node (lf 118209782161559) (lf 70926621089857) (lf 118209782161559) (lf 118209782161559)) (node (lf 91882494649641645491191824) (lf 14362402902) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 128107668906183) (lf 106390194929471083827036192)) (node (node (lf 12684861589) (lf 3277079) (lf 12684861589) (lf 12684861589)) (node (lf 101717107974297) (lf 136349643374616) (lf 101717107974297) (lf 101717107974297)) (lf 13893198023) (lf 132506789404873)) (node (node (lf 12148056227) (lf 3539273) (lf 12148056227) (lf 12148056227)) (node (lf 139101174472877) (lf 131954281152576) (lf 139101174472877) (lf 139101174472877)) (lf 66526426882121) (lf 131407411994799)))) (node (node (node (node (lf 73733) (lf 111225898279994892218925104) (lf 73733) (lf 73733)) (node (lf 127004935774371) (lf 3318163) (lf 127004935774371) (lf 127004935774371)) (node (lf 69823216705591) (lf 136353669906516) (lf 69823216705591) (lf 69823216705591)) (lf 123709622493385)) (node (node (lf 1450129) (lf 140754468831452) (lf 1450129) (lf 1450129)) (node (lf 7315267629) (lf 12885426181) (lf 7315267629) (lf 7315267629)) (lf 117111478853827) (lf 9298154428528259072156)) (node (node (lf 88520954912905) (lf 141303956250817) (lf 88520954912905) (lf 88520954912905)) (node (lf 103915996881045) (lf 11275477032) (lf 103915996881045) (lf 103915996881045)) (lf 120410282221763) (lf 9445746397715736690848)) (node (node (lf 14966579355) (lf 3227943) (lf 14966579355) (lf 14966579355)) (node (lf 9150418326558640242840) (lf 105565196386356) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 123709085556937) (lf 1071986469458493610))) (node (node (node (lf 1630343) (lf 9445818464107210014928) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678582308) (lf 3309933) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 140200551866551) (lf 138553095848026) (lf 140200551866551) (lf 140200551866551)) (lf 52233044189259)) (node (node (lf 86321931657363) (lf 17249067231) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719399) (lf 16107044869) (lf 3288719399) (lf 3288719399)) (lf 47834057990211) (lf 105784551419033653416149022)) (node (node (lf 10404368998033204142098) (lf 3326211) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 101717107859607) (lf 14630920282) (lf 101717107859607) (lf 101717107859607)) (lf 7315529805) (lf 1612349146718330950)) (node (node (lf 123705863954589) (lf 3359031) (lf 123705863954589) (lf 123705863954589)) (node (lf 104466222637210) (lf 117659958689846) (lf 104466222637210) (lf 104466222637210)) (lf 120960776315028) (lf 16980517101))) (node (node (node (lf 368669) (lf 2089191) (lf 368669) (lf 368669)) (node (lf 6789194545579406164104) (lf 3506553) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 96718788228421268288241712) (lf 17047568510) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 122060489179290)) (node (node (lf 47830433718291) (lf 70927023808609) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452263) (lf 12080021511) (lf 16040452263) (lf 16040452263)) (lf 8486466157489704943750) (lf 9371954918371161129118)) (node (node (lf 2214830107) (lf 3326221) (lf 2214830107) (lf 2214830107)) (node (lf 66524279136281) (lf 98966247473176) (lf 66524279136281) (lf 66524279136281)) (lf 5436465223) (lf 66527500755017)) (node (node (lf 11208532131) (lf 3473729) (lf 11208532131) (lf 11208532131)) (node (lf 106115557187765) (lf 15704997946) (lf 106115557187765) (lf 106115557187765)) (lf 14564384919) (lf 13503584177088541343790))) (node (node (node (lf 1433745) (lf 16712016089) (lf 1433745) (lf 1433745)) (node (lf 129205167038635) (lf 1105925) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595545776) (lf 121510733455565)) (node (node (lf 7896026205551422750854) (lf 141304359002353) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106114751783081) (lf 15033491552) (lf 106114751783081) (lf 106114751783081)) (lf 128106595131529) (lf 123710025212065)) (node (node (lf 1302559) (lf 3473689) (lf 1302559) (lf 1302559)) (node (lf 136902151184567) (lf 100066832859176) (lf 136902151184567) (lf 136902151184567)) (lf 16040714439) (lf 16175145161)) (node (node (lf 12148121765) (lf 3359055) (lf 12148121765) (lf 12148121765)) (node (lf 7084401006900703232156) (lf 116561655005256) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 66526963769429) (lf 9372026984762366017710))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2aac0028109020e0624198805b08b5281e5358a0680b72aac0808025003e016c0db8ab310ca218455b8acb11c221dc52a8a5d129a251c53789f311661cf42768cfb1545345625385bc9a2706dc688cab319f7185c426884b154e2b1c674c4ad0d1616f251dc38503fa09824ffc8dd0fa221dc45989d394aa26365388a6e80b72a7c547820300b2000402d813d130e24dc4b181bd150629f4674877300f6084c55b405b953e2a3c10189ff00b606f21eec1fd064106f65428a7f003a2134427805d154e2a4c642804e80bb213c54981fd070a099202dca8f00b601645418a7d19d21dcc55b821300f62584499898d1366274c51d81bd05ea017402d8059109e212c1ee87870f020eac5518abf0f56274447a8591103e252c5284ce98ee62adc3c38aa3097633a43c089ed157e25343e98ca693ff016c541800314fa0b144ff8cfa9a1f1cfc6738a549a1b296452d8a4893ff213c5498a8f13fe234c43b8a5d128e27cc6748aa30f0e342e4268c85154d33d6256872e93ff2a7c42789ff152533b652e887693ff27fc55d4ceb89761cfa4ffc84b158e1ed467649fb93e622965268a5c800b001445280e5152e0ea454b87611a1127a6541800314fa01ec10c8965127b294c4cf48a5800a2aac11c845b90b62b0a11cc76119e5001667a80e5152e0ea467a80e5152e08d4084810703522a14011801f000a091c4d4894714ba213c43b8a9311a621344258aa7158e340c54f837307ea12041908487086207fc45087bf061d001667a80e5152e042408381a9031204d406d8a8514fe01645418003000229f415f8239153604f44c28987126624dc6758963133a21dc03d821914aa156c4a68a0b000a341c0db8aaf15762acc22d83c5050a023c36381a688b72a1453f843d0876023a11cc2bf19ea039454b82390212041c0c480591506000c0008a7d08b601ec4b0896312ca24cc49b893b131a33ac4c3899f10ee04fc10c8a55129a272c5058a6f13d2016454181bd0d4a173c39e88b10adb218c5654517909e2a4a22dca971a16116c54f8005129a218c52a8acb109e21dc46e88d511be2a4c469884d157e2b1c5598aa708bb0fd43df868b1149116e22c845b08ba21dc52a894d13960eaa002c2bf0312017402d80591506001400089ff1416341c09f8985131624cc49e898d136627ec0de82f70fa6145c2b64d0b952e34264338ab69a0b240c44f4cf5955633d467ec869152d27a622c845b07552696256850c928725244fa42718f6a228211cc203058a08e44f4820d152e09c43b083a990ba2b0a138ca97031209c41d48109020e036c02c8a830046008400f8a7d048e268c4d289a9129a250c4a38a0b146226ec52e8319152621745618877109a212c5538ac719fa33fc03d8961126626346818a9f037a0dcc46f8349086a2b2a681c8d3036e23dc5598abf0d1634063df889e99ff130c2e7856b0e7d33f60c4805b0006000453e8cfc93d30b1402d800314fa27a46804cf7941e296c53a49e9956e03944328aaa935f294c4f4423983120b1413883a90212041c02d80591506000c0008a7d047226bc09f8cf7152e33fc5558d031a0a25345058d0719f701ec67d89629a0f1acc26185ce9a0b0b940d48023004226e452a831915262174561887711a611744258a9f158e0dcc6774d03858a016c0018a7d1a03086467d899c99ff0b1402d8003000229f42e38cfd81da25d467dc937135a09ca67cc6610c8933de0728cf5841a2aac679c865156d33c63f4884699d3009400f8ce899df0fd424349af858a016c001898b127a26bc1394ced87ea2282675c9b3131a016c02c8a8308ba06f447a82f699d313b42af84f084e3016c02c8003000204f4138898b148626ba673ca71146133962a9807299c712bc2dc832707e633861f8807299ab152466a4cdf8e5e1cb42aa87c300e53376397872d0aaa12c266dc8d5116533662a582ad00e5335e11f8a3114e2268a66ac54b113d334e2218441011d334607480e71931333e4e28ccd949a28d2665c17b077d33261df8cc7834a1962662c1530cb1330e21683be9983039419a4cbf841a0cca65ec8bd114132ee398872b0f0a080265cc68500e532de1f78ca4996b1e743d182b90a9601ca659c9631963018c4abc93712ad24c64988006995f14ac3d04cad800e018c4988a6312a932ae52a8ca994e226fa653ca310e7d32963de87bb00e5328e2948ca18db2195264fc3df077d327620f88b28993132464dc525093132661088213192f001c03d893514ca258a64ac96300f5324e5388a54992312543cd4c8f909a305a646c1ef0649322e06785c08d5332345fb8bb90d5231bc1ae835f06962e0c5b2884d19162faa646cc8d179231441ac88770eae1d7c426872b181612b463d4c8d8d520d2c1ac836d06de0d945cd8b7f16c221345de8c8b83fa322606783248d5321dc3ab87590eca21343958c19095a301a2b6c4c30d52162c2b64c878eae1d643af876118162e4c642c4ad190707f43974c8197561d645d74c7398e631c263cc365177131ce6398c7903fa31fe5dc8c7d86da2dfa63dcc190eb2307263ccc7306ba0d640fe8b8298ef179c63685bd095a31d663a8c270c0e300263ac5f30bee3012639c34b064231c66378bb906ca2e6a637c35306b22e7a636cc6d18de304c2f98c1698df17fc2f68c2698db307c61785e91891) (q (ReplayFast.packedGroup 6 0x24dc54f805d10b62b0c26782391595133e205841f1536213c64f8a928473212c11c445d91be1abc37b845b8ac622c2085ca6b1375017600181890202008400f8d5502160cbc699811512f226044a6894914de297c02e897484732b1c426884f154e2a4c1fa8d1280bb216c56184cf1566080c5428a7f003a116c027805d11aa23745638abf109a213c553845d1525017643b87570472017454744cf91be359222dc45b11be344222dcd651a21042e001845b1aaa036c085885b15861814305860d154e2acc55189750bce216c561886f099d35863e38072899f2a1453f801d10ca2adc6a788b511661a8c3e787d10bca2afc55d84cf0996169438b871f0d121a3433b81c50a5a01cc04782790f45357e65489a29aab000c0c48021003e234c6b1832f1aaa04544bc894d14de357c5598d611acb0164541800114fa22d445986af0d4e0b2c69f4d5f923624846af4d638006355422d4d619596240c4848d5f958e35764258ac29ab704546acca5f1aaf28b44c0445b92760d7c22d493b8042007c08a893b12f1355642d8ac30c162acc48d8d369aa71f444594d518eae1d846428a8e9a9f29d44a289c30665353625485bc9a9726fc53889d8926f2aac69989369a93251452c4d459a662aaa4c2ca631309350e52c8a5b13b934ce22d85e70c0a182c3068aa715662a8c6748d3699a712b42de4937952e0d5c0018021003e04544bc894d137e350c20589370665261e0d28450926f102c4be894513ba25e44a68a6f031234cc5638d4508162a1453f80591506000453e846108ca0f3c15f8a9b027a261c49b896300f6156c6698acb0ad722d42b588b29a8f23e468b8ab29a8725e44a689bf1a8621845658d0b88320cca452c8d311fa23fc5618abf10ee22943ab8765109e2a3c5518d0b1525350e0c483311a662b1c6a18d4591da116a6a1c97d128a277409a8461078e0f3c6a0c3bf153534ce4c0894914be25f44a289dd12f225345378d3310c22b2c408845a9a7f01ec09f896314ca261a408c8e108ca22cc43b82e50f9e1d5c4088abf0f7e2102699c8d308ca0afc6998acb11fa347c28b8ac29a67234c02c8a83000229f445a88b30ad601ec4b18937130e04fc3538ab31226245c5618abf102221da68fc8d311fa23fc5618abf10ee0bcc3ab8765151e342c551400381b6042400180e51a3e34ca69dc3e5077d34ce54f8a9703522a1453f8d3b156634cc2058435086210cc565808f07521aac5428a7f003a237c45a8a75128a283c426884f1096173c5538a93158e12cc1fa837306460c8406480d103fe07dc00d8073094e146424c4d33952e0ea454f8a971a6e2a144278a9307ea0dcc699847d06420d2448c82d1055e09241874d3b953e2a5c1d48d3b1a6d34f64e988b49a77246c426884f154e2a4c3458d3987ea228a69bc84b158d34d64a68a6f116934ce1fa8373090134c618584849a3f06dc559800301ca2a5c09a8d1f0752102c427884b1a2e2a4c5638acb08262a6c697c3eb077d34b62578d2b8b8634a618f87309a4f33343a14d1f8006039454b8109020e04d41d481b71566218c565884d109e212c4708aa715262b1c34588671a3e2adc537894d14aa21dc6438d01922e3402692c4af00e52296011801f05e61d9c11e88a510ed34864a389a89a2f2a1400e884d109e212c5538a93158e1a2c48080059146227c1fd83fd000903b636985290cbd000e555845b0006102c5558135109a213c4258aa715262b1c0768a9f07ea344c5658c9f1536107c67e4d13950a00744818d0391462284349869514d31f2c03940ed955603b44bac861159503b60c48059000229f42098419027a03b44c38a6512e928ee349889e937329ac53440039556000c22d41bd885e327a001caab0006042408381bd19f9267e46f899d8d4e22d20dec023003e06f45478865156e1d8412189a3127725344df8332914b22944d441bd826a21944308ab7159606a419989bf138625344a28a5514ea06f43ab87590ebe2afc5518d13153e0c2c68b8ab311be22d4426884b0d461a9c5538ac7155e1a0432c473b91c22b2a10ac30b090d06f64278877152621344258aa7158e07f46818a9f07ea016e1c28320800b1f2403940038312036c002805b01ca06f454b8a8f04060164001800114fa0b2410a899d126e261c09e840b10c60d24565837b08262a7a0dec05b01ca2a5c1d480db0312041c084800500b603940de8757152e2a3c10181a910ce218c55b8acb0e721cec3ac875f157e2a8c4cf8a9f06f60c2c1a48a3b08522a4c54d893b078e0f442438919158d267e0db88e1156622cc2d28a75128a283c426884b0b9e2a9c56386a30c3e1a2c48b8716837b2a5c0de83a89277016454180230042000c0008a7d063226e44a689cb14160eac1628215133a267c49b893b130e259409f8d0700f506f669081bc9a470fac5634d21952e2a3c101840b109e2a4c1ba8348837b2a5c0de8a8e9a3f06dc4708ab3116a1a8c35a8aaf1a1319dc32c41bd9a122a1400e884f15260dd40fe832510c60c84565817713fe2afc3c08cde80b7016c5558005037a116a68ec3930616099a0deca8f10ca06f455b4d1b8f7e21220dec757040604043af8aa31a2606f454f4d1987ee01ca68bca8514fe007430b85a51246211c38f872110921b2436687c10f86023c03982e102f6120a02dcaab19fa) (ReplayFast.packedGroup 6 0x216c5a94dcd91ca10646a785169b9729d46e4ca5b1385371e53a8dc594b628ca6e1c84d166d37063da879a9b7f1ebc5a54dbd87ea120a6ddc09f013a0d2c1ac8cef165d36c659b808100fa36c459b88571b3d36e65098db7945a271a6dac127023a02ca6cecd9d169536ce04e809b06960dbc0988b1a886b027c04e834b06be10d244ec89d0905158e2b18a589b631b84371867b1b5f21445ab4dad841a36ae17982449b53215459b4da7813a026c03e8ad501f603fc1bb81329b4b001452a4da381ca17426d0c84f16a5367e4268b529b3b028404f87e30f5e21126cdc2f31031366642e8b268ac3239c2b04d978d021952499c09f01360d2c1af89329b2701a40328d929b2b19ec4514d938b6e1a626c8c52f0cbd2676209899c9b1f23fc45049e191fe227a4a5c94b13c1363635588b09b17164440b4d8991f6164440f4d87813e026c111825e9b0b1f3c3a04d8381ca360620683349aff08343a14d7d822626fe4df8a7112f102e60d880b9021d24d653289349af706d4659ccb300f535e6150829b08cd35de07283369aeb35542734ca794e2329a6b9c1af082e11926b8c38d04d135be04f809d06ca0d4c21a8b2e9adb06dc37b4d6b87921182678c0a1013e23fc678495592aa018a499c26704462c9a498c933126110d659384350909100e2838b328803100c0368400947724646b48d190f8a28ea6b4c8a311421a5469b4d518b46354268cc3f91a3135862a8854d0e5535066a08d5d8d1e1f2444f4d4194d2227c45086911a31348e66a852c9a3f154c2584619813a028459d8b430c321c7a67ec3f70f921f2c67e4d17969e238c5ad47c787ee1f1c3e28cfd953e01cc65cc3f911450fde44f88a107ee2a7a55fcc330c26308a54fc68719712a5e2bd856f108d2a3e1fa832294cf1b2438b49f382ea155c6b049e9861611fa4e5c84913530b5441f4981856e01ca4a6ca4d13e5252625685c4928f107c02c4945856a01ca40dc94d1416173a39dc98d14cd1ce64a68a310e851cde39588970b7915b63d2881a8ac31aac28bc41911690ea63558059074f33dc2e7423994b6283a002ca711415000611c8ac3074e08e4561851700020ea411c873901ca038c0028a9f152e2b0c542801d06e621344258aa7158e0fd4191832101a207fc03987c90d26229a002cac30a2e2a5c4338ab710c62b2c561884d10962a9c563856d000a1cec5478a5506ea07f44a6832113960f1c1f58a9b08260eb222ec1fd0f021cb2002ca85003a1174559868b000a245c2b08767157d11764708021003e06dc355811512f225f44bf8981129a25144a38949141629bc51389a914be173c02c88b108ba21dc20d8d230e6e27a267dc7c707f62282679c4bd0e7d1ce611c8ac3109e2aac39c8cfc914b07f43c087ad0e591cee43b8d410e7515861b780230042007c469887714ba297c4a3894913522604123811505e606dc55f89171565116e2b0845a8e732a4c11c8ac307522a1400e88a50e722a7c426884b154e2b1c1fa8d02842b0e1410a473995562a144308acb109a212c5538ac70e7206a40db8ab319f6183c345871b0e4216f444f86c9095e1efc2d4473991c20d7c010801f022a1ce44c1887712962982452c23915860d7c5498aab0752234c4528a9f19e62b1c481891915962afc4328ab70fa21d6443b89ff14aa0cc44a68a310e8133ce11c8d5c92770f7c19048a584722b0c1af8aab0752357456388a5036e2acc68b891719f62b2c55f8aa308321d944ff8cf2914b234c11c8ac306be0ea4010801f022a25f44c089451292277452f88770e722b2c4528d1f0662119239cc01f004204544bc894d14de106449d88b30e7233ca6b3ca21128301ec4a0896a92eb22e423288130ded08e64ba82389acb0f441d64d638b221bda6aaca3114e227b26a3c7db1161351635188b487530ea46a24d3f8f8201ca4d5ca610486269e4a589aa90231eb4421423990b62aaa02ec7d10e8d000e52d89a68003000c0c480db00ba039454b83a91a7e2b0c0008239074f0dc41b4836f151e2a4c54f834b102108e62058021003e04544bf8947135208e454f8d47151e145c011801f06e60d244338203156e1d841214239803e008408a89811292297c1d38a9304722a3c4338863156e2b2c3b088e110ed348e011801f04861d5c3b5876715462afc425884d158e2a9c3df8a83895a1caa11cc37510c62b2c20983dd1536212c691400180022a7c54182389aa31f04424423980022a7c11c8021003e04544c0894914be351c547851710ce218c55b8acb0ec221dc4ff88d5157e2b1c1fa87bf1141351e28b837b102134de3e28d60847308e4541c34b06e20da45478a9310230f741fa8d368adb1d7c6a88aa28473234c010801f022a25e44a68a6f0472212c5658ac7116a246c54140018042007c1b7811512f225f44c0894d128a252453789dd14be0004408856c9a83351c43b400191a600042b64d3f80ba25d6072885d152d0e9e205813506c625d41e383a71a8134ce25e87d10e7d344e25e874295071aac5594a7d897a173a000c00108c9016635588b480030164541800114fa22d445986bb0d6a0b0c69f43a981ca2a5c2fd83a880bb2aac434805c9023204469b4d11916226ee4c68a2292eb008c010801f022a0c64085897a926f0b740474563928a289a267c4b30e7d01765558135152e))) (q (q (ReplayFast.packedGroup 6 0x28404e807f00ca02040348735100a36f434c8e2f92021c7a6dec0810e1a01fc39a880510022d3c21a8b3f0cc21a2c5a18dbd1c5e2ccc4308b3b0d4a12f471acde51c67379c2e74e3183fa3812717c067151212b439587310f0e38bc10085c1063e32f2717c08100d200640f0852d0f4136f62f98dbc8e1b1f3c21a8b3f1b62028404e806500d219843df8b4b0fc61f845ad8b471c2e2d4c7158b430d321c343038b331c5b1dfc5414e2b922e1c7a70bc7bf0142027c488896b8efa2122386c6a715a2027c04d809111be22c453a8a7314de296c5358a711466296450b8a230dde1bcc386887706961d0439f86450c92080c2af848f0a66060428a89fd13ae25ac03d820b163e1e04133470d8eae1d7c3958619895a2cca21acdb1086a1b943868e170c32115c5a94e2983fa1dcc3974e23882622ca70bce1716a601a403284350c421a7c3178b1b166e1c342f38b3f10aa2c8c6778b2f1c46389e42b8b5a9c4b1ed45a54e238d6a388670d8d989c3f1f4425e8e1d874e22c270dc0e506ae368c20c8e199b720cd2677c09f013a0e246774e1788ae10d26e0c7730e5536ee19a8cd1066535be1a58d6f1b762c8a4b2c96500f536fe25e85d29b271db439545df81b604a222bc84b109a2d5c3458b36886b179c59f809d013601940348b430d321a746c985df086a04a430a86270c520d2c59d8b3316a61a9422b8b5b19e2324c43b884f11f236765918387165d324e52a8a711416173c25e84e590be2d1a22bc62916a6185459d86a50c4e2ccc08085e70cc2115c46f84e5169e1d942b18de489cb237c33085e70d4a139402c818d11620b343e78ad10122377c3ab887714ae29545358a71142e282c32286490b9e1594054807b12ce324c521891912ee2cbc28b80ea89cb29d45378a5b14e2283c52c8a230b9e21dc27286ee9927237c2f380a1013e324c3ab887714b2296c53a88b10f9e36fa649c0a1013e346a3baca6f192621da21acb430bce198458d843516a618943098b3316761a9442b8d9d0eea24442f380a1013e2d1c25e85cf142628b453c8dc11b7f36fc4224dc192222d6c050809f013a01fc04087cf100e22c445d87af11ce102c4248b2f111612123bac7750fc22d2a6cec6a5169e345c2c886ef144e296c5078da31b31258e25e889d8b9e284422dca4d146a1cfa21acb4308b62d6c21a88f911ea2cbc5a7884f16460fd4407c7bf1b1d10d622d8b5b163616d45a185e7013e02743308963169e367444e861116761a94407884f14b62c8c51386f3036e2cbc481843507ea21dc2438767070a2c7a6cec5e71b39258e22d896316b536766ce8dbd90c22cea6ceca5514e2282c3528da310c62c9a4b1c8ff0142027c44e877f1a35227643688610c71116e58d85b51686179c33086a711be116c3088b33113a296c52c884f164636745158a2d14f2258a6cec09f013a37943798b4f036e2cbc48c83f5090e08541a58b1f13f31dac43b496391be1a9c4278b230cc222c445a87cf0816258c5128a6b142e19142878dc11695258e04f809d1bca1bcc5a781b7165e24646de489d91be028404f809d0cc2289c53a8de50de622c445a8b4f036e1f3c2058b2f1232227222dcb4311be1a9c4368b1b0bce2cec31c880f14b6289c53a845a901f028404d8a0f14b2173c25985070eae21dc1b88787163d116e46f80590d4e22c41668ad101221bcc37781ad08b601ec4b18a6513f2203c52b8a5514d629c450b8a0b0c8a173c299848f0a29203e46f86f3036e2cbc3778059081622c404f809d109e385c5918b2707ea0d7c24188771232203c5a745df8bce01f456a866101b636745ad86a708ae2c6c2ef8b3b01fa21742e88b531416284c5388a2d144629e470b44578d4e179c56880910cc2040430a86270c522cec5998b5311be17445068a0b142629ac5388a2d142e288c52a8a790c92379437986ef00b222c45a7815f0302116c3e782cd1bbe01ec3ab896710ee290c22b89910371385e04f809d11be0164379884f081606dc5918b2f07ea0dcc23e4e1591be027c04e8919169e1d946f28a271456296c5168a5914f221dc45a834b081611f244ec89d1089384e4dd86f29c231efc4224e0f883e22d46e583349b3b19842ef8d9c9c1b06dc47c86f30ac7158c43b493386e224cc58f4cf18eae1d7c3b28b4719e22d3a6cec86316761a9406d85e700fa2b5407e86270c5217445998b53141629c45118de51b3a2d3a705c485165d38265168a2a9b23005c0a98d909c0f14145994e05909e2c8a701c9071bd537a66f48e01813a026c1c786291bd937fe0db8da31bfb379c3794db390ae2d4a6d3c35906de36cc5938b1b01e2033c6d34dfb91921e6a6f3c005144536c66d88b571bd6215c6fd4db19bce36c4040807d0d021a2c36e4dfb9bce36c4040807d0dc219dc3714df990b637aa6fbcdc70e89379e6f38dce9beb205c6f9ca6f14e2291a6f8c8050f35379e4308de71bdf212c5ab4ded819e04ca6f5c84b16a537a64298b229bcf36c4040807d0d021a2c36f4de591ea164430386ee9bc7032419340f7813a026c1a5835906de2c9c58d80f70c2a04c26cec8ff1b3937861cd80cf0741377e050809f108e225c42147758142027c4888775108d37764348b269bb71f444584dd98ede20126ebc1b70de5375610687409ba717f46e8c5910ddd36c66d88dc31b9f) (ReplayFast.packedGroup 6 0x304a74bc19302d2074274ac84f17453a3e7478c1e9d27149c24c4e91924616944234e8f909e3a365d18e8b83fa24ea744c4ab0e553a1e1e283bd02da32d2742c7a5103d34fe3e18d3e9d07107c1d64e81993a22cc73fc413177139f634088a31c33196432a82b902da3354039444d81ca386473c444b889a02242254e7b8d7a22d26facdf5193939e607285f90ba539de22d88b294671d145198a5b14ea22ca73ac2f30826117a739c4d70ae215fc4214e7185b60a2a737c6950d2601ca736c68f0d2201ca735c06f00e20ffa734c325064205dc06a4e6797be0f3c5fa4cdd99ba00b43974e658aa2169a731c3551cc310341994e5b83e21cb2201c20d08061cfa49bc03d126d38ce014802d0b8136de3be87329a2f184c2df4cf1961e023a667c85714572184617496194c62582507c4950a5d282e01481771a6d25de014802d0b8503ae03d80eb12ce290c4bb4a099c42173a081c1031456392421a8a0b0d022cdc33d8b430bd221645a385c70142026c56a80810cc2396c59984bd10ae2d6c6db86ab1c65100e66783328207215c3308e4910b2282c21a867b16861a0459b8a2b16962d3c2f4807f151202040348b5b1a2e20143558cf1112e22147308a7514de100c52d8a71093632442588a09141e288c2d986310ba21bcc0818b1a9cc321645a38a2b169e1f4421a8a0b0cf62d0c6c68e4899e321645a38a2b169e2d6c3e88435141619ec5a18e490d56020403f88051a2e1a0459b8b4b10aa22c45918a730f6a33bc53588a10f3a2cbc4e683c707d609ac5958413075528ae70b8a0b886a2d5c72986771686282c46c8e269417282c5a784351ca619dc5a18e490cc233c42f3862916361df442b8b5b0d56398448f8b2f036e1bcc5158a2d14f2145c6cc4e618142027c72e884899e3389c5058b4f0cc210d472488591ca619dc5a1877d168e171c7308b33097a17c4050809f013a026c3558e5d1092210c48f87cf165e363453a8a6f0e56296c53885bb141e288c2ea86f301b606dc6784e618f12385251ac2f3103d282e42c8b471cbe392442c8e53146a2d5c21a867716862d1c3308a0a9c0f2d1c3ab875b1c2a2cca518c0a1013612cc25e8e06941723bc4298b23141638045998b1b0be2164425e875b14621cfa51ac859168e394c3128b330eb6392425e84350cee2d0c2c886291636179c5ab88ef0cc228c43ad84bd1cbe1cfa518ca31146a29c45268a2313da284427785d3020a1be272fc7d11c4d39763d68b4a9cb71e0c286850b0942137a201c0a1013629d45378a5b14e2283c51185cf1ba212cc20148118142027c3f088109cb318945054e55886a19ec72a4db7969e2d6c68b86ab1ba525f652d897c88b7116c53b49f59b6e27d2724cb3b1c92373a72bc851166d395633b8e539b5e2cda728ca5b13e1393e5a18677166d27264f189c89c9b1a046f74e4b83fa1cc24fdc9fb09cd39267178dee9c8f0e4423e4e2f886a1a046e14e2b8b7604aa710cccd14213856050809b15aa0204285850d093e137a708c9d31161380e72089de9bf3216c59d4dd18be237426efcb1b19122c8a678c12b1635133e6a48876886b133c5ab8df90869324e3e788b28e1b183443b44359b62028421a809d00ca01a4267869d0e3e2d5c3868a599c062d6a386cb3f167636c40508435013a019403484cf0d3a1c7c5ab869f0d6a212c4298b53164624847008b2f16361c345998a0b8f062692386c5f91c4113963ab8765134a2cca267c435167e36c4050809d09ca1c345a98c9311a6133c5a78ddf1c561db43bf878111fe24643ab8b43168e2ccc58f8b5b165e181c353836d10ee296452a8a5b14e229d450588b51c1629f459d44cf8e1a2d4c22b8cf1166638445ad870d16a610d459f806500d219845a18699134a1d5c3b884cf168d384664988d30e1a2d4c21a8b3f1b62028404e809b00ca01a4717890316861a6459784ad134a14143ab878709662c7c1b6886116761a942f985cf1adf369443b4cf18e1a2d4c64988d3086a2cfc6d880a1013a01940348d6f1c5e240c5a18699165e181c4308cf09adf1c345a988091926226c59f86611ade115c5a14e0b883237726b7cb5b16a61b9430386a71c2a24b2649c70d16a6139421a8b3f1b62028404e806500d2198438f86991c162d3c6b789a516661d946498b1f109e389439681fd16452696050809b1349382e050809f1c2135be3ab8d6f168e1dc43b98b33163e324e050809d0e3e2d0c30388f5013e324c5ad86a71bca289c5158a5b145a296453c8877116a0d2c1b6840b1c1535be050809d0e3e2d0c47a8c9316b6133e3e884ce9927028404e871f1686026c430886316762c9c35285f31ade21dc52a8c9314e22ccc50584ad0a0a12cc2e744cf91ea028404d86a7116229d45378a5b14e228cc5118de5166612b426785048e1b13943868b4a9c8b29dc721c81d1c8329345254e3f8eb638f62f88e3b897a38e62c884e68e1b01fc0338a89010201a43da879d0f3614b400c849505121cac65d83eb10f22282272c07f01021c342728b5310ae36f642c880489cb1c3403f808109ca1ed4401885f100113963868b4f0f9e2cfc6de8b4709ca2d6c6e188dd0cc21a2c5a186a7116229bc5388a231bca2ccc71bc771150513966de84e499e333c404e80a11c5e2d0c59d86a5192621dc4278da7164536f638684351b62)) (q (ReplayFast.packedGroup 6 0x4c04740118022023a007c00f011d006e585801a95a72bdc00d4a7f95e6006a538caeb003529ae572801a94cb2c4c00d4a6395fe006a529cb0f0035293658b801a94872c1c00d4a2d95de006a50fcae10035286e56c801a942f2c0c00d4a1395ba006a4f2cae70035278e57d801a93af2b5400d49d195a6006a042c0850035020e041801a807f00fc00d403d807a006a01cc039003500be017801a939b29fc00d4087810e006a01dc03b0035018e4eb8062800f275c003407b943e01ea4adca4312b524fe521893e9273294c49c499994a626624a9ca5312a526b653289ac932f29944cb497394ca25ca4cdca63133502ae53580aa932729ac50b498394d627320eeca7103b9257e538895e92df278c4e8496d93c6260a4b4ca2d1435259e5168a12892329344f2849083bb264c0ee40ab92de02aa4afc96d015501ee4b4807a92b7259c03d406392be018a4acc95900c524fe4ad8062800f24fc00349399272001a758c8d91d65338e0168ce299a300cc6684c99806a3262647cc8f189127ce04e89f29ce700fc73947c792321f1a63bc86d18ed369e07b8da681730d8c05c44c7872e3af217bc3971d6107ae04b82f6837302540dc41bb812a06ea05ec0210179008e01181ea83d3008c0f44217806a085a10cc0350431131601b84c6893b00dc2624025804a12722c9c0990b25011e00f8046808b007c02245978132165a2cac0990b29012600f80489d7f245475f4ecb871224ea747c09f1d1d3a2e1c28e8a99df24546774e6581423992408c76d1021347e0168d1e8b5b02842d644df807e137a26bc03f09ad136e01f84da89bb00fc26e44d9807e1362028c03900a116be05085ae8b4f02842d345ab814216aa2d4c0a10b51034e01480d281af00a406b40d58052035206cc02901b10c3e04f830e861b027c1864313813e0c4a18ac09f0629073e04e81ce83ab02740ea404d80720132027c039009d074604e81d081f300ec07c40fb807603ea07ec03b01f908c601e8230845700f411540ff807603fa258c02d09610c4604f831083a702740e9422f807a08ba119c03d046508b601e822c840300ac1004e97813a3a5a75dc0291d75283e2a38a0e9d5f17ec6d14e8f854e0c42746c7b70e59296e0db836308c126d60bd86a100e21022124cb3715520924214842b085e308c4da88d31d1a0c2c52d8c2107ca228c4508ef11a6e0e4c3488c1f11be305a52dc30b11a62bcc59b8aa911aa236460f8c17072621643c58a5b11193a364da88d3049210bc6118b371552307446b88e31842305c1f28ebf1d1a228a4dac9b5183e3b544da8e8e9d1b39b43de8c1a94df14a432a49b5966e2aa41c989b50616247c7788eca94b718bc315804f04ce09a40ef8232936b0e4c59b8aa9136a305c4908e8d18420f9475f88a30f9639b24e1c3e51b2926d61c98ecb183a3abc1248429177a10bc611840b10b230643e8885b18261aac45c8a6f14e2288c53a8a5b13860e4c1f28e8b11462e8c3308dd117fe3af44da4ef187ca27cc2434eeb8b0215cc4234ecd908215d44244ea58a521fd43cd4ea18a52160a4dacb6912130d446604249936a2ffc7528c190492242442c8c1f0eca3a82752c9090eae2cdc554875b0ebe307460f830b0726247c23f83e307c201cc69f8d6110913a867528c1c92af1ed460d424d809604ca124c9090eae09341248bff12ae306442c8c1f0eca307418588410f7e3b624abc9090eae2cdc554875b0ebe307460f830b10820e4c69f83e308fd0926775824d12121d5c5798b371552255c18582ff060a3a841df83bd04920a2c10f81f10eaa1cbc26884ab011e050c0394ea192121d5c59b8c7b183e0e4c75e888d0c563a824abc24d12ad3ade3cb865c937b296c4de424d9d5e307c76a8eb684933a1c143830505fe3b341df82490eaa1edc12680731ddf05a42404eed8d563b124abc95708fd09261de872d050e09243aa8ecd89a213347664eeb87be0f947548ba29dd312ac3994ee78f6e1e6c2a3872a9dcb067c1df49f3914227cc4514ee38f621ecc0394ee1994a228276fc27f077925864b0807a9dbb14743cd4edb855a0a2a76cc84b18413b5e16682cb06653b4e35888b49213242460f8ed31dab0e1474a4ed392123a3a766cecd011d3b460f083bc9d9b3b341df495d80c6287c4ae4ecf8d6a173a766c14d00353ad63338c1492132cdc554839312123ad4765cc211d1b214c7464ec98936139a525ca4b149a28a2484c85b182626d45ff88d31212247c48a8921184630746108c170be216443558ec91b1a29dc5378a4d14e2292c511881711221bba764c9091846247c60e8ec78fa2216460c4ec581ca0d4419b8db90ba927c652d89f109dd3ad61f288a1114611fc24082b30aae05d40394eaf922a308475a83931d1526d6757895787260e1474a8c1e926b24d400342f585ea018c4ab89b49d870b0415f83329d830a141de4eaf9d6e1e1c7458ba31d823a3c59b888d0c563abc750cea109013b0675b8ebd1d1d3afe1f288a09d7b1e3c318888c9d7702bc0b580d89d6f3adc7474eb983c60ef275bce8b174624547544eb590a62e8a759cd8d1be62062758c04b0c6204c2757c3e51d513ab60728b689d5733dc6d14ea990a63082753c2a907793a963f08c1a9d4708443a04ea19d2e0efa74fc28707793a76250872a9d370f7c2404e9990b6) (ReplayFast.packedGroup 6 0x1c82813c7b5005600b43984db19b62409a815c029005a2aa434585c49b6302740508db10e4140a634585bea04f0274050871ea04b09c41fc8a88a0473d4445a502186ce0d845fc46178c2e33a280fc61f203b19dc6694fc386d63f0a262c6090989406e16182cb048940661228243053607aa80bce45116540561b581b708c9404e20f89fea023081c3a0500f92e602f2806cfcf0b852b3e2098acea0173f245d65009929628ba803cff509cd401625a85cea00712b4800c6110b793ffe30a85be85830b041224ffd8d0216fa7fdcfc918bd3f467e881ba9ff31cb439887830961116e3ed84bb08b6351a7fbc4ad0b813c7e04c8f1e9feb00144f64ff390b221745e24ff18f36225c32a4fef88263d2e1e48f4a9fdb104c45a4feb8ae216aa7f4c62519a53f4e7e986549fcf1eb43954fe58e623f8e56987a09fc31db43df872c9faf19a47eb4fdf88263f761e48a5a9fb717c40b2c5911ba2059437b4fd98f6a316a7ebc1370c913f5602184ec9fa7067c32e41b983723f464ad89908a7b1bdc29e86f29f9f05ac05780d29f9b0eb47e5c98313b5131602184ef098a13c279dc03700623cec5764fc98f6a229a7e3c7b50e613cfe3ec8f3e9f8b108c2108c949f87104c75a4fc18eae1dac5418ba09f7f15142d34eb5879e2b3e0db846093fb2c8c00780130022287a28ac66f1d69001e28a89fd00c62b3c0034fbd831202a409f4fbb831a061408942c7858e09ca7dcc01114253ede0088a529ed3260c1d646738ce63da27dacf8318b53ece18484849f630c24424498f931e32540dc8faf8b0e1bda010c6130c522daa000c021003e00040884fad895a1cca7d5ccd316613ea605485d09f4f1aec1d38d469f4b2ebc3e88baa9f47228c45087cb153d3e8635585d09f3f353c4594f9d83c60a227c9cf93194a0fda7cdcbfd081a2f3a7ccc093012e091a7cbc79d18b53e563e88bf29ee73dcc3be87d117ed3e4e3438cb89f231ed455e4f8f84fa1e727c6c199090500f6009800f00793e2e3d687909f1331747c3c7ad1cf93e1662e8f838f721cc27c0c04309e139f63b6872c9c33228c70c889e92ef1a04451889f057225dc73e87b50f9201cc0b681770cba170c7bfc579141d3df64b783ac9ef708346e6496f92de29ea7bccc430fa2311a7bbc7b518bd3dd63e88c9c9ee71dbc5f94f718b22182437744c5891613127b7cb45160232ca7b6c20b040e325a7b5c6651ed316343774f678e5e1cac15b82009ecb35842d34f6385e6117a10cc247048a076410c4f6185e62b52691c7b51a4639bc44f4f5f98b216446044d238f96228415a82ab0e621e743d084a70af6348a7aec81b14a93d6e70486ee9eb317a46224f5782f61a627aacf55182e17ac6024f558bd217c45ff4f5399ee22c27a8c94b14f53d3e3be872c9e9b107c65f49818e5e1cac58387c913013d2e179836108bd3d261ca888c9e8f107c19a4f4594e622c27a1cda317913d0625384989e7f0ba440e4f3d958a2d4c79a8c5a995b04ec6564f3b8b2213ba79cc099012a1bda79acf350d2a1a4c6528d1911412cfe59f8013001e00444f14f3785e62b2279ac89f11460fe46524f33837224fc4c84f31974e1a945d24f2f9e5e0db41b28b7c9e5f2e0c1b38b9e9e5b3cb41ae836717353cb65be835316fd3cae7958f2d186a1ad46134f2d8d4e1aac6124f2b989a30cc3528c409e5309e43cf4f279892199c61e4f258ae615f42854f23881a0f3c22f4f21850e3a1a78fc58f0b1632ca78ec40d07593c6e27c84fd10853c6606883f306453c5e07285d49e2b3c545bf837116c13c561af835d16b93c4e1b88043048d3c46626866718813c3e0cc81d09e1b34fc03984af0e613c2e16d82df03c93c261438ee30f393c1e771879a9e0b02342bc87a315b20a22781c57d0af21262780c1a301f93bfe2b985ac9dfb06dc37a4ef79cfe3bda77dc413083e2ee273fc8b51dea39fa77cc08100fa1b8277bcbd10a2e2eda77ac41f11693bce2c088051de302243704ed5805600a41924ebd810e020c3704eb3904e20bc3cd4e8f9b720cda57dcafb1a833504303860d16dd3506602860b16cd2bee6248b770c123032579cafb15e534ee0d180fe80a3026c0284b17962e2dfc1ab8b5c962f0dac1aa8b609627005416b828900ce003a587c85317352bee57d8c270bf62dba585cb070d3a16f2583c5c102f216f2573cdb10cfe2b9a581c30f05662bfe153879c95f717cc3058b6a95ef298c2f98a8095e7312461785f516ed2bbe5d48ba50be62ec2575c73115a70784569438396be0e0c5cd4ae78c9a1a0c56c807295cb10341aa845e95c3129c56ec52b09312b663cd82ad0f452b560db836b08cd2b4e1548200959310341aa820d06662ac66a5845e954b3244257852d0f35292e525881e9513246c6a049ff8eb227fa543c8d91b19006e560801a95032ab45694a7f955229fa538caa114e129ae54c8a6a94cb2b245324a63956a298a529cac514a529365668a4c94872af45214a2d954a28b250fca95143d286e5468a1a942f2ae450b4a139522284a4f2ca9d13c9278e55889e293af10a469d49d19512275a4e6ca8713a100e60138038805f2a04017401d803a2732047c2cf1d1d01460138050809b009c026404f804e013a023c093008d011604980448093024c02440478062011a022c0310089012601880488027)))) (q (q (q (ReplayFast.packedGroup 6 0x2b365568acd15892ae62f78da2955b2aa454e8a1f154223e45564aa9804e2a541a58ed4953b009c54a8a1f154200a4006800b001200ac54e8dc913ba2ae45628325064e0e341e38a1308be0bcc5548ac0959b00b4015877d0e5d2aa60068009001600ac0168e331552214453287bf1b6d2a76006800b00122a745298ab9801a002c004884d1c6629fa54eca990666009c54e8a94955b2ad4006800b0012212c42690da953b00a4006800b001200ac192838d1426083442c8ab8804f287c5508a99153a2ad48718acd11ce10647c8909d155a29ec4a58026955b2a648838aad143e2a848718acd153a158455a509da20e2ab454e8ab521c62b3450f8aa1221e2a627c8c00d001600248678f91213a2a32887cdc914ea1582881c2f300d7164440e402795322a747c88a8d143e2a841a6806b0052009c19a80db220604aa858c0db2161443614d845ea20706a40e981970326287c5508a99069a0034005800908c235ac1e39102a21718542e051079f222a34006800b001221548838a7ea2130a141e251078c2a38ca882c2d70f39440e1df89e4a2030b8422850f7850a11041e250f5869a105c0748334a14f350c23044b98d7612e42e74a9d953a429a858c1a9025535ae1a6840d1ad52a767c88a8d001a002c00485b1153a42c2878c12f0266065407f50d9916a15ac6b34f91801a002c00490cf0012002c00690b1001a002c00490f7143e2a847c88ab51532003400580090bea215453f90d913c61a9470d90e990ae2b327c8c0090016003487890b0943f287c004800b001a43a453290f5158a0f9448a8f90a1d3002c004800d0056287c87a8ac51d9643a287fc111137e0cda87ec20d21f712f476250f9923e1e2444650f5943e00a4015884f152a0f7c19350f3884e0cd40c788b4a1d7109c872c0e1066942e685c802d00561e0439950d9805a00a486bc6810b8540ae35388b50c92102c09a83be93ab24fc4ea49e9923227a250fc00d0016002486b8a65143e43aa54ec009001a002c53f86232055287e004800b001a435c53290e5159a2a6486c8a1f21e62ad487a8351153a43de540885514fe184c71950f58012002c00690d714ca436450f8a8d21ea427631490a69f233e444504a9d953a107c355909ca1eb00a40138009072a216c099812f038203fa879c00b0012003486c8a1f21e32154006800b001229fc310902aa1af0034005800921d20034005800921ae43c2234c32508d20c9a878c84b14a543be4e48336a1db42c450f50eba1d6294a84ec5f5213943ae0058009001a436486250e990a6287a873c0e90ba143968718a95001a002c004885714a60034005800921b24302871c00d0016002442b90cea1c31d5c016802b0e5d437e36d8654a1bb12f473c50d7805200ac86b50dba056299286cc02900560fd419350d787120c9286ac3df07793b4e2118ed2a1a71a946e850d188ca058c22f50cf909e294a866c9031141432e8608a529c3b1aec70e50c98d4a425a863c22108620d22862c84f143d430e4268aa8a183212c53250bf909a294a85ec4251dae22ca85dc2850f3942e63d68abca16f06940cf83c0a16b0bcc57250b390a22aa2858c85314c942be2f78e1aa15b04cc097819503a542ae53e8de71ba542a64dd8dd09fd714247f5850ca14f215455450a590a22992851c1a90de542862bc865ca13f215450f509d81ca0cd44e389671b4540268048460a13706640e9509991ce1aac77b509791f6374284ac60f0b7d424e3dc87b700e542461c7908f819e0c8a846c5d3211738843a14459841a039425e8763008639e45088a151a4225b44e482450226116419c50898f121432681c4c10986325a672c3fb07fa01ca4fac8a1113e0fec1fe8ce49303216442e885b186621f41a5898120f227d45bd8397072a2ff4681908590aa308a4a2c8a1113e1cb40bd89449a07315c5e78b99041a2d6c5669085182212f43b1874314722724681833293eb41e44c0885918ae21745e7885b186621f41a58b5b159a27d45fe8855210a308c60884bd089a340e2068be71a06421e1f683ef1cde01cc2aa889e93eb26044fa8c11210b21542568c22a107052c32e49f590b630cc42c8c57097a260424d885d179e0d2c1ca839316f62e6407285f9041a1d8c021833713ea13b2840c5a50a1541fe24984dea0fb16943904981a0f222044418980a0f705bc1e1498196b62b3442a8981184541e64298c6aa0ef0efc1e282ab081141d61df82ab078941ce1e78f36a0e30efc1e182d91db541be0fe872ca0db0bcc3b3881c87b30f640d88466a0d706640e7506983fa1ee43db8321064a05dc0395067968600440078a628ad300dc6588568a0cb0e1c49d40f9833603e22b4c56903223252831c33505920cda25ac4b50ba534962df85c102f63492670cf1919c141863c3905f8096142282ec7250e4e156282dc4a92001416600880130075415e3d68c5a94cf167453350558c1a17e46175053895e364a828c099012613c4598504f8f5a3172826c5a30e41412e05680d2a0930c2442250478d1619dc61f50458bda174270ec7d709723872821c11312da2852820c1cd0e3540fe15c83fea07b19dc2df4d679ace1afa81dc691114540e638d87210ae616a281bcdc519e540d645887d1189d40ce7208816a063026404b881ca05f10843ec88b294d31f24534502d82e2) (ReplayFast.packedGroup 6 0x3ff421a49339266370a6efc133026202b407f49339c9a377c70a85d11b4e2ccc30c8b4712ce297c499876522df2d3c408c811169524ce30c8b4722ce027404d8877109e0d2c4998b231bda2c6a6efcddf109a2cdc72685bca2db2d2c42587b516ad377e6e187270c322d1c3b98b1f0eae459c7268e150ba2259c52f8877109e0d2c1b88dde9c9b393421a4e158142027435186ab0e322d0a6d3c619168e1dc44d28dc28c33171c8b684570c3229546d3901d166638546e1501d800a29f270ac7350b8e38543bf84ad169e28c43e88ca69b4f22ac2e380a1013a01f40408da68c3322ac2e380a1013a01f404086191b4f17b42f985f7166e2d0c599901d0dc610d438c461988ae171c8b69167013e027443b884d1096213c1a58b3716ae2c8c6d38b2f07ea121c48c8b4f0fa2227425e8619146145b639a80a1013602043ab875f22d22cca22bc6ab1686027435180a108ae1c628b5c0cf0b7d45a6285907f0a19459e46988df1b622d0a8b2c7b7094a1e6c2bf8498a2c710a48b0816b193d45861b98322a2bf0c2c420515d87d60ef28adc8dd116145660bc8d1f002e03527e5c40d15ca3f2c1d55157850e1e828a7c325064205dc8a751558642454e1f383e900e5454619283210e5a1cbc0bb8555229f0ae4039514d850a1fec3ce514b877e0f140bd82ab00e545261c6838f009925a64b48a78a28f0b84229808b1005451630985bca287155c0bd8072a28344f43488e6d1a6e44fe1f688a0a27b228c44f83ef1a6d44ee65283fd114544e62e18729064d44de2d2861f0e2d44d65938011001e004c535513392320c2c42451318cee4252897d12d17f62384635512d91aa23b45fe512b97f62f947308bcca25316944918720a143428432c4a1b96360044009800f143519b61a683328b1f163c336909c8ce306d433886f2a24f05dc069512596fa2eac5cd8baf173e2e745d4912385e623ec5645121997e30a288fc4fd1a3d44761788cb293eb1e745a54009801227d2843c009210d33860048ce099cb0024672505980124162534c00914d1424e00490929dc300247704f3580123cd2834c00920d1251600489449a4b00246924e19801238627d1c0091f453e4e0048f9287ef00241fb403d801200f2786c0091e19348e0048d229e1300247844f2180123c82042c00901093af60048ebc9e0f00247834ae780122b9a041c009010500ee004803a810f0024043403f801200fa4f9c00913e539be0048e6e9a7f002469f4e6d801239b2743c0091d0d3b8e0048ee29cd300247344d69801235a269bc0091a6d28ee0048a3a99fb002467e4a8980122a2268cc0091a311f1e00487c6953f002454f4cd98012336266fc00919bd32ee0048cba80e700240394cb5801232d2652c009194932de0048cb6a23705ec0b783c0a2331ad445851178c4e034a88ac6270255444e2a3852ca2230ac418850e982da0552871c2910575433e34590c3922e227a76dc00921c624541fa8085219e430c76d910721d2290a887c1790d3216ec2db8504a1d300244538a53010e1e842a490e90a59441e15482889db7438c48a8a5307ea430c4538edb0652290c860800913a239bc2dd8f82a19f3b6c871891514a60fd449d8323219e430c45350cf8012020c4e8817921d2055c1e182a9219d43a634090c09db70024871891b14c6240c526891514a6234c874801b07ea02141a58385070e0dcc2388a13143629ac3b3860b10ee29544c6910f13ca441c1de88a70f6a3b6a883c0091a5e234c04189d1220e05bc0ab83bd153e0aa4193510f883e251c4ff8a8110ca285a883c009010605e406a868113c6055c3538d2f1dea2792882c171090543a648c90e387ea430c45050e182ea074286dc16f02ad433e73790c0a1871ed452150c1909a29fa85cc6ab0bd2386a859c1790645351e0048d46a13b1aac37750279202227a812c1cf0e393e463f087549a8f246c8124acd81ca043a562c78b11192b063fb90ba81f7066c07d4abd904a1c7255ac6a50b9d2aa607186b70ba11aee35d8d46953b2a741164aa185121e7254ec2df22092a66240847d1072249254ac2e508bd287e35a85d0805b167441f402b8d6a22d2014c6a50ba1009e32a800d8b021e6a005c185030e22d2004c02d001600240068a1f158a43b4013802900562a461bc8324943f003400580091486409c860402da04e2af2013c027158200b485c8a90805b0034004800b005a285c5668a991f22294c54e85e71552438450f887714aa2a366548cbe805b009c560802d00561db43974a1f801a002c0048f9114a6009c5608a1f154200b401588ed14ca1efc3984027953a179c554800d001600247c88a53143e2a8447b90e110ee2a3455a8a99004e2a545668a5519520cd4014802b064a0c9c1e38a611296117c1798a910716286c0728a810c1e430a546c00d001600247c88a53143e2a8447b8acd153a179c5548027152a00a401590e1064a0c9c43b83c714c2252c22f846105e606dc548838b15192b36006800b00123e445298a1f15422a640138a95081a279456690c09f232a740138a95005200ac76ac883064938ce53a80e51b920ce2566c02900562ab61f58326953b009c54a8a1f15422a64014800d001600240158a9d081a279419383eb14ca38cc8594a9d95522a74006800900162ab45628a1f15422b3400d88e521d1)) (q (ReplayFast.packedGroup 6 0x18cc847884b231503de07b8b4f0efa1e045a98b1f1b0a0d746ee4d8581ee2d3c3be8b530eda2d1c3c08b1f0eae373c5918d850b8e39248d185c31b85468e0678dc29b0b397439881e7013a2d0c5a986071636010c6c2820d1bb9361672e80a1013e090c4d18d2119ce297443b88d31b0a21126e7c0f7169e1df46d047d7802a034a07bcdcf0eae01fc03e80810fae35246ce809d168623d430380f7165e21dc1a585c71c92213459b85bd0c2a2c6c1b88b1f03fa1cc419087a507ea46361648b5681ef21dc07b8dc28faf027443688090b8e39248c687a50fae2184496889f1bdd1f5e8d18dee8d5f1abc3eb915aa347171c724807f00fa02045a58fc907ea36728c6ca49013a2d0c47a85910b8e39243ab82c9102e207c5ab87cf231a2d2c033c07f00ce1ed43ce8fc90e6207841f28288a31b2cbc1798b1f0ee62d1c3e8886116b50b261648e56a2df02745a1885710ba216c5ad8b270ac22cea8a2c0db1f41397e1e790b49bd3129c2e142c990962d4c164808100fe01f44d285418f0a027c04d85409ae3033c527c38b064915060fe8d7080b707f402d42c9963e0b242a08b47149e2d4c3b3916e949f2c7c1648541168e3964599876922dd27c620c866c8a831d843b18b531cb22cca164c2c91bd50a76150829d047d0b2658f82c90a8246322b4ceab150d15063098b3b013a2d0c72c8b331bd22c6c3048043097a15a45a7859113e215022b4c7350ad128c68778a388ad31df4050809f00fe020442b887b23490b2604e8b431cb22ccc58f8de9163618241648859168e15a45a7877d10ae216c4468b5b1676234c48f885d0d5612f45978b270a2e33dc78b4569813a2d0c72c8b331bd22c6c3048043020616442a08e511f0213bc24d8a31228a2cea2a0c09d168616444778a491cbe205a164c881069602745a18e5916662c7c6f48b1b0c12010c0488a8523462d3c4778591234e2cbc0db82f3146a29245278a5100063944704894b048a091c7c084ef0df21bdc233846507b20b2415085410ad1469e040807f00fa0e244d251a38142027c03f808110ae468c597891f10b2469642488470f5a201a8d1cb5b013a2d0c1a58b1f1cb22ccc58d8043036e214c5918379164e345c4bc898d0ac237e268bc09d1686396459986090206045408980b501ca345c59d51a1923e3d224eac3eb114d0f6e4ea83daa33f033c2e1519d850e1e72727c09d1686179c2ff8e4f22d62cda8cdc0b10cb146661b68876a32f240c69c4da7896602745a1807f00fa020459d84df0b9e125c6d35195932619128c8c0650cb1462e1fa8b569abf0cdc6af8242a30f005c0695089a11241fc2854faf8d5e3eba4a8c951008d3e862f48fa09cab372468549d190fe16f2032c07d00ca274400a828702a9274603f806713a2054c1444db191ce1a9c28b4d87892e136252cc7af113d25d620c88e7142a08e44a58a2714ea25d204ecd87166e027459991911cb22d4a21ad03714e902766d8843516ae027452c4e078c4637b204ec09d1caa02846c38b3723222d4c31087190d4636c448e8b4f2316461c8ca8b3b116229d442c8b471c0e40da8cad1911b9d464e58d8e011349462e8c58db1123a2d4c8c8c4351bdd463e35a8a7ca317462c22a8db1086a2d5c52c8b4f1b6210d445587d1124e463642c8b46a31736c421a8b57165e24846f55189900a1e726d8cd87166e10d46d88b56a30f361c59b843516ae234c6d8cdb10c4237aa8c2c767163d460e1ac8338a23b0bac88e5181897a206c4f6517f90ba11428bdc1f7064d361e21a8dae93eb079c12144e59f922d2a21acd87122e244c5a9890111a6027421a80a109ca1a8c38c89f522f62cea4facd8712262d4c4698901122e13945ad807f00fa020435a89f5167d389629586549b0f38946c3517d90aa27f26c3c435113d27d604e84350142139435187190bce246c5978b5b169e213459b86230cb2183c58d813522fa295c52a8983131a32a45a587b51f920f1c4fa87cf115e1e7413583b9075e2caa4facb1b06de2cec5ad807f0102388c59583b90f3a20144338b270c2f106466044e592362cbc5ad843500fe01f404084e508262cac5a58fc907d6367221ac67b086913965ad891b165e2d3c04f809b00fe019c04084e5163622d453a8d490c2e0d2c1ac836d06ca2c9c58f8b2303fa361c190825f100a22641f58f9d13e9185e30b8b3b08ae179c31688770eca2cca30bd17f1666185c6e1517f8c361d9443b8603109e2cdc59180cf2051139648d8b2f06de45fc59d917b116a29d46a4884d166e139430b870d166545fe48d8b2f08ae17ec69e917d86de213443b8b370eca187c599517b8c1e370a8bcc29f08bd45de48088a2a2eb1a0421a517382a60f0a727c4351c9217cc2f68e4ea2e317dc4b14da78d461a946d35167999a29dc5434e158eb6362a6d3c655167d24ce0a9865c8c333ae411544578c322d1c22b85ed0bee2cdc4998b32934b214c4fe49338ee2269222bc61908ae24ca6cec84f13f924ce5a38867164d115e30c8b471c2a1db45a78773163e1d5c49980db1b4e2ccc8b38ad1013a026c0488a8501ca03a4073835d163621dc0988a55131a32a40028d9d08ae40148b69171192d36761ae82051a16213c6ce5171884a1f6445c516d800a12e270ac84b109a213c5ab8b37164645b4395872d094e07dc4e880c90b7e) (ReplayFast.packedGroup 6 0x369e1a68d809b430d341b08b7e9b3f2e7c5ce83cf224936660d084489b0f01b43504d8581620552693c357081a2c7a68bc065001e4162681c7cf0f36306a677cc190cd721545d545158a2a305c3358c3496b70a041de4b578ade15142d54b5383520bda0eac1d303aa05c4025812e969f05dc2044b4b869a17a407280bb036e33044df810e968f01940088013001e29925a1c04b04cd2cee16f803d80ca00f222cc5f908b1260622a90988c2f0d5c30b47ff8c1626023fec06502d601ca34dc7fd011a1ffa34bc69700de1a6a22cc35508b12cde01b8d02966700d47b64b2f8ebe45c2595c51922c92c9e3138cd29647239c7e14acf91ce2b3a58fc8f31d6906e604a81b896372adc7b7498186de38324bac8f11cbd25ae3e09052926f23dc836489191ce3f7a408c5811e0915063b58f1289cb0dec86344578c1e40a2164c857130108de16b8f9c81f715dc6c340f983c2441a07bc0b101f102860328011001e004c50b409f80ca0044007801314e1026e05880fa81031e6c62d407f80ca24da01ec011007901f66108c6b1f4230c2033c01904010196040807f00fa019c4fe80651666026c5a98e591b5102761f288a28137020403f807d00ce3672048c4ad0b85019e033809116a6026c58f809d06da2cba04ec09109ca2d4a04dc06706960194599809f013607f43c3826881230194599878301222cbc67782c88123150458f806710ba0d54593406780ca2ccc03380a1165e33bc408406796a6370c0508b2f01ee2d4c3ab8457013a2d0c0328b330efe2d3c47a887714aa26340338def22ea465a033cb5300ca2ccc3b88b47013a2d0c3bf8b4f00fe02045ad88050fa225ac048823716762a1c5a58b5722ea019a07bcb5300ca2ccc4ba80f685930b245ab42378b8e392403290031665040e20f833281432cac5a9885b16562d4c42c845710ba2c9c0328b331cb22cdc081823714ea35245918239013a2d0c050809b1676369c164850b16ae18c470b8b1b169e22447134b2b88ae08dc53a8d4916460194599809d168623e443b89750e561cbc72e81fd230a2d3a591c065166602745a187570f062d4c47c887692d701944ba8b32846f45bc22b896b16ae2c8c11b8b36964745bc6cf4975895a370a4b5d16f1bd50b2616487a500ca2ccc3958851095a2cda448c0e5036e1aac4ba8fa090233964729445780ca2ccc04e8b4308ae2d4c72c8b370bd237e222bc09d1686182c7278b1a846f019459984ad013a2d0c5a988f922ea361439587570f0e1dfc8cf8877163e2d3c58d8a6105e606dc4a58467078e229a048cdc316a501a600a81f71cd101960488b531b3201945ab807f00fa02044d2806516ae395c4088b2f01222d4c2a08b1f06aa01a453a897d013a2d0c7008b1b036e010c68b406980ca2d5c0488b5300d239744b5890516b6027c050877d10861f3c04e8b4310222cbc4798a871166382c59d40919bde01960348e5d1c2e2d4c0328b5b1c5e2782032c09d1686204459780691c2e2d4c47c8e5d0122138403f807d010208dc4488a55131a2c8c22b88a707d62cac7f68e230d461a9c3e78b3f0caa1964507849500ca1e7222bcb53013a39248ba85c708ad2c8e0348e171c0a2d4a4fdc419041a19b211bc0691c2e08dc5a94891813a2d0c4088b2f11f2181c0348e5d10ee213c1b68b2308ba2c7a034c06913f63614408809d112245d444f892d10b22d3c4fd8b5b168e1f443ad8091013a20446c2889100d245d444f892d1686164424d8d271bf212f46bdc4e7194e27b2693c09d168617c46fc489180d202745a1807f00fa02045ab88910c0e18248c98b5291232d3c5ab89fb16b622443e88b4710b237aa448c9fb16b62d3c5ab82c9102202745a18b2f11f616444258b531a4e22c453c88911eb5349e5ad809d16861aac6fc4069969601fc040809113f62d6c6c2806909c212c46488805013a21644328b531676115e319845693f736cc6c2885f168e2d3c3b2809d1686181c4088b2f11f61644048849b10c22cec43184bd13f61aa24c7c1af1af520466c288110142027c4c78a858efa247c424498f96960244408898f150a01a427084b1010201fc693880502060274040885b0f3a2a9477c91909a4f21644084d0d922a227a568c9bb21392a166c28091094e2cdc4088a85122a36ba542c98f1022024403f808112d62d2c6de8c9092d7028404f896a931f215c408cb531b422c8c272c84b109a2d5c59b917509c9150e35386670ddd13961fa84e485d3343443b42378ebe20445a3416595a60ef2048c09101ef361439540918eae03dc59d8d2716a61df43c2876f169e2c7c5a38e27097a02745a185910be22b440488a8511c61aac3e88ca71446291c4f681650dee207440b84ef09ce0ba417982ef0a86010c11b8cb10e8a263c666818514ee22e2693c09d01ee2cec270807f00fa02044368d2710be2d6c22b86330c7239348cf8d9c9b0b36145a54d279a4e2d2c3988d858f4a1ed48c64d279a4e21b42708e310f21349e07b8b3b168e12f404e8b430be21d5c3c08e5d163e3614593835d1b9e2d6c7028d2710ee23ac47c8b57165e0fd46c74d27841a349c52e4d858eae03dc59d8b4709c21e046c28dcf10c62d6a6eec5f114f9373e04e8b430be2237c3558877203a29526c2cb1f10da2cec04e834b06ce0db41b88b23165e2c6c4318b5b08ae))) (q (q (ReplayFast.packedGroup 6 0x153432d85830776136c3a881e4a27744ec6318c6711ea312a938cc5b24df213c5d6526d87de01ca935c84b1f6d49a60a581770785499e1068d76a4cb326419952618296216c32c86d70bb6003c7db9261114e498e4258b46a4c3003c8a9817713fa16fc92fc85514fd49762ab879aa4b701cc2918f06a4b31e743d88ee31c63454c718525785ba1142058c19b016203fa92ac06f00e2101a929c853176940ee0fe838506512a2648d903b1511485e0089216a09b248c8265251a142283c32e524fa142197450785c2a49b211441f82cf054e1e04186512da25a2fe446d8c68a49701cc4ca91eaa493154c4ca52478f02464a922c6a50be6173a921c61f2465490630a916aa47f185491e80cf0b7e154c7378ce503f20ca291ec0cf221536ce6d98464a47723dc30382e91b1132b609b8caca47323dc1b68f62a46f0b74115523591fe474a919c7711e090fe645183f914d148c6027825ea45f170458380d2a45b1c0c37e85bca45714ac3cd52298026290a913c6050c062d9a912c3d708c148661769218a4471c8436485a8a44310a41df521f91d2319290ec2d31089486e0b881d0a43306942c082e1242f003c0098a4c85db16040d282e100210a8615082ed048d48565fe88f718c9484e423883f05660c32908c013001e0044540520f91f2027a906c3cd1e3d482e3b38b8ea3eb182c3b391f523ad48262ab8072a40f0134285520584ce09941578310a40701cc25785bca4030dc402188771ab204424d5c371008626ac43b51ff855e0c3a8fec57109ad47ee31190c70b7d47e60fb8324a3ef07fc8a78730a3eb350c43b4e538d8e394a14bc7e70602210a0f4c1d9058a0a5c0f451f39a221bd28f8c2d1061d47be15683bca3db0e4c23f8481060a05d403951eb81960c8a8f4c839105e0aea4cac3f307e201ca10bc6590caa052c291807283d3085c4ca81e89dbf0fb476f51778d1645da8f3c375229d47968f28b6506b22d828f2c36f06be2ee2835c72120d61c5a8e9cd6923a6478e450889f0d2633928ebc8fb23ad47860f8872ea3bf426445851dd922a3cd28edc3ab23b309ac3ce51d785e640528eac8a3113e474e3e28ce4a3a3214c5d24283850600428e7c68b204d4736114821d0f21472e41b871aa3930f0c0ce8156a38f199c81551c587c60f8403951c3914e47061f791bf87da01ca8dec8a3113e0fbc53451bb8f0e33d28bcc3211bc20c9a8a0c9172281443625e86b518050a96152917885430a8488651b986aa081468551b794e6260c74151b582ae01cc0ce83ed236709ec1de51b186960c9479651af8fca1f9c00751439892198c61e406580ca450a8a4c0652291452e032914aa29f01948a7515580ca45528a0c065228144f6032913ca2a301948a84d4780ca351a004c0650011421e032908699c301946704ce580ca3392534c06514d1424e03290929dc301947704f3580ca3cd2834c06520d1251603289449a4b01946924e1980ca38627d1c0651f4525de03289769f2701947c943f780ca0fda786c0651e19348e0328d229e1301947844f2180ca3c82783c0651e0d00460328010801f0194007401380ca004a737c0651cdd34fe0328d3e9cdb01947364e8780ca3a1a771c0651dc5282e0328a0a9ad301946b44d3780ca34da51dc065147533f60328cfc951301945444d1980ca34623e3c0650f8d2a7e0328a9e99c701946714cd980ca336266fc06519bd0136032804c809f0194027407380ca01ca65ac065196932960328ca4996f019465b50db87860ef40ce90daa35b0194341867f00e546ae3528a7ca35305cc84751a786de17ec43b4dbf8bee36fa8bac0cf22e9469615b83269f6f01940098fb699e3019436c86db19e1468e0328e6f0f99464e03281fd20de1cbc2aa914ea323319420c8bf6a31b2f0c1068c42a317106419a4e778fa21d6c73b51858e361c7c2a785a8a2a701948a9517580ca423c1928ce1056a45c60bd8404a2df0194652879ca2cb01940398a9f0a3e195255ec06507de0fb41db8073153e148c32d482390462af27dcc06500263ee289dd13b11d223ac623513b989223bc630512f91d223b45fb4ee5834a3b922c3c4bb0b0e13ba883d0070ba5431e03286890d1a01ca84ccdc70e814226472906d883222e282cc7a10f360b6c144505380ca0044007801313c94076465879a9fbf0b641444fc380ca1a143438ce51dc13efe032913b113d3e768978c669edf2f444708be29edb019448a8f929eb701943df8e891289397e1c988591756216c5d28e5f17421e3c446891517663c14789c85117453c1603284ad19a61cac3978b070aae0adc0394e5f90ae2ed45628baf097a1f443ad873f0726215c5da8ac5175e1f446668a771cbe3be63c2888c9d6b28dc4b385f10d5629f272fc921122a2ea45438bb29cbb1aac70f4e59841a1d8c3a14ac58726247c56245778aee125c2964e578032149c1454e5380ca148c039867d028a19626c2c19b1b0920c638d88310e31393e0b881ce9c9b0694724c19d0cb138c60a583c29c5f09fc3ce4e278f1a2d0a70bc35f1735266e4dd8058932b266c4ca4e0d974217dc5d24e0b8f1a2122702c1a101650966844806504b20132700c397049937e62b78fbe8677107c19d4def81de020a6f5c4b31139373e2098b9e9b8714cc2ca4db3835e3c7a6d7c5490a5d36a62f486a50ddd) (ReplayFast.packedGroup 6 0x1b4c9adc013001e42fa9acccc526461952974d2d526624ba42285357811a0b641698a0f1266197404283b70296129499e52e9a5d24a929aac00f0af224ca974c72726a24d5425592e8a6ab4cfc9a9c93314854d4625292e9867a455296ad33108824b5436c8cf10026003c86052d588824cc4662932326491d2e974874b25d24cc4393822925aa4b1c25384af26a2114c042934d24f14d466709278a69f313c3e88c58a69b26546f1534ba54a33861b98ce106414ce66048b91189e30ac99c8b72a65b4cb44298f12a69311a4952411b8236097a63cd2c50d86485c009800f18f22d1a9a3c853168d4d16007926ba4d62d1a84fd09f14fd4d0e2fb85ed17fd4d0690f8c6b18ce2374631533f8a8e1254258533797ba1f445f05121977e44845c45329932a0c9a974d33108164ca4225844f011a283c99b86a325d2227c453865d11a60f1c09a834510d221e437087031ffa317c45a8a7313064cfc42683ad17a94cfe1d68be2a67b0aec03952e9a6624ca4227808d141e112c393885d067a19741a28325254949ee93d92e911e22ff276cc84d1db14cee06280b2a67312f47ea5337a6624ca4227808d266b283c32a4a8b90963172000c00115154ca64669328a6672d1c4258cf0a17f42fc53f53318116283c96b532f87920eb2996cc2110aa2eca995c85118454ca643186590caa0674507808d08914c9e09583a2a64b32849145323941e1254043532190d21b8298dd31b0cad4c7e5e7835317694c761a98bc6a6370d142df53198e021c0c42252f5a5ea3fb298bc49309ad4a069408bf711e6311a98ac38b06454c4e27d854d0b4d4c46007801aa61f17f46134c7991aa294a637cc6f17960d345fc4c6f98de31e2986cbeb06b22ef2985c8df188d4c266328c4d11ea31a2983c00f14854c1687488a6a60705b46c2521fa43e31a446b8c60868b02bc1a2530198c62fec47d8c4aa4fb49f46358c6311c6312a97fc06f00e2101297ec72725dd4bee6358c6311ca2fea97cc1f3057508a61148e4d00220b6403f872703c943f66288b9318162f245ba90fd1859487e46a921ea5ef214c5d845d98bb2135a97acf5116454bce63492f1909e2ed2977c2dd25db0a040f252eb8882110c00852e991ae49ea973cf2d10ed4a6645a88b3252e1f4494c5125878e449442792e590aa307a971c85517a94b8617082d90f394b7e4918844a5af06940ce8656868b05ac0aa422981160d1404692d708a6113c1148727095e4ab496492df0af216043cd9278a5bf29bc93c52a5a4e64a9296ecc75181a30bc2f88c48a4e7214c93952c5a54631a49628c6aa5b72eb4429884f18cd4b665d488d917694b5e1a2808b002a328c850815502da229c96ac85725194b4e0f28863046108a600c87270452146c29492d19ff24b0a967c85118b94b365c78bdd17e63d2c5d552cb825e04c40b880d8a31b21545d84d0da31a2e32114c727068a02340458019002a328422782291ff201bc0aa865b0b021e6c68692c798ba4a264288c1a84530d14045808d1942114c227872708164b1c11485810f364a24255928d2593346445352ad932a4a861b98320a513006425891cd259108a6114808d0116006400a88690cb60554037806d02da05a425884fd09f61e1c38c830f114e31b449292ab090e4a841a5928918ce27fc631528998da4a244ff92ac84531c9c04680191d4a1dc411484b125930794038828ca58f022c1a2808d1942113c00c801508161dfc3b687c7096201bc03881550cb61a8c36986c30b0231b492d92ab254622d453a82392542302453e8c2aa58b23ac62652c398b64b064268c1aa57f212c634474b914e11ac44f4345811a1d2c85083bb0e4e1e043b68344a57b236462252bb88e211b442252a3a5764a8c63352bb91aa237c62552b9870e423a7ced12d1f394ade4298baca56b242c38b52b39e5e21da958cc5d255f212c956c851183d4aae63492a9909a308a953cc69109631aa952cc67109e2eca951c8d918914a86629884d18314196046808b06420c9c06a906506ee11423a5c08d0e9642841dd8859253f1c9c948c78525214a761c68320a53731ac61886ab18954a6662186ab18514a5e6328c2d0d56311a94ac4bd18554a4e62884bd18154a4642e823103c949f693e8c6511b2311a93ec8d724f94a3e6268c230bd230ca1a2c1e5068a08c293ec8ef189949ee63288db17ed1d2e93d808b0e4e1d2c85084ad095e0eec1db814b03ca01cc3a791cd24ae0aec18287908e9749ec3a585790d86455c942928c8ea3214c42a8c208e9749ec93e874b09e613ec3b887510a524a3662e928b9096316a944cc1d109a31823a8d1570d36160a3a5d2890e4e49ec00c84b10ea2151c8ab865b0d360eec3a581e4a5131c9c046801910d2195432c88650a360eec25881e50f0e08c2943cc2f0d563122942c8a7113e0f94496528386420c9c1c580d4a4f71b6493e885724f54a0647888ef17e149fe93f928116d217d460b52818bd217bc5b7527f984e304c3008b6aa4fb49f428d91c2a4fb196c1db88a6a4f71c9c93d90a1095a12bc1dd83b70296217c3c881e500e6093c15d527b8e4e1b6421f808d10be49ec3c3823103ca0eec32c527b8e4e006425887910a8e455c32d83bb076e0794128832124f32eb44298c5ca4ef319c93ac84d184149ce4258bb08ea31c9c00c84b10a8e)) (q (ReplayFast.packedGroup 6 0x4b6a6ccd2e10aa6218c6cc843926de1a840b7865f0a524d126ccc40b073611246cc819702624db49b3937ea5b743047db4e4991824d6c548cfc30d411d2e00b852b0e95231e39382290aa639240d28a91094e4e5c96d885b118e1b0c33e867b002601cc16c82d305764cb442e89950895231e0d288c6a73b245467e539ba7364e7462388e517e14e7647188e717ed4e6e6268c6511f62ff29cccc2325f721545da52dba72e2a4425380191c92069411487270aa64b6c9588a9f0cf61b84046844f052233f468c847505754b6e9cb8a91094e128472481a504521a8c39385530cc2102c36986c100264c4c16c82d325b62a7c97d82bb0862226c672921d26964c249ae939198c2238c624535d91c223745fb534ba6fa307c6348c0d18c2312445a89bb9376374a96dd2db04522a4425385531c921b04350872726b54b4633e8072952339240d282290e4e4b4433b85bb0d024e5c9a5885b0dc249e45489338a6974e5c11492d10d0219dc72481a50e4e154c9ae86e1011a4ce49a5844ea6bb4e5c9cc822925a219dc34085bb095a392439385530da64c4c9c881a526ba11a496d5399a72e08a496886771c92069443286e110ce4ce29cbc8cd1c914bee225845319fa346423a82d9057539261148e49002e12543a5527ba4f64bea9cacc0f18623154631938d18d54e4e5ff8c1d1826308c60c938d897a39da9c5c32706420ddc06a535b82f205ec1934e498e4e08a42a992d10b761a04724938b271a4d6c225846924f14d6e393927919c24d6a9c6c6810b7612b43938553271a4e463c89391270e112a99cc08b26714e46952938f86ea0c929c6c6810b761c9c4339349a692112a9c5ce4904524b4434085bb0e4e1df496d938b08d2112a9c5c6810b764e2695292d5867a0c92724d2d110c63924430885710be08a48d686810b7612b433b87270aa61e4496a9387a54a4e164ca903aa5ab4b7489d8d650816112404682d905a6283c15d865f078e04d462d86a914ae212c4c183ad17c9392611492d110c6359434085bb0cee1c9c3be8e49262602349a484489c9346b49c2843725aa39229c2cd6508920b8416988c110894e0e43084daa5a31c9c9688228a7034df49bfd18d183d4df6427937b909a2e8a9bcc84d17a911be23784710e3d4dde493871f032e393c22782dd05b20b4c15d840101824dd60f28084a6e718142f68b6aa6e326945a352d18aa64b429b7c90319f94db69b4884d26d7312463088fb17f14da660e8c1711f62faa9b3c84d183a305c5c38b6917d647d61b791f4a6c74d8c9b2d12f18c223c45fc5277a55e49da9b1cbfb18ce23dc631536186ee0c929afc5810025448e1e4912287a30f441e78b9ea03b3e3c80e92e10ca211246cc80b301054d762278929243b0b8490e535b90ba112a9abd3571896239c5fd535791b623645f85339811a114a998c5e51b0a197a891cbe518962f345fd8c5518c6448c5cb532580264c1e0089306a5d3312c2f98c30a5ab24343f790489c933594507800f0e971d2c32f4d6581160674507865e918f1b84046885d08a51d2e0b7819d02a908a6114874b118e1c9c9708e491aca129c72684ad095e419496a9355010e2a043be876f0b5220143ce827f00e621e4930887f0dc240b42df52d5a0ca4b8466282170cb2021c13f83b70f3a0aec41587491009419646682171fbf09fc465879c9c933f241f683ef076a01cc6bdc5470f4135963a592e1118e08a46bd81a526aa35943c184a1217d35966bd81a50e964b846b28229267e1e6c2c0801325d22a026bdc74b25c21c9c46382291c4a331432a8e4914fe021c2918ff9109a3eda6b2c8cd118e1d2c1148e25198a4b526a1d153064d29be4298bae918f1d2c114849b0e4e4b846a184a71c9a12b42578a6f20ca350c2538229095a39343a592e109361c9c2578a6f1022003c53288c7089e114c67089a49503003c86548c79a8639343a592e10452126c39384a7095a12bc537881120a6003c516802f139a0074351840b0eae231c46786d50d8a217c3ce8a812626419c050826b051212f42f88293054e211400d88ef0b22139c4f789ed129a260c0028ca714520ecc2ea87d30faa19cc7ed8189196529be970840b0eae196432a8a6f026a0d140aa852913ca16fc036816d02d2179c7ef88a70f3a29943e78d7b089e114c5268ce113fa35944c18a7319b6294c974c77d1bb135ee3e78a6f145a19542948861118a217c3f18a81014216a400d84bd0e3a419c2c88d7a9a871d2c97082291a860694408801318f21e0c9745065913e4b2483252e9834a4d6a6a1c74b25c208a420587571c4a31e427e84f30f0e12ac3c1877f1c9229bc53f803b1426294c00d85e515024b542f68fc9113e4b241e38ce511a629c49598d43247129be537800ea5ab429453f4c79a67e31e42585065918e113a69ec98d1de931e603890588e971d2c63c88a7076e494263cc2290e9631e42538d3ba4a2054c5214c7984521c9c3a593572662102c24d875718f21df43b787850f06014499f89331a7a21742288ecb1486004c9ac865d0d861a8c3698d3b1d7649f462f8d3513da220443f812f24fe4ce269ec933264931e611487270e964d5c998840b0eae4b54974842926ba4d643518c7926aa4c8c85f8013094a197436183bb076e052c636906500e60aec1828c5b18be34f4973535da6b2) (ReplayFast.packedGroup 6 0x16fc78e885f10c21e4431c8a4f25493bbe0b68eeea7eb0e44094825d08f93c761148f1d11a639249f186550db24c4c464884506064fd46784f1da4ee12b43c0805124a20d142df872704523c7436a86d90c724c4c43188bf119202c442293fd02924fec18185e2a80312f452e93ff999a39629fecf0d05fa0d1a9fdc16d02d20c9c9f2c39b02513c76256878100a21db492883450b7e179c09a87270eae195450793e310c62184046890d016208c431c93e51e1a05540e9801502520a441a591e9078e316c43b884b14ae2f945fd8bcd13063c729fccbd7177e2fb42069120a7ef2eec53e8bc4a7eb419c9f9c8eb168d4fc660c8c13182e37745ff510582ee44129f7d3c7068d4fb6036814927d702141444f399e722d029f4cbe3172a314c6308bf920e62f2a6fdcdfb0ca94f9e99f8c7927ae00429f2ca0f011a01b40a4828d03ca4c8a9f1ca0f276e1b6446853e1a5c62e729eed3dd17794f7e6d18b72a7bb10345f553db91ea31129ecc66f1885196e0aa82830b02196a9d5d3d70a464ebc3ce827927554f5e3cd82db0f414f561a9836916c14f4e9e887d117923bd45f053d197ba3bd45e2421b84f2086c0424f298ff63ca210dc21b03c94f3e3fd93af01094f365f28e8118d54f2e0448805274d4f260448804a78f1fec13c879ca78b0d1c9e1c14f01054f067c78072a77f196c38c819302a94ef60fc8320a777249c38e8193039d4ee64298ba8a76f15ec50753b597a210645db53b3838a44a29d8c96f07554ebe141879ca74f05140a793a700e54eb65fe8bed1b1a2fc29d5c0730512031c04253a98caa4e5432e53a79f1e020a9d2c345064d4e8e6188c5514fa303a9d0c41f17794e7e9288ffd272b067c1a2537796d617dc5b353678dea22d29a8cc4916ee180460f5321a64222d29a5cbe5083e2f32990cbc7083e2f7a958c22f051e0b8a750c6570e32064c98d4d35930230c2462cbe508262fea37acbdf08262fd2225c30310890eee36c86db26490d1e0078154845308a42a9844b068e0eec9af8d650e4e129c42e88570dea23142288ebf1d964cb2462d37722a60fb499646f5953e4d9c03944ff87120c8a1ddc347089608a42a9877d07761c9c3b78ff9235a215c4da43bb8452154c1a3877d0896198420587270ede1e143c18ff90cee16ec34091ad1aca350c42b927d10ba13fc22883e10776216c3288bad0786317c13d9299148629d453c80b31b92382406d8c45178e0cd41a78b89170a2e4c3558dd08777102c3b7868110ba220443c91ad08a20f8433b927d0f0616bc33083bb118a1a8c32783c3054e121c0d48c5f1a6a288c6228f5f0de9231634d85831b22178e0088a4289ff112c1a382290aa61c9c7fc88570b7619dc2f18ea08777216c26d4347889608a42a9866108160d1c24a849326be359439384a1094e4ac454f867b07da3e8c9bb88d300264d442d788c509fe24b423a82bb0776197c351934a918b4c844628582a6a30d1c225935f1aca1c9c11492b1153e0fb49bb84a70f8e363c228935110214ac61a384a708964d7c958537785b20b4c15d536782f2350c996535f892a1e849708c910776197c0d2935ea693318c47b8bfaa643110436c8012a5fb09fc3d052d58b06004a2f1c44b0452154c04692fd010a054c05985e31b213f7e2288d65834a3592750c08d01124bf43708d91010903de07b85e4868f08a41a386810b76112c2a987271a864a92724c43f1896319c47c8bfa957b30c45d98bcd12122de2237c6d90ff23a8221fc43f17f223cc624443f91d623b45f843478452447c2258d1f0e4e13cc3b887870efe10fc2378346952309ec52149b5a5c209fc465c79d0f4214a4402446f8cf649da1a3c55309fe20449709389068e11bc29487a10776197a237d2e110d617940d08d16868f10f42148313068e11bc35089b5029605e432f83c3016614a414388c7a4c6294a408d37d18b513fe2a9935b22aa1a840048471125911a654f83ed1f4510fe1148d1f0efe1e1c27f8727223e112c2a98861258610fc33e8fdf00e510fe220842f0626232c237843f1c920e6c234446f953e2af413f82ba88d3110c217843f0882102c350913b029605d432f8ddf0a52003c9b38fb6889708a42a9840b0e4e231c970846f10222a443be876f0f063fe433b85bb0d0249f442e844b10b611a487d8853272943ee5da8baf17562e849c68ba4a03b2f6c5db8b8117ce2e745e98bdd17ae2d8c10686ab0be243ea408c0190e9620440d28012952308a423788c725c22a4433b9349034a2b9c229858126412a46114911f08de231c97087270aa6347c27984fb0ee21dfc9c48a910cfa19ec039901d265a4ab49bb92d4a71319343cd85811009447e2da911ea69311bc46392e10e4e08a454885bb0d024e249a45397950e2f5a548c7270aa6347c88f84f30ee21dfc548901d88a606842f2886a95232a449c04d9f91a64b1467e939a95234ab49ad892d152111be46382291196215c2374d999b3e2eca465c64d119e1e6a237c8c70e4e08a42a9874b119619dc33d8d1f223e13ec970932d10c63664224899508de0c826ccc19711821c7a465c229118e1d2c6cc8681254a08a4463874b1b3246b42dd84ad0aa6218c42f93970f224e14465901ca72f231c39387e30f3a0aac1934d99918e1c9c11485531a3e447c27f87870efe39246cc52db8022))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f2e5e9841317d14eb6311916aa72f00f468b8348a67b214c5d54a819d0222cc5408bc6a52b0d2c194526b909646be6318c551862303c9a5938ca26332745e34e4f9c9e1c6a865d29518893e6e7cd8be69a6b2f742098bf28437086c9464a8188322f42463d28718d10be64258877172e0d745e64221a7a622c210dc727043649dc257802704420be469a87e7235e100600888c685f3088493b8027011e086c3938a81262649aa110d0cb24ee009c257808f04361db4393822904424c4c89882f9274e4e5a17ccfd31056209c17c86590332100424142f988020be2898c7810eda022411882211fa624a48988799267a4e5e32c86d710d54cf60a781e50105432e93b8027095e023c10d872721964e5c989933d24d749ac4949130a72f4cf454053758e12120a540c02724d61e749d793750cb24e5c2df93ab15014e5e381870122614dd69f68f0d04f20d1a935c7e7235e49aa865d277004e12bc047821b0e4e21a4110931321964cf695692a4a19708843b6877f0eae24a48659131a49a1e72865cf9d25ba3f4c3e787992196196435192a709ca29d411c8dc52746212c6068c5319e630ba865cf9d029e020c0f28203254e139453a8dc50e82314c54cc84b18a913969d68e2317ca4e5c5ed42218d8e19649d38193104e20a438e421b8e4e086c89882210ee649dc2578a991d4a13943a48d35a75e34d49524f0f82fa01ca69ad34d21952a66393808f043644c41108773045249dc25784e5153224943a48089274e2c0c7c6865895331b1c32c8749274d13968bc92a485f34e9c0a2879926790886047913104361c9c11491250f220dec257802705f208842728925153221ac69a86590bb616fc0b880731e1e0c141c8847e9a6b0d147ff8e9695332a6412d848289cb009c17c822109ca4dd432c44e5868a4e1a17cc2211a6a0be427286e0a77703342df44e589ca176c00785bf27ae031c9d580730f320b5415d42f984421964272800f02920be2272d18909c934d69e785a91a6a4dd6360886aa60703348fd4d35924e34d431187168443088443540278a52009a92ac2fb0575404e1ae9012a3130a0c8c4513190ce44c2006c52900193e567ca8bf6a4634f2c1a25131a24a086c39387910cb64a9217cc07304f20be415d5053813e414c7f692169a6b249c32c871d02d24eea32dc3750641086e10d865b24ed101e15884068cb712bc200c99525490bfe360860f05fd0dee99f84b118f21e6c3d093d700de005432d808b1009086e047821b078e4d04393875725fe10041bd87710ee612c489888650e924b743ce826b055601cc0688325069634d45f18b9518c22fe45e582f31f9534d643b8a55131a212c6258bfb1a6a31aa898c7490f3a0aac03980d1064a1aa68fd83a086f74bfc10d808f0e4e44943c884b106f6100497f83c7268221ac11091310192293c2df8afb0bb6196409a816d080a0aac3ce87cf0d522f8c6348bcb236e3a02354c6a914aa263442593cca26343a4850937486f7100497f93cf27ea0dea272c08524d50dee9ba886b019244c217fc65926061792110c08b27961b5c32c421b90ce086c047872704520bfc892879106f64fac92a84e510d20884294879b1de61952272c08b01124f2c40286590f3a068c155823706910bfe10d808f0e4e44943c893eb24aa4f3c9fa8221a6ea0dec007822109ca0bfc0789230a7eb4f3c36393cb0cb14fae4ca938f0a8e4ea29e7c5290d8619529bad18905060aac9f551898f3a2cec9ba88048437219c20092ff011e1c9c89284b10f224e3c9d48177019214a420282ab04364622892c4ad24ed023e047936f113e229c4f0902711a64f3c4318861117e19542a38ce510be126c3ab912525ba316c3548c4514ba253494acc4f18123d7c94a84e6a24b12b43c39124a7bf196432e86d9141d4f3e047889f117e4f3a803d0071bb94f3e04788a7113e196432a816d0a8e01cc15588bd22dd4dce6148da316e14cd69ef8c2aa1bf12ac6729380853f207414f88169b6b35d46178c1f0bde2dda6bad373182617ec5b442c787620b1c1d6424f828a01ca047c229011e1b6c6da933510be0224045872709361d5c86f86590a8e064c0a793a701061f3c3cc886310c222f40f292d3040609441278787090a16a438e92dd227635d4354884b14ba318c6258c551862303c4a68e3a9aeb4b746068c4918a630bc6308591097a35d43a253358db6022c99a4db58db6022c86f86590a8e283c3f193a6811f1c9c1149277095e12b404786c50cb20d1481e91310c4636d465193cf27df003c0a48dfba78e01ca6dac6c50caa0d149f1885f10c6243c6fd840118ba316c6398db49e3b0f5c5e84dfb864a0d2c62e8db590962f8c6068c53185e2fe45e58b77162712f4206844c925f1b1448593e302371f8c468408fa4ee12b4257872704523c7465193ef10be21846fd8791011e24bc00787fb278e4eac17f879d00e616fc5898149023524be114872724ee12b478e93ef10c621846fd885f0f22023c65180ff125e196446493af219524be1a281550b7e05b40b493f50c71023e651892f279e003c3fd93c727561e7446882370b7e023c329811b8c7236d408d80b2a79f4f3c93553efa4ee3c7465193130e4e1f8c9d7879d27de196445f8845249a0c241818288a7df1f8c3ce93af27da4fbc7864f1da4ee12b43939251068a) (ReplayFast.packedGroup 6 0x72c0e680d3001e4eac3e7903718aa303c5cb8c3118d62ecc5e6934b16f212f41a7844ca06f474494088b114ea214c5d0903717554a0662b8b9918222ed45e78b7b231b0834021834f01ca40762fc90fea02b4ea49288a0f1b33022c1a244d9811e404c3be876f0f0a0dec59187270f0612bc93c885b10ba40543148621203a13646cc512f96fa2e7c892ce631735405601385bf2462196442e85a900a221e444090151b321b840cc81a30262407426cc85309b1405601393f50e4205c40e780c3231243b2591c37b095e023c3938b23071226541904b2386f6023c3b7877d20262c8c6f89014a24716a40458573263542665fa8bc7189e3cdc5c850159fa642626f8d3d7004e37c2591c08f20261c9c3be876f0f060dec42e84af0f0a4054507808b0af215bc42d8b230b72222c1924b23a4f616fc8b580d1039e1c64272cc5d223e4d3c59184e4a23f2f9c62b8c6517322ff48398bcea13349441a2887f0b7d405629485a910fe216c43c88810b7e45ac19080d124621014835865905563bcc3ce437b811e1e0c3b7877d2026347c1bd92c696472c8c53d501390ae023a7aacc0b188e30b45d785f121f935ce5f28853173933fe94093008b673d54600930f182513668918bfa85f34f6462a40ad864e0c841c780d4811f1d5c393808f223e0be4340867b1a3e13cc3b887870efe13646cf80ad183e46346308c6918a61f445ca8be30cf6154c004892d255a2f2c1069099193902b634093810cf61a1c54f86810aa600241fd892d0b664ca4190838701aa02b42f286d30dae193400793d7258116ce9568c6d26f221346118c19183a2e1c8098bbc89b3023c17c86811a3e1dfc3c3877109c219ec393849b0eae4dbc4308c6d26da13645868b5117c6314c6308b9518922fe461785b3140f218c5e545b385e608341aa840d1cc627144e38dc91a4233344b389dd048a35cc80a804719fe1d044a787d512c113669b78a9f0d021984897937909b24df41fd8863064e02d42d944d9a33213622d9ca5714aa281c65485b318323e5e5c38e6317790be604785530e4e0be43b687711a3e16ec33b8f97224a4c4c6068c61189216446348be3227619845fc841310ca266a9bfc94b1e95266e62492dd185e266c84e51259f2e0be404787711a3e16ec2a98727224a4c4e99492a4a24b19dc3b8876d0cc2219489d92a7109630c46318c4b181e2fec46286ab1336425a7cbc85f05f11006007840085f3023c17c8f97258a4d0433b877f1a3d3e5e17c808f0aa61c9c3ab91250efe1e0468f85bb235a19dc9898be318a631a45ca92a526522fe4209937f064e0aac4348bcb041a398c4e28ccd0e821f3c7cb537f9892303463492dd185e231c02c8cf714f94c4e33b91ad254a4a9c425932917ca2e5c6258c0f17f60c9c303836d055621dc52a898d1c461f3c3ce8c5ca24b0be404785530e4e4c4c5f18c6718a631a463087d1224a347c3c885bb0cee31249529385271e2fe47408325149e0f3c53d834b16ee252c567531385f2023c2a98727224a347c3c885bb0cee4e1c95292a710964e3c62a8c6317f6312c60788c5179a181c1ac89fea61b1f44711512f909a2faa17cc08f0aa61c9c114912f24ee1a0c2dd91ad05f2234c89d8e490f024c4c3f887e30fde4c349f182ab1e3a33c432f834725a6053c5294f1d988a23ac62e42f98452023c8979277095a218496e91ad0b76154c330872709360be45f18c0d18ce314c61784bd1e3a1e045ca886317964d245fc9313261a265497b53499cc64ffc4e24e63841a398a78ecc53181a12f46248c670eae1e44630859109ce253451492f70df24e145fc81b7149e2dda17cd12f24ee12b443092dd0eae3c743c082f8a61b0c24486848308fe0aec9948863261a07041cf5313921a4124468857326254c363f887e30fde004414842f99096218c62a8c31172e2f34607940105f13c76047912f24ee12b443085bb0aa6126c3ab8791270e4b74425886317f62f3471d835919db25346764e3b98aa30c46318c4b1c76303a1e8c3d11e3a2e72897c08f0cee49da86fd12f269113664268b8684373d44711408f811e316c047821b114e4b042578ce524dd0bfe3608654811f023c10d88a705fe1db43b984d9172a318486f92c907ea12bc9bf50df98d22f8c45383c7113e234c5fc82f310ce4c345e544d985fe1dcc3b6808f0436227c45390df0eae136449692c907ea12bc9be44d9914e0f1c44f88d3123613642578ce525e6219c4278baf173a2e7c5be8b9b05e64c3685a8fcb13b209ac4c6879d0f9e3a0263cc41324711366752933f096231e443393e70f3601bc2a680150d8e1f3c9df85e725521364426930d10ed136652a8a61131a252c7408b8117c22f445db841924710bfe047821b113e229c86f88d327f61e041bd84af004e346426c892d05fe500c5f18c0d18a631a46308bf9185e104c9c65403913e229c68c892d004e136417f8ce511a64bc4a01884f173e104c87d5403909e2e72687c4bd1a1d4ff67f68f9511614fee44f88a721be0f1c46987270eae1e443e388271d661e742a3933f04d60aac6728f0d02da05dc32c8ffd0d464fec5f18c6917f2104c9d88feca7f7179c35192b314aa263442793eb976a4f4e5ce8fed173d437e25690de9647252c5ef8c5d188a2fd45c88b2316e54f3641d8484a6ef4ddc82a85fb1801)) (q (ReplayFast.packedGroup 6 0x216462f909f14ea1d5c24d84a10b661362a07c3df07125032519c75709421dbc42e8c5f269e313c5c88bc7041a28caa06c3bd059e11fa9d2c727094a49568e2925500e54d5e1818482a60b4d5c6358c4d11e62ff28e5c99521d20c9c1908145070e0352874d0e9274934ee8e5871890230bfc24a8017102234ec32e8fd32609502e5ff8607182d35de5de8d7716d1502690a8c6926bb31844728bf8a42b4d7490a53e7a7ce31a45fc88e718914f9e9f388e111be2fc29f3cc4d11f22ff29dfc4bd0bd622728dfc8a7094646fa408c2ff092a34ec4ea8b5b277e128c40853bf85fe125432e814b1a7646fc453525584ee495298ecbcb08322fe294fc60318094a4698e8bac9a7734ec17f4c7f98fe46ce1ac835d170537662b98581108934ee253927696b73f4c01393d700250bfe0478d3b16b6234c44f82ff198a1954a0288571bb24d64507885904f6023494f4dd9811e09fc3be822924f637641f08e9e85ff34ec42b82fea1db2ebc42a8c1c85ff023c69d8b5b11a6227ca058f7f0cba052c7e989330d460bfc1148a4310b2502493d927d0d861b040088281077a47143c28783095e2174028887f11020364058812f21fa4f9c62e4b5b9a76023c8768b5b2366195432c9359280a283c1dc8859056a02349484e459c8a22c29a9ceb519e546ce69d8857011e34ec5ad90ed1efe197417f9353077250243ab87270ede1e0c42e81e510b6080c5d69189238a12bc9df518998be4d3c5194b5ba1da34ec047822916b64d648d9940496b73dfc4998fd323121b645218b5b002146267bf865d02963f4c351877d26a60ef413d828100221b4c361885900e6126c3ab8783095e317c2d99013a69e404c45850ed9a76023c876940d198a195432c821702a20ee415a88570efa14a40478dd927ea46226ecc77d0a5202146ec879ca81b34ec865940ba1da08a40478d3b05fe1e0ca03933f0a8e194c1e291c504fe21fc83b81771a4943b604782ff04523a7c453940b198a43b2a05cd3b10ae502a39cc73913d9502ea048229011e34ec3b78df10ca60efaa04c77d1a75500e9a086c5227534eea04808f1a760bfca01540985fe229c9525403a80e151ca0154078cba0ee43d05403a3824a929b6c6db02a643dc9aa509fa69e22c2225c7f1121a112a69dc08f05fe1c9c69d9301114e0fb41f78f0d102134ee0478d3b0e4e427c17f9403254a4a1445383ed280a1b0c36086c726da21aaa02c6550cb2151c0a58072a807023c69d82ff0452500c32a88bf113e4a92a01d3df0296151c039827b077a0fb49524d3b9a76023a9a9cf7f26a5497e1f688a6a13f427c047822924be1d24790525fa13e023c560885f0eda3a9417f93011f924a141f683ef042e01cc36384af26aa497c4fe53f5a5da089c008509f811e1c9c84f9251095e05440a9814b00e61d3c9fa93fb84f607929fac08727e9427e3b8808f0e4e0bfc99f89330cba1d3c95288a70772079484f53f58e9e4bb452153e791ae317a9eccc5111ae315a72ecc0918b2397462253bf90aa306a8c8d19117914eae5f9841917894e4e9fb8bbea63701cc1f091b2a6030bfc95244fd850e0f1217fc08f04520bfc27e85530b7646b4753d1531d4e350a940c3df257139a67348bc689fb0bfc04784fd0b721c9c2578d429cd310645fa4a91978e145c5fa44fd8452023c17f85bf01920344257915300e62a441de42ff811e08a417f85531a3e454c1df815326010bfe047822925020bfc27e931b1cd221fc319531b8bb61952734c2ff0e4e023c114928112664c6c445862f1cd14e36193812706414db6008822525d9426e0a886c70cad0bfe0478229250224cc393931b0efa1dbc3c287831ff23b2c028806f015a0bfc42e86551fa6216c440909b1bbe39a217fcecb1266275442b82ff2626217432e83b926d94e1e9679392a6f32ef44288bcca6574cac635536da6da080c0f28a42a6db1d5c62f934f24f628ce5fa8c09189e30ac5e384bd14654c6e04789d524ed4bb69768010a56b1b1495a5313a2ae021c987c79b27ae2012980c7270956454c6a183bd077e1ff4548c27f15214a062a391530e4e0ef41df8d4302a61ff413f827b26453bc60468ef0a23f4ea42df40d3a23e31aa047c08f01a64a0443c8976a503034c04787831a3e432e43c889ea02729d426cce5121950dee5f38c5718ca2e645fe8f37179d034e04787830ede1df4393901306f6034c2dd867709b2217442d918c9a9f2f9462a8c63172e2ecc5e6934b041a1f4464e834f1a9d48c64298baf17562df45af8b9b041a1f441ad91af883e353c64e518da4fa40dc8d791d110a646345d085f117512c8e4298be49467106451944e5a4fa139226cc8810649034e1bd84af011e1e0c3c2876f0efa404c3ab8b2309b249e406985e70c26188493e9037231a312c62a8c0f18c63974618518da3a2214c5d08baf175639745d45037a4a631aa069c85d004e16a42df80b52462196435180d311a649f439086c1039a40dc87e88d718aa303c5cb8c3117662f348c68b78a1fb302c6168baf16ea17e487e5037a50230ca069c85b01a53d565be8dd51735034e01392310cb21a8c05a805101a61b840cc81a31eaa0e540984f559eaa4c046258c55181e30c481b8c6aa6033d548e8885325022e845d58ba9206f17c470f40d3804e48c432c86a3016a16a449093f50e42) (ReplayFast.packedGroup 6 0x16f2264c4c9010d4bb61f08eb927f54b6e94690bb236e1e0404792db25da3edc0a881a503461b5c27e822d254a0efc980873085ff2b4c17f8200a5db4b6c94690bb0f02023c952873103ee08b497681a503461b5c772930186360d24435524b870e492a968c1a125a13ede0078fb6a5b74a3404792a50e6207fc96d52eda17646dc93152db842e4b568d69276a5a305e4059529f8022004c00792110bee28b285dc7e721753b069708ec0a39719e496851b78a521f943cd50e388564d5a6cfc6770b79361e43b884b172e0dc45bc4d858b7a170c0678638997b00540a98cc50192136433f8b4b83fe350a4d9d075235907ae4b089b303d528ce15a91ac9117149404348018a4a004a31dc0711b0d13cea0585ff253d136e738924c89b3197c2a4915307ef0efc1e182d905150c4e15a840885ff0ad41e0408f81b2216406c885f011d0a4600981510cbd023e17f82910d0219ec06c8313011e136424a865f002e154c393876d270200248e5892c86270bfc1488a9f0d0203643b8933f25a90a4617f930124ed08a63f888d081b3036442b82ff045219ec26d84f3011e136406c8687092a197c42d85530efa0fdc3c2801702aa0224189801901162a7c393866128364c3c14882bb19ca2eb49cc934f1466215460b86ab182508a606c88570451124e37a8c5e84530bfc2a984d909b61c9c279808f092a128406c877d10b61e1400c80170452197c0b7815500e61a84045808903264c3c148849312424614445848105621212249d27b06260aec1e3885d06f631749c388511df62f5212ec87f10f2461206cc49305fe4bb454f84f3011e03646488caf055632f206cc49310c613cc04784a104520bfc26c84db25da1a1c33d84950cbe361400b8155032621849b7863b0f2218cc044808b153e006439382911002234444d92830576036412e812b2582307c6678be317f22f2c5bb8bb1189210345a5463ba84e4b0a249c4f3011e005c17f92ed0d0e125426c865f02aa0224045867b153e128400c872709b6154c33090e327ce124c31d930f125a367c004937d118d18ee26d82ff25da19ec279808f0942124c31985530e4e006424a8a9f002e1a1c26c865f02aa022c04490e303263614114878100a208b443583490c760364993463b99ca4e2a249c2ff0aa61c9c279808f0032125425092ed153e005c34384d90cbe0554045808921c6064c6c281350cf6124c26d933110d218ec27d80d9236d438e3e38d190f224c3c18290e2a36f4f9c34d8781125a22841e3937d18a631a46308be317f22f2c3e891b71c45204677d8f9a8d3701449f244fb99ca4e32279c69b10ae0bfc114941d153e3b7c11482ff283a2a7c83a86510d364b6ca0e84db09f613cc17f8a9f07da13642a98229197a0ef42c182771021508e60b859117fd507626d82ff0aa608a4961941d0d42052c8a5541d8cfa509403952db89b6136417f8553267e197c0b7807325ab4bf4961469b8e4e136c26c82ff0aa61a6c3c18ff9267e005c32f816f00e64bf48f4927907da21e47d15255a69e317a8f4d15301591a6e8f4872709b6136417f855304524bb454f86870cf60fb47d1892d24aa4b6c27984fb284a1a6c96a88118942364440852dba67e12c42d792fd09261a6c32f858302a2004a96ad4230b05204696d81511022020a8f4c77d0e4e136c26c82ff0aa61dfc99f84b10926197c0b7815100e64bb41f68fa3106e209c96a91e8a5db136c93b5189970e08345de44dba83a215ca0e82ff0cee50a4a0d91ad0d0613642a982290eae1c9c3c184a70b5e023ca12885d0d3641d40a9865102a2216c26d942b0b06021492a92ed04064622a15c69b09b6160c2f154298efa5072a13c7e31921509697e94238ca241d2a10cc090c0e311296ac27725a9507e01f803b0bc9507617f93018d02129c98044d9991e1dbc26c541590aa2e7a26cc4d910ae323a9d2c8551751136664784d905fe154ca0a877d283608a43938785274a3fe2a0dd27d07ee4e6a9d2c01911a6193433d867d0d861bfca08927b00e64c3c34d93a4a8330aac3d044d9991e216c26c541794de318a809d1c507811366647885709b128ce3c185b30eae1e1451986fd18b128ce6168c13184e30045c48bed1ba616441798e4314511bf66048c45189e42ac60d43f7922a0fda26cc2ff09b21a04a0b8c8f0ede1a8c3c187570cf63bc49c48c5f0b66126c80944d9a82e323c17f864d0d46154c3b787830dfa3bcc3cd941509b212c237ecc8f0f061e143b7941705fe19342a982290cee19f436186c70dfa1bfc2588073261e004c00c869b18ba28cc9d2885d270e21449ee8bdea74b0bec42e8483045e0aac1714a338f0a4e9451954178efa323aa09cbd3170a301c5dd8e6317d14c2e46e930aa55733f49b58c4511f2432e47a8bf6991f505464792c29b3f31b49608c49183e30bc6298c6121563032647d0cb00320bfc32686a30aa619841148c91195e00349eb87cf2822504c00986db03325054a0b905900da0aac15386a1283231b43ab84a104e2367c496847d06964aac4588a7514f235247048877191e1bbc63085911819506675988a0a82f09fc54f9276a82b129c865c2ff0c9e154c114914b011d204613d83c485ff204486582fea58f18a48b542ff85fe12545ad84a7258d504e36986d70025136693e84d8a8231b0c363801289b3))) (q (q (ReplayFast.packedGroup 6 0x2ffc5de8beb27ba1cfc6fa835909c627fa695c8a71f4619ec4964a9da4de32ac9a790c3119603643ab87911a5629a43e59381109a2f545de8b8718322a7477dcdc71ba934ae9a7928d113e229c1e383f5125a2f7c540901f1df629d453d8dc912964d5c8d98333109a4624695535797922dfc91c8bb8a51b2a7c8cdc1ff0e61430e65588cb01b21d5c1db87a50f6a29a43e487250f96052c34383ef1f46466c556938122aa34bc83880cb069611c4977892d24d6114443491e71b6a316c9a790c310ed49ae3638658a337232c1db87b524e1430e52e8e4117ea31646cd8b909957232c06c87bf076e430c655873103fe07dc54f90591f92148c6724caba186232c73a87bf076e1f1c3bf878101b21d5c62d884d1a5632ac60d868110d23612655ccab17bd34ae60c86811a56229a655cb91178e2fd4a1091b31cc632ac43b50c39196036493887bf0e6220e444f8fa3056a2a7a73ac7bf0cf6430a465d2a701b249aca1488cb254a0dd4a1c4ce18a564d5c712865f02de424a465d26b271a33845f18c67251a31849a08b9510a62ec44658a7b1296466c1a5837317f20f3c73a519b919629ec4a5926b19c24a349a08c67271a2f8c4298bb1172a50a463080d9284a4d5c39881ff03ee4164529852300e603140a4832301660f1c1f980f117f22ddc179841306d6117a465d26b28523384946934118ce4e345f18853176221a46298c610fa203644598e231162102c5fc86a3118e0dcca1293570e62232c0ff81f70692472c8cd8a52a853338462d526b99c2036493592a503fa316c7c187312852424a935cce11796314c9468c610fa21d5c9c68be32682327453a8dc51baa2e52670d38d251a4d0406c8757254a49ac76c884b28761e1c0fe938f181e033c5bc94330e1a0dbc5fd8ce10cfe4ea42a58730a86721a4a19543b909631549468c630fa23b6493592a5268203643ab8791203e312ca1f943d14aa2634a1d88b0a87f189c645543d96f2182c6c3543b90d24a6aa1cc1fd20d21cc2a1bc0f1007550d62f38c6d19162bca935d2a5251a4d049c680d90eae3b644258c5517ca318c5e687d1193a29d46e28d490e8208345cb878724d6303c91e8b7906be1c32a12c7250f6e453a898c0cb06512a769a7913091972a74a128225119550ce62a8c0f18c630c4687c7d11a1d50c60b7865ea85f136c8d6900ca85b2e841a98bbaa8572e8c1a98bbca51b0364952928d0f5a1cc40ff938d03ee41642918073285349dc9c0c0d1270114ee2f385eb1b3e307a0c7c941140a14ea0c3c18f030d50960f18a9ca83b0d9c1b88b5e8583082c1604187830e044a29dc4ed09de14ec2cb541b8bee038c900540b836232ca9f2c6772759036639180d8a71b0edc392928d0f6e424c952814b22a64d6c75b83c2a06716448195387916a22c48c887d127554d5632785db0b794c769a788b287c30f848f7483ba63a31a226dd1ad0cb1136626c83b7011e1cc495281f709b61104221883b26aa331241dc88b2451136e0478731254a07dc0ff84d90efe0edc9c3915307be136c41b8559107622fc32c483ba2a6146c0fb815302a20ee441d44db876e4e341e284db0a8a19729c6c15302a20ee4445883b90c61e0411792290fe20214171851f107641729c3c3f7077a054c0a5828b111601cc042851f0932218426e488b9116328296dcdc90cd94b5660784bd186149863f7884489b3023c39892a503fe4b521dbc08f09b20edc39890bf08d220e49ab90c5153e3f241f780730a4624cc98950c5856a26d4a128fc890731e04413870795a61e72234c469113d0ede62d84d9011e1cc485f83b7107207c40fd8a9f113e4a1445383ef00e61c1c8628cc5245a4df2383d3270a3e1c1c82e483989b2023c39890bf076e1e4441c81f5153e4a1480f937c90731cc485f8ad304020ad44538fa322e619ec4968a4315a6080415a917309923af4216842b00250ede62d8781011e136439890bf15a6450493081f503be2a7c44f88a7106e209c41c83ef00e6156428d92db076e19640d286e10bb616f49be52db878a0b8c0a88010a4c31e0426c808f0e6242fc10082b5114e446e340937ca17f27540ff8a9e9d7b080415a816489b3023c96d84d922363af485f800d261e148c329926126634a94968d153077d498697081a51f6d446e8ab82872662148c294879d03ea01cc402814b25c213f285fd35725a2294a75ec4d925b6023c952873103fa07fc0fb8791153a4d5c88d800d261e148c326915300e63b04772926126aa3af480f90bea237212c9ab92d1262629942918529050e07940fa879d042e01cc40292e122354b460a99301198a197c4da92e10a4614a403992d1001d4d5e29584990f3615fc9875331a2ae0a1c0f285290f3a0b7c40244d998be4a9496d934109b21a8c84f8a751a92316c96d808f0e6207f43c881ff26821d5c76c901f235a170c80080cf18ee361a26cd2a5011e1cc496d8c5b03fa1e440fb81ff269e4d043ab9357081622cc53a8d4909b24cc46c38ed9019e4e068d685c289b3054c26c8cc4a663179c99886590caa052c039851f0a8a00fc01c8504a663179c26c8651235a472c998535783ee07fc9808ed9109646b42e18a650cb2195428f87fca66331b4a0f84cb09314c9e32c86550296147c039530182a6331483a83bf0cbe46b48e5817b0a921a8288bc5c3222e) (ReplayFast.packedGroup 6 0x642d7938308dd5326a598cd30cb2140427b94b0a9671a0c8d690931f060aa43ce54b1828a424c57091b3274d52662948ad8a6db32d41558404a4bb065c0d08130a29b148c92e482f886e10e45a34821860a11f226cc3b709b252649b683b72932534c26c882f29622084a6987e30f5a4532a58c4d929660eda417c3b729a620bc41394b129aa45368a694410f3a3edc14394d0a96320bc1db94d3236e5352a4cc4d90efe0edca5886d90d8a33c43f894c90f7e23fc4f08d8f153e1a141589498a99313641db94b101b249dc3bf87812992316aa58c4d9076e52c441cc83924ed52b6a568c52907313641db80d91072316aa67c7f1086e2342a5ec4bd269120e63bf87e30f5a52e439888d110c220e448594c089b30edca5e94d3299e49dc1db86c50daa534c3bf878101b2532426c87c31a7e46b458385c3019a18e2a69c7bf29a5533ea5e94cf24ed208626c87c11a7e20840a588d1254a4bac8a99070a9ab20bc26c54d188864c0404154cf876e533ca6894d391fe11a2a68c3b7299e533426c54cf8f8634fc0a584daa99b1f8ca65c7ad0f3a09fca1054bd876e52f43df88ff141627846c78a9f07f64df2a5ec3b7297a1dfc3c080d924ee2a2ca64c6c50daa1f8c3d6879d15ce361457554bd81b20edca5e87bf13c2363ca61ca9f056a1cc2a5ec3b7297a530c46887e31515531e32c871d068f064c0b48346a98b19dc68485c30e3a064c1a254c3a4ee03641db882f0e62242c430877f254a53060ff91ad1b0944968928b7ca97b52f493b54bfa3120ccc5de54b98fc61eb4a5c54bd876e0364a5d86831a7e2a2c3f194b8a97719642e1819d068952e697094b78f3a52d607c8730a6db33c462d90bb1dc6052c87b522b99e21fc4220922b13664db2a59cc5b286314a4a579431194551c62949470a963316ca4bc7af292d52be77191b6a95b398c5e554ab984217b461854a9968a514c59849b38c9e26caa50cbfb18962f3461894a116f1529e33d8e188893218c22454a597ba2f5c53e8bd28893022c04687ef08922342a51c8010a5d52860db8acca93f072c38e549d88823c84042549b8cb20d142e154998b4e2112a4bd497153e27825adc52b16b5525e03687e322de0aac6c7538180da4e02a4ac0cb2629524e8a7832701960e82a48c4390db62342a47c44325d6004c0078a7e81e703cc01d548d909e2ebaa45c6811146227c1f58ce50aaa152ca44d3a90b85521e53a8dc90c2d52166528687290732dc45154818b7e16f47e792508c0b182c3028c16a8ff2d5c2d585750f3551f65d4860b16bd0b5e13f917283c70b5c0f18232a8f7189c2de425f856a0ac412f5479819a40f2a3bcbf306ca2eaa75bc14b1d6e38c2a3ac79703c951ce2d585049f873f0c7df547195b25082a37cc4b0c162de2a36d1ad0b7951ae91e946124924ae2a34c3530669519e14381e4a61b318c5fd930d17c951960b881730645518e48c88a9090e071c69b54618c4e45aaa2fc7b122ad5176451882f114d3e360d28f8ca8b70b641df541193920ce2927c2770779282e3408d6914b2227c69b8a0b02da493a983d411260d419e0099066a8b347142158482a8af24cc53f54558132025437c522b9e4248ac52987b31dc614ac8d69082a8a702640498b39097a13baa28d1c525fd513e1c58b76a89b070c1a2544b87ce4ef2a24c1ed04fa0aeaa23c52b15b1455e2919156a88b05e40394e05a602381400754439c62148c3d054418a5646dc85d82909c6338c4039543b82a241d426d522b9e4248ac52954338fb6130c39f5429887a10ec7db5421a35a085a97cc27d25f14e368a992fea6ff1ec429185a1095219fc2ac535d812a025c2324fb9801e3ee2936d2ff1dbe49b29abcce5114d4bfe1df83bd02964852946cedf23cd489e4ca842922c60ef490ac27f00e547de01b80350e85479e54f8216a367148c2ac4d9f8c3e367a861c9171151392e0c98d2b82d2073a67ec677226d32ae9138b690c1a2ffa465c07123ed14ee8f392ff0cb50ede29d8c691196036465587b5076e1cc437a92f0995714ec62f4a818192170a37aca81251914ee465853b11a633f49f38e75242a4d7229dc8cb01b232ac86186f50f6a1cc47258c5318c22f8c3e88d2b0f0e07c40fd8c0d20b22a7c2918fc9113e4b24039892d17f205b4711865914ea1a8c3608239185e14ec53e4d2b8f6a2e54695935717622b4c42a87a1183e148c34092c89a572f8c63087b517f234ac7118413150229ec9bf8bb09c97036446586f50f6a1cc48618e4b03fa07c40fd9059153e3f24291807302ee2a7c2e1937c9c97036446586f50f6a1cc465590c30f22392c8d9935787ea4a360ff8a9f1f9146ce3da8ad30f42148c88d92c89c971ed469582b5153e227c496901f26fa2a0615a87b503ee339429190588deb316c54088cb01b249bc72586f503fa196c1fe8a690e61392e1b983f506421c940ff8c79953e229a37aca8124de232c06c87570dea29d453d8d49129631e453487c90e4a1f2c4349381229e0d2c1bb8db510ed31e665587912186232c69583c719ca1a1444f892d203e21345c38c1d17aa31e45f546f5a18632ac37a931c95032a0462d4a9da65e369c0c480a919312a0665590c3119603643ab926f153a1e1c0fe8e4b0f4a29a43e487cb27022a041c2914e95034d3c5408a751b8a213460c8c1d17aa)) (q (ReplayFast.packedGroup 6 0x7ec0f8905894a3269c528552da67e54ae9eb952981f21e82a93c857051e4cb4428930517aa305c6098beb1846104c02c8a751b92549c1c7885d1f2f464c7cb5527a60a305c5ea8b1f297a0de48c95525982e304c5f58c2317462da420988911ea20162a91c85117a92c7e9ee8bbd17d62da41ab8c1718262fac5de8b69163e54866a58d829e9324843178f489b070d5c6c1551f896616142814259923a169438f871702ea472c0e7808b01120964a8ec849108e1ecc403551b869a0d445b25519856a01caa8bc91f051e0e2442d888d0cb21954a8c8121132a148c2a585452a2d546631a951506462654291854b0b42545e28d883f10920b544035515815e05ac06a4121864604841a2819d0901544e6e492b0a97b30846118b8718262da4a5e8beaa167155c2a78848910b0fcc85944e5a5364e8a147c28f09ca542c4bb8681110a16fc32c85bd02d6023c6529014aa23215460c550d988623ec5f9550b851e215c14784e52a021394147885b194f4e743be939b0f0a1e0c3ab950b21da33bc9cc87d12a1a2f5c5c08bd317b62f4425e859105e6329c523881caa1b16cca83950d2a1f2e9442a8c12aa1b387c25e86ab1cee104c5f85507aa0e2ffaa85c8792a133e8c9b78ce4aa0f21545d055059ea22242a81cc23182e239c5f555019226529aa7fd1b326ad448e4888cfb153e4752750d1231d41534e62a946d90a23062272c28f10ae1392558cab10cd9509668b800f25951396147885b09c94636a128bae89cb0a3c3c180d909ca534ca3694fd10ba4632a36c4e5265950965ce8bb511ae48c28c2c9210c5e07341ca91850116377a54ec40d15394f2663187d118d5399e04593c889cb0a3c42b84e499c331647338c5c89cb0a3ca1280d929fa1e14a7f94d310b63384a368389071e1392a36c0d9284a0a3c43f88cb28d951ce01f808728e553fe42e828ea9fb19dc31085bca0e741cc5ea54fb90a229fa988c01126215096a128857051d399e7338bdea9f32654a328480a84b509462e9425251153be3c1888110f221fc46591cb0caa52de38b856f0a8a16a2a12c28f29a6216c6704e219c421d12670c28f10ba1e143c1805101b2220443f8ce11196509439881f720b214a429194b700e602240429465018a05246ef80fd016552de40294b6a9db37146798c12a9c70abc1588326a9ab148c33c865491df305c4778c1ca0e730745c38bbd20e62faaa69c77d051d43be51c835b01ca43baa5ec6ab25e9504673c80e506b6504450a53cd923a1e243c58051072a073431781310e3e377c0d093cc875312f41d453a18d563c5a78ed3a117a920e65f28c0f172e2feca5e8bcc851f0edc1478f1d1072538ca6154c58f6a227aa61d4972986318462488fb1f262fe2a61d49727de3e4c86548399e3a0a3c41c94d52275524621b8439105e0044007801311d2006a955c8d311a23924a679491105e0044007801314c623ac7db4f1d851e234c1db8f1d25560edc14788d31e3a03647d187bf29862782a5dc6811c314fbe47b88f9188d432e8658bf0a7b74f6c62c52aba9c64aaa9b7c7c90d0a227a78ed277076e0a3c62d936f11a6036478e93c5105253129e2d4bb11a14dbe62d828f22cb31644748c5c8b5f0d3c5d8428f851e16bc62d4a078cee1952445c0e506b60cda2d7c0d9051e2f8c26c8c6118a60edc2d787b526de1cc45fc86f517620f244458b951e6e281a445c7b50e6252c40f88a9f20b2148ca7345af851e03641db91651c4a328c32c86550a46222c3fd8fb7029e05142d7488b89b2222c3c880d927dd459614780d918ce49dc8d68f83223707fc97b488b81b2534a2d7ca5300e607d47c1446f8f9607d43984315953e225c8cd428f88de0edc14785af117a3862171c57b0a5d0a3e23783b709b2446c9b780d90b5e386432c865529da53bc44588c129d622640b683fb19ca1cc418a91650a3607dc117828f05c64f12a75c8a714d21c94a7554f78b864e0453494f59a52229aa79cc5117ee2f247318b92a563313c5fa8bc71cc62e42445c6550cb238649b780d9118253c4037806d02da05140a48315114e1c94958852f011a222c14692d2a56300649588800a9e329a44538731056a0ffaa77c863076d53b62d7846f0cb2446c70c80d924de07f43988a69113253ae0b58326a71f31140db8b72a24b07f49c745af88de036454f87cb23360edc237911b29c616bca7588630d0231b49b7875725ce2f7c8928bf4a9d72a7c3e580d903f61cc2a74c681293553261b78b5ea23711bca6487b501b21cc437a8ad30f42148c88d94e79f92196415a94e582da01ca892ca551952213c8928baaa99311bc06c87b529921cc40fe937ca9c719ec4808e18a9c32ef4a6fc85517353e4e4818f92a9bb4d5c84cc5230f35399e733909888df11bc54554bb8cee52ea237c46f09b25356a6a9276a9b7472c32c54d9a396394c32a54d581b2407ca64879088df2a2ca6a878708de0edc3e7875710c2212c6188c5518962e5c2f98863179a0d7443b8a5d29af33346ea54d581b213643c894d3a4ee5326a5891ad09b6170c32a85230ff952c60fd8f8288df212c62e80d909b211bc3c893efa4ee52cca64949a88df212c1db84d901b21e1c23785ad0b5e137493a94b30cb252c4a4d53afa75e4fbc0425383870a50e22d7c861076d11be046852929321e8c3cd82890f6e) (ReplayFast.packedGroup 6 0x211c73288409b4354447b68da0aab321445f24f6d90aa0c5c9968f6d183555561ca863121f1552e00780132aa93686971954b28e621546d055578c62012c3c78f250dc2068c0cc82f6aa4b003c009801114593686351831717d630749b488571846104c9fe952514ea29ec4a5885d1b4155560088a7eaa972154aa5554d8f5a4b82aa5c853184254b6488877d2a95549e2a885aaaa033c7c37b54f78f1621028ecc7cf23b151ce35092e4a53322ac94c415b802a056a9cfc31529ed4956340939ea3eb23d48fa52018c1a48024d5c76b13553d6e3bf8f5a8b1f238c2c74fef91ca3fba91fc7bd25f947561c5923ea2c7202492a4d5d87d2458a691c9771a4533ee48b8cfb1cda4752544c91b1512357468c5265866a03a407392649d6f3adc0394e0582a63812090c38702412ac61a68ab0875317c41d452f5807251ca8dac8d925e9056e8da815aa15717f48554fa789863e9a9e6d3cd1e9107ae04b81eaa8371daca0d540d885650329cfd39f265d48063b59200935718344d5523b8eca48ea2c7c5e90b1d50c636c9430862b0c54a84444991fe1122a48d49121bd503e215940e9d4f01c475350158b7640522a1c8d90a8536a63318da893030e944c054798c4651e2a67c5eb14f952763fd949ca4ab1cd492a53ed82964fb23a5c74b1c49468e2ab91a2a35717c48d54811874a20429f7c4552a4d4dde48694cea65f1a042de50cba7de432a637c31718dd4b361b98a8ea43321b49bb45d98afa176272bc08d1cad45662dd9158919f233c90c5113892a444a032c2b900c9083e6588955192a083c49852b1812a025c23350ed8f6a1cb27cbc6ad035e1bca107c7d5041e1d0272ec7d3192933be3d691b68d431a84a8086a119de0a3c72e8f598f6a1caca96872c9cbb33bc350828f1e86397442b86a119de3db4aa6939b051e1ed43968e1921da2b4c3ce87cf10ba44ba72eccef0d420a3c72e8f438f6a1bd43964e5d90ae4e6270cc7b50e561cb425581fb153e539a677c85b10ba33ba4b7c4131c4625bc99744bf92b22c6c25f893899df553414786a110ae386446989151e8633bc62f934f17be3a0453a8dc9071e464c9584da79b920e3c7cb8bea99df2f7caa688571c32234c35089151226317c9a78f4310223a0453a8a7b1b92252c6778c591cba36842d98f5917da2efc5d28e631b4e35acaaa8b889cbb30ac70c88d30d4224544898f4310ae553462f8811259a4d3c7408a73130629d46e48659026a02c41d683c7114e29a40b492b105ee39726d0cdc917d62e8c5de8da129da369c6b58bff2aab036c5a94f4390b621745ef88570d423864489891511a655344088c5f253229d453d823912963d0caab8bed184e2daca87955523ae0f1c5c4929d83fa4a72aabc8572a9a1a8470c891311a624544088c5f253229d411c8f431b92554453d894b24fe0a3caab95592ab62dcaaacc913122a2ee45e18b6123ae1aac5bf955927ed556e6c180e51f422fc2aacc1fd071a0c8444c8ee919c9555e4088c5f253229d46e4955104724a5c5b98909178d4a5e5d48b5f173603947d04f43a4fe30b45ba92971e854dce9b98bc4aaab2fb46138bbf16d60d5c567555198262fac5b48d8317794b369668e190d42225c54f828f27c307fc39652cd90ba1a8454f8e19112e2454469954d10ae0a3caa99550a25f4f844088e8114ea29ec6e4894b259a368442a912e9b432fac5d18da1297d554e0fd872caaa32f7c9cc934f1d02544ea898a749c33554470c86a0aaa31a8414786850d0e29a44a2554f90923b342d3554d8d422444147954a9fbb3f746a58908aa974dbc3df8944aa8b261409f4ead9d5a304a350c85b0d41536ea6d87630eb62e4aa6dcc0b0eba2e12419cbcd1cc62e5a350c28f10664cb41c486a112423d24446862b29b6265433c8655267e152c39554db86420c8c0ff951529b5550625e94108d430a3c99688330712215c350927d2a8a3154635929b279222c453a8dc52a92318c8c99541172d55161478833265a1a8442895178712215c93e8c19182e304c6118c1d0d561f444588a751b8a545ca9fc85d26f154be0fe865aaa2f464caa08b86a2a307dc8a854ed8fa21d6ca7646a1851e20cc996838910ae545c4428d3f0d42154c39552079e921eb4a9791b70e5618ac2d2907f2a7e481a700c6311c0154fe48f8ac5061613e44244833851e20cca9f8be518aa30c45fd932d10ae31acaa293c924f6388c53a8dc92a8e552642e8bccaa8f360c7318b79172e0e3c8c9554597f630c462a891d215e2174a9d8c0f179a2de4a9e8459172d54bea978fe2aa8718bca9c553f90ba54faaa0c75d1ba954fe1478833265a215ca9f927b10a23064a9e9072aa7f215c14790af2a624a22a9ec1fd071a4542a9dc62f071e2232695c71d1a56195a7f1c7ad0e561cb499f8fe2aa730e5c44655378cb2197c8e5933f0f861caaa93d51b06ae2d7a857c91d0c561694446871f0e2e09640e491cb1b77337c69f82af109120ce147952717ca31546108c4b18622fec2f4932d10ae4c14635929b118a3fb41d48a75181e372411c85cf0982130c42e8bcd215e398c4198b79172e24ac263483396aa2c4456390af1cc636ec5bc8b97069607f4263804b04d220cc22e5535841a54ce4e28d21047d549ea93946caa631eb4395872d267e07fc0fb9058aa5f1eb4395872d267e)))) (q (q (q (ReplayFast.packedGroup 6 0x3ddc63ccc790f361e7499f827f050e32ea6c6c86d00fa3aa453a906d17e236345fd8a8710ae2ff26c6cbf129ba2ff420a8d8c98f31ed4a6e878321da1cac25590c5238231e2836ce1920da4e92a47d075051541b6436807d29f23aa453a8415291e2ed4836929790ba2e6a20ad3052a5a4e6a175c41505d61192830c59120c141b6355906ca0c3447440e4fa198d64a6c8364ea984723864a4e88091d52523c5d48bb50bd21aac7d08ddd0b9e036c5d084b30f064a5c3ae906116f94a5e4048dc5252e21747aa529784722ea43558ddd17421e0c2f485cf09663e8406d9061a0c2217494b5061872e012c31882f720c2142c0ea84ab011616aaa76c4c10e7d534e3be8fe6a93b3864a478baf2a5a21445d9548f90aa3862754c86d29f201f270cc86d00fa30645d194d31c3229d4a4787d11d52308aa47cbeb29a6305ca47949c9d535374754549da9f2308aa47c6ab29393866436807d183253e46118dc917d62e8c70c885d170e0d845de91891a153866436807d1832534ca7c8c2329da2ffc9968c170d5608e470c8b6924fe368ca474e199c32306aa7cd32d29bb23f47d1cfa326df4dbc8e054d3983a54b499654d183661bcaa5ec1af0ded38663c795571c315276844948f90ba2ef2a39c2eb10314b8e01b8033006a4232957cb472513110c95750f7a512054c87b52af82a213f404486db29a20a462958290a5131fec142949d0a561e8a903c441291d463645a88b108161f3c790512f8a560a1c0414a9b8c56540a4dfc6a10d8e1b0c42e838912421b143be89bf111a54c4382870115360c0c24282e1108d2a6e4038a9aa0e718bc6ef4e0184c2248435086c50d462eac5d28ba3176a4e745d98e01175e3e9446b88b114ea08e4a678ba10c561e0c4e5885d1e924632700c261240e2eb2130c261173a2f5470095589e530d5468549bf8f12369a130c2611c0226fca694e01922654224dfc85d1c021a8435189bf0d8a49ec9fe8a751b923ca48398ca6a2231e148375073a4f64ff453a82391b92533c428937917f6303c3c195469e533084aa89073071e39fe3c291929c031a84361877d10ba369ca9892892a7a4b926d3c91d0c561694446914922d126fe35086c5265509869968e01175901f603e826125c62ec41db89bf24ed230e3c3919284cb07f48a882648b1f1ed437a8f4301b21cc2130c07d25c62ec41308c672a12369c67888c318b61ed42c794dc9b4f01f49718bb104c2319ca8589bf9e86316a132c26904ca0b4411948b9836e0d5c6c189bf1599163e3268a9f112e3ca2130d2af00fb098403e8c19273a22e203ec4c3273a369c42e939d10ae163c93e86a10d4639fc6188c2118962b1c5aa8c6b18c64f245e6934b0bd222c41d48fa714ea303c11c8dc500fa368c2e780e901ce2de42608c992aae1d043ae8b969cff39fc7e1c851182539fe42b858f10a24e7493e8c17184630745de9517128e1e0c53a94ed17fd369eaac8bd48b1f21742c74ca790a230c22c7c6a110ae163c37085730b023bc454dc4530efa247c1c4883f0f8253e469f458f923e0e2435081a5033212041f989950efa34fc39584ab267e154c7e944c3a73a4cb225fcfbd1d05098635086a325c6130c5808c4318322adc5a28c2917ba2fcc5d585e915363144a868ca718ae21442098fed18aa29d453c8a7b1b9208e4704894b1f42173c2c7867110ba2f1407480e704c22e3c1aa91b9216a0ccc1e58209097d329e60c8bab10a2315447e8fc3189d2a6e5d58c19224622e64288c5489874b8c6538b9d10ba2f5c5ea8bdb0bd22f445948a9b0d421a8c5db8da717c223ec42b8be70fa2106445c8a75047237147d08da3294a173c5b184c30982555c6688b810eba1d026d3cbd522465562653c85d25c6369c73f885727361a843519473194e2e946198bed177e4e1c53a8dc91cc609845c44ca7a2224b8c3508da71cfe215c897947327361a8c6538f4318be544c9c35111a5c61a846d38e7f10ae44bca398261871a1a847788ca703fa4544119826122220c82897c81127361a8c5da8ba9173e3e945d78b9b075217a470d8ba116be555c89754739cfe215c35086a312564cb4a3994bd2a730e3ca88c6312a071e0c44654c59b4636e46c14e7f8d42215ca96885d260a1a8ca3994bd2aae21446358bfb179a2e5c73f8dcb1cc552f6408930510a230c46258c6b0752303aa39d27f10a230c46358bfb179a386c5bc52e5907230c26d3c6a10d464b8c5f58ba310ae540c6118fed14ea4b94653885d1b92369caa852e597d6308c35086a32a063fb453a8c2125ca3074a768bff0f0621746d38b1ea5cb540c60b86a10efa306ca9887ad19de1cac396906f0dc212ac25081f703fe52f40d18199010601cc1c78631017e04b2971c75125c9481e3be92069c0319ec48994c493970e4c3c7888c84a718ac48e8789111a16944e588490e5a0044157825304011d463a895109b431e2ca9c4751a5c651cc6d086c50d461d449ce89130cf6227c45182b9062e0ffc0b981772a5a21547004399911a21741cc4e0197d6304c6118c1d08261f4445d8a7514f637246e2894b1fde2e1c7008bff2acf1d6c6794e019c022174aa85565a99e302283ec62b20f9558e61988d7185955860269168aabf0b2444649cb923a1e242d289caa9ef0c04a7b555d9b722422aadc7b521da3db607c879c9ccb) (ReplayFast.packedGroup 6 0x1b1c36186a3273a4c4c027806926be11a462e8c2b18be316446b8a4d206911a623484c316060b4c97084870396424a581c48108fe072c16a82cf21261e72261c453100a2c0c23f4469932a0fc429187b720b10bee96b84690d861b1c261892126021bfc33c867b239644bc17d9458a6034b5c2618921013a11a49809307281e4cb2983c6c70d864c1a989cf49072a07343178ddf0f0a0142839c395039a41ca980d2d70986248485f91c526023b2c1c48e8b281e07fc8ff832300e605c42435301a5ae130c490809d2659130e96b84c30cf6472c234867d0cf2193432786c70d863374996950f22a6516c0074cdd84fe424c3d04a4d94ea08e45264cbb922631e2261c4690d464b5c375927b10ba130c62f938714ea08e46158a4d9836559462744c390ba4b5c37584690d8e42fc261933f0ca632ec228945b22a64cb2375c91326de228a234c6eb25ae3374490846910ba4c0433c91cb26260144526531387261e1418281fb1e92013c13453018cb219540a5933f230a21fca5b5185a9e61cac809c54b00e529368c2932d071201a452646eba5ae337449090bf2026389425886eb0a5216a438e8717039621fca7980728dd7389466293130dd6195a809d0bf0cfa472c849827f136a4bf4328901299bb2174a7c92d708d2540c66e801702a64c04662865f08a219e4046852e99bb4b5c23494f910ba540ca878655267e5434996801903ee53bc66e550da5ae11a442e94f92a06543c07f950d1485543e96b86790cfa472c93c91e983fe47a2a86c6590caa4d64993814b0a4a53cc3c2825d29de220443f8051039e3aec0975503a5ae540c22892e10f72542e8e58216aa0742fc9c6932c997713f49c69075078a1e5c65d54f9a5ae022c0a886590cbe19e48e5914b267e065c12e94f38e5e0adc3955397986231546078b79172e11645e642918112022c1484d9583fe0c9a234c9130cf63654234809d07de47042a88cd50e3a1c5c84d862f039d2aee55d8b05169232ca227c44f272d53765ed8bf11786398c5c6483397ca20cc5fd549d815a052ca2dd45b078527ee62a8bb317f62e5c4fd8bcca90b212441f82d50619519e234913d0d0e34daa2fc50b0a1215342d55457a9e62f82a22cacf16bd4e265f58b6906ae2ef29afc785071a099299acbeb20462e8a902c03d24094b5e42d80eea59f536c6288b8f0ed2301a92cc4191f3d36be32f8daf0cb145fe1a6835516f9453645385592381408e1a6833488130ae42044c79a90a11a2261cdf10dd6197217ccc7925f903be17c886d00fa4e742618ecb07be0e240fb81ff229a1df442e891f10ae503c07783f7145a054c3e08d610e5620fc2528087100d03be0ff81f719de534c3d6902322fe214453f80ef2a9545fe53280ef168d453642b82f909860e24436807d07be0c8c76581ff273a453460d82f9273a21b403e84c31d9607fc1c483df06464b3c8a6c3df217e4bfc03987fd085a10ac0bc90a5225f2d1c428954aa14b14a432e4ca790aa552a261c4c305f11bae0a5909285f30be461582f918261bac436807d1d52329a811c4a526be4e327d0ccc5264e290a1dac2871f4249643f2801102a20f0ca2f915281df054c04580ef20460c7c8b98ee50769408e0a980b31e023812077c0c101de02ca7d0c7e7050a4962663c38d0f1e481216bc3eb198e0b5c76f8085010645fa719d14d00e50ed60a982172602197c1da8523288a0c8a686c87d0641331e54f89d50f763ada538c7c11d110be642b82f88dfb01bc03687cc882b07dca3342f990da01f43758cc705f210543be885d14c61bf400c81f719be01bc9ad83e9029638c41df828108a2022c29792d68dfb298c37e8a2c94c701b40ff8cde945b454c039814b07ed1bf63e0872b0dfa28b2526d15322aa0c8c0ff951507ed1bf63e086fc945b151c252855328ad1bf63958547094a154c49990a4882b0be420a886d00fa1bac663885d18be1bf48368a2d17e22f0c20c8b171a1928b637e927f0d562a4450bca7504724cd45e346fd92560e3ca8885b318ba316462f8c4518361aac33786fc85f31054436807d0dd6331c42e82f90efa33bca6987ad21761cb40fb81ff142e4e348a9807326be11447728083018a381250bc4ab0a4612942a9893314e2298c5358a4d145a285c20c83a885f31bac436807d20da331c42e841526f242fc9c6840b218a44bc1a58d0d05f22fac60e8c23170e2da4355902323ad34366268d0d16de38cc94c42f98bd20be47d08bf318ae2dc43558dfe9f433e844288bfa9f433e846328b7b1732039410691d71a960ce2897d153271a455419181ff2a2a38c4039828502f20314228912f0cb943161c784e4a17f1edc29193d7261e37c49c48b2b0cbe054c989506d8f0a54f27d0c5e90d5637fc4288b7889cb454c8aa832303fe032c03942f98bd224ac17c866f17f64f2494d8fa114ea08e455c84e52a722de27efc7b71c61331ea8483eb29ba3aa442e8cc7112e1a143438a9f217e02b48aa815322e6221c69782771fbe1cca663c3eb13aa29a43e487cb029638c469790710502331c2284ea98f6a42fc70cc731011e1cb2375c6eb2a1d363642a8ba498f319441e0406b8eb601aa375ce1918f219aa2b6c66108be11941e386eb0ada229a63cc86d00fa363499687cf2a5a53747548c65269e1ed463c4ea9a9ba54b43e787d122c6)) (q (ReplayFast.packedGroup 6 0x1b1442b92951c92234c6c886d90fe238d41818437225e523c69f91050b854a5642b8c5b0242217c42b84d91b2251b436a86c525ba1b6c36c86a32516405492884af0b4e4a9442593a318aa303c5a389670ebe4bac52f8d3f0e5221dc0b69294a5d71fc445f883ea517170c2de93a90c7203348c2527199e242fe9f990669c6b1fc448683031cc93646090885f10ae136446488bf02421b1436c8f65107e1f0469f814b217e1b640a581770cba516ca07852e99c3004414092eb0779048642b86d50d8a4b7442f86a3024219843408c5b2516102662a8c31181e12f471a412190ae1b54362885f08124daca019271202a036425792510b7e18e445f886319c24a944ca812099c34a9467084858716464a203c481080e1212204c6db0db2217c42b936b18b653dc06c8f7f094e12bc9288933029601cc52181f500220a0497592ed0e5a0ef46c88408a9ef215c36a86c529df3614937536b917e25da938c6c50daa215c6c29270a197432c9b554d7a10e228a6d7c14f1b5d52de42b9270a93b318c5cb8d9b17f5523e391808ea8e32404a5d546d91fe282a701ce03216938d66318c4b186238d460749b5936a004aa2cd40f1485391e0e08e46a88306d423053139a860f9c15483c2a5cb318c9728bf69bbf4c4c6ef507fa0fe517aa07c6d90db6004a9efc6d90ff251c29b7c00f002600e2989c1d302e205d42df530781861702226c4bd08994c064298b5ea5cb2dd45e48c47185a2f84912d5211a4d3f765f28bfb18962f345bc8bb31fba30c28f7c853173d47a61c6944a9a970cd46a59224a2e740947dc512f9cca211404785a70b8615149d450efa5ca315285fd3df0b8542be05a8110a13730ac5c8902516e540d69c08072a04b12f472c820d21dd2ae65eb8bd5176e2ae45b146eb8dd62faa7f1c7f70f453aee2a785aa9c6337248114e01811235426bbcbfb08322f326a8d48f0789326e42c86a0968730cc5da8bcf12122dea581cd7718252ac613f87b30f3928b65f88bc30cda2ea24e5c27b07850b8617088029387304c60b8beb0ac22ef24dac4d5193526a648a809c8ea3023404588010ca91d1e67b8a908d0f21445a342f98d0a470454f8687194a09fc17c46a190ae094a281c78f072e2d0a234c91d0f16550a130c04b072e4b2a129c85b02cb4b5c436816504a61d441308e011242140a129d2d704a624840b284690a070e2454d4469a5ae094c49089c326590966490862b13963d24ab04253a5ae05943158469123a1e242d2888d10ba140c1298da72a761b0c12c45038a061b1c0cb871e84a74b5c0b284690f12247485786c30d8e094c3e18d3f2396052c83e8173077d140e88086a108a111a64d4885d160626d40b292d708d228b437e850322a61f348f482ad22e5140e96b816513522ac442e8b03136a11a462f8c5d24f61e0c205862b0b3e12ac28184b30e8d28b63c18a2c8e8f4d3c98e8a751b8a214460c91890e8d26d696b90bf136a1ee48e58e31050a1e5c84d845096072ac44d492d702ca18ac3c1846924f62c0c62e8a2d1b22167c255850d009a354462f4d91a2a647bc3e64a2d8e5a1cac0fb81ff095628b26a8d34f0f064b5c862806f0cf212ac8c2872b0caa1e9435188b114ee390462c946d17ea2e443ae8d9a960742fc9c649b5a5c226d422891cb0d8e085a558d06d1351293662b8c6517fa2f3c5da8b9907ae0bcc1068ab093f731546358c63179a27ec5cb93c9138a1d74a6b49bf977223945e449a9a5ae11a499646eb97da2ee455c8b6488d319ec37542fb841a1f447cf4165a5ae21b417d81650ea209844df8e0082cb4b5c17d816508d20f7c1c48323123a0e244d48429085a0f7c765931303ee07fca8a91cb07ee197499f94d293530f7c64f8481039a5452385c59d0d86211c184847323961c72234c2fb08d24b5a261c2851d0d1166526830c8627452c32c430185922ed20b2d2d705f624743be885d06021b0c36384c3062611640b2870b22020b4c16c8d5110821f0c718470b8e16052ca8a8d3f1d4e01cc2d189a91aa11c2e1df83c522a60b3c6a841658d8e1df448e83990e02059488086a185a6211a189c4c325ae0c0436386c310ba0bec3be891d2a763f8c992816522020b4c4238d5110821bec69f814b0cba4cfc29780191ecd05968a086a10296337c18981648d4341dc1e2867d0502197499f8f6689870bec96b885d123a1df4aa1804f26be11a68a0932c8603217417d877d25ae24742348301011a1674228870b0d42130c33e91cb1a7e3b34526c2a705620ef2385c59d0efa2474aa184c30cfa472c69f83071d99130e38e8e4b0cb10c0696b82fb08d2130c42e914106021a843858459149a19e433e91cb1b2247a2526c91d198a2934a4e81f703fe2c0a695ccc5050209dc581d327010929368a983e90b46409222cc09f242254940509135143611647dc470b8d421df48a0891d225e0e64a9b814b1a7e337c395831315a64cfc1de86550e164872350c0510efa450448e862f2a7654dc0a580b11d7634fc66f812b0e560c4c569933f077a1954880845105a61c3c4234301a5ae1df448e9543009e44bc1808d510d4219f40a586588d430c043be8d3f00e653dc0fd8b3b04c5130e48e94d30f5a4cfca208d1f0962168c38b862f1a5511a63be92d702a254da17dc2fb10ba4b5c436875104c238041c489210d42) (ReplayFast.packedGroup 6 0xef4a2c82cf117e120a3a5d26f10be1b5463b84010242334c31384ad0b8602d4431884b23ca30c462a8b7917f652846438d59234d100609084ad273d0b8e99e8c548563133424c42298e5a210c0a7c2cf01f1048642b82b10802217c114828f02420b8c0a78683235a1a048498c6722361cb20a7ce250caa19642918145029e01cc849851b14a50b8e09082e319461fe4a4c91ac85c7048442b82b110be3edc43084dd15c20b8c34191ad21264f1a171c85f04521004147812110ae0ac47db87fb1dce0b8c63386592936336497b4401856208a40908857284243dc9ef83b9068f4a247db42b18452048442f88570562234ca5d83470fc62344a1894cb25560a3ca6a874b0cee34247268400868f08a415888d32976048442b913b26c619dc6848ca30caa524429188d10b521fec38e9451068d10063d693af15310ac60908229056219dc7128d0910be24bc56e828f152e19dc56e8121045219542918e2519463424a4d84010ff63362200c1210cee328c1148e2528e2215c2004cd9a75e424c394814921d12b7609082290caa148ca10938d0f72419254bd4d9029e1ee428d8082925f215c1148a9705610cbe6078d1318610ac6114812110be215c19787e309b224bc56e82b10f5a33bc7f38a631dce1cb43ce942709b64ebc07c42b181162b9c34191ad0cfe3b8c7c785a710860a9c15882af195e378c0414ae79c4a195432c8523028a3b8c9d34add90ae0484197949725492a667b6872c925f048411494cc865f2184197440983fe3e0a197c40910be08a44258a99051e048442b92dd1e86218c5e6892f181e318c625859118aa30c425e8a8b1c76441c4f6894d19ce29743a1832f10ed10264258a9910ae10249524a9984520484a1090f727be0ee4957492f893653043974839a01a1962204c85f04520a3c090868129761964712865505c6148c0a28ca5117a4e9a1dcc6810f7a497a171c68129d212bca7390ec84530b8c36286d910be215c1148cf10772318426c8e348773215c1148c0d10be314c36a8c2f097a048467887fb0d8a3124171840725ba1a8c3ad8591254a29f45088ae7077108a609082e3080e215c362885f0db61b6411484d91c6a498a203c9031e690b8e42b86d50d8a4b74351812110be1024a3684d905c630349158c53185e2fe45f192a514fa1eb48378a1510c62e544e494ac85c70484204885f10ae1364a3686d505c6101c42587ad20de20b662a8c3110c620e2203c6db0db2101a385c85719b1139e3cf82a71085102642b86d50d8a4b7442f86d909ba1a8c0908229181a33c46248c53185e318487b87fb097a1d6c2c8918109ce126c20492a515ce3612204c68121ae4cbc56e93a90c72148c06180cd010a32949e0422990ae1b5436292dd0d46217c9b582290cc2212c204422990be215c36a86c525ba4dac1718a9904521d7c3518d850936212c9d18ff51c75101e87b9262877325347648d8485c7215c9b592a48453212c607412782ee178a090c86102420ee4469885f10ae101c11481270e16316a093c6770caa34249bb82e3051e049a171d3770cee392c32a8d09085e0544468892f10021fbc17180110b8601c414590d51f9d1c2e09083b911a652ec8b242298242101c33b86550772234ca5d885f10ae4d8c6c882290b3a0a3c50793c5104a1caa203c85718b604841dc88d32976215c724913b10be1c2c14784070d0646b433f83091a7e553a203c85f02420a3c1dc88d32976215c724886322764ddc32a84070cb11c2e46994bb10ae392489d9377085e23443f7943b217d049e38587ef276e0d1ca63949b0b4620b40a2843900e6120c1f881268e17243c33b8655278a23443858a0e9c97188c8204a8b8eb21d7c60543b990ae316c09083b928e22a2a114cd0902a219dc32a890b1b22168c2ce852f100211041144d919216342433b92b50e3a188c7254a97a8e24a921dcc8570772316a3f8cbcb295a360ca278b9489f71a0442b92a487730ee43408a8a87770c1c0fc82688773218442f8857077213641dd81210cb219543f884fb121a218c203c0b1080e405450793e3152e16fc236830b08e618e40288128880f048432c88571b0a049c0ce949a824f2434a36865911a21fbc1a3949b0b8616f40a28fcf024e101a27dc7f110be215c1dc84d90776048432c865509f640549db8a0f0a8e022c2b785bf0c723644531848500e60c340a488430e5243a26c8c85707723366a3692a48fe3217c42b83b909b2048432c814b09f64d64a028d3f0a3707d439644fb90ae0ee4a3687f0877321841dd81210cb2195442b83b91b2213ec28d90150a8e16fc31c92a51487265495c451b90be048432a865907760ee427d828f293605148c244fb885e33140a581511002290c008851b26350ee654588570776048432c865510be0ee4147928b202a3ff431c854725ba218c05885e300da05240b4828d26462fd466c81f709f53366638869b03e207941018cd9109e320266cc87714aa32a45ef8e61178d178e5348073114e0ad439643b9824252ec1dd86590caa33140a581510772230440083bd2382146c2f143b9877233644534d91920652ea3f8cd8525490eee4308857024219540468a0f29dd0486090885f10ae136436286d91b2219fc2d391ad0d060eec3f882fd1a7e210a6c8c12128da1b1436d86d910ae4a54938812128da))) (q (q (ReplayFast.packedGroup 6 0x36ce4298ba69b3f424c39881ff03ee41642a480729b2345dc8138d5982ee29a2689c5b902d63f3c65294fe823304642f24cd9a6164c2236acc5b2582317436a884f175a1a041fa939f114e12bc7bf92510e5229a49a68fd3029643a236acc5d0daa316a650c38b11851b5636a92c091e300ec62f46d5807625dc340892d0e0648b492a84af24a2523c0a585e2851f2f945f088f117a100ee42b86d500760a3c93b4aff86ae2dda3d9c7b315fe2102573c01326212a2e3b9906e8d8b06040af8fd0851f0a3c36294a68dab00ec147890124ed0a3e42b803b24ee1b54a61828e8dab218442b8a8b10ae2b9c3e386d50076217c03e93db051d31e63bf85a695cf2fd41478c4511f2316a36accd90076326c14788d328ce432a31dcfb7241e419a147c857051d02b69ad80ac8c0b2fcc6039103171d132699a8bbc888318145b485ff16dd0a3e430828e868f06dc172846485235374621428f852200ec147885f00f90a3e01d828f24ed046e486811a851f1104148803b051e1fcc2c7937c85f353b4668428f85221104264885f051e1b54aad429188821b54264803b05220be41a387f90a52328432f863b029638ca148ca8b0882213414842f998f2479c4608ede85231b54264803b15ce1fe4903954b0522054427e808305f23312573c6d5099200ec573954b0a523fc463c4cfd83be08ca678cbc906a62eba66cc903085e0f9445083e1153e0272651d0d11b6531f6154828a98ef0f4c22f4b7f83fa0e2c1904ae782a2110c18986850cb12a5e10987408ba700dc01985d315e91b66a468c608dab215c36a8a2b00761b6493b4a8b807649da385ccdf03f601ca356c6ad21cd1b5601d86d524ed1b6e1ac8c7c8dab1b5442f85c700761b6c426807c8db743dc62d86d9909a1b5601d86d510be13241478c1f183600ec7a18e948dab00ec87b8c1a89cf0f2c65844c98076139c2648cf100761b6436d884d2a9503ae01980ea8993215c01d84c90daa3e4c93b46d5807649dc2649497099243dc36a803b10be01f4426870a917f1ed4876948f0e611c2e26490f70daa00ec42f807d18da306463d803b0d460af436a8c1321ee2f544318beb166a2a9c5de93dd06b221dc52a8ca9000a0ccc19a821101ce03a459b85ce89cf217c35044d996ba53145bf44c990ae110662d803b25810bf6a118c1c83a32a2c603876518a104866218c17180a533c613403b8242074401d86c5121633f201dc1d10e161f8c090885709b2110434191ad1dc600ec4868cd8807711048d681d10e161f8c3418ee31f1e511c17e946d099200ec273808326da1e7407c8de289cf04840e8870b0fc6215c26c8441235a1a0c77184e705fa51b49a2403b899204840e8870b0fc6215c26c8441235a1a0c77184e71f1e511c17e937f28da4a2463b803b26de00fc2dd85b70a11139e2cd852909cd110617e88bf10ae074438587e328da328c573934485fb04840e8870b26fe0bf43418a9685fb22fc0e8870b0fc6218c9bb90f7011204849bf88571c4a19641a284c928c2526c2df82fd029205b4220808499b30c2442048bf8db61b6442b81d128da4ccc38584c910ae04840e884d926fe1f8c45f8cd919c312b49c042fd9dc601cc17e8f1a99b33b8c03982fd10812a5e7718dfa8fe32f8c3f88bf88077048442b915310c6350c9898a97064607e40f9815303a60e8401c803b22292e4602591149533189c82f44d98eee1362385c121095a52dc9c081d1024213ee69f8e2c89931c2c0e8c4c9024212b40e84441864e0c8c0f783a0849f093c26d415580e60ee40aa41d183a22e4454c91ad0d02217c27d84410192338466c4cef80ca4692670d0f727be3812220c4fb17222a6442f91ad0882336614794f298ef4f7c944800e98e3213c7db44fb89f62a665c881d11946389432a86590a462a649c08a8100e631c463b949b010607cc7c14c7783a2215c0a883b9268931c604490f702a92a665c88a9902412e460e88c77172219348d686832966424c7c187fb2a5131be6378c7117612e4663b81d117224e042e193a90a4610240394cbd8f0e47825c8c85717224a92643d3d51c2e2d7a63bcb910db61b640e8885721ee4cca5c8c1d10d02435c5c893a90a4631dc9c08ca526ad31de20394f102ee3f225c8c8bf18f10746090885703a2234c4bb9403227619dc30f86550e2e16645078d9e83a30744264d01f0241074609084ad172213240e8938110be0a3c8c294f3235a19525c8c121095a074409084fb15312b863b894f2953351ec41c44c983a22a6465e885f15c2110609084ad235a19fc0ff83e7152e11042648d4319c2004c2db92f495c3074454c8121095a217c65e86550cb2170c0a88ae100e20f9c22084c929452b863fe854b1f422b760fb8730959b1a0453489d48883110492744c9811a048425684c929e607d413d878725a52a6609081d1095a13ec32c8cc50296445a54bc44302a241d20e8c85703a2316a497c1b706ae2b320e8c121095a1b54351885703a246b4340892f286a50fc43194f30eae1e1c6c38a55000a1d2a497c4fb03a1100627b8f4083a3048425686d519a6170c63b862724de4e0420081d12752217c43191850eae1e1c6c38f1514aa32a46158c4f16e62f1c9338b908e97212c6188b791d5e2f320e8d26f0db604846698627095a4e040e88a810db21d2c21783df19c2) (ReplayFast.packedGroup 6 0x1bec098951d060e0c246f04a539f6e179c0088013001e00fc01c93da84c3179c0088013001e00fc01c875714a602841308fb70ebe1d649ef426194a602843ab85e70022004c007803f0072345c9f1801b0eb61d74a928a130a122174256935f14fe098450d85ef10b648429f1d3e32a4a179c0088013001e00fc3ab80390a161694833850914a6345c25688570d4229fc36f85e90bca48429f1ca530142004c008800f0ec6284c42d92110be217e483384691435294e0088013001e4f8c42c8a52a7c7003c0088013007e179c3ab8865242200e494f85ed0a1212b453f53df95ce54949edc5090a1612b42d28a7f0bfe419a9eac0110026003c01f8039253e2bdc2d287770a154f367a489211f9e0e2444653c78bce16f29e2c083010e021447088ed242e29949dbc7bf13c116ae67482f1010e020c04284ad278a484400d9067278e16ac03780710f921b8471b87310eae1e1c3c180a11f263ee41008fb7167e3b6c4ea88f515ee1a9404f89e506da4edc43b8a7514aa414c6548e6325eb218c53545aba78e021c0418085095a00fc01c85ab25ea141c31287711f2614b499287b50e624534a9553c7810e020c04284ad1cde53cc3e587830e623edc0ff8d9ca78b4004308869325e933a630f8ce8a783407c4f153b79a92213453f82390106021c04285f3235621dc42595250eb229941788ae6a76b004c007801114d62cfc68b803d005622c420587cf069238bc43380a10fa22b9c3d6879b222614b47f3873100de1e040ab820106360efa9d7c06d04fe45ba717c7b91c5d4e9e00780130022238446f88d5273f027c8338a651a8e4c929b8c40b1d0e09fc9b880730a46424c3cd5371881601bc9c6926d26e14dfe4258fb6a6df01649b5c8692421389e7db809f06b200ec90b841920ce239c4bb8681125a1efc45383c708c206dc50d92411b3919362de864d0931384e9828c4b0a2a384a41ec6290096131c1cb8ddf011602248b4883d1c4e33f667e8268a4cf30c49829266a69b2ecc4748baea68b188c68a4e9b88163a6a924d2490b814cee8ff847ca66b214461f5213870a464a7bdc0d122713c961fa87bf123222826d3c553064e4d6c2dd869884bb216c42e8f49039a4f34839808b04b9136679284d91b4e17bc5c38c191ef630726d3cb711b4e2d72792cb8918523dec61644d99c3613645b88da79ef62dd238bcbcf1866308c5bd8bfd17ce17bca6241cfa2d2022c79287170e3e05d40e7457f90b6216431587830b4a24746d38a9b011a0e248a492130afe142a24ac06502f61cc42a9849526675064039531b967a00ec5ac53118d561a945e7803b17814c1e36d92f78c0e21da8b3c7d10eb6459a975c5551a314b4e35a8e1ea583523ca7e52b5834604c2957c77d2341459e8b38cf2a557154c34e503d8c4240f2273c3cd09cd4a5663586a7187d499e9338b78a5172fc45e18b6f1b062f6a933cbfb24ce2f32788cf1118d54a266138c310cce3092933cc6b2536499a938d4870ac1499ea438516a0872de45cb8c4b17f62f3461f8c0f186206dc88b804301ca410a709cb7917f62f346108c6b187e06dc30086a71c2636c292fd4c5177a06dca628bcf1782239c4c092558cc6384a7facff509d944061e183bd033a44027cdc40b077a20467cd88112769493e5e888db17c948ae5b58c271bae2fb2907cc3111b62fb2903c08d0619478e1e78894a3c3050499d51a990a62e828d2cc6b279222c25a7d075169e0efa8bbc6c30b321c5a7b9c68b29ad29b65368a19173e0cac77b88b10cce192409a884b10a22fe45f58f7322ee0f1c8a98895095e1e94395517786563bdc45a916588160efa718c517083238c453a512fa25e2f0a8a1ce81276a22ca897cb9b16c22ee44488bb6a2472ea45f88bc30832408a88dd3bd00e5445e07285f50051441631493068f7b228c3de8e6c9af308e486e446783fe01ca1e9d4c5179d0bc63df8e2c81770f4c3c7836308ce35e4178831918ca02ec61186252abe244483c44bb896e12ec64b50f78cd25342874d2dd24823502873d143183d376e6238c431bb6313228ac515187e312c3318c20a17f228444f83ed1cd94196847916b20bf01948f15041a122033c44d8ce51fe312a42e24eed97ce2f5c5db8bdb173a3bb45b14fd188be1184173940a9f43068c36e4e89899a128428346e180e629a474446dd8dba00ec370424d838e09327c9c03b076d3c6e3c38f1a842b243410a4f8f85be08ca78dc39123253b263b8872a9d2b15d42c0871e9c9b12b45834e3b87123c6271ac7831c67189478244f981a20e3c31491a902650b56424872b011a0b5427c883e90931cac766884909f313e47b24e259222002266bc355041a335c6ea4e178dca30cc79590aa9bf70fd448a88a0959b244c450889f0d1e339252dc78f2a7903be37280ef125a3e8a077c6e50b8e03bc3408fe891732f3c5f38bb50b8e0f24206885514b6308c469897686532f3c5fe8b7b06ae06dc07286e5224631949cd8acd1bf62f9c6c188b91b9202d44ee91d708c22e641e3838d03fa0ca26fdd12318ca2dec0db83eb19361a04a4588a71bf638141c6888917323ff48eb80b513ba25f40874e058646455406882b700e537ee64d83eb0d02229c3dd8c5e959b102c7cd8d2f1936052c5664b438dca171c6208f2b0cce37fa52dcbb516862dec6e489dd14b5)) (q (ReplayFast.packedGroup 6 0x329c00e8fb7013e23840e980130022003c01c803d197629d453d8d49129634741ac8419109a21dc4278a7f0eae27f40fe8d7104c60d1c50d4d1d803a3edc3de88ab002600440078a6b198e113c42789fd07d654ba663c01d1f6e0dd46ce4cbb803a3edc04f88e11161329e00e8fb7013e238445580130022003c35186ab0d4e48444f18869226a11441308a65194e388c4f2928d2649329e00e8fb70dca004c008800f14f6252c4268e2714fd2d1e65288a695a323d46b147bd803a3edc3de8d9c941339b445447bd8022003c009801d1f6e3b6c931477986161e3474846ff84c22d1a17dd3250ef23e42130d37f003b004c008800f04c2006c00e885705f6485a1bfccb70f790bee47188e511ae4e7a00ec857242e0dfc04f885d226a1064008800f0026098400d801d1f720d5417d401d803a27f41bf8261002600440078039071a1e14902401d803a419c37f8913268d1bfe008800f00261bfc1bf809f14123ee41b08857242e0dfc04f84191f720044007801304c2006c17dc85905f60282505c20d1f3d282642b9217003a419c008800f0026098400d885d226a216405087d11412286c3c295429413215c90b837f013e106442d9211003a419c0e980130022003c072890910a6271c6e48a6512ce29d450f8c9d13c64c9465d89e48d0f28243a2437f90ae1a1c00e90671242216c9088011001e004c0e9921714163d244468a1b06960e4c1bf83891f7244d44fe80e510b20284812820d2a4a0cdc4e3896710aa287c9e08a7e9427287c35a8f529417216450587832a49282e0509217003a419c42d92110022003c00982610036074c50592d32582278a505c0a110b64844008800f0026098400d81d314151a1e0088013001e0074833862114fe4c946a3868694171a849698b3e8a13217c050401d90ae0044007801304c2006c90b885901421f4442d86e5242e003c008801304c21424a9288590142484435581d3007e00e400e88b10eae29d4a2f82390c62217450d8da32269007642d9211242e1aac4588a751b8a00724d2c6810772085a00ec85b242253b43558011001e004c0e989cd003a22c47d38a75047217443a08cd10dff2174535450990b64844008800f0026098400d885901421d6c42b92170fa24d4a130c85b002600440078261134a54943c48039007e1894284426190ba44d490880110026003c01f8039134a549413086ff013e419c53f8a130c62282c50d4a138022004c0078a7f007e00e44d2952504c2419c3c486ff013e217489a81d30a1621642c286a110ae2cfc90b866311ce2b446d84a0ba172215c90b49a58dfe21740098011001e00e4653885b134a286c3148a0b142611a46634a0b994e269450d8629001e0044009885b2422216405084bd10ba44d437f809f10ae485c20c820d269239644f28a39139219b44fe8c8b095e43124d2c8590142216c908885d226a45cc42b9217194e1bfc04f885d226a074c0098011001e03944d28a651222282c59f86b5143e531411c89e514ea45046d89066934b1e2c42b9217194e1bfc04f885d226a49c4833891d0c4222341c689a4998f0e5c6ef4ca789c20044009800f14fe1bfc65389fd0efa54f4343877d12221efc39584b10a9a01c4a4246ff90ae1df437f8cc72a491bfe0098011001e1bfc4fe8389123e223476d8b470c4a53ea663c03d00260044007803915ee1bfc4fe885b24220e2448f888d10b2028490b8fb910ba44d40e98763097a35fc51b8967231e278c12986290c42286c9d0906695ef1e2c68e46ff994e28ec9a342618c562bda0e9c26110ba074c7a88a1b198e2b9c00780110026098442d92110072555483995250be2419a0e9c00f0022004c2f382610dfe216c9088cc715ce00fc01c81d320ce17c4a9287890a1312b428441d384c2074c7a88a1b071e27f4007801100261bfc6638ae7123a48a44298a651c571a2c52c41d39ea2286c6638ae70dfe179c0098011001e00e468b8131025e38ac0b88a6503a6245c3458a5924513d466638ae7001e004400985e704c2216c908803f007217e42fa952515ee419a715c6ff0bce004c008800f0072345c09780cf1349331e663952504c2004c008800f0072217442c885710b644d40509217242212f42f885f920ce286c839809f11ca106473b4cc784c238d437f4a539b92277423246ff84c2179c0088013001e00fc01c8d17007a29fc52992110bd217ac2f790672a4a286c57b801b0dfe04c4a1281a9039a21746638859013e44d435088571f720bcc59f921706aa1ad447284190a2e3d4423246ff8022003c009826114fe294c90885ef0dfd373635a8dcc95ef1e248404a5390b6098237fca1b071e45f237dc0cd039204aa130cfb70022003c00986fb003609842f386ff283e219443486a30142218489a92170fa2212c427884d22b629944fe8a7f14ea16ac6e295251baa183450991d514351bfe7db8011001e004c908929f15ee17b42fd8a7f1436367452994608df73edc0088013001e43047db85e70df621949ea46fb8df63edc2f380130022003c7c986ff15ee507c43086de8dff1bfc50d860d0efe549237fc6ff14a71a2c93146ff8bce38aa37dcfb70bce0044009800f0072345c5299525253e180c303860d283e219453f906714361b2c43486fb0dfe38ae8b58d9c8dff1bfc71546fb8b7a170491686ff218e) (ReplayFast.packedGroup 6 0xfac01f801a81ab00f44ea801b07d629a43e480d11c0a2ab444487290b8902b62aa85bc814321ec997409f8b7a16fc2aa87fc807b006c00e83eb112e00e486d803d1cde0aa4686403d815a0aa401e8179007f21f4191403d81aa01cc1918553110e1caa01cc681193500761f5838f211e0c841918c9b0196030401c82a900e600744508557114500761f5838f0646032c8478c9b018200e419081e10552245447e885d007a02241458ca5003a01cc04589110a4236f43cd403d82ae516c22883be803b021c0428083003900e61f591c922b900be5128a2313262634815401b87d62284451827114d21f2c0b7935b03ee0fda009c1b70c121be2007c00f242e00bc284400f803a3edc9d3801d1f6e498c1c088ab005e028400d8fb9003a3edc0088013001e11541b6803f14aa263401c93250f6a00f43e7886710ca1e7422892110056278c45f86bb24da03e201ec02f014200747db801b1f720db401f8a55131a004c008800f007900fe00d8fb9003a3edc0e980130022003c4fc9525109a16ac53f403d916600e620c886714d500be00d8fb9003a3edc0e980130022003c39a876106fe485c3de809f06da238443b8a55131a31c4535802f082627944349211007244644f1803d194e419c1308a650dfe201454a403d807200747db801b1f721ef404f836d0ec2074c1bf921711c2384443b40398026003c0088c7114d600bc3de809f06fe485c20989e510d2484400e8fb700363ee41b6876103a6238443b8a55131a22bc99293b5007a004c007801118e229ac017840b1a2e1ef404f837f242e104c4f293250f9e1f445738ab11d0e006c22c88690692007401c925b00de4fb49c6926d25fe2d3c8a583130cba0e8c0b986dd0f2e4c64095402f8026003c0088c7114d600747db801b1f721ef404f836d0ec2074c1bf921711c221dc52a898d0e6a00fc01c89ff26de2b9c8338cc7242200ac4f183b7005e12f40aa402f8e6a0dfc00e800f0022004c7db801b1f721ef404f836d0ec2074c90b88e110ee29544c689ff18e229ac9b78cc7242200ac4f183b720ce2b9c01f8039005e0556a928803218100be1bf9217003a3edc00d8fb90f7a027c1b6876103a6238443b8a55131a22cc3ee856b00260044007802f139a22d44ff8c7114d64dbc66392110d7a4c9401589e320ce1a8c52e894d0072345c6498a1b109a29fc684867727ca188c32a89fd0df6148c429815514c9331e009800f002231c44348a6a9927010c0c74c71803a3edc00d8fb90f7a027c1b6876103a60dfc90b88e110ee2954654820d1a152cfe1ae8f4c9007187c840437f803a3edc0098011001e0dfc860463b8f6a3f921bfc01d1f6e0dfc931444f841a297466687610e810dfe31d8013001e00441bf801b1f7200747db876103a6113c04f836d10ee295400285ab2a4a00ec59f890120ce46ac43092108c77348c992444f880e4c921bfc37f07031ef404f437f803a3edc0098011001e115447688f70c76299457393c507021a2c9be401b86fe200c0088013001e113c53f801b242e00747db81d313fa07f463891351926217c4308d710142484450d80e5197646eca924cbb8ebe35bc6df4c938f7a0e02638c01b10c6485a401c01b242e1ef404f801d1f6e004c008800f06b24bd2188c2b30621113e00e884d1f6d0e0604f801d1f6e004c008800f11da18ec47b8a6519f62b9a1bfc01d18e10bee1bf90be803700747db9263070229544c688ab0f7a027c0098011001e113c53582fb0036200c20989e510d2219c90880a1100a1f4465d86b513c62a569b8932490070044007801305f6006c2278a6b070229544c6801d1f6e1ef404f88e110ce354c05042fb870229544c6834720ce00747db87bd013e23840098011001e1bfc64982fa8dff104c8a089e485f70d1c8338013001e00442278a6b070229844a58a55131a00747db87bd013e238445582fb264a1ebc67d89fd06ca200c59f802b26d5113e1a39067003a3edc3de844f01421bfc5738cfb1b39200e48b867b076e22a442083c715291bfe04f8419003a3edc1ac81d313fd113e3de88ab065611441c08a55131a0d1c83382fb0ee6113a35dc7bb2131113e00e8fb7013e238445580110026003c01f803d0eaa1f3c40188651c4632ec90889e50d461ad476f950b13c50bee0088013001e00fc01e82fa870300747db87bd013e238445581d300260044007884b14ca113c1ac88770702213c3ab89fd03fa43b44038fe11005113e0088013001e00747db87bd013e23840e9884b14ca0d1c83388ab007229ac663844f10ce21a405091412422006c9028f930f0e2cfc969952487030044009800f003a3edc0e9884b14ca00fc01e86ba868f00747db87bd013e23840e980110026003c01f803d068e1f3c1c0884b14ca34741ac86bb909a21dc53f87570eaa16ac050875f2a490e0652a898d003a3edc45587bd013e23846bf9053068e1bfc52f8e09000a1b940e980130022003c4e6802f1a2e00f428b88b514d6102c20e841b069221a4433838124221b740508a1b0d761f440db932512c214f437b8edf140216548f391ab167d35fe3de83470dfe29544c687cf003a3edc04f88e11156004c008800f007200f435586a7115e48444f1936f10ca0edc22880a10fa24c9457387af0f361e74291926d051203e41538262868f00747db92630f7a)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x198c62040ef9be2151c2f140bb8f1e296c5da824905ee308c42d885d0c4a557c488891509be216405d804b1bbe022c300907f0b7902ee17b8c230c4a1e3c42c8a5b176a557c48a8bfd12223194469885d179e216c6198249189a2dec05d80ef1171137e52d8300817731340db8c3301ca17d41a68b151596310479591171bfe283450a82390cd2042c4e4894b144e418c87a80bb2a010bde2d88a5b27310756318804b0f1e4b2c17b801703aa022c26f945e8493244c315955e816f244c47e8c170d4e308a024c85b005f326c34b8049113623f44698249003a198479580b724fe4e64323885517d6305c60a802f16d1191e93f8b5f17522e9c5cf802f836e00bc37940b799361a5c02488fd1e5624444698249003a198405b8ba3175e2ea45d38b9f174a2ed42f486471b6244645cd88671f49191e53a8a79047238242e890970de6036c5a98ba0833b0f0c1de819d08a1180675d9168816f217405b413d8fa2446205bc39719361a5c02488fd1e56244446982490cc221545f58c17182a30745de8c131846306c6d88e3114e629e406d89931c12191484b850f17fe48fc3c7804b0c620bdc09781710dc1012664d8697003a01249d2804919361a5c00e824910b6217405b94df19361a5c00e94151b1a326c34b801d10aa2d7c85c80b990ae2ed205bc04919361a5c00e82490c0219ac42d878b10ba131c42c85b310ae3afc05b8bcf177e4fdc47383810e8d02de05b838118bd02de05b8381187102de6d88a75047221547a68baa8093326c3308697003a0924300866b10b61e2c42e8235074a2e8c5f58c17182a2ef402484c710b2215c9f88c23047229d46d8404998260d3460b8b3515e249fc5b48ead1b4606dc70d8a0d142a08e4aaf899312da27245138635125e044c05c90f520c61bc427080b70092253c4c28961027a15743234ebf87022fd2335c66b19361a5c00e885511771e1445bc381175919ae42c8c9b0c0209245f593690cd630743308c1910b62ffc60a8c17182616cc8648de714f919ae60b8661098e217442d8b6924fe2ef46ff8c128c03326c4368601182e305435386a5199e308a300c8570c01187647d861c8c03326c34b801d0c024bea30ec5910025180664d8697003a187435393a48493326c34b801d0492180430ec855174d180664d8697003a09249d28c9b0d2e007412489151d7e155c1f291ed085e180435392fa8c0309243358c9b0cc21a5c00e891510b23afc2ab83e523da102c217842907261a640ba84870616180453a88bb25f51806300823910aa53846d18bb5175e3e9472f8ba511c622dc30e8a79174238247b8466b8492326c34b801d0cd621545af466b8492326c34b801d122a216475f855707ca47b4205842f07261a640ba8487061619ac263885b1e563d4453a8f77117722ec138934e9ea3007411c88551e9b2e84a678ba49db71a0c3504eab877e0f84713c16f00e538463108d6f0b7e3454702c0c70105378e1f283bc9b7f469462a4dbd850e0f0a6dacbc31dea2f6a6cec923293d1ef621c84370f7932f62568cbc9aff48646178b770bf230326a9cd5316ee34342f39233181a219482a4d6fa18e480a6a9cd0d0bce48cc43292189a631cb439581ff1a3b12bc0394d1781a21a342df4d0d90ca36d2220c44126a133f63b99192998f10b41de4cc58fea1fde3fb800e994f10b40074c7187e6032c81d4bc598d230bc5098c3c95cf2f043318bc2810b021c2aa8e288107020c0424087870a3c644ca911a810b021c042800e955b31a45bb8c3d17962f8c61786b51d563bd22a2c5450f352a560a2865c95031ec42d1883e94ff03442e14a6b81120a248e2842d09051fb63c5862910ba013c67e82668fd71fb43f5800e94cb1ad461f4a1b97ba2fcc5e28d8316e127f64298c62854f0a9c18749e59b9600aa4f1c61f19a527361018f9e8d97242c36588d0935f274c4fc49ada05a41aa49ac0e5198236e450f49338f7e1172115c1df045522be06788898c4640a2443c02b19ee287a1d3c6b5074e00aa401d1ad29111bfe0198035066e2b8a37dc68b11450b3645882cd116919c61c88d308b5717cc37942c7935a24d409d82c68a131e1c541449d8d6a4efa22ccd47178d111e85f8a690d220fbc45143b78712248444643a39156241caaf43818f6a0dfe44f872b0627154c4a240d5888e003a034c8a30d223b8201fc0cd207d00f60468450803b01a439a8261007a005c00a801b122223f448a8913003a0fac94e80d5009a216c01f945b077e0c4c7e487b510ba21e443d84510e56022c83f8d1e807f006c1f5803d015e00fa189c3eb07860fdc036831280d3216c034431380e20ab434c89d480d301a442c8c2880d3006c48a80d500d20b5e42c8bf281ab00f400d83eb0192378c19181ff111239bc2df406987d6007400d891311fa00f41308f2b05ae028c48888d3074a01a41919515077e102c06a42d790b2315a130c03d002e005400d88fd122a326c01c8cc512662a0416b8f7e81ab217493f80d5186a2dbc5e18eab0055035606a8b6d182a42e45e041d38bea37fa06ac02b14ea29cc53c8239132638242e785d101aa3ab460c815590ce2ef206ac6710cc636a47cb86490c8a1bcc2af813d091e06dc4c48b75135e432424e406990fa006a01ec155007a27543e587b507d6035400d801d2a2a0fdc43e806882ab) (ReplayFast.packedGroup 6 0xbc9be857f183a270c60b88f515162e1c3b38b431d9213cc43b835d02a92d0e2bf8c1d005e4df476c86ed17d6270c5458b870ece0fd460b88f510da228445389030aa6308c5a18771160601cc54f817902de305496686a7177a492c547835d1a1a11c443b8d2f14aa34f45ea4b438cc21d9c60b88f5284613cc4338bbd06ba21dc52f8e09213a219460946ed8dda217c61146ed88aa15fc60e802f1386305c47a886d1db24df4455892d003654245ea8c150826267453a8a7714f63524720894b1b9a2d0c47a876706da0bcc49b88770dda11926cfc01b0f6a3efc138800902f6367a6e6d5090f9e306c3da879b1f7e09c42a48f56938715fc60e802f1db24df44e18773170e37341e383eb07ea0fec1fe8bd517d639b453488f7204e308c209923913b627644c1898d0756388c13587cf22de306a6e6c02f13861dcc5c387710eae15fc60e8ed926fa2a245f5836d11ee2d4c4808c2313ca229c33d8e6d0d2230540ff87311a3e005c9c58865177a304c20c93431b1b1dd40154b539142228c3e58e6c9387270c5a1cb87005e4df476c8957151503160628082938700bc76c937d160639b44e18beb163f351c60d4b038f964f824e1c9c313cb00bc4ab8ed8938715fc0178ed926fa1cac81389d518461b3e5ea86cf11df3f2460d46cf8826307401788f71db24df41e38ce52472151c4ed89d9130626341d58e2304d61f3c3cf8c1a8aff00bc76c937d0eda1efc4998a630afe245c73688a907ea33942c5cd61290915fe017886d26fa1db476c87bf0e5a07dc4998b870e56298c60b857f17d60db442f886510ce308c6098c6d13862ef43558a751b9208e46a4918b1a16173c2c580db040612cc5ff875509421b843f591e10105162e47c876b260d15fe017937d1e4a3b62281c6cf16a500be60f802f18350be62c086dc80932e1c5de91891e5100be024932d005e0be44ca8beb22a62f54610906d170e215c42d885910ba308c4088c130d4230645de88db182a279473142f980924cb494e82f90092162c28187830c56215c611932d10ba2ef41db938917d6326c60a885b10b215fc6098c19183a46246e64891a90e22ca2c5c049265a00bc1c784c908ce0c82281c049265a4a746c642f980924cb417c81fd005e07fc03984c916d22e1c60b8c9b182a216460c885d23122ef41ad885b177a2da46098b031b72445a264c38f23d50be617c83798f5a3d3a17ccc1d05f213245ea42f9982e0124996802f1d9643148aa8d4317d62da4a8a834b06f20e341df8bbd170e102c8eb89dd1b920cd465f82f91d591326024932d06420de41c484c8861f120424382d3061d13266108beb079e2ef44778c1d071a0e3c5c38b1f1e6e0be64328c188093012401782538f6a09c444f817b00e60ad424a8ff8809323f44888c23183a3b1c3da88fd009202de42c825280930be43ab8b4311fa308c48988d3005e305405b88b1099243b439588910942444c024808d0af63db217cc91517d623f461188d305f200745ea8e23099329cc4c9802f26ae198400e8b430f0643b47a1952b182a143c05b864485f3244c60b8911183a140c2c58b43122a2fac47e8c2311a600bc5538b350f0643b439584a100922f542098e2314ea216c42c885d1b9237146098c19177a132417c87408093224464d91c10a5a3f242bd80490e0d140e48a8beb1222307447e8c231226234c0178dff1746216428148918f4254ac56991c100923f22281cb431226305c48a8beb1222307447e8c2311a600bc3508c19182a02dc4588a7514ee29e453d8dc51c8238244a58741103a080c17282f3170e140c5b488911dfa2f543308e45a3823f226ffcc17003a33949ab8bd50cc2388c53b8a791c82382440e82f3170e216c609909d24fe2164a4a86a10d312d0e42c8b429b8f37cc7114b4392222ffc60e88fd1846234c3508c19182a1f443ad892f1d3100be42c86a1183230546e38dff17fe215c42d8c23182600bc4698911122630742d992d2805f2d0c42b8c2310b21a8460a885b18261ad442e8dff1b8e1eec038889f19aa2284736802f0f420f1c9f88bd51e3a09ac506898307552d0e42b8c231bfe371c42c86a1182a30645c38b431c8a3d363dd889f1d7f33542a9863a9c8b2ffc3b188d31222245448980b7183a0bf45f582f30fa2391275dcdf31161385e804861c9bff371c038806f1bbd25465f58b8705e62a9c59a8bbd23124f7473183551e6e27146e483cb079a34844ee8cb1048a475c4a84ddf8f061b826e3c7b71b8e12ac3c1872a9b8f4cb43db91111b1b21645a14b538da2003a5a1c05117fe2e1c3508c151832215c42d885d1846304c5de9189097a1ad48128e5916d228dc51c838f12ce27248c785d727e2179c06d8131039a3ca45f54acb8d4e19144b488b0925f33cc6e39118824f24bc56583170e5612bc4298c6b14b61a047fe81271f912b2e497872b0e5a12bc25381fb03e201cc04180c70b7e1a5483c4a5b8e561cb4a958ad3130b444c2bd879c925f214c7bb8c6a917323cc2fa8b42814b044c08a80a50179053e41f88410b3a444c0a7879e8f1f1f943f3800e8e8f394c7e9403d811600f238bc79d0af61e8234bc79d0f46152c296466b8aa61702318c43b22111806066817b0b7d137e314838f019e04ba194c8090dca2ff49cd910285ef30cc00e86e50e2e0ca479542499c2e)) (q (ReplayFast.packedGroup 6 0x17f60248851109a319c42c8c55181e17f4469891d123e2414625885d265601244288bfb109a319c9bc841910b60ea461845fd80922144607932d109a319c42c8c550d421df442e937909e62de4027935f172e409442d8c3089e7216ca9d8c3110ae41b479594cf097a2e5c9ff8a1082ab05540248855109a2ec4488877d116d0b1616a82af061905563df81550efa38943954155809221340aa81fd172a13cc62d8f250092213467d8c491b3e3f9c47f876d1f261dfc7598c6918a630f48738c0d0a1e0b1435385fd0c8a286411c918f0b1f21a461744f382aa07fc0fe8049109a1c9c2c78c5325861f84279458f809221343df8f2502aa07fc39386ed03fa2e5467d8c49058a4b0c39381ff03fa1efc27987e50b1e3d0c889952a8b1f0fac4ea9429077e154c71344f39e4a1efc7738c910f364d5c68f8a9f222602342cd830d10850b1639a8c6917f22f2c10683551a16372453a8c5b1b6230f4754858e82ab01244268155058a1efc712877f05f90b16024884d0f7e0554712933f058a0bf68768c5a858b012442687bf02aa38940048eb318b505563df8049109a36dc7e38c5a80930554017886d1db24df402487571f2630543678c1705fa308c35388df0d320fac1fa8bd517d63fb453a8d49058a30743c0877f170e13cc8cc42c582aa00bc43680491f2630549be8ed90d320fac5ea82fd18460fd45f58413078e1b3c60b86a711be3fb45398983075a04ec09c83ab14f6252c53a8dc50eae30645538b3515e21f4491c873f0e822e1c16281db0f0e12ec5ff46998d9e305c01782fd1846237c0aa886d00923e4c60a86a70eae306476c937d0d3230743e888b114ea29cc6e289930e82255c49688ef17aa3a2c8c489d7026a53ac4a8c6610c9123be017886d0d320bf43678ed90092055460c8757184630743e88c1711be3e4c60a86a7116229d46e287410e7e29e47048a7313262a9c59a8c1b1f92198432486451bca04e409d8565091e2ffc5998787170d1a6601786cf009221b43bf84f317fe1e045c38c1705fa308c46f81551f26305476c937d1e4a51745f5866106da27e452b8a55132626344ce902b17a90bf6024802f1db24df417e895711fe0bf43678c17005e01243ab8ed926fa307447a895117d61a640fe865b0f0e0c846398bff09e60e2c43b8b6914be382430e866111dd1a66017937d1db221b40aa80490d9e0bf44a88beb183a3e4c60c8b870f22218c5de918905e6270c45389e50d3212ac2a48731183a0bcc3ab81e71a06335a4f2c02f06ba01243ab815518323b649be935b02de079c11f89a31952398c65f8bd5081634ba4e1c7c914d21c94a4949579142228c534872526b525464818d9f18350bf60178ed90d9e305c024815518324df41e383eb07ea0ff46728bd517d629a447c82fd0f9e255c60e8c1b0f36151c7e381fd170e3cdc4a8495797d61e044f088ff170e153c42282e5159225464318bbc85fb00bc3678c171db24df41fa8beb11f201243ab8155183225445ff84f305fa1e045c3836d13f22974666874110c6462217ec02f0d9e25442798bff182e3b649be83f517d623e4672853107d62f541e3815510da01247c98c150eae30645538b3515e2307417e8863177a4f741ac887714ae29744c18e41199a0eb414f873f1d4612dc6564951805e1b3c60b8ed926fa0fd45f588f919ca14c41f58bd500921d5c0aa8c1909c21e1c3bf8c1d10c62542367c02f1db24df43678315862a0fec1fe8a690afd1b3e0aa802f10da01247c98c150eae306476c937d154e2cd45788c2312ae1b3c1e383eb07ea2f545f5841311c222cc53a8a7314f637144c1894b0e821cfc1d683ab027604e416281db09762ffc3c3877f170e48e460e46cf93ca00bc76c88a1005e4df40248ed90d9e270c5f58a09064e0c841bb951502aa30646118917183a0ddc1a5833d10d20efc6ba8bd5082627fa504c02f26fa3b640ff8e6d11dd270e48d837306421c940ff8a088d9f00bc9be8ed902aa30644ab8c23163e1b3a4abcc230fa233ec60e46cf977a2fac20c802f11c231cc024875702aa30649be8f9f1166462453a81fd0f0e35241908877071632aa024c02f1db2255c024431592022d4a024c31517d6055460c802f1db24df4581906f0e562e1c3b086cf0dda308c4e18c1715422f541f589d50cc22a7c2a98c1500e61a9c0bc816f0ffe0c8c6978b6908160ddc4cf8dcb00912a860178ed926fa2c0c39681f70e560e9460d8f431eb254ac53884a10a5a15ec0468aa09387245c73694851152168c67246cf805e4df48378b870e563b6458183151386308c5f5802f1db24df44368009125a39b44ea86ce93870c545f5802f26fa41bc5c38c1d05e60db40aa8c190ec21cb40f389c310c62ef48c49533197d270e0178ed926fa2c0c8378b870e5a079c18a886308162fac60e82f3005e055460c87611db24df45de93dd19ae2f543e78c1b07d627541df8ee71c4d1bb66c789e111fe33942a9854f0e6607f4a42457f9cda409a220cda7114d0c56017886d26fa3b640aa8c1913ca3c9460e83f51142240c61187d111a631ec4538a89182e2c0c837872b153e2e1c2a98c1524961a9c5b4844122b60dc43ba4155805e3b644ab8155005e2d0c7648bff1db24df43768beb07ea15fc60e89c3182e297c70488a1114e240c3308315184637943538c1482ab) (ReplayFast.packedGroup 6 0x49dc42a8bb113aa2a7c61e86a70cc2006c469813502de192403989930a9229cc45884c78f9e0202078c049109a02dc0788c5a84df0fd409fc91b115103c6024884d016e21545d89277062a31a40aa87b51b3e351c4698bf901e23f2433d86911cda1a3c61e829303fe2c0c7c18757027e118c5f1826f172a1e1c25880172505118e97e93af0af6444a137c15505e6012442680b715862d4442884130bfa29cc53b89831c82366c40e853f0f5628fc4ae83cd026e0eb209fc7cf0fa22b646298771267d03c605b8049109a49dc6a38bf910aa2ec46cf88d3062a31a40aa83c707d60ff45f1841301e22ddc09f8b9505e60dac22f89db13b2260c4c683ab1c4609ac3e78cb4827f012442680b710aa2ec493b83eb17c6104c1e387b502aa07f4545906f1f8e314c3c3846281e302dc024884d24ee351c5fc885517620c5463483eb17c6104c6cf889b07fa0f1c46987b502aa03c409f8bcb04de2e540fe838b06f63f1c6298463a67e1f443d085fd04d64ec2137c3c705e642d47e589d904d6263465a87cf1c4504fe05b8049109a04fc129c86718a504fe024884d10aa02dc5d8927707d6055418a8c691b3e234c6a38bf9113603c46068be3082639dc25e858e81e30fac5f1841319ca0ff41fd83c70f6a18b437084ab0b3e32843b88fc70ab22e5462981f706360c7c29082f31e6e1f440418bcb0bfa03c453d812d129606a423140b9875a0eac7d4813f1312262c49c826f127d02de42d80b7265a05540248855174a02e45af85ef04a62df426c8ba909e6131c05d88d3122a23f45cf8bb505e606dc28a894b1936475c56a8ba708260f1c33186471739145651786f30cc6326c5d344f3974a3cc4355803b1769136605b932d04a6244c05d84c78092215405b8bac893b03941ad8da31b723d1a129c04910aa02dc12988bb2659094e0248855016e2e9405c8b5f0bde4cb40aa880911a6245448988fd173e2ea45da81b721721aac5cd88670d423e945d39255116102e605b932d0092215405c8b7d0f0a0b5c5d488bb11fa2ed442c825285af244caa14253809221545d286a1174e1ad40aa88091f4a2eac1cb932d0dca17a44718a131c3e036ca8381d5122a131a05cc04910aa02dc05c929681773d3412940b98092215405b80b902aa02dc0248855174a02eca838769101221645d586a11f4a12745d340bb816e012442a878310ae2ed442c823502aa012442a8bab0eba012442a86a1174e2eac195815510123e9435a8f55199a29dc458908911c62e7c7a48ba8816f0554404804910a202ec16b906d172e02dc1c7951110b62164aa4885711a630c462a86a126564f243ae8c3f1df6446205bc85b017601244288b7918621364024885101762fec2f7885d10ae4de49958e1b0d6a02dc61f44d9817601244288b7905ae0e2426c89211535136605d8857265601244288c310bde0554404927d10b2217462a86a126f24f2461f80e514250b5e42c804910a202ec42d8c3105ae303c62a86a109b221749bc84f316f2013c812935f172d136602488510d4230fc62a85eb02aa234c969932b120e312c28a86a521550b5e024885101761dbc3c28b9718aa303c42d8c310bd612f416b8a11199a3964a9f42d7809221443508c3f1d9e215c99540bb90b602ea0e7c9690c8902ee42e84d9039e181405d41cf871e0fd419180cb14d237ea05dc4d9099202ec45581cf02aa20249cd8bed17e20b5c5f444c98f06132216bc0490bd21aac0aa8e1f05ad181605d88ab003a20440e7815510124e6c02488590d424a647958a7514f2372411c8e090c0a1e0c3c285b327260484a5294131ba6198c5c58e63186d18160e780bb11560554404939b003a204494c8a771c8229d411c8dc90d423cac26c86cf09923d64090934f20da055440492cf282618144b18c2a8d9f16cc264cb031bbe0ff426444d990b202ec3678155003a073c93f88b711de1aac45588092736204402c8a7504722ae437586a124be2d8483684d891df22ac408880927364a2c6e48a7510b24a6245bc1cf0176007448a939d1b3e31144558f2b24fe05544718a1726411b3e5df88b7122a1b3a45bc01d17ae02ec20f8155039e309c471927f1156202402488590d424a647958c2514f2198c704922a8d9f367c61540bb90b202ea1bdc1fd151629a444c91308177073c0aa804910ba02ec6cf82f790ae317a124c1a50db902ee350801d1012234c48a88fd189a4a3c62b824905ee30443c180bb06f62c0c1e384c91bbd136658b84d88bfb239471141cf92262b345a983fd14d105560248851109a21540aa8c61175e318c2fe8c471226073a2fec04902aa213463085fd19361b3a421c85b18591b3e61d86a70d33215c63245fd82aa01244288c6310aa2ebc4268c61003a2f842fe88d3122a23f45fb8c651fda29d46e4885d10b241b4a2b45fd809221540aa8baf10a2318c0e7cd9f18b105560248851109a0554633932d10b21df42fe8699123a216c54d85a50c5654ec1c49149039d1a662fe804910a24cb44268c6710b21a8461f8c5518961a649bc86cf10b655548368c3116f22e5c072911706b6083474746cf809221444268c6710ae1b3a376c0e51d1e445a367c04910a22fec34c9379189617f4996884d18ce21643508c3f18aa1df49958e131b6229d48368dc914e24314419469980922144426885d18cd))) (q (q (ReplayFast.packedGroup 6 0x1a84068903c87471ee43db87fd207a326a093c2831fc5035e3dc91cb2126196435186c110ba21643509479207a424c0b887b923964f3c006803b0f6e1ed43d680d71fd2188496085a90e422164469892101da204487d8221102229d44298dc9157903b60938bb4801b1ee4849814b001a13e464d91ad01da51e481e8e11018e449c6de40ed81da424c0a587b9074513e600687b525490e8e8d6865d21421e5c1e283c324d2069469285db0db903b6849814b0f72136c004400da126052c3dc83a30f2e197c3dc83a30f2a424c0a587b722a6516c01d8ee5001e03b400690a50afa3a2c913888526b608ac1c487250eaa21aa1d1cfdf2885003601d800d0f6e424c8a9938d1d6e05e4191833d00790b262dd8d95235909863138f0481df0fd469c88a102f229a206cc2d323fd00fe004885904c200fc61d80d902aa2ebc4fe8629007e30ec26f803b04c221640508681194a03ba01fc155175e21745e482c917ee0d3413088590c5213e434c8c470746319442d8c2d0d6a00fc60c8b9305ae27f201fc62911a649ec3458f730b7e1bec01f889e8d3313e40aa8baf10ba2f241648bf70c52306c605885918a21a648d588428d3308e453a8db118ca308caaf44f98d320b240aa885d10b222ac27c88d324f6348c62c44f997ee2f244558baf069a216c61686b518321e145c942c982aa2ebc16489fc89bf033434185be84bb216c1ca825c84c313e463182610593245479a8c5884c318a427c8c63265e30ec0aa8baf10ba2f241308b93069e306c028910510b20b2426f80cd11fa29a454f87311352228247ec8d3122623f46238c650d4e3062164c261172605545d7885d1792306c605885918a20b244e28ccd1cb24a4c42142c997ee2f245c9834f18a2083468582c894df0f1c5a344f982aa29ba12ec1cd20e64ad412e44dfa21643c2130c6290b7a2c1c3c294f324121caa0aac629019e170460d885d032a0554067838f0c5235c4847826103f2020c251860100e505560fe8154832b033c1c7805109f20654257908f2a320c920cac4df071e18a46f68195220a48f407f4c2391fa27f260ec0cf26c1306e71a8008983331946288bc923224e1c60bcdcb197d2ffe5f583ed196e39bc44f4beb91461a547704b878c5202843408ffd019a2d1a5b4c42f09012d0e3148008963f1e2c1c98ac5123e0c2c31287ed011a3992519c38d0c52033c8b5931514660c92504c7eb0ea90d8e5048b6117360d8c5dc4acd973e10645da4acb97864c445df4ab99572197c991922e9573005c0458dae954f121c23f819721c10286050800884c30e3464640a192ee098405049a982ee0ad418f83fe84c309844bb901510f63ff2130c68113522fd434082610c5216f47fe80cd157109865538913188a00ec62f88d30d0226a4130837f15964e3c2f386130c4a30ac7af86ab0dee288c4c6885d15212b2e3409480957312bc53491c2954f25dc64d4aa18dee379c6d14a9fa37a39bc3e5913e9537244c22342dd85ba08c2538c7d124b1293e39a8b9f16fa2ed47d28a2f8832282a3fdd3d918a91fe63fc87fb001d285e911871a94134fbca8d8b9e93cb12f48458a7c93af2e2c35a8b98938728ec0044989a3a600224b4d0251749255e2d88008927f0aac65a43d397ce2dec1e98bfc92232df45d28b9b173a12745af48ef883e330245dc08b0112201a45bcbef08262f62424cba9173a51145cf46eb8166020a367c62500111a3e8978bce8cf710e4241466398521ad461b437f8f7e1df4488837e86270c4c44f46478c420022302cbb516be2e7c5d38b9d174a2e6c2cfc6b529890b4616f82d110810b1642482c50e590f2e3bf8a7081e3155c0328eaa816f213c5be40498d16430a00dc40f08220f2c9064009816e49dc024884d10aa2ec400483f5003603c42cf85e98f6a3f1c45f84408b3f02dc9614515836e0d5c70b41558182293a004c0b724ee167c53480b70092213442a8bb102aa202493b80f10a2a006c87388090a2a30f48658c490e6211040048ce5125a12ac667885f181a1a948558c528b3f02dc024884d24ee21545d8801b18b60ff49ad8fc88a2b00ec496950889b33f2462d401b89b2217c26c88630092213405b8855176207f45ca815518a61d7428a84d924ee006c5f18bcb1baa28e44e494ad17f2240c6cf8c5a8a2b02dc024884d0f9e316c05b927709b200ec024884d00362f8c42a8bb103fa2e540fb81ff03ce05543da8d9f2a561e74481828917f2023417991130e561d5c4318bcb06aa217c62995352959136600d80b70092213442a8bb103ee07fc0788c4924ee055463488e309b21f3c3e88c5318b61ed437a952b0f3a30f4873850f05121a9c322808d1326444c5128ec91ba6303226cc155016e012442680f1189231a4471801b10aa2ec493b8c5b0f6a1bd4a958c3d21ce143c565401b816e012442692771fb202dc024884d10aa2ec40ff92770036055407884d9101224b428a89d502de01cc2a48c5b117a1e6a28ac0b702aa202493b8049109a21545d8801b01e2136449688c11a5d1366024884d02aa02dc93b8855176203c400d81ff13aa2a7c61e866111a60fac0fe8b9503ee31244818c690d4e136469783f7081611c445a832314ea29e40bc8dc51c1201cc6e985530a923034395879b0ee21d5c3e78c531baa275c5e544d9816e012442680f11892) (ReplayFast.packedGroup 6 0x318c62a87592276312c60c8d0d17f633fc8d34d0d8f6a01f460c8c4b0f5a03b489d8c3118ce0df45bc85fb18c6315484987b718e233fe52a898d000a02cc7578863179931c6633875924ea361c5c8d2a501a24e121bec7b50f5a318c0768c6718aa1d6403e8c3f212633fc89d8c4b18324ba41be8d0d038e49d45c88877254a0d746384b91986231545aa8ac714aa001455a8d0700524e8c26080db19a2297c7048a5d1a421d640668627095a2e4488a812d0b8a2e5c020834b0cc2113c12288130ddd34361be87b501da319c67f92e900fa30643d6913b18c631543ac909317f60d6443b8a55000a4e8c00486271c990df63da8bcd19fe03b43d687b506fa1e94849807d2276312c4318c6318ce31543ac93c9016629dc00492a51c820334892949c86fb1ed40768c6719fe4ba43d6913b186201f461f8c5518c6424c0e3837d001203344318c6b2792284c1a080db0c4e04b267fc7b919fe424a681c863268131c66388b9692930334346894899ff4c0c0044ce18d6e03a48224cad800a39e263dcc3b187e235c6204c19987e312c3528c3081db00fc00440b3a52a36fa01fc85b170632343c280b30f72424c3da87ad01da00fc31480cd072e215c8fd888d1256397c4298c6b06823152076cb83191a1e14059807d0f72424c3db87b50f5a32b460c868d0c421e542df809f10ba215c0bb8dbd24f632ac63d80ec995b21746564cd7a352303a65ac853187d32b665685e71706323403e87b50f5a215c93e8cb5188e30d46218c05184e4b4c6264cb58f5a1ed403e8b83191a215c93e8cab195a179c0598cb5196f30ec6208c371806459c6124cb590a62ebc5da8bab17424b4c5d24cad97063234059807d0f6a1eb46568e5f10ae49f44298caa995b1eb43da807d016633fc5c18c8d0f0a215c933892b111a0c0463dd1d118f64e1c53a823910064c042fc91a89957318c6358c55187e303c5bc8c31193717e49694c8d8f0a38ca63dc6b51b6531ce45893fd266d2e0e42e8b82984700fc5ba4c1f8f6a215c05990369707002471a87ad0f6e424c5268c1910ae02cc03e87b50f4a2e0a60cc9210d1a18840e5903897074b3c93e8c1918c631ac62a8c3f2792303c5c18c4a983349f4967925310a62ebc5d38fa517422ea45c1c6a71d76362a526c7b510ae1eb40598a4d159a214c55e4b17a23212f46fb4a4da4f627ec5268b171f2a2fcc5cf8b8317720d3c5054b17961e45fc4298a4f17552b366bb8c6a957b2b345cd4a7d98962fec0db8b7893fb4e5c5fd48fd819a18a40954885972e210e6188b79204a303a401d37327ee174453e80e516cd1e563468e108e8f2c5c5b28b8306b62ee2059c857016519ce0fb81e4816721743db80b322a6424c3398795077d19ce05986730f6e454c3a3885b212600f440182850f2e11440d091e10106210c6a180d10011210e394872509321374719800890071edc059915321260f0c3cac16f1ef600223a3c28703ee3a7c977819c8ce7424c0bcce3b0011049e3e88dd48167424c059806502f24d6c19187291106036658380088167424c3db80b3229e1ca453f800881a731ac5f28bcd18622e5c24e8b788173121c06c8480816741b442e885b21260d2c1c78389110622040598d17001102ce3da87ad24f6034c408926725ca4a6453a8dc922420a4450d916710a2504c71994be80fb424c059812700fa02e496b8edb270203443948ed50b7d02e642c807d8172219c0598127017221a43da803b21261eb403e8c6318d631541a08ce1001101f60598127017221a43d6800d2126212c03e40b9824e00ec3da87ad016649f400690930f4a1d1c05c884b0076314c6308c6917c631245e587d1193a29dc7208851183e4e042568e15181901f601d8c5300fa31846348c49185e4e042569167181902e63a3803b024e1ed43d680b324fa003431e909302ba1edc4328795109631845868c6915862d445f18c4917964a1c617841f1dea29d45398a790472260c7048851183e4e0406884ad0e5230349948591200a19cc5fc86f7079e06bc05c479598da4b7425694348e8f1ed45e680090f6a00345f28c670166312c01d8c6b0f5a318c093927d0f72424c3d291ad2702034439484ad0b7e303c8748ce30eca16445fd8df506b24f2443b8c5514aa26344a386fb90ca30c2093c7b5254a21643da87ad282e049c00443a3a6962af21a0c7d10682312a093c7b9235a00ec3da87ad01664a947f4885b024e31ac6258c5527920d066188c0f1d6a559a093d33d0f7200348d68fe900761ed43d680b324fa1e940a4812724a505265f38bd317b6459c5eb41278fa23fa40938a771c82214c9dc8e151741049e4588c9d10b6217456540b381ae1ed405992a4818f472c3a340b38f72003400483a3024e035c0638f93239600ec84987b72702034439480b301064544193886b02da0d04a3a865c8167034401d8149229e02cc1a1886a8d33052404144f9a2a2031419141278f72472c3db86c10cb21ff484a8008818f002406387b92396424c9e784f9152a0046093801089f31ee48e593cf212651e480f80c70032394c3cb87930022089c27c85bd270220e42ec87550e4a079227cc72903c9031e3dc91cb001a424c00494790746020c0a480c71a1242544338f0101650e8e29584a71005035e3dc91cb01ae00547088c9a81af424c1d180d710b2)) (q (ReplayFast.packedGroup 6 0x2ec45cd8b9f22fe2df401d8f93176a38c47d28bad0f9e1ebc38390ec9ca738cc9394e2b9c5638cc5d88b5f173e2e6c4328ba50bf6039442f8bb5157a23844434e4f973e23845be860b109a36c45d18a751a92393695987671f821efc5d74e2b9c662ec45af8b9b173e45fc5be8ba700762ed44708e2b0bf649c45d48e4d1392298442689f91746407c5d04e4d97362d7c01d8bb50c2e2e7a719c85900122df45cd8bab16be38d45d0902510b62e92718cb5f11562af45cf8b9b11c2282c5d588b314ea37246608e2b90ca2e92527cb9f11562ebc4728a4e9c4f07ec1314a4f973e2eac5cd917f149d38966e48cbe9c2f1f5472e496997362e845af896916f9367e0e2800e86d70dac7b140bb9b3e02ea6f9cdf32231385648e86211119382e3a182cb0e7d37f61bb908e99ef023ca7e4ceb90ba22443c5819497bb248c18585a51c152f462ce8bd097b735244fc46cd8d921b340074bd38fd601fc3aa4bd1921a49825dbc6d70da6003a403c8411d9a201a5c0cdcb128d2d8e67b8a86805b248c3f5802d0fd6003c18188408c5b18b48944431886210cc0074b2392462654240847f03960c2403945038a0623424c7c6ef0de614fc4c7493f922e38aa483c7731f2524163ed8cea8d731ae420e88b48ce3073449186708d631cb469881ff03ee1e5220bc417035611920a4c85902910b5e0ef8200851f1ac4a5e4149801221740a441d58f062a0a0a4c14917022edc0ea890517b907565ee814917022edc0ea8be1173a215c5f3836117a20b5c5b18e3517a6409414742d7829218a416b8e35127e2f6a1b0c7d111ca0d820eac1d5173a2f740a48b81176e241642d8e3517ae2f4c0ca902516c5224631491a082930524147c85b17ad052642e8149071a2e741cb8b6307262f445ee8bb703aa2f8442b8be7102223943e8889083ab0dfc591414990ba2f7471a8bd31bfa234c42d8bd70292241448f891d17ce20441d48bda8293216c5eb8dfd11a638d45e98bdd10ba2edc5f0814917b6241c490828f17ce2d8c3e891431af229d20a4ce3510ba2edc42b85c717c22f745f3814917a207549388b629bfb38d45e9885d176e1e145ee888d10b6215c83685e70c4218a45eb8be717b62d8c02784bd24e23bb45e8820302922bdc5f04ded8cce35ca6f3cde7235535ce3528dfd23552fae5f5905f1f7d2f563108ac52aaa24fe028825c9257244c34586210b7a228c975889e85af0b5c1bf877d17ca4684314952285af0b5c5f08bdd10ae38d442d8148899354ac70c414997ce238c5e986e517ae05242f88be525a64e745ec41d58992215c0ea44c98992215c5f344c9851e0e5c455892b0c520b5e4ab8bd483ab2f445f38ded051e2f6c6b98bd917ba0dfc49f8a750472216c5eb91ab17a638d426481d4851f35cc5ec8bdd051e2f943c282d6851f223c0048469051e2f8442b8be70fa238d442d8bd317ae37fe3ad892e9ae72f743508dfb1bfe35cc709c62909be02845c3932f1ffa32944d4808f21d924ae4958ef89bff18a401d939d158a2f945f087851c6a216c7a481489bf728cc3504a2f8b52022c2b98e4e86c30d84517493f8d4e31ca0eacbd50dca216c1cb885717ae07548a28be680d31f8c52c86911cda24fc0344df78e0640a2689c68121ae4cbc91686230e22344c32c4d1b8d024b24496889e8f1b0c2c2d2878d1a3537d620e8e7a9be31f6420d88b280171ac400586f29bdb11549278f6f11ca0dfc5f04ddf97622f2c7188bf89ba7424c6984dcd8c223c126dfc08520dd36de814868b019a34545348d6f0a36030a6d7c6230b7e34540614da798961644631420fa3ee083a6c8c36b1fa135de2f891809aeb23ec830456d91f615b2536c6ab14d9328e47d8ca29a7b1d1c821483daaaa20f21a0c34118d534e645593869007171c4014aa18bea2a82538c8e514e1145647d85149a271a046894d2fa6ca4fa2686c03b1be122e693888b8997717dc65d499d91ce2672568c60715a133660a68e008fe71a2c6c84165807605920abc7f30f3503264368cd8810703240414147828e020a0a0c141010505360a68082817f02fc04140c38186020a060c0c10105054e0a98082815f02bc04140a38146020a00bc01702ad005600a815681ff005407f49ab972e26ac6074b9196f22e5c9008c0e942f00241bec7b517222fec3d680ed18ce437c1be8c6318aa1d6403e8a170bce18543078b7918960dbc43b8a55131a33fe43080b2942f0df45c880ed00fa424c3db87b50f5a1e9458384ad10c2303c63390df18c631543ac93c9124e285c62580b318e337cc6c54a178d1a42540b88a1697230df43da80ed212600245c8860f1a2e4a925c8c37d00121eb43da80ed1722318c62a90930f6e1e9467f8c4b18ce1d646868b07093612b460785911b16181c5248e511a9213c443b8c7100824a941a581c71bd934366258c670eb2179c30a861118e2303c8198a5c99ff1eb43da886127912e46430934086fb1ed40768c6719fe0df400487ad0f6a437c84987b70d1a213c9a689951ef50df667f87b5186203b4633837d16f217ec62a909317222f341af80e5197634346074b918f6a1eb46318c5500fa30fc0768c310f6e424c1be8b9114aa263409e886318d53436004868d13c52e466188c6716f217ec3ac91a724ea361c5c88bfa99ff1ed461880ed18ce0df45bc807d0f5a) (ReplayFast.packedGroup 6 0x7b41dd837f0176085c63583970b7e17042a9869d0c02214c1918bb487770dfc635834f019e494a1a7c37f18d6494c05d8217158a216c42e834e83db02ec10b8f5f0b7e0eec88f85231e2e2ed4068807310b20e3442e81ed1edd0eee7af82170b7e02ec1bf8c6b10a62ed406891e9076a5084467925a842f216410b80bb07260eec73f8bb487773f4410bc0090c52085c5da885d1349085e004821718be21ec5f54217989a00243148b7b17fa06dc6b18c570c4a30442d88abf0bce02ec6358ded18823d7c1dd8c5f10ba2f3c9128d7917ce289c8f482170d46307a1ddcc6b10ba02ec3c580090c4a18a4027838d077631342f385b1157e30446b18b7b17fa06dc62b8ded18823d7c3098bcf11e248945f38217076a3bc44c349a598ae2dec5e785e7189a16c43098625157e30446568a2313b23f445fe8d63036e214c6b58c6b17ce0dfc62f8c1f0d4626947954f11989a310478890d29fa342144298c6b23ba317a656c4bd19593f1669f87c326053efe62d8c978f5a3862411c7a50e591fbe9bb87ef1b3e208a5e8cb0d1586325a3dec90b11a21ef45e8859d061211cc863871c9f731f8c3ce4fb78f02457a7d4c57922261cc2707c3511c1d3e561bc8aba9f23235c7bbc85716b135f63d68aba9a9700ec57c483d92363cd234fc07100da1a7a0f6c03b06fe02ec3128ac5260a2ff4626830718d61e2c5e7885b186620f45bd85f501ca0d5c91281b717ce47a45da8d4b081641dc7e785c1093e054c0f693fb04d2080c0208d7d066d3dbe3c58a33009e0eea180c0bb071a0c027b1c15307853d7e01d8f631ebe31aa7b1c03b1ec63dbc7bb86a118be46b403e81fb1c313dde01d92be9edf00ec4478f6e9ec721647af8f629ee72b040074f6f81764a9a7b6c5bb0b6a39b27b1c03b254d3d7e34080089eb34d647bf865c9b231db47c94cc382a2330a194c611247a40042e08b07009a020c03984cb065134a621593d70a46514254acf291c3128867e986dd0ca91f3639594f30f990b1e16392a693431dc47c946bf87f6467a342c0d114d1125625683fb0843170c0688a691a5222a21c0c7b504e20e047e3889f092a1e1c68f42c798be24b46348d232551063ea41889e830f148c3dd8685280d059e0bd8177152a14ac37541638cee054493540618ed621dc530894b14aa263452e8d210086355c0b1894300c2017c0b388b3116a061c6c8901b14ba3484021876b00be07ac64a8541048a265c0ec802282cf1dac43b8a55131a29746908a571306010c21184130842107c7e2894100f6063c0f58a2113421504122821903b21cf425e84b711620b1c35f416382c6059c08a4f57818617027aac0191db53d4634088a69e9f48c46a74f4d856a05dc0394f2983e207ec039869909b53c763f3879d04f2496a776c419005518ae31583b696eb2dd45fb8bc91b0630b25ccc6b51855293607c808d2225261687687b515a61cac4c287a087a743b43da952b0e56444c25584a1011a03e476d40bb983602ea1a7cb7b18662f3c5fe8c4d1e5622e41e9801d18d50ca62a78504817702ec5bd8c1110b62e6442c8c570ec6217477640bb801202ec42e81951e3902ee05d885d179e00240ca8bb517320d3c42d8c4d182230cc2f88c6518be1da42c88f2910b2315c10684bd149a0ca43988e1909363cac803432997322ff4179876903ce2b4c11f879d00061f3c52483289e6316fc2de80cd194a46fa794cc5f10ba00240ca91dd206d358e6b193049e4b033c7364d6386fe4e6a60fcc4d18ca4e6c6b140bb9732307c608800910b2315c3b180bb10ba06545bd885b1dd93c761bf90369e2f0dfc83c4f0b9d82201277ec731094e020a05dcc5f017640da77dc85d183e3044004885918ae216c62f80bb18d62e643b48eed16f606549294e2f8c4238bc3ca8d6e9ddb30cc2fc8c33179e039425e820d211902ee4898d230175307e42c8c5f183e07540044ee1862e214c6a74edb8f3a1e842bd852c9db33c2c4024df39be6207276ac9770d4110ee1de843d0876003a767c0710aae521260bc8ab06562e7c5d58ba5174e2af45be88db182e00aa766c0e301be325a765c08d262d0f4e5bd85f507a53b1e2be87548a2b103428a41d38d4a074a75dc0db026a1baa75bd50513390bde17b8859269d311e6118c3b188e30b45d78bc92aba445a75ac5f9110d31669a78c5910ae458c62b4eada792315217dc91305f53aae3b7872a818b03143754cc99992516c32c865d0af2003a664c15119911ade35b93629d3317e48c74e7b9f9e2d3a736c32503fe34941914e659096213c5fd8e31173d1ade447885724f51ace35986b712c9397e2fb88dd1c3d393e25e85f91e2d0ed69c683b50a461ec433f865d16b6054a718ce4f07f739bc1fd8e309c9f393c72eca691ca703441fe91389c9f394c72794f49ca7170c727c4af26ad38c673781ff1c620c9a719c4a70e6138c673781ff0d2a29a42dd873088832a7c7188e6f0d02225c0ff84410e6138c64ea8f7b14d138ae6918bac8e0f394c5d98b7d1c662ec47158bab0ec22e7c5cd80090e0e2ed47188dd5147233344e48a5d1cc62e7454f88d3120251f49594e3197661f3c5d6837d1a4623fc3ce8ad31f8e43b425687908e0f00243838ba71ca62ecc7158e3317622d7c5cd8b9f22fe2df47188e4f1f4a2eb449f8ba88e0f394c5d98e2b1c66)))) (q (q (q (ReplayFast.packedGroup 6 0xd7c59289a506164b341fa891913d2121c219921a868f0d1c592884b16aa307c966434796b209bc5a08989047a2c7478d834b06561f144ca89a5061624644f484872672071c0e085a7068e34dc90e47c596b209bc5a08989065608f458e830b0696212c5aa83f512321f1423f848728c64ce40e0854f243a0d1a4c4c23d1d162c722e4ca4b16910da646e823d163a3c6c5988765012e026440e8a47131a32740049281165109be11e8b1d0b922c641b4836f16422cb4004884b010e1a245aa87c904dd1e263fa8aba8b93172455f476f8fa2219c5a245c9847a2c741b3c00903f3033c6b881f923f508f611e8b510b920d9c1ae836d06e22c845928b2d16321e2459c876f0bce17b42fb85f318222cd45988b411ebe37f23b7c789167208f45a885c906da2cb44c4809501322fac5a088df0d561bdc5148e41109a1dbc59a884b169a28ec5aa4beb80ea01dc02a807900a6015c55d823d16a217241b68b2d1497351c4d2476f931201d403b805500f2014c02b876f163608f45a88761012e02643e8881c8f1308f45a885c906ba21a459245c9847a2d442e48789134917264c4807500ee015403c805300ae1dbc58d823d16a21d8404b8093169a23743e890311492291c0018dc51a9226341228877041a2c948ad873f0b92277e4348b388f131e2459089df19f62d024efc7891642262403a807700aa01e402980570ede2c6c11e8b510ec2237c4ef8d2114ba21dc00485e70c0e0fec7d549df931208f45a888df0f122c8403a807700aa01e402980570ede2c6c3b08097012609147cc820d03ce2c944cc8b2d13be3f441f589d9165226344ce8b3d192e2d224efc07500ee015403c805300ae1dbc58d8097012608f45a88761048a08345928f9903ce262446f809506420c9c1bb80b51632182c6ad887693330fd49504989847a2d4455f8b5913322d344ef8b5511fe26224efc23d1d3d266611e8b51134a2d644cc8315047a38424cccb59047a2d445a08999165a2afc481823d16a223d403a807700aa01e402980570ede2c6c3b080970132465c1fa8cad0cc22284a2a87a51495266611e8b51168223d43c48b21133208f45a8836d00ea01dc02a807900a6015c3b78b1b0ec20264690800313be29247e88a3500121e9451ec3fb114d2666590823d16a20db45a088f5111e01d403b805500f2014c02b876f16361d8404b8093013209147cc820703ce008c4cc8a3d17d63f444ef8e410f5628d25f5c07500ee015403c805300ae17a455d4789847a2faa315c4eb168108f67bb862b168208f45aa837f169a238c03a807700aa01e402980570ede2c6c11e8b5506fe2d343e8875d206229246e28dd51fe118ae626885716b208f45aa89130ede3b5459e807500ee015403c805300ae2c6c1bf8b4d0fa21d7404b80991be6239459684eb9a8e2aea11ecc1b10b62ce411e8b4d1f2201d403b805500f2014c02b876f16361d7404a8b3109d62d0431591671bda4c6a275c07500ee015403c805300ae2c6c25e80970126026442b8b590fa240c46f98a49167a394435094fd093613aa315cc8d166109063e88df2847b39fc11e8b2d046a2174592862b1662014412085e7191a216c12e8b390bf22c62120c07500ee015403c805300ae1dbc58d823d165a2174592862b1662083403a807700aa01e402980570ede2c6c3b180970126216ca2989f71692269c1bc81e7048118ae04a80990f1218acaaa885b10ae2d0458c8b3916b21aac46c8aa0847b08f41aa8ff0847b236c11e935d10ba2c9420c8f76847b01d403b805500f2014c02b876f1636025c04989dd00063e5442e81e7164a083411e4f9580ea01dc02a807900a6015c7ca4ff190ba2c923b7c07900ee01d402b805300aa1dbc55d4fe9893e16f27f2c0091096213c4b58b5516421efc1fd93569fc723a447b88f516aa2cb45448b4091b7236c7bb4fdf91ca3dda7e8c3c707ea4ac45964f6f91da3dbc5aa4a338c0618345194f6f91f223dc5a08cfb16993d7e4ca86891fe132b62ff86070c1617cc59a8b31195a2c6278bc49b20a13c4607281128edf1dbc5aa88591d3f212c5a849b5877a0a1474f92ff02a605444da800f0aaa3a92754c85316a93a165aa8e7f90a62c8271ec7ad16071f843ce476f8ede1ed442c8b511c7a2c0c4ea83fb11e12c0e87686f516061ed4395952b07a6151c99f8e6f26ad1bd675486f49c7b2164708cabf16a1353642c8b5099932cd442a8b20995b51ac59c4c8d968217c4626c85b1671307e0678008982317ec2f68a33966a033c58c476f8eae1dbc3b6877116a22cc44338865164a2ce41ae85f7169a2d4404b8093013228cc52e8e411a4225347cc84f103ce126c42f8fc70e624d047424beb909e2d4255fc84f164128ce4fc88d311d200246918b54934b212c5aa48f1909a2cd2467d3c324d51e5613f83c28c270e1449d430180fa2684541421780e6431c6a640bb8296332201fc009007e02ec10b830110f21806395872d095e07c40fd879500e50c0601f862101760c0477c421798be216407641ed83e207ec708403f90b200240f68c5f18ca085c62680bb18ae216c6198785007e4444646872d0e562ed460881f103f6126c25384af2abe1d6c0398e3d11a638144a685bf14523d7c7378f1083db00240f68c5e87770e5c067908f22d628cc1a7c5c10c024aaa0f6c1ed069e) (ReplayFast.packedGroup 6 0x213c2fb886b09de2c8445589ed263600148d58e7916820d9c58c43699ede2afa034c36916b221840348b3886d3234c11e8b1d11be238446a88dd16822cb45aa878d169901a6469821510da01e403b807500ae014c02a85c710d60da459688f911da23dc5a08b55169a01a455d43699fc62d3411e8b1d00f201dc03a805700a601544e18b5511d62d043bc87e315750ba603c807700ea015c029805510be2d6417488df11c223545a08b2d09d62d52174c8651672027459482e9166217dc1b48a5512f226d21b4c85f16b208545928865167217dc4ef8a75128e2d0420f8095012e03bc4ee8465165a22d411e8b1d012602646548f4711de173458c836914ba2534277875724262a2474242e9842a2c9404e8b2910be2d6420f8865167203bc1748b2d26ba1bc44ee89d91b9226347a385cb1fd90ba604e8b2910ca2ce44618215164a217c5ac88651672277c53a89470b922d0204ec23d163a01e403b807500ae014c02a809d08160ba43b78b2d085610b4217800f16b227cc2c18b310f762d341bd8b450ef613443c487548f770274174840b0ede2cb4364c84b13862d522c1c40b0ede2cb42178b5913e610ac216800f042a21b42c18b3910d6277c5248a7500562cf43648b4d0f8e2692364c09701321d9440f87a51d4a2d222c1c9f30ede2cb4077823d163a024c03c807700ea015c029809900aa219458d875f06f621dc5a68a5d14aa297c185894d131a382427784b316921e3c55887c50d92167496f85830f763b8c3cb91c520f636723e2c9f316823ce4425899f0d461f145aa476f81de1dbc9ae86f113ba2664598476f91f223b447b89e88de303bc9ae89dd13be2ce4338c0090c221dba174c0090bce0ba45a086070ede2cc2174c5e7047a2c743b78b310c1a19c204ec2e91496027437887ef8bce1dbe11e8b1d090a00221bdc09701321d643e89016813b1bc43b788d306f62d3447488f716aa0274596437b93e62d644308b3911a625f451387ef16aa450489e8b410cc20dea3f7c9f316b208f458e88ed11d62cb45a0877917ba232407887ee92fb234c436823d163a25f44c48b1919423d6c952476f8de208f458e876f16720024547c61109091f168f38b3c8edf0854077886d012e02542e389df10d6277451388ab08ca4c6c59687c50edd292e17486f101de025c04a885f10ca2d6459c8fe5169a237446189df13ba29d4232802b165a2cf45a494510a461eec9eb879b1d4a003c3e78cc319b60f945aa49df92fa35244dac98906d22c62461c23d163a179c2f6848516691bc60778b310de22d0430388c3165a23e49ae89dd1333352443b875f0eca2d147f28b4c91871bc45a08b310c0e212c5aa80ef07ca0efc04e88d31232240c5a68b5911861d945a28877169229544da898d133e2cf2461c0ef012e02643af887714ba1f44721409d87ca027407888a08de32cc437888c3133223b447b89de933303bc9ae89dd1a92212c43b8b550eca2662378c23d163a180c3068a4a8ce319c458c42e9842a2c9443682e9151e1064596800917d62cc4303860d16822c64378928125492fae17485e7047a121458e4a8f847a2c745ac8861167217cc2fd85ed1682292e58c8b350ce307e455f44858f0e3c12174c215164a0ba44bc8d57000a121458c867116b24c6c4308b39222e2d044258b551202111a338c215164a10643388b2c93e7237c46a88dd13d32d044efcb55133345045a64671847a19c458e42e9842a2c9411e8b1d05d2121458c8989167221845ac8419165a19c67458abe890b297c1b4867114be08f458e83691fc62d3422e8abe87c3051c039436981de08f458e8877109e1d5c2428b2085d301e403b807500ae014c02a894307c22d64430885f16722c6c4c48b1905d20da23b7cb410d4a3ce21b4c23d163a1dbc0fe8abe85d31e940778097013219c41b48b4d0eb20ba440f4671847a2c747f18b4d0f7e2d5447588ed168219c45964989842a2c940778093012a3c423ddc7bb13490f867048215164a21b404a809908322cb44c48b4111be1bdca2a86a3068e1a9c3308b39167a21947c98659029619544cc83e12025266632a8659029608f458e8e19230a07eca024989842a2c9420c88c3965a1f1637889a48edf08f458e872d0e621d5c3c38f168df3188c8fd80cd1add1bc648d83e5217e03c44514215842a2afa219c8f511d6237c5a68b5516b21efc682437b812a026437c86f111be1a9498d43698f5a2d2210ac215047a2c7400481fd18390d1e35286ab2635085611e8b1d10d20854137c3751185085658c886716620854077823d163a024c03c807700ea015c04a805300aa2c6c3af94a913ee25b408a80b52249085610a8b190bf6277a10ac23d163a21a459c85f30bda2d040fc8b3481df09bc5a080ef165a0d6459282150be6277a10ac215169a03bc596836516420d2c11e9247163908560778b2d06b22c944ef821501de2cb41b28b2106b22c941378b4111f20d2c11e8b1d012a026435586f714520d1c3b288c3166108560778b2d06b22c944318b5881df0d2c11e8b1d042a2d344258b5501de240c5ac8433164a0d4c1af8b2116320da43e8837b168910ce11e8b1d109e2c840fe8998868f39041a340ef8696213c59080ef151d0d1e3b79030842b2afc11e8b1d068e269448683f513e608521a3c23d163a0d2c13783471632)) (q (ReplayFast.packedGroup 6 0x2c4458280990e6a03b4004885303aa2b7c57691110ec62b6a0a1c91d01da534c41f859d22261e6a04cc0ef15f200d4019803701322c340a1908b0bad050e35a8857007d02664268af125c617dc57685e701323c12077c0ef161a050c57e85f325c603bc5868b050ebe2bb41808008842b212c588414381de2c340a18b11042a08f457685f725c508f60778b0d109a407c57842158eb239d4584414381de04364258b0c81df00ec58a80990e6a00d401880370d4203bc31094fd0cee126c0868b090fa2050c56b82150e8a28dc4a18cd315da17e4276423392263b5210ac75b19a62bb20a1c099006a4eb442e8f4915be2b8c574834d14e10436350867706fe2c4408693ad10a62b7a086c6a110ba2b8c70a834b207a02d42e38035006200cc56b810d203a2bb2086c91d0d4219dc81e86210b4a41f48bb817104b241aa077c7350d4200ec58a809915fa1aac0778a11142a08e466689c914ea2c1402e8b0906fe2c4408688d915ae01642fa840b02862174571414380762c5401a8033006e3b1419d8adf076a0522086c62910ba2b8c8d0856115d1017601a803700b903be01d8b1515fa1aac01980370bad026604c8b0d0eae00d401b877d0f062c240778afd0e720432077c099161a1e0c576877d16121e143ab8035006600dc42b8efb0fa21d1451b896701de2bc49608af90d6a175a086caed0be23cea077c5c70bd6174a04cc099109e2b7a04cc757006a00cc01b908d0bda2bc42fd8ad70bee2bb42f384ad1915025e34c86ea812b4d0c60086031825024e2798ba880f30a1c13f814d0286148403940778112022c21d819c80eb246479a800880af052402b8a751b92214c1d1406994ca30c202bcc9d159622c202ac6a50bea3b1200fc053003e00c4659405380d22d440778097167a1a8410a8053203e2cc2029c097167a01a45a880ef0d420854a7e849b207a02d412082d1167201d403b805500f2014c02b8b1b0126025404c84bd0bf213a44fb896d021a03947f8421580d22d440778097167a1a841b48b55263609041688b39042a01d403b805500f2014c02b8b1b047a2c745a083470bea3ce4511898d150e1f3c3e88b4d163e10cc596409784820b4459c821500d22d4404a8099012e2d041a38aa11fe1025e0348b510c8e01a45a8885716b2025c11e8b1d07762cd41198b4d1c2a0e34275423380d208cc5a8409780d22d4411e8b1d0eae1e2c04b43bb80d22d447f8824105a22ce42f7806916a2215c5ac821501ca21544438b2108320edc5964241963200240348b511eee160c0348b510c5208f458e83690b9209045a6891d077613aa120c07500ee015403c805300ae03bc58d806904822d422e4c58300d22d44314823d163a0e5c4468da10eae025e04b8b4c8b0703bc0348b51047a2c7459e8dfb09d72c84754836980d22d440048369167a4e74050868112ee13ac58c8b870c52384c8e088991ffa3cc48ab80c289d70b4459c806916a20da459e800912ee244c5a0939d165a4c6c219d2711fe10da6004806916a20dfc5a6823380ea01dc02a807900a6015c0778b1b04662d64120c0970eb638d4598409785a22ce410a807500ee015403c805300ae03bc58d809701320902168c06910b62d4210ac07500ee015403c805300ae01a45a8821516aa0dfc5a68fdf165a08cc5ac88e30c5508ce034885716a108560348b51042a2d0446c8f76842b01a45a8823d163a236c5968f91169a1e2c1c98e15001103be6a68069847a2c7410a8069013b1e1c541800880d308f458e8b31109e2c840fe809d169a01d403b805500f2014c02b82d116361d6410a8fe300d203bc837873104a2126c1198ced20a10b4610a823d163a2a2c55f4215842a2afa119c23d163a07f45198324842b08f458e8215165a0e140fe800910960c943428b54842b02745a68fe300d2080c10a8b2501de025c04a8233165210345298e6084672d243db88f1047a2c740fe8d4301a229a44d2409d80f201dc03a805700a601546be86c908662cb404e823d163a1e040348203042a2c940778097012a0b445ac8233081611944ee8dc90cda117459042d18d9210cc596823d163a1e041b4906f164108ce48582d10a061fa4275823280931efc68c80488867234c04e823d163a1e040348215165a23844768b5916aa1efc168857f10be146c119436980d2080c10a8b2506d2106496d89dc813b23c45a08433013a2cb42c18b591096213c5aa92351641160e0348203042a2c9407783691caa277204ec09d1232269204ec09d134913ae0ef872c813b08f458e87810f7e44cc6b0823d163a0c2c04e954e886708f458e878111a623e446f88eb165a2d645aa843306161efc8598d191b1d0dee344904c86d3085459280ef012e025420c846486cf188c6db42e987f6170c2578ce5064d027611e8b1d0012213c5908787190901a604e8b2905d201a41b38b3106d22d641bd8b2d0012212c4278b551642240c24a437b842a2c9420687ef0de10da604e8b2905d201a41b38b31042a21b4455867110d50d9e03a807700aa01e4029805716360854592823d163a0d9c59c886116b2107c1bd8b4d109e2c84425893316a901a60348b3106d22cb41b38b3910c22d6446f88d511ba2d045aa8b4d147633ec664436780ea01dc02a807900a6015c58d875f042a2c94436823d163a024c04c85c7097a) (ReplayFast.packedGroup 6 0x160c5e6837f17921f4401c8149017605949ce80a1046625dc1d18e8110f229ec4a58f43273a384c34740bb90ae00fc42e8583179a0dfc5e480bb137e238c22c8bc28177217442d8bbf10ae00fc5e086b500723fcc2c18bcd06fe21641108a75047202ec5e18913031e2eeca678bc71a462ef20c7c85d0072160c5e6878307a62f1a05dc85d1782216c5df8583179a0dfc42b803f0d6a216401c822114ea08e405d8ff2807321742c18bcd06fe2f2442d8bbf1fe6215c01f818f039e2a6c5e18039178204f453a82390177306c2ba403987de00e405d41cf90ba160c5e6818f07de0dfc5e48857007e234c47188a30d222f0a0c7c85d0b062f3442b803f06fe2f240c788d3137e238c1f28b531785063e42e8583179a0dfc5e4885b177e3fcc42b803f039e19841dc82fb168e063c5e191c110f6061c5e08ae7027a2ef453a85bd047212a42bad1ab17750ee642e8bc6839f21745e3885d10b6160c5e681cf07722efc42b803f17821ad47f9837f179204f453c8e09003a2e6c42c82fb194a48fc5e1879b261e01cc6e88575177621545de8693095215621dcc37f10b2028401c8ca51a19073e42e8583179a0dfc5e48ff310ae00fc42d88590a1e073c0b280a10a460ee403941cf977e2f0435a81cf0279174e58f8ac507260c2c3f386250fd9160e42e885b0ba62b2c5e185831792002442b803f177e3fcc42c8e35177617c45e380ed0bda46dc3f28bc10f36463c333850f232a28322f6c85910ba2f1c07685831792534c0048e3517761df42e98bc310b62efc7f98857007e3d942f785ed20da172c9f080d10d0638eca42887b0b7d17be2f88bc1154a463c3e78b628bdb217458745d7952a07ec0f88fa10ca601cc70286ea83871cac25784a70baa1cb448e862110ae216c42c88bb0bae431c6b785bf24d205c40e145d790ae217442c82b5055e44041de842b100d175642d88591db61e74275878f119e146c06345d390ba2c3c42e8583179200242e6c6211a2e172e3be85c99a7e34c22c1c00910ba216c5df8ff310ae00fc42c88d71c6a2eec8b38bc30c42214c5cd906d1a2e06546b78b6103fe326c5e084eb207a53f49608e191a2a374c1db82b9055a1256041901510ae21740ce92ef077910ce3b18cf2870700fc4088421161e0e0c8d4442190a62df21c1d33d0ec608342018f9f097a483a0e1ce950dc61c6a033c91d0efa0e640e1885b10ae0e0c74a86e300cd0e0e38781751d9e36ec0394067923a1df41cc81c3111a0dfc74a871f001e209416d872b0e5a0e0c34f80671a3d0e0e42b803f19ae04041a5885b0f9e431c15a8f9b07062e5c5e68c5525aa1d8c20143838696214c60b8382838718bc028891d10b60dfc42b808b1176070c21984211102125438f871b104a13ac1bc872b15a6444c3d044eb8cee0592274c85318611256435862f00a209740e186c7034a068c0cf812b169e2e0c52d442183862474317813108422232219c1c3123a18bc1c7953b0262108641481a30e3d0f761ef8cc6877708345cb43b5a18e42521d9c6b509390be60cf82f887472f0c5dc88fb11e62f241bf8bcc871b4f4462b433b8ec23142196c1c101ea04b2168c3df28190a9e04693392675096616782a684830f7c5b4414184820fc40a042418012189c067924b0952170210ac01920b105861d583b302c23ef20a0d2b9001104360e78ef48133287c196802a80bb073431640379f1a1c7a018c099161a00c410a40359c0a05040be4033aa9e22a41848e6e80630264586800900622ba44278adf07ea0fec7e48b0480630264586821501322c341688ae306b21bfc004803701322c341688ae306b201745808035006200cc4e28d21021a2c247f082f103ce2bb43b58d5e821b00dc04c8b0d05a22b8c1ac803500621d9c6d54037801204345888adb006e2b5c04c8b0d05a22b8c1ac805d160200d40188033109e0cdc56f89c71aa607f46ab8111016a0ba201bc099161a085412c8b1500762be41208adf01322c341688ae306b2002401a8033006e22bc8ea8afd15ea3a3c92242598012090456f80cf05a22b8c04c8b0d006a00cc20c9183138e37244b38a7506762bf46d88af9021a2c448ea8ffd15ea179c12c410d8132043219dc009048207e456f424181320902168c05d10ce2c0212cc033006e175401486ab1a962c5211eca250ddd026602e88591601017604c823d00ba2bd40188037161a0024425884f16222b7c1fd849524822bb456b875f0c1a47dc51b894309da126c210423d81322c34168823d1236085211ecafd047a096456f8099161a017457a884d15e2184466983fb042908f61c6833b01322c3457686071e7608f44f6438d81322c341688b09123208521b4c38507ba1e040fe83f319bd0cee168825915be026458687570eb21d7c3b08b0915da2b6c0fe838507ba26543e08ee885a3096456f8099161a0b44588833b0eae1d643af876116122bb456d87bf03fa3eb4004433b95d20264586833b15c60d6401a8033006e28c43a1434787f6002219dc05d10d22bd2168c0990219096604c8241909e2c3211ecce723ed026602e885b15e9017602e8b1510ae2c3410a80990ebe2bb43ac8b0900ba2c5447f8f5a83ab3eb40fd8e6e80bb0264582805d161a1d643af8b0915da03be3d68e2d001101760778af9006600dc35a85d71422333402e8b0906fe))) (q (q (ReplayFast.packedGroup 6 0xeda034c621124222343ab892b00ae00e442b803f10b6217442c80b1046a070463d87fb041a38d4028825d080630c40348ead181e4b545bc85f90d0d100e106803f2ac6235c35a8c2318164a4c2fc9411115a1a1a0e0c0b1046a215c02b89210c4200e401f885b10ba216471a80ed00a209740e08c07185230dc3318b7101ca17e450f849d142608e40a487cf14ea463471741c19c6a22343ab80570072215c01f885b041a05940cc8c2d18022dac3e8835b00861d0401c8857007e28e466689a7139229dc1218245020622cc0f382e50292102c398847f095e47120ccc6b5221a300c61d8b6d1cf21f4471041659c6a08d401c8857007e216c42e885901ae1f446168c23181643f494980e506b6010c2fc881b1cda25e485740d7841a477a058c92b0c42015c01c8857007e216c42e885901622e4c5c483b717162e3c4eb813d14ea38d411c8051170a393c12e8b5c816318844908ef8814310d4458405790ae00fc42d885902ca015c46980a112ee070431080b124f6035c1db8393033222321dbcb9311ae2e5a0ccc85b10b2059496081c081af070442d885902ca4b0405081c10162015c469885b10b205944bb88570ff608d406b94db24f613ac310903d007200fc42e888d279a0edc1a58d090d4603b487e819911ae1f449a592d5080513ae9608f488383015c469885b10b20594050897710ae00fc93e8d630ba618ac2758629072a2244aaa84df00a252bc7718f1d011e003c2de81c124ba3ecc8d6462b972e23645c644eb90b2216c0b2805710ae00fc27588d916de18ac316ce35180918ae01c885b184e21648128c4289d7215c02b88d310b621640b2897700723154618929b16f2083406b8c0f0ec6393c5088ccd065d035e42c885b1c6a0592050c0a101ae317219cc0e506b60ce206bc05710ae00fc42c885b01ae13ac95e405380a62f42030c0531e6500c6018805300c1180e01880530d6517be01880531d9917b6018805321b1175e0188053131d175601880531c2d139e02984e6803700c400d44bb8062014c25d45838062014c64945758062014c36244958062328a243c05324c903ae02980ea88b300c40298d74841f014c10742f580a60bd2229c03100a644720f5c03103d510860298a9c87b7014c0188d6687a7014c1ed43d180a62cda0dcc03103710ee60188f1e874700c449c4383806224c21b1c03100a6325217dc03100a6259216ac05300622582169c03100a62502162c03100a6256a03dc03100a601ea15bc05312b9018e0298062849f014c4ac424980a632c2119c05312a907d60298b32831f014c668414580a6326206bc0a100ae234c42d885902ca215c42e8e3501ae49f46b1877d112207d4441818f0b8649442578e97028a34fc66f8073055e553a0a2c16d02960514777848705a6114a0c7c1f51106028402b885701ae49f43be885b10b205946b1889111a616e439594f30e5e1f0469f818f1e9a1ff40b888392142092424041f58142015c42b80d724fa1df442d885902ca358c44888d30b7a16fc446925107123f3a06bc0a100ae216c42c816510ae40f4a7e8621258249449e681f502d634fc93d405790b621640b2885710ba015c275903d29fa188406b9251202a0544119809f05720adc15683bd258234549e680af24ae0792119c85b10b2059402b94fd09d6035c9288621207a33dc0fac16b1a2a35bc28d80ae8333216442d84eb279e05940b1800f050a02c481e823310ae2d6c68692e11d8234a43ce8523169e3d3476c80ae81af015c058885910b613ac9e781650c4253f481e823310ae00fc42e8e3501ae4b0425786011c321ac40288ad31e9a1e744028ec10292353c4298f4f04ba293a058c85b10b2059431094fd09d6035c9608d15095e0de430086b115a6175202bc85910b6059471a885b10b2059402b80a10162066415c82ad056e317495b8321064e22041c494f3094e12520ccc0b100ae028470c81ff24f102c602b80a110b621640b28857007e21748d6818f03323864058948f24a212bc25380730ffa1a640a581450b7e07c40a4887b110618a47a782d5058a114c777419980ae063c42d885902ca46b4050819924a212bc04f807310f6220c314814b03ea283c51041f590ae217442d93391dde4adc933419980ae063c42d885902ca46b40508857007e21742e185bd10f621fc44186290e5e20e47e786a31de21974850800f0a9614bc0d281991e9a00646a8848110223f749b3836307a229ec429894b1091063e42d885902ca46b40c781f50cba49442a5903483eb216c42c8165235a027c43f888322a2073c9c085c3230a02bc5108f030ca9073e2578729229d063e42d885902ca38640fb80b1291e494425386991a6102c64e8872a80af216c42c816500fa38640c791ad16b6009c510852300e6015c06881f7012e1a647d084da80af216c42c816500fa063c8d680271442148c5ad8e190bae01440398857007e217456982010f3a073c0a4805709b6093ca7380b102d21e3c47e8f4e80af00fc3e780511de61b747d0819906fe23f402b89691755073ea10814b049213f20c7c85b10b2059403e8e190072215c42e81fb03fe0abc15481f5056a1e743d08caf1ea21f3c6fc8f63007e052420f818f150a3b8487d418fa1de1084429838306aa2e7a05dcbe924e22d9a01cc857007e216c42e88591fe6) (ReplayFast.packedGroup 6 0x21640bc8c43180a02bc4588a7504720486727812119d62dba057c91f0712215c02b885b00ce3cac01c803f10ba21643e78c45032a08e453a8db5116a0f7c558918d081613fc1df848102e21ff405785211e0d06566028c431c9e04845b785d3032905e648f838910ae015c00e885b00ce3cac01c803f10ba21640cc8c55180e199c2f881c102f2289453986f300b20e340d48e9a82f31f3c42c801d18aa05e462741c18382100a0ccc85700ae216c0338f2b007200fc0cc88b114ea08e46ee911716ce070667580088333247c1c4885700ae007442d80671e5600e401f87cf0332303c604866702f228345128a73222e251c02c8b670292102c94083df090216cc85141798cce215c02b885b00ce3cac4c986450a1e05e47834199923e0e2442b805710b6019c7958039007e37741d48a0d0816107c4c98149193e0b4449d83df026a3bbc1de864b03c20aa4145850f1e0d03b642b8057003a216c0338f2b007200fc42c8bb317522eac96c866701da06645d08ddd0752283411c841f132629d40a48645150e40ac2878bad0f9e0f8c78341999012199c270955516be039488b85f5141a08e450988871f4e264c51387dd084e0b4c3228543140a370a076c06710ae00745d9885917562ea401f8baf22ce2e8471a8f12803b002442e837f0332215c42d805700ce3cac01f88591ac634e453a8dc901da00740e781ed03824a2c61341ed943630a20e0ca75047207041bf8dc9003a052442e885b039e2dd453d894b14ee39046e2885700ce358c01c803f1c6a1f440f6875b1b160fec67987a516d6229c1ab83c7159d07b605d8c00839f18a41c792c72122226c83241c180ae00e442d885917da2fbc5f991ab222e2fa45b2862520820e3c83240ed90ba0dfc0cc885710b6015c0338f2b007e21646b18d3914ea08e401c81ed01da10649d58bf11bba073a076c19903da21741bf885710b6015c0338f2b007e21646b18d3914ea372401c8c4701da2acc6218ba917e2448c51690f501ce084410983d11c6a39dc60240ed833207b442e837f10ae216c02b80671e5600fc42c8d631a7229d411c80ed17de2fcc8d581ce81db217442d805700ce0dfc623819903da215c795803f10b2358c69c8a7b129629e47048a771c8229d46e480390c2e03b455b8c3717562dc487a834d0c52070471a8c070be2432470e8f6b0cc2114c2df856d08be033453782f681db217442d805700ce0dfc6238857007e3cac0cc88591ac634e453a823903da377401c8dc90c2e29ec4a58a771c6a2d9c60190fb154618a44f890f520460d341b082110426039c0e08b8507a21e141cb888d0e6e126c076848705aa1244288823308a631da076c05710ae21642ad9113181203b498741ed90ba0dfc42b885b00ae019c795803f10b2358c69c8a771c8229cc4c18a751b8a372401c8aab184e30a45f68c2d174a1f4471a841913e20d846008b890eb639dc3c289051b1612dc21087a502921cac39684af03f6470473788a6839f38d45f441c39bba2e820e0c3d52881066648a80090287050c3498e6f1a321f2c450414387f2227a033c0670011035e14d81ea80d308341aa8a7080cf015c42e88590c4201a448e8e350efa035c0a1819908d23f1437c872b0e5a146c25382af0186210403385be8333050c0cc80d700d21df470a834b1c6a24741bf862100ae00e442b803f10b6217442c804f073218040768d3f0d1a16fc0f6817702e21c84418859d106a1b8c1318ee5040620441998c5d138e214c4b381c08287066406b8e3500d2188402b803910ae216c42e8bd5158a050c0e1820d039e2e945af95411741073e42d80391c6a066442e806917aa1884562837f10a622120e1cb8913ae2df45ae8b85121236e4727414390b6215c01f80391c6a066442e806917aa1884562841f0292050c84d8c0883832e945d38b5f1d322e820a1c0d700d21df402b885902862e0c1bc8ad30385066606b806906fe216417140d78b9a01a2058d0c7015a01ca034c62100d240a4489868b16a6356444f406990b201a43c2906d0c0203b493c406980d2215c93d8039007e216c42c80b1185230b45f68b890fa210641aa8a0a816321640348857007e217406b81cf0161059671a8859259e215c02b8039007e216c0e0819902c9073e034885724f6015c71a8621007200fc42e8d17032a39b46b7874700e2232c0ff84a7039e4554190808310220aac3398edb04060bdc7cf40d79c6a2164967806910ae49ec02b8621007200fc42d887d1102097468b953b1ba6070417b840301ae0666106819884bb216442b803f10ba02c6527885313f501a602b803910ae00fc42d885d10b224ac034838907260e5471a80b10ff631546148c3716e2100c603923101ca1f3c62c85f90292221c717840b1e4102c642c885b10ae00fc02b8e3503824b3c01c8843016209743e88c2d18464094605425d90b2216c42b803f00ae38d40e08039041a4b3c65580d7033247420e0cb89076e2e2c5c78b9316ba326c5c2406980d20bdc3108921111a1d5c42b8057125600e401f885b10ba216471a878500a2097462e80b1080607045c28b9317122e2c64d8b5c8807301c6148c3716e203942fc8a128383216442d88570072015c4958621124222343ab8e350f0a217401f806900a2097462e80b1041a05940cc8c2a816300fc63d87fb0806)) (q (ReplayFast.packedGroup 6 0x54c02a81790076052c351800d00fe065c0cc808f27ea0c9c190808d0d8616042be85b9258a068c3aa82030c32102c23684711dd64a9c36a88b514ea37244258b77185e2e5419c8bca8347323c3a793fb013d023e0ef81f303c201cc1de855505da10ac0478ec7001d06660f78612832f015401d886a80ff058c0b2816724a2054c02a803b0296066414083bd22020234006807f007621ac97781f300e612a42aa84d7032d0666006803b001e11440ce85810afa3ae413d80730aaa21ac0cbc08f0ea905e601d9281019e4f946fe83271de207840ce4055976e058c0b2816724a2054c14083bd0da6003402a4167a35a19fc32783e702f105960b181670d861b4c2bc819702ca46b433f864f02f34c4c4e5808282cb058c6c2816503ee05e20cbc1670d861b4c1f391ad0b86361418f817993421cba0b3c00d001e059c9aa85db28b616f41f391ac82cf0034007816300763bc433b85c301060a043398225044e21aa0b1c163094e05e40b38c5a830f454ca2d41798bb617843264167801a129c7818179001e059c9c0803b1de2407c0c388671f2613748c28498830f129c9c0803b10d638a41d088cb00e625ac42586d482f34f9491e86dc82cf0f7c01d842b28b626cc1de814b04ee0b3c03984a326aa16f477887030e0a120a0b1c00d02c6059c0c391ad0ca205e20c3d3270ea20f9c0078d2b0875059e0b38655235a05e625394f31e821d347c9416782c6003440085250ca2147c5078d2b264e454c1de842b0b86059c4328f9329e5059e01d886b119638a46f04163801a136c32f83e728b6200202bd29118b500360a8808b00ae058c0069075078a46b426d8fd30346059c2978cd90a96078470c416782a20efc83a852309fa059c039400d82f200346578b5b04fe46b20bcc01900ae058c0a88e0082c705440d284db030e0704a798f93034a054426d8187038253cc48385c1087a10b432c81790342065c0b1886515c21a6c0cc41c182a2069426d81a1291e3594253800d0a361baa0ccc5b515c218e20c3c151087a10b40d2865909b605e42db85bb29e63e4c3b88187120e01441cd925c830f054426d86590b7653cc2db86830fae2ae43a494b282f319fc98981ff22aa37842dd89070e5d05563ea947282430e941f583ed02aa048410089071f46226444d91c1030e1cac7ac84a502a504865f191c11f462264090416582a619720aacfa311323862090d15718b503b601d8009254a02ec3408fa3250a0fbc8e083ed1ade12bc3818623285d02ee0048f51254902ce6248c2f118e1a9401d8c3c80cf3cb45ca85af17950156007807f05b219ca01ccb7710ca30bc0728909138e259c88b8a1f1892490c6bf4021836a06bcaa28232803b002400e803910b231540338c4b0042215c01f8055260a217456683a91c6a303a01cc0670072002405993b88073002402a8039016647ba01cc02110ae00e401f88590ac229d411c8009016602ec4298bab235638d45d040bb8166015c6d940b382aa002442e806710ae015442d801d24ce008402b8039017602cc9dc88b923dd02ee033885700aa00740109305007200fc42c8b6516e22dbc20c83a91c6a02ea059c3170042019c42b801d00aa4c1402b8039007e03940598e3501da22e42fa8029047229d453640ed81ca2fc460284191d6902ce61a88b917dd00860338857003a0154982805710b63cac01c803f184e4a245f6851714f238240108b6b245649fc3048e351801008642d801d1862015c0338853174a040400480212122033c1a792c680ab002400e885b00aa30c40598101072a00840bc91d081670154059885b16d600746188857007e019c61388d900ae4a2442c8c291e5630b40578c1b180102ce42d8055003a30c407680b30c4a3f0a059c0ed10b601540598ba500ce059431a40ed923e216c02a80b3174a0e240cc40b380aa216c00e84e8815f1f446888f7080ab215c02b801d10b6019c01c8859015e03b40908c55189602cc5a18b7903824b54027888500aa080c57b927d195502ce033801d024203b442b805710b600e442c80b31836303a0e0c01d10aa38d461040b39896315427091ab047229d40e7888507262b140e080b2839f312c1ca81c1255e02ca0e0c8d324fa06663be888c832b09f4039412190a602ba076c0af00ae007465a40af80ae02bc5d380ed0242059671d85ca8243015c0578c15003a4cd2076c01d00ae30fc42c8067186a215c42d8c1b196d02be00e80670072215c01f885901da02bc0908ead001206547bc9117184605943e8862916e10656033801d10ae49f402b885b1e5600fc42e8859141a08e44c98a750442376c1ef91c68243215c02b801d007e019c057927d10b63cac4588a75047200e409085e70012059488b85f90c590596033801d10ae49f41c4885902f22dc4836816482f345ac94080cf0cd645d2090c85700ae007401f8067015e49f442d8f2b116229d411c812100124244067862924924b1a090c85710b6015c0338f2b10ba216460d8802815f0e2405786cf21f102be057885710b6015c0338f2b10b2007401f812111b231546078ddd1422333401c8c5d02f218ac3b1820d065d05e642c80670ba60022090c01d10ae216c02b80671e5600e401f8859180a04845088ccd20da310c25e8e590c5504866028121188502be42b805710b6019c7958039007e) (ReplayFast.packedGroup 6 0x1a2c5d28b5f1a2a16f42df8367018612bc06687f30e461c9c0398bb5114e21a443290cf15120aac5cd8abd1f4a27340f241ef8bce00241fd85bd0b7e12bc0688ce514d2229a0a1c84f10da143c00486e5028617cc30381ef25ba35045d083fb248107be00485e7109e12b466985c11cde0fec237947d174a08940614143909e143c0048143036a2e940f781f32006225c168422589963d020f9c84f0286143c00681b5174a07cc353825c83e7213c287800d028606d45d081f303de234c5d28bad0f361f3c1718baf11fe246411287e1176a2eac458875f0ee90b8e4278ba111a62a4c4258227116209764308bb4844f16443b28a7714f239047048817053e37947b587ab0cd2018c520422590da21a463741f3909e143c0da821083df213c28781b51c5600220e1c643075907064d4873083070fec0c141b5831e00220a1c50f0012050c0c7c3fb0382062608e8008830707bc45441438a1e002400686a5036a08e42e7848f0aca17446a48dc5109e2a4c112832f176a237c0e18baf04ba11540c481431c6e07cc5d085370cd21d9443b82270b221d9446f88b114ee29e47208e09053e2b440c1810700c1050e4278a9301b600245d58c811f4a21dc3a0834b0406063c5cd8349114e11ac0a14189909e070c5d7800d0d4a06d411c8d49044a0cbc5da88df1526143c00485cf09663d0424785650ba237143308e6f052607cc5d58c811bba04f45d08a7314f212b44c98e0908de192437986ef014606240af8533041d07ce35280091c6e2e848698a23131a0b8a0e1c0091476213c00686a5036a08e46a48225065e2ed446f850f0012173c2598f4103860ce473781f3175637745d0877f03aa39345be41f3909e002473e81f303f63f045be4339909e402a0e1c84f176a237c00686a50a1e002419c833d095e15644b585a103862eaa19ec3c7109e2e7c5da800d0c7a47045ce93eb082629cc4c183ab04d63b6c5d643398012226c715432f909e002417b825d175e363c4f08e6f056a39f45d58ddd17420c5e3bf8fac85ef00244818d0511420bb63498d1884bb23d4427800904ba38dc0f982e98eca2e8212ec84f173e23d440485cf096600245d58c811bba4acc8d38ba1095a1e1c54c8b5e83e721b443b886718dd06d64278009036a39940f982110a1e00343528a75001206d473281f3144e273c427825d078e0f9468c8b9d095e1a4c2ac8d050b0a2ed446f909d116219043e783b104d61e7c5d6425d801a29d400481b51cca07cc513884f13862ebc12e88f5174238dc5d5813d219a2ed212ec84f175e23d48698661201507ce00483fb07ea07bc45341b58a1e00240f981b519ca12bc3e481a2836b00340da866111f229d4352884f0a1e089412e89e1176a0b8e11388b084bb06d429b800d0cd20894427850f00122ebc12e8ba105a32eb4140c4ad0a1218ea13bc5670aca227212eca75001a1a94427850f04ba159c3578b2f176a2eb40ab8baa84bb289c56881af0eca2a4c524850f08b2089e3e7879b17590896427821083e706d4330884f1f92229c5d681ef94d2394c00441b591f2289c50c800d0d4a213c28780090c921bcc3778135035206dc2c285330aba06d45af83fb039e33944538a6901a205f20e7c4af0f9215620dac8f9144e1a9437785850de606a450c8649026a213c0e781b503de07cc108c7b5175907ce0048e6f08aa29d451381f3176a4f4c8e084af229907ce0048e6f08aa27845d79097174212b4313914d0b8a05dc1ff41ef85720aac3d08bac836b213c51388f90de606a40e78a930dde16140da8f9714ea00240f782930f9609241b182cd176a363c5d79097174212b471b862708de2eac64087d51eae22742598f4083df39bc0f78a6900e612bc2ac41ef819a05f20e7c00907f61afc06784af05d233940ff8f0e833323d46f286070ac5009e0db836f214e1c32006c84f0a1e0034013819900121a0432e81350caa1a8c7e9889f0382073c257855921ae4cbc91685731f9e185436e41cf80762ed40048681113e234c7a883c7259247045cf93d3173a104c7be41c180124d5c25781a28333009c006884f0a1e2e9c0cc81a380120fec2de85c301a234c439881ff03ee0c7c0398083115215647a0883709ea1c442b885ac833300344278ba700120fec2578ce5032f3f2461c4027801a213c0048027174e04761fd8e5c811f1ca42e14027909e143c00486810cba29a403e816b0b861ca40478bac801b212c61f850f032e068c32a800d109621b495280090d46068c0cc8e1903fa2e5c08e81c101a2009a0e0c86d00764a9c004884b254a16fc2e185e7095a12bc60780731e323e745fd88b506da26ba08ec1f700120c7418d85bf0b8612b425784a700e61a6404b817d0bba04743828638833321b40cc92a4834721b495281a300110036436803b254e212c95280090816065c0e0800d118a4d2c1b98f19004e19fc8d681ff2559009e0048e191a6207fca478d91134201cc2de85590e023bfa006c055001a26cc9eb8027001d07060048655034746b40ccc1ff1c31065e425807d18b905e6618860f1895009629a802482cf19dc750416385ee316a047c0d105d101fe3e0873280ab059402a84af22a5015603f816302ca059c9288153029601541de827b1a39015619e805480ff058c0b2816724a2054c0fb832080ab058c0b2816724a2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55c0ff91fa82af212c5cb886d254a002460e8d43064e4ca45e691b117ca0f1c5fd89f9081a29545308ca9129636048588460804721b40a192a5109600242578b970dca029c60785e710ea18345bc916b1e4a033c7e28377070e431c5e68bfb03fe39f46a1832718aa2f941e388332692103456489c11b921594173898313ba0eb42ba8460800f212c0a18b97014e303c43692a50a1e002463180070f9e055c01185e70c1a2de48b580cf218e0c9c15c82ab0f3e3172011c86d02864a9442580090046129c257849b0a1e029c6078b9718c6001c0ab8567158e00340d180b5019e03440418b9116f2361c0eb804306e229741978d21129a34c480d8fd50f22123c43285ef1861068e425886d254a00241928d4326520c9c1a58be517f60f1c4fc81a305e629745308d21129a252c85a9239179a103c60e82fb16f224f40218fd504321cf46d540238a1e050c42580a7181e2e5c631800702ae21b4952800903e6008c4fc8d8706963222011c86d1096050c053850f181e2e5c631800702ae1cc400492a514ba295452f8d21129a32a40028d57065e0c9401181d98c461702011c1430dca0bbc1a58009109621b495280a7181e07cc2b38c63172e00344278b790086406c0128541048a07645548363132e008c1498339a18e170a177c84b001205e42e040258286212c0538c0f00860d2c2b3886d254a00242d8881305e613c42778e65091600941b989e7179a0b547dd90e482af212c43692a50012079c0ff81f7218e4eb45bc860d00860dc43868a5d1a4225342a0881305dd001e0a1884b18c62e5c0538c0f10da4a942878009000e055c0f381ff03ee431c9d68b790c1a010c1b8870d14ba34844a68541102a0bbe27884ef093612cc2e18f410105055e3d280090e6212bc4368143254a212c00480a70f4a055c4ca92ad26524ae45e680b501a22de45c88d3101ca1bec3c841578286212c6318b9717f60bcc1b6800910da029c3d28c0f254a143c396879105de27e46a980cf183a350c1938bcd17ca0f1c57289d918ba26340ab9143254d0bbe3d28143001a212c436850f14aa263462e8157254e446437d40079096050c053886d254a143c0048c5d000e0bbc3988f832126431c53f42ef9096303c43692a5001212bc17787b927c24bf43c88be502ae4a9c19e92ad179a0ce44e98c9c867b2fec6e3949c85df21b4952884b001212bc5cb807301a20c941da9329069630c4a4e85f717b62922003c143109631746318b97014e303c563886d254a143c00481e703fe07dc86393ad16f218344d58d8714ba39044a6949d1032205c17785850a66157419e849b095e129c7ea899500e6020c051848f02ba4584003820517990cf600485c301a2424c2ac80728673212c5cb835d10da4a9400484af18c61c345bc80cf064e4ca46a183c717f652747018be483e717dc3068c31247a2de2053c84b028600240f980a70c3e0ce2053c1f31096050c00480a706730d3c12ecf050011029e0a1884b18960ce40f98009095a21b4952800d0c7a179c308862718623064053833d04de2e5c12e8a7d06f21d9c63185c301a234fa1bcc04d095a361c52a8a5f000a382492286f709661614283834f8ee20d361be8c5c84bb212c43692a500120dcc78c825c867b212c5bc8c3110da4a940048bcd0e960d7c0728a1512ce25b44e48a5f066e21dc3ab85c3016a0444397823b031707f45cb40a7801a18f40a1884b0012184460c8c310c4e179c625833903e621b4952850f0cc2155c2db80650d3a05740b7818b2076458478a80a68317212c625886d254a002453e85ab144e08e41939245005207dc11240a79096050c5bc8c3110da4a94006884f001216c481d8b9722c22f343a580e5141a285411c8967132625b44e48a2714be192419a9063066e1bbc43b818b047615740888363014e403a19cc1f31096050c00484ad10da0ce42e0861f209e44ea19cd2a500120cbe068825da12631720f9c143001212b443692a503e6097416882e381a2466c03942d1801212b42e0861f1c5a44ea12ec071001212b4716913b0c3e431c2de41f39096050c0048e3718aa21b495281f3172e1d84256800d0a1e0974037807105a207dc1948c3105c6033c0418b7915063d042fd84b309ee361c6b78a551896001492242e3909621b49528071001207cc256863d05a207dc1948c311c6e31545cb87610b86170433086890bce189c6258c191b0e295c52a8993000a19249228029026a0892168c009095a1cc212ec143001212b4006850f0e62212c0048e3718aa21b495281f3172e1d8425681ff03ee01cc19480d1160e30c42e185e70c3e189c0b78c4b1b0e295400292450052089625980db04233d0437541f383fa1e1c7d641a3882204e47e692388287213c2878009028607cc25681a319d22ea20d1c189034507ce0f9818f8012143c0c741f3909e00240a18ba90d16402c427825d174207cc108884f0012050c5d491cf176a2d7c345800d10da143c54490cf113e2e7c5d7940906de1d9443b8a5714aa260c4c682d123822e7411293d285a3002425785590e220024038806f1add0896321822484bb213c0a18ba900121a2c8058009109e050c5d4868b0c4616f41b38723095e222406680730a1e0aac3d0926e844b0f1c68c8dcf075907ce0a1884f0012179c437887503de2e845d485f70c1a) (ReplayFast.packedGroup 6 0x181c287887714ae29544c980050052491406a80db096639947a083871e3247e406986eb0b8604d44a840d58286212c0538c0f000e312c30380ab10ee2954002898d001a18f409580a5179a21b46d892a701aa217c9d1412b90da4a9400480cf2216185492084af094e39b434e838b26b605d402881f701e604aa06ac84b0c7a218460c40a58156050c42580a7181e001c625860710da4a94006863d001203545fd80a518c6087406781f3224a30645cb836d10ee29540028867274508765fd8c4b0c0e2de453e836f10ee297c704861d0c7e2b42052c863014907ce06783770c2a39b2052c1431096029c60780071896181c055800d01aa2fec004886d254a06145cb836d10ee297c7048d5714aa00144c6863d109e16c495392950d720b344ce88b117ca159c16a8971014a0ddc004886909ca25ac9d140a598962de453e804321ee02920c2c78101d70dd48c940d590da4a944258c0f1896181c31e800908aa0dcc78c815d095e03548b083df17ca39b42e1866101d625ac43192a7252a06140d1c8690c7106166078c5508b60024080923d18624e8c4978d73075228343ee818513263f5c0dc40eb90da4a94425800906e63c640ae80d5095e170c330916107be2f948928b970656303c62586070c7a318c6d38863254e4a540cc8de506e2289c5128a2914462de411c89931c82263491e86491e7e1abc7698c31027603ac014415d88ce4ab206ac84b1896303c31e80d510c6212c004886d254a033c31e886710d232aa06ac84b10da4a9400480cf06e63c6469f896b08ba3154a1e8a5510c621a400292951bba30c2055c007028621b49628863000e21b40a1884b014e303c6258607001a18f40558bcd1c924b1489d8c0f254a00244308c311832035406985c30d3a25ac62a836907762792069c0d3001103566188bcd1c924b1460792a500de01b49c28b9724962de442f902518a9034e25789951b2a01ca055c84b02862f34003886d258a44ec0538c0f254a002406780d116f234fc22e885f172e3154812803190c230c2003c1431096029c607886d254a0034004800710de21c40ae8b970062035425784a701a602d406780d101062de403981d7008602ac61888611f3a26540d140ab9096050c5bc8bcd01ca02ac08841a390da4a944259341061234fc97c8c5c81a7068c9528009094e12bc5e68b97181e425461881f3265226540ff81f7257201cc5bc81cb02fa40940a38c5510be4a9c35a80d283e7068c0049095254a3e749d6885f13f9068e9528009095e16ec8638cef03fe350c9948f9d26c639f443090ee81ab03540a1884b10da4a9400490c703fe3e12055c97b015625e206ac84b028605745cb887110de050c37281a310962f340538c0f10da4a9400493ad0b862de405a804301ca044487f897b12f20814055cca9000a02aa018c007028621b4681886d02864a94425800702ba2e5c43780a70a1e002406a81f306e63c6403984af006107ce4368143000e218c7ce41578012055c2e140d5a54a234c607800900e201b40ff87c3183a4ab473e8b791f3a31540218731093607cc06a884529c616ec2dc906a81ab303c2c2859d09e227b400280d50d96234435193a281ab111406a41f396f21f3c4308c0f18624b542198d551fa905760a1886d254a05741ba91930f02340a0aec86d02864a9442581fd10de029c0068009179a06a486381f916f208740ae84af00e6021c0688bfb064e42546a183c718622f940f994c5081a27043218f68843b212c43692a500124d8c0438385095e50e462e41a980da01c495281fd11a6002404381f926c6013c3c08d3f060e39f428d82631f1e2102003c6e50286212c0538c0f10da4a940068009000e07f40d484af094e021c5fd81f916f2013c306836f10ee295c52a8983131a32a400282a102f230c468b8d6f043a44941938d4329c62f341e38be52256103410183ad04c6190c43087730f020884953421d8286212c43692a50012021c0fe8083043a0b9c128867304fa3172128c00904a2374c62e42e7a2aa4ef4895820304bd0a860a1884b10da4a94004808717f62de41b780a7009e07f40f980b501a2020c03981d70156087632d83750433087412f40ab8b8e050c42580a7181e2de43068ac7001a2f343a580e50c86418c25a80ab0746180a0f9c1fd224a350c5e68d8317c906a64368143254a001c0fe87310286212c43692a5000e38a41a680088347212c00481790b7905760fe87810e5d008e03285c2800f050c425886d254a143c003802302ae413c004886d254a170c8cd90c680631f04344803082af00240688d3f0e6207fc86380730063168c2ac4023800e212c0a18b97014e303c43692a50a1e002424d8023006202d406785bb01a216e45bc8d871a7e34c4021837114ba297c4a68d571f0204542c281a90e423acc62e4031800e008c4368143254a212c00484af093620240538051172e1b946078ac7001a213c0ab8b791b0e010c1b88a5d14aa297c5308d21129a00144a58f811faa14cc2ae85971402280c50289730346350c9948be517f6057414987c3049239f40188c55254e218496a415d958e00241da807318620574554806305aa103c15041a39096002425384af172e303c43692a5109e16c40f381ff03ee26ac2a083b500e6028c15f8c3102ba02f4a0d82d482af21b495280090c46)) (q (ReplayFast.packedGroup 6 0x38a4545921303ee03a433984ad095e0ab402780ab04c604ac3d682cf1a860a320ebc01d03e20bf2018c007006200747ec81d6847700240b58de9028d0896004821d9a46316a0ebc007003a075c3ab850f0e5a07aea958c5a83af002401881d71cde001c00e86950a1e337462d41d780621d5c00481d7114e4704257872a83af00c43ab850f03ae54ac87641d7800e070e00e8c5a837f0ac404141139a6e22a47378309154d025e62486a30d4e365c61e403180621d5c00e9273012e03ac00e8097000e2e540898c0d0ec6094a089c007003a2e5404b803124e61d5c004811301a22a0c69f8c610eba094a089c007003a002401892730eae09743138b770c3e18440598c2f0bce12b404b85c3022607fc0fb91ad03161caa0d9ca27144a08e44c985d11d7619220c5c661000e3124939850f001201942ab91610d3a2fe421f816f036e1bcc51382390b9e08942e84113801212b42e18fad017b019419340978062007493987570012025c0748261017903a6067838b03fa0c9205ec007003a303401892730012025c0678757172a1da43b18c6118a625ac53191fb017a492c073885f1251039ea42954f240e169a05ec007003a30345ca876920ae3182052c333066a081410480e701d2014a04bc007003a2f2c018927310a61d5c0048b7703162e5405e8c0d0ed21d8c6308c5312d6298c03980d1006a0c9499483a0806b49cc004896b14c601cc0688d53000e143c0fb80a5094e1ca40d985bf0226183c42f92a7012e3f4c0df803507e6454c8968aac812f2f2c5bb8c2f01ca00b407e883b225a025c4438c3c836700240fb80a5094e25ac531807301a2354c34691ad02de1bac42f92c510ca03f455681a125a10296004896b14c601cc06880a50b861a34089c8650c7102f61ad800715861d5c28780090b6212b412e86110c3e179c6178c49016603946d18a1512da2724660833720c60834102823b18a63eec089811115c21cbc15881b3016a07dc2e180a3235a02f461e897105aa144c1c1418b806200749398757001207f467a8031003a49cc0fe800716ee2f2c3ab850f0012013c0c58e291aa636fc25784a717f2219461781d70256298c66f8d43064e45c40b68be3078e1034a628d830d46270432b8983038630f20ebc01d00621d5c055c6b7000e30bc5e58b7717f20d5c9398d530a1e002442f92a7107649c470d80ab18921a8c5038aac8317001c00e8c0d006249cc0fe8bcb0eae002462982650eb60d2c1c28c6117f201fc0958d4317c610342268c2f028610fc0d483b48287001c5e58c0d18a649cc132834b070a2fe400481fd18c201fc0958d4317c610342268c2f021e31240a186612129050e003927304ca0e145fc800903fa318403f812b1a862f8c5e5840d0696062c79182e504c6080c19981431381062e5f19273070a2fe44ed89b923c61e9422e410f800e2fe40048c6100fe49cc0958d4317c62f2c372810f1a4e276c0a1c9b91046478a095c00901a2337a03fc4af00fd043e7df8f2681ab199c0e940ab8012350c06880831ba601cc0b189cd27f5029e6d88dcb1a1502960048b070b9100c60038025803a319a006c2b31c4d001e436884b02864a940538c0f000e1dac3b2875f172e318c62a81fd1f11001e0a1884b014e303c43692a5001a002400380ab01aa00940688031172e02945458d3f010a087463140a59096050c0188b97004a02d40068007189603545bc80a5179a029c607860701560d7c43b8a55000a445c6188a5f1aae263443692a50c7a315408780e10255043e5bc8c4b021e29f41b48cfe8257212c0a180a5179a03545bc835f014e303c0038c4b0c0e02ac43b8a5d199a29546548145004a2b1c43692a50a1e002406e812b01ae159c39f41459dae2a5a095c84b028602945e680d516f2037401280a7181e001c625860701560d7c43b8a55131a2974666894d158e21b4952800d0a1e002403d8a4501ae1d0c39f8331028a267c2468e390fbd035e25980d68063009405a81431096029c60780071896181c05580a5179a03545bc835f10ee297c6ab8a5519522974666894d1a422b1c43692a5001a143c00480432402088408a80e101ba06dc0188c551cb232fc25982c101af3d0425d81d7010500c6070884b1896303c303835f10ee29540029117131a21b439a80d700620cc44cf92a681af212c6078043046a181c1af887714aa32a452e894d1a4226ac1228ec305360b4c0f589eb0b221312012c00d0286212c0038c4b01aa2de40528bcd014e303c30380ab06be21dc52a8005222e04ac0c580d7172e009437d8c54844315942ae84ee81af212c43692a5001207f41c28bfb0ffe19842e184af1a862f94193840d078e009a012c1431096029c60780071896181c05580a5179a03545bc835f10ee297c6ab8a5519522974666894d1a4221b411a8043041a32fc6ea83a10b0e26ac19b8245031a0b04012845501ad062e0a1884b001a001c62580d516f202945e680a7181e181c055835f10ee29540029117186218f443092948257050c425800d000e312c06a8b79014a2f340538c0f0c0e02ac1af887714aa001488b8c3110da4a9419281e703fa26ac5cb820d10ca315206ac84b028602945e6886d254a002406780d506960d740c5832481ab001c006863d0286212c053812b183230c443692a50012033c0558c0f1896) (ReplayFast.packedGroup 6 0x58c31c80d902d71a742ab873082c7001c00490c72962316a05dc4bd0012409472c8b77146e033c4b391ab03b23122055c4e1000e2f2c02a850f0046314c5618031001230bc91e8b770176058c5ca835b041a010c055816703ce357c12180e101ba268c6738ca91cb237540a287cf09761e8c13581dc82cf1cc47c5872e82c7001c00481fd070a0c94090c0d10223059c39840bb800e01540048c2f247a2ddc2708bcb17f20d5c05d806f0d12155c6248c5b000e00d461e802318a6143c0048dd30f361cc40fe8b950f2208343f180a718d102ee0038bf900aa002491e8b771796198428781b518ce316c20490c700e6312406880bb03fa1cbc6a1878117c631841e78514817701540038c5b081201cc0bd800901a248f41d0832280ab002425784a70b7601549ad832700e60194052c2ab000e00d476d8c5a80fb12f4004840d089a4d245bb80e9172901560048f6d0696129c00384ad181a16ec2578035187a008c629803103ce07fc0fe81f7218e01cc5ca8c4902de1bac06d83431796083419b8d5f138e010c4b38b77235603cc6174035804600247c98035254a015434191ad0cfe07fc03e80a51a7e019416487cc814b34c4004407d80fa386202ac035254a001c0118f930012143c02a8c5b00fa132202ac6552106374c02a40358a1e002434086550d461974003803b18d2008c7c98031036a25dc46980350b7e170c38184ad095e312460680a50f4a1ed43df909f02c631c463040a580121a0405d816d0bc500d6340865d275205ac0908a691ea1008e003801d18b6007401a8023254a143c3da87490f35028e68c91c117f22f8c209821b1e95020600488a105da227a011c01d10ca001c61780a516ee020401a87710ee630345ca88671796008c1ad80e50086179c01880070a1e002405a85b7022243fc4bf8979040a253400282211b4612d435180a304a1008e0528081006a1dc431c8007185e00d40f588670eda1dcc05280810012217c0c78ce30e62008c19341eb801207fc3938338831f001c5bb80090742097419281ff218d029604080090c5218543118627031e001c01a8773172a1db489d88671796179c63381eb17f2094c06785c3291e3c9c05242538bce1984052c0a510be4a9a0f5c0070012033c2879281070e0c9439281ea814b1064052423b880e316a0c8c0830b7d059e8498c5a8147001c1ad80e5022243fc4bc8209000a368c554864312be014a040c007003a00d43b88c0d0ee62e540408b770086354c3b680310a1e00244338865179630bc1ad80e5047602d4068811121fe25fc4bc8203041208144a68ca9000a08846608da3096a39e40c886a3016612cc0298d6f1e82028c4af807103fe4fec3218167187908ee0048e6d0b7e17041d085530e4e4ca2040c007003a00d42878009019e17043a487230101075e44b93bb194905966f786ea8157001c62d4035800e002400e885f10ca219c6348c2f1796098c63392a5006a02ac9098b9501a602cc0b292b9070e01947b6872a82cb00245bb8d5306b612746d18be3142a2724660840b193e03c40b78d3081a70024863868d29e616ec06940ab800e00744338bcb10ca30bc42f8c6900122fe4896883b01562ddc6a980e524e2221c6248677187902ae330801d000e00240748261172a02ac96e80a48157002406791fb0d1a33bc69840a586aa001c6068c2f189202cc4cd85610aba29d46e48239014900d600e8263254a001c633886717962194617885f18d2143c004803517f244b441d825314ea372411c861716ee03a413093ad172a303496e80b306aa075a01ac01d04c64a940038c670156219c432885f001209946a9828d02ca0a8425684a7010616fc19380d30c7200d40e5934102fa08ec34c8aac8543002439594f31ef601ca0b2c01d000e2194617886717962ddc0728263254a354c42f850f001201bc257896b1ba6170c9a08163178a4ea40b28654851b00244ca84af0e5e0c7c2e142658012033c95c85c3095e2652131c01d0012098c132828d0e56229c14dc4af1a310a360038fd884cb098c003801d10ce2f2c4328c2f10be31a40048bf904ca2ddc938825d18921efc8674265800e00745fc82630a1e02ac0da8bb110ce2f2c4328c2f10be31a4004826106ce4b74624809727ce15846ef8a7501b6372411c89f10b9e080c2598f410eaa030c37587cf0b8604d4257896f0bc6051c5f14263800e007428780ab036a2ec44338bcb10ca30bc42f8c690012198434986810d2a39bc3458c3d14d253cc62480971c6e1cb44a284a70b6a16ec60692dd03f6234c0d98dd100a2318451d883b073642b401c425d800e2f2c634850f17f220ec30b8dc914ea5024129c51700561a8c128c6551879075e25c80a5a00a0292055c1d7000e00747ec850f03ae06d4055801d000e2194617885f18d2219c0048e370e56146c02884af062639bc03988d3114e470468c817702da05cc692883b073619742f38c3d155a177c44341d7815600740038865185e217c63488670a1e002463392a503ee4544397872d095a12bc3d28c0d03ae033c1c383271a862fe489682b922e210140b68be323f619746248f2713021cec8f141d7869607dc00e8b9510ce2f2c4328c2f00122ddc6a983a101ca010c99480b501a243fc0398203055a19ca055c01910ce219400e80070012087c0eb8c67254a))) (q (q (ReplayFast.packedGroup 6 0x30f462486a7116229d46e2874114ee390460680a7046a4a94561889f01561e04630892d0176164403584550a6e19a414f82bf05e902ae01880070046314c01a8c3d0d4e22c453a8dc50e82080c0048055254a02ac5fc8d1908f211ec25782670b7a170c092804e8157001c01a8c3d0d4e303402a8bb1254a008c62980310a1e002449788b1185e29e470480ab017a12bc0e785bd0b0a179c30a86f7036e2dda05ec009238201cc5f181771d6e349430a8b76815701c403685e2814f001c02a92a5006a30f40118c530012029c60680ab0cc21a54737868b14d207ec45080bb0f020bf205dc031000e31a462486a708b6318449687d10b2202bc22a88b123e629d45398a771b8a264c72087410c9201ac0c0815f057e06e2055c00700aa136495240a7800e0154952800909b202963c3869514d20752047c20d014d01f611d800880ab001c0118c530062143c004805501562f2c04780bb181a4eb45bb807d172a0834812835b185e425430780d11a2a35bc04181ff10c231a405280bd1472272465f810308164bb45f140bd9baa1f3c56c8c5a814b023c0048055000e008c62980ab17964eb45bb80bb181a01f45ca9025185e4254068860f1ade07fc2de84af1a2a0e848bc914f014901f6003802300aa02ac5e5808f01763034629800903fa02f42e18325212a12bc1a58385185e350c5fc807d17c502f60118055000e02ac5e5808f017600249d6804f16ee143c0da8c6718a6034405e8c2f0c1e34542de8d6f010612bc0d48861010e31a45fc835701ae080c5388c610f02050a06bc0070ce609f462d40bd801203440fe8007275a2ddc5e580bb181a314c01884bd01ca17e473c908d142a080c4e480bd095e01cc2538083010e19cc13d82ab0fe20c8205ec00901a2001c08840bb93c60022047c00701562f2c02a802318a6002405d81fd03ee2e54106808f181a12b480080d90b85023e00380ab179602ec0fe8b950046314c02a8009041a02f45bb835b03ce2b0c018850f0086316c6af824301c203744d18ce7195239646ea81450f9e035c047879a817b00c4003800928c245ac60685e70c2a30bc05989e48177001c0558bcb00aa008c6298009017612b42578c0d017a033c19293291a860d2c5fc8be300fa3ffc61740bd801202ec00384ad181a12bc24d8c4901562f2c28781b50046314c0188b7715f602f461780e5097a40948838b950b2231843c080e2817b002405d8007095a303425780350a1e06d46338f27189202ac5e580bd01c6318408280d11ba6316a082c3272652350c1e38bf90a2a2f8a071c0071892319c404812b2652392408740bd801202ec2538007095a303425780350a1e06d46338f27189202ac5e58c3d0046314c391886118d24b1435380af18c21e045ca820d06b6029c62d8bf90f364ca44ca882b01a2020c97c80728177001c02a80e28157001c01180350a1e06d402a80bb015602f4071c0090242170a05ec009183a2ddc6338f27189230f462984ad095e303457d92ad17f239240db8d730b1d02ae0038035187a008c6298031001207fc0fe81f701c612b425784a7015602f40288073286e0ddc6fe81730251038e071800903ee07fc02a850f0b8616f405e808308021caa071c00903ee02ec02a80070046314c018850f0e4a1ca42e185bd10d2218c06880830bce30bc0598c691ba634fc7a0934f1bd502ee02a8007006a30f40118c530062143c00480bb03fa278c9d680ab0b7a041430780e3185d02ae0fe8b9516ee303402180aa820b00244f181570f221caa071c00700aa002405d93ad16ee278c606850f036a00d461e802318a61ca40ab886318c231a49a08c9a8177015400489e30012143c00380bb224a0dd432d80d118b650e483484af266502ee0038023172a02ec0b38c5a8177001c6068009183a2ddc0218035187a008c62980310157126c606886310d231a46178d7f231e12f47fa40558a1e06d400380350012015405580bb1f6a431a05dd35b02d502ae05580550a1e001c0118c53006200240ff81f7218e02ec60680bd0b82179c0d186151bfa30bc0598065098e258a05ec009000e008c28780d1010601cc7a0886909ba2cac62d40bb801207dc0ff90c703fa02ac02a80070046314c018850f065230bc05980bb019e03440418af300e6218c1e58f4118d2318425987d1113902ee00481ff218e001c0fe81f700aa0ca40598c2f09c231245ca80ab0cc2143c0da8c67006a30f40118c53158600c42e085e70c4e09dc5bb818b05a202ec103820b017a00a450682391372289c87b86ef0de614cc0db81ad17f20b548b08a0104660f1c2ca87a9112902f6003802318a600c4561850f01c6037c1e884c7113902ee00380090b82189c5bb85e703ce00d461e802318a600c428780bb01b602f455a84b31e8206cc37586f3026a041c08286490486269c50e40bd801200c42878a0d1422264c66686490e8604d425982108177001c01a8c3d0046314c018850f0052284466684c70e8102ae02a8007006a30f40118c5300122f2c0558c0d01762e5410680bd03fe07dc8638329189230bc06c85c10c4e2ddc1ad86ec81b3001c61780310a1e0024067808316ee2bcc7a080e50966423205ec0070012048405e873081771e1c64140ab800e2f2c02a850f036a00d461e802318a6002427080ab0b8e02ec5ca80e903fa) (ReplayFast.packedGroup 6 0x22607a8e47034a17944328088820b134c74940ed8722442c1968159094e03cc37540c981c620f40768391009603246528105168e416c68c41058d26035ca3f8105221604bc24f80f2820b030c265910e81db101c79a883d20061ed414084ad24661a5473780d711361cc45ab85c11eae02241578ad30a4e14148b78123023e2014970847c8193033406440e38d02137c88f8b470a463462070c407107a47743da90ed0e5612bc2538d191a363b6c7e482a91cdd03767d2911881b31a4c73786812382056c4e540d78d2639bc340827d1ea9034e4698d691c9103261c8824c818f13442cd850a817721b46368af318ea179c25685c1019e213c57740ab9a8e30e2022c5910be212f437b8d7709de06bc022895305f5022624b808881173714ab3408989a64c3a040c08d01121b72019d30901924e42016c7b5005a351c34580811f9234b49ab402d9a461ed401683fb26ae3f24257896b07ea3aac496402d8066348c4698081122a00b443380ba805b31a46248c3d0d4e00b2019c7b51c6e1a0445f8ea50dea020401992c90b5a12bc8d940818102007404540818f6a1a2c7e4808100e201b41f682b5055653c470c84a71db502063458fc9127e007469187b501561dcc06990ed0e56213c25784a701023d346fb8f2881571a2c7e4893f003a348c46987b51c6e031c3ab80d90e62386425780ab238202044278e65176a2e845d38ba5173a1ad42fb80d71fd903663ab868b1f9224fc00e8d2311a61ed43938ad31a261e7405587cf01b2213c040cc3d18c2020463440d997622ed45d38ba5278e446406bc9d32565031e3da90ed130a2b4c3ce8ea5018e1fda069c68b1f921ed4691877321da1cac25784a723823d34433836720520ed42f387031e521812045d2a50f6a38dc691892d0eda3f843f08e3d0f362b4c1548df91cde0a5c04580f88177213c43692a50f6a38dc5d08b9b0066351c5d78ba90eca181c05d8a751a924b9c3b990ed0e5607ec2578e6f017b34647e440bb909e21b49528d4717522ebc5da87b501762e7494280ed1cde2e9c9d786a70f9e456a05dcd471752107c64e899f0f9e2e9c34086bb259100ce178803281033f2431e88ab0f6a020400480ab185e1ad40168c530176278c60640bb8fa237fa055c009212a183c0bb85bd1a2a35bc25782ab1db5022e00488a723820fb41f784af12d616f439587310b864a143b982010c461f5a016c63d1156001c004802d16ee022c5f180ab0f6a02044338bcb083e3bd453a8a73137a260c4c986450cc23f241e383ab04d61e743d0857b22261afc39587310b862ec43b981e7016a019c18c40ab81162f8c0168b770c7a22ac003800918ce4a9405d8867017a04345e5408b805a2ddc31e88ab000e00244338bcb0116319c95280bd250219145fc8f9d132629cc28b408b9156001c00487b50102022c3308e6f0c8a4ebc4c987cf1e89022e0048fc901ae0fb41f786231add00e605a8318805b22ac31e8101005a319c0698bb10f6a0204003800910ce022c01c8c4901ae198434a8e6f0c8a33742318993230a289405540d78f6a00249428fc912d6470201ccbcb1156351c41d8038811700b463388ab0f6a020431e810101a6219c5e58bb1001238dc5f1808b1c1e3bd457d810914f6351c4a58d6b17f1022e455863d020200b463387b50102022a069c7b5010200246a983fb13aa219c045c865155900b6939888f0c7a22ac00480d7243e4b147ce80bb0f5a1db44b587e1005a034c1ef879b0542022c88940d7a4e6219c0808d5310ca2f2c080863d1156001c6178aad1b46386c0728a0d17f2221c4c9840b0c9604d464f40bd8cc24eb479340bb91a6487c96287ad0eda1f8473e814f0e5502e638887130171021e9c184af010d02ae3b6877118c23dc460640978fae170a02ac9931419012668c813e80671efc48c896b0eda34640248032806b1a8c32b8f2a800f007400340319bce434a011d0b70dbd001e01180070a1e00246298035187a01549528097006228dc4b38c5b0f6a0a048e78c0d189246ac51540a79206029a018c097000e0154952802318a600c42878009015602f444b80bb18b502f60038055254a02ac26c800700aa4a9444c8c5b012e001c02a92a50046314c018850f001202ee140879b181a1f3c6798a2a8157001c02a82252549029e00480a385ee29a434a8cb8812f01549528009012e234c0408a690f921efc34a94091a32228a040c8d30012227c040868b27cd025e0038c6900aa2ec49528035187a008c62980310a1e00240538b950156303405e84c7125e30bc05d80d7199a29dc45880970d16433c3078c610b7a12bc05140d7800e2e540118c530062375406b40bb8012001c0118c53015630346348031006a30f42878055014e2e5405e84c7125e30bc5d892a51142229c330868b189202ec51d8bf92042023c06bc869179502f600380551fb24a92055c007014e0154952850f001212b431d8c5a814f001c02a92a50a1e00247ec80a70502316a053c007181a029c634805517624a9401a8c3d0046314c56180310a1e0024263892f185e02ac54490cf08ae183c5fc8c6102ee35bc14983ed17c6104c2fe896f027204ec09b8e7714ea29dc2b2848f1b8a390410785390a66205a055c00700aa029c95280090156226c10e40ab8a1e001c0118c5300aa31a42638031006a)) (q (ReplayFast.packedGroup 6 0x47d420681b390c62f020d7c0ed174e02ac0d6c3eb088200220d4c767048d064645383bd04fe39ba0b8c7e311fe1ebc6c791c107de335478341678fc623fc46888451bb2059c2d3412b803a30f409581708147240c0514181815630d400e8c3d0c0e02ec8018c028257007461e817318720fd41a38fc881b31a5406c40ab803a30f44268175182a02ac0958c41003a30f44258315187d055e6969152815702ac5f7801d187a0d940ab412b82562f04433819101562fbc00e8c3d11c2060461b87d1035a297452a898d116233340d488b2835b300c00e8c3d0eca23844258877109e30fc0f78ba68353064461b87d10352007461e8181180602ac5f7841d08361b9472089370b1210cc1ed41a98302300c00e8c3d03221d9460a812b178202ac5f788e1171603b45d380eb034644941ba877316da034461b860d0e1a27fc52e88b7199a34cca258c25034b183c6b741919876007461e8c15032205ca0d1c62306ee3c920c8c93f187104ae00e8c3d02e2007461e884b0302300c00e8c3d03221d940558bef06b2238460a86e5187e411c4578b6d0e1a295461c87b513aa04aa0c8cc3b00ca30fc0768cfb174d063e193832303fa1aa20c0c01d187a212c0c0418b9fd206420c0c009208e278a0abc157174d05ee79880c282eb03b45d34173909630fa0b8c84f174d05ae2d2877f107d01e6142827f00f2003c28e8e5707c1059e2a8854482c710ac653415f924616742d1800f132a4ddc21b830326e9056e00e8c3d0ed61d846018019186d02ae00e8c3d109602ac61f412b9952263400e8c3d217a04aa058c68900e202c46bd85bc82b30734311837b1485055e00e8c3d06da0dbc5c581f916d903b600e884f1879025e61f8065803a212c61e4035801200663b88a83003200d43da84ad1c5205647824035803232f42568e290ee23c143128ae1150601948d1809101da025c3b88f050c4e12b400c8e2915062b8403291a301223f3c65e82b1230e055c01a8e710af60f0442f82e0812f025c00c84ad1c5232f43b88a8315c201948d180911e0a189442f8867228e055c076ce0501d9055e00c8771095a1cbc266815f04961d5204bc7711e0a12b400c8e2915c2189442f809701db1b84952409780321dc454184ad15c201948d18091197a3c1431292430e5e1bf401a8e0502e2228c0af892d04ae095423e4065803212b4714877102ad00d60bb8065012100663b88f050c4a12b43978a8300321efc01a81f7254900d64338771150600643d68d3f0f7e3c1431386250bce490c6e684ad1ece03449c085c300ca05bc191834b10be4b148388aad10962f346188b7901ca2f346188c4b18d603b45f2401990be219c3b88dcd1e0a1894541801914d212b45708e6f0b8603443da87c90c4e01340af85e724861cbc0198035125a46f44bb926f155900d6068839f15a605c47a68fcf1cde0f0c15392f3006614bc51080351222213c55640198ee23c14313804d02be18949218dcd095a2b843978a83003207dc04b885f1ba61edc49280d10b8601940ba816f06461bac0b1815b10ce09641d08a6b01f9058e19f923723e2120c1d0415fa48612b43b88a831d120ac42b79526812f1dc4256872f03ee2b8454191a30dfa170c8c281be80331dc47828627009a12b4570872f15060b5c7b38ad30032056c8d186fd012d056e3b88f050c4a490c2568a830602056c3aa84d10d2d056e3fa95270ea6141a0acc6252549055e54187bf10b24a920a7c7a10f3a399c2bd8b3a829b36fc07491e4828b16fc2de80cd095e178a0a1c4af0d7d034e4698e4921964f9c00480d3027e296462d413f9cde0aac34a8c5b0fc645ba097c439023504b64268c1482572db45ec835f11de107c87585ec824b163437484e708c1048e35285aa82431dfc256861f0b4a047c28681fb0099047e30f8119a18e334a005ca5f1c1229544c6800a822f0dcc2d1859d08622c8a088ce7b0b7e17042a9869d02de332a087cb9915210436117823105ba0b7c7904109935a15345174107829a0efa07ac0f5037504163ec82091f3d03d6162899081db2e047a340638b26018c50240e383721bda06bc34118c503260ef822c81131ed404483f51479022607180d71e6a234c8ee8089107a28ec44780ed01ea04140648bae820b28ec8ee8f35107a022406b80e301da213c07ac8d3111e2b0c6248c61181a314c5bb8c3d0d4e16443e880af116219a43328a771c82362c14f82b7147e1eaa076d1dd14763e4c07040e3880e477497940d7880e477451d86d925e628ec011883d23ba035c5d88ba917422eac5d284f31cbd035e51d802301ae477407180ed109e3032076cf3511a6477451d884f185e4b4c0708f931879038e8ee884f18a5035e41e91dd14762bec01192dc8193213c5498ba917422e9c7d286070d4e089c458408994761d5c07040239e6a101c30a81d70046038c73786930d02226c064808901d9032613f92fd275e3b6c29388651e15008e79a861503ae101c41e91dd01924a141f28e6f0d261a0406b827f0046030c07983bd08ee11c409640238c2a127c2658105221651fc01181190a09032630a80c881db101c8ee802d0f220382071cf3503ae038a044c08901c7229c14d85bc81130e440718407107a3cd434a8e6f0d26035c44d830501da16ec06181050112003c36f92e127ae20842bb81170bc9) (ReplayFast.packedGroup 6 0x2ea447c8f2f046a00240f5887303ae2ed401d800b10be51dc4f289631bba0b2c50682391326289c0a48661276e2ebc3e9804483af2e7c1b78b5f11f23cbc13b834b0522219ca3b8fa5175a0ea43c0840b1fce43b41a484a703ad0a46597886717550a3643482768447171c04980bb1e5e09dc101822328ee0a345d0875f13c90a367978b9f06de2d7c052c00903d6189c05242898cbe002a13dcba301e738b45d0406b82ea083c077806b02cd034e3ac8740817f03cc05f401d803a034a09fc01d027d063e00e818e80af007402b4277803a31ba033c01d00cd02ce00e80b280fb007403e4267803a0b1a029c01d00a5099600e8d7e84c700746a9425d803a52b212bc01d1075095600e936284a700746c24251803a4d02126c01d258900ce00e8032849700746974247803a45e2121c01d254508ee00e913a8467007496e4231803a4a12117c01d239908b600e8f9c8453007482a4227803a2bea112c01d15e5088600e8f3c843b00741d0421b803a249a108c01d1729083e00e8c48841300745614207803a2fe2102c01d125907c600e863683df00741ce41ed803a0e6a0bdc01d179505d600e8c6082e30074492416b803a24a20b3c01d181904c600e8638825f00746174129803a2ec208dc01d16ed044600e886a81ff00743c840ef803a314a051cbb30cce2ea203cc01d23ca2f2c57f8bf880ab1f8c01d87ad03de1e6c02a890b00f23edc051811b0a0615e4368844b2226057c57540a38fc60154485807901de1eb43cd816b297223343de933e80f3015448587e30f5a1e6c0f7803b249a167488980792a9a003c22194b880f3015448587e30f5a07bc926859d0f3600ec2d1852d11a2140c380827902f6002202ac05501de07bc14287e30f5a1e6c03c8443001e15bc460924c80f3007402a80ef014607bc3f187ad233a1e6c03c886101fe3f9c398877f0f02014417f83bf0636454c1f4831f0a9242b404b863281ff007402a817103de1f8c3d6919d0f3601e42a3933081df07bc3f187ad233a1e6c03c803b085e24347db81bd02360bfc7d440a3801200740f787e30f5a01548ce879b00f205c4430803b1c5a008431c88c102ea0efc088854722a5015600e80ef0fc61eb43cd81ef007604a43bf8df9025e03e43988547267e015408d890d20924aec05180731e324a9202ac7e30f5a1e6c01d81ef025e03e4398911302521dfc6fc87810eda1d5c07f80ef00aa218405d800b249a11244698d8714aa32a4002886323ca504c14881ed23564fe2097c7e30f5a1e6c01d81ef02521dfc6fc80ff10c21e0402a80bb05b2218c167844b02ce212c69e41298f5a04a207fc7e30f5a1e6c0f7803b01fe1dfc094c72d149a3f9a07fc7e30f5a1e6c0f78df904521f8c3d6879b1bf203bc43081ef0f0201440f8811b121a218c225812f20924aec42280f9051211cc39880ff02624cfc2dc812883e31e043f187ad0f36218442f8df900aa07bc92688ff109620b2077c8610fc61eb43cd81ef007615e404091132969015607787e30f5a1e6c6fc820510c200746068c490a1e30bc059885f18a6377402a81f0840b07bc3d687e311fe01d492641f1803a00ec00580b318ce3c9c32241ef8f5a3ee20f5c01d2549078662e884b0385077e3ce80790f3502fe05f86ea83bb00740c292a483b300745fc8e650011075e0f8943683ab213ca648b9e839f00744938108837f007461790551b45060e1fa8182815f238c057408b8fa2022a052c0a519a506ee47d8f60837300ec00541b593ba29d486884650ad61ae407a41b3808640620d7c1e118f906b60ad8a0d2355065e02890ac83131a9c0ad8f448303056c53940ad8aae02b20bdc79b19221484583807282eb16f458585570a921e6a0b9c50f0c89056e4c986670293001c32241439dba01ca095c5f10eb6258a092c14917c500fe01f8c6881db05ec2df40ab9d821e843ce819d0af610ea04bcf211d0e1eb40ab879b00f20efa032c6ef0b9e157c2eb40218f5a1e74716879b1bf24932005c17500162f6405581ad012d002e00e8c3d02562fbc0768ba700160db41b78b8b16da00846b88008804303b40fe8ba68017019461f801d187a02ac61a80ed174e002c2ff86070c1630546018b6d07f65182005c00902b6019461f812b17de007461e80ab186a23e40768ba70042104c4558aaf028621dc1fd8a5514be2984005898d1c12252c7118fed0ad63cac801924118062db40db801308ca0494161836282b7019461f812b17de007461e80ab186a23e40768ba70042104c33080090302050c43b8a5514c226344a58fed0dce11841e3819682870624004875702b641bc5c54021803a30f40108172825b18447fb402181da2e9c0d78bd9036a33943e4853107fa0f1c620801d187a02ac61a812b17de23e4557812d16da182c1b78143004206ca0a1c01d187a02ac61a812b17de23e44268877182a1d5c698412d81da2e9c0d78bd9036a339400e8c3d028604b2010c40d14ae295453089831952252c6c083ab075a118422f8295015200820dacc41101e30ec00e8c3d015630d40958bef11f206d45b68b7f17160db43b381b9109a21dc60a83fb030106e662081b516da2dfc5c5812b17de295465481b91782398c42f8c368373007461e8dfd025906d64078c3b015606d45c581fd0bd230e20dac12b17de02ac61a801d187a)))) (q (q (q (ReplayFast.packedGroup 6 0xbdc17a8cd529c9054e16682f6801b034454587731c5212bc25380730106087c00640e3858e1e8204cc1df193d019e1ef80a51582058c0078151077d015e0a580611e12054a024c2770092015c03a81ea80c30b243cd40498092019c14e806102521e1c13088550445018602481eb00c2083c13b8d4700ad004605282c720b2002c17b819f002101860f58049065a0a7413b86e5049e00bc04c8061114e34640e18023058e1e6c00582f905ed01861a081d700921b940f5832d049e00bc04c8231024a0cac14e827700ae05d447186a71dea29e47048a73130629d411c841f02ce164437282090202115401188a7025e08cc1e38fdb0d5a12e437b8f6b0756038c1368060813307ac024824f005e05d40b385910682075c47186e5053a0cac13b866105ce070c011812f046642745138a230472263404c424f8092215409442498cce00c209bc75b027204dc09d8249049e175475183a3096e1cfa11ad3d7001e0b7c17b412b859a0bfc19c40a58fea0cfa024c04900ce0cac1a9801b176a02943c087731f490296004832b06a609dc0528bad01c207aa052c32d00ce01243e782770616210448c81ea809300240f5827714760a7413b832f014a08d41958353003633c4196829d04ee2e940248ba9012604ac5d5802d00ad012634586230b7a12bc024434780aa070a14ec32b190e0a74094423d804a059c0ba820f047602cc11985910cce056c11e4343a126070a1a0c0a704ed038e372812f04661ab4071432d865a07aa052cc87014a019a19fc2cd0f350cf67e482f7058e346219cc2c3066f0b3416e82f6866b35bc06683b486630b1c17b432f8046015a196c7b500ad0cae0bd884f17350c6e0a5800a862b1d743ac821086270b444f142e1a4de070a16dc78704c1052642781490d4e2ea213ac0831a2e19cc13a8d6e85af054c17a42cb86ee1392161c2d305ae01ca151c30305b62112150c59d05ba1c7214ec3510235091635182f484570b6409a82f483eb26a42e140bfa47a129c30a923d22d6154c17e935b02de07dc05f41f186460c9c0fe821c827f4edc09f880e803b0844455817b04ae08340bd8207003a0c1c7cf41a9803225ac3b6812310ce471473e81a9085a10ac3f5822b141247f47398475107d06a63b68e7d1da2048c75e83bf028e34c20c6c20d1115048e253872a82431dccaa94115878e0f5c453802481bf1844256900115ba2c1c1fd832900e20bf205bc3731e32057425785bd1c5a21a409840a385c20b2c007409585ee4e5400540919efe283c6cc82f480cb02ec13281a30129012e1618b788037217c189801a8083010415084fa8083048408f87c3062d006e0f5801b17522ebc5d58bad12022d4c1e38447173a04a40538b9f11ee1ed44318d230afe2e6c15a8f3707022df2014c72b0e621e1c569401b8372006c5d08bab016e04a40538b9f175e23dc372803b0c0e21dc52a8005235621845d2401b814e04a4372803b173e2ebc47b80b717562a4c0dc80a30082006c0258b7d05e621845d280bb012621dc52e8a5514be29847208d21000a38244a5824503524914014820b0e7a24dc6cd82a300ca1254334818d0771012e0dc8315014e04a4372803b173e012c3c38b5f051a06dc43b8a5514be001470488610dca04a45d28093248a547c37b401b814601040dc80b70252029c5cf8baf11ee1b9401d85e7003621dc0258a5f16be355c70481b7022a02d44308ba503e2048c3308090814706e405b8129014e2e7c5d788f7062a1b9401d80a30bce21dc00d878701be18449bd40df94be382452a80050bce1b940948ba50126491442684b31746141c31385851ada2d7a00dc0b70252029c5cf8baf11ee1b9401d85e710ee29844a58a5f1c1229540028a5d1a422eac54981b916fa0bcc4308ba5012649140148d0709820c6c3138b5f036e47d456a8aa90ffe43dc06f86f70a7a006c0fa8667053a0f4a18dd37b0251028e43081b9016e04a40538b9f175e23dc18a831b16fa1b945d280bb01264acc52e8a5514be39040028e09248a12cc282858516ae28d43778da90f4a2eb4051828117450c6e37287871fd614342a78cd300110c5609484ad26f509ee5d481290bfe181c13d431380aa2eb2053c0a703d50c1e36d817b06aa0842182c8190a7e2072180c2850875062646c818881d71dcc07541dfa33a077a17fc06d19b90bf631e869c802b18f400a40178c7a005a17dc63d0a59002e32e800a85ef195400542f58cb2002a0a9c15300150bc634c800a85df19fc00542ed8d06002a0a5c14b001505460a8800a85cf1a0400542e58a3e002a170c6d700150b7e363800a85bb1b0c00542d98d82002a16bc67d00150b4e33c800a85a319dc00542cd8a52002a165c6d300150b26295800a858f148c0054105884a0412084d1590211053612a949c81d703ac0a6408f86aa023a013c8f9004d0b0e4d5802485832e4401242bf84aa4c3210bc61f042d0ade3c0870a83331d940cc4077998e01da158c357082d0ab64728df0851f239c14742a7a4ea0092063c777018d00b601680088543189c4a4429fa8de009214dc69320b50a563dc93e085274ba40124291a9560092146d47d025108d6a168166844750ac01741d7a63e00fa05bcc810251011605b82108077213c7978b9f06de2d7c01d80a5174100ee1468ba50446024c05d8b9f06de) (ReplayFast.packedGroup 6 0x3645ce8027133a29d46a488770ebe03ca013c0d9000201dc08e87bf04f6016417388a7078e009c25681f5062d009e5da8b9d08262eac5d4803b17421d7c43b802714aa2d7c4c693eb0d46024c17a82f70c2a3ffc1a2819b01f6179206cc00100ee04743df827b1752016401d80d901e62ed45d5875f10ee29544c680051b6246ac5cd886917490366000811d01862eb203bc11d00020814691926e80b3213c02c403d8eda1efc0918fe112d6006408e88672382229c73780d902420abc15488651d7a01dc739803d17a5016600c80590f7e364c4b5811d000200ec5da8ba1175209ec06e8b9d082603b4353899f14ea29cc6e48d49132627e40038b7d0c9604d4433876d0f7e396c091896b056e381408e8b9d176a2e6c7a380db0dd503b63b687bf02463f844b5801905ce229c2f182b5012a05b40eb8b030fc20bd42ec82370ea9037600c8001023a219c8e088a71cde1a542da85bb02421c1c0f6819680b3000413382051a462a7c5ef8413109e0474000803b17422ea430380ed00b1033645a840b0321030e1738bff040a1ebc45391c101630b1c005805780ae05443c7409f843e1d52045cfcf078500060008863011624fc048c11d05c1022e000886919d20474048803f040e000404f8125025e05d40b380b114ea219c04580ee816305d42fe87d110ce03ba04fc12f02ea00fc0b3868b10ce03bc04f826525a60372048c0010d1602443119345111205142de80c3019a1c8c393822f1ade079415588a6812302c408e8265029e29544c6800110ce213c04840b1823a09940a78a55131a02c4087414f83aa07ba087c11d25e102c6000810f0d1602c46918867023a088c7e487b5009e099463986a305ea05b42f180730eae03fc155814f0f3a097c3e7834b116607bc9e58d3502ee2fb46878bf682ef388c1858d0f17ad043e13280b1000204744338c5f021e29d46a48bf5175a0d940f7410f89264c72058c68b0162027e311809e81630004345811d24de1ed47e483ed23820fbc2578d6f0162170a06eca9f0d160ce47e488a7067e052c53440b197fe1a2c38a87110e06229c1f791c11f9e16e48258631229a1474007843d034d02465da80dd17490006000868b204e02443da81c28123000408e801a80031a2c0008623012202c448b85a50e42072469b90ce81630244000811d0162081c0bd803f02ea04a400c82db01de0d8410840b1823a4bc40488001023a006416d884f149d0246048893f0386024408e893f24dd0246000811d0d160244103803f0252070c0588125021e04bc7ff80cd168e32941ff8e6b05564d143ce87170f421f3c17d822b12dd043e08e80910252081c0008257007e05ec0e180b1024a05d40b3811d0d163f2473587b5268a0f243118049111205140eb80b501861d5c13e879d0f9e450c7cf8a7514e629ec4de8dc51306252c18c83ab1fde33cc0f440b18c461a2c04f40918002188c345811d01223ffc066819f168e32940588e6b07fe0aac9a287a10e2e0bec2d482d90e32513417a4091823a4bc434580010c46024404f811d0d163f2473587b5268a188c024888903ae030c13e884f0f3a2e845d287cf0bee450c076c9d303dd02c63458b472382188c07682870161024600086230d16317c08e8049013e02440878a751a9207bc4278e0c813f16f40a284af0e46470a000cce90d163404345811d0002095c01f809f0c1e0cbc2de8d15095e070c7e487b50362075a04fc11d025205ec08d82070d160994097890901ca27046e48887130629d40e18fc90f6a0f1c19c81250756476471140018d16027c0cf800108ae183c2de8fc90f6a3454257817700e606c615587a103571c5c17d4001833e027c08e868b1f924bc41e387b5023a012413281ef14aa263452b8983000220448a1802b0f9e476c5eb4001878e012413281ef14be355c0008a61129629544c691c10a62213c55e81b100560a742b581ab17d9067e08e926e813f0474024868b065e09940f78a55131a32a404f8fc90f6a0ce41838ef722861a8c3e782f50f3a05b415583fe813f0474024832f04ca07bc52b898314aa1a2c04f83c70672204404a8a69113e0cfc09a832d033d07be427887705d22eba04ac17702da02542e1409f823a013c0f7868b1146229c11187cb067e3f3c04f85c30e06129c391872905ee14bc046831104d2213c383433f85ea025491643398d1647041118cd5210e4034005432f8d16115c16c8fcf05e90cb66548bad16e62f1c62f80e51cd251a2195c17b007e046c092859f025d0c2e632841317c106ae22f81ab08c106c65b5802b16f506ae0d581b0853b31940158c2c823b0474672869305390c1e5fe8b7b060e2f3a048c0910b7d0c1e5f38d8318650bfe88c88b10d4e309a04ac00b1efe0bd202cc05904cd024604a80910b7905ce4c98172823b0fec08e42f98d4a1a9c619411d823a229a14ecce507d61f2425781c18382170a13bc1310b7d09b6434812e84c30b94041424f860e31fc10341b18362114a111c2231f9e002c17a85472459088e2df85c30e06151c17b41df9b8204842578e6f2591006e427801a83af01cc73785bf02ee229a0cfc3ad17ad0166985899f05ce067c0ef8d19116a22cc02c86a305ee0b1c0eb934e83bf4c2c45a899f0d560b9c7e4930b263a075e4328c2a833f0b9c98588ab040a351444f88a30572)) (q (ReplayFast.packedGroup 6 0x3c920c5c1290c3e062a102c2ef20b5080617780a3066104ae16987b7058e04ac11a403980720cdc00741fb8c3e12120fac6bd084622d20f7c485016107b642680f283d704e401580a683d3030c09d88d5014e03dc49a810683cb1f8403141e185da01ca0efcfe70051050e558814283bb0b4401c8337198a003c0b184c28003000411e40bf800202fa025c0010095076600082fc83af000414f41d5800207820e7c00103b9072600081ce81af000406b4179800205e20e3c00125a907060008eac8363000416041ab8002499a0d3c0011599067e0008292829b00040a6419b800243ba0cbc00110650646000829083070004417417780020afa0b9c00126d905c6000825482d7000429d415380024a6a0a7c001054d05260008250828b0004126413f80024e8a09dc001269504e600088c4825300040f541278002090a090c00104750476000822c822b000456341138002086a087c00102e1042e000816a820f00045e640258002009207dc00117f503de0008b7881e7000461040e18002318a066c00118a9031e0008c4a8187000463540b18002303a053c001186102960008404811700045cb408980022f9203ec2ef0f6202c202ec049077e516c0b180a3059a0a2202dc60f05a20b64725913710d2036201bc61f0eee169402d805d218e0ae415988470fd6071401b40778d6a3aba03ac0a51ee5018e3ce87b310820b3c186405d92461ddc02d85a51f62431a019c1cb0065016e3bb861f00ba4ecc02687eb018e3a4402bc303001d01260a58ee300ad011617b82c905ad00ce1f18048805b248c3f087770b4a3a4454087b3060601cc16181cb1b3a0a84018402998ba000603b80890001008e432812e8003000401480090046240c1104023801200a4107805b0422008c0bd8001007e018c03a87b501c201140ba80330eae1a9c03e81251dea00b453a80ef1b8a049a03ec0c300020f9445380cd0cc239bc539817325f9018e0e1802980c6029a011c023005200041b9800900020fd448c92b91e32044a014c0230052070c0118063a4de00a6000891900b609c452c8ebf1a31008e0448029000201f401481c3005200fc019812900b608440ba80010f6a008c09780b30116018c0928009000e00b4070810701de1d5c56987d1027a1e7438b8a7514e620146e28993057a4044a7694330c9604ec09c805280c700a43da800107ca10a476f88a71cde018a045c045001101260b18482804721a4004802902f6012407d8211006600fc10780450d4e008c092841f1dea00b453a8e2501dd008e014803f041e011435380010046046c3da803302ea0f9411880cd0cc239bc53c827f1c12022c7b8812d02cd018e42a802e805300240008029014e240c03140a78002029c014c029001102ee1c381c7019604ca014c00101760fd401483fb1ff502f625382f081774bc4014c089005102460748008811338c40044029801200a4937804585ce000407b8fc91a3212bc163863a805300249378001005202ec022809100661ed40838ad30f3a1f3c05e8a73132605240168661164e022205dd26f008a00a4048803300021ed401180e101761d5c9738a55131a0bfc3e7879d15a63f1c256802d011102f643482fe808b03dc9374029801238c4937802900021ed407b8e31020e2b4c02280e305ce02f2022c7b501ee38c4014810715a61e743e7800101c21d5c0228091006603cc35388b1109e29d414684ce820f00047e384ad10ce0222079ce3101e500a60048e3124de016c048803300021ed40708757020e02ec9738a55131a00b404484ad00521e743e78ef305fe0b9c19e41078f6a00040168089200612b4096829b05020b9c34a8029230e06aa02dc05b05c203ee00480f78f6a000428481df011103ce048884f175103b605180dc81870b9c06140dd82a60bd40a8800e81b30bdc17a80fb01ed030e00083e5114e2d1c18d82cd0f2e058c6f14045a83a011202dc00107ea016a048c009000220f448d806324dd01de544800080c7060c000405986ea33f2000c001001100f617285588073054416f82f4803b0c1400e403185be003a013c2f105e90076031881c80370a1c08340018002234c69180908003047400d801d000212b40e187b51a4600a445e879c8003006c08e8001040e007409f80270f6a217c43080ef02ce05d40dc820f025204bc0598ddd0062283450886610216253408a8e3f09361cc40f38863009200e42e1401d8002007401387b51a4638b4102401d803600fc000820f023a04a410380270f6a348c102803d024a0f24209801d133a29cc4c183ab04d61e843ce8717104e048c39584af05f5007608e801b0252081c01e8125079200040138d23040a1ed401f82e701da3f240778e6b0382129c02c807710d2084407782070826097400e809393821f3c4c191da80ef1ed43c082b721da396c178952b05ea37e414b80a280b300fc092841302ce083c1d4812e807b00040138d23040a1ed400d803f041e081c01e80ef01860164434817b011e08443c090ed0e5607ec2578e6f1c890166000801b041e00fc01380c30d4e348c102803d01de1ed40b3811d025e08cc25e91ab074e08e42058a7505fe03348c68edf0f9e47041f78f0d04021e0477340278386006e08e801b03b2213c013403b826a0912013c0770f7e016408e800100762ed45d48bab04f6) (ReplayFast.packedGroup 6 0x234c00780370322219c0a081e900590226432800e80bf003c42f884b0112003c06181c901c2065c058876502c204ec02f8865014e17dc6c6405f820e1d940618865014e17dc43b8a5714aa260c4c68ca922da40bc0fa81031e8e0b1403d898b1362017a0b0c867001d017e0b081db04e60a6402f84be8393212c00781970337037c01441979096003c00c81ec805b00b401440e78216162c073419582521dcc90940b982522b7439587310812431c2e185bd01060b8c18e831f0a4202e20c6c129070e188c79240b981724172008c1291a6200440c18073043e09f43a78672830b04a47bd9092826704a400889950266060c10f917b0e9e03440ca8672830704a420482e303c2170a099c1290e5a048c698829503ee020c1768865249609da08ac1290eda484a05dc1290bce02ec13140f9825225ac4ca876d009a01cc068917b046a0bb419185bf070e219409840df8eda01343f08e3d1f0e3f9c11b80f910ca3b2c3aa40d38252183c9209095039216f2042c85f0291004603882ef002101365318128806f04a401b808517b9003e00481851096033402680b1026603dc053800f022a037c0b88cbb01ca034a06fc0cd0162029c4318107204a022c0438028809b212c0998185014e003c08a808901be03dc02680fb01c203343ac85fb02e221dc52a8ca91b06034e4318106809b002448780f70bf6038406687590c3e218c08380e5090a12b4045804d031a08344e289c7211a33344b384b301a6174428287cf0d4616640c188d08267045442580e1019a1d6406f813302e20614053817f016217dc43b8a551952002409480e90346065a0c2c861001d04ce0bc80090252188c0678387039a04cc0fc805081bf212c0cd800f022a03dc0eb8009019a03843ac812110ee295400280c70372037c0c280b081bf031c0dc84ad10c6041c88b80a7151e400c30880df160e07620cdc1150242003c0dc884b019a0384063875902fe02c4303887714aa00140c2d1ab10c2029a0bfc139001105e60a0812882ef41643958547042904e609480cf0c4e3fda08ac00f01b30154030c84b005100769238128801f04a406c811d1096033404480c30272003c0e080e102ee1d644ff8a7514ee29ec00485e71b8a3524720894b01a61cfc00e80e9090a08f200ec0e10eb203ec08a808b029a24dc91c82f304160a942af84e3079a125400e400f8252212c06180d9027203ec066811d001e00240ef80b10ebe05fc08380610116065c0cd820d011e27242e38f9f0052031c0bc8a610f9e345c6b7870d03fe03dc0678173064d0186094884b00c105fe094818502fe022a0efc0090efe12b40ef417f82521d84061811d02fe1c3411781a301ed05fe52a898d10d207aa007c1291096033406c800902fe003c3ab875f0ec202c404580411b9a32840d5400f909600a4094817f0012212c06180d90272033408e8a17114a38b40cb80b1033637244e48a7514c2003c117417f8012212c06180d90272022408e8029025203340c2808b0ec2202450b88691c5a029c05881c700ca0ea44fc8fa7018e297452a81a3129a33344c680f71c1607d42c1413d825201864528028804f04a40d181fd04de449439885b90391003e16c85c70dca450c77b856b0f9e1f74030879d0f360f6c16382cd02fe003c14182790586009c03940d9801204a442580cd045203843ac81c1029203640618089047604f4083813b1eea3e7c53a820d1a92022c0fd80e9047b02c438680f6827b04a442580c301b208a40a481c1019a03843ac823b034603dc43480a7027a17ec3ba423b818e1a9c4588a751a92091443b4229801204a442583690116033411481e30082056402b80a7016203dc8128106845304a44258369011603640618089019a051406386a70452041c59f8dcb1de908a6094884b0186036406386a7028a03341b4808b0ec221a40cf823b10ee369409f40d9801204a442580cd047a0384061824306260b4405893ad01ee036411489ff0276093610b80288487212c11e80e101860334121813b13fe09160cf821b03ad090e094810f019a03843ac81c10292030c036815d095e0bbc2de85e710ee29544c688b110d2054a11ec84b0112002409480cd06d2022c3b080c3016e041c59f89c90052298450b8e2d016208bc0f18110845f051497b80c6842f04a41b98f19038a057205bc22f016e08b20e2c4af00e21edc10b8117825234c439881fd01fd00f609484af05de170c2de8a8315ba140401e808280af04a44918373022e3c6469f815d095e1a2456e85c30ab2020c28c873108620c7c240847f038a015a11dc12906e63c6427d4235817a08c469f8235043f04a425784a70e4e087a11ac12905a21cc42e182e30106168c172905c817b04a416881cb07e603440be85c322f602f2118c5c9025108be094811706e63c641688d3f02ba12bc56e855904c2170a110c12904420572116c12906e63c6469f815d095e0bbc716825284570cec5c9422385920bc2036c12906e601b41f994652a5e0c3a110c07121260b1c82c4215a67e085425841e38252183c68b8d6f00e205741f881ff124634fc1848e330576078c994827505c61b3466f85bb14ce367c69d40df8252400c2ab80de81b3183c16c886905a20362043c087025102de094821b06e63c6469f815d05de02da10fc0832651086e09483870c2a))) (q (q (ReplayFast.packedGroup 6 0x45c0d2409b816e0442048c007030e04440038047027e0074122817908524884064809b0691018e031816100921e54031405fa18e062a01cc337060200e202ec0dd0016261c163820a80b701f402481d928b60f0c076827f03c1006e09f8243085a006a023c42b050a099a00ec01d1096038402380ad0ece016c0454047803a212c02e80fb02e2017c08380cf01ea029c0948a55131a3bb4061814f01ea04a452a800514ba3484720884b014e033c060805f020e017409d801d01c203ec0b8810102aa0244045814d280236b43e980470161033e42580cf0122022a060c84b01ea030409480f3029f217c06641299096029c02e805f027600740b8812881e7212c07a80a70122022c067805f020e017409d801d01c203ec0808a5d14aa50042278d21000a02c43ea87d31b5a011e09c804701e6253c67082d48183212c07a80a70122022c067805d00be04ec00e8171018204a60f68877027217dc05840f59096024404580cf000e002406bc0d7017d033e02e884b01f6007407082f300be04ec0b88101037203d40668865014e033c0a7887701c6067a067c1a701862954530898d129615ac06740f5909601740618107003a038403480fa819f041c07d80c3034e0ab46fa856121a203d423240c194aa26346a4884b020e017409d801d01c203ec0b881010186069c1568db1116620340da405f8182002400e884b01c2017407d80a5034604e402f808b018e02c4179923a81831e94004801d1096038402e8007014a068c0f98237018204e402f80c702ae218c05882f90cc20662038c0cf025201c408b81ea8253063c8638156815b00740e88273015a08aa02dc05b04dd036617782ed03d6045c039401d81b2007202cc059025109ee56e812884f31174094406780ce04a213bc2e30251026604c8128801b003409441f183e204a205fc0bf025101960328128812f025c0944275914a04a20abc157025109ce6508128831f063c0944271990604a2137ccfd0251057e0af81288347068c0944269881204a20aec15d0251099e86a812884c34584094425fa2f604a20f9c1f302510956194812884830904094425389f204a2128c3690251091e7b68128848b4a84094424387ba04a211ec295025108de6fe8128846b0c94094422f9cda04a20dec1bd025108b66e981288107020c09442298ce604a210ccd1702510856545812884174b4409441ff9ef604a20fec415025107e6a1c812883ef3a9c09441f5a50204a20f5cd43025107a6123812883bf265409441dba49604a20ecd1530251075e6ae8128839f454409441c9a0d204a20cdd06f0251065e78c8128830f3a2c094417f9c5204a20bcc373025103460688128819f033c094416b864204a20b2c327025105861f3812882830fa4094413f87be04a208bc1ff025103ae0fb812881cf07f409440cb86ea04a202dc38b025100b61c38128803b0174003884b003a00b407581ec805b04a4016801d1096030c02e811d019a016c05880cb014e071c2fb8009074e068c0d340cb803a001c06b800880b7212c09c81ec805b00740718008803b212c00e805d00be022c016805b019a1db4026817f01ce1eb4014405b8252031c3b08009027202fc05880a7045e36948d5402d800e007402e884b00be022c01680b10ed608bc52a898d0196016c060800880b7042c061811d034e00a445987cf00b502ae08580492176016c05580a30f320a22075c12910ce1db453180cf12d6454c0c740d78252186c067923d066a12bc5a540cb82521eb469f83e90296032c8bd9070818304a41658dfd05de055a00ec12907160072031c2c301ad00b6094810b194203ac3d68063009200b402d80c102ca1e3a075c1290efe0f2c531915300e6052c065917b07ed038e09482d12759035e0948049001600e4163818680c704a402482871b7a454c3d880e2801f003c088405d8252001c9408008801f04a41ef805c800f003c00380d700c6218c03c40e99dfa04a2031c0d7001e024403140d781ae001c007884b10c6058206bc0090252035c0748087001e2f1c1af8b7281af218c00340a581d204a2003c00f000e018c0048129001e001c0488079069607f4892826f2a5e05ac71980d1009e020c10c80a4800f001c00440ad8eb2482a003c0ad001e04fc0568007001e0d2c0bc805101d6086c425816101ae219c06640eb8252073470340ad801204a405680eb001d02b60048141015a003c08b81f90251050600480ad000e085c03040ad832a003c04880ad022f212c0ac40ad82520244003810f020654bc036899510d204c400484af015a045a081c26f025102460488128800f0504003810283230bb42df40c5818a04a2003c141001e001c425816181160d740834159820e0d7c07b4007822a001a0a0c867000d04fe425808981160dc407b4007800e0224081c103001104ee07d8359020d040e094800f00f203a463f4089800e003c0e780639096017e07d836d0115016e3cd879d00c60b1c1668c792499001e007884b000e03dc1b8835f0116073c08340078252212c0078007020e0d741b4808a800f04a400381590011001e4258179001204a405880c70c0e21a46fe8153132a001c09f822d095e2834129899319f100c616e8030806f248c02d402d8efe3a72007c00f10be017c425800f0292066c094884b0112017c0a4811d028a) (ReplayFast.packedGroup 6 0x1cc01481b9003a008404a818e804b000c42f80248057056c5064025800a001c00d820f040e00fc00e817b004a36c43538180804b00140e180218036000c00c80ab01bd0076433800280370014001896b0eda013403980290032045407c81df0422014412f82610176217c0bd803f0036063406090c70396046c09785c302fa0ecc25381470249006e002800300321db4014896b03be217c01f826102f60134039811500a202ec10880f9028a076c08d801b025e04c407283b30b7e221c092816f22c9006e4328003800a0d1c001400f800a02cc107811b044a375a001c009000a070c0028003023a007403f8211001e00fc07787ad1c5a059c3b1801b025e1ad425e8021004a1f3c0504025800a04bc3d68e2d156246748638daf012e099420583a68043001401f86b50f5a38b40b3811d041e00848d587cf1ea5006e00280ef003a01fc10887ad0006081c007803f01ae21a40bd810d043a07f4056808f041d000e00281c3000a003c01f80ef0f5a38b40128005003a01fc10881f502361eb47168167008603bc3b1800f007e078c434820f028a05ec353820d06b600ac3e7878f1162006c53a8e33000627d2015c79b013237e40b192bb032e050a00ec009000a049401f80ef00560074103811d1c4629d46e48dc503aa00dc0978005040e09d4108886904b90076002801d038500ae0028125001e00fc07781c30f5a09d4716821102ce0074103811d082600cc09784bd00560e9c53a823304ca37240d1825c8067001401f81c3003a081c13a82110f9e049400780330c1e030410c811710d205cc0f44033800e001410780bf0d4e46d408d401d800a1eb4716800f007e03bc00e8025825e009400287ad1c5a059c13a8211031a015c08d902502f500960028007025e1ad40b381ad041d0076002812510d2078c10d817b041e051400e811a801f002400281c3004a003c04d807d022100960048005007e04940128207023a003c09780ef0066388c53a8dc5038600de00287ad04ea38b4108843302cd00ce0038005007e0494012820708260f3c007812f01de1f3c0e187ad04ea1e743cd8e2d042209ac163816703061d8c25e849b0042038c168811b04ca3f544f789ed1306206c01d83ae8043042c01040258012026c007c005001e009402481c2804b00140e18007000a00fc0078207024a104c1e7811d01de1eb413a8869042205ec127825d041a024c7cf400f8012001405b8037043605ec1078145023600740078124803b0014128821106b603bc1068455007e202420f83331f3e27146e481c30fb61f746908a750f5a3b4c716807b02ce26dc3b181b2801f003c0e1400d800a0822003c025000b0014425800701c21d9c045800d0011001e004884b00660014003801900fe02c43b5808a801b001c0738033042a05fc2aa81eb003a0064027800c8067001442580cd0eb21d84070813d011500a60688230802b06840624005800a217c02040058012018400e884b01ee005407d80cd008206e450b805510c205c405391a714aa0014431810721ba445c05880c7095a09ec134805e802b212c0038041085e061c00a826704b200cc014404b83b205040e24033885e06f409f801701321fe445e81930cf5005e09f909301e207fa00ac007008210bc13381bd027e007402a8861121a0054a8a825f02ca07dc73881af11a2023418190e301021c240198d3f08950056020890d00aa001c2178267037a06e400e804b02d2064c74b8d3f002a005c0af82a30516020c0fb404b827e120c8718309035e05940688f0c8083002442580c3003a03dc02082630096041c0ac805b01f6047443b8a551952219430b80a680b7212c00e804b02b2041c02082630186016c0a4887714aa00140148007030e006400e80f710ca029c03b80e503ba019c0d88131212602d40c8405b800e061c09f8019003a1db44b5804d00e6219406881a902ca1ca42e085c30d1a04c2025c8670083212c061801d01ee033402080fb06de012c070805b020e069c4ff80690bce18340f7808a80b7212c014884b00960704020811d01f6030c00e80f7000e21a405391a714aa263488c88b10072054a025c041023a212c00e800700fe016c10e8029019a001c03f808b020e083400e8a17021a38b40fe804b03ce03a411a405b909600a402d884b0082047407d80cd0186007407b8a1710d238b405381c700ca469c35a8f5c80b7212c020808900520074003805b00c606aa044c0070082212c03e80288083212c06680c3003a03dc003818701160224093814900ae01040f181070162409405340899096007400381870112030c06481c101b208ec06e8029000e061c50b8091021a02e406081fd043e08f206ec84b018603240e0801d000e061c04480d9049a08ea06cc84b0052001c50b8047012203b410080cf81b216ec0c140c99096032401480cd000e061c0458107041a04fc00e8a17021a38b40fe804b03ce03a40b240c98192212c00e8007030e0224061842903ae015c69f823b0f9e026401440c99096001c04d805b005102ae3b682750f5a018c08581e4814707641df83bd0296485201cc12b05a2076401c40498f5a42ec13a804900c602ac07680a3051215240ec40c18c1e08640d2407f81ce1e0413c807f1a7e03440f5407d8092018c03e810b0042082c21e878e815b183c10c822f01d2)) (q (ReplayFast.packedGroup 6 0x424c0ec82ed03fd005e0028001001e219c01f801100ea2b040a8805d05de033a008c009000600140008011002605ec010812f001e02140fa811b04c603944438a1308161f3c00b809880230004002800700260084007813f00ce1edc84987b90146052c0ed842d02c636f407e82cd018a13547a0801a801f000442f8003000200740038005024a002c1088085007e004c0bd841f001e081c12783cf05e625d40828fcb13ba276c4ec826b1b92260c4c691b91b02342c741856b21e6036c1018135015221441148053005e122404186ea801f001401f8125002605ec007801100120014000800b0422063408d82630766008a008c005001e00a400080bd21260042007c0030002001c002801302f600fc0928085041e003c35381811de9003e0018001000e001400e820f002605ec01f8125010a003c0b3801f005e19bc010812f016642a44a3402190ca000200fc00102661edc84981df05da0612009c8670001003e01a8000801b0b0c022400b8002217c0008005000e1dcc10a80e71d1a424c00581eb01a2006a005c009000a00040058195040e0164052826310ca0caa005c00900020854849819502fe01643b98019014a129c06882ed03e216fc432816d05ea002c78085d90f26027c0624001801200140e180070006001400e802502f6008410380ef001a0004108824b062a093c179820d001e059c07f822d047a01bc068814103d6063c0f3820f047e29446c4400f8006001c002802500420004125810d03fa05ec1038171027212b408d826904aa04bc08881b9001e047c107400f81aa001a000c00500060034012802101ce029408d8079001e059c000801310c204bc00f8125009607c40b580d1045a0714849807304b65124074401f800a03bc0108207004a2c4c0bd4013803a000c0038005001a029408d800f0002059c073802502f60084103817101de00fc08982570fa222cc53a8a731af226e409780d30182183c330868904d204248f181eb02490006001800502ce083c00981b910c20002009c003000a0074077875b004a00840b8803f04ae1f4463888b2801f1e1c2568270801b00140038003004a00843d2800d0496003c0158071009603fc10e822d0246094a007c003000e0014012817b0042081c0b880ef041e003c0dc8ccf0cce074c019811b0272059a007c01d00060014010820704220bcc012824f01de05ec0b8803f04ae1f440078a8d148e01aa006c003000a007400387a70f521e94012817b0042081c0b880ef01ce029404e819b0e62046c03c81670eae126c009800d10c204bc13280e5097a35e473c910713ba284440a880b0b12253466682b107b213b43a28213003d00360038003000a003400e84af02ce046c3d387a9004a05ec010817101de00fc12b87d1116629d45398dc51af2260c09780d305a216ec0f881eb078e049409b8e82802700143d280e70e62126c0cd8757013a059c0108025014a01e408d80ef041e089c00981b910c200cc09740138006001400e80070042081c0db85910f4e1ea4012817b02e203bc01f82570fa222cc53a8a7914f63944704894b09e2004c1478faf05d619d400f402590c60024002803f004e04940e18003000e001400e802502ce00840b880ef10d204bc8b3820f034600e413292d2804f001c00e800501de00fc3e88021040e0f3c20985fd03aa29ec4a5802d0346046c01b82110196072401340378006001400e820702e20daa013c0030196009c12381f8805b00740028007007e03bc0128167041e459c136402590c60024012802b800a12b430f81c304d20462012c009003a001c002820f01de00fc3e88021040e040c108831505e6003c758826c801f000c002801d000e04e408d8211095a083c10381710f4a070c13d826904aa04bc5438a7914f638244a5800f112606ea010c0050386000c0028021037203bc012817b006e084401d812f0056059c07f9025047a046c01681cf0066243c0c681cd0482076c3db8176806700140018007003a083c0908248805700140bd81b900120014003812f006604e410780b3023608940158da280772184010402590c6008600281c300060074002803b02f60094077802102ce1d6c01f87d1029200dc108820d007a2c5c097403d8006001401080ef02ce009401b80ff047a00fc0048005000e007410d80c10236083c3538667015d00ee00281c30006008401b80ff001205e40cb822c804b00140e1803b02220074002800301de00dc108803b02f6083401080ff007e1f440a48009000a05ec10d822d02360bb41ad8025008e03b201dc0070006001400e8021006e03fc11e8167029200fc077817910d2073c0979167041e0b0c10b802f0bd6387c351804505ea0bdc1118220806f021c0044021800a070c01080090067000c0fd84ad0c3e02e41349093218e03442e2402992ae00ba010c01d000e0014077803f0fa2083c0c4802100110096002817b235e0492010c01d000e0014010817b041e03bc01f87d10272046c012812f016608942b44025800a12b41028611025a09dc58383428043000c087806d02ba0024002803d0f6e070a00ec003000a05d200dc851005d000e004800310be0014001876d009a0094060812f0042006c103801902ce00a401f811d0d6a00740bd8eed14ea08e40df91fb02350086001876d009a0094863801b12d6) (ReplayFast.packedGroup 3 0x3aa000442f8009000600040028007003a00fc0088207010a004c12b800b049e08441798021025e00340bd8eed14f6252c22f83c714f2382453a82390d6a00640f48167022e06fc08d86f9041e199c864400d800a000401f8011001e219c00687b721260764051814b28b60f0c4c38797051100360018001000a005c017800f10ce05ec010803f0022081c04280751582054400a8167003604ac01881d9033a36f413f800c80370014003801d025e083c05985610cde26ea00ac001001e01d40a887711d9208f439684ab094201cc07580150145005e00780170f6e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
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
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h53 h58 h114 h123
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2855,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z892,Z3689,Z892,Z892⟩,⟨Z1529,Z4103,Z1529,Z1529⟩,Z2236⟩,⟨⟨(R u71 Z303 71),(R u123 Z3087 123),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1041,Z3897,Z1041,Z1041⟩,Z1636,Z2361⟩,⟨⟨Z527,Z3293,Z527,Z527⟩,⟨Z1196,Z3967,Z1196,Z1196⟩,Z1842,Z2466⟩,⟨⟨(R u7 Z688 7),Z3437,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1409,Z4034,Z1409,Z1409⟩,(R u71 Z2004 71),(R u114 Z2686 114)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2886,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z929,Z3757,Z929,Z929⟩,⟨Z1549,Z4121,Z1549,Z1549⟩,Z2261⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3206 u122 122) u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1074 6),Z3914,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u114 Z1722 114),Z2381⟩,⟨⟨Z566,Z3309,Z566,Z566⟩,⟨(R (R Z1317 u89 89) u122 122),Z3983,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1884,Z2487⟩,⟨⟨(R u71 Z729 71),Z3505,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1426,Z4051,Z1426,Z1426⟩,Z2049,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨Z141,Z2907,Z141,Z141⟩,⟨Z974,Z3817,Z974,Z974⟩,⟨Z1575,Z4139,Z1575,Z1575⟩,Z2285⟩,⟨⟨Z450,(R u123 Z3244 123),Z450,Z450⟩,⟨(R u7 Z1118 7),Z3932,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1760,Z2409⟩,⟨⟨Z607,Z3328,Z607,Z607⟩,⟨(R u123 Z1357 123),Z3999,(R u123 Z1357 123),(R u123 Z1357 123)⟩,(R u6 Z1923 6),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z771,Z3574,Z771,Z771⟩,⟨(R Z1478 u125 125),Z4068,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2167 u105 105) u122 122),(R u114 Z2791 114)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u123 (R u121 Z3037 121) 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z999,Z3864,Z999,Z999⟩,⟨Z1610,Z4162,Z1610,Z1610⟩,Z2329⟩,⟨⟨Z480,Z3271,Z480,Z480⟩,⟨(R u71 Z1156 71),Z3948,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1799,Z2433⟩,⟨⟨(R u6 Z641 6),Z3382,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1386,Z4017,Z1386,Z1386⟩,(R u7 Z1967 7),Z2656⟩,⟨⟨(R u65 Z824 65),Z3619,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1509,Z4086,Z1509,Z1509⟩,(R u123 Z2213 123),Z2833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z903,Z3710,Z903,Z903⟩,⟨Z1533,(R Z4108 u53 53),Z1533,Z1533⟩,Z2241⟩,⟨⟨(R u71 Z311 71),Z3097,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1051 u69 69),Z3902,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1640,Z2366⟩,⟨⟨Z534,Z3297,Z534,Z534⟩,⟨Z1204,Z3971,Z1204,Z1204⟩,Z1849,Z2470⟩,⟨⟨(R u7 Z697 7),Z3445,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1414,Z4038,Z1414,Z1414⟩,Z2017,Z2690⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2891,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z939,Z3761,Z939,Z939⟩,⟨Z1561,Z4126,Z1561,Z1561⟩,Z2265⟩,⟨⟨(R u1 Z379 1),(R Z3210 u122 122),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1089 70),Z3918,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1730,Z2387⟩,⟨⟨Z574,Z3313,Z574,Z574⟩,⟨(R Z1321 u122 122),Z3987,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1892,(R u114 Z2586 114)⟩,⟨⟨Z739,Z3512,Z739,Z739⟩,⟨Z1436,Z4055,Z1436,Z1436⟩,Z2060,Z2768⟩⟩,⟨⟨⟨Z164,Z2911,Z164,Z164⟩,⟨Z978,Z3828,Z978,Z978⟩,⟨Z1581,Z4144,Z1581,Z1581⟩,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z457,(R u123 Z3254 123),Z457,Z457⟩,⟨(R u7 Z1127 7),Z3936,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1773,Z2413⟩,⟨⟨Z613,Z3337,Z613,Z613⟩,⟨(R Z1369 u89 89),(R Z4005 u53 53),(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u70 Z1940 70),(R u123 Z2625 123)⟩,⟨⟨Z778,Z3579,Z778,Z778⟩,⟨Z1482,Z4073,Z1482,Z1482⟩,Z2175,(R u114 Z2796 114)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u123 (R u121 Z3041 121) 123),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1003,Z3874,Z1003,Z1003⟩,⟨Z1614,Z4166,Z1614,Z1614⟩,Z2333⟩,⟨⟨Z493,Z3275,Z493,Z493⟩,⟨Z1170,Z3953,Z1170,Z1170⟩,Z1821,Z2444⟩,⟨⟨(R u70 Z661 70),Z3388,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1391,Z4021,Z1391,Z1391⟩,(R u7 Z1976 7),Z2666⟩,⟨⟨(R Z868 u50 50),Z3645,(R Z868 u50 50),(R Z868 u50 50)⟩,⟨Z1513,Z4090,Z1513,Z1513⟩,Z2224,Z2837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z913,Z3721,Z913,Z913⟩,⟨Z1537,Z4112,Z1537,Z1537⟩,Z2251⟩,⟨⟨Z315,(R u58 Z3175 58),Z315,Z315⟩,⟨(R Z1056 u69 69),Z3906,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R (R Z1661 u41 41) u49 49),Z2371⟩,⟨⟨Z551,Z3301,Z551,Z551⟩,⟨Z1213,Z3975,Z1213,Z1213⟩,Z1857,Z2478⟩,⟨⟨(R u7 Z706 7),Z3472,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1418,(R Z4043 u53 53),Z1418,Z1418⟩,Z2028,Z2698⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2899,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z949,Z3784,Z949,Z949⟩,⟨Z1565,Z4130,Z1565,Z1565⟩,Z2269⟩,⟨⟨(R u65 Z405 65),(R (R Z3232 u59 59) u61 61),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),Z3922,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1741,Z2392⟩,⟨⟨Z578,Z3317,Z578,Z578⟩,⟨Z1339,Z3991,Z1339,Z1339⟩,Z1905,(R (R u114 (R Z2592 u113 113) 114) u122 122)⟩,⟨⟨Z751,Z3524,Z751,Z751⟩,⟨(R (R Z1453 u25 25) u61 61),Z4060,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2117,Z2782⟩⟩,⟨⟨⟨Z190,(R u58 (R u57 Z2952 57) 58),Z190,Z190⟩,⟨Z986,Z3832,Z986,Z986⟩,⟨Z1585,Z4154,Z1585,Z1585⟩,Z2311⟩,⟨⟨Z466,(R Z3261 u125 125),Z466,Z466⟩,⟨(R u71 Z1142 71),Z3940,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1778,Z2418⟩,⟨⟨Z622,Z3352,Z622,Z622⟩,⟨Z1378,Z4009,Z1378,Z1378⟩,(R u70 Z1947 70),Z2630⟩,⟨⟨Z787,Z3596,Z787,Z787⟩,⟨Z1488,Z4077,Z1488,Z1488⟩,(R (R Z2193 u41 41) u59 59),Z2811⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u58 Z3065 58),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1025 u5 5),Z3881,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1620,Z2342⟩,⟨⟨Z503,Z3279,Z503,Z503⟩,⟨Z1178,Z3957,Z1178,Z1178⟩,Z1825,Z2457⟩,⟨⟨(R u70 Z670 70),Z3412,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1395,Z4026,Z1395,Z1395⟩,(R u71 Z1991 71),(R u114 Z2676 114)⟩,⟨⟨(R u114 Z875 114),Z3654,(R u114 Z875 114),(R u114 Z875 114)⟩,⟨Z1518,Z4094,Z1518,Z1518⟩,Z2228,Z2841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2881,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z924,Z3737,Z924,Z924⟩,⟨Z1541,Z4117,Z1541,Z1541⟩,Z2255⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3199,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1065 6),Z3910,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1687 u105 105) u113 113),Z2377⟩,⟨⟨Z555,Z3305,Z555,Z555⟩,⟨(R Z1290 u25 25),Z3979,(R Z1290 u25 25),(R Z1290 u25 25)⟩,Z1879,Z2483⟩,⟨⟨(R u71 Z721 71),Z3491,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1422,Z4047,Z1422,Z1422⟩,Z2042,Z2742⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2903,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z958,Z3792,Z958,Z958⟩,⟨Z1570,(R Z4135 u53 53),Z1570,Z1570⟩,Z2274⟩,⟨⟨Z433,(R Z3236 u59 59),Z433,Z433⟩,⟨(R u70 Z1103 70),Z3928,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1751,Z2398⟩,⟨⟨Z596,Z3321,Z596,Z596⟩,⟨(R Z1347 u59 59),Z3995,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1915 6),Z2601⟩,⟨⟨Z760,Z3563,Z760,Z760⟩,⟨Z1462,Z4064,Z1462,Z1462⟩,Z2158,(R u114 Z2786 114)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u123 (R u121 Z3027 121) 123),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z994,Z3860,Z994,Z994⟩,⟨Z1595,(R Z4158 u53 53),Z1595,Z1595⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z472,Z3267,Z472,Z472⟩,⟨(R u71 Z1150 71),Z3944,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1795,Z2422⟩,⟨⟨(R Z630 u69 69),Z3375,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1382,Z4013,Z1382,Z1382⟩,Z1952,Z2652⟩,⟨⟨(R u1 Z795 1),Z3614,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1497,Z4081,Z1497,Z1497⟩,Z2201,Z2815⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u123 Z3083 123),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1034,Z3885,Z1034,Z1034⟩,Z1626,Z2357⟩,⟨⟨Z521,Z3283,Z521,Z521⟩,⟨Z1190,Z3961,Z1190,Z1190⟩,Z1836,Z2461⟩,⟨⟨(R u70 Z677 70),Z3432,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1405,Z4030,Z1405,Z1405⟩,(R u71 Z1999 71),Z2680⟩,⟨⟨Z882,Z3663,Z882,Z882⟩,⟨Z1523,Z4099,Z1523,Z1523⟩,Z2232,Z2846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2856,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z898,Z3690,Z898,Z898⟩,⟨Z1530,Z4104,Z1530,Z1530⟩,Z2237⟩,⟨⟨(R u71 Z308 71),(R u123 Z3088 123),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1043,Z3899,Z1043,Z1043⟩,Z1637,Z2362⟩,⟨⟨Z528,Z3294,Z528,Z528⟩,⟨Z1198,Z3968,Z1198,Z1198⟩,Z1846,Z2467⟩,⟨⟨(R u7 Z691 7),Z3439,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1411,Z4035,Z1411,Z1411⟩,Z2005,(R u114 Z2687 114)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2887,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z933,Z3758,Z933,Z933⟩,⟨Z1550,Z4122,Z1550,Z1550⟩,Z2262⟩,⟨⟨Z368,(R (R Z3207 u122 122) u125 125),Z368,Z368⟩,⟨(R u6 Z1076 6),Z3915,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1724,Z2382⟩,⟨⟨Z567,Z3310,Z567,Z567⟩,⟨(R (R Z1318 u89 89) u122 122),Z3984,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1886,(R u114 Z2579 114)⟩,⟨⟨(R u71 Z730 71),Z3508,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1427,Z4052,Z1427,Z1427⟩,Z2051,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨Z161,Z2908,Z161,Z161⟩,⟨Z975,Z3823,Z975,Z975⟩,⟨Z1576,Z4141,Z1576,Z1576⟩,Z2291⟩,⟨⟨Z451,Z3245,Z451,Z451⟩,⟨(R u7 Z1120 7),Z3933,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1763,Z2410⟩,⟨⟨Z609,Z3331,Z609,Z609⟩,⟨(R u123 Z1358 123),Z4000,(R u123 Z1358 123),(R u123 Z1358 123)⟩,(R u6 Z1924 6),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z772,Z3575,Z772,Z772⟩,⟨(R (R Z1479 u89 89) u125 125),Z4069,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R (R Z2168 u105 105) u122 122),(R u114 Z2792 114)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u123 (R u121 Z3038 121) 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1000,Z3866,Z1000,Z1000⟩,⟨Z1611,Z4163,Z1611,Z1611⟩,Z2330⟩,⟨⟨Z481,Z3272,Z481,Z481⟩,⟨Z1158,Z3949,Z1158,Z1158⟩,Z1804,Z2434⟩,⟨⟨(R u6 Z647 6),Z3384,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1387,Z4018,Z1387,Z1387⟩,(R u7 Z1968 7),Z2657⟩,⟨⟨(R u65 Z830 65),Z3620,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1510,Z4087,Z1510,Z1510⟩,(R u123 Z2215 123),Z2834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z905,Z3716,Z905,Z905⟩,⟨Z1534,Z4109,Z1534,Z1534⟩,Z2242⟩,⟨⟨(R u71 Z312 71),Z3098,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1053 u69 69),Z3903,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1644 1),Z2367⟩,⟨⟨Z537,Z3298,Z537,Z537⟩,⟨Z1207,Z3972,Z1207,Z1207⟩,Z1850,Z2472⟩,⟨⟨(R u7 Z700 7),Z3446,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1415,Z4039,Z1415,Z1415⟩,Z2019,Z2691⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2892,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z945,Z3762,Z945,Z945⟩,⟨Z1562,(R Z4127 u53 53),Z1562,Z1562⟩,Z2266⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3211,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u70 Z1091 70),Z3919,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u114 Z1731 114),Z2388⟩,⟨⟨Z575,Z3314,Z575,Z575⟩,⟨Z1322,Z3988,Z1322,Z1322⟩,Z1895,(R (R u114 (R Z2588 u113 113) 114) u122 122)⟩,⟨⟨Z745,Z3515,Z745,Z745⟩,⟨(R (R Z1450 u25 25) u61 61),Z4057,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2061,(R (R Z2778 u50 50) u53 53)⟩⟩,⟨⟨⟨Z187,(R u58 (R u57 Z2947 57) 58),Z187,Z187⟩,⟨Z980,Z3829,Z980,Z980⟩,⟨Z1582,Z4145,Z1582,Z1582⟩,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z459,(R u123 Z3255 123),Z459,Z459⟩,⟨(R u7 Z1129 7),Z3937,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1774,Z2414⟩,⟨⟨Z616,Z3339,Z616,Z616⟩,⟨Z1375,(R Z4006 u53 53),Z1375,Z1375⟩,(R u70 Z1941 70),Z2627⟩,⟨⟨Z781,Z3589,Z781,Z781⟩,⟨Z1483,Z4074,Z1483,Z1483⟩,Z2177,(R u114 Z2797 114)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u123 Z3050 123),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1004,Z3875,Z1004,Z1004⟩,⟨Z1617,Z4167,Z1617,Z1617⟩,Z2335⟩,⟨⟨Z495,Z3276,Z495,Z495⟩,⟨Z1172,Z3954,Z1172,Z1172⟩,Z1822,Z2450⟩,⟨⟨(R u70 Z664 70),Z3390,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1392,Z4022,Z1392,Z1392⟩,(R u7 Z1978 7),Z2667⟩,⟨⟨(R Z870 u50 50),Z3651,(R Z870 u50 50),(R Z870 u50 50)⟩,⟨Z1514,Z4091,Z1514,Z1514⟩,Z2225,Z2838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2869,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z916,Z3722,Z916,Z916⟩,⟨Z1538,Z4113,Z1538,Z1538⟩,Z2252⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3178,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1057,Z3907,Z1057,Z1057⟩,(R u65 Z1670 65),Z2372⟩,⟨⟨Z552,Z3302,Z552,Z552⟩,⟨Z1214,Z3976,Z1214,Z1214⟩,Z1863,Z2479⟩,⟨⟨(R u71 Z714 71),Z3477,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1419,Z4044,Z1419,Z1419⟩,Z2033,Z2729⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2900,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z950,Z3787,Z950,Z950⟩,⟨Z1566,Z4131,Z1566,Z1566⟩,Z2270⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z3233 u59 59) u61 61),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1099 70),Z3923,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1746,Z2393⟩,⟨⟨Z579,Z3318,Z579,Z579⟩,⟨(R (R Z1344 u25 25) u59 59),Z3992,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u6 Z1909 6),(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z752,Z3545,Z752,Z752⟩,⟨(R (R Z1454 u25 25) u61 61),Z4061,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R Z2139 u41 41),Z2783⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u58 (R u57 Z2953 57) 58),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z988,Z3854,Z988,Z988⟩,⟨Z1586,Z4155,Z1586,Z1586⟩,Z2317⟩,⟨⟨Z468,Z3264,Z468,Z468⟩,⟨(R u71 Z1144 71),Z3941,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1783,Z2419⟩,⟨⟨Z625,Z3353,Z625,Z625⟩,⟨Z1379,Z4010,Z1379,Z1379⟩,(R u70 Z1949 70),(R u123 Z2637 123)⟩,⟨⟨Z789,Z3598,Z789,Z789⟩,⟨Z1492,Z4078,Z1492,Z1492⟩,(R (R Z2194 u41 41) u59 59),Z2812⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u58 Z3067 58),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3882,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1621,Z2343⟩,⟨⟨Z504,Z3280,Z504,Z504⟩,⟨Z1181,Z3958,Z1181,Z1181⟩,Z1828,Z2458⟩,⟨⟨(R u70 Z673 70),Z3413,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1402,(R Z4027 u53 53),Z1402,Z1402⟩,(R u71 Z1993 71),(R u114 Z2677 114)⟩,⟨⟨Z876,Z3656,Z876,Z876⟩,⟨Z1519,Z4096,Z1519,Z1519⟩,Z2229,Z2843⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2883,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z925,Z3739,Z925,Z925⟩,⟨Z1543,(R Z4118 u53 53),Z1543,Z1543⟩,Z2256⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3200,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1069 6),Z3911,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1693,Z2378⟩,⟨⟨Z562,Z3306,Z562,Z562⟩,⟨Z1306,Z3980,Z1306,Z1306⟩,Z1880,Z2484⟩,⟨⟨(R u71 Z723 71),Z3498,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1423,Z4048,Z1423,Z1423⟩,Z2043,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2904,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z961,Z3810,Z961,Z961⟩,⟨Z1571,Z4136,Z1571,Z1571⟩,Z2275⟩,⟨⟨Z437,(R (R Z3237 u59 59) u61 61),Z437,Z437⟩,⟨Z1105,(R Z3929 u53 53),Z1105,Z1105⟩,Z1752,Z2399⟩,⟨⟨Z599,Z3322,Z599,Z599⟩,⟨(R (R Z1348 u25 25) u59 59),Z3996,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u6 Z1918 6),Z2604⟩,⟨⟨Z761,Z3564,Z761,Z761⟩,⟨Z1468,Z4065,Z1468,Z1468⟩,Z2161,Z2787⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u123 (R u121 Z3028 121) 123),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z995,Z3861,Z995,Z995⟩,⟨Z1601,(R Z4159 u53 53),Z1601,Z1601⟩,(R Z2326 u125 125)⟩,⟨⟨Z474,Z3268,Z474,Z474⟩,⟨(R u71 Z1152 71),Z3945,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1796,Z2424⟩,⟨⟨(R Z631 u69 69),Z3376,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1383,Z4014,Z1383,Z1383⟩,Z1958,Z2653⟩,⟨⟨(R u1 Z804 1),Z3615,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1506,Z4082,Z1506,Z1506⟩,(R u123 Z2202 123),Z2823⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u123 Z3084 123),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1035,Z3886,Z1035,Z1035⟩,Z1628,Z2358⟩,⟨⟨Z522,Z3284,Z522,Z522⟩,⟨Z1191,Z3962,Z1191,Z1191⟩,Z1837,Z2463⟩,⟨⟨(R u70 Z679 70),Z3433,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1406,Z4031,Z1406,Z1406⟩,(R u71 Z2000 71),Z2683⟩,⟨⟨(R u114 Z884 114),Z3666,(R u114 Z884 114),(R u114 Z884 114)⟩,⟨Z1525,Z4100,Z1525,Z1525⟩,Z2233,Z2847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2857,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z900,Z3696,Z900,Z900⟩,⟨Z1531,Z4105,Z1531,Z1531⟩,Z2239⟩,⟨⟨(R u71 Z309 71),Z3095,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1045,Z3900,Z1045,Z1045⟩,Z1638,Z2363⟩,⟨⟨Z532,Z3295,Z532,Z532⟩,⟨Z1200,(R Z3969 u53 53),Z1200,Z1200⟩,Z1847,Z2468⟩,⟨⟨(R u7 Z694 7),Z3441,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1412,Z4036,Z1412,Z1412⟩,Z2011,(R u114 Z2688 114)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2888,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z935,Z3759,Z935,Z935⟩,⟨Z1552,Z4123,Z1552,Z1552⟩,Z2263⟩,⟨⟨(R u1 Z370 1),(R Z3208 u125 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1077 6),Z3916,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u114 Z1725 114),Z2383⟩,⟨⟨Z568,Z3311,Z568,Z568⟩,⟨(R (R Z1319 u89 89) u122 122),Z3985,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1889,(R u114 Z2580 114)⟩,⟨⟨(R u71 Z732 71),Z3509,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1428,Z4053,Z1428,Z1428⟩,Z2054,Z2753⟩⟩,⟨⟨⟨Z162,Z2909,Z162,Z162⟩,⟨Z976,Z3824,Z976,Z976⟩,⟨Z1578,(R Z4142 u53 53),Z1578,Z1578⟩,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z453,Z3246,Z453,Z453⟩,⟨(R u7 Z1122 7),Z3934,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1769,Z2411⟩,⟨⟨Z610,Z3333,Z610,Z610⟩,⟨(R u123 Z1366 123),Z4003,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u70 Z1935 70),(R Z2619 u59 59)⟩,⟨⟨Z775,Z3577,Z775,Z775⟩,⟨(R (R Z1480 u89 89) u125 125),Z4071,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R Z2169 u122 122),Z2793⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u123 (R u121 Z3039 121) 123),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1001,Z3868,Z1001,Z1001⟩,⟨Z1612,Z4164,Z1612,Z1612⟩,Z2331⟩,⟨⟨Z484,Z3273,Z484,Z484⟩,⟨Z1163,Z3950,Z1163,Z1163⟩,Z1805,Z2435⟩,⟨⟨(R u6 Z648 6),Z3385,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1388,Z4019,Z1388,Z1388⟩,(R u7 Z1971 7),Z2664⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3627,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1511,Z4088,Z1511,Z1511⟩,(R Z2218 u105 105),Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,Z3718,Z907,Z907⟩,⟨Z1535,Z4110,Z1535,Z1535⟩,Z2243⟩,⟨⟨(R u71 Z313 71),(R Z3104 u122 122),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1054 u69 69),Z3904,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1647 1),Z2368⟩,⟨⟨Z549,Z3299,Z549,Z549⟩,⟨Z1210,Z3973,Z1210,Z1210⟩,Z1851,Z2473⟩,⟨⟨(R u7 Z703 7),Z3469,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1416,Z4040,Z1416,Z1416⟩,Z2022,Z2692⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2895,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z947,Z3763,Z947,Z947⟩,⟨Z1563,Z4128,Z1563,Z1563⟩,Z2267⟩,⟨⟨(R u65 Z396 65),Z3220,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1093 70),Z3920,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u114 Z1733 114),Z2389⟩,⟨⟨Z576,Z3315,Z576,Z576⟩,⟨Z1328,Z3989,Z1328,Z1328⟩,(R Z1900 u69 69),(R (R u114 (R Z2589 u113 113) 114) u122 122)⟩,⟨⟨Z746,Z3519,Z746,Z746⟩,⟨(R (R Z1451 u25 25) u61 61),(R Z4058 u53 53),(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2062,(R u114 Z2780 114)⟩⟩,⟨⟨⟨Z188,(R u58 (R u57 Z2949 57) 58),Z188,Z188⟩,⟨Z982,Z3830,Z982,Z982⟩,⟨Z1583,Z4146,Z1583,Z1583⟩,Z2304⟩,⟨⟨Z460,(R u123 Z3256 123),Z460,Z460⟩,⟨(R u7 Z1130 7),Z3938,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1775,Z2415⟩,⟨⟨Z618,Z3341,Z618,Z618⟩,⟨Z1376,Z4007,Z1376,Z1376⟩,(R u70 Z1944 70),(R u123 Z2628 123)⟩,⟨⟨Z784,Z3591,Z784,Z784⟩,⟨Z1484,Z4075,Z1484,Z1484⟩,Z2188,Z2803⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3052,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1006,Z3876,Z1006,Z1006⟩,Z1618,Z2340⟩,⟨⟨Z500,Z3277,Z500,Z500⟩,⟨Z1174,Z3955,Z1174,Z1174⟩,Z1823,Z2453⟩,⟨⟨(R u70 Z667 70),Z3401,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1393,Z4023,Z1393,Z1393⟩,Z1979,(R u114 Z2674 114)⟩,⟨⟨Z872,Z3652,Z872,Z872⟩,⟨Z1516,Z4092,Z1516,Z1516⟩,Z2226,Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z919,Z3724,Z919,Z919⟩,⟨Z1539,Z4114,Z1539,Z1539⟩,Z2253⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3182 u61 61),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1060 6),Z3908,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1673 65),Z2374⟩,⟨⟨Z553,Z3303,Z553,Z553⟩,⟨Z1215,Z3977,Z1215,Z1215⟩,(R (R Z1875 u5 5) u53 53),Z2480⟩,⟨⟨(R u71 Z717 71),Z3488,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1420,Z4045,Z1420,Z1420⟩,Z2034,Z2730⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2901,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z951,Z3789,Z951,Z951⟩,⟨Z1567,Z4132,Z1567,Z1567⟩,Z2271⟩,⟨⟨Z421,(R (R Z3234 u59 59) u61 61),Z421,Z421⟩,⟨(R u70 Z1100 70),Z3924,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1748,Z2394⟩,⟨⟨Z580,Z3319,Z580,Z580⟩,⟨(R (R Z1345 u25 25) u59 59),Z3993,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u6 Z1912 6),Z2594⟩,⟨⟨Z755,Z3546,Z755,Z755⟩,⟨Z1456,Z4062,Z1456,Z1456⟩,Z2154,(R u114 Z2784 114)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u58 (R u57 Z2956 57) 58),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z989,Z3858,Z989,Z989⟩,⟨Z1587,Z4156,Z1587,Z1587⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z469,Z3265,Z469,Z469⟩,⟨(R u71 Z1146 71),Z3942,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1784,Z2420⟩,⟨⟨(R Z627 u69 69),Z3372,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1380,Z4011,Z1380,Z1380⟩,(R u70 Z1950 70),(R Z2643 u113 113)⟩,⟨⟨Z790,Z3602,Z790,Z790⟩,⟨Z1493,Z4079,Z1493,Z1493⟩,(R Z2195 u59 59),Z2813⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u58 Z3068 58),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1031,Z3883,Z1031,Z1031⟩,Z1622,Z2345⟩,⟨⟨Z507,Z3281,Z507,Z507⟩,⟨Z1184,Z3959,Z1184,Z1184⟩,Z1831,Z2459⟩,⟨⟨(R u70 Z674 70),Z3424,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1403,Z4028,Z1403,Z1403⟩,(R u71 Z1994 71),Z2678⟩,⟨⟨(R u114 Z878 114),Z3658,(R u114 Z878 114),(R u114 Z878 114)⟩,⟨Z1520,(R Z4097 u53 53),Z1520,Z1520⟩,Z2230,Z2844⟩⟩⟩,⟨⟨⟨⟨Z35,Z2884,Z35,Z35⟩,⟨Z926,Z3741,Z926,Z926⟩,⟨Z1544,Z4119,Z1544,Z1544⟩,Z2257⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3204,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1071 6),Z3912,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1718 u50 50),Z2379⟩,⟨⟨Z563,Z3307,Z563,Z563⟩,⟨Z1309,Z3981,Z1309,Z1309⟩,Z1881,Z2485⟩,⟨⟨(R u71 Z726 71),Z3500,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1424,Z4049,Z1424,Z1424⟩,Z2045,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2905,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z972,Z3813,Z972,Z972⟩,⟨Z1572,Z4137,Z1572,Z1572⟩,Z2276⟩,⟨⟨Z446,(R u123 Z3242 123),Z446,Z446⟩,⟨Z1110,(R Z3930 u53 53),Z1110,Z1110⟩,Z1754,Z2401⟩,⟨⟨(R Z601 u5 5),Z3324,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u123 Z1355 123),Z3997,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u6 Z1920 6),Z2613⟩,⟨⟨Z763,Z3566,Z763,Z763⟩,⟨(R (R Z1476 u89 89) u125 125),Z4066,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R (R Z2164 u105 105) u122 122),Z2788⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u123 (R u121 Z3029 121) 123),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z996,Z3862,Z996,Z996⟩,⟨Z1607,(R Z4160 u53 53),Z1607,Z1607⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z477,Z3269,Z477,Z477⟩,⟨(R u71 Z1153 71),Z3946,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1797,Z2430⟩,⟨⟨Z633,Z3378,Z633,Z633⟩,⟨Z1384,Z4015,Z1384,Z1384⟩,(R u7 Z1962 7),Z2654⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3616,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1507,Z4084,Z1507,Z1507⟩,Z2203,Z2824⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u123 Z3085 123),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1037,Z3895,Z1037,Z1037⟩,Z1634,Z2359⟩,⟨⟨Z525,Z3291,Z525,Z525⟩,⟨Z1193,Z3963,Z1193,Z1193⟩,Z1839,Z2464⟩,⟨⟨Z682,Z3434,Z682,Z682⟩,⟨Z1407,Z4032,Z1407,Z1407⟩,(R u71 Z2002 71),(R u114 Z2684 114)⟩,⟨⟨(R u114 Z886 114),Z3670,(R u114 Z886 114),(R u114 Z886 114)⟩,⟨Z1526,Z4101,Z1526,Z1526⟩,Z2234,Z2853⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2858,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z902,Z3708,Z902,Z902⟩,⟨Z1532,Z4107,Z1532,Z1532⟩,Z2240⟩,⟨⟨(R u71 Z310 71),Z3096,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1048,Z3901,Z1048,Z1048⟩,Z1639,Z2365⟩,⟨⟨Z533,Z3296,Z533,Z533⟩,⟨Z1202,(R Z3970 u53 53),Z1202,Z1202⟩,Z1848,Z2469⟩,⟨⟨(R u7 Z695 7),Z3443,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1413,Z4037,Z1413,Z1413⟩,Z2016,(R u114 Z2689 114)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2890,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z937,Z3760,Z937,Z937⟩,⟨Z1553,Z4124,Z1553,Z1553⟩,Z2264⟩,⟨⟨(R u1 Z373 1),(R (R Z3209 u122 122) u125 125),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1086 70),Z3917,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u114 Z1727 114),Z2385⟩,⟨⟨Z569,Z3312,Z569,Z569⟩,⟨(R (R Z1320 u89 89) u122 122),Z3986,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1890,(R u114 Z2583 114)⟩,⟨⟨Z735,Z3510,Z735,Z735⟩,⟨Z1431,Z4054,Z1431,Z1431⟩,Z2059,Z2767⟩⟩,⟨⟨⟨Z163,Z2910,Z163,Z163⟩,⟨Z977,Z3826,Z977,Z977⟩,⟨Z1579,Z4143,Z1579,Z1579⟩,(R Z2298 u41 41)⟩,⟨⟨Z454,Z3247,Z454,Z454⟩,⟨(R u7 Z1124 7),Z3935,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1772,Z2412⟩,⟨⟨Z612,Z3335,Z612,Z612⟩,⟨(R u123 Z1367 123),Z4004,(R u123 Z1367 123),(R u123 Z1367 123)⟩,(R u70 Z1938 70),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z777,Z3578,Z777,Z777⟩,⟨Z1481,(R Z4072 u53 53),Z1481,Z1481⟩,Z2170,Z2794⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u123 (R u121 Z3040 121) 123),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1002,Z3873,Z1002,Z1002⟩,⟨Z1613,Z4165,Z1613,Z1613⟩,Z2332⟩,⟨⟨Z490,Z3274,Z490,Z490⟩,⟨Z1168,Z3952,Z1168,Z1168⟩,Z1820,Z2439⟩,⟨⟨(R u6 Z650 6),Z3386,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1390,Z4020,Z1390,Z1390⟩,(R u7 Z1974 7),Z2665⟩,⟨⟨Z845,Z3632,Z845,Z845⟩,⟨Z1512,Z4089,Z1512,Z1512⟩,Z2223,Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2865,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z911,Z3719,Z911,Z911⟩,⟨Z1536,Z4111,Z1536,Z1536⟩,Z2250⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3158,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1055 u69 69),Z3905,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1653 1),Z2369⟩,⟨⟨Z550,Z3300,Z550,Z550⟩,⟨Z1212,Z3974,Z1212,Z1212⟩,Z1852,Z2476⟩,⟨⟨(R u7 Z704 7),Z3470,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1417,Z4042,Z1417,Z1417⟩,Z2025,Z2693⟩⟩,⟨⟨⟨Z88,Z2896,Z88,Z88⟩,⟨Z948,Z3764,Z948,Z948⟩,⟨Z1564,Z4129,Z1564,Z1564⟩,Z2268⟩,⟨⟨(R u65 Z399 65),Z3231,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1095 70),Z3921,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u114 Z1736 114),Z2390⟩,⟨⟨Z577,Z3316,Z577,Z577⟩,⟨Z1330,Z3990,Z1330,Z1330⟩,(R Z1901 u69 69),(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨Z749,Z3522,Z749,Z749⟩,⟨(R Z1452 u61 61),Z4059,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2063,Z2781⟩⟩,⟨⟨⟨Z189,(R u58 (R u57 Z2950 57) 58),Z189,Z189⟩,⟨Z984,Z3831,Z984,Z984⟩,⟨Z1584,(R Z4153 u53 53),Z1584,Z1584⟩,Z2306⟩,⟨⟨Z463,Z3257,Z463,Z463⟩,⟨(R u71 Z1139 71),Z3939,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1777,Z2416⟩,⟨⟨Z619,Z3351,Z619,Z619⟩,⟨Z1377,Z4008,Z1377,Z1377⟩,(R u70 Z1946 70),(R u123 Z2629 123)⟩,⟨⟨Z786,Z3593,Z786,Z786⟩,⟨Z1485,Z4076,Z1485,Z1485⟩,(R (R Z2191 u41 41) u59 59),Z2806⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u58 Z3064 58),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1009,Z3880,Z1009,Z1009⟩,Z1619,Z2341⟩,⟨⟨Z501,Z3278,Z501,Z501⟩,⟨Z1176,Z3956,Z1176,Z1176⟩,Z1824,Z2456⟩,⟨⟨(R u70 Z668 70),Z3403,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1394,Z4024,Z1394,Z1394⟩,(R u71 Z1988 71),(R u114 Z2675 114)⟩,⟨⟨Z873,Z3653,Z873,Z873⟩,⟨Z1517,Z4093,Z1517,Z1517⟩,Z2227,Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,Z3735,Z921,Z921⟩,⟨Z1540,Z4115,Z1540,Z1540⟩,Z2254⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3198,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1063 6),Z3909,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1679 65),Z2376⟩,⟨⟨Z554,Z3304,Z554,Z554⟩,⟨Z1269,Z3978,Z1269,Z1269⟩,(R (R Z1877 u5 5) u53 53),Z2482⟩,⟨⟨(R u71 Z720 71),Z3489,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1421,Z4046,Z1421,Z1421⟩,Z2035,Z2736⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2902,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z957,Z3791,Z957,Z957⟩,⟨Z1569,Z4134,Z1569,Z1569⟩,Z2272⟩,⟨⟨Z424,(R Z3235 u61 61),Z424,Z424⟩,⟨(R u70 Z1102 70),Z3927,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1749,Z2395⟩,⟨⟨Z590,Z3320,Z590,Z590⟩,⟨(R (R Z1346 u25 25) u59 59),Z3994,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u6 Z1914 6),Z2600⟩,⟨⟨Z758,Z3550,Z758,Z758⟩,⟨Z1457,Z4063,Z1457,Z1457⟩,Z2156,(R u114 Z2785 114)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u123 (R u121 Z3026 121) 123),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z991,Z3859,Z991,Z991⟩,⟨Z1593,Z4157,Z1593,Z1593⟩,(R Z2324 u105 105)⟩,⟨⟨Z471,Z3266,Z471,Z471⟩,⟨(R u71 Z1148 71),Z3943,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1794,Z2421⟩,⟨⟨(R Z628 u69 69),Z3373,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1381,Z4012,Z1381,Z1381⟩,(R u70 Z1951 70),Z2647⟩,⟨⟨Z792,Z3613,Z792,Z792⟩,⟨Z1494,Z4080,Z1494,Z1494⟩,(R (R Z2196 u41 41) u59 59),Z2814⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3077 u59 59),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1032,Z3884,Z1032,Z1032⟩,Z1623,Z2356⟩,⟨⟨Z510,Z3282,Z510,Z510⟩,⟨Z1187,Z3960,Z1187,Z1187⟩,Z1833,Z2460⟩,⟨⟨(R u70 Z676 70),Z3427,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1404,Z4029,Z1404,Z1404⟩,(R u71 Z1997 71),Z2679⟩,⟨⟨(R u114 Z880 114),Z3660,(R u114 Z880 114),(R u114 Z880 114)⟩,⟨Z1522,Z4098,Z1522,Z1522⟩,Z2231,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2885,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z928,Z3756,Z928,Z928⟩,⟨Z1547,Z4120,Z1547,Z1547⟩,Z2260⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3205 u122 122) u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1073 6),Z3913,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1721,Z2380⟩,⟨⟨Z564,Z3308,Z564,Z564⟩,⟨Z1312,Z3982,Z1312,Z1312⟩,Z1883,Z2486⟩,⟨⟨(R u71 Z727 71),Z3501,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1425,Z4050,Z1425,Z1425⟩,Z2048,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2906,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z973,Z3816,Z973,Z973⟩,⟨Z1573,Z4138,Z1573,Z1573⟩,Z2278⟩,⟨⟨Z448,(R u123 Z3243 123),Z448,Z448⟩,⟨(R u7 Z1116 7),Z3931,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1757,Z2404⟩,⟨⟨(R Z602 u5 5),Z3327,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1356,Z3998,Z1356,Z1356⟩,(R u6 Z1921 6),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z769,Z3572,Z769,Z769⟩,⟨(R (R Z1477 u89 89) u125 125),Z4067,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R (R Z2166 u105 105) u122 122),(R u114 Z2790 114)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u123 (R u121 Z3036 121) 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z998,Z3863,Z998,Z998⟩,⟨Z1609,(R Z4161 u53 53),Z1609,Z1609⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z478,Z3270,Z478,Z478⟩,⟨(R u71 Z1155 71),Z3947,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1798,Z2432⟩,⟨⟨(R u6 Z635 6),Z3380,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1385,Z4016,Z1385,Z1385⟩,(R u7 Z1965 7),Z2655⟩,⟨⟨(R u65 Z821 65),Z3617,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1508,(R Z4085 u53 53),Z1508,Z1508⟩,(R u123 Z2206 123),(R Z2830 u53 53)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u123 Z3086 123),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1039,Z3896,Z1039,Z1039⟩,Z1635,Z2360⟩,⟨⟨Z526,Z3292,Z526,Z526⟩,⟨Z1194,Z3964,Z1194,Z1194⟩,Z1841,Z2465⟩,⟨⟨Z686,Z3436,Z686,Z686⟩,⟨Z1408,Z4033,Z1408,Z1408⟩,(R u71 Z2003 71),(R u114 Z2685 114)⟩,⟨⟨(R u114 Z889 114),Z3680,(R u114 Z889 114),(R u114 Z889 114)⟩,⟨Z1528,Z4102,Z1528,Z1528⟩,Z2235,Z2854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
