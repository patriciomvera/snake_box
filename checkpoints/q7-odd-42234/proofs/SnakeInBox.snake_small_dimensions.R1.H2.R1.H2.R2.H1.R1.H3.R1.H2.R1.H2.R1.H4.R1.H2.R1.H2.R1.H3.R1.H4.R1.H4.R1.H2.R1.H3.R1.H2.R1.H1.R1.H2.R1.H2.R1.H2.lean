import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9372026984762097385646) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 3473785) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216705591) (lf 136903762043081)) (node (node (lf 1302663) (lf 141304358887615) (lf 1302663) (lf 1302663)) (node (lf 1053944578930204834) (lf 12482723847) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13624713411) (lf 122610245099679)) (node (node (lf 31338296188951) (lf 3514795) (lf 31338296188951) (lf 31338296188951)) (node (lf 1466515) (lf 131951596797976) (lf 1466515) (lf 1466515)) (lf 8560226109437932765320) (lf 61029942616103)) (node (node (lf 12819112095) (lf 3408193) (lf 12819112095) (lf 12819112095)) (node (lf 12953526425) (lf 136353804124246) (lf 12953526425) (lf 12953526425)) (lf 53331750395977) (lf 1062978719843958954))) (node (node (node (lf 172037) (lf 141303419347177) (lf 172037) (lf 172037)) (node (lf 1384489) (lf 3539327) (lf 1384489) (lf 1384489)) (lf 140200551866551) (lf 122610245001371)) (node (node (lf 1204243) (lf 70927023743073) (lf 1204243) (lf 1204243)) (node (lf 12685025453) (lf 16107044871) (lf 12685025453) (lf 12685025453)) (lf 1646789) (lf 106389051217826615441096736)) (node (node (lf 6789122479188201341064) (lf 3178773) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103366442500260) (lf 139649252048936) (lf 103366442500260) (lf 103366442500260)) (lf 981897982156300482) (lf 1908841)) (node (node (lf 87045020344130017658339344) (lf 3244363) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 105016045559979) (lf 128658296356966) (lf 105016045559979) (lf 105016045559979)) (lf 8855446076609906966672) (lf 132507057873069))) (node (node (node (lf 1122313) (lf 13872528070709319761976) (lf 1122313) (lf 1122313)) (node (lf 128105521160359) (lf 12483338298) (lf 128105521160359) (lf 128105521160359)) (lf 96716463925156082222497824) (lf 14832853149)) (node (node (lf 1220755) (lf 141304359002305) (lf 1220755) (lf 1220755)) (node (lf 16040468655) (lf 12885426193) (lf 16040468655) (lf 16040468655)) (lf 127008023060679) (lf 9445746397716005191888)) (node (node (lf 120407194820755) (lf 3277089) (lf 120407194820755) (lf 120407194820755)) (node (lf 101717107859607) (lf 14631256122) (lf 101717107859607) (lf 101717107859607)) (lf 14832771277) (lf 132506789404873)) (node (node (lf 2886000675) (lf 3342687) (lf 2886000675) (lf 2886000675)) (lf 68723839311931) (lf 1540282755513507910) (lf 69826572574827))) (node (node (node (lf 1417361) (lf 141304224653533) (lf 1417361) (lf 1417361)) (node (lf 58827831861283) (lf 16107217008) (lf 58827831861283) (lf 58827831861283)) (lf 106115557171361) (lf 69825498701855)) (node (node (lf 87421443301523) (lf 141303419248833) (lf 87421443301523) (lf 87421443301523)) (node (lf 91882494649641645491191824) (lf 16643981329) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 99135754527523827993837576) (lf 15638225093)) (node (node (lf 14832378013) (lf 3178801) (lf 14832378013) (lf 14832378013)) (node (lf 66524279136281) (lf 138551351017536) (lf 66524279136281) (lf 66524279136281)) (lf 100949364644900102929465414) (lf 1925227)) (node (node (lf 11611185315) (lf 3457387) (lf 11611185315) (lf 11611185315)) (lf 16980123837) (lf 66526963769431) (lf 132507192090831)))) (node (node (node (node (lf 1204357) (lf 62129454063665) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 3219847) (lf 100617059377319) (lf 100617059377319)) (lf 69823216672799) (lf 16711950553)) (node (node (lf 1695903) (lf 140754603065534) (lf 1695903) (lf 1695903)) (node (lf 4094009387) (lf 13422362631) (lf 4094009387) (lf 4094009387)) (lf 15235375299) (lf 140202699579551)) (node (node (lf 48932092846103) (lf 3178765) (lf 48932092846103) (lf 48932092846103)) (node (lf 12550824099) (lf 100066832859176) (lf 12550824099) (lf 12550824099)) (lf 1663051) (lf 1612345848116068390)) (node (node (lf 14966579355) (lf 3522881) (lf 14966579355) (lf 14966579355)) (node (lf 16711622809) (lf 15436824678) (lf 16711622809) (lf 16711622809)) (lf 101553310987325458780586000) (lf 62129722712141))) (node (node (node (lf 1220741) (lf 132506789224625) (lf 1220741) (lf 1220741)) (node (lf 31338833174537) (lf 1106053) (lf 31338833174537) (lf 31338833174537)) (lf 140200551833759) (lf 120960977551514)) (node (node (lf 10403094675) (lf 70926889590881) (lf 10403094675) (lf 10403094675)) (node (lf 15906349229) (lf 16912449543) (lf 15906349229) (lf 15906349229)) (lf 56629748359235) (lf 106390194929469984315408416)) (node (node (lf 7969822190145161576584) (lf 3326231) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103366442385556) (lf 117659958689846) (lf 103366442385556) (lf 103366442385556)) (lf 5167996997) (lf 66527500755017)) (node (node (lf 123708011454623) (lf 3457359) (lf 123708011454623) (lf 123708011454623)) (node (lf 105015911276715) (lf 139653412798566) (lf 105015911276715) (lf 105015911276715)) (lf 14832836757) (lf 139104127639757))) (node (node (node (lf 6198790635083801870468) (lf 136904835801273) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447385737) (lf 13422862408) (lf 128104447385737) (lf 128104447385737)) (lf 96718788228421268019740704) (lf 16980386013)) (node (node (lf 1286293) (lf 141304358904033) (lf 1286293) (lf 1286293)) (node (lf 12819226791) (lf 14362001425) (lf 12819226791) (lf 12819226791)) (lf 127008023109831) (lf 9445746397715736690848)) (node (node (lf 981871590655615122) (lf 3211559) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 7010591510958326464662) (lf 131953878499386) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15906611405) (lf 128108608430249)) (node (node (lf 12013838499) (lf 3490145) (lf 12013838499) (lf 12013838499)) (lf 11658900734477227884572) (lf 1540282755446259734) (lf 62129856897071))) (node (node (node (lf 1417373) (lf 140754468831420) (lf 1417373) (lf 1417373)) (node (lf 102816082665643) (lf 16912523388) (lf 102816082665643) (lf 102816082665643)) (lf 141300197695649) (lf 12913288357382309134366)) (node (node (lf 118209782161559) (lf 9482770506746634698944) (lf 118209782161559) (lf 118209782161559)) (node (lf 132504104607919) (lf 17046683665) (lf 132504104607919) (lf 132504104607919)) (lf 119310502125765) (lf 15235326117)) (node (node (lf 8117414157133615939732) (lf 3408183) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279021593) (lf 123158724870216) (lf 66524279021593) (lf 66524279021593)) (lf 16040730831) (lf 1630363545496281162)) (node (node (lf 1384613) (lf 3375473) (lf 1384613) (lf 1384613)) (lf 16980091037) (lf 66526426882073) (lf 132507192058031)))) (node (node (node (node (lf 1335431) (lf 111225898279995991998988336) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 3441021) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117051) (lf 16711884953)) (node (node (lf 139273) (lf 2105473) (lf 139273) (lf 139273)) (node (lf 4094009381) (lf 1785863) (lf 4094009381) (lf 4094009381)) (lf 112713432342723) (lf 9371954918371161129118)) (node (node (lf 84628054252196339615170568) (lf 3293453) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12416606357) (lf 117659019165736) (lf 12416606357) (lf 12416606357)) (lf 120410416455883) (lf 128108608643271)) (node (node (lf 8191210140627843104918) (lf 3227975) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614182553) (lf 16913219708) (lf 136901614182553) (lf 136901614182553)) (lf 123709085573321) (lf 68727060930637))) (node (node (node (lf 73735) (lf 9445818464107209818288) (lf 73735) (lf 73735)) (node (lf 89464347826477860678582308) (lf 1187973) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9371810785588751483038) (lf 68725987057693)) (node (node (lf 12013756563) (lf 70926889394241) (lf 12013756563) (lf 12013756563)) (node (lf 7449485359) (lf 10200743953) (lf 7449485359) (lf 7449485359)) (lf 56630687883331) (lf 141302345490649)) (node (node (lf 10404224882845128286226) (lf 3490073) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 34638307581975) (lf 128655075131446) (lf 34638307581975) (lf 34638307581975)) (lf 7315529805) (lf 66528037642281)) (node (node (lf 7084274890716363292816) (lf 3408215) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 855787295844221098) (lf 139653681234026) (lf 855787295844221098) (lf 855787295844221098)) (lf 14765719700) (lf 16175177901))) (node (node (node (lf 368657) (lf 136904768684216) (lf 368657) (lf 368657)) (node (lf 8560081976655523119240) (lf 1785989) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744829) (lf 16980353229)) (node (node (lf 30238650343447) (lf 141304224751841) (lf 30238650343447) (lf 30238650343447)) (node (lf 1450033) (lf 15033171985) (lf 1450033) (lf 1450033)) (lf 8486466157489772093574) (lf 1859779)) (node (node (lf 4093911069) (lf 3424553) (lf 4093911069) (lf 4093911069)) (node (lf 855785096552431766) (lf 109964048269376) (lf 855785096552431766) (lf 855785096552431766)) (lf 5436465223) (lf 16712016073)) (node (node (lf 15235080355) (lf 3408231) (lf 15235080355) (lf 15235080355)) (lf 139101174472891) (lf 122609976533143) (lf 61030076833871))) (node (node (node (lf 253969) (lf 2089087) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 1105937) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595480224) (lf 123710025195679)) (node (node (lf 118209782210711) (lf 3195139) (lf 118209782210711) (lf 118209782210711)) (node (lf 132504104607913) (lf 102264782405656) (lf 132504104607913) (lf 132504104607913)) (lf 128107668906183) (lf 15906414757)) (node (node (lf 6375612447) (lf 3522871) (lf 6375612447) (lf 6375612447)) (node (lf 16711622839) (lf 136352864600136) (lf 16711622839) (lf 16711622839)) (lf 14966972615) (lf 130307900137643)) (node (node (lf 30239321546787) (lf 3482023) (lf 30239321546787) (lf 30239321546787)) (lf 35738356244527) (lf 66526426767385) (lf 131407411994831)))) (node (node (node (node (lf 1597603) (lf 132507192107217) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 3408255) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200686117039) (lf 136903761928345)) (node (node (lf 1187977) (lf 70927023841345) (lf 1187977) (lf 1187977)) (node (lf 11611234469) (lf 15435874311) (lf 11611234469) (lf 11611234469)) (lf 13758931139) (lf 53332690051105)) (node (node (lf 101715094462613) (lf 3244303) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685090981) (lf 128654135607336) (lf 12685090981) (lf 12685090981)) (lf 120410416439491) (lf 1071984270166999206)) (node (node (lf 53330676293663) (lf 3457353) (lf 53330676293663) (lf 53330676293663)) (node (lf 1414164371881812010) (lf 131956428636256) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 132506252353741) (lf 13429788193594314162220))) (node (node (node (lf 1122439) (lf 1851570) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678565896) (lf 11275378728) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 35738356162593) (lf 139103322218715)) (node (node (lf 10268876947) (lf 70926084087873) (lf 10268876947) (lf 10268876947)) (node (lf 7449600047) (lf 12214255633) (lf 7449600047) (lf 7449600047)) (lf 118210990497987) (lf 141302345474257)) (node (node (lf 102814874558611) (lf 3244315) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579666835849238) (lf 139650191573046) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 13758980293) (lf 16712016103)) (node (node (lf 8265006124671490523280) (lf 3539287) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 855786745484361882) (lf 138555109113976) (lf 855786745484361882) (lf 855786745484361882)) (lf 1761367) (lf 16980484269))) (node (node (node (lf 630789) (lf 8389500989) (lf 630789) (lf 630789)) (node (lf 1400875) (lf 15436128358) (lf 1400875) (lf 1400875)) (lf 106115691323553) (lf 53332690001999)) (node (node (lf 47832446984211) (lf 141304224555201) (lf 47832446984211) (lf 47832446984211)) (node (lf 62125695672361) (lf 15704342545) (lf 62125695672361) (lf 62125695672361)) (lf 44535120453641) (lf 15504007331)) (node (node (lf 12684861595) (lf 3195179) (lf 12684861595) (lf 12684861595)) (node (lf 35737953558553) (lf 126456722931776) (lf 35737953558553) (lf 35737953558553)) (lf 6375989323) (lf 136905372803241)) (node (node (lf 1315075282931302404) (lf 3539303) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 139100906021037) (lf 999917878962077846) (lf 69826438291535))) (node (node (node (lf 9961593105864873607174) (lf 1720445434923302974) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129205167022243) (lf 11274616839) (lf 129205167022243) (lf 129205167022243)) (lf 4765294659) (lf 140202833862863)) (node (node (lf 7896026205551489900678) (lf 3285391) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8855301943827497287824) (lf 14630977560) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 119310502109321) (lf 129757540286628)) (node (node (lf 6375858207) (lf 3522875) (lf 6375858207) (lf 6375858207)) (node (lf 101717107875993) (lf 123159664394326) (lf 101717107875993) (lf 101717107875993)) (lf 1712209) (lf 129207851638955)) (node (node (lf 56628540153895) (lf 3375481) (lf 56628540153895) (lf 56628540153895)) (lf 35738356211743) (lf 14564384921) (lf 140203773452495))))) (node (node (node (node (node (lf 286725) (lf 9372022478413690945710) (lf 286725) (lf 286725)) (node (lf 96218610196643) (lf 3506553) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705583) (lf 119311441666201)) (node (node (lf 1433735) (lf 141304358756543) (lf 1433735) (lf 1433735)) (node (lf 1053944579064422562) (lf 12483354682) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 15235326147) (lf 140202699612367)) (node (node (lf 48930482233367) (lf 3547567) (lf 48930482233367) (lf 48930482233367)) (node (lf 12550856883) (lf 136349643374616) (lf 12550856883) (lf 12550856883)) (lf 8560262138234951729288) (lf 61029808136231)) (node (node (lf 14966595743) (lf 3440961) (lf 14966595743) (lf 14966595743)) (node (lf 16711688377) (lf 138552827412566) (lf 16711688377) (lf 16711688377)) (lf 62127843418185) (lf 1071985919098699946))) (node (node (node (lf 303109) (lf 141303419347121) (lf 303109) (lf 303109)) (node (lf 31339370061863) (lf 57349) (lf 31339370061863) (lf 31339370061863)) (lf 140200551866543) (lf 122060556427466)) (node (node (lf 1543675923) (lf 70927023743041) (lf 1543675923) (lf 1543675923)) (node (lf 15906250925) (lf 16107233392) (lf 15906250925) (lf 15906250925)) (lf 1679557) (lf 106390194929471084095537184)) (node (node (lf 7969714099905612644488) (lf 3227925) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103366442500244) (lf 102266795671606) (lf 103366442500244) (lf 103366442500244)) (lf 1053955576194228418) (lf 66528037642343)) (node (node (lf 87046200935750735069642768) (lf 3260747) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105016045559963) (lf 131956831289446) (lf 105016045559963) (lf 105016045559963)) (lf 8855446076609906933904) (lf 16980484331))) (node (node (node (lf 40134926082057) (lf 141303956185305) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289445) (lf 12885426181) (lf 128104984289445) (lf 128104984289445)) (lf 96718788228421268288241712) (lf 139103053766861)) (node (node (lf 10537345173) (lf 141304358969585) (lf 10537345173) (lf 10537345173)) (node (lf 11745452199) (lf 12886089792) (lf 11745452199) (lf 11745452199)) (lf 118211393151171) (lf 8302034753247350751392)) (node (node (lf 120409073901723) (lf 3391779) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642841255) (lf 123157785346106) (lf 105015642841255) (lf 105015642841255)) (lf 15906513101) (lf 132506789404841)) (node (node (lf 1306066984232058915) (lf 3375457) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 68723570860077) (lf 1540282755513507862) (lf 62129856929871))) (node (node (node (lf 1679505) (lf 141304224653501) (lf 1679505) (lf 1679505)) (node (lf 10994520702001000833058) (lf 16643981317) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197728441) (lf 69825364418639)) (node (node (lf 100615582834835) (lf 9482770506747171700960) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030849709) (lf 16644186232) (lf 132503030849709) (lf 132503030849709)) (lf 99135754527527676485877768) (lf 15638225061)) (node (node (lf 12684861589) (lf 3211569) (lf 12684861589) (lf 12684861589)) (node (lf 35737953443865) (lf 139650862661696) (lf 35737953443865) (lf 35737953443865)) (lf 14027448523) (lf 61030211084331)) (node (node (lf 1351843) (lf 3309933) (lf 1351843) (lf 1351843)) (lf 139101174472877) (lf 53332287348761) (lf 132507192090799)))) (node (node (node (node (lf 1335429) (lf 111225898279995991999184976) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 3375485) (lf 127005338443943) (lf 127005338443943)) (lf 106115691405495) (lf 15101272217)) (node (node (lf 1695919) (lf 140754602934462) (lf 1695919) (lf 1695919)) (node (lf 7315234859) (lf 13422878792) (lf 7315234859) (lf 7315234859)) (lf 1017924579749298371) (lf 9371954918371161194702)) (node (node (lf 84626873552489231146975240) (lf 3195149) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12550824083) (lf 102265856147496) (lf 12550824083) (lf 12550824083)) (lf 1486230763086635074) (lf 13208364209916567142438)) (node (node (lf 12819095703) (lf 3547567) (lf 12819095703) (lf 12819095703)) (node (lf 106115288604825) (lf 15705260138) (lf 106115288604825) (lf 106115288604825)) (lf 101553901350691461298487312) (lf 62129722712109))) (node (node (node (lf 1351813) (lf 9445818464107210014928) (lf 1351813) (lf 1351813)) (node (lf 57727112241161) (lf 139269) (lf 57727112241161) (lf 57727112241161)) (lf 7084410014100092207262) (lf 122060489179290)) (node (node (lf 12013707411) (lf 70926889590849) (lf 12013707411) (lf 12013707411)) (node (lf 8707709976289488486564) (lf 16912539772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47834058006599) (lf 123710025212121)) (node (node (lf 7969822190145161560200) (lf 3375385) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1499191) (lf 14631223350) (lf 1499191) (lf 1499191)) (lf 7315497035) (lf 66527500754985)) (node (node (lf 106113677893785) (lf 3178833) (lf 106113677893785) (lf 106113677893785)) (node (lf 105015911276699) (lf 131957099724906) (lf 105015911276699) (lf 105015911276699)) (lf 14564237461) (lf 139104127639725))) (node (node (node (lf 7379382255801213173892) (lf 140754200363224) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521225897) (lf 14362001413) (lf 128105521225897) (lf 128105521225897)) (lf 96718788228420168508112928) (lf 15101304989)) (node (node (lf 1237015) (lf 141304358904001) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 14362484822) (lf 16040452263) (lf 16040452263)) (lf 7896134315035445444742) (lf 9445746396616225063072)) (node (node (lf 1286173) (lf 3227943) (lf 1286173) (lf 1286173)) (node (lf 855785096552530086) (lf 136351925076026) (lf 855785096552530086) (lf 855785096552530086)) (lf 8707854109071898132676) (lf 16712081641)) (node (node (lf 15235063971) (lf 3514795) (lf 15235063971) (lf 15235063971)) (lf 12953559227) (lf 122610110881991) (lf 69826572574799))) (node (node (node (lf 1679517) (lf 140754468700348) (lf 1679517) (lf 1679517)) (node (lf 129204361732267) (lf 17046683653) (lf 129204361732267) (lf 129204361732267)) (lf 7121298999747529801888) (lf 123710025195735)) (node (node (lf 100615985488019) (lf 9482770504547611443392) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751766697) (lf 17046839422) (lf 106114751766697) (lf 106114751766697)) (lf 128106595147973) (lf 15906709701)) (node (node (lf 1302559) (lf 3424567) (lf 1302559) (lf 1302559)) (node (lf 12953526455) (lf 126457259802696) (lf 12953526455) (lf 12953526455)) (lf 13893198023) (lf 1630363545496281130)) (node (node (lf 1417381) (lf 3408241) (lf 1417381) (lf 1417381)) (lf 9298023808194401632412) (lf 66526963769417) (lf 140203907735759)))) (node (node (node (node (lf 1597575) (lf 111225898279995991730552880) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 3506557) (lf 127005875298467) (lf 127005875298467)) (lf 106115691372719) (lf 136904298930377)) (node (node (lf 270353) (lf 70927023841401) (lf 270353) (lf 270353)) (node (lf 7315234853) (lf 1785991) (lf 7315234853) (lf 7315234853)) (lf 13490495683) (lf 9371954918370892693662)) (node (node (lf 84628054252200188107210760) (lf 3326221) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685041829) (lf 14631108648) (lf 12685041829) (lf 12685041829)) (lf 129206509478091) (lf 131407277777095)) (node (node (lf 1318945) (lf 3375433) (lf 1318945) (lf 1318945)) (node (lf 9150449853405433495704) (lf 17047437438) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 132505178595529) (lf 68727060930605))) (node (node (node (lf 188423) (lf 9445818464106941382832) (lf 188423) (lf 188423)) (node (lf 89464347790445215167578120) (lf 10200743941) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9371810785588483047582) (lf 1567305453124812828)) (node (node (lf 801725406134829203) (lf 70926621089889) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3154468903) (lf 10201735192) (lf 3154468903) (lf 3154468903)) (lf 56630687948871) (lf 123710025179297)) (node (node (lf 1270031589472165906) (lf 3522841) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1396149973103861798) (lf 131953610063926) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 6241755205) (lf 62129453998121)) (node (node (lf 8264866511433774596240) (lf 3424599) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 855787295844221082) (lf 136355548954736) (lf 855787295844221082) (lf 855787295844221082)) (lf 14497120404) (lf 139104396091597))) (node (node (node (lf 630801) (lf 1153058409375531192) (lf 630801) (lf 630801)) (node (lf 8560118005452542083208) (lf 15033171973) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115691389105) (lf 16980353181)) (node (node (lf 47830836387863) (lf 141304224751809) (lf 47830836387863) (lf 47830836387863)) (node (lf 62125695688745) (lf 15033573472) (lf 62125695688745) (lf 62125695688745)) (lf 8486466157489704943750) (lf 1859747)) (node (node (lf 6241394717) (lf 3457321) (lf 6241394717) (lf 6241394717)) (node (lf 855784546461073558) (lf 117660629778496) (lf 855784546461073558) (lf 855784546461073558)) (lf 6376005711) (lf 16712016041)) (node (node (lf 12013887651) (lf 3424615) (lf 12013887651) (lf 12013887651)) (lf 12685107373) (lf 122060287959238) (lf 61030076833839))) (node (node (node (lf 385041) (lf 69826438225983) (lf 385041) (lf 385041)) (node (lf 102816082649251) (lf 1187975) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933327044768) (lf 123710025162959)) (node (node (lf 6715326495144419672198) (lf 3219847) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7084346957107568115856) (lf 105563317338136) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 119311039013061) (lf 129757943185604)) (node (node (lf 2080595991) (lf 3359035) (lf 2080595991) (lf 2080595991)) (node (lf 106115288719529) (lf 138551887888456) (lf 106115288719529) (lf 106115288719529)) (lf 16040714439) (lf 131407411962059)) (node (node (lf 56627600613411) (lf 3506545) (lf 56627600613411) (lf 56627600613411)) (lf 35738356244511) (lf 15101272279) (lf 131407411994799)))) (node (node (node (node (lf 873787397950718084) (lf 141303419363561) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322021408760414342) (lf 3441023) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 140200686117023) (lf 9150593986187843141784)) (node (node (lf 1319057) (lf 70927023808625) (lf 1319057) (lf 1319057)) (node (lf 12684992683) (lf 15436144742) (lf 12684992683) (lf 12684992683)) (lf 1614019) (lf 53332689952801)) (node (node (lf 119309428007063) (lf 3260687) (lf 119309428007063) (lf 119309428007063)) (node (lf 12685090965) (lf 131952670539816) (lf 12685090965) (lf 12685090965)) (lf 129206509461699) (lf 1044962122311188646)) (node (node (lf 35736342732825) (lf 3490121) (lf 35736342732825) (lf 35736342732825)) (node (lf 1414164371881811994) (lf 136354475212896) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 132506252353737) (lf 16175177963))) (node (node (node (lf 1237127) (lf 1024121) (lf 1237127) (lf 1237127)) (node (lf 97318121824421) (lf 12214255621) (lf 97318121824421) (lf 97318121824421)) (lf 70922862583841) (lf 123709890977949)) (node (node (lf 10268876947) (lf 141304359002361) (lf 10268876947) (lf 10268876947)) (node (lf 11879702699) (lf 12215001142) (lf 11879702699) (lf 11879702699)) (lf 127007083520195) (lf 141302345474209)) (node (node (lf 120407060603027) (lf 3277083) (lf 120407060603027) (lf 120407060603027)) (node (lf 1396149973036613654) (lf 105565599039546) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 14832738507) (lf 15638257865)) (node (node (lf 1335331) (lf 3277149) (lf 1335331) (lf 1335331)) (node (lf 1548349) (lf 139654620758136) (lf 1548349) (lf 1548349)) (lf 52232775721031) (lf 9298240007368015970476))) (node (node (node (lf 368669) (lf 8389369917) (lf 368669) (lf 368669)) (node (lf 32438613270563) (lf 15704342533) (lf 32438613270563) (lf 32438613270563)) (lf 141300197744817) (lf 69825498701911)) (node (node (lf 47832447049751) (lf 141303956250849) (lf 47832447049751) (lf 47832447049751)) (node (lf 62126769446957) (lf 15704662122) (lf 62126769446957) (lf 62126769446957)) (lf 99135754527527676485877828) (lf 15772442819)) (node (node (lf 14832345243) (lf 3260715) (lf 14832345243) (lf 14832345243)) (node (lf 66524816023607) (lf 128655746220096) (lf 66524816023607) (lf 66524816023607)) (lf 6375989319) (lf 132506789159081)) (node (node (lf 95119098552483) (lf 3359083) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021021) (lf 122060220711062) (lf 69826438291503))) (node (node (node (lf 1302673) (lf 14093889002892771967038) (lf 1302673) (lf 1302673)) (node (lf 837765199746654370) (lf 11275395112) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033730115) (lf 140202833862815)) (node (node (lf 7896026205551422750854) (lf 3350935) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499315) (lf 123155503644696) (lf 1499315) (lf 1499315)) (lf 128107668971721) (lf 129757942939812)) (node (node (lf 86441664369572614550798358) (lf 3277117) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 136901614297257) (lf 126458199326806) (lf 136901614297257) (lf 136901614297257)) (lf 53331750412361) (lf 1071986469458690250)) (node (node (lf 56628540137507) (lf 3408249) (lf 56628540137507) (lf 56628540137507)) (lf 69823350956087) (lf 123709622509769) (lf 140203773452463))))) (node (node (node (node (node (lf 548869) (lf 1974385) (lf 548869) (lf 548869)) (node (lf 100616656707747) (lf 3539321) (lf 100616656707747) (lf 100616656707747)) (lf 69823216705567) (lf 136903762043033)) (node (node (lf 1695879) (lf 140203773386943) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 12885426183) (lf 1417261) (lf 1417261)) (lf 13624729795) (lf 140202699612319)) (node (node (lf 31337759301641) (lf 3383707) (lf 31337759301641) (lf 31337759301641)) (node (lf 12282388643) (lf 138548666662936) (lf 12282388643) (lf 12282388643)) (lf 8560262142083443769480) (lf 1612349146718330950)) (node (node (lf 10671579287) (lf 3473729) (lf 10671579287) (lf 10671579287)) (node (lf 12416524441) (lf 139652339056726) (lf 12416524441) (lf 12416524441)) (lf 62128917192781) (lf 1941613))) (node (node (node (lf 565253) (lf 141303419314385) (lf 565253) (lf 565253)) (node (lf 26940786663433) (lf 1105925) (lf 26940786663433) (lf 26940786663433)) (lf 140200551866527) (lf 122060556427418)) (node (node (lf 1812127763) (lf 70927023611969) (lf 1812127763) (lf 1812127763)) (node (lf 12684992677) (lf 16643981319) (lf 12684992677) (lf 12684992677)) (lf 1630279) (lf 106390194929471084095471648)) (node (node (lf 7969822190145161576596) (lf 3277077) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 101167016476820) (lf 105565330604086) (lf 101167016476820) (lf 101167016476820)) (lf 1679437) (lf 62129454243913)) (node (node (lf 87046201075363972919820304) (lf 3342667) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 103916399648923) (lf 136354877866086) (lf 103916399648923) (lf 103916399648923)) (lf 8855446076609772716176) (lf 15906726093))) (node (node (node (lf 79790579942186610048679940) (lf 141303956185273) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 101716168319113) (lf 12885991488) (lf 101716168319113) (lf 101716168319113)) (lf 96718788228421268288241696) (lf 139103053766813)) (node (node (lf 10537345173) (lf 141304358969569) (lf 10537345173) (lf 10537345173)) (node (lf 12819226795) (lf 13422362641) (lf 12819226795) (lf 12819226795)) (lf 127007486173379) (lf 9445746397716005191840)) (node (node (lf 120409073868947) (lf 3178789) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015642841239) (lf 126456320278586) (lf 105015642841239) (lf 105015642841239)) (lf 14832738501) (lf 136904835915977)) (node (node (lf 11208532131) (lf 3440993) (lf 11208532131) (lf 11208532131)) (lf 68723839311917) (lf 1540279456911376406) (lf 69826572574823))) (node (node (node (lf 1286277) (lf 141304224522429) (lf 1286277) (lf 1286277)) (node (lf 10994736874783114616866) (lf 16644087928) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 141300197728433) (lf 69825364418591)) (node (node (lf 100615985504407) (lf 9482770506747171700928) (lf 100615985504407) (lf 100615985504407)) (node (lf 106114751783081) (lf 16912449553) (lf 106114751783081) (lf 106114751783081)) (lf 99135754527527676485861384) (lf 15906660549)) (node (node (lf 14832345237) (lf 3309873) (lf 14832345237) (lf 14832345237)) (node (lf 66524816023593) (lf 117661166649416) (lf 66524816023593) (lf 66524816023593)) (lf 14027448519) (lf 59930564976683)) (node (node (lf 11611218085) (lf 3342701) (lf 11611218085) (lf 11611218085)) (lf 139101174472861) (lf 66526426882121) (lf 140203907735783)))) (node (node (node (node (lf 1597573) (lf 111225898279995991999184944) (lf 1597573) (lf 1597573)) (node (lf 127005875314855) (lf 3391869) (lf 127005875314855) (lf 127005875314855)) (lf 106115691405487) (lf 16711885001)) (node (node (lf 927837191354318982) (lf 1153061708313116862) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703013) (lf 14362001415) (lf 3288703013) (lf 3288703013)) (lf 1613893) (lf 8265145767599913156766)) (node (node (lf 84628054144109948558278664) (lf 3244301) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12685090995) (lf 105564391079976) (lf 12685090995) (lf 12685090995)) (lf 1486246156249423938) (lf 1612349146650951718)) (node (node (lf 14966579351) (lf 3178821) (lf 14966579351) (lf 14966579351)) (node (lf 136902151184553) (lf 16107913328) (lf 136902151184553) (lf 136902151184553)) (lf 123709085573325) (lf 68726792478797))) (node (node (node (lf 1613957) (lf 9445818464107210014896) (lf 1613957) (lf 1613957)) (node (lf 57727649128457) (lf 1187845) (lf 57727649128457) (lf 57727649128457)) (lf 9371810785588751548590) (lf 1810525)) (node (node (lf 10403111059) (lf 70926889525345) (lf 10403111059) (lf 10403111059)) (node (lf 3288719403) (lf 17046683655) (lf 3288719403) (lf 3288719403)) (lf 56630151028807) (lf 141302345490653)) (node (node (lf 1269787) (lf 3424537) (lf 1269787) (lf 1269787)) (node (lf 34638441930775) (lf 123157516910646) (lf 34638441930775) (lf 34638441930775)) (lf 5436448837) (lf 57731273269289)) (node (node (lf 123708011454621) (lf 3342673) (lf 123708011454621) (lf 123708011454621)) (node (lf 105015911211163) (lf 136355146301546) (lf 105015911211163) (lf 105015911211163)) (lf 14832672917) (lf 16980517101))) (node (node (node (lf 7379454313395251101828) (lf 140754200363192) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6789194545579406164104) (lf 14362386518) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691421881) (lf 139103322218701)) (node (node (lf 30238247673875) (lf 141304358772929) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040583343) (lf 1785873) (lf 16040583343) (lf 16040583343)) (lf 8486430125394151096454) (lf 1892579)) (node (node (lf 4093878299) (lf 3375401) (lf 4093878299) (lf 4093878299)) (node (lf 855785096552530070) (lf 138550948364346) (lf 855785096552530070) (lf 855785096552530070)) (lf 1695823) (lf 16175145161)) (node (node (lf 11476983971) (lf 3539297) (lf 11476983971) (lf 11476983971)) (lf 106115557187757) (lf 122610110881943) (lf 69826572574767))) (node (node (node (lf 1679533) (lf 139104060407996) (lf 1679533) (lf 1679533)) (node (lf 102815948431523) (lf 17046741118) (lf 102815948431523) (lf 102815948431523)) (lf 9445602264933595545776) (lf 123710025195727)) (node (node (lf 118208171532435) (lf 9482761497348356702400) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030833321) (lf 92369177608216) (lf 132503030833321) (lf 132503030833321)) (lf 119311039013063) (lf 15906709669)) (node (node (lf 2214846487) (lf 3473719) (lf 2214846487) (lf 2214846487)) (node (lf 12416639145) (lf 128656283091016) (lf 12416639145) (lf 12416639145)) (lf 14966972619) (lf 1630363545428901930)) (node (node (lf 1368103) (lf 3441009) (lf 1368103) (lf 1368103)) (lf 1564735) (lf 53332287234073) (lf 140203907735727)))) (node (node (node (node (lf 1335443) (lf 111225898279994892218925104) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 3359103) (lf 127005875364007) (lf 127005875364007)) (lf 106115691372703) (lf 123709622395033)) (node (node (lf 401425) (lf 70927023841393) (lf 401425) (lf 401425)) (node (lf 7315365933) (lf 15033171975) (lf 7315365933) (lf 7315365933)) (lf 13490495683) (lf 9371950412022486253726)) (node (node (lf 84628054252200188107194376) (lf 3162383) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685041813) (lf 123156577386536) (lf 12685041813) (lf 12685041813)) (lf 120410282221763) (lf 131407277777063)) (node (node (lf 35736342749209) (lf 3408201) (lf 35736342749209) (lf 35736342749209)) (node (lf 1531963) (lf 126458870415456) (lf 1531963) (lf 1531963)) (lf 132506252353743) (lf 13429734148749316948012))) (node (node (node (lf 319495) (lf 9445818463007429755056) (lf 319495) (lf 319495)) (node (lf 89464347826474012186542088) (lf 10201636888) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9371806279240076607646) (lf 15101305051)) (node (node (lf 1220629) (lf 70926621089857) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 11274616849) (lf 4228243495) (lf 4228243495)) (lf 98531217821735768159698950) (lf 123710025113761)) (node (node (lf 102815008792731) (lf 3162395) (lf 102815008792731) (lf 102815008792731)) (node (lf 1396149973103861782) (lf 136351656640566) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 7315628109) (lf 66527500509225)) (node (node (lf 8265006124671624773776) (lf 3473751) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 855787295844155546) (lf 138554572243056) (lf 855787295844155546) (lf 855787295844155546)) (lf 14765555860) (lf 139104396091565))) (node (node (node (lf 237573) (lf 2072701) (lf 237573) (lf 237573)) (node (lf 8560118009301034123400) (lf 15033475168) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691389089) (lf 9298167940976811278492)) (node (node (lf 47832447000599) (lf 141304224686305) (lf 47832447000599) (lf 47832447000599)) (node (lf 62126769446959) (lf 15435874321) (lf 62126769446959) (lf 62126769446959)) (lf 1646665) (lf 15772475619)) (node (node (lf 10805813403) (lf 3506473) (lf 10805813403) (lf 10805813403)) (node (lf 1515577) (lf 14631305280) (lf 1515577) (lf 1515577)) (lf 7449747535) (lf 15638012073)) (node (node (lf 8338730055520019054755) (lf 3457383) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12685107357) (lf 122060287959190) (lf 69826438324303))) (node (node (node (lf 647185) (lf 1720445434923434078) (lf 647185) (lf 647185)) (node (lf 129204361715875) (lf 10200743943) (lf 129204361715875) (lf 129204361715875)) (lf 9445602263833815416992) (lf 140202833862871)) (node (node (lf 7895918115861830975622) (lf 3227907) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855234388183685070992) (lf 109961363914776) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128107132035269) (lf 129757943185572)) (node (node (lf 4228112407) (lf 3391803) (lf 4228112407) (lf 4228112407)) (node (lf 106115288719513) (lf 139651399532616) (lf 106115288719513) (lf 106115288719513)) (lf 16040845519) (lf 131407411962027)) (node (node (lf 30239724216359) (lf 3539313) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956091) (lf 14564384969) (lf 140203773485263)))) (node (node (node (node (lf 1089541) (lf 132507192074449) (lf 1089541) (lf 1089541)) (node (lf 8486322024707362447494) (lf 3473791) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 105015911309487) (lf 122610379350219)) (node (node (lf 1450129) (lf 70927023808609) (lf 1450129) (lf 1450129)) (node (lf 15906218155) (lf 15704342535) (lf 15906218155) (lf 15906218155)) (lf 13758963909) (lf 70925010329633)) (node (node (lf 88520954912905) (lf 3293455) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416491669) (lf 136350717116456) (lf 12416491669) (lf 12416491669)) (lf 129207314800843) (lf 1071984270166769830)) (node (node (lf 53330676293661) (lf 3539273) (lf 53330676293661) (lf 53330676293661)) (node (lf 11584834534455803985946) (lf 138553498501216) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 8265082710607389065360) (lf 139104396091627))) (node (node (node (lf 1368199) (lf 2039929) (lf 1368199) (lf 1368199)) (node (lf 128104447402149) (lf 12214902838) (lf 128104447402149) (lf 128104447402149)) (lf 35738221944865) (lf 14832853197)) (node (node (lf 10537312403) (lf 141304359002353) (lf 10537312403) (lf 10537312403)) (node (lf 11879702695) (lf 12482723857) (lf 11879702695) (lf 11879702695)) (lf 118211393167559) (lf 141302345441489)) (node (node (lf 120409073885339) (lf 3440927) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015777091763) (lf 109963645616186) (lf 105015777091763) (lf 105015777091763)) (lf 15906480331) (lf 15638257833)) (node (node (lf 2617548835) (lf 3277151) (lf 2617548835) (lf 2617548835)) (node (lf 35738222026797) (lf 139654889193596) (lf 35738222026797) (lf 35738222026797)) (lf 52232775720983) (lf 1957999))) (node (node (node (lf 9887797121271134814212) (lf 68726792364093) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831877675) (lf 15704563818) (lf 58827831877675) (lf 58827831877675)) (lf 141300197744801) (lf 53332690001951)) (node (node (lf 84022336846697872777953286) (lf 141303956250817) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62126769446953) (lf 16107044881) (lf 62126769446953) (lf 62126769446953)) (lf 99135164195684672269221896) (lf 15772442787)) (node (node (lf 10805813397) (lf 3309867) (lf 10805813397) (lf 10805813397)) (node (lf 31339772715033) (lf 131954281152576) (lf 31339772715033) (lf 31339772715033)) (lf 7449731143) (lf 136904835670185)) (node (node (lf 11342749859) (lf 3391851) (lf 11342749859) (lf 11342749859)) (lf 12953559213) (lf 1777753) (lf 132507192090855))) (node (node (node (lf 1433745) (lf 1720444884026638398) (lf 1433745) (lf 1433745)) (node (lf 1053937981860438178) (lf 12214255623) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033746499) (lf 122610245099727)) (node (node (lf 1253401) (lf 3449251) (lf 1253401) (lf 1253401)) (node (lf 1532083) (lf 126454038577176) (lf 1532083) (lf 1532083)) (lf 8560262142083443769540) (lf 1892455)) (node (node (lf 10805829787) (lf 3350935) (lf 10805829787) (lf 10805829787)) (node (lf 136901614297241) (lf 128657222615126) (lf 136901614297241) (lf 136901614297241)) (lf 62127843434569) (lf 1071986469458690218)) (node (node (lf 56628540203047) (lf 3424633) (lf 56628540203047) (lf 56628540203047)) (lf 69823350956079) (lf 136904298930391) (lf 8855513644349823500462))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 62129856913457) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127004935774371) (lf 3187075) (lf 127004935774371) (lf 127004935774371)) (lf 69823216672815) (lf 15101272265)) (node (node (lf 1433759) (lf 140754603065566) (lf 1433759) (lf 1433759)) (node (lf 3288703019) (lf 12886007872) (lf 3288703019) (lf 3288703019)) (lf 15235342531) (lf 140202699579599)) (node (node (lf 48929945346057) (lf 3227913) (lf 48929945346057) (lf 48929945346057)) (node (lf 12282388627) (lf 139648178307096) (lf 12282388627) (lf 12282388627)) (lf 8560262142083443753096) (lf 1612349146718330918)) (node (node (lf 12819095707) (lf 3506497) (lf 12819095707) (lf 12819095707)) (node (lf 16711622825) (lf 15034171488) (lf 16711622825) (lf 16711622825)) (lf 62128917192777) (lf 68727060930667))) (node (node (node (lf 1122437) (lf 141303419314353) (lf 1122437) (lf 1122437)) (node (lf 57727649128487) (lf 1089543) (lf 57727649128487) (lf 57727649128487)) (lf 140200551833775) (lf 999920078253801626)) (node (node (lf 10134659219) (lf 70926889590897) (lf 10134659219) (lf 10134659219)) (node (lf 15906218149) (lf 16644104312) (lf 15906218149) (lf 15906218149)) (lf 47833655337027) (lf 106390194929471083827036192)) (node (node (lf 7969822186296669536392) (lf 3211543) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103366039732372) (lf 109963377180726) (lf 103366039732372) (lf 103366039732372)) (lf 5436448843) (lf 62129454243881)) (node (node (lf 106113677910169) (lf 3359055) (lf 106113677910169) (lf 106113677910169)) (node (lf 103916399583387) (lf 138553901154406) (lf 103916399583387) (lf 103916399583387)) (lf 14832836805) (lf 15906726061))) (node (node (node (lf 110512261243017) (lf 141303956054201) (lf 110512261243017) (lf 110512261243017)) (node (lf 128105521160357) (lf 13422362629) (lf 128105521160357) (lf 128105521160357)) (lf 96718788228421268288176160) (lf 15101305037)) (node (node (lf 1253525) (lf 141304358969537) (lf 1253525) (lf 1253525)) (node (lf 16040452267) (lf 13422960712) (lf 16040452267) (lf 16040452267)) (lf 127008023044291) (lf 9445746397716005126304)) (node (node (lf 837756402579759250) (lf 3309861) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015642742935) (lf 128655343566906) (lf 105015642742935) (lf 105015642742935)) (lf 15906480325) (lf 136904835915945)) (node (node (lf 11476967587) (lf 3473761) (lf 11476967587) (lf 11476967587)) (lf 68723839311901) (lf 12617996333166656798742) (lf 62129856897103))) (node (node (node (lf 1417349) (lf 140754468831452) (lf 1417349) (lf 1417349)) (node (lf 96218878664867) (lf 16912449541) (lf 96218878664867) (lf 96218878664867)) (lf 141300197728417) (lf 12913153249393488019486)) (node (node (lf 118208171548823) (lf 9482770506747171569856) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030849705) (lf 16912621692) (lf 132503030849705) (lf 132503030849705)) (lf 114912455614661) (lf 15906660517)) (node (node (lf 14832607389) (lf 3359031) (lf 14832607389) (lf 14832607389)) (node (lf 66524816023577) (lf 14631370824) (lf 66524816023577) (lf 66524816023577)) (lf 14966989007) (lf 61030076604459)) (node (node (lf 11611218085) (lf 3285391) (lf 11611218085) (lf 11611218085)) (lf 16980091053) (lf 48934106505241) (lf 132507192058063)))) (node (node (node (node (lf 1204359) (lf 111225344864161882050265136) (lf 1204359) (lf 1204359)) (node (lf 100617059360931) (lf 3416479) (lf 100617059360931) (lf 100617059360931)) (lf 106115691405471) (lf 14564270233)) (node (node (lf 1187857) (lf 140203706269886) (lf 1187857) (lf 1187857)) (node (lf 7315267629) (lf 14362402902) (lf 7315267629) (lf 7315267629)) (lf 1459208065340948484) (lf 9371954918371161194654)) (node (node (lf 84628054252200188107210772) (lf 3260685) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416606373) (lf 109962437656616) (lf 12416606373) (lf 12416606373)) (lf 113813212455107) (lf 131407277777123)) (node (node (lf 14966841503) (lf 3342661) (lf 14966841503) (lf 14966841503)) (node (lf 136902151184537) (lf 16644784248) (lf 136902151184537) (lf 136902151184537)) (lf 132505178595533) (lf 68726792478765))) (node (node (node (lf 1105927) (lf 8892402629997261095088) (lf 1105927) (lf 1105927)) (node (lf 89462576903014139050622984) (lf 1089553) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9371810785588751548574) (lf 68725987057741)) (node (node (lf 12013723795) (lf 70926889525313) (lf 12013723795) (lf 12013723795)) (node (lf 3288719399) (lf 17046757502) (lf 3288719399) (lf 3288719399)) (lf 56630687899719) (lf 123710025179345)) (node (node (lf 32437673631771) (lf 3473689) (lf 32437673631771) (lf 32437673631771)) (node (lf 31339772698647) (lf 126456051843126) (lf 31339772698647) (lf 31339772698647)) (lf 6241787981) (lf 66528037642313)) (node (node (lf 123708011454617) (lf 3359063) (lf 123708011454617) (lf 123708011454617)) (node (lf 102816351084699) (lf 138554169589866) (lf 102816351084699) (lf 102816351084699)) (lf 14765719748) (lf 16175177933))) (node (node (node (lf 237585) (lf 140754200232120) (lf 237585) (lf 237585)) (node (lf 8560118009301034123428) (lf 1785861) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691421857) (lf 139103322218653)) (node (node (lf 47830433718291) (lf 141304224751857) (lf 47830433718291) (lf 47830433718291)) (node (lf 8781505959783715651750) (lf 1786001) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8486466154191170060422) (lf 1925347)) (node (node (lf 6241361947) (lf 3408169) (lf 6241361947) (lf 6241361947)) (node (lf 828762948696850582) (lf 139650460008506) (lf 828762948696850582) (lf 828762948696850582)) (lf 5436465227) (lf 16175145129)) (node (node (lf 12013854883) (lf 3359079) (lf 12013854883) (lf 12013854883)) (lf 106115557187741) (lf 119311441649815) (lf 69826438324327))) (node (node (node (lf 918828892453732484) (lf 1153060608667254972) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204227498147) (lf 1187847) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595545760) (lf 140202833862875)) (node (node (lf 118209782145171) (lf 3187075) (lf 118209782145171) (lf 118209782145171)) (node (lf 132504104607917) (lf 100065759117336) (lf 132504104607917) (lf 132504104607917)) (lf 128107132035271) (lf 15637979301)) (node (node (lf 4228128799) (lf 3506487) (lf 4228128799) (lf 4228128799)) (node (lf 12416639129) (lf 131954818023496) (lf 12416639129) (lf 12416639129)) (lf 16040714443) (lf 131407546245323)) (node (node (lf 25841275035683) (lf 3457393) (lf 25841275035683) (lf 25841275035683)) (lf 35738356244535) (lf 66526963769369) (lf 140203773485287)))) (node (node (node (node (lf 1597587) (lf 141303419363565) (lf 1597587) (lf 1597587)) (node (lf 6715398561535624495238) (lf 3383707) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200686117047) (lf 136904298930329)) (node (node (lf 663569) (lf 70927023841377) (lf 663569) (lf 663569)) (node (lf 11879686315) (lf 15033491552) (lf 11879686315) (lf 11879686315)) (lf 13758931139) (lf 1843297)) (node (node (lf 88520954929301) (lf 3211535) (lf 88520954929301) (lf 88520954929301)) (node (lf 12013838485) (lf 126455112319016) (lf 12013838485) (lf 12013838485)) (lf 129207314784459) (lf 1071984270166999238)) (node (node (lf 53328528793625) (lf 3424585) (lf 53328528793625) (lf 53328528793625)) (node (lf 34638576050203) (lf 128657893703776) (lf 34638576050203) (lf 34638576050203)) (lf 132505178579145) (lf 13429788191944845393964))) (node (node (node (lf 581639) (lf 1859763) (lf 581639) (lf 581639)) (node (lf 89464347826477860678582280) (lf 11274616837) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 1581121) (lf 123709890977997)) (node (node (lf 1243008891726479364) (lf 70926620958785) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 7449468967) (lf 11275477032) (lf 7449468967) (lf 7449468967)) (lf 113812943986883) (lf 141302345474265)) (node (node (lf 120407194837147) (lf 3195163) (lf 120407194837147) (lf 120407194837147)) (node (lf 1396146674501730326) (lf 138550679928886) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 14027432139) (lf 16175145191)) (node (node (lf 8265006124671624741008) (lf 3490135) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 846779546229620890) (lf 139654083887216) (lf 846779546229620890) (lf 846779546229620890)) (lf 120960776175764) (lf 16980484301))) (node (node (node (lf 368645) (lf 8389501021) (lf 368645) (lf 368645)) (node (lf 8560118009301034107016) (lf 15435874309) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197744825) (lf 1826911)) (node (node (lf 47830836371475) (lf 141304224686273) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737416605737) (lf 15436226662) (lf 35737416605737) (lf 35737416605737)) (lf 48933703852103) (lf 15504007363)) (node (node (lf 10537361557) (lf 3522857) (lf 10537361557) (lf 10537361557)) (node (lf 35737953558569) (lf 123158187999296) (lf 35737953558569) (lf 35737953558569)) (lf 5302214727) (lf 136905372803273)) (node (node (lf 1351717) (lf 3506535) (lf 1351717) (lf 1351717)) (lf 16980091067) (lf 118761685827734) (lf 69826438324271))) (node (node (node (lf 647215) (lf 1720445434923434046) (lf 647215) (lf 647215)) (node (lf 129205167055019) (lf 10201653272) (lf 129205167055019) (lf 129205167055019)) (lf 1597507) (lf 123710025162911)) (node (node (lf 7896026202252887867526) (lf 3252619) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8855301943827497320592) (lf 117657945423896) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 128107668906181) (lf 127558517031076)) (node (node (lf 6375596055) (lf 3440955) (lf 6375596055) (lf 6375596055)) (node (lf 136902151184567) (lf 14631485526) (lf 136902151184567) (lf 136902151184567)) (lf 8781650092566125297862) (lf 131407411765419)) (node (node (lf 56628003282983) (lf 3252619) (lf 56628003282983) (lf 56628003282983)) (lf 35738356211759) (lf 16711885015) (lf 140203773485231)))) (node (node (node (node (lf 73733) (lf 132507191877809) (lf 73733) (lf 73733)) (node (lf 8486322024707295297670) (lf 3506559) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 105015911309471) (lf 122610379350171)) (node (node (lf 1712273) (lf 70927023808577) (lf 1712273) (lf 1712273)) (node (lf 11879686309) (lf 15704580202) (lf 11879686309) (lf 11879686309)) (lf 13758963909) (lf 106390194929471084095537232)) (node (node (lf 101715631349909) (lf 3326223) (lf 101715631349909) (lf 101715631349909)) (node (lf 12684927125) (lf 138549740404776) (lf 12684927125) (lf 12684927125)) (lf 129207314768067) (lf 1071983720075411622)) (node (node (lf 53330676293657) (lf 3162443) (lf 53330676293657) (lf 53330676293657)) (node (lf 1414164371814563866) (lf 139653010145376) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 8855378520966094717072) (lf 132507057873101))) (node (node (node (lf 1630343) (lf 8658034777) (lf 1630343) (lf 1630343)) (node (lf 128104984289447) (lf 12482723845) (lf 128104984289447) (lf 128104984289447)) (lf 70922862469153) (lf 16980353243)) (node (node (lf 10537312403) (lf 141304359002337) (lf 10537312403) (lf 10537312403)) (node (lf 12819243183) (lf 12483436602) (lf 12819243183) (lf 12819243183)) (lf 127007486189767) (lf 123709622460577)) (node (node (lf 102815008776339) (lf 3178785) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015777091735) (lf 117660227125306) (lf 105015777091735) (lf 105015777091735)) (lf 14027432133) (lf 136905372803303)) (node (node (lf 2885984291) (lf 3318163) (lf 2885984291) (lf 2885984291)) (lf 35738222026781) (lf 52232641372183) (lf 62129856929895))) (node (node (node (lf 1286289) (lf 14020102025498287898684) (lf 1286289) (lf 1286289)) (node (lf 58827831894059) (lf 16107044869) (lf 58827831894059) (lf 58827831894059)) (lf 106115557171377) (lf 69825498701903)) (node (node (lf 84023517546408279781031942) (lf 141303956119745) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 91882494582086001678942224) (lf 16107315312) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 99135754491495030974873608) (lf 15906709731)) (node (node (lf 12684894365) (lf 3326251) (lf 12684894365) (lf 12684894365)) (node (lf 66524279136297) (lf 136352327729216) (lf 66524279136297) (lf 66524279136297)) (lf 7449862223) (lf 9150666052579047833768)) (node (node (lf 11342749859) (lf 3441003) (lf 11342749859) (lf 11342749859)) (lf 12953559197) (lf 53332287348809) (lf 140203907735787))) (node (node (node (lf 1695889) (lf 141304358887647) (lf 1695889) (lf 1695889)) (node (lf 1053944579064430763) (lf 12214919222) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13356277955) (lf 140202699612375)) (node (node (lf 18143619768329) (lf 3482023) (lf 18143619768329) (lf 18143619768329)) (node (lf 1466531) (lf 128653061865496) (lf 1466531) (lf 1466531)) (lf 7969930299079227113608) (lf 61029942616135)) (node (node (lf 10805829783) (lf 3375425) (lf 10805829783) (lf 10805829783)) (node (lf 12953526441) (lf 131955757547606) (lf 12953526441) (lf 12953526441)) (lf 62128917192783) (lf 1071986469458493610)) (node (node (lf 88859811084653856798556166) (lf 3449251) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823350956063) (lf 123709622509721) (lf 9372026984762365821102))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19661bb884c8a1b07b421f8a630e42040c0c980cb145a289402c8a2b004a007c511833103f207d46368a56896b0e0c426443f8e5631ac52b400583da032c25a80d51476001464142b3860610fc1a94057945a28941bb8351082a104c0464005896a035451d81ed020604040658023003e001411c895311fe2804420883b05f6299c64080571485001625a80d51476040c080819302e604b40658a2d144a015451580030002288c15782b3147e04c41818935126e23bc4798c51122e249c4a4884100f208044fc854d120a273c00287d1033e293c52d8a53087e0ee413b808d0ce2064221fca2d144a107c20e808c856712d406a82b3020604042868439087a10fc42089f9120a25cc1cc450d947607b40658a4305f6015e1b5834e800b0abc0b9805900ae015451580050002269c4e78133126a24dc49d88ef11e623e449f8961124e25244d181a505c21f443e3850d0cb132364608866896b05cc02a8001144612d46244c8b91a632261bb884e98ef31945234c678942141a47bcc8512a912d652582b3020604040b980cb066207e40fa8a5718ce12d45318c4d148e292c52b80551456000451188f718e301e463b891691ef0b440c98c4f132624144b98a1519120e6451f8c5d148623dc1e58c7099130b440c983bb087a290c47b8c71870611d24c8c739109523de44888c711ba29ac52f87cb10ed12d606581730202040c0fa81f918ce295c5258c65148e31c45158025003e00145118079122a246447788f718a2264442084b51406321e2708c859202266a638c1f5020604040b980550002313c4cc88ff1402210462887c391de24d409943978f4621a2159c1ed01960acc3e1839703f228ec638872b1907312c5314c7b8c1a212a638ca3b02e6040c08080cb00aa28ac011801f144608e44a68953120a23fc4d789cf14020bec6258a63108220ec5338c7118f601e448a88ef127e320452181a506d622741a4841714d53206448819f116a294c52f8c7f8c9231f63d6886698f712cc2e0855f0e0931c60b980550002288c624c0df18ee249a1cbc7c302e60acc624839700aa000c0008a2318e231e6100894918ef23cc49b813298eb290c0cf8a5298e726cc4ff8a1a98e3295c0f681030202064c0658a2d144a01645158025003e288c06a8a4b18ce1c846358a6318db3134523873314be1b3438c871b0f7a1f943f484a514d61a743f3808d142a24144c984dd18da01e448a88ef1356162c0cf8a4318df0e0c46e884c8d3b21dc43e88910d3a212c2fe8a5298db15e42bd8a530bfa236c33b86c898d71c8439a8a470d9a31a6260871a98cf292c52b8a2b004a008c00f8005144608e44aa8901133631945238c4f09c201e425a891913ee2642632c4c118bd1f0e0b982b31892015400087c30265318e52384af09c131861b5895a98bf17d42eb4c4f804a007c627495b87c211d23e1c227056607b408181010196015c5158003144624d449b893b11de23cc47c8917124e25244ad807904ca1f0c51d87d1139e24144fc8c4b14c631444204c4b85f60dc41a747c392c224fc11381ed020604040658025003e03540fc8a4b14ae312c52387c314c631444208a0111fe266462747c38f8631760cf82dd14a6297c2fe8c5b8e7e316646d884a8f870b440c9805700aa28ac012801f1486069417083830afe13944c98997120a23f450a89ed0f862244456847507c2299a625c961127e13046268a6318a221044fc89fd120a23f450a89ed0f860b746258a5f0f7a315e3a0871c8f87015c02a8a2b14860694170857f0f86202c5f187850f0e29ac5338c559182314e1f0886898a3258449f805700aa28ac21f81a511660b82627c4e10aa21392626c4c10c02175a625c19f087e294c5f185fb14d619d42ec47d18006000451180df040212cc3e887049893015c02a8003000204c4131893b13ce256a623ca17139d311625185ab064e0f7c621c3dd00dd309e29d8c26988317dc2ea42ad855a098a4cfc99f140e263261fc6f70dea151c3d8806e986b15cc61a4c3d8ff615cc0464c3b84f21e0a61cc2070e8e1c6a61bc2cd0fce02324edca1713b530d6166808c9867230c4434c318a7a0a740374c238da2308a617c7bf172930b61188c2b939e30a650b894c984f14f44334c25874a1892611c6d30035308621284230119307e3698838983b1fac45e888698370ccc3838c1992da305e4f889d497bb2f740034c15884a1a244474c13828a1892608c0d50669303e0fc8332981b1b5441c4c0b8c8601ba604c3db17d9301e184830b003530163be8783055214f40374c038fee1fd40464c01922e242e02e88f312152ffe3df870697fb1b6c28f878097f71b6c36e801a97f327e45fbca1712cd2fce03c858917e624525fac8bb11112fce50389aa97e324142578bef939e1c125f6c7ab0f5201ba5f5c51d17d31a0c3114be785fa0f2c1d94be5906e2f525f1c40110ed2f8626085d297bf12dc28c848a97bb01e44788a09122d2f6e48b807897b3120c240877a97af081c38d4bd5841a1c6a5e9c8370da21b4c00d80c1064e21942d84bd1818216ca5e7c49b0b652f3606385b28cb312cc32c857f0ac12f2e0f486f697932c945e3c36516112f1606480c700de2acc55d835915852f0e2ee85af09422f065e08b790bd62d925e0c5e10bca2da25dfc0290152055c0a3807b00dd) (q (ReplayFast.packedGroup 6 0xacc4204cf785f60dc41a64cf391fe254a675ca2d003a20ec5338649117e0016435886707ce0fa40024cc58cfa1474315469d949604b4065869d07da33ac5318cc5148633cc4638cf4892f125c2d74cf58706337a675c69d07da04b4065883b14ce33ac52183e119e233ce5358be7147e10046638a3a99e328b400e88c119df21ac43486510ca633b63dc806e99d7292c065819f19b2294c4a48a6a99d31d1c1c6884c99cb224446e88750f96297a662ca4b0196067c5298cd9198a29aa66cc17300aa000451183f507f604c406f89371412249a669c7e5111131d632888669807293c5168a250cfe189431585db0322223c242853b0ad6300c29148ef941e283234eca4b000604040b980cb00aa000451188ef14c631d452b869d066628ec06f892711e624dc0988cd3148628b45128c4b198e085420a808d0992176c2ba8cd78d9a1ce438b4cd3872a064c5168437033e294c66b8cd88d3b339451b8967120a2534669869d14d5334e6728cd3146d339e46f884a99cb1d1c64b8a53033e290c656c38d19c531d64778a631496000c081810102e601540008a23189201de011801f0666259c482894d00ee28dc63a823480ef01dc6728a43071a1d4c6564ce58ea63292671c5f710a133662fe82fb18960dc41a6821519b133861bb8a2505f6312c66382c904320714190845119bf17dc4274cdd8046007c1b88851109e1c8466d8235185330a450a4cdb9122236c43b87c514bd336621886770ba9335e2fe88c50cea1b242ec86c50aca13042a0884b0e7e167a66ac5f718bb1ce4428469d8046007c4b3896b120a23f44a68a1b045e08d462e872114861a741c18807109a237452f4cd38046007c117823518ba1c845218cd1918e12d263ac7210e4e1cb452f8a470c02212c46d88dd18e9333e39087270e5a297c52388c3199b18044254ccb88222f9a662c5fd198923be5258003020604040b980cb00aa000451188ef189124d60cf889f126a294a664c6570ba9331e17d836b0699331633a85d4998728b4512801d1076299c17d836d195e07a41028321064a0f9c1f480c100de006c25187b70da21be265fc23519822532477c8ef146e32fc660c90512ce0cca159c2b312a532fe011801f129a08d465ec72b0e6a32ee63b8a56996f227c5354cb583d20c82477ca2d003a0ccc4b3896b120a23f44fc8a1b11de1c8465a8a57196e290c41d8a670d9a07a41bf83e10dea0ca43db87b9019201ba65cc6870d12023265bc19f14a62524535889f126b21e432b8934996b23bc39087230e52297c523883b14ce328e25081e90f5a1bea627c7bd0e31252633a89358be61752477c193145a007442088911076299c0f48c8114860f841bf847506520bac0648869000b1edc03740038196001400180d5147628dc0f68cae83ff18d4312400382e601540008a231892313c5258005146e040c0b9812d01960cac198800314c61c840f6807703fe295a2e5c5fd18b107fe07e8a25145a0074626804b03263294521838d0b9501de3908ca514860e34426885111ba180452f8725148d000e3908a3703da03f46518003196901663d688348007295c0c9819f0d9a294c21b8a570e4207b40968a2d144a016402a8a2b004a007c001800114461c6c38c84a5098213243de8a470e5e297c3f487e5011a29ac33b889f032221dc2168a15072a24140988993126a24dc26e88ef11e626ac4a4858b00ee07fa651c72103da03f43948a47194632d66358a4299670f8c0374c4f82e601540008a23189e3122657c2fb06da0d3a627ca4b000a28dc0f68103020205cc09680cb0662313c5318753195d32c6469884e995f064c07e8a2d144a00746528a43071a32b452b8c4d0096172e12a82e5145a28943668851109a1c6c22d84c90b9606440464cad804a007c428884d0bfa180446388dd14a6291c5358a5f0b0e1f14272869d1957323c4c94ca5833e294c64bc5fd192b0e1c4284c4f946e292c07e8c4f033e294c64a81ed192e3294512883b14ce17cc32485d50bae19cc654c4cd194f126c2d74ca59496328e0cf8ca1993a294a64fc2c7011932762fd8c9b9076299c64cc4a10c9216ba64bcc65148e1b34012801f0e361c6425284e1133223fc5008841113e22d453587e514bd3256012801f0e7a295c3aa874f148e297c45a8c93108229ac500867511fe266427084a50bb5324e44d87c5108221dc648c9f9191f285c50a4c4f948628dc0f68c4f18d5320e512801d03d20c8441b830105fe1bdc24a801a98d728b4512801d107631e4533804b03d20dfc6354c7983d20dfc1294c4f946e015451580011446313c39e8a5703fa31c2627c73d14ae1d5452384ad189e1d3c4c98a5f120a1f1c5f74c6d8e0a311c4fc4c6b89420f8437b88370641314633f85da97a7289400e883b14ce07a42fa84a117a61bda3e8ca01108114364cc82b393e22802002c1ed020205cc06580050a1a035451d8c831476089c39081ed032628b451287310e561cd452f8a57148e1b3438d8719097612fc3de87e50fd20acc0468a6b147e1f444d182b518a20d4c20a8a43033e227c52988770b362854482897f08860f0453388d50c92181c3654c51944a00744d3c307060a006a4d1ca2b0006288c03c82011232252e4fb894a8fa31cac02a80030002288c03b8c788a1b00140b980550002288c525850d1891) (ReplayFast.packedGroup 6 0x33044954d4f819604246a78a6b118e34c45314d4f8bba22445e94cd994c617bc52988d906912f4e6a785d489cf17b42f88a5311be298a159ca4b0006032c1598bd309ce33646a98a6a9aaf311c4e144e79476292c6ab835909ce29ac6aecd3114c61774011801f1292212c52987210bda291c3ab875d14be28dc45c8d0b846a0b744a98d0b0891139e21b8d5d09ce298a6aec5dd06b232a26adc757109532a65128c411096195c2eb85711a8a21e444c88a3114a299c52f8a530eae1cfc3248ca89aaf28ec6ab8a4a98ef17b463b4d599122336c43c8a570cae13042ec4d579aa629ac1ac8891193635445314d558f9e1c326a9cc9b14c6348e6918c409aa331046a7c65710f2351650d88fd12d60cca6a1c49d0b5d34be4b38a1712fd2f4e52582b30bba28ec1ac800301960cc46978bd31a86298c6a28a671a5229ac44c8d279882213c42586571a2e349a694c5dd1a5135366a0884a9a9317b45234d458bba35145358d299096350452385ed1a5135066268d409a8710dc273c4e7069134fe47e89fc97a7177452588911a7229ac69f8a4b1a8634e40968bd314ce224451d8359086e11141dd83c1147e0bf46a44d4b85ba34da6a4ca4b14c631040c78433058a0eda6a1c12d17a60d2269cc5dd110617525e9c89114760d6421b8a25003a2f4c5358d3914c6234452985ed148e317c62084b90cae063c43c842f0866285460382c5120a0edc4bf83bb088934e62ee85ef0be2294c64c8a469a5f17741ac8d391a8629ac6a28d2f14cd351e4fe89ff130534be44c8d2e9a8b17741ac843709ce298c425884f1a4e241450a8d3b14be228c43c8657188134ee39f87591a76295a693c94d1a4d139e2ee80fd145a17bc2f88a53148e19242d785b118be175427386770d9605740d84d439a62298c2ee8a2d144a2224445884b0aea19d43448a53011a17b43fd8a471a83295c3ae8d3b83f228da69cc5dd06b2224469d8a6b1936298c69c8a671a5f34bc69fc97f1993241450a8cc910f134e62ee88d11a71326e2ee85ef0be2294c64d8a469a7b12842d74d3b8bba34c453188c51a73294c2f68a47189a295c0fc8d37946e34d63ae8c949a6317bc694c94914a52f4e45f88bb14a617bc53142b394760d6400180fd0042007c08a892b120a259c15983ed17a60cca610c18f08652f4e1f6892d11fa260c4958905142a05cc5e98a671842224445588b114c6294c2fe8d2898430fb45168a2500aa28ac0008a23088a11241e082af147e04c449b88f3122e01e42a68c2114d632e643c855f10ed2f4e4988901140624b447e89831256241450a8bd3197229ac4038d30997324b447e8983197234c653185f71a5132e621d8c03916e33ac529443b945a007422283bb19dd0ace4988901140624b447e89831256241450a896702e604b421d82b314ce300c698892d11fa260c5168a251a5a34d422283ef147e0bf4444888b07720b1c65c4d35916234d2601cd31112210dc09680cb145a34b422283ef147e0bf41d983d51076298c46281b918050ace1598d251a6329ac34ec3fb06650ace44881a514d60fec43b844905621a720d2c891117622f45318a5f10820acc0d2443b82e60cc421d8a671a62224444c88b114d634d65298d338cea222a698c92d11fa260c697c12d088a34b61dd83c1147e34ae17e83b2887724c44808a03125a23f44c1892b120a285402a8a2b0002288c5e98d2514d6201c5318d290bfa294c452844910f221dc157843a9a5324bc47f8953109e212c693cd27070e28da693c7210046007c0fc823914ae0b7439f8a5e900f227c224887710820b443de8721100e297c3d6882c9a4b222c691c67f149d2f4e4488449055e1a7411d8a6a8d3b224402a8a2b0002288c43c88770877157c638423b912222ec45e8a6314be210416e81a58e421cbc51b8bd3148d000e0b980cb0202040c001869d01aa10ec5218a3b032628b45128023003e0694529823b07da105c209841514d6023432d8d1f14c60ddc11e8a67112e21e450a8a1b120a23f44a689b31a42213439087531a1934861bb841714d6196c5168a2508261054046801d08a2170425282fb18960c8c19081e303d207ac06080c9043201bc00d86d71a3908f61bb88d3109a28b41f082fb18960c8423a823d053e1d2c17a4d1f8cb628b4512801d113a21e450d88fd136620ec2e08a67094a0f8417d836b06460c8406080c903d6078c00d806f0da2347624d8d018a1e122a11dca3b1a02290c51d823b069320ec533423b945a0f8417d836b1a2a11ac190834911ae0af414f823b05e9069602a8a2b00021a5c0d287c3127d346e64888789a331f2c43a4d17920a285443c4d1587c20dac2374cfd85e211ca640ca3f084229aa21dc19f14a61a7406a8a3b0006040c08080cb19020fb421d8cfd1a0133ee1eb83b29903067c529869d01aa28ec00181030202032c6408a6319ba33ea689c371109d33ee1b88609109d33764628a6b0c12312c1b888511a121ce451b8cdd14ad32060cf8a531076299c6408cfa9a230c7c37c4d0f998628da686c235146d342e47f89849a131c844628a6b041a1d7452b8a4719b612bc50e8d07982e1c22682c4e1146e12bc1068a569a07305c3834d0199ee298a67fc7b710cd33f641d8a6719f719246618a370566297c46a8c7c99f3128c03742b38046007c16e8731045e))) (q (q (ReplayFast.packedGroup 6 0x28ec2de800114c6201c641834986d20d9c51b8a4305f60d541a44cab87c20c82641c01f0042045449788ff12a60fb417d8cc3146e30dc0f68352986f008c00f82350e421cac39a873114ae291c52f883b0d9a299c3d6891789421bca403c8071486320c48b4a2b8f5e20d248bc8071486245c010801f022a24bc47f8953145628dc1b582fb145a2894011801f198e0d3c2098417082a07b4535808d046a08bc68f87210e561cc41688a5314ae297c2ca8c37106528ae1b98a2a990f1ecc6a94917922e320e1aa8369145628da638c417198d28ae17d8349996a0f841a449179122008400f81151256241450a8917107629ac533887911b23522403c021003e0d9c08a892b125a24bc498890511fa23fc4808a15130627144a98a031456201c5358c031a1e31263908a2d144a008c00f872b0e6a1cc452b8a4714be1f9436687190e2e07b410a84bf045e02341688429106622342bc859b0cae294c45b86a69807300c4204a2b9122210441d8d0d14ce29ac45e8a5f19861cc451b40018262035451d80cb19b204c406a8a3b000616f40b980cb19ca312453580011446290c20b8cf694470d54012801f06c628dc625820d109a295c390875d148e111e6ba84af00ab321c4eb400199ca0d545168a251122231c45d88c31486299c52f8363146e0bec6258cf703da083410484290842295c0468a3f0a9a0f040008905139e35d464a80550c1a35ca02ac725148e07a4641832502c60fac15082a904ae13e437d400180aa28ac0008a2312fe111c16a8c709893032c0b980030262035451d85bd19ca0d5466d8cab148635bc48289cf142a31226bcc84d19d21c843ae875914ae291c52f8d69895e1f143824c4982e6032c17d8c4b19ee344c209884d0e4235d46b48a3703da2894011801f0dfa318c10c899b038a2404190895507c208cc5338c49112e35de3048a529aeb1c840f6820d0eba295c6b9ca471ae312bc3844d6f86aa35ae4c98d13109a1c846318d698e72295a631c025003e18346314cab86aa009400f8363146e312c106884d14ae1c843ae8759148e297c25788a30f8a1384655887699b733941aa889119b6290c46f88dd14a6297c32d8879142a24144e186a70b0e291c6a6c60d1a131d444284cdb912233941b18a371896083452b8d0910f2336c6a4c65b14a534261068a5703da0bec21b889106aa285450d890511fa25fc4e189d31a92111c6848a6711a2233c5298a5f0cb61f1435388090e0d34261068a5703da35346848d678c1232526a6c855143623f44d9887114a623a432d8759192a18345238d4b895e17026a4c3bb19693396010801f022a24ac496892f120a23f447f8a151306254c4cc8ce51a0934b610687189a0b0094011801f18960dc40f6884d0e42158411a8d05148d3436624844899cb22446728a4311be231c5298a6b19e3196c43c4ce5912204b42228449189229ac45d8a671a5a0f042108a3e989301545158001144621e443b8663056231c22dec0d51476032c2ee85e90bc6179c2de810914c6294c5238d13189233661f68cf69893224446f88db118a290c52f8a6b10f22854482897f1a961122098c17300aa0004511813106563122650c68718f31fe44434c6b89ba291a403c807069126a62608716926f21d441fcc8f138510fe164808c865b23f44e242b3894a1c12098ca4b000605cc09680cb14760acc521843f065a0cc4098883f14c624dc48b8a6a926f0fb42008be7147d245e41d8c6a91e7227432f86a70aab155443a483f948600940118021003e20fc08a892f11fe254c4cc84b50e42158411a8a47146e13941c68759109e297c2fe858714a520fe6a48a428ac3008c00f87210eba3432098c3ed025a04c4531883b14ce23045f38a6b080228fa098c891025a01545158021003e000451188df118e23745298a6b14be101c2008131126e23cc48b80790cbe1f2c2bf8ce5142a287448288ff1256270c4d481150d4a139c3168a47149e317c25286290a12158221fc00302e603f40658021003e336441f81ed065e35a408a892b125e24c448288ff120228544cc8a0318f229ac6508a6319d610fc52988a918d7299c1f08cf0887f28b4512801d108210fc3908c6b00913286012801f1a9a291c25a87211942138452984a50cea17f42ec4ca1804a007c3908d3b09ca161c52f4c7999ea298c6b38a5303da28b4512801d1942012c21f88931136299c52f87ad0c920f84437443f90821c8421f8c79146d359e44e8d66994335ac44e8ca09adb19ac2ea4d6b9ace32826a6c6011a9935a66a48c9b9936298a6a4c5dd1a630e0c4274cbf8bba25242eb8a530982352241fccd9000620fc660835506ba0d8451b8a6317a71d4c426483f99b2032c2ee8109197e298c41f8d3114d520fe2ee8cbf14c620fc5e94d538f6a01ba65fc023003e213c425838d0e4232fc51b4d4f97ee253266cc00302e6032c010801f1122353c1978cd9022a24ac4828a151aa6294c6b48d6780aa28ac0008a2310f221dc32f82b718e1354e46c88df1acd33662738a470bba33646a0cc5f0982295c0fc8a371a820e344284d4f8006032c6a78d531ad329ac46088c71acf299c6b2c83b14c5358e08a8d619406357e4e589309aa72244660835d06c228dc5318025003e17dc6208c950bae195c390875d094a21e45238c87143d3306010801f022a) (ReplayFast.packedGroup 6 0x7c41d8a67047629ac6758a53116e067c08a892d11fa260c21d83ed07de22244458a3f0aea1a2417e83d7193e0ec211dc025003e0fec2238193033e24d45298a15193a17cc3248905148e175c36589930475111e44f83610042007c08a8447126621044818a04847712942bc84dc834b015c5318a4b0212032c44881a514861c0453388c111b2235c5358a5314be0d8411d88410e461cbc65d423b8042007c4fc8a011406241447f8901142a26644988115047621e443a84010f8a1f0451f8a5714b60bf460648f985fa0f2c190470180ae3592333c37f05e211aa11dc025003e195c34d85d50bb617d42528c6a834b224402b8a6306c2292c08480cb1aca299c0d2819f14a633ac46a8c9d14d6297c52383fb0e5e21044fc8905142a24d20d2c89100ae298c1b081090042007c08a892d126223f44808983140621042238a6b034a08ec2b0c3310891111e390801f004204544958905142a0fec660887703da1c043de8a570d9a1c6211ec07911f6247a080c91b11f226f433340578196015c06a8a3b0ac20d540848101088e288c5218d6f120a213c07e8a151aee33dc20b8a6b082a104c1f682fb145a1a5c678889714ce0f8411e832302ba06ca4cdc5870d4d111e223889119ee312c1f6899b1486237c46388dd14a629ac52f865b19e2285448289c30d4e161c3068a4693370b2417d884306aa03f421b8363146e28b4512801d0c1a07a402583250642095c2d580c905421bec03787af05ed111e1aa88510e4222445128025003e33dc62582fb07da0b242238a3706c6290c46f88c711ba11445298a6b14be0c8467881c5142a08644828745132632fa223c721004a007c69a8747148e111c52b45bf939e285c4c9456180ae035451d80cb0212320c2b08ccf14860ddc4268721003e008466481150326008c6638c4b1ad60fb420b841303da2414535823d139e35e45338a37046a2554480899b18c6295c39f874514be291c44a85be999f333c0cf8d76999f008400f8115199324bc47f8953133234122dfc025003e25344aa8905120228544cd88790b7e1382641ca3b1906294c67b8c4b07da07b466e4c83912228ec641819f1486231c5358cc707da33c450d88fd13663482641c8910042007c08a892b120a28546418a43118e29ac66c8cf09907007c0108115125a23f44c1892b120a285467b889107da11146788a6b1176108453383c1147d01de0a2862a80af292c08480cb00ae040403b88078bee0d5442740778bee224403b8a4311be23745298a5f00ee290c1aa8025003e31042eb865710a212943908807148e161c27086a7180f0cb44cb48078e8a1d7451b835d19c228ea03bca2d144a0d641b18a3b146e33dc62582090bae17542b8818f0119015e52585f700ae01dc6988a4280ef015c525810900ee0fb44038d2514d5201e0848a4b00ae01dc1fd85619a2628ea03bc84f10960dc41c38739147628dc52b81f900ee3302119c47f0999015e52585f70466292c08480cb100e290c46e8a5f118e29ac46f8a53112228b45128025003e31042eb8657094a15c42b08a470b0e13744c98997120a23f450a89c50d3e18b42d78a4f08fe1a04266808d180e28ec10a8056980f2244512801d080221d451f87c1180e303452d45619882175c2b884a50cae13042b08a56900f292c0658c8304660fb406583fb19ee28ea2dec7d910e908ce4488a4b0212032c2de8a4311be231c46e8a5314d6297c2fb8233148e161c012801f1882175c32b84a509ba345c4c942339882317c32b857110f2285450d890511fa25344b58807046628ea2deca4b0bee224408480250042007c2de8a6b118a230c5298a5f033e0454496892f11fa23fc4c1899908920b7451b8c951a6a1c8465fca470b0e1392652c37110a116f64488a4b0212032c010801f1882175c32b84a50b7a291c65f8115033e294c46d8a5f004a007c43c8a15120a264c27087210e66329451b4cbf9a2e24aa2dec6571122008400f8879142a24144958115033e294c3568d3c8213040c2de8108996b05141dc4ca98f5e01ba64dc3e110d5255e2738a048213042464d44e7846a04c648189568213292c08485dd019604c452184e71a6131de3e2870c89cf177444888df118e23742738a5314d6297c5238c7718be12f46208a57094a195c2b0c7c510ea285450d890511fa25344e988071476350438585610e4e21441c68a36900f0ddc02b885103da1582119cd41066504c61198a3b0262201a4a8c9ff12a1201e2ee8d12826308cc51d8a4b0212032c66c813114d634e467b413198960dc42ee88510e4207b44488023003e04c451b823519922532119ca4b0bba032c5168a25100e32a41f6833107f629ac65f888b1112295c33a86890d0e294c04685ed0fda291c52f8c5f094a212c119875d146d32a60848103019632a45358d291ab932a608485dd0196212c65a88a314be34ec6544cb5821217740658d270bba32a2403ca4b0212040c065880707f6320e6918a6a8467008c00f8ccf05ba08cc6158708900f22442ee880714d632fc46288c314ae294c52f85ed148e34dc011801f199e07e4685480791221774011801f026228dc4038a5718ee294c46d8a5f05ba11244bf8983120a23f450a89511ab208e43998a46900f04c451b889103f23542098c5dd00071d4c64a4001800605cc065813101aa)) (q (ReplayFast.packedGroup 6 0x1fc03d86ad15a61a4430e8e0b15c617dc707885106aa3192707caeb0e421d2c70787510e722b7c5638ad70b0e1f1443a8e159016384e50a8e11942e27a2632c383070e0e245618ab715660fec4a9819f142a286c48288fd138625ac3518333066a17b40fc80cb158e319456b4e0f95be01fc03e87850f0e2b6c39c86cf1c1b20043bd4e0b9ab237f4704c83b15cd381e04d809906aa0d8455985f91c0b031c0954a339ab237f45738a3317f720ec5714a339ab22bac6fe8ae70cae18b45398a310bee0dc4428884f11221ab43a58adf11d20bec41c8e030776114467b80ef17f62b6c3c38daf1466217a701c6e30641380604d809901d237fe1be81289bfb01fc03d863f0c921a4269dc09d0136230469d4dfb8f7e1c126fcc8b30b0e17ac34f4df781820c9a6fac09b01320d541ad836715762acc07485f9025137ce0748cbe9be3031c1c94def891a16ca47fc9d511fe25b41994ded8c0a2aca6f5c775077137a630286fe9bcf1cfc4194de593a623f450d88749bc71ce44004de18c0221426efc19f0d4537760fc87069bb7161c34f4dd99436375e4ff896a9bab286c6e9c9ff13a5374604d809901d20dd40944dcf813a026c1aa835b12b62b0a6e6c0e90251318604e809b18c1372e4db89cb12dd372604d809906aa0d9c4fec12915650cb619689fc9b8f1c8439c874b15ae2b7c0fc8dc585ba08da6e1c09b013201ec53980f501f60dbc0954dc18aaa27e26dfc371157536f606a85c29b7724144d785c29b730b744064db787da33dc55d4db58f7a20ba6d9c66f0d8d36c604e809906f634a26d7c7c110e936b645289a29b570dec1a74da9870e21326d3c91f15ad354604e809906aa0d846a84da584261c7a6d1c2130e3536860cf899a9b3f148c3154d9d917a21a26cdc8bd10cd262651084451207240c4c44d99895e365e3e787049b2b196c43a4d938b0e22b440a4d9198222aca6c7c37105f60c826c6c5871015362e04e8099041a09326c4c7cf0e0d361e3de87069b0b195c3114d8381aa36061f783349aff026c04c807b14e6031c192812106020bec07d4d7d8c5a12342da4d7b85fe0c0400d4d798226259e4b38a17125535de3de871691e328244784c01833e112a4d2c19d12bf300403c48fb92be142c47d89a49aeb0a44146844a9ae716fc26d4bef942e2fba6b7c7cf180535ae1c382569acb18fc5674d5d8c722b3a6acc67f159d2426484805c9aa7195c43e4d418cae35026a8c255041a2aea6a4c369156d35063118ace9a77105c2394c7591ae34e465987b318e934e643588690ca6321a515c599145534de05780f29a53083412a4cb387ca32ca693c5430a7e1bca692c7e904221c62691c373069534866908cff8c9a33fa690cced10ce21a43278cb29a3f309c2904d1d910e222c20d8c34990713246414d0f8032131c38b871b0fd2085a686c7e91065342e04d809f15962b4c2fe86c899c30f8c3db87b919c1341656f88a115d533be52c8ceb8d9a1bda672c3e30f6a1ecc670cc0b00de33761f2886a87c7219c43483e31815336e2fb8b84981719146054cd98ade158c4194ccf8fd6164c4194cc9882e222a661c3e10645330625f8716997f17e42eb4cbd8ce61b02092c0c70c16049265dc2f108d932de24a86f6993f07941758256993b08141a7499993e22662641c7e70e2d32063c286f298d707b438f4c63894216da624c40119e130de152806e98070fec43b4a6b8712213252fc6d50e2d015602a8704948f07b41a74a43920a26bc2e04a378c222142519cc8f141500160028a62944724144e78708937b1f7c61949a38cb6254e1fd88789263196c678890198e61702479c9ff13651bfe1c4884e800b00045198611000228cc2c6800114660e24002458d871221422aaca17135d0d26196869e80af0b7411c4005819628b4512801d018e1d4c3a8804d024d000602b8a630002035451d8349000912662bc86c6821307a43a786f4800b000406a8a3b00ae298c08480cb000a290c24c8c7114d512665218a2d144a007441d8a6705f6331c1b583e107da104c20a834f06460c8404680c9018207140f58d1f003601bc52984990f6e1944287858d0a95001600080d51476034c02b8a630212032c010801f1076330c5338a37000a29ac6758a53116e067c08a892d125e24c447e88ff120227144a98a0310821cc462488bd14bd0016516801d0dfe294c324800511aa15543988a5e8dff227c010801f033e196c08a892b125a24bc498890511fa23fc48089af142a27144a98a030b8233c443a88f310820ff461b86ff134525ce3da83e710d124d6391891f895e1c12380c6cf10710696060814501650006525805714c6032c5168a25003a069451d82fb0002290c663836b082610541a7808d1076330c53383e106460c8406480c103d6078c00d806f04321b5c2618d1c887b07a43a786cf0f361bd2000c1a514760bec525805714c6042400080cb0046008400f8367198628dc65e870113f22804501890511fe24044b98a1512a624c411c8235022a10e421e81ed126a0e6c64083528e0321046018cb68aab0d9c0118021003e22444208a01140623fc4808953126208e408a82dd033e297c46a8a528477154c2aa41a580ae298c08480cb145a00740d2823b148620ec53383e119dd111e2d6832688770dfc67e423b86c2292c5168a250042) (ReplayFast.packedGroup 6 0x3a3c44886b715a618445598e93118623745758ac30cb6067c35189c91396287c4a98e6d15753a3e6b28e8f1d27018c0308d650f76169c3794e8f909a2b3c04f809d10661f945758e830ee6027404f88330f7a2b9c2ee865b112e21d43088a1b156627fc1b889b31b7a2aea745c2fd1ce139fe50d892d93fe24b23b9cacf0c7e1dca685ce7f1439256e469895a8ee72b2c47e8ae3159e072c03d8a7300fe018c5738e8b0baa1dcc4488d0b115a225c4588adf15d62b0c4438dc3109e1f7c1c78e7b01e53a2e47e8ae31d1317dc5654e7d87da0fbc44588c7158535c6463884e8ee72b3c31a8ad311fa2b8c0e58acb0baa39f403e807b14e601fc0318e1b1ae22acc0798d370b6602b47448aeb107239ec3158773111e221c4638c2308553a262ea80ad157601fc0318e8907da10047458abe9d13175405680cb0ba62b9c7448e8f1d2323746984e8f957621c403e807b00fe018c5618433033e0d647458abf0782111469783349d1731941dc88390ef218aa744cadf1d1221dc50a8a1712fe3a2c1aa8383070e2b0c55b819f1d1b0b742244e8b90a21bbc1924e8995be1f1473a8ad7098e399a73ecacb11fa2b8c0e585f71882174c0778e7d090e39a2743c74b10a13a164ff899697c317d45f04e838c6a2b4a740c0c1064525c64c589709cff305c3824e7d946229cc00d89a7183d39ee00b80ad1b3d39e60f486f89cef1de41dc4e758f8a1f0456b86d515b539ce0f4824c9b8f10046e383ef15d623045614e7180f6017c737c0b1028d269e5188a73134d39b63668e689cd71fbc4434e6985f620e2733ca3114e635ec41c4e6587da1122731c7bf15b5398645e87e5110d397e2e087051cbb305c4da4e5b813e0264539807f0a0a141c24984d29cb339044c24e5786aa1114221819f05ba2acc1c88ab69bb7177c6ed4e5582462aca729cd3f1081394617e87009c9f1ce438c4e4d8be22102725c75118cd39261b888510642391e37188389c8b37044204c67813e02646334e0b813e02747054e43902639064f889ee9c7f12bc2c384da9c7b01f403f86cf0d9a1ff271dce1d0b8138e618088389c6f1eb404f809d119e1d2c41a4e3589422b1a719c6cd03d21cf437b4e3187ea21da717c7c5095e240443a4e2d9b960cd24adc09d01360e0c4ad4919923201e26d3c7bd0fca369a715c4af0b8938a639b86f298c30d9c1b08ac318c22aea713c83b0c922b9a712c3811585388e42484729c431eb46ce4e1f813e027439080589c1f1cd44204e0b8f5a20c26fecdd906690cb60cf88b70d460cb44204d5186d2354455b4dc9918233226e3c09d01360fb41f78473158536ee4e589c89ae301ec53980c71c1d308e56789050d9e072c03f80631846319600b81451b3d308e5398a311845282e27f8ac6920b0bf441c48fd959e20ec31f8ae68eeb032c19a43498a3e2ff41d7862a839718b432b88fd159631946fe8a0b15be35c457183491586241455d8e1b1566072c356888315a633dc2f18dc9019636ec4e141cb920a2aec17d8d7115c60dc41a48c651c1623f403f807d00f6018402f8d130c1216a43468323064a187c1f58839084222240e583b90eea09f2482c3491ae22b8c5058adf1bfa23f456586570c5a371c3568ad3120a178c4d7ce1b156524165618dc9138624144d78e1b1b7a2aca70dc09b01320e243088e049b93026c04c869f0d46161c0cf8ac7156618341c48e049b8f23f45658349158635c45718dfd0cae18b46e385dd10961bfc3a88ab30bce2b1a6e3cdc91096213c37f87510ea60d545598ac7156e36f402189b90262371a6e4c6110c122acc569819f1b7a3874351434998ca35c45718a0b15be37f447e8acb0cae18b44638dc3157634c42ee86110c1a18245598ac715a636f42c383491365370e463809d0136105c1bb84729ae3382c7044d5786b60d9c6e48abb1566038c0638dc29417382c5738c651416230c5fd4a0b9bfa382c63288fd1596195c3168a0b158635c455d8e0915c61d2c04f809d1096213441985dd0c221834304837b0f7a1f945598ac715a62adc56b819f095e1cb43518d570e0935c631688fd159631947058dfd14162b0c573865717f635c43f28ad71c362adc3ac884b0bba1844306860915662b1c56980d5033e12bc35185c71c3b15544e14e1b83f21d2c42585dd0c2218343048ab3158e2b4c0cf84af0e5a1a8c6ab87089ae3027c04e874b1065282e573809f013a026c70d8abb1c3a11cc23a8885077620cc41887210f0a217c5058905139e20ec571873f0eb21d5c56b8ab7158e07e46b84e1d87062fea70dcae7013a026c20b847306ee2fea6fece0b15ce37f457188a91ab22b4a6fec8911c162b9c6fe884f109a182456988ad0e962b7a6fece0b15ce37f43048ad3116238661c18ac29c1723f403f807b0c7e19243464dfd9122356456988b11a622b0a6acc635159d319647e807f00f61a4c31a869491fb35645758dfd15ce23f4519c891112e224c44c8ad315c62b0c3048d3091fb319447e8e0b19be2b8a47ecc65146635646fe8ae715d6195c5fd8abb0bee212c39088fd0bae12943a587390ea62b7c56b8ab70f8a07e443a8e179baa1c2a47ec5f710960d5455d80cb0e961ce43a98adf15ae2adc3e281f910ea286c47e896b066d046603d8a730232383e05380f298cb28cc55d8d5915d637f457386570c5a)))) (q (q (ReplayFast.packedGroup 6 0x1a772c72315be2984390872b163607a43948b6f09421bdc3688aa30da6006c06085b5106e0c9c0b386fb055215240374c3b8dba30ea75bc8971dc931160168c449a1f004c6874eab807e3aaa68ec03f1a39339646b8ce4978b00a45e24ea5915a3a92751c6cf1df1355e6fa8d569c3f227c6b749358f7e24d2692c3051d6d33ee1ba8ea2987b0bf467d448f917a387a170c6d91a490b7e01f8c3c83b3025417041a3812a0b7a0d0c093034102de04981a28043008405b40238046076206fc03301bd037601980dc840300d41004025804a123a2c4c0970b1130e636c8c38808b007c022458b812e162a78dc7511bc13c661c188f89d8f0dfc7634e9f813e3a7a700c6051c0108ce01f82329a6f00ec69b45a3813e168a269c03f09a5132e01f84ca899f00fc26744d1807e1342266c03f0999013601c804c8b4b027c2d2459d813e16722d0c09f0b41167e04f859e85eb027417a42f3813a0bca17cc09d05f106c604d81b0836f026c0db4049807201220dcc09b0371012e01c804a855b0a1c15641b3813606ca61ac03f186903ce01d80f281eb00ec07a40f9807603e207bc03b01ed087601e821c842f00f410b40fb807603ea17bc09d05ed06d604d81b4843700f410d421f807a087a10cc03d04313b4604d8ed09b4f14e46d34f178ea6214278ac5e91b793c4e28e86229e231e744344f0f905a15a441a4f0d8a3a1b543f8877a9e171b5438f4f098a3a15da4f8c83f0d4d27864f889e09e0f011c0954f0583da129438d4f03871a2f4a780c9f9191e36ba77fc7710c513bf60f386f493bb283c4ee4efb893e1bea77cc7a50ef614e43794ef783120eca77ac79f0f4201ba779c2710761245648a80789de30a7413e447989c6139423c848e856f0ae415b83329ddf198443c4101820201e2776c1c70761244602e89bf1221385644a85871c2a3652775c2d104ad27be35389ef13e2271a4ffc8ef1361265e4ff899709c53ba60d6847091e323c40034ee784ee0ec2772cd951dc7384c4064ee198e636f276fc61910a13b760fd87069db714f43dd4ed98f9e21d276bc27907613b560f682549da719fc4474ed182fa05540d94ecf8eb221324d9c9ff1366170a708c80b139f38444e74ecd8eba3782765c75d10a13b26470859b10653b1e0f488f89d8b23bc4f54ec3893e1bca602c3b9076205646024ec18f0a2052654c7b119513afe106834a9d7b10041cd4ebb97c621dc75cc3f516493ade10983529d6b18fc4358e2d8c4a188c1548159184e01ba217c0d51c5a3ac2216c42f010e10b2759ce1517c5368e36c8da29d6303542f385c49d5f342c43b49d38e16274c4ff8a1b10ed3ab616e83f508853aae26585650ae620ba754c6530ca201ba123c64d0c9e01ba122c247048a141a231c46308a20d2a753c18f08613a962c387bf0e4a1e1c4054ea3882a03941a64ea1968e0f045ad4e9f8a86167274ec3571d370fbc1994e9983be1bd274bc7591b513a560fc8c1a9d2707e447f8704887f00f421f4e7d8fda108c44442e785ce1fb44194e71805200b42d94e578c02356a72aca930119392e3a586fa9c9317dc2d84dcf8a82219a6dbc4290d12222a6d8caa70119281e0c585da922b281c48a4da78902148a6bdcb8f0c1a2d9a69dc029005a16d250ac88f110e104447649d591820d546e78d3b15752726210835292d739742e046b79aca1ada480c8bb110d1ade5678ae70c6a2b4c4ea8adf0d6e22444588ac30dcf1d2c25a46b793aa2b7c567863515a61dcc35b8ad7039618b450a85dd0b5218443068ab3158e1d2c25786e715d6196c48088dd1586067c35189c5139227fc4e589b3143e171c6788953019636da480c09f013a240441a46e795ce027c04e807d00f6230c619888b109a20d41f6878512d627fc508885f07760e0c1b8842b05fa20e4373832692d70d544b589d31b4e1cb455b837b18222aea50ac9d515be1d2c50a8aeb142f230c4254a1593aa2b7c3168acf0ee61adc31a8ad30e962b5c2dc8d7b158e12bc2ef809f013a026c04c807d00fe21c432d8901106a20bc46e87bd10062b0c6ca86cf1436285437989ff142e16b44d989c30b8e1a8c065819f1ca9240632d879b15b61f3c4808d949af71d5c72d4c2385ba20524eac1cb0d6e2b5c4ea8d7b0f8a2bac611807d118e01ec3de888f0856017c03083eb1b620bec72449d58ee61adc6d88ae7159e18d45698ad70c5a2752505c09f013212942578a0a93ab22b47258e1b158e2acc2ef8587095e1c944ea87049b631adc56b860d158e1c943b984af159e18d456985870c222acc2d485dd15ce22b40e5807d00f6018402f862d13aa36c442387050f7a1f145758c23118e223c21583eb05f60c8a6d8c725095e35ec38249d5939e275450b89f11386264c4da84e30b8a03fc3544d7b8f7a1f144438aea941b28c45398d7a8d6f1adc36a8acf039620e473382fd0a3e39c431549a38c1a392a35bc7390d6e1dcc316884b1122283446d88c311ba2b4c5758ac30cb6268c50a8a171386386c55985e31bbd268e46d8ad311862bac46e8ac3112233c44d183f515761b3455f8c01860620e2506cadb0d6e35945738adf0f0e2b3c0e5862d112218d4569885106aa3a3c61188c7157e2b0c1e0885f141a283c4c08e571cfa2aec6d8837d156e2acc16e8c009d1f0e0c47446b78d9a1ce42ee87730c5a) (q (ReplayFast.packedGroup 6 0x3f6a81bc93313013e0601b80311f022a2281ac7a310d940ce3d186f8a06308943854f8b8f9a3e2a817c3f5205540b629b859ca0570f04814c19f0889409e3668916937705cc05281328c6718cc47a89baa04b00444c550238022282280acb35202a2c0a810c9330735284e509901f9b761a8a7dac62f1f6940763a58658a0370bbc41a50198f9e2e9280bc57b0d4d405632b865b1f7a2e02809c5f70c222bda808c4a10df5403e69e8ac4a01b02942e1500b82de1a8a1f2c63f10ce21ac1f28e2ca01321ac43487b91815401e36686cf172a40163e78b96a0072e643e08b96a0031b3c37a4fff9a8a21da7fec1cd04f50f8e7f48bed07c53fae30c8fea9ff72d8c1f78b389f0718147c14ff781d23fda7fccff50426176c33e8fde9fef180c26085d69feb084c2648fde9fe7024404a82389c032aec5598e0115953fc63008f7e9fdf1f145ac4fed96b61f045ae4feb8ea2212a7f4c64519b93f461c78fd09fcf18042834fe58dba09bc3be4fe381aa2bb27f0c18308e13f7e009800f00793f7636787a70df13f6e02184e49fab1b3439b86f4984f131c30d43e587ca32cc61385470c523f542da4e2d90d638b44334fd997da21a275ac63f10d6219c1548d3b1d6a1e8c3db806f02b2058c31485b51faf15b46d3491d923a0e6a7eac0a91e713f4e3e08be2923b24745104fd18c0a213a7e7c7390e963f365ca87c517313f2e4cc892e9f93161c2f6869e9f8f195c0658c409f8b161c3e0880a9f8717dc4254fc195aa2a644af4fbf8bda010c0cf81129f7b17e47ddc0e90ba93ee60fb81f317b93ede2fc85ae9f6b160434f4fb39a4e16727d8c2dd08850806074834c837b08e411b81bd04013ebe16e8a869a3f1e8c68f8ea910cd3eb60fc8d889f572eac2c38b6c9a3f1ee43678869054a0a6c37c877d0f02126c2b78d1e9f531ce43a58f990b0e2e8a7d3cdbb0d3d3e9624681d719d53e8e2e08e1d1bb53e864818a209f3f12bc72f4f9d8e961bd27cdc401181d3e6639c875116d53e5e1c788529f2b100419a4f93895e2d9a7c8c57309953e3e24d848a9f1b1b343794f8b85a6204a7c4c83706993e1e39f884c9f0b18447c1c37d109d3dd63088f749f03161c2714f7f8e8a212a7bec09701261a9a7b9cf730ca619445f68cb310d13dee30c884e9cab2b3c72a4f7985ba2a0a7bbc97106653dd61c7884e9ee7219c43583e517d93dc618282189283309c24585470a8a219a0d0c1a111ea25027b7c0071341340e50081f91a053db65c98b871ed7196c5bb4f6984d61dfa7b3c5670ae21412602c3ef0782110a2c2c279180915fe2c2857f12bd13ce27984f7105d3d9641d8a089ec703241ef83229ec303542e34f5f9ebe2c241b48aee9ebf0d841af8aec9ebb06240a44f5b830606ca7accca900de128c37c4f57858e0b2c0ea4f5584221c7a7a9c2791dea1df27a8cef50ef53d3e045856d1e9b1e0c545827a9e970204042868c9e9300fc01d85d69e8f2c0457e8ea515e93d160c680f89e87159c2d14f418ae2134a79bceb91e6d3cfe1fa840116493ae643c8f351d713cf679a8b331b5e2cc279dc7bf0ed13ce60c481469e6f2cec4a98b229e3b00343678aa31e393cd620088789e67161c02184e28d171a2c2ba8691010e063440087130bad3cc62ba88011e5f021c3494f2d805600a41924f2b8dba1a3e17f88388d171a3c044868a9e53021404086929e4f1b6c41c4f25831a03d2649cc931e4a17ac2f88afa9e4b2da42f78af499272e6c58185ed16e12aae6498aaa9e471b5c38b4c2f985e2e5a026c09900993c8678f8b0906b22bb278fc36306ae2bba78ec6cf0936147c2da877b151618a43d28bbe9df32be406a8b2a9927324c5bc85e915f534862d981650b5d2a8e0e5863d1545343e14b877c992717842f78af6955f283c2f08a6895572e6c5c085e316052a9e01f803d0e3d2a8e30e8641151601ba54fc60d15371d144284a9787de0d5c2214a938d9e126c547c51f09152a2e3bd829d0f052a1e0cf836308952a0e1f7835703f20ccc697844294ff178c6de4a7b91b2348253bc6d71a1d29ce3918c928dcf23743734a71912e365200dca61003529a65268a76946329145394a29947a29c2512ca691449283e52a8a0e9413299450449f794da27da4f3ca5d13cd272e52489ca937f28d44df49b794b226da4c5ca39131525f6520897c92f329444bc408d946202324baca3112e9256651789588073009c01c402f944e00ba4a1c01d12850136013804c8093009c024404b804e012a022c09100620112046ca290119004e009808c80230044046400f801e023200dcaa3003529de547801a94e72a1c00d4a7194fe006a512caab0035283e54b801a94132a9c00d49f7955e006a4f3ca9f0035272e545801a937f29dc00d49b79536006a4c5ca7b003525f6541801a92f32a4c00d497594e6006a4acca710035020e041801a8103020400d403f807e006a01ec03d003500e601c801a805f00bc00d4943944a006a042c085003500ee01d801a80bb25f402e492992fa24a203cc9bf00f1243e4f3890e91eb279c47a400793ee001a491c9f71245241e4fb8906927b28244ac41c3941e070a499ca0f12e924764c589789237262c4994913939626da0e1c943038505ee49e817a80f3247403c490f923601e202ec91300b92436486805c91eb243c02e400791ea) (ReplayFast.packedGroup 6 0x39c4883802900560c944239145148a28f4033800d0016002411683ed07de25f44448e7d111644843ef827d03120ee2116c00d0012002c1168901a20229a2116c00d0012002c8c289b7220e00a40158325071226fc1c3898b1ce217747969145148a28f41168a550c2610e4524422d801a00240059185136e28f4883802900560c941c3898b03f23cb41c489bf01aa0ce46eb898312de357c19383bb1ce217748a28a45033e11042228113116208b451290ff0cae24048a4c7bd22914616883802900560c947388849005a33aa8c1d107005200ac8c0c3d7064d3d7651e9145148a0fec53688c51eb945fe25781f90f8a274a8bec2dd22f7161c4095179851a110a8bbc5f90b65241e13b83b8808b241c022517585861df27aed145148a28f48838065001a002c00483ed07de222c444897d0cf219ec3378f5ca2e709dc21183b88957198c25585c0a2e31f0443b516f8cae221a8b6c74710a1448e8918878a2d7357c4c34f5d9eba023416383b8a2d304444b38336a2cf184c425516597ee270a8b1c2170e3d1f563ea891499df00b401587210e5633ba204c409066a05dc43c51618812034419a4dc19b8217128afc02d00561d3c37d51478c7e16d24bdc8f512f532ee46b8cbaa28b0024005800d228a451a520ca410802196c87f50938c12424a8aec325089a0c9a23dc47b0a15456e4b88336a1ff178c87f515988aa1b12805c65d2015455e06d85c2a2ab2fdc19b51538e4200b4015872319dd45462578eb0a29f00b4014914d8bba16ca8a5c00d0016002441d9147a28e28928a4c1f91e5a306a8a3d107005200ac1f083269e5b441c1aa8f2ca28b441c014802b107629941c18324a2870f2c1d851418c4625e289fc5f901e515fe1aa824c803b28bc513801d033a06642bf513d8cae223a89dc4051ddd44e64608d1c82a311240a88442a20f4494006800b0012441c89bd131141144d620888cd226719bc445513190762892897c407056e21da896c2770ef934ee3168d3aa24732e40804027804e00ac891512b831e06241da51298cf23072893c18b024144960168029001a002c004910d0b69448e1788256a2431fb43f5808ca20f4404883511f8bfa447646f8d30a2371c5c38d87e9042d446607381b4a227094c12b82bd05ed441e8899106a22f1b1c42186c2a22b0b7454b51138c1239c2888c4af1bf5443e095812702fe06d2883cd3b0012002c0069107144a443631f8978a20f34ec3168a55149a003400580091ce218343088a49220e26fa885c411118e222a884c1870c55441e2ee8837005a0034005800900561bdc37c87390ea61c843a588430f0a26dc4c5801b095e010c456858709c6266474289c713da3f2440586570cb61ef44438a6ca20b1fc47a651038ada18a2880c5f71ce143fe06a833512de244c2e150fd830606d26edc8b91bb543ee2f985b0a1f31e9c3d2806ea1ef0e2487ac0c7064543ce1dd8326a1e3171472e8708a1df16fc271443983f20354257872d00863ac44da89b919e6246c4b88237022610e419c50ed896212cc5ee50eb87ce0fa40374c3790d2219c37a8167186d43a609e8628a1cf166c28250e588fe134a871c3b305360ee2870c3c11ef1437e69583b7058a3bc286ec1e90de9436e16e873110250f1e1e3819b08954296324886710d60aa4852806f0a861b04365846121b3060c0d850a582be058c85250d788420ec286ac1e90f4e1e94190832502c601ba869cad30022003c50750d186e20d2a865c0371216432a867c9cf101943360c280f2a197156c864c17917b5129e25385c4a18f08341bd8252a03b237480e4cf98b6216cc0b38cf898873d8c62150c58dda1bbc2a54f4d906e3d32861c49d20d543060088013007542fe3ee8718997b165465e50bd8bae15c411950bb8be2179c5c050b98c12322285bc4a31c51294631c8acf14a142d604b809109ca2b12705c07f00fa200c7054a5194a2091a836c48d20d942ce2cc86caa1630bbc23850af85de20c2856c6490c6a2e42855c8df1ee942a64f18794a14f06bc36250a591a219242db86cb0d8a159c29f884b09ea167a851c5630b3d428631a85b0a13f193c435509d9ba6247a84dc6770ce63f7a84cc097012a204a84bc09b013e1dcc363440388061f3443b4ced8f6e33b284ac15d0d95424636787a3005600b437c508da1224232849c029005a19242db50918136027c0e586caa11f19242d8508d8136027c364508b8af21b2a844ccb310d5409e32484a1204e16dc3db87b9018a01ba843cfa110f142162fd8c98a107181c840c6351a7941fe1b1902ea0ab161c2f68fc91f6a1a9c3189054a0fb08dc11a828d03b141ee1b1819f089141e60f98706a0530fd481450778e76409a83ac60d20c1241e483890ca0e7416426d5071894e1702837c4a120d541b605a85b4a0d717d42d750698bf216c2833c63f0b61419631f8d3ca0c718646844d0b8fb212b468585bca0c312842d9505f85b21e4c406505d812e15fa82dc5c720b315544c94a9b8c322a6a6ffc0e90c0a37fa82bc3f510f141560cb895ea0a715942d050519e7218a2827c60d1a7940f681e8622a09b1e6c379504b860e20e2824c7370d9a1eb437a50478bbe161c6ed81530d4d41162c187891015410e18290418dba20e281fc04309c140f60c486288a5f1a9c29786a2a077085438f5039891a))) (q (q (ReplayFast.packedGroup 6 0x17743048a0f0b0e03242da848d0dd61c6c4db8725095e35cc6fd4a5d801202141d287a30f6e148c4ba8ced221a00ec01f90df184a297462f84a10c0e16d47a581570c5130960048085074a1e8c3db852312ea33b488680811e9216c40ab81630c5221ac7a588bf0d29297600489cb221a0e943db87ad0036297461287a313ce1e1441b803d007e17747788a011c82305c65f85b50dd61c6c4db89350f7e29a440590fb0b0e283a65fc009221a0e943db87ad0036297461285dd1de2280c6dd90df107a02143d1852312ea33b40408157018a058c314886b0d62283c30d8691197e230451850df801244341d287b7010a1e8c291914094bb224452e50c98c1e048a863c009218d0e9688683a512f1414629c85209ce70a8417b4c25801220dc01e803f0e421c8c73943a5801202044368c2512ea0c542da83a521d60fa429c9050874b00241ec83a507b618a429c806ea18f17dc7a44c258c4a309485cc159028d424614182aaa11319247f4c8d510cd32fe004803b007e176c65f8c5f0cae26fc6d089ca9de3210441d8a2514da0bec518835b145129b6004803d00763bc484480091fd223041f080810106424421a8a6d221a21b2849c29904f539ce38d89b694db3bc47f488c113ee234c50483e114da0c840048ef11fd223044fb88d3141239cc1f0808312ea29b4153832303d233b417a815d08d542460048ef107c225d417e8323221a21b43d190df02ae33b2778c0091fd2236450788c113ee234c50488911ce6006c1f0808306aa0dfc1c0836b08ae262c4df8a290e6217bc42089f9191e42444be82fd221a0ec443687a31de14246004803d007e10045f18a730f7a1f044db8f0b13cd422617d834e9fd300241f089751fd233b4434503387c205844354fe99fd225e280fc15d08e13d760b081b29e5b056c0a44e73801225d467289789ce30dfc7394bf38aa64322536cbf300120bf44be82fb1452100441b8a6d0f4621c4041808507d21eb4064801b0ffe16c42da8aa70bba1bc44db8a7319df0d541944bf3801225d46764a6d801225d4676864512f1299632d869e94c322fc4334a5d801225d445388b5144a42245184a5981aa043a52ac75722cd29363ac88529493237c85c4a478fde2222522c8bd111128f60c280f4946b13342ed45bd8cc616f2517c219059645d2513c46f08d6209c471449985a2110a220c0cb148d08ee2ca882a845b08ec2c5416f8c122314427402d91a62132015c747218d00a631185750ef5009e3fa8683111d00760b7817110f1003615f82f68017223c40d888a801300b4006800b001200ac00e80291412449451288a714c22924006800b001200a4504801d224a28944538a61115628c4013822d112629b420b88911499023608a84e303261262033c2c9043101964e78812803b00745328029845a441c014802b06e20c9200ec01d14b21b348838838803b00340058009146a262c7968cef107a441c016802900561bf48a58a4500ca006c16e8067140228147208c17120602343c286f90df61b3c3af8a5d09aa1efc3c4878b10261c14383855103ee43cc5178a270896110c00e816f17e50236006800b001228d44c58cef1e5a019c5008e4122962914032801b05ba20343df89e7212244c2033c02d005245344204065801a002c004802d0056019451e86f880cb453c3678a5d2296291437e800d0016002451a898b1e5a33bc1169107005200ac42089f9140a323c4818325064e0dbc4df806514da1f3c718844080cb003400580091e5a019452688bd226101961dd8a45045a019c03283ed0842109c214844507d602340cf912914a9293611691070016222444591210fda0634520c21906a528e64658a38804f08b41b9874f004d28e620b8888946b08b4883802900560db419249018d9e40ca116c00d001600241168a09146a29844808a3922be28f63d6913092030034004800b149a26dc4808a3d045a282473885dd1e5a33bc520884113f234ee5fb8c0e949b28d4530802d0056292639b8cea948300340058009045a28246778a3514c224047389145148a28f40158891115622dc44f8a2514aa29b43d68fd51b3626dc3559149110d28d673885dd1e5a00340058009045a28248a28a45116a454c4208a3514aa28f448089f917ee0cd4883802900560c9419383bb140a240c22182dd14720e144df80d50be629a251ac00d001600241168a09228a291445a89011ce217747969107005200ac8a98325064e21041dd8a051206110c22282dd033e28e41c28a34920300340058009045a28248a28a45147a0fbc220c97d230644c2116ce710bba3cb48a28a45147a441c014800d001600240158325064e0e1c1c488470776262c4df822d00360b7422083ed07f63d745368a55033e22e4445844b1a76195c80f898688830034005800912024514522800d00160024883802900560c941c3898b045a006c16e8389137e0c9c1dd8f2d147a035419a8dd713061104221819f115e29548498a24845b0034004800b220e00a40158325071226fc7388847064e3cb451e822d14da292451283d7220229345208a5512f218e463e4a49801a00240058901149239c432d860914a929268a28a45113228f41fd800d0012002c883802900560c941c489bf064e0eec73885dd1e5a254c50d8a2111e6240c222819f14aa17f46de8a4c845b) (ReplayFast.packedGroup 6 0x18a206cc6cf1122037457380d915c61adc433809f01362b6c0f78adf0d9a1b7c56b884b0f7e249c6828ad30bfa184c30b86c715962b1c559865711e1249e56d81ef15be224406e8ae701b22b8c35b88670d9a2b5c3df86df1096213471e886b110e222432b844d158622e456986130c2e04a45638ab311e31c948c141ef81ba2b9c06c8e3715c5036606e8ae711220364575889b15be1b343678e0a81b322440f78adf11662b4c03e807b00fe38f406c888683df037457388910f5a3594433416d94ba395206eca3315d6224403e807b00fe037456f88a7115a2b8c56986b71849037606e8bfa82532b2c33a909681bb28cc575889100fa01ec03f86b70dce2b0c4588c2515a5036e057883881b319bc72a40d79aae2b5c06b85e518ce2b1a06bcd5715ae46b472d8ac71aa2032c71a87210e7a2adc06e88411406244c06b8e2720e1035e71a8721235a35440658d5715ae1cf455b80dd108227e47138e350e4246b46a880cb1aae2b5c39e8ab701ba21045008cf301b21cdc56f8e5b158e323c06b894b1576032c5378a2d02522acc0678043000e05b40de82dd158646dc66340d7a35a396c5638d5715ae38d439b8adf2376323c3908d5101961cf455b80dd1082280467980d9157629bc04780d701b604a455980d3008624640b6c2d303de08da094c09b01320dbc09440d7819629bc04d8099011e033c06b8ab3123204a43e6837510f60ff456140db9aa2032c6ab8ad71c6a1cf455b80dd14de28b4478892701b5037604d809913f9036e8d68e5b158e355c56b8e350e6e2b7c8dd8c8f01b21cf455b87211aa229bc047884114022814679890301b6034c02189190f9a0b4c43d82b5046d036e55d80cb0136026455980dd025205d40b683751d1a2b0a06ccd5715ae38d439b8adf0e7a2adc3908d510196396c56391ad14de026c04c808f145a035406d80d906be2acc420812913f2323c5fb85551c4a389c83891bb237a2f72712c35f03e21a7471251bd880e1f3443d51bb8aaa12aa71ace5b158e46b46ab8ad71aa2032c71a91bb13f2323c8de51bf893646fa8decd5715ae20ec57386cd237a1bcc37a849b03c646fe4ba80c120ce2b3a8dec83b15ce46b43d187ad15b62b7c47e91b51b5d46ee41d884115ce1cbc39a8adf156e1b343d690dc9c6b026c04c8e349aa323f48dd91b50b86396c56391ad013e027447989131436280c6a8872f15be21d43de882f0f5a38226a8cd5715ae46b404d809910820d546a88e05156546ee8dd88fd0b5d46ee3778d5715ae1cf455b8721235a16e447e91b50b86244c50191b990820d541b48d7f156527f61aa836913f946de1f68878a36b027c04d86570cb61b0c5694e5b9aae2b5c633c73b18cd38d61aa81291aa22aca6abc5b9236a389c6ab89f91c6a420472d8ac6a10315546a54e5b8dfa16e472d874d09422b7c50587c517dd355e6ab8e358bc217945698ac721022b3a6abce270b7246d48d6809d0136210441d835515ce355c56183e108ea235c56f87c51cbe12bc71a8a0aa36b1bf404f809900fe1c8439490e5158d389e32d8ad30136195c04f8e270d8546ce030806310da18941eb8bbea363188c72a51af818e16c2872c50521ca141a8d6c891113a423456951ab86d60c8a8d4c2fd05f62c948d3c3c116454696178882ca3471d641bd884ca3430f5c8cfc2fd0761467644d8874a3372c8c5a78fad168d466616e8a8316622ce43df83f510ee465e5108903088546561a7806706992a5e1f78a97206f40dc1cc519384f21e028c5c3250642058c8c5519185fa0c848c7c3d307aa01ba8c6c2ff0da60c9419086f50dee058c2a3918b855201ba8c4c309061628a28c3c747192946161c383890091460e2f38f9ea2eb1b4c37c51678bee16ba8afc54902ce01ba123d14f0c9e091c643915387b221a28a7c86b10ce0f6c643514d97da0fa4435514b8b36181c360514984161c628a2c6892283106c4455129918244963fd84191111448655d8011001e004c514510d8da21b4c514510791ae0bc441a51038c6a43ea880c2ff0602431a87fd0f916c2227c5de50f9912622ac5b150f38b362384365479580ba27943ca4c6b88022f8c19987bd18d543ae8818624a1bf2acc0088013001e26fa86ad0c106660cd40fc80d515f943066078b7a988718a472a4a5d917e2972004c0091885429600490eaa137002484d502780124302676c00919d9402600490f89fb300247ec4f7380123dca7fcc009204d3fd600490d4986f002461b4cf9801233e27efc009214938b60048e2c9eb3002480443e380120f8a7a9c0091fe93d460048fde9e9700247fc43e580120f927a4c0091eb1347e0048d1e9e5300247a9458580121612041c00901053bd60048f289de300247a84aa380122a8a040c009010100ee004803a810b0024042403d801200f2754c0091e9100fe004803e954f00245534db380123aa2654c0091951091e00482469a73002477a4ce5801234e2643c009190d31d60048c7499c300246704a7b801229ea659c009196532fe0048ce4981700246054c31801230c261fc009187d01be004806e97db00245f64c098012302262fc67f1ca9309672a8a5d813e026c6d943a5801244341d280850f461edc2918a5d184a450252ec009221a2974504904f1396431c53483a50f46279c3d6801b12ea33b441b803d007e)) (q (ReplayFast.packedGroup 6 0x405a700c2fb21a1356617d8d3581b220e24d9c9b31435297632b8a5c9a17375c34e4c25890a13325e2c79d10cd26be3068d349013196c2f18c111b963d820a4c149158e38d434ac9a315c505260a48ae717f605245738e271c6e2afc1e08e0b184a356404f809b0c12231446d86c315d62b7c32b83f50d2a2b2c8b38e49091a342c55d8f35143628846eb8e8512062f1460289af066a1114065810301fe175c25284e1101213725e2c43700c2018c5e24d0b8d2a38dc55f8e271c16231457583f50136356404f86090d86195c46d8adf02922b9c1e08c2506563a2c7008ab71a160b7484384428d2b38dc55f8e271c16231457583f50136356404f86090d86195c46d8adf02922b9c1e08c2510f2288448186951d162adc16e8e3d08853a2e3048e8986f63c5a34ace37157e389c70588c515d60fd404d8d59013e18243618657184a21e450d8dd700fe01ec2dc869521422aec21b806100c6386c5e28bbf15653a0e84e8a1a9ceb182c7024e3d9a1626ba71bc0d9120938d60a48e089c4f382c561814915ce237c5fd4e25802a051a705c14915ce42343048bfa984b35640a48ae700fa01ec03f8891211a18245718893184a2baa6f6c731156d379e1be88509b170d6c19c4d5d869a3dc41a84d57813e02743f28de69aa31ce44264d49895e350652189929a37312c2194d0b813a02641aa8363156e07a43a9825698c3034c33285c298bf078c1934c3d8e66015e021836300ad2f562468c8094bb03643128e8b107121ce0eb8234878b0f14221416d8aa6157c405414982da23445718891117e235403e807b00fe052472a430d8a3e188a0b6d08d061a2b8c0b68c610c162aca0b6c30d15c605b45758873013e026c6ae86c70cae42342ee87ad0f462b7c56d889b1b5e286c69f8a5c94671cf45ea430d90e6027c04d8d5d0d8e195c84685dd0bfa184c5658ac710d60c3456b8d4b136a305c2578e370f462b7c56d87251bf50c3606c8739109a0c3441c416d9aba01f403d807f02d921ce6ae88668293026c6ae809f0292195c36185dd11b22b0c5758adf01b2182c31285f3156604b43118c5f13f627e44998c8f17ee28cc3d190350a3e0eec61e87bd10e61df412c83a7073a2afa61ecab306ce2b2c57580d900fa01ec03f8e31157e0e8c0a283a701ea25d43be88011a4a2aec5dfc3fb182128ce311862500fa018403f806315b6369c29187c10b6a006443b91b3177e09f41f682fd10c60ec20a4c8d915862bac6ae8adf14660fb41fd83f515762afc0a48daf187a2b6a0a4cd5d029230f61eb903482932874720830315d62b7c03e807b00c2017c56d87c107ae468461e827d002a078c0a483210c720db44368ab70f0a1cc46dc4a3395d623645618adf01b2027404c807d00c201fc5198ab310f2286c6e98d3f1a160d541ad836515762adc0f482571b160bec190824d0e422b5c400886307ae07b47fe8d890efa2b6a685cd0b1596035c2ee861510821cbc5634d0b8bfe031c8474a33813e026c03e807b00fe342c56587730be628cc3614d0b91b22b0c06b85e91a36317e1b38a5d90821cbc3038ac693fb065c3514487890e1332493c48709a5123e05c812082a70a3c221412986a609041a640d99a162b9c36886d312ea030406c86e11aca16d206ccc5f14ba054c57186d30da225d406086cd15ae1b3c56d8d0b15ce036404e8099091e27f456f87bf108228044fc8999182e323c3828707094a07b44938ac7126a2b2c3b981290b6a16c4569848d0dd217e42c3825115663f6c55b4c5f82a62b8c3698d0b15ce177456791bf0b5d29760a98ae30da61b444ba80c10d9a20dc1aa8a5d064a2acc0f48d48924f027c04c84a10a0107be4608c5f110d04a63b98acb02a62b8c3668ad70da61b444ba86cf15b6342c57380d900fe04a445f88d915d62b0c6d78e1f0cae07bc55d85fb01de28d2094d0970252249a4fec09f013a01f403f87ad105e20d445e8802924f195c4938aea891f1b3456b86cf1a162b9c0a98ae3013e027403e807f0e462b7c24787ad13f9342e0a98bfa98cf05141db4acf959e1dcc2f08e8294bb027404d809900fa0d5409080e31576087c1af835b156e39c45614a338cd63952157c5e51f3d054e35b8153209e2b1a0a9c06300fe1b3c36885230d6e01f403d81530cae46c20a9c15315d6319c56f8a5d15a6161c3668ad70d9e2b6c3df87251c7a28cc2ee86b701b20abc57388bb10ce222443587850dbe202c42689ed13e611346e98dbb158644443538acb033e37b2157c7251d4a27b46e991111d11054e6338adf14ba2b4c2c386cd15ae1b3c56d87bf0e4a018c03f86d10a4628cc2ee86b701b229bc0478a2d1a8221d46858a1b143a287c6e98e411b7644446c48ea5208a202c409869f0d4e2b2c57387850f160abc0a9860510ce234c4858ab3158606545ed4a5d8d9a2b5c3678adb18ce2b7c3df872500c601fc368852314661adc03e807b14ba1ac48d84c678d9a1b3c3a58c670dca1b4c36889750d6e341606085b498cf027c04e807d00fe20bc41a88c31005310e60b8a1d14e129762ee86b7013e026c2fe86c71596195c7cf4a338d6e16bc24185b100fa01ec03f80630d9e1b4c29189750152310a4fec803105d249e73a80d910e907be03e807b00fe018c32b91b51596174c2ea8d41090e395429186250dba02b44ba40dd828a) (ReplayFast.packedGroup 6 0x1e8c6e1410582922b4c4598587159612bc2ef809d013227e44c9884109c60d5412681ed1afe43c40828ab29c7b341c41e84d503d21d7a703c30308420d2a683c09f15962b5c257814915a6177c390874f1bea2adc6ac8abb06be381c5758d07108222a445b8ae715860f846ce4d0783f2341c5004e0782922b4c2ef889d0cb6210484089f883df196c2e38c7319e1027e06c81ef15be1d2c3a7873715c62adc6fa809f06aa0da41af8ab315760bec0748d870df207148ca409f83de2b7c3a5873715ae1d3c55b8721013e16e43b9908c9b0f0bec074836f069d027e06c8df50df2075c0a48ad315c617ac5598043013e07e46ac8aba813f37d404f809d046a25346798c47140221044488d87106137d63c287ad1b850c4e18b883883df16e43b981ef22ce2b8a0f7c72103de34fc0a48ad3116617ac1898ac310820d542dc877301b2381c2d78abb0bf20bec5598369156e07a437c83210f0a0f846e1c08f15cd0c4e6fa884083df07bc3c285b90ee60364704886d0df20364189883880bf16e43b98c8d15d601f403d805f00fe018c56d8daf0cae3954312862310da148c1e88017028d07be4f6814915a622cc2c385b90ee61c8403e807b00fe023c405881515ce1ef46e18e1b15b61f040f78aea9c37036403e80610f461df481a86f9038e0f4413d4dc38f7a16e43b98ac305ba2adc39e8ad70f7e2b6c3d18f709b7f1ccc7e24d6b878244526abc49b0b69023e41d8ae3011e1d4c04e8099132d2f5e0638a0b870a0c924d3c4cb17ad265e0f48d6a82330dfc190408f97f62adc047899715ae1c844d18ac70e662b7c6ab8aeb02322aec80e8ac3134e31741be91ac934f05245698897156e03642ee86110bee2acc1b1819f134e2adc4d18ac71566010c56586b702922b4c03d8017093603d42da8cf7016a0fb408a8e7f19e104660478721156e265c56b89a3158e1ccc56f8d5715d60cac08c80d900fa01fc6df87bd19ae1c6410b8019099617dc50541198d6e052456986570cb62b2c72485f710a204646204dbf956e023c4cb8ad713462b1c3998adf1aae2bac0a48ad3112e21d450d88f31416177430885f7156636f45654a0b956e023c4cb8ad713462b1c3998adf0e4231741c491ac932f1cac3968ae30a67268c563408f811e2fea15ac1cf042d023e55b80d900fa14cc2fb8acb011e2b5c39c8997094a1c6c505849b056a085c6bac1cf107124967708a70856b1ce406c87170f7a1c6c0f6814915a6268c5638e1b156617b40218da312ea028415a8aeb112e40e432d8a7115be286c50f8a21203a24b44a88dbb12062b0c0cf8363022a1a8c11a8d7512490ad66ab8dc315be2b0c1b182b494172adc299808f15ae1ce406c8997094a1c5c3de871b0bee2b2c4d18ac710aa0524569807d00c2018c37986f7038a085c6df8adf0f7638543f78aea932f2adc299808f15ae1ce42fb8acb02922b4c4d18ac71c362acc2f6804301b2265c56f8d5715d6196c50584e1091a1bdc0eb8dbf15760d747b089b511e633cc50d823514e2313e0f68c4e9b7f036439c86f31c362acc80e8ac31b7e205c70cc371109936fe1b1814915a6067c06c87390dee075c4d18ac70bda010c35b871903da08d42da895514df02d46af811494170524569865b1a81265e55b8533011e2b5c39c85f71596052456989a3158e386c55985ed0086036403e807b00fe22b42c384e313263a1464789ed1846202c56187bd19ae1c642658017003203d410b8cf71b860fb46788aea811f17dc565814915a6268c5638e1b156617b402184af14162b7c2c38997011d282e4d18ac70bee2b2c2578e1b1566027c04e874b14162b0c46e901d109a20cc55d83550f7a07e406a870b145b456c4ec4a0b8e96268c56384af1c362acc02186b702922b4c04f809d033e0d8c5058aeb1186213441987bd0e0a275c6af91831b7d282e0a48ad306c6067c25785ed0086196c71e4533956e14cc62e8ad714163a1c56f4a0b82922b4c4d18ac71c362acc2f680430d6e161c0478e851fb6138c2468a0b22ce2b2a047c14915a6161c45689c513da308c6c9880b15860b4c16c87bd02922b4c4568a6f011e28b43e287c715d64154463916e8a672adc70d8ab313462b1c1aa85330e962b7c70c82b582922b4c2c388ad0bda010c0478a2d056914ce1aa814915a6268c5638ab71c362acc2f68043011e28b48d68adf115a161c1c18ac3056b067c16e8c2313da27cc4fa89511d0a36ec481823704723f6c27186a90d4e112c22483c7056a0a4429990caa073052456989a3158e161c4568e1b156617b435b880b1c2a27b45658e852072459a8d6c09f013a01f403f8a17235a2b0c46e8991106a20cc3cd8802a35b2bac0a48ad3112e0d5455b89a3158e2acc02186b700fa01ec03f819f06e22aec8c1892b191e254c52eca5d1ca9460e0a48ad313462b1c2f686b7022a044c05a80d51c922b2a7cbc8dd1f2d425e4638f7492f70f5c43643c992f60f22846c0c70b692b3e2ee8acf235d421e102834aa0db104444450179182326a7b8c0d900fa0184436877d07ae3cac13d492582922b4c0478a2d0c5e18c447a89250041355e4618d569d1b05245698891115a219c5734e8b866e353c11a4e3d948624ac4c9811520da138271bc371153d269e4d388389c6b0a3c14a844a9c4f14d429886a89c1703bc059465f8cbe))))) (q (q (q (ReplayFast.packedGroup 6 0x15ec271516f906e1c6c791914d8596085a839d0730b89444602f86470c9601ba87fc5df1a9543b66ea8706a1b718f431450d78f021dec163827aa19b017c008800f002625f2778c05f0fbe3bc43bf88890dba432e162827a9fb3017c3218645214a3f6285bc05f229a219a849d0ff1771420602f84a11a7a1bcc37b8d210a920a9c037507f93ae244c2ef865b1a9540e60fc872d0e1129361c688dd149940c625785e7147a397672e85c68a4315ac2428520a05f017c28b806f0c7604dc3124c698e9231a2816c0ef06a53d5e0ef8f56a057005c07a50298ff6223a6e8c1851ba13ff60ae81b09f83063c7e04fc58e6e1c627e0c1870c493ee609e83b69f1f12f42e94f71907e33c27aac6791ea31fac4434f4f8eb620d2780c18b01653b862b1902c9d1b100419d4e878b3e1b0273fc1a90d89399e720880c9a4708246914e638332417272dc20704a538f62fe85d29c37085438c4e0981aa43c26fac53b0a4537b6315862302b6051a6e8c0ad028d371e02f888b17e6221a6e1c35907de2b0a6c8c05f001e409a6bfc5630a6e16826b5c209069506de0da81b702ba011c0934d65884e33026acc6871a6b1fd44434cc18fee2222612c2cd0ff92fee02f80110026003c5124bf3831630d25dfc2cb00fd2bae07885d480ff017c03f44398bce10e2573c359177d0cb62f7832c95c7228473f4adf80be055c037443986ae10e256dc03721d92b5e01a8fb891fb179447e42af8e520aba478c7bf11e12b4e452907e959722948144ac7916240ba561c8b12055295e52b8fc0865b0d9c1964abf915e35aa55dc7af216d2ade45a90da956715d47a74a3d8e4a44424eac7cf10ed268e04b8bf292eb1b647aa47738dba464a35bc7ef1e151a562f9908e8a670c0c86b448f8da23e3a21fc2c31ff90f462b58c248627071c84941cb815a43320a4c05f0022003c00989b681b3017c008800f002628c206bccc10135027e0568a3c813b188c5c7409b80be003c0098011154d026602f843e80ff00447a8407d86fa418a03dc3d110d5018e24686fa80c312842da405f80be14cc571809d156e01841b28ac280c314cc571805f013a2adc1b48ab306aa027c03081e31afd0186031853315c6017c04e8ab706be2aec17d835500f62b1c03e8975092a018439d8219013201fc57540998a662b8c03d8ac7013a2adc04f8acb00be0da4559860f01ad018606c80610de5018e2998ae300be027455b836915660d7c55d835501360264071848e80c3072c2998ae3013a2adc04f8acb00be1a540a48ad300c2018c6fa8dc30de22b7c56d87bb157e22cc4ea8e3d15d627e46478e7e839714cc571805f013a2adc1af8abb05f60d5406c806100c60c8437a83e11bea370c3dd409d80be0d5403d8ac7013a02640f4875504ad027e2998ae300be01ec563835f06d22aec55986031ba1017e03d8ac71346027c56186b715c61c8434a814915a601ec563874d15be22cc42089f9191e017c1898e08811f0dac03fc4170695017e571807b158e1cec56b814915a61d3456f88b300fa01fc57588010f8a017c5fd8acb1cfe29c456d8ae71aca386a02fc07b158e1cec3a68adf15d601fc03e880102922b4c45984f70dd6396c3b9805f15ce072c0478ada8d6f2b8c03d8ac70d6e2bac250814915a62fec565865b113a1a5406c86f3157e37d46e1884115be3c0456d46b7813e2b0c06c806100c61adc3798df51b860c4c3dd4bfb8b721dcc03d906f158d2b3e2008332957f036437986f71bea07a46f68ade813f01ec56380d9159e2b9c55f84a1013d2afe0a48ad30a662b8c45b8d5915761a5403d8ac701b21c843aa874d0e76210455b8adf15ae280416e81f91c8233cc1188abf03ae128437c4acf97f614ce03d85328d2b01ec5638acf0d29341e1b88d08959f052456985ef159e2aca55fc7851b86398c4064a5d895e283626d8bef13252696184883892b71cf486e49358332269247ec72f126a12bc6b946b789361ada047c787011d01ee03d86b7941a34d22c6c739096901ee24d807a8627359480b41cb81b22f64733405f87c240d40a48ad315b6017c73f8aca820b18142c6407b80f6018403180d90de637d46e187bb013f359437b83130b6901ee0a48ad301b21c8404f8acb0bbe041457186b70e961d4c39c8adf156e2b5c25788fd0df2078c03d85c10d6e3a3403e8061136a155460b911103962afc56d407b80fa01ec03f8a5c91fb05245698adf0b0e018403187851b862b6c3dd911112b6374c56189ed1172308a0e5c14915a6177c25785871326138c4f480d922222b6c3be87bd2062204a082c149013e2b2c39084d5107a041439e873715be341c37681cb15b6364457580d70c3623f48464d9181b201f403087ef0efa071c55fce5104f5072e55b814915a622cc56585df01b2026c04c807b03961e1c5738e3d13f22fdc6ac8abb10720d7c17e8301062e0c3c55f80fb0242371c6c84e7f8cb636ba0e5c14915a622cc0478ae7039627b469f8e3d90820d541b2836906be2b0c5598abb07c20bec87a4d078e42027c082873d156e1cdc56f814915a622cc56585df01b2018403186f90f0a370c56d87bb039627b469f91b88397052456985871016308c6df87bd15862bac80b88c10396221a082c09f159620f439084d501b22b5c6838adf0ebe38f40828c4722222b6c37c8dc38f0a) (q (ReplayFast.packedGroup 6 0x2e0c32d8b9ca5972e5432d8b7aa5932edc5bf865b17314b1e5d48b59172a2dec58b8ba115fa2b8c7d09200a58b2ef45c18baf173a2e9c83f8a3ca5872dfc5db8ba317564afc3e78e5ea5832edc5d18de517554afe5d184af16dd4af695d8bb7112e2e6295dc895115a2e7a95ccbb711322d7295bcb810cb62e6a95ac8af115a2d5a959c3a310d94ac636c8838a55f2c9c5998b31165e3a9459652ad8da626928dad1b5176a2ee44598b9ca5570f6c03752a99076408a953c83b17f54a9617e877d0f3e34e47dcd18f1f714a8e0c280ad01f54a862918622a53f04ac78b804ca53b1d3448b529b83d20dfc194509f93ba274253dc8d9213e29ea94cc6cd0bae17542b88486a52f065c351817702254a560fb87d30e0d4a4e33b867324ab004492a50b391c242ca948c41308e5460617e9180a51f43ac6d38628a51b486c193528b912222d44538b6319c22ef2944c83110560aec14b874f05e543e687c8b5f11322eea90ac4910a0214dc2454e5b80de484490a41dd83ba396a943c54524214a163f7888ea5071a1c3449120a50320e417f8301007d49fe41b8324a4fb12347194bd59c8226644058bd509b549ee2fc91aea4f317e48bb80c70b6215146d990a524ef079419440e78ba6175426480e71b2101160ce819f008945de06391769cc7398c22452758d9a1c7a939c6cd0e7a1c62938c8b506ca3ec2937c6890d0e01fa8f9c6cd23e549b6366873b210149ae01e8352a4d30c140404a458fda29127c7c5f51f1d499e0d984728d631ac49334be58e9212ec5f252678d5a16ba932c51f0ef5495e263803e85230a4492b4a338d9a28ca931c0f1082a0d4a927c4c9082a104c927526188160eca92fc8a7176d497615f8830a4b705740d952598a12122a92bc18f0aea0b3492ac00f002627da148c575031e0b34008423985220b5c11c525381de176a928c41501320bec1b584131b220d3a927c011248149363f987f11b21492e3f387e91b2149265b188b5176d491e419882b05460bca922c51f21ad490e17d836d1d7d490626384c9001e00fa91fc15f036148f6009800f002229a291dc2fb06da484a91cd1eb01361c442ed4e678f0e399a82ec3bf20b948de1ef81b29a8f17bc3988d472401409e3f687eb204d0bde12a8253053e0bda91ac2fb06da35aa919c06f094616ba918c369008621046b08110a45f0da40218957108148b614f82f4a457159426552298c3616c2913c60b222216c2912c1e30649488e0b385b4a44323b4443521f83d6462c37c4d479a8e210290ec421111d40be338902e8d4b24dc352521b86020bfc4fb52198c52188c0c486928faf0af417a47d58fae1f5290bc41b11110abe3e782aea42b030c1915213841a0d3a908c3df07ba01ba907c6250c4604f428b806ea41b0df41bd8048a41717dc2e94ef387b23bca3aec75d0c1a0dec428520986da0bec8c551ffa3fe2bcc1ad8aeea3ff0d9c1b08b24a1b31b2c86c86c099cb33948ff9204a40f18343ab8a16a40b21a44338651214909fe14d827ea40322e49004de58f9e37946c45203873209643be520185ba41ea8ffc7b321493e4638c8f910e3509d613a8010a3fb192453051fb8e3e1c6439d84caa3f31fec44451f7842608143af51f599da21b21e7c3cf079a01ba8f9c73b01ad47c61ed83d900dd453e45e914ea3df0c846f88326848f2354123517988160d2a0a9c29502a50a461489178a3db0d5c0f8869ca2bf09b41d8405f80be457a8c2c05f2309462e02f918aa323017c8c8424780be091a8a7c05f229d463602f918ca273017c89c50a580be429284dc05f2135409e02f902699db017c676500980be40227b9c05f1ee53fe602f8ff89feb017c7fa4c3780be30da67cc05f19f13f7e02f8fde9c5b017c7164f5980be3d6275ac05f1d690f8e02f83e29ea7017c7a94f4b80be3d2a1f2c05f07c93d2602f8f489a3f017c68f4f2980be3ca22c2c05f0b09004602f8010801f017c007401380be004a6d9c05f1b6532a602f8ca89a73017c69c4ce580be3392643c05f190d31d602f8c7499c3017c6704a7b80be29ea68ec05f1a3932ce02f8cb2997f017c65f4c0b80be302a622c05f18890b7e02f82de9863017c6184c3f80be30fa024c05f0091012e02f804a986b017c61a406f80be01ba5f6c05f17d9302602f8c089e5b0edc1d881871e5947ae02f807f001e004c008803f0e3937361bc8dcca3d3017c320863d00dd479e06391e582c216c28f1c3670bd22102715c5e51c5500261b780c7001104be486812f1231478636886d31411477e1538326a047017c00990229b63017c34186851b6147764448bbf06a5476e02f8db30f7547662a385490b69475e02f81e921ba1bdc2a3918aa3ab2edc1fd8b5ca3a7311c81c51d1965a07e45ca51cf85ba08dc4a88983157d47361fd83349d5f1f143928eaea3971b1436485410b3d472602f86751a66221c2128c350ba5463e02f918e8013017c87a83250012471e152816707d5471615482a70651186602f87450a0213f430c8048a387174c2ed860301e5470602f83db07b20e8c0378c0b0a2e189a812c05f002640925f9c05f069e1c6c5f98718a37f15bc8dcc62b18a2188c8dbc15b1ba146d68da88a711522e628dacb9b115a2eca8d9c8a711562d728d8c5d5235b029c079519388460ec4163888e9def063c77b5183895a) (ReplayFast.packedGroup 6 0x26427a871f21fa213c19e8419089a114c0089090867b20e419e818f26c210aa87ec8851106063c87e875f0f8e4e0471c82ff262b020c21550fd831e195c390874f215e497402690fd0856004400790d32046036499f832d137d4bae17f83011d510e860b992eb07414ae695c9314a6d705940b38326a6c71d7c3e3938108593c4e04493628f8f0db499943a18f8e05cc2d686ef0dc21514734842d26ba45741d082ff26d51f1e0b986410dc20ea49b78f130f8e20e4737862b1b4e15bc0458887118e10aa3e3c7c702e618fc2d684a10c6a15143af938126f54e1659f80d515e14e0e5d78b7317062e9c51e8bb4a703484494d537b87524e023e3c3a902e647a431f86350dde1b8439c8839270210643e38c7908b611449bd82aaa70323b4215937f859a221a789c1730dc24dbc31a8f1309ea15a441288869e2747a4320937f08323c4c3e3537f875210ac0458da70c564df671c8146a6f70bfc1415379918233829b7c42726dd4dde5cd8bb311722d7a6a3c3671a8d4dce9b99375a3662ecc4578b5ea6e72d845dc88b517694dc61b79332a6df1f1c9b6d0cb10714dae99b862aa6d3484419453678862239c92ec2cd24b94d969b28b9d114a2d829b2c899112e2d5a9b1c08b08694d8641c8e3925fb0bfc04152eb802e120427b50cb860a0c1c0425047973a17845c14f1391961fac85747c78752369c00784f7874218aa1d4c089030e369c31543a182b6061c0a3417389ee4bf40b986e126020e8424d8fc112863c4c9a880850f8e1d2c39c88010751250e4a18f138c4a28361d58700874340d41ec83db074201bc29c8780928722141d4c77d07521c023e4d18f064d05ce97e84f7091a1b84377930109363f0425084a3141a4bac24d84f709423f0497e86e12602123437784a3141a2acc0078a2502e64d823e3c00f226d05ce7e092fd0dc24c0427b848d0dde126c25084a3141a2acc866800f139600fc01789591286026432b83ed0e42220c442867f0cde1adc3be8a6909ea434c0a4825904f612bc2ef8285052e20c400d88ad0b0e136c4ca8993133224cc2aa8bef138e0e7c2e387c70f923ed4823817312bd283698087210c4a3c4c97c81470b6201a40aa85dd21961df4506936188624ba421a4a0d8f7a3c4c4e5803b007a00fc311851d18a2220435b87df14d205242cf801b095e1b1c869858714194bae43392eb26c13c4e789800ea6c3220c21852fda5fa1b8494783ab10714d7e98d935b9baa2752867c2dd115e1efc3c390cea6a3003c2b680dca687304c99b8622a5fb128c24d935126864bf437784f726b610d4041935da42237de1808df6a6b7128c9a186ef25d30bec9744055975a2dc45d28b1d17022c0c3e784af008601529a4cb6d16322e845be934915fd4d663b18398a6af2ebc59b8ba71f5a2c7a8cdcb4523362c2a9aac7ff01354d4e209867d2661497e92f8bbd1772226c5da515988ae4562261c5d50986174a9a8c4a109464a3c97e92f92686106437786e109ee4cec34188850cde026c27a921106524a6c96f83830ebd430659490c116214d3e5cc8b95172e2cb498d8b14a69b4844193530787362d2a95cd2b9260e22bc5b1534b895e3aba9a4c4af207d4d1e5dd8bad16e22e045d289d5095e37546cb534597621e1c5db5343a5fa1b8427b849b251e20e405880831cd210aa9a0cbfb107636c297ec0891b4e4bf299fc123067e04aa99ec08b08554b8697c92e1028d4cee41c86250c4602c499b53398f9e21f299bcda70902021299ad2570bad4cce17d8324a65b17cc9965329a652189a998c00f25534aa45fd532f91ba3222996c5d50ba63644261c0ef098600fa995c0c1010513ae2759324a6534be42d8530ba616415a993cda70c454c9623f84caa64702b407a5321975e1f3c5d352b5a56a2d744588b9889eb13d429f859c9deb3aa477a531f8e8e458a98ec00f00354c6e0fc8bfe99870bec661525fa4be2eec44a8bb2a5f302a497c5319976a2d8445c8b9ca57b4af45de8bb511422e7298bc06b00da0faa98acbbd176a228c5b044f789ee3f0400882c501321b4c37782ff03a94c4e5b98baf174e2e0c5da8b0526222cda92fc89324bd4c4606a9030a61f23a4427530d835a01ba985cfa115a54c26211842500214c1e44a92b8a60b37547d6530390f221dc96487c525954c0616682c50ef94bfe4708830a5fb063c0c38626a5f3055c0a344f7a55a13dc97c52fb97822dc45c085df17354be6044808b086a4bd636992f2a5cb4b4c5dd92e517794bce1828838a5e32ef45d78de5174d13de956808b011200543418beb0c4643ac2b5856f028e055c0ac886d25e213dc2d852f1891a1b4c2d892f325ea35d49788843110d4bc641c8305110e10ac46692f125f22ee45b98b83175e2e745d388fd8b0e23f297cc83b174a2dc45d68b81173628f497bc9cf1d4935d66ba871ea5eb1b4c41c8305110e232c21552f398a220e42fc83051a6d4bc65d9883b17694bbe852886ca5db474458a5221882e4882975ccb310d94ba690892e786d60c82972c8a9173d4b8e41d8bbaa5c3056419352df88ae114c41852d3a5ba4b4c5dc52dd912622745ce50f9870243d2849d0f92125406680c8baca5b7232436052d996e62e0c1578baea5af2eec96ac83b17794b4e44b8b9aa5a30bcc4738830a58b2dcc9628bb4a59f0e1c19052cd977a))) (q (q (ReplayFast.packedGroup 6 0x2cd43e08e311f422afa729d25f25aa20ec5a68bb516c22e0c58f8b73175e1f0471883650bca13d67298a1a86832d2c9d084f4823f50649fb8e710dc205cc08f84a106821d7c7a59136a453440c33585f324333ff4362513782520c14183913686831b840b983411e9703bc979803a8683507c7a5935521960d4a08fc6ef27ee506408f928f25f21f1a08fc6ef09464ba40b986e11ce24fdca0c84a10ebe047c1a0921925e602149eb80e3245148666d3921889d702b401d4341a83e4db49aa411f9ce205cc37086ef27ee506425084a30ebe508c08f866d25e602149eb80ad0c4e4eec2b5871f06824cca08fc8e50ebe497c3908da709d64d542cf8215023e49d42ee85ab0c161ef499180f50c4e0c1c32b834b064e0d541dd92d710ea286c5108d3f120621045a58b1d17663ab45af542382e61b8473893f7283212843af8d25283e4d54336933aa84332144f9541f9a4a0854041830706a53fee7fd8b4ea83b2d2c9a383f516bd506e5a283f516b150669fb80891b4e40f2a07c18d281d345e41d9415173a2e0c9cf89f90cb6345a9c3cb9b17664e1c5c0541787f62cea95bd2b71775505641d8841163e0d7c59b5413830a176aa08cb4b27424d1aa07c1850c4d50369e98874a81736bc5a4533f80224cfaa04d2890ef9457641d8ba69b2b36547188b4d22ba2d0aa03c1551cdd501697c90691da1500e513824b08e100a628e80289fdf3fbc5ae51f781b2433482b9254823f16c43658ffd023e02ec08b835123ee00f2a00c2fb06da0c829ffc4a324214ff60ac8e6ea7f70bfc18090fd27e54fe69138392a7ef1b8441c82ff060243f404293f381064aa29bec51d0cda188a7b2cbbf06a139c63708e7110da4fcc7b293f502b24df29fac6250c521a0c6d353f39ce221b443386e127ea21fc9f9877aa7eb39c4436862327e714e485253f1972a247c5b453ef96f636f457e53d196de2c0459992bf1d610a3e409828f101539c67388f650dc243f27b2c68501124c9a738c6e102e6128c738866f0c4a4f445f58f6527db003c09d93eba79a01ba9e8c66f27894f1e25783ef085d3d969e892a89ce34fac7b28beb0942128c370817310724fb447693ef0cfe21fc27593b10efa4f1c3af8301007a020c01c827b05d639c29f7c625250a4be49c0875ea7db222c44487f7268131b62578c6ca7d73d9437087df17d64ec441c8301226d4fa6505861a9ecb4a3c3708f64a7cf12bc50093e5982e40e27b2c83901623d9417f8a249ecb0bfc7b250c1967e2ca45a983ef21814f8e5938d4b165d4f864548bfaa03f058c80f4f7d9efa2b429efcb4b163a2e945d98b5f21c22cd29eecda727761a0c44653db813625d455353d98a2e42929ebc0a700754f563bd82c70f014f4e9e987c516663cd45a453d3968a3cd45974203840607529e8c7f72762020a9e7c08710014f363fb826b0ef94f2e0a08080a4d30c1c93453c7a78e4a129e4cfe500dd4f1e36a8f0d148e1a1443f86b70efa0b0c04d53c5911e4eec31153c383ca0c829e0c66b0ba54efe172846ca77b0bfc95853bb8ade369a9dcc29b064d4ede59d83fb16454ed60d490f2a767175c0538ea8a7631b7413a877ca75b04dc0a093ad00dd4ebe6ea8e309b2b2d8c5a98d9516ad4e9e31193a70c514eb67f28080a7572e0c5d38d4b16e54ea65be8b97272a33c29d3c18925f14e9657b85e515e94e8e6e88628a743100459a539f969a100459b539d969a2dcc5d38bb9166e2e0c5828401123e0d8460c8c10a7372d345d38baf166e1f3c5f153998c4e1b0c0be93289adb17cc6b65397969a0fd45b05395968e0fd45ad539385d220c29c8c00f028d4e3e9c787c50f822e829c7cba30f9e2eaa9c6c38306454dee905937b0bad4e2e16282bf05554e265da88b516c14e1e3e087871c294dee33e8d908753063c1d4536f8cfe4d8461a8886a6cf4d8c5ce8bb9116e2d82784c6830fea3c229b1d36316be22c45cd5363915222ac5ab53618cfe174a3e4c2fd0f914d7e3be87810a3a20029a9c18b1b214cfe9538a0889eb2eec5d68b1d174a2ecc9af8b34886b2cc43c38b32867b302c1ec8f5882e71b8448281730dc20cf49808435003213dc559818f002510d627a833d0dc24c047348434a2bb29c459f4435a1fa10d227ac33d0dc24c040b9915d09ee13d42d38e6921fa10ac96fc8c71a61457630e88850ef513d60b9863502e60cf427b91e90b5a128437093010a8a39a48ae84f50ebe4e0499f44f58dc20cf473493010dde1f7c3bd877d0a3a0a6c27a832925be4cfe87e842aa2bb39a439e87ef1e564a048b150fd90723cac180808089ef005c28f84f6867b126c19e509191a633827e8cfd121222e644518b56a12322844528b5c9fa32e7c5db88b916c5113644f889b16b90e8631d806e867b0e840c781730dde1b8431a84a10b5a169c19e844d0e723f443498f1306e24cca7e8c18f0cfa20e426685d7068a34dc216838f1fa2117494f444d867a05cc31a83a1031e1bbc2a2844d0d26022c78992e90861113619e844d02e618d431f85ad09420e8437785450cfa13d49b1818f26ce4d4c9ae915d05fe020c21a444d867a05cc31a83a1031e11343498e6d1e25113639b833d0742063c370867d01324d5416692810e3d0cf60b991e90b4e16b432084a10c6a0e840c786ef0dc21514316867f11062214341883909d6) (ReplayFast.packedGroup 6 0x4d74974921106520c842d580c72436440417f911d12fa272c4db898b14d228a44df8a0f095e10041ae88089a2f015439c874b0dc205cc68b8e0d25414e762cf80890ace4ca29cdcb5b16622e847bc8b18a5431bbc947903d274e4c449fe85b110920ca2706d3d50052383268bc05502e61b84377874b0e721d4473487530e420f4468b8da7011215b42b192a124164e6c2d5884906494e6e95c85b1235e03240d886c311d24b144278355267f4c649c78d95143628745108dd71ba6390448190c1269e466c957908b1e7e30447a35319969e2ea45db8b2116c6438459c53118dc220e268bd2b914bb38e47958a5c82e7015468b873902e5345e02a88bb1d6905ce02a86ef094605cc4638d16a3672cf45a291b316914a365b6931b161d345e6988383242216ac194417380aa1b8441c87530e9605cc11485a51a2d46ce59f8af116464c445a34f7196b20fbc5974d179cd238e417f8a5d931625f400d8a29146226dc8708a248b4b4ad498c4229918a44ca02ac0550c7e01542d385450dde1b8411487370e7616b431a85a514ba4e245b88bb31736161c5dd8b4b236a18b45af83f5267e2e6c97d8b811ee2299252ec5a504521cdc02a873b0c6a16b439e85a70a8a1bbc370872114ba46d48d9921125d24bec68b928c94bb18d439d87370c5a297499fd2eb107129768da92d710762e0c5da8b9d16e62d849cb865b1ee2376a2d2c2290e6e015431a85ad0a8a1bbc0b985a5271205cc02a82290e6e18d42d285450dde4d749de91308b4b23b444588890d0a1a0c3fd829b801e4cfa114c0550b4a08a431a92e48453169402a85a70a8a1bbc370848d0e4229743a6874f0b5a47a431a822916962e945dd8b1d27122d7c1fa939b25d60c9c14d8e69166a07e474e896d182e1c1c3de877d1b122eb29cdcb9b16e22eec97d8b81256e33c46398d4aa7134d749a682ff141108a631a91e904524b5c41d92eb23662d345d38b1f173a2dcc5b09397064e17ac1b2829b108227e46478e3113aa1ef43be8baea70f12946cb51b3a5d64d32114d2fb25ae20ec5d38b83163e2e745b984af0cb64eac4da89131332305c50184e10e1208a44204a5d8b4a01542d385450dde123439091b316962ee45d28bbb17661f14250875f16e216b431a8b9b0b0e29749c087c725d62d7c75d832514160f0451083551606240c5654a5d96e24bec52e8b80a367169402a85450dde12843af85ad0c6a4e0496b883b0f8e2e9c5da8b61173a2dcc9cb8b370bd60d6c5394f098f8a38c22d2c0550a8a05cc8d9864123d216948da939b26cd16960b980550b4e46cc250938925f6133c8f485ad0c82151431686ef0dc212349c38b4b16e22e945c084af0b4a1d3c58e8f09166a4e545af939ba4224e6a9cace9d27ca25b2784c00b107236c4182830701053a760fc8e9c8b4b2e945b884af17361c843af85a51766161c26d89931332311c4e38a3d0d524e045d68b5f1e12067c9fd8a0b16054e1e0b980550b4e46cc250938925f61b8439093870e9e4e529cdc2ef119611c423683811eb6002a9cac83b1cd22e9c5c18b1f166e2dcc9f39414a70f05cc02a85a7236612849c485ad0a8a1b842468721270e1d7a9c4d3611da615cc2665387a7024bec41d8e6916c22cdc71f835b269726643e84e3f974e2e0c5da8b9d1c7e2dca8d9c63500a9440e8d99388816f06f402180b69d2719ac3114e7184b22a5a02ac055023f128c97740559ce2123439093f72832047c3a687370e9e4d2c02a910325ca4b5c9b6848d00aa440c97292d710760abe9ab8dd52735015696b805525a60abca084055a5ae4e1c5a58bad16e22c745d28b351702504425787cf080222448498e9300aa0d742ee91af16054e1e96b883b226e2e9c5d787cf27394db65a58bad163a2e9459a87cf26ab3eb46ea8be2a6971b84734508b968e2ebc5cb8b5b16322b4c57f42af90762e745d38b8316e62ebc32d82ae80ab2eb45d28b8116e212bc6cb89d7190a015426d860b035e422a99dd3a5217617a45b251378c1646ba729c8791ca64e527a5c07f1b220d42729c7cf2835047ea0c93f71ce205cc08f84a11ca6440c4718f4b0946484489b9403280a4a3a89bd1031e96497c37786e10e424b5c89b8b4b175a2dc45dc8bb3166a2e6c2c392d58f824b5289bc4a326ba440c93d8c931ebe03cc42089f9191e3cf432b92a1188a1752881c66b0be64ca46d3856b0ba53d2e92f86ef0dc21c844728f4b0e7a4b5c9c79103226e48a45a58bad16e22ee45d98b351736161c96ac7871d6548a693d91ff1926210289bd38f226d440e88180c724513d2e472925f0e423d2c96a927b072647fc9148c93108227e46478f370cae4a8419285ab23614c8e3c3880ca26f28044fc8e41191e4e6c75d8877282e4aba729c4a124be1c8489b8e529f43484408c4e5389421c847298fa1175a2dc45dc938717753e8696b92fb24be345a729c4a10946394c37786e10e424c8c9ae8fa1141219b417f8da7274e4d32991d25f25ae20ec7d08b8316e6195c2f28f3d192250527d0c4a326ba3e8462292a185fe4cea7d0d21126523e849508563266e1b0c17f846906413cf679e940b168d4bce1dd80b5064d394e250925f0e42394c89bc73d25ae5044851c83b176a2e9c5c18b73273e4d2a7d0c6c121464ca2729ce531e97497c5a58bad163a2ee45dd8bb316be)) (q (ReplayFast.packedGroup 6 0x1da156c51f09161dec2b993a480ef4b5c03b925f00aa1c849c782ad11f6195ca0f8a1b143228746e989dd1c8251b45318aa5174a2ecc5dc8bad23c2518c6f2878701421da43b5880b0a9e149c23e850b03823dbaa36c6e30da61b4441d8a2501821f2431e85b491f723ec9f291e091f71b4c368883b27ca2892156c077271e497c1ca80550e421be40f4946d0cae507c50d8a19143a374c69f89dd1c8251bc5d28b1d17662ee45d6946320f21e1c77187690ed6202c156854f0a4e11f447d546f80ee015437c81e90ebe07ac92f8721210647a42da906b018e2f0c046546d80aa1be40f181eb00ee51bca368a0923d24b62a37c1e90ebe078c0f5938f24be1c84a3783ed10ee286c69f946d28ea02340639477a3d216d2a36c2fd028a51b460954758bba47a43128623027a01bc28a8537007e00e427f546f83c607ac17e9189107647a42da8a250c4a188c28a8adea87f2e945b88bb317722eb451e8ea5170219ac5cd52d98c4a188c09e851500dd46260a2822d18252f7e5ef80849cb70e0472d5023801e408a03bce5100ed44b618191889dcf1f8c8964637a6023b9a1d0c6370741382e1e885da946b004c6c88a3497cf14743f0877a80ef4b5c03b86570e9a01543908e0b25b22e945b88bad17021f3c48f8c17143a21d443e889125ca424c1f686350cda19c41e58be70b5e0514359943f20454b6632b915d10764b627afc6350b5d382e03b86570e9a1d3c02a87210cd64b9417e917719263d7c5d28b1d175a37940fc8b3528ce05140608e0a9ebf45dc32b808d13f2323c43a8f5f0f9e45727afc83b175d0236420883b163e0da45824077a5ae02343a6805500ee4f949a491e903d61be47af91e0a69316bc2da80c70c353d7e8f481eb0df2289e36886d3226101de3a6805527ca289c7af86250c4616d403b9348a7cb0bf400a814518260304a36863d25a307ac3e44f5f944e189431185b507a251bc37c81eb03c62b7c28a89b6944f0bf431e91e9231e07ac19386f90b524f9203bc08d25ca1d3402a917719261c8403b874f1ebe21045138b6d16322cc457f81f9245e075c37c86d10da6279c60980c10c7a1f22513c9f9191e280460b82fd011a4b943908d9713aa12941f68a27002a051460990e328d9289e02a9177011a1d3ca3786f903d647a431286230b6a04f476892d1063a0c7c51353e5a8ca175203bcc010da21b4c03b9253a4a651ba116d0e323d1076648a896103b1023602a863503fe304c31185af0b6a050c28485dd0c1617cc07a934925ae02d43a6874f0e4208b44488893174e2ebc58f8b7317062c143e784af06d2010c48f89d71abe32140465349a3c21be40f581e315be1454504422d85fa1a5c3a6874f100a1c849f2883b174e2c7c5b98b05045a0da4726422d9406357c4fc8c8f1402305c4cc80b528ea2b6454e8b6d16fa2c649a48aff0b7a12bc0218a4309c614b411689ab06d204440bb89150fb61c12a3ac9f9191e280460b89fb13ba0bf43e78d8913aa1db40f683ed04b20d4418d83b0a7cb3d7c41c88410da21b4c8868a01136e279c9f2898aa8e7146404254718a32004aa37d4650bb54b460f581e300de144428a853701064b42a36c62b0a76463ca35cd2b076e0b1413e535791264d5aa34d0af00dd519e8f0883880ef0f4403b803ea8cb1b44369803aa8c72e946cb8baca8c32afc72c8c22a8bf004c0a1862aa8bb161c5b2545b8fda223279fcf3f1ff551665a38b4f168a2cec70f8b22a16342c4037545796222dec6ee8b28a86f1f2417e8299286d2f663ef8bd8a8ab2db42f58b968bb300fc01d85d8a8a70bbc1e782aaa8a31d2c95e544f97522c845d88b6316722d3c98d8c191d394b0658d8ba3166607e49604e5d923e12bc72e544d85fa438aa25cb3d161e2dac5938e9d16a1512616382c30e3d511e4598b5c8247048c1c954458c2246baa21c67d0d02004a9bdc5f726f551061d882bb08d950fe1748470a87b4d945de8b9f11622d8aa17c8750f9e50ba729ce5310e950ee2268bbb24932ecc4518b5e889b11349245439a8722eec5af88a5173550e6a1c889f113a2d5aa1ccb9f116e2d8aa1bd18f076150d659a83fb16bd015624d805497932f24a19c35b06be2c32a18c5670aea20c2a17cb5b12a62cc2a16d03d00524f54009542ba0fe247aa14c8c31cf9288e5118992a84f497c33791b49cef20dc3108e769daf0c2476b54258c520e9c3c053f786124fdaa11c685061605148b99350a83f4e3c43a53938fda232c9c954198c46189429c813d00dd3b8e6d787c11dc5505636c89a4a81f0f64436540b84da0752a02cba3112a2ea22dfce3f0b7e4e0a899c891226646d2a01cbb50f822ef28ead1d516654ff65ac83fb165d4fee9f18b28a2bf01bc1e6915ea7ef09e41dc53e785fa0f2c87c531189461f22968c80325a1015602a82fd26214f9660b8faca5b719bc96d53a58ef64f5440053a1a81e03d2797c08b1e5d4da69d385b0a67f4c645de4a5d842a0d2a4dfd3d72329015602a863f023d05ce95f8b7e80ab01543a887530e721d2c37786e102e6128c4df85a70b5a29726a2c4011a8a2f8a962c7c50e1529763908a5d07064da252ec635257a23a468986ff109e0d5452e92a1220220e2950d2bd267e4b12706c2af1779345e9d3928f1b4e022497c49bf894601543a887530e721bbc0b98d170706) (ReplayFast.packedGroup 6 0x1b3c37c8239290a397c1f08e9383d6302c81a4e5f8f463d644f0c2a50f461b3c0f190a50a2e435a094ccaf0da24f5a08cc119290a02f4a4482fb195627841b681e9064a50041f490a519da190c37c86d10da64e9c9eb8511025232bc7e0809899570bec1b583e106421bb40f58c0b10d9278608c82fb290608e44d0c75f017a3d6485286431cbe219a31dc63b25f5142e4fd8a0113ba39043b4834197562e5c7d5880a823308e49c79485017a522439089e1174a2ecc5a58341175a2cd4200875517c62dc49a38a1b143228746e9893313ba3904a3187071dba411425484ad03fa04643c28ced1d661da432285870a123a4c5cd411983d22ecc5708aa514c61be441b91e10142001c4d0850b0ed21e2c097839b077604647ac49e18472521405e94890e423ab42c581e90df220dc4f0837f195527869c789e1143634fc7ac90a50c86219c475948f0b5e47fc851c5dd10813d664368f590c7223aa756c239017a52243af858b0c7e219c43683e11cbf420c4754c6d96922f8c59949e19d7651622c5cced0f720cea297c9e1143908e605e94890f5a01dc11c86cf05671be40f581e31816435c9ec9034847302f409287ad00ee32fc3a6874f29121c8411c852f056618fc43685b506365232159c2b30b1514be31f886d0b6a429418f80c1274e145437c86d3136d0ace15987cf16322cc45ad945528663a745fc884085673aec50d8dd71ba634fca25891f28ae18fc9144239817a04943d68077197e1d343a7872114c62a945708ba516962c745b88b5f175a2e6ca0e83f50f9e275450d8a1f144225446eb8dd31b76240c74e94631b1241e459a84a903da0bec636948d0566361ca3383550cae2c0c05080431596067c0038239077e14bc4864c6da6ae4bea2c5d19b1baa5162092c7ad0c723fa205ed2d72912428c72f80bd05f60db47fa40e38c56056c80440bda14652146368b4b177204945d9925f163a162c5108903017a0d541b58b5f07823ab205ec58b1442240c8518c6d024a497ca428b4b05f62c7472f86cf1766522451782ad137e07ac0f190d71412145c03780bd02760c8c05983bb07be038c5af8b0305ba0fd41b184428b17428c72f86cf18da049492f948516960bec5d28bb30f8a21dc71883ed16be0dac517858b0695397e8518c6d174a04945d987c51772521492f8721175a1e1c72f875516e250fc0f482fb06da1f1c19083bb2822274447789dd10be1da43168509274d504651e82b31701397e0928c6d17662ee45d68787174a428c3e28ae114c6497ca4487210ebe2c74841949517362c0ca088b81256e4d7c5388eb71bca397c50d82d303e623cc63085c3019e2b6aa08ce690bea2f448f050a398da04945d9948524be522439090a30eaa07a4a0886cf1fba1be419d9008a8232dc45a58ba50f8a2cd45f18a1d1c8228644ee8bb9175a5044752878717361da428486351d25428e6368b35174a04945d987c50e4252145a5925f17c6286c6e98ddd163931b6a42812524be522439090a305f620eca4c875503d21f1c1b68b730182031c7fa8b0518da39341b38b6125d218f49d3853d0a2a1be43698a2498db2e9c5da87c5140231b4a458c170cd60acaa4cc83b024a428c92f94890e421d7c8418b9d292a524ca4594978d9e39a2a4ac60f1799524e58285ef0119522e5d38bb50f8a28044fc8c17191e1c14a0f84a50cae522c96653578bba39a431d935725321b4436980ef1de93fd60f486cf1fea1be2a48c0e300754d7e2ee8bcd155526fe17d86f9064a1b4436989be856739a41599252a147049492f948529121c8441d8ba7169a2ed459b87c517c6286c6e98d3f0e0e07e458f875521462dcc8bb8b0506c23932517c6ed0f4a462a2adc0c3065105b60b6855b13da374c6cb458b945e162c107935ea6db176c27885d4a6af19ac31d4c6d974e2dcc5da8b830f8a31b231dc5dd0ba63eec2ea83d11926188c315863b1ba10496a4481250f361b3c37c81eb290a078c86b8517067601ba56bce39136d14b671c8a2886770324a3b423d847a26b419d417782ee14b22c5c1cd145d0496a428ad725ca424c09292d68a5b05c4089433b89c2138c296858a824b1d3c390812517720cec58f8ba726ae2cdc9cf89d906be07e47bb41258e9e1c84449812506770daca46412596962c745d68ba5166a3eb40fc840113b225c4199833b06aa0d740658b03035e049256bd2d7290a1d343a7872115ae2e9c5dc8baf16e60abc9b6948ca91f18d489b536d86aa0dac1b79397160a27546488e4c95af52143a6874f0e424db441d8b7116962e945d687cf163a2b845318721291a39a41aa836b06de47845af8b03014238c41e083f5143628846e9890328c6362422284ad0952065456b548d85f639a436886d30dc626fc93f548ba4a639a29b6c83b26d952263758054a90f21e443a91d50f8a4ff2a42c2fd00ee520e36f8838a9034e3c43b547f853a0ec2a1fc65724be2ecc5dd8bad1b5e286c50e8dd31c8250faa3ec9dd0ed149861819260a8f747a48755435a86a2eeaa3cd1e90c494fce005874d0da61b4441b866f0cfe4fcc0a290e328e747a49a453f38d0a1a0c9f95351a6a2304a5f4d47317d151d63418f50a8df2dcc2578b82a8db14643154f6f8fd620c219ec33d10cd01de03b863f12f53a0e741887498cf0c2c63348fb92f607ac60540779ca2)))) (q (q (q (ReplayFast.packedGroup 6 0x195c5a5874f163a1c848849395166a0a040f6854d8e120b3e4eb89131a950a061678e69106e1b4c37191e1050203049dc40dfa98e2e92005c07711fe1f445d2807716961d345b8874f163a037c31d8b350a9a4d4c5c084af272a2d7c49490230836002a494c7ed083222322a6c7d100ee037c31d8b35174a2d2c3a68b710e9e2c74465854d16be2e04334c4af272918ee31d800b0852408a31dc427001515363e88b4b177201dc4658b5f0782206c06f8ba529124aa45d6874f163a1c8476983ed284652f43169023084e2cd474e896912da23bc4998c1710be0e643b18ddc81bf01dca3a80770fd6153404580890fa22ee45d2948916961d345b8874f163a23244658b5f01be2e04257863b272a2cd231dc8c90112002ca1186410c7620e48658e6f28d918ee3a686e323c203042d993710c35037e5af8b9b16962dc443885b91da60fb4a11842b0c5a0cac31d8fbd1606067c1b18ac30086260c4c3892d1b76045408986a3252e028c33480df12522702954c74d0d9e1f7c3cd91530df2223476988c928e51f463e892a90f6b01dc342868327e601dc3da8e7d26614fce03b87b52912220c9f98904a5532f9c3e84c1d884a4aac0404be780ee366c5f388bd06792f9e03b8be7291224149f98c1d27ca108c21292a89b371ec4654813d28f1307603b8be70da21b4c9f2808497cf1b3c3ef879b0efa09c49454a398d9e2f9a3e8c0770fa223fe3d68d9b1b3a0f9c60547d180ee23fc3a6874f0e421f421f2c6cf0fbe1e6c1f294af0efa4ec4a0490af272609ea3e8c66f0cfe2f0434286830cae20ec5d38b1f16e62fec5c184af0fda307451c8b3720720d7c60b87d0a21319bc33f86cf0fbe2a8c9a44c1d97822c7c5b08365108227e42aa93aa91ff1d34a44807711fe1eb409288bd2996366c6ce8c1d1816190c32282a1054a167437c88310da21fb400594c50a46442247fc07711fe002a9c8c6250d8e05560be8155272152fe31a81ff0b6a1b1c0be92f8a8e707aca3952f38a7618aa8a9c7df0f36454a47fc07725e64d4c1f6874d0e9e20ec5d38b1f16e62e0c25794bf166e07e41af88ff20714bce03b88cb11920fb43a6874f29121c84a1191e90c7a20ec5d38b61169a2c7c5b98b9d06ca17ac42089f9140628145fb8d5f12063a7459b92f3160a002617d8008a5e7067c0218445022a07ac17d92f2a84718942da818725f10a0e3698282a2a71b3c980914f8efa0c4c37c47b5917a453c60587b522a549966d887ed08464994a11830b0459527628e949ca99722f4a5654c99a722f9aa63ce9d16695306214842728ea408a522c419148950ce56a943315894d4e33f9353298108b630f822ca9772d845ce8b37170652ec5825353a9564db4a3a800b0fda4d4aa62d3910026367aa61d4710a45530633f94ab28ea002c3f694bd146952fea3a888700161fb42148bfaa97b19fc0c581871c1618aaa5dc19f14b152e605380f482ef05dca5bc0430345382e9b68e0aa96b06b436354b38846161404154b18c4a4be42da54afa95a1a0c2ce43e580d601b41f254ad8fbe221aa16c6db0a3e50b219dc069067552ae33f888687cb0f940374ef188361a1444643e58a2e3bc203dc07b07c952a69d385b495cf286c6eb8ae6931326244ea4c0997da1914604886aa94f09c463354a5828a0212a51c51f0105528615282a104993bfe09e8eff1f71134e288851509a5527e2d084fe9fb33f6485b549d95164a2aa4dd1c523d152665ce85ef16094a1e3019177250e124c9755287a2ee520c94390f8a91b09e40ea4f09976a2d847848b4ca91705740af8322a90b235c43784750356321aa41c60f235d1dce3cf8772a8170c24a054fe1831e3f821d9c2c50765519e13483b0a8c7142412c876ca1a7004c86954599a721f8c7b4545596ca196c5b45087860a421a932c58524ca28243d08d390a3e47a4874543f8c6a17cc2d75433812e024456484af09c550761c28b02a8230f4c0f282fd06414f660428522a48b006436d924483b7076c13782aaa6af0e2c0d78474a3131b6c28f8a8a8ee7145c3b94f0186164624780800e9f730bf47dc806ea68f429443552658b0a282436d92648b0b1b741848584a5570c2c8c444b38fb212cc382528ba3d2483a851c2fd231e428a924c79f0a2e165c24e863d0a9548a60498095089140960079024a413428c77992aaa1470ecc1d8813d21452a3e36d8a8ea14709c40374f5f806e00d438443c58a2e152a16bc2d707893d663038f5e9dbb23544374ead82fa05540d84e938b3617ec3604e678c6a452a655c0cb0225268607784b9007d162e7338a1c847349441a6411980da487a05ed209262e500203bc0bd02322eec03b8891251633845db8125287101de05e948900ee02f411c948907c2162c94d837f03d20c8441b8e5f0df1162e08c80bd047232ac59c8ba9176232fc5db87bf17761c843af8b211bba0d7c60b8a012146419203bc6cf0f4601dc1594239823208e405e9489134207a42c58f590df2429436886d30c8634144fb4e5f819233b24d0c0bd2912162c4d0823982322eec05e87ad00ee08e24f0c9e11d2508e65d4874f16422d8c5a783650e421d345ba8125173e17ac42089f917ee3a7459c87ad291218fc4368239137e113618f85b484730c6c2da4119817a04644488ce12872049422692488233522405e81190f46) (ReplayFast.packedGroup 6 0x13c45d98ba529122eb411f81970eaa2dc4762943f1736161c6cf93b9078a1ff46128bbf058244fa8dbc3c518493b165dc8787174a1efc5c0891f13a2374c4ee89ed0ed23a942848b9b050318d43114197801605ec5d984f1175a08fc5dc878729122e9403b87210ebe2c7414093b91d8a0f149b6819723c244242848f3b13be374c734931b1669442631191b70c553b1658e8bb3175a2ee43c38ba50f7e2d2c5c094b10c5a18f48f482f916be52540f592e916062cd406a835d03f228b498d42f9878236e4762885e850305ec58e800b0ebe13c411f948900ee1c8417c91091f1e0a02884cbad174a2ecc5c0908313822cd40fc931b13b225c4a4a8b03208b03541ae833685f32ee49ef9083138108fe27894890016494c0bd8077001613c4a5e8b9b17660be43aa8b710b0e08849bc8b5f174a2eb43df8ae114c61c84a36823f17024bec48f84af13a2275c6e98933190a36ec4f684e31016411414780450f0a1aa4316862510da04b41dd930685f3002c278948924a605ec58e800b00ee4de45af84f116962eb4a448bb30e424424a0482f9296144265d28b3501be306498d44f182f6522403b94d1061a2fac31286230a2e13c43fb9023028204dca6644f1801644243af948909e15346a4491e9299f07ac7ee5109a9124422a66ca0900de07847ee5493861a4f2c312546d87da223a4edc9db13d14e2e20c841b20454d863dc81e10df1121e6058861056707ac37c417b82f6002c1599489090e494e9dc94c6a3872d245858db91675391e2b78522890f01dc2438e469d4316d419d8ced1cf734444364e47a912382ea11888e90cb2d745998e9d1635180e0f487c6890f002c0bd82b300ee4de4a448c0b0f72121c17c83e703d61be441b86d10da6380c447832707263a8405c808085f3302c3dc86450c864de4a049493110e531417c886527e60a0c8658e46890f302c3dc948903ce1be4443888f10ca4e2c141824b1c0508fe03b93791da651b411f86250c464be470584871ba21ed40e58159238621b41e886ed26c2046c194423f80ee51b476993790c86191411f875f26da374431584870f6a180a243ced3292603bc1a29471183e00ea11fc88710ca21843218c0b1da64de4a44875503ce1be473d938b106e1b4c24392530506130c125823f0b9e0d3aa63c63f296152f631c88bf1c5952be612888aa3874db46e880ad00d6470c25c8522a67b2dec3df8b7e9cf7302c4438ed328da218475047b581124cf2301d36d0f6a180c73d80f2a927109c447546da97a3b4aa04c429111d4fce04480170a32051c31542b382f61e8c367948905654fb681a8625054a056403753b19e5602021f1c8c107c54e6e28b877a9d434e2c2154d039d424e6a0bdcd0302f6522400593b1277246fa9f4c5730ade122c04253b98112021c3fe53b182f6522403b900b111d46fe31a94b0a01718d4a114d0382f6002c2bf4adb919a45023e8c3a1205e188a2bfd489210644243af43c58ae646fa0cbc0ad1cf618ac29d862482f70f1400593b1032e1ff4043857f0ebe1ef4a4480770e4252c431e87d102f6148c368883b174e2e7458f8b830bc25254734808d1a062cda0cbc00b0afe1d7c9d883c50f7a01dc04485730ade46e40bdd4890e4252c4315862d0c8204b497c81470b6602842ee860f011a28045018d3f182e36ec41d8bb514ce2b945d38b9d163e2ebc5c18b051bf64a5483c8adb0cba402c069819702f515fe1e2800b27624ee43fe82c10596021c612875529121c84a5891e903ce44fc5e0883b176a2e9c5ce8b7317064e0c2c384af13ae305c6428a0109c62104020857ea27f01dca4494b10c7a47a43208755111623b49f48487107239bc31583d10a46382c9b08017227d121e36884870a4646e29f4cfbd06e6012c0d994a108d54ee61e2857300ee15bc8dc80890eaa5224a58862b0c8247a497c8e6f03ce4fa42d953b1878a01dc3fb87f50d9e5224071883b21fa2fea071c0e30f4e3f74954c29917f9038e28f830d01c64912884d10923d251e42da86230a2e2b7a884c1e71fb90f16a44800b00ee1c844e0883b166e2ed45d38b9d078a2ebc8848755163e4c6c60b8a01292a524a884c00b10762ed45ce8b730b0e17ac3af83c5175e2e9c03b89c1166e52243908d9f17064e0c25789d7182e244c50093491d62210431e8b0506b6031c9c08b609b3f1efca44800b00ee1c844438ed311da116c22894bd2846106432091e903ce0a0c3c286df101620e44f58e6f13ba18ac2848f3a878b522400583c50ebe13c63678be709e252c21e2c00b29121d546cf85a3221213443678be70c4a0f14a584e03906e380a8a7c6cf229d4a5e9d893ed01053fd61bf8ff4a21301dc443828111d9367e367808b0a3a2a2c3c1827b03a620e2278cbe71a7a189427d84f107892f9e32091e920123f7414c877c878b04dc8048a93078a4eb2140ced3050252f420c936d14692a2e28e8a8a9383488444742839fba1be414182aa904f222c16694bd26da30d48df8d908fa318f432085f50f6b4db49b08dd10972367a31dc41908362fea167c2eb08d50a0620c94bd1b21002e00587b517ce002e3a687d116e22e9403b800b0cfe2e042578db10fda19bc97d86570e9e2c74a4482810c762cd416790388c775304444428191962d7c44188270e9a2dc433f8b81095e36c43f6866f25f6)) (q (ReplayFast.packedGroup 6 0x32ca82ac8ad20a93b6e3688eda85f322bc17c43e594720f9277fceff00dd3c060a28f009b2b21c46ca49438d9e250a232c36b08c924c62ef8930a58300e4960530b912e4c2a8e7c357239d3f7e3048fde937f1b344df41d9812a07626f1c56f1bc54a7e2069440a4730bf4a355133a266497a022c01f008935d636c8d74a4631cd4918522f8be248ba881cd912471418e831929e9b7f22846df4ff98c1e3fe25f3c6cf17cd121e2438eb48c7718ec881545380da514aa1bc06d286d345e2d68d16a2df00648b751b98cfe46e2a2cc06928b152ce3fb94b295b719ec56d50d18dfa43428edc5f3278113de27b830c9b4b1b646d250338a92476a7abc6d31ead117622e90329ea708547a94f298dba3ca279fc3951e7d24a64658928a6c31b4c9b04d9f8c7e16ba278cd9f09e1330e1b58cc2a67720f499d52938cea4a4a912c2ff244911ee294847a95771b3455d540782fa501a148c88505214146240905080bf0aa402f54eb8126025422550018f464002a74c1fd0e0d539e32d8ed894731e6c51c49e18d9e1e8c4f086f4a89f2ea4a278727164153964318efb21494fbe9f78b2ea9c7079412949a18c0217544d085d2a9c318144285305976e2e8c9c79304a9bf20d4787859ca37f2d8c5cf8b071ff62ce459091bf158517662ea86cf0f3620e437a80af0392176276dc6f31db6122a232c1e92802119412b54dda9ba1cb43928b1aa9bb2dbc3938b0ea9b746340f4825704a60b9410f54d9966e3a7458f54d7965a3a7458a54d591be12d2a69c1e9280153463938ddca31b078c8c654cd918e21326f3c6171bcd265e1f7819f01aa0d646c1896f1bae357c4c18113240211240208b1f05a2265aa5fd3d528db0c4c3c05461827602ca9f9c38920c54f3e3da888ea73b20e40e486f4a733230c44580e3109a30cc3f589bd030e0ea4312862b0a76148c3688839267f0c3c37b5319958634be6978d8386b2360a95fd2b9267d494e0bf81b0a43f07e48784f99a87e2e620bdc2a500dd055e2a485411069038e0bd80e31d6a18fc42185b10c4a16bc0ab805517da345a70acb9511722d6256bc0171c8e18aa400cbef13d2204a08cd48915ad038e0bd81192912511c5ca8fa9174e494c5d188ad0ea62c5c4008b450e42038c5d0878715ae2cbc70a946116b13ace72c8abe9c2b231c1c1888b284618f48f481eb28d92b5e3a98371137e39a2071d4cb01c61b3c56b480182f60464a449447172a3ea47cc875324a62e9ca028ba9168a2e8c390880117424e3c3c38e151d662dec597916706e20bec4df863d243e47a2400d4890676494c40052a1a73a4e62946c2c9043d42de5da87c517790c5604493ce823305eca448315297e0c54a44811902f6494c8f481eb1fba42dc4228383274142de8f4948902f607ac7ee863d0ea20c548db94cb288e0cec3a9811924a61c848e2946d01821694a4f86d127e61be42688785091e142470690b728122eba85bcf3b0f7e277c0cbcdd3032e515a706cb4916fe2c6c5b792bf16664e545ae431582f65224a23833b0ea61d4408c92530e4246dc400831506aa0e0c1c492a0862b494ca44833b02f61d448db88010e4204643a99447257a42dc8688e0d29964a3468285af0b6a189431194232962210c3088ed10a1202043688839062a0c5c23786f926323654a0487851432277479d528d82f6532c929948906761d448db88010e4204643a99447257a42dc8688e0d0c7a47a40f591c5018216a442788e92422527c70193f30df213443c2848f0a12533479d89df13ba374c4f5934f255e3a9494654cd97622db45be8e15172d532e369868ea38b07ac93f91c50df12006a449009100152fe2d794231086222aa4fc081010a020ca62546d9ae248442d48328a743222c44387b518494b0601f8085293d43469c787bf176142de96492c0823305ec1b882fb29121d4c19d89bf023247a403791671a0a16bc4218611216e0fac19081e3232a00ec28a93a0a16f0bec1b8811923d216bc3088d0522ce0cec03790d103c61be429e90b6a1a30bec1b8919521a203d24dfc6e30dbe26fa868c2fb010e105410c90d0a88f18d430485aea87f2c5459690e116ad4c76008931ca813340c5a3530597562c6c599930518d943be8778704a29f312c67b81ed07da4d6c5ff48018d9e1be415681eb03c6435c28e88011c72020a400c801229d4db64638cc8a60f075c05a9332a4a71d2c0bd515b93b20d7406a915aa37f34bc74e51b78bee19a2498c4af126119a633485d4a27f067c08a50b79f0a4ba431e86272742051c0c38cf6a017005c07946698ba60f44884457f970a1f3c5be41979bae374c0cb43e3969a2dcc58f8b610cd22cda0cbc91f289505ee03b817b1122065c2bf83e30c7242da1f1d4cb20162ecc5cd88b907c62d7a805d4cb1b3e0f8c278457f832e05ec805857f236918ee20c841b0c7600440078013114e006a805c19702f62244a5680769d8b2244446936712523bc431d8011001e004c50788a9204538b631f8e2c9b3f22d445b8b9889e3511c5ab4197832e05ec4488eb48507221c8db888a832f065c3a6807702f6065c4489353291213c49b3892926920cec31e91e919520bbc14144f1878a2074a5f4283a42207ac14143c5a016223211fd3b91de1065e0bd91b502f6224403b9489201646fc9dc888c82f701dc390800b02f6) (ReplayFast.packedGroup 6 0x57c7ad5267a6f6572c84b88c71eee106404182291116222433f82c129ea1344424c4b5091e522430e85b50b5e407c4249266a9eb183496f4f77a04a004c86f81490ffa448400d89e724f222240fc835d13b20fb47bb537bab96425c4639475240e53d47678011204a3644009800f29da437c01f937b14d256f40a48d5d22b628a26aec41706ee35728adc4af22b556f639f95bca2b740e40fc915aab97231c3429140a2931fcc8a455c98996564a75fc20d06f62fcc75f55c7967a2d243998b0aab8b565c2429592ab871fcc3c155c1807e00f4041959f0e3a1b543ff55bf810e0bf4a8e55bd8fca47aa4bac0190022132c3fd8974ab770e2454d55b98ff6020c25d8f22ab6f522c0da55b5884640a232cc8dd0cb156ce043808106165472170c2e100213b8e44a8ee2ab632d841fd8b36ab5f15c42ba8716aa3b54741dc55ad85820af438c55ab85860b1c38c55a98d561ab442555a7828637d2ad2c2710f421df2ad1cb6f0f822db2632c14518ca304a979c26d076d31969798c649f632d8c7d88b20ab43564c04c8c350e3114be3b4852f10ed567e01e803f0e35567625f8618ab37004c0089564a2df12ec8b75003a0062e7aac0d5812341564e38d8bbf0e2d30e63a384cb1872564aaccc6cd1209565e2b7856b0e2d565638c85730e35564e265803d0e350eae31581450756562441c53e98ade4ab431581452b124fa2abed5911b2255f2ac8c37b1ad5563e2b584fc8ee74ae43b9547f85fa463ca3f87baaae31c9c6dc4dd5a5722e9c5de8bb516c22c7c59b8baf2ae2375493c558d8da2562e3698082ab131b443698084996b0c2c65a558783f21f147ff55858b2a19b441982ef08b20e843635583813e0ee2ac0cc1304e609a496c8082aaff04f431253bf871a4efaabec30306f636ac04c834caaf755cc379853d00dd427e84f8768aaf30e8490755778e4a550aabac6d1120949ae956830318021b44a32926aaae71bdc15386f2aae34e3c601443997062e9c5b98b05163e10e459b556f83d60c9aab6c41111154fde0448c15084a4fdc9dc556b8da239a2a91c2e90826548aab4ca5b153a2b644af55678a921eeaab2c03f0076176a767c38d11ba3b3a7a5c4311e95558e1048254aac307e4586555f9bb23cda8dfd1bf169d535e5a194d716ad53665a694d916c10ece1d983b6aabb20d441582c105e54d6e5d38b61163e2dcc9908baf166e1cb46ee83fb26b555160788d90a0830c24820553ba85e4ff443c44bd8ba61754a9d84bd2a89556e2e985d507a254e2a1fc1ed1ffd505e65486f2a7a71414281853f0b41470e8e1880b0b0e50fc5ce4eb9866a3e54a0b487ba7a63ae49db887aa9c30e44a7055598096555e3a99555870e094aaa9c3911e2d011602286a6aa9f553c625411986e20462aa8cb3d22fa2c2aaa7c09919ed553603f82f6a9bb53745d18b170e662daaaa5c3fb1ffd55261c38bd2aa8f0dec5e95545839637d63158df50c4932ae65585da9ad70c0c20e8d6aaa874d6c6cb554190da152c8f8483f8d4e20fc76c553f8ad618aaa9ec51523e119163228c0b19da3bf2a9dc5d30baa1214a9cc1cb0c5532762e983d10c4530260748c9c867b302419e5525807600f41a7552388e611b40af81b2a94f147431452cfa852230ca3a951524794a960f492ce9dff230c74b4773aa4a2ea213cc2fd0dba09e477f92a50fc200440a183b70ee6463a886d43d10e93bfe3f182772549346e17e83d71dfe529c779803d0106020401d8d1a9dff302c4bd87a91dfd30763428c1c94631b4c368910d0036279c512898b1462548c4db553580d654d2a9bcbb516e638445d7553580d21eeaa91c7bf0f0e548aa99ce1116a1523636782fd03c65232a98c6cf180154be03481eb187d54b68c7806f027a48e2a95c4af207154a63968f9eaa4f165c280552596c62ef45db8bb116722c849a2902d2a471c9c93c89cf1b7154861c482fd231e464419181eb018601ba47dc6cf0f4623eca8fc6f900aa1bd28bdc72522f5272603f80131b22448489689c8aa3b438c13e42d587ee0b5422444b189621c12799c4af1e65546e5b6872d163154665809429118651d4a8a90deaa2f1d2c82655158d0a544e212888aaa23203472c844aaa1f06643534dab860636aa708c7bf0b0e28f43928e10a1e300dc019803521e154365fd94b3884a4fda8b9d4b3061605148b953f782864fdc0438685183a517e28f945ea9671fdc13b94b30db6542e28f8782aa1321e443a83ed0f7a161276fc7571dbd541e3ab88db0c26166c429918521c934263098d08a9e3232ca8394751b624e2ca7855079196222ca3a938a84a707a48c6825704a60af410f4a59833e0d646c1896714b14136367904caa0b374ca2b550393763af208cc11910a154065869279164953f6a7e94ff9b2201fc62554fd884e53caa7dc3e3170553e60f68e00a9ef1c9448f4e9f90663a7c4164cc188323302a7ac41929e7230ca78c7ed111153be5938f79161d53b600780130022272aa60c39117a551ae1508830a883150c2d0531b854a1bea981d4c111153f7e43893029b2b4d946ca4ea191a23f7a4dfc6e1137d121e2438ea0808b024c0224d479166351a918c5f1246148be39a922e9ff31cec7fc52798e4e4c6a868c38524f140b640290d09a3f0c1c8164cff9d6a347a63fc8d518fd29ee46c8a7b19fe))) (q (q (ReplayFast.packedGroup 6 0xfaa27ec16f08420c0c27e8145255608b49478d0489fb108493541a58d061a14009416f82de0eac46181a50cfe17dc62093f709fa307441384bc983b069433f85f7104e556a27ed173208230bc6c841a582de0eac46188c5034a18343a884a1210213f43419589028a18ac6bf958e834b05bc72881a494631844aa941a582de4ab41d588c3117622440af82fd104e20e402586d12aae307451880f9034930be34187f50a3a527431586db2949265e0078013007105760da815d23c9065e70e8f6082df209c0cb80e302de17dc8db84bd0a5b1b3c840416f832e038c1d588c311762314448815f02de2d345da8b61173a2cdc5828b830bc6265a0b7c16f0c1a065c07183ab118623140af904f094213f4840863d0b6602243da86cf2b124be456b888e82df057c025816f2aae3dda0b7c3ab118a230c892804b1122057caab94cb1ef605bc3678e39185e009c2688a930a5a262c870897c985f1b3c71c94cb0f6a1344549909682df44947bd8f2128121efc61783c102dd065e413819698f702ec2d948278c2246bc0638389293618441c48bcd00aa21420cbc3ab10fe19fc32b88c3118a057c0cb86cf1546413c025882716b22d745798b5716a62c945a885e3095e3d844da89991e66555c58648278756224446288bb1186195c33f887f032e1b3c551904f104e2d345da8b9d166e2c145c18b73033e178c6c1858722ca1a9a413c3ab118a19fc43f81970d9e2a8c8278827172a2de45968b4315f62da41f78359085f12bc217482787562314461867f224a224432b887f032e1b3c551904f104e0eac46288c30cfe44940af88910cae21fc0cb86cf1546413c1e0804b18f62bf45778f792aae2bb263dcc7b1b860d644c18dd71b06555c8604c7b833e2c9c59485870bce1a9c4e288f327f5209e59f8b4516462cf44138af089fb183482784a1210218f449385a109f9065e0af83ab1122231445d88c30cae19fc3418197135e55620cbc04921ca46cc989819718f6340c3df8f7b16b143963068751209e439431e85a0a24b2c045998b9916fe2d24885cd2f1b853dee57e8b1716f62d145978d2f157d209e2f1819f095e161c7b083e59c3a1a9a1d5d5490756525c1f24801895e161c40043e5875639441f286090cde038c42543e59d6a057c1f285a5104e0eac7959159224a442c8c28f7b0091209e7e1867f110e17dc4138668a2b3222c44480270d0a1fdc5fd80d90292003c8128013219a4484870801aa24b0eac79583e502be1ed4885860d1096038c342888508560b1489285af0b62126c9955125a3d218f430e8aa30b421dfc41b892709fe017c1538446a217057c3da83ab1e5613443678a931c72425e87e93149ae32a3c682808287cb0eac72883ab137a19bc342920707c930be59f8b2316162cf44e4d15b15e10eae4e486831116221c2b783ab185d32d61c3941090932d744248b5a985f2724341815f28ea4e840718e18939f273c8be49c9985e32d43fe8887111252ac32b86850026003c008923d13ce425c6b889c90292004c00780110036437c06a90310a32272a84bc15f1b220264625842a996b425c6b88cb4a12f4d4c7e14cb5a40e30bc65a91a3212e222c44486570d0a1ef40a490df29da48f481285e72a51425e21494fc996b481c4028c2f196a54544e492cf2a320524a76915b1dfe409265aceff02be30bc65a92072216222c3429096a21710ac4429398a12f052486f94ed247a44847ccd15b204932d661988890d0a10aa617ccb5185e481c3f694f3057e1d2c74f45379d3e20c402a859d0b6a14dc9d34f7796b22bcc5a98b51161a456c5924f65972a22c45ac4f47a9f62e9a711c6e500a932d631a94470cde4c9a617ccb5110e2224a558d710cae0fb421184271d6a057c2d28519262646ccaac8c7b032e30bc68187870f7e4cf44248afd165e3c8498c4cb5996a35c630886fe996b14646b880870f7a0b345df82c7196a222c33f8f2519ee20e475a888b0cfe057caac865705fa31ea6b8c0870f7a0b345df82c72b1a32d665a8d709c1b3d1c57d4deda7ea16d26b8c519009635c4aa395569ae314640af8eb5111619fc32b8e0118f716948d99313032e340c3c3884907823c840b7484996b22d5ca998b52832f38345d1416fa9ba340c3c3816f15fa2c5c5ca8b5905ba067ca88416f9a0653747cc819713da3a94a778b5082bf231c0af816f04531a0c63c416f918e057c89295cb0026003c008803f19ae003c008801302de1ce4acf416f8e1e12d20afc8c702be1a0c88580e30969057e0af816f2b96425c463800f0832222416082288a331d4463d4229896a030428c415fab96231c0af8683221637b20afc22902be4decae590971ae2388cac5815f118e425cae5937b045235c47118419111619fc4938889058205bc4244e238022231c7818f7684531b3c0af416f8c6a1824337822922b205ba6f6c8870ade37b20afc68f1c72057a28cd4890b6a16cc7ae8e2282bf572c0af8683010a14648858dec82bf572c84b88c71ae2057c660801302923d94781898a9ecb448484b90df0026431c53494f522b653b2799c5e30e4e3cca6b8d5cb118e4db420b83770cfe22247928f6482bf4decae59097118e499c1c68d7102de17dc306815f0026437c0a487fd224248f4a76801b13ce221c06a86572061057e1c688c708324efc172888b08e6) (ReplayFast.packedGroup 6 0x532c97785d9027633b22ecc9e70036283c2ec8a6889ef19bc341867f056a057c27b9427068652247eb849b09464a3c06e813d00de18840f093090da651fc37a462193ce006c5078a69139626dc51287871c210b7e5d68bb317721e1c16f44f78cde3d0c33f82b502be3ad444192ad09ee12347eb849b01ba279c00d8a0f14d228242ecc9cb11fa26da27bc5b50b5e186c06280bb19da4594aa091b301061884a8e44f182be4d221a1c15f0cde19fc9a442f989e24dda16fcb7117022eb45cd8bb31c222e9215ac2b50cfe0b7c94282f909ee1c3c1a1873722a6169c2ec470f856a0b7c17c867f068618d404d4343a50a1b545f586252846061ca4495a085f31fbc36a867f2b6a527460a910285bf0ad433f86cd05be1f9439b8ed319064384ad042df8d9a0ad433f82f92b320d0c8f4863f05be4884ab991090a17169c2ea42df856a0be4acc867f068618fc0af82df236a47a43de86cd0e42522438991b90ba614242ee85a903d6471437c83550f0a142c4208b71175a2e6c5d985870ed2276c40543438d9a20e431186252776391c05894b124ae504a17cc6cd10720ad416f867f02be3b4ca5582f90686190431e863f20523e8c476873d24e6081c20d92410e2d0d0e76986cd107219fc3118625224a508c0c380b1220652246ba42f985be19fc0af8343142a18fc17c43438cfe56d40af8c15142a47ac31f915885bf19fc6b681ff23b602b40c284c9098e0b7c01f8aa726123b4a17cc67f0c4a188c0af95b51826050ca3895650e1e00443fc8a14856b0ad417c86350cde07fc5f5830d250a061c26580990d6d0be615a87ef0daa0be44ba864117ce026ca649325068525d615a959905f24a1427b87ef0daa2faca1184cb0687522438b42f9856a30343f786d52b321a0c3428aa318723c7426593db291202ac2da409b8fde221c94286d502be47a431f8a8b1f4623b420d809a856b56644ba82f90d9a20e41a182b50c6a52f4910862286871f94443888f21c21c644658343212d0ad68db86cd10720be44ba959902be3e8c91086230c5619048f480b11cde55cc044849b264a49a44d382b50e35488636695971b4e1bcca9a957aa36f1b3417c897502be18fc31193492b2e369a84bc88f212e46dc36b95a0a36f223c21590970592132c38e50e1811243824d3ceb3134e0202759c6d70db2020217cc9752b32057c39086cd0e6e1cf441c94891d66190431e863f0c6a3e8c17c90290ff21c4ca62841b0c6a46dc3c294730df146de3de86350c7e46d431e91b716e22eb45cd8bb30b0e202c4f589dd28e6532c9ae876924b202028dbc7bd0c6a4bec31f91b50c7a47a4a3994cb26ba484437c80810546122c284850b108202341aa81a708d540a60af8fa3111e488481482b5298a39bca9f927485f3057c759863525f61cdc31f91b512ea3e8c31e86410c5a522439e804d0d9a1c84acc88ed0452221c44594c50f7a062c0c094730df21e148db8bb317722c745a582f916bd46de8db8841011a0d5406381209d67522436688390e7a1cdc39089752b32057c31186250162508ca5885af1116223c09b85dd11221ef472380810a2a01bc93594bd15b6182c73681eb0df21e149338bb317722c745a58b5f166a3acc6dc5267811a46de5008e411076458e5da8b1f1b722d82723c0190392391c29e86f8a24b188c04580871b4e52c2814c089030e10a46fa862b00321b5c24291629f471fec8148887083223b24bac9750e6e30e24bac97518731b3461c849b224937b65968e9b16ad25d60af86830d0a37b431f934102be195c3378ded0c5a18fca1386cd0c3a1a0c342897510723e8c18080829f474bec24784a5236e2dc45c08b9b1f462eca8dbd2fb107637e65da8b9d17062dcc71d8df89bdb057c3378ded256646dc93352b382be36c4341868510fe3ad49534ded8d9a1fec34186850cde057c41c926b09964f6c05580b11bd949ae24d9348a4cf1a0c342809aa3cb030487251b79c464d22387d1b310721b6438793d9111e14f495951b386120e928b2cced10da54f4aa04045808a138a8acc623182635d27c3c6cd255a1bccab9883920664b64185959e9aeb565c36c8be89a07050c9984c398cde057c366816fa8e61bda0afc15f02de13f6306926c82bf05bc0af867f0bee310490584c9098e13f455392eb18192a9e88485231bea01ac6e844fd82de19fc90584c7099217dca0a8aa718ca3aa20afc16f02be13f461c87ef154e35d43418d03264a335a6bac7ef0daa4a1484b84f709961adc38b8d7505924c7a681cc39154e05bc60687ef0daa1a0c3428aa312ea026c2da93a70156528a553c16f181a1fbc36a904122e60c2c6178aa7034a517a61cc4fd02de057c7c386cd0e7220e4681933f0936449484b8df5264a5724058871b010e30e415a51258d061a14ae450cda24248f406c90d321be296486650e585fa1f241e98299076d3e1e0b78f870d9a1ce462e849b1072169c94780b12b3e073caca93250e353e1e0b78f871a061b3439c95730de621348f488bb0b6a1eec29e93a6a1c3223c0c38df50c5612147914d2f87de34bc90050978ff24f3a7c3c8c31f0d3dee5da912516b9340eacc816e983b47a424d94a889fb39b40b743ab860a4ac217bc20d05ed05be0b7949702de0eac45d815f09fa4bd417d83711cd21b44a9280c126660c8c0f586e90676)) (q (ReplayFast.packedGroup 6 0x2dc45d28b81095e4bec5dc8b9b01622d7c0918b4b0c4219048f4863d195254bc0f586fb106e123468b832506aa130c4c1832d166a00243e38b03163a2b0c396804307da138444789930f7a2fc2196d3951b860cb2261cb4b174a12bc6eb8e85085600243e38b03163a1cb481f442b966a037c6c1832da83a2c72142c06301620ad40af863f1c5a22f4312862307a20a1464e85db0bf2072c0c280ad065a531c97a9336865b18fc3118625027a14cc21091a0850b2dc45d28bb30e4a2eb45cd85870c7e4bec5c084af147a275c642817789b612349a4406381620ad421591e90c7a018c261866901c6169c0bb81eb299655cc368935d2ac905de03182b50162130c33485f9085647a4142863f0c5a057c1418805107619a42ee8ba714ce2b945548b9d16e62ebc5a68b0516c21ca41b38e4d033e0cb45008a03140a305c6af8dbb12061aa42a9858109b21c143de87d31da60fb42228449077e242c4b1817717b5136625284d919550a0e47682828987018c215863d23d202c415a82fd231e464c372841108c64f9c769943707624fdc3fe85a904da130c8d846e580c613c6215863d0c7e47a405882b502be1b9400584f08e2751d420d8a3489e3366c95684f12aca1b4424d95728dcb057c4768a1527ee222c2108c25186a4dbc2b785db0bf254e2031c83b00c516fe17681e504ad14de6fb949e80c7057c15a842b23d218fc09180b101c6018c97d8641174e2e0c5b984af0e5232a4a9781eb0da61b4441b86fb144a123468b8df7064a0a841aa88411402266460b84db123e15e46da4063a5f620ec5d38bb5173a2e0ca9b87230f0a16fc0f580628247057c215863f0c7a47a405882b5024610441e6846328fe0bf4a1b83b10b5a0a647d0875f0df5118e20888cb1115048e215863d23d219040af84630b4e16b417e918f286e43943e48323084a108495181e5036a013409144f1828a319456b862b0ac620bc14b82a118cd118e0af80b1056a118c0058d9b28e61bea231c15f085618fc05882b511da118c17e93e5142a20e4ac48c2488c702c4445442b81620ad4311862507a2118c2158c9d0bb617e405681851b22072c97a8be888570ad40af842b001602c431286230a6e1b944658cc908a74a8c2788d171b4e4f7466c85b108a60bc422c861b009a0482372c5370c43057c058862309e2345c6d385b10c364f143da8e690dd24dc229bc2b502be10ac00580b10c4a04f42789343283232a40f0c6d303c21bd2215c463056a02c431183d10c4a10ac64e85db0bf202b40c28d9103962fa4a3890cb183d10ae23180b10c4a188c15a815f0856269c29b84f11a2e4eec29c89c10b624a8c30d9211270243e41c0804d280e048229bc411182604f40a194710c420c24008851122bd10ae23180b10c46057c29b88ed0dca13c49dd93dd0752270421546e5856a14dc0af84630162188c3128c13028651c431080110ade285229bc15f08c602c4311853726924eec6d384810a720224447842b219620e437292ee8a6f02c40af84630c4a188c609813d028651c48d9853323420e8c41c886d0dca4d22299c3a7186221b2231c2b50162188c1e886250116021c6d3853708321c4c64e85db0bf23b4c44581cb177e0b1ca58830308c614ca4d3c8c11c5914de15a80b10c460f4431285370fda1c4c64e85db0bf23b4c21381ca8e27057c3894537811602c415a815f0a6e23b4a5788868e2702c4311808b1b4e4d2229bc08b0162188c6d380872962108cac040b182be1a0c342866f016223fc29b86410c7a16743899367136e32a49c947138cde1a0c29b863d0b3a47a432080b102be0ad4342800b0e26269c811471381620ad40af800b0cde1a0c29b863d0b3a47a432088ff0e26269e3f682e3195220ba47ec0c706511c4e3428683254d14de05888ff0cde1a14341815f11fa26dc05888ff0cde057c47e936711221c4c34187ed0ff20ba420c8537291232a480f85b491fb1c4c058866f0d0a1a0c33f82b502be002c4ed902311fa345c947849b094616744d38ca90de204ec0ac89cb1411283e3fc92a693b702c415a815f00161c4c47f867f0cde4bec34286830cae4d2468b928f0936128c2ce883b27562e9c5b98bfb12261ca44d38a0319521bc4420815919dd272e17f8326934f1fb441782e300de04ecac6939d01051c4e05888ff0cde1a14341815f0e26269c4dbc9751b61269e0588713112239f24bad3e121a51c4e342815f0d061c4c81180b1056a002c337867f255a23f47eb849b01ba020a47ec5b50b5e186c06280bb1952478437947f98fda232c1748e9e8e2702c40af88ff0cde1a14341867f10760bf49a48bfb10723f5c06e958c8e1f0bb412b82a7105d17665d08b7d16da54ac58c4273861200441399309076102c60af867f0cde4bec15a8657016218b431f942705be13de41d8ba717062dcc2578df886870e148eb40b18cfe057c33784f70686345c94784a309360ad4a4485d9284e1c4c05888390dd24d3415a867f0cde13dc2ec815f284e0d0ca44849b251e1c4c68b85b10c360b7c342868311da1c3a389cf390c4254d4369939c8e1f02c4056800f10721ba438984270e1d1c4e8ee870f941620ec7a345d982be19fc33792fb056a4d2424685d916e22e045d68b9b17662e9425787250b0e35cc51e45d982be19fc3379349251e128c24d848d056a) (ReplayFast.packedGroup 6 0x34f430784a11a0a3c9419d85b5016a1a1434193791d6a121c6768883106e1b4c368958d12f600f41a990cc845b1cec91041ff933e11ea0aac2fd045902c62428f40815b12ec2454027965a2bbc89f8b24801302c400480270fbe02b446488868163002401387df056a02b405880e30d9e1e6c51c8fb30efa1bd441782bb0625050620c87f71119009e0aa8635056a02b405880e3004e00240af8141053605560af802701620ad405680e30012055436781410c8247a4804818583d61bd20a0c30d0c46189428b8137028201bc80481e11411055600486cf02aa2fac3fa8a8b23d1055600486cf02be009c15a902302aa134454981850c8247a480493cc830b0ad405680b101c600240af802720461fdc7518625052e52c2058c0270012057c8b9823f2966408a013c0ad0012009c44894ad015a009c4488e2d0012057c8da863517d618ec8994027801202b40138635061a07fc15a818501c602c414dc635030a002405686230a2e0c345f581ff29620a6c3fb82968537002431a8beb015a0c34a5e815f05350a5e367929720121bc409d92fd25c1061600480ad0c46145c94590a30f4e250a058c7d102821e9c0f08080804f02b400482b502be009c3ef800b01620614367879b14724134a978ea30dea1df45ec9479252e0c4a0c2c08902de19048f4863d1a723f942ce882f052e0a8414f8bfd1bee02020b7c30d0c46189428b81371a724eb2058c2b502be002c00480ad0fbe4a2c11f921d00da1e84ad284630b3a20bc41b82a1053e0bb48f74027815a002415a883b016205bc3348155004e02240c291e90b4e533a0b7c2b5015a20ec05880e30012057c97d89e10d9e39a459b816f16e62ed45ce8587174e2e0c257832d1c7e41cc4c98999188e2804384832f108102c60568009251645cc11f81772a19009e00480ad056a038c79580b10cd2057c51a8d5917d6331401388ed0c8216a4737845108ae0c8a058c63f292602c20b7c48d02dd0be63679572847f1fd428e8c3b185d06161868625099a061462841778c7e1eaca074155856a02b4004917301c61fdc043815f29563b4c20c88ed016318fca6384a327da4002056c00902be1a0c342866f016205dc05689b7001202b40588891198102b6058866f0d060ad40af80ad1b6205545d9800b0ff105560af80ad16e20ad45d2867f170212bc0048db10fee19bc5cd92fb0cae1c942c38d4b0d9e26d45518154815b0024058817702be19bc15a86850d0602b40058a0e82ef23047b940b18cde00240af80b111224d9c31f8bc505f102c60af867f0cde4bec32b8009056a02c4005817716e249945d28b8116be2d2c6a586cf0f3643744dc8e69163a25c406f4177801202c415a815f001623fc33f817710761b3c3cd90dd174e2e0c73483e282ef1a14341817681771dfc14b882e8163057c33f866f25f60ad434184d10cae00240568b711b622e6c5d28b81176645cc3fb84af0e4a161c6a484db091a2a3c05888ed177235949ef934923d218745518f6903ca1b7402f8df7141102c631f91471b3e2a3c9d3861b0a2e02ec062808317da4f22056c15f0cfe19bc97d8657056a02b4058862d09ed02c615a815f0cfe19bc97d80ad22ba02c439486572692123441d93ab20b238fa0bbd173254d05564cc8176816320ec5b940ad9d6a18fc337815f0cfe0024031934929122782031c87f110618fc342917326a241040d283a51072482473b87a90efe18a41d3886c80130ad40af80b10012224471680632956222c16680ad236a1c4c9b340ad8c6a17cc64e40638162002444882b5067e018c05686350c4607fc494913501c60552056c0b1067e18d40048891047e018e058833f0c6a188c00488911c5a0ad40af937300c602b42cc859501c6148c6d38489078a2064379433f816200244488e2d02be4d9c8da82b50246038c19f864123d218f41778ca929bd0cfe15a80b101c600244488e2d02be4d9c66491b50c46114c3124123912238b40af956d26cd002605882b5001218d431183d123b6002409188cd016218d431181ff056a057c19f800b12520d140aac4d90fd64eec0aa93912962166440f8137083601bc1ee847089b3233431a8623078a2234ac28da68987182c8534345919a55b219fc0090162048c4668635047f188c15a823f226a52c49dd8886865b1c8c3948b6e824702c400486350c4614240ff812d297a0ad40af812316e22eb45d28bb917022d7c1418bb31192018c05693030b2a2d2c59a8da707820fbc1e2839b0fda25dc0aa8dd70d8a360c3058b0285071efc3c3909f1479048e05880090c6a188ca5e82b50506038ca47812300c616642ca8da70a460cec244952f00dd0a16394891e850702c400494bd056a02b4a47812390762e9c5b98b6117064e0c5828729182e28048f140ad83fe050c31a86231192018c2cc85950a4651c4211945a80c723240ff863525b61b1c3058eac801302c415a815f00c62dc45d68b9b174a0a145dc8009015a53c45d987bf0e4a1e1c75289ed13d6374c4ee8f3b0a12188c8f4863d0e0a532c0f584a526ba123cab240ad8012057c14280b1056a048c33480e3050602b48f485a705bf07ac3d886fa815b0ad433485f90c4618941e885db0396061405692f9204e42e4769833f068a0c8a091c4f100130a140af8063056a0b7ca7882b502be018c14282df0016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x491232ec00900ee52248b3463b8f0a0f844364621894238ca03dc8d90c7201ea2c8cb4d169222bc59d456b86b22c0a2a9c7a11a1e20b229bc013263913de0f38c3e89e71e343c7890c89e3108444544d98026003c00889e689a71fec44344bd801e004c0088a6c89131d1c6d44487890a132a23dc6cd08c7131c9404457939e3772215c7b1105d0f8e36687370e2d0f160cf82d108910d16a6b8b94867b003cacd432f838a087a196c1511cc50b7e14c827c852f07a41c2832084e70834939423f8f160b64406422d8d9a3f12114cb43165a0fbc5ab417d8d9a4a020b7cc3f03ce01ba0afc65d22ad051e1ad8bc682470ef448540bb8d9a47ea058c4cb0e3d026e39c86cd2b25018e36a87472291002e908846c80130024031800b0cde2324733400b80c6026c3ef800b112202c416f88868163018c04d800b112223fc0af8cc126cd002e0a391e900c6026c3ef86411a723f948c480b1001249240058081275a0c0406080b30316223a005c00900c6026c3ef815f0016051c8f486411a7202ec09188ff266102ee2c9851d0175051e09180b102be018c04d87df11fe2fac0b7933082470024031809b2492051c32086cf0245051e058806301361f7c8b9808700124924186862525f252c42d8817d02763cac04140b18d0a1a0c0af806311fe4d0404d8063028e00240af809b00c6002c25080b082fb34e403782e309e502c679591730cfe00242da8d051ae24e9cadc80b0828f47a430e9458824734e49f5409b852e018c47f809b045a048c0af93671122332449480090676525411481470fca1fac0be863d228253120bec0e3292a0ceca5886230c4a508c0be823e845b026c116827285bf1a14341806311fe057c4db429789420022116c6850d06018c47f815f052e4d9a114c09b0246018c47f815f26ce24a44488ec5045a08a407142978fda25d4a7842738d0a1a0c03188ff02be4d9c44894f1111210644ba423f847e4844858423f8b2e14f426988350a020bc4024409b8012128404d4177969610ac5af409b813647a4320815f0012018c0058ca902ed026e00484a10012026c312862302be018c0058d05067608fc3f687eb04e655ec36986d1065a4f62139c06311fe057c681423f8136382c004906b0676341404d86250c46057c031800b05fa050cabd958905361b4c368958d124e265ca9393d8845b018c46580091de252c432091e90c7a0bbc66794c4834b0d143154147801217d425e409b8012128404d400b8e82002a04dc09b00c600243a683011a0a03048f482b502ed026e00484a10d0a1a0c031800902be0cec04d81a500fe004401f8997028e002c280859705be01ba0bbc1eb0df5051e3f28c5681370cec03180092b1a32a494e4063852e0024250822d00c6051c8f4809b04e6030411f8176856b017c8ef423fa2e608fc7804273845a018c0a3809b23d209cc0bbc0e305f1051e031822d17d60c3431186250a2e0cec682806f028e05dc9d894b082ef08b40af814302ee4cc20a3c08722e6051a031c22d00c60ad430e91e90c821b3c5f390091fba1fdca3642b580c608b419d85b5274e145ca67806e80c7018c3428683045a057c8b9934080c708b431f914700c64e9c28b833b17da4bba031c063067908b6004815f045a224475a9427236a18d430386230d8216446d38f58845b08b414bd083001108b600484a1056a0a5c1e28009045a038c19d94cb065e47a431e81eb2ae61bec368805f0a6d0cbe312832f296108b6116873b0d9a532c05683d19c72567a1e2c2b5052e18fc31294c7065e18fc68294c71d66121a1d3c73b0d9a55ca1a2c56b090a37d2197d3b9030e223a196c06b0a2a02040a342b5852e00240af84a127ca0cb419d83d1074e09cc31183e30a122eb45d991e1174a2ee459a8787065e55ea139c00909420bf48f4863d03d60f4c15a83c5068a1f2413980130b524b021f1c2970012128419d83d127ca0bf431186250b6a050c1f1806d07a60f141a294c287c72b7c29e83e308a7078c8ba43e3a5b244c21e8c63f19da25ea1e2c42328cd0e9e19680090942057c4e08303084220e49f487fd255656321a2c009094256244d28bde865b0024250873b1f0d0ad6212814321c50a5e004815f0cae19fc25082b5175a2ecc5cd832d26be525458182970c5a47a431e863f03d62ee43c3834523c24d746fb8b5f0776067c509885e868b2e047349573166a1d5439d80d5163a2e9493c81f906ba28b214bc00909420cec33f815f26be2eb45d985b51a0a0a5c9d391e1177208b42848e692af61e1c5d28b35065f1d5479d8b1d13be374c93c432d82be0ad46d8800909420cbc17e8d0506590ad600484a10d0a1a0c33f865702be0ad48f4863f0c3e4d7ca4a81eb068a20dc51380c1001e37dc059805f01963d1437d8427246a1c8404689f90aaa20ec2e18b82868b39a41a29572865f187c31e91e900120bf487291e507a60ecc2d486850d06069400892c0856b002425086850d0619fc32b8d3d0b6a2f0c30780b5067634147928297065e4e9c6bf822d01620ad463883450a0255ec369958d132d0d163908755011a27e42aa833f90762e0c5828f15166d0ad6513822d1cd20ad2197c67f17860a5c34280090942341434182fd254e0cb6ac68838856b20ec8ff8b83174e2c145b094bb1dca35848f1429b8d9a20e214bc67f0012) (q (ReplayFast.packedGroup 6 0x1edc4368a6d12f639cc18f831b219a09348ca42eb810a02040418d7300d601b43db82eb20ee1d446b84d73810a020404184a1007e00e42d092c10a02183439d8d71822e39526b6c63f1ca9194683585f50ca24b0264cc6071931358646b8f10997f003c00980111136227c449853701b2289465f8e549ab7091c4be4d4980260044007887919e2195c692d5652479347e2d7861d09152f4668f8bd107a223a44c84d1f870e26349874d0f8e96545c29689b699b3174c2eb86810cfa072c6c88d3707652f465ce8cd90bee50f45e886cf0e02440461c849b1a412f462fb8bbd1baa1d2c5e8935a9a1b16cc2a28e4897a3420436886d309422f445124d03973a33640048b9099df12947b0432f865e095a66cc69715872e0ca1e8ac2999f0bec8eb4bdf9d3e2f7c92345d18ba20634ac94a0f85f60bfc69b9257141d04ae2fb83890e26031c5f881270256234c88c4cc987120bec6ff8201030256da662c6cd19ae32ae8a6871a993b28cc263820d0e7a1b34aca82731a3e567c1828d251eae551263dc8a5167e0ccc6eb8a1b19e1319e36086c918cb05840d84c57893616d402f86f898a32b340048ae89887196c59c8c3b80122caa5f5ce4917d616ca61cce3929962414754849b0cde329a618c5eb108130be7d38a1e985b0b7439285870086067c35489c5138e25447428e411b8a138c381917a982b1f143928bfc981b5224a234bfd9886247a5f8c6110e26209c8bb91af17d7151432a4be98c1242825efc59d00da0bca5eccb63178f00245aa4123877e048a561cac316092f0e983811495cf2d5c5968afb1b062d0a561cb61166e2ef49668ac295bf2cfc56bcae71b592b0e5738952954f4cdc77a808126864ca2551ce851fb52a4e0048b86901312944044a8f9df2171251acb25234e2cda513cffb1e7e4eda4cbcef916ed205e2cc955c87a3532c4cb88db118622441e886cd0e7e54bc6378abb093601bc3798d2101920cec07688170bba17dc42386110b6a3db466b862d00be1294341832305f62a3c79b499787a21b3439f8c6f1c3236a4425884d14d629dc51385dd094a11fc25d84c519d61bcc18e87ad19521ebc30485b506763ecc3168a35248e1ef43f2943d132e3db443a8a8f9436287c4798dbb14d23be42e34a6995ee2de46ef8b5294733cfc1994a35ab5a3432513c6cd2235285604582f294270f8c3f3809a87a31cfc36683d0931f0f0442f498d8eb232522aec9b7046602248d6428f931a263c48a805d0aba0a3a507c18d0ba528262fb800293ef25fc64789831bae3cdc7e38eb893cf269c8d649db9d764edc43b49cf96aa0fec59549cb86124bca4e0d3c300dd26de2fb90bd1881269e044818d0466482a4d2c61118f5267e4799150932f03b44bac1eb00dd258e0e28f9092871eb494e4929895212b45ee490d8a82413a47fc8dd1ab50f66434886707b2294243fc7471099206624e85b68d271b543a38ebe8d1b36e47098eba896f565c2914491831a0b92175c06f19da3b0a070c60f01c10b9634680090d250386023838b01c20b3e063812683bb2ecc5d28bff1759045e004807681c31d5408b838b008e038407294da822f03841c5804711fe0384307838b008e02e40618117231a4f5c0ee8503096e12e46c880fb05ca558a0eed3d70922484403782eb10fd0386307838b008e1d240ee820b01c2364425f88190a0612549eb40e18e920e2c02381dd0c1e03840c581a701023c1c25d80c30a0a140c29f9211059e01ba105c20b05ca095247fc6030eaa536a476c2cb043d21fe43f825508d60d1c10f487f8116021c1728255013211aa40cc38b008e3c1c2828503035614fc908927700dd1ff600b80fa8fe71b3439d86f28f8f15a42ba86c881db032483a80c900d22dd43e88b070ffa2d8c3f987c70fa62ce41ac887f064e4a940f18b21008616c43168db3222247a40ad8b9f103217b40cf8d2109361ba437786f113ee212c05988e90196044c495892d138a1a8c35486571eda15e42e980ed094a474c5d4924b248256b4417487f8f8e03240348cf88fa703241b88ca526660c8c37781670b6d1f1e3e98b3906e21f1c5c947d38fa62e4a40cc06900d62244a1e90a51b6621aa3e9c7d1160e336c06a87fd16c60d643048b9f033e17743f98b7500d201ac3e383871642010c089892b17ee360c5a78701255a54b23e3c7f310320ceca448609173e336c3fe8b630fa22c1c0648325109a1bc447487d30f8d2066064806b1d6a429442383228ffb0e0c7b187f3a436126c3f947f987063d8a3e3c7fd175201a43e388190fa20dc43fc8b06903320dc064927f06461ba491147fd8c1a1fee2508d208ff32ce407e8ba916ea012caab915b16411f4e3a586cd0fa61bcc37a849b03c638e44fb47d38dce2d8c3a587ad177a1f4c37887f386762e4a3e9c0c900d633ac3e4849b169e486c8c5837122162ce23e8ca31009a1c4a3e3cb75095e177c37990dd0dea1234251849b164201340f1806f243627dc39680c90e262c1c0cf8363008613844ce891b02262e4c06594608e2703241c4861123ce04aa372c35703f230b46ee46dd87c2234c434464d91a221a4433864d21491a165c28cdb22ce5224428468385fa0c8c8c880c9054e01ba33fc0091681073e0e788372b2a1c643f9876f207a0042337c6cf20121be40f581e321ae14ec0374669a552) (ReplayFast.packedGroup 6 0x2f847b393d280ef0bf41eb886910d60e5c67687b902b64dac0f19238807f22ec1c186dd07c2405c03b8a7b007d01de1f086dd070633b4376855a807f00fc237888b02c23d6a01fc41b08323d7423a82a305e900f65d4803980122e22017c8c7198235648a286de80373a24aab4013833e17b4354400f955e026c8118cbf0136408c953800f097a0362007c02f02920044009800f007e00e436a801b0f7a4f6a00dc0390136408c00d902506ca00f44fc8c8f002600440078e3112fa23ec4bc4039801e01fc00880131b2200bc0a4809b2046006c8128365007a27e4647803f09b200e43de87c10e3a1cdc29b403d8036409404d9023049a004c008800f1c1e00f4a7640399c6221dc4be83ed07f60f14514402f802600440078d9100fe1b7c92a84bd01b2254c51486390026003c008809b2046006c81284bd01b20d94395824d0dbe495444f884113f2323c37e803f007229cc43c8d490a6e434c19e923d12f201dc01784af047900be37e86df0136003c00880132046006c81284bd01b20d94395824d24aa227c42089f9191e29cc6a4897900ee434c29b803f007200bc11ec79d29d900be36f92550136408c00d9025097a03641b2872b049a227c42089f9191e21dc3ed8cb900260044007802f12b221e45398d49067a48f4332897921a628044cc823d291e437a19ec657067908f6021823c92a7026c811801b204a12f406c83650e56093436f9255113e21044fc8bf703f21a723d5c35f1f351e7630390e689331ca47228e2a82bb1cf4366871a80372abc0ae84bd01b23644009801100fe003c24c8a29003618e61f683f512fa0f1689683528037004400780130f3a006c24c83c513f2323c1d290d30136408c25e80d9113e00fc03f895322e2136478581490f8a29b4718865712fa25e489686391de655e231cc63910e210c40088013001e00fc03f8f0b02921f145368657238221b43d5920e92a70f144fc8c8f0136408c25e80d9113e254a3cec3a518fe434a24cc3c5140a240c4fc8c8f074a434c04d9023097a036444f887106b60fec4c5814913aa136451285370f3a2fec3de8e5511aa18e403b886f105a0eec24c4bfb8136408c06c889f002600440078e311ab5289606c83fb0136408c1ad824d14e5262e25e80d907f6262c39e8a24978b1ea49cd4a2590e20044009800f2b81262e1e289f9191e026c81184bd01b2227c0088013001e00fc03f87430e3a254e3de8876878b026c81184bd01b2227c438824d00260044007883b144a254c1ad8841078a1c840f49001100641243ff49538022004c007809b204612f441d8a25074a434c43880391b2228a41b68f4b225a484c1238d712a990f160088013001e026c811824d1076289401f807f12a50e9604d9023097a036444f824d0022004c007803f00fe0e943de83c5107628945e2835b12a72104390871d007a052439494ec878b27e4647809b204621c425e80d9113e262c8fb80130022003c6c8807f12a621e4514912d07da0d4a1d2c09b20464a9c25e898b0136408c06c889f049a004c008800f007201fc5368a1b144234fc4818bc506b60fec4208721074a07a45eb8251078a437a5e2c4bd10e2004c008800f14520db47a583d729a529b604d902301b2227c43a498b8026004400786570cb6349225ec09b2046004c008800f107629b4512415d97f6026c41d902281372abc0088013001e026c0ae801b1146225406c84bd1449026e36f9255013603646c8954f22420fec008800f0026057400d803f19ca40941ab898b198a2f124c5cd912a9e448404d80d919ca409436f925507f6262c91e8011001e004c0ae801b0e421ce43a8814922fe53b2672c09b02ba004c008800f00720e1c3a9954c978b561c0a44aa783f23ffa4b5c96b0e15026e553809b223a434a553c09b0c12434a04dc09b29da1a5c0ae80110026003c01f80390ea218349e9409b931648f4008800f0026057400d809b02921c9436f92550f8a50aa439ccf310e5262e008800f0026431a04dc00f0022004c01f809a85d70ddc20b835082bb004c008800f218e0044009800f007e00e44c594ed05d6434c3ab86e701b253fc890923d05ca1834903850324aa10cc24e897902ba33945e28aa699cb004c008800f007236442d690c915ae437a5e2c6250b62428c97c4aaf8dbe49524c5c0130022003c55790df178a28c44c54bc5955e437c308800f0022004c863923d007e284c0a484af29fe448437380d9272a25f45e684a32a412abe0088013001e00fc5098149218e48f4a7f9121155e3e62467c8cf19c92abe3ac86df24aa1b9c06c94ff22422b5c86988db0c120e1c42942eb8c260baa328c64917890936007801100261774754923d0ca253b412685e721be17740098011001e00e46c882ce849b1944a7685dd002600440078ea9247a179c86f83890499194612685dd0022004c007803f0072194455788450942140a557c51904991b7e0048e548ca3353412645019bae260c22442eb8eae439a126c011001e004c2ee8ea9204600440078013247a2abc2f490df291e395201ec081010a020c01e90831ca900f6250803f010202140418039007a1d343d685010b2e35b4977403d810a020c0408d6d05d61b342508651074a00fc04280391a7a16d42ee860f007a168428086df25dd00f605a803b010202140418039007a))) (q (q (ReplayFast.packedGroup 6 0x2ec46cf8bb69f8b195c791c4a524153a0641b8e811e453e9e694845b24853e8e3f4871c98872cb46218b289f4318441c8916c89970bfc2654f9da2e24ea2791c6d70db20202431c4c71e45005e31f8017228e218c72f886c9b3f2dd47088ba890c7005c6cf91471d6a210c431831f0df5005e00b8eb51a2e419c42384a3214a18fc68b886d0de20ca2269c88b18f2134c7cdc425001d3e663538e1d1b793e1e7f58af887b323441ec44579172115a7b4c2c904393d9e3a58a169ebb1f14aa5498ba80a2e9a2b4ce870f8e15a44c54f519d0e06048e54e87a3963a1c0d84de38d0e3d42337c5d30bae063434586910ada1dea0e9cf5d0f46233c2fb8cff0e0222ec0e991671a42036433741d38e721b3c24d89b7015e431c18281d301e61e043be80871bc53d7680085f710a20c3c3804e2b8ea65384aab83871c55132e17d830124ae32aa242c4cb090a00647a68f269d43233c3048ea1109d2eae7e88f73175622845cb4f5b95e217b45a1454d895e1532792c34d06963c9400a82189eb32c3c5888d4b162d3d5e2008c109eab022404388029e972d541fa8b409b332c645878d99162102ce05980809e8b22240c788869e83003c17287ed186503ae20d8470807703ac01d42bd85960af44164f3f918e41b2743d1cb00d605847434f399116106c0074f2d835e238423a4f1d810e548a68ac2fb069a34540bf8d9a9e2b00245894f11948a49ba785c2e925213b7658d8b0b16321f043dc43f38c923b721f8c3f107e60ef482e4f0785f64b9a751c7a3088e2402655ccab0e2d24e617f8ea291eb0f8446c886e84b739b45d2413387360e648068133127224ec003825b11e930be61790569b6f35646b28db7001d372e06a835d1b7a372c7ca4f05aaae2c7a780c6cd070e07a44ad8257054607a48894e738e6639ca616cb4316762bc45858b3d1e4230b277cd4bf2b2e41422adc6cd03d2256c67688630ab53bd60c782e48f73228c718464d91a219343dc83e919d93bce4df8e68983330646074e298d9a38a2778c2ff06020202769ced307ce0fa46768a609da722fc3dc486b818621aa528c8d514a255744378599214929865288a6090d70dbc1914447888e21b23dcc86910d61ee45284ecd8f720612737c6791cdd3b16399917c9d870e2430b8c5c9b7f2b8c7098dbe9d7f222c44493b91d7715d41724eb98e963862759c8c510953aa64ba83209d470bf418090d70902020273cc6cf0f363e7227cc75304a63c5c37b84f900950bd62378475057e0bd2347c68f1c720202739d17d1c2638c2737c67b001d0c4e189877e86170c2c0404e6380321b647c84e558dd216d23f1c851109e1d5c47440a38226045405180208fc31f843f1800e9c8f0bf41db4e459832377218dd18f063616c42a285b2920f107448342cf8c220e241674e3f8c5a1a145c94e2d8112022c2184e2b9d9a012a705c3b70762061c2194ca19942222c8fc86898d12003a6fcc8b91bf137fe5cf8b631fa22edc6fcc587002537de3048d5b0b62329c3bcc0bf0101069641383d305fa072c41c862b076e1de40d24c13861a304c0404dcd85f60dc48ca80870316086470040a7a31a0bec9998db1232a029c9eb94651b6b126c37b4db18d9a33ac37a8547231535fe2fb8d7e9b37522c0d94d7f9afe2e7c7e78739172a1ccc6e98d9b1bba2cb26cdc2211b2135fe39c82210e66201496f8d7f165a364617d8371137e20e26bfc2211ba6375c19583451ca24d3a6bac8e1296912f620d8419097935ce4648f549ae31b5c26385d30ce6175c2e885d29adb4cec5c08b030bce2dc26a4cd49160617749368b71141e42ea6add111246535262ee926d141e4cea69ac6f50de607ac692c4a300dd346e064864b0b61283e366829b1c72283a67ecb070f822bfa507ca0f19f932c636a853d0a4232c2682c40f001d1ffe38c95950ffd33f617f9334940f063c5034ce58daa003cae29104810b02144e085471c6532fe46984b481071f045d940818102020a4e0c37f1ec648444e040858e7a0c0417f88372b3e126c7194083810a020c0074cb18ede1c5a64ec1370c5132461e7840f08e10cbe3ac86112346012c19782548fd31fa43f3800e98cb1b5485f4c37968a2d645978d8315f92fee0048b8c97c300245c74aaf85fa4e9a536c36f040128ce3038d3c945332447074a25a12a43624c5cc650d8125f63d6810892f3071410b4959818e254e305908e86873eb460c87aa836f1eb473c4183887e1e0a023c385008e1d540f48343231a094c6758301092a567a074c0471f7603a46e68183036d23ee1398c9d041a28cc61a818b069e131c934479da5061a2434389528dbf47a4a5446dd806600d4354c33714f90ae643a82b910f10e2e1c58cfc8d072b6c4628cc10c9f003c33c8d3487b30f64676864f07b621aa31cc73319e626646e28f0509c114de3a88d4d094214648c285070d72413a26cc8670de6151461b43c58852003a1cbc7b5111215d4445433d870632c214cd44f176d093641c86cd171103761b8832281b3036403b82fd07ae03046fb832303d6211c6d985b0802f036400b801500ee22ec469863f182603746828d1b1fad036606c897b00ee0f5c67687b701921a0c8c088470de216da11ec5470b5d05260648bec81b301dc17e83d710c218fc7968db305320c8422388450df501fe2fb84c10e8a) (ReplayFast.packedGroup 6 0x2b5c57848238ea62d14744837b0eba551c51886090bee2cf4448804b16862cfc257867f169e196c87388370182126c379878502e62d1c76c8e1114362d246e988231daa3552873c609168617dc59f8b4f0cb62d1459e84af0bba11043808b4688833b6450d88f31ba6171c2208d54a1c3333c301918d21bf1b4404050d99186468a6e3cdc724153a864628ea0a17f26dc2d94f25916222e485f4ea79e5e3a9c7924fc793b2305c4b88a1d06723f1c79b50d395be2bc285fd0bf169918765a0801b01c619740b986cf0c3a4336a5f951ea1971a5c1d090c9969a42445a0509b904e2d02239c59f0112159c90c4375835e0dd4239455f8abe0ac448a4c719de20c9a3adcd871f76082484d443b85e2232c20b8c710eb610ec0bf92368eb7105c1b9846c80b30bc42cd875b00b1431e109803a9e8b1f341fe88769cc3195c32d8fbd167d0076330801d0d4527f633089fc8fcb39bc44542e78cfe2d3a04cce610e861f9466983971e8a19d4737868501320b9c36b871d0b3648aa85fc8cf169142f68048d34a17317d484050a7810216d284fc08521b903168478649018a329c6768d5b03c202e284bc59f0aca19cc2e94fbb8bfe3eea84acb9d0b0e2ed283fcc3d1bf22c52616c771185927de19589f6865b22e4196476f8ede2ef283bc8b92aa141ce438910ca0db21c4a434057a9ba015a27cc5b909f13e662f18f989ebb228c7ae4ce580323392617c8a5185d0ab600482aca0bb4dd49ef505995ae2e4a01fc8cf007d12662f2849894730cac51c43438e560d0a604c30518113b1609f95b297cb22e47624a598bc62962536c3d12a0d075617f81d490d70bec435434986920c22483c303120d0c1e17d8a6c81e72f94060c30501e502060608080827304e4040413f827e0202077c0ef010102e605c8080828b051404040ab81560202057c0af010102a6054808081e70c1c04040a18142020200ac01501e503d600a80f480af2c5c57e8b6b1746015c5ac504b9c263632817c7a3193a2e42631c0c50c96318a814cbbd0ede2e9a813cb8d17262e245b38c1516ed3d664d48b009e432c4cac38b888f3b56c45de409b8f3a544c04d441b918e3304443888b0fea106c04d4e39973a2d840cf8b048fa3231c64440f79b1a36e45a840db81b603da21cc43916c1193e59b8b1f17062c148ad8b7289f34fbc9f185c31a96035457a44299aca10a432741738f4e402438082ff02e60c063258df682e71c0417d86cf02e60e1c0f48a3109f105ce38082ff0602020417e82fb02e632743d390090f461e6c3c280c9093616cc2da85dd0c2218342fb862d00be058471c85a51ef62a3c5c887d114223ddc4c78c2d168938e61c188c705e92a3e7908af3161a0d7459247d3918a1bb421284230c9d1f466eb88f3068a512c8608c370bbe12bc54741d583c60752376c8c5111622243fb8e6e8dd738e479380808d1b1b0c42386c682e7394464e90090f4a1e6c06480ed0d1a1fe41c1921127020bec6a683290fa2537437886ed0b6a348425a864b0bba17dc4488f6d281a286c4798dd327de4fec7ac81f91bba1c243e281728d1b327480487a30f361b3c34682fb06e21f4c517860911d22132346d2b901da1e14513868d11d2552428c87d129ba2e243758fdf1ef6286c50e87c51bae39048e1944a8dd717dc7e186eb1a411a3695c80ed0f0a182429b902729ba1a32813c38703d213e430b8f168d1b2e245c68b1316822d543e2868c9eb71f145c44e0788ea381c2374c9d8f4e39441014c9ba892570a60ed04b2086020206bd14901ad1dc67ad8b3c8edf1f145ce8b8316e641fca7b43a1969e2cf45a18c15167d080e60e81cf8d9e1a3a09dc13b010102fe8c68779064502ee0ef8202802302fc3d383a120121b3c9be80bb193a326c00840bb8f4e0e849be80bf003240bc3b8876f002208440e785af0be602ea0e7c6cf29121bc40e781d4817f1e9c1d08e5120121b3c841937d183a020409d80bf0c5216d487d902f2912572260ec51f183940963d383a11e5637da64dc2752b8521a61848700861716b4ab791e886130c2418540d7801e1fc406b416587c2326c434816519d9408e34b901f97f64b227f8c837069e07448ca4fa98186330a703c2bf24592696042895a859f006c5c640fb818e0e24308804d0e263814167817f134a181407d8301094643d40bd83248c0b18146f449a5859e0e243088e0502fe26948bb80fa9c07031c9b84bbf9c0e1084462888b111219ec33c8bbe9b2f2fec5db4d1f943221e24d4c82717191d1639c8a6a8c0b0e2430291af02561aec702471b8e8a13047f889a90e3622443de943e8d0b063cad0401b9a9a2144a4485af23d216cc00b8009109e30343a588e91e2e2244390801b01820f740f5938f1c060c846c788f90df20bfc07193050f0a020432b8d1f1e7a129450d8a1d1ba639049a7880b0682365c7d4401b90a2213c6068891104e012c00b800917622ef45d48b75173e407c7489345176e367c75289ed1ba6006c3428b2123d218f493c81eb25d22ce280fc00910a2213c60680170e9623a280bc0c7221d40360048b75104e012c0048827160e2ea459c80172aae2c843b9915b0e96336c42850058c1a1f8a7fdca4d17293f963ac8c58949b40145cf432f8eb20e3452688dd05e21834197808b1d3d3f760ce86a69f9f3b647e28d969b3f)) (q (ReplayFast.packedGroup 6 0xc740f586f1222216da058c6f51a6a07ac0f1830080ff065c1c18b3b070e46141aa812716460e8403f83d1169101fe5788b43033e3c9458580b10742201416e82e7167e01fc59e95c70ee2010c6fc89c5139a24b44a88903022615846e24197832e35441d0419787422a7c59e83d116920a945a185870ee22bc40938b23016222440cb8b0b0e8e461c2fb8b3f0cfe2d3c1988a650cb62cec4e289c311a623cc6478b4d1ec23cf453884a50daa35da0cbc3a1153e0a943b88af10cfe049c591822111220e8454f8b3d07a22d245a1858701622d3c39c86cd19c646346558b3f094a299432d8196854b0e843048c5c824f0e841d58126836b301c7e4412787420dc454f80e500962bc431783d105f602c41919333054a0f242ee8609024e1d1c24492431a523e9c0064127967a2d245a1858703ae123458595c71fb6128c4ce8999242204c44e3907f167503961b88a9f05f63e843088f85018e380c87b804d024e0a943898e0501ca01bc23381b511a24c5a317c3a10c5e18cc1d585b4947f0dc417d834b1896062c815458386e20bec10985828c670dc417d85a906464ccc15291e9168118be1d085b307570bec1d588390dae02022c1c34b18960b5e0c580f4816302c430482d707420f2639c8ca485af02c41d086090c5a0b5c8d78a0e85af02c43048537167e2c8c05883c911be2cec1d08609230e2c2c1ab8c5b16920b744628a2711a22d344488697147e2af459e80fb2b8e2bc49c280430bce2d048509447016a1234088892f125a26644c18fdb02a20b5c2c1863287930e84058860913210a3e75a8b40816302c45a483d1074102c65a1867f169e0a3c0588b410c5e2d341e48c9d002d0f265a1867f169e0a3c058862f169a149431692ee86632d3c5a183a11f422824869428f8c5a0e840a58631169a2d0400b86d517da20e4a168ef0832718347bf40b183262cec864819316760e8414780b10c220e3c62e428f8742082e1c18a9e81632bc45a18b4104162c2c0c98b3b100a18b41d08a3f157a2a0459e95c70ee2010c1e48b2306ba0cc459f938508f20a3c5a387bd0daa29242da80b5274e45a428f851d03da02c2524c3a10daa136e41c848589363bc2198c35d0086161c450862d1c92459c05a848d1fb6264c4ce8999191e246c09889c7022a044434c91bd10ea21e43e5833120aa0b6411b43c9967a0e841bb8cd516862d0431683a1167e11e45a386d5183a410c186851f15660f2223cc7871b7d0f2681e82e48417064c59d83a1071a1d1c6748fa1153e012c5a08fa707421d1c1c68a9f1f42012c105802d169a282459f877116862c8c9c28085051e1ef43e08b470daa3c342428716851f196c4d98a7083272d0c0c98b3d051e2bc41e48b0b0eba282456f8b2287932d0c578880507422a7c110804900fe2cfc56b837116450a3eadd83a0832713541d081930c222924687419383262d0c2c384d5086e228440283a115e2012c3b8819f051e1d1c5048b3f0cb62b5c3538b2313860dec64782f715c6018c5a3428f8b0e13544508805147e2af45408b0b2b8e41dc61180430f9a0f244e6899d0d26138c147847887930d8c16e819f12062a1c71a885d0791064e5a1858709aa2284402862d074227b44f98e851b762d140c98af1033e1a9c32b865b167e17dc8b3920b091a461c25295c709b5064e26a8b4307423e84308804d1a1e0df473086a703263812687c3a118f73e8407d4b4589aa2d0c1d087710bbe3e8459f804d0c0929261be8c5c8d271984a8740f381e61a4a31cc36300861b3467986391f4a30f2331c6170dfd18763318d188b4313049e043a1968a16841d08a4906ee40745a18d4d169231ec6bc85f70c3931ee2d083a1203a2d241bb8d4d14922d0c5a28ce3299a432a616c751122d29be060883887430e842d0860918f63292214c4290dd927263a58c5887432cec2d08b431e4a27241b882fb07421d2c6528e191186439a1d0c9c914de2d342d08371168a2d245a08009292e0e842fb801a94df168417d8701002e2d024e4c5a1121b183468348238cae1a922d0c823168a27245a48d0f1f8e29bc3068d4d09421d448c285070a06159448685a094df2cec5a18f2516162c8c1ab872703f22cf407d8c2d0ee22bc4316804322b6067c6e28b3f12aa29bc7244fc793922d244118b0b1a1e2cec5918357168a1c9c0fc86090a6e2cf407d8af10086456c6e28b3f129a311c68d9279168e3b563678c389a1f343c3048c7b19cd343e1c18d4d13922d245a28b431a1e17dc6bcc67f2195343e1c18d4d13922d245a18b4525be432c30e8ce298f730345a049c99646208c5858b450e9631ec4619207142e3f0c59e861113922cfa63dced51122208c5858b231daa237459d835711b62d0c5138b4f0e962d140fc8d0f0c1a353425091852a2e140c63d8b47094a3f1c6aa4d0f90462c2c5918ed511ba2cec1ab88db1686289c5a78b4503f22cf407d87710e5a2bc463d8043033e17dc7e3919b1a1e032c6bc83389dab1d2c5a2882316162c8c7e18519167e2cf407d89c890470e1c41142e795ae0b9a411c82316461d4c5e98ce3167e426c46188dd11b62d3c59d8ed51685426e3a98ce3167e2f4c4488d4d167a2d144118b23169244045a188c511be426c5a78af10f8a276c4cf8a1aa20335344118b230cfe16e45a48b45169e432c59d8ed5a136) (ReplayFast.packedGroup 6 0x2fb42fb860916fe400c4748ad71c322cca3e5c87117da343c3e58a370c22212c1c788e90f963b0c9c747cb97da4e3c3e087cb172e1824428835529aa3fb44388cfd0f7a1b3429b8371070e393cad18b31163207b439980430d3a34566a78dc494b71b5c36c80808f9721c467e8d151fda1f049c78bed14b61f2c58c8d258d9a427a52dcbed1a2a3fb41c1860d10a11f2e5f6887119fa34547f683830f82343c5d78ad914b62a743e587cd2b461ccc0218d2513323a144f682d9138e415432d8ce316f90b6639982d90f26364a692c7c11f56568c5f6938f10e233f468a8fed070621442ee87bd09c634662528cd69a2b1a5c3e08d0f10e22fb421b88e9109638645988ad70bee2df2687c01719f32e343e08b8a915f0bec68a88af082a366a66cc0171725319e4568895172e10845d84c578c1244725f6c73917d91c4e1c486110e26405a5f6d38f17da316c0048c5698b740b45d44c57971230963df8b8a97db4e3c6cb4bd98eb62c2e37085b294ff47a40a2827107a60eda483c3031e4e241a536d0b7174d241e600904318260514483862921d6003c7e08e768bfb17f471e85d70cee402a51cc7391f1923166ff8b7490ff0dec43f8fa711d122be1f08e0706411f4e3e9937290f71c440f58cf90b6612141914711864a1c4419448618cb62f623e9c8552572108495a47d18c1a1f446838b248fa318345ac800916c60cac3e88a1b1bae374c4308b53104e26bc5478b0d03f228e403f87d30eae214418d8cd9094a35542968b5a8fa72d645ae8fef29a11f460048b630fa23ad446780d9112221ea3e8c00916c61f443e9889126ca395c733866d14d921860048b6311e62184a238b570cb622bca4a8a7f15e52186479800916c6218431a8b570cb61284457cb5916a2213c4138af290c323cc5ac944515e6413c8a88b50909f12bc2f38f608f3f428c13c879e8fa754ec79b88792a120fb4851879f8a2e1e7c31e8629285a05123e8cb6320da3fbc95c887d01b2289a06ec2fb01b91f1e0b3805f0fa21be43e38d248fa32d843e8883b16bd1f463668b590d9e2d6c388832506aa41d41c3838906e22c3459281f91eee17dc94c85b301961b8419b884b12da224460b87d12a022d8c50b8b5c8fa32d641b88b2516a20e1c586872d07121f3c7d68c17143a276c18d85f71eed1f1e0f5805f2a3e2d52388c83718ae3bc235dc71107cf36cc1f386ba8e231c443dacced01920fa42da86f1093631c2388c711023e39ec3adc6d321bd1c4608f85b48d77194c6d98ced03d61aec19386ff906e3bc4376c49b0df11aee6d981eb0ca633b42d686ec888f01dc17e86bb1b6621840f58447064e1bb637c936121bd1aee17e897b19da1edc06487c91caa20e2341cb09164e2f94592467b9cde2fb233ccdc522aa2532331ca1d10ed118e38884628ad34ac404044558bfa346c88e8c4124a6445a214c5fd0dfe0e248d780c70d76418a211cc090eb510864628663118a182421084230d06264433a87d11d661d444e486570012316c5bb44238d062314304884f13222724443888b184a11543e344218c123acc3a888c51322272421087d30dda10a40b986cf0f6a4c047378f50884318247598751118a26444e484210cea108c33d8679277215a233dc6750c123acc3a888c513922bac71e8e870aca319a211c609118a4722210c8c50c1226440048b8900122d543048eb30ea6002458986091d661d4c39088c5132227242108b7d16fe4cf416e867b115e4c8c689950513d910863048eb30ea200245b38b0b0c123acc3a987510e4223144c889c91a1e01fc210842307b21ef421c891f1846275c4898ce89a1f12bc58586091d661d4c3a88721118a26444e493951a1e344c76984389a1f308c6898b329847433c51e4bbf9bba2e2233dcea1170519e644687b51ea1108e4448887084639ba210c8c508422efc27888891a660df433d8e6f0cf20b1c611459f9a4e167a674d3d116fd316e0048039171a2be44cb8b8b20622d9a611c3032b06477260ec7471a59301e3f58bed9f36222a429c8db0c12214a5a4c61106fa4cbc4288edf0eb211ba5a3c3ff1ddd2d163398f8e95d719dc5754b4386de43d204dc8c32852378c04d4b3f8bee329259ec05510951a962bc86a4967717dc7484b0b80122e2a344c6870d112bc647082f10b363d3a56fd11109851a062ca8680950f05140594a65919239f473788869493369407783470dae1c7a49ac6730cee003a340c8cb1edd10ee20b8307087519f6340867d001d1dc64168f0f100519fe268808b0fd6159492346339eae15866ec8c4888df01342b040c387024844061912708dd08ee47087e9047618ca328c8e10ce619dc319c7e9001e0ba4416462f8c2a43ca11cc2fb0471164692883068ac3031c3088f850e26236c887446791c24844237846d035a0bbc03743ab8be613242e940eb835203aa1d0c69f0d4614c449a438b91aa1942198c73d022d0c060d788e107150b9e64e81270cd21bd2147c56d1de9049e36a8c1c80ff0e84093807f04073e840cbd5bb01f501fe1d0819707060f4403f8591040501fe03f88d1051d080e1d0807f07a22d24304819707062cec1c38b0b024e1ce436685371d66571c5a78a2701621e1410187a7168e1f048b88e131b71080e0cb807f07420f44366873901620a9437b84a30f76080c5a042a58c12)))) (q (q (q (ReplayFast.packedGroup 6 0x42f2345c6d51cd1160e3ee877c88ab1154a1e455d904e2e4a273c0c710f511564678fd0823301343028118834b1e948049211024f1de49c6411996422dd45838043041e2e7c2f685f7034a049c2eb920b0196195c08c8b63033e06d449689c506261d2c6524313973e2edc7e8899a8233482c2fb85d701e232241bb932f1122338c0698119249a1b546d2903b01de510c5c94119841e2e7c5ba8bb70b0e1c8406986570bda16e459081730d9e38fc600869f138a3a147ed8119091a1a4434586f9011615b418941b5833e0d8c0894127834a06d426383d1024e034a0dac1a50bee04645c941a58bee2c1c5ba8b2116720d740da84a508aa2ea40fc81a50b6634843ad84e70e96505a273cb2117521cb4021820f173e17b45db80d30b0e05cc27186f9133a075c27341a588aa06d40d2855d1c9111562fb820f132231741e880d303a63a3a0d2c4a3093606d42528b21160e2ce41ae85f7041e16b422a88cf0e962ef442588dd07a203b45d484cd136e2fac03791bf0ae2069222ac5ad0c5a12342fb8b75160e010c5cf85ed176e1ccc2708999138e23141c1887a836b17dc1078b9f16ea2c1c2f68b212416175c32b818d235a39242d9862d091a11545db80d30e66161c0e98fdb257a06d222ac5f70bae482c0c691ad0b66128c7248015201602bc5908b0716720d7410788cf0e96284c5de884b175223748df80ed231e0c2c5f5420f841e2edc137c6091391083e3048bb10032160c46f8b631122201406987730d9e11745ba8b210e662a7c0f182ff0dea1be439c8845244a0c8405a83bb02c6128c06385ad10d2356c58392bf04de010c1b181d503da083c6e2895519e6357c4c28fb107da33dc06581110bce2e1484b929308a92ec62c1880501a61b3c54f8bb0978f19a43474bb181da02c46ad884503d621ec37c849b01012a7e40280d302e600445c945838c12160a431cb850bce218a52ac7391c31218e5c28b3901aa12bc90f477391a233fa36cc1a9192111763098536883b0ec420f841d001d0f6646d8a548533273c79040d381a6182422e88d107b214644c889591a26012caab911d0531160e4258c0d172511765d88bb7177a1e1c0698609090603b429b8b75223a2d8c3e98003164211743998db90e721b3462e8ec313da27d469a8ca506aa2c1c4a88903054a2ce40218abf19d6371403f849b094607b43dd87c92816020222ec0d30c1244743b98d911949034e5cf8cd9257a034c58381b308ba2dd45db8b210e66161c02185ed09062ec45de87871b1a27b474284e3094a13942468dd30b061ce45d48ddd1b222ce22c1c48316ea2ec45db8bbd0f0e1ccc6c689ed1ba6160c5d48d9f1bba2e1459f8b388b071b349108ceb147255cc24781e32ace429a22ecbb1176e2ef43c392bd173e1d4c5048387170a21346cf8d2511d106ce28c8e8f1a99034e1c4861118ba006c5c940cf81a6033c5ee418191a60e0c1f0846d08ea060422e81b28ad334a44f944838b06003421087bd17da2a7c612886300562f1c63d8b630c123254590832b0db2260c55f807f05fa10845c9944717d220e424185688db31084304885107122c1c64a8b211bae33f40f687190db21b5c0408be9172531ee0068bed29a930760459324978f0034210858316722fb43048ca48057160c0068421005518662128ec4898b0ddc30c959d097649440608a5d06960d34863800e801b003427e8c2480572e4c004801717790036612800d18f61314015800916aa012c2628bed184a00ac0048b67170e2be460e8f0116250036015800916ce00ac0048b87098a2fb4015837d00122f1c0068af8978f13145e3802a801b1ef45f68c2506fa012c00680091626307654f85ed0b0e30945f687bd00860d8c60e4d2986c6010c399819f0bda161c6af8c851b7604547ed8df91a3302d46be48f78e6623dc38b4c1d8e661b3466b88f791ee1c62015c4c50b062fb40158d191c3123de25281ed11ed0df61be8a368057160c5ba802b164213145b18bed1672307458386111096346666c88e8983b0d5c54f873305ba400c4318583170a177c0cf804301aa2e4c0898017125e2ef472093451b2500ae2628c2517da3e840258f00801b00ac60e820d06f634a441b834b053e0032262cc2517da34942624d0f8d9a4372262c38317da30943de838f0d9a1c640f68cd7094a218c54f85831aa23174a6685dd16ea400c5838b21170a161c399804309c6264c5fb855519fa084c2e280cb19ee0bec9288451098a0204191438f871e28da67ecb85208a2ce2431cc250d9a2fb461287bd10c61a3a62dc8e91f8523de27188f71b89309654f858318b600245c48a9f0b06316c0048c24953f160c6cb431b85fa338c2fb883906361f2e2fb875b0b661ba419345838f96160c6878bb48b07215443887cb1eb226a49c78bed0f7a33f47f694d5200635e45bf92c90bc60e0c25a8a9f0096378c4798d1916660bec7d385830ff2335c36680a71a6a07ac25286f12ace171c2da80cb0102131411c4d198f963d64438900316fe178c964938f0f7a34647b04de397da4e3c67e8fed07061f2c43894d51af24b2442a92bd1436378c79e83cb05fa37fe74088389bc739b49c74d7997da33f47f68d778706338a67eccf910e2215421b938f17da33f442588e91a9f21445f483111a67296c41c4cfd90e210dc42a87cb1eb2) (ReplayFast.packedGroup 6 0xf84a758ac08c2f0d541b2832107c22b0213dc5f10a19049e110827b18422b9435b8617196a049c5174819a422191c40c48158bd617bc2f08ac512022ac2093c095012e0e0c66883d129aa214456e85dd19b627144e38e851c8220543c281271472339624690b499b717745688ae91efa196c2fb8ac8996b32d466d8ae0996b30845cf461798422b9430b8a2f90762b8230bc61719b63084572827b0d6e0f4456e8ac10daa088465a804d217a1c4c0358ab106c628bca75922907820fb456690a31579336e13d83d115ba08843998ac5196b1a443804c4f90e2314230bcac104f60f4456e8617189e1ccc22e8ac48c2f0d541b188510c2e2ac2627c3d115ba10845748ac104f6308435b8ae50daa28bca75922907760f041f683fb157a3b5c8d486ea8d6f2b9435b8ac10fa622ac1e88ae08d6f224425a8ae11152224c35b45838f361b542c14c218daa09ec3d1853917530f9c4bd4539a0023b343d186f3297e14e46d992ee93c31b543d186f3200203644f08ef8945f09ec36a80950122260c4c289511c8208dc627909892a72b048488acc92034a1c564471595a217b42ef8ab117e22b2235bcae91ab22b42249c4930b65144e2f4850d818e2ac213dc50d0e722b8439d8ac50e6e1c8413d85131a9217ac568851b818e254c5cf427b8e722b841b4827b1561144e56e8ae10daa02540488097175228047208cf3133208dc7f984e503da075c24686b712021be492f8ec084f7143439c8ae106aa0d941af8ac115720bec5178cfb17621c5410982150a36003c192832303d60f2c908827b0a261dfa5d8c6d50e3e49341a7451b8daa1c5410982150172003c28d877a8a1b1cec562873715ba1ce457087210daa20e42528091012e3bc417d84c715722b241af85e509c614345d4ce0f1122229c67f8ae4973f20ec57241858d9e06125bac2fb23552d8e77889c0931b0e0479645fb83be4b5a2aec271076d13de3678c9d0fe6245a244c06f2222350a189c8d1109903b618986091fca03b20efcb9301a70c4c30481df204a034a0efc0ed062618d40ef860915b6034e4e480d283bf077c0f38df6862703b418991870912034c18980ed0ea605cc36786f50de6077c0f3849b094601bc3bc85b109ee2e4a244c0ed131a0c4e2ae80ed06261d1c1e8848901a623a403186d501b220e45c98ef109ee17ea2aec0ed06261d1c5d880d30daa427a189c60d0c22012c07695570aba0c4a5a7c38d160f1d4c870431397260c4c46780d319fe210c06c89e086272e7c3088b0716c6067c5d4860d16ea336c2ee80ed177a2e4c27b8c2101a623a46728b392216267c5a789c5196a483c32b831299cb0bec70c90431e4e20e40408e230b6930865de80ed0eb22edc07687590c1a184402583870b7e2e7c66d8b0716c62e4c27b85f7167240348858b4f241e1e7c7978c208bf7147c81e8ce48b4317ec2d04c298e5a30a26c8c79b15b535f63c2878d0dea1b3c5d6437591c20dd256dc6cf2a3d050633a88cd02822b6a6acc8cd0fde106256dc8cd1ab22b6c0074d7991921fb43f24bdd954a298c5ee44199112221c20c8e6e9abb1d3c8d24d11971e22a45c34685ab5e1a1267ecb7f115a2de2673c8891aba1fd42484cd9971a22b45c34cd7871a3c5a666cb55203a2caa648c8ad112a31ee574842115a1284e5098acc985312bc3e790ee970b00245484b018e6a1382100c2fb1b0e019c10044f789ee2e14580800901da2ede1bd90e0970b002431f8b3d0e724b5a322c145076d13de0048645167a13dc31f8bbc967b002408b8b8501d913de322800909ee1b4c3678bb701da19040698ca923d218f431a8a3103ce0bb472584a10096094410f808b0596167421544f789ee002459e8bb701a647a464e81e72a3d2ede00492e2967b002442a8b3c89ef215400492d7001213dc0764645976e1914580c63f160113de8f4864109ed191600480ed0d9a1d4c3228635184b12245f5c3d111d12ede36680090c7e2c040768753213d2ec676780ec970b1d4c08b4b3d81da4b5a194d27f0652017ca8f4b218b5a169c43d4b0180124b5a553d3431fae18a254fc737022d284e3a1811689ff17d48bb906b0b663484024808100de12e427f499b8de655cc3dd47f38e76045a3d4c3e7211919a625083e70c8716d43ad80c919da344443746138a2e1ea4321942489db1ee46148c3c89d302e42d944c58c7e21b20e4c6cf2a3e19a426280091072072405590670b6623a459e44c58bee1b3ca8f94bf0cd2145c26281eb03c601bc09d9478898b1b3ca8f94bf0a3a19a487e82e4834b184c67341278d9e1d441c1918d034a05cc37a86f303d6127c24a89392422049c03741a58ea20e0c8c6869118ba131466284bb09d206943f944c58ea21a441c18db103d6535462e899b0fe6131427694410fe2335a4cdc7510706463424f8495242201bc3bc80dc8b2f2c345928b591fde2a9a11fc727143628746e98e41252a08fc4af420f96362c045998dcb16fd04663a88ccc81db03b408c80d3041e1b3c3a881b30f46245a076c1190ea218342508d4d01da461465485071c96165c4ba48c58ef216c2431c30910711a4617d916f1de113fe2a084fe8abb4074a4b80d2823315745838b7502322c843488ba90e5a218c5c9837101da525c069874b1952029c69a81eb0dd21d6ca3b469187a21b3439c80d301da)) (q (ReplayFast.packedGroup 6 0x2b940d388c115d20e9455c83611562185c3e2855b15a90e9604d8ab503d208ba0f2ce411332184c84c41a799c22b32070cc4f01362ad41aa846f01c22ac41b08ab9173e0bc466183e111ae32ec23a841524b5038604d8ab505e20d540708ab905f620ec572822f07c23ea446b8cbb03ca321c9288e5b0b1e1a82070cae908de2b44355809b156a03841aa832b0e2648445cf82f111ae32ec23a8f130356069c2ce83a5190e4972389cae908de2b44355832b01362ad4178835510762b941f088d70f6611b423a94851e26069c2a0925d07491ade04d8ab50e421ca456a8ca91a1d1aae04d8ec715691a8641e809b156a284c41a446f88de2ae41ad8ac114f62e7a30bc89b01362ad40708ac50e5e025404b881313d2323c5f193e7157911be04d8ab508de2ac41b38ac105f620ec4e0864715ca1edc47a46138f7a026c55a8091012e1f043e28ad915aa083436a871f1a5a12943a484e3158916ee08b8acc8a271d54667446f81362ad4100c2fb024f031c5eb81e5244d026e04d8ae108de22d41af836506d22ae45608ab104022b2409385dd0bca17842898ac515a220645a1412784022b2404d8ae108de0d945608c510126025c2dd8ad1113a196c35389c71c82049c41d8add18ea2b922ddc09b15c211bc1b4851b8a362ac2093cc5100e201cc0288075009e014c0938a5701362b843958095012e1f14409420181362b84237836915620d7c55c88b506aa049c1108d870402071430b8b9e8a1b0c0c8bc446f81362b84286846f173d1436628807100e6014403a804f00a6049c52b809b15c21cac56e889b0f8a42644f689e91ba634fc64788410bba467438286570b7612942e98ac888df11bc5688125159911be628807100e6014403a804f00a6049c52b809b15c21cac44e846f19e6280442085dd0bd60f9c807446f98a2026c570889d00e201cc0288075009e014c0938a570e56025404882371fe607e40eb8ab9045e2b0423786b707ae25fc55e8c8f07ea27545668d9115b111be038807300a201d40278053024e295c04a809101362b84395823703f22ae417d8ff303ae314444e809306420c9c1b780b5156217bc6b18840845f0bec1f092e6811f0bec047409b81362b94237822f15a111be2378ac501362b944678add00e201cc0288075009e014c0938a57159a314484880170c7e1f144508ac11ce62af481a86cf0c2647c226fc04d0c221c4c64580fa88df026c572860d20ca2b32117c8d11d6a2b3204dc09b045e117442a8acd001206ca117c22f1592026c56e8c9100e201cc0288075009e014c0938a570e4e2b142378ad1182a3142237c07100e6014403a804f00a6295c2578091012e108457487c5213227b45668e85288e123426f422f81362b74648807100e6014403a804f00a6049c52b8727012a0244117895108de108488f8ae915821f1484c89e9191e10a443b8ab107da0fec1b18ab929f208da237c22f12a21434742809b15ba3244038807300a201d40278053024e295c39388550442024404b8c4f15d21f1484c89e91e36323c562846f10ea3f14271450d80e201cc0288075009e014c0938a5701362b74393809501220d541b8823703f22ae2237cac5009a1c52117c09b15ba3244038807300a201d40278053024e295c3938095012e27b440987c518a1026e04d86e71581026e110843701360d541b1835715622ae476f846e81373084038807300a201d40278053024e295c110822f29d648a41dd83c107da2af417e850d15720fec574809b0842230c44588891dee3aea286c2fd1b1e38040e2821901160b0c20e422f984201c4039805100ea013c029812714ae0254048898312fe2544647850d0e421cb4562860d142e2ba43508ca503ae2ae40fc822e8d4301c4039805100ea013c029812714ae088473c95690bfa35bc55c45fd86e2029a286c951125a01c4039805100ea013c029812714ae025404880931fe608dc0eb81ed03f22ae417d837118960c9406580b502161432093c29b04420bec09385fd032e2b822fec12705363bc441d8ae509b3126c3d4412785360bec55c82fd157a014403a805300e6013c03881272ad2136444885fd15ca32d4570880f0d422b0446088d715d22b743e0840122e2384c84c46a1824e0a6c17e8abd05f62ae426c85fd15ca32d4570880f11222a6c04a809307de11244c18d3f1a9221022fec4d911220a6c17d8ab905fa2af4028807500a601cc0278071024e55a404a8097145e0f4456e84830f0e20444f485fd191e2b045f188c715d1136626c8ae1173e240456e84d915c22ac46a4880f05360bec55c8ef1153620dc3508a03114e2102350cdbb1abe024404980970226032c06a8ac9098e175c4a085db268e195c31686ab0d422b42480c4d9145e2b944b98c7d18162b32407c29b04421c8439a89f489b3240414d883700a201d40298073009e01c409395690442025404b88050906163456084d90bfa203c390873313eb1a4456245fd85360bf455e82fb15720fbc5588ef113da27d46eb89031b0648045648ad1098e17f226cc7850f0e2b9439c84d895370a6c17d8ab915360d745584a9b85360bec45a8ae106aa088454d80fa916b0d7c17d8ab8914f229c45a88b319f72b945608a7b15a132d600b8acc98f72b4444b8c50984322c444c8c7a9473228c45c8c7a92030f4456e46b78776) (ReplayFast.packedGroup 6 0x2545688cdb041202644e183ed191e490c6d78ab915b2100436a89051579025602c8ae101362ad43a38d66805b0164570809b156a1d1c0168c9715a100b604d8ab500b22b843a3802d195a2b02016c02d086e1a5c628887100b22b8404d8c25156900b6628809b156a01645708747012a0c4c016916d15a22b042ee80d9157a0fd404c8a09159102660498097041227c4678409581362ad402c838715c1016604d8ab501ce016456c86cf01c201963aa891680b3026456e807100e6014403a804f00a606dc52b8723114e01640f68095012e1efc0328bfe81c3026c55a8ac503d2026456e807100e6014403a804f00a606dc52b872301ce229c02c80e121ba1be4120848d01d24d2c85a41b781ce026c55a818b8d9a256a074c09b156a07a413d871081cf026c55a80e715820dfc0f4883b0e22397c57240e781322b74453805903da03a455c80e1012a024c0738abd07de140474d40e781ce1edc5cf40e781362ad40f487c9019233b45cf409981321eb45cf40998316026456080e701362ad43a7805903da03a455c80e1012a024c10f8ae9036e0fb422489831bae3a6c2898abc843f062c04c8ac101362ad43a780e9157201d4039807100a6013c028830112fe43746878c8f0d9e295c70f9568836f232415e87e48317039c04d8ab50e9e23841788a2b173e05063d68cb307e5026644880e701362ad43a7805901d22b0444f88ab15d22b943d68247057a298404c81e1043d039e56880e702822b04628805903da03a455c80e10602342c4c141418282235c5cf414182822e7a0abc5f50ff5050604d8ab50e9e1eb48838dcf01362ad4178841529bd039e04d8ab50e9e224445b889d11522b045748ae503160bc43d681571966367202ccc5100b2227444f889319f5016604d8ab502821cf40a0809b156a349424c8ac908ea2b4402c8ac501c22b040738ab10be217cc0db8e4d0e5e346c35b8adc836f03840488093140628146af890302260c04065894915d1039e0a0849908ea2b4456485ff01d22ae40db83fb07de2ba455e86752b6a039a0dbc5ff01d22ae40708095012611244c18dd70eea156c2ea414188ea2b4402c8ac5028217c428d414180e201cc0288075009e014c52b847515a203a455c814115ba0e940db8ae90a262af425e83ed07de095456044bd88ea2b440a08add036e2ba402c8ac50e5203844208a05120648a456082551ae612f20dbc14115ba01645628729012e02440708841140226642718a05120627e45fb8c8f01d22ae41808ac104aa0fb40db88768ab719ac566430181d22ae4070809501260fec224425580b211d4568809b156a0c04178804b06fe09521d2c83d0b75050602c8ac50e5203844208a05120628047208499159211d45688095012642641d287bd0f7e2ba456c86750282223c7328ac089330164562847509322b42062c60b018912660748ab901c2026c55a883b15ca25640f48ab102ba03543ad80c9093233b44ad8ad488eb03a455c809b156a024c04b8475041220ec7cc8ae5156207a4063815c88eb016456285eb01c2026c55a809101262b2441d8ae503d20f9c93d8ab102ba02d43ad80c9022a25f4676892f15ba1be44cc872f19c905761f385b50946126c8528c7080b311d456880590ab62b5404d8ab50d9a057463484a5159217841048e3b1ef9156e02c8415158231440748ab901c220f41fd922912fe323c70f8acd09ee2b62289c8c914ca39f43f5867a88eb32645cf446f8eb616d2211c75503d20c8441b8cb71de1105604d8ab510762b941f08755253607a425083ab8eb61bda02ccc511122026c55a889d113e224c44d8ad115822b9402c8adc874b038404a80970e52210450087c51c8506de3818332831722cc454889d15ba2b9457487ad191903a6074809b156a042e0f48e0281d3026c55a81a701c22ac4049809101d2026c55a8603016a04546af8a03125e26640858ad106da01d4039807100a6013c04b8051158a062c47d8a570e523934272883b116612343ad8ae5036e2b72104c65b18a1042e558809b156a042c0c581a786da1d54870418b9562026c55a81a7248648ec0c5902b01ea4f5c30141a7958a03a4070809b156a024403a807300e2014c049804f00a2295c3949433133a246c08a80b50c05042e07480e1012201d4039807100a6024c027809700a217cc575810b0ce62d142e985d507562b1425280cb14ae1ca42718fcb0225042e07480e101362ad40488093001e48d4104842707da49446578ae91582032c44f922922d6044a074c2fb01362ad41b680e10122024c2ee80e9156217bc2f885e915a22b145648aeb168a003c6b592350412109c1f69251195e2ba456080cb113e48a44c1892d021602d42d8908f064a471c19140e985f6026c55a80e9159217840938ad081d3177404d8ab506da108c56888150bd603a2070c09b156a0d542378ad101c22b041b3835b15622ae40d385dd0bc217ac56480e981d22b120d3c1a715ba0384560835b15720d5404d8ab50e9e43820d3c0e115820d6c55c8367156211bc56888b701362ad403a807300e2014c027805118a2069c56483071b0e0fb41068a570e461f140f28662834f31440708ac106b62ae42378ad1116e0d5404d8ab50126025c32d86a7138e270c0f28c8f0e5e2b8c5628ad90d9e144a070c35501362ad40708add1076))) (q (q (ReplayFast.packedGroup 6 0x9ee0188033033e0d642f1811284af026c22e8a88849f01d454c809b1c6e2a2204dc10d151a026c2f38a75104e2a4204dc10d151a2e14556825709aa01d454c8033006e026c53a8fa114f21ccc1278a950cb6416c7c0424f84ae01d454c809b14ea3e8453c87330c2200d4018803321562a1439c8c5d1bce0d5433c8a7c81372e14556810d151a00c401b809b0cb62a4454a9447091a093c270899d026209ea127c60904ae1ccc1278a7881370434546825709aa00cc01b85c7136a33cc4cc827b152a026c7c0427b84ae01d454c80350062315c3048a85230e29e41b187331b89095e550807507a22a6212acd2912a9093e03a918715310436086807515321ce43668125870e132c41c410d80ea335454c409b80ea2a64018803707a22a84399858714f249f426e4075821a026c03a8a8d024a1c847e142419112221c9808688824b3d7c4ec897100ea2a34086809b006a00cc09286a9043f0dc466f4125813601d45468807021b026c03a8a8d006200dc552883b15520f9c334927b151229d439485f11ebe275c64284e1091a190a074c3cb05fa55b494f86888137026c55280e9021a236404b410d952a043404d8aa500ea2a342fa8d3d07ce025a086c21f024a026c5528a890bd63e040868992843f026c55280e91542235c04b41e58dee1bec41b86d30da232a43bc8326823b07a41bf82f10e9e463412b824f03ca4a6ca008423251a012c08e866683cb0dfc3a781e905e2095c8c6921107be1ebc61f86fb0da249fc24f80b900950496074809b154a1c8439187290e562a845448a7903d20dfc21192110f5e3bea074c09b154a087c55480e90e421c8c394872b15422a246518a7881d32a1404d8aa501d229f41ad8035006600dc516870881d3087c5548a8501362a9403a8a8d006a00c412081e514f21cac07488bd024a2a82074c0e90136087c55488eb0f5a09545d48a8084ab026c5568aa503ca29e439582fb150a224401b83f52a861c0454e40e983ca29e403a8a8d0136087c5548241150a22fc46a8aad01d22a820f2c21f15522a1404d8aa5112207a4a0083d71502095454a88bf11aa2ab455087c5275e079212ac075151a087c55481e92802095453a83d715020eec30180b5013609045428aa5112200c401985ef022224b46af898314062b2c4208aad117a3b9212ac60306da3024ab580b884832a14552836706ca29d48688a78843f026c049420985f600c401981e9034e180c5eb8a89016a29d42f8811083cb00d401b8723258906de5c28aac81d300d401880370f8a1c9c38580e79856371204dc09b14f200d401b80e71552233c45d88d301b22a845568a8515021f143938e170f71039e04d8a79006a00c40738aad1186231c5508a850e4e03a453a8363024b37144a6810d988e3d7a074c09b084201d454693f3009a04aa073c09b14f2224403a8a8d006a00c401b80e7152a236c46f8aa1150a1f14393870b13b2305c0988a1d1b8a21dc1b1835707da29d41838a7c81cf01d454686fd1522209c2fb8a7501ce1974422948923d2533c00d40e780ea2a342fb8035006600dc6718ca506aa0e0c53e8a8507f60ce44b68dd7182e260c6aa8ac7153a0386728807e813701d454686fd1c5602661c38b0680eb01d45484095a022079c6d9407580ea2a9404a8a950bc243c403a8aa5012a2a542f08009155a00dc019865b0b8e00d44da8c171aaa2a7439484f71511025e41d8aa8812b01d455280951552025c8418a890bca43c204bc723024a2a8204ac075012720ec552407580122ab403a8035006200dc0498609288e18d4246809515421f1489b8a75012e1c2c4eb8c851a7a2a242f384e0812f1c9469e8a88812b182462c409380122ab403a8035006e2a5432d8093136a26e44798c1712e2271450d8d55153a025455088cf1552025c44b8a7519e2178c1f6809914fa19645429057033e01fc351862d120d02660048aad006a00cc746879f00fd025e308837d14fa3e5c6d68a84812b00d401b8c76812700245568a950123196c01980370b9101d603a8aa50e4200d401b874b0ea22a840498a9514460242049c075154a303454840919512177c7c040758dfa20f408b8a9080e71b4c36884e880e304ec059405996ae2e6458a92ed1b89014e5c688cf171d01465f18c4310e9013e36a87ef0e321c5c00488391e9a32c4290877d00da10fa00fc02d003e00c44af402d959a02540169083158900b6566805915c200b404a9447091a2fa405a860901d20384564807100e6014403a804f00a6295c04d8ab50122024c04b84af0bce13744ce891b021a03547448ab8812b0164570802d01ce2b9462880e901c22b2404a807100e6014403a804f00a6295c04d8ab50126025c56882090bc63df441f809913862b646478a710f7a1f1456e832f15822b5c1fa8ab92a622af2074cab100b22b844138acc81cf01645708acd01ce209c55840e781c22b2402c8ae1159a3ad44688ad1041242445608c51119e2b7404a807100e6014403a804f00a600b452b809b156a178c56b8f7d1572271c0f2875d0e4a2b12070c05915c2026c5048ab4812b0164570809515ca233c56e8a3912a5025663d805915c2026c55a8c211582324456e8759071a214a016c05915c2026c55a8747005a22446d4402d98a221c404d8ab500b22b843a3802d159232541e885dd15ba) (ReplayFast.packedGroup 6 0x20ec1f68675054e19a40149397273e0dac7b186790c7a47a40f592e88cf305549d18f8882ab547c69a81eb29122a7c3f9806f0b5e152c3578f42805317a41d481550d9e4f54014800e8cd30fb4334862323d207aca1b875b2a3d19a61f69397273e0dac311910923d23e2401b42a7907620f400492d70cea19a4153467585fa0bec9cf42a7801220ec64e8baf107a4b5c33a8ca928062ed43c283ed233a28644ee876b04b20a9c8cf85e900be188a153c83d00124b5c41d8c9d0cea32a49cb939f0cf20a9c03686de854f1eec15392e88cf3151c37892e88ceb01ac064833b09361bc477887c90ce919a641e800925ae20ec32b866900d61904064833b2afe1bc433ad34d272d19a632b83ed107a002496b883b1952188c315863500be0c2c8f488e3259a45dc151829d1da2467c23893968a532e0c2f98b9c804b14a4012416d8f8a05b443a8a1b1432374c4ee87050aae3cea333c2a705523274333849b1de2345c19346678c6a16d4a23875b022e55ca234c6350cc6148c2b180890d821b0c2348ffc8cc718d4950465d828a2a9a321c6cd2a3d020e24180828c5f1b4436980b88c3f03240ae46178f5e1bea2f4d5750bd217849478613a55a05122f4c9052aea11bc2f0d1e90c7a187c1e990e51396020220fc1e30fe61bda1d9d18f0765020e0418bac87530ea420f85e11ca200641d4841f028656fa1d4c143010e4ab41d491e928f240f40c785c90b6a178428a851f00de09f40b1912a8bc34ab44348ec48b93126c434928e8753050c2e4849b061221a41d490e28b93050ca268009028602240c786250bc21ce43a5831517ce55d4ad3441f8286107c207818f0c4a1724a3c45e1811255cc17c86d12b4d172631e90e503d646446f885ad0eb60cc437b45c78da21b4c32245bb828a18a213cc279231e09c40a28e468b43232c20b888c8b1f1e3c3c6832e833b2f8495b4199833a06643e1832e8abf2e1c82c8b548ab71f1449b8fc88a3730dc5bd42bd857a2d92146c72d16cd076614681d88a270d5c607450196ee2c4c45187c503f23e4c4e944f783f243b443a402d805a2f7211fc02d0f29068601681a0806300c4016823e819f00c401680ce89e700c40169122874300c401683a089d300b4018855e824700b409143f180620fc2099c031005a04ca26ec031005a24a2196c0310659131601684f283b300c40ec4101805a00c408044bd806200b43ea412f805a00c409744998062268a249c031005a4152003c031000d11d6018802d17b51056018802d12310fce016803112290e96018802d121d01e6018802d00f10e7e016891080bb00b402e4379805a242a197c02d12110c4e06a8e5c86030b5c3e841498c7e4bbc0a4906685af2d5c4308b52857b2d4456b8af484f7005c59542738e96095e6548d34849f1cb448f4209869e0b5c1a541b7a22243ea0a6c1891d7504365968b25117222c459988cf166d035e3a486d501ad02fe41d8b908137183c048409787320e7c0a689ba812343e477880c7092501ee0d7862e80eb3f84364403181222a940188096806f07ac59086f8806b3bc405f4033a9be21bc1778db2806300d40188a8507c200ca01ac035152a00c4542807515321e143d687a315422a7401b88c1155a1f0404d926d00f6177415e8c7315c5026e0488aa511662a242f5872f1b1a50847c040938e5e363203dca8d00ea2a64366873b217100de75a8a90806b00c4542807b152100ce2628a9080630244552809701222a9401b8a7d06b61b740498091154a00dc53e835b00ea2a6401a8031006625b467986cd01362a84824894303ae2a2439a8e8a8137024c0488aa5006e29f41ad803500621cc46e2409381262aa453c809b14ea0244552803714fa0d6c03a8a99006a00c4019833712de35240f48d5f022202d40ae409b836e031c01b8a7d01222a9401a803307f6362c4b7891301362a545488093155243448338a8d0bba0af2049c0910125026e06383850c1621ea01bc1b701222a940188033006e227c04d8a7906ca04345468209152a17cc1278a7504ae2a2439a92310be2393405a8a01133237bc580425780ea2a642d08a90849f17cc5758075153237cc7a98d8684130244552810d151a01d454c82090bd617bc5448ff714e908260488aa5021a2a3404d8a7906ca227c03a8a99006200cc1048a75036a357c50186cd04f621045448721217108260488aa5021a2a3404d8a7906ca227c03a8a99006a00c401b8ff70d9a2a2439a8e0f04e6093a086c091154a026c53c889f006200cc0868a950bc20af432d89b911e6246c50d81b520ae20ec53a8a8115520c0c1eb8b42821b026c53c820901222a9444f825714ea043413dc07515321b340488aa506ca00d401880370e6a383c91782739402075c67989991b8a2c04550848d0e6e1bda12bc091154a0d94019803704ae2a246e08e0e84af0244552807515323fe404b424f81222a9401a80310e6a255c707420981222a942f2810d849e2a2204dc07515321cf404d8a7506f2438204dc091154a0d9c04d8091154a24ac104409b81222a9403a8a9904e61ef4366889f191e38c46008a80812306dc12b8a950136155408680911519093e8418a908137093c54280751532026c1058a88849f24ac04d8a89021a2a3403a8a99049e29f412b8a9504f656ec53a42bd806600dc2e3865b036d)) (q (ReplayFast.packedGroup 6 0xbec22094972a3503b643886110bee182430687210a3623a470c80ed161a2bb45848ad7162103b6390860d0bee5374304887111d2386407686cd0de61bd424d81e31f2232ac60e897881db1c8430694dd01da1844390860d0c1221c44748e19151e537436685f70946126c2d586f10f92168c3998f7a81db182443888e9109a1b346759573063a0c3c2da87012065004639084ef01da10840ef89c90e42535442883551096224412280290cd25374251849b0d9a32941c48ef101620a942d1867b161a2c241fd801101061eec7ff82a9053a07b419381d5010100460088b128cf71c8442886cd01620a94652842103be2724a6a835510962244014873323aa2d74599867b00fe1aa404186ab9a3642f2354cb3318da3ffc5108227120630122d1caf5161e2dbc5938b5105ba0fec2d1867b8f92032404090bd00de020ca1f940a8b472d4403f8c05130627dc6eb8d8316c903b639088511096168c076838311d200245fd8b6700121ccc589451b96d22c543998b9881db168c1e880ed16d22c54146c72d172903b612285a30cd2126c778872110a20e2465283d1142e03b442588dd09460d54448828d0d9e1d6c37485b10f920c9c316807f144e0eec3508dd70cf6512c06589b7218224c428d46a192ee260c508839921161d9442f428d87a209cc06485b10c822e241468b128cf724b46eb867b0d421a965778b27164a3efc58446a1866e4734ab0467ba7fa0cd459746698e42214433486758b66348412bc75b04ad19a639094dd19d60c742d945a38e4213ba122c721005214245dc85a3174e19a44258891048a2c7c396872716e62ed4250920711b623fc8268bbd173a4c845c88d3d210216cc31686d10da602a431580b90cae012471c86a50a0d09163908851174e28c47448cd70b6e2ed43928b73094216bc69082450cea19e68418b908ceb06cc0048654848b12842a48541048a40422dbc84b11b616da334c0291772168c5d385dd0c1a18242fb861116e651bc3968725163e2ed47678d031d9e2e0c5ce837b21b22ef4a1e92cd12624e5c181870108822eba321c4192aad168e01485a3177116de50b8bd08857081c731429f80d210ac14f8c3e8b471c841e88bb50a522c7c3998b730aaf1834277452983d2461c1c38e330b561c4215bc2b729d1142e2ab854f09c5109e063836f0bf221ea20cc74f078b0db4870429192ea4ba2061c06900d616d42d981610c36396c1c080c31de21ff409041e58946126c908806f1de255ba093c4270789002e0f4889100da049c368848f09361be40f282a324be4dcc438837f001634741488418824f01a403681e911223bc45b1812726e6012c3a78ca905da3f540f0825111da20b2102c205294107960f4874f0a161bec0f2805f0b69142e064875b19521be40f5911100de16642a544ef894216cc3ad9080856703243ad82b300dd12ae0f487552021107e1fa9020867f17741f385af0b62128c06490a523e90cc664187e91c36003a194c74d20210c7e367877a854f128c2a5425d8c1e16da0d1d2ef09460a9a014c1a30052142412e82a787ce16bc2da80c90eb634d437c81eb03c60c7c037808110de152c247882509de1af42b285a284bb00a40d183e7023d068e014809387ce1ed2038c6f10b6900a641d883d0a122e440048071012600a492f909319520cec68d849b0de202367788c44805320ec41e8093291e2c14284802900e20a9c5198b730be2012c64e8baf0f0a002496b832910ee286c50c8a1d144223cc69f89dd1c82240c3b581a3176a1cbc0468e4d101a07a419883551dd5068e12c883b107a523c58282a714662dcc2f88697193a2ebc00492d7100a32a43d887af01920cec68d8fb909361bc42948b4d1de20c942558c6104be0974193934d06aa0fcc1dd8b611c1e25840d18442865332745d780090a120ca2049c509005201c4153883b193a2ebc41e800925ae4b740498329a8061d9c65487af01920cec24d86f11de21f241938b4d077605641cc86271266195c68f4093907a002496b92dd10762e741538c9d175e1e1443b8a1b1432287451088f31a7e277472089030ed609640498ca90f621ebc064833b1f7216c4250849b0de22d342ee8b731de20c94193934d06aa0eec5b08e0f15962c7c5058b04812720f400492d725ba20ec5ce8bb501262dcc69e84a1290641ac3f985dd0b6a2e0c966833f0eb617040d3841f13361294024921501010a9e41d8c9d175e1e1441e800925ae18d42a4864123d22e7496e8ca9176a500c8b88a1d1c8205540498b7309421fcc4cd4155906e1d6c15a40718052002441d883d00e2055431a91e9054e4b340f586432a3e045c36886d30df618ac275850a82ab188c038c029107620f432b82a7065219a40f48b1f00e219d4064875b02a919d641e800925ae20ec2d885b50bba1284251849b16e601bc7788f6321262d8443c8365145101c60f1830f063a0c642d885b50942128c24d806f027601c40b485cd02361acc30d466995b6190ca8f85e9022e20dc36886d30eb64da437d8629064e311409d83ea865300a432b82a7107a002496b883b00d207ac0aa8adb0c8620dc3ad85e9264218a41938b4d10fa04b41dd891c854f20f400492d7107618d48f48b9d25ba07ac43c86432a3e286c5d381170eb634fc808832916e60d542f58729108100a641e800925ae) (ReplayFast.packedGroup 6 0x17742da84a109362dc4778822b175a1f3c7cf8b810be620e496986e91db20c9c6228a190776107c5af422b8d9e083e64e90cc8347188c87485e9015b1b3c85e409d9cb22f92006c00d0e720034284809d08c60a6c2478ef0813b00a45c081a3160602b4006873b0e7a2dc458e8e6d166a083c1ae80d5008617740148509016a16a4088892b0aaa02746de420f834602b4006873b0c3600a414d8ef1171e126c31a85b4834702b430885f90c16183c0308029001a1cf458e8737176639b459a81a316be083c06385b529122e3a107c6cd00522ee45b88b9b033a2e043168ddb139a24144818abf1695068e01480c70a124f9c1c0871103d61bbc0d141f1870a49da0d0c0810b6105e604080b2815b00a4056800d0e762dc439e8b1d03422c0c0218d490e6e1b3400585091cda283c59a8b8106ba035410780b5019204448b4892f125607b40fa81f113322fdc2aa850b182236f42538eb102f2195c0ce84a5005a356c24780a100da07aca058663171d083e43d85b10b660e4c2a2849b0dde4e220d0c6cd044e139a056c7390019013e95c84210b49003603080ad0a121b341e8852902b61e142ab804d03ca08ac2ee86090c2220e448294cb1cda3bc403f8cab09361294ab986f70dbe0c3c18b8d510b6a40cc00681df0fde013cad58782801b22442ab852907a2002c28488711eda003410781a1143628744798e410b82202ca2e8b78845702b43668851044f20e47788311179d079630285f7141d06ae04580872b9106860ef92bd10e9048657b8b531b422d92061ca8f17322da46f68afb16ae2c540218d14815b01840148bb90d9a056c3c280ad107200a45af86cd0a120bf47788b4b091e126c26384a52ae61bdc5c0830f062e21ec2da85dd0c5a44440ce93630b8227fc4c740ad8d9a056c3c280291772298c2848437213e20e417e8ef105f61a442658b4b091e126c5b8804d17021294ab986f70dbe0c3c18b887b0b6a177431681e50a922e6c0ce80ad0caa170407e81ab0296030c4d888f30242224447789c50ffa217c3518fb502d60f0c0d041e5a222192cab985ad03c9027632b809c815b02b461341a38dbe2e3a005c00b00c314241f3809303450046172800f26fe222a005c72100160f14008800b00522c740308b710e5a096a0bbc4c7091d01860148011163a002c390806101921d6c48b8ca917661c9c12d40618052004439084a100160bec2da811b03d6018208dc4a10b6a404402f832680171c84005815f0236183c277415f818e0e140f48710823700a40088b710e422c743968ba50d9a046c0adc4db0de504ceaae94df142a167208dc00b0e4200a40088b71163a1ccc5d982450e5a2e94366952f02362aec03786f106762e3a08dcb71163a1cb45d2873317662aec39086cd2a5e01bc0a580c7166a298c67587c90e22126c5a5835507023bc45af91ef26d60fbc1e08159244e2e6c9b191af0bba17e408d8b81033a02cc099833303da089c73881d482670f041f7896912de24cc4898dbb02be41c47da8132801700a40088b350e422c0c0058b1d04562dc4399872d17662e9455d86cd2a5e01bc064815b19d61c4424d93890725056e0f1817715761b34a97806f019219d42da864b02b6186c2658a771956173c059422b86ba00a439084a109de17d430385dd1702067406a8dbd1372246c4b8833703f208ac5d28111074e02d42da8061a3d22e3a005c72103d2002c25084ef0c0e12ac37b88370eb6018415a91d923d24dac32a400b802200a4581804b001607f6719817789363bc414d400b805200445b8824503d22cd43908509174a094c392835506fe2ecc5af845108ca1f245a583ef085e2e040bb9363001606da0bbc029166a2dc45d2825306aa0dfc5af81e91766114423287c916960fbc2178b8103fa2e6c0bb862d21f505de014825306fe2d7c0f48bb308a211943e48b4b07822cd41f7835514c605dc602844505a2066c12881ed066625a44778933131e0e646be81530eca08fa0bbcb4b06fe2d7c1aa8b35130626046eb88ef02ee36044c78b8101961e142f99299021107f60148b5f1766114423287c916960f0459a83ef033e17b418f8dc3130626044c38dd711de24cc6dd8e9b1b02263c1cc86a303fa03446be828b0eca156403c90a888cb03243ad8c3e88a3128c30b431f96be2e3c42d80091b224b5ca1a8989175900460088183946214a41c389af160e5562076ca31071a35340258f030a521194aab4011848a1c8428480110bba183430485f701da31bc28d94dd001a060c18f8b10830733440ef8383231a12d432d8a71143623cc2e085c3094a032c2478cc50102331c2288b74801b1b343de800d0e3242f4482806903050c7e5b2873316fd03b600886090c1a091407687d3053a22c458a83d1051903b6008802901da077c18f8f15001218345c6873316cd0c7e00483d116262e243968d7a853b2d443348b0c81db004430885f70c1218342ee824500521424076829d063e2d44334c72d07a22d6218fc5dd0c1a18242fb8611053a1c841e885a3051a196c33484f911e6286c839953b0f7a05cc18f466987a20dc417d918d232a027c152428d851a2da22d1cb650e5a2dea152c37105f60f448ca80cb0cb6170c4798a1b19e2415c1f6807f1c02086416183b8853b2c3458a8b0f15da2c441e8865b15ae2c5c58484af06e2))))) (q (q (q (ReplayFast.packedGroup 6 0x3864e389cd1c82240c7528dc301c22c62073c1170706315c012800506560e9c030800d001614246a6804b2aae2c7c5878b1b162a22b42c380e70bee338c96f8bd903be041c4828b1925aa01fa073cb1b161e2c5c5768b11095e305475881df136a231c7208c1701ce3a942ec4025822e1b9c00283a7022e003401280ff8e9609bc2ab804b0c862bb45868b11162a2b5c028cf1503bd009608b85f7000a0e9c006826f0e963d9c67181df08aa0d542fb832b1c56089c5768b17161a2c5441b86cf0f960fec0cf8b1907762622002c32b074e018408b800d0442014400286e70e96155c7bb85f719c619d411386e9106e1d6c3e587c71c910016002805104420cac1d38117001a142401286cf02e630b47bb89050bee30e4a5f822701921c42012c005022e003428480ff0049041e36781730ef620e49d283151a6e15cc2eb40ff8bee1b3c0b994cb1872241403490d6804b00140068509004a1b3c482822b171100960128005022e0034005850901ce237c46381df0d9e05cc3bd87bd1e6224140ad84f701c63db2073cd3107061b3c0b98905297e1c442d586f8804b00141d38061022e0034448804f01ce0094456889503be10840178b9515f62de428c915b16d1039e08b8061009e22441d3800d00162c145d381f91a6217742fb860d28de38245c14005874e018408b800d0016120c0028891009e039c5828ba706ba07e46ee89d912e20cdc06a8cf51705039e0278891004a22b444a8c6703be10845ca8afb06ba34c412d85f707da3afa012c04f11223d645d185191a62315c5b785f722b633f2002c117090601441d3832b001a002c0128ddd13ae244c0028b5d0706094c67485f7059d00160058117090600946ee89d912e207e402883a700c200340028b0516c20d7419b80cb01aa2e0c2fb8c410cae4b7c97840058016045c24180251bba374c4f68051074e00340028af315fe315c1298e0c800b002c2418ddd1ba627b482f89d912e207e4014835d181e0cdc002817501fe2d6c3c3932310160b4c293854f07e625144d580e7065d03fe0fc800b090637744ec897106ba0cdc06a80cb13ae36ec07f88570f0e2df462b8c4104a62e5c32b8fc916d903fe00584831bba27644b8835d181e07e419b8175005200146e989ed20be202c40685270a9e0b4c1f9894513560cbc0738c5704a60d02073c54f0a4e07e40058ddd13b225c41ae833701aa00a400280cb0262275c6dd89d113ba1dac073811b046a041c07f8589037e094c32b8c4116c906fe31886a281cf06fc0114025822e120c02883a700c200340058ba716b22e845d18afd0f0e315c1298b9516d6161c02185ed1b1a27b474284e309ca142c23e81ff004901460308117001a002c21b80e700a2013c2418293174e2e845d187871b7227a464780391806077a149c00b001a01840738051022e10dc0278483074e0cac78f81f91bba275c4ec891312e23a7460783370d3a01fc1fc83f70196077c2108253052633a417e85f7253220e2149cddd1ba627b44ec813103f20cac78f82dd1b8a36e437288130a560a4c2a7801f072e42545b943979ba627b44ec890326460f1c57f42538ea2155a028c00d022e01841d3832b044210dc0738f1f04de1d2c2ab80510bee3f0c67185b7142e19d4113889103be128c37489b7106e1d6c3e583fb0f92032c72483bb00fe0cd43168dd70d41014608b800d074e0cac21b874b0aae09bc0738f1f0016014436886d304a6077c22a83fb072e1a747ff8dd71ff6286c678857f16f50e5e19581f923a22bf456b8b7a84a710dc110825328520e5c3f586191e810e5e4618c3317be159c9234253918600241958f1f086e088403f839707de3d0486a808712da2f7c60b87bd177d014608b800d044210dc3a5855704de14244828051118619fc247868e80a3045c0ef83fb086e11541108061001a0cac1d3843901ce3c7c03f90d5078225a44b68dd71266305c50d83990bb21d9c02840e7822e003407386cf02e61d2c0ad40e7822e10dc030804f074e0cac78f800d0016142436781730ef630b43c087bd04a62c145d38bb516e607e46ee804301cd094e12c843704420cac482807f04a60b741e08a96874f0c4408b431f9352120c22b4317824e22044418576862318441c484e68617178c27c42e3862a10c215bc39f13c61e5a12dcc1924f1094e5d18b3316363914432423f9eb22dbc2f692c283874fc45bc41a39b8e310208bc029022e2e3a0abc8c118aa33b43298cdc812b1d54329809482ab1d548378157012b33b404a411b808607e41ae800b1d1608d406880cd129e25346238bf72072377415b87670386137208bc029001a2e942848009022e2eec0308bb9034618d432091e90c7a2e6c0f5823f023618ac12282531952017c0aa899b090a0c2a129c1eb001600a480886fb1a6a07845b8849b0b4e13ac5fe92991701091664e8ada847f00245dd87c50f9e2ecc6c88bac8237195c03081a323d207ac0148009177618d4969863d0c82003408b8ba50016142443a8a1b1ba61c14252848f1de217841158bad047e13bc2d4811a847f14240058657005200245dd92d310ea286c6e98705094a123c50e8e4103d62e6c5dc8b7117fa3a945c08bb30cfa119465482e32712239ca6f41a380c200a40048bbb001a045c5d2800b0a1218a4311812d0cae068c5a59369274e) (q (ReplayFast.packedGroup 6 0x1f14092807f1e9639ccaa18b870ee62e2a093c21f1655049604e807717210276595821f16563ae401f851906e2344c6a89027008b18245c3403f807e1d2c0228fc316ed01160178b55007e233c5c88045024a10845c3809d15f2442c0ff8b2a824b01fca148c07110d027601f874b0c22285a01fc03f09062e340228421170e00bc5aa888b07da04945c4812715f20a3c08c816716ce2cacaa38b13013a4802147c421170e00bc5aa8125024e2be4022888b17120fb45c68b77051e2cac0d18359240234ec4bf428f824a2e240938af9008a222c1f68b8d08422e1c0178b552a8e2c4c90089831d0a3ccc120c25316cd049e01f8b8b1712120c5c68421170e00bc5aa94c11fd62c4ca6e8b6717ca0c7c4f68b2b1ba63e0c51e8b76824b1d14022888b18f2049c59584d300fe354439c86cd08422e1c5c68af9048204945bb4241805e2d5469781a3aa922c4a022c0450d9a1ce43428cd3171a068c0228d510d9a1ce43428421170e00bc4448ca11d762ddc3a281892a922be459587390d9a2d545898d2f00fe34ac18c918f19d6151c37a41a394aa01165c48657084201140d1874b0482046434486870fda53cc15f8e9e84831d2c50b8b2b0a322d9c1208eff162509065bb85dd03f21cb42a641a3965600fc5c48421170e00bc5aa8b8d0906059c75f83ed2a922c4c1ab87271a76115c4bf8b6724023e1a0b3c03f09062e342108b87005e2d5408c8b670e4a115c5048b12808b195c0ff9547162600fc2108b87005e2d545c684831172011408c8f8316ce2be42c38be5033e17b44f74045aa8e2c4c0178b55171a0b745c4872708422e1c45c803f09062ddc4008b670ea2386201fc421005e1b3c1478173008a36dc0b3803f1d7622140c68cf682cf13c44de8166808b0a3c0b986cf1656011412087f70d12068a147c6cf0e720b8c735404596ee10845c3802f16aa33fc5c888b1171201144de888711162e343fa8011084a01fc1e0910b1ef22be4a608b12808b05cc5c48b7708422e1c0178b5519fe2e4445886cf0cae00fc3de87df171a14645b385df0e4a12bc2c3880117de0b7416d89c313263ed4022403f91120a3c3bd402f9e062c4c1678421170e14645b3830517121cb418a803f0d9e05cc0178b770bbe12bc1528b2b03f20c2c90b877b0ada0b92185c6570f7a25aa152c02f1982108420b8ce6807f0c145c4851916ce0b3c2108b87086e2e2c01f8b2b199a3224152830a862b0c145c4851916ce0b3c2108b87086e106c5c5803f165633346e48c8906172e345c888ad0f0e38442fb8b76807f2e2c28c8b671e062c4c1828b890e5a0b3c2108b8703f23344373803f17da2e345c892f70e0d0c16167873919a10bae5c58b87171a336424187330f0e3632171c685148d0b3e16786e717190b3e2c68b891e062c4c28c8b671eea2be41c18d3118ae337c2ee8b8716ee3db42578d411e650b0e2008f20854b108446784171b9232245fa8ebf0d12173416582ea8527161c14941679aca221c0b3888a85270f9487f428185fa450a121c08b010e0b92019c6cd128600ca11fc6cd12c61bd2115cff509462702113c35d181d05061ae8f571bb23f4a019c7ad11ae2aec39b8cb3028200ca104c74d09dd07fe4618eb8837f2c9c57a8b6516d2442c5a84181a056020208bc48d1545041e5d38b9515fa2c5c9858b5881cf233c1b8822f11a6060412188ae80c30c2c27c85df15e900a62fb8cd51d1e2642006c9e7136d002e2b891b0800b0e9c073804b000a018408b800d001600a45778b37165e2c9caab810704de1b9c5968a8f164a067c61d826f0dce04345928b2d0e96077c0df8b290bee338c33a822709461ba441b86cf0eb61f2c59887c90776289c4c441bf92622ff41f68a270f9e2cac3cf8b30820f0014014800d074e039c08b8061166e2c9c5978aef0a122ccc61d81df112a041c59485e7182a38bc596865705022caa083c005001a00a45978b33022e0e9c0308b3701ce012caab8b091876077c3e28895001614242fb8107166210d40ba92af1b724474592417593da27a46e98c8f1f9d00a697a802882cf0b8c3fa8126814f0c141044029822e0dc408b8b072ad600340608a6f232a4f5c01486e9266500a61d3800d022e039c0ad80c1232a027c9eb8a6f0d9e133c0ba86090bba018400580290a1216d44df80a701ba471470c816723d201bc2a0822b03be3db46bd81bf200e2de47cf8b94837f00a400680e7022e0e9c0ad817514de1b3c060919527ae16d431691c523d226fc70c850900c2133c04f80a701ba059c0378541045635ec0058b891c3222448ca809f0c1217740df81fe8457231c18b91c706960ee4161951c83ff18240ef8f6d15f2156c11f41bf9c32224432c88c303be3db40df857f126e29a20dfc4af054a11045ad417590a255ac5ec8a6e82b717dc1b88e892ad6046e06080ef2329039e129811681c302046e6902a80a3128428185070aca249c8404025934e26da002c00506560e9c0308117001a094c0258f05022e039c002832b074e0034025955715da2c5c5478b0d161e0094588842f07f60142012c005004a00341958117074e012caab8b1b161e039c5868a8f162e2bb4030804f001614242fb80e1162a10840ef810707f62c64a409543143612946eb85d701964732070c5090b0e067c2f680e11bf21a9c3168d851625) (ReplayFast.packedGroup 6 0x26f40ef80f705ae21541ca8e1918860b8c3de87dd1b2a4b2c50d8dd710963a7430880fe85c700441718e9705310b8e008865705b609044de8c4305ae0f040ef80f703fe0b8c9658a8305a205cc41642e3872a1b546328553087e160a16dc02305c6310c16d8299002203dc16b81ff0012077c1fd884b07a24b2c4ea8a1b1ba63eb4306872d28a90b8e07b8e1885b73a5c008c21f00210afe5ca82a516f50a6658a82a51621004614c876109060b5c15f807f002207fc0ef82cf87ea0b0e002852e8533090414c82bf10e23db40e4cc9d03910afe07b82d70cae008c42582bf04824a2c8208c130b4e0be215fc0230012077c425860d28aa4b240ff82bf0586386462142c390960a9480987c107f621dc50f8da91a522c4215fc0230012077c425860d28aa56645bc92c903be07fc9658725095e308caa18b1507f6551c6214241972e0a945be401181ee195c3c2824117321e1c5cb86cf0dea1bcc00886cf0392195c15f42418f0a03dc32b90230f0e0a945be82410d9e1bd437981c9057f3db444394bf0fea4142152c65b0533087c0ef42418cae2df4008c2551eda222c44384250fea004207bc6570482087c7b681df0cb61d2c81180f70f0a1e1c5be873901c609561a4870081ef408c0ef865b0e722dec3e2902303be196c39082d703fe21540d9875316ca03dc58889f31a520c4457b424185ae09043a58254851f0ea494590410fc21e84138918906921dfc3228ee128d509565bc872110aa195c5cc8739172a087c7b681b30ea62da458a8c23172e1c040b983488483195c10f8f6d0e72038a0ffc85503fe0b5ca1e88b1152507fe0ff8891096a07fc120885528a109060ff821f8012008a0ffc855033a4b944548a9281ef03dc6c68b0e83cb0e0447e41b59eb62e320d1c521099a15cc3bd4167894201cc94e414d897e164c2824127907a2aac5e085dd09422f32074c383118e1084665956d01d2053479f4113a5fe16542cc86d9001d00368b3800d1c9102761c88a36805f3e2c70984028047008c7288112804700bc0118b5511be2e1c46e88d3118e06cc5c8809d0e72409c5c4875316261c845b381df11222e2c0ba82ea822700bc0118b5511ba231c04e873910860c4457c8bd903be1d4c5c6889100fe044c092ce691655044e589835d05850276017802316aa234c46e88c711be06cc5b38b87171a2e440ef8891071e2be42f6809d108e17dc5bb90270d9a03b48c68b1308f22e2c85e890507be032403f80dd1656265c6628401094a07ba04ec02316aa0e0c4284053aae61bcc28380531a4e1eea029c6f30a0e140c3d290528047090426a83110096014c0118387160e555a011c02f0046077c4618b8d00a62e242108b8706222be4589809d108a044c7798b2a82270d8c02182dd0e4a07e412a8236813b0c4457c8b13008600bc01181df11862e340298b890e4a10845c388bb17220274595915b03f22ddc8e7831b00fd02762fe81d704aa30f2029c02303be10845c3831115f217b426a804b005e230c5c68587086e1b3439c8f011626010c1b1863911ee24bc44081b503ca032c67b8996808b1ef489e40238622060c5898045172200bc4488a4f15f20d8c02988db171a0b7404e8b890e4e1f140118f4510ee21d40898cf312a226144f683c72ae2204c82f879106f21262089caf903062c4c01784370092014c04e812516ce010c46d8b8d17121f14448802310ee0fb41b181130e4e53e46e241258ea2183425080510a0e1ae48b34023805e224421b804503062c4c57c836300a6236c5c6809d02262e243e2872705ba2e445278a1b143a28844a88dd31c82240c83c957120be0f1c3c8839f128e00bc46d8b8d00460dc461e8d0916cd044e14c8b2a813b014c30487390d9a060c589802f11b62e3416e8045172210dc448809d139e14dc5b387330d562e345c584830b1645c204ec0530c120f22029c04510e210dc01788e907a22be45c48437005e011443888e90e962e1c0cf818316260d8c0298b2b139e157c5bb85f719c6027441b8ef1061e36d204ec183162607e41b1809d1bae374c19c80cb0e02175c5c584a51aa902760178891143627540d1405397122c4c438883d06e2329417d8ce3231a46542ee8d7b16ee3db40658043095e044c521892a808b10dc017889111a22e1c06c8f4b008a2ddc6788a1b1ba602743a9838703d2014ca72842280a71d4c0f4900117162ddc41e805316ce28f42948b88813b00bc448843701b23d2c4688b87008a2ddc6788a21120620f40298b1324022be49f984de808b036403f802f11a2233c41e805311222824589803f16ce0114241831103a501167398b86807f0f9c827402f805e00fc0ef809d008a2e2409395490249049e0228b89024e2be404e803f005e059c5c6874b109a0e1c58981ff16ee157c8ad83d916cd07fe0b38b8d0e963f0a0d1c7011715059e01f81df005e2d545c88899008a2e2404e812715f20d641fd87c510ee286c6eb8c0f034501160938af9013a00fc0ef802f16aa26440b38b7715ae01120b3c7391f85049e09387451711049e7f58b6729822c4c0178b55007e077c04e83fb0e5a29ac6f4874b0a022e32092c6fd16aa2c4c1ab883d00a6228c16180d900fd0276595809d14aa2e2204ec03f03be049c5bb8b2b2a8e2c4c41e809d1722014c28c8b670e6600bc5aa88a3095e))) (q (q (ReplayFast.packedGroup 6 0x9e6303825ba22234f200eca031b7627e4647801c84ab0dac2cc859524a2119a122c2f126ad087e3048635288e17246538612843b565c243421b80da205a108c21b043a3da4165858483eb108c719849f242106ce5ab943d20ad0696512853f08e5068e39c863882ff193400a415b866a259c088411996622bbc59388f1165d045e5ad8b5d164a2d6412d8b0c80571ef452f802a820b1f340fa8ffe815715847ca40738b1201744d640558c1a3b2a00ac0ab020a3b0c08280ab0c121ce46528105015609bc5da8015170601cc5b98b050bce01545b0873902322c7c31c8a1d009e1b3410f8bbd0f3a2e448b88117016104662948104822f32745d74105843e0154082879d00e600545d3946f01562dcc08b8bbc820b01cc00a8ba728de02ac02a821f177a2dcc0829397022f09bc5da804f1d5d04160558023288e18d424d890725ea1972055c055002a2e0c0398b73043e2ef45ce92cd287a177c0828ac3022e2e9ca3780ab06061c045d793210882539c1bd8a1b163e1cb484e40ab80e6005408b8ba728de087c02a810515862e0c5b98b9d0bbe50f40558bbd272e07bc06583c506e20bec8c69194822f01540828e39043e00545618b8300e62dcc5ce85df287a4b345b08bbd0d9a300403f9057143e36ec35383d121290416055810506fa2cda082c21f00aa2d845de83fb043e0154a1e80ab173a00545c1807316e62ef453588e907a224c45d34055804600545c1807316e6087c5de8055173a02ac1c7804b160a04145d386cd023242540ad817f163e045c60082e6822f2ed439985df175e2b8c6df8a1b022e32020bfc05510fd056e02a80ab01da2cdc0828ba700aa02ac1c78b05173a00545c1821f177a2c7c1ae838301fe46349cf88091989046602a80ab18dd041602a80ab071e0054039821f015e4074767864e815f1dbc5da40ab802a01cc10f874b0e7240a45da4055981a535200ac0150e96041400a874b00aa23747e14055802a1d2c59f85f70b6d005600a8c5700a901f6606802280ab00546bb85f700e6015436886d325324f5c58540558e72087c95e80150bee2ed4039890500fa05cc055849b094601540d1866e81571ce45da8015043e4af4482807d0bee348461c407d80e62dcc2fb8cd7163e1ccc10f8bbd1cd20aba00ac5f7176a01cc5b9821f177a2d840278015173a23a442589910e421d4c5d38a6d163e39cc5f28b4d02ea2ebc5c886cf10d2327402a82ac802b17dc039821f0852005439c875300fa00346ea864b17b230e203ec0150e724bd40ad401581564bd40558bb5009e01cc214807d19c60d542fb821f166e1e740578c4101960054044817f0232167c34691112ae607842d6918709960ad2057cfc30d5a19cc33b800d001e56ac10881d481572ed4027842900fa3f0c2fb80af0d5a392465380ab107102be67183711882032c5da804f085201f467183550bee087c59b879d023235c49eb80af21f606dc15a80b08233087c5de8a6d1bfa21da03ecce300e62dcc10f8bbd0d9e1b341b88baf174e00343ce87252b523c8caa14073843e1d440d981190c02069403988e9094242042d986b10da21b4c9eb8c4080e7087c0d98601034a1d442e5807300fa38e46f0920d173a04644488bbd09fa128469e852d25ea3f9c3169321134215e4411407383661d4410f8601034a16dc2508073210106ce3068d0727e6087c122860d034b1d440d288ff0365091610f86791585090630191948433071410c409d8da21204379407185fe317a008c0110dce027400888550cae087c7b681b301ee03fc0ff805f1de2126c19d95732af61b7a02fc1ff01fe0e0c07b8851231a03b441387f91a6a017c04085a90b5655ccabd8edb0c4e027c97c8089010e08e426882170ffd017e1c1938d064a017c03841ff870620dc3ad938d24fe0f74374947681ff0bf41e589050eb64e3207bc73901c63c643718904813b004432b841b1eda327412286cf04aa2f1a029c4a10c1a014a008c0230022215400488e907a203dc0088855001223a43ac809d0442090407f8c4281ef03dc03f82411886002416b81df07ea0f04008885511d207fc32b829906ae0f4407192cb104e07e474e8fff12d2375c49989831d7a04b413c87cf211509e632b94790f420612120c279292e090213cc27905320b5c00481df01ee01fc1fa81ff0cae0a3c07192cb06fa1f3c4ea8a1b1ba60dc417d8d4d231a51548ca8dcd0e5a093c815954320f24a545258b790142198426e428f8012004442a8bea84f3004442a800911d21d645db40f78012004442a88e90cae0ea407b827918020a3c40d837d05b60b8c6d5957d03a215bc31582e58da20512171c6570022215400488e901ee0a3c13c881b06fa0b6c1d487e918020dc47f842db8752027c815862b0ade37d2147c2791802004442a800911d20ea414782db1086211441080550e7e16cc7f88b4929710b6e13c837104f20df40088855001223a41478c0110a20b6c0e880a685b7195c16d86250c5651e429d85a921c90b6e181809f028a1b5c8ca428f98020c0c1d486570eb20dec04e875d2afa012c147809f069a0e8c1d685c6851f18aca3c85630e1d09e61d492ad06220bf448280f90da21d6c54340f78752195c94587e100da462413c40118cae03dc00882db048226f47b682e300fe212c306828e85c70b6c12080110cae) (ReplayFast.packedGroup 6 0x2e2439582ea811f2cac1b5808f1726008c5c780b7170e22740de925107da0bec1a78d8715f2091c4fc8c8f10ee1ef41568b8b13aa2e242648a48855b2cac0da8b8d05b20f846b041b586d6023c5c98023171e02dc5c3889d037a49441f682fb24c6361c57c8805061e091c4fc8c8f22e221dc5c581b509922ec2123c0b7170e008c5c785ef041621045c88369063208ba0dec36b05f60d2a087c89d29cd03460ca80d1021d02de0de80b71726008c5c7883b1da62e42100d18f0946113437c41bd85f208045aa40b785f22d540118b8f113e0c541238171016e28020b8cb6700462e3c3978336816f33cc1568b2b064a1bf417c8b55048e0c7c16e831516ce008c5c7872f100a227c34b89f9140a323c4818f45016e3d2c18181710e0233e20b8c2f900462e3c34b8b55062a2d9c44f82ad048e1cbc18f82dd064a1bf467989f9191e28144818f45016e0ffc7208b2b156e15f420a894b037a010c18e8af8816f054443c8cb9089205c41f98415127e252c05b4325848e0be45aa8023171e227c18a8b890f8a0ce450089f9191e21d460b832510ed0ce65b38023171e1cbc44f83379076210419f8b90864b091c5c487c5063e008c5c7831516ce0be45aa83ff07fa1a5c7208ab70afa093c080431f862a2d9c0118b8f048e1cbc1568b2b05f22d5444f8b13078a0c74301836d0e7a2be40648b890be239345398a011e96305c6b4941116ee0abe2f98d5a848f2e341568b2b048e10645894247971a0ab459582f916aa008c5c7889f062a2d9c1108735063a2be472689f9191e02fc17c8b5500462e3c44f8247055e0e2c7a58b8913aa2e2a18ec60b06de139a156c023171e20ec18a8b6700462e3c18e872f05f22d541fd835b113e1a5c5c890ad12b22be472689f9191e45c45c587a312f60ab218ecb8d041631fc5c8431b864e0c8c0f493f8863307a4589431782be2c4a18ac023171e20ec8568a32861f2e340118b8f0e621cbc3918b1316ce2e243668c68831f0b340c78575001d0c362cd874d10550c2e2068d04860b008c5c787350e562d9c0ba8b8885ff0bc41bf846c80c304e403041f580462e3c398872f16262d9c1bf81f485f3008c5c7883b14f62e42175c11d16250ab65fb8c8f00462e3c89782ac83e3031c91383dd03e10a3e24b81a08403008c5c7836506b60d9c5898b2b04022be2023c75503d20a3c66780468123008c5c785dd0bd617bc5b3809115f10b9e3aa852c85b32e44105c02310762e3a0bac62100a5018603083b4821b1fa48f94061ab5609f2029c73b0d9a1a4441c403f8e761b3426080f101de1254ae2848a806f1b3484f815f23fd009e77886ea804b30ec59c803f166e0094086889718ae2cb2012c2eb00c2014c1498b2715de009459485e7165e12bc584872d008600dc599874b04de31bc5968c43164a2a3c0cf8a43138624ac4c986a3004e346481f403785d60184029803f18760a4c593802516522ce459b8b2f182a008c596860917d2303410f8d1b0eb602c43338d5a804b014c61d8b39007e2cdc597806116120bac2fb80250e962ccc10587c517b2241401b8b25151e276c51a8a2705ba465a01bc05302ea05cc2fb802517b20bac0308293001a0e0c01b82d882eb30ec59c8053165e00943a58b330f8a00fc59b820b00c22c241758293164e1cb4598843502ea55c4957911f1649009602982eb00c230ec14982b9004a26dc69b800d0b5a128c67183550bee212c4488b39165e2c245778383164a0b640f582b5064e1f240c283bb1646289c598919913122ccc0cf85cb16590b668f48b2a8573338c2fb85b3063a0eaa149c0490ea2183425080510a0612e4940875b20c100fe01f8c3b10aa05fc59682eb15de2c9c2f688cf16662ce44508053165e0a4c0068b29188638ba149c63f1655014e1e88b3300a60434149820b912a22b459c84211659014e029820b164e014c15c8b370e7232fa15cc3d11666014c13d8b2918ae310c596858705d62bbc2f6838300c22c24399804314761ce4366918d19a232ac59c84a509c6264c4cc8e85191e46ec4e389ed05720b6424942e3955e0b8a13dc38319a9014e0298739165618246a7405387a2014c59b873913c209ea029cb2d00c20bac5478b25166601245848aef10aa1ce43668053164e010c2f6858711ee1ef42b4868280c314a40308b2d023318240014061965e01841c68ecf05f201545998b29164e0464149c2e7166d046660a82ff004501864d782eb15de018459485e30d2e310c592819f021a2cbc5938119119e0a4c599411980c22ca45978b2705d6012c59b802300122ce460a8b330eb25552030c0610c5a0bac4d7800c80c338ac1758aef00c22c940cf810d0d2e310c59485e30d46271447989af09f1018608c8b370d2e0bac577838d1d9e0be402a8b3318862ca45938061115a38747e442ff80122ce217cc38d0ea6338a08cc2eb15de282459485e30d2e310c4678b33165e0464592810d033e26bc1498b268233282459488cf16660bac1c688d31ee6015408c42eb904e2caa086cb25021a05fc210889916710b9e8488b2a85c7147c36a830d0b6a2acc23f8c9b001d059e307816685b7128c3d442d797c250e2157c7ad20921cdc0f58a50855b2be45a083611eae10048b084f2851f18bc93f41238b021a6c091844483cf1d3425086070b3609e428381e70091)) (q (ReplayFast.packedGroup 6 0x190400e40a982ae4f5c085806f02ae4f5c08580a921c9055e054830902f102a62fb8127255a02a42758045217d05560d58216828b049400a412785fa049c304801d1a664282093c2fd024e0f2c1c18dfe824f036405b8529032e0bf408783d111d200741d48739107250547e18a5b0dae03e45434125802e007205fd041024a043405f411591d2043e004801c817f043c05f8115024b0bf47934115861237ac431410f817e161408781150039048e2a4823c822b09dc13883a9251647a4007856d21d616ec1d78f26821f02fc2c2801d021e20dca858308821f3c9c0a283b8817f283405f410d828a007205fc0bf0039042e2fb8d0c817f02dc00483a9017e10cc1628e47231e145c86d40bf8616529c28e863d23d218ac1e78271031e0edc41b8a8a816f0c0c00e80b71e4e241c8218a7e816f0dc400e8303107202dc36986cd0da23fc400d93d7017e169c32e40bf803a0c0c41c86d30da205142da863d21ca47a205bc01d002e00243ae837b016e102c3a9837d10a22134025860911d202fc2df91e8817f02dc3ae837b003a1d4c6718303075255f41be804b017e20e46d581d105ca43aa05fc347013e538ca3d40b7ab220dec00e83031072421c172951c814701fc5a540338eb600ca049c1df1775010631b87810efa382c2b7841c806716d40ae84a30de24bba011c79b0d9e1df494e877b1dc24a2200ec01d1682024416c401d80462e3c0198b55003a0d6c1b2836716562c4c0858af8803b082c5c88023171e02dc5c3801d0bd617bc5b38af907ce520a01dc36f05f642944358ea8803b00ec1058b9100662d540118b8f016e2e1c45b804107ea21c4527809310820f9c4fc8a03140a00746478dbb120638c482b8cb91eda41bc93d8b6715f2067c009844902460ac423a403b84162e440198b5500462e3c05b8b87116e01041fa88710c5a00ec049884113f2280c5028c8f1abe240c5a38e3120ae3db434c927b088a112457c83bb077a0efc15884e91242258405f80a28127024c3908305162607a486e875b02b902fe0118b8f016e2e1c0198b55116e40d48378b8b16ce45c4a5b404180462e3c02080be81a31d6c3749310808b17d4830404181222d0402090a5008a0f9c251846e819b1b4c366862f29220dbc120404581222d0402090a50f6e14941f483bb00462e3c05b8b8700662d5445b8a4f019a2be42f7836701a2011409240d180462e3c05b8b8700662d5445b88410e4234d2066c0911682010416d90a4808b0fbc4fd89f9140a24cc5fb89031b020e641cd844508860a1c052819880832e4c7108b8d00823bc426c8af9008a2c4c0f4861f19da023a020cb931c422e340118b8f016e2e1c0198b55116e010457c829716260d9439880cd10820f9c01d40cd9726010457c8297162600cc5aa89f917ee2d0c5958e9d049901067108b8d00462e3c05b8b8700662d5445b8a4f0bde0d9c0cf8045162607a419394011d4602d45958b8b14b20fbc5bb810d140227e45018a05182e2fdc6af89031d36360408a80d105aa11240f680cd00820b4418782510e7a1d545c48b6703f613746fd410d80462e3c05b8b8700662d5445b815502e101160198b5500462e3c1b380b7170e17bc45b8731108228144818a031b762804720803316aa02dc5c3819f00462e3c2f788b7149e351c7d783ed07e21a9c0228ab681230f5c223408f8da21bb201fc8c1225231e479c403b816e2e1c0118b8f0bd6049c8378b668067008c5c780bf00662e2c1f083e7206900ce019803f03ea023c5c64033816e008c0198d1102ae2e42019c091165600cc5c9820b1722330c46081648067008c5c780bf007602dc5c3809116562ddc0118b8f07c204344fc8c8f15c6043c5c680331711043617d824721f22be2048c023171e02dc01d812716ee2e1c1058b9101222d040ab810d1ed6312450d88f31a7e36f44208af906be0c5a0abc0b7170e008c5c788b318ea2e32048c20b1722008c5c780b70076049c5bb8b8700ee31d4763889111822e345898b9315c60d7c27a403b8076023e63a82d880772e3401d81f5007d00ee05b8b8700462e3c5c688b300760b641f0809102ae023c50089f9182e323c7e98b4105fa3b1c58992790499055e16c810d82ae2e4a047c023171e21041b083e724f62be2033c1e303aa0c8447c827e807f2e24011810d171d00ee05b8b8700462e3c595808f03da00fc252806700762e241568709188e27e40da889d1a222e4c5c88f11227100ee1b584c9098e084c10a9241007608e20dac24715f23ef42b8859080cf00fc252808f16560bec05b8b8700462e3c5c688b300ce08345c487231bf6305c500824715f249ec8bb85451381019e0118b8f007e023c59580bf016e08bc1f081c503d61f5c0de924f00cd00fe0da803e837b0bec1b58307198e11ac0788d9a836b39b4595403f807e023c0f68b2b016e2e1c0118b8f171206d45c681bd113a34445c98b910876291410c822e837b2cac04781ed007e06d45c6836b016e37cc57c82471402305c6c4870717261ef446585a11e3a1a220dac0b7170e008c5c788b317fe305c50082471be62be201fc023171e00fc5c4810d855a1c8c5c6403f8e42023c5958023171e368c10681f5042a2c4c5c6873516ce043401f8a07198d023e59582fb036a023c0de9263171a1c8492882ad09923e8a156c023171e) (ReplayFast.packedGroup 6 0x2b9c6eb8983157e005450d822903be115479a8be31f3a3f7c7b687bd0daa3f645e288470291018e03e8171107a03e4001807f00620dc4012807d045200ac58a8b5700b22e6416e805706c6018c05f81ed01861ee450d8a1d1442375c48183350892032c0818c4d03462da2061c7bd09061b5472740bf80fa2d5c0158057162a0d8c02c8b99004a000c03f8063045203f47ff84830daa1c6c28d80c280c72e549768f5c80b3015c01580fd00b20f44149800c80b301f446780150022016450d810f00fa000c03f81b303bd016603e8b79000600c402b80fd1bae0dc45734031821e077c03e805916f2000c03f8b5707ea115402b802b162a0d8c5298063172a02fc5cc8fcd1fbe0b743938a1b143a28846e98e41120655c44098443089205440a985310782065415b84b3006102fe03e8063172a043c0ef805916f211545ab800300fe233c3a5801510a200442ee9057200a286c5b488f31a95018e03e806307a22e62031cc5d0bba354439c810f03be01f402c800300fe2d5c1fa845500562c5402b880511d218344f08b691f3a18e450e405999aa01f40158b1500ae3c6c5b48043021e077c5ab8363000601fc031828d17323f343dc84ed1436075c4a88d7f0bfa0162031c07d119e003430087e28057282402b80fd0056018c1c380550096190a031c10f00c60dec03e80bf11d22f4a05fc00300fa00740e4801680c700ac03e8b7900ae03f4001822915ce375c50d810f03be11547ef402b821e01f46128125119e215403e8b7903be000c03f8b5708aa1d1c02b80fd0daa018c07980d7085a2b9c06d8dd7143638c482b801d0f7a00ac32b87190976081c9e581910c4a05840dc406380c61b54467807d16f2077c22a874700ae03f45ab800300fe012c21580d915ce375c50d8e31017e20e206cc74706f60bda05fc6d5119e215400187bd005608747a6405780fa0c4457d403d8f8a39ca01cc00d009a01f4001807f16b22e5458b8ba30072015c6648afd24020fd401e405793062544496803916d62c5c03e8b9516b200340268cc906e22bf402b8363033e17b40218bc2807320f405f8039012502fe58b8b59004a0d5c001807f1ee200345d182dd00fa38545ca80bf20f606d205fc00313ed0036026807d000601fc46780150e9600345ac8f65172a17dc6718f6706aa077c59f802513ee370c5f88afc801b1d2c2fb8ca500fa02fc06c8b15000601fc2fb8f6703be0fd43a58fc31122338c1aa802523a200345268ffe817f17dc7b381df0e963f0c4488ce306aa000c03e8b0d06e20094513800d03f202fc5ad40d98e96338c1c4800300fe233c00a85f71ece077c1fa83c10e963f0c4488ce306aa01f415c89b701960364576819f158e26244c18b19125a003465286a481b3233c3a5800300fe17dc7b381df07ea3f0c4488ce306aa01f41b88025001a07e44fb908b017f1f3c7ff407d82fe215403e826f009d01f6137807c8163000c03f802521aa3e547f190c080fb046406c800300fe10840ef80e907ea117430480fb01623d645b780bf008603fc03e802481ff3d642f38609171a035485080b502b503ee188842103be000c03f860915da03ec4288ca506aa00947ab8dd714363b7436786aa81f7303458940b18c1202c403ec07d194902c618885b9000601fc0bf83c10842077c1fa8025151e44544c1897f1bae323c86a8d831fa61ce43668199003a409405840d988ba182400e8c0d01b232945888b7f0c12000c03f842103be009468d8311151e05fc07483c1107a44547bc897f13ee2dec64787390d9a1ee485e808281d300745868b5d08ba182421081df000601fc8508c0d01b22d4c1888d1b194a1d6c57990bd004a05045ad40d98c1230344289447094618d465390a1000610a433581cf08d102fe7ac836316350036195800d01f62a3a006c45503be0cac07d800313ee0cac006862d017e2be432086cf04e502fe402800300fe100405f8b5716a22c342f6872d03f2089c0218fff12da25bc3ed87d919e636ec11a823713fa076205fc8cf002a0cac001807f1b862c541468b6923a20d14021896d10e639e205bc42111861f7c01140a9808641f2001c01d043e000c09380b70152009406c80ff112202fc5a98b5908aa3a5c90380fb161a2d448ad8af2817f03fc05480d9119e00540088127017e02dc01280e91d2231bc0ef85dd0e421d5c44b93e716f22e547fd8afb06262da207fc0d90dce02a406c88cf002a00440018127017e02dc0128b5316b20074004830101a6209c5a8942f15e6286c479884e81b3000c0548127017e051407f8b5d16b6036400a878710920c0400e4157838e0b7a0a2c0a9024e02fc448815701b24af42088ebe8007000c21b814502e3043c22a4145884205fc44c81de80a318343a88050800720f400180f9821e024a001c0bf028a049c1888003135e0a4a001c437016e00941fd81bd143602fc1888dd3024e02a4025955701f2120ca6e80030386515c00881c50bbe05c207cc0b706220bf4054819701f1071615e8b688007087c3048dd31bae02dc01283fb0152049c05f80030a6e2e242898d9881f300741d48839255a03e43688a86837b049c05b80a9017e5204a9d826f002106d61888afc83330c4457f419781921d6c139418f8b462c420b8c8f309f1055e06c804e815355d495685f702ae4f5c2d880a902cb)))) (q (q (q (ReplayFast.packedGroup 6 0x32ac6778024807f00fc17d803d107100fe014858700060054018801b09aa00ac027800d2122315c00492bd01a600441c1807f004a100479a8a1d143e36ec34f862d0072120c01e80570e72463465584a517aa1ccc588805515d900f636680148073000c00a86d510724ef40298ef0805f1a2c00ac01d005e006c5bd804f1746003462b8b950052000c03f80092122209c069801513162bf402b8b1708f22e84a4b802501aa0d74055401b803609ec0064011801a0e0c00186570022338c905801d08c6038a008c657005e003462b8011057e00fc0068c57002201647b6402f80c600f437e801b009e00a40288039001a315c03e8871257a019c00a805f00861cb4001807f16fe292c5bc87c50b0e17b4017407d80ce1bf4031800d070620f40498b3d118e337c5bb40678dfa018c0338b3d0039019e0068c570b72013c014805104421bf401c8015002212bc02f85e700860c443968383000621c495e8a4313261384246807d0eb6019c50d8fdf283e50341f6817305f60d3437c81e301c1019e014804f00a200e400a800d18ae16e4008805f0e5a019a03ec02900be179c0288043095e1cb40068c570b72013c01c8015002201f460a8a43132613842468383238a16d48f48b8c80fb1bf40068c57009e3f345cc88710b7200a4028872d257600447414063801a315c65f80150706338c0088cd10dfa12d444881df009e000c0318a1b283e525ca0640638052018c0068c57197e00541c18ce30022017c028872d009e019e479909d109e120ca4b802480c7003462b8cbf002a0e0c671801119a221442ee84b51122077c028802900be010c396804f000601fc5bf8a4b16f21f142c3802f90ea00bc50d8a1d143e3a147208dbb2306417c249405f8072013c01486fd021e077c7ac800d18ae0c4457d8015182a006c57b4051801a315c1c1802909aa014403190131a62214402f8067018e04ac085804d049248440f24067801a015c576406380a2043c0ef804f1eb2003462b8029003a42444138015182a2bea028c0510dfa006c02fc00d1622015e3a980ec80a303f40068c57070600a4001807f0b72179c257810f03be01441f68401004a0bec1a680cb0b8a23cc50d805f002a0044027800d18ae4af40ef80291c5e015c5cc405f801a315c0738cbe80af077c37e804f001a315c0148015257a3054a0f822b1635014601485e70b72013c0068c5700ae2e640288e2f003a004402cd09100290146438804f001a315c02892bc80af21c4027800d18ae00a415290ff126223cc44892bd1756286c99c405581aa07ba027c6e7001900fe01f80148053094c014403980a20032014c10f00722d94014801b803a17dc006838310f603246718bd91872006a01ec00d0cae03dc00e402980722d940068b3b007a17dc19e8028807b00e45b2911f001900e6006803904a6315c5b44039807224340068051007a39b401c403d8622043c00a800d007240745b788ad007a53742dc8b6b06ee1a5c0ef87c514e2286c17d8dd31ec60a4403684a3003a07fc8f494970b6a017c5b687070486453c0f6806701c100f60068b4f00730c440128039009e00f2028d0910039013e02485b909fa014201ec02500722c3c57a80d506ba0074006800300fe002484880d3002a225c0554039800601fc1528697001a3b3c1c6805500722bd406a801d0012424406992bd080226cc43c402b807200ac57b40398bbe02da00bc8b91f5d0036188800d0132005a015c5ed16c9005e00b800d00c65562006c10f0162005403e801700c600e40068011007a00ac001807f03be115402b8e5300b2041c17d8a211206422c3a58ca50bba013c14e818f088212bc57a8ad3161d013e00b803d00c602c400a8039001a077c03e845500ae000c0088e531436374c510890321161d2c03f81070f9e007438381ed1896380451f81970bfa027c71680dd0922471c98b85230c4d00e60588015007a005c015807d000601fc241804f021e077c4748039017e17dc66f8d1306aa00945138fff022e27dc0fc8dc315d902fe03e80b1021e23a400b8003002a015c1b882fb003a386475380e28073043c0ef8063007a005c03e800300722e8ca0d92c6816f178c57a40b1807a0492031c9af002e0a4a02bc07d0022115402b403d807a18343a8852c807b0c4403181d3062200f41c38b070096005caab403d800601fc0318cff1176077c44888cf0622005c015807d292e00945478a2700ae0af42cb8299203e00f415f406380fa018c22a80b7009d018e08780bf0162552403140bf8162000c00b807d19be0e1c00681c9003902c600b807d021e23a40588a09001902c6448810f002e01f447483110096190c031c01500fa004400b8311292e015e0ef8003144e2a3c02b405983be000c00b807d06aa0e1c1b8800d144e004402bd55f0161005e00b80030e721b3429c8124802f005c015807d000601fc00a805700b22d945a9801100620f4445883c115ee2dfc2f68121139a240c7d785291621016639c83d1021e01f462d405780fa064c1e8811480a7147c81e82e2802f007400481df000600c42dc802b00fa01fc29483d103921ce40298483002e365400a88e91436288470c8dd7120600945478f7b037e3d5c845847915d900c607282028057043c0188371004a01f402c8b99000601fc5ab802b162a015c07e806316f2) (ReplayFast.packedGroup 6 0x2e41b5803e8173100474a4077823a0162030cabb0e6e01fc5b18fd503c61cdc03f8abb0d9a028c05b805700c200947788d352a5e02049088f631cb62dd41aa801b0c6600fa030c73700fe1b343798077066206fc03040778e6e1b3403f817d1955018639b86cd066203bc0608087016616ac08585d480a3017401781d1007621c43c280770d9a05d455d87371faa0f3c03f80b919060c2c7d9805101ee0184079833081ef3f5439b81e1038e0b84037813507690186655806101e7021c09f8157076901863f480f72481014639b86cd00a2033c048806081733b1c0ba8abb0e6e01fc05c83cf1faa03cc207840d0fd225e47d1922b1d56116c41540f38e6e01fc18486cd0de63f540ba80f3264a3bb43668caa81e7022c3f389790e3102e61e78fd50e6e1b3420581ab0322055c1da813f02721fa4ae4806f07c6159414f407780ba00bc0e880b70076015c02787850022000c03b802529ce286c6eb93e71d8e077c00d805901720bf40ea803e817307e4822407780221e1408e805900ee080c01540b18eb60112048c6d31d3101de396807713a2305c4ee8a1d13aa0fb4002876d04b20a0203bcd891bba07b401f840b060601dc600407f8da2126c379407781fe0d4a02ec3e70c7600ea028c6cd0e7a3bf201dc04f026603f401d801100ae014c079820b143e36ec50c89331436375c00d802f10e21e14048832b00fe0174051807700a2059c01583e710da47c42518fb703ce009202ec02f07ce014c1fa802f01e621c402b80550f0a21b443383bb00a20e6c1cc880502ce097c145802b00ba17740588ca720d2030460f80b880bb0554298857b00ba053c1d041559fba30bc29a805c8123014c01f809101463a740af805881230244017403b81fa006c099802f02ea1b340af80c705b613643d483e702ba41a401d81e30dde05547c840fd826600bc079887100ae013c3c280fd01220f9c90280a303a60144103801115764bba103c21300a60fd40cf898913aa0efc50f82071b76389a103c80500aa081c14a805c840f014c1fa8055100a084c02e8acb051640da099c85703a21e1410381330035082e4ea8ed907f601fa099c167005621c442a803100a6015c0af813300b20044001872d17fa0094213803f01ba051c74a4207809e07443c2820704262164105421381fa014c0068363041f106402c420b90e2215401881330022014c02b819f01e626241fa80dd0416028c3ad8c00826705d40c581328417014c02b819f10e203cc06e820b0d46270c6478ed91cda0042105c87101ba014c1fa80a3060603a497a8e690da203fc0f7420781fa01f40338203808a07fe3ad929c82673f5455d8737026507d60f4810901a21bea0f7c10d0165079ea738c7321fd04ce0f5813283cb1e2c3c4832e80bb01744f2879883bf06f40b2806f03d6514c13687c903bb023c040412f8e421cdc09741d986d63d8c0de829083ab0dac7b18291094616d43ad8e6883a7177469e807c825f3eb40084007800e04ba0e8c04f0f0e00f20a0c1d1028232a40b341d183ce09e43d88328828f051c01f835700b1073e4068531102507266c382c9060d00de39e8036819b1b44066401d8c5200720e2c6230039070e312801c837f4f2c00e413b827600720dec63d003904de09b801c827b04f400e4143828600720dcc515003906d6338801c836719b400e41a58cd600720d1c6350039067628e801c8333144400e41978a3e00720cac5170039064e3928787115a1efc2c3880b13d627740028f3a820b101c0824191803208fa0c7c0db22c500de1e28036830b1cb461141838f0e3b8a0bfc0db1e1105be3038488819f1d3c0b740018002033a0b9c8a50d2505c603690e482c324d499641518826348a066cef1019905363a0814c82931b344d240eb919a03aa0a2c36b047105063078c6281771b4c05d412b906e24e2093c6d52b850496a4c802e808f0e1402341218f4e061208cc6d303a9045e823802e822b189c00e410b8cfa0072083c62b0039040e01e8057002245ec01540ff8da21b4c07740fb8e461c1a071c03d0022016439380e281ef20bc41582e90061000e001901881e7000c16b40ed80060c6a074c003033900b6001802c81cf000ca1d40e5800635b2071c00303b9037e00180de81c3000c9c540dd800650d206dc00326e50366001934881af000c9c440d38006497a061c00325c902fe001905c816f000c96940b180064bea055c0032125026600190ba80ff000c80a407d8006324a033c0031555018e001839280bf000c472405980062c7202bc003173501560018a6280a7000c5af4051800623aa027c003175900fe0018b34807b000c5d940398006238a018c00311cd00be0018bb88057000c5b840298006186a012c0031701006e0018b02802b000c3af401180062e92006c00323fe2cd42b58b5e8013000c47281a48007007400180150062006c027800d18ae01fc004909101a64af40088b9915f62de40148b9703062c540a08e6d004900a600180150daa20e4778851f041d0046027800d2122315c00492bd005213540698003002a00c4025801b070601fc01f8f5916fe00440178039004a47a406a80ab06ba2c6c3a38c9e8023013c00d803f16fe00247ac8003002a00c401484d5005600348488c57257a034c0088383090600f443a8a1b11e6015c39c8e6d231a)) (q (ReplayFast.packedGroup 6 0xc0678025005612bc18180d701c31c14aa189d107da27741d894630389033e2cd874d061a1b1c36088351eaa18541608ead019e003a053c0251fd20044053810f012602ac00180e1095e00ac2cd830d0d8e1b047aa8615247d0386051802500a6013c0608721038a070c0ac80e101aa1b4c075806f0212086a075c06d05423c3c29140e18372120498d806e81af1c840a0807f00561cb402c809101ab04340e140c181461c14aa189d1182e0ff41ff89dd143a16f423a81c5038624f428481590eda098c0dd810d037205ec04740a7804a3fa40278011028210640158059095e1cb40878053012602ac1fa9542810f04242cd874d2a5e557203bce6d000d01860d1803a808700ec0d18043007623840038785098601dc06a81a900c2104c928844f08b2165497f8c350ade123c06082a7010d018601d80d503522384021914b0f0a029c03085f30ba61b04653859509990186030803b01aa06a4470800701ae003c174836b08d9035e0308785007603540d480a700862384261800701160dac78382ff16ea08640f1818106a10356021803b11c2130c03b80070f0a018447086c70b2a49442cc847105d220a4043807f0181033e2b7811480c3010c01d88e1000e018412a92110c8e128c36381a90b6a027e97c81c280c3010c01d88e1079e0f343238adf00ed010e01d88e10f0a314c087803b005e027c390874d0e6e00443a780cf00b206940498061005600ec003841305d20dd400d8043009e195c4708785004a03946148e5d0af2032c06a836b06a1033e01d80a1836a06cc007409f800e1e1401d88e1013e06d400782e904aa20d204fc5950aea20aa043c08724a216546ba8290810f23840438115013e003c29181a908e21b1c414809c813f23842ca856f1aea51a2043c8e1010e06a409b90b0810f238400785951aea01bc6e88e2505de42bc23687e706e6290203bc03b11c2001c3c28303081601dc0359261076204f4043806f05de09a4089800f0aea15bc0e2408788160c0c03b83b100d623842cc8087001e06cc0cc81c480ef043c205830311c20f3c2cc80770772050c050809f034a033c0e280d50332003a050c59911c20d341a9845f08c2035405086c681ab0ba41658830819f0f3c2cc840b06062384286835308c242cc2e686c6814f1cdc11d40a18b3228ac41894310e6e200a03bc3cf0b320f34205830311c2021c13e8077039a029c1a9846101ea0634363408785d20b1c4184077879a09f449a81cd0d8e1184286406b828606d40e1406183a200ec470804f00aa1e143de80030e6e08ec416882b02d60bbc2cc84bd00de052c2c740218cae070a003c03f0076013c02a878500c200ac035805300ee422401780070d9a2aec39b8fd5031601fc69a952f03c601640a38ef10102052c05081b701da489c262802501ca463c00d892301aa028c021802107de056a003c04f00221e1401d803f00d601dc844802f0f1a1e3c02980610056015406780a307820fbc06b874f0212057c0f4807f01221d6c00d804b001a021c050800703da094417681b7085e0092003c3ef1d3625a44b68933182e0e6c1cc876304be1c3425684a9000d035e01f83ef002201640a380df0e5a07e44b48c1b12664d62067c01100a600ac01f80b900b2051c39681f9021e004401f809301ba000c60d40b98e9e07d2043c3ef037607ec130808107321c444bb83551bae3a6a03bc06b00a600fc01d804f0f0a074401e802f23fa192404980dd01ce45c450d8dd700ee047c2d740778c9217cc30580250036360c4bd80a280d700ec3c2806b03a200bc46c8c5280d700ec03b808700d601b46ad408780ee1e1404382b30b6501de3c280871c520184015803f007617cc3058025003600448ad8076810f018401d87850946021c908803f0c16006c2f98025005602e47ea801122b6016408780ce8173169c2d584a30dde035c177806f035a05a407c86ef017204dc11d40d791c23c3c41688351b4e1abc35f8471059a003c0c38114810f128c01d80610f0a4ffc043809301ae238417782e9222201bc73781ad0d89035e470868101d603840078d7908e2223435a9392810f128c043801109362384015803f009e21c400180b9019e016439681f91f5a276460b8971143a03cc37080f7026201bc15580fd0b5a035a07ec8e101fa06a40d7801b06ba2b3c05182690226003c40e94310d8104c60d6864b01fb11c436283ed1aa503de47082ef105244447a481ad0d9503ce251849b0dea1b4c07982ef2222231403740f391c220b43b882cd058e11c4155930c819f2384122874f05e2357402587710596094205cc8710946238437786e901720bc46ae80cf0ee20b3477440b98dd21bbc0eb88710022128c24d88e1007e013c02c872d03f23eb44ec8131017220b43b882cd08e206b469a40b985a20bbc118806f06aa00d2043c49b0d9a1cdc7ea80870c9634d2043c23b0352021c47086c50d963f84328881f05e248ac4bc871c80c300ec0a081d1193200ba02ec323064e07a4031403b807603e2028ccab2b2603c40a2403b809e1e1401d805d005e02dc0e8805101460184008800301e602e4390874f00b24d54734803e81e7004408e80b700b203cc01f840103f24d547ff872d06ba00ac0b3801a81e720dc077c1d903a902e603f8011253a00ac08e80590e5a3bc469a8f6306aa) (ReplayFast.packedGroup 6 0x59c6eb8971143628140078138813f20ec09b800b02ae051c03d813d01561064094872b292e056c0a68e312a86286c69f88410bba082409a817f013e04e2048cead0d8d003e0d285b90d2e276c79b8cb90f7a1f6c048877d0ef604040ca819d02d6003c13a826b222203c403740cd8efa1dec09392890e9a3b8204cc1351c9a050a005c83b027a06b409f872301a604dc0668055034604d489b81430016393404c8a0114e6305c0ac816f0315033641d81ad027e04dc09e80cd02b229cc08b81b30249033601c813d027e1c8c0be80d3026e046c14884a3037a16bc2ee884113f2323c43a815d019a06c406ac01501a906b641d807b027a0474094872b026e03bc0a587ab068625c40a68a05205e1b3c94e813502723cac0b44139818630c409c416f85f60dac7b18291023f128c03686cf0f4a05bc07bcd350df207a400a40f5894606f42da875b0b5e245c22984fb01ea020200cc8e10346021c08f8ca902d2006422981e30da63bc42518f49188a484417782ab04ce03dc2ca800f036a39fa07bc8e1215e03dc36041698346047c0d08ca9035216d43ad81688353128c24d86ef036d05a60d186f90b6a0acc04085990372431208fc1a3035a0f7c06481690b6a01c408f41a1995234d403f88370da61d6c0d085b50dd23112043c1a30d9e3cac043802709a206a206cc36b05f63d8c6548291094606f42da81ff01b102c605890b882370dac17d806907be522ca6982f4801717cc0d2809f0346329c2d885d30016133206ac2fb06d63d8c8c68291023646540de8ca70372173c24740a786fe07a438880c92012029a066c37f03d21c443ad82fb25d208ac0de80d5019903be17d80ee836f3bc4040934c83670e042fc84e6813f17cc0d185b1034a2bac04f41b1837a430a089c1131c0506ae08780d28353065c247406b80d6021c007419b8c0e00ca0c8c665080a21e20c7c5f50065062e09e81350266056c14241898fba049a07fc30318024ab436880ff010207ba0c3c16500dd06060b281bd00dd049635d812480131aec00440af8d7602ba0bfc6bb28dd05f635d8a6c82f71aec56141178d76045a0bbc6bb031d059e35d8f4682c71aeca6c41618d7605fa06dc6bb01b502f635d80bc82bb1aec966415b8d764c82069c6bb01a5030e35d80c282b31aec9cf41578d764e5a0aac6bb0bf502de35d80b681571aec055414f8d76299a02fc6bb00bd053635d8bae80731aec01c40318d7600c20a5c6bb166d00be35d802e828f1aec5b041438d762c1209fc6bb176904f635d8ba682731aec5ce41378d762ef209ac6bb16e504ce35d8b8282631aec1f541298d762c7a03dc6bb169901d62f980f28093181c3a0859b009201ec88882a9054620cc3f481a900e9049e3be8553105a0aec179407b91c21d04024859b20364442024c7410c0e01ec9da80490fd2053476482e9001d025609e8d390129047e24d813a80c305d401481770a1e49440304113839208646c340bb821602ec0e18143001d04460e581068213100416140fd8fba08b207cc0dd10ed03de0d9880281eb06e42a540f3834a174a039c1cf00e503c609d81c280e701cc40940eb92d21ef44999202804304b40104095812a050c3f040e7809e001c16140e182c6056406bc5b5003a3f5c0e140d587da5202067c0030585033617d834d246a03c40079087051e02042d585cf1a01031624e825c8183051c5e480528017022400540bb833a0712053c1e90dfe08aa04ec3231aae3bc204ac13d01223ca40864091832e1b6c3bd403385ce00ca045c08b032a435c00e81c503120242045c6d50fe2022a048c00f04ea049a045c19d0ef5021e0ce81b3038901de393872300b101560d18a32800308944968dd3022212c4000404389421d545e540338eaa12840198bca80770014a3e403380760254019403b8eaa12842558bcb106e1d6c2da82b52acd001e3c2803b000e010c0e8802f0c9247f40498a7b10da039c736805500ee42142f9869515d64bd465381612766022c2664077802229ec0298083009e192401e8025193200ac392891f095e305cabb8a1d07ea507c0518657060647c41ed81c5038606640dc81430a66043405d800e80ab1e1401d800700860744017804f1cda192443683bb23fa29ec07380530126020c0438025007a016416e80110e4e1e148fe80930c92015464c802b002a247c25780c513b2305cabb801b120628741fe83ff00ee112c30e83f303360792043c6490be61a5497a8ca7010101de1b188f500a5018652e95450699010e003803b0086018403b8087034a3eec0a085f321f62bac65385d31ffa13342ca86c2810f1e1401d80070086018403b808701f2009400881410056195c7f4802f009e014c00188991db2286c6e9824f041d021e03b804f0f0a00ec003804300c23fa4017878f0022014c04388911192024c001809100b202740518303014600940a0802b095e1cb406080e0813b00940088e311436374c127814100550246049878502820094029802b095e029c051874f0122035404e81c4814f1d3c7188a1b1ba635540f690dd0c060244094408780ee013c3c2803b000e010c0308fe9005e1e3c05380cf014603e4012801100a621c400188991c62286c6e994d300b2093c015859b0e9a0c3404386c72aba3d5406680690361033e0538fe9009e004408780930156))) (q (q (ReplayFast.packedGroup 6 0x2492011c01d0006002c250801101261f140c781b10bea011402c82b31a4207e43c2900901c600ec0274001800600e408d8291005e002c001801d093e015c00880930f8a034c00781a701ea06c40de801b00ce016403b87850f4a009407485b51d6e013ca0f80b505a605b46f28a1b03e6088c000401d8006002c01e4003821e000c55d8737008e01bc04081750d9a05942da849b0166008c001801d00e5008e001817500a100863458905277a018452d86d7037a0594086817100dd000e08780028033002c07480570036019c6ef40078016024c1fa80e68007010400580930146006402983f50156001c0128011000638c450d8dd301ce002c367879b087a4a7402c824f0055000e017800b0126028c00c805307ea0f04003802500221ef400186cf0f3610f43be877b253a016412c81950056026439684af091a008c01481a30036039481f8995132624cc52180210739008e01880228033002c04980270006047402c80a3000e0044077803f080207e401b8fff016e050400c403780160d541ae805b0035009e3cd86cf1e56009c24d8197299e435a003c00b012601d400380370006013c055801100d6016407f80f9007e286c6e980851f59001e00580750156014c04980a307ea01e40278007019d01e6017800b012601d402980a307ea0f0405580110d9e1e6c21e949700b200fc06080df03f203ac7ff40758016047402c8093002203bc03a81b3007e015c061801b03f2001403c80a31ca2013c00380030ed2277c6e98707010b04bc39680b1005501e6005811d00b20d7400881f9086e024c402840106663ffc4b68dd700061f643ed8cf314361b3c3cd913b253a01e401589650e5a02a2017c00b005d0206064825680f7463c1ea811e80170104005401d8d9a1cdc21e879b003a00c40c440378f361b3c773843d012a007401b80bb0216041c29d918e80db17cc68d82ae80d707a43a780b908a232a406487c880832414068875b008216d200ec01d07a60bf404a855d0039017e02f809080c339a49de8a5b0dae043406b404d881a09dc140404b818e012c03692d080970bf40769111040101060de816512ea1f2201bc03105fa1b3c04a8ee7019a01040858777020d00ce17e86cf04225234375401da2220072014c1a3226d007617e8095003a01ac0ca83b28017043c0058029011a002c014815f001a0d540f48603034e534c05e808f0192012c0408205026100a6014800b006620ec04b4033805201ec0058355018e00cc026803703661c4491281eb10760364057813d05f601842518e5a806f06bc73a4033818e026c90881bd018900a60148037001500a60428029001607c40194085a9a648441ef8603005201ec0cd816f0eb6128c04280f70be61e140aa938f1076062c0a6803b80762742014c00b006e002c0af8029006720ec050402982be01ec01c81a729a6046c908803300520216301875b0946048c07b4033a9a6484430182fb02a200cc04492f9006606f40cc810b022901ee04f809d00f6027c070800a80f7021403d40e190760366094835f029502860a583610285027e03d800b013e0d5404682fb0e86083492186cd17e5027e17d807b00160d547b18abb0521025e0948369028501ee03d8097013b002c006815f1791025e03d800b0832023641d814706ca04a203dc00b107601ec0a1836906c204a420c814a80f720ec005807b02960d7c08e812880f7002c1aa807b0832044c06c407b84aa23840d78f0b01421b1c323911124220bbc4c64075834a23842f981a300ea3a4c65e82330b5d016e063871103d60604046809d07be0682019d5450289002e087800b0066016c0698051015500ce02d80d30156030c44880330015016e087883b00f6002c09b80e1027e03c409a809702b2052c3978137013e04cc2f2884113f627e44998c8f17ee46ec201819122e22b3c02d8f94813f052c3978137013e286c6eb8d3f1f2a04e442080cb034a17742ea409f82961b34397813722e2053404f847b02722fe463540979cda002a02dc3a500f224ec4ae809703820994144805b2a050386078800b00e61cdc02386cd157601bc06481650b6a126c059c0b301c201c2078c175001502ce778813b016612dc08a95af0ba20634ae4409f834a0a6c23d809f1de2176c0cb8110813f11ec2ff80f2811b16d42d886ef09360232045d009019216d424d802680c3043c01c82fb06d6046c14881bd051e16d4063806101010126024808b0132532c0d44099a99e0acc0c385b481171b34379812102560a6a042c7371a49014655d92110e6e011c03780c900e20524366816902ca16d404e85b109360e04778813b005202cc64185cf00a101ce39b80470b0610fc07e40098be649ec87d80090b5d012636a806d037a022a023c6cd2a5d00ce024808515e1002e087800a801f031c30790608017002c055883b027a01ec09b8157001e05f409f81610e4629cc50d8a1d144217746e98d3f1c82240c07d8705008e057c0198098808f04fc3918147029e04a40bb8ab724e20b740fb81530aa2135c1df832d00e5003e41d813d0016027c00787210e521cac09a8129028202c4023817a801f20ec04f814b026e002c0ab807b027a02ac007815b029a276c1a182c3143604a43c28d3f02be12ac04c400f813e20ec09b800b02ae04f4055902f0d9e10f494e8163026a) (ReplayFast.packedGroup 5 0x323c8f68d810d3a3af465c8409019607b409680a5023200b423b8ef102f1001e00086d500921e94804921101920594038808a800b07f4000c10f003a00bc00580030022001402787bf03a2001c00080db012603741614005800600bc00580070002001401980be800b002c00180050d9e001c00081e902be006c00680430056002400780250026028c17e807b00ba0c8406480ad023e4024037824b03b60772009c00b002200040298007278e00fa007c06d0be601a476a4009801600ac02b810f0006002c00e80110e4a001c00080db012603743e2904b10ed0016005802f00061b3c00380010f0a002405f8005002e012c03d801500c602b403f8034800b043c00e800300160004029805905ba001c0608011007e036c04980dd0f8a001469d89e9020500263c286cf02be0194007810f0006002c00e802b0036001c01f800101b6004404980dd0f8a21dc50d899f004a068c004400f80161e1436781e90df2123486e872100ca00ac000800702be003400d805700fa043c001800b003a00bc0008053033e161c3c88793000e00fc06d8011012603743e288771436287c5108e851b76240c272801302e6197c16a8631003d001e0878003005e0074005801101261f14007802b0e4a000402980db000e028ca9881d1009e064c02b801900b20b74ab88185030627b401286571ba617cc9c385d2803300bc00e800b00060044007802b0126001c0519531009e064c02b831d0f8a1c9400080db06da07a430194d3282246443ad806d222200941008e830a8614f432b805f020d001e001801d0016024c00887c50002014c06d9497000d003e0878055001d005e0058003005e128430381d1299e096a007c003003a00bc00580570022024c3e2800100a6036c0d3800f00b201dc00d82dd033e0d8c0028eb72a2200941e080ff01450016001800b003a00bc007801b00b2128402b805301b61e140e88453299e13fc0128a71143e28846dd89030032217400b4001821e002c001802f003a0044000802b0e4a024c3e2802303a2013c0138059000a00fc01d8fac800b002c0118001005600440148005004900a6001800101aa009e001800b003a00bc00880010056008c027819300ae024c0e880d30f8a3b1c0518005004a009c084803e800b002c017801d009e00141414027a9a60f740364023805e00740058011000200ac0498023004a305404380568047007400580030022029c02c9497007e07e4000801501261f14069800b007e06cc056801b02ca0d74011804d0175000602a80008047002c01f8d450145000600e802f0016000401f80570022024c3e2800f0036008c01280e900ce)) (q (ReplayFast.packedGroup 2 0x24006803f0126020c06981090145003600080210016028c00180050016002400380930106034c07782cf00a50026002800b009d001e002802f0006002c0e84005800256640878003003a00bc00580a3000a01640d58093292e00fc200800700a603041e082dd157e041454b8983130225fc12c8dd71266) (ReplayFast.packedGroup 0 0x8780012b32000c002800b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h45 h58 h90 h105 h106 h114 h123 h125
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2857,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z924,Z3862,Z924,Z924⟩,Z1547,Z2257⟩,⟨⟨(R u71 Z308 71),Z3246,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1055 u69 69),Z3951,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1673 65),Z2421⟩,⟨⟨Z533,Z3337,Z533,Z533⟩,⟨(R u121 (R u90 Z1252 90) 121),Z4028,(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,Z1848,Z2601⟩,⟨⟨(R u71 Z720 71),Z3615,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u90 Z1413 90),Z4129,(R u90 Z1413 90),(R u90 Z1413 90)⟩,Z2022,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2896,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z951,Z3886,Z951,Z951⟩,Z1573,Z2317⟩,⟨⟨Z368,Z3272,Z368,Z368⟩,⟨(R u70 Z1097 70),Z3971,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u114 (R u106 Z1733 106) 114),Z2457⟩,⟨⟨Z574,Z3412,Z574,Z574⟩,⟨(R (R u90 Z1317 90) u122 122),Z4047,(R (R u90 Z1317 90) u122 122),(R (R u90 Z1317 90) u122 122)⟩,(R Z1900 u69 69),Z2647⟩,⟨⟨Z760,Z3665,Z760,Z760⟩,⟨Z1456,Z4153,Z1456,Z1456⟩,Z2061,Z2783⟩⟩,⟨⟨⟨Z141,(R Z3077 u59 59),Z141,Z141⟩,⟨Z986,Z3912,Z986,Z986⟩,Z1608,(R u106 Z2362 106)⟩,⟨⟨(R u106 (R u90 Z457 90) 106),Z3294,(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,⟨(R u71 Z1146 71),Z3989,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1780,Z2482⟩,⟨⟨Z619,Z3472,Z619,Z619⟩,⟨Z1356,(R Z4081 u45 45),Z1356,Z1356⟩,(R u70 Z1946 70),Z2679⟩,⟨⟨(R u1 Z804 1),Z3757,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1485,(R (R Z2191 u41 41) u59 59),Z2808⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3198,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1022,Z3932,Z1022,Z1022⟩,Z1625,Z2392⟩,⟨⟨Z501,Z3310,Z501,Z501⟩,⟨Z1187,Z4009,Z1187,Z1187⟩,Z1823,(R u114 Z2570 114)⟩,⟨⟨(R u70 Z674 70),Z3545,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1385,Z4100,Z1385,Z1385⟩,Z1979,Z2700⟩,⟨⟨(R u114 Z878 114),Z3806,(R u114 Z878 114),(R u114 Z878 114)⟩,(R u90 Z1520 90),Z2229,Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2878,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z929,Z3868,Z929,Z929⟩,Z1553,(R u106 Z2261 106)⟩,⟨⟨(R u71 Z312 71),(R (R Z3259 u123 123) u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1065 6),Z3955,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u65 Z1685 65),Z2427⟩,⟨⟨Z537,Z3372,Z537,Z537⟩,⟨(R u121 Z1260 121),Z4033,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1852,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u71 Z727 71),Z3619,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u90 Z1417 90),(R Z4134 u45 45),(R u90 Z1417 90),(R u90 Z1417 90)⟩,Z2033,Z2756⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2904,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z959,Z3898,Z959,Z959⟩,Z1579,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3276,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1103 70),Z3975,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1749,Z2461⟩,⟨⟨Z578,Z3430,Z578,Z578⟩,⟨(R (R u90 Z1321 90) u122 122),Z4067,(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,(R u6 Z1912 6),Z2655⟩,⟨⟨Z775,Z3684,Z775,Z775⟩,⟨Z1465,Z4157,Z1465,Z1465⟩,(R u106 Z2156 106),Z2787⟩⟩,⟨⟨⟨Z188,Z3098,Z188,Z188⟩,⟨Z993,Z3916,Z993,Z993⟩,Z1612,(R u106 Z2367 106)⟩,⟨⟨(R u106 (R u90 Z466 90) 106),Z3298,(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,⟨(R u71 Z1153 71),Z3995,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1789,Z2486⟩,⟨⟨(R Z628 u69 69),Z3500,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1369,Z4086,Z1369,Z1369⟩,(R u70 Z1951 70),Z2683⟩,⟨⟨(R u65 Z826 65),Z3762,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1506 u26 26),(R (R Z2196 u41 41) u59 59),Z2813⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3206 u122 122) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1032,Z3936,Z1032,Z1032⟩,Z1632,(R Z2408 u45 45)⟩,⟨⟨Z510,Z3314,Z510,Z510⟩,⟨Z1198,Z4013,Z1198,Z1198⟩,Z1827,(R u114 Z2577 114)⟩,⟨⟨Z682,Z3574,Z682,Z682⟩,⟨Z1395,Z4105,Z1395,Z1395⟩,(R u71 Z1994 71),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u114 (R u90 Z886 90) 114),Z3826,(R u114 (R u90 Z886 90) 114),(R u114 (R u90 Z886 90) 114)⟩,(R u90 Z1526 90),Z2233,Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2883,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z937,Z3876,Z937,Z937⟩,Z1564,(R u106 Z2265 106)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3264,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1074 6),(R Z3961 u45 45),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1720,Z2432⟩,⟨⟨Z551,Z3378,Z551,Z551⟩,⟨(R u90 Z1298 90),Z4038,(R u90 Z1298 90),(R u90 Z1298 90)⟩,Z1880,Z2623⟩,⟨⟨Z735,Z3645,Z735,Z735⟩,⟨Z1421,(R Z4138 u45 45),Z1421,Z1421⟩,Z2042,Z2767⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2909,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,Z3902,Z973,Z973⟩,Z1584,Z2345⟩,⟨⟨(R u65 Z411 65),Z3280,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1120 7),Z3979,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1760,Z2467⟩,⟨⟨(R Z601 u5 5),Z3437,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1339,Z4072,Z1339,Z1339⟩,(R u6 Z1921 6),Z2665⟩,⟨⟨Z786,Z3718,Z786,Z786⟩,⟨(R Z1476 u125 125),Z4161,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R (R u106 (R Z2166 u105 105) 106) u122 122),(R u114 Z2792 114)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3102 u122 122) u123 123),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1000,(R Z3922 u45 45),Z1000,Z1000⟩,Z1617,(R u106 Z2372 106)⟩,⟨⟨Z480,Z3302,Z480,Z480⟩,⟨Z1163,Z3999,Z1163,Z1163⟩,Z1797,(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨(R u6 Z647 6),Z3510,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1373 u123 123),Z4090,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1965 7),(R u114 Z2687 114)⟩,⟨⟨(R u65 Z834 65),Z3786,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1511,Z2214,Z2818⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3211,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1039,Z3941,Z1039,Z1039⟩,Z1637,Z2412⟩,⟨⟨Z519,Z3319,Z519,Z519⟩,⟨Z1207,Z4018,Z1207,Z1207⟩,Z1833,(R u114 Z2586 114)⟩,⟨⟨(R u7 Z695 7),Z3579,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R u90 Z1405 90),Z4110,(R u90 Z1405 90),(R u90 Z1405 90)⟩,(R u71 Z2002 71),Z2736⟩,⟨⟨Z900,Z3830,Z900,Z900⟩,Z1536,Z2243,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2888,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z947,Z3882,Z947,Z947⟩,Z1569,Z2269⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3268,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1089 70),Z3967,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u114 Z1725 114),Z2439⟩,⟨⟨Z556,Z3385,Z556,Z556⟩,⟨(R u90 Z1306 90),Z4043,(R u90 Z1306 90),(R u90 Z1306 90)⟩,Z1889,(R Z2642 u123 123)⟩,⟨⟨Z749,Z3656,Z749,Z749⟩,⟨(R (R Z1450 u25 25) u61 61),Z4143,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2051,(R Z2779 u50 50)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z977,Z3906,Z977,Z977⟩,Z1595,Z2358⟩,⟨⟨(R u90 Z450 90),Z3284,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u7 Z1130 7),Z3985,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1774,Z2475⟩,⟨⟨Z612,Z3445,Z612,Z612⟩,⟨(R Z1347 u59 59),Z4076,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u70 Z1938 70),(R u114 Z2675 114)⟩,⟨⟨Z791,Z3724,Z791,Z791⟩,⟨(R Z1480 u125 125),Z4165,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2170,(R u114 Z2797 114)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R u58 Z3176 58),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1004,Z3928,Z1004,Z1004⟩,Z1621,Z2387⟩,⟨⟨Z490,Z3306,Z490,Z490⟩,⟨Z1176,Z4005,Z1176,Z1176⟩,Z1806,(R u121 Z2529 121)⟩,⟨⟨(R u70 Z667 70),Z3519,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1381,Z4096,Z1381,Z1381⟩,(R u7 Z1973 7),Z2691⟩,⟨⟨(R (R Z870 u26 26) u50 50),Z3792,(R (R Z870 u26 26) u50 50),(R (R Z870 u26 26) u50 50)⟩,Z1516,(R Z2221 u123 123),Z2823⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3234 u59 59) u61 61),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1048,Z3945,Z1048,Z1048⟩,(R u1 Z1644 1),Z2416⟩,⟨⟨Z525,Z3324,Z525,Z525⟩,⟨Z1214,(R Z4023 u45 45),Z1214,Z1214⟩,Z1840,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨(R u7 Z706 7),Z3596,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1409,Z4124,Z1409,Z1409⟩,Z2011,Z2745⟩,⟨⟨Z907,Z3858,Z907,Z907⟩,Z1540,(R u106 Z2253 106),Z2849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2858,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z925,Z3863,Z925,Z925⟩,Z1549,Z2258⟩,⟨⟨(R u71 Z309 71),Z3247,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1056 u69 69),Z3952,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1676 65),Z2422⟩,⟨⟨Z534,Z3339,Z534,Z534⟩,⟨(R u121 Z1255 121),Z4029,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1849,Z2613⟩,⟨⟨(R u71 Z721 71),Z3616,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u90 Z1414 90),Z4130,(R u90 Z1414 90),(R u90 Z1414 90)⟩,Z2023,(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2900,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z956,Z3895,Z956,Z956⟩,Z1575,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z370 1),Z3273,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1099 70),Z3972,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u114 (R u106 Z1736 106) 114),Z2458⟩,⟨⟨Z575,Z3415,Z575,Z575⟩,⟨(R (R u90 Z1318 90) u122 122),Z4063,(R (R u90 Z1318 90) u122 122),(R (R u90 Z1318 90) u122 122)⟩,(R Z1901 u69 69),Z2652⟩,⟨⟨Z761,Z3666,Z761,Z761⟩,⟨Z1457,Z4154,Z1457,Z1457⟩,Z2062,(R u114 Z2784 114)⟩⟩,⟨⟨⟨Z161,Z3095,Z161,Z161⟩,⟨Z990,Z3913,Z990,Z990⟩,Z1609,Z2363⟩,⟨⟨(R u90 Z459 90),Z3295,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u71 Z1148 71),Z3990,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1783,Z2483⟩,⟨⟨Z622,Z3479,Z622,Z622⟩,⟨Z1359,Z4082,Z1359,Z1359⟩,(R u70 Z1947 70),Z2680⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3758,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1490,(R (R Z2193 u41 41) u59 59),Z2809⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3199,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1025 u5 5),Z3933,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1626,Z2399⟩,⟨⟨Z503,Z3311,Z503,Z503⟩,⟨Z1193,Z4010,Z1193,Z1193⟩,Z1824,(R u114 Z2571 114)⟩,⟨⟨(R u70 Z676 70),Z3546,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1392,Z4101,Z1392,Z1392⟩,(R u71 Z1988 71),Z2704⟩,⟨⟨(R u114 (R u90 Z880 90) 114),Z3816,(R u114 (R u90 Z880 90) 114),(R u114 (R u90 Z880 90) 114)⟩,Z1522,Z2230,Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2880,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z931,Z3873,Z931,Z931⟩,Z1561,(R u106 Z2262 106)⟩,⟨⟨(R u71 Z313 71),(R (R Z3260 u123 123) u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1067 6),Z3956,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1687 u105 105),Z2429⟩,⟨⟨Z548,Z3373,Z548,Z548⟩,⟨(R u121 Z1261 121),Z4034,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R (R Z1874 u5 5) u45 45),(R Z2619 u59 59)⟩,⟨⟨(R u71 Z729 71),Z3620,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1418,(R Z4135 u45 45),Z1418,Z1418⟩,Z2035,Z2757⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2906,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z961,Z3899,Z961,Z961⟩,Z1581,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u65 Z402 65),Z3277,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1105,Z3976,Z1105,Z1105⟩,Z1751,Z2462⟩,⟨⟨Z579,Z3432,Z579,Z579⟩,⟨Z1322,(R Z4068 u45 45),Z1322,Z1322⟩,(R u6 Z1915 6),Z2656⟩,⟨⟨Z777,Z3689,Z777,Z777⟩,⟨Z1466,Z4158,Z1466,Z1466⟩,(R u106 Z2158 106),Z2788⟩⟩,⟨⟨⟨Z189,(R (R Z3099 u122 122) u123 123),Z189,Z189⟩,⟨Z995,Z3919,Z995,Z995⟩,Z1613,(R u106 Z2368 106)⟩,⟨⟨Z474,Z3299,Z474,Z474⟩,⟨(R u71 Z1155 71),Z3996,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1794,Z2487⟩,⟨⟨Z633,Z3501,Z633,Z633⟩,⟨(R Z1370 u123 123),Z4087,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z1952,(R u114 Z2684 114)⟩,⟨⟨(R u65 Z828 65),Z3763,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u90 Z1508 90),Z2201,Z2814⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3207 u122 122) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1034,Z3937,Z1034,Z1034⟩,Z1634,Z2409⟩,⟨⟨Z512,Z3315,Z512,Z512⟩,⟨Z1200,Z4014,Z1200,Z1200⟩,Z1828,(R u114 Z2579 114)⟩,⟨⟨Z686,Z3575,Z686,Z686⟩,⟨(R u90 Z1402 90),Z4107,(R u90 Z1402 90),(R u90 Z1402 90)⟩,(R u71 Z1997 71),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u114 (R u90 Z889 90) 114),Z3827,(R u114 (R u90 Z889 90) 114),(R u114 (R u90 Z889 90) 114)⟩,Z1531,Z2240,Z2840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2884,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z939,Z3878,Z939,Z939⟩,Z1565,Z2266⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3265,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1076 6),(R Z3962 u45 45),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u106 Z1721 106),Z2433⟩,⟨⟨Z552,Z3380,Z552,Z552⟩,⟨(R u90 Z1300 90),(R Z4039 u45 45),(R u90 Z1300 90),(R u90 Z1300 90)⟩,Z1881,Z2626⟩,⟨⟨Z739,Z3652,Z739,Z739⟩,⟨Z1426,(R Z4139 u45 45),Z1426,Z1426⟩,Z2043,Z2768⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2910,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z974,Z3903,Z974,Z974⟩,Z1585,(R (R Z2351 u42 42) u45 45)⟩,⟨⟨(R Z417 u105 105),Z3281,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u7 Z1122 7),Z3980,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1763,Z2468⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3439,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R (R Z1344 u25 25) u59 59),Z4073,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u6 Z1923 6),Z2666⟩,⟨⟨Z787,Z3719,Z787,Z787⟩,⟨(R Z1477 u125 125),Z4162,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z2793⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3104 u122 122),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1001,Z3923,Z1001,Z1001⟩,Z1618,(R u106 Z2374 106)⟩,⟨⟨Z481,Z3303,Z481,Z481⟩,⟨Z1170,Z4000,Z1170,Z1170⟩,Z1798,(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨(R u6 Z648 6),Z3512,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1374 u123 123),Z4092,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u7 Z1967 7),(R u114 Z2688 114)⟩,⟨⟨(R u65 Z835 65),Z3787,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u90 Z1512 90),(R (R Z2217 u105 105) u123 123),Z2819⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3231,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1041,Z3942,Z1041,Z1041⟩,Z1638,Z2413⟩,⟨⟨Z521,Z3320,Z521,Z521⟩,⟨Z1210,Z4019,Z1210,Z1210⟩,Z1836,(R (R u114 Z2588 114) u122 122)⟩,⟨⟨(R u7 Z697 7),Z3589,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1406,Z4111,Z1406,Z1406⟩,(R u71 Z2003 71),Z2738⟩,⟨⟨Z902,Z3831,Z902,Z902⟩,Z1537,(R u106 Z2250 106),Z2845⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2890,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z948,Z3883,Z948,Z948⟩,Z1570,Z2274⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3269,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1091 70),Z3968,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u114 (R u106 Z1727 106) 114),Z2444⟩,⟨⟨Z563,Z3386,Z563,Z563⟩,⟨(R u90 Z1307 90),Z4044,(R u90 Z1307 90),(R u90 Z1307 90)⟩,Z1890,(R Z2644 u123 123)⟩,⟨⟨Z751,Z3658,Z751,Z751⟩,⟨(R (R Z1451 u25 25) u61 61),Z4144,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2054,(R u114 Z2780 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u58 (R u57 Z2947 57) 58),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z978,Z3909,Z978,Z978⟩,Z1597,Z2359⟩,⟨⟨(R u106 Z451 106),Z3291,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u71 Z1139 71),Z3986,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1775,Z2477⟩,⟨⟨Z613,Z3446,Z613,Z613⟩,⟨(R (R Z1348 u25 25) u59 59),Z4077,(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u70 Z1940 70),(R u114 Z2676 114)⟩,⟨⟨Z792,Z3746,Z792,Z792⟩,⟨Z1481,Z4166,Z1481,Z1481⟩,Z2175,Z2803⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u58 Z3177 58),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1009,Z3929,Z1009,Z1009⟩,Z1622,Z2388⟩,⟨⟨Z493,Z3307,Z493,Z493⟩,⟨Z1178,Z4006,Z1178,Z1178⟩,Z1820,(R u121 Z2531 121)⟩,⟨⟨(R u70 Z668 70),Z3522,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1382,Z4097,Z1382,Z1382⟩,(R u7 Z1976 7),Z2692⟩,⟨⟨Z872,Z3801,Z872,Z872⟩,Z1517,(R (R Z2222 u105 105) u123 123),Z2824⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3236 u59 59),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1051 u69 69),Z3946,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1647 1),Z2418⟩,⟨⟨Z526,Z3328,Z526,Z526⟩,⟨(R u121 (R u90 Z1246 90) 121),Z4024,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,Z1842,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z709,Z3602,Z709,Z709⟩,⟨Z1410,Z4126,Z1410,Z1410⟩,Z2016,(R Z2747 u125 125)⟩,⟨⟨Z913,Z3859,Z913,Z913⟩,Z1541,Z2254,Z2850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2859,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z926,Z3864,Z926,Z926⟩,Z1550,Z2259⟩,⟨⟨(R u71 Z310 71),Z3257,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1057,Z3953,Z1057,Z1057⟩,(R u65 Z1679 65),Z2424⟩,⟨⟨Z535,Z3341,Z535,Z535⟩,⟨(R u121 Z1257 121),Z4030,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1850,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u71 Z723 71),Z3617,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u90 Z1415 90),Z4131,(R u90 Z1415 90),(R u90 Z1415 90)⟩,Z2025,Z2753⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2902,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z957,Z3896,Z957,Z957⟩,Z1576,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u1 Z379 1),Z3274,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1100 70),Z3973,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1746,Z2459⟩,⟨⟨Z576,Z3417,Z576,Z576⟩,⟨(R (R u90 Z1319 90) u122 122),Z4064,(R (R u90 Z1319 90) u122 122),(R (R u90 Z1319 90) u122 122)⟩,Z1905,Z2653⟩,⟨⟨Z763,Z3670,Z763,Z763⟩,⟨Z1460,Z4155,Z1460,Z1460⟩,Z2063,(R u114 Z2785 114)⟩⟩,⟨⟨⟨Z162,Z3096,Z162,Z162⟩,⟨Z991,Z3914,Z991,Z991⟩,Z1610,Z2365⟩,⟨⟨(R u106 Z460 106),Z3296,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u71 Z1150 71),Z3991,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1784,Z2484⟩,⟨⟨Z625,Z3488,Z625,Z625⟩,⟨Z1360,Z4084,Z1360,Z1360⟩,(R u70 Z1949 70),Z2681⟩,⟨⟨(R u65 Z821 65),Z3760,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1496,(R (R Z2194 u41 41) u59 59),Z2811⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3200,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1027 u5 5),Z3934,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1628,Z2401⟩,⟨⟨Z506,Z3312,Z506,Z506⟩,⟨Z1194,Z4011,Z1194,Z1194⟩,Z1825,(R u114 Z2573 114)⟩,⟨⟨(R u70 Z677 70),Z3550,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1393,Z4103,Z1393,Z1393⟩,(R u71 Z1991 71),Z2710⟩,⟨⟨(R u90 Z882 90),Z3817,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1523,Z2231,Z2837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,Z3874,Z933,Z933⟩,Z1562,(R u106 Z2263 106)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3262 u123 123),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1069 6),Z3959,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1693,Z2430⟩,⟨⟨Z549,Z3375,Z549,Z549⟩,⟨(R u90 Z1296 90),Z4035,(R u90 Z1296 90),(R u90 Z1296 90)⟩,(R (R Z1877 u5 5) u45 45),(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u71 Z730 71),Z3632,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1419,(R Z4136 u45 45),Z1419,Z1419⟩,Z2039,Z2761⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2907,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z970,Z3900,Z970,Z970⟩,Z1582,Z2329⟩,⟨⟨(R u65 Z405 65),Z3278,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1113 7),Z3977,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1752,Z2464⟩,⟨⟨Z580,Z3434,Z580,Z580⟩,⟨Z1328,Z4069,Z1328,Z1328⟩,(R u6 Z1918 6),Z2657⟩,⟨⟨Z781,Z3696,Z781,Z781⟩,⟨Z1468,Z4159,Z1468,Z1468⟩,(R u106 Z2161 106),(R u114 Z2790 114)⟩⟩,⟨⟨⟨Z190,(R (R Z3100 u122 122) u123 123),Z190,Z190⟩,⟨Z998,Z3920,Z998,Z998⟩,Z1614,Z2369⟩,⟨⟨Z477,Z3300,Z477,Z477⟩,⟨(R u71 Z1156 71),(R Z3997 u45 45),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1795,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨(R u6 Z641 6),Z3508,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1371 u123 123),Z4088,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1958,(R u114 Z2685 114)⟩,⟨⟨(R u65 Z830 65),Z3764,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1509,Z2203,Z2815⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3209 u122 122) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1035,Z3938,Z1035,Z1035⟩,Z1635,Z2410⟩,⟨⟨Z513,Z3316,Z513,Z513⟩,⟨Z1202,Z4015,Z1202,Z1202⟩,Z1830,(R u114 Z2580 114)⟩,⟨⟨(R u7 Z691 7),Z3577,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R u90 Z1403 90),Z4108,(R u90 Z1403 90),(R u90 Z1403 90)⟩,(R u71 Z1999 71),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨Z898,Z3828,Z898,Z898⟩,Z1534,Z2241,Z2841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2885,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,Z3880,Z942,Z942⟩,Z1566,Z2267⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3266,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1077 6),Z3963,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u114 Z1722 114),Z2434⟩,⟨⟨Z553,Z3382,Z553,Z553⟩,⟨(R u90 Z1301 90),Z4040,(R u90 Z1301 90),(R u90 Z1301 90)⟩,Z1883,Z2627⟩,⟨⟨Z745,Z3653,Z745,Z745⟩,⟨Z1428,Z4141,Z1428,Z1428⟩,Z2045,(R Z2776 u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2911,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z975,Z3904,Z975,Z975⟩,Z1586,(R u106 Z2356 106)⟩,⟨⟨Z421,Z3282,Z421,Z421⟩,⟨(R u7 Z1127 7),Z3981,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1772,Z2470⟩,⟨⟨Z609,Z3441,Z609,Z609⟩,⟨(R (R Z1345 u25 25) u59 59),Z4074,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u6 Z1925 6),Z2667⟩,⟨⟨Z789,Z3721,Z789,Z789⟩,⟨(R Z1478 u125 125),Z4163,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2794⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3158,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1002,Z3924,Z1002,Z1002⟩,Z1619,Z2379⟩,⟨⟨Z484,Z3304,Z484,Z484⟩,⟨Z1172,Z4003,Z1172,Z1172⟩,Z1799,(R u121 Z2525 121)⟩,⟨⟨(R u70 Z661 70),Z3514,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1375,(R Z4093 u45 45),Z1375,Z1375⟩,(R u7 Z1968 7),(R u114 Z2689 114)⟩,⟨⟨Z840,Z3789,Z840,Z840⟩,(R u90 Z1513 90),(R (R Z2219 u105 105) u123 123),Z2820⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3232 u59 59) u61 61),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1043,Z3943,Z1043,Z1043⟩,Z1639,Z2414⟩,⟨⟨Z522,Z3321,Z522,Z522⟩,⟨Z1212,Z4020,Z1212,Z1212⟩,Z1837,(R (R u114 Z2589 114) u122 122)⟩,⟨⟨(R u7 Z703 7),Z3591,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1407,Z4112,Z1407,Z1407⟩,(R u71 Z2004 71),Z2739⟩,⟨⟨Z903,Z3832,Z903,Z903⟩,Z1538,(R u106 Z2251 106),Z2846⟩⟩⟩,⟨⟨⟨⟨Z35,Z2891,Z35,Z35⟩,⟨Z949,Z3884,Z949,Z949⟩,Z1571,Z2304⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3270,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1093 70),Z3969,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u106 Z1730 106),Z2445⟩,⟨⟨Z564,Z3388,Z564,Z564⟩,⟨(R u90 Z1309 90),Z4045,(R u90 Z1309 90),(R u90 Z1309 90)⟩,Z1892,(R Z2645 u123 123)⟩,⟨⟨Z755,Z3660,Z755,Z755⟩,⟨(R Z1452 u61 61),Z4145,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2059,Z2781⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3052,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z981,Z3910,Z981,Z981⟩,Z1601,(R u106 Z2360 106)⟩,⟨⟨(R u90 Z453 90),Z3292,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u71 Z1142 71),Z3987,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1777,Z2478⟩,⟨⟨Z616,Z3463,Z616,Z616⟩,⟨Z1349,Z4078,Z1349,Z1349⟩,(R u70 Z1941 70),(R u114 Z2677 114)⟩,⟨⟨(R u1 Z795 1),Z3754,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1483,Z4167,Z1483,Z1483⟩,Z2177,Z2806⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3178,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1013,Z3930,Z1013,Z1013⟩,Z1623,Z2389⟩,⟨⟨Z495,Z3308,Z495,Z495⟩,⟨Z1181,Z4007,Z1181,Z1181⟩,Z1821,(R u121 Z2532 121)⟩,⟨⟨(R u70 Z670 70),Z3524,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1383,Z4098,Z1383,Z1383⟩,(R u7 Z1977 7),Z2693⟩,⟨⟨(R u90 Z873 90),Z3803,(R u90 Z873 90),(R u90 Z873 90)⟩,(R u90 Z1518 90),Z2223,Z2833⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R Z3237 u59 59) u61 61),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1053 u69 69),Z3949,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1653 1),Z2419⟩,⟨⟨Z527,Z3333,Z527,Z527⟩,⟨(R u121 (R u90 Z1249 90) 121),Z4026,(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,Z1846,Z2594⟩,⟨⟨(R u71 Z714 71),Z3613,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1411,Z4127,Z1411,Z1411⟩,Z2017,(R Z2748 u125 125)⟩,⟨⟨Z916,Z3860,Z916,Z916⟩,Z1543,Z2255,Z2855⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2866,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z928,Z3866,Z928,Z928⟩,Z1552,(R u106 Z2260 106)⟩,⟨⟨(R u71 Z311 71),(R (R Z3258 u123 123) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1060 6),Z3954,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1682 65),Z2425⟩,⟨⟨Z536,Z3353,Z536,Z536⟩,⟨(R u121 Z1258 121),Z4031,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1851,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u71 Z726 71),Z3618,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u90 Z1416 90),(R Z4132 u45 45),(R u90 Z1416 90),(R u90 Z1416 90)⟩,Z2028,Z2755⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2903,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z958,Z3897,Z958,Z958⟩,Z1578,(R Z2326 u125 125)⟩,⟨⟨(R u65 Z396 65),Z3275,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1102 70),Z3974,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1748,Z2460⟩,⟨⟨Z577,Z3424,Z577,Z577⟩,⟨(R (R u90 Z1320 90) u122 122),Z4065,(R (R u90 Z1320 90) u122 122),(R (R u90 Z1320 90) u122 122)⟩,(R u6 Z1909 6),Z2654⟩,⟨⟨Z771,Z3680,Z771,Z771⟩,⟨Z1462,Z4156,Z1462,Z1462⟩,(R u106 Z2154 106),(R u114 Z2786 114)⟩⟩,⟨⟨⟨Z187,Z3097,Z187,Z187⟩,⟨Z992,Z3915,Z992,Z992⟩,Z1611,(R u106 Z2366 106)⟩,⟨⟨(R u106 (R u90 Z463 90) 106),Z3297,(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,⟨(R u71 Z1152 71),Z3992,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1786,Z2485⟩,⟨⟨(R Z627 u69 69),Z3495,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1365,Z4085,Z1365,Z1365⟩,(R u70 Z1950 70),Z2682⟩,⟨⟨(R u65 Z824 65),Z3761,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1497,(R Z2195 u59 59),Z2812⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R Z3205 u122 122) u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1031,Z3935,Z1031,Z1031⟩,Z1629,(R Z2404 u45 45)⟩,⟨⟨Z507,Z3313,Z507,Z507⟩,⟨Z1196,Z4012,Z1196,Z1196⟩,Z1826,(R u114 Z2574 114)⟩,⟨⟨(R u70 Z679 70),Z3572,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1394,(R Z4104 u45 45),Z1394,Z1394⟩,(R u71 Z1993 71),Z2716⟩,⟨⟨(R u114 Z884 114),Z3823,(R u114 Z884 114),(R u114 Z884 114)⟩,(R u90 Z1525 90),Z2232,Z2838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2882,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,Z3875,Z935,Z935⟩,Z1563,(R u106 Z2264 106)⟩,⟨⟨Z315,(R (R Z3263 u123 123) u125 125),Z315,Z315⟩,⟨(R u6 Z1073 6),Z3960,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1718 u42 42) u50 50),Z2431⟩,⟨⟨Z550,Z3376,Z550,Z550⟩,⟨(R u90 Z1297 90),Z4036,(R u90 Z1297 90),(R u90 Z1297 90)⟩,Z1879,Z2621⟩,⟨⟨(R u71 Z732 71),Z3641,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1420,(R Z4137 u45 45),Z1420,Z1420⟩,Z2040,Z2762⟩⟩,⟨⟨⟨Z88,Z2908,Z88,Z88⟩,⟨Z972,Z3901,Z972,Z972⟩,Z1583,Z2343⟩,⟨⟨(R u65 Z408 65),Z3279,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1116 7),Z3978,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1754,Z2466⟩,⟨⟨Z583,Z3436,Z583,Z583⟩,⟨Z1330,Z4071,Z1330,Z1330⟩,(R u6 Z1920 6),Z2664⟩,⟨⟨Z784,Z3716,Z784,Z784⟩,⟨Z1471,Z4160,Z1471,Z1471⟩,(R (R u106 (R Z2164 u105 105) 106) u122 122),(R u114 Z2791 114)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3101 u122 122) u123 123),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z999,(R Z3921 u45 45),Z999,Z999⟩,Z1616,Z2371⟩,⟨⟨Z478,Z3301,Z478,Z478⟩,⟨Z1158,(R Z3998 u45 45),Z1158,Z1158⟩,Z1796,(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨(R u6 Z642 6),Z3509,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1372 u123 123),Z4089,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u7 Z1962 7),(R u114 Z2686 114)⟩,⟨⟨(R u65 Z832 65),Z3784,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1510,Z2205,Z2817⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3210 u122 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1037,Z3940,Z1037,Z1037⟩,Z1636,Z2411⟩,⟨⟨Z516,Z3318,Z516,Z516⟩,⟨Z1204,Z4017,Z1204,Z1204⟩,Z1831,(R u114 Z2583 114)⟩,⟨⟨(R u7 Z694 7),Z3578,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R u90 Z1404 90),Z4109,(R u90 Z1404 90),(R u90 Z1404 90)⟩,(R u71 Z2000 71),Z2729⟩,⟨⟨Z899,Z3829,Z899,Z899⟩,Z1535,Z2242,Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2887,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z945,Z3881,Z945,Z945⟩,Z1567,Z2268⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3267,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1086 70),Z3964,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u106 Z1724 106),Z2435⟩,⟨⟨Z554,Z3384,Z554,Z554⟩,⟨(R u90 Z1303 90),Z4042,(R u90 Z1303 90),(R u90 Z1303 90)⟩,Z1886,(R Z2641 u123 123)⟩,⟨⟨Z746,Z3654,Z746,Z746⟩,⟨Z1442,Z4142,Z1442,Z1442⟩,Z2049,(R Z2778 u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z2943 121),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,Z3905,Z976,Z976⟩,Z1587,Z2357⟩,⟨⟨(R (R Z446 u26 26) u42 42),Z3283,(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,⟨(R u7 Z1129 7),Z3982,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1773,Z2473⟩,⟨⟨Z610,Z3443,Z610,Z610⟩,⟨(R (R Z1346 u25 25) u59 59),Z4075,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u70 Z1935 70),(R u114 Z2674 114)⟩,⟨⟨Z790,Z3722,Z790,Z790⟩,⟨(R Z1479 u125 125),Z4164,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R (R u106 Z2169 106) u122 122),(R u114 Z2796 114)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u58 Z3175 58),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1003,Z3927,Z1003,Z1003⟩,Z1620,Z2382⟩,⟨⟨Z487,Z3305,Z487,Z487⟩,⟨Z1174,Z4004,Z1174,Z1174⟩,Z1804,(R u121 Z2528 121)⟩,⟨⟨(R u70 Z664 70),Z3515,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1380,Z4094,Z1380,Z1380⟩,(R u7 Z1971 7),Z2690⟩,⟨⟨Z845,Z3791,Z845,Z845⟩,(R u90 Z1514 90),(R (R Z2220 u105 105) u123 123),Z2821⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3233 u59 59) u61 61),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1045,Z3944,Z1045,Z1045⟩,Z1640,Z2415⟩,⟨⟨Z524,Z3322,Z524,Z524⟩,⟨Z1213,Z4022,Z1213,Z1213⟩,Z1839,(R (R u114 Z2591 114) u122 122)⟩,⟨⟨(R u7 Z704 7),Z3593,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1408,(R Z4123 u45 45),Z1408,Z1408⟩,Z2005,Z2742⟩,⟨⟨Z905,Z3854,Z905,Z905⟩,Z1539,(R u106 Z2252 106),Z2847⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2895,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z950,Z3885,Z950,Z950⟩,Z1572,Z2306⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3271,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1095 70),Z3970,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u114 Z1731 114),Z2456⟩,⟨⟨Z565,Z3390,Z565,Z565⟩,⟨(R u90 Z1312 90),Z4046,(R u90 Z1312 90),(R u90 Z1312 90)⟩,Z1895,(R Z2646 u123 123)⟩,⟨⟨Z758,Z3661,Z758,Z758⟩,⟨(R (R Z1454 u25 25) u61 61),Z4146,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2060,Z2782⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u58 Z3064 58),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z984,Z3911,Z984,Z984⟩,Z1607,(R u106 Z2361 106)⟩,⟨⟨(R u106 Z454 106),Z3293,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u71 Z1144 71),Z3988,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1778,Z2479⟩,⟨⟨Z618,Z3469,Z618,Z618⟩,⟨Z1354,Z4080,Z1354,Z1354⟩,(R u70 Z1944 70),Z2678⟩,⟨⟨(R u1 Z798 1),Z3756,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1484,Z2188,Z2807⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3182 u61 61),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1019,Z3931,Z1019,Z1019⟩,Z1624,Z2390⟩,⟨⟨Z500,Z3309,Z500,Z500⟩,⟨Z1186,Z4008,Z1186,Z1186⟩,Z1822,(R u114 Z2568 114)⟩,⟨⟨(R u70 Z673 70),Z3525,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1384,Z4099,Z1384,Z1384⟩,(R u7 Z1978 7),Z2698⟩,⟨⟨(R u114 Z875 114),Z3805,(R u114 Z875 114),(R u114 Z875 114)⟩,(R u90 Z1519 90),Z2228,Z2834⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3245,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1054 u69 69),Z3950,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1670 65),Z2420⟩,⟨⟨Z532,Z3335,Z532,Z532⟩,⟨(R u121 (R u90 Z1251 90) 121),Z4027,(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,Z1847,Z2600⟩,⟨⟨(R u71 Z717 71),Z3614,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u90 Z1412 90),Z4128,(R u90 Z1412 90),(R u90 Z1412 90)⟩,Z2019,(R Z2750 u125 125)⟩,⟨⟨Z921,Z3861,Z921,Z921⟩,Z1544,Z2256,Z2856⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
