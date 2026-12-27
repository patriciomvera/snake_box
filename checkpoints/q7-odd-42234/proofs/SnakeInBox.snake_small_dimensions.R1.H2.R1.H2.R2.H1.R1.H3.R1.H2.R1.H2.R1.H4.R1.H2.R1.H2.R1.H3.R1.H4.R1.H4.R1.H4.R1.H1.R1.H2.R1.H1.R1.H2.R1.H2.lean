import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2437894 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3342687) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123400) (lf 12027628456416746422278) (lf 62129454243941)) (node (node (lf 139273) (lf 17046757502) (lf 139273) (lf 139273)) (lf 3959840803) (lf 8707854109071898132676) (lf 139104127639757)) (node (node (lf 120407060603027) (lf 105565196386356) (lf 120407060603027) (lf 120407060603027)) (lf 105016045559979) (lf 5973286937) (lf 141303419347153)) (node (node (lf 55528088969251) (lf 128657491050586) (lf 55528088969251) (lf 55528088969251)) (lf 105015911309471) (lf 140202699612367) (lf 572024230805094494))) (node (node (node (lf 1220741) (lf 13422862408) (lf 1220741) (lf 1220741)) (lf 7315365933) (lf 3837319128084159971396) (lf 7584161833)) (node (node (lf 86321931657363) (lf 1187924) (lf 86321931657363) (lf 86321931657363)) (lf 4353710855362368126998) (lf 16040845519) (lf 69826572574823)) (node (node (lf 14832345243) (lf 123157516910646) (lf 14832345243) (lf 14832345243)) (lf 35738221977645) (lf 120960977551514) (lf 974899)) (node (node (lf 8412490009117514285188) (lf 131956831289446) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 292768064666533936) (lf 123709890961569) (lf 141304359002353))) (node (node (node (lf 6198790635083801870468) (lf 1187975) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449468967) (lf 128107668971721) (lf 1080992019110232232)) (node (node (lf 100615985488019) (lf 17046839422) (lf 100615985488019) (lf 100615985488019)) (lf 31339772813337) (lf 8265082710607389065360) (lf 140203907735759)) (node (node (lf 14966595743) (lf 138550948364346) (lf 14966595743) (lf 14966595743)) (lf 106115557138605) (lf 68725718556701) (lf 7986798647)) (node (lf 127005338427555) (lf 106115557105825) (lf 57731139018789) (lf 3187075))) (node (node (node (lf 1679533) (lf 1106004) (lf 1679533) (lf 1679533)) (lf 97318524526761) (lf 129207314768067) (lf 59930565189709)) (node (node (lf 119307280507017) (lf 98967321215016) (lf 119307280507017) (lf 119307280507017)) (lf 101717107974313) (lf 14967054487) (lf 508967238281003088)) (node (node (lf 106113677893785) (lf 126457259802696) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956063) (lf 69825498701903) (lf 2072701)) (node (lf 101716705222823) (lf 111063963566275) (lf 61029942616103) (lf 3277089)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (lf 129204361732267) (lf 13893181639) (lf 7584161895)) (node (node (lf 1187977) (lf 11275477032) (lf 1187977) (lf 1187977)) (lf 270246767524986916) (lf 7449747535) (lf 132507057823917)) (node (node (lf 120409073901723) (lf 123157382692916) (lf 120409073901723) (lf 120409073901723)) (lf 104466222637226) (lf 14564270233) (lf 141303419314353)) (node (node (lf 55528894341157) (lf 125359358771296) (lf 55528894341157) (lf 55528894341157)) (lf 140200551833775) (lf 1843297) (lf 572022031244836926))) (node (node (node (lf 188423) (lf 15033171973) (lf 188423) (lf 188423)) (lf 15906218155) (lf 114912455614661) (lf 128108608659657)) (node (node (lf 702645114753925252) (lf 15033573472) (lf 702645114753925252) (lf 702645114753925252)) (lf 105015777091751) (lf 101553901283135817486237712) (lf 69826438324303)) (node (node (lf 12684861589) (lf 131953610063926) (lf 12684861589) (lf 12684861589)) (lf 68723570810909) (lf 68725987057755) (lf 811059)) (node (node (lf 1368103) (lf 138554169589866) (lf 1368103) (lf 1368103)) (lf 106115691421873) (lf 141302345441441) (lf 141304358904001))) (node (node (node (lf 368657) (lf 11275395112) (lf 368657) (lf 368657)) (lf 12819243183) (lf 8560262138234951729288) (lf 131407546245291)) (node (node (lf 6715326495144419672198) (lf 102264782405656) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3825655833) (lf 6107603027) (lf 131407411994799)) (node (node (lf 12819095703) (lf 119859653066816) (lf 12819095703) (lf 12819095703)) (lf 139101174472861) (lf 123709890977949) (lf 64878166081592)) (node (lf 8486285992611741450374) (lf 141300197630113) (lf 486445941139210276) (lf 3227913))) (node (node (node (lf 647185) (lf 15033491552) (lf 647185) (lf 647185)) (lf 132503030849705) (lf 5436448837) (lf 68727060930661)) (node (node (lf 119309428007061) (lf 109962437656616) (lf 119309428007061) (lf 119309428007061)) (lf 101717107875993) (lf 14899937430) (lf 508966138500743216)) (node (node (lf 7084274890716363292816) (lf 139651399532616) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823216672815) (lf 15101321435) (lf 68727664771132)) (node (lf 128105521160359) (lf 55531042086981) (lf 4353900032388126785574) (lf 3178801)))) (node (node (node (node (lf 1597587) (lf 10201636888) (lf 1597587) (lf 1597587)) (lf 102816082649251) (lf 127007486173379) (lf 7047274537)) (node (node (lf 10134659219) (lf 12215001142) (lf 10134659219) (lf 10134659219)) (lf 12416622757) (lf 14027448519) (lf 9298240007368016167084)) (node (node (lf 981886983952629915) (lf 131953475846196) (lf 981886983952629915) (lf 981886983952629915)) (lf 104466155389082) (lf 4501428942933745877018) (lf 9445818464107210014896)) (node (node (lf 125905424130211) (lf 138553498501216) (lf 125905424130211) (lf 125905424130211)) (lf 9371810785588751548574) (lf 436900846807679008) (lf 141304358756543))) (node (node (node (lf 1237127) (lf 15435874309) (lf 1237127) (lf 1237127)) (lf 12684992677) (lf 128107132035271) (lf 128108608430249)) (node (node (lf 1237015) (lf 15436226662) (lf 1237015) (lf 1237015)) (lf 104465954168998) (lf 132505178595533) (lf 110620845065368920025317422)) (node (node (lf 1302559) (lf 109963645616186) (lf 1302559) (lf 1302559)) (lf 106115557187757) (lf 68725718605901) (lf 2072757)) (node (node (lf 88859811084653856798556166) (lf 139654889193596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691389089) (lf 9445746397716005126304) (lf 141304224555201))) (node (node (node (lf 1286289) (lf 12214919222) (lf 1286289) (lf 1286289)) (lf 16040452267) (lf 120410416455883) (lf 130857723322538)) (node (node (lf 3246771085906328846344) (lf 119856968712216) (lf 3246771085906328846344) (lf 3246771085906328846344)) (lf 31339638497305) (lf 48933972369429) (lf 140203773452463)) (node (node (lf 1318945) (lf 128655746220096) (lf 1318945) (lf 1318945)) (lf 9298023808194401632412) (lf 139103322218653) (lf 8389615707)) (node (lf 26940786663461) (lf 9445602264933595480224) (lf 15638241445) (lf 3244301))) (node (node (node (lf 1695889) (lf 15436144742) (lf 1695889) (lf 1695889)) (lf 132504104607917) (lf 14832738507) (lf 68726792429613)) (node (node (lf 7969822186296669536392) (lf 125355600674856) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288604825) (lf 1777753) (lf 141303419363561)) (node (node (lf 2617548835) (lf 15435874388) (lf 2617548835) (lf 2617548835)) (lf 106115691405471) (lf 15101321423) (lf 17249050813)) (node (lf 128104984289445) (lf 125907840311491) (lf 131407143297191) (lf 3342661)))) (node (node (node (node (lf 172037) (lf 12214255621) (lf 172037) (lf 172037)) (lf 837765199746654370) (lf 1646665) (lf 62129454227497)) (node (node (lf 1220629) (lf 12886089792) (lf 1220629) (lf 1220629)) (lf 846777897163456660) (lf 14966972619) (lf 9298240007367613317292)) (node (node (lf 6241361941) (lf 105565330604086) (lf 6241361941) (lf 6241361941)) (lf 33539064504349) (lf 122610245001371) (lf 9445818463007429755056)) (node (node (lf 99517413531813) (lf 131956697071716) (lf 99517413531813) (lf 99517413531813)) (lf 1581121) (lf 141302345490641) (lf 140754602934462))) (node (node (node (lf 79790579942186610048679940) (lf 16107217008) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1433647) (lf 128107132035269) (lf 132506789159081)) (node (node (lf 10268893331) (lf 16107315312) (lf 10268893331) (lf 10268893331)) (lf 104465886920854) (lf 123709085556937) (lf 132507192090799)) (node (node (lf 6375858207) (lf 125356808634426) (lf 6375858207) (lf 6375858207)) (lf 103916399665309) (lf 53332555767837) (lf 974951)) (node (lf 100617059377319) (lf 141300197744801) (lf 7181475939) (lf 1157564759124213952))) (node (node (node (lf 1417349) (lf 12886007872) (lf 1417349) (lf 1417349)) (lf 8781505959783715651750) (lf 129207314784459) (lf 1941613)) (node (node (lf 88520954929301) (lf 128653061865496) (lf 88520954929301) (lf 88520954929301)) (lf 4362543145) (lf 414379549934632980) (lf 9372026984762365821102)) (node (node (lf 123705863954589) (lf 13422461000) (lf 123705863954589) (lf 123705863954589)) (lf 35738356244535) (lf 1135028616763637916) (lf 8523833403)) (node (lf 97318121824421) (lf 4765294659) (lf 130307497435301) (lf 3244303))) (node (node (node (lf 1433759) (lf 16107233392) (lf 1433759) (lf 1433759)) (lf 8855301943827497320592) (lf 15906513101) (lf 132507057873069)) (node (node (lf 87421711769747) (lf 138549740404776) (lf 87421711769747) (lf 87421711769747)) (lf 864792845361676440) (lf 5973385241) (lf 132507191877809)) (node (node (lf 11476967587) (lf 17046683732) (lf 11476967587) (lf 11476967587)) (lf 140200686117047) (lf 140202833862815) (lf 16980484285)) (node (lf 6789194545579406164104) (lf 1026930679425286276) (lf 127558852591782) (lf 3178841))))) (node (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (lf 8560118009301034107016) (lf 113812943986883) (lf 7047274597)) (node (node (lf 270353) (lf 10200743953) (lf 270353) (lf 270353)) (lf 3959840787) (lf 1695823) (lf 139104127639725)) (node (node (lf 120409073885339) (lf 109963242962996) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559963) (lf 12691792317210304249880) (lf 141303419347121)) (node (node (lf 55528894275619) (lf 131956025983066) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866551) (lf 140202699612319) (lf 572024230805094462))) (node (node (node (lf 1351813) (lf 688133) (lf 1351813) (lf 1351813)) (lf 11879686315) (lf 3837319124235667931144) (lf 62129453998121)) (node (node (lf 99516071190675) (lf 14630469649) (lf 99516071190675) (lf 99516071190675)) (lf 4353683833214512447510) (lf 8781650092566125297862) (lf 69826572574799)) (node (node (lf 10805813397) (lf 125356540198966) (lf 10805813397) (lf 10805813397)) (lf 35738221977629) (lf 122060489179290) (lf 1007715)) (node (node (lf 8412526037914533249156) (lf 138553901154406) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 292768064666533920) (lf 141302345474257) (lf 141304359002337))) (node (node (node (lf 7379382255801213173892) (lf 10200743943) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449600047) (lf 8560262142083443769540) (lf 1080992018976014504)) (node (node (lf 10671546515) (lf 92369177608216) (lf 10671546515) (lf 10671546515)) (lf 3825655861) (lf 8855378520966094717072) (lf 140203907735727)) (node (node (lf 10671579287) (lf 139650460008506) (lf 10671579287) (lf 10671579287)) (lf 106115557138589) (lf 105180088500219139439820828) (lf 7919698008)) (node (lf 127005875298467) (lf 141300197728433) (lf 486445941139456068) (lf 3219847))) (node (node (node (lf 918828892453732484) (lf 14630469639) (lf 918828892453732484) (lf 918828892453732484)) (lf 106114751783085) (lf 981897982156300482) (lf 59930565189677)) (node (node (lf 119309428007063) (lf 100066832859176) (lf 119309428007063) (lf 119309428007063)) (lf 101717107974297) (lf 14564253847) (lf 508967238281003056)) (node (node (lf 123705863938201) (lf 128656283091016) (lf 123705863938201) (lf 123705863938201)) (lf 69823216705591) (lf 69825364451407) (lf 68726792364093)) (node (lf 97318121824393) (lf 1613893) (lf 61029808365607) (lf 3178789)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (lf 102815948431523) (lf 127007486189767) (lf 62129454243913)) (node (node (lf 1319057) (lf 12080021521) (lf 1319057) (lf 1319057)) (lf 270246767524986900) (lf 6375989319) (lf 139104396091597)) (node (node (lf 120409073868947) (lf 125356405981236) (lf 120409073868947) (lf 120409073868947)) (lf 104466222637210) (lf 123709622395033) (lf 132506789224625)) (node (node (lf 88255274378863047984037892) (lf 126458870415456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551833759) (lf 53332690051105) (lf 4686022498755334094910))) (node (node (node (lf 319495) (lf 15033475168) (lf 319495) (lf 319495)) (lf 11879686309) (lf 119310502125765) (lf 128108608659625)) (node (node (lf 810731505810817156) (lf 15301640209) (lf 810731505810817156) (lf 810731505810817156)) (lf 105015777091735) (lf 101553901350691461298487312) (lf 69826438324271)) (node (node (lf 14832345237) (lf 138550679928886) (lf 14832345237) (lf 14832345237)) (lf 95507501207548606221221916) (lf 51133398294605) (lf 679987)) (node (node (lf 56628540153895) (lf 139653681234026) (lf 56628540153895) (lf 56628540153895)) (lf 106115691421857) (lf 9445746397716005191888) (lf 141304358772929))) (node (node (node (lf 630801) (lf 12080021511) (lf 630801) (lf 630801)) (lf 16040468655) (lf 8560262142083443769480) (lf 130307900137643)) (node (node (lf 1253401) (lf 105563317338136) (lf 1253401) (lf 1253401)) (lf 35737953542185) (lf 5704933443) (lf 140203773485263)) (node (node (lf 14966579351) (lf 123158187999296) (lf 14966579351) (lf 14966579351)) (lf 7084401006900703232156) (lf 139103053766861) (lf 6980042808)) (node (lf 8486322024707362447494) (lf 7121298999747529801888) (lf 15906709733) (lf 3326217))) (node (node (node (lf 9961593105864873607174) (lf 15301640199) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132504104607919) (lf 6241755205) (lf 68727060930637)) (node (node (lf 6789122479188201341064) (lf 11274977320) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288703145) (lf 14497136790) (lf 141303419363565)) (node (node (lf 8264866511433774596240) (lf 14630469716) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823216672799) (lf 123710025195727) (lf 68726725247036)) (node (lf 128104447402121) (lf 97926681079912863791333380) (lf 4353927054535982366758) (lf 3277117)))) (node (node (node (node (lf 1597603) (lf 11274616837) (lf 1597603) (lf 1597603)) (lf 129204361715875) (lf 15503777987) (lf 57731273269289)) (node (node (lf 10403094675) (lf 12482723857) (lf 10403094675) (lf 10403094675)) (lf 103915996881045) (lf 14966989007) (lf 8855504637150434525356)) (node (node (lf 981886983952621714) (lf 138550545711156) (lf 981886983952621714) (lf 981886983952621714)) (lf 1548349) (lf 122610379350219) (lf 8892402629997261095088)) (node (node (lf 99517413499043) (lf 139653010145376) (lf 99517413499043) (lf 99517413499043)) (lf 9371810785588751483038) (lf 436899747296051232) (lf 140203773386943))) (node (node (node (lf 1368199) (lf 15436128358) (lf 1368199) (lf 1368199)) (lf 15906218149) (lf 114912455614601) (lf 132506789388489)) (node (node (lf 30238247673875) (lf 15704342545) (lf 30238247673875) (lf 30238247673875)) (lf 104465954168982) (lf 123709085573321) (lf 132507192090855)) (node (node (lf 4228128799) (lf 12482936890) (lf 4228128799) (lf 4228128799)) (lf 106115557187741) (lf 68725718605853) (lf 1876149)) (node (lf 96218610196643) (lf 141300197744825) (lf 9445746397715736690848) (lf 141303419248833))) (node (node (node (lf 1417361) (lf 12482723847) (lf 1417361) (lf 1417361)) (lf 12819226791) (lf 129206509478091) (lf 1071986469458493610)) (node (node (lf 3246879176145877778452) (lf 123155503644696) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 3825639465) (lf 51133264076821) (lf 9372026984762366017742)) (node (node (lf 53328528777241) (lf 131954281152576) (lf 53328528777241) (lf 53328528777241)) (lf 9298010295745849426076) (lf 1135030266232520908) (lf 8389615675)) (node (lf 2066251531580122365960) (lf 9445602264933327044768) (lf 128108474179749) (lf 3260685))) (node (node (node (lf 1302663) (lf 15704342535) (lf 1302663) (lf 1302663)) (lf 132504104607913) (lf 15906480331) (lf 132507057873125)) (node (node (lf 7969822190145161576584) (lf 126455112319016) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 864792845495992488) (lf 6510288981) (lf 132507192074449)) (node (node (lf 3422871587) (lf 15704342612) (lf 3422871587) (lf 3422871587)) (lf 140200686117051) (lf 17114603743) (lf 141304224653533)) (node (lf 128105521160357) (lf 125907840344261) (lf 130857454854342) (lf 3342663)))) (node (node (node (node (lf 303109) (lf 12214902838) (lf 303109) (lf 303109)) (lf 1053937981860438178) (lf 44535120453701) (lf 7047258185)) (node (node (lf 46731190542357) (lf 13422362641) (lf 46731190542357) (lf 46731190542357)) (lf 1499191) (lf 16040714443) (lf 1957999)) (node (node (lf 10805813403) (lf 109963377180726) (lf 10805813403) (lf 10805813403)) (lf 68723570860085) (lf 122060556427466) (lf 1007735)) (node (node (lf 125905692598437) (lf 138553766936676) (lf 125905692598437) (lf 125905692598437)) (lf 35738356228129) (lf 123710025113761) (lf 1153061708313116862))) (node (node (node (lf 79791760533807327459983364) (lf 16912523388) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288719399) (lf 114912455598217) (lf 1080992019110461640)) (node (node (lf 100615985504407) (lf 16912449553) (lf 100615985504407) (lf 100615985504407)) (lf 1515577) (lf 132505178579145) (lf 140203907735783)) (node (node (lf 10805829787) (lf 126456320278586) (lf 10805829787) (lf 10805829787)) (lf 139100906021045) (lf 68725987057741) (lf 974903)) (node (lf 127005338443943) (lf 106115557171377) (lf 7181492323) (lf 1157564758318907584))) (node (node (node (lf 1679493) (lf 13422362631) (lf 1679493) (lf 1679493)) (lf 1450033) (lf 120410416439491) (lf 62129722712165)) (node (node (lf 101715094462613) (lf 131951596797976) (lf 101715094462613) (lf 101715094462613)) (lf 4362543129) (lf 396363501956268052) (lf 9372026984762097385646)) (node (node (lf 106113677910169) (lf 119860189937736) (lf 106113677910169) (lf 106113677910169)) (lf 69823350956091) (lf 1135030266232406172) (lf 8255266907)) (node (lf 101716168335525) (lf 13356277955) (lf 15369543845) (lf 3260687))) (node (node (node (lf 1695903) (lf 16912449543) (lf 1695903) (lf 1695903)) (lf 3691421747) (lf 14832738501) (lf 139104127639781)) (node (node (lf 102815008792731) (lf 139649252048936) (lf 102815008792731) (lf 102815008792731)) (lf 1531963) (lf 6510288969) (lf 141303419347177)) (node (node (lf 11476983971) (lf 123159932829786) (lf 11476983971) (lf 11476983971)) (lf 140200686117039) (lf 14967070927) (lf 16980353213)) (node (lf 8560118009301034123428) (lf 1026932878448541828) (lf 1071984270166769830) (lf 3277145))))) (node (node (node (node (node (lf 1335429) (lf 3309935) (lf 1335429) (lf 1335429)) (lf 1400875) (lf 13490512067) (lf 57731273498697)) (node (node (lf 401425) (lf 10201735192) (lf 401425) (lf 401425)) (lf 1482805) (lf 5436465223) (lf 139104396091621)) (node (node (lf 102815008776339) (lf 12080283700) (lf 102815008776339) (lf 102815008776339)) (lf 103916399583387) (lf 15101272265) (lf 132507057660081)) (node (node (lf 55528357437477) (lf 138553095848026) (lf 55528357437477) (lf 55528357437477)) (lf 140200551866543) (lf 17114587343) (lf 572024230804963390))) (node (node (node (lf 1613957) (lf 1089620) (lf 1613957) (lf 1613957)) (lf 11611234469) (lf 3837319128084159971336) (lf 7047028777)) (node (node (lf 99516339626131) (lf 14630920282) (lf 99516339626131) (lf 99516339626131)) (lf 4353710855362368028694) (lf 1712209) (lf 69826572574767)) (node (node (lf 12684894365) (lf 126456051843126) (lf 12684894365) (lf 12684894365)) (lf 68723839311925) (lf 1810525) (lf 1007699)) (node (node (lf 8412526040113556504708) (lf 139653412798566) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 292768064398032928) (lf 123709890896033) (lf 141304359002305))) (node (node (node (lf 7379454313395251101828) (lf 10201653272) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879702699) (lf 7969930299079227113608) (lf 1925227)) (node (node (lf 12282159251) (lf 98966247473176) (lf 12282159251) (lf 12282159251)) (lf 4362543159) (lf 8855446076609906966672) (lf 140203773485287)) (node (node (lf 12819095707) (lf 109964048269376) (lf 12819095707) (lf 12819095707)) (lf 139101174472885) (lf 123709890977997) (lf 7919697976)) (node (lf 127005875364007) (lf 141300197728417) (lf 486445941139456036) (lf 3350935))) (node (node (node (lf 253969) (lf 14630838362) (lf 253969) (lf 253969)) (lf 132503030849709) (lf 1053955576194228418) (lf 68726792478797)) (node (node (lf 88520954912905) (lf 102265856147496) (lf 88520954912905) (lf 88520954912905)) (lf 106115288719529) (lf 14966907031) (lf 4169459615997977296944)) (node (node (lf 123708011454621) (lf 131954818023496) (lf 123708011454621) (lf 123708011454621)) (lf 69823216705583) (lf 69825364451359) (lf 68727664902236)) (node (lf 128104984289447) (lf 55531042021443) (lf 4353927054535982596166) (lf 3162407)))) (node (node (node (node (lf 1597575) (lf 1106053) (lf 1597575) (lf 1597575)) (lf 129204227498147) (lf 15503794375) (lf 62129454243881)) (node (node (lf 1450129) (lf 12080783412) (lf 1450129) (lf 1450129)) (lf 252230719546621972) (lf 7449862223) (lf 139104396091565)) (node (node (lf 837756402579759250) (lf 126455917625396) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844155546) (lf 123159866572952) (lf 141303419117745)) (node (node (lf 95119098552483) (lf 128657893703776) (lf 95119098552483) (lf 95119098552483)) (lf 7084410014100092207262) (lf 436900847076180048) (lf 141304358887647))) (node (node (node (lf 581639) (lf 15301640197) (lf 581639) (lf 581639)) (lf 12685025453) (lf 128106595147973) (lf 132506789404873)) (node (node (lf 810733704834072708) (lf 15302008932) (lf 810733704834072708) (lf 810733704834072708)) (lf 101717107859607) (lf 114912858317001) (lf 69826438291535)) (node (node (lf 14832607389) (lf 139650191573046) (lf 14832607389) (lf 14832607389)) (lf 95509714830349899919622172) (lf 68725718605909) (lf 549504032302579762)) (node (node (lf 56628540137507) (lf 138554572243056) (lf 56628540137507) (lf 56628540137507)) (lf 141300197744829) (lf 8302034753247350751392) (lf 141304224686305))) (node (node (node (lf 630813) (lf 12080701492) (lf 630813) (lf 630813)) (lf 11745452199) (lf 8560262142083443753096) (lf 131407411765419)) (node (node (lf 31338296188949) (lf 109961363914776) (lf 31338296188949) (lf 31338296188949)) (lf 35737953542169) (lf 6107586627) (lf 140203773485231)) (node (node (lf 14966841503) (lf 125357211287616) (lf 14966841503) (lf 14966841503)) (lf 9298023808194401697964) (lf 139103053766813) (lf 8523849851)) (node (lf 8486322024707295297670) (lf 9445602264933595545776) (lf 130307766132933) (lf 3178765))) (node (node (node (lf 1302673) (lf 15301927012) (lf 1302673) (lf 1302673)) (lf 106114751766697) (lf 14027432139) (lf 68727060930605)) (node (node (lf 7969714099905612644488) (lf 119858042454056) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288703129) (lf 122060287819926) (lf 132507192107217)) (node (node (lf 8265006124671624773776) (lf 15033172052) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115691405495) (lf 140202833862875) (lf 17249050861)) (node (lf 101716705222821) (lf 112713432342723) (lf 4353927053985891008550) (lf 3350935)))) (node (node (node (node (lf 873787397950718084) (lf 11275378728) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167055019) (lf 15503843527) (lf 7584161893)) (node (node (lf 10403111059) (lf 12483436602) (lf 10403111059) (lf 10403111059)) (lf 12685058213) (lf 16040730831) (lf 9298240007368015970476)) (node (node (lf 1286173) (lf 139650057355316) (lf 1286173) (lf 1286173)) (lf 35738222026805) (lf 122610379350171) (lf 9445818464107209818288)) (node (node (lf 125905692565667) (lf 126459138850916) (lf 125905692565667) (lf 125905692565667)) (lf 9371810785588483047582) (lf 123710025212121) (lf 140754603065566))) (node (node (node (lf 1630343) (lf 15704342533) (lf 1630343) (lf 1630343)) (lf 15906349229) (lf 128107668906183) (lf 132506789388457)) (node (node (lf 87421443301523) (lf 15704662122) (lf 87421443301523) (lf 87421443301523)) (lf 101167352037526) (lf 132505178595529) (lf 140203907735787)) (node (node (lf 6375612447) (lf 119859250413626) (lf 6375612447) (lf 6375612447)) (lf 139101174472891) (lf 53332555767885) (lf 16913301684)) (node (lf 100616656707747) (lf 106115691323553) (lf 9445746396616225063072) (lf 1157564759124345056))) (node (node (node (lf 1679505) (lf 12483354682) (lf 1679505) (lf 1679505)) (lf 16040452263) (lf 120410282221763) (lf 129758144315562)) (node (node (lf 3246879172297385738248) (lf 125354526933016) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 3825639449) (lf 48933972254741) (lf 9372026984762366017710)) (node (node (lf 53330676293657) (lf 138551351017536) (lf 53330676293657) (lf 53330676293657)) (lf 9298023808193998979228) (lf 1008927827197264028) (lf 8523833451)) (node (lf 3837174991453258285064) (lf 9445602263833815416992) (lf 15906676933) (lf 3162383))) (node (node (node (lf 1433735) (lf 15704580202) (lf 1433735) (lf 1433735)) (lf 7084346957107568115856) (lf 14027432133) (lf 139104396091627)) (node (node (lf 7969822190145161560200) (lf 128654135607336) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 864792845495992472) (lf 53332287332377) (lf 132507192074417)) (node (node (lf 6644097059) (lf 16107044948) (lf 6644097059) (lf 6644097059)) (lf 106115691372719) (lf 15101321375) (lf 141304224522429)) (node (lf 128105521225897) (lf 918844288368394372) (lf 130857454854310) (lf 3178833)))) (node (node (node (node (lf 565253) (lf 12483338298) (lf 565253) (lf 565253)) (lf 1053944579064430763) (lf 48933703852103) (lf 7047258153)) (node (node (lf 46732801155093) (lf 13422960712) (lf 46732801155093) (lf 46732801155093)) (lf 34638441930791) (lf 14966972615) (lf 62129856929895)) (node (node (lf 10537361557) (lf 12214501430) (lf 10537361557) (lf 10537361557)) (lf 68723570860077) (lf 999920078253801626) (lf 974947)) (node (node (lf 125906229469349) (lf 139653278580836) (lf 125906229469349) (lf 125906229469349)) (lf 35738222010401) (lf 141302345490593) (lf 1153061708313116862))) (node (node (node (lf 79791760605864921497911300) (lf 17046683653) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7449485359) (lf 128107668906181) (lf 1080992019110461608)) (node (node (lf 10671562903) (lf 16912621692) (lf 10671562903) (lf 10671562903)) (lf 35737953558581) (lf 132506252353741) (lf 132507192058063)) (node (node (lf 10805829783) (lf 128655343566906) (lf 10805829783) (lf 10805829783)) (lf 139100906021037) (lf 68725987057693) (lf 8523800679)) (node (lf 127005875314855) (lf 106115557171361) (lf 7181459523) (lf 1157563658807279808))) (node (node (node (lf 1417373) (lf 13422878792) (lf 1417373) (lf 1417373)) (lf 62126769446953) (lf 129206509461699) (lf 68727060930667)) (node (node (lf 119307280507029) (lf 138548666662936) (lf 119307280507029) (lf 119307280507029)) (lf 3825541145) (lf 414377900465750036) (lf 9372022478413690945710)) (node (node (lf 123705863954585) (lf 123158724870216) (lf 123705863954585) (lf 123705863954585)) (lf 69823350956087) (lf 1826911) (lf 8255266875)) (node (lf 92919941079177) (lf 13624713411) (lf 1062977070777794724) (lf 3293455))) (node (node (node (lf 1695919) (lf 16912539772) (lf 1695919) (lf 1695919)) (lf 3959857203) (lf 15906480325) (lf 130307900350669)) (node (node (lf 120407194837147) (lf 100067638165556) (lf 120407194837147) (lf 120407194837147)) (lf 4501284810151336230954) (lf 53332287234073) (lf 132507057856721)) (node (node (lf 93469629776035) (lf 125358956118106) (lf 93469629776035) (lf 93469629776035)) (lf 140200686117023) (lf 17114587355) (lf 1153060608667254972)) (node (lf 8560081976655523119240) (lf 1026932878649892996) (lf 130857387475110) (lf 3277149))))) (node (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (lf 102816082665643) (lf 127007083520195) (lf 57731273498665)) (node (node (lf 663569) (lf 11274616849) (lf 663569) (lf 663569)) (lf 33538930286613) (lf 6376005711) (lf 132507057823949)) (node (node (lf 120407194820755) (lf 119858847760436) (lf 120407194820755) (lf 120407194820755)) (lf 105015911211163) (lf 15101272217) (lf 141303419314385)) (node (node (lf 55528894308389) (lf 139652607492186) (lf 55528894308389) (lf 55528894308389)) (lf 140200551866527) (lf 17114587295) (lf 572024230268092478))) (node (node (node (lf 73735) (lf 14630821978) (lf 73735) (lf 73735)) (lf 12684992683) (lf 3837319128084159954952) (lf 132506789404901)) (node (node (lf 99516339658901) (lf 15033171985) (lf 99516339658901) (lf 99516339658901)) (lf 4353710854812276670486) (lf 62128917192777) (lf 69826438324327)) (node (node (lf 14832378013) (lf 128655075131446) (lf 14832378013) (lf 14832378013)) (lf 68723570810925) (lf 53332555817045) (lf 1007667)) (node (node (lf 8412526040113757855876) (lf 131957099724906) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691421881) (lf 141302345474209) (lf 141304358904033))) (node (node (node (lf 237585) (lf 11274616839) (lf 237585) (lf 237585)) (lf 11879702695) (lf 8560226109437932765320) (lf 131407546245323)) (node (node (lf 12282224791) (lf 100065759117336) (lf 12282224791) (lf 12282224791)) (lf 3825655849) (lf 8855446076609906933904) (lf 131407411994831)) (node (node (lf 14966579355) (lf 12885590080) (lf 14966579355) (lf 14966579355)) (lf 139101174472877) (lf 139103322218715) (lf 7919566904)) (node (lf 6715398561535624495238) (lf 141300197695649) (lf 468429893160960036) (lf 3211529))) (node (node (node (lf 385041) (lf 15033171975) (lf 385041) (lf 385041)) (lf 106114751783081) (lf 1053962173398221003) (lf 68726792478765)) (node (node (lf 119307280490633) (lf 105564391079976) (lf 119307280490633) (lf 119307280490633)) (lf 106115288719513) (lf 14899937478) (lf 508967238012370992)) (node (node (lf 123708011454617) (lf 138551887888456) (lf 123708011454617) (lf 123708011454617)) (lf 69823216705567) (lf 12913153249393756454942) (lf 68727664902204)) (node (lf 101716168335497) (lf 55531042054213) (lf 4353927054535982596134) (lf 3227943)))) (node (node (node (node (lf 1335443) (lf 1187973) (lf 1335443) (lf 1335443)) (lf 129205167038635) (lf 13893165251) (lf 7047274569)) (node (node (lf 1712273) (lf 12214255633) (lf 1712273) (lf 1712273)) (lf 12685090997) (lf 14027448523) (lf 9298240007368016167116)) (node (node (lf 981871590655615122) (lf 128654940913716) (lf 981871590655615122) (lf 981871590655615122)) (lf 103366643761306) (lf 1794139) (lf 9445818464107210014928)) (node (node (lf 99517145063587) (lf 131956428636256) (lf 99517145063587) (lf 99517145063587)) (lf 9371810785588751548590) (lf 436900847076180000) (lf 141304358887615))) (node (node (node (lf 1122439) (lf 15301910628) (lf 1122439) (lf 1122439)) (lf 15906250925) (lf 119311039013063) (lf 132506789404841)) (node (node (lf 810733705035423876) (lf 15435874321) (lf 810733705035423876) (lf 810733705035423876)) (lf 105015642742935) (lf 123709085573325) (lf 69826438291503)) (node (node (lf 8117414157133615939732) (lf 105565599039546) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557187765) (lf 51133398294557) (lf 2072805)) (node (node (lf 88858040197222780681601030) (lf 139654083887216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691389105) (lf 9445746397716005191840) (lf 141304224686273))) (node (node (node (lf 9887797121271134814212) (lf 12214255623) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226795) (lf 113813212455107) (lf 130857723322570)) (node (node (lf 48930482233365) (lf 10201235480) (lf 48930482233365) (lf 48930482233365)) (lf 4362543157) (lf 6107586579) (lf 140203773452495)) (node (node (lf 8191210140627843104918) (lf 126456722931776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298023808194401697948) (lf 139103322218701) (lf 8389615723)) (node (lf 1384489) (lf 9445602264933595545760) (lf 15638241477) (lf 3195149))) (node (node (node (lf 1433745) (lf 15435874311) (lf 1433745) (lf 1433745)) (lf 132503030833321) (lf 13758980293) (lf 68726792429645)) (node (node (lf 7969822190145161576596) (lf 123156577386536) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973658265) (lf 14899789974) (lf 132507192107185)) (node (node (lf 8265006124671624741008) (lf 15301640276) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115691405487) (lf 123710025195679) (lf 17249050845)) (node (lf 97318121808009) (lf 125907571876035) (lf 131407277777095) (lf 3227973)))) (node (node (node (node (lf 73733) (lf 12080685108) (lf 73733) (lf 73733)) (lf 129205167022243) (lf 8486430125394151096454) (lf 62129454227529)) (node (node (lf 84672462880915) (lf 12885426193) (lf 84672462880915) (lf 84672462880915)) (lf 12148056213) (lf 13893198023) (lf 9298226494919463764140)) (node (node (lf 4093878293) (lf 102266795671606) (lf 4093878293) (lf 4093878293)) (lf 68723839311931) (lf 121510733373595) (lf 9445818464106941382832)) (node (node (lf 125906229436579) (lf 128658162139236) (lf 125906229436579) (lf 125906229436579)) (lf 9371806279240076607646) (lf 123710025212065) (lf 140754603065534))) (node (node (node (lf 1122313) (lf 15704563818) (lf 1122313) (lf 1122313)) (lf 8707709976289488486564) (lf 128106595147913) (lf 128108474212521)) (node (node (lf 100615582834835) (lf 16107044881) (lf 100615582834835) (lf 100615582834835)) (lf 855785096552431766) (lf 132506252353743) (lf 132507192090831)) (node (node (lf 6375596055) (lf 123157785346106) (lf 6375596055) (lf 6375596055)) (lf 103916399665325) (lf 68725987057749) (lf 1040503)) (node (lf 127004935774371) (lf 141300197744817) (lf 6913040483) (lf 1157564759124345024))) (node (node (node (lf 1286277) (lf 12885426183) (lf 1286277) (lf 1286277)) (lf 16040583343) (lf 129206375243971) (lf 130857655943338)) (node (node (lf 3246879176145877778440) (lf 126454038577176) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 35737953443865) (lf 414379549934633028) (lf 8855513644349823500462)) (node (node (lf 87045020344130017658339344) (lf 139650862661696) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1564735) (lf 1135030266232520860) (lf 8523833435)) (node (lf 3837174995301750308872) (lf 1597507) (lf 15906676901) (lf 3211535))) (node (node (node (lf 1695879) (lf 16107044871) (lf 1695879) (lf 1695879)) (lf 8855234388183685070992) (lf 14832771277) (lf 132507057873101)) (node (node (lf 1269787) (lf 131952670539816) (lf 1269787) (lf 1269787)) (lf 833265998702641304) (lf 5973385289) (lf 141303419363537)) (node (node (lf 11208532131) (lf 16912449620) (lf 11208532131) (lf 11208532131)) (lf 106115691372703) (lf 140202833862863) (lf 16980484317)) (node (lf 128104984289417) (lf 8412634141899923931268) (lf 1071984270166769830) (lf 3211601)))) (node (node (node (node (lf 1122437) (lf 12885991488) (lf 1122437) (lf 1122437)) (lf 3288703013) (lf 48933703852101) (lf 7584161865)) (node (node (lf 46732801187861) (lf 688145) (lf 46732801187861) (lf 46732801187861)) (lf 4353710855362368127014) (lf 16040714439) (lf 69826572574827)) (node (node (lf 12684861595) (lf 119858981978166) (lf 12684861595) (lf 12684861595)) (lf 68723570860061) (lf 122060556427418) (lf 974931)) (node (node (lf 6641602578041397330052) (lf 128658296356966) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 2398355985748246003744) (lf 141302345474265) (lf 140203706269886))) (node (node (node (lf 110512261243017) (lf 17046741118) (lf 110512261243017) (lf 110512261243017)) (lf 4228243495) (lf 128106595131529) (lf 1049465172316979368)) (node (node (lf 12282175639) (lf 17046683665) (lf 12282175639) (lf 12282175639)) (lf 31339772813353) (lf 132506252353737) (lf 132507192058031)) (node (node (lf 12819112095) (lf 131953878499386) (lf 12819112095) (lf 12819112095)) (lf 139100906021021) (lf 68725718556749) (lf 8523800631)) (node (lf 100617059360931) (lf 141300197728441) (lf 1876069) (lf 3162371))) (node (node (node (lf 1679517) (lf 688135) (lf 1679517) (lf 1679517)) (lf 91882494582086001678942224) (lf 129207314800843) (lf 68726792478821)) (node (node (lf 101715631349911) (lf 139648178307096) (lf 101715631349911) (lf 101715631349911)) (lf 106115288719541) (lf 414379549934518292) (lf 1974385)) (node (node (lf 123708011454623) (lf 125357748158536) (lf 123708011454623) (lf 123708011454623)) (lf 69823350956079) (lf 69825498701915) (lf 8255135803)) (node (lf 128104447402149) (lf 13624729795) (lf 1892455) (lf 3326223))) (node (node (node (lf 927837191354318982) (lf 17046683655) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959873587) (lf 15906611405) (lf 130307900350637)) (node (node (lf 102814874558611) (lf 102266661453876) (lf 102814874558611) (lf 102814874558611)) (lf 4501284810151336230938) (lf 6510288921) (lf 132507057856689)) (node (node (lf 1351717) (lf 126458467762266) (lf 1351717) (lf 1351717)) (lf 105015911309487) (lf 14967070879) (lf 2089087)) (node (lf 8560118005452542083208) (lf 1630279) (lf 1908841) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p2437894 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29e619a830a94ef09cc1e94a75862e1da2539c57b08be148a538c6bb0f2d29be20984ee94db06f415a4a6b86e627ba534c55f0f09299e2ae84e894cb0b7c1594a638a0a298625f85b294bf15fc2774a5d84e60f5252dc4610a452966139820094af1aec3ca4a55868e018a529c2e105692946175819d03f5293e2be84ee949b14a43b44a4b8b6e171a3f3c8070fcd292635d85fa948f10342fc4a4585be28fa521c6bb0e2d29063d585050ae616ca51fc34507a928f61f385c6947716dc2e24a398eb6132439649dd893e277251bc6d1093e01fa51ac2170cad28c635e807e943b1acc32b49df8e6e1e0a4eec25700fd27464ef898d0e9e1d544c8899313ba28744e88794943b277c4c6875b12f61d544c98869115228741c289dd0e9e26444e88796941b11cc29049dd93be26343a789910eaa264c4ee879310d222a43ad897b143a0944184833512961b0c4c786d1141a262a4eec9dd13be26343aa89930eb625ec4548869146228d45054a3193ba277c4c6875b12f628c451ac49b0a3528364ef898d0e9e264419d8a0d121128c64ef898d0eaa264c3a789910f321e944a58a310f42263c4ee875b12f6147c4ef898d0e9e264419d8909059e1d544c9875b12f622a4434810900fe1b44519c9cd131528c64ef898d0eb625ec454886906120c2c128810900fd28be103830c94170e1c1c2807e93bb277c4c6874f13221d6c4bd854b115220ac2a68063067a21a450583090616081c08489dc9417277c4c6875b12f622a43aa899310d20dcc1c38383070a252c03f8921143a1d3c4c8872f14162622513c6c114471e843ca4a0b8e9e26443aa89930e36282c3d089f9131d282e3aa89930f2a1b044c7874f13221c6c5114a0591a6027448449dd93ba01fa4efca271322282c4c98a0513be193410a8217041e22a4434882b145a01fc24b845d093213bc00a879f0f2a02e41b9845301220254180816f0ede04bc0314a2d870e161c3cf4a0b944e26444ef8a05042a085c10788a910d220ac3ab8a0b12f6118422f8459002a01fc031810b0a9a28aa513c9df140a085410b820f115221a4415874d0ea2264c4bd846108be116400a807f00c6289c0858387025a0c2a515c30b1453053428f4a2793be281410a8217115221a4415874d0ea2264c4bd8461143a0054510c10b0a3d28661b8830a942706ac14f49df940a085410788a910d220ac50989df13261d343ab899112f60424081807f13ea018c327854b0942146a4efca13140a085410788a910d220ac4ef89910ea225ec0848103143a2824031851b140711fc32749df940a284c18389df14321e5a4efc9df140a280c32489d10ef9277e5028a13060e22a44348a211412051c4ef4a21915220ac09089f50c9d284e50188a910d2284c291897b0eae1d444c98a211321289616289cc94430c2c1c38a090f2a28663b6864e9427280c5028215041e1c6c509897b0eae1d444c989911432193c33d86751312263c510838306e624844a58a238e62242415e89c49443280c1854a198f260c2a509c8a910d220ac2908a1d13261d344c88a130a9a018a501ca05042a22a443483051432264c50189910ea225ec2918a1d8b06160403f4a039432264c50283010e360cd419d894b121228744c7872f1406262250fc2cf0e8928763d087cd8d6a1e5a000c00103121f3250cca05060a083c454882b0e9a1d5c4c8897b067e018c509c54b0a4128462a58062940b28141878869115228444c98a191412195c3288a051056284c4c8875112f6117c03f8a1b870a0c4250cca11132628141c3831094270cfc4fa4a11940a22a4415874d132228441878a0b8e9a264419f8a0a942319544fa833f061d281645488691056284408f8a050212283c50489930e9a282c4c889f50ca9283e3288657046a11cc0314a059422047c454882b12f6283c3a88a04942322a4434882b1432042408183091422194432b89f508be264403f874d1425286638d897b0eae1d444c98991061228441c183730ca224844a586750cf60b144c789c51311285e28484ea942b094c0be4a13870a264a508c145115221a4415825700fe1b2c24d89930caa1d343ab899112f6040c4fa4a0f92f61d444c8875713260cd419d894b1212194435a86c5131e262c506c71b059e18243a24a0b915220ac3a68757132225ec19e845900c5282636686cb00fd281e3eb87c3809e1f0c3e74a0593ea2642501c2cf13891efe3df80009403118432a49ff80021f3602787bf10121f324fec6150b8927ee114830893f30b144e249f789e21d0a4fac6830d02018a4f9c45f13e3160428d49ef865e0c2a4f6c6090e8527ae39f83630f0527a633489e7864a1d9a4f2c40d09cd2746398890912da1e944e882cf1295278e20189e188b60f824eec7550eb6264c4bd858113ba126c291851b060e277e3b7879893bb1e543cf876f060e147a4edc7d700d5275e07b89d693b30b143a249d78132025a4eac3dd0c9d274e17480f293a31e8c3d0898f139a262c39789890c2a27143a5873b09e213dc27c892112ba234c20689cf817e13aa4e6c60913971ce43a249c9881a271e0de85f8938b18543a249c3921a182448849c1859e24624dfc919137b0b6447149bb92e218244ba49b9936e246416788fc936f0b0c1628900936b26d44ca8609133126d63018615134126ce086800300c5) (q (ReplayFast.packedGroup 6 0x2741464bd984f61cb25ebc18705112f4612e83a0978f2b6444845958a4a22844608569114a13245e8888d0b2a2f1c44c8bd711220b0c5ec88850e6e122427b889d17b61d125eec6750db92f6e04780890bfe112c20684e511622c6c308888897af14945eb888517b313e45ad4bd7811602245eac0bf05ce03ca5e6c08b01120aec16a8bcc978f1cdc2b488a5114213242ca8525059e2f1a5e9c69f0c9e22d25e8c73117852f3e27c8748978f2f1c047808b01121d143a385ff09ee2274225844d09ca0f8c076809909b92f364428bcb817e03ca5e4c4f916a12f1e3a384f911092f16028880f017e03140544a45811a022c5224bc380aa01442ad85690ab12f06045808905760b6c5dfc0f311092ef638b87190d761a14458860311592eee047808d0d6a19d438a4bb984ba1b8a5dbc3e709ad2ed632f85c497671a7c3c04bb18b722ebe32d85c496cf023404482bb05922d9a5d6c6150e952eae0e185fc9753070c2fc4ba7899213625d2c52709b12e8e23285229743023404485ff0c3a080c4444b9f8d4e17925cec53709b12e6e13f82a097331ce43018742972f023404481bd03f12e5635385e697270b743a54b9185761d1a5c7c74f17152e361ac82a09717197c3b346618b7219841f485c2971316e432d86150b852e1e2068446940f281c0354b858aba163a5c1c08f011a015402986bb14861a5c3894b8184f60a825bfc7550d4e0d744ef4b49811a022c16782c3169222625bbc31507452dc639c87488f8313c43e087310e5e22344568b7111320b3c5bb88b116fb1ce4301874896f706a42f34b79859e09f418a828896ef1cc444682cf0e5e22b45bb85ff0c2a22e45aa8a43811e02343d08a4296ef1cc444682cf0e952dd629384d696e718c42f94b718f8213c439788ad0e622234046808916c617fc30e8603111222c459d889116df0b0c5404b55891223023e0c7c111412d16046808b05760b0c1e5836d11211f063e088a9116a22f43a784f1011e0234044807100de14dc5aa8733111a2d1c44c8b4511821cdc5b187470bfe0aec16182d3112222241018b3b0bae22c436e86090e2622e25a2c8b5117a1f04454853716aa1ccc4468b450e9e01c4037806d00aa014c028876906260c6c44a837306120c2c10d800f0026043c232857d0a352db6189876896d70c6c3b44b6986e60f425b3c20116cb06f44484b638e961d0c16782c305a61cdc39c88991122222446088b116c30de45afc1bd16692d7632f876496b7027426c4b55917a22d4456865f0f8222a429b874f0ec91f0645e84f1116a1f042828507113a22144508b55115a16e45acc65f16af186c3ee4b558e66223416a874716a71d2c39b861f11821e9c45c4b5185b61d1a3e0cb45011e022c2d8855d116a22f43a78b510ae61414460889d0e6e17fc047808d0c3e22e457987168f7f1f043df4b51968a023c04585b109e215cc5a7cacf11812d1645e805500a21494450855b0b3e2d14282889c96932d244484b4d8c2a22e25a2c8b50e9e023c0468b450bfe187c45c8719169719643b24b45916a1d3c5a2876496930de41e94b45916a023c04686590cba22e45a28718968f0c943b44b4589e222d440288ad0c4e1ccc31a88b1111a222439c82d30e912d0e04e828a900b16e432f87dc8fff19743b247dd87ce170a358c06b0d621f743ff880496831c8404e818705a20a3259fc65f0b850d3e1ee846f07f50d361a7805d06992cf63a68768955f12f45574b3b85ca2ce60de820094ab0d2452a4b378d7e07042fa4b3585ca0ac2599c1650aa216ba57bc41515ed2cc623f80630aa21a5a597c47b07e92cb600984130be617e435f81c6965711ec1fd4b298d7e1c5a593c05300aa023c34b8718964b13a421784ee964704f40a483d0942315345084b21881e0f823cec37b0d861e7258fc6c1096a1c5a58ec3790f312c6e178816701e52c6628585b2962f102c2f94b158c4a2c4e16c874a962315c42d54b0f85b21d12518c6bf14612c3631685f4961709cc1e64b09881213aa583c1b303fd2c160da82b496071ce4580c60f0e852bfe3ac878495fb17fc3a14afb8ae22be620484ec95ef1af42f94af58bfe1d12579c69b0f012bc6307874495df13c43a54aed8e761d12575c6250e952ba60d4829e95cf20d432f882c95cb13c43a34ae38c3a1d12570c1a90be92b7e310874495bb0d7414f4adb897e1acc3874ad98e7e0d743c24ad786b61e1256ac67515a7151c3be4ad185aa1d1a567c7370e852b3639c874689131cdc3a34487890e1222565c2eb14ed2b26206844a958f0bac52e4ac585d609cc1e54ac38c3e1d2a400c2c915011f7e40087c580d61f143ef4ac186ae1e12525c831149620b2356c73d0d592afe0858310957b1a1c0314abb8c221d1255cc25106112ade39b87848d5b1ab43c04ab58e6e1d12559c3250745292e00e801b14952ac63458718955f1a1c38c4a898d162a22556c37914c92aae3508aa98b6e1792553c5b70bd12a961b682b2954706f42fa4aa187060c2a54fc585153b1b3c3ca4a9b881a17ca54cc1bd14a52a5e129807e952b14a42c74a9387fe1792548c5730f3112262448780951f15743c04a8d8a0a13a2545c56909d12a263468062950f103427645ed8d4e17b2542c27f053d2a0e2ae878495031cec3a34a7f829a0e5253ec785091a1e0a53dc58500fd) (ReplayFast.packedGroup 6 0x2af2347c68f00c21a42642c2cf0586251c1b6891c990716dc39e86a10bcd32060de82b0977318645dc49eb93d61e0c63fc35b123131f60e182b88723102c2fc438f872201e41c74c7b893e1c4a63cc38113b931de128821a98eb153c2a8806298e70efc1d682b08697017c030834a98e305341c94c6f8e722fc2636c37718d702ec1594c698e8216ec3964c67927a0c5c4a84c6588f21302631c5b70fb931862dd85e698bf09fc62ec359053d316e3a08a12952f00cc54b4c598d860e143cb4c578e821cb262ac2690d861c5a5dbc4c9176d314e13e827b122d314603f8a0b0b0e1e62627c14909dd31362db85b9133d312e0c385c48fab20243ea4c4987ba1192623c79f0f2a0dcc3de4c3b87060ae25aec74f16b930e63a68764985b19743a78c1d8a4a1d925f7c15507452f763ac89ea947f0f9c21047758e9a2d1a2aac05100aa30e446087370aaa28fc5ee87430ab617fc61c88c10e6e1654047808d0116022445087750b661414283889d110a183c3128bc91162222459d88988eeb228461c88c10e6e1dd445c85950b3e1ecc2748899017e30ea5eec59509e213a405f888509f2228251fcc3911821cdc2ca808f0116014402a8a3f17ba1d1c27885b30ab52f7651f88910b2a023c045805100aa0b242ad88850a0e16ca51fc8910b2a014402a8bef147e22842ad859f09ce103444e84f7150128fe4488bef187223043ba88b900a2015451f835d17b92fbe3ba88b900a201541628bdd8ab61ecc44c4a3f947e02c4448859509d213c45404a3f9872230445e859500de01b42928a3f11320e543dc859f09d21cdc44882c514ea22543a68769168e0c4c4468c1d054a22c4046808b011206a40d5888905de07e414b80f4947f1dd445c805100aa1ecc2ad45558aaa151c45488a109e630e44608775117202340458bdd1122122415d82c50586226444687af147d2f763ba88b90b2a30b42748bdd0ede023c04687770f821acc38a4bdd987223042aa85471152228439b877511721dbc5f78bdc98772f244424c2d914230e446087370eea22e405f8885185a1ebc5e48898985b15542a388a9114213cc6164c398eea22e42aa85951872151c3d08bbd14ae22a445088b10e722fb261ccc390eea22e42ca808f01161e9c2d9879509e2141435d889d160622c261cc05100aa156a5f0c011012a2e8a5e9c885169f02fc44848058eaa1e0a3bac555100a151c45488a10eea22c4522c73917c11dd6402877509e22914284889d0c3e1cc45b1888c948b20143b785950eea201444284f1148a1f0460f8b54900b22843ba84f10b2a014402a88bd0ab6167c2828507113a22145e988b10c3e30e44468733115a201445a8c1f169d30e630f82d50e9530ce0088413019213ba60fc6c50f292f4e30f877509e22efe39c8742972f19a43ee47758b2a1dd45df84e9017e22145cb88b10e7222845e6c4f90e852e5e5df859509d202fc44280c509ce1dd44078841081a104c44e80150a021d2c15d8bcd05ba2234444818f172d2efe3ba859511221cec5df88b109ce103444e874309ee22825dfc891177e1cec5e987750b2a139c60f88c10e8a1654047808b00a20154162855b11321eac2d94c1f983e2242610c2f10795307e35083ff0e760234044880f10821d0c3a282bb058e0b2416188a11112221444684f7017222742028015031e07e40d485ea977f1cec3ba808b01121d1415d82c9177d2f4e3ba85550b2a151c4548bd311413076036884117c7032404a830a97a713cc5f6874b0e6e1cec27488c11122307405f8c208eeb187c5f2889c8aab1654047808b00a201544528c1f0aaa15642d987ad18661ec43ba87731172230444c87570e6e30e43c1807100aa1a845e988b11876118a52bc7a114ad2f76047808d00de01c45f18bdd0e313116300873d15552f4e34d8bd2988706dc2fa4c418a021d0a61fc5010e952fae1ab835b17d530f635089de97cb023c04485ff0c122f942254c3986ae30e261dc41309cd30e6036805106b62254185810f012a13a261bc61f186b13dc3a14c338f4616ca618c7ad0b6530be2af8780983f014402a8c1f0ab2167c60ac4f10a0a22742838885148a30b460a874a985b29145aa4c2b86b61e0a614c6330e31309e2dc85c48fb31f640354c258c3e1d0a580cb011161308e1ab878a948b0b6c16482d511322244522888c9843221416d8898983f014402a8554983b1cec6098890977b023c04685ff1779306e34d871498331a9c3c04c1786c61e125b3c2dd16ce222260ac5ff0c1e187c4588a431171304e3d28b1c982300440858ba28fff1d3c3ff4c0f89e61d1a606c2c31399302e0bf85c498131d443b44c078ea62daa602c2c5150129d63a98a74980722d435a871483ab061c0ea4c018cd21d925ffc6db0c9d2ff634e85bb0bc92fee25384fb0b192fe613d828897ef13ec3a34bf589fe2d425f9c8b117e3180c3a24bc3830e28ea5b2c3e30889165602a80510b2a15cc2be85548b2b2f0c450859516ca22a25f7c5ff17db13cc3a14beb861622525b2c8c10e6e2d925f1c08f011a1c5c3b9871296cb023404484f30e861d1c2ff82bb0e5e22b430d86030c3a22744588889081a08045f18b6497d318543a14bb38eaa2eca5f3c6590b852f9620688b097c7023c04487430e8e17fc164844b0a1222125f0c4f313d92f7e0aa858e97b7))) (q (q (ReplayFast.packedGroup 6 0x22844128ce10e2612ec21d4ce19142209434881611a0110ee1e587130876066c67e80628877080c21d85dc996b1ea467a8974901732d42ee47d799c225ca3e7c1d90be90ca62808746864f1d3419486a900d61f5c40587cf1a0e0c9a685c733120a342616187469a0f199c332804e9a0b0aec681c2f11a03233c67fc4ff0e8d33f60b08a0899f70fbc1f04cf98bea17cc6608cb38816101c6594cf58dbe0f242ff89bb0c3e2a6c4ac4cf38e5e25ba678c07f02760c2a676c147061533ae25e85b099cb19dc33c806299bf083c1844cd599ba25623eac7d500d5329e15d874894170f341788a0a8a7b08a410d43c99916247439d83c912b23354645891d0e7614f46534c958aee1e6a29ec53d1916247439d83c912b20cbc1e78cdd19d625b229ecc8b123a1cec1e48959192a25d43d98cde8a7705442c943298a7a0ca43b443278ece1d9419483270a76013a120c24304820a7a64acc8b123a1cec1e48959192a335617882eb119e24142808ad0823304641454c959916247439d83c912b232546784cb399da01fa64acc8b123a1cec64a8669196625ba64acc9519ca25e436f87610f6a33cc6458cd519e933de27384e9082a02f403f4cf58e9a218465c8be299e7218445088250d361a844b885f30bea105420981bb036e01fc00a857502be0414061814e992b322c48e873b0792256464a8cf192ee1ec466f4ced99d20c2a675c1671882233a64acce512f21d8436f87b519d633b412d8cf10c563252678c6df1916247439d83c9196618ea677c12b0b5933b667287610dbe1ed4645891d0e7621845f183c5157a1d12675cc8b10c22284412869b0d421a7c4b889730c56339c5f1826703ca17f420a841300fe321c185821719d3041400a4ce7865e1cd25f1c3cb0b3a16a40b38be309d13396645891d0e760f244ac87ab19bd338e3a78ce18cba1d9a66fc96d19bb13ec3a14cdb8a5225aa66cc71108f21c5a66bc7331209335612d86e2993722844128c9a99a705941e84cd18e9a1d9a505ca0b07a10f26645891d07921cec667c2bb0e89333629487fe8fdf201c3f74ccb842a0c22664c2c30e91331e049811d015933160bc81a4998700fc0754cc182f60c2265fc7510a521d9265ec27b196a080a65cc3130ecd32de362879e8793322c48e83c90e66241453dc2c315d90f261e48971081a322c48e873b14f632da655c3cd07a60ccc0a0816a94f729ec4508861079225c43188c8b123a1cec20688251972099c6554cbb8d3617ca65cc40d0c620f341e98cb1065e0ccc198813d019205ac0078505034a139c0fd8571037601fa53dc3c912e21034645891d14f61cec65bc9f709d529ee53d8267079225c4318840d1916247439d8cab995621844508509007e02f4225807f0926139a53dc3c912e2322c48e8861114229ec4bc873f195632c6318840d0a1200fc100844b037613ac27380bd092601fa53dc3c912e2322c48e886111421cec6558631081a142401f8201037629ec3c684e68793322c48e874119660f2264ec6370a1200fc0b08c9d089932be450882506260cd41998331051225dc031817f0e9a0fcc3b38ca38cb2177264dc313066a0ccc198897700c61d3425d87670cb21c62505cc9f06150f261e488cf191624743a08a0a94f728b453d879e9557085c1844a098616327c1e543c992de28244128509007e03cc0ad83c9195e25dc6588c8b123a1d0443088a1155625e43cc8585138a31441618267120a0cbc1e643c98a1200fc0798c8b0bbe21841e483c5193618e4100820302ee073412683089937142401f8c9b191624743a0897519461ed44e282c30e622412651c0f302b603c4645891d0e822714161890513de028c65184e89413322c48e87411966282265ac17f051132ce3998ca6996325d41398639079a080c100832f066205dc0d24caf807e142443088a1104a0cd41e683cf04ce09b40b0807f00c61024256844507da2cac23e877c9557322c48e874d15552826645891d0e8228246554be3827a0f145f14a0992de16dc43088250a1200fc05c8a0912ea09cc31c8203040205fc0bb8015080a11241f185c695571a843a08783138a0a746414a0992de2824645891d0e822aac4bb8cad8e62329a555c9790a121d045554a09991624743a08861114228243cb87990b0a314412586c3079a25d4197890505862712504cc8b123a1d045048cab919e282e164874494131ea44ba8c8b123a1d042ef8861114202f428480b9138a0b0c482832f13de328c273879f081228245054ca38afa328c0b0810e995315f43cf4ca7920a3296161874499471ea44ba8c8b123a2184450858500fe099c55e89c495571a843a687810aba139c1ff8aaa994312fc0b28c88993f04ec08d816a993b0fcc0314c9b807e059c28580f29933046c1854c978cd21d9a64ac96f0cd21b8a645c2e5056206d40dc8aa5191613c443088a1104a02fc06380c5119e01fc00a84ff081e25b42b884e69927103c2734c9188ba0f82647c7b3097e1c5a646c8a1104a0f4c1e587af06260ccc19889770ece018c32c84bb0e25322e17282b1037a25c439c81b503722a9443088a1104a2efc2ff89bb0c06183c4b789590e66241456888cf016e00fc636801500fe100c1f784b5088d32263488718990f0c44184811f141d2af615d82c3120a0cbc1e54a0b8dae282c55c46918d12) (ReplayFast.packedGroup 6 0x124c38b4ab98e22125438c4a0993be1e2440287570aba25cc4b5845f0a8e146a3ebc97112ea0e441b9897906da247450489770fae2ae44b747d787220dcc4bc836d123a1f5c6444a0987220dcc504897894170e445788a0b0c5e2284430837106de2bdc03f4af18722282c1b9886111420dbc1b8807f06da24741ab8af10c561ccc3eb890504f632aa656c73f0d362ba42fa4cab92f2105439f8ae90bf12bc64ba896f15e225b41c8836d123a2184450836f06e201fc1b98979141625bc39f8c9b8c2a218445089c50e860b2427888cf0ae233da578c9750c2a0e44505836d123a0dcc4bc873f10c222841b7837100fe0d5c5788cd49717117c363864e95e31cfc2058631197620144b986c71535282e1c8836d123a0dcc4bc873f10c222841b7837100fe0d5c4b88a0b12de1f5c6448b8b15e225625c5c7af12ee1d343d9896d0e7e2e2a644c73f13761d12505c39112e20db448e837312f21cfc43088a106de0dc403f83570c06282c3d787b312ee25b43a68c8919a9322e4b5845f14e60c1c32b4c8992da2e2e25a8b8a98a300fc2254b8b93be1e1434d86a70aba157c4b9840912d6117c2514a0b92e20e441b9897906da247450589771573180c39f8cac94170e441b9897912ea2826350880b86ae10ee3a689de87931d343c1439187920e444ac843b04e6187c4ba443b872225641e48c8b123a1cec30d896f0fae10ec1788329119d10ee21d839112b232d44b883c90c3e25d445088611462202c1e9815f028204f40ad850d09d1202e1c889590792322c48e861b12de1cec30f87d712ea1ecc5fb896c87230e44504826704e60cbc4828c8b123a09ec19888a1104a0ccc0318313191210ec1e485ff157225bc1f98a0b05862e2c24f86d90cfa202a5c5c3f30bf2078c0ec8b8a9573282413989750c2a0f22504c39114120f242ff8a0b12f22ae44b78615193625d255ccc8907220cc445088250666018c1e485ff07e62ae420683f30bf2076c0f38b8b8bba11e42234ab995720e4419888a1104a0ccc0318c89079217fc25c8abd881a14142214ab994120f4c644839106662184450840d196205ac655813d09dd282e5048c890876218445086cf0da231421c8c8a110c20f242ff843b191228245058ab904e625d430a896f04da099c1c84ab984ce1b3c03f8ced0f31282e45088610876322450483d1157a2e2c6578ab914152af63688abc995f21844508a31164605045f1c40d09dd282e50488a114152e2e45088610876322450483cf079a099c55e83c90bfe09cc4ba861512de09b41c8c861114220941c84abd8d9e01fc0a087989413322421d83c90bfe22844128a0906260cd4199833112ee018c5c5896f07e62af45f186f70dd6177420685f903ba111a55eca09079210ec644831307860cd44bb8c8b123a0f1455e8b8b12de0cbc482827b0bfe1eac657897897c725d44bb83130f6a1b146718972971718544ba87a90d6625e44b9874d17152826645891d0e762f8c3d9896d1a0a22844308c89087628c413983cb02b62822650c50509cd2f8e64483c912ea18544b7843b0bfe2184450882519421eac55c8be304ce09b41c8cce106160c2465986d9043606dc1c84cb38c921b1c10b85dd00fe0fbc6744ab98792322421d85ff15720c2c1848cb30db212cc205839103ce32f6282844a9967322421d886111422094363821700fe32cc0a3814309dd2f8e645886117c532861e489750c2a25bc65e88a110c20f2421d8c8912ea18544b78cd71942099c4b687a50d9e1b144bb807f12e60c2c0848ccd12d533860c881d9196617e266bc96d191624741e489750c2a25bc3eb873b1a0532861e58ca1197b1cbc3da4ca18d9e1b446784c8d807e03d2644c3c90bfe22844128971191a3284199833100c626ec3018273097632244b74ca1991a322c48e89710e820f242ff88a1104a26ec301827312de0f341e887d705e2233c6508cf4991b322c48e897108760f242ff88a1104a26ec30186eb12de1f5c6468313065e0ccc198890500c609ec1f9880a991b0f244dd87b3191624744b887410c0625bc21d86f704e6323264ec4a119393236645891d0fae25b41e485ff114220946818c8c993b127c2774c8d8796282401f8c9d0336080a21dc3c90bfe2284412843b191a256465a89710c3e186c4ba896f04e61c4438b869106660f440b28af718c932d630783c8991b0f242ff8cb504e6323265accb506622284412833300c610ec1e485ff19b2323654d8c8c996b0f242ff88611142209465a827319f2323265ac43b079217fc645891d10c22284412873b19f20f3415d83d10bfe25c44dd8603191e1c444b78ce112d910ee1e4843b04e625d465a861f12b132d64128861079217fc65a843b078633f265ac43b04e632364dd83c888770f24645891d0e7610ec4ac861f0c3625d44b787b312da13ec68547d78586335a21dcc8b123a0f242ff88a1104a32d44bc843b065e0cd419983bf078a0cc44828977157a018c3a68c8d1a0225e44bb874d062617fc4ba861512de1f5c1f983130cfa17742fa81dd197934062ff88a1104a25c44dd8603097625bc348871299ff13fc568443b88760f2441288610bfe33f64508cf98bea06ec67c4cf599fe25b221dcc8b123a1cec1e489bb0f6625b46828c8b123a0f244b8860312de1ccc48282c3079625b44dd873b0bfe)) (q (ReplayFast.packedGroup 6 0x2d6a6a9c2d315c5354669887449a9f22bc4378a069a9b18944af4d4b85a61d126a4c0bf09d1351e0bf8b789a8b0b9c6a1c0bf056535060d58b9495af2b5c4a54d3f84ba0b2c1d04d3d8c4a2b3a69dc491098134e61b38365140d164604380830b212296452800d0012002c3f24d378eb21d7c4c34d358c3a2fb2699cd3305b20b3c4704d3391ce0b4c4804d319a620b1c16988fc9a63238416188e29a5f0b4c3a34871862a21c267ac7590eae24d263fcc7f19e934b62c28587001934ae249849d089534a61ac83170741349e10b8c869a4b349447182dd118d349616482c71185348e493865f1245348647784fb11d1347e3a187370e7624b268ec147021d346e4ce861d11f534660a0816a9a2f094412a817c9a2b07042fe4d13842e33943284d1199ca193a687c07d0932195c43282189a1b18b42f94d0b8ea61d3c49e4d07893a12641f04d05806a00c42754d038ea21d3c4c04b958b761cf45ca4d0186b60d8c48c4c7f8f0a305c63f4cf799ee33f64d5865f133933e60a3810c99ef26ac674899c967f313459f4cf5925e2b6448b4cf19092201c674c5b90b85331e66389a70cbe266260bc73f182d338637886fb0c9d335e3a9874d1285335666a84fb0a02234a66ac95d09fe2332022c0890089331e32e8669132d33164c484ff11a932d64c4852912f932ce06282b297af1d443a9893494f3088c32848818fca14a442a487d80be043243cc035006617f243ac64f10ca1a620cfc179033d21c613e82cb17ad21b623083e090cb193c1148656833f08940cf48618c121d2a2f6c73d0bd9005641c801490bb20944304859903e2162428c81b10a120ee41d886490ab20ac42e484d907e2152424c8371099211641088489083205c422482790222102404c8331011201e41788069007205440147ed903a1fb23f2c8270fc921a61b68a7880ff203c03f47db901e1f6a017c01f005d20360118cb2808b007c0224041803e0102021c01f008500ee040803a8073020401c403d810200f201dc027007500e60138038807b009c01e407f901a01fa006c00d00fd002e005807e8013002403f401590f20052430c8610029216642c801490a3214400a486590fa005242ec869002921564408014909b21d400a484990ba0052422c84d002921064228014901321c400a480790da0052401c84900291fb642a80148fcb219400a47db9082005203ac075002901ce0398014806b00d400a403380660052017c02f002901de03b8014806300c400a47cb8fda1f2a035c80300d51f4e40187d28f93201c3e447d190121f92035c7db00d5013e3e8804e8fa71f4c0274a398b7228e2631c60518c52cb60068b2c979f0b545e74c33801a30ca593c08d164d17b62dd85ec990718046414c79806a31e2636c2e718d92f0e3038bc2977b1e845de479d8f521e72599c7b116652d2615d8b48946f00d451b425f810a097a0abc08302ad062e00d818a836300ac0d841af805606ba200c02d08010fae00e83ea8077005c01d4039802e00e2255c087095512a604384a8807b005c01e4cb3844a3312632c08f18c92eee3d08bba965f00945974b2b804a2caa263c08f098d105e01a841687f300941fc4045805e0112260c08f0981131604784c48987023c26140ab804202aa054c021015102b601080ac84ef023413b4275811a09d20b4c08b02d105be045816e808300bc0204043805e010a0b5c08b02d5277601a89dc819300c406441cb8066072a0e3c033038d0fd601283f4815f00840574279811a09e20d3c023034d05b6045816c839b00cc0e641c9806607221fdc02507f50fde01283f687fb00941fe41a5804606920d0c0230341068e01181a2833f008c0cf4c9f8116327a656c021198d31262378c48869f00941a74ca5831e066410d4c9b82aa0b341d14c89825a156c642c06106a928c601f80f29417117c28d4a0988be19523ebc4ad08890ec61ab878287230e4443088a106de0dc403f8a0b07621f5c1398a310c5e1c5c24885f28faf25d41d8839106da24741b989790e7e2184450836f06e201fc1ab87d712da3214398890504f60b0c504873f06ae3222645c4150bf932161c8837312f20d5c4bb874d13be0e441b9897907620db448e873f06ae3214482827b0586322657a8cac990b0ec41c8837312f20db448e873f10c222841b7837100fe1ccc64d896e8faf25d41d8839106da24741b989790e7e2184450836f06e201fc3eb897719120d5c45088250f0620143ab897312d61b1c6424c898e7e2284412869b0d3e25cc642896b0eae3222642c45f0c9e195c4fa83070a9a14823ebc39106e625e41ab874d13be0e441b989790e9a0db448e873f10c222841b7837100fe1a6c34f8c8a87631f5c4b88a0b07220db448e837312f21cfc43088a106de0dc403f8ca512da12dc6428cb307621d1c27885710b6532ce642886111420e441b7837100fe09cc1b6891d06e625e439f8cb30e8a228441285ff0c062ae4348896e990b0e441b6891d190a0b2448288cf065e059c5634cb3866632ae0b283d4994b25c41c8836d123a0dcc4bc873f195625dc397873112de24143018ca49963117c3274cab87220db448e837312f21cfc1ab874d19561e0a657c16107a932ae4b8839106da24741b989790e7e2184450836f06e201fc34d86a7191725cc644c3570f0a157c6454af18942) (ReplayFast.packedGroup 6 0x146c44049b380fe1b2c02d80590d9e001c00288370006202424d84a11036203c02b8373103a26cc13f875d18d238be00380050006148c3f284c910b938b60fc88149c57092c13b4e298f461e52713c50909d138960dd8e2384ce0962710c6d100fd387e0dc8375056d09061b4824113bd387610a865098571d646154e1b89ee208270cc61d184d385e27285b29c2b1acc6b24e139066359420686ed088d38461bc8a70984f061c6134e0f82ce0f4a701c01f0046380a706c82b1c1712fc2264e09829a051c1864e078aee289a702c1510745380e139820294cf14943b4425d84ba005216bc73f14cd097612e82d69c03016400f802303fe080c12382789bff06ac3a085e693d31d344f446e38d421b8a6fec7971bf7161c2c2837b00fd37e6010801f1ae537de192828a9beb20bc1ec88089be719d43274df18936148a6f7c3e907ca27fa6f6c1430a3d37ae0758de9828205b26f3c189184d379633f867d00c51fce02f805d0d2d1f16185822706211ca619282cb0c03061c2e287290511122e1c183088837274449b44019152002c00488548307147c291812d08e2018a000c18300010f662db86010e7a1a842f2874d0d421cf43c0848b083600b43c18de5027218042db86690dce1f143f985c309160f64200441b8d4218042db86690dc2106c2e14de5847e320a6f1c31b051537862c28ddf8d9e1e7a6eec7ab1521376e0a180c89bb318dc01f84489baf002c00680309bab059c07a46ad8bfe2ad22b1c5630d59374e28089589ba31acc2fa4dcf932a30644cb4b11896e2c426e6c0870102109c44d4dcb897a16d269cc27107a1144626485108dd309c438a453f82ce0f3a08cc7fd1882150408c853f09e22b443a388c31a661ba4698453f91d62bfc2ae831b04fa301c29f8dcb1a6114fe14584d30e8d04661ad88e706c6238c29f8d390aba0d8c47188f70232372e16a8d491185366e30a88f0823304642ae836311c63524461881389f22b4208cc8471026221c08c4d3989e21d1c16a88c30dd3142c336453f91ee23ac4238887102614fa336c0451b8119ae33486e88a87027406a411986361d642c48c070ece19b433581190a86158c69c4d8d82ce36342d745419882366c4ba8c0705a609f418d828b09a634ba29fc7590f021a8c3ac8c070cda150429f8d3896b70b9c5ad4dc985a6371e3128ab48fbf10b41ed83f68acf1f7c2b34bb1830e2ec26dec78117661a844cf4c418eb209f46de88f911ee31044738d3306b60c543c1869b0d3e23d44e288f10cf61944622c20505f931066de87fd188a23dc474861f008a35446e08c41118531166de88f90ffa23dc6e3855d0a0a1cbc47884e707fe103462288f29b8f23dc3ac87fd0e5e23c430a8d510f02141440a88890d361a84479840d0bfa07140e184e71b8b15d42b88d6a8dcf021c04286e69b87022c04785550b6136fe0eb8187115516566df808b011e16542da4dc182ce141c5ea4dbd9b3636f26dfc08b011e16ca6dec9ad05a61d1430e872f133136ee2a385690b5d14ae29584d69b730c545e84db78a0a27926daca750a6e2412336c31d0cda1d9a6d9c69b087536c64848bed12090b5e16b8155074936561bb8d949b5f242460789049b5b14246a44dab87ba11bc1fb4da99a661d123e4c7c9009d369e26484d685a309f41688b429b4b0d6c57f4da38c9e1dcc28d4d3f862a34fa6d0c49708c91f863f0851a9b3f02c415047e1828e14820abc15700d61f826cec1c50bf9366e1698ade9b33352446b4d35837e0ac208cc27d02310c663148a9a82330c6408c4cf3810e020c2c947fd8ffa33cc17d8cd7122a34d44824d9586ea364a69acd3511c234cc69882dd1b2a231448487850aba02fc2748509120618945f64d9788da13026cac3571a8a23125f7c31717dd364e4468009001a002c4204d35981e242266dc53719b52cb62968c068ffb34d44bc8d35165a25b22a1c5430fa61ff2596cd35165a23aa6c8c00b1005035e44180b101ad2cb641288a105a61d1c55a84ff09f617fc3088621119e25644b88b2d12e9363e13887189b1b14946034d73817e03c269accf31ae634d44c94d7399e634d447782d311de22a44158ab50e8e17fc30886250c4213e44c5895d131e234c596cd7715ee360454d80bd01722cb435f800b006134d629b8c068ac315846b94cf399e634d26c5c9110d4224326c4c90f0d3e24426c3c3e7084535963168a9a99e733cc6b24d7b8d4e26326adc98f0d3e2632679ccf31af6356a6c2c17b0431356e6ad88f894cf0a843c280b114cd35ee6798d7b0eb236126bdcd7b1b09326e18a8c9a9b0b356c47d4d8392ae0d644964d7f862a0a2a6bdcc0f1ab634c43978d7b1afe1e126c0c0bf1aed35fe47882d5118613cc2ae80bf09d214244748d7d8c361d0a6bdc2d511860aec1ab8d429af335d40e184ef0af635aa6bbc509081a13aa6bac1c3082a35aa0ebc081010a075a6b9c4870b1916f6350894e8997132c2de872c9ae308343284d6f813e0a2a679ccf312ed35b60a083d09ad70034004803299e723ac1698cf29ad312646244d35920a238448489131a6a359e397890a9acb26444778d530e5e26226b1c6b30be5358634f8bdc9abf262c350898e9abb0f6c2774d5b85a6303a679c7450c3a33ca6acc6a117b9355e1ff8c449aab149c26484f496b702fc07744f589ea)))) (q (q (ReplayFast.packedGroup 6 0x38162968c089bfb132429684d89b3f09ec15e8ae886430e14184421f86420a2410f83a09adf1ad43de47e58c5e17d202bc82500b6207c02b882b10361cec3f24d09842a0c42410c4e508891f9615e8c0e8e4b2734404405780b2015c142805b0e4a0d543f2883f0ae620844088d9f1a12206c39d8d6e9beb1b3c7104d0980b6207c40d8059000e0014001835706b21fb41848d090f3d367e2838021003e057405e80ec9adf206c13d805b103e0af40018005000e1c9441d88211022367c19285070042007c6b747e580b6207c0018005000e1c9441d832510422044283881b04f60af4010801f0e7e0d7415080b11add1c96392883f0006001c0028df50ad21f943ab855d00b6207c56c881a9beb016c40f881b0e4a20fc1ae873f04f60af46cf8df49bf713dc3a34df5904220446f1c50709d1203e13d82bd1b3d1f4e12b83948e4b208440885070ae61e8c3ca87990e4a095c6f1880f01be02f43e985b2901f141c4078021003e03b4276815d13b9378e40d873b10422044283827b00b6207c15e8021003e367c078472580b6207c40d8057000e0014001835706b21e643cb87ed0aee15e42b687249437085450d4d6f9c0a03b2191c3231add34763d3879496ef0af41ac8b769a13094403f86cb0435328e34f88049883206c02d8c05103d2fde012801f0c72382a572c78514fa159a410c05b103e206c39d8bc910491fae3a88b468fa7125403f47259a3a01fc194c2510621016e392805b107e008400380050006008c1948817065e0a6439982bb05d620bc401836b8c3a2ad2194c81b00b620fc39f8025003e001c002800300460b0c19488030fa620bc1b585ff0c42189430885dd1072211441983190dda2b94226436b9036016c1b5883e8fa718741b5c2c3156904de39f836b054204dc3c2432990360b0c02d883f0e7e1f4c3f5882106522fdc415432980b620fc3e9881b05861cfc57287eb10420b0c39f8007000a000c6208329104d2e1e184824d04351fae39f8007000a000c3f58015170e328c31886371be9328e012801f000e00140018023089a1124252840d10120f643508609105e328c3704c4185e234223f5c2c3000e001400186391c060bc43f588269617009400f84bf0a0a11323f5c025003e1d1c67f84f11c191f4e40d82c304f61c9402d883f0e7e001c002800310760cd458588270fa620e43d788251882378c2a387ea9bc713e43be872f105e1d24012801f000e001400185ff0c36180c70988449883209404e84f9000e001400187e509921cbc41785c189b60a342e087488fd733fc41547d380060014003883b05861cfc620432d865a1f4c3f54b0b90360b0c02d883f0e7e001c002800305e22c2c00a8c41938a1cbc4174b0b8e4a0cd400f8005004609cc7018ad103f218bc1b781cc95a31ebc58547259036016c41f873f0042007c00380050006207413f83630e4a20ec398884115a20b0c4088dd51bc620ac0b38c41102a0bc46cf80ea9883000c002800710761cbc4178ad1102220fc3988841058637546f1882b02ce1ec439f81cf0c3a31043a480250042007c0038005000613c427b8dfb01d93106003800500062104620883e9bf7211425f8e170889378e39f8c0e9bab000c003800510b92b460038005000620ec41f80050006001c3988841104a13e439f8ad08e4b2074392881b00b6375440b883f1bc60aec16488110a0e34226f1c73f0e8e1cfc3a284f10042007c3998825105e13e430e8811102a059c17880f49bab20fc13f831b058637541458c07000e001400184d310b9375639f87469a13008400f8dd48e4b20740038005000620ac39288410006001c002882b180e14dc42e4b8789e23422392c05b107e20743ac881b0e7e008401188250a6e2db414c82bb181d016e3928dfb00b522061618c0e80b7000c00280071bfa1c9402d881b0f2e1eac3d480150afa1cec4158003000a001c41d87e511021d4471a8b871bc621025c3c02100460a6439982bb170d38d60018005000e2db441d4dfd80b61c943d28dfc8e4b016c40d80050006001c39288410f2a1eac415873b1bc70b0c607885c970f271441747258042008c3cf8795075a0ecc14c405b90361c941be805b0f56378a02dc73b10560df403d8007000a016c00185870f321ea400a84c5170e2fb4412432b8fa61fac1954b87804a007c0038005000617fc304861f10662e1c4224e2f85861cec3a44de38af21e625d8c619176126ce04e8de28e4b206c39286c30da226cc0038003000a202400a8733181a21024d9c81b0e4a1b0c368824b04aa26ca716c4f9104d26ce41780070006001440487411366005262bc741058e2b7a4d9c01f0046271415d82c71c591c9640d8059000a01fc36084a109361b3c365821b0e4a26cc00380050006202441b8e2f18ad38c619a830898af001c002800318ae1cbc41d4c578b761d3c62b4e2f800e0014001827f1c6a0dcc3f649b3906e001c0028003002a26cc3d587a5107638c43ff49b380ae000c4d94c6986e61e624d9c7991c5e0dcc086472580fe1b2c41b8007000a000c3608015105e196c367880900b2206c10d849b094226cc3928c690f3138d60038005000638d2634c007000a000c3d2883b0e9e31a471ac27f04f61fb440b8e33865e0c22392c007000a000c39287990f561e9441d87651c63001c00280030a4a) (q (ReplayFast.packedGroup 6 0x148272cc5370ffd300e047808d0cb2197c6014b69811a022c5b44dc38ae6370a72bc60f0e9139561e9837306a5394e0468089037a0ba41004e5181160224037806d00e203cc17789e71b25393e33e83f10c9e127c1f04e4d86da393408e89ee9c9b1ccc02e836d05be0a641588309061605ec08d81a103b20f2a725c2730e2139261a488249c8f0ad45fb82b29c8b1cf44024e43842e1952720c3370672018a68fc6151a3d28563238233142a27fa3eec65b0fb937e62bf81070a3d2af623f812d00c517ee25f862d112210342828abd1c82390c6fc83fb069e11f42fd8e451ad615d42d6813d09d9391635e8571094517ee35f85fb048e1c4a721ce41112218b42068505097e2af46fc8b2a9c832244316840d0a0a12fc6fc844b06322bdc2fc86bf1ad615d427680bd018601040db802e9bf3004c2f984e70bf21afc6894de58c5e375e0dd85f49bab1e9454f8d791ad6161c6e2c37d0f3135e63d28d758da235ce1bd87969ad722440058009001a2142693c7af177b09cc38c458b8ed2162c1d14b4d897e1ecc2da4827910a002c0068009104d0a7e13d82bd053d060e5de8b4c8007000c0c14d1380063712688c0031bad34160018de499cb000c6ba4c87800635aa63ac0031af12cc60018d129513000c6934075800601d252ac0031a2101ce00180728063000c0184077800601da019c003006528460018d04806b000c01a4879800621e2348c0030d21283e0018c7493ff000c64349f5800633924e5c003166120fe0018a889067000c52a482f80062842031c00300c520ae0018a0e904b000c4fa481788de118a40ac11f0219204631086151006067440343e5844a086211dc12307a10606093816a80ff0aec55a405785761d2a000c3e907ca0002012c185030227fa011c2e506da3202010c379003f0b9415b4007818e0aca002c3791bb9000e02b8007000a000c0118025102e007c171882709f2217200fc02309e2015c010801f104a13e403f40258046009415d84f100ae008400f82d500ff35cc4084025804613c402b80250042007c00380050006375427b84f909e62114408882b017e03b403f8833081a13b42cd844480ff01fc4178007000a000c0118dd509f2204402b84f11bf20ba4401861d1395008e03f882f00ae001c0028003004608ec40a881105d220fa71fc6c91c39205602b823b004601fc4178007000a000c40a881705c220fa71ec6c50f2d38ee3d087969c6f1bb42d84a498c5e2a8a40ac07f105e08ec0118057000e0014001881510b20b9441fc803107318743a54815902a0e6411d82850196073c17c4815902a001c002800300ae38dc41981bd004601fc417874b0e8e17fc30a861b0e6e20e4422840d149220fa71cc41709dd38de03f8b99105d38d605f8d4909de142420b4e2186260c2a70dc0c70571385e1ec801498830f3c1e587090f6908ee011807f105e001c002800304762eb400a423b800a000c0038e1b108a385c11d80231c42310402b4e179c2e009400f84b50812111a716c4b70e1d034e0aa80d29c43122441f4e1b80fe20bc01184849c2f008c709c5ff0e951c961c18796890b186c3a542a98f421e6211dc02300fe20bc02b874b173218744198c811029016629b877480470aec03f882f00ae016400f8023173220cc242823b102a06f40fc81ff049217fc317827905521d0a11dc48500fe20bc02b8007000a000c30e82d90e86216439b823a890b015c03f882f173220cc15d8007000a000c64082b310060b7424242a980ae1ce439b8833107e0de4640407f80ae001c00280030e662104154807f05760b541598485817e204203fc007000a000c2428015104a015c03f84f709f221144088d810e4901fe03f87469c23146c6fac4a10c9d04d636585810f3d04ce09981350f0901fe15480570e721cdc419883f00fe0ae40638df50bfa13943cf407f8e7220cc1548737107e378402b81c500fe161c700c0c70f3e20de2f884ee8553015c15487390e6e20cc41f8389071601fc6fa84150b0a207e2fe881d855e13ba154c007000a000c24280150e66210441b881d103e0b3c1548adf10050aa602c8e1100ae007c0118e01055207f2708c24904f120760118025106e177432c8007000a000c397883b0e66210402b837906da207466b8acd86361d9a41bc007000a000c24288250e66210402b85ff106e21641bc836d107e207408c86371c361d0a41bc5ff000e00140018733143e2102255c79f0de21e62242c4ab000e0014001873310820b3c1698859090a2052255c4ab000e00140018837159a2022706c2e71c1702fc5524e03817e141c54544ab904a001c0028003095520de003800500061cbc41d87331082009401186270bba196433988370e9e380c4f3881e9c07015c7018737107e1ea47084e03800a000c00387331082121440182d3104a015c70186bf0d7a01fc6368e2d0e8d380e0018005000e20943a384f706322112620c389071601fa5fbc25303912c2e0d482b890371d4c3b344ab89ee13cc422882b0c662c2a11fc7a9047d121602b82e50c6a380a11fc3790f2d08ee1bc883e82e708fc11d417182e605c4144423b84760e8202dc4850955015e02b84f11881015e40d873b00ae016c40f82c51035015e02b8817000e001400187330e8e1d14412882f09e613dc30a861d1056211441c8bf71029) (ReplayFast.packedGroup 6 0x14dc603876b112a0c4c5a2405580a222b404680890c562cea029c73b058e1d12028cbc50306015c27e888513921cec44880bf00a2015446087290116022407987c10eda01bc02982b3056a1e3c1c18d850ca12c360bc81a08e53014427e888500fe1ca436f87bd161a0b9c448873b13912c36028807f0e521b7c3de84fd110a2c344e4873b1c1622424e4c18300fe27244544b0d80e201bc0368b0d1b261ca445e8669112a2b363a98acc961b014403f87290dbe1ef40c18bc50e8613f4442805511821cec44888b5817e2ab2394c8b900aa230402887a91132060c3948b648fb7085c32847298e52015446080510f5222640c1873911622f143178b4e8e53015446080510f5222640c184fd110a1ca439d8739112222c47298bc5169d1ca602a88c100a21ea444c8b650307014427e888500aa23042df85ff0c06185430e88b1117222247298b830f521ad444888990e761f6a028c055118201442ff861503062c9a028c4fd110a0154460808d011622d445e8b6900a21ca45b382ed16191ca65e288990e522d3e58988888e5313f444282ef178a1ca4162889109fa22145cc88b1169306f4576c0bf05691ca65e2874a80a322f45b48055118201bc03680711b262d2402888990e52222427e88850e962d94278871b0e762d3c728405180aa2304038806f00da364c5a484fd110a01441738aec80a30234045805300a239541ea48b580aa2304038806f00da1cc46c98b4900fe22a445a88b9114213cc5d64bbf836a0ac2576caed11212eee00780ac97370d645cd4a4396c6364a45ac0551182023c046806f00da01c45dd88b5177e22c452186bb0c5e1c5444486590e62309c6c94bbf80fe22a45e08bbe964f2c9c45c4b6980aa23043348c0311712d9e1978b68964f015446085bf011e023438b86b5164d2c361ea88950626206a27ec4fd116201fc45484ff173113f603f88a909fa227458686310c5a222445c82dd15912c3627e889d00aa230403f88a916ce2a6c35d8b0c97e7004c1fd4beb84f60a8a5d0c7a5071913f630d8beb0b7e10645d08bf30c86015446084fd16c2224227ec07f115213f44004bf38c362d9c61f4ba18c3601544608ba10f522fae44c8be585b630fa5d0c05511821aec03f88a909fa023c04687170c5e222416e808d011e015446086bb0e2a196430d8ba116ae22825d0c71d0e912e461bc8b34961b22e4564c4ff1759155635d8b0c80ab01c4037806d00aa364c39b807f115233fc442855513932fb4450455580aa155444c85bf00a617fc30e888905e22b245d04055914201fc45484f30e6e1cc445e853700aa01442ad85551132023404589c9065e2e4403f88a90e6e1d34037806d00e20d5c21d87850d3615742af88a50a3e0c1c61c8b5d0cb2194445a49c980fe1cc445e88a909e61cdc5f2889113921d0a5f2c07f11521d3429b855511321dfc046808b00de01b414d839717ca0aec5b683ca97cb01fc4548bd389e612225c8cb9107952f1e2798ace978b01fc4548bc189e622822aac55513922f02564cac9034927262ff861d0c06186c44488b1139222725e0c73716c9179e2db85e696cb1d143a184f117812c0616c8ae295930234044820302ee0802446c203040205dc0d245558aaa1a6c44688b911221cfc3edc2c50fb520161ef84168fb71d14301861b1162359444e4555911a22e444882c50e7e0d74037806d00e2277c21d8789100a30ac3ab88bd0aba22d444a88a50aaa19d428d851f08c2042c3ed82170ca21acc5f9488d91221cfc4fc407f80fe228226ec32504f60a2a03fc07f111a023c045806f00da01c42648555114a141c737407f89ba2b2444c8e751182223403f850b113a165639b808d011201bc03680710e861d1c2ff860f0c36189415d88b1115a222459d8203112206741618d9280ff137456488991cea23044468bd3117a022c044806f00da01c42ca87b31172155473888a50a5a136404c80f505e201fc310888889bb2b2444c8bd3117a39d4460888d011e022c037806d00e213c42ca87b31172155427b85ad1ce222744528be50a5a132403f808f0116022407a80f3013213945b284dc959322345e2850b113a13c473a88c10e6e2b245804bc59cea230439b8bd3117a0e643a6888d011e022c044805300a215542d6855d178a2b643c28891017e0b8c0768355195a2faa5e2c55d0116022407a80f3178a2f1a73bc08b0112014407a80f3012202b2564ce7511821cdc446808f0112141c5e08dfb0e8a22742ff8ac89ceb39d444642a5858a0a9273ac507011e022c2aa85730b59370e34d89de96ab05ec1884b538d4a0da421d488d910a13e444688ad16a60b6c44c8b5511821cdc3a18b990bfe2d9c4584b558f56370a5a9c4f916aa13e42aa808f011616b4282848511392236442888d09f21554047808b16a614145aa85ac96a72274442888d1cea13e45a984f90e8d2d562b98b549ceb13e46e18b54982b1d4c18b8766911b221416a873311192f4e60a87a30f5a2f4a739c4610a35305660a8594984b1cdc61249c78c56271a738c08f011639be2b485ac97a723045e9872f115939b630f8c3e97a71cdc45c861513ee1ec444c8615156a2f061628bc105b62f4a735c2d50e8939a615c81e90565399e085830e9ccb14b43b24e638cb2318a730c6690b85397e30b87dc9cbb14dc61c4e5b8216))) (q (q (ReplayFast.packedGroup 6 0x3ab454042a18f2a1e9c3d482a11d5a36bc1c588fd136e2a026d7c7950f520a846d78d929d5b242427884ff09f613a446284e7120602f42048d9285430d5c1c4838511fa23fc39d89b704fe0a843a380b11b6b13c42744daf92263aa46da87950f5223f44db87a71b5d36d63ca87a912021e9c48483831b6a23fa755c5ff0be62a8c20588e10c4a240a754c73b0e7223f44868ea7882a207a752c9b70e893a5e360879499d317fc3018e851219308e1ff880496e318e438c4ad5807e1112569c2650e29165e1be837b1b250ef602883bd15aa2b4c486873716e215742cb877d0cea20fc48781650d4e308c1e7459780a2283c2cb8ca784e20f5256ac7550eae243c56a890696e30ef45b88051107e1ddc0b285b10e0a0f525b8c051077a1df4507827107aa33a41e685a10b4a3a844ee84e6877b0144397890b15a6243430187370ef220cc25e8ca702ce0eac1e083bd118a1c5434d8b711d2e23f25b8c90509f21cbc485860305922dc2653c051106612f43bc877b0e5e242c569890d0c0616c42da84f1194e1c542508ea505762dc2752c3d319d2095c6c94ca780a220cc25e877b0b6209ac7514ad380a21cbc485873715a61afc35e8d9302be329c13882730dde1be450788e10efa16c42da861d07763a442788d310e91329e56986bf0d7a364c0af8ce9194e240c31684bf0e321de43bb83d1029a16c2674c05102be0f541e9877b106605346754ca78e5e242c30d890509ee1cdc6534ad38e5e242c4828ad30c5a240c67486590cea243c2dc8b5699d32414569862d120613dc397890b07ce33a475087150efa09ac1e085b11d4715c42ba8d929d4301443bb86e9141d33a602886fd097a20cc3be85250a8e369c4834ad39d3e19642f9872f1216241457b8d650826240c1f3861b15a633a44874e9f80a21c443878271097a283c419877c95a7014433a864f0e1e11b4231883315a53a7606180729d37052404b4d97891e365a153c36304fe0a9a74cc0b500e53a5e68782b09d2b1ff447f4e9387b22442748c14b029a0aca747c22304e9166e028859b02ca27d438a4e8d83722cd2745c1b703fd3a260618107012d3a1e0e285f49d0b05342fa85f31d07127402b4e818a6e2d7273fcaa311f92856028846108b2040c0858063142a01d273ec52d187139ee2ae8bb29cf31d343c04e778ffe243a73ac8ff04fe23f2738c47108c939be49c818711c9397e291851b0242043272ac05d0ab5394e49f86691271394604a810c9c9f01443cc8b970f29391602880091a21336e66d896d0a5a25ea70fc0b9015a03d26fdc3f90901379e6f285230a36048423b855a9bcb123c23684c49bb70d3c291851b024211ec2ad4d85817a13a2166c1b90561034e04e82cd01a5048e0b6816f024600fc0784d7d80a208544ff4d4f82520d52687c1a90bcd321e1c48c02984f0df41c38955062a250260cc585182f1b2c3ca4c038d9a1e5a5efc2570dad2f162c28bc18812139a5d6c05100160034004883a973f1124225847507f52e5e0a489dc9707149c27a4b67807e080a5b1c03f04012cfe12a8054962f031c274405580a2015256ec0510b0e34b400580091ad600cc01882b8952f331c3b24541839e150208cc77f023127ae14289ea946f1cf44d948998e6e37ea36ac645167d1b4e3318de68c2f1cf444c45578da601f436a45538aa6017c2ab45418efe1502012c617172d006e00d80248003006c0004119850a04624f5c77f0ff926ce3aa8c18918313fc5ef48bd889e393a45cc4f71af922c613e89b282af020c0ab48319062353a456c75913d522a639b878091431cfc56e48818e76220244ec4a11a1d22662dd8b9e912316e472f48898d4e3912442c6bf1bc9158e3ab856290f31d6460b48058d8a17f2394c2e51c3d16561268d8489fb125c40243e582f20f92047c0951bb50236028800b0012003440440898cd2305203fc05100160024006885880e32c5c036406f80a21b3c51b80570bf101b60288009001a002c43c405780a22a5a02ac00b190d0146038806d00de014445687291b26015439788bd11420b3c04440559142226402b888900fe22a42798595113a01c4037806d0e52364c02a82bb05aa22142848e7680ab1d1c540873911220154458405780e201bc03687291b26226403f88a9011e02345b384fd117a015c32c88a109e62d8c69786210e6e22e446087a90e3113f65b3889900e201bc03687291b260b4c03f88a909fa22e431088a116d313cc3a544fd811e023427e87af0e312d9e038806f00da1ca46c982d30b2a227402888ad0c6618a445c88b10e722b7a5b2c2df06f20ac25a7c36315092d1615e8bf8964f15745fd4a43864a38123e0c55f0a5216322cac051115a01fc454808f011a1f0439788bd00ae13ec32c8a430c3e183c45c88b10e321c4c35d88c10b2a1ee2521c051115a01fc45484fb00e201bc0368733148527261c182b0912b02fc17182b489fb014445686590d0a13f23e0c5ff00a222b403f88a900de01b403884fb0e961ca46c982d30e86222439c862b11611ca60288733115913f602b88bc83070044086408b8a12113202bc051115a22843998057011301fc4548051115a13cc038806f00da1ccc6c9853716c61d1c54085ff0e3e1ce444884f5116222147298d811112189444e405780e201bc0368d93059e226403f88a91142) (ReplayFast.packedGroup 6 0x20943284eef89ce13bc28480c89c6f1bac71b4d9180a200346c84b9780a20ad42fc8b970be93bb639989b4950313c44f6894f0dbe1d8477789a51de23bb43de8a809de313c4282850712c2235c30f82db0e953bbe27889ed0e6e30943a3896105b6142446b4a8189e227b44a78c05124a2a043cc838b07120232776ca8109e227b44a78c05124a1b7c3b085870afa15cc046897f13161ef42948c871dd92a0627889ed0dbe1d84540850712e2262c3de853718323bb63ff899e9503161427889ed129e1b7c3b088d705b61d2c30f89610a0a1ef454087989dd7126c774c523149e146c773c1211ca127b639c89ec95030d5c2788a810e96273430f88d7124a253c4b083830a0a24ec5f7898a9dcb24944908a4512513b8e04880c89dc30e1418482510f3d33b60a68cec9dbf17fc31286210c22259c4d689a30d762a6a76ec255038d3b6e008800f07f601840d24ed99dae26c43a889869daf1d343ab89849dab26b43a689ae9da71954327825104313b46028800b001200343f64ecf849e0862766c49707be118a765c01308ba086a764c05108b2018c2a480fd0a3d291e3188a469d8f031415c4ec58322345a761c6d10f3d3b062d785b10a0a130a5e3c603178d39460a18e509d7f19744874eb7829a3ada755c6270be928fe27b861b147d3566081830e81cf039c6ac8ea3918a13e44824e7f8c0624326acc2a1122a1cdc0738d590e8a13c475f8e7f120613ec30f860f0c4a2424488890d11c222147514e7f9d7e0a8448a873701ce35643a285ff09e239fc48689c30c22180c470890b007e24142798909097e11342ea8ea304ae09243894ea39b263a8c7554e7f80a22a6c4f28d7704ae053473f4ebf8542245439b80e71ab21d142788ebf12062f0407382a1122a1cdc6ac87451d7e240c2ff84f1094234ac742803f121a18444704ebf8bfe187c307891115ee24326accd5900fa13c467489030812139c7518ebb92123ae627989049d6b0d5c5414b09817e2c226cac571178135666ca84f11ab20534755c14909d1356615d8d9300ae2bb412482bb0542245447e8d31136e0dbc47f8d5916c63aaa59ec3130a4a2cf2757c6a7121d2d8e31c8b629ab30aec4888eaf1d5618c46ac890c9d5f080401f8eab920633a627b890481cf0a8448a873706ae1d0c674869b01ce244430a8eb49cff02e468840e799d2095c15089150e6e1d0c2ff874706ae039c6c98af70d6e3a9448640e7857617fc0a68149028a13a42778e7f118a1424481860f0c361894486890b11c2104c2f882b511fa26dc139820103f6039c0c88eb89cff0b6c164890106ee23f2674cebb0542245439b87430bfe1d1c73f890d1386183c3088eaf1206238467484b51d56365646282db059224046ca88fc9d570aec284803f1d5626dc47e8d49017e053409180f29d57392c13983b9040203cc0a480569cff014475d89090542245439b87430bfe1d1c54d8e7f1d0a17d42f989031d56094c20a8413184a186c47e8d311b26244448582c9036e05240a2872f118a2104489809701421a4467484a5098211dc28f87c1120d3aee15089150e6e1d0c2ff87471d76244475f8ec1121a39fc57b8e850bea3aac02b88fd02920b24274850711893b0615089150e6e1d0c3a38ebf1d7624442ff8b990c1e1844485890311c212fc2828ce90baa113401f88c505b624041398c8e9d7f014475d891104ae3a8c75f890d0c1e240c28284e7172e13a275fc2571d460aec35e8d93029213a427785070be2231415a8ebd859223f275dc5ff0dbe187c4e189031536141412b8ea313c93ae604b88409d6f051428f4eb592161cbc759c43b12253aae2ff85f506ee3aac02b4e7f936e39fc6994eaf854224541ab8b99121619cc752c889121d36be3d98e4a99d3014415089150e6e1d1c15d87430bfe1c3c38983b7120226dc69982db11fa09bc4628aa3121a2e64307890b12061cbc01f87b90a1611341f985db00c607fc0b182af01e50a8615085851d5223f4150873b0b2e26dc3c98daf12261cbc4858ce90e8936be75488fd0e76165c4db87451b5e2444150814d1b260e1447f82490b2e24043c887930bfe1c4432c8c149b5f0a8475488fd0e76165c4db8793139a1d1448685ff1d090a86150872f121636bc48687390c063abc75488fd0b2e3a92757cdaf121a0a845138911120a3abc3ca87a3148a2422757c2a10e5e242c6d7890d093e2e643f1c4f109cd1f463e887e29b5f0a846d789010f4a0df41bd87950d9e364a6d7c2a10e5e242c52b89110c2a36bc75488fd1d5b1cec4ec4ea987160e246c94daf85421cbc4858a571222185448286cf0f2a3aa43d18bed12110a866d7838b06f20e246c982a10d9e3aac75489010e863ab43a242a19b5e0de448082a1122224344e18739139a1d0c756c2db09e235244624daf91fa3abc3ca873b05422444759890d1d5a24044db8c051b5e1d12756c7950f560df41bd8d931d5a1d0c2ff861f0be6102c4814eb38e7618244e68743136e1eac1bd8eac9d5f1cec150891104ae1e3c757837d1b261254367890d13861d0c756873b139a1d0c16484f1118a3ac60b385b29d5f1cec1508911120226dc4e68c050e8a24346d7c4f10c3e279448142a18542095c35d86c10f1e24346c9837d027e0e2c48088fd136e36bc4848739180a1d14278860f0b6612fc4814daf8b12)) (q (ReplayFast.packedGroup 6 0xaec15c81e3152a2fbc0e280550aee33325f7c73911ae23cc4b884f91e063cc254ac27905660b8415d82b9155a078c39c8bef0aba3bb446b894f11e6262c2c2857d00aa2cfc4bf824d02aa13fc39c87971e0e268c7708a9506113c1e27f87a11e613bb60e28ddf8b0a01525f7c27905660b8415d82b9155a078c5f781c51bbe0152666c1c519ca13ba5f7c73911ae262c5f78ccc9dc33d9449d4ccd8f321e7c3de86c1167d2fbe27f88f308470aa4798427983c61ce40628f2f11ae09e44c584ff17de3334776894f05b6055478382e111e63b847a584231e633db44d04ee18aba15f44bf858f0a523b8254ac33b152a268a783c0c505623cc42c2857d1c8a09341888f0709153cc63cc8f4b08463cc2776c0c505be27bc19782b1193e0c2466083cb049a088c0188d11043634b47b34ccd8e723cbc5f782791316078c46b80c51dda0aec16d82dd0562253c47987311ebe268c68885851ed633344d0444f889e128c23a83e09ed71ea4211879a9ddb2fbc13c8f2f018a078c39c8f6b129e0b7c1588eed0f52108c3cd85851c8a091c1e683d31edf0d0c0b54eed9e5e1ce40f1827911ae262c27f8eed0e9533363cf8b3f093e126c7b38ee9133e33344bf4f6d8c421d2a7b5c7391e5e2fbc13c898b018a0e647b68f6b12fe15f479887989ed73cbc13c87310e7224ec7b5898a9edb1ce42118ca912fe24ec3cb87a11ed7268c7b2c31714992fbe39c8f2f04f2262c0f188d706ae0e0c1bc8739129e0b6c49d8bef1dc31cc44d14c9397de268a13cc0c50ae609e43d3879508471b0c3608d1080b7108c02d842684f31ce479789a103c609e42828c931e76268c6ee8a80992725844d088d706f2253c30f8be484f309e45e287391e5e26842b98e4507123cec4d18ee1129e1e7c366899f0cba324a770c2df0f560ac459f879a99271c6c3b38c1506263b8449d42798e723cbc4d081e311ae2584280861f1eca1ce44d08573018a09e47b588f305c20ac40da8c93006109e639c89a10c3e078c46b837917ca253a115c20103fe08ac13c4f6b83c61ce446b861f1ed314045c94f678d961e7a7b2ce4507123d7c5c988f29ebf0b841664f2f962a3d7c2fe841509ca3cba7b1c71b1ec3336c3b44f5f818a0abc0e28de11a213d762fa81c500e13d6e11582769eb318c42fb4f2f9e5e39120f1c0bf03c53d5e27b874a9ea307141c482b0962b1b3c3688e4483c72c540f18f5105c60ad415981c503860e2c0198057082237aa7aac7bd0f293d4e02280f29bd734b42774b158e723d441718d4307160e24046858506f2253c05f889503c6352427784f10a12103c4b08033036a2c5447941e39ea237ac171800f016e028c55682b505660e2c02b8f531c8e161404b8d4909de141c248849f1eaa07ac0ee81e30532047c39887950f7a0d4477c87129ea73d4405b82e3056a0acc1c4838b1ea6015a7aac0f101d6046c0b685a90f293d4e672858509dd3d466f582e30e721cdc4d28d43112a02fc0e281bd03862dd401980a31b02025c022814501d631d41c98d0782c204425bac7370e7226940e280bf0e3e104c27584ef12f213c4283814d1326015c63a8d0716ea261a6f5c2e30e721cdc38f8f51134a350c44a80bf038a070c1c0805718ea33944c389791bd6213427584ef09e2141c683899316eb0f8c5ba4deb912a0b8c6a18381038a33941b681bd017e028c6c084eb09de025c022850701fe37aa7a8c2e30706350a7a7c9151e9b1ccc4ce4f4b87061e7a764c56f1d913d2635c8f4784d21c4a664c60319913d1612382769e8718943a44f4185ce2a9279fc62f1a4d3cf62858895017e350c6368afb00ad1f463a28bed05860b544c489231c0623520e8c7090df608da0d8c3430682018a0c5c51f0a36040c22c806282e70c940b983a10512087c0e881b10fa2062a2f1c74d06ba1cfc2f1878299bf0cf466f4f3b8f462a4279cc7390e76249279bcf3711960b144634f3785b60b2448c4f3591b20b6c4a84f338eba1d6c49a4f318e621ef2797c3891d853cb631086e08427084c0054f2b8da21e5a794c1c3036a1902383c7070b5d3c9e199833100c53c963148070867f0cfc19e80629e470db41584b518e6e2d42358c73713be29f43584f21860e3b3a78fc6b70d72002278ec64f0caa094435b8d90949b143c5eb8a4c9e373c6c478861113293c6e301861d11e539264cd861d11f101460288e48957b014455e400380a2000a689c0511a2534460288d109a0b01446824ce580a2339263ac05118e92cc60288b30951301445444a5580a22952005c051001500260288008801b01440064d2d80a234b2348c0510d2131e60288c78941f014450749ff80a227fa4fac05113e9272e02889ca907f014441f483380a220ca417c051105d010602880408087014402149dd80a22772031c05100c520ae028882a904b0144412432b84420caa55dc73915753c6602883090616083c08180629e2f180c0c48a3b04420a2278ac62d0d7a3c4e20585f69e23014402a8009001a002c01a85f69e1f16dc30185c297970ba45e54f0d859e27325dac5b917693c2e11881a49e1301440fc8a4700853c1e08f810e9e0b0ba46a14f038f4e2a42780c797167e0ae277fc9af06ba254a77ec5af0b6611dc2614e4180a2390277dc12d06a13be611a823305313bde29b87689deb38144764ef380a2) (ReplayFast.packedGroup 6 0xaec35e8f15177217da64ac5fd0d7a1afc0054b93818e0ddc15c44018e6e065c48a8739134a10344b48c3f16be23ec1698625172633341738400987f10541bb83751ec92e4e39b8739134a10344b48625032e245416981c519ca31b4200cc3f11bd02ae39b89af12f202ac5c98400977325a4448c5ff187d100639b8739134a100405f80c711be2ee447d81bd05ca2d7c5238375172e25a4688862b082a267444885fc977318845dc44018e6e1ce44d28edf11f618845dc88df05ce0ad42008d429773065c39b891505a62e3a5c9c737032e245439c89a5018a3b7c47d82d30c422e4c5c788de9727031476f8ee1012e00440078d8105ce3d046368045172603ac63a8d0681571cdc4bc89af032e245439c89a51772264c27980ab018a3b7c47d82d31ed902ae39b89790e7226940cb80ab1b0225a430f873709e6065c48a8739134a325447d8eed85a61d2a64ac2e716912f9620985fc97731cdc4d78739134a065c5dc8be501552ee64bc8915018a2ee476f88df11f60b5464a4ee1838a0dd47634edf85ca29b2769c36d06152ee60628bb8999b0ad415880c706ea3bc420a8e4496eb06f4172862f16e92f9605f8bb99b020b9c6e08a6d00892e4e15a80c510992dd65cb8b5e9123031c6da8891135510065ba8f0684bb092438a41e39a2633320cbc7390e6e078c12e88df134a2f940cb84e515323b7a0cbc73704ba065c5f28739134a078c46f871f1dc22e4c42680c51d8e13ac53281c51a2613c44ab899312f2100400481470afe025c4c38099174910062ae857b0802261a5c9c25d0e6e1ce44d28ee104f223ec0f188df1da62f945c9814b0e6e1ce412e89a51dc209e447d8eed0ae200340e282b10bfa17e416f869b1a5a36d43148957135e26ac4ce865b17713bb65f2873704ba2e4c0a58739134a078c46f8ee104f223ec16e899309fe3dd400681c50bf218a47764f758e6e1ce44d284a11aca0c644d78ac913392e4e39b873904ba26940cb8ee104f223ec5f2855d03c6237c15c84eb14ca07144ab8d1313262e4c2f984a1001a15fc4c38f2f880225e25c9c8df09e22e4a770c73703c609745f2814d1dc2015c39c89a5037a065c5d785f30e6e237c2b8899309fe2e4c47d4ee18e6e09745f28197175e1ce42fe89a4975f0534250825705230024006884c832f2f9439b873904ba26940e18197153209e42728f090bf9065e39b873904ba26940e18be511f62ebc0cb841509ca0ae415a814d0016093c148817c832f070c5d485fd09423c2463e814b1c8a34b468b81970c852ebe39b825d0e72269477081c317ca1c742068ba90bfa18a431684a1133a26bc7848c7d029639146da8d17135605fc5d74f098942053412b800a9dc317fc3128ba9081a25a25f2c7370e7209744d281e31dc23cbc20a840d12d23dd478488fb0c4a097439b8739134a3cbc206896903c6237c77084151ed22f944ab4f0983860b8454c818f029239141248f089eeb1cdc0f1825d11be3b8439c89a51e5e10547b4895705b610344b48501082621340628a991ee72bac47d4f2f9dc21cdc39c825d134a078c46f8f2f12ae0b6c27784e7055e13c47b5ce130bf13cbe12e87370e72269477083771e5e26bc7b5862103c6237c16e8b8f12f13dc606284ee9ed7097439b8739134a3b8416f83771e5e26bc1b68f6906ea078c47d81bd153203145cb85fd0c5636d424d89ab1ed601dc0c78f0902fa09b410e4f6b8e6e26741f083e317113da61bb805705be0dd472282b49ecf10547b2c00b19253cbe77884ee9e0f070c4264ef1855e34b42fe4ee18e6e1ce412e89a503c6237c13c88fb05ba3b8439984e709e23bb613c8d1b0e953b8613c8edf91f61034769c9690c4a3da2700cf6d135d36d636486c71c8934b635e86bf1c892e4e2ff8b92949b1c5c387822f04e9097639c825d0716031c2c38aad05722934700894e949b09741c580c705660b8415d82b90b0e078c39c8a4d0f3e20dc46b88f3134225c464ac621171f13e43a548378b0e031c41b4a4d84ba0e2c2c382a9018e0acc1708739171e23cc47c86bb145a32a43cd88e511da1e9c18b8a4d11dd2e3e12e838b018e161c7818db504ba0e2c2c38739192a2e3c696898a992b09741c58587018e0acc17082b900f23d2c35d81c9051e33025c7c25d0716161c39c8b8f1a5a24ea5c7c73904ba0e2c2c382a9171e32547694b8f99521aec35a89a3133e0c5c3998b8f13293b4e1c5858712fe34b635d879e992b09747b2838b0b0e0aa406382b305763b7c3a54a958d761ea43cd48a588c23b4a13cc2e11901097612e8a9507120e0c13c8aad03c615cc45288c109de324e2098415001200d2460c1c300161b3c64548a58ae61ce446b894f127602344b882db09f213bc1ab89dd09221ce42b98e29134613a439c831707421d2c778825b0bfe26843d3871684bb2a541c4838306ae09e455681e30e72097446b894f131624ec04682db19261614556894f1316235c16d84ff144e2684277840915862582200c5271181097654a838904f209743c7879100da1054277425d84f22ab454a838906ae078c64a8a53114a1e544ee86cf0d7637ac200800900fe3644005825d104d229613c8a95155a0e240f1855d0b0a15f46968401001201fc0058827114a2304293885c992b015c2c28ccc97df071402a86cf19292a5613c82b305c2))))) (q (q (q (ReplayFast.packedGroup 6 0x3dc0cb890d13ce1d8c390871b06ae0e0c17f893a9e5f14b44b849e78e363cbc3cc87a913ce253a797c383159a24ea71dc73902aa065c48687dd11e60b4c05586211e5e253c0028e3a9e5f065c39c890d1a7e268c19287dd11e6188421182d30e420a2c3a584d312e134fe0aa81970e7224343ee88f30156304c4a78f2f13423d441ab83831a7e24ea7a8c73902aa02ac3ee88f31e5e26843108197121a0b4c79d8e3b931638ec3a54f2f85520e2479744238e72108c4c58155032e24343ee88f305a602ac7a889a31e76304c1ab83830712253c49d8f2f1b7226827a8c7390846262c0cb8739121a02ac38d80051ea13cc605f850709da2a443ca838b13b9108e0aa81970e7224343ee88f305a602ac71d84231e62253c1bc874b0c423d944d04f318e72065c486871b168d108e39c80ab02aa38ec0cb890d0fba23cc16989a31e620e242114f318e72055405589a31c76065c48687dd11e60b4c7978f309ecb1ea43cc4f2f8552289c1c5808c9c7713c427f8d9882ab065c39c890d0fba23cc16980ab0e3615742b985870b0a15f44c5808d12fe38ec4d1852902aa235c7978f51968e253a797c0bf0a5224347a08f6a82ab13fc2c7858d0e96055425285ff0c42253c4d086c30f5209ac38b4f07817e0b9c15b4e3b8e72065c48680ab0b0a161c04683890fba23cc40489a10ae6262c310897105a62da2404c6c31c751f7639c87dd101225c25d2c1b917212e761c4838b00192d0e0dc82b695db15dc7144809815606f4200880911820e243688c7d0bfa13947614809837a10046838389192617f41c48c931c021e4c27747dd8156065c3ee8739121a202415d81bd1dc2240c27b87e515862442404c1bd080229b47a88e011182324c2fe47dd81561f7415d82cf05aa20240de8b6115da232a404c7dd05aa0b3c0558739129e235c1bc8f048fbb02ac39c87dd101202fc46b84f9174a2d0c4d18f07173a262a783c73901561f7440480bf11ae13e45d28b431346027439080051bee253a5cec09d09f21c7c5ce4ba5813a1c7c2b9857d13162e944bf4d7f84ce07e25a1c739017e235c04e80b101561c84609894f168635fc49d4b438e7202ac609894f09f20e0c79d80d31315202639c87dd01562d0c4b084f7101200447838d47082e3d942c289a3144e3cba6a3cf710b0e351a7b2c7390fba02ac5a188091eca262c29b8011082e161424f8f4b1ed7301c49d4f65802215cc7b884e9082e141c24f88d71c523d2c4d188b11275202639c87dd168602ac39088090716161c27482b31e0a0b9446b850d129e027479d8df713453cbe56189a090131ce43ee80ab0e4220240558b831e270e246fcc1b905712e0e006840f1bd52d0e39c87dd01561c845c18df9101320240da802105720ad44a7838305d224ec46b8315168537e639c87dd01563c1c789858709d214144c5838b0e721f7438f8f0511ae13d429285271bf225fa789c0090812351a783c38903723b1a5c1c73901561c7c20284eb149e1424282897f11ae2e0c4c547dd9dc21f72778c6cf1e253b860de8a46968302ec15b47e58d761f923eecb410fb9386e20980349c03031c58a47dd837a02ac38e84011a0e0e2464989c7100a351c2fc85fd0bfe18bc367800d108a201c42487dd0029351e7b885850011341e20082b91d8e2c545f28030968306f4055840111820e2478286d10bea17fc3a589d789f213dc46644018716386a055c7370e72269405589570802275c05f80c711be2d040e28ce500aa139c2bd85710aba261c79789929683275c39b8739134a02fc20080ab032e2d044b4840d148e139c2fe82f9175e0ac25a0c9d70e6e1ce44d280bf11be031c0cb89150156255c16785011682341c20a8e4505620be44428ac3135d341e39b8739134a065c48a80ab12ae0b3c7b54b41859e0aac7098b9693af1cdc20084e90e722694275841316820ae40a68415032e24540558957059e341c4eb884c9a0f002c1bf824f1286351c0be49d786ae1c8438d800906fe250c18a828b13ae0bfa5a0c7370e72269420084eb081a25a42748197122a02ac4ab82cf038a06f40e18d1311f6264c31284e389f61d2a200c1970e6e24540558957059e1ce44d284f1080210344b48f730e6e1ce44d2840109c6065c48a80ab12ae0b3c39081bd14da0ae417488df15d6250c18a8b4312f12bae20a8c7906fe0e04036440189e2065c39b89150156255c1678739134a100405880bf11be2bac47d81bd1ed52bae27882cf0e6e2bac27887370a0a25e406989928803065c39b89150e7226942778401133a38044b4850911be25e46838b4111f5341e3188d069c031cdc200899d09e2065c48a80ab12ae0b3c2424baf9e122eba683c1bd175217dc5d782b888031cdc2788197122a02ac4ab82cf0e7226944e388fb08023604575caeb12d1100639b8739134a271c47d84ef09e2065c48a80ab12ae0b3c2008e00977318ac2fc44018c4e2bdc2fc85f3037a2cfc17c8e908157341c39b8739134a2ee40de88fb015610042ff862d12d23b84278850109d602fc46f4ee1832e1cdc77689149a0f065c39b8739134a2ee40e181c50156100457b805518da031c46f84ef1a2615fc4c98987122a1c7c5c1897897732ee40554ccd95de13aa5dcc4010e6e1ce44d28b93192a2ee414886bf0bf92ee639b8739134a100466682e711be) (q (ReplayFast.packedGroup 6 0x138e23683e08843063c74540d3897e2c62012c4210e6e24b406980251239034e2c285871ad500962108f39004a10546b58737125a1c7c1be80d31242138c494871d081a246c27b861f09d2141c5c1471f9e72138c4948737125a1c7c49589e71c521e7a4f3c71d01a624846f184e312523ce4012840d123613dc30f8b828e3f1cdc496871f1e711c762108f39004a10546b58737125a052438e892b0e3f3cec6ea80d312411c762108f39004a10546b580bd0286103448d84f709c624a438f871b1846300449184d9118e02744f3402589ce138c4948737125a3ce45618dd512561c7438d8ac9124619a40128d3f149e399448f40258a12009448d4d3f89c624a439b892d1e722b0c6ea892b1592248c334871b011e1d94611c5250a5a147c48f4ac989e2138c4948f39158613bc5648c231a7e2ee60db8bb89847108479c8737125a37544958ac918460df42718929162638a636289271bba39644904d3f91c634947b64c2381922c540078b138be617f431581c695933ce427884e312521cdc49680bd0a122c5448d85f30c3e18ac399874b9a621d2a561c4e31252034c49084e70a0a141c4638f371cda246a069c73b01563ce4561891b162618c454d80ab1e721cec561891b081a108439b892d0d9e35ac2c38c23162624642718929148e06dc4288deb017a231c79b80d31592248a069c7370e7602ac49684211e7210346f580b1123a13cc39980d311f9308e06184ee96271cec055891d09e6138c494891911c618845894ac381561cec561892309f6138c494861f123234fc3a54b839e6e1d2a561c0ab0e76246456182cf1c7623f4055873b09c624a430f871d1cc21cc44954b2783320a62561c4fb0e7602ac2718ac312511f7627384e9082a129e05e8e4488431cec05584e312521cdc4968f390da21f740dd8f5112461c8448d8b83124213ec2538e3b0c2a2e242108c23124d1f7639b873b015624b479c86d109c624a45c189211c5224646ea892b0fba19a44918319164e246a3eec0ab0e761cdc4968f390da21f74654891f1706248471489191baa3d8e65f892a9c531cec05588e305b22e0c490873b0156138c49486210e9636e6279891c97071cec05587dd0e6e24b479c86d10ae61e7a593c0ab0e761cdc4968f390da21f74654891f0a52138c4948b270f3d1f7639b873b015624b479c86d109c624a41ab825306f60e1448c89171b721e443ee88e305b218847ac891b1ec624ac7148b829ec71cec05584e312520c5c5e84f59881a17f23eec2530e6e1cec055892d1e721b443ee80ab0e761cdc4968f390da2094c7a88923049e3d6439d80ab09c624a430a871d0b862e2432c8651124d3d6639d80ab1c753d4631585f49b731cec0558737125a0dec1298f390da217d42fe8db912423cbe2b9879497a30b645e84db98e7602ac79c840d12360ffc2ff891909c624a425384fb1b720b64471862b1246108471dc3e7123936e639d80ab1e72103448d84fb1c251f7648d8721881a3d62271c73b01561cdc4968f3909c624643d486bb0f2a1cec0558737125a3ce435d84e312321ea42c385851ae635aa271c7370e7602ac4968f390d761c8427187dd0ae6161c2c2857d1bbe248402b891f049a20244958f2f197d1f763ee873b01563ce439b892d09c61aec6dc81c704a61e7a6dcc0ab1e723d4471d84e31b72070400584150fc61d2a7a8c0ab0e761f7479c8737125a295c49584e30e421aec03c8a2d038e245c0bd8c151e5f19643288d228fbb1cec0558f390e6e24b471d84e31b721aec31781b71e5e1f7470d85f29e5f138c0558f39037618bc57b80549c77138c055873b0e42248c79c8737125a17fc30e861b11c6246c0dd840d0bf6358c4908927123a377c52b8e811255377e2c38dde89c71cdc39d80ab125a3ce435d84e31c76248468ec5731a39138e0558f390e6e1cec49686bb1b721c8449184e3124215cc3d38a57183e24ac5ae892689c702ac79c85fd01561cec4918f39081a246c30d84e29c7738ec48f857d14ae24ac754c537123938ee293891c9b731cdc39d80ab125a3ce435d82d911c618bc2fa80ab0e760b644718f39036e06ec31782cf11fa0e6479b8737125a1aec2f98c931c36161c51680bd0146295c48b84e9012e24ac18b8507020e3d8a390c73b01561c8469fc2cf13cd2e762b98a569707138c49049e78e6623f2390c0ab0e6e1cec4968f390d760c64390891b1eae24723eec0c315de13a2390c0ab1e721cdc39d892d0d760c6448d862511c61ccc47e873b01561cdc4968f390d76189c57b88851ad628b448b858714ae24ac18b85f3082617d40db88510e420a2c04c879f0186051404b4197871615e43cf4155828e0c446768227043502ae0aa87dd0156065c39d84228ec723bc310898e8847108c2c287630f221e3456e88c1838a0ae468384e51a291d8e21185850b0e1d8c3cb838900d91d8e21185850da21e4c56e442391821d8c3ca86bb084523060078f7111820e241c58c9291833dc43cf85f11d8d1d8e3b1879f1c0231f470d84ee8ec70e241c5878f1182324c036807717061ce615785fc88472a7c58e8799173a34cc1ab838307120e2c7548ed11182002403f88031b7200520aac7391c76268469f89a3084602ac0aa8f0313160bfe29b897082ab055421185250e7202ac69f89a31c762684797897f0a3e) (ReplayFast.packedGroup 6 0x95c12982490bfa403c31e855d004a0924127875d06ae326c1c78833046e05fc7d74c9b8aba095c129814d0bfa0094124875d06ae0dd40b684eb17960aac0fc873102fe326c6de8faca01f1dbc38a500383062cac7e38fbf069e0f8c801900d1f1f15741ab85ff1f1d40360c1834f16560044805ca830a45402632d8764a0073e8c0088a830a4a17fc291814d0f221e4c2c08057001a17f41248c4d0e2a196c3b285c313352a0e09081450219060e2e781828f771d3454141838f76060c1a78655060e14823ddc5cf0f75282e0048025200521f650580088f77060c3dd887ca00f248c16488d490fb0d3c7ca900510fa227428d487d869e21f2802c2570c9d060e2e78182a0072a0c4264feb94423fac28d50018012126472d417382e205ca7ffc0251fd21d127fec0251aa13fee4a189b1122a3fd45664ff9928226c408c89129b13362448a4ff788de0f741fa4541928226c447c8913004a15027fac9ab0cba26ba7f9c9b10e7a268a7f8c9511112253a7f7c979122a204c46f4fed80fa0e327f5cc4907ba01da757ceaf12193fa649682c312293f9e16a8747804a1d1a7f2c57b142300340048a109fc7139c7f0ce45018a103c01a4fdf927e2b344884fd593521a9c4d143a7887211d4260418383060d3c28d83a71f2a1eec7ea8fd98af6003257ec02515f93f561a783f9087a14840858a109f33002400a48499092201c5c4801499e32124403865f19e10e9e0c1834f1f7e0d5c12b825306de0e14124837f0a360e9c39880e70bfa27047cf8af4938326dc4e04f8d92f2372e5f68992874f3f1c7df83e3074e3e347d08dca9f1b18b431c8f98874f3e842ae85fd1f3e3f520c1c183074d3e163ae83571fbd0e9e1a78f951f1a3e141d3487d874e14821d7ce5d126d0e9e006800910fa0fea0c1cfc71f7e0d3c3dd807904ae094c12485211f9210f421f83af03060dd473785fd0c7a3f64398877d1e160e9c0fc4fd987663f62737c7af0e29060e03c834f0f7614841d7851b03060e3c3ae8fc9087a157412482571f8e3efc1ab83e31cde3f7a3aec75d0eb21d5449e475d92861d744d54fdf804a1e147e8c99d13562e244d74e6f9fb617fc38a862d0c721eb462684eb0556394402e811f03420a6407380250ffa24e473785c6830701e41bd87910efa1cc41a5811f03060fea1d7c34f0a42146c1d7857d1fa20dd47d1825304ae3efc1ab83e31b97372c7b64fdd82fe07e27edc0931f25372e2ae85fd1f3e1e144ce89af1b96347a7e8c34f0a3615f403c824904a6095c1c7834f0a423f2421f843d1f7e0f8c2fe863d1fa21cd27d1cd0b12821d744d443af80f23f2421f843d0492095c7e38fbf0e2a18e47d18375075e3f661dc84eb1f6702547ec808e9f470d5c3c880251f463eca7eccf9301e93f563c28fd49faf331c3b34fd5933a25e44b489b1134a33f46314fd3999e07e27e8c5ff004a31341708a5303f205fc27385c70e8615a405f8cc49f9f00944bb8bed13213f364b184f712e53f2e0128da89f930fe41fe801110f93f1e21c847507f93f165f689889f8711d438a4fc180be01841a84fbf885a0f6c1fc4f9f9f3e24b43a089a49f6b064c11b4f8f804a3ed27c3c0251f6d196e663865b13351eee7c380131f1e1eec2e98fb91f7a002c084814d0a3a312422c821707ea194431486330db53ef61298fbb842205f27dcc385070e002a3ddcf8f1f0e004c1fd834f07f201843dd851a9f6b3e843c28cf68cb726a432d89ac8f770534005837f070a0dbc10880571f6a1cc40be81a70c721eea7dbcf370e891eee2b485210f760c0c3be4fb59c8615741ab8fa1004a3ed431c878513f300944ce8957135e27e44964fb586ae390c0128fa11f6715743c28fb1804a3ea44ce4faf8f0a3eb64ce89ab0b72171a7d5c9951112265a7d0cf7f1f413ea647d8b0112ad3e3e2e78f8e9f4f335c3ac89409f4b095c12786509f1f004c1fd834f00be3e3a7d1ccd71f433e244d84f9f8e7a1cfc4924f9d8f661c527cdcdcb12f13e6631e87151f2f15a43dc4f8f9f1e3e560a681450a393e3e0078f8e9f2704740864c9b927e254c488898f1936236a7aac3791ea93e4621e842d09cd3dd67ba896e9f1f04342904f8d869e14827c5c9ab13621b544ce4cf799ee26c27c4c74d0eaa26a21d7c3b3075e1c526a9c8fb133a354c48a4f878b9e0d3c7c2c57b0a353e0e0128742989b31344cb85bb13293e064d889a9172a268a7bfc74d0e9e26aa7bece430aae128a7bdc99b122623e47bcc0251aa53dde1ec898a9eeb14dc4c44f73935a26a45c4899a9edb25bc4b98b8912e93dae48489131222243c72c89049ecb009447e8911121626dc4e24f398b9e0fea736c47507e9398615d82c3056a35aa70bce17100d35667208d589caf05240a18310854f1cfc1534e3b80be01841a94e298f663ac26eac0250c06179a6e5c4f30ad2264a69fc2bb184700943a2419d833a0bac14c4c0f804a0b5472b4b83804a303a58cc7b302ce141c1768b1907aa2b1c1358271170616bc2d980d3097a0114031812b01e92e0e2ba857105212c66176850702ce1ecc0d88341097a2b242d98abd0aea15c4148826b07a62ebc38a429180160a42564c7b31b952b0e23a847b0b69279e33485c48e770dd41e9473784e618bc100471f817e13ba055c72f13610096055873b00491c7635b86b91c89))) (q (q (ReplayFast.packedGroup 6 0x85c00590d582120c4279cc51b08de3ce25aec3f90b9e10b471f8b8b0bde17fc5ae86311b56396c3f08841006600c401290d39cc21d125aec5cf085a17bc2ff8b5d069e396a5aec841100621260128d4a87f3173c5ae85cf085a17bc1f183fb07f20d3c03086311cb61f8428d81a7109215ec868cfbb0382002a867c20b02f943360ef82589dff3bfc49450cb92c225145bf891aa183085c18850b7929a197c4a845efa04617bc21e85cf07f1319e0058b0f83663eea42ec53712e517be2e78fbf07f210b40c190b71cb62c3c31690c10bde217472190cb09ce15ec63350cb80f601e408486d9062205ec2fe485d90ba201c00a8855218f0094861c4f317d117be58781830bdd319e00581c104223eec14a8308961f173c216873107f2060c85b8e5b07c617fc86090c30c72431c72180250a361f842bd800b04220c2419790cb18ce1b5447c8b0f12a9319e4a888f505b2319a865c8f1161e2532864c00b037e3eea863c85d10aa43160128beca187173c21687311f7e42dc72d83e30c7a3c3c0c790270a361f842bd90be9e1f01d403b80731e1d430685b90a4a17f3eec0d98e169f773eec00550bd9c8601dc85c50bb8dea3e843c050b98c9e41cc36d50b78b9e0d3a85ac07500ee01cc70b50b3838a0ac2858c6a10bd52ffe8398e1117fd42be603890ca0eb41d44d1442d8b9e10b22f7d0270bde32a2856ccd70ed137a63a1874519aa0aec4dc80bf1a9237a4077477599ae1da4801894311fe1dd449750ab8ed2400c854c8ff168e24ba842d003210a23fa853c0bb1c8942962b4851aa14700948344cdd99ba264a84fc8fb1a962452818c785213e40c2850c0551c8a0ada84fc6a72125427615d8298a13715a47c85099927e04644885097812a00c275fcebf1221360e6c18942a12b250449b85371265424e49d835b129d07d662081f507a1384622f8e10a1230824847c263046d4036109900ca11b084c0be401f806200cc00f4df588be37d2845c915059e255a2dec5bd12a5417e03d905f0afe147a844c45f0ad6146a806c651167e403436d50878a3e14842c08c48a0bb0024080905ca10b0c9449750838d6a1e6a840c2cf0e8d41fe0df82b8847704a411d507d80ba040403a8218a0f724746028946a0f30f341e882f1193d41de04880309fa300943ae8fd0a0eb14dc4c550738c9e094432a5071849a17f2837c2c305aa231a836c93917ba248a82ed05d00c541ae49d8879124941a64dc87449c2f00245d6808d0016385c1485067841201d4832c1b302f93c3e0048bad011a002c40380150cd23c3a831c18d02f9418615d83d2a0bf01e436d9042a0bb1b3482dc2090ca141660838072a0af1e7c828851aa0ab15a4273505392460f644944f6587b2254a4e0c9c11ec93f467e886f50f013dde7b68f73004a33dc5f689891eee263a828c49b1891413e31c83f8a09b24bc1ae8916a097057c5a65049804a1ff447288ff1286411e1698ab4a08b084c328504381fa041c8218062a07b146c81e8520a08735c40394e7598a639d2820c2b3056200c40df8e44a07f0d8c48e503d828e3f6a81dc74505760a646995039838a0ae2216c3f9087a10b459583fb069e148402f8e5109d52bce5798714a05f0094817503792820d8c495503592820d6c4aa5031927a0d6c4a8502b84d61c5264dc5810b06326a812c0090219405e59585aa9f1f10f4216902698cf25cc5b4898c96bb18b41fc489d9f5e1da45ae8c668deb1bd4350869f133d1bd64d086a7134d060e2e78182887f093c1248236830710fc812818307ba19547d289d5060e148c0a6889c8307060c23d83fd087a3f1c37a902507b60f7421f8a831f1e405c8138557205640c41b7800d0af6128a818c82f067a0e5412784e70a2a0c3a815c37f2055405e80b84e69f1f10fc8128a83030611ec1fe843d07b60f8c7c784e6a05f34943a24f8f9f1e0e142c0800ca05b1d147d5c9230586242a37ad02507ba10fc0c19031105e1bd46dec20f0ca91bd6818843f030620bc19e854708f60ff431c862d087a3f1c81283db07ba004c1f18a831f560dbc6de800d0e6212840d18523060e1bd27d5c33d205e17fc816802506ae093c124823702fe31347c685c71f5540ce5f68978a063060c23d83fd204a0f6c21e903109cd1bd60e8823704ba1bd4251800ca06310fc81283dd07b63f1c81783e3029a3e3c7d289d50d6e0032817c385070e00342c086c109450fde31a863907ed2a0e0a68a82a05b40ac1ca8149029a13b2815c38109ce15ec0058fe4a05315f481389dd0f29409e2be84e6a04b060c811c5cf165540867d2820f0ca2195422f86daa03f0524722501d85ee0f5221fc5cf087d406e1638abaa0170044230900aa03315240315017829a15ec02b800d04ae17f280ac93312f204644824e779cee2442809cc0f12d133c603d8cf0a023095c3ca500d82fa01d2758c7ab1d6140167868912913b1284006443f887e060c8068513200a05345958013113a0032504c20d1412002a807c149028a025c039500386360c5c4804faf92723eb653a894c9f0b196c3b28f7284bb095c12e4cf180fa0e5a64dcbad001a002c0048cf0950701ec0a28c490a4510fe0c1847b07c60d3c7df8fc716560ff4008843d087e2a0c80185230afa05342ae882f193600341c984a11f0a36f61388e6e993715342a3882f0bfe) (ReplayFast.packedGroup 6 0x144c8398c40999f408c0f94c418af615fc0064bb389421b62579c56b0ade003256bcea91241217642e898c93f30c2412283cc87ef3c9c1fb806283eb09ac1e841f383e60f740fa851a8e0f09cc17283ca84c31c1c2d641f583e60f74008826103ea14843f083f9102a1df42e787310afa1f842908fc913f217fc2b48ad70c62412256bc3e30aba3f424fcc5ff0f5e18e47e549c197da23ba3c6c2c712391dc63a18f8b0873256427d896c83eb15f40f983dd0a4209840088cf90236017c1fc87e10aba060c1f185ff0b9e1dc40fa87b707fa10f421c85b51eda1e343188f768f1b3e8c7d880250e8613cc56b893683eb004467c811b00ba20541ed81f50c7a190c84d87b507a238ac7a285fc83eb17fc3c687b503e91e362b5800d004a099c66783ca8ee3060c0f9826107ba173c290801119f2046c02e87e1102a40f400985ff0ee21e3431c8025034240ea3c6c1f304c20f74290801119f2173c02f83fc8ee31dc462085ff1a7d1dc63d9856b07a209ac0064519a0621e02130c1f307ba09842e7873107f20f6c009818313f201841f685190c761dc419a86430c7617fc012878d199e32023c6c02513811dc6184821b049a09442fe451983e627e403083dd04c2173c7e383f90fc20f6c00981830a3218bc579878d0d7e17f412387710e291e3619a87710f192e1e482818711d52bce3be86f1170e17f24fcc1f307ba148408182610fc2060c031833d15e60c2228cc1f307ba148408182610b9e1cc43f08011030617fc28c83ed0c7e02b44fc83350af600342b4802521462ecc6fc49f983e614641f683dd0a42040c13085cf0e62060c3be87ad0f5e0044056863f004a17fc4fc8e69176713846f449f98f5e1c2601285ff20d1146601281f307ba148408182610b9e1cc42ff8063067a1df43d783fd0c7236a2130c57d04c110b6123823684c307cc1ee83f90a42040c3f0855d03063e8421682610b9e1c245d983ed0c861cd413c89f9004a14625d9c5cf0af600340c18063040e1cd472083088e13173c67381030b9e15ec00681830bde018c1f6864304ce15a42e945ef840e0c222e9c7b520f114663c2851917663bfa1fbc207211d098621681f307ba0fe42ae83e30bfe0fdc01281f307ba0fe421685570a42040c3f081830bfe0fbc1f886410af6018c00682610bde081c12c8e411e4e06e4834442d83e60f741fc87e10a42060c2ff842d0de21c242e9862f1f860c147eb832f0f7215ac006802504b2071478e4fd78c4e1cd27e1c5d30c5a189c37883db0026060c18483fd00c241c410d4f97929a2b644914bb5830e2ed22e9c1030ba6173c39a832f1f2d3ce60dc82588ba7060c18485d30bfe3ce41f6863f1f2e00943d983911f171d0c5f68f7389ee257279cc06315e7081c7ec45ef840e433411b45d38ba60fc42bd8063001a081c0e8442d83e60f741fc852102061f841ed81830bde18bc579842d1c820cdc19784750f1a1afc38a82470bf93c763a289bf937e3c3e16282c711cd1e3600682750da910b6184878d048a10b23c6c0130f1a086a579c5cf0e691e36787800c8bdf07cc1ee85210fc20fe42e78103030617bc3c683ed00c63904184820704461b54006478d804a3e842ae818307c617fc31f857b001a09a421683091c823e2c23a8af28bdf00940f983dd0a421f842e78103030617fc3c683ed0c72018c2f7801303463c3c006820704ca08da787c6d51a97088c184478d8ad200940f983dd0fc20fe42e78fa10aba0f8c2ff863f19ee15ec00683a704d22bca36ac49309421c522f7cf271b5114664a88ad9124d10b610382511f86018a1fcc7e11c2241cc00643f79f423e2c37a87811fe61cf44cf86d5132907ce0f9842d0bde060c2ff8f3907ee3dcc2378d6887ef0fe42e783f7030610b40f98f390a320f8c7088d4b1cb642e4327878d0efa3c3a6a5c183085a3c7479c43f7830610b40f98f390a3217bc2ff83f71a96060c21681f31e7217bc2ff8fd68a33390c28c90c09faf3dcc2378f730a320094188820f00c60ccc6d44d4b83e610b42f781830bfe2aac6a583f787ee11bc86c4d4b83e610b42f781830bfe00946a5846f1e3135a67b9851921820c44107821500c604a415b8d6920013e3e85c8f1d8a320c2a6a5ce5b0fc23c746a588409ee7148418286549ad3052c04b41f383e6173c8278d69085a07cc01285ef0bfe3dcc3be87af1b513dce01283351b5136ae7cd8f829ad3173c2f787349937082c18483311b5107ce1fc85cf085a3fac2f781831b5635a43f081f306123304406857b1f7507ce21681830bde0fe42e78feb193636ac6b485210bfe1f847b98335060a18f401289c1036a0ac40f9817c9ee70f8c7d08f731fae0c4c18482110af6002a6d5d0d704160c24198863d004a17fc83181b51381326e7f585cf085a060c84381091f1e326c31c8dab13e2002c3618211036609a412c4c9b9f1e10b484381091fd6173c1fc85ef030617fc31f843920ae160464d88090015326e843810307c6326c108830920560d5403083faa0571b0c3d4902aa0af060c82b4f8f8b9e0fe47c7863a938327043a24feb885a17bc0c185ff1fd635a486cce5b056f210401282b70e89435e28d851f08de040c0314f298bfe082c86783091e520cc48344b5d924e0d744a842b7806200cc15d82c3056e21421fcc42d03060fe45c58e3f16ba)) (q (ReplayFast.packedGroup 6 0xffc27350878f6641c60b380d2a0c70cd43be505f8276046c0b45057897e14142d5504f9fae16aa3e8c90b0fa225ba824c4050069374e4eb8dd3119d40f64b9856917da263281dcf69056540c63d984f107ee16bc2d58165097a018a811c93109ee24ca7fdc2d905b6230a7f5cf0d122907a639781e89beb24cc615894697a324a44718bd11231344649f8bdd12511a762b7851e83d31ccc0f48d111fd63fec48a9031204626c44a185cd159a301c32c85250d3a38445ff845920be17446fa82911f4a39a2818cfeb004a17fc399909ea0473fac2ff87331ffd407629181211a093fae3998feaa01b02dc018443589de10d42744df5818a031c018900d08be37d472f4feb83d2344401285ff1fd618dc80e85ff0e8640842b48438a04313c42738d4909d213f466a851b0a461524728501d8e861d1480084f71fe9400648182c312353fd648282c312393fae01285ff21323ff47f581190ffa24344708e031e5227327f5d0991276239447f82d313993e3e71488de9efb01cc42c807505be428217ec31b04fa0bf2794c2d305ba2312688c7331a213c7648d8d6989ee2472690c8e5058e245a2e6c5cd030534462ff81e90c6a18cc012909f004a3ff468888ff11c21ff455a82dd1c062312688cffd004a2ad43a182d305aa3484590ce03118507a62e581e893f70cc44fd4a0b92ce21864ac853712b920ee0128d6b13b201fa289c5811d2d10b6360871483d31cbc0f4441d87020dfc00541e9830617fc21681e9083a218434e884d021620ec6fa90b908b2144c7d2814d0521144e2898e41061510767218217083a116422f8651032a018c36d81031f4a4302430c73303d210b42ff88611bea42e4230851306ae3e940a6800b175a1d3450545139bea42e4230851308b235a47c74861885a00942ff874503d2060c34e883b0ba242f422f841d108201cc03a80310066398241dc10b2032288429190211f4a116422f80631fd6002234ec46107c2193c24f90b8883b390c10b817d08be194412a86da83d310b401281e9136210742e9c733122910764d589a5135e1a742dd8ff50bfe179437087450e86107416989690c6e23ea0f4c73303d1169e0858f1d144107a621686f51f4200947be83b103d10fde7eb8438856f380c46542598a3e146c081845500c507a62e881e907ee18dc21680250bfe4004081810900c60adc2d3817d036609622d3c10300c6042401285ff04220966005845104b10ade0818063021240647d08025056e0c2418983550722169c4d68c3712cd169e2e985a700e9174e2d380771c71169e22a85a6856f040c0318025043601d422a82598a363f5c3b841e987ee18dc2168025030617fc0cd8f290f8a042c08482b706260c14198822d04b207a401985d310c206e441d45d39f4240740dc90a108b6169e533851a84b3155c2ff8259203a39a46888b2100610ade3e28109021617fc184820704460adc7348d110062116c3ef83e0856f04240858025203a174c15b8745001a0aec22d83cb079a169c28d483b975a20ec590c45b164140764dc8ab4a033042c51087c50616148c7eb812d08e2156a1fbc42d07ee3df62ae802521750fde2168f7d07ee0424800c7c520313df637a8fa1004a0ec21fbc5d107ed2afe7eb844087ef10b432086f51f4200940c185ff07620fdc80c810300c62afc7be90c91aa13df6256845108123df255fc6f5076240648008abea033000c18550018216040c03a806308aa326e20283e0957f400410d8abe87ef17fc01286410306018402e8c9b07ee36a2220c5b1088216ba64dc0251f421bd41d887c50216326c800c1c913c602340068e451b22005415c8c571ad5278e4f180769fd7052409580969e8713dc7a14fd99f4a332a7ebc54520313f462838e289f873e947e14fc989fa13ba7e1c6b91af938e60068e451c713ec622f86b70c9d07d61b781f4885b10b431980251f0b17fc7bbc5690ee13dce46f82dd0e9110b62ff8025085a18cc3b84f6d88b6003272ac0611ca910e621c84f31ee53c7629184711c820c2c187824f043510b621686330bfe429427e8eff89ce3aa62788f829c57141c0b382609bd31ba40314dab934623e44aa8c3385b22aea2d0c23106a910b661987330a8a152403186330c6a168427384fd0fbe174421645a18a8a152403182710f663c9c6d585a10a0e0db480e4c338e6617fc31a8fca8fbf148c085820b040e00d4207843d801a042429141f389ce141c619418383e611ec2e7818307fa10f43ef84e684cb09940e44d019a02360a6d5c5490b42167c69c80629a332a442cf902699cf16941e8486192ee26b44b389a3137213dc4304ccf91d606ac48e4c418d6a27525c4c5bb0bd12b4e32f894c945f00d401884ec885b09c47938236874f3c9c186418399ce07cc6f481830a8e0f8c2ff85cf1eda00945f68989131e2e244c64265849a10b20c1cce7074e060c0f985151bd220bc6678c41145e09942a3854d07b611ec2ff85cf07fa10f43168ad3004a1d742ae85191b552b4e3d7883307a20f3468c80df09d528be19e8a2e874f07cc6f48547105e333c2c085830f420e9c00686c315a537a667381f30a4a0f8c6f4857d1f42173c7c24de983e611ec2b4855b025a04ac02e8ccf002614540c185ff0afa173c1fe8639004a06841859049213a1d1267cc96109ee25c2673cccf03e6) (ReplayFast.packedGroup 6 0x36944a346f184de1bc23efc3f71f4e016c3748639004a17fc49887df10b236943c2894506ae3dde13982eb0f6606c41e64859897a413a3efcf8b12b11bc617583410f660f321fbc6e90c7200942ff8f770dd20fdc338c67910b10c76338831d19a105c60b881ae80b71bc40f4855d0dd218e401285ff00b61bec37f86fd0e8613c421c85ab1fae08a411a87df0e8610e46e990e11c063c744ec830906ae3fc202dc1e90de215743748639004a17fc02d87430872374c8188e031e3a276486ec94509ee251a1fbc639004a17fc3a184f108720fdc85284fd09cd016e137805b0fbf00943b8873504de01842ae80250e8613c48118dd31a923c744ec83631fe21ecc0d890e080b700943ef873480731f1c3fb803900b51f7e2ae833703321f7c11b4fd380ee11923efc74309e2139c27e87de8de31bc44fa86790dfa1bec3748639004a17fc2ae8fd30ee142763b28acd21293f4e7eb8fc58b62046c28f46f18de2060c2ae86e90c7200942ff874309e210e46e983f704c23f140b180629e3f3ec461acc350015229600988a4986b1ae482248418f662b1a378c1e90dd2009437887ed8c7230d44af46f18dd218e401285ff0ee21fb40f486e9004a1bc439a418d831a083411b46f18aba39cc13785ff03323c7c42087431ae213c437886f30b5521f60cc826f00ba018417587b3036243748709091053221f40544f1f8a3e422408380091e3e416a420c02f00663f4a3f6c8410dd218e401285250fda4274292826f0c7217fc3ba90ad0f660c4c8708dd30e85438e0af85a51e3e3e72870c2f102ce0f52812c46110c9338651780b909d11fb62ff80250dd218e44208fa7213a0664137805d0aba2db43f6823708c208247d88ce10a46295400686f3027627dc2d947ed833209bc02e8fa70aba00945b68237041a08243f690250a46117c27e80090e8613c406184eca1bf24ec53a894ea1bb1ecc0af8ac6a1b324c453a8944a04b041c7d890248fdb1fb40398077005e00cc53a81f905d601fa420c55d0dd218e401285ff108219e46f48770908307a442086e90c72257c0128c358bfe30d44b750a388b2390a850c459211f04ac03148418dd218e401285ff10821dc274dd0191d36002281ec4611f623f0c21e4d5982560a62422cd5900c521063748639004a17fc4208961186a25c2420c1830aba1ba431c80250bfe40f46f48fc50aba083c1378a01108a423c5108841031a35c40be869b03523752847c20f1402149484748459e4e21141c8508fa11e42764b388b912ed423e3a6908f128e2d1c482508f96da211611b8e67031a22e4422503d90b237a27e2c4bd2145216619b826f1f8921064208a1f10b13f161078199046d3ed6081851e9bd33f5c0c54d999c862aac6c8c4591e4d2c861068fb495eb118464d49c19c1a23fa413cf271e311c76041808507491ba60f48d990c7e00942ff86e9104e25bc7e28675030627042a387ad097e423c3be856f0ad620cc38e86b91e3e2bcc0058806904f17fc4138af521392c060048d9095eb209c33a81830bfe270433a8af51602251c3d788330e621df43fe882f1266083c6de8517061d2bd658087430e8a2fb427c82bb058e0b4c4a588d31242436448449c18cea116425d854b0901209e33a85ff0a8e1eb425f87310efa413c4198da88e3b1c543288245045a09d2374c1e9004a17fc374896f1f8a23c42ff856920791ba638e81e91b3218fc01285ff104e23ac47c89c10e9a17fc59088e715ea0aec3d984bf209e1e043c2869b06ae37a4374854902ca15bc2b58b4d07a6142c13590a11a492c861cc87451e1e0b6c59088e2904f2afc01285ff104e251c57a82bb058e0b4c16e891d120a233c3a190d989e2350c86c8d48904f2afc41381e90c7e00942ff90db05760b1c16982dd17da252c484892111a643346a190d98af63da23fac7f509512afe0128b00904f1c740f48d990c7e009425f904f21b60aec16c82c705ba2afc2b7856b21b20adc3d984bf0f021e1434d83571bd215240b28b4d07a6142c1358826957f12fc82785ff0e860adc2788abea1b7009457a4de993ea37a286ccfa70e9a25545d687b31e4e42ee35c826b06de166c1e8509d938223aa20dc7590835413e33b818321451c760f48d990c7e00942ff909d11d62704475855d0bfe12fc57a874309e213e438e88c311c638a4787471d897e141454580c70e3a42ec33c86fb209d42762ae81e90c7e00942ff909d0e8a0b1c16e90cd17da435e2ae891d1b5a233a866c9211b5a234a85ec2df081210147b48cb3208142ee27384e9081210140629045145d427684e855d03d2366431f80250bfe12fc58087430e8a13c416382dd056e1ecc55f85450b552afe25f87b30dd238a42d986b70d72057c41342b7856e2462374c4bf0f662afc33c86e8957f018c0b28abea14719dc22c85450901427e016802b0bd142762ae81e9004a17fc478903d12dd426e417818aa11f19d42a387ad097e1df422085ab024a142c28f851b027611644198168a07b1d0c3a284f109f20b1c46a8d491245366601285ff1b3240f447a4b0d844a2c3281ec9730e861d1481e84f109f20b1c46c8d49124d36663aa8025211e23cc6cc85ff0e8a1e1415d82c705ba0d5c4928d4311ad36662ff855d0e861d1427882c705ba3664492508f8eaa00942ff86a70f0215743a184f10c2e)))) (q (q (ReplayFast.packedGroup 6 0x237209cc3d9131d024604881e9004a016c31e863b056e266c3a6899513321a8409c88a8854f0a9c4b741398bfe04e448588591cd6235242cce0320590a9e27c88d482730bac2828569132a2664350899b073210ec1ab8139054e41b42738cb3081210145df8f7c854f0bac2b4832f0fbe0c2c80c887d053104e621d813906ae0bac282886b115616242878167007e380c079892320da02f45a9832f0616159c15384831c890246048802503d2016c31e863b056e34442ff8ca1121a21643a24ca18ad2268c3a685ff05d625c43a184f911ae32844544d118bfe1d0c3a282bb1a22243442cc2d505862162688c5050aba268c4d0897109f2235c0b3803f1c0603cc49280bd194221bc45785890a1e2d4c21d8bdd06ae04e449d8567065e120c4f782a70119328601f850502ce03cc05e869b0dea14140b3803f01ea03cc05180a71ee641dc0c78dcb1ca229cc28f808d20ce3f5a153c26702ce00fc07a83cb06de3f6a048c2b700b607a431d863d004a17fc15387430e8a13c404888dd09f225da048c569057626b43508167007e380c07a80f31256024405e82c312262f7465089410812101401a87df1c8a0da60d98d7e854f1d341ec82b700b607a431d863d004a17fc37983690e861d1427884f90576236c0b3803f1c0603cc49482c312221e042b482a686d3016c37983d9056e07a431d863d004a17fc3a1874509e213e415d88db02ce00fc7018b1b125202f416189111f1a24a42ae8877116e1624287843b1a220d5c09c8369065e0f2c2b3826d04ce120c7eb82591c2d3e361ec86f30bfe1d0c27c88db0e8a13c401f8e0312520b0c488855d16360a9e05e80b10d361bd41538f739f222bd2715c2c317010a9e28282eb02ce00fc79e8b1b01ea24a405c9077031e372c49f8f93054e29cc0d4908c9b9728d422f90be9aa7085c0be42b7856e27a602d81e9004a27a467bc9a1132a25c4861898a93d327a44cc8989148a25ba4f4c5ff0de63f3c1ec8bed131d26de80289548dfb254c50f8910856f15a402d81e90dfa0adc4d08995134624344f4894e856f1bf402d81e9004a0adc3e8c5ff0fa10ade37985ff004a1d0c3a284f9136e26e415b8e0319bb0b3c462485991ae380c49246fd90b2016c3db81e90c7618f401285ff0e8613c437e8bc119ba10d427385491fae394421884050332148c2d98465027a05a472280b920cd33762828b578b562c6621884e690b3016c3db81e90c7618f401285ff10b21d0a43ec103015121662ff84f10e8a0aec37e8e410fbe0a642738bc1086a10c420290770b6604f485f47df8332063c7eb8259144242d237ec545097216aa379c97507b225da220d0790615016e02d80250bfe1bcc31c896919ba15a422046f380b6110401288fb20421bcc105c20b13251bce2ff856b0ade1ecc148826b0de63e6c3a446f385ba0b1c46f892d02ce0dd4830420b804a082a220c05b004a17fc7c6805b08824084398891512f21ebc0f4899d134a151c37e8313066a20cc4a184bd04fa16c47c78fb502ce23ec46f86392025110602d80250bfe25e46e586f300b6408401284411c563fba220c05b03d2267481086f3088226942db8979133a18e44b483e70bfe2d5c67b865910b221f40d8806302ca2102220c7b3088225e2379c05b12f22c644a189b1204207a44ce89a5004a17fc3ef8915063609f47da88fb0c7225a427b83e7181e237c3b882730bfe1ecc7eb90e1044e08d43798cf68fbf016c4bc80250bfe372c02d8979163240840f4899d0bfe1ecc2a28fd7036209c46a9863921c225a402183e70fbe33da6a9d0211fae09c42a281b10f66016c4bc81e9004a17fc31f88fb097e3e3c6a981671ee5354e69f83d4888300942ff863f11f6110425f81671f1e3dca58cc05b204207a44ce89a50b6e009458c8fc52062354c4bc5031944240c47398f27109a19dc8514d539362267467e8d530c722d5c4b44fc580b625e402d9021004a17fc7e283311fae372a7e2c05b1f892c66810805b004a17fc4bc874309f2237c58c8dca9f8b07a401285ff1b9614944d88fc51efe33f43b24f8f89e213e47c7420b8bfe40ca0e8c20b03260742818ca211ce6213410b8aab061e051408189f51e3d40860f4805b133a00942ff8fa90e8618e44b484f712f13f162a48fd713ea3f1410786b70d720a44084830e9f8b083c81e8d711cce21326b6c14d1ad91bf62a3877d0dfa3f1441f4ff1849e0c2a7e2c5471f89166e13586b90b351f7e7eb82730a9227d40c687df10821ba480590e300653ed60c382d305113e16793836f07a11bce2838e290de619426e7c00f01511ba6175819903f1016e374802500b618e47c2405b8bfe1ba431c805b004a373c3a1874509e213dc6e987311a923fd26e7cdcf0bfe1ba431c805b004a1cc43a18745204240026e7c05b0bfe1ba431c8dcf004a18e42ff8fb50ee137361f38dcc9f6b17fc3d68fb5107e1df419f84bd13ee16aa6e7c0250a8e1dc200fc2e5177e32cc00f4b59862a0b3c1d043f7926e09f4484405b87ee016c374863903d217fc7d080251b9e00947d09031189a3fc44b0899f16b225c2818cfd50f013fc63c086a71f9a1d0a7f2c7291fc91fb61b6882687ef07a439a81e90dd200941fb87ec8fbf21647bb43f78dd218e401285ff0ee21f7c1fb8fa700b61ba401288590f0a0d5c7bb88b91266) (q (ReplayFast.packedGroup 6 0x2242e6820b00b6065c32081cb0ba2063436680c2840b1eac6e241cb8d96117c21b8fd70a35065e0c6805b0112172c2ff80950c6e1ccc0e586cd032e2d5c548820509fa148c28d81430543167c545420589de34646f64197804a2cfc72290d31b25063602d80890b96072c3998095004a17fc3ca879f0ca21eac7d282a1040a065c0c69068832f016c3cf83570f2a1eac01285ff05fa065c83442fd85fa3b420e5c6cb19610256044820b00b627640e585d10ee2190456a86d71a2e00942ff8435012a00c45f0c40515eb27dc8134771811200942ff86370ee12b5624f8eea812b02545f0852308e2147a0e5c9d90112173402d86cb0d9a35fc31b85d101872bd421a8e450286030c06380310a46072c326817c952739542308e73203a22924ecc05b04160d4404485ff1afe18dc01287331aa121962049026886f117c43243519eaa1e7a0c1c79904ae2fb2044cd57004a016c2ff81830f5602244bb89550e862f244ec84f111ba3524495418d832e0e245d640898306372c01285ff031a1d0c012805b041618f431d87ab09e2313404483510f3e1a6c81385ff15250d46278805b0f5617fc01287450576016c5ab902709d20d4402b8437086209241c48ad503f226e40cc8fd6811326844ca894f011224ea0c6c05b03061eac6e580250bfe0634366874309e20d4601284e91c8a031c05e8fb6844f20ac11383509ca725347568922831b016c0c187ab1b9606343cf4cf7827e0524079418d841618ec31e802500b617fc7c8850515ea2d5c21a902700ae391421b824907121d147db82bb137206340c781f8900f201c7d74ad58a3e16b47288163011d201e3b287691ca619a418b8952830717fc7e7820b1cd61a3c0c18c4d1b9618ec31e80250bfe201c67b869b1bce00942f287430fa20ffc2788ad49cd7082c6e5863b00b639ac3668f209ee7147c0a184349e4317fc3e884a708693c3e175818f053139ae2ff8e6b1f9d280e22c8a02974710d48138e51080a2e8a735c20b1b96201e31e805b0bfe201c3cf4e39828a1e7a70bc37b06fa2eb26f2c26d0795201e3de837b06fa0edc1d9800d0012023402a800b100e00bc00a85b71fba279a6e5c20b0c7600942ff840913ee139a6ddc387203201ca6d8c97120ea437a4f4c4710a450bf63a982fc83a30cdc0e845138f4227a2105c0250bfe016c10587a917fd082e02d820b0a2535fe01285ff0ee1144e2be85131afd217642e89a88a271f7c21a851309561b0c80f4d7f8afa1f7c28984ab0d862d5c71c4d57804a016c2ff8bff97fe1d0a688c3890f2d2ffe27890270afa393c2744bed87162eb25abc57d029205145ab85228417016c2be805b0f4e00942ff87430e8a1f44278820b08712f367d1889d212a3dd442e865f182a251c740894a841726cc31c820b1a923c3c48e4b57886a3f225a9c1650b6128ee17883d2943f0e1454480749037400c40d4a0ba0fa04324f4c6b50f290fe623083f890ab259c50590d88fbf15f43ca47d1804a2d4c3a144ad817200c2105c0250e8a2fb4787857d219907a63c88f210a4506362be8509145e02e421a405b831a016c1054091841e12b4500884c80b707a40c6805b012218ec01285ff0fa2287c39888df1cd624523e8c18d134a016c4d7809112ae1cc47f5418d804a07a40c687df0fa11fc62db8a3b0002170a0c6c18d0fbe00942ff88550bfe00940c689e91a211f2e3e587f093d317fc012805b03d218ec04887df031a2ffc5e689e917321d1478684f105aa232c3d8856916ad34465a98b9897ff151c6888bff12da33fc4674b5393662d4c4674d1190421d0a4f4c9e912e92f364828bcd11892ffe4098b5397da234a4f4c81311b526ce27f84f912d921564868e6b11ad208648484ff11891bf647f82d5119112b61078e66831b07a402d863b01221bf4012818d143e262c2ff89e8831b00940f4805b0c7a18ec04887df0dfa2d4c0c68a1f019617fc2568bed0d420e444b9893313662f7486b44ad8bfe2634484874513660b0c2ae90cc831b00942ff89f703d2016c31d80910dfa063441980510a9611640c18481095a42e20c6c1e900b618f431d80910dfa287c178803f031a2154340882502c203d4079811d14e61314290851f069e208242ac18d16a607a402d863d0c76024437e8a1f007e060c5ff8de51aae11120c6c1e900b618f404886fd105e1a0c136818d030607a402d863d0c76024437e8a1f007e1f7c01285ff15ea2e643a288551fea2f5405f8d111a912156178803f019613cc42a890901720b0c0798ee5219a34460ad8fe49967042c03b4b5380b600940f4863b01221bf450f85ff16a5287e3d881670a1636ea37ec7df004a17fc50f802500b61f7c65985ff0dfa17fc6d885ff1e1a251c5f6894a99671f7c01285ff0e8a380c4dc4a1f929e287c4864ca1929e0b3c4864b53931e2fb44ba4b198b6e302a4f4cbed12e121f628582ef014e058c64647df8e620246048820b012200942ff87450fbe245442ccfff05aa21f23efc025012217fc3a187df11be13e44bc47df804a016c0f4863b012217fc3a189e90e8a0aec27889b10c7a059c01f8f9b01ea03cc05180bd10b2335c3ef84e71782101485f803490b326bc4ce89b10cd2059c42c49e98bfe1d144ab89d905b624b443ece0311bd216628287650a4a2c642d64091812227a215bc99109fe) (ReplayFast.packedGroup 6 0x2cdc00550f588f60ff2879c223043543c64aa835d125543be24e84a10be5333e6678310a1db092c12385f4908b093412885f48327064c42250eb841e19e432849e9821627a451050e98be21c4a642c05f1909439e22f86c71469304624d8497175527a64f48c10a1cb430c02b89dd0be93a6e0958ff11d35438e12b86d8a1b300cc01a85f8a1af10444f050d3801a002c5ed50cd80fa01ec7b6851a9ab7356c4c950c38bf22cfc2f950bf8936125c2f950b58bea127c2fc5095892216ca846c69b0791062e0308545031541f682988dca0db0c4c6684b5d99a61a42569cd2316ba0d74569506980f201f41288b3f06220c240fe81030b41419e3398fc284b32884108820704b201d2830c165025d41761078d050ca9414e46b88db07b223527b2cf65129d413e09983a2a08324b47d18924887b10f40849019218201ca21ec07900f610f281fc9af0cd22672749c90d122a244c749890a940f017c02e86988ee31dc44b84835906a21cc4598a06905b20b443588ab140d1a5623f869497b700d401884ee85830b045ed503d84d206e410046059346266c2db86049fe33fc4187503383562282818c94b15b22482816c65f121d40860638e4490bb1da4668885d0cbe3dd280ec2690401404e13d835d057a0b5a805c1a51f3140164c5899513463a044cf46058c0a28f2311c4e709d213f47f5460b8c162684479862312c139c62918e710a3d0b361bf82cc97030af45c04fed833617727f5c08f0a453f9627384fd0a353f7611a8354960b02fc5824fc588fa0ff27dbc2311fb132966528b0c9bff181c6ff4fb588be14827d9c0a3016a025a6ddca1f00163ee46dd411d823a25c2506c69917c2283272dc05f00ba1a52426ce5b109928a65148394987701547228c3b1ad507a60f48656999f1f1410d47cb807a1f2c1f545e384f60af42f18bd88b07160c1c38798859723ac165891d199e09ec4504fb1870e36ea50fca1f0216286a6ddc109218201e42c18dbb087b118421e4a1f8d9a085450f84610cad3eb62c0813508be1b2c4f885231caa2f8418386529f530e143668d7c97b31d345ec4fa7864a3e843b44fa3a0a624aa08ec11d12f11d4e3a9875913613d967b2894c9f33080c0ff824703993e4e1748b428bc7178c4504f9193622fb43c04f8f927a300c7684c658e2e31943884c0386f6300a7c6c6731f49131623c84c49f1709b40cd8b6698a3142c25f8c50956312ec558409f813e1362193c6ab064d39867228e60877b1ec41de48c1871223024f5c58913d505560a681549e8700947a14a69804a29a2726c3391c992a7e36287df1c7a2a7c3ca858700ae17f4036824f0cae3e942398ecc8b8300942e04e9b82163a6a685c0251f152276685889c9cc3015473043bd8e620ef24fbc2df13ed07ce20981f293f30dbc4fc4f7d82863eca7b9c0251f51230636888c093d700944f5415580f20552664c741199128563258a149d431ecc7504add8b0a2b7261bc025186d166e2ce859a981f14046074a698eae29a279ec2e31e79279e30a89e69dd315f47744e9f8f663a7a5f4c02517d122e601288b895bf009456f4c75838a31d25e7c025179d2fd60128bf49c5700947154a1f8d9a287a102c57904091ba613686e89eab402c7394813804a204a798c5731e612c262848b0895c700945714cff804a33fa672c1c519c934be0128d2e979300945e44f21804a1d224e2c0251389340617d8d009d9701f47654baf8efe3e9a40bc793175d0f761ee8816957b08d455e4b6785e22d9a775c9ed12213b9e3398fb08c271c6455c84c08c1b18342f5460b9dce184c30588f69dcf259430688e89cd705fc5a24db1a0e60f9432a46f38ba21e7a09cc9911312262c09c8992823b1bcc4b740a99b62268a049c093023a02a26f6cdcb1bda156a6e5c47f1b9537b6096812707a9372e23b87189b531ff449d4da39cba262a6abcc15129d35465668914996342644d74bff84a607325f6c9ad0d4226c25f0c47f0d312e8e0058f9896af30544ab4af582ee00ca505c9391eea3eb24fbcf69208121d643a84e893b340fc499487589ce13f4384478f9d5e24523b8c9730d4e25e23a1c7950e861e623a2c0250e591d0e56a8bde8543429415087098a363b9c29144358f4a1e6204aca0310e90226044872f01290bf62ff874a812b082c04a82fd0c76016c384851b0936146c28f80250bfe10d4728805f17c21192384c2fd041618ec04a808900b615342a580250bfe2b544fb8ba285fb0224012805b0bfe1cc43ca87a520d2016c04487950ede082c31d834d004a17fc17e89f7178919064a882c5124d174603d8fec869b0e243cf419785b6231204ac08904160254397863c8187047c03140958112009402d85ff012a1e945ff409580b6025436686cb01121cc4061851f0a36191c0cb870885fb10d47b98e44832f065c59f80091c8a205415c878f0ef9065e75b81431cd1030e044805b004a17fc3b78bfe812b022402d87950f3e1dbc3b68da30a3e39cc4f98eb70ca2116482e90451415022604480950186009402d85ff0e6636a42ff8025032e3542061c0890e6617442e5863701860254105805b0bfe0bf40128ad517be1b5c6ee825104960d3411b8fd70a3613f457a42fd804a1e543d587430e8a13c46e98d491371072e03d80790dad065e3d58b1c831b141c06440c3812a))) (q (q (ReplayFast.packedGroup 6 0x1e944f491a70e62444a341c00921a50cf684d8683041e0cf47338a011f722aac5ed49e9864215f44f490d3021243fc0098e709f730e1c7dc800d17b546b622f86cb22b2148c0808a549adf1e7c6b78798a10744bc61dc7a9210501b665b86c5071601b24f8c29b070604d421e8c3a8ee7280c2ad44378d961e5422f89f121361dcc107865283d332dc36283870f2a01b422f90e7086e07a28d2c025135226b43048c609dcb2d9c0bb81cc905f1d1c7c1882f1dc9468649482c31221466e4908b6f1211465661b8966a32318847c15177a32215f48b6897517d245da8c8cff50e8d45b635d916ca3131e7c3cc86bb0f7945e64c58b99131145c63998912a2bb089410d513f837a3d4289cc0bb227d44c630f862111d1446e16289c4a1eb44c44cc4d9b8f2a366c03b81b70bfa125c866c76f0a35366e86690f521ad342e5e6915d13312f363108d9a90ab342c4cc861b12c91db600891a0864315f43b686cd069a21543ce8ca90f2a2f347c683212233440c279898b1242252c5118988a20725c44a3891d12de288e3018eac867724cc279893686431db442a86cd06420cec2be834d0f3a32a47c6879514462f368b886fb1f4921562be876d0d9a0cec88c476d86760c8403e857d234e1db4361879d069a21548ce857d00fa469c511d19b015121562be832106761db43618ca904a61e7403e91a700f246448848a4f081a3aac7c18bcd10aa186c4cd476d8afa01f4190833b00f2446c88c808922722f7c59f876d1e0e3b1c72f8c49144641fe03e910920fe01d2511cde7231a139c2868447172201023b6c321067615f488d9119049601f403c8b3f227202248d3876d12ea263c4d08929225e22044888a5111ee18447c1476d86420cec2be911b00fa469c8bc89ed14450cee2be8321067646548c486cd069a469439789b523561db48818f8309e213e427984e90172234a3b6c57d0d9a1e5403c807d0eda41128d5c94723533ab448e510380f2440c03a51a58afa0cec8ca86cd1d861e54127876d0ca14656190807d0afa46943a187a5234e46a44ba898f12a63e0c5c189b5059e46528d4c07d0afa0c848d391a50e861e947c189ed0e8e26d43998ca0a34f13c421c902709d2101488451a5864201e403e857d1d861b4412991912212293c274840d09e21cbc8d1d1211332467e4ba913191722592890cf831a1718548904321870a0c843618ca886430c841c2807900fa15f46548799167e09443de91310afa43e4685919f12ea24a4279912f0e662204488519f9a160c842be8385233e1e643de8a45123a0e4462b88ea9a17467c1c2857d0642406487c8a1f00f225b44c79193131a00945fe8d0b07fe3bba8cfc3850afa0c8487c8a1f12e232a43618a22905f0b0c4e143218afa01e403e833b233e468c1908f4b167e272415d8b8323490c868d1919f0afa0c8419d882f13722e0c4dc91a5939a263a8d1d19f0afa0c8487c882f131632845c151a1880a3bba8cfc57d064243e419d882f12e224144a38f0d12e946763a387331371466e5cc874712464666162894ca32f2d1c8cac7331221464e4c58609131d288e4c589a1134639644cf49bd858a26f2417c38508690cee3618a2286430cec12c8321105d4646008918d0bf9463e1628b82a31b0f7c72f4b019c264392529cd9314a62c028c5c93f148a24ea8c4c7a518052d0e15d8b431a65461e60a8932824b0f341e98f27036208d40928352a30b45e44ba518392e22e644b751819316183c4ae517f9f0645f6899896122f7186c4ca517993da25c28bbc73312dd3db63188f6ca2eb3e0c8b9ce3912c2187c4d0517180f201f48728cb6a2df1c0c1228650830306041e8516d8f521e528b5c747194245a45cc890a9de306f47785153a2a6148a8b4cb991fce23528b3c21b0915459601f81fca2c73c6c611507f871241fa8b0c2e9007e40f28afcf1b1f953ce61348f38a2bb187447b515b91f219a447b4aa993362aa44d1515980f6117c72f5119a2321e7a17ac2f503f53af68378ebd1189455e0ee81c6a2ab066c0fd5153892e0f7c7384a3185e228c2190c3850bdd096612c832088d7447c7c1446988d611a42c651519f06453c8378746a29f244430a890aa29b0104223514b89e21d1a821ce730a36147c22c80fd13ea410a8a4c61b1f05451e654879506fa1ef28a2c9a313da26b28a1ce730a3e105c0a18a4e9ee33dc44925141929e268c60a893aa27f0b8c159513d8c3e3e0a71cc6090c1e25920e5c1cb1c7144ee3078c22a2731ef43a1513784de066410151358c163e0a899c6030c1e257a608c609182144c6639848aa25f26d47c14d738d8635ca896c2cf184544ae137820304661c4a894c9a31732266a7b8cc05129d304630f89608de715f403e84150de63dc46085127882a17ca892c2bb0e8d448e79b8746a243187c4af511f935a18544cd511d84da0f2c0ed8236a2371b4476191198f2a0dec3de511791e20b1c4914dd78da2375a86bd0d7001930860ad8c20a22b1304389511393721d1a888c61b0c3a23a2887c1bb1ea144364cc891122173de447b51098e121194738805f1ca13db60dd85f68de71b3c3794c119cbe3db46088fd28b03160454e51078d92375a882cb971901440e2308e5ea2031b2432b50ff821243f61c390f6a1f70e1479550f9870a3b0a644c82f191143de03c8cce966f) (ReplayFast.packedGroup 6 0x125c20784911cbe146c29187091caa2cbc08086910e26177413a81ed03b20ad2086c0030afa008456a8ca901ba0de40548351235a0384044807b0642376c0b68a4f09ce3ba46a380bf055613c4228848f114a111c020810d0a3e395477d855b0d2e04ac0c9410d80823f6c40a810d0fe6064e38981ef053245aa0b6cad519520de41a891ad01c201ec2048497114a397c28d85230e12003c72a8efb1fb6040439a816d112a0b8c14c80eb03ba2fda070c07b082a1bcc2288ee881bb15f4010800315aa02a406e8a7313e64564080877281bb03742be802100062b543ca842b0f5202a40c98a4f09ce13c417e80e10a12023c0e8851e81c315f4010800315aa1e5421587a905fa02240c98ee908b6114427384f1149e037465483b70766229407080b91fa61ccc181819104050c0e305874a85fb15f40c984e709e2000c06e802115aa0c8458985f30e662ee417e4193800602a406e857d00422b543ca842b0f5232a41db83b9076601ec1908409092e105421c8089114a397c28d85230e12003c2928fdb039a064c075804514a220ba06ec57d0042000c56a879508561ea405480dd08be27cc72a8be10c9d03762be802100062b543ca842b0f52037427384f1225e0084001857d15aa1e5421587a901ba3ba422d845109ce13c45278ca9075a0ecc054807b06061424777808f1dc6003c28f8e5522a20a645b981a08607139c527850d017217f47e985f3036e190a06ec3c70041000e0548021064215f400189f107063d2c80c8de10d82126c24f851b0a46293c2738525020602fc278855b0a1a11ec897873313c6064c06e820b91b604d6409891081bb0e0c3a389ed05763ca45df88f2800702a4010857d000603743658ee7188d037600180a9004215f406e84e709e204d41b98ca91bc21b0424d851b03a31ccc292882f032725dc4b987ff12e904d62be800301ba139c278919c81c7189c2f940dd81520084190857d0812127c24b8415081e12446548c470a36148c1b9820b1caa2cbc08184350d221774389819104e9000e054802100061b2c22f8a73026a3eb451a810302160c1c03b89f51401000e054802100f615f400181d109ce13c406e8373195240648c186c11dde3a0206ec57d03a2139c2788a4f0152376c010807b06421cd44f08435001e032477780e301ba41ec0c984510a3611dc25186c11d01064e7208299194a064a0e8c003189a02a40108025064215f41ff8409093e125c20784911952311c28d852306e6082c72a8103060e10d42ad847f0e2609d439a818f02fa06a48819005226617a2001c0a90afa376c010807b0642378420a86cf0b02435c1b98a4f09ce311c21a800f192a05dc06485f30e6a038c06e81d105320c0c0014435864215f403b8a211caa086c2d38c891ccd02a639780a888572b542e88ca8815300842be8a270152117c21b8ee9078f102420a89e8815300842be8a27015226d41e38743219a125c77f43c78afa0f1c0548021144e26d47a5849f1dfd0f1e05480210afa289c03d8321078e2b543a18ba119510f1e054802100f615f41e3842b0812293c777808f1442148c3b7849b0fbd10ae2868622878f00841e3850910c90f1e2be8021144e27a4054c0211bc210543678a4f0e7215f4010841509ce13c42c087a50642448c20a84e7149e1b3c513807b017214246cd86430be50086190857d0d0600840548fb1086a0224289838b018e1e646b78aad149e13a439a8a93114a10ac15982b905ca0f1c0e4814f02ee03f468285dc8a2710d405480210afa0c8434187e5152626cc2be83210d06008421a87e50a260df461d91850e6620ba713d0af13452a4e7d880bd1bce293c8a18a93082d1f9621a80a9004215f419086830a260df461d87e51c4e26ce4d988cf09e6234a713c0210afa0c8434184350a260df484148a58a1a21d23f2cfb1017a379c5279143082e39545f088a48a2710d4010857d06421a0c0548fb11ade3d540a48a4f09d2105c2788de7224510d6010857d06421a0c0548cb70d8a052409f8145228e359452784e90a46147c28684590ab604ac7448e1b067a10e4022912501d50cf60db87e4815315f4190868300420cf421a8f550152052452784171bce13a4278838b06fa448a21ac72f0afa0084054851306421a0c4da8435018e3aa42744a5f817a3e1a21ac0a9004215f428989b5086a0c843418a5f1f0e379e05e8e2694bf02a4010857d0a2627a64da845588723e0a054c57d064200843418cb7153e1dbc75b40218afa0c843418021018e3ee44f491a7224a0aca010c57d06421a0c7dc8e710f3232a401086d70f5227a48d3919d01523e0c3018a0b133500862be83210d063ee47388ca92312115414d8e01106e2ab4010842288ab15f419086831f7239c48c48a951bce32a44f484551cb23ba452f84e720a202f40a191090a1a147c00986291caa1a542fc844722ae177272cc45513d215f48d383210d063ee4738918922ee2a5420687331ed6466c84d8e59110224a284dc881124d396672c919488ab27a42be91a706421a0c7dc8e71231245dc54a8e81081a3ba452f813d017a050c884851f08aa156c096812b0e8e454415d8d2505320f2c0ec8a469d0344844d6898f134e3a044cc4fb9829205148a98a4e9ce315f4190868319520aa436b8e711c0220dc5278c7d1d8e386a738c57d0f32)) (q (ReplayFast.packedGroup 6 0x101422284e30a120bc406c8c8d02c210d206cc2f1014e03642d3460b8062063c1b48e45081211142498bc08bd302f405c80b5089218e431b85ff0a120bc401f85e902ce03640b0860b1c8a10d41f68031031e0da2311c6e900c5182e5e2856c8bd3112431b8fbf016a02f431c85ff0a120bc401f8c8d014e169c1f69077031e0da47228bc5023a11d42b885e880b7000c02d45e98972111459585ac8adb047423ad0c50271112605e8509089215b423a84091c8911d6284856d04ce2d9c0c780b9080a13945ed4449816a1424178803f014e03642c1907708ea101422445838026063c3998b07001610245cf4475a0ee0fb40d8806304da160a05ac50905e200fc318859f016a3914205844b092a2a6a05ac63105e200fc2108509016a05240ad8073191a101c053844b089211d42d3c1b11bca018a2cfc1bb04ce08022c1c58104020f2c15781cc8b0301f403c82670402015c1e5456d85e200fc646844b0892058423a843583622c9c031442b831e06d40ff4351816a056c661434d990206f45cb4303892a12842d942fd8172386c2fe42ab89d202f434142a1922e2b3447e422ba18a25d2083c99301c343144bc406d9d5a255a001c0e1000615b40368c17020d07b633c8a790e21041e070806d000615b460f80030ada2a4412c86830292051408341d185762732083ca8b149e148c28284fc80db0384036845f020e000c2b682a0820f117c36580030ada28d46f48523204a32ca036c0e100da041a0c6c00d174501b6001856d031a01b40e880c70d0507a6722805514a50636366834c80db32dc1c4806c820f000c3d187ab0f4e0384083818d086a000c3d387ab0f46041c2b6808903a21c2423081e91256246448b8925062e182452f8e450d9a32a41ab8057049207b45e841e9800615b43d387ab0f46041c04481d10e1211840f4894f0c12297c72286cd1952015c124901b11ce07b64e682bb13723cdc10081fb0172063c01741e983a202c401282c51736000c3d387ab0f46041c16289cd12750746001856d1516293c282859f1ce6105a0c6c0e100061e9c3d587a3020e10d407080030ada36dc0c6891d186e246a0c6c0030f4e1eac3d181070ada36dc0c682ab128d0636001856d1b6e074413f818c83a30b14362802503a2317475681a90bfe17d20e8c0030ada36dc0c6d023180904d65708a84820f000c2b68a1f03d236ec7d8800d0012023400a860910750386001856d01c2041c09a8ad50f2904d60708135000615b45488fb90d05041e0708135000615b42c1810715221e5434189dd2052126c52785071fd5013e3328667009d041e1c1879881c307b409a80030ada1e9c3d581d1031a269c115830312a2000c2b68db701c23f343418c051f72050c0838927149e31f470d422b80061e9c4d381d10f5615b408581090d0616041a882fc831b04d40c6822a8607072c3418a810b4d0aae61b89448457074400187ab0f4e15b4181808903961a0c56a842b1952380c2d384f10a0a167c02190a5092e293c15582af045644d22d3c0030ada219443a430383a2000c3d5856d01c21a0c7dc8143020e2a2c52784f10a0e386c63e9122831b074400187ab0f4e07b409a856d021604243418351031a125c85285250606000c2b6813503a20424341810b06a2063424b90a50a4a07b43a787a70ec2169c8cb900886a3000c2b683508b4f000c0c68497185a42922c0c4151bc20e0c0c6457d91ce0b7446545138e66248a181c7ff12a507b609a80030ada07b454887951f721a0c4ee849b20522b5452785230a0e0e0c04741ed826a000c2b687a70f561e8c4bb89ad0606268c30481d103962eb40f6842b1c0610de46e83b389f23e0a0f6c0030ada07b41a8c3831e96126c24f8d1921490c0e00187a70f4626b4181897686430b6456f4135800615b409a8259a0222a42105c20b12e907ce368879483a3000c2b6851f22a6167c273413580061e8c3d587a700f215b40f98e0307120d3476182551d8e074483f918d09ce13c412c897511b644bc399813484b30964001856d1502139a12cc0030ada139c278914483a307cc0018e030f561e9c0e8821d92ea254c5e488da83a3000c3d387a303e615b41c48ec3069a09544e482bb043a074412c421d86a226b20f9c0030f461eac3d3821d064207cc21a83b305f910d60128003127e254c494827f058a2e3460280b1078f13c454543b3804a19748a0860917fa2a041ff90268327064c48e41f380f201f4001856d03e6442454584f10a0e448a190c92b12aa26b4162832106a327344d1432192ee000c181c56d1b6e465210ec0030f561e9c2b690f9043a269c17ec64104b327344cf421d80061e9c3d587a30ada43e403c8385203206341ff8ca90d3608744d085bb04b217fc4da86111c7223dc3998975070a32a412589111026236c01f906884b300942f2421d80061e9c3d587a30ada43e40e881ed9256268c4aa8a2513590636001856d149e063427341d1800615b43ff8ce30a4a0c4c12c419393763ab20b6c975223625ba086c6111e4103760ad8a3a81531b0c6884021906e1002001c3210afa0084054800315aa32a406e835106f246b40708089021a05b45278ee91a8e02fc1578451091e116c7e988a5032605f410e82230d121c4a0c9c5db032245320b6c57d15aa32a41bc91ad01c2022403d83210812) (ReplayFast.packedGroup 6 0xbac14c8f0f016a0f541e58bb7178a093c36386571d9e0dcc3da81df093a16b45e5c4f12345077e2f981df0bf9093e127910100292f160a28fb2976f3c3c0398e1b07c1093e767824f176b0dc400a4bad986e25a20cec05f00ba0d0c053819d0d3103961e580e503f107960dd81e5184200520f8c1f107a92e8e2fa90b50db12e8646f82c912592e6e4948b8d8592236a549ccc515252dce27784e9081a1432594ccf50f012c9e30a898295f305346274ad59a3e2a4e803874680ef18bc13981fa80eb3da413c407380e601dc03a80148b53191c2f9456d828a0f2a036c56d0ce6267403685a88adb1acc317856d0e1e01b43278d651b2d15b60368993150e24b42b687af12ae0b1441dcb8312f115b603687b90ada19cc4ce85a9932638542d1c85112d115b6317827302b201b435987130be612446b284c082b31acc33b871308da193a036c62f0d6601b42d481590cee12f4389415980da1eb42d489b10c5e22142d186590cf215b4543892d0f66255c162862f1ba216a444281b70b4627d438086b30be6324c0ac81b715a91c3607e85208b471acc38985a30b3212dc00a9043107516a63d9870d0e062a4c2ce85a904d218bc359864f217e005409e84e895271acc31785f504de1acc549806304d22a1c4968957058a06dc327847115ab1d1c2788d130b592a4e137862f0d66017c56a8a930c9d2b5613480151716017c317883a80db18bc036826915aa2bd657b801495ab1acc3178ad50be915b62928fd70ad92b8633b84bd0e1d2b56543806d04e609a4137862f036e24b44ab8c050d662b54327870f08da2a4a56ac4f113ea1c140ac8d130b6501b631786b30e22336438b84b7110a005403686790d66195c549ca931ac501b631786b30e2e12dc38889f5097e19cc4ce8885002a25a433c8cd9150e24b42fa81590c3606dc036807904322b36793837107a12a4e7648ecc9523059c2858a30950f06f43178dd095031afc35e801494f3344c2774a778f6220cc1e74a5f8816343252cc62f038d1fae29487ea94a71eac6ba4a519eda005217ad16505e9293e111827694770b8c6a14a2f8c4a308a512c6bb1ac9287e3d385730f350af6285803f057900d6202803482830e241c58ef10029048e01f8d49017e2f2c0a08122942305346f349f7a27e22940de89c713ba052415a48518c36160a2c3c5870b0a0052408c6591cf9200e014802b17d6213a121c78104861e123c4c2f114ed1e1e00a8577182d1cde1c5801489ab17443cb84a10f310cb61f388cc851b1e2438d878684b315cc12c42898c3a2ed2110c28d0512045c110832c88d311a426b400980aa002402a8746857b12fc31c844a802b015400a41e984e618e4647418d857a1372046c4d5051901fe15d89c480ab13c40058a10805f12fc22240158e8e00240f4807e80133e0c2ff82bb001a002c004802f00aa005404689ed0c22063452c8802802b17fc15d800d001600240178e4500aa27dc401873703fe00544088d93058629b442849f7801a002c0048d2f058e364c4fb885083d3003400580090e8e301416c82cf03d22142500c05d041e3bca2c1c4fb1f0502e62828a86806b142401f82ef017a02e42c1803493e725e429b89b093e302f405c8b37006127a6272814b2185171627390ef2186052c2754185830a17124f1c527176d269e76e85f8915b35dc6b280bd1a5922964e38413037a18ac85a913f1d8e436463e8ec5204105a62d585b3024e05a2426c3f91099228e4518003117d21d63a88865925a000c48f483b9ac61acc766864e902b252c40a8920905f2b5c495481588362b623f2c30f061205143e947df86ae0c243ebcd831a0241323b9cd2312551dbe67e89b08e9725f44c2865f13011d0e6fe84db12ce0f9c4cd4739923e0d744a446f792aa14b44a346f3a1da2ca2374c73f0f05197676c8f908c831f146a7830a8c1722b482687828b4f1d543ab89808adb3b643b2455799b626144c8852712ed138e6a482b5056615d42b8805688cb0b0c224c61b1ead10be85f846486a32a8c4e3837713b9089620383ef088d069601f82f10b3e02d4139873716ce01540ad81a500ba08cc1128231033644741ea8cf7029203ac0568edb06a217c4217912a86a3111c37b8d0c834b00fc05a827305e21cdc5b381b70892056c59d859f00c606941a88af5080e0fbc22384e301ba0f540a4812901d5138e37b8b1286a30bc405083508893017c03084bb034a0fcc34890e9088d02d628480b481b30bc401f8ee5040102d605a82f1007e03c451880a302b6112427180d909da101451744e3889202d457c44498e6202d401f8b1b089234ac2ff86370c7218c42c2856c889302d4518815b007e0bc407880a301b2412405a84ea81b3063c1b4800a816b1cc406c84e3017a02e405a844900b614242d3810f017e0bc401f85570c16099c12981f90dd2063c031803107da115c64d460b9c8a0e5c204832f061e083c10b806300620fb43eb455786f62f1472244e381b2142422480b50c6e02f405c86390bfe0bc401f868f09c600c4305818f1f8e3efc1a783691c8a2f1408e8557094615c423a45e98b0a139a271c5090b4e02fc05a844900b618dc01f8013080a138c22283ed0362018c0cc86e9087e07322d3c2f1014e058464644e39f8e0f84236848f08cd036605e80b90a120bc401f85e90c16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x296c33f867b14423a440398abd1d353a46510845f0a4604840858063117a01ca744c1670a1616b257dc0150d8e01c2395c50515f5136639584f309b12ee6158824719152c4e23f83cf079a049c11780628c0f2ee458944e384923d6a15fc0bf09c507564d687511daa000c4c141ab83560afc30381d49d0314b44ba4e71935e39b60129098968b061c5a241f7882607da733c14d21c935ee4c58d7b1325397e480835d1229396620985f283e71e6454e81f31cab0e1c00a4ddf9a06377c4d44e4580f6057c2ba8efc9c733d944aa4e2b827e3bf270dd07d11bd381e4bc89710e7a40526ffc5851d2d377e3ad89849bb71b2c36680148b4f169c3c04bb39bbe2eca6ddc54f106527664ec89789b6b09ec15f90329b07360c4754d9d8abe21e26cdc07b00f21b726c9ce07101202a439b4d8390e224ca6bac8e504fa23826a7c94906b624d204bc09700e520264048baf0551352e3cb814d0f29351e1be83d0818304841854031818200c2696cf33127a1d7c4c04d2387f6110a68cc255048e1c42686c4a103ed34263cc837d002934060b387b307a931d644a80bf18da31d267ec47f046627d4348869699c702a46454bc584d60dec1e940b7816e238416a88c31a6634c415d8025178a23943fe8cc586f2350a5e2cd311a660db415d88e105aa350c46148f58e260f0c387457791ea197c478429788fe2af45e240b7804a238469982bb1a620b542bb87b111f21ecc47b87ab11f604644728cc51186059c67b831306623c9c1998c6d1e820ac405b8297021e33f467188f499fb33f41588015167e35f267ecfd721110a5e188817b049a072466782970cb2334267bc3cb1a96336e7a282b08aef230c0b388e1004a15dc66283d3079e08b47a28025056233161bc836d11f632ce08c88e48aef230c0b38577194e32cc4754cc38d823d2a653cca7141d32ce46181670aee149447088f919660f3c1b68c0711c932ce47c88c302ce1cec6598015096e15dc0128abd19860d5c1bc83a911f642347ce4cc3862623e4461816719860f4a659c8c30aee059c1bb8cb3079e0f4c47c8313198708b47eb8ef48aef059c39d8577198600541bb80bb079e0f4c1168cc50a16011407581291e820d4a662c167169a3d4a661c167096e141c2da457782ce1cec0128cb3002a12dc2da85b109e215ac2bb84a111da23ec3ab8eb514ee1a2c57e8e9e994f0d1c6534cb382ce0ddc53b854f097a3a442d8473b84d61cea645cb1d040a322a654c167194b142c2da432d865a233a4d3c9a70be5326e3d8877c991715dc00a4c898b0e1e62640c2750e2531165bf891c814b02940394429885239b25d7c577175d2f0e1e783d5049209da5d7c57900292de60a5801496af18bc0de8b57057217d40638a8096af2d5c5d78bc305ca255c15d8915150e06f431783570bf217d485a90e518f2250c3ae827d062a2de4145817f0132403c622817c978706f43179104975f06f431782e1172e09e25abc62f037a104c2fc4b4185d22d0235cc6b70d720052509cec90fc11fc609f813d05710bd631c82f4876319cc4fa86750cb21a6c35c86490d6e1acc37586ef0c8e1ad400a8145027e32245ab83b11336268c5098baf027e0f541ab899b134624ac4898bc311f20bc446e8e2b0166180c43d88bb022a1fc44bb4a138b6e24ac187838f158e37fc47c43b18d6a1acc33a86470d721adc00a8c8916ae3e7c09f81450dde1bac324865906ae0ec44d2892d19020aec645838f128609fc64a8ac7142623ea64acd511285322e33a86b90c921ad435b8015028a191c644830e99030f545d743b18d6a1acc33a86b90d6e00545ab83b0975f0c3c1c743b18d361d347cf83b096af00941ab869b07022ebc5ab838119ae1a6c1ab878312852d5e1c083570cb21a6c1bb8baf16ae0e0466b869b07612ebe4d88ff3175e3202644c69b0cb20d5c1898abd1f2a3b64012876719031e0c4d84c5d8d8e322a231c6510cae11cc2314c4f8f2a1e5c62c8c47829a0052616c2e51549307e1bf8d08982f01ec03e839297b725944b3895f07b225825e8c30f061205141ca4bcb870e0e1400a4bc5861627ec0908062858309ec1604a219ce62884039465d8cba268a357c217061d0d96357836513bd2d4e3d98b52976f0df41bd8014964f070468b85f493d3104c2d4c4e70ae207de27589e909cd079646d84f912e903264d98dd303ca13c427584e7029615c42b981f7002a03240f58d9d0bfe18b436490e31a7e42ca0fbcdd303ee18c427881e509d6031469290da852f36d43278e3f08a600520fbc4f103ca17120f7c62903d743bc86141e5881a374a0efcb2712f906762398ecd0b5104464ae855f12d103964ce89890abe25f2019c2eb0222028c019819d00e606dc0c7817d0c9217d42ff841504263aa405e815b09d203cc0a681f701c9067620980338222028c05a8731033a34147e281df0d8e17f40db8c910065077e17581df0be617f42ff81bb03d6079400a8ea919ed077e08880b50e6206746828fc50c8e1924051829707c201cc0db817c82230bac14c81ef02b604440ef82fd8d8e093e3648014822307bc0ad816705d61cc40ce843508e63be420a8f0f05d6005412786c904ce06ec8808215079a1ed400181111c360bf404b41ef85d61cc40ce843508f211cc14c8d051df22f8405a8fc5176e07bc5e580f4976f) (q (ReplayFast.packedGroup 6 0x308c40986111192239417482be9a1b3434223857309ce13a472787ab0f4e24bc49f86091d8a245c6a488c91ddf0b6c4e64ec58f563ab44974447888e3b14690c2c51a4224ba686c4f10a0a14242238801119132265db8c88953739742238eef127e3bc44f2ca9b081a34344f24ef18a122324164832a9ddf39742238937115a232427f88009cbb103472e4d2185360b0c1648d2111fe02d44644edb9a5e3b6c47f4eed837a2d7c1728b969dd342a44a04ee5881a4152771c917057e111a76ec16705ce0f4a768cbb70f313a5e31c8c549a5b13e43a34d138c3e308a56dc933126224ec3aec60f1ead12362a0848d0cf71d746964541928204640018bd6891b123449787310e5e23fc49c82cf15b6308a246c48d0f6215044a18cf50a8e42243be8833068e11640be90731da115063d88645040a3a5a246cd130a82250c67a867b12722b6c499848d179e380c4644d138cf624e448b8d130cea271449f4adb8bfe1854301861b127e24ec49887ad0cea2b6a689c2c3091b1cc447f439d891a08f43ea436b89ee468a195c747139a0dac49d4287912a1d040dc8d12822f045c1ce828706553b6e39989391d9f18747c14acb84e61ea41bc8aad0d7e2b2c09e8f6e8d7f0de417283cc801309cc25f863903d21c6433a86850d1a20fc4e58b5302ca12846b683d104ae00221b5c33b1b6e24cc27c88c91aee0cec2b98943081a24cc27c88c91d8e07bc49c857100aa02fc48b836b0d7e24fc30a8c231d5a0b0c690892f016a23fa1b5c0bf081a3db44728d2106d53b1e2ba80bd0171398604c8096990f31bc49c4c7b84f206f43178b96888f24cc6438937122e13cc763844718f624ec7308733173224e2730c4f31cc131ee22384f318f639867f388fe98f706f41708279172e17fc86244479d9e23243b08285088e1cd22ebc62b1da9111e27987471f060b3c2ff892f18da3b5449d918b0c1e09cc4988b6722c200fc2eb85db1cc212d463d84469dab0d445af4ecf91920ba427988ff0e6624e47c18b990bfe3b261a6893a9d8f24dc4728ec705a623fc39989390c3a4312763cb83126d321e49b891712821cbc3988933127223fc2798c871d8e239430e8eec8ebb000c3ae4ec7927e2504499893709e61cc447f872f12723b14167892f16ea2e6449d4ec5926e3b0e5c189329d830ba475ac5090245321e4a08933126e1cbc86389388a831e8c2a08c871d372ebc3cc4e979f1e1b2c5764a7185a62b7a52bca570c5e29c426a8e669d23248c30a89289ce71eac6544e5f82be16c272ec5050b5103e607c80968e83141c6a445e38e82178a42ecf8910b92136001884c8123000c04841cb828e072a70bc0032171108e14d84229c0f13dc7c143658eb20d926a0c6111a812d0e5a189b89b47092c8b74cb1820a43da64ac6b314a9042e0018f9a81ff1b14327407381fe01ca07cc0f900e504160828072818b031403940a1814201ca051c0a300e502b6085807280230044056410f8022043a089c0110225003e007810e991723b429688ea987b1bdc4a44bed881214242764b5b92e227344ba4afb9026235a509c19103f207ec31b80428cff05442d6467d939a308c30888f6874f19ec33989ad134618241d3843792aa10dc611465d8ae61ef221bc2cf22e10a9601282a4874f19cc33d89ad134618247e7867b0ce6268c005867f1a0a19f41d387ab0ce619ec4bb89ad0c1210dc339867b12ee26b430491950cf634140b280250ce61974611892b058645c232ec50717aa02fc79e8f41007e3fe21d3c977135a268c0128a131db22bec4f684f911ba284c4d881650a0e0e9c2d7855d0cb90e9e1ab8abd024204ac1e883cf16b60bc481b8277042a0e9a57dcbed13be26c2509cddd1832385a4e9c7ab190e322a3c3c03f13a51d4e87889b08dc7397c47e4541990e0e2c3c344e387aa138c1e7400b8e66002a1d7c9f3132507068838afa8017000c33d800b0cb2070448a89131212397448241c18006002c33d867303821dac1d7899112ee15042798e9b0dc6204c46e46e385d227da1d7c003001619ec3b581190cb242720e0c0030cf619cc005876b0cfa19640e083af136627b446b8fe712190ebe32c83af12e2268c6d189a4875f182408387530c121ed401281190cb2284c61e83570dc60bc43fe83af1c0d284e84287668dc71964092825b0dc51d4e3048fce8b97262c67f88d683833f7c4d6417d9fae284a005c67f1fae341485285690016147c2308101820201ca08cc75319ae2502005c1c10cfe3f5c3b580031a0a19f433d86730cb242942b490891d92192c28f800b02363b043db817d0231105e0c89064823315a428f80130006009439981bf011e141c7f284e70b5a12942198f7d05e215046588c950232239449d86a11e59046608c88fd11c2406c48641bf89d213bc282841682fb06fc2eb817c838339cc748845f0c8e3a5c00581c10b9617d274bce910cfe3b22748c67f1fae4292739c67f1fae3a440398e7315e6118488085cb10893a4633f8fd71a0a0404710c5690a3d1dae74885691d2e000c33d8e911a0a19643b581031c4205341898ff119a329cc00a476b8ece33443b589f313a13a5e399867b1d2234144c889771d2e244a74dcb6f12553a5e0818881125629cc0818c1f002a33b41c0812d0622192c3864e919a0a040c74886af025a147a748cd050206) (ReplayFast.packedGroup 6 0xb247ad81a51df5039676f8b090ec2331c3e0893d0aee1dcc42887471f063eac15d84b105921d3c07285f100ed3b7e3378f808df3057c3d986f9097a2b323e0c66f0f823e045844ec98af23e6a3e0c66f198e19643b08edf0f821dbc3d48e4b09621d1a3e0c7610f821d2c76f85890e8e24f403d866f0ec215dc3b98cc70cb212c416482731df61c4c0d28d97098211dc3f047c19dbe19bc3b08cc70cb21d1c25882730f8124f649e8015198e19bc57b493d998e2a0432c866f1c5a2c2476f87611d921dbc49e874b04d61f0638984a50f813b7e66384fb1aca3d6a764c7a91d923e2249ec66f127a1d84001876f1eb63b7c6638a85950217cc20a8cba927b15dc32c8cc70cde000c49e865f0ec21dcc3b783631502009420685f703523dac2588a849ed72a041398f6d0e2634f625a8014927b331c337893d06de2bd249ec659198e19bc7168a81127a0c2c79388f50976365c23b8520927b2a0472c80ad15ee2cda337ccc70ec218bc25890da8cbf24f432f89388ccb19bc3328996952b127424b851a8aef34f466387611f8a15dc3b78003143e1d2c58485291ed62a547a5889c9ed70a6c4608adc8aef3f147b580c7057206f42bb8f91018e0acc15d8dc69ed73f147e98f91198e339415c82b11ed60aec3178dc70aed3f167e984150ec23f7c00a838b0ede3f147e98761082a3f7c00a814d1fca06f425880c7229613a27f2cd3d0be93f7e69e8761038a0e243b785f51f8b331c3178fc49f7f2eac72c80c51f7d3f4e3b08cc71a7a3f1c2588577145e3e427e3c62f037a17da7e2cf911dbf1d8476f4d3d998e2a040638d3d161215d42778761198e1aec3b78a81018e1a6c2f8880b057134f63b08cc70d761dbc54080c71f2234f485b8fc51e662a6476fc5770962371a69ecf910ec213ec6638a81018e1aec3b78edf1a7a15da7e2cf9109f642027dfc5f7038a29e252fc6bd14bd3e467ad8cc70c5a10345d48fbf018e3e427dfc7611dc2103425884eb1ed214145c18b089f7344cc8bd442d8f5210b27d9c57f0af600527d8c0030dba127c2bd84ee9f5b1c4455c86dc9f3f265432f899e9f2b1d847c7c4b122c52ef62ff8bbd1e3538b63d98a811c5a3e227c0ccc70cb21ecc7c084151f123e3c2068f5b1f2a1d847b58773017a3bec28088009f2b1d846638f9b0ede13a427885071df63e5461f8a650e693e6e1be8a949f2b1d843b982c909113e0632c8cc71f1e13bc6db84e71eb6141c7c080c717523e465408e5901893e3e3d985710aea3e227c0cefb198e19647c087b3029615c47c44f81998e19643d98f810d7a38b27c0c7610ee6331c32c8f811f132a0400a826b0e213e061648f6909ee331c3b08149152a12243b74f6b882610540638b37018901de0c7807696930ba45a44f4589ee1d1a0f5c4eb09ce02f40f54f2d88ee1302072ccc70c5e3bec4f884130ec20aec5a48773058a3eac4a680a302b6025c077814520b2051c0828507152a24e43b780e510f132ee442801493e3104c20a89f08e9f3bec2ff8cc70e9e02f45408e590bee06dc256474f8ec21dcc2ff8cc70cb20b143a7894d0ede1ea435d8e4a8e9f1d843b985ff0e9e1574277474f8e7e265c3a78cbb0f013936139871296133e044c444b19c9a15dc16387731e5a3dac51d8e4d1e5a15dc16387731e8a12c405f8c3f09d635dc2788f5b0c4a3e0a258cf6b1c9a15dc16387731e8a3cb415d865b0cb23c6c7a984b10f662c2422a44b1912a28ec5fb81771ea602fc7c4827107520a640538b0900c618fc2588c9d0e1d3e2655c86d517da18fa7c0c65f13193df678d8f829edf142c5a64f6b9c9a15dc1698f329ed325cc32f896e9eb7258c32f895e9c9b23e472682d31225393647c8e4d058e1dca726cf450cb6392472687b31f9d39367968f451c9a3d4a7aac37506ee00527a9cf69147539367aa8f530cb63cb472486591eb622545f681a9094239347c04f5b817e3cb27aacf2d116a3d127a9c967008a3cb47a2899b1b8221444c84f459e8a23e416c89549e8b15dc7a282d912993d162bb865f05b22542796cf2d1df60b742bb4f33a05a242a796c8f905ba237277dc8d90cbe2352771c7b303620f3c1e6816504e2018a76dcbaf0f353b263d486bb0e1e124c8b64e4d8c5a12d43874aa592f22e0c4c949ef9c9a0b7c1b68aa513de3b167628143001d3b1684b8143021d351e20a84e69a43057c6a34d0d9c5240ac5d74b6f84de2dc249fcb9705611bf62838ef085af1bf416b893e953718ac02d42d785ae24c449984f71f063b6c3a385ff0c1e239415d8ec8927f23fc16b8931126613dc5b789168dfb0b5c498893309ee1ccc8a48938891b141c4e74137858609ec09b44478d6637440f68594865718bc1398e4b0e261ecc6cb4241804a090216bc2d70bfe308c7c182bb1a4213c449984f91dc62322004c77900110b5e2238a9b1276343424685050dfa0b5c497832b144624e2195c943125e1ccc80988fe85af1bf414d8a9b12763b1439988ff1cea24cc6908505091a34344a182d71846204c19583570c22232449f88e51deb059c3d987889de7180c55a4ec5953624ec68686fd1272180c6908ef28dfb141454d893b1d8a0aec77188c90dfa1ccc49c89330c060eca762ca9b1276245c76289390c063434779cab512853b162828a9b12761ccc4998ec511fd3bc617382be9d8b))) (q (q (ReplayFast.packedGroup 6 0x148a0ecc72f0e66000c84589151dbe173413982bb15363fa416a88df18da0ee477d8ded13261ae47d081d918e62cd415a89f31eaa205c24d870883b3000c39989151dbe2a6c1dc82bb05aa237c397908b1fd231b42e68efb1aba17740c88b3f0942126c24f852313c2040484b81d905653bee1398fd70f6645547258ab9167d17361dc80030e66245416a88df1fd2422c76f8a9b0e5e0aec0838fd70b9a3fb21dcc0030e5e19640058fa103bb30744d841d980061ccc48a8edf0576066c0ec81dd1fae018c07581070772372a76fc2d311f53b564968e55858e23ea2e6c5cd1c06357623d8003020e156c139812d024e0f2c7aa80bf17aa15ec6ae8b2e9c57189c02d49f3800626c44bc89f3168e255c14284f3218a2e0c6978cff0bfe3fa447d88df06da008c1398309134a180c307899d12d245845b38f8b0322086a6a5c1091431313e7739067002a0dc4676843c820f26bc6278615020d336e1b79073198f11644134c4f933a1e0c4d7899312f243145c18a450bfe18844d288fb0e663b547f4478392ae2f643c18747059e3d3a3c1cbd90f06255a5ecc99309e625e25dec61f0b051c3609681290e1a118404b4b71a166429c1594b178a0e054a587c2310252018a54ac2e50e520acc7d98f55152a13ba1f9c4b907e6113207cce9d01f12c260af8acc960f05140074aed9a2e1b6a3f2c3090fca2f4412985f495cf0c241c0837f002929760a082789457028c04b489d8f2e3a143ca481b936a308a3fbc0bf1a86391c10b841d17da3c2424c86568fdf1acc32847cb814a025a3e0c5bf1a36180c03689a48f070e647c18b99180a3dcc30a89a5125a2d5c4d747738ee63fc428f8521093200523b9c10914551dbe03e8b0e8e9f0de41738167045b3b741e7822d19b50dae20c836a8e970d7c3558782849f430454490e70212093a333c8451d1e1c4a332cd770a1202f40f784e68cbf1e543cb83850b0d07ce3d181f28be32ebc068459d918a24045e489048b272c1414345778ae6139c84a8efc89bf01ec71544d984ae407a258c7970f2a0e145d7442b95da352c68880148807057c00a427782be0f3c1e9834104ed0fae7958e9a83e707cc87d8bae81cb2444485866910361dfc74988e10c3200943fe80e5156a3ff46c08f2881cb238430c8045156a3ff46e08f2881a339543cc404f81ca1d847c784b1161217c4068804f0ec20fac3b780030e9612c4584852908060e0c44e4403809e42dc3b0842a81a3137c02790b70ec20fac3b780030e9612c458485291bbe2d1c79984d91df603447ad8cc7080610ae602877288070bbc01f863922c210ac89c8015056612d480684030895137e2588b0909b23bec06885091eb513660278bf5216d12c60688f5b009e42dc7b484d90a1612c226cc76107d61dbc66380d11eb618e43d384bf18aa2ebc32c870f0d8200547b4804f216e16cc0ae84b197923bea1f5c0d11eb6039466387611f1e18e47b484b1009e42dc5e48efb004a0394626876107d60ba417787731e662f64265c4d103190fae0688f5b198e3da425884f3161212fc278804f216e2f2477d803f089a314420283fb00c2017c32c80e50efe0fac02a8f33099603c40798bbb0b3a1d0480544cb9ed212c4278804f216e2f2477d874d0ec202fc809877280ab1014204803f09e200d407880f3014605740c78b0700a912c602790b71ed22f2477d80d11eb6039466387611f061d1c60285ff1e360aec16787731e663ad401f842b097e142c628844d07b6028c80680f089530ba409143eb89e21c3c38c844b1b36127c125805482a715d458b40d18e9e10642bb409b86c2413a027c65f09622c240278f5b2266160a027c0e50cbe29743018f1b09622c240278b7117063da2027c0e514ba3c6c2ff865f198e0b945de874717aa45a4799804f1eaa40ec7af9020809f3bec32f8a5d0c06265c66380e51e3609cc30885ff0f823dfc3b0841909622c2401286650cb201f424184b50e263da47ba804f02a6026c6fe84d909be1d2c26587cb1f6202c4068404f8962197c52e86031eea3da44cb88ab0f823dfc20c8b0915ce199402787ef0952033401284d909be132c1f544a98832199466386df15ce197c52e8603132e199c45587c30fee12a42588f750b262c225eac509007e45845ea815b1a9234ac00a4bbd896217c45844a5d896229745844b71952602d47d547c1998e1ea42588b0901ca19643e08bbd14bb43147b447c1998e1f043d484b51da11f0666387a901ca19642c3826b0d861c4431c8f948f271ecc139866e896303943b08f8f198e1ecc32f865904e619bc7ad9133096119be25f8b70896312c477d85011f05197e0728f9e89633da40b38cc70f66039432c866f096217fc78d8bbd0f12392c24a82570f261b72258c66f02ce331c3d986590ec215a43a5865f097e142c686876f1c0a2ad418982bb14ba12c2337ccc70f6603948388f5b1f72381a32fcf5b09ee15de0728fb91f0503960728cc70cde1d843e0876f0d7615dc3b990b716120b1486d865e95a71e9c62c893d975e1e5232fccc70f4e1964388870f04b612dc6948c4f0cbd1f060728577216e1d843b98c0501ca15dc569843b0d36331c6b28f5b0e9f13dc7b4466f81ca42dc3b085770ee617c460240e59dbe2c2407285f189e63da2072c761198e24f403d866f0aee1dcc3a380e50962) (ReplayFast.packedGroup 6 0x62c03f82131c2200c417583f903ba041c1a1829120e611640d882992122029403141dd83ba00c2109c03100fe062c10981dd80da1ccc4d2899d0c060772109c18f020e084c84482088427084c1a0817c842705f41368b208413411468b8290806301fc0c583f911f60c1c4d781070c42212448a80310c9e194422c845f042606c4104405382fe279a018c031060e01fc0c5810711f626bc3108849122a422436d824b04a20fe470b84590362014c11b8d170661014e47d8307135e188442489151e9a05fc0188307135e26942db89e6806301fc0c588fb060e041c5c580310d9200542b7851f028605144d78621109224545328053125908261a1829104120cc21a1d0590d39084e6b8817d042500c601888fb060e26bc3108849122a041c3998b350c8500c603f8651171623ec18389af0c42212448a818b07f217d4422817b002a071c75b803114c90cc603180a502024182183c8fb00fe02444a18025060e1acc3288331122a1ff442487b30bfe111a198c1dd0e66346a183c8fb134a18440ee418b811226740c587c103bb07747c1429782be169435c8f9c84530bb468041dd92f2042c27984f709f2264c4b4908711bd062e044899d135e041c4e28be909e225e408581dc80ff062c32c8c1d00fd077627b84f912d2237c6a48b35125a016c72a407f8cb202444a18d5100fe27d4005899d0f820774323845f04520a444fd9042845325e41a1826b218a308c4c982bb0f6632aa0eec07f001626743e089fb0a3501fe0838e2100161d84083807f0d321164852407f81220774005899d135e041c03f822f06823be47ed815f0ad90776005899d135e1854083891510b2308a048c0910cb2062c0ee821506de32e418441dd812208a40ee8297104e288422c86770a42041c57980ac83bb08a4048865903161d841b8829108be0cc432b8301060e07743b9433188be0dc404883b1102e041c2918de90fda02b2114c091042e08a451a833105221ae487389af020e269421e836d125a315c47d805b211110f6048829721490cc61b890d48453191c22f8bb5151102460488d991c86336c1b8845f052102464bc80911326352c0834091812235747eb80ad109a36443b9418b8ec2335c7bf8ed917f20cc40c58a091c8621340488fd683171d8466b8f7f17f20cc476c843d0e46062c005899d13ea26bc30a822915560db41b7892d052242248738a0c8453085c32c8abd1056422459f8c0b1f75062e3b08ed91efe002c4ce8cd717f20cc44fa89af0c2a08a4793818b13f7042c7c142298ec23b647bf800b19ae2fe419889f5087a08a43f68de915e608541b783088fdb11844d78061204a27ec3f6836f102e24b4148851b0d8e283602d89a518ae23ea114c0ad061e08a450643319db215245fb40918662024221ec56f06e210f26aec46107f236f47eb4bf992f21d8476c8f7f19ae264c0838bf91a9735744ce87c12189282622c8f2700c6336c6a58a09012135760448ee720ce2134148845906e2209a5fcc4f3001626743e08f8297ef040c1998772975b09b40314b9f9026237a426ce4310992cd62828ee4965f03ac077850b00892bc60b38d01151712dc55c871715e22af471b4a83850a0b4c05b82c31242246477a906e93e709cc3d98edc93c31eac60187ab0ede0814365801490772f145d744038f3a1b042018e368af31e9c2bc87948edf1e5c3ca837b175d1c2635a86508d1318d472545d3a1de399a2e6c2050d72300c49e455b8c5e392a1dcc26b0f66059c68083d3157a0972093c06100ba1562055c89517ee350a02dc003020e000c4d28089133a180c02d8fd712f202ac27c84f711be25a47018fff007e13c40cc82ef00aa3e640098b9e8157000c0448b9913390226093800312f202ac0448e031a5a237a093c0030112049c4c941d9a27625a2093c003107502be56f88fa8157000c057805b0156000c05789a50112049c4e689ae824f000c2e9800312f2000c09381d9132602245c141d98112000c7eb87b304e21a244bc8719097e3d144b44127800624b405789a50112255c192897910262e0c46f89931fae1a245fc817f0bba15a428384e715160f6c25680bd165e3c7c5e080152212308c3b7861111f502be0018089154a000c044873312f2245440988df015e23ec7a189690a163b92057c00312f21ccc48a881311be15147eb862b033602bc2ee8e5d0a0e27a41fa40af80061ccc48a80af0a8e26c44ab852500163e9a057c733000602bc46f8915102625e2057c0030112049c47d897903b238ac057800301123f5c3d982710d121c6425f8f4312d10766001808915be26ba093c62b000625e409389af020e3f5c7c58bac824f18ac1788089000601b413980af1fae1ecc0b3819b0d120f4c2ee8a831df502be0018aa48113000c3998fe901121ccc093812b0576000c5dd8cad015e205c8458df11ea90226093812b00061ccc15d8bbb015e422c7aa87330006245476f913f21160aec093812b177602bc0ec8088815f02bc008900d056507660018733122a3b7c02d8127025615ac24981d90d2239320ecc003020d0226093807b06da3f6c0018733122a3b7c89f812b0576148c0448471092e018c136881d22a9049e0018733122a3b7c15d872f1536422c7f482d511be31b41dc85cd04e63bec0ec871308ee156c096812702420f2c7aa848f0926)) (q (ReplayFast.packedGroup 6 0x34a41ab835d112622fc3d38c591d350a2645b86090512225a0eec08703ba01fc44382191106021c0eb8746843309cc10c4291810e2732004c0090f250a260408ead111d08661788b6283bb273445b407380e6018a0d3c2f10a7d02060438747034e07740408897010e01fc44380bf162e1d042b880151f2608261ab871c83bb020403f8887114e077427884ff09f6220c254889a83db059c172850b0c6e2a4401f8c8d1f1602ec1f98063025204ac2c08015096634ac74440818102035e0f688a681030194033804900d2011c025820900fe221c17289f710620864144807f110e021c040808305663c1406b428980ca019c0248069008e012c104807f110e0b944fb883106620866104808700fe221c1ab83791eaa22fc4e688b7111218d413987b3157219cc45942098092012c032806700d2011c41681ed114e08641448291041222da198c07f110e3c140d3429180fe221c4f981a685130124025806500ce01a4023882d010e0de445f82891de620c2144c379117e021c03f888716ea22dc1988ab484330124025806500ce01a4023882d010e01fc4438f2116fa0cc430d88af116e226c0de8b5f1e2a3d520f6c08703da1d1a104c087138907760438746834f075c441408780fe221c15d81dd114e021c44b82db058a220c44781a709e213ec091889a83a71d543c241a7810e225c167888b058a223c16d888303ba0aec03f888700d2019c032804b008e012444a81bd10623e0c3078eb51135021e04388b703ba229c0d3888b0586223c1988208834f021c45b81dd114e07b45f481d2810f077445381a711160b5444182c3111e086445d828900d2019c032804b008e021c024855d113e02fc6a4872f09de142441683ff147e226a10cc1a711160b0c44782d51106077445382bb043222fc3a6889f1c1614dc5b588928513164403f888709f60a2431c889a851301fc44384fb17aa226a10cc07f110e09cc3bf87a90d7e228c18985291811069e0ee88a7043207b40d341dd8576009403f888703ba0a2444782c305920b144458883112e059c14882730f663bd4114835703620d1425e88bb068622fc1d887bb0b610ec623f8c1b07910d0e25e87b3178a0df45d780150b6211fc216429180fe221c05a88b7227a226a144c1dd0512220c16a82db1116225c1488343116e0cc437388b6868701fc443806900ce0194025804700920d0c7c183af1062180c0e943af8d7a01d21cfc635155d0d0e03f8343110d0a4603f88870d360a4445b834384e607a444d80431f0617fc3078b3b115d0a4603f88870d360a4445f833106850a463d58379174a3b6a144c1dd05760a2444582cf112e0a4445b83311f050d0e34d807f110e020404386a1115e06f42fe8aa307fe18c4212889a866301fc44386150c1222ac2eb88ae85230aec0ee828911160b3c44b807f110e09cc3d98ef51eaa2bf4578428980fe164c44341dd857601fc44381dd112e0b6c16282cf1106223c2c9888a83bb0774148889a83bb01fc44381dd111e0b0c164888b016a220a0eec07f110e075c441803f1b81075e27c889e80ff01fc16981dd111501fe0328067009201a4023804b00fe2aec418407f83ba222c0eb88bb113e0124034804b00ce011c032807f106a0a2445582d315be22dc1988f4311350cc65c188a71026220c183cec715020c62038c6f300e1075e0ee888b05a60124034804b00ce011c032872f105a061c30e81d683bb077402480690096019c02380650e663b3c41641dd83ba0b1c16c82dd111e225c44181ed114e0a4479e889a852313dc44f42378d761dba0eec1dd1845086639888ba8123013c3b2407f80fe024410c889f046e13dc72e889a846f02447c14219914e08267c181ed89e6227a048c09103bb18740e9c7331155069e44f853719e5024604881ed116d024604881dd00fe073c3598209034e074c45586730bba3aac6b188450c9e27540bd846f08523b343898667189e09c410c41a784120244445807f039e01a403380650096011c0248237034e20b211bc6b30ce617746b189d5085223d433342098092012c032806700d2011c104882d03a7222c0d3c1a70352061c042808105a6074a0d3c07f1ba1068e30e90468123073c034806700ca012c0238049033e08dc41681a3034e05dc11980910fde22da048c1dd117601fc04280870cd2186404885f4846f073c0cf81ed116e082633987ee83db29c444541dd83ba1cbc45541dd83ba22dc30c8c2305a61cc444541dd80fe073c30e818b0f5e225c16c8c2283171acc33a86510c9e1c4438781ed048a123c2368275002a20cc031877d02422864223407f8bfe01fc0ee87310316222a0eec049009601940338069008e01fc41685ff010a021c45d81dd0c5a19ac45b41dd913e0124025806500ce01a4023807f105a17fc44d84f71b99062e1698dbe82fb02140418359073d024634d86e480ff17fc3998849111500c6018807f0316024448a81dd02fa26741098c231ffe0aec7088f55177d05f60c88a9b0bba25e4708820910261f8446f8ff716ce3e2c139817d020d0776048891503ba01fc0c583f9095a024448a803112f22a544968fe911021d1c1e3899284271f0430a89ae83bb2e7c4bc4091806201fc0c583f901221d8410981dd033236c422c81b100c60294080851f025e1574085815102ca264c1d7858e83bb) (ReplayFast.packedGroup 6 0x150a016c85f005a211c0be884f058e035c015886f054600ac437885f005a211c2798a25232221da0bec17d109600b4423885f005621bc0ee827f10b60a2443384f3054a20e443542a5881a0c6431486cf0bf220dc861427f805a211c0be884b03ba3d0c42f41dd83ba0b641bc885682fb00b44238025005621bc14282d30846200a06bcf4310b500b642f802b10de009c014817d109600b443384f301ae216c77081d7108641bc2a140d781ae00b4433817d109600ac437885f177a21dc35d861b10d644fc440884e81af00b4433885f09e605f4425802b10de2f3c4218b491c5e213a016c85f005621bc013802d0ae636dc42d84f701ae17fc3158d8710d5035e42f817d109600ac43785731b6e216c01e884305aa035a01ec5071bae00f206bc4f701ad05f6015886f02fa09fc151c867051315cc6db427f805621bc0be8ee1109e075c42182c90849075e318840d0a1207aa0bec85f03ae000c43184c910b613dc0be84d683af000c431852d051105f61f3834282471eac671874e81af009c014854281a71e5c3ca8fa50b0d00ae01280d701a621fc09183c310860a940eb88730b76111c254853f108e0bc442780d7005600a440182a3109609fc0be88528a7f0094308909e89530b9c6624447888e211c16382d3109e22d4425444781ae075c43985bb004a111c42782c3109602d43999133213d111e05f844716390a961e1884301a621fc06b8857054a0b1416c884f108e3cc44338ec110b610ce3078582854b0a9443384259706217a152c8570786210c09180d310fe035c01580291e620214427885306b20a920ebc6b503ad048e069887f10ee182409188431dde215c61189ed059213fc427800510cd048e069887f0246211c33e82d305b20b1c4258857116a213a091c877084a216c304850901a621fc06b8c23057610cc42780bf1e6213a409184478e52161a219cc231d5a0b0c42b80b51095109643b80d310fe035c5de88671e62213c4e688770c12034c43f802501ae00ac01682c510ae2ff42f588730d36075e60c8bb70f2d05f61978c6913f2161a069c42501a6213c012802b005a05f416182c5058e212c42b8847016a1ccc4359133154d05f60158c6f10d6034c427802500522fac148410d909e0b0c14840d3821a216c30780d3159d04360698425017e14240eb872b02fa0434423878702ba10cc00a442985d22c120ebc4250a12273c20481d7108e0ba47828f550245075e0698425021a0aec16c8d431eaa215a069c0d310ce13cc42f40d3884a10a427880bf01ae1cac223801502ba15d43c380d303ae211a223c42509e210a40be8433984617fc304861110ee4584423442990b613dc42f417d857602fc06b872b02fa05742ba80f30b6610cc276417d817e035c00a817d14762d0c78382471db905f67aa805710ae22540be442590860f0e1e1884b084a3f9a1e1c3c3084b13e442f43c397320d0a0eec2dd058e07721a1c73310d50a26398887a83af0a2443b40d7804a00ac01681d710d6035c148c7331095035e06b887f0006218c148860910ee1e9c3d487a110ce215c3f5887a85230a4489688568523035c43f87a910ee1eac4338a4510bd035e06b8877004a00ac016829118463e0c55382cf05aa0b0c16984f110d6215c421884f108e18d47788bd508710a4606b8877005a00ac2f688730efe00942ff860f0c22180c42d884710d619cc397885f1026210c28482910f66314425f885708123d24167801502a6200a148c8131086219c3dc8b8317aa0b0c42740d7804a035a113c82b042e089a144c73d005600b4350860c83bb210c51d884e83af180c553417d859e212a06bc02b005a182485840878c5a1bca041c4f114c2374a040cbd70ebe261203fc217041e041407d845700c501a631c8e4a80cf3194248871680cb0f0c025c201040606dc78540499802248a01ec5870fb9005e02380170f9200f2023c0d70092012c032806700d2011c0eb882d0852185445b8603115e186c44d808700fe221c25f8081112e1ecc0f48a8102be0d0a040c08111760124025806500ce01a402381d7105a10a430a8083116d0206024804b00ca019c034804703ae20b4214861b1136185445b84bf03ba01fc4438603115e06dc0dd85ff01021eb4004889705121c3c33a868b0a7a05f4148889d0fc90a46024804b00ca019c034804703ae20b42148615116e1eb403f88870c36226c004889703ba06a4040888f010e0094212417d8102223c0438313067e05f2144c049009601940338069008e075c41684290c2a22dc30188af0d760a2445f420989f202742e0417d82fa224a0ebc0870e8e082445b84290c3e226c14888af03ae220c21ec40d0cc910a60438c228523082414888b6884b317c44942098412227a1e3c0250d362a3c71b420981ae01fc443863503ba0204043806900ce0194025804700921d1c27b84f91136220c628840d1062082413981e904aa03620eec1dd1136021c7a2889e874b1eac2bb41dd80fe221c0ee8a47115d0d0e1a18746868b02c405c434389e215d42d943318c7212fc62a8baf03d21e4c13986c1002a057c6908abd0b6107760ee820901ad0a26040888f010e0a22104c8970102223c0438209117e0a261ae871c8413225c14480831176021c1048808810b1e9c5698c590d8217c2041c081111e021c0428083074a)))) (q (q (ReplayFast.packedGroup 6 0xaa45138388896312c45eb44dd89ba13442f14307911e308c18388ed03ae224e4bf87330c0625f2183cc23157e2b7c308897d13060c1c4bf488f85760b6416288ed0b26247a445c4f709f2256c02488d08ba72694001897e81d725f4001899c80df0bc405080ea808f18a42e9804700de05245f140478e663d4431485f3221e3c940a4837d0e5e26e40a28407111602641c38e7501ce011c145488b836e025a443ca811e49220e422821a855f0abc5cb4881832218ac745487f8d661c4a43dc215002921de35d806690eb2494399866490e724ac40088dc8afb3fec2be44b18ec23b6468187a70d6a12c2311c4b7097a1ecc7bb81b1158e04fc0b280570c4521be27b8685090a25f2433c50510cd21ae0b382e3065e0db41e787b319ed219e206862d175227a406284ea90c7235c760896090bf1b342c3442d8f4e09ac3778eda87530dec1be801507522af4216485b86f60df400a87a70d821dba42cc2f1195d215e16f84bd096e3d547714853897e3a845a6484f84e64382381c3cb0e060f3a426c7b30c6a09cc5ae8e4a890f121c329484b86c22222424c35d053d211e00a857102d1210e3288e8f0e2920ee0ae80bb01e520de00a84b70ae23f4241ac011095920c68428e0481a331646ff858701a120b646085868da31b3c36880210029205e75383889013167c00a48039206027446647f59906268a3f7c1050615121e22f8014888f121c22387f48fdb2a3c6a447e1893a0ad43eec14d00ad1f661ff8aa88fab0e0c544446f88f611bc28d47c9823e3b12033c2730c5e019c2f947c586fa03723e1c953058a24a23e0cd3719ea250a3dfc40f19211e76637898a823703b408d80968f0f27144c7474f881612d4225413b8276050c07940878c5a1aec0438a4c896312c476c473d823e307a351cf9d096e12f458480148a7f1a8c29f473787be1cda14fc73f053d1cde20790b8835f144c3f381ae8e3b057474c80ec8e1b20cc64d46e78d161df2372c14d1d051b6e0628e468d7f0dfc69a46b180fa1b0464042ad855a025a34fc4ad01d90e261c487368d3b13fc7c1469995ee2a0474380148cd739047f8466597322a4a30cc92b1336183651189a28bfb243c16189268bf3042403c87c50616333c38683548be326741098c228b2326746ea89a48aef02b4290404786fa42146134027804e011c5724117808e045a1cec047004e0e722b6c027008e37ba110c0470441159e02380270acd150e02380270d61006e01380470035000601380470001055e01381568a83009c3df453f804e011c4ed4513804e011c3ec4447808e009c3ea406b804e011c0354443808e1f0a193c047004e0c9a21fc6b914a90f6647988f107b223da212d1111a9a23c21e1c9bd18450d4683589a4868718e422141c18c62070213fc1670a1209fc5a64081810215021a0c6210c222682024c509009202d4399916321b62792015c7a91bfe00aa0d0cbf3034103be05184ad01dd0a8e1228a4e85233c845e688f710722662093ce811305035e3a688748093035c1638049124224742798ecf0a25012606b82c7024e1ecc1488049123e142c3988ee50e664102024c0d7058e247409387b312521cc44958291125a1d3429687330091049e06b82c70a161cc44958291125a1d341768167004a0a8c2ae812712522d3459e8ac1079d049e06b86df054615741638291125a0bb428587311256059c05a8025024e06c41978341097216d423f84711cf21a6c350869f124a249c32985951eb1049e11784e317860f3c21f814d1ad6124c2b581270b690a8e2858167016a0bb42d99071097212cc0d8822f09c62f0c1e7843f14220052148c0d7058e142c398892b02ce02d417680030f560a441518eb1068616ba151c003123e1d443d582ed02ce2ebc1bd83cf062606c425c8a671ce50a463d58167107641c2144c659197d08be1ea822f1785035e05a88eb01ae13c427988ef02ce1cc447c8291169a23dc1a888fb054602d406b84f111d613cc477816705222d3439888f911da322c3a8828911f2456c3b243518f5615cc2d7429181ae13c405a88eb09e623bc398816705da09fc14888fb000629043d58343824e12e40d88bc285473b9447983d905110a4605a80d709e223ac27988ef0e6223e43a682ed04fe14943b2915b05131ccc478427f897e38a41dc810d8ae215d400a40d78e6602d44788be911ee3e0c4568f1a805b059c7b7402b8f3a0052013c85f005a21fc06b884309f2009c5a88856804f009c13f886a804f009c43b885f01ae210c27c8be8804f217c06b884309f2009c423802b10de09fc435810d10ce204c3a3885110960b2442d884f037a3c5403a427f90be035c42188130521043642f80d7108613e40138847005621bc43588131f061d1c425861b0592216c42783af03d1035e013884710be00ac43780d710ee30dc0eb885a81af009c423885f01ae216c27b87471f06186c435810d10ae0b3c148410d805621bc086862f037a29241a88b411501035e015886f004e075c4234029881a32f2013c27f1086217c014861d10d6035c3998027109509fe014862510b6188443b802b115a21ba0eecc6d02fb2a047ae40d785a60a42014c02d10fe00ac4378c23058e0b7416982d9109e210c4258857017e31d47a988951476218c03e841503860d5c53c8a6910cd009e013802909f2) (q (ReplayFast.packedGroup 6 0x20c4c1807f05a208144c343c785ce2dc2168c083130623d411bc61f0c12256c6db897e8107068c3d980830dda15e44c282af05a214941e384030b62261c11b8ab4878f068c1e389870d862eba1e3c1a3010615e44c282d10a4a12c415783c7046e308a2bcc6ed0dde1ecc345883f106615440b283d10b6210b612b814d09420052168c4b11696020a11bc083034605940af86911502276a041c7b3034608a4483823712b61e4c47682d3085a18444bf8a8102be0b4483880830e8d0b461688985034608dc4ad879311da10b4308897f0d76261c258869b004a2a3a216c229120e08dc4ad879311da0b4c25f8ab51e42261c2788d0d12d613e446842d18452241c11b895b0f2623b425f87b3085a1df46548313066a234449a82d112d510b61148907046e256c3c988ed05a612fc3d981a3141e25ac1a382710e3217fc79084f911a2059c843842d07a108de2bc82368c031ecc675870c846f25f430d82368af31ecc0d1869b046e189430788ed12fe1aec3978a81130e26140af82af0e8e10ec28083570f1223421cfc273073d10b612b810c846f0abc3d981a3156a261c2b986c11da1068e0d1823713061804449884d11da10b42bc897f0c222242445c4bf0c661c3a2bcc1a3046e260c3008893109a23b43d98229120e189c716870f0af212fc4458986885b068c11b89830c02224c42688ed085a1894308895b1aca25fa216c1a3046e260c3d9860111261a440b283d1085a23d44c34893846e260c0d1897d112622423cdc7b30f3642ec76d4893846e260c30d861d12b607a44764601846e260c0d1860111230abc55a8a1f130d18061148907046e260c30084bf12b6068c31288ed1dea23442808fe68c030c4c157823713061ecc4498659157a18044be869102ca452c2da4601846e260c15787b3034618044768ef504e607a446887171122256a300c2af0452241c30e8600912708dc4c182af0f66068c38787150bfe09ac76d86ac8e171cbc4be47058f661c14419854f097a1a2c2d883c10e291c163d9886f0e1620fc3828cd28e1712f43d98e9f0e1a1c2c673486f8f663a843be8b53107d01fe4e6897e80e70854107807f002a114c7658072846f08dc4c382af10dd08de0d187ab1db60abc36f89cd046e2b7c3b7c97f037623b2356cab5130d077e3d8883314ee0f340b28bac834708a445f83570452241c2c48025076e261c3b78ed90346224c4c184b71eaa223c48f8c53026e090401341a38d5a0edc4c381a303bd1ab61db89870f66077e0ef898283470edc4c381a30d5a1c5a3b7c1a30f621dbc44989831f3a1c5c750883f0bfe059457785b491270edc4c3886f8dbe077e4e6897f156a187c44981de8edf1dbc4c1896b097e256c43784f71c263a7a447c36f17691dbe39789c512f90ede3d5876e846f260c56f89cd184623b44bf8f5103bd068e1db876f130e068c4478983046e27344bf8ab50c3e224e18c895a911f08a44838273097e23b4445cdc912b508de0d18229120e08dc13984bf11da1094823423783be2ad20d1c3b7034608dc0ef8ab50ede261a11bc8b3076a09241db888b175e08da445c761076a0edc1ab89871db200943c2855d046f452c2d941a3846e09245d789870aba09cc47683570452241c44581a312f9222e4c380250e5e3b643c2423784e623b41da83b70452241c2d984f11a5d08a6157888b11da08a455d897e8453223c4c187b3045208dc4c3488b8452261c445820512fd222e44789830f6608a44c3833112b60abc89d43af855e308a114c2af1116247c55a89bd111e260c1398229075e224a4edc97d0c0625fa445c88f13061ecc44584b113b61a6c4ef8bdd06ae24d419789e7137a23d24f3c27305d60f324dec8ed0c3a26f24edc2af156a0a6c4478983055e08a413988ed0c4a18444ad897f009227560648746845317fc44789830f661c5c66c8c8f0362256c11486250086188c47648f5855e2ad2102c7ab14a608143b786cf0029223e4de82af1389222e3988984855f0abc4b54593897232a2157c8bf055e247c16282c912922344024888b12b61ccc8a4897c855f22fc157888f11ea164c4de48f589ee13e44ad88ab11a1164e44782af117e164c16e88ed17d2260c3d9827310ae3e0c2ff86030e2e0ebc4bf45938b263b3c476459391a20abc45f82bb0b25223e15788bf12920b6c44788d0855f25ec15788ed13aa25f430e88f493ab1ccc45f42af917e0abc4dec73312f90abe45f82bb137a17fc30d860312b625fc4ea891f04f20abc54c49d5858a0b244a480b511a126f64bd88f5a18a25aa383cc9f0e0d22fe48382d511a20b0c48f82d311da0b3c4a4896b017e1ca445f88c1821a1d0245fc97b09e643142ff8b4912fe27b4307898317aa256a45dc2731a0122de042898691671cbc4c248af975e1ef2455cf3d0091229e1288255183e0c243e482b891371f2418447c1894206f43648b79057100f601e82cf1e1a308c56f897f0c3e23b44ad896b1026075c468403d804a00f44c382fb0f820e646a78c2b062a0b3c1d0823d074604cc44d8026807b00f444d857312f5227e308897e807b260c44f8151059e1d1c61184f1113617fc4bd87a70b6612fc4ad860f0c4a14044bf88ed007a234244fc2cf113e25ac4098b8311a225ec451c7a71e61227e5bb891e913b393c273489b859e225e5c1896a8553) (ReplayFast.packedGroup 6 0x3600180b1001a1d3423085210112267410989fb14b502c6001811901623fc4185830f0d5e083c3b98cd1029a052429190a1012d02c6145800302320c343a68355044e000c08c828b061a1d3448a80b10fb610b400580d7133a084c53d40b180060464145830d0e9a0d54642833914423ed40588c1f002a05340a585f881633ed451080030e9a24544ab871b01ae121c0318129012e02c40a58015042a0c441ab8b80890f083c11a865086730c343a683390be10d5600180308673000c186874d067200c4845433980060a2c08c832f044f390419c8459044e280c2bb430d8516000c08c879912aa0c3416d82cf058a2374489892b085a1684515430d80061e64145811906aa0cdc720833908b2089c2bb830d0e8d0d56145800302320d5460f842d0b42025c09486411fba0c041c084868b43000c08c828b018a10b651a90c108be10721aac95512260c4c145800302321d4c4958355085a089c0968e6b000604648608fbd145110b638d880f012d0d5609486411fba0c04328428b80060464393879508b2117c326864706220c3c7d2888f09b210b41898e41002a0e044dc851f025a0d542d087d3012e02642f8874d0516244a2f8c003011217c23e9c0030232433c3e9874d01121cd23e9c1a913721c9c4d88955114224aa3cac523000604642168794887f0b6c46f400d800604642308a5b0a4210fc186800d20490c367eb899109e625da006c4a1041e36f411a830d1c12095c00640958006046408185170fa602b43e487f514aa02523fac00302321f4c056851702121fd4006825720e611fc55e8f188feb000c08c87d3015a1f2408486b9223e266c28b81030e46127c43683e308f6018c5f38dbc8fa7145c00181190212040c4d88217146a195435c847f157a002c4d680631e32266c11990cf0352015c87387f488d72fd446e443f88c2000c08c843f0f32296c2bf8fb3042a307c8398657157a1ab4186443f88c2000c08c810302121f2421f846a8f93042408184610ed641748398063117a00521fcc003023202b408183f913ea002c88f8f830006046405684610f8325dc00189b109e6429420d4799800604643cc8fb50a42223c6634799800604643cc8a73111d1e6600181190622209c10a84711f66148a3cac311042a3eca3b7c21506fe3ce23b3c6c3002916f635d8a488807255c2de843b12a9065e3a38403032e2402201c2cf1fce232a156c99318463dcc30182ad13490ebe20183ae8e730de43cc8721056209542c347218f2a34442c346d1800600f2271c82d0da2205c3cf417982f245720f8c1f109c51c2e3c78c2f1211166602785988ddf085471f819d22011bb625084950b591ab66ed87d28d07333c762805d023e459a1aac12d06a9169e0bd828d1981166665f876712120c944a544ff92e628dc4b842ad8e8e214427f896903ae237a082cfd90caa19445e8849b15cd03a605f8d4909de104c5758d43057231f407482ad020a3392270ca3b071202fc2c28bec89bb102400a44b186e632da201cd790b0d0ebe3d28d79153a34221a2c1bd18ba3d545af42af9832300c644403d807a25ec1578896860f1db4256402b8f5200ac6b9858680571ea46e2802a85a30b7c158424b89163d2c11bc2150b0d08a608f800e8107051c87e403d875e00f4041823680ff2804507403d80fe00f448f896b010625243a08bc911a105a625f850502d100f603f8949058a00f4483874712d601fc4a484f909ee2344183895a807b01fc4a482c5130625ac01e8935045226140428987049622644ad424b80fe252401e8935058a1d1c25f87ad12d6020c27884f9186216ac468816302ba1dec6ca84e90d063b147f8422980fe252401e8935058a260c4b58083004a08a427b895b116e0d7426e897f068a2e02114c07f180a25220e9cb0b1ba9021e25f87a7010d020e0868573130e020c4c182af156a2b7c4e6876f0805020e0e98573130e3b5c03f89490aba020c56c891e83471c442cc8712810701fc4a48573130e1574012824b05a204340d180831bf20ae447681c5113d020e16885ff0ae204340d1808309ca138414f82291f7e08444be897f018a183c308895b11da12fc1f7834285a30abc2b986ac853f2b9c146c7c90621074e03f8949021a068c0e9891f053e241c7af8a3b051a3fec611429f83a6247c03f8949021a020c167872f12fa308c14f81b90519074e03f89490ae6261c08681a301061574012835d0e62241c01e89351afa074c4c041a38ae6068a14fc61d0c06186c476897f0e42256a0d1c9870aba04340d1829f004a0d5c76b8784853f17fc041872f1d0a276a0d1c987053e068c48f429f80fe2524012837f0497369449a42298c3a180c4768fc712fd020e2508229010615cc4c34083810623b4125870b00fe2afc4a4428d91da1874385424b8d361574012824a81071a6c2ae8025165201fc34d855d01061ce41464173864a0a7c13d8172834701fc756894881071a6c2ae80250496128434d80830e5e229c3e0897d002a25fc6ea814b1615020e34d855d004a169a03fc02503461a6c03f855d05a2261c21680830f62092e76b87808453095c62340838452020c03f81a3021a095412584031a7e0f4a114c083034601fc2508229120e059c0af88d1167e0b5461184039306188430f860911da256c523897e85a315cc03fc229117e))) (q (q (ReplayFast.packedGroup 6 0x93408f830b18e619747a5411f80060e0c04180b104a23d2c122824d00fa425c762805f08ce047c41684e5017e0f844d985db07de17542e784c100861c4c0fe9134823f020c0018383016209442b98f4a8233049c6458321187902c6667821b00ba3b12041c383000602c410880828163395c0404083810602145d78f4b00060e0c2d389c90576380436b849f0fc61d1a041c0030706169c4e482bb017e014e4d9874680630e0c001803100a63d2c04180810422161a041c38301060ae40588ccf049a0c42058c083135202c478988f907060ae40e289a30c2206a4012811907fe2e2208cc38305660aec666410b800600f400589770aae1442058c38301060acc02987251e9600c400a8baf093a124c0588309023e0efc04a80e30d22042a058c0531e962ebc4c88031002a124c24e83830106157439280030a7a042c0718f25016226b2041c38300061a0c0298f4b0706000c03e829f049a272415d857313222e0c4bb405380620e0c029808302320ca4667411980063b1402e811f18ee122a041c69b07060ae40d48b3f0d821b3c8d289a280a700c41c18003010205ec02982b881030c24114831080a700c458a89a304a2005436089ad00060e0c2d381d1139100c60638383057200c47a58155028e2d52018c383057206a401289a90d3600c465881b518fa23e44d1861118c100c6010807b0026020c0c1838305660ae403c86d703921bac25581db0bba0f6c6f5400b8016377c0018fa08017002c01e87511db200c436289a30d6a0754304869b0e461c6c5bd800b1db200c46ed8401001600f43a8805313361ccc005803d0ea2244c76c80310d8a24ac4d186b50231014e11b800b007a1d4476c80310d8a268c0408ddb070e014c32483091cae0c440a381d31256084c113405380a608de2df800b007a1d4476c80310d8a268c35a81d50c121a6c38d87d884270b141618955065e244a029c0530425089e0058ed9006200f43a886c5134613b42788b7c8427084c0058ed90062217c27742138016020476c80311bb6395c10b8e9c80a7002c04082130caa089c1828053001600f43a88ed900621b144d186b5139a0752029c00b007a1d4476c80310d8a268c35a81d50c12020434d871b0576014c4958d0f1391089e0058ed9006202046ed83870d9a0c2c0a18dea83a71a6c0e9421380163b6401880811bb60e1c326830908ae00c4005803d0ea23b6436289a30d6a07540408f271c8226da0f0c65100e6193a085c2b3057207246168e6903c21c4c3de4053858a0b0c4aa8a6b122500c6029800b007a1d440408ed90ca2193c10a803112aa042c7a5892b058a28b400a8497229617a20a5c0a1012d042e0058ed90102014c11b86508063002c04080530ca2085476c8587001600f43a88ed90102014c3278651042a00c4039810b125629ac4898373096230ec4d18119981a0752085c37305362b747a540b18216259a029c00b1db200f43a88053074e020405884b11f52161a085c55717f502c60058ed9007a1d4402983a70ce6075404080b100b617fc30f86210dde259c47c8047012902c6005803d0ea210dc029405b8706042a029c00b01023b6402d805307063d2c058810b9afa0252058c00b1db2020401e875113de3dec5d2858680a7002c01e875100b624ac05880530016020476c8a2d01af35f400a40b180b6002c01e87511256014c76c807d0b0e1e7a04ac797115e1e7a044ce3d115e32da029c00b007a1d4488f80811db20dcc029405b8cee002c01e875101023b6402d829b07063d2c044876f15b902267bd8e410495016e005803d0ea2266c0408ed900b602144e888511aca259a02dc00b007a1d444cd800b007a1d444d18603125627d40408ed9203623e402987a906e60ccc139879b0881014e75689548063002c01e875101023b6410b87d5146a1f6c544892b08e60dcc4aa80310d5e20ac72080531336281c7bd833d0c19014e00580130102085c2318a351db22a241b980310d5e00f43a887db08e639044898955092e0d5c3ea892b0e360e9c6cf88048063002c01e875101023b643ea892b15120dcc4aa82c5146a004c10b8463092e0e143ed80310ce60e9c0ea860715be23e2018c00b1db202041b98b07007a1d444aa899b140e00c437d819d0c1900c60058dff1db100363d385b08017000c08c800d0212016c05682170016195c4ff87db142a117c447841d0729002e0018119001a016c05682170062145c00586548063000c08c800d02121ae40ea80950a1e016c056874d006202c40838723211200540298d168063042408180890061025600680030232016c05681090206025406b80318ed600c206bc00d012a000c08c81090d72075402d80ad0206143c39180b100621964323851b1e1212841278aed02fe27f2018d0a31c22018c00a8fb71a2d002e00580030232003408486b90d36016c0568095157a2f843a68aab046600c43568d530352070c2c8405b80060464006850f0f9202c406b82130216016c7c1410b8006035c2878119001a1f24058821313f5035e3a6800d012a004c1fc40b193361d34075405b8006046400681090162409435c84610f92146c04a874d133a041c018897909ee25a46db805b1ee502c6230800302320034084810300c602c428d846f08fe280c1f086b908261cda058c00d08c21454085874d0f81) (ReplayFast.packedGroup 6 0xaec6ed838b18d5076e4dc8d3312020b6c0ce88c483ab18e431b8e92833b1d0408681b902dd05e648082db118a34cc01289b9057606740bc87410aba15cc086908b0f1e0b345944179833a00f40bc800b004a26e40ea870b2115075601e808300160084855419d92020b6c4628ca11a6626e47018ec1121205ee219890282f3244c167895482df02fc17482b4829710e48d141278e261c3c13587b8823f12b450b4119801624ac56b8764821712b40a540ff98461d1c30185cb104103de332874710ea0b2446b40d7990e24ea069c72906ea29943fe4083922614a448440318e8e2e64167890a80071ad406b812701a2034c08c8003006231043df40038006155c516800b179600543cf8a1b0aba03dc0bc810a80631ad408c811f0732035c093803102f619c400180d30aa616143cf8a2d0fb6194432781e10602114c041806302de02940974031824e067407f8119023e0e6401889b903b61d1a0e9c79d1311049e018811901a6047c07f817b024e000c0e981d5131624948c7897083ab076c5cc41d3933624e465a8a74824f0e640018557024e3ebc1cc81d11f061d1c5cc861b05b6218a0e8c9b31d8210e2093c9911336268c0938976833b05ec35a8f4b0ede161a0bccb6d02f105ee0bd8031023e03fc0e881d3147606720e9c39922bd07461cc8183937e458a0bdc17b01ae3e920bdc11f0d6a161c3cf817b03060e240e885ff0785074635a817b01ae047c1cc800303a23b34030846d1901074635a80d70c9d060e07f80d7023e0e6401886b50812125c248863f0ca61c4c11186b082f71ad42c3879f02f6060c5e580d7023e0e6435a864f21d6074a0c1c6b50b0e1e7c08f8399030603fc08f803103a213ba0e9c48f0d61074605f819d9ff6458a0c1caf9071905ee2ff85871dfd03fe06b86b5000603fc3ed8e3f145a161c64981831e96296440240ff81ae03fc35a8651000606742ca824d02f601847668d630c5e071c2c3881d0f3d067608c85551afe374206bc0030cf2035c0e88a9f0df606746e885951439074606b86790cee19640698119023e00c435a81d10006074c27881d5017e13ac76686570b2a10e420483890571076e1cc910309e626244908a2313150756001803d02aa18620e9c003007a055489441d181ae19640698119023e000c01e81d303a211aa0e9c1551321074606b86590232047c001803d02ab305465f893681af19dc4fa811f023200c435a8003145a03440aa86fb0e02060c0e580d7145a1614278843908121db469140d78d6a28b45e580d6839730140cfc923032f2e6449241838dde2bd20bcc5870f22332a0aacf4b04961cf42c340d38cea1e8435a80d2823f00ac0188119023e253c08c8031129a252c4288e151289050e4288944824f180c862411f929a180c4a58f8309e6251a08cc6b51a3902563d385cc806300c43d386b5012a3e3449e409580621e9c3e640318d6a19cc327803101a6046404a8d97023e368c6bf8712823f1ad433980310c9e020c04a80030b0e0f943cf811f07ba00542ee81490c4e3f2208fc6b50f3e19cc018864f010600ac24b871f0ba1020e51687db042a00542c38082823300ac39989b3032d025631980030056142404a846d091e3b341ee8dd90bba1ccc0cf40958a121c4c122822304ea00fc225844d08120f72041c45d092e12b4277408180161da2018c6730e110086010873500060e0c01880950102169c4e482bb0042047c32d89ef05c2020c00581190ec902560018031070601f414f824d13920aec1288f4b04220254010811f1a0e15cc3de8b9122c5047e01880210706000c0938155028601f414f824d023e27220a1c383000602042d389c9051e2a840a18587198600520aac0310042002c0aa817903061b0481041838006002c0108155010a00f411f859882f30214001803d012a1ea42cc41558042049c4cd89131346180c0aa80950f5244b44aa41558042266c01881271346180c1c180030102169c69f89c8824f1aec4168f4a80630e0c15c8031038a049c35d85871e95049e0188383057206f415982bb004202c2018c38305660aec15c8021006206d48b14031824e00841c182b305760ae40e480311035049e010838305660ae41268309051e1cd208fc2bb05c2458a058cd0b1845025603c807d0706000c3928f0104a20a7a041d11f1845020666780b1113500c62c38c2d010a0e0c15982e1057206f40108003007a002c7a585991336074c4d140218062122c1c180830572093466082b305760084042812705d2014a010c03109160e0c04182b91982093410d805d00c205e429e8aa105660aec00180210396099408780151cd230b40f385dd012a0fd424f84952296112a010c0310706020c15c848b049a00846f08014804300c40108aa080630e0c04182b9006205ec1268305199d00c601883830622020c15c80811e2606f461681cb012a327400a4081810600c41c183110572000c0108081023e01f46f081c88043072c0108a2c823f0e0c15982b9167e3c047a583bf0cb900c608f8030824f072435d80e30c4e3d2c24e81551e21047e04283130016000c7b040838706000c041828d0611020e0418383000602c403e8251049a09147a587251392047c1858c73024e2b4c062873309ca02fc64282f908ce18d41f083ef0baa4452093c0030706020c05882510e4a)) (q (ReplayFast.packedGroup 6 0x160e20983e08aff189c34c457b88b2117c0314007800e00522bbc15f150115be25b8b52873f1ecc1cf456d84d6094438a456b8212119c2454569896e118c2d843eb87d600522acc7b1066a1df450782711d3e1c6455c86f90b4a07d400a4557897e30a22aac6350f6609cc0af8aaf1599154e2788d851ba515360d884bd1fa10f7e1ef8da0861b1e9460983790e420c347834471934e430c0638320885f084c2458471085d01be0b0806e88ff06f45d1446f88fe11ba183cd4909d2379c183454586da0c2479189f9079a3304879446f88de018a087c10f001e028a291c4f11a9110d607480bf207208c20e2c88506fe071417c82b087d70424185437d8f5e418a1acc7af066a08a479f877d0d7a3cb2154c50d09cd09d613c8a990c5e06f460b80c709b22cdc5f280c4846311ac229801484531ebc2ad4227a26223dc312896483cf342c7c140878f460faa023c05b03b624240238911010a23fc3d386bb046224040f380870c5a12fc21a85bd0e2e244c4dc88fd04b634a20f3c90303ce238431282311f95079e02d81db1212011c488808511fe000c1188901086a16f448989b911fa39d41ac81e7009e30520f3c02515d209d2023c6df0452242c154837d008e240c30f82271845011e489805b0c5608c4368804703ce39dc044d10701110df61148d66855323841188d3315bd08a64e2822780b608c448089b91a660b6c5a488c483b708c42c4823f21b6016c0ed89030462162411f840d0e8e13c40f5882083b713ec118858902f308fc3a3405b8462016c0ed822680b7016c485817900062714488417980b605e44868c6f121505e61548903121a08c411489b902f21e8c127854512210aa6486805b1216180c11882a902f2308a154c90d00b6242c1548ce916f90aa6118837d120102a63d082a90152161a1bec9b9044e0b6c3d1852280b7016c397837d120914f689d890286fb08c448990851c0a1b4202dc05b0462021411f8ebb0e8d079e29e891280b7243411889110e5e016c0bc89cc80b708c4488890d06fa153447f872f04622444486805b03ce27322a6c72f122608c4368854ba006152670289048a8b08c4480837d139a0b6c291cf3111890df64dc89cc84630df44848eb90461147e6858ffc84630df4484823112222ef4481851f0e8e27b475e85471a6108c61be85230a8a242c118874718462b8c410860311c2151e0eb890c8463151429187a90a3e0aec75e8d3104e600fc31c8b1f16ce22342cb82310799151629186330a3e0df42a28ebb0e8e3af4698854704e61b0c06c45478c661ea428f82bb1a6209cc3448b1f19b21a142cb81248a8b2894291c7a90a3e0df4484890309f610cc3a3890d10ee34c228fc37d0a3e00ac488437d8ae60df44e985231826244c75f86d1121e1d6c3b2853d8a5a2412291c30506f90ed675e8ef51a610df66ee837b06fa165c2918ebd18460ed448889c3229e187c3678f2512050ed62ff837b175e165c1be87ab00061b0425b87170e1e0ed413982710b6223844e586250c22240c443890c8a470dec5d785970f56059c29189030a7a12dc2d883a9109e34c451788e08a7b165c1bd8baf0a460e960b385070749148e259850b1d61148669887ab06f6099c28e451f86f21b7c28f914f1f061484611451f8a3e240c1bc86df054a24344e18f83139a148641082bb1a85147e5de89088a3b0aec7078ebc8a37161c0638fe28a3318b449f4517838624fa28ac28b0029094e44a825314751446480823f137234cc16a819d1195143e0b1845f0b5912361ff848c89bf2e644a744ab85be2ee221ac24f086912862648742893b00946d441e18fb607821e1d10f0785125e02e905c892b143c2ac400f8a1e003a087c50f021d044e2878112807b148401e44938a3600f2245c51f0079121e82c803c815b02b401e4101820200f222dc45b007911fe2a6803c81fb03f401e4103820600f2084c109007911be2a5803c88d715fc01e44678ade00f2231c56b007911862b4803c88bf152401e445d8a8e00f222cc5450079115e22f803c88a715ec01e445188a200f2220c461007910de22c803c81031d8404043bf8ec2002c5a343b188ee0ec202ac2ef00a901961df806484ef01e413b44358f4e295a216c76110b910ae33d85188803002c77441dd8f662bc2096c62d03b9030609680c087f3009430543e5804a31fa1eec2cf150502ae17180aa878f053426f41178c722f5200cc019022d0f0e89f8606874f0c1456543758f62329a0d2c6310349007600e856c82830dd474640478282011a1c2cf55078d0d56316874e867b18c452e43398c623bb2198c73f169d0ca63d4833086430b7c81d4311957a2c4a143c429050d0c3612a8bb280131ec400441418c620502182c7a919c50c0631b8f8a857f0bac21a42258c52089214fc507057d0a3e31c9160851b219c2fd428b8a0a3652039c21700e509d635d8eaa84cb1e8c215424f8f42364a126c83f19f901b6001806c84970fbc6ec42459502292211fc9b91a66089c167823f129e0b545a488ca847f089c1678229128a183c2c1894a82df3c143ee816e846f147401e4229844e0b3c16a88cb1a663b044dc422792020b6c46289091a6626e4760890312020b6c4628d3313720aec05f8a6d08663282111cb031205084e291803c83fb37a401e41e782f2240416d88c51372) (ReplayFast.packedGroup 6 0x18dc0454011801a004408c434984da08d4870411982320d248d084a706923af46988ff509e604648d0800d058627b42a34349857626e4698800d0586242475e8167023246847fa83490bfa3414193837b807e18dc259850b191a34ac67743499fea003416189b912121cbc75e8fe90232468401286451cb639ec1a480630d2a12bc744832686933af469889b906020c9e61b9000854318ac20a81ea832f0d2442c41199a6218d408c8d31137209cc00682bb1d7a0b0c0ee8908823334c431a89b904e601f40068ebd05862bdc06c900108662432008c2c3008d00364dc8d3105763af40068197125209cc31a8011125a1b443d487c5023219643428687024a0dec00a8f6303ba248208cc7a904e6392c55c8766802334c40068197125218d44dc82730022206447e83ab12560a842c4811907ba1a6c3898427124a0f0c65d84c10262056419385fc87870464698800d032e24a431a89b904e60f7434d871309220f0a1eec1190022400415083ab125634c40068197125226e475e82bb07ea202c1ee43f59d7a26e40ad801120020a840cb89291a6210c465d83f4886334c40068197125218d42138af71249109e008900108660a8220fc4570c9d0f76005863504e60f2c45483dd15ee0fd21eec55d0abe0f741fac43312490f7631a8885002a02f40a784ef021203f42098e3b00c60fd47f6411985420eac32c858902310a861d5892b1a6200340cb8929137209cc47e8ebd057624841ee87b31a020e7c1ab8f2708761a6c344865905410f1631585071cb23d440db8ce087571cbc00643a98af60d1e22b826188c6124a0cbc011200230dc48e41778b5a130c24786ed0ca5019628389e8801b0044800800d234201947f48d691849019600691a10022400422289b91f56004480082051fea13dc0cb400d8022400475e82bb001a26e469882731a0224844288faa806f10dc249400d802240047d5861b11fa3af469889b9062600dc0bb89290c5e019449083dd02ce00347f48347001624ac5338167078a15747548260868f1ecc4198349066a20fc6dd84bd19e209746238600801b3af44dc81670a422ebc5db84b707520032032c065124905de0089001088a00dc00886df0c7626e40bb8833068e0cd46dd8205122e3fa41d589b90f623af40b380111a62141c1008e450b5e12bc00a855d04ce14741e2c357156d05de18981771f5500de7d58037002240046b4819687571d7c3ac886480cb004480084fb173100de75e8d3113720aec01b816702b605841e283ab078224842728a810ab6336441f8124806f3eac01b806512410eb65de91a080cb0044025c851200100de7d58d3113720aec01b8267037607ec0bf880d00ca0ed428e804b2341019603c807d21c9012e4dc8d310022400430d87b1075a24ac71286690d361724370841f1f0500de1898fab137200dc3d887b3001624ac64b91a0806f012c01b801120023eac30d8d3113720aec03283b504e62a2c1ab80151d9205347f48d69086216c42528ff507ce109a218c02506ea2af4495908d0e2101960088ebd1372019427881eb1c8a3d9a032c011200245247d5404b86263eac69889b90576167c032804b04e60f048d0817709ca24846dd84310022452480044e5a3420044253cbbd200111165de8920886313c41b4c10d0b5d05de0058c971255004675e8d31086205dc8d08ebd002208644904353a18a3fd210cca451fe907c65dd883482ef3af40088d3103e223f415d89b902ee1a1432c811882ef0c040ff8639043200fc139820302ee1a2438987af096a12ec495882f034a018c5ff816107960ccc603891683e326e46988ebd03fe0aec0088639007e09cc0e68fab03e222320ffc2190c7209cc12a80d90d7a06920f8c03f0c7244ac25a81a5032d07366dc8920802334c401f89b90576059c2858595039a03d400884b903be07c449687ab0a3a0f3c13681291e4e0d4a0f8c1cd096616540088d31007e26e42858b1b02ce0aec3bf81ff03ae02f4492801504ce07c20ffcd3113720aec2ca8011039a12e40ef84b3007e142c58d84a7037606cc82084450959073675e8595002234c401f89b90a162c6c0b382bb06d23fa40ff81cd04ce06ec0d983d3124a12b43d88fa3088b101412541cd821a142c01f816701ea3a2409581d7177607320ffc1ff0863075c49243699d7a26e42908baf1d6107fe285803f02ce03d40f8826d04023e8c31b83f3089607fc226806303220f6c05042018f62283c2da41f184020f4c31b87b11f45004628582bb1a6200fc4dc816701ea2c6c0a481d7124a0da42188a41089611140088fe90c6e15c40868fa300ae099c3d88ac303e110c669889b9057612e42598015176e099c7f4805703e308040fc8637161e3e8c3d881f08023142c01f8e8908961114095863700222caa1b4cd31007e142c15d89b902ce2c6c0a481d7124a101420484e5095a005402b8bb704ce0da47f48201032210c47d187b10b65165675e8d3113720ed484382bd0dca08622c8c7af04e6349c345883f10662162142c28505a602da2c3cf8313863f9c46b82d513da236a26bc52f09ad161622e8492856314945d3845c800f42cc003424787123cea06fc7ad097e0974123866f0e2a095406f42478f5a12fc12e8269048e037e25f87ad0e620ae415882f901be3292030c7411ba50176030805d0929))))) (q (q (q (ReplayFast.packedGroup 6 0x16562ca88d68187131439880c28b2f11842734595833a23ca262c4c51846161628285ff136a10342d445818c620d32240c4370901151e0868db6898b13144a38945186e254a29fc4670029131639784c48a430054084848a898b1314290853f186e257a29fc855234630dc7568abf1ba614ee474819d123514ae26483e90a551486290891d12de468c55f8dd3033a23aa290c8551d5911fe315913f114a095c23f451d92f20dac4b4450188c21612272c2cf184513164ba872f21e9130e4a789cd12a512be33e89a0894f344c49844a59312186c4ae43a98752042435c44979206140446244798a220b6c66e42cf859e144223bc57307e9118e42a8c22888b00343a344318c062672213c94b1d5a2482089c113025d098622d8260883f264c2d1899c87eb227427441f9831e07e21c9c8cd05b62512124c95705b223ea0fcc1b5177e0ad40fc814904920e4a0a1c94d0286252a1f5c24f13550f0e22b8492876b43144c841fb83f207ec31c8042875b10dc32a43aba1c61b641288e3286a70cbc1a943a982060dec59880ac846f0d8c57f414582b609cc38c86130f1211dc0a68145046d0cae195864e86f7110432741599ac6056469d887e860318bc1398ef51b5e077454084d90aea378a094c6390602018c0b08128846b056c11a41198a1200fc70f8118853b1ec414e8dbb195212e44194353809638fc363888f07d50d2628381d4858706440db81fa83e3141c086806519c1039e22b84970751012e71f87db0c9e115c2208437111e005479387ee80231a9429f400d801a0b0c00888ff03e234c44dc804b06e2223c20a80e70c5e0c9e54085f280df1b1c20f404b801a0b0c1938d31008e030c0f8804b06263af44dc82bb00de0f3461087b50c5e2a12037c06f200200341618327121234c44dc827307590c9e02583131a623af44dc82bb1176039e7fa83ab00df34c40f881d71d79004669881f11d7a00440eb90008023004403791a0802307c44dc800d1d7a0b0c69880470186244c7fa804b06260aec1398d01002218bc48484f30a6e0c9c65d80e718410c9e680890905f61af467887130796129429d40c3937234c40258313001a0b0c15d832701862442193c6df001a0b0c4dc8d311d7a00440258313053a24247fa832721890a763d890e10efa09b450741f180960c4c698800d0586011c0088ebd13720aec486834923420a747d58e931fea347c5228c3709e2242480081670f622a44646877d025607c214ec72f1a6200341618349234224347fa8a45186e2424800863705390d2600682c3121a012c18980111d7a34c44dc82bb04e60d242ff860f0c0640047d5803f03fe0c0406c85810e26058425d8062869334c400682c300960c4c15d8ebd137209cc680835312110aae32790eb086e018a0eac10d0555017e0ff8068809734c400682c300223af44dc82bb1fea012c8d081d5122630dc8008327218a3e0c48484f102ce2a4464681f10256017c3864327801a0b0c397914e844b1ec422e877c83ab08947fa8ebd001a0b0c3b08d31008e012c8d08c372002075c0ea4225801a0b0c11289090ec2012c14ecebd137234c400682c323423fd415d8c372002059c2858c8d1522011c0eb81f102520dec749424b86f604a2112c00d0586011c48a874d1dee3fd2025cff51a6200341618ebd13720aec139804b1a022424061800b1dee244a061c0e715a1012e7fa800d0586011c48a89b90096242427980c312260cd447f83630eb22bf44dc87af1a6200341618047122a00446e18e4a81873fd400682c30096242402389150e9a3bda025c00d058626e407383b480233af40068d3113720aec32c80c304e6065c1618047122a244c008890920da3402008cd3113723af406180111f560aec1398225009508ce0f589f109d1065e139883f0f5e065a112c03f0c7222341198202843315c46a340518f62209402888591666099c086420182ce080434740c38022003469882c3008e030c10c81d71d25086606191a1043208942fe42018f620d24349847904010896698800d0586011c48a802500223eac651829d03ae320c48642199a6200341618011229e26e415d86811fea086486289088433039c0ef40c3a3424004037cc371fe90046698800d0586011c48a8219018619cc6c591a113723af4682801105763fd412583270c5600fc285859f1102131400a82251d3201ba125cd3113723af40b082bb075600fc6468a31110241dc203824a87570c9c8d041a593e207aa061c9b91a6200340088ebd0586011c10c8d89122a3abc34289130d2204540d286870bfa1aac35482c907320eac00a813102ae039c8008ff509ee34c400682c3137209cc75e83b5121214dc5c280c2875734c400682c3008e086448a8eaf0d36443a10ccff51a623af400889b9057608643398d052342058461b90010c6e04a210cc3ab1a620f0c800863704310f0e00682c3008e245415d89b91d7a0d5c1b188ff07860f76348816106661c0a1e1cc372341086600682c31a62011c48a836311fe3af400889b905760f0c8d0812903ae059c486821912110f0e01f82730d22069406c8161066616021d5c00d0586011c2fe8915004a0eac65191a08253142401f8119046a03d400a81f1025216021d5c047122a1a147594235817a04662848a308187056c61080bd046a030c0a7408b807e) (q (ReplayFast.packedGroup 6 0x10e40eb80310e62011c4b78f7911d5021e061803b80621cc402382cf010e093c01d89b501be3c82043c08709e200c43d18476810f021c3988031008e0b3c0a180030171050e04387310062011c16787a30ae63cec7978259028613541c68bdf027e3c84531917c828700c40438731008e0b3c06880b9936a3c82043c0310f46021c0f985d1028613c42b98f2f04b22e7426c838d01720f1a0a1c03103e61cc404385d1008e0b3c3d185731e5e2e7426c80b910aa3c82068c7a101a1037e27880310f463cec798824704b20e2c6e984b3108d00ee13280870d9e0e22018c73105d2037c018803b028610e470a872f03a2457a174c72f05d10cfe0e682c506950ba601880df0076050c21c8e1522310aa626f894c838b14d4234419391d62aec4b8418592e613cc4c641438076030a08ac57d0e8d00c639780df007600c44ab8979132626742798f73231e2e644968b57134903a62dc8663030900c601d803101d2251c4a5894d02862f1c2798ecf129e1d1c473823f14d20d5c13c81d7224503a60188193004a00ec0748989038a25ba074c03b01be064c018875701d2009408a81c589e62e0c29387570f0a0e6c2c741158076037c0c980310eae03a419f803b055240c2074cabf12da13fc4758bf510a22b644678959123a0ba41fd4031832603a40188951146e253a018c0e9032600ec27f833f09e600c2074c0e9007604544a540e981d2109c21a40e9832600944b9875515b224744b9875501be00ec6d2878512660d5c39881c501d110d601d8193102a2624154896c838b10d40e28230867f26244c5860312962e6455f833e85532f2455f88d3169223ba0d5c9b31b0210e20c9c2a9032600ec398823f170608fc0d5896e8553064c01d82a9022b04544a342a9832600ec246811512dd03a60748b73038a031c54080151aca1054154448d8326037c01d8731047e2e0c5fa8851119e22b44ac4427807604521fdc1bd0a31064e01d89890326262c30183fa832700ec4b6894b0aba037c398823f17921d1c61188d309e217fc11941158e6208fc5c140df8076037c1158193084e04544dd442780760fee6118731047d08ae4a5898f1316464c75689ed186608ac490419381be00ec4da8f8303260d2e4a384f31295064e4da8c231f060b6419f90c503260744475433f884e08ae0e888ee82df08ac4c7411597061ccc11f40df80761cc411f80df02f213cc4d9843903ae1d8c7e540df92da25d44a38bbd18462fd44ac8621119e075c47540c38e6205e2046c08d0b8d00ee061803b01be04541a584f7067e13e4397873122be05bc0e782cf184616540ce860311a905be2f9816e867f030c06f872f0e6200ec3d6833f150e062c31682d71206257c4a2887111d10d2e397873106960fec1a5848c8a23424c49d890d0a86277c11e8b58891b1cbc018c73100610d2e061803b01be1cc43d68a87031634cc70941158e5e1cc448282cf12de04540d5cc6f12e10456397896f0e6224144a3833f150e360a06fc72f069625e44ab803b0186267408a89a5091a13c427b896901be250c398908b03562452246c34b133a04544d2873121162df208ac34b12f200ec0618b571a3609242468f20803b196441f85c3022a0072246c4f710ce25a21a5c72f00760d2c297894712a225344a786030e621444790861709f21234465452f8a5e0d2c01d80c30e62176c2f78f1b22fa00c427c85fd0c0617ec46a45fd91ae17ee14788c08bdf3e0c27b816fa2be308c167816f120514be1a5803b018614bc8be850501bd14be01d87310b322ad206fc1530f5a12fc145801506fe14bc2da80df107e1de464c452f941e1dec2f7409f899214bc04f45f99e363c822f8c3ff0c06185a018c747006232822edc0250ee237d21fdc94d129e14445be434b8076030c3988867069610947e5434b969211e4191cdd30e8d02ee15d84791a6629b405d824484d32b8c475403b818600ec398800d0bb61cbc1348957134a24544ce8323128606ae43881ab11f50c8e4ce860312f23c8422484f912d20c8c46f42698186176c01d8731001a19d43d68269128e253448c894f1202180c13d8465128a12fc79084f911960c8c3eb8c5b11ce18e45b78f49141e043482b43238a0a19d47e1828b03a909a606185db0e6200342fe85f10eae1cc42fc41ab92f2030c3d6899d08922df44b484f109f212fc31c88df057a00fc2028055089a0fec595834b0dcd00ee06187ad0e5e1cc400685fb107a255c4bc899d125a26ac48a827b0bb62694301846512d2332478b8661064612fc282828b09f2110c46f87c703aa00ec0d588fb0c7200fc15e8269089a101455883fa8bf7030c398872f0bb617c400680250bf625345f8894e8bf700342fd85fd924631bc49245fb8eae17e60068747184613c480985f39cfe242a2f8c7ad08ba1184280848b20ae13f42cb84ef0a0e023a2edc0c30e621cbc2ed45e98c5a39722edc00d0e8e308c27885ff13ca2bdc6e98425110a075219fc6b30cea1eb471f90eb141e1df419f84bd15c218bc42145d5801a3c82222c7310889173e162892c8b9b0b1448d861b1245030e39780c282df11e405f87410e5605ba2e4c03f0d3d16a64df8c228b4f27342d2cadf11e5168e4b88afb12191686782837f118113164e6894e8187131406187310b31167e472819d1191166623c819d1a65) (ReplayFast.packedGroup 6 0x162401c409f80620cd42a24039a2fa31346e98f211496044401c899511aa242c607895e80731b7c0e780391206243451e8b9502fe06a40fd40399ba614ac369809f05aa110c466832d00710446100890e811f005c05780310012023a06ac0af0062002400b80d5011d037648a896911be303c4d240d5806219d413987af05ca050405986b9002a12dc73740b382be0ddc1e9408fa2fa374c2ea4017826a02bc317803104e61ebc04781d7081a2ac4419801715021c5c7b68d3c802f2c8c6b68b728003027427a85350a72136c16081890002005c05980d4811f04d4057862f00620ebc13981df001a10e4047848912f1023e09a8031015e09cc31781df001a055c1d787af011e065c2c883590452365c34d8a81028a03741ab829d0cf604444c489231b3a24e2088c78b08920442047c439006209cc31781df075e14340478259053b24544ce896908ca24b2047c157011d0966006825917a6262212cc2591172240a12cc00d04b22f4c4904259899209ec23288030b81023e31788850b8a08c42098b73011e10ba09ac0af04b200c4139862f0012077c0068dd3026a25bc2428958826b00c41d7829d026a267214ec0af00620024139862f03be00341d78135052311244b442598062065c1788300826b00c405782730c5e00240ef800d0f5e221457b810d002a057c2a9834904c6096449188d51216027414882d706c60ac4300857902690a46018833504cb223c1e842638062057c22e848b0c0203f441f4259801a132412c89031006246c13d85c084b3003422441df85ca2d240218b3882af00c43d786b30cea156a070c50503bd036e01882e5066a0db443482cd177e38c464f8de5043502be39880518e5e014401880af000a036c0188051015e0384023830d050a26cc14840e180a202bc01887a505ca1ce206dc05100621e9415740af815e26d40068c22815f01441d7803080a31cc402880db135e245414280ae80a3036c4d7803100a2264c07081570bae2694522897882af036c00680511549038606d8051132626bc4ce861501c1036e39780da809b15842c6858f088e01340ab422f95be23aa0f3c4390e8d05be1138c22800f3d5400340db80a200c41178999131e096406d897509e622e44b280b503cd036e11789991222442c11780db04b201445a489b502dd09663988051045e236c4c78cff122108be398822e848f00c41b68e30845f036c0288025006208bc13182471c1a24e43fe8b49136a3e0c279896e848f096411780db00a2009412387590ffa2d2437a802517d213c43f64247845e036c01882471c1a23fc14289c4848f098c12c80db045e00945a486f5048e19ec5de89310f0215746d6426384b208bc06d8051004a262420d8d5b12123de44778b490fda13c48bc42598062036c11782e700a2009412c8989048e24e43fe896f09e609948974247845e091c06d4259845e036c0288025006209643fe8be9087208d605f8263046a1ca426e42658b02052a12cc0db045e185412c8247218a24ca131c509139d096611780db00a20094018841b048e24dc3fe8be909e20d146af87ec848f3834018422f845e2354485881312dd08be028822d93662fa2100c2d511b107ce46782d51209047e66a8f8281b7014401880db023e26644c781f3009221444b241f38402047e08f80511312036c01881f30092257c27d91a283e7047c0f9893900a2036c012800d0ffa27344ca81d7029507ce06d803103e626641168049233d08b60f9820181b600348868c23136a075c42a41f38e62147c08f8201001a07ca100c05101b6044c01841f380a226240188b830721047e01880db00a2271400681138092052a03fc23100fd030e7c18ad501861d1a06dc0511366036c494880111b5036e02889b315a9030e5c68e9080ff0f0c290406198ba223a028c72f00c2030c4bc803109f2237c27b8969115624540b389af133a185427887b100a207cc14581d500fe36ec507877704c63e941e8407f80620a2c0ea807902ce01fc47d87b10b2616bc419870d08c21964412822f189616dc4d2840d1aee0bf468a80db0226047a0f9c061018613c44bc84f911be13dc4b4805111f600c44558915133a26bc5d889aa80a300c414e805104010186397806082f325d427b8964810f13c40ef8dd280c305e401887b100c2021c0b382e71b8202fc022872b1eaa08b20efc1530a29021e0bc80611a161cc40c28c2280c3030c27881cd00c2073401882e50f62021c2d5854f03be2f047aa41cd80620504086408780620b9425984b9010d061679480b6810f3d540ef407f80621ec40438571060601fc2d741798e6200340688ab4810f00c43d8888f19be38c4507808682db00c43d8845d0a0211842cb85ab08da0f7a0a1c9c511a9037e4ba81e509ee075c4b240c38e5e030a043c08710f503462c28854818744bc2228f831a163b8442a40b992e62764651408780620cd41b8877d061603ec41240318e5e00c201dca33131d00c601d80310e6208fc05c808703a2108c8b140b98e6200ec11f80310172000c0bc81cd018613cc3c3898881870d2c001816c817300c436880b90186132488140c380621cc4023803b010e073413d86d1030a1d6c05c8c4d0e8902e6398803b047e00c4023808713660d2c21c81cd03ae02e4279898911de1e1c5a280d1062a0cea05cc03b1366))) (q (q (ReplayFast.packedGroup 6 0xa1401c8914803719d401887b10efa1c3425e8ac90b56057c2cd83c10daa005200bc031001e1ec4000801b0052005c038801d016e3c8200ec00f003600a43688001006200b4075801d13560a1470c808d0cb20892038c5ff1e36109454084bf00e100b6007801b0072005c014845d00621ec40168997011a0894039883f124605946a08569132a00541358b0107a102360078017000200c43bc8f210bfe3c6c5408e9e80e7117401887b1044a15e441f81650ad23d541e8870504d614fa01cc00100620aec14283bc805b003c41c802989e205b200dc001003600b4014808f11f500b600d808f133900a600d801d005200b404789aa805b09ec000828500e6023c4bc402980020074142800f005a00a41f58926805b00c44bc8305123900a630e800f00623c8427c8029011a021437e892c8053231c12788de803b011c48a401b8062003c3d880010efe006c14d800d005223c447088eb04f6132423288e9097e08244618167005a142c00e8dbb0aa2283c750883f04e20c0c36e825d07a100a600d829b001a00e44858997005225ba04ec88f002a057c1e74029801e00046a08995005200742128f5712bd0076285801c8053003c000804111aa2f3c2ff8425097e00a201cc01b0c3a00e2030c03102ce1ec42838349021a12dc181886e80730a6c0008ffc803b00c40b387b1005a12fc3168853141e15e46c7401b801e0004018803902ce006c47888e3016e23ac1738375005a1124474401b801e00c401c81670002006c485892312de0a141738375005a3d0c4af401b801e00c401c81670f62000430e801b066a07d400e828500c23c8448e84f109ee0754145891a80c30b9c2a2401d806223f417383bc8037003c018803902ce000400d8973121e249c14282e706ea00b422489628037187400780310072059c3d88001011a0aec00682850e760dd448288ff00c200b4264890307ce135c51c83e70062003c01681670f620a041418c6d002a12dc2d884990b7200c407486610b8e007400d870d07ae37ea046c00f0062059c3d8883909e20184046891d05ce1cec1ba8368811b01cc27b8e7504fa24c4043c2e704fd0186018816711fa241417384f706ea00b44814039801e00040188185007223c447188e111d6230c26484f9013a17046ba8869048e2df447980610bfe10942ac884514be20fc07d801480c300045c788c2807300040c28039132e25cc05488d88073003c0438001030a00e446788c511aa232413e80728073003c000818500c2242c4b784f900722f3c146842480c300040c28041001e1874030883909e213e41468b8712e216e430b85c707fe0f8c017408780620cd400081850f62027c46788d5118e18741238f2113ae021c25f808c813f00040c2809f12462474054c61d171d027e000809f121625bc0548bcf051a3c6a054c96f000210945e7409f848e00c419a8001030a1ec403084bf1072021c046c1f50ada059441f4061800206146e98838801f1cc400740519366012421c400f8e5e003a01ccf1b0e91003e007800d000200e402884f300bf09a44b7405180720144047800f001a00040308d1b00bd0186007800d0911017e5b48978807301440478031001e0034000898911de2484484896d04f600e44c58073131a19d402f86b31c7e0cd43ed81e1038e01841854073830e18742dc808d1e4100e64b68909001e248413d8989000223bc0c3861d00a2023c414800d00620e643b085b71896017c17d85c707d20882007c7310e5e00c405787af000201cc04f833506da21a41238e0d0072327c40689b3030a07d41e88271043633045c98fbb001e03041be86ff15ee17e2039c0af000200c433a809f066a0db4434824706fa2aac0398215024237cc64a86b903922e4a04fc0af0152000474a805f850a017c4ce88fb17b220e202fc05f13d624e4472833b1d9d01a627889b30a46273c05f82e70fc2351202fc7fd126d00e601887af066a0db4434809f02060424173883f02d60df41e8827108dd005e23382628013186c48d4001804a1cc43978009002e02bc047803104e61ebc0008197007201a44c9899d12d225e421c917d0baa02fc39489e300bd01a60048031015e1ebc0008197007210e4088405f846213bc6368f0513ba00542488e6e807308d402f40018012005c057808f1366000448a899d11be03544d24001815e023c00b800900720374034868d006209cc31c87af156220cc4d9800108de036c07f8665132903fe00680fe81b70b940a083d50462327c2454069806209cc31c87af156220cc0348fad0efa366c12b8180800302bc01c80dd006209cc31c87af156220cc20c80091366005c8c18017001202bc01884c900020b9406d8ad106ae29a44c4890907ee234c50282d50b81000626481cf001a17542f980011312355446a40018c06262c492800111ad037601882730c721ebc55888330cea01a469386b9164635b45924039802e02bc047803901b9044600b917d159d00e600b917d001226cc5674009815e00240188167032e0bc4283837515921c32004c0af0062002400b808f0072037206ac2d516f9023e01580308073035405780310012005c13987af011e0b940e680b300721174280848b09fa13bc0a0809f1ca215bc00a4039811e00c400b80af001203546e9803912de25c40f98b7c807300c413982e50012) (ReplayFast.packedGroup 6 0x11846d6803f0a1e24b41f9806318be066c13781a922c9026e4bc875d032625a2013c6df03fe026c013813702b3241444c8902826f1b7c03e81ff0136009c84284610b12056416b8c230e8e10ac6e98741026d0b5e811874682b31b7c03e81ff0136009c8428461005a19cc0ac82d71846108c4b0889912e10b5e497893b11ca0e6c6da852507f2245a0acc58905ae308c3a38dd3033a1f5c20d813706a1026e1128159039e0bf2013c1ff004e2414486890111fe0d6c04d8ea484d3149433f409b80fa026c120cc3311c1026e01686730a0a18cc25f8f491792231415e840903a9009e0ff908500fa11842c4809b0482308c1fb8423133e253c849838b004d090604d81ff210a01f42c48c2305ae10ac1de813784fa1f5c20d892504d2090409b8566877b141423085fb011e165c274845908be0f7c7288212813707fc842807d08c21b7c3228c2308060fdc211894f01360ef2211c3310c22238c47587411026230a201c1ff184600b4322908500fa162436f82d708061f5c20d8925129e04dc1de441b86620d9448c80278136009a201c4bf0c6619cc7a480e083ff01f401681930806241448681ff1205100e016807d03260fc4016807d03261ecc230874709e2374c6c6902283271ecc23090570326117c34844018a7a24321fcc461068e124c27e844109de031c61a80c487e307841eec20904e31d740e441ff8c1e381a0c9c7b308c2415c2ab82710af504a6308860f11d103fe33980fe824f1d1c06dc0db087101f6016807d01d31d1c21c843d136502564a38c3311d501f603e809513162aec477409580fa2e0c0c9407d954a01f4074898b12121d1c4a581df12da074404a892081d301f406cc74709e60d2c0e88905041225c448e835d109210ec2f08c2280fb0fe41c88b8307e235ec0ef802d08760d5c3a3839105f609cc31a84f9087226cc07482f101b207fc1ee807d024e12ec09443f187222e0c01686350ce61d1c1c882fb04e613e421c89b301d203640ff8e1c87c30134075801f1e4e116c20783f107c103ae1b68e0d01d50fe61fc898b126e308c3a391810662037449043f987f23b0a1fdcb8304110fe65c1897118461d1c198843901ba24721fbc92f127630cc47243eb886607221f4c889049d0f9e198891a87cb10cc49843d78a4a065a040c5250101098603e86b70d4506e62b581b9036a0054667826101590c261b6830887a3159457f43459832197c5e5885f06890f3e3688529078f000c04843c383761b241b782151c450cc65ee85e10661013661681412041002e005804c8783002c7cb43bd8016144202ec00b1cc90006000805c876b00041da43af80021252093c001024d0ea60058ab68107000404142b780020ada010c00100410e76000840287370004200438d800221ca048c00b012109060058240826f002c09b40278016009a1c5c00b0e95039600080e48713000470d438780021d4a1bfc0011c710df60008bda8487002c121437580021bda1b4c00109410d8e00583f8824b000409243598002389a1a2c0011add0cee0058a96866b0004302433380161ba2196c001223d0c360009040823b000408e4139800204e2180c00b100d0bf60008daa85d300047ea42e580023f3a160c0010cb50ac60009074855f000481a429d80023f0214bc0011c910a3600588a88507002c2c54133801604ca140c0010fe509a60058a7c84cb002c1f242638016300212fc00b0e59097600589de84b3002c3c0425780021eda127c0011351091e00087b4848b00043dc423d800224aa114c00112a908960008912844300043de421f80022372104c00112ed080600089ac83c300044d141df800226420e6c001136107260008966838f000434b41a58002266a0cbc00b0ec9062e00088f8831300044a040cf9bee033c5594187813e0c2c7f8888f0462115c1094181800227144d640ff8f661ae43878711096e03fa044c0010c6207041c3808882e7000457188f882d706f40b58c5d05fa00541bf8d7c82db0694030416b8212031c23583810fe2053a0acc00112aa00944a0903504fa0c546158da516b2026c11e839d0fd2087c12f415786ba05ca081c6b30205012e32c804b009d05162128c22826b18bc4f486b31ac6441c6218c93021a3a7427441118cb2056402741038206194200dc1650035040e25f862d0ccd03fe13580148137002c04d40fb800226d423a40eb8e0e3b4a074c8d31c1a24da033c6bb0f52019a06ec1171365036e45689b281ab03540c6404b8d66012a046c7b30119035626983be818309cc0f487b305ca02cc0fd81b9167e04345e040af80161ecc3c986591cca1d94230852520ad02a605f87291181027e08189f50751025626585e2811f118428284bf20ae16b424587b320bd02360b3873b118101ce2968da680e31acc3179107188607c2030c46109d100e630d895880631e9c35d8f2e805b000439a40298882160a00ec4611b6d006e1998264802f1ecc13982e501660912007c2730c5e2cea005c00b000300943978731015e00c400787b10002005c04a8675003a00a401688e111d6006c6dd8a0f179e09c401c88c28037006c007402d8062003c3d880170052025400e867515c6242c4b7802d1b76283c5e7827111aa00e614b83d11f4a0182016c031001e1ec4014801b95de006a014c0010bfe062c78d401d8002)) (q (ReplayFast.packedGroup 6 0x1ac01380ed0212038417c80cf0253031c1c082b281c315d407041098a0a18cc25f80cb02a62ad408484c91a5a178c4634109923a21241ae85e10875032e282857502ba02f401f85ad0002032a076c575128e34b446580e1817a2a32065c3f3211e03b2040c01b0102073448a8957004e290c4bc40818102100404080cb01c225846e388f281c3032c040801b02523f2a06ac1291569032e04080cb19f21d1a065c081003601ac013807d07ba021e19185a1026e13243a384f7128a178c48d4081803602044868901048201f40168081120a006c480890d032a243c0438bc91189021e03e89010bf62dfc47e408180fa14140168633097e006c0358027010202bc04382f90082112c2048405002a032c067c0cf1a5a2ad430888c2819f0b2c4a340cb8d7e1b6a043c087045202561048bc9043d021e0438d2d1486232a043c195128e25cc6228505128e0c940ca89731096073c14d80e10472158c51b85130aba1f9c27383ff02e217b2040c01b004e02bc016807d004e006c04082fd005a01f4013801b0102025455a86111486239a040c0cb0c6612fc20c85890bf60af420480150102021c057c1e112e2290c4a74087810e0e1c1f440878e8e021c52184c912a224642dd827b04bd021e4a38823123a140c2f188490ff2133c26681ad0a8102063398f48803702044d2802d00fa009c035801b03b10206040806b004e01f4043837105ae15d40af87b30a0e02f47e885af029e12f409083ae810f0204035807d005a0c8c3d98167106e09ac7c290db155d020603e802d00d6009c00dc0ff0c661ecc06a80810036010413f80871e4e0eec6e5401b81aa141431984bf0f66112c1f98409075e0054135801a810f1ecc843816703ea0432040c0d50a0a1ecc1cf827303d20ebc0b28303003501ae0138081021201ac0f083dd00d6089404081e1010e01f41048813043e15d4282815d017a308c308818b0e8200fc1c780ed195a053a035c081004e42142a481510102021c098802700fa00b42df848909e201ac0a980af015a253a057c0af156901ae24490850b121064067806b210a38144b8406b89120d942b1806b0ff6381428141518102064c0134081810e01f404089a501fe0762040c08700fa020448680ff0a790206043807d004e054404081e1041209c407fc7b302be03fa040c48906362ad40408cf90c1e38144ac408189e20c6c040904a82a3057c3d98adb01ff12fc073c5750a0a16ca043c08707e2021c200808701ce14946038ada815f183c1f34087804e021c0e6891512862cb44bc408780fa1414016863301ce009c057822503c20624104808704520abc18a83a30742204c0a8825b043e308c308818b057a00fc204840507e600541d7812b0b9206cc0c89164810f08240f0863301fe0ba4611881317ba1844043821e815f01f40738525004e05b44868775120a2ad430880af11c105b6603816c819f032c27c80ce832b18cc25f86730d72222c389828b1b460052043c08704fe0bc4471416d832624cc49d8ab51026184446488e505e209fa073c0e702da07644d2416d81ce01f456d84891ba633e455a860f0c220cc429d40e780fa00b401380d501ce08942a588fe81cf00b403e80d50a0a009c0738fef005a064c0b690850e8e3814067c27d128e233c1ad80ce83270624499852d0735039e016807d01aa009c0738109839a20c44bc40e7805a01f406a8505004e039c084816d8c6612fc0f08229055e0c545ac83a304b605442d6855d146e093c33986b90345042603e8027005a03540739085156a04242ae8da51c0a251a084c0d50a0a12fc2d681511a921f5c1d1894f06622462073c189127624cc49784c91846178c30889170bf6239206ac505097e1ecc5a685ab02ca0434348826b0aad026e0dd901c804f01f4013802d0c4e026c00e83228137141c0b6408b82da374a013c07d005a009c4d289790116255c48a807d005a11843ae87471846204c619896909e217fc46f88fb097e36b428782bd007e1a4420483f300c609bc0cd871305ea09541a4408b81362692013c08b044a2434482802700fa00b423080d51202039c757875d1792240c4628dad0dc60f2206ac90d00fa00b40c9875d1205022e0ff807d005a16fc045897101aa22644b040d5929e0784230881311ae36b4056c1571249022e0df81ff0116082417480ad11320722056c07d08c2204c10f8dad070e0ccc11e408b80fa11840df81ff004e00b40ca808b0eba1d1c4b18dd30e82432a045c02d00fa009c0ff81bf032a162425f8633156a1d1c4098611015a022c04788d91186117c2bd86a7079239e4348826f03360d5c1ae835f06c2159c38985dd118e120c6cd8b3f0dba09441f782b9082e0312045c5050c6612fc2308dad0a1e035435383c906ba022c47140d581aa249a056c5050c6612fc23088cb11ce143c045c2bd007e022c204840507e6312403182130336042463380ac832b251c3b8813708c214141e4835d123a36b40a9859700c2023c14584050af603140ca90c8837f009c03e802d01cf19cc073809f08c2122c109845f0af61104155820f0d72395c0df41ff804e01f4016819303fe0b5e6e9848883ff11843d981671fa2141c2d784bd096e15ec793888f1a7104de89d8958804f01f40168027134a25e44a1875d12d212fc319809b1fde255c619850b11f6) (ReplayFast.packedGroup 6 0x802026c04d000a01ac02985a700a601340058005184627344dd894f033a2f2446b4053809a002c4d0874703ca067433e404d80160014115800b020e001411f80d90099005e0058016809b002c0268341000a08fc611404d801623cc47b88ef148a23aa00fc46103f90016002801f040a013411280bb001a014c14240bb809a001400f800b040200b40548d130391020e1b383d0809b002c00f8005009a00340298285030a2454706808301ca23fa029c0050bae00b2026c053009a0014016801f0152308c30f88cd1a5a2562054cdb7081a15d40f74053800a00b421e80a9009a014c05d8d1312d102ee0058005003e00b421e816f0a0e00940eb862b054202ec06684a7111e0e44611861f0a5a075c70287ff0626258c55583c303e103365ee82370d3615741e240bb83ae246c7a2891c8153007c2838005005a002c00e859700c2104c20a84ad03aa05bc178862b04ce0b0a026c00b009a002c002802d011b1d1c21e817880a7001400f802d0106014c2eb808d1a5a08ba046c5d715be230a041c5d71b0219b2029c005005a175c0058e711c1a013646d8d2d12e9009e15b838c803f009c00f800d00a500ee65f81970a5a25b2013c005003e003401d401f800a138c01280270ffa007c00682851382061201dc02d004e002c611843d044d009e0058005003e0aec0068b491dc227dc66a91a2803f0014074802c800b00140138083001a243414282d50152235a002c0050076009c3048083001a3e0c00f81851b8202fc022872b1eaa351200fc19d1d4500160418005050a00ec3048083001a0db4013804d003e15c42078efe800b020c0068027011a0a1405482d5000a237a046c08d01060b54169803b001a009c3508609053600942cf8f83051a0d942b184f10aba159427383ff017503062308740811b023404140bb8bd617940ba81ae811b0a140068027001611843a0858709e2165c0678dd2810700ec2d3802d0076009c4e68c231822020c2d1403b80162684488808d007502de2b5834700290236046800b1222009c05b800d05aa236c05d81ed22e902ee005808d225d02de046874681070bc40b38082811b002c48889a10076009c016800b03ca0bc40b38179010718dc1258118804f009c0058083121a208477540838016009c04182d511b6235c4d989ec8107020c01389cd0b95020e013800b131e33fc46d403b850a19f2013c027007634c404185a51a62002c33e40839a62002c257403b8952009c01287fd00760a144e0403b9c1a002c08380271cda273424e4027804e0034005803b001a1d1c00584f316b501e6005890d139a2442013c2350016006e8b98454802f07844e682008017006c00b800d0176002a00bc0790016006c0068017016e3ca400d800d001601e4013802c80f3006c11f800b003600345ba82851212076c00d800b001a2dd41428909030a009415d87fd11fe0e147918f410d7a070c8068411025a038c48188511215002e00d800b008e0b3c00d800d00161ea415d87388017002c00d800d057601ac0468185010624340168079092e088a050c31f0a6642b2041c01b0576002c035800d011a061416a88d7005a01e44668dd3160501e625f85050f26033c06085d9068501ae2cc800c8017006c050806b001624541128909118a2084041855f03e637f4066858e801701ac00d823f01420e6401286df05aa237c469821f11ae157c29489b30866163c121800a80d7006c15d800d005a02840c2823f04e6038431a802500d6010c286903d0462139c27480c71fc101ae00d800d047e061406982bb04e603840678079018e0314035845b02820052070c1b5142501e603c823109dd034e1b683e0819f10142048f55003d028600d823f001a009470680a11212243474a811702f5028600d8025001a08fc70680bf00f200b415d8285022e10e405080cf23023e0a067c0cf07d60782067c529019e0d6449d40cf8a52301c1f2400b8266002a050c42904e618d405f823109de350c7aa849f081e124438986910202042a03cc23f001a1ca4069828511fd006e00d80a10f4e15cc03c80cf0e8e374c06ac4bf02d2039c09f8f02819f006c05087a70ae6141c1fa40cb8a5225b2050c0a107f6077a050c0790036011c36880a1064a38143f5896c81430d2c3a3408792322b5c1df408190b63bd203ec9711706262a03cc02b003501ae2028cfa8037009400d4027802e1ecc0b382e70e76009c03d8384804f189c54080150bea038c25b81c308221c3c806869101422cba00dc02d00fa006c013807900d615d46db832280f300b43138af7150200542bf90c3166e0c6444290ed008a0bcc19186271cb2141c4f880f109d2028434881a2804f00b403e801b004e01ac07f8079039a24544bc896911be22c45e789430c4a155447d4079805a009c07f85750aa61222035c0790c4e2bdc1a440278f66189c57b8a81002a15fc86190e5166e0c6472c85f50de609ac4428d19097a0114348812504760bdc28389f10235006e013807d005a020400d89a503b212fc3198979184634b430888df019623ea00dc0cf02b2006c01380af019e006c035802700fa021c0e488990411021e04380d4819f006c01380cf015e2432067c07d005a18cc25f80810036009c067822505fa08240658813043d033e03e80810036033c070859c819f01f401680810036)))) (q (q (ReplayFast.packedGroup 6 0x11c0678ba101fa046c4eb917e82371ecc0f487930d3609641e4855d06ae0c4482b40fd923a0b2446740cf800a141c0b38ef51176033c0a68397036212f41dc8ac8819f00142a688ba808f001400b86fd00160aec13987b30166050428a8dd30e66011c7c1406991de0b1c4904017800a005c0348733019e03de07b800481ab248416488d2819f0014399801700d201248bf4017802e01a402c8f7c818f23bc16e88d2802f0014034873322fe00140a080cf0e6609cc31c8017019645e40488289018d033e00290210641031e25a86b70e25005e0028235019e18e43998141046213bc0638015096a005c06a849b0122149424940d5800a005c139871309460a04239845b057e373c83b40178d6e005a034c06900a20012007cb61001d002e02c800b034a03540c040e7800a0b840de8a9916922f9402181f90189035600581a50412035422481c881c303840cb4031874a374a007c0050f5603f2005c05901ce118c00780e7001600c40f34067840a019a07ec2df06f22d9413b8bee801f039c007846281f3001416f82b514ca13bc1bb8ce4801f003c07c804f01ce308c07e8c150233251430d894c801f039c0078144820330fc40f400f800a039c00582eb0c5e09cc0f38101001e01d40ee8042820300143d98273001618bc17580e7020200140d8874709e201446e987b302ce12f46e585b4822f3dd430d8860811718bc278808b01b5040645d884113ce010c0af8cf1101103f6498861b127103e6073846301ce051400580f9229604d207cc0e703cd029600289f50d6618bc4428af71886396400a80a501f1032e29680ca80df01bc07e84610692141c0b3848b006e1b24080817681fb00143688247098e12040d8810910b205840538267025e03f400a4109800a06c403182bf04da2c84051410186f60404031905b041a121c00a410186f603f4822810081db001451d88950386015c051900e81d31acc19540e7801610343a38c2309e203242ff81ea81cb114c6d640e3800a12fc285873305de00fc89b844d08fa071a070c3750a5a461a06ec005097e18b428582ef007e0af42108355080e0374051871c81bb2a047a3801481b300140de82e10a31035e00281e90aee210206ac00b115a2752069c04f019b055465f894a8177001431682df0a2e1034770800515ee11c2057c1791f0502b60028049016a048a005c00500161ccc40d408d8f4e12fc31c850b057a00fc74b844d07b62ebc80b401d89c20012005c0050e66002c02c801d0006013c0468c23015a180c6ab893a815b000c0278939182a2532054c5730f4e0352046c02b0039021e395805680fb25c427c88d680f300140b382ed0a0e03ca035c55d04b1016e05180f0803b007402cc7330009007600e800b00b61f5c02c8995133a253449c89cd062e308c4cc85ff1e3645f40358989000a25bc3a38bc900f22352035c94d05060f0202cc059003a002c02d87d701ae3bcc4a78971062e308c4da917d00fa141425f8e0500d501e602a82bc80d7253c18b846121be09a41d1405b803a016c4b780050e8e308c27c917d0092235202dc059003a3bcc3a3800512e233e427c804911ad014e0028933204613e402488c8809b0304026808f08be27d200ec005003a014c4b78c231e360a1c69688d480b331bc4d24053803a31bc4b88c23136a3c6c8be8d2d0bf9013628281530b2e018435c8409080a41140624047936a3c6c8be814101fe1452016c0050a0a054c85e8596803b458c00e81d10e8d009e4c582ff21bd007661189b522fa03743a3401788ae128a006c4311349002e0f08c6f0349001600b8005001600346998b4908f1002e00e801700160014023802d1222308c30f89030c42238448a82251dc20c643718db2803b014c005801d040200b400b804d0c42187c0c581c903ae02a40134053803a002c1008005002e0b3c61186210c3e062c77081c8803b016c02c801d00a6013430f896912b2290c3684053802e0014167802d0c5210343a384f10b89007602c801d00b60014167802d0b7e005c2ef806b00a60132035c017003a016c002802d06321a6c03580a9010d01ae1ae833280b30014167802d002e002c046820a80a7187c0ab891a803b0014167802d002e002c00e8059184618840358053044e0a9447d406b803a00141678c230c3e188400b84e30159016600e8005059e00b400b800b0efe0134310861f015a014c11388eb1b0234b44614053a27e271c63c88a4803b007403c805a803b1b4402d8017005a002c026806b0c42187c0568053044e23ec475801d00b21d8a056c005059e009405680bb015e23ea05dc01716923b844eb8746815f002c65940ad802e002c80a8ee112b101ae02686d100b6005c016800b135e25d40358053044e007402c898e80d700141678017001639b406f848880b7001400b800b12a6013430f8945128e188447381d71026232a029c6d1002e002c0b5847e809b00142724017802e016c005804d00a6005c02d80050da202bc035801700b6013436880798016290c4ba406b802e016c786804d800a005c02d82cf0175005e005800500d6013406680d3019a013400289b9002e01e401685bf1e1a02b2069c00513721312066c04d000a26e400b8079001626844a989751252178c0c684d10e8d02ee00584c280d724544d289af1e1a255a029c1e11e1a) (q (ReplayFast.packedGroup 6 0xdfc16d83888143001439980a0814b1f0c748861523310286052800b0022028400387c303ae215472981311a3d02960058011014201343eb80070f860e7416289250d420d8a050cb49000a1ccc0028287000e020e07d811c80ef431409c4011800a1ccc008407591d20b1c48d40658f1a23aa01bc929058e23da008c011000e002c6858037024a004c029c0c91f05014646d82dd11ed00de00280070022014c0248643008a002c15d8051006e059c283806500f203d407780bd0432001400a90e521da2c9c14983ca80a71bf401b4051800a00dc00880070016047437e88ab1daa0dac1be4037800e004468587d1000e052c0028007020e002c15d80491a8602fc7a9835717da00a62ae83a88027005c82982dd07b10046003805100ea00440648059018500460028007016a0164008820906d60722008c0050e66001405a80070a3a001400380b510aa3e0c0028051000e037c03a8053016a009400880b91f9a13dc6b0891a80230014003805101be01d402980b50026004427b895f123619a443c855d00ba00a2008c0510026009400380df00ea014c41189d912de2bfc12e86690aba00a40418011063a30e40508531088500a600280b50052116401b4075800a0144003873300ea032419c91a280eb1bf4009405180b2001402880070016006c08e80b506d601be1be896880a300143998013000e26d437e802f87120ecc08e4013800a1ccc0038013029500a600281b107fa00cc014806f021204ac0908f0f0215004e0028013000e012402880c2802700140098007020e1ccc0178855023e2d24009402f800a09e41ab8075037a18c420580a50bed006e18682c90711004e00287330026001c4da81390d3a0e22009c005000e02d400d4007801600bc0038013009a031403b40cf8b9a0462062c00b137e3cdc317850704ca157411940a3800a18bc43e80dd13ea038a03bc00b000e00bc02687d7002609140028077001626fc79b873300160aec05180a58d360972051c0050c5e396462180a3014a0a7466c87cf0531029631780c50e2e1c3c13780a5038d031689384c080ef002c4df81d71e6d01ae164891a80871f2c002402f800a001c00582bb004a010c6928ed50092011403580770f66059c283802e80ef001439980050016001c0218d25009210940288f8280d7062c163823c80870014009800b057618bc02c827300d601dc3d985e90086188c04d82030e2e1c6408686b315020a041268e5e80ef002c003806b01da004c02c82bb00ee09cc31780c50086044404d850d01fa040400a80cf03ee3a72080c41509ce017411840cf8a1a33545b984eb0462104c6498369028e3982062c00b000e01ac0098ba1000a002c07e8e15081a03b402c80c514be033c0a4813d158a03e6189842c818b03145b940ed847a0b2410f40c59c2a103402780c5019e39f423540cf95022942062ce15009e39f4229406b800a004c02c800700160aec05a80cf083e18bc03580bd13e20c9a035c005016a002c15d807700b201ac04bc1df034a01ee42881c880ef00140db807680d7001402c8273016a18bc088807b1976009404b84131cb213bc34d806a812f001405180970076121a03dc62f15ed001e00280070026002c15d807b0afa02ee6a18253182e31c405f8a6f01d901ee13a8004800f004c00582bb00f6001400386bd082a15c45d580f9020203142278ee280f7004c00582bb16ea001c03d857f035602ec2128f82817702ec009401783160b7410f4013802e004c0028733001604b409981cb001604b415481339e6e26fc02a8131a1ba0b1478e4055800a0af431c8054825b0164096412f84520b1411e412d80160cfc15482c5033d01362e789568027005c00582bb0026013414f857c82370b64475404d800a004c00b800b009a08a416d8287043d01360028733000a002c00b8013050e02cc08d80050016005c009828701e601347c1800b025a0b6c46488cf062e14b4856412d928e13e4465404d800a002c14380b31f06001414384f11ba6165c02683ff0c2e3cd208dc60301ff235416d894c81e710fc4ab40b391ae0b6c4a7402784520b640c54013802e009c002800b0afa02ac1298a3b0026305c6388e34804f009c005801704520b6c10f81df03c23b041f54027800a005c0e88f830e66009c3018a0a802f001400582bb002e0784079821f05ba0b240c5823d0e660694301811b01fe001439981e1039a072410482730f6602cc42b81a5025a093c5ca81a903f605fc19a412d8f661ae473187148237001400b81e1001603cc10f82dd03161ccc0d2860304e60aec01280ff0f2607a432c869b0bce06a458c81fa81ff001400b81e101e61ccc0d28603056e3e0a079c01703c2002c15d80f30392046c11e82c70316033c07f411b8dfa005c0f080f3039203fe30782e481e7001402c88ab000a02d478d82e4808f23c416e88d4805b235c1648924802f001400b87b300160aec0128047005a349476a80490a0e059c022802f81e602f441b826b07aa0f4c0d8835707622b22016c047002e002c15d86fd005a016408d8001800a1bf4020850501fe42f4017812d000211ec0d883af03423562096c0050a0a03fc85e86fd008200bc3d99057162204347aa8d351dc60fb436d412591f60b7446f402d80b21bf4016811b9ba63df2023c005002e002c15d80250e66) (ReplayFast.packedGroup 6 0xb8c2128007004a141c0558d43017e094c0948357021a13b427e89dd1f060f2451a8cf90d4e3f32019c1c303c500b6015801d005a010400b8035006626fc296805e808300ac0038037800a0b8c44a8d43017e04a4043402d803a00b401b4033832e1964081804e805b0304015c01d005600740168033006f22b401ac017030500ce0028007006a18b401940358196001417180070fee0242016c017003a00b44df8127030500b60028007005a17fc78d803382fa0e0489c402d9f060014171800701b6350c05580e50839007600e81a5041202040028007005a00740d282ef007e18e428584bf10fa0af40249137089a018c1ed824f069e11f4721803500b5007600e802d006600dc01ec99d12d222e44bc4037806e45f401c852d00e2013c61c40379f06067400b8050806700b400e80330c7212fc285803f089a0f8c051801100aa01ca019c0551f0500b60168033002e00dc06784a5170600e201bc03308a900b6019802d017100ce00e8017007a00dc00b8033008e01340eb8040809b26242af83c08083180c0208f708067005c0198f83067e13cc4c481d70f39010619f84f30f3900f600b8ec0803b001c00e81a5008200f4104824f010201260e680a3057a17c40f0404183be005c1048041025e2e0a020c1df041213cc0168b9903c1007600b801d00820124032899d12f201341484065802e0194067917d01161d1a01cc03912dd019600b8f8300a304cc55a403d800a19c404f857b007a02dc21b866a8093001400e82ef007e18e428584bf226e11342bd834f00871184249404181820072016c00505de31ea00ec017003a00b421c8f83019e1d1a016c01d08723e0c00282ef0bfe0d348be401d802e00b400e8037933a0134156401d800a00b431c82ef007e44dc00b8245000e00dc023801d0062026c210821b01f22f42018c031012100760028007013e0104003809f003a0c3c7f8830b14fe0e5410981490c9a110432580430555011e0eb8010806f00b400b8033006e3e0a020c2170d5e390433b83ac806f13cc06d833f03a500ce00b91aa805b005c31c81d101b20a3c8c18f83006200b421885d2805b0914016809080633dd430182b0805b001c012809f003a0c2c1ab8381002a115c3dd8212803b00140038e410976001c012809f0cee10dc38782130d36157473c4017800a1ccc0038017003a00b400282ed065e1b4453583731c662c3415182990796029c0ad810e805b001400b801d1a16001c016886b009202bc01891a309ee01d44e2895e806325bc03289c4805b001400b801d000e091c089800505da0cbc1b683cd05460c2200ec005000e0e4405a801d0392005c1b5401d800a001c05a8017065e00741b9814b0f56069a00ec005002e02d40038391005a00748d18031009e0172018c005000e0e4405a801709e213dc03783c304320d2200ec005005a005c05a91a3000a001c0b38391016a005c17684f109ee118403784e7003a08642098349111e0eac07782111c4900b60028017016a052a00ec005065e00cc1a94017803a00b40228425002e3e0a016c005000e3834024401d800a001c176832f016a22ec04b8005000e0cbc17688bb016a0e4422a811722fa0074048806d102203a200ec005000e0cbc05a82ed117611548be81170096065a00bc005000e0cbc21c81670f6601e40fa80bd106d003e0028273065e29ac1b987a920f1002e002832f030d001e0028733003a002c007801701fe001c10e86690059007600b800f001608a416d821e800f001c005800f002e03fc00e803122920e4a018c005000e003c00b801d001603fc79b857d067a2e64059402d801e001c07086d0803b26cc0548dd2802f0014399800f000e1b440058017004e0074062852d06010076005800f002e26fc00388a3002e0074015c42508a90076005800f002e001c00e89be802f003c00386d10016005c097802b019e00b40058017001e00ac067812f000e000c027803102663e0a018c00b001e04bc00380cd0da100ae005800f002e04bc00386d100560294016c7c31ca619a4070402b8016003c00b812f000e1b44001808d01a5005e0028287002e052c00b800f000e07442de917e802f0074003401192e2180c4b7400f800a1ccc003802d00160044692800f084a005c1828030801f0014003802d00160044692837900820aec00b87ab060a003c13b84ab1a1618f41e681b11f0612e427890bd0895005e005802d0022011c0038017018e0f3c11680508023016401680070016004409180ad00ca01d427b802b006e2fa488b402b8056001a008c005005a002c008804900d2019421290c4805b016400386d10016028403380ed01fa14b4803802d04c62e6a016c0070176002c03380a1200e03b407e8003040a0ca4027802d18c601ac46640bb8016019c0509007000e1b4407680fd0a5a26cc5f483c71735019e02c8066810322e40e44067800a02d40338855000e052c018c0311f05019e00280b5000e019c0408733017310e48bf40a1800a1ccc0028007174a2ab400582bb06f22efc28d84f116c200441d3912e8023001445a800780b200140058011014226fc124857d000e0aec05d80b8818b046c4a340b9804e0dfc16c83d8814300143998005001600440508f37000e02e413c8a99182e1364073800b0022028479b800701720aec2c040b981e6))) (q (q (ReplayFast.packedGroup 5 0xc0138f83000a005c0f284f91e6e050a013c015004a000c0028947119e25d47778970804b001c0028047006a01c41b9809300e601a40268041003631dc1db87d0803700144f087d0802b00540028f871f06005e0038033059a04a400289b30a2a374a00ac017009e001c1c8805d000e005c6118035008e001400a801b06da0cec2a280750a4a06e41234015800e013c0128197000e0e4401a8047000a149429b80d50f66019423080430ad627e40b2848b002a024c228806a804b00d4023836d061203ac1668bbf00ce086a00fc05504e602740b289f504c1005e0038391002e0174003801d07ae01fa00ec36f042a01ca00bc0070722001432c8f8309f2005c82988de802f26cc3c98dd2800b0074002801700b20cb200bc005003e005c0978c22803f001400b8209003e06741da401f804e308a002c059002e0074002807b004a065c00f801d0052075c42a8017000a14b48d48374804b00a40028025003a001c32c82c101a238fc2a3802c805300a4002801f032e005c2969102805300744da8005002e16a4002801d136a00b41608659004a141c00380290ae600aa016c01d002e02bc3348e52805700ac01f83070fb61b2c6ed8bcb02764302014c01d207e0074002830d136a005c7568f64800b007c0128507003a001c016819d006e017c6a180bf000a04a4022838300ae03c4086809909da105408e806f09ee0da200fc0250a0e007400b80070da20304230801f1b6e139c0308219082602f400a84ad21a2084401d803d0c861f9200fc007002e0074012801f032e007401280c10da20c344da801704ae118400385070a4a010c2b585af0b56058c236848f00b6018c00a82070fbe3ab41ce401f8da21964160801f041e0124082402580b200a40128017003a01dc0eb807b937e02c203bc01d029500a6012802d002e001c02f8d43017e04a46728357070613bc0148782804b016400b801d0442001c03b807b068a009203dc01d010501de00e89b50da201dc08e400584a6001203cc9e7000901d6168800480e738cc002407194d60012035c2bf000901a6787800480cf1bc400240659082001202fc8950009016e720800480ab2b1c002405185be0012026c2990009012619b8004808f0cbc00240418332001201ec18f000900ee14a8004806b0bac002403385c20012016c2e3000900ae1778004803b016400e8007010a00ac0ef801d0006001c0108017025e069463781e1115a01ea015c01d00061b44012c04f0075007602c8017003a00940d2802702e5009600e8017005a10942d4802d0056007401e8425008a00947c1800505c613c441d8895017e094c0194025800a) (ReplayFast.packedGroup 4 0x3c08c803917920032007c009000a002c06480d922450026002800b0192001c011800f0e8e00340008005200e0b24004400f800e002c0118391008e001406480d7001e14b4048852d0992002c002800705f601b43a380d50abe163c0e28dfd1c0a006461c400f800e011c00580d70096065c002800b000e008c1c880c90a6e03543a3400d8002001446a861b1199002e02c800b002a1d1c00080170c060092005c00122fa3c6c4da800700160ca4007400b80023c6c4da8273000e011c00d917d0bfe002c00887b3191e01e434d83570876003400040118002006c01880108017001400380011e3626d400589b3008e03ac07b401b8002069430181e0802b000400280ff0c0602ca009c2db11b5000602c8001000a087c1d9820880171ecc00e8047006a007a001c005000e3b4c184805101262c3402640018002001402940018002000c002800700160084817400b8002000c002801b00290006001800118460014009812480033e0c0058003000a26cc00080268017002c0278f83000a26cc6e983d7011d002e002802f000600140058014804f000c002857d18450096002807c802f0014153400b800e002c0018017000300148b18f7d057634940008dd2802f00143e840158afa458a001c005000e0054012800300423e1a001c015004a)) (q (ReplayFast.packedGroup 2 0x1d1a001c007008e000a004c059001a00240058001000a21540648011001e002c00380010bfe0014023803500e20dcc1028093193e01cc0348de5110500460058007011207040238ced0961003602c800c801f1d1c000800501fe18540098952801b002400088550016001477080c90185002602c80090002) (ReplayFast.packedGroup 1 0x6000411480050129000602c8003000e002c0028001052e008c064838c80070164004800b000a032408a8009000a002c06480031a4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437894 : (runProg 6 (evenMask 217) (s2437894,get4 s2437894 0) p2437894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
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
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h60 h64 h106 h107 h122 h181
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u60 Z3052 60)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2437894 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3757,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1002,(R Z1768 u43 43),Z2648⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3978,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1234 57),Z1952,Z2787⟩,⟨⟨Z613,Z4050,Z613,Z613⟩,Z1456,(R u60 Z2243 60),Z2899⟩,⟨⟨Z849,Z4135,Z849,Z849⟩,Z1572,Z2422,(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3916,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1077 6),(R Z1820 u164 164),(R u60 Z2665 60)⟩,⟨⟨Z448,(R Z3994 u106 106),Z448,Z448⟩,(R Z1345 u155 155),(R u71 Z2004 71),Z2811⟩,⟨⟨(R u70 Z668 70),Z4069,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1492,(R (R Z2327 u105 105) u125 125),(R u57 Z2922 57)⟩,⟨⟨Z894,Z4154,Z894,Z894⟩,(R (R Z1609 u64 64) u160 160),Z2474,Z3292⟩⟩,⟨⟨⟨Z188,Z3942,Z188,Z188⟩,(R u7 Z1129 7),Z1842,(R Z2698 u124 124)⟩,⟨⟨Z512,Z4014,Z512,Z512⟩,Z1378,Z2059,Z2840⟩,⟨⟨(R u71 Z721 71),Z4088,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1518,Z2348,(R u57 Z3014 57)⟩,⟨Z937,Z1627,Z2557,Z3318⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3958 u106 106),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1190,Z1895,Z2759⟩,⟨⟨Z562,Z4032,Z562,Z562⟩,Z1403,(R u107 Z2203 107),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z777,Z4107,Z777,Z777⟩,Z1544,Z2390,Z3158⟩,⟨Z982,(R (R Z1687 u105 105) u113 113),Z2601,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1034,(R u107 Z1777 107),(R u60 Z2652 60)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3982,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1291 u58 58) u154 154),(R u7 Z1968 7),Z2792⟩,⟨⟨Z622,Z4055,Z622,Z622⟩,(R (R Z1476 u89 89) u125 125),(R u107 Z2258 107),Z2903⟩,⟨⟨Z863,Z4140,Z863,Z863⟩,Z1578,Z2435,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3923,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1093 70),Z1826,Z2676⟩,⟨⟨(R Z469 u106 106),Z4000,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1353,Z2034,Z2820⟩,⟨⟨(R u70 Z676 70),Z4073,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1500,Z2332,(R u57 Z2927 57)⟩,⟨⟨Z898,Z4160,Z898,Z898⟩,Z1615,Z2480,Z3299⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3946,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1144 71),Z1849,Z2730⟩,⟨⟨Z521,Z4018,Z521,Z521⟩,(R u60 Z1385 60),(R u57 Z2070 57),Z2845⟩,⟨⟨(R u71 Z729 71),Z4093,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1523,Z2359,(R (R u60 (R Z3076 u58 58) 60) u188 188)⟩,⟨Z947,Z1633,(R (R Z2567 u58 58) u178 178),Z3353⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3964,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1196,(R u6 Z1918 6),Z2764⟩,⟨⟨Z569,Z4036,Z569,Z569⟩,Z1409,(R (R u107 (R Z2219 u105 105) 107) u123 123),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z786,Z4112,Z786,Z786⟩,Z1552,(R u107 Z2409 107),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z986,Z1710,(R Z2618 u179 179),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3904,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1041,Z1784,(R u60 Z2656 60)⟩,⟨⟨(R u65 Z396 65),Z3986,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u122 Z1310 122),(R u71 Z1991 71),Z2801⟩,⟨⟨(R Z630 u69 69),Z4059,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1480 u89 89) u125 125),(R Z2299 u173 173),Z2907⟩,⟨⟨Z875,Z4145,Z875,Z875⟩,Z1583,(R (R Z2460 u64 64) u176 176),Z3247⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3927,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1100 70),Z1831,Z2683⟩,⟨⟨Z474,Z4004,Z474,Z474⟩,(R (R Z1370 u89 89) u123 123),Z2040,Z2829⟩,⟨⟨Z686,Z4078,Z686,Z686⟩,Z1509,Z2337,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z921,Z4167,Z921,Z921⟩,Z1619,Z2485,Z3306⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3950,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1152 71),Z1880,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z549 u140 140),Z4023,(R Z549 u140 140),(R Z549 u140 140)⟩,Z1389,Z2121,Z2850⟩,⟨⟨Z739,Z4097,Z739,Z739⟩,Z1531,Z2371,(R u57 Z3111 57)⟩,⟨Z952,Z1637,(R u122 Z2582 122),Z3375⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3968,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1204,(R u70 Z1940 70),Z2771⟩,⟨⟨Z577,Z4041,Z577,Z577⟩,Z1418,Z2223,Z2890⟩,⟨⟨(R u1 Z795 1),(R Z4117 u106 106),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1563,(R u107 Z2413 107),(R u122 Z3197 122)⟩,⟨Z990,Z1725,Z2639,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3909,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1051 u69 69),Z1799,Z2660⟩,⟨⟨Z421,Z3990,Z421,Z421⟩,(R Z1316 u89 89),(R u71 Z1999 71),Z2805⟩,⟨⟨(R u6 Z651 6),Z4064,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1487,Z2317,Z2911⟩,⟨⟨Z882,Z4149,Z882,Z882⟩,Z1587,Z2469,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z162,Z3932,Z162,Z162⟩,Z1110,Z1837,Z2692⟩,⟨⟨(R u107 Z504 107),Z4008,(R u107 Z504 107),(R u107 Z504 107)⟩,(R (R Z1374 u89 89) u123 123),Z2048,Z2836⟩,⟨⟨(R u7 Z706 7),Z4083,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1513,Z2342,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z929,Z1623,(R u57 Z2493 57),(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3954,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1158,Z1886,Z2753⟩,⟨⟨Z554,Z4027,Z554,Z554⟩,(R u60 Z1393 60),(R (R Z2140 u58 58) u170 170),Z2856⟩,⟨⟨Z769,(R Z4102 u106 106),Z769,Z769⟩,Z1535,(R Z2380 u106 106),(R u57 Z3118 57)⟩,⟨Z978,(R u1 Z1644 1),Z2586,Z3385⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3972,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1213,(R u70 Z1947 70),Z2783⟩,⟨⟨Z607,Z4046,Z607,Z607⟩,(R Z1427 u124 124),(R u60 Z2239 60),Z2895⟩,⟨⟨(R u65 Z824 65),(R Z4122 u106 106),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1567,Z2418,(R u122 Z3202 122)⟩,⟨Z998,(R Z1743 u106 106),(R (R Z2644 u113 113) u123 123),Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1003,Z1773,(R u60 Z2649 60)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3979,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1235 57),Z1958,Z2788⟩,⟨⟨Z616,Z4051,Z616,Z616⟩,Z1457,(R Z2245 u43 43),Z2900⟩,⟨⟨Z854,Z4136,Z854,Z854⟩,Z1573,Z2424,(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3917 u106 106),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1086 70),(R Z1823 u164 164),Z2666⟩,⟨⟨Z450,Z3997,Z450,Z450⟩,(R Z1346 u155 155),Z2005,Z2814⟩,⟨⟨(R u70 Z670 70),Z4070,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1493,(R (R Z2328 u105 105) u125 125),(R u57 Z2923 57)⟩,⟨⟨Z895,Z4156,Z895,Z895⟩,(R (R Z1610 u64 64) u160 160),Z2475,Z3293⟩⟩,⟨⟨⟨Z189,Z3943,Z189,Z189⟩,(R u7 Z1130 7),Z1846,(R Z2699 u124 124)⟩,⟨⟨(R u107 Z513 107),Z4015,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u60 Z1379 60),Z2060,Z2841⟩,⟨⟨(R u71 Z723 71),Z4089,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1519,Z2351,(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188)⟩,⟨Z939,Z1628,(R (R Z2562 u58 58) u178 178),Z3320⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3961,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1191,(R Z1900 u69 69),Z2760⟩,⟨⟨Z563,Z4033,Z563,Z563⟩,Z1404,(R u107 Z2205 107),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z778,Z4108,Z778,Z778⟩,Z1547,Z2396,Z3178⟩,⟨Z983,Z1693,Z2607,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1035,Z1778,Z2653⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3983,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1292 u58 58) u154 154),(R u7 Z1976 7),Z2793⟩,⟨⟨Z625,Z4056,Z625,Z625⟩,(R (R Z1477 u89 89) u125 125),Z2267,Z2904⟩,⟨⟨Z868,Z4141,Z868,Z868⟩,Z1579,Z2439,(R Z3237 u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3924,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1095 70),Z1827,Z2677⟩,⟨⟨(R Z471 u106 106),Z4001,(R Z471 u106 106),(R Z471 u106 106)⟩,Z1354,Z2035,Z2821⟩,⟨⟨(R u70 Z677 70),Z4075,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1502,Z2334,(R u57 Z2928 57)⟩,⟨⟨Z907,Z4161,Z907,Z907⟩,Z1616,Z2482,Z3300⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3947,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1146 71),Z1850,Z2736⟩,⟨⟨Z527,Z4019,Z527,Z527⟩,Z1386,(R u57 Z2072 57),Z2846⟩,⟨⟨(R u71 Z730 71),Z4094,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1528,Z2363,(R (R (R u60 (R Z3078 u58 58) 60) u64 64) u188 188)⟩,⟨Z949,Z1634,(R u122 Z2578 122),Z3359⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3965,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1198,(R u6 Z1923 6),Z2767⟩,⟨⟨Z574,(R Z4037 u106 106),Z574,Z574⟩,Z1412,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z2887⟩,⟨⟨Z787,(R Z4114 u106 106),Z787,Z787⟩,Z1553,Z2410,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z987,Z1716,(R Z2619 u179 179),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3905,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1043,(R u107 Z1786 107),Z2657⟩,⟨⟨(R u65 Z399 65),Z3987,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1312,(R u71 Z1993 71),Z2802⟩,⟨⟨(R Z632 u69 69),Z4061,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1481,Z2304,Z2908⟩,⟨⟨Z876,Z4146,Z876,Z876⟩,Z1584,(R (R Z2461 u64 64) u176 176),Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3928,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1102 70),Z1832,Z2685⟩,⟨⟨Z477,Z4005,Z477,Z477⟩,(R (R Z1371 u89 89) u123 123),Z2042,Z2833⟩,⟨⟨(R u7 Z694 7),(R Z4079 u106 106),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1510,Z2339,(R u122 (R u121 Z2981 121) 122)⟩,⟨Z925,Z1620,Z2486,Z3310⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3951,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1153 71),Z1881,(R Z2750 u125 125)⟩,⟨⟨(R Z550 u140 140),Z4024,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u60 Z1390 60),Z2130,Z2853⟩,⟨⟨Z752,Z4098,Z752,Z752⟩,Z1532,(R Z2376 u106 106),(R u57 Z3112 57)⟩,⟨(R Z972 u148 148),Z1638,Z2583,Z3376⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3969,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1207,(R u70 Z1941 70),Z2780⟩,⟨⟨Z578,Z4042,Z578,Z578⟩,(R Z1423 u124 124),(R u60 Z2235 60),Z2891⟩,⟨⟨(R u1 Z806 1),(R Z4118 u106 106),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1564,(R u107 Z2414 107),Z3198⟩,⟨Z992,Z1731,(R (R Z2641 u113 113) u123 123),Z3651⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3910,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1053 u69 69),Z1800,(R u60 Z2661 60)⟩,⟨⟨Z434,Z3991,Z434,Z434⟩,Z1322,(R u71 Z2000 71),Z2806⟩,⟨⟨(R u70 Z661 70),Z4065,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1488,(R (R Z2323 u105 105) u125 125),(R u57 Z2919 57)⟩,⟨⟨Z884,Z4151,Z884,Z884⟩,Z1593,Z2470,(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z163,Z3936,Z163,Z163⟩,(R u7 Z1116 7),Z1838,(R Z2694 u124 124)⟩,⟨⟨Z506,Z4011,Z506,Z506⟩,Z1375,Z2049,Z2837⟩,⟨⟨(R u71 Z714 71),Z4084,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1514,Z2343,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z931,Z1624,(R u57 Z2499 57),(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3955,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1163,Z1889,Z2754⟩,⟨⟨Z556,Z4028,Z556,Z556⟩,(R u60 Z1394 60),(R (R Z2141 u58 58) u170 170),Z2857⟩,⟨⟨Z771,Z4104,Z771,Z771⟩,Z1538,(R Z2381 u106 106),(R u57 Z3122 57)⟩,⟨Z979,(R u65 Z1670 65),(R u122 Z2587 122),Z3386⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3975,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1220 57),(R u70 Z1949 70),Z2784⟩,⟨⟨Z609,Z4047,Z609,Z609⟩,Z1428,(R u60 Z2240 60),Z2896⟩,⟨⟨(R u65 Z830 65),Z4132,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1569,(R u107 Z2419 107),(R u122 Z3203 122)⟩,⟨Z999,(R Z1744 u106 106),(R Z2645 u123 123),Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3824,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1004,(R u107 Z1774 107),Z2650⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3980,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1269,(R u7 Z1965 7),Z2790⟩,⟨⟨Z618,(R Z4052 u106 106),Z618,Z618⟩,Z1462,(R u107 Z2254 107),Z2901⟩,⟨⟨Z858,Z4138,Z858,Z858⟩,Z1575,(R u107 Z2425 107),(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3918 u106 106),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1089 70),(R Z1824 u164 164),(R u60 Z2667 60)⟩,⟨⟨Z453,Z3998,Z453,Z453⟩,(R Z1347 u155 155),Z2011,Z2815⟩,⟨⟨(R u70 Z673 70),Z4071,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1494,Z2329,(R u57 Z2924 57)⟩,⟨⟨Z896,Z4157,Z896,Z896⟩,(R (R Z1612 u64 64) u160 160),Z2476,Z3294⟩⟩,⟨⟨⟨Z190,Z3944,Z190,Z190⟩,(R u71 Z1139 71),Z1847,Z2700⟩,⟨⟨(R u107 Z516 107),Z4016,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u60 Z1382 60),Z2061,Z2843⟩,⟨⟨(R u71 Z726 71),Z4090,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1520,Z2357,(R (R (R u60 (R Z3074 u58 58) 60) u64 64) u188 188)⟩,⟨Z942,Z1629,(R (R Z2563 u58 58) u178 178),Z3328⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3962,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1193,(R Z1901 u69 69),Z2761⟩,⟨⟨Z564,Z4034,Z564,Z564⟩,Z1406,(R u107 Z2214 107),(R Z2882 u184 184)⟩,⟨⟨Z781,Z4109,Z781,Z781⟩,Z1549,Z2398,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z984,Z1701,(R Z2615 u179 179),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3898,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1037,(R u107 Z1780 107),Z2654⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3984,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1293 u58 58) u154 154),(R u7 Z1978 7),Z2794⟩,⟨⟨(R Z627 u69 69),Z4057,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1478 u125 125),(R (R Z2275 u106 106) u124 124),Z2905⟩,⟨⟨Z872,Z4142,Z872,Z872⟩,Z1581,(R (R Z2456 u64 64) u176 176),Z3245⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3925,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1097 70),Z1828,Z2679⟩,⟨⟨(R Z472 u106 106),Z4002,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1356,Z2038,Z2823⟩,⟨⟨(R u70 Z679 70),Z4076,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1505,Z2335,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z913,Z4163,Z913,Z913⟩,Z1617,Z2483,Z3304⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3948,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1148 71),Z1851,Z2742⟩,⟨⟨Z539,Z4020,Z539,Z539⟩,Z1387,(R u57 Z2081 57),Z2847⟩,⟨⟨(R u71 Z732 71),Z4095,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1529,Z2365,(R u57 Z3106 57)⟩,⟨Z950,Z1635,Z2579,Z3372⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3966,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1200,(R u70 Z1935 70),Z2768⟩,⟨⟨Z575,Z4039,Z575,Z575⟩,Z1413,(R (R u107 Z2221 107) u123 123),Z2888⟩,⟨⟨Z789,(R Z4115 u106 106),Z789,Z789⟩,Z1561,Z2411,(R u122 Z3195 122)⟩,⟨Z988,Z1720,(R Z2620 u179 179),Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3906,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1045,(R u107 Z1789 107),(R u60 Z2658 60)⟩,⟨⟨(R u65 Z405 65),Z3988,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u122 Z1313 122),(R u71 Z1994 71),Z2803⟩,⟨⟨Z633,Z4062,Z633,Z633⟩,Z1482,Z2306,Z2909⟩,⟨⟨Z878,Z4147,Z878,Z878⟩,Z1585,Z2462,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3929,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1103 70),Z1833,Z2686⟩,⟨⟨Z501,Z4006,Z501,Z501⟩,(R (R Z1372 u89 89) u123 123),Z2043,Z2834⟩,⟨⟨(R u7 Z695 7),Z4081,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1511,Z2340,(R (R u122 (R Z2998 u106 106) 122) u124 124)⟩,⟨Z926,Z1621,Z2487,(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3952,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1155 71),Z1883,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z551 u140 140),Z4025,(R Z551 u140 140),(R Z551 u140 140)⟩,(R u60 Z1391 60),Z2132,Z2854⟩,⟨⟨Z758,Z4100,Z758,Z758⟩,Z1533,(R Z2377 u106 106),(R u57 Z3116 57)⟩,⟨(R Z975 u148 148),Z1639,(R u122 Z2584 122),Z3382⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3970,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1210,(R u70 Z1944 70),Z2781⟩,⟨⟨Z579,Z4043,Z579,Z579⟩,(R Z1424 u124 124),Z2236,Z2892⟩,⟨⟨(R u1 Z808 1),(R Z4119 u106 106),(R u1 Z808 1),(R u1 Z808 1)⟩,Z1565,(R u107 Z2415 107),Z3200⟩,⟨Z995,(R Z1741 u106 106),(R (R Z2642 u113 113) u123 123),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3912,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1054 u69 69),Z1804,(R u60 Z2662 60)⟩,⟨⟨Z437,Z3992,Z437,Z437⟩,Z1327,(R u71 Z2002 71),Z2807⟩,⟨⟨(R u70 Z664 70),(R Z4066 u106 106),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1490,(R Z2324 u105 105),(R u57 Z2920 57)⟩,⟨⟨Z886,Z4152,Z886,Z886⟩,Z1599,Z2471,(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z164,Z3937,Z164,Z164⟩,(R u7 Z1120 7),Z1839,(R Z2695 u124 124)⟩,⟨⟨(R u107 Z507 107),Z4012,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1376,Z2051,Z2838⟩,⟨⟨(R u71 Z717 71),Z4085,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1516,Z2345,(R u57 Z3010 57)⟩,⟨Z933,Z1625,(R u57 Z2505 57),(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3956,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1181,Z1890,Z2755⟩,⟨⟨Z557,Z4030,Z557,Z557⟩,(R u60 Z1395 60),(R (R Z2142 u58 58) u170 170),Z2858⟩,⟨⟨Z772,Z4105,Z772,Z772⟩,Z1541,Z2382,(R u57 Z3123 57)⟩,⟨Z980,(R u65 Z1673 65),(R Z2590 u113 113),Z3388⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3976,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1223 57),(R u70 Z1950 70),Z2785⟩,⟨⟨Z610,Z4048,Z610,Z610⟩,(R Z1450 u157 157),Z2241,Z2897⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4133,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1570,(R u107 Z2420 107),(R Z3208 u125 125)⟩,⟨Z1000,(R Z1745 u106 106),(R (R Z2646 u113 113) u123 123),Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1032,Z1775,Z2651⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3981,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1281,(R u7 Z1967 7),Z2791⟩,⟨⟨Z619,Z4054,Z619,Z619⟩,Z1468,(R u107 Z2256 107),Z2902⟩,⟨⟨Z860,Z4139,Z860,Z860⟩,Z1576,(R u107 Z2427 107),(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3922,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1091 70),(R Z1825 u164 164),Z2674⟩,⟨⟨Z459,Z3999,Z459,Z459⟩,(R Z1348 u155 155),Z2028,Z2817⟩,⟨⟨(R u70 Z674 70),Z4072,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1499,Z2330,(R u57 Z2925 57)⟩,⟨⟨Z897,Z4158,Z897,Z897⟩,Z1614,Z2477,Z3298⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3945,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1142 71),Z1848,Z2729⟩,⟨⟨(R u107 Z519 107),Z4017,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u60 Z1384 60),Z2062,Z2844⟩,⟨⟨(R u71 Z727 71),(R Z4091 u106 106),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1522,Z2358,(R (R (R u60 (R Z3075 u58 58) 60) u64 64) u188 188)⟩,⟨Z945,Z1632,(R (R Z2565 u58 58) u178 178),Z3352⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3963,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1194,(R Z1902 u69 69),Z2762⟩,⟨⟨Z568,Z4035,Z568,Z568⟩,Z1407,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z784,Z4111,Z784,Z784⟩,Z1550,(R Z2404 u43 43),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z985,Z1707,(R Z2616 u179 179),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3902,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1039,(R u107 Z1783 107),(R u60 Z2655 60)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3985,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u122 Z1308 122),(R u71 Z1988 71),Z2800⟩,⟨⟨(R Z628 u69 69),Z4058,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1479 u89 89) u125 125),Z2276,Z2906⟩,⟨⟨Z873,Z4143,Z873,Z873⟩,Z1582,(R (R Z2458 u64 64) u176 176),Z3246⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3926,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1099 70),Z1830,Z2680⟩,⟨⟨(R Z473 u106 106),Z4003,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1365,Z2039,Z2824⟩,⟨⟨Z682,Z4077,Z682,Z682⟩,Z1508,Z2336,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z919,Z4164,Z919,Z919⟩,Z1618,Z2484,Z3305⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3949,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1150 71),Z1879,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z540,(R Z4021 u106 106),Z540,Z540⟩,(R u60 Z1388 60),(R u57 Z2083 57),Z2849⟩,⟨⟨Z735,Z4096,Z735,Z735⟩,Z1530,Z2369,(R u57 Z3110 57)⟩,⟨Z951,Z1636,(R u122 Z2581 122),Z3373⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3967,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1202,(R u70 Z1938 70),Z2770⟩,⟨⟨Z576,Z4040,Z576,Z576⟩,Z1415,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2889⟩,⟨⟨Z790,(R Z4116 u106 106),Z790,Z790⟩,Z1562,Z2412,(R u122 Z3196 122)⟩,⟨Z989,Z1722,Z2626,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3908,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1048,Z1795,Z2659⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3989,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u122 Z1315 122),(R u71 Z1997 71),Z2804⟩,⟨⟨(R u6 Z650 6),Z4063,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1485,Z2311,Z2910⟩,⟨⟨Z880,Z4148,Z880,Z880⟩,Z1586,Z2465,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z141,Z3930,Z141,Z141⟩,Z1105,Z1835,Z2689⟩,⟨⟨Z503,Z4007,Z503,Z503⟩,(R Z1373 u123 123),Z2045,Z2835⟩,⟨⟨(R u7 Z704 7),Z4082,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1512,Z2341,(R u60 (R u57 Z3000 57) 60)⟩,⟨Z928,Z1622,(R u57 Z2490 57),(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3953,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1156 71),Z1884,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z552 u140 140),Z4026,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1392,(R (R Z2138 u58 58) u170 170),Z2855⟩,⟨⟨Z760,Z4101,Z760,Z760⟩,Z1534,(R Z2378 u106 106),(R u57 Z3117 57)⟩,⟨(R Z977 u148 148),Z1640,(R u122 Z2585 122),Z3384⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3971,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1212,(R u70 Z1946 70),Z2782⟩,⟨⟨Z580,Z4044,Z580,Z580⟩,(R Z1425 u124 124),(R u60 Z2237 60),Z2893⟩,⟨⟨(R u65 Z821 65),(R Z4121 u106 106),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1566,Z2416,(R u122 Z3201 122)⟩,⟨Z996,Z1742,(R Z2643 u113 113),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3914,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1069 6),Z1810,(R u60 Z2664 60)⟩,⟨⟨Z440,(R Z3993 u106 106),Z440,Z440⟩,(R Z1344 u155 155),(R u71 Z2003 71),Z2808⟩,⟨⟨(R u70 Z667 70),Z4068,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1491,(R (R Z2325 u105 105) u125 125),(R u57 Z2921 57)⟩,⟨⟨Z892,Z4153,Z892,Z892⟩,(R Z1608 u160 160),Z2473,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z187,Z3938,Z187,Z187⟩,(R u7 Z1127 7),Z1841,(R Z2697 u124 124)⟩,⟨⟨(R u107 Z510 107),Z4013,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1377,Z2054,Z2839⟩,⟨⟨(R u71 Z720 71),Z4086,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1517,Z2346,(R u57 Z3012 57)⟩,⟨Z935,Z1626,Z2541,Z3317⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3957 u106 106),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1186,Z1892,Z2758⟩,⟨⟨Z559,Z4031,Z559,Z559⟩,Z1402,(R (R Z2143 u58 58) u170 170),Z2859⟩,⟨⟨Z775,Z4106,Z775,Z775⟩,Z1543,Z2385,(R u57 Z3124 57)⟩,⟨Z981,(R u65 Z1679 65),Z2594,Z3390⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3977,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1229 57),(R u70 Z1951 70),Z2786⟩,⟨⟨Z612,Z4049,Z612,Z612⟩,(R Z1451 u157 157),(R u60 Z2242 60),Z2898⟩,⟨⟨Z845,Z4134,Z845,Z845⟩,Z1571,(R u107 Z2421 107),Z3211⟩,⟨Z1001,Z1746,Z2647,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437894 ok2437894)
