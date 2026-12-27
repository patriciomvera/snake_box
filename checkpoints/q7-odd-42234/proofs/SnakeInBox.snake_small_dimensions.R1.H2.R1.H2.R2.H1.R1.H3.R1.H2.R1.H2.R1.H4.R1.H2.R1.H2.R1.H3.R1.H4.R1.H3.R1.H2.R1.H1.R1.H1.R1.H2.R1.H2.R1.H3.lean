import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2314595 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7584194637) (lf 155653) (lf 155653)) (node (lf 3422855203) (lf 14362386518) (lf 3422855203) (lf 3422855203)) (lf 4362575917) (lf 6107586579)) (node (node (lf 253959) (lf 132507192107241) (lf 253959) (lf 253959)) (node (lf 128104984289447) (lf 15033573472) (lf 128104984289447) (lf 128104984289447)) (lf 141300197744825) (lf 51133398278171)) (node (node (lf 84022336846697872777953286) (lf 141304358904033) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702695) (lf 12885884992) (lf 11879702695) (lf 11879702695)) (lf 7896134315035445444742) (lf 140202833862871)) (node (node (lf 6241394717) (lf 3227961) (lf 6241394717) (lf 6241394717)) (lf 279253966913945622) (lf 15906480331) (lf 61029808365639))) (node (node (node (lf 1597587) (lf 62129856897103) (lf 1597587) (lf 1597587)) (node (lf 10773096719422698307588) (lf 1187847) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 35738356244511) (lf 47834326425623)) (node (node (lf 927837191354318982) (lf 9445818464107210014928) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736881380318609451) (lf 117657945423896) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9445602264933327044768) (lf 1810525)) (node (node (lf 18143619768341) (lf 3350935) (lf 18143619768341) (lf 18143619768341)) (node (lf 62125695672361) (lf 139652339056726) (lf 62125695672361) (lf 62125695672361)) (lf 3837319128084159971336) (lf 9371950412022486253726)) (node (node (lf 2214846491) (lf 3342663) (lf 2214846491) (lf 2214846491)) (lf 8120639543) (lf 7449731143) (lf 130857387475110))) (node (node (node (lf 581639) (lf 140203907735787) (lf 581639) (lf 581639)) (node (lf 88858040197222780681601030) (lf 14362402902) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 96114251527134608856825886) (lf 1777753)) (node (node (lf 3422740499) (lf 1007675) (lf 3422740499) (lf 3422740499)) (node (lf 4094009387) (lf 128654135607336) (lf 4094009387) (lf 4094009387)) (lf 1613893) (lf 123709890977997)) (node (node (lf 7969822190145161576596) (lf 3293455) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 7084346957107568115856) (lf 131957099724906) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 58829979623499) (lf 141302345490593)) (node (node (lf 14966579355) (lf 3178861) (lf 14966579355) (lf 14966579355)) (lf 94300641436780481776779288) (lf 62127843434569) (lf 132506789404873))) (node (node (node (lf 630801) (lf 9372026984762366017710) (lf 630801) (lf 630801)) (node (lf 8486322024707295297670) (lf 10201735192) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 140200551833775) (lf 8120901657)) (node (node (lf 204821) (lf 69827243532351) (lf 204821) (lf 204821)) (node (lf 15906218149) (lf 109963645616186) (lf 15906218149) (lf 15906218149)) (lf 47834057990211) (lf 52232909938767)) (node (node (lf 120407060603027) (lf 3178789) (lf 120407060603027) (lf 120407060603027)) (lf 3422855189) (lf 1053955576194228418) (lf 6913024067)) (node (node (lf 123705863954589) (lf 1187845) (lf 123705863954589) (lf 123705863954589)) (lf 105016045559979) (lf 132505178579145) (lf 4501501009324950503466)))) (node (node (node (node (lf 548871) (lf 132507057873101) (lf 548871) (lf 548871)) (node (lf 6644097059) (lf 15033475168) (lf 6644097059) (lf 6644097059)) (lf 4362575901) (lf 6241689621)) (node (node (lf 647199) (lf 141303419363561) (lf 647199) (lf 647199)) (node (lf 128105521225897) (lf 15704662122) (lf 128105521225897) (lf 128105521225897)) (lf 106115557171377) (lf 4501419935184131276826)) (node (node (lf 118207768879251) (lf 141304291786976) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226795) (lf 123158724870216) (lf 12819226795) (lf 12819226795)) (lf 8486466157489704943750) (lf 122610245099727)) (node (node (lf 10805813403) (lf 3244351) (lf 10805813403) (lf 10805813403)) (lf 105015777091751) (lf 14832738501) (lf 495453140528414790))) (node (node (node (lf 73733) (lf 69826438324327) (lf 73733) (lf 73733)) (node (lf 11611218085) (lf 10201653272) (lf 11611218085) (lf 11611218085)) (lf 69823350956087) (lf 396364601467912214)) (node (node (lf 401425) (lf 9445818464106941382832) (lf 401425) (lf 401425)) (node (lf 102815948431523) (lf 128653061865496) (lf 102815948431523) (lf 102815948431523)) (lf 5033730115) (lf 6241869901)) (node (node (lf 3246879176145877778452) (lf 3260681) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 91882494582086001678942224) (lf 131956025983066) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 110514274869385) (lf 53332690018385)) (node (node (lf 2080595991) (lf 3342667) (lf 2080595991) (lf 2080595991)) (lf 66524279136297) (lf 14966989007) (lf 62129454243881))) (node (node (node (lf 1630343) (lf 132507192058063) (lf 1630343) (lf 1630343)) (node (lf 100616656707747) (lf 15033491552) (lf 100616656707747) (lf 100616656707747)) (lf 106115691405471) (lf 5973401625)) (node (node (lf 3025491222364862709779) (lf 8255266907) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 7315267629) (lf 102266795671606) (lf 7315267629) (lf 7315267629)) (lf 11953832472922519257092) (lf 121510666272924)) (node (node (lf 1269787) (lf 3227927) (lf 1269787) (lf 1269787)) (node (lf 450611) (lf 139654083887216) (lf 450611) (lf 450611)) (lf 12175328519692063703115) (lf 141302345474257)) (node (node (lf 8191210140627843104918) (lf 3162479) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288604825) (lf 62128917192781) (lf 16175145129))) (node (node (node (lf 1417361) (lf 9372022478413690945710) (lf 1417361) (lf 1417361)) (node (lf 26940786663433) (lf 12215001142) (lf 26940786663433) (lf 26940786663433)) (lf 1581121) (lf 66526426767385)) (node (node (lf 85771907383428) (lf 69827176415294) (lf 85771907383428) (lf 85771907383428)) (node (lf 3288719403) (lf 126456320278586) (lf 3288719403) (lf 3288719403)) (lf 98531217785703672605851654) (lf 69825364451359)) (node (node (lf 120409073901723) (lf 3162407) (lf 120409073901723) (lf 120409073901723)) (lf 32989107339300) (lf 5167996997) (lf 13060772241828601151522)) (node (node (lf 106113677893785) (lf 10201636888) (lf 106113677893785) (lf 106113677893785)) (lf 104466222637210) (lf 8855378520966094717072) (lf 130307900137643)))) (node (node (node (node (lf 9518817198302440767492) (lf 16175177933) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 15704563818) (lf 11476967587) (lf 11476967587)) (lf 106115557187741) (lf 50583038361620)) (node (node (lf 1433745) (lf 141303419347177) (lf 1433745) (lf 1433745)) (node (lf 8560118005452542083208) (lf 1187960) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197728433) (lf 121510733373595)) (node (node (lf 100615985488019) (lf 3162371) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040583343) (lf 13422755912) (lf 16040583343) (lf 16040583343)) (lf 40136939708425) (lf 140202699612319)) (node (node (lf 10805813397) (lf 3178821) (lf 10805813397) (lf 10805813397)) (lf 104465954168982) (lf 1695823) (lf 495452590436827174))) (node (node (node (lf 1122437) (lf 69826438324271) (lf 1122437) (lf 1122437)) (node (lf 56627600613411) (lf 12214919222) (lf 56627600613411) (lf 56627600613411)) (lf 34638576148511) (lf 122610110881943)) (node (node (lf 1450129) (lf 1007667) (lf 1450129) (lf 1450129)) (node (lf 129204361715875) (lf 100066832859176) (lf 129204361715875) (lf 129204361715875)) (lf 5570617411) (lf 6241869853)) (node (node (lf 88520954929289) (lf 3244301) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030849709) (lf 128657893703776) (lf 132503030849709) (lf 132503030849709)) (lf 128107668971721) (lf 436900846807679008)) (node (node (lf 6375596055) (lf 3162463) (lf 6375596055) (lf 6375596055)) (lf 8120705081) (lf 16040714443) (lf 66528037642313))) (node (node (node (lf 79791760533807327459983364) (lf 140203773485287) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875314855) (lf 15704580202) (lf 127005875314855) (lf 127005875314855)) (lf 140200686117047) (lf 66526426882121)) (node (node (lf 84672462880915) (lf 8255152189) (lf 84672462880915) (lf 84672462880915)) (node (lf 11879686315) (lf 119858981978166) (lf 11879686315) (lf 11879686315)) (lf 13758963909) (lf 53332690034767)) (node (node (lf 50029859659795) (lf 3244315) (lf 50029859659795) (lf 50029859659795)) (lf 3959873587) (lf 120410282221763) (lf 141302345441441)) (node (node (lf 53330676293663) (lf 3252619) (lf 53330676293663) (lf 53330676293663)) (lf 1531963) (lf 101553901350691461298487312) (lf 1925227))) (node (node (node (lf 1679493) (lf 62129856946225) (lf 1679493) (lf 1679493)) (node (lf 3837174991453258285064) (lf 12886089792) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 292768064666533936) (lf 123709622395033)) (node (node (lf 47830433718291) (lf 141304358756543) (lf 47830433718291) (lf 47830433718291)) (node (lf 3154468903) (lf 139650460008506) (lf 3154468903) (lf 3154468903)) (lf 127007083520195) (lf 105785658228184424664121374)) (node (node (lf 981886983952621714) (lf 3162411) (lf 981886983952621714) (lf 981886983952621714)) (lf 32989107224596) (lf 6241787981) (lf 1941701)) (node (node (lf 7084274890716363292816) (lf 12214902838) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1548349) (lf 712787) (lf 1071986469458493610)))) (node (node (node (node (lf 1204359) (lf 62129856929895) (lf 1204359) (lf 1204359)) (node (lf 24741763391523) (lf 1089656) (lf 24741763391523) (lf 24741763391523)) (lf 103916332482716) (lf 52232775720983)) (node (node (lf 1695879) (lf 141303419314385) (lf 1695879) (lf 1695879)) (node (lf 58827026554915) (lf 100065759117336) (lf 58827026554915) (lf 58827026554915)) (lf 7121298999747529801888) (lf 122060556427418)) (node (node (lf 6715326495144419672198) (lf 3227907) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737416622121) (lf 126458199326806) (lf 35737416622121) (lf 35737416622121)) (lf 57729259970569) (lf 8265145767599913156766)) (node (node (lf 14832345237) (lf 3162439) (lf 14832345237) (lf 14832345237)) (lf 1515577) (lf 7449747535) (lf 130857454854310))) (node (node (node (lf 1105927) (lf 110621361578709332567638062) (lf 1105927) (lf 1105927)) (node (lf 30239724199971) (lf 12886007872) (lf 30239724199971) (lf 30239724199971)) (lf 69823216672815) (lf 122060287959190)) (node (node (lf 1812111379) (lf 67076786634802) (lf 1812111379) (lf 1812111379)) (node (lf 1053937981860438178) (lf 117659019165736) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13356277955) (lf 6510321741)) (node (node (lf 119309428007063) (lf 3162383) (lf 119309428007063) (lf 119309428007063)) (node (lf 106114751766697) (lf 128658296356966) (lf 106114751766697) (lf 106114751766697)) (lf 8560262138234951729288) (lf 141302345490649)) (node (node (lf 12819112095) (lf 3318163) (lf 12819112095) (lf 12819112095)) (lf 35737953443865) (lf 8781650092566125297862) (lf 13282196226605859799080))) (node (node (node (lf 7379382255801213173892) (lf 140203773485231) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875364007) (lf 1106040) (lf 127005875364007) (lf 127005875364007)) (lf 105015911309471) (lf 8120967257)) (node (node (lf 1946329107) (lf 8188035132) (lf 1946329107) (lf 1946329107)) (node (lf 11879686309) (lf 131953610063926) (lf 11879686309) (lf 11879686309)) (lf 56629748359235) (lf 69825498701911)) (node (node (lf 10404369013426501156891) (lf 3244321) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 3959840787) (lf 129206509461699) (lf 9445746397716005126304)) (node (node (lf 53330676293657) (lf 1105925) (lf 53330676293657) (lf 53330676293657)) (lf 4501284810151336230938) (lf 123709085573321) (lf 59930565173291))) (node (node (node (lf 918828892453732484) (lf 508967238281003056) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716168335525) (lf 14362484822) (lf 101716168335525) (lf 101716168335525)) (lf 292766964886405152) (lf 123159866572952)) (node (node (lf 30238650327059) (lf 140754602934462) (lf 30238650327059) (lf 30238650327059)) (node (lf 7449468967) (lf 123158187999296) (lf 7449468967) (lf 7449468967)) (lf 118211393151171) (lf 123710025195727)) (node (node (lf 4093878299) (lf 3309867) (lf 4093878299) (lf 4093878299)) (lf 34638307680279) (lf 7315628109) (lf 129757942939812)) (node (node (lf 8265006124671490523280) (lf 12885991488) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 4094124061) (lf 6107619411) (lf 7584194667))))) (node (node (node (node (node (lf 548869) (lf 7584194605) (lf 548869) (lf 548869)) (node (lf 6644080675) (lf 14630469637) (lf 6644080675) (lf 6644080675)) (lf 4362575901) (lf 6241804357)) (node (node (lf 385031) (lf 141303419363565) (lf 385031) (lf 385031)) (node (lf 128105521160359) (lf 15435874321) (lf 128105521160359) (lf 128105521160359)) (lf 106115691323553) (lf 4501428942933745877066)) (node (node (lf 84023517438318590189256710) (lf 141304358904001) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819243183) (lf 139650862661696) (lf 12819243183) (lf 12819243183)) (lf 8486430125394151096454) (lf 123710025162911)) (node (node (lf 4093878293) (lf 3277113) (lf 4093878293) (lf 4093878293)) (lf 252231819058266134) (lf 14027432133) (lf 61029808365607))) (node (node (node (lf 1597603) (lf 62129856897071) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 1105937) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956091) (lf 52232641372183)) (node (node (lf 1187857) (lf 9445818464107210014896) (lf 1187857) (lf 1187857)) (node (lf 10994736881380184383522) (lf 119856968712216) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 9445602263833815416992) (lf 6510321755)) (node (node (lf 18143619768329) (lf 3178761) (lf 18143619768329) (lf 18143619768329)) (node (lf 62126769446957) (lf 123159932829786) (lf 62126769446957) (lf 62126769446957)) (lf 3837319128084159954952) (lf 1843297)) (node (node (lf 2214846487) (lf 3162443) (lf 2214846487) (lf 2214846487)) (lf 35737953558569) (lf 7449862223) (lf 1908841))) (node (node (node (lf 1122439) (lf 132507192090831) (lf 1122439) (lf 1122439)) (node (lf 88859811084653856798556166) (lf 14630469639) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 96114251522628260181950494) (lf 6510288983)) (node (node (lf 5570224147) (lf 8523833451) (lf 5570224147) (lf 5570224147)) (node (lf 7315234859) (lf 131952670539816) (lf 7315234859) (lf 7315234859)) (lf 4899512387) (lf 123709890977949)) (node (node (lf 7969822186296669536392) (lf 3326223) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8855234388183685070992) (lf 15704457322) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 58829979607107) (lf 123709890961617)) (node (node (lf 12819095703) (lf 3195245) (lf 12819095703) (lf 12819095703)) (lf 106115288719529) (lf 62128917192783) (lf 132506789404841))) (node (node (node (lf 630829) (lf 8855513644349823500462) (lf 630829) (lf 630829)) (node (lf 1384489) (lf 11274616849) (lf 1384489) (lf 1384489)) (lf 140200551833759) (lf 66526963769417)) (node (node (lf 237589) (lf 69826438225983) (lf 237589) (lf 237589)) (node (lf 15906349229) (lf 117660227125306) (lf 15906349229) (lf 15906349229)) (lf 56630687883331) (lf 69825364451415)) (node (node (lf 120409073885339) (lf 3195173) (lf 120409073885339) (lf 120409073885339)) (lf 4094107669) (lf 1053962173398221003) (lf 6913024035)) (node (node (lf 106113677910169) (lf 1089553) (lf 106113677910169) (lf 106113677910169)) (lf 103916399583387) (lf 132506252353741) (lf 4501492001575335968810)))) (node (node (node (node (lf 286739) (lf 132507057873069) (lf 286739) (lf 286739)) (node (lf 6644129827) (lf 15435874309) (lf 6644129827) (lf 6644129827)) (lf 499757) (lf 50583441129540)) (node (node (lf 647215) (lf 132507192074449) (lf 647215) (lf 647215)) (node (lf 6789194545579406164104) (lf 16107044881) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115557171361) (lf 4501428942383386017818)) (node (node (lf 100615985504407) (lf 141304291786944) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452267) (lf 126457259802696) (lf 16040452267) (lf 16040452267)) (lf 1646665) (lf 140202699612375)) (node (node (lf 10537361557) (lf 3277119) (lf 10537361557) (lf 10537361557)) (lf 101717107859607) (lf 15906480325) (lf 495453140528414758))) (node (node (node (lf 172037) (lf 61030076833871) (lf 172037) (lf 172037)) (node (lf 774711505958748292) (lf 11274616839) (lf 774711505958748292) (lf 774711505958748292)) (lf 69823350956079) (lf 423386749323493398)) (node (node (lf 663569) (lf 9445818463007429755056) (lf 663569) (lf 663569)) (node (lf 129204227498147) (lf 131951596797976) (lf 129204227498147) (lf 129204227498147)) (lf 5570601027) (lf 761947)) (node (node (lf 3246879172297385738248) (lf 3326217) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 91882494649641645491191824) (lf 14630715482) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 119311039013063) (lf 436900847076180048)) (node (node (lf 4228112411) (lf 3178833) (lf 4228112411) (lf 4228112411)) (lf 66524279136281) (lf 16040730831) (lf 66527500755017))) (node (node (node (lf 1122313) (lf 132507192058031) (lf 1122313) (lf 1122313)) (node (lf 127004935774371) (lf 15435874311) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117051) (lf 53332287348809)) (node (node (lf 10134659219) (lf 8255266875) (lf 10134659219) (lf 10134659219)) (node (lf 4094009381) (lf 105565330604086) (lf 4094009381) (lf 4094009381)) (lf 112713432342723) (lf 123160135041180)) (node (node (lf 32437539397651) (lf 3277079) (lf 32437539397651) (lf 32437539397651)) (node (lf 483379) (lf 17046683768) (lf 483379) (lf 483379)) (lf 113813212455107) (lf 123709890896033)) (node (node (lf 1318945) (lf 3285391) (lf 1318945) (lf 1318945)) (lf 105565532897448) (lf 62128917192777) (lf 15638012073))) (node (node (node (lf 1679505) (lf 1974385) (lf 1679505) (lf 1679505)) (node (lf 57727649128487) (lf 12482723857) (lf 57727649128487) (lf 57727649128487)) (lf 35738356260913) (lf 123709622509769)) (node (node (lf 85772108734596) (lf 69826371108926) (lf 85772108734596) (lf 85772108734596)) (node (lf 3288719399) (lf 128655343566906) (lf 3288719399) (lf 3288719399)) (lf 98531217821735768159698950) (lf 69825364418639)) (node (node (lf 120409073868947) (lf 3211559) (lf 120409073868947) (lf 120409073868947)) (lf 32989107339284) (lf 6241755211) (lf 1941737)) (node (node (lf 123705863938201) (lf 11274616837) (lf 123705863938201) (lf 123705863938201)) (lf 855787295844155546) (lf 8855446076609906966672) (lf 131407411765419)))) (node (node (node (node (lf 1204357) (lf 16175177901) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 16107044869) (lf 11476983971) (lf 11476983971)) (lf 864795044787617948) (lf 50583441014804)) (node (node (lf 1695889) (lf 132507057856689) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123400) (lf 17046683665) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197728417) (lf 122610245001371)) (node (node (lf 118208171532435) (lf 3187075) (lf 118208171532435) (lf 118208171532435)) (node (lf 8781505959783715651750) (lf 139651399532616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 48933703852103) (lf 140202699579599)) (node (node (lf 12684894365) (lf 3195205) (lf 12684894365) (lf 12684894365)) (lf 101167352037526) (lf 5436465227) (lf 131407277777063))) (node (node (node (lf 1220741) (lf 69826438291535) (lf 1220741) (lf 1220741)) (node (lf 30239724216359) (lf 12482723847) (lf 30239724216359) (lf 30239724216359)) (lf 69823216705591) (lf 122609976533143)) (node (node (lf 1712273) (lf 811091) (lf 1712273) (lf 1712273)) (node (lf 129205167055019) (lf 102265856147496) (lf 129205167055019) (lf 129205167055019)) (lf 6644359235) (lf 6510321741)) (node (node (lf 101715631349911) (lf 3260685) (lf 101715631349911) (lf 101715631349911)) (node (lf 106114751783081) (lf 131956428636256) (lf 106114751783081) (lf 106114751783081)) (lf 8560262142083443769540) (lf 436899747296051232)) (node (node (lf 6375858207) (lf 3211615) (lf 6375858207) (lf 6375858207)) (lf 3825541145) (lf 14966972615) (lf 66528037642281))) (node (node (node (lf 79791760605864921497911300) (lf 131407411994831) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617059360931) (lf 16107044871) (lf 100617059360931) (lf 100617059360931)) (lf 140200686117039) (lf 48934106505241)) (node (node (lf 1220629) (lf 7315628093) (lf 1220629) (lf 1220629)) (node (lf 11611234469) (lf 123157516910646) (lf 11611234469) (lf 11611234469)) (lf 918844288368394372) (lf 69825498701915)) (node (node (lf 50031738707987) (lf 3277083) (lf 50031738707987) (lf 50031738707987)) (lf 3691405347) (lf 129206375243971) (lf 9445746397716005191888)) (node (node (lf 35736342732825) (lf 3187075) (lf 35736342732825) (lf 35736342732825)) (lf 33539064487979) (lf 114912858317001) (lf 61030211084387))) (node (node (node (lf 1417373) (lf 62129722695761) (lf 1417373) (lf 1417373)) (node (lf 3837174995301750325256) (lf 13422362641) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 292768064666533920) (lf 123159866687688)) (node (node (lf 30238650343447) (lf 140203773386943) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228243499) (lf 109964048269376) (lf 4228243499) (lf 4228243499)) (lf 118211393167559) (lf 105785658228184424395685918)) (node (node (lf 1286173) (lf 3195179) (lf 1286173) (lf 1286173)) (lf 1499191) (lf 7315529805) (lf 1941669)) (node (node (lf 8264866511433774596240) (lf 12482723845) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 4362575931) (lf 745555) (lf 129758144315562)))) (node (node (node (node (lf 1335431) (lf 69826572574827) (lf 1335431) (lf 1335431)) (node (lf 2751766563) (lf 17046683653) (lf 2751766563) (lf 2751766563)) (lf 105565801250972) (lf 48934106488855)) (node (node (lf 1433759) (lf 141303419314353) (lf 1433759) (lf 1433759)) (node (lf 58827831894059) (lf 102264782405656) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933595545776) (lf 999920078253801626)) (node (node (lf 7895918115861830975622) (lf 3260675) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62125695688745) (lf 128657222615126) (lf 62125695688745) (lf 62125695688745)) (lf 3837319128084159971396) (lf 9371954918371161194654)) (node (node (lf 14832607389) (lf 3211591) (lf 14832607389) (lf 14832607389)) (lf 4362543159) (lf 6375989323) (lf 1071984270166769830))) (node (node (node (lf 73735) (lf 110621361578709332299202606) (lf 73735) (lf 73735)) (node (lf 56628003266595) (lf 13422362631) (lf 56628003266595) (lf 56628003266595)) (lf 69823216672799) (lf 118761685827734)) (node (node (lf 3422724115) (lf 1040507) (lf 3422724115) (lf 3422724115)) (node (lf 1053944579064430763) (lf 119858042454056) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13624713411) (lf 6510321693)) (node (node (lf 119309428007061) (lf 3211535) (lf 119309428007061) (lf 119309428007061)) (node (lf 132503030833321) (lf 131956831289446) (lf 132503030833321) (lf 132503030833321)) (lf 8560262142083443769480) (lf 123710025179297)) (node (node (lf 14966595743) (lf 3342687) (lf 14966595743) (lf 14966595743)) (lf 66524816023593) (lf 1712209) (lf 16175145191))) (node (node (node (lf 7379454313395251101828) (lf 140203773452495) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6715398561535624495238) (lf 17046683655) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551866551) (lf 6510288921)) (node (node (lf 172051) (lf 67077457805372) (lf 172051) (lf 172051)) (node (lf 12685025453) (lf 12214796342) (lf 12685025453) (lf 12685025453)) (lf 47834058006599) (lf 53332690001951)) (node (node (lf 102815008792731) (lf 3277089) (lf 102815008792731) (lf 102815008792731)) (lf 3825623061) (lf 129207314800843) (lf 9445746397715736690848)) (node (node (lf 87045020344130017658339344) (lf 1089543) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 4501284810151336165402) (lf 132505178595529) (lf 4501501009324950700106))) (node (node (node (lf 253969) (lf 508967238280806448) (lf 253969) (lf 253969)) (node (lf 92919941079177) (lf 14630469649) (lf 92919941079177) (lf 92919941079177)) (lf 106115691421873) (lf 1794139)) (node (node (lf 47830836371475) (lf 1153061708313116862) (lf 47830836371475) (lf 47830836371475)) (node (lf 7449600047) (lf 126456722931776) (lf 7449600047) (lf 7449600047)) (lf 127007486173379) (lf 140202833862875)) (node (node (lf 6241361947) (lf 3178801) (lf 6241361947) (lf 6241361947)) (lf 30239992635415) (lf 14027432139) (lf 1892455)) (node (node (lf 1335331) (lf 13422362629) (lf 1335331) (lf 1335331)) (lf 499771) (lf 5839151171) (lf 62129722712141))))) (node (node (node (node (node (lf 155655) (lf 13429734148749316948012) (lf 155655) (lf 155655)) (node (lf 2886000675) (lf 14630821978) (lf 2886000675) (lf 2886000675)) (lf 532541) (lf 6241804309)) (node (node (lf 647175) (lf 132507192107217) (lf 647175) (lf 647175)) (node (lf 101716705222821) (lf 15436226662) (lf 101716705222821) (lf 101716705222821)) (lf 141300197744817) (lf 4501428942933745877018)) (node (node (lf 87421443301523) (lf 141304358772929) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040468655) (lf 117661166649416) (lf 16040468655) (lf 16040468655)) (lf 8486466154191170060422) (lf 140202833862863)) (node (node (lf 6241361941) (lf 3162431) (lf 6241361941) (lf 6241361941)) (lf 279253966913847318) (lf 14832771277) (lf 56631493189671))) (node (node (node (lf 873787397950718084) (lf 69826572574799) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11342749859) (lf 1187975) (lf 11342749859) (lf 11342749859)) (lf 35738356211759) (lf 423386749323591750)) (node (node (lf 139273) (lf 8892402629997261095088) (lf 139273) (lf 139273)) (node (lf 102816082665643) (lf 123155503644696) (lf 102816082665643) (lf 102816082665643)) (lf 1597507) (lf 53332555817037)) (node (node (lf 48930482233367) (lf 3211529) (lf 48930482233367) (lf 48930482233367)) (node (lf 62126769446953) (lf 126458467762266) (lf 62126769446953) (lf 62126769446953)) (lf 114912455614661) (lf 53332690051153)) (node (node (lf 4228128799) (lf 3195211) (lf 4228128799) (lf 4228128799)) (lf 66524816023607) (lf 14027448523) (lf 66528037642343))) (node (node (node (lf 1237127) (lf 132507192090799) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952352403462) (lf 14630838362) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691405495) (lf 5973401673)) (node (node (lf 3422773267) (lf 8523833435) (lf 3422773267) (lf 3422773267)) (node (lf 3288703013) (lf 11275272232) (lf 3288703013) (lf 3288703013)) (lf 5167947843) (lf 123160135155916)) (node (node (lf 7969822190145161576584) (lf 3162391) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8855301943827497320592) (lf 139653681234026) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 12175256455500821782594) (lf 141302345474265)) (node (node (lf 14966579351) (lf 3309933) (lf 14966579351) (lf 14966579351)) (lf 106115288719513) (lf 53331750395977) (lf 128108608430249))) (node (node (node (lf 9887797121271134814212) (lf 9372026984762365821102) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663461) (lf 11275477032) (lf 26940786663461) (lf 26940786663461)) (lf 7084410014100092207262) (lf 53332287234073)) (node (node (lf 86321931657363) (lf 69827176546398) (lf 86321931657363) (lf 86321931657363)) (node (lf 8707709976289488486564) (lf 119859250413626) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687948871) (lf 52232909938719)) (node (node (lf 102815008776339) (lf 3227941) (lf 102815008776339) (lf 102815008776339)) (lf 3825508373) (lf 1053962173398212802) (lf 7181459523)) (node (node (lf 123705863954585) (lf 1187973) (lf 123705863954585) (lf 123705863954585)) (lf 105015911211163) (lf 132506252353737) (lf 4501501008774590709802)))) (node (node (node (node (lf 548883) (lf 15906726093) (lf 548883) (lf 548883)) (node (lf 3615787041520735256611) (lf 15436128358) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 499741) (lf 50583441129492)) (node (node (lf 9961593105864873607174) (lf 141303419363537) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123428) (lf 16107315312) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197728441) (lf 122610379350219)) (node (node (lf 118208171548823) (lf 141304291655872) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819226791) (lf 128656283091016) (lf 12819226791) (lf 12819226791)) (lf 44535120453701) (lf 122610245099679)) (node (node (lf 12684861595) (lf 3309887) (lf 12684861595) (lf 12684861595)) (lf 105015642742935) (lf 15906611405) (lf 468430992672604198))) (node (node (node (lf 303109) (lf 61030076833839) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 11275395112) (lf 1368103) (lf 1368103)) (lf 69823350956063) (lf 423386199232135190)) (node (node (lf 1187977) (lf 1007715) (lf 1187977) (lf 1187977)) (node (lf 129205167038635) (lf 10201530392) (lf 129205167038635) (lf 129205167038635)) (lf 6644342851) (lf 6241869853)) (node (node (lf 3246879176145877778440) (lf 3178765) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 91882494649641645356941328) (lf 139652607492186) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 114912455614601) (lf 436900847076180000)) (node (node (lf 6375596059) (lf 3211601) (lf 6375596059) (lf 6375596059)) (lf 4362543145) (lf 13893198023) (lf 66527500754985))) (node (node (node (lf 40134926082057) (lf 140203907735759) (lf 40134926082057) (lf 40134926082057)) (node (lf 100617059377319) (lf 15436144742) (lf 100617059377319) (lf 100617059377319)) (lf 106115691372719) (lf 66526963769431)) (node (node (lf 10403094675) (lf 8255283293) (lf 10403094675) (lf 10403094675)) (node (lf 7315234853) (lf 109963377180726) (lf 7315234853) (lf 7315234853)) (lf 13490495683) (lf 1826911)) (node (node (lf 50031738724379) (lf 3162395) (lf 50031738724379) (lf 50031738724379)) (lf 417827) (lf 120410416455883) (lf 141302345474209)) (node (node (lf 35736342749209) (lf 3309935) (lf 35736342749209) (lf 35736342749209)) (lf 101717040758936) (lf 101553310987325458780586000) (lf 132506789159081))) (node (node (node (lf 1286277) (lf 62129856946281) (lf 1286277) (lf 1286277)) (node (lf 26940786647049) (lf 12483436602) (lf 26940786647049) (lf 26940786647049)) (lf 35738356260897) (lf 123709622509721)) (node (node (lf 1237015) (lf 141304358887647) (lf 1237015) (lf 1237015)) (node (lf 4228259887) (lf 131953878499386) (lf 4228259887) (lf 4228259887)) (lf 113812943986883) (lf 69825364418591)) (node (node (lf 837756402579759250) (lf 3227943) (lf 837756402579759250) (lf 837756402579759250)) (lf 30789681315860) (lf 7315497035) (lf 1908933)) (node (node (lf 123708011454621) (lf 11275378728) (lf 123708011454621) (lf 123708011454621)) (lf 103366643761306) (lf 8855446076609906933904) (lf 130857723322570)))) (node (node (node (node (lf 1335429) (lf 1080994218401956012) (lf 1335429) (lf 1335429)) (node (lf 93469629776035) (lf 16107217008) (lf 93469629776035) (lf 93469629776035)) (lf 105565801365676) (lf 1761367)) (node (node (lf 1302663) (lf 141303419347121) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034107016) (lf 17046839422) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115288670369) (lf 122060556427466)) (node (node (lf 118209782145171) (lf 3195139) (lf 118209782145171) (lf 118209782145171)) (node (lf 1450033) (lf 119861129461846) (lf 1450033) (lf 1450033)) (lf 44535120453641) (lf 140202699579551)) (node (node (lf 14832378013) (lf 3227973) (lf 14832378013) (lf 14832378013)) (lf 855785096552431766) (lf 5436465223) (lf 131407143297191))) (node (node (node (lf 1351813) (lf 69826438291503) (lf 1351813) (lf 1351813)) (node (lf 56628003282983) (lf 12483354682) (lf 56628003282983) (lf 56628003282983)) (lf 69823216705583) (lf 122060287959238)) (node (node (lf 1204243) (lf 811059) (lf 1204243) (lf 1204243)) (node (lf 129205167022243) (lf 105564391079976) (lf 129205167022243) (lf 129205167022243)) (lf 6644392003) (lf 794717)) (node (node (lf 119307817394327) (lf 3293453) (lf 119307817394327) (lf 119307817394327)) (node (lf 132503030849705) (lf 15033368672) (lf 132503030849705) (lf 132503030849705)) (lf 7969930299079227113608) (lf 123710025212121)) (node (node (lf 10805829787) (lf 3277151) (lf 10805829787) (lf 10805829787)) (lf 8120639529) (lf 16040714439) (lf 62129453998121))) (node (node (node (lf 110512261243017) (lf 131407411994799) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005338427555) (lf 16107233392) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117023) (lf 66526426882073)) (node (node (lf 1677893651) (lf 8188166236) (lf 1677893651) (lf 1677893651)) (node (lf 12684992683) (lf 126456051843126) (lf 12684992683) (lf 12684992683)) (lf 1630279) (lf 53332690034719)) (node (node (lf 10404224882845128286226) (lf 3178785) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3691405331) (lf 129207314784459) (lf 8302034753247350751392)) (node (node (lf 53328528777241) (lf 3219847) (lf 53328528777241) (lf 53328528777241)) (lf 33539064487963) (lf 123709085573325) (lf 61030211084331))) (node (node (node (lf 1679517) (lf 62129722695729) (lf 1679517) (lf 1679517)) (node (lf 3837174995301750308872) (lf 13422960712) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 292768064666468384) (lf 123159866687640)) (node (node (lf 47830836387863) (lf 140754603065566) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449468971) (lf 117660629778496) (lf 7449468971) (lf 7449468971)) (lf 127007486189767) (lf 105785658223678075989245982)) (node (node (lf 2214830107) (lf 3244331) (lf 2214830107) (lf 2214830107)) (lf 34638441930791) (lf 6241755205) (lf 15906414757)) (node (node (lf 8265006124671624773776) (lf 12483338298) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 4362575931) (lf 680003) (lf 130857655943338)))) (node (node (node (node (lf 1597575) (lf 62129856929871) (lf 1597575) (lf 1597575)) (node (lf 3020202019) (lf 17046741118) (lf 3020202019) (lf 3020202019)) (lf 1564735) (lf 52232641470535)) (node (node (lf 1695903) (lf 132506789224625) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 105563317338136) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545760) (lf 120960977551514)) (node (node (lf 7896026205551422750854) (lf 3293443) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 62126769446959) (lf 131955757547606) (lf 62126769446959) (lf 62126769446959)) (lf 3246987285079943315464) (lf 9371954918371161129118)) (node (node (lf 8117414157133615939732) (lf 3227975) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 3825655849) (lf 7449731147) (lf 127558852591782))) (node (node (node (lf 188423) (lf 110621361574202983892762670) (lf 188423) (lf 188423)) (node (lf 56628540137507) (lf 13422878792) (lf 56628540137507) (lf 56628540137507)) (lf 96111964126363120197550110) (lf 999917878962077846)) (node (node (lf 5570207763) (lf 1007723) (lf 5570207763) (lf 5570207763)) (node (lf 1417261) (lf 123156577386536) (lf 1417261) (lf 1417261)) (lf 13624729795) (lf 761933)) (node (node (lf 6789122479188201341064) (lf 3244303) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132504104607917) (lf 15436021862) (lf 132504104607917) (lf 132504104607917)) (lf 8560262142083443753096) (lf 141302345490641)) (node (node (lf 10671579287) (lf 3228003) (lf 10671579287) (lf 10671579287)) (lf 66524816023577) (lf 44535523156041) (lf 15638257865))) (node (node (node (lf 237585) (lf 140203773452463) (lf 237585) (lf 237585)) (node (lf 8486285992611741450374) (lf 17046757502) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551866543) (lf 8120901705)) (node (node (lf 1946361877) (lf 7248511036) (lf 1946361877) (lf 1946361877)) (node (lf 15906250925) (lf 139650191573046) (lf 15906250925) (lf 15906250925)) (lf 56630151028807) (lf 69825498701903)) (node (node (lf 120407194837147) (lf 3293473) (lf 120407194837147) (lf 120407194837147)) (lf 4094058533) (lf 129207314768067) (lf 9445746396616225063072)) (node (node (lf 87046200935750735069642768) (lf 1106053) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 4501275802401721630746) (lf 132506252353743) (lf 4501501009324950700074))) (node (node (node (lf 385041) (lf 508967238012370992) (lf 385041) (lf 385041)) (node (lf 101716705222823) (lf 14630920282) (lf 101716705222823) (lf 101716705222823)) (lf 141300197744829) (lf 52233044189259)) (node (node (lf 47832446984211) (lf 1153061708313116862) (lf 47832446984211) (lf 47832446984211)) (node (lf 4058562945784431853606) (lf 128655746220096) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 127008023044291) (lf 123710025195679)) (node (node (lf 2214830101) (lf 3211569) (lf 2214830101) (lf 2214830101)) (lf 34638307581975) (lf 13758980293) (lf 57731273482279)) (node (node (lf 2617548835) (lf 13422862408) (lf 2617548835) (lf 2617548835)) (lf 4094124077) (lf 5839151123) (lf 7315742797))))) (node (node (node (node (node (lf 286727) (lf 16175177963) (lf 286727) (lf 286727)) (node (lf 3422871587) (lf 15033171973) (lf 3422871587) (lf 3422871587)) (lf 4362575917) (lf 6241853461)) (node (node (lf 385055) (lf 132507192107185) (lf 385055) (lf 385055)) (node (lf 128105521160357) (lf 15704342545) (lf 128105521160357) (lf 128105521160357)) (lf 141300197744801) (lf 4501428942933745811482)) (node (node (lf 100615582834835) (lf 141303419248833) (lf 100615582834835) (lf 100615582834835)) (node (lf 11745452199) (lf 119860189937736) (lf 11745452199) (lf 11745452199)) (lf 8486466157489772093574) (lf 140202833862815)) (node (node (lf 6241624093) (lf 3211583) (lf 6241624093) (lf 6241624093)) (lf 279253416822489110) (lf 15906513101) (lf 61029808136231))) (node (node (node (lf 1089541) (lf 69826572574767) (lf 1089541) (lf 1089541)) (node (lf 11611185315) (lf 10200743943) (lf 11611185315) (lf 11611185315)) (lf 35738356211743) (lf 423386749323591702)) (node (node (lf 270353) (lf 9445818464107209818288) (lf 270353) (lf 270353)) (node (lf 129204361732267) (lf 126454038577176) (lf 129204361732267) (lf 129204361732267)) (lf 4765294659) (lf 6510321755)) (node (node (lf 18143619751945) (lf 3227913) (lf 18143619751945) (lf 18143619751945)) (node (lf 91880723694654925561987088) (lf 128657491050586) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 119310502125765) (lf 53332690051105)) (node (node (lf 6375612447) (lf 3244363) (lf 6375612447) (lf 6375612447)) (lf 31339772715033) (lf 14027448519) (lf 62129454243913))) (node (node (node (lf 1368199) (lf 140203907735783) (lf 1368199) (lf 1368199)) (node (lf 96218610196643) (lf 15033171975) (lf 96218610196643) (lf 96218610196643)) (lf 106115691405487) (lf 8120901719)) (node (node (lf 5570256915) (lf 8523833403) (lf 5570256915) (lf 5570256915)) (node (lf 4094042157) (lf 139649252048936) (lf 4094042157) (lf 4094042157)) (lf 5167980613) (lf 123160135155868)) (node (node (lf 7969822190145161560200) (lf 3211543) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8855301943827497287824) (lf 16107110512) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 12175328513094859710530) (lf 123709890961569)) (node (node (lf 14966841503) (lf 3342701) (lf 14966841503) (lf 14966841503)) (lf 101717107875993) (lf 62127843418185) (lf 16175145161))) (node (node (node (lf 1286289) (lf 9372026984762097385646) (lf 1286289) (lf 1286289)) (node (lf 22542605918217) (lf 12214255633) (lf 22542605918217) (lf 22542605918217)) (lf 9371810785588483047582) (lf 66526963769369)) (node (node (lf 83572884127876) (lf 69827176546366) (lf 83572884127876) (lf 83572884127876)) (node (lf 1433647) (lf 123157785346106) (lf 1433647) (lf 1433647)) (lf 98530627489893313900199942) (lf 69825364451407)) (node (node (lf 120407194820755) (lf 3309861) (lf 120407194820755) (lf 120407194820755)) (lf 4093943829) (lf 1679437) (lf 7181459491)) (node (node (lf 123708011454623) (lf 10200743941) (lf 123708011454623) (lf 123708011454623)) (lf 104466222637226) (lf 8265082710607389065360) (lf 131407546245323)))) (node (node (node (node (lf 548899) (lf 15906726061) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 15704342533) (lf 11208532131) (lf 11208532131)) (lf 106115557187757) (lf 48384015106068)) (node (node (lf 1302673) (lf 132507191877809) (lf 1302673) (lf 1302673)) (node (lf 8560081976655523119240) (lf 983057) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115557105825) (lf 122610379350171)) (node (node (lf 118209782161559) (lf 141303352131776) (lf 118209782161559) (lf 118209782161559)) (node (lf 16040452263) (lf 131954818023496) (lf 16040452263) (lf 16040452263)) (lf 48933166964805) (lf 140202699612367)) (node (node (lf 14832345243) (lf 3350935) (lf 14832345243) (lf 14832345243)) (lf 104465954168998) (lf 8707854109071898132676) (lf 495453140528185382))) (node (node (node (lf 565253) (lf 69826438324303) (lf 565253) (lf 565253)) (node (lf 30239321546787) (lf 12214255623) (lf 30239321546787) (lf 30239321546787)) (lf 34638576148527) (lf 122610110881991)) (node (node (lf 1319057) (lf 1007699) (lf 1319057) (lf 1319057)) (node (lf 102816082649251) (lf 139648178307096) (lf 102816082649251) (lf 102816082649251)) (lf 5033746499) (lf 6241869901)) (node (node (lf 3246879176145877762056) (lf 3195149) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 106114751783085) (lf 126458870415456) (lf 106114751783085) (lf 106114751783085)) (lf 128107668906183) (lf 436900847076114464)) (node (node (lf 4228112407) (lf 3342673) (lf 4228112407) (lf 4228112407)) (lf 4362543129) (lf 14966972619) (lf 57731273269289))) (node (node (node (lf 79790579942186610048679940) (lf 140203907735727) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338443943) (lf 15704342535) (lf 127005338443943) (lf 127005338443943)) (lf 106115691372703) (lf 53332287348761)) (node (node (lf 10403111059) (lf 8255283261) (lf 10403111059) (lf 10403111059)) (node (lf 7315365933) (lf 117659958689846) (lf 7315365933) (lf 7315365933)) (lf 13758931139) (lf 53332690034775)) (node (node (lf 32437673615379) (lf 3195163) (lf 32437673615379) (lf 32437673615379)) (lf 417811) (lf 129206509478091) (lf 141302345441489)) (node (node (lf 53328528793625) (lf 3342703) (lf 53328528793625) (lf 53328528793625)) (lf 105565532782744) (lf 101553901283135817486237712) (lf 1080992019110232232))) (node (node (node (lf 1417349) (lf 62129856946257) (lf 1417349) (lf 1417349)) (node (lf 3837174995301750325284) (lf 12885426193) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 35738221944865) (lf 119311441666201)) (node (node (lf 30238247673875) (lf 141304358887615) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449485359) (lf 12483231802) (lf 7449485359) (lf 7449485359)) (lf 118210990497987) (lf 105784551419033653416149022)) (node (node (lf 981871590655615122) (lf 3309863) (lf 981871590655615122) (lf 981871590655615122)) (lf 32988704571412) (lf 5436448837) (lf 1908901)) (node (node (lf 123708011454617) (lf 12214255621) (lf 123708011454617) (lf 123708011454617)) (lf 104466155389082) (lf 8855446076609772716176) (lf 130857723322538)))) (node (node (node (node (lf 1597573) (lf 1957999) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 983045) (lf 1351717) (lf 1351717)) (lf 105565801365660) (lf 48934106587159)) (node (node (lf 1433735) (lf 132507057660081) (lf 1433735) (lf 1433735)) (node (lf 1400875) (lf 92369177608216) (lf 1400875) (lf 1400875)) (lf 141300197695649) (lf 999920078253801626)) (node (node (lf 118209782210711) (lf 3219847) (lf 118209782210711) (lf 118209782210711)) (node (lf 62125695688749) (lf 123159664394326) (lf 62125695688749) (lf 62125695688749)) (lf 44535120437257) (lf 9371954918371161194702)) (node (node (lf 12684861589) (lf 3342661) (lf 12684861589) (lf 12684861589)) (lf 104465886920854) (lf 6376005711) (lf 130857454854342))) (node (node (node (lf 1613957) (lf 110620845065368920025317422) (lf 1613957) (lf 1613957)) (node (lf 56628540153895) (lf 12885426183) (lf 56628540153895) (lf 56628540153895)) (lf 69823216705567) (lf 999917878962077846)) (node (node (lf 1543675923) (lf 679987) (lf 1543675923) (lf 1543675923)) (node (lf 837765199746654370) (lf 109962437656616) (lf 837765199746654370) (lf 837765199746654370)) (lf 3615931174303144902723) (lf 6510321693)) (node (node (lf 119307280507017) (lf 3326221) (lf 119307280507017) (lf 119307280507017)) (node (lf 132504104607919) (lf 139653010145376) (lf 132504104607919) (lf 132504104607919)) (lf 8560226109437932765320) (lf 123710025212113)) (node (node (lf 10805829783) (lf 3293535) (lf 10805829783) (lf 10805829783)) (lf 8120639513) (lf 16040845519) (lf 66527500509225))) (node (node (node (lf 6198790635083801870468) (lf 140203773485263) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875298467) (lf 983047) (lf 127005875298467) (lf 127005875298467)) (lf 105015911309487) (lf 6510288969)) (node (node (lf 1677893651) (lf 8188166204) (lf 1677893651) (lf 1677893651)) (node (lf 15906218155) (lf 128655075131446) (lf 15906218155) (lf 15906218155)) (lf 47833655337027) (lf 53332690001999)) (node (node (lf 10404368998033204142098) (lf 3211553) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3959840803) (lf 120410416439491) (lf 9445746397716005191840)) (node (node (lf 53330676293661) (lf 57349) (lf 53330676293661) (lf 53330676293661)) (lf 4501284810151336230954) (lf 132505178595533) (lf 59930565173323))) (node (node (node (lf 1679533) (lf 508967238281003088) (lf 1679533) (lf 1679533)) (node (lf 97318121824421) (lf 14362001425) (lf 97318121824421) (lf 97318121824421)) (lf 292768064398032928) (lf 119311374549144)) (node (node (lf 47832447000599) (lf 140754603065534) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228243495) (lf 119859653066816) (lf 4228243495) (lf 4228243495)) (lf 127008023060679) (lf 123710025195735)) (node (node (lf 1946378261) (lf 3260715) (lf 1946378261) (lf 1946378261)) (lf 34638307680295) (lf 7315497029) (lf 1613989)) (node (node (lf 8265006124671624741008) (lf 12885426181) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 4094124077) (lf 679955) (lf 1941613)))) (node (node (node (node (lf 1335443) (lf 69826572574823) (lf 1335443) (lf 1335443)) (node (lf 3020234789) (lf 139271) (lf 3020234789) (lf 3020234789)) (lf 35738356244535) (lf 52232641470487)) (node (node (lf 1695919) (lf 141303419117745) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 109961363914776) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595480224) (lf 122060489179290)) (node (node (lf 1253401) (lf 3326211) (lf 1253401) (lf 1253401)) (node (lf 35737416605737) (lf 14362280022) (lf 35737416605737) (lf 35737416605737)) (lf 3837319124235667931144) (lf 9371954918370892693662)) (node (node (lf 1302559) (lf 3260743) (lf 1302559) (lf 1302559)) (lf 3825655833) (lf 6375989319) (lf 1071984270166769830))) (node (node (node (lf 319495) (lf 132507192090855) (lf 319495) (lf 319495)) (node (lf 56628540203047) (lf 14362001415) (lf 56628540203047) (lf 56628540203047)) (lf 96114251527134608856891422) (lf 122060220711062)) (node (node (lf 1812127763) (lf 1007707) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 126455112319016) (lf 3020251173) (lf 3020251173)) (lf 111063963566275) (lf 761885)) (node (node (lf 7969714099905612644488) (lf 3260687) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132504104607913) (lf 139653412798566) (lf 132504104607913) (lf 132504104607913)) (lf 1663051) (lf 123710025113761)) (node (node (lf 12819095707) (lf 3260777) (lf 12819095707) (lf 12819095707)) (lf 66524279021593) (lf 53331750412361) (lf 15638257833))) (node (node (node (lf 368657) (lf 9372026984762366017742) (lf 368657) (lf 368657)) (node (lf 8486322024707362447494) (lf 10200743953) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 140200551866527) (lf 5973286937)) (node (node (lf 1946361877) (lf 2089087) (lf 1946361877) (lf 1946361877)) (node (lf 12684992677) (lf 105565599039546) (lf 12684992677) (lf 12684992677)) (lf 56630687899719) (lf 69825498701855)) (node (node (lf 102814874558611) (lf 3326241) (lf 102814874558611) (lf 102814874558611)) (lf 4094058517) (lf 981897982156300482) (lf 7181492323)) (node (node (lf 87046201075363972919820304) (lf 139269) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 4501284809600976371738) (lf 123709085556937) (lf 4058770143806306730026))) (node (node (node (lf 647185) (lf 508966138500743216) (lf 647185) (lf 647185)) (node (lf 97318121824393) (lf 15033171985) (lf 97318121824393) (lf 97318121824393)) (lf 106115691389105) (lf 52233044189211)) (node (node (lf 47832447049751) (lf 140203706269886) (lf 47832447049751) (lf 47832447049751)) (node (lf 11879702699) (lf 131954281152576) (lf 11879702699) (lf 11879702699)) (lf 127008023109831) (lf 123710025162959)) (node (node (lf 4093911069) (lf 3309873) (lf 4093911069) (lf 4093911069)) (lf 279253966913945638) (lf 14832738507) (lf 61029942616103)) (node (node (lf 2885984291) (lf 14362001413) (lf 2885984291) (lf 2885984291)) (lf 4094124061) (lf 6107586627) (lf 7315742765))))))
set_option maxRecDepth 524288 in
private def p2314595 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x29d453083b701c22a2445e8c950ff21ffc546890714e2101463c836b0d7e22dc64b860e922f322c39c8c870c82245c53a867114c217c45488a89076e0384306860f192a234c26087f70ff20dc4546821719331f1c3bc491799162a4430a87390e46321c54488bd13c2028c0498091011e01ac03480670a1619dc08f8c950ff21ffc5468901120e2a54538841b080a0ec463c86ab0d7e29f434c86950ac2008401187fd00ca05b415c892f07ce245c20e895711d211cc37681dc992f28844f080a3098e130c304806506e20dac4968201069e2df264aca89117a024c048806b00d2235446b86ab07e210141fd8a7d14e229b434a8905120e158454a8a8d0046206c15c88e7083a0f9a649c4c10a6d324640b88e496fb244c5be4c8f883a0fc424f4c8b990e02cc05787590d9a2a2445e80b119161aac53e86fb152a239440b881b151a229c3b588a899171b343208c8b14f21bdc3368a7d14c232362f98c7e991722f432080b3016217c46418a610ce229d446a87f70ff22a3445587bb150a322626f8624990f190403580670d421b2c39a8745152231dc53a866b0ce229e4642ca61190717c463f4c8198f629a263fc0e10c1931de54488bd016602c463b87a30f622a344558c7d8fee235263bca89117a31dc46a4c7b88a2128263bca89016602c43fb87f9151a31dc4554c79880a236263bca89016602c4049809115221eec3b587c9150a229c532875f102e21a41da88f90f161e2411b84df14d229e4228845b0cda29c45368a6107ea0d2c63ac0e106d5268e0468837128226e44e6441793a6268a20ac41700e61052639c8bb11b130562f18c1498e30f0c637c251052531b612a879c98d7212c12a879898d30f0c1c74c4389fe310a633c58909a5319627e8c650f2e18fc4258849022e0282632c02309fa1e5c3ce884b04b5318e42588a898c3211c5424c5f87663176026812e8a5718e4295863e98b713e425f48fd88a6213c47e4c59909a176c4544c57879207bc0a24c558ce21d6a629c4f50f2d31463e08798987f30fc4f74c4f93fe313650b8c4b8c8e2f9a624c3a1187d311e1248392988b09441c94c4390921e5a61fc02d005630fa620c4f70c7530fe1a4836c987b13543d04c3b8852239a61cc22d072530de36c8c35885223a2619c08d087a30c649f89cb131530be116878e985b1d7c3d28c2b89be1e225fbca1717ee0edc017802d00562f0c1b645998b2e16624d8c9d313613086017802b1841250e4dd8921811a24844a14c2987f60f62613c5cb0e6130962fc86cf0d09308e25c850298431ad43094c1f9066239260ec16b07dd306e40880789833201c4524c178dba23aa60ac8111155304e2228390982309443cc4c0f88b60fa2606c6d911d1302e3898c0990b623d25edc02d00562f6a603c3990721301627b879698070c3405045998b322392600c66b0c712ffe37b863897fb1c0447c4bfb89ee18f25fcc8290f2125364e9894c97ef198450b4bf591d2168c4734bf38e161a625f8c08d02ae24ec4a7c9d5129d2fbe24683e897db18942d088e497d720944724be9867e12825f3c02f00562f962f8860e97c70fd446c4be18e12156c34f4bdf87860e525eec251072d2f6e1a5836c97b31b4c4744bd78e1a18fa5eac55d0d3d2f4e26a863e97a3207c4734bcf805a00ac1b64bcd8e1618fa5e5c6a711b12f2626e8788978f17743ac496d93a225b25e2c7c10f3f211c3cf4bc3916e183a5e0c4e50c4a168c3c44bbf89ee1e725dec93d133b27444ce4bbb8ebe22e25dcc5f90dc213943124bb792a625de4e58976976b0d2c1fd836897671d842fd88b8976312a42b485450992268c4e98990975716d45d54baf90ba16d40504bad856a1fd25d5c31101412ea62ae82b500492e265c488bd16612e9e40c8b2e974b03fc07e8ba0974703845524ba1847a08fc5b1cb6300212e460ad83e89717117c38a88fe97132e245c582b3056a0ab45408a49141222ec45f8b37164615742ad8555004a028403c8b9102d6117c0cd83e8973f0fa40e3869897232e245c582b3056a2a045248a09117622fc59b8b230aba2e440128b9d82d61a625cdc44907d12e3e07b8380971b08dc1bf4b89971e2e345c582b3055a2a045248a09117e2c8c0b4816317222e2403c8695173316343f64b8d97321a7c5c64b9997160acc5c68a8114922e3c5c8c7110e1e02825c5ca49150222ec59b8b9117121fd45c588bf1646156c0508b9788ba0fba5c8c8bb166e2e2c22f83ee97172a045248a09172206345c6816917162e4e3f787f505c6160403c4b91950229245c6816907ce2e443fa855b014222ec5c94b8b91762e2a5cac30d04292e4e22e8b36972306fc5408a490622028442b8b8f91762cda5c6c8bf16452e2e59b8b8990b2215c0504b8792762e160328b83922e24ba5c0c8190f152dfe48980db16fb24440084b7b8aba1fca5bcc0e316ef0044032891113a624b25bac93913a626aa5b9c55b16e31c3c34a4b6f8866239a5b6c40511ad2dae27b863496d313b45b3c557097d2d961f2869896c7023448a89d512752d8649d808c96bf12ec3f64b5d878e05125adc10f0c752d66128879c96af2d5c58b866316092d5e326865116112d565668651159d2d4e1d083b115952d465a886590c8e2c5a5a8cb1f0c862cd25a7c16d002601e25a6c033019a062c0b6808f00f1) (ReplayFast.packedGroup 6 0x36162e588190f4e1fe443b4d838c8633726c0c44f1aff042c1c84d7d95d60fd457e4d7b8b0e179a6bcc3511aef107c1bf4c03808e300a6bac84f08ba23da6b9c335109e22a26b8c46311f135be1a58349159135b6231871511f135ae52c80a09ad3070c31f493993a624e26b3c4bb0ac1359647f88f50896243a4e4c9d31391358e0468101127e272c4a54d6186960da26afc45b072d35761a48b8e999b22ec6664d5b917623526acc22d0f19355e192887e9a4702cc05684d509be348a60cc0b3016220fc60c4ba997522a4263bc32508ed2ea653c8d5900ce01ac3658c77152a22ec3508ba9151a241c6ab4d5998ee2a5445d8ba9151a02cc05880af0d42235446c87f707e2229c40b88e7083a127c6ab4d53816602c43fb87bb115533b6076863e98ef33b45d48a8d0e6a02cc05786a112021d6c47a866b108231dc53a4cd18042033c6684cfd9186239a677c0e10c252ea65d486410e6a019c03586a10d961d14335866d14c233f45428cef14c202c4057808f13ca28940358a69075632545448d29152a22ec46a88d90fee0fc46a884d30692038463c836d14e2085c25187790f7e0f326a8c02109fa046431f4d2990a223d267ecba90c821a846778a69075602c4057834901c231fc68e836b115e29b41f8840514e2127c20e844b17a22a52677c0b1015e31fc68e88af14da236463c83f114e2111424f4ba99a521cd43508d511aa62a1431c810f14c218d426a811501da33f44f28a2519de325468e8a8914da356415a8ba9004a1a7c27783e514ea19a40708cf1025622bc459804d18f21e345328a71045a31a26acccf1115e22cc46a87890fee355640b87ee9aa7354439a8639021e298408a80ed0c6a279451286a109ee13f453a80250cd2095c6778c951512347453682b5042a0384112812b009a29926a8c7350d4235446a98a850c6a13f453483a1192a2a240768a6913ca28946aa8a95117623641f88d1d069229b41c0841d07ce353c15a8109004935564288d5a9aa729a46a880ed19fa1cd435086351aa62a546ac8d55102e356e47f841d1965356639a80b3015e019c03583a50d9629c4482875a9aab135453487890f1e22b4459822d046e29946aa8cf114c1355605880ad1aaa0f246abcc7914e13556149876f0515354e26a8a69016202bc45d881f11b21e3c4738b6f07e208dc20e842914da29946a78a71079212626a8c7350c71353e0478a250232353606783e89a9722d43c44d49883a11da67ec7b119fa29d26a3c8c511c933d63258cf49a8b04fc5304d4384961e626a0c81f0f1133fe20e842319fd33f605980ad0f461e9467e853a9a7f13543124d3d89be172c28d4d3b8cba182a69cc4c10c1534de21188e69a6b207c4724d338f8e22aa698c37d0f1d34be1c08ba506fd24f649e808c98c31e8c6304d2d89be18a2695c0ed0279318645487ab18c134a6033806b0d91349e3e48a64992b22f464a4d25804205ac6684d238a6a29d2690c5f919c9347e45786269a3334645324d1d9182327a68dc0ed0c4d34666388a8497c723045f14d17915e236268ac45b11ed344e5428237070534464238841150a1d7c5444d0f90ce1fb2686c3f514d9342e40c8d098ebe1e22683c5cb0cc61caa682c34906d1340e09580ed0c7511b6236872c99d3199c6744d01898214d267fc3e914d9336e4618cda99fb13dc5424bbd89ce2ef40464cfb81c20db267cc2370f1533de32b8cf58b961caa679c10f078a0512678c66118fd33be05780ad07320edc5308ce7821e051239ac73500d6019c36586f70d911cd6049808f19de1c7c39a8ce699df01ac0338cf10d9533ae0a28a6099cf29e45488ce70d4233ac6778a6099e31bec3644cef8c8e320a676c06b00ce1b2a675c647015e02b409f80d319ad33a60ec872c99cf03b453c85f10d9a2a44323862699cb03dc3134ce3864a21e2670c8171149337e350875899bb17c43054cdb9036239266cc4d50a6d335e2f8860c925b01942a284171259335612b87a099a7095c3ce4cd18ac21a7a667c8290f11333636c88e49997172c43b4cc98b9621fa663c4df0f193316414878a9987205c3c54cc18bf62df265fc41f070132f611b878c997717d42fb8b7684db09b40974cb9802225ac48ac9d5122932de27b8536970f2e1c0464cb585960b1423c4cb386920e02658c7e50fba15b42a24caf918630ee4148c3a990302c405783b1074232045384be581c22f92656c3f308e532ae116878a99530ec41a583f306d1329e3138a78994b0f9c5364ca18f8a1e5a64ec92d00c9321e3668758922f02c40578399074212642228a689227245c5408c87151222f435a891314ea31e45388c9d152a2a2445e80b30162024c048806b00d2235446c87f70ff20fc41fd8a8d14da1f1c452881711ce239420e86cd0da60f9c53e82b90d2a008c2b04c9d9512245c54086b5117a328464e8ca387e22362650c44b14da327e1fd88d8993b22f405880af093e240c5468c958ff22352489ca81117a278405880af0146142c33c88d511b231e43fb87f90ffa1ffc1f8840d07f629c4546806514da24b44898939192a2a544818c9b8896127a64ac8bd016602c464a88171052229464bc7bb1509325651080b1015e028c47388e5083a06cc36e8499011a0f1421c8a68991709446344917990e190464587391522245c53c866b0cda)) (q (ReplayFast.packedGroup 6 0x29443274e57838a04725d3cba716613956056805a9ca72a8c07b8ad094a3294458b86551549297608a839094b322fc4608ae494ab0d0c16e82d10fdd2946326866715412936502864d145129264de86a71409193e59a8b1f0c9e2ab2522c07502d9290602480470f41188645c878d0c420e0a51ecadb13ba084c1c74a31842228c251cc55d097d28d63f682d70fe928c6169822a945b0d4420f83a31719009650a8024945328045184a2593f228b2511c9f1145128165048a2493bb286451149d9943a27624eaca1113a9274e4fe89d293a327a44e849cb941a272a4e1c9ed138526fe4fa89be937b28144de40a193ca02824dcc9e5137126de4f189b6808700c4021403993b600e24c7c027131d016e018805a80af00c402b405980620162028c0a500a1013e052804e80a70294029405180760142027c03b009d014e01d805281432774050401d803a028200dc01b0141006600c80a0804b29540124a3194820092516ca39004928a65188024944b29240124a2394b200924ecca5d00492756528802493a728f401249d1945200924e5ca4d0049270e5168024937f28d401249bd948a00924dcca25004926de5118024812f025c0124095812a0092024c0490049011e02380248087010c0124039807200924c7c9d90049026604c8024808b01140124065931e0192008c98f0021257e4c7895e9257263c495408d9372023248ec9b9123925764dc895c934b26e44db4933939624ca48fc9cb123d246e4e5891a933f272c4df49859396267a494c9cb12511da64e887689233274448c498193a226024b2c9d112c925264e88948924f2744493497393aa270a4b8c9d5134925a64ea897292c727544b1494593a626124a0c9d312e124fe4e98968926f274c4a24769937a1da2046c941011924ce49f808c80cb24dc03249319262019248fc93300c9004648f8010923b2474008491b9236004248cc919002136de40f8db69b2f19446cb4c65803a31925d2c03d17492e8601f8ba09b1f01246c74d51803a3542488c02d122130b640c8c2c97f31d7c5fc4d8d809236326c0c3c51b01394648188fc99030e646404baf80922eba081c03d02050cae054832a865302a4194432d81520cb20edc0a703b5077e05381de83bb029c0ee4b6f918e2dba193c0a9064d08860168220820300f40804243807e090a120c03f0481091601f824489cf010427344eb808213aa274c04109d1132601784c8976300bc5d845cd81561732028c02900a1013e014804e8ba302ac2e845cf8156173a029c02900a5393e45d8b6c9af702cc6bd4c198f763062611c0491845319e01b8c668bdb02cc2f6450980921422280c0490a01141602485048a0f012428345038092140a02dc04300b517be05985ee8bcf02cc2f345eb816617aa2f4c0b30bd1039e01980e681d300cc074434381620d0a1a0c0b106810d1e058834683e302bc0f841f7815e07da02bc04300ad07e605781f880b3010c02c4bab80922eaa08cc0450231046e022811a84bf011c12f425b808e096a08ec0450239134e01b84d281d700cc075434581620d120fac0af03e90986023826084bb011c12e422b806a08aa0f9c0af03e537360198dcc9acf15f46b349118ec21d8c00882211222274c4b04e4d8caa3392725c1d9075e11ca724c19b0d96391e03b841a9c8b01540a24e438ab61a52720c4ff0f4138fe3ac875303de19da71ec55b0fd938ee2db85a9115138e645185ab115538de20e8e2c9c6b205c3cc8e33845a0dfa718c55b10a61fb2717c81f1c5b22ec4734e2b8ab616e2714c4f70c7d389e18583e69c4b01540a34e2384520a52710c4170a89381614b87dc9277062424e492f91763824417808d127627544978e050ffe1ff40324e1f899a12fa70ec1c107d1386e404880b00f138660c288d8927324e40464e178a9e1fb270ac2d70571384e36688f89c23137c6d34e0f89be3422706c84111ed382e16683689c131aec703c40d11b1381646b88d5081a102c35c80649c070bec17c837e9c0310ec6ffc6df11d137f606e840d06d537ee1a483a1081a23646fcc18506d524d603289b9126937de3718df58bf218926f9c1990ea937c645e8def8ff2235a6f6c6790c7137ae4518587115137a61168de781da0e0a6f2c1ed093d378e1f88de19176235a6efc807114530c6618808c922b24540084ddd8d421a526edc6a719292e0e1938065170625f24cac9d11329376617682eb06fd375e15983e69bab085c6dc4dd387e20f9a6e8c9ad132727544c94dcf870622dc3144dcb902e238c6e54dcd819a062c0744dcb8c5613543cd4dc980aa04f26e3c21307cd371626a87969b8722fc6d44dc190a223fa6dfc81711fd36f611e87630f1536ee46b8db98fee1de26dbc8211046023461884409b6b20a44724b7596ea02326a3c6d31a8d36ce15a83e69b631b344724daf8e1623fa0f9c1b5031207ca6d3cda70f1136b61f888d69b5723146d4c6a711a9369e45986289b4b241c2f288a89b47133429b4da1899a176c29b4d1f9a3e23925c9c3ef07ce06345c94d9f8d4e341a60dc813183526664e989989b3b09441c74d9b96de239c2118aca9b33095c1cb4d9789be18aa6cac6bb11b205fc3964d938876364637688e89b1f14042d385b51149363622c8baa9b1722c41b44d898dae1cc46c3c5950c4911f6246847d071d) (ReplayFast.packedGroup 6 0x3fa626a8c2e9fcf19bc76c4fe5846e3a327f1c76304621e2a7f0c92712613f7e39581a70e653f762e4857710ed3f6e3b289189fb3135c7e84fd783ae06143964fd5816e040a7b5c2ed04e5082e1058f6a9ef724d44bc83fb06963dea7e9c80110ed34fe2f88d3e9f8f0ecc63a4f7b976a3dec7e34fd18bf618927e7c321100621e27e6c02b005a0dba7e5c4b50a8d3f2614b8817104e0a7c4bc89350fde2a1a740c0ab1d013f1e1ee821b053d3f162f886249f87266c2734fc1896613a27dfcf1105e93ef60e78b869f77169c2f54fb39f661a527abcf571f0f3d2c59a4f57918e3d2c5238a0714fe2af47c3867b1eae10dc21a8f4e9f73250414f4e9b8e5a1cac0d181db0b923a6a7dbc64b0b9633d40c087308ff7171c3fd88769f6b08b461e4fb383821a727d8c1db1266256a7d7c7310ae21cb27d6c2590f413eae076812a9f53094c1c74edd809a148476e85229d57010401d8eab14750fe61a583f89bf31ef460242f586960dac1ec83d701b606b417a43f987f237e27d3c57917093e9610d836c9f47013c2904fa1852e1fba7cfc0ab014e1cca7cec3b51e213e6e31c810f15593e661fe88d705860f5a759c8271d653e5e21b843516c13e562df84db0a413e4e396872b03b615cc74d4f918af6179a7a3c4c70a45049e32c86b516c224e40468f47170a25ec4e6800b001e20043fe85730aee0cac41b87330c261eb476881269da73c7c49c8f6d12aa15cc7694f8f9da21e2a7c6c64d16413d467a88f8b9e963e1a7c4c3d90cfe23a27c3cb231f0b1aac68e4f838a8e26a40328a1f00213e063538d1c835306a405f81569eff06bc0d2812c9efb06cc36b8b609ef706ac7b14f798036270a7bbc01b13b93dd662489ee818718ac31280c302013dce05b85fd0c4d3db65c28f6d16c13dc64148b3c9edf16fc3984f6d8dba3c7c2cc86b91d3a1cc27b5c7d9053d3da66b083f71ecf086c5bb4f658bfa02fc3134f6386960fdc1b5891f01723d864a981569ea33d447a58b369ebf0ed45a54f5d834a1cb27a8c3d11cb63d447a58f569eb724d44bc829e9eb324e468e86bd0d7e0fdc64e4f5786960fec46b83d711ce1fdc3ea8297102e1fbc5984f5187a2396c7a84bed8dd62fb27aac5a10c493d4e3758c1e9ea33d447a58abc9ea310d421b867b1e96291c5038a7f166a3d3e1da834b07f6347446b8ef31ac23c441b585790436036c3028c9d1262246445c894d12821d940ab8f4d853e0f727a5c6b51a393c7e36e8f1e9e8b24e47a28b609e931f046024f478cb224e45b08ef51e8e3cec3064f4781be035c7a2cc9d098a24527a1c6d91e2d3d064148b309e7f1f1c4514f3d9dea3b9479dc5f50bee245279cc93916c224f448c8c9d1dea131279bc213056d392e1f98e4a9e6b17c45904f339606107c56e4f31821e3102797cf2d04ae18fc3848f0c988319bc6204f2d84ae13fc7864f2b814a02a413a4f2982921a62793c2ef05f209ba791c6591e453c9625688b89e4724e449e8b61193a3bd426289191e4317dc06d860c898b17d4262860a9d3f0e047018e9f02053c7e2cc872a9e3b207c57d4bb782ae2edc14f4f1b90f221dc18d8e809e330aac3f74f178be2189a78ac3f31e2707442394f1186960fe4787c0e306d53c3600e8019008d3c2e0268272824f049c1394f09929e25a414f83dd1e0f02e40ab4f05845a09ba5f8c04d0a450bd617a8bf09e070b7c1154f018ec23bfe3b18b629dfb20fc3cb4efb965e207c5994ef98982183a77bc4b90c7d3bd635b86b317093bce1da83f786960fda778c81f16dd3bbe10d821f19753bb635185f31dc93bae2fa85f716f93b363598ecc9dd3172c332872a9dcf043c0a04ee58cb631fa771c60112313b8621188e89dbf16745c34edd894e13aa76dca8314962e1a287c50f0a1a1caa76cc10f0c713b5e3b28ed58bfe22e2769c1db0e653b4611a823116c53b3e49c89908d4b1a94766c5c50e553b2e0e5849e9d93085c3bc4ec7864a11c2762c3c51d87043c1c843f787ee3b0610f83689d7f09d413981fd04893af611b8cc49d772d042e58b0c9d73105c64e4eb799ca2b6275ac5a70bcd3ace18d887c9d6310dc21a8b869d5f03b41c8415382a62dda756c94702013aae2e585209d5302ac053873094fb29f400e8019003626f2753c4c90022265a750c4b30b2a183430580db0a1a15bc7504ea5869622e274cce9902a93a8e48c895082eb068c05f817502a93a86264899113322df43b184e89d3f252449e4e9d83b63a6e48f895a9d33253c5b04e978bf2189a74ac3b1076a2ad2749c3b507422ac2748c8c7118a2b92747ce8f1d222c8c3718b169d231b4c36c8b149d1f2cdc59086cf16593a361a8837e9d172cd43538b2a9d131c4c38a801c9d0f16a42d9853a9d0b107c1fa84709d070ad45c94e818b92170c5c34e7f95d62bf420f83d89cfb07040b74e7b966e1a9c5964e7986160c3c10a4e7784aa1e8273ac2b51c361fba739ce1b0fd939c63e087969cdf230445e8aea9cdb16cc2d784be9cd70124022863a9cd316cc2844e67917e22f45934cc58ebe3312732c42308662b2a731cb4516922cfc730c8190fb5397e21988e88e372ba456a835108660f5a38bc71b013a1c5a72ec88911221fb272dc8c111762bc272cc1c5023529465288e590cc619a45524e599612199c54f4a51966a2ab43328b108c9f))) (q (q (ReplayFast.packedGroup 6 0x422e17882050539422619287b310f9421e20481d308f142161c0905f084e24e2841c8d711aa102420385712025420645a8368a0ff116c1f3507d91822e24573507b9502006c00c8a04a0f31a6434f819b0afe01e283bc041170a41aa83ac8b907020dfc3b080ef01e62e82839c3fb06d541c6389885b11fd41be4828bfca0db06f408c506b8b3e418e0d98b60a0bf0e0417b8382a0b317ec26b86289f9b38244588dfc9ef703541a7836a9e9f1f2c02a853897032d1459f889d8ebe2e0202dcff31ea23dec02d864107a210544838433083a3d3c56d906b155a19c433681ef078a395425082db0832066c0cb813d01da22727b1c01b003a011244ecb1f0be22c4448386270c521b3426a84df1c7e2cf444e888f0f2d3d3e1fd8435086e231c1a58d1d1f9a416482f86ab0ce23d8c5398a3b1e9d41661fd834b076a31d202dcff31ea20f447bd8415120e1cd4219841d20d6416456d805b155941668358ff31ea20f447bd8415120e10cc20e90631caa3d8c5669059153d418e1e89063082941860f78146a0b30f140f784a1028e0b6c0cb84189f3b1b9c60f4f7b9fe63d447ce906b084610cc20e9059084610d42198437083a231c82f86711ef5417e68e86ab06960fec7e68a2714be3d3a7cec423086610747f98f5120d63e7482ccb01120e41827cec423086610747f98f5120da3dee7b18af3120e417a7b1c3b507f610d421b88c706961edc32e8ef31f3a347446b8fcd06d61aac35e86050c1222e482c8f631ef61f641ee506d884610d421b90631f0a27dc51b8a6f118e3d3a831cf511fe6241c39a85e51a3a1a843ae81ef13d2015c831506b87f641a61a58fc6a0cf134c3bc5065907e1e62831c9070e6a17943e3853d0ee21344455833d00f207b4822875ca0c32b6c80f8aaca0bf2b3480f8a9ea0bb19a43298b1ea0b7122460a5059815602942918a72a0af1b9c472405b83de0f1425082db0832066c0cb875d028e179402d50558bc61d72829c4b909a5414624f874b1155413e19e849ea09b17cc342504b867a229a824c1ef093940ce195826e9fe73d441228ac320663fca81ec3fb118e0d2c68e8ffb207a23a27f9cff3145627ac53183fb118e0d2c68e8ffb207b1af435f8b85118e0f648108bf5035a2d8281dc1ff057e0a7a819cac3145627ac5318ac52076412481e83b7152e19b4819503d945627ac53183fb069640f41b586eb01c22ae43368a96a0931b342198ab1158628ac4f58a6320920edc54b8ed9206740cc55c50498e461b342198ab1084610dc51589eb14c6231c68e8ffb207a1af435f86eb170a2ae44ab8ed90c72077c54b80ed208f198481fc0e1025140ee5618a2b14c627ac81f4fc9840608827cdc6471e2d3d66070812a9e9b036c48c43f787f6231c68e88d70d7a1afc1fb8935138a20141a587d5918e1f5233fc2db068509167a88245208e19fc50b8a57151e3d347ac83b3155a19b458f86ed0dd63e6a7acc67f1f923d62819c6eb20793f265478a57142e0fec1a5903d0dd6412a7a6cf4d208e19fc1ce8adb07662ab43668ed9163e1bb43758a8f14ae285c7cdc3fb118e347446b8ffb10021afc5c290329e9b3d34823867f1eb32a3c52b8a1707f6231c1a583d920422fd40d68f589e9b411c33f8f4d07662ab44638d1d1ff610cc56d8a8f14ae285c366903b0dd63b6458f4f4da08e19fc1fb843315b62a3c52b8a170d9a0fec463834b1a3a235c1fc88011d621bac58f8fc71f3519fe1fd88c706960ed43d98d1d11ae3fec7e6836920420fe43fb88010ff2086c33f83d71f92239a33fc3f906960fec7e688c711c6409464e8f7b128219fc7a6504787f6231c1a58b4714a6284c54583b51de6347446b83f90af224d44e28805208e1f561eb87d511cd411e68e88c707f6235c2bc83b507f210dc21a8eb10dce3d3a122c8c7209223a41229046a0973f1c58f866d1559091646383b5048a23a2824c3fb118e2d1c5298a1315160ed47798d1d11ae23a447283f90af23ac449a882f138a2012823ca1714ae2a3c81f504383de3b9a122c435086610dc46388e519b6207c8218f85048941163508d1ca087209440f83f706962f3c21a843307f6231c3d98d1d11ae0fe4400887112623ac44b6803b1d7d41062598b7ca07f231c4728825207b231c68e8ffb20771afc35e8eb09e13191c7e24245976a086c1fb903b048a25ac1a583fb06d634741fc8f08a07702940548a8f20731ecc1394ee7878a3b9a81bc3af18e940d63b088b8a067231c5b08f97200140c64a186eea05f12f42d68500a05b22cc3c4502b8ece2462814c8e519b6207c59c50278e061bfc7865025815602a443e5023815e02cc5d48758a043231c21a9000a03f07bc1e2849ca03b068c0ef5019898e146a39ad019015e02cc39a875ca03707bc3368cf2a03302bc059875aa02f010401e8628a02b248c02850138b9a404603289ae96ff2dfc64e40c38ca2030a807c59f0a4140361da83ad1601402e1f98ec6a013038430750078cd62daa802c64b09be400e3c488b30c49400641388e69fff3fec7748c9d1f7b1ae440088d49dd31aec1ff88d88ccb172c3328ee91d9a1cc435d8fbc9ffb36547668c9c9ff70ff47fcc80311ad3fde17782f904e53fd640b8e2c9fe7231c4744ff1859a235a7f7c27304e20b141954fed8ffe235a091c12304e53fae1dc81d908ed) (ReplayFast.packedGroup 6 0x287488a8a4d196e0e846dc86a11176098c1a489e3002e005401380130d7a1aac35f89bd223e274433b90f718ea038437b83f10816234c1b686950d323274498853f02d2259411081fd040607fc1bf88b90fc6107485389d507ce1644881511f949a00cc0188013079207bc336813d023a395c0b48698a23b417c5b04cb79b7227f445d8017002a004c65b89d1223a285419f83a1069201bc0188015006a1f248898807051e1fdc11688d706fe0fc420e83e7060e0ae288ec349074243dc6fe88bb13c6276c013911b0d7a31d45c288d321c2434e41290d2a237102c7fc50f7887603cc1c050e18f6222ec4f189db004e23947168877036610e42e085c7170d36e600b80150026446c012911921c232dc4e887cb006e00c400b8015002600d429e85390b76135487b8a2909ee272c40f87a51b7221da87bc5f121ee19543144cb7879232da87bc0ed01ee43dc4f450e187420d2400b801500261904338866b13a2280463a86bd0d7e102c870511b87420d240188017002a004c01a833f0f9a42f414783c9045a27441c180f71452445c88cc6b51411445e01b80310bca19ac29e5115949228744f8911511760d244f189db006e005c00a8027002600d4012911713fa1ec446c88d5081a102c3fb88010ef2327449887bf1396207c32e8dbd1e423bac81a8918a22f00dc01a87cb18fa1de288ac8bb11aa1fdc889c037006a1f243bc510f8da623144748685083a05241f450a793c6276c0138eeb127207f40ff84391bb2380c17e4a4d93ea292452689f0a0c31af446a4a4d943a29341fd88c708660d444f189db1a3a38b472f8bf51f1241061fc82f4996f00cc0189060949b0e8450c4a49a0822924225845308aa02843828cb69493004c00a801720821b3452689f111ee24144818a09004a2924388870b0e1e280472b80a1214e4442885c4a90a89429e0198031002e0054009910b0926123409e90a6a2171ad41f382b3192a2842524ca090026005400b806d137a39f452488bf2222328c1f4510385660282820ca4d208143ee07f8626a1d30f9c3f783f10fee2372820c8ff11ea112c4828cb793ea3d2c5044a4d93e2005c00a801321f643a44ee8455013a205c4f189db004e01c41a48a4d145241bc38a8a0911f2240c01285eb196e410442889cb1b7a440c4de8a49117e22e470488d911aa1d8420588011262246432c8f20a207005c00a80130d6a34744df8f9382d23e4c34f5041802e01c45088561220532de01b8031002e005400987a30f4a1ec45068cb713a529364f890fb21d229327ffc01700e21f9c2b0469b82d21a6c7c9c7eb07dd293630a8017002a004c4ee8455033e11a488589e91ffe23e436687070e2229340098017002a26f450489e3004e292445f8d9511b223541678f929fff078c30a83a10692115446f80330062005c00a8013120a240c4768a09149a009488786270c4a03b407e813d03920f240a489c31ffe26fc0b489bd149222fc3424fff93c6276c01388c107f6358445c8fff04364102887c1e307420d240cf8469002e005400986cf0dae26f488780ed039205a4888cf4b13e9443e4f189db004e417c8878380a217005c00a801313ba0e841a48455033e237c23489e313b6009c32a80f720be0e0488588f9120a240c504802519ca1b5c887c9331272262c220910d91823ffa885c6cd1c9944260709072a1d343a487d50ff802e005400987110e2a43fa874c45500da005c00a8071002617cc2f890e9137a28a48378a090d963d2c34c8169137d43ee4f8806d002e0054038801321f6027c229885910ba158488485f30be243a44de8a290d2a41bc36550e9802e005400985f30be243a287dc9f1014221342db85b110b6215c87d9109802e005400989cb1422441e1a491058ebe22f445c50fb9422005c00a8013004a43ec4829103a1fa325287dc06d002643ec0b69101889623e287fc9bd0bf2280287ec017002a004c3508695149143ee00b801500261a7c2f989bca1f31b3447f4f1588423c5285dc0ed021e42ea60bc825182d43de019803103de19c409f50f58d9e33d2879c47702fe11c2878c56f0ae233722dec9e91412278c4ed80330062009c0e581dd027e25544ab867112722e142de89fca1df43b4239818102fa335a876c1870306335a875c66f0c7143a6514870b1379439e18e8e0310f143963758beaa1c704ac80e812ea1c3278c01385f101ee33941c0905f20ee18a286fc333062543763f789d4a1b7217405050d987f6235a86bc24d089a0e5286ac41f13e9434e7018b60a1a30b345c350cf8872380c47350cd85661fba092c1cb01da00cc0188641024a04fc4f450cb88520dfa69bc8c71a6d4326311863f1451431e41f8f48a18b22ec63c50c383de128285ec031006a42f2860c8f711f2213c4268707014142fe07681cb027942f619f8294a1773e6c50050b98d3226f285bc06f006200d4148829506020d1285ac81f10f142ce35e8b76a163137c68550af8be2192467250ad8be232227ddc5391f7614f2855c5b10d3d42a617d8b86a14f2744852c6430be23392851c1bd0d311cee0df846483f307e40f8873b037223e2850c1bb03e9427e407880d00f1427611b8761070603f448c509b89be42663d7878ca12f138c2728b62a12b201c45050938be21924804509189721422847c0f7155d42361f482d507dd)) (q (ReplayFast.packedGroup 6 0xc409e83cb04c60d24895866f13fa067c30a8381024a0dfa275ca1913f227c41cd8349219227a47219125021a005c00a801321421904504912b0cde27f40cf8615006600c489d841d038e117c0dc838106fe287409e91370796231413189bd0d321a847908125824a1004275513b943201bc036841b07d1428650c90c913d2390c892810d00da00cc018813f214218e2656ca1913f227c41cd8017002a004c2398cad21ab0fc486a5125943227e48928a1d1c8645045045137943227e44f884291c86282430a90c9073638044738bf5227644da8a0c6b5218944fe3e18798a27728644fc89f107360d2470184291c86282486489e313b6009c74f8b6101b63bd4200836aa273100477a51378c2a0d244f189db0c823c8470088e717ea3a7a892ca1913f2390c5048013002e0054892870b137a44b635188bf18f1261615983ee925324c428ec965044113ae4f189db004e040c4a3894b1dea2e1449489850b8a3b3426384c5009e245428e823d0b3e13aa4b1c59f0f1104967218a09143227e44f8839b08e607442388615219227a41a48033006203b4092813d0796098c7908103128e0da41bf8963058a07f411051259432390c03681f50c2a282486489e913e20d244fc839b13c601bc013841b080a449489686410cde27f435a8f2118f223741b4912b070211cc45782cd03a2182c08184c7170a251a896ca1913f243244f489f106920e6c0198031227204fa721c06f00da286420d9137143a004c00b80151c8628a438090c913d244ec892912ca1b7216c86d5125943227e44f8806f002e0054009841d083e26fc1f3912511fd44f63368638a27719b4019803103ca043409f512d93e20d2450c89f90736004c00a8017219227a47218a29225a44e60768380a25b10143368033006244b289bca1913f2004c00a8017080a43244f48e43145219b44f88349073600cc0188429070203b4896c13f039611ca890c3070fdd2e5e1598b96a1a31a843ab4f47880a11c2721c9f10c2a1c8c86489e9069228644fc839b002e005400989dd1c8619c44fe90d1143a44848959135225a10946ec847703ba255c4ac89271e8d44d61a4839b084e44ce07f8380a25b28644fc89f107360d2400b8015002627743238615219227a4721867121a22874890912b13fa17c44f189db225a24945b084db0c4a18a42cb80fd0a36148426384c3009e44bc898c40506d144be4f189db004e3d9e10f8f66a25b28644fc89f107360d2400b8015002627743238615219227a4721867121a22874890912b13fa17c44f189db004e3d1c49189271272136c31286290b2e03f428d84c7098624c448a8401043a0da2895c4031e1d3d1e2028f46a24327f400b87a30f561ec45068a15108e1e5c2808705120223d27a3c64706d60da406d89e313b6009c8908915043608740278f46a243278c01384c309ae337428d851f0ae2448402750e193b6009c1be81fd21c144a637584db0c4943460098015002e27c44ee8a1913f20e6c323842921de0d241c080ff143227e44f8842906920e6c4f189db004e101445d8e2d1c9e43141b48bf51c061af48684f47970a43c47a35127839604fa656c39b083e32b2892c30b0142215c15c5123903633f288fc9f10c2a0d2450c89f90736005c00a801301da04740de83810386107c86ac3e9137d390e00989f10c2a43244f48349143227e41cd806f00da00cc018841b080a390c09f80ed023a06f41c081c307d24352721d0c913d228644fc89f1073601bc0368017002a004c0e581e508e6107420f8429137e28741f483e702de1bec47f88f906161d3415c8e430141438682c8914a1a723a45fa9030a19328644fc89f107360d2465bc40518e9292620090769433292450c4a4d8c92320a524ca4d149228740378037002e00540098035196e270c45d90c90f461ecc3db87ad0ef228544e98a0d0fee201c869884b10920ae405084491ba6235a869c035006e1de44038a4d149201b400b801500e2004c3cb87991bf213d412d83010ac2026c22383071b4a1c7c1f786cb0d2a05ba864c9f11492287400b8015002632dc4e188bb07420d244f189db006e009c01a90a721c21de486989cb046e0e0c1bf8cc50872275486488171066207c3f78b61142a0a5c3e389fd0cba447c3b18761122a036c790836d0d7a1afc890c21f1709447e4ed802711723cec10d820ca19303b400b8015002623943c786cd09aa4322869c03513e2292450e8a4d002e00540098cb7006e43843bc8349074222ec85389e313b6009c3dd87bd004a27f488d865d223e239c472841d0872448435a86bd0d7e41dc8698b8511a62d841b585990c12146a890c8bb2236278c4ed8017002a009c00988d5192a236440089d507e210341f483e7170a0acc5b085910dce02840b489bca23f292450e88bb149a005c00a80710026205c40d89d50fda1fbc159825b0f4216b42af80a10a021124386816907d21a641f891198d422362870c349074222ec85389e313b6005c00a802700261fdc46a88d70d421ad435e86ab0d7e102c64e89bd21a628544038a1121c2380c88ac82f1271438650889e313b6005c0388cfd11ca10e436689390d2a16442b050d393c6009c5c289ad1176429c869887721c2440e2cc85cca1a7278c4ed90d2a14f10ec1c081b111d136e605c8154996f445488c89f11492) (ReplayFast.packedGroup 6 0x5c00a801313ba11fc50091470be2049476083f72182282435a8ee513d20f141c8838f2176097436686d91ca228721fbc017002a004c76089c3222e21ac09289e3004e10742288445143a0fdc4fa50c1920e005c0098015228e272c4ee8ec113861eb423f8a010c8e445c2f881252182287445d911f13fa137c31480ed07220e5c1e2822d04ba0c044e8878d224a22d47e3511f802e005423f914700de00dc01880350bca1f1c29b87790a121fdc403809f228911fe23f9117802e005400989dd07620ed45128ec113d911fe88f8017002a004c092803122a2289488b8a09203611fc8aac9d1137a45360708400a22f005c00a801322a2289476089c3223e45340928037006a3d2c70486b5137e235479087f70ef21f1c4fe911713d2454e1e2912f821e304a88bc6b501c23b9430988b70bea131c897836c88ff005c00a801322a2289476089c3223e45340928037006201c401a890720361bdc4e880e108fe1de488b87f7100e27f446a8c5f0d42072c34a87590bba158223fc0150026005c01881252036274407089071d82270c88f91470ed61f1c4fe804d025603b431f85030b6a027c2ee825d114e0e5c23f8392a2a3453488f8017002600540928037006a10148a4877922261f1c4e189fd16da31e42bc86bf0d6a1aac50489bd229e27440708fc71ef60dc445b912f0986183a8a7c10f0cda2ffa8a6c013002a005c09288bf117a230445d89bd13aa26fc50e870b1082452e22d88fea2931fdc4038b6d117a284288fc017002a004c88f89dca28f00dc01a87bb0ef21fdc4038a11117a451c5b689f8a28f00d401b87bb0ef2201c50888bd0fee04948a3844521b227d28a3c015006a00dc3dd8779100e284445e87f700de451c4259144a28f005450888bd006a00dc3bc87f7024a01bc3cc8259228b0ae48a1c8d72277004c00a801707e20fec1f389bea26f0e5c1e2811aa2630c3412e5127878a07bc24c512587e2049400b80150026407c24f89d103960134097812d06ce03b4138822d072d447e32e865913a628243e39116a1c322f446c50c9824a42fe1c78397021e0f3a721c9031c8542f60f387549d8304941e187c92179390e22888f69c6725ac1204cb585ee32d26c4c20703fa0da265ac2eb08e1321e1aa85f71171292639985970b9d28662618b768d37215c42c869b014128360e58c8693e31aac4b9c8bf11b110062f986ab0c1904964f88125140228644fc8401143a390c50488bb186d13ae1a4839b1c65138619284138b9621f2200c013002e00542098a1913f2390c50489dd13e20494500864d0736100427584e10692278c4ed80270be244ac4b983831e2e18a489b8f7d223e449406d8cdd21c2131c524836892e7049450085f10026005c00a8413137e28644fc8e43141227744f8864d07361004275841d09c244d486489e90692278c4ed806d006600c401380ed01fa0df409f8a0d039607d40da8d890e5a0fa45b083f1196a3bd2275c9f11c8643244f48349143227e41cd806d006600c41c080ed09d604fa270c9f1219227a41a48a1913f20e6c0198031084a376482f847701da449a200c9f1024a28047218a09002e005400989dd143227e41cd90c913d20d242708263079625cc200842504660dfa200ca1913f227c41cd8349024a28047218a090c9a100489591350026005c00a8413137e278c4ed802716c23c8c77a8b85001608bc878837f0706283439549738be2193401980310dae362485f8f9a8803100476044e193e228644fc839b069213842128dd91e8d13864f68a1913f227c41cd8349024a28047218a09002e005400989dd225644d44b9838106fe03f489c84e103fa44c265cc45d07cd13862f8864d13c6276c0138f230dae189484b84e11972090a89cc40106d22856162847092e7049472186730a1628644fc89f107360d245008a09002e005400989dd0c9a17c489a8413137e278c4ed8027083a44dc07e837d141a189426a91391396425c2728b6112e644ec47b8037006200d440b8dbd0f461e9429b8a15110a1de289dca09002e005400989dd0c9a27e42f887631172243c20286b5117a21ac1b488dd19ba08742bb8804a273282401b80310f8a14dc2dd86b50e55283620e864d13c6276c0378017002a004c36686cf0c463df44de912519ba44e450688ff21b62174428816905720fba89cc9db004e44e43b184ad122944e66df8790a26f28644fc89f107360d240928a011c862824326912b0be244d44f189db004e0e0c78b86290d9e3df436b894f127a05644ce9111224a33742538ba109d144964f180270e4e3bd42008cb5996a0da288fc64d13c6009c1b5913919ad444606d80c8995b0fc41f444eb839607d40dc81b51959100e20181d708e5104e2758a1900de01b41e8841313f20fcc4f8841f024a280486489e9073600cc01884730396447c09f44eb943227e44f8839b07e635840928a01083e3a340fe822d226a0d248958e431412190c2f889e313b600c400b8015004e004c01a89dd0ce611c418a82c51bb2099479189ed0dae0a3c31287c509ca272a092ce43141244444f88017002a004c50c89f91c862824892809b00de01b427581bf038206d40b489bd0d4604942148a1d11f223fc20d806f002a0f9c15c90a19082243a092d0c913d2428450c8e43224a043432089f113f20e6c5048f210066)))) (q (q (q (ReplayFast.packedGroup 6 0x205c40f8a41139543fe376842d11d543f636c872aa1d3101446e50dd907e1e6a86dc6290b3e189a86ac2351e4e1e2a868c0f50c4e069c0944a0d8c4e28340944dbb81c20edc63a83711162085c6dd50c9878611146ce50c18026011c02283490696288c6af89bea17311445ef50b788a241ba7ffc855219939f642888f6986306f408d4a1d8dc6336a508c8850eb128263e18c109403140c31f49f99862110a4fac0f50dca3c5a4f4c12d04d211da4f1c117072d226e44d825c93b7079c250489b861e44823c9c49d0932226c48441258bf204922dec34d16f90c662dd853683a703b461c41258dc6189a050c5dd114101c60ec812880df22bc466860a80db248c02740378d6a32dc01ac8b71dc900ce2168b868063231437188e8804f17e43678626802f1ad466e40158be218a2009c017002a004c4ee81250062009c33086590c8e27a45048a29203600cc4fc402783a6005c00a801300da01c450e88bb0142027401389bd02de1aac68e90d511b1009e0388a1d1176028404f806f0ab6009c46a86a10d6a1a5437c8a08804f00540098017063200940388a1d1176028404f806f13ea10342ad911b0b7a08b44f189db006e009c01a87f71002234c3bc87ed12623c843d188170f26272c3c589fd8ec21d8c48c49f58ab6236446b86a10fee27b634a89e58b6e1fb2037c1d3002e00540098319004a01bc50882b90ff2450a050c017002a004c4ee8319004a01c450e88bb223600cc51285bd045a04944f189db004e279435f86bd170a27b405082e704b2272c3d2881f17a21e3c83588e493db004c00b80150d5626f435a8a090d4228740e98319024a1bf434c8169037a27d41c883c31fe5279600a8017002600cc51285bd03a6049468e88d9137e0fc489d83e9060e02846c0816922a901c600a801700260c640128033144a16f40e9812500e2325468e89d5137e27944f680a11b0227440708c830c1a100451490ff137a41bc4fe49ed8026005c00a8319004a01c468e89bf192a27540e9812500da215c34d88ff137a39f445f8ca3181d279642c830721d100ce2de81d3002e00540098319004a01bc0368469083600cc50e8071192a2f8c63c89d5137e22fc1f483e7137a05a418380a10d37215c38788fe80e316f40e98013002a005c092803700e200d435086b50d5628244de86fb11fe1a6c34c8695061e16c40de85611ffe0e44428877905060972019c06f00da11a420d85bd03a6005c00a8013063200944f189db006e009c01a88bb1c9e431488d87f710021afc3558779193a26f4019842d084610ac4df893907d20f9c2c88169060e02822dec1d3002e005400989dd063204941cb838f01da16f450e89e51402191c78b86cd0db227b4504811b078a04e409989f91216434486249e58026005400b85bd143a22ec0e98125071e0e641cb80ed13ba0c6401289e3004e043c4e880e10cc2446c09489e50d7e1ad435e8931170a25944ab8b4f03be11a42028cb7219240f61b8834d04c608825a7c1a5034e23a24f2c017002a004c4ee8319004a074c092838f0732198407085bd143a22ec4f189db004e431430688d911aa289445b840d100231a41b68eef138516f60e98125071e0e641cb8017002a004c4ee85bd022e043c4e880e10cc210044de870b11f227f448289f9080a32dc45891190d37074c47f89e500de01b400b80710d321a545a785b10d3615824fec1d311fe005c00a801306320094036807114121b2c7a586b5137e325434d89d48b7b005c00a801313ba0c6401281d3024a0e3c2de89cb072e03b401b8031140217c432386291e2e135426f86cd13a623fc40b89ed02360f1409c83c713f214d44e185bb211127b600b8015002627743238125021606f44e880e11906100435090b88b7b074c092838f072e03b400b80150026277418c802500e216f450085f10c8e18a426a879d0f423c5c3df885121b6216c3668a110ac2042c47c8c9521fa24141e745bd83a604941cb811721b61e8431988fe87ef1e5431f438989fe1c4c3d0838d0c7d074e20e8017002a004c4ee8319004a074c1fb89f9076210141c48ec713850e26037847f024a00c401a90b707120a3a23fc30306890fde01a803703a61de43fb812508a211144fa8e5b21b1074e20e8017002a004c18c8025024a278c4ed8027006628942288445143a40f44fa4033802e005400989dd063200941d8840508e211cc1928323039627b43df87cb139627f423f8a290066274465b8f7b03a60d3445b80150026005c07089dd0cba278c4ed802719e20fdc3074033824a00cc018810f0b7911fe00b80150026277432e8319004a10141d88471064a27b423981cb0646049401980310be243bc26f862901da11fc4f485bd878e04f223fc5f1002e005400989dd0cba0ec44f189db004e038465b8c8301e2183c1a683f78d7a286218cc017002a004c4ee812513c600dc0138035228e272c88b847f140217c432383f713f210148a4877922261e8c3e389c313fa137c6448629036203b486090dd072e0e4c20e83cf08e211cc877811f063e0c642de81dd0a36255c2638b84a1bb005c0098015139608b412e830f0f1a0c1c3af90dca18311fc5008017002a004c4ee8647228e272c2f88035006e0fdc4fc91490ef21f1c4fe8c890d9a04948a08f4b143a26fc85dc45b1d8323fc44488f887ef) (ReplayFast.packedGroup 6 0x1dac6528a95120a29c42028dba994b22ec47490d9083a32928e5c8c1210f0fd446b503f876e2982379ca79015e2ea405986cd0eaa19ac53a87b10cc21c8c51080a313c2473418b8a95120a29c41de903f0de626ec490831d210e21fc43c85c705f601942038470a07f06c40d3903e862f29e40578ba901661b343aa866b14ea1ec48e687231ab61afc35586bd23960c5a8e6c5970b4621da8e5c6610362069c07083b702510c5e51080a313c21bbc4d989bb170a248418b882710f147262ae8694a38f209c5b051c580a604ba8e1c7bf16b147061928478a37f25540ee51bd816602bc3aa86f711d629e28ddc1fb137146e615a89b897870edc63a80e1178546de0e7872ca36b21c423a51b3859211c28d8c39705060e428d7c16b07d946b63238ba89c3310341b88d8b1c3146ae5388be314d9404680885cea353024404780930d6a1aac54086fb14f9469e3288c88a3431b3436791a0a34b1aac46a51a38d6a32528d0c69514f9467e0b5869c993702c40578c9aa04729e43809022a337205c42888790ff22a226f4c61506e63e3c6f484690795464e3268615015e02b4048808f012617c435a860d01a604fc076811d0c4e009c06786cd0d3229f26f4c61506e63e3c1cc83c914e210141a480b1015e02b488b836b042e034c1478de9027d3e3e05780ad011e46626a2c6470029349e26a8efc91d7191c4754d1f816202b412883c7052523ae7c78a7511d63f648c98d27233d23ae68f80ed015e02b46a288ea9a4f347c07680ad015e034c09f8a61232633ae3508c8291d746846428d1f01da349c54287bf14ca33ac3dd8a8d1442278466d88eb1f4a24643b485fd018222ec45c48eb9f1e29d46938a85190a1eec54691971a3e03b43df8a6519d6466c53488eb23463e961a68fa491d703b451080af015a028c07880fb14c224f40a28827078a23ac2158a70a347347c0768d27150a32143df8a6519d628844f08915128e468a675c0af015a33aa8d1cf8f14ea349c5428c850f762a348cb919b0f7e29943d18d1f1442028c8d180f5009a24f4413831b11d60bdc13951a394d203b405780ad14c204040a281af03460f1463b8a70a337349c5428c850f762a343df8a651a3e03b47c78a75144202bc05680a313c203dc07f80fd14c204fc069919b23463f648cb919d16c5468e68f80ed015a02bc07b8a61027e034c8d0d193233f1a8466b519b8752466a8cec439104e23aa8cdc3531f49465e8948825115e2392642cd27150a22ec642919311ca205c8c985f11b8a1892642cd1f01da1a8405780ad19ae034c09f8c84a32b02bc05685f10c1e351606980e11a89347e8cb85f1232a3e3c53a8d27150a288405880ad0146278468f86eb232618a4350860b0982131c45d88d511b238b43fb83f1059e43b420e907708721de4758842b14d229b453883e718e228c28cbd1951a4e465a8ccc147028a032c08e5197902e17c45428dc50c5146566938a850f762a343df8a650f463e3c53a8a21014627842f886270c52436c37691930d42182c263850d1176236446a82cf21da2e147598b6099d70e641df8ceaa32702cc05786cd0db21d545404f8f9a4e2a1405980ad0f7a14ec29e84d5098217c405980af0c4a1b3436c8a810eaa1a843054d278c2a288405980ad014627848ca91930c8e349c53a85f11f36189426a84e309ca348c29d84c10f961f1c3078a65151a3dcc40f88e511d622b40d78f8e9a4f288405980b10146278426f8c890c56400c45788b30bfa17ec40b881f105220cc474878d151a2a240d788071da2349c45251938c2a464c8cac77b016602b404987a30f56424453a51938db22a0405786cd01661d542f8864711761a8437586ed1442028c4f0860b0982348c3068d5b11b2060c2bb82cf170a2d8441a91918f1e0bdc71650918a76424429e518f811a25bc120518d901a133c8c5c7ed0b6a12fa8c4c33f1145461e47086f0997b22b465e515b917a22bc35a860b01c6456c46e518595922bc475e8aeaa2630e4c8988390a3070ad43f951819242273a5cac7e705c22e545c9517f88ba216447f517d85da40028bdc8d511b220041ff8c9ca2f3130c304837106d60b34100834f16ed45de3298c88a2eb1c340b386989dc716340cd80788bff17fc7714e998d161a0c0d5817b1d3145ce2f988b8a2e31f0c8b7c24f0f3145b61fd840b087a251464e516b9d9a1cac39685bf02fe2e1a8b4c45511f1459e534801b00320074511472791b21c9c239516591ce2fd45a782ef16c1458e2f289070eb945863cc879709e2095c024515f990e0d4c48c515d876231e420290e9116222f46c5806f2256456e166857722b301944e3880493a3298400d801d003227428abc34907360dfa8aac1d70d6e1cb27f2cb191fca2b8a8a8c323170d3f462538fd0a0f321443cb4013802641e2813c013204d3d8e0098f62a13f004c84f4f2d80263cb2786c0131e193cbe0098f2e9ceb004c73a4e8380263a0a04bc013012d39ce0098e72812b004c04a40458026011204cc0130131011e00980469cd7004c735404980260122520c0131481306e0098c1a9727004c5c94e1b8026386a03cc01300f145260cd818f07d5451e46286e311c945163e2879ca28715f42af513b831a05b2892c8170f41448616982b6a227004c889511f8322127a88bc3a11a09418e2cb9062a227)) (q (ReplayFast.packedGroup 6 0x2dc069813d12de2f043c68ed1174229941e38a6892df288405189e1115a1d8c46c8ff916fa43b464e4317839a047c51080a313c21cd481186410ce217c45488a7519d625bc54687b1192a34ec54484c30c1a31dc54284df191218a436681b1016e0c5c5348c97102e1e3c6de823717422df42e089231f45325e36688f498ef0244047809310a223d436686fb14fa22fc4f4c68311aa14fc3fb87ec92df25bc64b896f13d231da675c0b3015e1a848d4875898ef02c4059876b114d27a60e687350ce229d481184df12de1e8c40b8d110f1125be81181cd0e6a2a443388a75016602c44548817108e344454284df0de71eac3c4446f88a223e218bc8f908a21bca0e6c1cd062e298432480b3015e11bc67587588de7116c8d5446f88de2a5453083170c9246a4641446f839a1cd418b8615016602c405788bb08de2a3437987590d9a239440b88a90f8e19da379c3170d421bca237ca61062e19242f891dd11762fb40e68a21016602bc05189e11906446c35086bf0d7a2e143ac8b610d9a209c47241cd952229840e683bd075629c468c8a68839b404c81f86bd0d561afc35083170be2298432486150e46288405980af014627842378a6901ee339431490db0d9a1d5433b850b18ee234c8e8840700ca327449889bb210a22d48af84e3039a021c21286f1070a0be471641cd814628844f08c9d210a0d4c49a896f170a41dc5b08385039a27a412151d181ee436c3918a21014629c44838905151a2a548ee91d1058e479449e89211266249c4d7895b0b9a077c43f812d0f66014a8f2c82723ab10e471651d19442028c4f08065170a26bc5b085cd104e45f443d4c7781ee436c3148ce50e46028c4f088d718ee29c44838349151a417c5c7880320ed31de05189e118ee0b240328b851376474437881cd084e11ca8e8ca21014610a48b2847298ef28840518471084a10a42138b59924221d64dd86f088df0c5c53086492026023c0488093207e1aac53e86bd0d7e1a842f88615016602bc05189e11a3229c48e88c770112022c5f68f55152a240437d8a8d0eaa3fe433b8065126a2e144988997131a2494237840508e20dcc1a5844288df142c45a8649064a2994029846f11ae21d48f391d509aa1f2c5ac446f88de47928f3c7f910ea2a243c487cb150a214460851e58c92478e070812e98ef0c5c53086491a3229c4809808f0122024c81f86ab14fa1af435f86a10be2185405980af014627848f189010df62a343aa86770a163fe45c2892523ca03d40e68627025a06cc63b80529ff3101c7fc51e5811e02440498a7d0df6237c3918a21014626b44d98b610b9a1bc418e862509aa4794844887d14ca1e8c3d28b5996b22a128f2c81705f623fc686c47108b634328f1c31714c2192468c8a712026023c0488093207e1aac53e86a10be2185451080a3152a242c47591dd0e7219dc8f1918723762d847168a8505de205c3e0847122c20fd45ce8a6ca3c7298468c8a71202640fc35e86bf014627845c2840711ae478616691df81c20dc28eac8b50be228844f087890f16138c10391038992246405d860e9a33404c81f86bd0d7e0c5c2f88a610c9218543918a21014627844838905151a2a544758bed0cee142c68c91d5104e47745b08939170a26ac401910311ae0b1c43f51dd81ea1bb431351d58e46239437691d51006235c1638878a3ab288405189e123a701945c289af16c2440c8be887c9a3302c405687a30f4a1ecc68c51d1996e29827aac5a31ea9461e51080a3085610b45b05013811e0244049903f0d5629f435e86bf0d420c5c2f88a610c92185439180b3015e028c4f088ad116222ec46088bd119a2a545368a8912021bec4828a8d0eaa29c45488677077a142c8e888ff102e214454287a5178221e443b83232025250e4a19186a3a3107422d8b8f14d146ee51080a31ea62d848dcc42b215320d4716503f862e1bce5268a60862f2a44530903f23aa0c5c45888bb23b90c5e5308661175229e451080b3015e028c048808f13c2024c18b866b0eaa1b3438086f7152a29f435585f30c1a037c30589f111aa413434188e511d215a4854431794c240fc8ea86f314ea477c4838a8d14ea29e48e991d923c22a5418b88d711b2200435f91d0862f446c070808f0122024c53e86611752288405189e1081a0fec53686990d2a05ac8dc831711a61fe4400860d15123274775855d237546e64728cdb102e2a243f7855d2371477e530903f23bd47868ea890523bf29c43308a21014627842028bc318f22db426386bf22f1477654a8905196e29c28edc40506d547662f991d78d5633c28e9c6611442028c048808f13c2024c36687010dee2a548e98a7ca3ab19845d48a79144202cc05780a30122023c4f080930e6a1d64811866b0d9a1bdc54a8a7514fa22ec8e9c6ab0be6183406f860b13e22354826868311ca23a426390a9859e06ac2ce90a8a3a3198451080a313c245e45e146f394c21bcc1f8903f239e22c463a51cf8fee235a379c7f7175229e405980af0122023c04986f30eb2408c8e746f38fee1bcc5468807120e2a2453888bd16d91bce3fb8ba914f202cc0578091011e024c3798a750cd61d5438091cf8dee2a5453e8ca591764692379ca610fee01a4035886b102a1bcc3308ba914f2024404780930a1603842008a7d0dee1a542ae87e909a6) (ReplayFast.packedGroup 6 0x24403489b902d60ada647c4bd0a053186413887c969b06042394875880a0d241b547358bf21b8c6444475803e05b218bc0b3016231820e6c317039a02cc0578091011e024c2f885f314f22ea453e866d0dee1d5218bc4751a3e0c5c54a81cd0e6a2a443368a79117621d4538867114ea2fb45a68a210146278464786a10d7e36b454687b122f24544534911b193a24dc8c38a6d088a24e4413917d1c5a21f417b91a90c52137c28a8a851b3a29941da8272a353047c05780ad00ce03b4080813d016a03a223acd1f039a1cd45488317152a19b453c88bb08ea4676474919b835e189a8c3c9e101462e145108eb1204223a43768b60a2a322ec5f68a21014627848a851799176288405189e1078a29a48a8cd931dbf479488d8b869b5b21d45388d1f039a1cd43388a75062e2a543368a79117602cc05880af120e38fc36688e919121074542849f1aa636b2647c317152a073439a866d14f221d45388c8f0dd61bb476f8a8d120e22ec05980b1015e356c46c87f707e2229c24f9023902e38da76fc317152a07343368a791a3e2d3443a8a711176288405880a313c2356c46c82cf07e243b464e893923ca40845348a6d088a449a647cd1f039a1cd43368a79062e2a545a688bb1442028c4f08c8f151a43946ad88d911ca23a431382cf21da209c0d78b86991f0c5c54a887514e2241c45d80b1015e236464788e88e6b347c5a6887514e20c5c54a81cd016602bc0568091011e024c39a890715222a344758a791752406c3aa91bd14d21b3453e86ab0c1a034c76f81469a3f2d3443a8a71062e2a540e680b3015e02b4048808f0126190439a890715222a3447591ad0cba29e43aa91bd14ea406c3668a7d14d21aac2f98d1f1dbf22ec51080a313c20e641a490a711b2446c34188e5233a103476f4d1f816602bc0568147028a034c3198d010c212d3618b8a9511761af446a86bd10ea29c40e688010aee2a3448387350c8219b466e8a7890eb0c5c54a88bb039a2d34320866d0ce229e453a85f11a3233ac43a4d198812343635f88d890eb07345a6866d14f219042f88317152a2a4445d8bed10ea047c3918a21014627846868d19123e2e1449c895b230e46ec0ee8e2d150a209c1778a8d08ee0eec1d28a6514d21f0c68f4d19880e22ec51080a317da235c49c87ff100610ac5448a8d1c5a306441a8a849a1b073418b8a95152221d445d811f0e46028c4f08955193a07741d88cff880e235c164847899d71af4263860a969b0c5c54a8a9108d222ec0e680b3015e02b4034806711d629e45d487550d9a30d44748a69021e04fc20d8dcd19fd21d618b8a95085a22ec548847511d113ae05780ad00ce051c0a280cb01d111d618b8a95039a024404780930dda1ba453c8ba914fa19b48de4317839a047c05980af062e24044828a8d14e22a4468c8ceb0be213ac35086bf0d561af48d487550ce229d43d88875150a2d347cd862921b6135468681b3034e11d41928a65204640fe3df879ca04708b41288a6920270e941c24475a33611d423b903f11fd343646f87231f1e1bc48cd89b111fe10748094b4d90ea2a1418b8d19039a33ac5488901151a13ac8d486ab0d7a1afc2f8890514e2237c08f8723014627845a688171eaa23fc20e8d0d1f1e404c4d886f10c4a13543cb9023123e256c0ee847508ee40fe1fa83a514da116c5345023880e11c41dd87bf14c9404e39180a313c2255464e81dd080e11d27c7ca2101462784691c31d22a1343620e80ff034629a422d8a6d11820fd48da88d6969b21d454283171a3207346758a9112022a3405784eb0d4202cc8d487550ce229d43d886ab0d7a1afc2f8890514e2237c08f8723014627844b78c9d1262247c4d8892712b62d3431284db1a1a03fc0d781a314d2348c1928f8e9a4721e446984749a1b1c8c51080a303ba24e418e919b10f223fc469841d08e92d363d881b10c461bc42e085212112013a4b7c803064621e243ac3171a3207346758a9112022a3405784eb0d4202cc8d487550ce229d43d886ab0be2241453888df0e4628844f084df191218a40d88b4d0f1225bc3b187610c1e146c05b8597002221d24b7c4df0f621e2445685f10c5203b435e86bf1442028c4f084c312de29a407e8dbd16fa3fe464e4b4d9442028c7aa882316b125be3d8808f0122024c3558a7d23521af435f86a11442028c4f0896f14ca0c941dd8b4d11fe205c43c88d322f12d3620e8d0c92df02bc05683c7027a25bc22d839092df01a40358b4d0d3113ae18b81cd19d617c468c8a91120a29c44808a8d1a461304275896f192e2a124b7c96f14d237a47c7ca650f7e347a6f4c96f14d217c405780ad0f660c9430680d3027e051c8cd80ed071630f4314496f8be2185405780ad0122023c1b98de91f1e18340698c95027e2a24076811d10a218a400f84d50f420a0c12d44eb839a33ac69183170be22a444828a7112022a3439c8c9515122f8c4b78a6d150a214447f841d08b629a41d284eb14ca0c947a344eb8f7e13ac3cc4ceb94f219b46754d2399ba346654886410c8e33aa4b7ca91039a13044b78c9719d702cc0578a7917521c043aa4c97815e02b43238d2319ae18a40698c7781da04fa4b7c3171522240454687a5120a29c40e68a21015e02b405189e10c8219b43388a7914ea137c26384c30c4a18a430680ed0362))) (q (q (ReplayFast.packedGroup 6 0xc5c53884810982329c35a806f18f134463fc8ca69903236439682cf169e45aa60cc6d30d4e1caa18bca91039a2a0451080b3016202bc05189e1194e1fdc60c8d4f151a240c18b8c81114e22ac6a988171a2221043e48a85151229943ff88bd0ffa3f8c3c491ff1c12136426f8237193a2df453c8a6908a23b1424f91bd14c1353e65387f70902142c03587f91512353c40b8b5f09a5353e0e68a811956329c3fc8a890f62200c40081cd1502172c33184690902130443e8d4f00de38226a7c7b1039a2a042e586630902130428d859f09aa148c51080a30122023c4f08093126a32745c2896712fe24946a7893920d60c9c36a86db03620ed45f8826914fa29e41c28a6114d2043c5e64d4f89aa1ec418d82eb14ca013c1db8d4f150a1efc83c4d4f9442278426c878b116a1d8c1108b7d190b03541b64c19839a2a045488ca70cc6288405189e1152a22ec7048c19151a172c40088030f622fac8e38c9d0dbe24e4630d17d18c1306654a8c19194e1fdc24080b301621db44524c199176073454084810a160244047809300d6205c66688e51a8e2ea43668a7d0d2a2fce25d84d28e4f1ffc3fe8b86890307345408a21016602c405189e109022a4465386630fee1de410b87270f621edc3d58a8d14ca2a1445588a51832205c4238a89152a24343ff88bd0ffa11a48fe8a6906920e847008e0919fa33ec21c8f6c8e4f120465387f70ef2085c0e68a810d6a2a443938a790a1602cc0588d1d14da33d45388bf3151a22ac4528903102e2a5471688bb083a236447283f10d9a353a5f9ca91039a2a0435a8481194e1fdc3bc821719ea29c468e8a6d0e4e2ea453c850b10d61fe46838a890d9a2fcc642844b11f236ec6a7c3e71a9e28c26ddcca70fee1de410b83f1091a36ec88b8a6114d2043c8f64cf5876210146c58c78990b02440498a9510ce320e3f78f430fd92fce0e68a811522198c35a8d070b961ccc0d38ca70ff22a2440188010fee1c9c5d484810a16288405189e119062fcc54a914111761b745388e0923fa327453491e51271320e3bd81cd15022a4433186b51a0e172c39981a7194e1fe45448803100212043fb8779042e1c9c51080a313c2299451883b50fde386440b885100ca422443e8a9513420c6c45d86dd1dba3b4a393c1cd1502192c30a84810a162a443398ca7190a1fdc54a8779039a2a0435a85f1152201ac03386cb00d233c453084eb1a3a464c1e28a6d078e116c20d8a3107cd1206548872719061efc3dd8a6509022a32475c6d919b512060e68a8114f2192c2858673194e1fe435a85f111d62a2467a8cf1152a21443668a611bd223d447f84eb090229c2641c72714f20734540864b0a16320c5424f8f88a247dc681c45b071d325e6c588d8990729e40e68a810ce61ad42f88c83192e2982393c727151a1f245488a65076a1c9c5468a910f762a140e68a810cc61f2453287a31442028c4f08f8f14d21ad47a5915d1e4229b453884451d8a298468180e1009a3b9426a812f116617d43c68521039e16fc7684d03839a2a0454886630a16298433c80e1009a340a7c7ca8d0f762a143d187c914ca08dc1a4838306fe06bc20e81cd15023e3c53886b52402240c8ff88f6a40307345408ca714e210741b98a21015e028c4f08a95117610e470488d907e20b3c3c98ed3023e0f327c7cf8f152147fe40b8d110f153e3e0e68a81014627846f6c6b522b91c9e54881cd150237b4538872722822a52393c1cd1502172c3318ca71bda29c4435850b121e1fe44008a890e4e32ae35a8d068e4f0734540861517521e8c048808f01261b3447a88f91a52205c20e8a8510fa3e3c53e86950d3215743f58c8f179a033c3b783b1080a26e43938cab04293e3e0e68a810d4e1b4436a873303ae3e3a6f6cca70ff22a244018801039a2a0433185cb10d6142c51080b1015e028c4f0876f0d6a33dc3998d1d0d9a069c5368ded152a242445d86dd1c1223645c283f116c2127c4138e369bdb073454086b50f4602c4056844b11fe23e440b8851150a1f3c6a783f1091a23641458cab915a32aa6a7c1cd016202bc8d584990792353c6f651c7839a2a0445d8beb1442028c4f08d950e6223945c28b4f238d2fae36e8bea9a3f02cc056866f0a79329e0e68a8101460244047806713c2024c03586cb0d6a2a4432c91a9152a43a468e88d51b8623745388a6d115e22f453e83f1081610342258c9b0c1a2a241f483e71206038468f8a8d0aba1a54366870b1d36329a8fec0b1015a1efc63851fb918243628fcc0e1073e0daa8fbc419093147d636e8c1ea3e70b2c163826ea3e3214454a51ed812201a41c8839311de116c8f651ef8c9a009a8f6cf370fdd47ae491805104e547a615a87eea3cf09241c751d1803e03a28dec3f11ef50ca6239847905da0ca28ddc44b11ed46d606f8d19115e18328d0ca790be213540e68a810122023c0498a790a12189425e91a0a3030d241c14bf3812201a4049806b10a21fbc3f687990f2e12f41258f370a0226e42af816b17e520f68c0883ca35b11446344c51908e31428d5c0b1015e0f0c2228498a3531ad46ad51878db23f127a1c1cd1502024404780930d9a1b4c53e8f430d3145e616482cf08f145462bc85730e653dbe36e8f6e9e87157468f4037875e00da6d6c6431e85347e04780671a3e007c15a816c9a3f) (ReplayFast.packedGroup 6 0x23d28c9c7cd115546360898094a2e3070c068516d813601cc1a0844909122e427c8c5a51f21457e0828094a2b707140e38390a2430b441a05109849a31a2062c0c502a943e61258290a1af09643cc50b1838e1e643cb85b30121425e16f83e6a0f31bb447481af0c592e5601a855d0aaa058c0b58079172a025a839c8e911ca1a0c17d859d134541b62bf8560a0d7190c367872aa0c71a7c34a818f02d93fee03986ca9fe7033c0b64fcd806a23e476b88f49f8700d400c8f629f632cbc57d8037154d3e7635a86ab16453e6608480e9028d3e567c7869f0d2a063c2c286ca9f1f16942bd85ea9f1316243654f6d821a18e27a1c24d071d01c607083af00e107d60fa81f7032201540a14f3d806a0acc5c94f378be222e2786c4611dc13bbe3898ee990ae23d2770c85911ed3b7618888629db713cc31a4ed783862eaa768c05505293a8602a82929d370c3c0334e5f822e18e2033c03500cd379e01a87151d12006c00c9167008e01141cb4d9b8d6a235268bc3671a2d35764598ea09a031014680424584c6091263ac3b718e9218646f8ff290bf0e7c6ae46c790be027c43046c58d8a01d43634d1f91763db268bc02b22b5344e7548e9a9a2322d48af4d01881a45b202dc26300b52f0e3308bc2848b237c1224ccf918e3e22661c7ad19f132de0209096994f0d2c8394c9b91823e6264bc02d1ddd324e4618bba991f00fc768454b8a964632641c34b2211314e1de8cb69863029c7d84c0394163b6a5d4c8c71b352a564638ee095230ebc65b4a8d8c9227d2544c8c11dd12a164608ffa9503195c7664a798c963e5253ac8c91dad29c63af8cce94db1e9c8584a69905233f2532c84b22e129863238cd6944302ac83149e1918a3e724dcc04120d5245e4638e5e922721443d045398786435a105c2c3041513ae1838f36862f16b464741d5842244820e6c0cf20d9049e29c85a70a7902ce01a801b003200744e540b1806a006c00c801d144902be62980a2815b033c61840a3806a006400e801b1481024e56282511679024601a8c0280cf006c78640638cb21ad468b860a806b278405181cd15020c5c53a80351522329c20286b5076219643fb8d1d18f2450467a88ad115e085c166860d01c6456c305880109822e144988779130e26543d187cb0f7a13245328a85094e0c9465e878d08f211c411a81d1088500d6548803514ca29c40e68a810cb20c5c53a87cb016202bc0568ca70d6a1fdc031806714d20d240488a6107920a541498217045a0db40698de71b9102460708cfb0c2601ae10b806989821de2033cd1d14da0c5c53a87cb016202b41e191ab052a0fc410b8c9680c7073454086b51a3a29b403580670d96196418b8a750f9602cc05880ad07320e841db8917052629a453083f104a213ac46c866f115e4684649860a806b29c40e68a81076a018c32c81cd1502329c3fb86b504c60c5c53a80b3015e02b401a8779098234046c1860b01a6038453c88b714c219bc29d8cf3027e13dc53480ed1a2500d665387f7039a2a0435a831714ea02cc05680690126085c3bb822b146214f429b802312261fbc40b803514c2347c53c8509199a47c201ac1cd150200d467d408f8eca3da2031c09301220c5c53a87c70f7a2a345428063152a219c40f81cd1502329c6888ccd11761fdc5448ba919062392031c31714ea1f1c54683b50f7a2a140e68a8114e2018c0478a69069208dc1c1837f035e237c3d18a21014627846538803024e20046db8fe319f21e3c45687611c1201944988b85134242744c384e701161102047c31714ea1f1c5468091011e0ed43de81cd1502098c051806713c211441e28a61194e34444018fcd024e20045448a6d126207542468c0f07ce0ad412e83971a9a046c4dc816f09de133451c41d5839a2a04333831714ea0ed43de8a850f4628844f08c9b11ee0fc440b8f7b1fc624643b08789094e2f0a093c1cd1e962a02031c31714ea1ef41318a71016202bc048806900ce018c12e812703aa3e3c53441d594e20c5c53a87c7151a0ed43de8a850f46288405880af015a028c034806713c208dc1a4838306fe03b420e81af09320fc41b583690832034c05b821f0436329c1e8813d100236dc5308cf91bfa1d845bb4127862e29d43e38a8d0f7a2a140e687a304c62a547a8881f14da049c20e844511ce29a44568cf8824f073405880af12121282031c31714ea1ef43d18a71003e008c0fd81d5039a2a045308667062e29d43e38a8d076a1ef454287a31442028c4f080e1198618546808127094e3b740318fdd1e7a20847e14edd81c20c5c0e68a811442028c4f084c91322265c7758b7d1dca0d3c35b836d043e0192093c3b5062e29d43e38a8d0f7a2a140e68a810cce1e8c35a8127205a33c2680c1cd1502288405189e10c1e184c45b86b30d6e3bbc1b64cc3839a2a0453086670126023c18b8a75016602b453c85090cea046c680919483ab007c542808f062e29d40e68a81016202bc056806701d213ac0ea813d0cde03b408e8a791b5a2a542288499071e0fc435a822d11b222b466190f883ab0c5c53a80af015a019c07484eb027a19bc0768f9b14f1049e6538803039a2a0435a8a2101462784410882310de1cac39981a703aa049a6f4c351220936ee2198e8c9aa71ad46c14d4f880a12061cd8d04862f2a440e68a810cc6)) (q (ReplayFast.packedGroup 6 0xfba08ec1bd019e0472991c6ab16494c8603a807708314c7e48391aaa63b19643238b370dee2c8298dc42f08622d8298cc8190ebe1e943c45317846a20b43c55033846240ca98ac7030dfe4aa600d92a8a0ab241c82a531386664c4622684a0a61f0cfc3e18292a61b229c45082ff05a21f241a0530b99ba182c2f98b1498ab179462a53098bf21b3c326862486b30d6445c5307849640fa12dc7a10f2e1efc12d5305822618fa981c85118094c0631a863909fe4bfe0868fc2a5fb093c96752fb931a110a0a9c17d186105360a681529d8f0eec76352f98e2a1c4c03352f78f761e5a97ac90311ed4b5e08383cea58f118c38388fea5671fe46714f1b9c12446c78d500b83820fbc70e82d50571302e6058713201623c44768de7253309641cb92b30c6639da805cc0b0e261c5480588f708c2028a805cc0b0e2621744798de698174a6480588f5108e302a94cc01f254a4a64230846325354a6695288ff0f2a4852805d00b11fe4b1c6cc92c90c7d402e230846311de4a6494d80a301324b5c1c687a09817302c23788f925c23a5420e845b08c2118c9119299003202c44e1900b00494bce35a8b2ea5e3043c336863d17fa23d42318baaa5df240c47c52ed929a0552975c84f11fd4ba608792e7878a0e52972c3fb1bdd4b8e02c828aa5c31184231801ca5bf09341ca52cd878e4b3296ec45124914b16952871525894b6e23092d9849a0e5a96bc01d09f23a2296ac7f916d94b4e1288bbea5a309449638396a59f1efc3cc52cd88c64b2e0858394a27f211c89f52c989fa0122963c11724fd4b16952871300314ace4f18397242a49fc9598044a587198432e8a9e93c7118c4f152c1880a11ca95fc3c71caa04fa95ec4ff1b1a115c22c80a2a5574a9c95552bb9d361e7295cc117089e0e5a95bc2510786322c3df8ed6a56b043c62252b389fa1e82957c10f255d4ac622283e8a55f3cc41e2901b188a3952956c303114d4aae0e385b706224aa600c801d13b14a9e2db81c70622006a952c1150c7d4a8e42a88531f854a86424884b1f854a7e4b2893087ef1c5408b83f6a53b211c48188faa44b1574912529b89fa13fc00c8048a533095c00d885b1c814a5e00e8019003628a294ac7f910f14a4e48788f8a5232f8c1ec928f8d423ca21a2c29305220b641a2528d90ae23fa945c5e90ea94a261df804d02554a1e1df804d04e14a163cc8259015d4a0e2d38500a5030d046c7527f90b621747e1527d921e23d293dce5502893a26744863ea4f313cc31e52779caa050c09e87510ce5036637e80d8a4eb211419a88a4a4e70f240f78140a4e30c041a151159062445280cd0f1203149be1e28c12a3e335d447b884d1f8511b632686d911761ad446c846d1819459635586889f4f1a6434a81630aaa01e2132c405196a11c41b4913904ca090c8f882208f0722ec214878311cd3d1e20288bb1e8e11cc7278c79059245940c08fa6a4db49b454e83a5153149b61de83ab159549ae55483bd15f949a63d9887687b70f7c1ed835706b20ffc1fe8b76999f0fec1a58ccf1a390f4e1e987dca4cf209482b453580ae14d27dcc41f1f714996158801aa4c71e843cc92618f7a140292fc85d11ed49763af8ea4a4b7095c12487ce913322643ab52598822103c03c52578f7a02ba92ac445071d46ce26f86e3160d268e4738bf51345285616791b285970b2c50a43a387460d4c11790ca9dc70f9490e4bcb8cf629645e54035806a3b8a009c0350025409e01a90269ec700d47b1509f806a427a796c0351e593cbe01a8f2e9ceb00d473a4e83806a3a0a739c0351ce5006e01a801a803300d400c401d806a0072744c0351d11306e01a8c1a9b1b00d46c64b93806a2e4a70dc0351c35319601a8c64975f00d45d74057806a015a02cc03500b12eae01a8baa80f300d403c52538bea17dc5d05251806a0f9c1f482ad02c601e2927c7c1109213d43cd524d806a019c00c801d003601243cd4ce7878e339a925c5f90d9e3222696c6511a5949261e38ec2a48f24045fe4f77806a00747bb4d6b806a1c3c3888d6aa48b2d242148afea487426445a8382a4832b4c11b8b2e9f730e947dc50118db217c432686b5199a22ec704872d19e23c7c4748b4f05f630c27ebc72b1fae404291fc41d11fd48f620f8fb8a47718d431f866f023128464418a109ef300d400e8f789daf00d41c9879d1dae1e6291cc8f71d360e5a91bc5b1246b1a7c5e686952467063c90652318196046270ec1c71c3948be26e85bf0a4148b6187825a9a2322c4688522b8c963222914c8bb117e2cb2913c8bb169148963f987ed06160ada911c0350036006400e89bea443107c90fc3a51a5d487618482b6a13308dc84c521b813e0acc2b152198b5a12f42af52178d861a620a5c0230ab20ae206cc0350aaa01e4361815d0d3103265c2891501b2052c0644bbf8f8a2efa90ac115072d484e1128e78a423217447f520f8eae1d6433585e8a41b06f47f9520b8f761e62904c7bd0f31481e45d88e8a40b058c1f65203855a1fba750c7cd1d4148060df8698a3ff241c8c451fd87ea27c28fbc7f71b8547c649f8960a3db1efc3cb51c7880e0c8c23851bd88122d3446e51ab83de1d6a7dcc8c107ea0d445f191cb150a3a341ec83d70af205ec3fc8c9d196a08147dc51a18d6a2f8a6dcc6890d0606b46dc5195909a) (q (ReplayFast.packedGroup 6 0x2ada82ed41320ba195458254a7830211e200bcb1b002e2cc2a52c0671f860e52a51cdef15b14d6e5a48b4b168a2cfc563935b15b952865758cc515d1527e4308aeca93b2184575549b819e0112799cf3315e152665a28b3f0ebe331aa4bc6b515cd5256574842315f54ce699c8b4aa9274f045a5549187e24ef2a1cd43911c9523e98687eea91b2cfc589945f16410a263c98289093d27b62ad89eca9170a9ca44c32f05c9506e1a883a92835521e93293d2a90b1f3ca39947525c6520492d9483a4ca0852a40c045008e2f7a4f2c55b13c951fe57386d915c551f61d88b029e3b3c7457f547b84a6226aa3cc2db08313d866b78af116922b74a0f8f6101720daaa3bc09d285e1c3434c52e38786006412685390666041c9715475a8e61bf4a178698a8e7156c37c8694a7a71fbc74d93d310cd51c61eb946f8356055aa36c4d9174134f65708ae71a7a2ba2a35cb1919ca2a9aa34cae7165e497459854678ec23da2164c87d059221da5f2cb1717ca2a929e8d3d1163e1924556546595f6470455f546387ba0f64179829ea83b2304a0e546195c6512468e545f89be1e3aa15c01902c250ac03c545d880a2b7aa2dcacd15b22b5456b8c2d159d516642088fa9ec3230454288d711b20f741eb85790862247c7b054579d2a23041fd88d711b20f5c2bc841f13ee28dc55a8af31fb23da249dc18d1275515614084989cff510c1fd8def1cfd514e26f9098a8a30f2c09e4fe595c62b3c57a841f1fc9513e598889d165d447e0cb911ea89b3aa453f544b96662b9c53f8a0715f248f456954498d6a2c5aa23c49b093e0f240f95445a77a4ebaa21caff083e2b62520c0a31cee2902a20c0fd196d032e0658044a87f42bc556543d8fda0c2c3f9543b87420edc54c5439a872207c56c891715d950e6574891715a950de72d88e4a86b2b64a19c3a106d550c61118214a85f026c4339414a85b3474576542b90b20a9c3f7542982ce0252a06d40d284f09341c78397078e4e1aa12c85d049e1e82a11c8ff0d2a16c46b3542195be10a4564541f95e2396ca0ec3fb07b9506e2198b8ca83349943f7541785561fcaa0ac15d02ce505403c52d7872e0e3c96b8044a82b3c6404a54139542194454f541190960cdc9b5540f84b20e5aa06c0191ec6019c1cb540b966a196c556540995c2198c573540795d6108c57e5405866e229aa01c01902d95006a00881f10362ce2a00cb3b10522d029ffcafd27fb1fe457f53fb855a1fca9e5c1c727954fde74988e711d22fd446a88d9081a4fe453493f70dbe2cba9fccb3915824ccc56b53f794d21ff44188c02a6db2b741a4936ca7eb1c2c9f98bab11e938ae38788571c554fce3858634a7e34dbc15693ef8fde1fcc2ad8866a7db070c7e153eb879a128a9f4cb43158a2cf45a3938315b54f9e56b87f915b14d865a18ac5167a2d1c9b08b00a7cb4eb459053cf8be24f3a9f1cd1d15dd4f861d48b8ca79300842ae93c8a7bf2b1c7e38aaea7bb1b0c03c53db960a2c5c58d8b191b0a2c729cecd1d273a23529ecc34b18e94f5e64a8aeaa7ab2b8c07b8a9aa7a7085404b53d18cc2191c55051ab920a46aa9e7c6470c154f361a88bbaa55b0c4495653c9a7921a7a9e5c09d037e359c34f53c9831e06fc0b653c7917630d29e2c01913b21b3447453c3803216bc8cf42659b1209929d9caef27662d0a9e0cb4516262d2459f8c2d16414efe5348ae906960fec3ea91faa77b1ad446c53bb95e24e6c8fd53a7a74e2d0a8c2cae9230a2aca9dcc86501454ede5778b4b276b09145624bf38afa2fca9d9d379168d4ec64738af1168a4b945a44fe5959e3f9455c53af96662cbc5988ad327062af29d6c86115c54eae58e93450c594ea6589864516414e9e5888b35167a36145a353a596964e8e5a193a194d22cf29cfcbf713cd4e7657587f915d94e6e5a287f916914e6657a8af315f629b457f539786960fcc1ec4bdb97b627ca9cacafd14d22bea9c9caf116062abc5a593918696314a9c7c09f08c94e361d08adca7173f0c08a84f900914e2625c8500a70f033c08d5385803200929c1c2371139062e5a98adb07362c02066c0cd03154e061a8937f8be22eea9bec0cf039a062c0a3537b8cba2c329bcc7f923f54dde1578214a6eb117422f801aa6e723a44739349103e4d2a9b8caef18ea2a6a9b7c31106121fba9b6cac716960ed45638b3f171a2b729b5c907114d4da623184610035062e0c5816ca6cf2d5c5888b1f0c962cd2663cb21167e331c5895365869630a292ec8cb24b94d8e59e8ac516022d0c9b0c32510324a520c8c143028a0644074535f8ebe1e2a9aec5f116394d6e40c93598ebe330a920d241157949f6228927ca6af17c4571535589be29c27b8cf7116854cf699e8b36a6a72d2c5818e9525814d461a0890d114d4d3e5258b2f167a2c649a6c46d20214d2e59786d916314d265a48b1d0db22cca9a3cb49167633145a053459676137c5875341a6822c829a1c8bb117a2d1299fd33f168d4d066a98b36a67f2d0c8d18b34a67b1ad4305533ba3061b1c2dc5339963e1b6459a4f8d966e3e345a5533786920dfa99acacd15b22b5c56a8d8515a54cce1a48b8ca6632db446a932f8d6a2be2996c58309a54cae1cc83a10726459a83ac163032e0fb2780d075117210e4780532997420dfa993c0790aaa39ca992c1c3037a) (ReplayFast.packedGroup 6 0x239403d89a50fb54ea65628adb155a0e749a9c34919f5226633681ef113126963af8cc514e21f943ff859f21161bbc4d28978826714143e387c92aea1e8c393841d02651c9e9a193a51d2a55e45498a1b14b62cfc5a293a9158e52645898b211e6a2c0c9a98d190ebe2f0411a8b6d19d632240d38939142a3272099d343026653d450b8a57151e2cf45a18b01274a2c7c216842b1ea634643938b6c82671e8ca549499045a04caa7ac7a31d2a55e4a7a8133045a55ec59c8afb29b22c645b687ff0ffa34642f8842d08562fb4601557b998a2c6ca8e88e32a9904ce1c78397079e04e40998898a9eb3a54abc951929e6238caae954d29ea2c3456b8afd0f0630aaabcd3952af229a45418a4b14163d1aabcca87149e283c7a355758a0a1a640b487c729560c5c5ce87c90f4618fc31a80ed0c8219b41e781190ede55d4116838f07ca115cabbc2151f86155c0225575aaea2cf45a58cc5168555d6aba955f958e2c4caaf8aaeaaeb55a46629571961a2b04aaf8aa8aad32afc5858aa72abf038494453eb85be106a282c6c10d8601e49a187c90a0a4facaa9c9072aa610742238449088a4e949b68e9311ce205c82593f90bba29a40595553867a241c92c9553093e449c0f3908d07ce4e1c15482d32a4e0e5a9f5c6c10d8601e43e387c927d618d418b956d0ede551a9f5c6c10d8601e419e890724b2557c3a3866d088a4faaa8fca23139627744e18ca387524cca282c7a30eda1f243e386c10d8601e4350934310d6328caa7956909aa14142838023013e2364aaa825d2aea547c1cb80ed2ae235145a555719a8a555aab4c6a12686553c46c955507e255d4ab8551faaaa4d0c46c94a92a3e55a4a7a94f2aae342341f3816b0d2205a416984bf07ce0aa4152952713aa272c04c89d313864b5c3af84df2132459a651c7c70d821b0c03c86a12686328c18b88d92aaa55c4abac41d2ad255ce63c8b02aae355b49a18dd311b155be53894f32ad155b634f816b05520a9402484f92ac5328e36086c300f21f243b686350c7e1d143a1866d1946070c95684671f8604541c6876f29f62d9c022556b85be0faa651c3cf0d4242340b58691039a0e3c25f80451946371aab4d51f19f9559e59e956594e22d0aab1c01d02d21a7a6a8c6350cda3542ab0c4051601549ea93825c9ccb399479954519caa5142aafc6c30e8e1d148278078aabb2ae458c8b1b159e08dc9af555b97fa1d149f955598e96127a9fec8d911aa555420293fcaaaf43145805555968a431457e5553920e0cf492c9551893e126c0f783ccaa9f2c7c53b89ff160a2bd432e915caa9b4d7c3c784df1619552e64a89d4aa531d7c3c65519aa525462aa4c049008a18f2aa3c33d24b20b9216ac2d50fe5551692c83eaaa872b848568ae8aa835504a1f8b371a0e2c4aaa0d43f1691549e1839526aa4b2d4499f9525192a005a769ca4f16622b5c7008ed2a7574d749d5553f8b6e2192a9ec6f90dfa00729ccd39915f954ee35a8ad2aa731ad4598553787ce0bfc24d5489a4b2522403c5535866e127a324c6450c922a7aa2ac3c328aa31a2a99c33f0786126244cc8990ea954c659e8b112a5f2c7ca96c4df0c8a3f12a95cafd166201c4554552991862394474882929e5549e18082e4a88f2424a235525a9924f3c58e5489854a5222a91cadb08522c02a90c65d1611547e414840515f554765868b3916364dec856551b8b5216dc453551995fa30d456b55179f6627b4a1e801caa2b2ccc58e8ad9214a2aaaa86d50f0d2653ac36683ef055a0acc03c81972a2a54349e15515939600944ec9513903e536aa88d4d30d260fa2a87c69d07c61fcaa86c1c501a1542e55f8829158154262f88c92aa0f09241c78287042950fea0088e4a80b213c4819404a68f50fc58f4b81a6861e8c15494fb07ce08b492d83f1081e540ca7c934720522e02a7cd34316a653e4a0088e729e64d7ca82cad708522bf2a7cd3431526286c52d8b3f168a53e49af5503968637c45a35501808a011c1cc83a1072a288a9e3c6cd2552459c9e380b0a9ff16cc2db87a0a9fb4ddc12a801aa9f70aa410a54f9a9f22d2496a8b02a9f3206c4718f4715fd49169228ad8a9ef241c71f54f59c1e32baa79cafb08522b52657cb0b15e632bc566492d9bde32543fc818710f21f743f082c70eca24b2a78c8bd15f64b5459d54ef855201e2a76d3611d2a470445e8def26be2cea8e0cb4115fa470456054eb856a0fbaa74c24726ed539e00d93771cf20c0445354e59662333458d54e38036094c9bb54e196762ce4a6fd2f3192953766f78b3aa6ef4ddc00d54db91762392a6ccb0b0ca22c62a6bc841264d53568c1809929a71fb4a1e8866a8b7516c56d54d184b20e3aa67c81f0f1d343ea1e89ed1a1d53361a382e4a9972bec20f8ad4a9931ad459954c7966a2d2c6068b1ea98b396c46c54c39cb623641fd8af1218a2b7aa60cb09162e2cbc7078b30a97f23641fd94bd98f22b7aa5dd3f31b5e16d42814d3d87f634f2a5cc3fb28b952de46c94b5915a23045708ae918562b8aa59c10b1f8552c646c88d51afa1fe45768be315fd52be45688c115662ba46618ac8a95b3d4457854ab8dee1a52a54cb45167e2b1c5898add16421d7ca29541b95d62b04a0d8ad6a82720a43af8a71198a239402082f70b3e06cc49989b513161bbc21e8c2b00b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e4e3938c81255205a49b68f930d320fa4846819b264d4db620e845926d94d46518956b045535366a681330f8e1f243668c8127520ab415a825d278a1bf470e83f119021c9c45d88d911ca1a8440b950f264e155420885e726a14f163938c8127520ad4156801d1f86408c45d8817278a1fb4993841d0d260fa41cb8411278d4ea63f792e7902e408e36694da9a9b04cc3e387c9204622ec6a64d69838653026a6c7271902553c6a68d690e4e3204aa781690d3e155434c86a125ce004c06c9251083a531a973c2ad2a8e4c326b4c169042e28c43f995530aaa08ac03c94eb20ea4c9422c8449037251449d44d4d8e4e3204aa781690d3e0c5c9738d691a99554e16f83ecaa9f00647bb54c1833203428b5c5f11a59408e0998c810e4e1f1c3e4886b0f4645aca608b572a4205a434c93dd055a423481187eeaa43006c00e8019252e19444e954c1a98205a434c869f0aaa1a840b488bb11b20fc492883ed083a112415688e9218a553c9ee86d915f153060598067003600747e18019252e270c4e984df0be2322436c907b2982205c3f782ad29eb4f747d354c19c5a1e3c20e823729530e5c5115499a6de375a9eec6c127b94cf6336931ea2d71f1c97388bb22d54b9e3938c81140205a434f83170c6a485e31f810d0cf132069b78c80a12f425c115516b8e4e353420e936f11ce280440b81c30fda3d7618b863e9a9b320450081691f26485c84693269903211479e4a01803a3f0c50047278ab6210c3f641338e4e1f1c58987c9168a04cc9a18c80995f11149734c8196962cfc366931d19022c8479a8c8899032cfc3d18ac70ebe2d2c98e931714b6286c54986cd0dee1c243868b3725521ad446c88d50e5a0fc43ff81cb22d606940e881cf16062abc2238793078a4db2417c4472a691c9e39381330d9a4d0c3e3882f2a6130ee3228c88905f30ec47288e92a3a2c2ca6c8b1905f620bc2f88f1719d606bc64086bf1806102c7f64c8199ae2364071840b180530ee65788e48e4f04cc36693430f8e1bdc393491d88162362393c727167a36d45a1472791322394474944d05f61c9c4148a4b14162cbc49792f31eb91c9e47488e505f651345278a0f161a2cc435a8c812351141649c897b065504ce3e387c90f4604cc282872716a2247459f8b4b29522cdca4c8b1316423cd435a8445045a137c3148cf101da4b9c557491d96a24d0c9a7891d18762c6c59886d92a3930ee4148a71198a530461d88e50b3e512453b89ff15722c1436f8f2109b2323a393c50508d204cc9a187c70f920f443d187271526286c52d8b3f168a2d2c59b8ac716261d7c44c86b51e42382446c88d5262e0fc416787fd170a24c464e89871a9a11141f3829727ee246477584c326794fde10d834d046208326a6cb4b158e0ed459f936d15ba11041a48237035e0e0a393c50502661f1c3e487a30e4e2cf45628b431d7a2b6c2228b43167a559c66284d5045a18d497486788e4f141409993430f8e1f243b687a30e4e1a5418b8d4d0c6a18fc08786789a9b1e8c09987c70f921db49a185050e4e1a6434a8317173a18d431f8679026a1dbc09c93f70f260fc446c92f30d6a35329fbc169088e0f9412f9576a17f155c04c4ffb8aae0072393c6a11bda1c9c46c83f1088a22641f483e702d61a4485f8dc71d8a0e5c33c80ed1ff618d285fc2b9060e025c1cb92e9097e03b47fdc4d52ae229c4ab44ded80ee3fea393c6a11132235446c82cf27ee10741f883e9031e1b2c03b85670e4d226632c95208e4f107435088d907e20f9c51883e902d21a440b588d5059e1c9c0fd8dc726ee164444c8ad5165e103470084391805226635088d511b20b3c6a68899150e293c5078ad71c0210e42068f229133107435088d907e20f9c14b88290ebe29c466288e50fca010426a82f70dbe12bc44c863e9a9b2af45988ebd15a51c9e46a88d9059e0ae41738097097e13543938ad5165e10347008f1f18051c9e46a88d9059e29c45438a4f141e2c345608ad7166242647008f1f081a3c843b18f448a0b04cc3e387c910d61e8c2828726923b2c4458f933921591c9e5a8891d0e4e4d0c9a78d4d16864ce46da4d4da69e269461d88e3195f20a4a8e4c3b999a53024d2d4492a9d141609987c70f9221ac3d189a50d2a14fc18b934307a218fc31a86410cf2043c282891d9526286c5a58b371bda2c0a282c505167a2d0c5808c3b15b5141685f94f32a32238c0d995050ebe32bc5388cc50fca1f6c02084dd09b2490417b820505860a746108979011a141448e49a582661f1c3e4876d0f461a8443589a51526286c5a58b3716262c0c32b915c934b1a844869343134a353420e90bf261b31e458050bf9d2a55e26a6ce4907d20f9c0c786cb00ee1614986830b0572371c85f49a5934a2cf45628b431d7a2b6a4d2ce490d424d0c74a95792a32555446c88d5083a53cc47181b30ebe32bcab787fd198a010426a84dd09b2490417b863f0cc622666108d4d0cf60fa41f38691052e12fc3f280450a8a07ec4d48921002214166438a66826714149a187c70f9204cc44c94f70bc61a640b1955300f1226609985050f8e1f243d1889929560c5c29f86990c2a11a439183d10cf618fc31a80ed039a19044d2955f169526964d28ac516222ab41d9804d1eb1504ea098a68934b0dcc9a195712ad229a441494130ebe) (ReplayFast.packedGroup 6 0x107422e845b08be097c6b4879318b61c3c5b2821485531db43d18ec10e1e1c4415489a500364ddc6ba82af1b8e240c1f7816308352696387870b0a0e1c444358f63134a240c6ba93c3003a272a4d2c3f10df61c2c9b3870f0d9a106c03a8163032e064c1f7869d0572158418380211cae0e5c0768f171349395e3668e5728a23b4c702d51d1f624d9c70290e11f8a51227b1c3e707d20ae40b586931cc712fc04b42a98df61c2c38785070e221b344358077211a179c0b58dcd0d2612fc4e582a9042a4ebca7194e707ce08b41e58e5724ee0fc47318ed3a68e2b6a731d51d1f621d7c3c68e05934a438426f8a298d6a2c224e5ca2913aa272c86088bd26fd35a69e18b9c98b7222c00e916701663de47e189d513a601243af8bcd28a628a2445d0bf16e11e4e8b380b31eee328c7bc468f8f9204cc350876f0f264f7434789031c92222c20e845b03164fe445e8c7915f62ad49998aca8d1f4f746ba8d4d18b639242258ec10d1e1c441f7801b0571316e6a6888b083a116c22f937518b53536387919498b735d415c91af07da547c34791950039222e1f4868f1d811e4e03b8ded0df6240476088f51aea107422d845f11162134a738d25003a547a143c84d114d0a0e22c8457003504ce3b681330506316c1438c4913b21e4c4f28d4d26de071c9544c5ba3060ad462d85550ab61fbc113807910ce058c9b794ea850f0a0c099828713ca534c346855d1a9a4dbc0e380b32786006c012881f204535364f294d30aba1a342aa950d2a210a1e45d828697030fc488b42878eda04cc1418b8118921e4ca6a82870aaa156c15a82270fde3e9c03c886726de45223c9c16b278a2e7434f93f126de15542ad80791ad20062143c76d1892026404b94d5139600944338555103e1fbc47382ad146210747d3807927ba0a1c350819b032a31e43c98a249893157425f87ed0b6a534a5c0cc5b18922e0262dd183056a08542ad87ef061e219a624c16b278a2e7434f841d26de1a842ad88e7003231e42248f1c97032e042ad918b01312e06a69855d0092025404b8045139600949e9863f103e0ab45148fa7199a4f7483d428382660f449a18283168a2cfc5a488190ebe4e6c50d8a930f4632546f7911b1cc61f740c3856b126a25e4845889c8d8f13bc25f4283826650049a191871a9a0a0a249d3e90fb50f8e8a78a9c85131a6434a81630aa201e2141c283167a2d0c3af8133168e1fe4a0093431c0a0f9c1f88dee85071dbc14184930f9604cc9a1936102c605a403c8b8105120f9c10a83f1048e006c2a68f628513058c03c856702d250049a186c7055e0f8c109801b0b22153434a86a127ba1614aa088990b72135447381b328024d0c3d188e712124ff446c88d518f231a4144840d08164cd40f98c490872047c6018a71150e3b4a5c0c16300f205a49e2934317020f9c1f893c718b6025a9e3cc5b13a6026401289cb13aa2804616929698b715447b14b8182c601e49a182b907c6025c17f85510d2a1a849ee944727f90a0e24987cb02661db41148b81211a05ac0b493c707e20f8c20782db18b60a0c02394012686522412694a50aae3d8e88c869498b750049a186c7062652248d8838f1ec601141e3855718b6046aa44c8e7248a37bca8253c7a11a05a40b593430f460f9c14b82a505a24f1c8d88f63008a155c34a84bf0d4237b4ab69387224e4ff29e3c16902d650049a188e52802239c0d993c7204a52245278a0f16724dec4ea8ad7094a00748f28dbd0b22155c49e869512321a8479054898ff232543f093e98d4214fc34a53c79516284c5878b3b1682009456c875f198a29c42528c8709ba2e829e2c16b173a42341f4869f27ba066c9d4c57f0d95124e0998493230f1b349a1943e892704cc8c3849326db05a49b0d08d278d461ea0093431a99124e3b781330f9e1db43d18493167a2d1c5a1936126da4ea49d793c702c601e48c39377267708b444e51878ba6153434a933b27ba13542799186a75f103c6e394faa7534ea49e3816b02c6277403c85510d2a12fc9ee84d509de461e5a88b35230e2c7a9d4c07700e64234a44816b1f26553a9b6c44527d1124e3e7940126861db43d18d4d27524f1c0b1807926da07ec9e2801b26ee538c47282e7045a371c74994f907e223649de88e70d424ebc0d985df092619c4335939f2aba1baca6094dd167153063c78cc50f1601045438ac115ae22d484e893c89271d4c2498754a78b50042e9854d0b1e4cec9ee84d509e64d3c53894e4a6db50046a693c7278a4db29e3c01307d14f16173850b280205ac0b1809700f212942b385510d2a12fc35093dd09aa13bca92934f0992264c538943f11ce2a1c5278b311efa2c6a9b6d36d057230729d4c7a3268650046a687cf0d8e1db403b8073211a05ac9e2809f054a52241f3890b11ca0fc416d8313045a53e4a71804727521f3c3d194ed27fa4ef40e586a1278e14c63ac85310ead4ea627793a90c694f169a194011a9a42340b5936d0552085400d83e7045a0fc4207890b11ca4f14a7693fd277a072c35086950b4a1d649e3d44f26914f1676d84f327531904337866b0c7e03b4a958cc51f614db612e8f93016600747e18f7913aa0e5c3af8cc322cd3e4e5b480989a9b107447341338f921f1c0998727190235349548b3f16263e4c36686fd0e1a2cdc5908f352455)) (q (ReplayFast.packedGroup 6 0x427a89dc71b017a04cc9d94f638e362cf405e8b47103e04cc5778b6f15b53b4e38d80bd02664ed45774ecd820e0112663c7610f112ef65748ab315d64d64564471b826602f438d8cc70f9621843d18e5b0a161f2c5de949f0eda27cc5358ae9103e50dc366911b11ce10743b5876f1da63b349d68ccd0c8e2b9c7b1838f072e03b46d38ff30aaa156c89d86a10d7e51d47e182e70d7a41da89dd4c3149a0f1454d4ff3a9a6343c34f809d0d863fca7b1c89b230a094c9f74ecda08214be31f852f0c712ef6a4f8d6f1d2621845198a6b15d22acc564881f198608dc8f290a711ca1d841c1878f0c46167c5de4cc78e3602f4099876d0f9e331c7b1876b0ede31243e78e5b1d9a107421191b101da410489d881711c63c743f693ab1a3a155440f86a1290a4d3a89dcecd083a23943668d1d0d421a544f686990aaa50bca065041822a045c02294870ab627948314ecd86963b327d1c18f0d3d3d8e72d876d0f462b845748aed103e1dac3b78c490cba239c472841d0d9a46c40768e1115c6045408b89bf20c6156ca434ed3a39231243508c7c998f02f43e782630e3604cc72d87a3198e35bc7668433086a28bc4f78a6715b22b545668a85103e0fec8fd8d1d0cba31d435f88e50af23ac449890770b32249c7d14ecd87f647ec3fb8d54998f04cc6b780bd0f9e098c72d87a313e628cc5358ae115d22bb4564881f0742239488d8dbd11ce479485384290cba331c35f86bd126a2e144bf8a211a630c9c43e4cc7a236207c79094c511aa10344008f45126241dc2cc89190f1212b428d492d8ca2137c6988e108e3704cc72d80bd0f461c6c3e58cc7125a1f2ca0088e50d9a239c69b841d23623b349cc8d1d0d421a6490680cf037a44ec0c494549d9b1b3420e91b1022e045468e91fb0d421a64906913b031251549ff492da802396c33d89f3146629ac5708ae915da2bac61687f911ca21dc9d885cb0b8e17040d9892d05e640c2663ce5b0cf6331ca0083fb16de528c56b4e5787422b32663d4011cb628cc5358ae115d22bb45758ac9185a1fe443b88e52762172c2e0843b087240c238dce5b0f463b4c1b98861293a527c3fc940113e629ac5748ab30ebe21dc47293b1036637bc64a93170ae2340205ec133017a2bc446087c716261f245638b4b167e296c50d8a930f463d441a583fb076a1c6c32e836b1e224f7c06d914f1e6a22e467594668e372b1c1da8af107f60d2c5898b3f14b6286c5498e5515ba08dc32e8ef3176a0dac78893df23023a3410d80d301da3ccc0f7813f0cda2c8479a8cc7213a33ac49840bd8266396c05e88070f921c6c72b45d1924226bc2e84e5795de0d2c1fd8ac500b635561eb88e7052e355238dc133017a201c39387c70f9221ac3d18e5b0cf63b347b1871b1cae2a0c5258abf07f6347402d83b51c5a23a45fa90409caf0dcc33d8e571456298c55b8ab907f634741a58f53230e205c3f782971f7e0f744718f9702f6365c4a781a8a30f137c7168c2b0f1e10d421b8763231d395e72b88170fde0a5c02d8fbea30b084c44d4fbf87f60d2c1eb4e5780b638b238dce5b0cf6395c40b87ef052e3efc1fd871a9f7f396c72b8e93106646145158a6315620fec2198fbf122d46166b78e5b00b60fec1eb4f6393e628cc5358ae115d22acc57183b509be19447a9918506e6461c40b88350fda15749ab8d4520f21894490893311c626bc4a58f4715be462c8088f62a3170dcc0808a9b016a3604a0c89bea30f0ed47a9865109be30ac7088e2d11ca1e3c45a8761036208d4647808d016e26341b58405087946167a984df076a29ac51989f31ade2b245c690a7213210e449e8f778ec64272766cf771d9a2ba41fd834b1ea2453c85fcc75154d3b367bb8e5b1d9a3d4437b914f230a42fc40b87ed0aba0c5c952863f022e50640225185952e45261fd93d8a17f016c4734ecd86e6396c4f98a6b15c242fc40b88350fde1fb42ae83170cba452436686f711d22b9ca4b872d1d9a53140d28d00a2934a9431f89bf022e499285fcab3076a2b845358a3306e6396c47288e7083a42fc57391491536525c76294c2a2931b740d983b5009a3dac046898d228210f285fc1b314d628cc30a867b0e46453c54d8669009a3dac818859909ba14827b5c2351ed53dde72d90bf1eee2ba285fcf510dee395c40b87ed062e18d431f866d039a408e82286989caf395c4734f779ade3a4c30a8a3314d62acc5648237171a429c1c1843901da3ddc40b88330fda24cc2ae8317129618ec5eb863f28321bdc4df8679016a047c0814f7781da23943c786cd17a53d8e02685d18a3e14842b785d098e72acc1d48ac8817b1e8c09987c90f8e02f459f8b4b15e22d14563834b07f60ed41b591050c0a347205ec0bd158a2bbc02d93a4817b3b4c1b98e6f0cf602f47a88d1d0e4631cc7b18a63158220a469b94129ec70fec02d83b514d238b44748bf507f22a1c52782f4817b27cc5358ae115d22acc57594a110524efc53888e51c1e13542cf84d90d9a06cc5718635191e19041a7863f220a03b408780bd25122a6a769d1851da631ce55f8c7316713b4ea0d8829277e395e5b7805b156131ce02d93be98b70fec63941338ed604ca5b2d2592561272e45d88e911ca491440f94f285af103c16b83e6934b548c5a5468f8ac2467a154c7c70f9204cc347876f0552) (ReplayFast.packedGroup 6 0xf2c0a353478036007494b8019016642b44e950bb8f8e201cac59347003a4a5c83d80190166274c2f8922a9387343c05e90bb0f8e1f243d189c325ae2206154888111e94b5e44882a893872104403917f269e1fbc39382b525ae515ca909297003202cc8b389b70072274c4e1898f09be08dc1d485f11a8a32240d890990f1e22d43b1909d1c06168c49e545788be4f1404a52d797162802687c0bd1a1e1bec3e3870b0e221c3c36692d7291e535c5ab95811182543451494572891523e42088072ad255ac3f79419291e412ca0282b6aa1b236446a955d2b1e1fdc2dd94048f27107422884530f254b5e05e8d0f0df61f1c38586cd0f921e8c4488903111223c496b94d7aa8254445ab8e6f297e515e85692f2a5af1bec3858b570e221c3c36687ef0fda506414b91850aba543405a8019054e5504a8893d32b02535c0b9955f25ae35bca2b953a9a1f02f46878ec0ab271a643ac9403836a0624a01557b8d6a52fa310c75f0c41343e05e8d0f2af556462bf869eaaf7353447a884f108239bcabd86990d3e1a842bf8561297e11547fd558f87f6488a687c0bd1122240448188890f8e2264ac88e6f083a563c3508d0f292d564620e886b0fde0a5cac894971f7f23047df55919a3a27cc535915d15bd563e05e8903297d562e6408e1b02c62e5a7d1c55b2b163e8c5b9558d9196561aac5ce1b0e4d3e861fa88c123960f5c3fb8fa0ab13232c752558786a222e2310c3a9046e0d4431053d395064f4c539557d88b647c491c479380321e4aa91c70b2a4655f2ac2c78d06f622e2a91d5230a5e3534760884f27d9560e58285f11d4956065748ae315c24d5c644557f915e232c5748ae319122b82abec70b2a463534760884f2aee2802abdc1491a9a23d4760884f083a06fc9b29222aaf3118447b55778e16070c0df869f2aeb14bc7ae557183da1d62ab7c3c9094155b622e8e83012d543e00c801d2a1d55aeab3870f0bcd55a603a807729ad559e42088f4aabf4ec49c994bf115e48aaa8bc55d2a2d557639593b0aaa72e34564554194524d6aa95c8dd11ae2304a4b55238e1623d2a8fc4550e2223eaa88d44915ea2f8c571550f937e2f8c512550d937e28945028be2aa0f042402254fb95f22f8c5734ee391e23b8c34f419180aa0f243378190a9bb344c78b4fdf904621bc7ef8b6096f70ab4a6e8b7b13b153e60d181dc925724ac4cb54ed874a109c69753d995524f6457554e78dee5152a71c3b71535537615691aea9ab0c1c1098260a98f05ac04c54c1918e3a92a52c8b70c19528e1d88afaa943231c21183f306963552a4ec62909c62e841c151b58d7e46d2a46c8b1115e31d44688cf0a91316ec43e5487874232caa42c2b5042951de40094758d72356aa2ac66b0c69514e54d8be3153951361e1844507290d66775835916f9511e005835703fe0f5c1ee842102ad48169028163286f0c241f4542f854a0f9aa0fc01d20f5506e92c8447093d504e4a0908aa7ff422c6584db5918636d29fec3c323ce2974a4053f987e60ec423853f186962b9a9f7cb050db22c229e9c0ab014a29dc26f8520a4a3496492853c785ee239a9e1c0990ac14efe46a91fb292d4eee39393bb003548960119224a7772114a0c53b58d7a45629d8cd1d15cd0aae11182ab05c94ebe1e481ef09454eae68e89bea74b157451a539395d22f8c57d535b95c22f8c57953598aaa460a502c6b5140945c69e2917100314d3e2ae87271902558a9a3cc8100354cce8c18db325c7155492c527791763d1c019c42b0065496e22c84572a9d1b1e2ae86c6a31f029c0548476a31700647bc513ba89a196453f4f279e4e38b417682f704dd4106076812887c70f8c5655035855a01e25a6c409169a23627f9c041007e1e327b1c5550b1d34362068d0c806734640194f618d7e43b446c41d783ae1cca258c59f0c3a12c42734f29920e3b4e0f78c5483e306d40c481f09893179433587528e37422c3f241d38cba2b82099cae910522baa088c1110fb61d7c5858b3b19962cba088cb4116623aec43b40bd82223b4c3e5871b02662bc446080bd16922cfc52d8a1b15261e8c9dd834b18922a148fd8d1d0fee200479481d3102e208c41087ef052e507c7df81ab02f62e1a0e9cb13167e2c845a58651291a074c7084f2987860f1c9c94d0f9e524d92624c133017a04449dd8ed30e362bc43b691fb1a3a1fdc3508c4913da343c2aa94770ede4104954936f23613b4e0888133017a3b4c59f4f5b8d9a3e6a769cac715e223045a48b4b14b6286c549834b076a0fec1b580e301b6235c68e88010c0a40d47b4471b817a04445a4813315e22cfc38d826315ba0d444608b4b14b64e341fd836b222e2a1468e80db0c0a244445c471b8266044405e8b4b0cf64d6c3e8871a947b1afc35e8c9c8c6f1bdc33586368e372d245788add158e0ea45428b3f06a22e342178a1b152634741fd91fb176a0fe4400821b1eb63d82088c71b1da61f2c59e876d017a04cc5778b47103e3d8c89d918b147a396c4738d3711ca107458086cd2672463c3fb8c490ede0e3c8d8925b1fe652042ad811125c5463e1fd8de0a3172a3c52b8a1707320f0c58084231e8d28f67b18ed322760dcc38d8b3d017a2d1c40f813315de396c3b688e71a6e239420e8b010d9a29748c58a3d2a0e52028c5c55d189247248c3c69f031e))) (q (q (ReplayFast.packedGroup 6 0x342a111c15d02ce01e4111809485d3170c2cf872a850311c423982e903422eda12fc25f05521dbc3e782811cde02f43d18bbd2146205c7088531273a47ec35086950d3216c40a48edd10c63a6c73f83971f5248349c381890ce21d542dd86210ff22cec9ae925c8c432d04560908915f914c63d18bbd120a34bc8568621273a1a8429883fb03de37bc9ec4e7fa3f60fec6b793e71cfe0f627d4c66b0a5e453c9f98115079e13bc7d48048a14748dc47f4bbd977a2ba45768ab315d634bc40c87f919c62b7a3b7c7cb050239bc12f82a9017a4614851876f120a23e491bc41d18511dbe05e82a904be0a043e5876b0ede39bc8c2923721461054947945b1852107c9cc528f9c224a3c2d88edd10c6503418583050d320b949ee528f8d2a1a849ce52379cde428c47e8edd10c641bc1858305082a0fec17293dd0d2a0c5c9f9866d27b237bc90bcaff24034e4455550a3868e428c47e8edd20dd461647a88ff120a10748518c2986964e749478c28a1472bb457592d515bd3f962da85b1097e026278cc7f91cc1384604e809b10c534be482846e8d8f19b408c434795d22bb45708ae3185a2baa155c7450d290a0612f876d055202f43d182810f9e0aac3b5876f1e322164363834699a3255c0ee434790b2205c7088cd1057a3de41a38e95082a0b943f591850d2a485c34f86a1279206f41cb8d6f1a5e3f927bcc90522d1384600e92230166006400d92972b1e23047bc89b7007200944c783b523f643041b58f371002036c07194668f27427c3f386c30f2534bea169025295e235440088d91d264e4c1fd86471a5d280620e8ec68e9b101476342ab90ae156c8d093dd0d290a0605e8f1910b21dac84e87cb0552097c3b68a0119a201dc2f490a30a0e28e490b87eb05021a64ac98167120a0aaa140cf19017a1dac3d182a904be1f2c84e8859140233443b690a30a0e28e490b87eb102e1dbc350920111f224143a684150d220b940e4828101da50c404a810527a24d6c9c994b71c220fec57152178d3e505ca14520188aa3474a2e94b6a14755dc5fe90a3062e1a7c34a81bd230f1d145ff50a38c7e556c8514a01803a3a6c7e192230166563c500801900364cac460834b06d64a5c4db8039004a263c79b80db01c647ec3b18761100642ee4008b769e3302f43b5909d04be23fc3f687ef26de15542ae8297017a23fc20e90bb2aee505466881c30d323c6435080951a3a034457180d314c142ee7df9222a13b215c71e4cd1a7ba036434a479382ba1a5a12fc25f05521e4a47ec5b5246d1e4e737939d0d42532497995390d2a1fe491f4535819e334434f857f0d31097e3c9876d055202f43d1885710b223f43e5876f1f2a1b1c84e85090a6a2d4442c8857102e518469e918704be480435086950d321fac0b390baa4033a4c6b794af285a4ec446c88d5204a489416788011a3a34be6258a3315662b247f18f3721da34ba8c3c4631b024a4a29ac6750a691b1e363852f1f8606f40898117008a1a7c12f87eb042942768e48f639bda461a69ec01d268d34be84e893091fb1db43c980bd10ae216415487cf242e141c51c876b0f4617b440b9347296a4804a3088fd0d4228a497986950d323d8c26f87eb02ba059c3c78079012a08b4a1848fd8f462264a3093d3296e50b49d883f11d5623f49128d3d1a3a34ba912cf4b15d134be0178d6f11322b84aa18ac909861b5c1d0892d1a5d23f622a91ad050223f290bd217140237b434a8699037a55d2900c90f297e23e43509200a42f02f45009577230e140c90b94baa30f15748e49187244948fe29f8e6091131d8c5be4793817a0aa48bf87a311121f2c3c98e6f247e2ef2310c621167548fe1fd9444977b2ef45748aed10322baa3c9c8890f9602f4154917f247e23d447f890f08aa1e4a91fc55b0fea1fb414b87f7247e4f5c46a86a1292e54ec34b835102920f7a9ebc8b111822ba45598c732aa5222615488891cde1e8c91086a129924bcca9c86950ff2206429f811091131db415480bd25ae22242838a390ed623d447f936f121e11549a3534fa83250ac04b53478036006450293aa911302f447a8889121d4b5e2ad927d8ed61fb2730c75f1cc1188658e8b4115b2188456148899b5e2224abb84530a5e2802910cd1d27ae50b28d0c55b146945fe93e88fe8927124c46a50ada15a23e285dc215012942b618895770a5e2eac91b8fc29d830d449104e05a1b61bc2687c1b9038605125ccc8c111a92d5e9ae958715b128b62aa8b988557025420a82238446085414082aa93870ce424c48fd878612640db83909113114cabb8fc29103235c6be87db10322bb48e58afe855302f43e382a9167a2c4444086cd0e161bec58f93672159220605e88fd055222244e188811082201c51649c3855202f447e8d4d111302f4448888913864b5c516d17f269e1fbcaa782b528ad270e448872725ad23f61548b3d017a23f43e3870b0df64d9c58f86cd215a2c4247ec2a915de1f1c3e48ac5167a02f43d18b572a462c7c6a689c315b608dc5168b0111fa553ca8f881710825532516cadb145a2cf25abc2a915de02f44808903166a468458049c393863b04231954e9387118476042a98f921f1c72a886b017a343c4e186cd0e1e1c4438586fb16ae19cc85d92d70552204460d81632afa4d1c22e83e907e249640c981971c0a) (ReplayFast.packedGroup 6 0x1e9c20955b9972e1a6cad780b29abf019c7e18d5f22cd3df620288232ad643a4438886f10062004238872b170a405c7be4ee39dc61fd2adbd08d0571331e2718cc69257014c49584c8ab6b1fdc3fc8b31172e42749fb941eab671c44ad8c45f11f1075e0eb8b84a7ef117cad74b97a7ee05ac5cb55af82d253aca2bc09b0e2256aca2b55ad88ba117c05855ab8aba558a9fbc85905664fdc2ae87f4ab5323a4472841d102e3a0aad3c42907363d1aa60c55d056a0252a20c0ff2881523e481948f1a9a35ac91b959aa91f240c47c8d4d246d3f5e2ca8fd684bf097c3668b3d15de4b5c37e86f90df6553c5a580bd118e523ca60875f1686569469a8b46ab4b241c19b8807108a228aa60cb1f0df62d2c2f894c0a91f097c96b86fb15de1b345a58a9516013cfe42c8903066e201c79f948eab470f1c96f55a18af20eb281bcb03206e2aba6bdc8a91af6228a770c4531dc156765578ce515b9566e42788f6ab1718141b549d38032007400d89d2a943201c9b74d558b0e17aa5bcd1810f0a18a212fc223167a4b5ca50958b04be2d1c577875f168622b458f8b7916963554ac9c7f723f535561fd8a8f142e0d2c52b90e51aaa235c686911b10023ac25bccaef07f6567212fc75f1686564c5a58807120e2bbc1fd87630ec222b41a58b1f0be2295c5478a172b362ab47698b1104be19146758f5316f2472434c84d302921de410b836f01b624547cb931296f31a849ee860d1e420af45bc559f867208a4768559d920a2bbc46088d70fee427491b88f8ab370384849806b06dd566633881e50ead5286ac594a1160156562688078a9432cf43af8b4315de230452b8a8f142e52845a38d190ec61d845429594ab2f168c2cb887aab2b0fcc1a58be30d7a0eb2a50caef25ae201cac994a116950eb664e893116fa259406d836b06de0eb411055939202559aac5caef11820d2c79b8b1eaafb511c110499196fa25544c8957d0ade172c26446b781c61adc306558781c618327ebc02b1fad24be418892ea2f72a148bd492d8f5624b29b9c8df26e555b632e8ceea6573f0c995529988c24a62944c66925114a1e3db9286a017071c80553838f524e0a32dc5f30cb544461a79110a7af21ac9eb5329870203fc07e932885eb168c17a54dd8c8653727ebcea91fad41ce4629072806722ec01940c99e7603226aac8c71aa9420e055908287b723041ed517b918245eaa47c727291d45c60b59170a36b19848da4d5d808235725f2c64f17c952c673794b0a033191480c532b80ce4caa8cbc6eb232d016e46f805a8a0b02a42824d5189fa3542aa3c8bd25a954de2239536a6fb06f49be54278136509a94cc85d2531402e04d900a972b1fa45ca4de78e26379a921c237248508ee3b1823a8f271bf43c94fa38e1e3e8a98bc0772a8d4afe3af931697b323145ec5165a57e050232dc8bf22c901c632d8070a0d71a8c83552358e1648d2a0ec3b1080544462fb91109e5f096479753f790b255b27bcc7071ef14f5e3bd93d6a7931d8c9fb53658696507298ad3c923914c4e4609364a5e30f0c98950438cda410a925c70125e1192e325924a9f4b0ed47d24f2d84b23cb2732c3d11cc9442e38093148297027c0a545698ad2442a955c8df1cb523ce47992aaa28712ec8a1403585c600d2768c3c91da155f62f88ee50e561ccc36d81daaaef3f742644f1388423c4aabac0e30d6e2982ab5c0a7015211e2ab4c6db03a21cb211dc82304761e2a65ac823196a1e2aaafc82116c15576416823f26bd554e36c8db4aa87118c9115011946e404457a552398f2345c67a4727900e1c9a9bfd3f126fd0c6626a83189d6f193c9ae8b1d15564d2475b5521915638e42f34cc18bfa3302a8fc4e317f154362e6887ca9af0fcc1a59036a99b2304a5f54bb8ede23faa5bc019003a418c7d480750afe05b434c54b5a5e64e4aa57d467295e1b2aa33c58d28cd52be0cd81950945519e2c288aaa88b3d44574542b9b9a04f2959caf525662c6aa0bd49f169150361868260a7b32c845268aaea7af500440c8b44a79b006c9c2539d8b4a4e462bd85e8a71f15543608694a70f083c02353638be22ae29a7c6390c6a0c5c919528f964220a458d523f961a20a4589507b85b20b7c24f49dd91ea4a3c47c452f88c64b8483d425f8bc61b0471f4223817a1e8c154825f04462d1c5a1852f0f962c444ee8b4716861fe49d3923f11ea2ff4947c8fd1db948fe577890523962c028c3d4ab2466461a4eecb3d10321f3e7078b1e8a5f0aa412f8b4704462d0c3fc8aef11962cf405e87a30f9e2774297923f24671a54919869e93bb2d1c58f8b43167a2bbc46593630be2277496b43a781ee0e9c1c149dd9a5e4f3456d42e584520b92111c25f017a088c9478b7313ba2164aa78f7925af2cd435a93e2a51f097c35093e293bb097c11180bd25ae2774aa7845511fd277605e845311fd088e12f82a9017a4a3c42b88592a9e4d3c8e486990d2a059c0ae85550fce1fac4ee8079044e105411194cca6b70fd44609118a51f097c5808aef017a4d3c8e48b730d321a542aa91cb0fee4a3a9a7c25f0d422bbc5f18b00a68f03f41c0528fa82a4d3caa7523788a61154aa7518596764d7492e8b40a15b32a457e50a399f62a727d4c5b10ac139fe57e83a515ad2ef658c881916392ede79b8af48edf02749c7453189ca)) (q (ReplayFast.packedGroup 6 0x3df45998a1315160b9c1a7834d196e5324ab44f7d8e164d748824f138e163df4a308c771efa1b342f8946927b61e943d98a0b14962ce457d94a315d20fcc789834b1196535c45c87650ece42041b58f9b01b62df448a8961128e0884080841f22714f6e7be8c770e1617c4a3486cd16a22f9c7e2901722761b347cd82e72aea4f6c57e8b3915d60ec41f984e509c60d2ca6b8f1306d63b0406d8d62a7b71b347cd80ed0be219ec9ed875f113a13942719589045a2e94b4e8ac8a7b717c457d94a315d20fcc789834b2b12232ca6b836b09661d9c06d89151232251c4a881010352107cb434f7d98ee3df43d294f09efb1b343858b5118ee0b9c9ed8b3116362bf459c9575076217c45988a4f141e54e439595691efa25bc74053db8e164f6caa38af4a7b71c2c5a88c770d9a44ec22e8be71f8a3e6caa380ed15f6227427284e3045a2e941cb8acaa73303b4597944f09ca138c1168ba5072e2b4a92fc3152bf531de42e8c770e221c3c9048091121e497a952c81d211131de3858b510d9a19cc95293db04be5ad41a3918527325474b59957f07620fcc1a5944b06d631d468385cb01a6182430287310a4649740e5804b16322a9c63b8f16a8972c2c3af95828a1f2c3c2879636a7b74a944878e6f2b22062ca2592212ce2234c9de52a58e221c3c38586cd08ba5adc42e8e9b16a24a941cb93db28b703b478b52a5a54a516c1a493db0be253c4882951cad6f117448788f6ad6b5a3458587b116755ace5978b092a5a2c5ab58c89505fe1fbab57c12d14bd5a86b50869ead5b11841298396ad570f1c02a95d6ad530f2c0a056a788964942b52c09d0ab6418ab3bd67711fd5a8e114828cad4316b425e906c9c8b38440df88fe99730f24722416d80ea154404a816c85130a2465c569f87f62bb23f0c3fb15d11f7e3ef87e0839f073c740569d88c20e5a2b7c5750ade1caaa17c0570a6d4816902942ead37114c42c88faad334fdcaa75697a3921a5434c855502ba386ca0a56959b5e23d422a890ead27472434c8503037a2f32b41cb3b15d25a0c56a569192724432a37d46f07b95a3e59d8ae901665a0c7868ad4ad1b1e943d58b0ea6f34de459d4def87ea37bab45c4271741277648789dc9c470ce47114ce18b763382b44ce6f297d5a1e57d939715d159f63d2967c9cc711f483f469380ee391c38787112d0a1174a1b816b07d20f9c3498e6305710b8619d829505c22292b42c01b055e4dd41f3568394162a0c7dc8afaad034de459c567f893a51e4250567d8f622c2a952cb11163e2d0c5a38a6d16793fee385809f09fe52ec9528ffa8fbf22b43ef4e5d88aa028a448c8511cba1574280891301220c1c73e88910fdd3976b268e5d061239f2b3dc8ff2cf61184128924d0b5a1e6ab3dd16f08c959e642e92112cef23d4229890eaceb240cb2a516f90ba45bab39d1fb15cd59c65b6966fa3f62b7ab36c70f0e22028aae1d6332c6a0fbc1f381632b86391cb35c5e7114959a65a18b311a0e2c32b33c4f10a655996919856120da01d4906566391fe06fc836869f097a1e5aa5dc85b29755646230925e9ff7418c7fd9591278559860568396acbf118447f565d8e1e1c4400e565b803200740125659883a36fab2bc70f18115956229925eaca721548b756518a02584ab27d611097a584ab26c8550fe9592e0b4964988be58fab23c85d012e13c43cb564588ba4842b21d61d2c825884908801cac83216c27d87968d1f391c724868e983b0c1c60e563f813656dab1ecc6b003558ee16882b8ac7316cc2db8796ac6f2c749ae8624ab6f56dc1f75635860a0c043cc5633860e0c2c3cc563199c6462ab17cb2115ba217c55746498c923372405c2ad10161fbab16cb0f10362c32692c16b1a4a2e72b15c7951149391e03a8e46ac532be48ab8ad2ac4f156c4298bacab2316c42d68cd49a4b564469256259596588ea9d8c78ac43584c0488bab0f31587ea1b9170ac3b011c024879cac37007400d95daac33027c04e8ffb0d29585e3ce8797061e2192b0ad2bb1481584e3ce8e9b0f2d58462d885ad0f2d583e3cc85b50f3958360b481c326c1582eb049250a47f48fc585560980ee1b047d3560796762d04b02c75f0fb9580e00e801b003202c4012954713a958063d48ce2a9e353c459c55ff9f26133404c55fd8bba1be4454833d09064f743ac55fb852e0c4aafccde5183557de6758b86abeb0e5caf9c0ad07dd57c61a082d105b60f9aa17d42f00f157be04d809f06163a6c1f783e7051e058c9f555ed900e3202144cb9d055e0a941448096865f0cbca0d55eb855a427c3f955e98be22b3a8fcc34923f1579ea0088e6abcb2d3c23955abab5605a49e294eb012956ae04d809d2b55578e7688aaeabc303841b755df941e293c5438b86abbb163440a55db8092011431f55d9873e33eaab1c09d013605a404a9563057215fcaa255d7866a09341495437a86e0fb2aeac1171f850e6e1a48405073622e4ac588d8aba726bc2e755d18bea184cae7c0652b9b265c2644a9195f22a44552506d8d3e41b434c4f4388ae3d0a659c39b1965572e1148778ab93073434f55c78622219aae2c635062e1a52ae1c2e30835311e0878c46ab830b7ca4c55bf8ab61a72a2bd5af28ae4a5aadecd11126156be5cb801b26ea56ba8cfc07500e620524ecd19f13b156ee9f391a88827) (q (ReplayFast.packedGroup 6 0x27c090870ba422591442e830d0e16498a6b5c5f124b9090e46583a5083e0d446bb8381117203f407f87650ece24544b58b610486170c9524d638db624845b089972aee4f3c39282c91de91c3e27184e522722e94313470b80421e84347c4bd20c50486388870f0242006cb2e8019283e1c2c94b86cd1ad61a3c50288911abe3d2c91148918166006c00c898f007222440588a39004a0aa44818643131e00e46a98cd70e5616ec7608fd11ee62754a968d629d83210484a4d638c8617c48828d5306a615bc7534a398c8617c43d28d070c163f442b78cd71f363f146728f730e5a03fc272817d186208ec75348918166190c00d8019009226dc4c780390be2010c3068d532a5a3f147b9872b2ad213047e8856f13a613942dd85370f460aa40128ea7099208ec767468f82421c3c388801b2cba00640248067122628142878025108e59b2287c0190036552a0a9c03d1ac504862878b970e165184347850f02a60dcc5cb870b1122097c2348b5105ce1b3451c86b50be245544608cd71f8a3e6c80b913b0e5a2ba47b984e5034604846b14a3990b2390c5cb8b2f140e291c53f8ae716663f147cd84d509c603b4b568539147259cc9d88abd1002234c35f83b51ed1054e2878b970e161a3c5a8885905ce1c443668153162e2b8ca248acf1d823cfc58e4ec186a2230451f89ff1b2a2354542872b0e5a1fdc74087ef0862068414b83de82a7143c5cb870b1122097c3478b510d9a3b0423482e70d6a054c46091558d6a17c46ca8cd71f8a3e6c80b872b0e5a1654a9841538be228cc5748ac919ae3f147cd8ce50e5a139407f81529d83143c5cb870b1122097c5a882e70d9a2cbc5038a7f20fa2b4c573835118e717c445c87631f8a51047cd48918a1e224459a86b5172e4f8a448c50f0e162e5ca30850f0e162d4442c86cd112234fc7d648918be2143c34796750e162d4442c8b9705ce1c4438786cd1f8a3e6c80b84d51226584ca12822d060e1e8c3f787f7112259cc5ccc6b5173122465f38ae715da525c5648c73156654ac39580ff21da47cc740468f8a1e2e5c97a870b0a1e2e5c3478ae328922f8a347c6cd0e160b9c2878b9716a21a3c12f870f0e22455476083732a3a22447cd80ed2d5a11848e587f725b6226c1cb489195ce525c6748a6b1466512c2728cd71f3655a4448551d95d24bcc5f14ec1aa224bd443582e72a3a52d4a25804109ca138c5f3913b1d8154765738a3314d62ba4a4b944b09ca137c6a995690e5624842b795d2a2ab2d44173890f1e1a5a3ca2580412a221394271915525eb2be47a58adea2ab2f9c89d91551d833b0496fd53b17c545565f38ae715da525c8aa8d532ad21cac2b78e812a3a200ca95526187324b7c74a4a398be202d47b980970c1e130451c48919ee6358a347c70b16a21a3c287889109aa2e5c38586cd2895224642c87110e1e1c2c77e8e7111211a3e287870b10b21c44387890f1cfa0c34184962112261fd42ae92608a1f1a3c2878ecba91e4cfa287c50f0e162d4434784530d9a4bd458b8b1b2c8e213c48183370552228c45488bd0fee16ec76556478e16307497ac68f08a6591c42792f48327126c250925905c6064c20c4ecb91ae1cc41f88ecaac8f1c2c2878b510d1e114c17386cd29be2d04a648b3b2bf717c4ae1d10519ae560e1af90e0a9bf11a4a6f8a4f16622ce4a9c8cd71f363f14396812109ca068c0a954dfab061e94a6f55839f363f1489d939997ce468c9cc557f95da232c5ab450f8e161a3cb3a850f183b2c6c9ed8b1c8a1f1a3cb3a8c1d1cde143c5a18b47166a39de3fc8d9a8a1f1c2c5a8850f0e221c3c3668fc509aa1ef4b09450f8d1e59d438587110e1e1b342874c1d8d1e59d499f868f10ba59d43858b5108a61c4438786cd1f8a135473b850f0f7a591c60e879a8a1f2d447e284d50d26143c3d196128d272d04a9c96688a1f44ec2f890171f363f1434986b51aa63254287469389aa2f9c2f8885d05ce2ccc5848f7d192a33ac26d8df11f5a1e8455e86bf2a7608b41d480ff23e62e1a347c70b0d261a3ca88553183460484618551d8d6a4554ab48939080e3272347c68f0d2617c4a27d4b5289e535e5988f4b15d5513e737875f2af6513aa34d58915bd513eac48ae68d271a4c9bfcb43166a48165808c77917a1ad463c46938e161a4c5bbcb1b15ea51245bac8bd18f11a4e3668c7710d61c2c5a8868f0be21a4c28582e717ce3f147cd901722762ddc35a8d530e561cb42b785950b9e068c5ba4b778be22cbc5988b8915f2138c5b691051a1a1ffc3fe834f069a2dda635cb2f0f562c22349c70b0d1e2d4463b886b0d26097c737968918d654e497986b526fd1a4e347870b0d9a1a4ca98515daa5a2c42349cc770e162d44435869318d729dc63546938d9a1c2c347951d0d265aca635c9ff15ea51248ae469388ba1c2c3878507117a1ad46a988d909821a4c1f892048d1f1c2c5a88c770e221c3c36687bb18d6584c26a944f2c8e1a3ca25544f8e1e1c2c3888c770f76584c427962109aa2d4436695c328973f14a88468f804205ac3479436a7b7512464a4a818bee17d47758f3b1232266c54084e70b861cac16486b312612a062e58a810592327289cc5fd116e0e94b4593289efb1efc8b74c7798ee3c4e5a18b472a8e2c0263bc70b18ee2d443668f13163a2d0457f8b3b1f8a) (ReplayFast.packedGroup 6 0x39bc29a962318ee330a00bc01716ed4a460b4845f07d1005e00b8be795962b5ca9d8b74802f2d4400b824317ce2bec57e875f117a0d245db4be78be22f9c35a860d1f3e3a8e35a952297cf4a4459846db82d2117c9b04243802e02d4090824329761b6c42388ff08ca1eecb3146db95fe2d04a648b748487048436d884711fe1074905822d16a6090c45888bd06fe2b5a121c41d266e589200bcb510cf621ac75192f5002e42eca88824317ce2a1c57e8fb915ad4bd643587a529c1005e00b93db1635005e5a88ea310d6243ca708ba717ce4bd45438b312a722bf456b8e7f002e0a6cab4933f083a43bc8e39383104624f4aef84c51a22487a9c1ccc71fba56f490f533f824223e297acbe71032342c61691a309ca2e2457c95b51e07420c43b4ea390d61b6c7518ecf941e2a1c57e8ad71f722baa751d1a31ad7281c53f8ae715a63ee457c46db921e048460480b52b661b6a169c2d30571358e6b78f3699872cbc573875f1985232e3c8837f09c6344214dc4e51d9d090e43585f11ac61e949528a0b1506292c5748afb15aa532c4658351074a3cdc3b287670486021c14d905f21de0f7c07e8ea302ad358e5d38e631e06358c6b58ac89ac7206481285f10ebe2f04663889d185a2f9c11f8ba51ac63e6a781cbe7174e17c45418ae915f62b5412194cb074a022c7814e63965e1d7c73152eb9a4611c296fd02517ce21e443b90f11a454a465978b8915a644ee3af910d86923cda7d4c46326d24b849c24f95a386094478a92cd175d3c5612892ce802b010401e8015147d0d661ab83589e07232c8c7834b07e63c549cb93f92b120dac05c831d0eca1d9c5b14edd92722df407e90da8db7006400d80a32c86205c3de86da9d9f1b5c7e24e63962e2b9c5698cc38be256325d3c041007a351451f4a458f621ecc55b49dd88be4dd4b2d48898496583a36dc01b2a9e02c4a0f801d13a6594401285cb0f7e42248c540b5824202d459a86db08a6523c47f8b4710b2468c5a146db816a2c0459a86b502421b6c22e8be315dd1b6e47c88ff109e243a088c0211d9d02d636d8121174e02d442c81111ca25444a508dae8e371964573413986a20c32088c12125ea02d65d381210db6398c05a8e51109e597c6d7841d0222027c66194b504460c0c17381390e364b7c565471b816a2e9c09081110446213c36d8e631b5e0c0c728809f1986597c20e82e7296a04e47378351061a14d6abd8af8861b0fd494841399cde2b9c4f98a3314d6525c5758adf1592346446a875f074a321c3fb87fd0ffe229448f8935193a16ec4a589790e661cac0e881d91272040c415859b0e360e12088c1210db62e9c73180b5109e36bc186920a816b048404f8ba70db6398c04d96792cee088c4ee8edd1d3602d4974921520c6359c0888137813e5994b56809682233e5434786350cf214dc8d68056816b2e9c85d80b51e962cca05acba7024259e485d86db1cc627742349677013e205c66182e72d021e94812913b022202d429a8bcd09aa1e3c3c48c21221a00fc3b088888223048404f8ba70db6398cb3c809b2cee3a6c18290bb102e5a043d28edd20c6359c088906d148a3ea2088c12120c614fc4ee82231cde008c3478ecf179a18d433c8111026a04dc09c87f709320a4c7818778a27740945038ad316622a146f88c95252a4e0c1ff933ea1772b9c57591a315d9398e60e8e512a21330e320889927e618e42779664974f048422e92eb08ba2e5c36d809b013e048460e8daf11f23a6c185890f1cc6117436d8b97227630746d7881702424f1404d809f174e2a2c5298a1329922d0456c88bd0ebe0d2445c90e111aa34341f8840b0ffa5a1464e80971dd63b3cb468dbc974f2e9c090845d0db62e5c89d8c1d1b5e026c40b93c50f4a196481291a315ae1a4e3d28dbd2a72293c507812107420d247908693115a1d8468688d5223642ea349ca0f0f121e2c26a8bcd247603b43498b0d0702167c0d9946c974f44ec22e81212c8a2e5c1738a0714fe2e2459992a515a62cc45d3875f11f2330c4878469192a343488d9295267f1af45c1513b88ba0484b228b970db62c646d7884f29c13b3e277923a8db7048430a8ecf0db6097c5cb845d25d64cfa36dcecf024244ec36d884f1ca2597ca5a94410d6a5334a254de997c62bf46f48acaa89739444278adf18ee2bac403936f11fd51062f88ae715a62be41a8841f220a3e8459846db82424bd436d53999a8a1e1c1c146db82423b3c89d939905ce027cb3b88171dba1b6ca12cb331e962bb236dce6f0be218545a887a511f2243c23483d31662005c5758a8922aa3f7454286da87a71d7c8d187f9220a37c41e98ae6a733538497ac8592ced4b6e4e68838a277048422e92eb172e18547678b51227653843d294c92bf62d02952cb2f0f4a2cca89dcecf172e117430a8b5105ce53849529139227654e45a08afd25b622b446a88d922aa200440190ed0db71b6c36b95dea5b72e5c54385f1202e2f9c090845d05ce2f0496d8817198e30ac6b194dea5b7117447f513ba9c217c489d94c92b8544ee2f8875f178220646168d0b198e44ea89ccb89166656d45988ba7227258141f8829707cd4a96090845d08d24a4a89dc5f1202e2f9c8128d632732189a89ccb89166656d446b50fb845201e27b9c6291ed30dec3c64f3f8db643ea767c6150136))))) (q (q (q (ReplayFast.packedGroup 6 0x2bb4a4b8a9b15d21e948168ee49aff4fdc08686f3179a5a4c7b185029523090c4418121016a005c5cc93f721424c540e181bf179a1a6428186a10de635bca298a91297e22bc7724d6b8cc219645524d3d8cf24d3a441c243024202d400b8b9927ee37044288e11083a11540e181b9037e5a547a486390d3e1a6433c85550d9606644414d25849644fa441cfa328a208b489f46f3821a43aa121c121016a005c5cc8891175e36bc47c82430446218c44186f3022e2f3431c8d251bda34f4277852720da1de40b39387072d34f661185030cf21de401192490455349608b8bcd175e45d4a118fb30ef212f49c389e28de7005c09080b517322ebc6d788f90486218c48188911cde1bcc5eb81bd0d321a84a5f46f38242005c05a8b99175e23e46d7824310c6240c4488e6f102e1bcc27796650c7219bc6b794bf0d6a2a42379c4d5296a513c45986f32a81090e4488121002e02d45cc8baf04864a7485d8f4b1cde4a425d7c1c3037e5a845e64b998032586a448c017016a0484692961b02d2592c011906c8597005c09080b51a4a22446d78243059605a48368699004637b4ab1489188be4dd400e95da85973f0c5d78bcc802f005c44882cb166a097c5778d3d1c621fdc5cc4d3d802e224409082cb04be370420e885115de02d47088d6b15b62c041a88fa09323156c42b96a50d3e058473942cb8242005c44882cb10ae1a6c2ad91a10fea487400f96a48597224405a82cb13221144a308d3d0d6a3d2c9118d7f149a2a6a6bfc3c51afd34f6a0f93b12ce64fc44698c751b022a92660c15703fe0f724c8c121016a005c165889121424c549b4846300322814a8742cb9122518405a88910596264422a8d3c93232d4400b88910596048405a8d6b198240ac72e86b51a3a40ac2348ac915da36fc35a87a5146627cc4c84e5d8be2281c5238a7f20fa2b9c569941f254a2ccc1a8819f11721d843b18a3d085e208c76e4a3d950a28f48bd4cc1a44a2cba217c3511b7a331c6608edd16fa08fc21780fd070d35ae6e088511cb90b2e00b889116a202d409095111dc652d48508465033e35ac7a586b5083a52d44f98a3314d62b7c56483a51ade3e8c2028c79268e50746c5823f047a0b2c14d8f389ad735aca20884116653b8e00b889102423704771841d045a3e8a850c8ff214223e2815c90328b13e8e6b78b532c520dfc35a8acb17c62b22771cdc110a24c549314ecb95f632a45744e119b82214423180a29b1f08dc1394891802e02d4090889119872774b4c4891802e02d40908c1d11222774a2b4c1d86e6116c34d95ab1abd224600b81211122277642b8fa31ac9224660e845f0896107409080b5002e10c45a891670032007400d941f016656b44c78039136e28141d288910dae354c8778cc31aca277440b87a5238e4e0a661c45f089656b42f8860d0032006c00e89b710d63a8a516ca2d0d95307609093c5002e56ac05a843116a256e434d88ff11f2459c00e801b283e205c420898f00720094502890f0f4a11a44c8ccc71b7a2642218cdc110a2117c47a80a30ab6589c8d08ee287a7468c5a3401787a63b2c00b43d3802e04842188cc308de240c60e8d8f29c204842378903217617c422888ff102e0f4ca9c922087a739bc1e991849b1f005c6618431024211bc481845111fe38449e28d8f29c204849e280b511fe218c2f8822d102e44e435a8a6120562d043d2954d0f1657fc45694911b8d40aeac191049b1f114489b8d029987330ca3084311986363ca6b4e639da2083c1304d8f8be2398c35a90e10fc235bc8824cc3802e04842258cc325de3072661c12116a2005c2258cc31b1e4bbc8158b409b1f112c09092ef1665330e5a880170862112c2348cc30d6a21ac2f88d8f115a22c445e8c2114c2538400a829b1f3e2b5c07180db0f4a28e41d08f3f293a188c3c4878d104608f479c8803266f102c46e4d8f8d6a21ac2f88c2114c2468ca708d0d2236235400a8f9f01b62b5c1a48801117227f44984cc390d644e45974431802e02d40908b71086211bc8bf885b1986509405a8017086204842378b7122fe216c66193371b1d44ce25e92329b1f02d4090846f19862cc43fc967299870dcc6618d5e8863005c6c7933e87ff1fe41a885f11e6e235c3b2876707fe0ff464a86bd18ee10c4899533f9cde04845b89291266f1ad491052e587422b3a948cae716624b945994d8f8242005c5b88b511aca216c0908b71183a04842258b71016a363c35a902b25222d0297ac3a115b14a469b081690a1f0074287502b917a1ad42f8860d0056468c46a80151f3e2b641a48f2101c61ff43ff8f371bd324c43b2902a9b1f02d4090936d283d330e2288169252256dc12b847c98ef24c464e89191dba03f482f4b7782ae0f724c8d5751e42264466e4b71908e240c47a4017802e4dfa121c8ff11f2211c4874017848639bc00b944918f22bd229ac1010c5114be57e875f28d1005e2f88243289e090c7378017016a04842978b71108e23fc20e8463249a5904b4486a10d6a525c29a8af9157a0fd41dd88d70fee11c492b83151b1e1e5a5b8c90f181223e497084631f52143c35a941e8a5f1eec48794b1181223e435a852e8a6b23fc231967b16e1090e00b8373016a04848a5845b11f2243c426936d1abd005e12180172a2252d42f885352a7237a45754535aa22) (ReplayFast.packedGroup 6 0xa2409b90630d1e14fc6b3955b179a1a64906919f1502485c5764a81802e1bec1118e6f0ef253c410b8f1911050a2644083f7002e1becb2f830f0616453c482890120fe340c1f8839916e62a2c5a08aff14262aac45e82890ffa1ffc8da8a8096e7005c1fb88810df61184908965f102e0c2c83f83f1061e340c8a789050a622bf459c8aa90f4a25bca468aa915fa46d45438a0f0732235c4008a81926225941e78c7501c240f2448c34d04420dc2440c3f7002e241448088911cde2a0409c88811d9d04e657694430271220673787f92d061d7c00b8881296214fc35094aa950339bc04d809f002e1bec9088d51083a59945ff866d24da4e7c09c8a81150e2bac56b923d15f904e600b86fb15da2bfc09c8ad8950339bc3fc967091230fdc00b89051202026c37d845d2c8a4f146d788170d8e13544488a0f149e2a1c5a08afd16721e943c488ad116a1d843b18d1912de101463c95a116d9224600b8901120a1becb22809b07ee11749e286c709aa36bc40b889116762b643af87890f461eb4b468ac315fe11746d78305080a0d2463a8aab00aa57ba448c0170df6026c1fb845d278a1b1c26a9319002e240448286fb2c8a53c2363c0170df62f34363863487ef005c482890107ee224412f8e6f16e62a045078a4f150e2bac57e8b1b1afa2ce42f88c7906960ec475288d70af21afc1b58ff90ec21d8c5bf4b73a30a2bb2540c7f923f651746f84891802e1bec448965f061e0c2c40b846107ee2414480907f1a060e5c1f783f1073203b40a48163284e106c15e8a8116862cf45a38b01158a1fe4b004a8195022c7458c8ab90f4a4aca540c2e70c8e17c43148041189653c478b911109c62a045438b4123822b043d281a71fc632da540c8bd0a6244148708d0d15160d348594891802e2414480889116862d1c58087f915022a468e58aee950322445a18017120214c45a3489187ee005c48289010e4622444eec9dd13fe29dc5718b1d15ea3ee456749dd9cde5a0c4ee8acb15924f9c8e549dd8be2191c62589dd150e2d045758fb915f927763af91052afe29b41a887f90f4a206456f88771782420a448c0171202224458e85311635224600b89051202224456b8acb2a8e2b62448c017120224141fb86471122205c5a98015189617c417394f113ba2a1c5a08afd0f4a0d2489a91db2256331c6de896f01b6246463b8cb7127a20048e6900293bb53c44c8c5f1220d224622e8711802e1bec47f470b8be2191c79b87610ec631dc04494ec8513005c37d88d705122352298c0170df632546f882898d420fc414444e190ee14c484143f7802e026c04f86fb0e150f4e0f1956e8597114cacd42bb8e2235c2121c84f2af105b625e8500824300648369063003205b42b040b5900e1fba00bc243166a1ad49f18243166a02d40908017229630745a182bb109a0f4a15dc121016a005c60e889085530fdc4f14017848602d40908cc304862cd435a8b43117a005ca47930c802f090c00b81211aca0aa404e885b0b6216d49d3869f02d648ea154c1211aca02d41658862850b05a48364243802e02d40908243055223f46d784e122fe11444c8869304460a145e69235258a043c1c6854d0b4a155c9e18d3d13ba085415d82d1145b204c45249dd8eee0894a174285824223f46d7845113221a4c111809d016a13cc2d684f90b4e418c34a869f246637b46338161183622943bc8341050a09dc1c94693813a13fc7fd854d246913860908243002e0aa447e84e117c22dccb528161145913861548e6f0242005c12188fd11ea13844818daf083a30a485d42a98486005c09082a908b6452c9e29071109a16c42da86950d3e2f3431a86a10292058c076810f0c821b2c33c85670b12142c7c981fb13ba294c5098aab01c21834790869293bb07ec090914b102e02d460e94e115223b8c0208c21234644445548cf101c21a4e2fa8ea70c250aa6121812113ba090c00b81211502112c6d793c520e221342d886950d3e1a840b186cb0ace16247f281fb29c20aa45458b4114a62b64509875f117a43841a488b91a1a102c65d42a98552005c121809d02422a0422593c5247636bc42690710b621a5435086350c825384b468817204a2a4499a91a30d252a465c495b511a92a0600b812105522f340768243150236bc47c884d121d2a0620e948717cd0aa61218017016a048427985b50b5a13fc27c85a71b5e359434a869f08960aa46f68c6702c62a0460d8779114a08941a04a81816a048404c8b9d1bda0ae472491ae910742b457544e191fa1dbc6d7449795f62c2c2708abe8487005c05a81211732090c9fb888304462a04231811711f242845e686391afe34f42938391072e0f0c24b825d0392083c0ae909f0ef12a064418243024202d400b8b991afe35ac0908017048602d45cc93f7110635fc54884551b5e205c815819f0c2a3b74982923517ae15542ae80ed037a011434c81fb0d421b2c0b993b11cba34745404f398982184a540c0411f3e35bc4f98aed1592538c54d8ae926e2417c3d2840b1dca3c8c2cf8a809cbb347472e4edd802e048405a8b9904864fdc4418a9108aa40ac6d788171afe34f411184d51cba411476e4ee38f4a1e243c788b30ec21d8c01f860b005e3f747908ea69dbb13bc8ba86991f6601240de815d0aaa1f9c31c80790a4e089c3bc4e5d95ce)) (q (ReplayFast.packedGroup 6 0x36649644621802e0a2437d816b02d22e6431086c715ae16d42d68daf295610743a2863901da521a36dc08f002e241448081370db63a9445e82890292005c48086fb110639145cc88fd1b5e10744a1939715d9250e3fc91cb117a2a045744883917a0a2400b890512021bec3498b99175e06f40b38bcd2592366496a81388db7023c1448017120a240409b86fb02d605a45cc86210d8e16b4a5586a11986023c00b86fb026e0a240b48b9902d6188436385ad29561a845ba4621802e1bec4a1408f802e241448081370df61c8c46f867b0db639bc0478a0f150e2d045758b1b15fa35f47dc8ad714022ce468c8cbb147a2a144988b85129a26c44b289ad1d72164469e85cd11062b0431096591d8d220e57e8aeb0cf6098cabe88829d73218c96389d5803a006400d89d49403005c480890515fa2bac5078b41150e3ee456b8a0124d60eec7ca8ac094032bac5078017120a2bf44808b41150e35f473786fb0cf6235c7fc88011a3228f4498894d128225944418eb9288e216c1108a0111fd3ae66be8afd15d639bcb018883033e511c1a5836b1e0e518a047c6db002e2414480808f1cff2b8c57a8b1d07ea37c2047c6db011e39fa752caff0ff259ba73fc017120a240457f87f915be39bc86c4e5d8b9a21da6bfc31b1271023e36d81371afe0ec400b89010c8e2bb41fa935d1426294c5458e6f120a1c8c46f867b11ae1ff43ff8d19193a26c472e8e7f0b2235c40478b3b0ebe44142718358811f005c4808a1314a62a2c576885b1e2a023a73fc3f526ba284c5298a8b002e1bec7d488ff10c639fc047cac3069656241b580db011d39fe7ca92009cbb2bb456c957f28860d446c3c7d907ad35fe36d8bbd8ff239bc5b649a7a39a361c43b46db802e241409b86db134e2ef459c8afd07622c6c323801712022d043d2890515fa2a1c50785910df61c8c46f867b1afe22b4458868f1006200403788cf196a222c6ee8931193a2b5c4ca89b1229634f440b8d69998e1322445d12b15f91a3e4568b1b0f4a027400b86fb08d62b5c22d914b278a205c3c59601045a2b046818397078e046a235c8b1115a191c3d28a87149e283c2c8809d21ce11ac35086bf0d7a23446b4888b1bba1a3c0fd91c72732109c07e837d196e1e32235d0e7150e283c46e8409080e377487884c510fe11ac9944ddd950e293c5078c9d2bbe03fc8424d7f9636005c4808b410f4a241457e8a87149e283c37d8ff919762f9c56b914b0b62377463c4d3daa5a35948b54cbb900241825f3cd190c8e17c4498870b1a2222d42718f72977b269c36d8591002e24144808723117a2f9c32389ff16322ef457a8b1d0cba1e943fc8f0297cf22f44d3801712022f9c58c8a8116392f9e45e89a70db6164400b8905120219ec5f38aff15f629bc4fb87f90ebe1e9440c878909c632546f88e612c0a1afc35e854505823ae25f3c9a7002e2404aa38b3b0ebe284c5298a8b0e46241436d85910be222f404e81370df6237c33d8f371a3232ec6b4888b17ce07ec5ba8ad90d7a452c40b8d3d0ffe24c464e8995136235c426f84e3220535c6b1b86291acb06c43784d3d91ae581c1f8829720fd2f9e00b890113222cea4d3c6db026e269c42d809d0c8e197492b8b04934f1b6c42d80170df623fc20e914b0b2202744828901026e1c8c4d38a0f149e2a1c5a08ad716362bf473f85f121de495c5f38ceb16192f9e8e38b8512ae2f9a4d3c017120a240445e89a715ea4b5458e49a7802e241448089a719771a8465d4cc3992a2bfa65dcc9521c230a62028afe934f005c37d86db10b6452c4828b53026e1b6c04e8d69111607ec2f888bd10b6005c37d88ff083a452c2c8890512021c8c46f867b189600546148ad915162bfc4d38b4d01fe03f492b8b0f19d632ec2038fec997724c464e891913621bc47ec4c29826e312c04e8d69111607ec2f8885b002e1bec47f841d229624146f88c9521da1af4aa38a6f1596269c07f85f1117a446c1a48f370eca31da5f3d18f134e03fc07b8d2303ba11da4d3c6291f6a0e12298c3d1252e006400e801b1abe02c40598647004a26dc4c7803913aa1d7c3d28819117a1e247fc85308db7005c09b86fb0db6269a4eec6471635269e00b89051202580a4a1c45b229616c42da955b295514c63af878b09c613942f8955d0e1e14c4458921f084e250a298c8b91a2225d44d393fe87e70fcc78883ac87ef05a400b86fb26c104de00b86fb026e2dfc2988b7307ee277412f4b7f88c223e25b9cbfd062223d24eec3f71cde005c37d81370a62088c5bf89dd1682213c72888fb1afa0c0c5f349dd802e1bec09b83f70a62088c5bf8e6f18522dcc737872313ba213c47d8303114622a43fb85e519762bd48438ae2997732ec5659087159132ee2f8875f220a0d4457087ab09be3da48b54c2995d22cec4278e5111f62bec18183f517cf473c4514b7f826e005c37d87230a620fdc43589dd16e7114c47c4a818ff2005c37d8c9527d23982440cd6f220a37c41fd93568d1f1e946638dbd12de17c432388d710ee237445688b121e21afc5e0921f084e31da298c85d11e90fde09b80170df6117447c4137802e2404482813716862d1c58087f91522005c09b8901168e14c45a14289802e1bec34c96a10e8a18d209bc3f7002e2414480809b013e1bec440914f08c2597c908830f242a) (ReplayFast.packedGroup 6 0x15741408acb15920a247e1885917c6472c35087f70d3250640678a228513005c37d81bd26b61a62140c67b002e1bec480890500de03240d480ed05022b7c1a882891f8621646d7841d16a60e02144c0170df606f481142818cf6005c37d8901120a01bc06481a901da0e94140801712022414037867b0df603240d48ae91ade0e9400b86fb2466157407683810706107411682371b5e2acc42c87eb2446036408994312bb50a061a88cbe8353005c37d8bff179a19ac3a291c90a0503263e8872311be03245678acb15922b5451789ef14ce57a432388c107ea2a1451e8d191ade04864d88941129a22e43b0876316fa518c0d48f65029e3812064c12115ea2b7c5378a3713ee2bec2f8864711820d4445c8a85147a32ec3b0876316fa03f46a280c921b61b1a090c28111620d444f98a3314d62b8c0908ae885030e9414488c107ea107c5428d77197e2d341eb83d9040a02fc1404289874a1c8c46f89f3146629ac571935715d2048432387a5115a2f04144837f07024ca411f80ff09c62d647e2428995d21e949ab8ae30c8e29ac4f98a33024222b45e0872311be1074213842516b23e6c1be8dbf0f15059e2bb8579279d04de04780171202241403786fb1b821074428813702ce005c480890500de1bec6e0841d10a20a2456f966f0fee1fbc14b8fbe851335bc00b86fb1b8210744288fa1002e1bec1d28dc1083a0e040768bff0cda314c54d4137811e005c480890500de1bec6e0841d10a204dc0b3cacb159235bc7d04137802e023c482890100de1bec6e0841d262a21440b38adf16a604dc74641679ade0e9400b86fb1b824c5420e885106fe04de116926280df005c37d8b97086256bc9fb801d1f86006405980b122ce26dc4c78039004a01243d283a5179a4a5c2f88647024222b44588bc1026e200403788cf196a059c20e84270e222d8440b8993185635a20b3d32908e221c466341378f4a17c43238121115a2f0445883a5002e1c8c8738137083a109c3888939102e26ac43b8c2b21e2173209bd1bd06fe471c1c0823d01fe03f45b08f450d7a2e12090cff90511023e09b8121011e059c6a68b4682cf023c5a18121026e595c59e88190ebe1fe42494137811e005c4828b0116862404aa38b468243023c09b80170df6553c0908167175e2ff20b3c08f026e553c09095b304be023c09b954f024256cc5778e6f1686005c37d88f51ef2211c5808def168d04860478b43002e24045a387f9120a2c04548808f026e553c22f83f6811f005c37d808f02ce04841bd88fd11e90dee0b380170df6023c090965704461644737853116362bac59c837b1a5e2b5c34783510be22a1c5278a0f168222e451e8a8519761d843b18b7d01fa351406486c78f0a4c6c1c3453182ce005c37d808f0242595c11186c70d1e14c400b86fb0d8e34bc04781212cae2c640b3888116391b1e04781210a62059c6a68e7e8a63059c00b86fb011e0484b2b822306f614c4347c84d2bfa23ea298c08f02ce04841bd8e6f2cae14c43af80170df634bc6b14531a6f22ba21bdc167002e1bec047812111ea353429886a1296104860478137002e1bec0908bfd175e2e62090c1671cde023c09b80170242275457582bb1ef22b5c1a8868f15f9048609b801706f60ffc0b38017024204dc047837b08d639bc3638f79244602cc9c091668d8f2b7c57d93811595048609b808f06f611ac00b812107fd11ae00b86fb1a5e0aec05843ffa52e3de457a4121802e04dc37d808f11ea211c0b383ff1ef204821ffc6471cde2b7c57f8a6f146e27dc5658b5307fd0dee0b3808f026e005c37d837b08d60aeca5b88f488d739bc2358ae3159e0d44347c41f061b005c37d830c88d7005c37d88f908d239bc20e873b08d62b543af8d6288d7191c2f88469074a312c80b918f0d8e005c37d906d0d3212943508d11220a4e4a090c01d003604821bdc137011e059c00b86fb11f2107447a884706f60aec970936902410dee1bd8bbd15b10dee7378bbd15da2d5c1fa83511b0e472a0b3c08f026e005c37d95b30d26059c5fe88f517322eac9fa85b1179a19b4ae44167811e005c37d816706f6440457e437b82ce023c09b95b313aa595c59c8b1b002e1bec3498ad7074a35345a0837b100611ac7fc437b96722d043d28b1b0c8e0e942348591150e293c5078289115a22c43478801119e0dec65a84271116577a1bdd0ef06fe08fc6ee42898f4a0e9465d8be682cf059c09b808f0512005c37d837b1a9a440457f437b811e005c37d8167026e56cc88080b082cf04dc047828902ce005c37d86932b661c8c46f867b0db616446a68a8b14a6284c58e935d16762b6432391050ebe0e943638d1109c635c431489bb01fe0de4490882d06f51b6e45e80b3252e44ec6af46c7917a346431088d711aa101c35e89308c431ff43ff893086f7191c2f88d111196138c1bd8628892722f400b86fb09250a2633d80170e461becad981670c420a22349c45b11f1188600b86fb192a1a8447a8531802e1bec2d88694851321ac4318531089623ea0b3d5b3002e1becb2b88f511f2007400c801b102e211c2258025144a1fe4b1087a30f7e58c2047c137002e1bec4808905011e0a240a486db1682188457581671c8a2e6447e8daf083a4c4a0b3caeb15fa2a1c50780170df61a4c5cc8fb9175e06f40b38ad7179a))) (q (q (ReplayFast.packedGroup 6 0x2fea2c1c0fd174a1e3c3c688231dfd04262c185890eb1011608681092c7a011265fc633038a584a642d6392c26071431d4c7181be1832631d22d0f3930766208f49021a4a825f3c8b7076e0daa5e6d1c309fa09443df960f1e2a4854b0e8d992426575225dc5b50a750b5601a819b0b1212ec16a807893b3545c4ec4bbd802e2b4457b8b29164e21047214baf94f6005c5494ba9917e17cc4f888d50c160b3c0c18577193a01944e3835f17521c2c45c4ba98c1615dc7908b978df62df25bac8bf001a02e432d904d16e7166c2a34b57917e2a425a6c6d90d9e2a4656e801715a12a0645d8a258db234d2500cefd107e48643f649f9a49e3f0a4c9cb170d4e2c524a1c5f1162d23f679a801707fd23be7998e65284123b6568842915ed232eb1a8c62911708dc26e88210f1d220e12691ac91032c0c43a8adc8e8b2ea4a1088e68e772b7459f823723011c7e26c84dd16c51c6676c839307221c0c37f80908e231bfc93c470b8eca201237dc34d100a1b6e3b388b88d8f58442b0469b838a11aa347d59f2b29174e79a860e8a634e345a544cb9822470c2278baa87ef13c46d1410580aa0f241fb833f261e3b44033822900aa0cfc1e4930f1da2092c26581e318e20fdc03c8105270e13c426685370a620f4c25181c3032e04f2298c88d04b504161e480e50209132e03a85e109a2306cb15853687b7132c00e84ed07b5124e1e480551cc60a4a235c719002e1c7a232c1e91c4910c600b80bc885f0ffc7ce860c87ff17cc2f88b1487ef093c199829287e713d41edc5d30a6d0c665948b33004e2c72186c6a3053f1b3c14f42bb813e026c199829301221262082c10503c63722155c3b7069e321214fc6471b064c2439584c106310a262d585b70eb50a062f98b2c835318e40868b98829f10142348bcb298604e600b8ae4826f47ec572412191da23bc0e440cf9e6a3cfc59040c9834a068c1c0408f8cc62c3a037c64715e9005e047806f01920484577801710ae1bec47a8905061a2c02064c06f0192005c37d808f1a520fcc47a88f910b2553c22f825e819301bc00b80c9011e1bec06781390352097a067c06f002e03245778adb06a22414580841f05550326037808f172e5a62037c08f002e1bec0678ee9011e033c06480170df601bcab380170df65a6c7bc835880df023c06780c900de005c37d8f0d057623d4420835880df005c37d8d2900de0fccab38a8b14a6284c57f8b1d16762bb456c944311820d441d2828080df005c37d8b97183a559c03740c9811e033c33d80170df634a409b83f305120fdc06487d111ea23e477083ff1ef2205c20e93150be2191c9118019003602cc8b388c1136e263c01c87a506a222e43b08763150a28f465d8941085e2df4043814f053e0f6a1fbcf0d08d50fce00b86fb17fa2dcc5cc81c3037e0fca144c13708d2005c37d8d290cf6032478682bb051210c405943f397fe2f3434f866b062d04de43580170df62e5c60e806f2c125a9a067c08f002e240448280cf024204dc576830d15fd04de04780cf0ab6048400b83f30b22241439188df0cf604dc57a8adf14de27dc32383f715f628f44d88d3d15e6176471584d51a8a35947e243f7ab2638c21f9c0170df6461a09bc08f019e04dc186c3f323950aae460830c826f023c0678121002e1bec482813704460ec415588b116da0fce3fb909c8557023c00b80cf120a027c090809d0df61a6c232841d0ab610141b4836b25823b1c2389371042e034c0e58ab3062a0f1c14a828d00aa0e341559164826f027c090809d10ae1a6c232841d1c623c543fb91cb0e9a2aca090c55b10ae005c37d8bad29ea1a7c9d294c6819f005c4828901011e1bec0678137027206a40908b1d15da2cec57f83b106960fd44608a1314a62a2c46b8f370ec21d8c5f186bd06d20b341f94359803a4f32090c08f019e06a400b86fb06f604dc09c890507ee2bd456f8a6f146e27dc57d80b111821e949638817147a331c09088b506b1048600b88c1146e29bc3e8872311be19ec1fd8d0d024106a600b86fb06f604e40d4811717310fde00b86fb011e033c09b89050cf60a241fb843186960ec45d383f51182005c37d837b0fa21c8c46f867b17c62a1468c956b0d424724218819f024227fc51e894d12820dac1b480db288e055ca314121950a23042f8864718960482218ca85174e230400c801b252e263c2f886470243048451e43f7802e1bec1bd81390e4602cc58c85f10696067c5418a0b07ea230445c8a85197634645c2893112ae259476594a318a6080c11081dd04c651920b3d0f102ce21da144c37b02720dcc39189f3146629ac571935715d2488c32387a50512067c963881712de0ec487783f7116222d465d8bc118562e1469189ad2a190fde3d28647198e25bc911819f14d628cc4f990ef07ee22b45e092df1002233c97543f78c8e488c0cf8a6b146627cc46f8cbb117232743b189b116fa0fdc86d86f11e2d0fde05b91da86f72164b2f42898c8e1e945358a3313e6237c20e88ff102e2164911819f051222b45e0878b05ee27e2144c7a512de32ec68c8c9d170a25144d889ad0886022c18e8d3d2a1904e66e084611c2104de00b86fb172e3072067c017120a2404047806f026e033c57688c102710a065a68be319361af438540cf802e2404482806f0df619ec06481a92466) (ReplayFast.packedGroup 6 0x23a45fa88351b4a0ea411b93e1070a357c45a835506a63444ac281b1094e32dc490860b13761aac6df42198036007400c8fc300ce26fc44592a91176553c6948d7b11ca20d400d801d003226dc4c782191f360de46394219aa9e222c95488bb1a5206448c587ad1af6307c4728835003a006c00c89b7007210ec5b08237075236d44ea8d3506b2205c1e88ccf133a2524234898f252e37743c68c870c6e22dc79d85f50706139c081804d250e09cc10c85048c6f34a4aa7819123161eb444592a91176006c00e8019190e08dc3c688e5106a307c02489b7131e00e47e188b91a22136425384af13a6182c74c8a050c6e26f26eec98f007222cc45a87630ec2202c1c18919016e100430689bd0d42281437b8fa69af7333c00d801d003234a4aa7819123161eb444592a9117626dc4c7803911c606cc7f18d7b1b4a0ea411b8d5f19f235dc6c388b50ec224841c18919137602dc200860d1b7f1ad43774da5803a006c00c8fc300ce26fa6bdcd292a9e06448c587ad11164aa47f18ccf132a006c00e8019131e00e47e18067046a10e43c58a2311661d84657891913a20ed406d8f211ed6183c35e804d0991333e00d801d0032553c0c8918b0f5a222c95488bb08d226dc4c780391f86019c1da8d0d05ea0f446d28ccf11ca06cc6bd823508720bb43c58a2304de22cc657821f13a224c46d7c6bd19e135ee4c4893d087a08dc6c34ccf91164aa400d801d00320bd46d289b700723f0c0338833106a24f421d89bf9af6288a17ac8bb2a9e34340c8918b076a007400d8019136e00e44df958f00b6333c71682f511d1369644592a91176007400d8019136e00e471688e917ea20d4366893d0dda2e626c3cc1f1066167c3c74d7d916a0d341a78919191e24f441a878a9af711141cb4d5f916e22cc3d68cf911c64f825ddc8c91775222e00b8a7d0d5635ec00d801d0032005c53e8d292a9e06448c587ad13e210040c188bf0d562354167898f136e17cc3058577126a271464e8417129a24c44ca803907a2357c6dc84a91a22132488288051116151a6bdc01d0032006c9d54d77846e0ea43d6878b116a0e0c1bf81af0ec21e3c7f1892d01ee03f465b8b7d202a3daa6a6c7d7117106466a692a9002e29f40c880b11ae322fc6b2c6ab18f135360c880b1003a006c00c8fc300ce1ddc6a64d638af2478464e4d4daa9e0644058801b003a00644db898f00721e7e1d88f468eef107421494a886ef10741cb4191aa9e007400d801903220e843cf8a2283231ddc0c892a929b606449548377283e1b3436c8b9997324a5a3bbc1912552006c00e80190092019c40b877713aa20a440d80b306b21f0c3cd47778322007400c801b0eee26f402480671aca0d6419f8d63017a35326b2c1912552006c00e801922252f1647488c78d9a2e623cfc377283e0644954801d00360064a408445083a26fc4638bfa8eef0ddca0f8191255234a4234801d0036006401c88c50da62f64472841d05f652048b38349214e3bb436988c50d4e18767048f1f18621cb20c8c067002e29f41bb941f0036007400c8049032202cc489861d004a1a9c287461d867e2f1448187c3108e35ea0c8c61d13a6005c53e8377283e1f2c0c88eed13a106463bd8fc300ce42e48b3801714fa0ddca0f84692a9e007400d8019131e00e42498191067e4a5c01286a30d9e28e230ec01714fa0ddca0f954f0c964a5c3518b990d9a341c30e437786ee18761ac833f0f9235321bbc01d003600641bb80b30f7e58721bbc377252e007400d80190c3a442caed461d91760ddc94b861d13a6553c40f87b104c6007400d8019136e263c69a88e70d9a1074aa494810cda459c4e883ab1b7a32ec1a48dfd19f6446c494461d8036007400c804900863f0c033866b0c6e18f453e86cd22162efc46280b30b0634d401245838bca1f3429d4377aa9e34a400e801b003226dc021898f00723f0c03383772552005c85c8a7d22ce17e430e802521820e846b288b90eee02cc3b087630f3e160c10b89d31ae2274407b8e4d055618a482f86e5196d35c63388c569acb005c45f8a7c8f3f0ddc954861d1f86019c85c91670036006400e80252182005c53e85f90f3e2de645f88b88f3f553c1d08d290bf2007400d8019136e010c4c7803900ce1d842c189d30f960a441e489d101ee2de22c1cbb90f4a17e464484df1a5a1b942c1461d8f920cfc1bb92a9002e29f42fc8fc300ce42e48b389052a9e006c00e80190092010c149828f0792274407b861d13a634b43cf80b28c3b179429b877511550ddeaa78d29003a006c00c804300ce18744e9877701660ddc3d584df067e359414983c30792459c4e880f7290e369c471862a9acb1ddc3e483768eef006c00e80190092019c81f461d8036007400c80490086019c30e914506ed187619f85e50f9a0a3c3bb853686ef02cc00e801b0032009445d837713aa207c00e801b003234d447386cd0dc610744de948122ce2dbc6b24377aa9e1e9400e801b0032230c3af8cdb198a29c4534861d083a22e4a40837722cd35a619f87cd1b493596b0589be9ac71f0c86e4d4d803a006c00c804300ce0a4c147839907860f2410b916726a6274269ec8c50dc634d2694c01b003200743208e6b2a9e191c94b4cc3901e480a2fdc5fb0eca22e25fdc01d003600644748c0d0d9a576c94b4ba58cd6)) (q (ReplayFast.packedGroup 6 0xcdc9884f1988de3de478c4f3383de19c43ae42078ec622e4103878c98c7318c3cb41cf8e5a073c3954f198e0a00626b6ceef1e1a35b400c4f0785b20d02781c52526593bd63828ef49dff16dc2354ef58e0e0062774c1c500313b8e1e392ca9dbb210c42280189dab03647d94ecf803e334c8b085b510c906e60dc81b7072d3b2e3f785b10fe539064298e409d7310148ef4ea58786304a4c2c45713093a8e20e8d9c837f0fb41f381bf08cd3a3622f845d003139fe38a801885af0fa416b818f00f12e761a495d894331b7cb4840dfa3922e7404a40d78be6197c200860b19d6037c06b8a189cd70ad41f64e658e4e201caf6880b0fda1fbc00c932729822e740cc91709cc720d421a88e69c87241cab84e2ba4321fc270bc7611da9086622a8453043138461a38aee9c0b1c0c85e4def89fa377e31a86ff197f18ec65f86348ca7417458f8aad0ca62c426eec1b70ea9373e557881b155136fe3308aaa9ad735aca054da5a5461fb47ff854f003135ee3de8d29ac72584a693d2c3155a197c5884d2194b2235a688c1c523312fee22483e69757214c42a801894031aac58a489f88920062404c7992c1e21923a8c63f0c7213dc33c4501955e2b7459080f71f3509fe40d8b46812f1f0c19f828c812b025404b409992aa077a04bc099012e0062023c807107e1f0c13f8bc515ba2d2c8c48b03074a22840238b3710d62a4c3f68f911e923e34751888084ff011c48688070f860cfc13e8047178a2b7441f8b4b114a2eac116879709aa169c2f381051e922abc3278b21075603dc6e7427d907e202445281138af61fb2023c7c3107e2d2c13e8047022620242f188a482272d2c13e80470f862994403811283c3057434e4113907e22943a4873d0bba0064b4b8a00808f2f1456e89070f86227c44a833b066a011c3a08751022601e40f081eb00322abc6218e3116422cb42fc865501ee349c3144113866a1f0c41f90650f2e09fc3f6857d0aa6584429e80190a0206dc31c4047866a0cec41f8bfb00f2011c70b8018808f20fc3e18799013a0cec41f8bfb264e2cb403c8335062a2f1456e8b03074a1f0c125827f1d0a1fb4578857f0afa154c02381650f2e044c32087550a7a409c2804113808e0274688811301a2034c2004d1189aa2c8428085f90a7a19c4847862897f70cec3e1883f00ea34445fd87ec9a230cd400c8e3100ea1f0c500427d8f8620fc688833504fa00642ee909484fb20fc3e18799178a344419f833506761f0c125827d04fe2d2c56e8b03074a08b469087f71c36225c0f08d2921d22c8435090270eb134a656e88812302034c07680f7027a2aba690c83f0fda22842bd8bfb97f63bf2688c7c3107e377a667c807231130ee92c8449093d2fee06c921897d307bc3388cb8978b09445d5c7c320c92e663558b2c94831aac5954a239096212400c4a058eb21d5c2f2867693ab409c31f49d3878a0e44937841d2556239a4e8c4f51ce126fe2b88d56937b536c5a549bb893a128449d9478936f2414b2a434385a20d0a4c7c6551a41231e4238f489117240438088fa8b0719c402a858283eb2c0c00b8af68377015476c810f19ce06ec0fa47779e2a2f3412891c31756070c1c9450f8fae1a0a1d1c03d007e4604517437991ca0bec474419187922fa2059c64d0e5902c600c87051dd101262f986e31875010e56e9147159d00964388478803b118c00cc0430166007401c92a90032006c02480a3004a005c53e806712261aac28740a380724aa402180b3108e028a01cc1912316553c00d801d003226dc4c780391f86019c05883bb0eee3d1a058c8df0162010c059801b003a006402496150f764ee21bbc7ff081637821acc6bd063f1ff46ad40b191760c7c47286cd173222ec00d8019003a010c05980a3107e009488d8067063e38b47e180b105ea26fc21c88e5036610744db8039228e1bac4de8b6124a226dc4c785671a1a2e1218fc0430166006c00e80190092205c5204043803a006c00c8fc300ce0de4511837711164aa445d8042817b15bc305404391164aa447488e70746231c94b80430f023cda021c77b1116006400d801d2a9e4aa45e888e911ce2fd45fd83a3118e4a5c01889bd017a20d44db80390dda2d84a0f83590086263c18f89d30bca42443388f371a8a27443b1876101e2245218fc88b2552553c0c8918b043202c43d68d2911ce20d45fa801d0036006401c89b711d22f445fd88c7252e1bb4499895b1272263c31b83bb21de40640ee8c9d063e11da1d1c88b255223a43668b990036007400c954f0322462c3d68d2911164aa447383a30f0e22dc45a837917f6507c41a8bd106b22fd44748a690ef601244db8043131e00e401886ed1a8a26f45b08933018202f44b8894b191e040431b89d30bca14dc26093cf096e1af42a44637809a17421d1d54f116a06448c587ad11164aa43c6801d0032006c5fa88e9136e263c01c83a3252e138c3768d7c8747222c5e292a886f3553c0c8918b043202c41dd87ad1a52222c954801b003a006402489b7131e00e47e1823708520e8c1c290cb116222d445b8355186a361c473878d0d9a188c0d88835252e2d84499863d122a252c26c84a70206274c335941f0c163fac18f8ef48433222c95482f5199e006c00e80191a52553c0c8918b0f5a222c95488bb136e263c01c82191c5a) (q (ReplayFast.packedGroup 6 0x1efc2658bcc87fb1ad47724321aca64262068c01701a200543fb8e5b277d0ac669a86dd2042286210aca5d23ce02520b3d3dd1da90346158801701a2201c00a8e5b213e05cc3fb8215007e0ff40b389ff164229dc58f8b1915c61e9440f88e5239a32ec5428eb111cd059e3fb8807213e05cc00b801501a20ac410a803f07fa1c8c33d825f0be2396c3238c4b02ce2bc45d78b3f19762a1451e87a5170a26c44d684e9239a1bc40d8862922d60c82274cfc52a5a1394190c7871cb9059e62586470be200fc5f6816715d22a0c8108cbb150a300c7588d9082cf191c2f88bed189600fc3d2881f17a234d4812816710ee21e40d982f7127224f44d58c9d12da1734190892d09be081c12043fd9cb6284c5458b4916762bb458e8f5311ae0ff46ad8e630d7a13a464e4215802e201c00a8e5b0fee0854b4f88d689d33ac46c889388563203c9ee909f29561bdc00d86990aba05860b08094842b085400b80d1002a396c3fb87e111ad085600b80151cb6427c0b987f72b2627cc5358aef15e21e9440f88e511ae32ec43c878f1c5a0b1c8be907681b316543c7401b81a2203c9ee8015002e427c40688070fee52ac37b947301b21fa434c801b0312483c48582150dee1a64011801704aa073433695c50c6a1d542dd852d26fa0f249db9417056247ec57842b190c22acc574881f24d1095631c863f0cd6140a10ac2530ee60852068c0d10562156c3f384e9003609543b5879889d30ac440780d88563034400f880f27ba0054a5582b109d21fd42758793013a1be483147938046498a274c0d110a61e4c00d42b185625932068c80f27ba034404a91c92a7a1574b26876b2c65034600b880f27ba005484f81610d3251cc34e86cd0dee1bf43f380190ed6584c86b84d501a23c245a58aef122e2b6a068cb21159e245c571401597aa1b3484f8163002e203c00a86f727ba1bf437c801905661a742ae87e7286e2e4c4c2907507e202442748b4b16422b7451c809501a22f860768f9a94734ddc10b911689d32f5400a909f02c6203c9ee869d0d9a432a00ac0170fee005459a91a9169500564038bd5213e20343fb84e91712005c36680151472481c9c64a398d9a058c00b8b65240e51f200ac163002e05cc3fb801516ca4304adf86a11ab61014581401587e21fdc65681c7002a56fca1b8018802b071c1f886cd002e1a84a1b801917c2005445888d489d3427c0b1841d195a437200acb511ab62f3c00a8b49166e2b7459080cf1a0e101451c90a509d143763fb8b8991ae237435a8b88a1b353ac9538baca1971fa41f7841d240d43060b189850032387422c819b07de1fa40f04bd5a13e058c4078bd5002639aa5ead09f02c62f5440780df2182025401a81992c3d430606f855b217b1a7c0c7816b00f2152c04a50bb8be2191c5f650b98d7a101493b893922f225546b181dc885f19c43378b33085e2c72859c3b716da375475c50ad899a599a84ec1ef0ce21d5284cc01910a602ba388c66b0e21423e45b858d8cb2183216ec58d093a126c0ca82dd00f1418630a87230d9e41849a4506da60e096a274c64d1f8a360c059872b1fa2076c2ca8955133213a2217cb470c9a1c8c30a906d002e10ba836c72320da18545a3846916924d24843c64d06f245521d4c3a91aee490c84c80ff116622d47bb8f551c0624f2842c17f030e02ca38cc10f0e3141b645f922720c3005c594442f96522ccc3538a8b14a6284c5d4842ea0bb071cb104f41965e3d0459b504595a62d365a68acea07b13f43cb502d9f3a31e2811c803216940663899194a02f2964a5f4fed9fda2cc280ac85710b200627fdc15b07dd3fe63698db49fdb2aa47768b269fd7092c5df4fe595ca3bb454d4e5987220e3c72c801f04b93f760e291f09f6b027404d88689f672bdc2118ae49f532b0455b935515713e9e06880949f47115424f4fa1831e0fa27c9c30f0602228a65fc5b7197d3e065358a3301193d960f78907094516e61218f18820f041c2dc8abb1eca2acc7c08abc9ecb041c55e8e931d2a11141cc83b7152e3b0c55c864d0b722aec9378f6381da009a736c8a5092222822dcce95020e005c7a88ab31d2611141cc83b7152e3b0c55c8ac7157a28ac9a642d78b1a00d416b458b9dfe23da083ce9507323a4c1db83a11ec6241c5618905158e21845598f65152e07bc7b983f1081e49642088d8124de0e3c083858b02de16e46f88ac08b734f74a39838f00323a6c79e458b87de084c183825d2b6e540400c92a309f6153c2ea8da50b72162c7364f7389323da416883e69ed349c41c74f63952e07bc7b18f650942127416d9271071e3d962288445158e21845594f63952e07bc7b18f351ed200642ee8f65021e2ae47b9807700e60cf436484a30942005c01a841d158e3fd48254f73a7ba2aec7b9849d1f1b0fc44f84f73883a11440188ac69ecb2a5c0f78f630d423d9424e84451a3a2aca7b2ca9703de3cd47b480190bba3d8c01a8f65083a114423d8ac71fea4daa7b2c19b152e07bc7b284a09ed32a5c7b181ef089e042c24e84a103363d9616d8f689ec707bc79a8f630032113c085849d09420b6c7b286711caa04f40cb8f69a4de10627b2c1ef22c649ea7b1c1ef13d6298c2ee875d0eb219b436686f90e0a2ae49b18abb158e48a435586850d0623646ad803106f215b40d58d009e6b) (ReplayFast.packedGroup 6 0x3a441c1909901da2f5a71ac14f15de2a6c1d588e50d9a377e3a880ed23011d1627b8dde8e730e8457742f5a226407c71a8af105ea1d145718aef13e629ac5198d930c8e42ec68686a91dbe2bb439c85e5120e21ac4f98a6b146626ec7698f330dfa1a847828ae4a22738d457882f50e8a11a45718ae722171b64577901f210d38d617a8ae30a16359600b874f15c9302648289b718111d3e2fc8aef13e629ac519901f0c8e1aac886860d279e038c25689f111aa3c1420588012b9d1d161b98adf1ade407c63c86ab15ca005c5778adf074a0dcc57888ef1c6a1d1217acae3203e0bd456f874f15e2005c6b28ae48e9f2b7c0a78aef203e0ec435490bb068e1d3c80f8d190e4627cc5358a33085600cc20388d7217223623a7c9f314d628cc7a342f59592053c57182f5203e1d3c578910b0bca241c39c801303ce23a4366875aa2172bbc0a7901f15922b8c8608ab30e9e2bc485d87230a1627cc5358a3315da32ec3d98d0d2236019464e89af0b9a3acc49c86ed1f36432e0d788e88e9f241486547398bca241c4658a23015d0bd60a78ae30c8219c49ab8ac9221643045778a9b01c218343558ae5002e2bc484984c10d42015c80f9113083a004c39c874f0d3214dc0568d99281e0bd2889ce2d11d2205c36690d70f321e5c92b869904ae13c4a14510b829e19c454d8aef15be407c84984c12165441e0e1811aa207083c11550ed95922b7c4779156a1d72b2438c814ea1cf2b843258ae2a1bb07bc1e284a098133bd46048f792445432eac88ef51812550c47c501f9cb6005c52c41398dba1b4409c8af0834327cc2f986a30c1a22fc46c81830c1623542bb8a6b059e32744a68685017205540d0872c96eb17cc45f86850d062dd40aa80890a8d31c622883c309352dfe35f8c7093772bbc54d83ab0c2a4f541b989f314d628cc6b786a926e23e6c205840d0dda1bac5c2911c85eb26ec91181e7039250a425e82f4937716b417ac6950d4233c2009c8df1cb62bbc85d82f511be396c058846914d628cc6198d0d00250bd657781af0dda3e6a009c41d11be396c57780b1029e0de417682f305f61b343718ae505ea0e64a7181ef093a12844dd82db00250bd646f8e5b06f21b8c57286cd05ce2bbc35488df1cb602c40a78723159227cc5358b7f15da446c03289af1b221fdc3fc8aeb05ea1a8446c8a4d07e2407c54d42f5a71e237c34c94732a2e0bd4a149415037a36644334d9190f221ec3d885cc96ff2b2457786a911be396c2f880b10c2a053c4f98a6b146621ac1de893100ca271c5bf86a10d2a1a6429f8d910fbe2bac39382f528063d366c08a049b23234c37d88050fca22d43b28f4d06d52dfe35486470be223643068d5b1e420d7c37d88050bf62462354c6bd279e15dc6ad43bd857a0ddc575872702ce0bd2058caef029e1c8c4f98a6b14662b7c0588af107621aa420288d718f21afc85d83bd0f3d2a3668c8359193a00cc88a88e68d5302c472d446395e227cc5358a331cb631e43cf8e4f1a323d4c1dec347085642e21a3c42d1b2107e6413842b11cd02c65778ac90162027c04d846116fe48e43668be081632bbc56f824315da005c5728615029e2b244f98a6b14663bd447c88f5083a02c423192230b2230242d5834729621a843ac8753039619c40fc8a9b02e60ef43548477151a348a121c14f1592090c77a88f911ea118c4269222829f053c5774f63969e076a71ec6df169e1cb25cbc6df236d053e5738ac9172e053c71e8f2f823e196435a94e301c2183445b8fe50c263cbc67d84310982375271ec14f0cb21ad407087bf0c1a4304a5c8be6829f1ad40a78adf256e196454d86b5029e2b7c7b18af11b023cbc3fb8a33269a2b8c924810f083a11344e98bd905ea205c0998e3d15c943062658c8a972f2acc1da8b9715913cbe6ad8793002e2bc2782cba908012e5e573865915661ad45358a33029e2b7c5cb88af116e17cc9ab93bf1c122b943fb8f051536038467d86130aee325a782c01715e20f146c0810f13a60e4c40b8f2f226204cc10987ee972f196435a814f15be3c841fe860d0c162a6c7b18af1298a46a42bb8367172e196435a814f15be3d8c57887b31e093d8e1e2801708a22b9476183911ec62b8a782c6b5029e2b7c1e28a3323524d34571810f13a60e4c4388f04972f1ad430586b713e629ac5198ba915ca005c5788e5b298a46a4205835f193a24d445c89c5095a2e5a83ac3c70cde06ea831c34f01b60db2810cef511f1402626486109bbf19ac6ef45138cda3b62286c50d0a26182a639c64718e50ac645d82b09eef22d47bb49d9802e27625bdc01716f53ae635a88dc9c8b07047224c0b86e6302a613c3af1d71190e3318c268537190c14d4b53a4c22d4a78cc851015d3b5618296b09d630594b1f4e63802e4c720b5c8510fd9057e0e2960c812b057c04a416582ca025208ac11501290396072809481cf05ac04a40218042039a074c02101d105be010816e82e300840b8401f803e05ba08cc01f0231046e00f811a9cbb27c45514c4b8d562aea5eac6ab15ed2d763309008950b0894145828d0f96016252ec09f013611ac1bd4a39920a28667868f18935701545ae492d81fe3e6a48bc5f315ed1fa615983128a13008c28447e781a603b40a147e182b653aa058cf0d08c602c23c9ca5911a91dae35a8b3689d3))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b8c30280db002e2bc435e901f0e322bbc0098ae10cba27cc5358a330fee0ef44988935129227144e9891903f61bec3fc8aeb28e6545c76680b093a7135c82c9079020102c64f9871914d624d44e287f706e61f44402886b13a6488c6c0890b0161274e9b795a3072e503ca3d43bd8fee005c57882bd10060ddc5768aeb077a51cca8b884502ce52843f79419060e3b341cb474f8d42525c3558ae501f6038454d85bd15c6005c57886bd203e1c6457789f314d628cc5648d6f074242ec85390cf16c22e142058e0b11ad16f600994ab0dee453c336869917fe571431a81bd1aa216b491196652936034442a941881f71aac572801715e21af435a94970d42407c38c8aef002627cc5358a330b7a03ec5648d6f0e9e0e84ad3840b297224c448f8b8512ca256c5eb836d214e433c5b0859121762b8ca5586f70d32274c0e6920d03de19b403a87570eaa241c2f449d380262fcc29f821715de2b8432e8bff0cda2a6c62f8ab304421ce410181ff0ef21f8c0688aea81f716f43558ae5002e2bc435e86b5292e1a8480f871915de004c570865d13e629ac5198b6d1bc22b7c2058931193a247c4a6895b17ae2ea45598fa518be3bac54d860f229e28642618ae30ef624641a788b90ed2301407680fb222a274a602cf9b22221bb40ac4ba9802e2bc40098ae115de0f0c39c90c115d21eac5d4838f0722479c116824d01da3314575916b01a251cca8b8ae3231a488a5ebcb4f03bd2ea600b8af1083a006c534947315d5286657486ab15ca005c5789497203e2bbc0098ae10cba29ac519914f15c6560485d8d2d0dda03b449c883513a516f63558ae515de004c570865d0fee234c2de85f7069e183c1b7836b0982085c1da89bb8ef21e0e55987398f7e10c22dec8d30e9e1fdca4b871915de004c570865d13e629ac51985bd15d61fe43108aed0e720dac45b834d0c1e130c48c473995de0ed41d894e315662b7c3e48907067e07bc6c08e3925e2488a2dec7f70d562b94350951711a61af4a4b901f0e32004c57089f314d628cc39c84c30c061d3c2de8783126224641a688b904060dba3c1c7f7057a200c166816715da0dc476e93bb07321fbc766921d072116f638c8aef13e629ac5198a9b29c64dc42de8d628e9f2bbc5648d6f28651ce6577801315c219745e1860f153622dc9ab914f06d60e845644719a03e3432294c66d16b5118e3288ae287570e841a490a68737240c42088f711ea1fb42d7821885eb1f0c19f9189114a241c7c8424388521e7a00dc44d089e488a009c01300361ef4574401b8026006c3e58ab28037004c3e3801a82731ba421688e88037006c1b9814f203e1c8c0098aef0ef610c4572850b1ae22b7c35585f319e2488454d8671066a28e41d5401b80261e8c57783b50ef610c4572850b159235bc11b8b8d230206bc3e38d7114b21d3c2948ae302722bc2009d01f1a1a0e6c28582f515d2006c80f872304860eac571846315be241c9ab8af10e322bbc32388e911ca1894009878122191c6617a8ae900362b8c80f839b04862bc4285872307561c642318adf120e4d5c5778f530bca27cc5358a330d9a1b8c3768ae51f0224e44c68ed3153626ec67886a9087a1a8464e8a691c5a390c15e8aeb102e4c9a231caef0762118a38cc83511ce10e4009842b120e2b7a1d5caf115c62bbc4f98a6b14662bb43d2881f1ea634d4376911b1a1a32ec8e942438736407c00d8ae30a16005c572874f1592090c3558c7915be241450c922084872404121439ba03e006c571850b029e0e6c6b28af087372b9c0a78c372215006e17a861502722bc400d814f0e720e6c234814f06e62bbc57389f314d628cc38d8d6f203e525c8d48f2f1e42343446c8e011e3e102c1d584391a3e30c48a843ab9d3e38b21cdc01b04a72b7c80f949718f1006e17a8ae90272407c00d825315e22b7c1b990ed0f060e6a129c01b0e720dcc335901f05ea2ba409c8af108d235bc12990a70a52241c1d545299a1a0dcc57489f314d628cc5769439103e479488d8cbb11ce2e1476f8a211b0e21f411b8b828757006c39c82f515d204e45788aef0cd617941d586391da61d6c0768a9b0396411a1d5c6cd0dfe1c0c6da92232b4a2baa129caef0f4a1eb45768ab3120e179419f88ab0fee306c6ad81ed0d42458a0c1c1ef120e064200dc66b15de006c1cc90eb29c5006e564866b03060cd454d82f515d22bbc33080e108022b94a7386f717fe135427984ef022e0454b32922304a6499400d94832b4a1fbc10b8aed102e33ec3d28d4a866b0f1438c41838cd6407c17a813903062bb456f83350dee35c457243358cd6407c17a8ae902722bc45778edb0c6a18e476c84d509de045c54d81152446094c1d587ad1566089419a828f0a5242ca1d5ca7115d6520c76e87732831060e5788adf15d22bbc3d2881f11ca1b3431a8ed909aa2a6c3c488b518a504e61d581390e0218d431c8fcd120a005c57294b913e104e61d5801715ca053c39c8aef0e362b9c0a785f30d4e407c1b989f314d628cc3068ba9034232ec6e18bcb0d9a04e436a82cf030618e45c280ed16c235bc82f43ab802e2b94320866b0cde2b9c54d86a319190bd617a874515ce2dac33783ab15e2005c7f24b6b980a13dc65f8b6a87570bd43a2814f180a13dc3ce830f045a205c577866f15360eac71a88b11cde) (ReplayFast.packedGroup 6 0x196423484c90bea183406994dd0e5a344c59081cb1d3a19bc77381a5290e2b725b1c65901c218340bf95d093cb1b3459b86590ed6200c3fc88010fee2a4c50d8aaf11ba32744a6841722fe34744f28b6316d200642ad89ed27f6460c85e4b69888e50f42aa925096c72cb4914828108021b446dc860b0952151a4f2c6cd08921bccad58e8e91bb19640bfcd0d115e1ada0bec2ef27362d245c4880310021fdc3b58b3716962c4c2e5866308d22a4c50d8d070e661b340d3817d11b20fc40bf8c9d123e26c44ad81db023e19e48bf8ee51dda29349ec949905021bd431c859102be00620bec8af034e11a45498a1b0c1a05f448f895b01c2076a177cb8916962d2459b8a931436296c73d876b0cb2237458987b10b96341c75c887f058e23545b191cd0e6622bc17781a702fe57da46ecdc311aa237459688af1cb64d0c1f880d129323b945579195003227942ad8b690d3e460c073519582be078c0b484491c3a072273dc76b09822d2c59b88d5115e19643054b89960639ec5c4512b8cb22cda73dce7b0fee2c4c5818b4b166e1dac8959193232a085c67a519596061de4260840500c5464e3de8430a2571dac581922918f139ee5818b4923261fdc4008b4b1cf6085c3b58cf49cf72d2c59b8663080a39ec1d88a931436296c3b5806319ea44ac79084c109861de47b38739158d464e5818b89a3962bc42028b88a317259c110512b81c6423c8955187923e24c44a98919095236e273dd2291cf623620f0c19b032e07842ae8fa6a30b5344a598390a2ff34745784d658ffa35928bdc6ab164d45e62ef84d10a7945d64c28459003145c60f38c3aa2cf1fbc3f985b10abd332e1f3845908ae00625b1cb4919962cda07ac0f501e22d8a8b2c09f013611acb22479b8b661e6a6d4c7f91b5142c647b90b111e945864a981550d114556594881b164d45163538af6a2734f5c59f513787f647e25cfcb9f286e1a6434e85af00312e7e0b48b9ea267027ca744ff188163fc48404c6f8f8a31ba7b4c451078a07bc86e849d05b63da282bc9052caa408209cc1391272445482b513190ee21fc16282ef1705447636786d903e9442e00b8b029fcb23149334c6d89be2bca620d6332242229248ec6a71239231e27b87bd0f3a318c1098c4118da401c31f81cd0232070c7f288c725253f967a883ef002531b662087bd0f3a318c1098c6d07aa58e46bd8c0520ba1c0c0e08f5107de3f945734c41988219bc8855113988219bc27b910b9bf21ef408686350b6e4aea876c8f511ee11741ea50eb9dea56c400c50b38d6224c2842c8232abd41e63558ad0a08f0c449f64fcd91ee23d422e8ef49f4723d4abc8ef49f0357cc91c4f2f99062a9a76fd0d70b79035e35580d69daf03845514e9f9c0224ba25dc4bb10d13a463558f049cff13cc29d4dff885a37fa737c6a10ea9397e3818e5e85f31e3417c87889c6b10b4af24cf38cde0154b558cf303c63b64743801881831b3c35388d9059e03021eac7131cfd030632685f90c4e42140598f9f11721a140d180c1193a0f549764e0b920e0cfc6a54d658ffe36d4534907714e1352e2f2919299ab1ac47034cbf8be633c2143c5dd050d31ee4808d75186f3bd447a4c0983ce241c44785e31875275666a903d022a1e6c12c89d4850f240c1434c058e1a1c2400c46db914638e443440a1920e288c05086da9753241c37f87030db7288c00c833711450d4e1a986da94330f1c95a49d38c7618d40868d28808b13f427f80449377288c4524963867e22923c1c67122c51d3e376919c8e33113422780188cb70cf403c45bd9dea23ea25ec903108e46ea1dec3bd037a007a1ded49b037a05ba19ac90518f5075e0f38fa2829f4c7ca028ef481f7208443781d71fbd02c660f883312c5006e76b838e8027407c38c8aef00262b8432e89f314d628cc058801b159235bc1d08f2111b2235420587f701f6053c675860b117224c464e89350986252448c894d138a1bec3b382090ec62bac1bf838315d206bc0818155066a2bc400b816b15ca14fc32d4335a1763b7a0a7c0b100362b24577801315c219741d0901f11aa1fdc07d8a9b11b2102c7908d6f18f21c6451985f30bea4d5c572801715e2429c867814f100215cc1ac8aed15d60cd457387331e3e30c219ac6f70cda2ffc31a810d246612f49dd9506829f005c5788a9b0e322bbc0098ae10cba27cc5358a331262347c48c8ae703f61bdc3368bff0c6a44cca8340fb8e322bbc0098ae10cba29ac51980e1173a184c200860d042e13042638ae50ef2325c3c1401b8162407c38c8aef00262b8432e89f314d628cc79088d50fee006c54d94e301c218343098401116e17d426084c715ca33ec10b8f671375006e1b9814f203e02c463c8adf00362b8c33683348037407c577801315c219740588c7915be0f146c088d50fee23642058f2106e6053c38c89f314d628cc2f88cd719ba33ac1af84c31262327479b8919129a105c3b1876715d22bac6048af12176151c6dc8ae51c62006ca6892228163407c38c8aef00262b8432e89f314d628cc35094970d561af4572801715e203ec06980e101b6181454d85bd15c61d3c1b980b11bc2102ca5c835f12622ea40f783c51e6e252472a89d3027a246407681fb0ece3e6c7668aeb0d9a4722058c74f06e61a84a4b86ab15ca03ec0708a9b0b7a)) (q (ReplayFast.packedGroup 6 0x34b472a8d2a819b005c06686a102be088c2188b452686087410642238d42005c8bf421d844608740afc277002e2d2c11180cd0d422cdc0be827b002e19648bf801702be23641f8829a82bf005c45793430c1657b439384c125521de422c95ab02be456c13c839684ef005c5a580cd0d4209dc0be8487115e396c9a195ed0e4e4aa422c81692b5653ac366868d180a398c34d8b212682183478484c101a6135425f8fa6890f005c13b8b3702fa033435088d907e252b414dcb9b2bda1c9c95484590ed509de00b86a104ee005c14d8af11cb60fec88c429b802e4f7411180cd053610c636193dd2bd60ab4348855b22ea0fba14dc6a1168a4d0c1069573120e0cf4222840f20a1088e00b80cd0d4210c43dd8b4902fa4f743618c95090e45fc5a295eb055a38c47ff8691003211641f740cd847210c4066421d8d42005c3a19572841b32545a440cd802e08e435080cd169205f49ee86c3192a121c8bf8b452bd60ab4348855b0fde571c84640cd802e2d2c00b80cd0e862cdc2348add069208e459f86a11436296c33d8baf0cb23d2c7908af102fe121c11195ed0e4e00640cf84492b561b343468c050e561cb428087f3164223f49a090f1023e0a5c14d8c891e123f447538e9d1742357410e820c8e871a8400b93dd0d82241c19e8813114622ac71c874b22fe3024a0d8018819b005c56e834910d60334350867b175e2c0c2028b4b18a623cc5578b3727ba204c68282170ef213049e78b210dee19b431a8bff0972541c08693bb2686236211cc017019a1a8433d8baf04722d2c3a18b37171221ac479cb0311021964a914743802e2b7411c867b175e296c50d86a1019a2c0c5a593dd057a23cc56389631626464c2028743118e2c849e78c7909823b246c54963880a0d2432e8c7923b6445c45780e3043633ac69d84c3075923ce00b823916062b745a5834918a62abc36093dd0d421efc11487430ef213049e78b210e8a19b46f784d28e87005c11c8b030d4203449a18c78890f005c13b4239802e08e45578add069203343508b4b0cc203842438b4902fa4f7463a860d07e20fec4578af1192a235467d8b63168a1fdc10b8e3129160062243c01716962abc1a486a116d6121c9ee890711e60cf440988ab158e352c3a182290ef2319c6f793d8890f005c5a58349166e088c7a58c7515e20fc44cc4239802e2b741a486a104722b1c5a5848716d623cca56822301a220fc732868d0fd923ce00b80cd0d42286c52d867b175e4f7448382bd067a204c45188ab014220fc60485e5168a4d0c5788b1307f6197479088db176a3c444f287fd192d121e00b86a1169205f49ee917f192a103c5a2919501a238c416acfff003109de3fb80d12686235211cc7bf0792005c3508239169205f49ee83390452567cb51824f192a2d140688e310ef200648bf8c6705aa465211cc7bf07921a8400b8047067e088c9ee890703de08a440984a10ef24f2c6f64223802e4d0c5a28b371e962bc411c83f121c1033600b80cd0a6103aea3e8b4a819b033413b81990732005c8e88dcd01d62d2c479947d21561c62066c2770332005c1cc91d101d62d2ca3e8719002e39ec78a8b4b28fa0e6413b819923a203ac11180cc81d703ac0748ecd0721088e00b8e7b086209dc0cc86f90b52088c60d89628447005c0be40cd84ee027422280cd002e39ec78a819907321a7c111857f0ab616942d68079067208a4b51838d0c7e28b45a583b72bc64f0213bc0171cf60e645a5873928fa4e341db8aaf1b0209ec243833f1bda09dc45285850d96066c0ca818f09321c642d285a90d3d09de00b8b4b28fa39ec243833f07321ce49c683b7155e360413d8ded295e2cdc76e934304ee11f4634839304721c6447985b1246509de00b8e7b0e7209ec1cc8b4b076e2abca3e938d1b02121c6f68de90ef2089474d85b70b6216d434f8b6702c2526c13b83909bdb0cfc9ee89072d46462471c8e9a890f09ec00b8b4b076e2abc9c6947d1cf61ce41cc817d27ba37b4ae5427b802e1fdc06893430d42235213bc0171cf60e64114827704f64f7403c813d02fa121ca334e7b9ebe2b1a6f6c76d09821a8400b8de9229e4f3c5904de98b12130400b817d0d960cfc0cd819509321c649a0810f19e61c2477b8c669737005c9a18723047205f25b5c7bb086108e600b8b4b0cb221ac0bf801716961ad432c8c7916062d1450d8a5b0cf62ebc79088d511b21ffc41d89e5047223f41cc938d076e44bc557483b86be423a11cc01716962d1435a88d50ffe286c33d8baf0ffa32744e484171282196463c8b031e421c8c52d89e5116623f42fa8eeb03f608e4a1b844702c6039c1f38297060e0a9403c84cf0aa212fc26a84ef09fa2c4c59f87ab27921e34563823d18d22b7211cc1fb16c6005c5a283d10cf6301400c859116d610742228add06fe08e4845823d107632c25b5c3e907ce039c15c8ded2c312d8e0b48b9a93cb182c45c85771bd1266639395ed003211243b5ce1d2b55170e3e1843085df170c368872a82fb05f4177939b16921dac5c448ddaa0e3e9a3b5cb3716961dac285880310022a4c50d8b6313ca200c50d880115262cdc5a5850b0ed62d8c55788dd193a266432c8e7b2682182c6a9866f11660a042fa872b2326170c439886f16d6139c3c48b3e9cf7286c549850b16c62abc46e8931132a) (ReplayFast.packedGroup 6 0xe408348a991820d2c13b8167005a0fec46c91fb0af212ac3ead58b117111d60b391fb059a23041fd88d90af200b4105827706961f52210c167005a082c13b88c107f60d2c23a91fb11b215e416684210fab016c1da83f90faa4562210d149144e2a5c1c685c315450e360b391fb059a23041fd88d90af200b413b84212165097e12f838d08eb2ab41fd834b0f923f1c562438d96d60e3212fc5dd013a241c0b3821711820fec1e8825f23f623643fb86a11c72228419e85b70b6216d4721877900f2133c2688e3f071a1a5c23a949b0c7d0e361fd834b18ea397212fc5dd120e059c10b88c107f60d2c1e88aad01c23f1c89b836b158a2b6c1cc833f052a0a34455805904a21fdc4bb88db071a2904388825e8e7300ac35e860513b624c205ac83f016910c609e81410ce23952217c1ef05863d9201cc33f0e3212844bb81e71c1600e402c95d687c71a340f78f6506df1c643e482c38bba38e44548e3b006a28420b3c34b07f60dbc015820b04ee23048fd88d90af206142188167123e45644a988b90fb20f5c1ee81ab017234120b3c34b07f60dbc46088d9030a47ec6b082870586326c1ee81ab01721aacaf0815712a226040b38b4b0866108c02d83c082cf0d2c1fd836f118223640c291fb05860f7405c8c9b03561aac0ab894f2bc21ad420e87ff057a10bc6b0828704ee0ed465483a1020e1f2439c83e3155e2a945548e5d153a1c9cad2816700710f8e20e88c107a225d43468b0317aa501c51b83e3178a3e5c57a8f53292925d635a841d11822cdc5988a47178a3e5c97992491ea6512239cc3b5020e0e845698acb030650ea346c33f086b241c86e443186960fec1b788c10c0a2362217c20b07f635845a383b715560e8456c8ca915fe0d2c1b788c1050e236452983d1282e2d24069802b073253245ff81ef20861ce430280db163a22e42178b0f21822cec9a287630ec2469c6a289150dda3ab2217c42f1c49082e13b8435142e0a1c4358a3d128225344608d0d16963e141fd88d923f60d2c122868d06de181406d84311172082c1ec44359f0a10d2346c02d23f623041fd88d90af2446c6f882770696247c49a84ab12a6259c4bc88b904422e6c063868c886b10d401691fb11820fec46c8579223637c413b834b1a1a28f449a894d1282259c5cd843106d60ed4110800b0d1b07fca384431918234341fd88d923f60d2c30280db1172055c0d58430886b23041fd828711b247ec2bc911b04ee0d2c6b0836f07320ed40158185020e247c49a893112a625e430280db117210c420e820b14b64e346ce89fd167d082e21a843704162dda218cfbf262610c4105442191820fec46c86b123f615e413b834b0d1a2d9a143c27711820fec1a58017050e0e6c8fd88d90af225d45c48bcf176a0dac1fc82cd123e24d44a9897917aa2ffc6f88b9b01721084682c9f102ad1086043842120763efa5ffc9f116512e6e46083fb06960f649b282f320752e2646083fb11b20ec45ea4b67895622e25b1c9051dc22d9a53ac701120a5a6c5b1439b8e8629d41cd8b67920a258c7bc885700312d8e4828eef1ef200621cdc3fb11820e6c00b8b6294eb0fec460839b002e29d45b1d17b11b129d63a189051dc127964828399076a0edc08389e51dea114c19984a103de2aa4786943a93cb0e84482801708de27c456849c7833616ac3ac439b87f637c4460839b11b60a1c00b86fb8d562ca21cdc28707f637c45098a53002e2ca41a5827711821ff42809172850f1d0c00b827711820fec1a5886b23f623643fb857913ca0e6c3ff8975050e2f3c1b583f90c4201944e386fb14ea27c45214a7591820d2c30280db13b73f6c45c46fb8ffe15e446086050df50a1e4808399076a041c19f87c9050e228c427801908aa276a4bac8c107f625d446c49e591820fec46c8017148229d44f288c107f623648fd85790e862404435827706960ec465488b9179e0dac1fc8ff1040624c48ac91050eca1f641eb83dd083a107c05c8919149628bc42387bb1dbd29d61fd88c111b2005c5ea450191821d9c3ff850093cb23041fd88d9002e2f5446083fb11b2005c1a58a410762562a4bbc49b2642064a4bac0171481258e47b88f508a63bd2479c8410fdd0e6e3a1890110d6005c13b88c107f60e6c2dc917b16862c9c5078ad711b60e842f98f1123f22ed455482cd03de456410e856d0c161a0c9bd86cd18a9204e3e491888ed71f2419f83c305291d0e00b8f8a8d373e7446c450194ea1f64280468d8d0217fc0ff93648a0305341ee44ab859a4a7c7e44487ac724172218c08702ad0e6e7bc8edd1dc230da13bc2771a390a6e03f807d00f6018402e805f1ef20284601839b1776577a13bca8f0d5629ec35a8a7f07f60d2c63a8a5f04ee17c43028a7706d6453c13dc3a114cd09de13b8a6306960fec3558c7514be47ec3fb8a7b0d6a29fc13d80db06d60dbc1d0821714ce453c39c8a770ef2191c77c427b91820d2c45c91fb00fa01ec02e827b12a225d40ab820b26c909ee460834b1172298c50f89df00be0fec4b28fc91ac232a41d08a6f14ce09ec48c876304f109ee3b08279a56e2a0a13bc6ab175e47ec03e807b00ba23041fd834b076a016c1b58fbf2626036c30281571172254c4bb820a844712ac792421d8aee15d446d420d866e241c0f78f65094200d4956415f8a16))) (q (q (ReplayFast.packedGroup 6 0x1fc02e806104ee300c54787ad015202941da805b053609cc5358a67045a116c1cb82b714de240c7ee910088eb2a4c03d807d00be01fc02e806104ee300c54787ad015202ac23a805b0ada08b411b8a6b150e299c22d887d10fe0e5c40b87f70fde1fb48a582b30b5e3ba227ac0e10cbe317a1fcca6f056f1014ab5429b80f601f402f807f00ba018413b8c03015202941ce8d8e850b41ec115427780be01fc030807d00ba01ec15b95df151e0ed445e856d15161eec13b8a6b07f21edc53982851ce2205c5118847152638b4472841d0d9a0a6c9b68a7a85371b3437186d314ee401c53f428584ee29ac02f807f00c201f402e807b2bbe22f426a84f509e213dc53b86471f8a1b34142829b14f50a1614296a12c7a039a14dcfc50be227c435584011bee1b3c20288d506be2a4c53f8a6f0fee0a6a1fcc05f00fe018403e805d00f60adcaef856d15161eec45e80a9014a09cc116879d2416583c26a88171446211c54988e50d9a0fe453984f109ee0a1453b86e314f515b605480ab0f661fe443f4501814a029c1df812e884303dc09642b7856e2a2c2108a8f0f6611d41168799102e409223ac0a9014a0ed481c42b788ea1084131883f016a1404403877924163bf4b1987ed16be084c2be8f03243222946208999067a0ada280c0b508ea1084131883f100e1de477e8b5f1e0639b4620447584c628c423a80b5151511d610b8a8f076a1ecc795442188421eec5458a8f0f4602a405283b504e608b48929024886f1e84951839288431ef453987a309aa2a3c1fcc65d07bb0294055852087b3239c47281b3071a0f645b08a7b228e29da1ecca43228e28fa1c6c6eb0dce2c52193d17d064d0afe43c89a71afd055e0ab818580b62bc20bdca490e59055e06881572666460c5b484490ab64aa20abc15702f605f20abc2bf030a4f74073815725c62e7a15fc40f16f5087637e84492b5506162ae951727f64f720bdc0cd0e4e57b40ab92a90aaa112492841678256068c0974157a306276202dc28700b605ec73d8f11030a0fec1a5828700b605ec5a58ac702ce086c7798f5104162d2452d802d04ee23040ab821d126217fc45c82bf0d56236a15fc50122b1087633d8907043a1abc46d856d05024f7c341860b0d9a19747698b12848b19a45f84157830a0fec1a5828700b605ec7a8820b1692059c10b88c1165a2dac0ab82450d7a236a122c567019a241c3fb87fd0ef22d14ad287272a2e006426986fd1da64f7a0abc28700b62d2c0bd8ac704160fec1a58e7b06d6059c7798a5b04ee23040ab88db032300b449a89c5193a086c77580db11721c2c7b3415782ce00b4143805b169605ec5638ef304ee247c4a9893512f232741058b49165a2dac0c28f5107f60d2c73d836b0436296c4608eeb01b622e47b387390ec22d14a318b3f01a2055c0cf80a0830b0a1c02d8b4b02f60fec1a58e7b06d6059c563821b1de6296c016820b04ee230458191fb11b215e40c2915908421d941d6417b850e016c5a5826302f6064415f947d115106460bd8263050e016c0b3802d04ee23041fd834b07a22cdc5e591fb11b20b342bc891f12a60644122800b03fe51ba15fc2870416016c5a4833f1696241c15f8399076e4e341f18aae857f0a1c02d83fb06960dac1c682870416016c5a487c907f6059c10b834b06d60f6458980d3120e0cfc0bd8263005a09dc0f783c9030610bc146841d01223efc0e181ff057e050411086410cda259c47e8ceb12690f6619f87cd1da20e360708aae82f70a1c105805b16922d2c46083fb06962364544817b07f22cdc1ec83b728fa4e3420e868d155d016e460805b04c634341c6405b80b623041fd803911b23a5423a8974871b00e48fd88c107f623642bc8167059a00b413b834b123e254c0c88437084628dc1c68245001633020c8c1671f7e07fc122405b807247ec46083fb11b215e40b382cd005a082c13b834b14ae2c042118fbf262607fc0bd8935193a27141ee82cd0fb2201201cc20b018e295c01c8167005a09dc46083fb23f6236416685790322016c7df81ff22b21f64210c167005a47ec46083fb11b215e41668277193a0d2c1eeceeb1171016e0b3802d23f623041fd88d90af20b3413b8039018e064448f8983023e11a41a5843300b612ac1e087d486cb181445c419184162d1c46083fb06960f440b986bb02f60fe459a83d90732241c0f7841d2cfd031e4608d0d23f623041fd88d90af2059c166802d04ee0d2c48f893112a625940638f5704c606441c68245001607fc1eb83dd086e055a122c16723f60b3446083fb11b215e413b802d125106460038220818f059c01691fb11820fec46c8579059a09dc48f8953193a091401c834b120e07bc23a84ab115222e40838191083a3efc98981ff018e1a040ab80811dd509168fd88c107f623642bc803902ce00b410582770696294c122838d165210845998d0d115212ac1b288b9286a453c9ae4421841623041fd88d90e46532201cc20b07f60d2c01c8b4704bf31d4555403980723e2c01c825f1eae23041fd88d923f61fdc0b382170b861de426086b517862a9212fcf8700730fec1a5894f155a3f1c4a78aad0842097c1e88ac500722b6c1cf89808073241c1e180389303253c4bbcc831559253e210825f11820fec1e888d908ea253c4bac3f91151253e48383992876) (ReplayFast.packedGroup 6 0x2a2c05480ab0f4a21fa23ac7a5103221da13cc8171b6228420ebc2790462298c3e48039045a031c5338277014a029c23b8a6f067e241c60a81d71b7629ac92c93af04f7297c0708661025d075e13c823114c611dc5378907067e2a4c5d781d714e6197420089f107e24ebc0708a5e84f329fc32c82788073170c52f847504f629fc01c8a73018e299c1188a63014a01fc03e807b00c20174055805f0cba1efc81f92cf09aa205c29087b11516419489f85012bbe33f454945c3807229cc13b80a5014e19a48f14475807229cc32e84748a0310741188a63030629bc214841f15261e1c535447580f601f402f807f00ba0184601827b14fe031c533850115161a0439c8a930f0e29ac23a841d083e170c5374475818e299c13d8a7f0a022a2c39c8a930f0e29ac1a8847514ee1c0401c8a730f5602ac05282770a42135467683808e731404545827b14fe08c453187d914de241c2e1841d14d22a1c45d88e7102e333a2e1c277014a09ec53f823114c6029c0c185c28d0301ec03e805f00fe01740308c030a022a2c11887c914c5140601c8a730f5609dc23a8a7704f629fc05480a7204a1a0440b881915262a1c3808a7511fe35245374475807229cc328861504f629fc1188a63014a01fc03e807b00c20174055805f0a02108452f87390a421eac3d88a8315164b3c832913f102e577c5498cfd0fb2107423a47398462298c26a84df207e2a0a13dc03914e6198c13cc0ab014e1ad43994039807229fc13c8a830462298c5df8a77043b193413d4039815201fc03e807b00c20174055805f100a2a2c39c8817007222a4aef40398e7224a41188a6304f22a0c3e2885115262efc3ce8a7709aa031c533827700721f5453740399e121b8c01c8a7b043a29aa494c7390462298c13c8a830f8a24a45438855213124a64028a8b0e72205c05480ab11531fe443d480584f22a0c4028a232411201613c8a8318a22a4c40289070fb229ba402c05f00fe018403e805d00f608c4531827915061f1483295df18a22a4c46185e504ee02940538739102e1f64537870b03ce297c40288e5084204b43668a7701da2e92402c6410caa1d6c3818a768e7309e49048a8283af1f342f28d731dea35a4705833f109a00640f381d7006a1d6213cc73904f11f660638a6704ee1f56214918e8f0f240463d8d75109a43aa23bc0c714ce09dc05480a708ee3a1420e842914d62a4c4808d7520411ce605480a70156016c535873915161e9443e8817103e2a4c5d7844b11ee23fc48286cd14fe1a9c39747398462298c3858a5f0cc2297c13b80a5014e478a385c33f07923a82340c0a901561eac40f887c8cbf025403c4475830629ba210c0c714ce09dc05280a708410ade1e49048818f031c13cca6f04ee0ada063c0c714ee11d413c8a7f04f709ec754427988ea09dc05280a704f2170e8f18a5e84f311d40638a770462298c2b68a730b862a0c8e187bf09aa132c1ee868d04f22a2a2e1c7ab09be0f722b6c1ef078619c43e58be900aa3894acf810b22f201e40cb8199057600642ec8e87213911d6063829b8c8e29da063c23114c60f0c063829b0462298c13b80a5014e0e4492480ed2d5d0a6e14d80c7888a114453580c715250a6e1188a632492198452f427b8d9e1b645d7427788ea0a6c545827714fe0e8453382790cb209ec5d7856d20490a6e1d08a67076e297c13b8a7f07320a6c54988bb0b861b6453b912f0d6a327c53545c384ee29fc1db8a5f0742299c754823114c6198c2e187cd14e5170e1188a630c9a198c53b8cf314e50a6e1188a63067e237c4818c71175e0fc4353897284f71a9c7cf427784f60a6c13b43e38f92305214dc29b0462298c1d88a6f03de0f8c5458279204a205c2b68a93120a114497885bc8adb205c1188a63014a02ac40f8a8304a21e8460884d50f8a148453942798462298c3d2827887c70e641d88a6f0462298c19f890707c514061188a630f461efc9e9429b853611d61d88a6e85370a6c32e8a72853709ec3238a770462298c1db8a5f00aa406a13bc3b714bd08c654783b507f208c45478a770a02297c32a856c84630a6c03d807d00be01fc02e806104ee300c1188829150e205c05480a5151e1eb423a8273046e299c116805b100e29ac2228e8317261fb495c8397022a0acc2ac80188a0301ec03e805f00fe01740308277180602a40528a8f0f5a09cc11b8a67014e170c23b8a6f078a140453b912f00b629aa280c29b151e11d403d807d00be01fc02e806104ee300c3d688bb0b8623a436680a7015211dc53786150db2140453f45c380f601f402f807f00ba018413b8c030152029454787ad053609cc1188787046e299c116841d11c6197c7848a76846301ec03e805f00fe0174030827718062a3c3d6829b08ea22ec47286cd0b8618546668a7f0462297c15b8a6f0a03241c769864727a508c603d807d00be01fc02e806104ee300c54787ad053611d42e18cc71176239405480a504e608c4795886b143e029c4ef86550a0204b405b862316fa29c44e0880506ce235a2e1c29b00f601f402f807f00ba018413b8c03151e1eb4716841d01520294139823714ce08b453b865f14be19842e1465fa5d20fe22e1ca8f0adb03842804475853601ec03e805f00fe0174030827718062a3c3d68a8b103e409214dc47515162a4c03d807d00be)) (q (ReplayFast.packedGroup 6 0xa1e3238b1c84ef00141bc861c83432b940d08ae684e32ae43d98b1c846322ec5ab420d8be61a8c2c641d99176421a01fc9050e021d5a01ec5e5263e083401dc6ff0e060062004c1ef0f05001e7288018800b295c004803b1456001c52d8a57000a292c01f803d03b208c450c8a37145e10a48094231800a292c01d8a2b03b20f243bb8a2f07460e8452b41d9974e295a0ddcd810107288c942403b94ae2e9c52b83b5000e296c0ec8a2f0076289c0418a37228235c4523914f1485020e8a9805b146500ee52b803b007a19847ac4007800e28ac1188a3f14ae001452583b518160e8a003c231147e295c0028a4b007600f40038a470cb2020c51d92d30102289ca1d8f588107001c5238231147e0014525808314a6211c97e92f71a4a4a6c5c58f4b1465020e52b87b10535001e0028a4b0f7e08c451f800514961c048038a3b14ae020c51383b7000d020e336916f00f5001e52b865d000d02063e284f70cde274a020c8f711ea4dbc1ea400594ae08c451f808114b6020c5138041000a0e8c042c3c508a23b0a002c005076a28aa002c231147e00140dd810f060211ba020ca57146e0ec40418a2714ae0e1c1188a3f0102296c002808503b228bc0208a2b0f5a3fcc3af8d6d149d01065238005046228fc01d80410f9241d451d87ab0cc63fcc290875f0b763b0452741d9807e09da042ca370106289c52b8387046228fc0408a5b000a492c3c38a2f1466107c042408394ae0edc0418a3703b209c452341d9807600f433381d9025909c61188a3f14ae020452d8387248e295c0418a370102296c00b8a43083a09c4517845b23fa28ca138ca57076e021601e803f0709020e002808114b60e1c1188a3f0106021480c8218810b08c451f8005010a293c3af803f00820a1c4454083846228fc002808114b60e1c0428a4f0ebe11a41db803f007a020c51583dd145e09c416283d51aea28cc1a88382858b020452d8005007e010447d8287902e1e42138c03f007a10741c2408590820a1a041c38710d602040428083007e00ec02087ad04e209cc3c6878f058a0cac3af8839139225ea1eec08114b611445238667000a0e1c1db803b007a0f0c19f84a1039604b21c3c08114b6294c3d28231147e001401f803d0082342c3c6878f149e22d440b8d6d11ee28bc20e8386860314e41ea429b8a16198c75542879dde086447b4081810228bc1d0803f010228bc13bc03d230106ee1d08a2e810309dc1188a3f00120a1c52381bb083a02049248a2a850f1bfc28941bb837628ec3d58287008229c45278eab17b2294c3938a4281030a1c1da808084ef09dc1ee8a2a84ef06ec51d87ab050e001401f803b008209dc52385211d562fe43c785bb14a6293c40b88070f92228213bc231147e0024087866d229e144c72f8a430d9a006446295a3083a23a20ddc287046228fc004810f0cde06ec8a7871104ee290c04088c5145626ac0f280190a260c04366829a87f30f1c62341bb801208c451f866f16b613cc1ee8a2b078e492438c81ba87bb0a1c0048231147e02041cc83bb1d861c6451b4287850e1964523428780120a1c3208231147e043c38883dd1cbe00621eec009046228fc8a78a43118a1904143830105361b3476c43018f461e943d68a532d5628aa14dc005007e33144728a4f102e207c52985e50f8e4252143c65d147509de1cc8231147e043c002871104ee079438181450eb614b431e4277846228fc0878005003209dc5a992e90602437213bc71904ed02063d68005007e00ec020827305362fe43c7831514a6293c40b88071146229c3e38a3b0b761482004ca270cc20edc003c03b007a3d62002ca5707ba296c00b8a43000a1e9452989011206291c8968a36800b0f7452d8017148600146b88a36800b00e41ee8a5b002e290c45f8905148e1a9c4818a53010a00240038081000a275c1438dc3123a36a47048ff310023e0c48f88b322c10f7646f8a57046228fc01f89d700822fe414d8a4f14a6016c51983f9146e243420283dd13e21e4452188170dee39921fcc039117634345298a4f14ae275c4838a470cb21ad48d488d9059e0fc48ac89990ae6306452143dd807222b468683b1218a2db47f893b4853700fc02087a5299d09ee1b188d884ef0ec451b423194ae18545d3421d8c8e2b3a0ebc1611f4d031e323865d160902ae45688bf0f122c92054c8ad0f15029e15a82ad02ca056c2a98078814b026c04e8ccb037d01fe0f1915f197101f63fb816a80f70f549804061807200a47f0805280bf00e4014803b170d00e601c8a8e80bb211c85840398072031c03f807d00f6018402e805f03ae2a2c05480a518061e940538a87204a205ca6a87ee814f075c545807b00fa017c03f805d00c2029460187a5267600e2052c039045a031c53382770462298c127824b06920294539838301da029c32086630ca229fc53b90270c71029e0eb8a8b014a29cc3d8823114c6409440b87bf1b8a0f72052c277014a029c13d80c714ce08c45318349007208b413b911314ee087453f838301da0fe2054c1d7151600e411680c714ce09dc1188a63015202ac3fb834908ee2a0c28087b114e60a6c43d8383102e03b46fc8a77043a108453f8a5f07f32fa41fc429b83ae2a2c28087b114e611dc541866114be444c14d45018fee075c54580a9015621fa23bc7f703ae) (ReplayFast.packedGroup 6 0x255c4d68479039606940ee881d11ca2e6435586610b4616542e08fc5160e2c54380866b0ea9168e2d187d4903b26b44ba85970b470bdc6d485cc88131024a5345a18f660eec13a8325005216840d2840508f109d640089be805300a401682748b430bec20e83bb064a1ecc35a86ab0b42023439c87830faa26344ad89af146e154c40184071aae37c46f084790b9a20f422181dd046e36a22d0cf9d0b46208441285a1103a4c8c5cc8f0922f637043808b1499a3170c6684dbb83ba11e201fc66d03de00fa6dbc80323e6235a6d4c3bf1e15363e27b87c119a637bc08a863a9aff21641ea4d7d8d9e02ca443c901066e221c2de445588a6115400c8901109a258a6bbc34920bd35ce046897e9acb22cc305860d0446131c62387670ec62ce26b1c33f275d225624c88950939358648387c9067e57e48c44d49957e36d4560431f8d720c7a210c5fd084134ae21491569a4b0384554416dac2205b2191c3232045348e05b83809a3f1fbc89088a69a2f079408581449a0b00642ee86ff26793406074950699db00bc0158610999f072c0a04b8997121322660d29907a9162e47c915b0b1506ae36988e906f247d434281ab14ad05de0708a9e817302e40bb8154996f1bfc76d4ca982ca0fa264fc379100932760ee873912b5326e2e68065135d325e2d98393038e0242647c061025919fe33f849c92e325c45994c778ff222fc730867d11a931ce0c683bc98a3222c4b04c4781b6038c5444c3388aa0f4a5bcc5f916f111963e685e10a7906261e48464827f04fc0c48fa698630984a6a88450fdd2fc64a487d897a706d40de8144976b0a4416c829294b70d1c68c85f10c8e2fb463c879f1c9e10ac52d4baf9f9a48a25d3d36b0bba178c8b88018974b20944024a3388724002388ca31212d1c3e4568c2a81f32aec914901f1cce2bdc43580190e1e243c3918ad1074a48a473388570b221f4455d88b1115e0e041bf80ed045a4b3c59287a514661c44583865d19d62f4c458837f164a08f48e38381140622bc45680ab174a170c2a98a63082e03e42a4888b098612da5d2d1bd10e243ca519cad1074a22c41bf823f070222ec5018b15146603fc2718a3b1e111c3e42b8ad1140622c445790ed11ea3f3458a86cd0b6641f48368b2516560e94326837f0e1e18925d0c8070f921fb42d288a09737027c04d846a971b1f644b68240971301944cb446188c2151a5c3c4170aa52e1622d9661181d25c68308b1c88c325c440242eb902e3c52160c38b1f4d0076230801c830f310c51190d70031000e3d280031186207c8e688e48007336c3d282eb170a06cc3c189a9100a230c40f8e612c0a378446a8187058215ac33e85c3000615125c2c8c317a10bae40f887905d633125c1c81f22fa21e25bec8171e2a50025b5cb6b00312dee10f840b222d2dde553865516312dae22c95b696d32d0c1d08ad696cf0ab4aa241e182d2026c84683e92b6e078420d427f84fe2d0a5b0d43b06d12d66073869c96af240c22888fa96a71ffc3fe855295272cd458f93390d9e005c595439d9d262b141ce8ada951f541c31c4a8d964a32245834a8b971a1402544c88b0aa52a1e3ea8552950727fc51342bf862a00e692c849a800b001401c82be8323001401c8190895700e42554a7f8072456253dc0391d3929de0028039230d090e0028039048529ce00280391d2103d6002803901e929be01c913094d700e46b240fb8072001407d4a67800a00e48694139800a00e409c4a63800a00e48424a5f800a00e474f4a5b8072001485c42b1800a00e41584a57800a00e461943a9800a00e41d44a53800a00e47824a4f800a00e454641cf800a073a525c039000a3d9a38fc00500721c7a06bc0050072035a524c005007235da523c039000a35f241ec039000a20f23cfc039000a1e7a521c0391ac518de00280390c6d28fe01c8c728e1f00e43874a3d800a00e463b4a3b800a00e45ac4a37807228f2310c0390c4128ce01c932882a700e40a943ad800a00e41d64a2f800a3a9a515c0391705289e01c80052b4d288600280391a45287e00280391fbd141600285049423001401c927693fb00e400290308067001401c80328ba300e400285d0934700e400289a2829b001401c814c93bf00e40028f4693b7001401c8f1a93b3001401c911493af001401c8f0093a700e47dc49c9807248f24e2c03924a52706002803920e526e6002934c9357001401c8e988bff00142ff4999807234024c0c0391a2d25d60028a2092e700147bb494f807226e249ec0391ff924e601c8cb6926b00e483b4665800a00e43324933800a3cea498c0051dd524be00280391e4524a60028039192d248600280391a3d247e0028c309237001401c8f44923300147404011800a004248ac0051235244600289149153001448c488b800a2df2402c00500722d823ecc005007224f23eac039000a24e23c1c0050072248239cc005007224ca046c00500720232393c039123d1a0601c893480cb00e4032461d807224c22e1c0391709154e01c8c9c8a5b00e46474501800a244223bc005007236da237c039000a24ba210c03917410f7657c911d15e90e8e3d78c2a870f19c4a1743858726441c1c743438f9a14ca190c7c5064100f60f7866f007a458a180c1e3021a0502003c9032032001a162c233047e2afa14dc2ff0685)))) (q (q (q (ReplayFast.packedGroup 6 0x335c30e835f1172088c140c7631151099e8318ad102be48a45968d0d140623641b883691f3a1af423980d30c0a038476b834d128e410c6238b1509c61d3c29a415f80b62b949148b2b165a102c88d8de111b22ca416686a11f3a0dc406986051dae410c2ce800903de0f1458a815f160d02665928b2d0692147404c840b06d20b346f0409996562cb49148349219e0eac57b8d0d1406352c11e8099100a11cc790891a81332bdc6a5809914062cac596922912d22aec1a490cf0756343441980b123ea16645fa88b305022c8c20e82671546060c5948cbb06fb28ac43e4099847a08b45018b2b165a48a44b48abb07560d2457b8d0d0f4a1eac3bf877d16522c1c71688b90e160df44e289311dae2a8c09491f50131352e5018b2b165a48a44b48abb0692433c1d58d0d230233bc60f8d8723ea167c3d287ab16462fe45948b07120e2c9c19f88071a9533be3ea88050e72154c239894b0d52356c790857719de040a4b4c349219e0eac686805b0f5a2dec11b8ebd1b0e20144b4847305423c849e4891a8a3b2cac59692290692433c1d58af7164a3434501865d0cc2147455d87ad16f608dc6c387d5124625ec2a9805119763fba28ecb2b165a48a41d58349219e191c32c8a67083a19845518b2303de19745838641164a3434501826307922fa40c18e2501da2ca406991811976446c1b6823d0a3937a635e93cf0aee43a26eed007160d269e7aa89a69b8b237c572844b20de2c5482b8d8f120a2d8c8808f7911ee399c59387051dea0c2c89d8ad11f02220c7b44d8f967e005c5924d7594fe23521c0c0ff07022e660d98f9a925f22ec5f6876b8d522a1a140c8bb06fa08244748bf50faa24bc2a986a913f9099e1a480e1173a183409582670ed508e6140823911fa2e6211cc2390f7a37e427b879d061e301431f81cd0d312e6633d8add155e2c8407b8b4b287658bc6bb8add06922abc5a58c5301ee1984ace90db03661ce451d898b1e961102140c28116962abc33080e1173218326abc3c901ca04f26a0ca232415338e226849e98bf1ef427b8117022a1334b2784be988308943df90f894df20fc4524a37838a37724dfce3d1e3e295a4aec43d14ae26347b7895d1ec525ae71e827691a3023497d48cd8f56383a287c2c90b85030646486a71b86143c060489185360faa438d0191aea00641ea95b090af17cc5dd4001801a00045c4483d847e10941bf44738d56280c35e85c2884f109c06484728a3f2cac01486bf0d7a280c469880310ae147c2e1932312d611e43d2911706d242041a68cb504821e2a28fc8570d7e280c35e88030c3a25942e189250ff245ec4668b2b00522aec35a87bf1122445c83c91c310e220f4613837109aa2c1c02786090a3d22463df8b2b0f622c1c4388d4f15a121c65958a0325a6304458a885114b62cb242bc6bf14061af4401861d12ca23345958029095608841a6836586ca476a23cc87108f2298a41ec60711220daa23cc471034a11e22cacb2b1406205c428885910ae4c8c00c87a50f12067c43b88790b2a288240ed2291cce24044208bae8fc71afc35e8a03117212ac46b476b8d7e1af41b6836b0406102c28ec51d0c39167619f8907088a0f0c24d83e324b10806595866101c2183c1db860d0b3a1afc35e83fd00b62b94501911b0b86255c1008cfb173a309c1b8874d116a41e457b88d30986129c2548b070ed60184871476b888a2cac7ce87b30ed64c8c3de8b2b0cc21d1482b8b15165a434485d8f2710091dae7ce87891cc2207c8bd8a3917310806595866101c2183435f8a030d7a0edc2ce911b0c3a259430784c11f3a085c100800f0986129c11184ad04422c1c1ae834900521ecc6f888d720f22bdc8bd87f714721de459687bd1a824c8a100c0e10cc2183435f86bd076e167488d861d132a25942e189570aa6168c1b58f7b0402222a2d1c66101c20edc306859d0d7e1af41fe860f080a0d7445c82030b4613223a6c3b701c233ec1558371069a222c20585528a23038459583b70cba059c306859d0c1e130c35f83fd19d6280c28888b50406314c1b5840b0b8618744ab89650b47088462f85a1a03a4a222cec8b111a20daa288c6bf16560edc50188b904020d741a7888b1486235a0b3ca03165603841db88af116622dc2fa85f717ce37f41b6840b02ce2ca42d084c70a22292c3e48aba8a23085c50184c1098e1de430e80650fee201c45489a9164e07fc3ee87e30b3a15a20b3c0e116560edc45b836d042e2f9c2058dfd0bee17d445988af140619743d88cbb0b42292c2e1861d0982180c55d88a911aa07f43fb87790f7e2c943c6878b0a22059c53145a196560edc070865d1406183c30988af116622dc1ff85f50bee2f9c3508f9d0d7a1afc629836d07e2234c2058bd51496187455d88a903fa07fc2d086fb0f621af435f8a0300ca26a42e1897d1576154c5ea8f9d00b62b945958a6f0b8215143f1917b14ea2cb41938879103e209c99187d521920eac56845a181c22cac1db836d042e142c08f8059120e1dac19f87c915a23054147837f0b4210742ee849f1ac2079c74d45a180b62b9419f89070f9222ac60d81ed1c8630eca0d8e3b0031102635586bf14062d4a1ddc66b1b1d09d605a883f188100a63a683bb064a10243d9827500521ad47ce86a10b423f3c8448ce30aa6170c2dd88cd11a6) (ReplayFast.packedGroup 6 0x45b4572448385e6120a1cdc20902262ca44838137183607b424f8887165a224c44b83370fee1f441b0805b11aa2b9435087590d9a36d459283e71c3a385400c8dc70f3504de0898b29026e178c92c8882826f044c594839b0fee306c208813687370fc40898b2906c2241c10488a1114e0cfc2478337157616f459688d90d421d643ae86cd0076190458a8b2b11d21e8c50187c70f762c1c5928a8d1b2e3f6460f84df116617f40d7852d0f19044e1cd8b2d2452343488d811287372d8c1cd41138736044c10488bb04162b9474186190fee1fb43f782b30c3e0d7446c83f102970fa4053c2b3055a029c00c854f0296197a1aeca031002154c4d88945126e170c45d8b2b0b3a1c8c35088d312c6022c8f283790d9a1bbc2f8864704020d74551836920c642741a6888b02024164583496388d220142c8882517ea00641ec843d1c0a47e43368aa28c3f0acc1568b2b033e0eac00c8ad10a9e052c32f8b648c3322ec234872311ae23542a2881f104a209c59286bd07e222ec595886b1406154c3ea83ab15a243241f38abb0536449c5518ed7040215ae7d289308a8b22ec5958a0311ca38b435e85c30a8a26b4045917d1b210e6e595886b08d2280c5938e670ff20e6c8aa911b1be232548918cdb081a120c17986bd0a8b06cc2a985c30faa25f44ba959724d20c9a241c7dd0fbe1d942b5859b170e15121cdc209165a241447b411390d62cac23485bb07362cb4914911b02262c9c8aa87f91be2325443d9269081a0c9c239897c82270e6c5968b2b04162b9430c92292236082424188d711aa0fc420681130c3e1ecc3d88abb160e37e48648b1508e60ffc56890e50c8e1d3c8f288048227044c03c8769855a0f9a089c5870225187e2dd839b0412082c5728619090621fc18a922911ae0fc4741861f013e17642d38b0704b6449c551862382ce080230fcb911bae006230ccb2b165a16742dd8469164a207c3d288770fee1fe459387ed0fde16942bd82ad2436496403c801902b602649588ad089071fdc7ff87ed0fde16942bd82ad003249645c88078873724141cd8fcd15c908262ce848304122ca42ee889f1105082624185bb165612145969229083a1c8c5e8820b15ca38b489188e917ea111444f882715a217641a490a7290e2c1c1bf87d914ce188c3d886510c3e22e428d820904461da2241c619090a48a4596848312c62ca230ccb2b090a2cb4914841d0e46280c4838b2904162b9488d8e2d11d211144138ad10692429ca438a670c3e18646fd892e92c72cac20e872304162b947168bf5088a209c5688349214e521c5338e5303de33ba241cb2b090a2cb49148483083a1c8c9b587f711aa1a8409b8e2d11d211143668ad10eb20d2485394871c0607bc7298a66913f111c44f4485920a258a241c48512c62cb459584831bc22ca42dd8303062a1074501922917a22c9452a8f1515a237b43d88b070bb231c26f6c349223637ec43f91e517ea429c4008a869bc30c0c2ee8c7180321124441448398e22ca4241844b1bd9120e6388b2909060c0c242841d165a48a452a8de1089237b61058ae49bc32f445928f1515a200642c88cef86922cac50191e511d21b343ad864122363434a4390a719dd29567168a5522a931c663883031a973bd4366841d19332cb491488e898e3120c24284690eb21a846388b2d00b6356c57287f7088a228456887bb013131c6225888293cb47344fe49c58192077a4dbc905136e3de44b1885b00312456393895a82f726bc0bd481d83e654ca3bfc6a10b1d167659583b715460e8456883b115ee0e642ce912f11051a3601d85128b3b2cac1d08ad1076a2aec1d88af70b3a207459290c9110516761cc8b2b07622bdc1da8abb07422b441db8aa3162a1a34594859d0c8e280c02d8f61223632ec3bf8ae50b8611146ce8b250f4a24546f889e5165a34d440f83d90ada46cc8c8496985ee1e3a48acb2b0f4a07bc1f888d3093a449c4828315216a2cb2346c68d088a220e02d8ae490e30cfc7b2481d962a2cac1d08ad1076a2aec1d88af716463e7440e8b271cce325446c955316520fc4596833f120631c240ecb2b162a0edc55183a115a20ed455d83b115ee0e6440e8a59245211144418c131b0203b400c8f5b2519207658a8b2b0eff23641b18a608efb2cb448088708b473bd44874535998e14043c5878903fa24e448891351c6514463d68b24896724544ad406996562bdc5518361042e14442028b6d160e2f0c3fb87c700d10d8640e8a5886bb085c1ae8ed7154608043078b290982144446b8b070fee32621aec11f0d7e1af450188d70a6a0b34307847306c2036c4a387e31e6e292c259835d1f8916767338a39245114d635f86bd0c120dac1a6834f11ae0b342398553128e222c2538fd106bb18a40d8810084cf016c572922916562cb468683f1080a0d9c57b844504ce3e7435e847311a624944ab835d15460f140f7912f093a2c541ff890721761d3c59488050f4a2e0a1aeca0324522cac686861d132a1a044b3840515ee0d9c1ae85350c1e088c2d1453580b62b9449481671576014c7d58ea484cf101457b805b15ca48a45968d0d1406356c790851d0c1a184c2fa857722a61874551899502ce13220afcad102be016c572906304ce234c28e91531dae52941b6451da4522cac5968d0d14062c541ff930b0d52)) (q (ReplayFast.packedGroup 6 0xe943d88fd905ce280c1ff8f091f362a3426a84db01fe03f497e87d90f422aec454822d064a086c13744e188122b445958a031652044c57b83a5165a09944e48ae5071a2c5436683ff0c8e42bc7848f9b1546135407686711f9a1cf43a0842d157600a430680d32d5110b633880550f9614ea204c8bb11be044c57b8b29071a2c543668a9519b607e41a388e521ca2b94593881f0e721f54592895b04f209945c982ad16520e3420487210b5e49f4b1c44098b3a044c57b8723140638741f8841b11ae23640b98025148607721c6c27904ca1b340898af700761c04596838d16522a5466d8ae51e7a2c9a1c6c701165a22ec0898af70d9a0e3461a8ad087af228c39e88a486a30d441fa8d791d0a0f5c116925e871b220c1c6803b04f2102459592d9072e2aec12c851088130e343d186ff007609e41328b2b0c6618c426e89d5055e2c9408a87ab0f5a2c1c55d85e5099a0d0a1c6c701165a22ec0898af70dfe00ec13c86cd11ca481c476842d1f6643145b6838d09ba0acc59389d90811137666583d998e60fba1c6c701165a22ec0898af716da1fdc13c803b0d9a481c4768fb30dfe099496c839707220f3c1168259060e19b45928ccb0c7633147238e2b164d09e6366841d1932352c22e888284cb205c0898af70e462cac50192e7165a1c0477a8b15109e217442c8b29164a2c9c3d28e670ff230b42704137880a455c1a482648227044c40b82790d9a04dca6d8b2c86bb17f445c427984f22cb409bc05b026e371213cc1371652044c40b8a03117609e4401880106ba381c2e18e2d0226205c09b8b2904f21fe4593888311761514311880310020d741ec925909ba2c94429875d15a210e442a8019033e2014472838d0cda147226ec13716522cac089881708d2280c3d28bd111ca23640d9840d0b86154c4be84dd15a210e44ba87d510fa361c11b832689bb04dc5948b2b03661e940f78113102e280c1b983c5225e3dcc4cc8b150ada0bdc8d9878e87b30d7426e88bb04f2188c0f78113026e2ca42ce87f9164e205c44185451002200c46f8469140601d468688d91c5a170c1f883d90e9a15fca1e851d01322b441e292b11ee637341de92728a3b205c42980190eba2b4421c860887b304dc59488d90226151446f88170c8219b4790851d07b22c948f2885315a21d761e291848e9b2cac0898137165222ec13c87f9164e205c26e862303de280c40188011a1a170c3aa85bb0b56177c2bd8b07287a1ec400c887d22fa18267b683d88c0f40d48b3435d89ba22ec13c862303de2cac089813716521fe45938817110615141e888011006237c50186bf0b8638b447281b30c0e182492c8499062a0c141ae85bb0b5617a443e886722261ecc1ec8abb23ca3674568460980ea1d32303cb2b026e2ca40898817117623947168a0304f2200c40086bf0b86234c311859d11be11a41e483c515762b443d98349087202641b5897507b224d430386090a3637723a6c137165220044018a030d7e154c46981130b3a1fe459388171106151471688e503661d341b586050b3a0dac06d80d306d207bc0898a0311721f8c10d888b04c612943b08431164a0ef495194eb22bd1d3608988171c5a280c09b8b29100620042e189870ff22c9c44183d111be11a41a48ad1087a0b9c1ae85ab0af64614a69416795462cac5018ed70cc218342fa81670c2634345c44623965604dc59488011006280c5518ed70cc208043118d0d0bea2f9c03288d3132e13243094545883a227c5e88853164913763fb8279826e2ca4089881708d21c8c45d88d52236235c2068544826f044c09b888509ba1a8413c83e39c86306a13cc11304f22cb44278ef484f3044c09b84dd0d420d841f182788cbf0c440e385b7003113761b08c7d026d0f8e09b81ed183504de1f186a1026e2c1c70584dd06c204dc58385e50226205c7948671029e1b344728b2c89bb2cac2f28aa300ae3b5c67886610c260ffc260866b0f8e14f21f1c3e3164a137409b8b070bca241c7998e0b1576016c572874d15463b5c32f474d86c204dc58385e5120e044c40b866b0efa36c43a9465f965619841da8113102e280c58a83ff198e298450686bd0d7e03c4525874c87c70d8409b8b070bca241c089881707c5137609b8b070bca241c1b08e0b1576044c40b8b2b0f5a2c941f1c84714462cb40f38db10eb104de4838113165604dc3d187b70f562aec592833f144622ac604888284130cfc1f14137826e2c9c4838113102e11a43918a030b3a0d841048b25108e1eec0508b2d033e079c47286cd00b60ddc572844918121d643ad88ab0d420cfc46a90e115761ff41f8840d0b8612744ab81df09ea2a8c1e2866d15a20f641cdc349219d08263af83610226205c391805b15ca383c9af8789162a13743be88e519fa06cc17b89fc826f241c4358113102e280c3e888411dba2cb491481e711ca1b3402d8ae5089230243ac86a111b20fc4206840b1aea127424f8567067e0cf48b68078822708240898b29026e0e6c593880700b62b940a5cdb307ce052c3f646198bca1f1c450439b87361864592820902262ca409b8d6115760d8448384691656016c572861f165a23ec2de94050e7e20ba30fc7ad257e1d7c0588ebd14d236d40d98a568c3308240898b29026e358448387bb0142228445181e70bc60cf424e807900b6) (ReplayFast.packedGroup 6 0x2cb4366859d16562c8c501925725ee53fcb1c8b07165208b43d187bf0c86341c90388e5157606040d286b905f636dc54342a180c62c9407c86cd00d22cac59183d510ba37e4583805b15ca12f46558b2881f301a40318b250e2e2e6c77f846b006e016c57284bd08962ca42d98063164a096ca7f80f91b8e2c9c1f88df084f301a459186591655099e3c5878f0ec2139a031c0691646018c7a58ae482bf0bdc52b40b38d72247c39940998fda3e44452406380c62ca4034859d165611a45918a030cb21ad40bf831d04f2026445792291cce22f41fe860d177a001c225902b13022c5436683691e7e02cc2058a7a813309e459580691646167435a831d0cb2018c594877b08d2280c46a88d908160e341ff80070132057c1338ad084f32cac0348b230d6a19640318b2904f2235446c85770c264c2c1b3800702bf2cac2ce8069164619643bd84690132057a13cc8af2452399c305844b20561b342b7406380d22cac2348b230f4a3e7432c817f00c6172465d82cb0e561ccc45788211046069c1fe891e80c72cac0348b230f4a101c2ce8f9d063a468c593865902fe0f443bd8a03074a1a0455d897900c60fc41b28d5b1b362cb445688af089618343058db306ce435415093c9188e129c0558cbd04f10d960bf85530b86233c1b2838d1fc624c2031ca03165601a459187a5080e19642ce817f0b860c74790877b00c6236475c836906ca292c25380aa880f102c4018eb8874b2cac2ce80691646468c59383a52452112c7ce8659115e182c30683fd04c60c740bf87a50ef611a4501861d124e25940278407188e088425284a706d202ac1f883e907ce205c6d980a7012a427c3f644078c3a26542e1800f04761324515922f0826287c66443a5965601a45918f9d063a19640bf87a51406366c65d911b0b86154c0b383c906ca0e341ff8931225e36f4568438d917218343b18761188d0d964108a1e863b22c441d88d8859717247e9427995a211143bd8069102e207c596914b11ee09e41658de70e260acc26e42cb94ba0974681847d078a2e1213cc44511ee452c6098397091a09740c88b9a84cb10e485442018d721ff446a40079206001c16583d4800f240c8b48006832341fc8a582b307a9044e17d848281f336cca7581c101c7063400f407b8382592201bc0691f3a2cac0718ae5006e12f4594806900f633045cd8b150d9a2c8c64a8d07164e2c1c42880f9149a2a8a07ccd8124ad00de1b9807b0d9a330458a806916a22bdc0348b2b1646280c7ce9575006e37a47cd8f2121d233d4ab48101059a24dc2a940e380d21d0a03dc06900f61d0c572407b80d2591422d86932296216c423801900f6340c1cb81bd181e1234487407b9656452c4238b2904a22aec3d980692c8a216c00c845b1b82067c59388171646280c73387f913b501a6595826501c6016c572819100d201ec8a5845b25a2302a03dc05b15ca064413280692c8a038c13c8aa30cda01ea034c11315ee01a40c880e304ca080413c8aa30cda551c59380f911fe3db480a40f984022b440898af716560ec4034826500b62b940c8887501b6353c2028349164a107422e845f238e3b1c54580f906ca236213ccad106922cac0898c5315ed0806595811315ee01a40718265080a144c5518ed717ce08020c8cb2d1656044c57b80690762431428f8e4e81c7038c5958b150c8e0ffc0898af700d21c8c501859d21de471c0c88ad1196637a410092c1122a53e20c8c19100d2038c2ce811315ee2c548e38b2d24520d1c0fc82788323064403480e30b3a044c57b8b2b162a191c8e390ef07fe09943918a0300b62b948a59015033e37a41008cd1258106460898af7063a01a2071c19100d221ac089890b16562bdc20e826501c61e945928dc1063b551c59340e396562c540898af700d206442ce838d10d6242c32383ff04ca1c8c02d80e315ca022c212831d05f60bdc568887d252a21e48a590f1164e147c42893cf164a331c3c7850d099237442e6438d835e2e62071c19100d221ac089890b16562bdc58a841d0c8e0994501838d192a29845938dc111fe2c9440b8de919ea3c84071896f198e292c29a438d80d2064443581131216016c46f8b2b15ee2c542ce864707fe1c8c501851f0d7a269c40287d5147623444aa8e4d0d7e288423984071b750d8640f870f071906462ce811315ee101420e82650322236447c9228832301a46f88b2702262bdc28f86bf0d7a235c69088ad245216545d74069965201a45968787110501a659483610b3a044c57b87231656280c0348a5b162901a60898b2903222b441328af70a262a8c0348c2683232ca41b0811315ee10141a48b2b074a31e446b86bf0d7a21d42408605059a06443f1438d903e439426f8c2b0f1e1d8c5c6406d8faa01b42e843518cd2317213ccb2b162a280c1ff86471a3224ba132c265165a044c57b8b2b08120d842ce838d162a280c3918a5a84cb044c204836116562bdc23a8ad1074a3bd413c826506a21e1c5724351883e0d4223ac40912023bd41329578881310245968ef516520e3458a827904ca1384592805b15ca3cf4595811315ee1c8c5018b271cce1fe423a8c2d1cc2164c84144e188122cb42708ef516560e3458a82650d9a3eb4288c4d51e1113860898af70d9a09941c68b2908122cb477a8ad109c22c1c58a8b2b0ca2))) (q (q (ReplayFast.packedGroup 6 0xabc07d40e3a64a038a07dc29701f61e1c77a8d2f002a0a0e00b828322f631e457e4283802e00dc35588d9192a30a207dc01708b603ec68181fb002a0fb48a5869308060c6408b810f00322134487848d181e05241de8173002e3e7401b939f1fda236420588d5192a188459d85ff17760a0c344431987da452c5a883188807211c93f890f037a2fba18cc017002a0c6458d899308050c6640b80ed002e00dc74b80271662100c33e87e50fbe1d7c3fc8b2f108e0c62201c0ed002e236464a83f10632303c42681bd00310fb600b845b01f6340c07686cd038a0f5408d83c5002e00dc00a8b511d2e2bd44c98c7881c70f9c07183ee85070d3c03442318e221de200ac0151cce005c9a14015802a22fc01b41e18fde029c3f6415781ca3e9a068ce7d0b463702066c783139d005600b8e5b019a05a406880e7056a00543fa8b9323d22e542ad889f0506119a00ac0cd002e396c06880e702d2058c204801526b227b403c80192b8239e2068c0171cb6100c066c0d111761574066869c81a3005c72d80d1083e2e7a068c0171cb60fb406880171cb60fb445d81571c8e107c06f95bf046226140f08018846356fc06f801711762c0c118842500f2065c7d380ed038a006415983ef083a32ca212c2ad05c61fba0abc01702ad034606891e887db005c72d83ed0fd60fbc32f8699083f22ec06643ed8d3e005c72d83ed21b22d649ee865f07d222ec0ab8e4887db0ab41f682e30fe5102600b8e5b0812100c07344098d22005c72d82b501a21fca0f0c1c7038a0782201c16902c6157400a95eb287a01e42a5801887ff213c00c43a580aa1f3400b85e50ce23bd43ad87530a7a06542c486c8871b19fc250435d8b1623e41ae838f061e0f521aec8f52af20f52174c017006d0b4e52f8ccc84230844169429da8262fe213cc4b5115107463518af881f7084c1ec8dc68177027404d8b6a815700ac016837080d3150c2a08a8880c7250420b829d0ad21f7a01bc0691f3a2cac2ce806300d22c8c01b8af704f210146c59229117a399c52c88bb116222b450190e90fee0b34055835d01762c1c0e882e914fa0e34366914b15a2109c07d8b251b8205ac20e85ad22ae08b448940fb8f5620f439c808d136a273437a8c2b1072200407d438d84f202ac01b8af7165601a4591859d00c602ec58384051b1622c41b58d0713010ba613c80ab006e2bdc0348b2300c643a43fb835d01762c1c0e8922914b222bc5c58b1505d21b34395850d0c490ba6031922914b22e2c58a845f033e22f473388bb0b3a22c4456803715ee01a4595914b1b8223ec5688b25121e20f43d5886b011a4b6c61541d180c601a4591922914b216442df80190e562e2c36b8b14815700dc57b840500c616745958069164609e46c590e9059a48a473388c1117622b4501881710a2210480a8b251652067c3d28801196a02ac3c58d8905d21f5439c89610aa6262c1108403046e110a05dc03715ee1014031859d00d22c8c13c8d8b21d20b343fb88b106d648a452c8a0306ba0e3420e845b08be4b04201847115a229f40e88dd922ae02ec2c88d8912350e3601b8af700d2018c87487f706ba48a4733838d162a0f54850438d80c6399c01b8af700d22c8c2ce827921d2142c2028d8b059a22c41b59229115e428447b86cd121e1cac312886b0ae63f5a1aec0631cce433452c42fb880a0ec463c88d70d761ae43ff89df0b8637fc21582fa858324e41a7835c8277043c76c863f09fa4af476183971b3204ec16081651e590d966ca8faf0aa50c768a89474817702ec691416789e6006207cc34f1151018e0348037205a2bda01bc0691646018c592803702ce2c9c73380f9165a2dc473b8b2881f3059c7338b2700d216740318b25006e016c57288df01f22ca418e883106f20e6c7168e8f15a2107486487bb030e319408b832b9b323ac218ec06916462cac2ce8063164a09e40b38e671c12280c593831f06ee01944d7868112fe18744b688df01f22ca42e1805b15ca11a419582fb033e022436f8e01169e23a45688731035e43242e78abb0f6e3afc28a87bb0c56061c58a42fb85ea1b74402416780d23e740b38063164a00dc034859d04f2016c57282a101f22ca441f8b23245238245968a031c7a235446c8f1f0fee0b3c1f887ed0fde170c15a8805014e4ac41cd8ad082cf018c592803700d2016c57282a101f22ca441f92291646159c35c88d50fee1eec3f692190f2d03e6914806916463ef40318b2500d203e47478b23165a1b7c595922922362fac704805b15ca280c2e1880523ca2b44864915315761ecc759872502cd03e6034827924522c8c59680f91f3a38f207cc069245209e4596837922362c8c7048a0301f224642e186b90e550a862258dc081f301a45918b2d24522fac64f403785422cb40318b2500d2016c57284bd16522c8c01b8b271cce39da01bc063164a0a8459580f9165a1c5402d8ae5162a00dc0e381c101361b34a7588510a22096a150c88300d2237c38b88bb01f2067c3668063164a2cac5918a0305422ca4704911b11ca0de45f58817100a37e42e18b070d72341a150c06911be1c5c45d80f9033e1b345918a0305422c9c17ac46f11c90a860318b250f7603e40e381c1100e53ac41f90c70fda2fcc17a93510ef103e603482a10e3a16dc07c8063164a13fc2c8809f2452) (ReplayFast.packedGroup 6 0x2be474a818b24920c6420e8408802f02a41d88af900ce2bcc3d583b703160dcc26f8d970c9648ac01b88af116617f400b82f928fa432c0a9404b8762019c3bd83b7153a3a540c58399009616cc28384431e8649240e38318809702a402583b115f2019c5798663076e062c02d801515be069ca3e896b1b6a1a848a28afd2b52037a0d3c021005102a61d88af900ce2bcc33187ab076e2a740c583990d9a0f74087863f09aa4cbc00a88d906c618341c988b31ab1012e1d88af900ce2bcc33187ab076e2a7474a826303162bfc2e580a3021e012c366863f09aa1484027892712b24cbc39981a702fe076a025c18b07620edc54e806715e62bfc051810f15f2172c33187ab0ef63a541cc86431a0e072c35080a909aa0c5c290804b19ce04f43178dcd03a2075e34b803681530ec40338af315f22bfc33187ab0c863a5413183b713ee341c0c080a9034a028c54e818b08120c62054c5cb03b6255c4ac8927009e48bc291891f0ade208c28740a395f21eac57a83dd1b2e40147db8643104620840d1891e80cf3a543e58e9503160ec41db8a9d20ea028c116824d0492019c076810b1f863b3427683dd15ea2d4402a8af91b4202a401381f480cf028c11683b11d2a062c1db8a9d20ea0f7457a805515f2019c0548b03002e00dc0e8829e80cf019c1d88e9503160edc54e907515ea01541ee8b510bb6075c2608d3f0a6d075e1d88af91aa62bd2033c0a31d2a062c12681d700cd02a657f87a50ef63c7405441d783160ec402d81d708b22b7a0ebcc070315028e1d88e9503160edc54e8399068a5aac212839503ae028c22ec4590887016c56f41d78732062c74a83b1076e2a74212834500aa2ed4148907507ba2bd45a885db044a17c457c862509aa14dc26084cd09a2360c307807903a2034c0eb8036884b0d14b5580550522042c7e185db00aa089476684ed1b450d1602a8bb5052641d41ee8af516a20d1423f945b2b45107e3e28c4507c2575c4fc41c7838e16cc03344099d2a062c126810f0c7e4be4602947d17b200da201ca231e2902a60548d3487db1a7c01b40c38f56137c80180c3106620d45f843e5a9ea00da1f0c25118de2ed423f8d9c87b3144c01d824d063101060148040874b1f34b55890107490ef631f85a70a56140a18cc10f078e0e4a184c7a50f150bfe45288a1066e2432153c0152a7623520abd50702ad0a0e14783c900b107de29c8f5083872cd435a81b5802a4c320d6cdff06f21f52062c6830d1206b406241a19ad641d444c416d82da1e5a0bcc3d511e2375a03dc7cd00aa19c4848402180422404420807b294230da03dc02112023832010c841100e1fb429f8017006e237c435807b004205e400a88fd1f3a06d40d088fe836b005c7ce8b51006e116c7ba8a5283431b343414179802e3e2c00940e389824f3a010c07b1082201c3f6853f01c6001c01082ff02e205e418488ff0d9a005400b80371f3a22640d0868317c6245a0bcc841100e038c3f6817105fe005c1ea81d511fe05e48a180190ef2070c3dd8f5c82f3210447f880701c61fb40b880070b5a1dbc087863e82e32e2c8f482b300320f540da4021900e210400387ed01c6005c01088ff294205c422d845f07ca0f8400c81f70ab216b42a7863f0d8a181c918819c82e3001c020c0171f3a405a010c80710820104003807b0fda038c00b80370fa21b3438a83d50e2607dc1598ed5054e05e43e388a50d8a15ec2af8079082a00840b8819c82f314fc4358a5102f22a6c54e8f9d17c505e600a8f9d11b21e4c34394fb05060b3c0bc872b13ee2bcc2e28a7e850733a4a7d407b80f6210440387ed0a7e0a0a17fc7c7002e001c33782ff0af6169490c91431e9e28c43bc42ff8cde229417f82d10682015429d853d09e6450a141c017006e2c7c2fc8a93002a3a2c34141b58ab216b4a83863e81f7005446c40e3900e23ca03dc0171d160054003930c805303ec83f845b00520e5c18382111b8e38541c8801711be01ec3c383bd1f3a09448d883c70ef235ac26080e311fa182a03dc0fb20fe116c01483971b8e0c1c15c82111c2a005403d95271d4a0a0a03dc0fb181e052422d8029072e41fc1838017006e237c00a807b003241c442d88fd22961b3477a8f9d0d0901ee22d8029072e094407d907f1b8e0c1c15c8077002e01cc3648c0f11be0274654807b036a0f642b1914b0d2623f43ca84bf098213342f48403120a1d5432083ed0632182a201cf9d2a4903ee07d83f1002a005c46c8bff1be245ea1f6cb43168e290464a43d99c8a0aa45c543bd84ba211c97b87bb229616cc805924c81f71e1c1f88015002e1a6a071c3d50c72452c31f8527109a308a014c45b002e00a41ec83e68053038c22d801701f6027c185830705fe452c68a8d03077a0fa423e802918f62e6c08a8633021e391c1e785630f9212fc26687712cd500a600b845b01c603ec1858d15060e0ef41f4847d07e2340c8a586cd01da237c00a890f0e0200a41e388fd27a223643138a008053005ca81801511b200a45ff43bd802e116c07180fb0616452c04f803729360ef403a856307da2e6c319810f097e3e746b584c10be6182a1f6c0e3002e052422d80fb061634548a586cd006e237c00a87870e022414a1388fd1e261a1418cc6fb0053312c0148bd481f756dc15c80730779038e22d801701c6)) (q (ReplayFast.packedGroup 6 0x29604d821101491a7e09d810f281e1a4234eca6508ae09641e7838e8d3705a41f446998d22212c86b4697966a35ac32b8c1d16211a5633c86348d2317342d280188d1f03b40878dad163d0d5e0c5900d1e2a2b120a6c8c9029a150c341414d917241341ab814c8cff19fc58e4687948a2b0c3db8b0e8cff1fe458d4389803a216c1c4467d954a47bc55042a9998241c447f92110552006233dcb430ff22d1a32fd65301a1192e174854f802a4692297c75f10562f22294d4b90a4327c4174435591920d4c5dd835500d20312276c01507bf1aac2f989e8874b17e48d3439581fa2442196c39d120a114c1998399218650ea060c5f901821ff46e141d1909a2d5a0d3c05b072505061e484a3032e0502027c0911a81006e12b801a809721e42b9887c8023005c0c58e95076e2a740d3801703163a540258afb076e2a74008804f073218540e88af30f9a01542c186710bca42442da84ed1cd20b841d28b03065a18540378fc4865b2a742f2867100aa1f3429e86e32b2a07d60f585b90ea9074600b83b7153a00440c583a1201a012c57d8e95009e19443d5886b0e46074458181f5115e22cc05882f900da0bc637690cb1b2d07d632887ab191234b489481b103ea22b40368835278e1e3a0fac78d05f22e34005815283a30ba401085f90f0e14ba027c4d50a52160c6368af480230edc54e804b15f6062c00b801115e6013c26a84df0a522bd2027c3b7153a3a540c58017009e069e1ec8af4809f0e6400b818b07423a5480683b700962bec0088af3009e0b9c57f87a5034e07448d38d2d0d9a06c41bd83611605013e57f87a5153a1a3457a865103a2469c69683950032013c3758bb903e9013e0d88a9d05e2248c0278521065a30ac3c788ad0ec608b45c692cd05ee239c581439581da06c42c882f11246013c290832d18721e3a196c6cd102e207c4378b032296153a178c0ed126e1f54080882305f20d3c05f878f115a08b417882f7072a0f7c4738adf08b62c0a0e8c8b30bf21e24174881f160500461db8a9d1d2a062c00b839900220744196868d15e90cb633880551a2e006430a832d0982192c0378d450fce183a325c615115e22cc45b8bb6865b17643e5853c8023012c57d818b1d2a005c1db8a9d09aa14a457a84e30ce2015457f87a500de17c400887810ec61f2c7a7853b098216ec305860f10ee0b242bc85108023062c00b83b7153a004426a8529002a2eda008c04b15f6062c00b83b7153a1354294806f15ea17c4271850b13ee0d3c1a6835b0022183430789970aea1322193c3270659031645b80c484eb1eec13a41d98db207621d4c4df0751158e22285628c7703ac440463390862e820f0d1e903c1000e3fc80028c5f01ccaf5462b8cf61c82313c67b0d91007e33d801e82df19ec0b746238cf61b122afc67b0abd159633d8564806f1a7401b46098d2a00da303c699006d17f6a14803681cf039c01b416182c200da2abc557006d173e348803682bb057401b416382c600da0b4c169006d15462a880368b9b1c3401b45c98dfa00da2e2c6f9006d16fe37b80368b731b0c01b45af8d8200da2adc55b006d169638480368a9b153401b455d8aba00da2aac555006d168e00a8e088b3b005463c4595804613f46314593805629da2c5c6ab16e915ee0558a42818b22c406242d3917a0b4a17dc8bd05f50e6e1d0839a84eb201c13a456f915a3fc209cc8c3027115a645d8a5e875319441d44563878a3dca2a7c0152ce115164b895148a830054a5e4201917a0802217c907085d06ee3e081ba8a6b22fc48e452b8cc22dfa291c19b1f41147e00a88d48a3b1174a3541a183422d421dfc7b71b510d461df83508a2300ac62342458f6e0912052cbfb01490e1e1c3853281eb2fdc07a450f920a3da2283c7cd19e500b60168a4a89c31f2c34741058f8a041226ec3b123b500be0178a2e8997113488444b58e321d72255c7c52181129e01684aa891b026c89942dd806a0b72241c7bd2159120642489d088ff240c2dc447d8f96567a1fbc7bd07ed11d63df84ca88e71f34b55432f80ee0cba15ac66b196d029e15a80a688cf3dd450b445d96ee2cf2138c271163d087610e8ada88870b347e444379b7e2d1a023c021008d10966358b34883f4a9459a4409a5ca2c7a037c06f16010f8638d8aee87bb528c59e4393a9c62bba1a2ce571621074e0e98aee8633536459e4303a8122bba175cb5515b50a7e25c8f02820f041c56241db899a3d3a0e8c18b1d2a0edc54e824d00aa0e641c78303038f1f2c14941a78096528c3d28d0b15f9037e36680ed1d2d012e1db8a9d002e3a540c583990096037c579404b80aa19c468b804a81bf0e640c58e95076e2a7406f810b1889037e1cc818b1d2a0edc54e8f9528fa037c57e81a71d4633f20d3c2eb0315037e1cc83b7153a4ad4285825100b62b7c6ce8f43188a10dc9958d8d205e13ec5d68ecc8097094402a841e802f3a540c5839907620edc57c8a9d002e2bec0258aff01522bcc33192b507ba037c7ca8b0281bf4ad457a825111d62bf462280ed02164a8c61e862a815301543e283e080cf341c32186bb0d72446c1bc8b4f1241012e0c58e950762005c57d8251076e2a7478a8a2308ba3b8a00bc3b10096005c06f8af4802f02a41d88af900ce2bcc3d5864b200a005c01b88332215037e1d883b7153a) (q (ReplayFast.packedGroup 6 0xe2c01d87530c8245321c5c337061e229a189d2590bc611144839255072e122c82a86310eb104b692c85e300522d2c4838aad163e17e4371812d066e504460a8b3d0f8e0c4a096caad158a0ecc92c85e30052241c1c587590396079c245848f025a046c609438ba4b2111448382d10912304c72c81c5070b1eec05042d18bc63054453951b0f7621a2109d2590bc6103c222890706160ae41688213070a0e5c245811b038a1d62185c3370616229a168c40f057200ec1098759091649520dec05d00e21fdc2228907155a2d0c95883e705a20cf419b82b91b8e1b141cb8495037a02b400c803b178d0b462228907093e07b40f3801f05a10c4e8bb8b1085a31114483849b07862b141cc849f03ce07b40e5812d05a24dac2f18079054a0fac189816f045a0e2c39f88a30f761f1c59e8b110ebe426c1de8b1e85a3027c74d830b072e0fac0b7949a825b2b142228907174e006442485ab0b6e38e412e87530f8e0e5c3208b1101da0134096428f8b5e16e432d86c080e30b4402e847500e219ec4838adb0fee0d2434284b10b5e16e492c8079067a1b043dd87c9167a2b1411b828f06fd1b064838e391156227caac44b195b601c41748b4b05a2017423a870d168619ec3fb84b1083a1b0438891f915591c560b485c90c0d1c4648381ef0dfa1c4400c85c90d361d642f192588e23002458881ef120e0cdca0d85e320aa3054a08866d0f461f3c59e46fd8bba17143ac46c180e20ba45a58adb096210ec21c841d05a2017423a867b120e2d0c50b87f707e210345a987d50b221b040f7882f0deb1a6c00c46c1920e1b0400c870903ce0f3424e46c185d20cdc24d83cd14ca1be2258c2d100e20ba45a5870d09622d0a342c90715b60e741cf87c9067e2ab471c889f030512c61748cfd16950d563b284b085a3062c03882e9134a2d2c5808a1713bd06fe1688331037d035e417801880e317cc23a83d115b601745a18a170fee19ec3ff86ab0dea2d2c0388ac50dfa1c445a9894d0d82035c0f380a106a9035e5a18adb08ea0f442f9867b0ffe1aac37a8b4b00e22b143888a1716a6253436086fd119201743fb87150142067c1a980d7155a1c6c58f86e30d0a1a0c0aa87d7190d1c6e0508ba90e41035e50b871b01ae2c42392c16503911c862248907267a19b42f187570a46189a38ec4390fa91c6e35587450e2f293458f471596862b6c1e885f30d56285c1aac35516791c4e2f28d328e2301c456d839d06921c3e2068f0e8e1b19ec02e89071686285c3fb88171ee21eec05088a31142067c19e85e313b201e40b98b528dfb1bd45a586fb8d56555a038c6f5169619ec23a8adb00ba285c3e486fb163e01c47b88a65188600645138709160101c637d8b1f0cf61f2437a8b4b08ea01740388a651886006437e87098f92241c19f81e7182a30ea038c67b0f921bd423a805d0fee1c24483833f1c16305436d9259105e01c40f690fa8e132d2c37ec9a51c591bee37a8b4316961b8c35585f311922b6c1a48d4d0d051bd633d84750f0e0172347c6411eda349a2b4c39f155912c63b3851088eb016c577428f883a5542038c9071ac61f2419f881300b21b6c187828e80bb1a3c0388b4b00ba2d0c17483898be62eec59e405d80e22d2c1748b350cf61a9c3dd805d120606d2154c38905510b4e59a8d6b0cae2d448898b1080e319ec25887bb16861a3c03882d315de11d46218b350ad217cc2ca9205113e1a640b485cd0d8f0fb4303857f0d8d1a6600c963d2c661bd234bc6cd0b9a1a443958a230b760bfa2cac5950d3231922b4c7bb08ea310c3fb8b350d2e48143ff87fd113e1ad41fe860b0c1a2ab4260911304622c440fd84c30a2111d658f8a930be2230c45c87d311c90b4e7ab807180e219ea141c1e91aad025e128880880e312c403887bf166a2d0c50b8475012e2c7c86082d315b5025e20e8a650f7e310c5e6801915b610cc577809704963ac4adb84fd037a070431f40978f7e2efc3ce84fd012e08947584097867e0a0c04b447594ca1efc46186fb188615a400c8adb08ea094408b8bde8df72a4c4744569966a285c2b48cfc80e312c43df8b43160201c45048adb0f3208b469540719186237c40b8a23109201c44d28cfc80e32c0459a82510df62bbc92d8ee3072e2ab407680708df7108c7258c0d155a286458f44b189622cd45a186b511864c3237cc7c90db6228c1888e2689631a3c25886f916862cf437d92d7166a1bf456d844507860e447a191e7022e045434895b70032155c0b184f90c123e2425f46fd8ffa1ffc4618a171a1a170c53491f51c0210e440246f996862cf42f98c9289632d0c59a92051eae2b145a18b3d1ee21a3c37c8c931b6a0dcc2348b350dbe1b742588a5714d112c62fb8a17166a1b742fa86df0a5a1bf425887af19891bf61798e2c89632fe42fa85f7142e12c44cd93c912211beea848b1e8df32b6c9d1843908762cf45a188c3166a285c35a8e0711862d4c8fa87d4874f08dc1d346f7806629a237ac0e707dd1a3e34781c28d930d24577802915b51a3e347834b15dd1a3e37a86c9166a0f1422286f705d22d2c34783908def1b248a98b511686285c3fc8a728deb0d2456d46c18f461eec36046d78a7e1822364caad116e0ff459a46c5888a0f9c92a95370936371cb1d46c38d9a1d42360cebd16791aee3208ed916a1) (ReplayFast.packedGroup 6 0xda1dcc7a90f4a2b121d1c7f916750d061da810686270b641db8aaf154e2aac5128aa4860b2d0c5a38a9319b50b7e5a0820b15d50b6658f83b71541061e89c8b48829b227c1f4401d803a19ea057c4e3111501c6757812480bb18fc1cb825900750076038805d015e05340c382d91202007216cc0af16963dc40248b43002a2cf416c8b0084d7022c3af859f0b3629c45fc87e5211608141fa842304820ee4135847085b31ff43ff875f142e1bdc68c8d3711ce2394045859b16a624d414e87e4830f2cf45a186cd0e0236d45a5414d829a0b645a5414d830e02bc58f8b3d05d21aac0a642d9815e061c36681d183a22d0a0c3c0af168601740248b01030e240450b8b3d0ffe1ff458f8b4b0dee2d2c168c0151ea5084e00a8d18842334dc5774187815e1fdc02e80710092061c1088aef042600745a5421396023dc469b4211963e2cf40148b4b1ee208448a38b430c0e058c3048b1109be2fcc68487a30f5e1de45628229044a01e42a8819a84232d2c7b885e50f8e18643ac875311563ed4338830503e200642d8914703ad066e0738606803b23e47d1884d003902be05787f700ba01c402487bb0336026c10882d1013a332c23a419b9446282486b80190bba3c1c45240af8f76012403887f70ef2066c05080af00ee084a0cdc7f70f761de4038805d013a359c16c92c703362d2a16cc84716961fdc3dd8779013a359c0cdc47505a2061c70e819b0c110b463dd8187009201c402e87f705a21de420a8e4700522d2c057809b08b20b6416f8cd32b6e066c0b442df89720a7c3ca84d3072e149c51b42d98f76282497b95f1053e2292057c7bb14464bdc86b80af20a50b4603882df05a2288c504910324150b46038804905be026c10882d083371aac0cd42d1813a105420d925b1ff5084e3dd8a2314124bdc86b80af271213ec940412d813e027442487bb24ae4bdc78a88a509f604b41a041d19b6a2cf20cdc0492aad05365a1875f0be21b340388a1700522bbc3ff87fd029904e61bc8138830f01243508b432ac24382096cc6705b21de2050c7bb030d0126109805d120e01c402480a1025a1d642ee8719093a0e641e283bc825b017405081ef0625028635080490426017448380710fee04b416887bb01421c640f39533093a0f14556871703ce1eec48383bb022e31946cc8c67050a1de2096c0490426017448380710fee04b4588819b08fe07441d188ab0db61d2c67143a3867e0cf472a820920360e2e5568d27229907463e48e5520362ab469381d1067a453410441d18f922b145888e5520362ab40268d27120e03841d9805b15de111424f81cb025d066e5a18b3d0ebe2c7c32281d103361f24562838b102e0e8a1c5c90716ae412c5a58735041316bc2dc807883a3241c2f185dd0e961c6424f833d111e01e45ab85b90e6a2d2a0cdcb3d163e2d0c3af89071156228419f881707462b12096c0490426017448380710fee17943e38e0b0c323ca44558aad00ae0cdc0968b1f27a2066c3a381d10e3221a424e869307320e2a0e8c7f71c16179435085b5070e130466e419b8a7616d4848412d8f8e241c2f288ab066e382c79480570c3211fc33584ba8093084c02e890700e21fdc024812d033617943e3866b1156123c3ad419b8336103c23a419b8336074472a901b1a4e2ab403c914d0b5d074628983c30f92382c0de80591c4601e2096c0710092084c02e89070fee082409683bb030e113c0f38117179a1d646cc8c650bc60a14833412d84120124109805d120e01c43fb847f03a204b428983c3067e0c2e70580592bae1b6a0e8c44d08f61b6a096c04900e23b1409681d0841301241f8805d00e21f243e38ac51caa406c556812d20d22bba0e8caef155a2b141f890688093084c02e87f70092177418587f700ba084c024809d041201c40e88b4b163e066c1688b3d1ee210d42ee89071c72228419f833d0b6a01e42d785890dc60e1c8ae44358f921f1c562838587462c42168c05d0bba241c3fb88490f762282104cb430ebe0e1459e4049842601c402e8b430fee01243af87650ece2cf416886a10f762c7c3fb87ff0ffa0284104851119ad0b463dd89070142079c7a64049963e17c4038821300ba241c024869305a22bba185c9070eb253dc2478d3280932d2c58f821300e201741688aef24b20124556812d0d422932024c5e3120e12d40f78c55167a1d6458880490b5d0b46ac48b428427017403882130f8e1eec59e82d1089a0cdc21a8d2700e2084c3e387bb167a1f2456282d1061601742df844d066e10d455683b3077a1a8464643bd955a04b41c5cc8315dd0c2e58886cd2a5d0b4658886cd00ba00eca97421380e21fdc02e890706161c6410982d100320cdc21a88ab0e6e0c4e0968474861717742db88a085a32cf436689070e0e1c0c7da8b1f0c324572109c0a1090e026c0e081c51b32456cadb8d81073225dc57742099b024f42096c05d120e01c43fb8445025a082434d92b107ce058c1098079067a0a945d380190b6e16c43044213888a08241f3869b120e178c18580190b8a153430442098052111448392590bc6084c1f78169041202b42df83130c120e2c2a680188413178c4838391072e1224245838b05a21d620dec907041104b63fb807100ba06f40148907025a4adc3e4833f09961b6a096d2590bc6241c556812d0626)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f2420a8ad5188633342044415854e003c1a28adb065a198c00a814b15b20edc0c584690f56351c02d85a311ca06cc4ae82f7198a2da442183bc87bf0cfc24c83f10e460054a9d88d8854f0cb43fb8723054d0cb656d839d02962b640c5833f28760e645698f65037a496414ac05b1591052e007834515b60edc0c5846902960a54569832d0a6202ce56d8c170b96198c4f788bb0592168c88d8e2d0dbe209c0598920865b2b6c0078345052a2b4c2e58663076e27bc0c5846905d200543538d9f0b46446c6e187330daa200453d429595b650ec0c581ef001e0d143d8839907be2b7419680151dea241402d8ac90896127425085bd062a0a5440b948887bf052c0078adb28760e7400a91231c5a23a45b48817103e1b3456a87bf07be1024371816d146a082430443df8f7e19b481e92cf04962a3a0a5c00f068a2b6c3d883b713de0e74131818b08d200540a58ad30b96016c2d1911b059206cc0e38add087e0ba44c38dc31002170a164cadb0cc627bc6cf80671521052e56d8015083a50ec0c58469073a0e640f7814b00b62b24164849d1386126448283330a62336c472837916d2205c4128a57033e00641ef840784120fd62ad83bb8b8a1822164c01510d6062c1f8925911ae1fdc9f389f105d215542988c910fd9052e0d98adb2876062c0f78015083a27bc234839900b6446c564814b15ba10fc1748905130e335424e85c30ace49620a5c0152236016c0d9839d04c6062c234814b22fa0c9c21e894512f5052e47188df00b62b240d986cd15b650ec0c581ef002a107400783450f6221ac234839910f221f43fb93e70b82295c17382f7029612641f8925911b21a844f88144829716ec02d8ac915b650ec0c581ef002a003c1a287b1073a0a540a58ad50f1e135426f84090cda18d20a5c7bf02950a561f8849119be23620a5cdb3052a0064429814a852b32a414980430d350a4e3368dee838f1b7c36e88e111c621f4164917d1ae60c9a0c4c6d30d4e25aa0a2c5550c11047640d887880ff05146888756801f2b6ca1d807f073a047456a8081208a10245a8829525ea2b4c0078531076e062c23480152a76536c3969575104e20945a7891e823b047456d829525ea50ec03f8ad3001e14c440f8d47031226e42044189a8760e7402a818b073219bc0e38293032e06220e3c10d03c6343c5e985cd0391047656d829525ea50ec0078531073a062c0e381e303d204740408ad5103e0a4e3d2943b0cde0e7402a818b07321f2c2708f4f024e135400c8333185e0a4a08ec18b15b650ec0e381e9073a138408e4283a3a234020e3c1c715b650ec1ce805503160e643e584e1057604743378cb9024e4bfa08ec39d0f962b6c14a943b00fe2b4c02a8b5108124114af4811d19b218920e3cadb2876062c1ce829525ea003c298805507321f2c15d83bb038e2b5424987a5103e0c5443e85bb050610243378cb90a7604340b3428395b650ec03f8ad3001e26e429841c795b650ec0c5839d052a4bd403f8ad3001e14c402a839901023104204811d07ee039414181c722be23ac00c8b6925460ef62ad87ec87772b6ca1d807f073a0a5497a800f0a6201541cc87f707760c541fa8ad518820ef21fac7a521690ef656d943b00fe2b4c0c5839d0cb20a5402a808108124114af4811d07ee346c14143bb8732062c48484a2852b2b6ca1d807f073a0e640c582950fee0a9a14ac47d05221f343858055067e0a5410788a50bb61784a9d810500f250340f484990822347456442918e161f3419f830f0926212408240918f9a0cfc04f85db1376124a007cadb28760e740c58399001e0cfc3e6870b120630cc62c8e9b1bd602440c99188801f2b6ca1d807f15a6196456d943b00fe2b4c174801503160a440f492f5073a142c4f7847d00f2159c2f986a7080e343430580650002265c02d84c90c1a003c2c9429185d201fc0e38ad305d21a9c0698adb0be616320e3c07f15a62b6c1ce83991c4a372433780ed23de102203fcadb077617641ce8055031619c462b839900fe0a4408680190666071a148c07f073a062c1cc867100aa07bc0a38c57077a1f2c0ed8291044a032a1dec39d00aa19c40c5840915b6315c07684d51a8901fe1ce818b07322b6c1dd85d900aa19c462b81ef077a006408683f500fe142413043f5873a01540c5867118ae2b6c1dd85d9073207bc1de8019021a051c0698f4f043a57a477c43bd80aa0fd21ddd43b073a01540c5867118ae07bc1cc83bb077a0fd604d82472332541c27781da877b01543388c5703de0ef40e2803b23310ef6338805503de051c216909d033201fc8e8826080ff19c40f780550102092c278807f23310eee338805503de051c0e383390f9645e429d82910a7a01e411284b901c90c1e0b18036823b0e74a1d87230b763e3c183809d0bd617b42c28055023a07041dd411da876193430a83f5023a41ac0eb43078e463e3c2dd92f528760e6430a83bd060e16a420a8673068a17bc2c2906b05d2075c2988dcd0db2333c3214415860e16a42dd87231f1e0ef41ce943b0c9a01541fac39920d60ba429886d921fa1cc435081cb2856075a183c723002e0e7400c8333287617b402a85eb0b0a18542358d551f1e4bd41cc87cb05260c3c04883070fe22da447f86090a621b3c66d43bd8c9a185439180ed0742411478b43bba0d6) (ReplayFast.packedGroup 6 0x1cc15d839d02962cf43d3812116d236143af8819166a30ac8378b1e82430b94090448b89160ba2090c2e916222d1c0908b1f0a1a2cd435390f48a1b059422589052041059615988590fdd048609083d51afe4332090c44b20de0ba488088ff251a40542f681e3021a04840ad80791eba460c0b284cf0917188c2c7414b83160dd4219844b081201cc1ce8f7d0f7e052c00e885102d637041ea816c82970dd41748409031626dc0a54433881211d211fcdbd0f161e2411f871e86eb10245a3807305760e74298848b06ea205c13f881f05262cf21bec66d03510a4e3df87ed17e61de41129653052605b21bac531081200545888b4700e6003c1ce837506fa1e8c3d38b3d11ce00542198aef1b621a8435586090c0e2fcc0b48779044a593c0cd44f1802a446a1bec3750916102400a8b47223614c415d818b0812005450b8073001e0e741cc8a3316de2bbc35e837d09a61afc2e1437d8d7a285c131846906fa1ac443b85510039134e51988e512ea239a1bac48b08122c4426984090a622d1c1ba88731ab50dd62048b470a62161c00782bb031601cc1ce839909e215a428683751c5914362f9850d0f1d15a659e87bf0ad113c620484f1168d161e2048c5b15de0aec0c58073073a0e642a884f089a7102400785310576062c245801516222d1c039839d0732134c3d187a70ad213c22c0c22504960a322b4cb3d18b62bbc00a85510b0215a44724581844a092ca4242938cda00ec14945698d9a1b8c58f866d05270a4c54744d398b62bbc131846911aa00742a88a3311ca1ba437384d285cb0ce420782ad05c915460f78509113e153420789c28a9b07bc10485270aaa49640ce80788a4f50f400c85c90c1114262ad862f080d134e46a8803011a25fc698449581161bba245c531081200545a3800f0576062c59a848b092a1b7c36e84d314662012269c409166a1ad42048b35002a2d1c50b84d289e332545b444d391aa200440185a30b8512ee7ff84b110a6227c00c81e3021a12e60b481c889633ffc8f487ed0ab615742aa889f0032126692c8ca8892b2d1c5888b350b961ad43974491904e2e92247ca331c022e94472448b966a168c59a8b47023e11a424586df0dba479448f448b966a00545a3811f08d2121e5198e0111ca209448f43bd90a60ef223dc1890e661cc435086cd0c11114e65288d50b7e1a8431a86090eaa13fc9c840cb83de19c40654105820a0274048444d923e454220dc7ed1016155403c41a9807606a21ffd0bb1b262012141c6711c4a2fa4141832d028d0e7e4728ce10e550b8e21c843b12410aee007943b0ad1076e2e3887e833b058c735819d01ca157401b4073801e0e8403940cb80aa389465c8c41019613c40ed415d983607a42088894828f19bc02a842d086a051c00c8283032e0aea039c073001e0e740c58399073e106c298815d18362ab422681e9067e1fdc6f1849882bb106c007839f155a01cc3fb839d03160e64229890902ba078c0f48019213e0ccc00a88d727660fc444f849a82bb106c2298909166a00545a38531001e01cc3fb839d03160e641718333003211ec16e849d02ba10cc577841124b2427c2c08b6919b636ac36683fe82bb2cd489188e916861b34369815d213d11ee3fb889f23f62bba171cb35002a128c250803505c6107444f88e908321b34369818d0c0d114e00a800f073e2ab403987f7073a062c1cc81ef08a60064199805b11ae2bbc1f884470931114e20d85310fee378c0c58073083614c422687f708a511c634d8aee88a7016c5778ca50d3505760ae8606889b227c23a4435821a10b63378cb88837062c0399237073a0e6420d833f1022240c0c9441b831601cc91b82e9001e0e7c55687f7073a0e640a581ef120a128416e833300323bd4acc87590b0e17a2039c7f70c9601ca18ac055013e0204279866f092614ec18a85bb10f50ffe20e82dd0c1101ce03985310fee46a2039c00f074201ca1efc55b0c110cb602a87cb0bb219c47128e871be50b1e3d888d7197621e48f282c7145501ce59a80730a620cb484f827f002a062c007839f155a07bc1ce839907be01dc19c83ff11cd0f7e84f8b69065a062c007839f155a07bc5a3853100f257742ea858107be1d543368b47163e287430443df8d9a336a039c32d0fee01d403983df1029075e69e8ef10b7217142ad81d687bf2cd42988ca5080d0cb6007839d03160e6419f87c918362044403832d07be102459a839f085e2ab2204c3a1001d0f7e2988b69073a1f240c5833f001e0e841cc839f155a07a41ff83df18864e820ebc1d702c62bba1ffc41d0866126492c8aee87bf1c8c1a2ca93240d0cb63fb864a8297370c59a400f83160e741cc8adb2876052c56c833f0f92003c56e82e9120630cc15387f71022064c22980191b8610bc56942a792060cfc8c48e3907fd003e1ce814b15b21f240c5833f001e27bc1968723054e0d1440b88a508122b541ef84150bce067c13e846f16d110261968723001e0a9c1ce814b15b21f240c5833f068a205c4528f9110521fb45b443df854e0e740a58ad90f92062c19f8345102e10221a2c32d073a052c56c818b07320d1471b83de881322942d391ec868b38b456d943b0316078c0078345065a198c00a83b708d2102400c82e700b6168c4ae86df11c91056532801888130cb41ce814b15b2)) (q (ReplayFast.packedGroup 6 0xf0c2508073049a3a6c01d8eda8d930d2c36446d1802a34320f8c6a10d5616fc7f381f08d83043c29c868c85e30054178403f82c6386c01f46bb8d7a131cab642f9802a0edc32e8d0d19d633c45ae88b909860d341a780f911161874205857b11ad03d600a865d0be233ac8b584df1a1a0edc5ae80f10986222c07a85530ade0be20f8c5bf0cd6179462487550c0e241c0f84153802a17c445c834f069a443416081531a891ace00a874f125d1ab63518af504862b3a351c0150be21aa485d874f0b862844402839b15951a762338a728d2716fc31c46858b7e401a311c4110c45100e483833f07861284201467382d2193638a908d041112ce7d284c30965192e44f801903ce1272321c6411ad61aec5ad810f078a325c76246318db23c2426a8c910f2d12860f3844f0941188e44f849e8afb19ac2be45ef839a1f1427b85cd1a5117ae26386128bd3218457345e7876e3d622f0ccbf1549177e3508f388bb714342ad862e8bb303b41168cae82cf043c2ec81990a72059a2ecc66f16b5175e1db8aa88bab172c0e345cf8d220f7a2dbc9f514ad07367f58e29064207348c6855d07d90f7e1ef86070b6305a400c45ad9556199c59945938cba2c3a2bece5f056a0062065c3c90195157e17b83be898b23141b984690dc61d3c0188379083a295c6458860896701341a8812b03be03c425944618afa157a034c5f30c1a182c79088c900d213142c94069919217cc790860d115201a44a88db881931b54064872c8207251c40281031aed0a0670b82811171051e3688146817b1a8c36985f3118a38f44e080bd0c161a0c1bc89e1095211820eac0b514ca075205ec6b3017902e62f9860d017241322d5cb311b6a2cba2c7c13b0ea21a7408b8a2300323d2427f86948a5b196457c43b18a5e1d7c2f984df076254b4a9486e50a591636239868c8b0f17cc35695868ad3205c30c923e8a871f0c68f453190c22ba2281c5bf0a2513869228ad91586328c59d44dba492115c34644afa1e2326a216c5df09a210b21eccb01075e403455683d9158911c655983d91535057e0d9815e886b16fc31a43d380960f4a217c5f111ce1d3c886815e885b15542c744238d9a34fa204c16300f10f4e64d887c86231bb449640cd819a20da04bc7bf1e2a2f3418880968777130c07c43b18986150c26b84b6862b439c574425b8b5a096a06ac0d501de04a207cc34d01f1003600684af13550a361468af88577155401b803f807e05a476e40a9878e02a2153c459039100461d88010851b2cdc2118ae6851703b48f7427b9fca2c4c59084db0dc237d213bcb4900622c72123c557077505c60d9919a828f1b54402411b888a095c1c78397078a046a0a0c023013e152c15c41058f7a13dc63140919dda2ab203acc850c6901ce145828d0f9a016201fc16304fa39d4073400f881201d42b48409031600fc1cc839d057621c40f7800f030601cc92c847480e7241c2d793210dfa227a007c075073a062c01f833f001e102403982bb023e11a4048853100b62bbc0a08171028e04143e6870b09262cf4123875f18622d0a0b8c03f081201cc342818a828f2c7c37188bf166a4d9c3538e0104ed0506007834901d322fc8b94091867e240c61987c9054d01d60c5803f000e02441ce818b007e01cc15d8399028e01d43368183120e07bc0b8833f0f92204cad2842f1dba411c01d83010c7a0504074850280eb10240c5839d057601cc01f8091028e14c413d87c900e909f62ae87ec80eb0cfc03a88a484f72cd440b8edd1086016c0f1810d15de227c13d81c902d21b4c4de427b8d9a26f203ac33f1f2209ec03a85d708ea0cfc44f8e731dba22341e9427b9f22548444687ec82e30cfc3e181711dfa09f475a8a6e83d3039c1f441718f860cfc0c191ff085e288c82387032279051e20484750a62102401f818b009201cc8d48685166902461ce818b007e0cfc03982bb07321f341488199114a0244090c5e100ff1f3423e807903d2051a01fc40900e60aec1ce818b0732048400a831516960ba4355803f166a01fc0cc8f4b11aa2bbc00e90150fde05c43f6419983c610d203fc39903160e7415d812108120c545a5803f05d21aac00a8b5104f6100201fc2e900aa07bc33889051c4a00fc03f91990332189c38385df235500fe33881ef1c4a10b401f43158812138413f801d16d22d1c15d839d0242003c0c5839919b61f2c23e8055062a2c7c5498a1d03de19c48bc80cb1c4a466403c8b3d1a1e065c7788470862b468c59a81ef062910b60cc842c862b0c540a344e188120aec1ce812100aa01cc0c583990b0e1b3427086a10d6a1aac59a855103de19c45f4937d0c0d13862c38121081201cc15d839d03160e64270808101962a4a270c7cb08fa2d1c46f801500aa0e6459e881f18b62bbc473841d0b1a2cd44848a930da619bc2d581e909c201e4093855529a516ae24e8411085916363e5847d00aa07bc33891790aa201e469e832d028e2c7a2c3c409168e005409082bb073a161c040858c8b5317cc70b90088b0f048415d8587073a0e640c58409168e0054065858d9a6a2cf22c3c4090ad32cd458f801516a217c435a827b0c1910b633780551f3210b2286c2ad27f6227c2e7954488671b4c3518cf686eb12c47ff8853113e1bd20a5c55b113d04861ba84330316112c2048b11168e) (ReplayFast.packedGroup 6 0x902312caf90b3a1aac35f86bd0d42101439f8a0710d61f4401f863314fe2614249856f059a0f7c58b8943103a418c3668625069a24e20d0caf9140e06845138ad28e8b04841468659063d124e4c285cf0032392422c83e8863f46a435a80fb07e20b3c3f388ab18420f448a0817f10762bec0ec8af5017a55549ca875f10523fe447040bd90d61f4405e8a7f007e15cc2bb8e6b0e56184c36680d301c20fb454e855d11b90a360ae8a07051a277c57c415d8d6a20da090c86b08d223441e8812116a2313c0ae8b2f162e250c36886a910ea29cc17f8ad302f63d04598875f06ee4414217861d2a3e03e20bdc80702f50bfe3a786d104ca218c2b7892e82f7111401f827d07de205c3f587c129b505760908b5111a20f4419f84690f9221ac0ae817b0e9623920bdcb5110d61f4440380bd0d6a03ec1cf83f10d9a23620aec8d102422d4462783d108d221ac1b9844502ba1ad48d481d901f61f9c1678b1916360fc4206815f063e54cc03287ab039605ea0aec44510d61f4440380bd04fa00fc40b8b6529b615543e0412191a2239c3a28b311e82281c59784690b5638b40d9841d02421b441ac83770e4e154c4ad81df02ba2b4c1a48265220a24d4148c931047a2fe20aec3d122a63a9437a8ba3208104861e8833f0f92198444c8d6b0dea0f24249829102ba027c09082fe8e8b239c59787c910d6201c476814115a609941d5869d0ab7185401f8883083a09f442286910b9e23a446c427d807e53ac3f787ed083609f4159855b08221d120a0c80705ca1114318870d27fa3b2c0a0925891db0f4419f8661113235ac37a849305224332473c7c911cd23ae318870d27fa49642ab84f9099e12fa474c3ed0afe49622a5c3c3088a18c45b2854b0429239e32c83d1067e11a4435874b23521ad43fb80fb073e0fc436688d90e1a23968d486b501f60b3c32c87e7115630840bf883b1182236c3af882914d22386882846f1176295c2fa841705e6212a46dc65918421ad453f8ad70aee4544132861301c2247a386c44522a61c3246cc03f029b0fb42ad814c91af076457148d580b62b9a468c05b0025233e11b8d2a9177168c18f88ba88df168c23748c9aa0a1e7c57e48c5965e2cc430f8abc91872b5c30f8ab09183168c59c8ad508df0ddc18f846f0aa522fe36986a717b20de444b48bd900e026245dc3770aa5057e5348db502be33123b7c44507cd150e41f8fff0fda1dbc7c8854290ab11148a992b107ce07cc14d849e888f22e442a84471e7922e66ad8dc30d42173a458c24f10aa111c15990de8e3b27648ea87d488df1f8c23794db1c5a1b7438e46319d4a132caea4015802a18c23eec0150fb90a0600a82808173005405c45a9802a16a2269c01509a50ffe00a83fe801b00540064139802a04e2243c015090d123e00a848e88a700542294313802a0c4a23dc01508f50e7e00a839e831300540c4426b802a09aa457c01518490b2600a82c8858f0054163442f802a10ba456c01519a9019e00a8066835b00540d642c1802a0b021b2c01506c90e6e00a839a85eb005417a48ab802a38f2453c01512d5044e00a8112912f00544df41ab802a06aa44ac0151ac90d4e00a83528c3f005430f4893802a2e0a447c01519fd088e00a8222864f0054193488d802a3d82442c015219d0eae00a83aa9107005453340b1802a02c2440c01523e91d3e00a874e90ff00546ff487b802a37ea1a3c015068d07e600a81f890eb005485d4873802a293a438c0151c2d081e00a820690df00546c34379802a0de22fdc0150bf521a600a8a3e90cf005465d4863802a443242dc0151765216600a960490a70054a8c484f802a579a426c0151cc1212e00a8cb090870054a1f4841802a4ef241cc01526e520de00a94be906300544d1482b802a4cc2412c01513ad208e00a8db8904300545f5481d802a3cda40dc01517d9205600a917c902700546434811802a429a405c01521c9202600a893c8feb00545b647f3802a40a23f8c01517e91f9e00a8f1e8fcb00546ca47e3802a38023efc0151b251f6e00a88b88fa7005460f4599802a1662341c0150d051a2600a86888d17005434547cf802a1f923e6c0150fb51f1600a88da8e971b4c3a547c3a2a62aba3e0c6cd07d91ea6348855b07d91e8633180508f371a441f6473f802a235a39ac6510e69197e4838edd1142228c2ee873e8b6f16dc018445f8f8a0c8422f865e8f2f005463041b984a206e47208bab0032115c79e479595c64324567479395d6432456b4783802a200435788d48f031b8c4c7477d8e2a0b561de82d48edf22847c887ec8ebb2be4569842913bd06e60b481170b9a11640dc81c8826f10a409b473d907e1fbc3e085e50e7a229476a91208e9b13f4758929a8e9700546e186a70fee0e7a3a3c0150bf21b8c8a38bed0e9e0de40664745995200623a1c41d1bc91d060f686228e7f0cdc00c473d8bca1f044504737802a38d2398c0150be60a02209c41304cd1cbe4e388628e43005471681b30cba022c8be82f710fa0c243c784df1aba1aac377471f802a022c8be83d28e3700545eb4717802a17c485d84af1d661aca388c00f09560d02386c81d25611c1e59a8a93214a2c7a37acaa522a62b9a36dcd6b0a0e2d421adc6b506b6423a36ac90703de3cd4346424d86960d24577915315b501ce19f8d69120e))) (q (q (ReplayFast.packedGroup 6 0x6f43e480cf24b216e460d828e836b16fc48381ef267a19b43ab85e30bba082492c889f209d05062df8807007e05045b285af0c0d06ae48387c9067e128403f41a1842e33ea0b9c9070b7e31240b985b9183505ce48385bf18921c4c19e820882bb1eb4099c7ab156d048692c8079054a332a067c33f037a241c92c86f9183607b437e8622817b016c5748ae115c604cc4668aea80ff201c32f40478d6a1672011c023166a011c35381b5008e008c59a807f019e3d44577817f0179033e0118047166a2d2c03f87bb067e02f440382d3048102f60248dc281771a9c9f1404780462cd435a81b500462cd45a5807f008e3d44577817f0519011e59a81210519008e02380bb15f235c405d804715f2101459b8a0700fe06842ce873f0d7e016c3ae89df15ce1cdc2158023162e250c43a892f0faa223c4aa857b03b902ee023807f10d602ec102877b0d4e02f40d5859d019d02f63538b51218a033205dc047040a01fc05d804702ba02f408dc6b50b3a404205ec90d0046231c233882b0fee150c464846f05f62b2a011c7bb040202842e680228177011c102804700fe1eec0ae80bb0342057405e811b08ce0e7c17a88c882371eec60891c30d6a288c6c680fb02d232b205ec5a3178a119c35a86ad081603ea05dc1a11886299434880190b1e05a430383ed0d4239242bf86cb02e6356c07d82cf08ce167405e8acb08de2322023c07f008e046c05d42bb87360eac4ec87d504c31b9ca6d41d596a6154c357851e8237281c435826114e502ee0238b37140e01fc3dd81a100b61b4457381d502fe0aec5988b1712860ddc3a7892f05ce0e6c1bc8ad30d9a11140118a230236006497b83452b6d008e0b480bb00461b1a0eac1a100b62b9c3688a070f7604848648b3103aa2b4c1bb8b1712860e6c359436786a60e520eaca650d220752023c46900fe1dec435804704c2033e0668a1b14e5011e03f8047019e05fc3dd81a105760d9c35a8b4511fa183407d851f0ffa0d7c16783550fb50d9e23481a108c20d9c233839f05eb22ac17a446183b22c6a17ac46f169a0bd21cfd53b08de54e21b3c7bb088a1ad407d83f125620f9c0b496331446046c00c92f7068b13ec07342bb9886165444f8699013617340ea41a196a2226460e8d6a82ff1eec41f80b5100e12c43f68a312c221de45af8460819f011c7a88012819b1a9c369818929b60de445587e717ee0bd4066404780fe1eec435826103421ad40238d1d01f6147c0bf840b10762d1457887f70ffa43245328add019e1a7415d40cf943623f459080cf063f0d4c2fd8a3c85771a5c0ea41a184c20cfc23487bb0e9604840d083d12192119c35a91a903b21fdc532839f0d9a075458d846f0f290756621889f003205a41f686070a464ea20d0cbdb256e0682090c33f0f7620fc4038a6f024212c40ea87790a4a3282130cb51035722648898d6a8343016c564846f15d504863dd883f117901fe03f8f5102422d2c59a86b5036a2cd41468aef100e2cd435a8b3d02f606840a08b1f068a098466641a18be61b4ca6d88170fda14fc3414141807e0504208925908361554422879a828306840a0417b88d20dcc0bd85f30355068646c83370d21048609081a1166e081635a859d16050686090807f1ea221ac0d08b2f140e2b9c57c8abd080a233c3d680fb15a61af435f86ab105646e439b8a6b166229fc100821f0ade2c5c61380b102a5068603f81211ea20682100c03f130a1ea424941a18cb21ad418f8540824301fc435846902422cfc59b8a1b0d6a2b1ca56912b0f5a1b4428f80fb059e0fc441d81a1168a080488292bf16a6170c498892912fa40ca090c46900fe3d444358205165e281c5738abd0f5a1b444628807024229cc0bd8ad3248209941d58b7b10de156c3ea85530d522c5a090cb2f157a1eb42348b510cc2197437a8ad3248209941d58b7b10de0482102c07f1ea211a443591a9040a1ad407d83f1059e11a40ec8659184221ac2d181a105762c6459c8abf1182454c5a98aa701c215ac1fe42bb8d6a03ec41d85a3059e19643f388ab08d20aec472885711b50aee2d186b501f60fc416786590fce11a40ec8c2106e61dbc51882bb0c16184c14c915326c6187c58d42bb8fee13042bb877914fe1e8c0af429981c2349430f8a96840b196435a80fb23520b3c3f388ab18423d4455994450f5a187c2d18a7f0aee45443058613116603841b390d5123d04863ea850523d501fe0908b4b166a01fc8a08b0080ff2cd403f92d7040a0a3602491a8840b0cfc59a87c9100e027c56d834904820814549834529b6098620e881704f90906369820f8d6a0e7a102c80702820fc492c83690576085c2c48778828300fc46c8e6b0b4a1a44618889f108a1fa204fc807067e2cd435a87c902822a4c1cf407f867e2cd43e4864116a2195c6b58b1107921c2c76880550db6083c130809f00fe1344232412182422cfc59b8a1b0d6a44ac7a58f210b3a2bc4581817f0a3e03ec16783f1107606845a2875f16a618848828945082e24c439885f511fa1c3456e823d06fe46040d78441011620b414c884a834321ac3e88a7f0ae615dc395860b0d9a17cc46c412184c60484486828d0e8a2cbc5038af9080a06842ce873f0d7a1afc3ae879f048646e439b86251e822cc42d5875f06ee2d4c4398935127e166c5fc87cf040a) (ReplayFast.packedGroup 6 0x13a0cbc5e5037e015c1fb8196837f105492785c5048e092c0cd41a381ae05cc3dd81a30b9205a40df871507da16e48178bf318361de49f580a59dfa02920dfc1e502d2172404e87bb0bca19c424181f50eaa306c2d78209211a11640df8a6f0ac20fb20d1c7bb1446068c096801902da16e41048c1b03bb0cc44518749114905b651187bb003205cc0da81dd02da0c1a0eec7bb183658d41eb412d81ae05cc3dd85dd0b8a06d42dc8209183628b409681bf85b606fa0dac16d0c11068e2f286710906065e240819681af035c224867281af241c3dd8a2301ae07b40d140d7920e1eec51180d70347306c45088a30bc6196a06bc9070b72104437e80d68343241c0de92591ac505ce3dd85bf188605cc2ca819702d21c5436385b9107e201c20d41978f76013c34c41738f76310c2df868514ca00640b4871507da16e41048bf31836572a095c8751421033e1d5839b110502be01188d1015e285c5a580cf1602289c56d812b007f201c01f85091902496c3268018825700743fa40cf815e2cf45a588d1004608fc5a18f71019e1d7c562812b163e0e140958b1f047e2d0c024850b048200be0178aac82b31344266925916ca1dbc0b194ef01cd04ce1a483a6805f17c43af9105212629343e6834d069e15d4254802e825708fc0248b430b7e05cc0da8d27155a03843af88590f9a0a5c29f86090d4216e4104860d18364c5c45b81a082031d7c078c51f0f9a1a8436b40af91a2008c39180af167e286c0788b03080a04ac59088fd1bd2191c2ce873f0d421afc0998b450ebe1ffc3108b53220a218c4a4896513620d341a780f909c63c2431481b102021bc46138bc10f5a0882099c7f710d61f442848527190229fc2aa855d00320af450a85c900f210743f0819a8257008c2df8b03080a286c2ce86a10c0e00fc5a2875f0256144c0f88aaf162603845f382f882572b7431d83490c0a4412078cb3f0e4608fc5a280cf0ebe2b1c3d680f1164223f43239105069a0d3c95f8bc102562c4ca968a3b036234b2095c8fd16421c8c2858241155e4f6407090930d7a43440178a3b1fa103c63d6823f168a286c391886b02e606d45898d27155e03840268fa5257e14bc27a812b0346174440287d909b224cc07c9104815f23441e8802301e204cc0ac80af14162ce457d8b19080a1aa439f87ff10ea00cc3cf40af8e4621ac0578405189e1b443fa859d23721cdc1218579032e20a41bb8db514d618845a986f70d021c9c3d6896d128225fc4ad826b03ba0ca20cbcb1b14fe086c43a888f023e3272057c9f715ea01bc57e86a90ebe20a4168881d069a0d3c3688377085e154c0578bf882b304cc07880230b7e05645058b3915f610140cb8b0b0b3a1cfc12186bf0c422b542898aa7217e0eec5e1419795f6282c121859d03e22b520acc023026603c446883d110d6065c2df86150e4605641b985130da24e7c102859d0fea46e43cf86a10d7a182429f821b0ebe20a41bb8db516a61f3c49a829c84372aa453f82cd184d0816579820515f9065e01188d101e204cc30a83d10e4605641b981f12aaa167407d857d06b229a46da89f705ce06cc4cc41598da2214c0a984050fea46e439b80ab110627f446488e30b36167c3af837716a60a743e7415390a61b444fb8acb15fa4e541a4839b06b20ddc88289350522154a099c0f111a2008c4038509190200640998afb0b3a050635087148267008c46880f10266054c0a040f5840e03d20a0c6d1189e031c4038509190200642e4803f0282181c0cb8209057a1ab20a9c8070a12320401f886b02b2054c0a0c509003217240a041538fa2047c0cb8c4f0da2086c20282430fea16748dc8737159e15e453f88750ade054a10dc6d1189e2bd40378ab515962dec3514197930a00642e481e502160a9a0acc7c70bca201c28492750032172403d814182b205042ce415995ea2a7452681418d420f7a03dc5e500f504ce4038509007e16fc30383ed0b7208242ae841b055a3b74992825481e323441e880230e4611a411f80cf01e2282c59c8abf02662c642f886a90c8e21d436883770e9e170c2a98065125e255c4a689d90e3a265c0ef81591c5a2b5417981411caa2c2c3db84f51e4e2a9c10d813d01da4164888888a8283142c1208aa721262ec426487650f9d04ce11f8b39141611a43918173036a2c2c55386d106b20ddc14740f18046234411f80cf028203c472a83d108d2313c09987ad0c3e2c3458d83a90be2137c8b588751186081c076813d01ea2aa209ec445120e07bc1e28caf1e6a04f424e825d032e4742099c1331f5103c601188d1047e033c120805702824f443e385e50a160f44234890705320a943d68fa50c3e2c6c55485f10d52335c84986a10982283429b80f109aa00bc7848cc70d9a0f8c2b442a5989e3524a858ab926c62b0437686eb1c5a0bfc307875f14ae2ec417987ce8483241c79481ef001217142e48209065e006211fc8070a12227c13e8edd0e2a08062d785db0411050623488d107a2008c39185bf02e605040da8d27019e1b449cf829904020dac20582a52a162adc56082410f561d7c1d58813047d0a9630f8b0d15521aec147c4f50b860a364ab871a84832adc56082058f561d7c058815e84034e7c45b860d0d42182418b863f01da080430f8b0d25122aa2100c8b7116a2adc17c8a96819f)) (q (ReplayFast.packedGroup 6 0x1d9c08587ff00d10126234809b07a201c4022803d0ef6013c4358049001b4f442f980a508ce1b8c40d87470e9e00c41bc81251bee003452b83671009012604d8071009e011401e8023034205fc07280490a9d042e3558353266e01a2072c86b01ca1a72084c377115a0aec0ea40e583de17cc32080c7043a27748b18f290d421b341a487db1ab61f5c341409b80e2013c022886b08ea1a74323808380b62b8a038c045007a013c04d88d101064f4405280e5079e04f4018841d00e103962f987bb182209448e18d8d072e1354071c0ed0c5102962f98b1f23ae2a82041c8d1013600f4022804f0046020c09e81bf0ef621ac06380e3080a068c3fa88ad01561b8c3a3813916a5020e3dd80a10bca19c413a84830106042c22c832a814330448e183c71b1a367204dc045007a1eec0278023120e100c04d80a103ce113c052867711a20394291862705ae178c2c4875b046207146cc40e583ce241c82a8a0503822d92052c023007a0114483809b0142113c20180570f7617941fb80a502fe3ac46cc801b015a4ac482d8b64814b013c011803d008a026c9e8886b03b902863dd8a23250a435c97b8677003213ec2d992830ea61d6c45081951835026e201890703de0f1479a809b013a12d204dc7bb144600643cc92f70bba095c27d88a11d9a306c0728430812b118c5704045804600f4027809b008a04fc381900702e501163dd8c431446006405096132c4258f46fc903d14ca58d4b198e55079601140528109183602541f741098f76229414f8230814b02943fb91fb002502966b787bb114a0a7c3bc8013042e25dca5c8b60808b1eec81e866d008a050c31c80e518360f5a04dc023009e00f4052870303ce026c48387bb188604b444f8709031e31940bf856503d60f3432583f1082249642f1810901f6306c3bf41eb822e3664392412d814a04b443581ea80d70384307806b19f507ae381868f03bb016c4f98a72827f026c3dd8c4306f9029648387bb1886288c00c80a12c265884b1e8df9207a1e64465833714ca3e4c2f18e551836064c88f83cd0cda011409f403d809e029401e81bf9ae22c0201ec0a5167a2d2c468804f004600f458f86e322ba035e3558b1f01ae06d65268aac81af1f1c2f28907167a2d2c0048f2903de068406b8449038206fc5a1801d1ee23ed43af88a1006a06d20dfc4490f8e201ca7582850ef21344266849881af3ca433887c70bca2c7c2fc8b3d00fe18ac5a1801d0b6614cc26080d6836b0fac14b87dc81af1aac42b861106be1f1201ec023014a2cf4468804f007a0e2c12688571686201c6408d050892063a052c0d7014a013c4358d7101c501ee3e385e50ce201ec2c18055078e16d48bc82e100f207ac19640e393ee01bc53940d781ae038a0a9c21f06e1035e01180d7014a013c6b8815282db045c22c839082a71c0c35585f319e22a740868c0081af029402780d7027b35c458140d781ae038e052804f10d61aac2ce89f715e6197453940d7814a013c06b86ab0be633c46b88a9c81af029402780d71ae22bea06bc023009e029407188d10d560f442ce8ab50c3e035caaa40e38f8e17942c6858309e60064071813d14162beca7989de827b35c40a940e3900e49d2052c8d1009e008c391886b014a2cfc50d816d164217e4071819f0e122b1c3d681bf1626395426f865107522b745dc8d2d01da06d409e8aae837f17e42f287c70d56191c9e78cf109822abc1c384231e51038e59085f914362cfc0718b131a5a03b43558a6127b2034c0f781a108622b1c1e283a915b906d631b804d046a3fdc3c740e38d564f6435587c70bca2c8479481a10c5616cc071838682db0294468804f004605b4224818f032f4764557416d814a008c02788d1007a2c4c48386ab0be619746788aaf22a607bc0d08d050b0e33ac790860b15ba2b1c41784c306920fc40168368814b013c43580a502da031c0cb81a30e6a27ec53941a393fe29ca0cbca0b14e505b605288d1009e008c0b6844902e6063e38181e7120e19b4086933d0eae07242f1818f0c4d05b605288d1009e008c0b681739a4e4e7c4358a7282db241c33681ef1a0a0cdc417941b07e205cc82a403d825a00f2052c02311a2013c052802308921c240f387c7120e27c465283f10fee127c30c833d1f6a36cc654822b099a1de2052c86b007a0294505816d1631029601e87c700fe142c483846907a2029465287f70ad2451c58d861f1571029648381bd1c160cfc6b492591836205c3a18e2c807b1f1c48380a5032e06d402b803d034649642449466836b029433587c70bca241c29d917909e6189c00c83370e81068e4838f2903de20bc01d4197814a19ac48381bd067e35a431381ed05121d02096c1e7120e179409641738d4203ea0b6c64714e504b6381866b0eb5035e3e385e5100e3b7430c88a5056a3b5400c40af95d22b8c39a8ae0814b19ac2f2890722c61d4c0f6803b18360cdc389404f815e1eec01188d102e6068c02785c902d2035c38a83ed0d4216e48178bf301f6306c3bc83f10149035e0b485c9013a035c2f287150b5e16e41048c1b07da04b402b873d07ee1582096c7bb067608a45378d670ef1013e0d187bb1446013c0b685b90412306c09681dd003105b60278a2302da05cc3dd85c50369013e51180d70f7617940cb8209145a0cc419d95f10902) (q (ReplayFast.packedGroup 6 0x1ad400e8b1d112e205c278886705ee170c4cd8b190fce1e941334021800e2d4462786d11df62c5c599841f128613c438f86b2803b46a435a87f701f607841f892b08013098c003846900125ad402d8aed15ce2ba45708e2f0baa544a004c46902ce0102003c007001e00243bd801d00422c041ab900d075e205c4238a23158a024c5568b4b1dc611641084021800e004400ec04f000e002400792b7020e0ecc55683990f76007457784b524de006c4248020803b013c0038009001e4adc08383b3155a016400e91fa80b300243dd8007001e4adc41f80b502fe41944038a3109d61de451a81bb17e5013e0048007001e00fe95b834080433b3427d92f68013001c007800905d20084014803f1202013c00883dd16022d0c57783af0ebe2ab49258b1f0bf25622027c03f0012001c23f800e807f001c0078009004200a4174803f002e55845e58b34807f0024003800f0732240c228835c8013001c0078399009e01cc0048aad07660ebc5628b01067e241c0d581bd0f920c2c4838c1b032607b438c82c3094500260048073163e2d2c0278007001e01648068b01158a01ec01f801d1c9d00fe5888645142e21ac02d8a73007e2bba02cc00900e62c7c003804f00b201fc59e810716221ebc26f8b4b2aca191450b886b00b629cc11f8aee80ff001c0078399009e00240398b1f167a17c404c8aef00fe49745a1407f8f8e3ca48ad807e8133013c039800901ae0902011c651004501ce02780070682004402c8907067e003c1cc81bd034e00e6222803880b3241c19f8007001e060c6b181ef06dd013e004804f166a2c7c02c8aad0c9e038435a8cd680b3013c0e18009009e2a4c58f8b3d22ba00240278a93166a2cf45a58007001e01647a88aef03a21ad40bd40598a1611a408f8b4b06e621ac131870b07822d441168983133e1ee46628b43013e11d2027c00916a2001c00b83b7009e2a845528aaf154e001c02c95530bad016636c800706821f2419f8807041d013e0038009002e003c435804f00b2039405e844500e62c5c2128b2f16122cc47a08e0e80e72d4403989b9163101ce35a809b0182313c07d829706c62984306861316362c1494788b30bea131c45d87cf1102388202cc807009e001c007801706821f2419f80590131013e003800f0012005c027807301cb2cfc59b88fd168a0d6c8824073800e0d040078473002e1c2c124847d0012013c15c80550f922d444358073088a026c061c3e72b6e49640b483db01cd03066e980fa80e70024039805b15d101ce003805b15ce2bac9ab835b1925013e5a8886b009e01cc0c2404f96a221ac027807380e6026e6278a7280e71114403827d00b3360476e404f88d2010602d88d715cd008e17880c28013001c007800900820f64003800f0732241c36a8aad07662b1419f84a10f9206f401180591a4e575c71180e10076006403c84010bba08247214041800e0e640048011120e003c36a8341067e128443583b713ce1f240de802300b2349caeb8e230076006403c8a730bba16e472140238bca19ac705804f00e61dd41a14009800e003c0048023155a0ebc58080410c864532020c007001e2ab41d98ac5075e2c0459a809b1e960e4a011c009000e003c01181c3166a454c05d40238732070c5a5915300822bbc0118f568083043c8a981f715dd00260048007002e01041a0833f0f920edc5578aa51ad61d2a004c0070732003c0208341002e0cfc06087c90012016433c95d70d2218d431c811727150026003800f002e0d041cc833f0182013c0048117022a01a42ab84cb003103061248a8480130024348863e81371114475404f89de13cc38c93fc8083001c007801722a6043c004839910d60d042838899004601045038a7280832264003801708d2003c1b9805b117e2bc2011c3f9067e1f2408786910c7e3b0c38c85b509f2169c4528c1b02c2055a004c017001e14e41a040078046002400395610a41002601180090f0e008c003852880130024003802305d221ac6b8852d0d3900d6565953b0b390026003802300420102003c023000e002425e847480130ba40108b430d920e22003c0e50046001c4238484800f0394003804f0046008417485f30136002401a91d7154d00d62f98035025a475c54c4035a3ae2aa2004c2e90be600840608a0b08aa2ce458c8ad50c8e1aac1a4870f00122c2c074805b112a1ffc085400983de240c2f286710012053c01a8887093d030617485f3018204e40ae8bbb069e0d244f78acf159a0ec4558413983de240c2f2867100123ca40a780350e0a3bd410c9534818300845078b1b15ae04f41a48f290d9a3bd4173886881370394003804f0046008417487871ade04fc04d81391e5e030209fc455030504f659c8a0f16362b5c58683a9158104e66b78bbb0bf2020a072c86b00460ba4003804f01c904b61a48bba81cb2d4434e40c190ae2ba204dcaeb1a4a329a027c023004200a423a8023000e11fc0108029009e0ba2003c007004501c6a4b8cbf153501a62778e1e809f016c5ed8ae715d62b8c024c6cf0181011602d831515cd00f68fd8dc315cd008e0278023027a008c02786fb004601c4022804f10d61a74037821d0c8e2a0a011c04f008a012435593d90092013c02285f300e22b741a48b4b1642191c38786ab1436026c1e8803d004606840bf8b4501d2) (ReplayFast.packedGroup 6 0x1c2042c06905d200240038469010a0edc5558aa513ce1a9c04c864f05b21b3c3f28dc31006344c33e40998012027c0d3408584c601a4174800908d2021404c8a07165e2a943c1805b09e222b457385c31d4a255c076809f0c9e2c5c2fc89f51a5a077c647409f87863d0c01484510c620f54946409980d20ba400486a70132016c07d83f100e23a940568c0e813301a422882e90d4e03ec1f88099005218c46b681792519026617486a701f60fec0048070810b01a417480071666284c04f4069800e05f41b9800908d201a41a08f51010a045c2788839273e026477d8b2f083e2af45528b1729b61bac66386ed148e295c387812c813300242348373013202d640f8ccd0169045e03480851ea20024003890902fa0dcc2348117140e3bec2f48b2f083e2af455294db000638bc36681b3166213c442a83f124b203ec35081451fca22b452b812d902a0bdc1df871e822f1854034808500123d44003890902fa0dcc23480b50a62030642a83f1108102d61dc881f1c5e536c36f86dd09e2168c165939f016a295a042c00702fa11a4599808500f7001c0be949f121221541f894c901f501a6003817d001201a418983b715562a9c55289e7103e01ec158839280f72a946a3801c80d3098c003817d06e6002423480c100d2016c2788839273e045c77d8b2f083e2c5ca6d807b0dd61bb42858a5705ee1c7c3c588b50e1d045e0048007273e20e4278846900b60dcc2d18099021720843d2881f2a260b2c66686df0baa170c52b899b05ee099a034c00702fa03041e18909001201a459780031c5e2cc420e805b27fa2b9c00e854b02da24ec0b7406981820dcc004846900d22a9c333805b117e0074574406984c6001c23487a50006207c7178d4729b6107402d801d0baa4ff416f8ae10aba01a2060c3730012001c2348b330b5a016c45f8aed003a02160ec8b1c803b111431893fd0b4a155c27c80690d290026004811f000e11a400e839d010a237c17480c1140e2cbc599841f15a62af4920878316f60d249f0805b0e1e21c43408065070626344d081af08ee1104524878f011637647b584e7020f145443e40e582ca112c6d983d511fe4a3480a81e3021a1bcc65481c91d120c5c2f68c230916056c31780788183002400e8469023e021417486a70182035e07d83fb081a147c40187f90f06196423380c985de01fa060c11f010a02fe0038a1305d2027e32c8a72810b0e740038f5102fa02145038efb165e2ccc20f8ad3157a4904a6d8e2f06922dec52481b308721c3c3c7886f126a1e0c4fe4085873a021405e881f199a027a05ecad5157e0d248f2870f16f61f8c4108c0310021ae428f409f8772207c71794db0dbe1b742d184f10596027c2338921016b019440a82f71342104a04fc6dd0dbe207c33187290f2e071c3ec8a57046e26741334085873a001c59d8a1315b22b0c3d68349046e4f845bd870f087610e443787d9123e201428289270b8609cc3d0831c803b002400e809f010a235204fc451078a00a48a98d0314ba360412e90151d05021600e845105d20f14042805b15c60a2c1c8403d80b62bb200ec0090682001c0be80091ea20dcc08f8469003a281c77d8b2f1666107c37a8abd29b638bc58b86ed0dd6295c75982351ed613c4663878f0a2a291c387871e803b001c0be801d22a62d44004811f08d2168c02284f1007a02660ec8b18808b001ca648971114d00f641083b9103e544c66682cb0dbe27fc55c892100ca3acc11a89a10b96099a00ec00702fa0024a4f9445103e38bc666841d1d8a4f92004c04505d200240078007003a281c5978b3315a61e0c1a4870f09e2187401e80938d563c84398403d86921c3c1748783140e13c403289970c3a197435585a901b61cc200ec01d07a2011417480090d4e00f432c8467115a370c29a80fb1bb60bbc400807f80ca1c9c4d489530be6083441d860b1046013e1118546807b011417480090cb21a7200ec04505d2002408f8007003a00f4573820b166500f630a8d6f05d2003c00386a70cb2119c01e805b115a14d4a168ddb15922ba406482ef100221c403285c313522014081854720be180405f8688808b11a408f8009008a001c484817d001e0f24131804f140e3bec5978b33083e2b4c71783490872107438784f100aa159c15f804a80ab170c51584d310f9013e234811f0012001c0be865908ce168c02a81d923521ad40278acf100222ac27891e51241015632c846704c6047c234800700aa5ad402785a309e2208403f8ad523ca1f8c48f831d180501fe40f8e2f2a260b2c2ea82e31599015632c85a308ce047c23487cb00aa19bc0cc86b501f622ac205804f10ce248453d82e70e6600642dd8e7e809f1ad407d840b0fce22ac8d485a308ce001c59d8ad908de09942268a7e808b23546b7800702fa003c022829500b6119c5748aed0f4a207c717870f059613c4171404580b60f82004c3c900120ba422891e725ba00740148f4324de36047669015003215643f687f70a9d007602288d50f96015402d830d15c50026003817d003a2df4004915310864d2c4b8800329c90076003817d06e6098c234800922a6013cb5a807b102e007477d407b9072536c9a581b312e24fbc2ea8b1706c201ce26f896880b310245b2404f800e00248a98b5110720f441b984690a161b44627802103b2))))) (q (q (q (ReplayFast.packedGroup 6 0xdcc1e880010e4611a4278803b01ea22b43c181970f4a207c71789e129b61ba452b823b05ee0c2445a8761179e154c4a28051004e2a5a07ac0090002234401d84f122a602f400385bf01ea286c5638aaf01c2219c3688fa50aa624c467886a10c1214fc085939b109a2d12085c5bf0c0e058c2e7814507ea048207ad15306e618541e8872308d2207c71794db01de4e7c079c4f110ce1b442e140ef8366261c4d984950879035e2cc900e807713c43d29153088a4ff463484cb0c621294116803b09f2227443386d10c6a19049cf861d01f2024c06485091a4901b618c856d08b901463d2881f1c5e536c374843d0f2e08d438f8f6b0a2a1e3a01ec7a5103e479402a4001801211a40038b3b00a20004561803d07a201b455580d7163a04cc56c80bd1692187c1688b4101de16dc41a914681df001c58e8b3b00122b6405e8b4905a21114234935d149a477435080ef01e31c541fa801881df0f441738f3d14ae3fd206bc00700da2aac59d8001068200f41e88ac30f5a014450980090e4611a40708a731f4a0ba42df8b490c3e2d040788b0f01ae2b641a4823721ee09948c0886f100a03bc499882481af111406b40f181c23e9436884f50d761c6c4aa89571262170c2b782f881af3004a2a82b50afa13542778f3d0566045440b8e7919961e2410b83f1210101b60038b3b00020d0401e83d115860144509800908d207bc0368b1d26ba29cc1748b490c3e0bfc5a08ad90ac61044207909f0a121532036c11f000e2cec000834115861eb401e80511426002430a866d22a62b641a4823716f64f8443d918101da06bc53982e90b7e2d2431e826510de135439c88050f1a252c2e188b31faa1af43064001800e2cec00484690002003c1d083b7155615b4b5a8b0f00b62bb405e915316922c74168873502be027c5a0400184c601440038a1316760024391846900b62bb40368aab01c229cc36882e9169200040648b1d26ba293416886a921261a8406b80f10f56137c07a40f1899224ac4cb812f12be1c6a06bc4a509c63f4431486cd01da066c124944c8003001c5098a7305d22d243688aab15b20d2413283ab013200043d586bb01e22a1a000cb9d075609941a486d101c2035c3e988330b3e000445985f70bea1e4411e8c510441000636880e119e2183c3ed86bd00021402078c833016236f445987611b5e009a06bc7390fb2256c49389c5238903261e18445042a18c42ab824709f2177c25f40bd947200a2036c00700a2284c036810b169101b6003805100b62bb45098b3b001229cc0368ad90692027c5a0910526ba001c59d800900a2016c5768a1314e6027c5a0875f280201b456c82650da216fc03496b514d603c204fc3c903de1544407909f041210440ce4069879207bc034406d823e001c028805b15da098c59d80090e46454c2b68b1d26ba5ad458782d1268a0bc4314806d01da20d4617944c80a3001c21b80071676027c1a0803d07a22b0c3d68a13001211a40288b4905d22414287844b15b22ff41a4823727c22c7443891811492186c07e8617035e380c10388a913121102028c11f000e2cec04f8341007a2b0c3d68469017a2b6411b8b7b04ca0eac43787d90a0a249c13980510a16164a05ed153050d027e0048007050e001c21b83c903de164c034c7cb0505009e340861d12ce0322004c009000e11a4013943b00d2027c5038b2f1666107c5698abd24822a941a4805b16f64f84387838301e603bc23b8cf91b7a1d84454861d1002147c2b89268813f11a4004802700d202f417486a701ae027a05ec09f2876001c0be8f51017a02d41dc881f2a2638bc23383490dbe1b7421c870f100a13c416585c2813f50ec0038b3b14262b645618aab0b5a0d245bd809f02fa042e53982e8813f08dc1c180ef01e64f843d6886f087220943ea85051abe048c1b240698012009ca1d800704c601a4174809f140e2cbc599841f15a62a943c1834910e21c3c27886810c3a170c4b380bf0193088415588a8817f08f46de838301e6298a04fc0270cb2119c04f806905d21a9c3c1851f01f6200c3fc840d07f6032204fc0bf00d3001c0be82630012009ca1d846900d2193c233809f1df62cbc599841f15a62a9458b8dbd069203dc8f290f70706369c3c282c0813f50ec327805b08ce168c04f84f1104202b456a8aa7269647943f181cf0d72300a04fc0070c9e119c59d8ad9155625c458e8881069203dc3f18ce510b610841c14069800e05f41318009004e50ec234861500d2281c77d8b2f1666107c56994db1c5e0d240d984390e1e13c402a88010f062792034c00702fa098c013846900d20f4423385a3013e13c441080ad15aa47943f19477180502b63d2881f1c5e042c165843900a9027e0038009004e19642d1846716762b641328881069211bc3f18b41100a02642e186b91ab615cc60c80848133102c39f82cd16c102162b386b924b2356c3fb857305ca1cac03c86cd02c60532034c00702fa098c233829500b62ba457687a5103e09942d184f105960152013c00900d20ba42288085004e01c635585e0804f0ba400386a700e2193c02d85350b46370c07d939f07e202644008553129a0294457802702ea35f204cc2e90d4e00f458e8c0f029222ba038c2e90d4e147c07d87f707e201c40148db30322226c4f1901480e30ba435380fb07f6) (ReplayFast.packedGroup 6 0x8bc0aa82790d1503fe50585c3157e1ecc1a48c0302660b1418d905f0ca200b67ec826f01fa00b2044c5f901121b9407f8e970c5a19447e04143902e3f3209fc00b0012234409c8b3f017a2b542258905016e00ec000826306922c642fc8a0b0f061f6c38784f10b8604f41f882b7154e117428e80f710be18a482f894e827b445c253873e827302dc01d800b16321b8ca6d800b007602dc58c86e3102e001c276940081ab1d3c52b40b78076002c58c80011b1e02dc56a86d102722afc5bd91e510161f7c06a8c0282730024000800b016e2b543688d8f00762c6446880070272536c37686eb23ca03542788c0282730d246c78b192802027c5538b8f083a01a205bc00b1b1e2344174803b16320f44000800908d2001c1b9844500d202dc55f87b329b6202c71686ed14ae0bb41738879252a1fdc59c850929a600642aa816916c902de003800911a2002c6c7844500d200ec58c800129b61bb406a84f10da202da06ac6a91b1d02de1318a0b0e4611a439385c312b625f40ef80b72cfa1ec42b68061154e11748f140b784c6363c222806905d211a4193929510f22ce43fb850905ca534c2aa805880d3205ca008f3d172603c41568208801700ec468800100121e9427880690f0622b40058c3f0c3a035405b85f9198e03e488287db027225cc0218b6315ad04e661f8106816f13c43d28783115a30fc30e84690e460f440288acf069236f42ff9105016d0356034800911a200ec234872300020f440288819016e22b43c184f10b86000440b88d1001203544828fcc816f2c845b18b1a801711a439183d100a222b43d2878309e20dcc05e8b21143617e42e185530c3a261c4a0841700162b1c06a8cc71fc603e44549105054602dc21f81390dc2201418d823505f904e62fc8a1b0f4a0e940998bb909ca19543c7862d0bb22aba099c80506360f4a05bc5f901121b940a885470d15002e45684f10f4a1e0c05e8a1b0d02259c30e85c30bf2098c06a8cc701f20a040058221004e0db455780b70ada34b458940d5902e4f5c53186e509d9014645687a50f0613c4001881f1c5e34f47f294db036627fc2e185530d0218744c38805129a105c4b391e5112608ec17b80510bfe0c2411088b50ec20da41b6854711a6208a034c001007623441e8846905d201a406a8ac71642286c0998add0e760d2452480ff08ee4f82099c2e901aa286c01d8b2100d22b1c00084f10f4a2344004844511fa1b4443380f30c8e154c032861d132e04cc7f18cc701f222a42888f210ba60dac26488d32a5a45ac0d8800482670ba440b93d714c63cf40cf8b9300320ab420340d580d2000401d88d107a200243918469103e38bc099837306922f3c06a8a49007904ce1e8872308d2313c3d286d1025b13c40798121903e536c0d9898701de10f417b945f0e3d035627887a513d62ae43688867198e041a034c2e9000213c401d88d10012098c0348b211436035456e887b10ce218c3b0810681ab0ba4004800111a200ec0348a1b1642098c27887a5088a219c32380d5198e2234083c6810c3a259c07c881d0ec61444110836c81ab0ba440b93d71e7a027c07886a127b101a613184f10f4a11a440f8e2f00a60d24132887b179e219c02a4053903e536c0d9826309e21e941e8872308d2313c079897d130e26cc0778327087a1bac3238721111a0f4a01dc0090002014c034803b15aa234408b8b3f06921e0c7f2870f09e247941d58c0280d30024468811700a600ec30a83d100021c8c23487a50f0613c4456806901aa2b1c39d8a1b15ba08dc2e1834906fe261c4cd81af088211dc0458dd91ed61e3c083826681ab22b42788783103e3f94a6d86e901aa0d241328bcf150d03564f78ab10b8602fe4c3805080d322b42788783022e098c06a8a1b15ba18741a48871017e2abc0348b130cba024a05fc3490b861e9405f8026822f112c83740d584c622b427887a50f060f443918469103e38bc7f294db0dd2029c4f78a570b861c7c4d98720814f13c408b405380761854468800100121c8c00382e901aa282c56a8b3f00a62afc3d98b7b23ca21ec1d58883083a048443380f318061244269859124d21fdca69855524b20f9c05383e88247103c2868db3033504861748b3f16721fcc1d189e480a700ec06a8ad506920ba459f8a0b0c2a0004004872308d2098c0908aa7217e1984070840d0816033c21d843910ce03cc492895709221c6c02a812f0f62014a090c2630076035456a82e9167e282c4688001001211a4003809f28022ce403483a30da20b1c58540d5801216fc46882e900760f44000872308d21e9427881210246286c5638add0e7608dc1a493e110f603b40d7847719f23f8c3c7876109aa219c079863d0aa6255c320866d1116271406a8aae824718541e8872308d200f671787a5103e536c0d984f110ce1b4407a834908722f3c4fe803d046e21ba090c00109e21e9400485bf11a20ba401d82630242286c56e834910f6048c04f8aaf173a219c0798681017e462a091c2e9000e061c9cd81011689048613184f10c2a0f443918469103e38bca6d88670da203d408bc349179e00f207ac9ef019303cc077403b91a20004004915300762a9c8ec9153154e02f459f8a0b0e4611a433080e101921b440798abf12ae1c6c27a8129161603b43358692807723448a98009017a)) (q (ReplayFast.packedGroup 6 0x40be8469010a00dc5528abd162e006c584894317ca1b44070874f0965010600080070bf2131200dc001000e05f4001805b010a00dc004805700e2006a01bc0090002001c0be800316a2016c042805706e64e7c23488bf00361a1c01b84f11042010403380af06f21e5c2e593ee80cf021c36f8b970cca28a2020ca9f15421b64033403795562c3c5618971163a0134903837914f23dfc52b401b88d21ef4020867502b23eec29e81271f1e16143048037038211aa004c003000e05f4234811f001230fc00d8082819b0eac05bc80b008b03cc402401b987e2d440228015816e0764567400980062d44003805b000224240be83c500122b9c58b8c1324aa12d40768257024a3b3427d8557097e133c3b89259077a1b12004c007000205f4484800316a2002400d811f00b611a4045801500ab27cc06a4015800e05f40018b51011611a408f8189078a000448484451826495425a94d104ae0e3476681cb09f6155c23d84bf0b961db400a8b0480370f1423487bd0082111460984b529a2006c766838d099a04d409883f31f75002608f8003000e016c000817d08d2098c02a8085187e00245998ad316122c5c278834923ca0eac3d8880b0e1e0234402897f0b860c9c40081da8013000c003800102fa016c0428c3f023e01541318469019a02dc56687b1001103565a8947f00ce2b82066c00316a2001c0be808b88d2047c022408586e6432478a879515ce205c66640558006001c000817d095630fc02a808396662b4c58b80f300f747941ff405580062d440038001095630fc234817d00b601140ec86b501e620843ca88ab1e42040a001c00306820154001800702fa11a40418687273e01ec045808515a62c245528abd10f603cc14684f4810b021405bd1e5075602ba042c82109e22a6455880851599022e02a800300f60f340418a51273e001c000890902fa1dec599941715b22b0c2d18349110a0eac2378b7b10622d0420e84470fee29fc7ff831d03960e3203dc05500f6022c03880031ea22b9c0038909000221541f880fb1be21cfc3508b310fee02ce7ff85ce81170154041807b273e001c00186871ea224240be80c1104213c454d8ab315c202162e58eb3015e1b7c332407b800601ea041c0550002000c003890902fa1ef46fc84f7102e1e7471694db061e10743668073079a04141c68751036e0462039c4f70f7a334c62f863e80ab000c7a8800702fa047c000800708d2015461f91130d0e01cc278808323ca0eac43d80af15ce2af402980f30922134ca6d92690d9a1fdc3fc84bb1661020e5698ab1159a172c16480b31d6606cc0574073800e2ccc56c80731586168c1a48b7b0fc6221449086b9063a1f9c48f4055823e001c000846922a61bd4a4f8ab313e61ecc7988ae10606172c0338eb30dbe02ba001c00100060e643bb800e8007001c0be8003000213a42348c3f010602141a491e50756022c0578b090f620152057c4f10b46023a02ad1e504c60152047c821100a51dc2e1408b977e37e411688170706536c07686c2810b001c278805b000213a42348ad315922a642d188210cce22fc0458acd0f62172c13184690f2e199436f85d5100a448c2e180850f25022e27485ef2b75020e00084e9187e016c3df80070ef611a4599843715b22bb423785a3019a0d245a080992ca622e40428a7e8007001c001817c80e7023c59940038002020427487bf08d2016c61f800309e201cc3d88b09159a2b84410846f0b461f8c1cd8805161a170cb298801117101ce61f8081023e098c004806d87560e6c02ac87b0061014e7f28783150d00c627880f310ce002e248805480132b4c56685cb0592071c0594003800213a461f805b01021efc003877b08d22ccc56c8b0f15da11bc3318b41019a594c45c86910fee12ea000c009000e002c1cc800f00060d041db8aa703de000459f89051472114419a80bd056e4bc419c8ef50b7a1cbc20c400180060024005800f06820edc55386c116320dcc0008469000e15b403696b51616016c8cb8ae9088a014c37185f900620de406a40539416027c0348b390fe6213c94a87fb1be21bb440a89988007002c007800906820edc02980730006020c05e8aaf164217e42b68b131a5a03b47524083822e1f0a001c00b001e01cc02983b70682000400480030106022c69e8aa081170dcc2b68d3d115a13c44ff8b05103e0f443d2872308d2536c71689e10dd2295c40a804b0aa626c439040838016003c222800922a618c49fe85d70dfe13e42ac8635097e17cc35586411a7101ce005800f001201cc0418341001e0024003805b034e2bc42b68a391c21020e1a086c1076e42dc557407380a6002c1db83b5001e0024039834100b6069c2b680ae80e7016c238405380160edc1a0800f0012001c174807300a62abc26d809f0ada524a029c00b001e01cc1db834100020dcc00480030106207c0298e2c810711148a9803b155101ce1748185001600043d2800f0012207c04580832a261bb4375834106e611a402d81a70ada38b4570807314ad022e00780090b7e144c0d3403b821608242d782d70bb5002e46883d10002002439184690076002c58c80b70bf204e459f8905089602f456a8349027e2afc5bd87db0f061c3c0a18e13141601944d080890e4e262c4a9861d157e0d242fc80ff01161104a43837f01fa) (ReplayFast.packedGroup 6 0x32c5898b210ca2286c04f88fd168a33ac1c0831e8037000400a800301964adc00d80370087119c03f8783159e0bac2fc84f1115a010c3a785c3092100de00d80010006032c95b826308d2001c02d8467006e13c407986d1013e219c00587b1159a01ec582400b92fa0c9c01d83ab23ca002a01dd3e7023a2b5a01bcae10f6200da00dc0010ef6001c5098287163a016c57690c915b2006c08487468037001c000828700b62bb48648ad907362c745098003013e2d041bb935d111a1aca00ac015001e0d042748000802b019c00d803b002a065c043807f86921c3c2788c3f00fd022e80384f70e0635ea043d1d91531019e000800300361a14693801508ce16fc01d86150e4611a402d84f100ce2abc5898add15e203848fc8b9d069221ec079886707e2255c30e89c500aa2594094822101da07ec0fe863f06fe13f420e81e880cf349c02d84670002000c3918469000e01b434380670756479443d80f30062255c24888050e36536c26991cd10fa1fdc3fc80870116015455482010ef9022e54f817704da2e72043ca9b00aa2b82041c04d0106170c042c8010b8e147c2ba82448107124440280d729b5019e079806680db349c278846700061c8c234826300da1ec45668a9f02ee0d246fe80f310ce255c030871b025d01b6131846901e61b4403383ab23ca00c2033c6d112ae1c6c4d9805b15320384094804901ea06c43f886ee806f01b4564401b8002444c00d803b002a00dc50d8b1315ba0d243c1870f00b613c403287271352254c2f986ab0cba182c64a860d0446208c5b9858a806f001c00080032226019c43087831fca13c44568c3f006e01fe8f283ab00a500de4568c3f09e21c9c4a9806513522b3432e85f30d5627c4306860b192a00da033c07300cd01f60798ca523ca0eac4368261100901ce35585f31fca33b4038c0f323ca0eac402406781020f243368acd0be61aac32e860d192a147c0698ad70fee0c045d582928037000c000801500ce016c578801b15b9019e00a800700060004342866d086a13f4349950709fe06a40338687187e07bc173810d01da00ec430807100e6006c1d5918115c22acc0798491100a536c26980d704d221f2039c43509fe1a140038ac929fa114c3b982d527cd01c634281d300361974566406787921efc1998580807700540038ad9169200ec03391d91555019e003801515b22d2401d800100c71a7488985928077001c1a48a1300021854001872308d21a142df805b161e2bb400d8aab0cd2097c06780e10da20fc4205841d087210ec5ce80710e4e170c4ad880500aa1c6c2cc8ac302521efc01d80ed102e18fca6d84d50b36019c03140718d7a17aa033c81714261c8c30e872712ca256c110871b040607fc09787cf0a322d0430981411755018e10b86690a36130411184c70ef2009c3fb82031ab6180c17c403b8f7e47b46a192fd207a32a494d401b8cda10d434984fd09fe0434a8381a9113e0abca7e83e7042e2e0200ac00100064abc00a801b23b200ea02ec6e9009f3dfc903403b93ce2abc02d8fe50be61aac3c180fb0a3e103420587f9001201943938d271352254c200860b006f208c1af804e8037000400192af002a13a41b98615000e1c8c234868500b6006c693939f006e038436880f312ae01545598ac7088a012401d80ef22462b0202ac0e10b4213d2024c9570e36536c9038129035e124201bc4f10d0e1c8c5898ae1156e111407086d110ce00ec7d28553161a58b449887f919b61c7c5ae91cd00c5006e27892af06e611a44f38aaf1536111401d8dcf15521b440798e2d29b61fe464a89870366044c21e4015800213a40038003282e454c55591d922a62aac22284e915861a1401d8b0f01c24a24076805d1b32503c3a640099bf24b9c03940038002000c1748015006e002452884670036000c00a82e900e200dc00a800100060024528846705d229cc77680668013003c17480071ad6016c2a7804900121512024c7bd1bf213dc981885d0f3a0f541168ddf27cd006e024801b00e100de01b8b51002a000c174809b00b600260048070806f000c1548000802b000c17480010ef6005401b805516a2119c02d88ad0092006c2788ad3162e2c241a485f916f21e0c0328553134226a44a6808908021aac69d80b910460d5426186e10a8d012600388ad16a22ccc5878971163a14d46e186a5009229fa02ac001006e005408f800305d22264233805b115a0154278806715a60d243c18553080217cc07486ab129a208c1aa851f0a7e01f45984067800e13c417488ad00b6119c00084690d4e370c6ed88010b86019c173808707aa29ec39985cb1d760a8457040678d4e0bbc40281470e5a367c68981a5290e2b3202ac2e911321a7201bc00100060aa45a882e900b6026c00d8ae7162e00a493780df0541006e174805b0011005600182e911be0004285801522262d4447e846700b6026c45684f100122b4c58b886710c61aac3058065095a573200ac00305d200043de8f3116a2016c04d800915ce459401484b5013a3c62004c8ad0d4e14d46e180fb1bb60bbc4008c2100fd000e004800f00020d0486481a711aa0004004800f068243241db80070e22000c5a8817d08d2022c02d80548013000c003817d08d200249cf801b01064e7c003817d002a3ada00dc00316a2001c004939f00b6))) (q (q (ReplayFast.packedGroup 6 0x17f43a8860707da055c2aa86ca800b432423a400380022cd40038b4b168e2cf440f800b000e000400193b716962d1c59e881f12122cd400286b5001a0dcc1e680fb1c5a0fc420e849d093607cc448400d966a1ad44848adb10aa0fc407d4005800e000400193b7168e2cf45a58b35142e454c002400380022d2c0038b47167a207c59a80030017333458f400380022cd435a800b155a3474577800315b63bb400e400380022cd435a800701f6102c3688b4b168e2cf450b88670b86000a005c001166a1ad45a58007168e285c234811f0da2002c58885cb19ee195c28f86df1002200c53d87328017000450b8007168e2d2c59a8b3d02ce001656d80f300071f8c8f28881100900060028003136e0002002c005001e00fc0004005802a001c0018723000211a4005802d000a2d245578a1b16422b1c32a805b15e213c447e93d923b203cc84980e10da2219c350895721a2019402a81df132e2c4c09484c9047203b42528fd1088a3664366819a800b00b4005801500061c8c002800d27a202942f9809b10360104024400d800a0054005802d000e21842348653115a4e7c006827b0f0613c402185c300822a8455c8b05009a0174027400d963a2aac13b85f90dc627d43c0881b0019001600080030e460054005802d0096001c23493d1273e019c2788027006e0014024c80b09e24e7c2858071010d00ee8f28044806f4f44003939f15422b3c55c827106920eac8f2887b00ee03cc0708b9d10ce1ef44028049125201ac3fb91cc804f001c03384f127a24e7c00080030e4611a41b9806d00c200163438677004e00dc446939f007617c435486b30e9e154c4138379102a1e5c71680050d9a4a542dd82f70fee2aa413982d50a2e079c73786488077202c02680850076170c0274027952e2adc9b182f921261aa436888b5095a33ec101802680c313c49e8939f08d2142c3de8159010601ec3d98a9701e61aa44ab80610e36478a03dc50b0e2e01ea041c40d1c32375439f407b90164d8c36886b3095e1e5a036d3d1000e4e7c4308aa101e60384368895700921c6c07781291c5a06c42484067a7a2001c9cf800100061c8c2348b1d15562b0c9ae806719e2424c07086a90a562b64350844500da1acc2e1806506f2255c4cb86cd0e3604a40768d9900aa1324252819a80db102c0a9404b800e4eb4025806c80ef194c278939f15422b3c5828ab9069243dc8f2887b010501b6329939f000e2184a4f93ad15662a6c57084f11016013401d8085009e170c20680dd01f606041a8404f8922201471688150abd00ee376804e805b00b400a800700762d2450d8b210bf2016c3c184f1115a019439389a912a6191c355840113e232549e7882306be017e11185470dc2162a01dc02d0016005400187230076017c021850b09e230fc03f808680bf00ec003800b005a000c0f780150e4613c402f8f8d0ac5017e00388ad10c24eb44f9804b012a1b8c1bc8076807700b40058015000e2c74a0b86e300da0f145f08c12805b000c0f7800b00020054003872300762d2450d8b21158e1ecc02d8af100362b741a4887b00f62c4c32888fd00be33ac0798381100a26cc82f8dd904661bc4016407b800e2d240058ac70f6621ec1a484f100b62bc400a8b211436000c391850b01e60e0402f88051c0604ca02fc0151642191c47e80071692002c56387b3000600042c890db134e227c07687f727360b542e484b88077002c00a800710c2017c03d808909e230fc01d83ab23ca21ec063808d00ef001c9d693570d6500ee0038687187e13c4430800100062b3c1758acd15922ac4af48ceb0e9e03cc36886b30922154c40a8e2d000a00ec20e87f70a120b542a6816900ee2d9a044c07b00be000c00580150e46142c2788c3f010e0eac8f28089011b02dc00391e50756000c3918271110603cc20e849109a62014a6d88770b221b343fb867f0a9a4fec03b855d02450226003804b2759021e5678ab1043a1ecc01b407b80be0054003806d95b2019e1a48007163a284c143935d0e1e218c188856f110a24ba02fc0070016218400080030036004a025c007293e218455984f10f6627cc2858647006f1b4438b401b878a07bc60984b50ac6495492c82570b5e091c766400d86f2295a005c01b00020054003800b16922abc590805b09e22bc4864823915ba58bc589834901ee37f46bb8b210caa23f4675817121b6017c2f3400b80360054000800b256e1dec23493d1014a17cc233805b0dc6003440d80f306f21d3c402400b800200dc95b806708ce002c8f280cd00d9002e234800104c61efc01b8003256e019c025865309e2119c0038acf159a2a643d895e901e6219c3688a4d0d66002c35082e701e1012e32984f100b6119c6b7829515c22a6c57193d5110a204442f87b1232e37f48c0808d100a08b44bf85c31b960c9c02540678002000c95b803704c61c8c234850b27a2119c27880f310ce1b444ab80610e36478c54c807b154100de00087bf000e284c1438b1d1556016c57690c915b20d2407b83ab10be0e6c6fe8099230208b46e594db0dd61daa00dc001002a000c06592b704c6001c3bd801b1692286c5898add16421ec41a486510e1e016c2788af1006e17e43c1827b16f204f42e180650aa6266c4d4894d01122014701905f1bb203f443c929502aa234c7e58688806f) (ReplayFast.packedGroup 6 0xd4007826308ce016c0028243001a2bea007c00702fa000400b800309c213c461f89cb0eba168c36f808f23ca07e456540058002001c92289df15fd000e002800702fa003c131800100060f447d887ad00020f3c00b939f06e6006c41584f1103e38bca898801083a0e3c11683090f1e22d4387893503f202d457c400f800e05f4000800307a23ec40008017273e006c41584f10f4a20040068af9154a314c50888b5016100367179513036613c42d180ad03f202ba002c373000e05f408f8005003e142c007801f0002005c5a88015105613c44dc9197189a20045088af8800b0034003817d021e00840008017000e0064415801b1002200c0028a0715f23bec58490890b822842002c00700025ad400284971c5a536c20e86cd072e3fa431f40218032000400b80071056006c27888010042281c57c8efb2112536c2cb8a1080430014a6d86cd1fcd00160008007000900660008ab5008e2af2006c11f06e6001c0be8263001a0064285801f8002046c010401b8002001c599914115fd0056003801516390066003817d001e001cb5a800116a213c400a880b0032006c5058afb165e4d2c0d688088037000417880a303f20d8200ccb0915022c2a00ac00109e22c5c4ff8af50b4607e443f808e801f001c59d8971161e008c58e400d8002001c0be9249083a38b477d8005a2823c72001c00100b6094a000c003000a26dc00182e9000e000459a800f0006001442882e9001a0a8436684ec801f19ec6e1400580022cf400182e9000a003c58f85f9001a02f456d8349002a44145a14015800a2d8c001400f85d2000408b8a7515de2d0c3af85f32b110016000800305d2001c5a38b350d4e00140078b1f21ea2d445498b1f0be62cd450b8d530d6e370c400880300ca265c7e884c8800b001c002400f80060ba40008b3501220004003800f00060ba459a91f71f1a0392007c00305d2000405d8b34800b19ec28f4003800e00045a58b47001e000c58f86e3143a2d0c00c94da8007000400780050006001c5a3801b1696285c00a8adb23ca536c37386e9008900560458014803700045a58007001e2d1c50b827f00321ba407984908033205c27640158d5617cc9578aad1a4e31fa007c00700022d2c5a3800f1686005458f880b004e00045a580191622005458f8007168e202c00f8ac50f6a003c13f800d07a22d0c33d846919b61bb48918a57102a21e200cc001003e005458f8003000a001c5a5800f001a2d1c01686ed0dd6006c00c8ada80371ef4222801b00ae00bc12c96332be900be0ac84450f7a3b3c0618e15046100b600080071696003c5a18cdb168d007e0008015163e00140038b4b001e00345a18b472192007c56d402799b61bb400c401f99b61bb43758019942e00ea00ac003000a00040038b4b001e00345a1867b0e462d1c30a86851622005456287b50032479466d91230876279200cc61507a21c8c50b846919b6032489140158b7e1efc8648015013a2224b088d5101ce0fb200ac7bf2c2e13f4363816901ce0064112848c801f0014001800d004e4964007850905aa227c34d400f804e4964407909f0412007a002c00700022d2c5a38b3d001e2c7c69e8001000e2d1c5a5800f00b62bbc58f8b3d00060054588800514da2d0a002cb1f16222d1c26f87a7103e00145628027005a2b6c11b878e804f16bc0134005968e2c7ca8986cd013e001433b8209004e016403c8adb03da075c9454027901a15542848526802b00040038b471696003c02d8b1f167a000c2348015168600bc01383b91016057a017cb3d13222c7a013c0011686001c33d850b163e2d1c59e881f15b615b401740158a1600040038b471696003c02d8aef163e2cf440f80030e46285c0138ac5077200540168adb0da238b421d8fcf01e6202c099402da4b20164156876e802b16bc00a4027800a082400a925900f2007e0b1943701e10056406842c801f00045a58007168e2cf4001800d003e00540078adb22a60e2a00fc00700022d1c59e800d1696207c0018015001e2b6c00f8b4318ee536a00fc001000e2d2c5a38b3d103e26f4366866b1cbe18e431a82b50afa13bc1598985022a332c0c6801e802b001c0008b47103e16fc00a801d004e052c3174027803a103c3b4401d8b7e0f9200ac67b02022d0a007cb4b142e003c37386e90075003ea898b4a801b000423a400b8aba1822002c80f05c9000e00180071212000459a8b4b168e285c00293b700162c7c5498305199a003456d80f3091d003622280010d6a001c40b8b93053606d41e2926f1b0200e44068da48017001c0008005276e2cd40018b4b168e002c42083f1001e2cd435a800d162210cc28f87f706e900366fc8105175611246d9400b800e000400293b71212030459a400580022cd435a8003000e2d2c5a3846900162a4c5a8800515b61c1c36884870e59002e00187bf00022cd435a800712122d2c5a384e90016016c577800d01f60fc400a8b110cf210cc03a84ff113e0f9c1f496330b61005600387bf166a37e47f58bbf049e005433d88652a7e370c04e96110ea20444a4d83ec802b2ab41908eed0b9a0732006c001000e2d2c02d8aef168e02045888433001a003e33d91a8801b0f2445885cf0d2212ec71b82dc80171efc59a8007168e205c13f8df91a864bf48f6903d16224a6c219918d0b9a)) (q (ReplayFast.packedGroup 6 0x142028003000e03ec35087f50fee004c007817d0efa4e6a007c2e9002600040088007000a003c278840501f61fd42bc87f701561a840018a1110ea00543be867e80270004008800f09e2001420280fb0fea15e4055805b030a04ac571400f800e00040028405002203ec3fa857901562d2458e89b9001b21d44ef87370d7e2844215800e80130ba40018005080a0004008805b0fea02ac3fb80192a8e004c00b800d079e05b416a8b451a4a2aa400484dd17ce2c3445a82f8803300040088005080a001c055805b01f60ba45a48aed2992277c00b80090a0610745618b0f079e2aac1c880e101da4a22002c0010006001c57f89f700321ecc3d88ab515e60014565801b0d56016c56f807d1606325422f8afc80370014003800100222bfc36889f705d22c0c00d8af500de13c4351401b80020ba458180051596000c0038aff00321ec457987b3156a27dc04086850bde2be42378afc800b0004001800715fe00643d88af30f662ad40028f1523864b4c05484d515ea01bc54e85f10c5231d407694b91b1a2f7200cc00700022bfc001801100b62b7c00c8acb00361aac03f851f192a2c0c3fb8afd02d6059442880d123d2096c746401b800200645658011000e2bfc4fb80f312ae016c56f80050e1e000c1748b0323ca0eac1ff8031092202bc4028af504c6134c57c8591118e49a457987f70ff201544648a9d1ffe0df200cc00113ee001400880070e1e2bfc27888670e4e254c03289a900b62b7c00c86ab23b227c42f9851f192a2a741f887f715fa006c57a8a61279e017c411401b80063ffc00082a91606443c3468af880330004008800700b62b7c57f89f701e613c4002870f00060ba4581801915ea01bc4dc85f10e9e2be43598491102a38b494a8879083a2bf43fb867305a9006600082e916060044003805b15be2bfc4fb80f312ae219c002870f00060024579800d153a428c00b8ab512520ff402a401785d2000c00381b9012d003609d869f08ae1a42004c00900050016003800115fe000c45b834b06922b7c56580050f461ecc3d88ab515e63c5412891c301424b4c6c6839709aa4f440718af4800b00041a5834f069a22dc4fb800715fe13c443386d10c3a1c9c4548953000a1aac4f880c506be12a43084005800227dc00388b50da22bfc278886700ca26a41a7834d0c3a22a407988b705d22c0c0028af500de26e4405874f0d66124440a871f252a130c26b8549096d00161a7834d000227dc003834b15be0d2456586d115fe13c4433861d1152129445b800506be0034678860d153a140c296400d80020d2c56f88b506922b2c1a7834d13ee001c3688aff09e2219c30e88a9094a001445b800311a620ac342850315e60be454e4005800e000457f80fb1be21a8435a8afd00322be2001c00100060ba40df800d000200140c5800305d2001c57d8aff13ee2b2c1a487830e1e13c430e89950d56024c398865d01b616a2002c00500022c04006c00d000500160018005001b35c417440058002000c174800715f62bfc4fb878309e222b430e800515ea1aac03789f114c20d7c04940058006001c000805b15be00a422d82e91ada243c38091d9251a0dec1be8a9c80070014001805b15de002c002800116022cf40038b4716962c7c40f8a1701e607e487f880b1009002e00095611602001c39f859d1ae219ec35085bf00160062002c007000200340c58005167e2d2450d8b0315ba1e942028349084e03ec88b870f09e21fd441e8801002e18742e18dbd12ca2014110823701b24222002c001001a062c0018723000e001400e8afb13ee2b2c78e801b14921aa436880a6803b0014006801d1416090c56a401d880a00040c5881f0f4a0c8c71794db01f610a421586bd0d7e27bc30e85c3126a1fd44b289750f1242242219080803700040c58afb1596016c039803c800b0034000818b000e284c002400d8006001c000800d01d62cfc5a48a1b16061e9420280fb00b61a8427887f515e21fdc9cd8801002e1aac35f85090c3a149c2ae80191642331c08380f91fc60eb200cc5bf003a173c0cd8cc3044e39e200bc02508f206042e1400d800200441b9800d0032000c391800109e2005c5058afb1632219c095401789e2207c3d28e2f29b6006c202859d0fea46e40558579042603cc5088975002d006e71787a500b600044fb8af500de0144446812c8033000c391800700022cec5098aff163a101416886a90b3a1cfc35f8a11068e46e4007c88f059a1f5461391be801b000c000800d003213c40078a0b15f62afc4ef84050e6e219c07983250f6600cc248859910f9003e278881f0f4a38bc00784050b3a1fd405585790066084c2cc80178162422400b400f800e0004278886106e61c8c4fb8ab5001e1b4407980bf0a050066131800d0006000402d84f10032282c57d8ae9080a219c10984db217e1874553834d12ca0884613401989e2098c1b98723103e1e9471794db0d9a144c00784050b3a1fd405585790066084c0588017894e4202007ce2f0f4a0004278805b13ee2a7436880f323b20482006c00700022bfc2028a1316760dcc001805b13be084c6b8859d0fea2bb48dc8737083a140c35e8aab00d2309c2bd94db059a24fc4a087d504d629fa001c0030002070a001c00702fa000400b8003001a281c3ae400d800e05f400080170006) (q (ReplayFast.packedGroup 3 0x17240f285272b324e743ac400d80220034009800e802300440048005080a03ec3fa8015002f1aac17440158fee1a84001800700324e6c35580b28023005400b8009000a1014000801100061dec00380fb00261a843fa9141187e04dc3fb801b27cd005e0048005080a000c0038ad9002e0d245a4825f00c60ba200dc77d0eb900665a48a1b15ba274c578401791be002400280010022001c509924513bd00560048d6f0002237c4778005080a00441b5802b13bd00260048d710009004e00284050002004407d86b109e202ac39b81f900a500360028405000200440038a13163a37a4236859d001a1cfa004c00905d2) (ReplayFast.packedGroup 2 0xc0009561000a14845a540058002000c5808005000e2d1c58f8a17068e202c0fc8044800b000c02d8aef0002000c580859d00161ad459a4003800a101407d8017000a001c00087f50fee101407d86a1001a0024001890b02fa06146b88add27360d2416a83bd206e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314595 : (runProg 6 (evenMask 217) (s2314595,get4 s2314595 0) p2314595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2012 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h42 h59 h62 h64 h114 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u106 := (R u42 Z2117 42)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2314595 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u62 Z2767 62),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z800 1),Z3920,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u26 Z1492 26),(R u57 Z2083 57)⟩,⟨⟨(R u7 Z292 7),Z2886,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z984,Z4000,Z984,Z984⟩,Z1620,Z2283⟩,⟨⟨Z495,Z3298,Z495,Z495⟩,⟨(R u71 Z1142 71),(R Z4099 u124 124),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1794,Z2414⟩,⟨⟨(R u6 Z648 6),Z3583,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1345 u59 59) u155 155),(R u70 Z1941 70),Z2606⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2812,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z868 u50 50),Z3940,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1537,Z2185⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2906,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1028 u5 5),Z4022,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1638,Z2329⟩,⟨⟨Z528,Z3328,Z528,Z528⟩,⟨Z1176,Z4131,Z1176,Z1176⟩,(R Z1824 u164 164),Z2434⟩,⟨⟨(R u7 Z688 7),Z3651,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u26 Z1379 26),(R u7 Z1977 7),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2834,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z919,Z3960,Z919,Z919⟩,Z1558,Z2223⟩,⟨⟨(R u1 Z382 1),(R u62 (R u57 Z3112 57) 62),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1065 6),Z4043,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1693,Z2357⟩,⟨⟨Z576,Z3388,Z576,Z576⟩,⟨Z1210,Z4158,Z1210,Z1210⟩,Z1860,Z2471⟩,⟨⟨(R u71 Z727 71),Z3810,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1400,Z2017,Z2679⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2854,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z950,Z3980,Z950,Z950⟩,Z1578,(R u42 Z2239 42)⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3227,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,⟨(R u70 Z1102 70),Z4078,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1757,Z2393⟩,⟨⟨Z613,Z3488,Z613,Z613⟩,(R u26 Z1277 26),(R Z1901 u69 69),(R u57 Z2502 57)⟩,⟨⟨Z769,Z3900,Z769,Z769⟩,Z1456,Z2049,(R Z2724 u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2782,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z808 1),Z3924,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u62 Z1497 62),(R u42 Z2135 42)⟩,⟨⟨(R u7 Z296 7),Z2890,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z995,Z4006,Z995,Z995⟩,Z1624,(R Z2301 u173 173)⟩,⟨⟨Z504,(R (R Z3311 u124 124) u126 126),Z504,Z504⟩,⟨(R u71 Z1150 71),Z4105,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1798,Z2419⟩,⟨⟨(R u70 Z661 70),Z3609,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1353,(R u70 Z1949 70),(R (R Z2615 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2817,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u114 Z884 114),Z3944,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1541,(R (R Z2194 u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2910,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1035,Z4027,Z1035,Z1035⟩,(R u1 Z1647 1),(R u42 Z2334 42)⟩,⟨⟨(R Z550 u140 140),Z3355,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1186,Z4136,Z1186,Z1186⟩,Z1829,Z2440⟩,⟨⟨(R u7 Z697 7),Z3670,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1384,(R u71 Z1993 71),Z2654⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2838,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z926,Z3964,Z926,Z926⟩,Z1563,(R u42 Z2227 42)⟩,⟨⟨(R Z391 u137 137),(R u57 Z3122 57),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1073 6),Z4063,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1716 u50 50),(R (R Z2380 u106 106) u126 126)⟩,⟨⟨Z580,Z3425,Z580,Z580⟩,⟨(R u57 (R u26 Z1220 26) 57),Z4164,(R u57 (R u26 Z1220 26) 57),(R u57 (R u26 Z1220 26) 57)⟩,(R Z1876 u5 5),Z2475⟩,⟨⟨Z735,Z3818,Z735,Z735⟩,Z1418,Z2025,(R u114 Z2686 114)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2858,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z957,Z3986,Z957,Z957⟩,Z1587,Z2243⟩,⟨⟨(R (R Z472 u90 90) u106 106),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,⟨(R u7 Z1113 7),Z4084,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1769,Z2398⟩,⟨⟨Z622,Z3498,Z622,Z622⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),(R u6 Z1912 6),(R Z2511 u50 50)⟩,⟨⟨Z777,Z3904,Z777,Z777⟩,(R (R Z1477 u89 89) u125 125),Z2060,Z2736⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u114 Z2791 114),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z824 65),Z3930,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1510,(R (R (R u42 Z2142 42) u58 58) u170 170)⟩,⟨⟨(R u71 Z302 71),Z2896,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1001,(R Z4010 u124 124),Z1001,Z1001⟩,Z1628,Z2311⟩,⟨⟨Z512,Z3317,Z512,Z512⟩,⟨(R u71 Z1156 71),(R Z4110 u124 124),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1803,Z2424⟩,⟨⟨(R u70 Z670 70),Z3632,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1371 u89 89) u123 123),Z1958,(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2821,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z902,Z3950,Z902,Z902⟩,Z1546,Z2203⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z2925 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1043,Z4033,Z1043,Z1043⟩,(R u1 Z1655 1),(R u62 Z2339 62)⟩,⟨⟨Z558,Z3375,Z558,Z558⟩,⟨Z1193,Z4142,Z1193,Z1193⟩,Z1842,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u7 Z704 7),Z3750,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u26 Z1388 26),(R u71 Z2000 71),Z2664⟩⟩,⟨⟨⟨Z163,Z2843,Z163,Z163⟩,⟨Z933,Z3970,Z933,Z933⟩,Z1567,Z2231⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u62 Z3168 62),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1086 70),Z4068,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u114 Z1731 114),Z2384⟩,⟨⟨Z593,Z3445,Z593,Z593⟩,(R u57 Z1229 57),Z1883,Z2480⟩,⟨⟨Z749,Z3854,Z749,Z749⟩,Z1428,Z2035,Z2700⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2863,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z975 u148 148),Z3990,(R Z975 u148 148),(R Z975 u148 148)⟩,(R (R Z1609 u64 64) u160 160),Z2267⟩,⟨⟨Z478,Z3247,Z478,Z478⟩,⟨(R u7 Z1122 7),Z4089,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1775,Z2406⟩,⟨⟨(R Z632 u69 69),Z3517,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),(R u6 Z1920 6),(R u122 (R u114 Z2584 114) 122)⟩,⟨⟨Z786,Z3910,Z786,Z786⟩,Z1481,(R u57 (R u42 Z2067 42) 57),(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2807,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z846,(R Z3934 u124 124),Z846,Z846⟩,(R (R Z1532 u90 90) u126 126),Z2177⟩,⟨⟨(R u71 Z310 71),Z2902,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1017,Z4017,Z1017,Z1017⟩,Z1634,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z521,Z3321,Z521,Z521⟩,⟨Z1168,Z4126,Z1168,Z1168⟩,Z1815,Z2430⟩,⟨⟨(R u70 Z677 70),Z3642,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1375,(R u7 Z1968 7),(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨Z88,Z2830,Z88,Z88⟩,⟨Z909,Z3954,Z909,Z909⟩,Z1552,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u1 Z373 1),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1053 u69 69),Z4038,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1670 65),(R u62 Z2343 62)⟩,⟨⟨Z563,Z3382,Z563,Z563⟩,⟨Z1200,Z4153,Z1200,Z1200⟩,Z1849,Z2467⟩,⟨⟨(R u71 Z720 71),Z3756,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1392,Z2005,(R Z2673 u50 50)⟩⟩,⟨⟨⟨Z189,Z2847,Z189,Z189⟩,⟨Z942,(R Z3974 u124 124),Z942,Z942⟩,Z1572,(R u42 Z2235 42)⟩,⟨⟨(R u42 Z428 42),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u70 Z1095 70),Z4073,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1749,Z2388⟩,⟨⟨(R Z604 u5 5),Z3471,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u57 Z1235 57),Z1890,Z2485⟩,⟨⟨Z758,Z3896,Z758,Z758⟩,(R Z1451 u157 157),Z2042,Z2707⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z2881 u64 64) u184 184),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z979,Z3996,Z979,Z979⟩,(R (R Z1613 u64 64) u160 160),(R (R Z2275 u106 106) u124 124)⟩,⟨⟨Z486,(R (R Z3260 u123 123) u125 125),Z486,Z486⟩,⟨(R u7 Z1129 7),Z4094,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1783,Z2410⟩,⟨⟨(R u6 Z641 6),Z3524,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1334,(R u6 Z1925 6),(R u114 (R Z2590 u113 113) 114)⟩,⟨⟨Z791,Z3914,Z791,Z791⟩,(R u26 Z1487 26),(R u57 Z2076 57),(R u62 Z2755 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u62 Z2768 62),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z802 1),Z3921,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u26 Z1493 26),(R u42 Z2122 42)⟩,⟨⟨(R u7 Z293 7),Z2887,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z986,Z4003,Z986,Z986⟩,Z1621,(R Z2297 u173 173)⟩,⟨⟨Z496,Z3299,Z496,Z496⟩,⟨(R u71 Z1144 71),Z4101,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1795,Z2415⟩,⟨⟨(R u6 Z650 6),Z3585,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1346 u59 59) u155 155),(R u70 Z1944 70),Z2607⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2813,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z872,Z3941,Z872,Z872⟩,Z1538,Z2188⟩,⟨⟨Z315,Z2907,Z315,Z315⟩,⟨(R Z1029 u5 5),Z4023,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1639,(R u42 Z2330 42)⟩,⟨⟨Z532,Z3351,Z532,Z532⟩,⟨Z1178,Z4132,Z1178,Z1178⟩,(R Z1825 u164 164),Z2435⟩,⟨⟨(R u7 Z691 7),Z3661,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1380,(R u7 Z1978 7),Z2647⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2835,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z921,Z3961,Z921,Z921⟩,Z1560,(R u42 Z2224 42)⟩,⟨⟨(R u1 Z383 1),(R u57 Z3116 57),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1067 6),Z4044,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u42 Z1695 42),Z2359⟩,⟨⟨Z577,Z3390,Z577,Z577⟩,⟨Z1212,(R Z4159 u124 124),Z1212,Z1212⟩,Z1869,Z2472⟩,⟨⟨(R u71 Z729 71),Z3811,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1406,Z2019,Z2680⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2855,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z951,Z3981,Z951,Z951⟩,Z1579,Z2240⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3231,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,⟨(R u70 Z1103 70),Z4080,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1760,Z2394⟩,⟨⟨Z616,Z3489,Z616,Z616⟩,(R u26 Z1281 26),(R Z1902 u69 69),(R u57 Z2503 57)⟩,⟨⟨Z771,Z3901,Z771,Z771⟩,Z1462,Z2051,(R Z2725 u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2783,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z811 1),Z3927,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u62 (R u26 Z1499 26) 62),(R (R (R u42 Z2138 42) u58 58) u170 170)⟩,⟨⟨(R u7 Z297 7),Z2891,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z998,Z4007,Z998,Z998⟩,Z1625,(R Z2302 u173 173)⟩,⟨⟨Z506,(R (R Z3312 u124 124) u126 126),Z506,Z506⟩,⟨(R u71 Z1152 71),Z4107,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1799,Z2420⟩,⟨⟨(R u70 Z664 70),Z3610,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1356,(R u70 Z1950 70),(R (R Z2616 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2818,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z892 u90 90),Z3945,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1543,(R (R Z2195 u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2911,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1037,Z4028,Z1037,Z1037⟩,(R u1 Z1649 1),(R u62 (R u42 Z2335 42) 62)⟩,⟨⟨(R Z551 u140 140),Z3359,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1187,(R Z4137 u124 124),Z1187,Z1187⟩,Z1830,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u7 Z700 7),Z3689,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1385,(R u71 Z1994 71),Z2655⟩⟩,⟨⟨⟨Z141,Z2839,Z141,Z141⟩,⟨Z928,Z3967,Z928,Z928⟩,Z1564,Z2228⟩,⟨⟨(R u65 Z396 65),(R u57 Z3123 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1074 6),Z4064,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1720,(R (R Z2381 u106 106) u126 126)⟩,⟨⟨Z586,Z3427,Z586,Z586⟩,⟨(R u57 (R u26 Z1223 26) 57),(R Z4166 u124 124),(R u57 (R u26 Z1223 26) 57),(R u57 (R u26 Z1223 26) 57)⟩,Z1879,Z2476⟩,⟨⟨Z739,Z3823,Z739,Z739⟩,(R (R Z1423 u90 90) u124 124),Z2028,(R u114 Z2689 114)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2859,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z958,Z3987,Z958,Z958⟩,Z1589,Z2254⟩,⟨⟨(R (R Z473 u90 90) u106 106),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,⟨(R u7 Z1116 7),Z4085,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1772,Z2399⟩,⟨⟨Z625,Z3500,Z625,Z625⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),(R u6 Z1914 6),(R u122 (R u114 Z2578 114) 122)⟩,⟨⟨Z778,Z3905,Z778,Z778⟩,(R Z1478 u125 125),Z2061,Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u114 Z2792 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z830 65),Z3931,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1528 u90 90),(R (R (R u42 Z2143 42) u58 58) u170 170)⟩,⟨⟨(R u71 Z303 71),Z2898,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1002,Z4013,Z1002,Z1002⟩,Z1629,Z2317⟩,⟨⟨Z513,Z3318,Z513,Z513⟩,⟨Z1158,Z4112,Z1158,Z1158⟩,Z1804,Z2425⟩,⟨⟨(R u70 Z673 70),Z3633,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1962 7),Z2627⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2823,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z903,Z3951,Z903,Z903⟩,Z1547,Z2214⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z2926 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1045,Z4034,Z1045,Z1045⟩,(R u1 Z1656 1),(R u42 Z2340 42)⟩,⟨⟨Z559,Z3376,Z559,Z559⟩,⟨Z1194,Z4143,Z1194,Z1194⟩,Z1846,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u7 Z706 7),Z3752,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u26 Z1389 26),(R u71 Z2002 71),Z2665⟩⟩,⟨⟨⟨Z164,Z2844,Z164,Z164⟩,⟨Z935,Z3971,Z935,Z935⟩,Z1569,Z2232⟩,⟨⟨Z421,(R u62 Z3178 62),Z421,Z421⟩,⟨(R u70 Z1089 70),Z4069,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1741 u106 106),Z2385⟩,⟨⟨Z599,Z3446,Z599,Z599⟩,(R u57 Z1231 57),Z1884,Z2482⟩,⟨⟨Z751,Z3866,Z751,Z751⟩,Z1433,Z2038,Z2701⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2871,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z976 u148 148),Z3991,(R Z976 u148 148),(R Z976 u148 148)⟩,(R (R Z1610 u64 64) u160 160),(R (R Z2270 u106 106) u124 124)⟩,⟨⟨Z480,Z3257,Z480,Z480⟩,⟨(R u7 Z1124 7),Z4090,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1777,Z2407⟩,⟨⟨Z633,Z3519,Z633,Z633⟩,Z1322,(R u6 Z1921 6),(R u122 (R u114 Z2585 114) 122)⟩,⟨⟨Z787,Z3911,Z787,Z787⟩,(R u26 Z1482 26),(R u57 (R u42 Z2070 42) 57),(R (R Z2751 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2808,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u26 Z847 26),Z3937,(R u26 Z847 26),(R u26 Z847 26)⟩,(R (R Z1533 u90 90) u126 126),Z2179⟩,⟨⟨(R u71 Z311 71),Z2903,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1019,Z4018,Z1019,Z1019⟩,Z1635,(R Z2326 u125 125)⟩,⟨⟨Z522,Z3323,Z522,Z522⟩,⟨Z1170,Z4127,Z1170,Z1170⟩,(R Z1820 u164 164),Z2431⟩,⟨⟨(R u70 Z679 70),Z3644,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u26 Z1376 26),(R u7 Z1973 7),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2831,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z911,Z3955,Z911,Z911⟩,Z1553,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u1 Z376 1),(R u62 (R u57 Z3106 57) 62),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1054 u69 69),Z4039,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1673 65),(R u62 Z2345 62)⟩,⟨⟨Z569,Z3384,Z569,Z569⟩,⟨Z1202,Z4154,Z1202,Z1202⟩,Z1850,Z2468⟩,⟨⟨(R u71 Z721 71),Z3757,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1393,Z2011,(R u114 Z2674 114)⟩⟩,⟨⟨⟨Z190,Z2849,Z190,Z190⟩,⟨Z945,Z3977,Z945,Z945⟩,Z1573,(R u42 Z2236 42)⟩,⟨⟨(R u42 (R u26 Z431 26) 42),(R (R u62 (R Z3183 u58 58) 62) u190 190),(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,⟨(R u70 Z1097 70),(R Z4074 u124 124),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1751,Z2389⟩,⟨⟨Z609,Z3472,Z609,Z609⟩,(R u26 Z1272 26),Z1892,Z2486⟩,⟨⟨Z760,Z3897,Z760,Z760⟩,(R Z1452 u157 157),Z2043,(R Z2721 u181 181)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z2883 u64 64) u184 184),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z980,Z3997,Z980,Z980⟩,Z1615,Z2276⟩,⟨⟨Z487,(R Z3261 u125 125),Z487,Z487⟩,⟨(R u7 Z1130 7),Z4096,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1784,Z2411⟩,⟨⟨(R u6 Z642 6),Z3545,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1336,(R u70 Z1935 70),Z2594⟩,⟨⟨Z792,Z3915,Z792,Z792⟩,(R u62 (R u26 Z1488 26) 62),(R u57 Z2078 57),Z2756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z2776 u50 50),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z804 1),Z3922,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u62 (R u26 Z1494 26) 62),(R u42 Z2124 42)⟩,⟨⟨(R u7 Z294 7),Z2888,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z988,Z4004,Z988,Z988⟩,Z1622,(R Z2299 u173 173)⟩,⟨⟨Z501,Z3300,Z501,Z501⟩,⟨(R u71 Z1146 71),Z4103,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1796,Z2416⟩,⟨⟨(R u6 Z651 6),Z3606,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1347 u59 59) u155 155),(R u70 Z1946 70),Z2610⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2814,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u114 Z875 114),Z3942,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1539,(R (R Z2191 u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2908,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1032,Z4024,Z1032,Z1032⟩,Z1640,Z2331⟩,⟨⟨Z534,Z3352,Z534,Z534⟩,⟨Z1181,Z4134,Z1181,Z1181⟩,Z1826,Z2437⟩,⟨⟨(R u7 Z694 7),Z3663,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1382,(R u71 Z1988 71),Z2652⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2836,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z924,Z3962,Z924,Z924⟩,Z1561,(R u42 Z2225 42)⟩,⟨⟨(R u1 Z385 1),(R u57 Z3117 57),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1069 6),(R Z4045 u124 124),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u42 Z1698 42),(R (R Z2376 u106 106) u126 126)⟩,⟨⟨Z578,Z3422,Z578,Z578⟩,⟨Z1213,Z4161,Z1213,Z1213⟩,(R Z1874 u5 5),Z2473⟩,⟨⟨(R u71 Z730 71),Z3816,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1407,Z2022,Z2683⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2856,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z952,Z3982,Z952,Z952⟩,Z1581,Z2241⟩,⟨⟨Z448,(R (R (R Z3232 u59 59) u64 64) u191 191),Z448,Z448⟩,⟨Z1105,Z4081,Z1105,Z1105⟩,Z1763,Z2395⟩,⟨⟨Z618,Z3491,Z618,Z618⟩,(R u26 Z1283 26),(R Z1904 u69 69),(R u57 Z2505 57)⟩,⟨⟨Z772,Z3902,Z772,Z772⟩,Z1468,Z2054,(R Z2726 u181 181)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u114 Z2785 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z814 u145 145),Z3928,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u62 (R u26 Z1500 26) 62),(R (R (R u42 Z2140 42) u58 58) u170 170)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2893,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z999,Z4008,Z999,Z999⟩,Z1626,Z2304⟩,⟨⟨Z507,(R (R Z3313 u124 124) u126 126),Z507,Z507⟩,⟨(R u71 Z1153 71),Z4108,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1800,Z2421⟩,⟨⟨(R u70 Z667 70),Z3611,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1365,(R u70 Z1951 70),(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2819,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z898,Z3946,Z898,Z898⟩,Z1544,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z2923 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1039,(R Z4029 u124 124),Z1039,Z1039⟩,(R u1 Z1650 1),(R u42 Z2336 42)⟩,⟨⟨(R Z552 u140 140),Z3372,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1189,Z4139,Z1189,Z1189⟩,Z1832,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u7 Z701 7),Z3690,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u26 Z1386 26),(R u71 Z1997 71),Z2656⟩⟩,⟨⟨⟨Z161,Z2840,Z161,Z161⟩,⟨Z929,Z3968,Z929,Z929⟩,Z1565,Z2229⟩,⟨⟨(R u65 Z399 65),(R u62 Z3166 62),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1076 6),Z4065,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u114 Z1722 114),Z2382⟩,⟨⟨Z590,Z3441,Z590,Z590⟩,(R u57 (R u26 Z1225 26) 57),Z1880,Z2477⟩,⟨⟨Z745,Z3824,Z745,Z745⟩,(R (R Z1425 u90 90) u124 124),Z2033,Z2692⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2860,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z963,Z3988,Z963,Z963⟩,Z1590,Z2256⟩,⟨⟨Z474,Z3245,Z474,Z474⟩,⟨(R u7 Z1118 7),Z4086,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1773,Z2401⟩,⟨⟨(R Z627 u69 69),Z3501,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R u6 Z1915 6),(R u122 (R u114 Z2581 114) 122)⟩,⟨⟨Z781,Z3906,Z781,Z781⟩,(R (R Z1479 u89 89) u125 125),Z2062,(R (R Z2747 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2803 u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3932,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1529 u90 90) u126 126),Z2170⟩,⟨⟨(R u71 Z308 71),Z2900,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1003,Z4014,Z1003,Z1003⟩,Z1630,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z516,Z3319,Z516,Z516⟩,⟨Z1163,Z4123,Z1163,Z1163⟩,Z1806,Z2427⟩,⟨⟨(R u70 Z674 70),Z3635,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1373 u123 123),(R u7 Z1965 7),Z2639⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2824,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z905,Z3952,Z905,Z905⟩,Z1549,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z368,(R u57 Z2927 57),Z368,Z368⟩,⟨Z1048,Z4035,Z1048,Z1048⟩,(R u1 Z1659 1),(R u62 (R u42 Z2341 42) 62)⟩,⟨⟨Z560,Z3378,Z560,Z560⟩,⟨Z1196,(R Z4144 u124 124),Z1196,Z1196⟩,Z1847,Z2462⟩,⟨⟨(R u71 Z714 71),Z3754,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u26 Z1390 26),(R u71 Z2003 71),Z2666⟩⟩,⟨⟨⟨Z187,Z2845,Z187,Z187⟩,⟨Z937,Z3972,Z937,Z937⟩,Z1570,Z2233⟩,⟨⟨(R u26 Z424 26),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u70 Z1091 70),Z4071,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1746,Z2386⟩,⟨⟨(R Z601 u5 5),Z3469,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u57 Z1232 57),Z1886,Z2483⟩,⟨⟨Z752,Z3868,Z752,Z752⟩,Z1434,Z2039,Z2704⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2872,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z977 u148 148),Z3992,(R Z977 u148 148),(R Z977 u148 148)⟩,(R (R Z1611 u64 64) u160 160),(R (R Z2272 u106 106) u124 124)⟩,⟨⟨Z481,(R (R Z3258 u123 123) u125 125),Z481,Z481⟩,⟨(R u7 Z1126 7),Z4092,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1778,Z2408⟩,⟨⟨(R u6 Z635 6),Z3521,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1327,(R u6 Z1923 6),(R u114 Z2586 114)⟩,⟨⟨Z789,Z3912,Z789,Z789⟩,(R u62 Z1485 62),(R u57 (R u42 Z2072 42) 57),(R (R Z2752 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2809,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 Z850 26),Z3938,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1534,Z2181⟩,⟨⟨(R u71 Z312 71),Z2904,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z4019,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1636,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z526,Z3325,Z526,Z526⟩,⟨Z1172,Z4128,Z1172,Z1172⟩,(R Z1821 u164 164),Z2432⟩,⟨⟨Z682,Z3645,Z682,Z682⟩,(R u26 Z1377 26),(R u7 Z1974 7),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2832,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z913,Z3956,Z913,Z913⟩,Z1555,(R Z2221 u123 123)⟩,⟨⟨(R u1 Z377 1),(R u62 (R u57 Z3110 57) 62),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1057,Z4040,Z1057,Z1057⟩,(R u65 Z1679 65),(R u62 (R u42 Z2346 42) 62)⟩,⟨⟨Z574,Z3385,Z574,Z574⟩,⟨Z1204,(R Z4155 u124 124),Z1204,Z1204⟩,Z1851,Z2469⟩,⟨⟨(R u71 Z723 71),Z3769,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1394,Z2012,(R u114 Z2676 114)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2850,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z947,Z3978,Z947,Z947⟩,Z1575,(R u42 Z2237 42)⟩,⟨⟨(R u26 Z433 26),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u70 Z1099 70),Z4076,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1752,Z2390⟩,⟨⟨Z610,Z3473,Z610,Z610⟩,(R u26 Z1274 26),Z1895,Z2487⟩,⟨⟨Z761,Z3898,Z761,Z761⟩,(R Z1453 u157 157),Z2045,(R Z2722 u181 181)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z2884 u64 64) u184 184),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z982,Z3998,Z982,Z982⟩,Z1617,Z2278⟩,⟨⟨Z490,(R Z3262 u123 123),Z490,Z490⟩,⟨(R Z1132 u151 151),Z4097,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1786,Z2412⟩,⟨⟨(R u6 Z644 6),Z3546,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1339,(R u70 Z1938 70),Z2598⟩,⟨⟨(R u1 Z795 1),Z3916,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u62 Z1490 62),(R u57 Z2080 57),(R u62 Z2761 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u114 Z2780 114),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z806 1),Z3923,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u62 Z1496 62),(R u42 Z2130 42)⟩,⟨⟨(R u7 Z295 7),Z2889,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z992,Z4005,Z992,Z992⟩,Z1623,(R Z2300 u173 173)⟩,⟨⟨Z503,Z3310,Z503,Z503⟩,⟨(R u71 Z1148 71),Z4104,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1797,Z2418⟩,⟨⟨(R u6 Z653 6),Z3608,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1348 u59 59) u155 155),(R u70 Z1947 70),Z2613⟩⟩,⟨⟨⟨Z35,Z2815,Z35,Z35⟩,⟨(R u114 Z878 114),Z3943,(R u114 Z878 114),(R u114 Z878 114)⟩,Z1540,(R (R Z2193 u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2909,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1034,Z4026,Z1034,Z1034⟩,(R u1 Z1644 1),(R u62 Z2332 62)⟩,⟨⟨Z538,Z3353,Z538,Z538⟩,⟨Z1184,Z4135,Z1184,Z1184⟩,Z1827,Z2439⟩,⟨⟨(R u7 Z695 7),Z3665,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1383,(R u71 Z1991 71),Z2653⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2837,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z925,Z3963,Z925,Z925⟩,Z1562,(R u42 Z2226 42)⟩,⟨⟨(R u1 Z386 1),(R u57 Z3118 57),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1071 6),Z4047,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u42 Z1704 42),(R (R Z2378 u106 106) u126 126)⟩,⟨⟨Z579,Z3424,Z579,Z579⟩,⟨Z1214,(R Z4162 u124 124),Z1214,Z1214⟩,(R Z1875 u5 5),Z2474⟩,⟨⟨(R u71 Z732 71),Z3817,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1409,Z2023,(R u114 Z2685 114)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2857,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z954,Z3985,Z954,Z954⟩,Z1585,Z2242⟩,⟨⟨(R (R Z471 u90 90) u106 106),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R Z471 u90 90) u106 106),(R (R Z471 u90 90) u106 106)⟩,⟨Z1110,Z4082,Z1110,Z1110⟩,Z1768,Z2396⟩,⟨⟨Z619,Z3495,Z619,Z619⟩,(R u26 Z1286 26),Z1905,(R u57 Z2506 57)⟩,⟨⟨Z775,Z3903,Z775,Z775⟩,(R (R Z1476 u89 89) u125 125),Z2059,Z2729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u114 Z2786 114),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z821 65),Z3929,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1509,(R (R (R u42 Z2141 42) u58 58) u170 170)⟩,⟨⟨(R u71 Z301 71),Z2895,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1000,(R Z4009 u124 124),Z1000,Z1000⟩,Z1627,Z2306⟩,⟨⟨Z510,(R (R Z3316 u124 124) u126 126),Z510,Z510⟩,⟨(R u71 Z1155 71),Z4109,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1801,Z2422⟩,⟨⟨(R u70 Z668 70),Z3613,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1370 u89 89) u123 123),Z1952,(R (R Z2619 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2820,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z900,Z3949,Z900,Z900⟩,Z1545,Z2201⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z2924 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1041,Z4031,Z1041,Z1041⟩,(R u1 Z1653 1),(R u62 Z2337 62)⟩,⟨⟨(R Z553 u140 140),Z3373,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1191,Z4141,Z1191,Z1191⟩,Z1833,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u7 Z703 7),Z3696,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u26 Z1387 26),(R u71 Z1999 71),Z2657⟩⟩,⟨⟨⟨Z162,Z2841,Z162,Z162⟩,⟨Z931,Z3969,Z931,Z931⟩,Z1566,Z2230⟩,⟨⟨(R u65 Z405 65),(R u62 Z3167 62),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1077 6),Z4067,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u114 Z1725 114),Z2383⟩,⟨⟨Z592,Z3443,Z592,Z592⟩,(R u57 (R u26 Z1226 26) 57),Z1881,Z2478⟩,⟨⟨Z746,Z3825,Z746,Z746⟩,(R (R Z1427 u90 90) u124 124),Z2034,(R Z2698 u124 124)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2862,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z973 u148 148),Z3989,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1601,Z2258⟩,⟨⟨Z477,Z3246,Z477,Z477⟩,⟨(R u7 Z1120 7),(R Z4087 u124 124),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1774,Z2404⟩,⟨⟨(R Z628 u69 69),Z3505,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),(R u6 Z1918 6),(R u122 (R u114 Z2582 114) 122)⟩,⟨⟨Z784,Z3909,Z784,Z784⟩,(R (R Z1480 u89 89) u125 125),Z2063,(R (R Z2748 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2806,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z845,(R Z3933 u124 124),Z845,Z845⟩,(R (R Z1530 u90 90) u126 126),Z2174⟩,⟨⟨(R u71 Z309 71),Z2901,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1004,Z4015,Z1004,Z1004⟩,Z1632,(R Z2324 u105 105)⟩,⟨⟨Z519,Z3320,Z519,Z519⟩,⟨Z1167,Z4124,Z1167,Z1167⟩,Z1812,Z2429⟩,⟨⟨(R u70 Z676 70),Z3641,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1967 7),(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2829,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z907,Z3953,Z907,Z907⟩,Z1550,(R Z2218 u105 105)⟩,⟨⟨(R u1 Z370 1),(R u57 Z2928 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1051 u69 69),Z4036,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1661 u161 161),(R u42 Z2342 42)⟩,⟨⟨Z562,Z3380,Z562,Z562⟩,⟨Z1198,Z4146,Z1198,Z1198⟩,Z1848,Z2463⟩,⟨⟨(R u71 Z717 71),Z3755,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u26 Z1391 26),(R u71 Z2004 71),Z2667⟩⟩,⟨⟨⟨Z188,Z2846,Z188,Z188⟩,⟨Z939,(R Z3973 u124 124),Z939,Z939⟩,Z1571,(R u42 Z2234 42)⟩,⟨⟨(R u42 Z425 42),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u70 Z1093 70),Z4072,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1748,Z2387⟩,⟨⟨(R Z602 u5 5),Z3470,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u57 Z1234 57),Z1889,Z2484⟩,⟨⟨Z755,Z3895,Z755,Z755⟩,(R Z1450 u157 157),Z2040,Z2706⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z2880 u64 64) u184 184),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z978,Z3995,Z978,Z978⟩,(R (R Z1612 u64 64) u160 160),(R (R Z2273 u106 106) u124 124)⟩,⟨⟨Z484,(R (R Z3259 u123 123) u125 125),Z484,Z484⟩,⟨(R u7 Z1127 7),Z4093,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1780,Z2409⟩,⟨⟨(R u6 Z638 6),Z3522,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1333,(R u6 Z1924 6),(R u122 (R u114 Z2587 114) 122)⟩,⟨⟨Z790,Z3913,Z790,Z790⟩,(R u26 Z1486 26),(R u57 (R u42 Z2074 42) 57),Z2753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2811,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z856 26),Z3939,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1535,Z2183⟩,⟨⟨(R u71 Z313 71),Z2905,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z4020,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1637,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z527,Z3327,Z527,Z527⟩,⟨Z1174,(R Z4129 u124 124),Z1174,Z1174⟩,(R Z1823 u164 164),Z2433⟩,⟨⟨Z686,Z3647,Z686,Z686⟩,(R u26 Z1378 26),(R u7 Z1976 7),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2833,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z916,Z3959,Z916,Z916⟩,Z1557,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u1 Z379 1),(R u62 (R u57 Z3111 57) 62),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z4042,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1687 u105 105) u113 113),(R u62 (R u42 Z2348 42) 62)⟩,⟨⟨Z575,Z3386,Z575,Z575⟩,⟨Z1207,Z4157,Z1207,Z1207⟩,Z1852,Z2470⟩,⟨⟨(R u71 Z726 71),Z3797,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1395,Z2016,(R u114 Z2677 114)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2853,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z949,Z3979,Z949,Z949⟩,Z1576,(R u42 Z2238 42)⟩,⟨⟨(R u42 Z434 42),Z3211,(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u70 Z1100 70),Z4077,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1754,Z2392⟩,⟨⟨Z612,Z3475,Z612,Z612⟩,(R u26 Z1275 26),(R Z1900 u69 69),(R u57 Z2499 57)⟩,⟨⟨Z763,Z3899,Z763,Z763⟩,(R Z1454 u157 157),Z2048,(R Z2723 u181 181)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z2885 u64 64) u184 184),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z983,Z3999,Z983,Z983⟩,Z1618,Z2280⟩,⟨⟨Z493,(R (R Z3263 u123 123) u125 125),Z493,Z493⟩,⟨(R u71 Z1139 71),Z4098,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1789,Z2413⟩,⟨⟨(R u6 Z647 6),Z3550,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1344 u59 59) u155 155),(R u70 Z1940 70),Z2601⟩,⟨⟨(R u1 Z798 1),Z3919,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u62 Z1491 62),(R u57 Z2081 57),(R u62 Z2762 62)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314595 ok2314595)
