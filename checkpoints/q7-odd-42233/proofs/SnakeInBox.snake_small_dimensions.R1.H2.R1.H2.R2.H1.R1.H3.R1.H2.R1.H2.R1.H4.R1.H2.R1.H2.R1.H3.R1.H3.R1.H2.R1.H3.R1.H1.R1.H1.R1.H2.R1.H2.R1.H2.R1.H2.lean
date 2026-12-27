import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s1543332 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136351656640566) (lf 155653) (lf 155653)) (lf 16040583343) (lf 14832672917) (lf 141304224751809)) (node (lf 663569) (lf 66524816023577) (lf 14967038111) (lf 3260715)) (node (lf 10404368998033204142098) (lf 69823216705567) (lf 136905372803303) (lf 3449251)) (node (lf 1384613) (lf 56630687899719) (lf 17181909224) (lf 15436144742))) (node (node (node (lf 1122437) (lf 131954281152576) (lf 1122437) (lf 1122437)) (lf 7084346957107568115856) (lf 14899929286) (lf 3326211)) (node (lf 10268876947) (lf 16711622809) (lf 140752388227232) (lf 3408193)) (node (lf 12684894365) (lf 7084410014100092207262) (lf 16175177901) (lf 3539327)) (node (lf 127005338443943) (lf 99135164195684672269221896) (lf 139105067180253) (lf 12483436602))) (node (node (node (lf 237585) (lf 131956025983066) (lf 237585) (lf 237585)) (lf 12685090981) (lf 122060556427418) (lf 3293455)) (node (lf 118207768879251) (lf 1126004372998078618) (lf 129757943185604) (lf 3211601)) (node (lf 10671579287) (lf 106115557171361) (lf 1974385) (lf 13422362629)) (node (lf 89464347826477860678565896) (lf 630853) (lf 141304358756543) (lf 16912621692))) (node (node (lf 647185) (lf 1396149973036613654) (lf 16980353181) (lf 3195163)) (node (lf 84628054252196339615170568) (lf 139101174472877) (lf 1071983720075411622) (lf 3457383)) (node (lf 7084274890716363292816) (lf 1613893) (lf 9445818464107209818288) (lf 10200743943)) (node (lf 11879686309) (lf 14966989007) (lf 70926889590897) (lf 102265856147496)))) (node (node (node (node (lf 1204359) (lf 109963645616186) (lf 1204359) (lf 1204359)) (lf 62126769446959) (lf 14765555860) (lf 17249018097)) (node (lf 1712273) (lf 12416639129) (lf 122610245099679) (lf 3424567)) (node (lf 120409073868947) (lf 106115691372719) (lf 16712081641) (lf 3187075)) (node (lf 56627600613411) (lf 127007083520195) (lf 17114833147) (lf 16644104312))) (node (node (node (lf 188423) (lf 117661166649416) (lf 188423) (lf 188423)) (lf 1532083) (lf 122060220711062) (lf 3482023)) (node (lf 10537345173) (lf 136901614182553) (lf 1859747) (lf 3522881)) (node (lf 14832607389) (lf 1581121) (lf 16980484269) (lf 1187845)) (node (lf 127005875298467) (lf 114912455614661) (lf 141304224522429) (lf 13422960712))) (node (node (node (lf 368645) (lf 131956831289446) (lf 368645) (lf 368645)) (lf 103366442500260) (lf 68725718605853) (lf 3424531)) (node (lf 118208171532435) (lf 68723570860077) (lf 129757942939812) (lf 3424599)) (node (lf 14966579351) (lf 9445602264933595545776) (lf 1657386792259289136) (lf 14630469637)) (node (lf 128105521225897) (lf 14832771277) (lf 1153061709118554334) (lf 100065759117336))) (node (node (lf 1433745) (lf 828762948696850582) (lf 52232909938767) (lf 3178789)) (node (lf 88520954912905) (lf 9298023808194401632412) (lf 62129454243881) (lf 3375473)) (node (lf 319523) (lf 13758931139) (lf 2056371) (lf 12214255623)) (node (lf 15906218149) (lf 16040845519) (lf 141304359002361) (lf 126455112319016)))) (node (node (node (node (lf 1597587) (lf 131953878499386) (lf 1597587) (lf 1597587)) (lf 62126769446953) (lf 52232775720983) (lf 9482770506747171700928)) (node (lf 10403094675) (lf 101717107875993) (lf 9371950412022486253726) (lf 3359035)) (node (lf 1286173) (lf 140200686117023) (lf 16712016041) (lf 3416479)) (node (lf 56628540137507) (lf 127007486173379) (lf 17114816699) (lf 17046757502))) (node (node (node (lf 1237127) (lf 136352864600136) (lf 1237127) (lf 1237127)) (lf 12282388643) (lf 66526426767385) (lf 3178765)) (node (lf 30238247673875) (lf 1414164371881811994) (lf 15638225093) (lf 3375433)) (node (lf 4228128799) (lf 70922862469153) (lf 132507192058031) (lf 11274616837)) (node (lf 8486322024707362447494) (lf 1044945627757707400) (lf 1139548160517701820) (lf 14630920282))) (node (node (node (lf 1417361) (lf 136355548954736) (lf 1417361) (lf 1417361)) (lf 103366442385556) (lf 16980353243) (lf 3277079)) (node (lf 7895918115861830975622) (lf 12685107373) (lf 1612345848116068390) (lf 3391835)) (node (lf 35736342749209) (lf 9445602263833815416992) (lf 132507192074449) (lf 16107217008)) (node (lf 8560118005452542083208) (lf 15906611405) (lf 1148555359906676926) (lf 117657945423896))) (node (node (lf 1695879) (lf 35737953558569) (lf 69825364418639) (lf 3211559)) (node (lf 828746454143238280) (lf 35738356244511) (lf 66528037642313) (lf 3482023)) (node (lf 1315075282931302404) (lf 13758963909) (lf 24965513336) (lf 12885426183)) (node (lf 401455) (lf 12396576851988690042896) (lf 141304358969585) (lf 139649252048936)))) (node (node (node (node (lf 73733) (lf 109964048269376) (lf 73733) (lf 73733)) (lf 106114751766697) (lf 1540279456911376406) (lf 3219847)) (node (lf 801725406134829203) (lf 12953526425) (lf 140752388325584) (lf 3506491)) (node (lf 10537361557) (lf 140200551866543) (lf 136904835670185) (lf 3408255)) (node (lf 88859811120685952352403462) (lf 8486430125394151096454) (lf 8658067549) (lf 11275477032))) (node (node (node (lf 110512261243017) (lf 126458199326806) (lf 110512261243017) (lf 110512261243017)) (lf 12416606373) (lf 1558297154291458074) (lf 3162383)) (node (lf 47832447000599) (lf 1126004373065261234) (lf 15906709701) (lf 3539273)) (node (lf 10805829787) (lf 96718788228420168508112928) (lf 140203773452463) (lf 12482723845)) (node (lf 89462576903014139050622984) (lf 745539) (lf 210015311880254) (lf 16107315312))) (node (node (node (lf 1679533) (lf 139654620758136) (lf 1679533) (lf 1679533)) (lf 1396149973103861798) (lf 1810637) (lf 3473689)) (node (lf 31338296188951) (lf 139100906021021) (lf 1071984270166999238) (lf 3514795)) (node (lf 106113677910169) (lf 13356277955) (lf 132506789224625) (lf 16912523388)) (node (lf 483375) (lf 5436465223) (lf 70927023841345) (lf 136349643374616))) (node (node (lf 927837191354318982) (lf 66524279136297) (lf 17114587355) (lf 3424553)) (node (lf 50031738724379) (lf 34638576148527) (lf 16175145191) (lf 3252619)) (node (lf 11611185315) (lf 47833655337027) (lf 8658034745) (lf 14362001415)) (node (lf 4228243495) (lf 14027432137) (lf 141304358904001) (lf 117659958689846))))) (node (node (node (node (node (lf 286725) (lf 138550679928886) (lf 286725) (lf 286725)) (lf 1450033) (lf 1802436) (lf 17249050865)) (node (lf 1187977) (lf 66524279021593) (lf 17114587343) (lf 3178801)) (node (lf 87421711769747) (lf 69823216672799) (lf 132506789404841) (lf 3473785)) (node (lf 1417381) (lf 56630687948871) (lf 140754200363192) (lf 16107044871))) (node (node (node (lf 1220741) (lf 136352327729216) (lf 1220741) (lf 1220741)) (lf 8855234388183685070992) (lf 14899929238) (lf 3350935)) (node (lf 10537312403) (lf 106115288604825) (lf 140752254009504) (lf 3440961)) (node (lf 14832378013) (lf 9371810785588751548590) (lf 139104396091597) (lf 57349)) (node (lf 127005875314855) (lf 99135754527523827993837576) (lf 139105067180221) (lf 12885426193))) (node (node (node (lf 368657) (lf 136354072559706) (lf 368657) (lf 368657)) (lf 12685090965) (lf 137453719216282) (lf 3326223)) (node (lf 118208171548823) (lf 1548349) (lf 129757943185572) (lf 3342673)) (node (lf 12819095707) (lf 106115557105825) (lf 62129454063665) (lf 13422862408)) (node (lf 97318121824421) (lf 761933) (lf 140204578824383) (lf 17046683665))) (node (node (lf 647215) (lf 101717107859607) (lf 16980353229) (lf 3277083)) (node (lf 84628054252200188107210760) (lf 139101174472861) (lf 1908841) (lf 3506535)) (node (lf 1335331) (lf 1459208065340948484) (lf 9445818464106941382832) (lf 10201653272)) (node (lf 12685025453) (lf 16040730831) (lf 70926889590849) (lf 105564391079976)))) (node (node (node (node (lf 1335431) (lf 117660227125306) (lf 1335431) (lf 1335431)) (lf 35737416605737) (lf 14765555860) (lf 141303956250817)) (node (lf 1204243) (lf 16711622839) (lf 140202699612367) (lf 3473719)) (node (lf 837756402579759250) (lf 106115691372703) (lf 16175145161) (lf 3219847)) (node (lf 30239724216359) (lf 118211393167559) (lf 16980599003) (lf 16912449543))) (node (node (node (lf 319495) (lf 119860189937736) (lf 319495) (lf 319495)) (lf 1466531) (lf 66526426882121) (lf 3514795)) (node (lf 1253525) (lf 9150449853405433495704) (lf 15504007363) (lf 3547567)) (node (lf 8117414157133615939732) (lf 35738356162593) (lf 1135039063399170220) (lf 1187973)) (node (lf 127005875364007) (lf 128106595147973) (lf 1153060609606910172) (lf 14362001425))) (node (node (node (lf 630789) (lf 136354877866086) (lf 630789) (lf 630789)) (lf 103366442500244) (lf 1810651) (lf 3162391)) (node (lf 118209782145171) (lf 68723570860061) (lf 1892455) (lf 3473751)) (node (lf 14966841503) (lf 9445602264933595545760) (lf 1657395039200477232) (lf 15435874309)) (node (lf 6789194545579406164104) (lf 15906513101) (lf 1153061709118554302) (lf 102264782405656))) (node (node (lf 1695889) (lf 855785096552431766) (lf 69825364451415) (lf 3195173)) (node (lf 101715631349909) (lf 1564735) (lf 66527500755017) (lf 3408241)) (node (lf 11208532131) (lf 13758931139) (lf 1859763) (lf 12214919222)) (node (lf 15906349229) (lf 1712209) (lf 141304359002353) (lf 131952670539816)))) (node (node (node (node (lf 1597603) (lf 136351925076026) (lf 1597603) (lf 1597603)) (lf 91882494649641645491191824) (lf 52232641372183) (lf 3162371)) (node (lf 10403111059) (lf 136901614297257) (lf 17248805085) (lf 3391803)) (node (lf 2214830107) (lf 105015911309487) (lf 15638012073) (lf 3441021)) (node (lf 56628540203047) (lf 127008023044291) (lf 16846119099) (lf 10200743953))) (node (node (node (lf 1368199) (lf 138551887888456) (lf 1368199) (lf 1368199)) (lf 12282388627) (lf 1794139) (lf 3195149)) (node (lf 47830433718291) (lf 105015911276699) (lf 15638225061) (lf 3424585)) (node (lf 2080595991) (lf 96718788228421268288241712) (lf 140203907735759) (lf 11275378728)) (node (lf 8486322024707295297670) (lf 1044949476249731208) (lf 1153060608667254972) (lf 15435874321))) (node (node (node (lf 1679505) (lf 138554572243056) (lf 1679505) (lf 1679505)) (lf 1499191) (lf 14832853149) (lf 3375385)) (node (lf 7896026205551422750854) (lf 12685107357) (lf 1612345848116068390) (lf 3440987)) (node (lf 35736342732825) (lf 1597507) (lf 141303419347177) (lf 16643981317)) (node (lf 8560118009301034123400) (lf 1062970472298815684) (lf 2105473) (lf 119856968712216))) (node (node (lf 1433759) (lf 35737953558553) (lf 69825364418591) (lf 3227943)) (node (lf 828750302635278472) (lf 69823350956091) (lf 66528037642281) (lf 3506545)) (node (lf 11342749859) (lf 1646789) (lf 2039929) (lf 12886007872)) (node (lf 3288719399) (lf 12396716465226540220432) (lf 17249067257) (lf 102266795671606)))) (node (node (node (node (lf 172037) (lf 117660629778496) (lf 172037) (lf 172037)) (lf 132503030833321) (lf 12617996333166656798742) (lf 3227907)) (node (lf 1220629) (lf 16711688377) (lf 122060556337312) (lf 3309887)) (node (lf 12684861595) (lf 140200551866527) (lf 9150666052579047833768) (lf 3441023)) (node (lf 100616656707747) (lf 1646665) (lf 8658067517) (lf 12214255633))) (node (node (node (lf 6198790635083801870468) (lf 131955757547606) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12416606357) (lf 122610379350171) (lf 3211535)) (node (lf 47832446984211) (lf 9224227824150620029082) (lf 15906709669) (lf 3195211)) (node (lf 10805829783) (lf 106115691389089) (lf 1080995317645164718) (lf 12483338298)) (node (lf 89464347790445215167578120) (lf 1486237360290627650) (lf 1720445434923302974) (lf 16643981329))) (node (node (node (lf 918828892453732484) (lf 139654889193596) (lf 918828892453732484) (lf 918828892453732484)) (lf 1396149973103861782) (lf 2072797) (lf 3490073)) (node (lf 48930482233367) (lf 12953559213) (lf 1071984270166999206) (lf 3359079)) (node (lf 12953329823) (lf 15235326147) (lf 9445818464107210014928) (lf 17046683653)) (node (lf 483363) (lf 6376005711) (lf 70927023808625) (lf 138548666662936))) (node (node (lf 139273) (lf 66524279136281) (lf 14967070879) (lf 3457321)) (node (lf 50031738740763) (lf 34638576148511) (lf 16712016103) (lf 3375481)) (node (lf 1351843) (lf 56629748359235) (lf 8120901689) (lf 14362402902)) (node (lf 11879702695) (lf 16174948557) (lf 17249067201) (lf 119858981978166))))) (node (node (node (node (node (lf 548869) (lf 139650191573046) (lf 548869) (lf 548869)) (lf 35737416622121) (lf 1802388) (lf 141304224686273)) (node (lf 1319057) (lf 12953526455) (lf 17114587295) (lf 3359031)) (node (lf 102814874558611) (lf 96114251527134608588390430) (lf 136904835915977) (lf 3506553)) (node (lf 1368103) (lf 98531217821735768159698950) (lf 17181909176) (lf 16107233392))) (node (node (node (lf 1613957) (lf 138551351017536) (lf 1613957) (lf 1613957)) (lf 8855301943827497320592) (lf 14430027926) (lf 3416479)) (node (lf 1220755) (lf 136902151184553) (lf 1892579) (lf 3473729)) (node (lf 12684861589) (lf 9371810785588751483038) (lf 139104396091565) (lf 1105925)) (node (lf 100617059360931) (lf 99135754527527676485877768) (lf 139105067049149) (lf 12886089792))) (node (node (node (lf 630801) (lf 138553095848026) (lf 630801) (lf 630801)) (lf 12416491669) (lf 137453853434010) (lf 3358995)) (node (lf 118209782161559) (lf 35738222026781) (lf 127558517031076) (lf 3359063)) (node (lf 14966579355) (lf 141300197728433) (lf 1657395039200673872) (lf 14362001413)) (node (lf 128104447402149) (lf 5436448837) (lf 140204578693311) (lf 17046839422))) (node (node (lf 9961593105864873607174) (lf 855785096552530086) (lf 16980353181) (lf 3178785)) (node (lf 84628054252200188107194376) (lf 16980091053) (lf 66528037642343) (lf 3539303)) (node (lf 2617548835) (lf 13490495683) (lf 9445818463007429755056) (lf 11274616839)) (node (lf 15906250925) (lf 14966972615) (lf 70926889525313) (lf 109962437656616)))) (node (node (node (node (lf 1597575) (lf 119859250413626) (lf 1597575) (lf 1597575)) (lf 62125695672361) (lf 1761367) (lf 17249018049)) (node (lf 1234000593027235859) (lf 106115288719529) (lf 140202699612319) (lf 3506487)) (node (lf 981871590655615122) (lf 140200686117047) (lf 16175145129) (lf 3375485)) (node (lf 56628003282983) (lf 127008023060679) (lf 16980598971) (lf 16912539772))) (node (node (node (lf 581639) (lf 126457259802696) (lf 581639) (lf 581639)) (lf 1466515) (lf 48934106505241) (lf 3547567)) (node (lf 1286293) (lf 1531963) (lf 15504007331) (lf 3195205)) (node (lf 1302559) (lf 70922862583841) (lf 140203907735783) (lf 10200743941)) (node (lf 6715398561535624495238) (lf 128107132035269) (lf 1153060609606910140) (lf 14362484822))) (node (node (node (lf 368669) (lf 138553901154406) (lf 368669) (lf 368669)) (lf 101167016476820) (lf 16980353243) (lf 3211543)) (node (lf 118209782210711) (lf 68723839311917) (lf 196819561537606) (lf 3490135)) (node (lf 8191210140627843104918) (lf 9445602264933595480224) (lf 13577380161131920359472) (lf 15436128358)) (node (lf 8560118009301034123428) (lf 14832738501) (lf 1153061709118423230) (lf 105563317338136))) (node (node (lf 1302663) (lf 855784546461073558) (lf 52232909938719) (lf 3227941)) (node (lf 720660063086346376) (lf 35738356244535) (lf 66527500754985) (lf 3441009)) (node (lf 1017911383462019235) (lf 1614019) (lf 16779067570) (lf 12482723847)) (node (lf 1062952877965025444) (lf 62127843434569) (lf 17249067261) (lf 136350717116456)))) (node (node (node (node (lf 873787397950718084) (lf 138550948364346) (lf 873787397950718084) (lf 873787397950718084)) (lf 132503030849709) (lf 1540282755513507910) (lf 3187075)) (node (lf 12013723795) (lf 136901614297241) (lf 17248788689) (lf 3440955)) (node (lf 2214830101) (lf 105015911309471) (lf 136905372803273) (lf 3359103)) (node (lf 88858040197222780681601030) (lf 127008023109831) (lf 1144052860663316666) (lf 10201735192))) (node (node (node (lf 1630343) (lf 139651399532616) (lf 1630343) (lf 1630343)) (lf 12550824099) (lf 6376104027) (lf 3244301)) (node (lf 30238650343447) (lf 138001528610971) (lf 15906660549) (lf 3457353)) (node (lf 4228112407) (lf 96718788228421268288241696) (lf 140203907735727) (lf 12214255621)) (node (lf 1384489) (lf 745549) (lf 2089087) (lf 15436226662))) (node (node (node (lf 1417373) (lf 139654083887216) (lf 1417373) (lf 1417373)) (lf 31339772698647) (lf 139103053766861) (lf 3408153)) (node (lf 1253401) (lf 16980091067) (lf 196819494158374) (lf 3490139)) (node (lf 10625473221738958618640) (lf 565315) (lf 141303419314385) (lf 16644087928)) (node (lf 8560118009301034107016) (lf 1695823) (lf 70927023841401) (lf 126454038577176))) (node (node (lf 1695903) (lf 66524816023607) (lf 14967070935) (lf 3260711)) (node (lf 828750302635262088) (lf 69823350956087) (lf 62129453998121) (lf 3539313)) (node (lf 11342749859) (lf 1679557) (lf 8658034793) (lf 13422362631)) (node (lf 385063) (lf 14027448525) (lf 141304358969537) (lf 105565330604086)))) (node (node (node (node (lf 303109) (lf 119859653066816) (lf 303109) (lf 303109)) (lf 132504104607917) (lf 1540282755446259734) (lf 3252619)) (node (lf 15944596496403) (lf 12416524441) (lf 140752388325536) (lf 3350935)) (node (lf 14832345243) (lf 140200551833775) (lf 16980517101) (lf 3473791)) (node (lf 127004935774371) (lf 48933703852103) (lf 8389369917) (lf 12215001142))) (node (node (node (lf 7379382255801213173892) (lf 136353804124246) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12685041813) (lf 138003542139035) (lf 3244303)) (node (lf 47832447049751) (lf 1126004373065261210) (lf 15637979301) (lf 3342667)) (node (lf 12819112095) (lf 141300197744825) (lf 1144046262788145326) (lf 12885426181)) (node (lf 89464347826474012186542088) (lf 1679437) (lf 1720445434923302974) (lf 16644186232))) (node (node (lf 253969) (lf 1396146674501730326) (lf 1810589) (lf 3522841)) (node (lf 48932092846103) (lf 12953559197) (lf 1044962122311188646) (lf 3408231)) (node (lf 12953329821) (lf 15235342531) (lf 9445818464107210014896) (lf 17046741118)) (node (lf 1342104577880981538) (lf 647239) (lf 70927023808577) (lf 139648178307096))) (node (node (lf 270353) (lf 35737953443865) (lf 14967038159) (lf 3506473)) (node (lf 50031738707987) (lf 69823216705591) (lf 15638257865) (lf 3408249)) (node (lf 11611218085) (lf 47834058006599) (lf 13872528070709319761976) (lf 14630469639)) (node (lf 12819226791) (lf 16174948553) (lf 141304224751857) (lf 126456051843126))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 105565599039546) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62125695688745) (lf 1605780) (lf 17249050817)) (node (lf 1450129) (lf 12416639145) (lf 122610245099727) (lf 3408183)) (node (lf 120407194820755) (lf 106115691405495) (lf 136904835915945) (lf 3539321)) (node (lf 30239321546787) (lf 118210990497987) (lf 16712007864) (lf 16643981319))) (node (node (node (lf 73735) (lf 139650862661696) (lf 73735) (lf 73735)) (lf 1499315) (lf 122060220711062) (lf 3449251)) (node (lf 10537345173) (lf 136902151184537) (lf 1859779) (lf 3506497)) (node (lf 14832345237) (lf 9371806279240076607646) (lf 16980484301) (lf 139269)) (node (lf 127005338427555) (lf 99135754527527676485861384) (lf 141304224653501) (lf 13422362641))) (node (node (node (lf 237573) (lf 139652607492186) (lf 237573) (lf 237573)) (lf 12684927125) (lf 1810525) (lf 3391763)) (node (lf 100615985488019) (lf 68723839311931) (lf 129757540286628) (lf 3408215)) (node (lf 12819095703) (lf 7121298999747529801888) (lf 1657395039200673840) (lf 14362386518)) (node (lf 128105521160359) (lf 14027432133) (lf 140203773386943) (lf 92369177608216))) (node (node (lf 1302673) (lf 855785096552530070) (lf 1826911) (lf 3277089)) (node (lf 88520954929301) (lf 16980091037) (lf 62129454243913) (lf 3285391)) (node (lf 303139) (lf 13490495683) (lf 2056419) (lf 11275395112)) (node (lf 12684992677) (lf 16040714439) (lf 70926621089857) (lf 117659019165736)))) (node (node (node (node (lf 1335443) (lf 126456320278586) (lf 1335443) (lf 1335443)) (lf 62126769446957) (lf 52232775721031) (lf 17248952513)) (node (lf 10134659219) (lf 136902151184567) (lf 140202699579599) (lf 3522871)) (node (lf 981886983952629915) (lf 140200686117039) (lf 16712016073) (lf 3391869)) (node (lf 56628540153895) (lf 118211393151171) (lf 17114816731) (lf 17046683655))) (node (node (node (lf 1122439) (lf 131954818023496) (lf 1122439) (lf 1122439)) (lf 12550856883) (lf 66526426882073) (lf 3383707)) (node (lf 1237015) (lf 4228341787) (lf 15906709731) (lf 3227975)) (node (lf 2214846491) (lf 35738221944865) (lf 132507192058063) (lf 10201636888)) (node (lf 8486285992611741450374) (lf 936859236700815496) (lf 1153060609606779068) (lf 14630469649))) (node (node (node (lf 9887797121271134814212) (lf 139653412798566) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 103366039732372) (lf 14832853197) (lf 3227927)) (node (lf 6715326495144419672198) (lf 12953559227) (lf 196819561537574) (lf 3539287)) (node (lf 1318945) (lf 9445602264933327044768) (lf 13577380161131920359472) (lf 16107044869)) (node (lf 8560081976655523119240) (lf 15906480325) (lf 1153061708313116862) (lf 109961363914776))) (node (node (lf 1433735) (lf 1515577) (lf 69825364451407) (lf 3162407)) (node (lf 828750302635278484) (lf 35738356244527) (lf 57731273269289) (lf 3457393)) (node (lf 1351717) (lf 13758963909) (lf 1024121) (lf 12483354682)) (node (lf 1433647) (lf 62127843418185) (lf 141304359002305) (lf 138549740404776)))) (node (node (node (node (lf 1089541) (lf 139650460008506) (lf 1089541) (lf 1089541)) (lf 132503030849705) (lf 1540282755513507862) (lf 3195139)) (node (lf 12013756563) (lf 12953526441) (lf 17248788641) (lf 3473723)) (node (lf 10805813403) (lf 140200551866551) (lf 136905372803241) (lf 3383707)) (node (lf 88859811084653856798556166) (lf 7896134315035445444742) (lf 2072701) (lf 11274616849))) (node (node (node (lf 40134926082057) (lf 119861129461846) (lf 40134926082057) (lf 40134926082057)) (lf 12550824083) (lf 6376087579) (lf 3260685)) (node (lf 47830836387863) (lf 855787295844221082) (lf 15235326117) (lf 3490121)) (node (lf 6375858207) (lf 96718788228421268019740704) (lf 140203773452495) (lf 12214902838)) (node (lf 57727649128487) (lf 745551) (lf 210015311880286) (lf 16107044881))) (node (node (node (lf 1679517) (lf 138555109113976) (lf 1679517) (lf 1679517)) (lf 34638307581975) (lf 139103053766813) (lf 3424537)) (node (lf 18143619768329) (lf 139100906021037) (lf 128108608413863) (lf 3318163)) (node (lf 10625612834976808796176) (lf 581699) (lf 141303419314353) (lf 16912449541)) (node (lf 483373) (lf 663631) (lf 70927023841393) (lf 131951596797976))) (node (node (lf 1695919) (lf 31339772715033) (lf 14967070927) (lf 3375401)) (node (lf 1269787) (lf 69823350956063) (lf 66527500509225) (lf 3277173)) (node (lf 11611185315) (lf 1630279) (lf 8658034777) (lf 13422878792)) (node (lf 516143) (lf 16174948559) (lf 17249067249) (lf 109963377180726)))) (node (node (node (node (lf 565253) (lf 126456722931776) (lf 565253) (lf 565253)) (lf 132504104607913) (lf 122609976533143) (lf 3285391)) (node (lf 10268876947) (lf 16711622825) (lf 1153043565163184288) (lf 3375425)) (node (lf 10805813397) (lf 140200551833759) (lf 16175177933) (lf 3506559)) (node (lf 100617059377319) (lf 99135754527527676485877828) (lf 1711438235534327868) (lf 12482723857))) (node (node (node (lf 7379454313395251101828) (lf 138552827412566) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12013838485) (lf 137453853442267) (lf 3260687)) (node (lf 84023517546408279781031942) (lf 1126003273486450842) (lf 15906414757) (lf 3178833)) (node (lf 14966595743) (lf 106115557171377) (lf 1144045712428351662) (lf 12885991488)) (node (lf 89464347826477860678582280) (lf 663629) (lf 210015244501054) (lf 16912449553))) (node (node (lf 385041) (lf 11437260579666835849238) (lf 16980353229) (lf 3162395)) (node (lf 84626873552489231146975240) (lf 16980123837) (lf 1071984270166769830) (lf 3424615)) (node (lf 12953329817) (lf 124258103099587) (lf 8892402629997261095088) (lf 1187975)) (node (lf 1417261) (lf 14027448519) (lf 70927023743041) (lf 100066832859176))) (node (node (lf 401425) (lf 66524816023593) (lf 17114587351) (lf 3522857)) (node (lf 10404224882845128286226) (lf 69823216705583) (lf 15638257833) (lf 3424633)) (node (lf 11611218085) (lf 56630151028807) (lf 141303956185273) (lf 15435874311)) (node (lf 16040452263) (lf 8855378520966094717072) (lf 17249050873) (lf 131953610063926))))))
set_option maxRecDepth 524288 in
private def p1543332 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x60412440638e52005c12c86850d1218bc31386fb0e36018c271865f0e960c8c39e856f0eae12940c0829705be130c12885270a5202b402d46758bba19c645385ba8cbf018c27184e509d61d3c3a0856f0eae187e1b981810a3a1322191c1950eb607d62ee85b8832b11fc2114063829e1ca400b857d0ba615bc3ab8181055e1cf416f829704920d441288569043202b42d680058a4e016a001c005000602e439a8731030a02bc4654003800a04cc00180010e4606540fa8745000a1cc406d8133015e094c12b8063029a1d4a0cbc2a5043e074a0a6c4e31171018e2718731030a035433a861f0e96053c25283290e96138c0c280f70e521c9402580470e4e007c00c800300021c8c26e84db06ee0e341ca874109e21d3c298852d00f21d6c24085dd029a16e41918715055a18bc07f86b10cbe19841d086150c321afc33883f300c6065a33ac4eb0ca323043a0461f8d6e1cf21ecc2e100b507d600281330006000439183d9032b02fc328861f0cea07d40ca48cb844e0a1c13443d9800a1cc406d80d9026602bc12b83d90ea6232628888b8918f17fc2c248bb854a161a45cc29f0b0d22d62ee88b487b31cc43a283d91172061445d88c10e4a15bc3ab845b0846109423e88c58732230e1b68402918315bc3ab88bf86e622f622d8402917722643a084a5003e006426e84db06ee0e8c35a86290e0615f42ee85e70eb614b43a748b9803e0064289850d0e821d3c2f388b70afa1d6c381847f0c521ad41d18377085122de2ed88b58afa22ce2dc88b18df622be38b87148d6f1ca439280170ade22a43ab803d03020a5c35b48a983020a5c0e843d98e8a011c393872303ea0f6403288a90c7122b626688970df519be2be854d0dfe1c0437643d98e7a1cc414b866f0c5e1ac41ec87410ade1d5c0c085130d6f0dcc16f84c50ad609222d4c725002e15bc3ab818106e616a4262466f83ea1adc023872700061c8c0cb866f11531854332815691371bc438146b78db61334357c377084919ce39380030e4601940cc863d0cc71be4339433189da0cc43a5464f8c5e1a42300c601051e161230ec373076517f627d858084830e8c080c62b0d6d00160c280af03ea0904002818f0e6a0404276889a83bb17f42c041018e6a04cc06d80d9015e011c393801d00321c8c0e086770cf618bc31486db0e0622943a9857d0ade1d5c08081dd00ca18e430a866502ae0abe2e985dd0bce1d6c3a7845b0b1214742d541018266011c39380010e4602fc32681010c9d0016120813303ea012415780470e4e000c0008723000a066433886730203186430e86610c7a22b408043838d921c0438d40058e96061406d80d9029e02bc3948725003e006405c8745000a138c198875311321d0427a874f094a136c26e852d0a620ddc3ad83850a5e01e438a862f0d620e0c1d043858b72174c2c0438387d6182424084a08663138c27b8741094a0e3426e40058e8a1d2c393801f003a00640028723038219f431586b711321d041ec83a300ca0e1431e86f90d5d090609981f5030a036c06c80af008e00040db8663020222a439a88b10e8a22bc198862f0d8a0e0c120889b914a1d4a120c7270e46019431c86150d7e089c44d857d0e0618a435a856f0eae0904134489d8b721d6a120c04b0e4e007c00c82850e7a08443a783f308b6147430183a70b6616ac3a082410ace0dcc263438388d20e0c20a43318406053c37d88a50ea615f42e983310ade1cf43ab8285113922be0fa872700061c8c0cc88af0ce522c60fa872700021c8c20680bf0c9e22be30e863d115b0edc03248a9808e04cc00081f50cc604040db80db01b202bc393801f0032001439180b9031e1d143a588a90ea60edc03286390c7a185430e889b0d5e15f41c287030c521ad41d188ab91321d02454c74b008e1c9c39183b700ca18e430a86651146055a453c46708450f6600f801907b1227616f83508cc706dc0fa818501b6036405787270e46197c33086150c3218ec326867100ca227439a86630db618bc37d88a50ea6226c2be48a5844e0a2c134489d8cca06dc06d80d9015e007c00c80b9031e1d143a588990e8222743a9889b0afa1c0c31486b507b1227644e88a384221d3c450c501113f18242c0489d808e1c9c0ab489b8cca011c393833102ad0f661d183d9074d22661c684248d0311fc21346638006000439180bf033207761c184cc809301240238003000203fc0ee86630dce1a0244bc7170db52256052840491270b6c02d4891898a130c1e7852100b522361f3888c911f08042978078911b080403c488b8db6222638b8676910f0c6c18c8078910b12a42b64883899e2206345887f8de21b820c9c191032621b6436800690fb02e412d487b831e096222ac45500b521e631d8633809e186431946138c26001a43bc007009e184c384863090eb1c5c34248738c5e0e0436d84cc90e308a416782ba90df0bf42dc486d80ca185c385863a90d718ec0324869818a1092433c1a309b916a62b584a709520054052824f0b521012432c0a5080d218e1b6840690c302ac203485f90c620843fa885f04f209ec13787e310c21f32431c8630ffe212413a857d09c613ac2608373105d218e42f826f04ea09fc14087df0f9221860c080ab0499217e2be84e309ca13c426083731059217605680ab00b61e543ce82730f49) (ReplayFast.packedGroup 6 0xe343a5818f0e62226445d490d800602bc486891f124f1d6c2f785f50eae24962b7875292471c14490c6d90cb5247e2e988cf04ee09ec3988753003e006421188b9084a119c271851906ee24662dd874104821c7a467c01b003203944678652921b02bc06e89190e1d239e3a983a98c0e23f2031c4310c1a1d4a024c745000602bc031804911ce1cd43a2890d0e1e0ca448f83a90ea5247e1398916923b14542c0491b922216e248bc72508461604233842507ca24442dd88c58bb2177c3ab874f0a2a140422d88c4921b1cd43a2890d0e6a09cc3a285c10e8a1d6c2e989170e69243607b890d0eb609cc48cc5d3122d243613989190eae174c15d890c9233174c2f6875b122f108c23385bb12231c6c313868904b1243612c833504af1a1438b869e80931d140318735000604cc0578257009123ee21185850b02119c47d890c913b160444cc89912210ea61d488fc8dff189c37f45c18b82108a024c273113a06543ad89170eae1764024491784e60ca41d487530b021614486862f0e2a243c3a785df0b71243e2808517121e1d2a486c67712190ea606a872908621d0422d8403080a109421183a90902128c08f816092231d2c28c890f831e1cc244ec2730ba606543ad86510ea617fc3ab804980921a7c338c62f0e2a19c2024c335066e0b1c0f980488ca310c4328488786e6100a31dc7310b53146445c40638e6a09cc001801b00320394329862f0d0a16a4175825905d6195c31386a30ca618bc38a813300c61d5c31d85d30bc6243a31dc2eb0e521c94023872700021c8c19a8337058e07cc39c80ff0cc2186431d806507aa221c44e40638cb618ac38286570c4e1a8c329862f0e2a018c48888e9121d16a6329862f0d0a02bc2d48195122d0aee16182c70e7208a42c882ba922f1d6c48ac2f504b1244e17a85b88b5302bc12b85a90eae244c2ec870e9227195c31386a30ca618bc38a80f7066a0b0c163873904520aec2c8889c8b53196c31587050cae189c35186530c5e1c5403185a912231d6c0fa890f8ea61964314867b0b0a1604486c90d053e1cc2486c4e3003a00640c781c10e960844280874e8b531624196c47f0b99018e2e9833711c61d6c2e985e90bd61d4c3a7857d0422138c27887310b521d02001c0af00c602e4001832c86d30da41af490b894e0db41af432d8e7a1cd40a7832d121623f40a786070e521c94184830b00f20b7c113828506a2092413481e102d6070c11181af0a3a0fdc27c888f0ab50cb639e8735065a242e3a9828f851e18342c2432d865a23f62b7875691f718bc38a85ba865b1cf439a860705be0a141a542af843e0d3a06cc739062e1d6a001c06301721cd400180db01b202bc15782eb065a23f417588fa921308bc13342af80c602e439a800301b6036405782af0ea6226c470c28b0b09226e2f9875b114a0a2c2c3890311c10abe39480170ade1d5c157845b11361d3c301851d0b5616cc2b382e505ce016c1ba8409048f091c263489b9136241e4698730920b06f4398490389c617cc3ad81a30a321d2c3a088e30702240638e887f09a123fe1d187310702068c3a548fd91e61d4a47dc2270ade1d5c22d8729002e234c133873111361d3c301851d0b66090c17282e7081223d61ba805a9137007400c821109e606e444d857c91e7089c145826691d718a433d48e98e52005c2b7875708b616242f680058b5e16ac17282e70009018e07b80af00c60bac47a875311d21cf447c875b11d623ca47cc5f511ef0a6c2c248f580c60bac07b80af0ade1d5c474873d05be23c43ad887111e71ce417e88d90e6921c62c6887091e31ca400b85890bde16bc2d688ef88c61194476c52900b523ae11482cf056d23a63a280af11cf109c387c1950eb5109e099804700021c8c17982f501fe02fc330870b0c990e1629685ca829b1c4438740638e8a000c06c8133015e011c000872300c61d4c0a6874b070a096439a80bf0c9a186433080ff084e1cf43948725114a23640d5830b00f20e5421248a3894a13ec26c4427855a053c3948329084e239a1c2c8d70e62007400c86850d1218bc31386770e3606f427188a3070a1d6a451c8d70e62007400c81b911461cf40de84e30bea1602472c60d0b01235e28388b8829b018c3a987450006036409980af008e0004391814d0e6a02fc0ca864b0c9a1d6c30a86190cca198407f88d711c3239439848d7855a1d140ca80470e4e055c19488e0829b007400c82590d0a18bc33b814d0e62235c0de414d84b21a2c31486e1029a133a473c227114a0a2c13381ab11bd239600e80190516161c2c284e311c606f4444c8890e29238e2e985b891c30a4c11388a504ce067c46fc32511bb120421144278be611fc2508427093a0f7c1c683c90b0214041ff48db89f6161a46bc4e309d2227c3a748cd8be21602031c7450006036c06c8133015e011c39380010e46018c39a80bf0c96185433288d70e9615bc46987570e62129411388cd0ada18bc2c487150eb619d40ab48d9844e0a1413348d78e8a234c39888cd09da18bc46ac6db099d234e3948725002e15bc3ab8227050e232c0c0819b0492093417282e7014a016c00a83750a4e129c26348d1837a233c33b406380c61cc446688cf8c5e1a1412c489b913619ea466c01d003219dc0de88ab89da13dc35bc8ab0e95197e2ee875a8647)) (q (ReplayFast.packedGroup 6 0xc24185826900f215bc469875705be092c12480ad014a060c0bd801500b606bc2558369871e0da206cc2a50e6a089c3a280470ea6000c00080af003a006c00c828111a61cc4455865f0df61c0c382862f0c5218ac34887150cf6196c0e081bd01ca0cac19781850cea0ac406c826c8cbf15f4474865e87b70a0400e80190ba615f438186290cf6070410886030e9d0aee1ed85b6854b011c3a98003015e1ca400b82bb054a1cf42b7875705be1adc294852700b61c3e23280ad08091ade39480170b6616b423184650ace15a402d8183098e100412742a58e8a15bc3ab82a507a9190e11482d505710a9600f801905ea0a940a786750e2a230422d862f0e82109425186b10c850a962ee827b0549190e1bb83eb07410aee02387530e8a000c05785d305761cf432187570bde18143ad874f04f61c3c2be84e509e21ada387c6fb0c5e1c5445385b68c87011c492462384520b3c1244347852e087c1a342bb808e1d4c13d8003124a1d5c474860311821d6c3a7874105ea13c445b42a58032006c07286530c5e1c54489404b80ca188c3214047815e011c05c8735054a09bc001858504de161c45282bb0e6209f402542bb89c6007c00c85a90a0e1d0415d874a8d031b6c38b86b0854b02bc02380b9054a238439a42a58e6a23cc45282eb030a226a023c745015e011c152826f0b090a9602587290e4a09cc13e87350e6223cc452819f084a108c1f2814b00f1011e02382a5008e1d1400180af08461094233858507ca06543ad868105ea1c3a340c3770b021c9446286808e470d641cc46818b02138c00f80190d022462387c28b0e691a062c085050a3223843a587310e6a01260c7891a808f012c024804705d602bc17a88f30e69011e02380488cff0a2c2c3467988ce16ea023c5d30e8a000c0578423084a119c1bb80470e8218243a7801f003216ec38a862f0d620e8c27184f511721cc2023c493110d000e06d8047000519c628f805a8cc30b7c2d7464d8c9a1c1a001c003117519360de83318c5a19fa001c0030e7a037630688f68007000c39a80dd11c103fe380867881bb000c39a874501ba02bc07f864d06621d6a326c8a50516161c27181850ba6007400c88c90e6206f4338867680071d14001864d05d60bb417a87390eb61644196464d815e1c3c06e80af0b0219342ef874f121e245a326c0dd015e23ec48d400381ba036c00182f500910ea644584d08007000c024c5f30eb5000e2e988c90e62238c30487150e9e18bc108869f066d000600180af000202e439a804700921d4c1d4864d0c330a0c14087310e7a089c13786188c9b006400d80e50cb218a433d82eb044e234c398864d030a09b2326c01d003206f427184ed09ee13cc3a587410e9e15bc25287570a3a160e1b984c08753160c39e864d075118ee28f85648753160c39e83a90036006407286590c5219ec31d8731050a089c3948725003a006446c826906120c2c0c28079037a06e427184ed09e6080c3a5874f07ee223c2b1463b851a18ea328c5231131193613782830c761cc2325c30d11b118ee113861986460b7c47e45838036006414080e50ca618bc38a86508093000405c8735015e03fc02444278be6238215dc2bb0702090612086e2809302bc001800101721cd4023804911c110461c084cc8577138c0c281a30a321d2c3a0838109a10126024804a84ab143c2c34049809209f439888a5030a240c45c41338a2e22e205fc3810829012600d801901ca194c32b86590c5e189c31487150d4619ec35a8049017d03de1838908817f007c00e8019114a0a2c0c2858309c609540de88ff0e810126024804b8c1a1cf2024c5d301ee0cd42dc875b0bd21d5c15d82c7062e1ce2023c0b90e6a02bc217842d082203743a9874111c203fc2e9860d0c1217cc39e874f0eb616ec38a862f0d3e0cdc108863a8003000c09980af00021c8c3a2804904a602fc32586150d7e011c30c804b05d602bc46c873d11d2109c3ad404b8c9a006c00c80e50ca6196431786290e2a1ad4328873d11b20c343ad85b90bb6012a328c1f507ab23a43ad404b8e521c940258727003e006446c8309061601e41ea847d07e610a41bb838b07421d02326c283120d1866328804681ff0bac47940d583fa01e2023c753008e04cc00087230092094c05f864d0c32198407f80af051e1d4c3a280d511c1140628085808b830ddc26640d5866203543ad43318b8223ca06ac5b5055a229447981fd11bd018e0a5842280931d1407b873500921cf403180d5054a1d4c34083310eb51a0617582fd0e7215bc4388756866315bc44e42a591ee1cf212ac01d0032138c28c890481ab0bac07b860d0ea615bc3ab85ef10e21d6c17e873880c7000c06a80af0036006403182a504aa233c07286590cb618a431586b50e0a0cc43ad868111d21d4a44ec75705be23c2340c01f003222743a0858109c60e8c1bb8680866323dc3a981850e521c9400b88c1007a0cc42ea85db0eae1d3c28e845b05be16ca198c57d09c60cc4454873091a311d421148cf91ee22ee3288752854b018c00182a5119e09bc13d85850ea50a9603180af01ba1c3c15287530aee246a44cc52500b50a9600e80190b0a160415284e311a21cc21c6c8750ced018e00180af003600642e9890d04aa018c07286530c5e1c542dc892680c7018c3a088e7084a) (q (ReplayFast.packedGroup 6 0x15c2046c647011918fe324808c8c6f191404640658c82019231ac63f00c9013e31a804e8c4318dc02740078c42001a30dc61b000d064e01581928abf00d42af465b806a196a011c02310b90d8e2ee8912842708c44a1417180fe084a0abc07d02ad055603e8154803b00740b841998056066200fc01f06c50fc604083f087e702041f94623852e188a391c0350e4502560188094872f00d41cb4399806a0e6201fc02f007d0ffe04483fe8447021c1114221810e08820b0c08502c100ee017803a807b00bc01e488d806a2232067c031019d034601880d0836300cc0d841ad806606b2069c03101a508960438224836700cc0d941af806606ba4adc5110b0d2566217873892af15741f1856481eb00e407a4955830a0ddc26e495386e2132231cc63900c9254624185ce8ac715741e58562929f080c0ea46178c2e001a356c70b0d59253638a854691a70e0c39c41918322133a36dc8d30db5247e48f84ce8c47060431146eb829a1baa4a5c371098119c629086709293068c132494790de16e44a2c2f30fe9250e0d4826c91f302e447c894080c7051c03148d591aa21ba4a0c0b9085a1062370c6e10b711b7e26986df0e021c6c2dc455f872e0f7c1f3855e88bf117c230805a927f09c449ec2ed04b118a60c7862881ab00cc06a493b8a6a0c642e54217842e14d42b1467b8cf600960118025080d1c2608d84428c731c2431c49398a7e157a49bc22f0ad9195e38086568dc31b8438e493584b62204266493388961ec2498c60b11ed1ace38086b28d1f1aac347492f815e10a2496c4a51257089c2b649298bd614b4378492790fe1b2a492c6ef0d49247e43c85b692331bfc2be47b18926022404288cf0f82128431388cf0f821ec424988bb0112021425085d30c12183421187b90f4a108405786890c3a246427d858704de0a2c3ce82f504b61a3c35587210b7124663d4837700d2019c3af806b0f6a0e6427380110026133406786df0516089c38085870e3614442dc81af05d6099248bc4310af91ec62498089010a233c25087c10f62189e31387c48f631ec43d684930112021446784a10f8211ac2e9856f0f7a183434487a50f2a245c3d4861d8a1e187248bc42d11f61e74145858709f623f43da490f89c613c430e87a8919f243c46787bc92231d042be461d8112020c30e490f89260224042890e8de316242e446ef8de21bba487c5ff094124362ff85809213139c2084907845a15b2482c6030941240e1bb8420920312940c084ff098923fe17985b891fb0e04197c32f0b6d23ee05c82730e720bd447cc75b04b518f631e806491e30e0420c48e989f21302473c38111c7105436586e18de21b8426648df89ee15f238fc6cd0db21c7c2db48b980ce1d7c05588de8c4f17cc45d44938926189c3ce88cf11c21ef2313c4930c4d1d3e3ca8689810a020c15088c08c4f189c3d686890f4a233c3de84670e9e160406c850f0f2a10b43d4474f8b02161406c850f0a2209bc3ca87a90f321ce401b86cf06621d3a344c689119e23e43de46898c4e01ac033844b0921189e23f87c508b61f0431385d30baa17643de88f70f49189e2498627119e16143de4627892622e423f845b0f821f1423388bb0f3a16042718627084a0ddc27d85110f6a1e640c789010b6d189e2c0826f0f3a02bc27d85110f6a1e640c785b70e36189c344825c91bf023c06748d58a8a1c5638a88d38e2e1ba2467c45b118b15bc3e048c1815603d245cc45b0f8222e445dc56f0f7922e614584930b0903ce0428083018a0a54079462f8422063c46a862f0dd2151a45bc0a5049d22ae11482b8915302ac15548a78a12160244ec361080d18a626886e10c521a2c12c489b831e133a44cc5df05ea24441b5488f8e36222e380868890f31c6c438c7010dbd1d6e36686d90d191d3e27184fb0a121ed43dc818f0e9308440df4741802e1bea39cc0b9082d1cd610885468e6316242f585aa8d5316242d5462d8c5a1aa2394c5910b951c9e145822704911c9605c86c985da096a342c6850e2e194a362c58b087d185e38586168d6f21e4032439f8d020e7a35ac6e1017218a4345825c8c63061426746158c62013a309c6150c251a460eb81db087203e407e83b9076a21da33dc5af0b5a1194328463b87f618ea04ac095019d0f6617183d88ceb0a34132465f8cbe19ce22f85270b55197e47685ab0b5a11841ec465b8b921734188888c87b70e541ed462b810a02242504625894a131222bc13b028e0d3222ac45708a9186616f824a81df02ac077436786ce13121fac6f10d690f6e29784d887ab0dcc2054241848213321c7c26f0b0d0dae17a85ba865f0e0c20a42a58e021b2206cc2a10b09011e1508254802f1c5c362400584220702000c0470ea6036405c87350c320002001c1810a1a130a000c0d901721cd40238753015e000439e87290e4a005c2b78757044e236414282df06120c2c134824b049201e405680a502d6060c00a805b06d6149c23183f507a5000606c80b90e6a02dc023875300060004057856f11a61d5c39883d50e52005c22d82a5000a177400e801b0032162c2c687490e7211ac17985bb0e2a1c6431786250ca619dc37d869301ca15f415884ed03b20cbc1db867303710a9630183db09e61d3a06cc745008e1d4c05787290e4a005c1528735044e036439e88d9050a) (ReplayFast.packedGroup 6 0x272e18885cc93931e740058009001a1b624e3c149019d269e115822d0cc126564b488250bba216a4b4c5d50bc6209a449c0a5015a043235dc7950016003400486ba841f083c35b4025804a224a3b1c0250ec5257e01289948c5700943154945804a25a247ac02511e90d06012834088ab009422a4891804a257a3a8c02512891d0e012875080df0094037406d804a01b2018c025006101c60128070806700940194035804a00d2385c0250e1519c6012867088bf009422f4651804a194232fc0250cbd0f6601283d88b7b0094448405b804a016a11ec0250b7a08f4038802f0a3a18ac293888707fe10143a1811f09350e7e1c0839f09991d0e0128071047a00bc31585bd0ad201b43a184050232049422185af0bda12422dec0250b7a08f622d823c8cc300943a1423d8ad216c411e84048a4b180c2d543238c0e009429282df00de19841918297044607944e54323804a198429282df00de00bc19189a70ad216b40f283d10446016c093818104a1269e012802f0492078422f4323804a198429282df00de16bc4d385690646088a330c025006600c44e68661044e09a2330c02505be00bc33089c900da01bc4e349cd804a0b7c0178661139201b40378285138f271c31585ac8cc300944e482df00da01bc0178055139a0d4414289c708be19824e3c589138d273616f833b0246047c2d785690495272616f834d02ba009416f802f0c56272a292c2df0c0a272429289cb88b616ca4e4c60505be272428e85b293930094017845e938f163419348ef823a04322dec02f11dd0bde23982f70b791aa62f686a8938b050406849c388d616da4e0c0b708da105a4dfc0cd04d926f62358416937711ac2dd49b982c2128220cc381099a249c20c49b783fa06ba340c68109991b6e26786db0a9926d61c089a29367053435049b185d616e2238c15b093510561c0818f0dbd03b605780ec86fb11c41be841481db053c07646a792421a9a342c0e10d0a0972181c303016a096a3a0c74108310d561aa83ba935f1a3c12e49ad85be093a197c471065d26ae23c85cc93530aa42c2499b8ad211fc4cd470184221c024d3c2e50b5e16cc2b481e904912696055824a934710644d0c92709a11a0634083a48657063c05c838109de00dc4a086cb0d9e23ac323868f037e038c195825e8ec70b94173805a87970b1c3b143ad8302130a1a0c45b0b5616bc0f583ad00b60f2c24c84a3068204fe09f8160875b048409283ac933f0a2c132499d8db6151a4cdc65b0841266612d81f904b9265e1bc841891eb1014203812911e9224e3ac8892932b002c0068030932710941f28722932310c4216883c931f13e442548e986ea23a24c6c08100f60e9c3d3432f86fa0cba4c5c0e30c8e1b3a1d6c5ff08b6102c251849d07c20f1c2c083ad07fd26262258404930f11842d74985893a128c1f083fe930721c42084981810201fc2a648ed85fe16e2315c52711d9124e31580850112124c251497f88b610124b4c45b06e625a420585270a5202a402d497d8ef616ea4bdc44b110d25b6118896c92f313ec261497789fa25a24bac373080d18d6228840482ab18d40aa4973829a1a1a106c20d0a8d199e333843e8c2f185c4b5497189f2129428e84c292df00dc1d14667828a110a31ac6350ccd25b60d2826492d70c0417f886a92d312942c14131826a04c4071401b80161a7200cc00b0da9000600d8019000203824b3c3730991259623885b692c713bc26944558b1616bc2d6852908a9258641382ed1009257e0d483951289070603d807f038103ce3ce879501e61eb24aec50f0b01251600680090065250e01b83a690ef129427c84c290bb0fd432c479189f6207a3c6c467015e108a3c4c7b30efe1ada0c6c0c5084506260c6818910d91e160628266833307040df816503311e061b0816f0c491dee31687208eef0bf443d477385fa096a3b7c3e7072d1dae2b582668ecf0a542c240fd81fa21da3b1c2110df11d7e3478258854f0a9c2c2475d85da0b1c1994759815a0b741254755850600dc0e047518ce2016c1ba84c68e9b07fc0b64747834e13823a1c0350062109239bc73b0e6d1cfe17982fd0fe91cee2dd873312891cde403836b0fe51cce17e85ba875f0dbc1d7472f8956136201fc083007d1cae38b87df04e61f1a38bc27d04e21f22388c407024e100a385c03500661382282c5050b0d1c06176827106651be61768271031e096412b83328cbf181c32f40158ea2005237bc7470e011b9e39f86f88db31cdc37b46d78eb21b9a36ac7550db11b463ae86d68d9b1d0c36a46bb8e5e1b42355c74d0d991a7639986ba80f31cec355402f8e561a72010c021005d00fe010803e8077008401d403d804200f2006c00d00f1002e00580788013002403c40158f0a0052380c77b00291be63b980148def1dac00a46e78f1a005236cc78900291b5e3c880148dab1ddc00a46d18ec60052366c78100291aee3b380148d571dbc00a469d8ebe0052037c06f002901b60368014806b00d400a403380660052017c02f002901c60388014806300c400a40078d3a001a032c6d700c918d637386348c431b9c310461b8df2186a336c6f90cd91a4e38586ba8cd71c2c335463f8e0218fa046c7110119197638886d08c931c4434946378e2e18da323c6ab0cb9191636c86d48c831b6436645718dee)))) (q (q (ReplayFast.packedGroup 6 0x7841114a0b87be0e5a504c5891259281e49384048a7314dc29c87ac940b060c4eb84c6940708b411586d0940307ec1114557834609a22a9c5570aa607b24ffc2dd05b6016a1adc45b0b120d6a4fec287044e275a33dc67b0f9a09d43e4467b850209ec3fa413f894604fc24c45238cf6148c4fdc5ad0b56118c3b145238a461d8a3b7c4db0ede13724fcc1a90336146a2aac555093927de1da86b685af0b5c22f48a9849222a412749cf8c06273a4fac38108d620aa4f9c271030e24524e8c26f0499008e01189d093ab008c4ea49d78046275a4eec02313b9273e01189ce93b3008c4ec476380461d8a315c0230c55251601189449337008c4cd48f5804623d21a0c0230681115601184549123008c448474380461d0a005c023001500260118008801b008c0064671804619c222fc02308bd19ee011867a8ca3008c328465f8046197a32dc0230cb50f6601183d88b7b008c2de403b804600ea01ec02300792236011888c80b7008c02d48ef857e0ae40a188ee88a7008c229844f00b527c6140842f0af923c621588f0804b0a240558024908f16242c5884693df129c25486d493db07a412740198046003400c49e98b961e7413649db8046117c29549c5804606041d684c5079e275a4cfc85505ea20824c4c2f504b5260e27386e08793127425083c907fd25f6011847f0b220cb42e4831b111a10824bcc02313b5009601189a5049a00944b1c1e712bf04a4174401b8046003400d493b823a1ee249cc5e10bc62082499c08f019d1cbe2b584dd0e5e06b60ff81ac924f008c22c845d00b50dae2ef836a921f008c0058009001a01e2474c99510ad23160118373110e1304262871107a207a402d48bb831e258a20dc381085a2424493841a9173032c136417582ea1d32455c01101a1174629c85d08f7305043dc4867823e05823e2c4f909b50e2e1c584208193032403647c187fe126233ac19f0ce91ef60d584da8f73024c08547ad804600244af47a9833e09923d0c0230016003400486d68f3b07fc2dd4799819a108a2ddc0230b750cae216832a8f2b09cc43347898046046402d432b84e20caa0c4c02b03111d2e3a58788871b17941c647558a3e23a23a8c4f70ea9068629881a08e8f12b43a3474f8b2224ea373c0230016002400686aa8d13008c0058009001a1b9a30ec093138917c60118009001a002c38540d5804603522ddc00b0ea1153e142830d04c9150e2c4856c89271c0c10886ef0a8d1246117831704c90e860558408818b089c062828904d10e361638700841f02ac14e824c81eb134c079c9af0dc9035e16a85b08113066c1324085853a02ac07a40838dda153a034c30d0ce9019e12e8053871a06f2028c227133d00be2c988aa8047008c3d488c50c3a1ef2011c5f10f8222ec2f887c1041e00bc3d082c7092627a44998089010a17cc304849b0f8a1ee423382f300ce1eb4201840506c201a43ce87330e361c8444586b30c5a008c3ae874f04b60cd405780db01ae10941bb83a30a860e82011c32900a2014c011406980ce00bc3d0820f092617cc3e282f3010a24cc044849b08ce18243dc85f10f820b1c4f4825300d603cc3cc8083042225f41994067805e1e8410784930be61f1417980851266022424d84670c121ee42f887c1058e27a42dd87210c5a019c0358799042201a4199406b8526256a033c02f0f42083c24985f30f8a0bcc04289330112126c23389e90b761c6c445806b00ce103424889890f3a0ca402880530d12008c43387948f4b260c38d462790ea21f2017c4930be21f04313820f118a1ef4017806981061d3a017c0851266022446287bd0936119c2da820f13d201a4033806b0e9e00bc3d684910b2616dc38d888b0f4a15b2017c0851266022446287bd0936119c107839b13d216dc38e86ef121e24cc2028403092618242f8806900a201ac02980a51172109439183590a5600bc0bd8978921f124c30487b913d20a2c2c384e30a8e08442888798918b17c446247a5845e243a107c4930be21f043d2860d11750826104820e919f11fc24d4087861a1732041c087010609bc13e8799030214440ea4473816e11cc20b464389ea001601b827d00090b3616683328be3022404288cf0926174c2ff86030bda1ef42f88642921f1e74433c2f510f91ec627f88668c87181c3d287c50f620bac17987a10b1a190a3d8c7c50f721ec43ca87b5815625fa3d8c6070f4a0a042dd871b0dfe243c45f89170f510d761ae839886b717b42d741c784da071c1334069895201a43e089330f62100a034c8bb00d21ee4499840306b61014044808500d6129425488870f6a0e6401787a909ce02840478795084a1eb44e985f188ce126a034c933080627b4044808700d201ac2f884a5096212d449c49ed92661604258840293d7139c4e949e98ba6124a3d8c36d005e029420286350f61279e055840493cb0c1c4f18119056d278e142824a93c3176c2db49b784d226dc13349df8bca1d724ebc24d049204944eb49dd845209244edc2d105a6016a4ecc22b0952093412484c3098a04941e789d783d6016a11bc235046e1b624eac29f054200ea4e9c42d11cd27461e8812900b5045e21f84410b2604e408b810a939f273c2c6846108be194416b85ac939f16342d785ab05b219424e6c5af0b6615a420484bf049d068628181a109b5) (ReplayFast.packedGroup 6 0x15bc333ca5d10f2298a314ca390cce204c41887ed1096200441e838105fa18a413b89e70fb1199e51c856f13ce29922f8c8130fda212c400889b10f221ba23bc107067e123405084e3097a142c27c8375148223a451c832113ce15bc412884d107e20cc3ed88ad13e10d665378991085e20a20d8c5bb0f5a09aa050c107091a02840d8833f88ea288a0e2c24d067e093a0d8c3730676138c0e283730a360dd40d8833b097a12c427185f110262164428880111aa298451183eb0daa11dc115800b06b20eac3a6870b0d8917c619d8a390ade288c41f883308ce10ac2db88b1150106c61b9833b09c606c40e2c4ff147229fc2b78853109a20fc4198a670f4906c60d8833b10261fb442b885910a2208c40088ff0ef60e320d8c33b146e15bc40a8825107e1fbc41988ff04fe10ac48c871a8273204c5348a468143025c25e81070142071422180911489028625e837514820282049c093006102862468097096212f4083837306ea146c09c80a108ee28f403880930881028630883ff014104e604b84b1091a041c1b9851b042604e42f8889500e104e610981ab00de08cc1364117834a16ea083c4bd096201cc09c84f90a1a045c0d8847b020d15564b08816822f01cc27c850d08e2025c333856904da06bc00781168643204c53e8320822f11ec08b855508f6292a53ec2f3104511c60a48a7c827304e403a837306ea0ffc2384139891a0dcc03a837507fe184409c4a8385ea201a540c56f0afa1fbc13c880294ff204c534832094fb0504220413988f604e422041078cce15a4220810702da01b209cc139093d03ae0548a0681431014251886701d60284073826b13f200ca53dc227050e0922238c47b08e128c641787d70ffe28c44a048ad870222b253cc56f0f4129de43f88ba94eb023c0184a6b852e09322e1c2330b8505f60be8248838b29ac2b4828704ca07140cd8033011e29120a2c43f0886051420247478ad2159c0bb816c8e17159c3858747149611ec23b800a891b163c21f8443080a12340484a73900e0bd43f94a7190f223fa362c43f028a110a05fc83f109a02fc419463588a21b142c584430c6a05160a2809094df1f4421587ce94db1ee42214a6b8ad2071a534c2fd1001299e40a82fd1005299640a8833109a215c401883f0fb60bf4208827b110221f2531c81510de200a52fc441093604e45114a51902a0bcc41242b384520aca523c8590fda212c5238800949317742ed8820945f28bc5284127824e04a412740978896025a522c28714a526764ce8939927221442f28822933b209442b85e710a51b461448a528d5727fc12542b392f2093a04bc0970b2612c422182b30ad9122e36c86d70da2005434e86ab0bae291a193c2110bca267204bc37506da292404b8a45097a122c52f832700de29864ff88b7845a22da52fc375012e12f4520c2271481090601b824094bb200c426889b0fdd17c629e85f086770cec42d88570bb6214a52dc7b9088129262c78479087d0eae4ff824e812f291404b832509160db41d54a2f945e29242f288268f4b0e044c1432190b220c441e884b0f4a16e2000c0010e59025e52284b10916163c1b684430ada025c037892b0641296640d8819103e24244104a5780ee0c8252aca0f0849294e113824c949f002433043ab880a0294037435987560d62511ca2308810d661ac83969447024420246198012005219ec2270c310cee51188590bae2142085c33d06750246048810a86770cec2514a4b822e126a174c05700b20ba2245c48b148a002c52784a9097a292a528c85b10a6177c4124a4f8916291406a84bd14752936419884d107e214c3ed841b1005288e2ea8a22883702e420d4a3b801e28ec521c5671485292e11a81fd02d929262eb8a2e948f16e443c889a948b052c0a18440948715a40b64a3b88861014085c1190215122e03a8a3b00ee122c1938231064a12f41ba8a40947b08c451e448b8b1e122c21f4a4193fe28fe1428248947b06a40b64a3b8b26221611a888492d30a644d248e992d223a251cc859146f15bc42d4a35831e247a519c855123e2122518c849070220ba517c8550bb2208210cc21903d905ce0b9816c945b219c24d4a2b832609622c1c50b0b05261e0c0829704a1197e30389870cbd0d76252842508460f941ae4a1f8016287a501c3c7079a128a384ca03049d115622a85ab0e1218aa4b4c9691046176442c4a29879a27fa34dc56b04990c1643080ab080a0f3422f876302fa0942061c42108460e5406187ac80cb019434d8304944f129427f84da81fb03e407e4a2181ce24ca4dfc5890bd6148a4a8c4a509fa23122e1c23100d913864df8539063a170c4a884e0941f0e4c01a4539937e09b445c8539141e289c01849bf863e26fa50eca1d14411ec625287b0944f0e4c2704a2587b216ca511c5e110a928860a583e90402287e004800d0da128761f4814b0402002a50dc0cb0851286618580d5044e0a1418487ad04d119b641385e710a9013e336804e8bf314b42fc85ce9293089c143894892a30e4c1ca800900691bde006800900161bda2abc227050e155a29bc1ab0b7614dc4a8422583a607440f08224942f089c14387a89423249c5088a1580b6284e1ba84029423015c08f83ff0935283e25684ab0061248e14180370afa248c070464d850600dc326857c941b)) (q (ReplayFast.packedGroup 6 0x28625984af01411866005861883c307840f1824e8d6f02e44d7425f911e097a355c011019d10a640a88330fde20942148802888b10fc49d84448ccf0b1c39a86eb0b3d17c62948179098d17060c184c68b63203c4b088088ab30604522455380ea295a268c68905da272223cc3e706be01c21bdc5fb139508062e6820106f5115614b86aa883f107c4254429870218a2012c22700490c2e168830a883f123440042e98f660ba43d343ed88f229221cec31d0b950dee18f87a0867f015433340c1818200c2190c4510b1611520f3c1e703c6072a090c86102420d944d3412190c2279c5148968823f047c090824a861705dc2a94235846a05b2044c23101110ba6040807b0f560e041d242cd853a1f62105c07d00fe0cda00dc0090035071e3b185b082a300b401584d08273082c16641078b160542077c6030b65001e083858b1472041c2c585930ad2159c53b84e3000e0cec474850d038e04e407741c78a1a29dc27185d50ebe04e614285590d06114c3ac867114c5001e08385930ad2159c53b84e3073a204c1908851000e144c3f6813903221adc411419191fe0246108894c800f041c2c5839d064221442c985690ace29dc27184330a36296c0c084c7000e0a1c53d8a4505d21a0c16e802308821ee4048830b038d001e418884b10261e1c3a9856714fe200443788d50e360fb41f78871146e133c0c8837706f606141dd842914860d7c35e80310116001a190c1070b260e742c585690ace29dc271850d0a1617c419082850d061d6422985c108121d0c055817b136e1b543dc890b0882107c19f43218b26204c411832111fe1c6c4388a3706ee11d421045f18be2215a1cec1070ad2159c53b839d0d8a0a5c0c08683098e092401184028d8b0e74083858b0b2615a42b38a7709c61c2c35bc2850d0629322acc60f050a0fec2ac83f713fe28641a442679432099a341c059140911362298440873b041c2c585930ace29dc27186b70d06144c0c084c705d2113438d871d10e21bfc377856f109a20944298833100613342a28275073a15f2174c9fd05d229ea361c27f05021f1a35bc1070ace29dc53084c70a42199c33845c1814a1022130c0ad0c55041e5258261020d1496408886f0ffd11364a389f084c329dc228826082a314742268524820f28e42e0810714ee24ac43289ee820f17040a88a4b0676138c35b851314fe112c08346b78b8205442718a4b067604e22e0ca4b02a20cec27186c30ade22b42898181148a20cc05587db0b82245c14088251482113c36245c1909a1c0c35b887f08ea1702456c1510d0725ec28d40a1844e131c12684a7095202822e0c92b0b821a0a361c1510676292c53b84e30ade213440a880310de1c6c43886ff099e063c3f78513106621843ed827b122d1ade4268833115a20fa333c0ad14b9012e02586c30d6d0546525815111d2199c51c46b787460e941e283f28ccf143427186b710ae199c3afc7ef109a28f44018a670dca09e40c7875e8d6f143427185d501de199e1428a8084c31b1420440ef90261fb442588011136063c17e86e50d1e0964130826f04ee02bc3ec815f01dd05460a88a388313054c35b41519496142c28684e302a2215c419866703122a021bfc44b13cd06261378285051229443ed85b91162245a0a8ca4b0a16143427185f10ade20c4409884b0fda1eec3a984e3150224ac1378285051227bc41187d9011623fc16382f30e361c84438862d146e133c19a837f06f605440c44a81844e24ac25384a90966028434d45f18ade17c253bc4b9012d29be2db8a38949708a452584af0ad9296e233833b10b216dc38d887114b518d631a885894d320cc1c0883e94cb14cc2e74a6387a6016a530c18314992976229840894b7212c4188851121211d441e4a4d88a6100a00cc009003108de11782369497025c523c44b0805286e2be856f0fde0a0c3ed46839436291a0b8c6390d0605c2524c44b087d291e51d8428947b175452e4a3b894e12a40184a37899a212a519c73f0aa927c640b880706c61fca4d5c7e71072226c3fc453b80ea01cc29d48839106213a4cfc7eb10921ffc0c78a329107209c3f88817110620124b0c411101524fe14d824892330fa429e439984520e6244ac569050e092a33ac5690ce91cee336885910a2177c411466d949219b231ac80105ea208a04bc36d012d122e13a82790fc512264a685b6890f08d4256816d034e002a23dc99f0ffd106e40f82f50ff9025e04b8593045224fa1e5c229059e25a21ccc9790571069600581a502d90cfe23880d0814329d44db40978c6a112c05080dd014212f444a8097067e143c27d840513ce02b41e589190912121c499839908490f2e284850f06ea0f2c1f0c3ff00ea0f8451143cb880a02944f384fb0a1228bc2878511097a138c525846708f6293420d83cb0e7e1cec245871d14761bbc0c28a33123e1fa439a881e8797205c42788550fe2209c1e58804927f12c42b6433f91e60a2c52980ab014a11c419f80d09233296c211441b9012203c20d8810912b028404b88948837202c3e5841b0fe522562c785f31355220e0c7888309191e9653083ab04561b523bdc9a7075518a62468a770d1512360c7893e88ef08740f640a1889602842c585b106ea1d8a083c475087d028624684e3020e028428584f90a1a11dc19f86288e17) (q (ReplayFast.packedGroup 6 0x6c1388293035a012437342938f5a28a44e480dd0d12089400d80f3143e0bd415386f709c613ec28786e7082a1b32112c0dd02660034005800900420a7c288822481e717cc006800b001203cc34e829313521aea149c2a70dee03c42c285810526138c28c850713921b3437380b9083103ce0058009001a1eb42dd80f311450ea627483a90e9103ce15386f70be603cc05c80d90d7503ce32886e7031e03743448271001600240068133002a13a407942d7924219040718417029e119c1e4426b937a11ac38f40f381e6133a0cbc30d04d504ce006800b001204cc3668515004200d41d84133801a002c00481330d76065c154869c832f04cc35d80090016003433086f7006a28cc3738381128a27240cb86890c5201e4430837513b104ce005800d001200d451986e70cc21bdc4a289c9026629fa153c00d0016293a0cbc5bb001a002c0048021054e145c0cb42a7803625144e4860b001a002c0048661054e1bdc35d82d70d9a140435a86e681e30024005800d0cc21bdc4e286cd0e6210b435d800d0016002401087ad01e11cc64e286cd001a002c00486610dee10b435d82a10e612716398800b001a002401a8021138a28dc2bf83b186e60ec251bc95d0e61271612a87309147229436c489991161a8c19b43f988d622621d7c3f9075d1cc60058009001a198400c86f7085e1aec4f3845b14f119460068009001600d452e449f80da01c403785dd0bc6287c36b851d0e610af64e78078856f101c1e6840484670f1c1e6849e84630af42b482b684271c3c3284149844e271204ac227045602545078148835b129445181ad09b905d63d88393034613fc2528a5b144e08cc0198231042605d451b44a189321284552c12302c129ce1b684090046131a33ac46b11f915562aa867514e52a8e3fd82f510392a7e33a825894672a2c2978a5c93270b1c2cf494b88fe12623c6c19f00d105260a484208e6f1a7c45786a311161cdc3c68a328b07160c4994947829224ca48ec94714e616e20bec17d00b51c8e4c984228b0701d40a48723084111560c1805a866714742c142d78c1624720c4c58d0b5a0b5c2d541598e6a1c544a3412186660cd41028188810b016c315894a80730214151803901e302ac078408582420212069c4cf1095021604282270156101c22a83cd13cd021604280ab02b2101c4f380d3079a2a7a003c3ed000d2a860ff81b2953f08b422a4a9d87c60fa42504a9b815a015450349dd8452092c4ee80ad03d2016a54cc4a50ad92a5e40a88110bca201a542c18309851866006861882ab1eb42dd8a84825f13fc1d64113825e044c0aa4a95862e1732549c53507392a46004800d00160c8a547c2c7071a26cc2cf4a8d833a05ca545c4a509f21362544c85309ca133a513c1a3144d2a1e27987e48f8b12943e24a5d89f6129452e4a859196006a541c9ff06910b3640982cd104527b601189ec9503080c0f6495990e21c92439c56f107e1f6c4ac8802883f00dc1d188730d610b36400841f0daa0b343f64a5786da292a0bcc4a902f2130a492c8130cce208a487c8530fde1cd44124701924a1c0245dc22914ad16c643885b089a3134448745a98b5222ea53fc6b50035163e40f87cd103620643f186b50fe910a6214884c87db163c1f648bb807a28aa35ac3811176063c13b86b4872f0e5c52e4a639012204427a87e094c30a8428245d1863217421f2c3e507d2136252fca5d01aa223426d4033806600d426e435f941e0d7a397c4dd09b207fc29e438987121cba52ec4dd0f3a136252dc4db07ce137252bc2d1057d279651789e4949b18741604a4b898a07a4260432b907e213441987db0fde0cac40143258306093a154c2a912b506c619281b0947b063c3f14743902a1d0c4124a37819a1eb251ac18512351e863d088549467096c3b98a829457144414f89a69453229406a88f2844b16ec112475f8ebe21243f484f51059287617a891a8f5308bc18987a8940b207c51a87e293cb279442749f180ae015429549ef80aa060c2de49e5904e215440287f109d218ba4ecc2a113b1276e288829f13892766114897913ba092c0c180a700b5272e263809709850c6e18d85cc935f13a439a49ab805a00a401589a2934f060438581d503a207ec0d9499b90e226aa4b0c7e30e4a1fd24a9c7390eb61b524a2c7ad0b762292214c429107d24ee0c280508d9b0024006800b0d99248e2c5865e89c3159c27043418bfe0d02050c4b1014122b621888ac8c9b13dc32648b989fa2512182c29d060908ce11988b891070b4c44146738c06148a32fc6070cbe19cc1ec48d584b602f405d8a2a8ccf179433341918bca0642050c4a5014105c603f8170915b13dc491464d886219321ccc0590731069611881a48e5f004c397437b890a0dea448c3d113b505d625481749107089c4f248658bf6266a0d5c1ab112119d61568a328be312a42f84309861219d219ec28506790d662b9835881af163406b435587820d523aac4a50ea9171e2e38a1c804707ac011433980fa01fc19c47a1909e220c27487f08b4f169c4a9876284bf097c2dc475f8ebe13bc27387ea8ebf20bc27487e48e87200c24687ee8e4b13a444d470b82f62762375c17b02d91b5613987248d8b128424c81230276058235ec2a90b0d1226108848887c30f8452f41fd83fa06ca259ca77148d) (ReplayFast.packedGroup 6 0x6541318a4309c10a4e2b480a5052601b215ec009055f1204211813b09350a9e13684fd06b201bc2b484a5097212ec12a82a3814a0a4c1af806c852705b40d484d7084a271c210426d894a25441ac806f0ad22a6c04a8255014a004c23f81950842283c1ca817b1422189402c840107fe126c24c813b0bf6058212ac40513da224204ac4c30982060c038c37500b5004e037856912a21294009806d02f61c2c312837500e2136426d8395035206740d3800907fe0aac240877b02b6100424d40718e9a246429e83e70841004e252801306da01c2037c4a51532241c04a806e80e3283c26c84790e5d01be1158a5480db01b40374033806605f41e7807082af19940ab417d852e1d644ff817c806713fc116822b0ad600cc1b6890080e30f44201406f80e201bc004423d90b21f644218801102620f423588d30e6508de298852f00110856407881f0ffa1b543ea41f585121e120d8c94b032a11fc22e80cd1371068e201840506de014e056805a809715bc412804b117e2062025c04b0346209a025c0531042012c0d881f5042a201c2c6819683eb13c42b7891703ea209210ac73f009622ca029c5670ade209402983331031014e3fa856f104a16344038589104e012c0d8856710de1c6c37f821500a61f8a10ac4f7122e07d63da87cc824b17dc0ca847f093a04ec510411f8bee11fc2e7404b8ba606c43fa857303ea1f3402581250fc60aac0d188270cda265408389cf103a155408f881b085e02e443e875b1379047e1fe811f042a1204482813b08450856004847d046d047e4e7880700e6047c251845f0b4208542b085650a62138c0c4881e823f15a408f8160846f24140f9caa5093104960d185670cda014c4ca404b83ea174c2b388190346209c33689950bb6012c029c51d0005012e4e78555100e209c3e687f50ad215cc3f182ab09ee062440f8053009609242d188768097273c403812507ea08dc3fa84f70312207c2978531001204b401b8107103a06c40b78751037a07cc025877310fa02bc46e881a809713dc21887a30ee2222c38d85bf08ce11bc235804b1206206a092c7f503621a2c38e8124846f1fd40d88677115e21d4092c5bf0ee621f423380af0846206a029c7f5104e1f8c4e7880709ee062440f87cd006e15cc15581b1024a05bc3e2818500a62a7a092c569049a092409287630b4a0fec09f41f5834607d2112c0af032907d63da899483631fd4245867b0ad206b60c0820e834716240cbc56f1049062644d8881047905d6513817503461ec4446814704d20e4c2e14133805200ac12e876881e70a8c15740f188d6239a03cc58d031218ac23082d90b5d00d627a88eb07ea1d244aa83a28043143c12a837312ba27541d98495110d006e2f9858080330c7c00440158aa6172c1f485cc801b0a2c125400b80160b5405288b70306117c202400b801a002c06b82d50b1a08a415f8403080a0f3c3c4400d801614a406b400b84520b542c6845111dd0026004800b001a03cc00c8021003601e450f8197006a00540d682930dae089434485e7092603c201ac079143e002c0068009006a04cc373852d151501e6079801900f217740d8407981e6006453c81b1001216ec005800d0f5a03cc00c8021003609fc07886fb115e01e2078c021003603cc00c80f111be22fc366407991fe16e403c82eb05ea08dc36c41338042006c079801901e20034005800909da04cc50f82250d1209fc2ee857d0e061bbc13682930dae07d44d7801484db03cc00c802100360894344827f09da03c409988b5143d012e01b804a847b09e43bb41978042006c07980190f5a003400585bb001209fc0cb8688826703cc00c813314f107460c7870310fe13b42674133826608942c485ed0042006c079801909da03c4344827f0afa1c0c37781d10a4618620e8c4ed0e6904ce09981b1844a1a220cbc26f04f2065c36c413381e60064006800b0012178c2f386d70c32116c24f4021826600820aac4eb122223c2099c1b1143e089434480f30032003400580090bc60a9c2c486d6804316ec005800d001200d409986e7057a06c450f80f3003203c414986d70b1208f445f86cd0a8613ac2be8021095e17b44fd40218df605544e48181057a002c006800904da06c450f80210f5a16ec0e8829d0d76065431386f6826713fc0994155836a055215ec2250d1206d40798019001a002c004827502aa1b62153c68901e60064006800b0012178c2f386d70ce61862136c2eb0362287c1f68225036a0034005800905261b5c2c4826d02aa1342136c00904520b0408682d3057106c611286890f5a003400585bb001206c436c82a705d60bcc03c8237846e09b20fac2f3057906c6112868905ea06c437d88af01e607d400c42a783621bec45780f3003208940fa8688836303cc00c82250d1217742da800d001600242b786d7036209d415381810a7e25c429e41b18016003400482250b6a1eb42dd86d9050e06c411b8268854f002c006800901e60064078856f0dae00d42dd857d09c6137c45f86e709d61b32149c0f30ade0062112c0f30032003400580090ade0c8c36b41ad81e60064005800d001200d42dd84e309ca1b9c099c4a509b903ce0058009001a04cc00a81ad01e6287c2ef85d70d122a4436b41ad81e6287c06e86890f5a28a44e482f5001600240068035044a))))) (q (q (q (ReplayFast.packedGroup 6 0x7ca043c47f0036143c2f98341060e108404383df094107fe2f9897c80e717cc2c2826f0036144428784e30bfa0d040398839105a21243ea881f0fd2084401b842d084e1ff41ac80b9065617940ff831705ae151a0ffc7fd103e024410a825713bd01ce00d85110a1e138c2f985fd068207fc40c881b14b21f343f183810dc600dc21688e30c821a04233894107d61fd425080730a760c7c04941ff8036144428785f30b0a0d040ff87eb0fce1f943e3890907021b8c320894105161f7a0ffc01b0a22138c2f985fd068207fc41d8211063217942a388e113361bb20ffc01b0a1e138c2f98341044620bc19681ff10650cb610885e50a8e238437689590fed088e00d85110a1e138c2f985fd06820cb4048822300f20cac20883270dc61904117432d8702006c288850f09c617cc2fe83410c520cb4470835906550cb619388e10ffd0c9e193890885af1bb4379865705ae038c0a78a9c863307fc41f413d8b9e154c09e43178b221ca42e48319057d0a562e4839d057d088e2f98591062e118454a832d052a12142418222845f28c441d42238b2208bc52689e882b7056c1a5834f05b6088a1b4c73506231c544e1430988fa0e2a183c4810f310b3e14489a4851b17dc2c8874f057e1722133c48504cd03362c989368113089c0be83090ace0a3446c8089019a032c1b4800884cf0c442fc4141844e099a07bc6090ecd024e15f85ce801f0b3c4418285060e03dc11880930282003a049c0930282004226ec3950841031e0ad80c682bf13fc00340f382be183c079438594c2105a048c38509be0a6c45084dd152e024226ec3850bfe17f2048c3851142204426f829b100e0a7c3f084dd09f6008400d8a63102e155404885b88a0709140c184bf0a03249c2054293898602540c1817b0525137e46d838489bb0e1427d867e8957136c2ca43c781ba100c54d813f078e0ffa01ac27d006e129447580350f02190a1c2c385051e203c1a08811095617cc40b85d3100e23243f0821109d2151c01086ed093216c2255c8e107090ff6065835c870b0d0440888c90fc2037440387f304e2203c274818f0042202420b87cb006e1d2433b88970e490d0630488a6829305242ac870b042f129c03641ff8be616241a0414b845a093a00ac5891252140c2968385002a07fc23f82bf0296035410b84ab09be0ff450544db91a211d42258471144513662b384c3012a060c056840508ca114c2ca44c18ad2159c546417389c61304428849f106213d43f6890106da15a42b383ad04aa01b40ce81728983138c42885670982212a268c0330759130627384e910621fb41b98181098902a64bf845b0152230c315826d02f2027a018c031095b040c04c449f8ace23121ffc3ff07be11f421044998dda1ba443888af07dd125e1c9890a890f0abc243412184fa0482115c2530e6d05662ef815883eb177c50e4155885605520c4c4ed0311043611586ea814b089c0fa406d814a01b2082c10500d9040e081806c8197032c036409f813e01b2084c10900d9022e045806c80230044086400f801e0432068c00f01a112563f7864d1065124e3ed87ef115a20ca1eac0a908ba0f5223cc0470fad05760ae898486570cac412429388ba0a4a1a1c72b0f9a1f8c13b87f4854f11ac3fc82f5103508ce15387dc83f723b4103894c83871c2c051824a811f124c4ff82db04ca192c1a181fb14020afc00289490112070c2e782330ace14ec3ce8479011e0932249c265069207ec12481c31419124616f80330b59122e019812e808f011c154c2a9082f00fc20b80d888df02ac36844618b22124418b85f30b9a1ca424284830f39115e447887a882f0a844f384971181052e0a58a5e882b12cc2c343ef8b6e1334233890280f317fc03c43e380ea056c24083c883e7021c54e83e303e504f6043813d0791021e1e4808702c10ece28886bd0b510dee1db89f6868307741a0858486a30bf443e434d903a0bcc4064099813201b20ffc5cb02961bc2063c311069900c6063803083bb14240ee412383fe07ec2ae40878792015c09187c0809f057c3078350800b021c1bd83b2800300044c688550fba20d43f88037128600141f780e5003a054c02740ef88b603ba1f4c227147d0f9e16f83e58c0e16ca1d9c48300110ec605c82770e721d6c3b9435f85fa1b821adc5df11fd08b6115822d00d90d661ad82e505ce18ac191c45f0d510b662948a84857f120c15f42d38542236a160c5890cbd0afe2428008856f104443c89c2854f182430688550c86209a121c97904860ada151c39507ca1082149c26d080a230c051c0a300d9098e113828b136e01cc0a381af00a106a6385822714a606a44db808f14ea28ec1b684c48353129431284c3079e275a0b9c22b02e5069e25681a70e9a136a067c359107a1f64216883080271294009875509f227bc04bca9b00b5004e04b87d9094a25444188a9b132209b403781830ad2004c20382a30989004e04b87d912a220c44c8806f0ad22a6c136818300b212941b68263012a09540f281eb13ae0294009806d032a05b40d4819d0556033c2fd845684c70db404b87d912a220c44c8806f0ad22a6c136818300b2129427f8a7704c5025e54d809704db249c50a4097854e09b427e835900de15a427f84a500b2060c263809706da098e149897f0ef60acc12685950556) (ReplayFast.packedGroup 6 0x1ec03e81c1037e05bc0c2818f0f36089c14588a5049a02bc04d80df08c902160da81bb010a0e143dd408583760214116856f0f7e0db418041bb810a089c3cd82290f3e07fc2e982bb0f7e17fc3dd82d903761e8c2f786050f861edc17e85b90e2a26020ddc08504521e7c113879b03fe0aec3df85ff0f760b642e981bb00fe01f417683370d461bfc009857c857707fc2e98085044e1e6c114879f00fe020418a88a10f6e152c37482bb115e1e8c43785f50f8507fe1c787b703fe1eec3c9801305b20214113879b045a06ec20b870504ce15f220bc92100f601f407180af01721eac1c98424871f07fc0428569062a148c3df43158ade1eea16cc085036a138c27b82d883ff07fc04281b500fe020447b87a30576152427184f505b30c543d342bb810a08a43cf82270f361e4c11686ed11161b543d58393057506ee04282270f3606ec13b8792837702140dd87bb04de06d42828416837709e4113879a810b02140b789510f4e06ec3dd84fb05b21edc27a8469071e0702234c07f010203fc376854885b306ec45087ba837706ec13387b70eaa0e7416c87c2873b099c3db85d30bba17543d187bf08b6147451242d9894a0b620ddc4a503761f0c16cc56f0a861efa0ddc9510f4e13dc042816f00fe01ec2da82d90f6e260437686e901fe22bc0e081bb0b7209bc13c818505d609943cd42d989f20b642b787bf0a3a163426c42d98ade1d543df851d0446071a133c5e10bce176c3df87a305821f0a0e2c5d90739021604287bb05b20714126824f04de0a6c16187a306721a943778266838b02143dd82d901561e4c06e88a10f6e071437a862d0f4609f419c820b05861c9c173c79b05ea0e7216cc8a10f6e0e843df82d90f460b962ef839c85b30b7c49f4267838a07fe45087b6838b01fc040854a810b0214053c56f0f7d021604280a70ba6120c3d182df015a088c0ff40a7838a021416c80a6838b09bc13f824905be1e8a053c4a5013601ec03e81c50e061c141fa892101ca1e4c053862b098e130c1b084e309fa26320e2c57d11be13cc3d383330f6d021616c84690f260a0c0e2856f0f7e26b412787a305860b9417383390d461bfc2be88df09c61e9c2528084838b120c3d181c5135a1efa0e2c4830f46174c2ea85e10f861edc13382370756071427c856288d30b6423487a304fe120c2b787bf049e0b0c19c86a30dfe15f446f84e30f4e169c12344838bc6120c3df44698532093216cc57308d212143d3856f0f7e129400984fd014e0b64042448588621192241c5dd0bce1f0c4df87b688d315bc3df824f05ca23d2232c0ab0f2511863be89c30ef1109e11389e2883708b40be404f8532013a075c6710a4203aa20ac447080910463c3875310d90c3e2e585c9061e0afa1efc5670b990e862eb839d80361f0a1c6c4f707450e2e2008256871313e40034383845a15b21bcc4fd000d0c0611183a085ff16cc13089cc848f0dcc11181718812085c056862b048e16ca026c4f70afa1bec457804d0b7213dc2be870311d600dc18082f305fe25ac0b8866b0ea206fc0b2801c869f0d6c4448642854f16dc2dc82a715450d2e287890c865b03242564315844e0e2411643118156095a169c0790682215203cc54100f10ae61b6806c81b30c442a640a185720c54189800880f302842ff807912ba17f43da88e1007a28ac06e87a08143215442d8a9b004220d406e8827048623243f880a109ea1cd427d84a511b60b4c37686f5012a19fc13787dd01fe18b42818805006e0e34312874901220db41ba8185056608d403640a180422154427885b01ba090c4138a9b0fe227944d7867f0516089c47080a10dda12cc07f804701b215b4136816f0b2a0b4439340b780660caa059c0b7016621b2195c4a507590c7e4d989928637085c20384b7049d04f6200813d00d90bde17b838308e50c664c589bc862f10b44de42d7815e192a15ec2170962101a15dc421084a120435542438486267212bc251030623d4203824b06da08b2128c24d04ae0942121c597032f006c517412988d211b431e407185161052006c227001901260948023032e131c0248070832f20940cb856f1045065e252881f04ae09341378975053e0a8414587e30fea063c2c7835d080e02bc258825d0b021a2c2e9887f032e258441388cd1041065e40f828b0fea206414f87e309de226c43f871d04862472024c18304ae093413782d10252008c04a81971046142400d85110f220a2c51788270fc61fd42aa804884af15ac539822c8097012c111c45f05ca088a025c04b046718ac05682e7081212fc1b6814a8097012c20142178952085a025c40501561f34056809b01ae201c3b8873d0f460d841ba837306da071c3b1805b103208b403685670b1616242d9818305b209240b1881d104e174c271826f0afe208c0258431122e0a1c38186fb0fc60fd44578037128622b41d182bb015e0ddc212881b06f226ec05986168447119422f862b0306088c127856b045a0db4263422388be060c232862b0802131c2f88216842b02bc12d41ff8c5616ca0fac3730a3507ce15f831b0011069e0238403080a219c2518a0307fd04f60d382bc81b3006c41a82330fe1021e0c781f480e728bc2db871b1116097412d82f5147a106a00dc5f301b2037400d850f0be617f41a0807308fe07fc043813d0a76)) (q (ReplayFast.packedGroup 6 0x1df40158029005a00e43c3805f1342107202fc46b00bb006c169401588d6005420e404f8ade1e2a021c0430f0e013c3c5805d12f61dd421589aa80bb13940838782809f010c022c56f0f0d010e020802b004e00b4523844b06c2227c3c189e70ec2010c26986e30202221c3ba842d0745010e27388870ee9005600a86ca808301043c385090f06138c0158029005a006c03c84d30dc61904259877d08d61072020c4e3007300ac014802d134610bc3b0842b0eea0dcc430401590fe1352008c84103ba210a006c00d0f2e00443dd829f00221eec006895b0f2d004600a87b700ba017c021806100820114008874b09ca099c027818500fe020436d4011802200343cb84a5025d0046006879700221e8c14b81810ade094413087be802300543db8267009e0614008879b007201fc03e807b0f3e0bb444c893c80f701ec29380a680f700343cb8181056602b431580a6802b034405b80150f4600343cb850d009e0614008879b007201fc03e80930f8601ec17583370d46222c49e81190f3d024e05b8015028e1e8a03dc5f70246024c15f852d07be01ec0d940b7801a1e5c286860f043e18ec053851d07b203ba00ac5d3001a1e5c286804f00221e8c2ee85e30f861efc28e89cf02460c8c00a8179036501ee0b584c2809f01ec02785d3001a1e5c13387b7016e1f0c2ee839d0f46087c31d40b786b2029a041c125080901ee00687970a1a013c13387b6809f00343cb808309fe020c0068797016e05543d580f70f4e00e43d180c30f2610c403d891709e22a6c02787b680f700e403d807d0e0a1c1c490862d01c6063405781950f85030e04181550f5600443cd80df05ea0bb43e1879f08fe16442e880c281bf00443cd803900fe01f419b86a30d3e222c4578215032a108c33c87c2810703dc3d380df0862020a06fc05d00be010c0308041008a1d2c008879b01be1edc0c4819f0f8604643cf81a905d60bb407987a2835300443cd819f0f8605543d5847f01ee1e9c275808100f600e42be870307ea0e941bb86fb10ea24bc12d419f81be1edc07b87a709d600e42be87070c5a1bec457818d0f4626c4079418d80221e6c01c807f00fa0bd419b40f381ee00343cb80f3043e00f414b81d28313017402f804300c20104022874b01be1edc006850d0f2d037e07b80df0f4d055607b87a700221e6c01c800d0f2e15bc3df87b503021e4c0a580b9042e02b40aa862b025e1eca0a5c22308120dd41b687630295051e008879b00720bd4105869f115e0d8a08cc5910bee0a343a7853303e503de00687970ade1efc289818106e6088c2628217081103962898181049215ac1b3822c81bf00e403f808109d619ba068c51d014d00460088793001a1e5c06f80d101b30a1c289814881a31e4c006879701b225242ab81471156034453a855881b31e9c06c8039001a1e5c03d806100be0174022807d0082010c3a584eb05d21ae432380e50136156206fc0d9007201ec030805f00ba011403e80410102010c18380df08fa0c24210842309ba1e9c1bb80af0e9613ac1d2885d01c5037e06c8039001a1e5c03d807d0012285c0cf831d05d6286446587c30f4602bc2ee820b0d4e038a06cc227001a1e5c143803900f601f40088793086210bc3d387ab060e0c2400487a9142e067c18e82eb1432232c3e187a3015e177410586a30cae037c04d840512fe09344b1824a809f00343cb84e309d61ecc338832a807300343cb80f70f3609ec13a87930f4600e410f80d9009d00e601c87c30582029a01cc7b70bb600343cb80390f4e13c403f80810a9a1ba4457886f07961e7a07bc00d0f2e00443c982810f46089c2b7817d08b21efc29383e681b30b7c05340858bf60c343c68092802300343cb82270359003600687bb00220a0c041c7930ade1ed43df4011801a1eec0088083014d0046008805d00be010c0308041008a02143a5800d0f7613b43db85db13021bb437488710dfe22bc2be89e1099a119c207837708421eaa041c011001a1eec4e7879f01b21e8c2ee88ff1162020a06cc01100860184022805f00820174339800d0f7602143a589cf0f3e06243cd81070f5e15a4276807b00fa0cf414280a1013605bc0e086770cfa22bc44b8921099e0614132826905d602bc2df80df08ce11ac3c9818d0f55020e02e805f008601840208045010a1d2c00687bb09da15f404187b50f25028611382df147d020e21888bf0f4d0146113854e802300343dd80a706b21f0a006c0dd001a1efc2ff808506421ebc02e805f0086018402080450e9607743db801b0f86116c00884e900fe02043d182e501b21eac02383c6802300341a587be801b00343db83a100ba017c021806100820114042874b09d201fc03d801101fe006c06e87c30f46260437488af008e16e43c982eb05ea09f43cd893b037d004600687b70742017402f804300c2010402280850e9613a403f80810105003600689310f450036006827d04e21e4c07b879a801b071404281b503520ce410582c3058e0bac3cf82e704521c9c006805111e605ac0d7826314ea01dc05082310b26046400841a9838a017402f804300c2010402280850e9601fc03d86a30d3e03fc45781bb09c623343e181a90cfe05bc3cd818f037106a60da81a912261e6a0d4c28b035106ee07f865700ba017c021806100820114042874b00fe) (q (ReplayFast.packedGroup 6 0x3943b185d30b65039601380df0446035c406837306ea0db44158763038e08b42b3884701ca016c04a818309c6052c12480ab04de1f4c48b86fb115e21bc2dc87fb050a0d32072c70f004d037e013802f844608ca013c56f0ae621141f6802f004e036419d40278ade15cc1bf87db004e00bc2258887106610c401e83ed147216e438d871d0dfe1bbc06c885309e2286c48b85470302057c137894e81b32a6c33840578ad6085c4f6402f88961014056821701b1009e2b983ed147215bc1758057005e009c0508a5114ce0a143ac80df089e114c0c18a4081bf03642b38a6d0ed5036604a8a770805009e17580270b2610fc1cc8452804f015c1758a5114ce0a143ac80270ace272c46c81830f721132013c43f088a114c3b5802680af08a41138a66805f0bac02b802f0142164c011843e80af15cc1f68a390ade015c3388a5114ce035406c844f0805036629581e9148103561e784bf1481015e02b80ad067e0db425f822d05660eac528401f8782007a068c44b07c10336056814a8197147c26440a18142164c0658443110a0422065c59308a610ec45d40a18452164c253856c810321fc38e86e3020220f42da84cb0142210c0038923067616e44b2886f0102200435682850e160dfc225897b02921f64067875f10621fb41c0803712de0e941b083c50812007c1a9806c814316d423589c30b7e174c19d82eb05fa197c16f88010ad20a140508265069206040c18a00819315a41964063872a0e4c06a8395072615a42b380630192297c27d84ff019a032c0608257080e0aac1ba84bd075503361c98063019215a404c82b5019a102408e843d021d0336031839507260dd406680d0819315a406481430131018e1ca856700c503562b3806d00c7018c06a810c81a3016c0c183930ad2159c128824f0566052c1d581eb025e02544e584fb09ae1d1c2ca84e10b8a0aac0608422819b15a42b380990236040c12784bd14bd031603f8078809f01f4027404d8bbe063c13886df13ea115c1b5400d801a104200ac015001a0132061c015001a04a2059c015001a02ca05bc00d002a0dea053c015001a0482052c015001a044a051c00d11a9027e00a800d04110196006801500c9024e00a800d01f9020600a800d12d501fe00a861a80fb0054309407b802a00344354079802a003431e4067801a005431c4061801a1882029c00d0c65013e0068614808b00540068690807300340c9402d8ce20252015c053080900a649381a2802b00e43c38015009d009e0c1838b098d00560138771002a1dfc303845b12a200a42d9851d0a4e05743154029804e1dc417082e304d9009e01c8787009e00e43c3802d0ed209d4099804500721e1c016876904ea00543bf802b004e00a434588eb094a01843c18971066605bc3ba84f700cd018602280390f0e00b43b482750056009c2798748808b01143c5876500c21d8401c8787005a1da413a80150efe00ac013802904ba1a3400981811242038404d814a80c300e43c38305009d011601c8044805b00b43c780390f0e00543bf856f14121e2a016c0390f0e009c014802d0bba01843b2827f00f21de403d876100fa1dd427b88ad0862245c04d870307ea22741c6407d802a25443bf407b860e00543bf88690356031203cc0610eca01ec01c87870bba00a403e876100fe1dd44bd807880ff00543bf84a500721e1c13f802b004e00b427b88df0c9a1c0c0b788eb07ea1d241c6878306c213e4262407d80721e1c13f8029005a01f43ba874111bd01f601c8787002a1dfc45c804e80f701843b280390f0e10bc3b0842b0eea177400a877f12ee25ec1ea86710efa1e0c279836880c300543bf84ff00c21d84148814880c300e43c3828100f600e43c3865300c101ee01c878700f6103400a877f094a177445788ff08c203343b6407b802a1dfc3bc828702e901e6135877c807301e414580150efe13ec2c080390f161da42e985e900f61e3a01cc7690b2e01e400a877f11420a6c121803900f701e414d877104de00ac01482f504bd01e600a88db0efd005603c8015005600a42c0858509c609bc0a886e50d1e0974145876880f30054013802d0f0e15bc3c58223048e279c3ba876109d610c40a886e302020e8c1b081708083123c5324015802a1e1c0208607009d01ae26284c90ad612a425386710146093a021c181052e087c286870b03aa0734021898714f603940fe803d01d20d1a021c2970a1a060410f81d50e1627fc16e851f0b7a1324253869b06e2027c01e4041802a1e1c035878b0082138c27284eb09da1e0c3ba861f0ec901063b880150f0e01043b48275005600a401680f48083010c3b2801500d61e2c03c87710c0601043c1404380d61e2c3b880150f0e174c0c08a7b05aa1db42f686030f1e1e0c538804280f31dc43c3828104fe1d84182876480d700540224061844e009c014818101b21564107877501361d8421880e080bf085c2034043805600b427284d2808300ac013802d0751005600a803980361e3a00ac0390eca174c00a87790056009c01686090c1a1e0c3b884e909a61b9443f83310e3a1d242dc827d04e20bac3b080a50ed100e6265806b0765005600a878f00361e1c027803909da1d94275877509ca1e0c00a878f008217ac2c4851d0b56259c0bf845e802b010c3be802b005200b400a40398086) (ReplayFast.packedGroup 6 0x1aa00cc0150ba600042b9822700320cec4ce8285061a023c1a482db13fe249c50940198ae615bc000803b002a15dc00287ef0032249c0158055814a1022015c375012d006611385d31066016402a81830a4211bc52088770fb623a44268037018e0d8401589ef00ae00642b081e1080204fa00cc83307d60fdc1d386b1002e006408f85cf08ce02fa00cc31d0031015e3ed8551036220cc41f8a69083d00ae29082270ace085c2588295152607844ab82bf040100162e9803b000215cc0c0802b044e0a1c2378a45029213fc286833b133a192c034878d010a0c344fc80050a7601b404488aa805715cc000803b004e249c461822d00ae013c1ba802a80af15cc4ce8a1302f9009e0c085d300b2009c253890b06da131c02781e5067626742da817d052e15a4541865b0b8e0c3a013c05500b206042e9822d083606b44ce803d0a1a19c410d887702f2073c550855c802b00042b7803b106615cc01380150302015c1ba836d083608b441281ad0fb610c4140857d0dfa1c0c37d864910fe22bc43a801700be20fc06b8559049e0acc40182c3102a0bb436482b1015e10dc0ca8a6e81af00042b7821700da04340c2819d099e213202fc0010ade106c41287db050200ec01e818100be026c056806d00b6058c035808d94f60a1c0cd81e680d71034000856f007620cc3ed84310eae009c4018873017210dc4cc8997011a01fc061405f8302156415988030daa205202bc0150302015c02f84c680af00042b78015007620cc201856f120221340c083d1124e015c4fe8803080e02ac3ed827b122e1c0c43f84cf099a06141bb810d00f9013e0c0850d014a1324080806a802b013c00a80c7814a101a01fc51f08b200fa052c0ad042e19c42638183124e016c01fc3fb07a50056027856f00021fbc01d883306c20db40528015013602ac056806d09261f6c50d867102f602bc381887707ea21344b786af14d1005602780a50ae600042b7836d045a0dd41b08541007600fc3f788330eae031c3ed8a1b006e0a0c381870507ea24844a1896f077e0f5c1f986c101ae0acc1d58815104a281c0ef852100a621dc00a8153109a28e4071822514d1031e06380d78306281a063c56f0fde11bc159824f0756200c4e888150586209446f82ed0df61c1c43a862d0d9203b419a40a5800215bc1b6822d06ea1fbc01d88330af610c43ed89e7062202ac07582890532249c4018825030621dc159824f109a205416187430c520bb437c868711160f7410286490d460ac4052833480fb242c036404f800215bc42987ef007620cc3ab802707720ed403e816f030605ec49389e70fb610c424a8a1b0e061bbc106816908060dd41b6805b01160444027407d80fa00042b7803b1066031c38880d6818f15bc1ba836d045a031c07e880308de1f6c2188a1a818f1c0c06386ef00b6243c05683aa81fb15bc3f7827906da08b41ba885311be245c21587db107e02ac127877b05660b0c412890f0e022052063c8530e061bbc487854713fe2a0203ec027077200ec2b780010eae27c407e837506da12d402d822d03be07ac127809b015601b424987db018e058c0868803030a02c424a807d0cd2007207ec00113e2035e2b78001007620cc07e8853018e035c40140fd886221843ed40d78ade00043f78279004e0edc1dc803b10661d5c46f87030dde21fc2a3820d0e4a07c442688610fb6035c41f84070136125c249806d016a02c40b180c481af1fbc41987db006e09e446f870512421bec00b8757138202e405b8493022a038a063c56f0fde20cc23787db08620a0c46f87030dde243c06b8a40807715bc000802706e603f4063810309c612ec28584fd0a26218442687ef0fb600ec1db83b5020e10bc50d870303a21bbc43f8803121e13345208377075d041e2b781030a261fbc25d837310c21f6c141850b09fa27c44268853095e138c1cd883f080e09b407b8059045a01b44eb810d030a2a2437288710d1e1bb448785470a8a07c414283f110061afc43d825d026a019a081c373080e085c46240c781fa15bc00083730ae615d42bc80c7080d0406011840a818f174c05686710676267405680ab0fb6085c4a888c5110e09b442684bb0a26116401181e514821fbc06388031266063c44d81950dca1adc41f40fd86e603f44ba80ad042e170402d40fd80b200a206bc05904d903362b58217049d012e0c0851312cd000645f88bd06ea1d8c07985d3005e088c1f3802f117a0dd43b1822301d216242b4856706da0d84080804b01ae20d43da80ef0fba215414084f10afa1c0c38288eb07ea24840008181075a033412480fd00b5000641a885509e21f7414087630fe200dc321874902de0594066870900b6026c0ef800081af00bc45e83750ec6040401380ef009600bc45e83750ec6088c07485690ace1ed406b871b0dfe041c36181030afa2a1c4174107830204bc53d885e82071b0c2be88df09e21faa06bc02f0f6a16dc23389c3009623fc11180d7117a202c48e8375080a0ffc1838a2c813f270404f8546820315cc11189e71186100c2028013045a0dd4056821700da1d8c315805b012a05ec077851b049203f60e481ec81ef0e1c48540f5886e0ac2079c22305fd03961ed82370f7a002206fc1db0165009e01380df01ca11442c580e9838e0dd445e40e581be009c11188bd06ea)))) (q (q (ReplayFast.packedGroup 6 0x2d4052809b017e03743e640bf800a226c372868f04ee21ec0c7825d026a21c4376820d0a8a151c1eb820700ce19a435f83d7077e02fc06883f0817f059c00e40b5804e029403780dd103d029603b802700de001419480a1032e029442487350dd222bc00d891305a50296002806f00ee02840138329032e026c1298717031e226c37186e50c821a3c246825d012202bc010862f045e08a41ae856c81430d04013409b808e009e0138405004e085c4618382812f085c00089e70fb220044438831109600141c080b9085a25044d186cb030a21fc04d836d012d026e00080550149013e26384c50ce227f428d404b857a24aa013c0270142101c10b892a804f0284000809b00de200401388310067000442580230fda063c4218005080e02ac3ec827701a60ee41db86e50d1e097443d81f7016a02e4058800d107a058c07b806c8047144c0258181098a008c066402780022004050806f1096009c1c080330fda03243ec89410d9621fc000804f014b242442840338d6a00ca013c39b0002028403b806f107a02fc013806f01420e6c05240d1806e063c13b8005037a19dc44b889a804f0004400884b000a060431182970086204c1288217098e0f444eb852b0836242c432802706ee0d7c42c40bf88b202841cd806f017e02964938407042e029428d8a4a817f06040008801014221843ec882304e600f4223807710ae249c0138407042e131c01181e501a227740e58813030a0bb405f40d1842e08ec2b640a1800201bc425800506c20dcc1ba836d08020e2c418822d04de028409382b30f4a093c02d88131046078c1c184a90962035c40080d1107a0d7405780c10d9200f4155868b039e21fc31840d7800212a441882890ab21f643f680d707fa20f206bc00100de212c0028381085a0902068c38105da031c31487d901921fb2050c36d045a12dc2b6409b88960514050843e81170bb44094085830612f42804017800209dc05c80e10d0a194c0c580170e72270421b8637001901be00080d7010a13f441884ff0fda03643ec8037002613e42528005125a01bc400883d04ee02e4072809b015a038434286590ca606140c5818707ea21d400b806910fa1ce44cb8941026e119c1bb800d04da242c045863700b2060c11a843701a2210a072c257080a101c15583cd06da12f43d240d9894a032c18840d789f60212065c56d045a08ec4314085894a15b4116836d098a08e411f8256810702ac503845d13da025203bc223005e03a2035c1d9001500ee17882ef0017075c05b4005800a138c111802f001603a42c484d8806721843ec403185be00cc24885b30ad2118c0be400589c60014015806b000a138c00087ed007620c427a84ef10a2212c3aa84a513de016c0568227005a0db4041887702f600c40728397046e01dc5458a0b0abe156c1108345084d020e3aa84a513de016c0568227097e020a002c4e3000a03240818084819302ac14e818104a10216000806b1062001405584e30fda13d42778851010a212a002c00100d6138c00287ed007620c427a84ef10a2212c047c755094a27bc02d80ad010b10143aa84a513de117402d400589c6040c035818100021f6440084e3007a00142528901002613441ba836d104608b4042883d0192023c4f785bd0566093c4af811b10260b0c17689530daa119c34384410c9203d442140c980d600040b9822d15310216480836d045a138c54c817312020db41168a99094a060404781a10b7a0f6c00484c101910016000806b106200140c084e31096139c428808f010a009c503408580020604428808f082a0212063c38111f1021600089a7052e208c0c08851010a023c159881310020bb413780c70eba080c0e78185017f096405f8686818f204c14b831f104502fe0a68992811f02b410b85bc810b0dd4065406b9192138c081801b05a60d0427188e50b0e09bc2c085d3000a01ac3af837506da129433f82a1045a0a4c2818085011e1f8c3ef82f50a56246c0f58185049e025e086806c811f138c2c384a50526140c33f801b05a60d04472826f0b02174c27a847b10421ffc04480910ffe149448d8721036e18b43ae40858f9e1f9441787f71032084417a808501130acc0368a350469021640c80910eba1a8c115888b0daa20a2041c127080901ae271858700d600b62038711042e00b2035c4e30ebe189412284068077138c081400589c6000442b803b109a23243f784ef000900ee000885709c6228442988d70fde13d4002c103106500062b78001007620cc00284f709e213ac3f78853109a060406c887680d30f741eb83a480bf02ac144825680af1434015c2870291006622a8a40802b0dd41b689ff00b608b41924005800215bc01d88330ae600542e985770af200143f7801900ae0dd41b6805f00d2026c05580ad00da1f6c02d8163006e00ac41f808311d227fc035402b8ade00043ed8803017200ac070408381060ffc4a5406b8ae605ec19d821d0ce207b2034c40500bf0db4116837510061fbc4198401124e27b40c182b3075620544748825133a21dc42684290c5211fc4814057800a15e42bb85d3007615bc000857300ae20fc2038861014a0cec4ce83e31266065202bc0010ade200c3f7803b1066101c04d80ab00ae1f6a015c6550056194a02bc0370172038434286550ca6061c015c875002e) (ReplayFast.packedGroup 6 0x5840d2830b07ee128a004c00100222144010801b05d60bb4179880110b217dc016802f107a047c0208535060e0022017c40d0022000400d82ed100220c4017805f019d00be000801100360bcc42c83ed10860edc17882ef00ce1afc1da885107e617dc1dc807b0d5a007c1758005005e119c2e7852d073e212a017c0010022006c179885907da210c1db82f105de019c35f83b510a20bb41f983b900f61ab400f880100ae1fb41568329000a011c44586b310e2250c01787d8808f0004008802100360bcc42c858905e20bbc1f68843076e01ec42b83b50ea61b4c023844903ae014a023c001002221641f688430ea60112016c50b093d006e1568329000200444288021003621641f685891086215c163801d0d2a222c438802d005f004401085890ad2159c000802f13ce20f41888459004a020c27c82cc805b0004008801b10b221443ec8011000200842c4885707da210c163801d0c921a8434c86450d2a21c4152888b076a0ee41db8753005e00b441e859903b2075c0ed8045012602cc061846d00fe02dc01cc09d0c7d00b600880210b12000442b83ed108600bc0168831006b142c081402f802200842b38005000211fc54d842104da0ddc4f784cd131d00b6163800100221d4c41e89910daa270440080570fda09f409c80a680370ab41948001002221443a980210ace16d400d858b09b6112c42b88e9107a279c02a838912f627bc1ba87d91062033c02d82f7022223fc38d8719054a05341be81d903ae01ec4c983c300a5006e2da82ad0652000400888510042210c2ca86030036007432487190b7e116c233846b107a25fc211849d01ce04ec433401d800200443a982b101f203ec035401b8586084c0774011804200442b3850f1189004602e80211536004400d85b50ad201c413680590059006e008828b118d0046154801b004215a42b38005002200742c9809113b60d0406e87e71076056440d401d803600440108837003a00bc0ee858d107602441ad80dd103500be00d8011106e007401780dd054d007600d801110521fe43e880210ad2159c002871b0e4203fc44586b30c5a00d44ed8341005e2a6c06e87e7068620ec136881b006e084418181df05ea190c19b898913e6245400e80db031619a40348066806b1d14010858d0bfe02442c283b707720bf4137825904b60c0c05880390bfa20e2008c021006a011c025804d0b1a0044048882b05fa17fc23585850b7e09bc38d888b06a101360258047006a006c01780dd009a1c6c153404d8172222c152879510320c5c40e404b808e00d4010858b0b2600bc04880dd123a1c6c445835104de256c1a14047806a00842b48567000a1f3c00887db153603744ed834104da1f343e3834308f2011c2c981910121011e17a801b0042159c00287d3009a0fe43ea818509f6295c3b740118042162c2c6809105fa004439687d30bfe24341db83b908d616142df826f0e36222c3b98259014602f405d87d50a0e1f1c0c3818b01890046010858d0122162c000842d008e23ec024846b0021011e010858d0122162c00280dd085a2074023846b13a6207a024c795111e0d6a023c81d08d6235c1d887e2806b006c01080050f921fdc01a81dd0b16163448687ff0ff6024423589d30ffa141c06e87df02b21fd201ac7c9085a00842b485671006276c1a080dd0fbe1ffc0cb87f5008e1ff427d80350e3a0a9c2c9891c808f1fd40028326805f174c06e85810a12065a00dc2a900360084024858d0b12088c01788bd080a136427d804680930d0405f805d11920d0400d80210ad2159c00280490fbe1ffc54d80dd04da1fd402c818307fe012c3fe849709f60a8c1498a4b04aa0564200806d090e0242025c7f50ffe001424c89ae80930d0446480730fd61f94154801b00422a6c06e826d068601243f1805905ea0ffc03b804b0fd215fc4c1806f0d5d01ce46482a90682006c039847901ba0d0c3e682f500ee021c3ea407780422a6c136818300b216d42b38497011212aa039c341004215a42b38a9b04da01640c183ff00e6125c27d82a30526292c09e825480e70d040108a9b04da01641ff801b055216d406e804904ee2324002804b0afe01bc2118467133e1224502406f8b6a02bc03984670d89012e54d826d0ad2159c1498a4b008e0952024c5690ace236c12b80ad04da1a0c023c5830e45009e0b6806c8037009c010801b0682011c14783070092101420188c310ce0dd41ff849b08fa11d42ca800906260a2c4b6806c80930084013801b0ad2249c2258459005b1654145818312f20922013c1dd0c02116c2ff8307034d00860138341005a0124037809b0042009c03b88030fee1ff43e487ff00360b4c2eb804b0ff210b447e867508ce29243fd404b805a01bc02487fd0ffe009c04d80771006008401e8a2b0fbe006c16985d7000a126439a80dd0fe90126013828b004e012c2c340218042009a016c0270042009c024802d04a6026c037803d14561f1c3f483430fc61f9405087e7018e0bd402e40a1805a02840378253004e026c01e8a2b00921f8c1a187e900ee065c002801b05a60bd42dc86e10e360ddc4458425015e2622024c0dd004d00b603b8027014a02d449885090b0e00b406584b70ad6085c18d8049080902d603b8027016a02fe0cb85d311ed02d601380a5016a037441040b5804e)) (q (ReplayFast.packedGroup 6 0x1fb401b800d08da00bc4f5884a802f004c0088001000e20f401085690ace00140be818109161164535884b012e0b5c20c400d800200441f68843076e16d40098007107a000c2a08005036a00dc00f801d001a2004032802b0c9607e442580af1369003600e82f907720edc00980110002001c41e875303ae076c05b800d013a005a00fc00100221d4c34c864503b2075c05b804501f21a5435983b9076e004c0088001000e20f43a9800500f61ab400f896f0826075c05b81db00720032005c00100220fb442187530042159c011884b004e208c2fd848b0fda00dc0ec802d08921674005802f800200441f688430026001c41e80210ad204b44e086c70d9e1924323801d05d604c417d826f100214dc132402d800200441f688430026001c41e802d08da03ec4e084390cba1b1a016c001002207641f68843076a0edc3a9802d00f60b2c1648052805b000400887ed07da210c1db80030026001c41e85410b3e1c4c38686571116193c00e802b017209dc4cc80e101c6019c08a815680570bac41185fb0b6a2004032828500a207bc0ad8536804f0004008884b076e000c0098007107a0014163802713261c4c38680ff11160a9432786d51382007440082eb05de252403c87ed0cc600dc108827d0331009e16383b5076e000c00980110002001c41e8753000a112401386950d2e0a94377809e804f0004008875300760072011c00100220fb442180030026001c41e800511ce242420c84350dba02bc05c814d1002264c32588228033000400887d9001e204c00a8831000e20f4001854110b20cec00c884b12120e040408a7d13050066010800100221f640078595089610cc0018541067600544188013000e20f442c832f1026159c00280191046122c3f681fb004e200401189ff077a00ac38d85b90b6e0bac23388d90c3a1102015c6b3054a11cc03d869306aa0eec1ab896e804f09dc1a8888f10dd008e1f48285084e05ec036890b0722050423888aa8033000c0008011001e204c42b8007107a00140c880490fda200427f802a801f000400880151062000c0098007107a150401080050b22164c42c833b108603c4135884b015e02e44008557001e1fb41b48822802b000c000801110ae001c41e85410042159c002895112f600a41b988c5110e2a6c42180590a26111c01987ed10020064411893906d2199c42c85911025004e0088001000e20f400185410042159c002801310960054409858d0b22164c19d802310b2210c54d89c3019e11ac136871b06e6247c0c18871080e0614266823506ee01f200ac0150047004c0018541002200842b4856713ce02ac064808303ea101a00ac00300020044009800700420014067897b108600542c48857153600a4443837300b2111c01180330fda20043338019104500560088007019e0ab40108433117e1652009c0110026001c4a887b5019d004e0018011000a000442b8a9b002609b406480ab13ce01640c187ed080e005422382b3124900264118939151e2002003c0070012000c2a08011004215a42b38027153609b404a80590306292c12a81eb07fe092420080ab055e00b406a810b126623440ca8595112608c2016c13f02c2233c3084027800e000400880091062000c01085670b1a1624054845b102621643ec840306ea1c3c02d862b098600b40b7817f10460d3c3f640078002004401085690ace001c4258497005e2a6c0ca847f04da10840c1806309ae00d40138011004213fc2b4800101ca1d1c29c40358e8e0302017c0110002008401788430b26136a017c0110002001c42584970012000c2a080210ace10cc0178595153609b402c8183056602ac036823509ae27e42128947084100be008800110b2000400880210b1a204c2cb83b500061d4c22d840306ea12e4387826d03be00b441182f306b61c64324803c805b0f641f240078002004400480030a820084265851b000e210c016858908b6100c1ba84b9097a1c3c136802f0ba6289439d402f83be004400080210b1221642c688130b2e0ed43a9802f006a208c179803d8ae200741628060806b0f6410c402f800a1a5432488710e320fba016c001002203243ec81810006215c2658009106215040108569000a2a6c136805902fa208c49c802d100209cc01780af006a24cc03a8481027610841e483770c2224d42c8808a806b004400082b3082a204c4c989730d9100be0088001032a109442c863506ee260a016c059019200f40c080110042159c2ac804f011a0ae2004c011004215a42b3800102060dcc07b8951110e0de4203806d02f600cc400816d06120c1c08b4003802200840008851005a00040088851005e00440008003104600842b48035000200440018823004215a44ff89690fb2214400480430fda212c418880101a205bc1d580ad0ce211dc02d4035850a1d6400c402f86ea00fa00dc2df01e5002627c808e800700040088851004200141948009102616342c8859311d221644218003107a00d4418801b09f20adc425401b8002004441e8035106200842c988430b22216423585690ace27bc49389e700aa1f64067837506da23ec02d8979038620040568895049e09bc3f6817b006e041404c812b015e053c18c40038652004401085690ace2a6c338826d012a000c02c818305a20acc26388a9059e10041b6830700da) (q (ReplayFast.packedGroup 3 0x111c0418459010a1fb41598025075600244094005800200440028007107a0084005858b1086162442c8013001e20c4078884b001a1fb4001858d0a8200542e980310e75005642c8843107a08f413580af0aad003e0008011001a1fb4005845b004216242c6858b0026001c0018541080610141b2836f00da00a43b1841b02ee29ec39d823c801b002c006800300020044010800b0b16210c2c48859000e20f4009826b07720edc2c688130fb21d4c00281fb01bd003600880210b12000c2a085d300361cea005c00100221f64003883d0006150442b80151062003c409801907da210c00585d3133a16642cd85e5002e) (ReplayFast.packedGroup 0 0x2200842b485670002000c2a080050f6a279c05581ad10ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1543332 : (runProg 6 (evenMask 217) (s1543332,get4 s1543332 0) p1543332).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h53 h54 h55 h58 h90 h105 h106 h108 h112 h114 h123 h181
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := negOk (f:=f) (i:=181) (fun eq => h181 ((endpointIff z 52 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u42 := (R u106 Z2117 106)
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u117 := (R u53 Z2700 53)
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
  have u37 := (R (R (R (R (R u53 (R Z2721 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u21 := (R (R (R (R (R u53 (R Z2722 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u85 := (R u21 Z1004 21)
  have u101 := (R u37 Z1852 37)
  have good : Claims4 f s1543332 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4074,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1156 71),(R u106 Z2161 106),Z3303⟩,⟨(R u7 (R u6 Z319 6) 7),Z1394,(R u112 Z2415 112),Z3522⟩,⟨(R Z602 u5 5),Z1550,Z2678,Z3861⟩,⟨(R u114 (R u90 Z886 90) 114),Z1754,(R (R (R Z3099 u108 108) u122 122) u123 123),Z3968⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4098,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1210,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3327⟩,⟨(R u106 Z451 106),(R u90 Z1417 90),(R u112 (R Z2486 u108 108) 112),Z3615⟩,⟨(R u70 Z673 70),Z1581,(R u114 Z2792 114),Z3886⟩,⟨Z931,Z1821,Z3192,Z3988⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4136,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u90 Z1306 90),(R (R Z2324 u101 101) u105 105),Z3388⟩,⟨Z504,(R Z1480 u85 85),(R (R u114 Z2588 114) u122 122),Z3690⟩,⟨(R u71 Z723 71),Z1625,Z2859,Z3915⟩,⟨Z977,(R u37 (R u6 Z1912 6) 37),Z3247,Z4012⟩⟩,⟨⟨(R u7 Z287 7),(R (R Z1348 u25 25) u59 59),(R u112 Z2371 112),Z3443⟩,⟨Z551,Z1522,(R Z2646 u123 123),Z3789⟩,⟨Z786,Z1693,Z2909,Z3943⟩,⟨(R u70 Z1095 70),(R u71 Z1993 71),Z3275,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4078,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1172,(R (R u106 (R Z2168 u105 105) 106) u122 122),(R u112 Z3307 112)⟩,⟨(R u71 (R u70 Z345 70) 71),(R u90 Z1404 90),Z2421,Z3575⟩,⟨Z625,Z1565,(R u114 Z2684 114),Z3866⟩,⟨Z902,Z1775,(R u121 Z3132 121),Z3974⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4103,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u121 (R u90 Z1249 90) 121),(R (R Z2222 u105 105) u123 123),Z3335⟩,⟨(R u106 Z460 106),Z1421,(R u121 (R u114 Z2523 114) 121),Z3619⟩,⟨(R u70 Z679 70),Z1587,(R u114 Z2797 114),Z3900⟩,⟨Z939,Z1826,Z3200,Z3992⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4154,(R u6 Z259 6),(R u6 Z259 6)⟩,(R (R u90 Z1317 90) u122 122),Z2339,Z3405⟩,⟨Z513,Z1490,(R (R u114 Z2593 114) u122 122),Z3719⟩,⟨(R u71 Z730 71),Z1635,(R (R Z2882 u54 54) u55 55),Z3921⟩,⟨Z995,(R u70 Z1946 70),(R Z3258 u123 123),Z4017⟩⟩,⟨⟨(R u71 Z302 71),(R Z1372 u123 123),Z2393,Z3488⟩,⟨Z564,Z1531,Z2654,Z3826⟩,⟨(R u21 (R u1 Z804 1) 21),(R u106 Z1724 106),(R u121 Z2941 121),Z3949⟩,⟨(R u70 Z1102 70),(R u71 Z2004 71),Z3291,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4086,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1181,Z2177,Z3312⟩,⟨(R u65 Z399 65),Z1409,Z2434,Z3589⟩,⟨Z633,Z1570,(R u114 Z2688 114),Z3875⟩,⟨Z913,Z1784,(R u121 Z3144 121),Z3978⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4110,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 Z1257 121),Z2243,Z3372⟩,⟨Z477,(R (R Z1451 u25 25) u61 61),(R u114 Z2570 114),Z3652⟩,⟨(R u7 Z694 7),Z1607,Z2839,Z3905⟩,⟨Z949,(R Z1849 u108 108),(R Z3209 u122 122),Z3998⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4162,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R u90 Z1321 90) u122 122),(R u106 Z2361 106),Z3427⟩,⟨Z522,(R u90 Z1512 90),(R (R Z2618 u49 49) u59 59),Z3735⟩,⟨Z745,Z1639,Z2891,Z3932⟩,⟨Z1001,(R u70 Z1951 70),(R Z3263 u123 123),Z4022⟩⟩,⟨⟨(R u71 Z310 71),Z1380,Z2399,Z3500⟩,⟨(R Z577 u108 108),Z1537,Z2664,Z3830⟩,⟨(R (R Z870 u26 26) u50 50),(R u114 Z1731 114),(R u58 (R (R (R Z2972 u26 26) u42 42) u50 50) 58),Z3953⟩,⟨(R u21 (R u7 Z1113 7) 21),(R Z2033 u48 48),Z3295,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4090,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1200,(R (R Z2194 u41 41) u59 59),Z3320⟩,⟨(R Z417 u105 105),(R u90 Z1413 90),(R u112 (R Z2482 u108 108) 112),Z3595⟩,⟨(R u70 Z664 70),Z1575,Z2693,Z3882⟩,⟨Z924,Z1795,(R u58 Z3170 58),Z3982⟩⟩,⟨⟨⟨Z187,Z4126,Z187,Z187⟩,(R u90 Z1297 90),(R (R Z2299 u41 41) u61 61),Z3382⟩,⟨Z484,(R Z1476 u85 85),(R u114 Z2579 114),Z3660⟩,⟨(R u71 Z714 71),Z1613,Z2850,Z3911⟩,⟨Z972,(R u53 (R u37 Z1869 37) 53),(R (R (R Z3233 u55 55) u59 59) u61 61),Z4008⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4166,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1344 u25 25) u59 59),(R u112 (R u106 Z2366 106) 112),Z3436⟩,⟨Z533,Z1517,(R Z2641 u123 123),Z3763⟩,⟨Z771,(R u65 Z1670 65),Z2904,Z3936⟩,⟨(R u53 (R u21 Z1019 21) 53),(R u7 Z1965 7),Z3268,Z4029⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1384,(R u112 Z2411 112),Z3510⟩,⟨Z590,Z1545,(R u114 Z2674 114),Z3854⟩,⟨(R u114 Z878 114),Z1748,(R u58 Z3065 58),Z3959⟩,⟨(R u7 Z1127 7),(R u112 Z2048 112),Z3299,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4075,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1163,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),(R u112 Z3304 112)⟩,⟨(R u71 (R u70 Z342 70) 71),Z1395,(R u112 Z2416 112),Z3545⟩,⟨Z607,Z1553,Z2680,Z3862⟩,⟨(R u114 (R u90 Z889 90) 114),Z1763,(R (R Z3100 u122 122) u123 123),Z3971⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4099,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1212,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3328⟩,⟨(R u106 Z454 106),Z1418,(R u112 (R Z2487 u108 108) 112),Z3616⟩,⟨(R u70 Z674 70),Z1582,Z2793,Z3895⟩,⟨Z933,Z1823,Z3193,Z3989⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4137,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u90 Z1307 90),(R (R Z2327 u101 101) u105 105),Z3390⟩,⟨Z507,Z1481,(R (R u114 Z2589 114) u122 122),Z3696⟩,⟨(R u71 Z726 71),Z1627,Z2878,Z3916⟩,⟨Z978,(R u37 (R u6 Z1914 6) 37),Z3252,Z4013⟩⟩,⟨⟨(R u7 Z297 7),Z1356,(R u106 Z2372 106),Z3446⟩,⟨Z552,Z1523,Z2647,Z3791⟩,⟨Z792,(R (R Z1718 u42 42) u50 50),Z2910,Z3944⟩,⟨(R u70 Z1097 70),(R u71 Z1994 71),Z3277,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4080,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1174,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3308⟩,⟨Z368,(R u90 Z1405 90),Z2422,Z3577⟩,⟨(R Z627 u69 69),Z1566,(R u114 Z2685 114),Z3868⟩,⟨Z903,Z1777,(R u121 Z3137 121),Z3975⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4104,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u121 (R u90 Z1251 90) 121),Z2231,Z3337⟩,⟨(R u106 (R u90 Z463 90) 106),Z1426,(R u121 Z2528 121),Z3620⟩,⟨Z682,Z1595,(R Z2803 u117 117),Z3902⟩,⟨Z942,Z1828,(R Z3205 u122 122),Z3995⟩⟩,⟨⟨⟨(R u6 Z260 6),Z4155,(R u6 Z260 6),(R u6 Z260 6)⟩,(R (R u90 Z1318 90) u122 122),(R u112 (R u106 Z2356 106) 112),Z3422⟩,⟨Z516,Z1491,Z2594,Z3721⟩,⟨(R u71 Z732 71),Z1636,(R (R Z2883 u54 54) u55 55),Z3927⟩,⟨Z998,(R u70 Z1947 70),(R Z3259 u123 123),Z4018⟩⟩,⟨⟨(R u71 Z303 71),(R Z1373 u123 123),Z2394,Z3489⟩,⟨Z565,Z1534,Z2655,Z3827⟩,⟨(R u65 Z821 65),(R u114 Z1725 114),(R u121 Z2943 121),Z3950⟩,⟨(R u70 Z1103 70),Z2011,Z3292,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4087,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1187,Z2188,Z3317⟩,⟨(R u65 Z405 65),Z1410,(R u112 Z2464 112),Z3591⟩,⟨(R u6 Z635 6),Z1571,(R u114 Z2689 114),Z3876⟩,⟨Z916,Z1786,(R u121 Z3150 121),Z3979⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4111,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 Z1258 121),Z2276,Z3373⟩,⟨Z478,Z1466,(R u114 Z2571 114),Z3654⟩,⟨(R u7 Z697 7),Z1609,Z2840,Z3906⟩,⟨Z950,(R Z1851 u108 108),(R Z3210 u122 122),Z4003⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4163,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1322,(R u106 Z2362 106),Z3432⟩,⟨Z526,(R u90 Z1513 90),(R (R Z2619 u55 55) u59 59),Z3737⟩,⟨Z751,Z1640,Z2896,Z3933⟩,⟨Z1002,(R Z1952 u101 101),Z3264,Z4023⟩⟩,⟨⟨(R u71 Z311 71),Z1381,Z2401,Z3501⟩,⟨(R Z578 u108 108),Z1538,Z2665,Z3831⟩,⟨(R u90 Z873 90),(R u114 (R u106 Z1733 106) 114),Z3052,Z3954⟩,⟨(R u7 Z1116 7),(R Z2035 u48 48),(R u112 Z3296 112),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4092,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1202,(R Z2195 u59 59),Z3321⟩,⟨Z421,(R u90 Z1414 90),(R u112 (R Z2483 u108 108) 112),Z3611⟩,⟨(R u70 Z667 70),Z1576,Z2698,Z3883⟩,⟨Z926,Z1799,(R u58 Z3171 58),Z3985⟩⟩,⟨⟨⟨Z188,Z4128,Z188,Z188⟩,(R u90 Z1298 90),Z2306,Z3384⟩,⟨Z490,Z1477,(R u114 Z2580 114),Z3663⟩,⟨(R u71 Z717 71),Z1619,(R Z2855 u117 117),Z3912⟩,⟨Z974,(R u37 (R Z1874 u5 5) 37),(R (R Z3234 u59 59) u61 61),Z4009⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4167,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1345 u25 25) u59 59),(R u112 (R u106 Z2367 106) 112),Z3437⟩,⟨Z534,(R u90 Z1518 90),(R Z2642 u123 123),Z3784⟩,⟨(R u112 Z775 112),(R u65 Z1676 65),Z2906,Z3937⟩,⟨(R u53 (R u21 Z1022 21) 53),(R u7 Z1967 7),Z3269,Z4030⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1385,(R u112 Z2412 112),Z3512⟩,⟨Z596,Z1546,(R u114 Z2675 114),Z3858⟩,⟨(R u114 (R u90 Z880 90) 114),Z1749,(R u58 Z3068 58),Z3960⟩,⟨(R u71 Z1142 71),(R u112 Z2051 112),(R u112 Z3300 112),Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4076,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1168,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3305⟩,⟨(R u71 (R u70 Z343 70) 71),(R u90 Z1402 90),(R u112 Z2418 112),Z3572⟩,⟨Z612,Z1559,Z2681,Z3863⟩,⟨Z898,Z1772,(R (R (R Z3101 u108 108) u122 122) u123 123),Z3972⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4100,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1213,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3331⟩,⟨(R u106 (R u90 Z457 90) 106),Z1419,(R u121 (R u114 Z2516 114) 121),Z3617⟩,⟨(R u70 Z676 70),Z1584,Z2794,Z3896⟩,⟨Z935,Z1824,Z3194,Z3990⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4138,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u90 Z1309 90),(R (R Z2328 u101 101) u105 105),Z3401⟩,⟨Z510,Z1484,(R (R u114 Z2591 114) u122 122),Z3716⟩,⟨(R u71 Z727 71),Z1628,(R (R Z2880 u54 54) u55 55),Z3919⟩,⟨Z981,(R u6 Z1918 6),Z3253,Z4014⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1370 u123 123),(R u106 Z2374 106),Z3469⟩,⟨Z553,(R u90 Z1525 90),Z2652,Z3792⟩,⟨(R u1 Z795 1),(R u106 Z1721 106),Z2911,Z3945⟩,⟨(R u70 Z1099 70),(R u71 Z2002 71),Z3279,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4081,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1176,Z2170,(R u112 Z3309 112)⟩,⟨(R (R Z391 u25 25) u41 41),Z1406,Z2424,Z3578⟩,⟨(R Z628 u69 69),Z1567,(R u114 Z2686 114),Z3873⟩,⟨Z905,Z1780,(R u121 Z3138 121),Z3976⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4107,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u121 (R u90 Z1252 90) 121),Z2232,Z3339⟩,⟨(R u106 (R u90 Z466 90) 106),Z1428,(R u121 Z2529 121),Z3633⟩,⟨Z686,Z1597,Z2837,Z3903⟩,⟨Z945,Z1837,(R Z3206 u122 122),Z3996⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4156,(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R u90 Z1319 90) u122 122),(R u112 Z2358 112),Z3424⟩,⟨Z519,Z1496,(R (R (R Z2615 u49 49) u55 55) u59 59),Z3722⟩,⟨Z735,Z1637,(R Z2884 u55 55),Z3928⟩,⟨Z999,(R u70 Z1949 70),(R Z3260 u123 123),Z4019⟩⟩,⟨⟨(R u71 Z308 71),(R Z1374 u123 123),Z2395,Z3491⟩,⟨(R Z575 u108 108),Z1535,Z2656,Z3828⟩,⟨(R Z840 u85 85),(R u114 (R u106 Z1727 106) 114),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123),Z3951⟩,⟨(R Z1105 u85 85),Z2017,(R u112 Z3293 112),Z4045⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4088,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1193,(R (R Z2191 u41 41) u59 59),Z3318⟩,⟨(R u65 Z408 65),Z1411,(R u112 Z2475 112),Z3593⟩,⟨(R u6 Z644 6),Z1572,Z2690,Z3880⟩,⟨Z919,Z1789,(R Z3155 u117 117),Z3980⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4112,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 Z1260 121),(R u37 Z2278 37),Z3375⟩,⟨Z480,Z1470,(R u114 Z2573 114),Z3656⟩,⟨(R u7 Z703 7),Z1610,Z2841,Z3909⟩,⟨Z951,(R u53 (R u37 Z1860 37) 53),Z3211,Z4004⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4164,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1330,Z2363,Z3433⟩,⟨Z527,(R u90 Z1514 90),(R (R (R Z2620 u49 49) u55 55) u59 59),Z3739⟩,⟨(R Z761 u48 48),(R u37 (R u1 Z1647 1) 37),Z2902,Z3934⟩,⟨Z1003,Z1958,Z3265,Z4026⟩⟩,⟨⟨(R u71 Z312 71),Z1382,(R u112 Z2409 112),Z3503⟩,⟨(R Z579 u108 108),Z1541,Z2666,Z3832⟩,⟨(R u114 Z875 114),(R u114 (R u106 Z1736 106) 114),(R u58 Z3063 58),Z3955⟩,⟨(R u21 (R u7 Z1122 7) 21),(R u112 Z2039 112),Z3297,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4093,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1204,(R (R Z2196 u41 41) u59 59),Z3322⟩,⟨Z422,(R u90 Z1415 90),(R u112 (R Z2484 u108 108) 112),Z3613⟩,⟨(R u70 Z668 70),Z1578,(R u114 Z2790 114),Z3884⟩,⟨Z928,Z1804,(R u58 Z3177 58),Z3986⟩⟩,⟨⟨⟨Z189,Z4129,Z189,Z189⟩,(R u90 Z1301 90),Z2312,Z3385⟩,⟨Z493,(R Z1478 u85 85),(R u114 Z2583 114),Z3670⟩,⟨(R u71 Z720 71),Z1620,(R Z2856 u117 117),Z3913⟩,⟨Z975,Z1905,(R (R Z3236 u55 55) u59 59),Z4010⟩⟩,⟨⟨(R u7 Z285 7),(R (R Z1346 u25 25) u59 59),(R u112 (R u106 Z2368 106) 112),Z3439⟩,⟨Z537,(R u90 Z1519 90),(R Z2644 u123 123),Z3786⟩,⟨(R u112 Z781 112),(R u65 Z1682 65),Z2907,Z3938⟩,⟨(R u21 (R Z1025 u5 5) 21),(R u37 (R u7 Z1971 7) 37),Z3271,Z4031⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1392,(R u112 Z2413 112),Z3514⟩,⟨Z599,Z1547,(R u114 Z2676 114),Z3859⟩,⟨(R u90 Z882 90),Z1751,(R Z3077 u59 59),Z3961⟩,⟨(R u71 Z1153 71),(R u112 Z2054 112),Z3301,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4077,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1170,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),(R u112 Z3306 112)⟩,⟨(R u71 (R u70 Z344 70) 71),(R u90 Z1403 90),Z2419,Z3574⟩,⟨Z619,Z1561,Z2682,Z3864⟩,⟨Z900,Z1774,(R (R (R Z3102 u108 108) u122 122) u123 123),Z3973⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4101,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u121 (R u90 Z1246 90) 121),(R (R Z2221 u108 108) u123 123),Z3333⟩,⟨(R u90 Z459 90),Z1420,(R u121 (R u114 Z2522 114) 121),Z3618⟩,⟨(R u70 Z677 70),Z1586,(R u114 Z2796 114),Z3899⟩,⟨Z937,Z1825,Z3199,Z3991⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4139,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u90 Z1312 90),Z2329,Z3403⟩,⟨Z512,Z1485,(R (R u114 Z2592 114) u122 122),Z3718⟩,⟨(R u71 Z729 71),Z1634,(R (R Z2881 u54 54) u55 55),Z3920⟩,⟨Z986,(R u70 Z1944 70),Z3257,Z4015⟩⟩,⟨⟨(R u71 Z301 71),(R Z1371 u123 123),Z2382,Z3472⟩,⟨Z554,(R u90 Z1526 90),Z2653,Z3823⟩,⟨(R u21 (R u1 Z798 1) 21),(R u114 Z1722 114),(R u121 Z2939 121),Z3946⟩,⟨(R u70 Z1100 70),(R u71 Z2003 71),Z3282,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4084,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1178,Z2175,(R u112 Z3310 112)⟩,⟨(R u65 Z396 65),Z1408,Z2425,Z3579⟩,⟨(R Z630 u69 69),Z1569,(R u114 Z2687 114),Z3874⟩,⟨Z907,Z1783,(R u121 Z3143 121),Z3977⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4109,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u121 Z1255 121),Z2233,Z3341⟩,⟨Z474,(R u21 Z1442 21),(R u114 Z2568 114),Z3645⟩,⟨(R u7 Z688 7),Z1601,Z2838,Z3904⟩,⟨Z947,(R Z1847 u108 108),(R Z3207 u122 122),Z3997⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4157,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R u90 Z1320 90) u122 122),(R u106 Z2360 106),Z3425⟩,⟨Z521,(R u90 Z1508 90),(R (R (R Z2616 u49 49) u55 55) u59 59),Z3724⟩,⟨Z739,Z1638,(R Z2885 u54 54),Z3931⟩,⟨Z1000,(R u70 Z1950 70),(R Z3262 u123 123),Z4020⟩⟩,⟨⟨(R u71 Z309 71),Z1375,Z2396,Z3498⟩,⟨(R Z576 u108 108),Z1536,Z2657,Z3829⟩,⟨Z845,(R u106 Z1730 106),(R u58 (R u57 Z2947 57) 58),Z3952⟩,⟨Z1110,Z2023,Z3294,Z4046⟩⟩⟩,⟨⟨⟨⟨Z35,Z4089,Z35,Z35⟩,Z1196,(R (R Z2193 u41 41) u59 59),Z3319⟩,⟨(R u65 Z411 65),(R u90 Z1412 90),(R u112 Z2477 112),Z3594⟩,⟨(R u70 Z661 70),Z1573,Z2691,Z3881⟩,⟨Z921,Z1794,Z3158,Z3981⟩⟩,⟨⟨⟨Z161,Z4123,Z161,Z161⟩,(R u121 Z1261 121),(R u37 Z2291 37),Z3376⟩,⟨Z481,(R Z1475 u85 85),(R u114 Z2577 114),Z3658⟩,⟨(R u7 Z706 7),Z1612,Z2849,Z3910⟩,⟨Z958,(R u53 (R u37 Z1866 37) 53),(R (R (R Z3232 u55 55) u59 59) u61 61),Z4007⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4165,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1339,Z2365,Z3434⟩,⟨Z532,Z1516,Z2630,Z3756⟩,⟨(R Z763 u48 48),(R u37 (R u1 Z1653 1) 37),Z2903,Z3935⟩,⟨(R u53 (R u21 Z1013 21) 53),(R u37 (R u7 Z1962 7) 37),Z3266,Z4028⟩⟩,⟨⟨(R u71 Z313 71),Z1383,(R u112 Z2410 112),Z3508⟩,⟨Z580,Z1544,Z2667,Z3847⟩,⟨(R u90 Z876 90),Z1746,(R u58 Z3064 58),Z3956⟩,⟨(R u21 (R u7 Z1124 7) 21),(R u112 Z2045 112),(R u112 Z3298 112),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4096,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1207,Z2214,Z3324⟩,⟨(R u90 Z450 90),(R u90 Z1416 90),(R u112 Z2485 112),Z3614⟩,⟨(R u70 Z670 70),Z1579,(R u114 Z2791 114),Z3885⟩,⟨Z929,Z1820,(R (R Z3182 u54 54) u61 61),Z3987⟩⟩,⟨⟨⟨Z190,Z4130,Z190,Z190⟩,(R u90 Z1303 90),(R (R Z2323 u101 101) u105 105),Z3386⟩,⟨Z500,(R Z1479 u85 85),(R u114 Z2586 114),Z3689⟩,⟨(R u71 Z721 71),Z1624,(R Z2858 u117 117),Z3914⟩,⟨Z976,(R u37 (R u6 Z1909 6) 37),(R (R (R Z3237 u55 55) u59 59) u61 61),Z4011⟩⟩,⟨⟨(R u7 Z286 7),(R Z1347 u59 59),(R u112 Z2369 112),Z3441⟩,⟨Z548,(R u90 Z1520 90),(R Z2645 u123 123),Z3787⟩,⟨(R u112 Z784 112),(R (R Z1687 u101 101) u105 105),Z2908,Z3942⟩,⟨Z1057,(R u71 Z1991 71),Z3273,Z4033⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1393,(R u112 Z2414 112),Z3515⟩,⟨(R Z601 u5 5),Z1549,(R u114 Z2677 114),Z3860⟩,⟨(R u114 Z884 114),Z1752,Z3096,Z3967⟩,⟨(R u71 Z1155 71),Z2060,(R u112 Z3302 112),Z4073⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1543332 ok1543332)
