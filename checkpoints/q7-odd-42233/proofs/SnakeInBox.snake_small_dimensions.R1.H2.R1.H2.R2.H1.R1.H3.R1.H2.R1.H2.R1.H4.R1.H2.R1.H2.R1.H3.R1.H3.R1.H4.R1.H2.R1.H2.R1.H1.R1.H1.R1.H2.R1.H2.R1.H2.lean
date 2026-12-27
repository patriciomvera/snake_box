import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1834135 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 116561924366530) (lf 3441009) (lf 141841429446674)) (node (lf 12684861589) (lf 122060287819926) (lf 12684861589) (lf 12684861589)) (node (lf 12685025453) (lf 15101321437) (lf 12685025453) (lf 12685025453)) (node (lf 12953526441) (lf 13577312605488242360368) (lf 12953526441) (lf 12953526441))) (node (node (lf 1433759) (lf 8560262142083443753096) (lf 92369177608216) (lf 1433759)) (node (lf 2885984291) (lf 14564368537) (lf 2885984291) (lf 2885984291)) (node (lf 62126769446953) (lf 127558517047462) (lf 62126769446953) (lf 62126769446953)) (node (lf 33539064504349) (lf 2072817) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 46732801155093) (lf 14832771277) (lf 1474612) (lf 46732801155093)) (node (lf 11745435815) (lf 68725987057755) (lf 11745435815) (lf 11745435815)) (node (lf 846777897163571364) (lf 130307900137643) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 9298023808194401632412) (lf 3293453) (lf 9298023808194401632412) (lf 9298023808194401632412))) (node (node (lf 7969822190145161576584) (lf 1080987069898653896) (lf 2064508) (lf 7969822190145161576584)) (node (lf 102815948431523) (lf 139103053717709) (lf 102815948431523) (lf 102815948431523)) (node (lf 104465551376534) (lf 1080994218401956012) (lf 104465551376534) (lf 104465551376534)) (node (lf 11806208975238779502624) (lf 3522881) (lf 11806208975238779502624) (lf 11806208975238779502624)))) (node (node (node (lf 13020446866) (lf 1646791) (lf 3449251) (lf 13020446866)) (node (lf 12819112095) (lf 53332287332377) (lf 12819112095) (lf 12819112095)) (node (lf 1433647) (lf 8302034753247350751392) (lf 1433647) (lf 1433647)) (node (lf 1414164371881811994) (lf 1859763) (lf 1414164371881811994) (lf 1414164371881811994))) (node (node (lf 1204243) (lf 120410282221763) (lf 116558433779736) (lf 1204243)) (node (lf 8338730055520019054755) (lf 52233044189211) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12550840499) (lf 62129453998121) (lf 12550840499) (lf 12550840499)) (node (lf 68723839311901) (lf 1974465) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 117110136348821) (lf 14027448519) (lf 116561118134336) (lf 117110136348821)) (node (lf 1433767) (lf 68725718556701) (lf 1433767) (lf 1433767)) (node (lf 846777897163456660) (lf 1071986469458493610) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 4362592303) (lf 3227941) (lf 4362592303) (lf 4362592303))) (node (node (lf 102815008776339) (lf 121510599237829) (lf 102815008776339) (lf 102815008776339)) (node (lf 129205167055019) (lf 9298167940976408625308) (lf 129205167055019) (lf 129205167055019)) (node (lf 31339638497305) (lf 7584211023) (lf 31339638497305) (lf 31339638497305)) (node (lf 13356277955) (lf 3424597) (lf 13356277955) (lf 13356277955)))) (node (node (node (lf 13423149193) (lf 1646665) (lf 3416479) (lf 13423149193)) (node (lf 12819095703) (lf 14564368585) (lf 12819095703) (lf 12819095703)) (node (lf 11745452199) (lf 15772442819) (lf 11745452199) (lf 11745452199)) (node (lf 855787295844221098) (lf 1777849) (lf 855787295844221098) (lf 855787295844221098))) (node (node (lf 12013707411) (lf 129207314768067) (lf 105564391079976) (lf 12013707411)) (node (lf 99517413531813) (lf 122610245001371) (lf 99517413531813) (lf 99517413531813)) (node (lf 1466531) (lf 1908905) (lf 1466531) (lf 1466531)) (node (lf 139100906021045) (lf 3195139) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 954862087519273109) (lf 16040714443) (lf 1638472) (lf 954862087519273109)) (node (lf 128104447385737) (lf 123709890977949) (lf 128104447385737) (lf 128104447385737)) (node (lf 12416508055) (lf 68727060930667) (lf 12416508055) (lf 12416508055)) (node (lf 106115691405471) (lf 3309867) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 837756402579759250) (lf 118761551593620) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3020251173) (lf 15101321423) (lf 3020251173) (lf 3020251173)) (node (lf 12416622745) (lf 16175194319) (lf 12416622745) (lf 12416622745)) (node (lf 1017924579749298371) (lf 3318163) (lf 1017924579749298371) (lf 1017924579749298371)))) (node (node (node (lf 1679533) (lf 128106595147913) (lf 3539325) (lf 1679533)) (node (lf 53330676293657) (lf 1777865) (lf 53330676293657) (lf 53330676293657)) (node (lf 16040452263) (lf 15235342503) (lf 16040452263) (lf 16040452263)) (node (lf 855786745484361882) (lf 208915598770236) (lf 855786745484361882) (lf 855786745484361882))) (node (node (lf 1220629) (lf 13758980293) (lf 1376296) (lf 1220629)) (node (lf 1368103) (lf 120960977551514) (lf 1368103) (lf 1368103)) (node (lf 1482805) (lf 15638012073) (lf 1482805) (lf 1482805)) (node (lf 106115557138589) (lf 3547567) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 1237139) (lf 8781650092566125297862) (lf 1835104) (lf 1237139)) (node (lf 8560118009301034123400) (lf 139103053766861) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 104465954128038) (lf 132507057873101) (lf 104465954128038) (lf 104465954128038)) (node (lf 864796144299262110) (lf 3391803) (lf 864796144299262110) (lf 864796144299262110))) (node (node (lf 12684861595) (lf 14966907031) (lf 12684861595) (lf 12684861595)) (node (lf 11611234469) (lf 1008928926708908190) (lf 11611234469) (lf 11611234469)) (node (lf 1515689) (lf 1080995317913600174) (lf 1515689) (lf 1515689)) (node (lf 117111478853827) (lf 3514795) (lf 117111478853827) (lf 117111478853827))))) (node (node (node (node (lf 1335443) (lf 116561924391109) (lf 3457393) (lf 1335443)) (node (lf 14832345237) (lf 14899789974) (lf 14832345237) (lf 14832345237)) (node (lf 12684992677) (lf 15101321433) (lf 12684992677) (lf 12684992677)) (node (lf 12953526425) (lf 13577312604388730732592) (lf 12953526425) (lf 12953526425))) (node (node (lf 1695903) (lf 1663051) (lf 98966247473176) (lf 1695903)) (node (lf 11476967587) (lf 15101272265) (lf 11476967587) (lf 11476967587)) (node (lf 106114751783081) (lf 130857454583974) (lf 106114751783081) (lf 106114751783081)) (node (lf 68723570860085) (lf 2072801) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 10182981046451145187346) (lf 14832738501) (lf 105565599039546) (lf 10182981046451145187346)) (node (lf 1384615) (lf 68725718605909) (lf 1384615) (lf 1384615)) (node (lf 846777897163571348) (lf 129207851638955) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 9298023808193998979228) (lf 3211535) (lf 9298023808193998979228) (lf 9298023808193998979228))) (node (node (lf 10404368998033204142098) (lf 1744981) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 129205167038635) (lf 139103053717661) (lf 129205167038635) (lf 129205167038635)) (node (lf 1515577) (lf 1135039063399170220) (lf 1515577) (lf 1515577)) (node (lf 11806208974138999439392) (lf 3408201) (lf 11806208974138999439392) (lf 11806208974138999439392)))) (node (node (node (lf 40134926082057) (lf 13893165251) (lf 3187075) (lf 40134926082057)) (node (lf 10671579287) (lf 48933972287513) (lf 10671579287) (lf 10671579287)) (node (lf 11879702699) (lf 1925347) (lf 11879702699) (lf 11879702699)) (node (lf 103916399648923) (lf 1851570) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 1812111379) (lf 129207314784459) (lf 1245208) (lf 1812111379)) (node (lf 29140078370853) (lf 1558297154291458122) (lf 29140078370853) (lf 29140078370853)) (node (lf 12148170915) (lf 1974505) (lf 12148170915) (lf 12148170915)) (node (lf 106115557187765) (lf 1843393) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 810733705035423890) (lf 14966989007) (lf 1572928) (lf 810733705035423890)) (node (lf 89464347826477860678582280) (lf 123709890978005) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12416606359) (lf 1062978719843958954) (lf 12416606359) (lf 12416606359)) (node (lf 4362592287) (lf 3309861) (lf 4362592287) (lf 4362592287))) (node (node (lf 120407194820755) (lf 121510330671253) (lf 120407194820755) (lf 120407194820755)) (node (lf 129205167022243) (lf 1826911) (lf 129205167022243) (lf 129205167022243)) (node (lf 35737953443865) (lf 7584210991) (lf 35737953443865) (lf 35737953443865)) (node (lf 13624713411) (lf 3490133) (lf 13624713411) (lf 13624713411)))) (node (node (node (lf 147339658756124) (lf 99135754527527676485877768) (lf 3441021) (lf 147339658756124)) (node (lf 14966579351) (lf 1777877) (lf 14966579351) (lf 14966579351)) (node (lf 12819226795) (lf 15772442787) (lf 12819226795) (lf 12819226795)) (node (lf 855787295844221082) (lf 15571026104) (lf 855787295844221082) (lf 855787295844221082))) (node (node (lf 10403111059) (lf 1053955576194228418) (lf 116559507521576) (lf 10403111059)) (node (lf 94569275629730) (lf 122060556427466) (lf 94569275629730) (lf 94569275629730)) (node (lf 1466515) (lf 15638012073) (lf 1466515) (lf 1466515)) (node (lf 139100906021037) (lf 3219847) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 10671562903) (lf 14966972615) (lf 123159530176596) (lf 10671562903)) (node (lf 6789194545579406164104) (lf 121510733455565) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12819259543) (lf 68727060930637) (lf 12819259543) (lf 12819259543)) (node (lf 12953575599) (lf 3391797) (lf 12953575599) (lf 12953575599))) (node (node (lf 981871590655615122) (lf 120960574849172) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 7315234859) (lf 15101321375) (lf 7315234859) (lf 7315234859)) (node (lf 1515701) (lf 16175194287) (lf 1515701) (lf 1515701)) (node (lf 1613893) (lf 3408225) (lf 1613893) (lf 1613893)))) (node (node (node (lf 13691617436) (lf 128107668906181) (lf 3359103) (lf 13691617436)) (node (lf 864779649745649816) (lf 1777817) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 16040583343) (lf 16040648871) (lf 16040583343) (lf 16040583343)) (node (lf 1548349) (lf 208915598639164) (lf 1548349) (lf 1548349))) (node (node (lf 46730922074131) (lf 14832738507) (lf 102266661453876) (lf 46730922074131)) (node (lf 161631296610338) (lf 122060489179290) (lf 161631296610338) (lf 161631296610338)) (node (lf 1387141674337476644) (lf 1925227) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 139100905971885) (lf 3178765) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 1302679) (lf 62127843418185) (lf 128657893703776) (lf 1302679)) (node (lf 8560118009301034107016) (lf 139103053766813) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 104465954128022) (lf 132507057873069) (lf 104465954128022) (lf 104465954128022)) (node (lf 1581121) (lf 3375425) (lf 1581121) (lf 1581121))) (node (node (lf 14832345243) (lf 14899937478) (lf 14832345243) (lf 14832345243)) (node (lf 12684992683) (lf 1843297) (lf 12684992683) (lf 12684992683)) (node (lf 1515673) (lf 1974385) (lf 1515673) (lf 1515673)) (node (lf 117111747322053) (lf 3309933) (lf 117111747322053) (lf 117111747322053))))) (node (node (node (node (lf 1597587) (lf 1630279) (lf 3482023) (lf 1597587)) (node (lf 14832607389) (lf 1777753) (lf 14832607389) (lf 14832607389)) (node (lf 15906218149) (lf 15101321425) (lf 15906218149) (lf 15906218149)) (node (lf 12416524441) (lf 16175194321) (lf 12416524441) (lf 12416524441))) (node (node (lf 1695919) (lf 58829979639883) (lf 105563317338136) (lf 1695919)) (node (lf 15235063971) (lf 15101272217) (lf 15235063971) (lf 15235063971)) (node (lf 1080969475564880044) (lf 130857051930790) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 68723570860077) (lf 2072769) (lf 68723570860077) (lf 68723570860077))) (node (node (lf 99516339626131) (lf 15906480325) (lf 1523770) (lf 99516339626131)) (node (lf 11745419427) (lf 68725987057749) (lf 11745419427) (lf 11745419427)) (node (lf 828761849185206420) (lf 1071986469458690250) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1564735) (lf 3227925) (lf 1564735) (lf 1564735))) (node (node (lf 120407194837147) (lf 1531274456747122756) (lf 120407194837147) (lf 120407194837147)) (node (lf 102816082649251) (lf 8265136760400524181660) (lf 102816082649251) (lf 102816082649251)) (node (lf 35737953542185) (lf 1957999) (lf 35737953542185) (lf 35737953542185)) (node (lf 12953575613) (lf 3375445) (lf 12953575613) (lf 12953575613)))) (node (node (node (lf 11275534473) (lf 1630403) (lf 3219847) (lf 11275534473)) (node (lf 12819095707) (lf 53332287234073) (lf 12819095707) (lf 12819095707)) (node (lf 11879702695) (lf 1859779) (lf 11879702695) (lf 11879702695)) (node (lf 105015911276699) (lf 1908953) (lf 105015911276699) (lf 105015911276699))) (node (node (lf 10134659219) (lf 120410416439491) (lf 128653061865496) (lf 10134659219)) (node (lf 1315075283132653602) (lf 122610379350219) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 12148170899) (lf 16175145129) (lf 12148170899) (lf 12148170899)) (node (lf 103916399665325) (lf 138554573062336) (lf 103916399665325) (lf 103916399665325))) (node (node (lf 954848893111279762) (lf 13893198023) (lf 128655746220096) (lf 954848893111279762)) (node (lf 89464347826477860678565896) (lf 123709890977997) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12819308711) (lf 1071985919098699946) (lf 12819308711) (lf 12819308711)) (node (lf 12953575611) (lf 3211559) (lf 12953575611) (lf 12953575611))) (node (node (lf 120409073901723) (lf 120960776315076) (lf 120409073901723) (lf 120409073901723)) (node (lf 837765199746654370) (lf 6510338139) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 12953526453) (lf 16175194347) (lf 12953526453) (lf 12953526453)) (node (lf 15235326147) (lf 3359067) (lf 15235326147) (lf 15235326147)))) (node (node (node (lf 1417373) (lf 99135754527527676485861384) (lf 3473789) (lf 1417373)) (node (lf 14966841503) (lf 1843417) (lf 14966841503) (lf 14966841503)) (node (lf 16040452267) (lf 15638225095) (lf 16040452267) (lf 16040452267)) (node (lf 855787295844155546) (lf 2072701) (lf 855787295844155546) (lf 855787295844155546))) (node (node (lf 12013756563) (lf 7315529805) (lf 119858042454056) (lf 12013756563)) (node (lf 98967590576290) (lf 122060556427418) (lf 98967590576290) (lf 98967590576290)) (node (lf 12550824099) (lf 16175145161) (lf 12550824099) (lf 12550824099)) (node (lf 139100906021021) (lf 3416479) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 1253527) (lf 16040714439) (lf 1736788) (lf 1253527)) (node (lf 8560118009301034123428) (lf 139103053766869) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12013854871) (lf 68727060930605) (lf 12013854871) (lf 12013854871)) (node (lf 12819325103) (lf 3424565) (lf 12819325103) (lf 12819325103))) (node (node (lf 6241361947) (lf 14967054535) (lf 6241361947) (lf 6241361947)) (node (lf 7315365933) (lf 14967070927) (lf 7315365933) (lf 7315365933)) (node (lf 12953526441) (lf 16040943823) (lf 12953526441) (lf 12953526441)) (node (lf 46734143692867) (lf 3440993) (lf 46734143692867) (lf 46734143692867)))) (node (node (node (lf 385055) (lf 8560262138234951729288) (lf 3383707) (lf 385055)) (node (lf 1008911880453079196) (lf 15101272277) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1450033) (lf 130857454813382) (lf 1450033) (lf 1450033)) (node (lf 35738222026805) (lf 139104060407996) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 29139004497941) (lf 15906480331) (lf 105565196386356) (lf 29139004497941)) (node (lf 11342766243) (lf 1810525) (lf 11342766243) (lf 11342766243)) (node (lf 1387141674337476628) (lf 61030211084363) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 139100905971869) (lf 3195149) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 101715094462601) (lf 62128917192777) (lf 1917034) (lf 101715094462601)) (node (lf 10994736874783114616866) (lf 123709890928845) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 101167016493206) (lf 139104127639757) (lf 101167016493206) (lf 101167016493206)) (node (lf 11806208975238779568176) (lf 3408193) (lf 11806208975238779568176) (lf 11806208975238779568176))) (node (node (lf 10805813397) (lf 14899937430) (lf 10805813397) (lf 10805813397)) (node (lf 15906218155) (lf 12986944728738600517712) (lf 15906218155) (lf 15906218155)) (node (lf 12416622761) (lf 13577312605488510992464) (lf 12416622761) (lf 12416622761)) (node (lf 112163609419970) (lf 3375473) (lf 112163609419970) (lf 112163609419970))))) (node (node (node (node (lf 1597603) (lf 13490512067) (lf 3252619) (lf 1597603)) (node (lf 10805829783) (lf 53332287332425) (lf 10805829783) (lf 10805829783)) (node (lf 15906349229) (lf 15101305049) (lf 15906349229) (lf 15906349229)) (node (lf 1414164371881812010) (lf 8892402629997261095088) (lf 1414164371881812010) (lf 1414164371881812010))) (node (node (lf 13825851550) (lf 120410416455883) (lf 109961363914776) (lf 13825851550)) (node (lf 15235113123) (lf 14564270233) (lf 15235113123) (lf 15235113123)) (node (lf 1482931) (lf 1908841) (lf 1482931) (lf 1482931)) (node (lf 68723839311925) (lf 1974497) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 117110136283283) (lf 15906611405) (lf 109964048269376) (lf 117110136283283)) (node (lf 1368227) (lf 68725718556749) (lf 1368227) (lf 1368227)) (node (lf 846776247694688404) (lf 1071986469458690218) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 4362592315) (lf 3162395) (lf 4362592315) (lf 4362592315))) (node (node (lf 120409073885339) (lf 1531274456747122708) (lf 120409073885339) (lf 120409073885339)) (node (lf 129204361715875) (lf 9298167940976811278492) (lf 129204361715875) (lf 129204361715875)) (node (lf 35737953542169) (lf 7584211051) (lf 35737953542169) (lf 35737953542169)) (node (lf 12953575601) (lf 3391829) (lf 12953575601) (lf 12953575601)))) (node (node (node (lf 13423018121) (lf 1695943) (lf 3391869) (lf 13423018121)) (node (lf 14966579355) (lf 15101272277) (lf 14966579355) (lf 14966579355)) (node (lf 16040468655) (lf 1859747) (lf 16040468655) (lf 16040468655)) (node (lf 105015911211163) (lf 1908921) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 10403094675) (lf 129207314800843) (lf 98967321215016) (lf 10403094675)) (node (lf 99517145063587) (lf 122610379350171) (lf 99517145063587) (lf 99517145063587)) (node (lf 1532083) (lf 1908937) (lf 1532083) (lf 1532083)) (node (lf 103916399665309) (lf 3162371) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 954862087519248530) (lf 14966972619) (lf 116561655005256) (lf 954862087519248530)) (node (lf 128104447402121) (lf 139103322218715) (lf 128104447402121) (lf 128104447402121)) (node (lf 12819308695) (lf 1941613) (lf 12819308695) (lf 12819308695)) (node (lf 106115691405487) (lf 3424553) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 120409073868947) (lf 120960776315028) (lf 120409073868947) (lf 120409073868947)) (node (lf 1053937981860438178) (lf 15101321435) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 12416622761) (lf 132507192090831) (lf 12416622761) (lf 12416622761)) (node (lf 13624729795) (lf 3391835) (lf 13624729795) (lf 13624729795)))) (node (node (node (lf 1679517) (lf 128106595147973) (lf 3506557) (lf 1679517)) (node (lf 35736342732825) (lf 15101272217) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819226791) (lf 15637995687) (lf 12819226791) (lf 12819226791)) (node (lf 846779546229620890) (lf 208915598770268) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 801725406134829203) (lf 7315628109) (lf 123156577386536) (lf 801725406134829203)) (node (lf 98967590600869) (lf 999920078253801626) (lf 98967590600869) (lf 98967590600869)) (node (lf 12550824083) (lf 16175145129) (lf 12550824083) (lf 12550824083)) (node (lf 106115557138605) (lf 3449251) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 10671546515) (lf 16040845519) (lf 1785946) (lf 10671546515)) (node (lf 8560118005452542083208) (lf 121510733455517) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12819161239) (lf 13429734148749316948012) (lf 12819161239) (lf 12819161239)) (node (lf 12819325087) (lf 3506485) (lf 12819325087) (lf 12819325087))) (node (node (lf 10537361557) (lf 14967054487) (lf 10537361557) (lf 10537361557)) (node (lf 11879686315) (lf 14967070879) (lf 11879686315) (lf 11879686315)) (node (lf 1581241) (lf 16040943791) (lf 1581241) (lf 1581241)) (node (lf 46734412161093) (lf 3490145) (lf 46734412161093) (lf 46734412161093)))) (node (node (node (lf 148439304618014) (lf 8560262142083443769480) (lf 3408255) (lf 148439304618014)) (node (lf 2617548835) (lf 14564368585) (lf 2617548835) (lf 2617548835)) (node (lf 62126769446957) (lf 130857454813350) (lf 62126769446957) (lf 62126769446957)) (node (lf 68723839311931) (lf 210014103650366) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 46731190542357) (lf 14027432133) (lf 116560312827956) (lf 46731190542357)) (node (lf 11745435815) (lf 53332555817045) (lf 11745435815) (lf 11745435815)) (node (lf 1387141674136010772) (lf 130307900334251) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 7084401006900703232156) (lf 3244301) (lf 7084401006900703232156) (lf 7084401006900703232156))) (node (node (lf 7969822186296669536392) (lf 1080987069898670284) (lf 1966192) (lf 7969822186296669536392)) (node (lf 129204361732267) (lf 123709890928797) (lf 129204361732267) (lf 129204361732267)) (node (lf 104465954029718) (lf 139104127639725) (lf 104465954029718) (lf 104465954029718)) (node (lf 11806208975238779568160) (lf 3440961) (lf 11806208975238779568160) (lf 11806208975238779568160))) (node (node (lf 12684894365) (lf 14497136790) (lf 12684894365) (lf 12684894365)) (node (lf 11879686309) (lf 12986944728738600517664) (lf 11879686309) (lf 11879686309)) (node (lf 12416622745) (lf 13577312605488510992432) (lf 12416622745) (lf 12416622745)) (node (lf 116561655931074) (lf 3408241) (lf 116561655931074) (lf 116561655931074))))))
set_option maxRecDepth 524288 in
private def p1834135 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1ae05e80d680af015c03580368b2b0a5413d4593819205dc0ac4591847608ca2c7c01505d1163625d82bb056601ec12182e887cf0a2404c83e70a1d162e05f8158838702040e14589843a087c11f82008ae7024424245018232009a279c13309e50df612b850084930c4c2b94221843a09241104171824e01540b8815c8097000c025432986520df22a6c1a30a99161e0d183988b0b028c059454f83620e72164c00500950b1e0b3854e835306a4164839a83ef0b1c0fb82648b0705ec1c9411f86aa047c1bf44af8652002c0b584ae8b0308c4159457f80de065a2bec1ed040115ee03782b88af307b40fe457783da15920b6c1cd02da01dc0d5416d82da050a297c46b0a5d15d61dc81dc8ae703ac1a54571825205040d6c1ad035e006a2b7c331092915b6149826c8ad7030418f4569825604b400445478a8e0ad22b3c08500f606522b2c24503f9158e03c80708ac301ec03944eb8286051c0be80b282eb05d40e684ea82bf05d40af40e986160ddc07441cb85ee09f200fc1cb003d14f6198853c8abf0acc12b8344852f015414b840a8abb04840d384de8ab7103c1ee43af83ea0eba2acc2c304cd106e162841a8aaf0f7420784028aab069c0ee455381de065a2a8c3310725153e0d38041058a04f41ea8413080515361db83988a8701042a140e981d20d1a2a5c095011e0652184c38d06110f9e1f382fe8a930ce41c944ff86ea13fa2a3c24f05710a3e147826e8a8b06ec0de801a83c7064c07d8198812f06a404b81e28a87068c16183d7827a0f5c1334541861a14fe18780088a7b030c0bc80d689ff0e2427f436d86da0c7a078c02d0095037605080f101b914ee1d5844a897f059c25f453983d207f229bc2cb04dd14d619583928a6705ac20b453183d614be11c81fc8a5b0b5413743b7876e04f2193c3270725144e0b38512883b0cbc25442a7854e1072264c05505361322236c29908d914160ce85048a5713f415c452983d2085c0fe451d8a3a0aca293c133071514960e384e9833a13a217cc25305f1148e09883130715148611880088a3f068415c451d811e0ae20d2c0c90649068603b802f009500f60d0803c81e706941cc80f3030d105e0e381df833e02640ef43c98792004a1fbc41707ee0bfa289c19d0a25042e098810a8a370bd40134519841e009a28bc19d08950d9e22f836708b914560e3844a8a27010427484a502790f261e480ac842b002c10a4511849e0492287c28909811436176845686fb09741b3837c8a17015413e450980aa056a05dc0cd0196027c05d450782420fba282c12102ca0772281c38902b5037e06f83488497092c129821e8a03009412784ff869a101c07644fd811e01c227cc4f908bd13ee186831c89f30d4422e44f780e20ae227ac271010609b2279c05902b513c620d844089df005c03844ed828a050c08180b289b70a7c20ec32f0725104611881f0880f0d1407e834c87df02640b581e2821704cc00440f7821603da1e4c40707910f1620383c487db10441f743d988220f621dfc41d07d9004e1df801289a304c426d44b7861e12da092c23909a103de07b812489d704bc26e44e98132059c0ef4409810a0ba400c81c287e308bc185837506890d061a082b887ab10241ea435b811e064a1acc35906b6006a1e0c01307e20f02034c06900110ec61a8839880030ec400044e7807204f2272c2c1072d138e0758190880b04dc20244e18546003c06d44df86fe0e6420783fe89bb030c0ac44db818e0582171c017002a0d82170c2e305c2006a0dfc017003206fa26cc1450282020402644d780f2006a26ac29304dd134e048828289a307ac11943e988120fa2267c12f07150a46148846c877b001401983bc86870d0c0cc4035806a01c2202c0330325100e0d3839a87f3101420143f787f20fda266c00500de0ef220dc1a307350ff620d841d07f9132e0948192899305ec03044c784120cbc14c821e898b0a1c12e82fc89870484065440d818e0c921f0c23305650ef611982ba87730ee41f043b1881a0ec200fc3bd003d00f601e813c87770eec00944c18082099a25fc041027912f60e3839e897707ac11c82008973030c06c44b786e6031418f44b1841e12c225ac29508b112ce121820085b7117c2288329087106d616d81b489070dcc24144b186e20c72257c121019906260d1818887cf0f9c20883f2895b05cc1c943cf88120f3a255c095022f045c0ec43b7876e0f52254c2090639129e08b8026894b0f741e9c41107a5102e177827c878f102c1e344a386721252250c12702e6056a24fc19f0735127617a822f0575103e208840e876b0ed4207839a89370a4c1c94499824e05b40ad43eb85ee0a0a1ebc3eb07f20f5a24bc41107cd12560be83928927107420d449185820e6a247c20909151236104832089170a4413f4489824e05cc0ae41b7836e006a243c29304f9121612a848089070dc401344818236009a23fc18b056911f6042819288f701bc15a447986160e2a0dac2d9003506ce0da81b3003511de09a8475826e00221e1c22b00350ef61e183b380260ecc1de4473862208c41a543af8002004c1d7840b07750d7e1af835d003506ae09481ab032511c61c4846688df069c1cc446d841209ea1dbc3b7082511ae0f681eb068911a602a827e88cf030c1904465815e0512231c0770035) (ReplayFast.packedGroup 6 0xb340e94159845e0dbc1a2411583c60b4a073c22d004d029600c858e811b132c0cb811301dd017e046824300e2017c29485ae811f176c20a4061804e01b415d405f865e017c04682430405017e04682af00be0b4c03081f9011d018604682d505de0cac1568243057a14a42bc8159042e0cc42e8845f00c20ffc21c845106521162047c0a5011e11d40f140e1822a044419240b3824e0e2a047c13501c20662046c08d000a07ac0f680b3011e0aca059c39d057214741c5818b0ac5023e073808f05d602340f581ed015207a4003800500be092411c832f0406005c01a83310032005c05985930382051c0c880c9064a0d94235839e84930bd417b8026847307ac00282b909020b5c27e4191883e103c230845f08ba11040ff844a82b30bdc134408f811a07ac0738335000a023c10180170a55023e1c6808d03d607b4054808f01cf02340f684ce81cb114422a828b085502a628e80e7042e009a046c0a501ca02342eb847f0b8d023605280e5011a144415c818b0b8e02a2072c08d014a017c07285d702b204d42d440e58a22147405481350322039428d40a98a22173a046c0a5011a08e423d82b3056a0f0c23f806d020608bc0048313015108e602f80a50492173c02f80a50492093c23a838a811b029402f8239011a017c05282390b9e0ac423a81928493092415881be849f0e241588342847304d427141bf826a06fa0acc2b3056a08e42d340c5826a0c3c0ac80c5004d07fe0d383b0837f03ac0cc41bd82520e2a0acc2b7004d02960ac837d073a0e9405281bf049d02960ac837d071a0e742a28239014a120429640a582b20df41ce81bd0a8a08e401a838f03fe0ce41c58481014a11c20acc05f0b3a0b2c197832b0a6207f400b8243052600d413783ad02ee056c0ac80c70bb10ca6194845c8977120413742cb8b3a0b2c14e8537065e12ea262c0c902b112ee2988480824b12040578125004613ba221c12702e617741c580a5814a13b221dc45508b20b142304147828e05040bf804c806b0ae428e803481db03b4221843a86ff042c1c5435186a20dfa1a3c0330011039e117855e8153039c1a38501015112ce21484330a0e1122221c1a708850d2e2e98438842f0d1408a834a811f085c057808f04dd122e2ec827e89030acc15c808f811e13ba235c51508890df616a84b285970b2c25942178566085c011812485a3131422342698a3616ba127c32f03f9086e0ea812f0aa50806071834a8123024401341d385a2006a0a9c083010a051a054c0a9001103b60d1819f087900de01b800881bf111424f844a80bf054c04a805f01be0b5416582f5004e074c02f82430a52037c134827f066a15e4076415380be037c13482430a5209ea030c5d100c103b60a9838a81bf017c1218071865e080a030c40f072e118202fc2010b32017c06f821b049e171403080ed0a6201c210dc1d500bd037e02f85c500c21604046c47b001101c62408349031e0ae202fc0df00c217140468599042e01c400280270a8e095c277805f043501c603085c5011a166403880ed83f20022038c531057201c400b80150af203b210dc52f0b3e07f210bc2b3056a14c4277805e81bf01842e2808d0236037c235852f0012086c10b826f005a122a046c4bb011a037c01382b306fa095c2be859f8032167a06fc11b01be167a2ebc47b0bbe0aca127c027049e15ea2e2c5d700c2171405745df83d600222eec1270289176e1fc845108ba10e422c832908bd1766016800880b3016400445d78402166426a84ef015d173e15c85cd80de0022100c2010976018415c85c580de063400481ed0715080610084bb011a173401344ef805e173a100c4bb057200841978200873313e41cc420183fe080c00284ee8383005c00c81c080c3080403085990b89175622581a70881080603085990402009a2e9c1210895074e0e983ac8ba313e4230420184020c4c27b4201804208040038003015e01c42e7801700be07f215bc0e501510806100806109760adc04a85c4856f0adc03685c583aa009a27bc11b02260d1a100c007040212ec0468017000613da046c095011a0ada030c5cb0b8a018410d80230006151c13785cf80ee01c2030c0230b96001c00181fd002e01c42a3405f843609ba027c05f00c201f402745cd85ea0aca2e5c1350b8d17260be81408b8f0c3c1c545c5800e167619781fe8b2f04d41c541ad835a165a16bc2d709a902be2a38125057101ae057806a88e30e240a2435b8162052207dc08f025e06641ad80fb01dd0cce099802701921672103c333040e11c22e1c20d0011170602c85408903095c04a84808b7f016414145bd86ee0dd401345bb846203b22bac575083105be093816f09b9137e09084de8b73049c0b781b883bf067c0ef83dd081e12422dbc083009916d618680088b6713640268015016506e6061815c836f06e40db43c3856a0acc03383c28b6305ec0bc800c8b5f0a4c13d45ad86720a7c2d5c1790725039e07380268b5303840c84561832e064404685608b4f019c00d42d385ae0b4c00d45a5820a051a2d1c107020a05222b9c15d064215cc18f435b812a0d6a2d0c133000612240b9802d09d903b61a58345022a03b22cfc34506920c4c08980ec891b0ccc246459d80b205822ccc0950b31166e16183968b33023415a459780ce065a06bc091006d)) (q (ReplayFast.packedGroup 6 0x112c07a844506560edc215832b05d2127c20c83b9033e071c1d3853508b20edc14c800f013214cc0f0811d097210e207ac0f50642018428682ae81eb0c8422a83a708b20ea4174853507421184142819b092e0fa41f9841305fe0bf41cb823501be0cac1d483a705d20e84190846107d2104c1cd80f507ca0efc2498061076e0ccc22b82b70556089419e844b03520e7a199c30b03790ade15b844c83370cac1d482e90a6a0e841908461050a0edc199812900c2112c21584570132156417f803907e6066c0a14333889610ac1a180de86430a4c29a412b82560022174c2e906560a4c25642e987420e9c21d427789da00b404e41b9837209dc15a412b8256171a16cc55908c109f6179829504f90abe1d384588387078c0e18192855b0a4c144c3310b5509d629682d50a3d096622a8457057e116210cc2190021095618583310305048e1fb82328183030409180d8849b06dc1ad801a820b04a40a185710092041400d41a7834e04842ab81dc831f0a4c0c7856c848f0bd413a8118842f112c0a9c2170871051e0a98146848301b4130418b814a0b340c5423b88a6112421f84e90851089e04c842684370c3c05e8254831b0c2c198818c83df07bc15d420b88be1164215843906960fbc22541ef849a07bc1304203852e15142d240a7814e0e2a0f8c0470716171c2da41ed83de13ea0e8c009061a0e2a0e7c1310b8d07260978114836711042a6844483230594210418f8a6212ea02fc57700bd06361bb856a8307030c0bc857309b904d61fb81ef07fd01c6038805e813b16cc276407d80fa0272030c061099e0c34187830b026a01b404a80c4826b133c03082f50a82009c0ea833280bb082414c81ed04fe0e4c02e800c818b008406240e7896e009a06bc25304ae0c72038c24500e1031e2ea839a818b11dc19c819880c3133c18580d700c202de107859480c302dc1d08061061e0c2c2a0806f08f6031415d80a5004a089c07340c580de031423d4061816e0cac09a8061018e095209ac0b7065601841b883f7063a0aec10585cc80c302dc030832b03ae0432073c2e901de02140c840b7816e039c187830d001201bc15d824d0b7d03ae0c182a681cf165c03080b7055a0e2c0c68008816f02dc18580d78a82103403780c5855e133205bc061039e039c0c7833101ae06cc09a8007037a03ac06280b7003202941f041b3831e0cc406b80e7026a06f40758027018a0df4074418f80c2039c08681d1075903ae0de80ea81af01840e780d700c2019c0c7806d00de129c2e18324831f06f403080d701ce0ad405284090435035e073806101ae01bc0c780090b020d1423940d781ce018415d82b5047608c41a282e909ee020c06b410d87fe129c242831e81cf105c267406782360de2030c0e706560e840e485410962172c1d483a103920cac0f88009040606cc0f7806105760dcc033831f05d204341238241070d080e15982b500da0ffc0f7800883e307241de828906b106ce1d080a506560c8418e83730a0203bc03681bd0812065206ac1810182048c06a40e78406039c0e483450b1a15040f883f1036507c607381c90a8216341018345077a06ce2cb80a50012170c0f8823b05d2159c07080ee81cf080c16c81b304b2083c13d8283053210142a080e684b30b64267830b0821080e23d81378a82133a073c02500460b64101838b026a04dc23b81d30416039c12c43bd877a03a4013411986420c7408c8378882f0c2c20682d9082313342a0440d88f615021ffc3210a020c721fbc251049a0c7212ac31f04aa0c821e1c3a308c1035e06b8008877b0d8c03681c9037e00221b1c02100460d8a1dac4f10889073e0e881cf004d0cd614c85488513019c29082ba82bb01540bd815d0a110a1e19b83348337066c1da425f84be113c144842684bf0a1c1468428843b087c10e823f04bd0ede0bf8102876705e42a442618576164415a42598566096416c826083db08740f68588876304bc0ea858a86fb041405b415d894e05721b7c3b7073506b61d2846080ff06c403f81ad001101fe0da854f06ba01fa19cc1e301dd0ca619c832886c708c40304345814a0b32075c02100da0ad415d823b0812029417481970106035c0758233000e03ba075c23101d600221a1c09907ed06be22584bf085503ee04a80fa82db06bc0b6407f80fe006a06bc06f01ad0236094808c81f7008407d412584d604921a0c30f081905b6093816c854b032428c41c185aa09b20a2c49f0ab6105a04dc2a50b05021e043809a82070a6c1c94077805e050c0a281c1020500be017807700990cd614d8329830a0e4a189c44b088a110422a84590856071c28942eb8742117a16bc1050b460504018804c859b091c1b142cb84a208ca15bc45b013210b2081c10309ad074e12a825103a50ac601983bd057608ec15a42af84760aea0acc35902b10456157811481530c4411880a8807b00f41d941ad81c6064203fc067068206b203ec07d00fe050a156c1370715062e00383110b75035e09b818b01ae009a0d6c129035a006a0e4c137031506a60e481a8852f15141ce427386221042127c0f90b0906a60d4801e84730a5c21b422d808e09ca10bc19f09bd061e0d1818683d70b4c15a41d383e200220c6c18d045a0aea0c8c1370afd062e037847b03c6064c15d82d30316021411d82e88317) (ReplayFast.packedGroup 6 0x11540208329085502660b98098814b0ea4225409b875213e2045c20d041e016c0738058800b00140b185d10872112c0b28099088100161d485d0800700140458002800b0d1c045800480630cc40c18031013604c4093800f0059028e14c82090756046400681810aa1015e1858056813b049c0f8403180620952046c5690715020e150839280f30a64251800d098e0cbc1048119060a165203bc30d061e1762039c0930b79011e0ed804680df001c041406980d20312018c207021500260188008805300a40044005800a01ca001c00300e501ae02a802f81ea00ba02ec435058610ca02bc5270a46002202ac17b0536142c234820f00aa025402b838902b90156279805480af0a6c234820f0a1602540ae8485026204cc04640558b8609e42684053812a0432012c05d004900ce019804d00fe03ba028c2d304da09bc05781fb08c5013e149839303020eb2026c2ad003100f62418322805b0cc40bc802c806b0a840c2855080670a6c02981ca803303f400c4025807a12a200cc01907520092017c33102f20cd40e7800f005b14f425c80ff01690096012801900c20e9c1894019803200b401280cb052a0bbc20580b7056100660168331030200bc1d580330032036c06a800f004e0bdc23640198302001400180250662018400880b500320054052823300a200d419a800f0182015c0134033805a0bd410785be805f06040f3802f07121372017c02d066204cc0c1402d805a001c2a083310b86119a016c5410662002410d80bd063e0de40878009017a1504198848d001e05e406c40258662066c2b780250a82091c012802d005e0aea016c19b066202ac0168017009a013a017c025005e013c00380330a82066c19880110b1a028a027c56902460022019c17d0ade0cc40cd830305460c1c007806b00120acc016c229015500960be856f00c20044096802506060c1c1d58077056900960128003025a00cc275802d0b7100ce008819b075a07940b7402582fa15bc198819b00c2004400c80b1004a04b42e481b7020213841d640258162005400c84d9009a02ac1268035060e0eb2008c06f006606d4008804f03760094058817d0b92052409685b6804b0154037804f074a00440308173024e110c0e7809d09e600bc002802504c10156037804f00220bdc17a802702e603242d08127039e0272027c3a500660b3c066801180660b3c03c806f002100ce1d1806f006601e4008c17b00c20e9414d80fd00aa11a406781030022013c18a852680f305ec153403380de01e400283a501d215a4001806102e6042413b8033066206e424a4109894212242cc811681d30e8c07440798742042409282e3073a01e415c4125821201bc030803503a204240378061006a171a091c17d08c9042608483a3074a033414b8229025504261d0806f047a02ac1b082e3020e0e8c1c782d701d30e94066c06f0197018418940ab815607b429f81228173083427d40ab84a20de416580210a8204d2037c06f05aa15b2037c2d500de049426a406f85260b5413680af00de04da04bc50f0855007e00f843881130224212819108450226044816902ce10c2044c43d02d610ba01ec299065e082423682570111007e16d8451078610ac225816b0016117c090840b08ae02e400f8455058600f404b81c5025e058418b827e812f0b0c215816b034e0ccc220403d8896111423580df033e15d200fc44b02d6002c090848704fa09fc1298317004e042400f834f06aa0d4c074844508d6067c0ee83df079e0f5405d8489079a00f4220401f889605ac0058121091211042ae846f06d2104c20a8419079e0fe41dc80cd0706025c2aa80ab04b6007a05cc3950896117c09085d108ba0d9c1a8855d080211041e780cb0172122208cc1a904f504461138446819f049c0bd850902e212ac06741058586115a012c023004a076207ec1850536154207cc50f092e0fcc1f382d0807f0a2c2ac826503ee00fc01d83ae811309fc044827a8093012416f826e81ef143422c40ef831a009a051c5c3063a074c08c408d8b860c94253809509a5020e1858027026a13fa032c065057101f6061832d00f901fe24e822f05ea0acc03d837506160fc4203815906be0b3203ec30b06d9011e0ce81af08a901160948083071601fc00183a300fa06c402380a3005e01140cb80ef06160232077c01901fa0b942a740a380fe020c00183a3025206c42758019002a0b9410140478106011c156844280ff020c002800300c205fc23d857b045a01fc2884083874201f409481b10106153c05181730286013401782e3032e0cfc1c540a381f2020c2a781470146153c1d080ef06c2091413640ef86be012413740a387420e9407b807d025206c41c8838d053e0504082800f0146093c1ae80ef022203620a3c0f90106153c0d88147020a09142b641478252065c1c8826d04de091423140f98106153c0d8801902e60412041c07d025206c40bf856101060b8407c81730281020e0a380a301f2020c02684ea82ff0b540304083802a020c27540d18aa2093a03ec129036205fc0a083a3074a0edc14d807d00aa034410c827e83c30a4c104832f052206a6125821c819f0edc14d807d02e2015406782190501066e0be8098811309e404983fe80fb05fc09384c90a12022403e40f58662049c2dc85c1030502661d084610752))) (q (q (ReplayFast.packedGroup 6 0xac1c5849b00be15b418a802b0006006c13485af03aa0722007c3dd0415001601a800e8007000c015812f0b960e2c18680af07860a4c02c848704fe03ec17c40038076115c0158005000605d40bb83a909b602bc22c808f09c9000e01d8003072a00f4015832b00ee04bc149801d065600ac24d81d703aa05340148026807b0e5401d83ac800700ec1ca809900060eb201dc02b053a0eac1d3803b02e6136c003403b88be0a2421c844b02420014015844108de10541fc80af08ba0d9c01d83510b620c9a01dc45f0872112c090845d06ce0d4401682da800b02bc002402b80c200ac22a403180321182015c26300560096197806b004900ae0008461074a01141e18055088210ac07b800108c20e8422f83c304c6096400083c301f21162014c20f0079000e0e6849902da000c0d540238002118200ec01f04de09c412182e700f611f200cc4550003015400e80310056000422b826300c21114185804d00c60d9c1d58022800300c413180e5003a018c015830b000a166c20a83f908260f3c1f482c3061e0c34014801900620bec13284510856017425a81f5000100ae00e83ab00c600640188263003a0a54015845700c215bc222804906ce008e00282db004500ae00c803100c6007402a8295072a098c161802b082610541f483cf07f21144072842b04ca0b640fa803b000315bc22f844b08a20b6c21c834b02d6002c25784c3013e00fc000811f079a0dac05d402b858600640de80de803300741d3805500620074131801905b600ac030844508be0a541d582ef088209ec044820d00ae00141b3854d02a60104212402b80aa00c413180e508ae0b0c02a801d08820eac131802b082610ac1f484c0803300c402a801d04c60e5400c84570856114422082c300820a2c16c83e90826100c29d4063874e007202ec3ab003900c600e82a30766098c19780248047085c22f401d80aa008c22c82c5003a0ea4063841307d2025c2204023813200760188395003a03d422c82c50092008c002808e806300c420983e90882015422c82c5012d00c622c82c500460c2c26783b480430d2c1c0401d80860eb200cc0610032015c061833100fa09541858031031a008403783ad012600740af402d83c20a4418284c68043062c2c0400f839e00b42d6800e8037006c036802100a709240f785ae8037006c1b182310622147416980e30402041c2a54023800a0e5a00dc06d003607ac23b81d703c5006e0118477012a024c08a801b0a39008e23b806d0046090404a8199014e01a200dc06d0326078c11581bf00ca006a021c32f01d6028a015c02b018d00ce185820d064a09ec039827e8057041422a401d81ae014a009c01d0056004c052402b881e068c1cd82bd0b0e0d3c22c849108ae0e640548056803b0eac225801380260dec207840307b2071c0c4807508de08dc07983c107f60d5c19d80048027103c20183d9038e062403a846f046e061c07981db07a6068c09c808300560f0400983bb07960f441e283c7010a007409d816502ce010c058841b0066017411c8088806710ac0198456803b0284056840300ea071c22f81ff0a0a03741ed801d06d6124c03182a909790216207846f080608dc1ec81c7031201d407981a307a6061c0418039057a1352041c13d027e059405083c880630c2c018408183f20b241384065810a02040328231006d01de0bd808280e30a4c26a809b04e1019e04e8442809701c402b820d04e5012618580b2803f06840e14017842a084c0f9820509ea01241384009891e082410f8151070a0c8a003c055052a007c003830105ba0b7c24385af01e214e41384007852a0a242b6800703d20a3c02a801f03fa005c02585d904fa146400485650a6211041d5808904fa0a3c01c83a3054a05840ea848502261184222834901561532003c055003e0a3c2b683a307560a542ca827f00920bc41798017002a020401381fd0af2001c05a806701160e4a033c039001e0e3c03383b1017e034c220842b088a0474225819d038e059c09e84a503b9019e0d0803901120694070837700ce065423085d103650126164804b0915007e14a801f0b2a09fc17882f30602009c1478173024e0324262807701220c9200fc295095a0a5400f809d04e1007e14a83ab00aa14a416e823f009209e4198801e80930a5402483ab090e021c184409182360242058c2c3093d00fe161803e815f0c2c267409b848615e2045c14b0715001604d820d021602bc045805b02c20c6427c809904fa110422c8005099e1112045c0af0136083408584f9054a0584195808a815f026c10780b1004e075c05740b183aa02be27c82af09f2026422280050881026e27c80af016202f405b845904fe026c225805501320a4c2158441058e115205ec34100b2055c1868324816f0a0c181827e816313e40578341065602e418e80590a060e4413f40af89f2120c02d8055013210ac220827d08b20014222812f03ae056c0b081770636112c13f82c705261152055c3a709f1001627c80a509f202ac1958004815711541638055085500161ca80ab000a068c149839302f610ac292814507be0af41ea84e709a902ae27c83370136112c055845701620062055c0af0156059c21540ab89f20cdc0558451015e10ac146854308aa02c614985aa815f0a1c27c40ab8582068c14c836f0b5a) (ReplayFast.packedGroup 4 0x3a006c00900aa0014006802d0526007c0018445005200ac1b3801b08ad00ae149830b08f20dfc106803302aa09fa014c01504ea14c40e040278012117a010c3d5008d001600a8004801300641d08461000200540018445001210fc2248013038e01541ee823a801301ac19583a108c2005400f8003088a01dc00680890526126c0048021087a108c0e381df028a115c15e818e8043000c222801f0742118419580770896004c1ee85250855005602a8021004e00bc1b283a106ce0c2c20e802300560e341c7802908ae007c12f82ed08aa0afc00a83f507e60fa41f68267055600e411185dd01a20d32017c36507420d9c18580b90119009e01083a1004e117a015c2eb004100a60248010804f015401083a100f20124017801108ae0e8400f8003088a006e22581c705da0e7c1fe801a80470ab4033401b85b6006c2284021803202641d6401f88b2006600f80190785007e1d3800709b616c4016401d88aa0e94011401b84ba008200ac2fd05fe09740884003825e11e40018011025e00ac1c58015003a05dc0bd81730036007c038401b803a05cc001801502f604bc015838b03aa014c0d08070802b172c00e817302f600ac14f800300a2005404085b1025e006c2e6832f03c607540a78027006e151c1358220803b00ac26d812f0006)) (q (ReplayFast.packedGroup 3 0x41d28031000206b4002821100020ea4003845900061114002821100020ea40038395001a0154220801307c60b6c22f825d087210ac1468293000a002c00b400d80020ea4198804e801300740004005800211441d480430003005422080550856000c2228015000a098c012805500d6022400f825f000211840208009001a115c15f851707ad003602580108013001400084610012115c008830b00ae01fc10683ff00b60faa004c009000a098c012845f003e0afc17680f8800b005400f8003088a009c002843f0892067402a806b096600841ef4005804e00640048015000611140028055001a118407684410026) (ReplayFast.packedGroup 0 0x401180088003))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1834135 : (runProg 5 (evenMask 217) (s1834135,get4 s1834135 0) p1834135).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  intro h50 h59 h60 h61 h63 h105 h114 h122 h123 h125 h128
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u51 := (R u63 (R u59 (R u57 Z3010 57) 59) 63)
  have u43 := (R u63 (R u59 (R u57 Z3011 57) 59) 63)
  have u27 := (R u63 (R u59 (R u57 Z3012 57) 59) 63)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u91 := (R (R (R Z4070 u27 27) u50 50) u114 114)
  have u107 := (R (R (R Z4125 u43 43) u50 50) u114 114)
  have u115 := (R (R (R Z4147 u50 50) u51 51) u114 114)
  have u124 := (R (R (R Z4150 u50 50) u60 60) u114 114)
  have good : Claims4 f s1834135 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z1744 u66 66) u114 114),Z3828,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u70 Z676 70),(R (R u107 Z2221 107) u123 123),(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u70 Z1097 70),(R u128 Z2464 128),(R u70 Z1097 70),(R u70 Z1097 70)⟩,⟨(R u124 Z1419 124),(R Z2884 u64 64),(R u124 Z1419 124),(R u124 Z1419 124)⟩⟩,⟨⟨(R u71 Z311 71),Z1851,Z4015,(R u71 Z311 71)⟩,⟨(R u1 Z798 1),(R u124 Z2265 124),(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1181,(R (R u115 Z2644 115) u123 123),Z1181,Z1181⟩,⟨Z1487,(R u128 (R u124 Z3301 124) 128),Z1487,Z1487⟩⟩,⟨⟨Z437,(R u70 Z1946 70),(R (R Z4056 u50 50) u114 114),Z437⟩,⟨(R u115 Z931 115),Z2332,(R u115 Z931 115),(R u115 Z931 115)⟩,⟨(R Z1317 u122 122),Z2736,(R Z1317 u122 122),(R Z1317 u122 122)⟩,⟨Z1531,Z3378,Z1531,Z1531⟩⟩,⟨⟨Z578,(R Z2063 u72 72),(R (R Z4151 u50 50) u114 114),Z578⟩,⟨Z1035,Z2372,Z1035,Z1035⟩,⟨(R (R u91 Z1374 91) u123 123),(R Z2802 u114 114),(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,⟨(R Z1611 u64 64),Z3619,(R Z1611 u64 64),(R Z1611 u64 64)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u115 (R u107 Z1780 107) 115),Z3861,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u71 Z720 71),Z2236,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1110,Z2483,Z1110,Z1110⟩,⟨(R (R Z1451 u25 25) u61 61),(R u121 Z2943 121),(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩⟩,⟨⟨Z368,Z1883,Z4021,Z368⟩,⟨Z840,Z2280,Z840,Z840⟩,⟨(R u121 Z1249 121),Z2666,(R u121 Z1249 121),(R u121 Z1249 121)⟩,⟨Z1497,(R u128 (R u124 Z3308 124) 128),Z1497,Z1497⟩⟩,⟨⟨Z466,(R u71 Z1991 71),Z4091,Z466⟩,⟨(R u115 (R u91 Z942 91) 115),Z2348,(R u115 (R u91 Z942 91) 115),(R u115 (R u91 Z942 91) 115)⟩,⟨(R Z1321 u122 122),(R Z2750 u125 125),(R Z1321 u122 122),(R Z1321 u122 122)⟩,⟨(R u63 Z1543 63),Z3491,(R u63 Z1543 63),(R u63 Z1543 63)⟩⟩,⟨⟨Z618,Z2154,Z618,Z618⟩,⟨Z1045,Z2381,Z1045,Z1045⟩,⟨Z1389,(R u63 Z2814 63),Z1389,Z1389⟩,⟨(R u65 Z1670 65),Z3710,(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1799,Z3875,(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u71 Z729 71),(R u107 Z2251 107),(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u71 Z1148 71),(R u121 Z2531 121),(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨(R Z1476 u125 125),(R u128 (R u124 Z3097 124) 128),(R Z1476 u125 125),(R Z1476 u125 125)⟩⟩,⟨⟨(R u65 Z402 65),Z1895,Z4035,(R u65 Z402 65)⟩,⟨Z882,Z2317,Z882,Z882⟩,⟨(R u121 (R u91 Z1257 91) 121),(R u124 (R u115 Z2682 115) 124),(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,⟨Z1514,Z3319,Z1514,Z1514⟩⟩,⟨⟨(R Z473 u66 66),(R u71 Z2000 71),(R (R Z4106 u50 50) u114 114),(R Z473 u66 66)⟩,⟨Z993,Z2359,Z993,Z993⟩,⟨(R u91 Z1356 91),Z2755,(R u91 Z1356 91),(R u91 Z1356 91)⟩,⟨Z1563,Z3524,Z1563,Z1563⟩⟩,⟨⟨(R Z627 u69 69),(R (R Z2167 u105 105) u122 122),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u6 Z1063 6),(R u107 Z2413 107),(R u6 Z1063 6),(R u6 Z1063 6)⟩,⟨(R u91 Z1404 91),(R u115 Z2838 115),(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨(R Z1687 u105 105),Z3756,(R Z1687 u105 105),(R Z1687 u105 105)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1835,Z3879,(R u70 Z279 70)⟩,⟨Z758,(R u124 (R u107 Z2257 107) 124),Z758,Z758⟩,⟨(R u71 Z1155 71),(R u115 Z2636 115),(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨(R Z1480 u125 125),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z1480 u125 125),(R Z1480 u125 125)⟩⟩,⟨⟨Z421,(R u70 Z1938 70),(R (R Z4041 u50 50) u114 114),Z421⟩,⟨Z898,(R (R Z2327 u105 105) u125 125),Z898,Z898⟩,⟨Z1269,(R u124 Z2693 124),Z1269,Z1269⟩,⟨Z1519,Z3339,Z1519,Z1519⟩⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z2005,(R (R Z4140 u50 50) u114 114),(R u107 (R u91 Z516 91) 107)⟩,⟨Z1002,Z2363,Z1002,Z1002⟩,⟨(R (R u91 Z1370 91) u123 123),Z2782,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,⟨(R Z1584 u127 127),Z3591,(R Z1584 u127 127),(R Z1584 u127 127)⟩⟩,⟨⟨(R u70 Z667 70),(R u107 Z2214 107),(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u70 Z1089 70),(R Z2432 u127 127),(R u70 Z1089 70),(R u70 Z1089 70)⟩,⟨(R u124 (R u91 Z1410 91) 124),(R Z2856 u127 127),(R u124 (R u91 Z1410 91) 124),(R u124 (R u91 Z1410 91) 124)⟩,⟨Z1721,Z3763,Z1721,Z1721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z1745 u66 66) u114 114),Z3829,(R u65 Z31 65)⟩,⟨(R u70 Z677 70),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u70 Z1100 70),(R u128 Z2467 128),(R u70 Z1100 70),(R u70 Z1100 70)⟩,⟨(R u124 Z1420 124),(R Z2885 u64 64),(R u124 Z1420 124),(R u124 Z1420 124)⟩⟩,⟨⟨(R u71 Z312 71),Z1852,Z4016,(R u71 Z312 71)⟩,⟨(R u65 Z824 65),(R u124 Z2266 124),(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1194,(R (R u115 Z2645 115) u123 123),Z1194,Z1194⟩,⟨Z1488,(R u128 (R u124 Z3302 124) 128),Z1488,Z1488⟩⟩,⟨⟨(R Z443 u2 2),(R u70 Z1949 70),Z4077,(R Z443 u2 2)⟩,⟨(R u115 (R u91 Z933 91) 115),Z2335,(R u115 (R u91 Z933 91) 115),(R u115 (R u91 Z933 91) 115)⟩,⟨(R Z1318 u122 122),Z2745,(R Z1318 u122 122),(R Z1318 u122 122)⟩,⟨Z1533,Z3384,Z1533,Z1533⟩⟩,⟨⟨(R Z602 u5 5),Z2117,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1039,Z2374,Z1039,Z1039⟩,⟨Z1375,(R Z2805 u114 114),Z1375,Z1375⟩,⟨(R Z1613 u64 64),Z3653,(R Z1613 u64 64),(R Z1613 u64 64)⟩⟩⟩,⟨⟨⟨Z161,(R u115 Z1784 115),Z3866,Z161⟩,⟨(R u71 Z723 71),Z2238,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u71 Z1139 71),(R u121 (R u115 Z2525 115) 121),(R u71 Z1139 71),(R u71 Z1139 71)⟩,⟨Z1460,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z1460,Z1460⟩⟩,⟨⟨(R u1 Z373 1),Z1886,(R (R Z4025 u50 50) u114 114),(R u1 Z373 1)⟩,⟨Z856,(R (R Z2297 u41 41) u61 61),Z856,Z856⟩,⟨(R u121 Z1251 121),(R u124 (R u115 Z2678 115) 124),(R u121 Z1251 121),(R u121 Z1251 121)⟩,⟨Z1508,(R u128 (R u124 Z3309 124) 128),Z1508,Z1508⟩⟩,⟨⟨(R Z468 u66 66),(R u71 Z1993 71),(R (R Z4095 u50 50) u114 114),(R Z468 u66 66)⟩,⟨Z976,Z2356,Z976,Z976⟩,⟨(R u91 Z1351 91),(R Z2751 u125 125),(R u91 Z1351 91),(R u91 Z1351 91)⟩,⟨(R u63 Z1544 63),Z3495,(R u63 Z1544 63),(R u63 Z1544 63)⟩⟩,⟨⟨Z619,Z2161,Z619,Z619⟩,⟨Z1048,Z2382,Z1048,Z1048⟩,⟨Z1392,(R u63 Z2815 63),Z1392,Z1392⟩,⟨(R u65 Z1673 65),Z3713,(R u65 Z1673 65),(R u65 Z1673 65)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1824,Z3876,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u71 Z730 71),(R u124 (R u107 Z2252 107) 124),(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u71 Z1150 71),(R u121 Z2532 121),(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨(R Z1477 u125 125),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R Z1477 u125 125),(R Z1477 u125 125)⟩⟩,⟨⟨(R u65 Z405 65),(R Z1901 u69 69),Z4037,(R u65 Z405 65)⟩,⟨(R (R Z894 u66 66) u114 114),(R (R Z2323 u105 105) u125 125),(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,⟨(R u121 (R u91 Z1258 91) 121),(R u115 Z2683 115),(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,⟨Z1516,Z3320,Z1516,Z1516⟩⟩,⟨⟨(R u107 Z507 107),(R u71 Z2002 71),Z4115,(R u107 Z507 107)⟩,⟨Z998,Z2360,Z998,Z998⟩,⟨(R u91 Z1360 91),Z2767,(R u91 Z1360 91),(R u91 Z1360 91)⟩,⟨(R u91 Z1565 91),Z3564,(R u91 Z1565 91),(R u91 Z1565 91)⟩⟩,⟨⟨(R Z628 u69 69),(R (R Z2168 u105 105) u122 122),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u6 Z1067 6),(R u107 Z2415 107),(R u6 Z1067 6),(R u6 Z1067 6)⟩,⟨(R u124 (R u91 Z1405 91) 124),(R u115 Z2839 115),(R u124 (R u91 Z1405 91) 124),(R u124 (R u91 Z1405 91) 124)⟩,⟨Z1693,Z3759,Z1693,Z1693⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1839,Z3880,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z786 u72 72),(R u124 (R u107 Z2259 107) 124),(R Z786 u72 72),(R Z786 u72 72)⟩,⟨(R u71 Z1156 71),(R u115 Z2639 115),(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨Z1481,(R (R (R Z3181 u58 58) u61 61) u64 64),Z1481,Z1481⟩⟩,⟨⟨Z425,(R u70 Z1940 70),Z4049,Z425⟩,⟨(R (R (R Z924 u3 3) u27 27) u51 51),(R (R Z2328 u105 105) u125 125),(R (R (R Z924 u3 3) u27 27) u51 51),(R (R (R Z924 u3 3) u27 27) u51 51)⟩,⟨(R (R Z1291 u25 25) u58 58),Z2700,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,⟨Z1525,Z3372,Z1525,Z1525⟩⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z2023,Z4142,(R u107 (R u91 Z519 91) 107)⟩,⟨Z1003,Z2365,Z1003,Z1003⟩,⟨(R (R u91 Z1371 91) u123 123),Z2783,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,⟨Z1587,Z3614,Z1587,Z1587⟩⟩,⟨⟨(R u70 Z668 70),(R (R u107 (R Z2217 u105 105) 107) u123 123),(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u70 Z1091 70),Z2435,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨(R u124 (R u91 Z1411 91) 124),Z2859,(R u124 (R u91 Z1411 91) 124),(R u124 (R u91 Z1411 91) 124)⟩,⟨Z1730,Z3816,Z1730,Z1730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1746,Z3830,(R u65 Z32 65)⟩,⟨(R u70 Z679 70),Z2223,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u70 Z1102 70),(R u128 Z2469 128),(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨(R u124 Z1421 124),(R u128 Z2893 128),(R u124 Z1421 124),(R u124 Z1421 124)⟩⟩,⟨⟨(R u71 Z313 71),Z1866,Z4019,(R u71 Z313 71)⟩,⟨(R u65 Z828 65),(R u124 Z2268 124),(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R Z1213 u72 72),(R (R u115 Z2646 115) u123 123),(R Z1213 u72 72),(R Z1213 u72 72)⟩,⟨Z1490,(R u128 (R u124 Z3303 124) 128),Z1490,Z1490⟩⟩,⟨⟨Z453,(R u70 Z1950 70),(R (R Z4083 u50 50) u114 114),Z453⟩,⟨(R u115 Z937 115),Z2341,(R u115 Z937 115),(R u115 Z937 115)⟩,⟨(R Z1319 u122 122),(R Z2747 u125 125),(R Z1319 u122 122),(R Z1319 u122 122)⟩,⟨Z1534,Z3415,Z1534,Z1534⟩⟩,⟨⟨Z610,(R (R Z2138 u41 41) u58 58),Z610,Z610⟩,⟨Z1041,Z2377,Z1041,Z1041⟩,⟨Z1386,Z2806,Z1386,Z1386⟩,⟨(R u128 Z1617 128),Z3707,(R u128 Z1617 128),(R u128 Z1617 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u115 (R u107 Z1786 107) 115),Z3868,(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u71 Z726 71),Z2241,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u71 Z1142 71),(R u121 (R u115 Z2528 115) 121),(R u71 Z1142 71),(R u71 Z1142 71)⟩,⟨Z1466,(R u128 (R u124 Z3095 124) 128),Z1466,Z1466⟩⟩,⟨⟨(R u65 Z396 65),Z1889,Z4027,(R u65 Z396 65)⟩,⟨(R (R Z868 u2 2) u50 50),Z2304,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,⟨(R u121 Z1252 121),(R u115 Z2680 115),(R u121 Z1252 121),(R u121 Z1252 121)⟩,⟨Z1512,(R u128 (R Z3314 u127 127) 128),Z1512,Z1512⟩⟩,⟨⟨(R Z469 u66 66),(R u71 Z1997 71),Z4097,(R Z469 u66 66)⟩,⟨Z977,Z2357,Z977,Z977⟩,⟨(R u91 Z1353 91),(R Z2752 u125 125),(R u91 Z1353 91),(R u91 Z1353 91)⟩,⟨(R u91 Z1561 91),Z3500,(R u91 Z1561 91),(R u91 Z1561 91)⟩⟩,⟨⟨Z622,(R (R Z2164 u105 105) u122 122),Z622,Z622⟩,⟨(R Z1051 u69 69),(R u63 Z2385 63),(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨(R u91 Z1402 91),(R u115 Z2833 115),(R u91 Z1402 91),(R u91 Z1402 91)⟩,⟨(R u65 Z1676 65),Z3733,(R u65 Z1676 65),(R u65 Z1676 65)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1825,Z3877,(R u70 Z277 70)⟩,⟨(R u71 Z732 71),(R u124 (R u107 Z2255 107) 124),(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R u71 Z1152 71),(R u115 Z2623 115),(R u71 Z1152 71),(R u71 Z1152 71)⟩,⟨(R Z1478 u125 125),Z3158,(R Z1478 u125 125),(R Z1478 u125 125)⟩⟩,⟨⟨(R u65 Z411 65),(R u6 Z1921 6),Z4039,(R u65 Z411 65)⟩,⟨(R (R Z896 u66 66) u114 114),(R (R Z2325 u105 105) u125 125),(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,⟨(R u121 Z1260 121),(R u124 Z2690 124),(R u121 Z1260 121),(R u121 Z1260 121)⟩,⟨Z1517,Z3331,Z1517,Z1517⟩⟩,⟨⟨(R u107 (R u91 Z510 91) 107),(R u71 Z2003 71),(R (R Z4116 u50 50) u114 114),(R u107 (R u91 Z510 91) 107)⟩,⟨Z999,Z2361,Z999,Z999⟩,⟨(R u91 Z1362 91),Z2768,(R u91 Z1362 91),(R u91 Z1362 91)⟩,⟨(R u91 Z1571 91),Z3566,(R u91 Z1571 91),(R u91 Z1571 91)⟩⟩,⟨⟨(R u6 Z642 6),(R u107 Z2201 107),(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u6 Z1077 6),(R u107 Z2419 107),(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨(R u91 Z1406 91),(R u115 Z2844 115),(R u91 Z1406 91),(R u91 Z1406 91)⟩,⟨Z1695,Z3760,Z1695,Z1695⟩⟩⟩,⟨⟨⟨(R u7 Z295 7),Z1849,Z3881,(R u7 Z295 7)⟩,⟨(R Z789 u72 72),(R u124 Z2261 124),(R Z789 u72 72),(R Z789 u72 72)⟩,⟨Z1163,(R (R u115 Z2641 115) u123 123),Z1163,Z1163⟩,⟨Z1482,(R (R Z3209 u122 122) u125 125),Z1482,Z1482⟩⟩,⟨⟨Z433,(R u70 Z1941 70),Z4050,Z433⟩,⟨(R u115 Z928 115),Z2329,(R u115 Z928 115),(R u115 Z928 115)⟩,⟨(R (R Z1292 u25 25) u58 58),Z2703,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,⟨Z1526,Z3373,Z1526,Z1526⟩⟩,⟨⟨Z561,Z2028,(R (R Z4148 u50 50) u114 114),Z561⟩,⟨(R Z1027 u5 5),Z2366,(R Z1027 u5 5),(R Z1027 u5 5)⟩,⟨(R (R u91 Z1372 91) u123 123),Z2787,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,⟨(R Z1609 u64 64),Z3615,(R Z1609 u64 64),(R Z1609 u64 64)⟩⟩,⟨⟨(R u70 Z670 70),(R (R u107 (R Z2219 u105 105) 107) u123 123),(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u70 Z1093 70),(R Z2456 u64 64),(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨(R u124 Z1416 124),(R Z2880 u64 64),(R u124 Z1416 124),(R u124 Z1416 124)⟩,⟨(R (R Z1742 u66 66) u114 114),Z3826,(R (R Z1742 u66 66) u114 114),(R (R Z1742 u66 66) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u115 Z1775 115),Z3854,(R u65 Z33 65)⟩,⟨(R u71 Z717 71),Z2234,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u70 Z1103 70),(R u128 Z2473 128),(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨(R (R Z1450 u25 25) u61 61),Z2908,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1880,Z4020,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u65 Z837 65),(R u124 Z2269 124),(R u65 Z837 65),(R u65 Z837 65)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z2647,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,⟨Z1494,(R u128 (R u124 Z3307 124) 128),Z1494,Z1494⟩⟩,⟨⟨Z457,(R u70 Z1951 70),Z4090,Z457⟩,⟨(R u115 (R u91 Z939 91) 115),Z2346,(R u115 (R u91 Z939 91) 115),(R u115 (R u91 Z939 91) 115)⟩,⟨(R Z1320 u122 122),(R Z2748 u125 125),(R Z1320 u122 122),(R Z1320 u122 122)⟩,⟨(R u63 Z1538 63),Z3441,(R u63 Z1538 63),(R u63 Z1538 63)⟩⟩,⟨⟨Z616,(R (R Z2140 u41 41) u58 58),Z616,Z616⟩,⟨Z1043,Z2379,Z1043,Z1043⟩,⟨Z1387,(R u63 Z2808 63),Z1387,Z1387⟩,⟨(R u128 Z1622 128),Z3708,(R u128 Z1622 128),(R u128 Z1622 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u115 (R u107 Z1789 107) 115),Z3874,(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u71 Z727 71),(R u107 Z2250 107),(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u71 Z1146 71),(R u121 (R u115 Z2529 115) 121),(R u71 Z1146 71),(R u71 Z1146 71)⟩,⟨Z1468,(R u128 (R u124 Z3096 124) 128),Z1468,Z1468⟩⟩,⟨⟨(R u65 Z399 65),Z1892,Z4032,(R u65 Z399 65)⟩,⟨Z873,Z2306,Z873,Z873⟩,⟨(R u121 (R u91 Z1255 91) 121),(R u124 (R u115 Z2681 115) 124),(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,⟨Z1513,Z3317,Z1513,Z1513⟩⟩,⟨⟨(R Z472 u66 66),(R u71 Z1999 71),Z4102,(R Z472 u66 66)⟩,⟨Z987,Z2358,Z987,Z987⟩,⟨(R u91 Z1354 91),Z2753,(R u91 Z1354 91),(R u91 Z1354 91)⟩,⟨Z1562,Z3510,Z1562,Z1562⟩⟩,⟨⟨Z625,(R (R Z2166 u105 105) u122 122),Z625,Z625⟩,⟨(R Z1053 u69 69),(R u107 Z2409 107),(R Z1053 u69 69),(R Z1053 u69 69)⟩,⟨(R u91 Z1403 91),Z2835,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R u65 Z1679 65),Z3735,(R u65 Z1679 65),(R u65 Z1679 65)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1828,Z3878,(R u70 Z278 70)⟩,⟨Z751,(R u107 Z2256 107),Z751,Z751⟩,⟨(R u71 Z1153 71),(R u115 Z2630 115),(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨(R Z1479 u125 125),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z1479 u125 125),(R Z1479 u125 125)⟩⟩,⟨⟨(R Z417 u105 105),(R u6 Z1925 6),Z4040,(R Z417 u105 105)⟩,⟨(R (R Z897 u66 66) u114 114),(R Z2326 u125 125),(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,⟨(R u121 Z1261 121),(R u124 Z2691 124),(R u121 Z1261 121),(R u121 Z1261 121)⟩,⟨Z1518,Z3333,Z1518,Z1518⟩⟩,⟨⟨(R u107 Z513 107),(R u71 Z2004 71),(R (R Z4133 u50 50) u114 114),(R u107 Z513 107)⟩,⟨Z1001,Z2362,Z1001,Z1001⟩,⟨(R u91 Z1365 91),(R Z2776 u50 50),(R u91 Z1365 91),(R u91 Z1365 91)⟩,⟨(R u91 Z1572 91),Z3569,(R u91 Z1572 91),(R u91 Z1572 91)⟩⟩,⟨⟨(R u70 Z664 70),(R u107 Z2203 107),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u70 Z1086 70),(R u107 Z2421 107),(R u70 Z1086 70),(R u70 Z1086 70)⟩,⟨(R u124 (R u91 Z1408 91) 124),(R u115 Z2845 115),(R u124 (R u91 Z1408 91) 124),(R u124 (R u91 Z1408 91) 124)⟩,⟨Z1704,Z3762,Z1704,Z1704⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1850,Z3882,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u1 Z795 1),(R u124 Z2263 124),(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1178,(R (R u115 Z2642 115) u123 123),Z1178,Z1178⟩,⟨Z1485,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z1485,Z1485⟩⟩,⟨⟨Z434,(R u70 Z1944 70),Z4052,Z434⟩,⟨(R u91 Z929 91),Z2330,(R u91 Z929 91),(R u91 Z929 91)⟩,⟨(R (R Z1294 u25 25) u58 58),Z2733,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,⟨Z1528,Z3375,Z1528,Z1528⟩⟩,⟨⟨Z577,(R Z2061 u72 72),(R (R Z4149 u50 50) u114 114),Z577⟩,⟨Z1034,Z2368,Z1034,Z1034⟩,⟨(R (R u91 Z1373 91) u123 123),Z2788,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,⟨(R Z1610 u64 64),Z3616,(R Z1610 u64 64),(R Z1610 u64 64)⟩⟩,⟨⟨(R u70 Z673 70),(R (R u107 (R Z2220 u105 105) 107) u123 123),(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u70 Z1095 70),(R Z2458 u64 64),(R u70 Z1095 70),(R u70 Z1095 70)⟩,⟨(R u124 Z1417 124),(R Z2881 u64 64),(R u124 Z1417 124),(R u124 Z1417 124)⟩,⟨(R (R Z1743 u66 66) u114 114),Z3827,(R (R Z1743 u66 66) u114 114),(R (R Z1743 u66 66) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1834135 ok1834135)
