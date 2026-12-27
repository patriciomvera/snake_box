import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1866859 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 13893198023) (lf 3391845) (lf 9518817198302440767492)) (node (lf 1237015) (lf 51133398294605) (lf 15436144742) (lf 1237015)) (node (lf 8560118009301034123400) (lf 16175177933) (lf 117661971955796) (lf 8560118009301034123400)) (node (lf 136901614182553) (lf 3195139) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 1105927) (lf 5839151123) (lf 3252619) (lf 1105927)) (node (lf 10404368998033204142098) (lf 6778806307) (lf 1187930) (lf 10404368998033204142098)) (node (lf 16040452263) (lf 16040911023) (lf 16107044960) (lf 16040452263)) (node (lf 106115691372703) (lf 3260687) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 253969) (lf 122060287959238) (lf 12885991488) (lf 253969)) (node (lf 725166411895472272) (lf 108203214755541699262988326) (lf 10201563160) (lf 725166411895472272)) (node (lf 11363464596172608782356) (lf 8523800631) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1630279) (lf 3424565) (lf 1630279) (lf 1630279))) (node (node (lf 10134659219) (lf 66526426865737) (lf 139271) (lf 10134659219)) (node (lf 8412490009117514285188) (lf 136904835915977) (lf 12214845494) (lf 8412490009117514285188)) (node (lf 31339772813337) (lf 8523849825) (lf 31339772813337) (lf 31339772813337)) (node (lf 99135754527527676485861384) (lf 3490121) (lf 99135754527527676485861384) (lf 99135754527527676485861384)))) (node (node (node (lf 1204359) (lf 53331750412361) (lf 3359079) (lf 1204359)) (node (lf 118208171532435) (lf 68725987057749) (lf 1106044) (lf 118208171532435)) (node (lf 7315234853) (lf 132507057823949) (lf 14228111444) (lf 7315234853)) (node (lf 33539064504349) (lf 3482023) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 1368199) (lf 12544200349672429731860) (lf 3391869) (lf 1368199)) (node (lf 12684894365) (lf 59930162520133) (lf 15435874321) (lf 12684894365)) (node (lf 132504104607917) (lf 8892402629997261095088) (lf 126459138850916) (lf 132504104607917)) (node (lf 13356277955) (lf 3522841) (lf 13356277955) (lf 13356277955))) (node (node (lf 1302663) (lf 1777753) (lf 1089626) (lf 1302663)) (node (lf 11208532131) (lf 127558852591782) (lf 125355600674856) (lf 11208532131)) (node (lf 103366442524836) (lf 2039929) (lf 103366442524836) (lf 103366442524836)) (node (lf 56630151028807) (lf 3359031) (lf 56630151028807) (lf 56630151028807))) (node (node (lf 46732801122323) (lf 119311441764553) (lf 12080701492) (lf 46732801122323)) (node (lf 56627600613411) (lf 136904835899593) (lf 12885688384) (lf 56627600613411)) (node (lf 35737953542169) (lf 8523751521) (lf 35737953542169) (lf 35737953542169)) (node (lf 13893214411) (lf 3391829) (lf 13893214411) (lf 13893214411)))) (node (node (node (lf 1597587) (lf 132505178595533) (lf 3539303) (lf 1597587)) (node (lf 84628054252200188107210772) (lf 69825498701911) (lf 10201735192) (lf 84628054252200188107210772)) (node (lf 15906349229) (lf 62129856897103) (lf 14362312790) (lf 15906349229)) (node (lf 95509714830349899919622172) (lf 3178765) (lf 95509714830349899919622172) (lf 95509714830349899919622172))) (node (node (lf 7379454313395251101828) (lf 120960776315076) (lf 1089543) (lf 7379454313395251101828)) (node (lf 4228112407) (lf 13134550210374361710628) (lf 1187964) (lf 4228112407)) (node (lf 3959857203) (lf 974899) (lf 15436071014) (lf 3959857203)) (node (lf 55531042021443) (lf 3408169) (lf 55531042021443) (lf 55531042021443))) (node (node (lf 1695903) (lf 53332287348809) (lf 15435874309) (lf 1695903)) (node (lf 55528357437477) (lf 57731273498665) (lf 100067638165556) (lf 55528357437477)) (node (lf 93696104730989123407855638) (lf 16711876792) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 127008023044291) (lf 3522871) (lf 127008023044291) (lf 127008023044291))) (node (node (lf 46732801187861) (lf 136903762043033) (lf 13422878792) (lf 46732801187861)) (node (lf 127005875314855) (lf 136904835670185) (lf 12885934144) (lf 127005875314855)) (node (lf 136902151184567) (lf 8389599329) (lf 136902151184567) (lf 136902151184567)) (node (lf 15906513101) (lf 3359063) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 1122437) (lf 5704933443) (lf 3359091) (lf 1122437)) (node (lf 7969822186296669536392) (lf 53332555735073) (lf 12885426193) (lf 7969822186296669536392)) (node (lf 7449468967) (lf 16175194343) (lf 1015898) (lf 7449468967)) (node (lf 69823350956087) (lf 3293453) (lf 69823350956087) (lf 69823350956087))) (node (node (lf 9887797121271134814212) (lf 103367511432038939215151174) (lf 11275378728) (lf 9887797121271134814212)) (node (lf 14966841503) (lf 127558718357668) (lf 100065759117336) (lf 14966841503)) (node (lf 3691405331) (lf 1666396739890462770) (lf 16644030584) (lf 3691405331)) (node (lf 125908377215173) (lf 3162411) (lf 125908377215173) (lf 125908377215173))) (node (node (lf 1187977) (lf 48934106505241) (lf 1015813) (lf 1187977)) (node (lf 125906229436579) (lf 132506789404901) (lf 117659958689846) (lf 125906229436579)) (node (lf 101167352037526) (lf 8389500989) (lf 101167352037526) (lf 101167352037526)) (node (lf 1646665) (lf 3277119) (lf 1646665) (lf 1646665))) (node (node (lf 117110136316053) (lf 977398781112287384) (lf 786439) (lf 117110136316053)) (node (lf 89464347826477860678582308) (lf 68726792429645) (lf 125357748158536) (lf 89464347826477860678582308)) (node (lf 136901614280873) (lf 8389402689) (lf 136901614280873) (lf 136901614280873)) (node (lf 5436465223) (lf 3539287) (lf 5436465223) (lf 5436465223))))) (node (node (node (node (lf 1204357) (lf 14966972615) (lf 3457381) (lf 1204357)) (node (lf 47830433718291) (lf 68725718605909) (lf 16107233392) (lf 47830433718291)) (node (lf 8560118009301034107016) (lf 16175177901) (lf 14227816532) (lf 8560118009301034107016)) (node (lf 11584834534455804051498) (lf 3219847) (lf 11584834534455804051498) (lf 11584834534455804051498))) (node (node (lf 319495) (lf 6107586627) (lf 3449251) (lf 319495)) (node (lf 87421711769747) (lf 6913024067) (lf 786449) (lf 87421711769747)) (node (lf 16040583343) (lf 1974385) (lf 16643981408) (lf 16040583343)) (node (lf 35738356260913) (lf 3375385) (lf 35738356260913) (lf 35738356260913))) (node (node (lf 385041) (lf 122060287959190) (lf 13422862408) (lf 385041)) (node (lf 2617548835) (lf 131407143297191) (lf 10201579544) (lf 2617548835)) (node (lf 11363446580124630417428) (lf 7986798679) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 47833655337027) (lf 3473717) (lf 47833655337027) (lf 47833655337027))) (node (node (lf 84672462880915) (lf 48933972287513) (lf 1105937) (lf 84672462880915)) (node (lf 8412526040113556504708) (lf 136904835915945) (lf 786490) (lf 8412526040113556504708)) (node (lf 35737953558553) (lf 8523849793) (lf 35737953558553) (lf 35737953558553)) (node (lf 119310502125765) (lf 3539273) (lf 119310502125765) (lf 119310502125765)))) (node (node (node (lf 1335431) (lf 53331750395977) (lf 3408231) (lf 1335431)) (node (lf 6715326495144419672198) (lf 53332555767837) (lf 1032199) (lf 6715326495144419672198)) (node (lf 11611234469) (lf 132507057823917) (lf 14362034262) (lf 11611234469)) (node (lf 68723570860085) (lf 3514795) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 1630343) (lf 12544182333624451366932) (lf 3416479) (lf 1630343)) (node (lf 12684861589) (lf 59930162520101) (lf 16107044881) (lf 12684861589)) (node (lf 132504104607913) (lf 1085498367919390896) (lf 15301836900) (lf 132504104607913)) (node (lf 13624729795) (lf 3244315) (lf 13624729795) (lf 13624729795))) (node (node (lf 1433735) (lf 53332287348821) (lf 786437) (lf 1433735)) (node (lf 11476967587) (lf 1908841) (lf 126455112319016) (lf 11476967587)) (node (lf 103366442524820) (lf 8120901689) (lf 103366442524820) (lf 103366442524820)) (node (lf 56630687899719) (lf 3408183) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 29139004497941) (lf 136903762043093) (lf 12214919222) (lf 29139004497941)) (node (lf 56628003282983) (lf 136904835899561) (lf 131954281152576) (lf 56628003282983)) (node (lf 31339638497305) (lf 8523751489) (lf 31339638497305) (lf 31339638497305)) (node (lf 113263389532354) (lf 3473749) (lf 113263389532354) (lf 113263389532354)))) (node (node (node (lf 1597603) (lf 941365585509941392) (lf 3244397) (lf 1597603)) (node (lf 84628054252196339615170568) (lf 69825364451415) (lf 11274616849) (lf 84628054252196339615170568)) (node (lf 3288719399) (lf 62129856897071) (lf 14362329174) (lf 3288719399)) (node (lf 106115557138605) (lf 3195149) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 237585) (lf 120960776315028) (lf 139269) (lf 237585)) (node (lf 10805829783) (lf 13134568226422339960868) (lf 1032209) (lf 10805829783)) (node (lf 3557187619) (lf 811091) (lf 16107143280) (lf 3557187619)) (node (lf 55531042054213) (lf 3457321) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 927837191354318982) (lf 66526963769431) (lf 15436128358) (lf 927837191354318982)) (node (lf 55528894308389) (lf 62129454243881) (lf 12080382004) (lf 55528894308389)) (node (lf 93696104703966975552176150) (lf 136904768684216) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 127008023109831) (lf 3391803) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 117108257235091) (lf 136903762026697) (lf 14228185172) (lf 117108257235091)) (node (lf 6715398561535624495238) (lf 130857723052202) (lf 116561655005256) (lf 6715398561535624495238)) (node (lf 136901614297257) (lf 8389599297) (lf 136901614297257) (lf 136901614297257)) (node (lf 14832738501) (lf 3408215) (lf 14832738501) (lf 14832738501)))) (node (node (node (lf 1220741) (lf 5704933395) (lf 3391859) (lf 1220741)) (node (lf 7969822190145161560200) (lf 6510223393) (lf 13422362641) (lf 7969822190145161560200)) (node (lf 11879702695) (lf 16175194319) (lf 1032282) (lf 11879702695)) (node (lf 69823216705591) (lf 3162383) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 1417373) (lf 103367511432038939215151126) (lf 12080685108) (lf 1417373)) (node (lf 53328528793625) (lf 129757741613220) (lf 109961363914776) (lf 53328528793625)) (node (lf 3959840787) (lf 8523817079) (lf 1032316) (lf 3959840787)) (node (lf 125908377247941) (lf 3309873) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 1319057) (lf 53332287332425) (lf 1089660) (lf 1319057)) (node (lf 125906229469349) (lf 136904835916005) (lf 12214599734) (lf 125906229469349)) (node (lf 1515577) (lf 1711436585126035516) (lf 1515577) (lf 1515577)) (node (lf 40136939708425) (lf 3547567) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 117110136348821) (lf 1810525) (lf 1106016) (lf 117110136348821)) (node (lf 89464347826474012186542088) (lf 68726792429613) (lf 126457259802696) (lf 89464347826474012186542088)) (node (lf 136901614280857) (lf 7584096321) (lf 136901614280857) (lf 136901614280857)) (node (lf 7449731143) (lf 3318163) (lf 7449731143) (lf 7449731143))))) (node (node (node (node (lf 1335429) (lf 16040714439) (lf 3506533) (lf 1335429)) (node (lf 47830836387863) (lf 51133398294557) (lf 16644104312) (lf 47830836387863)) (node (lf 1342097980676988962) (lf 15906676941) (lf 14227865684) (lf 1342097980676988962)) (node (lf 11584834534455804051482) (lf 3227907) (lf 11584834534455804051482) (lf 11584834534455804051482))) (node (node (lf 1122439) (lf 1744981) (lf 3187075) (lf 1122439)) (node (lf 4093878293) (lf 6913024035) (lf 1187936) (lf 4093878293)) (node (lf 1450033) (lf 1085498367919587536) (lf 1015904) (lf 1450033)) (node (lf 106115691421873) (lf 3408153) (lf 106115691421873) (lf 106115691421873))) (node (node (lf 647185) (lf 118761685827734) (lf 14228168788) (lf 647185)) (node (lf 2885984291) (lf 130857454854342) (lf 109962437656616) (lf 2885984291)) (node (lf 11363464594523139899412) (lf 7986798647) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 56629748359235) (lf 3506485) (lf 56629748359235) (lf 56629748359235))) (node (node (lf 1220629) (lf 53332287234073) (lf 10201653272) (lf 1220629)) (node (lf 1368103) (lf 136905372803301) (lf 1015866) (lf 1368103)) (node (lf 31339772715033) (lf 8523817057) (lf 31339772715033) (lf 31339772715033)) (node (lf 128106595147973) (lf 3178833) (lf 128106595147973) (lf 128106595147973)))) (node (node (node (lf 1597575) (lf 62128917192777) (lf 3457383) (lf 1597575)) (node (lf 7895918115861830975622) (lf 53332690034775) (lf 1106046) (lf 7895918115861830975622)) (node (lf 12684992677) (lf 1957999) (lf 14362083414) (lf 12684992677)) (node (lf 68723839311925) (lf 3547567) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 40134926082057) (lf 12544200349672429617172) (lf 3441021) (lf 40134926082057)) (node (lf 14832345237) (lf 13134568226422340206660) (lf 16643981329) (lf 14832345237)) (node (lf 7084346957107568115856) (lf 1085498367650955440) (lf 15301853284) (lf 7084346957107568115856)) (node (lf 1613893) (lf 3227941) (lf 1613893) (lf 1613893))) (node (node (lf 1695879) (lf 48934106603593) (lf 1089632) (lf 1695879)) (node (lf 1351717) (lf 62129454243941) (lf 11275305000) (lf 1351717)) (node (lf 101167217803412) (lf 16712007896) (lf 101167217803412) (lf 101167217803412)) (node (lf 56630687948871) (lf 3473719) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 46731190542357) (lf 119311441764505) (lf 1105978) (lf 46731190542357)) (node (lf 56628540153895) (lf 136905372803273) (lf 136352327729216) (lf 56628540153895)) (node (lf 106115288719541) (lf 8523620417) (lf 106115288719541) (lf 106115288719541)) (node (lf 7315529805) (lf 3490133) (lf 7315529805) (lf 7315529805)))) (node (node (node (lf 873787397950718084) (lf 5839167571) (lf 3285391) (lf 873787397950718084)) (node (lf 84628054252200188107210760) (lf 69825364418591) (lf 12080783412) (lf 84628054252200188107210760)) (node (lf 7449485359) (lf 69826438291535) (lf 786522) (lf 7449485359)) (node (lf 106115557138589) (lf 3244301) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 368657) (lf 118761551593620) (lf 1089553) (lf 368657)) (node (lf 12819095703) (lf 129757943210180) (lf 1187966) (lf 12819095703)) (node (lf 3557187603) (lf 811059) (lf 16107159664) (lf 3557187603)) (node (lf 55531042086981) (lf 3506473) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 401425) (lf 53332287348761) (lf 16107217008) (lf 401425)) (node (lf 55528894341157) (lf 57731273269289) (lf 12080611380) (lf 55528894341157)) (node (lf 104465954168998) (lf 136904768684216) (lf 104465954168998) (lf 104465954168998)) (node (lf 7896134315035445444742) (lf 3178813) (lf 7896134315035445444742) (lf 7896134315035445444742))) (node (node (lf 99516339626131) (lf 136903762026649) (lf 14362402902) (lf 99516339626131)) (node (lf 8486285992611741450374) (lf 1941613) (lf 117661166649416) (lf 8486285992611741450374)) (node (lf 136901614297241) (lf 8389533793) (lf 136901614297241) (lf 136901614297241)) (node (lf 15906480325) (lf 3473751) (lf 15906480325) (lf 15906480325)))) (node (node (node (lf 1351813) (lf 6107619411) (lf 3506547) (lf 1351813)) (node (lf 50031738724379) (lf 6913040483) (lf 14227767313) (lf 50031738724379)) (node (lf 16040468655) (lf 132507192058063) (lf 15301640288) (lf 16040468655)) (node (lf 96114251527134608856825886) (lf 3211535) (lf 96114251527134608856825886) (lf 96114251527134608856825886))) (node (node (lf 1679533) (lf 103367511405016791359471638) (lf 12214902838) (lf 1679533)) (node (lf 35736342732825) (lf 108203214782563847118798918) (lf 116558433779736) (lf 35736342732825)) (node (lf 1482805) (lf 8523800679) (lf 1482805) (lf 1482805)) (node (lf 7822338331541218279556) (lf 3375413) (lf 7822338331541218279556) (lf 7822338331541218279556))) (node (node (lf 1450129) (lf 66526963769429) (lf 1032197) (lf 1450129)) (node (lf 125906229502117) (lf 128108608659657) (lf 126456051843126) (lf 125906229502117)) (node (lf 35737953558581) (lf 8523849849) (lf 35737953558581) (lf 35737953558581)) (node (lf 99135754527523827993837576) (lf 3375433) (lf 99135754527523827993837576) (lf 99135754527523827993837576))) (node (node (lf 6641530511650192507012) (lf 53332555817045) (lf 15301927012) (lf 6641530511650192507012)) (node (lf 89464347826477860678582280) (lf 13429734148748914294828) (lf 13422788680) (lf 89464347826477860678582280)) (node (lf 136902151184553) (lf 3162371) (lf 136902151184553) (lf 136902151184553)) (node (lf 14027448519) (lf 3514795) (lf 14027448519) (lf 14027448519))))) (node (node (node (node (lf 1597573) (lf 1712209) (lf 3539301) (lf 1597573)) (node (lf 47832447000599) (lf 53332555767885) (lf 1015815) (lf 47832447000599)) (node (lf 4094042157) (lf 15906676909) (lf 14228095060) (lf 4094042157)) (node (lf 11584825526706189451290) (lf 3416479) (lf 11584825526706189451290) (lf 11584825526706189451290))) (node (node (lf 1237127) (lf 12544200349672429731908) (lf 3219847) (lf 1237127)) (node (lf 10805813397) (lf 1876069) (lf 15301640209) (lf 10805813397)) (node (lf 91882494649641645491191824) (lf 1085498367919587504) (lf 1032288) (lf 91882494649641645491191824)) (node (lf 869298094524989600) (lf 3490073) (lf 869298094524989600) (lf 869298094524989600))) (node (node (lf 9961593105864873607174) (lf 122060220711062) (lf 14362386518) (lf 9961593105864873607174)) (node (lf 3422871587) (lf 130857454854310) (lf 11275075624) (lf 3422871587)) (node (lf 11363464596172608667668) (lf 7986667575) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 47834058006599) (lf 3522869) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 29138736029715) (lf 66526426767385) (lf 11275395112) (lf 29138736029715)) (node (lf 25841275035683) (lf 132506789388489) (lf 1032250) (lf 25841275035683)) (node (lf 35737953542185) (lf 8523817025) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311039013061) (lf 3375445) (lf 119311039013061) (lf 119311039013061)))) (node (node (node (lf 1335443) (lf 101553901350691461298487312) (lf 3506535) (lf 1335443)) (node (lf 7896026205551422750854) (lf 69825498701915) (lf 10200743953) (lf 7896026205551422750854)) (node (lf 15906218149) (lf 69826572574823) (lf 126458199326806) (lf 15906218149)) (node (lf 68723570810909) (lf 3383707) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 7379382255801213173892) (lf 121510599237781) (lf 3383707) (lf 7379382255801213173892)) (node (lf 2214846491) (lf 13134568226422340206628) (lf 1015825) (lf 2214846491)) (node (lf 3691421747) (lf 1085497268139327664) (lf 15436054630) (lf 3691421747)) (node (lf 55530236715075) (lf 3375401) (lf 55530236715075) (lf 55530236715075))) (node (node (lf 1433759) (lf 48934106603545) (lf 15301910628) (lf 1433759)) (node (lf 55528088969251) (lf 57731273498697) (lf 11275321384) (lf 55528088969251)) (node (lf 93696104730989123407855654) (lf 16712007864) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 127008023060679) (lf 3506487) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 46732801155093) (lf 136903762043081) (lf 12886007872) (lf 46732801155093)) (node (lf 56628540137507) (lf 136905372803241) (lf 12885917760) (lf 56628540137507)) (node (lf 136901614297269) (lf 8389599345) (lf 136901614297269) (lf 136901614297269)) (node (lf 14027432133) (lf 3539285) (lf 14027432133) (lf 14027432133)))) (node (node (node (lf 303109) (lf 6107603027) (lf 3482023) (lf 303109)) (node (lf 84628054252200188107194376) (lf 6510338129) (lf 12215001142) (lf 84628054252200188107194376)) (node (lf 4228243499) (lf 69826438291503) (lf 16643981402) (lf 4228243499)) (node (lf 35738356244535) (lf 3260685) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 630801) (lf 1761367) (lf 10201636888) (lf 630801)) (node (lf 14966579351) (lf 129757943210148) (lf 98966247473176) (lf 14966579351)) (node (lf 3959873587) (lf 679987) (lf 16644014200) (lf 3959873587)) (node (lf 125908377182403) (lf 3522857) (lf 125908377182403) (lf 125908377182403))) (node (node (lf 663569) (lf 66526426882121) (lf 16644087928) (lf 663569)) (node (lf 88253503491431971867082756) (lf 57731139051561) (lf 12080627764) (lf 88253503491431971867082756)) (node (lf 104465954168982) (lf 136904768684216) (lf 104465954168982) (lf 104465954168982)) (node (lf 8486430125394151096454) (lf 3277117) (lf 8486430125394151096454) (lf 8486430125394151096454))) (node (node (lf 117110136283283) (lf 136903761928345) (lf 1106010) (lf 117110136283283)) (node (lf 1384489) (lf 68727060930661) (lf 13422559304) (lf 1384489)) (node (lf 136902151184565) (lf 8389533761) (lf 136902151184565) (lf 136902151184565)) (node (lf 8707854109071898132676) (lf 3490135) (lf 8707854109071898132676) (lf 8707854109071898132676)))) (node (node (node (lf 1613957) (lf 5839151171) (lf 3539315) (lf 1613957)) (node (lf 50031738707987) (lf 6778806339) (lf 737297) (lf 50031738707987)) (node (lf 12819226791) (lf 132507192058031) (lf 15435874400) (lf 12819226791)) (node (lf 106115691372719) (lf 3244303) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 918828892453732484) (lf 103367511432038939215052822) (lf 1089594) (lf 918828892453732484)) (node (lf 53330676293657) (lf 108203214782563847118798886) (lf 10201333784) (lf 53330676293657)) (node (lf 11363464596172608782372) (lf 8523800663) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 8412634141899923931268) (lf 3391797) (lf 8412634141899923931268) (lf 8412634141899923931268))) (node (node (lf 1712273) (lf 53332287332377) (lf 1089662) (lf 1712273)) (node (lf 6641602578041397330052) (lf 136905372803303) (lf 12214829110) (lf 6641602578041397330052)) (node (lf 31339772813353) (lf 8523849841) (lf 31339772813353) (lf 31339772813353)) (node (lf 99135754527527676485877768) (lf 3457353) (lf 99135754527527676485877768) (lf 99135754527527676485877768))) (node (node (lf 7822122132367603810436) (lf 68725987057755) (lf 15435874311) (lf 7822122132367603810436)) (node (lf 89464347826477860678565896) (lf 16175177957) (lf 13422805064) (lf 89464347826477860678565896)) (node (lf 136902151184537) (lf 3187075) (lf 136902151184537) (lf 136902151184537)) (node (lf 16040730831) (lf 3375461) (lf 16040730831) (lf 16040730831))))))
set_option maxRecDepth 524288 in
private def p1866859 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9bc22943d982fe0f6223bc2e5069d11d60068009005111c617f847088e700b40f0447185b20ada159c0d3056511be037856306fd086610c821b06f90dfe12f837e870712a423f838288db034c20083bf056216ac0a1422384460e52235c0eb01d20e02234c2b9056a043c06f41ef83de017a233c4670a0a093427b446784960944279435782fe0d5a232c19b02a1118e10280c088b70b6c162445784ea05d60ba8350813f027c29e445584ea111a229c2e10699113e250800d0012002c029444982620e52223c17f06a1111622284470a2a0a4c2864447851e0a4428544458a4e144c146851a888704dc0a7444180f606540a5443f810e08fa21ec02b004e091221dc2590b4110e6106802d03bd016629684cf0a62138414e83450b2d00c602c8030815b08d4056823084a7106c12984248217003c21c40cb8196042a21cc077086f05340a5810d01c110d6170835288630ba41a9410b8216037a157c0d1055d10be16885b6885709342cd401588aa0052212c447085d108e222842a88431104212441f887a108a20ec45b0841106e226841e8833115c20e441588be106a1fec44308310fee21d841487ef10dc1fe43db88a60fea1e9c44f07ed0ee621c83da875b10fc1e9405388920ee2012c4350759006600c8024804310c40104031803200c2017c019005d003600680528017002c02940098012014a00ac483002910be23a8014885711cc00a442588de0052211c46b002910862448014883f11ec00a441d890a005220dc48d002910662388014882b11a400a43fd88ca00521fdc48100290fde23e801487b7119c00a43d388da00521dcc47700290eb623180148097012c00a404980920052015c02b002900a60148014804b009400a402180420052026c04d0029009e013801483e310540f84001884200021d4c42107590e5e21283b8872b10ac20d438588560f4a107c42f041d0ce61ed83a886230ff41fb430f883e0ce2109c41d0671083e20c833880730e5401c41f1872e00e2000c38500010676187819c83af0b3c0f841d5868e17020dfc181062104b616685c6824f0b442d4405580aa049a06bc01701ad015e02b820e824700ac2bf40c18056075203ec02b03ad00c6012803080bf017c109401b803601f203fc01b00fd017602e812c805f0094017405b80b6030207ac02b0245022e013808a811b009c04640f3805203ca047c027011d038e01480f4803f007c0df401d803a038a070c01d01c1037e00e80de878305f42e441ff864e07fc197430b82fa0c2a1cdc42307810c0e17f832686030c04181803e808f0e6c023439980720fec1cc45038526087411c427f84fe140a1d0c50906270d84282431185e209dc1a9419d86220c4c02383a103391726177834e86170bac1a7430986160c222e3c29d067a0c3c15f45c581e205522e1c1370336061226cc4d906820d1c28944d989b20cfc270450f8a620cfc28745c1810e096411e45bf849616722dec14d029202ac03f41bd837a007c15c41f1853a07c22ddc2ef0ad1106e20d83388b3f096c10b859e8b7309bc2b9423384d608ca2dbc0d30b6e16a21d8c3b101f50e6e212839a8b6f157409f45a38672168c11c45b5826204fa201c22708060ac22d9c12f07390f461ed83d08b6310341fa439f873e011a186c30d065516be03c809a8b5b0d8425245ab80ca06b411a45a981a60aba2d3c06f028516961fb83fd079d168e1f9842b0835166e1a18215039606cc11c838f044d161e2c3859a8b430d1c043823a877b0ef40a0459f8366089a2cec215044d0ef61f883bc8b37085411441a783960b020b6c16d034d16660d781c303b9165e07682c08b2b0b7c1a743838706011a2c9c06b02810e461c8803886ff01bc114437d86fe0df22c8c1cb047107c60d982ad0806089a0f7c1f103de0ad218ec1d306390cb618f832c8b1f13fc16b852c89f705ac01680968997144c1358508898b131427d82d70995131616782d1098916361368244882f0c6416243df882e0f7a18ec31d0589162e17a82b48b1305ec1a74587871e08e21f8c42f07e116160bd83508b0705ec1ecc27106a10e861d0841507b1160617f82b68aff06a40eb4309861200fa1dbc0fb071b0e341db457d84920d322bdc29d05810ec620083b08af3073c16243d587aa06422bbc17706a10efe21583be8aeb05dc2b74401885610021d7c3c9075d0e9e1fe83a68ae70bb41a6457182de055a1d9c3c301f60e261c483b2885310ac214456f84d60d422b6c26b069915ae16d83528ad305e41a7456782e60d3a1e3c38d078d04060be812b02010fb6115838b87160fb22b2c22b0807100c20b83ea8ac7050c2b0c3ed07fa0f121f4c42b07d1157e0bc83528abb14fc1e1455b82e20d3a2acc319058d155e0b883508aab0b6c1a643e187160f822a9c27306991546137834c8a9f05dc1a7426984d209122a6c16f02b1152e16f834c8a9304c40c5813e8a8f0ef4204c42f081115160d982b0855f0a74157424384d6090a2a1c2b9056e07d4185803e837b0ae415b81f50379048e102812300a5150625f806f09a5103620b840c8a7f0e24201439d810e05421c9c0ed029d0e3e1c783f0870f0e1c1f48228871f0e3c1f34383873a00e41c1839286fb0df4000453d800200e41be842507210f2621783c8884f06cc27b43818002011c1c084270739) (ReplayFast.packedGroup 6 0x14941dec36d09dd01d61b1836109d1018e03a8062844308840ac43b98a760cf4297431583520302180c30106290ec60048014871b096c286436b867614ec29983690a490d9e29d853306d613ba1aec35d09c20d14298435d867a0d0426e428b86ba0a2a0d3c3050a2614c40d384fe84ff09fc2694305860a0e34289435d86ba0ec429b435d86ba0d942924247848e0d9a145c28b0a710ec61b08522814b14ac24384af0a5e133426f84d5025e02921d4c53b052314441488524871b0cf4287433b867614d41b9c3610a410cee1af832986ea149a18ac53506c613aa184c5130a4e162c28443058686143a180c37706ea13a2160c1c1039608fc298416781a6059c07d428780160a1a123c37309da0d8c29c413b8276083a0e4c089048d027e03c81c8813b027404f401b846a02b400d429986760a2e29d83710a4d0a1e004800d082902f605e829883fb0ea401c41d384360ca2070c1d103a6002401540d5801a0024005842480af077402b81e080ff150c03f803b01c102460fe80c0800b0e3c04385a7077a0a241458287012203540024195832a064c01f424184d6090215cc2730ae50a361638463059109b618a830480170c540054009862a0022006c3150019086e18a830884130c5418041fb862a14f2017c315005d00fe18a803e83eb08741468306839309b411a41a38152124206dc315001a086a055c31501b612a415c81f50155050e18a800d077103d618a8159059203d4163411580c2022a083c3b1022d02c60e4820903bd02960af80ed068a0b4414e80d305620ffc203840907920e341e382bd0582053c0a9811501f204fc0a181fb0162041c0d180a5008e0f5224ac3150016002400683ac86cf0d9c29b447582fa0d42100c0ed05aa0b020f5c17d0ac906ae10081ab03d511ae008808c872f0e5c1c8427f86c2135a001c3150012000a0b4c27f0a0a0a0c28a409180de05a4048441d862a002c0068009083903d605a80f48243048417bc31508e9067617b819c81a305ac06843bd825e0ef208cc1610b35001e16b800681a30b5c08c4017802e0342011c02308d511460988494877b05841de438388a20e0a11dc33f047515fe1a0857e8b370d1c2d941c784a2071a21fc347087d0abe16882ae88bf0cfc22f43db862a002c004800d07b5108618a800b001200342104475801611d22cbc33907dd164e144846e8b170a242df43b3805a0ecc2d345678a86088400780c68ac30b942a7414180de05840a0415d83320572208c591082112d600780c90a8512c60b7834e894b04bc0a94315862a12d21d7c153075e03ea24bc27308a50c562d684b0857b0a7415f4293843a0a4c183429585b60d3a11fc2df082d08ee0428295047508e60d6858a844305340308542833b0d140ce415782be10ba0a4c1c1082d04461778566818f05640638156815705340a480ab022200fa10fc40907e20af411c823f062a0ccc10f82210ac10af620483f1057908c61358230883f125c0058009001a107a1b3c37309de0d9c29d437386ba0dcc278449180f2052a244c2ab09490fde248800b001a00241fb415d825e05740a7400380061222182c003060911d600184748097000c025404980060122013c003004d0136001804c8053000c014443d800610f2015c00300550c2600183088603000c1804543800616f229ec0030a8500fe001803e833b057c0ce411581d6045415f40d181a2033c29e41f980de07e22b2c2ef06a907e616b81b30aca001a0c7c02d03f1051e0c7806b028d117e10e845e800f034c00383350a8906be0d7829f0561117e149823a812302fc04841f9838a077208fc21d051a08ea063c11f01c5030e06380c3027d015e0fc8056889b093c2d043d7842e0a0c11441f18166023a0c8c2e306a50466037811883130bb41aa400781a60b5c0c44005832207c41eb400380060014003841d08be0d84226459187a2054a24ac21700de12522bfc199029d15e61f483950552089a186c2c9063e03ca07ec29d01da0d1422183cb079a10041c483df081a0ab407e81e1057e0bd40928207061904660698119028506260d9854502860ccc0c4456383020d42190c2c9064203ca1dec215049e01bc1de85a0873b0d1c1ce456185820214235450b85ee00521c7c24b042a16841c7837e860f0d0c2c84305860e0c1401f423d868608f427dc5b105810c3e1e8830e859b085c13e837e833b04bc166829d024e10bc07683ff031a10241e482bf02a6053c058819c8953036c15b44a5866a04fa20dc4a50016002420d42a1854204cc1ca44a182de055224ac18b050605042b082288387087c0e1823c891b019c09a81408913002c006802681bf04a406f4485848a080c0914483845612061c5821283cb07940d4801e8313158411540718262062403842bd857a0ccc11c443184ee10c223fc215047110d613b8434828b09cc0a2446585fe0ad216ec2dd0af1106609881890b25071e10481c703bd0abe17d82ae87f704dc23243c3892a0024006800b07f509fe144827e822f0a7416882b0820b045c08243b980160ee210dc00b083106e6172855a828b06e4118407180e20512034c21b00d208a214cc06d012d04661e283a707160f0c1ef853f00de097c01681b3023213ec14c81e088fb0854289417584e205d208cc1b305ae089c1998544822b045408c80f888f7)) (q (ReplayFast.packedGroup 6 0x5616f8018801b05bc0a54003850e000c06d83650835002e19a8133026a0004011839f062e0afa004c27d042e11ba001c00d0016002400181210029000e001836c803305fc1a7400385ee00340058009003204040a18025083e000c01383c302ee165408d82cb05da0b941fe83d300a603542c180210739014e1ed82cb01da0a1c1a08003001a002c00481cb0af6103c188829300a5046e17b800d0016002400c8101004e153c1e1410185de0402079c0ed02be04bc04382d301bf16942524027804a107c14380030016003400483ad0336009c010845501aa0fdc08c8087079e0c4422f805280570b942c040278016003400483ad005608fc005800d0012108c012841f050e066c0a1815f025e04f41a083db01da113c0a782170796112414e821905ca0bfc1a682b701be079a012c00d001600241b68171004d0086135843c80070db407983f700420ec4004800b001a0924001843d01aa13d401283fc81e70024005800d049210f406a82550835008601083fd049200340058009087a0354012c25108350086191811b000603cc124800d0016002420882f108a60f4c0a183db083a0d7c0d48003049200340058009004a00842bb81710786107c0ab819c83530ddc2104121850e0da420d411b800609241a840f380160034004842301e60354125841a81e7000c124800d001600241a8841b01e6097c00a83f706f605fc21040f38006106c12d85b907f9000e06d800b001a0024015800301e60ff412b826104ce108c2c683f681e7036c005800d001200ac001841b04a60974134842281c308d40f9823281b31424144853a81830c8422d40b985c605ca055c53b051e146203fc2df0961018621b806100fd028e1e4853a8123141421381ff044d022616f854f0719018e28682150a09017618c8326807713f40d9852a805300a406c8470805300a416f8569096200ec0d4846480530b7c055802909620d3401d805d04e6018a02ec09101820174079820480c70b7c05584b100760d342c4802904f2078c232405d82360cb201dc30d058900a616f8029063a028c01d80090242046c181403b85be0c74055803b0a9e013c044805d0172018c16e81ef03a5028e16f8029058e0b2418f80e10112018c10d824280c7028c031424385be073c18e80ab0076153c0f783248393165c04b40b981120b0c07981c9017215c2091c2ef0abd014603e812300a2045200dc01b022901f613584850485006e02880b702460902008c23500360184008824300fa091208fc087068e095408f407384ea01ca0fac1f50a350b8e1ee83f103e9065e0cb84e0845705a428c852504fa141a0ffc44d09ee098c25f40f185c603c2032c0650455068e1c6809b82ee110203dc07b02f609d40d1809a83cf0ad40ff832f03ce07ba279c2170a351316171834c88cf1424233852c876300341d842c585b20b12213c505084e1472039c073046910e613a856285e309cc178441185d2154a169c0f503960ccc0ea417384aa0b4c21c40f583960d0c0768165010e104410040f181e205cc07a85c480ff01fc21b443582f610d2175c2eb069d06660c284c4823b13bc0cc84de8237047408d82c6899314941258510805300a401582c8898b142427f84d7099e130c0fc852c840b0b1c10282c8892b131427c84c90a51043e087801c88d3004c23443fb805e040a0a0c12f02810e761fd849507fa107c143814307ee0f6c1ce8218897b06e41b544bb82c2169a1b6c42108360db41434325865e0c9408e805c89030cdc0fc444d889a13cc12f84ba889b096c13284bc8863086c15a4027804e00a40ac433989020dfa002c12f042a11341f983f9077e0ce400242eb82fe09e20fdc17f086105e610a8586807700ec06e81fa81570bac0bc80aa8873072c21c446585ca1192280c1ad08c9065e2d085a5032d109609b84250b410bc6178834c89eb05fc13b818887f7002400683fa87fb0024006800b07f90fee0058422800b092c00240eb867a03aa002c1610009087e1a1821e876705ac1d9410785a2041a0c7c2d5031d0d7e006835e81d70b4407541f984c607e2100c345040107d612881f4815f0d041fd40a1815e02821a9c27106a512e625c852c80bf0cbc0ff805e89db0de429344eb8ab6137a0cbc13702c6065a0fcc16b03f102a60548526821b043401f44a9853a06cc25444dd831609fa264c2d5099107861ef81e08973135c27f84cf01a2130a254c481044d11f60af816b0971038e07184a08763002c1d841f183e210da233c1b309fd0866004821880cb0334032814c88c70d8428f410b80f205ec13a810a884b0c44109439d836603f21bec3610a3903f6016819b02ca03f2045c0110115054e043816502a5065e0cb839c86bf0024005850b07a5055e09b818b02ad0866005800d07a502a61af8520814f029c054814a8277086409d837c8837003420d42bd89c604c426941438012050a075c0eb062e0af220ac0670045060e0c5813103050cae27e81cb0a210846108832a81b7002406d42578016003400480d504ae0ff21c6c3d50a76149c1bc84f08407105426641fd88ce13d41c68500830f0fa42ce407d840601f20c2c47d0a1104160c381050309035e0fe80d683e30184013410b8136042c0f88098882b034c26a440785ca0bb400f43678a0e0854288430186020d9a1eac0750793) (ReplayFast.packedGroup 6 0x3c25a8060801b05dc0d0801508d6003200ac17702b2031c25a800f84e615da001c4cf09fe006400a84c3008e135c1c68177004e14b42c7804b0a620a740a9800307ba10240d380e50a9a128405a81a1001b003c0f84003808e135c26784ff003200541c680270b1e130c025853102a6149c0bb8051013614b414e8513039600b4128817303be077429a8207035a01642ad819500060684104831b02520134006803f045e07a40fb40518a5a14c414e84ff0a260944284818508ce014403283f2809705dc2ca836a804f05dc26184ff0a4e012c16d856b004e09e2025c5130a620b540a981b90a6a02e428d40278346009a023c4cf09fe0054261802d0a4e00642898251027a05ac0238509030a0664037804b09e202fc06c811680970614284851309fe149c29d807b07ce0fc406d8050808f14ec023813d099e13fc00a84c3005a149c00c851304a201541f0836b05820b9417f802b08ca032c0d681bb03ba0b5429883190096105a02ac3c506d6011c2678015098605ac01580cd0a920472023c4cf002a130c0b584ff005a12cc22e848b0a5a163c069853b06d60c8c0238405076a0f140d780ff01f6051c0728055024e06ac298405582260be417d803907320eec02a818d091a030c000404789fe006428984cf002a130c296858f01a60dac160853b005a149c12883a707c20c440e3859903be077403c82a905f6149c27f820b0a7605ac016851304a212cc22e848b071a0a6c14b8359012e025421f806700d6021427080390722156c000804705be04cc073813f0a8e069a03cc4ff099e0054261802d0a4e006428982510b1e0f84296836b0582077c188853b02d604f414b838d087e13842ad82df0a62047408d84dd085d01662a5855702a614c200ac015004711541c640158032008c26c852709fe144c128850906d6023c1c6801505ca036c29881cb088a14040c340158a76144c27f80150a4d008e1c6801908ae0dac28984ff0a4e06e429d801580460f9c1f8801500a307d4298401980320f641c6401980a2142427f84c30a4e099429d808f00b2138400c813d025e01bc071833b05ca04740a0818b078a0e6c1c5842d045a08e41ad401980b20e3426b836b02ee165400c811c80b301441c68059097a119a02cc38d02e20144047853b0a12149c27f84c304ca133c19d81b90a5a163c02c848101a1016628484d70b2a14c42b380bb03910146028814d0719014613584c309fe133c270816500a2022c0e080b70a6203b402c80ad00f20b942184079899e14c416a802d0a4e099429a820d00f2077c15d83e3019a0eda05bc05104d6155202cc051037606dc135805906d5022e028836b04d6091412080b7022a08d40dd808b00b3101c1a6405184d601640288241048a02dc08a80e080a3016429380510a760dd429a838d021f09ac2a585750021014613581f3046601442a5836a80b3016400fc26b0482091405b801e80b30dac0e084cf0b1e14b4270826b03a2135c2a5853100b2043c20541d18aea0e320e4c0cd053a100a0a9c4e10a2609640a9833301eb0cdc07a41538a26138404381cb01da075411e83f9066a0f440a94083810a020c1c0412189860954090418788fe061c1f941538a26138426c815280cb10041f480650561069610e843a80270b6c00941418316050200fc1150116007c11a414f853a06cc1f6814e833f11f425b816509a106562898531059612842b880e50102050c11e419388ae052c177803082db0cfc2814129832a06941084003833e0684001404d832604a4026816c83570b7c2ac41a9875e03942ac40b582de05542a680b508d5067605a800e83230334015414d84d6155a0a5c27506ad047627384e306c21392079c29d01e5045e0e48228821b1494106853280170cc400540fd859e03f205ec06d0179042e1a3842481e70d0c0a540b385ae045a029c053048d02361a2839280ef0d14079402580ee0092007c00f0119027e08e853a813311340ff8504811f0364293407b85120dfa03cc2ff06d501ce13a834c806301e40bd803100f601cc2c1810b03761244086814c80e702640bd82750b5e02cc039809f011d043e097829d02be0b4423640c182fe09dc1a8405f8a6a0dcc299401380260744060403d897e058426d401d821e007401e805e830306040c84197898e07e428e41678982141c0b384fc817b02f414283870749059e26a84cd03f214aa0abc4c10a4a0dfc283414f8262084a0a5c1cb09f60c1a06ac19b01a9050e289821d0a35045e1e6840d07120f2c200829d01da0804069816703b6045a090c4e70986065c278411b89ce04c426b40e38a4e12e428440bb89e61422057c08702ca16842d280ae812705ac04a80930176105206ec20505920a3418a846881b70b6c175855481ab04dc1878442814f14541b0851a813309d40bd80790131016e09784ba80a70624180404f82de031c02780b501c50136053805a809706ac17940498546088a013c26d056e0ad406e81bb007d0096024804d0096000a011c4670611001e037826301a6057c09785a70aba001a010c17f06a500661ec84e10a6208dc26180190a12132c2b682b903d615dc1a882e509fe133c26b801102b614b401680ed035a034c083401989c204dc1ae85310a4e097c28d821704fa006426b85b90ac213fc254852c8033097c0b084510a75))) (q (q (ReplayFast.packedGroup 6 0x89c0eb83eb03da0782015c18f038a0f7420482008053002400685070076137c26084fd04c6009c01484d5003613340918300803f00240068507007613f4131802900b2085c295852f059e0a740b1853b0682116400f83950952083c03683cb05020ffc2bf804f01de010a014c53b06820034283806f025e007a013c4df0982006c01384d501120c02013c4df098213f40068507001214ac00384c50999006e23a801a803f003428380090a5614bc14e8059042e120a00dc4fd001214ac00685070aee133400384d4801b0034009c2b906d5003600484fd00520034013836b0026006c051826b021e007c1a64029804e137c004852b002614bc14e83b9001a13042888061099a03d402340278a4a14ec01382490aae0f52013c0130a5e0ee41b5800d09820024295853b08b20e3408885570ab60ae40b884cd04d60b2c27e832b0a220ea4016803f07460f742cc80b100520fd420680eb0af60394074803d004e011426a854d016a07c2014c02b0a75004e004852b00c2133400982d7092e13f2009c53b0026137c1b582df0ab60f52009c36b05be028c2a784d5001214ac069812f001a13040b2853b06820dac16f82b90ada13f4288802d010e06a2006c43908ae1154006807304ea004c018817b00a5004e27784cd09be14bc076853b0682002429584d50602057417680b309f9003622a807305be0c02004c38d00120034014852f00260dac0dc83c10a9e137c266834f02fe00d2014c30b099a015426f82db00b214ec0048511067e0034292854f01b6052c26a80dd033e1304072805080270b941b54009801a0dac172852500c21334024802909aa017c260816b014606e42a584df002609ac09781bd0a0e0334004851880bf0dac02482710a9501261b582e50a4a14ec024827106ae0ef2024c00d09fa0184266852f05aa0dac17284c1014606e42a784df0ada13540768507025e0122006c00d00bd01861b583c10145017e174805f0ab6028a02fc53b00be07ec1e4405f89be144426080a30a4a0ea403082730a0e017c1c784d50ac20daa030c57306d5017e13d81450455017616f805c803708c400d823280b3000c28a83610a3101560b88294809f0594046401b803601f2012c025009e11aa00fc1f303ca007a028c08701be047a026c3610a19012e1b08002809306441d9404785aa011a021c1b30a8a0ab40848042808f072c076808704b205940ea823d07f20cd42c840358a2213f4260807709a9009e01a80270105011601380928017009c01a800a8087009c06b4005804e0012020c035027500fe0138035043d005e01a8027002d00f60ac819d02a900e628c852b09fa130428382170076098c20140378b0605bc2b78566806b121c245836108f100ce0fe822b0a220ea426f8507068e00ec0c34027895e009c259402b8a3205b4288401d88ea0c02001c003071a00661e0836a802b05f409582ef020216ec08180c900390006000828a801f145c1b8851480030004001800f0675000600a8363077e062c19d836109d2000428e80190b6a00ac26382ef0222052c01e402b82d6057c25f845709b5006606680d3006e131a000c33b06c60d84274844b08f200541c283bf03160b940dc8411029615b426d84d909ee12fc28685c30336021c0b08259030604642a48419091a03141e780cd074e0c4401b845f0386131c000802d0756028404a4015871a006421483e9031608ac053835b06c20e8419d84790896085c16f802b054e005419f84170a1a073c1ec80908033029c00c831306c20cec015c21705061474214818b06b60bd41df83e905ca0ad415b81ad019a089c2da824902b60d5200cc01908c5005617c82fb002a0e141df818b02621124150829f055602740828071072d0066098833d053a0e5405382170741005600a849906f2128a00ac015093a006425683bf006a00cc0158548806f07ac177817d025609d413983fa805703341e0849301a600ac253403589560dd4251403388aa0f04247816b092500661b884a2802b10a40c5813100320d6c01c84ad05320dbc24f8217072a00fc2538015094e0a6410b8395095611840228043008200dc2198033006a0fa417382d909360e0c1308049054a01a417e8001082500fe14c83bf0af20d2c2444015807212b4214801903160d6c17a83bf056e0ad406681ad0b6a0d2c00a403980320fa424f821709460dd403d837900be123c24c817f09ea126c2cf8477094d009e1b084a280330a24251401587d2089c10b849e801f0f041c6400d85d21542001c36b0006003400784d7071a0ba42a7400f801a000c293800f09e215cc0dc84f50b7209cc27084c30a2614240478445071d003e276853a801b14ec001800d04e615cc19d400d8a5a003c298829d099e0b4400684d701a6000c29384b308ba122c284851b01b202ec1c6853b06d613d4261816b0b26097c16681350266100c1f583ef036a06c429f83c700020abc0a38038801f0e34001847b00060304267852d001a135c06980030a4e130c0b5836b057214ec28481850236164a006c003001a0b8423d854f0006003417084b1001a000c21a85130a4e11140a18120801b0e34001800d04de15da006c003018205dc2968531053a000c261800d09c2003c13981890a6a0ca429d400f8a26149c12a8185088a042c08e400d82ee000c00684a10ae2) (ReplayFast.packedGroup 5 0xf5c1f383f105da13d425f85a10ab6136a003c38d044a00240b483d9000602a4112800b084e147427b81fd0a1a1114003833f05be05240c3400b871a00240bf847706d5001e112851f02d2001a004c0a9071a00242698177044a026425f84f708960c8c2b085770b2a0f0428e8427092a09e428f84c700b205a414e802d042e024420181d707ce0fac06680cf05f20f7c01b8057031e04741f2835d0081002602c838d067612fc03782250132085c1eb800907de06e41e384db0322016a004c02f097e13dc00a8196800f1434222842a800b028c1b5800d0016022426a800705da141c004852b0a76116427a84c108f614441b385250752006426684eb049e02bc002400b800e0dac176853b001613542a783d48017003428380170992144429280ab0456016410b80090a5614bc14e83b9000e0dac29d813d0036133410182d1080606c400584f507a9002e292850708b213040ab806f06720f9c0bc840907e2073411d800a8037003411585250a0e016410b80090a5614bc14e83b9000e06fc26083390262139200bc01b000e09bc006822b0a4a141c02c8217001214ac297829d07720dac176838d00420d542608171002e0ce200dc00704de13542bb80a2802f04bc26f4007800e005c1b5817500120034283803b09fa14ac29d851105220cfc126822b0856061c29781c1047d005e006850700b2085c003800909fa14ac2608263002e13540b3806f01e20ee4297814f09c9005e003801700fe0daa00bc00702de13f400685070982098c02c8217001200ec295853b0a5e0a7416780650816006c00b822101ca04b42dd8532802f13f4006852f001214ac167829d002d006e27e800d0a5e001c004852b059e05bc14e8567002f03341158038800f005c00382710752003428880090a5613f4283822b006610ac0e0852f047e0daa003c525001214ac27e800d0a0e137c03084cd0982001c26a82d7002e092401d853b00b208ac2cf83eb07be11cc08680890a5e03f42724017802e006c00e81810999007600d84df00120034283803b09fa14ac16b801d003e13bc18082df0ab20394004852b01a6057c097853b0afe0f2c1e6840107120acc07c82f5024a017200fc447002d007600b858509a9006e27e800d0a0e006c12d85248037137c00d84cd003e1354091801c803f00342838059042e0024295852f0a760d0427e812f045612a200dc00d0a0e016410b80090a5614bc14e80170a76137c1a0803b01ee03b42c284d5014a057c06a401789be00240068507007613f429584c104c6006c277809f02c6009c297829d059e016410b801f027200a401680ed020e00ac05e80170502)) (q (ReplayFast.packedGroup 3 0x474001827f06c2000425f83f3002d0036002800704d6152c19d40078692003400a80070692004c282800d04d60e340118557023a00240cd851f067a09ac15e84d3001e076425f801102c201f4040815100360f2a009c0070016003c1c6811d0a0a134c28f850d08aa087400284bf088a000412c83f3060d001e0038004801f0014009800e803b003c00240138026000c00a84f6803700040024019886e00940634017888a0694286401586c20012007c0070741003600185388017016400785188013137c26d836109c1001e025836b000e16e400382ed0afa149c03a822500b2018c222850d000e0bb427a854f0a82) (q (ReplayFast.packedGroup 2 0x15d40018005009a000c1c680010aee09242a782cb003a00142ba844502ee165400781d9032616ec2b080070012006401e80e501e60df2003c00f03960e3400e80010aea05dc2ca8305000615dc1248005088a158408e81370b460d8414e851c80030074005836b071a001c16f855b0012001422a800d001e) (ReplayFast.packedGroup 1 0x145836b071a000400e80050aea002c0018007043a0132003c38d000205dc2ca8003000a118c1c6801d0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1866859 : (runProg 5 (evenMask 217) (s1866859,get4 s1866859 0) p1866859).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h64 h112 h117 h122 h123 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u121 (R u117 Z3136 117) 121) 125)
  have u127 := (R u125 (R u121 (R u117 Z3142 117) 121) 125)
  have u109 := (R u125 (R u121 (R u117 Z3148 117) 121) 125)
  have u93 := (R u125 (R u121 (R u117 Z3149 117) 121) 125)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866859 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1997 71),Z3776,(R (R u1 Z18 1) u5 5)⟩,⟨Z474,Z2334,Z3968,Z474⟩,⟨Z1002,(R u117 Z2782 117),Z4113,Z1002⟩,⟨Z1421,Z3319,Z1421,Z1421⟩⟩,⟨⟨Z88,(R u57 Z2080 57),Z3854,Z88⟩,⟨(R Z602 u5 5),(R u57 Z2497 57),(R Z3998 u109 109),(R Z602 u5 5)⟩,⟨(R u71 Z1155 71),(R u117 Z2845 117),(R Z4143 u112 112),(R u71 Z1155 71)⟩,⟨Z1566,Z3386,Z1566,Z1566⟩⟩,⟨⟨(R u7 Z285 7),(R (R Z2217 u105 105) u123 123),Z3914,(R u7 Z285 7)⟩,⟨(R Z787 u112 112),Z2618,(R Z4030 u126 126),(R Z787 u112 112)⟩,⟨(R Z1292 u58 58),(R u57 Z3012 57),(R Z1292 u58 58),(R Z1292 u58 58)⟩,⟨Z1746,Z3566,Z1746,Z1746⟩⟩,⟨⟨(R u65 Z396 65),Z2237,Z3939,(R u65 Z396 65)⟩,⟨Z894,Z2681,(R Z4076 u127 127),Z894⟩,⟨Z1378,(R u64 Z3267 64),Z1378,Z1378⟩,⟨Z1825,Z3658,Z1825,Z1825⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2016,Z3784,(R u65 Z25 65)⟩,⟨Z513,Z2341,(R Z3976 u126 126),Z513⟩,⟨(R u6 Z1076 6),Z2791,(R Z4122 u127 127),(R u6 Z1076 6)⟩,⟨Z1487,Z3335,Z1487,Z1487⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2140 u58 58),Z3874,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u70 Z673 70),Z2547,Z4003,(R u70 Z673 70)⟩,⟨Z1204,Z2908,Z4147,Z1204⟩,⟨(R u65 Z1670 65),Z3439,(R u65 Z1670 65),(R u65 Z1670 65)⟩⟩,⟨⟨(R u71 Z308 71),Z2223,(R Z3922 u109 109),(R u71 Z308 71)⟩,⟨(R u65 Z821 65),(R (R Z2644 u113 113) u123 123),Z4041,(R u65 Z821 65)⟩,⟨(R (R Z1317 u89 89) u122 122),Z3052,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,⟨Z1752,Z3572,Z1752,Z1752⟩⟩,⟨⟨Z431,Z2251,Z3948,Z431⟩,⟨Z902,Z2687,(R Z4094 u112 112),Z902⟩,⟨Z1387,(R u64 Z3272 64),Z1387,Z1387⟩,⟨(R u117 Z1881 117),Z3708,(R u117 Z1881 117),(R u117 Z1881 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2040,Z3792,(R u65 Z32 65)⟩,⟨Z550,Z2388,Z3980,Z550⟩,⟨(R u70 Z1103 70),Z2812,(R Z4130 u126 126),(R u70 Z1103 70)⟩,⟨Z1505,Z3372,Z1505,Z1505⟩⟩,⟨⟨Z190,(R (R Z2164 u105 105) u122 122),Z3897,Z190⟩,⟨(R u7 Z703 7),(R Z2565 u58 58),(R Z4012 u126 126),(R u7 Z703 7)⟩,⟨(R u57 Z1223 57),(R u57 Z2922 57),(R Z4157 u127 127),(R u57 Z1223 57)⟩,⟨Z1701,Z3509,Z1701,Z1701⟩⟩,⟨⟨(R u71 Z312 71),Z2228,Z3927,(R u71 Z312 71)⟩,⟨Z858,Z2651,Z4048,Z858⟩,⟨Z1345,(R (R (R Z3101 u122 122) u123 123) u128 128),Z1345,Z1345⟩,⟨Z1786,Z3579,Z1786,Z1786⟩⟩,⟨⟨Z440,Z2259,Z3956,Z440⟩,⟨Z933,Z2693,(R Z4101 u127 127),Z933⟩,⟨Z1408,(R u64 Z3276 64),Z1408,Z1408⟩,⟨(R u70 Z1947 70),Z3716,(R u70 Z1947 70),(R u70 Z1947 70)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2072 57),Z3833,(R u70 (R u65 Z62 65) 70)⟩,⟨Z577,Z2450,Z3989,Z577⟩,⟨(R u7 Z1129 7),(R u117 Z2833 117),(R (R Z4138 u109 109) u126 126),(R u7 Z1129 7)⟩,⟨Z1541,Z3378,Z1541,Z1541⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z2191,Z3906,(R u6 (R Z264 u5 5) 6)⟩,⟨(R u71 Z732 71),(R (R Z2591 u113 113) u122 122),Z4017,(R u71 Z732 71)⟩,⟨(R u57 Z1232 57),(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z4166 u127 127),(R u57 Z1232 57)⟩,⟨Z1733,Z3517,Z1733,Z1733⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2232,(R Z3935 u126 126),(R u71 (R u70 Z342 70) 71)⟩,⟨Z880,Z2674,Z4067,Z880⟩,⟨(R (R Z1372 u89 89) u123 123),(R u64 Z3173 64),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,⟨Z1799,Z3610,Z1799,Z1799⟩⟩,⟨⟨Z463,(R Z2271 u112 112),(R Z3963 u112 112),Z463⟩,⟨Z973,Z2770,Z4106,Z973⟩,⟨Z1416,(R u64 Z3280 64),Z1416,Z1416⟩,⟨(R u7 Z1965 7),Z3724,(R u7 Z1965 7),(R u7 Z1965 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z2002 71),Z3780,(R u65 Z21 65)⟩,⟨Z478,Z2335,Z3972,Z478⟩,⟨Z1003,(R u117 Z2783 117),(R Z4114 u109 109),Z1003⟩,⟨(R Z1450 u61 61),Z3320,(R Z1450 u61 61),(R Z1450 u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2081 57),Z3861,(R u7 (R u1 Z100 1) 7)⟩,⟨Z607,(R u57 Z2502 57),(R Z3999 u112 112),Z607⟩,⟨(R u71 Z1156 71),Z2859,(R Z4144 u112 112),(R u71 Z1156 71)⟩,⟨Z1589,Z3432,Z1589,Z1589⟩⟩,⟨⟨(R u7 Z286 7),(R (R Z2219 u105 105) u123 123),Z3916,(R u7 Z286 7)⟩,⟨(R u1 Z795 1),Z2639,(R Z4031 u127 127),(R u1 Z795 1)⟩,⟨(R Z1293 u58 58),(R u57 Z3013 57),(R Z1293 u58 58),(R Z1293 u58 58)⟩,⟨Z1748,Z3568,Z1748,Z1748⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z2238,Z3941,(R (R Z417 u89 89) u105 105)⟩,⟨Z896,Z2682,(R (R Z4082 u93 93) u112 112),Z896⟩,⟨Z1381,(R u64 Z3268 64),Z1381,Z1381⟩,⟨Z1827,Z3660,Z1827,Z1827⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2022,Z3786,(R u65 Z26 65)⟩,⟨Z521,Z2342,(R Z3977 u127 127),Z521⟩,⟨(R u70 Z1089 70),Z2792,(R Z4123 u109 109),(R u70 Z1089 70)⟩,⟨Z1488,Z3337,Z1488,Z1488⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2141 u58 58),Z3875,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z676 70),Z2548,Z4007,(R u70 Z676 70)⟩,⟨Z1207,(R Z2909 u128 128),(R Z4151 u126 126),Z1207⟩,⟨(R u65 Z1679 65),Z3445,(R u65 Z1679 65),(R u65 Z1679 65)⟩⟩,⟨⟨(R u71 Z309 71),Z2224,(R Z3923 u112 112),(R u71 Z309 71)⟩,⟨(R u65 Z824 65),Z2647,Z4042,(R u65 Z824 65)⟩,⟨(R (R Z1318 u89 89) u122 122),(R u64 Z3071 64),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,⟨Z1754,Z3574,Z1754,Z1754⟩⟩,⟨⟨Z433,Z2252,Z3950,Z433⟩,⟨Z905,Z2688,Z4098,Z905⟩,⟨Z1389,(R u64 Z3273 64),Z1389,Z1389⟩,⟨(R (R Z1900 u69 69) u109 109),Z3712,(R (R Z1900 u69 69) u109 109),(R (R Z1900 u69 69) u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z2059 u112 112),Z3813,(R u65 Z33 65)⟩,⟨Z551,Z2394,Z3981,Z551⟩,⟨(R u7 Z1116 7),Z2813,(R Z4131 u127 127),(R u7 Z1116 7)⟩,⟨Z1518,Z3373,Z1518,Z1518⟩⟩,⟨⟨(R u6 Z255 6),(R (R Z2166 u105 105) u122 122),Z3899,(R u6 Z255 6)⟩,⟨(R u71 Z717 71),(R Z2567 u58 58),(R Z4013 u127 127),(R u71 Z717 71)⟩,⟨(R u57 Z1225 57),(R u57 Z2926 57),(R Z4163 u126 126),(R u57 Z1225 57)⟩,⟨Z1707,Z3512,Z1707,Z1707⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2229,Z3928,(R u71 (R Z314 u69 69) 71)⟩,⟨Z860,Z2654,(R Z4055 u112 112),Z860⟩,⟨Z1346,(R (R Z3102 u122 122) u123 123),Z1346,Z1346⟩,⟨Z1789,Z3591,Z1789,Z1789⟩⟩,⟨⟨Z451,Z2263,Z3958,Z451⟩,⟨Z945,(R u117 (R Z2749 u113 113) 117),Z4102,Z945⟩,⟨Z1410,(R u64 Z3277 64),Z1410,Z1410⟩,⟨(R u70 Z1949 70),Z3718,(R u70 Z1949 70),(R u70 Z1949 70)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z2074 57),Z3835,(R u70 (R u65 Z66 65) 70)⟩,⟨Z579,(R u64 Z2455 64),Z3991,Z579⟩,⟨(R u71 Z1142 71),(R u117 Z2835 117),(R (R Z4139 u109 109) u127 127),(R u71 Z1142 71)⟩,⟨Z1547,Z3382,Z1547,Z1547⟩⟩,⟨⟨(R u70 Z277 70),Z2193,Z3908,(R u70 Z277 70)⟩,⟨Z746,(R (R Z2592 u113 113) u122 122),Z4020,Z746⟩,⟨(R u57 Z1235 57),(R u57 Z3000 57),(R (R Z4167 u126 126) u127 127),(R u57 Z1235 57)⟩,⟨Z1736,Z3550,Z1736,Z1736⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2234,(R Z3936 u126 126),(R u71 (R u70 Z343 70) 71)⟩,⟨Z886,Z2675,(R Z4069 u112 112),Z886⟩,⟨Z1375,(R (R Z3183 u58 58) u61 61),Z1375,Z1375⟩,⟨Z1803,Z3620,Z1803,Z1803⟩⟩,⟨⟨Z466,Z2329,(R Z3964 u112 112),Z466⟩,⟨Z975,Z2771,Z4107,Z975⟩,⟨Z1417,(R u64 Z3284 64),Z1417,Z1417⟩,⟨(R u7 Z1977 7),Z3756,(R u7 Z1977 7),(R u7 Z1977 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z2003 71),Z3782,(R u65 Z22 65)⟩,⟨Z481,Z2336,Z3974,Z481⟩,⟨(R (R Z1027 u5 5) u53 53),(R u117 Z2785 117),(R Z4115 u112 112),(R (R Z1027 u5 5) u53 53)⟩,⟨(R Z1451 u61 61),Z3321,(R Z1451 u61 61),(R Z1451 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z2117,Z3866,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z650 6),(R u57 Z2503 57),(R Z4000 u112 112),(R u6 Z650 6)⟩,⟨Z1163,(R Z2906 u128 128),(R (R Z4145 u112 112) u126 126),Z1163⟩,⟨Z1615,Z3433,Z1615,Z1615⟩⟩,⟨⟨(R u7 Z287 7),(R (R Z2220 u105 105) u123 123),Z3918,(R u7 Z287 7)⟩,⟨(R u1 Z798 1),(R (R Z2641 u113 113) u123 123),Z4036,(R u1 Z798 1)⟩,⟨(R Z1294 u58 58),(R u57 Z3014 57),(R Z1294 u58 58),(R Z1294 u58 58)⟩,⟨Z1749,Z3569,Z1749,Z1749⟩⟩,⟨⟨Z421,Z2241,Z3944,Z421⟩,⟨Z898,Z2684,(R (R Z4088 u93 93) u126 126),Z898⟩,⟨Z1383,(R u64 Z3270 64),Z1383,Z1383⟩,⟨Z1828,Z3689,Z1828,Z1828⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2028,Z3789,(R u65 Z27 65)⟩,⟨Z522,Z2383,(R Z3978 u127 127),Z522⟩,⟨(R u70 Z1100 70),Z2806,(R Z4124 u112 112),(R u70 Z1100 70)⟩,⟨Z1494,Z3339,Z1494,Z1494⟩⟩,⟨⟨Z161,(R Z2143 u58 58),Z3876,Z161⟩,⟨(R u70 Z677 70),(R Z2562 u58 58),Z4009,(R u70 Z677 70)⟩,⟨Z1210,(R Z2910 u128 128),(R Z4152 u127 127),Z1210⟩,⟨Z1693,Z3491,Z1693,Z1693⟩⟩,⟨⟨(R u71 Z310 71),Z2225,(R Z3924 u112 112),(R u71 Z310 71)⟩,⟨Z845,Z2648,(R Z4046 u126 126),Z845⟩,⟨(R (R Z1319 u89 89) u122 122),(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,⟨Z1763,Z3577,Z1763,Z1763⟩⟩,⟨⟨Z434,Z2253,(R Z3952 u93 93),Z434⟩,⟨Z907,Z2690,Z4099,Z907⟩,⟨Z1402,(R u64 Z3274 64),Z1402,Z1402⟩,⟨(R u6 Z1921 6),Z3713,(R u6 Z1921 6),(R u6 Z1921 6)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2067 57),Z3823,(R (R u65 Z34 65) u69 69)⟩,⟨Z552,Z2401,Z3984,Z552⟩,⟨(R u7 Z1120 7),Z2823,(R (R Z4132 u109 109) u112 112),(R u7 Z1120 7)⟩,⟨Z1519,Z3375,Z1519,Z1519⟩⟩,⟨⟨(R u6 Z256 6),(R (R Z2167 u105 105) u122 122),Z3901,(R u6 Z256 6)⟩,⟨(R u71 Z729 71),(R (R Z2588 u113 113) u122 122),(R Z4014 u127 127),(R u71 Z729 71)⟩,⟨(R u57 Z1226 57),(R u57 Z2927 57),(R Z4164 u127 127),(R u57 Z1226 57)⟩,⟨Z1710,Z3514,Z1710,Z1710⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2230,Z3932,(R u7 (R u6 Z318 6) 7)⟩,⟨Z863,Z2657,(R Z4061 u126 126),Z863⟩,⟨(R (R Z1370 u89 89) u123 123),(R (R Z3103 u123 123) u128 128),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,⟨Z1794,Z3598,Z1794,Z1794⟩⟩,⟨⟨Z453,Z2265,Z3960,Z453⟩,⟨Z947,Z2753,Z4103,Z947⟩,⟨Z1411,(R u64 Z3278 64),Z1411,Z1411⟩,⟨(R u70 Z1950 70),Z3721,(R u70 Z1950 70),(R u70 Z1950 70)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z2076 57),Z3840,(R u70 (R u65 Z67 65) 70)⟩,⟨Z590,(R u57 Z2490 57),Z3993,Z590⟩,⟨(R u71 Z1146 71),Z2838,(R Z4140 u112 112),(R u71 Z1146 71)⟩,⟨Z1558,Z3384,Z1558,Z1558⟩⟩,⟨⟨(R u70 Z279 70),Z2194,Z3910,(R u70 Z279 70)⟩,⟨Z751,Z2615,Z4021,Z751⟩,⟨Z1269,(R u57 Z3010 57),Z1269,Z1269⟩,⟨Z1741,Z3563,Z1741,Z1741⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2235,(R Z3937 u127 127),(R u71 (R u70 Z344 70) 71)⟩,⟨Z889,Z2676,Z4071,Z889⟩,⟨Z1376,(R u64 Z3265 64),Z1376,Z1376⟩,⟨Z1823,Z3652,Z1823,Z1823⟩⟩,⟨⟨Z468,Z2330,Z3966,Z468⟩,⟨Z976,(R Z2776 u53 53),(R Z4111 u126 126),Z976⟩,⟨Z1419,Z3317,Z1419,Z1419⟩,⟨(R u71 Z1991 71),Z3763,(R u71 Z1991 71),(R u71 Z1991 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2011,Z3783,(R u65 Z23 65)⟩,⟨Z484,Z2340,(R Z3975 u126 126),Z484⟩,⟨(R u6 Z1071 6),(R u117 Z2786 117),(R Z4121 u126 126),(R u6 Z1071 6)⟩,⟨(R Z1453 u61 61),Z3331,(R Z1453 u61 61),(R Z1453 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2138 u58 58),Z3868,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u70 Z670 70),Z2541,Z4001,(R u70 Z670 70)⟩,⟨Z1187,(R Z2907 u128 128),(R (R Z4146 u112 112) u127 127),Z1187⟩,⟨(R Z1639 u128 128),Z3437,(R Z1639 u128 128),(R Z1639 u128 128)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z2222 u105 105) u123 123),Z3920,(R u7 (R Z298 u5 5) 7)⟩,⟨(R u1 Z806 1),(R (R Z2642 u113 113) u123 123),(R Z4040 u112 112),(R u1 Z806 1)⟩,⟨(R Z1295 u58 58),(R u57 Z3015 57),(R Z1295 u58 58),(R Z1295 u58 58)⟩,⟨Z1751,Z3570,Z1751,Z1751⟩⟩,⟨⟨Z424,Z2243,Z3946,Z424⟩,⟨Z899,Z2685,(R (R Z4089 u93 93) u127 127),Z899⟩,⟨Z1386,(R u64 Z3271 64),Z1386,Z1386⟩,⟨Z1836,Z3707,Z1836,Z1836⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2035,Z3791,(R u65 Z31 65)⟩,⟨Z526,Z2385,Z3979,Z526⟩,⟨(R u70 Z1102 70),Z2811,Z4126,(R u70 Z1102 70)⟩,⟨Z1500,Z3341,Z1500,Z1500⟩⟩,⟨⟨Z189,Z2156,Z3881,Z189⟩,⟨(R u7 Z688 7),(R Z2563 u58 58),(R Z4011 u126 126),(R u7 Z688 7)⟩,⟨(R u57 Z1220 57),(R Z2911 u128 128),(R Z4156 u126 126),(R u57 Z1220 57)⟩,⟨Z1696,Z3508,Z1696,Z1696⟩⟩,⟨⟨(R u71 Z311 71),Z2227,Z3926,(R u71 Z311 71)⟩,⟨Z849,Z2650,(R Z4047 u127 127),Z849⟩,⟨Z1344,(R (R (R Z3100 u122 122) u123 123) u128 128),Z1344,Z1344⟩,⟨Z1780,Z3578,Z1780,Z1780⟩⟩,⟨⟨Z437,Z2257,Z3954,Z437⟩,⟨Z913,Z2691,(R Z4100 u126 126),Z913⟩,⟨Z1405,(R u64 Z3275 64),Z1405,Z1405⟩,⟨(R u70 Z1944 70),Z3715,(R u70 Z1944 70),(R u70 Z1944 70)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2070 57),Z3830,(R u6 (R u1 Z41 1) 6)⟩,⟨Z553,(R u64 Z2443 64),Z3986,Z553⟩,⟨(R u7 Z1124 7),Z2824,(R Z4137 u109 109),(R u7 Z1124 7)⟩,⟨Z1535,Z3376,Z1535,Z1535⟩⟩,⟨⟨(R u6 Z257 6),Z2170,Z3904,(R u6 Z257 6)⟩,⟨(R u71 Z730 71),(R (R Z2589 u113 113) u122 122),Z4016,(R u71 Z730 71)⟩,⟨(R u57 Z1229 57),(R u57 Z2928 57),(R Z4165 u126 126),(R u57 Z1229 57)⟩,⟨Z1727,Z3515,Z1727,Z1727⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2231,Z3934,(R u7 (R u6 Z319 6) 7)⟩,⟨Z866,Z2663,(R Z4062 u127 127),Z866⟩,⟨(R (R Z1371 u89 89) u123 123),(R (R Z3104 u122 122) u128 128),(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,⟨Z1795,Z3602,Z1795,Z1795⟩⟩,⟨⟨Z457,Z2269,(R Z3962 u109 109),Z457⟩,⟨Z951,Z2764,(R Z4105 u112 112),Z951⟩,⟨Z1414,(R u64 Z3279 64),Z1414,Z1414⟩,⟨Z1952,Z3722,Z1952,Z1952⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z2078 57),Z3841,(R u70 (R u65 Z68 65) 70)⟩,⟨Z599,(R u57 Z2496 57),(R Z3997 u109 109),Z599⟩,⟨(R u71 Z1153 71),Z2839,(R Z4141 u112 112),(R u71 Z1153 71)⟩,⟨Z1565,Z3385,Z1565,Z1565⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z2195,(R Z3912 u93 93),(R u70 (R Z280 u69 69) 70)⟩,⟨Z758,Z2616,(R Z4024 u112 112),Z758⟩,⟨(R Z1291 u58 58),(R u57 Z3011 57),(R Z1291 u58 58),(R Z1291 u58 58)⟩,⟨Z1742,Z3564,Z1742,Z1742⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2236,(R Z3938 u127 127),(R u71 (R u70 Z345 70) 71)⟩,⟨Z892,Z2678,(R Z4075 u126 126),Z892⟩,⟨Z1377,(R u64 Z3266 64),Z1377,Z1377⟩,⟨Z1824,Z3656,Z1824,Z1824⟩⟩,⟨⟨Z469,Z2332,Z3967,Z469⟩,⟨Z977,(R u117 Z2780 117),(R Z4112 u127 127),Z977⟩,⟨Z1420,Z3318,Z1420,Z1420⟩,⟨(R u71 Z1994 71),Z3775,(R u71 Z1994 71),(R u71 Z1994 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1866859 ok1866859)
