import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2027776 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7584096321) (lf 155653) (lf 155653)) (node (lf 8486322024707362447494) (lf 116558433779736) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 117111747322053) (lf 1144036915261587614)) (node (node (lf 663569) (lf 3350935) (lf 663569) (lf 663569)) (node (lf 16040583343) (lf 15704997946) (lf 16040583343) (lf 16040583343)) (lf 129207314800843) (lf 66527500755017)) (node (node (lf 7896026205551422750854) (lf 3441021) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 855785096552431766) (lf 131956697071716) (lf 855785096552431766) (lf 855785096552431766)) (lf 14698569875) (lf 139104396091565)) (node (node (lf 14966841503) (lf 13422362631) (lf 14966841503) (lf 14966841503)) (lf 139100906021045) (lf 136903762026697) (lf 1728691))) (node (node (node (lf 303109) (lf 3178765) (lf 303109) (lf 303109)) (node (lf 6789194545579406164104) (lf 116559507521576) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687948871) (lf 15772475619)) (node (node (lf 14161207443) (lf 3539285) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 17046683712) (lf 3959873587) (lf 3959873587)) (lf 15906480325) (lf 136904835915977)) (node (node (lf 7969822190145161576584) (lf 11274616837) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 66524279119913) (lf 138555109113976) (lf 66524279119913) (lf 66524279119913)) (lf 972894631594852500) (lf 132507192090855)) (node (node (lf 11476983971) (lf 16107044871) (lf 11476983971) (lf 11476983971)) (lf 35738356211743) (lf 999920078253867210) (lf 16712007864))) (node (node (node (lf 40134926082057) (lf 3490073) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053937981860438178) (lf 117659824472116) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 40136939708425) (lf 130307766132933)) (node (node (lf 117108525670547) (lf 3375461) (lf 117108525670547) (lf 117108525670547)) (node (lf 11363446580124630417428) (lf 126458065109076) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14966972615) (lf 131407546245323)) (node (node (lf 837756402579759250) (lf 14630469637) (lf 837756402579759250) (lf 837756402579759250)) (lf 1116994424494424216) (lf 122609976631495) (lf 8855513644349823500462)) (node (node (lf 125905424130211) (lf 524305) (lf 125905424130211) (lf 125905424130211)) (lf 1144019321196232862) (lf 139103053766869) (lf 16980476092))) (node (node (node (lf 1679517) (lf 3391797) (lf 1679517) (lf 1679517)) (node (lf 8707709976289488486564) (lf 12214599734) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119311039013001) (lf 128108608413863)) (node (node (lf 47832446984211) (lf 3359091) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638307581975) (lf 125358956118106) (lf 34638307581975) (lf 34638307581975)) (lf 6107603027) (lf 68726792429645)) (node (node (lf 14832607389) (lf 17046683653) (lf 14832607389) (lf 14832607389)) (lf 855787295844221082) (lf 48934106505241) (lf 1085498367919390896)) (node (node (lf 56628540153895) (lf 1916945) (lf 56628540153895) (lf 56628540153895)) (lf 15235375299) (lf 69825364451415) (lf 8523849793)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 89464347826477860678582308) (lf 125354526933016) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 7822338331541218279556) (lf 53332555735073)) (node (node (lf 1712273) (lf 3375433) (lf 1712273) (lf 1712273)) (node (lf 62126769446953) (lf 139650460008506) (lf 62126769446953) (lf 62126769446953)) (lf 1053962173398221003) (lf 62129454227529)) (node (node (lf 84628054252196339615170568) (lf 3408255) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339772813353) (lf 15705358438) (lf 31339772813353) (lf 31339772813353)) (lf 12544200349672429731908) (lf 9298240007368016167084)) (node (node (lf 35736342732825) (lf 14362001415) (lf 35736342732825) (lf 35736342732825)) (lf 139100905971869) (lf 977398781112287384) (lf 8121147479))) (node (node (node (lf 1351813) (lf 3162383) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034107016) (lf 125355600674856) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 118211393167559) (lf 15772442787)) (node (node (lf 1220629) (lf 3473751) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 13422559304) (lf 12550840499) (lf 12550840499)) (lf 5436465227) (lf 132506789388489)) (node (node (lf 50031738740763) (lf 12214255621) (lf 50031738740763) (lf 50031738740763)) (lf 101717107974313) (lf 52232641470535) (lf 140203907735783)) (node (node (lf 8338730055520019054755) (lf 16912449543) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216672799) (lf 999919527894007962) (lf 136904768684216))) (node (node (node (lf 7379382255801213173892) (lf 3277083) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4094042157) (lf 126455917625396) (lf 4094042157) (lf 4094042157)) (lf 99135754527523827993837576) (lf 1044961022799544484)) (node (node (lf 117110136348821) (lf 3506533) (lf 117110136348821) (lf 117110136348821)) (node (lf 101716973740197) (lf 138552693194836) (lf 101716973740197) (lf 101716973740197)) (lf 1712209) (lf 131407411962059)) (node (node (lf 1946378261) (lf 15301640197) (lf 1946378261) (lf 1946378261)) (lf 67624193450011) (lf 999917878962176150) (lf 1974385)) (node (node (lf 125905692598437) (lf 14227767313) (lf 125905692598437) (lf 125905692598437)) (lf 96716463925156082222497824) (lf 139103053717709) (lf 2089087))) (node (node (node (lf 1302673) (lf 3522869) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 131953610063926) (lf 4228243495) (lf 4228243495)) (lf 8560262138234951729288) (lf 1071984270166999206)) (node (node (lf 100615582834835) (lf 3506547) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407757334) (lf 136354072559706) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 5839151171) (lf 139104396091627)) (node (node (lf 4228112411) (lf 10200743943) (lf 4228112411) (lf 4228112411)) (lf 1548349) (lf 53332287332377) (lf 974947)) (node (node (lf 88859811120685952352403462) (lf 16643981329) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 55530236715075) (lf 69825364418591) (lf 8523751521)))) (node (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 97318121824421) (lf 136349643374616) (lf 97318121824421) (lf 97318121824421)) (lf 8412670172896167501956) (lf 6778806339)) (node (node (lf 1812127763) (lf 3539273) (lf 1812127763) (lf 1812127763)) (node (lf 797232803100295312) (lf 14630469696) (lf 797232803100295312) (lf 797232803100295312)) (lf 14027432139) (lf 66527500509225)) (node (node (lf 101715094462601) (lf 1089543) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737953558553) (lf 139653412798566) (lf 35737953558553) (lf 35737953558553)) (lf 119311307530437) (lf 9298240007367613317292)) (node (node (lf 3422855203) (lf 786439) (lf 3422855203) (lf 3422855203)) (lf 1135011022429847708) (lf 104575551798932480008470554) (lf 8523800631))) (node (node (node (lf 188423) (lf 3490067) (lf 188423) (lf 188423)) (node (lf 129204361732267) (lf 136350717116456) (lf 129204361732267) (lf 129204361732267)) (lf 127007486173379) (lf 13134568226422340206628)) (node (node (lf 29139004497941) (lf 3391835) (lf 29139004497941) (lf 29139004497941)) (node (lf 12282388643) (lf 131954818023496) (lf 12282388643) (lf 12282388643)) (lf 7449731143) (lf 128108474212521)) (node (node (lf 87421711769747) (lf 524293) (lf 87421711769747) (lf 87421711769747)) (lf 136901614297241) (lf 103367511432038939215151126) (lf 140203907735727)) (node (node (lf 55528894275619) (lf 10201735192) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866551) (lf 53332555816989) (lf 8523833435))) (node (node (node (lf 9887797121271134814212) (lf 3309863) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 12684992683) (lf 138550545711156) (lf 12684992683) (lf 12684992683)) (lf 128106595147973) (lf 108203214782563847118798918)) (node (node (lf 7822230220957683957892) (lf 3424615) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973625493) (lf 125358687682646) (lf 101716973625493) (lf 101716973625493)) (lf 101553901350691461298487312) (lf 1071986469458690218)) (node (node (lf 10537361557) (lf 1916933) (lf 10537361557) (lf 10537361557)) (lf 105016045559979) (lf 1777753) (lf 7584210993)) (node (node (lf 8412490009117514285188) (lf 14630469649) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13356277955) (lf 1135028616763703452) (lf 17114710238))) (node (node (node (lf 1433735) (lf 3473719) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 12482773050) (lf 11879702695) (lf 11879702695)) (lf 1486230763086635074) (lf 1908841)) (node (node (lf 100615985488019) (lf 3408249) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091751) (lf 15435874400) (lf 105015777091751) (lf 105015777091751)) (lf 14430150867) (lf 130307900350669)) (node (node (lf 10805829783) (lf 12080021511) (lf 10805829783) (lf 10805829783)) (lf 33539064504349) (lf 53332287234073) (lf 1007699)) (node (node (lf 127005338443943) (lf 17046683665) (lf 127005338443943) (lf 127005338443943)) (lf 55531042054213) (lf 140202699612367) (lf 8389599329)))) (node (node (node (node (lf 873787397950718084) (lf 3383707) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 101716705222821) (lf 100066832859176) (lf 101716705222821) (lf 101716705222821)) (lf 47834058006599) (lf 15504023779)) (node (node (lf 12013707411) (lf 3391829) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 1916992) (lf 3691421747) (lf 3691421747)) (lf 14027432133) (lf 128108608659625)) (node (node (lf 119309428007061) (lf 1089553) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953542185) (lf 17047568510) (lf 35737953542185) (lf 35737953542185)) (lf 119311307415701) (lf 62129856897071)) (node (node (lf 11208532131) (lf 15435874311) (lf 11208532131) (lf 11208532131)) (lf 35738356244527) (lf 122610379350171) (lf 2039929))) (node (node (node (lf 1237127) (lf 3293463) (lf 1237127) (lf 1237127)) (node (lf 102816082649251) (lf 102266661453876) (lf 102816082649251) (lf 102816082649251)) (lf 8486430125394151096454) (lf 130307766132963)) (node (node (lf 83417800140907063963435012) (lf 3408225) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 6863008549520194945170) (lf 117661971955796) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 16040730831) (lf 136904835670185)) (node (node (lf 102815008776339) (lf 14227767301) (lf 102815008776339) (lf 102815008776339)) (lf 136901614182553) (lf 122610110882003) (lf 140203773485263)) (node (node (lf 55528894341157) (lf 12080783412) (lf 55528894341157) (lf 55528894341157)) (lf 140200551833759) (lf 68725987057749) (lf 8389501021))) (node (node (node (lf 1286277) (lf 3506473) (lf 1286277) (lf 1286277)) (node (lf 15906250925) (lf 109963377180726) (lf 15906250925) (lf 15906250925)) (lf 119311039013061) (lf 108203214782563297027211302)) (node (node (lf 47830433718291) (lf 3342701) (lf 47830433718291) (lf 47830433718291)) (node (lf 846776247694688404) (lf 136353804124246) (lf 846776247694688404) (lf 846776247694688404)) (lf 941365585509941392) (lf 1941613)) (node (node (lf 12684894365) (lf 16643981317) (lf 12684894365) (lf 12684894365)) (lf 105015911276715) (lf 48934106603545) (lf 132507057856721)) (node (node (lf 1368103) (lf 15301640209) (lf 1368103) (lf 1368103)) (lf 13624729795) (lf 53332690034775) (lf 140203706269886))) (node (node (node (lf 1695919) (lf 3391803) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 119859250413626) (lf 12819226795) (lf 12819226795)) (lf 129206375243971) (lf 57731273498665)) (node (node (lf 6715326495144419672198) (lf 3219847) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642742935) (lf 16912449632) (lf 105015642742935) (lf 105015642742935)) (lf 14698602707) (lf 139104396091621)) (node (node (lf 12819095707) (lf 12482723847) (lf 12819095707) (lf 12819095707)) (lf 68723839311925) (lf 119311441764505) (lf 679987)) (node (node (lf 127005875298467) (lf 100065759117336) (lf 127005875298467) (lf 127005875298467)) (lf 125907571876035) (lf 1144036915530088654) (lf 8389402689))))) (node (node (node (node (node (lf 286725) (lf 3162371) (lf 286725) (lf 286725)) (node (lf 8486322024707295297670) (lf 117657945423896) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 125907840344261) (lf 6510338141)) (node (node (lf 1187977) (lf 3408193) (lf 1187977) (lf 1187977)) (node (lf 1450033) (lf 131953878499386) (lf 1450033) (lf 1450033)) (lf 129207314768067) (lf 66527500754985)) (node (node (lf 1253401) (lf 3506557) (lf 1253401) (lf 1253401)) (node (lf 855784546461073558) (lf 136354743648356) (lf 855784546461073558) (lf 855784546461073558)) (lf 8043744303020015894674) (lf 139104127590605)) (node (node (lf 8191210140627843104918) (lf 13422878792) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021037) (lf 119311307448473) (lf 15168323762))) (node (node (node (lf 565253) (lf 3195149) (lf 565253) (lf 565253)) (node (lf 8560081976655523119240) (lf 117659019165736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 113812943986883) (lf 15504007363)) (node (node (lf 12013756563) (lf 3359063) (lf 12013756563) (lf 12013756563)) (node (lf 3691405347) (lf 116561655005256) (lf 3691405347) (lf 3691405347)) (lf 15906611405) (lf 136904835915945)) (node (node (lf 7969822190145161560200) (lf 11275378728) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 35737953443865) (lf 139654620758136) (lf 35737953443865) (lf 35737953443865)) (lf 990909030104334484) (lf 140203907735787)) (node (node (lf 12013854883) (lf 16107233392) (lf 12013854883) (lf 12013854883)) (lf 69823350956087) (lf 999920078253867162) (lf 16711876792))) (node (node (node (lf 79791760533807327459983364) (lf 3522841) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1053944579064430763) (lf 119858847760436) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 48933166948361) (lf 128108474179749)) (node (node (lf 117110136283283) (lf 3391845) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363464594523139899412) (lf 15705210964) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16040714439) (lf 131407546245291)) (node (node (lf 981871590655615122) (lf 14630821978) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 122609976631447) (lf 9372026984762365821102)) (node (node (lf 99517413499043) (lf 1187904) (lf 99517413499043) (lf 99517413499043)) (lf 1144019320927797406) (lf 121510733455517) (lf 16980345020))) (node (node (node (lf 1679533) (lf 3424565) (lf 1679533) (lf 1679533)) (node (lf 3288719403) (lf 125356540198966) (lf 3288719403) (lf 3288719403)) (lf 8560262142083443769540) (lf 131407143526599)) (node (node (lf 47832447049751) (lf 3391859) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855654) (lf 126458467762266) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 5704933443) (lf 68726792429613)) (node (node (lf 8117414157133615939732) (lf 17046741118) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844155546) (lf 66526426882073) (lf 1085498367650955440)) (node (node (lf 56628540137507) (lf 1917073) (lf 56628540137507) (lf 56628540137507)) (lf 8338874188302428700867) (lf 52232909938719) (lf 8523817073)))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 1597573) (lf 1597573)) (node (lf 89464347826474012186542088) (lf 126454038577176) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 8412634141899923931268) (lf 106389051217826615441096736)) (node (node (lf 1543675923) (lf 3408201) (lf 1543675923) (lf 1543675923)) (node (lf 132503030849709) (lf 13422362688) (lf 132503030849709) (lf 132503030849709)) (lf 1679437) (lf 62129454227497)) (node (node (lf 84628054252200188107210760) (lf 3441023) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 31339772813337) (lf 131956831289446) (lf 31339772813337) (lf 31339772813337)) (lf 12544200349672429731860) (lf 8855504637150434525356)) (node (node (lf 53330676293657) (lf 14362402902) (lf 53330676293657) (lf 53330676293657)) (lf 851282596235411612) (lf 1117012018828214424) (lf 8121147447))) (node (node (node (lf 1613957) (lf 3211535) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 126455112319016) (lf 1400875) (lf 1400875)) (lf 127007486189767) (lf 8634112179769926238370)) (node (node (lf 29138736029715) (lf 3490135) (lf 29138736029715) (lf 29138736029715)) (node (lf 12148170915) (lf 125357748158536) (lf 12148170915) (lf 12148170915)) (lf 5436465223) (lf 132506789388457)) (node (node (lf 50031738707987) (lf 12214902838) (lf 50031738707987) (lf 50031738707987)) (lf 101717107974297) (lf 52232641372183) (lf 132507192058063)) (node (node (lf 1351717) (lf 16912539772) (lf 1351717) (lf 1351717)) (lf 96114251527134608856825886) (lf 1810525) (lf 8523849851))) (node (node (node (lf 7379454313395251101828) (lf 3408159) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7315267629) (lf 15704948788) (lf 7315267629) (lf 7315267629)) (lf 99135754527527676485877768) (lf 1062975421309026468)) (node (node (lf 6641530511650192507012) (lf 3539301) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101716973740181) (lf 139652204838996) (lf 101716973740181) (lf 101716973740181)) (lf 53331750412361) (lf 131407411962027)) (node (node (lf 4093878293) (lf 15301910628) (lf 4093878293) (lf 4093878293)) (lf 94905178124558541550665770) (lf 972895731106496662) (lf 7584211053)) (node (node (lf 125906229469349) (lf 14228267092) (lf 125906229469349) (lf 125906229469349)) (lf 1597507) (lf 139103053717661) (lf 8523735135))) (node (node (node (lf 1433745) (lf 3359031) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 136351656640566) (lf 7449468967) (lf 7449468967)) (lf 8560262142083443769480) (lf 1044962122311188646)) (node (node (lf 100615985504407) (lf 3539315) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091763) (lf 138553095848026) (lf 105015777091763) (lf 105015777091763)) (lf 5839151123) (lf 132507057873101)) (node (node (lf 4228112407) (lf 10201653272) (lf 4228112407) (lf 4228112407)) (lf 35738222026805) (lf 66526426865737) (lf 974931)) (node (node (lf 100616656707747) (lf 16644186232) (lf 100616656707747) (lf 100616656707747)) (lf 55531042021443) (lf 122610245099727) (lf 8523751489)))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 101716168335525) (lf 138548666662936) (lf 101716168335525) (lf 101716168335525)) (lf 1630279) (lf 6778806307)) (node (node (lf 82814444134824463330082835) (lf 3244363) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1080961229026328720) (lf 786496) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 13758980293) (lf 132506789404901)) (node (node (lf 119309428007063) (lf 1106053) (lf 119309428007063) (lf 119309428007063)) (node (lf 66524816023607) (lf 16108044400) (lf 66524816023607) (lf 66524816023607)) (lf 121510330785941) (lf 1957999)) (node (node (lf 2886000675) (lf 1106016) (lf 2886000675) (lf 2886000675)) (lf 1135011022027194524) (lf 104576584825608357357961242) (lf 7986798679))) (node (node (node (lf 319495) (lf 3178773) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 138549740404776) (lf 102815948431523) (lf 102815948431523)) (lf 127008023044291) (lf 13134550210374361710628)) (node (node (lf 46731190542357) (lf 3440987) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388627) (lf 136352864600136) (lf 12282388627) (lf 12282388627)) (lf 14027448523) (lf 136905372803273)) (node (node (lf 120407194837147) (lf 1089600) (lf 120407194837147) (lf 120407194837147)) (lf 101716973658265) (lf 103367511405016791359471638) (lf 140203773485287)) (node (node (lf 29140078370853) (lf 11274616849) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866543) (lf 68725718605909) (lf 8523833403))) (node (node (node (lf 1286289) (lf 3375401) (lf 1286289) (lf 1286289)) (node (lf 15906218155) (lf 139650057355316) (lf 15906218155) (lf 15906218155)) (lf 119311039013063) (lf 108203214782563847118798886)) (node (node (lf 7822230220957885309060) (lf 3457383) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 846777897163571364) (lf 126458199326806) (lf 846777897163571364) (lf 846777897163571364)) (lf 114912858317001) (lf 1071986469458493610)) (node (node (lf 12684861595) (lf 1917061) (lf 12684861595) (lf 12684861595)) (lf 105016045559963) (lf 53332287348821) (lf 132507192107241)) (node (node (lf 8412526037914533249156) (lf 14630920282) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 13624713411) (lf 1135028616763637916) (lf 17114710206))) (node (node (node (lf 1695879) (lf 3506487) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 109963645616186) (lf 12819243183) (lf 12819243183)) (lf 120410416455883) (lf 62129454243941)) (node (node (lf 118208171532435) (lf 3449251) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015777091735) (lf 1917024) (lf 105015777091735) (lf 105015777091735)) (lf 14698586323) (lf 130307900350637)) (node (node (lf 12819112095) (lf 12080701492) (lf 12819112095) (lf 12819112095)) (lf 68723570860085) (lf 66526963769369) (lf 1007667)) (node (node (lf 127005875314855) (lf 17046839422) (lf 127005875314855) (lf 127005875314855)) (lf 55531042086981) (lf 140202699612319) (lf 8389599297)))) (node (node (node (node (lf 1089541) (lf 3178761) (lf 1089541) (lf 1089541)) (node (lf 101716168319113) (lf 102265856147496) (lf 101716168319113) (lf 101716168319113)) (lf 56630151028807) (lf 15772459235)) (node (node (lf 14161191059) (lf 3424597) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 16107044928) (lf 3959857203) (lf 3959857203)) (lf 14832771277) (lf 136905372803303)) (node (node (lf 6789122479188201341064) (lf 1187973) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737953542169) (lf 136355548954736) (lf 35737953542169) (lf 35737953542169)) (lf 121510330671253) (lf 69826438291535)) (node (node (lf 11476967587) (lf 15436144742) (lf 11476967587) (lf 11476967587)) (lf 35738356244511) (lf 122610245066955) (lf 13872496543862660726840))) (node (node (node (lf 1368199) (lf 3375385) (lf 1368199) (lf 1368199)) (node (lf 129205167055019) (lf 12080119860) (lf 129205167055019) (lf 129205167055019)) (lf 8486466154191170060422) (lf 128108474425541)) (node (node (lf 99516071190675) (lf 3440993) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 119860995244116) (lf 1482805) (lf 1482805)) (lf 13893198023) (lf 9150666052579048063144)) (node (node (lf 120407194820755) (lf 14228168788) (lf 120407194820755) (lf 120407194820755)) (lf 833265998702641304) (lf 119311441748167) (lf 140203773485231)) (node (node (lf 88253503491431971867082756) (lf 12215001142) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 860289795624386718) (lf 53332555767837) (lf 14020088513050138345532))) (node (node (node (lf 1417349) (lf 3522857) (lf 1417349) (lf 1417349)) (node (lf 12684992677) (lf 116560447045686) (lf 12684992677) (lf 12684992677)) (lf 128107132035269) (lf 131407277777123)) (node (node (lf 30238650343447) (lf 3162479) (lf 30238650343447) (lf 30238650343447)) (node (lf 846777897163456660) (lf 138552827412566) (lf 846777897163456660) (lf 846777897163456660)) (lf 1080978823360118928) (lf 68727060930661)) (node (node (lf 14832378013) (lf 16644087928) (lf 14832378013) (lf 14832378013)) (lf 105015911276699) (lf 53332287348809) (lf 1085498367919587536)) (node (node (lf 56627600613411) (lf 15302008932) (lf 56627600613411) (lf 56627600613411)) (lf 14161600707) (lf 69825498701915) (lf 8523849849))) (node (node (node (lf 927837191354318982) (lf 3440955) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040452267) (lf 12483035194) (lf 16040452267) (lf 16040452267)) (lf 129207314784459) (lf 66528037642343)) (node (node (lf 7895918115861830975622) (lf 3375485) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 855785096552530086) (lf 17046683744) (lf 855785096552530086) (lf 855785096552530086)) (lf 14430134467) (lf 132507057823949)) (node (node (lf 14966579355) (lf 12483354682) (lf 14966579355) (lf 14966579355)) (lf 95509714830349899919622172) (lf 136903762043081) (lf 13651140118577370775602)) (node (node (lf 127005875364007) (lf 102264782405656) (lf 127005875364007) (lf 127005875364007)) (lf 117111747289283) (lf 1004422578034032798) (lf 8121098337))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1384489) (lf 119856968712216) (lf 1384489) (lf 1384489)) (lf 125908377215173) (lf 6510338129)) (node (node (lf 1319057) (lf 3522881) (lf 1319057) (lf 1319057)) (node (lf 35737416622121) (lf 136351925076026) (lf 35737416622121) (lf 35737416622121)) (lf 981897982156300482) (lf 57731273269289)) (node (node (lf 48932092846103) (lf 3359103) (lf 48932092846103) (lf 48932092846103)) (node (lf 1515577) (lf 138553766936676) (lf 1515577) (lf 1515577)) (lf 1744981) (lf 139104127590573)) (node (node (lf 1318945) (lf 14227767303) (lf 1318945) (lf 1318945)) (lf 139100906021021) (lf 136903762026649) (lf 8523817079))) (node (node (node (lf 1122437) (lf 3244301) (lf 1122437) (lf 1122437)) (node (lf 8560118005452542083208) (lf 119858042454056) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118210990497987) (lf 15504007331)) (node (node (lf 14161240211) (lf 3408215) (lf 14161240211) (lf 14161240211)) (node (lf 3691405331) (lf 117661166649416) (lf 3691405331) (lf 3691405331)) (lf 8707854109071898132676) (lf 128108608430249)) (node (node (lf 1269787) (lf 12080021509) (lf 1269787) (lf 1269787)) (node (lf 66524816023593) (lf 139654889193596) (lf 66524816023593) (lf 66524816023593)) (lf 990910679573102740) (lf 132507192090831)) (node (node (lf 12013887651) (lf 16643981319) (lf 12013887651) (lf 12013887651)) (lf 69823216705591) (lf 999920078253801626) (lf 136904768684216))) (node (node (node (lf 79791760605864921497911300) (lf 3162395) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 12080382004) (lf 1417261) (lf 1417261)) (lf 99135754527527676485877828) (lf 1062977070778040516)) (node (node (lf 99516339658901) (lf 3424613) (lf 99516339658901) (lf 99516339658901)) (node (lf 11363464596172608667668) (lf 131955623329876) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 16040845519) (lf 130307900334251)) (node (node (lf 981886983818403986) (lf 786437) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638710399003) (lf 122609976533143) (lf 9372026984762097385646)) (node (node (lf 125905692565667) (lf 13422362641) (lf 125905692565667) (lf 125905692565667)) (lf 35738356260913) (lf 139103053766861) (lf 139104060407996))) (node (node (node (lf 918828892453732484) (lf 3473717) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7449485359) (lf 126456051843126) (lf 7449485359) (lf 7449485359)) (lf 7969930299079227113608) (lf 131407143297191)) (node (node (lf 84023517438318590189256710) (lf 3424627) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104730989123407855638) (lf 15705260122) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 5704933395) (lf 13429788193594314162220)) (node (node (lf 1302559) (lf 1105937) (lf 1302559) (lf 1302559)) (lf 846779546229620890) (lf 53332287332425) (lf 1085497268139327664)) (node (node (lf 56628540203047) (lf 16107044881) (lf 56628540203047) (lf 56628540203047)) (lf 1613893) (lf 69825364451407) (lf 8523817057)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 89464347826477860678582280) (lf 15704719384) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 8412670170696942895236) (lf 1859683)) (node (node (lf 1812111379) (lf 3457353) (lf 1812111379) (lf 1812111379)) (node (lf 132503030849705) (lf 14227767360) (lf 132503030849705) (lf 132503030849705)) (lf 5436448837) (lf 57731139051561)) (node (node (lf 84628054252200188107194376) (lf 57349) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 66524279136309) (lf 136354877866086) (lf 66524279136309) (lf 66524279136309)) (lf 12544182333624451366932) (lf 9298240007368015970476)) (node (node (lf 88521290514576) (lf 14630469639) (lf 88521290514576) (lf 88521290514576)) (lf 1135011022429913260) (lf 1794139) (lf 8523800679))) (node (node (node (lf 1105927) (lf 3244303) (lf 1105927) (lf 1105927)) (node (lf 1342097980676988962) (lf 15704850472) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 127008023060679) (lf 1876069)) (node (node (lf 46730922074131) (lf 3539287) (lf 46730922074131) (lf 46730922074131)) (node (lf 12148170899) (lf 126457259802696) (lf 12148170899) (lf 12148170899)) (lf 7449731147) (lf 136904835899593)) (node (node (lf 10404224882845128286226) (lf 12482723845) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136901614297269) (lf 103367511432038939215151174) (lf 132507192058031)) (node (node (lf 29139809902627) (lf 17046683655) (lf 29139809902627) (lf 29139809902627)) (lf 105015911309487) (lf 53332555817045) (lf 8389615707))) (node (node (node (lf 237573) (lf 3195173) (lf 237573) (lf 237573)) (node (lf 11879686315) (lf 131953475846196) (lf 11879686315) (lf 11879686315)) (lf 99135754527527676485861384) (lf 1062977070777794724)) (node (node (lf 7822122132367603810436) (lf 3359079) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 103915996995749) (lf 119861129461846) (lf 103915996995749) (lf 103915996995749)) (lf 53331750395977) (lf 129207851638955)) (node (node (lf 6241361941) (lf 15435874309) (lf 6241361941) (lf 6241361941)) (lf 94905178124558541550665754) (lf 999917878962077846) (lf 62129856946225)) (node (node (lf 125906229502117) (lf 14362001425) (lf 125906229502117) (lf 125906229502117)) (lf 5033730115) (lf 1135028616763703500) (lf 115457101795695841518534718))) (node (node (node (lf 1695889) (lf 3408183) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 138550679928886) (lf 7449600047) (lf 7449600047)) (lf 8560262142083443753096) (lf 1071984270166769830)) (node (node (lf 118208171548823) (lf 3252619) (lf 118208171548823) (lf 118208171548823)) (node (lf 101717107957927) (lf 139652607492186) (lf 101717107957927) (lf 101717107957927)) (lf 6107586627) (lf 132507057873069)) (node (node (lf 6375858207) (lf 11274616839) (lf 6375858207) (lf 6375858207)) (lf 68723839311931) (lf 48933972287513) (lf 974899)) (node (node (lf 127004935774371) (lf 16912449553) (lf 127004935774371) (lf 127004935774371)) (lf 46734412161093) (lf 140202699612375) (lf 8523620417)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 101716705222823) (lf 139648178307096) (lf 101716705222823) (lf 101716705222823)) (lf 47833655337027) (lf 6913024067)) (node (node (lf 10134659219) (lf 3342673) (lf 10134659219) (lf 10134659219)) (node (lf 1080961229026295952) (lf 15301640256) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 14832738507) (lf 136904835916005)) (node (node (lf 101715094446217) (lf 139269) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339772715033) (lf 16644915320) (lf 31339772715033) (lf 31339772715033)) (lf 121510599237829) (lf 69826572574823)) (node (node (lf 3422871587) (lf 15301640199) (lf 3422871587) (lf 3422871587)) (lf 1564735) (lf 122610379350227) (lf 7986798647))) (node (node (node (lf 581639) (lf 3211543) (lf 581639) (lf 581639)) (node (lf 129204227498147) (lf 139649252048936) (lf 129204227498147) (lf 129204227498147)) (lf 127008023109831) (lf 13134568224772871192612)) (node (node (lf 46732801155093) (lf 3342685) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550824099) (lf 138551887888456) (lf 12550824099) (lf 12550824099)) (lf 14027448519) (lf 136905372803241)) (node (node (lf 102814874558611) (lf 13422362629) (lf 102814874558611) (lf 102814874558611)) (lf 136901614280873) (lf 103367511432038939215052822) (lf 131407411994831)) (node (node (lf 55528357437477) (lf 11275477032) (lf 55528357437477) (lf 55528357437477)) (lf 140200551866527) (lf 51133398294557) (lf 8255135803))) (node (node (node (lf 1417361) (lf 3408169) (lf 1417361) (lf 1417361)) (node (lf 11879686309) (lf 102266795671606) (lf 11879686309) (lf 11879686309)) (lf 128107668906183) (lf 108203214755541699262988326)) (node (node (lf 1237015) (lf 3506535) (lf 1237015) (lf 1237015)) (node (lf 846777897163571348) (lf 15705227350) (lf 846777897163571348) (lf 846777897163571348)) (lf 132505178595529) (lf 1062978719843958954)) (node (node (lf 14832345243) (lf 16107044869) (lf 14832345243) (lf 14832345243)) (lf 103916399648939) (lf 48934106603593) (lf 132507192107217)) (node (node (lf 8412526040113556504708) (lf 786449) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 14161584323) (lf 1135028616360984732) (lf 17114579134))) (node (node (node (lf 1433759) (lf 3522871) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 116560715481146) (lf 16040468655) (lf 16040468655)) (lf 129206509478091) (lf 66527500755045)) (node (node (lf 118209782145171) (lf 3473785) (lf 118209782145171) (lf 118209782145171)) (node (lf 101717107859607) (lf 16107044960) (lf 101717107859607) (lf 101717107859607)) (lf 14295916739) (lf 139104127639757)) (node (node (lf 14966595743) (lf 12214255623) (lf 14966595743) (lf 14966595743)) (lf 35738221977645) (lf 119311441764553) (lf 811091)) (node (node (lf 100617059360931) (lf 92369177608216) (lf 100617059360931) (lf 100617059360931)) (lf 112713432342723) (lf 140202699579599) (lf 8389533793)))) (node (node (node (node (lf 73733) (lf 3211529) (lf 73733) (lf 73733)) (node (lf 128105521160357) (lf 11274813480) (lf 128105521160357) (lf 128105521160357)) (lf 56630687899719) (lf 15369789635)) (node (node (lf 10403111059) (lf 3473749) (lf 10403111059) (lf 10403111059)) (node (lf 3557187619) (lf 16643981376) (lf 3557187619) (lf 3557187619)) (lf 15906513101) (lf 132506789404873)) (node (node (lf 7969714099905612644488) (lf 10200743941) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 66524816023605) (lf 138554572243056) (lf 66524816023605) (lf 66524816023605)) (lf 990910679573217476) (lf 69826438291503)) (node (node (lf 12013838499) (lf 1916935) (lf 12013838499) (lf 12013838499)) (lf 69823350956091) (lf 122610245066907) (lf 136904835801273))) (node (node (node (lf 1630343) (lf 3408153) (lf 1630343) (lf 1630343)) (node (lf 129205167022243) (lf 109963242962996) (lf 129205167022243) (lf 129205167022243)) (lf 8486466157489704943750) (lf 128108474425509)) (node (node (lf 117108257235091) (lf 3490145) (lf 117108257235091) (lf 117108257235091)) (node (lf 11363464596172608782372) (lf 14227865684) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14966972619) (lf 8855486620552901755048)) (node (node (lf 120409073901723) (lf 14362001413) (lf 120409073901723) (lf 120409073901723)) (lf 1116994424628740264) (lf 119311441748119) (lf 140203773452495)) (node (node (lf 95119098552483) (lf 12482723857) (lf 95119098552483) (lf 95119098552483)) (lf 1144019321196298414) (lf 105181121531399715726917660) (lf 139104127525053))) (node (node (node (lf 1679493) (lf 3195179) (lf 1679493) (lf 1679493)) (node (lf 15906218149) (lf 117659958689846) (lf 15906218149) (lf 15906218149)) (lf 128107668906181) (lf 131407277777095)) (node (node (lf 47830836387863) (lf 3285391) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499191) (lf 139652339056726) (lf 1499191) (lf 1499191)) (lf 1728595) (lf 62129722662989)) (node (node (lf 12684861589) (lf 16912449541) (lf 12684861589) (lf 12684861589)) (lf 105015911211163) (lf 66526963769431) (lf 1085498367919587504)) (node (node (lf 30239724216359) (lf 15435874321) (lf 30239724216359) (lf 30239724216359)) (lf 15235342531) (lf 69825498701911) (lf 8523849841))) (node (node (node (lf 139273) (lf 3178813) (lf 139273) (lf 139273)) (node (lf 12819226791) (lf 125356808634426) (lf 12819226791) (lf 12819226791)) (lf 120410416439491) (lf 62129454243913)) (node (node (lf 7896026202252887867526) (lf 3391869) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 855785096552530070) (lf 126459138850916) (lf 855785096552530070) (lf 855785096552530070)) (lf 14430134419) (lf 132507057823917)) (node (node (lf 12819095703) (lf 524295) (lf 12819095703) (lf 12819095703)) (lf 103916399665325) (lf 119311441666201) (lf 1859795)) (node (node (lf 6715398561535624495238) (lf 10201071640) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 125907840311491) (lf 1144036915530088606) (lf 8121098305))))) (node (node (node (node (node (lf 1204357) (lf 3195139) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 10201333784) (lf 22542605918217) (lf 22542605918217)) (lf 125908377247941) (lf 6510321745)) (node (node (lf 1450129) (lf 3547567) (lf 1450129) (lf 1450129)) (node (lf 35737416605737) (lf 138550948364346) (lf 35737416605737) (lf 35737416605737)) (lf 1053955576194228418) (lf 66528037642341)) (node (node (lf 84628054252200188107210772) (lf 3383707) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35737953558581) (lf 139653278580836) (lf 35737953558581) (lf 35737953558581)) (lf 46734814781461) (lf 9298240007368016167116)) (node (node (lf 35736342749209) (lf 14228185172) (lf 35736342749209) (lf 35736342749209)) (lf 139100905971885) (lf 136903761928345) (lf 8121147495))) (node (node (node (lf 1220741) (lf 3326221) (lf 1220741) (lf 1220741)) (node (lf 8560118009301034123400) (lf 11275075624) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007083520195) (lf 15772442819)) (node (node (lf 7748434236364146507923) (lf 3424599) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 119860189937736) (lf 12282405043) (lf 12282405043)) (lf 1695823) (lf 136905372803301)) (node (node (lf 50031738724379) (lf 12080685108) (lf 50031738724379) (lf 50031738724379)) (lf 66524279021593) (lf 1761367) (lf 132507192090799)) (node (node (lf 15235113123) (lf 16644104312) (lf 15235113123) (lf 15235113123)) (lf 69823216672815) (lf 990912328639266970) (lf 136904768684216))) (node (node (node (lf 6198790635083801870468) (lf 3195163) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3020251173) (lf 125356405981236) (lf 3020251173) (lf 3020251173)) (lf 99135164195684672269221896) (lf 1062977070778040484)) (node (node (lf 117110136316053) (lf 3457381) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916265447603) (lf 136353669906516) (lf 103916265447603) (lf 103916265447603)) (lf 8781650092566125297862) (lf 130307900137643)) (node (node (lf 1286173) (lf 1089632) (lf 1286173) (lf 1286173)) (lf 33539064487963) (lf 999917878962176198) (lf 9372022478413690945710)) (node (node (lf 125906229436579) (lf 13422960712) (lf 125906229436579) (lf 125906229436579)) (lf 35738356162593) (lf 139103053766813) (lf 139104060407996))) (node (node (node (lf 9961593105864873607174) (lf 3506485) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3154468903) (lf 15704965174) (lf 3154468903) (lf 3154468903)) (lf 8560226109437932765320) (lf 1071984270166999238)) (node (node (lf 84023517546408279781031942) (lf 3473779) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 93696104703966975552176150) (lf 131956025983066) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 6107619411) (lf 132507057873125)) (node (node (lf 2080595991) (lf 1187975) (lf 2080595991) (lf 2080595991)) (lf 855786745484361882) (lf 66526963769429) (lf 1007735)) (node (node (lf 88859811084653856798556166) (lf 16107315312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 46734143692867) (lf 69825364451359) (lf 8523817025)))) (node (node (node (node (lf 1335431) (lf 3260675) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678565896) (lf 131951596797976) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 8412670172895966150788) (lf 6913040483)) (node (node (lf 3422724115) (lf 3490121) (lf 3422724115) (lf 3422724115)) (node (lf 132503030833321) (lf 14362001472) (lf 132503030833321) (lf 132503030833321)) (lf 6241787981) (lf 62129453998121)) (node (node (lf 101715094462613) (lf 1105925) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953558569) (lf 138553901154406) (lf 35737953558569) (lf 35737953558569)) (lf 12544200349672429617172) (lf 9298226494919463764140)) (node (node (lf 2617548835) (lf 14630838362) (lf 2617548835) (lf 2617548835)) (lf 1135011022429913244) (lf 104576584825608357357961290) (lf 8523800663))) (node (node (node (lf 73735) (lf 3260687) (lf 73735) (lf 73735)) (node (lf 102816082665643) (lf 131952670539816) (lf 102816082665643) (lf 102816082665643)) (lf 118211393151171) (lf 13134568226422340206660)) (node (node (lf 46732801122323) (lf 3359067) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550856883) (lf 15705112648) (lf 12550856883) (lf 12550856883)) (lf 6375989319) (lf 136904835899561)) (node (node (lf 10404368998033204142098) (lf 12483338298) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614297257) (lf 103366625961301253300994070) (lf 140203907735759)) (node (node (lf 55528088969251) (lf 17046757502) (lf 55528088969251) (lf 55528088969251)) (lf 105015911309471) (lf 68725987057755) (lf 8389615675))) (node (node (node (lf 368645) (lf 3211559) (lf 368645) (lf 368645)) (node (lf 11611234469) (lf 136351522422836) (lf 11611234469) (lf 11611234469)) (lf 119310502125765) (lf 1892455)) (node (node (lf 7822230218758660702340) (lf 3408231) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447589) (lf 14362083414) (lf 103916265447589) (lf 103916265447589)) (lf 62128917192777) (lf 1071986469458690250)) (node (node (lf 10805813403) (lf 15436128358) (lf 10805813403) (lf 10805813403)) (lf 105016045559987) (lf 999917328870719638) (lf 7584211025)) (node (node (lf 6641602578041397330052) (lf 14362484822) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 6644392003) (lf 995415378645057692) (lf 140203773386943))) (node (node (node (lf 1302663) (lf 3424567) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 139650191573046) (lf 11879702699) (lf 11879702699)) (lf 1663051) (lf 1071983720075411622)) (node (node (lf 118209782161559) (lf 3375481) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957911) (lf 15301640288) (lf 101717107957911) (lf 101717107957911)) (lf 6107586579) (lf 139104127639781)) (node (node (lf 86441664369572614550798358) (lf 11275395112) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 33539064504365) (lf 66526963769417) (lf 1007715)) (node (node (lf 100617059377319) (lf 16912621692) (lf 100617059377319) (lf 100617059377319)) (lf 55530505183301) (lf 122610245099679) (lf 8389599345)))) (node (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (node (lf 101716168335497) (lf 98967321215016) (lf 101716168335497) (lf 101716168335497)) (lf 56629748359235) (lf 6913024035)) (node (node (lf 10403094675) (lf 3375445) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 15435874368) (lf 1466419) (lf 1466419)) (lf 15906480331) (lf 128108608659657)) (node (node (lf 119307280490633) (lf 1187845) (lf 119307280490633) (lf 119307280490633)) (node (lf 66524279136297) (lf 16913350780) (lf 66524279136297) (lf 66524279136297)) (lf 121510599237781) (lf 62129856897103)) (node (node (lf 6644097059) (lf 15301927012) (lf 6644097059) (lf 6644097059)) (lf 35738356244535) (lf 122610379350219) (lf 7986667575))) (node (node (node (lf 1122439) (lf 3227927) (lf 1122439) (lf 1122439)) (node (lf 129205167038635) (lf 100067638165556) (lf 129205167038635) (lf 129205167038635)) (lf 7896134315035445444742) (lf 13134568226422339960868)) (node (node (lf 46732801187861) (lf 3318163) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550824083) (lf 139651399532616) (lf 12550824083) (lf 12550824083)) (lf 14966989007) (lf 132506789159081)) (node (node (lf 120409073885339) (lf 13422862408) (lf 120409073885339) (lf 120409073885339)) (lf 136901614280857) (lf 103367511432038389123694614) (lf 131407411994799)) (node (node (lf 55528894308389) (lf 12080021521) (lf 55528894308389) (lf 55528894308389)) (lf 140200551833775) (lf 53332555767885) (lf 2072701))) (node (node (node (lf 1679505) (lf 3457321) (lf 1679505) (lf 1679505)) (node (lf 12685025453) (lf 12214337590) (lf 12685025453) (lf 12685025453)) (lf 119310502125705) (lf 108203214782563847118569510)) (node (node (lf 30238247673875) (lf 3539303) (lf 30238247673875) (lf 30238247673875)) (node (lf 828761849185206420) (lf 131955757547606) (lf 828761849185206420) (lf 828761849185206420)) (lf 132505178579145) (lf 1071985919098699946)) (node (node (lf 10805813397) (lf 16107217008) (lf 10805813397) (lf 10805813397)) (lf 103916399583387) (lf 66526426882133) (lf 132507192107185)) (node (node (lf 8412526040113757855876) (lf 1187936) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 15235326147) (lf 1826911) (lf 140203706269886))) (node (node (node (lf 1695903) (lf 3359035) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 117660227125306) (lf 11745452199) (lf 11745452199)) (lf 120410282221763) (lf 57731273498697)) (node (node (lf 118209782210711) (lf 3187075) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015642841239) (lf 16643981408) (lf 105015642841239) (lf 105015642841239)) (lf 14295916691) (lf 139104127639725)) (node (node (lf 10671579287) (lf 12214919222) (lf 10671579287) (lf 10671579287)) (lf 35738221977629) (lf 136903762043093) (lf 811059)) (node (node (lf 127005338427555) (lf 98966247473176) (lf 127005338427555) (lf 127005338427555)) (lf 117111478853827) (lf 140202699579551) (lf 8389533761)))) (node (node (node (node (lf 172037) (lf 3227913) (lf 172037) (lf 172037)) (node (lf 101716705222793) (lf 109962437656616) (lf 101716705222793) (lf 101716705222793)) (lf 56630687883331) (lf 15369789603)) (node (node (lf 12013723795) (lf 3490133) (lf 12013723795) (lf 12013723795)) (node (lf 3557187603) (lf 16912449600) (lf 3557187603) (lf 3557187603)) (lf 14832738501) (lf 132506789404841)) (node (node (lf 7969822186296669536392) (lf 10201636888) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339638497305) (lf 139654083887216) (lf 31339638497305) (lf 31339638497305)) (lf 990910679573217428) (lf 13503584177088541343790)) (node (node (lf 15235063971) (lf 1917063) (lf 15235063971) (lf 15235063971)) (lf 35738356211759) (lf 122610245001371) (lf 16712007896))) (node (node (node (lf 1122313) (lf 3473689) (lf 1122313) (lf 1122313)) (node (lf 837765199746654370) (lf 116560312827956) (lf 837765199746654370) (lf 837765199746654370)) (lf 1646665) (lf 130307497681093)) (node (node (lf 99516339626131) (lf 3514795) (lf 99516339626131) (lf 99516339626131)) (node (lf 11363464596172608782356) (lf 125358553464916) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 16040714443) (lf 9150666052579047833768)) (node (node (lf 120409073868947) (lf 14362386518) (lf 120409073868947) (lf 120409073868947)) (lf 1116994424628641944) (lf 122610110881991) (lf 140203773452463)) (node (node (lf 99517145063587) (lf 12483436602) (lf 99517145063587) (lf 99517145063587)) (lf 1144019321196298398) (lf 121510733455565) (lf 16980476124))) (node (node (node (lf 1417373) (lf 3375413) (lf 1417373) (lf 1417373)) (node (lf 15906349229) (lf 119858981978166) (lf 15906349229) (lf 15906349229)) (lf 128106595131529) (lf 131407277777063)) (node (node (lf 47832447000599) (lf 3482023) (lf 47832447000599) (lf 47832447000599)) (node (lf 30239992635415) (lf 14630518874) (lf 30239992635415) (lf 30239992635415)) (lf 5839167571) (lf 62129722662957)) (node (node (lf 14832345237) (lf 16912523388) (lf 14832345237) (lf 14832345237)) (lf 855787295844221098) (lf 53332287348761) (lf 8892402629997261095088)) (node (node (lf 56628003282983) (lf 15436226662) (lf 56628003282983) (lf 56628003282983)) (lf 14161633475) (lf 53332690001951) (lf 8523849825))) (node (node (node (lf 401425) (lf 3277119) (lf 401425) (lf 401425)) (node (lf 16040452263) (lf 126456320278586) (lf 16040452263) (lf 16040452263)) (lf 129206509461699) (lf 62129454243881)) (node (node (lf 7896026205551489900678) (lf 3416479) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 828762948696850582) (lf 15705342052) (lf 828762948696850582) (lf 828762948696850582)) (lf 14698569923) (lf 139104396091597)) (node (node (lf 14966579351) (lf 1105984) (lf 14966579351) (lf 14966579351)) (lf 103916399665309) (lf 136903762043033) (lf 1859763)) (node (node (lf 8486285992611741450374) (lf 109961363914776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 125908377182403) (lf 1144036915530023070) (lf 8120967233))))))
set_option maxRecDepth 524288 in
private def p2027776 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2af42538aef159e1dbc3b387d10bae13043438b7915ee2ca40c783130f360fac47a862f16fb204c4634b7995de1dbc4a38b7916fa1ae43188a2703a206dc16c8a448797129c1ca8acf0f021df43b783cb09ea0f6c55e87c30fa216ac0af85d7031e1a1c5bc8b7d0c5e18c41f881ab15520b6435c8a45036e289a5bec7730ece23044638819102621ac44e8b7f15521ae45be8a27140e0c3c5c0c0df05c92dfe3b883f10aaa14225bec7730ece161c35086b90f462bc4513830516f707841714b798ee61dc43b386670f3e1e845788551060a2de4460881910d6228c172852d01be1074503858715512de62a887710ede1d9c317863107e206ac55482d90b0e291450380df016a2dd6298850b16cf2dd445146878ce219cc3338af0831f2b3c3b9876f0ece27544c8894515ee2ca434383130f3623bc4788819102221ac46182e505c618c407080e303b2063c002866f100e2d9c5784b71928e264c23a823d16ae11e456f8b590f622bec1ae87d296b3251c4c98475047a2d5c23c8adf0f5a2be40f18b7896af11d411d823713ae264c4a38b5916e22bec3d587b115f22b7c09e813f026e01ec5ab8b4d00ca1b3c2e284c50b412dc65ac8475047608dc4eb8993128e2dc457c87ad15be04f409f813710562d845ab80650b42128c3674b7183c61f0c5ac89d7128e05545a681e30f812d665b88b590b522b7c3d887d115f52dde3e08af896e311d40f18b590b522b7c3d68b7915f12d660f18475047608f411b8b5915be1ec43d68afb15f22ddc5b88b798d861f025bbc6c50f812dc63e98b5d86b21e0a5acc9d71326251c2d3882b15f61eac57c8b590b8e01920f1c475047608f44eb8993128e0d5c5ae8afb03c62be43d68adf08f216a4415c5f30be201ea0f1cb5d15f611d41a8835506d208f411b89d7128e0e141c08b6f00ca2a4c0f1882a96d7204443082be90571e0c36587d2900718843c141e3891629144eb8993128e1df459d86cf159e1c4c5b087230e66059457a8af10f7e1f542d585c9093e175c0bf8abd16f2078c3fe8af683cb204444c850a83c72dc452287710ede1d9c4a38991128a2dcc5778b7715522dac42f886710322054466882b113e194c20f81d9060629840f181e503c2200c51380050d7202bc3cf85510a152de6182830705fa29825bbc771083a0fc42aa882b0a122dd640c889696e7192c32286af039d2dc633886730c8a2bba5b5c773057a0afc0d580b50c96281c5778587036e1e8c19c8a2690571dc43b7876716e1200e3b987710ede1d9c4ea89911006201c4028809104220ac033842116d60af442f881916e3228c466852d0ca22db62a886710f3d2dae3b9876f0ece27544a281ab0c962bbc33981b90ca2014446680b71032217c15f4b679012079459f4b53800a06e45a94b5d88ea0d5c11e823713ae264c4a387ab0f622be456f838500ca2d662e285a708f3140427f801888eb275c4a38b5908f21df43bf836508ea2d7457d87ab0f622be456f83850706169c5b2c5c500c92d7623a8b5908f21dfc1b283670efa275c4c98947076a0ecc5b0807b0da62dbc57c87ad15be17c42d4447596b211e43bf836506ce275c4c9894716ca2bec1da83b300f611d42408b6a88f32d644eb8993128e2d7457d8b7116c21b5c23c836506c60ad415b8b6d003111e64c989d716ba2bec5b88b610dae1b445ac894716de11e457c87ad15be120403d83b316ce0d9a5b8cb5d15f62d644eb8993128e0ed41b183670f020ad415b801908f21b545b78af90f5a2b7c2f985a896df0e145a6447993ae251c241847916d72b7c3d68af9070a0e0c0324b5d96b2275c4c989470f561ec457c8adf16ba120c5b2836516cf0ad415b801896cb1eac57c838516cd2d7636a8b4d070a171c1b287810b4d2d664eb8993128e2d640a98b5d027a04fc5ab8b6916c22bec3d58b6715f22d345b24b698da21b5c12f849700c92d765ac815313ae251c56f8b690f5a2d725acc9d7128e2d6409f813515be1eb457c8b63969a1f025acc94713262d5c5b582b506b600645ac8adf16de1ec40bd87d515f52d664eb8993128e04f409b8b5909062d3436b8af90f562d8a5b5c94713262d5c4eb835f02f22dac36886d7092e2db400c8b6f026e1204032807b04ba09f40d44b6f95be050c3d681550f862be25b6c9d71326120c23f8adf00f61ec41d98afa96d705e44eb8993128e0a0403d8739097e2bec5b287ab0f622be456f813716992da656f87ad15f22d944eb894702a60e0c032849515be1eb43df8af896cf275c4a387ab0f622be456f838308f601925b2c9d71326251c36a86d30c4e18a400c813f02722b7c3d88b6395f62d8639d873900f52d7e415882380a220244114b5d969a2be25adc80300092d6631384830da92d5e313862900312d560028b5380a2200c47b882096a3241c4354b4f919a19425a6c6f70dea01925a5c4810be216825a4c77f166d2d1e2168546968b0fc45544b4383c607945a0c00500ce201c47c882a967f20ac0334b3d87ae0f4c3674b3b89f613f400c4b3981de152a59bc1f30cd52cd6063852096670c7452b4b31864a2862597cb2d14ae0c7451b4b2d861a0c4c51d4b2b96562c0c586867316352cae5958afd0cf62c02595c6750d0e2c2a594cb2916562ae42ae8abc9657159c2ab8ace96532b1c56c855315ed2c9e0a0800700c9) (ReplayFast.packedGroup 6 0x1ab4490893112aa25344a482890c1e083c319885d91862152001c345000520de2618762868b30dc49842df8bea08b639e87d0809b10b43334003809a059c000890d05be0b7407388351012211c097812d127a2ec406a8023003a25640018395068a307c492822d101a0c1418f89210f421e8c33886b90d6a15dc49a8955128a24e42678bb517c61132406c021003e007408682c50733312441e422d81aa0b7c4ac8003072a307c4928001009a059c48682dd01ce20d44048847025a0d1441b880d105a24f448b890f122a008400f801d0aa204141628861102221543d1832f124224c41cc8c1700ce25842538c39129a2f54107828912aa013e3e98bf30fa9000e4ac804d02ce000448682df05ba039c41a8809108e04bc096893d1762000c027822d1261098e13e807a845b0c1419189210f421ad461e8944809f008c00f801d021a20f4408886111322f3c4928c0b0aee251449c85ad0a1d000e02681670002243416f82dd01ce20d44048847025a21745d881050aa2256402780031262302c4928bcf05360dac42f88611032204443b888306960f24131822c85bf0b7c498437b90fa0dea625c79f184f008400e86710d72309a624c8ff10c1301e011801d0ce2301c2268c41899e25525d4c57b175130e6620855109e2152c4a2842d1871311e44588c391fe230a2b9c57312b13116380806498872d444294841917e210216fc93d187e0b7a620c9390ad2251261fc57312b215443cf89450ae224d43598c3d9002255261dc6b30f3d30d62a88c3497532ea43cf4c398ae224d261ac79f175224d4618c57112892ea60ec8ba91861211647b8844980f1a6c35a8c07129930c64a686b9180f07844904b618d722f7a2b9c57312890b7e49483111762035400f801d021a20ec41e883f10322044409886b113222345b082df187225743f98959186a0e54011801f003a30c4171876b0f2a1434603894c9863245c4878023003e1de41508c3098730e5449481250046007c61c89610f221f9c1718959052e1de414c82a10a1a2494496893907020d945cc827903020f0a61cc023003e007461c876b0f2a1e2c286894d12b2301e49c8577180d30e61ca8917121e008c00f82e3186e1de4150895918631434496893916ee17d45cc42df85be0494618883d10222264011801f186e25645e58577128a24e428785ab0b5a250427c85ed0b4530de3ff8944986b1f844b04c3392ba1fe44a24b6196c230c64b08c2f8fda2512616c8f9108d2f2e41f881310ae20f440888610042007c3d1879f1856248419a8bca985719c4010801d03c2083c4a682890d3625525b0c917121e1f4c3ea85f716c12f4e026800117a530a635a8954984f082c4904c218046007c6104c258892248420e81f31299308e20380649843137c2864c1f854e0cb417e4c1d9026215a5b0cb6112a1306e3bd885f120e238260cc70500c9305e0b3804d000224341ce83a3025a039c42388f91069305639487d2982710cc2a748fd91fe23f2608c90510bd303e2bb87a497af0cbc5eb4c0d8aee1e8a605c32d0f452f5e0f986a305fe2f5c2198b48976b008c00f8bb4981315dc3cf4c0789e2152c209842d126a1e7c3388448980b15dc278854a97ab19c45ea4c038d462ff2600c021003e0a6416082e317ff2d4442f4bfd866a1e825fdc811119d2fe619787a097ef205c4344bf58e521f425f9c5f70e6201ea5f8c2a706520bfa5f7c815113d2fb62868beb918e237c44e4be985822f9e44f8be5917e219a5f1c88b17c323fc44c4bdf866a1e925eecb7d10c92416483890497b717b42a74bd98c1e18ca5ebc90f00360acc158801897ab1a145df893497a704b43da812e97a3206443b4bcf85362f36010801f058121665e2885897970b044924bc98d2a1e7a5e3c449178b20544474bc38dde1f025e0c5810f3d2efe2bd879e977b1e1c3cd4bbb8a5a1f3445388f312152ee60c58930976f10b43354bb589c214325d9c4f10aea152a5d8cbad12612ebe153832d05fd2eb60c5894497571a6c3cf4ba9885a1a842bd866b0efa152a5d3c29b06e60af25d2c2990612078416086551747217c5d0c90711992e7e24f8064973b0fc43194b9b8c1e18c25bfc49516fd2e6627885770a912e5e324864709421bf40324b958c92191c2508408971b130c5c64b938e7e130c03d4b91847a1b5a5c7c1ed0d4619aa5c6c28100f5063e0c78af2971708e41b34b89860e19cc3b78767051207840db8653170f08245c2c8cd1707241c4294b7f892e1efa5bcc22f06c52dde1da83b300f52dc630f878296b31cbc3e84b5781c603845a146c7940e02d4522468785c6194c23cc87108eb237c46943cb876a17dc3ec418f87962be423a818f0d8e08dc4eb894708f20e1403284950f7d11e623a818f0d8e2ddc1e5c18f08ea08ec11e823713ae264c4a387ab0f5a2bec56f8483090211ec23c801900f601941e5813f056e0ed40b083608797063c23a823b047a275c4c989470f561eb457d8adf090620ac00c81e3827e168a0c7c475047608f411b876f13ae264c4a381e316ae1df43c08b3b08f22b3c56f87b10f5a2bec57c8b590d9e1b645a686ef0dd22bbc57a8b7106c20ed41d8807b14c22a4c1e58019013613dc55e818f15520fc4344862f118e204c44e868716fd063e1ca87ad15f21ec457d818f0d0f16ac3e1418f8db2)) (q (ReplayFast.packedGroup 6 0x502640c7130fa131fe26f850a98fb07e43374c7b83f219aa63cc4870b5122163158782902f205c4424c77865a0a9c169441587d210542244c75852e0a9c4dd80df072e0b92639c1e10ca931c634d87a098df21ac483883a98db06240588106900f23e44034b5f96be019a635c0df05cd31a6406844498cf0a641724c6581562d0a410c82100a1318e2a8857b0b0e273c4d88c6189be317e05a850a98bb1a9419389b498b70fc43174b5b97da18ba402c80516b5316620e852c98af02d415f4c5587e2314e3178beb0a1131465ee8630989f1db405a81b7063e0b021c7c3d30926103a1c6c38f00be0e32626c4f30b45312e3e187c10b96220a622c09f01f131060f98226987f127424c8644987b1cb40fb866898732dfc2424bc7886a2f1a61bc49f081130d6554857b159d30ce24f840e980f301c6188a1f0d162aaa618c68f0d1228a2617c72d0ec530ae01c803d0a9e262a614cab70d1a2c1a603cc071601309e3388029005624dc342868d129e252c610c6190c91305e18f80410219301e558868d145d30066008aad0d1a28aa600c6770cf2287a5b2c5c716c92fce25f84b30ec52f5e39784d50ec52ee6215866690c32ee44304bd38d3a19a25e7c1eb05fd223646f888c978f1cac3334bb183f20bfa4b0c7290cd123c65f088f08c0f096c0324023866e1e82000c9590c0e000448e89170ae619c4011801d0aa216142c3857f127224d44a2893d12c23082494c819114614b248bc3050f41181e4ac8001123a181c4928bc7127a24a4011801d0f4219c43d185510b0e245c49a894512c3226444e88111026222c4638bb1089924a6010801f06620ce4494893112420a64160886110ce204440a8855113e25843cf89178aa2161448b4bcb8e461f425e3c001123a15fc3d18001123a15fc30389250042007c1988339125224c449082990582218440888550f3e2586010801d0ce225825dcc8ff10a92ec642d8c40975b241c46048a791e6229a486cb670a5920d648388a28c0f2434000891d066e03545d687a1128a1e8c2c28587127224d46108899113a20444098607106a24a25d6c001123a15445d4c3370f452586615820a922b0a24107490d927a000448e887f866e15fc3d148779742230242dc6710d361a9c4a68bf3129120be41788dd10fd215e0ec865690131c041c387c080070e241c380028693107432843458c361e0a000c0010689000e37f80648003000c06a834901be24a40008809124a215c18d893090af24a440489250ee6008400f801d05822184408883d108f2ec40864809979e007c00e8945106a204c41f8808906b215c446891480030d2406f8929000603545e78000901b233448388888003000c06a834901be24a40008931175a008c00f801d021a20ec41e883f1032204440988af1132215c4468915124a203441a836912ba1f0c2d5850f127217044a2894109ce17642c9483586f22032404cbb902190d2649e800301aa0d2449885730af624d44a28305004600741888323125224845eb87a1129a19c435a86af12aa25242678bf3188e11322b9c3050f450d2649e800301aa0d242b94607911621540118021003a19c4603820b089a24842678c28869325142bb89390af624d44988023003e00740c5810d0fda20f441f89611022204c44c888d0a1e16b43038941088e13e42f683488ae724c406a8003127a15cc49c8023003e00744a2818b021a200441e883f12aa20444098899111a1e7c28786710d66181c22689348ae7007c00e8573102620fc5d6810c8ae71e7c33884f10a96104c011801d10ae2234224893510ee309c5d489288ac70f4421c43498826153a170c3810f89049609f8366820b1bec03240e7902e216a001cc3f1261000606a8bb10006000406f89291262039c0828c3712b104164988bc70ee6008400f801d021a20f441f88111026218442b888d0582245449240e78ac600061a2810502ce000c5e98847101220d4486800101ce24f43b98bb1024a008400f801d0ae60434170883d072a0d24408892d10c20b0449282a912620d841c08c328ae70c4449842e18ee2008c00f801d021a20f440888990a1a24e42bb89310ee61d9c41d881910d62f2c17141058ae6000c06a816717a6211c404893d106a243400080e7020a305c4928c010ee6008400f82c110c2204442a8c31126a0b846138c2498031d9c61a8c00984b15443cf4c1781aa000c49e8c39129a30c449a81050aa2059c5e98847101220d4486800101ce04946128395069224b4154893106c2305c1c0896112ba1eb43ea85ed128130965b089210ee61d9c0f082e310d620644298c4a8007000c1a2c34512b12fce011802117b12f56202864491071bfc62240038006037c4948bb10ac603544418bcf92622f1e1828023003a0c6c191892512422ebc0f987a1129a19c435c8793126a2f3c20e8bc711a92f3e33881d903e61ae4357894d126a252420e8bb58c1e195248bcc211271220e081801f003a043441f881310ae223448a8925101a245c4b088831261245e6178930922b008c010801d175e0cb40ec87a10ce2309c1058c251269220e293812506d221f4496836d06d6257449282a7175e0cb460587c303b21e8416a8517184e162243ec2af07620d822b1c0df125215442b18561020a256449a88778046008400e87a30f3e0cbc33886b30d42) (q (ReplayFast.packedGroup 6 0x32ee1578782918b23cc46249cb8c1e19e44e54875910e21d265cc6cd06cd32de0518140996b005421980f90a9d32ce39987d099630a9c3c14c5b8c1e1b6c62d4caf8a5a1944656c475115132ae21c8015002e0f74654c2b90f05329e1c083ba994b1a543344ca3899e111264fc2ad0f0532662788546992f18640e586990c91324e44f8be597ca0afa631c0df062232541d1881305c92d5e00980170a0527ce5a88896939f0da43e048a385ca2d5c171482d905a019a02ac9d700a601544e789f280ab1f4402a88a2917b1c4c3b0406d917e22f2034c015027e31e2029c05317f627ba02ac72313c5014e029805500da01a42e085fa97f7275c3fc89c297071dec1058b8311c1014e02989f317f6318c4f74c9185520d8263ac0c70245318e3ef89d698bb0cc40904bfb80aa01b403485c10bfd014e0298818975b0a6415e49e786d21b643e048cd872a1f4a40cc9e71032275a435c0a917590cfe43588cd05c6194c02bc3950e261f4a029c05300ae17b462785d2867b0cf4063833e975b0f9429049eb90221e0a4efc1b71735276e5d6886a80ab015c029805513b617b42e749db93e6275c4e7c7ed1385272e0db8632938f1a543a249bf8db218ba4dacba1112d24a605a82c091a30784329486f83c21dec329881597f6238a193c8f310dd03a647988d080d706dc15e8bdd1739015603680690c02015c02985d500d201b42fd859713ae0c9c64f85d701d201544f587fb18b901564e589cf13ae154c26f85ab010a020c034896700a6246c40a805500260aac15880d1137226ec080811b136226d42c440558f421dfc4e785530b56259c48d892913b6278c02a873313be32844e384550b0e11741f189b11922006202ac77f00d601543e986d706b208fa494c6a71147279c40cc801138520563bf89cb139e275c2a9806b12ce1e7440a858700460cc419c89c3138e26ec3cb8819114607f449489db0c8e1be4651492989be32841f889df0a1219ac44b84131251228e4e3877f139e272c03689671236005c0d18437172a19ac4ed8ca113bd206602a891b033a073a40ac3051396273c4eb855309be26c42c488151372325c15382a9137626fc4e18c95102631d240ac305052e137c63180b5112e227c40c88151146219c64a82bf13760abc64c4c9189be0ab415989b9137626d66498c62902722ac45f887281d3327c034806d0bf6166419385d70b5603a208cc1190226029a408c013002a18aa348c8a511fe238a074c783138620444f580e91006278a074c60d1396273c4eb855309be01b44b3891b13be1e4c348861d0c3e10f400c8c91138e162420e852d114622a440c8813112e234c63f80a9014e044c07487a1137619c4357865503c226d2648c089010e020c35684670c7e1d94651469193be272c4e7855313b632844e386911921328e40089e699431e4c26f841d07e214b45b38508992302240418c9107ba0f5c2334c918112020c036896700ae246c21e840f08cd31764f38c4f9922278a5ecc2a716eb18643c14327864e27ac408cb7513ad0c9e3d18327139e272c2eb85ab010a020c029891b060a31744dc8811136204741988339015203444dd89b5002a1e5c14c879f1396273c044808300da259c02b891b17b2276c20781b70582219c40a889f18fe15544e386a1087a11925ecc4df0d5a1a544e389df0aaa1074486c90d18fd204662e89b9060a137c2ac80b518fe225c44c889d113e20644088813102a228c42a88c710ce32544dd832f138626d43cf8bd90a5a1e4c62789df0d2a276a5ecc67117b2277c35086950d36271c4ed89e7008206dc48a4bd98ce2104c0448083083a271c356846513b60f940db8bd8992b1e5c64a4c5d860a137c6058c97066e0cd44dd89b1136a270c06f85590a62228c45488191026214c44b88d30f3e31744e380411942323c4ed4ca18ce21a5435389df13ce078464dc28904193176338808901061ab435089db13be183c0f085090caa0f9420984648d23200435989e6864f273c4e585d70b5603544eb855316ea27ac19387a313721a4418289b1016a31fc4e188990316204441e810696eb1ffc4e1469193720214041805312361a44074833101a2048a348c0d51396273c26f8089010a020c034896700ae246c4dd81010f2e0a640098015012a027404f8123060a0ce44da89c30d2221cc40a88ab0a6214dc2aa8413138e11ac356840f08c91a46035805505ce0b940f0839507460e5c4ef89f3137e1f4c1b3873304810c9e042808300d2259c5ba832713d6302c07f833702450c9e06a89cf09be0224042808300d2259c3c485570a62228c40c889711de14241f2832701fe048c18283330d210c9e1f289cf0aae1e2465082ad002a03a44d88ca318ba271c1f889db05ae072c4da8327193531764e787890112020c036896708da1194338843d18ba1e6a651c08901060c1419486918f3626d4338869108da271a650c085010601a44b380fb02020cac0914b7581aa273c0348967015202540808c0b13d6155c26f878916e9327e02b80530b2a173a64ec83511dd326e348879a9933270c1b589be992f1e243cb89eb065a26ea64ac0df0a61324e44b879701be20644518530990b321415f4c918112021c39186e90ec1323e1f88508991b0da415e4c8b89be1422644c19f0f05321e1978c40990b20d442f4c838a02) (ReplayFast.packedGroup 6 0x296a623ca8b14b20e661918398911f0fc4020888f089122664fc89fd061e0e62447c88b111e23fc45f889911aa14243b5865098572b045718aad141628ac27083f1008230162848be30891231e38986d90df21d4c3d08305066a2bfc66b8c01145a30141cc8ac1155a231c5054c0594b629644fc88c787e201043178c4708910e663ca81e1198a194219fc89f189e149c2f684f90faa1f445e58c2b0e6201ec0bc817d0b4616a42a785c519e10596288889f19de313c29382bb02ca17b427c87d50fa230ac5bb873100f60ee40be8caa82cb0aec2888cef07320594463800f0022244c4cb86a70df21e843cf87bf0f8215dc0b08c37067e0e0c2e785750936073c10c8764918f227c627804f0a220e640b2889f19de313c5bb833f0f8220ae37c8afe8a23227c627872917ea2eac34d87d30bee14fc33682638076098a1ccc89f189e1ba439187c10fa60e641a88b770da6004461c4165913e33bc6278cd702ca15dc3cf8cf519ee19c435a836917ca1444602882a82cb227c6778c4f02ca1b643e088c7067d059644f8c4f02ca231e4638be58e62234e1d987d2918f267c4154165913e33bc6278cf7067e339c2a8857f0f861f0435a85ab09461e8426c8305065e33a40b2489f8bea2d620b2cceb133e335c15d807b02ca17dc3ea87d102fa1c4c65584dd11a6231c55783f10cee142453f8a0b152e227c05a836b17c9234e6758a75151a2aec55189c9130a24e45608a5b14020dac3da879511a61dea463ccd7118e237e1f88aae918f18bc46388df113a142428784e1016a2812674c28d0e621d8a673ccf70aee33bc19f87c10df21ba436c87c30b56313c673872917ea1a6c3e9853f0f42199c3368625007609f417881fc99cf30046748cf90faa2d642888ced18020ee46734ce98e6233a43e94cf98bee17d46764cf799de0cfc3e086f90dd21b643e185ab189e2eac3cf86710d6a1d4c3e887d30bda17d42fb8cf519da33a61db8ceb19d2339e66b8ce699eb13c46258cf3804e00ac2904ce7945a339c0db8631118e237c44e8cf306d62a445468a93191e2a2a679ca7514e629ec53c8c8f8aca13846474ce994fa2a541b5829b19d133be2bd8c3a867f0e64398872f0e46313c293833f19de17b427c85c50faa30ac03d817902fa16a42a78cf187b2121a677c33f02c2313c1cc872f0e621c8c6778063133e01ec2fb87d502fa2e642e74c05807200f44bf8983180a25ba677c33f02c20aec1c54ced933e01ea2bac6a70c990cfe62783990e5e1cc428885270f7e097c37c86ff0ea61e843cf83050afe15d419f4ce187721f522bac5ed09f21f542d1817902a62c9a288c29705360a64670433f8f3214442a887230aea2bfc394836907e20cfc5718af1141613842d680b519261422671c75519c50e661b48c4f0fa21f4c2fa85f719da1e843cf85510aee15fc2bd8399065e0eec1398ccd8eba1d8c37f84d887330c1415d833b05ba0edc666807b053625fc4c1899312de261c4b58041031602d40868399057d33b662787d30fa217d42fb83690ce21a6c35386b30d6a1d6467682dd076e333403d829b007200f44cd897f1306265c4b7860f180b0c640358c05130d33b61b483bb04e61d8436c87bd0dd2333c6728ce919d70a6c14c8a5499d32bfc673ccd7145a339c18c830914ad339e66f8ac100d62ab2672c4f10aee147a3acc75919c7136424d87be99c3333441580390076331c4bb482b80f62ddc4154ccd92f6295403d8869877220ae2fb87d4867f1efc3a987a1060a1e7c3ab86d90e521c8c66b83690aea19dc1f8806b0c5e2304463890711be219415f82bd016a06ac4b5891f13ea0124197822313f207643ca833e8aeb15443df86ff06d21cc43978723126e30d44c189ff110602d40a982bf105621a4553888709c216b4450850a8a231ca439787310a2233343df8ccf0aea1d4c3cf85770e462b5266fc1b719b6277a2bac9a715b201ec278851f0aea148a66ec9a700f515d603785750bee158c3ea8cd982fa153a666c723158532ae655854e98cb005400b8ca891a719dc3ca88e711c2237c48388c711a6217c31786510ca60afc1f4841b18c914463918ccd0a222b0a415c82b11ef168c2d283df090d1446394872319ae1cbc28888f70f7d335e3078b0891ef333c37f84f30a4600ac66a88830a4b054c2d345118e261ca4391872f0f7e336466785110a4a23dc584485d90ba082a47bcb150b02154447b8ae4902b1dec40a865091ef2abc20e8677195e176457945118e261ca439187bf0dfe1d4c36c836907ca00ac44183850a221e4c66b8cdd0f3e2c52414c8f71051337655785811629144601583e505762c3453f879f0f42160414d8511060a102c00a801707ae1e0c15c832f145630040db862f19b72f7415e4cd9999e1bfc36c84dd0ed6139c29183e50056220c66a851f02a6169c6698ae319af107433b887699ab0f4c2434cd395d2160455348778ca221dc3174ccf804e05744414ccd8e462bfa348c77b0d2214b2001c7bf0f86333400184f1199e220c668c0270056148a667c4f102ba0e2428f8577149d000e49f80031481333651f893b0005236e47b88da99970a6c15e4cc98a122fac3194cc787620c0a657c793195d331623c82e2998719cc1f8844517c61422660c299170132fe339862e969f241c5a7489b91e6226a65ecbeb0c5d)))) (q (q (ReplayFast.packedGroup 6 0x1f40224043805e010a022c02f008901ee489807a8023004403d400f801e01ea006c00d00f500664d1801892df262c00c496b930e00624b3c97f003125964bb8018921f26ac00c49079326006247fc9a7003123e64d7801891e7267c00c48ed93060062475c973003123a64b5801891cf266c00c48e5932e0062470c96f003123764bd8018917f263c00c48b792ce0062458c965003101c6038801880df01bc00c403d807a006201dc03b003100de01b8018805b00b400c4881921e0062039c073003100e601c801880a322040284839916e20e2002c8dd0009202e476880a903f23b440f484d91f22132418c8f310611a1e47f8686915f23fc458487991fe21e2413c907104d221e48388ae9087221c4214093917e024a455c8bf11551dee475877a909723a43bd483191ca1dea413c8e10ef52096473877a82df212c0b740939062024a028c82700a1203e4128050800b203c002480b901600125c8c6291721228e3ca88a2974b1e545d243ab8e2a0eaa631c79718c501ae346806a90ef183c43b41658cee05925a1c0331685029605180a498b719f462d4c4f802232d2034c50100d12dde3cb8b76988b0c6c6364c3d867233c261bc2b1189d277e33c89de9727189461e4b8f807a2e4a072c03101c906ee01081ba83cf00cc0f341e9806607a23d3c625171d010e00e804289a302042684045803a011205cc01f01710e6635687a6811302241cc4563807a158a619c02b186d2e360158c3289b700e4622443d807a10f221bc03d086d10ee01e843a887300f421c440d80561032025c0370095136604484d88523022426d40cb804e032a067c027019d033601380cc81a3009c0684087810e0a4214ac0870529011e01b8046809300dc0244409807a2e3207cc03901f103ee01c80fa81ff00e407f40fd807203f2100c03b040107f601d81fc820300e4080429380561022069c02701a5075e0438292831b00a40eb4085810a0632101c03b040507fe01d81fe881f00ac207440b8056102a208c02b0821075601481d483a300a40e841d38052074a0e7c029039d33562498cd4871f00ac1c74d178d5e1e9268ac2af18f5344e03183929a2312042d04d0f89021b52686c4350cdd342e3748ac29a13131425b87629a0f1d7425c87648e6b120431087350d9d341624084c69a070764209866a90c723cc4314d0182aa0d8267fc17b06c120a637586ed00c9019e414806699fb094c120426d84da09ac1714cfb8b5e2aea67cc2990f2e037c18582e7102614d267bc81d100f201c0024cf58d721e82678c6b90e3133b6120835e905f037c50047198b0e1e9238bc24f06bd0eae38b871900ce20bc1d54ce9847a0d7a673c4250a95338e2f687d8999b13e43c14cc58d5e1e82655c6b90f4f15ec3d34ca78bea1f524f5c4e715751c2620186448dfb0d9c1af815316d1041637e81048e0f1c1c0318708814b02944f54c7b83e60bea62acc550f221e5c56e4c5594ba1e3c5374c5396221e3c5694c4f83f20c0a623c06100be1c2a615c4f30b821f0c62683bf8b42097c0a98b7f00c90ef61df807507792e563128c7a96ef037c2b085329677172c2e4806491c7087410d846c918f0184031838a9133154c645488f85ae0b4c0ae80cc8eb32e54288c02b0c910e6624e84d882cb183c62a400382ca000c01c803b00de01c44b98baf0732329c3e086e9133d0e6600187d30e46267a19fc30f059b0a841cb82e2809f1ad45fe4003913e313c027889f19de313c001873104e6333435a800304e61cc4627889f19de33343ac87610dd21b64338833f02ca14441668cd70732253c5248ae315e22ab444183890f86312c2d58ac107e220ae270882a8733313c677889f0a220594001873104e60edc66682cd0eb21d843748cd70db219c41cc876b0f2a28dc4958a5914c2220c1c487c3189616ac52d83f1105715946294399989e33bc44f80030e6209cc1db8ccd0eb21d843748a67189e33bc44f8b7700061cc41398ccd0eb21d843748a81189e33bc44f851102ca0cfc1ca80030e6209cc66682cd0eb21d843748cd705420e640f089531532292c5728883061e1ed41c482e3189621b456188ff09c21a1e471877a87331ba451642cd8d4e1d643b086e915fd000e627889f0a2233bc03d85f7077205f43e88bcb19c60b3427d84390a9a15fc00183990d4e2bfa1ccc1650732227c627807b0bee2f2c3d0833b1056231a1ccc77d0d6a1e8419a8927148e2cec37c81c10c8d000e44f8c4f00f617dc5e5816500061ad43d083351495000e44f8c4f00f617dc5e5851119ae05f467782cd09f610e42a6857f0aa21f443898b9907722ddc1ca8c01000629d45468ac114b62804510832305421e540f086868007149c6278cef0a22059419f889f00f617dc3e88bcb0732000c600820119ae1e0426e877d19c622643a987c102c2173c02e80631676090c44781a8913330043d0833b1132231e3e08765070e0a4244cccd70f7a1bfc2e7815f05b2223e0d588df19910e663df87c30ea61e8419d838912a6220a001c7990b561efc3e180030ea61e8419d83891106251c2d68942859b17dc3e8871302fa2e645e583b9189e227c5bb8395067e14446778cab0a92153c2a8857f0826158c21c83dd0f060a5c46387c1059a0b1c2ba87a10ce21ad457f87bf0b56335c6158a2d1132311c4478a8d0732) (q (ReplayFast.packedGroup 6 0x6dc4ec4e4587da1112721c61b0dde00a4015864a9c8300d401885329c0f18647034e3f930e2b8271ec0b50a1938ee32887750a5938361588e0c9c7307846ae4e3787a638d6249840a9c67382c2914e31903e203a714ce29088938be2c3897e9c5b124c2d34e2b8c8e192c35682929c5320d44444e2789be14b24c5c58713153176077857f18b9389615982b112852d1e2bd8b469c47188454c4e219a6e169a708ce110b41387e37386449c3b192c70dc9770da916c628082b30f05049e2d881269c330ac470bc6290f05049e09385929c2b01042244e1382f6029a708c17b0b4d383e0fd866e9c1b07d417d4e0b82a2025c0654d73806a00bc6b989809c131ba454c4e078d2e0132702c6ef0f89106626584190895360e1508d8299f7124426c49b993720034008800f11d512b62dc8cfa879f12b41e78b40825f059c048812e9c07183c33c86329c03003c4704dff801e23fa423c01f003a211a6fec4050c9937ee4338841021137e6202851c835b06b45aa4df787fe14726fac4f90afe36aa272c4e5015e142a6f9c475104937c6307806a9bdf02cc0864ded8b560da43e14deb8f861f043828b649b6f0fc422448078c26184440346098bba372a271cdb71386138c272880684d7219c4208bef10ca22345be80b50ad201041f8826b182e18242264de98c36191a6f3c6191afe10cc3ac4de5903e076c021820a9bab161c6ea4de389be2b726f0caa1072e29ba6efcc9318fd377641388c10c61376e2bf8d749bb307e421a8dc680ff01f403f820e84d70fc434685090eea2e72132c26504d608226ebc57b1ae13756356879e9ba727f42bf8d789ba3161c6b84dcf8af611b26e6c6a70f41372e26f85309b9302dc15f4dc78022003401d4dc58c361bcc3254dc3808211326e0c6190d26191a615c1b70c6d0efe3e187bf077e168a292c5c10f861efc12f84f319a230ac29286ef0e0601940a9815d0b4e148c6dfc4bd19a914962e087c30f7e097c2798cd1185614940ae806516fe169c04b8d368a4b097c27985c119a2147c29185810942102c03283d30a4936f61f88a3c9b77185430b8b409b731c843334db78b7616dc4114d99853636626dacbff130d2fa605a8be91385317e54a8695152d270e2b48c5e89df13bc40548d99266270c54c87c10f86172c5a646e58dca014446c4db393ba26645af4db1836e36b26d7c18b021536b64618c490c6621ac1604dab81de15226d4c4ed0d0d369e0ef81db1681369626487649b4713243b04da18c92191412e81ce9b3f1be43ad4d9d987e13626cdc0ef05f936661b78d9783660af26c9c6ef1b262cec3df4d959626133c5574d938e0a186c3e0825b04a2192c36886d507fe12fc61c4d9187ca06ac6104d8f8c361bbc3df87c10c8a127c6c6c1610b9d362e00b81990eb136266c48abd0aaa2aa26c4c5530ab62a8a6c3c41d195d361635386469b070e941724d81898610da6bfc6190d2a199a6bec6f90c8935ee30c86449af31e8c19889fc9aef16146bac3310f4535ce267844a9ae31a843cf4d6f95de2b442ec8ae093a7274c008800d001e22fa6b6c87505c535ae14d86869ad32b2c3c78ab89acf0cc43d04d658f661ed45764d6396fe0f8c250849f0f7d224e2d586d90f7d11c6238880b11250c9652185d914810c766b18325063a285a6b1ca1d064228ea4c3c36b130d35863d987b114f1357e6af8d6115be17845674d618bb617745664d5f95f62b742ec8aec9abb0a84171423184621b4a6adc5f50bee00426acc4b7098211aa6abcd4107ba152a37ec23d0df9355606f85349aa705ec0a14d51880e192a6a7c27b04fe06a26a6c1f70cdd352e41486ce9a9301e425e8d478dae25ec11f4d458d3a199a6a1c7af1501350601e80390a9534fe2b08c949a7b130421e4d3b8f5a2b9269ccaf30b5e2b921cec39d074a295a69bc17b0281347668e8b128a2300a42884d35899e01042254d33960e28d45888a6f0c1e1e546394d318052009c16b4d2f8c5217f615587828bf317f403b85f89a5b01cc03786009a571ebc3d58a889a5313d431387829a4f05fc07d47718ee21dcc298881305cd34960bf81009a47188c333408385561e0c0cf82d28097020c0254d219a3e286418889f49a3f0c8c18789f89a3b1b6c57f4d1b800e002415c4d19940a037c52f4cf1802e069424286d699bf14840af851c932f0ab427b878280a7014c2df8996996b03d417e4ca18f5a1ebc53c49ab920e15744b243fb87a60fec4d5499380260ab44c94c6d80c20502627c029004e0b6a4d7c03d007619ba4d5c6cf12f61c424d3ca6b11fe068417d4977833625da4d1c9f7066228da4cfc6731455266e53183311411265e2cb85c312f601924c9c0c3131f0b5c16a825b03a1262e35087a4930f0a6c18c8983836e0af24bfc6ad0f4925ee36782530dad25de12781ce92e706d45cd496f8cf2337a4b5c4fb189d259e2aa8ca08033255c00c4965927e25ba4afc93b12d5250e4998966922724ac4b2490f92be243a483c947120d23fe4ad88fe91f3258c47c48f392a623ca476c93711d923ae49388ea91d3247c47448e7929e239a472c94b11c9238649188e091bb24bc46e48bf928622fa03dc91b00f522de48d88b6916324644584037804a00da016c9110059220600d8880809700940254047804a011a024c0250091010e03e8042808b) (ReplayFast.packedGroup 6 0x1e5c31b80070012002c75c890f1d3a251c48d82970f021dfc2e08cf30b02161445f85510f3a24dc47484e70a22037c64a894b115a21d417382e503b20e543e98713098a10dc33588e7083a183c33b8cae830b24fc42b82af12561e5c31b80070012002c75c890f1d3a349415488eb128e246c14b87a10f4619c42a8818511ce346c2e085810b0a22fc49b88e909ce1074379830b01be33e445681e110ea248c1728cc5072a252c3e9860f0e2632ba68dc2af12560024003800b055223ac2d5894700b2009c012805d1276173c75685f31d2a247a0c2c0070012002c75c890f0f4615443d0893f0c6e3a7442b82af1a4a24ac15488eb128e246c2d58297004e009434d86a10d46006449b88e1099e346c49d85891d66046c45d81850c15346e18485510f2e002c00480070b82161445f88e909ce037c64a88ad10ea0b944798395164f1ccc3e948578c6e001c004800b1d72243c74e878100b2017459387d3098a215c399873f0e5201ec2f9817f0b9e33cc2c08585086e23a468d8e970f42197c1804e978efe0bb43ce866a9a371dfc02d805d058e3a8c3e0879d0a221c2a42bc0070012002c75c890f164e1f4c389893f0c6e3a744a3891b052e1e0402c805d11ce1e4c74b85f302fe22fc2e784e719e616042a88585126e23a437988ad10ea215c4958d1b1d46037c182833505ce3b160f088e090af154449b86f3115211d420e87931d8a1e84180867110ad3b1649b841d0aa21dfc0058009000e0cbc3ce88e10a22309c4a5860f195d3a5e74e8b270fa6131462cc07b0e76254a593c93f0c6e001c004800b1d72243c74e894712360a5c02d839503022c9c03d85fb076e17044958d1b058e24ec74b8c590aa623a41828ea4964f1f3c3bf80091a92254a48dc7810016002400385d70bba17644b188bf0fa21f54762828112360ed41ad8ecd00f5246e3e887d505021e0448d805b00b2017476383b900f62c9c766c4bf0b513b1e3ea87d105023b1c3c083bb058e01dc0bc87c10e821b042d44ecb919a0b92762c781001601742eb85dd12c61f443ea87330e7a1cfc7624ec98caa03746d34ec78f02002c02e87d117961f54398872f1d8b121c03d81790b513b0e3538eae9d831fe44a14ebf8d6a3aba75ec6b90f4918de0038009001618dc75dc90f1d73251c3fc89329d6f002c00480070d361ad435988e711c237c449b4eb587e60fac5aa4eb38ce21e5c26f800b0012001c44d88a701d214241f8894b0d2a1abc47388e1083a1bcc0f085d71902195a758c6b31d5f1fd400c4ead8aa6137c64a8b6713853aae4b18ea99d52251a31bc9470c6e258c754c7ed1265334625e85a68c6f016c02c87c30c6e0a9c157838a8c6f1f0c1b487bf0db224fc4a3878119a224ec2a984df00b2002c004800712561e5c4998eab058e0aa41a788eb0faa0c1c69281750c6e23a406f818b192a3aa44564637852e1dfc013802500160024003811d02361e742c383390a2224dc470894b036e309c1f882bd17ba18da163c059001600240038d1b058e3a4c75188e89d571f0c3c0800b0012001c2eb85d90fa21f5445f834f0502168c0bc83ba9d530c4414b800b0012001c4218875020e0b9405a8397124e0aa446e4ea78f0215dc6794ea3925e24ac14b800b0012001c3d1855112660e5c1888e9d0bae3a944b28ea3128d3a9648d800b0012001c3cb80df05ca21cc4558c951b96139c4af8525117d3a8e0058009000e3a860018e9f9002006274ec933128e3a6e40089571796254a74cc1730fa93a4e3d18027004a001c749857f1a4a046c0bac17501093a5e19b8c5907120e042e2805500ca001c01280271a6224cc4a382a70f4615fc3f689631d2634942f98e95810a046a749c7d10faa0a041dd817d02e6046a62ccc4f0f8601545b246f38f263162378c6f30de20192748c1e10c2a0b9c070880a9d1f031c16a470f80c2017c3874e8d8f2614cc656ccad0ca92036406844a878f078406f8793083a1a140208b77115222b460e884310ea083408583c705d13a2e1ed84b508792d0620f842116813a261c3838900c92e7e3e087bf070e0e245cf46078f821efc32381610c0d3a1e1728e8590ea1dea741c5250b821f0c3df8383070a12840324e8189c216b44e14e7f89be156471e4e7d89be156405a8c930a1939ee0aa83649cf315646304b6b96d621b273bc36104a20d9a1d5c2990ce6183c4ef896f03c223041bc8ba116a2194c17382e302d60eaa73ac7f7154133f6648836504f233f2739c1cb0c8d37ee306877d1bf618ba738c3b106bd39be0c787b514f539b61f884e11c9339243174e6b8f5e063c53d49d793ae003c006890696a706c45a94e698a4e1e4c32a81d905f60bfc1dc80fa9b7318846dc4e67865a0bea0b6c035104605b2732c79516a2209c17282e30c2a035c06d8b429cc70dcc2d98e61857e2f9c2854e5f82ee03e2257c6230c4a23ca0b6c4af02da2cfa134c2e504d20b9a72ec1f3065e089272dc0ab053e0afa611c51f0a4205846114d478efe351a72cc00f002200e272bc54b0982158a6fdc3e50a392f365ee8e02803f13842c94001803e00740008bcd1bf6247272ac10b1ca7210c45648fb91f6221c2c74e5197de212a62bc31b18ad393e12f838a9c9b11441e8840a9c972f9c2864e4996fa2092723c02f006626540db820a98331c0c60c407f80fe))) (q (ReplayFast.packedGroup 6 0xa46ae81d91d261e7419c88e103c2253c610894b00d63b4430686689aa724cc4a3800b0012001c287448f928e05b448f8933001600240038d5302da247c24780ed00b2009c012811d02ea05cc7548e9c891f251c499848f19b53a1e34f8668891f05b448f8007001600244a38933091e354e2bf850e891f06140b6891f00b202147858f0f0f0624ac0158027004a047429080d51276123c3ca894f1006254a247c0070016002478585ed117e123c30685f500f601646a9892b1266061474388dd1dfe254a743c299060e0e5c3da8e869e2308ec1b34f0f804e009429c854302393c3640087ff12ae000c4ad4f0b928e24cc40087d1058e255a784c7f9121d3a9e39e8ea69adb1dec0f08d6c9e0f09dc3684f0585020f0a781c7fd00313c0613d807a9dff08ec1d983669dfb09041b241b38f2e0a6418383a101c60b920d6c9191222006c0d981ac9b930ddc6e44efb872a1f5277cc17102013bde35187a482db05b44a34ef587260d820b6c00b0012001c0b68ea191fe1ffc499416d9266001c004800b02da318648787f9128d05b64a3893300160024003816d12ca3aa4750896282db24cc4a3892b05320c1c0c2805b00b2002c00480070a4e1e5c2af80df02da257c77288bf09ce1764631853112c622b443a82e5072a0e5c3ea87d311ba13146a985fb06ce01d412087231d3d05b649580df0abe1e5c499818b05320c1c48c801b016a137c083883d10762f846248b51106a318415f82e504d2372c29985b70b760dd40b64ef38d6a0cea649c0b50ab2324c6304ef18f461e7c357833a84d702d41354eef8ad2251a776c6b31d7d3bae0848c6f05cd3ba60f08cf9883a33e2773c6b30f51316e0db868d18b50ea60fe866e81b71e441d480db05c93b9601580270b823b8e279852299e713c467943cf81ae0f3a770c60f0d213b7e43a82e69d4b157c7524edd8cda253a763c4e11d8d3b6e37988e69db3038c2984ed78a063b562f987d49da71fec00c4ec7816a398a247c00b0012001c27084df1d8d1236246848f19153b460058009000e183c4798733129d3b1e4b285ed117d3a9e39f807a9d330e8c1714d1b830205ec1b14185801600240038185189f23fc613c933117b1ffc4a3451182ea3a64042450f8ffe23fa163c7310e5e01ea0c2c1850a1e249c15482a7125e24ac1638511072a0e944b187d30faa1cc439785f700f5144616385110a1e249c153892b055224bc0c28ea71276002c00480070f421e8c677804f0ce21a9c34d85510afe24dc470894b11ce23a418a88bc858f002c0048007058e250a2b9c90f0fea251a163c50f124e0a9c2888c4f0552016402d8391058e258c0058009000e346a288c00b0012001c49989471d3e06142b9857b126e3a9c49d877f0f3a14444a583f100160024003850f124e0cd4470833711d201044a38c270aa20a9c49582a9125e24cc1cb830500b60174106894f178e136476387630cd209c40434ec78e52336a761c6671d7319ac39681fc8ae7143c49382a712560aa44978933072e002c0048007066a238419b88e9060a0614753893b0f3e19c44a385690ae6255c67786a70d3624dc4a588e7117b01041f8820d8c1e07843ca8d5d10da21c44618c1d111a11d4317820d089a194c36c8283099222f275bc801126509ae0db826b0581392e112822904e2075a287c9470016001c00489331d3e061400580070012143c4878933128e000c66dc7ed12c5316e1f88b9d05821dd4725492380160024003869b0d6a239c4e588e0922f15fc390c3390f4515ce4998801128d143e14b800b0012001c39085730a1e23b435686b90d421acc4a588e111ce006436d8eb912dd143e287800b0012001c3d18eb9030a3a9c49d891712960fc42b987210ce20a5c0058009000e3adc00c86db12461a8c47081b719b630aa491c00b0012001c00c81851d4e24ec48b894b07e210fc39088e70d7a316c19c88c911d22fbc05a8ed4922f251c0058009000e3b0c390450f8ae61c840c28ea712760a5c0058009000e15442bd857f126e23a44a380b50b72143c761894a8a1f002c004800707e2143c44e88a116fa2fdc16081b712461ad4351801918b6239a2b9c9170ae53afe3ee8018922f1c840c2800b0012001c2bf88e9128e0c7c75f89228e43245c0c28bbf0efe14444a581851d4e24ec49b83f11d8e21944338b7d17de3b4439089231daa1e942a88ed29dab0614753893b00160024003833911d215b4769c50f0b72251a390c77f0a22252c0c28ea7127624dc1f8800b0012001c10281b7184e30ac70186330db21b6c4a7877512ae23cc28687210aa21b4433487a504ee0bb40fe4ed1830a3a9c49d80b5123e3b3e2bf879e9d9b18443098b549d8f1dfc288894b030a3a9c49d8297001600240038ec7016a247c2bf87a5067224cc470837913053b1e14b800b0012001c15f8eb986f2250a759ce5302113aae5be8c2a9d471a9c75b894a9d3b1f544b14c8589be156405a8c8519293a562ac8c629a371fac00c491b8f2e2e0242bc123023e05c40424185830a3aaa31bc3f1036e33220c2c93f128e001c004800b1d72243c48d86370b561dfc02c8027004a017474e885705520abc475892b1a4a061468d893b0b9e3ab42f885f3123e01ec1d981750fa6047439f879d0b0e239c288893712ce252a68dc185060a24fc42b82af1256) (q (ReplayFast.packedGroup 6 0x50a02dc6210cdd00ae01588ff0dd200643fd89068057001c45b8b4d07121ba400c86ef11ca1bd437b86d9007600e401e8071006e01cc5d7891300561f0c2e58b6502be257c2078291117e30e42708059052e0aa46a388dd0e261ccc3da88e70f2a183c3398e6d0d0e23b446784670ca61ae4762405985aa0b6419a81d080571ba400c88f90fd2241a013c3f307d62d4a012c60f004e0094014802a804b2e6c4b980248057369c59f82090496208a014c1df04ca194a013c1b5004b06bc5aa401b800e00ec01c829705320a6c4898cc711b9002e0d8829d0581002606f8106800f002c00480071286006c0d689628037002c0048007128e006c48f88fe8037251c012801b004e016c01486a1126620044ab87290fa601ec1db808717ad00960058009000e251c750894700160024003802500563adc00c402b8036009c49d8527095606140058009000e1acc39182c70f3e18ac1dc85811dae1e0a012ccf309a2006c013893b0a4e016c02c802b004a002c02e87d10fa634f403d83b1096e17c41c584650f8616042e7402799e624ec01384ab1296006c0c2800b0012001c49b860512be3b9445f84e7126622f44ad8d7709a2251c47585d90fda258c49188e70c1e107433b86f3195e22944548713189211d43e98e6907620cbc497898711c1248e49989471002255c3f6896300ba2fd449184b709b1248e49988bd12b6251c3f689631002255c00d805b0d3600a439487d30ec60edc0434605926e002c00480070c0a313a48fc7ff12851816255894b07e224ec26f80270036002c004800709a223ac751891f1ace19c44a38eb712ae248c34d88c11192239c41a8bc5083a1bcc30284449d470024003800b09a223ac255894b07e224ec26f8027016a143475188e1063e0dd2751c89d16fa225c5d0801b0956252c1f8893b001600240038029065e239c3d0860f083a1e4c33b86b50c5e19443a5801899e7002c00480071d7524fe05a83749277002c0048007128e24ec760890e9277001c005800912ca251c49987ed1e1a258a013c00b0012001c6278027123e15446ba801a804f009c777893a804f15440058009000e33cc4d5893f12b6154400d89470abe247c198802697db05dc07d43758d1a0fc45f6861083730dd40dc82c49d3b139c2ec852c9d3710e42a74e93850e06d41044e5d8cf210741f88e149c870dac14d896e9aa703dc1814c5b83fe09fc7834611836e316c3bb8b9c87d30fa4308863280f701ec00d4d318316041a013c059004e009442b4d258e721f4266dc4e70bb214c2630c5b9191518263c786088053006c012802918b31a8c72e4c2789be14ca4a9c7ef0031253e2d0892b898a1b3a493c6650a9d15ce13981d68957002c00480070ae623fc2558919921e1fcc4a1407b876e0ee403d45738956002c0048007123215cc00c49198056002c0048007005215d449986f918c1244613e81fe8a2309fc0ff44d1803606140138029065a0b5a255ce4312a5123e25584d0835b1fb44a3401b8036249c499892b0016002400381ad054223746308185004e00a41c082d8835b006c493893312560614013800b0012001c01481ad072e23744a382d907023c220d6c933001600240038c610016001c0048185004e00a400d8927035a0b5c613895b066e23a416c893312560e044a387ed1002258c4ab8003127e3a6c2eb8ea483bb156464a41ad8036249c0c283051a6105b6353879e803724cc4a38cdb091e24fc4a3816d123e24cc01380250016002400381ad11ba354c288801b10e622ac488893b03ba137c2a983b3076a01ec080811d0236161c19c879d126e07f448c87d10bae13043798edc9233002c0048007058e3a7a488cd5302da247c2c28e9283bb077415d8007001600240d688dd030a016c02c87d30faa3a740bd8ef483bb006c43988ab000e002c0048d530a22123c49f816d123e009c0128101023a15442c28587127624dc3e987d509be3a9c2eb8eda8037001c0058009035a23746a98511091e24fc0b6891f12560a644998307030a009c01281b31a4a047408d85850b0e1e7419c893b126e2384751894f121e0de400d87d30faa0d841af84c502f63c0200dc79705322464488802b003600a40ee494f8f2e016402e8c590f860e541d983b50b9e0b8c03d85f103c21f4439e894e9d470aec003800b001206b446e8d530a22009c0b6891f004a349408d811d0b0e0ce447089370b0a24ec3ce892b1266123c49f81b30f2e0a6418389191222016c02c802b003600a41b4839318b207761ca83b3076a0b94171807b01c207840ee84a7129e2cfc610894b100e01aa62cc7d30faa131462c8e9d830a016c02c800900ba01d42f9817b0b9e0d9c3df86c304813496003848f1a49144602c85109b2f0dd46cb41ad928e05b448f89330016002400381ad12be3a4c2c2850e9d27123c0b6891f00b2009c01280070a220474692c1011a4a05f43ea41ad8016002400381ad128e309c4ad893306d624ac14c83070f3e3a8c74f41ad928e123c49f85530576016c02c8343071624cc1b5816d123e24ac14c83070016002400387ff12b6161c49b8e9d10da2f846248dc919960afc05787f9121e3a4c19c87c311c216ac64583ed07ce06b274ec16d123e123c49f8933128e1ffc4ad8587126e0dac495839706861e5c14c830700b200ac0058009000e) (ReplayFast.packedGroup 6 0x3e3e56f880115213e3654187b515cd3e2e02a85c50b8e258c4a54c2380aa308c3df4f8980aa0e044a587c302be0b52384c0550df21c243034df980aa10146fc86450c92337c251825d00c93e1e0f086850ca9384e3bf877d02fe384a1ecc4bb07b212127c2c6a30cd12ede3528bb69f0703d41814f818382353a7bfc2b7056a23aa7bec01501f53dee39f87d89ec305dc7b04f7987720edc4dc428b85161d82478c8f10f353dde36c84c90eb5087e02a821f008d3dd62598cfa9ebb3d7452249098d0e24243e647b987e2155426f860f0de61ee44524f73890610da3dcc8c317c218bc3dc85089ee30fc420e867710ed3dbe26f855502c93db651c82a1146d3dae24a84869ed329f40db8a1a9ecf0c1c18c8a189ecb05f41dd4f638b5216840aa81409ec302740a04f5f80aa1f547a087d09ebb1fe451d4ca38d120fc42b28ca29eb719dc3398ab09eb30154006895a9eaf183c65f4f559cc62bc2256c4ad157a16cc56f41ef83de0bea698c0b5063634c27a9c15d07253d463918b169e9f0cbc1b381a103fd228e26f85530d221dec210841f10ea228a7a6c3b71e9934962fa8d249e9b1cec3e94e298aa6137c339841d07e2133c71486f29e970a043a04107860e154c14c80df016a062c48d8c6f020d3d265198ab5187a284a5b5cb6b12353d1e02a800f002200344874f4588d211ac24c840e9e871fe45454f4182fa102279fc1b717d13cf613f89329d931fe452b493380aa24ca731c7f9152d06d636d81b4804f0c7c01343c78ac20f1a6f3c4e11cc5321614c8c8499831a546f34cb586163302308c2b31969174602a815100c917362e680610ba109ae3468610804f1a3413540218042009a1e3c30f078d2d0601a8b409cc70a6c7314da78066369a72ec5591cb93b1e14d8ec6990b0c2c6424de79c0e379a1fdc3d707f51dc63cb877099e31dfc6784db3929a36ca2f4c78f0bd13a663c88e9899831e5c6604e438632390a6cbc3191b2d049e3da81268833156c20c4d49898a35226aac7971aa9223e3be888e8d3f1cb434f4d4d8c4a35326ecc6291bb1016e399805a9ce30abc7384e8989763b2231fc63f1d1101ee0cd807a9cbf027472f44af8c4212ba79dc055001e003400888e69e730154007800d0022250a5dccbb91e693cde02a873d171e098c3354bed813a2fb279ac055001a004400788b684c701541314933801e24ca799c84311413cc62dc88989e5f004c0e38822975b0c1c5d64f2d856a1e0a795c4f10f053ca629d879e841f0104191820e9e4f008c2c44f2587be1212791c2af07620bea790c2a701de0cac17f4f1f8026032a78ec2a710463a8400989109e372d5c3c14f19816a0c2c15f4f1786660b5a78ac3a316d13c4e0d181fc9e1f3b7c46b4f0d861206dc6158bdd19953c2e0cd81d09e13160c28f4f07847a1b425edc4f917b53c060f582fa9deb004c0cc88229ddf0cb43d04ee585320b9a5e9c72917a53b861738c4304153b7600a80ca9db716046b841e9909e07a276bc4f10aee36b2329c60f0ca53b460c681a89ccf0a9c73346098aa61822764c3d908713b1627e87829d831ba43df4b818f2217742af8b811026355275dc4e70bc21bca1fdc3ff07f53ade3a286d09d531a543d04ea7883a1c6c4444ea589fe1e0a2f4c0dd0bd214c20f1c50103c52456347804106462452751c4830b412cde34c8b369d430b5c04a882287bb0f7421e4d8789be361a5fdc5870b02034a4f7c3d7081d278e09f85a690330f5c20541b58f2a06d202ac9e317f627bc02a87bf0dd22062745c30912dd3a261eb81ae9d071a1c4368b809cd3104c6dc4e598246048404a81009c77031c28f4c518d1a06dc62889869c731ad45fc4c738ede1d9c6394e35967a38d2488c2ff12220bf26f5c0150199376611e86d49a970b5c169815d1a95371e15482d31b270df41bf80649aaf0aac30f82d705a6191c324815d0942352e12f80649a830ad415b89128e372e8441a8d410a5a14d438d877509d213ac7644d41974220d471d4d2d8ac2361a679c4f119e5349e30f864a99e715dc28e4cd18a0213fc48944ef8946058403244ed89da13ba627c3830f81312e3e187bf070a1812611c3ab07121f0a34fc69f183307c43344b9f98e229924ddc9bb001e00340088912972f13cc6688c4c96e7028469349b19362003c008800d11d12dbe14c87971dc12da614c830705c52d962368e8b08d1033e04d80ce96c705740654b5b949a2d4e51d880114892d365698a770f2a38e259fc45d18652cee1f88b5a935f0b5c04d8822800f001c5cf4973800e3a0a4b1c0071d11256e0038e5892af001c60c46f1800e1bc24a5c00716c5181e0038606928f001c61143bf800e0efa49dc0071bd524de0038dd89267001c6e3492f800e364a37ec0070df901c600380709247001c696491f800e352a029c00700a501be003806e8073001c01c4073800e01ca01dc007007522f60038d40807b001c01e48b7800e26ba447c0071aad220e0038b3a820b001c0824829800e20a2411c007111d20760038c4a8c0b001c44144e3800e2d92268c007172d12ae0038b7280cb001c03243eb800e2da21d5c00716990b1e0038b6e858702d40c5800b03720434271881d008909961b482c2849705840aa8362836b0c241d541af8942102a0d6c4930909061612b81d680f7093c11f405d82aa))))) (q (q (q (ReplayFast.packedGroup 6 0x33542d350378b8213cc49d87bf0dde255c0a9815d172e169c66a8522a06b1d843ad826f049a1aac0435033991614242708acca0631ccc3ec501f8efe0b5a7fec6190cce19bc34c81fc9f8313f4079854e9e07186480f4c9787ca325a3c5c0c70af11e2630c86990cd11e163c5878514ae1e2c3c287889da717dc2fa89328f131ffc53047858f121e147e2495b8c323f023c3c17b055e0d9c0b5825104811e163c387850f12256a6adc7d71fde0c0c804893683f717dc2fa8d0d03f6356c3bf82b1204e19ba6adc1fb06063ff42a28d4c9a1b0acc00681fb1f05256e78185f50bee256c07a82b3001a0edc7d1495b9e0617d42fb8d0d0fa60edc4ad8ed29a1b3c0c2fb873f0e66356c68688f29e070b7c3ea87d120560edc1dc87291a1a0034781502f856201ba816c7310fa540ae1db83b900212d262908cdf01951a963528427169140a63528fb49fdb1ffc4eb442f802210bc7f64fb58e7a3ed2781cf031e713a1e3948e869bcf02d45388de7153d409e219803c9fdf03dc7f75023802223ca7fecd5306063e0c7f78ffd204600e26a9c3b91aa5404e6f79012a04b36e458c4b378c322cda811c4330cdd408607a8ffca03f1a6480ec1c10eb1406e3f78b1ea033054c3e150178fe22c9280ac46f0b1d404e0c084c505024046006801111f137be26281810502003a0c4c1891bdd403e07a84fd0a9d1e163c28fe8a01b13f427d88f8a0171d8c3ad8259010d40262fb80f7077201d461b86651fda153c27e806e8ebf04143af50078e6623ca802c433086a003401e4d0d83f21894007873d1a19400e008800d001e25927f0c2a706523f82769cfc51da61f442fa8d5b13ae40063ff8f389da7102439e87291fda275c006800f1da524de0fd89370a9d3ffe3ff8a96891f1124247844c83af089c112825503ad3ff6312862300713fee41180cd1ff3017c0e84ff7896a10da7fac4c10fa13fce0e382d69fe307ec1db82fa9fdf1cf439f8f589fdb356c27d854e8f0f1e1c7f5ca970ffe2bc27f4caa10ffe2bea7f3c4df0f1e1a42722c6d30d9e069c11f448d891a39127f2cbe50fa61cbc7ac4fe38f7a0b5406286049fc307cc17f4fdf89e631342d0813708f601927eec4ff0a02239a7edc0231752161c35e4fd986620cbc0234fd78aee32627e9c6b90b020cbc3d24fc9903a3f247e94fd58b0230ea7e9c7c10f7e3f462e489629f9f09441214fcd84561b427e5c7c30f7e3f2637f89629f8f261c3078c1a9b0319a46c0866a9f8b2a3c3ff8ace9f87094c3e04d518e7e1f4a289c1f903d61afa1c3c513070e0e246a845138f020b647e1851312ae1f127e1c78101920b627e0c69717713efe3e28fbd870a0e0c0324fbb8f861efc1c289569aa31df403289571aa13ee60a1806502f20e0c119835e9f6f3edc313862911c13ede36786d504f61c9467f4f09817a3c22277caf70b5a2ba202ac05509dd352e02a8d4a9b8f01546e34c4b80aa312a6abc0551aad001e02a800692e701544b9496380aa258a4adc05512b5255e02a89568de30154378494b80aa252a303c0550c0d251e02a8946877f01541df493b80aa24ea292c0550a4924de02a8936925f015449746fd80aa1bf248fc055123d003e02a800e801b0154006401180aa00426adc0551ab5220e02a8882820b0154082482980aa20a2667c055199d207602a881c8c0b015430244e380aa138a5c7c055171d134602a84d0808f0154023404980aa0122204c0550811019602a806487d701541f543ab80aa0eaa163c055058d01761b2835f02f201727dac42b0cd93ece02a8933001a0044007803d0cd93ec637486d29f5f01542e185bf00c93eb627385d90de515e627885790a413eae063815902b63a3c3c0851e9f53054c0a14fa78636396a7d2c05512c61f0412e82d89bff01540088dfe99bb01542f885f319b93e8e3e98f3d06053e863be84a10946148a7cdc055039639cc32484a11a953e4653081e115e13d8627e80f89b2701546c94f4184be097416d446380aa1a8423384630b0e011a700c05507561b4267fc055002238025edc05505fe19ac7a08668899712fc27c85a917b61684258c1551ec10f161bd8af70fea2c6a1bdc7ef0fe62a6a124c09501f105ae0c08cfe8297106c265844a80530c240f087950cf2183c0db86331182232c5d08b5101ce2fdc329865505c60b9c0148209057a0b04258816b04920f140a5806706f53e263bf866b1a462cae13f81fc8ee71fa457c47678ab61bca199c5bf0b4d00ae02a8c231f163e6c37786e90f7a0eac37b815502be172c7c882a91f1232441b2818f05b20c1436286c304f208f40d581d100b20ca41998213043a00ac3b387fb163e1ec4573476795d21ec4591402b872a063c37486ef0db20ed401587670cd22caa3b3c76f1a4a1d9c3188b030ffe2a52015c055001a0044015476796fa23d44608b510ee61d9c594879b14d62b6448d8a109f233e446118f9b14f63e2c3748f8d1f3f20045384f9d8daa1b3c13d823e9f3701547c887c10702308c7c58d6115120e1c53d8963092a29c40b08f9710023e327ccc055001e003400888dc9f2301546118f8b068635943da8f91070e258c0b087bd152212547cc8ade9f2b1b3c7ca86d29f2f01547cb4f9980aa20045738f978e46247c36987d31f2b18a47c9c279047d3e463da8c231f160d0c3e086e91f1a) (ReplayFast.packedGroup 6 0x2c343c68b229a3b0e3c19e90990b4e168484b8d1d20bd054604b81509a3b350c03a909508be117484c83950ce20edc2f683c50d42347481fcb1d153e200457c4d1d80ea0f9468e90a5014a42748238cd7207e02943d18783028205441828297029e047485550a5a0f242943fb8a8ca1571dec724887514c62b4448d8a08a14b41e426f87f7151d350e6a18b16a13b0f5c038509989fe140403847739cea1dca80dd01b16461f7458d5097850209cc83f8760a12b1034208801518d941fe22d849908213ba603080630721198622883d108190cf619e86612142003c7749095213241fa84ac61f0c86425283fcee9067a1984850800f076640e41a987c504e60a0400b907f212e417a3b9cb250ee62c72846d08d14de1e5458850978d661d8424c840aa0ff3ba4330903906a61f1419e90a1001e0ecc8374ee9867a1984850800f04f20a0413184f3002e425c30f8643080a101c36881a9213a335415582b1207216842a8907f02a6175c3e290a71a9a429435386af0b0a15dc58b8b5b209a2c2c5178ab114d2283c7748ad6a14b4294007501b8fb6406a854c7e31639429e29f8436a14b09cc14090a389b2422a850c18102f2313284fc2f30f45427627980130a3e054481c509b84e60a043b05097a12e4266314908ea12f01d433084f3002e004c81c814102a2018435dd0670815198619e80170d76198430f86431da24254007813d0302169466a847b047a0a4c36886970d521d1284ac2b504fa420e11c81a89da30ecc1da800e8cc31aec15a833d002e103c1c7840d00c637643308181001e098c11c83b321061ae4359905f05c2424476850939a3a2c5a841c181001e0ecc837860109f2420a848c77d21071f141a985a68cc3376433085a5027a003c1d9907ba0de3886359905e8d77005c00986bb0efa18ec207838f00c238842d046bb867a420c35d86ad20f5423e14082790da11aee19e908308b6114422e801707ca103c1c7908100c241fc031800f05021b3c35d908f0d72063460583bca11f1efc837508d8f1a1e44532508b8ec20f1235dc013028216940078273050211cc2f685a70ec2353426e87bf0d760634824c6b907891aee0d58671037e1aec7ed8b172096335c8238d1d1a86412457f9087211329c44008a7aa10f39241508a57210b20045305083802e1034149861f0c860184249907fa0fe42060c081790b4941fe009800f04c6050413c85a70f0206a2239c3b9076e003a0a8c15102810cf603b833d00f211cc1e0507d80be090a829c6a720dd382e58c8e0b0fbe2bba239c47309e617c4829506788ba147a72cc66f03461e0a239c0171cb2187c321906708e638ac149907b8d524152090c11f0242055c068504f8f0a413c56c5079958a137c56b4f919f22289a83bc4f90a8d41d6353905ea0cf0cf403b807920ce0f02838ca7709be29d2836c45d08a2151a833ce590c86187c19e8077002e004c21d814100c2054c3e28e2b20b70a4c82cc6a90789413e3c287931619396619e807900ee005c009840f071e01840a083c1087717c42d2433d856a10ec2798b710876413c00b833d0d66102c0318493093213cc2d084c51cb1411658c8e658fbe2bca72cc6b520d9382e66b8633149606dc5164c53a0b6314c56e433da09e10ec5cb8353067a1f14837433d972e04dc2798077002e17c473284730976102c22e845f0d6e151c1d88065010a147c19e8e591c16070c6e3443ba09e005c21d86b30d4e103221dd04f002e411435482930926376421d87bf202f405c8338b1688771aa42f8872f20b210ea822d04f002e103c206806309321adc8388017209e0e3c732904520dd41ce5908af90ffe2a7a732c5f10e5e3992838c4c520d941be80b906716421f9457c501795f6405c591506d80f24182833c7db0fbe2bda830c0870ec1413e15a906109e62dc48308b9706a61f148279067097a376482f5067856a415483084f3172e0d4c09b835d002e1684239840b00ca1ae46449066a0d72c144d489ed161e28cc5368a5100530a640145069963e2b5c2ee8af4a0cf01e414a8260a0c718943c15061a0aa413c00b90630d5a0a4c2499060a0cb2c2c20e8ab0a0c7413c1c790619bb239d43df8b1698a71e346294cd799ae2bfa82fcb171ceb417c3ee8e74a0bf2c7c3f08a9aa0bb13cc3c1505b8f26314a82cc61f056a333282bcad90bba2bda82ac7bf0789413e15a8079002e0ec42f89045078a413c30f86ad0c861a543578783040213cc0d4829306ba124c2d2504f8be2413c27990538b42414625f87d0a09f005c2f89045078a0ec415a807907ca19c4207838f081a018c6ec85a10b4a1a8435c877d09ba13e41ae8201035206ac0c68fdb162e412c824904d8fee1fd4549504ba0964134500855f157941362a98559140d412e5678ab90ad2280a824cb0b16022b1457a860f0b723322823d0470f2e1e54569504794ba1e4c53250458cc211cc7df46618b4a0d4c3e2443b8c86187c15a80170526124c24c85a5098e0d7421d866103510f161e28b1d16421fec57c50438b722a4a820c78514d61e5c56c4e658b4213cc207840d093211442634dbb88b2126414943a79cca209c1d38dba96872d0c171491f80ca11ec48f503f82ee02740804445883a137c2228bc5109540f60db8319041540ee3548bd49d4713fc7515011801e404281cc4f3172e)) (q (ReplayFast.packedGroup 6 0xdec2cd86ad20dd166e2cd81d3029e1eac31d908f06f642a47c984c5138e41ba2cdc37b029e1eac31d864303a63a8c3f7847b215238ac86b437b8f5618ec0e9814f06f61f3c7c986d10b362d2e1ac834486f7074c1da814f0f5618ec8478643067a3a8c0f187ef00e6243c23d90a91c561aa41bd8dfe8fbb364c16c47ab83a6417427987ab0f8a0e0c1c283531c5a01923d5cf0920ba42840e987dd169643840a7833d0ce21eac1fb88f9121e3bb483747aba14243842eb84f3072a38dc7c985a70e261314809835d00223d1c3d586d511da41bc30686211e761e343e6890b01d20d2486690029e13417485087dd1696053c3e785f11e722cf43df89d71a231fe47a34b4b8fba417485084f303a6053c19e807905020ecc1d68d111f2638dc22e84511e12147c1248bb30c011f7682e90a109e6074c0a7833d1d46078c62685a100e201cc1a98e370f8a3d1c83088f90fba00643598b4aa0c30cf40a781d303c63a8c0388073214231341a987c51e8e3f7c11b84f30b42418436487d0a0c31b4439190baa0bb074c0a7833d071e42044f187ef1a223e4c3e784c50022417484886d506a21f1282ec40d00e641bc35986a10e893e4e36786d30efa0d742d34d1185022cf403847ef8b4216943be835d0da9074e3df81d30fde0ffc19e90a1029e18ec8478d111a9200344878f9320de1a9c73a4f938fde42840a781d30c76423c19e83ff1a22352400687cf0da234744eb823f049a1d847574d1189e6423c62685a11a220504240805f02a63e4c3e286d1121e417447c87db11fe271e35389c6a0bb34442d084810e46254e00c87f513ad1fbe0a781d30c76423c19e895303023524008800d18da1ab435480190fde1efc7a347ef830200343f78dfe92a7053c0e9863b211e0cf47518c6d0d5a1aa471a8d110f7e254a688c5011a22003271ac17900de14042d14953921e254c47f4c6da152417414941d38f7e074a5a5c7db1bfd074e0e9833d029e31b485084f320922d2c00a800d172e13140a890671c692d2e0e9833d029e31b48508b4b09e6418422e83f7218a248a830ce370b4e0504030805f10323e725a5c1d3067a053c63690a109e62d2c7a3833d029e31b485081d309e62d2c008800d20921f3c4eb8e3520c23ac447f506180221fc44eb4e359c6a4184205504989e616842d18e3702a2419a0e9c33d029e31b427982810d762cf471a847b00e2117422d851f018609cc13c82810f7e1d8486a904903a531b61c790810d7631b485885a11a9213144f7906180c63e52636c38f18da00442d3840f0efa41760318f9c8d770a041188f94829f0cf435d814f20ba1f141a98383070a40e4032840307fa437a82ec33d0d76053c82e83ff207204fc479505d867a1aec321814f20c2417486586a70d5a42a43b989e32165432e19e814f21ba41ba83dc1e320f6078c86585a0a0c301e413c8273213233544f185a700e20d4c09b83fd20c1438600684bd13c5437e85488f313c714044f150dda0ba0ecc86e85f119ba3ce43f98f46a1bb0ecc82e81e3219642ca86dc88d12872abc5168b0915aa250c50650d98a9e151c2bf8e5ea1af1aa480d50d3a1a62b2a854c49307a60a4a80dd01b164a42a45904b4d94ba2d34511414f8f7e053a86ac0c301820e34830c26100c9053e0a786bb20c21a9c3b950d3956e155456e5061829e41ba70ac0bf014d250e20e8e14923b0a9c75082fe908f211c48e414f8d7618ec19e814f07fe13cc81c90370f06028c4a1414f8d761efc0a786a720c1434628088f2829f053c35d863b0f9e41742f88d1d19aa1efc19e90d10f06169c05190d305720edc8158f4713ae1fc466e50d38c7632c41dd908b84e6422a868c4ff0a02250e4a1890f219f1fe4483505d80ee335484047c785360dac1a6414f867a053c3e384ff0a02426403783ba8f8f168c2d0817919aa0d0603c83ba829f1aec321863b067a0ee43e3878109fe140401d80370072432c17f85a502a205040308153029e0a4c71582d908ba1ac408e83408f8f1e0c2d185a10146432a35dc7c709e61aec19e9039027e432c2d083530f8a0d6c85090cf21a20f0c03883d720b943461d990b3a166408a867c3b109e641bc3c183d7124643362bb88bca19733541e980728d771efc35d50c9854e0b5a7b4cf691471431e20e8876a18b17ac008800d1179430e22890c08d771aec822d045162d43061e88436a17f09cc1408079217b34743b046bb8f8e0cf481c81790d7617c43e78d1d215609cc3b09060a177413485cca9b0ff22bd2830cb17209a2c4a68ec45b0932136235dc7c7207205e40a884f30b42124c1e986ba8f8f1efc3e3833d1a3a41843b943a98d460ea285ac00d003142be2b28ace9d7f243c75f88f8a0c30cf43e390af071e420483f86b30d6a103420884ff0022018c2d084c520c142be68e9016a0f713fc4794d1d871e420485990aa8f8f34741c7833d05020ecc13990990b4e0d4c3e3907a96672ccc535830715392cce5968b32a0f741fc3b0905e9a3b0cf468e87bf20f5425658f8afb0ff62c8a83dc38f210242bc85a907b212942de3598772a16b0e3c2d385a509fe13e42808922a15f0e3c8598c6d215d42ce2f885a1216313fc2808072a15f10ec8554c6d80220034636840ea15b10747f350ab8022429600688f29a3b1efc68e509d96321ecc54050978f0a) (q (ReplayFast.packedGroup 6 0x102c279851b0b823ebc35c86a1110a1dcc1d890bb20d5221615487dd0386221283ac6a70d66102a175c11d029e0bac0e98f9e84c309e413982609dfb13fc7f69074967b0eb41578efc8a1f0f5c1e984ff0daa423c59e835d0b52060428742eb829e047483982eb07893fb61d985f100210bae0a78fed05d541de11b86d485d70bac08e814f20e7313c27142eb823a0bac1e983d709fe41cc83ac5a906b61e0a839c11d05d60f4c1e8907f098e0f5c0c09017211e2cf43928010898f0ecc1da80110be21cbc26347ef83021fba833c77f0c52422a175c14f05d63fb62e08f9f8fe641ca758cadb14a229b465a8a129a0b17c439c8d048fe71fcc54e87f915ed1fce3f887f3152538962f690768fbb0aa43ee4cf9846623ca59fd08f046e1b4436a84810e891afe0be8f5885d7053c5c68c330d520bac08e434f86b20d3c13042eb971a0f140e9c4e3070624ea0bac5ed05d504760a7849f03a618ec3218175211e047459f86bf0d4e43147154b4b94f6295450d8a89147229cc53f8a7713f607842ee855b19f12cfe00b84511a92060400849c78a2a2cfa35fc11d03a6053c75886be844300dc11046bf98661aa480d411d82ea074c31d908f0c86053c24f873508a21afc35386af0d5a38ac02584f30a3614542e08783138e2d2c1dd8f6502e604747784b5d94f63e7c5414b4ba0ea0eea4e3c3b916ba419a39ac5970f9e1b3a35fc14f02ea11444e381d30c76423c5a584f3080a17047d78e250e6a1afc35583c48d7f05d40e9863b0d7e1c8c36786d10902093485e47358c761cd434c88030e66430c789866e9c4b423c1dc878316ba0acc7128fed1bfd114627f84509697271c0e9814f0ce230cc34b86b10d5216ac5a550758f0634bc156806e938f05d40e9863b211e053c27c878308a20bac28a8faf0a9205f404f8d0f0071114600a8483138d0bae6198b3f08a241da0bac1d305d605d4829c6a720370bdc7c98af50fd62a4a7c9c7e906f71fb454d42f795f62c7c4008aa082eb0bac1bd818102ea180403c83c082eb0bac0ba837b030217ac0088d1d2136425417b8b1b0fd22bda17bc7e70fc62a6a175c1d302ea0ffc1fc83d1002e00541bd8181029e1654321863b093e16ac1f286710bda1f3c2f887832056098c00882b90cde09cc00385d502be058416d90a30d5e0cdc561904b15aa322c86d889c82eb053c0e982f70b8205d483a8175029e3ac417b4175829e0bdc2e085150a36170c0e9840506f6165431d85ed0be2347480d86af0f46012c3c182eb030205d47c983baa0370f140c0909b001a275c8008dfe85ef0dec0a7859503a6190c31d849f0b5619c46198b3f1c56114434b86b10d52414c80d83bd05ee425a829c5ab0bda2d2e827908707890dee0a7837b002a13fc5a5445f82be058416c437b829e117c1bd9053218b17043b950b386524322829c37b029e117c2e0905303a50dee0a7845f0b86074c279863b0fde1e0c65b837aa14329dc06f89fa88bf074c321863b029e19c46198b3f08a21a5c35886a908bd425e84b908688bf127c71585ab20ee413c22f908796520f940039061210e424e57b8b1b10022a72843cfc5063a23c2830cac520a32af44a9c801151923c64788c8a88bf127c71583c486f716a48288cd483a7053c1bd81d30302165c35d845f167a143e262801088bf0dec0a781d30b2e1aec0c0845f1f5e343c2e0849f0816143c3b985c1030217c44a950459d5e3d1a287c6b320de06042f8850f0775117e24f8b8d13de005c6a4801083a7053c0e990610b82117c82287729a1f08d400786291a1d41162e086b320dd117e0a7837b03a641841fb851b08be1174822908692a73d1c0068952a10f1704279908721261ae43e8828107763d943d1817302f2047419d85a91a5e1b244cb806ea12717041e2509186e60db451d508b814e01ba843c3b9076e1f4439c9067a1763d1a830c38f171a005427f89c6a08b2f2c1bd450f87720edc7a3800d13ae1fc46ff41d3893e104471b840b09e6170c2d4801503a50dee0a7837b0a1e1704822505d9dda2be43f68a9e9ddb1f843ef8a929d631704837450f829e0dec2e0849f0a1e06043e785f11a3a3bb482e8011001a3d1c00789d71d62102a82ec2730ec2404e85d903e9f271e0c7c98997013e3c227c9c07102020aac784c11d06753bb62f887cf0302422c716c0111c43003c852450f86f613cc0a7850f002a2d2e1e989c68a1f0dec27987ef029e170c24f840b0cc22d2c28786a10fa212fc2d480a502812d7615882b300e5143e1dd850f0fa21cf425f8811138d2d2e3f78cd5001a271e19e85a88fdf01dc0bc8cd50b51143e3c182b10566389428789068cc30a043e8437b829e127c1c78661171a27bc208801509fe117419e837b0b521fbc0c084ff0782060403c8601077a0bde66682f70a951fbe27f8017002a17c481587ab8f82166e4b18ca886f70f940a7849f071e198483f8b8d13de10441bd8e2120de0dee6a18015067a13fc33885a903021f3c2f685f104c60044815866f04e6411c66b8761212642ec5438b05163a2b2456d84df210d0cf60aa81d382f205020a7c33d029e074c3d5863b211e166c1bd83ff09e642844e387ef21c201cc83786a70d2a1d145a586d0938f13cc3f787cf16ba1b423f7c4f3189a0d6c1a2459b9c0a0e0c1c2835100ca124c36a437b8f56) (ReplayFast.packedGroup 6 0xf1428084f90f021df40ba811d07ca19c435386af0d5a42a42ce8dd90d9e257c01d88ed00723f744b2801911c21c4c2aa8303083a1e4c4838cd1099e0784634459d8f7e167232dcb11146a2adc56e8a6f15420f1c50a459d869e13cc1e286a7023a434482f86a70c861e043be84018faa1f4c2f88d4f0e810f1634a86a108190d3e3df811d02ea10041e2906f09e6103c03180610a021e043be87d50cb624642ce8b8b069d10063df850112321efc1e2906f09e6100414984990c861e043be8175023a437c3ea85f11659174686a8a5c880305d42018fbf20b10b8611e8366829f05d408e82a90ba2053c24f851b1f5e364c38b87dc829f17442798175055204741f2867105c2247c67c814f08ba14642bb879d1c6e102c28782d70f06278c7088063033e0744476807111ca243c039896512461a8c35a8f3b0f261f4c00c841d0e261b6c43b414f82ea174427982a90a3e030c0a7878320c61884479414f8ba213cc28f80c31c7605d448f8cf9055204742008e370816143c199814f11d2239c49148e98bd610e46368e5f0a95239e48f83e502ea174417084f319f238ec08e851f0802143c2eb8e37029e37643b986b50ce2314c58c8ad5155e2bcc506857113c226745578b0912a228345168ea71285053e2eb84f31c22147c0618e3b05c20aa43388ce30be21e0c636860d208e053c47688e5121e241c47388e912ca18ac4898571083a355445288a9118611d46fd8f8700321ad47db414f85c237640a790128803032467c82a90802364c032835f0f0608cc11b862a99f30aa465ec63b0f051a5e15487828ba305d408e8697093e2e346198d93192204fc2e8469782ea0b8434b840d2132247a630c95f11ce239400c890f120e259430786db0aa632f46304b2d801e2cb46a782710ec1246648c88fe8d2f05d41708697123d31b660f832d21d63bf2596d083001d247e0ba82e11f3d196e391891e8ba3190c15484031b261f741af8c910ba208dc67c417598da2cb40ba44c792f226f453e8a1b14fe00a452a423f95020a845334175898e05d411f869b0ee508fe0ba90b709e631b4263865b0d6641d471b806100c6127c87e85770b42169c7088d370c02004c05280790e4a08fa87ec4f32092147a11fc23f0da543de85e8910a16f31b426381751b1342dc2064c6d98da40dc63681750d5a30cc3df4c6d82ea1a9c32dc773098f05d408e8d8918da1a543508e3708161034030849f09e6131c3c1865b0fa536260ba85250f7e1f0424f8b8d09c6096c31d8e2a98db05d408e8c6d1b1243da87dca7b0ff229c287ccafd14562a5c4c38a48a1ef43dc8094bcd836e2f344c350f789e61acc83a87d51c6e018419987d30be617c43988294a1eb0a9c19690c90f06067c4c750e7952e0e5c53250af872e2a62636c17518da103484cc6b32025421e0db84df0aa63322636c175023a18ec32186a70d5a38ac61990a900c2131c3c187d50fa617cc2f8909918da1d026c4c1750d2f1a9c80942d99b122a948578ab8819b0b6416983370199131e3c085a71c2232da0bac4c721ce3e7c2e08c330d52406c26390e71f3e170461986a90d621a5c2d5867102ea413c84350f397c2322a712caf30fe22c5a19fc1e1067d338e7128ce3098610e286ed09121ba28e2878caf30fda2a62180c9331eb20c02877c4c1087143b604e80389bc3378454450eb82fe43aa82bd057164543ae0bb85a49bc7378c565494f8902253a495c481125543a6153832905a5439e3df8f9e99ab168c2d385f119a943965788349155142fe85f8ad4a1c71e041818933219a00ea634cc690cad437e2f9811d0fa943761bc8a70a1b740d436850d7883a3e1a5a6ca7714ba2a3c1cb8b4ca1ab29643798a64a19b1e040fa8302a1972b0455c8abd0ece2a8a84cc7811a9e4262636d0a918da428c00750c595360e5c53450c3854229aa85fcc95141942f604a8038898f2cb426350a38d9e09ec36a4dfb8db637ea0dec1bd035140be03a8744a02f04ec0374d05856640ba263c4c70789098613090391a0a147a263c4c7202e116c760509794e20e8c52a5017a02e41ba11ac629046a1b5284ac54b0f0603d43148038a093168468285a6a02f131c391811d0fa53fb656d8b0f0de62ad27b6cceb1ed93bf617e82fb007207d47ac4ef9874a296a682c17b02a12cfe20f852c898f131c596c45b0f7d131e263901693272cb45998a368bab048c4c98ef9023d143e71b840b093e1682263c11d0faa40b41a7445b8b822e321a7c5f105d717cc7164295801a0502130c5a1209201dc66a414f8c5640b4007411d829e0474175829509fe0f4c1eb850f0fde116c32186a719763bf41a783c304c20e0c3b9445b823a0a5428784ff0fde0f5c1e9814f08b617042638efd0ee5131e08e829509fe0f5c65d850f0fde0f441e984c7217e0f0a263c3b3098e3fb43e884b90021116e08e82950a1e13fc3f783d707a60bac0a7849f08221acc77e834f00be313c2ea434f89c61dca14ac2eb023a053c24f9075069e116c31d86430d2a1abc71584f31f5e0a5459f445b869e053c24f82eb20ea0474726840f081617047d7845b0ee60ecc1da8d051a1e422e006907f93ae221674f8f38869f053c24f82eb20ea0474442863b0c861abc71584f30b823ebc3b9829587660a541a78782910b053c24f82eb20ea04741a183e5081e)))) (q (q (ReplayFast.packedGroup 6 0x41be57e8abf04722b427dfc4e30e023efa835c7130e623cec007800d0022400c476859511c9417e03b80790e5e0eec3eb4c79852a004463c505d8fa21d4c3df505b89f217b47cb8cb90faa1cc47ef89e0a0ab32e482a5059876e1f4a82ac7d10faa1cc4820c3b91e8d3f7e2f6817d02f23f7c2d44fe9831600227efc45516f11bf61d986fd00e13f765e585f109b13dfe03080631efd3efe27185c5051e3ede26c876098d7017c6354f978bda1f427bfcf7f00c93e2e1da8ed1002200344af4f7f88f63e5a7a0c0af00413c2e2e084f30f861efc1c089630942125c8248ee29d7f183c75f4f018756171c77ec2c70f853afe5cd80210c5d3ade3bc89289ad704fc0394d378f6635aa59ac48300e125ee7c58c22916b25ec69b458389e6160c0638b351d6e3eba2dec051116a16f271dc23d0351055e0ab815905a933ee3b08cfb0da5160e2c18e3a9d6f3d0408e4eaf856a0d92753c27906c1320e2d08c830b493a6e5f589de9cbf21d4174422f845e0d7a6b6c2a11ad938ce2e0881d1d821efc3028ccf02a640e47714e0b8022275a118c8290e4e08c21e2c811078937fe279851c9bf70e0c11b90770efe0d926d9ca77053629026c4ca7b05362912040c2b11e0101f6040807d139a10742254d4187e22a3237ec629056a1bf269bcfaf1fbd33fe0068cfe8e3b077c38e86529a6700d40198654849f093c7854d1d81ea109401e4b358b062cd267cc2a70c960b5c30e861f21ed2cd62798b3488ab153c22a854899a333447d78e3298d713cc0648c6a99d30dcc14d834a8c83190408e4ce3863e0422668cfaf189932f614c8a3d21ae285a65cc5f116b1324655a841d15b531b61d783ad001d31ae7d7852298d300346ff4c61855e35025bcce890a9d27860088f591d35271e1438db28b37403c2cd459f9cee3eba18bc59f0ace0c5a2cdc14f0a9d074e648836504f209020a7c61d0c3e00e209bc4ff002204f42d4411d829e04743ea81370b36074c24f89c683a715ac08e81d2873b0e746f0496580e21d024a8c785161a1e54535492b957a133c551465b9bc6196a474ca2103c2296a2cdc14f023a1f5449545958c1e0d2222ec72f0fad074e3ea814f826e127c0a78951082227842f681d288231a54350841083a704dc24f814f12a225942cc85950b5604741f2867113c217c42f987d318c227bc208840f08ba1ae400a80170022404c39d84e3000e1f0466b87830f46074c83083690b360a5c182833115aa2de4474880113fa39f451d4c6193c217c42f9811d026e053c3e9849f12a2259431d86431c56004439d8b8b965a2c4a5bccacf148a39f45034b2d95e627c64008a9893c304dc24f814f12a2271e80d89658d4e1acc2084951826e17040a7849f023a24ac80988f920e924ae09b89078b821f92478c2510da923a65178ac516022bd48438a4c8ff729cc50f8aad14b20cfc545417584f609dc337414f829e05d4186d09315e61ffc145c7fb1535053e0a7856a83a70e0c5bc414f826e3e7c271814f0be217cc68e80110e620a2a0bac14f07ae04dc2cb892b214600442f9856a829f04dc08e8175029e0c340e9845a861b127c186905b081d0c362cc8faf061a39dc15b88f2861b0ad41198366829f04dc08e8175138e053c2cb85950b560f9433888e9120e1dfc15b82af1efe350436a88ff117a4104186823712ca3ebc4af8b2911e1241e2cc859506ce32f411b8faf171904de09b84ff07a61efc48385a09247248c528494f898a1d0a483c9072025250e57787f51601248e55a8ac914662c1457c80271425244e5628ad714d2321450749078f7e04dc08e87e511f317c42f987d30e6200423f2d05d164a2bec3fc8aa08fbb15542ac89fe8ee72aac55f8ad1215a2bf22cfcaa30ade2af22ceca5b18d628022b5c56b16462a743f68af68ad73fa43f387e515250d5651f81b714410c5e2b58aa88473137c37941b586260c5c50e4137823a06d42ce87bf026e168424990750faa1dca09bc1750f7e06d41aa8dbf13c6384409b85f111e6003c5f29012826f1efc3b98175036a16741f2814f0f7e0d546df89e311e60ad483185a7026e384408e86710d4e1acc35a907500c608e41c9835e84730d0c11c81a7001e32ec2f5906b1c1623045d08e6516222adc56e841d1a650d5608e817511d20d543ee87d3120e243c3918eae86ab04740ba88e90b3a23e41aa859f122523e635386b31c6e278c48788f90fbe241a48fcb1915e61fa4589491994ce2b546428a0c86ab04740ba88e906aa244e4f18ebe86ab244c08e817511d216740da84bd11ce38dc35083550f05244e08e817511d216740da863b0d2a253c1aa83448b3f167c1b082b71d7d23ae39187d291d337642cf82e091cf1dfc2cf8cb890ef0ad46744355856e0d540388eb685c30ad417047dd8be60adc09f8eff21c116760ba905518963e7a206c4b7098a1d82200c13d06cd0f1615b8782871f0ad4831434f8982131433741b582ea0d0c0a7811d07ca1df43c084f30a020d3c1e2859d081a0e3c35986b90802376485188eb007600e4472802d116201cc0378fdd0032238418189bb036a00a2200c7bf08011c5e4f889ad160e28d4529802914dd1006279834f080216746c44401869e13cc2ce840d0d721acc2078063078a053c08e83e50f7e0634279850109f21e043be8671080231822cec4f3069e) (q (ReplayFast.packedGroup 6 0x5428091150b51238666b8f79077240ac2398c791eb23e64006895f0f02244414d88e511da2384182806a9beb08fc86487d50fa244744bd8f4b097e320c2e28df512c63a24874863c9d134324186823f223a25ec3e887d51e9612fc6418df51fb618f41968f1c99071f543df8c47190537d62e284e312c609743e0423f861a414c11f4d1f81ea24421bdc93b0e06258a11fc30d22720c346fa830d224a0dec88f8f6d21921af4744823f0b8e15fc89186050f820da468f8ac1162244ec5784d1fa2463db430791211a3e44ec89eca53156e28d40138a149a3f289c5548a451526347c035513b8fda2a2c50e8a3b004e27f2892c30d224a44e635a901aa24b0c346fa9125226944de3f68a96829b25144ea8aa9029a2b3a1bdc37b0e92406a6e9c5871ae90dee1868dd30d6a2c7c1bd8af49ba7374c89acb11224f2a5c82ac7ed15e1374e18691271ba637d6359901a9ba70c346fa84f9223e432435e823f077e171c30287c106d2448c3079121225e374c5298ab7146a285414d90549ba7149c8988dd3169e30d26e9cdd3144e29145498a07064601aa6e9c7ed143a28ec0138dd2a267394428451319b120a6c894c7ed1475449e88f830d18a644943598a83163e2c045268a2f20f21ecc307829b104e217c4c38a9aa24b432435e8c53223e19c48919125224e0efc3df84dd0db244a4897ca89225b29ec3f68a70a25342748908c53225244ae50f8a3d1c862a2a894c60f07e2392414d8a4aa24f448c2d585c70c6e18144e75125a2461ba476087c10b560da431b5123960e1f2e54a87ed15dd18de16c860f224218dc3e5907114e63da4891463794a62adc51a8de30c6d448e1f88cc88f971f2c5548b4f8fda2a2a3e5c60f07e2417c6458967083a225c3e58b4ea2432b2c840cabd0fda2a32641d0811905447e864901b223b20242718fcaa2371abc1968639196137ce6498a0c869337cc1a44fdf89f23f7a87ac7f915dd3dc63c98f709d1313e42d185a11d124362872c27d040540be03b902ea1b7437c50950c789461c4285ecacb15ba324c50a4cf995ae2b146498a0e8bfb187c2fe463d8faa1f441a08f4a8c7318f431c8cf8a16b003c85a480d901a1942797c2ab1e5d3f7e3ea84cb0fa23f7c692828113c11b7e85e898e8dbb0fc455b414d89be1e4c1f885550b2a431c46786df0dba0532867c3b91e7a3d645d7506f801a41ba864c151202542960d580a9219105460a88bcb0fc9175606383370b0a1752841cdad119d397e5bb80df062a397c456505f94462a3c5208319053601aa82ac31f00d53fae1f883a49fbb066401d423f89f208fc2a44fcf865a34bc15390f50f06244431390bc82a32c5c7328150874b01041d28315041905460a88b189f8b17744b34fc385363efe1b5806a829b2f840a68c8a9df3005407c47fd9df229d20a6c14d0a1908fe2a38e890961054618686b50d4e1acc33887d50d7e32e43e887130e621d4c08e823f09e605442df85c318f20ee48238b0915aa335c3fe8bbd950e2ad45198a9f21b629b23feccd7177a1ff45404bbda1ca0d247a147fd91ae21d4888423f861a1f4439887d519721afc35a86a70d6619c411f90551f860ee4239902b001a433a11fc71315aa2c2466b8d43047e1ff2477c3b908e640ac85247fda08e1ff426f85bd20e11ff6412877b08ea21d41a487fa8b7b2a345518a5b21b62882186c56b061a0c765e5909317960a2e3fe828a862f2f2c2b5430d861a15ac84185bd132615ac35f8b29209e0c5c3388bbd20ba138c404831d0f3623bc712ca7b0ffe29c24c9c4f30b820efa18bc3170d6e0c323fec7fd0ffe2bd2145c28b15250c5e18b830c89971f4426587d48e071c0c2e287be862f15ac841856b062e2ef44c98fea977b3f747e18b590faa1ffc1dc902b13ad264e2b586bf1f8a15ac2de86ab19ae1afc827867120ba417c2718fbf10121c4c4c98bbd11ea11d487283490ffe2a2a2dece25162905360a685bc9f873f743ea8cb907723ce2265c4cb1e9512c62d084b10b5106f60f581bd1f9e3f0a7a0c0b71e8123be4778b51222144665468a3b125227f288bca7b14ea28e45388d3113f5445625f8486a2272a6c534833f145d44465848a9914ce0cfc516510f80c2121a886cad512362832885caf303162832884c1cb216542c600b861d1951259628084ff216225921a0c077068111f603b801508fa05042d450198f7e0eac36090190b49441e1cb891aa20b298452d8a37138627e2881ca470c1e2922880cf39072e26ea87fca9b06d6293287bc4c3097e0f8c039501780ee01d43a042358b5208d480b44cb8986132a875c60f104d115622a87d4a0831f54140904088ab0a0427c8fdf08aa10242658f58a1c30fac1288390a1bf2b2456d8e7914a13ede27185c504ae3eda86dc41d08f13f761db87d488f30cfc23c8f869eff186c39186e71efe3f7486d50d7892a16a286aca7511d2357452d50d1801e408a2cecac111d21672674c7af19d105466268ee302f2054285bc61b211e1b4403d864a916b120445a508784f23ec42cb8ec0a1072f2c58a4e8b85420dcc74550758e462c524eec2af20e901f64ee807d138941d61d88fe51f4541be007801111c9416e1d887d48d7f17b435f905a8b3f41bc55545998b32167a7f4ca9f15f229b456d8fe914251afe27c8f9708aa32e43ea87310d7d) (ReplayFast.packedGroup 6 0x1e7c3d584cb0aa21e8418287d10faa0a041ca87130f6e163482389e1077605e436085ab0b8a171c271845112960eac1b48251046a1b2430385bd0672161c6da843b180e1c2c8294221952a088454945bd9eda41845ad8cf9037a16f464989f88b7b41842de89fd19f216f44008a0693c318f43d5c7d10faa0a045e58cb911de033c88e8bcb000603443cf87a10fa21f5414083950f6e3db41dd81790f561df47788e8913c21bee5338ac314962a641b586fb15a93a2618283390b0e10ec74489bd14fe25e453e8a3914aa286c01483f114e53bc638186f90c0d3a2621d8a991496335c7b6836b155f2bfc557806b145910ee823843b1581278653a8a7b14ee29c451c89fb020e2952417c82f15711eae65c8bcb077e16a474485c50b8e02942438605002e0f843d544cb8fa2132c3ea8d250e762782067d01301a2033c3cf87e51cfb1f443ea8cb90e6227826abcd570d0a19f45174d57956219fc50f4b6b838e355a37dca0d0b7b02d41858b6a888b39f450642019b8a0c444fb40cf8fca033c8098bcb162d033e3f280d10402033c3cf8d670b11033e06790fa838b3c9c3cf40cf838a404c0688023019d071687d904704021114778901321221ebc0688bcb0fa21cc439787d50f420eec19c81791d121df428084ff1b3a01bc3ac81c5010e1d9436c86fb11ee16ac2de87ba9de3080422285891de1275e0e38758934742a4481d0a300f61b52470c3390f4108063f2820120251fbe47087d08fb30d043ec438d93fa0e5c4fc4201888a03443e8879f0e621cbc2c387d5072a033c53a8a7b14ee29c47cc89fb0772058c52a81071471033e3ea87d10e5e1cc4067902b0772268c4eb40cf8faa111406887a10f3e15443e8872f0e622f2c1dd817302f23d2406781638faa03443d087d10e5e1cc45e5804f0402058c3be87810a0213fc03781c709a241f40d4416382f21fbc2d185a9092a121c30e878305921922067cd43071a424419d8e890efa140427f80cf00de070426886470c92058c36c83e50b561eec4818bef09ba1422744c5a30b5212542438e8921613d2655e87f9151937d61508311220d37ce56987dd15a629245158a0b155a137c49fc31f127d3716183830b13f92de60d58b9c888b1114809491b955a161c50544458fca1f5465c87d10e6203443cf89e10aa21e8418283951796335c6a18b79150e2c3c5648b05153e410456d904714da137c15088250ef611d443a844512360cfc7a44d2785423a1419f4d0f85423b225bcc7e517962bcc3f28bcb1711278627c857b13c205e40be8b790b512e263fc8a9893471fe479c4965953224ae3fc8af2901b096c032444589be183c4128b7d07e219dc2ca84450c5e1c4c7bb47bd86721e922dec901064e4442258c60f08ab0fc4899444d94de296452e8fc514c510ee53a8abf1572183c2de430d8946126c3b2423f8b121e7a08dc6851451034618690c90a4a4324186823f01a21a9c08d833d8e0624ec3ea87d1077e1efc27f86ef12ae44547a581530875046e18680d10d5a1a9c11f8fdf05b2432449d836906f61abc32087d50fa21c4c33885ab09c61ef412d8dc51a4e192c7a5863d12ca18343bf84bf05ba12c4488830506623c2419e9053037a1e4c08d41bd88aa2b3a08dc2d9023606f453d844d159d06f60de844d08ab2004547444d853637ca0deca77143629cc0de89fa82370b645518a21157224ac500841d02350cf65248a17148228f452289a30f2606f620e84cf0237010440640d19bea4324186823f0fa21f5414083950e261edc338858d01a21ae435a8fdf05b206f47b6863d07763d940b981790d8216ac2e3894b06d20cf422a8b0b15822bf45328af115a62ab454b8107060e377c1f884cf141602a444c83390236227401f888d0899115682382d908aa4184385c70b136b2a544008aee8e170534400822195160884547445595ea2b5c5588ac516020fc42ca89b511310cf616c8a49149a28fc5238a41147a2914110c4df083a133c66141bd861a1ad486487d1037a1efc3e188c704be406438541bd861a0cbc86487d507721ad43e882810b8a138c1108f4b014a12fc19e85a90efa1e040de89648443138c2e382810e7211441d5894b1a1e24cc006818504b6088221eca49147e291c5208f6f147903466fa90c9061a08fc3e887d50502034435e845520ba3db4823863d077605e46da86c10b56171c4a58369087a2d6c2c3845b1a4220048308b85959e324c503445b952a2a3c52b8a8d143a2a4c4fe81b709be0c245f4443da1920c3411f80d120ba18f43ea87d105020eec0bc86c108a2116c35e8455068210f42e282911bea411c6da8f6d0e2619c43d1830520c22d4c8298465007e2e144008aef14f6289c5678a610c1e2e244c384df18351b063e887bf0d8216925d1cba3175908d611a877d0da92e1654a8a57143a183c0f081b704162e144684db5945e2a0c5858b01149a2a6c6da9112a0bb08fc864830d0fa2034435e84551bea1f546e988e11e9612fc64185ab165a3c22829caf11ef3200454b4f09945e2a0c5268a9b21fe0c6414d8cf8814b029474448e18faa0ee41408739205611cc8454753971a13fc23e40d19bea4324186823f0fa21f5414086b300062f2c3a98b59009641743e085c50b8e0da447083bb1eca05cc0bc8e8901a2046c3ce8f0882371e8c08d85889d13))) (q (ReplayFast.packedGroup 6 0x14c42dd8e7f1cf203642d5802104ca1f0a37dc4df05360dac360831b18ae324c42f85ab104e3b043d98b188d83281c0efc7ed142901b618b81b1053639642eb82bb0be217cc4df821f00da12e44708f770be617c42eb8ebf09be0b6410f87c905361d241b58ef115de25244ec859f155628a445288a9083a1a1418c8be11892223423a8caf091a19543608d97057a20840ef820711b6106438f406d862e175c72c829b036217c42f989bf057601b437d900280db17cc2f8829b0bae0aec0368f390df71cc48168395076e421c37d406da096087c14d836b00da1ad43598ef11b4901b61b5829b05761e841828939067601b47608f4d0b56324c4d8406d843e2bfc8258a2d221601b457949399c7224e437d8395205a44024dfcaf9153e25744f68adb13523d1c2a987310fa60e541db8a6d020e0c1c50988a30972350c4df8f838c363e06373908e9eef2a3c5688f03954a0dac82f4ef19802368c2d585c50b8e138c4b384d90c0a287c3e0898704ae21943b0847520d526fe56d8f47160a2ad426f8731083a0fc433b82390fa61a44452827304f2350c46189bf19f53afe79c8731205a421c54c4da58b3e28244528c4918ad368e3df8ec10db2390c5164cf786d60a6c62b898713e924e676086e90e46138c147875c836339642eb8a8d1592087c55f91210be217cc0d884b911c22a8c5108c01130e314443286d908ea1efc3e0906b1f6d06c610f8abf157a2ae454682bb209628040d8858915461e7c20e86770d6a28841aa898718a2010443286d9183a223423a820f089641ac141c2831b4506c65468a0103160c6c10f8abf06d6261449c8ab9053610fc359806d144238e452d84cb105e21b44398c49108222ac72d82bd021632540d8804509d233da036c9871c86219c36c806d0f7e1f042d584e30c16095c6d2421f8d4e087c3cf48e18d6a238272cce59217513962728ebe9d2b005400b82b8893b12741484e91801e0ac423990cd0f05396672c90fa9d131fe453d4e598f5e0a6c2eb8f491bd2137c4138687112e217c45282391cb237fc72f84b98d6612e272fcf431551396615d90910536315c8218e789c6b37547bf4dff940e1fe44fe441f89d2107c3484de9959e347e3fc8a8e8b7702dc2dd850a997b185c6f4426189e609823dcc7971979051600981448f0f19dc3dc463b8026347a31cc63b0c7107ee1db81fa8e1306043c346a98d521c226fdc6f71bf5165633b85948e3b1e3438e4cf98c4e33e25a1c2b31f0524be81b892e81c71ccc7cb8621164e0b7c3e885f704c619bc79a82790dae423c24b83d881c31e4c17280e301c22d0a012c67900490b0e18d82c2874f1e541d348a38f2e228a106c67704191c6e3c9871a9bd31e5c748426184c214721a4c79306912ef63c98bbc97b32f6488d4ddf8f2e397a65ec777197912362aa848c828b3ee40a246c18aa61b0268fc2b31a3d11e63ca84788c73186431c41d38552074a0fdc73f03f536ee3128e589b1f137c74a478780ea1e1a6c1c0631f4933f61548cfc9a630a0486745958f261652468c79511a11c7633c871c9a3b060471a4cf98efa419a49fc56d127d320e00b8f0298fb1e547c34c118ad234c25f9c0171f112e164978d8e8463017c11842398aaa08e237ec73b0df9166e3be859a88a31144751433f8f2a0cfa5b9c62518f92cce30f8f8093c3156c7d6433389e60cca4d1c7911b051e6e3c2879a873b0d0c1ce48f78b8237fa3f7c2bb16651eae26090a68f530aac7f947538a862dca0d6c3d30359015612f80548e8f1bbc6f44317862e0294849470b90022c6a360c0b70b76377a18bc0a5062e2bcc3608a988d930ee463c46c18ffe029458a463d8df21efa2decc1118ad169630d86ef0c8a268c32344cb95722a345008df514b5116e2bd85491a3a151a21dc57f0f4908d61f887fa81a32c045268a0f1562009c51740cfa27a2c1a052c235203608d406780d1223a02943748ec10f8216ac25d836919de10ec1df8d670f420c1422d912e896729c4230c7ed1511116e19e829b096510ee30d8ef0877f3b0425d84b91d821ba43e084e3223a3db425d8cef04ae096c1b485ab077e0cf42598f6708b50efe3b283bf060a12ca1dfc7a908c208a2052c0cf01a21e7c10f80a509f233bc25d83be843f24ec37c8ef10f7e1874271825b04ae15d46dd8764814b08d406780d108761e841828d67223a087c2d585c50b8e138c30287c106d2095c3ae8d070e8e029403a828104fe03ec18182970967448419e90bd170a1fb45478c9313f910ee06780d1087612cc25c84ba89671efc1df87c30c0a1bfc27f81530f42169447b8339222a01e4259900a897717142e384e30c0a1f0412b84448973161c3cf443b819e4474068843b09f233bc3d083bf067617142e384e3051e1814222c7651a0e136221dc0cf223a3db411a843b073a447437d440f951e1fb4567421f8f7e0efc3e186050dfe13fc0a987a10f3e103c2d288f70b122fcc25d84b3043e119a21dca7514f629dc8388a71151227ec52a85dd1d290cf65228a3b0fda294a11ac0cf01a21e843d5823512f60cb431e42358f5608d43f780cf0faa1f4411a83b9081203443d08fd9065e359c3cf87ab09963d2c2c484b908ce0f9421d893b067a0da42d58f09037a42243d083051586292c14d844488771f4425f8c830b8e1d4a11ac0cf01a2) (q (ReplayFast.packedGroup 6 0x1abc19a8f9a98c324cc0088f59137631846634ed597ca32e47a78ed51e713ede73b82409f5b1f9410f901a9f4b0abc17d4d35883a34d27c5c7b70fc91c2e353870a9f1317cc77fc3b50fa924ee510831914b623a414c8e988e0724ec3818fbc9ca73d245644b258aa630447298dca80433bfc3cc80211eee3c045928b8a9f0f20045894f81806a00c40198e8c9eef41cc3df4eff964a404a37ec6fd056e04fc77f4f4f87660ed479c4137890604da37ec73b04761bf431384830dad3d061d98f8a964b1e640108b250b8b312c2e285c71f7a18143e04b25964a1f92778c2af05fa3d3c1814ea58c4e3a92773cf4105792c963cc8b2500413afe3f68e0a9c6b2a343f68aca964b2f9465c8b251c3f17cc4764b2597ca1f545e58ed1076a42aa590c6af1ce525ee3d787b316491326264860a8f0f072c5b58735845208941388202838b062c1888df518de0022010c1c50042293c39a8b2112f62c5239ac1c50fe51c2e30d8e1e86f7161c50441c580421e1c010870b038a008439a8b5b202625ec1bd8cd68e6b1cd471a8e7fa23a1f9271ac7e5043e440a39ac0a50bae17c42f987351cfe38d4083c60d137e3afc56a8107200526fe30789bf16093afe30686a70f3e008c2a88ebf1532041c79c4ebf8eea183475f810714ce33745064ebf937633744d84e7f8c1a440c52581071371071601081c50f0f1c7c5248a9715e244743fc8b0e838b00840e2870b947229ec538870b10022a0a385ca7b14e244743fc8a86838b008438581c50f0e2d6c4bd8b8a9cb30cd467a4da59412298c66ecc95102637d23c3d013038b07143f2911d0679071605285f10be6071488e89b9205a1cc48438a4a838b02942f985f10bae33740278e35208e1e1c6d2804f038a1a9c54a8ad11452298c555841d08f138d66f68f5912662eba6f6c3b720591e1e8238da5177a37a43c38e5e9b4b12e4359904b0f420c146f68adb15f225744f689a9153e28cc5368a1305420e5c6d24ded8f5e37a426f89650e461f4c1ca8ded1526289c6938a609bdb1ebc3fc893112fa270452b82a111452ef65de8ada9b4b078406f8771114533765228a3b0ff22942385c021147e3d24564897b15850c5e13f87d28043008457b8a9d062e15ac3fc8b210e1633743988b151a23421c8164cbf8d6a1ef25fcc6b90f3d1d2e5508c5714290efe54a8c571411008618b8021077e2bc45fc8a970e961cd438f4bf9877e24e67aa8b0e9233204c65a43bf877e406c1df860f0fca087c89143bf8be617c41df89190c1a183c49c8cbf1c1524e6307860d1a222fe46d28939171536963078da390022c02688cf39001a00440078e9e997f2bbc49c8af297f32a6454a89398dde1cec84787d29233404c1dfc3bf0be617c42eb8735123243ec54349198c1e183448c89390e6240b41398bf9160a2d745774bf98d4e3754044c76301121d725aec60f0ff22a5249cc00d0022003c4798e3511c91cd6306821f19ae1c8c76086e90e6a1f4a48cc8ed205a0edc48c893915b5246681683b70576424448c8107137f43d454a4939953e284c536836b190923b679c874d9a22382a1dfc5f30be2183c3068ac3157e0efc83081079f0240b2010c31700422bc454b81070e971fb4588410795a617cc2f88f3b14fe2a5c1b5829b15e21fe4083871fa0a62c2a083cb0f158240b41ca83b714ca041c1838a0b043e238425c8afd145601ac55646418b0e3b9a317ce791429103e50a8c9514dd0efe0068011081d008618b802118a6411c3c985f10be6400c1db902d037b2b3c0d8ca8f029b200456b402180422d7401083171cb2175c15d858d20c2404c80d85f10be606c41df81bd20360a6c26f814d1baa118416c8d570c5e3ce45458a1d083a08e4657869111521c4c23a87d318e60edc52b462f9002382c5548a27083a11e45798f4d14c1053632088010c5e2bbc6e9814c8c832a4c3a68f388c5f20045778a61029a30f451384c7930e2ffc19f414d8ce62aa40a6823907e21d2c45288c3197d0efe56b8a9b15ea41e42a983bf1baa11846ab88ed127219046b343bf877e30f46e98db4877f2c047ad83be8363008480983170bae06c40de83170bae00848309013203606c42f985f1098e2a4c4fe8f390df618bc52b44c79002281c70584c70c5f3d3459641b185762a6c87f891303621c7c317474d952a38a43398a8b0b0e374c61e87a314ae287418281b703c22a6439d87d3072a357443688711186307423a89df04121d343294939a0ca32bc38987d316261bbc85b48ed94d228bc558906508f1236e0068011001e23b21dfcb0115620fc411c8967077e229238fc2bb1e1216ac3df86ef16251bee6428ded1d5918be15d8b01145e3c244498e42898f0dac642908488c30ce4662440f801e257a0d8c32f00da16243d1406d8d722fe2010c3171cb2008453b8a8714ea29ec538821f00da06c21dfc8c3112618ba0d8c46114f501b653e85f10be63e648168395076e295408389fb0972238453983f1098d008618b85d7053606c403687e5043e099401084b905b20efc5458aa1083a1ecc7f343bf85b2137c10f829b081e1ad471c83bf213a1a4420e8637956e1fb4554440f86d60aec8918da3180216ac31b402184ca412c0104265881e2b72010c7e50536137c37d8aa1152625f44e089fd152a1ecc69b80b50ef6209c4528bf7112e) (ReplayFast.packedGroup 6 0x335c72f80e914e2287452b8a951d1628ea074c7f915de289c53d8c511489020e0928e331faa2f946f687311f2e40b413980890d6a1a9c66b8bbd0fa2175c03a84f301061e0c14b881101d209842a888630e1e32dc66a80a9118a397c6f487f9083a2984513847914f507165778a0914c629f40e28ad0918b282c5788ad314fe07145324863811213cc3b0811d09b2148c248904881d338cc66b8bbd1a8616ac2df80e909b21b6484d4811952e27f45478a8b143a306452b40e999ae218a041ce330d6a1a9c66b8bbd0ce2350c4088b6301d2020c2d585bf09b2426c36c88639cbe37a47aa8dff0ac210746aa89010f76218c5388a93143a295c6878c1890c71fe41b68a7a810713cc28e852320921e741f08071090e3ba404140e9902238cc66b8bbd1a8613cc5a4910f0aa216ac2df84d921361b6472f8de91bfe3d74462886301d23ee43188f6921f210746aa4f5d92023d7454c83790f75355619388a7097635547644bbd977a2c3a887c4f30a46412406583e1221d3c2e87c8a7e96c718fc08e4125824a1f4c1d99152824b04942c2901312e623da092c28104f604945b190129dc70ffc6d0879d16912d8e27985c11e161f0c4b98b630a450496092915297f316045fc4cd589e6335477151538a4a404a8a8c5f10459440e3568bc09e1f306420e877516ed34d62af867f1a69306620e879303c20c5406f8f0f18f907de34d81f68e6f1cdc60c5007886e444a149c7591b42073c031829297b707cc1978bdb18f51046010841102393fee7fd898e8b43440c546447d8b5216840aa847c82af433c7c4815683ef1ca47d94157a19e00840ab85ed0be207dc3508d4d229e401a6a6c017001e10dc39f8d4ca00f433c0ab80210be2452c8035131a262291a803c01111e724cc01e805b11e507de86781570be200840fb9007229f452c006514d866e262a0fbc625056a003c768873f03ed401e86781570be20084803914b8e7e234a803c011095e00ea0abd0cf00423dec803822d001d02160ab8084a00f00848a684af229a00848678f7b229600448038f34a29b00848678f7b045a00327bdc3b31ef5452e010822d219d451e2579146a293126c148514780760f5c88f8f7b00210f5e39e84310ccd044630c877d085a15ec1eb854b0f4a0444023514580ea01bc15b8fb6a287093c1b25141914a14b289fc4c1098a199a208c4a108213ede7db8366a27b09d41388668a277293456290791602283c517893f156144e63ee8c8a8c5f2b2c3178adca2632afc88d83be80d304fc03481e2a25f44bc5644d1380c2344a897caf90aa62b6a86bca9314c22da4522423384660d92034d0d700d1126652b849914c1449627f85010075447e8898263081219a201dc03b007a19aa2f5c6230c4a17aa88dca470532298a88acacb156e294c51a8a15127e2c1a0f8c6a303e219aa200c0d115e907de33481f7034210047d94027804e2a4a22bc7a508ae089a68ac32f1a29444e3358f3d0ccd442e35184370f4e442a888c669098619aa885c437007619aa883c41d16dd07be19781eea2072a3c52b89fd1803137c0ee4125856e049208dcc0102362aaa7dccad115562bf45318fb91451046e08d8afca1f72a3454b8a8f15163dc454a50f58d6a1e7a864c0171b41422619d87a0a0871af43cf4fad9b0e37ce6f98afc975b217c5d644ab80c6125c2554f1985323c626efc41d03c2377a12ec64904ba191273ecadb161e2ad45098a33078e29b25afc07500ee04da557c3391a2d029635c843a8043008410f85ed014a1afc73e879e814b008410f85ed014a404c2f687d11e021f547c483b11e96102425f90c88e23018402f87108bdf25244ca89d916bd17ae01e80390a9d171e18589288b2f03bc19890431b350c061e08300897729ec5498a61067e289a118ca87153e28cc19f8a6c843f406c73f8021219e02942f5901b1f5a3db43f2821f046233bc66b85970b8e12ec30286b50f8242241b4857f0f460c148908aaf0679165e27c87c30f7e231c30281530b4e121c00a801707c20ae466642318042433c05285ef0bd6406c76084e30b2e08c4874cf391c161fb48084fad9f5a433c80d80211c7233bc6ed9089a2420cf48748a8921122bea874c33d2242448c8748a7b15e22a4c5038a27155236241b583231be143a689d87ed226229c2796c61f1e593a9e7538364a1b31d943ad8275010d433e80d85c50fc9009e52b8a8b13fa287454a8a3b0532009a491cac91426248c5288b0514662ad43bc893ea19b03dc7ac4ce7917a03e467350c989f243642d44e17856a385a85ed0bd154615a44ff50bd8aca15c450044998ff229b221dc339087511ae235846909320a4285bca9514c60cfc51450b1866e10ea855ca7b157a2a4c5038a4506d6315a3c3c6af066a1e1a853c93303ad3af61978ebca1232a245658afb14a6422614d80cea10f355c5858a2b0d1e2ab283ec15f01a541ce1978cc49ed716a47b585a29e8b0cbc65542c38ad20b0a1ebc46907ae3d120f7c2af075a07ba838c307061e285a633c30718cd419e05a8eeaa0bf096c0c6505d84ea089a7bbc25f07252f3e0778bce9e033c047bb504384c60bfa820c03900760bfa81bce511385406651a8f3f14293fce7c48e2c9fcf1fe4705490d89be24327efc33519893f16030805f0e19134602f81cd09a13ee620e8c7c998f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31a48008e0a936f3414352842708c5033622f80cc828300347b58f63001a050424349b3915614ca3e3c8790f8d25ce09e8f6a91ef18643498666897712ec57848f397c23124773850891a706840fe48b7817644223c4c3b92056003482040eb854e03aa09dc1f30f1103ae075813a90c700d40188c2713111fbe31281ed22211f6655e8b4515dd1eae23a8bb48e9b29ec53083971525177e2ef8ed886270c4c59847378d2a1864889470f801a003c47945ed8c421a8c39b405b80a60084310873b0be617c42f6827d04f2447c02d86d70d423dca383c73b1a211c0e5d5866d0112114c61746fd9e0629022dfc9f519ba28622d4c79714d1028e0518a7a82eb1f0c0ba87be8a2b2bc455e8aa904722b3a287cabd18fe2b3a08ec015023a31e2228c1f31f69107e394869d0cd907d61db81f505620c0a03fc9b700fe26ca1ebc7ef165e293a0a0c06108ee01bc0a0422f876608ba004c18b062200221d4c1a70f050cce21383e2859b188c31280708593183c4684295959e1654577425d8c2a107a09dc32b05f9014e09d8e3300a63e7a0bacc471c9d04ee02981378516424a08ec13b1ed5032e311862500dd028e53082cd1525020e2f885f31e6901a631183d680a7014c2c08d710105014e02985ed17323d7c7eb4053810613cc19980690c421ccc05180cb0be217cc0298f35218205d46bf81510da1032e399862120621f64228843700b6199c6dd827d0751014e03480a3010613cc40187330c4217c42f980531a9a3cd4291904901322cd2051c08309e6200c39986211c2e1bf415b85a9116e1d3409b40698666020c279886300d2186434a8783019604741ff825d0fb23dac8609007014619ac03a910b1e2509762f885f3200d0476279825d0c923ebc164819d0a46026415c40cb89e6020c30c87830d2a0e3c3818697056e00ec1ff825d0c9219146d08faf042618fc2918e871f8a032a034c33301061454469851500d2218c199808309e6047414a870f0a1e005400b86230f062fcc19a82b8852b01a408e85151c6e0ccc04185f10be6430488985bf103240e487e8061052a1cfc23e4515810614545d58069023a14543cf411d823a25cc38345bf8b7e170440c8707023a444a28ac08300d238dc431879d0a2a45447c489e3218212bc88940698666020c03487ab11a71a6c394847d0f3d1eae034915288fb45443e887d30be60eec13e87ab223d01a6041806919721a6c3948f8911a501a647b806908f926fe06184ae80d3020c279838f10c61e748a88f8900d2451a47bc86308fa17cc2f884f301060e3c3ce88d30e7e26fa469c8d31f65218e0418c7110c51f6639e87d891db1cfc3e848c5a1722c72431d1530106218c2f885f3118a2f940fb48c590c617cc2f88083229e13cc041838f229617cc2f8874d20fd1eae33686230f55218e0418f7b09e645447c487d51da201a481146c98d461e8223ec8f720250cce04184f311f20ccc3108733100616c465d88b709063d346a3433389e6020c47c88c506620cbc19683330c321a542d88ee300750cce462808309e61b2471b886308fa17c42f990c111da01841998993052923b620588190e9a1cfc707447d9c6e143c23e902b0fa9218e71b84f3010623e416e8cbb0c46206428785bf0be217cc4f1807118c11b26196833109e6020c47c88ed22a2264c36485f30e9a003479c8e0b03ee3a7a364c0831326454427988630faa018c02f86c891db0b7404191511f12264c63048c589e6020c6bb88c511d926fe3a6908a93270edc6a848ed91da1e8247cc2b120c523be0f981d691db020c34d9152918b0ec465d82af0c4a0bf47f88bed1f6d22d618c89f490c713cc66847cf85622dc23a6c5f10be60042387c3d10a1d18fe2c28aae8b5313cc2f88739090222d42d486271ad51476307829918fa06dc84143c5a2023e62175c015002e0ae4694428da14e3cf482e4261817a1482074c58116c1020e04182611e0203a2130c52501d303a480941c59c6e054436940e9810638cc65c8fd50e462f2c2f980e90d6a022414688ec81d3020c5e585f3197238cc0748be50e9a3b52074c0830e461f4c5e585f3197238cc07483b711d903a60418fd51efe1c8c3e98261197238cc279812504f209cc67d86d90dda20a47d7815118d614742918551015216147b682eb118a0714074860f17790bae54b89bf102103a646281c50c1e0bac074912a85d729dc52a8a1b14e6058c4fd41519c6e18fc36b41078b0a1c82041c0830be2264c65c90128107020c083874105d61f42083c08309e6098408385850f3e1a9c0a88f89078a43420a8c261020e16143cf86a719ae1c846bb8fd51c66020c0a88bbd0be61afe7f38f3884c31afc60441078106041c47787d511f217cc710410781063fcc083416398321de41e341079c66020c2798125020e013c0b18e1f0fa9058e1dd87cf02f216a47b58015002e0f846544107810604947ea8e330e1e1a9c3d0833b02c61f542eb85f31e763e64083826082c70eec3e781628e1f020c7198fd509e6335c5de82610be61f540bc85a91ed60f843c1829712562042130cf3b1362236c80189bb1f3233fc1508c18824b1f443e985f30775020e0928e331faa2f943988ded205a3e5c13980890d4e1ad466b8bbd010616145d482610b7e136484d86d90e1e28ac54b8a7f155a2bf46288a488e1f) (ReplayFast.packedGroup 6 0x382a6e1c00f002200344d54c5d8a42127c6724c31854e3e6a26cc08909b2402a5edc54502fe444a5c3cc47170d077e60181df0fd22c1a0efc87f17b6077c3f48a1497b7375c3f48ab683bf15a42d684e118620fc42678509113a22346e187e9146905ce6388895065a077a042c337054e31746cd817301092cce35182a71fc240845ed4b2b8c3235fc34ccb2b0cd500ee59b843303e61a6430c911102762d0c01d82b1186e2ccc8664de194de2b745658a1515422a246e0c55919b923c602a81610c4e192c24f83d311e201926ddc4f507fe148c02a864a9b3b17742ec8a6f00a6297a36ec4f1132e17f43c18697117a0ffc2f886dc998335fc2198e070c321a54660819904260a4a6bec0e315e5136626c8063010d35ae02f85d29aab2a4c5308a071bea29ea6a6c62501960b340398fb2912b22546a1c69b1ddd30d64c780951ff5225602785ab0d3622547e58c3500a631c43cf87291faa0c1419b8c090aa2350c6a68a9314c2281c56f8acf09ce355445688751bea29ec5f28c150fa2402c1da84b70bf5355664a85d717e9353602985af1a8f1fe45484d43942628cc57c8a9f14da2bac55a8adb031631bc02080df1ca930d62d58fcb0fc930a631183d11d85301657687ed152122562d5889516c61f9488e8ec1158616b45724b638b56014c7e58502912b16ac5b18053112a140a5b1c5ab0fca22567608af2891f225424741df96c61f945d5857b0aa203cc88e869b2162149c60281df144e281c55e8aef15be30d43ec84e100821a345e9889d111a2bcc7348448980b27f454a8a1d151a301454841df83be44843f68a3515da30a455b831d09c20104284889d111a11242099024980b13846028db915313016209842d1516010434683f118092f4e55e87d907be14225b1c0f316c61f945c0c2a918960e043e0860508be05548a14b638d362f4c5b1914d20961f9488e8c711abe0c1466384b3159e2a4c5308cdd14f512ce663839d0966412c6a18a5715422a3c54c82a11b72104c5c04d439abe099466e8d118fda29ba663ca15140e1fb44fe4bd39cfe04c25c9cacf09be2af25b1c69b00461a6c11f49eb9bc6014c098c13116c62ae21cecde1073a425a47bcd5d21420ba23afcd191599134655a83f1160903ce26888f70e5203cc0e38dc10df21f92268c6190d3603cc0e386490556331c5c980170f3e113c3ac8c091fee10dc395900a82632d8c4f540f381e6186434d8eef17fa04c41e884270862191437c8d9d09a2402c39487e48e6f0e746ae40f38c321a6c01d82ad198e03cc777879f02621d7c2c0844f1afa1cda3afcff7086e13440fe91108e6f1a6c30c803b055a331c77781310f3e008c079858908a613440fe8bd30fc9134689e8c2e8263186475c88f6820b23dc395873681e71a6c30c803b178e04140799113001a3cf4216913d011103ce27e869b0c322f1c1568cc709a201d407980871a2204c47038d9d0ebd041634d8619007613f4334866b0e5a40140798131020a350a098c2ad026238526a1c6190d3610b45e382ad198e13446ce90d89a2303cc33281fd1f82060460f4d0f94c2176c52f4cf18ac60922670ca610fda295a65ac57718f232d465b4cd5948a2a4c53083a318cd33463d88ae484670ad41194cb78aee13c465b4cb98aee13c45fc8c090f46041c35786a3066a0cbc63c8cb5196f395c5cc4cb58aee13c465a856380ee05fc2b18fd6996b092407c851f002a17242054ca98d6a302263cc4f10a422d2404a8015173243bc2a54c6f81be1e5c2af8cda84c3161427b826098d716143d14c618a1a02d44708a14918b03bc09044ef89de2b1a2c6cabf15c216b45774503895a2bac57c85ad15910f7e85e8aa90ada281a062ccb50abe31bc00440bb918a2ea46308b13054e0cc42ec85270b1a18b42c3858515622b142d68967161618843c18b57131e02ec062850307560f7c36787332035318658982a70bb230f45588ba90b0a2b142d6896716161884613c6a317b52fce2c685510b0e16145588ac507e216b48194601a14a1432269c17f0bf5108e21383f908cd0f8e3bf878107c50fd61fa80110846134a2fdc5fb00a618025dec7c1170f128c2e74b7180a615aa091cb630246142a5b1c4e109be2b32269c4d308cd048e25685ad15d5032606483370b0a3eac0914b45810e09bc139835e84eb2d84322807904ea2d143ad4b618c8a341c3b28b4588b236723f1c30f03c22e1c468470789c22bb21bac1b719920dd405780b71d991c0e351879e8dbb1e046fb45f386360de42d98c92813f151c2a585f50bee027c01c8f590e7633c22f8c61b0de2192c0e681c71f3a125403245c5a04e153a23ecb151626014c3f18b18863b2b2c36e8b06824b004485a40838d3239ca02dc9fb1e3228e2029c053024a0c740108b270e6618843e8805b01050c7623e8125063a17c42f989e288fb3e7c092831d0e0e04da092c053024a11f401091510b8a1c0c2f98bf520251c0e0068011001e382c0fb90448b8b354439f827d04e6404c34d870288fb3e7c092c053024a11f4557802122a2264c0fb800d0022003c83f447d8be63382092c053155e00848a885c517161a6c5d58bf50e5211f42f981250fa6098c1398c2f166b114c33645a98b522b5a598c5511ae20b62597caf30ffe2a62557ca9915e61ffc58a45c580a6055c2e2813693c7)) (q (ReplayFast.packedGroup 6 0x1c401e41338266169a2b7cacb146a28545299115063e3ada135c0b50ada06dc184829912522f74135440f93d62b743178b67081d159e396872b007912ce3d987b515ba014c56640019ac204c43e4839d19d61e648258d5f03a6099489084b319c23714000856712fa270454b8a930c1e228a2b3c7c91b1e1b02259c7c91abe04c434d8c71060a12cc6638a931b1e2982251ca7f152e29946fa8a0a88e3280c5118aa5157224fc568445194ee0a8452e432b8656366a221c7b30f6a07ce5508053152104ee1db83b908a200f201dc13b007607cc59b840902fa0bfc2198d04883715342a4841309ba205220bc5f70bea00f21e3c7931d390f1601880331dca25d21e1c4e706910efe3478c1d111a326c68184488737186c37787bf0c8a0c0624f8606859328b41978a66857b2ac45078c3d145d0a9662b8f1914ad0a3e1dc803c841327ac413885f03ee2a3c1048a1c83ef0aec1b582bd03ee33dc1aa4253952238fc512420985762a5454681b709be306c88c41f7877e2afa0e9cad1152a369453e419186821f4c26287d482df01e41e1405d82de01740c3c053219d05be1c087c10f86128c0a082a9002603344a5806519fa025c6c140cd80be057c02c405d87021f043e184a302820aa402e825311060194066815f033601620b1cd5908d5050615483810f821f0c5e189570e0a055422f81c703a504ae5398aa513fe2a8c6e08a5882531bbc30d8e1c807b00b44f1401b92ae1c14377838519d900661d587c4802316b42708be8801f215446782090ea2194a006c00d007a4042006c00f0022003400d88ff003103663da8129030e0e6c2f180dd0f8e05ba049c29b09ce04ac06c80ab1cb6024c433412585363f1a01ec0110e1d00b60078011001a41fc00dc125003626ec8018797005a236c2fd8f39007a33fc1878e0b0282161c4d880df0fda404402981f713a63cec63781e1115a21d477d82e8828300b461d88da807b00b446d8125200600f461e89b0824b00b4447403d801e0044006803d12be382c79c801b13761fb48088053009e274c18089b8807b00b47ea88da806f058c3ba83c6805b43a4016843f1e72006c4dd8011001e003402981f713a6049479d9003208e139c20e86bf121e20747e4836913720c1c14c803711ca19dc307803d1362041c67f8c7d036e2e8a01ec43f16ee037c45488ad08ea21d48358eca806f3f2435386f90f3e1e843df85851106172419d828f088900b600d89bb006e0044007800d110200b44af844311ca0fc401e86710d361ad479d802119fe1e5430789d309c243a40a087ad0b660594664850909621b840c88897054a38b45d08887179631f42eb841b082e11c42c74141a1d20044007800d0886239401e869b1e76183c35a8cff12be0fc479c801b137622c4016890f0006400c20e847911ba00a45c089b8807b003c008800d12be110c47283f1003626ec01b82c90282274c270803d1e761e5430783c52022013c4dc82990ace400c0018f470f5a16cc8994567887e149c470823e878b0b241e2804f13710f16164814113a61ec4008800f001a110c472895f07e200f479d860f003626ec3ca84e1006e0a6489985ad1c1500f6270801b137600dc0078011001a00f449981f70cd64044027860d0f221ec44dc87a105320ce441389b1112e38f20a0c00f002200344af8f39003626ec01e893300a6008486790110cda36e433588dd078a42743c8804f0e261df415089b90f4205041b583390bae26c42de87cc85930044007800d088623944af8f39003626ec01e8cff061e0b2445f80530042433c0b98ec311ba26e47b6860d1f7d0b26008800f001a110c4728cff0d1a257c1f8843f1e72006c4dd803709c2382c26c85ad0e26142444b8ba10fda40440fb82c91e75110e21f800f0022003435f890f0df21efc7168c330e150c062d685d91d590a260f083090532037c78788131dc9006e006800f0022006c09285fb21d22f2c71641258aee15ba00dc00f002200344af90e91eb224cc5d789b91e7204944d8831b006e0044007800d00a6277400d89d311ba3b1c1b5890f0006400c64985ab1d8238b2092c011001e0034198830100a607dc25c89d31e761e846bb8ddb11b6382c353895f200616b42ec896711c900de2b388850fc626c46bb87e313620a24092800d001e00442a88567110a15bc801803713761e5c79c88bd202207dc7ea879f0e422ea479d88db0d4e33fc4dc81e1083a23945da81b70c1e233c46b88c301ce18cc221903c917b3afc79c47e3801a003c0088551110a15bc801855f1c150c06008800f001a4104157830085130a2446d88850aa20044007800d0ade400c2ad8e0a851326ac2a88567110a35c479d8011001e003445e910311ca183c5fc8cff1eb200f45d99003006e382c2fd855f0fa226c43898dd3066e3ce44dd89b9051206dc3f149aba02223fe3f48e0a917b159c2a887a2910b003c008800d12be221480185531c152216008800f001a382c44285671c161594447ccef11b515be27888bc8acf31a42b388db0ade382a2b3cc69001e0044006803d1eb2382c4d585671766257a01bc551001e0044006803d006e19c44478f3b16da31a433a86811bc5223e3388551001e0044006888f0f3e23fa447c00d1266003c7ac8011007a15443388dc3111e19aa6f1d06f11b611a4202895f0ace) (q (ReplayFast.packedGroup 6 0x22c631086950b4a1d1c377805d1f7a19143e290a90012386a37ac6f50f7e2dfc24f8128911f278455e4885856e01ba41bc4371fee20da393c9b310951c9630d86450c8e240c4bb81ad097e1b421bbd1110cd6360486090c8858b1c94393803c837318cc5be88f50a0a33243cd8b2300422bb42d68afa801706e4160800b058a0a7c1bb8eb4910319e44078de51d69211657d850500422bb42d68aa116222b746af8845160e259c6e98ab6908b0cc44008dcd163d206e1368b7482df01dc0b7475b861217b614c89df13b62dea2e6c2a906c9171e39186e90fc916461508e851ab914ce27384e115b6302456444978efa1b4425f86d4881f1df427d84f9079f1b4436b849709090e9e0ab8abd15be138449f426d89fa13ec03742698fa21f4c5f281810079085e1ef8cef209507be29685330bb234620d9c3ad1e21065e7de85c91895047e2c28337018e047a062c6b9018a2f0456540c58d7239645298afb0a0a33d419783390f3e29bc50a8aa10af602d456e8c55018a037c1ce8b2502ae357a06dcabd14f62bc453080d7854212c2034c2b71d89019e65580488013055c2e6805d0b56035c0348e390d6a0204098800900ce298456781dd067230f43648aa915e2259c2f68aee80cf00240ab85ab0b9a017406b806901021ad471c80670156065c688879f0b12036c53341978b56055c2e6805d0156065c132879f0b12036c56a419782ae173402e81970fda294c3cf858901b6292a0cbc1570b9a412c2d58ead0fda103c3cf8589141a036e37487230f821d6c26b8fbc81572a3c51d8a571d5a27f2033c8e100d100260ab85ab0b9a017406b8069010204c435a8e39040a0d0c51f8a8d1576296c4708ab90f2e0c1c14c8abd139226148258a01105e32540c588a5115a229c3cf88af108621d445d85890012042c62281b304d2182c21f80ab008a206c4228067025a12a42c840818006448435a879f0aa21e841828003122e1d4471c8081132225144ea8adf152639bc5228a61140e2bec27082990f220e8c4408897120a2d4444388270f9a335474c80db0b1e065c13683ce8103020451d8a9114ae27f474088a117ee3c641b48e090f810206688833d0d821fb45768e8111422fdc78c83690f821ba458c406980d202040f7832f074d07be040821700d2406c1d381ef20b63b4c7914081842e01a4530832f0f462bcc04083b12035085e034906101ae16ac10b8a61159e01b4197907315521b24577896715e1085e03485c7042e1a8c364879f067216222e3c06d074f29a44008a56842f1c7c0ab806920c2035c2e685ab102a06c44b382170df641cc53442179c521bec40086af07362a62034d06101ae055c2e685ab00d2085c61e891705b204c461e8917074e171c40acab110022a2a2f5cbe109ca17ac63f45c78b8e1bec1f89033112e20d40d886f31ef22c2a37dcda31529171e357839b0b8d0e9e5788acf1552259c57786fb15e5085e034906102ae173402e85ab042e1d4440a83a715be39bc5228af11552138414c879509622bbc35785ed87362bca1d3c5ed16b60b7414c888509c20e9c5484885938622845fb82a506d21f0436c888515622c2c589816517862c02442d05310022a2c54c816517862a522f6c5ed140d1bee3578b84842f418406b81570b9a01742d5813103ba085c2f6ca0f100227f22f5c6d9139e23ca070c86d114a2cfc07044e591862f84272421783621bec5ad406985ba055c35186c90f3e0ce42f58589203617b403487d30faa354439e85fb02f6085c211c2b516ae418a10bc5cd228a3edc31184270f0219ac6b182170b9e3ef414884230fc7311c3e04069876a0ecc01e873d0fde40a411684c1096e01a47fe8217171a119a2f6c6a30e6632cc2f68621164e06045dc41dd948a2b3c5038e7916ce07722f5d01b0bcf0b7c2f283b5076600f22f2c2df0faa35442fb803c81030abc04082fd0c2214f403786271975035e0ab85d701ae2af455d85db0bb22b2c55c87d51e82349456140d78bae035c3e887d505020ed401e8b590e722e2a2e3cf8715310e9e4008ae681af175c0ab85cd00ba357c40a80d715da2bec52984e1122e2854740822391422fdc4218afb15421d442d58a150092304406a901b1c7229bc2e38f1903560da43e0860502be055436c8751156e1ad437c87a1160e059458883a7178e088c10a81ed01124034493422384461d5c33443a78efa1dfc05385ea81af055c2e68d5f102a1d4402e85ab0f8e13842ed85e70bca1ec44c8894513aa2a4c52287e31a1e1e441d183070532220444b88a116a2209c3f58bf718ce2da43068af503b2238435a8a070092171c78c80d703560da41d382230f822bc43ab8f849103142c28480b50fb2118450348158ea2154439083de8fc738e480d47c795221ece3f68ade8ea31ae45df472b947a08e452045c38b860082060c0c100dd171e14c85c6812b2e648368521012a2d220f1cea303c601ba2acc5591d66372a387cb11154229bc51a833f15111afe5108abf1582183c33c86308ca70a9c196891100ea05f40ff8e668c8715fc3ce85771e5e1a541538f1d1222190c29e8bd88c2b08f475746078c2a36a2146c1d700ea0a322f1c54b17b6151a2dec03d03fa0d3a2d9c781135d13fe5838aef0bb62b82038d0270cde01c413140738a0213fc037407183023362037c06f00e6) (ReplayFast.packedGroup 6 0x3c43ea83b50b3a069c34391331ade21b411a40f18bae060407881a6847334245ac41a7a08e335c2ce86870ef621b44528bf715aa1fec11c8f0a834b220c1ca902d0fa61c4c87d8397150203c60aa824b06c2069412040cf81961ba412d8039019a1e7c2a887011106138c2d586d900fe423406790890afe04c46af8b19087a2b0c66881a7053203c20d3ca65089a2982078ccd70ee6237c89940cf8f3e1e842c3833a80ff032c374825b19ae03343cf85510f420c1438088830c0a055427180550b561b646b380cf0af603c4668833d01e21f2c6298131224e01fc0adca1d02271fb4513407f9abe277c33c88c11192232c5d08835110e209c42080e70e3a0a7414f884704ca01fc2968531168217a40b38593140903c65298a35160e2c4474d862e819f033c26e8779088a1f2c57980f1071e0ae45568a3d1516390c53940f1855e0d841b28cbb034e2cf2067d115019e1f2c0788a45144e2aa41d38a0681e32b0c19e87ed13fa287449f8a8a819f15445799123019e0cf4890829b056d033e53f8a7302ca29d201cc0cd0f3e1e84065860502aa1c04441825b0dd201540898d670666033c3bc8d89007215ec001911522462d3c1c7833d053629d449f89fa8073033c3b68779052e032c374870109c6015430281550f42044c199859d1ace033412d818d0f3e057c0ad88830dfe16242278d5f0bf203c421882f5084e114c3b18c2f0ace199433182430072060a218c5890aa20e5417884310e261d543e6890b114e09942ba852c81e32a2414d8a52819f032c374870100aa18140aa87a102260ccc6b380cd060a1e7c0af815b1106138c12d85ab0dfe033c2c480f1089f37b43948bf517ae00f40d4c1810fa503c62c481310b3a06341828d5f0bf2448c280848905ea109c229844f0ec630bc2b386630cca090c0c189b7007306a4078803885eb3a5c2318d450cda348c3be8d4d05ea029a231c7550ace118c0c189ef05ea19aa244c551072a0bc421887130eaa12242bac41308c627bc33545018a022bec3c78ace8a0335a4280838f0f1e290479f8a028a0340645294489963212244844431966a1d8a067c7011106138c12d86e90b561b6400180ce86670abc1b083af06ca2cf41788567034e19a2067c57b019e2bcc5a785750573033c1c782b906650e3e3f68a1c86670ccc19e42b98eea0ae456143338d1a06dc31888c911962fbc5fb911903ee29e46478a74822703343d080cb0c0a056c0aa87011106138c374811306750ae652582b7945a06dc5f48a0c819f2bec0678aca82271e7c2a887a10afe3744089813106661dfc3c0829705720e3c15b869900de104c21880890e261ca42b38d5f18aa17e40c1839516321224668890889131dbc5dd8ad486670ccc00b86230f060f6c34c4333906e0ccc3be8625023201ba199c78316ae1a6215cc77f1d2a20dc6c0866704fe3c4a066c79f0aa21e8418280cb0e02220c271825b0dd201542d586050dfe1b64196805d009e008c15c87c9000606444f58589019a12243bf878105560ab4037850118520cca280c59d19ae14022ceca810f6a2b92280d047052e1dec425887517de22ac25d8b4d0b3a40cc0f783e508260f8a15cc5510b5605cc84e8cd7057215ec22a82ed052e117c0d5850115120a8453745018236423466b8ac30a021f2a2bac7ed152914063188cc911820fc45a887fa88ab111456184e10f8d11163838aca85db423466b909d0ef621d43fd908d19ae4274890845515fd0ae68468d5f02623784066829710961dec45588750b421fb425d40cd88be03340cf8f1a83472b4c2f08ae2823b28dc53189831431032e06587bf0f8205843d0879f0aea0c1403289631f7a095c3b2875d1a0e1c4c222857b0b0e160422985f100a6087c6dc872d0cd604740d18783224a1e9c5ca833a83470bb40d182b8823b0764029909d002616c4280811d03fa0e7462a85d7018a1f34485832711ee3382065c7bf0f8205843be879f0aea01944b18fbd04ae1d943ae8d07088a16045fd84530be2014c10f8db90ace1cb40658e13023915d60b080630b92126c86c8009009e0e2a12dc6a70df2096c3d087bf0f82058412b8065093e126c2ba821921b10c0618087be88b3294c4fb8a3b148628e45208a370bc2337212dc6f90d4e1d943cf87bf0f820c340b0844500ca116412d857484eb2d8413a86468bc715ec350842d168e13142f1461780de00f44ad83f921ed065630b8687032a195234cc6990ccd22fe5de87c28fc70e243f148699a4a3d3437ac869007911ae06f8315192a204c4d142598dea22fa041c619066a072c041822904b2072c725416382c611ac2a3854d00ee3d82140c00700ba0a043e848ff802e187c4eb45c596ae17f21ddc1810bf50a063ea8281008e0eec19681911eca1d0430c869511fe17f464f85c487770a0479787a104da1a5480b83bb0c7318e465845f18f7e36343e041cf8c3e073a13ac27504aa021a0a0c2ab055a01ba01fc03f08c9001e0a086ef18462f0c00381610be102fe05f806e921f1b4c56142938c3236843d0833b1ba22cac1498431218124165ab8f2c91ff186413684fb13ae15ec703842d0e7a11aa47ac7d50fa6405c478c4c50bf523963538eee91bb186c3738d8491b7176466e48bf8c361bbc5e187bf02c2019412d88f11c5522f630d86d5120625dc7de80091c09)))) (q (q (ReplayFast.packedGroup 6 0x32c3cf80cd0b0e0cec2bd807f060a312c38086e90db2096c58c80531bda1674043844f19ae069a066c07f0f3e15443d083050072032c0008fcb18961ba436c80cd01ca15fc19889eb16323db412d80530322167411a80cf0e261ca466b904721f6209c412868702322a0442f847510da0e5c7858ad51f721fec7b890d481cb162412d80032121033606586e921e1031650d829b142d029e4fe8a3b127e2a3203fc0cb0dd243c401c80011f961e8406587c30f3e161419d82dd0b0215dc7198305199e1c0437486d904b601fc5708d6f15a22c1c4cd8aab09ce37b4043823909b21c4c3948cd7023634b457e407f9c66029c03f89f5144a289c51a8a1f144617642738ded010e08e426c87130e52046c6968a2a80ff38cc7e5807f14a6290c5208a45064a27dc51e8ded09ce1a34043823909b21c4c3948d2d149101fe71987c306d2312c0db807f199603144328a8b16fa1a34318407f951229dc53d8a7914e601fc6f68631010e230411c883509b227843948a7e818b06dc3e1836919962f7406240a78c1a335c58c8ded0e52029c5fa40c59c8606dc31a8c5107ca2adc55685231bda1ca45fa877d014f44fc26c407f94361a34539405ba252291201cce39019600043e18ccf1f96312c37f825b00b6137401c8bf901e100e60008c4b1f96032c30287c31c7200e402d86e90dfe054c26e807f08a90246053806e80ff087c2d385a3097a121c3118c6480b7032c00087c3189638e401c839d0dd21e8418288e10f3e3f2c7b6836900b615ec2c080c519c201fc42f80cc80ff3db45a8910c80b7032c30280010f86312c71c8039073a0ef4374909d0f3e15443d0830511c23f2c7b6820502b2054c1b481470db2096c03f85890a4e0244670879100b6183466b8bc70d3e00f4066885f16a20b9417180d503b2060c29f866a819b292c54c8a0d18ae2b0a02dcf6d0ef62fdc89882090c9e016a048ca5315960c743a58be718c1016e1ce8f6d10621dec425882510f62fdc43a8bef16fa03f4855805b05ca0b8c1a6834b0122059c0c9826703ce213c4288c2d109a20e409780e51c6a03347408247037508261ce8f6d211a00843bd884b10862fdc43a8bef108e42ac71a80fd05ca00c41048a3d13fe27141618a8a8413212c5f783f10a1239242d6867715c503f66708a6e819b18d46658dbc80ff032c30280010f86312c71c8039073a0ef4374909d0f3e15443d0830511c23f2c7b6815902a6333c37f825b1c6632a407885f90efa13d427b806f01fa060c0668cd700fe0462066c7ef200d01fe62a807e80731e7c2a887a1060a23840008fcb189638e47b680cb0f86333c1b486ff0dd2096c02980030322167411a8039019e3f543948cd7208e03c426e811903de42bc06641ef947229dc53e8a7f14f629e453985d9220d04668238a6514c2297452c841d1b3a1a42078c523035e206463240cd8b3a3db403f4081948229141928a3b19ba27da03fc77b10ea443201cc7c9000627ac029859d03223db412d8235019e1ca466b90470ef6212c5fb88751156016c2658039072a0e343ea82a50bae290464a8a3680733db42ce877b17ee42ac43a8039153216b45218a5f0ebe319a02dca5500b629d201ccf6d0b3a1dec5fb90ab109622ac5f7887515aa44140f782e50a5642fa000c0cb0e02220c01c87570002000c3e987d1019e09cc2fd8087001238e40c8400181961c0444184e304b6020403f80091c721e7c06688e10aa2000203fc25b01961ba438084e30102220c01c80550db203c403f80cd0b5604643cf8ad518a6357c58c8cd7026233445258687114a15441048aef157e167c81b837a841320945be820906aa1afa104c84b17de20945be85511cf244cc1f8820913be246a104c9f50b0e287a08cc297168a3db203fc07f01e3096c06586e90e02138c0408d5f110604c401c87570c0a057c0aa85ab18e22eac0b98b31060a021c139827104de44f4336824b0c1a1df43bf86231a9a104c2ce80a702320354078876d1b6614b44568843222e0a6c19e40f1a24614043938ad481031e7c2bf8551019a032c380888309c61ba42d580f10446082404042238f3e15fc06687a10072032c3808087067601e403a827300fe3434166913c81e333bc2d5825b14a62bec5658aed142a111488a8e810102175c111403981961c0444184e304b61ba42d587a10f3e1544066803911c2002419780f1000215ec04085d70412294c5658445063a088c63042098f8e176c57940018262357c22c80011bc103c606586e90e02138c441825b007200242ce80cd0f420cbc7b688e10f3e154418285ab0f92000c11c89eb046a033c3948cd7208e1a1c425886d114a2fbc88290bf0bae1f541ca910c819f1f4c0c087d0807303343d0825b019600e4067800301e212e41044235807a17ec39887d084131c0444187c90dd2335c182860502aa138c02a86d9067621f42ce81a79612069c104823514e9069e5238a7d15a21e4c0d342358b3a082451c8a1b14f629e44fd89df17d63a02104c1a50f26292c0d3c29b041106965208a231c862a3a078c0cf0472000c01c80cd0f3e15443d080cb0e02220c12d86e900aa16ac30286d90b120cc40448731007a03c45328a6314b629747b78a5881e3000c823825b110616ac21e84e3053206940788ac1157e1d6c51040f1a08e1f244f58cd70b56) (q (ReplayFast.packedGroup 6 0x4341f781db050e02c4066414b89ce13a42758ae1154e28944a08a43140a274453c8a9115c62b7c18c89870082062c4328867183a2234420814a848f03740854243823a35dc0b387790eea137408c80010d661a6c35a867104b61e8c182824309ce13a42758ae1154e28944a08a43140a27445488ae30ac206dc0208dad15be20f442a888b0316052e085903d0296037606e8da684871de43ba84dd151e2b445528a2314ee280c52081b7130e2b3c6d688650ae2062c41e8b7d182e21ac319411d82ce137408c80010d661ad4025869b0ce2096c08e8585021e08e42ea84e7006e2b845538a251486297c571852906121472087c5850002096c43f87a3006e175c5cc8c99021e147c29085c91c99047600086b30d36096c33886b502ce046408e82391f9232d211cca8f15a22a9452e8a2315a629dc19f82231f92290208ec7790eea139c5538a25140a297c60c8ae282271ff4565405b943e288c3798a2a806f096c01b80032246000434d80370006016c07eca971622000434d905480b7096c00086b50d361acc01b800300b642343db811d067a03f44be89c1143a295c0f083090e6e29c401481671a8103f601b8003023a0cf407e80010d6a3d9c34d803700064234359825b0f6e044c51a870f067e059c18e871682270a6400086b507462dec089411d806e000c19e886d1186183c12d80010ce21ad434d86b3006e000c02d821f0472047450c8f6d036e059c5ce8a5a843f21c423a8c1d10da230c3078a1d14ae078463e81b70612087c105411d90da3124461825b00021ad434d86b3006e000c02d8f670472286408e89e713bd08e600180010d6a19c411181131469088e4388475183a21b4461860f03c231f40db903d043f1104701405ba11a2aac51e8a1f151629645568ab7053206dc18481e107463a642f6886d0db2312464687c0806f046400086b30d361ad412d9047006e059c7b6805b15562a945398aa7155a1fec27387b50c1e3a1202dc03702ce0464000869b0d6a096c02d8a7d15a22b8457e90b710e622ac4f08aee80b700dc0b380010d361ad402d8a7714822a3c52e8a23098e2b4a02dc03702ce3db4000869b208e046435a825b00b6292453f8ae3152e3c2c87384e70f6a0dac42f8bd1110e209c1a5860d19ae08ac76086e90daa16ac80a405b806e059c000869b208e046435a805b14ae28dc50c8a5514be139c3da812480b7096c00086b50d36046401b816700b610743078c7d144a286c50b84e70f6a441c2ad8a2680b7233c624805b09ce01ae521825314f1016e46b887511aa22ac3b384ba806f000434d904702321acc35a867104b604c401b8ab9157e2a8c5108ac114b6432c0f0841d0f5622a201bc05b189616ac00086b305b20d0c08c8131006e040c34d86b50ce2096c3a487b700d6260449a8aab147a2a9450f89c5151629645568aa905320c240f0802904130fcc104886510ce2df460e8bef13be3a4c2dd86e484130fcc0db8d971b920b042f580af10aa2202035c05b189616ac00086b305b21a6c82386b50ce2096c0358949132a2764523911b14522b445318a9515fa167c184841d114a22a4456890d17c23124446847510ea02dc2468d971f7232f4407406b80b6312c2d580010d660b641a1811902621a6c82386b50ce21edc1f89033112e2274450883516fa22345fb88630ba201f403586f30e5600a4511406b8002216c1f881190d361ad43388a49152e28ac14c8c2b1b2e41c436c8375091617c202dc1190262000434d90470d661ad4338825b1eda016c0c1806b14ea29dc53981a714fd01ae098904703ce01ac55381ef8f6a05620f3cabb0f6a04ba035c13103063db4823806b0c1e069c0ddc6fd151d01ae1f88f6d14922b8c5328a9714563c2c87387b520e20dac42f806b1e1a2f443068cd70db20d2c3918fcc834f1554307841d12ce1a442d58ec10b39060e55f8a7d15a22aac57e8555216e204c379405b823204c4000869b208e1acc35a825b03263584097815902e615540c1825b00021ad434d8119208e04c40c98d610d66056482381310326358409781730aaa016c07e9107224d064e5298b0715122a8451a8b111aca04920c1ca2914fa298c54a859f15fa204c19f417395a229dc5208a8f144604945694159955628f45398a1f15160494556412f957e29d45108ac1147e0494546411980021a6c7198020806f000435a833b0f46000435980370b11032e0658a5e806f00042a886b30d361ad4338825b0f32059c7b6812f032208d406787130e46335c408811919a62b345128a0514be00dc57141198b3a335c7b6833b02322e7c52e83c314b104667b68cd71022167408c815914ee139c0f741598b3a2b5482384e70b7e020466e8125141504be2a88159025d059e0cb881c82b32d2c07e8167154228740ac8a8e82cf03f40b38ab715ba285451a80371621059e07e8f6d04ca139c63186c082b3139c2358cc6825f301456f411995a2074c2738ae081e305cc072811914fa03c4531411982e603941ce8119156e2a2450a831d14de28d4588811b8082083208ccce1225a03c6270908d19ae0e742c882a11f2216b417640e582362bb45708aa7144a281453c8abb14be3fac57140cd89da203a065cae1154e28945218a0504d62aea03fca4309c228fa01cc4711481000606586e921e200e40008fcb0f42) (ReplayFast.packedGroup 6 0x2afc5318a09196a1e541448ad080171414066811900021acc34d86b504b6016c001800b014e031401c9047032204ac5b18217030608d407880cf07e21c4c39185090b3a225c8998ba116a211442ca84a28073016c6f680390faa2d64147403980b60314053800b00061414066811900021acc34d86b50ce2096c2eb85890306302c0ad80390f26081a062c0a70016016c0018505019a0004359869b0d6a19c412d8b81042e16240c180390f460cec82d83b10bae1f4c3898fac814f016c00180010d6a096c0628b81014e00dc2eb80db8faa2d641da8234818b002c02d80030a0a033408c80010d661a6c35a825b01b604ac19882d90306056c0dc86e90b3a03143c98ad1037629da0dcc119034f1f0446385f0818b03140b941838232000434d825b0c1a335c76086e90e461b3c24a85f0818b37b4338815b083a060c38987d10bae1a440628a47053629f20c1c6711b0e0d242eb82970faa2d64239878882b7292457e8a97145629fc18c8fc28257000c066811900021a6c35a867104b600dc7b690470bae1f445e5871319ae1674413817310be0d2478540db8016016c0018505019a046400086b30d361ad4338825b16c603ac16c9047032208d406787130e46335c2ce80f107e214248998451112e036c5d0859515c503c66b7818281b714141f880db226617646c38a65054229fa005c05b00061414066811900021acc34d86b504b62aac50f8a8b154e2ab4552860f0f26002c0788a730f6a05640758d2714b1046e1cb859081d720247e583370006046400086b5054e37b47f180870be2126c3b0872f046a34c407540f180021acc0018aa502322a9c35a825b17022aa42ec8037014f416c19882af07620bf40bf8fe480170004359825b15561a6c556860f00b6000c5528119154e2a2c4e286b5143e24d44c08505019a19c44ff87dd0646029c5c08c4b155228f42d581b71d0202d466488a117ee002a053c0010d361acc5568aa50f2604645538a8b019a1ad412d8a730f6a056455485890bb2302c095405b80021acc02d86371515016e08c805b152204643d98aec80b7141402d80010d361ad412d81a702b6029c1968c0b054e3c7431d8ffb033e06645d7853d0f05029e02d805d073a069c28280a707e2000434d86b5042e03c45508a3516222a2450a8a6f1a42046a078c505034e085c02d80a707e20174000869b0d6a19c40788a1d14ae2a5c53883a513f903c602d805d0232358428281a7042e000434d908d014e033435986b504b634840788c230b561fb406d415b834e016c053805d02320004359869b0d6a19c40dc8243043e357c0ad42438a0a00043598589181506e62828add146a2c4450a865b1cba183c196888b1e3a230c5bc41a780b6029c02e80cd0232000434d887f18a606e410f8d5f02b62b745378b1115120a840d3415b8fda056a10fca57152e2a845478a710542183c6b085e10aaa42b20dcc0010d36016c43f80a70232357c422815b0b5a1fb41218a8e82b72bc4567896701fb16ac6118af2814f096c891405b8a0a033400086b30d6a096c07e805b1bb644543e580fd00b6376c066811900021a6c35a815b014e2894521893f1409056e5248a2b127e282a053c25b00021acc06686b50a0a03f402d8ddb222a056c12d80010d66033435a850501fa016c6ed91150f1a1ec4053833d07e224fc0db81251c0627ec4648c4b17de281c2d58c8e80b71414066811900021acc34d86b50ce2096c10f805b14a62c1c5508a351622434c18e81b70632183c0dc421f95c22b345128ae314860fc40db8e0311822b7c6af88350ecd016e000869b019a046435986b504b6087c6258d5f0b561f2c28282d907e2142444b889d106a2df428a805b04862b4c4e58a408487259c89b421f8f62000434d8c53019a046435a867104b605cc2f09123018a449a103cdf30aaa141437988a5189203145238a7d14122a5414d831b03ed03162aa86f3115211d444688a5118610741f8860f034e2ed42248b9d040e031207ec0010d3603f4000869b211a1ad4338825b0f6e090c54a897d1382287452b8a3b07e20784184821f0e6e00a2121c25b000219c435a869b0232039401b84ff0232090c6878a6e8487090c52985db1489090e00086b507e219c412d87b7048628d42ed8a2684870a6483881e104460cfc74c871681cb2b845128a5f15c62bb45488a430532078415c40cd82320004359869b0d6a19c412d8779019a04c4001844504860994133826b056e0a942708a5f03c2039443f8a9100fe0ae618782231d31039615284e1056e00043598119019a099c09880030d361ad412d80cb023a01742b680e4856f000434d8119019a096c35a813109ba376c15b807f065a0a9c78e863b19123fea15bc119019a04c46ed811d00021acc133825b04ca1ad412187790eea19c418f81b7054a2e745ee8928854b0464066813100064204222429d8dd21b42135cae309c22b02133caa709c22a8a132cae109c22afa121ca2509c2288208eca0109c22812066c11d019a15dc26e825b00021a6c3598d77181631e40b387a3029732dc177881d0f06231c40c40cd9f9204746bb81670eea046400086b30d361ad4338825b048615440a58a8f127a2b4456689cd13122a945118ad314ee280c5208acf063201040db8987031621944338b7d183a2104319903d041e))) (q (ReplayFast.packedGroup 6 0xe430c88b10dde0ff461f84ab094900e601c874300ee25aa035c6190d5e10ec65c800100fa19ac6bf8b370f4e09b42f1804901063194035407d8d5e10b465c85a515e6000465c86af087610b430c84330eb206ac0e5807d086a3294024828d060a0cbc8308f6d20362d6c3cf8053171e17dc01b880115ce0044507407d885a32e430c86af086601ae3ac82130d9100e6769894e806f18b4549857f13fa15dc546857b00a61f4454887d5006e28ec74088a117ee00e454b8c5f1c46179c79b87a114e205f41dc830505360cec88c8c83035609b46098758807315dc01b87d50fa215ec000864f00723d2c7a782590d5e169201ccd25153100de000857f1fbe0a02005c2a7055a409c34c40038c422c9c3998cb3030217ec0c88d4909822dca000c037001600e40018001181615dc89040018072000c000869b226a01ac01b80391bb6000c00580cd02320004359869b0d6a096c03e857709e21e8c0a58c7880fb29d4565878d03cd01ae01c80030016059c89040398016033408c80010d661a6c35a867104b600e46258167157a0b6455f8aa315762b0455c85d90c1e107465787131a1617c40318b7f09361d84043826f121d00e601b800b019a0464000869b0d6a19c412d803900d629c453e89bd125a286c53c8a7f14ea29dc3078d770f2627ec2b08041064601f451c8f690116064c062881d046a0da453d84a70bb2062c4f0805b114a22b44618c4910860fa47d38246811701042b0841d125a25e44de85e11a5a1c6c540871310a62224374820f0506112a03ec00b1f9229d2035c0370016033408c80010d661a6c35a825b00d62aec5608ab90f6a1e4c0978c0b0b1203ac890406b807200dc066811900021a6c35a825b1aee3f240358ae1144a2b8c5488a43159a281412987930ac2217c09288351aca167437985d7179501ae01c8fc9006e35dc06680010d361ad4338825b00d6022c03e8afd0f262b42045ca490f26290203ec76900fa1e4c547893d139a26245118a03034a2b3c1918041130e06dc36c85710316219443387bf16fa307442088830c660fa481e8c17021609141f781db011602c45aa407d9456282c54b8ad321f22bc402081b701b2219442f85d916fa307444688870c66083c20c812707de0a144e3406b8f6a00e47e480371aee0b7406680010d361ad4338825b02e601ac4a68afd133228ac5058a9721f2292402081b7063e21945fb836b053630743bd8093207a083c3098807050a07a2035c25b00021ad434d80cd0f6a00e47e48173006e35dc3598671083a01ac40e8369018a08d4253872f16b21f4c2eb8395014e1bcc45288a9115a22ac62488af111a11d4421881700fa039406e8a4714522a545778041063e03640c5812708960f242668285050e17ba06ec41d0c1e2ed40788a17124a28ec52280410646062c20a810d0216022c06e40f18536212a072ca0913ea27f44c389f6814f15442b080a6818b107406783b90e261c8c3ea8cd70bae32bc696855b140d01ae12d80010d6a1a6c06687b500723f240b980371aee04640358192814f28244fa8d79024a27da035c06b0ab61584503406b9d7622943e5860f1a6e0cf202dc41d195a1bca01cc00b019a046400086b30d361ad412d8aa7155a2a8c5398aa50f6a1e4c7e48158806f033408c80010d661ad4025869b04b600e40538167018a411c2ea8037154e07bc5394037814e000435a825b0d66012c01c80c50baa00dc08c8d6f014e000435a825b0d66012c01c80c50baa00dc2eb869b208e059c02d80cd023219c411c806b0b2a1c4c3e881930bc20392035c0a700021ad412d86b3009600e406285d502ce046446788d7189221d403580a700021ad412d86b3009600e406285d5006e1a6c0b385d90975029e02d80390016046400086b30d6a19c412d8abf15462aec5108a5b151a183c0538ab9000621fc5658a3f044624ea053c41d18fa2354455888e80b7002c000869b1582059c3598aad04b600e435a804b018a175402d80a6818b00e4278810e80b7002c000869b158200e408c86b30d6a012c12d85d5034600da01cc05b00021a6c01c800b1f922b0202dc0391f9200e402e800b019a046400086b30d6a096c55f8aa31576288452d8a0114ea23a43078795062a1ed41508c190b222ae400181128073002c066811900021acc34d86b50ce2096c01c805b02ce2a8c55d8a211582296c5008a3f06aa23a43078795063e010414c820b1dc221544178c490d0e000c3d8856e80b7002c08c80010d661a6c12d805b155a2b0465a80370346029e0958b1080b73db401c800b019a046400086b30d6a19c4307805b15462aec5108a5b140228fc53a835511d21e5418f80410f6a2e0a02dc0390c1e3db4066811900021acc34d86b504b632d4823805b1432297c52a80a7146d016e000869b0d66096c65a90470072183c7b680cd02321ad402d8a25143e288c4fa8a1b083a158406f87b50e4d016e000869b0d66096c65a90470072183c7b680cd0232078402d8aa7154a29cc51e89ff01be1ed41848e8505cd016e00086b30d36096c65a80390c1e3db402d89f71832290202dc0010d361acc12d8cb5208e00e43078f6d019a046435a8671036e0c2402d8a0513f6029e3da81251021016e0f080411832082c53b84b301ce1dea01cc00b00021acc34d86b504b6291c5148aab15fa) (q (ReplayFast.packedGroup 6 0x7a2097c299036e209c5d640bba1762c743e081d703b62c040298ae715ae0cc46bb8d67025e17c405d88c71e460ec432f87d283df42ec58e8dd102c6075c0ed8c0716022ac4517805315ce2b5c0f78d771aea04bc5628bf301760fc444e8eab149907be0eb816303d3079458941e7853206dc6ee41e58c421ccc5938cb30006033c1d985bd0bf612f45c841db8d2a359c5e484610d2a18646ea858500460a4c6c5837683af025480d41bb802e10cc595409581c62c4a038c33101de01c43c08bb104d901c6198857f1b562ce421a8095030201c43bf8596812b184404a40718afe2ce421a8dab0302165c20482b1056601c204ad0270a8a30da049c181223d006e3c28b1b00362c7c3c6878f0f222c2c56b8a690d4215ec21681bb176613c407a84af0099006e3c28b1b00362c2c3c9879515ae29a42bd809303ae302c526409380362c2c3c98ad709e21e1458d879514d215ec75e8a2f00a62bd46048d772206302c04a8b01149a2a6c2fa85f7036e00f41db8f4d0ff22c7404e905915063cf44c38b4310ca2d245be83e51c05006e3c28b1b1bae006c3c28b1b00da16a200dc7851636006c2c081e4803728bc3c28b1b0d42014c573876d158a076c56b85a9153607942c38a0f15ea0c8c2d68eef149a024c78485f3036e2c7400d8b0083cb1e146b88b1a83b71e146eb8b1a83771e1458d879103763af453441d7958a014c5738785163615ec3b68dd716161e543cf87a30ea229a43568305145e376c5808a0f036e004457a41d586621c620ddc78516361e343c7879116162b5c53486a1022310b40888b9504da01320dcc5ad07e21a3441541a5818e215a0c3c6a3065e061a053c0a713f228dc18d8a56834716140c9c3391ded01362f1804c83131a8c1978cab11f201240c3cc59188209540ea4183865e3bda005c2ab001505ce0008053123d059e0c3852482b3056402981872139058e19c86c882b301f40ac415b8faa08b4476814b876a00f200dc5e700ba1a540a58619120a0a4c6d082af13260ec400d830082b334ec58b414b9f76220c3828c4e813b0abc1d8905b0fa6131480b87411f4609ec7388367070a02740a1412b80022c4a093c12b1625009e013826d0f020cc40938bcf009504be0008af482571e7c12c86bc824f15fc27884fd06622312089c7f717562bd2062c6af0189009e0898027203504660458af28227009c075c0010fc903461b38fa906bd032e3c0877d184d02c60c485b503ca20f2051c0a313fa22d44fb40a381460c7c18d8a1c814728ec1918a16806f2a344fe8a8b0ada03c2013c26d09f213c407580270002028c23983b110d217d40d387d1098602c4068803720c22d6c579880101960a6c54140d1a13e1532065c80115ce283c54190ff1d022f9c62b40b1970e05d2051c4f101a213e401380010e3e09b4075906116b6028c03480cb01623b440048d250f7e1b640898a6105320462089ccd7102a27c45738a6916021e5414c8f5b1cd902c600090610e3e3db40d386d902322054058880115ce29a458087951eb6044a058ca950c1e02c208ccadf1552298457a8aef0cfa1e54089c60f1cd9032e01380a300d213c4000906107be034427c871f09ba09b4075807d1a4a3b447c681a70db2032c22187b510022b7a051c02700022d6c27880d109f21c7c075839506761e8c3d085390d7a022c01b8af3100229a414c80a2819729e453d8a7d14e616b40b240b1952602c452b402789ba09b427d84f909e203440759013113e11cc768810f0aa214e45e5859d004e1ad406287a119ae0c1407885031ca6032c5878f6d0196284c5368a5115f21e5481b40cb9bfe1fe4744811315bd009e087855106761e8435380cb12463d246ff80271d1234843fc81139d8e2912087c79f1de61e8a075cca701d61f52078ca8d13fa28ec6f38a9081d703ac13687810efa14e42fb803d0fa61e7c3d18d4f043a0cea075c4fd09f61f542fb85f50ea6438a072c7390e7600f2068c0d10bc90376239843516e5034613682df08e6033419d87a30a72038c2f38bf515e60334278833b0f421a547b68ac301a2200401340d982ea2e1c0d340cd84da1a8c79487a681471e545618a2d141a2b94525831f1d0227cc5bd408b80d224bc035c00704b101a665c86af087600e4034861d0116012403e806b0dde1d1c32283fd07a622f2045c4fb002e0054655857b084a0cbc2a3854b02fe339a035c6af0f0e0cd46184069811601ac3578cb90c361d1c1098fdd195601a42d2408b8116028a062c61f2039022e04580011f25028e01c907300d632e4357875116321e8410987590c3e080c8728316811701ac04581eb04da01bc159834515e5022e3578cb900722bc403581d90876019c5308795011600247dd408b94c2291414c80a721562ffc051406b8d5e01ac21d8001065e32ac024822703ae09cc7068b4300dd01ae357806b1972022c2d2807c816327f451d8a91152e3a0427087951ca1029e1008dc51475024e5738a0f00222932045c0391972000401086af087632ac2bd807d0c361bbc3a386450436240c20183d902c5019e357843b0f0e0cd4033406b80d6186c03ec001171501ae65c86af00d201bc0e087510eb100e665c861900d601a401c806f190607b45db403980d6179c02e8cb90d5e002430c843b0002005c27d84331a46178c65d866b03e2) (ReplayFast.packedGroup 6 0xab6273830b05320ab20d2c4e71a7d032619b8585019206920f1c2af1d4a13cc65d8e1903c603ec09f85a7172e00f468e88e685a712f436b41bb8d2a06ea166c6951af50b0e3108ccd0282002c241843308220f8a0c4c03b03110b062bb86950d5a31e20e6c2c1039a251c29082d507fe0502160c2d705820b6a0f9c5d90bba07ca0e7c4050d5a16042368469096a073a160c77f1b76050212cc61f04b10afe3e887d30766105a10ec2bd043a293a15eca3b16b6000452887f914890ae657382091d02293215bc2491df2102c290411f956a047c50942b389ce0ab2158c60f0b21026e3c1898f0b66026c7fc8dea855b1e5c74142a583c2046a0a5c14b0fa90a7e24f881884032f9444f8200852f15dc198832d18f10a4e2c28baa82b7056c25b826885231ca41e5428d96e603d417c86230cdd0a2e139803c85130cbc36442638ace098c33642878866030a0bbcac910fe2b6c109850312cd005600a817700250056876817700290a16198898a83132ccc0c4403b865e00ea141c0e300050a0625e83ba8177188405d426f83464534080426b865a0a9c17d8baf02fa3df20fcc32d054e07e417d8baf02fa0342133cd2f00dd099619180410c3230741df8d91122909862868f33021104862bf812084bb03d465b41cf880a12741488bd50c9a018c0e7425b986244245b582598c3a01ba0ebc1d71fa2308a121ca7114f61fe44008243150d09562c287a4848f091c2ce408d950e02340298ca084a70e1c0e380f6848f014c84e4245853e02bc160424380022a0a11cc0f70f05016e307805a81c31e54070412180e2048204ec053013902c605980b0813f014c04f41238a0a048a007c673001d016e3c9805a845b000447a422781864252111c68d0445085e2828216843f1e4c12e421b9b1242aa0fac1410dbd031600b80c483d71e543ad41b38f2a2dea0d0c7970bbd053e09c9144828709b422d413f855e06ca07cc6a5018503de27a80f881870ac407b406f818601ba09ac13500dd04e609c806e81eb03d403740bd817a01ba07dc13f00dd026604c806e8137026c03740f989ee01ba04bc09700dd03de159806e814302840374015802a050a009c013028503be00980f881a3004c07d4085854e021406885f70bea098c17e8611029e32c2068c2a701a203bc17e80f71e7a1f5a077c3b904c503460688f2f054e021403b807901de10a42cd900f0c2e208c0e581fe81df01e40688f2f054e02140778ea105f2072c6ad81fe81df034403b8f2f054e02142a48937122233142c540d1854e021419580ef1e420ee41db842f1da624dc2fe81ff116e01ba042c77d0f0213c427e826d09f6034417f82fd03ea07ac7ee84731da606842d9821b00960214116421b885215f42a641a184da1e0406882ff03420bf4239821f044e086c55742278de2125a10fc78101a20bf427e82ff04da07d4769847309f63f7411382d3043d08b63ac889f0a25089e3c080d105fe09b40fa8ed305fa11cc27e84fb1fba057416b821f96b204dc10dc399004d034606880ef0ea61f54136821b08e5087651d87ff1489086e5ac828a81a314f413684f101de3cbc10d80f709f613f43c08a11158e293c0688a85043a2a72068c05305ba0ec44d380d0843b0c6c05a805315d20dac14d82bf10ce2fbc7408af6843725fc013421395d62be42ec8ada841f16143de42098052283a103ca9109c22a32101d0bd07be2af2100c4171dfe00b20f8caf9153e062c50941ef9cfa2a7a0d7cd2113fa287418a8a5682e329ec5308a93140e337456741498dde1b9c8094129952e2a3c4fe8a1d14ae377c5454127932e34a4037411f8ac2337205dc5b11c3201ba05cc5b9138502364bd8d2b150d015e15a88848087149c2ec811f20d100a60b88ac500522ac40938af50afe2b5c05d802115ce16b4585841d0aa20f1c4528be111320fb41f383e50bb2259c58088ad10ea22a423a88af18921e4c48684e1020627944d0895515363e4c58f84611aae28bc80981af003e163c0ca8149011a11bc4028043106602e415d8057063204a45348d99013a2a0a0d7c15900560962093d01302e202ec01487211752049a02bca9b145e2c2c0f08b6900ae195a090c0ef0662012c31d8085024105c60b885850f3d05c605d8029020e1af4809892f1625047e0298ae68203031c19b85850096032463a811f02e206bc43f81010baa0ab42038e8f101a0b5a0d7c11f066e161463a817104c21e2c080412b9c6e0fec0d786ce814b0a6430783090cf236c2021c5930b1e05241e68b54805342ec014403f8b060082014c1ef15ae00a443f8a4c80532c740f78ad7014a28bc54d82bb0036161c05d8b0b0206374c3cf8dd514d219c45808db502560a640f081f113ca26841a1802907ca2c740db860f063210fc0f48ac507e6010c0a38dc9016e252c1d58865174a3ef43df8c1d0826126c01f903c808727944aa880f0dca207c5cd804310b907c618c8d9710c23a4a0f7cb1d1536006c2c3843f01762c2c08189e51342255429381f1040229340f78ac520f200845738c3d057a374c7b38a69053207843cf8dd50ce22c046da834315ea00a42d6820883e307c452682018b0e2ea20f8c1ef158a154c57a41ef9aee375415d801b017630f46da8b1303d3075c1c182c711061efa0ebc7c30b96252a05dd01b03ae058c0f786d90176))))) (q (q (q (ReplayFast.packedGroup 6 0x32ac145898087370c1419783c4851700fc4c480b9005e00d4145422b9a6607244ca88d5178a00fc4c480b9005e00d44b8822b0ea20cd44c0828b981a1e8c4c285511b6d08ae05c89711a6607244ca88cf1186235c01f89890c9e25b41158975065a302c1458c0d0af606ac4c28b9d130108ae01f8989017221fc4b4887501ce00cc0178031062a0e6a0e4c8d710ea039c01f89890172193c019802f006207244b88fdf12da08ac10581ab051625d41cdc2e705d20a84121897d19360e8c4d0820113590a2e43f832d181a3c72115c03f131202e443f89691fbe25b418283150f421e8c32189748393235c43a88d5108202e40e48985045625d41e28305061233144b6422b817200fc4c4833f130200bc0188ddb20e625a44b680b50ada338a0e4c0e7017200fc4c48033005e302460686a70d5e0c144d0896d193625f205cc3e3134902162fa845c80cf1abc21d8067066a072c1158085123900fe1e9898d09ce1e4c018803503920f9c29b88a517c226441cd803f132a19cc33b8679134226044b68001009e3f5461e89a912e2261405c8968807f0f4c4c684e70f2600c401a81c907ce14dc4568875108626441cd803f005e1e7c2a8828b12da19fc34289a1130212e44b4833312f90a2e3d0830520e62ff41e28970839326941e4839b0cea2654341896d0d02260433d89a1077626b401f87930a4e00cc01a86f90f7e1aa430681c9130a155c43188a908ea196438987d11b3e1f4c3ae80cf096e0a2a0e4cdfd0392220a1ddc39b133a0f2c4d2867b0d0219d44d08981132a1f6c1dd89a887370f4c4c684e70f2600cc0188035073626a41f38537114a22a44578475176a195432b89950c1a1c4c4ce81490f5a264436785af20290f9e2ec8990873726741f189a507a62634273803f006600c401a839b132a183c6128e8c87c726441efc7ff12f90f4e1e989a500a626b43f3897c87a7014c4d683cb93221fa44d0832180021f7c4d4403f8f2600cc01880350ce20c844d283d3132a2ed446a88ab007e268435989810796263402989ad1322156c2ee853487970c844d2803f13421acc4c08035006619c43c983d3132a2ed446a88ab13c2264201fc991006a00cc338879307a626545da88d511562f141e589710c1e0c844d2864f00620f7c1f18f810a6e157c2ec8969131a0cdc01f43e389ce263402987e913590f4e19089a50ce21e4c01980350d4e1ab44d089811322156c1ef8889174220d432a87751c810f2e19089a50ce21e4c0198035132a2ed446a88d7178a039c1e589a107a61ae44c883df9302156c6b943d3932a19c4019802f078d0f2e4ca8671006600bc35a83c792da40f44be432187a60f2c4b8879916e2263427386710f2600cc0178031006a390474683c71152183c190888d08ea26544b686570d561ac44d089810e9e112a1e5c3cb07a715744c843cb8f322dc44c684e70ce200cc01880351d1a183c4ce8995000e0f264d487f113210f1e3cd8c9d1c810efe34e8c2f04e6305204dc32d0f021df404d8c3512210ef665087b515d50eee30d86a8874f2b9c0008ae8871f19241e8875886f71a8c049c6210e66199c7fa8092808b1f543e890bb076a1cbc11a401d86e60074718804484b30964324437386e627a41c789c086e70dec4f6800106e627921cec585181604021c7c7ff13a90dce4e0880113a90d563f582f684b71c0c010422b8d5e096a0a8c7f3071e08ac3fc8a9521761ebc0a888fd04561fe41ce83730f76259436c82b910f21c8c1d2857701c6302443484f114ae2a5c35a80a5143908ae1ce838f11fa0dcc3d781510f76259436c82b910f22bbc36d8af50e460e942bb80e3181221a42788af10d6a29840528a2682a30d5469c85ab073a0ae41c78879074e42ec7ea8bcb0e4620a43e98395030233a4115815119e617ec25e86d70efa189c31480c10a450e9e2d5839d05720e3c43c83a721750e961d287d0874f3f545e587230fa60e540c08ce904561b4c0e284bd19e608d215cceed05ee0d541c7887911fa2f843d783730f6e0aec28187bb0db225947a482b917961c8c3e98395030233a411586d10da6189c25e802d090a124484d42b992861b6c15c43a58fa60e540c08ce90bf608ac25e86d286ab3bb41aa439d9dda0bda1cccd4715bd0e3e8268c4921721a9c3d08305174e06ac46e8af318922e9c0d588dd17110e363c98a96870f0c64513437b93821fe44ea437780a626321bac3f71dba14821aac05305ed01ce039907b1b7e169a1a6cefd0f7d04ce039816102ba04cc24180908697005c314830085730ae457a404d809a10b45ca826c8693077455e433f8d5a2efa03dc61b0e8e1bbc4818645035a100c1fc807900f60c0219ec0570f05073606381cc85ef03ac17b433383160c8c085432b8aee2f2215bc4f10aee3f5c2a5817f056d0c96075901a863f0294467431d8db21eea18bc0bd0a3d026e19682a703f2026a185c2510da5004e0bc8012824f0aa4093823d07d61852180c6d10daa12fc242413b866a345a08ac6ad080a303c08a857881f304ec19780f918f50bee71390f31149024e3e880930fa50ab65678a6115be29141568a0684ab0cc412a42f5998219a214fc4f10aee339414f852085df2b142d68f0885db230c5f086010c650b7e1048ae715ea0b7c56b42e584122b9c57a8ad7149a0b7e534891918dd) (q (ReplayFast.packedGroup 6 0x42e37d8aee8213298452b88010ff229a40008a6c81cf0c9402987d50fa6105c29c902d0e761e8c80987e3059e22fa046c87f035e13741928053011a140c7299013042e33bc24c864f054216448998f9103c21344066c7f91439023643f81af008e1374327832500a606ac0009061006a0b3c3e187c1117e2e3436c849d188e103c389873b082e00f43ea817d011a301c06682a10b22209c0f088c10c6228a2066ca5f14c6298450c81b914b102362bd8dcf08ca19c4209841b0ca20a844678a63118618c2026c19f0332071c0cd81bf055604dc7cf856b1f92014c7e5804d011a091c0668cd701721e0c08484dd16ae1cbc3988417007a1f546a9839501cd04261558199033e04dc7cf856b019a02e40cd808d038e335c7e480531f96013412381bf0f061f4406787d309ba2d5c2a18395113e3a44073c95101ce2a1454e8a311a4e29aa073ce2501ce0c4c3ff8a611f22046a073ca57143a06d46b640cd982a2fd43948181069e1e0c33785410bf502e65788fff16190236391829c809b0e0473d88be807f430c54240398002220c3e182cf0f421e8c2c086bc806b1e843d1857b0d7900ce36b84bd079d00c61de808c805f264401783df134900be0188035007226240178835132200cc4c284df0aa6039a017c02f12f900ce01f8999009a3b6c4c0402f907601344c08039131200fc4cc8033006203344ba8797132200bc4b4914d12e20a6418382e710e622ac05c85531db6261205cc031006a14d466d85dd017100be017803103160c442af810a819b03344c2883b007e266402689810072262401780311322154c0848971229a25a41998c0312d904260668985107601344c0803f133200c4608828512d1033641d803f133201344c086a10072262401780311fa609544b689691322157c199404d932201344d687e901990136066804d087e00e44c4802f006200d4029898d1322139c1f3855b0a5e22a4456888d108635cc344868f132a25b40e4863f12e225a44be831b1b5d03360268039131200fc4cc802f006200d44d089910ab603344d6805318e22634149830509ce0f9c4b4852f115a210c10c40cd93420c844c8404d93222614026899507e200e44c4855509be00c401a80cd134200044d48f31112e20d4073c52f0c120f9c05c40cd87e2155426f8031006a328c445888917c220d428486030a5d01360268969007200fc0ed899881730ddc4d6404d807e266402683051d5201344ca80b912e20c6c4be40b9930a0fc40268305007226242aa84df007e2664017803501710136026897c817331c44d086890892222c44488351c822ddc3b482ed12e9013621f8103009200e44c489850aaa00fc4cc802f006201344ca8695017225c40798083134225b4132883f032502e626f803f133200bc01880b50212098441e883b07ca312441a8c211c8206ac3b68928809b040c01c8989130a155426f843f007e2664017803107e2098405a8971009a25b4351858917bd01364c283f1007226242aa843f007e2664019802f006a1a34224888b11222f840739139193622544d04039807e26640178031006a00e44ca8dd7130201344b4897d017225b434680cd130a15b41f884491122210c0c9c333132103364be803f133215dc5d589a11002264205cc04d12d200fc4cc8dd7130200e44ca8033005e00c460186a3019a06244b88c0912ea029c4c282990ada0fc405a8eeb0ed60982026c03f133215fc0c9897d10fe25c401f899900e225d41838dd7130200e44ca896d0d1a391c42a8c49130e0c942f38242807302e401c897d065a25c401f899900e225a401d896d0d2a1864026898100622f246048551130a2644608883f04ca1fe44d08001135100e605c8305007e266434a8619006600bc11589a9000200e44d0896d037626446eb8bc9181226042a887590d1e06ac6b98859041508ae4ba80b9060a00fc4cc8695051625c416089ad0f220f14439884104561e7a160c28b017200fc4cc86950c320b043948c0905e90b064c887f513410a2e01f899901e642ea115c0b9060a00bc01885510afe26444b482198216062c4be41c9807e2664017803501e6268434784cf12da325c22340b9807e3aa44cc403f8172264410c803f0f421a9c4d0880112f900fe05c803f1312086419f898103921e544ba907312da1a143c689ad1322376c4b4857100a626340178031006a0cb44b8897d066620f441f8be1111a3a04224898507ca0b046044219817200fc4c481c90f1a26b43ca89751bb625a44c88053131a1db43b48995043225b433c822b060a0cb44b881b71c8e004442a8ed7130908ae10c896d0cf202e40e4878d135a2644029898d007e262460687a3130a15ec2d68981191e2f8c1454219817207243c689ad1322014c4c6803f13121e544ba8ddb0ed600d471c832f1e8a268460682031302133c4c285ad1985072605c803f1312072410c89950cee19e44c0875112d9086601f8989017207243388c09130a00cc0178031067e1e843cf8981060a15442bf868512d225b48398fdf12ea25c414c9066839300fc4c480b9006600d4115860d0c1e26744ca81490392195c389839b135a1c544d086a711ba1d743d0879f043209d21cdc7d30fa2423c20b422b806600bc69988d701ce07244ca822b078e08ac69981c9132a235c43a88d5178a02e401f89890736) (ReplayFast.packedGroup 6 0x31cc0ca8d970c0e021c24680ae80f31ca45fa8079053900c657c8ab501122b6c2ad8053022e139c109903f0ce21ad4353869b14662c145878fed0c1e32443c9805b115a32bc0ec81e110861c4c53687d105ea2a7c1218031024a29441968baf01aa035c5098c6b02ed035e0208332811340fc7a8903f018a2c3c54f8ab515f2014c3e8889f0fa60afc2fb841702660e54121803104e629b404487950d6a1a9c5198231160a0c3c43982230c1e2104528847910fe104c50981f101de15c4020810d054a2b24283820c818b1a6c3948bab182a1f4444f85f70a7e098a041c79501ad019e39f8c09082e19747eb403b80760a7c3138629017900ee01d812b0492039201dc053018a33cc0318495218e1b3c8518739082e00f40768b988023047c033801114a203cc04140118d5e054c21d8a13153e019c01d8a6d062218640298117023e2b242708ab515f2159428180b50532004473081ab06d640fc1c78a8705220412033c6af02a610ec509811f1592014c54f8af9022e019c5288e8111422fdc81f8e39040229b4121836b1e31054e0298117023e2b242708ab515f215942818a9f042604f47f688a517c2200458e804f08c2436a08fc053022e0c4c56d84e704261abc1078a9f20e629b408f8153150d0c4e3578c0882a7061458b40e780ea0ed47db404380862bd205bc153002902be05780b701cd0c2e5798ad505b717742ec82f700a6045a160c7b70bae032485d87e50ff22f2c579429589760ce46aa427195520a54578425f87b210e426186ce8467172c30241458b92220c2e08fbd028a08ca114c81d1f3d089634e8729077e402a08bc1171f1e2b9a0e5cdd30d7a359a0e0c3950515061e3e08c47117d045e0008116828333cc1608ce48277032c47c8186822f0e6457540c589e215dc6798cdf0ba5020e35780c5066a072c09d80830092045c78b901f05b60504590864904be0ff40a4870c830b186c35781490c8e19140e083ff00ae08e2041c1cb0d5e0cd4112822904e2020c0c28c770e690bd61d887d3098a37b44ee817f02f63bc2130cbcb04c10a063e982810d9d09867a687d104c21f520e1c92f038501e603c80750bf50bb65ab8d2e85d3308c2b581370e461ba43e0880912c60e0416ac4951f2a1f4a05cc0b920a6000458542cf82be0e2416a42c199e232da130c2610e7204ca037c06f0ca63df2155c40508d211b425a83dd16ca37e2124c563196d03be2788577056e08042a580631dd203bc12484db00b10a763e884d9096e402a149c2a91722364c02c428f83c206cc74c839511d60bda063c585066e031a145c7130e2a1f4c17b426586163e52130d02f0781073e07480011fb5045665c8001039e0454023425d84ba0ffc14b422d845a00040fc8f4b019d097627882970f9e09720e6c0631ad5031e06381cd0f5203da12aca0713fa200410442478abe2832115c0010455010e0218ad6830f061c7e98048845720040cd83a684331864643913d11dd085e5038acf14c2037c66a41f98bf600f433087d48103020451b41f3949a431416f4115822a073a0a7c14f0d16267a0a7ca2f0cf22c2a09ec37b162d04ce1db828e80e7014c03a813d0266005c0fc807305523edc0c0814e80e707e40998017027a13cc10585c102e63844626807308ee11f40f98fbd0e021f12105c0530fc907e609984f316be120c3138e111f5e08dc83b825f1a3504ce09e80530266053e4838c4c8267053c02b84f3030205fc2cc81331c21053e02b813d00ee13cc4b9818106ce0ea40a74133827a0d8473b847b05c204cc03241f3802e01d42798faf048238442918d1b08ee3ef47a941c995ee2b6482b85d900a62ba2052c0a510d9064e3ef82f68237064c08d4005800a21220e3c0010f6e2c2c30781be83872e14357806a82b31f8417b40e782b2039a0ddc685037506fe5808001160906ee20e81e101be158418a8b771d1a22b43bb8ede8373037c18a82e8836b399417b402f805e0dcc27240e186e603820cfc373005e23ca0ccc373005e228a012c373005e0092002c02f0009064e017880a82b300bc402411b805e0dcc416405186e60142073c3731041032654981f3151d021e20e8555121901366ec84950695012e3b0909b010d00e60cf8199009a0c9401c804b2026046c0738f54809700e402680010e3e0aac0268325033e1e0c000805300962d5c0718b8a8097013400083250556067c3c181590d42062c0df804b09ba01740e181ab1e56032444181d703f21f0c16787a30aa22a640848243064a014c0c9819b15cd064e4008a27159e064c6218d548337082456b88db15e9064e4008915140d062e40a8aa882b3014c0cf8199002e19ac3cf91110a7610dc76d8b5682370c948098b0f01cf1a6c4b04039809a0c940cc803901ce0cb479140e7809a00e402e901305560c940cf878309ba193c029819b037e005c1008b571faa04040f78045011a37bc0198964811b1f4c1b3817b11e100e6155804d064a067c3c184dd0c9e070c0cc81c7037e0234795803920263f5402580c901a206440f7823501ce1f4c391896481cf0c940c08bcb12c903465d78e6707720342046c2ab009a0c940cf878300a606640e3819b037e005c5ab808d175e14f4605408d864a014c01582430322039c084811b072a1e54046402b82b200ac018411b8c9e335c307840f0e46))) (q (ReplayFast.packedGroup 6 0x295c4988309004903c65248a470972259c51e40ab800a347c055801f1ea902ae002855300f202c400f9047058216e4055841d05f61fe41f287f500521c2c54c40ab800a048c01484b91e8501e605882c1000a16e405540258532087c3078b6f036e1a1c412877b104e44cc2108855114a233c5be8bf7112e0fcc0d082450b76009200fc0f100f2141407c80b1004600143cf85890ff2007c54c40ab8ff202aa07cc023018a42ea03cc1631ba2008c07c869b0f3e15fc03c40f982b20012078c69b217502c605880f106620014638815881e302c401180f101bb047407c80dd0fad04760fd841681f31cf439f8fef026600f461b900904da354c143854e81bb04cc06e843504da0a342a740f18162008c00285052096014c3db87f920261ca434d8d430f3e31c42c4806d060a08940ad80f0816302c419680f9060a008c08e85050aa2014c00287b7217601c43fc80f0816302c408e850501f216243d086b32175048e3fa8004823b03e42c3811d1e86001208ec0f90b0e154405882c1004600142dc85050246054c3fa8029023a167c45288fd10f204b20a9c123004600140a981598fea00a20a9c74900e2090c1b6811d1529048e09180f90aa202c4160802300a6045c3d684e1000a16e43168c8f112e226c5e888871202164c3fa802900e2090c096836d068e12c454b412d80e2090c02981170f5a1eec36c89650ff22f2c3918281074a1df451d8e391f9d048e05880050ff2047e1c68a8e823b0cc46e6802881f342ec01180710046302c02980050a0a1edc71c879f1aea028c3598036819700e461a40b3913e1bd2058c02310d22a64056c7f9000900de3fc803680e30bd482d4051819601c40c440238326001600280b0803f0dec00f4005804633bc7768afb0a0a014401084ad022e0b0456780230d6639ac3cf84b90f421544503830515260014196808f148a36242f94005940e2b3c57887930a0a008408b8b93128a29840ee80df1802337402788a5115a289c7c88be1115e21d40dc850f1916163c2c982e7074202b405983cd0546001409640518a0a01442568b930582008c3598e6b1dda2bec5d58dd1023e114c11280f9009e047208fc7291ba231c420f8d450fa61834312839505e209f41568e5903f901463db820a804714143db8a93004629140918af500a2281c10186c7023e1f9209ec7d90a19047e18d83790a0a014c08b84ad09c23b1c730824305320424079d05b0762305417a40518046048c57a8a45152614147c580f3027a1a9c0288461070e359c578811f144e2984456829910ea0a3c579413d8a0a008c522812315ea3e2c0798053095a2a4c1bc8aa915de04f4578869b1ace058c5778a451526289c18c8aa914c20a646f88af102571a6c03c40f3818a15fc65f81210402090c25d82b910d901460918af50f6e01443f280c503b501460918af50a0a3e2c062858902d9008e028802301e602c68268af4804701445498e6b0a0a00845788117095a13848268af50d4e3e2c472804f02da29840118a27035e16243ca8201048612ec152836d10da183447e831d04e901465498505025600845788117095a41345548aef027a2bd427086770a0a1f644a2804f144e21fc503820317a601041918165113a02c437086e3111a0144247413d959e0b044b3412b8a0a04ac8268af518e203145d583370b1104ae0ac8a9282471fdc549411f8582145208ec34914c10436282820310020c443fc801100020a843da85ad09c22ac40cd8069160203bc5858c03149a43fc05a8e6081df1e54258407f8f6a080c1a18f6d01de291451e8a3f00fe043452340ef8f6a0d0c7b680ef0237080c4ff8a0114120474503810d8b5a12c2077c36b014e03ba082c801158903be3da83431eda080c83084e1016a315c730885f21d61632076c60f10dd035e343800e815f20a411b80fb0da604fc240803c814b09ac0fa40898c1e0c7c4684087853202940d9401180221f9200fc0530c421ccc33486670856109c1e7827711a50046043801f14662ff4528801117f22b2457c80530a06045c2998c3d1426270c45088430ad202d43d0875100da0c147f4401f810e00440298205003e29b47778a5101121e7c3d08d670af616041828a13153e404c28190df11422fdc0478243162e0a6c0fb86e70e49023e17a80da8113021c00f8a6d1dde081400880531db6375c281828521b62f8445c80530022375c1098edb225e140c0448af8803f0814008801f161e37440088dd715b6014c1098edb225e140c57c8117142631bc45388bb0113404c0f884c90449007e0298117010e14cc0088af912ba1e540f0879f0f4215442bd85810b0e0c141098adb0a062b245098c6f01be229445688a70ee22f84457887511762a7c0f881230a12007c2c781b905ce182c0478169079a0e7c15184a90235021e84c801080631df4153805318ee0b5c0ae8ee921c20e446a5873904a23c9436a401195f22ad40448adb0ab6014c08b84e7042640fc01880870022013c58280af161e3fb464886770c1e1e8471c88ad195e0ce443a8713119a3ac2057c13d010f00c457c8ab501122b6c2ad8053022e139c109903f153e01e45878fed114a22a44468475010e07bc6f68f510539021e6248be101122b6c3c9879f156a28cc3428c9100a6045c273821312ba008c5288d670b0a29b42818ac90f72) (q (ReplayFast.packedGroup 6 0x3e94198823e8143055c05080b1875a02c2050c145004e055c059807703fe022c15780a1060502ce5ab8e188143055c058814500a207540238077004e00041578bed01660b841b086cb1f7a1e0c050875307ea416c817407780a2024c192405180a2022c593832480eb340445f405181160d340ab814500ea1df4314862700ba014400081cb20fa01dc15780b30d9602fe3e9832480ef0d34157809102aa0eac4a585cf06a60d5c5bf83030da602c40ff4075828a055c01382af0f062d5c03a834d00ee022e1d8832480ef0abc1818c5b03fe0eac11d824a80eb055c0138b57000201440a286bd01420f6c1ea808b00ea0cc43ce8fd91efa11941a680772291022e0ab802716ae02840288001028a0ebc0e58f7c80eb05140ab82af01663e9411d81fe80a3055c0e14027804e022c0904027804e014406980270af6014402e8001028a055c05f80db1976385c313814301ea089c214814b00ea0ebc09c8ef0829700b47a685fe81b7000406d826d047a03c4636804d016204cc3a240bf8dee0b1c0c6814b0efa09b427d823d015e21dc6368e7105f210a42a680bf0065052e16383ab055e32ec70b813f8c4e1b1409a8364804f048409f80268243052c069c09d0649009e02e8027197605140908157055e200c70b862701ea1f042f8838516fe034c048835306ae0c0c28886d2827f01740138cbb0002055c157813f00aa061c45f86c51cf504fe09f814b8bce0c920a2c12d00120a2409fc32502670d3404e412d802204460028f4880a31a840288110813b000404e41299e3e3b74315823882470bdc591411d854e0bfc77a8910822f1b9c30d86d120761b3c7ba903481e318a4783403f8e4600fc3e940e785520d1206dc26d047a125a06ac5cb0289033656f811715d21ffc54840bf898a40bc2ff40b782f6039a059c35f06ce0e1400a40b1855e09ec13f813f06be02dc18140af856a38ea054c1910459027e60784f10aee31e429082d104b1023e0028a6d0002421453440039f3e04dc2b580030452023c7608b14811f027c441825104ae08cc2e5819700a6023c1a08b150e46099470083e11871023e099808d881a2d62001c56b026e3e7c00180a9162a00fe1da83b3007a1cbc3748b59097a1b4c1a887c0800715ac09b8f9f011e02a41a0803f00062c5402986e90e46033c1cd803d0c4e30e435d4003815e000a01fc08d1f3d000e0298ae9150a1ed4563803f03922b6454e8a6b072e2bdc4ac83d703322c340018b14815f183458a86e90e460a043e840a98ad604dc04fd0750fa5023e2b581371bda02cc2b581371bda014c7cf808f16061be431e87c102c2173c03188c709360a9c2e2809f01521cbc099803d0faa05fc17e8303065207fa054c6f90fa6367c355804a813f1ca43498d9e811f15ac04782831629023e542856b00a62ba43da8ac709c23e7c54e8b0d209e023c5188125011a293a047ca850ad6014c57487b5165213bc5638ad909ce072409b8ded1f3e2c3482789670c1e2acc35b808f1166163c2378b150dd21c8c3698e45049a1d72047c56b00a62ba43da84ef158e139c09b8f9f15ee226c45388310a16336c14d80a901aa293c5f88fcb011e42cc4b182110619023e1538fcb10121f0445f86f9059e117c194803903a102361748b1480f3000449c40738e76105a038c005151a42ec7ea80378f6e1f940028a8d00e215dc54782c10b0a2a2c85d8a9715260aec02981170f5a278401b88a5152a054435382430f42023c19d8185153101c654590bb000a2a345498023143a3e2c02981170f5a2a643d1830502da2a5454b8bcb0e46175c3e98395006e13c4434808714ad00de54b860f00a6045c547811f09ce10742ad8b6f0d22295c14d807104850096157807309e6385c16281e31a52170c0578fae804743d485d401f880e0ffc20284f100a6052430d878304be027a002d0bb004a007c011804f006e12e43598cef008e001415480db17ca01e40b581811b260df43e9808d09ae436439182410942005c69e8466800b008c01b8cef016200145c48bcb0e4602ae0c881a9046901e65f280db0d6608d447884d5201500de0128505006e01e40b686a71e4d01e64b2803700460094027801f0162014c08b84e1000a14145e587230fa60e540c08235097a01e437688290dd602ac36b824f05da35246e383370ff204a2055c6290c4e02fc149834080f32f2c25b84bd0e461f4c02786d3081a0934025403780460094027801f0162014c08b800501f221fc121896517961c8c0d784170fa60e547c180ab019a398c3d684e10f2a07845ae8590804b01e401280b10046014c00285050f6e42ec0b680f919de15fc0538036815b0c2450e40ab8162042203cd0bb0046009400f8079000a16e4029811709c202b405880f101561fe47648795152d03e65f2889f082e052a078c20119d502b602981170f5a183466b8bcb0e46175c20b82bf07361f4c13c90dd0db21b5c3dd846f11f502ae0118053022e1eb427080050b7240dc41388970ff202ac6478a94815727f425c8a8a80f3009400f80b10046014c08b87ad09c200142dc8a371492291c3ca87f5149a08046778f6d147a15942584025800a1fd40568a8f015a01e401480ab0162007c160802300a6045c3d680050b7203c40128a9712ce2a52012d047152e154c029811709c22a2c61e8a1d152a) (ReplayFast.packedGroup 6 0x14b44528af302a2070c008405980a6033427380090486000400882c102a24502020c041100201e45854041808201640a640419002017402080590411010602980cd13c222a4446841d0ab61e4c273800904861ed43fc80110002421c5178a4d024a01040df844b0386365202ecab100b300043fc8010806f014c0668a93143a2a5c5458a3b151e00dc4f08011115200044468a9b1aee34d44fe404d8a4e00ec084802d0099015e00481a680ab014c066802d0012090c0c58b5b0536376c43480a304aa15c4026906109c202d42d68e61165a43fa026cc0d1812097435e4045865a30343d18eef006a047429e8638807b1c7c016c001002200147a480010022149c1928c0d0076042414b8cb704920bcc042802d1e9a259201dc2dd008a009416e8045037a007e029800909e215dc012803d197200ec0a081cd003e0054863815f0a36174c63c84951a5e099c3138f9c803f15dc357801f013d00ee65c863f007501160228ad5009a32e4516404da02615dc3cf86b51459012e00480a8808b081416e8019004a06f401ec00909e215dc01e861b0292007c7958cdf0a42192c0ce86dd05d6026201ec577208600960048bcb0e4602ac69281170fa613c42bb841704f209cc0e28cfb19be20a200cc96500fa0042009c4bb001b29140a8886c80130064004800d202601745ad400d80120c9402980cd0026003401290470212000400880050ff23d247aa8acf148a3f54273804f02022aa451381bb140d0026004803d000224ac008403d864a014c012800d0026002447a8395165a0b7a019c5810d5a0aaa012c0250002004407c82f70fc20062017ccb92025009e40080288027002401280010022004c0da402580122e2a00cc0091531005e16081a5159d00562bb84f100b2148420583d1056d004e34d872917ea2f94134815b201631c43b184c1042a19b2004c009002200140098f488013002419282bf004a01cc3ea4009801216ac1a6400f951a16b454940098026055c098801500ba0004006810920c2406c5ad81c3069a1f04004836903ca411c05c800f0086005a007c00f1369005e0148912801f183c14c8017151e2a4c50e855303c20c240db8e61033e003a00bc801031e04bc5134015802a017400087b70026055c00681090db20b1c1d586ef028e005c1a685ab0012055400c878300ea0d9426e826d072a1b0c17283250fa200f40f285d7094e01445a99053136a07ac490829903d6289c0f58a21144628742a98307005e038200cc01907560d340aa82c70d860d8c19280258e7200f200cc3ab002a0b1c00b83250fa61f441ac82d30079005e3bf813e802b005416383ab0c2a05541a640158026055c11e804d0f7d004e00981e90fca1c8c8094013817e07a4006801506ba0d6c694801301ee03ec04b813502f2009c80988290da6005c24281ad092a148a00bc16f097a1f42009c01506ba385c279835b1a5218a40098061060205e40068027079e00cc0b78bcb03d2012a00ac395001a042400a80cd004a006470b8629047a1854278804500aa0d2c6ec80f1211e125c031849309221c4c7688d1305ee315400087b11abe0b942b987450f9a0b34485832700ae005c02f81d900ca0a6478a80ad05c501964008a3a802f385c27880170f4e07b4351843708ae01dc2c088e280af385c278800d042e435c0d181d900bd015600c8615058e08f43148017004a00547bb87e51da21ce40198bcb009705243884045847a0154026401983d2006469483590c4e011436b86d50b8e404a022c01908fe1f9401ec3b5076600b200cc0f7004a005402b833d00321b341b2803d03d200443f28d13090a12f4022403d83d215dc02b80f7067a00643668365004a00543f28d130766105c1ec8546803300640f483b5076600f403380f7067a015c012800d057e1f4425b809d06ca08dc36280650142024407f85850e42012c80940a1817a145c057406581ee028407f8091018201942528519015f043c809409d803207a41da806700ae03dc012800d06a21b4c7bb80550182028407f80908033019c07b833d00ae00340b787e51bf6220c04e803d02fa33e406083ab00320d44369409d84f23a9c16386d280cf03dc19e8621001a009c1da80eb205d01662bb8c5c804b017400680250efa03dc30a837f024e009c1da87e4804b0aa4694800d1c2e1a5c0738267012205f4012802700ce08dc1a8805880cf17343698fa11b25009e0728f04804b1b342e68d93092a124c291401580a607a43f2400d855e009c006805309e6005469481e3017617040128e750021005600681730415003605783250762003468a802703d20272006c3250762009c1578067016600543e9905b110607a426280b7070608bc006809c802b009c05980f700ce0c941d882af039a034c0b080b11cce307c00a836704ee07fc4018fb681a70ec41578e7110fa055400a830304ee07fc40182408167019c01382af01aa02ba058c1610725019e1928067015f0c94079901280cf0ec401387d320b604cc0f480670e7a23c42698c370e11028607b8585062d022e0d1813a80bf01dc82f818d00be006203bc629015d01460088001029e06fc57e867f1451009e096805101a6014401382af00ee0c941d887d320b602dc478407782ae108a028c051011602fa028c157004e02cc03b8051028a02c40ff80a10116)))) (q (q (ReplayFast.packedGroup 6 0x2e0038017025a000400581051519002e0058017004203342708015007a007c096802300021edc004824302120a843da80071cb2014405c8795009e2a6c54a8a1d008a183c0f0828b072a1642027c795000200240278242808b1e5454a80ed1439005601e8015003e39640d7403d8012090c00f81090542002c00b8021019a1ed400a8007217a01142d684e100c6017c03083110079018e00a8049002e002c00f812d0f0e01aa01ec00b002e0084066804509c2001c2d68015217a007c09680090486042415087b50f32017c030803d0455018654b8a8b01de2a5202fc0cd14161e5408d403d8212002412184e1000e00043da810d007a1e54027c801038e0a945174045802e00e6096800120c1007e00f832d002e005419280318f4621a42c4401f8016005c0108015025a007c011806d00420bb404d8fce80470024356807a803f005400b800b065a04b40008cab0089005e00b81d71faa404a00bc1d7002a002c0048017064a404c0278025065a23947e78023007200c200bc00b0aee302c00f8324802b0cdc6358337001600543208e2f187a3f6a00ac32500a6002c003812d000200a443f81c318460b642d590510027200411090528017004c02f801500d21a5430c800b1bae0cac47f881a802b005402f8001002602541924015800e27c4601801500260b0c066800701c6077c4a940158026005c6eb84f10aee30346058015137e0b2c3c1401380262a3c003805f0002053202fc013000e004468f9013018a0c92009c013025a149c009802b0262033400380090486000402f904b064a0a0c030858918162a640848801033501861928009050600ac0098527000e017c825824302621e643508eef021208ac54c405f8002016e014800700120c9440082831531004e009802b80a60c92009c01300120a0c19240138026005e6bb826e8027001c12380131a862e2a009c009000e0b6c08480cd04862834006c4e719ba2a62003c0091526005c02d8af5000e003419687f700220c940398060801b0c94549800d144e016c004824300a603343da8007159e139c522901315e60a0c0e18af115de1e4c092400780b62bd400b8013152600340818799000e0cec3f5812310d22bca003c05b00120c948098053019a00ac03980090486005c19681090e9a004c549800d144e0c8c5788f910f2a2bcc0eb8007157a2bbc27082b080b700040088005157a016c1928fd5018a00b202dc0010022001455e80170026040c0048acf05821f9402980cd1faa016c2738aa9065a15840b8405b800200440028abd0fca3f5400b800d0026040c549833b0256017200bc0170649008e153898f00de244200bc0230f421e8c00b857b1afa2af400280110002003408c86bc802f008c55e800500221e8c3d080090486014c06687b5002e0034513801302062a4c56785890d5a1a845778af100c21e4c0928a451e3a0a9c065811c8047005c006801302062a4c0048c0d0f421e8c56786710aa21604554802300021a6c353801115e22bbc160817100b601740ec8baf01a20292011c7a30b0230343d08009202601cc006801302062a4c35e806100ba094c31c4017864a014c06684e709c2018c567400d864a014c0668023002e00340098a9300ca32e402f84e115790196011800d00220014031cc0d1579017e577810319721d4455e86c90f422aa41018af10ce2183c02f8b3b02ca03f4363405f8ea22aa465c8abd0012090c02980cd0f6a1b643df8af30b5621a4041808e8047005c00680130206002419a8023002232e455e821b0d8e219c5f7832500a603343a884e1040604f2011c00d000a2af42bb8022802f003403486af002200146048abc801b005c35a87a1002e0004008805f159e0024121832f066a003414a4017959e017c57887930026040c549800904862bd400b832f064a014c06687b509ce1fdc008907300da1e843d18aef1552162433885510c1e10740328d890786018c348406583ae2bca00bc3250026040c0048acf1aaa21cc455886d0212017c02980cd002e018400840178012090c0028151002e2af452280e915510186004824300a603343da8a930026042418882a10e9a2bc4567804b03862bbc30782b280bf0c941bd8af28027281c030816300ca004c578805f064901960308917140d01860098a930012090c513806500ce3624522836b06320c9402980570db201845788af312de070c5774067864a019c004807385062bca033c013140e2bc4192887f00bd01960098a0700ca0e74063914d039d01965038585144e004c0008209152600243cc8a450632018457887eb0246017c6bb852709e204243a680870076440c5774061802600041048a9300121e643f58af30506048a009ca0715260044030801315e2001455e8585022501865038011000a041c55e4013940e00443278005157a161400482431aee2ea4009405f940e193c00480010412018443688a5119e019402f84ba80cb041c2308c3d0a2a09c4031c5d71901018656788c317c23124030810708c230f416c8abd0fb22bbc7ab889319150186000864f1526014c0048243144e017c02581c31fb62bbc4c38a4480bf00043278d77039601ac579405d8012090c02980cd0f6a01045678af1144e2aa45228a0709ce1e4c0928aef00ba175c130830a80bb158420e879300a6033427380090486) (q (ReplayFast.packedGroup 5 0x222002c7510012090c1928053019a1ed42bd80130212002c00b8a3b151a081c50e800500221e7c6eb833f00ae19c454b8a950db21e5430781e6802f1d442bd80130002002c00387a3002b009c19d4013802a001c2828019004203342d684e1000a0044009800100160c9405c8ddb04aa015c2b486d9002e062c02a816500d2042a00bc0150002002c5ad85050032008406680070026376c12a8e8111422fdc19288690012090c14d857b1d7a0cfc05181f715310056009832501ba005c00a9052802f00540008019161500560098001002a005c0178ac4802f005400b802d1519005e00980071972007a00ac325002a10fc3278013001601540034015800200e4809864f002600040058cb9002a04540268a8b06aa2ac200ac013197215dc3278001064a1e7c35e80130c9e13c42bb82dd0002002c0048d7710d21e8c0ba85cb06ea030c094852107ca002c00482430592292c54c8bcd15fd004e00080170052005400d8021019a001c8099061100216b45478dd30aa6004c0e18b2c802f002412180150036008406687b50262005c14d8001000e404c8308255017216b401190370f26053408f40238036000480980b9064a00543078023065e41cc036803115fd008e00090130172183c010800b00ae0334003800905de2cb40a489b48037006c000805a8037006c00a80010016001c004858903060c945e4828313e244ea00dc01b0056033200dc285002a002435080010016001c03682ef064a20040498a98802b005400bc00b05790056011801700363f4c00080070012090c14d90130316041c0b39073019a00543da8037100226d4547811f0192183c20e8032806f002412187b500022b5c0219065038e1e4c019c4e70d21008e00b801b00021c7a00dcfd303460124197800100161a8c10c808a802f35dc00c800b0012090c02380a30046005c2218a971476287408f829b00e200441928053019a00dc2738033152a183c0db877b11b22fdc64640178002002c5ad800700020c9400b80230016011c00c80010012090c02980cd00ba1ed42738033005a2c2c580801b024900b64008006804700040d8800680330c9400482830031005601180151405008e2ad8022804b404c000c0010022009434d832501262592012c325007a0004008800b000e00241218053019a3f5401285510aee16140168e390212411c72f8e630076139c20e8059010100b60058007008201c410e40258002004401e8fd50f3e1ad40168045004a2592022c00b000e010401b403d800204b200fc7f5002100562b88aa48017002c003801f0029008e2af89fe803f002c03e4017900228ba00acb890021) (ReplayFast.packedGroup 4 0x15c54b8a8d001e2a5436c8f6e802f001c000800b000a002412180130f32005c0918053100207ca00bc0011f26001a00ac325002a0014009801703ca2a6200bc0010016001400482430026014c01681f2802b0054000800b000a0024121801300a6414c0f94015802604243ca864f0012090c02980cd0f6a0004005800503e63db4003901316b620040088a8f143a2a5427381e10612183c0db80d68023014c00280130386012a002c005002a005c32780210002044400881c31715001600b864f000a004c000800b003200d435e8ecf0675006648b80090486005400b864f004203343da80050016004c7b68109000e42f400c8a8d040e003c0304019801600240098243002a005c3278021019a04240028795000201fa00bc0010e3e005c2bf80150002002c00483252026038c5e4805301b1005e00b8015000a002c00480131eda0004003833b064a41840718ea913e2100200bc32500020dec8098053002a0004005800900d2036200ac325002a005c54b80e31531005e002852700260424327803b064900560038015100200040178a2e802b004c000800b040a00b4014833b1819001600580130002001c3a880051db6005c00a8c0c802f004c0848751143a002c51d830900022a6c00284f10af62a5c85d867f0022045454a80870382))) (q (ReplayFast.packedGroup 3 0x20243e08c2305aa258a002cf9f0003002412180070016004c0848005002a081400b8a3b151e032400780a713fa0004545800d17f22a32006c0df0f2e321475680b50b6e0dbc1b8801d0ab1000600b800f13fa004c005800501922a3c51d80150212001c21f8001151a162475685ad04b60332000c005002e2a3c003800f13fa157c009810901be1e5c064800100120c948098167019a139c66d8191115207e423a80cf0e26003454b80110b2a074a006c0170026003c0848005151e27f4003855f01920054004824306f60032007c325002a005c0078c3d1515003e02980cd000a005c5478015001600940b1810708c2) (q (ReplayFast.packedGroup 1 0x2cbc00080028013000409b4007800215aa002c0050dd21f0476080070dd200fc391805302c20e2c12b8251011a38043138c391f61001e374803f0e46) (ReplayFast.packedGroup 0 0x2001c00280088003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2027776 : (runProg 6 (evenMask 217) (s2027776,get4 s2027776 0) p2027776).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  intro h53 h58 h64 h96 h112 h122 h123 h125
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2027776 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3284 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z949,Z4021,Z949,Z949⟩,Z1730,(R Z2433 u112 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3613,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1156 71),(R Z4085 u53 53),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1892,Z2655⟩,⟨⟨Z526,Z3876,Z526,Z526⟩,⟨(R Z1373 u123 123),Z4149,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u121 Z2109 121),Z2794⟩,⟨⟨(R u71 Z732 71),Z3955,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1514,Z2263,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3372,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z998,Z4037,Z998,Z998⟩,Z1763,(R u121 Z2525 121)⟩,⟨⟨(R u65 Z409 65),Z3715,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u57 Z1229 57),(R Z4101 u96 96),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1950 70),Z2681⟩,⟨⟨Z578,Z3905,Z578,Z578⟩,⟨Z1390,Z4165,Z1390,Z1390⟩,(R Z2167 u122 122),Z2833⟩,⟨⟨(R u65 Z830 65),Z3971,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1540,(R Z2323 u125 125),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨Z161,Z3437,Z161,Z161⟩,⟨(R Z1053 u69 69),Z4053,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1803,Z2579⟩,⟨⟨Z454,Z3775,Z454,Z454⟩,⟨(R Z1293 u58 58),Z4117,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z2002 71),Z2729⟩,⟨⟨(R Z627 u69 69),Z3921,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1427 u96 96),Z2207,Z2855⟩,⟨⟨Z875,(R Z3989 u96 96),Z875,Z875⟩,(R Z1584 u96 96),Z2361,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3564,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1105,(R Z4069 u112 112),Z1105,Z1105⟩,Z1843,Z2630⟩,⟨⟨Z490,Z3833,Z490,Z490⟩,⟨Z1339,Z4133,Z1339,Z1339⟩,(R u57 Z2070 57),Z2770⟩,⟨⟨(R u70 Z679 70),Z3937,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1477 u125 125),Z2232,(R Z2909 u128 128)⟩,⟨⟨Z907,(R Z4005 u53 53),Z907,Z907⟩,(R u65 Z1685 65),Z2394,(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z973,Z4025,Z973,Z973⟩,Z1741,Z2450⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3652,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1181,Z4089,Z1181,Z1181⟩,(R Z1902 u69 69),Z2659⟩,⟨⟨Z551,Z3882,Z551,Z551⟩,⟨Z1377,(R Z4153 u53 53),Z1377,Z1377⟩,(R Z2138 u58 58),Z2801⟩,⟨⟨Z751,Z3959,Z751,Z751⟩,Z1526,(R Z2271 u112 112),(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3382,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1003,Z4041,Z1003,Z1003⟩,Z1777,(R u121 Z2532 121)⟩,⟨⟨Z421,Z3721,Z421,Z421⟩,⟨(R u121 Z1249 121),(R Z4105 u112 112),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1962 7),Z2685⟩,⟨⟨Z596,Z3909,Z596,Z596⟩,Z1403,Z2181,Z2837⟩,⟨⟨Z840,Z3975,Z840,Z840⟩,Z1553,(R Z2328 u125 125),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨⟨Z189,Z3446,Z189,Z189⟩,⟨(R u6 Z1071 6),Z4057,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1823,(R Z2591 u122 122)⟩,⟨⟨Z466,Z3782,Z466,Z466⟩,⟨Z1297,Z4121,Z1297,Z1297⟩,Z2011,Z2738⟩,⟨⟨(R u6 Z638 6),Z3925,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1444,(R Z2219 u123 123),Z2859⟩,⟨⟨Z884,Z3993,Z884,Z884⟩,Z1608,Z2372,Z3211⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3570,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1127 7),Z4073,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1849,(R Z2642 u123 123)⟩,⟨⟨Z503,Z3840,Z503,Z503⟩,⟨Z1347,Z4137,Z1347,Z1347⟩,(R u57 Z2078 57),Z2781⟩,⟨⟨(R u7 Z700 7),Z3943,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1481,Z2236,(R u57 Z2920 57)⟩,⟨⟨Z924,Z4009,Z924,Z924⟩,Z1696,Z2401,(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3331,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z978,Z4029,Z978,Z978⟩,Z1745,(R u57 Z2496 57)⟩,⟨⟨(R u1 Z379 1),Z3660,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1210 u96 96),(R Z4093 u96 96),(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u70 Z1935 70),Z2667⟩,⟨⟨Z561,Z3897,Z561,Z561⟩,⟨Z1381,Z4157,Z1381,Z1381⟩,Z2145,Z2805⟩,⟨⟨(R u1 Z800 1),(R Z3963 u112 112),(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1531 u96 96),Z2298,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3408,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1034,Z4045,Z1034,Z1034⟩,Z1784,(R Z2563 u58 58)⟩,⟨⟨Z433,Z3735,Z433,Z433⟩,⟨(R u121 Z1257 121),Z4109,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u7 Z1977 7),Z2689⟩,⟨⟨Z607,(R Z3913 u96 96),Z607,Z607⟩,Z1411,Z2193,Z2841⟩,⟨⟨Z854,Z3980,Z854,Z854⟩,Z1573,Z2333,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3505,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1091 70),Z4061,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1828,Z2615⟩,⟨⟨Z472,Z3787,Z472,Z472⟩,⟨Z1309,Z4125,Z1309,Z1309⟩,Z2035,(R Z2748 u125 125)⟩,⟨⟨(R u70 Z664 70),(R Z3929 u53 53),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1456,Z2223,(R u64 Z2868 64)⟩,⟨⟨Z894,Z3997,Z894,Z894⟩,(R u65 Z1670 65),(R Z2378 u112 112),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3577,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1142 71),(R Z4077 u96 96),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1875 u5 5) u53 53),Z2647⟩,⟨⟨Z512,Z3859,Z512,Z512⟩,⟨Z1353,(R Z4141 u112 112),Z1353,Z1353⟩,(R u121 Z2093 121),Z2785⟩,⟨⟨(R u71 Z717 71),Z3947,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1487,Z2241,(R u57 Z2924 57)⟩,⟨⟨Z931,Z4013,Z931,Z931⟩,Z1707,Z2422,(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3341,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z988,Z4033,Z988,Z988⟩,Z1751,(R u121 Z2516 121)⟩,⟨⟨(R u65 Z402 65),Z3708,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u57 Z1220 57),(R (R Z4097 u53 53) u96 96),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1944 70),Z2677⟩,⟨⟨Z569,Z3901,Z569,Z569⟩,⟨Z1386,(R Z4161 u53 53),Z1386,Z1386⟩,Z2158,Z2813⟩,⟨⟨(R u65 Z821 65),Z3967,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1536,Z2306,Z3052⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3428,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1041,Z4049,Z1041,Z1041⟩,Z1795,Z2568⟩,⟨⟨Z442,Z3759,Z442,Z442⟩,⟨Z1263,Z4113,Z1263,Z1263⟩,(R u71 Z1994 71),Z2693⟩,⟨⟨Z618,Z3917,Z618,Z618⟩,Z1421,Z2197,Z2846⟩,⟨⟨Z863,Z3984,Z863,Z863⟩,Z1579,Z2341,(R u64 Z3172 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3514,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1099 70),Z4065,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1836,Z2620⟩,⟨⟨Z478,Z3817,Z478,Z478⟩,⟨(R Z1320 u122 122),Z4129,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z2059 u112 112),Z2753⟩,⟨⟨(R u70 Z673 70),Z3933,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1465,Z2227,Z2897⟩,⟨⟨Z898,Z4001,Z898,Z898⟩,(R u65 Z1679 65),Z2383,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3591,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1150 71),Z4081,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1884,Z2651⟩,⟨⟨Z521,Z3868,Z521,Z521⟩,⟨Z1365,(R Z4145 u112 112),Z1365,Z1365⟩,(R u121 Z2102 121),Z2790⟩,⟨⟨(R u71 Z726 71),Z3951,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1494,Z2253,(R u57 Z2928 57)⟩,⟨⟨Z939,Z4017,Z939,Z939⟩,Z1722,(R Z2429 u112 112),(R u64 Z3280 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3317,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z950,Z4022,Z950,Z950⟩,Z1731,(R u64 Z2438 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3615,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1163,Z4086,Z1163,Z1163⟩,Z1895,Z2656⟩,⟨⟨Z527,Z3878,Z527,Z527⟩,⟨(R Z1374 u123 123),Z4150,(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z2112,Z2796⟩,⟨⟨Z735,Z3956,Z735,Z735⟩,Z1516,Z2264,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3373,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1000,Z4038,Z1000,Z1000⟩,Z1773,(R u121 Z2528 121)⟩,⟨⟨(R u65 Z411 65),Z3716,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u57 Z1231 57),Z4102,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1951 70),Z2682⟩,⟨⟨Z579,Z3906,Z579,Z579⟩,⟨Z1392,Z4166,Z1392,Z1392⟩,(R Z2168 u122 122),Z2834⟩,⟨⟨(R u65 Z832 65),Z3972,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1541,(R Z2325 u125 125),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨Z163,Z3439,Z163,Z163⟩,⟨(R Z1054 u69 69),Z4054,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1814,Z2583⟩,⟨⟨Z457,Z3776,Z457,Z457⟩,⟨(R Z1294 u58 58),(R Z4118 u53 53),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z2003 71),Z2730⟩,⟨⟨(R Z628 u69 69),Z3922,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1428,Z2209,Z2856⟩,⟨⟨Z876,(R Z3990 u96 96),Z876,Z876⟩,(R Z1585 u96 96),Z2362,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3566,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u7 Z1113 7),Z4070,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1846,Z2632⟩,⟨⟨Z493,Z3835,Z493,Z493⟩,⟨Z1344,Z4134,Z1344,Z1344⟩,(R u57 Z2072 57),Z2771⟩,⟨⟨Z682,Z3938,Z682,Z682⟩,(R Z1478 u125 125),Z2233,(R Z2910 u128 128)⟩,⟨⟨Z913,(R Z4006 u53 53),Z913,Z913⟩,Z1687,Z2395,(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z975,Z4026,Z975,Z975⟩,Z1742,Z2457⟩,⟨⟨(R u1 Z370 1),Z3653,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1193,(R Z4090 u96 96),Z1193,Z1193⟩,Z1905,Z2660⟩,⟨⟨Z552,Z3883,Z552,Z552⟩,⟨Z1378,Z4154,Z1378,Z1378⟩,(R Z2140 u58 58),Z2802⟩,⟨⟨Z758,Z3960,Z758,Z758⟩,(R Z1528 u96 96),(R Z2275 u112 112),(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3384,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1004,Z4042,Z1004,Z1004⟩,Z1778,Z2537⟩,⟨⟨Z424,Z3722,Z424,Z424⟩,⟨(R u121 Z1251 121),Z4106,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1965 7),Z2686⟩,⟨⟨Z599,Z3910,Z599,Z599⟩,Z1404,Z2188,Z2838⟩,⟨⟨Z845,Z3976,Z845,Z845⟩,Z1558,Z2329,(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z190,Z3462,Z190,Z190⟩,⟨(R u6 Z1073 6),(R Z4058 u53 53),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1824,(R Z2592 u122 122)⟩,⟨⟨Z468,Z3783,Z468,Z468⟩,⟨Z1298,Z4122,Z1298,Z1298⟩,Z2016,Z2739⟩,⟨⟨(R u6 Z650 6),Z3926,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1450,(R Z2220 u123 123),(R u64 Z2861 64)⟩,⟨⟨Z886,Z3994,Z886,Z886⟩,Z1640,Z2374,(R u64 Z3219 64)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3572,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1129 7),Z4074,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1850,(R Z2644 u123 123)⟩,⟨⟨Z506,Z3841,Z506,Z506⟩,⟨Z1349,Z4138,Z1349,Z1349⟩,(R u57 Z2080 57),Z2782⟩,⟨⟨(R u7 Z703 7),Z3944,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1482,Z2237,(R u57 Z2921 57)⟩,⟨⟨Z926,Z4010,Z926,Z926⟩,Z1701,Z2419,(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3335,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z979,Z4030,Z979,Z979⟩,Z1746,(R u57 Z2497 57)⟩,⟨⟨Z391,Z3665,Z391,Z391⟩,⟨(R Z1213 u96 96),(R (R Z4094 u96 96) u112 112),(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u70 Z1938 70),Z2674⟩,⟨⟨Z563,Z3898,Z563,Z563⟩,⟨Z1382,(R Z4158 u53 53),Z1382,Z1382⟩,Z2150,Z2806⟩,⟨⟨(R u1 Z804 1),(R Z3964 u112 112),(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1533 u96 96),Z2299,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3412,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1035,Z4046,Z1035,Z1035⟩,Z1786,(R Z2565 u58 58)⟩,⟨⟨Z434,Z3737,Z434,Z434⟩,⟨(R u121 Z1258 121),Z4110,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u71 Z1988 71),Z2690⟩,⟨⟨Z610,(R Z3914 u96 96),Z610,Z610⟩,Z1415,Z2194,Z2843⟩,⟨⟨Z856,Z3981,Z856,Z856⟩,Z1575,Z2335,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3508,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1093 70),Z4062,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1830,Z2616⟩,⟨⟨Z473,Z3789,Z473,Z473⟩,⟨(R Z1317 u122 122),Z4126,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2038,(R Z2750 u125 125)⟩,⟨⟨(R u70 Z667 70),(R Z3930 u53 53),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1457,Z2224,Z2886⟩,⟨⟨Z895,Z3998,Z895,Z895⟩,(R u65 Z1673 65),(R Z2379 u112 112),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3578,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1144 71),Z4078,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1880,Z2648⟩,⟨⟨Z513,Z3861,Z513,Z513⟩,⟨Z1354,(R (R Z4142 u53 53) u112 112),Z1354,Z1354⟩,(R u121 Z2096 121),Z2786⟩,⟨⟨(R u71 Z720 71),Z3948,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1488,Z2242,(R u57 Z2925 57)⟩,⟨⟨Z933,Z4014,Z933,Z933⟩,Z1710,Z2424,(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3351,Z35,Z35⟩,⟨Z991,Z4034,Z991,Z991⟩,Z1752,(R u121 Z2519 121)⟩,⟨⟨(R u65 Z403 65),Z3710,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u57 Z1223 57),(R Z4098 u96 96),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1946 70),Z2678⟩,⟨⟨Z574,Z3902,Z574,Z574⟩,⟨Z1387,Z4162,Z1387,Z1387⟩,Z2161,Z2823⟩,⟨⟨(R u65 Z824 65),Z3968,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1537,Z2313,(R Z3076 u58 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3432,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1045,(R Z4050 u96 96),Z1045,Z1045⟩,Z1796,Z2570⟩,⟨⟨Z450,Z3760,Z450,Z450⟩,⟨Z1269,Z4114,Z1269,Z1269⟩,(R u71 Z1997 71),Z2695⟩,⟨⟨Z619,Z3918,Z619,Z619⟩,(R Z1422 u96 96),Z2198,Z2847⟩,⟨⟨Z866,Z3986,Z866,Z866⟩,(R Z1581 u96 96),Z2342,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3515,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1100 70),Z4066,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1837,Z2621⟩,⟨⟨Z480,Z3818,Z480,Z480⟩,⟨(R Z1321 u122 122),Z4130,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z2061 u112 112),Z2764⟩,⟨⟨(R u70 Z674 70),Z3934,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1466,Z2228,(R Z2906 u128 128)⟩,⟨⟨Z902,Z4002,Z902,Z902⟩,(R u65 Z1681 65),Z2385,(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3593,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1152 71),(R Z4082 u112 112),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1886,Z2652⟩,⟨⟨Z522,Z3873,Z522,Z522⟩,⟨(R Z1370 u123 123),(R Z4146 u112 112),(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u121 Z2104 121),Z2791⟩,⟨⟨(R u71 Z727 71),Z3952,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1505,Z2257,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z942,Z4018,Z942,Z942⟩,Z1724,(R Z2430 u112 112),(R u64 Z3281 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3318,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z951,Z4023,Z951,Z951⟩,Z1733,(R u64 Z2443 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3619,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1168,Z4087,Z1168,Z1168⟩,(R Z1900 u69 69),Z2657⟩,⟨⟨Z537,Z3880,Z537,Z537⟩,⟨Z1375,Z4151,Z1375,Z1375⟩,Z2117,Z2797⟩,⟨⟨Z739,Z3957,Z739,Z739⟩,Z1517,Z2265,(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3375,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1001,Z4039,Z1001,Z1001⟩,Z1774,(R u121 Z2529 121)⟩,⟨⟨(R u65 Z412 65),Z3718,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u57 Z1232 57),Z4103,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1952,Z2683⟩,⟨⟨Z580,Z3907,Z580,Z580⟩,⟨Z1393,Z4167,Z1393,Z1393⟩,(R Z2169 u122 122),Z2835⟩,⟨⟨(R u65 Z835 65),Z3973,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1547,(R Z2326 u125 125),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨Z164,Z3441,Z164,Z164⟩,⟨Z1057,(R Z4055 u112 112),Z1057,Z1057⟩,Z1820,(R Z2588 u122 122)⟩,⟨⟨Z459,Z3778,Z459,Z459⟩,⟨(R Z1295 u58 58),Z4119,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z2004 71),Z2733⟩,⟨⟨(R Z631 u69 69),(R Z3923 u112 112),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1431,Z2214,Z2857⟩,⟨⟨Z878,Z3991,Z878,Z878⟩,Z1589,Z2363,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3568,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u7 Z1120 7),Z4071,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1847,Z2639⟩,⟨⟨Z496,Z3837,Z496,Z496⟩,⟨Z1345,(R Z4135 u53 53),Z1345,Z1345⟩,(R u57 Z2074 57),(R Z2777 u53 53)⟩,⟨⟨Z686,Z3941,Z686,Z686⟩,(R Z1479 u125 125),Z2234,(R Z2911 u128 128)⟩,⟨⟨Z916,Z4007,Z916,Z916⟩,Z1693,Z2396,(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3322,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z976,(R Z4027 u53 53),Z976,Z976⟩,Z1743,Z2488⟩,⟨⟨(R u1 Z373 1),Z3656,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1196,(R Z4091 u96 96),Z1196,Z1196⟩,(R u6 Z1918 6),Z2663⟩,⟨⟨Z553,Z3895,Z553,Z553⟩,⟨Z1379,Z4155,Z1379,Z1379⟩,(R Z2141 u58 58),Z2803⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3961,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R Z1529 u96 96),Z2276,(R u57 Z3010 57)⟩⟩,⟨⟨⟨Z88,Z3385,Z88,Z88⟩,⟨(R (R Z1027 u5 5) u53 53),(R Z4043 u53 53),(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1780,Z2541⟩,⟨⟨Z425,Z3724,Z425,Z425⟩,⟨(R u121 Z1252 121),Z4107,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1974 7),Z2687⟩,⟨⟨(R Z601 u5 5),Z3911,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1405,Z2191,Z2839⟩,⟨⟨Z847,Z3977,Z847,Z847⟩,Z1571,Z2330,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3489,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u70 Z1086 70),Z4059,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1825,(R Z2593 u122 122)⟩,⟨⟨Z469,Z3784,Z469,Z469⟩,⟨Z1300,Z4123,Z1300,Z1300⟩,Z2022,Z2745⟩,⟨⟨(R u6 Z651 6),Z3927,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1451,(R Z2221 u123 123),Z2863⟩,⟨⟨Z889,Z3995,Z889,Z889⟩,(R u1 Z1647 1),(R Z2376 u112 112),Z3237⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3574,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1130 7),Z4075,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1851,(R Z2645 u123 123)⟩,⟨⟨Z507,Z3854,Z507,Z507⟩,⟨Z1350,Z4139,Z1350,Z1350⟩,(R u57 Z2081 57),Z2783⟩,⟨⟨(R u7 Z706 7),Z3945,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1485,Z2238,(R u57 Z2922 57)⟩,⟨⟨Z928,Z4011,Z928,Z928⟩,Z1704,Z2420,(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3337,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,Z4031,Z982,Z982⟩,Z1748,(R u57 Z2502 57)⟩,⟨⟨(R u65 Z396 65),Z3696,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1214 u96 96),(R Z4095 u96 96),(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u70 Z1940 70),Z2675⟩,⟨⟨Z567,Z3899,Z567,Z567⟩,⟨Z1383,(R Z4159 u53 53),Z1383,Z1383⟩,Z2154,Z2811⟩,⟨⟨(R u1 Z806 1),Z3965,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1534,Z2303,(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3424,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1037,Z4047,Z1037,Z1037⟩,Z1789,(R Z2566 u58 58)⟩,⟨⟨Z437,Z3749,Z437,Z437⟩,⟨(R u121 Z1260 121),Z4111,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z1991 71),Z2691⟩,⟨⟨Z612,Z3915,Z612,Z612⟩,Z1416,Z2195,Z2844⟩,⟨⟨Z858,Z3982,Z858,Z858⟩,Z1576,Z2336,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3509,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1095 70),Z4063,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1833,Z2618⟩,⟨⟨Z474,Z3791,Z474,Z474⟩,⟨(R Z1318 u122 122),(R Z4127 u53 53),(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2043,(R Z2751 u125 125)⟩,⟨⟨(R u70 Z668 70),Z3931,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1459,Z2225,Z2888⟩,⟨⟨Z896,(R Z3999 u112 112),Z896,Z896⟩,(R u65 Z1675 65),(R Z2381 u112 112),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3579,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1146 71),Z4079,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1881,Z2649⟩,⟨⟨Z516,Z3862,Z516,Z516⟩,⟨Z1356,(R Z4143 u112 112),Z1356,Z1356⟩,(R u121 Z2098 121),Z2787⟩,⟨⟨(R u71 Z721 71),Z3949,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1492,Z2251,(R u57 Z2926 57)⟩,⟨⟨Z935,Z4015,Z935,Z935⟩,Z1720,Z2425,(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3352,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z992,(R Z4035 u96 96),Z992,Z992⟩,Z1754,(R u121 Z2522 121)⟩,⟨⟨(R u65 Z405 65),Z3712,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u57 Z1225 57),(R Z4099 u96 96),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1947 70),Z2679⟩,⟨⟨Z575,Z3903,Z575,Z575⟩,⟨Z1388,Z4163,Z1388,Z1388⟩,(R Z2164 u122 122),Z2824⟩,⟨⟨(R u65 Z826 65),(R Z3969 u53 53),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1538,Z2315,Z3098⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3433,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1048,Z4051,Z1048,Z1048⟩,Z1798,Z2571⟩,⟨⟨Z451,Z3762,Z451,Z451⟩,⟨(R Z1291 u58 58),(R Z4115 u112 112),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1999 71),Z2696⟩,⟨⟨Z622,Z3919,Z622,Z622⟩,(R Z1423 u96 96),Z2200,Z2849⟩,⟨⟨Z872,Z3987,Z872,Z872⟩,(R Z1582 u96 96),Z2353,Z3204⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3519,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1102 70),Z4067,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1839,Z2626⟩,⟨⟨Z481,Z3823,Z481,Z481⟩,⟨Z1322,Z4131,Z1322,Z1322⟩,Z2064,Z2765⟩,⟨⟨(R u70 Z676 70),Z3935,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1468,Z2229,(R Z2907 u128 128)⟩,⟨⟨Z903,Z4003,Z903,Z903⟩,(R u65 Z1682 65),Z2388,(R u64 Z3266 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3598,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1153 71),Z4083,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1889,Z2653⟩,⟨⟨Z524,Z3874,Z524,Z524⟩,⟨(R Z1371 u123 123),Z4147,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u121 Z2106 121),Z2792⟩,⟨⟨(R u71 Z729 71),(R Z3953 u96 96),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1512,Z2258,(R u121 Z2942 121)⟩,⟨⟨Z945,(R Z4019 u96 96),Z945,Z945⟩,Z1725,(R Z2431 u112 112),(R u64 Z3282 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,(R Z4024 u112 112),Z954,Z954⟩,Z1736,(R u64 Z2449 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3620,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1174,Z4088,Z1174,Z1174⟩,(R Z1901 u69 69),Z2658⟩,⟨⟨Z550,Z3881,Z550,Z550⟩,⟨Z1376,Z4152,Z1376,Z1376⟩,Z2126,Z2800⟩,⟨⟨Z745,Z3958,Z745,Z745⟩,Z1525,Z2269,(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3380,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1002,(R Z4040 u112 112),Z1002,Z1002⟩,Z1775,(R u121 Z2531 121)⟩,⟨⟨Z417,Z3719,Z417,Z417⟩,⟨(R u121 Z1246 121),Z4104,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1958,Z2684⟩,⟨⟨Z590,Z3908,Z590,Z590⟩,Z1395,Z2170,Z2836⟩,⟨⟨(R u65 Z837 65),Z3974,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1552,(R Z2327 u125 125),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨⟨Z188,Z3443,Z188,Z188⟩,⟨(R u6 Z1063 6),Z4056,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1821,(R Z2589 u122 122)⟩,⟨⟨Z463,Z3780,Z463,Z463⟩,⟨Z1296,Z4120,Z1296,Z1296⟩,Z2005,Z2736⟩,⟨⟨Z633,(R Z3924 u112 112),Z633,Z633⟩,Z1434,(R Z2217 u123 123),Z2858⟩,⟨⟨Z880,Z3992,Z880,Z880⟩,Z1595,Z2365,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3569,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1122 7),(R Z4072 u53 53),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1848,(R Z2641 u123 123)⟩,⟨⟨Z500,Z3839,Z500,Z500⟩,⟨Z1346,Z4136,Z1346,Z1346⟩,(R u57 Z2076 57),Z2780⟩,⟨⟨(R u7 Z697 7),Z3942,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1480 u125 125),Z2235,(R u57 Z2919 57)⟩,⟨⟨Z921,Z4008,Z921,Z921⟩,Z1695,Z2398,(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3323,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z977,Z4028,Z977,Z977⟩,Z1744,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z376 1),Z3658,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1202,(R Z4092 u96 96),Z1202,Z1202⟩,(R u6 Z1920 6),Z2666⟩,⟨⟨Z556,Z3896,Z556,Z556⟩,⟨Z1380,Z4156,Z1380,Z1380⟩,(R Z2143 u58 58),Z2804⟩,⟨⟨(R u1 Z795 1),Z3962,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1530 u96 96),Z2297,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3386,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,Z4044,Z1032,Z1032⟩,Z1783,(R Z2562 u58 58)⟩,⟨⟨Z431,Z3733,Z431,Z431⟩,⟨(R u121 Z1255 121),(R Z4108 u53 53),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u7 Z1976 7),Z2688⟩,⟨⟨(R Z602 u5 5),Z3912,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1410,Z2192,Z2840⟩,⟨⟨Z849,Z3978,Z849,Z849⟩,Z1572,Z2332,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3500,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u70 Z1089 70),Z4060,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1827,Z2594⟩,⟨⟨Z471,Z3786,Z471,Z471⟩,⟨Z1306,(R Z4124 u112 112),Z1306,Z1306⟩,Z2028,(R Z2747 u125 125)⟩,⟨⟨(R u70 Z661 70),Z3928,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1455,(R Z2222 u123 123),(R u64 Z2867 64)⟩,⟨⟨Z892,Z3996,Z892,Z892⟩,(R u1 Z1659 1),(R Z2377 u112 112),Z3257⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3575,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1139 71),Z4076,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1852,(R Z2646 u123 123)⟩,⟨⟨Z510,Z3858,Z510,Z510⟩,⟨Z1351,(R Z4140 u112 112),Z1351,Z1351⟩,(R u57 Z2083 57),Z2784⟩,⟨⟨Z709,Z3946,Z709,Z709⟩,Z1486,Z2240,(R u57 Z2923 57)⟩,⟨⟨Z929,Z4012,Z929,Z929⟩,Z1705,Z2421,(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3339,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z985,Z4032,Z985,Z985⟩,Z1749,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z399 65),Z3707,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1216,(R Z4096 u96 96),Z1216,Z1216⟩,(R u70 Z1941 70),Z2676⟩,⟨⟨Z568,Z3900,Z568,Z568⟩,⟨Z1384,(R Z4160 u53 53),Z1384,Z1384⟩,Z2156,Z2812⟩,⟨⟨(R u1 Z808 1),Z3966,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1535,Z2304,(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3425,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1039,Z4048,Z1039,Z1039⟩,Z1794,(R Z2567 u58 58)⟩,⟨⟨Z440,Z3756,Z440,Z440⟩,⟨(R u121 Z1261 121),Z4112,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z1993 71),Z2692⟩,⟨⟨Z616,Z3916,Z616,Z616⟩,Z1417,Z2196,Z2845⟩,⟨⟨Z860,Z3983,Z860,Z860⟩,Z1578,Z2340,Z3158⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3512,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1097 70),(R Z4064 u96 96),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1834,Z2619⟩,⟨⟨Z477,Z3792,Z477,Z477⟩,⟨(R Z1319 u122 122),Z4128,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2049,(R Z2752 u125 125)⟩,⟨⟨(R u70 Z670 70),Z3932,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1462,Z2226,Z2889⟩,⟨⟨Z897,(R Z4000 u112 112),Z897,Z897⟩,(R u65 Z1676 65),Z2382,(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3589,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1148 71),Z4080,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1883,Z2650⟩,⟨⟨Z519,Z3866,Z519,Z519⟩,⟨Z1360,(R Z4144 u112 112),Z1360,Z1360⟩,(R u121 Z2100 121),Z2788⟩,⟨⟨(R u71 Z723 71),Z3950,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1493,Z2252,(R u57 Z2927 57)⟩,⟨⟨Z937,Z4016,Z937,Z937⟩,Z1721,Z2427,(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3353,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z994,Z4036,Z994,Z994⟩,Z1760,(R u121 Z2523 121)⟩,⟨⟨(R u65 Z408 65),Z3713,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u57 Z1226 57),(R Z4100 u96 96),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1949 70),Z2680⟩,⟨⟨Z577,Z3904,Z577,Z577⟩,⟨Z1389,Z4164,Z1389,Z1389⟩,(R Z2166 u122 122),(R Z2830 u53 53)⟩,⟨⟨(R u65 Z828 65),(R Z3970 u53 53),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1539,Z2317,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨⟨Z141,Z3436,Z141,Z141⟩,⟨(R Z1051 u69 69),Z4052,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1799,Z2573⟩,⟨⟨Z453,Z3763,Z453,Z453⟩,⟨(R Z1292 u58 58),Z4116,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z2000 71),Z2698⟩,⟨⟨Z625,Z3920,Z625,Z625⟩,(R Z1426 u96 96),Z2201,Z2850⟩,⟨⟨Z873,Z3988,Z873,Z873⟩,(R Z1583 u96 96),Z2360,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3563,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1103 70),Z4068,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1841,Z2627⟩,⟨⟨Z484,Z3830,Z484,Z484⟩,⟨Z1336,(R Z4132 u112 112),Z1336,Z1336⟩,(R u57 Z2067 57),Z2766⟩,⟨⟨(R u70 Z677 70),Z3936,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1476 u125 125),Z2230,Z2908⟩,⟨⟨Z905,Z4004,Z905,Z905⟩,(R u65 Z1684 65),Z2389,(R u64 Z3267 64)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3610,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1155 71),Z4084,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1890,Z2654⟩,⟨⟨Z525,Z3875,Z525,Z525⟩,⟨(R Z1372 u123 123),(R Z4148 u53 53),(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u121 Z2107 121),Z2793⟩,⟨⟨(R u71 Z730 71),(R Z3954 u96 96),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1513,Z2259,(R u121 Z2943 121)⟩,⟨⟨Z947,Z4020,Z947,Z947⟩,Z1727,(R Z2432 u112 112),(R u64 Z3283 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2027776 ok2027776)
