import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2477940 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 508967238281003056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811084653856798556166) (lf 13422362641) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200686117023) (lf 4501428942933745877018)) (node (node (lf 1695903) (lf 8523833403) (lf 1695903) (lf 1695903)) (node (lf 4094009381) (lf 109963377180726) (lf 4094009381) (lf 4094009381)) (lf 918844288368394372) (lf 1843297)) (node (node (lf 3246879172297385738248) (lf 3227925) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 270246767524986900) (lf 16644866148) (lf 270246767524986900) (lf 270246767524986900)) (lf 113813212455107) (lf 131407277777095)) (node (node (lf 14966595743) (lf 14362001413) (lf 14966595743) (lf 14966595743)) (lf 34638710399003) (lf 8265082710607389065360) (lf 7315742821))) (node (node (node (lf 1122437) (lf 132507057856689) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 2031633) (lf 1384489) (lf 1384489)) (lf 35738356260897) (lf 6510321741)) (node (node (lf 10134659219) (lf 572022031244836926) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 126456320278586) (lf 7449485359) (lf 7449485359)) (lf 118210990497987) (lf 123709890961569)) (node (node (lf 7969822186296669536392) (lf 3309873) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4353710854812276670486) (lf 7315529805) (lf 62129454227529)) (node (node (lf 123705863954585) (lf 17046683653) (lf 123705863954585) (lf 123705863954585)) (lf 4362575931) (lf 50583441014804) (lf 132507057823949))) (node (node (node (lf 79791760605864921497911300) (lf 1007699) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101716705222821) (lf 131951596797976) (lf 101716705222821) (lf 101716705222821)) (lf 141300197728433) (lf 69825498701911)) (node (node (lf 702645114753925252) (lf 141304358904001) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 8781505959783715651750) (lf 119860189937736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 57729259987013) (lf 6778806307)) (node (node (lf 120409073901723) (lf 3318163) (lf 120409073901723) (lf 120409073901723)) (lf 31339772715033) (lf 6376005711) (lf 136905372803301)) (node (node (lf 11476967587) (lf 13422362631) (lf 11476967587) (lf 11476967587)) (lf 106115557187741) (lf 122060287959190) (lf 61030076833871))) (node (node (node (lf 1417373) (lf 17249018089) (lf 1417373) (lf 1417373)) (node (lf 129204361732267) (lf 139649252048936) (lf 129204361732267) (lf 129204361732267)) (lf 13624729795) (lf 123710025162959)) (node (node (lf 100615985504407) (lf 3350935) (lf 100615985504407) (lf 100615985504407)) (node (lf 8855301943827497320592) (lf 123159932829786) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 119311039013061) (lf 15638241477)) (node (node (lf 12684861589) (lf 1089553) (lf 12684861589) (lf 12684861589)) (lf 106115288703145) (lf 62127843418185) (lf 61030211084387)) (node (node (lf 99517413531813) (lf 2031623) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956063) (lf 136904298930391) (lf 140203773485287)))) (node (node (node (node (lf 1204359) (lf 508966138500743216) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 14630469649) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866543) (lf 122610245001371)) (node (node (lf 270353) (lf 7315628093) (lf 270353) (lf 270353)) (node (lf 12684992683) (lf 125356540198966) (lf 12684992683) (lf 12684992683)) (lf 1026932878649892996) (lf 436900847076114464)) (node (node (lf 119307280507029) (lf 3277083) (lf 119307280507029) (lf 119307280507029)) (node (lf 12685090997) (lf 16644882534) (lf 12685090997) (lf 12685090997)) (lf 129206375243971) (lf 130857454854342)) (node (node (lf 12819095703) (lf 15033171973) (lf 12819095703) (lf 12819095703)) (lf 4501284809600976371738) (lf 712787) (lf 62129722662989))) (node (node (node (lf 73735) (lf 141303419117745) (lf 73735) (lf 73735)) (node (lf 3837174995301750325284) (lf 92369177608216) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691421873) (lf 6510321693)) (node (node (lf 1220629) (lf 141304358756543) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 139650460008506) (lf 7449468967) (lf 7449468967)) (lf 127008023060679) (lf 123709622460577)) (node (node (lf 50031738724379) (lf 3211583) (lf 50031738724379) (lf 50031738724379)) (lf 105015642742935) (lf 13758980293) (lf 13282160193960349040712)) (node (node (lf 123708011454621) (lf 10200743943) (lf 123708011454621) (lf 123708011454621)) (lf 4094124077) (lf 47834326425623) (lf 1080994218401956012))) (node (node (node (lf 7379454313395251101828) (lf 679987) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521160357) (lf 100066832859176) (lf 128105521160357) (lf 128105521160357)) (lf 7121298999747529801888) (lf 52232909938767)) (node (node (lf 30238247673875) (lf 141303956119745) (lf 30238247673875) (lf 30238247673875)) (node (lf 91882494649641645491191824) (lf 128656283091016) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 3837319124235667931144) (lf 7181459523)) (node (node (lf 981886983952629915) (lf 3309933) (lf 981886983952629915) (lf 981886983952629915)) (lf 35737953443865) (lf 14027448523) (lf 136904835899561)) (node (node (lf 29139809902627) (lf 14630469639) (lf 29139809902627) (lf 29139809902627)) (lf 106115557138589) (lf 1777753) (lf 69826438291535))) (node (node (node (lf 253969) (lf 16712016057) (lf 253969) (lf 253969)) (node (lf 102816082649251) (lf 109963242962996) (lf 102816082649251) (lf 102816082649251)) (lf 55530236715075) (lf 140202833862815)) (node (node (lf 118208171532435) (lf 3178765) (lf 118208171532435) (lf 118208171532435)) (node (lf 3557187619) (lf 131956025983066) (lf 3557187619) (lf 3557187619)) (lf 128107668971721) (lf 130307497435301)) (node (node (lf 1302559) (lf 11274616837) (lf 1302559) (lf 1302559)) (lf 136901614280873) (lf 101553901283135817486237712) (lf 131407546245323)) (node (node (lf 8412490009117514285188) (lf 10200743953) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216705567) (lf 136903762043033) (lf 140203773485231)))) (node (node (node (node (lf 1597587) (lf 141303419363561) (lf 1597587) (lf 1597587)) (node (lf 127005338427555) (lf 15301640209) (lf 127005338427555) (lf 127005338427555)) (lf 7084410014100092207262) (lf 120960977551514)) (node (node (lf 1319057) (lf 67077457805372) (lf 1319057) (lf 1319057)) (node (lf 15906250925) (lf 16644489270) (lf 15906250925) (lf 15906250925)) (lf 47834058006599) (lf 123710025212113)) (node (node (lf 119307817394325) (lf 3178789) (lf 119307817394325) (lf 119307817394325)) (node (lf 1499191) (lf 139653681234026) (lf 1499191) (lf 1499191)) (lf 129207314800843) (lf 130857387475110)) (node (node (lf 1318945) (lf 15435874309) (lf 1318945) (lf 1318945)) (lf 105015911211163) (lf 6107619411) (lf 7315693645))) (node (node (node (lf 1122439) (lf 9445818464107209818288) (lf 1122439) (lf 1122439)) (node (lf 3837174995301750308872) (lf 105563317338136) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115691389089) (lf 123709890977949)) (node (node (lf 29139004497941) (lf 140754602934462) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819243183) (lf 123158187999296) (lf 12819243183) (lf 12819243183)) (lf 127008023109831) (lf 8302034753247350751392)) (node (node (lf 87421711769747) (lf 3211591) (lf 87421711769747) (lf 87421711769747)) (lf 855785096552431766) (lf 14832771277) (lf 128108608659657)) (node (node (lf 8265006124671624773776) (lf 12080021511) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 4362575925) (lf 4353827965996922093590) (lf 62129856929895))) (node (node (node (lf 630813) (lf 1876149) (lf 630813) (lf 630813)) (node (lf 8560118009301034123428) (lf 117659019165736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933327044768) (lf 69825364451359)) (node (node (lf 47832447000599) (lf 1157564758855778496) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030849705) (lf 119861129461846) (lf 132503030849705) (lf 132503030849705)) (lf 119310502125765) (lf 59930162274341)) (node (node (lf 6241361941) (lf 3342703) (lf 6241361941) (lf 6241361941)) (lf 101717107974297) (lf 13893198023) (lf 132506789159081)) (node (node (lf 55528894308389) (lf 15301640199) (lf 55528894308389) (lf 55528894308389)) (lf 864795044384964764) (lf 53332287348809) (lf 140203907735787))) (node (node (node (lf 9961593105864873607174) (lf 141303956054201) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 837765199746654370) (lf 125356405981236) (lf 837765199746654370) (lf 837765199746654370)) (lf 55530505183301) (lf 140202699612367)) (node (node (lf 7895918115861830975622) (lf 3293453) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3691405331) (lf 126458870415456) (lf 3691405331) (lf 3691405331)) (lf 8560226109437932765320) (lf 61029942616135)) (node (node (lf 2080595991) (lf 12214255621) (lf 2080595991) (lf 2080595991)) (lf 136902151184537) (lf 132505178595533) (lf 130857723322570)) (node (node (lf 1368103) (lf 12080021521) (lf 1368103) (lf 1368103)) (lf 106115691405495) (lf 136903761928345) (lf 9372026984762366017710)))) (node (node (node (node (lf 73733) (lf 141303419363505) (lf 73733) (lf 73733)) (node (lf 8486285992611741450374) (lf 15704342545) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9371810785588483047582) (lf 6510321755)) (node (node (lf 1543675923) (lf 572024230805094494) (lf 1543675923) (lf 1543675923)) (node (lf 8707709976289488486564) (lf 117660227125306) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630687948871) (lf 123710025113761)) (node (node (lf 101715631349897) (lf 3309863) (lf 101715631349897) (lf 101715631349897)) (lf 4353710855362368127014) (lf 1053962173398221003) (lf 57731273498665)) (node (node (lf 87046201075363972919820304) (lf 16107044869) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 103366643761306) (lf 50583441129540) (lf 132507057873101))) (node (node (node (lf 1122313) (lf 974947) (lf 1122313) (lf 1122313)) (node (lf 101716705222823) (lf 123155503644696) (lf 101716705222823) (lf 101716705222823)) (lf 106115557171377) (lf 123160135041180)) (node (node (lf 83417800140907063963435012) (lf 141304358969585) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452267) (lf 131954281152576) (lf 16040452267) (lf 16040452267)) (lf 8486466157489772093574) (lf 9445746396616225063072)) (node (node (lf 120407060603027) (lf 3178833) (lf 120407060603027) (lf 120407060603027)) (lf 31339772813353) (lf 15906611405) (lf 132506789404841)) (node (node (lf 2617548835) (lf 12482723847) (lf 2617548835) (lf 2617548835)) (lf 4094074909) (lf 122610110881943) (lf 62129856897071))) (node (node (node (lf 1679505) (lf 8523800631) (lf 1679505) (lf 1679505)) (node (lf 8560118009301034107016) (lf 126455112319016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5570617411) (lf 123710025195735)) (node (node (lf 84023517438318590189256710) (lf 3187075) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132504104607917) (lf 128657222615126) (lf 132504104607917) (lf 132504104607917)) (lf 114912455614601) (lf 486444291670442020)) (node (node (lf 14832345243) (lf 1105925) (lf 14832345243) (lf 14832345243)) (lf 136902151184567) (lf 16040714439) (lf 9150634525732254580904)) (node (node (lf 99517145063587) (lf 15704342535) (lf 99517145063587) (lf 99517145063587)) (lf 35738356211759) (lf 6510288921) (lf 132507192058063))) (node (node (node (lf 1302663) (lf 1007707) (lf 1302663) (lf 1302663)) (node (lf 1417261) (lf 16644472884) (lf 1417261) (lf 1417261)) (lf 112713432342723) (lf 8265145767599913156766)) (node (node (lf 18143619768341) (lf 3244303) (lf 18143619768341) (lf 18143619768341)) (node (lf 29140480991253) (lf 139653010145376) (lf 29140480991253) (lf 29140480991253)) (lf 1663051) (lf 4353927054535982596134)) (node (node (lf 6375858207) (lf 12885426181) (lf 6375858207) (lf 6375858207)) (lf 9150418326558640242840) (lf 123709085556937) (lf 130857655943338)) (node (node (lf 56628540153895) (lf 12482723857) (lf 56628540153895) (lf 56628540153895)) (lf 106115691372719) (lf 1117015867454455960) (lf 9372022478413690945710))))) (node (node (node (node (node (lf 1204357) (lf 4169459615997977296944) (lf 1204357) (lf 1204357)) (node (lf 96218610196643) (lf 13422960712) (lf 96218610196643) (lf 96218610196643)) (lf 105015911309487) (lf 122610379350219)) (node (node (lf 1695919) (lf 8255266907) (lf 1695919) (lf 1695919)) (node (lf 7315365933) (lf 117659958689846) (lf 7315365933) (lf 7315365933)) (lf 8412634141899923931268) (lf 53332690051105)) (node (node (lf 3246879176145877778440) (lf 3211543) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 252230719546621972) (lf 139653278580836) (lf 252230719546621972) (lf 252230719546621972)) (lf 120410416455883) (lf 131407277777063)) (node (node (lf 10671579287) (lf 14362386518) (lf 10671579287) (lf 10671579287)) (lf 4501284810151336230954) (lf 8855378520966094717072) (lf 7315742797))) (node (node (node (lf 1220741) (lf 141303419314385) (lf 1220741) (lf 1220741)) (node (lf 26940786663461) (lf 2031761) (lf 26940786663461) (lf 26940786663461)) (lf 292768064666533936) (lf 794717)) (node (node (lf 10403094675) (lf 4686022498755334094910) (lf 10403094675) (lf 10403094675)) (node (lf 4228243499) (lf 128655343566906) (lf 4228243499) (lf 4228243499)) (lf 127007083520195) (lf 141302345474257)) (node (node (lf 7969822190145161576584) (lf 3211577) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015777091751) (lf 7315497029) (lf 62129454227497)) (node (node (lf 123708011454623) (lf 17046741118) (lf 123708011454623) (lf 123708011454623)) (lf 33539064504365) (lf 1761367) (lf 132507057823917))) (node (node (node (lf 110512261243017) (lf 1007667) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121808009) (lf 16644243480) (lf 97318121808009) (lf 97318121808009)) (lf 141300197728417) (lf 53332690001951)) (node (node (lf 810733704834072708) (lf 141304358772929) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1450033) (lf 123158724870216) (lf 1450033) (lf 1450033)) (lf 48933703852103) (lf 7181492323)) (node (node (lf 120409073868947) (lf 3342687) (lf 120409073868947) (lf 120409073868947)) (lf 35737953542185) (lf 7449747535) (lf 132506789388489)) (node (node (lf 11476983971) (lf 13422878792) (lf 11476983971) (lf 11476983971)) (lf 103916399665325) (lf 118761685827734) (lf 61030076833839))) (node (node (node (lf 1679517) (lf 17249018073) (lf 1679517) (lf 1679517)) (node (lf 102815948431523) (lf 100067638165556) (lf 102815948431523) (lf 102815948431523)) (lf 111063963566275) (lf 140202833862871)) (node (node (lf 118208171548823) (lf 3178761) (lf 118208171548823) (lf 118208171548823)) (node (lf 8855301943827497287824) (lf 125358956118106) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 128107132035269) (lf 15638241445)) (node (node (lf 14832345237) (lf 1187973) (lf 14832345237) (lf 14832345237)) (lf 106115288703129) (lf 62128917192781) (lf 61030211084363)) (node (node (lf 125905692598437) (lf 2031751) (lf 125905692598437) (lf 125905692598437)) (lf 34638576148511) (lf 123709622509721) (lf 131407411994831)))) (node (node (node (node (lf 1335431) (lf 132507192107241) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 14630920282) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866527) (lf 122060556427466)) (node (node (lf 401425) (lf 8188166236) (lf 401425) (lf 401425)) (node (lf 15906218155) (lf 126456051843126) (lf 15906218155) (lf 15906218155)) (lf 1630279) (lf 436900846807679008)) (node (node (lf 119307817394327) (lf 3178785) (lf 119307817394327) (lf 119307817394327)) (node (lf 12685058213) (lf 139653412798566) (lf 12685058213) (lf 12685058213)) (lf 129207314784459) (lf 130857454854310)) (node (node (lf 14966579351) (lf 15033475168) (lf 14966579351) (lf 14966579351)) (lf 105016045559979) (lf 745555) (lf 62129722662957))) (node (node (node (lf 188423) (lf 9445818464107210014928) (lf 188423) (lf 188423)) (node (lf 3837138962656239321096) (lf 98966247473176) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 106115691421857) (lf 761933)) (node (node (lf 29138736029715) (lf 140203773386943) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449600047) (lf 109964048269376) (lf 7449600047) (lf 7449600047)) (lf 118211393151171) (lf 141302345441441)) (node (node (lf 50031738740763) (lf 3277119) (lf 50031738740763) (lf 50031738740763)) (lf 104465954168998) (lf 14832738507) (lf 13282160193960214593576)) (node (node (lf 123708011454617) (lf 10201653272) (lf 123708011454617) (lf 123708011454617)) (lf 4094124061) (lf 4353854988144777773126) (lf 1067481769849749676))) (node (node (node (lf 237585) (lf 549504032302579762) (lf 237585) (lf 237585)) (node (lf 101716705222793) (lf 102265856147496) (lf 101716705222793) (lf 101716705222793)) (lf 9445602264933595545776) (lf 69825364451415)) (node (node (lf 47830433718291) (lf 141303419248833) (lf 47830433718291) (lf 47830433718291)) (node (lf 106114751783085) (lf 131954818023496) (lf 106114751783085) (lf 106114751783085)) (lf 3837319128084159971336) (lf 7181459491)) (node (node (lf 1286173) (lf 3342701) (lf 1286173) (lf 1286173)) (lf 11511056563710617518104) (lf 14027448519) (lf 128108474212521)) (node (node (lf 55528894275619) (lf 14630838362) (lf 55528894275619) (lf 55528894275619)) (lf 864795044787683500) (lf 6510288983) (lf 69826438291503))) (node (node (node (lf 385041) (lf 16711884985) (lf 385041) (lf 385041)) (node (lf 129204361715875) (lf 117659824472116) (lf 129204361715875) (lf 129204361715875)) (lf 5167947843) (lf 122610245099727)) (node (node (lf 118209782145171) (lf 3195149) (lf 118209782145171) (lf 118209782145171)) (node (lf 3557187603) (lf 16644784218) (lf 3557187603) (lf 3557187603)) (lf 128107132035209) (lf 1062977070777794724)) (node (node (lf 2214846487) (lf 11275378728) (lf 2214846487) (lf 2214846487)) (lf 136901614280857) (lf 101553901350691461298487312) (lf 131407546245291)) (node (node (lf 8412526037914533249156) (lf 10201735192) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69823216672815) (lf 136904298930377) (lf 140203773452495)))) (node (node (node (node (lf 1597603) (lf 132507192074449) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 15302008932) (lf 127005875298467) (lf 127005875298467)) (lf 9371810785588751548590) (lf 122060489179290)) (node (node (lf 1450129) (lf 67077457805372) (lf 1450129) (lf 1450129)) (node (lf 12684992677) (lf 139650191573046) (lf 12684992677) (lf 12684992677)) (lf 56630151028807) (lf 141302345490653)) (node (node (lf 101715094446217) (lf 3227941) (lf 101715094446217) (lf 101715094446217)) (node (lf 34638441930791) (lf 16644964464) (lf 34638441930791) (lf 34638441930791)) (lf 129207314768067) (lf 1908841)) (node (node (lf 53330676293657) (lf 15436128358) (lf 53330676293657) (lf 53330676293657)) (lf 104466222637226) (lf 5839151171) (lf 7315693613))) (node (node (node (lf 1237127) (lf 9445818464106941382832) (lf 1237127) (lf 1237127)) (node (lf 97318121824421) (lf 109961363914776) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744825) (lf 123160135155916)) (node (node (lf 1946361877) (lf 1153061708313116862) (lf 1946361877) (lf 1946361877)) (node (lf 16040468655) (lf 125357211287616) (lf 16040468655) (lf 16040468655)) (lf 7896134315035445444742) (lf 9445746397716005191840)) (node (node (lf 102815008792731) (lf 3227975) (lf 102815008792731) (lf 102815008792731)) (lf 104465886920854) (lf 15906513101) (lf 128108608659625)) (node (node (lf 8265006124671624741008) (lf 12080701492) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 4362575917) (lf 4353854988144777674774) (lf 69826572574827))) (node (node (node (lf 9887797121271134814212) (lf 16644866228) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560081976655523119240) (lf 119858042454056) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602263833815416992) (lf 69825364418639)) (node (node (lf 47832446984211) (lf 1157564758318907584) (lf 47832446984211) (lf 47832446984211)) (node (lf 132504104607919) (lf 123159664394326) (lf 132504104607919) (lf 132504104607919)) (lf 128106595147973) (lf 486445941139456068)) (node (node (lf 10805813403) (lf 3252619) (lf 10805813403) (lf 10805813403)) (lf 136901614297269) (lf 14966972619) (lf 136904835670185)) (node (node (lf 55528894341157) (lf 15301927012) (lf 55528894341157) (lf 55528894341157)) (lf 1564735) (lf 53332287348761) (lf 132507192090831))) (node (node (node (lf 1302673) (lf 1153058409375531192) (lf 1302673) (lf 1302673)) (node (lf 1053937981860438178) (lf 126455917625396) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6778593349) (lf 140202699612319)) (node (node (lf 7896026205551489900678) (lf 3326221) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3959840803) (lf 128657893703776) (lf 3959840803) (lf 3959840803)) (lf 8560262138234951729288) (lf 61029808365639)) (node (node (lf 6375596059) (lf 12214902838) (lf 6375596059) (lf 6375596059)) (lf 136901614182553) (lf 123709085573321) (lf 130857723322538)) (node (node (lf 56627600613411) (lf 12080783412) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405487) (lf 1117015867454570696) (lf 8855513644349823500462)))) (node (node (node (node (lf 172037) (lf 132507191877809) (lf 172037) (lf 172037)) (node (lf 8486322021408760414342) (lf 15704662122) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 9371806279240076607646) (lf 761947)) (node (node (lf 1812111379) (lf 572024230805094462) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 119859250413626) (lf 1433647) (lf 1433647)) (lf 98530627489893313900199942) (lf 141302345490593)) (node (node (lf 6789122479188201341064) (lf 3195179) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4353710855362368126998) (lf 5167996997) (lf 62129454243913)) (node (node (lf 88521357631641) (lf 16107217008) (lf 88521357631641) (lf 88521357631641)) (lf 104466155389082) (lf 50583441129492) (lf 132507057873069))) (node (node (node (lf 40134926082057) (lf 974931) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824393) (lf 125354526933016) (lf 97318121824393) (lf 97318121824393)) (lf 106115557171361) (lf 1826911)) (node (node (lf 86321931657363) (lf 141304358969569) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226791) (lf 16644571200) (lf 12819226791) (lf 12819226791)) (lf 8486466157489704943750) (lf 6913040483)) (node (node (lf 120409073885339) (lf 3211601) (lf 120409073885339) (lf 120409073885339)) (lf 31339772813337) (lf 8707854109071898132676) (lf 136904835915977)) (node (node (lf 2886000675) (lf 12483354682) (lf 2886000675) (lf 2886000675)) (lf 95507501207548606221221916) (lf 119311441649815) (lf 69826572574799))) (node (node (node (lf 1286277) (lf 7986798679) (lf 1286277) (lf 1286277)) (node (lf 1400875) (lf 128654135607336) (lf 1400875) (lf 1400875)) (lf 6644359235) (lf 123710025195727)) (node (node (lf 87421443301523) (lf 3195139) (lf 87421443301523) (lf 87421443301523)) (node (lf 132504104607913) (lf 131955757547606) (lf 132504104607913) (lf 132504104607913)) (lf 128107668906183) (lf 486445941139210276)) (node (node (lf 10805813397) (lf 1089543) (lf 10805813397) (lf 10805813397)) (lf 101717107875993) (lf 16040845519) (lf 9150666052579047833768)) (node (node (lf 125905424130211) (lf 15704580202) (lf 125905424130211) (lf 125905424130211)) (lf 35738356211743) (lf 5973286937) (lf 132507192058031))) (node (node (node (lf 1433735) (lf 1007675) (lf 1433735) (lf 1433735)) (node (lf 3288703013) (lf 139650057355316) (lf 3288703013) (lf 3288703013)) (lf 125907571876035) (lf 9371954918371161129118)) (node (node (lf 48932092846103) (lf 3260687) (lf 48932092846103) (lf 48932092846103)) (node (lf 33538930286629) (lf 126459138850916) (lf 33538930286629) (lf 33538930286629)) (lf 58829979623499) (lf 4353900032388126785574)) (node (node (lf 10805829787) (lf 12885991488) (lf 10805829787) (lf 10805829787)) (lf 9150449853405299277976) (lf 132505178579145) (lf 1941613)) (node (node (lf 56628540137507) (lf 12483436602) (lf 56628540137507) (lf 56628540137507)) (lf 106115691372703) (lf 1794139) (lf 1974385))))) (node (node (node (node (node (lf 1335429) (lf 508967238280806448) (lf 1335429) (lf 1335429)) (node (lf 100616656707747) (lf 14362001425) (lf 100616656707747) (lf 100616656707747)) (lf 105015911309471) (lf 122610379350171)) (node (node (lf 927837191354318982) (lf 8255266875) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686315) (lf 119858981978166) (lf 11879686315) (lf 11879686315)) (lf 1026930679425286276) (lf 436900847076180048)) (node (node (lf 3246879176145877762056) (lf 3227927) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 270245118056103956) (lf 128658296356966) (lf 270245118056103956) (lf 270245118056103956)) (lf 129206509478091) (lf 128108608413863)) (node (node (lf 12819095707) (lf 14630469637) (lf 12819095707) (lf 12819095707)) (lf 4501284810151336230938) (lf 8855446076609906966672) (lf 7315742765))) (node (node (node (lf 1351813) (lf 141303419314353) (lf 1351813) (lf 1351813)) (node (lf 31338833174565) (lf 17046683665) (lf 31338833174565) (lf 31338833174565)) (lf 292768064666533920) (lf 6510321693)) (node (node (lf 10403111059) (lf 141304358887647) (lf 10403111059) (lf 10403111059)) (node (lf 7449468971) (lf 131953878499386) (lf 7449468971) (lf 7449468971)) (lf 118211393167559) (lf 123709890896033)) (node (node (lf 7969822190145161560200) (lf 3277113) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015777091735) (lf 7315628109) (lf 57731139051561)) (node (node (lf 106113677893785) (lf 1105937) (lf 106113677893785) (lf 106113677893785)) (lf 33539064504349) (lf 52232775720983) (lf 1080994218402152652))) (node (node (node (lf 6198790635083801870468) (lf 811091) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289445) (lf 139648178307096) (lf 128104984289445) (lf 128104984289445)) (lf 106115288670369) (lf 69825498701903)) (node (node (lf 810733705035423876) (lf 141303956250849) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 62126769446953) (lf 125357748158536) (lf 62126769446953) (lf 62126769446953)) (lf 48933703852101) (lf 6913024067)) (node (node (lf 837756402579759250) (lf 3228009) (lf 837756402579759250) (lf 837756402579759250)) (lf 35737953542169) (lf 6375989319) (lf 132506789388457)) (node (node (lf 93469629776035) (lf 14362001415) (lf 93469629776035) (lf 93469629776035)) (lf 103916399665309) (lf 999917878962077846) (lf 69826438324303))) (node (node (node (lf 1679533) (lf 17249018041) (lf 1679533) (lf 1679533)) (node (lf 129204227498147) (lf 102266661453876) (lf 129204227498147) (lf 129204227498147)) (lf 1613893) (lf 123710025162911)) (node (node (lf 118209782161559) (lf 3211529) (lf 118209782161559) (lf 118209782161559)) (node (lf 3691421747) (lf 126458467762266) (lf 3691421747) (lf 3691421747)) (lf 114912455598217) (lf 128108474179749)) (node (node (lf 14832607389) (lf 10200743941) (lf 14832607389) (lf 14832607389)) (lf 136902151184565) (lf 62128917192777) (lf 61030211084331)) (node (node (lf 125906229469349) (lf 17046683655) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705591) (lf 136903762043081) (lf 131407411994799)))) (node (node (node (node (lf 1597575) (lf 141303419363565) (lf 1597575) (lf 1597575)) (node (lf 127005875314855) (lf 15033171985) (lf 127005875314855) (lf 127005875314855)) (lf 140200551833775) (lf 999920078253801626)) (node (node (lf 663569) (lf 8188166204) (lf 663569) (lf 663569)) (node (lf 11879686309) (lf 128655075131446) (lf 11879686309) (lf 11879686309)) (lf 47833655337027) (lf 436899747296051232)) (node (node (lf 101715094462601) (lf 3211553) (lf 101715094462601) (lf 101715094462601)) (node (lf 12148056213) (lf 131957099724906) (lf 12148056213) (lf 12148056213)) (lf 120410416439491) (lf 1071984270166769830)) (node (node (lf 14966841503) (lf 15301640197) (lf 14966841503) (lf 14966841503)) (lf 105016045559963) (lf 680003) (lf 7584194637))) (node (node (node (lf 319495) (lf 9445818464107210014896) (lf 319495) (lf 319495)) (node (lf 3837174991453258285064) (lf 100065759117336) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 141300197744829) (lf 761885)) (node (node (lf 1677893651) (lf 140754603065566) (lf 1677893651) (lf 1677893651)) (node (lf 11879702699) (lf 117660629778496) (lf 11879702699) (lf 11879702699)) (lf 127007486173379) (lf 141302345375905)) (node (node (lf 50031738707987) (lf 3350935) (lf 50031738707987) (lf 50031738707987)) (lf 104465954168982) (lf 15906480331) (lf 132506789404901)) (node (node (lf 7084274890716363292816) (lf 11274616839) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 35738221977645) (lf 3468384250458863616022) (lf 1080994217999302828))) (node (node (node (lf 368657) (lf 2040037) (lf 368657) (lf 368657)) (node (lf 128104984289417) (lf 105564391079976) (lf 128104984289417) (lf 128104984289417)) (lf 9445602264933595545760) (lf 52232909938719)) (node (node (lf 30238650343447) (lf 1157564758855909600) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030849709) (lf 16644636744) (lf 132503030849709) (lf 132503030849709)) (lf 3837319128084159954952) (lf 1876069)) (node (node (lf 4093878299) (lf 3285391) (lf 4093878299) (lf 4093878299)) (lf 106115288719541) (lf 14966989007) (lf 136905372803273)) (node (node (lf 29140078370853) (lf 15033171975) (lf 29140078370853) (lf 29140078370853)) (lf 864795044787683484) (lf 5973401673) (lf 110620845065368920025317422))) (node (node (node (lf 647185) (lf 141303956185305) (lf 647185) (lf 647185)) (node (lf 129205167055019) (lf 119858847760436) (lf 129205167055019) (lf 129205167055019)) (lf 6778560579) (lf 140202699612375)) (node (node (lf 118209782210711) (lf 3244301) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959873587) (lf 139652607492186) (lf 3959873587) (lf 3959873587)) (lf 8560262142083443769540) (lf 1892455)) (node (node (lf 4228128799) (lf 12080021509) (lf 4228128799) (lf 4228128799)) (lf 106115288604825) (lf 114912858317001) (lf 130307900137643)) (node (node (lf 8412526040113556504708) (lf 11274616849) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216672799) (lf 123709622395033) (lf 140203773452463)))) (node (node (node (node (lf 873787397950718084) (lf 132507192074417) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875364007) (lf 15435874321) (lf 127005875364007) (lf 127005875364007)) (lf 9371810785588751548574) (lf 1810525)) (node (node (lf 1712273) (lf 7248511036) (lf 1712273) (lf 1712273)) (node (lf 15906218149) (lf 105565599039546) (lf 15906218149) (lf 15906218149)) (lf 56630687899719) (lf 123710025179297)) (node (node (lf 119307280490633) (lf 3162407) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638441930775) (lf 139654083887216) (lf 34638441930775) (lf 34638441930775)) (lf 981897982156300482) (lf 62129454243941)) (node (node (lf 87045020344130017658339344) (lf 15704342533) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 104466222637210) (lf 5839151123) (lf 110016382146554406048989228))) (node (node (node (lf 1368199) (lf 9445818463007429755056) (lf 1368199) (lf 1368199)) (node (lf 101716168335525) (lf 117657945423896) (lf 101716168335525) (lf 101716168335525)) (lf 106115691323553) (lf 123160135155868)) (node (node (lf 3556974613) (lf 1153061708313116862) (lf 3556974613) (lf 3556974613)) (node (lf 11745452199) (lf 126456722931776) (lf 11745452199) (lf 11745452199)) (lf 8486430125394151096454) (lf 9445746397716005126304)) (node (node (lf 120407194837147) (lf 3342663) (lf 120407194837147) (lf 120407194837147)) (lf 1515577) (lf 14832738501) (lf 136905372803303)) (node (node (lf 8265006124671490523280) (lf 12214255623) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 4362575901) (lf 4353854987594686316566) (lf 69826572574823))) (node (node (node (lf 1286289) (lf 8523800679) (lf 1286289) (lf 1286289)) (node (lf 8560118005452542083208) (lf 123156577386536) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1597507) (lf 69825364418591)) (node (node (lf 47832447049751) (lf 1157561459784024256) (lf 47832447049751) (lf 47832447049751)) (node (lf 106114751766697) (lf 125358687682646) (lf 106114751766697) (lf 106114751766697)) (lf 119311039013063) (lf 486445941139456036)) (node (node (lf 10537361557) (lf 3187075) (lf 10537361557) (lf 10537361557)) (lf 106115288719529) (lf 16040714443) (lf 9150666052579048063144)) (node (node (lf 88255274378863047984037892) (lf 15435874311) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 35738356244535) (lf 48934106505241) (lf 132507192090799))) (node (node (node (lf 1433745) (lf 1040507) (lf 1433745) (lf 1433745)) (node (lf 1053944579064430763) (lf 128654940913716) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6778626117) (lf 140202699579599)) (node (node (lf 7896026205551422750854) (lf 3162383) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959840787) (lf 131956428636256) (lf 3959840787) (lf 3959840787)) (lf 8560262142083443769480) (lf 61029808365607)) (node (node (lf 4228112407) (lf 12482723845) (lf 4228112407) (lf 4228112407)) (lf 7084382990303170461848) (lf 132505178595529) (lf 1071986469458493610)) (node (node (lf 30239724216359) (lf 12214255633) (lf 30239724216359) (lf 30239724216359)) (lf 106115691405471) (lf 1008925627905540248) (lf 9372026984762365821102)))) (node (node (node (node (lf 303109) (lf 141303419347177) (lf 303109) (lf 303109)) (node (lf 8486322024707362447494) (lf 16107044881) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1581121) (lf 6241869901)) (node (node (lf 1812127763) (lf 572024230804963390) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 123157785346106) (lf 3288719399) (lf 3288719399)) (lf 98531217785703672605851654) (lf 123709890961617)) (node (node (lf 7969714099905612644488) (lf 3178801) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4353683833214512447510) (lf 5436448837) (lf 62129454243881)) (node (node (lf 123705863954589) (lf 2031621) (lf 123705863954589) (lf 123705863954589)) (lf 1548349) (lf 48384015106068) (lf 130307900350669))) (node (node (node (lf 79790579942186610048679940) (lf 974899) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289447) (lf 126454038577176) (lf 128104984289447) (lf 128104984289447)) (lf 141300197728441) (lf 53332690034775)) (node (node (lf 99516071190675) (lf 141304358969537) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 139650862661696) (lf 16040452263) (lf 16040452263)) (lf 1646665) (lf 7181475939)) (node (node (lf 102815008776339) (lf 3342673) (lf 102815008776339) (lf 102815008776339)) (lf 35737953558569) (lf 1695823) (lf 136904835915945)) (node (node (lf 3422871587) (lf 12885426183) (lf 3422871587) (lf 3422871587)) (lf 106115557187765) (lf 122609976533143) (lf 69826572574767))) (node (node (node (lf 1417349) (lf 7986798647) (lf 1417349) (lf 1417349)) (node (lf 10994736874783114616866) (lf 131952670539816) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13356277955) (lf 140202833862875)) (node (node (lf 100615582834835) (lf 3219847) (lf 100615582834835) (lf 100615582834835)) (node (lf 7084346957107568115856) (lf 16644751446) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 119310502125705) (lf 15906709733)) (node (node (lf 12684894365) (lf 1106053) (lf 12684894365) (lf 12684894365)) (lf 136901614297257) (lf 8781650092566125297862) (lf 9150666052578913616040)) (node (node (lf 99517413499043) (lf 16107044871) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956087) (lf 53332287234073) (lf 140203907735759))) (node (node (node (lf 1695879) (lf 8523833451) (lf 1695879) (lf 1695879)) (node (lf 4094042157) (lf 102266795671606) (lf 4094042157) (lf 4094042157)) (lf 125907840311491) (lf 9371954918370892693662)) (node (node (lf 2066179465188917542920) (lf 3293455) (lf 2066179465188917542920) (lf 2066179465188917542920)) (node (lf 33538930286613) (lf 128658162139236) (lf 33538930286613) (lf 33538930286613)) (lf 58829979639883) (lf 4353927054535982366758)) (node (node (lf 10805829783) (lf 13422362629) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 132506252353741) (lf 62129722712165)) (node (node (lf 56628540203047) (lf 12885426193) (lf 56628540203047) (lf 56628540203047)) (lf 140200686117047) (lf 52233044189211) (lf 62129722695761))))) (node (node (node (node (node (lf 1597573) (lf 508967238012370992) (lf 1597573) (lf 1597573)) (node (lf 127004935774371) (lf 14362484822) (lf 127004935774371) (lf 127004935774371)) (lf 140200551866551) (lf 121510733373595)) (node (node (lf 139273) (lf 8255135803) (lf 139273) (lf 139273)) (node (lf 11611234469) (lf 123157516910646) (lf 11611234469) (lf 11611234469)) (lf 1026932878448541828) (lf 436900847076180000)) (node (node (lf 88520954929301) (lf 3277079) (lf 88520954929301) (lf 88520954929301)) (node (lf 270246767524872212) (lf 131956831289446) (lf 270246767524872212) (lf 270246767524872212)) (lf 120410282221763) (lf 131407143297191)) (node (node (lf 14966579355) (lf 14630821978) (lf 14966579355) (lf 14966579355)) (lf 4501275802401721630746) (lf 8855446076609906933904) (lf 7584194661))) (node (node (node (lf 1613957) (lf 132506789224625) (lf 1613957) (lf 1613957)) (node (lf 2066251531580122365960) (lf 17046839422) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 292766964886405152) (lf 6510321741)) (node (node (lf 84672462880915) (lf 141304358887615) (lf 84672462880915) (lf 84672462880915)) (node (lf 4228243495) (lf 16644522042) (lf 4228243495) (lf 4228243495)) (lf 127007486189767) (lf 141302345474209)) (node (node (lf 1269787) (lf 3277117) (lf 1269787) (lf 1269787)) (lf 101717107859607) (lf 14027432139) (lf 62129453998121)) (node (node (lf 123705863938201) (lf 1187975) (lf 123705863938201) (lf 123705863938201)) (lf 4094124085) (lf 52232641470535) (lf 1080994218402152620))) (node (node (node (lf 7379382255801213173892) (lf 811059) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716168319113) (lf 98967321215016) (lf 101716168319113) (lf 101716168319113)) (lf 141300197630113) (lf 69825498701855)) (node (node (lf 1237015) (lf 141303956250817) (lf 1237015) (lf 1237015)) (node (lf 91880723694654925561987088) (lf 126457259802696) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 3837319128084159971396) (lf 6913024035)) (node (node (lf 981871590655615122) (lf 3260777) (lf 981871590655615122) (lf 981871590655615122)) (lf 31339638497305) (lf 7449862223) (lf 136904835899593)) (node (node (lf 1351717) (lf 14362402902) (lf 1351717) (lf 1351717)) (lf 106115557138605) (lf 122060220711062) (lf 69826438324271))) (node (node (node (lf 918828892453732484) (lf 16712016089) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167038635) (lf 105565196386356) (lf 129205167038635) (lf 129205167038635)) (lf 4899512387) (lf 140202833862863)) (node (node (lf 100615985488019) (lf 3227913) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959857203) (lf 128657491050586) (lf 3959857203) (lf 3959857203)) (lf 128107668906181) (lf 15906676933)) (node (node (lf 8117414157133615939732) (lf 10201636888) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101716973658265) (lf 101553310987325458780586000) (lf 59930565173291)) (node (node (lf 6641602578041397330052) (lf 17046757502) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216705583) (lf 119311441666201) (lf 140203773485263)))) (node (node (node (node (lf 1335443) (lf 132507192107217) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 15033573472) (lf 100617059360931) (lf 100617059360931)) (lf 140200551833759) (lf 122060556427418)) (node (node (lf 1187977) (lf 8188035132) (lf 1187977) (lf 1187977)) (node (lf 12685025453) (lf 131953610063926) (lf 12685025453) (lf 12685025453)) (lf 56629748359235) (lf 123710025212121)) (node (node (lf 88520954912905) (lf 3277089) (lf 88520954912905) (lf 88520954912905)) (node (lf 846777897163456660) (lf 16644915306) (lf 846777897163456660) (lf 846777897163456660)) (lf 129206509461699) (lf 127558852591782)) (node (node (lf 8191210140627843104918) (lf 15301910628) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399583387) (lf 679955) (lf 7584194605))) (node (node (node (lf 581639) (lf 8892402629997261095088) (lf 581639) (lf 581639)) (node (lf 3837174995301750325256) (lf 102264782405656) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115691389105) (lf 123709890977997)) (node (node (lf 3556941843) (lf 140754603065534) (lf 3556941843) (lf 3556941843)) (node (lf 11879702695) (lf 119859653066816) (lf 11879702695) (lf 11879702695)) (lf 127008023044291) (lf 9445746397716005191888)) (node (node (lf 10404368998033204142098) (lf 3342661) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101167352037526) (lf 14027432133) (lf 136904835916005)) (node (node (lf 8264866511433774596240) (lf 11275395112) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738221977629) (lf 4353854988144777773078) (lf 1957999))) (node (node (node (lf 630801) (lf 2039989) (lf 630801) (lf 630801)) (node (lf 6789194545579406164104) (lf 109962437656616) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595480224) (lf 69825364451407)) (node (node (lf 47830836387863) (lf 1157564758855909568) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751783081) (lf 139651399532616) (lf 106114751783081) (lf 106114751783081)) (lf 114912455614661) (lf 59930430971973)) (node (node (lf 2214830101) (lf 3309935) (lf 2214830101) (lf 2214830101)) (lf 101717107974313) (lf 16040730831) (lf 136905372803241)) (node (node (lf 55528357437477) (lf 15033491552) (lf 55528357437477) (lf 55528357437477)) (lf 851282596235411612) (lf 5973401625) (lf 132507192090855))) (node (node (node (lf 647215) (lf 141303956185273) (lf 647215) (lf 647215)) (node (lf 129205167022243) (lf 123157382692916) (lf 129205167022243) (lf 129205167022243)) (lf 5167980613) (lf 122610245099679)) (node (node (lf 6715326495144419672198) (lf 3260685) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3691405347) (lf 125359358771296) (lf 3691405347) (lf 3691405347)) (lf 7969930299079227113608) (lf 61029942616163)) (node (node (lf 6375612447) (lf 12080685108) (lf 6375612447) (lf 6375612447)) (lf 136902151184553) (lf 123709085573325) (lf 131407411765419)) (node (node (lf 8412526040113757855876) (lf 11275477032) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 96111964126363120197550110) (lf 136904298930329) (lf 9372026984762366017742)))) (node (node (node (node (lf 1089541) (lf 141303419363537) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 15436226662) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9371810785588751483038) (lf 6510321755)) (node (node (lf 1204243) (lf 2089087) (lf 1204243) (lf 1204243)) (node (lf 15906349229) (lf 109963645616186) (lf 15906349229) (lf 15906349229)) (lf 56630687883331) (lf 141302345490641)) (node (node (lf 119309428007061) (lf 3227943) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339772698647) (lf 17047683198) (lf 31339772698647) (lf 31339772698647)) (lf 1053955576194228418) (lf 57731273498697)) (node (node (lf 87046200935750735069642768) (lf 15704563818) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 855787295844155546) (lf 6241689621) (lf 132507057873125))) (node (node (node (lf 1630343) (lf 1007735) (lf 1630343) (lf 1630343)) (node (lf 128104447402149) (lf 119856968712216) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744801) (lf 121510666272924)) (node (node (lf 3557007381) (lf 140203706269886) (lf 3557007381) (lf 3557007381)) (node (lf 12819226795) (lf 128655746220096) (lf 12819226795) (lf 12819226795)) (lf 8486466154191170060422) (lf 9445746397715736690848)) (node (node (lf 102814874558611) (lf 3195211) (lf 102814874558611) (lf 102814874558611)) (lf 35737953558581) (lf 15906480325) (lf 132506789404873)) (node (node (lf 1335331) (lf 12214919222) (lf 1335331) (lf 1335331)) (lf 4094074925) (lf 122610110881991) (lf 62129856897103))) (node (node (node (lf 1417361) (lf 8523800663) (lf 1417361) (lf 1417361)) (node (lf 8560118009301034123400) (lf 125355600674856) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4765294659) (lf 105784551419033653416149022)) (node (node (lf 84022336846697872777953286) (lf 3162371) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132503030833321) (lf 126458199326806) (lf 132503030833321) (lf 132503030833321)) (lf 128107132035271) (lf 468429893160960036)) (node (node (lf 12684861595) (lf 3219847) (lf 12684861595) (lf 12684861595)) (lf 106115288719513) (lf 14966972615) (lf 8855486620552901755048)) (node (node (lf 95119098552483) (lf 15436144742) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956091) (lf 6510288969) (lf 140203907735783))) (node (node (node (lf 1695889) (lf 1007723) (lf 1695889) (lf 1695889)) (node (lf 1053944579064422562) (lf 131953475846196) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 97926681079912863791333380) (lf 140202699579551)) (node (node (lf 1253401) (lf 3211535) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 16644833376) (lf 1482805) (lf 1482805)) (lf 8560262142083443753096) (lf 4353927054535982596166)) (node (node (lf 6375596055) (lf 12483338298) (lf 6375596055) (lf 6375596055)) (lf 9150449853405433594024) (lf 132506252353743) (lf 129758144315562)) (node (node (lf 56628003282983) (lf 12215001142) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117051) (lf 1117012018962432152) (lf 9372026984762097385646)))) (node (node (node (node (lf 565253) (lf 132507057856721) (lf 565253) (lf 565253)) (node (lf 8486322024707295297670) (lf 16107315312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35738356260913) (lf 6241869853)) (node (node (lf 5570224147) (lf 572024230268092478) (lf 5570224147) (lf 5570224147)) (node (lf 4228259887) (lf 125356808634426) (lf 4228259887) (lf 4228259887)) (lf 113812943986883) (lf 141302345474265)) (node (node (lf 7969822190145161576596) (lf 3211569) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4353710855362368028694) (lf 6241787981) (lf 57731273269289)) (node (node (lf 106113677910169) (lf 2031749) (lf 106113677910169) (lf 106113677910169)) (lf 35738222026805) (lf 50583038361620) (lf 130307900350637))) (node (node (node (lf 79791760533807327459983364) (lf 1007715) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 128105521160359) (lf 128653061865496) (lf 128105521160359) (lf 128105521160359)) (lf 106115557105825) (lf 69825498701915)) (node (node (lf 99516339658901) (lf 141304358904033) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040583343) (lf 117661166649416) (lf 16040583343) (lf 16040583343)) (lf 44535120453701) (lf 6778806339)) (node (node (lf 120407194820755) (lf 3211615) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558553) (lf 5436465223) (lf 128108608430249)) (node (node (lf 11208532131) (lf 12886007872) (lf 11208532131) (lf 11208532131)) (lf 106115557187757) (lf 122060287959238) (lf 69826438324327))) (node (node (node (lf 1679493) (lf 7986667575) (lf 1679493) (lf 1679493)) (node (lf 102816082665643) (lf 16644374568) (lf 102816082665643) (lf 102816082665643)) (lf 13624713411) (lf 123710025195679)) (node (node (lf 118207768879251) (lf 3227907) (lf 118207768879251) (lf 118207768879251)) (node (lf 8855234388183685070992) (lf 139652339056726) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 128106595147913) (lf 130307766132933)) (node (node (lf 14832378013) (lf 1187845) (lf 14832378013) (lf 14832378013)) (lf 136901614297241) (lf 1712209) (lf 1925227)) (node (node (lf 125905692565667) (lf 16107233392) (lf 125905692565667) (lf 125905692565667)) (lf 69823350956079) (lf 123709622509769) (lf 140203907735727))) (node (node (node (lf 1433759) (lf 8523833435) (lf 1433759) (lf 1433759)) (node (lf 7315267629) (lf 105565330604086) (lf 7315267629) (lf 7315267629)) (lf 125907840344261) (lf 9371950412022486253726)) (node (node (lf 3246879176145877778452) (lf 3326223) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 270246767524986916) (lf 131956697071716) (lf 270246767524986916) (lf 270246767524986916)) (lf 12175328513094859710530) (lf 4353927053985891008550)) (node (node (lf 12819112095) (lf 13422862408) (lf 12819112095) (lf 12819112095)) (lf 34638710399027) (lf 132506252353737) (lf 7584194667)) (node (node (lf 88858040197222780681601030) (lf 12886089792) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200686117039) (lf 4501428942933745877066) (lf 508967238281003088))))))
set_option maxRecDepth 524288 in
private def p2477940 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x326e41e8c99816a07441a38302992f1af464ac7810da50f3622f8529090d0f2e1e680610795324e43a888e985315f46144c9186aa323e1068256991b1f6c108870a99170d541954c89915a22c42008b88988b12c46224c878a721eaa642c5350901320e2578c830e12171c3ed87d901da0212641c013095e1c2438787db042d320657785e115a931fe63f8ac30bc22afa63fc5e50bd62b4a63ec535090d31c66388c7d149e1c8c5624c7d8e4e1c8452b4c7b8fb620ca63ccad50e2a2b5a63bc05700b202543d5883498eb2b3c3928b0298e331c457f4c73868e00ec0824c7195961c9452e4c6f98da2b1c3928a5898db1c5c38c8a4e98d7170426a85c698d305f40c4844e98cf15542a4883298cb0ffc3ef88b498c71f742ba883298c30ff44584c5f86da31760d5812298b717b435b4c59894e1c2262bc6610d5d315639b870a98a721fc5f24c51906a0acc4154c4f83b231361018254989708141974c4991022272623c4a50b8931163ec870898871ebc44c4c4183e20c6261fc3e5182930f64ca8781131930ee1ee889a98730f7418c4c378fa22e1a5f2c85917c930d61ee8c14983f125437d4be587ba2272495c07107de23ec4a6892a97a706440824bc5892a1bda07dc0fb1339150e2a08542975f0d845f4494386c22f1247fc94311c301c447088fe97470e9c1c2495f8aca1a2a07dc95f01f62f924c0c2e7177125c61e9889c92bf260407d80c717462ebc19a895f183e25c25d1c98101f62ebc5d14bd1909216725d7c5e117a626225d1c981018e2e8c4bc8baf17a225c2619c45d09692fd642a8bf49747260407d80c718662e8c4c44c33803600640c9810481f7173c07d4c3182860e6a07dc0fb133930be3d08066985b0ae41c94bf58f9222625d7c35912bd25a63da889881f7260406380fb12e22ebc4b48990975f17242e184a917e925a62e4895f06ba25a4426898d0e322eba07dc0fb17a130ae1d88424983f0cec60f4baf803e00745d74c298f4220d2613c3fd179530963da8c238d761bda610c6bb0df5307e427896c983b190444e4c1b87e20cb260cc20d0e15305e2038394982b1904609c8571139304633a8c0f8fd622b2606c4a90e11302e3e5889a977708345dd495f92be25642e085c3065e0cb40c6855718130aec0424c078c9e1f144514c058cc622c22a1c5431131300e31d889897472e8c4c28c018cb217025ffc6190d112f464278bd112d92ff63da889a97f712a42e24bf98f7e1bfa5fbc2ed06312fd62ed897c97e718ec44e4bf1913a151c44d4bef8cda183a5f6c43d07292fae3dd889897d30b6c2284be78c9622725f2c01f00362f825f1c57710612f862c4859c97bf0d4c1964bdd8742223a5edc66b0a22184a5e9c01f00362f4a5ecc7d7115d2f5e25785c697ab08341974ba3803e006c5d14bd38c4616825e8c01d00360b941814bcf87ee2cea5e6c63b0b812f2e1a6832c979315fc35b4bc78cde171a5e2c2db08a52f0e3d7870a9783144c3094bbf803a006c1834bbd86de0b6c12b4bbb869e0cba5dcc01d00360c0a5dbc48b09912ed633685c6976718644474bb189261bda5d7c6bb0dad2eb62bb86b4922f254c48b4bab893216ac2a386f69753122c2d54ba7909a26325d2c4a90e1d24ce4a989328c93216c2c88649093216aa5d1c58b0b392e861a9832e973f12a439d870e973b0b9c1d382fe97370b9419c8302973311cc36b4b978d761b525cac8831727162c4254b898ab22e225c8c7ed0ab202125c7c26f0ef12e36103873d0e1d2e2e3c08b3497130afc0424b87917222b25c2c52d0516019a5c1c7b115e12e06296861096ff07e437c4b5196a221dc5794b7d81aa034c5bb4b7b8b362de651c80b514dd2dde0fd81fd164f2c9c0004b6782660e525acc40b0cee22da5a8cb5116b209b41378267141e273c4c5887510f22be457085130a22142c00a808500ce2d9c0a1840b02ca0e525b3cb5116b209b41378a0f139e262c43a887915f22b842898b67002a2dd60a1860e96e711cc39086d296e3074452a4b6f81a20c6a5abc1f906312d5606885ae96a32d5c5aa8b5904da099c50789cf131621e4570814102762d9c5a880670c162da629c877096ab2da43098b5496db102c1ca4b6b8b9216fc58c4b6996b209b45aa8a0f139e2d5c5b3c6730ce202125b2c7d1115d2d8e2398b5f8b9a16625a1c00103a62d0a5acc9cf141e21d457c8b5f16a21de45ac887915c214440428b6188120e6a5afc87515f22d64205839a96b3283c4e7898b16b2055c5aa814116b62d445ab4b5b8ee61de414b852d00cd2d665ac814316a92d664c589cf141e0e4c0c28b590ee61de42968b5b002a2d5409d851100ce021414a8b5d857607125adca0f139e144c2878ae1010a21fc2048af896b3061450789cf057e02143f38b5790ea2be25aac87915c12d4e3f4877296a31fa43f3808491ef23dc475c05311bb23744754b4f8f621be25a6c8d700012d2e2898776969302bc5a3c0b7168b00045a1c05311ae25544744b4185160e4a59fc511167b19c43054b3b877a0e5259cc85907ca226a59bc787166b0ec44464b33895216fa598c47315852cbe42d86f6965b127c595c50d08c52ca61c8860e964f01c446d895711ed2c9647b807096470bb44254b2188be1dc258fc0e50b852c76106870e96372c04584871516252c6656e85cb15ed) (ReplayFast.packedGroup 6 0x10b41954e17831a105a70ac5650f621c6c3bf87fe9c27172c6804e1187f603841964e0f90ba3836361884a9c172a8c1d08ab69c1314cc2c04e078d76327a702c6c30df1380e2398ac09c030bb46ffc85d16ad37f62398dfb807613226fccc9f158d37de2c58cac981300d46044df58fbe10244574df390ba212a6f8c2d10fbe20ca6f7c5d70b16341a6f6c40f116137ae05a81049bd30b9c1728a7c9bcf103c33b88b09bcb278c0424de38e2e1b4a6f0c1890b8d377e2c8884a9bbb1aec35e8b049997217c6654ddb83a21b5247ac95511e93766173884a9baf117c28b4dd5892a18f46864dd38fae287a6e8cb4d1445373603880d711f625344834dcb85ce0bfa6e3c0c70b61365620383329a1b216c2d54d0983f21bf266fc2e516dd32ce43b8cb2996321d466f4c2590ea222a5a6cd9b169a285c42d868f012a023c02a80590c2a213431c8a131a12289c658869f10c2231450f8715184a122c24a8d0c9963213c4f9809501221adc2e485ef196134264268a130b12025404888bb1a121ada5a6c05500b22d3431c4caf8b12172c6574b4d9b8e0254047896300b22d3450185eb09ea13dc251884d090d2d366cd868f169a36546e58a2710ea371c2d180950126015c4d3807700b2185425e8dcd0f9e287c6b08dcf909a284a6e6c7090966144c3b8884d0f5a23144194dcb917636ba6e3cd9b0c2a1cbc39d8a13140616245b14db58ba234625a6cb4d00aa01646da8dc7118a18e26a0c5d31a8136d634780950122015402c8db49b930e844484dc79436287c6e2c77f10ee370e30a888a9b8319043d9887d10ae22626dfc33b063536f60c984249b77220459c4db98aca175c23984c6973707445cd4d9b9b36288c503805500b2178431c4d9b8d1e288c04a809100aa016430a86390d6e22ec4648a2713fe21d44278d9a9b6f21d46534d498d761c646a44db58d6e18e2672c011014a33926d9c87d113536c600884af01de171a6d7c7e1115936b635d8dab8f0e327a6d4c36d0891369e05283949b4b16446924cdb858a336a69dc5d11a75368e04a80930ef61e0441787cf1435358e4628d629b43081c3854d9f8f5e226a6cec3d30655366e65389f29b3315942634d9787ae226a6cac05900aa18da6c9c2e7060136463a188349b1f1af436a48f991f201c245ac3fd116936363df88989b170f9444e4d898b2218f42d74d878022050c6724d85876222526c1c8771941360643b888e9aff071c36a4d7d90f2223a6bdc787112935e643c888a9aef22f4049809107fa35d61ac84509ae721ec65c4bdd90f62f726b8c87b112135be43d8d6d874e224a6b5ca1b0fa220c26b4c1c304e5359e3bd88929acb07441164d63943e35863c3888a9abf1fdc3b84d5d92e211426adc3f113f53566048808f01ca0d7c0914d578e7a27ba6aac7b11aa71b0c37b4d5185ca0bfa6a7c1f9045135363d788ae884310843434d4b83a22e5a6a4c1d10dad351e39a883299f721f467d4d45812a023c254873b0bca13d26a1c5d91a83064c3434d3f816a0c0a69ec5d71a7715943424d39816a34de2ed84730b4134d6172884a9a6711cc698c5db0b3134be0e882fe9a5b0b142114d2b97ca27da694c4730db5349e0e886da9a4b1aec4254d2381ca0d5c0914d218152167a347c68f00b2015431c86590c6d1a3e03b80731a421a3c33e4d2180b2015431c865d0c6d32a642d8ca89a3316246834caf88ca1662349c85b0b1232a2347c68f1446281c04786930122346409189eb0b9e18544278caf13e5347e5aa89f69a331a4c50386150122023c19a884f13e6346c4f5811d06e60dc405489ef1a3227fa68ec1d10605346e4278d0f13e534664268a13076207441834b5590be2d5268bc2c5045d345642789f29a27172c657469380b2015431c8a230c2a1a4c68889f3140e344c68789ea9a2727cc048808f00aa258c68980dd06be030c0924d13818e281c048808f00e6269c4fb80f510be0b9400780a1014a049419a837306e227bc4ff807500ae0c7418d81f907a60f741ea8a17144e27ec457839b0fc209ca688c84f1445343e2e78cae9a1b13d45014d0b858a2002684c5c9012a024445d85eb0d6a280c30a8d0788e61662682c7af105d340e3c086d49a0316242cc4cff8f5e1bda67ec093011e0d746474cfb8f66226267cc6bd0efa1b5267bc7af115933d61ae832e99e7188c4454cf18b12166a677c2ed19db16244254ceb84261c42674c2130e1d257e0c9895e99cf145c3054ce58a2e184a671c5170c2133863df86f699bf190444c4cdd8b12188c2cd4cdb8aca202266cc7bf0df1335e1a6845299a321dc6684cd588e21b4a669c3d5063533463c0888c999f07e437d4ccd8b1a163c5a24ccb910a2c8a46dc95711b523de47b80709993122c2d84cc781a20c72662c5650ffd330e172831a97c302d45f04cc18e7e1c22474c8e900a532fe0e88b98969b2d3465ec84d144532ee1ce888e99730e9c4474cb787fa32d61068c8a99671e044454cb193d632be2c48cad816a166a5a6ca1b14261e045a68a0f0c4632ae43b888a969b2d344318a2296e70f4c1c94b4d9436024c5118867109a17ac63b8b731425236646c8b4c995312542d54ca78762223a652c0b50601328e3c08c9e99431dfc4454b738f021af450f8b731405327e23986d2929f01c43e688fd1282253a64ec3d7113d)) (q (ReplayFast.packedGroup 6 0x3bb657b8add0ba6290a775c06302893ba601b80350e2116a62d4831c9dcf1dc44f187ac9dcb2a444d381c30655275e0e089d69dc707445ce4ed195120d7c51d4e6b85ce2fe61a18d2e96af0f5419e842293cf144c23149e38ee20a2c3bc49df90ba274a4edc1930692109a4ebc28703cd274e17683d5067a2d5a4e7c5d316a9272e0e78b96938f172c66e49bf8b9a1a4a4ddc85517f100564cd8014936f260c4df49b392f626ea4d7c973136d26ae4c589b2934f267c4d749a5934626aa4c3c997134d258e4bf89a492b325bc4ac495792ce255a4aac99312a9254e4c78952929b25ac4a6494792ee251a4a2c987128902164b180849283258c4a0493792c224da018c021006124b600b892c93870094735495d855a3b42024c021009101160108044808f0084023403f810e00fa01ec087007901060438040807f00a401f403d805200f2020c029008102164ae8084801b0034042400b80160212004c009010900564ef8014937f271c00a49bb937e00524dbc9b7002926ce4e78014935f278c00a49ab93ce00524d3c9db002926964e1801492b326cc00a4957935600524aac9d70029254e4e98014929b26bc00a4947937600524a2c9cb002925064d38014926f269400a407b80f6005203cc079002900de01b8014806b00d400a403180620052496c959002901f603e8014806700cc00a4053925a014a038c94100e123be4a688ee91bf253446f491b929a251a000c953000124564a989449227254c489490592a62412480c9531201239e4a988e691fb255c49b48fb92ae246a479c955122901c647e807091df23ec038405391e6014a476c8ed00a5237e47780528003237c0004ee190ba1bf276fc6bd172938e642d8e389c0f1c5c7034c83801a320a5d5c85b17552df60158b7c96ef00b45bb4e1b806e386a6d6c71b1b5936c60068db0991300dc6444edd90ee2e2a46bc01d11ad3a2e42c8e8a9c4721647114edb90be387a658c857196132764408c9c98ef024c63b4c3f910230fa5fcc6c317f139c61b98e709c671c547194e19806e3862730c3731cc13b661ab8e109a971c646a54ed7918231925c8c0371721036601580d88593022c1644195811206520ccc0890331065e0448196858f022c16341d5803a075206bc02b01ad0806016820083ff00b40ff449b805e126a24ec02f093911de00f84768acf02342b3403f803200fa01ec019007915ae046856a8ad302342b440418032010205cc01b01713b5643a8b349cd70a1c7354ed181263b42704c0951c1135662f48d58986700dc6194c85804e321267ec73d19f931f60138c7c8b0f02542c344bb806e12ea259c037096512de01b84b6897300dc25c44b5806e12d2242c0270909012601880488b0302542c04585812a16122c1c0950b05030601180c08187008c06142df81260b7a16ec09305b90b8e04982e2835b02440d641b3812206ca022c031008906d604881b4808f00c402341af812206ba5c4c037171103be01980ee81e300cc07840f3806603ca10ec0350439085e01a821681eb00cc07a4481804e1202062c02301890b8604982e083df00940f741b1812206c210dc0350435087e01a821e843300d410c4487804e121a241c02709051226013848883db00940f641e9804a07a20f5c02503d5079e01281e69c8b02447224e6d804639b26ebc5291bad0f3601383cc9da717842df48d78d761b14363800103aa235c4aa89109da30a141704ecf83260d142124ecd82ca18e4765c06507a13b2602181229d8f14443054ec58ada13ba761c3d311353b0625887109d7f1ad435781ab0bed3af624a864b0b22343275dc5110ee13ae60d284529d6f156c2a688329d6b20b42a788349d670f4c7554eb18a221f8c3b84eaf808613d2756c5110ab93aae43a889a9d5312a42e34ea780860492752c1e304b13a8e32588989d43054c2264e9f88f6118a74ec18707293a6e3cc879b00cd3a66133839291eb23d40384e978cce22c274ac28b04e53a4e24a8d529d2318a4747c3b9111d3a3615582a906313a2e1f68e898c8e22720a8c151060123c6029894111e13a1e3258e858b2216aa741c1630d613a0643b8e7f8efe2232354c6a9106939f64168533106539ee0c084509cc70b9442f80d11cc539e624585be9cef1e1c3ff4e7590ea223246dc8db0001247e30c8d8291bb0b1c02988dd123d39ce13683929ce31d4c737c5f110e539b60518155018539ae0e081ec9cd3010c08d4e6783860e4a732c2e51cc70cec18e4e61808617c40914e5f90f2397630c888a9cb70c740e381f104a139661ce888c9caf1f8445b4e558f5e1c22729c1f10639394642e81fb0d8e1be2727c7530bca21ca726c26f0725392e25085c29c93071c17f4e478cda22da722c17b02a606ba71cce390ded390e3c3888c9c831e1c4004e3f919238f63a988729c77143c2314e39908a16c271bc8cb0afe20ca71ac1f1018e0cc2617c39b0726055c5ad47a78f4630ba3d2c7a500ca1e9a719c6bb10aa1ed437c4e31841a0caa717c7231a1538b617683e507092ce659c889b1c570f5c53f4e299c52216442f8ade9c532a0c42b8a929c4f29f442f8a989c4b2c2c42b8ad6882b084c1994413882a01fc2094e2387da388632a889c9c3f03442ea85b09c3b0f5c2114e1b8966152c2ac882e9c3310145c442478492091c27b442d887a) (ReplayFast.packedGroup 6 0xe9c440888d209f1e1c802504d9ae60b9c2fe8384a0970e9c824c2e7208f0d1c652504589261bf2821c5930b55410600d801d060940fe1eb8c48a07b1cec606503b9f62039c19650399262126a24ec0e50bd2048a22dc45b093940de2f28b32a06b0f5c7bbc39f1eed40ce2a58584a05f154428b4f5da05e182a2b1cb0f0d7a2c020cac6870d0a05ac0ca85631eb940c6063831aa05f061c308502d832a23bc487502b842a1c42814c20f065505461738150a04f1cc46064151874a0542812c4371f0d408e04680890d1940862e48b19202f3e34521438187d20f9c59242a5854a0df4786838114f5402e3c989ca9eeb0bb47ba4381a01629b42c58a6f0c7e188c44e888f07021802805ca6f14f2405c805889ca03f20ac3b8901d8a4e16026dec3a11b7940664f98009001a002c4ac500b94de190453586450c8e188c445877b111e0eac1d489f1136225b480c88eb164a226c3d787cb0f8e1ef45398a7514ee1cd4805501b85da2f3280bc3d714ce0f94531835907ce0fa41e9862313e226c44b6888f11160e741d483ab089a064480b85d9203223ac59286450d0d40663c8884d14e1405e1eb8a6707ca298c31189f314563f8c53586410b961a1a805c77110563114606900a854b0a947f98ae102e3186c6b9412f8c3235ca04ec171013a04ba80ac6bb0e321b5a809c00b1299035e00589a6813f16cc2d5809f01ad40463c38b96a01f1efc584500d8c2a35ca805c50b0b01402607281209b97372c0e681c9168916562ca809d0b5d026e17381cd0602237c04d8909025d0a9615290079fe62be27fdc16d0d0d0a961be8f0d1ff63fcc152889d05ce0e9c0b9c17307090a96803889b05ce0e9c1528382a00f2bdc4e68989141a0e9c5f888f51ae62234315862d11d21e4c802c84d15dd400e5f888f51ae618ac31681cd11d1400605b83049fff17a47c64ffd8b1e02bc2cd4ffb87a60fa41f283e707ae3fd47f98a0f14aa2a1c5588ffb068e28e47f18a87074e0df4786884d15de35cc30a862b0c5a28e45588359141e262c5068989139a2234668879315e623a447a853d065a0cac76c80dd0cfa182c2898033041e002a7fdca55109a3b8c5774ff98ca62fd27fbc7930f222d127efc84d147535667df8d591fee213456a8fdf15113fde42688730bd22b527facaf71fe7188c6b94fcb8c8a3f2a235c8f508d62c927f8ca750f6629da7f7c1f914c53fb639b8c0c88d723a423588da9fd72bd43d98af29fd30f5c7674fe79f463e4c2c6858f11b53f960e18270979b0c6c44e80c717993f8e1b885e91fbe21ca7f0c0c70b5d3f7e76c80e50b82170c196832f0cd61c141fc800b04313f7655e8ecf873e3b3a7edc58915bd3f6655e83d515253f5e0728fd29fab19047db4fd38bce12a42e14fd1842612c47d84fcf9f6e2b727e6cafb174a2b12118c087011608c2235c58d08d616627e5c5430d093f262eb8d069ab327dc4f58d59140d3f1e0c886869f8b1ed455a4fc395fe1ecc57e4fc1956e1ecc55c4fbf86e20d6451643a383e233620e6c3a3039a372a7dec5e509ed3eee2c686c910953ee613287729f6f16242d74fb585ce0e947d9c0b706013ec6006800900693ebe01d84cc9f5b2bf467d8afe9f57154c6eb4fa98f9e1c227d3c7b31b753e9655889df150d3e8e312862111d53e861ac8f869f3f1ed46dd4f9d818e03fa7cdc0b51a393e6630b858b1f253e5e2c6858f11b13e562b285dd0d093e4e2ec8cac9f2328544ea88f69f1f155c76c867a9f1b03942e04f8b83ee07cc5934f8986ae3e1e072832c93b70b144ed4f8586b22ac27c1c1f919b13e0654989df15793dfe586856515913df62af86849ef716242d54f798b9617345614f77858a0d0c2114f7587ca0c6a7b9c55909653dc639787089edf152c2c04f6d87d20f9c47b4f6b818e0cb27b4c12d1689240e46d890301ad1a2e04680890d153d9e35e884a9ecb2bbc56a863d15c5282e505800d0012002c4a24f63913a2c5a7b0cb0310ae2b527afc1951ebb237c4874f5b88ea16627acca6d0c7a29aa7abcad90fc22b5a7aac39f1cd53d4e440887f15353d464408e2a9e373c6c7a88ae10c962b4a7a8c63f0c822b4278dcaf915be18f45764e2b9c563c6a7a7caf70c322baa7a6c6750cee00327a5c54d0aae13d27a4ca4d0e462ae27a3c26f185d138627084e7105d3d16546878115113d0e57c8f418c322bb279fc2b9057a071279ec2110e213cee1378e9b0ee53ce674d87709e6f020c2a9877913c609c279ac7370e113cce43d887715453cc601b80330b8503ce0c580f29e5f155c25d4f2d90f221dc5734cd98d86215466c4f2b95e618645734f2981de170a793c3d707ca29fa715c89d1b1638aa78ecf1d1e4b2c443c08b029e47362c790ca8f19f62a3278fc18702893c765888f17160532566ee8c949e372a545f28a7c9e33261c4a98f178d7a1b4a780cf01161a1e0457f4d8b90b2362a667cb0314c22c2c54986bb10ba333a78ac55b0fee3c4e03f867c9e2301f403c867c9e1f204440e87709e1b21ec43a8aa89e17062c0784f09831603d25c1cb8315e53c1e3918b009e0b023c0244f039e06292419f8a289e070d2419e8a2c9e031dfc3c38afc9dff28dc0688a849dfb03ac1964efb90f221ec54d4ef985be0a4477bc2850ee53bd64a2861913553bce43d8d731de3222c777c78714e1))) (q (q (ReplayFast.packedGroup 6 0x21ec5a88a9ca15b283c0058009135542ae307861302ca14ac03350a98d820ba44254b4383962d0a853c8551c66226c6cec1f11b3942961db8793111924d635d871510aa1ed449a86f6a1330d4c1955077805e426249ac8750f6a215444c8545214e00bc44d90a502f21c5435d878720ee1ffc47a88e1127224d4369854508ae147424d86410acd42664759098a14f1ed438a86bb0f0e1ffc25f86d2a14b0a9c71950a3991216fa850c3a70601427e33a87eb116d42764618c04a137060c07750998a8a425e0bc8b248b270c6c153831c891b164c24685b0a11b08341ae825481570ec41a2830705fe02c4055884705d21b5436b87910f2611a45a250418e96010c2794b4f8d862d3a024c151013e4104024837d0796232c1f283d3133e288c548904b148617b42f181ab06ae3c14228828f05a60f3c0b281610236038406e8d730c362bac84585770cb63afa845c00b001a00ca024c151013e0df482083cb11961a3c1f283d320962a440248a42a11306ac09250738c9e2fd2820c3d707ca0f4c0a8809f20962aec4659040a0bf1204375504d8f9e1c2a820ca9120e6290a62bc57718ad405e0e884732029400e2ed8c729c8710e46144bb9811a021c2668a00974f193c44c49818c962b52024c1ab06ae114414783cf02ca058435c81250afe01224b2c57d0d71252622e848091e30b6422748098b1618020e6c2d91061054604d83a71102297c52e884d1c86295a04dc2e7013e054484581cd11e2026c2f785e1101225941a38bb890130b9c1d3908d10120d1c4d48a35174e195480b480985ce0e9c84683a705ce411c4d48a350caa400a04dc3a705ce410404d8381811a022c84881738e461e1c404409b874e2204721809b06860ce484783470c7622046b99065209a18ac31688eb02e61954329838082e73f7c4a4905f1559026e77190911ae618b444089810c560e9c30d82e702e6026c1c24173910205ca6acc7b520ed23c60e6908b074e0b9c47885ef0bc242346ac8347135225945d390889ab30b9c1d3908d17722e9c6ac5095816a04026acc3a705ce411c4d49088974f194c8238a3491e3422c47881cc92933f7c4648d59109a2b8a478c3a7110222343c383e52122423c5d383d30c760df46b990890c2a186c32988f107ae213455948f191921acc0d181a9109a2a245718ad506b2183c77e8144839b422c4ee8999143a23c42f78a41068e0732478ca1d1332277431d81cd06860d1c55c8a41119206ac80686b2839b0e9c4408d73111a18ac31681cd11e2252484a8ee30f29425644082e71f760c04849c0af1b95423682389e8a117220444e908d11020e9c446878721222e9c847908aa1232134508508f909a2742846c881113a0f4c1f283d7151e2ae41ac88c9109a0cac57f8ee3068e29040d58451089a0abc14782de82a3027c8468b13133a27845108151211e0d1c52185e315ba19543299016a11f423c51089e1133a0e9c17390472006290c32a85e315b9423e51089e1133a0e9c17390890ca6423a843d047148505460a88b1306722a441a38a430c763e3456e86550ca628844f0899d202f0e9c4408d73111a41943c6862d11d60e020a8c151202d41361d388812099405e5898a2113c226741d3888105ce05cc801c88120ea400a0a8cb1302a20d1c52188811ae641941f28a91144227844ce863b210e194c7c68adc82a32c4c0e683e5152228844f0899d0c760e9c44082e71ae622340a8878d1eda194c56e9047202d423e8238add0bc6290a846c881162622744ce89e114422204845c8990f7642264408d7320ca421e316862b1ed942161a28ca4a10715242c1508189a61174241438191020e0283fc3e517f923fe47f8656a0fb11842a884b299f3074467c507b913233ec3da8b04a0f319943308fb087032c941c090669acb00a40168d6513a141de046808b100d41d644083e720cd08c611881d1142141ce0d58357089905ae0b58198a0db11bc263468fa0da024404a868f0d7141c60d585e31a4541be7068b08a0db024404a86b6a0d7159c800c05312790e9617383a5200141a623a87891a4d417e7c68a7ea0770d0c55d5025816a1672152c5df1665027e152902514de417c04f88c714ce3e863118bdc813f409453d888113e226c44b68a6f14ee027c323864520763e84833c7bd113540ee3228647110227c44d8896d07ce3e8647a906508e223a4313878d111511c631483ab111d027e8128a7b110222748128a7b110222648128a7b07ca298c1e98a4714de417c15288d314ee40ec04f8a6b1f4228ac2ee8470813f17441f383e9136227c43dd88f9120a1ed453987af07ca22044b6906508e2027c2458f711de6189c8334471910241943da8a730f761ebc2b2872713e226c44b6803b1f5e132c2458f7114e23bcc23890678c523db2832c3a920c71e3c446503b910229a481d889c81f33edc07c8cf0a07722041e983e514c60d6444c89f312de1ebc3da8a730e761c2c3848213042a128c253903b00694186117822d04f60b2282fd02514f141760fc8bf6a0b7117c2948482a04b0a941be905114c23c341d38b1720ba0d0c55e88c7162a416c7218b02893b409424e505d94c2416c7718b02a0b7213458b5059892a131a82bc8e711d941562c58598a0a712348215051854a3fd47f98a5520a2231c5588f55200941467f98ff515ea) (ReplayFast.packedGroup 6 0xc1e89179231646362f489a6a31745144b3802300420474063805f12f6439c4c5897305ca0cdc3118ca7106e0c6a897c623194d439e02e805b05ee017c1e8918b1346000c003800521ce26dc331914512ce46348bc8973225e21744cf8993117622b489ec7eb227945e602f897b12e60174003800500060f4c1ea8947072645e445b518f8cc6461a8c6c5e3004600840d080e3023944be4b982e500be25ec19b8003000a001c8a2896721ce26dc81883b10bc6008c010912ea317017c4bd8003000a001c1d8914512ce439c4db85e312e60b9419b8023004221641ee831b018e44ba8c4c2b50ee5461e2f185c0a30b245c100518384da1de28b8c2bf08312d861368b60a1cf017c4bd83b122e6001c0028003228a259c2d185ef22e20dcc4a6897305ca0cdc42690e6a25f44bc08e51818c3636da8bfc3b1084545f61398398a2f7199c45f88ac8923194c24885aaa2f30ae404287e704e545de3d98db2a2eb25cc42f85a305ca017c4bd8337000e001400180c701ea060c18d818907aa0e544a35173800e001400189a6a26b009c0108751226945c6011802100060484092817d01e945be44e8bf111fd45b61e88394a2d721e46535151876232928a2c05f12f60ec44b982e5066e32927fbc007000a000c3a6873b221d331e2f085c091bf1904876405fa2a200140018007133e213c4ac88df134621d44b98cc712ce0dc402f897f1fee25ac8b480151ac2188c4c591118bde45127fbc47305ca25844ad8017067207443928b991a3a349c36086bf016e02bc7fb405f86e2001c00280030be24514896801500be24d4888512d918e1d344394cc792e600140018007133e213c4ac88df134645ac4c98cc717362532663c33b10ea0b9442c8021000e0014001802506de1cf412a912d03e200543c3888b0c46262c46488730bc2331c4c1516b926a266c5cd896b06de45a63a7912c973702d45cd5167842e1c2a8b2c2170e211f163e288f4a2c721641f6831b02ee2272831c3b720c5033642c83ed019a0c6a8b0c7450dd5456e31f887f113a18041e981270729452e1f282ed21c145161b889cea22b001c00280030bc217bc2f58983222a255a844c62b1115273e01180212111265e2f7908891bf25cc00380050006273c46f914507ee0ffc20080850cea19c44a289830b22217c002897710f60bb479b8997133e21347b3898ea28b000c0028007139e456c4574ffb99760e5246fc9cf11bd249e21886b28c87190c7fd48df800a000c003915b11590eee46f89270775273e4b98007000a000c8a2914b139e269a8aec1410c261dbc1cd49cf8802001c0028003117a22c431d86690cee062c0c0898b130645744e78956a2bf1c8c67c515d804600841b8811aa2a702d4850514ba28a452c200915ca2a3455c4c7514b800e001400186730cee454a8a2c97322960ae41ff87ed0fd2265c8a2887722a225cc00380050006383c4aa5145a2ba001c00280030b1616248a2515d800e001400188b122b722f44d3514b92e6017400280850fba156c2aa87eb0fce09cc8a58007000a000c4aa899722a2456636188771be5455e426899ea2a3001c002800305da45441fb8946a29b21dc425514b932e001c0028003002a452c461914d1b05452e02d8003229545561fb88b0a2a725142c88982a29722c48a583f702894546003800500060bb4172894712de453e1de8392a29b001c00280030c2a182c77a514b800e001400186130b1625128a4c2b305bd3a2644083e91d11147e28e851f1a01451e2f385c0a28b26dc336894497d7194c5f55143859e0b02841c1ab0d661ad42f69082a2831974458513f8c7a34ea89ec7ed010944ee10483f9066144e613687729b2f22046cb51378f9e3fb26c7c1d11b1d44b60108025225944d62bf84f6a26719a40425131a01226da897c191084944b616d8258a257185444751298fbe1f740424e0186823802893c7090e1e1f6c10b511990ba0c625e6c859179941a60e8896112b6005c83491191731449635f86c111b1448e02e8021004a095412c82af05c144860fc885d0df1447e003800500061cd43a789551a92253288ec8751ac1402601180212011443e8878014a2370ec418051198d7e1b045a25117876234ba88ac97f222711cc81250f18e8243c44c74b57858a2d5a888c73b1325443e49a8954a1bb125436190dca21b1624885c5cf16a944260e88723216d40ce092812102fa06c202fc0270042017c279903309ed441e3858711220b1cec2595103917a26ca880c1930d1943fe1fb90fd917a22c287dc71721f31aec597c495165d43de3d78cb0a1eb061430950f38f0e0052878c007000a000c3a78d2f129943be23a846d168943b62e590eb8b122d52874c0230042067c070811aa1cf34bc4c750e5830a1042871c33f21c3217c5b750df830206c286ec7b1165d436e3c983b3112943663cf879d00cd435e03180610f55435642d85b0a19b216c86650d38e9a13da868c4951db5433e24b8499164d433624a90cb8e3e1bea812c5890b9e4092864c57f09e9431e22e84baa18b15fc35c50c387620bfa860c159073142fe1ca8289073542f60bd86b0a1770e541cc82b71d2942e61d8834303a242da2c9c7231e2d0f6e18d859307b623d2835c88d11160ed41d9851f20d542de36a90b5908e0bfa859c181035942c62038392a15f)) (q (ReplayFast.packedGroup 6 0xc89488730bca47324bbc05f0046016c4d183fd065a25fc001899f0ea6468c7388e4f2399016e0118007000a000c02d89a722ae263c00380050006471c8b4910e80bb24d400a405b90ea455c4c7897f0046009402f805d000e0014001894d12ee00543c389351326267c4278ff712b23b8c4a383f118360cac10a82df00b62324679898a92ef001c002800312ee2532888d111043125de0129157131e447c4bb8ee3226744cc4cf511f92fe008c02f8c1b018e267c89685eb0bca262c7ea898292ff001c002800312fe269a888c2bd231141a62c891d092ff44444bf8023004a00140018007109e25648eb894d22ae263c2398713000e0014001911f1a3a349c00a80b7015e1e2c8344d1d83a234744238b98a22325fc0119157131e001c0028003133e213c4ac91a5118e21cc23991db131644442f0895717c2260a8edd157131e008c2398003000a001c8eb894d004a188c2cc9157131e00140018007109e256442485891f3626dc0428966a34b000c00280070046455c4c7884f12b2475c4a6802500be017400a91a513263b8c4a383f118360cac10a82df00b622f446489a31316476643a91a98c46358202dc05b000621cc228817d235146960038005000625348ab898f109e256402f86ed20123b8c49a894713460fc445791a50655475e8ab898f000e001400191c722d225546d6801488d311a435f86d692b7256c00b82eb05d22362011c007000a000c01189a6a3ab07c412a4829905209628e8c64b0b5d473e2bb882aa22b064c07f50318a8615aa4cdc8e30079008e011898b000a000c003884f12b225ec01290311346266c46290f1a1e200524cdc02512f6008c4c590311346455c4c78007000a000c4cd89630bd63fdc439499b804a25ec011898b2062268c0028003000e213c4ac9157131e44548ab898f08e600140018007109e256443990f1223e266a878c87522ae2cdc4c75031800a000c003884f12b20ec48ab898f11763e744bb82e710f6445443990f1166e00527cec05f080e22bc19588b1057a40c2011d157131e1a047ce8967010a008c2f8898312fe46ee23990338c46384a7ced1bb134600140018007109e256402f897b004a02d40c990331f3a0cb289ec6232279473678588b0a067017c1e984071d9e25da011c05b0046008481951bb800a000c003884f12b247244bd513da2a221247c950fd880e22ba853c3e111ed2f9e43f8be6a013455c4c788bd126a268a042d00900bd009619a9157131e017c00380050006267c4278959010a268c0128957068e0d144b589b3238e45a44aa80151c661ed40f890a7065622041f88946804b02144d1899f066a017c0038005000643f41e9802507e244444bb898b110230544db90098bd24022012c0050006001c19a884f12b2017c02d8023004225ec1a1896b23a2009287ec0050006001c19a884f12b2017c8ab898f065a0cac06380e503e2260c7ea898b222225ec1a1896b238e25548e68e330e9e266a042c0050006001c19a899f109e2564042897b06860d144b58967238e25548dd90fd227a1d4c4b151bb80be016c0118021081e0094194811b239e0482012c05d0042009412782550e9e46ea89ec05f065a031c07289830b1243a624a90d4810b0cd44cf805f07fa22f419680c7010a43a4072898323963edc42d8993227a22ba042c05f066a0ff4195832d117a00140018007109e256402d8957068e25ac10490fd047a11440be80f1035e021433a8ed30ab222ca894c05f21d20ff419688bd00ba21cc08588af08a244a48a451d38c4634028e8c329023604840bf91cf8bde06c28e6c58910aa009c0108007000a000c7ea85b11316122c24a89630bd613ca87ec0070006001419a805f1c62255419680c721fa260c8d1885b23963eda8d1c8b9234543f602f83350656082419680050006001c427895901ca03b44ab8085068a19d487e89b2a39718ec4584fd590ae3f528e4c6231b6d471e02f8021004a423639e908ca38b16242d851c38c1647062ad877082df1f9c33888b682db05b40b7889ca37f1c1c2e351bd8e220ca42e351bb85620b828dcc3a7111946de45b8811116146d61ab80e5183546ce07285e3180146c642a809ea35f0aec10c51ad858a1c7440051ab8bb642528d4c10b01e217840d751a78ef63b528d2c2bd0431468e45e9122a3430d5c0d58448a33f07c4199519d90f622328cdc219066545d6460917387fa22ba14ec2a7053945160de81b905fd0a7614e8422968b119c5a2405f800e001400189a700be44ce427896ea1cf162486850318cce44ca6bec61b1af931062c5861b0b3525ce17283371881017e02f82f721ce000c00380052062251c8b9919b228a259c011802112e60474435811a92e725cc4c182f700be017402d83d122e9466e02e805b036205fc0bd916ca33310241c9518d875a0bfc13dc27b084540c68738ff3131525ce8a28967000e0014001918d00be45144b390e712e6038c02d8021004640c28bcc87f0c7e2f92818c11d21be17024b9d1452332017c4bd897322f2268c1ee90e710b2016c0d8914512ce0b9419b8023004240c408e519992ce001c0028003231945e602f90e722f2000c00380050cda25144c5897b232f185c8b5519585ca464e19b8cd2a32309b41cd518b8a8a1bda8bcc05f21ce016c0d8914512ce0bdc02e8007000a) (ReplayFast.packedGroup 6 0x38e268dc00f02891a3e68d8d470d1d358e44e8b4d82ea16ba347cb4d13fe1a3c4648a229ab70ed4695c62d111d11be315846f0b312d365118d5b144e346c04a8091169a17bc358863b109e34aa6aec875113934ae43a805506be34aa02ac091011e015409281230142030a6adcd5b1176288a6adcd1b0d1e351e2f78a229a3f025404987d71a8d346e6b189eb012a02449178d1f144e288c5a686b52436346a68fd22f0d1e358c04a80930122215c43a8d1f143e374435a863b11321ebc4198a231ac627ac2e785eb0e821d3c39a8a03142627bc6fe8a169a3f288c3fd88751ac6215c917868f13d602540498091169a17ac35a863b12d2285c6e789ff1a3e0d946ae4d1f90ae16242e78d1f00ee01d40399019112e024c0488cfd06b205446ad84509b9f27ac42b8875140618ec4b48a1700ee01cc03a884f20320d1405a923113ee33f44f7895b1b9d48c619f82e516dd48be51188c913fe22ec513807300ea01dc68890191daa231450f87871b9d47fe05a83069b37033c32a85ae9ac70254048807500e601dc5038d9b1446178435886591416186c6e791ff1176289c43a8d62a45b21ec915c3a1111948a62a085470ffd2dbe1ee8b6ea44f144c305522584e21de258ec7331639242e4858196a447074480c427f84fe108a11fc333047e0cb2910c1430731487e2398a02a43b1e1c50f493b927615a290dc07500e601dc311861b141e197450552198c46328290bc61b111548563df8cb0a4271dec70352119c0e280a907c8551b2d48363c386d2a3af1c848eb520b87ba2282904c77b240f188c612520582861842901c6231b0535ae04a80930ef61e046b552019a9627ba8ffc5e10d1d47f607980a6a3f7399c10b51f989163ea28fbc1250246028407a51f589ea431c27b51f38f3a11f43b8855908c547c61f891f102aa2cea8f8c85100c20fc41a6830f06560e4c1ca81c302a607a41198448a3df0b6c41645a990be21242d451af865e46bc19651ed90aa36ca8f5c011018147a61378776a3cf0f0c1e2806696bb1da414a8b5d185d479620487e9116d0a7e14f9066a3c7222c447878d075623a28f0c36906d601128efc5f5008a13c28eec2bf083602043fa51db8baa32a28ebc77d193d474629c816500cd47360a98144a38f42d436b51a58e72468e105870a99ab1e4466a5157880220dc45788b10cee19cc3348a83150a2a1c42d861915161f843eb8a8d19422a3a89ac4a30e1d44ce33b9131880222c2891c7ed21e30ffc45750dd93ee002c004800d135d43662bf88cb0d71252e385894b0e1142ae25180369297128c10980368f2b014c4a58794a12f27ac005800d0012255a845c2e510be349283cc2e5066e0c62821c7b114e9115e22b90428007000c8555015800641e2804c00321153f9e00190d89fa3000c7e84fb180063ec279dc0031e753d1e0018f4680f7000c03d4f1180063c4279cc0031e7101e600180788067000c019407d800601f201ac00300693cc60018f30806f000c01b4ee980063ba23d3c0030f4d30be0018c2e9d37000c74d4b8580062e12033c00300cd2d6e0018b5a875b02d40c982e9075a04147f388e500813fde0b28159072d37562c88dd49f3b1c6c86e4ea390fe3a8a71fc15702892d0e1438270931f000c4c749cf82b6113a4d1c15f035d267e2a09096931f1ebc3da8ee912a906ee0dd8200931719541f088a093071904342497b88ea11b45a1496b8afe1cdc278496786aa0fc471843af800600d401982e505ce26bc6ca894685d3072c1748302810b0ff402fc3550661008e05a895a804317ac896401781da0cb2003c74f10e500161fe909c800744cc00b85c9000e00140018021066a267c02f8967075e008c4b1898b139e25ec1a1896b226a1d4c891405f80be173c4c1405f933e0cd42e48007000a000c0428957075e008c1a3834512c6262c4b58e3f1365008600380050006269c00b85c900be001c00280030046262c010896b238e0d744aa83af12c644d43a9801522464024439402380be001c00280030bb2172c4b389b706be0212010d157131e005c2e48007000a000c010802310e60ebc4b18ff713463b8c7ce8946875f172402f8007000a000c2ed85cd2262259a011c007000a000c46488bb118a25ec87889a28043455c4c781d1002e017c003800500060d7c1ac895712f6176c2e780b512c626dc01089550e320ebc80a401780be001c00280030046005c4b3835f134d25be3f29138802f017c0118007000a000c00b896f06a6269a8c4c7e1115d45a60c180f09a3b192c67d4961901e1ad2013c7232171009639c8c18802f008c02f8007000a000c00b89b306b2269a00bc0b522ae263c01283ad004a02d48b48027002e16724adc7251a39009e8ab898f03a221241814017804a02d48ab898f22d2074423a846d002e0c0a010c73b004e008425485e509e5005e4b080171092256c2cd862d11d145a64b58007000a000c02f802306ba269a1d7d157131e0eb45cb8307075e0c0a1d6c3ad03a60c1a894c66f0b81447e25a85c6a21f031c1994dfd8e3212546fe497f8afe434a1d7c3af12fd264e34f860e92ff455c4c78961002e148c236895b11d125de076833280b70ee405883068047008c0038005000625fc02d89a312ee269c002805f07fa0cac45e89930e76086415e88ae932722f402f83fd065a)))) (q (q (q (ReplayFast.packedGroup 6 0x173c6fe516985ce454a816c08920593e464c88f909ea30df47a84b3991022ce26cdc8571b3530e642c8c3899bf217c66f5151868a4542248c857092111c643d8470a0cb21ec83249cb8e32272a79bc55b1e6d33863618ce0a0171c6480551578d7a475a89dc7bf23d9443e3ed91a497cf215c5f3506990ae41a24cfc08d133d41ce43f90729b1722046c54e2d910238b284dc7e10e213f961aa913a9f630ad47f24fa38aa23e8a5a1c1c11685374e052909a9b4f216c5fc88371b4e1f9c2ad87dd160a22c458388bb24322bc26e8c46509d9369e42d884f14e6213457d8bf91aef20dc6a2c8af1a3f22f445c8d1f15692fe6427885b10be2fe45458a73081e10342038aa11a2235146bb8b07170e199c6d1cff315e135de42d8bf910be2a2c4278a7307fa2ad44268afb106e2cda6abc46500863546279854b09ed3516207840d1a22213c53983fd156a213457d88370fba347e59b8b069a2301540058009001a25525fcc84f109a217c41b8d111512298c5fc87eb0fda1f5c45390dd151e455c59b8a7e97f3213c42f8d1114c6213454483d30b46347c5fc8401081605fc0c6818914fe389c45688bb10ca218c5438ecf138e28b4054811e97f320f46648c0907fe1c2c53f873d07622fe45244d1f90be213454488371aa22a3c6a288ad1176347a6a2c85f106e199c68fd1a9150d34461e9840f07fa10342038d111aae347c6648d51109e21346a28a7714e229946b5c7872459355e02a840d081e1fac68a8009181221a4804832e9a8b21346648d511a8a295c54f8f7715fd35465c387350aae1c226a2c84d107235146a887090aae129c5c38a4f18e236ac52e4d5190721c4c39a873b14ba36ac5274d45876220f45fc4d1f909a20e45598d170fd6347c3848557094e2e1c6388aab1b562ae268fc7eb109a2acc41d88610e7622b4555866708e617345588d198c46166268bc0550016002400689b298b331646644d1580aa1fac5c88c090e1d344602a820d0e7a30645c8870e99fb02948b44cf9880e0e5419981831b4e03c2664c055001200340058ee8997b297c1068b08981301546044c7780163ec2509c3b1068a47fa02ac055197a284a62ac1c708ca1baa61ac3e517ed2fbe88785b097870ec45abc3371aa1289e0fc907894470ec46be4a1f83f21b0c8664a1b8c7e283e30c8684940f101c1954a0381ca0d4419749ff90ea30d24f5c87b11151a3e05a833b060116a61d08b56812b19145fa407787ba41e203ac5a916a901ce0f88bc280af1ed465840559446280c03b807500e6344480c809500ae27ac3478a0f00aa188c1b88d8513fd280e511805713d61a3c50785c90bd217c43118a071a32280a04ac0951446484451388b92439285e0e081e893f721ec8dc49f784de1dca4f9c20d01ca0cba4f7c2050655250600780c2812b484451387871ad6287a049c7d11182023e1fb88ae80af023c50f8057142e1aec9088a27144622e46b580930e261d3490f86d28127484451386cd012a024c41987d118ed023e02b8a170e2a40440e387870126023c03a807300ee381c50189ef1446213c43589412032096490049ef80ae285c38a87870d76381c50186d308ca404404a808f09ee288c4a0c07500e601dc3a9884f244627ba423c75309ed015e02b8a228123004c24340579a2a015c5018c5514463514503809113de33f44fb92472492034402c4091a422289c5118d1f143e368c1a381d10e4634fc42386d480b30b9418e405798aa1b346e89211144e015c02c84bd1aae374c50f8a23012227fc4f989ef0e7a1eb44a08a1b0d7a36aa4a0c07500ae01dc02c87e10ee61dc4385870908c2081c7f284b3128214540a18bee93e70d2401d8d168123288c6e98a1f1aae02446d189f28123486c4f79211144e22f4049809100ea01cc03b918908a2286c1b28cf9203127ce511921b13de48445138d7713ee492445e809301220fdc4fd887b199227cc1b28e5908a5486e3668093011e015c39e836f243648f412c4dd3a422289c68f8a229aaf484451387211446287c68fc8b91a3d31569088a2703e231545018d570e261c846e9870a9aaf07c491b870b1aae1cd45114d579aae287a0dcc6c103721b526abc68f141e3154501856503e248dc388848b0e161774265803b1aae288a91bd211144e3154501868f141e1ebc3eb87e1143e286c2b2877d0ffd3e6e00984b299930b9c7cd4c5583e233244fb8a232422289c62a8a1f1aee33f439d89ff13de1c2c16287230f5e1f8450d877d1001332666480d1246d492619d8d1113e5332692381f10d1e283c2ec8a231a8a1cec503870f0b123322923c85f246f281c6a28a2298ab1f5c62a521194461a3c5079211142e368c9035211a422215491b89ff00ea01cc03b8935143e231c923833506ca0d641b78371203227dc4f789eb05ca3e6a923c875012602447618450a42348dc4ff809501261ebc3da8a1f118e20c4419877b0e9a4842922c7350e11490e42b92418c823dea863d0d3218e13d291fc3b311d548f642781eca46f48dc511523b8d761be291cc1ef038944f61a2913ca46f1a3c507807500e601dc42791c92031368e3c38a1f0e6a368a7eac5cb1fa948d60df81e8a467216435d871916fd48be3d98e2ea437024c0478259037e095a7d1c461096923967d188e49c731dfc6854dcf87620b941804d47892a) (ReplayFast.packedGroup 6 0x28ac532833f07aa36f2946c8b70ee6062415b9282a5174a04945878714e22acc8b58ae2a51729dc944cab922d62ba26dcc7211b714a1e38b871515954a1653b8a731b5a29a2941c05500124022940c88b10f229b46c28aaea27b29cc5788ab5227a28f2821ca77208629ca93fcaf115de2bd435d87150ded49f6311861b15c149de02a90091e6249dc077527981be030c09252779aae40a293ac0550b82218445e884d109e49ac93886130c16060c05281590c2a3b3431c81450a7249e493b84f7094a128493a9008a4ef015445e884d109e49dc57d8aef15fe2b1470a8afd0ee247a48f28559001a254a93bd277160e49ee7038acaa4f30154780922323d247942ac800d1e6149de3c3927714e6361455a52778f0e36b45348d85155549d6018840924e709a41c95271a4da184c305815924df14c431c526d8a92149c2c24d998e2a12542398d98a4d70f34309860b02b249a629a8638a4cf08241955115816a0d1488a5265836206cc0ad80430241498e02a826d185d49860b083d0a4bf155c2a6855309da3b9c29b8770a4bb1624845525b86ba0e6c0e18218a4b31aec6765257881a494292ac67524a71f9c45652518fd222ba927c371089949362e58692a4970afc3f952478cea48de25285bea43b0cec87051ff8b9a16aa851c4bb1aef13cc27a852f090d326e45d91ff180931e664d8bf9107a21344278c791aee19d4851885d243a47fc45687e70fba156478085bf0bd2179491b8f01248e381c57f92499c2a2bf2923ca8114d228cc1fe9151155548de4268aef1c0e31fa90ec675109a213c45e88b9114e218c2df8551094a488c90e8e0714e22acc54491511f1a28ea911c77b0ee23c0290ecaab150229a48a88f8d1465428e63c8d770cea20e44268afb214622e44318b070b7e25ec2528ac6a147428c55a884f14e631e46bb8675107a22b42ac91510b7e17a451e50a380aa213457d8c791aee19d441c88bd214622b42f287dd158e25ec5834d7798f2326c6bb921d156a10041ff8d10a43b213464d8c791aee2bec4278a73107a20e41d8921d117222a4430886510c62c1c2e091510f0e44244bd8189147a29645638c091a22010c1588256a43b213c64d8c791aee29cc41b91ff225e2bc28ffc0550bc2198c2e088ad0b7e37460c48b889aef355c41e884f10ba298c6bb90dd057e102453e8dd1150e198c8f9c8bb115937464278ff314c535de20081890cee29fc2e085e923e5355e02a840f081a3024005800d00123cc4804886b065d31e602a8c9b17f22b5c42e8a83081e103463c800b001a00244db4c7999362fe456b885d15060ff4556884f14d6213456a883718f21f7459b8ada98f320f464d8bf9109e29ac56b885d15060ff45568407153235dc4268ad5107222b45c3886110c62b6c9238c7912f645449068abf1aae28d26bbc6671a8b3fcc5694c9b907221346a28c9b1a3e2b546e885570ab6153445788b910c2218c56d8c7912f635da6e8cd451936347c4268ad5107222c445b88bb1172218443187af0ab2153c8ff8ad315b6475c63c8d77957e37449064d1f8cea22c445b88630ab216fa64dc055109e213468f8d451aee22ec45e88b910c2219491b921d116e218c41c9223065a062c63b820f0412492464d8a6b14ee29c47c385bd0e2a25ec022920d14d211942794c9b909a491c7c3924b149a28c464d8ab2a49720dc59a52498ef64444780524795aa2b6c8288a50a4472174911523d8086096291bc85d0656488e5448a63150e2a3c53f921f8c461e1c6c2521d9aee218c4328861117222f442e883d1072213442787af114a3e1490c832b1512298c54790dd14fe1c543c3897b1a160acc8a88a81149228b490dc04304ad486615e8c76a42303b42e04f859f0a170407680e314c6480653f91f3a2a228b27c2ca8314d62ab419680e122a228d26bbc85d109a213c45788b11aee2b545418a6b23e60af463b818b1f0a0cb263bc05518ed47fe3c0878715b21f4456d51f3909e35dc535885d1506213456a832b1f0b0d741af8a51193628d26bbc8b110ba3e1445782bd0fbe2174426884f1aee2bfc53b8a8f06560d741af8a5d23db326c5204f8580aa19dc7a6800b0012437401a8033066535de3fd8c05115e217441b884d109e1fa415e8f0119e62a1c5778a6f06562cdc7c24d1f9a8a20dc4268ad71aee347c60288b115e219dc3118d110fd21f7c6d3cf011115347e4268afb109e29cc41b8d1e9aef213457d884f1aee29ca6a2c837109a213c42d8a7315f6351442f885b1516213c5398da7107a47b445891f3160e1f7c688818b065a0d7c1ac8a3d22a22ad28f9c83d10b6369c42f8a8b23da22c43d7884d15f61e1c8f98af10cd2344415e832b06ba0d6452c8e2f156947ce3c3883719e547b64278a73117a219455a832b065a454415e8a3d01c23442828c7871a95012617b80488137088404d45938efa164a0a8c89702a1404617b905099c321548dc4b6f867e2dba64ac75f1929337e19d8cde8fe31c5480847ef90aa338231ac7ef01061fc2319c63300c618d20cac68b032901261108048a3af1c8466251098686442204dc897013525ee3908daa803b00744bd50cf805e433a850c2e7214103e62e780f882a30bdc0a85051912e4142810c5d9204146e643e8d8c9f1700b47c54f2391023c8a8d2c50123e52dbe42b8b6e9bfb)) (q (ReplayFast.packedGroup 6 0x2134538878110ee27c44b691571b0633445348623207a29bc535885704fa226c67d88c90ca6299c835841f1009272e02a814302760504288850b0a264064033895904d64b543b982bf1e7e0dfe149839284fb213c4268a7119661d7c4e580550c2a441c427861b14da182c307884d14e21af43af88ad14f621d434092bf0b12226c1e9884b19a20e741bf8a65028204ec0a1839304fa4064286850300fa098c03349cb909e441c4568a7b14ea168c3d987bf14ee29cc39a87092596185430d8a6d0c1615442308517096615ec2f586ae82eb195444e81750b6909f6427884d14e229d43c08a6f220e22b453d92c10ca627c44d8829b0caa23d449c8b2512da272c53b87b322ae3094668862b0c5a159c475827d1009272e427884d14e229d488388ad14f64afc4e587130e9a1cd45348a73092a2e163df8c2293970154427884d14e229d43c086bd0536441c4568a7b2582194c4d889f10caa2c943258a6d10ea4afc2c4896d25a21c2c539913b1096309466886150c5618b41ce837f0c1e23ac53289cb07660e4c09d8a4714ce2e148f752d1909e21345388a750f02020c15788331cfa15fc28b8a6908c21c247038a72a583020c4279107115a29ec43a92bf258229b496886150c164b5c53a889919f61efc53b8a730e6a1c243858461055e39f428b52d7909e441c4568a7b10ea4afc44e83d3259d4b5602a85130a1604ec0a1806716ba01ea968c84f257e47fc9658a75259f0154427926314ca362c81f8a6314ce0d6419582b5055e112c228815d16b54b2e42792c9909a32cc53852c1a3fe213c30d884d14e230946598d7d0ef61e1c53a839d14ee498c3b98a65055a2f744168a6710d2112a8ffc87512e1441e42792c1220e29ec45d86670cd21974457901914da10241ff861b14ca2f7453351078c76213c4268a71220e29cc49a8a7723fe1d344df8a68a3ff18ec9608857109e441c539884d14e224d453b88c5259647fc967882b0ef64b249689018a593196c96452d1909e1dec32f92c8a59f213c4268a71126a29dc16982b114ce4b3c415877b25a2498c969d22d14c94b4642788751b1a29d2967c84f109a29c449a8a7705a2291c15782ad056221a4410832b0ee6298c53a92cd8f7e48ca8ffc58910661d348ff52cb8b1215fc8ffca690b9a32a2883c857258218ec4278589220e231439a870b0e12122c2ab92cb0cbe406415788330afe47fc53452cb909e225c2d1884d14e229b433f861b031a061c9658cb314e94b2e30d8c251afa1dec1ce882d0ee60e541428fb0a20f213c42b92c10b4621345388a770f0e4b1c53a9107259329b48fec61b1849441e43a884f0cb6197c80c884d14e229dc3c3888d073a4b243bc87730c12142c28983990f5a29940308295052248b453392cb12b2441c464884f1812085422781ab018a47f2965c21103894b2642782b504da0adc156870b14ca2184434922d0896299a963c63b19f54b0631d884f0f5e4b049638a7b10ae4b0a963c55b0cd21fb480c52c18ab618ec42792c714f619a432e92c1203229b453b87e90c364a9a963c84f14e6216c962c7af258721d444c52c18ab619a43ef9018a57f213c42b8a7b17f222ba95cca6d0c36340295bc85f0b554ad628984b298bb0dc462e4f67909a213c53892b314d2173443a88570f5e3d9c95d92b50abe206c95c884d109e29c49598a6908e61f6c80c81a308a20dc41b78a2b148e1c947d752b580aa215c427884d14e24acc53484730b9a4adc43385ef10d6011c95f81a3256a1ad295fca6925761ebc80c92190fb60acc12b8a7318de4af624a8c22a5771ebc3ec92b9a56229ca95bc4730b9a1abc95ac6151a014ace02a874d0afe17ac89686af06e20dbc02292ada1a613d422e8c7c9ecf213c4268a71057e4ab480c83fb07ea298c53282ed109e16244268a711ece29d43e78d2514e53d9e427884d1ece29c2956c7af0fb2153c53992ad14d24ac624a92af8e2e308a956c5eb225a10c435b52ab8e9a17ac27652a9857e213c4268a71186e1f5c3ee8ddd14ea406443b840b081e29945918a62a54f360c53a52a594ca0bb453152a38a56145a950ce5f14d94a7e5998d56a53b172c31e8684a537213c20e870b094e12a415d8c7714d606240bf840b081e271c054811f251d4a6642785890b1629ac53685e50cda355a94bcab125232ae48d48ab2a51b2a9454f8a4b20a22a8293fca9f03a2292a93bc189082149d6309860b02b2051272dc3cd24da13b423084ba9aaf213442785bf0b824a4c430929124d649c493a85511f46118427b8e5b116e06246048d5725060adc158927701be010c79881c503de019414a928d0a2d49de02a85bf08c215442e0929310ca2184426884f24ee01146e9800f04a2183c0f6852b1ddf018431c4d7194ee299c5378a7114ca0e843c386231ae1396e02a884d0b7e1704949929124d6218493892751f4613dc01c84610aa2219445e80c70916168c63c884f0f5e229c94b807f01da038c0c187f3008a183c285876f0c2a18e41cd806105c2396c93f8eef14ed49fe4268d731f0b2a943c38a9e9cb749fc72d8a6714c628ac2ec8193067e040a72dcde91f0a396c4fd8a949cb70ec419b8e5b16ad4a5e94187e90572145c03180650a560f443078393252b02940a2529380aa22c46e888aca52349f4426884f117a4a2a947ca6714c6) (ReplayFast.packedGroup 6 0x473490c817b0d6a218c35852dd909e188c537841f117622b497288b09de31fec778884f04fa29d4426887b10ea21e45328a7b14da4b74205840920321f9c59f85110ee214e477352dd909e21e4536887514f621ec532841f04fa29d44268a71116e45740b792bb20313bc6427884d1de14b3e464887306b20dc453180d114550c861f282ed06414b0606d8078a39b183c2c191070e1212cc2f08c010d62060c05291cca20f219c43086ae9b57160c3574d71883e213c13e8a750c2a186c8358a6d0c1e144c0c1813f082a01e220fc84f04fa29d44268a71258235c42ad92bb220e40645378dab14ee1e1c612841f14f54b2e1ac925e9b57213c6b8827d14ea1ebc31d87d10f9e29ec53988751b554aee3f287e90faa29cc53d929b926a29da92fc18b031a0cb26d5c855113135c6427827d14ea2134538925f0ef61e1c3b88773257629dc2a98dab2032062c94d8d7114c60cb4434835906ba20b4950c28505b935c64278d7114f618ec95092c99b162992950c84f04fa29d492f877b0ee2154c6d59019030e4aec6b88a7b10ea4b047fd529b909e09f453a925f0ef61dc42a98dab2032062c4268a710f0e29dc95d8d7114f621d431d8865118e0cb45338be514c536ae427884d04fa29d492f877b0ee6270c538878714ee35c46d582b5055a09b4532929b013e1d3c416886504a14a6e427884d14e2497c3c38a770ef64aec6b88a7b1b5618ec13e8a75118a4b3a940c0550d3206a474d8830a4bf213c6b88a7b10ea4b0444551df8412322a6b8d2c1109e09f453a8d71117222bc0c692a114d24aec3bd879924be477c94090191bea27ac5325281909e4b04338928081f303e434351df80aa1d340c688b92536213c13e8a75109a0fdc1ff90190aae153475b8f37085e0b6c0098873090e17c48ef52bb831a213c13e8a750ee21dcc2a982b720314a864278d71117222bc72d8a73031a18ec13e8a75109a29c44df8a6b0cea406415b9299a4261dca72dc73525b535c6427929b14de4b0431d8a771ae234f45344d71909e4a6c537884d14e229dc3c38e5b031a35c433892a09ae3213c426901908120ffc6b8528b90d6095a92fd2c1109e19b46bc8a6c9cb7213c426929b258222bc45e886110c64aec94c8e5b0cda4a2a72dc84d109e29cc13e8a7524be29bc31d8a6b1cb6172c3b88ee70a6614dc276848b1a194aee42788af10c24a6c5378dab0c7640f43848a6b09164aa62c485cb0b5536ae960884f109a29c441b8dab255229ec45788b91ac229da954c83b2582213c4268a7110aa215c5398a6b207a29a423992a914ee4b748838a6f0bae1662954c83925bd36ae41c884f109a29c49548a7b10aa215c5398a6b25b640f4389873514d236ac53b52a99072213c4268a7118f24b6c39a873b14ee25ec534441f8ce64a8213ec84f04fa4b04964427d909e107c53b827d11722e1c45887d70fba1f7c63c9019255206240c285890b1629ac53685c10b8e184c7b3c5e51f4509f6427884d14e229ec13e92f314dd09f6427841f14ee4bac13e4bc9918a2f2213ec84f109a29c43c086bd14d211cc13e8de314e509f64278a6925ea29bc427841f14ee23144268a7125ce4b2c53d92f714d6215c13e8f6725761ebc533901925f229b497d81411b2e299297dd2e90c1d4be630d8cb2a5ef213c20f8a77118a1cd44268a7125ce4b2c62285e1203217040be92e90d654bd6427884d14e229ec979c781240d4bc61038254a5df03a409f80a6a5cf213c53d884d14e21e0497392eda40e29ba973d2cb109e29ec20f8a77109a29c497387af0fb629cc42a92ed14d24abc24584951da629aa976c84f083e29dc975c8c525962134538857f0bd61abc974c61519654b9e427841f14ee23149658a7b109a29c43af92dd04fa29ac2f085bf09164b9c53987bf255e29a42bf86af0e9a20cc41582cd190d4b9e427841f14ee213453887810d7a443c7f68a4714d248fe23992e0a20f213c883923f14d6198480c52e18e4a1b4a96ec84f10aa21645398a630e6a4b6610a870aa5974b0496552d187ca228a960c84f0c464b6291fc84f220e1994535441f8ebe213c3fd841f247e156c96086350fea4b7403f82bd25c21c3c53484a914d6441c33e52c1a47e213c94d92d114dd48fe20f884f109a29c4960923f117622c465992e5857e213c30a861b20d629b42aa860f030a406291fc84d109e29c491f915714d148fe4278a7b0ebe107c3fd863525821ebc43b89f112da213453889b10bd62ccc535885725ca156425187f505364b2c30a862b0c5a41ac28b85271136226435781790ca623246688b25247e299a972c75f083e1fec31a873b0e1e0af43fa855520d6360a960c84d109e4b04538529f8bca4a7a968c84f109a4afc538441f909a213c538841f14e624d453d92e525a222b2972c41f109e21345388a73126a29ec960929b909e326c8838a6a883f213c20f929b14f54b8e2e59242a5c32134427915714e14b7e390920ca5bb21344278a710d7a4b7296cca6f0c36441c536865914d54a6e94d884d109e29c435e92d9115e4b6c96ec7130e7636ac53452db831a1c2c384855718114b66426884f14e24b4645d92c194de4afe3118cb2a537213c4268a710d7a107c53d88ad116e22ec45e886110ca218c5378a670e1225ec94d8a68a0d7213c30a861b0c1629b220fc84f0f66))) (q (q (ReplayFast.packedGroup 6 0x3a6c1f387351f52152c20f84610a2a407c3078135027240646468958a03f213c6b88a7704fa29d43bd841f186e4a3c53d49cb80aa213c6b88a7707ce1cd413e8a751f52152c3e7870b083e1dc43b9882d08c2149c15a81c3050a3ec428a901900f2019c4e5860f0006058c1ca8bc98312029a5d4c84f1ae229dc1f3873504fa29d43e78ba914d631147f68bc90bc2218c80f884f1ae229dc13e8a75083e30dc53d8ba914d62f242f0920914dd2f2602a8bc9109e2ea45358d7114ee09f453a83e70f9e1cd47d484af083e30dc53d85c101da03a40c48a631e623d1c9644bc987ce213c6b88a770e6a2ea45358c4504fa29d43e7870b083e30dc53d8c092032498c10a8a651b16298a5d4c84f1ae229dc1f3873504fa29d47d487cf083e2ea42e485cf0b9617345158a6f14d2231496b84a70afe40640d086b69753213c13e8a75083e35c453b8c3714f6215c2c483e70e6a2ea47d443e7909e09f453a841f1ae229dc61b8a7b10ea27c44d88a73179229ac1f386230c82172c4df8c1519623fe43e589830c86238449e851f0ad13df67be883287cf01545e4884f1ae229dc20f827d14ea21345388a6f118a0f9c534874d0bd615fc43986af0d6e057c74d882b106a4aec3e9901903423bc68638cff80aa092c02243e7909e29bc539884d14e23bc481e901902d2381c4278bc914d617344268a7108e61dec67f83e7257133fe4278bc914d629cc24a884d14e21c5c13e8a75083e35c453b8c3714f6215435d8cfe87cf21344278a710f261e44539827d14ea107c6b88a77186e29ec43a8bc914d621547fc89f112da26c468086150c5a183c47489cb11ea29941f38c0aa07b213c5e48a6b14e609f453a841f1ae229dc61b8a7b109a29c43e989bf1c0e192c3bd8ebb14d93fbe20f884f04fa29d430d906b0a2229b2778c84f14e609f453a841f1ae229dc61b8a7b10ea2f245358ff9118a27c44268a7113620a6c3ea92d70c96195447a929900aa213c536827d14ea35c453b87d514e627c44b6884d14e20984703877b0f221e4c3b888e90a16052c0334bc9909e09f453a841f1ae229dc61b8a7b14e63bc42f285c10b7e12947f78bc9239a40625e4c0550bca213c6b88a770e9a107c2df84a509423fbc81e827d14ea1f543b987790f361e6428a8bc914ca272c00183989793213c13e8a750bca35c453b874d083e16fc25284a11fde40f43ea87790ee61e6428a8c3714f621545e492cf8c1e4a3e30a8c2497930154427841f1ae229dc13e8a75186e17943ea87731d361de42df84a509421e6428a8bc90f36170442680a51ba63cc410781c503de0d74896922d14cd2f26427928f0c1e39b40a990831792027a947c63102be058c04f908386e63a9a81ec41f109e09f453a8d7114ee30dc53d8855109a270c81e92cf203209b415a82ad14ca420c3b6882d10ca231494752cf883e1704427827d14ea35c453b8c3714f647360c18c250c2a186c3078a6ca107213c13e8a75083e35c453b8c37203629ea81ec41f109e09f453a8d7114ee30dc53d876f203741ac6124fef883e17942df84a1094a1704427827d14ea35c453b8c3714f62134538877b1fde1dc43bb87af2576406407680e914c63cc413791cc9fdf1dec20f85e50b7e1284252884f1ae229dc3a6827d14ea30dc53d8855109a40f43b98fef1386406c8968873118a29bc841901904da0ad41568a65251f094404f5083909e107c2e0827d14ea03b40748f3104de4a3a81ec41f0bca16fc25285c1109e09f453a8d7114ee30dc53d884d14e21ebc95d92cea037107c2f285bf094212942e0884f04fa29d407180df203209ac7984fef80aa213c13e8a750ef61dcc20f85e50b7e128425285c11ae229dc3a68c3714f6215443a833510ca20ac416857b055a0a1428a8067203204d407681890006298c1ca8a6507ca406a778c055109e29cc6b88a77083e21345388a690e2e3bc43bd9083207a219c431886b0bd2011c7f78fa30b8e4b4c96ec82b203b152480e52d3909e2134538827d14ea107c6b88a77186e29ec3d792bb0fa64b3e3b7901901da060c0c48a63073647366dd8a649fdf213c13e8a75083e35c453b8c3714f621544268a710d761dc43bb87af25761f4c4e190190dee48ec24581f10b8e09540768fef148d40f64278a6914e62134538871704fa29d420f8d7114ee30dc53d88550d7640f2841c84f14e621345388a690e2e09f453a841f1ae229dc61b8a7b10aa1aec2f0903d8b7e122c7d18cff99fe1dc2778c84f14e621347788a709ae3107c427884d14e21fec3c3908314d635c4539893514f6326c94f8ef19c0e29a26b8d03d1ae23bc281ed03d109e420c53587fb083e21345388a73126a29ec64d88ad10c6355a81ec84f210629ac3fd841f04fa29d481e8ef10c2a186c83591cd14da272c30751cd883e213c13e8a750c2a188c30d906b14de29b4288850b0a264732841c84f109a29c43fd841f04fa29d42d185891de21854311861b20d629bc53685110a16144c30789cb25ba29ec49a885714e64b7c39d85eb1ae21c2424592d314ce232496790831456173c2d852d3909e213453887871de2107c30a861b14da09f453a906b0c1e272c9694d71909e4b7453d841f20d6186c536827d14ea185430789cb14ca14444268a710f5e4aec97290191ae236ec53152df8c1e12cc2c191070e1e) (ReplayFast.packedGroup 6 0x502e541885b15154ffe37093fea81312546aa540794ee480c53a5405966a500e445862315615006548885f15b94ffe33893fd879a182a9fdc52f09014fe609d81610731017602e8952a7ef14d423153f580ce142c79c53f38ee61e6474d91e7251d4fc60c4818307354fbe15d8418a7db060c05280f48643216419053eb8c362b929f4c06300ca0f3a116c1d1068608b29f3c8cb1ae14f960f28361061d4f8e0fb87c30df14df6005937c92cb232c4b253e18a5e14d435c53df859e4f761fc8450a7b70b6c39c8256a7b31f4c3ea9282a7af34042cc858b15a14f5623c84f127a7149c23153d183b24bc262dc57f18b54f3e3bf9216a79b02a4092538d840e4e329e5c7090e221ccc10b40e981d2171a9e4c1e1061d4f1e2df85c10962038c94153c58f0e397a9e1c7330e153da60948f68a783198c456534f89524d3a9dfc3cd09e14eee33b93baa77b20ec68353bb8cea31da6edc8391bb54ee62078669116d0a260c3839b1d3a0a241395393842a0ccc9c985bd1e794ede1948710a76b03942f185c5180a22b42078b88a76720dc65353b181ca4ebe1ab8330a75b20dc5d9c3b117654eae023824ea7531034207800ca7430d6c9d053a7859e093a9d2cecf14794c7e3f5931ea74708345d253a1881e4e7e0708330a73b144c3b8539b8efe27ea9ccc0b521422a529cbc4af006d4e560768f4ca72725dc19992d31e9a4e240194977881e25da9c8c4b11c32100c2028cc8a71f4864387538d8e661c3a9c5c0ed07f60cca9b9c4b107f60fe49b95389895e1c429c3c3f107294e1610683550e724e120b5c16b02014e166e88cb4a70700ec0805381856220c29bfc77d1c5d4df6004800d13494dee2ad818d057e002a9bcc0eb0b8d4dde1fd8c09069a0fe49bad283065d4dce0059364a6e31f943f19282a6df1f643ed9282a6db20cc415829105b946fe33b80ed237d4dae3eb88c111654da628992f6a6cf0d3c7185365895e12c40048036a6c70034004800b136d4d8610a8fd10b8d1406280855d0a5e118a9afc25704aa0a34170535d8fce22da9adc34f24cd4d66031815b26af160c3585355a4fa223a9a9c70b042a31629a8cbdd15314d3e39f870ca69b0e8473f534b8a9612ca9a4c2dd1c354d1e10a840d06553d363f587ed25051aae7a685c68be73c14090811b0d5617ca9a2c407116d4b9632f92e4a6870b4441753418b12215c425533f855e0b7a99ec36f0896113416a815f00cd1f163e387c4a0db147c836533b86ae306a99ccdf5115e1f749414825904a207414c518d87920f1c03348f38c1e182c09d850b00cd088e1d8829d08460bfc8c68223040223cc0ea46f590ea0f7442c86f511354cde1af835d008942ce35c90b30d5d4a7630b929c9ee71c2c7b9870e84d709ac00553358fda22ba999c213040a1d6a998c8230d654cbe1e083bf00cd4cb63988c5889f713ec47b532b876239fa140c3f1065509fe141827e84f70a0413d532984c60e4a993c7d30faa00225aec5fb1df62eca02ac05516b9474602a91d0a3c301548f0400380aa000a80ac0552029402602a90089fcf01547f34fe380aa3f8a7e8c0551fa13cee02a8f3a9e8f01547a34f3980aa3ce2005c0550015002602a8008801b01540064f4d80aa3d323d3c0550f4d386602a8e18985f01546174e9b80aa3a6a641c0551905322602a8c88972301545c8404580aa0112023c055008d2e2602a8b8880cf01540334b5b80aa2d6a992c19d14f22144580532380aa0e4c1ca82670276019a990c7370fb24c7e253870ca63b015463b8009001a002c01b870c9a071af4681531b852607b206bc055001a035a6f2c0550ce219cc6f253198f02381a98bc8af24320cca98acb1507ba2ae2079c5bd01e54c4e35986b70a62160a8f3c05523cd4c4614b8295061d4c3e02a873b09e213b42f88044a61b188c44749618b7e171c2f380ee901b20344b0501380aa00348094dd180aa0cbc3878dd10e154c2e4288b1aa6131dfc91653078aaa184c5da860b260b056495c530388120e4c15c88b69d3b063474e5301857a085a97fc011001e121c03281eca5fb215445052fb90ea21e457652f990ea2c5297bc7770ee20ae413852f580aa002c004800d128d4bb615b8270a19707e4865400786de231c00352eb8aa2118428a52e78c62183a972c0550a16019c96fc631026a183a96bc73d0e152e9639f8ba4a5a703ac19952cf83b63cfa964c07f010612cc00880f0a5771fb445b52b983064a5294cc72d0e154a3e09d8398a39b099c3b950c7833a29e2835c661246d40f63df8a74a03f1d4490d501b830a183a6fdc8cb23dd24463bd922c91e723cc4884d7183561ada5d4c4b12379272e3ee88ac883f1d4441a43e78c96228a13ec7251bf506764278d7114ee0f9c39a827d14ea1f3c3858fa9083e30dc53d8ba9033a218c4628a6f0c8229ac62284af0b82272c3bd8773056a070c80c8fef81d201e24e5c84f1ae229dc13e8a75083e30dc53d819d118a4bb20cec84f1ae229dc1f3873504fa29d43e7870b083e30dc53d89cb105620cc3bd82af033a40647f78c24833b01544278d7114ee09f453a83e70f9e1cd44e5882b1d361dec5d4841f186e29ec0ce8a6d026a4b3a0cec64b0c7e29ac53785e1033a1ada4e5c84f1ae229dc13e8a75083e30dc53d89cb0ef6406c02a884f04fa29d46b88a770f32)) (q (ReplayFast.packedGroup 6 0x52faa7ec2bf0ee13bae3708eeaa9f71efc71c54f990ba521aa6bcb7529ae182aa7bc0090aa64812111d14504454e6e553939b161d53d65888acf162a2c2c70a8af8a9e7171c2df85e91ba5537e5548a7b29be27eaa70d4e1161d53c69bd8b16a9df1fd46645479954e2c5ca3c8a5e9fe33fc453d49278866249aa76c52908be12029cdcb13273629e2a75d2b90c1953a657a8af115e62a1ca438a54a9cf2a9c53c82e70709539654c815114d5538e56785cd15bd53865668af71612385458954df96221dfc58a54dda1a228baa6dcaad15562ad47ce8ab8a9b3020c20854d79bae117c03e54d5a4fe299281ed03d14e5534e5818adf159e4af458554d1868e3b8aa67c66b001a53360048f30a99712ac01b54c388ba12caa5ac0a501e151d69168abaa89f2a9c4fd8a78a8973e7456a4027804e2a52a06c1eb05314a367988f109dd7513c77583cd28e2304c1e984650e2652d4a61944b27fa18eca069475001a19ac94651658e7a4592a3ac63b08ca1c4ca3a8484a98f002400a540da96a530c9fe863b284e0f34a3883d308ca1c4ca63800d0cd6196ca068f1ca993175c56954c7879a121439d8753298b18440a18869006646baa25cc13289e530ca5a83cd28e21194389874d0e9e1cd4242800d0c1619aca2554c3a96a0f34a3883d3284e4ff47b194c18012035aa5ac3cd28e211943898b3d001a00244c389530f023c62a43c1f9169d513e77583cd07a60afc15d84090806513c305548595220cdc55d544f89a61194389944f296a1ceca43544fa84e18ec3889493294d4a3671494849dd74a341e6947107a63ccca60944f293a3bac305866b0cb63d8c3a6873b0ea65084427946ca9830f3459e94bf8c223bae00680091dd6121aa06c89d10ae5032a5ecb0316222b3c8ab8b14a9770b9c9a04f638c7619ac7b154b9a972220443e8aa2a9732aa44428b109ec73d8ca57d4bb162d4e965848855162d4a3603f83cd0c225274305863b07a6119438994af251a4e941fc94b928eb1ceca3a54b985760afca5c546b814651aa9d2c3cd0c22182c946807f293a139c31d82bb057e134c1e984650e2652e439d87531e3a4e9432c94211e6622729d2c41300fe020c1e9867d109e170c072946d10aa4e92a5dc85715b952e626994b787a652d6388943ca51b01fca4e865d282e1cec3a9928ca9672b54a58d0e114754a36780819d13f64a32a57c07f293a0ac415f949b10621cdc3a694aea95b0294a568dd2a95f0f4c454943ca95b51ac09254ab959e2c2c4df8adea9530e74a5254a7913a5282a52cf011119528e41e885514b22bec5398c99147952865818acf16163c94703549f926a2c4aa4ec48509120044775549b89c614bc24454998a5e20c2269c4d308ba1212a4bcab3076229c2a4acb0314f629845858f251a95524ea3b8a9310ba2c2aa48c1dd0531523e2db84b2a8a30b14559537b90b22a42609cc13002651449bd86e5291252340058141031a18346eb850b04de12043b987310e861fdaa46c2bb291709a40e254898812102c005537ba8a2304c00983d308ca1c4c1e6848523d2134c305818d26f6002c20484031e7a521e31d9475a90a509ca3a5485a84e227478e548395ba2a448868a42a9030f4ca1e547f95f644ec57e547d960e164c58254518dc25142a3dc2bf056e1dcaa3cc09b14f151460098487079a018ca285475a8ea51de42a8859151551d641e883b16162c447078a92a8773774a1d5473919620c2a1ed43d162d50ee36b942128762c0aa28d45128e306340c2860ca8a3003ca28546f881e1034005546d813e2aa454f8aa1126a2a92a35c155028951a6a1087130e92027c54b8aa915322a84a208aa2a8cf518453b5465959a2b742e88af6a8c70b9c5d1546194e629ac53a8f9d14d1304e3708c12a8bf1ec471c545d8242048c0ad80c2a74b2bc45508ab5274a29caa29d45315b9516e5528ab914ee2bd47678a40a8b3162456d54578b122a62a2ac4e709a616faa29c85b1611304e6098081079a003c009848700c651460a28610a89f0f34308544d96223254581544b909e512678e9447a88651166ee943ea8872bf456a8afb158a510624a87eea87f1b5c64a8a7503a2296aa10d42128522b7aa1ecb0f22762c22a1dc89b201f403c58752fd95fa1efc57d4c139826004c97e94398e9a1d0424252fd8dc2304c00983cd090a1cdc97e543799b22c2297ed1e90c1618ec33883d3162e2c2497e87bf161d50d616e88d1106141eea138b851e3a50a483d4b85962a2c1c5868aff15b64ffca148b84a86750c449a941ba8362b52a18caf10c822b5aa17ca6116062c2ca16d05114f5504e58a8adb0c822bd2609d413109a304aa15c49515b14ffe58384951595304ea0993ff0026119424383cd090a14bc269873b1826507aa14c8551c4937766ee8afd0d862bea609c65b0cd647a4609542595f2172c56f4c138c760f4ca138c13284a41eca11d42315bd509e43a887716215096a10940ca8271b84a095417a82e2c4aa11d03315f1508642d8e24a83f47a431a855ca83b2b743208af6a8274ffc1e69412a83719045775413a3d2182c32d9412a833188c5774c13962a4be46098adaa8273c04a09941795ee50563118d83161d504e58a920715e9503ea0794118b96173c51c540f95a6176451a540d95a62b6c9018ad8a817502c42f885d15ad) (q (ReplayFast.packedGroup 6 0x382e447888b1c161dfc5528bdd157157866cb8abaabbf19643054fc5910240fc7e28898abbb2aa45888b0b15263f6caba55db904e1142aecca9707ae2aaaaebcaa714be50f40248a78ab8731dc94183309e473c8cae18aa2a8ab1964a2a55d583524ae430755d3954a054453b55d19546054453a55cf814a00ca7eccfd9155157363118a9cab972a841eb8ab4ab8f062cae355c9a83a2c5aae3c1830c1957161ce8e7eab43568444c55c399f62a92ae0cdbb1521470e28891c284c30984adfc2cb053156f613581c4ab7700cc01a805ea38314448e04fc59f8a2ae2adccd1725ea40fc9be53ab86aa00241048fe5059e03749d555b78a22540632d860aa8571dcc90c95010fed131e5828ac91efe50ac26355b58c1e18443388dd6ab672b5c5aa8a3cab631b146e5438795ba173c521425d870e0e14151825caae321ecab855af9a8a2a62ac9c0090272564aad6c3b115293a860ab8ea0ab570ddc08d55a9950232a454555a3841e0ccaabac6c31645273e0b089ceaa93018409c807b04e11a2e3458a0caa8f188c5695451954e297c5848abb13be2a429fed45114ad4bde1768a90a17b332479e8ee88143028401944e38c462bc2241d57518fa4bdc32f84830c1e139c27190bca5ef551caa495752b464ff432d92f700ba0f34ad3c77105721dda97bd2f72a91569654f8dbb1511568e63e865d167e120c305860f09ce138c28586b102f6054caad9593ab26019aabad5492aea49aaad0d59f0f6a2a3c6c58aa4ab3f2a846c58a8a80bb0024688800b00ba4df2acec2612b3a01eaabacc7d090e0f3403180652ae9567610181c4ab37075c0e2559980fe1fdaacbc895111e21ec7c25595954a35cc53b55938fd256461308772ab1f04fc03c558d8f0e27ea97bceb118fa121c1e680650eee3d7413592f6a0134024ac5c20906560ccc1ad94b4aa93551caa455898cb216faac3ca89126a2a3aac2c9351571560ea428a78ab03304c44c557f879a182c32e9416aafb2a541ee8a7caaf7068c86c5571874e0e1aaa9c26b0ee5551e63e95532ae2551c3a8806300ca14a424195758c223c7c00792f6aae355c4aa988152aee1cdcaba83cd1eb955ce09a813f2ae6019aabad5750f5e1f5499387d324324f649be800b202634444a983332af348cc86e556d8c1655b43085577a0b61d643e78770aaeb0f343b855739f7201e2ab8c8152aa61f4445783cd1e1d4a966f492a4aadf0cb41958033041e4a0aab6c18728d555ae3ed82d328e555a66c58a90a9a71ebc44c94d2aacf085419950098012402463b8332aacb2bdc2ec8a42aac7139c27186ae992f2c0464b8b0ea7fb31f49fe5561953e0f5c5594483a0b6120c29a860aaabf2a9c55d83d7287955761698830aab700240a2555998fa1abaaa9d5532aaf1c4c2329555961e325458055538e6e1212a9cc3d5156553f6a85888f1966382a40ac6e1102950ee5838acb15b62a3ca2c90d114813cde44d8c1398261ed43d98b0498272c1c3df8b0c902b3cdca9c94fd2a0a117c40a8c130a6a1854244874d0ea650ecaa755518cb61572aa7d4271b4d50ee009840907ee50ec171861302b20e441c680670532213c0f5554d9b0a2ada40ac6e11029552e15b82b1053145f6201917c902b3cdca9c881529fb117c3bb947b16420e44309818d29f9205640a954988ca1c4ca81cb01161e1af4a8154b79e021b4c580543b881219c40064f6384ce1dda40acc130a6a122439b8f372a72117c22e949b2a92139c1e984650e263d8c93586130c6205041c8838d00ce2d2ca1385bf102a071ca1d4815904a0a649c088150aba00327b1cf372a72117c22e949b2a9206347b1947b16421f4c0064f63831a0f4ca138f63296e0032aa4c4090816003433887dd0ab9551e3a28751090554160c69504aa8b002ca675543961e55066c18b12aa7f19b4a9d8b89115954f643b8ca6aa7719b42df5539982654de3708c7caa6b51ec13395338ee61ddc28887f6aa630624941552f86f2114aa43d3a5161e297c5848b13290e2a42a2fcb0f14be2c24589945f157554b63d88d0a9e6f1b8479b552ba9ca2b7aa94c6030ee2156c3fb5527954e35cc53c5525a6c6337c84b54bf8022144ca5f552394c229ec8238a44aa43027c554551f95f229ec7c98a44aa3b18c4033551b957e2b4c56c8ad71c2a2b6aa8cc69d0ab94a9e6b992a714ed545e05a85a0aa0f0204a8355159b062a8a219c2bf115910c621884330d6d54060e2807a9ae3230c6b854ff94be2c4c71c8abaa9fb156c0064f37a9fe304ca80860329fa063463e80131e6e0032a89cb0116121aeca815511831206140538078aa1f0e9c1d08a66aa1b1aec906550b953e54265ee8ab2a0bb2a9c52f8b0920ba2a429c0c2bf2701541e041841aaa0b02040c28dd70c25540e580920d162553fe6098535091231f4a4d84d3079a18541e98f3329fe54040c69503001a3d8c3a68da6aa071854a5b874d1e023ccc445547d94b251f457d54b785760afca5b550198260f3463e8011297f52fc30954ff9e660044a5f86150c26063445488ab0ce2003415888311b4d52fe0ac81850289304e3708c1297e721d45f94eeba85e2c52609cc131dd60f343bb83910c2151c63a6873b0fed304e3708c129d8f3b1c0044c139dd6304ca38549f96022c5ca4f8b08a8e30f34a3894fd297e3cdc30554bf879a) (ReplayFast.packedGroup 6 0x534c22f865f0e9a1d04a4ed49d0c2159a62e685cf1465599656285db1475534e185865f0cb60034b2e88c508be184409d905b102a4504ad387350e8219643a6863b0e26599434c848900ca534c427966787a20e4aa69d4272842231416994d31061599646287412936219c35c56638f0248b2b30c2db06aa1122998d3310d61575e9d295d6acbf2d5451c5539aa722a7ab2ec30b08be3eac64bc6e108ca325ab2dc0630911325e3898c96acb32a9cb2bcabb1f422bdab29c9bf15b9593e3be87b323ad59261399647856a0ae43885645855e0a62b20c71308ca1b84a81562984be0e4ab0dc3bf2b7d580644e910319f65892adfc25f2b7d535e54883dd157553165598be5151152660e88d02a89b003416e91c2a0b70ab482d5433850a0e4a8e1c54d0ab620c2881cab717ca2a3282dc25f057252640334fab9eba470cad3800c9e332bd456d8a8f21da2902467c2cf2c8d0c2e18594330c15120ea218b028617120c78c88cf1f563d741ce964506162054881905b0ce2002ca1f86e12c022184b148293090a1d4c0f7543f917237d282dd645119e580431d84650e26416c3709439a84e5134609889910aa2c1464a8afaa6532a3456c910d147d440e7d59205130e01f443b93290cda26dcb0d910329494ca67d594c528713c66467964509060c2c40a8f1929ae4ca4b204f1988ca3eac9028f5d287e19c43368f1924e6002a78cc713130e26dcb0d80150efe3c64881c987002a1dfc03d87130e5e1d244aa87f3129a1ec44578d0b2205586e38987410e9a1cd445c895312c6586c4aa543f9f563d7431d84650e26509cb2494391cce0e4c134800b0aae156c335865b0e22593c7808b851bba1d4c445943f2831593ea1094270e8e5936ac094f4a8733eac90284650e26261c00a877f1e3248144d287130e5e1d24a1c56499f563d7423287130e821d343a78735298a0e4c134800b0cd65122a62c7350e9e48143898987134a50e64aa894d298a3e0c4d748cf919e120ca19964ca0b750e4b2248cf8906205446796530c15233e40a84831c9a5914232905b228219b4b2488cea0b7416c40a84831c9a5914370964f240a5804b04505b902a120c72696450e82120c3a6905b240a254c3a7894d0e6a2554232830b1a922562b2ad1e90c125872b29c5292645592eb2686092c3a0e6c133826d00ce05844d3964b29ed5946b05964f8c120e52b26c611071e1ddab25c18b014d5926339814316c253dab23c20305815916370830b10a50926102832b04920712b21c7df11825572a1bcb0f286e2c5ab20c60b0c1e14a409d8066ac7f098c1c9839d2c7558f654683dd156d58ee5878e81162558e60a0839aaaef1cdc39c9576ac6f52a41c956358aae156c3885633a9160844005563184c60712b17ca8f22be2922b16cacf15be2a4c8688a44ac57409451e5629916222bc3388f3f0fe5589e03d807d00f253bab12d315151d588e4658ebeac432ad41ee8a8aac3f098c033561d84de0e6ab0dc85b115e12543d78c22a8ff2a2455983dd28fd5856a498898aaff2acc3c08ab6861754dc185556380165556101948a8617213c18555019bba3c043698f0115f62bfc52b8ab32a5a2bf2467c9ab206626da185c6e1090a120ca1992052aaa1cdc18589a723d2505a185c6e1090a555439b848700ca120c40a9433240a584cb0a957f06160ef41c988cf00f609ca467c3bd0726584c73381c12a02522a185c73f0e6e119446795630cb60c2c4a6898712a6164c00a430b80160844134948b06160e4ab0ac48328664814b0a56198016522c79f82af1061585e005820f29155556370848328661c4c2329205134e47a4aaa5615a3d2269ab09c1410cbe1832b08cb07160a138c6c1548ba916002ab07d1e900fa582ab06cc13284e2262b05c7712b4e1fdaa19c6e107993e967d28a9c804f009c532507bab8e03c2789c0831e252e1678e8b85286641eab04c07b00fa01e402e5603926a2a7aa7dd60328ab0854195542d87ca4382269d42d14c1120e37084d30906119438984850e9a1d4c39d960b28aa5824a36883910aa2c1c9068afaa8ab582c24186e1090a1cec3a9874d090e018c1e68c7d09a62054232871329f65154a10960d2c12581eb0395fcac1b0d64b0654fbac16120c37084850e761d4c3a684e7090e018c1e6949b18fa134c40a8d5f0e2653ecb01960d865a4ae4308560b909e120ab04cb031616543458a560782a229dc5398f9f14c553eea498f8129f658160a88a73148e299c4ef8a62a9f7292c5508aa9154a2a54a7d8aa29abf569c8e18d5e9f032aa45858f8114c1580e437835f216553aea7585c0ac031cbc39d8484abff2bec52c8ab51eaa29caafeca9f29aa2a843f88aa4abf7297455c8f5514ed57e652b8ab313be2a22a64c2e30531134e40a8483228211943708487090a134c031806509ce1d343a9953b299222f442788b1115e4fa433991490896113c1b881aea9934504a64884f2bf22a747098a98abf321ecaf654c9a2825734427862315de29545378f551561474e7bc8a9d23a62a627bccf7929922afa7d2cfa514a957de3118af4a28322ec8a044838dc2120aafac9d3152157ce57b8b17182a2b72af8cf0d111d57be786888f2a1e2aa45328db7152957b6447950f14ca57ae6538a94abd3543cad68a64abcf2a9c30a95e597ba2aeaaf1c0e12505)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x325e428948105b2232c9979501089e46840d190bf072652d41318287192e0ccaa5bc8510c5e18c403387430e8a52dc2df8fa321021b8c84c54b78c5e18c403382d911964cbcb2286a10bc60fc4a9748158e261d0c40a8f1595ba3c545848495159920564288713284e20542458f14a103184c0a1826304be00dc255947c9e2b117c58b48158c5e18c40338745061616fc2e3869f0d3a178c40a81892702106494180eb06521b8cb188b2b006520561bd8615217e050c3038dd30656118c0198cbb1ccd117e58487ef161d0c2e185853509ce3c5440a84e708be420472b91b72c8151f600681410c254206273830b0c2a1b848409577162e2c4c88e8b00a10314d4232871309121cdca81505ba8365312787c5bf0bc636c2273c6e108be205478784e7228249aa273d081061614d437084891e1e416c243801109ce526c1e6845f0c2a49ac3098631028a02040bd960b0d6e52e446494fca1030c2c29a86e109123c3c3a9905b090e526c1e6908108be2054232871324d6184c3188ed30282019ca108f630c6a1574006825f0c6a3c046ee8f1d182651f437c81f105820b0c369880115fd3c3e370830b0a6a121c008848909ce526c1e6845f08ca1c4c93586130c623c3caab814502f61adc45f95129e1f0c2c29a86e1090e117c9358631079a184c008848909ce526c2329557028a02040bd86b7296e3c3cb0554b78e263774a5b87131e3a232caaf5557861614d437083cd08be49ac31880671ec6555ab2dcabb076229e264bcc9704313c9e7938fd8ab573c14ad556458c621a8434f88f100cd57465288ad715b22a0c0fc8e04ab6b2c2442e8a90aa77301434f953aaa6f1a94227551b962229d46db8ab6aa03232c16c932f089e112c0d58378a93b381437e8495159150e63c08ab2a29300dc01985c4a1330b6499782989e2b1cbc39d848888bf117c18586030c76119438990991e2a19b433591490e8e1cecb059438a2930c2c29a86e109113eb699783969d27216c7494f159e2a19cc338881508be450484c830b0c0614d423287130c7201840af81650dc2122424387530e7600348a495a72a013c5684c845f061618ec29a88150dc252747898487091218e400987530e76018478a952904e63fdc7d654e5889e21bc224549d8dc2426422f830b0c0618ec29a84650e2631f437284892b4e1cecb358f1ca133117c185853520b71d043a684889e3f19c433993350019325e15a964488bf325c22f830b0c062c848e095a70f5e51a40068673295e18ec263d2c3162d117ea9b830b8616117c263860a9c7f0d7c83d44c7a0b60c2c22f8fab2cba004440a84650e26131c84c95b50ce63c7c71f806102a61b84a4e87530e7654048a4c8bd089e4524457549dab6a596c78f5099898e416c31d830b08be3eacb2e881508ca1c4c84c86e1293a1ceca1c549d80fe5272a69cddd2ccd4266799863b0dca2e14a3490991f5a1d4c39e94d329793eb6389909908ca213c7d654698cd619bc006509980261d24397821908f659b484c94689f5b3c047d69521013e5394ae895d31b822a727d6c8390da63d825c2c55b0fe91b9632d865f0019131e7d6830b08be3d7482d8fab2cba205423287130dca2e14338866d001a1b84a8d87530e7a06747bc961116a221dc26356119e025012a8dc6e108ca1c4cb08875729b7218499a54a7a9b62ada5c2c6e51f5a0c2c22f861102763d7482d863b1f56597440a8b850dc2546c3a9873d294e0d7493354a7a84e52f47809493294e5894b1089352ce1546e041867d21be117400884650e26546cb08c73b2a01546e2448f0500ca219c434884f0b86030c1e88125072603bca7dc2b506552e1622f8f5d08ca1c4c006866b0dc253ec3a98b84a9f718ec22f8f5d001a156c33586110276437c00980112cda219c434884f065a0cac061907b0432049439d8f048dcb3eb4185845f0c2204ec7ae905b0c763eacb2e881508ca1c4cb3786710cda22f400694fb266a1b94b3a87531ef2546c2c496111a1a12545628c95159159d6372801303d61d5c23c944cacdf3eb4185845f0c2204ec7ae905b1f56597440a966f0dca509c430886929525852b39c62315e559c6a0c8c24acdf18ec2328713001a156c335966f0ea61d245c2c73d170959bea1380132cda0d6419586e104321cec244806504e658dab36c45d0026119438991652cd653d43a38f1cacd7509ca6954fb877a0d94b0a4fad8616117c7ae865b001a3eac40a965d22821964308813b20b63eb4a7d56678da6510aa7dc45f1eba196c0069141284e1964308813b0c76119438986e12936219c78e94d329f638a4b0054d3a84256027d6c63b08ca1c4c3728fad0e7a50e27d6c6e508ca1c4c78e86e529363c04464863b002211943898867033a1ae40d594d31e16559c7148fad1e2e349c52d561587260ab422555bf9592296c53a8023147d534e37284650e2650e2372c6e508fa513699795bf00cd5126169844ea0b70c2c22f905b2cba1d343a080110912018c78f8610a0b759743a0874d09120194185845f1eba59ac308813b29a62054a24944d0cd60034430884f20b6599aa26c74f0cfa020c430944ca893597439a874d0e820c2c22f8fab1eba59aca50874f2936509c31d881508ca1c4c463884f289219ac00682d310d220c43d7921906565852b35c671287e0032a69c30b2cba) (ReplayFast.packedGroup 6 0x4ddc1964e358afa019a371cb0d15e63dfc3ff46038cbe183a124c249162d139e316862b11d1092642895c10e962c249d284e71c6a180c5538b130f6a56c4b358a792bc20924786889b1b2e22641e98abb0c765724b36877b2ac61b8c195823f2666421cadd851101ce4eaab36c3a71ce957861aa95e0849356c4ae0966b06222c2471a8b130f6a180c5538f0d09ce4e9444d8d9711320f4c55d863b1dfa59b477282492b7559b62899563244e184c0ac8fe6acd738d430195d790a24e6aae0ce350c062a9c36693a502a24c92ad8cb091c6a2c4c3da86032b822a9aa99c0dd00654a5636286f6a10f582c6af8613010218c494a456ba22215ac107953289b7171c26d85c09c6b2c5c4288e34a0db0d0418e505d8272183a71ac6031e1a38d43cb94b50e861d149d28713159a2a9c82e809e8997238449e84caa0bb29e455382e7074e297c58493a5009241748438add20da0cd41a3903b1486226c3d787730ad60cac76c947b298141b624a82e7074e28844f0899d06023ed42e6858920da02bcad8884aa10f46cc843505d94be2a4419c905c8ad7070c888451d874e0b9c1c144cb8992132c28e856a9c6b2144aeb46df87a638d2273c6df09cd575e30187452bae2c5a649c3a71925180e36e8602ac974cbc9c35631a65e56ae308876d073153de43a889d113258943da9620a0f70ccc195835720f5535e1df8b40a90723342294fcfa9ae2c5a594c517240917ce3a187450c0658c437188510be61024203840b043a594406b964b0ce22ca40e245f3861646dc33886730be63f3c005948b1bea09a473388c107364b9e09d83d09f9f19c433684b90ce659ac7e788c11bea53dc9734fcf8cba19b4a3294530ce218ec1e88063027605840ae839b0c2209cc28b82b50022520c19980c71f9d520e31d8f092b56520ab35c393072a09cc0a196198c12118c03d45f38cba19b433884b90ce618ec03290bf0b02050c736860908c6269caf996172c320ddc78485f32905599e3118ac2aca353dc5ba564b81ae5406a808b3cac63180c30a86e310a258c4b2588c1218e2c3ca9e8abaac9754746fa965d2c963b341fb91b70c0a19cc1cd800b04e5592eb2e964b08165224b28565d8ce2272ab28cdf504e648841cc89a70c0a272c006564b872a18148db563180ca3bbc32e88bf236e22b46fa840b10261f74b0c8d8725cf00344d351c18fba22ca40ac4050806002a3adc39b058205040054603861620543ad963125ce4704301963fa8f60634a605631a3d209bca43850b0a221dcc0ef80670fee04eca3d961ca5cf558c97389a68c074704b0585130c06142cb259650a5cf050ca268b750c2654d4a3d850b0a22019c9738008aac7144c23187710ab2582aa43d1e904de07142888773057a1fda3adc75b162d517e245845ea4871284231475b902a304ca1393a524863b0c3ad874b102a517ca4381db2ac62dd44d395c58c1e182c09d850700cd558ea8e94e0a90f4264a2694e102760504a8e80670c16141c2819563134d517e587881516261dfca13963f217e050c0a089a728be57141c9545f84be53042868dc30c1551360a18b75217e0e54309951d02ca14ac31c475b902a1d6c921c63b274a58323adc81524861d6ca0fc141213342fc84c52439826509c9d28ec28eb71b8c3ad44e9aa3a13a23adc8150eb64e94185871316122c4c587945f290e5134af990990276019c921948b03e22d3a921c56d0a06182ca0f951d0916129492155f3877e399cb18544da89a42640a1813b134e019c283860b08c6547424584a124872c6457b924315b951360328061217e51340a18b2d2981521e1f89486aaef1abc22186b0a133000c1ca44e98d6a13a43594b2d965a01f240acb17102a557ca5a9099298221d432f8af71d3a0e749865099902a1d0c3a2887510a24262973c1892cb94266a5a955f298229e49739577296a557ca6081410c26142c30786152132000c972932307a657ca84cc2672132329c55d55778282275c3bb96670a1659ac47952e7a96a557ca6081410c263e8cabb8de125cd59ae4eb966700ce05941cc566785260e62b2ec163014d5916a3d8e72aa3b18bca8e56418bc64f9aabbd4b52abe447c0a086131f4616fc2e380e30bf1557ea3d9502aaaf0dfc0f3552f9f46171a973d503223e05048ae92e7217e4fd2a81c7d524c5447e0069283223d52d628887d30ee1205640a8b16a75f0fc49d753b187e6512240ac8150c76509c9d28b091b1a2c3a84ac7cb11e90b2647a891d059120563a18815212a2c64a5a5095962e425440a87430e8a1c4c5848a5f161e3e0c54883f1161e2c2422f8cd9091607c42df93b10bf15406286807ca97314340064eef80ca3bba84ac815212a2c643a194b596122b3456e95c90d25425640a8743212a182c7d19427274a171c2df85f901ca2c5c5848b0f15762a443df8c3aa12b214430a94271e2b2aec64bcca714f1205640a87430e8a3c5484a96230afa183c09d8c9700cd425678a88150e861d14a5a88512bbe3e8c2e385bf018e172452f8acd14f2290c1a3803b212952de19c82e51a7d52d62f181ab266150de0e680669e2b1d0ca1b87131e2950de42888150c1e05043a195df1f462dd43a287130b8e16fc2f1837b01de1b8ca1b81f106560e4420181c525061434019548185260f4240ac62f0c62019c3a28815296e)) (q (ReplayFast.packedGroup 6 0x4b7c9ce86932aba2b7296fc5d70b9a2bdc56e86592041335666a884508dd484eb4e9688a0bb0b6c1b088cb231a112a7dcc57d2d05098612480d70ea21c4c5668261161e2c04761c473192936763bd89fa99af189c3c88c2484c321d41248b011612035c3a88acd274a1c4c6ce826114f2429443a8aa7074e11cc35d95f10c561b5c5108d2b133a23a417386bb13c2072c7cb884a84c3367455380d70ea22b341248b01161228844f0899d0c764e943898ec315ee425438993a501ae09244ce89e114422c245808751159a36745538ec315ee18ec130936919ad3b0e35d849b1c0e1e4c2384cd78616547466b42619b3a18ec06b875100c20984ae48eef0c1e182c95c952e84c3035c31d93a503c20b5c0308aa710ea59dc913826115764c9c4d38fb90f5e365a6cec24916022c2451089e1133a18ec9d287131b3a29e482e8af71d86425640e881f0f365a6c74d4ec39d86408282ec6bb0c8a191c24d8875214a34ac47488f50f9648ec153889a9d8750d453c80d710ea0b5c76183bf157641746534ccd8b42166405b8ccca0bb50d430a862316ea2bdc4d38fb92d32204440981410d6a05fc85f4d9d81ae1d44566824916022c2490980d70ea22b341248b0116121aec9d287130936381c3c98d9c81ff1e6c07f447190ea191432384712d1223a484a889a9d87099c91095b1134d335e66b806725be41744d34d9d8c7650d46ce8af70c8a191c761850b2d2b5a5430956778c2a32ec5ee967715755a763c983a91ce95a6ea8e86b502a6183a96fd2df2d3352d4b4bd69700154da60099368ad2f1f54aa956819196250ab3bc3611196250cb38830f2cee0302ad8c1d704ca0a62130c1e105ae0184032836111964634ad8967104c20c3c76380c0a64f183cadb813f00124c9cac8567783461a949939472ace30db40d58452ac7f144c4f15631a292037c2e055b19196068c4a155ab8a1647a2a2fc50b02c6019aa1ec62313552f26a268bc9001150d628994b52abe51f2854c163061d41de09d86129b3b03fc8104cd78afa59c207fc3c305ae099c0f0829881af4e9407f90a90492035c4058821103a1dec5808b090eb24e9474d8799286a41dc553922d1576297c58481a91b3a2a9c1e48cd72ad150d652f8aa70d7628844f0899d0e2650f457b86450c8e126c8059434a87b18ec553967728e942a69d280ff01ae1e6c74d87990ef641dc9d2824916122c0452f813b0e2654748108659287a58c453c81d12016596c81d90a8a87b479cad55077a40e2bda810d51d11e5035e9d280d701ff03fc22fcb0923722c3a07fc24916022c3c3c08a5f16121d6438980ff1576117c6cecd4b14f1117e5848b0f1f062a441a68cd91b3a44ea07fcb0904922c0458787bf24662a44805863b0d7628844ce93a50e2650f456e945f09b62bdc06380e50936408422f93e32276290c83b8193069202cc07f543d96122c04587900b0d7628844f0899d0ca61954a1e83df164a33441da9680a8bf177ca2f85bea73b3d1c9ce89a6aabb050ca268bdb073619bc136800881af035c1248852a1531aec51089e1133a2b742c4849b10ea1aec8e390a910960c1c23682eb168d3ab68f48e4d0a164cba2d3c3df0b4d13a63e484990ded035e124830b16022c2435d8a5f0eb24e9438980d709d23ab4553955d10ea2fd480586bb15ee126c43a8a2113c22674b44889caabb2c241248b0114be4e943ac86bb01ae13a457b900b06163ab45538713093628844f0899d0c8a191ca1ad679164a11c44754ead877a3ab48ff968d16760e4c2859695028209b4a5a800c9d5b18ecae496911d5a50d4b468b3b0a165a52a1ac3f307ea5302756c7d30aea129475644e98afe232c274865f0cb653043ea955c89d315fcb41918d11961c4c274967705b21ebc3e987d52982068c66b8b7f1521035e52f8abb2b62035c81f8aa681af21d406b91ff2d1a0194285857b18862344a1a40d78afe5a0cb4680d70cb658faad8c30b0c7656c4285857b0a765a0c30a95c92d22184cb499695a3d2050c4d355b18c76402c18586bb0e2656c457b95c90c461914323969109363b0cb49cbdd154d3b0e43a968d1d8628844f0899d0f5e1f2c59288eb0296019c31c8fb916ea269aad8c63b201628844ce80d7154e5a4c316862b11d60f5c31d8875144227845f8889b0f962c9432a89d315ba56c45485693954e0e84af840d7a3ce5a4c5ba92270c16269c288826f2abe0e640a080d6ad2754741338b4b24420e644d3860723d152461329490ad23144c9215631827658c2b47d32f26455a368f39322a0270024809453f8a7e1bda379c6f30b555a2e5fa8f6d11395a262388f6cad0f24e42b45435a86a20c41568774a86f3a6ca1b56858faa0b4c1f99281089d5a0e3cc830b2ce15a0624d88eaacfb1e4c1d98e74ab6315fc2ef8c0101da4f64b3e879b103a56c2b3fc34d094a12849bb8efd2add59f62df85c1094a12840759553229159ee43a86450c8e2c944758629076a223ab3cc1f70f9648eab3bc57f119613a43cd81cc89d3019c0d484e8aceb099c03356718f32142c317853aa14f00bc01686fa9a570ee46954a17850e285a2d3cd5b214d126e23a87910da511662a285a708b2126ab37c8cb2cdb06ac62d566b82f657860a981acab8315fc2ef86aeab63547435753ab94ae2dfc544533381d6421e25080369eff) (ReplayFast.packedGroup 6 0x2b1a8dbcc612bea46dcb2e840f1a2d3afe2be862f1d7d53262be918ca4975becb5f4e7f867229e23aad307249517ce2f98e7f2bae1d52982c60b260a184a836c0d120d951960f18298a3cb0b9cb294e7f8eaa035c73f9465167e47943f494c110a25bd457b86232a4d519630a875510a2549a8f2c7551cfe035ca8a91e528ca53028f2c0d707fe22da73fc7550be6035c73f87e70fd25304af392270c1e182c09f81350a161da43b789a700ce077c42883cb23ca532273fcabb154e035caf39227167e183c305850b245a1decac94755961217cc06b87130eaa5c2473f970901ae550c3f387e929822c042f98755154e2c4c43d87872e16489c307860b027e04d42858769134e019c16a8e592b615c2655d8b010be62a9c6b58b12aa8717cc3aa80d70e265c24b888b091cff2c045898b0f0efa1ec4553888510020b0caa186150c1e1fc49cd8e7f038e0d841ce830f28d610040bd8448ae2317cc5538b132e122aec5808b0f0efa48b2b87c0d30635564eab9959329815c2658085f316261e1c55380d7116e5c2459f860f030a48b4a6083ff15755c26b848b00ae1b0ffc20094c0ae172c042f9970996261e1c553887b1b85594ea299652ae0f299c69f8a30ae0b155428b54d981025362b81c40d116d5c0604080110a1a051430951e5826a04fc03391e500f15bfe5438a631f2628b2b7ec5590aaa118c03e56fb810201fc3f956f991863182b7bc5e301dd5bd64619130ade75bb4b78d51d0c153aee3f38ebaaddf5474972860aa60f15649834ce5814a3394309852b0c1d406e30a901aab27554cac9807aaa2b144436e8770a54f4a9ca8a9594addb14444f156eb8a223b9a11fd5c301c208fab74c17f0312048aa85d50b2dcf222c4478f850f0e0e8455c50f38012002c8798952acaf0d840ec830e93d72c1c57d8aa109c61e1c4f54b698a162da2a32c401116d47960eb81c5047a56c2412c185116d207616a8448902314e430545f381ae20943a18b09159a17cc31d866d0cba2b74a3286928be7035c4129657102220742f987d10f2e479240ec82501ae595cb2e881181ae207440896e92dce47968f294350ee6530413796e2add32074a5a96e6acaf209458480d72cae1d0c336865d28ca2b7431d86931599595e55388250e861d1452f8b0901ae1c4cb2b96d328a62b74b2e96e9152207e4b758abb18ca5304b5f87af0fa25272b75ca9113a62c22b2bcaa701ae22fc46096569017202c58456e9abea46dc20794c0abeb10348db480bab6a57d22f9c5f3101622b2b73c81d0be55b8e205944d00f15b4630786b52ab705ec0a9955aad2b05fc20856838a56184a28ec87b0a394ba630290be904b035cb6888251bca4ba4587865d16024afc57b52e9aabe3a6c09d8b60904b035c8db80d72da2102420594c12cba035cb688b011612102420594c1103a5a54587878125d22dd4307860b2a0204ec1c683910a06019c412968303ae29e46a58a5ead2b1444a1a9694ada3035cb6888c12dc646dc6f296e58fbe22bab71d6d101ae10041ff94c111825972b6fce9b29695b465538b0916021aec06b96590cba22fcb68945315ba16248db887b2dbe5b865918a90adbf103c206965d2981464e0639192adbb101c99c9316adb7002c0068952ada719b4b6d96d2adb35b6456256dbad82136cb2e91b70fbe54c2b6ccafb0d262b52b6bcaa115322a5ca2b8ca8adab258c95e8952ada719b4b60965d236e1f7cb66911eada3197460296c12d9a54fcb2e87df0bbe447ab67c40d115d5b363368189030a5b3430954fd9e6653f4ae694192ce61e0491692bf15615b3626d952ead9706a435a56c986da1142b63c4091e8e01ea8ced50f23395b163e888ac9f57144c7d556c3912a223443d95ccad8319b445656bf880219cc4595351aa8e4d4455656bd8ce6406ab5dc0df006506560ca8fb6ad73099c91056b7856a070c10f56b591022262b59c14300f935fe35d8d7ead6317b41b380bf034e3a9ab57cf8d14063e1c335866f18115ab649a8af4ad573bf44f79608ad530fe4ac553a784064e9a124c26f0389035e06b8249293d5a9e8b88ee6ad4b18bc2bc86aead4724d456d40d781ae2c5ab50cb0316165a7e6a58a60ad372b3c2398f1cad131e64ad5568384c6077441256779a962c22b29cced15b94a3e947813b2ad30adc1ca54378ef6352a5d5c5890d76212c78b8bab1b36336417a846d1f154a0616987d5250150761a6860b0aaa51cc988946b0c1d42b600690aca73b4cbc1f9844ea64f003c06052df86c207841275095a83a594a7facd9715653ee681f8aac9b1b0d544f78efd2b75117e54c82e714d5098654e82e714dd035e9d2826101ae117a645cd8d1591207e6598b0481af098412480d70ea24e945848b0110ea322c53c8899113a1ebc1e9881f154e40fc6c58abb15223fd41aa82db0ea23ee44658451089606a40d181ab00ce50dc02382930aee093c1048c76903f0f4c566881f15ee175c70386930ef62b74aae939c903f0f4c566881f0d262b74aae8659212a4e7240fc3d30b92176c2e68a4315ba46ccaae86591f9e4e7440f93e6991721d43a88acd25be2a9c9938693113a40fc6c58add07a62aec548823f19164d6c0768e0718ee1deca5a53278ea22b342ed85d70b9a290c57b8add236655a296fc8750ea22b3407f8899113a1ebc1e9968d0f32))) (q (q (ReplayFast.packedGroup 6 0x1486a1085212db63fd67fa8b028a433c34a108adb162a266450e8aff1596173435d84730da657bc82c87930a4218b48009030accf5b5430795b70b065b4403f96a89b833704b3395f71b5a5062b91d4932c0e2c0c5308a9314f60ce477144d389a62154b9144d3ae62424cb9784d2ae63574c58a527ba4f62bfab4dd69b16055cbe49a972d82a229c2b95cf01184a53d2b94caff0f6a2c0aaccc0812b315c9e464844aa50b4a1453857258a721eb26e0cf0d1b822c546b08b02ae472c54269c4d316055c76a4996072e3a29eab90cadf2e3f343c522571da926581c5548b031dc62982b8dc2df08a157e6afc8a9eae33304c3d88b10ae2f17cca22886d0ea95c5600594c6ae271524b88c5270b055b36a22886d11621d5445696cd24aa0afc88f570b88e62b3a7fac7b51fea2a7ab73d6f5001a002c00480151b5a258ab6dc9351b5a2b3a64fc787126a327c56756d58a1618bc3055093a1262aa2b5fd22d15792dfe52e8b7f151d580e45e88b1115a0ffc20087e72bff0024b6d55dd95b636b455f5515917a22c445683ff08021f9c97a54d1abee5b9a8dbc8bd18c1424eb018aa49b833de46e091b71589370644b96a3126a2b2ca0989be8b2f2bfc57e8aef1b822b52238c5970be61d042388c3716162a843a7874d1356424cb849445013e17a4a515093954229cc2f9874115f61d3456384730e9e508456b809f204a28f48e38ccfabfe2a8265fc8811095165e2f9874108e230dc2cb8b030d761d34567874f14c21c4c4278cbf14f5165e2f9874d08e2333cb848741186e3c3442a874f0b2e26344e88ac514222a7c52b8ad50b1217344278a7105ce0e9c8238a3b238e2acc1a1884b08de0c047da86c52125471eaee95da8b2f17cc3a68471199e5c243a08c371e1a1d3c3898597135653445258a97152a2994a6a847306860ec48e354d18e9e543c7df8e6aa9774a944254e6b94a22ab47358a6a9f7f1aeca5d819c9bfb21546fe8a3113a628b22cbc6bb0be61d34b8488550e9e3c142cb8a991496515c54b84950b9a37f42d890cb145e031c7df81ab0bde048a2cbc6bb0be61d34b84874f0e26213ca688a4f14d20b9c1d381d11ae60c142cb86d6a9a31d3ca6895db2d7e5452aedc8c50e9a1d3c7828371035617bc09186b723ee0624aed54d18e9e5774b5f8a51146a534453556d3868e34bab5fc6bb0e9e1c4c2e684732d7e37f45f08a46ad7f28ac65f8a28abbb0d643a6874f1e0a06ac2f78123024a4cc406e8631018554565288a831c0228d2a84c1bf00694bce54f94192a11333e9798ccea9a72a6454b8ca31539511eae695eea88b5b542e052f38be61d042388c3710aa1d3c3a68713109e027ca6a8a971e3b1aec5cc4ccf8be61d042388c3710aa1d3c54f809f1357213c2f9447188e221842f94483892a333a238c483135617cc3a084711d872bec5788b0b25e62c12238c5f30e82120c4d58ec3131a27445818a1115fa2a7c57792070f06481c3c2885508e246e2761c5f31356120c3a68ec315922b3c9798ac29d871c4c2f9874f1356120c2398f1d10aa3b0c5519423909e027a700c3e51c013c762f9874113561c4c78e4bab9ef22eac58191b795aa506c3494bab88e6508c5d58ad915e6328e32089be97571e04a6944838be61d043a687132bce17cc3a08bab13561d3c3a687132e125084651848308e63b0c588884f288d328e5678aab152e57446cb4bdf88e651125e2c01101dd2eae4d585f30e9e1d043a687132e122eac65195e7284246dc5e28a4f159257745624bc59bba2f1424a94dd0b12173423990d5018e2f7ca224bab8be61d34b8487410e262eac651cabf15b23b0c56a4bab8be61c4c3a687411bba545438985f30e9a1d043a789ab2e12328c5d587af0be61d343a0874f0e265afcb698a4f159257763c08d4b0339328e6ee95dd157e2b646518ad4ae13178460096d58b7e3e8c98255dd9bba57748db95e6abbb0fe41fd800b001200344b189531946261a8dbc5a32842377479995dd236e2f14a0eca4f15923e0c54051b78b465084ae887bf092a296c8658a8c975726ac2f987410e9a1c4c5d591b715be2afc56c8ad50f0211cca6951b78bc230042df855126092eae2f987411bba1d34389951513563ccc2d19421236e17cca8385770e8237743a7874d0e2650745d596beada7168ca108ddd17895afe2d1848297570d645e28a4f15922b3c5d5951d05b2073414b8453035628cc4278a692baf18546874bab8f022a5c500897d0d5e17242f78bab146550762f995070aee02043a0874f0e9a1c4c2c494dd2ba217342398d070c2a1ad40d4843500ce5074a22503da07a29eaae8cac90f7e2b3aa6ed2fd160546de31785030c1526aea6e85f3117222b43ef88b12cba5b4c3a787410e9a1c4cae891b7081e51bc9d492f500123e844d555d18f5e5744af3940b1bba3cccaeb95f515462a5c98c8a9ea9bb17cc45c88ad0fbe1ebcb2e96d311621d043a687132b625374207946f275234449b1800910b65b52a6ec74110261f7c3d788b91bba3ccc3a7874d0e26502c208817f0d6e17bcae895e72bae2124afa8a9729ba29f2afac2ed15124af454055e79bba5456a8a8b04aba3502c3d795d0abaf502c67655b1adf21004a058d1126c6002c004800d12c64ac44a95593851a0a4c227554385da49623aac8ad0eaa22c2a8acafb1946) (ReplayFast.packedGroup 6 0x5d365318a2b16de29aaa8ad50f2a2a5b0c516908514fd5b0e19b833b14615456a8790e3994a21ec80dd25914693e168a08b870fbe0674208901b1ae5326617690e28183030464c974d2d863e1454e95152eaf3ccc67956c3833a5d341d395972d8657dc3c394189933213c64c5755a2a228baba9caa1156a29ccba78a3c99335d3464c8aef215e2bd45588b3714dd3266ba68c9910f63e14ae68a951b0a2992ba8c5e5223e06140c4952f0c255d360608b870fbe30dc45c965d116246e420094fca373002400692752e0a018c29581450c1d030606091b92d5b2bbc57896ad15f15cfe1b2836f06b2524ca3651b9818246e44f556d1948a534e3118f92a373213c060862321263bccb6851938be2010c935927109ed030606091b9153a2bc457c8ab107422154a69884f14de09848428a391ffe17a454391930b815cee38b8c94a9a746e45788af910aa2bbc35d90af15a616244278261109538b60938e2c96df0bb45b75431957a5d3453d51b9909e03047868c998c4657b20aacaab26322ada060cc99109e030419a836f06b20dc4a49973902aa2bbc54e8a6f1dc629520aac155237217046e9860ea37317242f286232e7d0556311973a818332644278155284203045778af1215e2b4c1309258818332640aa942108e2231c43985c9109e030458584e32e722b5ca1882db21ee3df20aac471118e21cc2f2860f0c1640047d185c701da4ae403180611d420fe494185110aaa15243d5882a818350842388c990c1e188c4638873018239140ce97211e1a231c0aa8a990c8222748dc889907a62a8c3d784511d420b649fa41559ae60672060c19d0b9217c4ba48d7329a5028e05181550181389642795ec993332644638e24ae9f0b9c8a8574da2a2291264ccc991c49508e5558d391461389642786152bdd32660ce884f08e2389441e942129263ffc1ac974505b6528c64c8b029c4b067442784711c4a0dbc1ac8371013e49fc5258a2f296e29f2712c84f10e65d1416d97390b92213c30a974d0bca17a4a118e24ae9b067430a942315322aa4a6985f12e97343c517574996fe2c0a651ca931502328c541574795de2be452a8af3259a2a1aba2d7432e8a18e2ba1c5392e855d160b2815f08a55d0e2988834ae830e9c697573f813e38967128a9eae77027cb9d573dac5629bab9dd45714ca3e4c5175739813e2a82b9bce6d02355b3638f8a56ad3f2a645698aad1d9e28d293dd27b160d58ae5698d0f147157ee559915f149957768af8ad8aa2f29c43be8a74a9a303ac8d752af94f632665308c9914893fa65598a9f14e22c0c5778fe9147548be53d8acf148a11cca8b50f994c2457c5884e25813e4abc5258a97145e11cc64c88490b312dfe5678fdb1a0d26ae56791d715f117ce3be922e88e317cc4268b7f135629cc71285f308e21c4c57d94d1228222ec45695dd0ea62b1c87c847315ae57ec3f395e6abf722ec45682bf1a2205fc98985ef2c55577671285f329a2450445d88ad057e1ebc5bf8471160e2bec3c389ab14e61c4c52c8d0b156a5bd4688915f0fce2c126d1cda3154138965bf89ab14e653442388b7f16162a842f995dd15f61d1c3a497091c4a0542aeecb7f154211c4ac68b06a9a32dfc55089ab1b4629ca5bfc5f3109a2dfa979c339068e28b295ece3915b14ac6941800928b94abe53291b114f5435646485ef03560dc4989808123ed3dae7b590d49eef0f4c8704dc187a6337a5bfc9ab08e217cc6e08f7716fe43e43a984db0bca16fc94988bd2bf257f4a6895faa1f35b342f94b7f93563ddc6e0847121f217cc3a992a52bfa21ec5bf8a8915aa16247078afd2c0657e25bfc5f30ea657f4a0592a50e262dfc3c386bb0ea6502c43d8ced14d6474e6a58a5096ff1aecafd8b7f117a33da87cc4711eee502c4d592a51b8217cc38990f915fe2a7c5628a8914e22b5424a83a71aaa2bf4b018ab3066e5a7c8a088bb29b222b43f4841102fe4c4c2f78ca5147543e67bb940b1b8217cc4d584710e264ac487c94d115322a5c23991d325e64af287cd0f9255e4bce3d791f2a5633ddca058dc10be622f445687af25e62a649588a96a5e711c44d58f7728164a9443d92f2a88b21ec92c52f38d7633b4aee4f779b8217cc4d584710e2646dca2292f3228222ec1e988ad2e661d4c0138aff153e295c5388f771565009eafd878729a2009c5255733881e1034b998aff158a2b5424a885b1aaa2bf43f393a928de5cd60048952ae671ebc87c94d115325cae87d8a96ae2f325456c50f995b643e456554458be6511426d85e501d603b42df84a509424a4c941914910de103481454458be65c5ca22886d1162495c92a840f223d4bceb4f92f30ea61c4cafd878729a2292c54a90b914c957eeafd8aa4ad3f4bcc957878729a2381c54b54d18f0e4672957caa510f653427dfcfbf126a5c649578ace9f7f2c545658c13255d37062f9969f0ea611c43898dc12e12512cb6a8fbf2e47067480690929f7f441cadb8582993f327c56d8fbf1629512ea10969b18264ffc57e8aff28962b129ffd6a3126a2b2c9ff92ae9b8317ccb4f875308e237044339444a9eb5caca7a95f7126a5062b68d5f72b295aa6b919092ad3f11c44d584d2a0b3349457f409ba0b2295c04d8b02a0b324d43c3969ea063327c58197292b49327e35d8c9ea003183c3058fa329e5)) (q (ReplayFast.packedGroup 6 0x5734a2b8e019f2629926fec5ef18fd37662f7836b10e531fe1b9887292075b0c19f8a2a82ef12542c4885b10960c1434985b10d8a1b1c05781771205274ea6c88b692ff057c0c74927918a15fc4e988728a430b9c0ce40c190b6496204dc8c50bd621cc8ea8ef0804f0304238897f004e1784218809b1192213c439833506b20dbcb8e409b8182009c218897f1da617842e0852101362bec5598b032e52483a218c5e10b8210c476945219542424c218c8bb2525026e01380c12e1225fc70f802701823b4c25084a50bc21704063897f08e2026c45d84311ffe3e1407580ed22920174ab7884f041e0ac415b84d304ae566c26c951d0d6257843074431a92610c449a87872d7d10c655c8a8f232a067204dc027018217842e0897f08e221cc427819d19363e142698e711ba64034307402792fe03042388027119210c457d8aff153e2b5442d8521158a1c6c493884f033a46dca2597232cce026a493cad5158a125457f871b10b640c46aa960315f9148657f88c90bd614844398b0306ca0dbcb9744318182009c464897f08e210c45509093153222b429087af2e5510c621880c112fe009c4938ac708e611c463f8c9f919217bc1b8887298ff2b5cbac8a3c924f232423885eb0a4221cca108b0b06b20d941b79606886321ec0608027119225fc238843106b221cc2f591b7250e327a218c0c1004e23244bf8471124e4a1c63f887306e250ec8189141115a0ffc218854f2dcd31fea0586810bde50ec42792a5288a36b463f49278182009c464897f08e217ac439836506de5aa4290c8c90bd621cc1b8836f008a450464496f507fe249c21884f30ae6003463e402792fe03040138afb15fe2b5442d8dd90bd62b1438d8dfd1512148445d8ff49bfb17bc51d8ab3153e0bb4a9c833f1bf9376657d885b153e25fc43d80c11bb222ec58197292ac2226a6ecca9f15660e8457d847110e63764188884f06ba38026ecc335153e2a24afc82ed2a720dcca58402792fe03042388dd91542424c54c9141117622b43d782bf21f62a5c2f580272d2a2a8484988bb10e61acc427819d0c2a57f46878373145d37664bf8e1f1bb221ec4bf80c11cd64a1c29088bb193d14864bf80c10d02213c290884f01824504b9988ac9c3f2c1c6b58ab49bb321ec4bf8dd9160e387c55a4dd9818217ac4bf86bb1cd6009c45d94211bb2516449a8fda9f0b0d741a984d29bb321ec6ec819c804f25fc2388873109e0d740134e6b90f625fc7358adb1c3e2ab2735d40b0d76213c2c4887b2975387e3c3922a97c3122c2af84ec92ff03044628be1066a25fc1ac92b306ca0dbc1b89709254a387c54f8a7122a628ea70fd2a518ca387c5328a4b145e008c54b4e1f9c3e29acba08a509c3f21eca05925898cb387c539497f97c20304462847112fe17842e097090afe274e8ea86b70d5e057c0be81ac92ff03045f0847113a60d4c1ae835f12fe2a7c5328a4b145e008c54b85eb1f0a3bc24bfcbe113a64cdc1af835d06a603046328afb15ae29cc52c8a3d0046409456384650bd625fa632cbe113a60d4ca87835d06223194700ced114e2412452b4c6597c2274c1a9835f01820cd40ce8f852842438a4e9c0c117c20cd44e98a9f28ae2a5453e8c6506d60dcc53292a5222e292a632ca99154223142388a2f21a22a5c2f5857f1de21adc8a08b872cba05fc3ef92f493a72f8419a89d3156a2a2c56b83d505da438451e836b06e6333a4e9d40b17c231945598a8907aa0bb4700837313a6295a700c335296537f62f794b098cb03045f08c651bfa2ab41d08e0106d60dcc7354e0195060bb455683a108e228d49568abf20362b7c8428e0114d60da452852ad918a15fc77886b722822e1cb2e817f0fbe4d8a6fec87b281637f41b592a524b14756462857f18b61abc08c92ac9bfb21eca05847123aa37f4778c8c50afe1adc357815f2a3a06b4040807f1de220d4419879b0ff1475643d88c522822e1c3ef819d082205fc35986151a1e4752632c87b281603045f086810bd617bc8ea8c65155a31fc54183a105da406cb1695b1210a0da4535501b8e2e11cc61b971698cb17ac43d85ef18ca37f6b169259254a0bb41b48a811bfa2922632cb870f5e4964952836918da57d25f0c0c108e2319454f88c510e617ac54b84730bc22a642f78a2f0b922f840ce4e1f947a2b1c52c8023868e008a632c0c108e2231443985e11c3e3194a1085ef0bd6011c427819d0d52406c57d8a3d15ae444c563501b833a0e9c173901b1476411c52b501b833a0e9c173887b0b92406cbad96d3ada62942badc0b5074e0b9c5f089fb0da20c12354c2db04ae09640df931b03da114c14a86a8a1cf439c56255b19506380452851d5945a0bb480d4c658bc217ac4629141170e597463287af2b61387e06091d51c3d5d66812819cac5b3f6cb1651d588e2231443985ef0bc2213c0ce950f05ce3e14a10975923aa2ad48428a3caeb30674173884f2a1e5456559908514754756173887b21c6406c1a292591559438ea8782e721c546e60558c21038e47527c2c8c5228230dc5c3965d081a103c8dc4e1f818211c446288730bde17842f5868128163e1457d8c81151228ec5628589092a387a7c2c0c108e2231443985e10bde502c7c28ab5147a2a2c56b8c9987aa32627c2c84f118a21cc2f785e1254a3e14a8a8a7b14ce) (q (ReplayFast.packedGroup 6 0x5a643a78f0523ee049409180dd2506030c16983f9139d03061d382e701821d3c13c96d31469030636683a705ce0bdc0609363146a3ee402386a92da53ee62f58c51000e1dec8e940c190f60b9c06046a986de1aa40034da3a842368c7dc8adea10b2af48428a449b47508417b89bf233a56e43bd8da318a23f1458a87872d8f21345814c51918a1d342bf8c509b472aac81f8ace89930b4426444e589ca368c35d8d9d0d762134b624e7b918e0dbc16d8eb70cfa063473d56c5a83235cab5fc96915495aa656c925126c556be4df8ac49c1320cc6a2ce09105932fe004800d001621344a94ca19a2e454484b44e589ca2b5c550858905ce32845859421197d328663c8ad704f22a82272c0390c761394ad78ca128425aa454c8adf1a8a2b6ab54cca12b5e5aa45528a9d00ae2aa2b54cca1284209e26a2c88112d1328663c88bd0ce619c4ad78d45154a4bd41ff88af0fd22a8c79995cd19413516ad786710ce622f46a2837104f24d8c1ff88af05661fa4225839d15b2221456d95470efe224a928c3ff24a1351633986710c76503c6a2858905ce0e9c7db80c71fe628e48568b55208e2a1c7f28a54ab5f231cad7942110b65974339967926c556be31d95af1532515c54e95cd0b963e4c51796992dad56be13c95aead330dc42f8912cacf30ffcb3644e589ca31e4a10566d91725b92aecc7b52bb229f2b16c5f100861d4c7a5867d031606047305447801200340058962a86f0d1451644e589ca00e29b4c39f21093afe3cb947a9a270e7c17390851eaa28a25a3c28f106113962728b472b9a2a541d8884d2b2d2d1e272884d10f64a5c43d8ff315ea2cdc57744e585ee139454c95cd288e2a7431d8d13145e19c433988b925ea1f7c45782b1168e36764268a9e968f26fc54b874d1ce220b4a1b8a4a89cb0b9c43d8ced2a8e2f7455644c98e9e20b213cc87b02ef0b9c6764039804e11c4a298b092c5a4da4b3c827916262a9c35d8b010d862c3c41f8add05ee139458b947920fe2a445a38d9d074e44ac07b899d20fe2a441aa87b505ce278475f8acd0e36173424a81770dfa071c0f886eb04aa119401c84c89d7f489c0d583550bda010c3588ea718be15cc07080a125064b3caa94b4785ee514ca3c8aa71ae65b5430a92272b6e183c67e8fe50fee5304ab981351fcd139655383a72d5109e635d86c30d8e1b145878b010f2e232c55383a705ce2b742c489e114422674272966d159a3afc2e68b47244e183c24086eb038e0e9418280af000211bc476827900ce5bbc09c9699134d2d1e2e6858913c228844ce846f168d139652180b5208e0c041828a5f066a071c16d86eb04b220d42728046968f1854a8e859b1ffa09e45a356af85aa078c91e56a991862a9c43d888d0ef63aecb8688b098ab02d48128c55060954e62f681a10d654da60138b092cf21aec36386c5154e21ec55d9369162641946ad9538ad2b11fc033553990f654e43158ca6aa730e7c17389e114422674b4f5369804e2c24b3c86c3161e1aec58086c70d8a2a9c55d839f05ce2784510899d26d22f74315862d2d3d15062a3854110094da63cb8027154e514cb169695162e09e4a8e93691b2e5b5430796ef0f5e019cb4c95390ee53abe2f6857f1d5d5a7e47488ed11b2244c0578301060a0d0c0ea5695917e5b12b3cc027154e21ec8f25667816e18942cd562d804e578657b8ff3154d05de2e68176a6b721648ca51e3a0ca478a11fd35b047d257e2ee895ea9a3003ca6854cf8cde533a9acc40d26b10a260c68288aa932154af054f98e3a53e28f8c7fb2a910f161e291f0ac0f1f84b609189182222b433b9606ac2b1f8445d88ad0cba199c457818d2c0f30243888cc9056e1de4a3d852d25d50eb61a283acaa87217caa141958b9606522d3c8750b4d478e43d91e28d53232c35456038ff65cbab00c85f2e1d57f644b96009793050c5e455f590ae25a211fc367047d382e7998e0a82eb215c0ba4beb90ae2faa024c8970091576eaed8c9e8593022c164549d90b65272787c4af1e1d4cae43b932aab170fccb0a54ad830652b29c9c07f2b150176006805ca6b31fb49c9428980fe0a2296ac16326b14ace3b692d4a503231c9594d579936355a02ac26f00a948c642f9230a1e70034879469b8d364a02274c85709d1578638c9678a7c71b0c9f150cb90ba432a88ac5d922294a7e64d929eabb32164905498b90ae262aad9c3512d5d56c63f496c6aae319a4b7a52df85aa4b7aaa4c6ed2e3154e609d9548a97f0b9cab854b3a97e489aa31c87b28c54f7e1aa93dea76b198c9da54b18ba23752955c57f25553dd642c8f749fa308547e84f2786fa3c9a481c41d120510c632c8430a91f155ca47545b912e3c32a14c8972851474614b91d0a47b0db491e44278112022c213544b8f6e2c923e1c7c303fa3812a22c4651a0150ee3cb94b4a66757645618aab14d23b3c519520fa41e2a92957caf1160e2c148418ac69ecf17047b385c6a55b56cc54552598bca170499985be9b33366458a522b95622adc8418aaaa41f2ae48eac3d728b53f765228fdd14f536665818adf16162be46cc8acea2a74abc58150e3952e420e3be91d6a0635d1c578501b906a3ad42c0500dad3e29aa013c84d004d3fd645688b12cba1f7cba84f85957a29ec554974f14893bc690c82569cd717c48414e1f953a) (ReplayFast.packedGroup 6 0x2bbc9248ac4adeb5bd45855689982622829f9c26f2e1e4fcc3e9800b02820e64b4491e6ae2f02f406d80a6ae1f1f5413693f2ae1b2d8400594892a3d54a65b4806697031eb4b928b809abf144c6af95632b4e54a49354643909e190ab84c2b504a122563118894adeb2c545888a9329f22982b73c3df227505be5b0816f2a3e34426cacc772506365486e56e5a17e09ca4edc3b113b5482e320920aa52b216c24b9294adc74fb409056d7948250fc45c965d280e425ab45c3d9219d56c609d839a8a4b0b9419b85251715501e3398983881622c2321c84d130615a43218a7314de29c453b893514f6501c5b08b3f203235ee205951e96c335ec0a18b60aa3f0504b0e951eaa9b1024a44840b001a5cd2a8fc07f0ce6487cb7152978812102c68b521f8a2651f26bdc7e904da56c42898778967f19c40b785110fce2cf43098eef2e4a0e443ba4643930615a41be8b3f2d5a35ec311864320b736dc55946438c46190c6db8ab48c87190cb514d7bad5a2af4581921f16292cfe4c18d7b167e3c0482d90af10ee188caa6505b967e58426bdc9830ad2416c85788772a3e4a5c6bd8afd2bc257fa94bcab72bc2345a6bdd51f0c460ec46bd8895161a5784879505ba0b6260c94b912f166e2bd259fcb3f1d76580e7779724abc310243f49262aa3f19cc81246438b96188c43a951f0c863052adcce9d217e4984053525b865a496c199551f90ea47247fc89bd13fa305465882ab24ba24aa82dcab32832329a657c89d11320f4c3d78f46971721d469a4983833a260c5c5905b0a9a155c65796d7033a260c82d8b8b0a9a155c657863b2a3e52d4ad7c77b10ea5012a8fc81f2b7247246708af2995f18ec5858adf15f23f6c31189bf2a3e2b3c2f8874d195e13b282dcb8b130606742b4907720b65b5c0ce8983171615a483b905b2b5e207e57d84e3103d56bead795b9ac062ac2ad7c19d2d1636dc76e9672a0b7416c55e50778a2241dcb6f505b95f2188cad74f2fa84e2be47928cf29717260c2b48b8b0cfa3c4c74e818703160634766839b217e18441e8806302c2029c7974b8b930650840ce8569204a416cadc95e12b962e2cb6bd5471b6e2ab25c5cb8b2d7f2ad42718db69717509c5c5968a97571c5c5d5568ba83657c66708afc971757c45588b8b15e557c631186412be1580e90a8ab6abe33384a8d55e198ee4a0c856936310ea0ccc3208970ab73409457c937d157a188cae595af8762509c447505b8ad240944c1819d2b5e56e482d95cbaabe1e6c74d88f31d9a4a3a82dc875280a416c3c096732a3556e668b90ad26c627fc86e55af930606742b48b0b15be2be49be94251606188c67897210152548cab08e6b159e528484ad0951c0d55860d8815d251d548e5818b0b14c252546a590958ef6557a812c07f0282183c309852b1d9a3bbc31c839902c62f24797cca10a2e004c1394ca18a2609bc03c4983833a15a4a1f88b92cba260c31d867300123444006800b26c600c41d78ca11e5e26fca23874d0be235da4c1c8b9287e22c461b9489081600240068953130e50f46594939ad462b52379c5ef23ed1bc6ac28ab28ad3409456e945316122a9c58c85892a462c5cae488810ad21bcc44c4569a04a548c58b8aa7007229e4ae4885116322c24a298b0115ba16244408ff915ee27845108623126a425444c8e890f9623d449c85ab13061bc424d8568aa47548c812803914f22a9c4289560a0db07e48365561960254ac43d9560aa572304a95965d1bca5c34b72556195ee46a4589552b918222c4b2e970caa474094b2c51e584b20954157821ea3a7213c53950258072067241fc0c71fa91396206966c807300e431d80c128a62c2455384e50cbe196c32e94c1162e035c440883f204a1aec3618b01161e43144b48b12a18b232c16987970faa20b2812c65d162e22048f2483f818200e4272865d154e514c31d8b17207e2aea272d5e1018300e427280c1107e2a8435d8d9c907f20fc32e865b0cbe18ec81290c5074e474c583888d0f0e26428e9cd1115ae232431d82f704f20b4c51e910d15160d6442683f91bba1a6c22850c58d7643148e9884d2b5e2b528e9c8c928420bdc2f58177234e2134b018afea34f0dbc71e50c58d765b1a812c83f0cba508431d90251616572c44e50258c761974a10883f0d765b1c426956111393dae9168ab68a4b1bd461c40c18072139432e94210cb6197c31d80c115422c2c7b58ad728420bdc292827902ee28f4563902508e626464268afa8a4b2a841d38b0b110228544c889d5160e27ecb5a95f11a56418c44e85250f763db27b5d03f1569368e3a78c7e818300e4272865d2842196c32f863b01822a6455492f51b464bd4a2b8a9905ee516c8628a97092a17349a092a506b20fe47b550c5a8b60bdc0bb96be9b472aa46d189bf152d368ea2d96bf152a469c62846958bd64312060c039018213920bbc2790e9a474a060c87b05ee197c32d865d0c76368ca1080c12b721a540bb8ad50e9254aa0bbd42102ed1a5643d88c92842327ca91836f10e61a542f5804702ee4d8c16784511812095aa91c3a705ce0bdc0a89522ab7321ec6b98d2b13f64294315878713ba266450e968b1629030643d82f71b460b9ca108279018256e4b69c84d15a956e6a108ceca3a717ac2bf80071f7301148fa42799192327c0d583710bde))))) (q (q (q (ReplayFast.packedGroup 6 0x2a548d88ab492bf257c5548a7b05ce454a4afd20f2946027c54e8a95152e257c51740e980ae03a4a7a85e52c5f213492454f581d253d44268f012d5a58bc90396f4ad47374c951c6132546183ab17c0e9109a4924a7a88d300ae39c4427819d22ba18ecb178a9328630b94a18515d8b8248dc672915ca9eb03a44698057109e2134b569249255e53d4aa3d547160553d67809206a55f0d747275249a97a4924a7a8c13255d040e01d8102ad1319ac33785b918ee33d2b2fcb0514ea352c52d55458cd619bcaa252678806499ab17d493199956ae19b833d148d551e53d90f91629545e531962f151948ae55c922b1565492ea8b8a7699870cdc661522f95122a343be8a8e9d87078c3754d5f82861e240758403014e0e540b080c4999b5a24b10968919c258f2651ca4d1f062ada5bfc5bf0b8211842b5cdd30c2503a642780e882df100c202805c81d305bc42696ad00ae03a42f28b7f1abe58242b58eeb194619ac337920700161dec9174ca396fe170491b915d01c64a0c5a896030c164acc3074b51a90e59143c5c29303dd15ae02b85e50f16580caa385c1246e182c30780ed25664a0a074c16f109a5ab402b8b51194603a4b04886b0ad619ac337800b249648ba2b5c0571756521c2b581ef1dde40025d5d6030c1e182c0a085112566447a2b5c26f0ad647a43b9832b0a220afc3fb40e980ae21345a88ca302de55740a18bdb10d612d46668eeb01d218ec6cc40e980ae050c5ed90010b8e03a47614b51909a05bcb5680571abe2eac9258b50aa8f19ac3379617299f0a540f7525d8b7e3e8c3054d5f82de2134b568d5f24971dec123d2071dd505be469884d00ae05bc2f28e711c9e0d746518b7f1e6209bc8ae866b0cde002c101959b038a48bc3d685330a6e091a917d47b2ca945762e09237204a03ba5bfd55d02862f6c8ae866f16fe00228aec14317b617045ba90251d873b34b01964525053666a4994f682df2134b56862300ae05bc0238ca31b323b0c2e4886b10ce45743bd9207245e2c0a8aec26f001e521c8f487732a1214443fb8f298566095a761c00f00ae2d44b018ec3200219ac33784b51e513b0e137835d2d56081440a959b0cd623ca6ccd609175655740a18bdb10d6219c66691e513864c6c9104ccd81d6100c2028c77065d328e2898d5f2c06489c3089469027609b43bc82bf18970e4c60ec29707a12eaeb04955d02862f6c25a85bf0b8619bc9418b7f84da51ec910894f852e2e020b7c84d2d5a015c2f48373129e05bc5a8877b240e2c2c5818e07159d2d4613791e90ee614447d187f7057e59542df4a1581ca312a4a7c5131abe580c91386111eba51a47369561023e16f44f388e58a6e12220b7c16f2c111e2e02b8d5f0f1609bca4391e90ee607bc28887f7052659123c5c5e52c124964a6784032ab91e267ff80e506be3e1c3358815235d190e604832e899b00cc01a832e807b11cc2eb856523ae1e243c58b99099a072c01e88e5199905be06f81430b862f6c25a40578ad2190c02b816f117a0fdcb9088b1280e2b6c33895471b065aa23f9c451089605740d7416f833a015c569884d15aa05bc95f8ad882df015c5698adf0c861fcc43a87fb15ae213456a9421138a10742b4816f1506253c52881d10e32402c19c81f9045248ecaa48e8b0f920b223f9c057109a138e56a8adf2d462b5a02bc84f0c86015c46387fb0ad2138c1fb96792cba22c4a038d110c76365485689bf21da511cb4c96d689c721342718ec309c6190c02b884d142a509c6ee94210b121fcc5378d35150d1fce31187f316a229ec7928e07159e5a64b8f4b518c8226fc651969919621efcb914a158ad2190c02b84e316a2213450a8aef17562b0a5a8c3f106b20cb4195969919fa42641cd90bf1e2635a250ac5690c860fc41ac832d018e015c271884d033a28547ea8f251c0e2b3cb4c8a45138f02d44e34a1595fa485458144e38ad2015c42687fb28421d7c0b784e3033a162450a8b5115de2a1c35d8d34942b16242b4864300ae21343fd94210ebe05bc271819d0b96188c3f98b7f0c46172c4638641137e328c3a68cb10f5e3df416c93f500c60f0460e9322929f231c16d874f06de39ecba2907711e6183c03280610f360efc0a0955f106a114c63b8581203e06ba271c9d5142a2bc45398b0b09c62a2c2e5887505ca3f547e58cb11d16305418a8e8d129d2dfe5bf8f932d32291260ec3d31839328e6518a69159e2cfe43a925c8fe7172c5448b030c8243b451d96992db105be321856907e20d64195832d2d1e018c03287992b564fd488893d90e9e39ec8ae4057909e2134321856902de015c45e83f71162492c457863b0ce21ebc90c87f32e520ae42c48b3f15e229bc5778af5150e43ec8288ac314aa39c4a07965e967f3c041fb8393073a22520b7c84d0c8615a402b88bd07ee22c459f8b61280e05bc31d970d001a42b49418d95001226fc8768031288e425c1b885f128b9015e321884d0ad25ab42e58623033a015c6cc8eeb2e5e5c7a02bd6ad00ae5cce1ac883f1835015e02b8afb23b22c1a02bc8752b0e015c57f925d14ed5cbe3a9972bac5a464a60ec87518395ca61ac8a06ae4728fc8768a8cae4350fc45c965d280e4d8ab8ec3dd10ea226c5f287cb2cf55c666598b0caa5b2bec5598a5715fa1c74a96570f880e27ba924caff15f6) (ReplayFast.packedGroup 6 0x26ac5815153a492444646382db0e9e5d12715c08100fe050403c947d04e614ac7d64d5f80ae49ac0aa803d2002580cab19609111355740a183f507e62f6c88f43ad8c7204ec3098f670a2600ca0aac03d07e2015c1ac8c1b01da3bf41958f87109a055433585bd2b864864ab782af056a498c1c9839b265e1824722846308a211e4463924882ab055401e83f1109a0d6402b8f87183603b4444832b075a509c84c8e4524925284463844d12e30e74b5448898bca496491b902900150eb6b4780650a1623cc29c91e92221055602b803d06b2306c07683f11dfa0cacb44926713de31dcadd850d0956184c305813b0c7214c429a85390aba279c31a88c705b61d3c41a403d807a009c31d8155109e067402b803d004e19bc33583ad06fe3e148a991c9241d0dfe072835f06fd0eb6426884f033a015c01e80270cde19ac1ae888904120caca7e8889075a3e14ad7947a9113105cae1478985a2190e1048256875b03941bfc6431f0d0556a49815528b638aa0aacaa9157a3e8457c403d807a015c1d6819d109e21341bf949302aa18ec335866f2a461e24a1384d28f1318ec84a887522ba188c6db8971195e26ca0aac37f109a213c02b81550bca0eb401e95cb206225f4a4a437f909a213c0ce803d02aa1d3402b85e5075a1e24022951b284e0dfcaa284031abe55a425084f308ca2224585942314c12226b54940507622224b8f55699aee3cc42de95a286ff213442785e524b248dc81288152c2e270c1bf81eeaa375c34aa295caa8472c445818719192925f6311897ca30755a41cc50958a2651a43ea918292e321d44b8503d83f230e20aac3ad007a015c0ce884f109a055484a942720625284a8d85e920794256a11863b0cd619bc84a9523aa464df284ad15d212a5afa0aac84d007a5c74a1394a12d56055455a56ab909a5aac0ce571d909e015ca11866b0cde5c34aa294690016002443584ccae1b100ca8154b5906a20ac15982dca7f34fe45624ca3956a328c53f53f9958e57445279233150140f61d6903d109a4fe281ed493296a0f748e4903d1b6629d2b55c3b12d515a8e3df86c30e3e44829fcca7f146229345598b9b14cd457643a8ab117ca2a1a78ec1d11e390eb601e8057075a213cb5196ab29962a4c8ae94310cd619bc9fc56abad46015c01e83ad109e532cb8696aaad47213402b803d075a179442796a32996509c8ae866b0cde4fe4b8e8fdca7f31794427837300864ac41689561203e398409282b501be4fe4061515d8bca213c8ae92370b7e17041b990250942037c9418f3105a2080c80f571d8c465c74b8fcab319662adab8ec623263252d4acf8c252daf1e0453a56a380ae00f41d685e5109e0674a65970d1fba572c31d866b0cde5b5cb518d16ab97572c91b85c1204a4a0ab86c5e5109e0dcc021970d2b9648dc81292b0ae1b010c335866f2562540c1688c09203d532e2f2835d2d12532c93392372db703b4941497192e25572725cf3101de392ab6bc87517ca52d63118db714c50eb6427803d075a21345818b0b159e381c3bd94a100ae508caaf94b50cde4df2b55d43115250eb642783acad53223c73a96730f02506240fd4f30c250eb640f884d007a015cb549427075a17a40ce951baa362ad4acf8a8aaa37546c0aa959f85ca0f7419b8bccaa372a245408f451c0d0eb6acf94931fba53d4a13822100ae0eb430a967320021efc60143ada9260eb24bed51b257e25f455956a980ae0674a11866b0cde5afc84a90ad2d4756bcaaf50958c4636dc5558ab3212a345aa11d5cb2d450eb61d68ab32846299a4b6c1ed23c90eb698c86bb2d520eb438b8e0709361e4c6db89f1136225b4b8e8a62ad5336dc5155319951228ec26f8a70903f213401e805706ba499c42796892d464c6440f55d995f64afc582531980ae00f41ae9267109e5a24b51884d2bb24c62a65d68906ba33d42e38f67065a081430984051812050ca65568986ba499cb449544ad4741dc812911ea6332bbc561931915e55a261ae92672d115766aec815582aa2acaaecc62312fb30946db951b0f0229c21d6c9c1140225f453483ad158950c6a188a7a89a7134cb10889cab6716fc2e08b7f094a5a8aacfcab5151628f426f8a72a9eb175c2ec8a32a66716fc2e08fa30ad53f765588a871472137c5374585856a0aec1c944df85ca4542269cce1220503a627a84f30a5e161201ec03d09a603a49998f80807b134ca4980e9004e18ec01e884f1372137c5548fd91fba2be27a8ca9d156228e49b48a6e9373234c738403d89a603a4013863b00ae00f47a889b9266703a4013863b09a636627a8d49310a253dc7c2403d91a60884a4980f70bd20dcc426884f10e65ab4389803d13732c2c58a96db160525d69998a9692bf2bbc57a8ac322ae2bca26fc4df1ea22a5226fd59f09be3d44aec403dab3e00f426fcf51154900f67a887b512ea26e44fc8a9714ca2a7c35d803c89a703a402b88d32b66257c42784df2ea6213426944df8bca03941af94f50b86137c439495f80ae5aa42f495b301d2009c31d884f12bd5aa6ad98f0501d2009c31d8057109e53d44afc84d12bd56ce469805701d2009c337866b06ba2134957805d2492082419780e5008e0cac15b82b1057e51ec3bc824f052a18245c054f5ab6603941af94d128b9528e63b935ea41f2a748d88af0a2a7)) (q (ReplayFast.packedGroup 6 0x40c48858962a063232464f8371035617bc8fb90018eae093422846f386e206ac3794ff584ce3f9c3bb4f6786ba33d4604832c92db337c52248cfa84253da0ebc047112a2eac31a94211bf21c4c467932f00ce562c16a94b904b2075cb0448cf80ca140c4b6805d07e609a44674f37919206ac2f786b29bf337747808f371bf22bea79bc93912c6304c9ff90e69de30dc40d585ef023d3b862c48a829d5b18bc99789b307ea0fcc02e89b787a65084b7587af1d563bc24d9d51d2d723934779493992722b5a4d2cb75244e5824137803d2d1e3ab46178e4d0a661ebc1ce83bd2aee3bc42f78963250a1a3e172868e92c728f45208935147525665ba860b2b6e23cc779800b00aa591414994868deb50844ac89af12c600544aa89b71366269438d87b5092a16245c586f51dc13c7628992272a3a47447b14e4b9e6e5884b1283dd1c953bceb048513244e18bc2448ee713ce5bf425c4ef196162b7c56790fb16051bc63788ab49c9724d45594d5782da1092636d53504ce47441cc4bab96165a6c9438b0296a3050430748959526561c54547f38c060504a26961d00f1180e03f8081243d0eb60a08405217e547430140579e0254b457f403d80ae000c336802721fe213c01e821b11723fd4a9f88b0807b19b46ab83ad10c65b044588409080e2e2401e9750875b02045ac840b2a3e5bea10dc081204900f62aa881e8007015c01e8003004e18ec335866f109e213444a85e5075a231cb4c874d16a2001ca4997390436548404f82d3241e57345258a9f14fa28bc38c8f830bb22a8c3ea8f7c875b2134427863b2e7e01743f994932d5a0eb45548b150c463bca3f9c5e506fe0fe4196832b0b7a0824157804501d221843f94895909a213c0ce80570006009c337866b007a22545a8949316fe5ce404f8bab18da2a7a5d5d739013e2a5c5258f1d153d2dfe463836f000e0b6c3a785e91c12011c7784b51918e0d641bf824713d731dc9ba4895909a06740018894935729cc53d929b14e12256b56862313d635cc84943ada8b65682182c0b50609091e16983f90fe5086e97a937d236234420aac2bd0ef1000e01e805702aa22541d680030bca086c335866f109e213412388c72d321d3402289ab1c96002c13483f305a60e4c99783bf175639f24d5c66f0cd600440a180091aee460c2de951a848f40c478082468437015c00185e5075a509c0aa803d2b6616fc2e0969901c6213425284a119ca4a0c780960907e609a472c839280070eb444a8155007a015c78280030c7619ac33789ab118e213c4268b5104362dfc008946907e60b4c7b382c11c12219c434958b08a24cbc1e0838f035e141c06181210c2216f49fb4f67a9261ebc7b34b7f896a40045bf4b5180160fcc1348393073a2d42800c8c7028600248c183f305a60f041cd82b91c12219c43485c308a2037c0d74f67a84e2264a504b7f934a258c4a6898712aa5a8c4d749aba84e524cb264003912a055401e805720023bbc427884d03de000c00789ab07ea0fcc10e81c50722184c7b38fa301de17a42df49ab8006004c1d6884d112a0554427803d1356231c02b9001213204eca798639091612d42ac854b0a7220ac389903116fe5762888c99513b2286447b4d5f931a274450888f68007015c0aa90011dde0eb401e8d5f07ea0fcc88f827300061fdca5c84ab103d000e0a180032441357e1d6884d02aa00f44d588c700ae4004777944d1c5642643fb813b29e618e424584ab0a7214c400682d32e8620c438987af2bce3774a4986f696ff52843f78afd14ea296c78e8ac896a3509cb5494a093570eb4b1749578a721ea23fbc0370066171a1d6c155007a015c1d685e516a25a643fb866b0cde42544ab89ab1e611fde2e0923716fe374c3fb9099001e0fd40774b5180ae0eb42f28895007a2d44335866f12ae213c426805d07e609b4931968f2432019428581ef0eee522c29b969125192d462f285bf0b82129425087f704de4fc4427884d00ba0fcc5a8926329ae2eae0f78f3e8fef4524050955d07e62f221d6c89502aa00f402b884d0fee0eb4335866f212a255c42788891357002c1f9950291134a342f4888892af19bc335955d07e60022444c94d12a626bc4ab8b9b12b10eb602b90011dde22241d6801304de4fcc83b81ef096a0714a79821d0006460a1d6c057075a142c3cc881f286a00da3fbc84d007a015c4d587f6875b015c1d69000912b213c02b803d06de05544268bab0cd619bc44a91110bca1d4c896863500ba0fcc1678d5f22a609a4101875aa2a7392c0a190bf073607b4b844d5f808648f412b89c3037e357a888c36f2492001c16d874f0bd2011c12b8259181231dc15a82031abf4c6c1c9489580ae2eac337866b109a00f41b78d5f0bca44b4b56805d07e609b41c9968f073a142cb05877b1129357e02b8bab0cde19ac426803d06de26ac00382db0e9e42542f4804704ae0964604955d2a1126ae337866b2d5a01748ae83f324c626acb2a4bab909a015c01e836f02aa357c8008bab22a5357e4268057007a0dbc0aa85e50ea648dc89685c12326374c84c83f507e601725d5c057007a0dbc0aa900122221fde426803d00ae357c5d5826f23d23ab43b9851107e61fdaa8dc0a707820312a11c33b1a7d4576b56805d07e609b4aae96090a262d2c3bc89ab8ef61ebc3118c25162a) (ReplayFast.packedGroup 6 0x25b47b386312a3a0b5c75587af105a0a5460e828b04a60e640a093ee9ecf26cc3a788c50c1e0504b35841927de1acc168928a99eb26cc3a788c5109a213c84c8141027659ac25c910b0aee457435b951d10d60b5c12c82951d6912e61689285105a39f494387aa841f00f4426816f013618144278cf5041e12e41e98fab0c2a3d9ca504fab8aee020c462860b220e15549b64f6798de508475594431683574456344b982de00f4426809b041e15dc462915d0c2a528401e816f109a026c1078cf501064ffc5a0832d109e181425c909896832314434886b168112e66378cfd06be0cac0f88faa875b16245af409b8e9a026a107c19d109a181401e83ad19ea3d9c201944d213205bc46284b921d23b74b358cfd10d61adc35983330afa181c107848908c600d2874ccf5109a0674302803d075a3d9c201835f205246bc19580c703e24e4c5858adf1fb6538c8748acea7272134637884f1f57527463794429ecf0034aff8d170016002468890130762261c38c81d106861e0485b4cf5807a0eb40b788c5109a1d3c46789b301361bd42bb8f67028659ac67e86b519ea18bca8e820509120b5cb7e88329ecf183c309951d05ae319a76ed09919fa0cb237ad2831ecd18160b79421109a213c01e90771de6181481082670f36557c3b987af0dea26cca3493f718db3acc3f949b3918a1d3c6fe46f5a0ee442ca1087f32dde0f4c133879b0ee625b43d78eaa8c0b2134427803d2e1a0eb4006928318ee12ec2438f67065e4aac1af943482df5084426884f033a00f437a816f0c76196c32f805d0c0a26cc46788952aee0b9476e94309367509cac09008919f0d749334605909a197c32d805d109e26cc13686051f5656848b893d88c0b0e4c1cd813b0c0a182460e8c6c82df21340ce88cf284e05bc44a82e51dba43e658a8abd166e2c0a76ecddd284e50845a8cced127105be46786350dea5084426819d007a0eb45a883d3080605bcab78edd2b0a402276ec03d109a05bc2b985eb0ea63b740a1839121f258242a882050c16566ca8e4edd8c1e184c63e855109d92d4601e83ad109a233c31a86f5213251345a88edca1f315cc2f5884d2aa20f34303910709d93b760ce884d2012213c76e5009962a43e45814edd9e02015cabc8edd2cbd2d461ae9009272627bcab79608919f2134427803d119e3bcc78e8b512b420afc9ecc7ad052e3b9c959d2b323053c767799099289a04ec9918f1d183a5204a4396089de7019431788f29cd7010c4dbc37328b9233e01e86f50bd62134a10819d075a233c1e9816f0ae656dc28886150c5e547477395350f5e2e243bd89b71d565a824dbc75309da11946128b0b162a2c0c38a950c919f00f41d686f5109a213c84c813b1cda233c4db95b70a2218bca8e9323183a3d8a4dbc05d04da498c1c992192ac5233e2f5875306ba4024439832d2b6e1a9c7358cfc8deb2134a10803d0dea18ec32d865f2956017443a88cf2b0226ce201926304da4864618833306560d7c78546f5909a067437a8bab284e3c046098b3528b51bd601e884d109e26cc37a84b7097226dc91346f5a7b23bcc7d58b512b42122413687ad052a0a5c4f3948d24421bd2779d44d2ad23bcc4ac8e4d1e8e26dc90c948aa7b34f647d58b512b42122413687ad052a0a5c4f392212b394f66a2695691de625641378f472a3a26dc90c959a936700f4426884f075a2564318951d04ce26dc0b789b3289a3074a408f1d285526dea8e82670c6218bc4db8511136630743bb52e7a7b23a6c3ba4fbfab0a5bd23adc75b07260e6c14792e69c97509ca4988951c962c2c7df8b029c97524c72555a3ab461deca9a8f009f7323242f591a7193e3ee2947c5790d324cbc165928f00cd56c64e180672be6586cb04956f00b956be9078939221a258aad1cc251dd5092e3a68e710496442c41988350572312e86b8c4aa49345c49248418a40b1d34738824b22161f544194fab8c5e142cb09917108320adc3bc4c6da40a3eacb074b518832197c0a08b5118da5bbaad0d47b2a6a1064a8e865f11e5561e1ce8e74ab0b304c7555579ab0a2ad2abbc5eb0ea6010c6fe837323ea1ab48fb556f8ae6127ca5c9550a3632ab48d88a7eaad3197c3f95563a89a020c78e807b2917522ca8fc9d7283b56c4a405383a12e4d8ca23901921ba404c06885cf016a0cec9c14c6f98de547c5624c65a5fa1efc6324bdfa83a37745ef956289072c2c56f8483159d558e56a8b2f15f55516adf8afcaa5b5374597541da83a2b1aa90d5db0cbe1bca354c8c50e9e1aa46fe8046aa3f5b3457d551b866653de67e839aa7f3510c9fc54a1a9c65d22a21cbdf288552765638abf2ba25272a1ccf452c7a0f74a1c5469957a2c0c5498a7b14c20ec4ad582e51a5d45768ae85ef0d5d487e31d865b0cbe487aa2dcab5155a2aac87d8ab2a86b425c80995ff288e008c80c53ff85ba0a141478392968315dc75a86af2a3a47445a053f7a02657fcabc8d10a6eb0a540f6529baa3a5712943cc1d2c514a1603f8083057248641cd839304a604eca40496d95be2a4c4b68a7aa4930ac4419521fa6c6511c2e68692a41f2b7c549910d148946c68868a30a3271e5caaf515d8d6a59ac307515396ea09a412f95c500f5442e68b936326fa437484b923120311a4e9b194470d263442165c2cb2739439ea5589390b12))) (q (q (ReplayFast.packedGroup 6 0x328c5c6930f08ca213c2c94c3995f22c549018b108b2738a476e95471cd6545c75686bd18720b9453b8593148d30e63698f492b5630e2756cead14e939ae7358a889dbb38a49259009249648bc7358ead0efa2b6c57a920b15713ab655b963d20f139ae559941b15fa21f45f24e3f975621340138e3f0c2a392c5ef4e3f909e38fa725d6031d6138fe42680271756322ca5e87a5284e36e42428b7500fa38fc9a585510a76183409d806704c625c41c94e3fa97a3c04a138027194638a46da94051fe137e66948ac89b6b36d461d922a9b73020c04094b90c1536d65418a870c823c8267aca7105ca2a220bbcacf02ee29ea651c21319d6105419585551c7d322e5ba87e3244e3d1c03e4bab909a009c427944d204a2eac39d8c8b2c063b34632839329de2cfc13490aa9757213464586152c062eaa645c19d109a2694a13961098cb51343f9896f001a002c01b892697572eac5efcf01184a52f25d5d44d109a009c3f9896f16a300344674b3f8e1e1c2415e87f4944f1cf4105870e934b513442680270fe6489c467873b124e00dc4accf470fca002a493d38f2179233e25990bd0fca002c856937d2bfe476400a48918fea45923adcfeb15f118163028adb15fe36d456546058c0a1eccba44605959236e457e44c98e1608440e19639263912e638890bd038658e2241cab71e065512218ca871502475c544427995aa2c0ca0d8f7a84971c3c90c870881371cf42598b8d0135083e2aa85510e1105be38585590e1d026e25980350e1d009e01e809b086222ec32e9141004e1024205819d109e2134060965d186e522400695ff001234440b7898713661e046a590128183026c426884f007a19740139141081622ec4568b89080e102487f8431041e17acb5280c10ae61f9c2aa86af0d6e1e94309951d02860e449f6838d2cd639ac1718299038e07ac009848709da1c4c7808ddd0daa015a060c4072816102c204928300120304735816e841f026c426819d007a197445d88ad0f5e009c8a090ff0862083c3f385551e02182ca2d86151b09083e2058409288e57fc68890fb26c5075e481943682df102c20483d3203254946ca40c1881610241e99019252e36546888a272025026e01e819d0136030432c802681372134427803d013619642f08ed30b82092c0b788c903ae48dc94096a525060fcc10741d78cb21704125925d1f4618bca8e932f21020e4c1f883f32666447c0d5854b0d6d05be01e809b0cb217842e0884d02de075c3a6892683af026c01e85e10cb205bc91b85c104964a0c0eb94931da61284426884f033a09e41e993ef22e20ac424195b31f7e1d4c1b9921a89073bcc81095351dce018460e92b284f3225432c85c104964a0ca268f1d0fee18d4a1382690eb6080c02b96f52b3e55e2125c141031242620ebc84f24b2532c07688152c2e275ca8f839282df026c01e86591da6122c2f085c1109a213c0ce925d1f46185431786312a3a184c840814102de4ccc0eb89b325ce31bca139495111e0ec465141d78c26050472596a71e3905be01e809b0cb23b4c7d186130282178492e951d210218c430a85c11ffe06b40b788c525ce1adca138577223e100c65d839282ef2c0c5308023148905be01e809b0cb23b4c7d186130282178492e951d0c2a21340b78b8913c6553a0b7c6591da63e8c2f0925d2a3a420430a884d109e0e4c78e839d284e3c04448409b909a213c01e809b119205bc0eb863b0cb6197c12585eb02ee225402e928f1f7221a4ac5932f0c5e1ae40d595ae849721340ce824b07e657fc9b1937d1a222cfc86e424b909a213c0ce824b0d5209e4a1a95030905092e873889483af026c01e88c9109a213c0eb85eb234e4a04b52820f07ea0fcc02e85730d5e1854ad1951c841f4cbc84c944d04960e4c0a0813b0c6a1e94ad841d7813605bc426884f033a00f40eb8f05041e5484241907720421e6c125955f07ea4e0a241cc6f09062f7c6328a5b25e65512125cef32d1d083e426809b02de213c0eb8c6f1e0a508401e889521aa3bac6fc8ead041e0fd44d241d7813605bca10884d109e067401e86a9112a0b940eb83f5041e509c6ee8b511755083e756895883af00f404d884d109e1aa41b7816f11924264a268141027640c40eb932f00ce0b54b9341d78c5e3bcc0eb860a82df00f446483f106b2306c195820f02de196c32f95c282df0d641f8803d11923b740b781ab0bda5a94997844c841f0ad4157839b08a206ac67e416f86b20fc401e88c9109a213c84c8edd1cda327c0d585ef238e4004092409b909a213c01e816f118a026c32d865f041e12e42f5874d0afe21cc8fa924904960dd408c869525d25472125c74d2492481412544b9841e00f404d865f0cb618ec0b79421109a213c0ce84b9243e548c43a84d323fe540a25cc20f007a026c32f865b0c7605bc462884d109e1d3c4d9804722160b4430284b924924fbc8b8857d04a6132414a87aa89730b443a7884d109e4a1425c90d709911816a10950307a635744b6420f807a026c32d816f118a083c2f5874d0afe21cc99b91f4841f00f404d865b0cbe083c31d816f243e5c34a55884d284e213c63794212886322c563420f919e1bd204dc16f109a213c01e86050136083c67a8c6f27f2525267ac20f007a21340b7809b0c0a2314a10884f0e9e26cc0238cf507a6) (ReplayFast.packedGroup 6 0x21343d281eb19760a624d2cacb0f662b22302cfc3160510be6388f011c52509c3029625100235849fe438d8436009c1c6842f0e762694810886110ce4c4c0bf800b2c660a544b746058c0a3aac53d49a58fe62562217c38d04de086c013902100c20674426842f07a638ac20283f502820e641ce8b5b05261ebc0e282070e0e3b4c7148604885f1fcc63282952c650e36013838d0e761cbc39e871304363bcc810884f0b0601842178c1d018626945ef87e526e23bc4a1a4c1d96ea5ae400491d112dd2f7e4d287af0fca345c006901321e6342c00a49a59dd2144c773442fa0420184427807f0c0655a403c8bc902fe031443085ef0d6d0e3610d80271de640844278061085e01fc301956900f22f240c483f5018a0e342f48c00885f38aca268c651c961e7c289800d0fca3b9a1c6c02704363bcc427902100c20e34714826700fe180cab4807917920f4c0c4817f2d7203141ce8b5b033a21343d7842f0e1e12cc73086059d562c5455e8a6116061e1c884442f833a38a40f88eab134a2af21c6c38d1c56319460e9322871b1014ab4426382860e345ba421b804e086c39a826317be003c0098c8d0c0a02043ec8c4502de316438482070426070c9a58f05083203d442788c7106610d4217842910e60e64b9b85f49b731c1c4174db580c63b2a5efc02704361cd430287d9041e1c2430984ad2d65181610d8263004e1cd43024b4b9dde18e413981652441233e7148bdf29791c0e2888db88437098c73583f11696086c1e9802724e2233c4268ead0e76219ca5e87030aa216fc7148bdf97be57dc8bb96728e07009c39e884d1b6a1c14381855c9d5b49ac938802702de083c103860b0c2a3b745ef4e6b9696086c041808104c6009c20c821319ce05bc39e872f1b6936e63f18b8e9b6b213c30586131dde0e4491c4d8788e63c5a673c5550aa233aa5a5c21b0106098c0138b4b07e2339c2aa820f0aa24592673c21b004e233c30586131dde04ec0a1806700fa36e423e84ad08c5233e013884d119d2d2e01382630436213c0418081083221344678db902862dd47778ecd22f9233e75885112c06182a1c6d6831b0d086e131821b071a0fd41f9800a871b009c467872f0e7a086c5a58013004e213c1c6963303de01947778ce69697009c467872f0e7a086c013884f071a002cb1994cf12dd233e13180270c0b38ac1fa838d909e409210dc263004e086c1fa83f31c56233ca77421b804e086c39d872f119e52f43d282631c36509c39e8f05109e07ac5a581410276050c1c68e6d29de30240d896270806552c388886710d257142459397024a18547bc8e291fba18146da4b4b804e213c131821b119e386c309860f0a563bbc766851722fa11844d18890919f009c39d872f04c639ac0a081430722233c9139603169539ae013873b0e5e098c309860f0a56144cb01863928f6058c5e48079119f1fdc467421b84c6009c715884f043538ae1258c0917121c2a70dc2bf0fe9269683c8a9293470aec3884263804e098c39a89a5188a268a4d2c263289a009c39a89a50102020c3ec816f041e316438484ad0a9601f410381c31cce0e6c09d8e1b118e4cbc408882a9c371cd49ff8e1b109e30724d2c0270e6a268e4d18e6b118e51340138735134a392c6518eef1c56092c00684a305a61f6c70449a3804e1cd44d18e6b991a507c00549a3a89a009c39a89a51c96328c4d1846128fa184c3ed813b0e1618e415785390a6220ba725c035006e1c3a651c60b0c1e05041258461006d2696a268c650f9e3a6c774813b1781268e77780270e6a1c3c38487db243209cc0a0884f0b273b341cb4263804e164ca2682631346020425885bf0b8e17a4077835906562134433821324d65bf438449a3804e164c131884f109a268ca1389a521320504a77963304d208441c9839d077e07bc5d296a9297926960138263289a213465189a3a89a009c73596030c16489c3b48f470fed098e0138593289a098c77789a50102020c4268e4b1b723bac0b7873d0e760b7c75694e513460dc4781c86108953bae0098c7d1cce081c99785311d5a3b76253930e9d5b509c4b894bc9b73009cb138c8ba4d62cae2568b2a934b098c4d2884d18733c04a138dc296a30dbc10582cf04a1269613180270b2651343f989a52c0631944b7873b16a126963978c650f3a5a3a131c593004e2dd44d28c8b1b72509cb13884d1d5a183409d82630e7605bc733839d2d5230e2242d6731849098e3d29427297a12144b88e670726098c033853b0a9e152c3884ead8106155410785030aa233ac39e932f23f61c424d2c0270c1e05044d2942729de454c1c98bab909a52a22c9c027109a164c5d5944d2c0649ac76e808109623ac42df85c71d5a17a4077886719d13b760138593289a21349358bab2c0639ac756884f204a3b3493994ee9d5b3bbcb13939708c614ac31c96491fed39aea2687f312de38fe006800b0fed2eae5ba860b0c1e2eac2588db90aaa53cc67587f697572dd4307884f027605045d594ef22a60e4ca40963319474e5c2df8867167d2eae307813b0282182c5ba92270a161fdc9918b2da90258ca2c9cbab0106020442680271c7e1cec2538c590a9e164ca268b2d00262e3463e930e965b49ac59645939756009c04180811c7e1cec62c854f0fc61ebc0b781f1094e21345ba8db900fa)) (q (ReplayFast.packedGroup 6 0x233e4d18e2b049619f425785b72aba3cc4426894f00151826013884f0cb2196c304873d0e5e1cec4a78f0518ee4a0ca1a93af0de5182632d8e2b0496256432d8ef11dd50c2e0138bab0e5e1cec39e942704c6086c427830b10c221a430480832c6a196c3358213297a25c48fd83d3119d1826a7796330f16562a185c02717561cbc3d2830b0e761cf4a1382630436312ca5e86092c4e050c671866b29de25c48c14ce3a97a509c33e8f1312e258d49c382168c130044595800d0c124e5c33e4c4b804e2eac39e872f109e07ac3d2873b04c6086c32c865b29de0fccb0d8c4b2c4e12ccb238c309897547413180270436196ca778bab0e5e1e9418580110c121c142308263004e086c32d94ef07e619645d5872f0e761cf4782863b20f606743798e291946483c67d93288c130fccb2384630c12141c7d64bab804e086c4d18e2b29de0e341c994271755098e10d802704c61cd44d18c4b00263234005865f0282063474e961d109e3b346da8ce29897009c10d82630e6a268c4278c4b0f9e3ea45ef93f50276396432f8faa9d972a0c77085aa9cb338ac778931c9897009c10d8263189601fc0a0818d1de5312e39a884f134638ac6258e4b0012342e1c68c3098971cd44d18e2b0022003478887db071a3ab4462884d189620b24d1c5570ab61c2240acb1516061c84567442f95b651642d5426384c6086c31d8027109e268c426842f0e7a21a440a866f0282063492f961d1fb92056013821b04c6213c4d1884d085e1cec39e819d0c76002cb198269129e1e2c1c988151f8652f442c9517151110be217807f02820634b0e87f5099110be715800b2c6609a44a7941d085d268e013884f04c6086c76587130e7a1cbc7df89a3129e342c0a08f4700f2144c7ae96030ee20c2c38089e69a1700240068d0a93473efc0138ecb0e5e086ca138f010f4a0c2c14480270e761cf4782884f04c6086c33e94ef134616dc9cb85bd0286029c43495612306058409180c49347009c131821b2c8e268c618807b08c6182472c4fbf804e3b2c397873d0e26098c10d8fbf1fd6253e4b787e504da1de4304894f23053fae32f86e50012342e68b8cc9202600543d790f31a153efe10d865f0cb2009c765872f0e7a213c131863b29de3efc3828fdd10d2100c1954fdda84e38a4a5294971f8629dc53d8a7514ce17cc5234fc3a84e3c0459a95fd15793efe76580270e5e1e9418582630436591c4d18c312c323efa4d1ce1b13453efe78094271cb339641cb4f118cfa4e5c1254ecb9d96098c10d80271e223efc33e824b1c5655749cb4fbf9e223b2c013884f043605047d5c18d1e8e392c2898f5d1ecf3b341ca4f4783160634adc4f21911e1e1ca4b4f1d8cfa4d941254f119d96098c10d8027167e3c4403f8f13071a38ac61893969e23009c131821b051253ba779d6e507353b2e01382630436197c1258e2b1dd63bc44268eca9de31f9413687791862144c01b4eeb8cbe1b9476ec0091c953b2e01382630436197c71594ef071a509cb1b4ead85660abc38548919606455c567438d856a0ae43854263804e086c2ad85571ee258d4041808104c61c0c10984191121098e013884f0436155c2ad8f710e12154c32d80830102219c1318eb11dce580c29b965116564a32131c66b0cb6020c04087a506162cac78896511dde3b3413992208437086c0138263071a1cd446287d90aee083c419882b05225bc2735cb351f812246733839d1e0222426fcc1190089328e57f8a4114ba008c5654c399c52226a1c6c2630436328c1c6860b0a92441a1c6c263004e086c426838d1871370e2588ed29a07327c46485eb09ea469c0224ca38436009c131838d284e083c305861518cb21346d3496dacd2340236cc6d905f2212a1c6c5110fc65bca131c21b004e0e3439a8c6504c6004c646800b02824a8a131c21b004e0e3439a8c6504c6392c94d8ca31a0651f4230896c9a071cd403f825f1c560e4a4b6cca3004e0e3439a821b18ca098c60e884f0e12092c38787af0fb605041ca83d3080a085c71489b31d5625b2651c027071a1cd410d8c6504c6328c30a9427197531963e7902117bf099c3cd87728973004c007807f07ea1fd425c4891a84e2232217c1bf03821c2c70d8392871b10bc009821b071a509c013884f109a3c0495181412c66224439e873b03de01942c18dc3220d2cb66818df89123004c9518141001608441349633109a213c59f8e2b09920acc1c988910526232464f81ef06de095c43984dd008d22460098db50a2e182c309863102822cb2217c21b071a009c217872f0f4a1cf4427826303d6589c60e8bdf25360194b0d83bf29de0504b258890983b4e5c7694bdf97be10ba448c2632c4e1cf4397884f03d61e94309860f08c25474448825f2a960e5a5efcc65004e213c39d873d1e0a0e3410d886110ce21a49898bdf183a39b4b71966a983b42648c1817f29dd2f7e5ef8c1d21313196013873b0436213c6da8583073a0e34a13912b220d30761959455028231da5efce1b080605fc664442f871a086c0138b3f109e098c9cb80371946118425186150c5e5474a3e807f1c562f7c42687a5085e2324b0d932f267a07aa217c21b2a3a097c31886150726009c38587af109e0e74a408c1d085e0ccc195835f25913076159928504a20dcc0234bdf84be213ca1382af0416) (q (ReplayFast.packedGroup 6 0x33be3369199154e33bca0088d51e0533be5878b010d7a2b742c48885163218ec6778a911fc23c428d6c48b1ef5468e5878b1314f24cac55d4b7d8b12343424b8499144226747db8b7d169d46663f691989e7b1cfc79e519988122354457517d99e22b4a895d12b0c25459e7e18a79160259dc52f516586b6010c3c4423193e208c44f6515d8f0e29da8a9c1e304a144ae2a8846125453b261b68ec8828b018c28380790289447e8a99198a21721dca525109a35a297a840d0811541441e2518462a20b011427850f18e7e0942874c3ff0fd222ca873c78728e935ee6bd94c0a1bf489c305860f0a1604d474d9572a1ab0d441964825adf62092752c2d51d4942f616b81e104b134162af8d04a1571f7c8784b7d818e07c45be83331521426616b8259052a20ba840c3a714e541ee09f92a2a06312c4384502588023322804c8b713a638aa800c8b720021034106931d0aa21c32800cff708210a663908b00846b0b54224823505313ffe46091229fef1fb48d14b2b965600327f5c20f0c1536a60cf8da89fbb16044174fc3961e1e045804fbf84164f0a7d5c4a309d93d1e98285172546018c95c4f3d84161c32798c8b7030a4a8c3098f2988c21c2278fc07f116e06149518613002611848b249d38fd6274a78ec7d7170d3b367668ab89e231034ab34f03881a4cd213bc27728193bc61a18a289dd718549534ee18ce219cc0064edd8e363552766cb0d2a7a29da72cc723241938e6a5192191e5138be6c294669a1719c46074ce387fa0d6419644838e6a120a655c8bd0ce644c2646c9a3041e184a645c7e52345312e3f196ea986312cc1254b81841a0d745a5cdd11c612cb65328a9514fa48c45174b29952a2a945258e39154521c654b8aa50e4e292a437c20f08c2092a381c73d041a0d7496b870f171238c2264c7e50ef112e6309860b02b25c020d8c21b036219cc205941e8363086c01381b10e6a22e4a1f965d09071f5c98e41b18436009c241895903620c442038703099200440a18b4b072a19c46ca934716c20d4c25c4703880e10541098f4d140e1c2c43788ae8993086c24181b1080e0c4401384c9170219c46ca934710de4cd2264c48303620c4410d8027165219c46ca87ed25b1120e10d8027117a0fdc87f933522823c7c8c48671215a002c00480152406261a0d8c21b004e1c0c336867103621cec264848300121024a6d44c98026002c25987ed1e79120e10d87030cda03d401381b10e761cf4782872f0e2619c431d8959099210245b0933510da21bc427945d1e32120c7808e81292e455c5968a4f03a229a2264c00d18ee57fca238015006e426c8ab89868363086c3818671004e13240d880090812342a264c00b29121fb426441b1909a06c22c9c409266906c64ac821b0e0619b462580f50ce2009c61887ed08122d8403d8709115e1184385838d109e082c78285930362322a2c9c5930c2106c609d8e6d0362437c4384c8b9e02120c0ce88772809312e10d87030ce2009c61887ed00f6128c3844c31801a392a381c9590436009c5bf8b4b0e062e040058861181d2eae98c8ab29703009c39d872f12b22d2c013821b16fe2e0400690ad199257fca2380150f5e1f8484189869703009c645807c9697009c10d8b7f001e050c5ba80090c2614442818b4a96ff102495d4703909a213c594800b004e086c3f58709096203d40b7820718b21c0c1078b7f181d21c6438811a836304ec73681b102392dfe7808f0510c62194305945d0c2a32ac2414b298436009c72589711c564aec00649718fd612b438449598436009cb0a88bb0cba45044568c0f08121ebca449297001a00244c380150efe256439e872f202638bcaa6495984364504013865d1176303c20494891113003476e44b99b6a3b34594430b92f62a22131c77d2211086e10d84b90cbe009c185873504c619bc73d818d028201fc96588890f9e58748b34889804e098c18584b900fe086c32f866f0282063439a8e7b2596222471489a30c76509c4a784c907361ebc0e1870f09665a6444c920e929f01fc77948898e6a004c10b870b0f9e3bca25cc02704360c2c39a89a309721826646800a8973098c013830b0e6a231c10d89a3049612e433e85b710e60d6442684a916fe12bc715884f1e3a342c44444b9934612e40058eea89731f6c1698c7b1cfa1a649ce430b84360c2c0c68141004e098c0c0807f09721cf485f886110d25c6a25cc84d04360c2c3378263259638a425c865f010218ec3048959096611847ae86151dde5c943b887af129d256610d830b0cbe19bc3048f7904c64b2c714818d028212e4b0e8027031618ec38487af12b201e461880a70ede02a47ae8615258633c456f49598a26118c4678f5c8c13086c185866f04c64b2c714818d028212e4b0e865f031618ec3048079014e5a3c85f80a90a162e047ae87710c2a1ebc9618adf284a33c24a7d2c315be2be458a8d3b159d233e29a84888c1312e4289821b0616009c131818d1eba128c23185352d1d12e610d830b031a0504337807f04c6009c779807f01021fd400984b9220a13221c7c28504e50c2e131830b0436009c30488cf0e5e253c1c7870300150e3e013821b04c60c2c30488cf0e5e253c1c790ad26fa188c8798c24871f1cbc4a7873d2c6a154c2ad8eb12dda085c3bc8ef917020fc41ac838f1e05) (ReplayFast.packedGroup 6 0x42225b6ce81073a2db27abc407268a15542ac953b2bbd312e1cf8fb52d3d2c8e5918aa69023098c32e88111eae37b478f945318963ccc5878add16122a4455385892ae93d5e20688b09e3f10cc6024ded8fda22b2625c81104c6197420488b09023098c45f88c3161e2c4c55d877f13a6098c45f8b1310222c3a551c2630cba183c895869f0b7d29d6131865d176a5bdc2df49d3a45a2a9a408c2630cba360c7408615073a447a371c19f2d9119ce3398dec88631f7cb674319a38e2b6a171cf931461098e53a884d04c509debaa8a6484c729d4131802704ee1f8445688bd1cae3c740d88fa10632439493b82e30c1e1704218886d0e150b8e53a81b11f42098c01382771cae1f8445688bd1e3a0c6487282e30e761c2c30784319dde580c7d8877286332cf42888eb11022312a171ca7504c6009c13b87e1115a06c472b94b305c612cc430870884ef29d4426827685c706c40138d0b117a274a13bca75004e098c13b831905c61f5c81b87af195606c478f8aa2863329d401383190e7606c413b8cab04c64004458840f115a1f5c7808ff7030a0f4ca829271225613c4987870f0086213c0f8900d254a2fe40ce907924010c6613b8263200222c40c283190c2a183a18cca75004e098c80088ad0fae3c0413b88b1081e1ebc21881b11e6647fc1768cab1fee06141e986ed225606741cf83371eae0c640f8870f0e261b8a7abcbf922163d5a902ce6d023d400653a88b91e0209dc65581b12eae3b827fbcf3328053cc623084b29e3f3c7c915443188622a3a78fcf0124591b8e9158f010dc60e8488542e3916e103c04080271e3e3cc213bc27714ea06c40138fa104c6303c0a2c00d0016051213bca7503623e847fb88bd0822229c45c802704c649ac59592050c2a182c13b8ce728dd051600492a3028a49d213bc7a50362183c305814500fa140c09c806705c6213c1e5827685c706c4013873d200109de1718276828b00240a28516a40b29d40d88f33117247fc7808a7513f606728ffcaa51ac22a7a7fbca75004e3e8413188b1116e22e43d787eb1fee0024006800b237f1cec72550e1a1c22ab253acaf70c4629d45539205237e2bdc3118a75154e21ec8ff520594ea2a9c57b862310f6214465c8a78a3ff2c4c6b08b00a37f54acaf24977a37e25da8fdcca726491e8e3d1882ea3c71cb43844e47a60e5364723514781c6451a7d2cfa515e1438e0c4818522562ed2551ca9d15462a948718a9e9c7f002471f44e7a0ca139c8f150259cae1f848124cef8386085a59ece570fc2103c6644a7594ea3e841318d7b0fce144459e86131dde04eca944a7599de29d28ecd23d037e087a8e2c6231b01400645b840f20022cf25b6c14116d9188631088e8a35b0a1c139519d881e51bc9d494c697232c74106919927422e428ccc20d2785435607090d4a10700bc01591c513893fde0048ff6a013081c0b74f0796263c1c52f429996260a645664fff959a11cc5804b3196622bba7fbd0ad001a002ca2395ff130e420c00a4fa19f42009c13181b11fed3b867708a9c9fef01fc3f692bb115a10341ff886120113e861318af71f420ffca9588b716261fa4a0a4fa195762bdc31182631f421024b494fa1916222dc3ef88d492c300444b04f718bae1a32770caf31562598c5774e27953a2a1c1ea8ab092c312844b0467183c6019a336d26d277d098e338867304c63b8463b8009001600dc33680270906426c00a8987287a360a6f2c72f049519b66f282638cda098c5b087e91fee009c7ff9189117a3dc47138f7923321cec1c68773109e1dec8ce4f71804e3ffc8c487e9042a21843854e2784c63fdc0138fff231222f45b0866d26a218ec33686710ce6098c5b087e91fee009c7ff966d231222f4713887b1f422ac455c8a7f0c46217c8d68f711ac22aca7d0cfa12bee2f727d0c027225e3e848ec4dcd805637328ecca870b522952713ca9d1532573471391ad154a092c39d8d3b152d44be39e8c8a9fff009c3f486730ce219b415d82b71c56426c3bc873b25693fde1318b610cda15a41318ff716c23ffc57b8b130c462a9c43d8d73111643c63c393249fef098c5b0965884c7098c7fb8027117a448a7fbc26319df54aca0b4ccb88961144997918d052e05741e74b7d86c20b3c10590f084c7098c3ef8a75004e396cb364a75961e2bdc55d8877225e29e442892bf160122165aa8a4284c719b45be802703622134665866d16fa009c42688850362213c1318a7515f9098e7fb871319de1fb41314f499e922aca7fbca9f19de1c8c525488596fa21340d880270cda2214665d45915b62c3455c8aff154a1af48ec8ff719962a3a8eccaff14ee33bc7aa8a5ca38f217c547488596fa06c4013888515fa213c53acaa3156e1fb453a8f551fc2296a442cb7d0362009c336884f1109466654e85cb153122163f691990e7647646778263a5b24a948e391ff110a29ac56a8a51073e098a442c3d5110a162442f91fb0d7a1c2c4b98a70a3ff2a245318f55149147ee42f884aa3b3299454f86bd0efa33bc93f86d4a33333bc8cc91d794d22b145558a971eaa293a8ccd19922ae5b1453851c7abf6299a8ccd157153d3fde1a993469fc3082c96b4cef8e7a3fda5bed1a319de4c2c677866d0ad210245848add16262c3ca298b190c762df2677d1a310a233ba788d4012dc1))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x14d40198b6d01ba0294270830f1a164a0c0b7870904661f64a4144e1879a1cfc1ce83bd189e095c105841b08a223349b784e0989f0b6c3088e80975f079439f81090bda0db401c8baf061e48f41ce83bd05b621447404baf8be2079439f836d00864f442f68c4f059e08cc5d74c4f8e7e095c1058c4f0802062c9b58e57282d313e7a68c58975f4c7c94180db226a01e20f2c1e506da17c4084810b10a22ebc627830f038e3b72627c8c112852ebe0f2836d10a2042c2f685f1189e071c75d8edd05b62304631901f175e10046044edd96122c4c3f88b009d7700e43a88e4796262bac58093c515ed313e0f285f10bda313c3a88e469d0349f4acb4e4780720bdc71f90f1162538fe5758dc59cbe2bda627c36d231a07942f38043247a095416784290882313c07080dd040a570c266849f27a9313e10f800f1e1222c20f2c8510be2527c085836d00860b6c3a8901f247a06fc6bd918d03b207942f88dc5006611e4a4f80430ea215ec62784f09b8b07942f8836d00860374a4f87510af6313c0ec81e509e214dca4f82db105e095c15e821e9af7342c12b84490652087a685c08300fe0b3c12b8c09089133b61b680431d4e13d427981a50a5e334e8c693c900cd313e1b6804319a6037c25284a101c600cc627928299a70db40218cd304ae48f40df8c991db203741049283093e332264cc21f010601fc64c4cd3909e0b6c428949e999300cc07a8cab83b2081412a4c998976004407a4b6d81b6067c7344b619c6208346e84b3d8a9e156c35b4b2385ee067253ac2dd055a0ac41c949d38b162bb2452c0df272e1c42408cb03162a2bb497d861b1ac11a7e2e080e31c7d19ce339887304362134554819d160621ec34f88c9118a2af459b8b148d3f067410d9007155119ce1b48a7b06ba2a4c1728373148a0dbc8a88abc8cbb0ec469645b78c36343a2d4c8a5114e063a2b5c0390cd616dc59f42638072098a1edce9d1991098e33584a9167d0516b858b028073051401c82630cba22ec0138d0b1bda3c740d8961522820f6c3399089233a261c98492f4828b00e4131865d1176009c6858ded2c2a06c4655814488db29fc51882ed21c10f6e1318039036219740139615228222ec6f690e51e3a442c307403984c619741ed80390fce204455388ad1186274c55d403988da098c32e83db1b5e29d456e88ad11621fa4a60840b081e2a9c01c8b61152111b61318b23154e230c45f83db0cba11b42b5869f007229e44288b1321ce2c02236c26316462a9c4618abb07b62a441768b3d298216a4ada8b6d08da031c0718cd3176b0cfc5214b6d964616a45538a9115ba00e45b0ca7910a2264e584887b2a862c022d4cb3d04c62c8c46183db0cba395c87292770b52264c60045a984c62c8c55388c3157622fc5898a9107b60f543f085a914be2cf432e8e5721ca52cca608add280232645218b610e1607c410390791dd25c5c53c4b6187b6098c591865d1cae2a9c43d88bf16261ccc5808d610c2a5af259ec26316462a9c4618abb07b61fa432e88b7122251ea591c3db16c235ea551c79b1dee20b253ac2630cba301478f8e3f031206146008bb50c26177c7d149d3a45a1dec75d48118a221f9c131865d171e4084309963f2d651d5600697148d3f098c32e869f0ad611b40768e3e8d3f1fa4b81456b9cae103459e446d84c619746008bb50bbe1a7c91384b487b70f6c5b6846d2cba2c4a236cb6d07b6342c04082630cba1fec2368c05115a1d54a9f85550ab240042b5446d961e0f6c3bf82630cba11b4b7c900113a62aea236ca9115ba16245b683db1a16514c587887716121b0c59183db04c619742369155157511b65878b6d07b6342ca298add161211b41728a7905de0bc45b683db0ff62c3c685945315ba21dc5848a2113c2267467643db96da2c3c13188bf11862c4c55d877f07b620447ab89d290230f6c5518b0f04c622fc58988c316da020432e8e47028629d47da848b094a2c24ada8edd15990f6e5878263117e2c4c3bf88c315760f6c58487b1221237145488263161e22fc589877f11862aec5b6808110224cac6c1922d14f21854553834f2ca25c3ca804dc5933a28845878263117e2c4c4618abb15ba0f6c584945308da0b9453c82ef05e221dc4f08ced9d023e846ad83b311d2236424b930b1aa911b6361858922990f6e5878263117e2c4c3bf88c315762db432e87eb116e0f6c20389d287b70f6c5b682630cba22fc5898b0f1b8a3faa1edd40115222b7483783db05ca0bc4177826311862aec45f8b13161e21dc51089e1133a3a047d08d5b076623b400093250e261dfc2368f1687b72c3c43b8ced0d921b2c13188c315762a4452f833d161e21dc45f8b1316da14f451089e1133a3a047d08d5b076623b4474800101a60f6a837c71304c62c3c45f8b130efe1ccc39f8b011ffe3c5a5b6c81104c61974a608b6d20de438c602506f902253045b69407154e19cc54882ed1e66500456e8589161e41bc40894c116da501c5538f33161e098c32e88ad2ae21f5c55d934d16252db65878263117e2c4c3bf88c31576274c5878263117e2c4c4088b6d2981442e30a8e0a828b098c32e8144a113098c32e96f90ce6345a2b5cbb50bc615aa806c7830f0a23b2800c40711613d5e131865d1ead3ed6258909f080e29d24c3c00d0012002c4c34fa18f1a) (ReplayFast.packedGroup 6 0x111c2f680a506da12ec05488511cd2067c22184d7020e0b6c80f842b014e13840a48c1b0b0a08fa270c1430ad1041e42880030be2041c42880030be217b4723444390a2000c2f885ed0886135e3a880d71c8d110e052836d097602a4734819f088e334c0218851000617c426b81c703b2110c12b82db059e2c6c24f895512a601f48798b96893f11e424f800c888702941b684bb015239a40cf844719a6010c01a84790886302424fc49f09c1110e01a80030be217b4052836d097602a4734819f09ae08cc2158443088e334c2f38bcb089608fc46682bd1e2603d42bd882f08c21dec3cc85390c16509c93e888a8887000c2f385ed014a309c11f8083057a0aec06d88b6885712ec05484d7046602941b68e69033e111c6698851000617c42f385ed0856110c5e5823f01060af406d8e7d0fed135e052836d1cd20c3c21f923c8977000c2f385ed0be2172456e8cdd15ed111e052836d017e0694734423f86da010c8ec8256820f00e4a4f40f586da010c85e806706da010c16d857b203e13c423c8034800702941b680430242317c26b8ec9015202f40cf80f5047e041c25d84470cf215b401c800301ae13ca33cc447047e0294764819f00860db439f88511dd200346bb456d8cf213ce8fa84f301d214bc85e8066888f0294021836d024202f407a8ec9033e08fc08384bb0152135c62f8037094611842b684470cf31d4c6314447814a3b24021836d024202f411f819f020e00dc251800d1fca111a2b6c0390006035c305926f23e912ee2e284a1229108fe07a80a5188e19e4021836d014a048405e84d718be12ec01c800301ae08fc3d282d500ce15b427b847f293d1e9633c80a50086317c1b681210072000c06b80bd09ae095c91e81bf006a078424f93d500cd19e626b80430e7e129c27a856d00ce14260f082d5247912ee17b819d014a010c1b681210152317c631423f86da010c16d857504ae48f427a81bf093e00d207ac04301ea3d2c2ab854d0e261d2c3a8873f0ea613bc232951283cb24d457440f5814a3b240cf804306da048405e8c5f01b6041c8438043014a3b240cf8c5f01e9041e0ec93a7001503d62e180db8cf200e433e40a5820e08fc06d80e301be079407a875301ae029426b814701ca0db402184bb0f4a0b3c15d824f25be0764033803308f2142492147a5a506106c25283bd0732099c1378067006611e476244bb87fe491c941423f820e029407a875303ca036c3a580e301be1d441b680430f4a08fc25d8032932719d42df423f814a135c06d80e503ca03d43a980d70e96010c00984a1047e13bc23c918d00ce078496f954b043d135e1b680bf034a3a9a11fd49b08c6149c2a48518820f036c07180df014a0db4021823f09ae128427793d3020d04265898b09169e2c3a083c0a506da041c75381a519a5041e1b680bf020e042226bc03303b24e9c94184a509de153491b423f81b6038c06f81e501ea1d4c3a8874b014a0db402184d7020e069411f928319a611e401981d9274d190e96f806689af036c07a874b0ea607940718751014a0db40218ea7017e042423c80a1097707649d39283047f491ca4f40db86da036c07084bb017e041c26b823f0ae615e494183f9021108fe05280f501b6135c3a987510e960794a4f8d7107fa199c11f44d783ca03d43a9945301ae031c4c944bb83ca03d43a9945301ae0294063836d09763a9a06dc1e501ea1d4ca2980d7014a031c1b6804301b647dc25dc1ab1325035e01c80d681b703d43a9874b0ea20794052836d0086020403f80db033e062c75380a9017e190c26b84bb08c232646648d71293d3326664947d0c65332658c861508e22ebc2cd4c9983161ac4ae38c639632318a321c18902121d4ca2980c70c86028423c84ef0af214c429395c713272c646264643831204240c587530e96514c3a880c70026190c58c899309de49b429895c7189b313457b4c63975e49f42cd4c4d95d6362456e4993802606249f683cd18fa571c4c9839d077a3a024c9c1d90026112411e8395038a2a9c56e89931dc92ebe2c5858915a1190e2bc84ef18fa1ac207ac1e5014a010c07a808101c6214432180132145190e052836d01ea067c75381e501c2010c223c30d23c903d60f280a506da010c07a8ea719da21444278643250612947a5849f0ab2332400780dd043e095c16d8447086a1fde459949e8c87029467681e506da010c167923d04ae07641048c9901be12842de87f681eb0794052836d008602f405f8107189a02845d784f3093e128494180f5059e190a626c01303b22144626800b199212946bb4baf814211e48c6806705aa35ea0f2c0a506da010c39f8ee903ca4a0c2538ced09ea02f42a78c19181a03d20f2c73f06da010c9e880a501b606240cf80791d4e128c05f84f509e614bc084d18d103a019a052c36d0086079439f93d1014a020475d8edd23190296021836d03ca1cfc7748baf0212042c2f385ed0be24a0c25380a5231a3bdc631830e9def463439f8ee92506129c4288c9101ea0044243845309e215d446640a583ca1cfc02180a5189d3ba610582cf04ad3b7606d807909464f5275dc10903ca1cfc1b6804327a2042c1878d0b2506036c0c480790892128c631c2330e1d313e25384e18ada13c2052c10903ca21445d7873f06da010c9e8810b0bda17c423c84d10a6e)) (q (ReplayFast.packedGroup 6 0x241d780151112009c505861710f2358465f44cd86b20ff419841938016003400484cd210a17a484b928318ee2e8480c80b50bc242b42f294471fd60d641ae8d172026064c63943af93420ebc86e936300160034004803700622e7ca239089215a2ef42f888df212d2ef6005800d001200dc0188b9f288e1d3480349a1973e511c3a6800b001a002401b80311341237e46f937d00720c145054b9f801600340048bbd0e6a009c505884d12a6162c5cf4bbd80160034004884d12a611cc7f58bbd1416162c4f55087909e40625dec00b001a002401b8c770e1e009a5cfc4731fd627ae30d85989343179480349278c36341a349c74f17790ebe006800b00120ebc1ac84cc875f002c0068009075e27ac1ae928318ee2e8480c9087212e02d468b8345006e00c43499363124e009c4d090890bca19ec2df49a1a0264a0c63b8ba12032511c4ad8cbe924f404c80c90970016003400480b5006e31dc4d08b9f12a6256ca2346938016003400483af210e425c9418c771742406401b86930e6a249a349c5a326fa009c505864b0d2602d47f58cf08d27009c505800b001a00247f580370062185c8568693211317ac84443afa50631dc5d090191a2e421c84b800d0016002445c96dd075e4da44a35087801a002c004835f0999373e19b8dce930f457c4c34feba9821724005800d001200c484393630b9e425c7f5884f25613fae0058009001a00c401b85c92982421c9b185cb215a1734a239089002a173c84b8feb066a0dc41af836b06e6345c86e901920260b1485187470e76254c6888d4f83a2353a851d4c100160034004908726c600c401b85c90b9a401ca234c538c96314a844c74d2191421e2e49085801a002ca66506f8afe13ba7f5d4c11fd6511c2e4800b001a002401b80310e26401e4268d769fd73fac6888717197d222600588889fd7002463b800b001a00dc389870e9fb71e7c8e64bfb8bbe2fea7ecc1650c6d14be29785350d6934667048d1926d9037e07180df0c1200ca6a2c9a71d5a1f6c6a24fb58b7a062c1254f978bca3d5e254873b1e4f16fc4d1824b0316170a78fc0b30b353c4e31f8d3c9e1349f497d8d609def4c043874ee99fa63fb4071936e9dcb2c74257820d0e6605bc8cc92d31c96105496796da9dbb47d40408f4b035b1abc35b815f03593b162ac84f49d7723242f591a69d0300e45428aaf15d22b9c3e891749cd3282401c8a249b73190431e8a9300722a126c4c565220135ee32595f49a33160403282dc99db4b143844cd5a5d61dc2664cad90f02111a663c45d224d327659884f30b3132662c48ad299233f6c01c8bae98f711cc9eb4c7587320e4c0c29170988f0f4c1c98c26969312cc9a580831691309e7ec8f272af92f46571878115cd2e5e77f8ad096db1af491f4b4f950a0f745574b498fb24db259ccf1b1131269e7568c7a9343478c3ec8de492ab1994663481590b2226a408c0e1033602fc08d47f793f656b444647a5a17e49841ca4679abfa440c42c8a8f14fe29f43d98c9c8c432ce4abe889a8b0b589455c8a7719862a3a182c0d110be174c6c441d3818e047a0e5cb17097a051458187a50fee161457c830503a2072c0e98a610e9e346451289e513423f6c2c58f9715da19cc2f48a45016a34dc3128620860b2c0c25e81450f4a161457c867917321c4c63a8a611a3221247ed858b15da06c43398aa90bd229141d383048cf3211468c45858fee12f40a28b0305ee19e42c28abd16161aa439a8c9f02ed1fde3d284bd028a2c0c51289e513422c5440a8cd50f0e1b4c36d88450d821afc0e98b490b391e9625e87f7102a1e923fbc5db148a175c57c84bd028a2c0c33c8585157a2c2c39a8c9e8f4b172425e814516062c546d687871616349c530873d0ce6204233cc3b1097a0514581841d0cf226cc530834303a231d485a8b988cf3291484280b50bb62f422c2c6ed0d761c5c0138b9915da07442c58a61136629142b6c0b50bb616722b4c73b0e8e2c2c284d0511605124e2478493164d13cea7a8ac30bb628e2270cf8d065e0cb43328661181110de5838437151e16440ce8879211510de31e85cb06e610dc19680c709c110de2e5835f0c7a1a0425d8b07137e138456580c71ce217c4730817f086e4992270c85b1f6d135e1ce8d7c89771cf45c04447953248b45564443841e145a0aacfb102a910ae0c580da850f5abcb4a423584ae095416a81ec820f306458e83fb171103d6251847b09e10296021836d1dd2000c16d93db247a31dc0cf80a500c20a54143829303c608d422996e90312046c06192ff01ea1c1c26a909881eb13c440b8f34814b010c00182db06da4f6c91e8207014a067c6488ee900ce07b407a9509094611ec27881070dc6114c0c481610235041e40b93ca81eb0db405d8b6c814b018c032857b03da11fc3d38db909e1000e1b68043014a111c083873f1dd24f44215806700060b6c9ed923d088631dc0cf811b017a03d42519508888715ec62787d90a6e20ba001c4470856019c02181070e7e0db47748443017a2db40048c4f0a6a000c2f684a710a219b42f889a30c16391a221c4470856019c083836d00861cfc9e880030be212ec22184a3134d12ee23c89a68887041c1b680430e7e4f4400185f1134e000c02181070e7e17b4428866d220d10ae083873f0a11041e00185f10bce) (ReplayFast.packedGroup 6 0x344f384012159091603e8003200e3f9c47287690ed602f4186846300f2081c0e2414987ea0e4a03ec361061e01f40cf8149046e090e3f187e50019052603e819f03560d848038cd30a5a3f9c98897252cae052404184ad0aae01e4763884f1c8d0526b2b8361001a425c3f282cf041644bc264826d0896233401c8e570292036c9cb88a5014d01f61b0900719a614b41878fe726225c9400188e5202a0b3c122823304861c2c387816f023604943d787e100f60034ae385bb1c5242b44cb807ca02b0d84b2b8449202a213c843909701061f8c3bc92ed07ee5944856d2fb214508de38482370e21428e5898b011b12358284bd08509920032843c1852e2d40561b0844907a6595c03c884f08c612b49cb807b280242143bc87af17120fd43f08f0d2029421697682b720330fd4006501591362c5a809c899162d01f697d8b3900f9401e0318061079202fc9f287ac821f1124087824e847b082c11e8da900193fb67f6900708960b3c119870b02de1fd2803c17f2a0e38aa7f6c453089a08cc8ee870a9fd7171c2e084a90bf137860c68de09e871ecc5894d3b8e720b6c128407ba6ee4d9a03cc07900f501f678d8b15159e2be47a18d3b15bd01ee03e807b00193ebe3b487089f2b1f3c3cc882f0a4e1dc27c7c7990afa20aa77ad32f07ea113a758c1ab0bda3b22725c20d0e7241326f2c3710bd221ca6cac5e901ca170c7c785c09b13186c5754d7b8fb61f640064d778d6a1acc2bf85f69a2f40542e34d1397b61444335860b02b21f8c75889e32dbe5c92688c4a71e6932fe01c8ad098ef1af435d8a3f2c2a28f2639ca3514a22afc0118ad498bf1ce410b4be995c61c8c5294bbd95d229dc8cb8af49743230c89142df850a0b7a5cfc3511f0d282e3eb8fec936f22fc33188b2802b17b40218014862b2f9c18a9068935f2af401c8aae93434664772820d163a2e240c4832e931f19dc33a800c92b300ac016805913690aae44c82ab1139254e39a873d02a125361b68be8928f00343339252928b02d462049378c963432496c36511bf232443948a1959629047388a5c913f103c0064889911221b45264889873e344ca8a486d85ee2acc0e89706908f192c4df477d90961aecafc46f5a9b222bc2ad88b08c9b11cc51944cd914220dc44f43d98086211a1d7ca8d22ae2a2218fcac50efa2b22178c62b0f063092042c03b099501765fa87c90a8a1bf201bc3f1066500c614882e0802b15fc3a884f4801b0024a60400b85b61d4471b4009833a064c9b1805d26fa215c0058009001a0ebc00a928318ee00c44d7898f1d660cca018c0371a2e064c9b1805d26fa0f740188be7141500c6004800b001a0ebc43690ad006200dc02e937d03264d8c42b895902a2251a018c6f521ba0bdc43690ad0016002400680312506021484b83730bde5172042c05d26fa00dc68b83dd0326337c9b1405d90da42b401c8a0b00ba17bc84b8085210d0176006800b001201744a6819d001a002c004803125060bdc17889b7212d0bc601c8a0b010b064c2db936280bb00dc68b800b001200349418c7700ba26bc6ca8ba1128e40647aa8cbe80bb002c004800d075e005402e8d110e3a064c9b1885b006e345c43690ad117624dc49681f9010a034c06a884f203241e41e983d9115e1ebc17890cf0d8e4482178c85b0df9021602e8d1103f200dc68b833d00160024006819326c6216c01c8a0b0b223fac49b892d0b6216bc326885b063a0c7c17882ef2d150176444819c806f21b485684cd00ba213c80c8037010a1cf446f4085909a344442790190016002400683af002a254c0428ebb20a2404a042c00d00160024688884f006e064c9b18039141616441d78031250631dca238757092a317c04290971db6437201bc8c90016003400480370062327c439836f109a35dca1a405d8016002400683af00ba392c426960880bb133443483af001a002c0048031109e213402e92b10e761cf4a1a44cd90ce21b485685eb0bde4a0c63b89a1099a25124d0c00d001600249be8e4b03264d8c005800d00120ebc00a8d11004e282c4c3c87f1af525160c9800d001600240188c77109e4e0c426836f0469237e444901290db21b4a238681075e002c0068009006e00c44c380e9128a00e4505800b001a002443694470c2e17c484b819326c618f42c88feb250631dc46f498790da511c3a3894500721a041d7800d001600245058ef510f243cc44548dfa1d63e4c46f494590da511c0058009001a0ebc00a937d237e34443da8009001600344369447237e34440c9936326fa215c32086ed11320034005800910fe009c4a248df935e2e8480c4889801a002c00480371bca254c1d7801518ee426c4c3486d8016002400683af002a15940c99363253a251401c821b26fa251c3208857131e5ad20c9c00b001200341d780151fd600dc84285e50bd21784a239097215a159444487130326379439e8953202611cc7d74193a10a22242f090ad0016002400685e5288e3fac0138a0b0b16185c0c9894d0e92341c4a94193a10a17a484b85e5288e1784856800b001a00240138a0b0c2e0ebc00a8f95001a42142f0800b00120ebc68885e51fd6005485694470aca064c86e885d004e282c50d937d0bd2425c1a086171b12345c0fc888910da18ec8e5915507a62fdc4a34889a10a1784856800b001a))) (q (q (ReplayFast.packedGroup 6 0x38a410d8f2d06de309c2238b2d113627ec7f849758072009c04d827704c61c0c714821b0e7a3cb43d78975144e082c75684a3008e52f412b836f0c4125d6013873d1e5200e410d86e50fea020493a4703804e1cf401c87031832020403f87f484ef004c39e939725ca289c387820d1b61098e01c884f04363cb4077d4a51e0203bc1d38cf314dd03be70f8a2e8137009c780884f0e7a00e410d8f2d00f240241038b8d0e161fd41598e1b00fe098c04d80ef095203c420a94a5073a09dc1b784491c8a4a8a13bd2a51fee543c13b40ef8072009c39e9009040e1c2c3fa82b3109e086ca5e804704ae0dbc70591d51fd225d4b39409b804e01e4103873d013617845d28c01008e03bc1ae82568137009c39e8079040e1c2c3d790090072086c04d80f11d7617ac20a86730cf3309c61c4263804e1cf403c90090072081c38587f500fe386c10d8f2d0c76098c32c809b01e23aec20a920e84c718ec013873d201200e4103870b0fea01fc70d82b3043619f41318fb5297a011c20a825706de19e2794c0390a0e3ca2974ccf315f125d68ab8974a3ab2ae458a91d515494b9e5468a89151e2a1cb278a80a5bf11cc69343af875e2a02448c891162919e67968678a41f19e49074a4990b229245444f29a5be3ca422152e5895e1c2296fc5550fea5c1403f886e9e5b3cb401c94269bdb22c46078ded1c1f102c006483994ce0b94707421d85760872185c83910b22a041858a8e80fb1a0493e807c9c1f383c55b52d3a4fa329a967ca5500462bba525ca2f152e292c0118a9ea59353d47c985990c9a28ea95cc0810346199498952b58c3657ba959c17f26254ac64b18a449de34ac45188ef114554ac69588347068a2932958ca670692291a953c67513954a6e1718ab0a52f28c49cc8a66a51f1f9c3f4800ca51b04cc1cd528b9df657b2943ca3714da2a14a5b8a529207240cb618a66a50b3e6453b5115818e4452941c207174936c694187f5010236c291cd23915354a0e9dd8b8489f713f427d527f957a215c5565277856e40ac79884c88adb28a4239856c9e170cb41958f0b001e0862708ce11001949ce800835f080e0cb40c59338a4df008c51b526d8c2e37ba932c58b15c549866a48af0a4bb2a0c5288ad713be2a62524ca63149228b40118a80a4b32a14929cae314a629b45cd8a3698e731cc535486d94ce293454a82e710d9492e040807f0ff1490e518802314cd48e65328f99145d029e053807888db11b454a522f801a036c3ef8b86911329c454f82e7111148ae200844e81cf05641ca403381ce00ca667cad70c962b924c0c98115c51df6952877d199d489e15e82af105948962f2873b095240dc910c55b1d8d487e45e808e9b574c4c031815f1b55486e0d588cb08a5091e03f8246a41b10c48ce520b905e110441551ff94b61e0452b50978a72474484b51dda28222ba8ecc4492866473699f832aa38f1f749a251bf85a64f728cecc612ae246728dcc1ab0bda1ae277bcef70e114676333800ca32f495492b8de79bce00327acca6b1eb2190401c8a7aa3231ebc3105171851a0b728a6c2dd105d452626793faa26b199c89a51418ab6036a89ac6690019449e2ab911f831600325a5c20d0e722d2a885c35b273d3dce0098f72a2131c5c8dc51078fa61f540065103a5ca3d723dbc00f19d2252c2ac87f48a7f1c543db853f0ffd080635d86c10401440676a8aaea1e71dcc2aa87769d831f8c76050f18ee61de42968514a1d722b44578df5031a003277fc5ab0b6218f477f50e786aa306a872c403232125ee0408083082d08f6422858b15d22b044bd8ae2822b4f14562407d847a225c31f811500f908f644b823d1a7a438217cc84b17320be42cf50e39f262902870cacb1bde2bfa20cc3990726061420c50dd9f3228d2864caad14fe43b451850b5881610240064c11982222c499a8677001942b62cc884d1661428e7038c80a12f0e54a6b815900cd2dd61729422968b489c5ba80788f4b39b43d240b38b16176c620859908de02cc0568b44994309bc1cc4bc9a8761e5c8c98bdf0ee21dcc00693f519422dd40b18bc8a10f2a1c6c58a9ca04b232cb65501588020ffc0064e39a6be01fc71c5013ad262aea108c2111e7e1c2a803c4af1f5f16fc3308ec78b863ed42df4e4795ba290c2ea8acc91cb05f43584701aaca0e1c38085c90b7e196433183db0b921c041c385bf0b86062c472876d215938ee3c391fc93cf4dc43b8896f0a0a0032472c7370ed11db639887688ed70a540f447699346092a380c38709520f6e52185db1599091604187e32449043e29692eb1f5d01f65818aef0c7e2b8a01ad0071fce01f405e803500f2213c10381d9038a0a2c3b6826f2e4a55b4087423d95c604567848ae8821f3bec851403580fa0c3401a407b831647da01ac035095a01ec23084af00fa401c7f38361021e1ebc3f087e50e021c1c714800d04aa09440cf811505aa213c3d697250a663d7411e863b0d623c6a11ed2fb2025043e1b08035095a1184009807d200e3f9c12292d71dce1de44f18539210a043c167800d047a09c2122c035095a082c0068461200e3f9c4278ee70ef2278c29c8fb1047b3d741ed9025215900d603e80bd0006401c7f388e5047a1f8c38882071c7600d211ec07d017a000c8038fe711ca091438487110e7a082c1038035047a) (ReplayFast.packedGroup 6 0x21e433e836b0ad519f633680390cfa1b662f886a78e7621ca33ecae915ea19e630c90e08cdb00e457488bd11762ae457a88790c32213c2b5cca714ed01f67cb807d0cda2134b038aff161a326c2b5466d909e29dc7cb807d00722ba443c88bd11762ae45d98af480fb213c24e8a8f14ee19b433e8a5d0672213458a85692ba619e41e98b1525f20dc4565821b15d2186c03e8af5119206ac65d844c8cfb1cf41708c9f15e919e62f492f9093a2a3c53b82e5179a2c52336c49d151e29dc1728b150bd22ae498a833725f22f322b5d2bf15e915a65898b1510aa215c42c8b0715b62a3c2b4849d86be17a47c68b1f0ad63bf424e456b8bd22c7c2588f8d031a0dfa194d37307f61c3c3b4832926c115a6589884f0ad22c4c58a80dd14ee21645478855160e12ec6514569909a2c4a24ed3970b7a1052236c18d1c55037606e846d162903765898c7901ba2c4c39d84bb02de0c6206ecb130e762974426819d02de2bfc56d831917f247b439d835f065a03740708f4d129511b6589885510ae2c1c7cb8ada85c30b8417b8b150d020dcc426843715d221fc31f86170b1611b43a989b91c9e010c24e816f151e524c5838ce11b162c345528caf22b64c6c8f2446d886e2ba430b8447909a438221bc84d004e098c0778d13225e0032170c2f70d022904afb8f9915d2086caca4255886e2b6a018c25904aa257415782e1006201943bb92eb0cd90b463a98b15135615a4530427981de1d5a13bcf73046909d66bd870c8483367c38541eda6ea07b4032901a8473240c5168a63068a29fa119c25704aa3dcc16b81ec83af299c1ee8a7a827f2a1c6dc8a8281df009c04d813f01de1ebc7f0823281df009c39e809b027e05bc01c85f10ce612ec077821b1e5a075c12042338e7a05bc01c8c590e161c2410384a300f219f432f962c827f009c39e82331fc2306401c821b004e1cf404d80ef04ea003413b813f04663cb401c8c45047109de39e83730bde37f432d820f191a182c982946b0d4e047a13ac09b06e6009c39e8039010209d42f789b30342197c4278b3f2256060c90242758072009c04d8263046603bc39e821b1e5a00e411ccf790e12122c7978e29184e3b8413c8c15199108ce077809b004e00e410d8f2d0f5e08cc4d98d7b04720904131c5e901c644a2120ce290c423cba11cc37301c22f52119c027097603bc04d80270e7a00e410d813f0bde19cc0ebc0391e5a19e432c90071802370c7a3413f8072086c796813e81df026c013873d0072086c64f80ef0bd2213c3398007097605bc97381d70c7616fc2e08447095e3d1a0ebc8591e4505be9128c0c81df009c39e809b193e00e4077972b013603bc013873d193e009c7968039043612ec09fd4bd1e024b9c679875b1b762a72077c0270e7a327c1b980390436231c16d97451cf6182c307910f18ce556c00681851299026e013873d0072213c04d80ef06de231c16d910f027e05bc75d8e7b2e8a183c3058e4518ce11440c2800c82df001c35485f4827f009c88784bb05b6231c1b780070e7a17842f28c452e8a011c0068e090d2619bc38394f30c1d03be04d802701de08cc09f9037269e19bc6bd413f804e03bc25d809b0e7a04fc168816f027e011c0eb824101360b4401c821b05ae09d411981c4827f011c119802701de026c39e8257027e004c80486090cde06be01c821b10d63d1c2e0413f804e04fc2f08659180206bc60e4233804e03bc25d809b0e7a081c105816e83af009c07784bb01361cf4168823304aa081c0b7c0270072086c0b78c45272e075c7634233813600e410d802701de1cf411992d7103221cc0ebc5e129f903be42780270e7a00e410d8f2d01de011c0eb835d041a42346478f73051a07b20ebc1d714ce29ecba68a6483af309c71492a50472075c8a88a3f146628ec51a911b0d7a1e0423985890db108e653f96c308d903be42780ef0136009c39e803904363cb4a7e85eb118a15fc43984bb1c5246443858239106503be01c821b1f09026e427803904363cb4077809b1e021fdc5338ff114f6299453588571b2d026e077809b004e04fc2f08659180206be6e18ce4827f00e410d94fc81df026c007884f004e1cf401c821b06de03bc13b8263027e06bc12c8b51008e00343379036835f0dbc007884f004e1cf498d81ed00c203149778e2b035e112213bc36f0e7a232475d8047097609dc12c413f8136213c013873d0cd612c49bc844681df0b3c09f88c90136213c013873d0072086c79684bb02de03ba223c039004e086c258820f29e63bac306416f801e05bc006936513461b920b7c66f0cf904fe167836f0136009c39e80391e5a21cc25d813f0ad617d4a52839d088e49ac938867d001a129c0b7823b09e115ae007856b0cfa00349b286e5841e207a33ec011010241ea223c9a30cfa06340c0844c827f0dbc39e8873002200e475d85e1027e268ca478b3e827f0b54a8e8ebb00221cf4596860f041e04fc6184277a6363fb204dc0390436026c013897525ae082c13b82630dca3cb4381873d0e12128ca5e845d16563ca4780884f088e289c33c88c903462cb487a8450944f213c78080270e7a026c794803904ee098c009870312ea4b5c796821b0e12128ca5e820b0dca111c0238ff1144e09647358b2d85aa5bc2513cff10e7a3cb498d8b351f8223247f644478072)) (q (ReplayFast.packedGroup 6 0x3c3454f883f1a3f3584552483f953e5a645b18a96897329f455384b92b9a067454e883b1a3e2a6441f867b29a628ba68fc19d10ae216c5548aa100722fe454d93ad152a22f48db8359115e4b2c7a6832c89732a9cae6819d153a29f425c8039107e347c705c8bd236e0ff445792cb2281347e77d95cd2bd520fe01c8efb033a20fc1fe95ea907f213c68f883f065a21ac43285c10cee4c5a41fc03901ca48e225ccaa72b9a06744278a9d14fa2aa4786883f153219ec8e48a9506b2382c196832b247203b4013821504264bd4075866b297212e2705c3d3113a18ec31f8a9b004e0ca49b988670b7d19ee1af849d0bd203947c380270b863e342ab818d0cf520fe5548f0d182a0f4c6fe8a2f06be20fc1964dfd9a1e06726eac733020e32d2181c43122ea0d541fe8c610fba447c19642eb85d602bc1814dc9a26a22c26dcc5df1f5d36265898d891b05130e2f18f8c897f12fc261859898970b9c62548899de22222436cef110d9149642e852485931274164497d912e25f26ccc8971b3136c643a96a89373168c4dc453f8d7614fa6cfc8972c193336a3b8ccc89a751dc269465d86861972663c013198d20960c388249a2709847a8427985ca580206bc27901ad339642b8d1c8ce700e4339487b90f63722664c7e118b1253e09e894e8f87215c751414390ba1f0a09bc7e10ee101e609b8078826304c403c413d827a01e2075c0eb00f102ee05d8078817b02f403c40c3828601e204bc09700f1004600880c2828f00440a3400f801e051a078c00f01e1323e2078c08991b186c5294c398c362aba618c4a50bce171260ec1910d612ff62b984a509d92ef6461925723392b7e56891fd15bd05760ae815319412ece03e8a4096af02d45a8c5db1881075e0eb8a62965b01f453b8a41151e137c55c498384da0b02004c98f13060022595c8bd24a2289c92a86770011289e45e9251115a22c43f38401001127fe5de8ab89373502c95695a90b5e32a40688a32928f495c2078946933322ec4ba840b0812251a4bac8bb116222bc3f4913492bb3bec445495b8c962a0c1ee8aac92a72ff49f58c249297188c57c49039916095247bcefd13de01e2450d51d220504e609c8078903317042e385df096919b623d8faa89c306ac2f686b084ab00343f18c58845314e4226844b02be0a4403340dd8b461a0431e8229282503069c693ca80fb01f458380dd1596030457482550b9217a42f78adb1baa2bd212ac0dd1596095456d85cd00fa0304574861b0b1621346838afe888f186c653425584aa326c03e80c115d2186c06e844715e90b26072835f1e0a5344427945c84ab01f40608ae901ba2b2c58382c904aa19b456d8d9501ca0dc4270470381ca1382336cb150ad212542e68e8684ab2a3c2b4825500fa0304574858b160e213c53b82e5109a4162164c19d15722c5403e80c11031095643c92f9045300e4574421b8c32309206ec07d043601f45838255151e03740ce405d8e3207e411491632a92017416440dd85ca03744268aff0d7613a643c8b9284ab19b41d2825503390e961b888bd07fa0cac45888af1db2156c90c4255909a01f412a82f70be219b41b880dd162a1c0c1d2946d1836031c57a8fd515b50e9603e85f101ba19b442682f704aa1c0c56d8b1514ba0dc457f8b07143a27744cc88c903560e9484983f123b20cac22883bf267d0e9630d864b0b22074438c88790d7655242748601074a402c24d812b11ed1c0e1b880e518361384a364255909a2bfc336807d1ce23aec45e8af505c20952336c19d0cda1c0c944481f994e2ae2381c07d018119b603e861b0435169619e87028b0b35f4574456b940e101c45d88b1115e19a433392188437030457441d3909e29da03ec66d1572074c2b58b150ad201f456d819d05ee086c25d96250b0a16946ae421b85ee2c542b49731043620668c08ae88cdb074c336807d15b623242e58af483a7067433681d300fa15ac464941315ea0dc458a856915b657dc8198cf108ca02a44268aff08e62b2c2f8873b1faa3dec063848b023e1c24276819f0a9e092a0e9c1d3109a2bfa372c5692ba51ab60e88b5683a72ae417b866d0ad62c542b481d308ca11cc56585f111a64604574821b2ba60dcc25d83d900862a3c35693cd1b9d074e03e8adb0b1216642ce80a90c2a1b3455c82f70cda15ac58a85690c36234c57485ef04362a94ae9895306e603bc25d8c8b2b6e2a3c3aa935b0342074a336c56b162a15a403e8adb0cda0d7c42686d928b22bfc56585cd08e6213c25d85990c362ba410d95d28cdb2a3c3368ab9109a2bfc372833506e60dac52e8a770e070b9488b46e580fa2a3c3368ab90ad62c5456d86e50bde27fc57a46e5951e19b44268aff1572213c4398a770e7a0b9419b911714b919b603e8adb06e2213457f86d9159611cc336884f193e29dc39e8a5d1e0a0ce44cb80a912b519b68198af48ad700e457488790cda01f42b59615109e21347808a770cfa2cd455c4319863234d4547467d8bde0dc464f81ab0e761cf489195711e0a46748fb456b8cda00e45748af50c3215ac55c884d15fe19f41fe91892e3119f657a807d15b615ac55c85cb0cda0dc401c8ae90c3218f42c880f7151e1a1c0c8819d109a2bfc33e8d07114119f6172833903a22e7417f8aa5073a0fdc226456b909a2bd401c8ae90c32) (q (ReplayFast.packedGroup 6 0x9c57d91ff1e52307c0f881f3091a17242f785e90be23d42246ca0704823c0445c8afd0f061e14508898d13a20e94427887315663cbc63c874d065e3d4c06380e51e6e312c2e6848c983f3c0445c802724ca2bec6ee8ca9109e21cc7978c790e9a49cc7a982411fe62bbc64d8c1f1e6d445e7e1802724ca2bec6ee91ff1e523c047a281f9222e3c9445c911f195317242f785e90be23d9479b8ca91ea5447e42e884f10e633d4389911907a635349d5511795f63d147e18ddd23fe3c0497e947f2d3231bc890510399623e1287ac039109e06c4077809f048143863208f6500723c927fbc8cb1af6473c7fb41af835e3c04465877b109e327c7978efd21c23d4c75d9281004215fc83d8835097210e474e50e19e02213c7978f37097a1aa483d84b9036216dc5e8507ba09647fa0d7cf0111961dec81b907b096212bc7fb81a32126038c0c485bb1dfa1adc359857d1f86213c4398f2f066a06bc05a86371fb2428407384b8a12725547e1508d88024daa83dc77b1e0240dc7698fc2a0b335ec97280eaa06f232c33086651fef35ec00682d310593fb625784b101da182407549f386b627ca7f4c5c30b7e038c3b44fe3a21e003206fc4af0962037a7f0cd7b105d3e167c28aee9f6b1e143c08d5e9f57168c3208faa9e533ca47e14faba8363e163c08af29ee717b486c4d638caa358a79bcad90f022b52794cb2323fe3cdc7948f010ef63cbc19c8f451f86231c7b987351db235ec41592d90e12152c0064f739e523cdc78091ff1e5e3f0c46383391e8a5a647a98f051b2a009c5e88baf0c362d7c56a8afb0b9a125449b83a51e492d7e3c0847316be2b627a9cac90f022b127a8cf652db136568388fe3074a36527a3c3f907f6003279bd1ff1e6e2acc1a193249e6f47fc3c08ab706863c8a794cefd1e5247fa797d6d714e13ca61a38f23833a3f0a77eca3f0f0228ea778c8cb231a113422581a91dc30b640334e7ba26a22ca729c7370aea20aa047c8c10fae023a712c3c5069a0fc460d8b3b1c0338040c1800e9c03573c0c181469ba312c42df4db9834648aa6d5d3e72c8644d25facbf50f92462a6cecdd106552a5e2f18a96970309045534b338f922ec2594c7cf153f41345518fb095371ce416d91ef105e232c80e4a998ca20f8444e494d8356232c4a64a9786ae1c0a54acc0d095248845994a7d895236e2532c3f928a928be2bf88cb134e35ec62c48df841a32d41aa8dd090e30d6446f4241909a2a7c25c8aa50a8e09046b044b9897221c454a44b9952e12e439a884f118e001c5328873109a53541b88359145e2dd453e4a9784822a5c2f585f10bca2a745179457109e380254bca97153617bc2f48a991b3a46ec54e4a9b945e2a5c4278a65016a090469b8d9c90e3151c120841d1c491a9e0c480f08a4f06fc0f3424184821a04ae64241909e2a742a386150972299412087350e5e1cf439d8aa5153e3c142938a4b0d4e21ae2f788c91e6e06ac1b8867d02461ae473d818b0a9a19fa293c4b904821cec3978a9f0e6a2a9454e86150bc221ac464861b153619646e186af1b56160c29394ea90d729942a386a7966e2a52120ca65153a185425c8ee104822a642f08c9b200e2aa430d8a9b0cb230046e180c70c922a543538a7d184e216466146a7897203ac07682130c122e0438588710f5e4dc459446498cb2178446495d50d65090677082410bde192454a861b153600e455488571e46299451780470b4612e453e92a506760344426886b1496394c13b4649848217bc5178a650c362a6c01c86a7155109067708a650a8e12e430d8a9b00722aa442b8ef11e523bf461382410c913ca654a8a65145e1a9e91886a69de3327c4648873109a0dbc5254ee194ca12e42f5861b15363c4c54c8ef1152a327c75d8a2f109a3b843534ef1897217ac30d8a9b1e262a642a38ef11e470c443534f138952562277ec31123661a9c54c4ef18c362a6c01c8aa9083a299425c8a7d184e216483c824183e2090225cc84d09713bae9f185d49d0f17a41644e6b8c2e3c4a550c94712e9192653e8a95184e41e22eac5d5092a164442d85b10c92033c26544b995423bac25c4aa19dd629f47438e6b15423bf4778884f14ca292c35490929dfb009c7358a9b109e4ad2778c3590042424a775c027153639ac5548f53153e213c1888aa110aa162c35d94ba9dc353545ba4e87804e39ac5548a9b0b162a7c7438aa110aa1aec4278b8b14c93a1e74385e914fa0d7c53e870309713a1e7358aa91542009c42a8a9b0b162a7c35d8a99033a2e2c3534e6b804e2a6c2c58aa1153e1aec0ce8c790a8e39ac64d8a991a6a1a9a735c547033a34d425c4e2183560d5c22845479e1a00e477d42a18a8e0a8447a4e1f86aa112a68fc3e11c412e1e3de83df11351a9e25c8a7d109a2a7c353803911762a6c77d861b1a3e139489a88b1170e103c3ee92f4907f22ec1ac919d07fa5b3c15e832a8d4f067442684b914fa20fc30a861b1536009c25d8e6b1c3e2a541ac88c91cf6292c2f586a69cf7232401385ef1e6e1b640d5865b1e0a049435c97112ad939ae53e861b1536009c25d86150972231439a8e6b06be17bc4394e6b8e6a23140ce884d008a292c84485eb0afe1a5425386af134e060497a483f833a5d2c78685a328ae21340ce883f2bd5387e786884d153e067459b8aa4907f) (ReplayFast.packedGroup 6 0x25f68ff8fc3035e0dac78088c70ef63bf402280231ea61d342bf8c510bd64a044158f4b0ff125ce7808fc306d618ec4b98f25004e2f4431f861b1f0a06bc940884f1ea63cbc354844723fe008c77e49739e023f0c31d88c722aa12e44b98efd00722f4430d858b12fa3e140d792811a663d4a4becf011f8618ec46391551e7925ce01c8bd11f863c041b5969903e63d4c30d884f088e271c797454d8bce010c8b28d23033e3e347a5800c883f232c16d857f083d12361b5848c888f11ccb4c83710b1626cc7828d21132d064eb3c92a72266064a1b5c36b088e3d14780854d0fae3c943d78fc31b7617760d8824086d72f442ee957f12e63bf47e1884f1e5e111c7a2833b05ca0dac05a861b0b1634fc368859e92e73f0c780873517a21774abf88c70a9a1f5c79287af1bca1f0c79b45dd888e3d14780854d0fae3c9442c87af1e5a30ea2a6cfc31e0217744628f85118e1534792884f12f917762238f450a9a3c9442c8f011f861cd43bd882b0abe3ca412089731f0a17744278f2f21ea2f4438581f11fda21cc1b88ca92afd3fb67e185e9253a3cda2eecf251dfa3e147e190591ea6177450d8feca0b33e142238f451f863e5c79b8fab21d925ce7e18f2904823c0439a877b1056213c2bf81b11e5e3d4c5e8897316af2d5c77e49739f863c044278f2f088e3d142a68f2510b21cd464f957f287225ca794cf011f861cd42238f450a9a3c9442c83e51e523e144278f2f20b23bf464f957f12e725cc38550599f86213c79784471e8a3d4619d91689e5334647e14d11909e3cba2a6cf011f861cd43bd88b9105634447c2854d1e7934667f9819c8a9b22e46f6854d21d534467808fc30e6a1dec45c882d1d5a292a532c8bf1bea292e89a88ac8beb19a484644d99af61c242588fe2888f3f0c68c835914ca34646888a4b09b212f4780877b109e1cd41ac88c7105621cc384854b001a111c76c85f49a333f0c7a88f291a323c94abf8d111e6e215c5258f010ef6213c39a8f2f20b212e41eb809f118a20b4161917ea0b3416478087351496136425e8d111ea2424c96c800d00261dec8815117816a186c67845d18ba23a12881c4050e6a4b649ff8ef3105a060c870c8650659424e39a84b30e114166780873514964164384507b8c3236da82ccf01109e1cd47a88d111e6e3464792885709b212f424584ad169223147c28fab013e174474282411fdb06c45e84f51949600947804d199e021dec2418fc29a23344482c8f5101da0ccc1068705065a01fc2588a4b09b212f47808fc306b225544328d189ea341646888f011fa20ccc7a88feca0b341646889373096241ec006840f080a292c26c84bd1e02438410690931f0a346479e88d0a12703b484950e194961c2a83dca4b042a1c2c82ccf011ea31cd47e14f3d909e12e47f98f2e8e1b33ac97280eb0e1934467808a4b248a3f0a525cfc31e0235ec5258f3701da1f5c792884f1e5e25547c28ff3048210141968359239255fa525ca4b1e021f5c79287af2205292e7808fc3109e3cbc3eb8f2510ae168c6bd87af09b212ec25e8f05149603842f7835f0342048a223cf010e6a111c3548c9f0f023ca4aa24a4ba3fe12f477e802320f6292c0d88bd593024b0a386c70d042a345a26ccf011ea613642d6c7d91a2113667a98bd51e6e136478087370b5a128c38487af0fae3c947e1910321123cf402249c79fe63e122d6cf531e02271c2d68fc31e7b23141af86d88b5b16b478087371f0a3f0c427835f1e5e0cb47f98e2b080a09024e3cf531dfa3cf47e18bd51e6e3e1442789c71e5d3cf626c80451e021dec2bf8f3d1f8631442f588c5001a434c0c093e1090d3cf678084d9008a3f0c2bf85eb118a41622d6cbd509b23c0439b877b1e7a122c25384a31ea23bf40228cfd1f8616b462885eb0afe23148939059aab2434a2d6c0c71e6e3e1421585d325462f4431e85910b593d4607086092a653cf65ea84d91e021cdc79e80e1008a1c243eb8efd018e3cdc7808f5121123f0a7a8cf2510ae3e142e9906917a243d47e14f3d9e0235ec79a4bd59e021cdc2548ce917aa03b482c4bd58952170c2f28fc289b33c043bd84d906ba3f0a26cc20d26421cdc7188bd5031200346bd82b10f123cf426c882e9cdf058c31c4c1f8cde19ac00648df905a3ad43fc448d95f61e0458244838e6a22e478187d71e3a2f64415840f0a9a120a223c07f1e021cd44278f2f06d60d641fd88df1db20cb41958efd01da33f4109907b1de612e21b5c4471dfa0dc41b54447835e3e14427844728323e4c7974447907643d493241af9e021dec2238735035e3fda223cf0103e63bf40138bd124ca186c4278f2f016a31042cf85c92cca1194003857f008a434a177c84b05de02ca1b5cf4503e60dac2e485ef0bd217c47c28f371ea6438442f858928323e147bd84bf0d090dae780884f1e5e1cd443988b9118a231c792941920b507ce780848d03e63d141b580071366368c5598f851172009c792917917a107ce60f848d004e111c1af848d1e0222e46d181f2888f3c94a6e92c30c763e344c0436ba3fe3f0c60f8afb15fa21dc7a2911703f20dc41b58ab31e5e39bc7928039088e2f42737cab31e8a32a6a1c9078989726cc6d188b90cf5307e57d885518f23c92246c5c90bde17a42f880271ea107ce78088b903e61c4c7378c6e83e7))))) (q (q (q (ReplayFast.packedGroup 6 0x271c31d913515aa2bec27291db158a015c1ae8e3c80af22ec04c8aa100ad15ae45d84070ad640044578c0506be19a489a86670572264204cc0990dea286c53287dd2a991bd604c8a89109e00e4571845f14e207cc45d8c9b10da1bd456a885f0b6e28ec6d1877d0e6a2f642368f1c88bf3cb44cc85468133213c559803915c621e4a4b80992c2a529204ccaff08be09044278a7115120cdc832803915c621e467a89d115f621744ef886d1be60c0417f91950132235a436c03924c9117e01c8ae310f22664a5241f3909e117c0f988bb10da10342079135181e0032436c86d03e617ac2f085c9109a0674493897312fa0cec4444927912e324401c8a81150a249c544497d912e178464885eb0bde172401c8a37147619344f54889a54a3dda22fc86d048217842f78889146a117c541884f1ea229aa22fc5e103e621b412088890bde28d41fe8aad109e29ac22f9368911307cc4be840d081e003489a88bb15420ff443685e10bd63cb4120884d139600e4a5383a111124fac61e4889874222245628cd1159122264448afd1f3a2bfa4bec84d12f926e630d8bdc92fb178444b8c910bd617bc4be8ac515f62a248688a3a92fb17840f983d30bd617bc2e4897d112e324401c89b914662a0466f819c9373502c24a85b118962e5a4bec897192200e456393eb1a0d21b60f9840b0812003445d9135115a1f7420389990b260f4c2f585ef0bc221b456d8a41151e337c427946690db17ac2c985e103e60fdc2058409001a22ec89a88ad0fba2664a5387af007225f455f8ad910da1dfc4278e2e92fb17ac2c985e103e6102445d9135115a266401c85ef112e324420387af137221b46c1897d160926e62f589991e5a00e456493cf158121b69f5861b0e362b447498ae683e7225c2f08c910bd617bc2e488bb12ea07cc4368593115e286c45896fb0c7644d433382b913722646a7b931690db07cc4ba8f2d112e178464885eb0bde172401c886d109e271c4c893eb2102213461e4991a8c2216c65489911466186c656499190b6264424a8d55187532a65608ca913231c8438d899099532b94a048ae6991b4bcc515834114c5291e52391691451320696c8e7a9897186c63d497d959228fc8688a8c8167186c059486d917621b4625897d160d312e2f58acb03e622ec458863b137d30ee426888915f921b64368c3b0bde07cc01c8ae516be474a61ec48d112530ee45d8bd896bf16dc51e4b57816a28da436c1f3117617842f785eb16ae21b45af488986d6381a436c221048217bc427884d033a20fc4368f5511112d7e0f985eb0bde011c45d803916be30ec3a787891b9130ee5148c8d1bf92d7e1a9835d148e294c2db8a2896af225c64885c90dda472c4dc41f392ea17842f58681157e271c56b884d03e5286e45d943f1b91271e45d897da66a37224b9c5e100722b442f58abf0b921a0430d884d18f632020f9c1f32145164e45d8ded0b2644d249bc6e5048224dcac6819c815b139c369859d015a449249bc8971ec25cb237dc73d18311b9644b86e48467213c1ae820d04651b5e70788b08da300ec77545d195562cd453444b99d8a1fe2223c74d0afe17ac41a887319fe3b721b5cfc306d6009c5e8861b1e5a111cabf8ca71e450bbe0218cab0afe17b475784f708ba02f4a9981208593199490842a98df60aa437b41f787c2355a004c8b9287e4a9c00441f389722f4430d848d05923d1442e8f2d187a162c0f98efd1a6628441b58ddd13a22bf43c282ee83e734441b581f305923d14223957f03ee1b445e141f7888e55fc246836b03e61c5c0fb8f370bd20b247a284b917a2377478086d703a247fc4d98da31f0a22e48bc8f248593174416445d580c615f429a90b28ba312e40fb8f371e5a111cabf85e125a63442164c1f71e6e12f478085d118960b222e8c84f1e5e12e45ab8bd083ef07dc5e884b986d6009a0fbc1f71e8a123424a836b1bba12e486591fe897312e47c2859103ee3d1424684951e0226cc76d8efc897352c424641f7833a1734246836b03ee12e438b81f31dfa03bc88b8bd0897307dc246849510b612e42ea8f85126e3c947d580ef0ba22f4249bcff30482123424a885b1e0200e445c840717a2472c2e845d58f0228644ec81f706ba3c043a7848d092a216c25e84472afe30f44d98efd008e442225cc1f706ba173424684950b46111cabf836b03e63bf41a289c71f0a009c5d780b517a2428449b82410ad63c920fbc48d097a0dac78087fb23fe31bc25c802d03ee25cc77e803b12fa2bf450889c728823c9401c85d517a1271e246836b1bba52c45e880392a5925f6223957f187a1e040e88a19015525ce1b585a303e60dac0138baf16be186c5e844b986d612f4637848d092a216c6ee86fa888f3f0c4278fc306d6009c5e8861b1e023cbc2238f2512e63e144be8d73097125f6463943f226a45524b9cfc3088e3c94797836b004e2f442c58f01118e3cb42468ddd0d023fcc120921f287e0fdc8aa87dd032648bc79b842b030e216c92d8d351e89111e7e1836b004e2f442c5861b12e612347808897088e3e144be874d1ea6175c68395f092fb123442a8fc306d6009c5e889731e02231c796877b11321ebc415855f143617242ec887306e23bf2223cf2f1f863c04223897d1d761aa2223cfc3035e0dac0138bd10c363c04b4c84471ea5) (ReplayFast.packedGroup 6 0x3cb46534975863e18144cc803900ae207c3d7921f109e2644120486b9e5a33ca40fcb831e5618643d88ae48f67329c9958f2a8c0b0c7c3d78f2d162a00e402b8ae915ea18644278a770f66181440f47b3863e2c5442787af14ee00e4574805715ea18645d98a8f06763b345d9921f22d20902302c8bd22e50c7e3d98bb3112e213c7f880b518260c7c547886b0362181430d8d0f15b63e5c5a889a490d72ecc7a88240863f1ecc44b884f0ad2304c18f84bb2ba50c7e43583591826259c60d83f1065651541098897109e3fc43d98c13015a1ebc426831f1de6060c62c486b8f662ecc44b884f1fe23f04ba783b1154a06c46be86048f67213c3d988971fe221ac30d8ae7036209044268f0113f521ae7968c648e8f40fc120460595d21ecc573431f80fa328a18cc84f2085045655c8ab70f622ad206bcacb1592293c562831f1b1e29a2056c0d70e5e04544ba80ad0f661d1c56580d7022a00e439786051e021c4c6c340ad81ae1cbc08a80390c0a3c043a3873d1e0a1c4c7968b0d12fa2bcc0d88241015a28fc18c8d610c2a21ac7b5431980722c448d98a8d109e0c62056c1b104822b242398a5b143226544ec803b0bb602b456c8659176e3b4a056c5db08e61624056497d81ae1cbc78086812ce63cb4445411581ae1cbc7968115161a2bf44be80571e5635824becae716222c3471d8afc83a70fb45f3411581ae1cbc39e81d300ae045452e8a5314ae4f1452a411583a6015c06b872f1e02045435e8ae31cbe2bba08ac1d300ae035c397874712fa2b2c5608115158525f60e980d70e5e3c0439789cb13be25f457149df923e1cbc02b8aef22be213c53749cba47e2bfa0e9c0d70e5e1cf4389860513961ecc52e949903a5272e06b872f0e7a29843028b1522be213c7f849c7966e06724d7c8571a3d26668f88b0a81af213406b49919ae6410a06bc7471322304c06b89af1616266457d49af8f6247c402b8b8315fa4f1457349918e8e304c58a8991044221343ab499180ae2bd401c8ae90c323cb452e87491b4d1d1e39d87470ea63c044c88aff14ba2c1c6a581d293231d1c39d8c13135e2c4457e803900ae264457349af8e8e1cec60987b116162bec01c899980ae2b944c8d3c5170525f68af819c92eb00e458a91f116161ceca5e4973956a169454549278bc249f442785e9013606c41208623147229541308a6f109a0d1c1d38d2f283122ee42c809e813749f401e8615013622ea46bc73d225e1f3c6228c1f21be003204dc73d109a443c622809b183e00343e790de917749f40d882412bee21340ce958d283122ae3e787729113020caaa486d87fa0d5c0d58e21089a0a3c8e6483f953223d43e28ba6907318f432089ae88bf0bdc44b927f10b229fc25d8a4d093a3e5c22f47b9871a4a8441747559fa6179c071876d0b7d102645688af0812263a2b5d1350dad13be574928517650ebe58a8abd1ad62c0a18cd0c710b205420f9d493048258147c04057909a015a04cc7b92895015e42784ef013207cc45d80570fae1fb43f589c7226a20e400640578132067463c8057226a1fa43ef8ddd1e5a225c64d8c9109de212c17382e5048215ac1d7831880af225c64d8c9118f2067427780990f5e015c0f988bb11620afc3aa8839001a1f9c7968ddd06d649ec59b945b22aa3184a5d483981024aca3aac099057e1f7461b800d1e5a3774207840b297513be04c84ef226a1fa479682b90fbe22ac0ce8f010cfb22342c9c39d074e0e4c12044ef8132164c45d81f3234e00e4458957119120afc0068573167a1abc6b881a9008a18dc29a84ee8b27326c04c805703e622ec44b867d057e213c0ce8c910eaa164c4cc840708163cb400685730fba06b403e8b37156a20e453f4755907e3cb40ce884f013219f415f805703e622ec01c836b2bd2224c30a8c390d661abc59b817f0ae615fc3aa483f833a090444b8c9b1922213c45d803915425854a058efb2bd21df4738823905ce225c64d8c9100ae212c18080b518ed19f645d88b08a430afca984099909e22ec33e80570072225c04c8521107e067464d8c79115e22b46488efb226a0ffc444886d0d762b9456b8b5f1ce21df2436c0391df6225c436488980723bec44b8c9100ae349456393eb16c62b5a436cc91109520fe45d81ae8a4322ec33e8521254919f645788ad081244d2290c56b0a4209020d7c8ad2d9e44d204cc5930482148404c81ae88bf490c55541afac2a015c45d8039193622bc45691351e062a0c5428a8d17f23b7a04cc0992c2a015c45d8039193622bc45692db0e7a296c5288a5310be3b7a04cd61500ae22ec22f8099033a326c4568e5b035d026611083111176168c04c95ab191a0ce433e8a66813302640ce445f917622ba0d7d5dd15b5026602b85931dc6090202bc8bb013222bc04c897515fa015c01c8ae308be22ec41f8c9b1162271c5448ad50c3606bc31d913515f659e41598aff221a53e44498a3b14ae0e74b3846f58346003204cc057109e29c40f988bb07a60fdc1ff83fd08024a9489a8a89001a026459e8559035616fc51d921d15a9026602b83ff226a47ca02bc8bb0132015c2069135115a026402b840d081e003489a88bb1542117c0f987dd0a9e1abc30a8da680af22ec74b88bb115e026445d88b100ae19a41af92190655015e51d88bb013207cc43688b1180a)) (q (ReplayFast.packedGroup 6 0x324457c884f29a629ea0f6c36f118e0b6c3a78693109e09640df81ec961b177c7894b0b8236047c2f68f04960b06ac90d8ad78aee3ad44198eb723a22032567c8cb1c412ade4619251156d2a9633188c321d22a92564c8c30fc22a2a55bc8c3151655c43f3800c954b230c92a957100192a8630d8ae2953f27844ce8b26951b20ac416870b0e1215dc2bf8ead1f36085a545c8af115a0ffc89a45f58bea3fda530c74523dd29764d1846c94b70e9c1be89fb1b621dec520c7cf153e1dca51fd571220e49445254a2f8e7247ba50dc2d3119606ac90d845123a24e0250cc06500c218da4f5c30f10a207a24efc4bb004d2766ac986ea93a7031400895330659272ea1d9193001a0fd474e87f292b75aec0534953a8aa578c1964895802605522cbc29302c2019a242cf010b2e32cc2424119955a04648d845698ad2226240fc98114762a248868ad48fef06c4310477d930224d466747778f6a4b0a32ec93515c918162f5892c8b0b2ecc57485b715b515a644d895b169d14e62bc847f09ed072e70985cb08ca1a145f08f7a82272134581884f14f6072c089817715f2009c57693c5162a2be40138f4109d6329c55e89d32d325b420e5c84f14f6044c0e58abd12960ebe2758ca6839705dc7cb81771606044c1d7969903950ebe4278a7b02262be45228c9129a5072e58a84eb0f0e4ba20bbc84f14f62b3c42681ca828b09047868cb8822729841d78b15118a14e40a2819d109a2c0c0e8873510e6044c427817706be327c5498bc3157905164278a7b1616044c530884d160605146a44539822617bc427884d02ed0ebe1d796c68a1335f457643af94c2213c53d81d10f0e044c56787271a510c7e071895485a3068c77a4113875e2c2c4268113118a0b440ce411382260672168ca610a122c52089c84d05ee044c3a683af05a1044e2f58113125a327c438831f14f50ebe42683750bd61cec0ce83af10e243e4275c9cb1e190ebe0ce8a93075e23244268abd14c2169458143af8e76298442681131606327c0e88b7514890dd639d85eb021a15fcb4c884d1a06011451784a309ee31f4abd431f948a2a4c530884d17362c0a145cc9f06e206ac228844d27d20a3c033816502c21ae44cb84eb1e0905563b987770aaa145208cc64b155d044e0aa81130af2157c2f5810d00ae213c426828b152a04640d892fb103e0c7c1ba856910ae3d8452887231ced0dd61ba8ae91d462b6a1bad2fb033a21341ba8f49166e2f521bac8071cee4ff218fc7af063e3354384428b833a213401392fb21f21bc41d8858507622cdc6be8ae282ab044c2bc85eb10e6043402b877b02aa0d7c03e884d033a1eb41458297188e0dd454a8e29075e0e4c63a841905761c2a1bad493004e5a8497d895282ab1dec08985730af217ac439810d00ae213c426819d06ea1eb4145829702aa009c97d87f7090f0e4c0f9c405080600320aac84d109e044c2b9810d0bd6015c54a81190726101471541199e1a24dc40f41138bd6044c08c853902aa011424341558226046429c85eb10e6043402b835f02aa2a54426819d1c525c9403086050c6d0556086807d0bd621cc1af8dd900ae213444a89ab285e21d43788b3707ba197452b41198bd621cc35c8df909ee14dc2ea41138bd621cc08981190d6e37e42434119822617ac439810d00ae175402291e102321ae499b81f3152a21340ce8e2902aa18160d883af848205441d7415593463f640aa41f3821a015c2f58873066a07cc32d92fb109a22544d582e521f2276437841f383e6009c7ec86371d3a05648c1800c8bab17ac243c4f709ea11744ef41138bd621cc0868057022613dc276804523c24cdc08c807d0d721adc317863b0aae36d40aa8d99109a50ba0aac05725f604342f58a95103e0674714867f02a23a74120411380c617ac439810d00ae14d429493e10d5e42cc08c81a10c763d2c6ec835f001a569c6da8605199a29f41c68e29188e3572086c74d118a15fc089810d00ca14dca5a410d822617542f5874d118a21cc2bf810d0d2a1abc08c81a1034e3d2c844800d08ba31443d38486821b044c2f5874d118a21cc2ea835f1bb215fc02b884d18fa331c22e802721124bec7ec810d0232170c35b877d01062cf49b641138baa17ac3a688c510e615fc95590d302321ae435b8557109a27ac08989a726da00343e7865f0c6e018486b94b482271d34462857f0bd621cc2ea90d302321ae44f5884d25561adc2ab810d02260d7c6ec8057004e4bec9758fd90c6e01840ac94b503de435c3be84a10cca029c00692492c3a0554ade477da9262ebc33f8e9d0ef927ae0328539296917562bf88c50e9a17ac022908909ee11742ea89df909a121a4ecc9d923022b924ecd03d2302294a4e5c1b125f5224655591791501033e1ee88148197033c0658b268c0b2c4458a877f1e5a222c30d8aed0362213ca6f4115863e045402b86051622224455e932b0339224618f811500ae2c4442788911d762134aa34891909a2242435c84f14f51d6e93e8d82822b045405687af13b2272c435875b13222ac24ecc6051e5a213c18c886b1397213478049a5810601fc06d8b7e9333358456a49958efe39724c8c8bd12fb22bc96d88ac92eb1c2425885c1116e0624715481f909a43e40ce431994de2cdc8024115863218144ba831f133200e402b881f022a) (ReplayFast.packedGroup 6 0x4fc53f8a87150618646a0406980d61cf43f0912f1322013c02b806915620c14556406980d6015c39e87e10e1607c4897804f067e01a456980d110be213c02c8a6e80d301ac02b873d0fc21bec384848b225e013c01c80690c320c144278ca714d501ae02b873d0fc2264437d8709091644bc027803900d228c451c8a370c32213c6538a2a80d3210441b8879215e2b4451b85d31dfd013e3f0898f2c0e218c4ba404d931e4f1a018c043006101063158f5a8033012c00c90570081012e0258a091442022c013404b82e62814044808d009628341c08bfe809701a4035804d00da012c027808b1f2205cc5028a2100ae289432580870bd626fc50040878c36288402b8a2503ce288404389ed0e261d3c11341e79442015c512806900d60134036804b009e022c7c8808713da079c4fa835d109a21cc6af88c50c91079e0f38173140a288402b8a251a1e2f9c4f883dd125a27f20f3c06900d60134036804b009e022c7c88173140a216c510808713da27a40138a090eaa289432581e7141a26cc3bb8a1c83cf05cc0f347559442022c0138a0902e6281404680570ea9089e50e806900d60134036804b009e022c6ac8f9082e7021c4f68a2111560da44f88335044e05cc4fe48ab9442022c0138a091156283430b822713fa45ac0ce48ab91562884034806b009a01b4025804f01163e4402b88c5144a287442689351abd22ae510806900d60134036804b009e022c7c8808713da393c4268a011abe009c504926d141a015c2f08a2510e61d3c324422780d201ac026806d0096013c0458f911442021c4f6836f044e289402b884d117a28346af8e4f14021c5c23985d71771089e510806900d60134036804b009e022c7c8808713da089c2f0884d000e357c324c9351439089e04389ed1442089c50e874f000e231c6f285e5109a011c0f64227944201a4035804d00da012c027808b1f2224d4848408b9442022c42789f08117021c4f68a21011612ec4fa408b8c9227f41138a050116021c4f68a210e7a22ac50481b113f20f9466f8c3f13d2327c50648ab844e281432489fd010e27b4510873d011a186c68789e9193e1d5694e8a0c8c93022c04483dd066e30aa113c08b1442021c4f68227141a178425d89f510b2213c4f888970eaa185430d8a09180206c40638649184e330c4fe47559442021c4f6873d044e283442789f1097627d43aa8a7d13d2272c50047559442327c3aa89fc844f022c44b8a210d02089c45549cb944201b40358069009e012c026884d033a34e46af48ab9442021c4f688ab13fa188c045887500da01ac034804f0096013442680071abe358450e48ab810e27b451084bb109e27d44f88755866e05ca045ca251442021c4f6873d011607ae45c8802811728745108a2500ae283404389ed0e7a022c0f58a01181a079a0f5ce691442289402b8a0d0c3202240468f708117022c036806b00d2013c025808d009a1ebc3f081eb22211c8e25487548d171d442bf8df1226a002c20f82db0fba00340d18db923a21ad22b5c8bf14ca37d43ee856a89c30b6c1b6901e884f06ac1aa85ed0e963ac40218ea72d5e038429c806702c2058c685800d0ae63d2c27043818c7a190473442318e8a30a2043ca21010e0e0450e41ef816a400a043c06900d60134036804b009e021c7c8822103de27f4426819d109e357c38c842714025a644f483470461109e034806b009a01b4025804f010e405c7c841ef8e4606720f5c77f1009079e0f78a0482e70ec42134105ab26079a043ca2102e607ac4f8804d00da013c035804b00d2444404380890d161c8c4fe88ab020a28444e58735118e37947cb89e909e637aa4e5c173011602344e54a11940a27c408281ef14190416026806d009e01ac025806902e6444434588ab0e4627f4110808b011a04144e5ca1d022a2012455c72313fa0ce41a389f513d2127450281ef141a327c581909083df172c0f748038fae25f2082c735010e022464f837513d2280405a85db02091c8e1d88343084d1a2e036806b00d2013c025884d1f6908ae1b5888a844f17245068a250d16408c3208927140905ce0b98a2083df188c8114173909e05ca0f5c84f144105ce045806d00d601a4027804b011a01340f58a1d162205cc6af41eb83d6291411087cf045607bc1138a110f2e1bac94c8fa9071a1dc459081c30a524524975882f0f72272c16c8270852b3a8470041ef845607ac4f88a45044201b40358069009e012c026829503de357a14ac7cf0f2e1bac7d48b212292482c3dc422b809a013c034806b00da012c58a8d5f044f27c40f7c1ef03e207440458087044e08ac1a183470e4a27f451089e92d3228020f7ca45209907ae110806d00d601a4027804b009a275c5888d5f03d607bc0df82950e4622ac50e4723948a022c04687870e46200c3854b158f2e22aa588c84d14412916036806b00d2013c025804d148a357c5108b038e26067439a873b143a28043c392de90071ebc4014aed81da4dc2522c72f144109164f182449297068c352910728e521ae1b1921a8d27197c32d800c8ce709b41f983928a13099c1cc4177962e044e0bb81130d263aec55e886b076217ac33985088d27044c349867315f22bb44a58b15109a4f145814673804e1cf4339494b90d61a4c089894b09d6001c6538abc8d2705dc2f88a450bca))) (q (q (ReplayFast.packedGroup 6 0x285212ac9e1005a21344e8825513ca096471989dc84b3095c12a89e5118e23144de91c91399095e42789b084ab21344e8803900ae22e44e489cd278a2772122c2451392164442d802b005e27842da864b0c7a044c02b89cc848b27843768026846b168c2e69082844f1cdc4d3417392f6105c15f927681e73d6453740c580fe020424384188137049c404406b8ea247ba027c031022644bc39e884d109e12ec027806b02e63aec12a82350136218c11387af0e121c2c24584a3040e096413880c501e649f413b8065048a1dec12b4277a5d63b9a079c1b12b1e029c07993050c1e142c31c4271809e05cc39e8031109a12ec0358235044e1ebc384806300c21eb41224259833e4b0476442279d7638a42758113044e3aec71484eb1672044a04dc04f02e63aec01884bb00d638a427581130e7a096404d870884b31cf4027836f10e605cc7388ebb006212ec0358e2909d6044c26e825901371ebc04d425982e6122c035804f1d7600c411a873d225e09541b7884f109a044c385820700d2096416a82450ef65c943d6852d1eba49f412bcadf25c65cf2122c73d0e16081c0b984a3009e3aec018912f04aa02042758773210a3ec40d8813d24fa3fea11ac173009e0dbc39e87cf225a231c7d482db09aa20ca0b9c04f109e213439e81730f9e231c7d482db0d5238242a5883282e71cf4027836f046a232443985c9193e011c01884bb00d638a4275884f033a21348978173048a1a4c12b42458b0a0914568861b13310916122861b1a1e098e6b08a3a848b2e5c7db4173809e0dbc035873d109e213411a8c9f008e09dc0f88031097638a40ce811302e606c44c085850f0e2b7c3258b97150a399451b41738c76013c1b7806b0e7a213c4268235193e011c13b8207119200c425d8e29022644bc12b81730fc6083c1224173808e09dc103800d0346098c3d7870902e612cc23089e284c709c49f4826284e3160c35a8fd904c73acc226425784ee081cb6a82570fc600340d188a105aa114c98d825884af1c24b758f311dcd08d6035819d109a00c4089823528363c6ca098787036208ee4fd8240846b1cf40188113097601ac11a87af0e12122c7bc8e2909d621342178ecb1b1609040d8927d1ef6266211ace2909d6026e04d8227836209040f3cdbb027e226204dc4eb167101ae027836f006213ac25d884d022644bc39e816f00d6379464f85e9118e3fa421b84b1001a038c0cf85c1024618ec236809b06164b0a04dd27d0f5e1c2c11d8cbb1b5101ae39e816f009e12ec427884d0062044c897804700d612bc258800d046a079c0d8866f044e095c04d87af0e16081cac786130c1e029c2858e6e813704c4275884d01363584ad2425780622134427804f0e7a05bc023823500d612c4897800d022612ec0f3866f033a06c41208dd30c1e1854649423d87ca3aaa113c1a3044d08d635481ec83cf079c0d18665044f1784464931283cf0674426817da4fa08f49648c9c82e708d413887070ef2043c3b941458882095c12c8207263501ae39e816f09760674426912f171a3ea438487e3001a3b1c2e485e100d649f411e92c9215904c60ce82e115e901ae5e3866f1ba62f047f7404f8e7a013c7d487090fc601ac76385e10bd204c2035c73d009e1c243d784bb006213ac0b98112809f00c425d884f033a2134089873d009e08e40358e29028a41340f8817d0362079c03b8a31155a30e468741e7950628b42db8a84828b08e42758113165a05143d7870b03e205f40cdc1b1011905f671482411bd230d490041459c5213ac044406b809e44bc39e84af096205bc006804700d604c433285e112aa3fbc0be8207262621949af4131897600c44278b2d09d62134089813124fa022a098c4eb036257a404d888e80d744bc00684bb00621cf43e7904d040e3fbc4aa806b036219bc46b958f08262da44bf863880d73fbc4aa87cf02de213c275819d24fa01ac2e08863028a04c479c8e9b25b9051605380c500c61604415877b280901ae427819d25b6061c05387a50289013e24584bb006244bc39e8373009e066c38581f1040e01ac4d981e725ca4d942f4826301c617040c38181014e048c05d823b1e723e5497541e7822638a47bc81e7155a490455841e7833a01dc09f8eca80d7213c0898b2d00d638a4275884f033a213404681b10482309cac68ab320f22a22035c06b26c9066e27581130f5e1f3c3f1800d00d605ce7148088811b022c61c8b371541022e7908c2481131fdc2b4406b8bd2038c439895511a5013e1b9873d0086128c253804f0f9e1c1c71c404f80860dcc2f8873d225e0954b748e71109e2134018870b040e4b047308121033606843d288d31e723a6c1e6877307b22d0c41440318e7a1f844c8806b00622134027406993864dd43b9404f8072015c93e8efb2a1500c603480f70e7a1f841b9806b176644bc4c886fb0e16081c0278057007221340ce884f12fa218c0188f79007249f40448ad110f22662044c897192200e493e87e10e12122c04485ab0c763d9472b87870816003410789710ef20e4404580a91b8e029a045cd85107245f2044c83710be021e6b08a888063010c12a80312dd2270c617406b917225f2034c06b0e7a1f8437d870b03e244bc027803900d22b445428e6300db213c536406980d6015c39e87e113221bec897804f00d2) (ReplayFast.packedGroup 6 0x2a120f2c1e5146e173c7388ac1109a2b8c2d085e91b460e0418045a18b422b844268ae303ca28dc2e78e71158211cc2eb93d68b9f173c57488b90226231c5578db70339173e4268ae30f0e173c5728935022622f45578d850339173e2d0884d15c63c246b080311e5916860f28a3713662ba402b81130bde2134571893515ca0e0425d88c9009e2a145a7811506df216475541e583ca0672180cae91b5a2b920f2c84d15c602d418085db0b9e17645608ad115c2015c75d8113155e373c54292af097623140f28ae486030c041dc8a7306de02d44268ae31a1e3ff42d08d3715a20074560875302de393c75d8ae5117a231c3f88130860329cc1b7830106762a144478f2d25f6151c02b88bd243e43fc8cb925f22810c0605a830094e702d4557834507620c062cd88490601296644783b1155d29161f59066944b216483c4a2193ae555a081c0c7020528765ab8dce942b101c457855b09ca5b740c5818724b527c68008c3713e128463978daf14ba46224f8d257115a27c44584917810601fc06d41ff91c2245c0ff4a0d83424b0408e4a09868237fa502d1bf00192806040807f096a004c10f49fd8f5e1d524f8c9f10fce10324fcc0eb235d27d650b877893e3566420b49ed81061f748a649e98fc61de206ec0dd15b510ce06d800d086622c2480c327014d227e480885e881b103444f49e5988a35ec96c800c93c321f43da8855245222624eec5bf09624c4a4e6c115139927464e8800c93ab479c8c149d1880a3bca4e6cf43161d22d646088b493971e143c1883893932bdc56e95c90c7a00e457549c5922e23824e0ca5f1cfe2a424dec26500cd26d622882df073526c671d8afa91b3236441c49ad95421b3a353c6a715f526a6b22841893434cbc225477d89c6192c3be8ae88097012c54f479580961e52065c04b1ebd00a6014804b0195267e014804b22dd1b46014804b0da120fe014804b107d0266014804b013113ee025802909f50a86025802905410176014805c925700a4025892a892700a40258492816700a402580b2930300a402590ee810b00a4025808489cf012c273497f809640324bac04b1b9925ce014804b2d3d237602588dc92b3012c01492128777012c1dd48ff809600a447f45a78052012c2d34947809600a4b3d44cb809600a4265492d8052012c7b44903805244923e2c02900961f1200ec0290096007247cc029133d02ae014804b015523d602590ce91df012c0148dca91db012c0148f6c91d700a4816446b8052012c23548db8052236a000c0290001236601488d891d300a40258b2491c300a402588f891af012c01488f4915700a402588e0914300a402588ee80e300a4025807080a7012c029485f809623b2420c04b11d520e602588e8906f012c7c5482980962dda410cab110722ab21f3c87f07cd1fde4d99699021913fe27f85fe8eab1c7c59746fb94d236dc55546cfa0b629c2353ca7312e62962349c1a1118a17bc09188731026062c35b464990624e0416e46058bda44122e9c821058115a619786a7065513763e89257128e39ea26ac187228112ce97b8aa6891b1d44276446d8e7e240a220c63b0cca19846cf889d001a09b45b942578356179c12b90d88473067c071811e83d323049538238812302440f4442f80ce02fc4f543d9817a5aec08f43918bce16fa16fc2ad05bd02761c18389029a02721b4c77b1cbd0c7646186630d65095e2bf93e7143609563308665001909160d58f7284733b5c00640298052278211ac355134108b676c802f9af64d4a016c73f005712a42f38fe8805309144ea823513821cec11c89c5005200ac01689bd005e3aec30285eb193e26b44d8887113524bcc05a85cf020100be01689bd048a275411a89c1139a00bc01c884f117a27244d88f9913520dc436c402f847227144e689e50c82215c01792a8805b08e44e2802d005608b44da885f109e26c41728337063908b620e824513aa08d44e0822d00ae279442784bb136204344268ed513ba1e1c4e8422d939a067411c89c5048a27540168029109a274425d89ad045a188c81986cf1b0908d611c89c504aa273402b89e510ae08d212ac84d13a211cc11c9033138908e64278255137a08e44d6824513aa3e5c4e0884d13a21c941b4423984aa095c4d4824513aa3e5c4e080290056213c25d89b1047246aa12ac24513aa095442683910e7a0dbc0278873091a03bc2f089c91cbe27321c8c9ad048a27547cb89c1109a274439282571352213c4d883471ac9095e12289d504aa3e5c4e0884d13a212742f4884f136a26c41c089ad0672095a1c0c73d18fd095e3928d6484ab218c426824513aa095c4ee88b9118e213c4f289bd136221d412a89c9070226b407788d70c2a329a1c0c84d13a209144ea873507021c9454a89c08703231c4de884d13a2213c1b4c9b1005a00a4116425584aa41ec4e6425784ae26f445e89e5109a27443c38255240e273212bc84d13a21e1c3fd8255139a107446980391cbe272212ac057118a23244f289dd137a21d442689d1166e095a122c6ed13c2091442a8c7913c909164f08255048a27141c0839113a21c5c38c89c1135a4abc73885e5234e393c1b4819d047225621c8c84d13c10e064f090a70d76423a19fc8af115a51ec4c742e186ae0ff47c342778cea4702138c3bd22aa562c4c7425986b6)) (q (ReplayFast.packedGroup 6 0x102c21987e715e653a43a98f9d15851696857872f138e2bba1c2c8210c7609041c28f1b08e21cd439794131ad62bba1c2c82104820e84857863b007200842e7884f0b4a29bc13089ff2bda17f41c287b313e2389a2e7c0390e2618ec39a873d0e5e2bd452a8f65058a33dc72045a580720e8431d8c370e822bcc6688f648b43013c0774547862e3082271c4010dc51356857888a86cb1d442bd84f682a704740a980a685df087cb5b87d50ee509c656a8adb09c64f1465f41e5894e15d427a417b82f6060c09140ab8ea20bba036c7370fae089c9b640218b4a2ba40108057109a2b8c3c380ab24fa01b4536827112b901b6010805724fa1694574884d15c601b42a38d6080db01b401080ab0b4a2ba40f28a53109a2b8c90f87e120a22b92055caaf0b4a2ba44268ae30f0e02ac0f28a5321720672036c5a100d909c61b288bd00ae2f3c8aa827109aa487a2d0c5a515ce168457445a5909a213c53685a5155e173c7968bd11669173e0f28a53109e29b42d28aaf109a2b8c0e8802111721f444578f550482101c5e18a848b4b213c536802111721fec20e85a5146e173c56885db15ce3a043e88dc1115d176e4278a6d03ca294c4268ae3015652622e7c0211172064a2d2c0211172064c4268ae32d322b04010847300ae49f45708e1315a10e0639a8990815721340f28be915d200845298ae311721c4c38c880315c900860f2884d04662b840108be90b4a2ba2010c0ab04820794529884d15c60084557884f1eaa29b2010c06d07022ba41198ae10042173c5724021815609041c083a703ca294c4268ae303a22ba41198ae10d761e64542835900422e645604381909e0e04536444787ca37fa1c0c0ab04822134ac68ae2815708cc57092fb03ca213457185db109e29b422385e1155e0e0459b8ae9118a2cd43bd80ab080a100c883800d0aee2d1c32440ab8bc22abc1198ae125f62134571884f14da079459b8ae9166a1dec4628381088e36d42ed86730fe202ac0338267217e2d6c44a8e010faa466a055c5e1155e176c0f28a53109a2b8c1198ae125f6213c5368b3715d223142d28b350ef6111c1c086730fe2043456081d1130a055cb0e90e504320cac1af80ab146d19ce14793ff07a2055c87245e1888e0e740f28a53109a2b8c4278a6d03a208cc57088c9077e17845748be90f0e42dc19a8347067228dc542828107e24cfc71045e1888e0f04997823315c223241ce884f14da176c0f28a53109a2b8c2f0867308721a4c7c78f3b0e6a1e64169821905022a123ccc1d105ca0ce417f469383ca00847828ac114a6213457191070d2649ba339c7990afa23240f28a53109a2b8c53681d128e6441c0d18d7508a20dc494345e1a65e1e641fa83f30852441c1684447909e29b41198ae103ca294c4268ae30bc2249c5428381088e1dec6a58ae50e6a327c9294447909e29b449383810bb624d43398446926b213c5368927070208cc57085e1118a176c88387cf07ea068c572844f058624d2223c1e5109e17845368927070208cc57088c505a20b0c49a8ae50e6a111c5464935909e29b40f28a53124e2a1419c823315c217842d2884d1a9e2b8a168d4730aee15f4168800c924f08cc57085e1118a0794529884f14da176c97d8295155e0d0c1d88b350ef6249c1e984050806441c006857710620b0c2114927918a39341c9839504ce09b453a87f104320ccc0c1910717c600323f8c7350f9e20b22f0c84f14da08cc57092fb109a2b8c5748b37155e23242f0829586b2306c1f88295270d17861198ae1109a2b8c97d884f14da2ba459b8aaf0bc20f4c32e884f03ca213492c465d919206ac92745e1909e29b40f28a5302262a1419c82e504662b8497d865d0bc22f3232ec84f14da07944268ae302262ba4542823315c24bec59b8aaf119224d45728ad119be28dc64f81ab06e21cec2268f0507ea1bca2edc06d109a2b9c1198ae103ca294c57185a115d21694a4c45cf83ca294c4268ae306ea1cd45608c9f24dd16960f28a53109a2b8c392871915820dd457245a1909a2b8c0f2915f14a50e06557884d15c6079452985a515090c063dd88e88467044c4268ae30d0249f4180838115a21a0478d927d022608cc542884d15c6213c5368db721da2abc51b96991c0640ca1c0c681046613ac93e8113150a21640f28a53109a2b8c427819d05ca074419c8db705fe2abc1db83810ff6111c02e8ae4888f231c0f2884d0e6a379492c4381a4fa044c4268ae30603447457442338d02044c0f28a53109a2b8c119927d0cf628dc2ec819d004629cc56083590bca44b45748f570cb908ce0898ad110ae1a040f2884f033a49f4275809f04825ccc52c41e583ca2134571927d06022b941198ae90f0e0e0475d8ac1009e1c846c38ae6870301b4557823315d2213457181e524fa015c2758b3684670c04572873d03ca49f402b8113109a213c4d98a6d146e0e0449385eb15a2011c11986a9150a48c4557438186022b944278a6d03ca49f44d984bb000e2a1450e8aae8603079493e805702262134571893515d21d3c46289b3109e28dc53680b507022b44493800710e62abc1ae83008703079493e805702262134571893515d223144278a6d13661bb42d1838115823aec223877b22010e060f2927d00ae044c4268ae3126a2ba44d98a37109e444c53643019b9e) (q (ReplayFast.packedGroup 6 0x8c08984370362008431f819d05ee21343a984eb0c46064c1b98043045638a465791e526364dd44e189a880d31274a4985e50046044c21b81b1004218fc0ce884d0ea612f42758899113a1ebc1e984d3195e01a49318131043e1ed49e28fcc80d3044c275863f0bca524c26988990f5e0bdc3a9800705c60dcc021806923c90b8e2c5862323920b8a269cd9f000e134a24ec5e50ea62a5221bc241070334640114319a78a29c2130ca8f278a2a220f6c63f1456350c533419389d6008c311803d194e432203bca6b221a298a011c84d15de008c013807680472bbc0118077a4fa01dc57a878709a903ce01880f28047008c7cb80770072044c0d8803d0bb6421a03bc02300ee17943a6884d033a2a5457780270042162c0c98a3903da2a1c34783b115622dd446391a716e107b601180770e9a179454a802724fa06740f6811304c2231c31e4261804601dc3a685e5152a009c93e819d215e21cc1ac8ca7156107b62f288b9248e13946f341938e9a179454a8af1109a2bbc0ce96991562064c543835f0cf622e4439419387621aec42e8b8b0d5a2be452a88b91b4501de011874d00ee009c93e819315f222e4426819d15de58ac2f896991ce221cc5588a5506be0ec43568a86832701dc013927d033a58ac03b819d004e008401196990c8101de56980230e9a01dc01081932822213cb4c8a6f156207ac8c081128327064c5588077109e1a4c537419380ee00840119699109e2de46204077993200f45698023007206c4089824110ae064cb4c940f1f6e3dec063848b00ed064e81f8ab080ef5a6451c8b55150e0d6479a832d07f635ea011c07704c2231c4268b3115de008c0c985e91bca001c0ce873524c229520c9c319022609840c98ac31ef22b4c01e81ed10ae1cd48fc8f7a863309840c9807715862cac3e8838103d9098657a85e115ea008c18c826115a50c660d882410072044c0138437093a213c45d8a8684c306c4120803902262134577878715861c8459890af1312168c42b8d61007a2fac316862b113a421c47689df14aa073c36d4193909a064a0f6c64915e1064e0c98af315de1af47c28b311ef22b0c0f680ef25c229520f6d27d18f5064e579802300ee17a44268aef03da231c0038de514aa3c146ca8735150e064c57892cd022507b6426895e8047067403b8023109a07b2011c2f709e62bd417b8a39158642bc08985dd0bfa00840d8824104c20c6454384bb14aa008c80243198676452c1f280cd10b241d44cf41ed808e28e456181ed259d01de8578ab1109e29bc341884f06322bd438a867311722b0c324807715e119ce45c80ad0bd2368c74386728e2b044c38a85e90e8219ec5434741909e29bc55890af2b3d1c564278a6f15622b4c01e88570d2606c43a34693a15e4b4a341cd1303624b4a339c0091f491926569803d137d0c6655890af0631190630d863d9b6e2ac22fec0270bc3177401044f389e600e4570858b24fa2dea2eec8790c36358480241b5875623b20adc15b036915b62b68a4e86eb3aec1ba45db8362277c42789368b4b04f41ca447195320aac474419788e2065a2b3cd350339150e3de88148a7f150c46b968688e3228448744338ace014c49e440b8aae0cbc0c68c08870b2c34013433790ba1c546118e510a7e236c81c40f380721f843858709094e128c87880dd856a33ba056c8b900ef1cd4401403d909a00f42d28077015a037408980390eb501de01e8077112e3c6c0d8884f048203cc1d3884d1b6101de03b88c70c76044c01c85db24fa09044278d7301e5037601e80dd283500f631d8077144e3c6c089803d0362090419b88c7109e1cd43e7904d01e62a8c7d88b1514b50cde42680770c76289c0898f1b0362090442780f3015a5634a0d40dd815a225c78d85a501de0e14427915f01e502b606e8af480ef01dc056884d1ec9079e0ab8e00815b01dc0108879015a3c6c45c8821109e27fc59b80f2827f02bc05b88d880ef02b4410803911a6044c43a81b104820cdc09f8e2908161d3c013884f01e601dc0f381f10f5e41349e180ee866f0cdc205c84f0bc10cde25d803c815b18ec20584330b4a30dc78d85dd086616942058821015a18ec61b811307ae3c6c42780f3066e0e1404f834310ae30ac569868327650cde7258026815b2084205863b0866169461b81131e3602b409f8e29109e03cc19b8027209a07c461a44338866067423882f70bc300e40d881130482027c42b8ad31fe629aa238c75f08662134077443390ee1d7c426927d04550e1652a838514a1102e2058471104248b4120440b88e206c431d8f1b116222b420584330fce16942e7875b15e9173e72f80208b4b2bcc1c28ad888e311c48278af488e303743c396d3070b190431e811300720082056c385015a044c2d280dd08e21e1c426941a88e3037408986411e361c4c410863b0b9e11c439e873b14a2336c55f45a5815a3c6c39a8026815b0e1431d8039004221e430c80ad0e8230dc11540ad90420e142d282410072008430c863d0c76037443d877f0f0e2b647b28a110e921c4c528925d13e202b495e45a58072008431e863b116222b420584330fba1f9c06e891f15b10e16410863b070a16942e785db916222b420587dd0865173e0d88f1a8b4b2bd42d285cf109a5ab22e7cad315ea1694578885b0e2618ec45888ad2002) (ReplayFast.packedGroup 6 0xe40108023109e2134026803d03da01f40e587130e7a21848c48d4d06d6331406b41ed91722f620e5c8790b16188c0e5848b0e121f84115404d909a213c07480070072008443c80230bd2304484f804d015a22f443087ed25760e3403e92e50c7643c4119836b0ba103a60038039004221e4011862303da17a4026808300fe1fb415d82b71c564e2487880e883db026c4268069000e00e401088790b16008c311803d03da22e4453886100fa1c2424581ca83db067400380230c4607b439e8a5d1bda35cc12041ed81363de401e8069000e008c3118f0503da21a443396e91f8e47da0f6c84d109e00e4010887914ba25f478e8daf0f5e345403e8c7106d6100466285d08137213403480070072008443c80230e7603cc04d41cb9ef2021c95b899881d31cbc115409b86d633ca034c069000e03a40b781310136042c45e88b282df4d644c7409b800e01a4074884f0072008c0989345013504c63f587ed12ee0032085cba9081903a659180230c46001c0348e0b01d200e40108d7d13fe4f14426949681d300e4010887911161dec241406982de218c0e5884d06a60cd400380e90216382c0118623026201a41208bdd252d072e00380e90216382c0e58039004221e42c581ed080e0904427884d033a57a4173884b227a1aeca8a41ed800e03a40be410b82de001c1af85f103da091c1ce828315560ff445e844d0216338a141c84f076229a2123c0070072008443c930d004507b60b785f10b9203a401e81ed109a5b62119c6231a7907b60038039004249b401141cb98f2001a0b7c84d109e001c0748e0b02de04c20bec8b124be47720b7c0e9000e22e40b783fd06b20c0c1d282471e1622c20b7c00700d2090445c884f109a03a4188819d02de1d34439833506be0d745239169252e3d54768416f800e213445c803d007200842c580230c463de4b6c92c91bde368c8eb4131800e00e4010802302622ae49e28ab28263001c01c80210046188c077c8791cbe223c653915d292d03a6077884d000e00e4010858b0046188c0ce80e90bca4b22074c19d000e00e409880e90b7e4a4c45c929f02f903a60748007033a00e40108675131e103419582b50b2635f2074c0070262067401c886510d24cdc19288b10cea263c2de84e501d205f2098c5c10cea19dc20690e1262d03be003835f0bd203947c68f87065e19d4647409b8c464a2a034c8b9142a4002003c069000e008c0898623033a0e0404d80ef2392044c12081b1004218fc2c5819d109a2acc94d8def0cf62aac55685f10e9a072a077c2410362008446384d70529026e1c08241036200840ce80070046026c7cc80ee8137044c1c08241036200842c5819d109a01a400380230c4604c433d8f612766117c4638fc9013504c60898857070209040d88021033a008c86e80690e6a0e0412081b10042162c0ce884d0046188c0b792c881df044c42a94290cf628f2034c02300d2001a04dc11310ae19ec1af94210db22afa034c11309d6213c0ce8ff3048206c4277819d1fe609040d880210c7e2134311888f073a213c045809b270d017653480b51465001e42680070046188c034802100ba524c0eb80230c46044c31f84eb113203bc3af8e8b0556162c0988ac515f6175c23780950b3223a423388fd09fd04c62c58def158e1aec2b340ef968237bc97e405d8046044c034802100ba001c2758623026203ba0ebca811bde2a22098c8c70e6a3094115877b009e1f3c826882b244e407410b81c30ee903be42781130c7e13ac1858899055619e4311888f184a0a0c3dd93c51f422a245388e8b1d22357a034c84f00ba001c098806901dd04c60d88241004e044c04f830b1c52292439a88c71bc901a601381b1048201a47f9802280d3044c5318859009e027a02ec0070046188c034805d046501a608984eb0c4618fca628def11210176275888f0362213caf4400780ba2134011800700d204c40898027004218fc2758d7d0ff6524c089889d298a588419c819c80bb01a4013805d0046001c098874d0226008431f949309d6188c42788c72d32027ca078241113222743d783d31efa0b641698d7d073a30943bd882b0af615d40338b67001901764268023000e01a401380210b16188c0eb805d1476213c7c98a7080bb008c003806903ae009c010858b0c46017451e8f9303390176011800700d2075c42785e50046001c03481310ff6044c01380210b16524c275862303da1074896819d066a5bfc31182e511163e4c3c9805d145107b631182e303d9075e09887fb0226009c010949309d65a6442786a7135a18fc44e81d71afa0ce61d883b714fe2934172833900bb074402e41938c7e4b0a098c113004e008431f9493109a213c4d5813100fa1ddc4d841318b16188c7c992b080d31cec0b7884d0e76001c08984eb007a38a40988069109e24dc0d88ced094e128c44c8caf0f5e1c2c878826d042d04c6714884d0e76001c011811309d6188c427809f048206c4098848b094e128c0c9877b06d625bc82687cf042e070c8784193a5c62b7a098cfa90455001e01184eb0c462134003804f045501a601186230909001e0348e290046044c21b81b1004218fc0ce884d0ea6188c09880071272343c4b185f10395001e0348e290046044c21b81b1004218fc3a984eb0c46001c16d88c70b92310c7be413180d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27740918e6d0cc216f40069647009a14846048710809b23242f7839b051500c601e800900fa006400e8f05000e17bc4268057006202b437988c903560dc4b74817b136900f6011800900fa006400e8f05000e17bc426805702260d7c3818937015a0a041f8865d132e084c1e089d28047002403e801d033a213400c800700ae13ac08980270eae327c046401d800e213401e802100ae044c8fe884d06d6013c01e80210c36002400389b300fa0dcc2f7819d0032015c27581131ae6223c0458241073a232464f81ab2b161974b38801d07ea0934379800d0cc22cf42df8fa3244500260ce884d0032002401e80210b16186c0118a3b2cca32b2011c84d001200f4010800700ae044c01191fd109a1e1c01e80210c36162c0ce8019000e288c026847315561aa4565404d809a1aa46988aaa809b34c4565402380462134004803d0042186c2c580190c9a167a011c84d001200f4010800700ae044c8fe801900ba11cc0ce80af016a02dc00d884d001200f4010861b0b16001c02b84eb02260dac3c98791009e20e451e890310aa1c5c17c4009833a0064011804d0042162c30d80090ada074403480b5068e167c174830705d6016c1db898080d307440048a330c9a1c94693859f173211a4034404d809a008a034c7930f221b0409f404d83620904013819d109a001c02b81132b1a27ec372877b06d6231439a8a408047067442680191476599452b80b5188200840d8904b048100760ce800700ae13ac6b9888f04820e740d882948033213400385eb00ae044c01187f7118a1d34439819d003a04341ae8019007a00848c08118807b16840134019800e008c00e83850032008200ec74d0afe1fdc75d9281007a01143308665003a3ef2011c0230482001c0268385004205c40ce404d800e015c4278023009a044c12084eb0062026c01394210efa3f12026c00700ae213c0118ebb006324dc0894023800e06c4011806900ee03240ce80d71d7623242f5887100621cec02640d7800e015c01081130b0a38ec40f40c9800e01dc02b802300d206c40108113193e01f439d8939130e26c204dc1130976013c7148115011101de00380570226008c034884f0362008430d84eb013629dc03b8ab8815b001c02b81130362008430d84eb0115026e30d808a80ef001c02b83ae80d306c42f587f70afe2314427803d00d21abc35b81ad143259ac0af817f22d901a62f587f7118a1d344398069109e06c402b867f1d3a06046da8fd90d2901a62bf8081035a3adc67f8f4a807b1d342bf83752502340c2ab8fb8804706c401080070bd6008c3fb857f118a1d348358019234e4a04022866521a600762ea800d0a6e314200cc007118a015c01e85eb0e9a21cc19a819d0fee213c30d858b097a044c340810d0442460453f8979156628c417280b50d1e0edc1dc859f2e0e033423a801d10820064064890d033203f201ec5eb0e9a231443992af06b20432011c007109e06c4010861b00ae044c01e8ebb1f2e008c4d5403d800e17ac7ab819d0362008430d800700ae13ac089803d194e1bc201ec0070bd641ac0d880210c36015c27588c9007a0134a498cbb00d20dc403b8dd319420e541cc8267210901de003805709d6044c22085c080d323242f5805710e6562c0348955001901a6ac59471001a3be4634404d86b20fc414a832d06560f04700961d21ca086201ec0070362008430d805709d608aa018c35907e20a54196832b077e0f04700839b056a35a2011cdb70de1002600f801b0b3d001e427884d0046001c01c8021033a002401888bd00ee188c0778ab2806300240ce803d00d2001c01c802100460134018809b015a2b1457f8e1515fa2cac92a8bab046617a431d91cb115a14842e040ad90f2188c35d858b10960b940eb409b807a067400480070072008443c80230c464a7c4c78ff3048257841154077800e00e4010858b0046188c9e2807d21c500c60048031000e00e4010807700450136018800700720084011804d00ef2bec9e28b06809b001c03480390042008c42e82608013067401e803100d2001c011862300ee002463c804c810f37d4953898f0dad00260048de880ef22e401c802110f2377459587d108120cfcaf48d66809b001c01c84e9004100f60188069000e00e40108023007a502c02680f7109a021c3fd8271063221e43118ca7278a263403b4087909a013400380390042008c311807d010e026c56a8aad2d3237bc55f409b810e013403e884d00d200c40038039004221e4011819d013652c43118def15f5026e04d8ac72d322ad204dc0390042162c04d96991566422c53f409b807200842c58ac521162a02043c19d000e00e4511802080ef172c2c586230b36188c05b8195076e35f2026c069007a013403b804d000e00e40108f99004501365158a35006228f40348a2d000e00e401088790b16422c7ef4031813600c442680ad007a013403480070072008401181eb03963c62018c84f109a00c402680ad007a01a40038039004221e401186230e6a1cec78c8c73010e43b43118262815b02b4018c023000e00c406b40ad909a001c0568b2b06d6008c00380390b9d02b60038069009a3e5c0568039004221e40118623109e21340ce92911946358498c404d8046001c026873b00d203cc06bc039004221e4311884d045501360748069000e) (ReplayFast.packedGroup 6 0x214a134c07f0106101c01c90fd262e0ae410b41139de609a40894231a1ce15ac203832d069e079c01c802106320a9a074c007063203a20f3c007055a42c420381e706660ad4733831910a20d7c2b5828921ce596c118435f8072001c1af42ad800e0ab401c835f9b122c3a144c2190fae478c39693450aae0a2498e42ad8ad60e7418c823180724d520f3c407007208c40f383928463001c1188407007209a404182b9056a0ab49a290fd140e0d7c1ca842d06e6299448b80eb10a216f40728db506f614643a2846308f61b9c7ee4373880e0d7c1ca839d06e3001cb1d435f800e00e4203823104d20ae49a282ad0106573c70080630a320d7c48b816f0b7a118c23d86e70dc2160441794e086bf08c401c840704d20ad450382b921fa4d142b58663118633f41a8835e86a7001ca7f8b0e84d33bcc13980611c0108c62038039046209a41a94231a7e208c21a9c85106a615ac89a96f906bf001c8d1435380720d4c9a2835f01da00343ee8007161e3d3caa0435f800e101c01c82e3140e0d4c9a2900106be0d641aed45306b90d7e00387d71e9a23540c18bec86bb031c003803918990d660038b1886a7001c01c840705c6281c18c818b131e03c41ab83511e9e3c52118c39304620e6a19fc6eb10a2288219cc0bb014d045600388af022a22da192c8ab12a10c6618c887900410c7eb1f9528863b06340c4861328be029a18cc03910ea05da185cc1f20ed09de4db8277060f1f7c00643058c3244fa0bec3fd02fa22c4182832b057a263a182c8ad2d9e263a098c0390041042e0b78131021622da181c3e5179907060e091ac85f31c7c66c42a786d60a9a087c26d12de043c26442eb8ab6153c35842e982ca0f42171c1c303ce399a153ce5f111a29bc1d88ab0852b020403f89d08517210449d4283a6c20cca08bc0e51f1a171c25793911f0e0ccc20a8117120204f47e84271894a00320ddc3f71cad02760dd809c84c7083476082619e8e32d2126c2a71255091e3b8901d105d09063e28dba83d323040f490ab131d07a6460913103d108ee258827484670d34195423182ae003a111c8d71336132a036c57f117e01b210ec82d0d2e20ba10bc48703cf079c1cd41ff87622894172822283db0d5c4a94155acea05520f5c18d0835075e16d823083a315fc3a1882a83970fcc80c41b191862a2a0d6c2db06c2112a0cec7911081066e67593b71a2d06564618ba12ae22a2c3f5800c83033c14838417fa0ea235c273417b9c8a59820b8c2550985047616d921a80430084575411981a623d208ad13511a9044e0f38392821b22fc9da40fd887e111418740f39af64a62077c3f9089d03a657b8995161d035e0ed873325e1033e3e7882e8193062c47240b98d76308415481fe815f0b7c1cb40ad8f4e073204dcf4f15d62b742c889c9110e2bdc4ce83ab074e0ea418285ff0c0204b458c8c6327ae02e428d889e811b4d1c4b8800c811715dc2be88cb20ba46344a1817f0352302432140778bbe01da044c5e303560c7203ec1ab06a20ef41f8844d1196476203bc4a90e6e33a480380eb0b8501a63f4898e80b70ffc200800d117e1f745454057883e25342fb404da7e62d1201ec36d1d7100c61a6857d0aee3d1c778402785b659c2011c3e1227500761ee8a248033215454c907311ad00261078f30800f213c00c800700ae13ac426819d001217bc00e8f0500462314018804d004e1cd4439835f00b62a34385803d0ef60aec15a867c80b7001c02b80310012008c46285ef004e1cd4439835f1c520064426801d1e0a013427581130f5e022201ec70b0e12085c0098b48804f001c00c884d0012007478280230062013446285ef033a015c2758113004e5084010861b007a0d7c439805b045601a488380830aee01dc74d81a7024a058c35c40778ee64a84418406980b619fc0068069034e1f5474d947b29f61dca034c12526621adc50c81631c69016e0d080e10245013646285ef193e06ac1b88123009a016cb74818b08a2209c9f3405b86e206ac4628a050de501362f781ab06e2048c4cb88c5010215dc37993e70d72154c2ab88cf02c6118c4a095328063001c01188c5003200747828009033a213402b84eb02260c7c0188027004201340729493007a0dc44cb805b00bb00342bb86612c81016e0d580e505a6486c228878b02c2087415b81c5009f0044b5d404d8062009c010800700120c7c00c801d1e0a17bc0ce884d00ae13ac08985c10cc20dfca498c5d007b186c2c58c6f0d4e1bec36786bb08e60be2018c00700120c7c01188c50032007478285ef033a1cd46228d7b193e3ebc715800d0e16037c4d392270b821a643bd811d0f4a08ea011c00700120674426805709d6044c03e8023007a00c418f8077001a01341b888691c560e342c9806900b90136003800900620c7c0118077001a006400e8f050bde0674026804f00b60ad415c808b114a048460087a5004205c4120408b800e0024018831f004601dc006805b056a00744eb8019009a2134b1995bd2bd20dac02e40778cc2370a034c77b06d61e1c3b98ab315121ebc067405b833a013c2c980070046213402b84eb00b601743bd877306d50176003805709d6223202dc7e52949013e0038019001200740118031009a00f4426807d033a015c27581130336104a026cf050bde23240d592b9132e)) (q (ReplayFast.packedGroup 6 0x5592241c007289d11d60038f1088e7001c7ff4469800e202a22fc0072ca5110600395b4886f001c7e7442d800e596a210c0072c451046003937a8813001ca784407800e5212200c00727490ffe003949e8767001ca5743af800e539a1d2c00727350e1e00383868723001ca934385800e51e21c0c00728010dfe003945286f7001c65e4379800e40ea024c00700910dde003837a86eb001c52f4373800e2bda1afc00713390d760038aba863f001c587431d800e0dda185c00706f10c260038a9085d3001c58942b7800e2332156c00710a50a2e0038acc8463001c56e4217800e17da0f3c0070bf106ce0038a4282df001c5844155800e2c02087c0070eb90426129836d008d024e7f283f91796027a026c007083a2bdc3119013000e042457b80930bae2b3489b8039274a55940bb841d063201340038af7004218fc8bc889d15220f4c5cf91c914f101360038af70c460c6478a93f3009a425406180bd12b501369f981b3009a441c77781548127001c0848af70c4600e40bb841d11a20c64049863b0c7e0084087816f0f5e441c636901282df001c18c8af7021205bc04941b3842e08c45a281e703663d9a118c9f71e7609bc5ef813b0732474447941b3968a079c77782e90365085e02693f31dde079c309850b2d1a479c0d941e782760c7c06141b397b6460c5e0831d001905be0038af7007205dc31f80210c760424311899d0632329c5ee888f14f22e041d9804d27e62f247778b0119ae251c14d830b001a05563f981410c060c72087c007007205dc31f80210c76188c9d29137159a001c01c93a50f9e4ef45808b150e5a2f2459440938c46024c447800700724e9489b8acd0c460ec49de93248213001c57b8039063252bc58c89c9012503fe15589748127188c01c8177113a108444740398fa20424118803903cd021e2c885950c0100e60038093010e00e40848f4f0632001c64b4087800e00e40848f4f01265a4c003810f0462024c20e81090fa200e44fb8b5901fe021c31d88b7268a42d40aa8acd094a15d44b0816f0b8e18cc2ae81b30142573c282806723ce059a0aac007007204247a7821716022bdc6f78020810f001c3e88319042e042404980391e9e021c0aa88b7216a2c0401087fb111e222c86d83b50f22001c4ce853d15ee162c7e48acd051612945b5868482df12941c841559976026a087c7d1021e055493182b682ab043c118947a821f043c049841d0fa2263c45b815502de42d4206800728a105be003810f0462024c20e82170fa212942a8854b0eb21dd4417828513d905563e8898f116e05540b790b50462024c20e87d10ee22f7c184416f8fa2263c45b8093083a05bc3e888b70212024c15685c6861315244f642ad87a60ab20aac0070fa2263c45b83d3115a043c11881090126107410b88230eb205544fb877303860c241ae82ad81ca001c52f8a4306920ab21aec8b7081a0f4c618832f066a0ab2184c98f116e05be6f0841082ab001c3ac898f116e107401c84db0b7e37842f381b3001a49f4319855d0a1e03acae780a10822143c2828319111e0e740aa410f84621f4401c82b713ee25bc0b78b59131e4d94087934518be426a0b7c231026e13e4084816e8013002438442b7800e04240498039154e3d3c5ee42ad800e2bdc5538dbd148509a601c8021245a397c54e4231800e1dec08480391c7d043e0878c450019026e4c788a91ce5024e003831902121f4401c8abb22ea07a4118877b0126001c5488f4f154e026c4494231800e2aec0f487d103ce04263e888bf115e15ac00382690fa222fc118810929b22c2401c8daf031a44d460482b72136132423090f084d31f4445f8109042e09a485a82ac85c71d4402185ed23e90ab69e080070072008418c940109662b746d28b00854f001c5488bb515750a260038a91110a2b72134c7d122f508c645f8a3e842f085c45f87d104623afc5254231842e22fc5b2415582ce055208acb5913ee09b4006898f0229085e00386cd042e07a455d831900723d3c8fd42178fa21e5c0f3c77109f205be003803900422b742c889c906323d3c2ff41158a1e1544b5d85c682270c644474109917e1372074c00703ce214c0038039080e0424074811305c6281c0f3816f1c4a0d441a78309022a305c67c8183272a263c0068ddd200215644c988d50bbe2c0452f8b131ffe3962074c109080e00e40418217056a281c074823106a20c2467c4231800e079c42940e9807204242038083042e0ae49a2816f0cc603a20b7c007021200e42b5816f1c4a49f411887df268a18ec48b80e515ee2aec6a18a428463101c01c811305c6281c1a88309182e33e40c1898f238e00320b7c007021205bc2b581e7063208c413487dd001a03840768eed06b909a601c831903ce15ac0109175054d08c62b58039004209a446082a682df15ac20380390fae4d140c5816f122e036c08982e32c69042600384070666042410681e71f8608c47838289268a40043d780e911860d4a074c007162600e407480208513001c0f38109080e0ccc10a8fc304622c4c01c8021226a03a2118c007007200842b58dc48213001c203832d0666079c0848e67040a0c248b34109800e0a240f38407066607c4779821921ce08c44128115163600342ac855b0b8e514c00381088513001c0f38407065a0ccc15a83930612) (ReplayFast.packedGroup 6 0x188c3798155036a1164396867888b3042422c81b50cf2225c80883b308122794076864109a63b64397445986e618fc0da86f302aa1164396873105d234f41454459863e0dcc31f845906ba225c084901108120ecc1ba81b506523e243548531a2d206ca084c1090cf111661cf867e82131bcc0aa8897036a116402f808706e60c7c29881090462162443e884b0ec232c2084c3d3221e1ccc6228ee5001a0c241f28b810212081c34bc94f1de612bc0c181870b8d04263998ba50e1e12bc08381db129d041e16d81091a75017e39983b30812041c106805f13c914c6887887d0a62160202fc0ed00bd160626a889c8a630b6c0aa877b0e6621f4622800d1b661ebc3b0882f204e4b94385884b0b02081c2c585310c861af43074459836a1bcc0aa8851218e1ccc18f835d0d2e009418484590e151a5e0aa8851218e21f444b87af1af61f64345835d06e6083434b8b8103e6442c199911503651a5e1eb8ecf182a06cc4f982308d17102421b8db288b307c400e41b58de606d41b9831f02aa188c43e88510e690be63a288df105a0afc61641b58de6055404381b505f20c7c0b7870308b2214486383730d160c241f88355065a499c4f780ed01d61af4779800d0a1a04ec255860b24d2118a345c87d06be44ec04a8e8b07d6235c69589ca88b31bcc0aa83730c4621441c842f9863e05bc361889708021a5a0dac31f0de60dcc0da81c982aa214421691c4836b06d41ba831f02de225c20080870de6055434586ad19c22e042c7835f06e619142c68647106e1c0c8da81b307e20be44dd858d0b1e0d7c22c893110a2236c86386a9039234fa356c6c30d591a2e18486f30d160fac1f6816f063e21f41b9835f264a188c747887d1396025446b474790a213723a0d13b063d06d61b9831f0f0605bc43e835f012a188c6c081b522751cf67ce82308e772f9c1184735885a223a397c60106b91c866cb8b808e03030c1cd4087810e0d7437983730c461804992469385ca2e040748308810f1bcc0aa808717020b9c30bc851218d03fe41e8849108608c426a80ff0b5d021e37987210e020dcc1ab83f1010e04c40bb86930659021e1b986170e0246d41ac84d504620c4407b883d1092210c0748177010e3edc1558fcb0bd625d2390c30905ca4c92378c7130e5a1bc238ac23109aa4432380c6f302aa2144380470389aa3382380d0c703662124a6983728df733ec17446f38d9a0daa1c7c3f107260a04ac5844b1cce0e3a1ccc39923060702378cf8302dd1b9e2e48f8d06b1031603f81c101891b9608b80e52ace1af2370c14107291b6635e87db25b11b5e1b984850bae3ba414546d183ce16fa367d36717761ce4106897b01da1484304938901d51af6320860d00191ab643e884a8d530cd41a38f8703651a9e1a381b28d2f21f45c946959b2e0d72312c6251e3d1a4e06380e51faa08c2345c31f0d0744ec0b74407a18e101c1bc802506e919fe17383d710fa13343b28382892f125c7bd467d917e39ea33bd0c70cee19ee428836a8cf30c7c3bf82e88cef431c01c885105d21e1c0aa46758e5a25f2339c36b245919be36187c1176119b63ee88b4867b0c2419e83748cd70db42298161023d03ce60480f28cbf1cdc6ce465d8426367211dc739041a08ea32dc51b00190aee50182bb173d19660d386210d61193643a907e8bf3216c2fc45e987e217a2060cfbf018119261a888108c6f01847fa45fb8bf619fa319c5fb0c6d003e2fd800e828f17ec0a346118bf618ca28ac5fb0a29008630880208c17182c010460f8c1e0082321d58f0041030e0618020827304e4010450d8a1a0082303c607004104d609a8020827704ec010414182820082283c5070041190633780208c7b197c01046318cb60082317c6590041188631880208c2718bc01045118a220082306c66b0041140e28180208a27144c010450b8a160082302c319166d180e18c8e908c030c6465345fd802612bc77b443d98364e1c21e83f721ce0ccc1cd81c3056a08648c480e88bf31c7c36845f7977e23ba238c87f08e1150e1f58542828b10f40a245f190fa20fa2f7c85517e917ae42b8d628bd30d5c8ec44b7969212da2f2c0831a89178666b8958836b0ea40da401990fe006208cc0d5023117764658b04845b1cdc11645db86ae3842073c16501cd05262088620827f21645c5401b803604fa062c149018903ee30284ec805303ec01445d590aa2cca2e8c87f1531173e461886c81570d44055454d8ea21532060d19901810a1e3a58286814b1cfc052401f803e26022e1c3f923bd07b67a381ec83cb1cdc0f245bd90b230d22d0c8c10d15167e03f88888b2b0d347bf45938fb2394a114d1d104511616398866c8af7177c5fe456d918248322b3c74b2d5d158e1b08cd281eb1cc407a45518bc61c0a083c733020d0b2e03282ca8a37177c83545198fae4a62287c45d2291141623d904089ff35ec01244f38c1a0082277c61300410cc6102833089d7408401044e78986095410484e689d3171c2a58c6b0969139e072835b065d0ce6b5d8338800f001c8074057800e015a272c0072b05137600389c089b7001c78344d5800e2722259c0070965134e0038fea8097001c02544cb800e158a264c0072025131e0038d768977001c2634299800e0a62253c0071c8d1276003870087b7001c1ed4485800e))) (q (q (ReplayFast.packedGroup 6 0x3c2c0c583278e5a3fda0fac57d185220c48e1872d0ff1070e997857d077e0fc446582c104e607d40e18569066610ec078818b0d690b0616982b9106107d61df827304aa070c35a843b0501051e00d801d0ef60dac1f888cb03660c7c9c38393028e0b6416982731cce0e3c1998445030633f400682551759051e1f888cb089e06a40d1800f07e2232c225835506ea0cd422781a30352064408181f528e615f4033825f072e0b040a381f1064e1a64416872d0e8605bc14586c3219a13a411841f58106486415c8333072e051cae7410386ea0fc446582d1001a1f642a7855b1d6a0864357874306661724081828a83ab476c145401d86d6214400e41278c26188477081f480eb1554305401d803a006c093807506d619e446583090ef6431c17280b703aa184c310932f00ce0b640fa872d0e8a05bc1ba81f90bea44620fac8cb1d6a20d40e5953683ab0c248638075026205dc00e801b024e0dac0a5831f0cf21dec0ea83d303ea0e2434781b28833050431e860e8713232c0d582850712003431e86e10d6a15f49974389848a0a2c0d588cb05a64e742be8965185255ac2f1871302de3a4c11842858aee18c435a41f580ea04c40bb830903aa0fb41f583d3218e007400d812706d619e4465831f06be1dec1ce83b91396235c29e81f503564ec4117c6e1001907d646581f5001a0e240d1830b089907d609882d308960c2c88782f883ab007403a813102ee052c18f84091b6502de86388cb0612137419d874505b606cc75a81cb129900761b583090cf6139403a8131063e05dc20486cd218e0b941ae887d06be1e143c1842d003a373c7dd9145016e25ca0e4c285059a106209fd3b1001901d6184801b063e1dec1b58679039205dc09f837503aa232c37880750352068c7fb816f03f233644dd871f09160a2c2bf883501f60b64b4a419981660a2a03ac01b0d0219c40ea841d063e1e0c1af87851082243433c8309024e0dac0e48177081204fc1ba89cb0de21dec0a580751fee05a40cc888303ea0a2c1178231206e13ec0d981ef0c2d1c8e09e818e89f70fd446596410bc615f435980e70c6508be2c5864b0b9a228c24883eb11ad07d60ea801b0cf20c7c18481270b160dac3c2861b039205dc09f83750ce20d7c378877b00ea3fdc0b486ed12fe245447388cb0f021dfc44184bd0afe1d1c394883505861c8c0d9803f2cde08bc31d81f509f617fa391c61b264a29f4297cd0f046101d618f830902ee0dd437888cb02de14bc0fc932f276233644dd871f05161d1c0e887f90ab62cf4b3785c90bbe06cc118864b00e914be2be831f02de232c1ba8177106a20ac169924b001a156c2ac852f01f65a8c14547018afe3642379c3db0b3519c61b5813f063e1e041848851264a1374172824187723eca0a5c6790036232c1b5831f06be1dec3d780070e5a3fdc416882b02d20b642be87c500ce052c4e541d5839210240bb831f11060d7c1ae824103aa094e6ad89ca83ab1f1c2f8413f839205dc1b5858b06120c7c0ea876110a204fc86341d583aa08c433c836b0e8a07242048177024e006c129910f188a00340fd83898e8a232c16d81a318523bd2129c67906d61d140e4812700361dec12088cb05b6107c61488df265e4ec412981a90ce10906204817703f710dc75541d58cf20dac0e48177063e006c32581d502ee192c204861b110621448638d0f0366228c1e9894d086d075630d858b063e220c3b185fe839319e4093856b0035049e184801b063e1dec79984b303aa19e41b58127039205bc36181310b1637ca093c31f0f061e142598b811e660c241af817708120f940fd840902ee0dac33c81d509662e04799830900360c7c09386f310961d9c3bd872d1fee05a41af83e507120e0c0a6824113951bce0938409063e12cc7998e0d02dd1b663a286d888c346342be9640824f006c184817708120dac33c81d509661dec2308126873f28240d941278b1208c431788cb024e13bc30786130c42019c1cf82d90b8e16fc63485e30d3a2f14b8281cc824f0c245c083e5024e185a230cb8107ca118236cc6f106e919d619d81b288c31624118862f0d9a214499293e9024e13bc1cf83d58b7e171c2f180c71b7e06ca1cfc461205d049e5c0812728c507ee2c58fbb10961b2c3b3892d0711075633c867b09ca431c1848b8106ba0f5400d831f06d61b3435688bf03aa11043eb867483ab1e14366839f06120f541af907903e214640b7846903f6364c05b81d517851ab61ae830902ee44ec0ff41d583aa244c4bf46a9a1a205ba33fd14b170117d61e9844f089606ac18542539196009c3a282db14c2011c46f82bd04a5072639685f48037006c33c41b59f32431a043cddf0461006e00d81770de60c7c04381b50262055442881c908b310b46be41c98262162c0b786c3110607a41bf884a836b006c0bb81310de605541b993250cf21864396880311821cba00dc6f300364c92084c373090a175c1ac87230515006e33c81b50de60554396831f010e042422c8b810cfe31141b9801b0b1606dc0e481cb08ce0504320844389de183c295844288cf0034304838d0e0106de2fe86d91905006e0aa872d0cfe31143bd83730dae07243c287830396188ca6985990b3606cc2328723067e0a2c0db8467003519fe44b887d046213541d9858911321d84425445986e6) (ReplayFast.packedGroup 6 0x6c3bd825f10a21bac1e58db501d205dc146807f080a0b740648ce90d2e3bcc11881030281032622e850f0e0e120419984d101910b76396802523c64ffc287882e851b1cb46bd91e325b231644a4425f86d60074149825f1af609de012929910a2149a12fc01d00ae0dac149807f0382214412f41038c36040a12fc08107960f440f9928c84a71cb46bd802523c64b6462c94c3095a4d220ebc00d1af640aa0e6c08301021f64396932d23c6466441784ad05ba0a3464286ea837b06f473c89ba8323343c0d940238b4605dc1ae84bb1d56008c1ef88fe8167162c361887d109602cc2cc81bd19b213044dd4103863e220c02b810306b9059603280610c65040e42b835f0c9636041da89cb055617c2058c0b106d503ee14583db1a0d03c6257846281df193c32888d704a502c602b8615063e3604366835d07624c9203bc72d13c9015e058801b11960074078807700ae1ad40188577218e3d1c226833506ae075a02bc0f10ef6006c465807706d61b34058801d034606ac0d9807517020c9c02b83fd07f210d446f874502ca4c9202bc6cd264a06ac0d981a911960e9c07786af04be0e2402b40ef835606cc0d48191119615fc2be828b00ce07bc16c8e1f06e901de30a80f10162006c465801d0ef60dac07782770e5a3fdc7a381a32cc211341ab834d0366431c29781a30e5a232c03b80ed1906105464281050dd503be1b580f10162006c465801d0ef603ec14581030ada073421d883511be1a94077443b85b60b64782844520e206cc1ed843a839b1b343a28f0520e206cc1ed81cd05b211144a29324839b1d141ba828b1e0a41c40d9803b07b6232c30b80b5068e05945c083f117a6113a0b2c3a704bd040e18f816f0d8608c42e6816502061d141ba89fd119622d40e681771d7a1116309862100cd0596465857d0aee1a947a3844f05b2206c03388b50c423af40bb410382de08c418f86c3119620d441582db0f5e1d541ba40fb86d602c400d88cb003a1dec2bf874303a259bc41a82d3020608c41c380fb0ada1fe207dc77b083e15fc30a8559288a03ea081c743119615fc41a82d3083e59bc02281d10ada177c25c40f18162006c465801d0ef603c4081836b02ca15fc3a185df106a10fc35b416582ca0e241ce8f0520e206cc22283bf078e2e0412f90c6888b05941c48f0520e20f6c0d980670c2610ee42883a3928a431a1c4c4c306aa1d1420f8147008e3a940334103803a03c4058801b11961dec1b58389020601dc4f283fb034603b477286b517961054641857d020a417a081c38901e202c400d88cb003a1dec2b683a30206130c1aa82db0853107c023878911bd0e8e1fc842911bd005e00b800c82070dac078801d1f1201d4081438986d61b34078839d003600743a2874306ea3c1483881b300ea2e04824932484bf41241ba4103970206cc1ba839d2092185a078c0b100361dec078857704be040c1b5425f8ef6006c05880f10102097c00e866d02ee08c40b2827702de001c1d1838906d50e8e2bb88cb1d6a20ac16d82d90ab2019c30985350c9603ec1cbc9bf05150e263a2874306ea0b063aa828a84ef006c2bb88cb0ef61f64415872d06d5097e18f84cb0d860c9c0b741f5834635ea078c01d003615b4078867b218d040e46586b5084210fc6c840f182ee08c4058801d003603c45c0932f020606ccaeb8074820715f446581ed0356316c0b786b50516211c30940f185ee08c41ce801d1e8e02c400d88cb0ef60df4173836b01e206cc0d583571c4246fc16c800d079e0384750818e81e33154823874506e902c61b5801b11961fec00e8681063e02c439687450e8605bc1ba828b01e201fc1fc82d3159e06cc081813104ee17e411841038036007405887430e5a05bc07883f905a62b3c1ed80b10e261cb40b78177063e0e8c00e80b10e861cb40b7874506ea03c4081801b0c5e0fe41698acf036608cc863834703ea18546fb41f5a18e075e0d98075029745a45c0410382ee052c145831f0d861d5411840f1851618ec00d8255137e08c2058c01b1196007418f877b01e205bc0ea8f4701621ebc3df821d02ee0b4c33e40b1803a1dec00d88cb03aa3d1c18f80f102de1e0c3c283190c760d7c081800d05a62b3c41a882d036615fc01886910d321f7c14590c700ea4f7c8df844f02ee10045c08375066a0e7438f866f114623b40588d9283ab15dc2ad882a820705bc465808100fe19a431e8665249605dc11881d105163af42ed84a681e33fdc52e807f030e062c5e58415218e497c7798ed9066a14c45c040758036232c00e877b07e20dac07881030dc24e1c1c9813b03aa019c16c825f05a200342ad807483ab0fc408183930dc2232c2be82c1001a18c40e1c5030c15040e07483f111964cbc2be81c3073605040eb8cfd0c5e040c30581d50a0600320ebc57d11960cb41998439087607540fa86b4828f232c0eb40f18ef600741b5801b028e03a446580f11baa1d1416d85c311bd03c6997857d10a2431c46581b301e2040c0ea82550d5e17244a241d585a60af44184103a65e15f41f888cb05020ccc21d89650b721ad2078d32f0afa03a40bb88cb036608c42c8864b01e20b4cab58c2902de1d0c0ea40f190a2431c0d98375068e4cbc2be80e911960e2435a8191034610ec21f810301e2306a1c4d32f07e2232c0fa84391836)) (q (ReplayFast.packedGroup 6 0x19a224c2550d3d10ee032804e886b2264682868488630c2433a90c680c3018415643f98cc237421e8c4730da50f2e1b982fb863246a2069d58d1701012e06a80d30095074e18c82e906be0ec430e861f214a223441c82fb0db6074c36a80d31205074e42083cb0f7a1eec0e988e8879739dc262906887630c64445433b85160ba41b984d51ef21594507433785d24f140aa42b3897a0d7c2c4858f0b1a08c4016833702dd0a6e499845b0b69035e09d8ca102ce02ec28980208143010c7538ec901ae028425185048437037c7f4404f8bce010c1938333024a003402781611a150186030830909ba139419a90c706760a6c0bb821b0f4e06cc3bd83b1034a0b6c3bd8297ab0e112210dc29b0612431c19d81b300c21dec26e84e5066a0fe415b821b033e06940068fe7059e0c6444683a5073a072c225421b85360fe415b837306320ba420481770612431c030877b09ba139419a8297059e00341e58229089a0f441f28b8107824cbc7f3852d063e33ec10d863b05650f461b99177113a0c7c31d863f07a23f9a14bc3730632114c22891d1052e0f4c0e5889d079e18ec31f81570c1d0fe614d831905d210240bb8309218e0cec0d9806109ba139419a81ab07f20034167843508920f4c2184435853605dc3bd95868863226c3d787b51f7e05ba1fcc29b02ee1decac384e509ba0c2403090c7067606cc14d817708120ba41e581ab066a20741fc8fe700ce0c7c4ab85331f4e33ec5c0863b0dc21ac467285e304610fe627283350612431c19d81b303561374030829b02ee102418c83cb00fe0fe42f1825506664b5411c440d8dc22e021fcc23107f20f945b38b8087f322745f3863b0c420f4609a860e87971dec1d8c1cb071327ec5c0433381c60c9e2f38ec885371394030901509ba0cd414d82db0f422304665429b89ca018480a81310612431c19d81b30ef6137419a829b05190c1e3f68fbe853706ac461845104520b3c00691352a721ad4299858280c31dec18484dd09ca0a6c0308131218e0cec0d9831905d6199c0d588c3060e186c19388b307ee35b45c043278cce1f9c2a789570d690c1e16a82972ce10bae146813080c305dc90480608587010c041802d094a179c11f84f50586157c40242bd92d205ba159c3d30452182a032c0430e9615cc2f68ea71e963a0a030c37300c205dc14d8fe7139a0c642728309218e0cec0d981ab0812137419a82b300ca0b5415e889a85673f9c18f829b09ca0c24863833b036606ac174840902ee019c4ab856f0a5a4b1c35885e305d210241188d1d0c15018614d877b00c6018415987a885bb261c32686210c62144416e42b386e605dc8fe825285370c2426e84e5066a0b6c3a287a70f421e5c14d82b3218e0dcc19d85dd03650ace2048177063e13743a284e505b60c2418c8335218e0cec0d981a5057a0acc622868285bb13cc09d8b80857b0f4c1f28449265e2e02159c6810b010a6e3bd813111821f744198577051b397c1b9427791820b6c8f78eb5060d097e288877084a711140f1c51103a318c430541bd8d62160c2a482eb0ee906662f190068307142c305407b824601ec359404f9282013a077c4e10ea20b6c15e823f0fb20292064c75105b6020c2ba8fe1047d02ce09d802081631c741ba4025863e0ba426a8cfa8047072c1ca401b803619e200bd455002d00762e38333042a095200dc01d003600940c181e3004622fc0644023804a05dc003801b003a015c2008183063e078c0b786810166008c18f801d00ae0d74058802502de0dac3bd801b0632060c0f184c3036605dc20080b30a7a1b3418f86c30bde1c4c3058dd70dd6071c5099324816705dc3c2831901de162c26181b30d860d7c42580b3059216fc0de800d094a0662059c61b06be17242ef80b3051503be0bb835d06320d7c14d80ef03a1078e0b7831f0c76198c0e8cce102ed060e00d801d004a060c0e88177117e10c489a41d182de18ec670831e8307009418f801b00ae0d740c188bf02de08c40bb913b02ee0f841ef831906be07044e58ff911ad070618c8d5a830700943bd801b003a015c058836b03062e040e080c902ed07061bf835d035f001c6cb418386fe08c40b780e902ee001c0c187c3063e183c09d860b05161254a768d530e261c7c375837503c6076c03385070205060e0bb80070afe1d0c0e886b50d5e20d492585ed056659ac00685550f8613ca081c0c30c1d032645881af0fba1032012c77b0036007402b836b0e5a040c012818310a2078c064807f038202041ba90c706f2071c2438b9d1701060e081877b0036007402b836b0e5a009403f81c101920d7413b87d702ee1ebc04086cd264a121c5c083d71b2e13341d9863b09865d3c0d940259af6009496c800d0aee45c4417410386d61cb402b801d0ef61bac0818077051a0194129410386d61dec02b8851085a1cb4375801d06ba006c0408dd703064ee494c91e3080e05dc109850f020620bc5c082c31c39060e1b58851218e032400e805706ba006c3d787d704be1c1c16e8b81080a0e540c1833285bb05dc1eb8d97099a0ecc31d80ed09860cbc0d9833522d1097e02b87d702ee1ebc3bd836b0e5a1bac0408dd700fe00741ae801b0e1e33a40818b811b2e0ecc0768d16820701fc06480b1003a3a7420286970c16040c11840c986d61cb40588057003a) (q (ReplayFast.packedGroup 6 0x17746bd85210cca461a044c1770612001c044809881df11cc6f1408982ee001c0b7806909ca015c18f840900d60a2c03083090112055490380b706e5022643e87171c0a0c4c44d406b89ba1394034806108620cd412b80a501de138403583732d6e23040bb877300f7015c903404f8ea2159c03381a5009d01a6863806108621374272833500d20c640a281770262186c03d8373011205847f9888b1702006c9478773022a1dc20b0c19f0665022619a84e509ba10c4034814502ee01ec098861b0632431c1ac82b3188101ee0988043035617b44618ea7011201ec8fb81630c6619a42bc8d70811317b40d58ea7057a02220a2c43109ba01a40b08145099605544e6801b08220c6418490c705ca0a8c4254161828a273400d831f05d2104421884dd00d20c24272833519f61d2c2b3841100860a1c11884d51a3a06ac2f6853901423a9c8fb806702de5ba40b0864d08190a1e901837303560a1a15ec16305190a1e161804e828b0a1c0a2862305fa0dca0a2c2870c2a051431d88970862137403484e507fe00b411884d50c963ac49f6860e850f0ba4143911d02a90a1e0a2841100d2018421884dd09ca0cd4143802d01421352143c74b0ace0ba444b83190086431c19a816f0f6a324c5c0889b07a60af41b982b709aa18fc2f382c7034a0a1c0338d510a16582a163c44d07820a3215ec74b0ace010c0d585ed0a721414033898700ca013c118414585d2104418c8069086213740a2802d0579051644b843109ba01a4021830909ca0cd416381ab0bda3ac48fb818903160bac30a95390d6215e417e83ff0e7e051440e80670c36362c06b8b8085fb01a4218841105d2018418484dd09ca0cd4050816f0c3619342828b8085d701a421882c709ba0cd427282e908220c64612878702aa028415e42c786e608c418c90c706b21624311859b05670bf444742a385660ba2146c5e7008649e4193425d987e2e02117c2671ec6072c3038fac83fb13644b787e3026f072c11740d38a22072a04ccdbb170101a606982e909ca01a40aa878701322adc175409985d201a40aa80d301321394098828b063e04dc9e28372826f0fdc0ca909d0e7a05ba034c0d3013213941fb828b05d2018421884dd026e05bc38d8069063e385436187b106e62cbc84e823080d3149c03441d383a604c2034c13105160ba4034823103fa0c141b941fd827a0fdc4618dc8827b09b45a94069827a263c0349138827b0fdc84e813122aa22dc9ae928f0b0e067c07185a90266019ca9791e9027a11f40e9c6110a7504de27280d301320fdc03084dd060e1ccc0e9801b0fc204dc72b898f0011074e069813109ca0654146409981a6139404c8199a18e2e041d38131074a2d7456483728133431c5c080d302620c6414582e906120d7c030844102de1c6c241801b0f1a1e3c3bf809903321ebc3b9825b297d06665c083a705ca3944a5f946304ba0a8c18983e311f6411447441299ca21be437b81fd0925026638d812b025204b4420885f0132394400086c5091e1bda069c2e90612431c030843109ba13940bb84a7058e1ebc4e687b502de14bc0cc815503a6178c1fc80d30713178c4b7844883a70a2c17487870462074c26c83888a67178c22441998e660662297c713053206663b894ed0dd6076c645819900110b1e204817706320a2c174806106121374163852f0e261c6c14c816f11360c641f28b811806185430d860b0c1e53b40a086eb03b621bc081452f858e129c18c82e9218e14cc831840902ee10c4272831906be018418484dd066a29146dd8b810c561524297854f8c5a21022a4c62b06be088420e85490c3e1ffc282801a8a9323744034533881205dc1748309218e05543c387ff0f0e0c64145835f0ac212fc44683b9108214be522889911f2226a25fc31920c50b1e253831905160ba416384bf1ac2055225fc17705d212fc3fe8c24897f0ba40bb84090a660c24863843109ca018426e83350a0e14bc25f83131d5512fe2c584bf0df914be0b787330a5d141e28382e88a67431c6498b810862139403084dd066a141428342c78612431c0bb843109ca129c204831905160ba403084dd066a0b1c389871b0532141c297c16f19262e0418c85050a6614bc44c453383b6092610382488333178c12a81988a5f18ec32582310bc606660cc9630858f324c5c08221083a222c00d878702aa141452288990ca2193c163452785aa0efc13394648a0b06ac26281cb0a0a0efc40e450583561114266850b265e035c03344cdab4e003431e860a898b144431b8252858f222c3c7807112420b1c403406f80de195a253c40902ee0c641748309218e10c42728373094e13143238645099a291447444cda18e0dcc18c82e906be1414314862709991416863837306320ba41af85048a0f360c18f450591161e343c78603108113ee4b784d90fc6072c006819f01c613a60a0818e89b325bc4fb87710a22144c28581cb001a134699785a4898b0ba414583730aca0c641af86030d12189c26284cda0c62102262c2e906e6130618c84c086031ef418044c1948a3a2c1808898894f0dcc301837305d203dc20e84a70c8e191447584b98f7a0fac75544a786e60c6417480f7083a12065228e8b11321eec475425f8fc6097a064c73909b102860d585ed0141029605280810191116e3b88bdf0a16) (ReplayFast.packedGroup 6 0x15c616d800b11960d5422880990412486412a92368adf0b9c3494569863234922b3c3191a5515860728fe502e1018609d8e9b00c1157e31785df0afe5704358860f119659aa2a4c1ab237e05c22a3c5df0afe570435c869b04a90a4618c9340844f22fc3eb80390e6e17b42bf8227106620ac89a8291190e1aba29fc62f0b8114ee3058513020503c628980f08a5f18bc15244938782124a294c8cb0f9e1cdc2bf8e371f1e2a8c1698067088a06a4812828505f913fe46582db06aa114427f45218282147e20c90bf088914760149068855f0d5c71082af065514563f2959089d3072c00681a3089913964418c0689c70c7c0b786c31729102e2e484850dce2c7c072835708163e2226ed10d036512d61b984d52499129e26583d187a20552228c1a307f61142249c1cb089d105e2ef841686072204181448f86c6069405f812488cb112439f84a90c821da2028cfcb0d0a1a1c29f805111d511567a38016845f08bc288863684e309c4154cf4712a509c650b90f305521daa0b0c0e508aa05847f2827088ab179c58f42ed8152158a175c6bd05d502764408f9f0b7a3dd417683e5013911269418ea908da374c7f784338a2613ba175c1b505d510c60a0800c837323840dc9184882f0b2432d40a186da0282208cdd3103100763868aed0039103626d93a30531054643f8311083a192c2f58be705560f4c4958cb502a10fe6294851487c7455c14543d5962a443c5a143af83e24a621d2d26d05150e2e39b8a7c8713147c219433d8af211fc18b433386ba0d141bc81b309ce0dd2126c17904990c9e31785be862b0c5419387e504a90c9e18a8aed17f50c56254902b06290c9639f8b60857b08c42c4838705790c5e285853a862b09541524313a06a431a183c3f90711066e20181f30fc612c40cd8ec0860b04ec03342fd8c7a0032175c00d0282183a163d367177606240b942c3864a1f3215ecd9b03650ae699380a321750ace381831e8563142c010806180c2050488342a999ce27a20e8c50d03a10a4e2f98374849f076410289ef065e093c0c482b1082d09de19e835c84e705e45a6426f842615a2128c309112e10249688b80847f381c145422380362db2101cb6d051506d6288860a82bb006c18f828b16da05520a2c5771e762e3c137815d0782154c86086b4826f004c79d8b8f00c61452096c01301064694139412b8e6212a477b4129836a06ca08ad20706e502963098445231a0b643cd894b08a5026612782510ea2011a044ce1b0fea0ae48a7406b877a07f2034c96f026d018609d82971e76030a008c4e509ba10c4030806905b60044118806b026205dc044837301323de4052875109c208fc0b7820305de485418f40b787ca312204cc01101121354035813102ee0e0426e84e500d20b6c0308431013202943a884e1047e080c18c889905de001a04cc01101121354035813102ee0e04962808900d604c40bb806909ca026418f887d00ae33cc1b9409980d2018426e84e501320224035813109ca01a4145801109aa05dc1c0823100c210c418484dd092a0454389874502aa151c2d9409982de2a6c3b8408980d60044118806900c210c426e84e5066a107c08e828b0112185422282930b9a3404232916108e50226272806909ba10c4035813100c2107c14588cb0d0205dc008838104621fec07b8309044202245178dfb14c205bc3898155092a308435d82a9062e17542e682230caa16ca044c4e500d20cd426e8431023a06ac0358131129a0224997950706320f4c0bb801107021ebc15f88a3001a18ec0c2860e8113232c30993e9050a072a035c01107021374272806905b60c2486382e500c210c443c806b02ee02245c08099016e04a4052875109c208fc0b782030d860bbc18f412984623de418a40b780d2018421884dd09ca0cd408e894d016e0e2c0e590f30995026618490c705ca00441c0808790f2021a044c0110462139426e843100c20c2486382e500d20e0443c806b02ee192c6c5406b85b600e446084e304ee1d1426580868023139403481e900d61374272806905b60c2486382e500c210c419a81770812022418c809902de051408e894d073a0f4c0088155054651cc2be8577265e04a414b862f096a0f52094c28b0e2e1aec8638b8107a6168c17280f7025a431c5c085d506be0ebc28e812b04b604a43ba87cb0a2a238422a890510520364190412d825a2e8a151c5e3129a047416d91070fa6148433283f504721714b2093e90b2e280440982508023178c4a688cb0356026416d874514c243142ee91070a42095411c85c50cd6004425a4145866a139426e843100c201a40358089013205bc18c840902ee431c1af830906e6051408a874502aa025466b8603050e3a2c47490a510810a5e2898770850f0fac605411585b60454417414586e61ebc88387d31b76067c0718b81039605140c781410c7e12ea0a2c63b0975045616d901d022a018c2b88145170236ec3d78f38828b0b6c0e58f39220e205c3714115a03a406c40b877081330b6c39c809901933ea47ca8f6f019d0226204817700d2018421884dd09ca0cd4044809906e6045406481450f5e35ec3ed819301c60fd435e84e8828b0cd427284dd086201a4044811501921ce402b817705b640c40e582968193067c064411589ca01a402b848281331ce416d894d1bf6))))) (q (q (q (ReplayFast.packedGroup 6 0x184262955f03e6147c0064075806e0d74863808500460ab410f8662806f05bc0bb90c7010a008c1568127063e001c03a86c306ea00dc11882c106ea00dc1188589024e0c7c361857f0e8605ec0d9804501b20c2415784f1091605b2157c47f08f64cbcb25869b0276587c061416d87e205ec1c385b10dfe031c8cf40d985ca41b201bc127063e03640b6828b07b606cc38f80b5007604047c18cd9018e0c240f88036852b1c7c3618f830baa0932117c57f05c5087e3cb84c500c218bc30784ef0c421114289845b04ce441c9f8881882f7232cb3781ab048a18c431e844505960032093c797098a072c0bd91070832184c117844480eb051c3a28075265e18843d3812682db18bc46581ab2c82178c359857d0aee111499781cb11e102160bb80230d02431c0b78b8105ce065c14a82310b12021410f831e810b08c42c490c7055a05b414585cd02de12544df865509220212151c8cb0e8a0b6c1514085855a1e5c863816d0516232c173816f0d021fec1588eab0f5e1f2c530877106ea144438f8dff010a0c240d98f47055e176a158c8cb07ca012418483750e8a0b6c1aa82a388a200fa14ad0c717020e9c173816f055a0a5418f82b1054618bc46581ab0bc63e343598309088a37fc2de86d905b20dd40f8836d22a50a5631782ad218e2e040b683a705ce0ac415182ad0f2e232c0b785e31f1a0a5418442b18c5e0e9c17383e50612130c151cca503650a566ff83750e8a47bc1b682a2848f185408441f785ce0f946dd866f1d1a1a120cbc3a706ba159cba783d71b2e07dc21286450f96065a0b6c2e702de03640b6831f0d86117a10fc6c30c0d05b646587430afe1e5c01f8701034618f416c84450d690366465862f2b82036431087a6821318bc0f1860b1f46144c2e380ed2d2e03aa06cc8cb0c5e570438082d9088901d616d814711964cbc17c87a703520a14249403f8f2e1662011d0c706e600fc30c872f00460dcc0bb803f08120ecc20082ad00be184403d804f236a01d48fe403f80460ab41b990c7007e16341ae403f881210041d9807701da19042e384a90b823b640f34023a18e0dcc01f86190e5e00fc01182ad0212027c5c0804f01b1042601f837302ee0ab4011872d05b603643cb810905dd036602b868e80f718641c8403f86e6431c311872f06e605dc1568023007e027c5c0804f00f500fe1b982ad007e01ea009c141052a004c221404f8e5a1f3c58a879709b21dc44eb820f0dd62c841fc403f85b61cb43e78797019e00fc26c83d50dd6133c660403f8e5a1f3c1234023855a013c04f90c702ee0dcc311872f06e62e0401f807b17021e5c1b9862302de020c06c80230462160417f8cb081b3162c31f92c30f5e13e2011c06100460f04997845b0a161f542e240238046087a041c095083a0c4423e863f1aba0aac495816d0d0d00fe1b983590bb2175c24285cb0ae646d4184828b0e860dd40b7807b0c5202540fc841d0c461fec6ff805907d6235c45088e3123a241c01f80d920c2163c089839d010618fc96186ef0c0d020e158802380460b4c35e404fa18e05dc1b9804f23920d72027c373218e0ab4027808300f60b6c1b987450f2e04b418482e505de0ac426a858125860bfe1e987af02f50bbe31f862308690ac63cb821f073a4cbc17f82b1038e14d4375421f80c2008c650860d0d7a0bbc0e587d5130504b63cb82db06e6188c3a2812d09aa10d2041c3730c460e42027c2db06e61d142e483590bae1214145836d09c248f4021854d037e087c041804f08fe0d9223ec79707e201840bd839b0f5e1dbc2f392c282f70184b0e87730ee2116c14b826d0a220f042da412d8f2e149c1f8869102f63634879812d265d118e348817b1b1a4cbc28684ab08fa118a0bdc3f1236a05ea011c06109de144401142478f2e091a126d13b19c2093466c469f8c2a044a168c0830fa60b420ebc63d03ad1a6e1f883928d33581c8cb84408cc7006c33145e18bc2357227cc77109f217e2227c3f1236a4e1c1c98e4505be113a34bc20b0fca0fcc13691428d2756341744691a1ce170cb6d4319873a044a064c2db0e720322028c31900a10a1e18c82868d1f0c6490b448186321202128c31904a110d618c84348b030c642c045438632150a344c3191be508ae18c822a8d0b0c644cf45ef863217ba04ac319012917ae18c85ea8d070c644d7467d86322e1a155c3190555052618c81488cf70c647d04475863211d222fc31908bd19d618c94a482eb0c640ba4671863257d214fc319053d19be18c916282db0c640b6466d86322faa334c3191011198e18c8b348caf0c647dd464d86323fe2322c31917e118a618c8e8a8c4f0c64711461786323582303c3191095180e18c8c148bff0c645f245f9863217fa2fac31911450e0e18c83828be70c6444645f18632224a0cec7930339179e31d84ee8bbb01841ca918303961af428884ee8b8b1af427745999196441c415882d0aee166210dc21b0a7d0f7620c846c8167002405941ff87ba07fa2cdc7cf0b3516e6289877881931dec064836a8b6b169400645b391965a1412a459b8b361dca2d4c1a90925166e2bf87370f711666169800c8b2f15fc39b882a83ef0c640fb458d8c4618022c1c319261a0dca2bcd033046105ee0bd93868a9b12142a683588a93232c2a4457385ce0b945c091b50611) (ReplayFast.packedGroup 6 0xe9c1f285cd04f2090432b846f0bed015e1228615218e2e0402b8d6e81430ab40118013119601fc9528009006e1cb40508027129a0e741e980f314f62a4c5548bf703e2392408340f3929a0f4c39d407f80fe116400440e798322c741ad8e191c6102ee8c0835c80ff00dc15680130e5a002401188cb09fe01e403f81a307f603cc10b80bb01ea039c31990970afa14d435b833f0316105207ac1a31196259426381872c9503ce1568023002600dc465807900fe0fec27f80450e5a15fc07a80bb009e253c20a865d19fa4e1c721964a8177008c156801300f2021203fc72d1af64d4c96c91e3042e0034256855726961abc35b882b02be1e9a03cc4ff119606ac1ab91bf00f202040f640798e5a35ec006870b23c615dc10984ad105654cc3d380bb161500de1568013004600dc03c807f020a04841bb80f30295048608282ad0046004c01b807900fe04840a5c309218e0d7426f81b2824310147724105855a008c009803700f201fc0424079855a1cb46228d7b001a01dc1258e2b0c12409c972910f1d5a0e34782831d020a021409087a700f20e6a090c72d105e143c19f41058e5a4b942f180df0242170405d87a7043900de15680130012008c01b80ad00fe06cc1ed83a281ab03b420a872280ff01fc3968c450a6500de465872d188a35ec0068077049638ac304902725ca1c2c4d382d3221e489c2be8f050f4e332c4e7830b0bc6037c0a940138012431c0098a2306b9004e0b78177006e002401182ad002608c43258397018b186c11890c703221d0c2bf82310b22232c0b790c7048a59bc0d5821f01aa0fd40c38105063e492c36180c5105504161fa87430f2e587408286eb08fe11ec26840d5acde09143a182310b2205dc32588cb02de00fc2fd831f000e075436185f507a60316114835701aa0c22009c02302de05dc863803700120ab400980c5029306cc1ed8944818b004c1458573236a087c18483751bfe1c7c7c183d3063e03143cb955f00b904fe5118abc80cb1d0c2bf85ed045e0054021835b0ab214e484c8067034e0192079c0ed080a0cb206ac2e50c0d031633281a31196178c07196410d66063c2be81590c65004e05687431196004c06280d5008a095c067932f08725d0a06ac0130bbe1d0c2bf88cb09ea14e42528633001a0b4c2d440cf919659bc0d593b104a9031600985df1196051c16d800b0c6606a459e85a8806f008c34090c702ee05bc5c081971702431c0b78177006e002401180cf051603144238230818b068c46582e702de05dc33285310bc6590407180c50d6615f416d866b0c65033e0d188cb1702431c173816f010202b4118861b1a1e06cc122966f045e05940c5818d06ea111c1848357161611340b183ce815b068c465857f0cca177c35b403780120d7c863817717020b9c1d3803706ba0f5c81f85d11b2e446c8618c2b084609ec0a782a1107218746b94037855a008c00490c7015a0a2c173816f02ee211c1188531018a1d1401b40c586ea3c142239071061102ce00d85f0815b0b9c0b781770d021d0c0cb8037807e138a009c5df0afe232c86c86af035209543d382d30e01002601182ad006e1cb48638177001206dc09f80c5016608c41ae81b30c7a48c4184816d0025002686382ad006e008c004861509922e041d3807500ae17c2004c009010b06cc0a590c680130ab40118037218e0024042816917020b9c0bb868101ee0904056835d07ae45fc81f80f31b2d02b6156872d0436068431e8b81119602b421083090afa16f40f89299101e183c3058135030a53b44ec8066810b2e042978231019e185468781b3010a1322067c52f0c7a033c0d9974f06ba232c0d184c68013431c5c082ad006e1cb401180d50012185431087a71fee1322079cc2b0542242a004c0371af605dc156872d004603cc18492d9001a0ab43968c45001103ce1d785bc81ab35ec5c083a702ee1cb437686cd0ff6409c118935306120f948a58f750b7a06cc06a808506ba05243568645053a0b0a067c57f02ee02142f6835d07ae40fc615863b183902ce062872d1af6033c0598621088a1e9c0e6828f001902ce0678d7b016606dc39680098c620022067cd7b027e1cb42bf80cf088a1e8c16682d727fe16b407940cf8afe033c02280f50561033e7f193210c6207441038102818b04fc0db872d059618f40a080cf083213bc310907d29da1e9c37594811f520312067c1a1028218f4040872d0afe17b42c286590d621e9c3098445217e10140e480cf0a2e13ba165c72d1af60b2c0e6800d0166188422287a7051f0b3441686a3105d02ce6bd872d001a06dc00480b30e5a1e9c756821c839b04fc0db872d0aee18c40048621088a1e9c3d181cd03930a3c0e440098012182a165c57f0bda1614158c5ad056104fe09f82c187ea148209fc8cb0e5a35ec09f81a9058104fe465872d1af604fc160c7a7105620b42be8ee0827f232c31083c1050a04fa10fc8cb028e4cbc01341b78e5a18bc622821f036e0ac40a08419088618843e7879708b50ac639680f308cd087e3968c450c5e14bc887800d028210642778621088a53b43d38ec28437178c10d40ad86ae06ac4658285055102162bf88cb2cde091431e8621088a35ec056407591961cb45948b14806f008c1568085218e05dc0b7803706ba01d411885890a4a0c24331816d8f2e)) (q (ReplayFast.packedGroup 6 0x32e658823080270ab41b990c70c46032c0d98d73170203641848f990025036686383730c46002408983b70ace05dc174816f08020d7c33d884101b1032e1b9862302ee002417490c706be107407b856701ea0a2c2b28d3d0bae0ec4323878d0f1e032c34640f586be431c00482e902ee0dcc0b7840102c203ce184809301b318a425c809511d1035e1ab81ab183607b42f48281265e084c30981d12a65035615284a90cca1db2062c2351fae060205dc5df00b616fa059cbbd01d1027e31784c2812f0fdc84e4093897e19ec2b3884080df05e4494893f00de0fba046c41903c60032043c36d035614143cf8fe7088a0f0406b407586da06ac03a407f8caa0fa462440758e9610ec146404986aa499c07483fd0d22263c9ae401387e21a446c6860d0a1a12ac00986d0807f04f41fb8e4d131e22dc9ae928f033e038c8a385a5031e1aac7d185871866074c099863700cd008e182964a8013002400880230dda012401f90c706ba101c1bc83450f5e1f5c6bd87db06ea0dec0d9817702e2442c1d984050e41013e35390c68093008c3768009002200fc1ae8407218e0d0c1a287d71af60dd41bd81b302ee442c4f983d30766160201fc009004600449c28375218e0d1c0d98335055a1cb401f8b8103da4cec32e87d92a6612b48f1403f8012008c008938506ea431c1a381b3055a00fc00d89fa807f008c396800900224e143e78b15009e41343cb89d71f621bac4f1822d29d9008e0048011004604c401c90c7007e22fc024816f06ba15bc18f83450d8606cc9da806586fe021a024c03f004600242b68010807f00240088023007203a4098803f085a2d741b9403f8012004401188c1066a05f2011c00900220cd403a90c7004606cc1a3834506ea0d7416d88cb055a0a8c0a387450852232c3d38ccb03523d1c56b84528047008c118816f02ee431c03a84010012004419a80f7007e0de41ae8375055a0194024801b1da901262c4828b0b9a193424a83110f2e05d442385b102da031c5c08d970f5e1f2c197829712ea081404b403f804608c403a82ad00fe00fc0b7837505161c7c24a8177080201243f7831e809316242e684950012004419a807f119606ac8df8375218e1e5c7bd85b1108e18ec063812716162e0473680491d561ebc3b88511001a3d1c0c7403f8012004419a8075055a431c1228615011a2e041d380b30e8659bc92f803e811b01d41568023080203140bd408387e2268203fc8cb05b60024008894d004e06ac7a38ad70e8a0ab203ac023218e0dcc11880750366503c05a8cdc80eb01d403bc42d0b0501d601184d5046205bc1cb82ad00460dcc0b78177218e1004004801100ea027c5c083590566188c0414075897a107436680f706e605dc18887fb044213841a5835903e22494311891b0e56336418f812d1ae62e02036c3931de64cbc0a0849f0185017e76c9106804700240088023218e0ccc863800900220cd4465854903660d1c1ba82db08a20ab43a2814700be011c1ed87891d4a02d412a800d00ce31042bb84452049017e2bf85df083e016c2b886e90919008e0048011218e0ab401181b3068a0d7402f840b1289017e0048011218e06cc1a38375068a0d741b9805f1fe62e02011c2ad218e0024008802300da0d74026866280db0dcc8da812f1701008e0bb8401066a008c1ae804d000e3aac1e98f86804705dc20091b500da2e04011901080db03948da80931701017e1f8846280b712842528f471b19008e12c82db0e8a039435e85c71f0e3d1c2ac84ab0a9620bc3d38139067100261568009026200e486380230036017c3eb872d0a32478c02d838101d246645c08075117e32041fe840f064601b404684b680eb0e9c03b405b801201fc02d807480ff0ab402f80090fae478c39680df231e01d602f82ad00121cb4863813106e618643978c451416230403a405f8046002401c844101d2017c042407786e618642f8405f88820dfc086844106fe0b841ae803901d2006c134405b8ad60212011c0090072008c216801b0be5008e00490c7055a017c0118231061201fc0ca81310b2205bc02d81b30d52036414585a106e9016e0b78039063e01dc1458a1f00b60dd203fc2310262135403f87d723c6028624583591d0901fe0988039063e15bc0b786c3010d01e63eb81b080ef06ac460857f0bda0914b378dab23a2199c89a90152891016e02d894c80eb179480a898f26d5017e00490c7007204c4074801b1702015e1d380378c3617c2011c1e90011004e2508e9e80130ab4011800910760ecc2048401218e05dc03b80ed00260d742168d7d0e5a0d7c36687fb036e14fc10d8b810b9206cc1eb80b50ace27ec2ce801b0a4609fc3af87948027008c00483b308020ab420480770cca1cb402f807903460fec64180d5010900260048013006e04fc53d4037802601d4004401382ee00dc0048013218e06cc2db82308027015c03f8009006e162c00986ed00460ab410f804f218e08c4184831f05ca192c05085cd20d2124482986070d96012c74683eb0be9028617282310c96186c30386c90d9602842fa831b09ca1f1c02540a18d961b24118864b07da0fac05084fd0bf10286025829b11c1015e004808500ae05dc03ac0bb218d015e1568023002601d403f8009006e02840bb92a50b16015c863828b06ea2e041188309063e) (ReplayFast.packedGroup 6 0x240bb82e9218e0d7c00782ad00b201a403882310c9601cc184806f258501ce0bb800905d2347418f864b0b220df4863841d06220fc425d87af0f7a1eec9318be702a224ac2e68169265a0a2a038c059055a003c012800905d2431c038817706be01cc18485432586193c32880f480e70354036407182ee0024012800f055a016406a82e9218e0d7c036830900df0b943378093060101b630d858b018a06cc1ed8cac80d30164156800f001205dc1c28b8100d208c432587c3016e1ebc8cc830880d31ccc11a83091b7601cc2de4059801205dc17490c700b20c7c03782310cda01c40bb806d051601bc118800905d219b403f83750e4e003c1568059139a01a41be831f0cf2107467d865522ee24ac14f880080db01fc0378231004a003c156800902ee01644e6806905d2431c04e86550ca601b41848543010d01b639883f101ae01140368215071a546a036c2af07e21cc43db806d1d2a0cfa04ec00902ee016437d831e80ff01bc118800f055a00240bb8059139a01a418f82e9218e259c03f830880e333ec32a8070810f0d7c07a407f99f61954329807186be0412037c025001e0ab4004817700b22734034831f0cf21a0417490c70b4614bc145807106ea1c9c037854319f645dc1f6922911fd01be2d1837d0d020d7c20e8cfb22ee024c03740718c5e1ccc4b38071010240241078f0f018613ba038c733167e12bc2218141018600340ed859e80d300240bb8385170236ec6ea830880b30ab4007802500b2020c9978071098a01a2038c083265e1e7c7f384450241016602c8231055a003c004817705d20e145c0822100fe41d43368071114224644848dd5013a0c2202cc2ad001e0094340800902ee431c2d180cd070a2e0411a81f70611003e004817705d205bc0078231130e00241748177001e03cc5c0823102de0ffc0128059051602bc118828b05d2125438d87b500460dd4041812b1a120c22041c6130161008e17482310ce218ec0438083042e1114058802300ce0c240d482dd26ad02c63ce850b098a133202cd0c700120ba40bb800f01e608c40b783ff004a107402c831f0232041c058866d049904660b786c305ca117a083c0090cf212f411882e902de1ed434090c706be10741848427070e193415e8eab12560a7c402837107720edc1c44059a18e00241748177001e03cc5c082310b1205bc3da83ff004a0d7c09383750162041c095830905ca07e42a186890d8e016408c86fc82574cbc01182670d35041e3098106824f020c2228107265e019c090c13b23060232083c79d067903ce118835f01a701fc03ac66d02fd003e0bb800905d205bc1ff8025218e036403a8375001e0a2c0698107061246d40a440d386fa10740668295063d003e00482e902de01d4058837501b20df40bb87b507fe0094863841d01a6041c184800f0cf20c7c9618eab13c219449f1892a801f00240bb82e902de1ed425d863b0bbe0b242e085bf0a36105c250826d21ca03ac2438157001d034e1be800905d210740668679063e2784a7c824c819b043406680d30c6d033608683bf1d3101d606c837d0b4605dc00482e902de1ed41ff80250d02431c20e8075036604ac33c831f019a0a2c38d91fd13c24b0c755824d09720fb447f40cd8442168c0bb87b50d020d7c20e812101e60c241728567024e17cc1db80cd258623fc2a088dd0c560ec2095c1b3016a020c086858b0c361bcc079c1770f6a0d7c090830901e6193c32880f5024f0fac1b741218e961a441f8857b08f63632086c62f09d501d606c85a302ee0024174816f0f6a0ffc0128681218e158403a857306120a2c38d8107010e19e418f89e1028619bc47f92c2820f05dc1af80f30c9e1944082c4b901eb024c47440f38eee05da06cc17700120ba40b787b5218e0e145c08dbb06124b0c75583550c760f4c47b8d730906185430d86790197144c30540af9f3a0c7a041c79f0a4d00968638373004a20ec1d9840901062e048da94d30365020e7f98372804b004c1568009056e0dcc0bb82e9218e0d7c0578385019608c426a80251962020c18480930981020e1f886230012431c3d78c2f05be06441ab933b1db2020c3ce89e681970024057838506e6004c156817705d2032c060839d01b20dcc31180f3051639ac1d8877b03f903ce813812b04860fd472640cb801202bc1c282b706e603041ce844e8183188c08940af86e6188c00982ad001205dc17490c7083a030411884d506b202bc18487150ace120434340c180260ab439983730c46002415b817705d208d418480c11b762e040658113073a03cc14581e71cd63c9c25881cb07260e541c6843081e7431c00481770e660dcc8139283174a082c07987f5170a064c040820f09a62584ae784ee81e706cc2368f990c821122065c00902ee36ec5c082e9005a0a2c73580cb01b319e490340cb86da1a5c17586bd09f63acc11440c18e660dcc00482e90f5e27348138da11f7e0304972828b26ca39ac7f786410c86134c30784ef0672142c31c40afa1ee4662009c373001205dc174816f0f6a032c004840100260e140bb82e902de1ed415b837301b2188c07983110616044c1b7839d07a611342258e45015d03ce1b98623056e0c2418c844e81b300242008013070a0ba40b7817706e6431c1af91b501e5004e0bb800905d205bc3da83730026))) (q (q (ReplayFast.packedGroup 6 0x17040c780a70c1e0444350815a810b00148c68363061e02f405f89bc810700141a6807b04be0aa2016c02d08c901fe002834f064901ee002834d04be3d1c2ca823328aa005c67e8213001a00cc0c5843280ef00142bf85ed10a20d9c02190bd09ee14dc3d54073800a15fc39b85ed06ce010c00a93d103ca128c03980bd141901ce6bd9343001901c639b904d042600bc7d484a3006601c431e86430b36183c05381631d3501c6002820d069e197a037c7371af63fdc71b90d705a60b64033800d0a6e313a036c8cb034618f42634069800a002c0fa968080cb449c3b44059800a1cdc1a6865d1f5216b401784a30066165202bc6150455014e1d585f0809f00140d583630bc6048a024c0810c62346c279403f800a232c1a680630352188477882851e8d00ee4288004806f18b41d581128053001431788cb03560d8c2f180a50d6500460028013069a0042012c09f004a157c3108e9a804b177c16483270a7e441c25284a12aa603aa011c0050062232c1a68451003b1dec1b591071061004e00285df059259fc1934011814a0422007c5110ab9002617b8005800a431c00e837906ea0044007835d068a06cc00482e900462e440094023a18e001400e837906ea0044007835d068a06cc4f9817700460ab200ec01d02ee04c40028458803b00141ae801d112e00241d982e9218e08c41af86830cda19f407a4023801e08c444b83b30e6630643d780231702039c1c385890051008e0028694803b00141ae90c7001e1bb40128009000a007438982e906ba431c007803700460dd4393828b1fae06cc4ed8a7d06e500de007800908190076002835d218e003c376801d004b0c2415686cd03fd007600482e9000a10b41ae90c7055a008c1ba8037058a00945c0917f07a60072012c00905d20014189835c8047003c4f98025010900766be8005001e0dd400482e906ba431c01181b306ee276c00b83730962097c36e801c806f001400489cd06a500a68cc820d163a38642458bee804b466458e8e191dc9008e08b86e508061af2007c00506ba003c8638a230261004e3028154801f0024002840105d205bc0bb87b503f6008c863800500260ccc007401382ee00240b783ff000a431c00786810802065c5c08013004700141ae816f00120ba40bb82310f6a431c1af8401012619f44c5866d11d1004e002842d06ba431c00485f30c02288c33c86150c5e032c317810d05d6040c7ed81df1e7d003e03b80058012003c0088013000a008c65b83750b9e013a011c005001e00441568023009e37541ba4023855a008c11883b300120014009800f002237541c2807301ad008e0028013001e004415680c5046a00da002c013001e0044863816f004604c45de831f0ade1b0c032800f0022004c0028023855a05bc009800f00120ba40bb8401004a06cc0278375007608c41c3803f0516261c0148b81004602ba014c71b0c9a1ed459786c50d8e351c83a8028807f00940098401001e013c1ba803b070e08c40b7800905d205dc3da82ad00220c4401f8b81020e049c32584ba807f05bc11885890c9a0d7c2f5817e8077003c012804f06ea06cc0b7800905d205dc3da8401055a004c0088335218e00ec01f83f10d2223dc33084ab07b616fc05a8c410956198406681d10a1a18d4a8c403f8802036201dc00f0022004c25d863b01750096200800902ee0ab40b78013001e004417481ab004a08c401d8385130e17a41ce932f010619e473a403b80120ba407b800f00220c44863835f083a08841a58093124500960048013001e00442b0803a8027003c008800900260ab4012803f00a63754024803680a70cec09840498026009401f82ad001e0044398804901d2269476c8cc8809300240128199002500fe007810b002100ee8da8384806f013c1ba401386e6002417490c7002604c430c80370d9a00ec1bf80528077003c008801305c20dcc0948130806f0dcc009813100120cda007c00f006e0654007813100120dcc0248037055a003c09883730c32002417487e1007e00ec0dd863b1a7a0a2c398902713460e0421580db030e10f201fc00f006e1f84156813106e6186400482e9007606ec31d8d3d05161cc48138709014208c201bc00f006e0dfc2208005001e04c40048373007e012633c8e5e807f0dcc007803708820ff41bf869905c20304042839d0092393404d930326ba08649c5800c806f05bc0078131218e00fc02b82310b2200dc059830905ca01648ac831e806f003c0988009218e2e041d380590cf200da02cc00f156e00fa02bc1310012431c04b8aa5170219e402b403f855a1b34007813100120ba486383730c32016401f8053846244fc1ac84d50462162c1b9861906be40ccb338d790f1a1e3c029892f08ae11da02cc0090a0d00fe007813106e604a4004803b001e04c41b982ad06d2135c01f403b801e04c403d8372801f431c0048177004a003c1d984090802016411a80c506ea06cc03480b500da19e42f9839d23fa0fc40d9852f0c5e0a2c1ed93870076050408080c7050501b6066831500d901a60078401004a0ecc2048059018a06cc11a83750d02002417490c706be10745c08567016a35cc241861b0c561e3c297884105160f6c486803b02d607ba02cc00f0802102400482e9218e05543c380591702259c1ba84db1bb501663498154801f) (ReplayFast.packedGroup 6 0x3e0b7815502ee003c008806b063e004c1848021259a0dd2010c06b000e0c7c09388cb02aa05bc08e82db0292009c0b8958b0352072c0738021046243ec1458751083e319c15c860b0c26055a010c16f02aa146c14584732e75004e0358127119604cc1c74011801e05bc0aa86bb02ee2e0400883090966004c1ba802104621624344402182de055438c803707ca00a41cf4013802212cc0b781550d76117c009801b0022003c0b781550d760084077828a804318bc465800b2b82184c06d4013802212cc007816f02aa1aec22f88cb023a029406c862f0202032c3078513082100461af8b81001e05bc0aa86bb02ee100409980e900220c7c00d800700420dd438c801304620e1c2c480f50caa194c66c9295106e0bd422f401382aa004c1014021826603a40aa82db00c208c487d809905161c4c20f8095019a14b405b8fe519fa008205bc8cb02660b6c22880e901ce03540064095883e002c465813305b611440748031007e184c11491d102ae2e240a491eb18fa1a842764061826603a40d981550026035c1454011826603a4018803f1196029474d801100da03dc16d804880b73e0c184400f82ee0dcc00786230456018404e812d028a08c201bcf83063d003e0b7817708022e04007830906e60f9474480951d561f2c46b815519ae0d7c0aa80372d3a20e2007c35f17020dcc0b781550d7605dc20083110c46003c1ba900b00b608c41ac84d50b12181c3268e8905560bd4179846b0c4a03fa02dc00f06e6188c115813300b602dc7a387d502da40a415a85b913f1003e0aa816f001e0a2c703836b018a12d411840c58b8602dc02dc7d30189003e1b986230802000c2a681b3001e08c426a80f8801f016c2e186bd016e15d4007822a82531a0c3e24105827a0e541c9813b2ce901ae082812902f500f60b5806b011a425c222803d039504d6465816b024e047409a417b80c21424082414587a6180a09bc145026d05e608f824882071ce43178101083221bc6bd8da1020505d609980a68283050439b932104ea58cc25180c2826b04d416d84e903523a6c168416b87e609b40b54005891e0012044c089000901ae0358004814b02940024009801219da07ec0fd000905c60d680048117022c002416d84660012018c031000901f603e800482d7453c0024169885e00120b3c86b0009058e1ec800482c35244002415f9de200120adc595000902ae0558004817b02f40024159973e0012001c0030009055e2b1800482a71924002415196fa00120a7d0bd0009052e00483ba82935a040024147977600120a1d18d000904fe9b38004827b479c0024139878a001209ac943000904ce1a68004825f0f2400240bf817e0012096cb3b000904ae187800482530f0c0024127877a0012091c3c7000904860f08004823f0764002411d86c2001208cc34f0009045e1a8800482230d8c002410d861a0012082c445020a0012085c77b0b360daa082c061020904260028737005e101486a41078e72086a082c021011a142c4ea41018c5e182a078c36b0d1d027600283bd0bb9024e0498004813700142f1809d064e111425881dd042214ca03bc253007b1f8c28889e2806b18bc0028003006a184c0c14035800a4634244803501e200f404d816302b2595c19c4073800a1ce4b5880731d3601da075c00511960b6c39c8003129a04748c6857d1cfa5d0c6bd818d0841039600280bd2582047a060c6310181024e7c382bb12f6385c0728bd7012502c636780048103001402c806f01020fec2ca8ef1006611e4251896a814f001422a87d90962198467580b1014e03ac2808ef081ef441c74d8830813348ec0f88d7f013103d62d7923b0dbe17d2079c005231a3bc43198f47017e43cc50b830e815f001416982d901ce111405794c90841012600280e9007e232c16982d901ce111403384c700da10fc006850309e6012405189ea81d3001401888cb035646fc07386b50c2611148c682d910d5039e31882fc81b700148c6905d2d02541c15f86f4819b001401f905d019a18c47a34091800a2a5c02285df015a59fc83780db02ca14d48c68633012242a206dc0050bbe02b4b3f8a97008a41bc46595c118ae09547a390291de211e44fc40d9800a178c0d5894d023a03640c6841b231a15f450d896481b30014230811c81af00142e180b704aa2a5c01f80d50c2a184c1768d3681ab00fc0e180cd800a158c051860e8197001446580a503c502ee27780bb0c15031630680c18a2213bc0da80bb82b23ce205bc0052db61652007c7d3001d005e00b8263021d02d6002834f041a2eec4f99389008e093c07540b38f8a36ca04ec1ab0c5e178c04e86b12e2613ca029c61f00a50196002834d1796515467e860f0c7a0192058c005069a0cbc5e585c707f63f42057c00511960d8c43581ab05a60b64142844d001a062431e811b084202fc71a40a7a6e646f200bc005069a19741948bcb002e03ac3f192e481430b1c002409d800a0d8c2f181ab295a013a01ec25f007a18bc29985e30356183c0c187e5012e06f201ec00502620adc2c38317231a026c01e81a5017e0b3c0b381350019026e002918d00ce158c16a94910179025e14b809700ce564413286430019025e14b81352aa604e2049c005173e280c1098c09017a5442043c7390f9e1c24972910f1b424d9435e8fef0c86)) (q (ReplayFast.packedGroup 6 0x14465815500020444075837500460a2c7828725015e059c09781430afa184c210863d003a03dc2534023822215fcb3782451436039a00cc00500020e2c145802306ea055400984730052008c1ba8001003212741c5828b0c5e1f3c05d85110a26142c0a180250c1e111416c879b0a2a0584a39800d0d3a3fbc29f40258366374c2e3848b04f9008e000838b0032011c31788cb0e72047416d808b029e20d441984451af6068c40640198c5e232c08881ab0bc65904359857d088a050c16c921a800b0dcc311801908e60014011896d0461008e00c800503ce06cc1b9813100260c240bb815500460dd41a092bf063e02745c084b3060500161b9801908e615e4088801906e6055400080231e0a4afc18f87cf004a1c449c4802b006200140d285bb023500c600087cf1d363ce43b9850b142e0212015c0010f9e02fc08680bd1e7207142858084804b00043e78111002603743bc87730a163a6c3cd8143017e48d4095402386e60064098817700020324903401980260c2400c81b30e2a007e00083730c4644dc115401980021cdc1b98623026210240bb8111000600ac11884d506b2162467885ab0152122c00c812702561c3c0df8ef6803309741844013800204cc00c88cb002600fc053803101d24e14137804906ea011422880f70102057200cc13102ee0554000837300324afc18f920900f500661b9813302aa00049c292bf063e020c74d8271017e04bc0954015800204645a5400f98a608c2003d22d1701000600080390262186c00d83b0800300ec0078007000205bc200823102ee1f0c0aa817706ba59f43e487cb00320ec408983b5002900661af861f0c3a2104118864b08e100561af8231033a1a0c474400782de05dc000800f06ba001c00a831f04621a0c32680192dce23a200cc01904560d7c315854e80330d74b3e8154802b01ac026400f80020d740b7815502ee007c007837506be1aec38c861b0936552480580430031003e00f8015001e001c000816f08020d740aa81770046010418485ff0ca2193c0124043876a044a020c5df02320b24933865a8047186c2c580fb02a9007e00a86810b46001c000835d02de055435d817700d6007c18f83d3086e0f841ef8ce111fe15142f789bb0e3207c41ba8119065500461ae801106e5003e1af800106ba05bc0aa86bb02ee005401183750e32402caa4849b0082003c18492330f92010c2ff81768087194447481c11081010600a8007000205dc04f8437003d008e00a800700020d740b781770802139c1848437003e008c328864f02aa009614388e923fa0d7c0e0819c8047139c2ff8308803f05bc0358740802b0dcc000835d0023055402686230021001e00f800706ea000400a8154803f001c1ba800106ba2e0401184688033006441c401586ba2e04264835f02de1c6435d8177093608c4aa4900b0c5a210401286550ca623a2007c1170aa1001e5c0800106ba05dc00a81b3001e0c240038b6f0461001e000800f0042007c003862f06120d745c08177074238b4307400f80020054010801f06ba2e040078023004a18ec003811903c6182c307851319fa01040068209065d010608c81850662190a012c177080240fa011c01f000200841ae8b81001e00949168bdd0ef6091a010c35d13722e0200ac01f02ee00041ae8b8102de055435d8401002a08c402085890442055418880ab05161c5c24a864d207e195401082f3017100862b48154802b007c000835d17020e842f18d7d0c5e005400385e302023e8c19340158afe1d4400a804309ee11741e68c7d0c15007e000835d17020134007c177080206ba003c615099100060aa817702de003c01088cb0002001c1ba8719003e013c18f802300b5013e118864b137e0a2c46580230612137401bc16b0afe049c4658111237259bc27481650ab6154c09b8f3900c605a2011c12702660fc403e869b270e112c2268a17014603f200fc00f02aa0084000800706ea05dc00f828b004600a6111831e8047162c30d815501f6049c2d9816b11960444b20857709d1007e0b7815506ea1c6409380cf008a007c18f805b0266024200fc5df015a15fc09388cb02d616cc2a3800d0d6e059425281a900ce14d48374007824e232c0bb840102de04d40b8801b000e0f4c0e5823f0a360f9c11840018042003c0b781550d7605dc5c0800106ea008c118864b137e0a2c00f803700520106259845e806f05dc118864b02de05542c586bb080206cc1c384971a1a1264aa4860705e61472014c57f119646e4014966e803f05bc0aa871908020c7c00d84e305ea0bcc8058c9500a6007a014c05f0266232c0148e9b0452474405f8f470256154c4fa4029826603cc2958770804700041ba800f170200840b781770802008c18483e503f22fdc19a8341064206cc06382571e0a013a011c1550b16186c0998091152e03ea000c35f001e162c30d8b810042232c0b7815502ee100408e82db005208c432589bf006e0a2c01184510156002c1c39107092e138c17a82f3000201042f880530752217a014c029006f162c0aa86bb0966181a014c2db023a232c0aa802308a2170c32d823e80430d7c007841d02aa05dc1b986190c7e00841be920719ae35f43c9814b029a19a2013d26d02a90086007817706e605bc2008193170218fc3e4815506be1782008ccb3063d) (q (ReplayFast.packedGroup 6 0x47f4000800502aa001c17d83730016043c5c081770f0e003411883b30c2e185400f80170039007e00280011702002c26d81550f0e0dd483a828b0cda0c2425983e507a21afc3608d2900960c84112831a802f003c09980771e8e0aa4032400d800a055417d837300162e041ba800d06ba0f5c1d08d2d066a09dc1a4855103650036000800f000a055414582fb06e618bc005810f1e0a11cc1ba80170bfa00341ed80250c1e004e30a8616801b003c00085e30356044404d8162800f00140bb81550f0e001c8fe800c800f001c002400d970205dc009823107660034184835f000a189c03a400d801e04cc00f80771e8e0aa40ad945504de33f4073800d09de144c019401f800a05543c381148027001400781550f0e14bc08a400b80760014005803b002605dc00a91fc80270014007815502ee004c17d8373007a006400d8409086e003c002817902aa185c30a8bf30a75006e00781f3027d006603b800e802700640bb80151702006c1848409047a004c00ed22d06b9004e0078001000a0474145815505f60dcc2398299002a004c118862f006a0f6c69486d3038e211430b859d0c2a02a40c181430255004e000800500261eec3de82990516055400a82210b9a16241e886bf0d82012c2d783210caa06e200dc005001e00640aa8147027e062417d824306e6006c05a80a08037003c03b82608033003c03f8177081200640bb800f002a481c1d883730c2a0f7200cc0050032001e1ae800702a900660078015003200f408a4019801e01fc184802d000608845c084b31b7600141188589036603440aa87bd0f76181c19082bd138a080200ac0050f0e00ec0aa40138dda003a008c68f0261003e01d8001000a0ffc005c131001305543c3868e800f35ac5c0400585d2000601d800b06ba0044003800b06ba0024184800502ee003c0bb80050c3630940008013000a186c1b591370029004e008800b06ba004c003c0390ad6006c0034013801600240028177086e1cec0bb80050c363094000849d0b9200443bd836b060e002c010800480230044005c0010026002c03c817680170064002861b002a001400582310c960064004858b0512007426580130afe0004002800b0462232c0048111048a059450d8291190e12cc2c9812709d10076002800b0462192c00980090612137446580010f9e1cdc7c781112cde29740af40198026232c00582310012001400085c9093a173408881ab0516436439b966f044e059431d81770032321c7fb8597031a1ebc226812704a10066000849d0222004c00582310b9a0a2c2bf85c90356436450d82272cde1cdc07588cb001200143e780371f1e07ac0af40138012002c002858b0002004c01c808f099611d45c0401380160d6426a837300120e04118841d0612001430d858b0ff605dc5f3802704e60fac88680508017001430d80010016004c1c5801588e64152009c00502aa0dcc00f83a480170024002861b0b1600042e4849d00160e2c0f484731a4206ac000838b0222049411c8f0500ba25341f980d880171b5c0004009802a002c1ae80050c3600041b580091c960134085828b08e6007400c8012803b001430d8001093a415200cc11702b2066c049400b801600563478004801700041b5805908e60a2c002861b0016004e1d68230801700041b5805905160554002817524da0dca002c01d0462004c0d9801506120014153813106ba05dc005815522962e04035831f004600aa00ac01506ea00640ae813102ee00141ae801d04620ecc3418019063e055401480b300570d7cb3e81c105e220e2014c35f07a604c40bb800506ba000400a80190ce62e0400d831f02aa59f42f982f10b4e0e7429e8487072a1b8450b8141042a003200cc00506ba002c00e800100d601c45c0891100021f3c3b8825f20fa075c00c401d8002002c002835d02aa14bc145801d06ea00a43178018803b001400e800b00020d74015801b245a2e0402b8102805704c4000806b0826021a00ec00b000214bc145862f026200141ae815500320c7c00d801d16da0dd200ec001028e04fc05880ed047607ca00cc06b17020e8491680010f9e02ec28585110ef61dcc04b869f0c1d004e0058131000a0d7400080130462006421b801d0f9e01ac5c0802b04b624443b9402b86ba2e041d084b3070500761ae817702aa0c7c115862b0c5a59f41af802a8033004c00c800b000a007400a815d06e90076000811702621f3c725806b01823c144a9817301c206840a98b0b065e3a6c10982970179006600981310766002c002835d02ee055400080730216006400e831f045608c4098862b0c5a0d7c1ae8177004659f441c402b9072008e1ae817702521a2a00ec35d00d6001a00cc0010e6e17b408b81090cba00bc5c081a101ca365c2518e548027002c002815500023ba404f81070bc60a2c2398375064e14fc39284b1095e038c06f96bb0a661c14009831f00363c5a009c0011af604c4035955304d6104c2e9400b8022001609881770026001400c8231003a06cc005804700460dd4015806b02b900ae18483410cfd008e46580010e72047416d808b029e20cc222806d1af5002e00e81b3003208c40028013061204c40bb80010a52002c1ba8045068201bc1608b81096650b2005c005000214a400e801900d2002c20f81231af6321c036401d8032) (ReplayFast.packedGroup 4 0x3b000e03c4098801502ee47f401d8007000200240058177139a1a2c0038001002a00342658155083a000c1ba84db09361b540e78009000e00041af8155196619d4316814a800700540048005001a2e040bb920706e605541f1800f0002001c09380030242047c1cc8445018607442518089046d000e0078007023a000c39f812702a204ac07380a309de04b4221850d03950036002800900160c247d38176801700ec00a817723fa0024002800d06ba05540bb8293000e0004007800b076605dc4e68eb3027d002e0078005001600341ae815500220dd40a3813f0036183425893b70aaa004c30540118002001c002800902aa05dc4e6937e801b00540bb91fd001e001c000813300160a0410983f10272049c4b3869b270e0e3c16f8a1701860adc8d091eb0255002e00a800b23fa05da005c03b1702002c002835f02ee08c41d980d280170014004815507c6003c00481550a5e4afc1b94009863e001e01d800502aa1e1c00880050012003c002800702aa002c1ba801d007a0d7400683d30c2e185400c81f304ee0234696839d002d007600283cb02a9005e00787e5001e00044b7826d230616e43bc80c30a1601543d6400d800200140058375058a136c0aa800d0f5e3902006c1050c2630bc136808c800f00140bb81550f0e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477940 : (runProg 6 (evenMask 217) (s2477940,get4 s2477940 0) p2477940).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h42 h60 h62 h64 h106 h122 h181
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u62 Z3158 62)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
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
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2477940 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2881 u64 64) u184 184),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z921,Z3991,Z921,Z921⟩,Z1570,(R Z2299 u173 173)⟩,⟨⟨(R u71 Z312 71),(R u57 Z3118 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1074 6),Z4065,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1741 u106 106),Z2435⟩,⟨⟨(R Z551 u140 140),Z3415,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R (R Z1292 u58 58) u154 154),(R Z4150 u60 60),(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1879,Z2626⟩,⟨⟨(R u71 Z721 71),Z3919,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1431,Z2059,(R u62 Z2758 62)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2898,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z951,(R Z4009 u60 60),Z951,Z951⟩,Z1590,(R u42 Z2340 42)⟩,⟨⟨(R u65 Z396 65),(R (R Z3236 u64 64) u191 191),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1120 7),Z4084,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1774,Z2474⟩,⟨⟨Z577,Z3550,Z577,Z577⟩,(R Z1348 u155 155),(R u6 Z1921 6),Z2659⟩,⟨⟨Z772,Z3937,Z772,Z772⟩,(R u62 Z1485 62),(R (R (R u42 Z2143 42) u58 58) u170 170),Z2791⟩⟩,⟨⟨⟨Z164,(R u57 Z2924 57),Z164,Z164⟩,⟨Z988,Z4028,Z988,Z988⟩,Z1628,Z2388⟩,⟨⟨(R Z469 u106 106),Z3299,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨Z1158,Z4104,Z1158,Z1158⟩,Z1802,(R u57 Z2497 57)⟩,⟨⟨Z622,Z3756,Z622,Z622⟩,Z1383,(R u7 Z1967 7),Z2684⟩,⟨⟨(R u65 Z824 65),Z3955,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1510,(R (R Z2219 u105 105) u123 123),Z2818⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u122 Z3089 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1034,Z4047,Z1034,Z1034⟩,(R u65 Z1679 65),Z2413⟩,⟨⟨Z506,Z3328,Z506,Z506⟩,⟨Z1213,Z4132,Z1213,Z1213⟩,Z1836,(R u122 Z2581 122)⟩,⟨⟨(R u70 Z676 70),Z3901,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1412,Z2023,Z2701⟩,⟨⟨Z882,(R Z3973 u60 60),Z882,Z882⟩,Z1544,Z2255,Z2843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2885 u64 64) u184 184),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,Z3997,Z929,Z929⟩,Z1575,Z2317⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u62 Z3178 62),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1091 70),Z4070,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1745 u106 106),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z557,Z3446,Z557,Z557⟩,⟨(R u122 Z1308 122),(R Z4155 u60 60),(R u122 Z1308 122),(R u122 Z1308 122)⟩,Z1884,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z729 71),Z3923,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1454 u157 157),(R u57 (R u42 Z2067 42) 57),Z2765⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2905,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z973 u148 148),Z4015,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1615,(R u62 Z2345 62)⟩,⟨⟨Z421,Z3247,Z421,Z421⟩,⟨(R u7 Z1129 7),Z4089,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1780,Z2479⟩,⟨⟨Z590,Z3608,Z590,Z590⟩,Z1365,(R u70 Z1938 70),(R Z2668 u60 60)⟩,⟨⟨Z781,Z3943,Z781,Z781⟩,(R u62 Z1490 62),Z2185,(R Z2803 u126 126)⟩⟩,⟨⟨⟨Z190,(R u57 Z2928 57),Z190,Z190⟩,⟨Z992,Z4033,Z992,Z992⟩,Z1634,Z2393⟩,⟨⟨Z477,Z3309,Z477,Z477⟩,⟨Z1187,Z4108,Z1187,Z1187⟩,(R Z1823 u164 164),(R u57 Z2505 57)⟩,⟨⟨(R Z630 u69 69),Z3816,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1392,(R u71 Z1988 71),Z2688⟩,⟨⟨Z847,Z3961,Z847,Z847⟩,Z1519,Z2223,Z2823⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u122 Z3093 122),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1041,Z4051,Z1041,Z1041⟩,Z1696,Z2418⟩,⟨⟨Z513,Z3372,Z513,Z513⟩,⟨(R u57 Z1225 57),Z4136,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1842,Z2586⟩,⟨⟨Z686,Z3905,Z686,Z686⟩,Z1416,Z2034,Z2729⟩,⟨⟨Z894,Z3979,Z894,Z894⟩,Z1550,Z2259,Z2847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2890,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z937,Z4001,Z937,Z937⟩,Z1581,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R u62 Z3182 62) u64 64) u190 190),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1099 70),(R Z4074 u60 60),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1751,Z2463⟩,⟨⟨Z566,Z3488,Z566,Z566⟩,⟨Z1322,Z4161,Z1322,Z1322⟩,Z1892,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z739,Z3927,Z739,Z739⟩,Z1468,(R u57 Z2076 57),(R u62 Z2770 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2909,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z977 u148 148),Z4019,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1619,Z2359⟩,⟨⟨Z433,(R (R Z3260 u123 123) u125 125),Z433,Z433⟩,⟨(R u71 Z1144 71),Z4094,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1789,Z2483⟩,⟨⟨Z607,Z3644,Z607,Z607⟩,(R Z1373 u123 123),(R u70 Z1946 70),Z2676⟩,⟨⟨Z789,Z3947,Z789,Z789⟩,(R u62 Z1494 62),(R Z2194 u171 171),Z2807⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u122 (R u121 Z2981 121) 122),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z999,Z4038,Z999,Z999⟩,Z1638,Z2398⟩,⟨⟨Z484,(R Z3313 u126 126),Z484,Z484⟩,⟨Z1196,Z4123,Z1196,Z1196⟩,Z1827,Z2560⟩,⟨⟨(R u6 Z651 6),Z3825,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1404,(R u71 Z1997 71),Z2692⟩,⟨⟨Z860,Z3965,Z860,Z860⟩,(R Z1533 u126 126),Z2228,Z2834⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3097,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1051 u69 69),Z4056,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1705,Z2422⟩,⟨⟨Z522,Z3378,Z522,Z522⟩,⟨(R u57 Z1232 57),Z4141,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1848,Z2600⟩,⟨⟨(R u7 Z697 7),Z3909,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1420,Z2040,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z898,Z3983,Z898,Z898⟩,Z1561,Z2269,Z2854⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2894,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z947,Z4005,Z947,Z947⟩,Z1585,(R u62 Z2332 62)⟩,⟨⟨(R u1 Z370 1),(R (R Z3232 u64 64) u191 191),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1105,Z4080,Z1105,Z1105⟩,Z1763,Z2470⟩,⟨⟨Z570,Z3505,Z570,Z570⟩,(R Z1344 u155 155),(R Z1902 u69 69),Z2651⟩,⟨⟨Z763,Z3931,Z763,Z763⟩,(R (R Z1479 u89 89) u125 125),(R (R (R u42 Z2138 42) u58 58) u170 170),Z2782⟩⟩,⟨⟨⟨Z141,(R u57 Z2920 57),Z141,Z141⟩,⟨Z982,Z4024,Z982,Z982⟩,Z1624,(R (R Z2381 u106 106) u126 126)⟩,⟨⟨Z442,Z3295,Z442,Z442⟩,⟨(R u71 Z1152 71),Z4098,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1797,Z2487⟩,⟨⟨Z613,Z3689,Z613,Z613⟩,Z1377,(R u70 Z1951 70),Z2680⟩,⟨⟨(R u1 Z795 1),Z3951,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u62 Z1500 62),Z2203,Z2813⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z3012 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1003,Z4042,Z1003,Z1003⟩,(R u1 Z1655 1),Z2409⟩,⟨⟨Z496,Z3318,Z496,Z496⟩,⟨Z1204,Z4127,Z1204,Z1204⟩,Z1832,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u70 Z668 70),Z3896,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1408,(R u71 Z2003 71),Z2697⟩,⟨⟨Z873,Z3969,Z873,Z873⟩,Z1539,(R u42 Z2236 42),Z2838⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u62 (R u57 Z3111 57) 62),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1057,(R Z4060 u60 60),Z1057,Z1057⟩,Z1720,Z2430⟩,⟨⟨Z528,Z3385,Z528,Z528⟩,⟨Z1277,Z4146,Z1277,Z1277⟩,Z1852,(R Z2616 u179 179)⟩,⟨⟨(R u7 Z706 7),Z3913,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1425,Z2048,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z907,Z3987,Z907,Z907⟩,Z1565,(R Z2275 u106 106),Z2858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z2882 u184 184),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z925,Z3992,Z925,Z925⟩,Z1571,Z2304⟩,⟨⟨(R u71 Z313 71),(R u57 Z3122 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1077 6),Z4067,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1742,Z2439⟩,⟨⟨(R Z552 u140 140),Z3424,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R (R Z1293 u58 58) u154 154),Z4152,(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,Z1880,Z2627⟩,⟨⟨(R u71 Z723 71),Z3920,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1450 u157 157),Z2060,(R u62 Z2761 62)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2902,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z952,(R Z4010 u60 60),Z952,Z952⟩,(R (R Z1609 u64 64) u160 160),(R u62 (R u42 Z2341 42) 62)⟩,⟨⟨(R u65 Z399 65),(R Z3237 u191 191),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1124 7),Z4085,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1775,Z2475⟩,⟨⟨Z578,Z3582,Z578,Z578⟩,Z1353,(R u6 Z1924 6),Z2660⟩,⟨⟨Z775,Z3938,Z775,Z775⟩,Z1486,Z2170,Z2792⟩⟩,⟨⟨⟨Z187,(R u57 Z2925 57),Z187,Z187⟩,⟨Z989,(R Z4029 u60 60),Z989,Z989⟩,Z1629,Z2389⟩,⟨⟨(R Z472 u106 106),Z3300,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1163,Z4105,Z1163,Z1163⟩,Z1804,(R u57 Z2499 57)⟩,⟨⟨Z625,Z3757,Z625,Z625⟩,Z1386,(R u7 Z1968 7),Z2685⟩,⟨⟨(R u65 Z830 65),Z3956,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1512,(R (R Z2220 u105 105) u123 123),Z2819⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u122 Z3090 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1035,Z4048,Z1035,Z1035⟩,(R (R Z1687 u105 105) u113 113),Z2414⟩,⟨⟨Z507,Z3351,Z507,Z507⟩,⟨Z1214,Z4133,Z1214,Z1214⟩,Z1837,(R u122 Z2582 122)⟩,⟨⟨(R u70 Z677 70),Z3902,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1413,Z2025,Z2703⟩,⟨⟨Z884,(R Z3974 u60 60),Z884,Z884⟩,Z1546,Z2256,Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2886,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z931,Z3998,Z931,Z931⟩,Z1576,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1093 70),Z4071,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1746,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z560,Z3469,Z560,Z560⟩,⟨(R u122 Z1313 122),Z4157,(R u122 Z1313 122),(R u122 Z1313 122)⟩,Z1886,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z730 71),Z3924,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1456,(R u57 (R u42 Z2070 42) 57),Z2766⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2906,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z974 u148 148),Z4016,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1616,(R u62 (R u42 Z2346 42) 62)⟩,⟨⟨Z424,Z3257,Z424,Z424⟩,⟨(R u7 Z1130 7),Z4090,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1783,Z2480⟩,⟨⟨Z596,Z3610,Z596,Z596⟩,(R (R Z1370 u89 89) u123 123),(R u70 Z1940 70),(R Z2673 u60 60)⟩,⟨⟨Z784,Z3944,Z784,Z784⟩,(R u62 Z1491 62),(R Z2191 u171 171),(R Z2804 u126 126)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R u57 Z2929 57) u58 58) u185 185),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z994,Z4034,Z994,Z994⟩,Z1635,Z2394⟩,⟨⟨Z478,Z3310,Z478,Z478⟩,⟨Z1191,Z4109,Z1191,Z1191⟩,(R Z1824 u164 164),(R u57 Z2506 57)⟩,⟨⟨Z633,Z3817,Z633,Z633⟩,(R Z1400 u60 60),(R u71 Z1991 71),Z2689⟩,⟨⟨Z854,Z3962,Z854,Z854⟩,(R Z1529 u126 126),(R u42 Z2224 42),Z2824⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u122 Z3094 122),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1043,Z4053,Z1043,Z1043⟩,(R u42 Z1698 42),Z2419⟩,⟨⟨Z516,Z3373,Z516,Z516⟩,⟨(R u57 Z1226 57),(R Z4137 u60 60),(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1844,(R Z2590 u113 113)⟩,⟨⟨(R u7 Z691 7),Z3906,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1417,Z2035,Z2730⟩,⟨⟨Z895,Z3980,Z895,Z895⟩,Z1552,Z2266,Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2891,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z939,Z4002,Z939,Z939⟩,Z1582,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R u62 (R Z3183 u58 58) 62) u190 190),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1100 70),Z4076,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1752,Z2464⟩,⟨⟨Z567,Z3491,Z567,Z567⟩,⟨Z1327,(R Z4162 u60 60),Z1327,Z1327⟩,Z1895,Z2647⟩,⟨⟨Z758,Z3928,Z758,Z758⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2078 57),(R u62 Z2771 62)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2910,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z978,Z4020,Z978,Z978⟩,Z1620,(R (R Z2376 u106 106) u126 126)⟩,⟨⟨(R u42 Z434 42),(R Z3261 u125 125),(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u71 Z1146 71),Z4095,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1794,Z2484⟩,⟨⟨Z609,Z3645,Z609,Z609⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1947 70),Z2677⟩,⟨⟨Z790,Z3948,Z790,Z790⟩,(R u62 Z1496 62),(R Z2195 u171 171),Z2808⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R u122 (R Z2998 u106 106) 122) u126 126),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1000,Z4039,Z1000,Z1000⟩,Z1639,Z2399⟩,⟨⟨Z490,(R Z3314 u126 126),Z490,Z490⟩,⟨Z1198,Z4124,Z1198,Z1198⟩,Z1828,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u70 Z661 70),Z3854,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1405,(R u71 Z1999 71),Z2693⟩,⟨⟨Z863,Z3966,Z863,Z863⟩,Z1534,Z2230,Z2835⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3103 u123 123),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1053 u69 69),Z4057,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u42 Z1707 42),Z2424⟩,⟨⟨Z525,Z3380,Z525,Z525⟩,⟨(R u57 Z1234 57),Z4142,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1849,Z2606⟩,⟨⟨(R u7 Z701 7),Z3910,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1421,Z2042,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z902,Z3984,Z902,Z902⟩,Z1562,(R Z2270 u106 106),Z2855⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2895,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z948,Z4006,Z948,Z948⟩,Z1586,(R u62 (R u42 Z2335 42) 62)⟩,⟨⟨(R u1 Z373 1),(R (R Z3233 u64 64) u191 191),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1110,Z4081,Z1110,Z1110⟩,Z1768,Z2471⟩,⟨⟨Z574,Z3519,Z574,Z574⟩,(R Z1345 u155 155),(R u6 Z1912 6),Z2653⟩,⟨⟨Z766,Z3932,Z766,Z766⟩,(R (R Z1480 u89 89) u125 125),(R (R (R u42 Z2140 42) u58 58) u170 170),Z2783⟩⟩,⟨⟨⟨Z161,(R u57 Z2921 57),Z161,Z161⟩,⟨Z983,Z4025,Z983,Z983⟩,Z1625,Z2382⟩,⟨⟨Z448,Z3296,Z448,Z448⟩,⟨(R u71 Z1153 71),(R Z4099 u60 60),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1798,(R u57 Z2490 57)⟩,⟨⟨Z616,Z3690,Z616,Z616⟩,Z1378,Z1952,Z2681⟩,⟨⟨(R u1 Z804 1),Z3952,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1502,Z2205,Z2814⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z3013 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1004,Z4043,Z1004,Z1004⟩,(R u1 Z1656 1),Z2410⟩,⟨⟨Z501,Z3319,Z501,Z501⟩,⟨Z1207,Z4128,Z1207,Z1207⟩,Z1833,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u70 Z670 70),Z3897,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1409,(R u71 Z2004 71),Z2698⟩,⟨⟨Z875,Z3970,Z875,Z875⟩,Z1540,(R u42 Z2238 42),Z2839⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u62 (R u57 Z3112 57) 62),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1069 6),Z4062,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1722,Z2432⟩,⟨⟨Z537,Z3386,Z537,Z537⟩,⟨Z1280,Z4147,Z1280,Z1280⟩,Z1860,(R Z2618 u179 179)⟩,⟨⟨(R u71 Z714 71),Z3914,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1427,Z2049,Z2753⟩,⟨⟨Z913,Z3988,Z913,Z913⟩,Z1566,Z2276,Z2859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z2883 u64 64) u184 184),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z3995,Z926,Z926⟩,Z1572,Z2306⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z3123 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1086 70),Z4068,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1743 u106 106),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R Z553 u140 140),Z3425,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R (R Z1294 u58 58) u154 154),Z4153,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,Z1881,Z2630⟩,⟨⟨(R u71 Z726 71),Z3921,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1451 u157 157),Z2061,(R u62 Z2762 62)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2903,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z953,Z4013,Z953,Z953⟩,(R (R Z1610 u64 64) u160 160),(R u42 Z2342 42)⟩,⟨⟨(R u65 Z405 65),Z3245,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1126 7),Z4086,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1777,Z2476⟩,⟨⟨Z579,Z3585,Z579,Z579⟩,Z1354,(R u6 Z1925 6),Z2663⟩,⟨⟨Z777,Z3941,Z777,Z777⟩,Z1487,Z2177,(R Z2800 u126 126)⟩⟩,⟨⟨⟨Z188,(R u57 Z2926 57),Z188,Z188⟩,⟨Z990,Z4031,Z990,Z990⟩,Z1630,Z2390⟩,⟨⟨(R Z473 u106 106),Z3307,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨Z1181,Z4106,Z1181,Z1181⟩,Z1810,(R u57 Z2502 57)⟩,⟨⟨(R Z627 u69 69),Z3795,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1387,(R u7 Z1976 7),Z2686⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3959,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1513,(R Z2221 u123 123),Z2820⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u122 Z3091 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1037,Z4049,Z1037,Z1037⟩,Z1693,Z2415⟩,⟨⟨Z510,Z3352,Z510,Z510⟩,⟨(R u57 Z1220 57),Z4134,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1838,Z2583⟩,⟨⟨(R u70 Z679 70),Z3903,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1414,Z2028,Z2704⟩,⟨⟨Z886,Z3977,Z886,Z886⟩,Z1547,Z2257,Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2887,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,Z3999,Z933,Z933⟩,Z1578,(R Z2324 u105 105)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1095 70),Z4072,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1748,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z561,Z3470,Z561,Z561⟩,⟨(R u122 Z1315 122),Z4158,(R u122 Z1315 122),(R u122 Z1315 122)⟩,Z1889,(R Z2643 u113 113)⟩,⟨⟨(R u71 Z732 71),Z3925,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1457,(R u57 (R u42 Z2072 42) 57),(R u62 Z2767 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2907,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z975 u148 148),Z4017,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1617,(R u62 (R u42 Z2348 42) 62)⟩,⟨⟨(R u42 Z425 42),(R (R Z3258 u123 123) u125 125),(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u71 Z1139 71),Z4092,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1784,Z2481⟩,⟨⟨Z599,Z3613,Z599,Z599⟩,(R (R Z1371 u89 89) u123 123),(R u70 Z1941 70),Z2674⟩,⟨⟨Z786,Z3945,Z786,Z786⟩,Z1492,(R Z2192 u171 171),(R Z2805 u126 126)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u122 (R u121 Z2974 121) 122),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z996,Z4035,Z996,Z996⟩,Z1636,Z2395⟩,⟨⟨Z480,(R Z3311 u126 126),Z480,Z480⟩,⟨Z1193,(R Z4110 u60 60),Z1193,Z1193⟩,(R Z1825 u164 164),Z2541⟩,⟨⟨(R u6 Z641 6),Z3823,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1402,(R u71 Z1993 71),Z2690⟩,⟨⟨Z856,Z3963,Z856,Z856⟩,(R Z1530 u126 126),(R u42 Z2225 42),Z2829⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3095,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1045,Z4054,Z1045,Z1045⟩,(R u42 Z1701 42),Z2420⟩,⟨⟨Z519,Z3375,Z519,Z519⟩,⟨(R u57 Z1229 57),Z4139,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1846,Z2594⟩,⟨⟨(R u7 Z694 7),Z3907,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1418,Z2038,Z2736⟩,⟨⟨Z896,Z3981,Z896,Z896⟩,Z1553,Z2267,Z2850⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2892,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z942,Z4003,Z942,Z942⟩,Z1583,Z2329⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1102 70),Z4077,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1754,Z2468⟩,⟨⟨Z568,Z3498,Z568,Z568⟩,⟨Z1328,Z4164,Z1328,Z1328⟩,(R Z1900 u69 69),Z2648⟩,⟨⟨Z760,Z3929,Z760,Z760⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2080 57),Z2776⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2911,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z979,Z4022,Z979,Z979⟩,Z1621,(R (R Z2378 u106 106) u126 126)⟩,⟨⟨(R u42 Z437 42),(R Z3262 u123 123),(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R u71 Z1148 71),Z4096,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1795,Z2485⟩,⟨⟨Z610,Z3651,Z610,Z610⟩,Z1375,(R u70 Z1949 70),Z2678⟩,⟨⟨Z791,Z3949,Z791,Z791⟩,(R u62 Z1497 62),(R Z2196 u171 171),Z2811⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z3010 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1001,Z4040,Z1001,Z1001⟩,Z1640,Z2401⟩,⟨⟨Z493,(R Z3316 u126 126),Z493,Z493⟩,⟨Z1200,Z4125,Z1200,Z1200⟩,Z1830,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u70 Z664 70),Z3866,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1406,(R u71 Z2000 71),Z2695⟩,⟨⟨Z868,Z3967,Z868,Z868⟩,Z1535,Z2232,Z2836⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u62 (R u57 Z3106 57) 62),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1054 u69 69),Z4058,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u42 Z1710 42),Z2425⟩,⟨⟨Z526,Z3382,Z526,Z526⟩,⟨(R u57 Z1235 57),Z4143,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1850,Z2607⟩,⟨⟨(R u7 Z703 7),Z3911,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1422,Z2043,(R Z2750 u125 125)⟩,⟨⟨Z903,Z3985,Z903,Z903⟩,Z1563,(R Z2271 u106 106),Z2856⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2896,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z949,Z4007,Z949,Z949⟩,Z1587,(R u62 Z2337 62)⟩,⟨⟨(R u1 Z379 1),(R (R Z3234 u64 64) u191 191),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1116 7),Z4082,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1769,Z2472⟩,⟨⟨Z575,Z3545,Z575,Z575⟩,(R Z1346 u155 155),(R u6 Z1918 6),Z2654⟩,⟨⟨Z769,(R Z3933 u60 60),Z769,Z769⟩,Z1481,(R (R (R u42 Z2141 42) u58 58) u170 170),Z2785⟩⟩,⟨⟨⟨Z162,(R u57 Z2922 57),Z162,Z162⟩,⟨Z984,Z4026,Z984,Z984⟩,Z1626,Z2383⟩,⟨⟨Z450,Z3297,Z450,Z450⟩,⟨(R u71 Z1155 71),Z4101,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1799,(R u57 Z2493 57)⟩,⟨⟨Z618,Z3696,Z618,Z618⟩,Z1380,Z1958,Z2682⟩,⟨⟨(R u1 Z806 1),Z3953,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1508,Z2214,Z2815⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u57 Z3014 57),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1027 u5 5),Z4044,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1670 65),Z2411⟩,⟨⟨Z503,Z3320,Z503,Z503⟩,⟨Z1210,(R Z4129 u60 60),Z1210,Z1210⟩,Z1834,(R u122 Z2578 122)⟩,⟨⟨(R u70 Z673 70),Z3898,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1410,Z2005,Z2699⟩,⟨⟨Z876,Z3971,Z876,Z876⟩,Z1541,Z2241,Z2840⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u57 Z3116 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1071 6),Z4063,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1725,Z2433⟩,⟨⟨(R Z548 u140 140),Z3388,(R Z548 u140 140),(R Z548 u140 140)⟩,⟨Z1281,Z4148,Z1281,Z1281⟩,Z1866,(R Z2619 u179 179)⟩,⟨⟨(R u71 Z717 71),Z3915,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,Z2051,Z2754⟩,⟨⟨Z916,Z3989,Z916,Z916⟩,Z1567,Z2280,Z2871⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R Z2884 u64 64) u184 184),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,Z3996,Z928,Z928⟩,Z1573,Z2311⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z3124 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1089 70),Z4069,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1744 u106 106),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z554,Z3427,Z554,Z554⟩,⟨(R (R Z1295 u58 58) u154 154),Z4154,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1883,Z2639⟩,⟨⟨(R u71 Z727 71),Z3922,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1453 u157 157),Z2062,(R u62 Z2764 62)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2904,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z972 u148 148),Z4014,(R Z972 u148 148),(R Z972 u148 148)⟩,(R (R Z1613 u64 64) u160 160),(R u62 Z2343 62)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3246,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u7 Z1127 7),(R Z4087 u60 60),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1778,Z2477⟩,⟨⟨Z580,Z3602,Z580,Z580⟩,Z1356,(R u70 Z1935 70),Z2666⟩,⟨⟨Z778,Z3942,Z778,Z778⟩,(R u62 Z1488 62),Z2181,(R Z2801 u126 126)⟩⟩,⟨⟨⟨Z189,(R u57 Z2927 57),Z189,Z189⟩,⟨Z991,Z4032,Z991,Z991⟩,Z1633,Z2392⟩,⟨⟨Z474,Z3308,Z474,Z474⟩,⟨Z1184,Z4107,Z1184,Z1184⟩,(R Z1820 u164 164),(R u57 Z2503 57)⟩,⟨⟨(R Z628 u69 69),Z3797,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1389,(R u7 Z1978 7),Z2687⟩,⟨⟨Z845,Z3960,Z845,Z845⟩,Z1518,(R (R Z2222 u105 105) u123 123),Z2821⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u122 Z3092 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1039,Z4050,Z1039,Z1039⟩,(R u42 Z1695 42),Z2416⟩,⟨⟨Z512,Z3353,Z512,Z512⟩,⟨(R u57 Z1223 57),Z4135,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1839,(R u122 Z2584 122)⟩,⟨⟨Z682,Z3904,Z682,Z682⟩,Z1415,Z2033,Z2707⟩,⟨⟨Z892,Z3978,Z892,Z892⟩,Z1549,Z2258,Z2846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2888,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z4000,Z935,Z935⟩,Z1579,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1097 70),Z4073,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1749,Z2462⟩,⟨⟨Z564,Z3472,Z564,Z564⟩,⟨(R Z1316 u89 89),(R Z4159 u60 60),(R Z1316 u89 89),(R Z1316 u89 89)⟩,Z1890,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z735,Z3926,Z735,Z735⟩,Z1462,(R u57 (R u42 Z2074 42) 57),(R u62 Z2768 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2908,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z976 u148 148),Z4018,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1618,Z2357⟩,⟨⟨(R u42 Z431 42),(R (R Z3259 u123 123) u125 125),(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u71 Z1142 71),Z4093,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1786,Z2482⟩,⟨⟨(R Z602 u5 5),Z3641,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1372 u89 89) u123 123),(R u70 Z1944 70),Z2675⟩,⟨⟨Z787,Z3946,Z787,Z787⟩,Z1493,(R Z2193 u171 171),Z2806⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u122 (R u121 Z2976 121) 122),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z998,Z4036,Z998,Z998⟩,Z1637,Z2396⟩,⟨⟨Z481,(R Z3312 u126 126),Z481,Z481⟩,⟨Z1194,Z4112,Z1194,Z1194⟩,Z1826,Z2553⟩,⟨⟨(R u6 Z644 6),Z3824,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1403,(R u71 Z1994 71),Z2691⟩,⟨⟨Z858,Z3964,Z858,Z858⟩,(R Z1532 u126 126),(R u42 Z2227 42),Z2833⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3096,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1048,Z4055,Z1048,Z1048⟩,(R u42 Z1704 42),Z2421⟩,⟨⟨Z521,Z3376,Z521,Z521⟩,⟨(R u57 Z1231 57),Z4140,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1847,Z2595⟩,⟨⟨(R u7 Z695 7),Z3908,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1419,Z2039,Z2742⟩,⟨⟨Z897,Z3982,Z897,Z897⟩,Z1555,Z2268,Z2853⟩⟩⟩,⟨⟨⟨⟨Z35,Z2893,Z35,Z35⟩,⟨Z945,Z4004,Z945,Z945⟩,Z1584,(R u42 Z2330 42)⟩,⟨⟨Z368,Z3211,Z368,Z368⟩,⟨(R u70 Z1103 70),Z4078,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1760,Z2469⟩,⟨⟨Z569,Z3501,Z569,Z569⟩,⟨Z1330,(R Z4166 u60 60),Z1330,Z1330⟩,(R Z1901 u69 69),Z2650⟩,⟨⟨Z761,Z3930,Z761,Z761⟩,(R Z1478 u125 125),(R u42 Z2135 42),Z2780⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z2919 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z981,Z4023,Z981,Z981⟩,Z1623,(R (R Z2380 u106 106) u126 126)⟩,⟨⟨(R u42 Z440 42),(R (R Z3263 u123 123) u125 125),(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u71 Z1150 71),Z4097,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1796,Z2486⟩,⟨⟨Z612,Z3663,Z612,Z612⟩,Z1376,(R u70 Z1950 70),Z2679⟩,⟨⟨Z792,Z3950,Z792,Z792⟩,(R u62 Z1499 62),Z2201,Z2812⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u57 Z3011 57),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1002,Z4041,Z1002,Z1002⟩,(R u1 Z1644 1),Z2404⟩,⟨⟨Z495,Z3317,Z495,Z495⟩,⟨Z1202,Z4126,Z1202,Z1202⟩,Z1831,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u70 Z667 70),Z3868,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1407,(R u71 Z2002 71),Z2696⟩,⟨⟨Z872,Z3968,Z872,Z872⟩,Z1538,(R u42 Z2234 42),Z2837⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u62 (R u57 Z3110 57) 62),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1056 u69 69),Z4059,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1716,Z2427⟩,⟨⟨Z527,Z3384,Z527,Z527⟩,⟨Z1269,(R Z4144 u60 60),Z1269,Z1269⟩,Z1851,(R Z2615 u179 179)⟩,⟨⟨(R u7 Z704 7),Z3912,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1423,Z2045,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z905,Z3986,Z905,Z905⟩,Z1564,(R Z2273 u106 106),Z2857⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2897,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z950,Z4008,Z950,Z950⟩,Z1589,(R u62 Z2339 62)⟩,⟨⟨(R u1 Z383 1),(R (R Z3235 u64 64) u191 191),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1118 7),Z4083,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1773,Z2473⟩,⟨⟨Z576,Z3546,Z576,Z576⟩,(R Z1347 u155 155),(R u6 Z1920 6),Z2657⟩,⟨⟨Z771,(R Z3934 u60 60),Z771,Z771⟩,Z1482,(R (R (R u42 Z2142 42) u58 58) u170 170),Z2786⟩⟩,⟨⟨⟨Z163,(R u57 Z2923 57),Z163,Z163⟩,⟨Z986,Z4027,Z986,Z986⟩,Z1627,Z2385⟩,⟨⟨Z459,Z3298,Z459,Z459⟩,⟨(R u71 Z1156 71),Z4103,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1800,(R u57 Z2496 57)⟩,⟨⟨Z619,Z3752,Z619,Z619⟩,Z1381,(R u7 Z1965 7),Z2683⟩,⟨⟨(R u65 Z821 65),Z3954,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1509,(R (R Z2217 u105 105) u123 123),Z2817⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u57 Z3015 57),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1032,(R Z4045 u60 60),Z1032,Z1032⟩,(R u65 Z1673 65),Z2412⟩,⟨⟨Z504,Z3321,Z504,Z504⟩,⟨Z1212,Z4131,Z1212,Z1212⟩,Z1835,Z2579⟩,⟨⟨(R u70 Z674 70),Z3900,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1411,Z2011,Z2700⟩,⟨⟨Z878,Z3972,Z878,Z878⟩,Z1543,Z2254,Z2841⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u57 Z3117 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1073 6),Z4064,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1731,Z2434⟩,⟨⟨(R Z550 u140 140),Z3390,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R (R Z1291 u58 58) u154 154),Z4149,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,(R Z1875 u5 5),(R Z2620 u179 179)⟩,⟨⟨(R u71 Z720 71),Z3916,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1429,Z2054,(R u62 Z2755 62)⟩,⟨⟨Z919,Z3990,Z919,Z919⟩,Z1569,(R Z2297 u173 173),(R (R Z2880 u64 64) u184 184)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477940 ok2477940)
