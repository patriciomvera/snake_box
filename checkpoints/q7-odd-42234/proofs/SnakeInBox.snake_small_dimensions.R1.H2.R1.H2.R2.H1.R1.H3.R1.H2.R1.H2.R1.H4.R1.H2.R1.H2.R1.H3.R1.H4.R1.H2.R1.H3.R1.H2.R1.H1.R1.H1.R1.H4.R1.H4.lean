import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2446607 : Store4 := (node (node (node (node (node (lf 1204357) (lf 68723839311925) (lf 15101321435) (lf 3506557)) (node (lf 117108525670547) (lf 111063963566275) (lf 16980484325) (lf 16912449553)) (node (lf 4228112411) (lf 7449731147) (lf 17248821441) (lf 12885884992)) (node (lf 167129056083984) (lf 14564368537) (lf 3195205) (lf 167129056083984))) (node (node (lf 11342651529) (lf 106115557138589) (lf 12986944728738332016672) (lf 12885991488)) (node (lf 18143619768341) (lf 1630279) (lf 16040960177) (lf 10201579544)) (node (lf 53330676293663) (lf 15101206735) (lf 3260685) (lf 125359358771296)) (node (lf 1387141674337476628) (lf 1810525) (lf 3359067) (lf 1387141674337476628))) (node (node (lf 1302673) (lf 105565935583406) (lf 195720318353509) (lf 12886007872)) (node (lf 7969822190145161560200) (lf 6107537483) (lf 206716306915384) (lf 116560312827956)) (node (lf 99517413531813) (lf 48933972254741) (lf 3178785) (lf 99517413531813)) (node (lf 66524279136309) (lf 123709890978005) (lf 3457381) (lf 66524279136309))) (node (node (lf 1319057) (lf 141300197744825) (lf 66527500755045) (lf 1187894)) (node (lf 6241361941) (lf 14027432139) (lf 140754468831452) (lf 16912449590)) (node (lf 8560118005452542083208) (lf 14966907031) (lf 3408183) (lf 8560118005452542083208)) (node (lf 106115288703129) (lf 9298167940976811344076) (lf 3539315) (lf 106115288703129)))) (node (node (node (lf 1597587) (lf 1423205656265465884) (lf 15101321375) (lf 3408255)) (node (lf 117110136316053) (lf 178127595208773) (lf 16980484269) (lf 92369177608216)) (node (lf 6375858207) (lf 14027448523) (lf 3416479) (lf 123159530176596)) (node (lf 11879702697) (lf 51133398278219) (lf 3342663) (lf 11879702697))) (node (node (lf 630813) (lf 139100905971885) (lf 141302345490649) (lf 15301910628)) (node (lf 84628054252200188107194376) (lf 15637995717) (lf 17248886961) (lf 105564391079976)) (node (lf 53330676293657) (lf 1843409) (lf 3211535) (lf 15033417824)) (node (lf 101167217803412) (lf 53332555816989) (lf 3162463) (lf 101167217803412))) (node (node (lf 1433735) (lf 1581121) (lf 128108474179749) (lf 15301927012)) (node (lf 120409073885339) (lf 120410282221763) (lf 1024123) (lf 12080431156)) (node (lf 1026915284316102788) (lf 12544200348022960848916) (lf 3457321) (lf 1026915284316102788)) (node (lf 31339772715033) (lf 121510733455565) (lf 3424615) (lf 31339772715033))) (node (node (lf 10403094675) (lf 106115557171377) (lf 1621361843598295080) (lf 12886089792)) (node (lf 12684861595) (lf 14832771277) (lf 1153060608667254972) (lf 14631256154)) (node (lf 15906250925) (lf 53332287332377) (lf 3178813) (lf 15906250925)) (node (lf 105565532881048) (lf 9298154428528259072156) (lf 3424633) (lf 105565532881048)))) (node (node (node (lf 1351813) (lf 106115557187741) (lf 1843297) (lf 3539327)) (node (lf 7822230220957683957892) (lf 117111747289283) (lf 1957999) (lf 105563317338136)) (node (lf 10671579287) (lf 16040714443) (lf 3547567) (lf 138552693194836)) (node (lf 12953460909) (lf 104576584825608357357895706) (lf 3211601) (lf 12953460909))) (node (node (lf 1679505) (lf 35738356211743) (lf 9445746397716005191888) (lf 1089662)) (node (lf 88520954912905) (lf 15637979273) (lf 1153052362329948336) (lf 125355600674856)) (node (lf 123708011454623) (lf 51133264076883) (lf 3326223) (lf 15301853284)) (node (lf 1396149973103861782) (lf 53332555767885) (lf 3375457) (lf 1396149973103861782))) (node (node (lf 1695919) (lf 11806208975238779568160) (lf 1062977070777794724) (lf 1106046)) (node (lf 837756402579759250) (lf 5167996997) (lf 1007707) (lf 1523766)) (node (lf 1333096279248805896) (lf 121510330671253) (lf 3309873) (lf 1333096279248805896)) (node (lf 35737953542169) (lf 139103053766813) (lf 3359083) (lf 35737953542169))) (node (node (lf 29139004497941) (lf 7121298999747529801888) (lf 1908905) (lf 15033171985)) (node (lf 14832378013) (lf 15906611405) (lf 1720444884832075838) (lf 1523832)) (node (lf 1062952877965025444) (lf 15101272277) (lf 3277119) (lf 1062952877965025444)) (node (lf 104466222637210) (lf 69825498701915) (lf 3539321) (lf 104466222637210)))) (node (node (node (lf 1368199) (lf 139100906021045) (lf 53332555800609) (lf 11275378728)) (node (lf 10268893331) (lf 15369609413) (lf 69826438291535) (lf 125354526933016)) (node (lf 14966841503) (lf 1712209) (lf 3227913) (lf 14630568026)) (node (lf 169328817668149) (lf 999920078253801626) (lf 3391829) (lf 169328817668149))) (node (node (lf 918828892453732484) (lf 1432179870104207390) (lf 9445746397715736690848) (lf 11275395112)) (node (lf 7969714099905612644488) (lf 1044953874094915720) (lf 24831279186) (lf 11275321384)) (node (lf 123708011454617) (lf 51132995624981) (lf 3277079) (lf 16912449656)) (node (lf 1515577) (lf 68725987057693) (lf 3514795) (lf 1515577))) (node (node (lf 270353) (lf 106115691421881) (lf 196819964199015) (lf 11275477032)) (node (lf 4093878299) (lf 7315529805) (lf 1711436586065559612) (lf 15033172022)) (node (lf 97318121824421) (lf 118761551593620) (lf 3473717) (lf 97318121824421)) (node (lf 66524816023593) (lf 139103322218701) (lf 3482023) (lf 66524816023593))) (node (node (lf 1243039678521868309) (lf 9445602264933327044768) (lf 8389501029) (lf 835601)) (node (lf 8117414157133615939732) (lf 6376005711) (lf 14093884496544365527102) (lf 119859653066816)) (node (lf 12819226791) (lf 15101272217) (lf 3440961) (lf 12819226791)) (node (lf 12617998490) (lf 69825364451407) (lf 3391869) (lf 12617998490))))) (node (node (node (node (lf 1597573) (lf 68723839311901) (lf 123710025195727) (lf 3539325)) (node (lf 117110136283283) (lf 1613893) (lf 15906676941) (lf 16912621692)) (node (lf 6375596059) (lf 6375989319) (lf 141304157438144) (lf 138551351017536)) (node (lf 167130062790672) (lf 15101272217) (lf 3162439) (lf 167130062790672))) (node (node (lf 6198790635083801870468) (lf 139101174472885) (lf 12986944727638820388896) (lf 14228168788)) (node (lf 48930482233367) (lf 21878128711) (lf 16040730801) (lf 98967321215016)) (node (lf 35736342732825) (lf 15101206733) (lf 3293453) (lf 15033221216)) (node (lf 103915996881045) (lf 53332555817045) (lf 3391835) (lf 103915996881045))) (node (node (lf 1433745) (lf 105565935583390) (lf 1603340847951945796) (lf 14228185172)) (node (lf 1269787) (lf 6107553867) (lf 1693419987324829752) (lf 119858847760436)) (node (lf 125905692598437) (lf 51132995510293) (lf 3277089) (lf 125905692598437)) (node (lf 35737953558569) (lf 123709890977997) (lf 3539301) (lf 35737953558569))) (node (node (lf 1450129) (lf 106115691323553) (lf 57731273498665) (lf 1523729)) (node (lf 6241624093) (lf 13758980293) (lf 140754468831420) (lf 1032246)) (node (lf 8560118009301034123400) (lf 122060287819926) (lf 3424567) (lf 8560118009301034123400)) (node (lf 101716973658265) (lf 8265136760400524181660) (lf 3252619) (lf 101716973658265)))) (node (node (node (lf 106662426886276) (lf 1423205656064065564) (lf 14967070927) (lf 3441023)) (node (lf 117110136348821) (lf 13758931139) (lf 139104127590605) (lf 98966247473176)) (node (lf 10805829787) (lf 14966989007) (lf 3449251) (lf 125358553464916)) (node (lf 12953460911) (lf 52232909905995) (lf 3162443) (lf 12953460911))) (node (node (lf 147339658625040) (lf 139100905971869) (lf 141302345490641) (lf 1089638)) (node (lf 88520954929301) (lf 15638077637) (lf 1153052362330144976) (lf 116559507521576)) (node (lf 87045020344130017658339344) (lf 6107603027) (lf 3244303) (lf 15301656676)) (node (lf 103366241058964) (lf 68725718605909) (lf 3277151) (lf 103366241058964))) (node (node (lf 1695879) (lf 35738356260913) (lf 130307497435301) (lf 1106022)) (node (lf 102815008776339) (lf 120410416439491) (lf 8389615707) (lf 12080578612)) (node (lf 1026919682631049348) (lf 12544200349672429617172) (lf 3522857) (lf 1026919682631049348)) (node (lf 66524279136297) (lf 139103053766869) (lf 3457383) (lf 66524279136297))) (node (node (lf 10403111059) (lf 141300197728441) (lf 1908965) (lf 14227767313)) (node (lf 14832345243) (lf 15906513101) (lf 69827243532351) (lf 15033909344)) (node (lf 12684992677) (lf 66526426865689) (lf 3195197) (lf 12684992677)) (node (lf 101716906541208) (lf 9298167940976408625308) (lf 3449251) (lf 101716906541208)))) (node (node (node (lf 1613957) (lf 139101174472891) (lf 53332690051161) (lf 1089553)) (node (lf 1237015) (lf 125907840311491) (lf 8523735143) (lf 116558433779736)) (node (lf 12819095707) (lf 14966972615) (lf 3383707) (lf 14228111444)) (node (lf 12953460905) (lf 104576584816600607743361050) (lf 3342673) (lf 12953460905))) (node (node (lf 1417373) (lf 69823350956087) (lf 8302034753247350751392) (lf 1105937)) (node (lf 119307817394325) (lf 1044953874766020804) (lf 1153052362061512880) (lf 11275124776)) (node (lf 106113677893785) (lf 48933972369477) (lf 3195157) (lf 983142)) (node (lf 170428060852246) (lf 68725987057749) (lf 3408225) (lf 170428060852246))) (node (node (lf 927837191354318982) (lf 11806208975238779502624) (lf 127558718357668) (lf 10200743953)) (node (lf 981871590655615122) (lf 7315497035) (lf 2072701) (lf 12885426230)) (node (lf 1333122668064800809) (lf 120960776315076) (lf 3375413) (lf 1333122668064800809)) (node (lf 66524816023605) (lf 123709890928845) (lf 3391851) (lf 66524816023605))) (node (node (lf 46731190542357) (lf 9445602264933595545776) (lf 7449976907) (lf 15033573472)) (node (lf 12684861589) (lf 1695823) (lf 1720444884831944766) (lf 16912957564)) (node (lf 11879702695) (lf 1777877) (lf 3350935) (lf 11879702695)) (node (lf 12752224443) (lf 53332690034719) (lf 3187075) (lf 12752224443)))) (node (node (node (lf 1630343) (lf 139100906021037) (lf 12986944728738600517712) (lf 12080685108)) (node (lf 10671562903) (lf 15369674949) (lf 16040706222) (lf 10201382936)) (node (lf 1318945) (lf 1513254010252525584) (lf 3178765) (lf 14630715482)) (node (lf 1387141674337476628) (lf 122060556427418) (lf 3424597) (lf 1387141674337476628))) (node (node (lf 253969) (lf 1432213955031851038) (lf 9445746396616225063072) (lf 12080701492)) (node (lf 7969822190145161576596) (lf 1044953874766020744) (lf 66527500640313) (lf 12080037940)) (node (lf 7084274890716363292816) (lf 46734814781461) (lf 3408153) (lf 1032312)) (node (lf 35737953558581) (lf 68725718556749) (lf 3375461) (lf 35737953558581))) (node (node (lf 401425) (lf 141300197744829) (lf 196819561537606) (lf 12080021521)) (node (lf 4093911069) (lf 6241755205) (lf 14020088513050138345532) (lf 15301640246)) (node (lf 6789194545579406164104) (lf 120960574849172) (lf 3506485) (lf 6789194545579406164104)) (node (lf 66524816023577) (lf 139103322218653) (lf 3359091) (lf 66524816023577))) (node (node (lf 99516071190675) (lf 9445602263833815416992) (lf 7315693645) (lf 1187942)) (node (lf 1302559) (lf 7449747535) (lf 17249050849) (lf 123158187999296)) (node (lf 16040452263) (lf 1777817) (lf 3522881) (lf 16040452263)) (node (lf 12752216218) (lf 69825364451359) (lf 3416479) (lf 12752216218))))) (node (node (node (node (lf 1204359) (lf 68723570810909) (lf 123710025195679) (lf 3359103)) (node (lf 99516339658901) (lf 55531042086981) (lf 15906676909) (lf 1032209)) (node (lf 4228112407) (lf 7449731143) (lf 3219847) (lf 12885934144)) (node (lf 11879702701) (lf 1794139) (lf 3211591) (lf 11879702701))) (node (node (lf 237585) (lf 139101174472877) (lf 123710025212121) (lf 14630821978)) (node (lf 48930482233365) (lf 1630403) (lf 17248919785) (lf 11274731560)) (node (lf 53328528777241) (lf 1712333) (lf 3326221) (lf 15033368672)) (node (lf 103366442524836) (lf 53332555817037) (lf 3440987) (lf 103366442524836))) (node (node (lf 1695889) (lf 105565935485086) (lf 195720049893444) (lf 14630838362)) (node (lf 155033153011739) (lf 1486237360290627659) (lf 1693419987324829752) (lf 123157382692916)) (node (lf 125906229469349) (lf 12544200349672429731908) (lf 3408169) (lf 125906229469349)) (node (lf 35737953558553) (lf 139103322218715) (lf 3359079) (lf 35737953558553))) (node (node (lf 1712273) (lf 141300197744817) (lf 66527500754985) (lf 1523857)) (node (lf 10805813403) (lf 15906480331) (lf 140754468700348) (lf 12886425664)) (node (lf 8560118009301034107016) (lf 1777753) (lf 3473719) (lf 8560118009301034107016)) (node (lf 106115288604825) (lf 9298167940976811344028) (lf 3375481) (lf 106115288604825)))) (node (node (node (lf 1122437) (lf 106115557187765) (lf 14967070879) (lf 3473791)) (node (lf 6641530511650192507012) (lf 14295802051) (lf 139104127590573) (lf 10200989720)) (node (lf 10805829783) (lf 16040730831) (lf 3482023) (lf 14227914836)) (node (lf 106114751766697) (lf 104576584825608357357961290) (lf 3195211) (lf 106114751766697))) (node (node (lf 1286289) (lf 9298023808194401632412) (lf 123709890961569) (lf 1089656)) (node (lf 84122774184073) (lf 14027366537) (lf 1153052362330144944) (lf 119858042454056)) (node (lf 87046200935750735069642768) (lf 185823505580115) (lf 3260687) (lf 15301804132)) (node (lf 846777897163456660) (lf 68725718605901) (lf 3318163) (lf 846777897163456660))) (node (node (lf 1433759) (lf 35738221944865) (lf 129757943210180) (lf 1106040)) (node (lf 120409073901723) (lf 113263389532354) (lf 1040507) (lf 138550545711156)) (node (lf 11678310534) (lf 121510599237829) (lf 3178801) (lf 11678310534)) (node (lf 66524279136281) (lf 121510733455517) (lf 3539303) (lf 66524279136281))) (node (node (lf 84672462880915) (lf 106115557105825) (lf 15638241449) (lf 14228267092)) (node (lf 10805813397) (lf 14832738501) (lf 69826438225983) (lf 15302344804)) (node (lf 15906218149) (lf 66526963769369) (lf 3277117) (lf 15906218149)) (node (lf 105565532782744) (lf 1826911) (lf 3473785) (lf 105565532782744)))) (node (node (node (lf 1122439) (lf 103916399665325) (lf 53332690051105) (lf 1187973)) (node (lf 30238650343447) (lf 125908377182403) (lf 7449927759) (lf 119856968712216)) (node (lf 14966579355) (lf 16040714439) (lf 3178761) (lf 123159932829786)) (node (lf 7084346957107568115856) (lf 122610379350171) (lf 3277139) (lf 7084346957107568115856))) (node (node (lf 1679517) (lf 69823350956063) (lf 9445746397716005191840) (lf 1187975)) (node (lf 119307280490633) (lf 972891882010476680) (lf 1153051262549885104) (lf 11275272232)) (node (lf 123705863938201) (lf 48933972369429) (lf 3277077) (lf 16912449638)) (node (lf 1396149973103861782) (lf 53332555767837) (lf 3440993) (lf 1396149973103861782))) (node (node (lf 1187857) (lf 11806208975238511067168) (lf 129757741613220) (lf 10201735192)) (node (lf 1286173) (lf 5436448837) (lf 1711436586065690716) (lf 14227767350)) (node (lf 1333122668064743432) (lf 990910679573102740) (lf 3391797) (lf 1333122668064743432)) (node (lf 66524279119913) (lf 139103322218709) (lf 3457387) (lf 66524279119913))) (node (node (lf 46732801155093) (lf 9445602264933595545760) (lf 1630370142700273738) (lf 15301640209)) (node (lf 14832345237) (lf 5436465227) (lf 14093884496544365527102) (lf 1523838)) (node (lf 12819243183) (lf 14564368537) (lf 3375425) (lf 12819243183)) (node (lf 104466222637210) (lf 69825498701903) (lf 3219847) (lf 104466222637210)))) (node (node (node (lf 145137145610249) (lf 139100906021021) (lf 12986944728738600517664) (lf 1089590)) (node (lf 711652314142883974) (lf 125908377247941) (lf 17248936173) (lf 10201530392)) (node (lf 35736342749209) (lf 15101206735) (lf 3195149) (lf 138553095848026)) (node (lf 169328549208084) (lf 120960977551514) (lf 3490133) (lf 169328549208084))) (node (node (lf 647185) (lf 106115691405487) (lf 1876069) (lf 1105974)) (node (lf 7969822186296669536392) (lf 1044953874766004360) (lf 206716307046488) (lf 12483723316)) (node (lf 8264866511433774596240) (lf 51133264076869) (lf 3490073) (lf 16912466044)) (node (lf 31339772813353) (lf 68725718556701) (lf 3391845) (lf 31339772813353))) (node (node (lf 663569) (lf 106115691389105) (lf 196819964190790) (lf 12080783412)) (node (lf 6241394717) (lf 7315497029) (lf 141304224653533) (lf 835638)) (node (lf 8560118009301034123428) (lf 1777815) (lf 3522869) (lf 8560118009301034123428)) (node (lf 66524279021593) (lf 139103053717709) (lf 3391859) (lf 66524279021593))) (node (node (lf 117108257235091) (lf 13356277955) (lf 8389501005) (lf 983057)) (node (lf 4228128799) (lf 5302214727) (lf 17249050817) (lf 125357211287616)) (node (lf 16040583343) (lf 15101272277) (lf 3547567) (lf 16040583343)) (node (lf 1548349) (lf 12913153249393756454942) (lf 3441021) (lf 1548349))))) (node (node (node (node (lf 1597575) (lf 1423172670715232284) (lf 15101321423) (lf 3383707)) (node (lf 117108525703317) (lf 178126521466949) (lf 16980484301) (lf 1187966)) (node (lf 6375596055) (lf 7449862223) (lf 3350935) (lf 119860995244116)) (node (lf 106114751783081) (lf 52233044189259) (lf 3227975) (lf 106114751783081))) (node (node (lf 630801) (lf 139101174472861) (lf 141302345490653) (lf 15033475168)) (node (lf 84628054252200188107210772) (lf 1695943) (lf 17248919729) (lf 12483625000)) (node (lf 53330676293661) (lf 15101206733) (lf 3162383) (lf 138553498501216)) (node (lf 103366442524820) (lf 68725987057755) (lf 3277149) (lf 103366442524820))) (node (node (lf 1302663) (lf 105015844126878) (lf 195720318328900) (lf 15033491552)) (node (lf 102814874558611) (lf 120410416455883) (lf 8523849851) (lf 125356405981236)) (node (lf 125906229502117) (lf 12544200349672429731860) (lf 3424553) (lf 125906229502117)) (node (lf 66524816023607) (lf 123709890977949) (lf 3408231) (lf 66524816023607))) (node (node (lf 10134659219) (lf 141300197744801) (lf 66527500738601) (lf 12885426193)) (node (lf 10537361557) (lf 14027432133) (lf 139104060407996) (lf 14228602964)) (node (lf 11879686309) (lf 66526963769429) (lf 3522871) (lf 11879686309)) (node (lf 105565532881064) (lf 9298167940976811278492) (lf 3408249) (lf 105565532881064)))) (node (node (node (lf 1220741) (lf 106115557187757) (lf 1008928926708908190) (lf 3506559)) (node (lf 7822122132367603810436) (lf 15369543875) (lf 1135037413527748780) (lf 12483493912)) (node (lf 14966595743) (lf 14966972619) (lf 3514795) (lf 14228062292)) (node (lf 11879686313) (lf 104576584825608357357961242) (lf 3178833) (lf 11879686313))) (node (node (lf 1417361) (lf 1564735) (lf 123709890896033) (lf 16912523388)) (node (lf 88520954929289) (lf 15638143173) (lf 1071986469257216176) (lf 123156577386536)) (node (lf 106113677910169) (lf 1744981) (lf 3293455) (lf 138553766936676)) (node (lf 170428463513655) (lf 68725718605853) (lf 3342687) (lf 170428463513655))) (node (node (lf 1695903) (lf 11806208975238779568176) (lf 129757943210148) (lf 16912539772)) (node (lf 120409073868947) (lf 1679437) (lf 8523833435) (lf 12080627764)) (node (lf 1384489) (lf 119311307415701) (lf 3211569) (lf 1384489)) (node (lf 35737953542185) (lf 139103053766861) (lf 3228009) (lf 35737953542185))) (node (node (lf 1220629) (lf 141300197728417) (lf 15638241449) (lf 14630920282)) (node (lf 12684894365) (lf 15906480325) (lf 1720444884832075870) (lf 1523814)) (node (lf 15906349229) (lf 1549291054346960920) (lf 3162431) (lf 15906349229)) (node (lf 105016045559963) (lf 53332690034767) (lf 3506553) (lf 105016045559963)))) (node (node (node (lf 1237127) (lf 103916399665309) (lf 53332690018337) (lf 10201636888)) (node (lf 152834129723415) (lf 14295867589) (lf 8523735119) (lf 123155503644696)) (node (lf 12819095703) (lf 16040845519) (lf 3211529) (lf 125358956118106)) (node (lf 1482805) (lf 122060556427466) (lf 3375445) (lf 1482805))) (node (node (lf 1679533) (lf 69823216672799) (lf 9445746397716005126304) (lf 10201653272)) (node (lf 6789122479188201341064) (lf 1044949476048404616) (lf 1007699) (lf 138549740404776)) (node (lf 123708011454621) (lf 51132995625029) (lf 3227927) (lf 1032294)) (node (lf 170428463505430) (lf 68725987057741) (lf 3490145) (lf 170428463505430))) (node (node (lf 139273) (lf 11806208974138999439392) (lf 1612349146718330950) (lf 11274616849)) (node (lf 1946378261) (lf 6241787981) (lf 1711436586065690684) (lf 14630469686)) (node (lf 10920940896786848227336) (lf 120960776315028) (lf 3424565) (lf 10920940896786848227336)) (node (lf 66524279119897) (lf 123709890928797) (lf 3285391) (lf 66524279119897))) (node (node (lf 46732801187861) (lf 9445602264933595480224) (lf 1941613) (lf 15302008932)) (node (lf 14832607389) (lf 5436465223) (lf 1720444884026638398) (lf 116561118134336)) (node (lf 16040468655) (lf 1843417) (lf 3408193) (lf 16040468655)) (node (lf 104466222637210) (lf 69825498701855) (lf 3375485) (lf 104466222637210)))) (node (node (node (lf 145138219352073) (lf 106115557138605) (lf 12986944728738600452128) (lf 1523845)) (node (lf 1253401) (lf 8412670172895966150788) (lf 16040960209) (lf 138548666662936)) (node (lf 53328528793625) (lf 1712335) (lf 3244301) (lf 14630764634)) (node (lf 169328817643540) (lf 122060489179290) (lf 3178841) (lf 169328817643540))) (node (node (lf 148439304486928) (lf 106115691405471) (lf 1603340847951945796) (lf 1523847)) (node (lf 7969822190145161576584) (lf 1663051) (lf 206716307046456) (lf 105565196386356)) (node (lf 8265006124671624773776) (lf 51133264076821) (lf 3195163) (lf 8265006124671624773776)) (node (lf 31339772813337) (lf 105180088500219139439820828) (lf 3424613) (lf 31339772813337))) (node (node (lf 1187977) (lf 106115691389089) (lf 1908841) (lf 442385)) (node (lf 4093878293) (lf 7315628109) (lf 141304224522429) (lf 983094)) (node (lf 8560081976655523119240) (lf 1827015) (lf 3359031) (lf 8560081976655523119240)) (node (lf 106115288703145) (lf 139103053717661) (lf 3424627) (lf 106115288703145))) (node (node (lf 99516339626131) (lf 13624713411) (lf 68726792429645) (lf 1187960)) (node (lf 6375612447) (lf 6375989323) (lf 141304224555201) (lf 12885737536)) (node (lf 1450033) (lf 123709622493337) (lf 3178821) (lf 1450033)) (node (lf 35738221977629) (lf 12913288357382577569822) (lf 3473789) (lf 35738221977629))))))
set_option maxRecDepth 524288 in
private def p2446607 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16da2afc0930361142e28585570331144e289855f036521e632a808903c20302438c4c9100121a626484d48a13132426c44258a12177425c426b8cfe09ac33088690d061a1c21283ed074221d4263806500c621c422f84bf0bca179c28985090c0a17e427784d5092211dc2584871898e01940318870908b1364301878f033109ae33f80450082109c20783950ce621a4281884504c209ac0fb866490ef0a6c33b4845884a198443a88690d061a1c1f683a110ee13041b6884490ef131c03180610bca179c28985090c0a17e427984d9045e07f4138487580c2017c0dc81c1039a197432a837501120302439c7d709b121c625a84b308ee1244437c4d510db1f5c2774845908a1952435c41d09b21e5c2d94869884a011402083cb07aa103a422c42506e60194030805f1089219e13b866890cb08bc0d7484185422102431c1c70cc121663a884be908b02fc060836106a20ad23dec36d0f79202e40584be884b211433683ed084a2164339486186ce12f242cc687099a216427784930cf5217e03280630966137425748598c0a144c2f2867f06ce12f422f885910bb19dc42dc4610cf521660328063008a010c240849b095d215e23b843e8eeb1dd401f485588be1162212c4250cfd21460d7884f8c16212e2f5856289eb13d422c88478c1617262f585c88a1f183c2878344884b1a1c200866f099e19b41958807074219b434384010cde0cac267884b0cba109442386690cc20704427865510a212fa429c19d06821112428c06500be117c15d83610cf61fb42328658909f0dac03a83470b2f20142cb45998b320d1a423c4010cde133c336832b084a0fb41d081d3108e144c302884d8faa1982425c4010cde19b42138425108a0e8434384cf0656212c33045db8bca144c2ed8574909721341f6806300c2211c28986050faa13cc334822f044609da423c5e51096211a426c06300c206e40e387730cd1212e2f2859700ca018402f84bf08be0aec15e8361050602e4037834890930dac0ed84c0908f13041b58654908b00c401683eb08020fa23dec1db0252130420e87bd0bd116662cc85090bce1302421c1fd033121062488456907f110441ec8050b751f863f08440898b202c262483b878a139241cc06300be117c23381650cb120de308857b84a21446288857a906b124c22b474b8e9616fa419c4610979207e117881f04ed20c6264882f88f2135a416c47b050a10fa415c47709691d763ae803e90531334249823309e1209e090823104a920962f285c58a261714411c49308b120862488458903f084c332451b8a3600aa40ec0750339206e27e82769033070433048178bfa205628585570335204e03a8346902308040cd480f83ae1302406c22f03e5202e2f385bd8a1216f4220480988f21102403c5e5100b144c401c5db0971200610084d88fff09fc171829e8f3b13f43fe878b090e1e723fec4e509c60f7c3e147c5864e1f123c5c2270f151fee17582e708991fde3fb87f987b2122c27047f78f3e138427183db0f151fd6178803907b6123a3f8c2ed053d1d7e3af848b091a1fc23f9c75f0912121c3f8c5d100721fbe11384e48ebf138427182250ba30f443af44db89b617dc28985d10bb611d41c584b88fdb079409c80be8fd70e0c21c47e98446069a3f3c40708611f9626784f28ea703c417887528fc7064c13947e18ed612f23efc4cf0fa91f763c285e68fb71e141a547d989aa1f5e3bf85f68fab08cc27945718b1616ea11cc03f047214b42eb85708fa70514236844e8ad717d42b547b985f21ee23e8c1df0f451f3e0ef87908b5317cc2d445af841a0692298c1df032609c2283c5af007e141c29847cd893213ba3e5c48300711f2611184e48a9714442a545478bd6151a3e0c77f0b7506860d087c109b11f1e24384b48f8b120c25a47c3890e1d4a3e0c74b0aad16c6277877f0b611efe0bc80528f7b142c2da47bb87ea10843dcc2fb09dd1ede2b482088f6b17ec2aa47b38bf616f229ec5b90a791dde3bb84f088bb124c22e47b187a61ebe14b83528f5b142c2f447ab8bd217ac2bc47a989e60c1c27847a78bea14fa3d2c4c10f0213ca3d1c19304f115263b3845a8a1b14342a447a185220d4a3cfc48d00711e761ee84e08f3713643ccc5e70f2f17ec2fc47958efe154a3c9c3f109e51de63bc85488f23064c13d478f8a2215723c6c19302c51e2e11280388f131e0426047878bce16762fd85550339143e287859c8ab706742ce85b90ab51e162fd85988f0717042ac47818bca1dfe30386048efb162c2f2477b8bda13123bcc5d90bd91dde2f5860a8eeb14ac2c3c5e30b0d1da63b485548ee7088c13d458b8c0e17122bac4d1065612e2050c6050c16144c28585530aea158c0cd8251014206c22bfc58b0be615fa3b8c453089e0bbc24280388edf11e423a476d899a1ca23b5c5bd0ed317ec2f34565835e11642b287678bb2172a3b2c06f03391d8e067839a8ec308fc0fa45c18a1a17023afc3cf00711d7629485058056141428e475b8bce14242aa81988eb306bc3abc5e50eab181c2af4753891200e23a8c5e50a26171422c474f8402135a3a6c529007d1d2e28585fc8e871d0c3a0474583a61b4a3a1c7430e8a05143a4c6d30e8f076435247458e86072c0e381450d511d0e0dc81a50e831cfc36981d30d751cfe0e081c70d7d) (q (ReplayFast.packedGroup 6 0x104c27740c78a261c3c38684610e160ab424e845f0c8619b4311844d089e031c14c814300710ab60c9887d041e19b4311821100720ab4289845f05d521f60c982ad0a261c3c13b845f0e1a1184256887d0e150ab60c982ac818f113414780c7001514760dc81c111910ab638785130cda188c1568211041e147401c45f98bd6155a28ec45f0cda188c3868461064a1c2c3e584ae855b1c4c36a870f118a19ac27e85010e221c2426382ad037207940ef86930d820db426085e70bd217ec2f585f90c16234c27788cf07ea1472156c5130e1a1184385827108be19b4311887d095e0c94156487d8cda188c3e580e503ed174e2fd85d2855b09c425782ad028600e4099887c855b059415684508a53131c46984970a3b00fc29485f50a3a235446848d9853211422aac5550bcd1d4e271875309c9235e3ad84be905f09cc13b81e5105d235623e802a91a70ee410284d891a3135c26a8205076e00aa467c237119b0fdc279407180e208140cd4523805616b429148cb874e1c1a175c4ad05d612ca464c5cb0d81144e289870c918f04dc13b4513918a144c0dc88590e1d231638684930e25230e0fe806f033523062c885818bea160245ac021016d171626583a709a9147e28f802a8aab17ec2fc84d68a271c3436a85130b8a172c360870f038222d425f85e70bf6155442187e2916b064c2e586c10daa1c3c0e084bf0bce17ec2aa882b0cda1404421887c905f22ec0fb482b86f600843b280bc8b8b1b5433686230b8a1a4c417870f039a1c4c25f85e7032611c42fd82730bf207f41098211041e1c4401c84c7064a20ac26b482f8b8a1c2c36a870f0e26064c349850109fa1c4426381cd097e179c2fd85f90cda21f40fe882e90bb0fc442e487d83ea22ec13845c58a26188c010887d06f6008405f826f03e5144e36a80930b8a172c360870f038212fc28985e490f70a3c22645cb828a16ba2e2c6d50c8619b438787130b8a22d434981cd097e179c2fd85f910f61c44263819308e2172c139810d03fa084426b813d08ee0ca425a487b842609d443d810d013922d62e28623004221f60c9847104e60594106820f0295171636a870f0e26190c2e28693039a13f438884c710fa172e2388193097e17b42ec85cb0bce17ec2fc8821116921f6086826f10f9171638587130c86188c1bd8021013211c400582a505720a0c22285c50b7522fe10981f2917b0ca409b88b29177042c072813c9173124c38648b78a020ca425948b58cda188c13c827109fa07f4108820f0e22135c01c8477064a12ba459c7cb0969031e06381f491630a6422647cb890a1f2a457c1c10da9160e26484d6848717cc2c142418486013412040db8bfa16d41dc84d901b61072456c75b098122ae1ef83dd007122a61ec83db007115262308549097d229e0d481a501e6023a3dfc0190f7d2296007801306b1192e325862b0015228e13f82cc8ae3115c2b8843e8a9315242f6489d8636163c293c5f30a4e00fa446c5fb0bf221d6264888c90cf11dc42fc4c709a9166e2f5859a8b7f17ac2df4031806219fa3b9c463088900c63b980308c0b08bc42a40318d0e1a0c135806500c200b401883a10cc2181442f867b10ce12fc260889d06ca10e41f54867898e019403180610bce17a42fd85eb0bf2182c26a84d908ee07f4258849109e208bc119886690bf1814330826b00ca0184016803110ea07341f587eb0ca9157e117855e8c0b198442f8687005a00c433d8605046619a428083eb113a228641284be90bf00b40188875038e222c1f546058cf619843438683005a00c442f83eb0a0219a445085f70c0e181441448a1898e0e8426a880108ee197444984bf08c2119433b87d30cb1217e33d8687098e227425f85e90bd6182c42ac49309e11dce3308687103e0f1433983cb0cda0d9c3b984c10bda17642e5867b10be124c42a477380c601840dc81c7038219a432e84fd0ee5159e2be8566913f0ddc21c489d88c219dc1b98888913713342784899828a056a31ac0750695185630a86350015225e11781b0910b1984440c093036521f604e887b80d607d240fc26b00ca0184016803110f6207c1f1888107d114fe01f85290bea14fc062485d899e225a40fc67f0cf621f433b846110ba0f54339866f110a19843438875103d225e25e88878f0213ba442c67f10fa19dc230885d07aa19cc33784fd0d0e19a41f8866f099e22144318803910e13ca2dcc5b91005224624984ee903f133c1f884bf0bd217ac30584f30faa207c334485f8086011424d885e903f018c030881e90bb21ec135806500c200b401883e708722174280866910c619fa42ec67f112221f442e4891912219fa44ac5fd0bd616fc220489190fa19dc34183a10cde132c25f85e70bf617e4446c47909a921f643d887d005a00c41f383e90cde1a0c265826b00ca018421c83a10cfe2224448865d111e12fc2f385fb0bf22232448c06500be185431a829b056a0d641528890912717a42f5860b10512246041800a911f21d4330488d9002222e28086689113117c441487d90fa11ac42f48878f0212fa442c2330cc1220e14d806500be0af23eec4bd0fba0d12440c4fb087121fe32c81e30cb921f60218045093521ee1bb887a8bbb11ac25a452b8a5600fa2bac5fb0bba15d243dc02d00620dcc1f145b98c0e179426145b78b72) (ReplayFast.packedGroup 6 0x8cc0d7495988c221624abc3430339255618d81250845254e263880092a3208c325494f835e18724a6c00d002225224a5c467101525260c98164928f030405e810d027d251640285f6861f0c3c1ce410f821e04fa4a1c0350066123a115c229045600e2409c32b0746204a4a0c201033124fe07581f8889f0514227493d821e04ea143c2d1050d20f641e843e927719cc00285ea9273141449a49378222027249ac30302121d32499c021057124c623384be925f0a5c488492d87f21f323f3c3210fcd24ae0ce87830ee524a61fc84ee924f20142a9819c924b0c9c21d492386560e3a490c1910961247e0c18152923b13ec27247698ed2066a48cc3c106ad141e28383fc8f3f0f6c272448b89161e7a135c91900c20194135843a92370f541ab491980c2019421c41cf83aa073c38049178536113248ac32b0689244e14d891186e60d4a487c37506ad24361e5835692170a6c1ac4909817a02fc076813e920f0e5c08a839c85af108416b841c920b039c034808c920701e40ce490185be141247fc65d000a001c2ef48cb8766232a2d3c0f101810efe1df85210b4d23f61b6880e8f7314143dc874c91f7124c39947b987ea23b43dc83b70256108247cc29b08a123de14d835291eb0a541a948ed87ea23b2479c01d02a923c602b805b02ad23be293874d0a360ec4142834a917706c445d809691db1ee420d48eb86ce1302474c12104a1239e03b819a91cb043c13b4019800e001400c48e38bf21eb40cd84c100de0d941ab48e1861e158a1d8c3b50762141219dc33b0889204e1b4881291bf19e43ae4887910e12fa46ec11b04ed236e0ea84c091ab0e8c1a348c98926109430484ee917b11043a6847b0a0919be3378007000a15ca45dc5370a55150e2128608825704ac290854291730ec41428344916722cc0ec81d30d4522ce35481d50d7d228e45181cb03aa1aea451c6a303821a92417c30b06260aea3ffc08b0442069a3fbc7f70d4a077434647f7839a072c34447f388f21b6a328c73108ce1ae2327c7cb00720a7422a46478c8e193623c87308c9304540684647887e1cc2322c479087d190e37287d50da1190622d87368c7f004400781a88c7b131c37a463b852e0ad231cc149035918de390836d0d3118ce1ac80f506a518be01a80d08c4b06a40d3816b0291181e27f87f68017188c00545fb8c42181a2fac61d0bf517ce31785f48bd7189c2f945e38c5a17aa2f0c6310bc5177e30d85e08baf185c2ef45cf8c52175a2d6c6190b9d168e30f85ac8ae718942d140538c2615ca00ac00d0029008e0068022803b015c00e401f80ae007a003c00700a5001600280528017190c00546078c82002a2fdc63d001517d6327800a8be7191c00545eb8c9a002a2f1c6510015178631d800a8bbf18dc00545d78c92002a2e7c639001516b631f800a8b47191400545738c66002a024c0490015011e023800a8037006c00540198032002a00ac0150015012e025800a802f005c005402b8ae600aa01fc5ad007d14962eb85248a43175c29045a18bc6173a29bc5e30a6d14662f185188b1b17d42c645338bea14ca2b7c5f30add14b62f5852c8b2b17ec2d1452f8c0e168225cc5e1097114b62ef84b8865b1654196403f8a5e00fa292c52d007d00ae292802a8a43148401544db8992136a050c1bf01411d4e03087528fe313f43f947a5838e13020c1c05b0305060602d818082570164095412d80b204b218dc05d06351dde263874e8edf131c278460589921dba2e5c1df0b9517a600987f0811b003c046408f801e023a048c00f0121065603181948277018409d4023802a008a09ec0610279027600b809c827f018409f414d8032053214fc013053d052e008814a829300440a445d980c222ea2b1c2e31145147600987fe818f031c389822f0cda188c387851d0372079413082590d26158c38884e50fe6138c38387c3099e0f6c384836d07e21e922b1c0c70e26131c387851d03ca1a4c12f82610372190c336823d047e014c117870d0ac61c2419088b90eee22ca2b1c60506da1e2228ec1930cda188c28e87110aaf13f445e451d8e1a031c38984c70e1e064c36a86430cda08f411f8053045e155c41787090c0a182c2f585630bd21764385851d098212fc1b2836d119206c434980930266234601080be8aaf031c38984c70e1e1b54321866d047a08fc029822f0a021c242ec85568c0b131c30248bd84261d4c13d48b38bd213041b28407087120be45e86430cda031c11e823f00a6064c389822f1166124c41788c98cda188c22f8461109e1f2c38548bd8daa22bc0e686c10d26083409c87ce9167084409b827a90fb04cc13d4855862e0c2c259484f895a0c3425a482b835e213c44d45578e16172c28e86c109fa1c4426385010e121c3c42a860b0bd6155c2b185e903621304049836d10561a4a417c4bf0afb15f42f445d98e1e11c418f88550c1617ac2f4883306ca0db415386930bab008415d457d8bd6182c44d455d8bb217522aac5550981144e3d684c0855b008406040c78a26117c33686230e1a031c1568211041e00e4387846103260c94459870a855b031c386851308be19b4311870f08c2064c3858277117a20ba063c6d50e1a2314289870f08c213f4280870b0e261c44384851d098e031c0fe820d0d8206642ae857d0c0617c430884d90982))) (q (ReplayFast.packedGroup 6 0x35c33983670f921a0c1d9867f10ea17f43d688330cf51f2640f866900621f22221c7b3088521ce43984f0936f0ecc42f42d985be0b6421149b3874e21d24d8c1d9126117360e1846308b217342b3895a903f207c33f488b8296059240fc661038e207c2f288638eaa256a3efc3f10fbd207e42d84be84d7212c4b940d78cfe26cc06b88631115035e06b866d06fa09ac47b8677103e0a842a4867a903f035c336837d04d6019447b8677136e1a0c02f82b505760a0c22f84bf0bce1ecc322436181ba0942135c0d70cda0f0440f40d781ae0de41b086690a0209aa1b0c0d706f20d8243fc203109b0ef426c43618d0e26dc34184c700ca0184018843307da21344db868301ae1a1c263867f00c2019401884330082010c02289b10cde0eac195836110c6182c30487ad0f2e12fc400867b08ca21fa1b0c3ed00ca018402f80c1017e01bc1b086610faa182c15a859b05060d224dfc06100be00b406080bf00ce02424dec1c7036926ee2f389b588f216f206bc67f0caa035c0ed8669006201841bb897481af0dac4db868300aa010c0208045137626d41f684010d0e19bc1d5832b098216642f385e50efe035c27749b58062019403089b4937700c44db868300ca01840218041008a132c33784011369197632a81b903ae077432e8659137305140d249b789f626ca4dac377086526ce1bb826a936301940308401086526be03a8654935b071c4ad49ab86ca1f82453c1a900ce229a3e4c4fd0f9126a631684bc934f0f2c40f49a5899a13ba446c88d0bcd2266031805f008619840a681cb038e070432c8669113219724d1c14508de05924d0c46508b1267e1c6847309dd26762c8831a8c5b18b42f3499b89de266630585c91045000e0018250932f033c1ce49958bce13342124993833a23fa4c8c08906ad263e0c984ac91e708640f945158a2a23ca4c6c8230de922760d481a501e622724c5c1a51313085410b8038913b05bc01c453f85e203dc01c40d78b2a133c1c6892309e60c0408080d70a7d1f7626783f110c20d9c2f385e50bde1f742ca877f0b6e0a1449184f311da106c080889c930f260c1ed88a90f86261610d84e293071394270821d0f8526062df844492ff0ca41be843092fb198400280070be925ee27e896d832612d220bc41709b2105620a841312d9105e2fe86030f5a1444260841704a125e63d480ff0e9925de04481a692eb0ca4280843a861f0c3c1cd45d78caa001c00285d692e706ec0d7422b824e0ed420e4001800208aa245c0010915006600080188c9f0004327404980020122023c001008d005e000801680970004025401b8002006a3a9c0010ea5155e00085569157000445547cb80021f2a454c0011151229e00088a68ffb00043fe47f580021fd23e1c0010f851e76000879c8ebf00043af46078002181a3c5c0010f151fc600087f08ba300042e8477180021dc201cc001007125c607b80eb03ed25be1c080b892db0944289857881d303a406848d7844613f446b895f8912138a46bc4fd0446139400088d70bc607842eb81df0b5a06e430a87f10ae613f411188a9115617ac005836d0656138c24085cf09a216e623385b8929f03c409e48d789fa088c46b81930322138c24081490349235e00084fd04461d4c13d48a58382235a44cc1df1131167619d859c8c7f127c21b420985ba0822318c32b084918b63d98444895309d425482708c5717b43b3895e8c5310041cb4621846a1d7230ec797106103fe07e80ff09e5004618882cc801b13243a740038f2e15da000c61d000600042f1800d06ca004426085e50eaa18ac0d7461b88460be418d400f83fa20c2006c00d0c421874314800e8c33179c30bc4c90849003e00780118c62186c0dc863e801f253c2b385f10c5a003c00886310c3606a400686210006000425f86170c32078c2eb8849114a002a4b5c3ab099613624b0c32b07560d1a4a8c3b312a5224e18184568eb71d6c3d24631801a188430e86310002000c0dd85e30c96258444984be929b080412748e783fe239a40bc4f30f52141a315c00d0c421874314c2330c61189e0dd89408c3f17e40ce400d801a18b2309c81709ad003630f800f0022003430d820d0355003630e86310006000400686128c47125c29346138b5a184c30bc4650c55184e0e084bf0bda1d9c4a8415b846e06c408384f2801b056c0068612802708dc04a81b0801b0e84009800f00060004238800d0c4e0ecc005837306a90036009800d06520ddc15e461382b618c430e800d0022064c309862708e2057c45b817b0299184e309836d0c2e11c44a64613898e070430984c10bce17942f787970efe16dc26a88d3119e23b423b86230c52237623f875c86770cec212462380260044236845082b718740e0861f0c62000c00085f30426056c2eb84fd03262374311807512d613941e286270f0e23f24b5c62300ea000c0008573099e0cac49348dd800600044b584e50ae60e841ea84cf0c4e0db447e83f10bca17bc3bf85b709e6107411788dc92d7004c00783cb06b525a62f389678f6a2072104c2090adb14842b6415b83ca187c109800d0022064c3f1815b047a05323f1c4fd0fc525360f2894c84b306a412c81aa92cb1e6447549638a4215b410349618026004422f846108a618a24afc46108b1257610681f292a3000c000895092b7) (q (ReplayFast.packedGroup 6 0x1184364481b88e220ba1f0c47107c11f260e686ba8f7f131c3dcc54300c11a1e2688424872704e421c4103899218c2062c393071a040c062468388e212d233fc19104f519ee10986bc8cef131c4374673884a182427c466f899221b443a466d862600ba334c4930b9919964a284d48cc300cc1f5465980d6034232ac8cb0e120eac38a46158a3a0e7c1cb80eb05da0faa2f9c02d000e00142f945fb85720aec173829e87cb00840b243e18042058a0f3c17b003300b400c40d787c200d41f240b9898e1ee2032c4cd1191018e0ea894a80c3124c44d405f899e24b2022c3711235010e0358936808300b400280070c9500c60168005000e17ea017c7bf005b00bc33b846b00be00b4336837b00c100b601880450086010433d88ff0cc206ec33f805f06ca13042f387b5005a1a0c01786770536269c40d4061806219ec32a80450086010447f8661037619fc02f836512d2130202fc02f0cee220c032805f057a079c3308031008a010c020867b11fe06ec33f80d70ce619b41b384c10bce1ed4147824900c2018c0f486150eca02e230ac0990c29079e01880450086010433d88ff0cc206ec33f80d70ce619b41b384c10bce09240f38687137e26ba016c031008a010c020867b11fe035c339802d040211dc3e4866d0cc206ec43b87b50bce19ba018c0310cfd144e10984e48063144c018866c8a27199432c8669008a010c020867b11fe018443c85e70bca1ed43aa85130cc220e432a81e5033a01bc44088b480c700bc33b846f00c6017c0218885829a058a289c0450086010433d88ff065e144a43cc0d70ce60d9c19780450086010433d88ff0982144e0dc85128ccb011402180410cf623fc06b867303aa21e43328683005a11dc3e4866d06ce236c01684770f9219b40228043008219ec47f806100be179c2f287550d0e01bc03a865506f6221405c4839808a010c020867b103a23fa3e4c02f122e19da332c8790cd20194031866509fa12d2343c7b5008a010c02089930cf719fc33d88390cf606e4017867700c6017c4d1467b90f219fc3e4802f0cee1a1c33d84c10bda1d9c332844f0cb222262328822806300c401789130ced1f2633f80d70ce60db43e4865490f300bc235867690ef06ec0cc481b8eca0d6a332c02f0cee11dc240802d0d05197600480d08b370dec15e434f8766259442f402d8cfe0d3c016866d01ae19cc1d9802f0cee019402f83670cca17f42cd87ad103621dc037834b050612f422f82bd08a60dec0d1865c90ef06e401786770352051441cc6590396198240dc0d711d619ca337c8eb0cfd199606b8673005a19b41d9881a869f0d3c0dc80450086010447f802d0cfe144e0eb865506f626fa1a7c67f005a19b406b867306ce0ecc26484d5011b144c2fe405580ea06fc0cd402d8cfe035c3398043008200b4022834f11fe015432a836d101e20e42f385e50f2e1dfc2e2866f10ee023448289c109ae07f4332876303ea0fb411784f30d0d21de0208043008a015432a834f11fe00bc33b883905360d6a40fc3f50f9901564478055005e19dc30a807d113221dc0f2881f0cd121de447861500fa018402f8878903f01140218041069e23fc100881f0bfa00c4471481f903e243a1a7c055005e19dc0a2834f10b702240f181a8869f00bc33b80d70ce619541b6834f111212f42f3879710b6207c1a9485b805e21da1a7c0d70ce619541b6802f0cee01540a2885b069e06a40d581b903fa15544e0c4c70d0d216e017867710b60152447c055005e19dc0168009052a00c41a9835b06ea023442dc14508da114a41cc0d70ce6207c2fe87ad11f9207e1d0881b90be1a1a02ac65900aa19ec232867e80ab196433f867b0cc2072c25f85ed0ece116c06b86730cc2072c25f85e50efe179c3cb80550d0e131c42f88cf076e0ee4282881b09de24d43b7481b80aa12643a6402f805e1a1a40cc21909cd15b62b6820a8f93035c339836506ce00c44c8866c8abf078c1c0808905590cee1b6883284af060412b420983b601cc43f84b70b3100be33f885b01ae19cc01785e50efe199419d8683098e08241fa87cd0cf5082633f8045008601043e488ff01ae19cc104865506da00bc2f3879706761a0c26388d30bde16dc2f2875500aa157c23f802b0a0a164c3a6811f07ee0c6c210455f81ae19cc26388d303ae015442f83b70a0a1984009874c8677082432a881f0cd2018c03082130cc2206c01785e50eaa011402180410f9223fc33f81d710c9082640f8669041219640f2855f0cc10826022804300821f2447f867f0676207c2638819111e20e4336802f0bce1ed402a894b033206744d4807704110cee022804300821f2447f88390cda00bc2f387b50f6619fc33081c1067606722afc67f008a010c02087c911fe070440f8669005e17943aa85e70f6a157a41cc3751071157e031806100be22940ce81fd00de09c42af80b6907300bc2f387b5008a010c02087c911fe19fc0188838911f00bc2f387b5008a010c02087c911fe19fc06b867306ca0d9c018866d1073223c0ce806f06ad00be022804300821f2447f867f01ae19cc47e8655005e218425f888f0cd900be3e4867f103e19a421e802f08ce19640f2814b107121e61c080c08f9319fc42d87c90d0611e44e0866d103e19a433f87e101ae19cc030805f06ca0db443c49c18cfe) (ReplayFast.packedGroup 6 0x268a323c63d0dda1bcc23c8646944319641b18563022e281e02882468cb30d8c32c839e81a307bc28e82ab0bd200240688a07073e04645108a28944b06445124a2182fa05d45134a0783de0bb415882af0506281c4fec3ed045e117c20083eb01ea03c450589fd037211c406087f6940f07bc28e85e9001203441cf464789aa17f42fb85bf0efe191c21f89f909e10346075811301a124363c781aa861f071c25f42598db6073434c41ef861e1124503825903de2434273821304892436187829b121927de4238060921b0c3c224825903de281c117845f1422096c1f6840108162744003800509e6178c00585eb0c161eb4430425b8ec627dc1cb41ef80a205d42b18997073a01240f780c90526243212cc24104b2138412d84e693df208c39a4259940e091c028856304820c3c224822f072e0e741f68a0304b227ba509c63d144127be31e845f08de284a4c6c98d0ddd22ce45984be921b05c401c462f80c21bfa187c22f0506117c503890d061e033c0f784e713ee0e5c317823d14220fb420589d1000e17cc4f785ce8c5f18bc486830f019e281c122828d0091287e24984f893ef158c13f804a921b18bc50389f7061e280c157890c941b124c3644a098dc6070436749ef88f227ba4fbc62f13ee281c1ab8a03061d281e0278a1e93ef0d9431e822f0506117c50584bd0bce1ecc4fb8646940b124c39a499b83c6069a317c51d133613843178a0509fa09124cdc62f0a3a2814117828308be266c1f6840b000a1edc4be89fd08e2072c2a5499b8a3a0e5a317c62f0a3a05f411e8175073a0e5c0f784e7140d1d16266899a8e7f1cfc36f81bb0e011cfe39f8744940f0aac50449fd9422281c32384f30c161eb425f89fc8c5f283428e8a05145618bc2058396945714741ce462f800e0014317829e9453102c0034a0d855605f40ba8a0d144f0904512c4fd0961286e26686f4941b14745068396940701a45014a0d845e0a0c22f863d1419191e323873c941b282c117828308be286c506899894471bf410086c6930326043054a218bca1dfc27986f49427284c2798781142d287e08c81130ac60e6250ec9bf097d1dae39e87310ed6286250dc731141a1cea4ccc72b13320182508c4c91421286635c89b10e09285e3788a15914612fa509c6b90e761b3c0ea86b90e6e1cec3ac86e28c7b18f4508c4cd0e79283e28084b0941b0fb422289a90b761dfc279879f8f3e1c4a505c7c10e75282625884010a05281e2dd85c10efe17b427984bf0e75281608c81130731280e07380d094031dfc03049ff8f66111437649ed93da1c2a4fec72d0c8a1ce24fdc1e112ed1f0639687330e7201843e086448ed71dac32349f793ee27e44d488fa93f3124c39549f789e2182c2df87ad088a12f439649f393e61cf24fac73b13521cc24f9c73b0d721cc432680630d9d27c60c6817093df13cc3e0843e93db0ecc39049eb899227a63a784d50dee0ecc37d491981c60efa43cc3c112fe0df41948501123221e421943938a020e4a48bc46b122d1e7e1b384010e51181e27f879f0c0d274e280813903c2274c13d818b0fd6279e204840713a1274e0f08379027214044bc821f064e249421c802d0812101c4e8818b04f2274c25849258a0224924afc22912bd1dd62f6876708b20c142f28755036606bc15181050ee90c3e187856307390a0614582b705c20a024f2c03912f2271a4f1c2ed12f11fae19487ea93c30dd44c849df86ea276c044835705da22ac00089dd828206b24edc0891191276623c880a93af154412b49d5840209424d1c1750961247627089a31239274e08c831702fa274600280070bc1273e47986ee939b00e414e835293970dfc44c8356913b051c44e845493930a9c1b145b18b62107a4e3c085034d271610c8819034e02143e149c383961b6a4e0c36b101d25e6110821f0071240610084c70af217f430582510eee20044bc80dd120126fe4df8691038e1a324dfc1db039a1b4a49ec43b127a10c24d7c7fd1346138c27083dd0001266e249899a934f139427089a3890e00024c9c11b0abd262e0fc811301a52626108820f0071261e10e821b0071260e27284e1043a122a160c2c10eb924de27d893692d3070c4ad49658a7e1ac4232872a8a7f118423386b2805b00b429f489d805a22724a5c02d131524de0168986925b00b44c14001805a0002245c02d0915193e016864e800b00b40024007805a001a2abc02d0aad22ae01688aa8f9700b43e548a9805a22a23fec02d0ff91fd601687f48f8700b43e1479d805a1e723afc02d0ebd181e01686068f1700b43c547f1805a1fc22e8c02d0ba11dc60168770804700b40114039805a00e23acc4650eb212fa471c461087d232e01683cd079200e2464c37506b122d6077897682d705ac0a547b7805a001c2f1444f805a0514227845305de22723c7c02d131108b60b580f7045918e604281e10c7118fe1d988748b8700b401c85d105920e5a24ec49d0c7d152e01680070b59092e033809c82a706f423184450b76170c2c587550a961e3c22c845b035e06cc0a98199033a0c14082824b01be149c3db4899805a0f4c1eb80388997223c39e84cb0e3d223e26384cf0e39220e016829b11ee1134229863305e205b401c47dd88c20e8c19587dc8cb3044432c487981da04ea437c3ab10bd21b626684f29073)))) (q (q (ReplayFast.packedGroup 6 0x10fa031c4cd00c611ac22f85e30d661cac48e8859136a1cd448c87f109e61bfc30587ad1361216622f85e710b124763958679099a117c42c85e70bca17bc3d989b50efe16dc39a87f10dfe246427887a9135e1c34416891d0e460fdc1b386230e9a163c18d88df0762049c211491d878a13ec48e49af879626bc25280d11221246611789ce90b312fc0e586dc8bc7117c42c891913861fc422485e30d49270e46186b6923311240ec81cb12321fc436949198e8a24644618680923328540e583850f661e5c41284bd0dc2191443a883105b6104c19e8918918726d450a485988d61ac4249845f138621620f7c1ef06a522f628087eb82721faa165c21309d1018e23589f108be0b2c35986c90e56018c0ea847708f612fc06885e70f6a230c38687f10d921acc0ea88bd0e55230e1e5835b1186139a45ec6ff097e17943bf85e70f6a1ecc33c84cd1492125c51884f3046a239c45e4a31892e12fc2f885110bca1dfc2f387b5099a13b451880ff07ee094439181fd078a13ec2744a498dfe12fc2f2877f0bce1ed4266888711360424524413b8216039409d4a4987da28c41fa8723078a13ec51ec32906ee10c2518c8e711bd0b2e22f82ca93e311ac4f887350e5e1adc50286cd03aa25624f8c46b08be27c250ac5c7104527c650a85e70f660b2c404872a93cb0a9400d489d806e2272483c1d903b61a22459c78b13e118362ae860c915f0ddc1b14879915e1b023ecc6a703961b42107c20f03e51f062e984748f6f28f439d4759845e07ea330c7d909e119660f089e48c2b00143db434d86f20e4a12dc23d04b50b2e4128a14847720340304105847604140d942af8596001a154c0370cc103a63c0806081a30d34235851d01d21d6406883d10c2a0aa415786588c2b03a406885d1043622ca068c0e9069a11ac3ac8615078e147415782a901a21962155c70104021b2a068c0e905da0d34235851d0eb2185415782ab055203441418363073e010c22f839308e21dac3e08999146e18b450a442f885e09da1a6c28d0eb203a41a680d110f207ec067875f8036005c1b1475981d2034443c839503f5192636c83b30da9096e0c5827681d3096c13f80e9072d111623c86ec81d3096c13f8009088a19241ce890701d2139a325c3670dd51926068825b088a09fc147839d001219240728033120e03a446583ed0506117c3ac84710dea0524378875f1462192a3acc4a908be1bc40dc8758948f28cc277444584b60a2c12d827f073a032422280390436139a51ec6df04661c024cbc6fd0faa1b6a459c0d103e51d263a485e3838e072c354444584b60344222828b146d111612d828f14220fb4068828308be0a2c14684710bc611140f945df86160c5c258444583fa262422285de8c97133422245e38e761e7c4fa44459166179c3d984451479177e39c8a3f0e5909f61cb839b05c6032401c425b90f209f422f825b07da23844cb85e30bbe192c52185e1092629162668886948707042fa41538d0a1cc435c86cf02a61b8a314c6ff04661b7213ec27d10f2034431449998db61bf41198998948308344fd4a3b846628e623c86fc8c530a5c51b427d90f2034413e82ed146d09f651d887901a228e44cb828308be18a413e4a3f8c8a1d2c4184a3d8e5a1ac437e89f9147909f62f1800b0b9e09f42f546698e1a1aac37b86690da91f0638087c104661b7a3b5c76b0e7518a643c80d1147218a251ec1d9110d28ee43c80d1053228da51cc2e3146f1e3c0f94a35809e280a513ca270e6921e6235887893230dfc4c84a3389261bba518c1b9035928b63798a2d0dd528be36781d30e0928b61d986e6945709cc13b81e50bb11da63b484be945307b43124a2787661c8a50bc1c103ae1a32509c96f017a079409f406b80d6005a505c1410349019e03380168ebf1d7c37849ff8dca08cc36849fd826225d2465c397022a0e7243cc28308be27fc2e3898c822b0454501475f94361d7c25f47598eb212fa3afc5e70bca1ecc3bf84ef0dda124c322873486d31c9434e83690e1d1d662f387b30dda1914379458b93fe179a0f7c991072e07bc43c4449892625620f7c04f0ac50346068828f03dd0ac60ba817083df034414681ee84c31b6c0e086c683df09840f783c508e20a0c3f8845f045e0ac4396873b0d6a1ccc36f86690e010ac61588999135211142dd85c10efe17b4510862f13620d9c35742b18e621ca4389827d86ce26a2130c1ef01a209fc13e82ab08e20abc1d0828308be098430a839f05620e4c22442b1845e282c3b5822f133211142dd85c10b1617fc43a89ee84c307bc17682b1055e0a0c4fe40d188e2034208bc19102e10346130829b03de09841e582af01a208bc141845f0552045c3ac8a0b13e6285431689988eb3232c10789fb03f20e54224c04306c5045e0f782ab055209841e583c1055e140c4d18245022e04641b1426183de11ac2f4424183961d62068c0d105361d7c0f780d108920bb42378a130ba209841204a1387da08bc22f8a271426285a513c40101ee0faa510c71300c21c3207bc0f501ee06aa503c04f140d1d7e3af829b01a11d7e0f782af0552289c1e88a2084c31d7c3c5826502e1097e12f82610871289e51383c71441289e17683eb01d60d8c08b839f048e01442b1464792f2069a068c1ef01a20f2c1d0822f0506117c32349a382fa) (q (ReplayFast.packedGroup 6 0x12fa407c833101e1a62499c3811265057e010815e8e831cbc3b986b683d307a40ae473f8e7e1d0436547c9942e1f2434548d183ca23422bfc787097d0a1e143857f05a129be16d82d5083529b601182b694d7063c0a081648c5718ac419444f83c6113a534c9bf0981299e39684790e7129960938250827f04fc07680f106ad298e38182330dc1183626684750c1a226a157c051009e0abc1cb4a61842a07e2463c8c70f95297e3058060947728ec3f94873898e21ca0a5c16d02951986263866094bb03fc1284a1588c6285252dc6750eb9065625a84ab02ee0652525c14b135528de49c8834945711e43634a25912218a42794a1393ee20d2149c2930899214642884f09187118c46148b1890622c24fac033028e1dc24f9c1a700d207e24f1c78f1296069c0a380850071277e425895a93a706ec4ad40e7898e039a44ac89509ad270e0a289ab82ca05840b9814c92bf06340a183e492af0a6401c45d587060ca42ea47c7864a1f1a4a1c077076a0d1a3bac4630ee918e601089428443088431c494983c6277a3fcc4fb12be22a44d3460789fe181c3fc878a928b06fc40e4621898e18824a1c381142508261b5820880c7061c0314941847a07ca31cc0330c711e4e2678792925b1224512491988c2130a39fc1970e7d0b4616882c4805b05bc01643e583ca0f92446c1451291039e11981bb01cd20564a2880081cf14b4480408f902a2402034c06901ce023a174c2f105d212d242cc16d0349215e152875e82f305e40a645d1800a174204ec009013920ee50686ce906f27e439841bd837a1b2a3fec14708a91e7e16d89188ef70aa41cd476b92fa0c3c018476383be191a2f1c18d04e117863b3877a8ba3001c2e745c3826e10da2dac099002d155641b8060894b0db41b5870888431b141b6868a883f050401c4209877a082219dc72706da1a7a17bc72306da1a6a172c9db13c2278c4fd421d8e160dac34c41ef876e217a077c0ed01de069a068c3c3064610c2031c213047a28ac0fa400f88e207bc3f8806308d61cec0f786b90e62117c38281d9097e179c3d988571496018c37a80630e0a11ac39d800f03de0874394879f0e261cdc172873b0d72117c0ec84bf0bce1ed406842e583de0b9417b421d89f6296c37a41ef88e2018c37a846b00c61ae439e800f0e7607bc20f8729043a27cc394824907da1cc439b8685032e2904350833b06da07742f387ad0f2e132432680db0aaa13541db8962843b11ac03187310e76117c38983b30439107e200800e85f708f44ae41ef88d6018c35c873d001e0fb439887370e761a1422f870514ba28640ec85b50bce17b43d987b50ece215c200872905f607bc35089db12821b3a0f7c36d0f7a04a41db83b903de108217dc3ed0d0a1c4c3cf8285076608ac20d81ef8a0a164418d82fb1385003e0f787f1001d07be03186f500c611ac0f7847113e507be031873d001e11ac398873b08be107c52086a10c9a07bc394836d0fc1107e00780630e7a11ac398873b08be1c4c32685bd0bce12f41b586a113a62184394421d911a2182007c0630dea107c0078063043608742e885c30ec6178220fc0630dea003c20f80630e521c1439d873708d60b9417b8a2f0bc61ff425284e68bc7117c39d84bf0bce1ed4389836701a30344367895713e9034639d836708be12fc2f387b30e6220b436785ef0b6e17b43b387b50d0a034220fc4fb10750bde40c84a512590b96031870508d61cc439b873b0d0a117c1d083cb079e0f14389872910c20d9c2f385ed0bde1ecc3da87670b6e20b417286cf145e034617b88e701a2146a172c4d300c61cdc23587310e261cec1b3845f10c2179c2f687670bde16dc3d9882d032e0b940cb845f10c217c428885ef0b6e17b43b383670d0a11c435c81d905ee107c0938251045e28da20fc51b0a0a216429385910212107a17bc49508ae0c0c17b42e58d0a117c2b6822b024e108c17c831b0b1e034612185e2801f018c23587310e7a29742fe800f08d6018c3988a5d0bfa298439e87050e76117c264864d0e9e1b3c0688943072e0b9401c816d034a06e44ec40d188d6018c39e864d0e621cec22f80d10ed626ac1a9476b94be117c38984710e7a1cc439d8a190ed6179c19b861694c30e8452f4a5d88d6018c3988a5d0e75297e39e87310e76132432684d50bfa29763d684711431296e1e2892c91cb04644724a15899a06f450a493b800e24ea52cc989047a09da50aca150b3b1ecc2ce47db8fb6179a448c4cd1121017602e80590845295e06e825694ab064c0ef850112f209ca529c3b708fe217a031c47100c5294610a8a0a949f14043e74a4d83ca04e413d45eb80160ecc2f54a4b8796244217bc22b0836141417b8591083d018e52587f108d6018c39984930e5a1ad438085cd0dbd292e031846b0e5a1ce422f8a4991861cca518c4c70bfa1884480441f8e9a0c6c090841e93e311fc142874b136d273e02c805b04a9152e002854a93870bdc22b49b18002139a4d7c5ef0b6e179c3d9812906da0b6421182d511c525562c78954923b131c1fa83f70e9a14141dc820309b1246616f843e86c317c428885e70f2e080c1b084d891d31e5c3d9847f11c60b6c42f484d840a213242bc45f0506215c06848598a0a15b4474874c8c4321fc31041ef86fa0f040f745e38546116a142c28508fe) (ReplayFast.packedGroup 6 0x299a549c4790d312a460c88038951f17f42fb87ad0efe1304279871b07e21c92088c06b0222034a546c4bd0f322132545c1c102b52a261fa8497110d2a1e119800695070fec11a84f294df0e844ba4a63827214042d14a51884a179c25f4a43840225aa4efc283088d25164ef8578918320142a9894488370c1c29342f5871a106c53782f50feb0a24460831a802b064c19484710ba212d424084890f861fd42e18137062e239413b817d0029281e43f81610a36188431184f093cf23a43ae49d187ee22424c5c3f701fe10722f9c3731105033e26685f281970f5454140478196011a03ec07d008d01ee03d80468123033c023400980120242069c00901a50f5e08d843286ab021c1eb829b06a91aee531873c8a97262c35d450b93fe1ca219bc72311fa1a6a156c3770559020e07a83cb0106152a0b4c4b709aa0cdc21f40f185e209d413980f102d200e214bc3a7052d06ee0dd89010402142a4e6c089128d267e39184930e51262e35f82330d9d261626686ce891b260c455848d130925f626684d10e3d24ee2a184f085830b0c160491b906e1162216c42d0cfd0f661ec878a90271ab419586aa8b2f165c409404f809e013424d406d80da011a47fc1f9140d05ce0bd8173095909ee09c850104f522c623588b0891f0bc40b687cb091d237610686a691af11e435840eb85e200b4075467f9152089433f418d89ca063427145a7810a169a07bc0f709cd01fe03f804682bf11c40af46778bfa1eb425f424582320012089c1f903e6044c122429787e219da075c1f5041e03ac01c40818102011a09ec35306ae0a5c482898903e903be077813c8b8714042e148d1851a0aca449c8991399210e0418046894b022c1eb835686d312941b4480789aa1cf23d1c23f03e51e3611f80048bf71a840e686e2809318dc12c84c0808f011c024404b83be1ffc4bc85fa8093012c02480048ed70eac389475f931208fc13b41e982720e0c468415f82be07a230ac6870c1117d637f84650d5117ce2f2877f0bce16544cf45d7870600842eb45cf86fe246a2d6c32b0cc9113e237844e8b4707943d1457385de0d4a2a5c219131623ca0b0c3bb008311f442f4005800a0102029c7cd0932224a005c46508b213b412040058c2a002c002854b08ca12f42f6876713a200142a588890c2900c625e801b8206179a002c00513a1006640384c0800f074c48040058b5a17943bf800500c20102002c0150062001c00282330be9005600a8007000a1d7c2d185cb0b9e08343b5801b127618544e8800b11ae17cc0b085e50efe25f426381df09e6014c11787ff027a14c200ac007000a1d7c00d893b13a2077c00a801907e215cc007878c8ed7019c3afc615000e001447f8a4311fe185400584c10bce1ed4421875f000e00144e88615001613042f2877f0b46203444d475f93a2124c020463f899a233a2f5c37b11a1006e0038005003600541bb85d7865211c415d45d1832611c445b45ad8c2a002c0b0408f846606ec047428186820672005c00b06ca001c002800f0502103c3af42b586520ad2140c0410b5a0d9400380050ebe0fb43a289e6801718541b28007000a006c00a82b905760ca449d83670016010414d82808b5b0d9400380050036005422f80410c2a11842e882b905760a6c194800b06ce24ea0b0c007000a005400c84c1097a06e422f85d7006207640e980410b5a23fc2308161028a17422ebc4bd08be06e40038005002a006402084650f1a16b2029c4c7082200140038053001617ac1b385d7119e18fc41980408c7f131c2f385ef0f5a1e5c2db80db136e23b446e45d78c121e5c31f42818c2a001c00285cf08c225f400d8a51097e12f43b581cb038207341b285ad11fe0a042eb4a518c2a001c00285cf08c20a0c31642e785ce0bb421b4a0b838e23aa4ffc71307661cf21f1c223090213f427140f785da06ac07b835107c51e6e3cd84be93cb077c52849dd87e2133c27749c98c921b824d5c9ff0de922363f986e08c9b193439e48858e2e11e438e48578dae08cc37c481b8e060eac37b41f1842e07c23f6c4c710be136416980d912c51d8e38286cf10221cf232ac9ff09e117ee505803886bb06cc37142eb8caa1c7439383a30e210ab620389c88437138c270821b1151023e100808e80cf0dec03341a983260f820c3c1e500422212033c06703ca008405e807b030e215c1b141878042206c033802103ca02f403d89e50042079403388d1025e1fb40c381a9050300840f28067017a0224238888d0bf506a6207800f13560a0420f418d85e20f8a0c3c1e5010a02de09982ac80cf11c405b837b03ca008404280ab00ce061c15282b8830f019c145897900720634442815980a201340c38163005e09c204cc97913ba00e200bc099054a005a05bc1e50042069c0ac816304da02da0acc35d03ca06a40ac81a70ec609bc0a6817b05d50d760f280b7804202dc1ae82ac950b0c3418b8438950713ec4bf4a8187e21baa53fc2330afa0c3a07ec0fd035d0a1e143844694fb182c0e387ad11d529ee0e2869c94f311f428f477d8d520774348445788ae1df41874a77890a12ba252c4a50d260d9c34b4a75828a1142539c1c70da1192e32586e68ee31dc40a180388e8f071c3a34a7183a60234400487783fa21da4a7c94f04ed285e4b284be92df00844b7458b8b16))) (q (ReplayFast.packedGroup 6 0x194c46f8471065217541af83930cce273c0d4857908c2212c33a844f12e6196a0a5c0eb045e00f401d8027004a237c0a5866706ca151c32b803d0076009c01288b514b611840d4c65f0ef21eaa0a5c36501d6151c32b823d047e00140c981a90ce2140420383210862097c1e9804b116a11c406a814b02b906a62a381a90cad03ae01e803b004e009407588df119a1a1452f83650a8e195c34284710ef201642fc87ad097e118433a88830cd60d9c1b586710ca624dc227888d0d02196c33384c70402204419f8002919b1de401e803b004e009426085e50efe237c03086848f570c3c3d589ce911b151c531865681d703ac3f5c65f111a1a1411986670a8e195c335836706d619c4531865281d7151c32b888d0cbe1a14119866701d619c40d4c36d0ca604f60f281a881d7151c32b888d06ca197c34282330cce1fac0258a6301aa03ac09e48b588de220a446c6850cbe08cc33387790982179c3da81f303fa08340cc865a8ef31de433381c70cbd1de63bc865b0382197a3bcc5470cae197c0e68778910b11b43e248558112216c0a089ca8ef3019c329467f8cfe25d22a3c67d0a8e072c32f4547807600f4012802711be151c33e461b88ca12fa02ec5ef0b6e01722a3c4650c3505462a381508c3712fc3bc88f088b7116422d83050545107630d841c904b078413d48218e520d9c38945af83be16ba3f5c37d0f611f6e01c88990f5d1f5e1b580750b311e461be89748ec304e413d8321109e12cc42a802d09391d2e1d7879a84f3062c280813904f609e401689a28d071c4c081873c8cef19dc26a463b892a11622d1c36b0d4115ee23286b88abf00040d281ab037201bc3ed84c0855f0aa415744dd819a1d82251c7850f2e213425b8942891b1cf42648806888b11f42bd435188fe0d4414243e18fae21ba191c32305320af21a8c74b10bd0c4e54185270c4624a2180c84306ad0a7e45582291156051c0d588ab028e0f7c245835108a903de246829f11560f2c26e814701ee115214fc481103106c62698a67005f134c017864c82c7078c4e640dd846a233206cc0ff1549028e10183b90f3500be05185e50efe00bc51c8a9f09a620a444640a389a6036423880a281b3235c50b40a381462a6406c802f147221245498a9f09a6037425f84610cea058c0f1888d1456039c19a808e82c7028c54c80d906ce2a5c1948365005e28e44248a9300420af42ea82a5053e00dc5258101854a00841b2801700f602f206ec02f1472134c0e3888c81b300bc51c84d30f4a2232051c02f1472040422f8965014613040dc81db03a62a4c515838101b1028e08084bb153e11844fc867508ca259422f802f09a6028c2818637005e28e454f847d08ee134c4468a3b1052037430885050a22153c0b18aa102fe253412a89931455058e0178a3908ee06240b9818107c225340f18a2a81472a7c230896508be058c5498a9f08c219d423e802f147227e425d8a3b01ba14142a784d3111a20a430885110c16212c232818104aa028c0d841f7854a23420b1c02102c600bc54e8a2a82c702240f18a6b139504060178a3909a612fc25e81b911ae076c0e9836508e22a4c51580d98abe008404488b514d6251c44c899081a308d452e400380061362017c4d314ce034454b8a9f09a61934264810108c219d401785e50bde1dfc2db881f11220fdc06c8a930c6e11f454a85270772255206cc0d1152e134c3268a9f020200bc2f2877f11220fdc264881f0bce1e5c4b2847d00ce128a017ca9f020211844b2819308be034454b804901b2061c1bd83e500ce00840f288eb00a201340b18a99005e05ac22281f7021201ac03e80bc82130a9414689328203134c0688a97020212fc25e886106da2a6454982e514560704446410189a619344128a9e81b30124033826081a311dc280832912da134c06a88d7097e17943bf8101004603441f6864d099213bc2488a0f095624840c5800f110a036454c889906fa10ec4fe8137000a00e4189863a81ab14040c9830c81a3140454f847709a60c0446b8965097e17b43b3832901a2208449040d186020ca44b284d311ae12fc2f687670992193454f85e50efe014c2f3878502022a4c28084770a5e2a641b580d101aa042444380d90b45042623b810907f613c42d1c8850922003c255457b912228dc03040d588fa2a52068c52f1532134c06a803900e62584442837701a114be44c897e861b0ca434143018652064c28084770d05040628087eb08ee140409c830107da040454c837f09a61934264830d11ae221c24883290876248444c430d8992134c32684770a0204e418083ed0326168c2ef8a4d045e0464279888d000a182c4d187ad064e12fc4bc81c11455040609c850108ee0404180c45f12ca25b42d1898f061a05f424d4101917a0fb409c850109a6100426588850c9a03642fb85e512d612fc0fe81b90f22235a06cc32b075611f4269877f0a5e13bc2798923071a124408083010ba22a5446b80d881bb080c3b788730c2203742bd4aa583020952251ca9511a628aa239c1310a02128c193875e81b30ebc3cd80d908e60e42551c40d08160012550c4ad109e126a54fc4790e5525b622f896d12c92a7637e84d3111a19d451d81ba952f11e43904a9588f2296a46bca97152a235a54dc38312e92a6623c870a952f1adc54ac88d0396) (q (ReplayFast.packedGroup 6 0x28c21d8c0250a0d0e4e0128620863f009448e430b804a1dd217dc02512010bbe012862285c700944b142b9804a15b215bc0250fb90abe01289348513009449c427d804a0ec2133c02511dd088601283be8173009405c41e1804a22ea0d6c0250e99059e012852a829b00942934111804a149201fc025007d03e6012852081af0094291402b804a00aa069c0250a3d02ee01285048163009428d40af804a14a2056c353051a210a055c8f5108501ae1c18a6c80af11c41594033865616e2007c1e1001e005e09c837b0725003e00b897900ce05341728221001e083445881fd12ca015c25f401783c2069400b803700ce22c40a44017801e0dec0f080ab04ce005c097840f105e02c40d3401784ce003c1bd81e1006602ec04281a50072059c13880170232034c47f840e8067099c057800f0156088417280d706f6019c0f0809b081e20bc18580ad056606b40198039029203e4147806a806707840d6800f0066059c08888ff04e1099e057800f01560dec0a6806703c20d8c0d381a50cb20214056814702220ae44b281f90506162a057c1e1054a0ada055c0af026600e4097800f029a0784235819104ce09cc13e840f000a02ac11e82a105dd09f615380ab034a05b42ef4267829a117c25f85ed0ece099c0f9898c815f0dec0f0827d08be003c11082e506f60a240a681e1097e179c2f2877f0eaa02bc1b18093034a19640b3889704e102be0f083ed099612a411784f30d061c7a007c1e1015e003c4bc837b04420b8c18f8017055e00144a082e5029a019c1f183ed031609c411782fb138e00e217dc63d00660aa432e839d0ac622744b284bf0bce17943cb877f09e60bea1f1c31f12f207840d3865914061dea157c2e508160abc32c431f813610341b142fb8c9a142c40342e386f6078413e400f815e003a13ec2a5002f01ec2da80ba801f00dc1bd800f064a005c10684dd12820f8c55182b305da09f200bc325001e0dec0a681e105c602ec17d801705650bee14585b485c70c94007837b11620bbc15082b305c60bb446542ef8dde152437640af844202bc152807b03c2191c03381e111621892057c00f05f604bc1bd81e1015e062c18f832505760acc05882ef096a09bc0d3431f82660b940f0897907d600e40d3837b01620ae44fa851d119502ae1bd83630156069a17dc12f07c60bec057caa3000a0c7c05743e3841a0a9c4a08004815f0dec1b1800f015e0aea110c7f104460b940338220856f01ec0d340578bce1e5c02b422189fa0f8c110818c85130adc14484010a7d0a2636b853f004a0a24370847908e6053424e879b03fa27ec36a832b097e179c2ca8797032e09241f6838d071e1fb4371453f917a0ada24ec2b7070604e453742b785120adc1d089e113910ade14486e108f20534239879b03fa0ada23cc4c70dc511ce033834788f21a9215bc1e105121b840a689fb13921b6436a88eb0bce0d9c08186d70dc60d3c23b800f0f0a14fa144c223029a07843f886d70fd227ec03786d505121b641c182b685130cac1d183670b3105360a681cb08e6078414489fb068e1b5c24e85e70fe2072c36c86e3001e1e5c3c286d506ce1b844e489b708ee14fe0d3806f06960a0c22687f2868f27ec0a681cb0daa0cac23986d907460d9c0f0849d0bce1e1408183470dc201bc3f4449d829a072c23986d9093a1b52144c06705111276430847988ca1b72239c38303c204e41c9c39312e90a2610687d8829b019c0a686ab05120d941b386af027225d4144836500ce053435583670d5e07841c9c329072609e41afc4070812001215bc13903c213fc33f428980ce0adc35881e105121fa435b853f005f00bc3f0428980de019c15b8289029a07840d2814902ce1acc358883308c2179c3f08785104a1abc1af87f111ad0d7e35586ad1026235215bc28903c206940a388b10cb102d615980b5056d0a2603388dc84d704e454d414d80ce290435340eb83be26e4236814512f2120c46c405d91f2050c455405b8b0211e414440578dce1bcc4b586e8807b0134089403b88e2263a013c75d004b19f4013803b007a009402b8a5b00b6118433c405b8ef212fc2f287550cbe21942a386570ef212fc34285f10a22016c33381930cc6017434084fd04261d4c13b405d8ef2009c01d803d004a015c4ec8a5a80af1a1402b814d0ccd015e02e80570cd6151c32b846d01d612143e58899026e1e4212fc491093e127421d83ed06ca1e2427740eb8a02151c32b819301d6263c42784b503ce11cc331405780ba151c32b846d01d61de402b84c106d6194c0bd8667089e196c342865f00b608cc135857882f7064c2e8805982f6061a02bc32f00ba151c32b846d0ef2015c02c85ef0a7a097c33381930a021f1433185cb1312196c526865300ea0dac054425f8be214443bc89cf0cc608bc3f5405d80ba199c342814d8cbe1de44a2805a80bb19c42a3865708da053427e868100ba17cc335414d8ce2097c340814d0f960174335817386e60a6c319405d8ef20d9c1d9805d11d505362a3865708da03ac0b9814c84bf151c32b81a988da12044bd87fb0f16138a02dc65f0ef2016c02c823304a9052e14f835b053a00040d540eb81d6198a00ac0d5002a121c3c540eb81d6052c11788cc829703ac117865f0ef2151c32b803d0076009c0128365029619ac1b3836b0ce2) (ReplayFast.packedGroup 6 0x19c25f87910e3613ec38e8067098212fc21381750df21c6423286ad12261c1c1b586950cfa05ec361422582fa09120bac1750e3614041128477093e121c38e82650742128421b85c30862098c3e583650fc21c5a250c3ed0e3e05d411284870e3a09941d084c900ce1404248871b04be098c4434487893e128428084870f861e2c1ed813704ee10dc0be8119062e0012132c4c900ce05d4112849f094211dc280871b0cee13542fe87ad09820d94131843b150a10e401688e504ee05f40024263844a1c6c09b87a0844b1c6c06a86ad0cfe098c1d082250e3a035419485010cf21b0c13285e70f2e1ed4341862311321c7c0c8885f096a11ac0d84683844a1c74264871b0cf21b0c06a86ad03aa05d424888bd07da221c38f46238e0e1c6c35681d5103a1a52132c71b0cf21b0c06a86ad03aa12fa131c263044a1c74264871b0cf21b0c06a86ad03aa0ca4280817509220ddc38f843107da221a131c0d50d61089628082630e3619e436180d50d5a0754194850102ea0f544548707044a064425a845f0e32188c261836b0d2a04e445e826504ed188e0ba84910ea1098e13184e8896316742f3442d83262212132c17d06bd05d60ba8265085a188c356871b0e321194258826c89670ca423584aa89631c640ba8265085a188c356871b0bda1d9c444871e885b1d7438e87170ef21c6c233842c84cb099419389890dd109b603384bf0e3509960fe826508ee09b438b87cb04221ba2136c26d085b1744356426d8eba1c74264871b08ce2252132c1fd0eba1c7426480670a021c6c25584b108be09b40c5879b07420d7c21b426384261ba20bac6790d06098c280871b0e3e09942658175045e1044259845f097e17943bf87550dae0c760ad847884cb1c7c0ba822f0e3613fc1318a0f096618f43e1845f12fa04dc2e1843b07da0d9426185e50efe287c38c4263863a1ba412ec23d0f1905d612e8175063a001411f86e884bb09740ba835e84bb064c356819104c60974132871b0cf21b0c1248439086e0d9421688990e3a1c1c46d81b383661b5a33cc6790e3d1de638d8067097e179c3d988090e2d19e6033871b0ef2182c3d684c1097e0d9433c87070d0a1ab425280d50f431f2c3c8c71708c21c623bcc5010eea13243bc849109e208bc374820d0efa1ac4245477d8326077c139448b8e36019c245477b88fe02ea3bcc71b00ce1de4245c4bf0bda1d9c24547798e361de40c9867f0d591de622f88b68eeb1c743aec9370dd11d5e07586ac86031e84180474d83460d5a358c6ad0d0b19fc38d40678e36019c35681cb0dad019e34186d70e36071c0e686f900ce1a520b1c38102c62782341c6c30e36070436b466b832609ea29cc231035907a606f82e283671c640f4871b0e3e134c26585e50efe1d5454585e70f2e21342f687670f0a06cc29c87cd0c6b0c0c22e4539865e05340d68111016219ac29c885f05ba18d404b45158bda1d9c44441e98e361c7c2f2877f09a6132c3aa8a8b0df21c642f687670a1a0dac0f486ad08ca014c0a6851483d3179438d875506ce0dac34a8715110207a20bdc71b098212fc22f871f0dae1a0437c817b02791a0624e85f910220cd4073467d8e3619f425f845f0d021ab401081e30e32270c23087168d031c6c25f867f88ca1c6233ec67d0e350d1638d83450bfa1eb43d286d6868b1c6c1a2867d838e1b5a1a2c71b0982179c3c283bb068a12dc23e84d4868b0eec1a282dd10d119e638d836b001e1a5233ac7cb122d19c636e80eb0a3519b6483877c8cd719ac1d680ba8cd71c1c333c3bb0175198e2f387970b05197e11982408833076423284bf0eae26f220ac1c70466106420a87d48833182c30887ad0a22130420c82508cbb06c43a7465b88d60a6c1be83290cb20af40a180228cb30df444c88f68caf079443e46538bde16dc2f2877f1315191e19489750c7b24b4454462583262932253c271094e09d22a1c54310d9188e280846d0326231c4c7462191221aca020c3b70081177e0dd86d48bab2a0c02f814c8b7308cc36a4009801216d22d2c1b10eed166634385c68b17049c01345818b6615fe3cb84dc837708cc0dd4579940a116213fc27f089902f603e85b5017902de04380b68adb0f7c3e1453f83aa14fa05bc1e5016d15261a9828d00f9058e01081e30b4e058a2a3c0d70aa114fe233857e836b14fc26984cb0e3e1c6c0ec84c10bca1d543bf823509e6041c0da86d68a7f10441d8871b03b213042f3879709a6132c38f85e50efe13cc0b0871f0e3613042f387970725122e411871882e70464336405d88de244c0b9848b00b902ae1b880aa8a57139c0b888aa85630ac40f94451853a1142294c08b0ffa00e2293c46b11f1149615c82508a4723cc374452186e21c9a228c48308a112660e084990bfa17dc42587ad0efe23f45458167036614dc04b451f88c21f8228dc8330091141e48d872a8a0b259433b44dd83621352254c73b0e62256439b43eb8e7220c4396438f88fa02c20dec8a30d6a06f436f40ad815a0d5a1c6c1ff14c904ae2d285fd071e0fac1c64025804a04aa24ec025150d1116012844488f3009440b4313804a0c4a160c0250581106e012841a8473009411c4473804a279a0ddc0250375103e0128a06800f0094003408f804a023a1f5c0250fd90f8e0128a7881cf009407343bf804a))))) (q (q (q (ReplayFast.packedGroup 6 0x1721e0c3c100b9102e205805c858f0b1c02e444389a62844469410183c60402074c4c901d10c4e26683128857286c5234427899e17520dac4c903691086280876080930124396416f82de216220dc30f0c8110561be87da85ab11b43b840cb853e032a0e2c2d50fe9029e0e280a6856700dc459405b85ba016a01ec7a3007901ae03582b287ff133c54140f7843203da1feca190e7502de1c080b683ef0dcc0fb40f1805a03c21aac38106a9005627f801487bf11bc4af409983be026219dc33b0e710f761ee892e873f1f0c24743998c961bc2130c2610e590d6e43c870e868b282439d4337945e1cea187c6510e750c3631b872c85f3228c35a42f787320172178c39f00b90bae48b86c085b7245c14d83810c661f2a16cc4af0956062c28142d78116097a136c26d14d10a7625f84c108c20cdc210426d8a36130433881cd0d35099636683a70d89049e101812710d5098e23082f684bf0dcc1ab424f88c2202a126c7a50db620cc36e420b84162782122c9bf0dbe29ec380422d8e721cb41558a3e84430a0c221420b93b60bb4088885b12921e3c11641d388c2088436340478dc61cf43ce87050d421cec0e380ef0e62074c36781530bce1ed43b2804682a71cec25f84610e6d011e35088c9051a1cf4350890f11920a0c1ef81d301de24dc2da806d008e1cdc31c815283a703bc398879d0e76276c10c8111050619443168a1881df120448b40b3816603ba0bdc2f10ae504fe090823504a101764be805c8217042403e85b512de01b4085813e8297063c0b840cb86b6052c14e844b1361019e05d899c80bb05ec361805d0e3a019c37c82010e361c7c065871503a6105436b41d381961c5438d817b0d86017438e80670df21c7c40086d70416126438c40e983a629c426083b9076e17943bf80bb01ba03a2105c17b0d86019c37c805d0e3a080438d871f01961c5436b8857082a21ca02ec0670e3e05ec361805d0bca1dfc105885709e1082e38f84930e31017638d80670df2074c065871511d612fc38386850d5a01743c8417b8e36032c38a80670df205ec34a836d03b6082c2f284c08417019c37c80cb0e2a05ec34a81290e36076c1b6871f0efe0374105871d0982179c2f787ad0f2e16dc3dd814d048a036e06d82d70161082e3bf820b045e148a105c0cb0e2a019c37c871f01ba05ec34a84f309e21ea4126820b0e39093603386f901961c54094871b03b60db438f84c1151e17bc2db8245863e07be16c81ee8417019c37c80cb0e2a04a438d81db06da065c26984c10bde17c42db851104a2106c2b4858f041600a4071831b084505ee374871f0e36019c37c809f0dae215c0bd8219048a0444356865f0e31091638d80670df2071c38f80cb0e2a1c1c50585e50efe1d5406e87a903c105ee38d80670df21b5c0e3871f10ae032c38a871d02f61c1c175836714162a3c32985e50efe1ea4207417b8e36032c38a80670df21c7c42b871d0dae071c37489e113b60bb43c781110d5a1a14136817b0bce1e5c020831e844b0dcc48542218702242a0d9c2f901b10636090858a82af107400e824d02ad0446044899a80cf019c38c40e981ca0fd40d640e58bce17943cb877f015e13ba033c71b01ca1b0c065871502221c1c1b38067045e1c7c36b81c101d21302033c0670e3a044437480cb09fa084c0c689710a250446033879d0e3903661ff81110b55019e06587150e3e08841fb80670e0e03640d985e50efe134c265881f01ca1b0c2f3879711a606b402080ba8443019c38380d9036617943bf88910e3d06ce38d826d08c2244c38b40d98742019c38380e50d861b5c26984cb0e3e032c38a81b3119e182c3d680d883670364065871b0e2a179c2f287970efe234c26a881f08ee245c239871680cf1c6c03380cb0e2a23ac07286c3049206ca0a4c20d0356069c0ef8148836b0edc23e867681cb1c7c072848a82eb0e8426e40e58e361c6423084650eae1c5a06cc0670e36130425f836508be11844418716814f047404a80a681971b5c3ba81750df21c6c06581c701ca1b0c11084c10bce1e5c2f2877f0be2144438f8233099221fc3d487d5082206d41a280b1017616a42a780d907f9088638f875d0e3a1324065871b02ea1be41b586950cfa17943aa877f082208cc3ea8479020e26f2072c77502ea1be438d81c701960394340871e81cb05d437c82010e36071c3ad40cb8e321c1c1be832901961c5c235829b057a039434286ad11ee008444c865b090a23e2072c46b05360ca41be82b30542019c38d84bf0bda1d9c41a871e8197039438380cb0e3a1c6c38c84610e36019c4ec40e58eba1c74033871b0e3e223c0ba86f906be03941f6822508be1b5c42b87d50c16182430885bf0f5a1e5c288824f04060804361867d0d2a212434286ad0442062423b824484431c1c38d841109aa0e84110891305b61c5c4718718849f135c127847702fe0916256842b095d08963ae80670e3e05d41f6885702f507c626687d482f71c6c447880281cb0c5c112871f01ca1ab40ba86f90e36076424883ed0d622912072c6e902f61b5c1f6849102ea215c27b860b0f5a18243cb8317099a1c6c0ba86f9038e1c6424d8177061e05d437c871b0922118438b8937061a1c7423b87cb0cc21ddc1d086c304be03940f8417b8e3e133438f849107da1c6c277860b0f5a) (q (ReplayFast.packedGroup 6 0x5dc002840306220e5a021c11300c61bc403581850a021cec47d86df08ee09fc02183c3078e262401c819100aa117c23687330596159202ac501109e12d412e842e80871b7c365806b0e76044c03186f1036e1c3c18b822f03a207ac34e80550ab21d9c39984010736010c22e82a1115d08de0668405073507ae280813903ea08dc002840503d610dc1938988846f04e4280818b14b20de449241f58642100c21b41d180d61cec36f8317046e08bc365811300c61bc40c286070e72140423b81fd040a0e3c0a682f303a204e412d800503d703340fa41d18a0207440028395026207ac13a41d1831609cc0e881ea862f11dc03186f10226061413f86df0e7623ec415427f8d96140436f81bd037e11b40c9869d109e09745314185822601ac378806308ee299c1e2825282271b7c089873b0de2018c0c289370e710616365817183761c02089c06b0de2018c0b883c3078e1e3c089803882e311dc03186f100d6061453387b70e7610041cd83970e6623ec030860b0b921164048845f04fd044e23b80630de201ac0c28a670226051c0b84185878a2062035c06b0699044e0c2811280d71bc4035873900c611dc18ac21309fe138a173c25b000901ae0db870f0656018c23b81b10e760dd41a68501062a0b9c09b87330d0e171c22e82a1065212d4035819112ad0b9e1a68063036e1bc438781b106ea11dc195873b062a1404173898904b612cc24d837715090c562cc807885cf0c9c28084b50956062c0278005062e0c54173806a87530ca42ee434d8e7606dc38788fb0f6e1cec195834c86eb1cec47d8374872b11b4280819302621f143af4375836e1c3c195806308ee035439d87b7069b185444d430992f20c9c1a642e1837e1a72166c25d0de10b2e117827704e604e40f542b393121bc20dbc063036e299c149c9370de106de1aa8062833f069c0d5814503d9018e031873a83070aac422407b8426138a031c1b70e1e018c396872508ee23ec03d81830de2067c05a87390a060ecc159818905260742159c7250e1e23ec3968183016a1ce41d98113052707f43db887283a311b455084ad02fa07ca05ac0b508da00440e8818903920a4c1e883cf09be112c01c429389ce01744c382e1095e05f40fd41c9872a02442738293130d004623680110192024413f844d05aa0bb41cb401188da0e6c17883d1079e09fc166801100720c240c78a76833f11dc031872d036e01ec0c186f1033e084c27383d1079e00e40a182b2833f018c39681b700f61c3c39986f10b961b2c0a788fb0e4a1ce436f84cd0392182440f88cf029a0e3c426820500ee17f42fc819e839311f42668797109a0f8c05d85a10392207c46781ac8393182c2e4846908b1060e39983750e1d01ee47d84cd00f605463db83a8816b260c27183cf130d01ee031872d0de21ccc35a80b50dbe01ec11b822f049206dc38784cd0e4a11dc0e486cb05961ce41d9840d02a201dc10281a082a311f4266838f07c6035c0a685190aa2207c00e818302a2182a165c3750595103603a84cd07660684102838f029a20743ca881e8393257437840b58dbe1ad40dc81c9037a1a7445889e280f71ad439986df11f6133403088510c1606e40e481bd0b921a74106882308ba278c0d3845f054202d403d43a98dbe1c040e1885087271334277806107da08bc1cd81f50792262214ac29508990e46030873281ef03dc37841b780c61cb423b8916821f0e4c030409587a2025207dc73f089e070a03cc45f00f102fe15f8396812b0f3c01c407990461cca031c43d14ce1bc4031822f117e1eda031c6df00f21cec47d87330de2133421e8a670e4a11dc04a83f509f2182c42585c909ea06dc0d7845d08be118c04981b905421ad403182450e7e0dec01080bf1032169c087836280c713f40c980631541025623b83750722133439283f709f2182c42580fb09ea06dc0d78463012602540dc86b50d3a0dec01082cb12110e464fb813f82ce161c09f43758e4a0fc41958064859713f409042c3807202445304291899a037417784f084a713f416541d1881a102c002412189c613841e7878a80f310f4533870f0f3a10f4533870f08ee01e409086f0822b0e5c08a805c839f23842b18a35073504861e584e707ba261a061c375121e0d4c148807c80f3116c21e8a670e1e1bc4392873b07e21c04266847b08ee0484277860b0bf2030c1d083a909ce206407c81fd0d9614d40cc819f03a201e2061c6f105860fc426684ef0c1216541c880c307ba261c0fc412188b61bc4392873b07e21c0421e8a6708f611dc39988910c221444090818d07e2224430585c9099a16c418d858f048604fe151845c82431c041d083a909ce206406b80bb03fa1b2c2a881ad046a048409f8253039e060222dc8fb0e75112e0a1814a86ab112c1aa86748897196c32c84850a4d0bae36286cb06ce0baa145c7c914c606f20e1c7470dbe070c35a40b585160c9405a4135826a0f1c21943e988c6116a093c3b9024d0f9e19b8762870b0e141f3439d870a0fa202ec39d00b90e5e1cb805c87370e6c02e4091812201721e4c3c900b90f361e6805c87a30f4402e4395872a0172064c0c900b90336066805c87970f2c02e42c9859201721e7c3cf00b91036206805c880b101402e440388060172200c40100b90f1e1e3805c878b0f1402e43c38786) (ReplayFast.packedGroup 6 0x2041d080270f7902061ee898706e624441ab81c1051a0202013c5f10a221cec39883f307de1cdc23080ad004e1b8c29c88a503fe02ea061c05d01861c940008701006a0fc4076860b10961b2c38089d30dbd03b626687d50dbd030e000873f018603b430587ad09820db4000805d0e7e12fc22f8a1702160a7434c410b86e6042a076c03501860fc42678a2481870174043c7210e4611840df403580020f2c0438373122200d41ab40878702030c1ab8987010e0702013c38d004d02b61d289ae81071bec3ea86d880bb01741bf83d50a92173a02ec3d506fa13ec194893d087603b41ab4035920a0172000c03507ba0002022c11506ad00d602284d30106027c0448381015a044401a814b07960d64141818512ca06fc0d180470de9068e4b28793130226620c2c22f11e626aa041c083006a052c0de88aa8297020c12f40ab88c21cc2041c0ad006a02ac1e5856d07ba01140c280830dea022c01c81a30c161eb450b81410295068e0d186ea83831f0c27340ad87aa02b208ac115039e0d4a0dfc7290df6267c53f86d8837b06ac0a08a2883470fc4215417f8f121e4a07bc9ab0f26267c32a40ad86fa02b2065c30100710116022873a81570dcc056404585261c9405583cb0dbe1c043ef860b0b7e0114021872d0196277c4ed40cb8dbe1c0439280ab07961f7c3088511115615b411980450e5a061434e812904aa05fc114873311f6173435a81410a5502ae38081850e4a1b7c11983910c2214444f0869d025209440fe84e705ae1f0a022c0f7053e02ac022403589020a7c4d880cb09ce00d401b81a30c9d06de38281d90d71061612281b9030a06240dc8245030a1bc20c4ca730dc9061610c897682bb070c3a4870082b319343a7873c8267133c1f88886825f0fb451e41138de222a424484fb0435030608980c10f86121c09b83770c8d044e19484fb099a010c1e283d511521c3c0c88489065612d4303845f107e1cb2060c2530de102e62368a74813711c40ae407d875616b2026c1bd0e7e064c02680c1036e06e42388059027a0f94257817903a20c94004816b03e61bc2004c47107be0b6c01c8133001101b6097809a809b06240e086c900da07f406081b7037a1cfc0dc8193009a117c2308261004201641ef818702b212bc0998325007101360de8189038201b40fe81b9036e1cfc0c9827b0d8a1b2441d875110c201341ad406d831207043678a0d030a02e422f81bf0312070436780c1036e044c50886cd00da1e5c26c83a104ca09bc277860b0f5a084c14a807d03a61b2202ec39b11c20172137c1bf08be06240e080c107da1af4137883904c109be14a810e80db06240e086c508be1b3c06081b70bce182427786bd07e2084c14a85b5012201f40364213897606240e0826110661b22089c1bf0f3a1cfa05cc0b90e7e044c2f2877f0312070436780c10d7a0c5450884f1045e0a2a05cc1130bca1dfc0df818903821b3c060873f0d8a1af405c86cd0426139c4ee83ca817306240e081130bca1dfc36786c50bde16dc2f38797036e027c39f8249098e135c26c84ef119e0b7c1dc84130171044e0df826f037a06240e086cf0d9a12f41b28a11018206dc39f804d0516140409c822f10e61dbc1d08609086a1e5c1af84d702fa044c0d8404d837a1cfc0c981b708e202dc0848187009a09c62da807d0c7109be0de80c1036e1cfc27e81eb80b200ea0dfc35b037a06240e080c1036e1cfc0dc8193037e09ec362836703d6284436683b309b217f430087ad0b6e12f422f86bd04de09c408d842306320164257426f837a1cfc0db81d104b907ae0c985570d7906fe0c481c10e7e06fc33d86cc837f0d6c0c481c1030a1b141b381bd0d9e1cfc0c980c1036e06e426383b309b217f43d684bd08be01640c3803b00a209bc00440c1836e06f439f81b90182064c0b2416d83261f0c27e81ea82cb0084238888b02da05920dbc1890f920b8436540c1837a11bc06040f38f9604cc10884a6818306240db81c1037a1af43e4873f037200840c987cb030e04cc108815880130dec01085eb01360304002800901e605620dbc6cb036e1cfc0de8189037e1f2c0dc869d059a04cc0c9827104221bc204dc09b0bd5089e010846f0b3507ae1138656836f11dc0c481bd0e7e06e40c9846d09021f2c24181b703d61b2c39281bf08421a720f5c1bd0e7e064c0c481b90f92070421086c4836f0d140de846d0e7e064c0288189036e061c3e441b783721b2c39c81bf0d3a04cc0db81eb081623ec330860d07420afc17b80c90de107ae11782b304e106de47d829683131b7c3e481bd0e7e06e409e818903d61f2c09981b702f2129a0dbc6df0f9206f40c481b90e7e07ac0db87ca83d70f7c02c8471027a064c2578325007205e40998271036f084436841898e7e06f436f87c903720624238802103260594139826102d606da02cc13d08e2064c02c41b7836e07ac36e42738db2008436f836506ce1b5408480bc83d71b7c37081d58362147a0e8c471032601440c341b7827a05e43f141898dbe06163e481bd0e7e0a2c45e85d702e604f20bbc19703aa0be2089c46d031212b2032c0650e65043e048839a80d717f4305810e80c70f0c1e3803880ab1404216404380c611dc378806b02260614021820d08d605dc1e183c7152201520bbc46b0a0208dc19484b3096a))) (q (ReplayFast.packedGroup 6 0x4ce00a813280bb013402e84c28183030400041338d961cec38787250d3a133c07b4121824212243e180950fdd005600a800081f7097413b40f78656165a06cc367006502e634981d70d8102d640285bb0aa6214a00cc32b0031025e0f689f2810b118437f4073934e08640a5893f0f85019602281c70345009e2678087132e020c15b8026808b1b541b386d8801712c4260400180160114000870f0e761c9403983f106560192039c00b0109004638486ab118a1c3423281328017002c0398481008a00040088821012e133c1b3832b0df61b644cf82331275025e41083690dee231438686d5010e29fc232860b0d56212c22789d305d500460058073008a000400886f51356286c21e86e701ee182430785950b6e0cac0a883f107460bd419587930746143a008c0730022179c005800109a2025c3188712812f002c2688073002217943bf804502a20fc451240878e121bdc3ef86d4802312042608a6903721cfc0ae89c513c60bb405c400b800201140058821073201cc2408045001600441b386fb0db2267c3918a7f016a1194357401180e6120400086f7118a1c3436a8a7f016a1194355400b810e01cc022800b0e0a1ca407d86cf0dea1cdc3718a0b0bca1d540e385ed0ece179c3da80d900221ae4232835d048211641188495035a059c13e85370f7a025a008c481002211b40e4887703f1036639b83ed03021ae4232835d08b2041c18380d88303120400840fb8dea01cc240881907420f441e78039028e157c1418454801701cc24084cd01f61cfc26085ed0bca1d9c3bf8a2503021b4c37f862f135602d400586a88303133407d873f098217943bf85ed0ece01cc24081810dba124c32a80b513421a920c0c4c10bca1d543bf8233105225cc36440fb81f61bfc37280730902086405a87430d52145426040fb808a0544266808700e603ec2f2877f144a01140a8808700e6060407dc8eb01f629a20c0c04502a2060436e818500c106062f885110bca1d541fb83f50466071c148854d03c225a40948aa482a31bec36c8723038e1e24414408780021c4c37b86d50466071c26085e50efe2882039c04500e61c94000870f010e0cac39d83f1099a1edc2a1408780e6021639d88fb0e76133438087b70dbe06f40a8860b1096021c04289730d95021604286f0810f1b7c122885080e7011400080870e0a1c4c394807314161b8a039c001010e1c4c2f385750bde16dc2f387b30002021c38980450e520d9c398870500e608ac0d2873f0d9e1cdc230882d01ae02ec2a8859d031a1b8c2f885110bda1d9c0c088270c7606b20d2c087034a030e0618704834b00040438705008a1ca403987370dea179c3d987130e62118441683670bde16dc11585ed0ece069409486a1010a1ae4058824307d106962f387b30e261cc4230882d06ce17bc2db822b0be214440e840738be214442f387b50f6600040438713008a1ca439887050e6e118441681a5143601cc39f898511ce073c06b818d0aa21b8c0c08827029a1254181845680e701143948705000201cc0db81db010a1a82039c7310e6e17b43b380730d42021435c86e30616106a0d2c0870e621cdc23085e700021c4c0d2873f0b3a1b3a0d2c0870e0a030c04386f50e6e011439480010e0a01cc35086e3010a1ae40c28240810b08640f1899b138a069404283cf083d01ce0cb871309a61cc439b84610252179c3d9882d0be214442f687670bde0d9c371807303a602ec0a78241055e106a039c1290b6e14f41da80730846029c0d941d38572035c4eb41d1832e134c479822f0a4906361b385e70f0a12dc45c85ef0b6e17b428687b511ce14fc01580d300ea26a445685930a320d0c0ab4087831a011400080870dee1bec37e86ff06ce22443c08832810f06340228001010d070e4488722810f07440e1808703fe282c36d41c38bca1dfc07641c1932e29f436d418d800207040c686f70dfa1bfc1b381c2831b070400081d30e7e095447585e50efe0634395821b90521b6a0c6c8eb0bce063410d862909d6152c12fc4610b39095639f870b0e1a08a6462895883a7070400081d103a608a2129c1db12b108a60c2821b84361b6c53e889a843715f40ff42138aa22a920ffc3671066282c36e41d3906e0636276836707ee0fd424982ef0dba06b42a681c71416179c2f285ef0be21ecc3aa85b70a2206342338aa5025207820e8c70b0e1a23142308a7f0da9073e41680b08387124c315418d8b1e20b418d818c83830114043418d831a09f421141bd8f6e226a0d1c6f706ce1bea0a5c21909c500ce2688032825f076430d411388c2284a085c1ff03310116022873b11f6011439d84cd02261edc000870f09f60444195812f0ce503be24b81e0808b24dc37a8111126e286c4d58001008a1b5436e832b0f710116022810b090224dc50d89ab09f6214424884b2808b24dc3fc804d008a286c077411590721b1a088c4fb078a100451e410b8ff20132077c5e50efe28cc32a40ed899a2892061c1c70dc502b644486a681030c4c058405d86562652023c405000900d606481f8800303bc00040278e6e18a43f24001804e1bd401386f10002009c39f80350c161eb4022c4bf0dda1184377403580ba009c01a8a81099e190a01ac373004e0f2c02240278002017426980c30d9e1cec38283370e621ca40a98047006a) (q (ReplayFast.packedGroup 6 0x187a009c00100221ccc39c872507661b2c396873b003a1ad423881930dbe004c34e8059016a008409e81e507ca12bc445817902d60c642f1811b0b02108a009c00100221ce403b873b0e5a1c941d9807512ce15842d98609002623b42ad8266803b00441d9846313e201dc2ce80d3017615142d986090a3216444768155083a06b408f801c8017013400f800b0d821c2c389800100221c44384870d08c212fc2f385e50f2e1dfc3aa8443103e11cc54586d480170004008801f00161cbc4f6872111d615fc2f3400b803e013c005802506ce1ca400083670e4e068c0478044804b004400f800b0982179c3cb804f013a06c44f4400b803e013c00583670e460004008846106ce1c9c41084bf0bce17b42f287970ece1dfc3aa884d00a601140ad84728017000400882490982179c2f285ef0f2e1ed43bf85b7013a213400584610e46289c39b8a530ca623b40ce806700ea0094211409d8002004426085e704be1cd2027c0010d9a1b1436781b1069d007e026801f009e1cb4399870f0d96027423186b501ee03540548477066601ca07bc00100221b2c39c8701055603840cd81a10aa60cc440240e180220cfc19a88148153013c399872d08c61ad438786cb01aa02e423b869d00ea06743c18446813b0044027801f0e1e1b2c04e83330682249a04ec001003e013c39687330e1e1b2c04e80a90d6a08b405cc0b501a902a60088773125616ec19a8804813b0004027801f06ca1cb4399870f0d961a7403a892b0d6a08b400883290a0203542e88477092220f42b8832b0542100402b8363086210e42f4810d0139007e026804f0e5a1c3c054801e816b064c0f2816481530004008873308c61ad439d870f0d961ce4054832b016a0aac05c80430c2502e600080110e020cac39d873908220ce44a985fd0bee1b7c3db884b0efe0c7205ac00108021ce428080d5117a28f423b869d074201d442f861f0bf902a600080110e1e1b2c39c88050aa602a415581988153004428080d508ee01f43328401074228f200fc73b0e661cb400080110e7202a43658077003e1c04155859d0b8e18240cc80530bf20efa054c3bb06a101de0088205077a01dc0d0401f80020044280837706521ce405a832b080228f445e843907421a7408d835100ea02ec28b85850b3a14ec2e380a907d2007a05ac00100221ce421288050ac2171c30485bb00a60a1405d81ad02b61b7a027c04f0e161c3411486c1022202e203dc2050f3603843b4404f800202d4397873100f60ca4027845f12ca0ddc07b836b0d3200842eb82bd054a17a413586fd0db6023e0738335011d03de1bb807b016a1cc4027896508be0ca439580f7022200842eb84c1057a0a942f385e90f2e09ac00c40f7800200443978699101e01d42f387850f2e03da08ac7970031013e000872f009e0dac34c8111097e179c3d687970dda1b6c24e86fd0a0222f409c840106be25ac0fe825a809f000439784bd0f5a04540188401117a013c36d41158002004439784bd0bce1e5c3c2869900ea03de4b08175018310041bb8329147a10cc1cd8501027502d603d832901ee0e0c05a80c108be259423084670042175c39b8115057a0a9436e85f90bd209ac31386fe818301ec07b8111018104561c183290d6611c401085d7057a0a9436e85e9093a09ac37f40b580021cd40088461016a044639f817701f722f42eb813d02e6298a07bc07b009a0304230869b00ea1e1c4e040d980a611ca060c011016b12c425f400b8022002a03dc115009a12fc2f3800100221e5c3d986cd022a1b1c0d884dd00f6025619e843e80f7000436386c903aa1b32039c011100a16ec2a98281088d01760088424809f127437e403b80021bca019c21101f5006600080110dfa19743974015819a07ea008ca110003005400886070001005600887f90076005439d80c1002100560088111002a006402780330d71013e00c873080670064367801502ee134401987128033000400884ff002a133c026804f0d461aac195832900321a2409c826b07060f641ed88a90c7a1f0c0c88a850936268c13b404f8022013c49b86ec809f004449b804d099e1af401986e6803301d4493401180760064008805d0de10066008805d002a1a9c008805d0dea0004008807300ba013c03d81cb003101ee02e86d080e7003c1b4405d800213f4039401180760044378807b000213f4240805c80f7004439d80110dbe1c3c365872d002a1ad450a8732802300043ce800109fa0044240805d073201ec008800109fa120402e86f480f7000427e801109020174027804d00330064373401180021e74008804e8033133c00c401180f6013400a80b5012a0d9c00840b58e621ae406c8712812b00544b284c30bca1dfc1f8885d0022188406c883680f7013400a87210d5e1db4362870900670cac23380b50065017603d8000809f000427e812080771e740004015800213f401d81a9002900ee00084fd04461d4c3e7401580021e7400084fd002a05b40f54015802a0da401d8477009e1cec36787310d421cdc0eb84610989013e00a803b091200040c9847109fa1f1c3c5805d012a139201dc001032611c427e87c70f1600ec55084e9009e05f44a7405d802a0da4099805d0e121c2c38688c508c2217202ec0150656133c02e811502961c8407b86988297118436e88c10d35) (ReplayFast.packedGroup 6 0x1b62020c06d0012010426085ed0bca1d9c3bf80e5005a02e406c816701ba04fa016c4c10bde16dc2f2877f0bce1e5c1d98185021600b40ad86be805b179c3cb83b30bca1dfc2f785b7021606144a8802d0c5d039636080bd01d21bda020c36703461b042ef80bc801301b40208193001611b4072860b0f5a13041b48009047a061a072c04100da031c072899f016a1b14391800b03861dbc11780090982179c2f687970ece048c02cc16100a30a2422e4009832611b41b481e5030e0164079805103320c9400440e586ce13042f685e50ece1dfc07280b902ce22441fb813e81cb17bc2db85e50efe17b43b3836704920ecc0c2810b013a04fc364409d8bce1e5c1d983670bca1dfc2f785b70216061404e8061005b00b411c40418dd601b435e86e7023600ec1cc88eb030a179c072879707ea05342218041016100b62f385e50f2e1dfc221802c815f1c8c44486ae80db01b4005409d88861b74016c041005a02c2036c46b0be500ae2328515097d00662f687670151002e00c873b0d9603dc36f8171003203dc39d80af0e661bc4015800b0e5a118c35a85010ba21244036809d0c12269403083ed045e083c29740af80321cec00c872d149203da015c0190e5a002c0158732805b18fc05789a507ea0532015c73b0e4a1b2c07b832f008623ec14b802b0bfa17fc2fb85bf0aba1dfc3028167050d00ae07b8a53088600ac05d8589005a182c30485c90ba6181422e82fd054500b60b3802d1121004600881c080fb004403e40838022020a000c0010709066e000839c8333000416c41278022049a0c6c0010675036e00880da81cb004407241858022194a095c0110255060e00083ea83030044282417d800214820bbc01109b905d6008867682e70044546416d80222a2a001c011000505ae008847882cf004440f40dd802203720b2c0010a15057600086ba82b70044207415980021232029c01100a50556008879a82a3000440d414b80020f9a09ec00113fd04ee000874082670044538412d80220d82091c0111099048600082a8823f0004502411b800228b208ac001144d031600880c48223004443f410d80221ea2085c01111d90426008852c81ff004425c40f980021b8207bc0010e710366000870281a7000436640d180021a7a05ec0010e2102e60008734816b000439340a580021cf2051c0010e5d01d600884748067000435b402d87ee06b2012c0010e5e1714390401980020044012872f005a288c37e803308221cc439586c7106e06c400c85ff0bee180c2ae877f0a2211d4448801d05fe0ec41c58804805b000403a80330a02009439787310e56002c41b81b100f6259406a809d0c120184448822f07da25fc376802d03e5027600881b10f2e174c26e84750712109203dc011097e221c33b85e7070e1f0203ac03300db002c033c501013900ce00080250e5e00cc51186c70e62045400080110dfa1c8439786090db6265c119841680670094390800b0066117c4b28067061a1304363800100221cc4397872b0bca1dfc40f85e70f2e110c41b84ef00820fdc52d406786e602e2019c025000200443978731106e06c444383f7006500960008011004a019c03687350e461b2439b86ff040201d430486dd0c52105c3ea407580021cd43cb85a480db00440008067004a002c23084bf0bce1e5c05280010022118425f85e50efe17b43b385e700da1b3436286bf01ba028c009406d800201b4393870300ea118425f85e70f6a042a03ac01108c212fc2f2877f0bda1d9c02980dd035a14cc2f387b50f660cbc05d879f135e240a036c06d0022118403d406d88c212fc2f385e50efe17b43b387ad002601b437d8235000d01b623084bf0bce17943bf85ed0ece02d2033c07500ce01b205bc01108fe0edc33b40b593a2004a036c075004a002c39b80b50bce0a7425f8a1708be042403680b704e102d6005832f004a1b2439180b50f2e294c22180f913660cb205ac00b004a02d422f896506e601742f3829d017307940848021017902d60088a50815300044f7402580ea019c01240a58d9e056438240718022118425f85e50efe17b43b385e711d217c4288803f01fe08d41b08547154900fe008846100a6004c01f82030aa2295c3cd406788c22762012c07100ea002c36487370dfe02942bb85e709820d94194802507821004219811b0c522752012c07100ea1cdc05285e70dfe1b242608067029e002c208832f0049029636486ff0402187202bc3290ba2210402b407180ea06c412785010016027400887370d92002c03381930a0201d405285e70c1212fc22f88b70172124434d84ef07da0fec4bf83a110ea17f42ff85f90aba181403882c0814b00443cb85d3136a137422f88b7092218141c4805c813b0f04200897e80eb000439a846100021cd4450873c80e7004425f85e50efe109c05882030e95019e03389651376285a033c965142e013e2f6876700021cd42bc873c80670004008872f0cee0ee41db8a8914b500960d880110e9e17dc3bf83ff040217f42fc86030a220c4c2a0854d004a095c014812d014a0672012c54d0b3e02c412b812306dd007e09b8032803b0044068401b803623aa009c01101b1002e02680010022002c39c870f003e1c941d986cb03060004008800b0d96007c38780130e721c941d9872d0086137403985fd066a)))) (q (q (ReplayFast.packedGroup 6 0xe8c06784c08243031425f85e70f0a05540f4834a80130c4c004411b8bce1ecc3cb81b102ee160c07186ed0f3e03f202cc3ab00b1045e1d780fc81ff1e5c2c180fd818a0b8a072c70d06d61a6a056c6f50dde02b44d580fd1142119450085e5015a039400186e50dce1a9c424844f0d1d03f637a86ef01ca228407dc45f0be502b605686f481eb000c1b884a51126087c0a387cb022d02b607280ad01a7000c377846501d61a9a056c0e5000612fc2f687670dde03ac056400780060a6c489822501a614a41d0800681e7000c375836d05ca1a3a077c00312320dac00780d081d3000c0ef8401147a03540b7806281cf03144b581e912c1039637686ef08921bd2065c0030282226406540e18006064c0ef837114aa1df43e8832707a605ec3a681310fce283c0f3809a815702ac39b40db874205da069c3c9125d033618f814d01b503160cb800281630ecc39240a180da1822046c3ed00d90136222806c800701340014059874e1c22000c46b06e6089414d891301ea0af41928000803f1f2c46c8038801b0234284400380b2000c07b86cb0e76007c38082ab0e6603dc02188fb001a17fc2fb855d0efe01d4448838709b501561f089a48017179c2f287970ba61dfc42f8075070e2242003c47702e9000e00f8003014a1b3c3828059000e002c1aa87130756290c09985fd0bf203840a5402d80e606b416987a70189000e001801f0d920164003800b06aa1b0419580d30a961efa001c00700160d5400f8059000600b402a407788ca1a2202ac0b90e1a1bfc34d83ab06d604ca016c355005a036405e80d10bb62122016c02d07560cac3eb869101ce1a32016c3550dee1a4c10086d50466028441440038016001c02c801f013e0d5401680b90e1a1bfc31486dd0756080417d800310e6212c07e80ee805b00b405e815d06560184020c1090c1500b6020832b005a290c08485fc805b0cac3698077021203fc03e860b0ace00b41c740418bbe1bda00fc0070016010402c8017817e11ac28080b100aa007c0118017019a262413482e8803f02c41bb835508d60ca428082bb06460a9c0cd80050316007a066c501117a04e412d835e80ab02c41bb83550a0201540c985d1033604dc542801e817f04c428083290812227a020c6f10dea00ec00380cd0742016435e800b017e0d5437386ef008212fc4e084650d1e03ec35340418bce01043cb886701a9033635e86f50016001c0588059017f002c1aa803b0dce1b9419580e70da102c61bb83290a0225d4218813706be1f2c0c583a8813b14041e3821103ea0b9a02cc05901ee027415587010e761b2c00384110802010c47d800d00da17fc2bb86090aba00744d280e900e901b63cb85d310d201d41d080be80b302c403680070016016439b8713011e1c1436780070016100407285610bce130425f89c1025e0d9422f86a10d720ca409a85d700421b8c3e582a7064600e40c78143095e057c0f38973019a1d62072c0a50d9e1c143cb88710f6a02940a583390c2d016602c80d30d9201b436080b1000e002c200809d0d7e283407984bf09822124097845f06ca1a2c3518329026a175c01082270a961f2c15383230ac6039401c82f103fa050c06682b1000903ce35f84110bda17943b3877f1136269411a810480b3027402c86ff017206ec36e4059813a016408f815d105603e202cc00b000e01b4058809d01e61004194837700b212fc4e084650242080408d849301ca08cc346411b84020ddc194840109260394119811b0d49048619484010d221aa408dc5d7044e0a9c152856301220bc202cc00700da027407984110be214442f2877f0bda1d9c076805904020074082c635076101662f2877f01da179c3cb81230bda1d9c02c862e81e71bdc462820108020ca41bb85b901cb039443940b18dea02c437840e985fe0ec2058c03b01621af2072c55507420f5a058c09d0162010407440b1813a001c036800b01620ddc20080e481d31b94377812f0d4d039619486e7138222c4347813505a902c63d686e5093a1b4204ec00b000e023e2808401147a023c1e387ca811f14042008a3d07520644031402d82da0bbc0a683f9134900261c780b1075a21a2003c06d001201b40478007014a1ca409e86cf104204cc3824007811e001c03680e5005a1c8c36280b50df61abc100812f08ca05542f385ed0bca0ef43cb87670efe11144f5402d80da001c04780e506ce13042f68767013a0d9c01640e58d8202f4384870d0dee03943558201025e11942f281550efe104c448408f800e01b4124808f0e6e1c4c05287290d9e1ae441088eb08ca05cc2f6850d036a02ec2a7891e811f001c04787230d5e119425f85ed0ece02ba047c06d000e00ac1b384c10bda1d9c047809d81722224019408f80da001c0158367098217b43b3808f0d922224351408f84920272028c8890d1101062f687670d4e2224377402b8e1a00ac355400780da001c004c73b0e1e1c9407b87330de2010c47d89b7052e17fc2fb855d0efe01d40b38891057e0fb41fb81ad05e20e5c2c680c9024200e416782c4800f01b40038713014a1ca409e86cf104223ac09985e70bca1e5c251875502b20e3c2b786e3020a06ba003c06d0012010439186c50e1202d437d808f098204cc2f685e50f5a0eec1de87670efe001c02881c2811f1bec05a8709011e) (q (ReplayFast.packedGroup 6 0x9601281b1001e28742f385e50efe16f406fc72b0e62086c37e40258362003c01d804b01be024c074802504b21f8422083650b821ebc2ff83a110d100960ba84bf0742179c3d787b30f2e0dc4220802481d300ec0258021001e019c1e482c903f217641cb8045808a102c12e40df810e02da04bc1db00e1000e04b800281b71f4c00140cf833e000a062c26d000502ce059800281871df400140b78292000a04fc95d0005026642a8002812b16bc001407f80fe000a049c8430005022e4a5800281131294001404b8096000a043c9e50005021604c8002810705bc0014073949e000a035c90d0005017e3c7800280bb229c001405b8ffe000a02cc5cb0005011629880028083022c001403f8356000a01cc1a7000500b610a80028053085c0014021841a000a00dc147000500660a280028023077c001400f8036029400880210066003c06c80b908ca006409740278b721bda010c44f0005006e0018011001e113c16d801b00421ae438287130e6e0cac30c812e8043000c010801b0022113c16d8053065601040018011089e00841a3800f004e006c16d80530bea1d24086802910c617da014c3ff02b5009e2fa82330c52119435240218006003c008844f0e9212fc2f2875500360b6c01086f712b61b52010c4bf0bca1dfc2f38797001e00841ff8027021a056a013c4bf0bce1e5c08885e50efe0ffc437832b07561654314805f0059008606285e70f2e21bc4b5832b07561e142f2877f0f5a1bfc022812b00be00a41fd81ad0ad6081a00dc01b0022000c194838308d6100409a88b113ea00e200dc0030022113c007803b0e920b6c01080270e52006c38940278006009c008844f05b600fc029c6ab08ca1c3201fc003004e00ec00780110042113c3a4803f069e00d201fc003089e033c01ac6af08ca1c8a013c00300220b6c01d800f004201642278749097e05d42f385e50f2e1dfc0438031019e068c04183ff07f2056a010c00308d622c44fa878f006a00e2008c01101460084052800f01d200cc49885e501b21d544b480f88023008400780110e9200fc029830f0e260eac0134053801e1d2401781b10301011606286f70dfe0b8c195805f0256037c1fd834900b606b201fc021011100be4b283ab02a20eb409180730e190046010800f007600fc00887490982179c017830f0e261cc43cb87b3036205a402e402f801e259401789988027014c0354011807600fc00883830042003c3a480130e620c3c35c83fd0e0a1c4c37185e70bda1ecc3cb87670222100439b841b054212a41428363060a02ec04985390831004e007803b007e004a013c1b102e9004e3a48965142e179c3d9879702ee26640d880950cd10046010800f013e0044398830f0d720ff438281b70bce17b42f787970a1a16dc0428729016e0594389882102b20554088877b0a2e16440ab4011804201140448059001e1d244b28a17030205542f385ed0bca1d9c3bf8087004e004401880cf07f6068c3918203002502260078749142e179c3cb80858006022406d890e808b003c010803b007e1d244b2804500ca06c41a781be808b1d2450b85e70bca1d543bf81a3008a08cc0f8812d021a02141b387210e4626f40838472810b259450b85e70f2e1c2c38480b7063d019625e85e70bca1dfc2f687670f2e1bdc38581230e121c3406e80b70186004a01fc00301120e044f08359079a0f2414682c2804300fc0108113014500fe0018021016a02940a0800f02c602f4098815d06ce05fa010c00300ca21540a08021007e1c4c08080308043000c23883290706008415e828310aa003c0a18101075624543c285e7010900fe0018855029e003c08084bd0bce17b42f285f10ece1dfc28881030dee1c2c36a870d07fe071c01f40118dfa1c841f880108283050405181530227029400785d702ba02e4150811282a7000c05a80a5001e058c05e813102ba23ac2f2877f023e226a0a0c00300ca21540f1802108e20e0c1948a6b057a018c28e812788020e5a061c31f024d0196001800f02c601943988165018605040a940658006003c0b1814f02be01940b3814b02ee17f43d68085849a021437e41678006003c0b1814280cb01940a1415f8006003c0b1814f02be019425e85e70bca1e5c3aa81b102ee26dc32489ad0df501960d1836700ca1c84038872282bf000c0078163029e1bdc38586d5038e01c4386414b93da118408a400f801e000a0a1c70d08c21c2a0a0c5e7027f1e5c0bb412382461bda09ec6ab03ba1a4a09cc663097904ce07c81cd01a102b601981dd01a100ee01d80ac8203000c08085d6826303640e380f8815b0624056412383b21aaa08cc6f706d61a42078c69903b61bf2075c69b03b61bfa074c0d903b200ca04dc20b000500ee04d803a808f100c02340e18d36073436e409b800602b404d800f0fed034e35c81dd0d41026e00180d3015a06e407580e9023217ec04d80e100ab0eac28085d101aa06c424880550cc20fb411780f11479038636a81cd0d25026e00181930a020dc425280cb01c205e404d411980060de409c8a630cd6048c08c824712f20c9c13c892481d3034c28080e88247000c184866a82371b640e6869681e711ac43d40d38dea000c07986ef023603ac06986a70a2a12f208dc0f30dde09243768461023620ca079c0f30731033e195836707e2) (ReplayFast.packedGroup 6 0x4007803b0006034405c80a508ca00cc02c802b01b202f408f815d0afa2122001c00b002a000400780170cda014c2fa80030756004c00c84c1001a179c2f282030f2e1dfc00440198002014c007806906d601da009c0130001000e0058017002a003c33680050076006c00e80030076017c1e18018803b00ec0008053000a00d447585e70f2e142443481fd08ee007200dc03b0002014c00283a1076600d400c81f9019202443e580f280330ca400780230002117c01d805f005a120c19180f3032a10a40874017800a0064000845f002e114c1478299007e01fc16a40178002117c01d802d0052007a009c57b0e6d002e002803b0016005c01d80210026006c3e5801d81e6016a00dc1370139002e0028015000200ec02c805300160924007803506d213041d985e70f0a1e5c434847701e6006c48a82dd01cd006e01d802100b5005600280fb0001001601b8027002a000400d80050286003c01884c10bce1e5c00e81b102ee21bc032403780360014000805708c201a2018c0ab0001009e0008965002200ec010800f003a140405f80c304ba0ab41258038803b000400d800502862594007814b06d205dc3cc80c480370004051846101710056000800f01e211840754005800a00044b2845f00760dcc00a8329011207dc20a80cb006e024c0354015800200542f385e50f2e1dfc06f84610e6e1c8c37f80ed14a60c7a00ac001001e29a41318048800b00044b2845f0076021c02580b7064a07dc0494001801e00040688005017a0dac099804f09850016000800501b202e405280f90152211c41440058002003c002803b00b202b405280f5015206342f0400180020014005800f0489002e007803b00b21fda003c3c905920e5a000c001065e005425f85f10a2217bc29e85ed0ece179c3cb8005001e001c39b86a100e21c1410486e3001618ec0a681ad071e199c0ba400b801e047411880a7004e0942003c4bf0be214442f785b70a7a17943bf85e70f2e1eb4002800f000e03b41f6800b0222006c1b580310c521b74086801d06d60102018c5e50efe17b43b385e70926013200ec16b003a029c013c1fd00de033a00dc00f0d3620a4346400b8bda1d9c41186fe800f12fc2f2877f0bce1e5c3c283ab10de002c088800706d6245416e8080800f003c003869a80170cbc00781190061001e249800a8003005425f85e50efe0014007803b004e00ac003802303da006c32c8000803700dc00d808a804f1c4c0138a20808304a406e80848057006423680db08a21f2c020806a801717943bf85ed0ece11140054015807600ac25f800500b200541b58031011e001401d8059097e17b43b38051015e1ca2028c005007601640158249097e00541b585ef0b6e17b43b3843d076605540288737036a116407e8121092a04940e2842280a30ecc1b582490bde16dc2f2877f0bce1e5c0c2810b02c2053407e858f00f500ae002803b00b200ac007802301ea0004003c007000900562f68767001e1a84028869a800b001402a80d9001e034400a80bd009e212203dc1250839016e04881f880ab001405c80a5023e005405e80a3001e04cc3a880ee805f1ec40254025845e027a00ac015000a0364052811f14fe03e200ac015000a02e400780a5023e0094208802f004602a42e387b302fa01ec141813a805f104401d8011012a016c0be80ca804b0014007818d10ba02d200ac0050172028c00780d1014a047c00a825301b1005600280a5023e02e4051800f002a02b44ac401580760084008803901d2024a009c23f002900160d88005001e004c02a80250492241c0178180804b00940468012804b015400981b1000a01c401580250f3221ba02ac0130362015404b87e1020d025e02a80cc811b06c425e81390bce1e5c0bb83ad022d01ee15a8359054a024a02ac3650362001400780550e62034c080405586ca004c0d88005001e1fdc08089f900f5004e00281b1012e038400780550cda130c2f2877f0bce1ecc0c0808d0f3e03040098164818300140d8800f00aa19b40c0806587420302009c005001e19b426185e50efe17b43b387ad0362031c0c080650026045202ac0050362025c070824900aa00ae007813d00561c4a070c00f06d203041d087f7030101c60078070812f06c4002800f012e038433684c30bce17943d9877f088202360d8872b0e6227e40468890818f0014007866d018e1bf2070c097019b001400782490fee130c2f687670a0e031e26185e70f6606c4002818102721e7c07180fc812f06c4002800f018e19b404b83c10181031e0d88005001e1fdc033809786ca003c080830c810b07bc06640718b461c4a034c00f01c9015e007821c805f00bc3b54025801e1fdc50b400583620014012814f001e091450e85e50efe037c3f08057001e04641b586a10d3201c434d4057801e1a4c37b87130e16025c3864055836212f409c85e70f2e05dc1de83bb01f900160d8803b004a031c008800f000a0eac43485fd0f5a12f41b4836b00aa1a82002c24900760094063811303620094007825901c2001443485fd0b7e17243d6843f097a0a0c1b2805706d1001601d80c70042003c1d083b3023601cc2008127046e250409b839b000a01a41638084822706c425f81750bce0ef41dd80fe820f003c39889f901e201ea080c175097e0e842f3822106a5))) (q (ReplayFast.packedGroup 4 0x26000800b0d6a1cb439984630e4a0004399873b00120fdc3a240098002000c39d88fb00861ccc396800f02ee00242fe85ff07ea16fc2ae81ad0c8a01d42c682d0801f000c1dc83b7017606b41fa8744801700040a780070e02002c34e8725025209143db800100061cec399804311f61554030866101c618441db80d70a22084a005c001000e1c04399872d0e76002c00786b48017000c000800b000e1ccc39d80990e1e1edc00881030c120182008c00100061ccc200804311f60284030400b8002001c380872d0e76002c00086b50e66003e36f88fb0b99002e00080030e4a001c39d87b701361c3c1d9804311f61982003c001000e0014007873b0002000c399800b0e59003e010850100e61894061813704ba003c20380110a0203541568a3d073e0172007c371005d001e0018001000e1cb439d8725074e00361f880098002000c39d88fb0cdd001e00080030e661cb439d8007000a0024005c8c30d6900260108941008e004428080d5147a020c03140078002000c39d8725000a001c38783b3001204fc30440098042000411d8732800f000439282490e5a1cec39980070d6a118c41185c90002000c39685fd14a605dc0c183b901f9001e00280210022012c01c83c90f5e024c01e80b3008a001a002c0010de1000e07b8001800a) (q (ReplayFast.packedGroup 3 0xc00080070e76001402188fb052e0d5439240058006000439d8005008623ec004870f0f6e198400880b08013000439d8007000a23ec0de860b0b92002a002c0010012001c39d80050042010c47d800d011e1c92006c00100061c3c1d9880d0cc10026000806700121c92005c0790be500260008003000e1cec3998005008623ec00480250cc10026001824907720edc00480ff0c1100261c980c90ce9001e00080030012001c399873b0f6e010c47d80610cc2183430583890211002600180010012104400387010e661cec2008011008623ec11a806d0b8e1824082889080130004001872d0e4a00241d3800d0e75) (ReplayFast.packedGroup 0 0x40018005000e1c3c021807c800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446607 : (runProg 6 (evenMask 217) (s2446607,get4 s2446607 0) p2446607).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h53 h58 h64 h100 h107 h120 h123
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u117 := (R u53 Z2700 53)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u123 (R u121 (R u107 Z3028 107) 121) 123)
  have u127 := (R u123 (R u121 (R u107 Z3037 107) 121) 123)
  have u115 := (R u123 (R u121 (R u107 Z3039 107) 121) 123)
  have u91 := (R u123 (R u121 (R u107 Z3041 107) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2446607 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1494,(R u107 Z2409 107),Z3878⟩,⟨Z454,(R (R Z1687 u105 105) u113 113),(R u120 Z2790 120),Z4011⟩,⟨(R u7 Z700 7),(R u7 Z1974 7),(R u120 Z3310 120),(R Z4099 u124 124)⟩,⟨(R (R (R Z1186 u22 22) u23 23) u56 56),(R u100 Z2264 100),Z3633,(R (R (R Z1186 u22 22) u23 23) u56 56)⟩⟩,⟨⟨(R u100 Z187 100),Z1519,(R Z2460 u64 64),Z3914⟩,⟨Z528,Z1746,(R u120 Z2889 120),(R Z4031 u127 127)⟩,⟨Z749,(R u120 Z2045 120),Z3376,Z4140⟩,⟨(R (R Z1295 u18 18) u58 58),Z2329,Z3733,(R (R Z1295 u18 18) u58 58)⟩⟩,⟨⟨(R u71 Z301 71),(R (R Z1582 u91 91) u127 127),(R (R (R Z2563 u18 18) u49 49) u58 58),Z3954⟩,⟨Z579,(R u53 Z1860 53),(R (R (R Z3075 u58 58) u59 59) u64 64),Z4052⟩,⟨Z882,Z2132,Z3469,Z882⟩,⟨Z1379,Z2356,Z3780,Z1379⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1620,Z2649,(R Z3986 u91 91)⟩,⟨(R u6 Z651 6),(R u70 Z1935 70),(R (R Z3205 u122 122) u125 125),(R Z4075 u91 91)⟩,⟨Z1001,(R u107 Z2214 107),Z3574,Z1001⟩,⟨Z1413,Z2376,Z3841,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1505 u22 22) u29 29),(R u107 Z2415 107),Z3882⟩,⟨Z463,(R (R (R Z1716 u2 2) u33 33) u36 36),(R u120 Z2794 120),Z4015⟩,⟨(R u7 Z706 7),(R u71 Z1988 71),Z3331,Z4115⟩,⟨(R u120 Z1196 120),Z2281,Z3651,(R u120 Z1196 120)⟩⟩,⟨⟨(R u6 Z262 6),Z1525,Z2467,Z3926⟩,⟨Z553,(R u100 Z1828 100),(R u120 Z2903 120),Z4035⟩,⟨Z758,(R u120 (R u100 Z2054 100) 120),Z3384,(R Z4146 u127 127)⟩,⟨(R (R Z1319 u89 89) u122 122),Z2333,Z3750,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z309 71),Z1587,Z2583,Z3966⟩,⟨Z616,Z1883,(R u57 (R u53 Z3110 53) 57),(R Z4057 u115 115)⟩,⟨(R Z894 u81 81),(R Z2142 u58 58),Z3512,(R Z894 u81 81)⟩,⟨Z1383,Z2360,Z3787,Z1383⟩⟩,⟨⟨(R u65 Z399 65),Z1624,(R (R Z2673 u36 36) u56 56),Z3990⟩,⟨(R u70 Z667 70),(R u70 Z1946 70),(R Z3210 u122 122),(R Z4081 u29 29)⟩,⟨(R u70 Z1099 70),Z2236,Z3598,(R u70 Z1099 70)⟩,⟨(R (R Z1424 u91 91) u124 124),Z2380,Z3860,(R (R Z1424 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z1510,Z2435,Z3886⟩,⟨Z472,Z1724,Z2806,Z4019⟩,⟨(R u71 Z723 71),(R u71 Z2000 71),Z3339,Z4121⟩,⟨(R u120 Z1204 120),Z2300,Z3690,(R u120 Z1204 120)⟩⟩,⟨⟨(R u70 Z273 70),Z1540,Z2482,(R Z3938 u127 127)⟩,⟨Z564,(R u100 Z1841 100),(R u120 Z2909 120),Z4041⟩,⟨Z775,Z2118,Z3390,(R Z4152 u127 127)⟩,⟨(R (R Z1345 u25 25) u59 59),Z2340,Z3758,(R (R Z1345 u25 25) u59 59)⟩⟩,⟨⟨(R u71 Z313 71),(R Z1610 u64 64),(R Z2590 u113 113),(R Z3978 u127 127)⟩,⟨(R Z627 u69 69),(R u6 Z1912 6),(R u57 (R u53 Z3122 53) 57),(R (R Z4063 u29 29) u91 91)⟩,⟨(R (R Z972 u18 18) u19 19),Z2161,Z3550,(R (R Z972 u18 18) u19 19)⟩,⟨Z1387,Z2365,Z3801,Z1387⟩⟩,⟨⟨Z433,Z1634,(R u120 (R u100 Z2692 100) 120),Z3999⟩,⟨(R u70 Z674 70),(R u70 Z1951 70),(R (R Z3233 u59 59) u64 64),(R (R Z4087 u29 29) u124 124)⟩,⟨(R Z1105 u85 85),(R u107 Z2250 107),Z3610,(R Z1105 u85 85)⟩,⟨(R (R Z1475 u85 85) u89 89),Z2385,Z3864,(R (R Z1475 u85 85) u89 89)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1514,Z2448,Z3906⟩,⟨(R u107 Z504 107),(R u100 Z1731 100),Z2823,Z4025⟩,⟨(R u71 Z732 71),Z2011,Z3353,(R Z4134 u115 115)⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),(R Z2324 u105 105),Z3708,(R (R (R Z1291 u18 18) u25 25) u58 58)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z1555 u23 23) u29 29),Z2486,Z3946⟩,⟨Z575,(R u100 Z1849 100),(R (R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58) u59 59),(R Z4047 u127 127)⟩,⟨Z784,Z2124,Z3427,(R Z4165 u124 124)⟩,⟨Z1375,Z2345,Z3763,Z1375⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1614,(R (R (R Z2616 u19 19) u49 49) u59 59),Z3982⟩,⟨(R u6 Z641 6),(R u6 Z1921 6),(R (R Z3181 u58 58) u64 64),(R Z4069 u91 91)⟩,⟨Z978,(R (R Z2167 u105 105) u122 122),Z3568,Z978⟩,⟨Z1393,Z2369,Z3830,Z1393⟩⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z1638,(R u53 Z2758 53),(R Z4003 u115 115)⟩,⟨Z682,(R u7 Z1967 7),(R Z3237 u59 59),Z4093⟩,⟨(R u71 Z1153 71),(R u107 Z2256 107),Z3616,(R u71 Z1153 71)⟩,⟨(R (R (R Z1479 u85 85) u89 89) u125 125),Z2396,Z3874,(R (R (R Z1479 u85 85) u89 89) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1497,Z2410,Z3879⟩,⟨Z457,Z1693,(R u120 Z2791 120),Z4012⟩,⟨(R u7 Z701 7),(R u7 Z1976 7),(R (R Z3313 u124 124) u127 127),Z4100⟩,⟨(R (R (R Z1187 u22 22) u23 23) u56 56),(R u100 Z2267 100),Z3642,(R (R (R Z1187 u22 22) u23 23) u56 56)⟩⟩,⟨⟨Z188,Z1520,(R Z2461 u64 64),Z3918⟩,⟨Z534,(R (R (R (R Z1768 u3 3) u33 33) u36 36) u43 43),(R u120 Z2895 120),Z4032⟩,⟨Z751,(R u100 Z2048 100),Z3378,(R Z4141 u115 115)⟩,⟨Z1312,Z2330,Z3735,Z1312⟩⟩,⟨⟨(R u71 Z302 71),(R (R Z1583 u91 91) u127 127),(R (R Z2564 u18 18) u49 49),Z3958⟩,⟨Z580,(R u53 Z1866 53),(R (R Z3076 u58 58) u59 59),Z4054⟩,⟨Z884,Z2135,Z3472,Z884⟩,⟨Z1380,Z2357,Z3783,Z1380⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1621,Z2651,(R Z3987 u29 29)⟩,⟨(R u6 Z653 6),(R u70 Z1938 70),(R (R Z3206 u122 122) u125 125),(R (R Z4076 u91 91) u127 127)⟩,⟨Z1002,(R u107 (R Z2218 u105 105) 107),Z3575,Z1002⟩,⟨Z1415,Z2377,Z3854,Z1415⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R (R Z1506 u22 22) u29 29),(R u107 Z2419 107),Z3883⟩,⟨Z466,(R u100 Z1720 100),Z2796,Z4016⟩,⟨(R u71 Z714 71),(R u71 Z1993 71),Z3333,Z4116⟩,⟨(R u120 Z1198 120),Z2287,Z3661,(R u120 Z1198 120)⟩⟩,⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z1526,Z2469,(R Z3928 u115 115)⟩,⟨Z554,(R u100 Z1837 100),(R u120 Z2906 120),Z4037⟩,⟨Z760,(R u57 Z2070 57),Z3385,(R Z4147 u115 115)⟩,⟨(R (R Z1320 u89 89) u122 122),Z2335,Z3754,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z310 71),Z1589,Z2586,(R Z3968 u115 115)⟩,⟨Z618,Z1889,(R u57 Z3111 57),(R Z4060 u124 124)⟩,⟨(R Z896 u81 81),(R Z2143 u58 58),Z3515,(R Z896 u81 81)⟩,⟨Z1384,Z2361,Z3789,Z1384⟩⟩,⟨⟨(R u65 Z405 65),Z1626,(R u120 (R u100 Z2685 100) 120),Z3993⟩,⟨(R u70 Z668 70),(R u70 Z1947 70),Z3227,(R Z4082 u29 29)⟩,⟨(R u70 Z1100 70),Z2239,Z3599,(R u70 Z1100 70)⟩,⟨(R (R Z1425 u91 91) u124 124),Z2381,Z3861,(R (R Z1425 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z1511,Z2436,Z3901⟩,⟨Z474,Z1725,(R u53 Z2817 53),Z4021⟩,⟨(R u71 Z726 71),(R u71 Z2002 71),Z3341,(R Z4122 u127 127)⟩,⟨(R u120 Z1207 120),Z2301,Z3696,(R u120 Z1207 120)⟩⟩,⟨⟨(R u70 Z277 70),Z1541,Z2483,Z3941⟩,⟨Z566,(R u100 Z1846 100),(R u120 Z2910 120),(R Z4042 u115 115)⟩,⟨Z777,Z2119,Z3413,(R (R Z4155 u115 115) u124 124)⟩,⟨(R (R (R Z1346 u19 19) u25 25) u59 59),Z2341,Z3759,(R (R (R Z1346 u19 19) u25 25) u59 59)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1611 u64 64),(R (R Z2591 u113 113) u122 122),Z3979⟩,⟨(R Z628 u69 69),(R u6 Z1915 6),Z3158,(R Z4064 u91 91)⟩,⟨(R (R Z973 u18 18) u19 19),(R (R Z2164 u105 105) u122 122),Z3563,(R (R Z973 u18 18) u19 19)⟩,⟨Z1388,Z2366,Z3803,Z1388⟩⟩,⟨⟨Z434,Z1635,(R u53 Z2703 53),Z4000⟩,⟨(R u70 Z676 70),Z1958,(R (R Z3234 u59 59) u64 64),(R Z4088 u29 29)⟩,⟨(R u71 Z1142 71),(R u107 (R u100 Z2251 100) 107),Z3613,(R u71 Z1142 71)⟩,⟨(R (R (R Z1476 u85 85) u89 89) u125 125),Z2386,Z3866,(R (R (R Z1476 u85 85) u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z1516,(R Z2456 u64 64),Z3908⟩,⟨(R u107 Z507 107),(R u100 Z1733 100),(R (R (R Z2858 u115 115) u117 117) u127 127),(R Z4026 u115 115)⟩,⟨Z739,(R (R Z2034 u36 36) u56 56),Z3372,(R Z4137 u124 124)⟩,⟨(R (R Z1292 u25 25) u58 58),(R (R Z2325 u105 105) u125 125),Z3710,(R (R Z1292 u25 25) u58 58)⟩⟩,⟨⟨(R u7 Z285 7),(R (R Z1558 u23 23) u29 29),Z2487,Z3948⟩,⟨Z576,(R u100 Z1850 100),Z3072,(R Z4048 u91 91)⟩,⟨Z786,Z2126,Z3433,(R (R Z4166 u124 124) u127 127)⟩,⟨Z1376,Z2346,Z3775,Z1376⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1617,(R (R (R Z2618 u19 19) u49 49) u59 59),Z3983⟩,⟨(R u6 Z647 6),(R u6 Z1923 6),(R Z3183 u58 58),(R Z4070 u91 91)⟩,⟨Z998,(R (R Z2168 u105 105) u122 122),Z3569,Z998⟩,⟨Z1394,Z2371,Z3833,Z1394⟩⟩,⟨⟨Z450,Z1639,(R u53 Z2759 53),(R Z4004 u115 115)⟩,⟨Z686,(R u7 Z1968 7),(R u120 Z3304 120),Z4094⟩,⟨(R u71 Z1155 71),(R u107 (R u100 Z2258 100) 107),Z3619,(R u71 Z1155 71)⟩,⟨(R (R (R Z1480 u85 85) u89 89) u125 125),Z2398,Z3875,(R (R (R Z1480 u85 85) u89 89) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1500,Z2412,Z3880⟩,⟨Z459,Z1710,(R u120 Z2792 120),(R Z4013 u127 127)⟩,⟨(R u7 Z703 7),(R u7 Z1977 7),Z3320,(R Z4101 u127 127)⟩,⟨(R u120 Z1193 120),Z2276,Z3644,(R u120 Z1193 120)⟩⟩,⟨⟨(R u6 Z255 6),Z1522,Z2462,Z3922⟩,⟨Z540,(R u107 (R u100 Z1774 100) 107),(R u120 Z2896 120),(R Z4033 u91 91)⟩,⟨Z752,(R u120 (R u100 Z2049 100) 120),Z3380,(R Z4144 u124 124)⟩,⟨(R (R Z1317 u89 89) u122 122),Z2331,Z3737,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z303 71),(R (R Z1585 u91 91) u127 127),(R (R (R Z2565 u18 18) u49 49) u58 58),Z3962⟩,⟨(R (R (R Z601 u5 5) u9 9) u29 29),(R (R Z1874 u5 5) u33 33),(R (R Z3078 u58 58) u64 64),Z4055⟩,⟨Z886,(R Z2138 u58 58),Z3509,Z886⟩,⟨Z1381,Z2358,Z3784,Z1381⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1622,Z2656,(R Z3988 u29 29)⟩,⟨(R u70 Z661 70),(R u70 Z1941 70),(R (R Z3207 u122 122) u125 125),(R Z4077 u29 29)⟩,⟨Z1003,Z2223,Z3577,Z1003⟩,⟨Z1418,Z2378,Z3858,Z1418⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z1508,(R u107 Z2421 107),Z3884⟩,⟨Z468,(R u100 Z1721 100),Z2797,(R Z4017 u91 91)⟩,⟨(R u71 Z717 71),(R u71 Z1994 71),Z3335,(R Z4117 u115 115)⟩,⟨Z1200,Z2297,Z3663,Z1200⟩⟩,⟨⟨(R u70 Z271 70),Z1531,Z2474,(R Z3934 u124 124)⟩,⟨Z555,(R u100 Z1838 100),(R u120 Z2907 120),Z4039⟩,⟨Z761,(R (R (R Z2086 u9 9) u33 33) u43 43),Z3386,(R Z4150 u124 124)⟩,⟨(R Z1321 u122 122),Z2337,Z3756,(R Z1321 u122 122)⟩⟩,⟨⟨(R u71 Z311 71),Z1601,(R (R Z2588 u113 113) u122 122),(R Z3974 u124 124)⟩,⟨Z622,(R (R Z1901 u69 69) u117 117),(R u57 (R u53 Z3116 53) 57),Z4061⟩,⟨(R (R (R Z950 u81 81) u91 91) u115 115),Z2154,Z3545,(R (R (R Z950 u81 81) u91 91) u115 115)⟩,⟨Z1385,Z2362,Z3792,Z1385⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1627,(R u120 Z2686 120),Z3994⟩,⟨(R u70 Z670 70),(R u70 Z1949 70),Z3231,(R Z4083 u29 29)⟩,⟨(R u70 Z1102 70),Z2242,Z3602,(R u70 Z1102 70)⟩,⟨(R (R Z1426 u91 91) u124 124),Z2382,Z3862,(R (R Z1426 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1512,Z2439,Z3902⟩,⟨Z480,Z1727,(R u53 Z2818 53),Z4023⟩,⟨(R u71 Z727 71),(R u71 Z2003 71),Z3351,Z4132⟩,⟨Z1210,Z2306,Z3703,Z1210⟩⟩,⟨⟨(R u70 Z278 70),Z1544,Z2484,Z3942⟩,⟨Z568,(R u100 Z1847 100),(R u120 Z2911 120),(R Z4045 u124 124)⟩,⟨Z778,Z2121,Z3417,(R Z4156 u115 115)⟩,⟨(R (R Z1347 u19 19) u59 59),Z2342,Z3760,(R (R Z1347 u19 19) u59 59)⟩⟩,⟨⟨Z315,(R Z1612 u64 64),(R (R Z2592 u113 113) u122 122),Z3980⟩,⟨Z633,(R u6 Z1918 6),(R (R Z3179 u58 58) u64 64),(R Z4066 u91 91)⟩,⟨(R (R Z975 u18 18) u19 19),(R Z2165 u105 105),Z3564,(R (R Z975 u18 18) u19 19)⟩,⟨Z1390,Z2367,Z3806,Z1390⟩⟩,⟨⟨Z437,Z1636,(R u53 (R Z2721 u49 49) 53),Z4001⟩,⟨(R u70 Z677 70),(R u7 Z1962 7),(R Z3235 u64 64),(R (R Z4089 u29 29) u127 127)⟩,⟨(R u71 Z1144 71),(R u107 Z2253 107),Z3614,(R u71 Z1144 71)⟩,⟨(R (R Z1477 u89 89) u125 125),Z2390,Z3868,(R (R Z1477 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z1517,(R Z2458 u64 64),(R Z3910 u91 91)⟩,⟨(R Z521 u91 91),Z1736,(R u120 Z2887 120),(R Z4029 u124 124)⟩,⟨Z745,(R u100 Z2042 100),Z3373,Z4138⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),(R (R Z2327 u105 105) u125 125),Z3713,(R (R (R Z1293 u18 18) u25 25) u58 58)⟩⟩,⟨⟨(R u7 Z287 7),Z1562,Z2541,(R Z3950 u91 91)⟩,⟨Z577,(R u100 Z1851 100),(R (R (R Z3073 u58 58) u59 59) u64 64),(R Z4049 u29 29)⟩,⟨Z787,Z2128,Z3437,(R Z4167 u127 127)⟩,⟨Z1377,Z2348,Z3776,Z1377⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1618,(R (R (R Z2620 u19 19) u49 49) u59 59),Z3984⟩,⟨(R u6 Z648 6),(R u6 Z1924 6),Z3198,(R (R Z4071 u91 91) u115 115)⟩,⟨Z999,(R u123 (R u107 Z2206 107) 123),Z3570,Z999⟩,⟨Z1395,Z2372,Z3835,Z1395⟩⟩,⟨⟨Z451,(R u65 Z1670 65),(R u53 Z2761 53),(R Z4009 u124 124)⟩,⟨(R u7 Z694 7),(R u7 Z1971 7),(R u120 Z3305 120),Z4095⟩,⟨(R u71 Z1156 71),(R u100 Z2260 100),Z3620,(R u71 Z1156 71)⟩,⟨Z1481,(R Z2404 u43 43),Z3876,Z1481⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z1502 u22 22) u29 29),(R u107 Z2413 107),Z3881⟩,⟨Z460,(R (R (R Z1715 u2 2) u33 33) u36 36),(R u120 Z2793 120),(R Z4014 u127 127)⟩,⟨(R u7 Z704 7),(R u7 Z1978 7),Z3328,Z4114⟩,⟨Z1194,Z2278,Z3645,Z1194⟩⟩,⟨⟨(R u6 Z257 6),Z1523,Z2464,Z3924⟩,⟨Z550,(R u107 (R u100 Z1777 100) 107),(R u120 Z2900 120),(R Z4034 u29 29)⟩,⟨Z755,(R u120 Z2051 120),Z3382,Z4145⟩,⟨(R (R Z1318 u89 89) u122 122),Z2332,Z3746,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z308 71),(R (R Z1586 u91 91) u127 127),(R (R (R Z2566 u18 18) u49 49) u58 58),Z3964⟩,⟨Z612,Z1880,(R u57 Z3106 57),Z4056⟩,⟨Z889,(R Z2140 u58 58),Z3510,Z889⟩,⟨Z1382,Z2359,Z3786,Z1382⟩⟩,⟨⟨(R u65 Z396 65),Z1623,Z2662,Z3989⟩,⟨(R u70 Z664 70),(R u70 Z1944 70),(R (R Z3209 u122 122) u125 125),(R Z4079 u29 29)⟩,⟨(R u70 Z1095 70),Z2235,Z3579,(R u70 Z1095 70)⟩,⟨(R (R Z1423 u91 91) u124 124),Z2379,Z3859,(R (R Z1423 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z1509,(R Z2432 u127 127),Z3885⟩,⟨Z469,(R u100 Z1722 100),(R Z2804 u117 117),(R Z4018 u29 29)⟩,⟨(R u71 Z721 71),(R u71 Z1999 71),Z3337,(R Z4120 u124 124)⟩,⟨(R u120 Z1202 120),Z2299,Z3689,(R u120 Z1202 120)⟩⟩,⟨⟨(R u70 Z272 70),Z1534,Z2476,Z3936⟩,⟨Z558,(R u100 Z1839 100),(R u120 Z2908 120),Z4040⟩,⟨Z771,Z2117,Z3388,Z4151⟩,⟨(R (R (R Z1344 u19 19) u25 25) u59 59),Z2339,Z3757,(R (R (R Z1344 u19 19) u25 25) u59 59)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1609 u64 64),(R (R Z2589 u113 113) u122 122),Z3976⟩,⟨Z625,Z1905,(R u57 Z3117 57),(R Z4062 u127 127)⟩,⟨Z951,Z2158,Z3546,Z951⟩,⟨Z1386,Z2363,Z3795,Z1386⟩⟩,⟨⟨Z421,Z1629,(R u100 Z2689 100),Z3998⟩,⟨(R u70 Z673 70),(R u70 Z1950 70),(R (R Z3232 u59 59) u64 64),(R (R Z4084 u29 29) u115 115)⟩,⟨(R u70 Z1103 70),(R (R Z2245 u36 36) u43 43),Z3606,(R u70 Z1103 70)⟩,⟨Z1457,Z2384,Z3863,Z1457⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1513,Z2442,Z3904⟩,⟨(R (R (R Z496 u3 3) u9 9) u43 43),(R u100 Z1730 100),(R u53 Z2820 53),Z4024⟩,⟨(R u71 Z729 71),(R u71 Z2004 71),Z3352,Z4133⟩,⟨Z1269,(R (R Z2323 u105 105) u125 125),Z3707,Z1269⟩⟩,⟨⟨(R u70 Z279 70),Z1553,Z2485,Z3944⟩,⟨Z574,(R u100 Z1848 100),(R u57 Z2924 57),Z4046⟩,⟨Z781,Z2122,Z3425,(R (R Z4157 u115 115) u127 127)⟩,⟨(R (R (R Z1348 u19 19) u25 25) u59 59),Z2343,Z3762,(R (R (R Z1348 u19 19) u25 25) u59 59)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z1613 u64 64),(R (R Z2615 u49 49) u59 59),Z3981⟩,⟨(R u6 Z638 6),(R u6 Z1920 6),(R (R Z3180 u58 58) u64 64),(R Z4068 u91 91)⟩,⟨(R Z977 u18 18),(R (R Z2166 u105 105) u122 122),Z3566,(R Z977 u18 18)⟩,⟨Z1391,Z2368,Z3823,Z1391⟩⟩,⟨⟨Z440,Z1637,Z2753,Z4002⟩,⟨(R u70 Z679 70),(R u7 Z1965 7),(R (R Z3236 u59 59) u64 64),Z4091⟩,⟨(R u71 Z1146 71),(R u107 (R u100 Z2254 100) 107),Z3615,(R u71 Z1146 71)⟩,⟨(R (R Z1478 u85 85) u125 125),Z2392,Z3873,(R (R Z1478 u85 85) u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z1518,(R Z2459 u64 64),(R Z3912 u29 29)⟩,⟨Z527,Z1744,(R u120 Z2888 120),Z4030⟩,⟨Z746,(R u120 (R u100 Z2043 100) 120),Z3375,(R Z4139 u127 127)⟩,⟨(R (R (R Z1294 u18 18) u25 25) u58 58),(R (R Z2328 u105 105) u125 125),Z3725,(R (R (R Z1294 u18 18) u25 25) u58 58)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z1563,(R (R Z2562 u49 49) u58 58),(R Z3952 u29 29)⟩,⟨Z578,Z1852,(R (R (R Z3074 u58 58) u59 59) u64 64),Z4050⟩,⟨Z789,Z2130,Z3443,Z789⟩,⟨Z1378,Z2351,Z3778,Z1378⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1619,Z2647,(R Z3985 u91 91)⟩,⟨(R u6 Z650 6),(R u6 Z1925 6),Z3200,(R (R Z4074 u91 91) u124 124)⟩,⟨Z1000,(R u123 (R u107 Z2213 107) 123),Z3572,Z1000⟩,⟨Z1412,Z2374,Z3837,Z1412⟩⟩,⟨⟨Z453,(R u65 Z1673 65),Z2770,(R Z4010 u124 124)⟩,⟨(R u7 Z695 7),(R u7 Z1973 7),Z3306,(R Z4096 u115 115)⟩,⟨Z1163,Z2262,Z3632,Z1163⟩,⟨Z1493,(R Z2408 u43 43),Z3877,Z1493⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446607 ok2446607)
