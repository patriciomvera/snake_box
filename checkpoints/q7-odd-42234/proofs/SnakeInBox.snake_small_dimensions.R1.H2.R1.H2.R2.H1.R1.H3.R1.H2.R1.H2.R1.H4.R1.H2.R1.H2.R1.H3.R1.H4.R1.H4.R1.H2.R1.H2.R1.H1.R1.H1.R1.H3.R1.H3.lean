import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2314786 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 13503521126143398363182) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 3408215) (lf 2886000675) (lf 2886000675)) (node (lf 68723839311901) (lf 126456722931776) (lf 68723839311901) (lf 68723839311901)) (lf 1810649)) (node (node (lf 385055) (lf 679987) (lf 385055) (lf 385055)) (node (lf 128104447402121) (lf 3359103) (lf 128104447402121) (lf 128104447402121)) (lf 106115691389089) (lf 104576584816600607743361050)) (node (node (lf 118208171532435) (lf 3260675) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702699) (lf 14362402902) (lf 11879702699) (lf 11879702699)) (lf 8486430125394151096454) (lf 9371954918371161194654)) (node (node (lf 6241361941) (lf 3408169) (lf 6241361941) (lf 6241361941)) (node (lf 105015777091751) (lf 15704719384) (lf 105015777091751) (lf 105015777091751)) (lf 13758980293) (lf 127558852591782))) (node (node (node (lf 873787397950718084) (lf 140203773452495) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894341157) (lf 3440993) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738356211743) (lf 119861129461846) (lf 35738356211743) (lf 35738356211743)) (lf 47834326425623)) (node (node (lf 401425) (lf 545000433077911608) (lf 401425) (lf 401425)) (node (lf 96218878664867) (lf 11275378728) (lf 96218878664867) (lf 96218878664867)) (lf 9445602264933327044768) (lf 68725718605853)) (node (node (lf 48932092846101) (lf 3244301) (lf 48932092846101) (lf 48932092846101)) (node (lf 62126769446953) (lf 1106044) (lf 62126769446953) (lf 62126769446953)) (lf 110514274869385) (lf 123710025179345)) (node (node (lf 2214846487) (lf 3473717) (lf 2214846487) (lf 2214846487)) (node (lf 66524279136297) (lf 131952670539816) (lf 66524279136297) (lf 66524279136297)) (lf 6375989319) (lf 66527500738633))) (node (node (node (lf 1368199) (lf 13577312604388730732592) (lf 1368199) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 3506535) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200686117051) (lf 139652607492186) (lf 140200686117051) (lf 140200686117051)) (lf 66526963769431)) (node (node (lf 10134659219) (lf 69826975227967) (lf 10134659219) (lf 10134659219)) (node (lf 3288703019) (lf 15033475168) (lf 3288703019) (lf 3288703019)) (lf 42336097181763) (lf 53332690034719)) (node (node (lf 7969822190145161576584) (lf 3277077) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8855234388183685070992) (lf 13422960712) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8560262138234951729288) (lf 6778806339)) (node (node (lf 12819095703) (lf 3162431) (lf 12819095703) (lf 12819095703)) (node (lf 106115288604825) (lf 1015860) (lf 106115288604825) (lf 106115288604825)) (lf 53331750412361) (lf 131407546245323))) (node (node (node (lf 9887797121271134814212) (lf 141303419117745) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1384489) (lf 3391859) (lf 1384489) (lf 1384489)) (node (lf 9371810785588751483038) (lf 15436021862) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 123709622509769)) (node (node (lf 47830433718291) (lf 1153061708313116862) (lf 47830433718291) (lf 47830433718291)) (node (lf 12685025453) (lf 1187975) (lf 12685025453) (lf 12685025453)) (lf 56630687899719) (lf 140202833862875)) (node (node (lf 120409073885339) (lf 3277089) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538930286613) (lf 1187960) (lf 33538930286613) (lf 33538930286613)) (lf 129207314800843) (lf 57731273482311)) (node (node (lf 123705863954589) (lf 3375433) (lf 123705863954589) (lf 123705863954589)) (node (lf 104466222637210) (lf 109963645616186) (lf 104466222637210) (lf 104466222637210)) (lf 123709085556937) (lf 68726792429613)))) (node (node (node (node (lf 548883) (lf 132507192090831) (lf 548883) (lf 548883)) (node (lf 87650737709102135901454371) (lf 3178841) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 106115557187741) (lf 12885917760) (lf 106115557187741) (lf 106115557187741)) (lf 14832672917)) (node (node (lf 1302673) (lf 8121147479) (lf 1302673) (lf 1302673)) (node (lf 128104447385737) (lf 3473791) (lf 128104447385737) (lf 128104447385737)) (lf 141300197744801) (lf 121510733373595)) (node (node (lf 7895918115861830975622) (lf 3350935) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11745452199) (lf 15033491552) (lf 11745452199) (lf 11745452199)) (lf 44535120453701) (lf 1843297)) (node (node (lf 10537361557) (lf 3244331) (lf 10537361557) (lf 10537361557)) (node (lf 104465954168982) (lf 139648178307096) (lf 104465954168982) (lf 104465954168982)) (lf 14832771277) (lf 62129454243941))) (node (node (node (lf 303109) (lf 9372026984762097385646) (lf 303109) (lf 303109)) (node (lf 92370051022980) (lf 3195235) (lf 92370051022980) (lf 92370051022980)) (node (lf 34638576148511) (lf 15705227350) (lf 34638576148511) (lf 34638576148511)) (lf 103367511432038939215052822)) (node (node (lf 1450129) (lf 8389615675) (lf 1450129) (lf 1450129)) (node (lf 129204227498147) (lf 12214902838) (lf 129204227498147) (lf 129204227498147)) (lf 5033730115) (lf 15101305051)) (node (node (lf 84122774184073) (lf 3162383) (lf 84122774184073) (lf 84122774184073)) (node (lf 91882494649641645356941328) (lf 10201735192) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 128107668906183) (lf 141302345490593)) (node (node (lf 4228112411) (lf 3408183) (lf 4228112411) (lf 4228112411)) (node (lf 66524816023605) (lf 12214255668) (lf 66524816023605) (lf 66524816023605)) (lf 14027448519) (lf 66528037642281))) (node (node (node (lf 79791760533807327459983364) (lf 132507192107185) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127004935774371) (lf 3309933) (lf 127004935774371) (lf 127004935774371)) (node (lf 140200686117039) (lf 131956428636256) (lf 140200686117039) (lf 140200686117039)) (lf 66526426882073)) (node (node (lf 1220629) (lf 14093884496544902529086) (lf 1220629) (lf 1220629)) (node (lf 3288703013) (lf 15436128358) (lf 3288703013) (lf 3288703013)) (lf 11953832472922519257092) (lf 69825498701903)) (node (node (lf 50029859676187) (lf 3277079) (lf 50029859676187) (lf 50029859676187)) (node (lf 3959857203) (lf 14630920282) (lf 3959857203) (lf 3959857203)) (lf 50033081294923) (lf 13060754226330580041762)) (node (node (lf 1318945) (lf 3375425) (lf 1318945) (lf 1318945)) (node (lf 1531963) (lf 109963377180726) (lf 1531963) (lf 1531963)) (lf 62127843418185) (lf 130857723322570))) (node (node (node (lf 1286277) (lf 9445818464107209818288) (lf 1286277) (lf 1286277)) (node (lf 31339370061861) (lf 3539315) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738356260921) (lf 1917048) (lf 35738356260921) (lf 35738356260921)) (lf 15101272217)) (node (node (lf 47832446984211) (lf 141304358904001) (lf 47832446984211) (lf 47832446984211)) (node (lf 15906349229) (lf 11275395112) (lf 15906349229) (lf 15906349229)) (lf 98531217785703672605851654) (lf 123710025162911)) (node (node (lf 120409073868947) (lf 3424547) (lf 120409073868947) (lf 120409073868947)) (node (lf 11363446580124630417428) (lf 17046839422) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1679437) (lf 108203214782563847118798918)) (node (node (lf 106113677893785) (lf 3162443) (lf 106113677893785) (lf 106113677893785)) (node (lf 1548349) (lf 12483067962) (lf 1548349) (lf 1548349)) (lf 8265082710607389065360) (lf 131957302051020)))) (node (node (node (node (lf 1335429) (lf 132507192058031) (lf 1335429) (lf 1335429)) (node (lf 93469629776035) (lf 3391835) (lf 93469629776035) (lf 93469629776035)) (node (lf 103916332482716) (lf 123158724870216) (lf 103916332482716) (lf 103916332482716)) (lf 1761367)) (node (node (lf 1433735) (lf 8523800631) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123428) (lf 1089543) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 141300197728433) (lf 122060556427418)) (node (node (lf 18143619768341) (lf 3547567) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040452263) (lf 15436144742) (lf 16040452263) (lf 16040452263)) (lf 48933703852101) (lf 53332690018337)) (node (node (lf 12684894365) (lf 3178801) (lf 12684894365) (lf 12684894365)) (node (lf 1515577) (lf 105564391079976) (lf 1515577) (lf 1515577)) (lf 15906611405) (lf 66528037642343))) (node (node (node (lf 1351813) (lf 62129856913489) (lf 1351813) (lf 1351813)) (node (lf 30239321546787) (lf 3391845) (lf 30239321546787) (lf 30239321546787)) (node (lf 69823216672815) (lf 139652339056726) (lf 69823216672815) (lf 69823216672815)) (lf 122609976533143)) (node (node (lf 1812111379) (lf 68726792364093) (lf 1812111379) (lf 1812111379)) (node (lf 129205167055019) (lf 12885991488) (lf 129205167055019) (lf 129205167055019)) (lf 5570617411) (lf 14832853149)) (node (node (lf 119307817394327) (lf 3293455) (lf 119307817394327) (lf 119307817394327)) (node (lf 106114751783081) (lf 1187892) (lf 106114751783081) (lf 106114751783081)) (lf 114912455598217) (lf 141302345441441)) (node (node (lf 6375858207) (lf 3522871) (lf 6375858207) (lf 6375858207)) (node (lf 35737953443865) (lf 14362001460) (lf 35737953443865) (lf 35737953443865)) (lf 14966972619) (lf 132506789404873))) (node (node (node (lf 7379382255801213173892) (lf 141303419363505) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 100617059360931) (lf 3309935) (lf 100617059360931) (lf 100617059360931)) (node (lf 140200551866551) (lf 15435874404) (lf 140200551866551) (lf 140200551866551)) (lf 66526426767385)) (node (node (lf 10182728842672787832836) (lf 115457101795695841518534718) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7315234853) (lf 16107217008) (lf 7315234853) (lf 7315234853)) (lf 13758931139) (lf 52232909938719)) (node (node (lf 50031738707987) (lf 3162395) (lf 50031738707987) (lf 50031738707987)) (node (lf 3691405347) (lf 1187940) (lf 3691405347) (lf 3691405347)) (lf 113813212455107) (lf 59930430971941)) (node (node (lf 53330676293663) (lf 3547567) (lf 53330676293663) (lf 53330676293663)) (node (lf 94905178124558541550665754) (lf 12214632502) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 101553901283135817486237712) (lf 130857655943338))) (node (node (node (lf 1679517) (lf 974947) (lf 1679517) (lf 1679517)) (node (lf 89464347826474012186542088) (lf 3219847) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 11806208975238779568176) (lf 16107143280) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1794139)) (node (node (lf 84023517546408279848181766) (lf 141304291786944) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3288719399) (lf 12214919222) (lf 3288719399) (lf 3288719399)) (lf 118211393167559) (lf 140202699612375)) (node (node (lf 2214830107) (lf 3227941) (lf 2214830107) (lf 2214830107)) (node (lf 34638441930775) (lf 102264782405656) (lf 34638441930775) (lf 34638441930775)) (lf 7315497035) (lf 108203214782563297027211302)) (node (node (lf 7084274890716363292816) (lf 3178833) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 33539064504349) (lf 12483231802) (lf 33539064504349) (lf 33539064504349)) (lf 8855446076609772716176) (lf 1957999)))) (node (node (node (node (lf 1597575) (lf 131407411994831) (lf 1597575) (lf 1597575)) (node (lf 55528894275619) (lf 3318163) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738356244527) (lf 131954818023496) (lf 35738356244527) (lf 35738356244527)) (lf 52232775720983)) (node (node (lf 1695919) (lf 66527500640313) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034107016) (lf 1187973) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7121298999747529801888) (lf 53332555817037)) (node (node (lf 48930482233367) (lf 3227913) (lf 48930482233367) (lf 48930482233367)) (node (lf 62125695688745) (lf 16107233392) (lf 62125695688745) (lf 62125695688745)) (lf 99135754527527676485877768) (lf 12986944728738600452128)) (node (node (lf 14832607389) (lf 3326257) (lf 14832607389) (lf 14832607389)) (node (lf 66524279136309) (lf 123156577386536) (lf 66524279136309) (lf 66524279136309)) (lf 5436465223) (lf 66527500754985))) (node (node (node (lf 319495) (lf 13577312605488510992464) (lf 319495) (lf 319495)) (node (lf 56628540153895) (lf 3359079) (lf 56628540153895) (lf 56628540153895)) (node (lf 96114251522628260181950494) (lf 15705260122) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 999917878962077846)) (node (node (lf 5570224147) (lf 14020088513050138345532) (lf 5570224147) (lf 5570224147)) (node (lf 1053944579064430763) (lf 14362386518) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13624713411) (lf 1826911)) (node (node (lf 6789122479188201341064) (lf 3490067) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 132503030833321) (lf 12483436602) (lf 132503030833321) (lf 132503030833321)) (lf 119311039013001) (lf 9445746397716005126304)) (node (node (lf 14966595743) (lf 3359035) (lf 14966595743) (lf 14966595743)) (node (lf 94300641436780481776779288) (lf 15435874356) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 16040845519) (lf 131957033582792))) (node (node (node (lf 630801) (lf 141303419347121) (lf 630801) (lf 630801)) (node (lf 6715398561535624495238) (lf 3441009) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140200551833759) (lf 1015908) (lf 140200551833759) (lf 140200551833759)) (lf 12691900407449987383320)) (node (node (lf 10537345173) (lf 140203773386943) (lf 10537345173) (lf 10537345173)) (node (lf 11611234469) (lf 1089660) (lf 11611234469) (lf 11611234469)) (lf 47833655337027) (lf 69825364418591)) (node (node (lf 102815008792731) (lf 3490077) (lf 102815008792731) (lf 102815008792731)) (node (lf 31339638579237) (lf 1917073) (lf 31339638579237) (lf 31339638579237)) (lf 129206375243971) (lf 13134550210374361710628)) (node (node (lf 53330676293657) (lf 3342661) (lf 53330676293657) (lf 53330676293657)) (node (lf 105016045559963) (lf 12214796342) (lf 105016045559963) (lf 105016045559963)) (lf 132505178595533) (lf 62129722662957))) (node (node (node (lf 385041) (lf 1007699) (lf 385041) (lf 385041)) (node (lf 97318121824393) (lf 3441021) (lf 97318121824393) (lf 97318121824393)) (node (lf 11806208974138999439392) (lf 17046683772) (lf 11806208974138999439392) (lf 11806208974138999439392)) (lf 52232909905947)) (node (node (lf 100615985504407) (lf 3187075) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449468971) (lf 12886007872) (lf 7449468971) (lf 7449468971)) (lf 127007486173379) (lf 140202699579599)) (node (node (lf 2214830101) (lf 3227943) (lf 2214830101) (lf 2214830101)) (node (lf 93696104730989123407855638) (lf 119856968712216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6241755205) (lf 131407143297191)) (node (node (lf 1335331) (lf 3227987) (lf 1335331) (lf 1335331)) (node (lf 35738221977645) (lf 117660629778496) (lf 35738221977645) (lf 35738221977645)) (lf 6107586627) (lf 69826572574799))))) (node (node (node (node (node (lf 155655) (lf 13503584176538181550126) (lf 155655) (lf 155655)) (node (lf 3422871587) (lf 3424599) (lf 3422871587) (lf 3422871587)) (node (lf 68723570810925) (lf 15705047104) (lf 68723570810925) (lf 68723570810925)) (lf 1777861)) (node (node (lf 647199) (lf 13651140118577370775602) (lf 647199) (lf 647199)) (node (lf 128104984289445) (lf 3383707) (lf 128104984289445) (lf 128104984289445)) (lf 141300197744825) (lf 104576584825607806998102042)) (node (node (lf 118209782145171) (lf 3285391) (lf 118209782145171) (lf 118209782145171)) (node (lf 11879702695) (lf 14630469639) (lf 11879702695) (lf 11879702695)) (lf 8486466154191170060422) (lf 9371954918371161129118)) (node (node (lf 6241624093) (lf 3457321) (lf 6241624093) (lf 6241624093)) (node (lf 105015777091735) (lf 131951596797976) (lf 105015777091735) (lf 105015777091735)) (lf 14832738507) (lf 1071984270166769830))) (node (node (node (lf 1089541) (lf 140203773452463) (lf 1089541) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 3473761) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823350956087) (lf 123159664394326) (lf 69823350956087) (lf 69823350956087)) (lf 103367511432038939215151174)) (node (node (lf 663569) (lf 66527433523256) (lf 663569) (lf 663569)) (node (lf 102816082665643) (lf 425989) (lf 102816082665643) (lf 102816082665643)) (lf 9445602263833815416992) (lf 68725987057741)) (node (node (lf 84628054252196339615170568) (lf 3260685) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 91880723694654925561987088) (lf 17046683655) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 119311039013063) (lf 141302345490649)) (node (node (lf 4228128799) (lf 3506485) (lf 4228128799) (lf 4228128799)) (node (lf 66524279136281) (lf 11275272232) (lf 66524279136281) (lf 66524279136281)) (lf 7449731143) (lf 66527500738601))) (node (node (node (lf 1630343) (lf 132507192107241) (lf 1630343) (lf 1630343)) (node (lf 88859811120685952352403462) (lf 3539303) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115691372719) (lf 15033204832) (lf 106115691372719) (lf 106115691372719)) (lf 53332287348761)) (node (node (lf 10403094675) (lf 69826975096895) (lf 10403094675) (lf 10403094675)) (node (lf 3020251173) (lf 819205) (lf 3020251173) (lf 3020251173)) (lf 55530236715075) (lf 53332690001999)) (node (node (lf 7969822190145161560200) (lf 3162391) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8855301943827497320592) (lf 14362001425) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8560262142083443769480) (lf 6778806307)) (node (node (lf 14966579351) (lf 3277119) (lf 14966579351) (lf 14966579351)) (node (lf 105565532897448) (lf 17046683700) (lf 105565532897448) (lf 105565532897448)) (lf 62127843434569) (lf 131407546245291))) (node (node (node (lf 1286289) (lf 9445818464107210014928) (lf 1286289) (lf 1286289)) (node (lf 26940786663461) (lf 3424627) (lf 26940786663461) (lf 26940786663461)) (node (lf 9371810785588483047582) (lf 15436054630) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 123709622509721)) (node (node (lf 30238650343447) (lf 1153061708313116862) (lf 30238650343447) (lf 30238650343447)) (node (lf 15906250925) (lf 10200743943) (lf 15906250925) (lf 15906250925)) (lf 56630687883331) (lf 123710025195679)) (node (node (lf 102815008776339) (lf 3293473) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339638464533) (lf 1015825) (lf 31339638464533) (lf 31339638464533)) (lf 129207314768067) (lf 61029942616135)) (node (node (lf 106113677910169) (lf 3408201) (lf 106113677910169) (lf 106113677910169)) (node (lf 855787295844155546) (lf 117660227125306) (lf 855787295844155546) (lf 855787295844155546)) (lf 132505178579145) (lf 13429734148748914294828)))) (node (node (node (node (lf 548899) (lf 132507192090799) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 3227993) (lf 11208532131) (lf 11208532131)) (node (lf 105565801365676) (lf 139650862661696) (lf 105565801365676) (lf 105565801365676)) (lf 1810581)) (node (node (lf 1433745) (lf 8121147447) (lf 1433745) (lf 1433745)) (node (lf 101716705222793) (lf 3506559) (lf 101716705222793) (lf 101716705222793)) (lf 106115557171377) (lf 122610245001371)) (node (node (lf 7896026205551489900678) (lf 3416479) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819226795) (lf 819207) (lf 12819226795) (lf 12819226795)) (lf 48933166964805) (lf 53332690051161)) (node (node (lf 12684861595) (lf 3260715) (lf 12684861595) (lf 12684861595)) (node (lf 101167352037526) (lf 11274715176) (lf 101167352037526) (lf 101167352037526)) (lf 15906513101) (lf 66527500755045))) (node (node (node (lf 565253) (lf 9372022478413690945710) (lf 565253) (lf 565253)) (node (lf 94569074278532) (lf 3309923) (lf 94569074278532) (lf 94569074278532)) (node (lf 69823216705591) (lf 131955757547606) (lf 69823216705591) (lf 69823216705591)) (lf 103367511432038389123694614)) (node (node (lf 1712273) (lf 8523833435) (lf 1712273) (lf 1712273)) (node (lf 129205167038635) (lf 12482723845) (lf 129205167038635) (lf 129205167038635)) (lf 5570601027) (lf 123709890977997)) (node (node (lf 101715094462613) (lf 3211535) (lf 101715094462613) (lf 101715094462613)) (node (lf 97318524526761) (lf 11274616849) (lf 97318524526761) (lf 97318524526761)) (lf 119310502125705) (lf 141302345474257)) (node (node (lf 6375596059) (lf 3424567) (lf 6375596059) (lf 6375596059)) (node (lf 31339638497305) (lf 12482723892) (lf 31339638497305) (lf 31339638497305)) (lf 14966989007) (lf 62129453998121))) (node (node (node (lf 79791760605864921497911300) (lf 141303419363561) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100617059377319) (lf 3342701) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200686117023) (lf 15033368672) (lf 140200686117023) (lf 140200686117023)) (lf 66526963769417)) (node (node (lf 29138736029715) (lf 14093884496544902398014) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094042157) (lf 1916933) (lf 4094042157) (lf 4094042157)) (lf 11953940561512599404548) (lf 69825498701855)) (node (node (lf 50029725442067) (lf 3293463) (lf 50029725442067) (lf 50029725442067)) (node (lf 3557187619) (lf 15033171985) (lf 3557187619) (lf 3557187619)) (lf 50032947060803) (lf 59930430972003)) (node (node (lf 53328528793629) (lf 3408193) (lf 53328528793629) (lf 53328528793629)) (node (lf 33539064487963) (lf 117659958689846) (lf 33539064487963) (lf 33539064487963)) (lf 62128917192781) (lf 130857723322538))) (node (node (node (lf 1417349) (lf 9445818464106941382832) (lf 1417349) (lf 1417349)) (node (lf 57727649128485) (lf 3252619) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738356260913) (lf 1917052) (lf 35738356260913) (lf 35738356260913)) (lf 14564270233)) (node (node (lf 47832447049751) (lf 141304358772929) (lf 47832447049751) (lf 47832447049751)) (node (lf 8707709976289488486564) (lf 425991) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 113812943986883) (lf 140202833862863)) (node (node (lf 837756402579759250) (lf 3522851) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464594523139899412) (lf 92369177608216) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5436448843) (lf 108203214782563847118798886)) (node (node (lf 123705863938201) (lf 3195211) (lf 123705863938201) (lf 123705863938201)) (node (lf 35738222026805) (lf 126456320278586) (lf 35738222026805) (lf 35738222026805)) (lf 8855378520966094717072) (lf 131957302050988)))) (node (node (node (node (lf 1597573) (lf 140203907735759) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 3490139) (lf 1351717) (lf 1351717)) (node (lf 105565801250972) (lf 13422592072) (lf 105565801250972) (lf 105565801250972)) (lf 52232775721043)) (node (node (lf 1695879) (lf 7986798679) (lf 1695879) (lf 1695879)) (node (lf 8560081976655523119240) (lf 1106053) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728417) (lf 120960977551514)) (node (node (lf 13745439023113) (lf 3383707) (lf 13745439023113) (lf 13745439023113)) (node (lf 16040583343) (lf 1916935) (lf 16040583343) (lf 16040583343)) (lf 57730333745161) (lf 53332555800609)) (node (node (lf 14832378013) (lf 3211569) (lf 14832378013) (lf 14832378013)) (node (lf 35737953558581) (lf 109962437656616) (lf 35737953558581) (lf 35737953558581)) (lf 8707854109071898132676) (lf 62129454243913))) (node (node (node (lf 1613957) (lf 62129856913457) (lf 1613957) (lf 1613957)) (node (lf 56627600613411) (lf 3424613) (lf 56627600613411) (lf 56627600613411)) (node (lf 69823216672799) (lf 123159932829786) (lf 69823216672799) (lf 69823216672799)) (lf 122060287959238)) (node (node (lf 3422724115) (lf 1711436586065690716) (lf 3422724115) (lf 3422724115)) (node (lf 129205167022243) (lf 13422362629) (lf 129205167022243) (lf 129205167022243)) (lf 6644359235) (lf 15101305037)) (node (node (lf 119307280507017) (lf 3326223) (lf 119307280507017) (lf 119307280507017)) (node (lf 132503030849705) (lf 12214255633) (lf 132503030849705) (lf 132503030849705)) (lf 128107668906181) (lf 9445746397716005191888)) (node (node (lf 10805829787) (lf 3178809) (lf 10805829787) (lf 10805829787)) (node (lf 66524816023593) (lf 14630469684) (lf 66524816023593) (lf 66524816023593)) (lf 16040714443) (lf 132506789404841))) (node (node (node (lf 7379454313395251101828) (lf 141303419347177) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005338427555) (lf 3342703) (lf 127005338427555) (lf 127005338427555)) (node (lf 140200551866543) (lf 1917028) (lf 140200551866543) (lf 140200551866543)) (lf 12691792317210438467608)) (node (node (lf 86321931657363) (lf 141304358887647) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315365933) (lf 983045) (lf 7315365933) (lf 7315365933)) (lf 13758963909) (lf 69825364451407)) (node (node (lf 10404224882845128286226) (lf 3195163) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3959840803) (lf 15435874321) (lf 3959840803) (lf 3959840803)) (lf 120410416455883) (lf 59930162274341)) (node (node (lf 35736342732825) (lf 3178821) (lf 35736342732825) (lf 35736342732825)) (node (lf 94905178115550791936065562) (lf 126456051843126) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 101553901350691461298487312) (lf 1941613))) (node (node (node (lf 1679533) (lf 974931) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678565896) (lf 3375485) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 11806208975238779568160) (lf 139654083887216) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 52233044189267)) (node (node (lf 87421443301523) (lf 141304291655872) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228259887) (lf 12482723847) (lf 4228259887) (lf 4228259887)) (lf 127007486189767) (lf 122610245099679)) (node (node (lf 1946378261) (lf 3309861) (lf 1946378261) (lf 1946378261)) (node (lf 31339772698647) (lf 105563317338136) (lf 31339772698647) (lf 31339772698647)) (lf 5436448837) (lf 131407277777095)) (node (node (lf 8264866511433774596240) (lf 3211601) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723570860085) (lf 12483264570) (lf 68723570860085) (lf 68723570860085)) (lf 6107619411) (lf 69826572574823)))) (node (node (node (node (lf 1335443) (lf 131407411994799) (lf 1335443) (lf 1335443)) (node (lf 29140078370853) (lf 3342687) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738356244511) (lf 13422755912) (lf 35738356244511) (lf 35738356244511)) (lf 48934106488855)) (node (node (lf 927837191354318982) (lf 66528373178456) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 10200743941) (lf 1400875) (lf 1400875)) (lf 9445602264933595545776) (lf 68725987057755)) (node (node (lf 48932092846103) (lf 3293449) (lf 48932092846103) (lf 48932092846103)) (node (lf 62126769446959) (lf 983047) (lf 62126769446959) (lf 62126769446959)) (lf 99135754527527676485861384) (lf 12986944728738332016672)) (node (node (lf 8117414157133615939732) (lf 3375413) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953558569) (lf 11275108392) (lf 35737953558569) (lf 35737953558569)) (lf 6376005711) (lf 66528037642341))) (node (node (node (lf 581639) (lf 13577312605488510992432) (lf 581639) (lf 581639)) (node (lf 56628540137507) (lf 3408231) (lf 56628540137507) (lf 56628540137507)) (node (lf 106115691405495) (lf 131956025983066) (lf 106115691405495) (lf 106115691405495)) (lf 122060220711062)) (node (node (lf 3422773267) (lf 1711436585126035516) (lf 3422773267) (lf 3422773267)) (node (lf 1053944578930204834) (lf 14630469637) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 13624729795) (lf 53332690034775)) (node (node (lf 7969714099905612644488) (lf 3178773) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132504104607917) (lf 12885426193) (lf 132504104607917) (lf 132504104607917)) (lf 8560262142083443769540) (lf 9445746397715736690848)) (node (node (lf 10671579287) (lf 3391803) (lf 10671579287) (lf 10671579287)) (node (lf 106115288719529) (lf 1916980) (lf 106115288719529) (lf 106115288719529)) (lf 8781650092566125297862) (lf 131957033582760))) (node (node (node (lf 368669) (lf 132507057660081) (lf 368669) (lf 368669)) (node (lf 8486285992611741450374) (lf 3457393) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7084410014100092207262) (lf 17046683748) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 15101272279)) (node (node (lf 702645114753925252) (lf 140754603065566) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12684992683) (lf 17046683653) (lf 12684992683) (lf 12684992683)) (lf 56629748359235) (lf 105784551419033653416149022)) (node (node (lf 120407194837147) (lf 3522845) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834789) (lf 16107044881) (lf 33538661834789) (lf 33538661834789)) (lf 129207314784459) (lf 13134568224772871192612)) (node (node (lf 87045020344130017658339344) (lf 3211591) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 103916399583387) (lf 12214829110) (lf 103916399583387) (lf 103916399583387)) (lf 123709085573321) (lf 68727060930637))) (node (node (node (lf 647185) (lf 1007667) (lf 647185) (lf 647185)) (node (lf 128104984289447) (lf 3473789) (lf 128104984289447) (lf 128104984289447)) (lf 106115691421873) (lf 104576584825608357357961290)) (node (node (lf 118208171548823) (lf 3195139) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228243495) (lf 13422362631) (lf 4228243495) (lf 4228243495)) (lf 127008023044291) (lf 140202699579551)) (node (node (lf 4093911069) (lf 3309863) (lf 4093911069) (lf 4093911069)) (node (lf 93696104703966975552176150) (lf 123155503644696) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 7315497029) (lf 130857454854342)) (node (node (lf 2617548835) (lf 3277139) (lf 2617548835) (lf 2617548835)) (node (lf 35738221977629) (lf 119859653066816) (lf 35738221977629) (lf 35738221977629)) (lf 6107586579) (lf 69826572574767))))) (node (node (node (node (node (lf 286727) (lf 132507192090855) (lf 286727) (lf 286727)) (node (lf 6644097059) (lf 3473751) (lf 6644097059) (lf 6644097059)) (node (lf 68723570810909) (lf 131954281152576) (lf 68723570810909) (lf 68723570810909)) (lf 1777813)) (node (node (lf 647215) (lf 8523817079) (lf 647215) (lf 647215)) (node (lf 101716168319113) (lf 3408255) (lf 101716168319113) (lf 101716168319113)) (lf 106115691323553) (lf 122610379350219)) (node (node (lf 118209782210711) (lf 3293443) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819243183) (lf 14630838362) (lf 12819243183) (lf 12819243183)) (lf 8486466157489704943750) (lf 9371954918370892693662)) (node (node (lf 85837127663781805736280084) (lf 3162411) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015642742935) (lf 10201530392) (lf 105015642742935) (lf 105015642742935)) (lf 15906480331) (lf 130857387475110))) (node (node (node (lf 73733) (lf 8855513644349823500462) (lf 73733) (lf 73733)) (node (lf 88255274378863047984037892) (lf 3490145) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823350956079) (lf 14362116182) (lf 69823350956079) (lf 69823350956079)) (lf 103367511432038939215151126)) (node (node (lf 1187977) (lf 8523849851) (lf 1187977) (lf 1187977)) (node (lf 129204361732267) (lf 1089588) (lf 129204361732267) (lf 129204361732267)) (lf 1597507) (lf 68725987057693)) (node (node (lf 84628054252200188107194376) (lf 3293453) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 91882494582086001678942224) (lf 17046757502) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128107132035271) (lf 141302345490641)) (node (node (lf 6375612447) (lf 3522869) (lf 6375612447) (lf 6375612447)) (node (lf 35737953542185) (lf 11275305000) (lf 35737953542185) (lf 35737953542185)) (lf 7449862223) (lf 57731139051561))) (node (node (node (lf 40134926082057) (lf 141303419363565) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196643) (lf 3211625) (lf 96218610196643) (lf 96218610196643)) (node (lf 106115691372703) (lf 126458870415456) (lf 106115691372703) (lf 106115691372703)) (lf 66526426882121)) (node (node (lf 10403111059) (lf 69826438225983) (lf 10403111059) (lf 10403111059)) (node (lf 4094009387) (lf 1089636) (lf 4094009387) (lf 4094009387)) (lf 55530505150531) (lf 69825498701911)) (node (node (lf 1269787) (lf 3211543) (lf 1269787) (lf 1269787)) (node (lf 8855301943827497287824) (lf 14362484822) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8560262142083443753096) (lf 6913024067)) (node (node (lf 14966841503) (lf 3309887) (lf 14966841503) (lf 14966841503)) (node (lf 105565532897432) (lf 102266795671606) (lf 105565532897432) (lf 105565532897432)) (lf 62128917192783) (lf 130307900137643))) (node (node (node (lf 1417361) (lf 9445818464107210014896) (lf 1417361) (lf 1417361)) (node (lf 31339370061863) (lf 3473779) (lf 31339370061863) (lf 31339370061863)) (node (lf 9371806279240076607646) (lf 139653412798566) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 119311441666201)) (node (node (lf 47830836387863) (lf 140203706269886) (lf 47830836387863) (lf 47830836387863)) (node (lf 12684992677) (lf 10201653272) (lf 12684992677) (lf 12684992677)) (lf 56630687948871) (lf 123710025162959)) (node (node (lf 120407194820755) (lf 3359011) (lf 120407194820755) (lf 120407194820755)) (node (lf 11363464596172608782372) (lf 1187964) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 981897982156300482) (lf 61029942616103)) (node (node (lf 123705863954585) (lf 3424585) (lf 123705863954585) (lf 123705863954585)) (node (lf 103366643761306) (lf 119859250413626) (lf 103366643761306) (lf 103366643761306)) (lf 132506252353741) (lf 132507057873101)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203907735783) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476967587) (lf 3342681) (lf 11476967587) (lf 11476967587)) (node (lf 105565801365660) (lf 117661166649416) (lf 105565801365660) (lf 105565801365660)) (lf 1613973)) (node (node (lf 1695889) (lf 8523800679) (lf 1695889) (lf 1695889)) (node (lf 128105521225897) (lf 3539327) (lf 128105521225897) (lf 128105521225897)) (lf 141300197728441) (lf 122060556427466)) (node (node (lf 7896026205551422750854) (lf 3449251) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 16040452267) (lf 1106020) (lf 16040452267) (lf 16040452267)) (lf 48933703852103) (lf 53332690051153)) (node (node (lf 14832345243) (lf 3309867) (lf 14832345243) (lf 14832345243)) (node (lf 855785096552431766) (lf 100066832859176) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832738501) (lf 57731273498697))) (node (node (node (lf 1122437) (lf 1974385) (lf 1122437) (lf 1122437)) (node (lf 94569275629700) (lf 3342691) (lf 94569275629700) (lf 94569275629700)) (node (lf 69823216705583) (lf 14362280022) (lf 69823216705583) (lf 69823216705583)) (lf 122610110881943)) (node (node (lf 1204243) (lf 8523833403) (lf 1204243) (lf 1204243)) (node (lf 102816082649251) (lf 12483338298) (lf 102816082649251) (lf 102816082649251)) (lf 6644342851) (lf 123709890977949)) (node (node (lf 88520954929289) (lf 3244303) (lf 88520954929289) (lf 88520954929289)) (node (lf 106114751783085) (lf 11275477032) (lf 106114751783085) (lf 106114751783085)) (lf 128106595147913) (lf 123709890896033)) (node (node (lf 4228112407) (lf 3473719) (lf 4228112407) (lf 4228112407)) (node (lf 66524279119913) (lf 12885426228) (lf 66524279119913) (lf 66524279119913)) (lf 16040730831) (lf 66527500509225))) (node (node (node (lf 110512261243017) (lf 132507192074449) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005338443943) (lf 3162479) (lf 127005338443943) (lf 127005338443943)) (node (lf 105015911309487) (lf 15033401440) (lf 105015911309487) (lf 105015911309487)) (lf 53332287234073)) (node (node (lf 29139004465171) (lf 14093884496544365527102) (lf 29139004465171) (lf 29139004465171)) (node (lf 7315267629) (lf 1917061) (lf 7315267629) (lf 7315267629)) (lf 112713432342723) (lf 52232909938767)) (node (node (lf 50031738724379) (lf 3408153) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557187603) (lf 15033573472) (lf 3557187603) (lf 3557187603)) (lf 50033081278531) (lf 57731139264549)) (node (node (lf 35736342749209) (lf 3440961) (lf 35736342749209) (lf 35736342749209)) (node (lf 34638576115739) (lf 119858981978166) (lf 34638576115739) (lf 34638576115739)) (lf 62128917192777) (lf 1071986469458493610))) (node (node (node (lf 1679493) (lf 9445818463007429755056) (lf 1679493) (lf 1679493)) (node (lf 89462576903014139050622984) (lf 3449251) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 35738356228129) (lf 17047568510) (lf 35738356228129) (lf 35738356228129)) (lf 123709622395033)) (node (node (lf 84022336846697872777953286) (lf 141303419248833) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1433647) (lf 1105972) (lf 1433647) (lf 1433647)) (lf 118210990497987) (lf 140202833862815)) (node (node (lf 981871590655615122) (lf 3178789) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464596172608667668) (lf 10200973336) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5167996997) (lf 108203214755541699262988326)) (node (node (lf 123708011454621) (lf 3260747) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723839311931) (lf 15704997946) (lf 68723839311931) (lf 68723839311931)) (lf 8855446076609906966672) (lf 130307833036972)))) (node (node (node (node (lf 1204359) (lf 140203907735727) (lf 1204359) (lf 1204359)) (node (lf 29139809902627) (lf 3178845) (lf 29139809902627) (lf 29139809902627)) (node (lf 1564735) (lf 126457259802696) (lf 1564735) (lf 1564735)) (lf 48934106587207)) (node (node (lf 1433759) (lf 7986798647) (lf 1433759) (lf 1433759)) (node (lf 8560118005452542083208) (lf 139269) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197695649) (lf 122060489179290)) (node (node (lf 31337759301653) (lf 3178761) (lf 31337759301653) (lf 31337759301653)) (node (lf 8781505959783715651750) (lf 1917063) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 99135754527527676485877828) (lf 12986944728738600517712)) (node (node (lf 12684861589) (lf 3244337) (lf 12684861589) (lf 12684861589)) (node (lf 31339772813353) (lf 117659019165736) (lf 31339772813353) (lf 31339772813353)) (lf 1695823) (lf 62129454243881))) (node (node (node (lf 73735) (lf 62129722695729) (lf 73735) (lf 73735)) (node (lf 30239724216359) (lf 3457381) (lf 30239724216359) (lf 30239724216359)) (node (lf 96111964126363120197550110) (lf 14630551642) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 122060287959190)) (node (node (lf 5570207763) (lf 1711436586065690684) (lf 5570207763) (lf 5570207763)) (node (lf 837765199746654370) (lf 13422862408) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644392003) (lf 15101304989)) (node (node (lf 88520954912905) (lf 3391763) (lf 88520954912905) (lf 88520954912905)) (node (lf 132504104607919) (lf 12215001142) (lf 132504104607919) (lf 132504104607919)) (lf 128106595131529) (lf 8302034753247350751392)) (node (node (lf 10805829783) (lf 3211577) (lf 10805829783) (lf 10805829783)) (node (lf 66524816023577) (lf 15033172020) (lf 66524816023577) (lf 66524816023577)) (lf 14966972615) (lf 128108608430249))) (node (node (node (lf 237585) (lf 132507057856721) (lf 237585) (lf 237585)) (node (lf 127005875298467) (lf 3375473) (lf 127005875298467) (lf 127005875298467)) (node (lf 140200551866527) (lf 16107044964) (lf 140200551866527) (lf 140200551866527)) (lf 12691900407449987498008)) (node (node (lf 10268876947) (lf 141304358887615) (lf 10268876947) (lf 10268876947)) (node (lf 90673421238059478307651620) (lf 1089656) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 918844288368394372) (lf 69825364451359)) (node (node (lf 10404368998033204142098) (lf 3244315) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3959840787) (lf 15436226662) (lf 3959840787) (lf 3959840787)) (lf 129206509478091) (lf 13134568226422340206660)) (node (node (lf 53328528777241) (lf 3195205) (lf 53328528777241) (lf 53328528777241)) (node (lf 94905178124557991190806554) (lf 15704965174) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 114912858317001) (lf 68727060930661))) (node (node (node (lf 918828892453732484) (lf 974899) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716168335525) (lf 3391869) (lf 101716168335525) (lf 101716168335525)) (node (lf 11806208975238779502624) (lf 1015928) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 52233044189211)) (node (node (lf 100615582834835) (lf 141303352131776) (lf 100615582834835) (lf 100615582834835)) (node (lf 7449485359) (lf 12483354682) (lf 7449485359) (lf 7449485359)) (lf 127008023060679) (lf 140202699612367)) (node (node (lf 4093878299) (lf 3162407) (lf 4093878299) (lf 4093878299)) (node (lf 93694038668630720082395158) (lf 109961363914776) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 6241787981) (lf 131407277777063)) (node (node (lf 8265006124671624773776) (lf 3342673) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 68723570860077) (lf 139650460008506) (lf 68723570860077) (lf 68723570860077)) (lf 5839151171) (lf 62129856897103)))) (node (node (node (node (lf 1597587) (lf 140203773485263) (lf 1597587) (lf 1597587)) (node (lf 55528357437477) (lf 3375457) (lf 55528357437477) (lf 55528357437477)) (node (lf 69823350956091) (lf 13422788680) (lf 69823350956091) (lf 69823350956091)) (lf 52232641470535)) (node (node (lf 139273) (lf 66528373178424) (lf 139273) (lf 139273)) (node (lf 1342097980676988962) (lf 10201636888) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 9445602264933595545760) (lf 53332555816989)) (node (node (lf 31338296188949) (lf 3178765) (lf 31338296188949) (lf 31338296188949)) (node (lf 35737416605737) (lf 1106040) (lf 35737416605737) (lf 35737416605737)) (lf 114912455614661) (lf 12986944727638820388896)) (node (node (lf 1302559) (lf 3391797) (lf 1302559) (lf 1302559)) (node (lf 35737953558553) (lf 126455112319016) (lf 35737953558553) (lf 35737953558553)) (lf 7449747535) (lf 62129454227529))) (node (node (node (lf 1122439) (lf 13577312605488510795824) (lf 1122439) (lf 1122439)) (node (lf 56628540203047) (lf 3424615) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115691405487) (lf 14630715482) (lf 106115691405487) (lf 106115691405487)) (lf 1777753)) (node (node (lf 5570256915) (lf 2089087) (lf 5570256915) (lf 5570256915)) (node (lf 1053944579064422562) (lf 14630821978) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 111063963566275) (lf 53332690034767)) (node (node (lf 7969822190145161576596) (lf 3195157) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 132504104607913) (lf 12886089792) (lf 132504104607913) (lf 132504104607913)) (lf 7969930299079227113608) (lf 9445746396616225063072)) (node (node (lf 12819095707) (lf 3440955) (lf 12819095707) (lf 12819095707)) (node (lf 106115288719513) (lf 16107044916) (lf 106115288719513) (lf 106115288719513)) (lf 1712209) (lf 128108541313192))) (node (node (node (lf 630813) (lf 141303419314385) (lf 630813) (lf 630813)) (node (lf 8486322024707362447494) (lf 3482023) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 9371810785588751548590) (lf 15705358438) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 14564384969)) (node (node (lf 1237015) (lf 140754603065534) (lf 1237015) (lf 1237015)) (node (lf 15906218155) (lf 17046741118) (lf 15906218155) (lf 15906218155)) (lf 47834058006599) (lf 123710025195735)) (node (node (lf 102814874558611) (lf 3178785) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538661834773) (lf 16107315312) (lf 33538661834773) (lf 33538661834773)) (lf 120410416439491) (lf 13134568226422339960868)) (node (node (lf 87046200935750735069642768) (lf 3227975) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105015911211163) (lf 139650191573046) (lf 105015911211163) (lf 105015911211163)) (lf 132505178595529) (lf 68727060930605))) (node (node (node (lf 253959) (lf 811091) (lf 253959) (lf 253959)) (node (lf 101716168335497) (lf 3506557) (lf 101716168335497) (lf 101716168335497)) (lf 141300197744829) (lf 104576584825608357357961242)) (node (node (lf 118209782161559) (lf 3219847) (lf 118209782161559) (lf 118209782161559)) (node (lf 7449468967) (lf 13422878792) (lf 7449468967) (lf 7449468967)) (lf 127008023109831) (lf 9371954918371161194702)) (node (node (lf 6241394717) (lf 3326247) (lf 6241394717) (lf 6241394717)) (node (lf 93696104730989123407757334) (lf 10201366552) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7315628109) (lf 130857454854310)) (node (node (lf 2885984291) (lf 3342675) (lf 2885984291) (lf 2885984291)) (node (lf 68723839311925) (lf 123158187999296) (lf 68723839311925) (lf 68723839311925)) (lf 12470404365078690807826) (lf 69826438291535))))) (node (node (node (node (node (lf 286739) (lf 140203907735787) (lf 286739) (lf 286739)) (node (lf 6644129827) (lf 3490135) (lf 6644129827) (lf 6644129827)) (node (lf 106115557187757) (lf 12885884992) (lf 106115557187757) (lf 106115557187757)) (lf 1810629)) (node (node (lf 9961593105864873607174) (lf 8121147495) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521160357) (lf 3441023) (lf 128105521160357) (lf 128105521160357)) (lf 141300197744817) (lf 122610379350171)) (node (node (lf 6715326495144419672198) (lf 3326211) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16040468655) (lf 15033171975) (lf 16040468655) (lf 16040468655)) (lf 1646665) (lf 9371950412022486253726)) (node (node (lf 10805813403) (lf 3195179) (lf 10805813403) (lf 10805813403)) (node (lf 104465954168998) (lf 10201563160) (lf 104465954168998) (lf 104465954168998)) (lf 14027432133) (lf 1908841))) (node (node (node (lf 172037) (lf 9372026984762365821102) (lf 172037) (lf 172037)) (node (lf 95119098552483) (lf 3514795) (lf 95119098552483) (lf 95119098552483)) (node (lf 69823350956063) (lf 126458199326806) (lf 69823350956063) (lf 69823350956063)) (lf 103367511405016791359471638)) (node (node (lf 1319057) (lf 8389615707) (lf 1319057) (lf 1319057)) (node (lf 102815948431523) (lf 12214255621) (lf 102815948431523) (lf 102815948431523)) (lf 4765294659) (lf 12839366271999406604316)) (node (node (lf 88520954929301) (lf 3326221) (lf 88520954929301) (lf 88520954929301)) (node (lf 91882494649641645491191824) (lf 10200743953) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 114912455614601) (lf 123710025113761)) (node (node (lf 2080595991) (lf 3359031) (lf 2080595991) (lf 2080595991)) (node (lf 35737953542169) (lf 139649252048936) (lf 35737953542169) (lf 35737953542169)) (lf 14027448523) (lf 66528037642313))) (node (node (node (lf 79790579942186610048679940) (lf 132507192107217) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100616656707747) (lf 3178861) (lf 100616656707747) (lf 100616656707747)) (node (lf 140200686117047) (lf 15705309280) (lf 140200686117047) (lf 140200686117047)) (lf 48934106505241)) (node (node (lf 84672462880915) (lf 14093884496544902529118) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315234859) (lf 15435874309) (lf 7315234859) (lf 7315234859)) (lf 55530505183301) (lf 53332690001951)) (node (node (lf 32437673631771) (lf 3227927) (lf 32437673631771) (lf 32437673631771)) (node (lf 3691421747) (lf 14630469649) (lf 3691421747) (lf 3691421747)) (lf 1663051) (lf 6913024035)) (node (node (lf 8191210140627843104918) (lf 3350935) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105565532782744) (lf 105565330604086) (lf 105565532782744) (lf 105565532782744)) (lf 53331750395977) (lf 131407411765419))) (node (node (node (lf 1679505) (lf 8892402629997261095088) (lf 1679505) (lf 1679505)) (node (lf 57727649128487) (lf 3506547) (lf 57727649128487) (lf 57727649128487)) (node (lf 1581121) (lf 16108044400) (lf 1581121) (lf 1581121)) (lf 15101272265)) (node (node (lf 47832447000599) (lf 141304358904033) (lf 47832447000599) (lf 47832447000599)) (node (lf 15906218149) (lf 11274616839) (lf 15906218149) (lf 15906218149)) (lf 98530627489893313900199942) (lf 140202833862871)) (node (node (lf 120409073901723) (lf 3391779) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363464596172608782356) (lf 17046683665) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1053955576194228418) (lf 61029808365607)) (node (node (lf 123708011454623) (lf 3457353) (lf 123708011454623) (lf 123708011454623)) (node (lf 104466155389082) (lf 123157785346106) (lf 104466155389082) (lf 104466155389082)) (lf 132506252353737) (lf 132507057873069)))) (node (node (node (node (lf 1204357) (lf 132507192058063) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 3359067) (lf 11476983971) (lf 11476983971)) (node (lf 864795044787617948) (lf 119860189937736) (lf 864795044787617948) (lf 864795044787617948)) (lf 120960776175764)) (node (node (lf 1302663) (lf 8523800663) (lf 1302663) (lf 1302663)) (node (lf 6789194545579406164104) (lf 57349) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115557105825) (lf 999920078253801626)) (node (node (lf 1253401) (lf 3482023) (lf 1253401) (lf 1253401)) (node (lf 12819226791) (lf 15435874311) (lf 12819226791) (lf 12819226791)) (lf 57729796874311) (lf 53332690051105)) (node (node (lf 10805813397) (lf 3522861) (lf 10805813397) (lf 10805813397)) (node (lf 104465886920854) (lf 102265856147496) (lf 104465886920854) (lf 104465886920854)) (lf 15906480325) (lf 57731273498665))) (node (node (node (lf 1220741) (lf 62129856946281) (lf 1220741) (lf 1220741)) (node (lf 1368103) (lf 3375461) (lf 1368103) (lf 1368103)) (node (lf 69823216705567) (lf 14362312790) (lf 69823216705567) (lf 69823216705567)) (lf 119311441649815)) (node (node (lf 1543675923) (lf 8255135803) (lf 1543675923) (lf 1543675923)) (node (lf 129204361715875) (lf 12885426181) (lf 129204361715875) (lf 129204361715875)) (lf 5033746499) (lf 14832853197)) (node (node (lf 101715631349911) (lf 3260687) (lf 101715631349911) (lf 101715631349911)) (node (lf 132503030849709) (lf 426001) (lf 132503030849709) (lf 132503030849709)) (lf 128107132035269) (lf 123709622460577)) (node (node (lf 6375596055) (lf 3506487) (lf 6375596055) (lf 6375596055)) (node (lf 66524279119897) (lf 13422362676) (lf 66524279119897) (lf 66524279119897)) (lf 13893198023) (lf 108807456308923179341512744))) (node (node (node (lf 6198790635083801870468) (lf 141303419363537) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875314855) (lf 3285391) (lf 127005875314855) (lf 127005875314855)) (node (lf 105015911309471) (lf 139653010145376) (lf 105015911309471) (lf 105015911309471)) (lf 66526963769369)) (node (node (lf 29139004497941) (lf 14093884494345342271550) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009381) (lf 16107044869) (lf 4094009381) (lf 4094009381)) (lf 13490495683) (lf 69825364451415)) (node (node (lf 50031738740763) (lf 3490073) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959873587) (lf 819217) (lf 3959873587) (lf 3959873587)) (lf 1486230763086635074) (lf 59930162520101)) (node (node (lf 53328528793625) (lf 3522881) (lf 53328528793625) (lf 53328528793625)) (node (lf 94905178124558541550665770) (lf 123157516910646) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 101553310987325458780586000) (lf 129758144315562))) (node (node (node (lf 1417373) (lf 1007735) (lf 1417373) (lf 1417373)) (node (lf 89464347826477860678582308) (lf 3187075) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 96716463925156082222497824) (lf 16107110512) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1008925627905540248)) (node (node (lf 84023517438318590189256710) (lf 141304291786976) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3288719403) (lf 12214255623) (lf 3288719403) (lf 3288719403)) (lf 127007083520195) (lf 122610245099727)) (node (node (lf 1286173) (lf 3195173) (lf 1286173) (lf 1286173)) (node (lf 1499191) (lf 100065759117336) (lf 1499191) (lf 1499191)) (lf 6241755211) (lf 108203214782563847118569510)) (node (node (lf 123708011454617) (lf 3342667) (lf 123708011454617) (lf 123708011454617)) (node (lf 33539064504365) (lf 131953878499386) (lf 33539064504365) (lf 33539064504365)) (lf 8855446076609906933904) (lf 131957301805228)))) (node (node (node (node (lf 1335431) (lf 140203773485287) (lf 1335431) (lf 1335431)) (node (lf 29140078338083) (lf 3277149) (lf 29140078338083) (lf 29140078338083)) (node (lf 35738356244535) (lf 15705112648) (lf 35738356244535) (lf 35738356244535)) (lf 52232775721031)) (node (node (lf 1695903) (lf 7986667575) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123400) (lf 1089553) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197630113) (lf 1810525)) (node (node (lf 18143619768329) (lf 3211529) (lf 18143619768329) (lf 18143619768329)) (node (lf 1450033) (lf 16107044871) (lf 1450033) (lf 1450033)) (lf 99135754527523827993837576) (lf 12986944728738600517664)) (node (node (lf 14832345237) (lf 3309873) (lf 14832345237) (lf 14832345237)) (node (lf 31339772813337) (lf 119858042454056) (lf 31339772813337) (lf 31339772813337)) (lf 5436465227) (lf 66527500755017))) (node (node (node (lf 188423) (lf 62129454063665) (lf 188423) (lf 188423)) (node (lf 56628003282983) (lf 3539301) (lf 56628003282983) (lf 56628003282983)) (node (lf 96114251527134608856825886) (lf 126458467762266) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 118761685827734)) (node (node (lf 1812127763) (lf 1711436586065559612) (lf 1812127763) (lf 1812127763)) (node (lf 1053937981860438178) (lf 14362001413) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13356277955) (lf 1008927827197264028)) (node (node (lf 101715094446217) (lf 3473683) (lf 101715094446217) (lf 101715094446217)) (node (lf 106114751766697) (lf 12482723857) (lf 106114751766697) (lf 106114751766697)) (lf 128107668971721) (lf 9445746397716005191840)) (node (node (lf 12819112095) (lf 3277113) (lf 12819112095) (lf 12819112095)) (node (lf 66524279021593) (lf 819252) (lf 66524279021593) (lf 66524279021593)) (lf 16040714439) (lf 132506789159081))) (node (node (node (lf 368657) (lf 141303419347153) (lf 368657) (lf 368657)) (node (lf 127005875364007) (lf 3408241) (lf 127005875364007) (lf 127005875364007)) (node (lf 140200551833775) (lf 983140) (lf 140200551833775) (lf 140200551833775)) (lf 12691900403601495359512)) (node (node (lf 10537312403) (lf 141304358756543) (lf 10537312403) (lf 10537312403)) (node (lf 11879686315) (lf 1015813) (lf 11879686315) (lf 11879686315)) (lf 1630279) (lf 69825364418639)) (node (node (lf 87421711769747) (lf 3277083) (lf 87421711769747) (lf 87421711769747)) (node (lf 33538930286643) (lf 1916945) (lf 33538930286643) (lf 33538930286643)) (lf 120410282221763) (lf 13134568226422340206628)) (node (node (lf 53330676293661) (lf 3227973) (lf 53330676293661) (lf 53330676293661)) (node (lf 105016045559979) (lf 131953610063926) (lf 105016045559979) (lf 105016045559979)) (lf 123709085573325) (lf 62129722662989))) (node (node (node (lf 253969) (lf 1007715) (lf 253969) (lf 253969)) (node (lf 128104447402149) (lf 3416479) (lf 128104447402149) (lf 128104447402149)) (node (lf 11806208975238511067168) (lf 17046683768) (lf 11806208975238511067168) (lf 11806208975238511067168)) (lf 51133398278171)) (node (node (lf 118207768879251) (lf 3162371) (lf 118207768879251) (lf 118207768879251)) (node (lf 4228243499) (lf 12885426183) (lf 4228243499) (lf 4228243499)) (lf 118211393151171) (lf 140202699612319)) (node (node (lf 6241361947) (lf 3211559) (lf 6241361947) (lf 6241361947)) (node (lf 93696104730989123407855654) (lf 117657945423896) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7315529805) (lf 128108608413863)) (node (node (lf 8265006124671624741008) (lf 3162451) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 68723570860061) (lf 109964048269376) (lf 68723570860061) (lf 68723570860061)) (lf 5839151123) (lf 62129856897071)))) (node (node (node (node (lf 1597603) (lf 140203773485231) (lf 1597603) (lf 1597603)) (node (lf 55528894308389) (lf 3408225) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738356211759) (lf 139651399532616) (lf 35738356211759) (lf 35738356211759)) (lf 52232641470487)) (node (node (lf 270353) (lf 66528373047352) (lf 270353) (lf 270353)) (node (lf 1342104577880981547) (lf 11274616837) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 9445602264933595480224) (lf 68725718605901)) (node (node (lf 48930482233365) (lf 3195149) (lf 48930482233365) (lf 48930482233365)) (node (lf 62126769446957) (lf 1015815) (lf 62126769446957) (lf 62126769446957)) (lf 128106595147973) (lf 141302345490653)) (node (node (lf 2214846491) (lf 3424565) (lf 2214846491) (lf 2214846491)) (node (lf 66524816023607) (lf 15704850472) (lf 66524816023607) (lf 66524816023607)) (lf 7449731147) (lf 62129454227497))) (node (node (node (lf 1237127) (lf 13577312605488242360368) (lf 1237127) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 3457383) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115691405471) (lf 14630748250) (lf 106115691405471) (lf 106115691405471)) (lf 53332287348809)) (node (node (lf 82814444134824463330082835) (lf 69827243532351) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1417261) (lf 15033171973) (lf 1417261) (lf 1417261)) (lf 1613893) (lf 69825498701915)) (node (node (lf 7969822186296669536392) (lf 3227925) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 7084346957107568115856) (lf 13422362641) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8560226109437932765320) (lf 6913040483)) (node (node (lf 14966579355) (lf 3522875) (lf 14966579355) (lf 14966579355)) (node (lf 101717107875993) (lf 983092) (lf 101717107875993) (lf 101717107875993)) (lf 53331750412365) (lf 131957033337000))) (node (node (node (lf 630829) (lf 141303419314353) (lf 630829) (lf 630829)) (node (lf 8486322024707295297670) (lf 3359091) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9371810785588751548574) (lf 131956831289446) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 14564384921)) (node (node (lf 30238247673875) (lf 140754602934462) (lf 30238247673875) (lf 30238247673875)) (node (lf 11879686309) (lf 139271) (lf 11879686309) (lf 11879686309)) (lf 56630151028807) (lf 123710025195727)) (node (node (lf 120407060603027) (lf 3211553) (lf 120407060603027) (lf 120407060603027)) (node (lf 33538930286629) (lf 983057) (lf 33538930286629) (lf 33538930286629)) (lf 129206509461699) (lf 1892455)) (node (node (lf 88521357631641) (lf 3342663) (lf 88521357631641) (lf 88521357631641)) (node (lf 104466222637226) (lf 105565599039546) (lf 104466222637226) (lf 104466222637226)) (lf 132506252353743) (lf 68726792429645))) (node (node (node (lf 385031) (lf 811059) (lf 385031) (lf 385031)) (node (lf 128105521160359) (lf 3539325) (lf 128105521160359) (lf 128105521160359)) (lf 106115691389105) (lf 104576584825608357357895706)) (node (node (lf 100615985488019) (lf 3227907) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449600047) (lf 14362001415) (lf 7449600047) (lf 7449600047)) (lf 7896134315035445444742) (lf 8265145767599913156766)) (node (node (lf 4093878293) (lf 3375401) (lf 4093878293) (lf 4093878293)) (node (lf 93696104730988573316399126) (lf 126454038577176) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 14027432139) (lf 1071984270166769830)) (node (node (lf 6644080675) (lf 3359063) (lf 6644080675) (lf 6644080675)) (node (lf 68723839311917) (lf 12885721152) (lf 68723839311917) (lf 68723839311917)) (lf 14832836805) (lf 69826438291503))))))
set_option maxRecDepth 524288 in
private def p2314786 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x21aa703c06500ce02ac3f6886c9c0b315460c87a51741380e0da81c1093d238e224881511c5380640985dd10d537fe22388de9bfb0f046fdc1ef028137e6336873a9b6713cc3bd499d9b6626726fbc3b3114537d632f86369be71b943994df18f621df26f7c22f04e1367e3228d9e9bdb19144514deb9156232a6f4c3a91a51379e320889a9bcb19046944de38c82227a6f0c8ab1b05377e27886369bbb091c1c54ddb910e375a6ecc7870f01279e52e89e69baf1e5c44d4dd5901e1dea6e9c7871139374631e889e9b9f18f44514dcd84aa0e2a6e5c88b113937263d088a29b8f08bc1bb4dc58856363a6e1c8870f1622726e0c7a3113936fe117877c9b7b1ea444e4dbb916636de68f8a729b6729dc4c04daf950628ba6c1c8910846232a6adcd0b0c45350e5368a029a232a0c4ff4a359a0628ba487ca351192243c544411b95a6360c08d494d810e10d44978a4f1385242e270876882372b4c08d88891b65046e55b8ad30236037455183af1b5e2a9c4858aaf129a2b6c223889f110e2b1c4518d111a85253608d8ad31b6e2a8a485c3af1b6e2b6c6dc8029004e009443a8369133a242c4a6812503b2356a6dcc3af113d36de1d78d809b5f2b4c1d78dae9b6b221444d4db38236227a6d8c94314de2572688c7990f5a34426b7c59b1add34466888ac69b5f046c6954a1b874634aa499ca1b1213021c48489329b5b0fcc1e84dab8be61aec33e4d8d896e140208dcd8d023536a60b483e682372adc08d8ad29abb1e6444e411b81ba357456d86511566046c68384f5158e221444e878b1585369e442889c9b4b22343fe88c69b47367445b4da189ea18da68bc02b0052345a6cfc88911353676653899e9b371fcc6ccc73f0ed1365e39f876c9b2b10ec1c44d93849e1df26c8c45107c1363e362888f119536363248ad29b17272c23c4d898df2361e41088da9b0b13d43bd4d83875e2a8a6c0c885113d35fe4638d7d9a3e28726bdc029004e0094092836d1af335b44a64d7784f6126a6bac30f013535ce6b689ca9ae31b2438d8d6f8b3a231a6b6ca77133935ae3cb88a09ad31b7431a4a3194ee28c26b3ccc712fd253e513894e9acb1b9c46f4d6389ea18e26b0c9a7150627226afc99112a329bc4a84d4f8d72353a6aec64f1ab734bc55f4d5991961694464492b810e0554495895394e2254a6abc7d50f1234026aacd4f1335354e31185a3118d35463fc88c69a9f244c54088ca9a9b0cf42504d4b8f52228a6a4c3ed116d260e48789829a8f220c4cd8a8314bd351637785610d29350e54f824f1a830eec1c64d3f8d72231a69ec80d11b934ee127838e9a7329dc53a4d37921629d445b4d35849e0e2a699c6b9119534c635c86349a5f196c37386349a5b1bcc31d4d2b9116227a694c889113d349e2b186949a4b1aa434849a592222692691c33d052d348667589a09a3f2a0c5404d1d8de218ea481c90302a9346e34d88b69a33137c3b44d178e7e1d624bcca6b12f134561e789b9922626e2689c029004e0da2688cab31a1f13d46834d0d910e2282685ca0314da2a1a684c4f50f01277653589dc91fb021c47e892a8d9b224c2f986cd09ca188a47ec8fd130e0a72683c65d0c6d262e47586610dce1cea481c9571206262c14e4d0586920fcc1b24d03950628e2680c73f0ead24361a38a81150e244c486899b139226ac1b3847302220de267bc5b719ed33fe41185b7013533f615987d099f720143e84cf9910a232267bc3130135334e6698c4699eb16143494cf381d603a46574a3f94ba28fa669ccd31899339622a8cd58df62392669ccd319aa0ac415982ab169a2c2456088a5114e313c61985630ac2156c010809b00ea33940b4845503320f82678c3e119df07143484ce599a6335415882b3169a2c2456088a5114e313c619856319ca0084676c1690d2133ae4878a3499b7039c1bc4cd984720dda669ccdb19b2335415882ab169a2c245608c4d114e30cc0b3816119ca334c03a868d19d316443e44cd999d21a5466c4ce999aa0ac466c8b4d1612336c672c6f70dea026a66ec3a9113933565848b4d19aa313c6728cd30fa2337462688a71866158404d8ce788a60f9a672ccd5189e337422a83e699bb2d345848ac119ba062c66c816719be334c66d4cdf8f961f44174858500e933765a68b0919b2059c1ef8cdd0fa21584626809b114a337a671c6650c6d3386187821099bf114c6274cdd837a2d3458483130136207466dccd5189d33666198cd7914e313266ac8a51899334e40f881d013533464958ccf80c2247e47e891e999b23dc0064ccb8ac61f3a664c00d00c223dc537891c998f2a0c4d34cc58f361d5a661c92914de27c2660ca390ed132fe2b08cbd8dea1a3265dc8910856232265cc7d5196f0ff445a4cb589ea18ca659c4eb1963157425e4caf847608f4656c00d010e23ec538892a995724ac0434ca9828a03240634ca7921a29e2652c4b90f91328e1df8140994309243c04c9f81fa18da64ec791110e227264dc24f0f0132663cd889c992f222444e4c958f22226a649cbb90f222ef2648c3a9178d323e5e38c8d87662e32645cc8b1846192c6064c8b8c8219146084c89979219145e54c87990232165e38c8387522ea2640c399073e2eb263fcc7d18ae31843c48c6e98fb31f4628879118a931f63c5879b18bd31ee61286411885) (ReplayFast.packedGroup 6 0x105424f4d819b022da2743c01d09f6041c31d4e7d902e236a73cce871cfa2d545988e7919393b863f887ca9cfb3a1c489863501fa2ca43198e7d09ea2d0432888a31cf22cc2743cb35111639f475a889c9d0b03141f04e7d8f4e3a1c5a04e338c461da4502ca3f140928f631f8e8494072d845b2891301561804053806300ce1adc39d8b510d2e2d244538ee11dce2d743ea88b314f229b451e80a9014a1e6c5018b451d2a3ad459e8b3511d639f45b486331652221426b83b71136366c596865116aa38cc70a4a0396a2180403180670d6e244c05580a70e763b847738b5d0f362d9434b8b49114e1f544598a7914da280c1c880a50be63b5444d86450c922d04594814102860374304853d1662135c1d4862b167a1b3c4758b689dcf23b459e8b611dcb0ea45984ee1922602ac30080a700c6019c35b873b16a23b845b0879b1dca2d7444288e716d13b967708787122602ac30080a700c6019c35b873b16922d944538b51014a1a5c73387a119321e2c3048b4116ba2d542a188e709ae13d45b48b450d9e17cc77188b314f229b450186230c56192406e813b16513b8e05580a90fa63b3c4334ee19dc22d1476a889d16c13b8648986010c6618d45b0889d1116221c59a8b5501fa13d45948ed716813b7e124877c9dbb01141384edb8fe21f2276cceb51cf22cd276bc65111453b564448b609d0f02ac05287870f223a1c2a14ed394ba296a768c41d119139d6073839d1cca108c73a8378925b24b404349e994de27a42a74ecf900a2d62755ceab11b53b363d688a29d971fc44344e2f876e38bc5964a25944e2892764c01d02d2395a761c7d50ea9244e5b0891316613a8e45483f3116d3a8606e862492273b2459e8ea1168a22244898b5d1d4602a40528ec307220e641d68e25166a2cb438f8b4d0c82226c3c387911c2a2d52761c8891d853b267508b451112244c5ae8b3107523b0a756c39f1a5535264548d4892273a8c4898b6111d22cf438f8b4d1d422d144448e6f1652190405380a51d5a180430581429d5b0e4469449139d463a845a2869712262cf45b08eab1d593b1e69483b516513ab605580a91d5a21aa758c45111b93ab63c388891136227432283b316821edc5964b398c9234a2489ceb1166a2d9405580a9014e01940318b311d5a23642208869167210443e988a907e6128c48988b89d5b3ac459a8b650152029c250849f07d23ab4489c91316c13ab605580a91d8a22ea489c39114e6244c7568b491a521b843208b4c9d63111c75588dc9d5b229c2f988891d5a3ac2762c7d31d5621a2758ca5f11060d1c5984ead9d560e4444480ab015221ac3c38ead168219144504ead8f622d5439f8b509d57201c5ac4ea39d42023404487050d521c1a750cb611d423ab459a8eab1d462d945b486b90d2e3ad47588b5d1d8732645a84eb19ba6229405580a91d613b066818a729d7f22dc10f8a7f1d7b26941b24ea19d422d8275dc83915032a0475cca8314a93a86751871f169a3ab459a8eab11e63ad4750889f113a193c59483c1165a3ade3d18b509d433ab459a8eb51d56227c327864b16523a845a04eb587322cc2759cdb7116d3ac6436886b0fa61fc44598eaf9b6e231a756cb611d5618043038b51166239e444e8e67815602943c387a11ccd3aae7518b691d5322145b04ea78e2e22dc752cd39143d3a8e03380630dce1bc435b4ea18cba02ac05380a50282050c3188e9f8c1214f274ec64b1d371e9c44d4e998b9a192c38a4e97868e0d92730c4d71cc13a5605380a507220e7c1da8b35165203f432f81409d2703f46fa4e6f8c9e39ba6d7c21f1a01269e6d789a69d23087c3ac4e8f90961f22746c79b11353a2e131883a9d131f4c3aa4e8789ea2d52742c5cd0e293a0e1bb8a87135729b44d54e81950e39fe5368a3c9cfb029c0528e7b81fa0ef40a04e79814e02941c883af165239de07e81409ceb281c51389ae9ce7280453b8a609ce3029c0528391076a05045944e6f876a227a736c3e9116d39ae10f836c9ccb225c7324e6989ae14f24ffc9ff1226287438b4e678a8a2d02732c0e70c49398e190883a9cc31fc43b44e2f815202941c883a31c5d397e3c58d0c9cbb09543c24e5b84aa1e0272cc7a11681395e2b386949cab02a405287870f460a6459649cf88e6244648889ce9ca71b144634e51869e0de2653cca71465393e2e688389c9b17344204e4b910e1e2c44d4e498722227a723c4c70ea939162fa88f89c87105c1bc48fb94e223ea720c4f50a7d334666880869c7f02ac054806700ca20343f688669c7b0b3c1648478998313842e6883914aa2a0c4498cc09c770d1c1bc4e258152029c1d483991c4a2cf271cc0cf06cd38de1f584729c6b0ea41a483eb06c938ce3da8b409c631ed43bd491d923a0182717c297049e2cd2716c8a311360ea41cc83ad110a221c59e8b35165a2da45aa8e2b888e38a61278e0c999b1ed41db8b2c91f323e46664e2789c2188a712cb351c47111c2504e2187fa22da528c087100224c450c8a509c3f02f40aa4e1d9a421d5a206ca6f13d1102e206806f0815386e39f8c611c3320146344e17914a22dc5398913150232ea70ac3bb1c27093c14b4e119022383e129877c9c1b0eec1c34e0b98ae20b43ce8c7f09ea306a6eac4fd1ba938167028e0b17261e7c6094e0b8f561e745cd4e099022)) (q (ReplayFast.packedGroup 6 0x27ec2fe496593ee17f24adc9fd0bf925664fc85fc85ab263c16a420992ce082249cc969041124de4b58208926b2594104418592b60612498c959030902fe49a80be925f24e405f4927926e02fa043c931010d248e497808680c3249c030492192420182483c92300c10036483800c920b241400649019202003247fc8ff00193f5e447889a9de31e24778490d872e24326ebc6451bad29764478a5c9ceb225c73a4eff8faa3bfa51ac73f146935c64428d7099e700dc6794caf807232ba799c8751e653a1e00c8e8691ef00a447b4f9591223e5279bc8911e6d394e4478e529b3722346cd4e078152381a6e2c8ad1b893d1e3c48f469e63010c7984f2d877a3cb26d7c78f1b5d238e47488e29c4b0e447124fd5873234aa6f4c6411bd133fe0218cfe81df00dc077432781420c9a192c0a106490ca6050832883b7027c0ed41dd813e0772068c02701a132ee4568cba8647028419142238052088a112c029044903b601b80ec81e300dc07842418072090211fc039047d090e01c824289cf00ec27344e9807613a2264c02b0991132e01584ca8b9f028c2e74049804a0122023c025008d174e05185d28ba3028c2e8404b804a012a7e9c8a5196d3f464528cf89edf0b647b74fcf81523f3a793c0ab1e4d36360218d8c8bdf02ac2f745058086141227fc04309fd140e02185028a03010c2804053807a014a2f8c0ab0be117a605585e88bdb02ac2f645eb815617aa06dc02f01b50d060548340867f02a419f434581520d120f8c0a703e107de05381f6809f00f40274051807a01420f9c0a703e533de0218cf6820f00fc0834109807e0422085c03f02150976020825c84b3010412c410d807e04321a1c0a9068508b6018822c83eb029c0fa425f8082097a12dc04104b5135601984d4845700c41154229806208a27abc0a71ead39ce2c08e7291ef1cfc3a28747001a089447b8a6f12d93f3e16b83429f9b07641d384729f9701cc2094fc9809a05027e3c4fd0f093f162b087c89f8707a42514fc18b7216ac4354fbf90ca16b44364fbd8a1220e27ddc6451a513ee62b0868c9f6f158440c87c89f6b01342a14fb38ac216ea6becd7d0e353ec635c87349f5f01340a14fad82ce0f827d5c365133f29b44cf4fa98c9e227a7d3c18709393e9615183149f4706fc1f04fa18fca1f9c03a49299252021a7cfc5550f913e7628c851b094e132a7cdc6a51f33101445b4f9785fe0bf41bb4f9588663e4e36588ca9f23033c20283669f1f06041b34f8d8b5e1f22492c061143224927c5c64511353e263678f878be6188a7c2c64b11353e0e432858b10d529762e68ebb1ca5296e52d8a5d14453e0669c8a009e9b3d3441c4f7f914a22d27bec6dd0c653dee27a8e309ef3193c44d48fb91f600327bbc3911139247e1918061123e264a4ebca6b13ad3dd617982f106ed3dce15883de9ee30fa41ef4e65910239924eaca7113a93dbe106822a9edb083c1ef4f6b950220ea7b4c8a70d3622ca53aca7714ea22d27b3c81711c93d961cc8dca9ec718f444d4f61912a08ec3a3876a9ebf178439a4cc38ba2330c0434f5d85660f7a7adc39919313d6637888e49eaf06cc0c381f29eab1f5445a4eb98faa3d3a51cceb914713d4e2af84bc9ea323b42f3886a9e9f20ec7a6c8b51e9734e452b47eb87ce0f7c0c58cde8fd31fa403987ea9e931d5c3ae874109913d1e39f888d0fe61daa7a2c24f070d3d0e1a7842b07a13d0620e8bc69e7f3cfc448889718613cfe5e5888f17b93cf6444888b17953cee632888f184d117e12a838e88bb117c04a845c9e7329e451086a5116e05ec38b4f3788663cd636c88ca9e6721ec43f8e7911913cc62278cf68d871b0c38d85990c453cbe246847d070d3cb62228f2b81f20e22794cbed07da300a793c58b0bd13c961cd834f082e0dda530ca61110535d60208d749e472054790c45311b93c7e199881510d53c7622c88de9e370d241a38bc49e33116437d88de9e1f087c7878dae9e2f2c7404d4f15838218ea789c73f18b924a653789289e1f34841b24e738972159a51ac769146a1d52733c8831ce6188a501ce67140636043548b6111123c3a788c8e511b6110447a4f0f9bce2d32733cb5116c2181c3008e66949b29bc5264f0d810e03b44978a4f12913c2e1a483649e1311441c74e33912638ca783c34719b5394e4528e529e0b22944594f0386422102780c7890ea93bfe3ce88b31dfb329c3ab4a3394da28ca6c0cd8116c139e673c8a889deb108c779c3471c420e4c7554e918e7e1e3c7484ef1914a1f546cd8ec11165396653c89e594da27926c0cb45122602a40528e5916d222147788ef51b02226c3c38e951de62cf45aa8e15165a1eb45a08efb8cba32d277cc6a9140536067788ef51cb2360277aca03122618f431a80fd1652193c3548b4c9d1f3a3c5ac4ef1966a3ad477a8e5916d2221450189130d522d34778889e9def180431a4ef596aa2cd472c8b69110a3ad4779889c9d5729e44d58378936327444d84e79947e1da272cce591cf22d7448988e71d553bbe00e80c51cad39664898e7916ba2d347778e7916ba1e1c7798b55101a1dec27a8e5916a13bce3c58b509ddf3bbc4458887166a2d5440688e5088e2cf474a88a31de318f43258cb516813bbe44d889d0c7a193c75a86351ddb2ca4775c0fd166939e63008e789dd3) (ReplayFast.packedGroup 6 0x127a862c019002a0102861c36702e60f42860c953130e0a741e980b102a942fe18b88408a37011428d50bd843e1d72495c2f9125542ee2d88e72a17313d43d890b7900a1dea85ac3ad211b0d2484650b3a15a2f02858c5fb11fd42be1d9889ca15b2e94855cc7518b242a61d68dc0a14f03f468750a5a0922272851cb53161e3342850c7ad1825427e32f909d81fa18d284dc5f9141d08ce11b8233195942661098e348b8f171c38a50979c6a09ac23850959df6343c6c285b903861c0a849c32108e142461de908f81fa0e22846c3ef2117086c1b25089833e32b2843c5fb0bf2053c65650859a16231a841c911151942064d590009c671384719507f86420e94238507d88560de283dca0f20f32a1446350778b5217a283ac42f085a3342839c0d112022502838c0dd071141be0a88cc8a0db24fc490506b8146027c38d49ed92ae27b42a750699886309435d8c3496932d2400c8015002e284255ec321157927a64f489d2a0cf0d245075051a0a2054a832c8ad115e3102831c74709d141862168f0ca0bf251c496505d941e2a126d8c1a1029a05440ed8db101d9416e0ed890712c141665d986bb1761415e6148817184d41564af81daa09f1d04827505392ba076a6aac41d1aaa2bb2828c9531955413e3a18caca09b17cc312504ba0960ecc1d48b8aa0972e441d68baca09341241d083ad175141265c583991719411e1d6889e95db0fac5765045915a22ac5f25043a086411461986cf1845411635f86c51841410e6278c310d763102800c34f06ed3d067a09000a0830a943e6503f98961a6c61e503d8df21bec00c503b8b5616d42a15039882e0fb4238503785661faa81acb99206719045ca50318b961714668502f97da300c20b83d0a05b392c613502b9732192c5c95029913622144458bdca04f313c34d8c40a04b316c3d18ba6a04706e40f95021861a0c44108501f84a61e1280ec2b31f421f2a80dcfa10f91406604c85b10fa22b8415a50178f621dea80ac8a917d9404e79e889aa02316d42d884bca01f010c01f86368217070c085500d96e23ffc5b745ef8b5617ba805c1d90e3140262da8504a00f229c61c5005883a10ac5e34f4191963ffc7a05003837e05aa800cbdf1b062f127f2cfe518cd3ffe448842b11953ff62dc88290e03025438246fd8e02025c37e4ffb8126023c3824ff99096214c3e44ff7915222945fa4ff5838604227f9cff31fea192c3288b7a9feb30443278b749fe7312c5c2864d18353fc6269853c9fdf133c29e4b1d9fb62c727f6c1c302193fae3cf87a918ad3fa605280509fcf3f9c5c6839d16d53f9e1d8839b16dd3f963ea8c529fc72b545b080749fc32e8c5f88bbf1622315a7efcc430c9e2df27eecc430d3630d27edcf0f184619245bd4af592261abc57a4fd982060e227e7c8a711522f927b7c2d70f953c3e320864f16ed375e532864114d9366e25c84d11609325e4548ea311662c963ea8bb696431df43c285290f7d2c766258c2d0c862e1258cc02f0066183a58acbb5176219045df4b1187e622a43ea8af91b3a22d2586c693160a01c40b54b09808601043c246218c420dea582c7c915c21fba580cbd914c6083c1c34afd8f52325a57cc21f1a092bd634286b115c201d2578c1a112512bb61a48ae9874a087c1b24ae58ac612f2570c7c905ba1f4255ec89515792b660ec83b108f12af61a78417073608e41bb8d6108e12a4e10e8d0094b71c6452d88409507221c6eb4a778f1e3c3a538c791114529be3c48d9a80432b440104a6d957229b2535cab114d529a65548a6894cf2b645334a6595822992531cad514c5298656e8a6094bf2b3452f4a4f956a293a516caa5145928ae54e8a2a94532b245144a27958a289a50ccaa11431284e5568a1294232af4508409b9532026a4e3ca99138d00f6016803c813b00c47b7405386023f3a028c02d00a5013e016804e809700b40284035813a00d2023c09d008d012604e804a806b00d40244047806a011a025c0350095026e549809a8033006404d4017802e026a00ac0150135008658c802094db2c040104a6b95f20082534caf10041299e590802094cb2c240104a63963a0082530cb250041297e58a8020949f2bf40104a2d95da0082515cae5004128a65888020944f2c340104a1995d20082509caf5004128465828020938f2b84010409181220082047c08f0041010e021802080830104010403d807a0082049c093004100fe01f802080c3271c030400d938e00324ccc9c7133125f64e3897c810f28640434905943224124b1ca1912c5252e50c894a9237286448d4923949e248a483ca4f120d2406527890093db293c4f6495994d6256247fca6b11fd282e5358a0a92e329ac4b8494794d6251a49fca6b127d246653589188e9329c43a449eb94e227aa4c3ca71130d25be538896e927b29c449e496594de25924e0ca6f13812616537898492eb29bc4ba494394de250a4fbca6d13ed24e65368938941f29dc530420994ee082205fca77017d281e53b8a10937729dc4dd498f9506263a49aca83126927465418a0e85ab274416a493793a224da0c2c9d1030926fe4e889be9263289c498492f944e24ba4feca27142527ee5138a06910729a444149f994ce220a4fbca631105263e52f888292d72994441474994521d224b4ca2d0e91259e51587488bfb))) (q (q (ReplayFast.packedGroup 6 0x30b431f8c1b20aa259c1b5821f155d415646387f918d231bc3f3905492cf248c4b38941000e034286cc33b10d943062158bd9170a16fc20e8c0716be2c6c569842d085e10541a483f307923a8c7cd88b50d461f4c8478c2d0c7e306c62b8c69043e1f843ea8ccf120e24746378cab1282261482a8a87150a267c4dd836b01a2001c05890f4a0ab231c6d287f118c21ec4432877d0f960c0c19d8255056936fe85983c91fee00d41d6842b17b20eac5c285bf083a301c5af8b1b15a60e44216842f082a0d241f988fd1466267c6a1897d14e629f468f8a2521e61a5c35186a5198636fc70fc3ad07562e141c8908f155e30b410f836b0192183c25f83890eb6037443e862492fb0f247fb8391075a0eac47e8d43133e10ac5ec8b850b7e1074216842f082a0d241f98ea31f3622d43518cc3143a347c4be88c69b7f19ac60d8dbf127a333c48d8de384360daa6dfc95f1956076c6a3c5c10e35330e1d683ab170a2d7c58d8ad30722423c6168aaf043e1f841b58ccf120e257c655894103b603442fb86c2955f0eb462b497d87923fdc1f988b51d461a8c7cd88fd1a86267c2158bd9170a16fc5af8b1b15a610b421784150692423c6168c57043e1f841b58ccf120e32ac4a085a301a202bc31448fd88562f645c285bf16be2c6c569841d085a10bc1f98a791e7243fc75188b50d4625f466745bf8d721b1484f8c2c84871b2486a8d6f0d46416c38d4035885600d45af8b33113e369c320864f0c961e645a18b27167e429c5a9403587e60d2401a8a79133e0d9c785821515f2423453e8a2514e6347c4dc842d085610bc338894f18ae369c320864f0c96090c3cc87a900ba1a940bc817307a616fc32588fd0e3235bc66148fd8d9223f24b4c0fd027d090e2158da70c82193c3258799048616fe5718aef15fe2bec8538b0e84870fcc53c899f1e1608541a48367211a344c53e8a2514e6347c4dc842d085e16fc35182428b7f193c20e842d085e16fc667895f1956076c3648d6f0e3116fe327841d085a10bc1a483f312d2259c2df8719218241524b4c42d085e0d241f986c912cf4304655403586920fcc7518f9b0d4609b401a899f1a263c2c846836715f2085449289071282253c62b864f01a2002405a89f71b4e1e644b3494f95f2387a48dc0d1170a02d4057865f0c4a30b2136cb5f1b822d3a01ac349006a09b4013802515a6046c689864f0247268c4a7812284db00d41368fa91635090e883824284db00d454383f31d463e6c216842f079209b408786a3116a193c3858b1d1fe6231c3f88c571fc21f846378ccf195636948778c6084db19c413689a11306266c4de83f3116a3a8c35186971f36227c48d8c6912d225f63f08c5692d32a1c46387f1137a1f4c20e842d085610bc3388349120e255c3e5829b07a6055488480bd131d246e216842f06920fcc35c86c91956333c16390d907a509b64de8ea30d463e6c216842f06920fcc785908d220e0854121c92521fa0f4a01ac03504862e146e08b7c806b09b401a8de315a509b66f28b1a806b2a1c72987f10d8a3a8c35183f3116a3e6c20e842d085e19c41e4891b0c8218fc62b8fe1043e2be43f089a1199e260c48b8993195600d41938da504e609b463087871b7d2566785908d042a332248dc6c5137a1074216842f0692440487f8ccf211a0b1c4cd83d31a220554289c5f7016e1892121c243185a37046124243883a10ac20a851304862bdc8488aee8a272abc8488aa684872a1c4de8ea30d460fcc45a8f9b085a10bc338834912b2440c38588c704860f4c1638ccf124a32ac4c68a490ff20a743f182071a8e2be2121c8c7083a10b4215842f06920fcc88389a11336260c4c7910904361f84166910b02aa001c004910d1b4a259c4b4891b12fa090c289510d810e24b44b389190ece144a885c95512ae24644bc89231b4a144c1028242a213333c492890712ee264c6558a4912ae36943fc8155064e1f8c003821f0e96090c1375107869242341b389070162255c0aa51038856441c217842d083a3e6c1f988b51d461a8c88190ff199e1f8470fc89f18ad256675186a307e622d47cd842b12b2387c883cbd91b822f424acca87137a3a8c35183f3116a3e6c21683490e1625641e982c7124a241c4c6829d220b001c00585fc92b310b4215842f017a05544aa8957123225e44ac8923120e002c6d2821b211a0b3412189a11306144e137826d0a2600d270fc9bd083a10b421783492202440c87f8ccf058e387c1e950ff950e28844af90ff1955440e35c909ea2032a1c510895712a2248c4ae86c921ff35bc0ed871aa1fb263414e4d15a11a0b1c68a899aa1f707f411250f9947e25aa6a9c6d71aa5356e36b8d5b1b4943de8478b94a1eb0a741e950f38e2e231c38a81c90b3a1274250892905c22574208816f03b5435636490d4a1e32ef43f98bb8a1df1ec46c250ed89ea1e12875c7430e8223ea874c20f056941862179060a1cf26a45428379119634c606e8d30a1cb302c20b8bdca1c7263c5178756a1c333ac3ab50dfa1b6095431d86ef218936863328da0a1bb15843e850db84aa13f486250d9828a1a4286bc2f505fa09ba256c4ad141d417e1bc8f9720be03ba86acd6f0e29434e3f98c00a1a3172c38c50cfa0d6416c38b50cd907620e418c9030a1970aa43e550c987d6074423950c78372) (ReplayFast.packedGroup 6 0x2db45d790fd213e03f46838443088a44a62da899ca24f2ed45d986bf1196107420a8fff17522efc8799127076e369a893cbad177e2db444d83bd21f944961fa88b5058e0f3a890c42f085a32aa549c7e1152541f61a7907c9f53143c5e18bb517162efc8908fa916d944865df8b8b21e642bc44d8da7175a2c541c891212091448e221899ca24343f484f8443088a1bbc4ce4fa9876e3ea288fc0d703354476824889ea1fb423c58a50f38f462eda827ca7914e6274433e867b02a20f342cf904f13ed418e2bf85e8a04f0fb40ec8472933b2cc400a8019002e28b2287d0b30a1e26745d39117174e409c7518a79133e2be462d50618c8230c24cec50f079242cc7fb899d20c22e645cb869b22263a8c20a842f085610b420e8a7314fa2e3468f8a2517462e445cc8b970d7e2b9c5958391075e2dac86e90f2a0c3267428790b3075a418462583c91fee444c61e5061933a0eb4625899d07220e941ca83ad075642cc28785bf085a10bc20a834907923fdc61e903f15a62c6c5af8bd9180e2e147518a7914e629f46a189d11a3e289446390f3211e30b42f9863f13ee19ec33e859f096a0544655892d20c223ec4ee90630c55267628790b307923fdc4ce8b99172e444c20a842b083a2e345d190fd173126764ce850f079242cc7fb911d222630f4835c89f1b4e190432587870f3230846079095186d414e83590d50e2e24a40bc9052a23b10ac88c869b1d4629e44cf8af918ae446e44f8da70c82193c325879916fa2f446128c13214e314288ccc3d1b8230d2889c69b0d7e3a8c6db88ca8a1f143c5d39113222f0eb463b5115834e02dc0aa51138a1e2e9c63b910b9b82316a6bcc2f70539143e2878d79173134561a483f31d4622d42be8d151af605dc0c083d106ce267c4de4d79933a0eb4625499d9256312a092c34907e63a8c45a857d133a35ec0be81811f2235e40924d7b8d4e241c50b499d84364234166899d04e524ae6e08c428a1f19c41a490b307e60f247fb850f1af62cac54f892b2216232c5438a85133e34e44dd8ea31f3622d41e883cf0d460b1c490893f12e22e8c887c391165a412c82483af16d6443c44d8641172a427c84786f30dde110c00c80152223005c50c510f858e4444068836b03fa443a888c00701620dac887c7510449442e5d19103a0920ebc8818b6a92572a7c595834907e6240c49588cb150e2a144cf8d3913763c2c1b38ea307a20f3c16181fd01621a8c4928907131a255c88581549257240c5738b2b06920fcc36586c9221e29e4539899f1372347c1b383d1079e2324058892aa21f3a8c385889f174535ee1a483f307923fdc6bd8395075a0eac2df88cb150e2a144cf89bb07a20f3c69c834907e60f247fb8ea31f3622d435182c7221b2b4c5af8921127e315c10f836b01620342883cb61213e423c37986ef08863c5a861c01714c516fe5ec85bf170935ee136890386920fcc861426d8ce20d241f98d7b120609b282ac64f1b7109b6338834907e63a8c45a86a31a2a09b48838ea320aa1c2c5698fd5154d35ee338834907e635ec481ca7914e6267c4dc8d1f1e1642341b383d1079e2324465821501620be436589029af719c41a483f31d4622d43518d1504da35ec883c8cb150e2a144cf89bb1a263c2c1e883cf123a085488389852217020414e4d7b9d460fcc35c86c50e161c3c82a8d7b156e427c54d50559d461c2c82a889f1635430e7cd8a7914e6267c4dc90c2a0ab1b24365834907e63a8c45a86a31a2a333c4928cab149241544648a87150a267c4dd910707a141561a483f305f21fec1e787e3137a267c57c4d15869234526dfd06d01a1143e1e490b31fee36fc2878ba29ae329f451287168b8f1a8c2e3483183fa0b0c14e450f88562e3420a910107220ebc5b590dd08562e345b59103083a2e445738b2b085a10bc20a83c90d8629e45398a7d1a86347c512889b118e43cc35186a5211e2e5405cc0b91ae2168c0ed86290c4625742fb894301d902e620e842d085610bc491890912c227d40ed871b1062174428786290c4602e483046c3971a2dac8818ae7153e2cac1a483f31d463e6c45a86a32216231c5438a8b133e350c512908f172a1b0c49e8ccf05a24152361c94512be32ac0ed86c2a2173e6c5c68b6b22062b9c54f8b2b211e2e5487f8ccf0fc22e6a87fc94521fe32ac6a185a3221318a431180b901d9440e35c86c5213e2e52880c42b171a107420a90fd9f522e445b583bd113e437632090f6a0ab0dac82a80d0a183329c45a5055815e17dc3124243999e090c65546c38e361b0c2cc85f701da18a26dfd0b307923fdc01a83ab075a0e4420e842d085610bc20a834907e62b4c56a8b6116362d7c5ec8c07170a16fc6df90c114f229cc53e8a33133e26e468f8a25118e1fc458086970d5e1ac484790dd00ea30b402e863f1836415448489d913ea315c10f836b02f21c642e88feb0faa3d2286ec3ab075a2e1420e8c0708562f641c8842d085e10541e490fd22012c0631e8bd916c2423c616863f1836315c10f836b0192183c2678f2d07120e1c07a8b0114c6094463490dd002d44062df8b5f16362d8456a8ad30d5e1ac48478075185a0afc31f8ccf1836415465550fd8ad2017c1d6842b17b20eac5c285bf133e10746038b5f16362d8456a8391085a10bc20a867106920f243588075211e)) (q (ReplayFast.packedGroup 6 0x1c2462b8feb043e1f5445a8a7914e628cc4cf8d1f217a0fbc1b584bf187a0324354860e8cb30f246de8fe0896b31bc1d68dc118a90fbe2f9842d085e22b446387f30ff224b450583ef0192050c09e805101ba141c32c8625140234e475190fd22e50fbe89083f3115a0d241f7836b042a087c8b98ea314f229cc4fb89d10e9212d433d51738d3e1a8483a517194e6274433d516f937e29fa859c177216545b60a8814d01a145ae18d8470a2d307bc39b49338a3e12dc26a46db92661b6a8b3c4bb0b5e13fa89fd13f174945963d38f8aa2c71ba437290c4a2c333ac4b5515f8146028441f515d915a10b48adc7fb119142be0f783bd0939244e8ad80a70156244c39e509783de198c73d5093a2a2425c6379093180d425e8a88dbd22a222b4602841d215e232c5438a8d133e425a8adc0a701561cea8acc27304e20bc4193515787d212728aac6632139424e456841d2126454e84188caa2a30eb41d28c06a1270fac849514f95da30d284bc911212d4536100829ca2970c5c24c51498cc232d284bcc6f212e301289fcc7518e244a61d68dbca24718fc270911b8ed221f43115119a1fa443c48e86a30fb622ca887c6a507ee22da87ec3f521eb1f7445a4e8b9e8e1f547458d00a1e73a94459450fa1ea2f0c28788f321e62efc5c58da711360e4482483b721f9443616888b4a2170c9c16683f51169294e5298800a1e72efc8798b8aa20f111489151038cca4272880c4b90b02135287ecb6d162a43f484f80fd088a110c8948df4a1eb00d45d390f518ed43fe7528718a1f735c475150f5875a442a86ec919124140ae0ec80d08af7172c2bd883889b3136481550ad83ae060438b50818e7e31924b0c96103b941fe4cf8366a0d71f6c41c50539b3a3a8a818cd9d06cd39e63fe84df1cf23692815c5f50c453f8e69c90e69c3f427c5a14de3a13e2f5a661cea31d4a1c52586c0a320612c06492821f12fb29243f149678fbe1322274c9db09cd12ce25984e892570eac71c908d199d246e1f5907e9207107446548fd8b5217b21f7c34907de378a136cb0d017344fc346403581722e8c8568035072a2f641d58b8507222d7c58d8ad3189622b42df826d187a40fc8898ea3082a10bc2168a73211e347c61688c70be6413c62b426d81722e8c856803518960eac1f988ad069209b45438a85133e34e44dd8ea31f361a8c47e9125221a0f4247ec0b90a1e42b44798ba3006a0e541d58b85072209b45428d391d461a5c62586a3115a0fcc45a8f9b150e267c5af8ad311de0d2420a897d1602315c10f8e1b0fc20dac5078921016a1b0e49f80d084db19c405c8ba3215a143c4798035072a312c1d585bf17b22e141c88b5f163623bc416846707e622b41a488cb118e1054217842d0fe209b47518a7914e629f44cf89b9144a1b0c58086af0d62423c7f18c2d057e18fc62b821f06d623f4494896713e201740bc85d10e3123f619d88c70fe2232c20a8b6115aa35bc38c8c6903923e8424c82db0f951b0e45688cb085a10bc5af8b1b0692414c86a871706d6448449482150436261c4ae81db02e243d2136c0b9174642b428788f3006a0e5462583ab0b7e22b446387f1119610545ec8b85072223bc1f983490d2e1a8c3529107185a09b431f8c1b0d8629e44cf8b008d87315c5af8b1b16c22b5456988ad116a31a43e987e1199e44842ca8da518c21ec43be87cb041e095c79690c484db02e428790ad11e62e8c01a839517b20eac5c283910d2e441c6168c4b0d4a1a8c45685bf119610b42178415118e2d7c58d8ad308ce0fcc1a4897d11fa43fc53e8a33133e350c49e8ccf144a086c661836b1236387a01acc4b174600d481f8ea314f2267c57c8c56817302e45cc83ad125502e613683af075a2dac5738b2b20920e4428790ad11de20b4479846707e622b488180b9172e1a6c8898ea3082a29e45398a7d211e267c4dc8d1f144a2e54320890281730eb454f8b2b07320ebc824839107e622b41a480b9150e2a144cf8d3913763a8c7cd88b50d461b0c89283d1079e248449f8971221d1b0e5b588ad082a10bc216908f20661b0a05cc3ad22060ebc5b58ae716560e648248391105a0fcc45688cb082a02e47518a7914e629f44cf89b9144a4374481c8ad119610b4217834921aa1c5444d871720a64484494836b12de25744f881db00b601740b885d107a61e8487d40b9915a232c216842f082a231c5b58ae716561a8c352908f172a19043618a7914fa350c51280b9113509b685683f3115a09b45438a85133e34e46828da7116a1d445cd90ad04da2a1469c8ea30d3600d4835426da15a09b445691011b1e23244658b950d72227c82a8da70c7a40ac3858b6b213a3bec7518b8d173a29e43b2908084db42b488d86bf223200d64568035120622b401a826ca23737044568fff2235451e1f58fcca12f0fac84b51458c7e173451e817d0e3515be33e856f0d05450e274862aa2831e6c5cd513f837e1a4a89ec1db12c3248c4b0513b8e3615d438b513984ae1e1289bd09d16fd44d62a387c8a26709441c351318ef6309a897c1890186036a896c9bb139544ae32e86349f1f0d241f88f8ea24f15f46674e3986920fc471c50b387a63ea614d87ca8a1f0f248598ff70a1e2f0c7d48bb517661a6c5c58bbf224e2a1469c8d49175a43cc44d8da7162a193c32583912092) (ReplayFast.packedGroup 6 0x28d68b0875493bf22a46698be693b72d3400b801514c91c3634886950332160c03a44a78e860d2c4fb446b88061f8445a4223914a1f5439f8789111a1fcc11188c9118e06c451c84a70ed228d47788a3b1cfe00ac2bc8a311a72296468088b522be20e441d8183059e249448e8d6f08d6265c494832304d2370c58d44a78fe622344528223119228e446387890e7e1f547de85a10e1a296452b8a331a7234043aa8d17116622d4253857903060b3c4ef8e8b13b6139c30b91729d1715e44ea84c893bf00ec855470d914a1fcc4468223118e16847de803b119228e40d887890e7e1f548af8839125224244f889df1d161d546758a7b116615d438685ce9d171684253857309ce1b142e742238fe61e2439f88a50faa2a1c5428a89146639fc69c8ed31a021d5468b8f471d1622cc45a915f10760b3c0fd857905e2060c6678925132625cc1918fd304453ef63f9888d0f121cfc45287d522da231c5438a8914663b4c7de8754a2db1fcc44687890e7e1f548b6915f14b228cc3aa850b22e7226c5af516d8fe622343c487d522e620e48b6850d11362b4a8b9c03b0fe622343c4873f114a1f5452c8a5714aa28cc69c8d1f1a021d5468b88b3116a232416784c7030628e4855cccf215545b601d87f3111a1e2439f88a50faa20e441d85c90a121d545178ceb1a3e29ec46488b3116a28e485581830596333a51cc7f30f121f5417d82f31e8e28e441d514d8df22084472513f91d63592894c1bb020d42ae2d0904f836232aa68ac37905f60dea4c1c0cb069a0d9a4a7c04d0a81014685582070a1e0144827882d129d146e00b8019007d0146103850f0792146c20588ed085610544898983215201445ec4983840e143c1e4851b081623b4489842b082a2f44028cd1500a2260a68ac3c92156146c20582071a2a143a885c1ef028542be3698da48a3742ac103882d0a1e146c4a7904f8cd2260e5c290a916f9253e31e841d085a0eac3338983129d3966402877c8a37107428d9151180e37045ff451ba15610742158415040e143c476851b1a2b23b4489841d085a20b408783ab009e34544c18af9215e315a68ac10f11da244c1f988ad0bce413c53c8a871d4622d434b87d30e661cf458c86b903da079c46387f110d20cd419d807509a63fc430785b5002a036a28dc51b1a2a370472c498387560fcc45683491342266c4d28983137229fc75188b50afa42bc5698b5f1836315c022821f0f4a1f841388273221626444c98985199e05dc8a683d2a15f3704849cdf31825413e1d5899f15f2315c6d3889f0f0e1e64324854318a213d46124e5997b242bc5c24df38f5a369a68ac391075a12740f78b849417177c6f9492b8ca2191c616405183de0ef425082e1082206640ca873d0286179c02847ab8bca1cf232cc1ef077a050a28dcbff17a242bc5be44c18182036a25ac33b10d109b60f7849c840f143c89f8125174209b45d18ae7153e2cac1f988ad06921c2410388cb22ba356435c84c114f229cc4cf89b9079e0f440a281ab125a25c425a9049075e2dac84f8b950d9e34945cb44b599320d940fe82c30449081e1f98349150e2a144cf8d3913763a8c45a90fd079e0f443ed87d502ee241c4928d7b128225cc33b89f7040e08941b2836b075e45b2136c41d172210ac5c68ba1174609b432c88c50d7210745c8842b171a2e841f988ad0a360ebc5b5909d172a1b3c5cb81ef17421aa439a85bd096a22d453d8ed3228220e225ac4b51741196631e889f075e2dac33687aa83ff07fc112426d97462e8428d83af16d60e4420e8b9108562e34216842f082a2b9c54f8b2b115a1c241e4865914f229cc5198d1f118e1fe44848a0d0f56141c5cd879b1136194c495826d172e17cc827426d8d5209b2495cba117361f545738b2b115a231c3fc912113aa10745c8842b171a105454f83c90d2e09b45cb91730d3e08847a4426d9742231c3f98b9d173e1fc45508b2d1e5a0e241c380f504aa095c136856121891eae7f48b93212e1e9c7c58b948cb313045d0451b99322e6a260c3f3115a22d425ac7d517350fbe3a289f6824b44fc28783ef096a44a432c84c112560492260d1290a350496894812516be2c6c1f988ad06921eac53c8a73133e26e468f8d0506ce0f448ae8d59042a06ac2608caa8f5744a40928b5f15a622b43848d14824b146c49581248a371b3c32d8c2c824b0fcc1a4812514f2267c6828367042a196c28d86d718590496456863d16be2b4c38486670cd2306c5c287ab008a049232cc4b522521ae4849865907560e545c28bd91cb21b3c5054e59896a44a435c83f3115a0d2461e8e5914e626e41e881451a49424e25a91290d7210ac5ec865907562e1484e8c2d0d9e12d489483ab170a396453d8ed3083a301c0f788c50d7230f435487350b7a315c7f58fe18faa20e272cc3f3115a22d4557c7d518ad282e84e8c2c8cb312d489483c91fc10fbe89f850f21260fbc31e8a0b22521964495c3ab0cd22e1228dc42d085e2d7c58d88ad224213064968b5f16362b4c31e83f30cce19a460d8b850f56032c49588ff0fb6172426088b51cb2146a505d04718dd25f62be8749924a25f21f7d13f07e622b428784b507de232c5428d39116a1f54557865887df19641c883ad07562e140f78b8508562f6420a838901fa30b45af8b1b16c22b4c1f988ad0692)))) (q (q (q (ReplayFast.packedGroup 6 0xfe48454aa987f20d941648470806709343c14023801e004c00880331572008c5608a630c822b345588aa90066472c55c4033959a2ac455483930026004400780330c7a34ac531490d900e23d2019cacd121a2a74011803301f601a4017802d00d53bce034802f005a197c035c13b230618d2019c023121a2a745668ab1155201a4019802f005a004c008800f03ea01ac56e88910846197c307813b14ce1a5c06e88a51de546d63d9877c80d7243454e802300d61bc40348033005e01b432f86b70c1d3f8e15883e6953343740234a9792422a464b88224906b16843b4406b959a008c03481f515522ac403580130022003c5338413152e20d431e8fe2906b2b3455883fd00462b044868a9d15520d1c1c9802f005a004c008800f02760374531888b06f226a44d58d391ada27341b284731d5a227438988bb0ea22b12011c06b00d22b34209802315ba003c0098011238e29b4373890d153a2a4454b8aa9106a222c56a4a97959a2ac4554806b002600440078415082e284c1ef91cf11c92a46331802f005a079407d813a906b003c0098011238e29b40118add0dce2b345588a6707fa243454e866315520d1c1c98a991522229c5088d690c66037407d8379135226ac69c89cd08e22a5c45d883511b633dc6b248358026004400788e714c6008441a889c952f2b345588aa9237a4722548caa9159a2ac400780110026299c4868a9d238e29b4331802315ba34bc06e91b51de5008e5668ab1001e00440098a6707fa243454e91c714da198c554834707262a5c548802f005a224421188a500460de406e813b039211cc4e689c9133e347c1b388c91ab24704057905e804722941fe8a971522008c4d489ab1a7235b44e68a871fa646741b291d908e6232c4648d5905a215f40be82f5034a33428f0c3090f95477e3318634a3bb25e412051db8626118a673c2b119cd47661fe8470a3af225c1a38393084203ac1bc51d58dd6474e47388da89bb1b5c26e8622a3a3072409d4e378726105c71b51cf861a026c40e82b6a3970e4c6945199806600b43db9198a38f2aa444b890d153a0d1c5668ab10726004c008800f0cd2299c1fe8b190d2e1aa450888a70be6298c5628e2114f2267c4fb83650e9a2272486c0130022003c53191c71582243434b91cf157219248e551cf806600bc32d860e8db7232c6ac86daa39b0a54550490da38e2b040098011001e298c554888b006600bc4868a110d52183c31e8db8921b471c56080130022003c531890d23962b345588aa908462b7400780130022105c5098415021e01ac034864914da34bc894841307c1472e5668ab115524726007801300223f8e7568a62921b3f8c48691c915b924360098011001e298c554888b159a2ac44558d83121a0ff45334fe3a38e2b0455480130022003c531888b068e2b34558839323922b7445586cf14da196c5338fe3233947268e38ac11552004c008800f14c6222c5668ab114ce229c77980dd01ce34bc53651c7802600440078a631552222c82a4acd959a2b528e1d03111692b365668aa49c8309643c24acd95522b3456e80130022003c7208a1923862b128e2c5af0f09470e3d183991b4d4706448843306f206bc46551958fbe42f42bc88b2a31302c40a950f5880643d2071c8910866038c1bc510b8782442a720cacd15ba2aa4019802d0026004400780311c820cf48c48ac12382293c3db85e705263d4429f83110ef2097a8c4ce410026004400791890c96193c5278a9d0f6e46528c4c399231139061cc8891002600440078e410041470656283990f42369a8cac3c1232946fe39f8e66a37b18f48dac033005e462e34b860ea313224444f510b805e00b48854acd959a46d48c484410892112c04d801123154626007801100262b3455488dd11d2298c8c48020a3770e6444f51899116004c008800f231228b2736ce6d07c146d656691b5155146e62408736a36f03ac31251b58022003c0098a2d11b623a45318021111646261cc8e4199322b12566caa51552004c008800f159a298c445844b012e01b41cc918914da44fc37d88df11d200842f6889d006600b40098011001e1e1c3c887a71592390452751899552462456651b38dee1a328d8c1670d21462630880130022003c53183991116112c8d888df0dda46228d8c6110732222c0098011001e23ac8c4cdd7113d44664549118959b2b348c451af860e0d02864c41b219146b6456842f1f2505ee23b817b08e146ae3328634a3530cc418a51a78d7628f28d2c24b08860e328d1c22107f20d927cbc4311f2e33e28d0c2b10f95467e21183769da322b4768519d914a38828cdc1ef094146560168031232946662f38544a32f07140df83e2a32b0cf414c51938e821d0c47c5191805e00b44b4412382460da28c7c89719b546360a1813f036a07d247ec54111fa1512566c81f1599462e80c8acca313026c40e8acca1e743cc51e42338eda03941195187931e29ca8c2c5b10d25460e0dc81f49c4f224c7135181876e34a28bfc07100de1fb2502ca050ed945f627184e5195945ee4d88882a2f310541f0517782c21a4a8bac4b70a0945ce1f382db082545b61f082db07cd2af61f68abca2c306cc39a50ab87fa0e9410f8fbc9d57108c1a38eab1fa53ef6519899f0eae3bc643f83649d1706e40f84d1788a20f7a51cc56d0991) (ReplayFast.packedGroup 6 0x2d944528ee324de03749388b351d562cc2938c0a9014a093c1df8296a4df029c052808b011202340a0813b077e03244ce8b35068e0ff48e1526d88621fec46744dd9a22347c26e87f910f2231a935c0c90c1d498e0a18141018204324e3c9c71682498c934c7a116a1498e7738b551112498a4e3cee716aa22244e3878724c5271e7738b551112184405580a50a86151425b889f0152029c052808b011202341c88e2f165205040a180c1021a271c12a899d052e0eb45964ee79dce2d42933c88524c549963ac887f06d1498e30880a9014e02940458089011a227444d83910c9219145948b410286050406a899d021a0ea41d68b3d165a1ed470a52618a8645d42a2525f8a0a12ec3e4525d91da49724bdc97b047d3b9e3c58885113a226c3208b4d12263b9c92ecb5d04462d9292dc33d10c938763d2821f1c3a2bb2310c897110218828f5c38b23d60e2292cc2b30f9d495e3cd902899c31f041738ce10fd549562299253903e2392928c2b107be0c4c3e5524f85e6456a119cd031a22446c31186290ffa21f42fa85f70465446e6818d11223549363a787e29c67191c719524b8de6059434852499036207c5e9822317b9491e2c8819900e942c62fc90b08f071e0c1818866a48b343c77d81c30dca468440890eea0a31a0c33d81a902ee4142921ca33133e3bc43ac52418bce199c399523f8f6648f6126877ca4771f7c72352398896237a918c823237f112446e51a1966a005c00a801914d1466619e886ca323464445b870b113d464653f8911113e1c442395185919235640d282f51955458e2f388ed0e79437e01580290eb9436e3d88805216e1df42778255008543163a78ef0a09f461434850379652005c00c8015145540761a38897237d406e1a3839306ed403e0ca80da9ff7237c7fa838e8e1b0c7c668400f801e1c327d0c00f22c5146e007851a9de7003c86d4cdf801e431258cc00f21bd2c26007901c95eb003c81b4091801e024256ec00f1ff52b56007901a95a3003c57a408f801e023a01fc00f007d024e00780928083003c0204ac9801e403a021c00f00852b160078b088fd7003c3f54ac1801e3e8203ac00f00e92ae60078cde956b163c26a4ab191561b3c4634aad8b0a159a552c7b50f012a86335813a953b16042b24a11831605aa4b4c7f10f0901a615e82ea80630b6415a402f8b36413a016c6c50e29008e1fe88ba80270eec21d8f44802308641a58368801f2a94018806915aa0e4431e8023005e00b40098011001e0ea41d683af14d62a8454e8969157101a656a800f0022004c0188a670c7a2c6455686a91422229c34b8ac500d222cc53c8a3300462b045508ab100421e6c6d38c99193a2b744448ac914da1b9c84f8efb1456194455a4ac1843e1e8c3ab887111392ac6556863d0046004c008800f23322ac455a40698062003c0098011155a299c31e8ac500461f545688069043e2a848cc8ab514c62ac6322865114da2a741df919080d3003c009801114c6003c0098011006218f458c8a5f14ce01a456e91a1158a1f545688aad15622a848cc8da70f422ad2556c023002600440078ac114c6375c3278a9d232203f41de8ef280d31a5c56287d515a201a45569053a0a63412034c8070046114446e88e511ce01a28d0c88515a92ac6007801300222b146e08a628137206c8d04031801e004c0088ac5004600c404d8a9d077e28645318ab1246148ce40b88dc8137043c04d9232a46f20143e4522783760422909c8470e71026e01892271592119c55880130022003c9098ad114c60f1c44f8d290f662214536809b15b9484e5588ac524262b5291ac7b31b2548ce007801300222b140118031156229ac1dd8a63143248c63d188a2a45f0fe4110836ca45b1bcc915c5010c75489e0098011001e489c562522987d60d2453b52279c96298a912c105071d488e20280cf06d9488636b8da4a43f088c01051e1a3c2096a90ec16b0d21486e223913ea3c30c448f052198c021a4290bc49d0932217c4775191a322008a908c5f32421464632f9190a42b130c3a08758a4271e6c45152118d9e1892907c5df10c548363c388a2922b245402351cd91561b3c46540318026003c0088a6300622ac456280230716228c72587a31592093c550403195622b14011802d006248341c288a30f0e1e8c8e6520d95622b1401188a31c961e8c5648f451541481e2f986bb0c492ac60098011001e298c516920707522ac2903c0130022003c5318ac5240e392c51452078722004c008800f14c628b41d68aa1240e008c0168031049e0a54905c787113548262b088090f91481e0118887110a2b2456e84471e89481607e86630c6d480e8fb828ea4031a342dc87c8834b068c0d288caa3ff1e1431888e4a3fb1de431d51fb8f0a47e61c2863aa3ef0c141a151f591ca212c46f51f3877a47c607e8d94a3df03f43318d6899ab1144472409b804620343be82571baa026c22c8cd4a3db07c439d51eb861e096a8f4c32107fa3d3a8f3cd39139547961de81ef0931478e45488b4a3a3096c1c7510b91d2442a8e7c1e70e69442e22388dc957318f40098011001e2ae46eb864922162a728e5c977047d471e17d91c6a393080c0fd8364a38f0bc4238406d815e3322034c06900da1adc34386f70dea339c04d402380462a928dec5cd107d422e06e91d0959b)) (q (ReplayFast.packedGroup 6 0x240a874c891233d3c1e44b8f06a15f0e949144acd874a2b3280cc8a9221d3ffe45490fc9eb719248c04f438b724062033c8a900cd2a4e3c78a929dd7204491f4ec5911e473275ac88f242100be051802e9d2f22ac8574e85915a3ffa738c8ad1e8538fe40b87849c4b0eec8d24a39895228e26fbc30921d136062d78d80806308340184d75818a44a266fc5410b521512666c063002e005400c8a289943205c5ea4b6980c6005c00a801914d52d966d98b5896c303149134b5d88a20f841c781bb1d092d6603180150032005c5624b5183860e3a5a6cba3049e31825a2c3bf172a22245d14b4181aa031a59ec0631ae92cd600b8cde80c7018c5a84b2d88564002594c3fd138f0e4c74b40ab8d7e1a6c38a40a99ce61a32053c451070d029600d80da811b22a41f991c281171b246d2408989fe3282033c3f3116901961ca821f217a3484785406381562d845ac8b2900ce2cf441688f500c60ef459a888b00c9018e0558067167a20b447a8b6116b22ca403180651116222459a91f116890196046808b0112267459e8b2d16c2019c5a6889b138e3262031c08d011602244ce80ab00ce2cf441688f516c202945b480a9014e019403184110932111c59a888b1eb52cf65ae80a516d202ac4748b3d16c22cb45a08e7096ab0acc3e54b4196ca02945b480ab11d22cf45968b611116221c4448b3516aa2d145a087b31bed2d960528b69015623a459e8b2d16c22d645948b651116221c4448b3516aa2d149388b411bed2d960528b69015623a459e8eb5165b02ac5b08b59165202945b487870f161e6c3d18b5516ba2cb49388e3f11d2201c59a8b3d11163332055cb6116ca1e1c3cd80aa96cb2d945b04df79bee2cb26e3c24f01fa0e2a5b2cb651d8a02945b4808b011202344ce8e251b8e2cf40338b4d25322cb45ac8b29114639c46f4863d10de222c5a28eeb24dd4a668558a79196e21bc44e4dc7814a2da4046808b011226747128b591652371c1de92989b8f02a4053806500c6371c251529d848e0e1a94ccdcb1669394620b8e50815702ac5ae4ec5814a2da43ea8ec516b94a1634583e096b32d645aa8067169a38b45b042f388e611e417983249d53201c4748e0788822372055c0a516d202ac054886b100e381a716c64f1c952d665ac8067169a2d8432780a516d2022c044808d102e26741d78e2d1a562cd2716c067169a193c7548e2ca4d30d1c1bd525d876a3b5a77cc3b711453bb63a181fb0ead3b662238e0c9cab1e8476b4df1901a37c26b3c8850ffe3f4417d8ee4814b02340458089133a2d844428067169a415459480a5113622744e3c63d0c823b645a240a596c2271c59e80650f0e1e8c59683c1014a3952138c37b1ace09c2767ceb311912d060338b4d0c9e192c59490a716810b2e16583249a8f1b246a34ea98f0e1e8c94249c7938e3aa43c38b610f461e2c3cd8b2d16aa2d747678d92814b02941154ea99d523ad2772c73f0ed53b5612a822d04213ad65b08e7180ce2d3444e889b0c7a19047384e95876637023ecc7d91239290e1cd889108461cfc3c782390ed6290c51f89b11512467c43d88c89d1f23cc4344de18d3637846db8f04814b02a4052829904160a5a717c299052e082c1154ccd873e33326f0c6bf1bc1360625d8500999b019c5a6889d113e1e2c3d0864116aa2d048778b44938f2cd44488067169a02ac0528b61073e227444f87870f161e8431e864116aa2d042a184f51689244e32f863480cf2d840538ef90156271c5a086670e6a244c0528089011a3b545b48eed0e0e2d440338e951d6a2cf459a925d212e2d545948ccd1c5d019e4e38b410cce3be405380ab0e6a3b54046808916d23bb43838b5100ce13d46e18b5480cf244c6c08b5d138e2d043338ef901563b540468b691dda02940338fef0a8615944298e8e9b032d446c08c989dab360405589c71682199c48980a511d62cf47728ed51ba6151276ac91311ce029c77c80ab138e2d0433387350dc2234c0468067099e15945828b589b0322244428d8116d1271e4e38b691b02244c5b088e71daa2d724e3cb61253222144e38b451d2a49a444e4ec7868e0d9a4e3d299138e19143348ec6a2cb17cc3678e269b032d1432d8d809dab3b548b252999226029459e88eb11da2da45b08b5d0f4e4a64328864516522d1484b8b351d6a369a94cc913167a2d844758b6911da3a6c5ae4913922618f432d866716c22d145a0888925313a167428108a537232c0d68624a53349a444d5297873e0df2386c31b0e19360605580a7168a36043738734a52b1ae446d52918a8e4a42949c0e50db218926a9cd111a3e354a948c7d30f914a3e3d388a2a51b22a41f688b4a5170ffc238459b8b36169441c4cdb8846336a944c5630d193a6e4428e9aa50f1e143bd827f0f7d3bb605580a71dda1cd2942cd9316593bb636e89c7168939c61cf8e71076a3bb45a25283859a11c2940c38f04fe0e2293fc16907c949f64f985d0a4cf1f549338754a4f739fc3b45279947e2a247295277a3ce11ca93ac1690d2549ce74088c89d8b02ac0548ec4a4cf33ac53d88b29dcf0e5453b4ee386920eac53b4eb7941e26a466d4dc7894211042084b318be641748e64a039b8e1df24e3c889014e3b9c5aa89c70c9219043228b29169a2d045a88a0324ce1e1c3cd88991d6e2d745969163167a) (ReplayFast.packedGroup 6 0x4b5a995c3b507462eb42228ba8a61b4cac9868bb8a20f2db41da83a3175a441c5d4532b805a2ec45df87611786221444d87871b0a4b5e5d787a1176d3a861d18ba8805b2efc3b08bc3110a226c016930d1d424b5c5dc52e9838a06f4348402d977e1d845e18885113e226c98c802d0fa64cac5da93290c220e443c38bbf0ec22f0c20a92ed0efa1dec97488ed178222949978ba920920e8c19e8b6d10d63d440f785a909fe128c59e84bb07d206f434a88b5266b2ecc5398d1f1d894cbe3c3877d088a4cbc59e52e999024ba4825532b805a1f4c5df87611786221444d8787261a2ee4976877d0ef62f043b08bc3082a2efc4528d8f150a34e45db8f051ed21e8434b8bb3175e1a4427981bd16794c369908bbe805b2efc3b08bc3110a226c44f93190f0e4cac99a8bb5265216f45df92ed0efa1dec18785a9133a00b42228d93209500b60de876117861b145df8ba9190210fc5d58bc11d0a2a2c512802d01561a5c98653358f0e179c5d787970f5a2ee45c58d9317523204996c8ed24b54cae5df87611786221444f889b0f0e218c43384871902412c5d48d9326532ee4990ce4b176d4c665df92d3977a3a863cd8bb68ec32eec5df920325a61be45d888890dd62c5446c876124164bb23b0d20325a616c446c87c90fa62b843e886f917621bd45d985f3177e1bac58a86b90ec22ea42288447175637dc5d68bc111124a3444f8a790722350c750838a8ec32ee490192d30b6223643e487d30df22ec437a8bb30be62efc44486eb162a2ed435c9319190211045d5834f115e2f049948f69259a29e46a186230ec2226a98ccd29177d4b4e90188d9177e4b4c98c8ba91902222c44e9321176d25b64ba896ca5a7116422b899ca4074b4c22c844708ae26749018821265e4cb45d68bbf1136227431e904b076a364c5b687b5213a4c9e5d7931d8c8a2ec2901d2d3088e2eb422b8459133a11445d5931d177a2f045df8bb91926221c9938a3b193a4cac44d839120960ed431e8b6d213a2ec43228baf0bb601345db873f0faa4a3453c8a331aae1d5410984bf0a7a135c2db85af0eda2eec1178ae124054c9e5de8d39164b2c9494652d3a5a62ea218fc3ff063e11c2969d2d311b62efc445931d177a4cd45dc932711b62efc475844b0892267499b889b0f0e1e9c3bd84f3175d4cd65df888b0f22327444d8c8111d6112499b52d386264b4c99a533983de1cea99acbbf11164c745de9327990232645db531da63a2f045df88db11ce23a499a9337264e11645d48d2b990234aa993cbc111b6239c4749335264e267299bcbb5177e18f43278b150c9618d45b68633175e03ec278899ca66b2eb45da8415177e115c2298ba91756222c640834f266a26a41bc889f01ba18f431a8b14a66b0fb44548d39137635241e886970d360514986532791b623a45d688e7176a2efc9969327266a2ea499b9339175e192c7565339977e13c458a8eaca66f2efc3c3877b26654cd65df932f26672ee4998c78b176d4cbe3c38bbf0ef6364c2798b8b0f5a2eba996cbbf1116221c4448ba917722ec48fdc4fd23f54626340867b03564622993c8db11d22eb4473932717524cae5df889d11360ed431e8b15213a2db2994c6970d3632fc5d9532791b623a45df932599022272991c81311b54c865df87870f164bb45dc531f8f6e21b298ec80717754c6e3e48bbaa633112c224899ca62f1b94374899ca62b040404753138382031a988c1e50e754c3e031828b009d4c363488bb2a617169c8315309950a32ea983c42b069e0dfa079c0f3011d4c164528f0511223aba981c81b103e202c5dc8bc32603088c5de52ff838607141c452fd85ae0cfa97dc0630e4e07b45608868a5f3092c70652f78176054a97aced11b6e4a32979c10102ca031a978c2570ef94bbe39987370bb606dc4ce52ed838a1df43bd92eb8b6a2cf2974cd9317514b9e10591a904594b9636c88cb035a18aa670c0630ac6156c0b0816900ea338404852e38a8e1f42970d28d25bf36dc48152dd8f962eea96dcd1f13a2232c463867b05fe167c52852d984a6084296bcbbd100a2eea96ac99d10122eea969c44b133a20745dd52d197560d3c5d452cf8b06159a721c3931c854b368c388b2a597070422d52c98d2a1a340c6816aa58f14ec25d8504a58b2fbc3ea8be8a58703140b552c180c6237c93688daa57f2eb45d48b6d17564af61ce8417204d4aee03180150a353c0639f8f00a57314842938592a56f169c2bf85eca56b03ec31a52b384960e1a958c1f503ee063c026813ea55f018c15887eaa55b0aac955c19508254aa622b92a2a54f1be4952c81d11b54a8e40f88dca5430c4c412529f8df24a4e278863294cf018c00b8019002a299a938c7d30f923f92937c305052d49b60e08cf6a47f013414c5229809a0a5a913c311166948460828634966b018c59a51cd80c61bec81e8017002a4684020803f071d469640f8c5c824b09840924207917a081a66dc39d19b53aae4488eaaa303193c8c04f07872e3c1a8cfc063031201d2121c8a5048501461308050824b22f40924d55915a3552891c893224545f601d917ca24b22a489251139152444a01ac8bd0069446e449911a9aa7223c6a94cdb911e336a755c3931d5544f604f913ca1472b1c8515181876a228a894c885118d443e448926ca1fb223c9494903915a))) (q (q (ReplayFast.packedGroup 6 0x11c46b98364a727221c4458bd2a7234e445b9839f16dd4e461da83a3178d3a2e39e8e8b0e6501b61fe8393068e23245438a85151a267c4d58d3912220ddc1bc8e21196e2aa41b391c9030215f4036538f8d6a2b029c6cd391a353fee7fd8386a7170abc00b5389853608429c3c2131c6a2ec29c2c82311b94e0e42e8736a703102420380749ff70ef458e88eb1ff54dfe21d838694a3221467c8d5914a14a0e1699282a6fb20244058014a6f71f243e7830d1012444268dc6711f9e346a9bcd37917361e6462853798f161e8c5ce524798b21e8c5d2406380c6491a007c063001d3e860318fa08a37018c28d4ef380c63bca58cc06316312c260318b0895eb018c57a4ad580c62b5200bc063002d005603180148033018c00c503d80c640f2798c0631e611fae03187ea9583018c5604cff80c633fa027c063009d012e031804a99ef018c67b407580c601d255cc063157135764438d5ca6ef018c1ef83e10556058403a53758f62203c9b9c4f30efd4dc60318b35002a006400b80430efd4dbe4068df10ef613cc59e536d8e7e1e2c3aa4e77877e39da41ec31b05f220f29b5c0630d621abc03a53698be61aec7135367875232729b2c387025e0e3a0a3c921028e24b29b1c2e504552ba643a8ae8a69734bc373865b0206041447286330b6e4aec9a5830d07ce062c0b65361877e423a9afc3a71305430e031801921853c5e03186f50dee3c5a9aec06326ba1bec37c8014a6bb018c37d86f9002e40f4531535b91ba489c1c7535998e6108c6024dcb873e372a9abc7370e7616242f55355a3ce4a329a9c93d12bd484e4229212a223018c00c9110a4db018c1c5878124da1df27a5cf4b10714d462d9934f8d2a3474346934d831a4b0a64ac88719294d2e22983df061a23927d1c1c51f454d2603186b30d6a01d29a3c63f1c4d4d1644688cf26873a0477253418d5e1a4a73ac87b10f21b1473a533fa67a31e44538c40a67b22944558c3ea67731c44528c72a66f1f3c3e4830d0569284e0318017002a006450953358b5e12ec2b25317803e157c15b530d80c6156c03a86ad02b61a42684c7b51a114bbe081838ea5bb007408452d7904623928ffcbbf005a222c444888517522ec45e1824f071e4534082899d104647fa961c1bb25854b5639b88570e69441e0b083e48ec30aac3e5402d977e1d845e18885005a18f4883889d0f0e4b545b6864f0c92194496e8bb517622ebc9868313176e36143c58bb8a5ab2efc3b08bc3110a00b4883889d0c7a4b5496b8baf0c961e9c3cb87ad0c8a2ed45de8bb917162ec4775930ca5af4b545df8761178622140169107113a1e1c31e92ef25ae4cca986c99d262e070431a52d780c6361465a8da10626071496b52efa5aa2efc3b08bc3110a00b4883889d0f0e18f458a8bb7193237043c58bbd17162ee42f3804d1dd615144ce860d038206dc09d52d5977e1d845e18885005a441c44e87870c7a4b545d792ef25262c542ed8bb71b821e2c5c58bb9009a13cc2a152ef977e00b43b08bc3110a441c44e92d5175e1e1c31e85b920764bb40268bb90f322e2a96ac7870f4e1e5c3228bbd177237545d851078ec22efc883809701324b745b692d508c64cd40319107012e02643b092d508c62efc82592dd16da0e4431e8bc31bbe013458a85db176e2f0498692ef09e62ee41118bbd0f6e151430684d3028604fc0f5838500ea0ce414b52ef8ec2150c29e87b70c0e23c4977530d8b7216d42d8903b1fe21edc5828bbaa5ab2efc88392dd16da025c1c8863d0ec22f0c9869049263a4cdc5d7804d09e218cc81d87b725a94cde5df92dd16da18f43258bb503de1b943198bb7178213f42d48bb90e76088c4768bbca61b2efc88392dd16da4c3499acbaf0c9619145da8bb1265f1b9484f530d88762eac5df910725ba2db41c8863d0ec22f0c20a8ddf17622c540f785db176e2f0499a85b5265e0e1498653358e761cd447686970d522ef499a8c96a65f1d845e188ad177e221420a86b90dbe16e44658bb30f0a2a142f98bb91a72281c39f822316622ef48b18697116e0f2c33e530d8bb607bc09e814107160354306860b009a14ec39a91630f76404412a80929bbf03f46ef52dd8c7a193c3248651176a2ec45d786e52525441e5df9107072218f45df92dd038a07040db863502822ec43228baf009a412c7969048a5bb0e443b08bc3177e267459e830525ba110c1c5904b01fa2ec43228baf009a48a414b92d5a5aa2ef296ec30506160c4c1c8863d177e1d845e18ba92092320421e930d24522ebc3258bb511da07bc251932f266e0a4499d873d10aa4b7299dc0630d6a2ae45dd533780c60a24172925b0456491c208801f01b22ad4307532f851e050c17280d9082148a63db9228a63b18f45df8bb1162a19140f78baf26370134931530d977e2ef498692d5175e4c6c98e52d58f6a4b5298dc063177e32041c8863d175e192c5da81ef0f721e1427d932b1592084411382890282050c31880d90c1601d439a857f0b164c6a995c0d501ee04f2986c77d25ab2ee45db8223178100b60318bbf0ec22f0c442889b113e1e1c0168bb1261a0c4c96a8bbd19261ea43d38b8b175e13d43c0824f17520e8c5b68bbb1b4220640e092d781ee146a96ad30d062600b45d88bbf0ec22f0c442889b113e4b545df81c5038218d49958b6d0cca) (ReplayFast.packedGroup 6 0x4f2a9c3c62d23fe37344448c2f049e46d4615887510de502c20a8451088e2f8c5fc83eb184a32e453c8a73133e26e49c39389079d502e3168dcd1112093ca058e3f1851502e00d862d1b9a09847a28b450212025c444801f110e13fc3da9057a0ae364a912c01b012a115c9d5845f168a04226e6c24f195248941278dcca813111c9b0540786620a3aa02c45727ff092c1c753f1803213dc9d0537390424dca9f7c24f1a114f8622c93df81f20e328dac80d23694f762b187c8a44b4f1c22b88230f0a0e3c31892d6a30313ec0214ed7820a4e9a6e6cca91b92115c9e48e3f1b9a1e144108ecd8032297a6e6d3e50df200526e4cca9071e4bbc9d393fd007d32a622c92248c5b22144438c65111230c46e68c0b0c5a32a407e81051712372412b8ef3166a18cc2dc86e523021dea6e4c885110e31944448c311b92307c27a8ecc9b9332a4442888718ca2224618810301fa2e240828bc31b9a302c3288dc91d9a13f427d92bb14c20e1c1e38ed727ba1df276bc773051a4fba766c885110e31944448c3127e232a26e4c3a9070648349364ca98c5a22145e18dcd18160ea4591888718ca2b6c4448c3110ea21bc31b863509fa13ec27a8c1f1b920e2c1c78415038a4fac65489a1133635b467589b913963b344518ed70c962e2462791ef18824f7c06a8a6103f2005c226830b17ea08441f5821307a211cc0a6819f02a2077462d895d242a23e29efd099039231e49dbc3fd08e53b363c3877c995322244428c310c5a18d44438c650c6e13ec6e4838f038a10541c584f5183e13f45e18dcd18160ea443a8ecd27922984226830519522fd44dd83eb1c6a272c1b3821308e603240e490991712012c1e38ed70f0e0a4a84cc3bf1fd204ea766c017089a0c2c5fa9099042132a620a887510de00542268bf507d60d9c65483d09b9322144438c65111230c4316863709ea307c31a8bc31b9a302c1d48257049e09547d08ba7189e1eb4317c64b114518b64428bc31b9a302c1d4888718ca2224618863d0c5a13d460f862f1d9a2e9a317c885110e31944448c310c5a13ec3178bc31b9a302c1278d35071e0efc20a8b891b922fd49db91470cb6313a9dbc3eb0752221443a886f139a272c4cf89bb1c6a0d9c1e883cf042603240a2829b018e08445304dc989fa3cc4226844f16b118b64428bc31b9a302c4438c65111230c46e481050c5a4edc5d3824f27bd4ede31e83a9110a4edc442888718ca222477d8c309b9318f44428bc31b9a302c1d4888718ca2224618863b1b92307c9f087b527fd3726442863d1b92316a9f5d3e727d54ffe1278e5b0efe4fac1c74dc9910a2f0c6e68c0b075237229dbcecd183d3be691387809b9b3be4442888718ca50141278ba71b9a4edc4448c310f0e1ec460f93ff0c7a194431b80fd17114ffe44293ff17853be6442888718ca50141278ba704ae37349db88891862375459a8f2d020a2e2431b863d204a3be2a02cdcd276e22144438c65111230c49fd9405280e4fa44088784a80f22144438c65276e203c3c254058f0a203c4088016a7f70414222838ea76f22144438c65111230c427e84fb27c638a45d393b7071e4bbc082851b14c24f6419a93ef862a0abc63653e389fa111422193e2a76f22144438c65111230c427a8c1f0f5a2f0c1d682571de63cb49f74dcd910a221c6328889186231cc6e6801b02064fec68793f9183e2e9c3d3940527923cb49db8b88a80b22145e18ba7075a31cc4448c31110e31940818d0f183e1e9c6fa93ef9dae2e226e6c88517862224618888718ca37345c483af18e64fbc6879404a7df501c44288891862221c6328dcd171231cc082940914c24fc412b824f166a2e9c02793ef0f524edc60f5409910a221c632888918620414a038255110a221c9ef8c64a80f22145e188891862221c6328dcd17120ebc63984f5280b307ca01c651251d373607e8df5077a3732a00ca250e354fc69f887849b9b13ec6e68a60a7ff0eb445153fd89f61e129fdc25708864bba9fcc3bb1a694fde21d83e0a7eb093c1dd87b327e749b471453f1820a4f729f7cefb0cba16ac7f753ed860a21a28c0d181189d4fae0e285b906264fa600a801914c14f9e2dc81c50626005a9f2c1030c754f8e00b93c8a7c3409445153df8f0a4f7663693db9036206495d53d9901e204495d53d790d6218c171833ea7ab16f443553d392e224828fec6fb020a47f29e8c80d11d223829e7c563266d4f364439056a7973b5c60653c989f613f400a8042a78f095400b88211f8d4f160c881f0a787006400a801714d946063c39180a7831e1c3d68dd516ca30329dfc813244d4ef634d8ea6a77723d446f538d87da409c9c689caa7732054409851aa76f0edc76b4343852e0a5416f8342a76b31749d9c81d11c9063e038818f0bd61cd29d8cd391ed14ebe3be825716c94eb63da877ea757095c9d4c457070d4e9e410882325754e9647a88daa7473fa40a053a1a07a18ea9cfc13f0272061c0fa873111b54c36371930ca73b202c1998866a7370f040f7813c9aff35fc38c539986060d029cbc3bd1b29461622588dc92db217c42982ea8ecf1a4434681610ab601d2131c3fd238e11c41b28aa904c609044b6822480db229421188910ece1d14036512787fa22944e68a79150e47642398fd31c420b348c2817d224d4e565708df69ae7)) (q (ReplayFast.packedGroup 6 0x30a43ac88a3116e12fc31e8c8b1fb61a5c86d80d50c1d167640683ad08ae11649e185b50dd64f0480b859ca3d323a446e4d4b911220f4316821506422034472845708b24f0c46d88e7184623a45fc8cd517c630bc41b8b9517620eb49e08c25043e4a6482987d318521a6c7db8c208b3b322c4514321911218b441e8837172a2ec41d688751856352c2ce88e519aa10542238be317f20fac1908d73043e30922cec83d111230ac2ce8c250faa30ba781c0f5078d167641e88890b3a30ba48dc87123d116769778a79111220f42ce8c230c5a2ec448d8f02a5df222441b883d172a30ac3d48bb110e228cc61291e9843e1d5a781c86f00ce22d47b48be307d230847d186f52785246e2ce8d4b111220dc41e8b9518561ea4316821517620eb422b88dd11ea228c7ed83bd275516766a58889106e20f45ca8c2b0f5218b45d883ad15fe2d0c43a886f0e1244dc48d86eb27860bb422b88dd11d630bc5fc83fd06424bbc65b91e9238629ec53f8ed31222228c781847108f216740bc811f03462582977c7d51849246e43a886f11b6239466a88eb082a2f8c6178bf912360fcc4e58d39137632dc1e787d31f5230a289bc4590dda23926a5c889107a4f34316483d842a20dc316888b107a1be46a588d711a647346e4c257071e3724318901ea193005412b92ee9a9720f437c86fb1a96040c00a845726b5352e41e86f90df6352c46e845716b1352e41e86fb1046205c81e93c714bd20f68648d4b11b6203441e50c980364f94864845708b24f22864d3e511ca1de49774d4b9a96239476b845f230218ea6a5c45708b223549e393c916b2024c9f88887870a1e1241ecd891bfe237c46d90892096115c22c8ed719ee4f1c00a86391432008431e8d4a842b085441e88870c5a318c8648c5f226e31729c3c3f300ce47fe8b783d0a26f1a5c40388e511b6115c22c88e7199a311434d8cbf186d43264438215177220dc5ce83ad1112309c31687a92192300490d9136a193221c3168bb9106e2e741d68c6323fe20b441e821516a62b1c4448c2710de119c1fe83212192273453c847108f232dc87a81a302fa31742be93b3199e239446f895f103e23d46668709020a07741c4810f078d43264438bb918c60ff441b90c9173947fe43a886f082a114422b844708b22fac6008ccd07e6246c4e58d39137632dc1e78c5d0fa60a6c40e87caa26f31142a688a2907b221c6318887107a31144438bb9106e2e744448c270c5a21bc90d8c0107fa388453c90c9933e2ba46284d6581fa198c31c8d6511b6116467b483d842a221c5dc8837173a0eb44448c270c5a1534864883d1802111c45187a912b2317a56cc7d518a120f644382151112309c2a68bb9106e2e741d6887510de0ff47108a7914fe267c4888365114609ac56c883d16fd43264438c62a123111c4acc8e911bd20f65ce87ad220630522a6c63d0c9e44da10ac887177220dc5ce83ad1112309c316887510e621bc35c86e70df61be43788c45199a30dc176845718c61a6c8ff89cb143e4e1c5bf80fd212230041fe8e2114f229cc4cf89d1159a0d9c1b2867d0cf602c40b98215028a15345f5883d07cd15365a98b0f158e43249c4854d0a9225629c4cb53161e2b1c49690a30a9623fa9c3c64f0e2e1c5445181d90b7a1e1c3d48c0118be2054474833510d547fe439886f1a72281c45b8ea30cfa0fa45f591a5828a364272ac0fd077a0e3241ec309071d20de31688871112098441e8bb9184e2b1c5a98e550d721b9c37d86f90de231146668c3708ae092c9b08ed916fe3004631886f07fa1a6c41b88b69cab2224443883d184e18b49c38e55182a197482b8635020a333447288872349395672a8889110e20f4613850723fe025c082922aa3ff221c41e85071caa18b49c48501199a092c76c883d110e222461393e5270e47fc3165389a70e221c41e93b50c594e1e41e88871112309c84f8b7f0c5a116422b8ccd20ae30543288bb9075e228c912c7a118a1415e32e92929cab221c41e8889184e2ee431688751caa415c20a845108ae111c5f5903d274230041f5909f0c660e0c1c283a916fe18f432d865d188a012c8a389cd133e0d9445182130f0e0a5282bc887107a18b44448c27244a300482b903d2277092c76c5057910e18b441e8889184e2ee482b8b7f075e395400e863b11ca18cc08293b90cba317ca018c14906f076432783af10ea29e453e8a7f133e2894488836706ca228c89d871b1c7a11e40678925106e265c179522588ce20f4443862d1112309c82b8b7f1caa00745dc886f18c60ff48ff86b90dce1bc46228c370c9e07649de51ff8c76239446f8633020a196c9dc88f49cab221c41e8889184e2ee431684f709da3054844905716fe0ebc72a8c50a113115c22c8018a0af03f484f83bf207a3736125838c968b0efc9f0483d911218b46e6824f1db22fe431691ff1b9a2224617922504c2221c41e8f45168a2ddc82b83a90f0e1ed49e5483da3fe0ff41d4862d1b9a222412791b518562bfc5a18ab710ea21c4437841508a2115c22c8be32786165441087850efa13e42798787158a303461280ad0faa32e453c8a7b14e629fc5198fbd1da626e44888755114608641e783d108e61444261883d21114896444862d1b9a093c1309225270e0e2c1c78391168a11645bb93c310421e143be84f30f0e) (q (ReplayFast.packedGroup 6 0x2e7a23fd3c11e7630c212ec47f0f0e0974a0f86ef0b621b7c92c8c6d283a1edc3d98f3b285331a4a13cc8b11355076827941f0b6249643c3847f04ba1bbc36f85ab0b7205841ee941d0876509679f941aa8472294635541d8132007c3c3941300e6135429a860d2839507e23f904f04ba05841ee801f0f0e1a342a985af0ac216cc2d384d50a6614d43d887b7283e1ccc476942198da31a48258da6a83f01d400f84d50c6631b479d860d283a10eca0d541d8132025c23188f303ea21a416f8211070a2a8458e941918d1506e8528c68a82b1d64629425da09e058404c8097003e1e1c22886f5197a32fc2a985af0b4e135429985350f621edc3198f1304ba50544738732a82b006c228810d278e007c26a844107ba105425f81f50c1a480c1088aa104262c749e6941514621d6462b8b9b20923572a0cd04b1145505e44d8c74a82b226c6305413867e3a3aa07cc79185e1b14626540d988a1b14613540b98e630ac3628c489e77223479d4f139e26314a9e5ca3327954fc64528c6ca783224c79d447fa782007c827940b0aa61a2c2d384d50a6611fc3998735091223c223fd04f07ba0f64a0585af0d16007c2a984d502c201d429986330a6a16cc2b094130f6a503458e93f108fd121661686c5189511fe04c809705d608441a2847f090a0954931540d8f0e5032a05d04f07b205841ee809924b21a3437785b50dbe16e4a0585330a6a134c03a940b281e504e3dd822705d609ec108540f8f0e1ed4a068b1d27e2503aa08cc7b18ad4186627906118ed503e00d821105d609541a2847f090a3fb40a0540da7e2084412a9402a8171ee43df82490f09500e8098c68a7e3082c3c253e9913631a29e0d3c107b2413a9e0d3c10dea1a342d988daa79b26a48098bd9170a3c1c61653cb8eaa314a9e3c21517b2225c61653c18dea11042288097003e006c47a868d0aa616bc2d384d5209e199c319860d0a6a0f740b08735021a01d40f8813f07860a3414382eaa77b0e441cc838b23414ee678288390aeb15d46bd53b5995e0dda90fd21f144d4eb603a855b15a94eae0e081bb07cd4e861878462a72706ec062810ca60f2244983538980e201cc20852ef91da4ce2947c391241b085444e4d6b842a0ebc6b54f3d802e4fa23d5c8ed0f5537e610a889a9a970cc4650c4430941222e19e87b3052d0c868278e730d25085610a888b0641320e404880b257522162f38df8906f17cc35d86410c450c8641b888527263cf45ee920d0642352c641844b1941352e41b8f3d110a2f74906832127262f3c6a58d2e86430c845eb8f3d106e22145ee920d27263bec5e487a7234213f4319865f16de2ea41d792eea41b1be437d91a0a0df4e444514e99a092228a6e7c1010c75320e445821527263cf44428bdd106e320c4448bc89a970704650cca111c9320e10a888b178e320c325888b042a0c849478bd6990b18cc31a84fd01f64aea54cc1d703b22a6241bc88b042a4e4c79e888517ba208c6e7824d0b3a2f246a58bcf0c960c845eb883717a21e6c64288a2906f222c10a832117ae4e4c4428bdd1046373c1268bd11e7a2f6c3ea859d179220dc7ac8bcd11ca44fc35c8bcf0d363da47528e989a97222c10a8837110a2f749c988231a963cf26e7c837110a222c10a8bdd2726208c79e8dcf178e41bc37388eb11c141be44582151e7a22145ee9393104620dc7ac8bcd179e222c10a8bdb06422f5c5c687a917a21f547b48a791466246c5d44dcf9b9e222c10a8837110a2f749c9923317a9373e44582150642119c41b888517ba4e4c4118f3d11ea352e37388e4906f2214445821517ba4e4c41183211e7a0c3c41b8d4b0f7e1df26a5c4f51c7e2f5241bc215111622145ee883711ae1054187844908a62f145e88bdb111608541908bd70f362f1c79e939310ea21c443783ed11ea1f549468a7914e628cc3aa8d0913722f241e783d1111608541908bd70f4e05145778b33154e21c43ea84c709864a3453c8a330eae0b0c0fe883d1a4a2f3241ec14d20dd20de4458215110a2f74224830f2726208c79e877d0f0a20f45e786e7106d20f64458215178e320c445821527263cf427a8bc90c9648322cec4f527590c864458215110a2f749c98321178e23a441b888b042a3cf44428bdd27260c845e388e90df61be48d084492466085441e4321910a222c10a8bdd2726203479e83211b9e16743738bcf21de18bc5e4462d861e09622cec59d111608549c9888517ba18b44068d4b04b20c3c4724d4b842a3cf49c98d4b1b9e18b41908253002e13f4977c2151e7a228c86dc63d0c65352e10a888b0b3a2e349c9888517ba2f6c6e7862d06422f44406809504b2083c6a592991751352e3e987cb17a916764458215272622145ee8dcf0c5a0c8479e880d0f6609246a590db0202167286dd1810ef5352e31682152726092412687b311163cf49e48d4a9b9f08544458bd127263cf43c387a1179213d46a5d0b717a9222677d8d0f0df61be495d483d91162f52316c21527263cf4442888b17ba2034190862d179e1b9c47388379cfa2f52316c21527261e1410a888b17a23cf49c984f517921e84317459d9b9e18d2190c2151116320a10ac889107a3094444883d176218b41908215101a442c5fc8837172a352c2ce88dd185e0ff447383ad10e221bc3d1821f15d226844cf8ceb14f2) (ReplayFast.packedGroup 6 0x50c29cfc65b284111fe221946b25d2105425f8787273e3c4ca4f847f2815528e23f8f13281731a4636940b150e28cc635889b1fca1d5463d549fa84214cc3dc539fa73e36b45f6868d220250d63da850ea73f110c97484150f0e508477d863d22021a3c0a293e928d621d410a8bf118ea4e7c5df4727a5d20e04a4f8465062602a4a1a83050dba3a3c47688690a5e161c26a801d0e4e1e1ca5154a597ba0e645e154a39e7e4ba42328305064205ac0c584a329430e44a3a549fa86a3a3c974825d08865204747943511da4904a42d1010d1950d61c094350f0e52149388c6928ea00b4a4ec39917a952163d99458a86b3a3c1c092e904ba110ca428603286952666d693e8a8e7110c3779472a86b5264a4d847f0f0e31b4634889b19161edca1a8b14a9371bbc00c8015159152663c387b1292a525e6d69428a92b1bbc9e492bb0c6d5216974948518da36b4016868d286a1edc88054858886180ca10c6350c664aec08184f700853a3e1c092e904ba1054230845d06260c3c05486b91d1e521436e8099292651ac25f87871b5a31ac3c28f132841524e28f948aa90b026438294850f72523e28f84cf1a0e040c048548586421e1428f94849d1f4ba41c0846106260c1405480991d1e1b74187948f29255236390948ca9271e1c6d68c6928ea00b4a2e83a90f6e2fe45fb949195063002a47c7b129161e12a46c72310d13a3e2438e8e81530264054548b896e13faa44c0c5021152160a287870f721e1425b8043018a0e2c1c88c6b28d63f94a429474a90f29ec44d928d180d521643a821517e24e1c5df545998da505ca15438184ba0c840de83810dea236446b86e1090e51cc20a830508ae21a4a2c546d9e525192a2cc14528d62eec78d8bed18d64e7e7f29386890f14bc2c385e887030c840de943328d6097420a84bf0f0e1a3473985810b6612e42d380990b5e135404982bd0a6614d4062815f0c6601d401688db29060e0422d88eb090e120c244847d05d6050c1098b1d279a28c4a2c4381837a50cc223942d0e6a07c49cf838128d9520e42f87b711d208a420582eaa9031b7ca39547f84520baaa3ecd1f1a22232c43c8cd3182e31749a38c28a8f70054010547999222f641c98c069923320464854779356227471d8bd8a8eb22746345473803251c600a8a5e9b5b08546d68c76a8df0854630888d18ed12062418480a867030ca19546d877e1e143dd4dad911e30b24dfcdad137e220aa35d01518d5519e06294671ae951a6062810928cf50cc0a1448189021cf2a32cfe51169518e6308c7728bf088c637545d98d2516e10a9455a0962272a26cbf3178230245768ba4a04f161c434425d84ba4ba400b9445204d50ee5198754a8433f9463688cb150e2a145198d390eaa22d4992cbff07fa2eda938d43b17ba22546325027a04e0974739868d0d724ba400b844d08a610f41828313003e105425f878724e231a410a944d0f0e4c943c394038f6e5082992cc69042a13542c3886911e61b74a019325191150fe10a943ca4e3097497480170626517c813825d25d2005ca2984531ce61a3435c844d087a0c4c00f8415097e1354039945504264fc43c38c6d282e31ac4658bbb24e22a1c5428a331a721d747e98bfea04f09749748017288a0254187830b28ba0844109801b04ba39cc9649027082a12fc3c3832102d601bc11687b7287e1ae4634821528b631b2a30c1ed00e950567899414a8bb025400f801b09aa01c4a2e545f8a3e407aa2ec16b0641516e4658a87150a28cca2ccd3918d6515e7f2875d116a2fa41f98bb6a8ab1ecc1165417842a22445ec5027a88a0974813830506160c3c1898095003e006c20a84bf0f0e39cc190868d028a05aca19818711ae1b843788071021a135429985350a3e14bc09d901f10d200b458e8f1304223c6c9e68213146226ec3ac941718b1514e1879451855a0842a27c45308aa005aa26d3f11e2631b462988cb150e28cc3aa944b9fca31aaa1ed39111394fc69f8943ca8932e5474a8bf8a88f143c8528bf0a81b3fdc4568bf2a817232c464940b0fe65032a22c31328870c2c3e55441937636b2a0acc6d11965054543543f9fee50f6a118c78a87722344488bd2a87323b44345203838a06f4347502788b2115c00b425d84ba409c90185330a3e14bca1c85610f924f9c3465439812e026423284610036413c0b5943300de061c15c802d1daa50ec37786df287150ee00d86330e6a50e623f8c6d286a091c1dd8faf02120e2aa1ac03517d93b563da8ed4a86706240b554199916306c616863f1895480e04b825d003e006c26a807102d6413a813c25d0132025c00d8415097e1e1c37a8cbf0d1a413c2a985af0b66169c0a2816b00de06240c394330a6614d431987352406236ca1a8f13204e50b447a87bb1e36120c7d78b1d279a28c44dd8c6b282f3f9480a8dad0eaa2fa2813d41d057210543c387b711d208b422d8211070a2a8458e94172872272ca0c8ba317e2312c5c28c0722a2409aa1cd015146226ec9e08be9286f0d246d6543580361e1c3d887b51cba04345508b1d279a28c469c8c6b1fca019c5c790bd17d150ce00f84d4a8631ccc2448734a85f31145f58c011772451c5bf541d842a5074616542d888e4e92a15c50f17d9507e299851f0c65507610a889318c150565199414a7833c4c3ac8bbb043e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b8ca8287bd0d264b0c9ff9482aa0b1a4c961948328b3095c1c75447802a146c59a838e96334afc74c80a90f0e2c64299851f0f621edca37944728b251bca505459a85644ce37786f30c6e3f6495d913315912c663c3910109aa01c49a092c3037e2c643d9946f28521bbca41850127fe31a48148df51fe52c66a2c87bd071e095c58c942aa9f72f843258be6a57f3a6495f902f0f6e53ec47686a92a0153eea7d902eaa072f542158becaa0314cc2978732a57f4afc354868d0d2240bc73985810b4e14cc3db80970132490439a8187081601d40b5801b04520af44b64d698cb635a2a7fcbe9083a2ffaa7ec165002953eea0f942aa57f40bc3db851f0a663a64319942aa05f440426a858d0d193a6681785330a5e3ca495f851f29b21edc29a80a91d3223a48fa94c1102a532619a8868a9831bd437b94b4a90700540b54f298dc2239c35487329d333ca43c391f50dee520c303946b06420514a199393078604fc58e8e98a90731d45d28bdb074253029e0d2bb071d4afe05491f50dc23ca481785330a3e5364a0e8787257e02a48fa86f50dee52d40548f290f0e40bc3db85330a3e536425f91f50dc2181c19084d3102a23749e08091018a057c1c780750612520a9e0d41d22660e449f48b1528224f0451b8bed173e269457c52bfa99231d2817c0a91e521e1c88084d50b1a1a3437086f1283250749f44f298f0e1ec43d9880d220213547f488dd1eb2239403880732682217c47388e928321bdc8c186f5028a05aca35801b002a0aec18a82570786180c9318c6b1d333f9c794899f1d322fc462b8ba315f22efa794c9bd139a4afc78d8bd51e5240baa7cc41717fd4afe95f8bb48153181c05454f7802e297a240cf13090153d6185830505d553ce22986f5003153c6519875929df2274a76cbd129d70e645db54e985561f3aa73cc031d2a2e7aa72cb4100793b0e62d8c731d8631e2a71c7b709a9538677d8d0f0dde4aea9e5c1c52795357662e8d5d173d537e37894d919ee236aa6ecc2f17822f6c7838b86a9b71bd440e8fb2a9b31bc431954d787ba1a52a6ac1c12575531e45494c5298e3a8aa69cbf11d462efaa68c3a11ab937ee00e85631bf5533e3568074a99b29cc68f889b119231daa5bc097296d532e1088090a67323ac99c54c9989a379c61754c7a2de0f3aa62c3f307da2eb2a61c8a90e7e499a7f3d04b1fce301aa60cc6318ea35745d254bf97d235245ff53ed86264fb2a5ec24f0f0952ee62386c5185152de04c8464a96b0064a58c01728e152be6268641185d4f2e04b81bd1ce61a528dcc89b18ad3c3e79488b69bf7097434a4481a79629e212ec18d037a05aa054d1b925d2120478794b5295a02a412e87871bf614cc29a84cf012652bc536870514572984447803f0126430c44d8da70c920e445158141133a07bc1d48b68a95f52b45644dfba20237ea8dcd2e909023c3ca5a94ad0152097422888d90de21bd437091a1194a298c5368897296d3c3e9748481015209749448ced0ece1a3451382ab220214cc2978f0f0f96010c01f863914da2984447809101261e1c86194570e6a1ccc244884b11e13c3e12e80a9090233b4944809101264ba453385330a5e1d9c155806f0f0e1144220928901224ba40498041008638fc666873f007e18e401e8415097e1f2c46a88070e6600844ed81f50faa18340168aa10eaa430c78794b09bf71f3c1ee86929a1b00548618215295d2b767dc8014890352d412e80a925d23434301802d15ba12047a1801495bb1194230868d284215846d68b3d14264aec79e838b077646e401a4481a96a097405492e91a1a11843c394b90a6614d429784cf2936024c530803f15ba4f0c240888f2186226c3248dfb145552e6880869302d601bc99b4d0da96a097405492e90f0e32fc59e8019002a4aec0218d1d1c7e4f0c66688930c0600b486193bd1a1a1b84a2b4d0d8f0e4b24348910102d614bc0c387351bae3432a5bc019002a1e1ca2b54b5a88a02a2a2fcc5718ee31d4a2f8c60a9672f441d18b7ca96328c49e654af8126298c44d86450c964f0c36e89da870333b41c0868ca95b00542d89274a39349d452f4263a392098aa55d4a318ee529444e54a998ba1fcc633542b9b5a50aaa53c349270d528e10a941718ed527e4138b58a373120c8dc549997e231dc1038bbea90b2fc45df834907a151ce1a483eb07a150c610a8c68870704ec1c18142a82b2eec1038beca74331e44468c628e4f026422d40a984ba1e1c97480a9064205a41c0868d0e4e10f422093a128623a3a9d0c6ef1d991c9e054825d064205a41c0868d0d720f640b083dd25d2105425f87870e4e51cc23191db274202641828091096e133c268807505d652143c28f3f04264fc43c39414a90b1b743c28487290323cc43487b8a8e7114c65e8ecca8af375c44d4727889a114439394318dbe3b32393c7271d1f526456e84cf28311c9e3778b3d2576430c1c5847f842a52821c0ce730972024a054d2e904ba0e04747872708fe1194a1880a8a86b51ac63588cb150a34e45438a3328ea515ca32835f177550c635c847f097e31aca3584150f0e31b4a0b88cb150e2a145198d3928ae51d4a32835f005911fe974844308fe520423f92e928e6105425f940ba8d61e1ca4c94a31b5a5064a1a8bec88ff11fca0585332909502e3468e730b4e) (ReplayFast.packedGroup 6 0x542ca878f16aa17519ca85550f802a543600b9456aa171bdc40f93370f921f2c46e809104561a2c6fb830111ea031c1478e0d0782042aa83c067177d53ae1228210a3732f448dc8bb6a9872f5c5de91b987320d9a53ad337012129c651580651aee39243dc851f0a6a14cc054878709a629d4a2f86070c1a18cc34686910ac246e453892c328c646ec58e549f979e19045e55495844e0842a31d46f241546ee550813f078207d28dcc09510524c72538d46f11de056c0c5815f030e4a1c8dd810d01222a8499b8b1d060e127c8dc8c7518e2318c9c88a70a37351bc8dc889b28c529d63038a74a58b22ec45b88a9258952265f78ea31779519e40f9447854a1f2aa1ac165011d502e5f88c5718ea3184a618c6e94eb01946bb8e4914561ee4299851f29b2507429794db09a614d405487870d1a1a4430688e511be1fc440f87c711ea46ec0d981bb02b605945508075011e2c7419b822705d608441f4822f11362fc462b8c7518c231bc4548ee50faa29d451d53418faa019a8ddcadd250e46844ce80172186375c8dd4e498f6a3edc88084d5205e1f249a08071103606fca414d7780ca28ac3df87bb0a66147c6bb80a9281639247db92330dee234c71f87cb06122d62a05c06514561efc3dd85330a3e35dc0548f671c9336b42879499171e2eac5f18bef15fb0eb457e4d779f6e18cc68786f325764f6c3e58785054a37da032ca2b289651ac05484bf0f0e181c0329489293e1ae46bb86e30dbe1b747398dad0d26180c72487b51e264a1c6368c69295251d44638a8714662f543aa94eaa50f50aca234e4989aa01c42c394349aef12fca44949f18d6181ca2587870c060c846bb85350a3e1ed4789946f27d239245f69411162a1d54864cca700cd3926a3781bf1a0e4b0c0c38e492942519a724d46f294244ca6bbc1bf11de12fc26a87b918da01c403993892586400c00d82bb219236b4a05870528322fb42da85b9083a10ac3c292871c9235dc5e350c980361e1c31b86ef219252543bb877329460c54a3a83312781527ea448607289612fc3c3902f283e1a3434885330a6a14bc3da8dad1ce63c4c04b8099293e540439a88f1092e061c24a92c302d60e2400d825f18d20a3c10994f114f231ac5f680671775527e6d693e91e26512ca088b1517da1d546758a7b00ce31aaa44c6070f0e540c306860306421bdc37086f50de25304a498ed50f72507429a942b27264fa458e8aa1027e061c1e09182a857092c1c3838f077e522276ac823049a1e12032ca2b0f7e147c29a85330f7602a43c380650642541c0df950b1b5a50ac36f941b293e095ca2c878525860314186806f1daa00faa85cd0f29c24b0c062806f007e08b4810901eaa0f1efc297851f0a661eec319868d285639cc58c95010e6a025c04c878511e207b424a92c302d60e2400d825880cb12fc30684d30642540c37094d9289653044118785203e2374184830304ae024411488f5278e4e4c0af807505d60fa4246813f163a44745f88c5717462f640328bbeaa07239458c868ca86b1ee488084bf0f0e1a3435c86dd1b5a541c63695032869541e7148f4511e20efc745550597a2088c5eb54b984463012724ce291e8a392460353c1a8f22eea811c39120464e4419884a09d33019c5da4b198b6639ca521cbdf08462f12515c60714863a6458c8787145602e42ad910129c614cc3d893c128c3079c8b153c1a8de143ca304a2b9d322c643c393c1101620149be88091906005c509946f008600f4a5c86030f6e341c2878a2b27854f065218e9916321e1c3e4855b2202538c301852f0f6251bca3093c10a1d51865f88b8f17562fd41d68da6a84b0fcc1e953c191da458c25a9460a66f4e2c3e54a438c0e290a968c2a90f9d290e58c8a4329c61edc03880730b0240bc349900300364cda521ce99163202a43c392370a5e1ec4a378a430c1a4d9442593c10dc64b429e0c7872a024b429b2c0b90ab6025498e869103861b8c06393c128254c760ad8165278201d2521d31d0fe2202c9be8809244e320c79e8017222233345b48a27071e290c8d0531da8de1f243e585610ab64e2c306840b23d2024418082a510d201d4479815f0d221ca40cd4f03871e0e1c781803ea5a3143ca2a8bf099031a346408692a46f440491b87bc9d33181c74c51e9802a4444861899d1e5342a45134e999632201c05491e926ca02a458c8e9925a214cc28f94d9283a14bc79487b70a6a201c3c387c923ea1bdc345860d08160f0ca1292630336042c9d680c721964c745165425878607240fb813f01ba42945f88ba317b2301c5df8417073638dca3b89cca783432c047536581522c6474c92d10a6614bc79487b7197e201c88591f511ba1bdc7fc87cb0d1618342059365275a432c15291e127814d96037819b1bee4d940fb531d9432289c8548a62a5a32c6440391010f914afe20b8bdaa0533c6c9684e998f6248cc8808ff8990306fca194b199d3202a43c392bf16321b7464085330a5e1edc81494248c43340c66386210ed940a663486a90dc61b7c36e8dad09a640a4476916303da01d425a9227113a0e441c692c3064140a66d6904b28e9320674c92bf16321b7437186a901521e1c26a80712a0a541c6d68c6928ea40a41c88c8907320e8ca84931d190154265bb864516e9541e36e8dad0f0e506aa82c6df1ce6)) (q (ReplayFast.packedGroup 6 0x525a0f9d4c12afe538c2c380730f6e32f49f88065239242ec349816101721ae4141946f07023c4c05484bf0f0e0f6c209833d18da31a4ac3954d0dde005c12283150fe2212c463889d150e0e4425081f31caa53c41099566ab0f51bca13958591da22741c884a1113607bca84557f997a01948e490bb0d260584141838101521e1c3de958528de55f485d869302c2101cabf51c9a9820a0c65e946f00ca0e040548787205e47243db82a707be101cabed45518d1530614187b9197a01941c080a9298242ec34981610d7251bc9f88c6b2afa51941f4958587be0a9cabfc4d300e955f65398d1f18da548ea5488c6a983472415383df080e517c3dd946f0f0e52541239510997b0e0403280a92a46059cabe94c10f6e440465e8017102a0ab4122833306295306abe806507020a0c05487870f7a14bcabf952302c2530440a82ad07be5604209832f062a0944aba5583998e49a2ac0c81511d25322abfc0a92a0555f60328381050602a43c387bb0f7214cc29a851f29b2548c0b3941d2a061bd400b824502c2134c03a82270656528414752378dde1b7ca1451c98d1a1a442c0816100e90e0603283812176472257ec03f00820e441cc838d14d10a0e03280a905063edc04d923715fa0acc00b957b82ce0f9a91bc7b10f6648da57ec28300ca026c7db878715fa1ed488092750172298c5168041007e08549de889c95fb0a0c032809b0f0e1efc299851f15fa55ec0b494ad03861834063557b94c628b450c9579842a55de1d6889c95fb33b43198a63145a008450c8afd14d90a0e03282830f6240bc88080b90f0e1ecc93a8a5f09aa01cc1169573101e16d472e957598d244765dd8eaf9eca2f52138cc2d177e2e8c60d8c57170a0d1c10f8395008a039c138428380ca02a4190816702d255d452f911d0f6a40bc35c824927e231b463594e1002e55cc1568283050e0f7c18a8f4507d21fc4a518eaea9c316d42dc87849d5f3abca32511d864205840b481670f7e14cc29a852f09a601d415383df080e0b94478957104aa094ca5183c329c21834086813f1d162c7488e8c68aaeb540c37886f52926297c00b8823145555cea288253002d55c6153821084ef09dc18a5359a6b22f5aab7cc0108462f4aab6c2b307cd55ae5ea8423180555a65ea8d831805559e00b945120420c0c434555f802e0944a28550f94c600fc0488093011e557c10a8d1d2a1d539ea738c68a8a3514400b556582ce53daab1cc150c8a309a9d6c807275955863e4950b105154cea9981088e030264380555f8122024c0479080aabb088c5f4555b84ae0e1aaaccc81064239cc04b9432aaaf087c829555598a22e746008aed17714b7e96f8d48aaa73fdc45b94c517ea2eac8ce8bde9e4b08e47925551916e53145d58e2117bd545ea6295171755553e07c92baaa9b1b74346554b8d721cdaaa4c38702560e3aa84d50912561924606554797c210745fb5545966a4aec1c6554380ce2ee2aa0c399177554fe36e941eaa7b0ebc5c0553b97de081c5de5539818a00fa451c8a318d143968728bf4aa6f2fac20e8c00aa67070ca994485890a31daa9ac1bb0c7554ce0dd868eaa631b8c348931d0366212c4268738851b485c146849ea4031584900552f865a0baaa96d38b042154ae01f80411a8154a65e183a91815434e8698c04aa4f0b8420855258ac21b7c34654cb8f96489ca658828aa471a4434986f51ce554861e7951f83520552a8ec04b078a0a3a166c83f059a20e26bcc3d31af20f42a8dc15b00e950964549424aa3300540af8d76aa2f0ff45ef55159a262a8a7d3c18b1f4d544e13d849891a7234c24f53038f0e4586634943111353ff60f4813a957b2fc45d18c6118de301c55e8bd89c93126c24f83c11ead29c61a78bd894572d6480f8ac4892b030401f406594e21aa403286e3205e1a44299852f22c10196515806514e23ff40548787092a1b7c36e8e490f721eec29a908128be36b4a8987cb062222741c8838726060e645e88bdb24922f5aa89c309060202747bbcf77051d542e3e4830d0f9d39260328a711ffa125436e8dad0dbe524c5158e492a16005400b8a131e7a081c516550b90361f2ca47c3090f091256515806514e23ff435480a90f0e40bca80868d0d2214cc28f852f11e215842ad8735030e07bc24a863300ea4b0ca4183891b5a0a943e5881b28be2274981943d87320ebc5b7513397d232ec5e84ffd8d521b8465f902f0d1a1a44299852f0ab61cd40d98187290635dea33807494e3019451587871aee39243dc853514e2542c7fe86f3038606e4a2f946f0c1a2a84811cb1d11353ff651580651aee3924538950b20463ff47e28704a04728ac0328d771c921ee4299851f14e2542c269945f28de23bc05487870dde420431b913300ea0a943e58311292a2274048948f01ee408a899ca2b00ca35dc72487b90a3e14cc538950b11de51bca2f86370dde420405487872266040c07b889d287a0e44198849b03221282899ca2b00ca35dc72487b90a3e14cc538950b28de517c31b860d0dde4204054878701224cdc81082872266041c7d781e92a23321c44e521f844e0a3a840c015243d3b0e62d90811d85487e5338ccd002e487c79e54eb854a53ac048530397824c0c5db550b94e228ac0328d771c921ee4297851f0a6a14cc054878729b6536437b941d0c1a) (ReplayFast.packedGroup 6 0x2862a64c69502d20a9c151804309ee52826aecd5d18d1528600c81670d293a1e31986631d0d3a466308ba318ae3a445df5497980e0ff45df5303a606096a802d00521c951d610a8c61112a2f62a36c72d093d50c639f890aa57f4afc5f95429982e192c623541b808600fc31c541586764e041755403a7020f8a981c309260542ae8558a7880cb181c03253e98d0e4e0e8b6936aa6f70a9c1f352179a7251b463551af8dbe1b8c00c516187be0c0424d5027a702409c03a453380e2400c34940a988260f7a032c065097202a434644878776544c706428d867a0eec24c4271a7061cd2099c3c7071102a60998065097202a405c8283051a1bd43708019090e14cc47a938504e114ce25c80b90dea006400f801d0d26400c03782bb030e284429984cf0f7d234ea0c91608a6709fc19888d2890f0a3437086f500ca12e405c80190de20a0c9bd447fa9f22fa2146c06509721a4c099801d2006061c0388283017202a423f828d099e23c425b8787090e525ca188c6927d2227431e8ff30c6e03f49e044878dbe1b742f58dad0e7a18f49f4428d803a400c0c3806f142212dc14687bb0f7e121ca9f88ef093e46bc9cc8784890f5054636428d8f0e121c477828c890f1b7c36e80191b5a0cc4a14447f8152019409984b905061a4c00e9003030e02e4508878708fe500c0548065026612e405c82830d2600745089003030e11fc03784b7003e1e1c90b87b3283623cc29980991022121ca65541b8dbe1b7400c8dad102244e4a0d52178f0e51bc3de8c6928ea0e4444d863d190e0e241c382810496526ca34447fa942485c3c3847f18d1528647686df093e0cd400c5429a9421262a0acdad282909fe198849904fe0c52099c065097202e425b81330dea0064a1484cf0f7252f676a87bea853019425c828302661bc437080b90dea00649bdc4b70f0e20549bd87b10f0a095c9e39428a6f750743c384cf28514c0e18182ea9d1f5064981413380ca12e41418693017204cc7479431099e1efc26886b918d6512c9f884b726f60fa49c088b518da29cc68f88c72ad21fc4a5e537b82c2134403a84cf01521e1c634937b0dde1b7ca135027854654ba747c13300ca09c626787b88267019425c828301721a4c0548133204e3a3c3d987b110be212c26884b90d260f6c7f480b90f0e4e0447986df0dba1c8c39480191b5a0c54117825707865324306814304e13a3e81387b310be05843c38e8ea9e32f642118c06a46f2ffc6c18bd09d1f134400f8229003a01d417582a300321bbc36f8e8ea04f058491b83db0f0e217c42580a9204e13449c0502798d251bc4799455204e1b7c00c94e384960c5291bc85f109602a4a7887b7246e0064a8794e2a93b52745dd550f854609dc1755237a8de1e1c91b54f1899e1ef2a65c86906061e12a64d475191f323c1cf83a117211c863228bf88a67006419f9254826704cc3d9806509721a4c05c8161015214cca65801910221c8403985872992104a390c13300ca12e405c87870d2605843d887b3015214cca65801910220f6c7f4807527020b844348315090e1c8411782570dba528c9c983c30c1a04fca1f827184e22f62a65d25505c2538a299c01f0452538ca65832f0a660baaa65c01924aa472616b83de826751bc03284b90d2602e414181610f0e04cc29784cd0f6e01d48e4801f0452532c00c82a3065e0baaa65c5b9096a55f2099c13328de019425c869301720a0c00f80a90f0e1ef4a65936318d253c400c84870e0a0ccc4349227113a0e44147804b09a24e048479026a9e351bc91b54cb8f7a058405494cb29c7134403a54cb867249549bdc019250b0a8c1ef52558b5616e44344133a8de019425c869301720a0c0b0801f0f0e1b7c36e8019026613343db807504520a8c19782eb23934e04abe4133a8de019425c82830d26058400f801d01521e1c3de83330a660f7c9b18c6902665614813413386661e1c1258315109a22741c8838d051e54cc09681330e79409e634946f2a2114ce151830d204e01d2141c0b92402542c00c41f386620e02032c1f30506019405487870a6647243dc851f250a53042c0936524aa1b84648950ea50b0a0c8e487b90a3e02a403281f30a664d943c39201250a49d4ab086e12a1d4a160548065250a14ca8e4c06503e64dec8e494e30b0253028e4d37b015201940f9853326ca0a0c3c387bd0a5e47229b2d2590d1655b28e4d4c10b024d9440386f119221f2ca0e91c90556102403a5365a9821a2ca3783e705560ac43e38075081206548e4936529594dee0f9806501521e1c7ae937b29c6160493a8a63145a0854a65537b850614cc0f9806501521e1c9bd8807250a1f229bdd46f26f616049bb5255a9821a2cab683e705560ac403a819529e24954a5654f1a8de298c51694cb95fa22729bdd27501724dec53195771459530634983db0f9d49560e180c699231bdc0b48ce7295914ce0f9828300ca02a434686910ece16042b082ab205e24cc29994c129c60f7c155816719da101c17294cb02ce4954a6c8017218633344ce92870042324464e54c183e601943b382ab0d22059c3468561050602a43c387bb197a51bc1ef8ced080e0b948e48af52042005a8e4d45514c532f640388e48703091418a41f380ca472485d80b9298232f41c080a90f0e55fc3db81f307be0ab400b86ef0dbe))) (q (q (ReplayFast.packedGroup 6 0x56963f083f51efd563eaa68d810c654d9604985668ecf4d9456087e710aa214c3b386b902521edca37878726d656840c3873923a14d969b280650d7251bc3c3936b2b421a342ad919f288f3d8c307541588d62472a09d2092826005a9e7c01f279d504e4059336a6fb158c25e8e6115a94d9635c8767232a04a43db946f0f0e4742989cbe71d462ed28e8c89b113a56e4ada864b2b6d465603780730d523494944953102d64df4a238adc9dc7089c15482ea99070f040f784a294d7158c5704a2da83603dc31a47678d721d9c3f395ca8ecf1ae409487b728de1e1c3b38c13145a29967c28c42945b572c0398fb30d5254c467695251906289a425c55b24b11d9e09487b728de1e1c3b3884b182a3e14622484b8d72572c15580731096089ca4a94151dc5212e35c95cb06720aac0398fb328de212c0b4938324fe1a5420382e50ac223cc2f4886927da4df48ca844f01aa097ca8e484b94ca3e1452747678d723ecc3c386a91a4a5494676876702ce320c516828719ba29aa143c6a92a4a320c516833905560194425878711da101ca0a82870946126c0f7843b287a22728cad383262600527d9c56324125614a504ee3848e35566438dc29907561400b484b8bca5772094c12918d204a46aa8bf118ea320c3e98c570f7a51bc3f38ac11096143c5f892e1180e2e8c63094cf03da458c3368b85177e0fcc771484b97e21ae4425850e9aab04a4634812918ea320c3e98ba318ae31843f38ac10fca4dac5df95a51b5e35546034e9183461c622e8c9f30ba1320e0948c8318d135566538fd2990704a463a88a500ca2e8c62b87bd28de2efc10f8fb3190635545f8850f07e60d2433386a92b92183c54380c9133e0daa6aacc8328de1ef40948ba318ae2efc10f8fb32be631d44528c610e7e2d7c56985070f0e58049c08c4b2b1e2a1c5428a331a723a445498f9b232a01844ec84c9095627dc1a3937708762f62641d46f0f7a04a45d18c57177e087c7d98c75180e525c8a88d552bf62fc4b008c8329ae1c04a098705038a070c9b291d0a82723cc2b088090bba49543e682d72825535ea6b938327ba202440595932b194f7657a93dd14c5535e227844d2b1a158440494d70f99320e32e8c830de61bbcaf056018d52212ca9286e32bc35614ac64fb3abe62efc63a806517461ae4425850f090a2fc432e8fb319062f641ca95e1270257dc7ae9600abc32efca4b95fa990756fc0828c832bc15806aca8a632bff05a49c18d4507ce1bcc1588014ab93232cae4805117e157262f395e32702572446555fda4b23d742ad9380abf7301c5af8b1b15a62f64a7889c7133e449aafcc7fd09ca1da2afbc43d087e56327d9c8090bba13c47d95577889e1134ac645d1995617440e8871887ff2a4c65383fe825304a45cd946f0f0e55dc5db55cba6d61d9aacac5632b2904a63de95cb2be61e1c09487e710a62154560936b2bee51bc287936b0f0e57e4ad29454abf32eac8548b8eab4b0584ad255f7a8de199c39e81ed28a904a63c3946f0f7a572caf9812928aa57dc2878b8f2702429421d9376ab1f232c20a958eabef1e1ca3795cb02525154287889b113a42941d695ad162a57d68f98baaab1f57cca72d38126ed497e3278b26825301943de946f0f0e179c33386a91096549430786dd0dc604a440591af2b1d04a692f93370f9214f42b1868b009e04a4a7255f38fca156c2f184d30d5e164aaf8c09f014211daae4c41526ed212e33386a91a4a490413895252512214c42588ed030e06cc03295c903e24cdc30780d5008516662cc8768abdf406483a55ed93e21742af5d3811ee557a656094f8abcf202c19a843d25f6127aaf2c7f10ec1578e3f280652bb90ffe3f083ff1efd5786319863509e213b40819337283508de11b87ff1dc9577e2be8754abbb1f942ad86ab0b25576e69c8a310fbe4db42bc8f04abb3156c2c9528b863a4a2a744c787097e3a2403244e7854e1134a5d44b18962139aaebc8ed2bab07bc44255d38366061c0f855d18bce198439955cf93b21322ae6c6a92481572ea378c53177642a45cf55c99a4a179c33386a9248209c442981b3030e01940f8853d026a183aadcd5b92831571e3718690ab8b191464a55c381ea00faae0c7450ed156fe31d85290c6956f636e95b8ab77063434a55b98c7a18cc84e86351b023fcc34686950d5a4b0aadbcbb507322f3aadacbaf07322f22ad9c90913ea145aad8d4452b1925f60c0897c9dc30a6c77055af87e60d241e755ad875a0edc5b645178a2e14642b985d2ab570514a4255a987e6385aad3d38127ed56969c086930f8a0f92ad1c40705ba0f7aa78d4f118ed56869b58690ab3f05842094f819f023882a56d4ad19d9567637a9322ab37204c4345599889e113400b54bb87ce0c540b38016a8fb52eca3e5597a88a0714ac64dbb9b762322acac4ed09794e0e0b4938319d9564e0b3800fa2da003aac8c73309261cd2007c00f07c114de39c85370e6d32ce6598092ab1f005c00a899d2aee2862ac6c0152185562e00b8019002a4f0c3228a4eab131d9ca67c6ab299d561e33192eeab0b5114abe557f9b0218eaabec80b255d48ae00c92bb2455559e20188b6aac31ffc494432792522644193553f8aba0062a99c8ff131154be331951383de09c2a7cc4b500e9532e3c39454945329a45148a6329a2) (ReplayFast.packedGroup 6 0x51bc1578c75114a318462b873f1cf22d7c58d8ad30c3e2a1c5428a331a8639fc69c8e8924764ab4397892b185a5064891934709b22efc3ff85f71f3611ac490891d11fe24a40fc819d14c652b43808cec92571e1ca37828718c2315c39f861f150e39fc5198e89255a24acaff8a6328a2145a495c129050e31d4452861f150a34e43c3946f18c2315c39f8a871cfe28cc74492ad0e5e24ac404880b2b1a07148d8492b82520a1c63a88a50c3e2a1469c878728de318462b873f150e39fc5198e89255a1cbc08987b718364e1c531816919da492c93a8d451a1a156c2f495f70666301ca408bbf0fa63f4a397c69726d622dc3f3833907d256da30fc113050e31d445282af02521edca3788c711961fc420a851702d24e0caff916d0e024daca568ee124ea070c2ad8b410cde373a28bcaf527ba298c3f38ac10ac64dac8bb41138f0e04a43db8287183651bc1578c75114a318462b873f288230b40898bf10a2e2a1c5428a331cfe34e44dd923b12161fc45f8870916be2b4c3388bbf07e60d24a69846b00ce35ec3e990b28a2f231c46589031d0a1fc420a8c0712622f62089c1290f6e0a1c60d8c61288230b427086a92a4a187c3c3946f055e31d44528c570e7e39e45af8ad31dc2044c5438d431cfe365c48592ad0fe2145c26c862901ba33cc5ec95772501145e31e892b0c1e2e1406a80d91612023c04890c282272efc27086a90e1231d4452873f1cf22d7c58d8261105a231c46587f10ffe10546e7863d0cd21cbc5c28c07292e53c41d38427124624240438a1713ea265c53289cb13c6280428b8e270c52045c089888105e61f848e14a658e1231d44528671146234e491d8e211fa61a9c3e9816f29ae403403a428782521edca378787050e304c5328c1318a251045418c24850f04a43db946f0f0e19c472a82871e822a1c5428a331cfe34e444d863d0c8a192ca4694fb28323fcc6268c45157e2d2cad295db0e7e3a248e89313176a1bcc34b8d7b00ce183c0b787d301aa4df4a098ac8a91b51bc3c3889b0c7a1aa4a2095632a1230bc5f1873f1d122ec4adc860f00ce1b8c64080d50fa6504c2b18a6ca32b365c06e822f1a813d067a0946f050e503415788cb082a395409487b70f0e226c32594fb1fe6240c7428bfd179e0f048ca4f41850e5034157946f1caa04a43c386a91e82226aa3bcbab12062eb2806c33929193d064658415118e1fc43db86450ca23d045f189031d0a2fe44988c889e8356f436e900d2a5e3d02143ce5502521edca378787050e226c44e864b28323fcc1c88bb507520e645fe91f1179d5146ab6884302ce504a9c3c2b319fa2c243e5856100de1f4cae58d010de6084c59e9450a55b158c9be81610d621a4a143ce55055e04a43db946f0f0e1aa430f8ee128824ab45438e7f1136227431e86452ac654243078bb10e7e035406c83a9158201d49be8bf92a620a1a956c7b70f0e4ab49c3889aa8831aa436e865b2b1d4e1e354863d0c8a30bcaa68d811ef94ab63db86a91dc2187c3c388a5118e232c3f884151ec6373a770c065220245dc5604e55855e04a43db946f0f0e30747708be1175e4ab472a8a851a72226c44e91d100ce18f4a0c8ff3075256d437987d301fa2fdca098e25293539565f088a511963a1420a95471792226c8e883bb28323fcc37786f32a8a092c72a52ad8f6e2ebc5f088a5182a1cfc59f8ab30f0e19c438486a92a4a4ab45438a85146639fc69c95db1d12226c44e80671d465694adc863d075e1f4c6bd86dd0dc6183c5ba816f2b16504c06a937d01214ab63db8be1118e232c74287f1082a551c4988bc89dc304a43db946f0f0e3b845d7889b113a50647f98391075256d407e8d9517ed4656a0c908f1fe53b863db87870c3e22745d783a92b6a2fdc21d94e48e5f0cf44769381093e1cbc0f695e89b9f183c9bb87eb27024ab2498c3bb067a1edc30f88ed0942126c0f681e703de01d4af4804b05ca177c147824b1669244e10c8d788ecf5694af7461f8bca578a157c76718d21d9c63a88a518ae318439f86b9025251bc5df861f17e20d24489936b2b424a2434681450ab6158403a815b02be5634531880b06660abc1c09413082a1f4c9c3491397e22efc4528c5718c21cfc09487b718362d7c58d8ad30d7251bc3c382bf00de1f9c19c919500ca312c36486cb122629e45198e7f24764df449886a50e165332498ca73137229e44cf8a7d18961b2c3648485057e0d241f988a518c22d7c58d8ad30d7251bc77094cd28822f642df909f1f22033c0ea804b07220dac4988213028a0a3c34a8d450496091c59a8d811b9e298aa20c34907e622942158e171ce256bc3ff8173010e0dac4c688309dc3312c1f988a5183619342df842b1c2e3b84ad749138d922efc5f88349114a2d7c58d8ad30d72534c34b86a30d2257bcab0814528822a1230fcbbf18ea22945af8b1b15a61ae43db87872b961f9c19c94d71f6656dc5ec840705ca0d1c60394f128f2449ca3b89ab13ee037430f901b185a08bc489951ca99b247483a89290ffe5332ae4c6a30fbe3c1217dcee505f62322ab0c8a50d921b2c80c95ef123a558446455b7855649fc7718a628ecf1d9c09487b728de1e1c44d889d0d7256daadcc787113618f430791d10d2209c489781e5286556de60b8bbb2852191432883a90d5230a45c0952f1805)) (q (ReplayFast.packedGroup 6 0x13473d80fd213a078c31b8e250dde006400a90c68a9b0f64089945f28de1e1c2a69107113649441118e490c823132928cc450c82309a883cc491bce30aa2a6c11307b23e9ca2f87b90f7651bc3c391070a9a226c8d88223249731343278b86a36331143278b7e8a9b51bc08987bb0f72517c7d383d9220e1e1c332854d178222741cc8bdb213a03f437786f31c4a299a2a6c223188a2ee444d889d07322f4c2a680fd0dde1bcc7128ccca2ef318c5e08bdb22470e646e1510798922ef488390551705441e3c38665009a22741cc8bd7213a03f473d81b90dde18dc712801509da431e00b80429ef331147bc8b7e89cf088c62443d99f4e044ca2f87b90f7651bc3c383d918aa314462c87f3114a139c61290c72252227454283911a72226c31e864916fa1aa462981ef009a5494a7681430282036407c92bb0662110c1258499051e0fa49b182e5116a10443e995fca18f0f64a3781130f761ee4a2f8fa709ce314462a8787176e441c35c8c2518b21fcc3c383c103de19b40268143028203048918a871cfe226c44e861729da314c3b780f90d52431c06c9525251208bc03a8691257600fca1982a32929448e1e0804d0cda07bc0a086b90f0e3f4420a889d29da03e435487350bb65514a158d2489cf1e1c5db84e7220f2df41d7889c89cf47bca7743d98e123e9c089945f0f721eeca3787870ce2139c5a98ac718be318c3ea88a507b245dc6138bb91136227431e864907220e643548b7f17a607bc026814101f2441c8948a85151234e476988b31efe11ac0c193b8a20f1fc4a549525220e33321ecc7870d7245dc613889b113a18f432486a916fe0e440f7804d1772050439a83990bb62f4c07c8d2528d2333494383d9224545de3c3889d17720ebc1cc8b7f23de2f4a891c33103de01340a18499087a50ca273cfa70226517c3dc87bb28de1e1c39f84e718e21fcc8bb889b113a18f41c891231c9219245c381ef009a2f040a1814107322f6c07c91b1150e28cc73f8e8914de3d1c26b822f0a7a38342ed8443257546c607c86a92252233ca1184152a4a4aec8cac24b2a91448e8918b87075e2f028bbc11309ce3e9ca2f87b90f7651bc3c386b90d52199c44e839117820ebc1cc8b8717b607bc02691ef02821cd407c85db25763494221942aa24747bc5ed8de387322f0228dc245280d139e39f8fa70226517c3dc87bb28de1e1c11188a50d52199c6f1889b113a0e4427388c7150e28cc73f8e891dca183c1178c67177a54941d7839917062f5c06a8f2d07163834221851a89cf0e4433386a90fe252a427395250dba1b8c7248649170607bc026814124c64aec883c44304960cc418a809d051d378e45282230e7e1e1c35c889b113a139c8638de31c92185c3098769147634e45078bbd06920d5c7998bef28ca1054a7250c78cce1aa426985e10c1e1cd469281ef225d139e1c886670d521fc4a54952525123494346855b1bc639243248b8303de01340a181410312467c0dd92bb092a4b0c9c98337048a139a6f1cbbd075e0e646f18b82a1870e6471d50b385660842840c3a9176d3ece1d48bb89f4f044ca2f946f0f0e3e9c7d98c5517fe4d9c5db4fb39f6630245e090418752370a806c2e524a13ece1118c0519ba2ef27d3cbb919ba30027c2c3a916d9395694494eb210139266158223185d1cbe72483e08227044c63b946f0f0e39543db8c1f0e5e3e146274f41816a0342770c86920c61f32397ce5502261cbc3db8c1f0dba30c463b864528c539560898dcf974e316c63b946f21522f0a397c11318ee51bc3c3872f189e373c3db8f85183d373e089872f1caa2fd4a37850e8e5f044c6e78c7728de23b435495cd183e2f0c770872f17113b863c383af0ca2228272ac1131b9e3b846368ced1caa4a249c08a610fca212a770c1131b9e4dac63684070fce0aac7d983e50d1205a49688a609cab33b49448a6105663d741f281bd02c22b04a094dcf822631dca378d458f0e54a444e4d2185560f92686c30110d12b263ac8d21138d29960e290c6942f441c0b089db86160f82498c349131d24ae19a880b25f51cbe33495128e0300644ed461f9582202c82042af87764a747ec952a850f0fac1d48470834f2f8c1a48bb082532f9c1a48bb48227044c63481290f6e044c0d38c5d182e2a0c61441a7822604a43db878728de5104a14889a82270abc09487b728de1e1c1438ad316362d7c6308c57183631d439f88a51cf2044c625861f17e21c04616941909c224ac5438a851466350c73f8d3913761cbc91d91230c52569480c87ff199e2efc65581a7286d24ae27088a50e7e39e45af8b1b15a6232c4818e85082a1cbc6038bd9140228ec8ca86288e030a1c30f8bf10226312c3c381290f6e306ca3782af18ea22946308c570e7e39e45af8b1b15a619c4308870112562a1c5428a331a7226ec397923b2b4a40644928907131a2efc4ab8349286e56bc4fb80bd02aa17f4040800b053924ae62587870f6e306c4528c610e7e39e45af8b1b15a6232c4818e85082a301c5ec83bb1fb2423c7f9872f143e28ec2e3876714f228cc94e8a630ac63fe43498fa71d124df2397ca311a7248ec3b3470197e2229434b936b0d624b7c6038701150a34e4a6947018fce231c4658e850fe210545ec90cb07763f64531856315a9187e143811318961e1c09487b71836) (q (ReplayFast.packedGroup 6 0x349433394ada866183aa46c131022620742b0948d295a2c12a53c8a9294d52b62c8868ca91b1584089881d0f9132f663094751979518e22a9383011d509e3488739279f06cc0c39482a6fb057c00a855300e949ee2c186949dc3005c7664277915256ba098c13104ee044c7708f1718d25614560816119cd145e78b881508a6145c9f48c909dc3044c77091f4a41349ec53c4ee184ee044c098845308aa5634770959ca32b15848ca95bb197d35162b08d449dc3044c13b813108a61154ac68853241231a2098c277022604c4474937d1dc23c5c08988e9102a2372773c34f07e63b9a9bec2770262044c22584492b1a23a4ace519595824822770c8e1100e31a2098c1130262239c3708277270e31a2098c277022604c4a3a941d0de247d49be8c6908b2115cac68853241132f67928bd8826309dc5f8811318d2201c0989387197a2372721c3ed115234e44dd928d079e1f4c7d44cbd84ee044c78b86f50d724df461688071896301c63a8c5718c22d7c58d8ad30f0e115c182830b17b232f44d489cb1402287c51d8f2517461edc60d8ee12832138471384d90fa62b042e38d970c5217dca43816f04760dcc67588f920723404164891c997b09dc08986f518ea34e494687d32b2d04c6089827718d2201c6308c5710a6465451d8cbd0dee1bc446b8f17282604c43de88530dee504c0328807081608a4568828328c504c6616885f10a61e1c3db8c1b09c2365c1178315054a4dac9e78130997b044c13b8c69197a09dc63a8c07189631a4429811318ae46547218a3b1352019442e880717e23184a469427174648247928bd908b2526e22b958ca84f30b439f87870f6e306c27094311b2e0bf4a13548d8506576465f8691263a56c2a13cbf1177e0d2420a8c6911522c6c569869726d637eca6994c7057e432c5318a79040202b44fb829d0bea54ca721c113100e09dc5f88f59082a2efc4e589a9228e0d245c2865f213e18d45ec80dd1c854656429880717e231d460383ed115234e46b689bb1a921a5c1419427232a1bdc46b8f17282604c45d1948195da2efa098c85d10a60194aec87b7081604c28cac691028a4654a4254278de23d6434884152b553e2e40a92ba9bcf105447042778226509c474937d04ee08543c38c291bce1b84ae68f8b182d515e3208df8a8ab0eb457c4de78226509c4748277042a1e1c9be8c291bce311aa28c0170032289aa13c2770f0e337610a8bbb19ba300aa11c7872ae9482e10a920aa80f520c00c8e56a7bb115c46e53b9a58218d29bec6f1255a56748fa881523a2537c32e922aa3a31bc40e081bd10aa1a528cac41523e92156adf957e84ef044c403827710a6215456091d1232a1b84356931383da1ce28cac113232a4ab43c388db0dea46fc8f452fb878212828f4c215002a0064a8651e388a62bd404851d184ee044c4038853255a08543c388db0dc225b43db945492db0854a134761a98a478a13bc27726fa044c403827711d24654a0993b90ec20a0c65f88db0dc225b43db8f29222323a48df4f29842a00544ce8f29222125b608988e9100e1ef49ee833d10d11d8608988e92772201c8ca94130d521ac4af493dd0f6e177456891951bfe23842248dfb25f509de0898807042a1e1c13b92ad0ec24c4c3db896d0506236c37b86e11922504ca2b496d900e1aa49b586af27ba0ce443447618226085413b876112da0a0c37b94130dc21bd440392ad00ca47443db91e9282608a420582830122501ca2893aca80f102c40394f511b9474610a8787284d25b64038ad08ec3044c9c38277822608543c388e72846501c3b04131812209dc03a815f01ae183c0cd866f0262031a13bc85f12da0a9413b47618f0e08543b094230226239c8e84d5f82aa357c1925463abe602444b6807528a3057c06b860f033619ac0fb496d854a25b2a11c7b726251d8608988e7042a1e1c98987b70ec2501e37894268ec3201c3b095caa7bb4e1c37a85e8a77301c403993aca70f201c46d42838ac60a0a9becea902254c4e10a94caa5f7005451452ad8de2236a8cac44b0dee2382883c0f7007d0bc651f8ed30fee3b94178883aa18f06840ee5067976a193c5b64fb397560ebc5b84fa78612083c12f4ec3915a41e472ac8ad20cd31ee17282e1051d15367d98c0087b317b429e4113822651bca2f83d90a9a313c5e18c7b20aa2e2263dc3d90f0e51bc089945f0a9a1eec3dc8c7b0cd6226ca559061213a03f437786f31c4a3cf26a2cae12b9531ee1ec811318e63194a2f8c0b26ce2f0a2a6c3d918f2044c6398c5b18ca517c3dd82610f7251bc3c386710e12226c44e863d072235145e194ab075e0e645c481ef009a47bc0a18141186203e4354854d147631ec9f88ff72a4a10ec8ca8f3c98f70e443ea873f16462b6c63d8a791466355c10c835913ee18542fb85f51b2e1da447d87f7239531ee56d8b6700ce11ac45a88b317ea0fa42028d7b08764fdc2b483df09320b5c8cf454d97861c246398c5b18f21f546328adb16ce1e1c3388a311a723b0c6ab8067042608845fa854d27e20f040f7866d009a050c0a080c10d52549463d86e31fda3cf421d92b298f71a44ae581671ca9153669c88b5116610142bc8d7a87b3044ca2f946f0f0e0f642a68fa718f6226a7d3c3d90a9a3e9c089945f0f721eeca3787871136227431e8fdf29da) (ReplayFast.packedGroup 6 0x8de3c78236a9e71824aac490b9126242a6b5c6511ad5426684c813ca69f1bc49a7534b88a24d2a9b7c7b126dd02361a4808c9ceb190c73a4e8d842a3a32854c215215136f610a8dbc9d3b085474e4e6f842a39ba30fc06f0c3d430e10a90c2a3c7207c8f1548d8dda5232648cc9119d950961a494249efb196c7be4dfb9bf64a22792c8951e4950de4549436a81b0714a794837842a20da6a5c3bb1a9535963738d64a6d318fc9b44ddf8cca377a995c65f265541f6448907c9b8308546e04e95842a3a5282ac21520a93bce12b8ef2a08f08548234db9842a36e2450c2151141227e10a889e9933085464c50058792401298bc099262d4fae45e940c9e7722f479d4a9d91b24faa25cc4b91539018e1748062a47f0f0491f55fb8d8e074438b55f78fea32aaaf7cc95177957a621287ff119d578e7258bfeabc302c46bc55df8b5e150aaeec86d1f7e17a2aecd1471ac23c1aadec5011a3939162fb8e44ab77207460155b98a8615148ba85b72b6f1c9c4724b6f96e6105c5b754d7869e0e74a6b55b1869e45ec792521d802a0064964950d00e2160c90e44e7989a310c62284e7189d56be4fb9126a0ff41fc89355ab803a543434a55978a1e2faaac7ca331a0155fe20a8f06a1f343e44854a27802a289aab0c39516215576a9d8c72aa8f0c3c12f554598e21fcc63c55338b221fbaa98c08f01260244a0343d98086024c1ec552fa266316aa3dc01728f554762bf85eaaa27156c355868c9e973d2c4595451a8162fd2a0fc01528a1502eaae8beea3a3474431a534d94f23dfa8e8c6331b022152811c395177d2156346934d0d2914de29b8c692816044c29b9023103a207cac6844b033a1fc46308c570e7e04c43dd8bf118de2d7c569878718ea22a43ea91d125121a44346816502b606ec2ad87c114c62154940807503f250746168bd9066e0d3c77183e9116a29e453d8e7f283e27da8e8c53718ae04c463a8bf12046044c40e881f2b1a1fc43dc8697177e1e1c0988c6f0faa22a44598c6114f228cc6ab8e7f033a1cfc1a4821923a21f544598a791cfe29ec630873f16be2b4ca0e8c2d259a507e17887690bee45f28e8c1130f0e56fc8e8810509ae51d43b4540b8a6e31a429b90230226207c40e958d180e318462b873f02621ee43dd8bf118de1e1c63a88a90faa4a341f68a7914e63ae451989b91aae1d54a89845911be507c47a50238a6e408c6344ce999d22c12811c53718ae04c46378c750faa2fc4089878711ca408c65f8691293605140de8bd923fe56342248c06a047239462b8c6f18ea1f545f888a918c21cfc34b8ce91166502c8118a7914f629cca4d8a33137251d46ab82f12a3a301ca95c44908965632a8ec8a907da544a8ffc34f11520fb4946841723fd526e72b913729362392a89cb1b15a651d45ec834f082e0f441e789f703fa20c425580bd2a653ae618d87f71d71544626485cb108154362d98566aa03300c1cf8bd48e4f025c39354f588ae2392a77c097003a15740b58694a9b31e1c90643d585360f52a6bc417231d53362bc95dea9972edc39f8bb8a98f025c04a8824a98b23ac6ff548d91d648e2a23d36700413f1640e8fc4a777533c986868ca6a307ac39a4eef818a3bbc34a85830d214b1622c8f2d27750f560a283d4a3d34cdca8c80909fb715845704e57a85a239229bc1310f72395c7ed86a91a4a540429b81b32989474632e94d8a04715845824fdb822604c43dc8e5711be236c7ed83130f7608543c3902323d2112c22c9510a0473f6c10a8787103a16b42db85b30fd21a3403290229fb70c4c8e895bf19ee4d4495d440f95720b6c2074f639cd205049318457257539a60db81c1028133a62ad8ce89caf523409887b902263d8c3f480651cae3494a628095037a20944724e579ec631ac0988f630fd20194a4687b90f7608540898787258a1fc441280951cae1a44a1994469caf1fa4032944b28d63c4c10a87870d2e1ac435788b30bda29e473f889b0c7a395c9288fdb1cd21da272bd5bf29b24b0c2768e56a58b04c447a8113258a112c47252c5826223d47b187e900ca52343dc87bb02261e1ca6386912866183c472865d2589531e35886af280e527e22488e49eef0e64a4f4f63a91a04c43dc87bb02263d8c47586a90d1a156c7bb941f8d521a349448d250f821f1c03294c5261a0594047840b044e084413d8ee29eef34947bb8f79837a23927bbc2150f0e5314032853511ca1fbc59e82e305ce3dda7b1c11302621eec3dc948d11ea3de43c392c51ec546ce19b84989ec73de410a878711ca207c8f4941f25121a448d9850502ca056c95b855b0f821f1c047807500ca52541408f630a79507e472881f23d24dac35783370bda482c31e8fdb078201340f181430932182417482db0a7a332c28251e98f0e47a2962c8f508962354a16848309124c6c6fc4f798f0e1974adf941f29b2565426b852d298e3d643f8881f257603ec08081050376506c34886952b420aa411386970f820cdc17583e9091a31ec1178f7914f24b146318c59170e2f6c1d18dc29ef3085473f876f1ef1531e22491d1257539a60268e68a91b04c4a4687e900ca025c3dc87bb042a044c3c394c5298e415c47285ad0b6e16cc34690238c0214f40269022a98f025ca6288f5042a2354a1684830912415c44d931b8c7a4c6c7ed54c58d52))))) (q (q (q (ReplayFast.packedGroup 6 0x4e04198950f00e93c869b586af0d0e0a8ca0188f49d9b3b34790948bacfa40bc880967929413c8676686f50dee522cb284ecd9e42564c766880d11b6239447388e9283200b4a3c9607913e31a2766cf212c0e3b32ac9d67d06de335422888212b263c22b03d67d0d5234943468ced02ce54fcb27965314bd3b36790960708823c8478888211d9259f4ac98eccac0f3c444108ec92cfa23d4b038ecdaca63b32790c6f50dee1b84b57880d1e424dc447488d72cd20c0c1f383df02c258447e596b38bd2219a8dccc59264a46e2b58c7a10f462e4ab57d6af2d62110437085ef0dee1fa4b4496312d0e59a42c9938107bd5ac622093e8ad5f1bd437b96530dc223d479088232d5b58c4a3856ab98962ed48548b9896df2dbc5b856a990aa159c967807125855a2637a86f72d115a9e0eb84729e433c849b856a591ca06f4967869509761deaadbc8212b6d5a8e1cb808ca8ff115ca2c42bd857a51fab50d2c92a7e59749b2569fa2ea161ab18c6f50dee0062818c3fd2c61008e1fe8023068e0e4c818508b8192422ab4eca331aad5a6e37a881d1a895a6600a801900795a5e48e82191c89587e8149696ac27587c9139612ad2f2f8c5e28b711756039c0ec968ca4df1c9c22d8b3d24dd0a96152832b06295a56073968cad27039c0ec9691882e5a32aeccbf3181231345ed8b8717825764617568fa2021f42b46c3791ac24edaaaad55517d5361e37a8d86ad17206c91e568989fe5942b43d64f09765942b42c56325915a0e40d87d0a9df1a54346818d29dd5a0622a9592a03f007c00b84ff1046407ab29c017289e208cb29567f90460244277877aacfb114c96b567b8b1217b2b3cc82109f21deab3bc9ab1c7559d604a9608ace7384400b4eb3914a3acc46356718b9a3d2ab37c68b0aae500ab36cc0908462f6ab35c5b50b721deab04d60907cd0c0e18383030ef959a6184830d0ef93c1e6188bc317ba3c1c5c4566782ce4b3ab32c2ab0fce1f2ab31cac50ac62c12764c1691d9233b27e5c0711f9559865fe8bcf20362ed2b2fc561103233f2b2ec5b30b5e397293dc4f909793b2693d8ec8acb7594459e8cf70ef95966346869102ce594425d8042996313e465856578032005cb155655976e0d1c5e84ef99df228aab29c77d04a6083cabd9370aca31e04913877aac9f16cc2d7877aac9b1df42db8780ac9716a439d564982ce0704007501d89c24072b23c7f11d9d591634886950c0e567e2d7853aa97752ec1ef83e705c2567ab21c1270e6941761a3905cac8322944658db71efd3b3e4528eceac7f0b9c1155285a50a01d2b1ec2dd2c220f92b1dcbe917d62fd45f7822317e536ee4528dba9c933924613563996fe2e0c1118b7ca97352e46005637834a11cab1acbdd2c6754145e95631868e0e4cb0754898882237aa31c09719ca1154a3194c6992f325ca44530197722f0c5e09301176d58be038806f0fdd334618887d096af2b2c5898b5719a158b65618b0b169e3342b15c043007e18eab14c22d2041589e199962584960a5a4edc9db07c934de1f48d36aafb1134abe5623820a4aeab10c423068e0e4c69c90e6ac3b08ac87456198c6618d4b0c84f12c39161e2a185410b0e17b2792cbff17a23c945cd561f966a0d0ab0ecd75259f1a549678690ac3711349594e3b872638eab0cc6330c6a12ecb0bcd750d2958563198d810d19584e1838296ac230ba42094ddd81fa3772741ce831191583e81888b6ac1b1584349560ba3c6005ca27946299eb1fbca998cf494c349d45304cef99de118a8dec79323793c2659a92bb1e124682b04d16d056d570644984e32b8101b61a3839300da56bab03c6f708aa237ab02c45528c5289e5139463283e478e8f1816919cd518e0b3956d28c5289e229944f08aa00645135463812a1bdca3185632941478e40f82b123c6158c3e8560388a6207c95756019196231c20a87f115e956be452834708460e4cad74e499c923092a82d50517b557fe45488ad18f152e6a5c8bfea1d30a6414a830304bd35c60ec8d709b9b0efc6e6406d80da43a2afec04f24c13c9e4358f2710c957e65428902a54711249514a4f802a006400b8a4eaa330e4c4e38367043241caa3ec58b0bd950c62fa84e31ccd4ef633681e50e6d3ed633685e71f694e1e47393868837106ca394ffb888e3fea8ddc04d23754e361e4938ca5330e9494c5191842a46427e2c1651f894ed695d93bca5cf4b9c11544dd911e1372598c8ab1661356e4498d5a9533027c54c419788ae065a98dc78d286108de44682369b13205c95692331b12236c37d8b3d0f0a2d6418587d1288a161499a52db91260de407580e92769457e45592da8467224c11950cda2be4332873c89121cd43e644990f889033f9424051bb8cd646ea79dcf3b28f901b601c806ca5331e8c94c4f49a1be3d2280ad31b19150f6601e83d89f8b3f14a8c4f0fa02a3c3a9decb3527794b9644792e4a5cf027497344dd8dae1372598c88f1661014645e80509ab713946ad4e79911a39e275cc7891d710bc63c482f0864f02841934e8789f63a1a8b0c43d22c151a60dd9468a14b08548525449842a5122a15c09528553726354868c9533009454c4197904637220c7c197031d33863e28ce0a39b1be48e64d678f16359aaf4c88d2bd124ae394892aa32b1bd48ca5559911e57e2a18c8932861) (ReplayFast.packedGroup 6 0x23a47ac86f10d1a1a4488081bd28663b3430787b30c7a524a77bc27f01122034378967d2b2633945ac84fd0c7618cc32f8e0b9aea4862702cc591782361e8548ba4968b0594967427f9c0a2d14044827f0de22084696863b0c663b5c31e944c9a5b13ecb548ef6968b09fc41188210fe238140448b450de21a4490e81bb1a5a18d431e8d871df2382c6374ef9982e398e3d08c5284ff02245a2827f1cc613f43bd4e638de2523cb2d8f589c0b02245a2827f0de259f4a458e0510423b24731936b1df23fe622a816722d93be6410885d19fe3be2731c6912cb2059cb294e058de23c425a2c6f11ad234947be80c5037613f427d8cff00865aa4a278f5884ff1e1c04486f104fe1a5ca258e0528d6398c3f887730c6618f45a24e6381121bc41d08f59255a23d42258b5909fa18043194e0581121bc43c38f110ee631a4508c6330bdf18f46fc427f8f7e0224378868d0d22440413f83a10bde20843b99535243917be37886911eb247140de844728662d6430784fd0cbe35d431d427f8de21a44346967d19da059ca9f962b002e20847884089811209fc35486e11a4a32fc9448f67037a13fc59e8e3e84ff022440b85ef04fe3d9c46d8dfb0906465427f8e3f0ef62cf418787b310a606f422c87cb2b420aa412c4483890614ce40b88db1ece4dac7ed83a111ea112c5ac44839ece205c65f8691074206f45ac427f8112205c2f786f50dee1ddc568827f21123bac87988170906158c27f8e3f167a0c2491988530f95120eb418ff9061648ca13fc6f50dee407c044881715a21ddc2f7827f09fe00742b185332cc509fea5e96508113120c13f85ef14221aa4692868d028a3b3446f92d711ca239c47587f11042512c8fa921d279e295c0b280890c7a547439a4089811238146fc8c6f1746398c60340898d52022425d85570f0217ac12787350cd23a3c63a8bf1180e47fc5ec4e8fa722227a508ce8f0c0e3a3c2f786af0d625064241827f285a2084411880d18d2501ca80844b1422543ca8684bb0f02093ca01550f90aa1a540b28089097a1de46a09402aa0331a447a88df08b2540444f545d8f4e304aa16d41904fe236ca1688e928ba524e6349471a096227aa2ec27f0906523c2f7945d28e1523e04b96a4a8bb2394a2e8457049e4dc42d7877ea8e309fc47284830bde1a540de8d9328bb3a6422d542d91ca50b4a264eff983631bc62b8eff18e951366349403a80637e2747d419090609fc2f78ecd11ca1fc44068d871d1e3812766c68d2c9e3b32747c5ef04fe120ca0c83a11d1e1fc44108d871d9a237c47a8e292806306c637940d8f3a315aa01d403113d0226044808ea80756d43d094eca42f31c43cd8c5885d70cdc24c827505d53b3634881bd2cb53a3e34688e5238a112cb278b58968b37e460d8c4b18de59c463a44838f0e09fc241880d0f66236c474945c857b006c20582bc94bf025c0de8459259e1a5400f84bb1c81120e24186a91d1d120e3df878704fe17bc34686912202120ca35944b1d9a297c47591c510421dd490e8c691bf24834a848b45190d47d6a359216a38b1a4434688e5037a116c12791c516b13b3634881450f0e025496b9433082a112422b802d0c1e32c431e86692799120e13f868d22021a443df87870bde50641d08a5f11ea361c3f888e51cae112c2418489272650cc3078b590cde16bc09c82810f09361ea25946b1bf2306c6258c6f18ea2fc45df85cd07e63d3252fc7bf1b0e237c0de801514bd0e8641192d711b6112447a427f84fe203437094190dee1bd476693711d3247d49b586af065e17a44698f2710ce235c16e831504ae0e8460d8c570f4a2e8a1d0d6b1113e2e6c1d08bd0a3eb09fc37b86f5101a3b349b890890dc23a642f790f3ad123fa400e96870ef61df46408693096e095c307816b27260f0c33781870271422647492309e1f35b469c8f0f289a3162766cecd18d13e96032832122fe05aa766c7870dc225b274cc823247934f662b8c7517462fc45ec9561177d09fe13f86e128321bdc37a96892ca258c467f877d049a31a4508ce051bf1228e74c8be684ff1ae4370878704fe1a5c2f7946b2832512c6fc8c1b185a312c63790f318e909fe37a86f7203e5ab42f788230f0e1b84a0c86f50dee407c3df8ed509fe12ec00e869302d628440378187057609fc2249089005a51e44514cb19a7226ec6588cb7294e2f7a658cbf328e6302213fc8dd04fe23d22f7c5ef102e478c3bb8d451ece11545ac47778dea1bdc5ac45ef8bde1ddc76691f508821ecc3c3945c90bb32c400c47779d9a17bc37a86f7203e21749b586850eee51c442fc45327d11dde406940d2c6234f4151832f10a60c5403287770979217637b86f5203e17bc42e94711e460244474816924ea276c7e5856690bb17bc766880d281a58c469e885f10a621747d2868b0976523c1f34fa580ca12f434985930eee05847d280748bdf3b342f787e900c917be76687bf0bde59f4a0186a91a4a1a34676816714bf54fc52f901f049220848e254038bde500c78888211d924b3c0b3901f14bd500e2f7967d19625a0400c5385ac62297a196c407065a12622f7c6f51d9a1efc2f7949300ca2ad476a96308bdf1bdc37a901f2d5a3b343df86f5104609342f784ff0f0917be3708453270a3c8476687bf104617bc76a84bb0d2605843f488f50b26)) (q (ReplayFast.packedGroup 6 0x207ca4f93a4944f0c7c46991e32d365814ac6431f822e234c18f9387022e0c7c46986a9197e1a342ad85eb1a4a289c0d987350c7a02249954a27811231fc08b831f0d521a346928a27286617bca314a2781120c7ca2088d30d5232fc8f18a27199a562c725431f863e293c044813111a6201c08b8af11eb237ec79385011c16070468e4f27900e32fc2b086b126d64d3c56085a91bb5382e4698117100e3d646fd808923a2197c280922b1a3a115c7054f1da5121a34348855b02b62b0498e4af1a83250b4a0c8089182a314456cc7a11bf1293e469811713cf201c4b6d6652b95132e7ac88db089623d218fc31f022e234c04484cb13ce47444b6881d24561804511d2890d2214040dd8d1c92db279c04484cb022e47444b6831f11a63d64225922b0c0232fa4f3d4192852022426589e70fe230546228c5f17d6318c77c87a70b9a22a456c8f4c93cf506404481171cae50a44f345f19c8a283a281c11711a6022465f856129de1abc28185f129b5279e5dc8fd517a525b6265811711a6022447a8a23103a293c4b688df1bf60704916496d8112045c18f88f511a6288c40e89e729ee25b2527c089022e0c7c47a88d3144620744f38015002e2da400c94471339279e60a8c45199a192c78e89e6944723d408b88da93cf407c5e944cb91a60c7c04489e729ee132c40e960525760064ade896c93cf234c04484cb103a581466644cb822e3c4218fc11711a6207ca4f88d3022e207c9d24117863e1b8437a8089149e3c5c08b8c6f02623c9a08bca4f18361b8462585cd011231843c988d31e2e478c5f886f1185a1384176831f18ea2d7c58d8ad308ce5064a0e86b90996045c5df44cb93c627844f38d391a22446c51191190c521fd4578871a822f22a41a48abd0b9a330c35286a30f26138428a8519099629e45398a7d1a86446c51286290fea045a265cfff00ce24843ea89d709952af63a29430949f234c18f86f10dc2506404486f70dea2af4403813122163c9c5278ccd0f2e404aa6fc7d30f992af637886e128322af4a14d4f71bf14866a8f83d2822f1c6c0d0811722792af63708089182a311474e8c5e863f234c37a86e1063e201c0448abd1e2e145c63a86f10d7204c46308bf1283a48645df538586021f2a90cc3491152306c61684e116be2c6c569941918ae1cfc3c68e6719e61f4c90c948719d648ea90cc7d31582521c0b78ceb0eae0884b4b50639802318c5f591ff17a52af637080890de22af26edc7cd05ae219a55ed419285a2af2679d50b0f96418c1808866957b153444f4a998e024f0c5b48de913390c7e37886e128320224a0e86b911a6376c5698b1b16be306c78b8c4b18c230b46038c6f05da478c27087930b9a2fc4679851911ea31d49548abd04c22f641a78c07082e31d45af8ad3177e330ca3c86a30d4a0c7c6678a99122e5a340738046863f3ffc8f3831e99e717343c984e113c2279c6818d112236288c71384d90c521fd438d887d0bee06840ec876d19e63c326edc6f10dc2506404488d30dea1bdc47a92191bb62fdc5278ead25522f2290ccccd203e4aa45e948d398d250a490c88d30d521a3469294df11c64e14a808813243a112c4ac550191d6236a8b4c66922d14e1647188eb088205a40b388e12a7e4e12a6fd42911a64864044948929be18f462e8c9518cd53de3c88797183152264759488a433486463454df91a61aa43468d250112518ca1994c9a98e3de2a31c6a9289f4404307412b99aa11442d98b19244e0e1c943838f078e04aca26c6690c1d50a6a148c68a25b2efca42912d1f9950a6a2788d3011250a4a2691d10c7a4cac47188e911be5674225922aa89b50a4a26944f26d6234c0448441080e52b4995863d0c663604a6483dea8535134a2788d3011250a430091d0a8535134a27936b11a60224a31949328523f9aa49c4512925518e47a8f1128c6237c22892a119ee537c2d9863b0cbe585aa5ec391113d52c65fb83a9175d52b62208958a4ff05a476495ab0d2a169c43382d705c249faa49c36f19aa45b440a881302ce3c22a26c8d30112513cb0a863d2899522e5e08c4d185e37a4604544f81125064a26cc5d285b37e4a01c78b27cb1e5c6095385902653da995cc7f1bf14b5e40a845311c94ab619796b291a731a4469808902621b8437b86f524323c9c52f52198112486462e8bbb2082300a90ccc5118262ffc5db879723eb0ea49064f27902a23a419a8f26a38b1bd403a87ed02c2219c431869311ae159c1f383012c6143ce19c829905ce219a817c017055a513c1ef501f9d5a30027f3cc87113d3be65dc83f318c53bde24e952709413b3622b8dcc9a5b005c9c248d3811231fc37886e111a5297eb1894b084ff4e041f04089811209fc6c48d2d11d2465447386f11ece297c6fd88171a8a1a5c358936b0d5e2b042f487cb2196511416b962b16b2219c22c81c1036e1e1c3d983c30c6a4cac31e8fe71bf2315c63a8ba317e2555c5df4d45a32a3d9c6fd88170d1a1a44766855b037a214c8f48b589a5b09fc04486f11ece297c6fd902f09061aa46b48d250cb60704a564a5f902e1bc4b3e8d4519ca2d6213fc0890de209fc4068f591a5a0254a4787b314bd34b60448ef704fe203477c86af255a23a469686f1013213f4adb93e52d4134b67ac8b3d0de234b43c24ef984fe3bdc044880d255a) (ReplayFast.packedGroup 6 0xa8c08b868d0d220e8452f82b9256e01c42a9816b25864f3c0de88df11ca117c47a8cff1df3183c757c63d0cd6285a67fc605225e2bc411682110eea1de429d4af187823f2252fccb314be01d49b2815b0031297e0388557011e05aa249c01907b10a8e63481170112297c9b586af0c02181c7888ff919fe0a8c228938311be23d49c084931a2e20941538cb28547022408b8a5f0d5e18043038f1126d63fe467f8c7f0546586446942a38112045c52f86af0c02181c788936b1ff233fc57882a3104933fe41085ed144d2bc62db85ad15e122ee34481672942005c6eb42a394be1a5c35886af18fe4dac15184531e26512c3f48c6b19fe29e47b888ba99ff28cc90694ed190e1d5c109902694bf045c346869119da059c78885b31632297c897860f0c7a4cacb3e8ee094bf045c34881671e221a342d9922716324adc044866b0c1e289c63f92a12a924472513d67d19fe005cb4c853c8a5331c45de83f317dd0cae77c8bea822f31a437b86f514be045c4118c7f1e2602243f486f70dea489c46c86f106561a5c35785ed0a5212fc2ff80652d3e217ca359035265514a663f932b0c7a2c747bb920d07220e1a195c1171046022437b86f106564cac58e80d50a060c840af80c523764462195c117104631fc04487e911b21bdc37a86f10656133c269832100ca0244294932b200618f458e806f2d3e0134b144529a05e4e04906945b250e321a195c117104631fc37b86f5244e23643788df90c7a2c7458a860f2a9231fc7574117822e1fa437a86af0bda1a1c9b586970dee1bc40448a27002a217ca358529097e53cc2ff8065232a3fec58e9411162a0cac8e991d086570cac126804d052e0a4c1c8821317da414c6354ffb9ff648f47904529a45a14a4995522d8c7a2c7406a8f7723a703d406345298a523fee22b8257297a0e1a513c6f70dea34b408b87e90dea1abc2f686970de20224513946b1ff612fc26785ff00ca024470791959e2631fc9959261206b2c74a08804d18ce499c7024ffb8c02465422b88dd11ea474c9959411162a3fec854824b206948ae3208b98a3a75164aad83bd1fe946567bb8b1d265614a62948f209eef4654a088b1523a201342a287871eee48328e8d0491932319a8cacf21009a482c2a24f21a092227a513c4531e42237208bc6f70dea045c52f4579897640222b9c5790ae61c52294c7b52479045e08b86f70de20224513852929e60c840af80c5223246ec88d84572855446e58e8a16a233319c819889f19325042819c3912096412422483888a53289c00e801b0de202242818b1d0a524caa80fc089071e3b645b0831f256e1a4a294ca1708ae516412b9139092a1df4294860e942f285c6fc4a27822e085437b86f50de2022451384cf0c063e940488e0f18fe5a7c44d8b1d28222c540268da9a15240ccb554a278de236a458e8ff5144e115ca2c932a944f1bc46d48b1d022e289c99586f70dea02247bc856709761dec76a8fff8f0e42927bccc810c1e382c793c0911456094c77fc5290ef9382e27784bc944f01c480186930aae0244513932a9b53045c37a86f1011219ac3078c81256e36a422b954904ae092c12880410f7612ec29d4da9a56e19ac6d48567097614ec29e8787009a42926d4d2b70cd6155c0488cf304a61df43c387b5214933ce8048af18a7614f402687ba944f094c905877c942f4b4ca1e889e863f1eec027853e822f1bdc37a8a5f063e114c08b93810927285c942411788a6045c63f86f10112134c24986930aae0f9c15680910a06234e58e8df88a070354335860e8927114c18f807325ce022426988dd022e31fc3f486f70dea1bc43458169092612f4048955f2ae9124e269859300e2149495c85230c1e036c9959411162a42a428183df091a124cb0d8b9e8a070c241808293173d124e246849324c50c7e22988f511b9045e22986f70dea022446e88f5063e140c2b39381022d140e47a807325ce55cc04881691b52276c1848f2f284659a218fc4cf09de1e1425e83092cdd045e93a902f0121022604488d30a06201c08b91d281130c7c46981170a0631d44038a2717e2022429b8c5715e2025c78e86970d624dac3578bbf29a62b042f48a7910c6219c4cf88e90672301c660caed17452bc618f88d3022e140c4038a27011214dc57886b126d61abc5609195255a5632578c31f11a6045c2818c75100e289c5f880890a6e32fc348958d028a33cc4728bbf0fa61054a534a238892207c4704503822e140c4698a272a261aa465f85eb1a4a33040d987350c7a0254a1388eb063e02245118c2d283a31d460d8c6118de1e4c5f88c5715e21f543f89487147e4c6a660c50311a61aa465f831f2b1a207c578c31f11a6140c3548cbf022e526c5ec8c751a4a05146378a2717e2315c3ea88db23fe23ac60345038a06067418f8c1b18de312c2e6808918c21e4c5138bf116be2c6c569811718ae1cfc578869726d60afc63a88a90faa499c77f88b31e96131c5398a7d0fe21fd43fb89b9144a132c72b8cab28322f644c38ccf0e3a0d3c41883f702e20f4a578c089063e318462b873f0a06025c60d8c6f18961e4c08b88d3144630b457887f119821f5463a4af1822e3de43484503863e31bc5138bf1022e234c62b8af1103a158428186951eb231d40a28bbf082a1f54a534af1863e045c469958d149f))) (q (q (ReplayFast.packedGroup 6 0x133c08b86f10dea1bdc1ec86070c06120c28f8b1d026a207c15282890f76013cb4f451f822e030425f8089099e0f64241860d0c0631fc37b86f50de2134c28f969f007a013400b938b103e1f2c3e987ef05ce132ca9682512149147e26984cf00ca1eec3f782e700de53ac95d91ba85031bdc37a8281002d132e6378bbf17e2315c63a8c6121923c02241cc7f0dea1bc48f1960b1e2e375c6fc43d98dee1bd440b8a2b0eee2b1428f8e0e825731646cc8c628183045c060812b0a661abc9b5808907b218043058483003a285c29b84cb103a17b400a853b25e61412265c117274a23947ed844b0029120e08b80c1025614cc63f860107b21abc9b586970112120c29b885d0bda14ec2a284d7144e5654a0d8635002e0aa408280fb099651d402787f1292a226c1178a7518ae31d463094d31d82365a53ad20d287a419a513c12b0c02045c06085330d5e0f642418537011221742f6853b09ae151463f936b0d2e50742828dfb2d0a29ac46f87f111ea226c58e804d1e5a42942494a17ad36581400a489b98fe37e462b8c7518c2534c39f920890bb025c2b092c8892734f46374483822e0224b4d960b2c0a124a1ecca4f022d0e861e28290863f02548f1816a825703043488117149e04ac0b28adc825702240608691074244bc307865d0c7a045c527868d256e156c9448cbf0256120c29b941d18fe141429f831f007a005c0ad81bd00ea239411382a90fe208441178df918de2efc5f88c5718ea31843ea8ee51d82019a095c0c10d220e84897860f0c7a045c5279289197e059c788960b2b1a205c095802087430224348868d256e045c2ad9289197e19ac281860f07b20364b0592c3090618d429b85050a75030637a80c10d5e17b4378811701120e843358ad1102e207cb188cf2874303043788117163a04d4140c81f15a10626a3c8c87177d04d637b86f51e2e26746dc90368183030409a86f70dea1bc408b808903122c741408f17057b26749da889e8503022408b86f1026a03040c486f70dea207c14082bd0036007480483a108ae4aa424088f5063e407ca3e91e08903092c9548ed911e90e8608b881f0de22c7408580c7028a1a2ca8587d10fa60a6c50b8bbf17e231d4033916f28490af6152900305121a4c3dd804f256e15e429f42a580e201bc58287ef0ac629d2144d0030d26158c2ad809100ea089c122952c8503045c40f86f1011204d40608189163a31fca0e86f70dea03243028c810ac6156c95b85790a7a14ec18f8289050254b424a8091280a035c03a9467054a1f4c20a802d089257649e694791a72023445182b9ac3e2f7a0c4c66b0c1e32042b192b719e5036ea1e8ea116d903060448117102e1ddc15c81350dee1bd43788189057a1a2c2ad83450c1e032406d80d7018201d4a3387d328fe446c5df8bf118ea2f64b518b8481b7036c562806f19ea4cda1a2c6051e4e031c085913904ae3bfa15ecc810fa2183c18496690f6a2c8215cc5631c15062633585030c1e3de406c85630ab62b1403a938b266e0b9c96c41358dee1bd4378811723c6582c78b9631166a00546eb8043004238fc095c11723c6325466641178112045c35486e10cce349434687e90256134c58c8e7300ca025c04c85db0b5e1ccc39a854311d6061c0f88075009a0d1409a82bd02d504d66338cd52782314c64c8c688257045c37086a90d1a0224a258d250cce183c0648189225e04aca359433258602540f2948d299206f439a88e50bc2543400f84ef057240a409a8bbf18ea525ca3c91c2857355241c48775026e150209acc87241a1e1c3c08541009a0962095c089022e1aa437086670d1a183c692912f02ce04d4a448c7f02560974634412ba13e04aa12ecc87241904d63708d2502ce022433386a90c1e44bc346967d10ba09742b385db09e61cd409a853c84bb1b84b3e85530bc2289c5ac411798d209743038116854714843c04117854651ac044825d2896085425f81170d1a39cc82b8c6b057231fc240889b28ca228c58a864107e62f8a15cc1170d1a097473985af16321fa4032877a84bb31a415c82a3022e022412e8c7f0a6e0e8495b8689196617bc29d4cb38b5e12ec96743a184ba0ae435882a3022e022434a88550742059406186010c6a4cac58e9411162a46ec6d443a18546045c34a825d29924b2212ec2b90d5e045c0448efb04ba1a5495b860107420074ad585671cae3abcb2243a18572180408b825d0d2a4adc0448efb07420a8c3578cb3003e159c04b96452d423aba659c2b90c02045c12e8695256e022477d83a105461abc3588cb326ca501c2778fef0a761ed467f92c5009d097604481171df60e8412e8165002a208472b8b651d5f1ed467f425d81120ae43448e0b0c021ac415192c3022e3bec35792c904ba0f640d988df08be23d467f8af1223533fe79091d128210ae663481170d220a8c15c8c7f299250cc2f7860e8573022408b86910d1a0a8c1d082b900e601bc67f885d290605aca8685af2c9e006c72b87850f6a096267fc1170d220a8c15c806f258601cc044868d256e025c0de81b30ace237c47284ef11ea33fc714838f1e5a013c3ba853e99ff1a4403792c30d1a4adc77c8605225e14ec5788ffe8573045c34883a10d1a0ae40b2937c8573022408b869107421a341518a5f003e0ae48cf85670c1e597475742b98112) (ReplayFast.packedGroup 6 0x238c08586b1090653d4083801d1dde4b3ca198503822e05ae28180890cba586208bc1f50cd6045a083c089004204c440a810b012a010424192c90d6205ac659877b29ea238c2958493020e3474281cb1d0a6d124e335894e8907008402092d68217010401088e3102a025404c808902621a3434888e5060a00b422b845326de50cc307866b078a042c241926f02d614e400e8aad10cd042ea3c8d5c80830104303810a868b48aca2442bb849a019602682928083008437a86f70082005440a911100421bd437b8041002a0224085832102be019406290bb1902205437891830c060aec58e81330a6d04c63d881308577134c03a832f154204f48dd85350a4214c41c883c32272219c3e981f305434de490641f3977e2fc462b8c0718c242bc5d1410b80421bd437b8041002a205488880210dea1bdc020801503e64dac197801d10be1a1c34b88150de21ae404486010c16031c1508b1d0216115c15d81312012150429d804f0b7a092c2498391113e312c5df8bf1198631d215dc2571be10a8602081f30d0e182c06380dd0c021bd437b8015003a217c0108697102a1bc435c808901ea4f1c15d8eeb0542539ca0842bb826240242a0804d1e1e0b744d48bf1180e32f45d142a1a78e405c77584d71e1e28043148f21185907ce01086f50dee010400a881522221bd402086f7002a019404485030042205400e801b0de207cc22b813316c21254349860f0ace0d1403985e30262402415d853f0182013a099c457026507ce37a80410dee005403280890a061bc49e3902903e608a66258bbf17e231d46168c0717b22e14a3c969283e71bc402080890a06132a032c01d004202240b4927508a60f842b385e30b0a56047e540418dee1bd4a5a80890082133c01086f1102a024403286970d624dac3438609065e0a84128855704524224474844903e604c443287d309022efc5f88c5718ea2f645d18ee718c112069bc90a48453460c2408b1d078a226c78789a91d1e2fc46168c0704522f6244dc32f0f6e091411382908aaf114c9bd425188ae094418a40658042205488880410112133c04886f100ca3fd458e85330a6f3a3c634453388ae09441c742a5854a31a2032c0410642022426780910042205437b86f100ca53cc7d290031c1e061c24085230a570b7463444818cd63fb4061c13d154201341e14065811219ac01088150dee1bd43788453205e058415696110826460ca5d8065065e09441228867078614c493140418dee1bd46968021102a4444044802100821a1406181310de21ac437b8c6901860b7424085231fea5012240c4810995148e1df804d2c4d120633591831fda182c08bd1bb078604f2020c021102a44440108089063e04c408b8041090231a2114d4d717090106010840b102a1bc4044845711ba01047fa8133a80a04ca020c66b0c1e320406c95490af20944020824b0a7608a42ab8857260601d2240c02102621bc4044848109972c7474744938522027418a4483866601bc8bf88670a7258741228296890319ac3078c810af2150402682dc863f37c43d882532cfd045e634802101121bd437b81170c1e0c7c09886f10cd63fd422988150902276c8b683e71f960ab404e8309238a0e3c29c83c521d20a92240c6f10112045c307866b1fea114c37b86f509024a1c09944818112008437a86f7022e183c18f8453102a120404882ad297609141524481811219ac1e2868b004204c440a801f097a148c29582a521e6587218fc8151e4e405c25d80c2822f045c897900f13b5045e22980d9022e45cc4ed41178042022434580c318d21bc422986f70dea045c94382dda6f2516a152d3792ae90a26b2a91b8822f321c62e8dc318a5030e7058df104a60242060c33329c5008608b80c10dc21aa4346855b0112349465f86670042057c64880c302ca183ca4184bf103e120447287d3089200b422b8289099651e412ecc7f241904d67928be88043045c06086e11a4a02243548cbf251204d4333825d097e0084b0293bb011e4ba40d981bb05523d9c39a873718fe14cc29888eb0c1a2a84a2d9495048e50fa010c99d25762cd4a0f958d002e34bc01e8021008629b471f8ccd09061924854903714324d9c152425d822e03043708d2501121aa465f9289026a199c307912f05ba5814a4681bd03763d9c6978c7f0a6e14142a0804d026e0e2412e849285bb2674a0f958d002e4ed464c8020854b37f45b44135812a207c152831e8183030408b813505ba181c5278cbf29fa1a42240cfc528ce568216ec1350112030426981170de21bd437b85ed002a478c40f86030c1a2c1434580c705ba226c07a84810f7657f244dc4bf0a6631fc30184d30bda042c44d94112025226e25f853318fe37e458a92510e7e24cc930804d113524ce0328e890fa633ac53d920d07322f6c0338bc491a7013493042dd85121ddc3f782e305ba0c5412682571137124c824889f241a50443cd885d8f462e823bbc0652cd21f2a144cb3d2cb624cc3c241358112030426784bf022e04d41448c7f0eee181c3018a4f0d222174b0292e9036606ec29988df0c6a23d44698f2d15e2429242ed58d2576005c31a8dd709051ddeb4d885c8a6731bc62b8c750faa132a28fd51b2b41120e63f8df914c50a2604484d3099e045c2998f67102e32fc974965b126628aa09ac0890182)) (q (ReplayFast.packedGroup 6 0x238c8f18095013257cc6438603045247a446d88e500de057c0c38857061e0244adc952d045a0a1480a889e8217025404c965b1ecd041e02091e3012a00c43489433028a4a24010880729ea238c04c80892be6045c46d860f1a8a19748f488e5283a1f4c20a802d2bb2529ca3c82b88063010437886f50dee00c40838f172c62005400b8dd7021504b619d8864821700840838807133a00848858fd52341041e01088e9254500c60208021020e00c49b586850c3d041e37b86f50de20e0a018c021020e102c04486f102620104af9880702164aa4814812d0062036446e8415061600b497687d128f21a2c0cd81c902662fc463a8c071c86272c9db4133913e50446e19250806300840208807011257cc098810b025a4aa4083840b0062133c37b86f1163a07dc1e2816507b20244a0987d302663c7c19982450a620a5a099ce8f03e504b65608075065e2192085c021020e102c0448031099e1bdc37a80412be6201c3068229021607dc0b2819b01221a2c9c587d08217008402080892be608a4018860d0c06041c20584cf0dee1bd43788131100e042c5df8bf118ae31d46038349025a504c8f487770122066c5a0941d0392037407a94792d222f62096c7d310ae4a3453c899f15da2e8cb4588d28217008402080892be608a40378807021600c430688d7020e102c37881310266006c0af8165018e08ac096812f01ea0a646439471241a50443d183448267022426780210dee1bd440383d901224e2c1c08251090100c637b86f5011200840988041100e041c09986b126d60a043428ac114d6187c3e68f17166a5a6401882d705263ca2099c6f70dea1bc4099838395323c5a18fcde916d10ae615c8be68267008404480412be604cc114cac11aed04ce37b8041022e07dc0108089020e102c378816502120c7c0999029070651d41144383963a14da0b2c15f223d045e01080890cd6183c06c8ac128ce4eb2085c8592709041e37b86f50de20084020851723c6582c50b96311e12375c6954069946a1884517404180820224010813100d2134c083810b0c0e1a32085c8e9163239cc2ee8e0110c60cec3f64107811201a426984cf0082008408394f3022e203458c881510261a3434a8855279e1ac4a41852b02164f2ca9882a502ca091c1c742a5809a2a8208bc107011201a42698021008204c415286970d62045c0b294f511ca10549e58552822f01a415285ff0d62041ca79808909a6133c0208021026223949e581f5022e115c1c194070a4214c402685bb0a561a249b996a1070a2d0208bc7272d52045a152c069020e0084a358089008204c434686911ce6051482b82a5163a540c20a85030a6a36cc29b453590be312a281d48b18e90a96044804100d21a3473980210bba026404b85af026219ac2a1804d16ca14aa083c08900d2133c0208021020e2c6440a88130d2a3b24ab24107811201a42698021008204c466a81070d624dac30485390a0633540108089054a114c95d905727260434b1e927e854b33549c18f590219041e0208cd5011201a401081310d1a39cc2d7964f0bba415ca3a8107163a540c20a8e8f18962efc63a8c2d180e2e145ec94790a69041e3358543009a31a464382a080d301040108107054a01a4474889b102622ec35886af2472501a45dc02110261a444ac81bd2439226e010885191d2236a085cb45280d01a608580690d5e1ac4152810700820084044816510a223944068813280e226c32e921091372c7463485378a6e227a428c2a500d21a5c08581650d5e1ac4083802100820224098841508b2154ea039057163a120c44f947102d614de2a685572641120e6258bbf17e231d46038b8529a6479c8a3416b849e4dca0b2c04102d5042e044866b00d21abc35882a5020e010401081310216427c0b2940708b2239446f880d109e234c29541658bba151429d804d09e614aa085c0890cd601a435786b1054a041c02080210262042c40688130a56501c249804d0a8a213c46f92c1036e182c550410b81120a940838041004204c4085948f0a56124c0b281bd04eb32cc34a416580822392085c45b11c901a615280210816041c020808902621a34348810b225e183c32e8b61090614dc409921d02ca06f446f838f0712211442883c7048e09d40348a5e8a6f120c02086910112008409882a50d1a042c897860f0cba2d8431e814528d6041c472841508b200b49b7953f0a6e520c2ee85530b5e01d429f804f0672219c3e98cb1139650bc2ab8c4b18ea217e6039497225a2e122abce4b1b722df229bc07100de45fc2b385dd0b5e219c29f930f067e09e41c5448381120104348802102620a94346810b225e183c31e8536821719ac307810b01b250cc96181bd0c6a237c472884f101a4b1a152c041004252b4010804109064daca4982a502d5120e08380410d1a1a446768167090616cc7704483811200840988041020e120c31e82a519aa14da29ac1d9068e5a52152c04101120084098866b0a6a0a940b384550a721a5446f8cb3109e14ea29acec902d2042c34a42a5808200840448131020e19ac241936b292614d42ab85dd0a8a14ec02684f30549155e00c958d002e4b3ca0d88ba8a73115447245359fce31a2241c68d0d2233b40b3953f0216005c2b380432d32178c7f8410b8bba567a083c0210082022404c8095102a) (q (ReplayFast.packedGroup 6 0x18ea444c4f51daa222273ac80f11d239f475485b129c24e5467d4e6589e6405a72bcbdf17d23a545c74e438f660962704cc751d6631da56ecc4318b241a456e4dfb91d648c21d0c6f90df613d401982bc80cb01941d0434185ae0d026f8ca751a5e1b9c35a810523d936fe47386e711c134c6698907c966b19b40268b3482ff3b146858eb480230864003801106ca05fc6df4ddb915a22bc6eccc0b00422fea0b5c45708b205ac15e4dd79bee1f426d9c9d114e536a6026909d01fa39dc0dc92b09b4303ec6874d778f4235c63258df89ac71bec37c82bc9a9b00dc01c926915dd351646382ff119534f61e08d4c9a5b173434d8f4a9a5717cc87c4d23857a1bac9524d1d97ba2f2c79f8ab099ff116415e4cf397f6453c5cb4135935627dc39f8134919f1c9c46e85b911bd2336467886f1199336e3ea8f688e3b0764326871c99a31afc4814ccd882a34ca2d0cda50ffa16843b74cc3843242c45074cbf842a0ea489346f585ae0a4a00bd58d002a1bd400b958c96d3435489e8716966b179c3db854294d30cf43db8f50857b563400a82bc934724bc4d14a19911e3ad43679084876f108c1c98347144d010e06c81eb027500f62f08ff0802b563400a801794d2483200ac015197e2da200ac63d002e006400a804325760edc50c86370c7a006400b8015007a4aec9e18dd70c9237f481b43b7872218f400b8019002a010c01e92bb076e40dc0a0863703de375a534ca69199a56343c5941e94d3005459a80170032010c6ec46f59bf21e1c1c88019002e005401e8b3514d2333464a87990dea348c50c4a698722006400b80152576330c50c899d073234d45344cc3a08e267265fc3a9133932f6948867a92d325a44634cb3a95e31d2550c709185e2e1c3218aa0996319846b14ca98d663d7a07bc0fb01ee59cc01f4c918c62070cb284c8da6aa40e2643cda121de03ec9ec41f18e661cec0c981f0990316dc2a14a61850629825accb4700422d9a485d27912152d1665390bc96833ef49a646b780de1ada590c2550ef92c6685b8805266a1f2256ecbff16fa35c4a5f4ac9a6ea4aea550cb8718122a845ed4ac5984630bc34d8c20954331e4a078e751b062a1c4d58d4315412ab654389ab20f92a867328cda948743948028a4295332f342118bfa86070c0c7044a758dce1cca536d16d25560f82533c191036607d2531cd83084659dc5434a5fa6b230145de8e3b17ad293e07388970c86481a3ecc7d70fb128ae10f879f0faa3ef226fc4db09be32b2514d09d07160e2437486e51679289e1fe907e942f37dc668488b83861bfa29fc297052a0cdc11542eb809a0f044a7833d111648fc59a81e30a7e0b9c16c82e505d619ac734453f809a0cf41e0888b247e092411544cd899a0064275853e8217042c613447f8782013423f82968dff1bfc010870493cf07a47d7496189d614f2089c021022525661989624929f093419882968a7f175429f493398b231c47468c74921b392461848bb803a043244dcf45049e49b242fc5ad0b721cea42ec33f06020c141ef45218c6a03ec29048559356449a428cbc500ce2ea2046cbf1011a2efa0d0c1a303420de23bbcfa316b10e761ce8b848e031f9c7b788648def0b8c174849e8deb0064a3d46f182aa35e2370c81f29e91b1e0cf817112c11a2e9c88e5e8d0b114446f46218f36372a303c1e325f5180e40a93dc8bff12ec27f4553a3fa32a229cc249236914d607d91aa8a5752f41c44521802a595a28bc15503fa0f4a281cead17b5132e472890d11bd0d163fb83448907083c12c447fa47e082c12f43d997960e645d8438597ae0e645de4383901a21421c0cc451c96310a1a2c23d1dc90c7e23f8bd085730a04637885d18a90a067f59141174509460fb8c6f18aa1e8460c41f783ee503460d422d8f16372a114cbe7179e105c5fe41f78f3651720f9c78b18a5059636391b682670e7c646412d806e3c32085ce4b1849041e24d84a127020ba40c88410820331143cb8c10818b37e4061d403244a3052044cc09073e2f6a020c34f112e399a019c7b5006500c61d4889e8043022401080310dc2239cae640318042010440380890262042c358936b158200c4474812c8063042c9b580210082201c3588ac1219629ac34b80c5006202240838133011e030c0b2865d020218d2061c8e5082a06dc22c92cb0186120a0b2c8e5036e116496584cb018719ac06a80c2826701040448021026200c4062810b100e4dac3588ac10266432c535958d002a58ac54c41338bba15846ed411785ae1f32085c041197e03140188021100e3c7453380170d220514044813126e22b74944899d021623a488588e1082a11045148a1324b61f4ca53410b808232fc06280310042201c78e899d25762b749448017008634749e18701063e5632083c9e7004103160448021008257cc06286b10451031602091e3012a00c434881452512008440394f5011204c4085947511c602648148107097e04cc64381170cba18cc7ac86350a3a10541878305005a0374062886701221f4ca96906304260594a538bc517d20de44d3936c82cb31645f98c0917b61cfc3c583eb159104ce0188691028a01049448021100e53d447191e3012a026404495f3177e2fc463a8c0717b2105ca5387d323d1045e0448107004200c434880412512201ca7a81310216) (ReplayFast.packedGroup 6 0x23ac5d38207171e407c5b581ef205e101c9c084091e5a4e5c1c380f50bae05b45cf94cf2a4a0e1c15e9227255d175e1f3820f0612096cb048afd057a4f6c27c85550bae3b042dd858f202140be24c91c9204f4e641c3501596d607bc5c58215202a407c250849d05c24e6410a8387203f111c21d8ba7040e2e3a80acb6b03de328480a866926920cec25184a100c6111415e85df24aa1cea80ac1ef1942405415e844501f2127425082e1203e19b47f48139032a4e5c208501f83de458c9d1501583de177c334873c99430cd465046eb9bfe5234375501383de19b439e46eb8dd60af278cd2a725523c6415e500f9762416436280211785400e19f88669ff71bac7fd4fff8b721bfa7fdc6ed057935562da81c3057926b61df93de934f202440582bc921f06dc0da838e8feb45c445945998f121fd42cc8838908b1cfc3a18240908723ec2628cce8f871edc032445d8fca1f4c3f8880b0f8620244028843108a212442387c1100e0af40de8d551ffe49c47fd8c7908ba06dc0e281c1087e128c9f58c75082a31646318bdb17820e444d38ba507822e1c1a389ad29ba0ddc117890f0f16340410982932256012a4d6cc6318b21e2c4d489ad146228fc9b6812b1ad6228425f84d7183a18f429d49a7868e36bc4d38cd89ff7201c402880b10120af47ff87f10fa6400c8078bf5082a2f0c7fb8ffb00cd403e40587c3100a201c40482bd037a1f943e08d5507c9400e40388050f82202c40482bd0fca35547ff9271037a1f0c801845d114a06dc0e281bd109221143f88415087e128c814900f202629e45398d1f137223447e88c570e7e27dc34a8bbf187a19e4a1b50138fa6404c0338bb6a0270e443e98dc32a0d403e1c88be91b862fc2800c34f22f64002801c1bd0fe2105422e843f20062fac3e99542a00729cc68f8fd118c111761f2845c9fff51bc20a87d30fe2210c4248445089e3ffc809900318ca403c62d5013889e3fdc22287f10fa610545ef8bf511922eac5428d391fa5403e22784150fa61fc44218849088a3ffc8018c770f164016a94920ca007113c7fb84450fe21f4c20a88c91b6e1d827ffcc7918b2318c9d093eb0e7e302463c8c7511921e2c5438a331cfe34043b58e95241a084c1178ba507220a426aac7f10fa6018c9018d55088a113c2054d55a67e0fa420a8d5527023fec45a8c7522ee31627fdd27114e6347c4648ffb2a5d3556938933f07d210546aa88b514e6347c4648c5b1ff731dc632878b2955355663a8c591aaa318a7fcc7cb0b661f3a7e3c8191f8d3fd63e587d10b0a15927f7d05d1b053fb646d88dd1e463f8e0e282bc9fb70eec6ca4fd5889a3f8a7e4c097013211821a2c89506893f1660c8c1d1826088c60a4fa5882a3d127d0c3e507be06f42314f79acf649827bbc7f3156127b6afd871502a6165c4f64f7188aa114c15e471d8b9a1c727b7c6bf26093d7e1f095a3031a01d206bc0d7011d33b69448ced011d3d6615983e49e7f1ffc2168cf89e531a6c8b88f689e4f23b49894f258e8a426a78ec44b08920af21a1c343012a584a37ac2270dea525278bc4ef1e2b133c29d4315970619246154253857a094c9c5881b06293c4637491ce9e1f13ec786c6330dca3c2631b8c910c653bbea848c2d170a191c60d4ee7836a1cd2770d20d18d13b069ed87c90136155415e4dd7acd6594258cc8171bae38fa395c72b186916062c293350b0121860e1926290b7206442cc81b0579215e21f82bc8eef31dc6168a1918791cc63be964d104d024e7ef80928e571e6c61d4729838a3c52049d4b3113d02463d9833d0521023e047809301220af22c1d5091bf116063e0877a83c3316c0f08ea1100a31dca528c4f18ee227c6bb858320c109e640287e510ce15fc3e441e18f66201463b885b04f207843f285e510cd078663b885b04f21ecc77585810fce4d240f04583a1de307a0f0cea117ba23b4605839f0f66396413c8eeb049216043f38ac110ae20143bd81e116ca4f2460f8fbb1861078676081e1012e09243e882b5113e18f439a8fa1038630c43228649183e1ddc5c481950549056e0ad86928b032014433872b0e4a177c15e8f1d163109e67508bdd11da302c1cf87b310c2216419c83330b061ca4398827900ea07840f582bd1712375459c8c3084f30ccc3d988051cb21dec13c87c90b021564b278545057a13fc0da86348b070ccc19c88051dc201d42c18f9f0579160e40287b30efa025c19c88051dc201d41998ea117ba302c1cf87b3049209e43e485830b0215643bd889f0c7a1cd42a28fa109fd3b8619c87b3100a01c47708ee70f913b8619982bd1f6e01c43d98b1890b73a845ee87b3100a31dc7708317067a0ce41998c0b073e3be403a885b057a118c2ef88630fa631e46468bf51dde3c24b3587389e1307ac9e295d307c13bbe0c9889f0c7a3bba77cc7e50bca218a42dcea11dc20cf419c87b318ee2f746058ead100a216c3e488630afe3b9a42dc63d1582216c0f08eefa6921cf2770c7b3100a31dc4328f8310d6177c77582bd1dc21f9c40287d11dcf3b0485b4ee18f66201443585df10ca2b042f38c5b1dd60af460f87e71f063a845ee877d03c21e841248ee11b96302a772c3e922f13b8604a82b51d934e0421f849e9d834c3499a4eaf83de19b45784ea1849e1ecc72c48119022203c15e4e899f42))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f3a916cd111a3e059443c8f94a43b169417a89289caf111c1dd849a802f299424f8313002d377e90e8beb178a2fc46ef8e571d422fb290ecbf117be4874915cdc317d148761d48baa9bbf2f7c5f88ddf17dd3cd62138f34a08f1fec21288c89bbf2eac5f4896987523262301c015178a180c7fd88df11b611644098a12802b00545f846fb8d7218c44b44131853e082200acbe917562fcc5e2921d16e200540188e8d17be2fbc7258beb27ea411c5c740158df62fa45f3864129f62f8c853909f17d61e2c00a928f25fd0056a7d8be70c822f8c8538beb28a22fa46ef8bab0e0600540988523206742a45c746fb97d22eac5f3922b0c8253ec5f180fd214e377c84f8beb0df60054a0290331b8548ae0188e8d17be2fbc79683bd088e442c9df8386a43b2eac82a8be6a413392c5f4520780422fd2901c3bf0cca36a28fecd2325523fec46f51eda1d61d5c3aa8219108547a65e8879b17ad06c60d581b12909479e033916fa2de09da8f1c6611e1947860e193da82af00fc0ab80c69993009c664406d912a01b242ac39310a93fbe4488feea3a70d1cb464a05912628122ccc73f0b310ede44883b694c300845304e8391223a0a52fd0f914bd2af64498abc9eef22347bb4b19902e2c62831c89120c540561a790149e7f22b479f4cd9912a33628e8c81716c9059644b8164a39f058cb3a4ab1900a2b523c4c88f15610d163c48344a39300849a5416d902e1f220aec1c32c91023e0ae808e82af055c047416382c6023a081c103011d034e069808e81ab0354047416982d2023a056c0ad011d007600e816c8037006c0b6410980360422086c01b02192e8664e920d0f322e828e2c215252d46de04c80950dfe1b828d5c8eb25521baa651c04d194546860c881871eb14656b368c78a197432c5d4503da07a18ca8c1c01f0a0946060e48478a2ff0564ab64d23a552116469151799f9e22ca8a0d68b22813f66622905516fd3dae7ec929d011d0c668ae83191ed5057e0af808e9fef57fc7fb8bf2a2ef4e2cb415173aada4f9c67e514f83de19b439a5141857a20645b2501d8b22127424d819305c601d258ccae1163128a607e8a28a03703749344f6f98e2229c99d802118750c9e8808326956b17cc80e45a18d363dba193cd9b156a1f2211cc78f047226044d48a3b150a09bc8e082370b420c9a75fc99505e50e6e1cd8ebe90ab215480d511187360d1c8884cc98cfa19ec0b984a9199144b630c9640a2571864465511f8102020c400511ba1f254ea88cc389028204fc73480d903e9444610f8faaa1c70d1c10f90e29d7f0ff41a38ebe9b47368c1b24faba24e0ff47d550f9842a31ba22fcfd9230218c422f50f7838a596a874c69b10de0ff47108d9d15d14396a258f1318da52a47e2890b14ba317a86ad1011ce6169c02695dea18343043ae4aa195423132865cbad08462f0a864c0f91a69426e27d877a94c72244531508988aa0af2842d00718d541fe37388daa0e30e9465c83fd145629e2831c42b22254176a5c8c08a0b31be499150379f9e5542696c8a71a5940d640e881f0579407e1248d089e870c2c89c85ff2d05233e91988171cfa071437f88cf1e8616d472e4a0589c228147134afd9e262bf450750158856463a784c097012a20aa760cbfb083a2f926d8cec51761031e063808e9727112c24f40ff97ea0d245e1403f81fe00fa57ecbed115e30e209ad029133e04d4aaa46fd8b723c222ebc1ef11da128a1edc6030dd5081e22484a081eb081c5c583af16d60e641d4904b20920e4410a83db172e03d45c7850f088e43dc5cc82150c822e942f986bb115e1a6c87d8ea314f229cc6a189d1240e36c433e40f587b62e5c1038b9917160ebc5b5904b20920e4410a843b211e2e5432086bb0be603d45d2869b0dfa28042eb46fd914e34e450388b70cfa0fa40a283e281eb081c5cc9049209610ec1c88b8b075e2dac8478b950c823b0407a86fd2ab63cb41c382bd1022095457e84f924161dea37ec39120922e2c1d78b6b209610ec07a8b930dfa0acc5cf46fda096412421d83db1d82081c5c583af16d60e4437e8afc97270ac45cf46fd973a2e645cb908f172a190412d838d014e037407c8ba70dfa2a0c15e88ab172617742758a190fe216ec2af8b9e87b7081c5c583af16d6412c8248391042a00842878b8f087603d410380212092412c10a8b8b0a1e2e3c21d8ec1203e0f6c9fb8161206a40545cf503595822e7a1edd01f040e2e640108ba72092412c10a8b8b0a1e2e3c21d8391075e2dac8478b950d8a190476083e927022e9481a83db1efe29cc53e8d1f144a37e4729871b0f0e1fc42de87050b0a1a3405c8b9b26f21bfcb5885b5202d1c16433849110c50f6e1ed855b173d0f6e3e980210d1a1a4c05c87050b720f6c3e68b9ea06b08545c583af0732081c5cc8021174e4124825850f171e10ec1c88b6b211e2e543208ba52702407c1d48b2b15ce40d45428d3907d200845d38f7f0fa62e7c2ad94c0a06b22943628e531b1e35140d28435138a252c4b1808703b6168c79c8d432211407e357904b2092081c10a80210a1e2e3c21d94e5173d3d7e2c880631ebd40567ae828315f93b061038b99072241248258b8b075e2dac10a901f211e2e543208ba11d1a2e6a07ac0f50711175e8389206840f08545c5904b072241241d7901511da) (ReplayFast.packedGroup 6 0x55ac5ea839f00fe2a3448895f126464a0c667895f123a25d45438dcb0f0e26ac6d08c47042a1d7c3e985e710ce0c5c9388477207211c486381a117da0fa48e28351045e09049ba8261057a0cbc42e52b595960e8c6018db52ad62f541cf807f151a2444af893232506333c4c9895f1b961e1c7568da1188e3f9441687d3258a165495a8c170f0630a432481dd08ee4c3c19247838bce13d477d86e910221e0c15e52b58ca237cc0ee832508ed01fe1d18db52ad6229410a93231ab201fc03b8079258901fe1d18db52ad6300c5ea88a51b0608546ac839f264601fc96281a5035e474c5dd407f874636d4ab58fd118062f5410a8acb00fe0bf442a8bba9b430e8c6018db517aa3ab47f2864f0c82192c99d8b811852305c6d0881087474d3c95a8c470746193c320864b170230a46d08c1687473f949a7809725a636d45ea889f258e4ab41d18c1705d62e02963d2c7256b3f949a792d31b6a2f543e988ed26260cf443685e7182e4d3431e86450ca230a45c086e925694d5660b92e78f424832376c6ed25cd3eb621f8faca69f3f9440887d325a6483c623933b1b6a2f549a6d541113d4cee7f286410c9630a48778c16a61b4ab490652d39fca1ecc95694d89b6b3f949868db525a631b491a8b9f255a4cea991c7df18a54c862da85af0d193e264478f889f0318fc7c052d3a5a630a46da930d1fca31a4322910b180600c45dd52d39b6a4c849698c6d11ca0dbc0cb91cca5a74c84991930d1fca4d34779838f070e4b4c1c887b318d237cc5cf534da64204141c7824f173e0e241c8933b26194c8699184fd269a0af422c8c6d26424c8c27e934d057a07149a7824f255a041431a863d2c0d4d3e6da877ca69b36d412b845718da1df4990cfe50f664c84634534b8dca1ba415e533b9be631a2991cc691fca36d43bf92ad173e4c343d6920c8eff1ecc127877ea6434cec9864db59fca20449908c29020a36d462386e90c763f946348811264230a4082930d0ef20e2c1c88e63241936d66da8c0326462eea99dcb9f255a37ca6dad30d18d2192c7f28811264230a4082880d18da4fe45cf87ad1b694c8e9868c690c9600c2990d30d18d2191456c8c52a61b4c3460b531d973e31a45dd90a918a54c36634930d26274ab45cf930fa41a1e8c6294f818be61a6c7c08622a61b4c349f78c28a61b3f943e9852718d20efc5c083911671149e12793750f623d1469a81c1057a204418296270066149c4335225a8064892981c8e92b354bee37986ef05794bce4328fbf10554ba695682a0a3331e1c8cc9378a5af0cec9a4520f91da204490792d6a5cf112c9e852d991da1b9437492d790220af419a8864a5a713ec27e81052ce6040a967c3bf1b8d4b2e31b863301f6375a07bc4fb09fa03da964c81110cd4b1e6238d7718a54b1662987e116ad4aee6cf8c28a5734de46fc52b18cda458a94dc6d925354ab65cf8bbb075a31a2952c443088a0af2950cffb11c14a7e3d885dd10c5381e474880d1c0d4a5e94b81bb00354a5ea9c81bb0039388e4758e22a523196c944c4fd0c652e4e0f38b92a4ff0ce498f47d9923a1f64110875ca457109467c48359b4a1ff441a5207a4da0e1a8f1c7b502253e5e10c87589a330e641a391c0997f1ff468c4b71900a39643808df694531ecc19e925b10ce23b49854a13842a3e5a301c423197d00565f8801517c22fa43d08bab1b3e48346fc8be307223ecc1cc863d14510056301801517d61ed45c7878717e248341d68baa802b2eac3018a13171e1edc5f7878717e24d9c9068bdf07322f1400a8bf30dd65142509c6030f0e55e45f846cd8daa109c465460397562fcc3668beb17e22fa43c5860323ea2f7a301ca130d9a2fac5f88be90f16180ca2885e711da48343338bf107223ecc1d681ef20262e3c3058fae8c072fa450986cd17d62fc43c58bab16e22f143018bef21522e3c9b38bdf0dd723ac89d86eaa0671cfc5188d39141e355c1ad88b48c07239c3014b7197e20854819889c9427284c5f18bf117ce481c00a4a138d9a2fac5f88a1316e132d60f788ed1a79286e3c58da694271b345f58a13196a2fc45f4878b2066286a65ac66117e232d41c88a291f6532d63668beb17e22fa43c58a131437369c5fa4a1397e2286c94f8cb50dce18cc31a92c111ce2fbc3c891e3178a041450986e117d9478e4758bdf1b962fc265acbf116e30054819922a943718f43308665002a2dc450d8bf08d9b1b348f186fd9b0a13d437e8cb4a3c719743664ddf89ea478a366cddf0d9a40cc9448be317e2227c906864916e22fa43cd8dc117de2e3c93f809705d540ce8198bf0a513377c5f18bf117ce481e3208bf1113e40ce1cc8baa8d9b2f8c5f88bdf073e0dbc10a8bf324622eac8148be92a2e32645f79033196e2fb43e98e59216e20143e487cb045e37dc366807300424cd2819cbf1042a29e4539899f1a3e271c7568dcb0e9a27dc2f9861317ca360c9034ddf978a377c5f48bab17e249e4819527f8bce23b4181881116c949e61278e29077649b293ac6b91df549c621081cd08ed35460f692c295571b5c6a849ff81ba18aa366cbf5178a2aac59b8af317be290c42a46478d361aec4ff93688c4f191c27085f31126278c50086270d9a0394ad94a29978a28a400a50aba15632da937c1ef077a128291ec7b71e3d48c65f98ff70042)) (q (ReplayFast.packedGroup 6 0x316c63b879b189e37e464c8d770c7a193c8308c1f17122f0ca5583ad213e03f47498ba709e2013473b8e2520714e8621e950b0ab653929ccc0b90dfe1a329cbcc7318ee316ca948c9886a71d0c1a9898ea72b093c148415b833206540ad8563018d4e2e07e838f04ae4e0c15e5387aab6553c1c453858d52059cae353838cc64842990c2e5032a01d20afc15f2b4149ce1dd8e2507124bec95293210c7515263a08151107a43ac2a48caa846f08dc3ff842524e54df666d969d14f14dee8cc87caa6e729e4519891a94c32984a74936a8c4f13844d08d6d147e49dc313536f83ce3b229b2c1bd00354d3e55c8f5890534084414534d87be113c22682bca677026404a870681cb03940708caca647026404a86ff2cf94bb646e92ed11b50e861d08efaa1fb223c79a8d0b21f94c3e21381cd276d3df65fd869b181135a6aa28c628a3b1b7432d86a90e6a4c3c36e8d250d52196c7be8d692c2a35d4961851d263f0364307530f8dba3494354865b242218ccb0a94330a3a183a986c8050f954ba640587caa04b40943c581e118c933c667889db0d221a4c2d882bc99e3059c678510d8806443477852d39d26427c2da92a5211d4b1e334902718554b1695282bd2366092c63d4e138f6a384a813c0fd2422427c71286e505790b8622383bd03de49bc24e82e1204d4b068978a6ca57720e442082c905ea247a6ecc6bb0d8a376295ac7d517fd4ab606880072bc149fe3da8d9290b355b457a965f02ce21628ccd66925fa219a8c0c69b2acd45be7478bd888a7236c46e84531ac544767fd88dea1131a84490506d8dce18ccb2593568fef1fdcafb4fe58626535275bc7d525193a8e46e88db08a63fea731c8db27ba3fea66ec8971d6d2fb68b78ea291bf422446f48d998d201ae03f806b25d116ae8cc8d2e83e711e418b886880d701ac69b8c6d004230e484285ab182e07cc60188d900fe3c4c56593231fca1edc5f68c470d36398c3278641170230a429a8bbb19ba148c5ea4cdd9c4229e41fe8215073e0d1c818920d13ee368c05a878b05a203445a7906c8a6b358c82b853505792fb67f285ab182e1edc69b8c6d0fa6179c4738f1f24fe3fec6d0406b9a6e31b40108c39210a07cc60185ab182e01fc7f287d308021a8445b8a7f12224ba43db911d113e18f403585e711ce3c7c5f68ffb062e460439d406b83e6300c69b8c6d004242142008c390d4222dc53c911d113e18f446c8cdd0f163f942d58c1700fe4ba43db826114fe24444cf816f00b620b46238fdf2822075c02682f31f32264c4b78bbb255a0efc5ea8b292062089406481f9220e01aa956c04d231a36a4064828899bb07cc66e4f93884e3e4a8abd5c3027d34de69b91569e2b13b478a525d8dca415a908c6e9242116ae03f850718d248942d58c6d22af455c6d345ab8a0e01fc63492252576141c03f8c69244a07cc601925d255a311c3738fe511ce2e042d5866327714ab6283807f18d248946b852778eda0bf43b45271884e58da915c7ff245546669608632a2af31a488ec1f318060ea45dd43a3a4ee22da0f9cc6911b20e8c62381f3182e500c6b845ab9702197c31941f391b207cc2d550c781aa04fa7ccc4ed099e124a73dc665009a39ea2d5cf99185216ac63683a3188e3f946d38df9255a18f432787b7170201345dd839917aa39ee84f8e7b0a4640ec81cc1b905793e661d18c470c82398e6fc8d3783e623622d5c3a3188e01fc7f287d3004223a48428c390d3616ac61486410d7637e444f937923320e4419e85bd0bba1c5478e8a1f1a6e126a2d5cfe511d216ac82c8fe511d23c7446f45ab8746311c0108c390d3642147f288e900fe1f4c73185bd0b563c747cc8c291ac60cd440a88650f6e4ba27f6c1c90e313e6635c86110c821bfc38a81b9143e34e444f88b70722455a731c3a3188e3f94474807f0fa64664ac08d6328ae30a26dac8ed067a2fb21d1c07f07464ba26d0d34924810e8e7f288ed11b21f4c19e8bed182e500c1d14bed8bce4c7a1d1c3a3170219446fc49cf8d423e6246cc07f18b90e8e7f288ed00fe07bc33483a32baa4bbc60b85df244a236469e92a52239236603f8c17244a4c321d1c1ef1fca23b403f87d311b23fec19a84491a7a0e8a46cc7d31fca01fc47681ef11b2273c9864a03896a4d224e7cc6d0fa63f9403f88ed03de236419e8d3d24aa4a945ea95411b4d23663c39379233234f492d85ad06262364415485da69245a21d1d581102a179c3de886482f70af42ef930280ff31a46da8bd51fca0e8c6018da1188e01fc636880d0f062fb420b83a318063f946d08c4700fe31b4406878317da36d45ea834f073e08540bd89cd1356372c3c38a0282f7300c623839f29b205ea3c1c8e71e460cbe7fd88da82f73f9447387d310ca218c18b85df20723fb45f6407f9b42311c1d18c031b6a2f541cf82151fca1f4c452956b00fe3ab46e5885d0f0e305c2f3878318520cbc3f88867062e05ec4e689c91356347c6c186191c762eea197c401042a3f447678a8d02fa273a03fc3a31b6a55ac6d08c4718062f541cf8fe50fa601fc54689111b961e1c42e8c17065e398c59c8c290f071e0c3728efa9cc702046d08acb0746300c6da8bd5073e57c49919283199e257c0ee93b7177521761d18c031b6a2f547318dca865f3f9495a819d10222b2c1d18c031b6a) (ReplayFast.packedGroup 6 0x21f46bd8965011613945438e7f0ee124ee48389570d2e051433b8d7b02aa30f4384819d05061a4482794130dfe0af40818e24858f34e445483f3116e019c2be8a4b0a3a26ec1a4893b12822544483846b058e449462d83d3085e19dc0aa47479a72019c46c8d6d06920fcc1b588a9116e06042be8973004e3c2c525851d13760854a51946f18ae3a842358ba3120e24941d58cc28e8b35b41a483f306d634e445488b70302019c2be80271e1614745078745075e032c58d8c57232650523a2c8a90692283c69c806711b235b41f9836b116e06042be8973004e3c2c17b851d13762a4462b8b0b0e920eb4a7682c701ea3a841e98c5101621d1c3a29072952334e445483f3116e0604033857d004e14744dd834908d6344a4b9cd6d06920fcc1b580271e160bdc28e89bb1a7222a46378067116e0ebc2be818121ee344a17bc51d137635b469c88a907e60d2403388b721ea15f43ea8a910d420bdc785836b004e241c4928941131a4ab41d78c5685ef34e403387d51f162a444dd8d3907e6292c41688a921ea22dc033857d0a3a1a840148925131a0bdc33b89730faa0d2450781ff024a316a548cd3911520fcc52588b700ce1f542be90f50a3a35b47c58fdd1cc600a45488261075a143c7c787091af52a467ee8e631a72019c3ea88a907e622dc7c590f513762a427eecd39155e019a7c5c21518ad2a467c58177284a0bdc0fe8a9113113e2e0148d3900ce1f5445483f3116e15f487a851d13760d2448389251afa255c4b9898d141e089417b80bd03fa5482731cd3911520fcc45b80670afa43d428e89bb1ada0d24785836b075e009c0c08d13920e2494661c941131a4ab256fcd3911520fcc45b86a100ce15f428e89bb06922b7c7c54acb906209da525cd6d069234e428f81b51596398c7ee8d1311520fcc45b8f8f0a3a019c2be8d0505a2018452589210e1235ec8868b17180a330c3f1510d9a7222a41f981b5159622dc6b6851f1cc63f747c7851d0692344c033857d1a0a0b443848d7b124a26344b9821513760bdc33b8a0f1b7a07fa17bc8a907e60d241e8942505ee20c27eec06707524ad46024f8b9afa283a731cd39036a019c5578c6e9bcf23ac9518e6294471b9c4758a231bcd2bf6475881717a92b2e28f8acb15fa398e4758bd5291a207415e4de791d64a9ca4682bc95fb0fcc4548d39036a5192565c3f3115234e40da94650a3e23ac9514a75833216b439c41b59a72019c3e98acb036a31a40da8a751a72019c3e9851f11ce201c7318afc836b29d40da8d3911520fcc45b80670afa20b428e8d6d069208541d48a0f1a263e3c88690c50e9129d669c88a907e6019c3e9851f11ce26ec1a48a7518061f2c14d8f8b1bce0f3a7c5c51f11ce34e40338a751ff623743e99445180529d64038c02836b34e445483f3116e1a5c28f88e7004226ec1a48fdd17f617cc33b8bf907a21b9c32d8d2f082a29d439b8dbf0bbe06d47c54fdd8a3e239c7ee85ab8dce196c2d54fdd8a3e1c240108fdd1a7222a41f988b700ce15f428e89bb1ada0d241d48e351a263e3c1688d7b124217cc57f8ade9fbb30f42f98c2c9f53126c9c481069a7b1cfc6124cad96362b4c6564bd591ba236c2248ffa95fb26ec5ec84171f512b2e28f80210a3a26ec6b68d3911520fcc1a483c91a7a31a446c8c3916262b2c6298bd5042a515445c8d05173e1a7c350822112422b7c57e87b30dda483a69ec51f065f239c1974bd591ce31a45ea83af03de2e025eacc69075a0e641d780f517aa2e042238d3c95bf19dc85881fd2849147e69c88a900420fcc45b8fdd004235b469c88a907e62b7c9618c3d1866019c45b93c311d2147c7be53c380422b7c69c806711b2201c3e989bb11ba10547d4cfa904ed4b0e0108adf0a3a35b469c88a907e60f2403388b708d6346c46c857d207e1a845838abf100e51544908b9919862ff447492c2998708546b688a907e60d241d48cc31c694b0e3e9910b24b62f3c3c38f64998743146614adf9a720fcc1e480670faa2b7a87bc46b0fba31526bec2d127a607fa695d66b21ed2b7e6248d1b18752ab61cb8aad1d092a56418808102a917c611281ff0faa2c5c87c85f11855147628e8b5e8bd326246bc451d80b2015403c807b00ae01dcb168d6d1a72019c28e8b3b0a3f0ea471a87512419147602c805500f201ec02b80772c5a34e41a488a900ce1f545ad83f3116e1a5c03587d31ada515459589bb0a3a2d2c34d8b4716b2480428f82bd134e51143e5829b06120f3c706842b1665147e9d1920116960cf41f980b90ab6147c5a18641152a1fc43e58867013a17a46dc923f164d147e04a83c925f6147c348806f028a4b0c738927316652a5604f80a30d8a19046be8e528a3b1a5c10a8adf00f601e403b8059152a015402b89bb07921c246da88ed167e0cbc3d08b6727861fc44d3880503ce428c39f8a0f1a562d1c35382830dc6147450a8d25168650d40fc8e449a5734ac33b8b431ce2196c9088b32a78701ec03c807700b2015402b89bb24b61f2c9d187b305362d1c85183d30e7e19dc507432fa91a269c951832ea7831ecc92d53bf8fa6019a0ffc74f03fd12b625584aca7771aa473b53b98d52008473b53ad877e2d829d2c09b0579445e88b8ba6a7471ecc08945c58b8a1af438a53978f6a093c9f9503987e235e273bd39718e6))) (q (q (ReplayFast.packedGroup 6 0x48410a8d3911520fcc08088b700ce04544dd8d6d06920f2413083d302ee3e3c1e8942507220ebca3c83a9082a07f45b98af7211e2fe42f894fe87a7048410a8d390202019c45483f3116e15f408a82d1005214744dd8349120e35f44ab8a0f044a10bc20e8af71a2601f40038516844b34e445483f3116e04544dd8277286e07f41e941219a72040403388a907e622dc2be811505a200a417b851d13760d24603841d04ee50dc0fe8177124a29240908225141e0f4e33b807c844b0bdc6378a4b022a528ca378973174606c67508c6882430b44926410185ee000c0d88115005214744dd8d3911520fcc03388b705a215f4080812104ee07f45808d3900ce22a41f988b70afa045416880290a3a248417b8c6f1636084c5258349174635f41618adf00fa283a090c115005234e403388a907e622dc2be82d10a3a06c40018101120e26dc4a082f718de043c2338213149635b41a4842b17b20ef40908ba31afa0ee416183671e82283a090c42b17b21054028908f1b59040617b8c6f137635b445483f306920f240b786a502ee3e3c62583d1072223b40f784151ded000e0d88467022a084c4dd8d6d1a7222a41f98349116e089400186a50d4205dc7c78e6307a20e4407a8415067a1d140908c332746423c91f85e9184630440808d9e800734e403388a907e622dc2be811505a20854014851d13760d24483892512ae26343a7803504c235f450780031a2601f400381fd079e0f4c217815480fb045469c806705a222a41f988b70afa14740148925131a241c4ab89bb069235e405e8155010206a4565400391520f24001807d000a2c1c68d86f08e9f398c7854225842a06c417b8b17024a344c11282f718922c5c1e48a4b042a557469c806711520fcc45b857d022a0b44014851d137635b41a48d7b030205dca619425258e07f462a85f185a200a44dd88a90e9e35e4507898d0bee17d4482422585ee08540928b171a2630ec1e48a4b2aba34e403388a907e622dc2be8697022a0b440d8810f005214744dd8d6d06923e6c4838921124a24744a08971131a315410c85f1255a530c07e927283630bdc0d890f918de2c5c5c181251a261dda0d8cd3907e60f2411281b1042a00d413088b91276346c5838d1292771ddc5bc48b99a72019c33881b111520fcc45b857d022a0b44014851d137635b41a488b9287a0d9c7c78907124a25044c68777255922e669c822500ce1f4c45483f3116e1a5c46c82830362085401a93a30ce20cf42be811505a200a4109851d06920eec1488247015a1ddc5718b7b16fa3e6c10c874f124223fc50785f516ee040c93947779a72019c45483f3116e15f408a82d1005214746b68349075e3e4482a8d7a836334e4112806711520fcc45b857d0d2e045416887d30052084c525851d13760d245c2903f189619c45488f9b124a26344b98ba31afa0cf41618a0f03622f641dd8291048e315c6348219050635e4056893a836304540148d3900ce22a41f988b70afa0b4428e890712ae26ec1e48e71017a055488a81b1155917a61dd93948587528ca3783bb049e0242112c1151f1625cc7c58b850bd2330c1e48ba305862f641cb8224858723b41dd8776844b3e2c5c28d6d07e60d244c18f91163617a46618709022a00a428e89bb1a7222a4a0b8bd91ce210ac13b81fd05863edc45c8955124235ec4b888ff0cee08943a08a0e92ab34e41f988a90692147408a8cc30bd23e2c6b68b851f22260ca0b89bb17b239c4215827703fa0b0c7db88b9028a1a7c61e8d2512aa262454a4d25963600a44b888ff044a1d045078d250bea1b746164fb797460cf458d88ed04261f4c92d8db500960a4c913819d1f6e1f7c62b4fb78052241c4908d7d12ae23fc50785f902a93e2e2f48cc31ada34e445483f3079222dc7318f8b1f533e3c7854f8b91da0e44a1e877701e93c2e10a88a90692147408a80291a720fcc45b80670afa35f450782d1124a263438489bb1af6344c33b80051af1398e08a8d3900ce0b4445483f3116e15f401482f70a3a35b478545e9822a00a417b851d1ada34e445483f30bd2019c45b857d05a2398c785d455075a3e3c3a44e63842a398c5718b6b1a264e8c5bc4d13822a34e403382d111520fcc45b857d0052147456f90888bd31e1c08a8029149614744dd8a3111520fcc1a48b1b152230f46898ba30f6e1ecc62b8c1b28de318411082191e4a1cfc507923b216220f42f44d1392e60452548d3a31521330e47685df19863c2c04b811500520bdc28e8d3911520fcc03388b70fa615f41688d13187a1a846348749134e087c434833d17453c2e08a802905ee147469c88a907e6085403388b70afa0b446898e6315c62de435087491242087c56f4e638f0e0ebc6d34d138fa6044c7db88d89987177c4768d3900ce1f4c431880911b12a465d18973843e315a4b2c1ef0e8e175a3bbc33d254a12847d481e71b6a0af402596268e8f177c7df886b1f82018c9094745875a03d41cc8bcf178e32d4a1e42c7867a0486476926e822b35b41a483f306d634e445488b70302019c2be87d312e6009c7858a4b0a3a26ec46c87470e8a02d416380d1075e0e5c09083a7022a0eac58d8c7718ae2f646038ba308d63a844928c61131a24ec1e894251af241d414d800b04021ff44b28671207e1ddc32d9211134e1f2a4b2c7fd123a) (ReplayFast.packedGroup 6 0x28a17bc84516b60bdc5a7484580ae01ec02c807900aa01dc3bb8b2b108a2d4c3da8e5916ad25f631e86490e761ba45a149738f6e179c78f8ffb14d236d419e8813057a079c5c980630e7125c647387831e46204c88e484580062114906494b867a252a4b0c04d078207bc75792630386070442e83370c0d25563f88a6892970f04914493b811e01d2136c3c104d90b1e00182c7113d22e61c393ad071d0b1e3bb8b2b058e2d0c3248b27077e000c9068787108a226c5a948458f162d3a163c845000601ec03c807700b2015402b82c7164e194459f920d0f0e58b46ef878b21450b1e42282c71676000c10a8777165603f48f78b472706455435c86e70dca2d9c15e88ab1b9a10548a995f0908b0b1c3bb8b2b1696028c31e864f0c9619045938b3f16860efc6d442c780ae016403b807900f60154b168845169622e449d82c705ee2d6a163c63d0eee2cac1dd82c7164e19443248b3f16861edc2f38f151ed524ee02b805900ee01e403d80552c5a000c2238b671276286c851493b888e2d9c001877716564fd45ad893b1b4d22e602b805900ee01e403d80552c5a000c3bb8b2b1142397c49d87a116a62d6c59f824f1c524dd495248458006227c3bb8b2b0c82192c5a18b3f24be133607e93611a0e427c21ac5b525490bde0018c988147227c001c4cd00062d6c17b8b4b07221ddc5958b2f075e0e645938b33127637e431e86410c962d0c59f80fd1bba327c02684ed218d000e5b18b2f07322ccc1d78b2705ee2d2c4228b6711720bdc5a58b2f075e2c9c1cc8b33108a2d9c21a809f0146000c38d44358eee2cac32589550f6e2cfa001c8a505ee2d2c1cc8b33075e2c9c2338391042a1ddc595807b00f201dc02c805500ae288450f8a1d1a86000c68f8b371196231c00991f1086a428c5a189c50c82252c6fc8763221125563bb8b2b0c82192c5a18e7b167d22e635c86c51c3d21163bb8b2b067a027c05188bd11d237fc72b8b590d720fa434d88a721fe22da17bc2f71089121e34b85911d963b3a17bc2f7090e2c9a17bc2f711722d6c6fc893b8f362d3a45cc39105ee2cbc1d48b3b0eee2cac19e88ed196a4a94905896485ef0bdc266cb3b07522cba17bc63d0eee2cac17b8b43099a2cfc3288b27204e2112266c4cd108b2ccc1cc8b2e899b0bdc5a187771656121c593804d212d121e1d78b2e85ef226431e83910eee2cac30886490c8a2c9c59f804d03de3abc59781430732036459980f9117224ec17b9349258a176c4b042f78eee2cac0268eaf03de050c07c8b2f014201ec03c807700b20154051805702422d6c422962d16c61f544208a5705ee2cdc21d83e12c36121c8d984cd233d24ee45c8495048e24ec03a8ca90bc200f42a287b5201124ee19b921e9173134c2678075092a22a619b8247243d21160f7812116b61ddc595804d0286036459788450eee2cac03d807900ee016402a8057270201d45b18b37066e31ec17b8e231c2608bc51d8b6721463d1cb1648459d5e07bc0268ca90bc200f48098d5504963cba405c22f1cb11dde597805700b201dc03c807b00aa58b48548b5e8e5b13ec3c2863323c218da22ec78527b60e2a1eed24f0645089611283dd08ba31dc3968c5b0d824834a55839124024a9494e472d978631dc3968b89075e1d3e3a7920c8e5b11741ee9201044a31dc3968c3118b61b04a5592a526c11cb611283dd08ba0a0c63b872d0e9f1b0462d472d8c2231dc6fc94ab1b3e4184ae18eaf183d1b06812879b18e517c61d78b38844b31dc5d3822518e61ea42f84225974e0f741128bf518ee08546e788050f962f0c287957911da1e1c5b845f1aaf22f0a22ec22527761aa422e8bf518ee08540f0850e88bb1aa462d8c77277608945fa82150226143c63b9025189e31dc5e1920d294a0ebc6fc8d771712418473d8c1e881b079c39689a728710f761ee93bb0d622b021eecc5b0fa608945fa8c7707ba2b048128bc300ce42a453c8ba7241a37e451981e1075e18f46328b8926da12fc98f43dd98ee316c639879b1cee08945e190a9174e48346fc94ab07220ebc31e8b8903de47bc6188d9f183e3abc026952501f251a49628cf4844b316c63b83dd056210f43f5880b10362f0c63e90a9241a08945d343dd881a17c41ee8f5f29ca33b42ad87e50d2639dc8d7816887bb17c421f8f3d0ac2117457087d107ae0f742f4d36b19e111762b0840d08ba2a7473b86952b1217a40b445f1881a0acc2f88cfd0d823cf44d38e7727725492378c63d1d191b0621f957a8be31f042b0885715e917a62b18a6b2b462a749dc868c8a3b158c14194e9299d10369d0840d0ab615849c08fad0579103692c8a60844b31dc1c8961b294907f64bb8844822b0b2495d832313221034494854f02921b0433f41018b4e12e203eca4b006a31dc03e8d6d07e60d2488b8367022a2e9c85a945500520bdc28e8d391152019c4be88b680fb292c01a8c7704c20404785810104c2292c01a8c77042a0454014851d137634e445483f306920f246278d1b00ce22dc168857d120e35f44ab8a0f044a01f400381fd2431145e25f860e87a736d403181218cce458a080ca4b05ee00d46398c77137635b469c88a907e60d2445b901902ee3e3c62783d1075e54a4a528415058e2e2201ac3d30242085469c88a907e6040445b8d6d209600d47318fa887a7)) (q (ReplayFast.packedGroup 6 0x51e0018005028d2bee002800322bd2bde002800320a12bce00290b08467000c0028232805f00140174aef800645f2575c00521d52b9e00290cc95c70014001912095bf000c00290749597000c6bd4243800a000c1214aad800a44f254ec00516192a5e002800320bd24160028904801b00140064901800a240247dc00511f52a560028003210d23fe00288fe91f3001447c4a8f800a000c655492d800a000c4964929800600144944909800a000c4844923800a000c4914087800a000c04349078006241a492c0031249018600180609243000c4904a718006333a48ec003123923de00288f694cb000c6574a61934e2b52466c7f11199292e5fe8dd917f12906b5890a1173504ce099920c935f26bc63049fb900e4aa469192a0935f2fc46038ba32b622f62471ca7117e1225e3db853a908b1f442d88ff48ddb1ed48a042f785ee48c21e9c1e301f604f201cc8e920b200e21a0c30106810b4e0028d451e722da20dacc9918b500ee75a83711d8900de0f792b0800b00dc1c8803b000a2bdc58d82d3161e2bac1d6839915ce4e5c57740379636225c0da8ae7006e2c1c1e98b170f362c2a1e9c03b0cce001457b82d3161e0cf447685e714d220440f383d3086b299439d4037836a2b9c58d889f0c9e00dc57141b5912e2c6c3d18b0a80772bac58d8afb007606d444b403b886a2c5c0028af700762b9c1698b0f16360e649fa8aee807710d458b8afb16361eb41d688a11be6192c3228b23160e00ec57f443595f62bac58d8845160e1e9c44b8a4b16360eb4573865b000a2bdc58d8399075e2bbc8138ae280af1b94948403b800a2bdc1698b0f0dda1b9c948803991c60af201bcb1b05a62c3c3208056800b298458f8ae700762b8c58d8a4115de0e7c1698b0f007200dc21a8b07000a2c0c0108b23084622948e289ab150e360c44f8b390d72194457f914915f500160018b1b14822bbc1cf8ae700762b8c2338215000a2a3c4538aeb1a9a0d1c1fe89a91a7235b445b8cb716523e44a1f869f05a21d4454b405795fe192c3328afa80772bac58d8a4115de0b4c587803b1646372c02b866515f606d63d08b0a80af29045778b1b042a0e7c6a68cc715fe37a402b8b1e80772a5458b8b1b042a2904577839f1a9a26bc4fd82d3161e00ec0108b03101a2a741268acb0c7a2ab40248afb15fe20dc583897111ce4a842f38b1f15e610540da4acb963629047568aee955b2c6c1698b0f0c7a19140248afe953b0b4c58787b31cb22c4a54acb1b14822bbc1cf8c9916152a460b58386948329045738a6196360ecc6e08b0a94832bac58d8b0b14822bec3d091f49497367c57f4a4185a62c3c12787b51482292c2798a6115c60efc936938694c32bfc58d83b51671292e1698b0f0f6a326a520c2d327de2c3a4becf2d10224eba44bd20d1635211674e8b1a8f77198c74c80488ccb1ed427a86652595015e0018423114a2bfc44b89c914e600dc5478a63233a3f4c1c980570d9e05f4941857d1af51dde50f87148def0ef4223908e88c31e5c6b844358c9e227a169caeb16360b4c57f8461241a37e41c883a9075e0e6431e8af715c62bbc847909d086a327a207cab90566103a169c2d308c31ddc58d42d388c22c6a0bac003114e1a6c7b488b70cf619f4169857102ea1d22323c4490ded11863238b030be611844498037007637e4322864115f62c1c3dd8a3b148227ec31586cf16462c2c39f8845163e229c69c920d116a283c1ab8aea908b2c7c3e98b0b0faa01ac58b88070bce239c43147bb912600e401d8d971615191e58d8647160e19047258b0a8eef1e2c58546478c8e2c6c541866715f5191e58f8b1b15062bec3548b132a4a191c58b8b1b08c218443af85e7161649843c58df90c922b8c0268aeb21522b9a323c0211646088c585446196361e1c44986110ebe00e401b803b02262c0c2f98aeb241618f432286410c922bec5838ae31616365c52089fb0c561ae43678b2308c2179c3db92ef28b511863af8b170f764d9c57b81ef11d60f044b0885d066e388a181c7b1060506d60da89cb241a0a1c3c3831710d50df67e4846106263d0a17bcfcf115e30fa163d00f1769028e15982ab02c605642ac80748143025404b934d1f41027e3db925a80f7078c0798af080f3124414b829904924d8a03bc09d2c7e1f2a024cd6319090096001802521ba0122001c00316bd016631f864680af0e4c8e94055901a4bb2001c05700b201dc03c807b00aa58b452587a1167e1e2c5a98003169621145a184f50f0e197496580a28007015c02c807700f201ec02a962d14961e6c5ad878b16a61e8459f878705ee000c3bb8b2b0bce027c59d88ed14d220443bc81e71f6a2c9c4be889e813f2d8c02b805900ee01e403d80552c5a292c3d08b3f0f362d6c2f38787058e2ccc00180a114c2027c5b388e712e2218c59b87d31919027e5b1805700b201dc03c807b00aa58b4525878b16a61e8459f82f7045e0b1c5998003042a027c21188a5139a27244d58d1f06fa227c6c180dd0d7218646588b4294c3015c02c807700f201ec02a962d14961e6c5ad878b16a620145ab4a4b80064832051cb270c9e028a524c64b113d27162ef8fc10e650bde17b8b3f000601ec03c807700b2015402b92e72c591eae35987aa936f23ac836409f858e2ccc00180a1013e108c23b48458c82) (q (ReplayFast.packedGroup 6 0x2fe48da877d07fa30c43f88b671d6501ae5e58399184a18340358b33993230aa035cbcb073230940358ac59b86309a035c7b7099e01346118bcb042a274c0d982eb17f246d472c8c2f07fa30c4035842316ce59020d9c24d04921ed402689d3057a03cc09d81b3018d274e27985dd0a8525666e08b94837706cc0dd814083eb2c5461281f521522e520facc8b12b2309461187b718561ed45998c270f0e07d46108261156e141c10a8b1518f6119c6178ac5114e1f5466d937d1932499c53c8a7b044208641ac89f71da60bc457985f90bf6265447c832313a6544263ec00d13b131ee615936717f122a61df813f231a22a4ae1495998f62c74645863d12b22da263dc1f518422c74645804d077e18f406c8b63027e07240c981e9162a183c5fc83a9099e570c6178ac5253a0ff4453841507452da602683bf17260af4125829706620c14aa4918c92b32c74645804d077e18f473480f91a76050461381e3184a2fe48208b1483eb2c74645804d077e18f45b491e312b22e4c0fa82bd189f03e46514b93809a0efc5c9807519be133c16f8247173f570c86342df852a0b7c14b4b9389a617542a2495984960a5c182838683eb322c8f1863d163a2da402683bf17260af44ac81f4972718f46458b1d077e01340108c31156e085400780f903c62f8c09f8bf9083a032458a81a7185e0ea45134b71a076222c37f81b902812da635880d916c6061c0ef8691209e1bfa5b3c6c507521c2423388a507fa464420a8423179600c458e920d16ce0efc7a28c270f1630925b3d44918492d8e1df8fae96bf1ec4406830327ad2d6e751933e86331fec18c4a7783163f521cac88d043e0d1c1ca836514ee35b43f0823896b350e42ef85e526de0af258bc891162d2d5e3fc8a8e9233011c48c892c96a74d0c4644b198ffe2322550c43122b52156448885493d7076475348d580960d0a413ce7d1a5648ca3c0c099012a1bfa3a7ce7d24661104a9585b10b6a2c62398c92d12f208fa382c1e501e604ea35bd0ef1df6343c3d8880f192119be04b80950a02007c12f460580c22762300c1c525d5174608191ea8b7709f446a88d70b750f0e1e1854e8af31be482b452d8132204c80144ff80e61ada1e1c9eb151d0b960ec900b0e2e15ac2cb864d14e217420c7c635031e1302145d107027509f622b8cfe84eb196c6f84183a8ee2f0a0aec0d90335056e31984fd26ad04e65bf8649184d02e65be8649184902960c18aca80ff5274634400f8142007c0b3809502ba01fc21f800f0172582203fc021270a0574050801f02ce029420a81c5036e113c01686911a4e09d4a3c86970c1618049f8807f0c6604e4089815b18d6084646c88b282b729cc0ad813d02760f0c145828500ca3cec636415b94e6347c53c89ab163a3c1c29b84852ad104e6296878080ff059c050801f02ba02940e286910c02349c13a844f0c6601fa052c167012a45b41f0960902b6104a03fc0950142007c12f80211b5a08bc9c2815d02ce10540e281b70d22349c34b860b0c024fc413e8b1d154201fc4598a7914e626ac68f8f072cc23a3c6c78c2c81434e140b38021014a04e434895a10d2e45b41558415036e0704227843f01420fa403182e5005a182c30087cb294651e406386350fe2084413e8aa11d9e122e3a78c7684fb04f409d827d07850c8663b8c5b1b86319209cc0a5038a070c05cd3e916a602e2052c0972cce07149f480b90ace059c1f391cf041a083c1908fa3038606e43799385071e3f2c052863d2822506458e8af1167e31a490687a3173d029604b85671f9600842bf8585012a02941c8848d091604e427f852d8f0e3b8227fc86d0e6104e6010811325e6227ca2f40a5812e159c7e580210de615fc2c28071012a04e4052860f0cde13fc0898f090e0a31fc73b890d1fae517a27fc52d1dfe1e1209cc0970ace3f2c2bf8585038606e43798095004215e430781390cd63fa430284ff0122209a302c0210de6044c7848b588af3025c2b38fcb004215fc2c281c303721bcc04a860502822d5c08985791e1214ec5acc70518d631fc27390e512192d5e27f852d904e31a40488f2089ff1e143be852d09fd2d4e0b383e122da156cab6815b00e92d3e36f86690d1a169c39a4b4b81fa3b349ae4b4782d21a4a5a1c8e328ea263a242cc4b185a121435d802118791a0e341867f15e61a744904b3fa0922e8c8118bd8967716b464042d394420b4a1fdc3fb2d4d2cde5d885f317652cce69e8c2680db0e4c58089ab00d92cbe494891c822b1cfc5984005a702126a001c00500060452595c00319591d260018748964f000c82d4549800a000c2a44603800a000c3014575800615d2313c003000a189a072c005000603923ecc0030fb11b6e00280030db51fde00280030fed2c8e001800523d92c7e0018005243908e60028238929b0014001894c963700140018cc8962f000c002911090ab001400188549627000c0028faa9087000c00288428023000c00844df800a000c26f43b7800a000c1db4a27800a000c51346c7800a000c3634b0f80064b6a096c00302592c360028e4496170014a8c491f8006247a583c003000a56ba036c005000601b2386c00500061c323b3c003000a1d9a2e8c00500061742581c003000a56ca528c003000a294241ec005000620f2580c003000a449a57fc0052325) (ReplayFast.packedGroup 6 0x29cc4e888a51196109c6a283fd0dea24b44a98af30cfa228cb07834d02a5182e30587cc958b342c7c44abf884621524f3c88d0d9a3a5c49445ffac9e17fa4efc0af06f125663e592fd10d1237e0f280f902810e4e1a384230726439a2cbc5970b3e3d2a411cf2320b2358c46f4197832e358a2a9c55312b223922a9c8211046154c15e4959a3f609f247ec6bf1a3e27444658d45011619f40d4894c915305149fb48a3816205cc0a9415582aa254c54743f787ee2b7a40ec16307c11bd63668d45151d187e12390b28c371fec11a8e828c17158415e46099ade24a4af645ed8b9e01844fa45e3838a2cf22ead3490c1d164e556871a8b0f38dc6b08e5089d323ec27444838612120a2acc45115e914164c38a8e89ff062c94b44938d3e2472205c3731b2d0b662258606855341948228bf483eb13dc7a9413f81aa441c09f406981b201a20d9cefb09ea1bcc6eb412f8192145a094c87f06960d343ac800d2b9d01ae0808b1500d619048548c42820301ac3208c47002b0054a5740698782279a00ac01500d6190431e8c8b173206cc6218b1d009a2c54034860f01b201d4080812f025231143da85450b7a178c2c5857f189249643ea879b17ce4a3c03e829714ae42fa094c9df1886013410a873f03ea337c2ea855523c6164c7f88c330fa616dc2f98cfd025107d639f875f003e277c02682150a0a124c7f887b723c64adca3e8c49186649643ea85f3025304a48c388a2825f310c1248247188a448c5e741018c1e036403a89df1886013410a822b01aa156425e8e0b09ae13ac62293990f161cfc61985f3251e04041178d971476283c1a38bcf04960af479680f9223104066218c450f164a3c4ef804d042a0a5408087b7024e222c62484e70faa40cc7b18a3b11ca1fc46cc410187161822034c01500d6190431e8c8b173206cc6218b15163a134c267807501b201a4080804d025e04fc09d8ffd077e07248d08bfd179e2f9c03e89cb1c6d04be0fa81c903d204bc8d08bfd2a2e0ea464c8c4917ce48a403e83171b1507d65b18faf272604341e0819b038245fc205410181b2310c026822b02021bb4622878b02be2f3c1cc81df03ea3ebc1e08dcb17f907d6026812f052a32643db8c4883bf04ec0c380c682bf0efcae1838a80d32c7400a8c8b09a601d406c816f099e12fc03586410c7a2e64621804d162a01a408086ed02be0efc8ab415f84be3e9c04c87810622057c7fa410181b2077c07982a48143097c7d392e880d308bc32089df157e08540fc8249048e31145e7878b0e7e0d1c1cc80690fc21f7c48e8b0d110625ac4d88a3f06f6186c6cb4069842a08bc1248247188a2f3c3c5936d068e0e64034401580d619045cc8c4700d619046458b15163a00543c387b70f6a312462284e726ce48345fe839107322f3c8db84471e5a4a7494082bd2b864ecc2679010802b02840398b1d1916013431e8015266a124c0808542802b01ac32080a1186617cc039863d1916310c58e804d162a08540fa84cf11fa382c57087e7100e31143f894e920c2410c39f8ec3002907d631e8c8b163a0134035864103ea0b6406a82a885b301bc039822725a22b8456082e311fa161cb4f877905250aa631e8c8b163a01ac32081b303ea028461985f3295e277c03780731886013458a88a90c1e2f3c1cc8ae109fe2f3c58e804d0c7a3114b4f873f0672187c403847f0bda2ff20fac09715c21bb4404881d09cd028603981b3163a322c026863d23c607d4050903b1f71028631e8c8b163a06cc03991e303ea008483094af162a01ac32093990ac60aa416c84e706721f9c30580d5044e3b8ca09923f0142102a305cc43188a1e2c037804d115218267b28bce85b319044ef806f009a18f410a860d11522f3c37680a1002a01f421589a9150a44ac86142a980e6013430788fd092603543f3850505524c320fac1f52732159c73984bb092507d60268cdf2076435434641b380d6190458e81b307820efc5e782d903e917b683090431fdd13fe27f8c99189113fe3da804d13a6201456a84b9266a124a16cc06b0c822ff434b8b15042a52bc27f89df004238848308a7308463bd468f912a83eb2c540358641163a06cc1df8bcf068e0f045fe83910d2e08549b58c33295e17cc66b83fd1c4248346d18a7913ee1d3462141b38d2e2c74645804d162a01ac320863d042a06cc0fa936b00ea30cca5784d30b1217cc66b85450f0e1edc3da8c431892311439f8c990faa22cc9668a7906b2563a0fac5ed0c7a322c58e81b300d6190419b81f505b218248f184fe8c1301347bc8099172611fa16cc33700e601343da894f247e23f416c822705ce133c03d82bd09e6150c2d385ad0f9a311a0fac5ed163a322c026863d0f6e07d44e982ea83eb01ac32085ed19162c743db8c43009a07d417382d90426252c105822f08ce18f40d98b15042a311439f878b09fe182c25f84cf0c121d64454813f145e2f3caa3874501ba560a305c04d0926337c2828ccb188d17b631e8c8b163a06cc026860b231907d63db8339053106ce06c81931f5d01ae58e8c8b0c7a07d458a8bcb073201ac4ac8c2480d72f2c1cc8c25009a01ac0d980d90bda1ed4249854509de035412486f500ea178c59945ed958a30920d9cc2f07323094562860f0d2e013461182150f6a124c2a28cdf09de16242f682eb0366))))) (q (q (q (ReplayFast.packedGroup 6 0x30d461e87a30f161e845cb8c370b3a303a5a8c01717f630f45a88bd5979a0e7c4244b51802e2fec2268be501622eca5a4c3b5241915560e28855002e3fec5a484630b6a155461d8c350e56005c6618bfa8e5730f43d1878b172e1dfc61b4555987a20b45ea872b0aaa30f242ac5b91a5621545cb801717f630f41d98d25241921565a88bcd19ea30e461e8d7d186e2014395426387fa21541a3826299eb30f400b8dcb17f52d4661e8c3f0d8e48346af8cf5049e2d444084d7d99e630f26bdcdc3186d357e3958c3c9a570c4c7f14d09987630f43d487a70f222e5c6078d09186d335e1de9386802f30fc00b8cbd987a1cac49dc6c71093483461e4017802e30fa0aac313038a16e415e40178d8e055449d8847109223b461e920d113e18f465e873d10be1cec0318016997b055461e81e7102233d249dc93b181e36d45cb8d2b187a2ecc49d8c0f1b6a2e5c1d688ed1b4e05ec620493b987e30f461a87a10d8e155466b815485530d1c5094155987e05541548c3b186a32f46af893b181d357e1548c3b14d2357c5cb4d6181461f22470c8ed11c2579c9504d5f976642a461e4cbd855230ec61e87a10f46303c5348b9692771b1c61e88a11b4e19146208dbf184115566d38c40855330fc65e82a881470ac415580a3057a155498b893a8553310436382a89a3330dc1268b9682ab05545eac6c7187d055620a8bb30e1230f410a8bd5188230fc99f81551abe30ec2ef85e7254a215c6078bcd17ca3c6c03e89a9150a3464509889f0c8a1b6a6afcbd518820aa641682a882ab357c5ea8c4102aa0aa26afcbd5188223b41544155987a0554a6c886a90af10f442b4bd591d62f526a6c7db165d34f65209578855330f43958da682ab30f40aa82a91875055619e8b971766055461e4d2b987a34963d18c349a471b1c6d34ccf8fbe29c2443cfc71cba221c744482191d637eca468bd510420af2664cf5705191b1e61e8bb307520eb41cc83af172e2de43638bcd17f630f4664866b00d2313c5998c3b16d21e1c3da8c37186a088c6208df900d603f4712853496d319ac0348c4f16d12cce33587b71665313e0f18c4e999330cc61e8c0f1aee30d2363cc3d07522fec1cc8bcd07220eb45cb83af16f2333c03e8be508763d1461b8cb518761e4469c8a3119921b1c61a87d51a2b1d5c689c35f1169333e64d8cc903de2a146898ccf267623ac6a54d139936308433481ef187a344c61b8a83181e575c0348ca9186a30ec03a8223066e388c6204d139936308461e824f1a16303c6cf87a11869342e33481ef009a1ed40348ca905be01d267fc7a71b3d333e61e82150d723fec62088c71196105465a8c3b0fe638a461b4c9b8cd2409a554d34b22a926ee19e85d68f3730f43cd8cc28843108454746218c4230f247bcffb11e91eee8ee892c86a33bb41a883768f5b3bb4120457b907615ec48f4797897e462a363c73f186916aeae088f70ed61da40fd8aef11f6475c8e5458789fe0f7a177d0ad193502c60588c3d07520aa664c8c34816330f410a858718820f2415484671d82067c76883eb0752240c6ac80b108e6227c1778155a15230d2058c3eb069227344e5899f13760d9c1e7947305f206ac058817302a90bbe61e82150b0e31041e484671d820aa40cf8d5912063b4461d83eb075206942d582ef139611c458f82f512ba264436d83250c92016c0ee42ef87d60d246b689bb06ce0f3ca39811f05f21b1a0cfc3eb06920ea45438a85151a267c4dd89111c6a0d9c90683cf28e611cc554847104d605e4177819f0162357a2c3cc3b079230f41d485870d72333c61988e70dce3fec610889f241a19143c38c0f19fe179c1998303172e1c463cc8c368b0f30ec1e48587039230f41d4889f241a18f42d587871866239c39d85e7181e1e5c3d686450ca230dc5cb8c210f762de22d5c711199d161e1f58c3d075248343c38c3f00fa272c23c831719fe30841e48c3d075208542d58c33199e1ae444f90550c7a2de431a909f01ba161c5e645ab91ce16aa67fcc3d075237a444f8c330c7a191432488e7181e2de42f38e0110d620547fd93110579337e4c88324999f333c61e8be50752119c10a889f20aa48343258b79181e337c4cd8d1f1206310429a881521de33d661b8cf38f1630d266fcc3d186a33cc3c58665186d333e6678c3c99af201c61c4ccf9bd23082665c2d10e912d6e5ad8fce9993401c8d5933e998730f490683a9176532f66f38c38996330d40108c5a995f20144334cad83863b9a655c04d05260aec12482bd194703543824c9f8e7e365c93b873099372a7438d4123869a03840658122914723ec57584c30ea9167e4558e211b3a0ff46d1905306da220443a834b0cfa19ec75981730b3e228a648c87d1a72281c65e91789917067415e4c85972e00845d34b5ba67e401c473880716b5320633084f50f62396c78781030c6d1c2e1cf84231902360c385889e99032a34488889f0e2611ca63dcc450c9e49443258b7f2406305240fc81f1ac511ee224844b057a11ec0319302988f0d1c68a4c23810e265a0bdc5e70cce56047fd8da10e760cec0f3817a96cf41546224b339726148c15e493d87823f0a10bc33d1905001e45286f5127a254c8ce8a7d144a29cc4e88a79133e232c2138d4507fa228c003834b02a60d9c1b2867f01a2085c17248a3a33a) (ReplayFast.packedGroup 6 0x99c7ea8c752b8600fc0818b87057a30bcb0686490a05099e67e956d0ac2566209dcc091f962f0463a83e9001e00847fb919517b614ec09d840f16aa01bc0cc87ef1c0a31649d1826704163d943c58e5918c5099e0108ff72ada514c677413b827631d443780c701ba38ec4d489ab1ada27344e3847108e6227c906826b039218f408f8787174a2e1c0799107185e52bc32286a9169e307490b860f0dda45d47da413b98ea00847fb887b10de48341b3899b1ada331c4e58377218611c4239889f045e037413381c9023218f45d28b87027a04ec14290b3018d14ee0ca8a6d2c220f5c3e5400f80423fdc29d85610f8e1f041f39445001e0af2245c021091514ee34a80211fee14ec8b9853fa6d62d1a29dc2ab07ca0ba43e7451d80423fdc2b18d270d264dac53585b9055653a417483e3232e0c4c00c426580423fdc0b0868904ca2b54674426580423fdc28e81690d12059c13280190626542c2c8806326ed09960108ff70a3a05a463a8167134e485c63887f118b21a240b08c7910ee085440c85b718c6044c57284bf0b1a01d4a7482e305ce1f4c3aa8a2f1462340c52b876b1b4e20ec117839104ca0a445d2451d8d1200847fb816702c231e443b8c75056633f43e787f1134e1f4c2c8806318e201d49bb8c59242e0b9cab88cf7045e2cf4b2f85ad18c6044c7a38a3b1cfe28c452c87551bf220e425f863d0a2214ec60e45038a3a00847fb850302d21a2467e45038d6200847fb850305664d3a281c51d18ea2e5c604853f0ac21a5436f8c4d1cde2e1c06a80c72b86140a29fc0211fee0af41588ab913b514760108ff70ac614fc45d80211fee003c69380211fee2b447ff94cf235e147415582e906260f8a45dc56300423fdc45d8b971a4e1bcc97d82b11faa542c3e8806317660f8a45dc56300423fdc29fc16102ce2984499434380423fdc0b4816118ea0a0c56092171bf200847fb816102d20a0c5608ced0ac6059c63a8cf1185e22ec96e94af0c8a54948d78c1d1c0a0ac48f1824b009a0efc3e8853f068533c62b18c752a9a18c46268ae50c96133c60e4b9780423fdc5cb80211fee31d4349855b19e24e0460480311781330e0358df8997b01ac72540c1856211340604c41967230ba61fcc0716e64e4461ec6491cbd2a463c3824f17fe1e845488bf69877312c6038b85177e31d41d3938c98730d3c8bd8e50986f4d043ea93728a931d0c2a44553832e154a61ac07d2bf130ce35f888d25bd308601080168d071a0c34c867e919f36244674c0f8d9239e25fdc34716152f9635f93b120f12f569d88a84979b1f4c2a387f48c5b0ac404d85812d05120e241862d07c52ece81a91da972f1abc9b593811a412de60cc841289ff083c27f8f6c96bf5804a914b5b9ed222d45da83fd17f92d46367888f1d651436286862a958b2b147624b039f3e01d237ac88d1d2e1bd2003c88d114e0ff47108eb31d4e29cc3fe81d71a3e001c23688ca957707442138472804f009c014836c953303441b549df8752468a4adca7124f92426672960305791b1e750809b2cca1f2419f895910ca1ec498540b38166277a006c00d12b515ce2b984c88aab0d3447f445788823d9a00bc017121230dc5d98c33187a115c61a85550f461e845cb8c0f0cca41545bc4457802e30fc363845694a71054714491582f20d9a424c24f1f8e1e669528e288e57085440c84fd1ba61dea388c5cb20d500e647480391ac620548df403991d248e401c44b99a2e33541588d6288af30f4610806b1a510c0e0c5801a816301ac44f4017802e2fec1818c41176602c45f2845712e230ea181c30318690c3e494891516050c0e61e8303181e1e846918c3e860730d461f86c7187a35ec181872b061e3a8461c430f8e5630fc3d885e7002e30d45fd8b971872201418787d326f50c3e61e929917650c0e61a801717f62f3418187b109710c0e181801717f630d425c8bcc86070c0c2f38c3f061e3104473880d10c63684171886a8c43179c4738b5e8973188461d430f802e2f3454c830f002e30f45fd839f06063bec61082151576227c30c8bb32cee180a187c01717f630d43108c3b16b630f41cf82151576360c4248a851a722ecc1a38b130ea23f4a181c01717f630f410a86b9061e1c44610872b0606310499d8c3f0d8e1e642f38909186e1ec461a889f16723a5431e8b79172e3ed40268bb30b6a35542a283fd1a76010c25c8a99156234dcb20493b81aa0f1a484cc3f0d8e30f467988488f3330fc3638c3d0e221e6461048559212294a181c7111842005c5fd8c3d10aa2f341cf83030f333eec6074303987a3fec39588e70bce0c0c61b923d172e1e6400b8bfb17aa215639588e713f630e2395ccbd187d1c469a586e7188230fc3888c3b0d8e30f46d38dbd193a34646844711987e1b1c3738c41267a005c5fd88550d7215543c38711179a2a646c18a85151a34e4488872b07fa2eca3cdc3330fa61c92395c8b508e21f4c18b872590ca1c9443347118aaa4d2c187872b187a4ffc1c78b9704ae1c42395c55510aa18c43958c348b3b4d3427fc4ff07cd155649d8c3e861f0c3c61d8457986a005c3cd8bfa861f155461e830f11ae115c5e6859d181e179c91e8303172e534461b459d987a155418786e7184230d422b8bcd002e2fec1cf87a11bd90c3e2aa830f0132071442a870716a2)) (q (ReplayFast.packedGroup 6 0x2efa141c20d044a201c8858c0718962e8c62b83c90042005c63a83ed1a36099653c899f290108961df87b7009a2dc2037cbbf0692003c403910b18ea525c010820d207e22dc53989d114f2267c0448a1f1396301c6258ad3105a005c5c2806f18760e9c0ec935f1c721ae420c8da308f238f4172867b0bf2315c57c8219064a23fc4ca420d91ce27ea044c021001e34e403e8bf112e240fc45b406fa216008400b88e519aa236c20a8bf111ce30ea01fc02108a20994112806f09fe029c1c8808918d20ab4634802108a20994112806f007e13fc053820d054e0224029818d26260efc14194c7104a04242dc91c911ea1a12141c0a7077e11441818391274e3b5c0e18b5d0d0a3f2c5bc88f5113e18f414142ad9db20ada142cffb29890896142802104ca114404c859d061a3354112878111d61c8c38f8309055a0c0c30783212b8612dc89c82f686430a14010826508a202642ce830d19aa08943c087230e3e0c2447583030c1e029c04a92dd16ba0f1c7e584d505ee0c1e3da96688607552496042f78042099422880990b3a0c24053839101120bda112c02104ca114404c859d06120c3466a828501121b9c47a8ed926390226132897108a20084112806f0606204c15e80f9020a2c74044430380421144132800f18d6089403784ff014e0e4446c830312e2005c66a910b0386358c1838109016229e41df8c5718c22e8c5df8a331b5d0896181897108a2008404c8285102a16744748cd506121e0405380fd072208941e3430392e21144010880d19aa070c0cb87810dfe01bc27f94e084cb11441c783890722099412b8c69060625c44068cd51ac602c2183c8d916b50c0e1328451071e31a4127838907220ade15c920c84cb11441c48391071e09941238d5c84cb0adc228838907220e3c12d826505ef31fc77042b788a20e241c894051ab90a1604a809908a20084758935b061a1672141c097195a183c2f5852f0a620a4a037d60900de161a132cfdb12e211441c483bf071e093c1c8822598d2227c9068fdf01531e2c63d406fac120adc0379296807f4eac01f40898042114427f80a70722581a01fc3df06060f9a007c00f210a00849f8400f801e005c4538c590112003c00b88a7267e00fc40b8c6318ea201c64e8f6e8113003c00b88a7267e00fc40b8c6318ea0bdc81a8455072202245ed838901f204145c38c2f0c92392a044cde318e900fe05487c9001e4cfc17b8225007e339c6b18ffb0b621bfc22a8283044a003c99f8017114e31d46b18ffb00d60bdc6698c59015237e472582651aee491c90b8c6307223074754852701110a0e46e933e807f003c054803f05ee099e6b087ca844b003c11288e5267d089600780a90f920bdc3e582b1267e115415e8017114e33545ed8c75088230241cf85af18b2236c1128265802e229c63a933f1932227c7b788e7295d08964378dd10c6502a60078017114e31d417b933f0152485c112845119aa0994957818c84cb003c99f8017114e31d48d58e052276358c66142258152003c00b88a717b631d490b8de32419063646e88f711c904ee91988f71ecd02a60078017114e316463a82f7267e02a41b7845119aa1e0c09d8c6302aa03048e68cbc82ab381463a413b801e005c4538c75246a3812054c00f002e229c62c8c7505ee4cfc5ed80a912e2381c6698c09073e227c6bb94af21de3072054c00f002e229c62c800f002e229c63a8c630f162f6c56082f7267e53445d280a911d21104204833d11c21cba054cdcb181100fe0078017114e31d417b933f056615645aa8af517b61104604803f1eb22ae462c962f1c0a14e4054403f801e005c45382f7267e15645ed8af519fa007c1598ff5108a2d542d3800f267e0bdc2209365031a468400b88a718ea302462c962f003200fc4298581015308b4631403f801e005c4538c75267e416473e806b1c96318a00cc8e70e71003e0108ff7001e059c00c8169056600fc3e887eb16aa33842b088572b32118a01fc0211fee003c00c8169056602a4344803f0f9d02a60108ff7001e059c4d380a9003205a445282251cee05840aa9525057a408418982e708263d72054c00f04ca00847fb8167134e3dbc09d801902d20584338887b10ee02a490b81550fa61f0434693e70b7221647ae882907d20ba41098075198a37e42c78a370c7a269430780c906d64c020aac84b240201d415e900d204104ee63b88a518e900fe0108ff7001e059c4d3801902d219c413280632a6622947ae82e718ee08945d990b30c3e302c12a8c8507660c8200cc021003231dc33880a90d8231e41129004803322940108ff7001e31d40b0826505062b0490b801f19da0d0c2b181671bf2483401f8391055629ac2dc81550032489cb41838d26020e64b1a40a998b22294658403f80423fdcae580211fee003c0b080750c7a158c00f81670d0e0a0c560858f2022006415896830fa2044ca2f8155244e0c1c01f88a50c1e0f7cb08822b1c0a44bc1e08290807f158c03a82830b1e404400c82b10fa205540108c79044a02a2007c51d00423fdc00783e5055617a2007c00f114a122c010800f114a31dc1129528801f31d40078c09007e0ea45e0403f807e003e00780211fee101c9c0855b19fa14fa01fc00f00423fdc09d8fd504ce00fc063819514da58441eb844f0c1500fe0108ff7001e) (ReplayFast.packedGroup 6 0x3c5ad43b388a23554295439d82160bde099806b0082119c17b8ea128e10bde233806b1fcd042e1e48ac102de1f9c3e981330082003c4038021002e20b46258c7518ae3da481f8a7914e629f453f899f1a86274451289110766042c438873f0e8231841f28c2d090a0a9c33e82f70f62306ca0c85130b8e27b217bc021002e201c0078c750266010481f8485073a0bda1f2cc57105a201c007804102662b046258c75004240fc00b87d31ed229e44cf8a7f12220ecc085873f18c233944118853079718b46ea82bc876705bc01080170be630b41c0839f97b217e42fd888115a6119ca4b8bbf03120e6c5948b0b043208840ec820d95e63afa085cc750042005c3e981330082312c7b48a7313a229e44cf903f18ae003c085839f278e50741068ea107d22e8c5748bbe873f2b04403802119ca208c1c0885328ea37543169370841b008400b8485278e469433e410b98ea00843e98133207e2b040078807259a08341c0810a8707358c46b8f728703335425c8a771ac5083663a87d3026601040078021207e4b3400b8c4b1ed229f45128a7313a229e46a18a3318ae0f24560816f0fce201c6168485054e0e7433e80bb041a33547588853177e0bdc63093471b5e306c5d183810e2a188c2b584e313d90e0631e822516390bde5df8485185a31d46258467001e008400b877b09ae3e041d98c1a841b31d43e98133001e008481f92cd02172f641a38bbe8083003c09988070042005c0208c0718ea315c8858039041a30b463085f30e7e042c3e98ea9278e40fc47192cc8217042c0208ea9180d042e0208c57180e0834630873f0042005c01c8c2d0be6201c88593c7001e04cc47189f913fa44d415340418266010417b8bff073e042c600878b0702330c4038cd51ac60304a2d43818f1651e4906410b873e04cc17b8041100e042c35c8a4b19aa3d9ca3c872b1ee1042e010810b05ee2ffc00b83810be60e0c5fc4381900e0104b32802102160bdc7be813318122ffc0078017073a0e041d9c6b71cca1ec480b93231ee24dc427788e502c6070c40e92ab018d0e7e17b8bac873b33f45e68b54870742e41c0cd7717ed0bde7548040821701040998ea917f901060998041007201ac106838100820834099803900d6042c9048bea82170834099803900d6008400b82f70be6042a17bc20d026600e40358021002e0c3417b90690d7640b2186cc631c96316217bc20d026600e4035880711d2003c10a8021002e1a6c17b8df9143e1e1c9bc8715067a4f5217bca070cfa34e46488d1b0796283a106c03911d204cc40383831cea461437f40418266083460082f702660834600802117fa3df45ef8c0917fe003c40380170f0e1e8c3d0877b1cb22e445fb84d7049e42e45e3806b14962fe42f988370082324450042f782662ffc5fe8d771bf22fdc85c806a85cb1d0441e420d97fe08343c5920d0f161d7c5fe82e51ae22fda172c391178e0b945b983af17590b9666180fd1d26427c90184ed1ac614cc2e8420d97fe1e2c906836f031104ce40388e711ba25c4099832f11ce0834403872705ca3004099880711ce41fc197820d0e4e0b945e98c6105ee3fec15e81b71d5a318409c88852ac50bde40388e7252a04cc40388e7065e083439382e518c22f4c1cf830b0042005c099880711ce41fc61385f318c2318c00794450fa21f4c2a3889f0fea04e4ab1869707390b960108e7d038a3fec59e830b1c7e5a0c25d8ff482671054197880711ce41fc10693c70042005c3af82e51ee2003c17b85e702662f644718c2d180e2fc462b85f30e7e283c4d789a929ae0c845c24133900e0834473832f082a0b947b882f70bce04cc3c3878b10c621ac62c8be917a22ffc3e98317073e3232099c20d065e0b947b88133178a372c5ef4133900e0834473832f20fe04cc1868bca8267201c10688e7065e10541728f7105ee41fc01080170be604ca1cec5e711ce19b439e873303d63fec56093ec8267179c007875f278e04cc1a78dcb17fe1cfc50789a9187e19b41a18c8f19b22e421a1c7b711a504ce2f38bc7241a04cc18183218f6e0134336926085ef41fc17b430d9b962fe217bc021002e0bdc087800f278e1c240c4830d06422b4c4718c2d1836301c5f88c7518ae17cc3c683ed0e7e400461c8a0f131e27dc11e823b01d603a44e58a2f137a48ec1e783d1029a0d0c4ae891d03ba0b042374343930a23e441892148643500c9e3889c861b2f64644940311410bde17b8303a7222f641ce8c0685ef0c34777800f22de0bdc18193e518ad0c3677785f3185a500c83743039dde0bdc4508c5685ef3bbc39f868b11c630b466e8b8485cb201c8ea42ad985a306c5df8ab518ad0a9e0108017185a17cc242800f18ea40fc33d42838042306c6258c75207e427c63a800f06de00e460388bd15a61ae46b18b4b05da2e8c5df9497116e3a9c1d2808914f2075c0e889cb143e267c2e387150b8224a4491891d1386423421c928a832f201c8858c07041a18f4141941901fa18dc84f8d63032e2d2c6308d811746542c5df87d3215e315a141c63d100e008414180fd0c6e13c4276827d11ca0e3c6b1830910890a0e31e8021002e22bc1e488072216301c1068c4b185a12142f98c570506239446d8c7504fa40fc1f68d1b0bba29e453989d10cf6151c2dd84f318c2507439f89f70692))) (q (q (ReplayFast.packedGroup 6 0x1bc0cb810b02660104233800f100e00840448309061a31d462b8ba3177e40fc1cd82f717b22d548db845104b63c0a184c021026601040cb806f08ce0c2458e8537163a119c0078c4b18ea1214a4b8b85207e27aa184c2610042005c0998041032e01bc044941d08ce003c403882d063e312c63a8c57185a525c5df903f0e7e17cc45b8a7914fe350c4fb891126d20d241848c1b17e20efc3db804d0cd62dc466a431f826601040cb806f04590c36035822885af2f0434d8bb48453227c054ce4b2101024e20081d71d4d0226630806b00622ee2037c10b01120b5c03781330082119c0c4920d04521e2ca0180a9012508a6099804108ce065c037808905ae062444f810b188a2ee47ec864b182a02a6ac28534811301bc1148197026601042338089031202a462c827d9b86318a054c467031202a410a800f0042005ca8b827d0d36346c4d489cb14f2227c4cf863d0c960a945f58bd317723f6460a8e51206238dc026908a854b119c0c4800f2a2e483481482150f16500c5f4831f17a2024c8dc8e510746032406e81c9054902a66218dc3188902260548c4301122ed2054c4671cde02a46288bb716fa0ea49019403241902a62338d7701122db49018bae8113119c1d4803101524832037c22904c2065c099804108ce003c0108017105a312c63a8c57207e525c5df808913960c2416b806e8613119ca4b88b714f2267c5df8c610e7e2b4ca3a8bd903120d1c4e389f7043208841cf8af303ae3afa16bc229100e33540608d6280df01042338c75292e2efc04489cb004204cc81f8c57189608a40cb800f002e20b45f882d700de0c0e5a5909e85af2fc42339497116e29e44cf8a73177e318439f8b4317b206241cf841707f50a0e01080171ac60e0c1588ce707d21f340a288b70a8e36cc33f4229900e08a414192af032e010401082d705ef119c17b82dd177d0bde23382f7206e29e44cf82dd18ae33045f842f798ea361c62c42d78042005c099819705ae1a6c0aa42d798962e645da93792af10a0e114810b288908a60cb88071ac623941148283057a070416b95bf0f790b5e403822902160104233802105ae4cd4039857f20050b5e403810b0f910a0e0cb810b0082119c40384f10b5e16a43de87cd10ce0b5c2964229900e358c472822905063dc4085804108ce201c3e4966506050a0e4038d6311ca01042338283100e23940cb81330082008400b82f70c750c0e2d3852c85ef105407e82f721b64ae2114c19704510bde5d18b8507620e72141c72908b508a63de8d630cba18ca0cbc10b100e00840cb8b55013608a46728d6327920f2c66a8e431c7d08a60858807032e2d54133809b02da151c099800f004208a410791670f6638fc12c8d9107d20bdc63a903f054e36cc45b42298216065c04d880716aa05b40208467004239943d8901723a213bc7b893351f962072107c5ff0ef5065e085816d0a8e201c3e58133008200840cb8df70612083c0399335216e405c3c387b304b208a4a0c8df904c909f669c8021002e545c68d8be70a3e2ed2132c02118ea2fc481f82a71b663522114cd6323f223920cbc133008200848da8e590f0e065c63a8c5717e240fc5d182651a91065e233945a826b35dc60e410b8082119c09980210fce042c09a88cf10a6160472c8df719f504d608581330082008400b8135032e2c741d98229061a0ecc1148b1d08ce1a6c56e8e6f1c962dfa114cb1d001e31d45f8903f170a12141f689ea832f008400b813300821f4c085813504520dbca0e800f021e08b45698c4b18ea315c5f88c61207e30b42428381032e0fb439f85f327623a9c53c8a7313ee0d4c50081d106aa3e1c82680ed09c624044a4422d80d637e444f83a908ce4cc42a64229845201ac1f24229a83a003c63a8c5718c240fc61688e30e7e064e2f992cc826b042c560816f0fce1f943e981330082003c4038021002e20b41148135189631d462b8c61207e0e0439f8a7914e629fc4cf891103260e7c5a1419382162fc462b87d30082119c0998197177e0a0c8579203174504d601083030c7a04d407e8637266a1f446fb822d213e036437c90991b1a064c307422d89e209f41c7413582de003c010801708260e0453c8a73026a2f145f4822d17d504d64cf821508ce0fb42319029031204d44c7920d0872532c628874d1de1118e01080170bf217ec44083ed021e119c0c49515241a0a8421c8c5117a62c2c5dc44398f0e0084a01878b266215e47cc831f23ce0a6c7fa441398b2318c1168bda86070f9407e8f190042427c6fa8d6311ae4cd450b838e845304cc02087d302160ecc114830300de2fc2181ce6f16fe0c0c5be43b39896310c6228b7b0f162d22181ce4b0f1648341d490668453119c0108017060608a45b792bf276239bc4e58bf1257a2f62181c46706060e741d98fdf241a103e3c591b08767119c1818e8f073b312c63a8bf1271a2e121c0d28d1ed22f9a085cac1008204cc403802102160e7467288230702214c1e583e5076618f437c90570c6618d47f98d8109ee33f488343b3900e24221cec10b026601ac020839d07660f967568bd11c962f4a1d9c39d021604cc03582150fa6010423388070042005c66a84511d6246dc35c88530766104c1f28a791a86227c1c8838901ba413420744138266042c035830c881f3094725913087cb) (ReplayFast.packedGroup 6 0x3252184c37d18022ffc39f84bf175a301410a83091e0228bc6758a7b001e30244c7835711691a466ed8930861330143ea830887bb4174605400380062102194c3dd06510e5645283948a93053c2a440118d760042000c34b000101be440806e81271a9404945a9887616a213acd6504e90a261448c568d1f51bcacb426796aa099a338c6710e0d1a363388702803719c400d401d8ce200722b2c6710ac9005e34980168d171a4400b416982d2005a2aec55d002d1a2635780168d0f1ac400b416182c2005a0b3c167002d1a1637980168d031b8c00b46378dbe005a317c6dd002d18b635680168c4f1aac00b46238d52005a2b0c561002d186e37780168ac7158c00b455b8ab6005a305c00f197117fe0078f9a8bd3003c45b4589801e3882014c82d18fd000e01480028473225411c44878b12121a2f1c8930c4d0e56111839480db108c0364011914e3e02000c001002101be43d806e85530e6415445d18862186a246c66b12c101e624680788b77223441a45b9911e4a6a2d6d0df164516a61de902e8b4f229c3fa459d914e3ca22c6d5c90ecd161e3cf8c368b031a6c619456b914e2f921fbc8ab0de90fd61fa83f68ab322ac4f341b3836642522a6c66b172514fe47689648a770f2464b45398f6225f211bc88d046d14de1d3930e8a670eec9624531914e4602297c891160d14b64478aaa8a571e9c317411b87521d12072c11b01c9149e4468cbe8a4722ac36642e191d60b8228fc88f1e6914767ec8c60805700ac42142eb8f6a0baa289c8ab14310aee3da82ba8a07512461644ffa6964e7a221c44325f112e69528cd680d319ac03444b78f62274a245c7b524f111d64488b2c88df23a44b944698cba3c52231c80f253d1186031901c82d71ed40b543db91d20f6a22dc667195100f6333803c808719a402144598f6e148a196c43d065910e6640924485a3492c63a40a38566028a05cc0b918ad04e609c8c6083ff0b440ff44138a0e4892207d1e917b1078602081e087b30f6461644019f662fc21fdd067177d0fb6ada8c1a87cb53b462b43cba94a31da1d9d56318c10ec69238c74870f3f7c62b430599122f6214bcc93177d03d607a8ba2822b0624825824b07224ea2089c18920962eb41d78b730152301418f8bf9049601341be854d0f220e449d4952921a60e1c20a83051e660a5c0898017022a2ffa1d1c90512f50df65d683af16e602a4825818907220e041be8bf68703013433688df07010df61c8818920962eb41d78b73219206248258bad06fa300a1cec81124690df61c883af16e6371c283839d049e0df45ef8f452c3634d422e93b51e62459c27c8cfd2b850df61e4837d1e890e766e38bf9049e2a449f083811b3e2fda1c0c24f009a0e72054d04b03120e4400a83a9075e2ff45b980a918020e04602839f1d3a2fda1cfc04d0f6a0e7a1c0c189209600541d480a918023a8460142f7a6c2178c17b41a383462532054c01507522ff4054846117ed0d56346801684531a3c00b40a9802a0ea41d78b730312412c901806b2bc50056825818907222eb45da83b516da0e040358bb1045202a41aa8baf009a0e7400a854c873b1ed469a839f2c4e2b221c0d04b03122eb41da8b6d005a4d821aacbb5058f35dc5db4229a0960624127854d058e412c0c4824f0a9a2eb41da8b6d0c2201ac00ac0152bdd02a6114854d0c8202a2163ca83175d08a60c483a9076a2db407c904b072234d20c1c695002d00862278388802b19ac1148bbb008254a45d68215031200545d580210306107400b86b91d8a33445d89155176908a65dd8bad0312412c3db85230a9a0984114401597760104a948bad0612003c825804d0f6e09840c48391058e2ed4901801517622dc48078e531b1e1fc4234846d1d4e0b5c4b68016858f2eec02095290312412c3db8523009a0e4418f88df0bce3ed41c08bb1133a43cc27585b5073a10547629589002d0086010818920961edc291804d042a0e441aa81830d72427416388df1f6a26742d78dc886ab2eec5d6854d209609840c4822986aa480c00a8228873f093c70982df23ee3d121a9c3810312412c5d683b516da2eec18f8bb10612003c2a683910042005c0208ffb19aa324c5de9137133a0e7c3368352873f2ef41cdccff175d0d4e2ca8bab063e2cdc5d88261042a0dbc02685db073629e45398a331a8639fc5db87d51e020d4c25f853d09ae365c64f822f0da227fc1c54355870206248258bad076a2db45dd831f17620c242a68391150a2a3469c891115062ebc026866d11be26741aa80411ff633545de839b964a2eaa1aac5db175a0ed45b6866d209601340c48bbb06120e44a9483552076150c27585af073633f45cf439d83120e4457a8b9e87372eb45d595172aa610743b086970fa61ccc39a88f10392219c18b8474870306248258bad076a2db418f8bb10a9a0e441c08a83175e0134336835511be2cec4ce438197762eb41da8b6d03120e4481a84591e550d563db9300863f45549a5824b05ed0c265e08c750752302217bc0fd077e0e2a132c8ad119508b68838ce2832f4834207889e806b3a1401a8a8482670a4c1e0804a8217389428740899f263514494406f8cf61a040d592f68083065c037810b026601044038089045a1f242af8547003e003c0108c75054e099481f89fd04ce3dc453e8e6c8113)) (q (ReplayFast.packedGroup 6 0x8540078bdb0e8a2f3c08d81ef11da1d1c20a8f1d10ae0f2c5e2872f00fa2a146fc88cb0c7a552a3a2c07b07da2f643258e4a8e770f9439d8bcf00f60fb46bb8bd88e772f6459f818907221cec198824d05224d8c3b3874506f91d9e04a80992cb51d160c48b3f0662025404c847d04a601fa39dc07b07da2f641f287a101b6367c6fc83d90c7a1ce69a580570a411cbe1f48bd9042a1a5c0318bdb2c8e2192394c00f1eaa2f6a393ce9d179d05060a088610e6d149631e830526961cda0cac07b07da2f643d0800f17b61f5445a8a7b1da6367c6fc8d7710820f6431e8bcf0b7a4d2c39d407b832a01ec5e941958a4a06543af96348e2b01ac64a407b97b2036c03d8b3f0cca01ac2928385032a180692b83e48a8715843e4452583122cfc5ec80db06220e4403d87b71296013419e82990416150c1f285251c5d0c464a587b7067a0c4423f880f05d5149602687b721e61774175852517a5150e0268bd90c7a01ac7cc813e8a4b392c5ec44e980fa2f1216fc7b7067a02642ee92c908fd06565ec80db167e06241c88195067a1edc4a588e905b238049138f83167a041c92d419598422f6406d807b179e2cfc026850717520854553818907220e140078bdb0d36065403588990c8219945e9853507ca0cc43ea8cdb26fa1cfc53c8a7b042608641ac8e7f1da60a3c9668599045e17e42fd825f89d2365a0cacbd9070a3a341f2407b967e01345ec8189072207bc33686010a86050c38a85e100f62f74475837d093a0cdc0ca9381082101ee45e807b17b2180459f825f154a58d212fcb3f009a19b41c8818903de2f642a185e10286149416f80d900e901ee59f818907222f6430085430bb601343368dfd0e4e0af407d807b0e56460c12f407b967e01340c4866d17b2150c2ed86010e4e0af439487b504921504267807a8e532f6430096348e4f0934b1a454381b6180459f81890cda0e4439383cb0a861ca412696328e5301343368dfd03de1ca40e1934b24c51ca6336804d03de050c39496350e5719b40f7804d0cca0924277807b24c5150e336804d1bfa54145e987b5129e150c6aa8d0a8e4f036c0c485771ff64ce238ac66d07222cfc026818903de37f40e092630cca2f4c393898b0e291c9e0c485db0e4d1ca6336804d1d3e453a393cf1d0e2b54141e5460181b62cfc0c486af2bae2cd4300894a8e0f058400b47058f2a1e445d14703875a03d214bcdf9052e36e437a8b7e8df330b41d78b768deb0ebc64a8b828de7556cb1183888ddf05a434546e3857a204489c44bd89f612f2316c6270c5a01d22dbc5430b6e498236fc1e710211b764768fbf10da215ca3646d182ce1a0434546cd8bbe18dc39c46c1882a32d231dc63b0d8218ca1cbc39717091b0633180dd170a0e5c1bc41338d721a2a048c33d0266024235dc69d0d151ac621d828c88bf528c6d683bd1d26427c9f1845e8d5705a400b469d8d0a186c15e42c38426087c1618ba28d330eac5c2451b977e2f640c48ec683af2bcc49041d183ae074459743dd977e51e48a89235174505ae355816b176d04eeb45813a82d72efc1ee8c99002a08b45d68bbf0722062482583b51e8a2db40b592cf264d0f767468bbe86a71b9c02b8ce52cfa0af216bc69905ad00565df822d1776146c1c88189002a412c1ee91fd06a6235c959451b976e2eec0208bbd19322efa275cca503e90f761168bbf03121b841a942d78d3a1c32116c4eb0d622c545df8bb50d522ef474e8baf07f614d41ee86bb052e4294198804d177232741c8863d042a30845db94cb001e2f0416b8cdb26fa499c53c8213097e39fc28d828f045e365c26b853d045a4adc25e46bb8cca0ae485246b1977e1aa498c8df887bb13ac1ee86aa8d5f036c65a8b3e8d571aa45de46478c8e3fea354c041177515de59f88eb08920cc41be43dd888e20b45df83dd263237e42bb920c87bb2efc0358bbf105a37e41ee87870f520a5c1c8869591362e2a2bbc3fb0722423a279ce9d176913ae6f38bba87bb227c5df437d8722466c06d42bb875e100403e8b86827b0f042518195027908ae12a9206844f20ec2bb883e821b2fe4603863d00d619242f38b73166a01342a284d3022a4d2403a81eb008603645b1873503863554086833304560aea08acb3509e601342f38f17067232ac173822710ce0354382881082272eb4054818920960ebc5b9811501520624825837d175a0ebc5b98113072218441ee8bf70f6e013459a866d0bce49842db84eb201243cc2a6934926a11a46336854d0b67188c9a843dd86fa5242089cbad075e2dcc82581890152044c08ac31f17f1044e1be8c0102262fdcae28c0482272eb41d78b73209606241be80a90722045408983dd15522fe21eec66d009a237c15e8695097e1aac6008c050f2208545ff85b30d22302c1ee86ad0c6d1a4610a8c01180a1e445ff85b31ff656ec34845b38e7e16cc2d886a90d5a302c66a8bdf001e30241a487d514691ab65378e811eed1aae2f986230c6e0d54354c56118051a5630885db0a7a16dc27585af20121a442f983088d2330045ff873f180a08541ee8c0b19aa2f7c60486910faa1a4e539806687bb30045ff8c0514de28fc5448f770613188c1aa4115831202a45d683af16e619b41c8904b009a237c1be8c01180a135c9028bf90d260c2429e85db057a04541ee46938c2a) (q (ReplayFast.packedGroup 6 0x336c34d8d2d14f229ec53e87f114663b4c5128e4d062e05040cd8415088211245f88049294e479c0a68c6102a2053c16085ad0fed066e47284990d723fb20a0c7e92c5e0ba4208844111ca580c6b1407780fe15dc1c88189167e01dc0a08c4b184200645df834718de0f943e9800f18ea336c53c8a731466066c335853c83372efc1a3800f18ea3084625869b0336336c53e8a2514f228cc539804d0a0e2b4c08784970392078c24490350b16184433288e528ea318435c873f26fa3c0438b92cd043212ac32b85fb11f228222c5c9d1001e308461693c7054e17cc2a3898f0e7e2b8463087b51c5d14f6610804d15e214f461693c724c617cc22581c3131e3d9c39f8c608a7b013463787d30cca31842bc85351e0251f4a9584bf0a7a18c4929419b98421d3ca3a8c610e7e4b342f98c2d254614d20a0c04d03de23ac336847d0fd2288ca99814080ef2cfc2bb8189072201dc0cd945e817f1cfc3f9907a80ef062459f801907ca15dc1e594a3189601342838bbf068e31bc56987d30722003c63a87e928be1ed43328c2d090a02fc33586f1150a231c6e28d8f0fe22fc420a8af500ee0a6419b87ef0b1617ba378ca311a72283c23588b52b9217fc2fa806106be2764264875a817f121461682231896141c1a38ad3072221f43a087430de234e49d8846b1e0a22d4ae485ff12421a5c1b0866b11fe2dc434580e9028a02fa378c87d14022a142968f951b1e443c496837109672774259862a8bdf163c2a2457f946234e468a457787ca00640c48b3f07220e641c2816b0aee4c04332819b00d6495a0cdc665009a07bc3368eaf24c639a40e1819b00c646cca99419b8f6a1cdc39a80790bc246cc3f740d382c23d640cd80d30ac6005a2bbc38507ca1bc41c88189167e08541c28019073205ac5e18bc126320fb40078e9d176a07bc2bf85ef260215dc89488c919761ae420a8bab0e6a162c3f79381236515de00c839903122cfc3e983ed001e2f0474e8bb507222a145448d391da6367c41c83d90b7a15da2f7c7d30d2e018ca998dbb082a46ca2bfc18900320e6459f83e5070a4c640b583ed001e2f0474e8bb503de4c043f4821507221fc46cf925707b218f402b84870aee29cc68f857f0c4654cc359847d0e3e18cc27d85938aca2c122bfc16b17863c4439a82bd0d72232c7428415255e2eaa2bbc05703de05ac5e187d31e0a22d434b83e91e220af4292c331005a1262274c0f72595124e625800f0946128403182e9082a215c46584110d721afc0c5868a892334e403e88b517e20fa421e8498890f162c2f5447d866e0ba4641447b8e1230b4a0c81650b250f462b0835486fb1054215849927022fc20aec709090a232cb208a8507d20fcc69c8bf11e0a058434b815c86c71f2403f4195841e2b84316835482b71584078c63706a901ee3318f0e803301ec1f68bd901b62cfc0c483910032056c1c2819507960df40f780f1082a126419896351d3618f439c830481e32f6406d818906fa07bc0ad8385032a0f2c00c807b07da0f943d08ba9042a0e440078bdb2c6a1f540788df9119659041828a8715120d7c1f98a331da61d745e280570a22215c8a5884081e32f640ad838507ca2f6c3ea81952c6a0df400c807b07da1e8406d81890d7203c45428d391b3e37e442883d90c7a18cc02b807f0c6a13ec42b8f5d220d03c635c8bd902b60e141f28bdb0faa0654b1a837d0796006406d8ba9031201fc078819d0db206ac1ec94a70cc63a1c5e286330c6a441c27e88571eb903c65ec815b070a06541e58215001e23243fd8d59175201ec1f683e506fa2f6c3ea83630e121e845538b3f04c20624233892901e2295c69c8d9f0e5222cc36d840509250d8e5ec87a1057e11ac201822114f24304519899f097e1d5c6fc887f0c7a4d240a5d26b06d503c610a88c90ff6356449689471252264454787d50f420ebc19488410b9229c420288b514f229f45198d9f1bf21b6c07885110eaa430443e887f15d60d8c0a5892e86fb2f640ad838500f61c9c1f642cd8d961b2445f88c5107e0b349278c23065106565ed8bd902b60e1400c83e500f60fb406d8ba9167e06241c8837d179e07bc47585771906127418b8441032a0fcc5e2437d8c963a3216dc04100fd056e03d83ed17b2036c1c8801903122cfc19e85d7179e046e6bb83e4803301ec1f68bd907ca1e845d480db042a2cfc0c483e90e5e056c5eb833d0f662f4c39f82db179e046c476841500320f2c0078bdb06fa1a5c24388b71d9e4e0453987ff20522f1468f89b9131e09946cf83d1035619e436d437d97b223b40f78ba906fa1ae42f7827086fb2f6420a82151bf2232c2928a85087a13a200cc0db031207bc2bb8ffb1e3a177c23d801885b71d145e9415b80f60fb45ec87270e5e01ec41687b907ca01fc416807b03122f641f687a107d21ca46cf83d91bf218f406d81ef136e0f2c02b8a731a3e29ec7698bdb001e2cfc0ad82db0b7a17ac7f0857f0b163b6a16dc05703de2f6410a95911e221cf49a5849108fa0934924825327fa1bec06a939a82b72cfc0c4806326920cdc16d815b0e3e18cc3b987ca82b701ec0c48bd901b607bc4db83cb042a056c666837c8e5f01ec1f68bd907ca1e840c4873b0e5e58d403f8d9f1aee0f645118bce8e5f0f9439d8bd3167e062419e807b07da2f643d08ba901b6) (ReplayFast.packedGroup 6 0x7a4099934a838b05ac5e19349066e07120f4c077031207bc39a85bd1e9a1f541f241c58d2e4d2470b8ecf175610542038498826701dc0c481ef00320e640b58bc317820e4409986972692385c1968baa826700641cc816b17862f0403b818903de00b41c28df90c7a003c10a83e50faa22d47a68a730b7a347c69f8734805b00641cc8df9031200b404acb3f03120cf400c839900ee09845da81010c960fb43db894b00d2321c7cc923f08fe082c04a910701aa46ea069c189005b00b4357407380ee006459f8189072201cc19e814101a60e640998bb5038a1aba099c0d3167e062403b807307ca0e4419e81411aee0fb2069c07700e60b6c0c48b3f00ee01cc18594a3079604cc6258c75177e003c1c8833d02821f4c00c807f0fca2b040f480d906fa090cb2088cb07d20fcc5428bf127621a1c06942438d721afc343944f06a9062e21884330485057606a83d282670c2c6258189167e01dc0398c75067a00645df800f026623a41e594a30cbe01fc61687d307221f9456081e906fa05745ea8d8e82670c2c6258189167e01dc0398c75177e0cf43e98019072201fc02087e515820f2ca5181e9127a10240c5837d07d2018c5f8964120c604ca185c0770722062459f8073067a050465a81c58bae23b423e806303de23b433487ab10ba1cf403a87ed2702071442380d9065e1194307830b2d1d064e61693c7032503de96580f70c69052e0208c68828301343db8e2f05ce0a6203bc01901b60e5c5df407380fe062459f80770282124c31e848929460f2c1288577183631bc5df83e50fa600641c88497097e14440078c7528be01cc62588ef029634e403e8f05116a336c5f8869707d2183c8b0869d0c6618d427e812701f612420a5cc75001e18f45df834718de1f4c130846714ae2a1472788410a263e543fc84bd125229e44c8899f06520afc20182212a66052a039cc75001e18f4308825118de043c3e9826108ce0e4438480730b0a195443e8487141a15fc4cc8a57150a210429e8329057e54ca24bc14129460f2c03b82510aee306c6378bbf07ca1f4c00c8b3f04c20624233850510ee21f439f8c610b16312c2e68c750bde144c7ca859114ae393c25e88410ff229e44948a331322125c3ae4591946216422f7ca87150a28cc2c8cd391a261d722c5c4930c7a12240a094a3079601dc2bb8bbf07ca006459f8189072201ca2c2c6e5251101ce63a81ef00e631ba282c4930c7a12240a094a3079601dc1288577183600645df834718de0f943e98b3f04c206241c88755145e33ac5188d1f14f6295c28984bd189607bc0078c7528be28d402b84870a0912f66378bbf15a6119c2e68841001e31d423595c90bfe247a249c4bd10fa21e4244814129460f2c03b82510aee306c6378bbf07ca1f4c00c8b3f03120e4463a87e928be15fc542849303de198c02b84870a0a12fc29e80632a66164431191b3066e0df442b88cb17e219e4a53453d80ae198c0f78f110e6a183c15e86b906620934465872d082a094c06a450590fa21e43aa926719d61a5c53d8f11268222d415e8bf107d20cc442b8498897b12240a094a3079601dc128857718362efc1f28019167e06241c884bd0927197c6378c4b0b9a2efc08787d304c2003c63a87e928be23bc29e8493057a1244176824d103607243c284d70a0a01f45f8851990ae4aba282c9e3143e2a1428c8d471f2a2462249c09909fa1414319449198ea003c5df87d3057a0cc42488a85092514f604a80fb0c6a141634e80ab2762287a25ecc6f03de198c3f4800f18ea517c039c057090e01cca9987ef1e2216142c782bd097a183c8bb80d480e71f4c15f8073066e0ba424c837d10ae2fc403e83f32682529c8f38a852c8229e42898d590356129c282829c8a27003c55040eb81d603a45954489831215dc0a083cb08ce2cfc130801907ca2efc03b94a3091230b2286c5c30ff23aec296449784420ca2244c25118360d1c6378ad30fa6003c63a87e9044605fc2448d1f198e344479b852d154224a44968a8f132225e424b835f043208847bf8241065229e453d8f4f1da6210428689f70bea17dc595450d90fa2bac074837f118a14343124497801e31bc296892913222a3c63a825118362b4c3e9849721821d74201840514620ca45388a570b92210224bc929142a31d40078251183631bc08787d3097e131c261851300b611ac24b8aad0d4e29f42e6863f0d8a5002289c92915a624742028f7f14f228cc4cf875706d61d0c285cad312522cac066891c892f003c3e98c75116629f45128a79133e31bc15f84032a661fbc1b5858501920d5430786b90cd228f46254489945e29cc52a846b1e0a22d41af84050eba131c0528a7114ba39344c987fb064505fe63a800f068e31bc56983c30d3e1a842448a2f14e6295423588b5123a0d7c3ae817f0eae03a457f417f94e2125c3fd87f9123e2a3c42084330a2205fa24bcfe10a22144a244c6cf0be6347c6888ec51e6e14b4887837112523ad4315891d0a16100c11090c087871b3c2f98c75001e31bc4599305259a169c53987f10ff61fe43a085471a3e2c1479b8569078505062bb80770fa6062461081410fd2379c224cc75183631bc62584852832173434d93b10eed050603b82510aee306c1f2818907221fa40a08de71895050632f8c75184231bc5df87d30b9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x232419484331845046e63a800f21ea29cc68f88c70cd23ec2069c04729460f2c0168c75001e306c6378019177e0d1c5698077167e09840c4846701a6170c2e483e503ee1f544598dbb14f229ec21884331466267c7698087125220ec4cb832300b60afc20182c90fb20dac25f80c90cd21752069c02d18ea003c637825101a501ee331934b00f628b2069caaf1e95011ea5183cb005a31d40078c6f00322efc03980770312119c59f83911896034c616804702361b2c36482eb059a2a3c5508a891da631bc60d85cd04a20b7a166c18900e600b45df8c750796312c59f801900ee528c233800f01a630b41c8804702360bac6378c1b0b9a2b4c16686a50d4629c420187dd04a23d32166c18900e600b45df8c750796312c59f801900ee528c233800f01a630b41c8804702361afc17586b918de306c2e68ad304c20b343c98c612b522fc41b1807e859b3d2c3ed87dd14e210142ff8ecf14f629cc7698d1f05990d8e04d834f1032215c15e81e301f6059c0e3434f81362d543e485610ac6156c42b82bd065b4e0440e42eb8d961afc35c8c6f0fe231a446282950f921f2c2b0855b05360bac5f68bf104ce215c13f42eb95a61a5c35286a30d1629c40a282670fba529c5f8411b98de306c62585cd18ea003c56980f302361a5c351869b05d629c420190f50fba29ccb208d1f0856231c5f88c690fe21fcc630809b04ce1aea175cc6f1836312c2e68c75001e082c5428a8900fa3b4c5f8825105be1fc463487f3052a31840ce809b0a860af216fcfe118ad0a563fd8b5684172a847ca8b57118d046e07987191afe287c50e87fb0ff234e468f90f51e0a3e546a640f38bfe1a9487f4047985a23bc6258c75001e098423381c9008e016c20285ff039605f40b88a7b14e63b4c68f89b913a239c45f880f31c12232c3f88c69082a12743e493810a8e19fc2ad40f398de347c5508c1b0d92021c4cb8329155e09447264047989631d46378ad3021e119c023870f0d961b2455687fb086236ec3ed87dd164d011e4778c4b18ea003c60d8c6f021e119c079811b150e2a145448a8b13ca34e476990f5144a31bc60d8c4b0b9a2b4c087826104a2011a08dcaa11f2a231c3fc8aac81e7072463a800f021e119c31e871318d203cc630811b116e382453987fb0ff2347c7ca8aac82370fa41f9849d09462fc442b84fd1f8e09ec96540f3801e1fcc70488c707d22a242518ed3062e46f2069cc6f18362b4c087826104a21b14079863f0b9a034c38d8a1f143a34e468f84dd245a43d45508087151e265c53883290fb61a8c52d40f3a28a3a942ff40d38d8a18fc2e680d314e6287452a89e121ea011e2e38a7112422c9c48b899313ae020402383231f3a1f5472640d38c7e347c26e922d15422ab2016c019073203cc1f6802d02362ed204ac8190a8500b607983ed00320e6404a8bab005a034c1f48b3f00ee06241c881ef13760e14334820b09320cc414a873907b10a561c88189167e01dc06983e9137603cc1f68cff0709082e3d3885700ae367c5d840f380320e6404a8bab167e00b406983e900ee06241c8804d0f6a199416f8bb503de19b4757820b24c64e4c1f1809d052a092439580f3099e150216fc189167e01dc039802d02020e1400c83990cca2ec40b586410c01082e02686650cda39a4931410185d6025c16f4095967e00b403b818902020f940f480d307d20e4403b8189167e0cf42eb809515b20fb2080c019069e0e640b58bc308562f04007802d00e601dc0808bb5065a3f4474287f117761ae41b18bb104163b144de86230d160f543e543638cd2015c319863509f603ec99b9106865b01dc00c839902022ed4334818903de034c59f802d07d20e44543820b00ae1494121420b935601dc00c839902022ed4334818903de0e141a78b3f02d62f0c215802d042a0e445d88cff07da0134757926301ba070c1bf822f1a1504061c28b3f00320e64016807704c21c2474e83ed0cca4c640808df8805b00641cc816b260200641cc8bb9005a1e2c1f241338f9259942ad807481a700641cc816b178604cc10580d3065a43c404a8df8865b034c1058b3f00320e6403b832d07da0d8c279838486c7034c59f818900ee01cc099820b065a1fc45148362865b199466140d381a604cc3f88b3f00320e640b58bc300e601dc0c4839103de19a499690f1065a01340348eaf0cca0cbe93181c30382116c03a848d00f246ca196cb3f00320e640b58bc3031201cc09987f101a64cb45dd90f100ee19a410583ed1b3e0f6402b968b0485034e1f2801907322cfc19687b707da35dc5da80190732034c196c3e5041604cc00c839915462cfc0b58bc3042a01cc03b8385177643c43fd87f90f6a0fb427987090cd2003c5e087d5116a29e45398d1f1372367c1ec80570486026c8148bab085639c4742830b83562a3c36d81510cf22bac4fb4243a6961482099c1330417226400c839900ee2cfc0c483e526321e8472583ed177207a6026866b096e0baa0e2c167134e099a099cb3f00320e640b5807704c237e40168133176a040432583ed0cca4c02099c02d070a2cfc00c839902d62f046fc863d001e085403b8189072207bc0e2813307da013475783e526021f543328f4d24c616f465641338722062459f8019042a0e645e0807703de071401683851bf218f40078d9f07b2) (ReplayFast.packedGroup 6 0x1dc201dc8ed0c4e4e243668856806b00b463a8081278e2cfc0c48029067a20b400c802d177e01cc03b810f08ce052c1e5803517e2046c01d80cd82021edc4a5847f048a0284634403b98961a6c61686cf0be62b4ca0c80cd1a86059401d8a85151634e450393b1144a17fc29881750fbe433a08dc029005a01cc03b8b3f03120e444dd8cb507ae066c42b40cd950e30b436788a71896506434d8f9505a500d60168081185a00645df802902960f2c3678034810300a416d81bb167e0624014833d003200b45df834700e601dc1c883cb294601fc0078c750386318406689bb196a0fa420a83e503c650e42f285df27022fc403e89a90102097c31785010c75020660d878d0e7e2efc5f8807d1476149c4d484150c220d1c569810f04f60a0c4de89f7059202043ff811a859317e4308810f05920674a2182bc859329944969307128e03ba141cbbf17e201f451d852713522b4ca428277029e0a6c08d87cd0ffe159449684a5128e2994077930684f717ec0a889be83c7198c65a89bb067a269c4048fe50dd210fc1e986392b0e4e24990866f109a0a42066c02d0722062459f807700e600a40dd807f0386318463a800f29460f2c60d833d177e2b4c00c8c4b03c6090c3c383e50e7e303c12481d7019a08f413d8f95151e29c423587e104423bf213dc07304be00b463a8bbf00ee2a1403e8bf116aa441c0b480d5018d097e2b187c8847b10c43ff823d16a503362ff8a731a3e03342188b18819b17fc5398d1f1f2a0d1c39f8a7913ee267c51986a5080a05bc6078611151e248c12f921506d603342fe425f930e20c40998bf108562fb20ebc00f0e7e303c63a834715a61a6c35f906303ae016c20289cf1c1229e453987ff13ee347c2fd85f91f2a2cac5478a65043224d44c3829e83af1afc39f8249181e075c53c8a870a623e546a28b2e83af1cfc1248a3303ae1f84110875683af0d1c39f89f720c6249449081d7131a2bcc3ff829f043208ec49c4249ab92329c91d4209847608220ebc6bf0b42231c0eb8a8684870cf4121886683af39fc39f878d0fbe27dc7b081d683c7312c63a87f1134e202401781e301f62fc442b849907d209240e381670d361afc7044249989631d435c86850d363822121cc75067a2efc985824300e217641248bf1005e1fc456a4249867a215c56a89a7109e181a121d30b2bba213c3e441c3867a1ecc0e18207a16e09e483b8cae83871ecc19e8cb5265a14fc4088fe50dd2477a0ddcb3f031200a4016807300ee05b6080831112963e9c3e58c68805f01f49844029805a06ec63b802f00ee2cfc0c48391005207bc475848d0a6a0cc41034029805a06ec63b8c2118ea312c34d800f00ee2cfc017804d0a0e31bc00c8bbf068e2b4c039818907220f943ea8cdb14f229ec5398a331cfe3b4c4e8816d0c22199429a947518c200a4198937d0e7e3c042cc821304324b34255828f0bf608bc12f416d984231d4625869b001e064c1538c690e7e151c0b68c60838319ac03486650f6a01340f7832f1d5d06ee03f81bb0d7200b445e802f00ee2cfc0c4945f0cca30b424286cf1d5e4e4c311868a837700b445e802f00ee2cfc0dd866528bd06ee01688bd00ee2cfc017804d03120e440dd81ef0cda3abc93181c10386090c34b93bd0e6a1784a2f87b500f246cc0348074848700b463a8c6f155e00b46168c7518de505c00c8bbf068e01cc0c48f05260a29cc3f887f31a3e31847428bf107ca0f0c1a741bb805a30b463a8c6f282e22f403b8b3f005e013400c8bbf068e01cc0c48391189619ac1f2945f0faa1ed44a78b7103763c141e1930514e61fc468f834f1d0a2fc20ddc6970d36025434581bb0579066e7fc8c68808f158442b402f805e00b463a8c6f00e60624023844107ca07dc3ea807f1bce308463a800f183631bc62584490d3634b43f8845311ca1ae41414047805a011c62b411b9ec21dac3b4823d09bd01ee57983ef11fd011e0168c75177e2fc403e8a57147600bc610800f183631bc56980190faa1e740338a7914e628cc023947518c20d142cc873f1a023c045a18219098617ec54a8b2b0852529a023c02d18ea31bc3ea8c1b0f3a00bc6108189008e34b46258de700fd011e016802f00e601dc59f818907221fc403f8bbf17e231d463787d518361e7403e8a57143e308457e816d0f96312c224829b0b9a1a6c72691e7062e105432f819b229a01249c48ed509761592017c02d18ea003c6378019177e0d1c569807300ee2cfc0c483cb2946011c38481ef005e1fc463487f30ff61fe4630825107ca1f5403d811b0c22198c2c2817f17e210ac03e83f32682529c5429641061629e20bfc6630136090a08dc261183631d463787d50f92119c1c88c2d22ce05fc3c2834f0ab609ec3e58bf106fa034e14d91e680f71f24b45820f0efa092403d40a58856479a017c25101a601dc0c4804703de1c24a5183cb005a31d40078c1b18de00645df834715a601cc59f826108ce0f94a2f87d5005e3d3441c836106be100c2028a5914ae29547698a330b2215fc68f9215098e21f43a188c711920294490867506e2249c47f402f98ea1f5434b8709001e306c56985bd0b86172408d82c9080a0fcc5388bf1005e2a1c2f78d430a22142463486690aea026c39a8f89269630b2017caa1118e00bc46442c9916a3d3c5398d1f1542)) (q (ReplayFast.packedGroup 6 0x168c42a41cd977a17042d08ba917862edc5e085c9175a48343d08baf0ba637845da81cd150e2a146a18d390ec22eac5dd87b30cce179c78b8215100a42e4b328bb10be61b3c59c8b6d009a2cd425b854509ae007c269862b01aa01d406e81de839b003c5d68ba91786073493a8d828ba72edc3d08baf0b42172486585c10f662f0c5e087d311b21d2c40290b917622cc459c902916da2d5404d804d0cd6227c25b8b15057a179c78b8ca28b9317043d98bb7241a1e845d781e916da227c59c863d07f62ec4534901f1e1e171e68793151021170e09086df14d111f62ef81ed08f917065db8dc1171516de06a860e8b432edc64c8bb7177a48343d18b8b1d422eea2c8c5e70f6246622c5c8050b0b179c3d8937a8aef1ec4333803728c2013c40884b71ea215d619a82bc8acf003c82385410aab003c9384543880608847de4541801e2a3c14a8d6f1fc114fe53a88248a7b006424587028a6308645954527a3e62e1224eccc927ed111624e804b049e0e7422289ac869f20141a7452591da07bc6508aa88a430cf453488ed0776122401d824b244e4d2c9494511828236d2284c8ed087636d4534833d077638342308489138a489a282c04d166a0d0c2db8f8c8a0710ec5f84141867a0f040a04501880608845a044f5a20613d217dc00f0ffe0bea26dc061123a27d447c85d30986136c28a44fd82d659541a4803f17d107160208c5c82c3058456081c489eb18bc33085e72ba21cd434588ed2ba513ce33085e72ba21cf4495934a89bb2f6463b8c7515a653c458b8c0687030efc2458380897b12845d144bb8c5e452223ec40908f912be47688050f62179c7a88ef90e020cd403a862d03da3c9c36683628957003c5ff8c5911b232da250c8ed067a0eec244839c893b0cf43d98e148933103424f44978f1e1e9463086b71835124e4c9915889231d0c3ab448d909231a2244c1e7088a128223ec857093d11de5758a71019608841b444658cce1512226d2a50de510fe3da8b6888634a949c34429aa7a2eea1e8c69d068b0f441a244219b020d5220fcb830c9e312220dc7b5036510665758754881756b407a43f996fa19946094397872e09420c7c0570cb63bec0c743f1845e406a098c23b02610fbe11083f9138d0fb60ab86fe85971b24365808703a2265c16543eb8f0e364c15c43e5aa6e2fac5dc8a5119f20f8e17a828687b30854a7343d78722044c8258d3501f20e721eaca1314a10f4e3d98958879b140c61243cbaba61a2a1daccf908463472145c04d0515006e00d956c8453159c114431f980e0e9c8a88b85063e2e8a1d4c113063e412a1d2c62f0c650e7e3178634872f19843c38c7f070b13d4786437f8f0e361463f42cb88ee0b2c23943618f6a226a11fcc07074e51e48a8823f1709089e1138360847f0a0c5d14203840608fa019c4f500664d2c8a4437d86961cc21b9c44d2aee206427e888686e33f5415e43638d020af21b0c5ed107d0d1615e81670d150cc615e82b1089a1faa197c41d07d60d241b28d7313360c5c68f88cd10cd0c461a483f112290c3e1a5855485af3194ab78dea837b312c5c281d915a6306c7f981bd03b21c7416b847885d722bc0a7841a85bf121461688170ebe30845d18b4d1b2638fc3da84d728323e1a16dc41922d50b4e1a48af3107a262481c892080e3157c038403582d630841c88035074a2d3405342cd8fae391a164c56300e10a6600484af15ed0a462ad81c5002d0a165d7865116d9044e08983b51f090a0e1df839e84f709ec64c80b9113d09ee5de8b83062a36e2121d20d1b3e52c210ec44f038d078e1d48112839b432c6d841c3843a3d220dec5c10d7a1c6a0ddcc73083a2fba066c47108e60734066419b802e42ec34540f18aba03c20c5c04b0f720a620bad12f0c1d05b60f786690f55059621d81ef24de19a432c87ab0676467cad3411b806e4b5c9374101842a28cc4fb875706b24832066c1d30e19028605980d08103107c210407f9a960a1203bc881079a19f2039d32f2aee4e2a038c4cf1c15007e00f8b0919fa01c42b2403b851e0a443db804a80531fc46378c690fe60d3c630401983122cfc03b807300520cf4040803b0032506408087b7129611fc12280a100fd00b603e842b150a099200cc02d167e0624014833d00e601dc066816d005a020401d8485006a30841e593c7185a00a400c8c1b02ca1fc403f8805001e318446384e102362a1a0b2c16500fd046e6a18e7f023618a20b2c029005a01cc59f818902ca00ec01a8c21005a06240148c75001e306c0b68081090a312c1e593c7185a2efc569807300ee043c00c8467167e1384121878707ca09240ba8a2114f22a1c79c846b0316363a0bacd431cfe102c314416d805a00a40398077167e06240b68029005a01cc59f818907ca31a439f8e1b02cb318451487c8807700d4311802d031200a41c88b3f00ee26ec0f78035184232d463a8bbf00764e045f8807d147628044f194b700e636d460d88ed0e120f2c04093c7185a20b4087801904c205949e0932d18c21e1c1f284e11b2e1cfc93b83730a4e31a412f84d502ea18f439b86810c1e4cdc06a4175861e1b643144165805a06240148391167e01dc4dd81ef006a308465a8c75177e00ec9c08bf100fa2a14a5b800f082a0f2c04093c70fe20c4c46882bd0d7206f4345411b86e6) (ReplayFast.packedGroup 6 0x16c013815d06a202c49068571113d0d460ae87b306a21adc44f863d1fe603dc775869c86a30574058432f801e10ac23a8d5906a21eea0aec15d065e12ec1a7c25124190cbe0ae82a9a41a09ec3c381c104a105760ae86230f664fd44768155055208a631780570cb6086c787839f01ee1ccc6ba85e504510aa600786230b8623b410a889f1dde0cbc65a916914e610546a7415d8c4631c42e180ec80b7009c02d8c5502ba483452086b703ff310c6f28c2483c31f4c1a788d882bb2e6c31185772125016e15b805b02ba227c90687a314822e64643864f16d50576058805b804e016c15b410d8e6645a439b84fb0bca07b426a84c10c1d016e3118577006329049064027839a016c0138c5b021a2ffc0ae8c43016200c4737864b07f105760078bff18aa057432d80330436304c255889f1a7219441c98b7d259e2f420aecc59264a2ffc10a8c250be61b3c906889f017205743228c1282bb316456182610ebe141c3d78a45070225bc5e89655084614bcb2081ff1625043602d802718aa1ecc0868c43016206cc08aca49182504360868c250cb6086c629410d821a3eec609410d83d22ce45be402780b6009c639808f83c231b2013c05b039a0454906889f0f0e1e840ae802700d6023c007863d18222fdc7f9869b259e1624b108bc8811f06cc035402782ba227c906811500b607340138251072e003c60283fd042a30ac18a85f30d9e0a0c9ac8bd72c821d2c7f74027913e18f490687a100b610e40ae920d0f42227c08a805b039a08540138c0d15662fdc77785f30d9e0ff40479641082a108c18283bf1e89023e46c874b1d4214bc1824027801e057444f863d241a1e1c08a805b039a08542f3810d1e2e009c65b8a7314fe347c4888523079a3a8440282a90fce2b049a483b5001e1d7c04791d905ea2942047c75f082a290c2128af5011e21543f580d7018e16541588cad05790f360078c290d9e1924ab483811701009e0078115039a48343c3815d00b6227c08683fd0c7a3c5c3e988d90fc21f7c3a88ea1100a32bc18b82a914e627244cd89cf08f2009c1b2836d12420d3408f86c28553003c3af82151a3e331c29183cd1d8a29441548bca879b1d7c20a8a43084610941338d1d10aa0f843e485951f9615920aed20d0f421e1c44f811500b608541e6806b02ba15c61288665083d057631e833d036630441038ff30ad60f0407b92cb0fe216d427d8edf02ba1a321e6c89f241a1e843c383cd04a207041cb827a83830f040348eaf009a07044a780f90a9a0af21e6c63d02aa0f3421cc0330436305a1e6c32f14e6347c1e68c0d1dde1b0476243cd91da0cf45348db50b861fc440880631fa2079c774432f801e23b445988b50d2e0fa42e182171ddd0c7698587c884371ecc7878805216e5a2c76f93c926964c5431a42078fa6081c46c4171801e344468f85f30d9e1e246a985b91a8a21520aac7b30fa62364402932c822b016c0e68c7102e23024906889f0f4230740aa800f0c7a1ecc0198c2f0d9e19245c38381009a04545ed846514c6134c06e804300e905c6638805b241a227c3d08c1d03d22e1c1688649006630ba0aaccb3190e0b42019c7b30cce179c78b901f0b8e00ca076d2e71839016e0e6815518b2315462d8b9b065e0f34992889f241a290402d806b190e0e1a02dcc5917fe3f4c53c920d0f0e08545398d1f0a4629fc48889d11a86267c44f863d1a7231543af87090bce3c5c0b885f30d9e3d6c02d80ed0d3e2bea02dc05b04360c74566836d08f20d340ee935301a105c60078c25072610e2076c00f241a2ffc62c8ac30be61b3c7628f5b29fe03b4350859f0cfa09ac0b8847881db003c3c487f1042a1b3c6a28d830be6148c5618a712c5a25142ca85a318a6007c07643cd98aa316410a920d0f0e29041e685c918850f3662c88ed0aee12dc34b934900c63c1419d8a731ea2347c3f888110f12380c6878c24865f003c62a8c5915861d7c10a87d311b248343c38a41217230942f986cf016212dc2f38bff264a0cbc1e6857d0ae245c42c4432f995e2ffc5cd82bf04360cfc197809b17d10f3600786cf0be61d243f189cf0d42291c5398b51149a447c57d415582aa074e6e08ba682ab073410a858502aa48343c382b90f461e845208a9f0ba61c242f386670b663c5c5c883fd1fa6227c53c8a7314fe28cc4cf8d431a3e274448885230bb225744c885e105e6074c02e81dd0be2047c1e683b70871178615f8221245e4d2477880c90a2e1d6a2ecc00f17220854291875f12862934a73880521722e542f986cf0f123b1459c92e11b0635144008415171e168c57a80ed8c5602b407641d3801e2644504891d05e61a840e981710ca617cc367867c8ba708545cc85c98ad61fc42e0c89f21de01aa2d9c8ed0aee12dc34b934900c63c1419d8a731ea2347c3f888110f12380c6878b948b4323b4af3934a8b0b1f4c2d083b111b2483415c8a41100a42e444f858500d50ec61d8920c8b4348343e983b10572290446c90b9016212de47687b10aee179c86c934888cb1ec42f38464839b2edc64c85c1176e2ef40e684b7175a48343d08baf0b422ed4737889f16da199458a45a189762ec42a28b3916d9151633385e70f66013408a8b350a8a134c03a85b300863bac6aa44b7977a2edc90687a1175e07a45b6889f16720fec25d8bb083bf))) (q (q (ReplayFast.packedGroup 6 0xaa45e18adb03fe1cfc3c5820f014e0cf447681c7042a0acc4d48e5f0c7a098c61881bb183e35ac5c48c9b042e07bc0b68cb504522f7481483e9082a2fd4861837701ba08ec9cd813d019201d41b382bf1342266c67589b9131e48ec2fc82d2856701f45fa8229171230f461881bb1ad6307a154ca1b03fd0a1ea1c8b590bca57aa13ec00f0fc222d4167875683ff083c0538027241a07fc0dd80c284f7196c56086b503da10242d092d4845323b411441278cb6110c093426b8bce29a4730889684c719243228b890a22307a114c21702da4e02107cdc3004e31720ffc027241a227c061851102710736311862f084207320fbc1bb067a0eec64d81d300763604109809d29be34020e9c65b0c664d2c4958d4a839b196c1d241c7804e09f20ddc8ed09e64e3c6da41b78cce29a4a3089a6836b2d54ac284fe835f23b44d3886310ca177c2ba419f8cb6484492e957d057905fe00785f30bea17dc31188fb24822b8c699413b89e64d2435987e7067604ec2068ec9134d04ee2f38a0309e5046eaeb803702364d2495287e706764952053c0270541016e0228492809308bc04840318cce1ec42f38577096e4d2417482e310d620440f38434804f009c01880a70082205c02d920d04a23dec05840318092009c0538041102e3154018920d113e1e1c0fb837f0c7a02e476f877b0dda01342778ca2806301040188c54814f314c024cc990091025612780a7077e2d72047c7b50dda115409d40559a1e0fc4876404980b60154906804904a2227c20f866500d50126013880d113e18f403583a11fe63bac024405580b6009c610920d0f0e01541288c6715fa205cb4586ed02761dec7fd8097036e13bc22d859280cb1b9c77d4055804e48343c388e700a9016e013805b241a0ae4520880d0b81016e013920d057229044108620804f009c0da802702fe016c032808f004e07340cf81af241a07dc0ae8be900fa06ec542809482bb188c0ae41bb804e20b4906839703ee06bc561805b00ca07343af807d113e019c4e580b914f20aa4141899f17fe0a1c2074095801e07dc31187d3105e33e404a94ff091644ca0d7cc99004d067e0138c9918a5066e40d843d255d065612781c71f8e216c198418fa2ce1e12047c027011e05fe0188c99188614ac609841b0161023e013882d011e0d3a09acbe300262f2a093d34b0c65045602b8327022a121c42b92af1ebe3c4415e411580ae026c0bf87cb2696063c15585d481db3c3cb45934b057a18d498a82b3275502be6638d1f085634c4132408f804e199c02d87b500ca32640478385001e2ffc5618027105a07343af8c250d9e09ec1418bd1246e180c2118a8d133e2444131408f804e016c3da8667105a0e141544065804e326462c405b804e00c6140920c804f009c639808f004e074c62d4027804e073402d8031015e31540328c43022a310c5ff8de91849019662c9325042a0194609889f0f6618f43228651184a2df4274839e80cb019409a40af806202bc076834f1892106c6f28c2a81db03b41a740958da202549d240ed804e188c02d8c05006207343af84bb185603b4093815d8da21bb2093c00f18e208545f781bb00fa067c7688d591396147c1f1885481db003c6158c71039a016c60283fd0062519444f8a7914e60c544d58d1f050655a430c8a5e815f00c402d8027015e03b207bc31d10c502be05781270f664d5444f863d1fe601ac07b968b0d39049e35b80b081af0b2440284630266099c5aa86870d16035c44580c6815f1ecc0e68623032a1b444088065033602bc0ae821b1582083c38340af91b2227c31e80af0c5e015c09340af801e0c147778347021e07fc1fe8cb71d56470c53c8a73015e26ac68f800f084608546c18cf91ab206bc30c8a9683ff1c845fb40658c461b4440887b30a8a199c2f381ff0c6e0af4126833310ce066c0328e0f2c7d06563d982152a2e04d49aa8ea1100a290c10d81950d721a0431b96410f360af210dc65b043504d63d985450cce179c09a8a4303fe1ae434086372c820af43e9939d11b107fe31183cb0e6904d633385e70c46093c1ce8681121e1cd2076c05b01da31340ff8134838f059c0828685089e243c0e341ff8d6e522a076c027006207fc0764127873e3c3c09341ff8a8a1adc6208b868337188c368839c8063003c02d8027039a1d7c0188ac318b231545cd8bff03fe32dc44f8a7914fe18f44cf8911241a1e1c520826b050e2f440cd806b214e0e1a0cdc6230bce3c5c09b822903350a1e21182628337188c0cd813684d72ffc5f494ff050e09ac71a41ff98b207fc479830083ff316446c87d31736162c69e4031856e016c01381ff01621adc01843018fa6236440287cb0f9208ac3d8930b1a1a2562115c7cb0e022194180833e83ff07fc25d8030824f188c377868b06aa059c88096730c1e05d4093827083ff073410a83b103fe48343d18a4117222e5411583fd171a227c211912d1d5508ae31187b10bce199c78b813707b208a64028e5925e2162c306825516ca055c560419b8336059c0b48811164107fe3e988d9100a1f2c2c8803082bb201404a825f01362d541b186ee826f1ec433385e71e2e1194307804f026e08ac06a405b804e016c0ae8c550452310c0ff81158d6e04520ffcc5503fe08a69fa87b30c4623b411486230b86304c7dd8c2482bb) (ReplayFast.packedGroup 6 0x29fc3fe87ff119628cc2a187570eaa08640c0814902f506060078c751ed229cc4e88ad30ada13142ce86830bf606a4595417b801e223463a8ad3124229c45798a8f1f2a073209ec00f189631dc35f83c9111a1cfc416861108ce31d456987df027a29e45398a7d14fe39fc68f8a250b760bec465817302930524494894d1412075c00786bf18ea1a6c30480ab0e32075432b4149801e31d4202869b039605247ca818517b2033c2934173801e1afc4468d1f119627443ef87e10d36018402189ef151e3e540d4826311f904f60078c750fbe1f843e98c4b0d360f2463b888d0ebe20b456985ff116e010c1f4806f03ae2f6421d91f327ee3d741ef8f5705620a3412d838f27f6040c4d384eb057901be007890712ae248435f888d0e7e01bc50f8a3b150a16ec17d88cb12b63a44547406f801e275c39f8a3100de3c9450784c91f2e2bca037ca071ada28c4037835d06b628e4932411f841e058442b861b038d02e6007888d0e7e2efc63a8ad317e20d2403e83f314762a142dd82fb235a24b40438a8f127e263405380b9116a02345a08a7914e620c44fb89b9284a05cc7a040b9801e0fcc1a487e1008617fc3528a732c1e368c4dc81731225029e0078c75177e2fc41f98ad30072010c45a808d168229e40658221146616b2021c7e1199d00e600783f306921a94067960e8047009c0118c510072327462a4039801e009c0118c51176e316410a80431842010427e8f1311b200e45ff9325196e470c44f8a790192267c4d589f706ca48342f982130f0e500c61280a711ce34bc2f3897104ea03745f48e5117a1029e0078c21008213f410a8f13176e316446c8bff196e29e44fb85f3184a15e416e89ab133e18f46288c43070e1a6c29a8f9924060ccc15287c31ee23e9c12283e707be299c1454039801e008c62c8043008223640138f1309fa30846288215007230942f989f714f2029c05c937908de500a05cc00f1842316402088d9042a30942f989f714f2029c4748ded1142304c05c817b03de05b4aeb86470fd9029e62c8f69188500e601c80438046314c0078023014e30940cb813d18b6009c6288215023e28045428da705ba227ca01863d0172179c59a804d0686135c04b85b50b5e0c2436785f3246e18ac59980dd0085047e01180a7032e2ffc09e8c5918b6009c6288bb71a723f4c3e98da705ba227c3c394030c7a02e42f38504814f008c629800f0c22008c62c8197264a2ffc09e870918b6009c6288bb71586085405389cb150a369c44f922b0aaa500c20981810ab22824329811f033e2f442118abf0eca33e208fcbff18b22b0c5f494ff0692289c08f93b68303003c30887090c4618bc36d868b02c253fa053c023032e2ffc09e8c5b105a009c6288bb718b22b0c69c8d6d00fa16247e98be90afa029ca01819f17a20a2459481811995065e0118c53027a008c62d802718a2369c9bc940302d736d49c781b6827f09ec32d9211134e2d5409f414191da0a1a09fc8ed027609ec32d921109fe06bc06087bc808f05841078047002d04f60118c5918b620b40138c51176e2b0c621813d17fe4c9409f86bf0d361604003919d241a01ac69c93790282500a09fc02318b204f49928bff004e31445db830d17fe310c62d8c51241a4de4a0181411a7204fc2554141801e2ffc6218c59150a227c1c3920317a248dc2119190827f003c62c8d3900fa16245f486970e1607145e8413d8162008c0138c51014e1e1c9bc940301860e1c44f40c38cba0cf402683c112962da47cc813c814f008c6d38c5a813f07fc0b095a68047003c0138215014e04fc610816b1b86318c6228ac70d36326462f80411e26084446c8a7914fe48345b390a90542267c48880c316fe227c0358535102a11645e98347259a17ec2fc809f18020ff44ef802316522fec0bc82190419027e4748141013d04c61a3873f12422494579898d043204c209fc02704ba003c0538027027e370c6318c451772319460080b107fa48349bc80c305222a140cb920317a655bc8c88d828523003c63183fd1a7201f42c48fd317d61a5c34d870b11b207145e9413f9b8604fa13fd1f31711098e00785f90d36153c33f420f82c209fc0ffc6890fca0a420e6c00f0d3623f20e3c561030507161e881611fa904fe053802718ca02c46d3878726f2030c19e865d032e13341e0894b1f32013409ec47f048a04fa09cc4512856339a053c027014e05ac6e181c518be25a46008de718b9029e013825d1b86029a099c9a70181029e09e81c7014e009c5dc8c65180204cc4e5920d113e1e1c061863d0bce073431181390c5e1cd40e493b709ea55ba09cc6230bce18f46008139068618dc34887352ade07249db41cd801e009c09e81c718ca04cc90680c30f0e085460089cb17720ff45428555113e26a441680a7039a31741f2819f17a655bc1a383d4839b179c31e8c65184e04e4367804d06860b5c2a6903b0d6a4d42099c00f004e2ee46008ac70e1234e403e846b1fa646745f58c5d0fa61f7c34b81cd15961b440b789a7026507360138bb9180234e462e807d17d63f4c6b68ac7039a309c90680c30ea2067c5948bd2839b003c69c846b1fa61f7c4e78907128235b41fe90c5042a17cc507834d241a1d441b68b3901a104f60538027041e07fc154813d0c4606dc60f81cd1862191472f413d801e)) (q (ReplayFast.packedGroup 6 0x29c4a384d72832442202dc023001a30b46d6848518ee312c62b8c7500b604f63af80df17e201be09e8c69105a01bc5398d1f032e1054107819b8d3617cc0d4413d98ea1f4c63481e1100a1a6c2f982670f92151c0cf8a0713fa2a1453e81971dca17a206fcc77177e31d4016850f27ea2f6202dcbbf18ea318439f80b900b631a4061c3c908ce01bc5398d1f032e1054107869b0be60c7403dc34707f901be7828f690d2e011a02dc3c90e7e119c63a8ad318d2016c5398d1f032e105401c820f0d4a17cc1fe834704e9016e63a87df0fc231a41e4873f15a617fc48e898500b62f641a3800f053e01bc5438a8505122c3410c820880df022c12d892880b717fc02187df0fc20f24416843b00722a1c6a1809f0d364da403785e880731f7c3f0891d079220b4233808b072624a40d2820f00b204f2006c023001a517c01c82b90836094201cc02318ae0034a2f8bbf00f631a463a8c7718de1f545d1821f1682101420183e9189600e45f888ef15a6016c53c8a7b14e628cc4d58ed31a3e42f448d80c317b2144c12e8ae70a821fc45388055098e306a061c43b23e64fdc1ef8f570682127a02dc19b00b501ee62b8c4b28be00e45f88c6f18d2004c5ec83472946098463a87d508ce31dc625841b1836012402d8a7914f629cc4d585431da6347c1718e4f1c9a144c3fc8c230651016e7828f690d2e0f42024c24d103610f415891a8807331d4637934100fa2c4453c89a9150a2e8c519848d18ee31d411187d529462f648d6915d065d00360118c5700b600346308c770f0e00e40248bf118d21e1c40290b7023e375424b909b10ae007c5d1833d2d1609e419693c88093008c5df8c5718ea01f44d4806714f2267c6828af904262e8c9fa8bd908ea1adc024403998ae31d463490b9092e081c5d1400d8f0e31dc625875f0f1a1e3c60d8ba3018631a45c2878f17461e3460d888d0e7e1e1c5df8c7515a600e400683c9023e1afc7b4856b276229e43fe87ff0eca26a4542899f032e10540558bd9068e0b8c1bd892d151e037c03d8987043224e41b282c5053d02ae22d82af0bba11a2006cb850f1e2e8c19e878d1836223439f8bbf18ea2b4c5f8808d069201f403380cb150a29e404591ad133e0a246828213043211945ec83bb0076092c00686bf0bf20e4c595400d8c22003434e84a50155119603e89a9005e1d9423a40ab855e415c952408598ea01f45428265005a10541578bd880731e3c5d1878d105a119c63a8ad30ea200e45f8811f010a29e4539899f1a3e488c09e40858d7e31d434d8ad300722fc43ef87e1111a1cfc41684670bfe17a402183e9058626ac09e8a85151628940558595010a116c5ec834702620a2222dcfdb0886588a055cad3105a31d434d86bf02e6256c54780ab0e32072408c8c470d622f620b9c083039e256c38c413d80861afc34d87df0fc22234045839312b605cc5478a1d02790b0e4468a21150e022c1c9895b151e04f60d2871880731f7c3f0888d00fa00e45428043011646b456f8a8f0ffe071a02dc02318d2008c62b813d18c231dc6258bbf18ea42e402d811f0d361afc22d8f69276229e45398a851466150c232887105861d5a232ca3318363184402882d18ea2b4c0cb81a910fa1d5c231821f02de2e8c5588ac1145106a64e88afb03520712231ca3324761d5c3aa89210432130c579830f0511116e6258c750d36201485c8c570fa6081c5aa809b04ce1f245d18547043e11541f483cd0bd2220453989d1033d11569fb84830f0a3f1c9fe93c910ae207202dc02318ae04f463090b918ee2efc63a8bf100fa0fcc4d4805b16820b0c28787b327ea396411ecbd9045e11d202dc02318ea2efc5f8807d1302306c62b813d18c220b42338c7718961f841038ba30a1e087c22f8b85014e016a103c33d0f66081a007c00f047901de00780768533003c14c4439801e303a05fc00f017d082e007820a85a7003c169430b801e0c2a03dc00f00f504060078100886b003c2bf4423801e1432210c00f1b55064e0078192883f003c4e74089801e0222049c00f01250ab600782ac8827003c5af440f801e1822206c00f0b2d0ff600788fc87f3003c2e843f1801e14b21f2c00f09590ca600783288007003c00143e3801e16ea045c00f01150f660079032846f003c11b43d5801e43f21e7c00f1f250f360078da28797003c28f43b5801e411a11cc00f04710ec60078b1a8743003c838439d801e438a1cbc00f21550e4e0078d44870f003cb074385801e2af21c0c00f2c010dfe0078eb886c7003ca42435d801e35e21a8c00f28c90d3e00794728667003c9724331801e462218ec00f25990c560079128861b003c57b4305801e499a174c00f23850b8e00791c0834b003c0d242dd801e43d216bc00f24410b3e00784a6856f003c23542b3801e15ba154c00f196d0a960078d5a8543003c73c4291801e3562146c00f12d50a2e00789f88513003c4fb4287801e220a13ac00f131d098e0078a0e84bb003c7ca425b801e3cda122c00f1ccd08460078d8e841b003c6d241d7801e360a0e5c00f118d071e00788c8838b003c33e419f801e19ea0cbc00f11950616007867e8303003c1e7417b801e22ca0a4c00f116904f6634800f18ee223439f882d0c22119c6258bbf18ea02e41e4811f0d7e04f49d88f690ad6287c5428a7914e6) (q (ReplayFast.packedGroup 6 0x31dc5df8c570052001c6d6808928dd001e014800d11e6008c63a9497180e31dc6258bbf18ae001c0508a851a7201f40a4858917e231a43e9869b004a035a050c02318ae31dc00688f30052001c3c38c75180e312c5df80a1090a30b40eb890303962f645f887f101720aa45398c6903961fc40cb84150ebe20b41c092f10336005a050cc0718ee2efc044cc690ebe1e1c63a8ad31cb2125c1178b4d157e2f62012c7d318d242e40504007905a31d4a4b8c0718962efc5698c610f1e001c5438a85151a267c69c8911056e57242ff814900f6241c3a8899312820d941b682f3069a40aa003cc610f1e2e8c39f882d18ea525c6038c4b177e2b4c04583cf0112121461681d71206065c1c981cb004a2f645f884150fe231a43b182a915ea030453c8a731a86274400b869b0be6108400382890c5602ec321812c802f07fc0b08a6d22da0f8403a8199068a005c2b1856107d902266038c4b18c2022c3c7878d0e7e1e1c63a9497177e029c6348bbf1896301c308805b17e22e8c41680890d721afc0ff81610d161a1c560807522da0ce420a88650fe2071a044cbbf18ea301c1548a7f122229f45128a791466312c308805b17e2306c32e83cf1746525c0eb8197072602245ec84151322480c5c292c103b20bcc02f8221081e1d6c3cb8718814f184402d8bf118ea2b4c6348751004a1ae435f81ff02c21a2c0c186970d0e15841e68075068e45b4abb8bd880530034479802318ea525c6038c7718962efc62b8ad3005212146d68c2d014e31840798a851a7201f40a4858917e231a43e9869b01af035c05040f398c230b46d6848511e6301c63b8c4b18ea394c10889030fe21054a788bf101720e5c1548ba3169a29e47a2877f071e350c1df84d701ba2c7431440b98fa61b1c63440a78e7e029c5438a85151a39fc69c89112ab201ec55d8a8f084a1ffc8e39344814f1cfc416808b079e075c1c98025011224b41cb82a91682264453c8a7f044208641928e7f1222327c23c84e315de074418785f70d460c72014c00d11e6008c63b8c4b177e00a40538a850172528c0d88c0718ae31d45d18301072d029e62b8c7500fa029a05cc0231896003447980290c22301c63b8bbf18ae016c053cbf118d2301c63a8ad3217202843e9839717461ecc7508e5917b208bc55f40a1900a026c3e480f726160f4a02dc3cf18ea2b4c1a4807d1da2107448189a9139616948a38a270b7e02cc54b4029804631dc62b8c6128de02e46348c75292e301c63b8bbf15a600a45438a85151a267c4d58d3912220adcae485ff0b12241c34b869b12820f440b08fd517b253c428d8fcd014100a64168c0718ee31d404583cf00520e5c1548b41174629e453f82211cfe244417d892913220c9417991d903b21054a789361170900a64168c0718ee31d456987e10fbe009435c86bf03fe058434581830d2e1a1c2b0919d00ea29e453f916d1cfe244420a957705f6137416540258fbe1f843e983cf011657a40e5808903a22a3c3f8891d00f603cc53f85bd122207ca006c02318ee2efc62b8c75001a12146d6805b004a31bca2f82b904a21f5401c8bf100262f641a38c6928be004c5ec8c7518ae31bc3ea8c2d1b5a121463b8c4b0092029c1648029150a34e40a48f0507d21a5c1a28fa30dfe216c2b08cfd0d5500a60cb81cb0702105401440a798ea315c63787d50d360f0a014c7f10fd600a416487c51ebe1aaa03dc2b72b9217fc538403998ea0fcc016964114a62f62012c05b004600346168dad090a31dc6258bbf18ea04f462b8c6118d2029c5f8878f17461e3439f8787185a36b42428c77189631d456980c30fc21f7c3a88039150e2a14545899f135634e45038a250bfe241c012894100f62f641a3826306d217cc7a0957f041d01ee569891d12a22fc460d882d185a12146258c7516d2027c5c28b1d0d3605cc0918153084100e62338197082a00e410785ff080a1a942f98a7300f60f32053c78f17461e3460d8787185a36b42428c77189631d4569834900fa11945008a8517b2022c0cb839303962da42c68763170a2c7453c8629070a267c07282191a09016e011800d177e315c02d945f014e31a463a8c6f0faa23bc6168dad090a119c63b8c4b15a6059c53c8a7b14e629f4519899f1356350c2a18ed31a3e28940cb839303960fc41c084150fe206745ec83470416096c4ea81a9043e28ac85e875706d2101443e8aeb14e22a7406580ad098e11ec1648a390b3906a61f8825b125a25e44948991068e088c3ea83290f5a21041bd85cb153a039c07486a500022bac47f85f5063906766378c7500262e8c3f58a2b06820fa424d849f27ee0ef47ab416798ea31bc11187d508ce2b4c15b95c90bfe05247828f69123a29c403083e90d2e25d44ec819d150e2a145448a331356350c769816717b20d1c0d2821f217a0fe43ab8f4907ca21f43a184230c7e03ac31241a59326069441d8f75064506963fd82950f5a10cc1bb416788764fdc7ae83df02ce028c0b482b110b606941aa419d98ea31bc3ea8f691e0a1a5c0a483e9056e2b4cae485ff14e20f24233820b032e0e4c0e583f107022f6420a894d0fe24fdc0ce92af02d20d140d2c2bd1b364042053cc6f185a36b42428c7718962efc63a8bf1293201f40168a01150a2f648d6915d03960fc412783bb151e24b43f8878506c2) (ReplayFast.packedGroup 6 0x29c42b68330811b02241e4801f0cb61a7c3508925123a24844c6829f011a2bfc0568f0f0e5a1dd49578258811b0d1c10f8757073a28dc5798231126d022632d921109fe216c957404980ae196c02480ed26961ed43198773022900966378c77177e31d45f894992682212453980af17b1007e02b865b0c4618bc18484bb073e1a2c2ad91010bd6183cb218174801b0004001865b00462efc62b88ed001a00945f8827b0112015c10d8805003d022662b802517e231d42808c61027e1cfc5ec8347001e02240bd831d14f229cc2fd85f9146626ac73f8d1f0eae0b8c1f1853081132fc463a8ad30d2e1a7c350808901062e12012cc7515a60fcc0128b4118c2087c10d8ba2811323b40b6916927021682012c73f069201f41f9806714762a145a08a7914e60f8c17d8221043228cc14489b9004a533404640018006196c0118bbf18ae31d456987d30faa31bc476800d0002015c10d88051746016c5f8801f8136007c133966526962d6422a9349091e1cda02dc21f00fa414c0288981150a1a8413281c70522010c36a90d7151d0006001802318ea315c3ea8c6f001a1f7c3f087d3177e2b4c630873f00b6028409f8bd9068e003c0448a7914e6267c4d58e7f0512347c1f185fb0bf20b8c4948b2b123a08649118000811304fc5ec88ed02760f246308c5718ea2b4c20f85e907d216840418b85045245a442e87bd06761b72041c91d001e0d1c39f8089026226a451d808281432efc63a8ad317e2534c1a4905314f229cc10c8289137202362fc82d280b7315c630873f18ea1f5463787df0fc2119c56988b10d42010c48e805b17e204fc5ec8347001e0e545d18229170a0224098867313522a1410680e3151d0226143828d04c626c451f8083950a038c1f1892880b71cfc03e8a3b150a0f8c17d8adf151e015636a8264801b23b432d86230c5e047c39b868b1aa218d2001c023000e0034001802998d2010415c825118fe222440b83eb278d000e0068023189631d40038c21177e315c0018c0721d22e8c6348c2118ea010463788f50faa00a4a0e8449011e233a014cd891e3251d2001c00d0046312c0038c5718d2119c439887118ea308434d8bbf008231bc3ea8cdb060a29e453d8a731466267c2a18ed31372274448d87571746086402a8003183600a4a0e848b278d00a6444802880071f5466d8a7914661d5c53989d114f63b4c34d83051c9e393417a800280ab1a6c2cd840d0b3900a625f804118de21d44398c7518421a6c5df8ad318c251d41818447055e2e1425281f51f22116c5f8808d07e6032c47c88fb120a24744c687110ada0d743fb81ab033d00360038c210046312c62b8c75001a31bc66d8a7914e6350c4e880290f0e0ae41288feb18fe2224153854718d2209c40b88f515c2016c3e840298046312c62b8007184231d40068c6f19b629e43ea8bbf0a8600a46039497072e3ef45d1821918d223d463a8c6f0faa308402a8c61119e3624047844880ab301c6258c2118ea336c53e8a2514e627444dc8a7b1da629e473f8a330faa1a6c569873f06fe3c042cc802517e201542428c2d054e28f403cc56d095227a451c4055a54e114c7b8881f099500a60118c690046315c5df8007001a31bc0148c6118ea1f546258c2119b629e42a18a7d144a29cc4e88d4314661a6c569881700aa121461682a7089228f42a38ae10fa22c142b4805b043e28ac7a484050c09016e616874f102e30846258ba305be38c43da86ed060e2f642778edf08960ad4527881d170a013403c405598c21d3c40b846718ea315c63787d51842336c53c8543135622f42a98bd9068e015460d805b162228ac5f883e90706115a02dccdb14f63b4c3ea8e4d1c9e0bd42e68a7d144a29cc4e88a79135628cc34d83231322265c4ba89c1149a258c3d6880306ee020c2e2859b081a10dc32681850e3205340ed402998d231d46258c2119b629e45198d57043239fc53d8ed30faa16646d78f0105e21cfc2338a7313a21a6c5698003005230b415385f3084228e42548289017631f2014cc2118ea1a6c3ea8cdb14f228cc53d8ed314e62744233873f05e2355c7808daf1cfe16640018c1b174608642a18a7d144a26e44d58ad30af254ac014840507e60d6c2bd8bf1063a1fc422d85fb0bf22bcc4728bd91656248435c81a121a100a66108c7515a600940148bf08007173416684c3000500a66108c750af2116c5ec8347063a17ec2fc960319162caa012c349063a2bcc54a898906b90036011814b000f008c6258bbf18ae31d45698c77001a301ca4b800718de517c3ea860b074229e453d8a7d14fe2e8c4cf8ed3144a244455d802510ea528c6d682e906ca4b3c1108b8503b23f3406788c11186109454e82ef1fc218f47f987870df900960118c57001a301c5df8c75000e31bc3058a731a3e0e845d1945f18ee00943c38251036612140eb81cb17b21fc46c94025980e31dc6258c75292e2efc637860b14fe244455d8a7d144a29cc68f83a11746088c012848503ae240c0cb81cb17b22fc420a87f118d22d347a288b90f0a0e3c1df927f1faa45b41f08d55037a2de41a2402598ea31dc3ea860b14f229cc68f83b5189629fc4888abb14fa289453d8ed314660e845d1822315a6184402d8bf118d2106c60d8e4f0ff224b44bc87ad157e2f6496781bd0329001e0068023180e))))) (q (q (q (ReplayFast.packedGroup 6 0x144634403b804631d45df807d135240545c2800303d200ea022c003004601145f88c690cb6015c42b827b0142026c9a580ac808b000c02b865b0c22008c5df8c5718ea2b4c1a4807d07e626044d48033174600c410f8af9183626844cd8ceb13724854634809117b210ac83e84751ce2060405b8231046a053c47d8905128a2634077829d008a0b041394091a4224a9437182bd09f63bcc19a838f04a6040a019c02318ea2efc03e89a90006196c3d993f500662f6483e847501ba08bc31a809126964b64708963e815b282c39b873303da079c2f282bd27024a12053c1270876116c27b82ae814730b460d84e10be61b3c10f873f18ea2b4c5c28eef008a38cc11982450bc6048c3fe8a2f13c20d2c9118a932476136a01dc3470f660cf463a807d085626a41bb8379231e08bc06e8b85012219a40b68c8326424e6a012c6d10496091c15e960901e205a200fc33d07764a94937803b071a126c244810926c500060118c69004600046168c7700062efc62b8c7515a6007c637945f0faa1404012805b0be6029c5d1821f168210140518bd9068e0fe41ce83c30e861d0434f8a71123a01840468aff13b22a1c0748a33133e26ac7a4836906f2108c219850a814731d462b8c6f0faa029c5d1821f16820fa41e48ad308764fdc1ef814505560d0405191e5170a02b42b48b0500ea056442d40ad8faa2d0420285f30a0229c448e8921015a02bc57f80e10196268c1b440afa1c20a32056c5f30d9e1f5443f830f0eae28bc5188d1f1a22274452b83f11d8a0e4c2a082990665029e63a8c5718de1f54280822308ce2b4c130801317b20d1c1e1869f0d4229c44bb808d150e2a2451989ab1da60692046c78904b60a52041cd1f1a220fc48a1405b8c461b440ad885b0a320af2012c02318ea315c5df8c770002007c63787d50a02088ca2f8c2d00062b4c5f8949906924d0403e83f3024a29e453989a9150a2d0451989b907e2457410c802517b2011c2f98ec505122b8c5758987009f05441ae40478c46056c3cc402585c60cba00fc023185a119c0018bbf18ae31d441688ed003e1d7c40280250d9e011c0278bf12cca4d240288ba300623fa410f8c1b16820fa402d8bd901061a7c2638b4502f5020e2f9839d068e31d410f8b41080a14045698a71123a264c57f80e9010628bc4bf899b217a45641b484bf008a0324a268b84810717cc3678d1f1a221e241c9825b03be18aa02dcc1b0ebe23b44168c2d087605949fb8b851dde2d840228171071e25fc6f74051900a23b419e87b3278221ac23e8ac0809f2efc63a83f3005a59045ec80510979011e40288ed185a315c63a8ad30fa6055425b8ba31fd2087c02d8bf101362d543e48b5922ce0c5c72088050ebe23b4416878502ca08bc777826f02e225fa012c00300462efc62b8c75095e00dc5f8807d07e626a40128b410426087c5d187b327ea08f40484025900a315c63a87d302aa1f2c5d1829b15f201444cd89b904ed007e00188ed004630b45df8c5718ea318439f801f004a2fc401b86cf0be6011c34f817b0b4e29e42b6943a808f008c616800318ae2efc4768c61003e00945f880370be631d4280873f08ce2b4c0238ba3043e36bc1ce8b41145e101468f8d031a2209d44908ec505ae0bec187894d09c60cca023c023185a000c62b8bbf11da318400f802517e200dc3678c750a022b4c114833d011a2e14560816f03da102404184a307762f6201bc623008d009663a85010e7e2b4c1a4807d07e6019c51d8a85168229e4539955905f608645198289137205fc3aa85f50bee306c26388ff1312051c1ae401f8046315c630873f105a30b42338003177e31d43e987e10fbe007c36785f3004a013c0468ba3043e00dc145826304720f344fe8bd907d222a40e240379746087c61685f30d9e31d4569834706960d345ec843b014200dc1878921080a107c53c8a73133e490c4e883b11cd5028647693490676101c24c408d804630b42f98c570e7e000c114833d1b6a2e147778c1b1c660ab43f88bd908760502027cc2d0be61b3c63a87df0fc21f4c630873f08ce2b4c34b88b10d42010c4908977011a2e8c10f839517b200dc1878ebd050d00de5d18c6111da30b456984a509c600dc60d8fe9242a05945178b851dde08ca01bc8ed0cce49042f3812128c200dc80481ed134e013c01e94f8811b0f2461685f30d9e1cfc5698261045236d45c28eef1836020c50284e11c660bf41018244804b17cc367873f177e31d45698bf101420d2476186a116621ff456f401f804631d462b87df0fc21cfc0018709177e188c0238bf1069201f451d8a852ab20bec0128ba3043e2be402890531336099400f82750c3a1db2012c02318ae31d45df80030c46011c5f8807d14762a1417d873f2ab2278c1f983490fbe1f843e98709067a36d460d931b09c21fc43b6825f287216f42f284d5003e414c1c387530192145431e860e803f31d45df8bf107e60d245698acb1f1e05dc4cd89b904ea50941b185f50bee08042178b2a8003008c0008c68801b23b432d86230c5e12ec1d2810d073d0006001865b004631dc5df8c5718ea2b4c0008501001a31bca2f8057003e00941e4885700922e8c10f8b4107d23d740448bd9068e0fe4046840502f629e453d8a731466267c4d58ed31a3e27443ab90bd06d20b8c43e854112a6) (ReplayFast.packedGroup 6 0x29e44d48a8505f21fe4a5390150615003e007882d00021e1c0118c7700062efc62b8c7515a600cc603949701222fc4028803b17461e9460d8c690bce199c78b88051cb24bc4b32858b04aa2d949a48ac1026e18340ab405198ee301c04c8bd88077008c0d840338006008c62b807300a2008c9fa8bd9000623b401d8033185901ce4768ba300621e9460d403782d631a2007c02318c2000463b8bbf18ae31d4569800f17b20d1c01b8c0729e22afc58987650ea2071c6db82a8806f008c63a8bbf18ee0004630800f17b211945f883470006315c3c68c1b0f1e2e8c39f8c691b6a1f4c63a8037037606dc34b8192801f000c011800118ae31843c68c1b0cce1e3c5d1878718ee2efc0078bf100e631a463a9497180e2efc63b8ba30cce003c5f88c610e7e20b4569809b014230b42f986cf01c2028c5c280970552590453c8a7314fe10942138a33133e350c1678d1f122215642f0935f13222bbc179862b02323e22039c6670a11003e2f3882d18ea2b4c03e83f3150a024460388ed14d236d41dd87f10396071c35c841508c21cca000c02318ee2efc62b8c750002301ca4b800f18de517c47887d50c16140453c8a7b14e629fc519899f13563b4c68f89110ace01cc5ec94f10a3602cc9db81790b5901ce0118c57177e000c6038c75292e31bc3ea8b410432182c53c8a33133e29cc68f8a7f122229ec7698567017214044c3807318d22fc410983a11746187c0568089016e30b205ccad30cd2199c5c28c1b26be228a05bc6970c464d245a886cf0be6169c15587f125c502b6011800318ea2efc6038c6f18ae1f542809497168208643058a731a3e29fc4888a7b1da6159c4c3807317e231a410983a11746187c0448c2d04462d3453c899f14662b4c0568b8526be23ec57584190986031c60d86cf02b902b614183bf02be02e4b0d82bd09f21172044c373011101ce1da841d053a479a007c0010046301c63b8bbf18ae003c0398bd909ba2e8c3d9809998d22b4c63a880b157d01ce007875f00462b4c63a8c57177e31dc0008c07292e20b40488bf1000601b461680731746087c1cb87d318d2201405087c92cca099c2c5916722024d2460d8785045e0264307863d0cd205c45c2897f1db902660648a6d1cd610544cf8b0080e7008c0d8800e80db196c02b8073242255dc37982bd1dd60f1a007c0230002301c63b8bbf18ae31d45698c610e7e003c616809917b253c41a3806d160217d44d58e7f2ab22c3a04cc02318ee00045698c7518ae2efc6039497105a0244056800f185a318439f8bf10006028436785f30132038405d8ba3043e0e5c11b83ff0fbe02dc350804312420fdc49f8a87151a267c73f8289122239acaac834d01a214dc54740bb804630b40018ad318ea315c5df8c07292e20b40488bf1015a02842f986cf06de318439f826101ae02ea070cbf118ee31d434b93490bd238243f382ab14f229cc3f887fd0ffe1f341448d1f13a2151c1a6830d032d02ee1308023185a000c5698c7518ae2efc6039497105a02445f880ad014217cc367836f18c21cfc0768b85018e025c60d8eef09c20a847198245140a0f5405d40c78552590453c841514664b0428b8754812f179c05087d301c2025c2278cad2582183c26784d30aca49640b180c681c31edc2f387d3273a1f84130882d134e0af407087c902de16c4021873513260fdc0e4908305e503b6001802315a631d462b8bbf180e525c416809117e202b40508c610e7e028c60d80e90fa62b04154850102de118c53c40e981d2113c07c81e5213229b40df8267109e1cd2074c9a702660af43e480e122024c7a070d6651605028e2f387b7009a0d0c2a6903b26a10266011800f185a000c5698c7518ae2efc63b8001180e525c416809117e202b405085f30d9e318439f8709016a2e8c10f839707fe1f7c05b8697013219a433380a2816f17a41e68a7914e60d2c1a6899f248627441d8836c8133008c62b8001177e31d4603800315a631dca4b882d01222fc4630873f001e02b405a8ba3072e1f4c05087090132028c2f392411d161cf40c381b91faa269c4ac4099814202643de80b9134e08aa04cc5e724821cf40f289a70ce221a404c85b1022e0cfa05acc2d014217cc63b86cf06de318463a9497180e2efc13080b7016a035e31e86690cce0a945c28c1b07aa13847198a05048a02ee3ff837c816f1a5c9a48e090fce579205ac261185a02842f986cf06de318463a9497180e2efc05a8b85016e306c77784e1054238cc1ea8a05048a2b1417f837c816f179c3db92411d161cf40c3819103720f844d3841510c61f4cb2040b5816a02e409980b68173113c07c81e521321cdc0df8a6c816f269c15e85df0e7a1ccc0f585b115a902d62f38b35248216d41a140a18c460282056c02318d10286368816102b60dc2007c02318c22b4c63a8c57177e31dc0008c07292e20b40488bf10006196c007921101422e8c1cb87d318d2269c0da40a195a631d462b882d01222fc4634809b8cb648444d381332696508415e86330b5e33f2007cc0718ee31d45698bd929e213741a3800f157e0edc0368b01162608ec05a89ab044238ec06e809b0bf22bcc47c8995064a47644e58d390292107c3ef891c8137196c1cf4091869201f420e89cb150a09948ec81c71626155458f82f5043e088466f405197e2)) (q (ReplayFast.packedGroup 6 0x31840078c2d001a00640088bbf002e45445d1802f1836138462b878d0e7e19a463a9497180e31dca37836f00962fc405a80a10be61b3c07082a101d21f4c7e984352c8229e451d8425084e0b3c3988d9680971cfc334841d069201f461a8b3114761ae436c86d70c460c2464f91010ac607e42db4017802207bc00b8045001a00641c8866900963fa43de8c6911be050c0d780d91581012e0258c68808b0164007804517622db4324932880b3003402c904b008a003c5d8801100324ccc121802f8cd200bc3db854d0d6a028a02cc04517720034008800f176200645418baf1776012e476811a808b0044007946f001a0ebc38181e3002e2dfc0228b88800b10ec0024045801a0ebc38181e3002e2ddc476801916fa1cfc3c5804b008a160c35c86cf0c464902025c3af170e0e444768703067a122415d843508762e043e989a702810116542858312aa072a00bc8ed067a003400c8cb5042e07bc95285df0cd2217c39e806328710046007946f009631dc6258c2d090a00445c28b1d177e00341d38c0707562e8c6308ad318ea006462b873f002e1e342708c6912160a843ff80451a7201f403d8bf1151e027c0e78058808b280451d8a850c52365c0cb80dd045e10546a0401798ae0e9c6038ad318ea01b439f834900fa0fcc1c28a1f150a065c1068ae30b1a275453c85731466267c14485f711f608643ad836b019e010a008c10f001e012c2428c2d1896318463b8bbf15a631d4a37800d0032315c39f8045183650643c684e1049231a421c890b0fe21ffc039808522a2301ca4b8ba3002230d40498bf10182005c5438a851466267c6a18e7f1a7209f47138d97120e247444085f7161a07ec4a08a98802f003400c81970702105400b408589c2312c63b8c75001a00641b78467077209842878bf1013e01640d18ac480e726cc4da892900f629e45398d431a3e18a40d68196808b315c2428c2d189631dc5df8ad318ea003400c85070cd601148a88c07174611641128c3517e231a40398a851a72162434b869b068901ce39f800d003220b41e795e9032e08341c08a8f125a1054236801700f61a6c2f98a7914e629f414489d1144a0c3c0cf87190a96103a022c50718ae312c63b8bbf15a631d40068019008a143c036cbf118d2119c39f836f105a027c061869b0be607343ef87e114e617fc03d85e905860d5c144404b801e012c5dc8cbd176d012e0068703075e003c03580a90032012c022855716fd012e03580c4808b1edc5b4400fa8de003400c800f008a2efc18f8c6118ae003400c83910a4a2efc5c283ab1746021460d878d18ea31a4006839100321494053840100fa28ec042804b00e50116007800d008a01b45dc800d07220064292840b176e02141428e4a810b196c2f381bb1b6a014429088970b1e0b9c3f6406d801a003c0228019072214941d78b7f081651bc5be80a70e7e1e2c15d8a3b00da10a4006839100320114292804b0816029c15d8a3b08020ebc5bf8b7d0f162e1c039c8ed067a12244d381d309ae36046cb822f03ee0a3c675809d14f64efc3e6406d8cb60cf4476946f037629a46da925d04d620ac189858f020d01161d48018804300643818c9b03c5003e0228c4b18c231dc5df8c75001a0064a37839118ae1cfc0368b8507560e9c5d18c07001e1afc042807318363fcc3c684390492022422d8021011631a2044c6bf18ea1a6c5c28bbf15a61004a69911306920fcc87d8a79085a10bc0ea811d133e24a448e822106d501ce3db80510cba11a468386330bba01ca042c2af010a140a007cbbf001a2e141d38c0707562e8c6258ad318ea184400c836f0112306c0488bf10876116c00782af0c3615749c0868906a9024639f878d08720d2403e83f314762a1417d91ad151e248c4c3807b14f229cc4cf82891372441464f84df019602f41b5822106b90226028865d0c66110c34e406d8722427c74985b500da4bfc346406da13e3a4c2da946f0d3a01b48a882f7174501b607e91f302162fc2028c4ed09e24a941574045808a01b4028800d008a102c054801928de0e441d78b7d16fe0224010843b08b60abc5c0808b934e157c56a8409001d02261d78b8716f62e2420580a90032100488984151c960abc31e8ff3170213b426781f51a0e18cc039c1050d190146022805100db2edc5da8bb91c5a2db2028c045001a02a4a3783af16fa2e245bd8b7f00a23fcc2ab4051801a102c30880190a0e1edc028843b015501463c5873f075e2a6c5c395ad00320dbc20082bb069228ec5428d67011646b44968a8f1246277403d8a79051244142588c9e808b0034054801907224b4a01dc0eb096624b2010c105004100ce7ea82bd0d02079407c821c805f179c190400f887647cc24e400d8046052c007887510e2008c62b8bbf15a631d400187091b5a528c63b946f0cb6015c64092111836204415e825727fa0034603949700da2fc403e841d139647642398317039200bc5d1821f15da38743d2928b079a26844cd8c690fbe1a5c0be8ceb137239643c2827115961d6490a834f0c6212fc41e838b0c1e07e449d402f8cb648444088057057a095c9fe8c810f664b3c76f804b02060a4c31a963f0e49003600794a3000651bc6d68c81004631dc62b800d11da11140398044801f008c0a5800e805b0d1c3ea934100fa0294017802d0856) (ReplayFast.packedGroup 6 0x1c0c00d400b800a00246388bc1001a008c0108c2f001e00240028c71001a2f040118021185e002c00c80411ad231e400b8c590782318c3c88ad7042a392c00e8a3b150a04ac30b81ca803b141c39f8019000a28c413183590eae512c3eb80430252138c356400b8012002c5f9400f99fe3072005c009001630bc1e0800d03de008c00c801d11d6388c6a58337001d00766318c590e7e2f041a4800518e21e4410a8d6918f2005c05f8df91caa185c51d8a6e802f31646318e4b0c2a184c5378e810629002e0068005001231c46318c9b00323272004c00d000a008c1c88019004a2ee438183af16fe07bc0048c6511d646ac2238e23008209b46a583371ff64a8429f841080130094006802300322ee438183af16fe326c61383910016085462887d50012005c00e8cff1829007621d86691936309c0f780051d5e01345b18069189e00bc69c814918ba0fa47ae93f7003a035200bc623002e3172004c00b004a31443ea800d00462ee41d78b7f0cd2001463f80190e06326c61381ef075a1c2410a846717d60cac1a4807d2682295c5428a7914e637e46cf83f122ba0044519899f13720ecc4948087125a2a3c7578b63132227c44c689dd01ba03241b5822104320ca4420883b0b9e01741ae88310b5a02f413b8009118a020a012c025002a001498040258016008c00c800d075e0094019803d0062010461885f318b61e4410a873f0faa040453c814906ae0d7c0574041a35600fa018c03104fd00f6005879100461c0c1d780250066010411187f3003210ec0068709042a0014b1c8e4915861e2436785f32b8a2a1c5428a891f8a350c69c8ed31d5e013416e841f01ba18ac26b84e5007a089c9c0831723c9010601180190876003422d82af0dca13dc5084033801a002c0118019006601040128703042a001402285f30dd62fd407f8c5b0e7e1f5413a8692808b1c0c48686f911d607bc03f40418e06326c1d7921b171100ce011800b001a088c45e83af075a00641b7800516fa00840204025801a008c00c80330e0610ec1c88623008600949bf40438c46005eb0d80168067308401183af075a002c3c8801906de003410a803317ea03fc56d8b8900fa28ec6fc8043186232c439f87d500ce29e453d8a3305120bc46ab86150bea17dc10c83a31b2d010e31791548067308401183ad001600641b78005006601063f98791042a5144486807d14762a146fc83151e7e00441f886170ede1da4102873080671c0c00c800d000a18bc8aa82970c7a0e940288d81061100c6220913e803736f464e8b9c802f1b440ad82bc80170014005932a801f3fec42e400b800a317c5de800f000a00340118019001646ac633400b800a00340118019177a0ebc5c180211856191460c806903de18f45b18c4f1d5e013462f8c550e7e2264567821518e6002c2f98017281610ec017826306b20d5c00d402f8be61b3c06e8a01150a18ac20984d7092a00f400e95a6803700145188d392bb60d4409484a50036570a00bc5f30d9e1cfc1a48ec316620a243fe8ae314f2019c20f8042801700140068bbd00460ebc5c181ef003218f40108c2b0c8a30645b180c900d2313c02688990732002c0118019087618f40028bbd075e2e0c00680211856191460c8623189e0014633815b250e00ca005c00518e6306462f8c550e7e2ef400682152c7614a41a4807d14762a14aac8d67002224b44eb8017001608641b589a119d61d5c4b38758802f188c1308c5f193e135c633803d02b614cc03a40118db210bc132400d800a00340088c6305a2005a008c00d0022036c0174011801a00c411680410a3a0044205870524190106018822d001a001401783af16fe010458e86f48083111c0068005055e0a5c31e8ff3006f014489d903c805f00c4017822c80630034002803117720fecaf7401188160042018c0051cee003401783af2c7100be017800d193a1472017c00d000a312482a8b82801f1c0c5d0400d801e00342404011800a2e8462f400d801e003411687030dee02c2006c00f042a0014287800d0e062ee45de8bab23e61c52006c00d000a39dc007911b193a1a3a007c00f0032008a007c00f2812004200bcc9518e1004603580052655003e0028e7709ce31fc6fc806b0c9613347e2400da3e602c2002c00d000a003c008800d001e00641eb8004801f003c002800d0032128407a8017003f56b434c8bbe802f003400c8005001e1284476839103de3284018866902da3fa40a188df01b2204415e80750bbe0cec25a873d00c6175a007c005001a003c05480119c320f72007c00f0296003c63b800d000a00649fa80f5177e0eac5c28c4b18ea1d7c1b785bf08be037c5f891f300de30b2007c00d000a00649fa8703176a102c29c82c7175d0016006800500821aa400781e318d1003e0078005001a0f6c00c400f801a0014020800f015231a2007c005008231a4002800d0032111c4748041007e1aa41c883af0e060cf472b9389020e2e0419e88e90dee424416c92550dfd00160088045177e003400b8b85074e301c1d58ba3001e318463b946f005e306c7778c6918ae00341c888ed00320cf42448c2d177e31d44d3801f00fa2fc421d80050fca050200fc4e10f1a23b40068019140228ec8b28d970c4608bc0ad801e805f2efc0068b85074e301c1d580371745005e0228c69008a))) (q (q (ReplayFast.packedGroup 6 0x301c5699475031230840018c571a5e1cfc3ea860b01ba29e453d89ab1cfe3ef41448ed31c7608642fd85f90b3223ec0404011801a00540048011003a006c1c8800722a22e8c60383a7170a005c003800508a204e41c4818d01f240d200dc00518fe006c00ec00918d1006e0068c210012004461685f3283a31840028c6f18ea001ca4b8c0715a6005400b845118ae1cfc3ea83a10c160dfc1ec8ba314f226a451d813905123ef42a1818d069a1fc42d54017801231d40038c07000a31bc6308011283a00346108c2d0be62fc400a834918ae1cfc75b801384ea29ca008c0070012301c0068015002245441d38ba306062e12008c009000a31bc63a8007292e301c569800d002a00448e486e717e2427c03e8b85139631a4373865b0c6634bc08280050dc240d415e88e50b2a16bc20a80cd0ad22c12008c009000a001c00688f51e3231a2004c007001a002400a400d800a517c00293010017001c004c1e30045001e0028009000e0064005801b001a38ac5d182e1003d00360048017185a36b40028c770036002c003801918de2efc63a8c570faa00445c2801f1746004c2458bf118360944777807d2682108c5008a8514f2457400680470d9e17cc75a84d9059e0392008c0171b5a001400380190036002c1c88009021e07bc00894990b5212e49bf8d9527020954ae184d10aa249ea008c00918ea00146378c570faa005c6168dad18ee006c003801906de2efc23382610026122c1dc8bf1183609444d9807d08462a148ae80111251005e00380190036002c1c8801680370024005800700320014a2f91ab18d1002e005800918960014003801918de31d462b801b18421a6c66d8a7914e629f451989d1144a007461682a7234e38ac63a800518de315c3ea8bbf17460ae485e840d00f1007600385530031006e0048c75000a31bc62b87d5000e00640058bbf18ee006c6d68485003a007c5d1801300722fc200ec009003612146168dad18ee31d40028c6f18ae1f5400380190016312c1c88bbf08ce043c00e8c1b04a25064634842314ba1fc43fd80210f7e52643bd843b1b2a12e457a84f92b8500861b78ad318ea098412783b90f0a135c039401d8012006c6d680070032002c0028391087e52649bf8d95097231a412a80712b85006e004800b000e006400d801f0039006e0058005000e0064004845f259e47cca4c400b8012312c63a800b18423184002800718de2efc62b8c7f0e7e1f5466d937d086a29cc1ac8a570036507461685f304e9006e0048bbf18ae00146378c2118ea31849be821f1746084c3ea8c7f000e00641c894090042306c00d818a8043001c00c844707223dac32e803680370c5c72640078012000c6348de7003651bca518dad000e00140048c7718de2efc63a8c570cb6015c3ea9211254a0af40108bf100262e8c15c821f16820fa41ef82b118d1008662b8c6f18ea161c00ec48d1745006e0048c69003600245698c75000a31bc0008281000e31dc0058bbf04a2122c5ec870918ae1e1c0e08b85005a2fc41a387d51fd6012461683c301ce17cc350869f003a1e24543899f13560a24623926908ee07f200ec6cf0be60d1c3ce875f15a631d43f887fb0ff220cc00e8a871356350c14482cf01c61d0401d401d8d9e1f540cb808d082a29c43f582b70806088414d82d514fd006e0048ad318ea001463780010502001c63b800b177e09442458bd90e12315c3c381c1170a00b45f8805b18d100360048c6880170024002945e8013002400588210019002e004800500362f04638800b0722006429e801d183a33fc617401b800a0024010800b00362f0c6398c310a7a33fc60f401b80160064010801b1762009c0028bbd01ea1ea40178bb7001a102c0f780f5000a2ef4551800900320e440188bab1b2a4dfc25c85a904aa4e04ae184d30aa2382a018c009001a0e4400c80310d9e17cc28387d50f52085418c803d14ae2a141f880111d8a15044ea804114f229cc51989d1008a010c350814d0389011602f81c2808729c434f82b300ee0c742a4819e8083001429d81490d3e0fd201ec009001a0e4400c80310a0e1f543d48709000a28c469c95a50a761a8434f8a7100c210c44f989d90b2a173c7a48adf04d23b1454088408063188c21886370bb6453a013cbb1000a4c64013802f9b3e2eba013c48b0011006e0058019004200140068009042a14f4381801b04a219a4013802f0062011c3678d9f0026304c5f087d507e6294cb204031800a09446cf8c16805f00140048013004e09441b7800d042a2adc09a81a7181a309403e83f30faa4d0452b8a8514f229cc8ae8a33133e26e46148047005e15044c38033006205341ae8219092100ce15f822126920dac097875c8063261c51983f308c616b43a1804e805f10bc02a402784a230ac6cf8c18804b0e6c5d8402180160e4400c801d8012003400bc0570899003e0fd8240801b00240068019004d0036004800d045a111c0078e290e05003e004800d0aa602c2006c005002e2ef400780190722003403580091bf21e1c3d4869480370ebc00286f9170633fc5ba4017801e00640048703001a01ac6fc878724f1003e058800d842a0034287800b00321c0cafa840a801b00240058019259e2124214400b804e0026002800918e2318c5e0800b170e0ebc64e400b800a00246388bc10016) (ReplayFast.packedGroup 5 0x2ca410c800f17e2004c61693c70be631a41448817011e0c9c3a08ea30022239420a8f7108e238ec2ca831b01d5004e005800f17e2001c6038bbf000a31bc63a8c5707422e8c001800d000231dc0048d2f00ca196c373805706a64e9c31980fb0ee61de41e288d4801f002c63a800d17b2001c6038bbf000a31bc62b860b14f2267c59483a117461f541a3800118ee308400491ff001e09443a6888903264f1c33b8288801f002c0008c77184231d40028c6f18ae1f540038c07001a2f648ff8151177e182c53c899f14fe244471b8311292e0b6c53989b905d6105c1f789ab14660d1c17483a100061c24004875f0b5a257c4bb81dd0f5a04441ba400d8016000463b800f0052002c63a8007292e2efc62b8c07000a31bc3058a79133e003c43a8367019221c451987d50006000463b80090eaa12fc0068451002a00fa006c00f10e2001c0058c07000a31bc5df8c7518ae182c53c8a330faa1d5425f800118ee000ca4b899f10ea0d9c064800d00121d7c1d08b4d17462fc400988171c7e005493f9167082a034c3e84015a3fa3d9c008c7230e3e183a007c0070016301c0028c6f177e31d462b860b14e626e453c80090ebe0e845a68ba30faa000463b8c2115a6003c61685f318d20b3c40b8e3f07d649fc8b38543160a1f442b48fcb053602545f88349284a0b94144400f8016000463b800d8aa60022000c00b002230b445e8dad000a31bc0038c07177e2b4c63a80090ebe000c62b800104a23fac3058787057229e4539899f1a3e0f2c1f883b5125a25e40068bf1002a2f6455f800f16510056003800b180e00146378bbf18ea315c3058a731a3e199c61688bd11e200243af8283169a005420a9577089e3b1431b85db03e100560048005000e0a0c96088b907c20f9c8b68b7900a6027430782a305250036003800b180e00146378bbf18ea315c3058a7f12221f5445e80111b5a000420e800d25e9004645e80070016301c5df8ad318ea004400a941717b253c458089ab1c76037400480051a1e094200ac0110012001415c93ef04a1004645e8011282e0002009c00b18d1004645e8005001631bc63a8007292e301c5df80090006315c000865b00ae1f541d0860b16821404438887310ea48441748ba314f229fc10c82bd01924b3c519899f12220bb45c287550a6e3e444c184bf0056183c54786970c461b4c20685a680170024002800700162ef401180192096044c14192cf0049003641991d88013001463f800d002a00440048bd9068e31840028c6f000e301c63a94751842005c61685f318ae1cfc009860a802f003400a801100122f641a38c61000a31bc63a8007292e)) (q (ReplayFast.packedGroup 3 0x29cc3348a33133e26e4019800d10e21d5c3aa923b0432130c41e8fa506c5003600380050012002c5df8001047e000c61091511746006460383a7170a4b3c63a8c6f18ae1f5422482510692182c53c899f1466525c334803314e626e461685f30ebe2d345698289059e31a43a088171c7e459c58287d10ad20a6c41e94248007002c5df8c7500fa2a14003800122a22e8c00c8009180e0e9c5c292cf185a1d7c5a68005047e31dc6d6841d186a3b4476286b9090a1fc40c783088003002c5df800d17b20d1c004800118ee30840028c6f18ea001ca4b8c070006315c3ea83a10c160ba45d18a7914fe03244cf89ab1222) (q (ReplayFast.packedGroup 2 0x1c004875f001631d45df8c07292e31bc0008391003245441d38ba3170a4b3c6168003006a3d1463b8dad082a55dc62b87d52c821214367862302b631a2001c00b000e2efc0009151174600640048c07074e2e149678005047e306c1c88c6f18ea525c5698bf10692000c6108c5704a21f54305844914f2) (ReplayFast.packedGroup 0 0xa))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314786 : (runProg 6 (evenMask 217) (s2314786,get4 s2314786 0) p2314786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1819 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  intro h53 h58 h64 h106 h122 h188
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314786 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2829 u53 53),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z804 1),Z3718,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1497,Z4096,Z1497,Z1497⟩,(R u122 (R u106 Z2155 106) 122)⟩,⟨⟨(R u7 Z295 7),(R u57 Z2928 57),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z987,Z3880,Z987,Z987⟩,Z1619,Z2301⟩,⟨⟨Z513,Z3323,Z513,Z513⟩,⟨(R u71 Z1139 71),Z3960,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1795,Z2431⟩,⟨⟨(R u6 Z651 6),Z3509,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1353,(R Z4027 u53 53),Z1353,Z1353⟩,(R u70 Z1938 70),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2849,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z863,Z3760,Z863,Z863⟩,⟨Z1540,Z4123,Z1540,Z1540⟩,Z2185⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3076 u58 58) u188 188),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1031,Z3906,Z1031,Z1031⟩,Z1638,Z2339⟩,⟨⟨Z543,Z3375,Z543,Z543⟩,⟨Z1181,(R Z3976 u126 126),Z1181,Z1181⟩,Z1829,Z2466⟩,⟨⟨(R u7 Z691 7),Z3568,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1384,Z4044,Z1384,Z1384⟩,(R u7 Z1976 7),Z2661⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2885 u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z921,Z3791,Z921,Z921⟩,⟨Z1564,Z4139,Z1564,Z1564⟩,Z2229⟩,⟨⟨(R u65 Z396 65),Z3229,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1060 6),Z3924,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1694,Z2386⟩,⟨⟨Z578,Z3417,Z578,Z578⟩,⟨Z1212,Z3992,Z1212,Z1212⟩,Z1849,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z729 71),Z3606,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1418,(R (R Z4061 u90 90) u126 126),Z1418,Z1418⟩,Z2016,Z2729⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2905,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z951,Z3835,Z951,Z951⟩,⟨Z1584,(R Z4155 u124 124),Z1584,Z1584⟩,Z2254⟩,⟨⟨Z478,(R Z3261 u125 125),Z478,Z478⟩,⟨(R u70 Z1097 70),Z3942,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1754,Z2411⟩,⟨⟨Z616,Z3472,Z616,Z616⟩,⟨Z1281,(R Z4010 u124 124),Z1281,Z1281⟩,Z1892,Z2597⟩,⟨⟨Z769,Z3652,Z769,Z769⟩,⟨(R (R Z1477 u89 89) u125 125),Z4078,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2048,Z2771⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2835,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z814,Z3725,Z814,Z814⟩,⟨Z1510,(R Z4100 u126 126),Z1510,Z1510⟩,(R u106 Z2161 106)⟩,⟨⟨(R u71 Z301 71),(R u57 Z3002 57),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z993,Z3884,Z993,Z993⟩,Z1623,Z2311⟩,⟨⟨Z522,Z3328,Z522,Z522⟩,⟨(R u71 Z1148 71),Z3964,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1800,Z2435⟩,⟨⟨(R u70 Z664 70),Z3521,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4031,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1946 70),Z2648⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2857,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R Z895 u90 90) u114 114),Z3767,(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,⟨Z1546,(R Z4127 u53 53),Z1546,Z1546⟩,Z2195⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z3112 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1037,Z3910,Z1037,Z1037⟩,(R u1 Z1647 1),(R u106 Z2356 106)⟩,⟨⟨Z555,Z3382,Z555,Z555⟩,⟨Z1189,Z3980,Z1189,Z1189⟩,Z1833,Z2471⟩,⟨⟨(R u7 Z700 7),Z3574,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1388,(R Z4048 u90 90),Z1388,Z1388⟩,(R u71 Z1991 71),Z2665⟩⟩,⟨⟨⟨Z163,Z2889,Z163,Z163⟩,⟨Z928,Z3816,Z928,Z928⟩,⟨Z1569,Z4143,Z1569,Z1569⟩,Z2233⟩,⟨⟨Z421,(R Z3233 u64 64),Z421,Z421⟩,⟨(R u6 Z1069 6),Z3928,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1715 u42 42),Z2390⟩,⟨⟨Z584,Z3427,Z584,Z584⟩,⟨(R u57 Z1223 57),Z3998,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1854,(R Z2511 u53 53)⟩,⟨⟨Z739,Z3614,Z739,Z739⟩,⟨Z1428,Z4065,Z1428,Z1428⟩,Z2023,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2909,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z962,Z3841,Z962,Z962⟩,⟨Z1588,(R (R Z4159 u53 53) u124 124),Z1588,Z1588⟩,(R u106 Z2262 106)⟩,⟨⟨Z490,Z3299,Z490,Z490⟩,⟨(R u70 Z1103 70),Z3946,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1769,Z2415⟩,⟨⟨Z625,Z3481,Z625,Z625⟩,⟨(R Z1293 u58 58),Z4014,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1905,Z2615⟩,⟨⟨Z777,Z3661,Z777,Z777⟩,⟨Z1481,(R Z4083 u114 114),Z1481,Z1481⟩,Z2059,(R (R Z2800 u114 114) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2839,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z840 u89 89) u113 113),Z3735,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨(R (R Z1532 u90 90) u126 126),Z4105,(R (R Z1532 u90 90) u126 126),(R (R Z1532 u90 90) u126 126)⟩,Z2170⟩,⟨⟨(R u71 Z309 71),(R u57 Z3012 57),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z999,Z3897,Z999,Z999⟩,Z1628,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z528,Z3339,Z528,Z528⟩,⟨(R u71 Z1155 71),Z3968,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1810,Z2442⟩,⟨⟨(R u70 Z673 70),Z3545,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1375,Z4035,Z1375,Z1375⟩,(R u70 Z1951 70),Z2652⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2865,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z900,Z3776,Z900,Z900⟩,⟨Z1552,Z4131,Z1552,Z1552⟩,Z2214⟩,⟨⟨(R u1 Z373 1),Z3178,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1045,Z3914,Z1045,Z1045⟩,(R u1 Z1655 1),(R u106 Z2362 106)⟩,⟨⟨Z560,Z3388,Z560,Z560⟩,⟨Z1194,(R Z3984 u90 90),Z1194,Z1194⟩,Z1838,Z2480⟩,⟨⟨(R u7 Z706 7),Z3579,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1392,(R Z4053 u90 90),Z1392,Z1392⟩,(R u71 Z1999 71),Z2679⟩⟩,⟨⟨⟨Z189,Z2894,Z189,Z189⟩,⟨Z935,Z3824,Z935,Z935⟩,⟨Z1573,(R Z4147 u114 114),Z1573,Z1573⟩,Z2243⟩,⟨⟨(R Z443 u42 42),Z3237,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨(R u6 Z1076 6),Z3932,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u106 Z1724 106),Z2395⟩,⟨⟨Z599,Z3441,Z599,Z599⟩,⟨(R u57 Z1231 57),(R Z4002 u114 114),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1879,Z2554⟩,⟨⟨Z749,Z3620,Z749,Z749⟩,⟨Z1451,(R Z4070 u114 114),Z1451,Z1451⟩,Z2034,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z2920 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z975,Z3868,Z975,Z975⟩,⟨(R Z1609 u64 64),(R Z4163 u126 126),(R Z1609 u64 64),(R Z1609 u64 64)⟩,Z2276⟩,⟨⟨Z499,(R (R Z3312 u124 124) u126 126),Z499,Z499⟩,⟨(R u7 Z1116 7),Z3950,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1777,Z2420⟩,⟨⟨(R u6 Z635 6),Z3491,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1328,Z4018,Z1328,Z1328⟩,(R u6 Z1915 6),Z2620⟩,⟨⟨Z786,Z3689,Z786,Z786⟩,⟨Z1487,(R Z4087 u124 124),Z1487,Z1487⟩,Z2063,Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2844,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z854,Z3756,Z854,Z854⟩,⟨Z1536,Z4109,Z1536,Z1536⟩,Z2177⟩,⟨⟨(R u71 Z313 71),Z3072,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1003,Z3902,Z1003,Z1003⟩,Z1634,Z2331⟩,⟨⟨Z534,Z3353,Z534,Z534⟩,⟨Z1170,Z3972,Z1170,Z1170⟩,Z1824,(R Z2459 u64 64)⟩,⟨⟨(R u70 Z679 70),Z3551,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1379,Z4040,Z1379,Z1379⟩,(R u7 Z1965 7),Z2656⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2880 u64 64),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,Z3784,Z907,Z907⟩,⟨Z1560,(R Z4135 u53 53),Z1560,Z1560⟩,(R Z2221 u123 123)⟩,⟨⟨(R u1 Z383 1),(R Z3183 u58 58),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1054 u69 69),Z3920,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1673 65),Z2382⟩,⟨⟨Z574,Z3408,Z574,Z574⟩,⟨Z1202,Z3988,Z1202,Z1202⟩,Z1843,Z2485⟩,⟨⟨(R u71 Z721 71),Z3589,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1400,(R Z4057 u90 90),Z1400,Z1400⟩,(R u71 Z2004 71),(R (R Z2694 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2900,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z945,Z3828,Z945,Z945⟩,⟨Z1579,(R (R Z4151 u114 114) u126 126),Z1579,Z1579⟩,(R Z2249 u42 42)⟩,⟨⟨(R u106 Z460 106),Z3257,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u70 Z1089 70),(R Z3936 u126 126),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1748,Z2401⟩,⟨⟨Z609,Z3456,Z609,Z609⟩,⟨Z1271,(R Z4006 u53 53),Z1271,Z1271⟩,Z1884,(R Z2565 u58 58)⟩,⟨⟨Z758,Z3641,Z758,Z758⟩,⟨Z1457,(R Z4074 u124 124),Z1457,Z1457⟩,Z2040,Z2766⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u57 Z2924 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z983,Z3876,Z983,Z983⟩,⟨(R Z1613 u64 64),(R Z4167 u126 126),(R Z1613 u64 64),(R Z1613 u64 64)⟩,Z2289⟩,⟨⟨Z506,Z3318,Z506,Z506⟩,⟨(R u7 Z1126 7),Z3954,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1784,Z2425⟩,⟨⟨(R u6 Z644 6),Z3501,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1345,Z4023,Z1345,Z1345⟩,(R u6 Z1923 6),Z2639⟩,⟨⟨Z792,Z3701,Z792,Z792⟩,⟨Z1492,Z4092,Z1492,Z1492⟩,(R u57 Z2081 57),Z2814⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z2832 u53 53),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z806 1),Z3719,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1499,(R Z4097 u53 53),Z1499,Z1499⟩,(R u122 (R u106 Z2157 106) 122)⟩,⟨⟨(R u7 Z296 7),(R (R u57 Z2929 57) u58 58),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z990,Z3881,Z990,Z990⟩,Z1620,Z2302⟩,⟨⟨Z516,Z3324,Z516,Z516⟩,⟨(R u71 Z1142 71),Z3961,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1796,Z2432⟩,⟨⟨(R u6 Z653 6),Z3512,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1354,Z4028,Z1354,Z1354⟩,(R u70 Z1940 70),(R Z2645 u123 123)⟩⟩,⟨⟨⟨Z35,Z2850,Z35,Z35⟩,⟨Z866,Z3761,Z866,Z866⟩,⟨Z1541,Z4124,Z1541,Z1541⟩,Z2191⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R Z3078 u58 58) u64 64) u188 188),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1032,(R Z3907 u90 90),Z1032,Z1032⟩,Z1639,Z2343⟩,⟨⟨Z551,Z3376,Z551,Z551⟩,⟨Z1184,Z3977,Z1184,Z1184⟩,Z1830,Z2467⟩,⟨⟨(R u7 Z694 7),Z3569,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1385,(R Z4045 u124 124),Z1385,Z1385⟩,(R u7 Z1977 7),Z2662⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2886,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z924,Z3792,Z924,Z924⟩,⟨Z1565,(R Z4140 u114 114),Z1565,Z1565⟩,Z2230⟩,⟨⟨(R u65 Z399 65),Z3230,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1063 6),(R Z3925 u114 114),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1696,Z2387⟩,⟨⟨Z579,Z3422,Z579,Z579⟩,⟨Z1213,Z3995,Z1213,Z1213⟩,Z1850,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z730 71),Z3610,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R (R Z1423 u90 90) u124 124),(R Z4062 u90 90),(R (R Z1423 u90 90) u124 124),(R (R Z1423 u90 90) u124 124)⟩,Z2017,Z2730⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2906,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z952,Z3837,Z952,Z952⟩,⟨Z1585,(R Z4156 u126 126),Z1585,Z1585⟩,Z2256⟩,⟨⟨Z480,(R Z3262 u123 123),Z480,Z480⟩,⟨(R u70 Z1099 70),Z3943,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1760,Z2412⟩,⟨⟨Z618,Z3473,Z618,Z618⟩,⟨Z1283,(R Z4011 u126 126),Z1283,Z1283⟩,Z1895,Z2600⟩,⟨⟨Z771,Z3653,Z771,Z771⟩,⟨(R Z1478 u125 125),Z4080,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2049,(R Z2776 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2836,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z821 65),Z3727,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨(R (R Z1529 u90 90) u126 126),Z4101,(R (R Z1529 u90 90) u126 126),(R (R Z1529 u90 90) u126 126)⟩,(R u122 (R u106 Z2162 106) 122)⟩,⟨⟨(R u71 Z302 71),(R u57 Z3003 57),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z994,Z3885,Z994,Z994⟩,Z1624,Z2317⟩,⟨⟨Z525,Z3331,Z525,Z525⟩,⟨(R u71 Z1150 71),(R Z3965 u114 114),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1801,Z2436⟩,⟨⟨(R u70 Z667 70),Z3522,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4032 u90 90),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1947 70),Z2649⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2858,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z896 u90 90) u114 114),Z3773,(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,⟨Z1547,Z4128,Z1547,Z1547⟩,Z2196⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z3117 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1039,Z3911,Z1039,Z1039⟩,(R u1 Z1649 1),Z2357⟩,⟨⟨Z556,Z3384,Z556,Z556⟩,⟨Z1190,Z3981,Z1190,Z1190⟩,Z1834,Z2475⟩,⟨⟨(R u7 Z701 7),Z3575,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1389,(R Z4049 u90 90),Z1389,Z1389⟩,(R u71 Z1993 71),Z2666⟩⟩,⟨⟨⟨Z164,Z2890,Z164,Z164⟩,⟨Z929,Z3817,Z929,Z929⟩,⟨Z1570,(R Z4144 u124 124),Z1570,Z1570⟩,Z2240⟩,⟨⟨Z424,(R Z3234 u64 64),Z424,Z424⟩,⟨(R u6 Z1071 6),(R Z3929 u53 53),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1718 u42 42),Z2392⟩,⟨⟨Z587,Z3428,Z587,Z587⟩,⟨(R u57 Z1225 57),Z3999,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1857,Z2542⟩,⟨⟨Z743,Z3615,Z743,Z743⟩,⟨Z1434,Z4067,Z1434,Z1434⟩,Z2025,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2910,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z964,Z3854,Z964,Z964⟩,⟨Z1589,(R (R Z4160 u53 53) u126 126),Z1589,Z1589⟩,(R u106 Z2264 106)⟩,⟨⟨Z493,Z3300,Z493,Z493⟩,⟨Z1105,(R Z3947 u90 90),Z1105,Z1105⟩,Z1773,Z2416⟩,⟨⟨(R Z627 u69 69),Z3486,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1294 u58 58),Z4015,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1909 6),Z2616⟩,⟨⟨Z778,Z3663,Z778,Z778⟩,⟨Z1482,Z4084,Z1482,Z1482⟩,Z2060,(R (R Z2801 u114 114) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2840,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z845,Z3739,Z845,Z845⟩,⟨(R (R Z1533 u90 90) u126 126),(R Z4106 u114 114),(R (R Z1533 u90 90) u126 126),(R (R Z1533 u90 90) u126 126)⟩,Z2171⟩,⟨⟨(R u71 Z310 71),(R u57 Z3013 57),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1000,Z3898,Z1000,Z1000⟩,Z1629,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z529,Z3341,Z529,Z529⟩,⟨(R u71 Z1156 71),(R Z3969 u53 53),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1819,Z2448⟩,⟨⟨(R u70 Z674 70),Z3546,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1376,Z4036,Z1376,Z1376⟩,Z1952,Z2653⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2866,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z902,Z3778,Z902,Z902⟩,⟨Z1553,Z4132,Z1553,Z1553⟩,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R u1 Z376 1),(R (R Z3179 u58 58) u64 64),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1048,Z3915,Z1048,Z1048⟩,(R u1 Z1656 1),(R u106 Z2366 106)⟩,⟨⟨Z562,Z3390,Z562,Z562⟩,⟨Z1196,Z3985,Z1196,Z1196⟩,Z1839,Z2482⟩,⟨⟨(R u71 Z714 71),Z3581,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1393,(R Z4054 u90 90),Z1393,Z1393⟩,(R u71 Z2000 71),Z2680⟩⟩,⟨⟨⟨Z190,Z2896,Z190,Z190⟩,⟨Z937,Z3825,Z937,Z937⟩,⟨Z1575,(R (R Z4148 u53 53) u114 114),Z1575,Z1575⟩,(R Z2245 u42 42)⟩,⟨⟨Z448,Z3245,Z448,Z448⟩,⟨(R u6 Z1077 6),(R Z3933 u124 124),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u106 Z1730 106),Z2396⟩,⟨⟨(R Z601 u5 5),Z3443,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u57 Z1234 57),Z4003,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1880,Z2560⟩,⟨⟨Z751,Z3632,Z751,Z751⟩,⟨Z1453,Z4071,Z1453,Z1453⟩,Z2035,Z2753⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z2921 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z977,Z3873,Z977,Z977⟩,⟨(R Z1610 u64 64),Z4164,(R Z1610 u64 64),(R Z1610 u64 64)⟩,Z2277⟩,⟨⟨Z501,(R (R Z3313 u124 124) u126 126),Z501,Z501⟩,⟨(R u7 Z1118 7),Z3951,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1778,Z2421⟩,⟨⟨(R u6 Z638 6),Z3495,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1330,Z4019,Z1330,Z1330⟩,(R u6 Z1918 6),Z2626⟩,⟨⟨Z787,Z3690,Z787,Z787⟩,⟨Z1488,(R Z4088 u126 126),Z1488,Z1488⟩,(R u57 Z2076 57),Z2811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2845,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z856,Z3757,Z856,Z856⟩,⟨Z1537,(R Z4110 u124 124),Z1537,Z1537⟩,Z2179⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R Z3073 u58 58) u64 64) u188 188),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1004,Z3903,Z1004,Z1004⟩,Z1635,Z2332⟩,⟨⟨Z537,Z3357,Z537,Z537⟩,⟨Z1172,(R Z3973 u124 124),Z1172,Z1172⟩,Z1825,(R Z2460 u64 64)⟩,⟨⟨Z682,Z3563,Z682,Z682⟩,⟨Z1380,(R Z4041 u114 114),Z1380,Z1380⟩,(R u7 Z1967 7),Z2658⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2881 u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z913,Z3786,Z913,Z913⟩,⟨Z1561,Z4136,Z1561,Z1561⟩,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨(R u1 Z385 1),(R (R Z3184 u58 58) u64 64),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1055 u69 69),Z3921,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u65 Z1679 65),Z2383⟩,⟨⟨Z575,Z3412,Z575,Z575⟩,⟨Z1204,Z3989,Z1204,Z1204⟩,Z1846,Z2486⟩,⟨⟨(R u71 Z723 71),Z3591,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1406,(R (R Z4058 u53 53) u90 90),Z1406,Z1406⟩,Z2005,(R (R Z2695 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2901,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z947,Z3829,Z947,Z947⟩,⟨Z1581,(R Z4152 u114 114),Z1581,Z1581⟩,(R u106 Z2250 106)⟩,⟨⟨(R Z468 u90 90),(R (R Z3258 u123 123) u125 125),(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u70 Z1091 70),Z3937,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1749,Z2404⟩,⟨⟨Z610,Z3458,Z610,Z610⟩,⟨Z1274,Z4007,Z1274,Z1274⟩,Z1886,(R Z2566 u58 58)⟩,⟨⟨Z760,Z3644,Z760,Z760⟩,⟨Z1462,(R Z4075 u126 126),Z1462,Z1462⟩,Z2042,Z2767⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u57 Z2925 57),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z984,Z3877,Z984,Z984⟩,Z1615,Z2297⟩,⟨⟨Z507,Z3319,Z507,Z507⟩,⟨(R u7 Z1127 7),Z3955,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1786,Z2427⟩,⟨⟨(R u6 Z647 6),Z3505,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1346,Z4024,Z1346,Z1346⟩,(R u6 Z1924 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u1 Z795 1),Z3703,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1493,Z4093,Z1493,Z1493⟩,(R u57 Z2083 57),Z2815⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2833,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z808 1),Z3721,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1500,Z4098,Z1500,Z1500⟩,(R u122 (R u106 Z2159 106) 122)⟩,⟨⟨(R u7 Z297 7),(R u57 Z3000 57),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z991,Z3882,Z991,Z991⟩,Z1621,Z2304⟩,⟨⟨Z519,Z3325,Z519,Z519⟩,⟨(R u71 Z1144 71),Z3962,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1798,Z2433⟩,⟨⟨Z656,Z3517,Z656,Z656⟩,⟨Z1365,(R Z4029 u124 124),Z1365,Z1365⟩,(R u70 Z1941 70),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2855,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z868,Z3762,Z868,Z868⟩,⟨Z1543,(R Z4125 u114 114),Z1543,Z1543⟩,Z2193⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z3106 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1034,(R Z3908 u90 90),Z1034,Z1034⟩,Z1640,Z2345⟩,⟨⟨Z553,Z3378,Z553,Z553⟩,⟨Z1186,Z3978,Z1186,Z1186⟩,Z1831,Z2469⟩,⟨⟨(R u7 Z695 7),Z3570,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1386,(R Z4046 u126 126),Z1386,Z1386⟩,(R u7 Z1978 7),Z2663⟩⟩,⟨⟨⟨Z161,Z2887,Z161,Z161⟩,⟨Z925,Z3794,Z925,Z925⟩,⟨Z1566,Z4141,Z1566,Z1566⟩,Z2231⟩,⟨⟨(R u65 Z405 65),Z3231,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1065 6),(R Z3926 u114 114),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1699,Z2388⟩,⟨⟨Z580,Z3424,Z580,Z580⟩,⟨Z1214,Z3996,Z1214,Z1214⟩,Z1851,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z732 71),Z3611,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1424 u90 90) u124 124),Z4063,(R (R Z1424 u90 90) u124 124),(R (R Z1424 u90 90) u124 124)⟩,Z2019,Z2736⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2907,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z956,Z3839,Z956,Z956⟩,⟨Z1586,Z4157,Z1586,Z1586⟩,Z2258⟩,⟨⟨Z481,(R (R Z3263 u123 123) u125 125),Z481,Z481⟩,⟨(R u70 Z1100 70),Z3944,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1763,Z2413⟩,⟨⟨Z619,Z3477,Z619,Z619⟩,⟨(R Z1291 u58 58),(R Z4012 u126 126),(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1900 u69 69),Z2601⟩,⟨⟨Z772,Z3654,Z772,Z772⟩,⟨(R (R Z1479 u89 89) u125 125),Z4081,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2051,Z2782⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2837,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z824 65),Z3732,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R (R Z1530 u90 90) u126 126),Z4103,(R (R Z1530 u90 90) u126 126),(R (R Z1530 u90 90) u126 126)⟩,(R u122 (R u106 Z2163 106) 122)⟩,⟨⟨(R u71 Z303 71),(R u57 Z3010 57),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z995,Z3886,Z995,Z995⟩,Z1626,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z526,Z3333,Z526,Z526⟩,⟨(R u71 Z1152 71),(R Z3966 u114 114),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1804,Z2437⟩,⟨⟨(R u70 Z668 70),Z3524,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1373 u123 123),Z4033,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1949 70),Z2650⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2859,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z897 u90 90) u114 114),Z3774,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,⟨Z1549,(R Z4129 u124 124),Z1549,Z1549⟩,Z2203⟩,⟨⟨Z368,(R u57 Z3118 57),Z368,Z368⟩,⟨Z1041,Z3912,Z1041,Z1041⟩,(R u1 Z1650 1),Z2359⟩,⟨⟨Z558,Z3385,Z558,Z558⟩,⟨Z1191,Z3982,Z1191,Z1191⟩,Z1835,Z2476⟩,⟨⟨(R u7 Z703 7),Z3577,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1390,(R Z4050 u90 90),Z1390,Z1390⟩,(R u71 Z1994 71),Z2667⟩⟩,⟨⟨⟨Z187,Z2891,Z187,Z187⟩,⟨Z931,Z3818,Z931,Z931⟩,⟨Z1571,(R Z4145 u126 126),Z1571,Z1571⟩,Z2241⟩,⟨⟨Z427,(R Z3235 u64 64),Z427,Z427⟩,⟨(R u6 Z1073 6),(R Z3930 u53 53),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1720,Z2393⟩,⟨⟨Z590,Z3433,Z590,Z590⟩,⟨(R u57 Z1226 57),Z4000,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1863,Z2545⟩,⟨⟨Z745,Z3616,Z745,Z745⟩,⟨Z1440,Z4068,Z1440,Z1440⟩,Z2028,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2911,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z972,Z3861,Z972,Z972⟩,⟨Z1593,(R Z4161 u53 53),Z1593,Z1593⟩,Z2267⟩,⟨⟨Z495,Z3310,Z495,Z495⟩,⟨Z1110,(R Z3948 u90 90),Z1110,Z1110⟩,Z1774,Z2418⟩,⟨⟨(R Z628 u69 69),Z3488,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1295 u58 58),(R Z4016 u90 90),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1912 6),Z2618⟩,⟨⟨Z781,Z3666,Z781,Z781⟩,⟨Z1485,(R Z4085 u53 53),Z1485,Z1485⟩,Z2061,(R (R Z2804 u114 114) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2841,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z847,Z3742,Z847,Z847⟩,⟨Z1534,Z4107,Z1534,Z1534⟩,Z2172⟩,⟨⟨(R u71 Z311 71),(R u57 Z3014 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1001,Z3899,Z1001,Z1001⟩,Z1632,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z530,Z3351,Z530,Z530⟩,⟨Z1158,(R Z3970 u53 53),Z1158,Z1158⟩,Z1820,(R Z2456 u64 64)⟩,⟨⟨(R u70 Z676 70),Z3547,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1377,Z4038,Z1377,Z1377⟩,Z1958,Z2654⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2872,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z903,Z3780,Z903,Z903⟩,⟨Z1555,(R Z4133 u114 114),Z1555,Z1555⟩,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R u1 Z377 1),(R (R Z3180 u58 58) u64 64),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1051 u69 69),Z3916,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1659 1),(R u106 Z2368 106)⟩,⟨⟨Z564,Z3403,Z564,Z564⟩,⟨Z1198,Z3986,Z1198,Z1198⟩,Z1841,Z2483⟩,⟨⟨(R u71 Z717 71),Z3582,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1394,(R Z4055 u90 90),Z1394,Z1394⟩,(R u71 Z2002 71),Z2683⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2897,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z939,Z3826,Z939,Z939⟩,⟨Z1576,(R Z4149 u114 114),Z1576,Z1576⟩,(R Z2246 u42 42)⟩,⟨⟨(R u106 Z451 106),Z3246,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨Z1079,(R Z3934 u124 124),Z1079,Z1079⟩,(R Z1742 u114 114),Z2398⟩,⟨⟨(R Z602 u5 5),Z3445,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1235 57),Z4004,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1881,(R Z2562 u58 58)⟩,⟨⟨Z752,Z3633,Z752,Z752⟩,⟨Z1454,(R Z4072 u53 53),Z1454,Z1454⟩,Z2038,Z2764⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z2922 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z979,Z3874,Z979,Z979⟩,⟨(R Z1611 u64 64),(R (R Z4165 u124 124) u126 126),(R Z1611 u64 64),(R Z1611 u64 64)⟩,Z2280⟩,⟨⟨Z503,(R (R Z3316 u124 124) u126 126),Z503,Z503⟩,⟨(R u7 Z1120 7),Z3952,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1780,Z2422⟩,⟨⟨(R u6 Z641 6),Z3498,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1343,Z4020,Z1343,Z1343⟩,(R u6 Z1920 6),Z2627⟩,⟨⟨Z789,Z3696,Z789,Z789⟩,⟨Z1490,Z4089,Z1490,Z1490⟩,(R u57 Z2078 57),Z2812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2846,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z858,Z3758,Z858,Z858⟩,⟨Z1538,(R Z4111 u126 126),Z1538,Z1538⟩,Z2181⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R (R Z3074 u58 58) u64 64) u188 188),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3904,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1636,Z2333⟩,⟨⟨Z539,Z3372,Z539,Z539⟩,⟨Z1174,(R Z3974 u124 124),Z1174,Z1174⟩,Z1826,(R Z2461 u64 64)⟩,⟨⟨Z686,Z3564,Z686,Z686⟩,⟨Z1381,Z4042,Z1381,Z1381⟩,(R u7 Z1968 7),Z2659⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2883 u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z916,Z3787,Z916,Z916⟩,⟨Z1562,(R Z4137 u124 124),Z1562,Z1562⟩,Z2223⟩,⟨⟨(R u1 Z386 1),Z3211,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1056 u69 69),Z3922,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R (R Z1687 u105 105) u113 113),Z2384⟩,⟨⟨Z576,Z3413,Z576,Z576⟩,⟨Z1207,Z3990,Z1207,Z1207⟩,Z1847,Z2487⟩,⟨⟨(R u71 Z726 71),Z3593,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1407,(R Z4059 u90 90),Z1407,Z1407⟩,Z2011,(R (R Z2697 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2902,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z949,Z3830,Z949,Z949⟩,⟨Z1582,(R Z4153 u53 53),Z1582,Z1582⟩,(R u106 Z2251 106)⟩,⟨⟨Z474,(R (R Z3259 u123 123) u125 125),Z474,Z474⟩,⟨(R u70 Z1093 70),Z3938,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1751,Z2409⟩,⟨⟨Z612,Z3469,Z612,Z612⟩,⟨Z1275,Z4008,Z1275,Z1275⟩,Z1889,(R Z2567 u58 58)⟩,⟨⟨Z761,Z3645,Z761,Z761⟩,⟨Z1468,Z4076,Z1468,Z1468⟩,Z2043,Z2768⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u57 Z2926 57),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z985,Z3878,Z985,Z985⟩,Z1617,Z2299⟩,⟨⟨Z510,Z3320,Z510,Z510⟩,⟨(R u7 Z1129 7),Z3956,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1789,Z2429⟩,⟨⟨(R u6 Z648 6),Z3506,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1347,(R Z4025 u114 114),Z1347,Z1347⟩,(R u6 Z1925 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u1 Z798 1),Z3706,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1494,Z4094,Z1494,Z1494⟩,(R Z2086 u42 42),Z2823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2834,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z811 1),Z3722,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1509,(R Z4099 u124 124),Z1509,Z1509⟩,(R u122 (R u106 Z2160 106) 122)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u57 Z3001 57),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z992,Z3883,Z992,Z992⟩,Z1622,Z2306⟩,⟨⟨Z521,Z3327,Z521,Z521⟩,⟨(R u71 Z1146 71),Z3963,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1799,Z2434⟩,⟨⟨(R u70 Z661 70),Z3519,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z4030 u126 126),(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1944 70),Z2647⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2856,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z872,Z3763,Z872,Z872⟩,⟨Z1544,Z4126,Z1544,Z1544⟩,Z2194⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z3111 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1035,Z3909,Z1035,Z1035⟩,(R u1 Z1644 1),(R Z2351 u42 42)⟩,⟨⟨Z554,Z3380,Z554,Z554⟩,⟨Z1187,Z3979,Z1187,Z1187⟩,Z1832,Z2470⟩,⟨⟨(R u7 Z697 7),Z3572,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1387,Z4047,Z1387,Z1387⟩,(R u71 Z1988 71),Z2664⟩⟩,⟨⟨⟨Z162,Z2888,Z162,Z162⟩,⟨Z926,Z3810,Z926,Z926⟩,⟨Z1567,(R Z4142 u53 53),Z1567,Z1567⟩,Z2232⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z3232 u64 64),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1067 6),Z3927,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1705,Z2389⟩,⟨⟨Z583,Z3425,Z583,Z583⟩,⟨(R u57 Z1220 57),Z3997,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1852,(R u57 Z2503 57)⟩,⟨⟨Z735,Z3613,Z735,Z735⟩,⟨(R (R Z1427 u90 90) u124 124),Z4064,(R (R Z1427 u90 90) u124 124),(R (R Z1427 u90 90) u124 124)⟩,Z2022,Z2742⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2908,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z958,Z3840,Z958,Z958⟩,⟨Z1587,(R Z4158 u53 53),Z1587,Z1587⟩,(R u106 Z2260 106)⟩,⟨⟨Z484,Z3298,Z484,Z484⟩,⟨(R u70 Z1102 70),Z3945,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1768,Z2414⟩,⟨⟨Z622,Z3479,Z622,Z622⟩,⟨(R Z1292 u58 58),Z4013,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R Z1901 u69 69),Z2607⟩,⟨⟨Z775,Z3656,Z775,Z775⟩,⟨(R (R Z1480 u89 89) u125 125),Z4082,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2054,Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2838,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z830 65),Z3733,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨(R Z1531 u126 126),Z4104,(R Z1531 u126 126),(R Z1531 u126 126)⟩,(R u106 (R Z2165 u105 105) 106)⟩,⟨⟨(R u71 Z308 71),(R u57 Z3011 57),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z998,Z3895,Z998,Z998⟩,Z1627,(R Z2324 u105 105)⟩,⟨⟨Z527,Z3335,Z527,Z527⟩,⟨(R u71 Z1153 71),Z3967,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1805,Z2439⟩,⟨⟨(R u70 Z670 70),Z3534,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4034,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1950 70),Z2651⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2860,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z898,Z3775,Z898,Z898⟩,⟨Z1550,(R Z4130 u126 126),Z1550,Z1550⟩,Z2205⟩,⟨⟨(R u1 Z370 1),(R u57 Z3124 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1043,Z3913,Z1043,Z1043⟩,(R u1 Z1653 1),(R u106 Z2360 106)⟩,⟨⟨Z559,Z3386,Z559,Z559⟩,⟨Z1193,(R Z3983 u90 90),Z1193,Z1193⟩,Z1837,Z2479⟩,⟨⟨(R u7 Z704 7),Z3578,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1391,(R Z4051 u90 90),Z1391,Z1391⟩,(R u71 Z1997 71),Z2670⟩⟩,⟨⟨⟨Z188,Z2893,Z188,Z188⟩,⟨Z933,Z3823,Z933,Z933⟩,⟨Z1572,Z4146,Z1572,Z1572⟩,Z2242⟩,⟨⟨Z433,(R Z3236 u64 64),Z433,Z433⟩,⟨(R u6 Z1074 6),Z3931,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u106 Z1721 106),Z2394⟩,⟨⟨Z596,Z3437,Z596,Z596⟩,⟨(R u57 Z1229 57),(R Z4001 u114 114),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R (R Z1875 u5 5) u53 53),Z2548⟩,⟨⟨Z746,Z3619,Z746,Z746⟩,⟨Z1450,Z4069,Z1450,Z1450⟩,Z2033,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z2919 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z973,Z3866,Z973,Z973⟩,⟨Z1608,(R Z4162 u124 124),Z1608,Z1608⟩,(R Z2274 u124 124)⟩,⟨⟨Z496,(R (R Z3311 u124 124) u126 126),Z496,Z496⟩,⟨(R u7 Z1113 7),Z3949,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1775,Z2419⟩,⟨⟨Z633,Z3489,Z633,Z633⟩,⟨Z1322,Z4017,Z1322,Z1322⟩,(R u6 Z1914 6),Z2619⟩,⟨⟨Z784,Z3670,Z784,Z784⟩,⟨Z1486,Z4086,Z1486,Z1486⟩,Z2062,(R (R Z2805 u114 114) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2843,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z850,Z3746,Z850,Z850⟩,⟨Z1535,(R Z4108 u53 53),Z1535,Z1535⟩,Z2175⟩,⟨⟨(R u71 Z312 71),(R u57 Z3015 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1002,Z3901,Z1002,Z1002⟩,Z1633,Z2329⟩,⟨⟨Z532,Z3352,Z532,Z532⟩,⟨Z1163,Z3971,Z1163,Z1163⟩,Z1823,(R Z2458 u64 64)⟩,⟨⟨(R u70 Z677 70),Z3550,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1378,Z4039,Z1378,Z1378⟩,(R u7 Z1962 7),Z2655⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2878,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z905,Z3783,Z905,Z905⟩,⟨Z1558,Z4134,Z1558,Z1558⟩,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨(R u1 Z379 1),(R (R Z3181 u58 58) u64 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1053 u69 69),Z3919,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1670 65),(R Z2379 u126 126)⟩,⟨⟨Z567,Z3407,Z567,Z567⟩,⟨Z1200,Z3987,Z1200,Z1200⟩,Z1842,Z2484⟩,⟨⟨(R u71 Z720 71),Z3585,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1395,(R (R Z4056 u90 90) u114 114),Z1395,Z1395⟩,(R u71 Z2003 71),Z2692⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2899,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z942,Z3827,Z942,Z942⟩,⟨Z1578,(R (R Z4150 u114 114) u124 124),Z1578,Z1578⟩,(R Z2247 u42 42)⟩,⟨⟨(R u106 Z454 106),Z3247,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨(R u70 Z1086 70),(R Z3935 u126 126),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1746,Z2399⟩,⟨⟨Z607,Z3446,Z607,Z607⟩,⟨Z1270,(R Z4005 u53 53),Z1270,Z1270⟩,Z1883,(R Z2563 u58 58)⟩,⟨⟨Z755,Z3635,Z755,Z755⟩,⟨Z1456,Z4073,Z1456,Z1456⟩,Z2039,Z2765⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u57 Z2923 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z981,Z3875,Z981,Z981⟩,⟨(R Z1612 u64 64),(R Z4166 u124 124),(R Z1612 u64 64),(R Z1612 u64 64)⟩,Z2283⟩,⟨⟨Z504,Z3317,Z504,Z504⟩,⟨(R u7 Z1124 7),Z3953,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1783,Z2424⟩,⟨⟨(R u6 Z642 6),Z3500,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1344,Z4022,Z1344,Z1344⟩,(R u6 Z1921 6),Z2630⟩,⟨⟨Z790,Z3697,Z790,Z790⟩,⟨Z1491,Z4090,Z1491,Z1491⟩,(R u57 Z2080 57),Z2813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2847,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z860,Z3759,Z860,Z860⟩,⟨Z1539,Z4112,Z1539,Z1539⟩,Z2183⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z3075 u58 58) u64 64) u188 188),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3905,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1637,Z2337⟩,⟨⟨Z540,Z3373,Z540,Z540⟩,⟨Z1178,(R Z3975 u126 126),Z1178,Z1178⟩,Z1828,Z2464⟩,⟨⟨(R u7 Z688 7),Z3566,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1382,(R Z4043 u53 53),Z1382,Z1382⟩,(R u7 Z1974 7),Z2660⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2884 u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z919,Z3789,Z919,Z919⟩,⟨Z1563,(R Z4138 u126 126),Z1563,Z1563⟩,Z2228⟩,⟨⟨Z391,Z3227,Z391,Z391⟩,⟨Z1057,Z3923,Z1057,Z1057⟩,Z1693,Z2385⟩,⟨⟨Z577,Z3415,Z577,Z577⟩,⟨Z1210,Z3991,Z1210,Z1210⟩,Z1848,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z727 71),Z3596,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1409,(R (R Z4060 u90 90) u124 124),Z1409,Z1409⟩,Z2013,(R (R Z2699 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2903,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z950,Z3833,Z950,Z950⟩,⟨Z1583,Z4154,Z1583,Z1583⟩,(R u106 Z2253 106)⟩,⟨⟨Z477,(R (R Z3260 u123 123) u125 125),Z477,Z477⟩,⟨(R u70 Z1095 70),Z3939,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1752,Z2410⟩,⟨⟨Z613,Z3470,Z613,Z613⟩,⟨Z1280,(R Z4009 u124 124),Z1280,Z1280⟩,Z1890,Z2594⟩,⟨⟨Z766,Z3651,Z766,Z766⟩,⟨(R (R Z1476 u89 89) u125 125),Z4077,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2045,Z2770⟩⟩,⟨⟨⟨(R u7 Z293 7),(R u57 Z2927 57),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z986,Z3879,Z986,Z986⟩,Z1618,Z2300⟩,⟨⟨Z512,Z3321,Z512,Z512⟩,⟨(R u7 Z1130 7),Z3959,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1794,Z2430⟩,⟨⟨(R u6 Z650 6),Z3508,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1348,Z4026,Z1348,Z1348⟩,(R u70 Z1935 70),(R Z2643 u113 113)⟩,⟨⟨(R u1 Z802 1),Z3716,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1496,(R Z4095 u114 114),Z1496,Z1496⟩,(R u106 Z2154 106),Z2824⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314786 ok2314786)
