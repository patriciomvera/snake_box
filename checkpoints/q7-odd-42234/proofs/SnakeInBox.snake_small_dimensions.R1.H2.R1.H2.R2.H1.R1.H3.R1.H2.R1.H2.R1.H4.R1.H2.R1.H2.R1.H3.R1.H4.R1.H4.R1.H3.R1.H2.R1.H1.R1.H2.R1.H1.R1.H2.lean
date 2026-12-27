import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2464782 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3211529) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 14630920282) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12953460897) (lf 69825498701911)) (node (node (lf 1433759) (lf 3522869) (lf 1433759) (lf 1433759)) (node (lf 12684992677) (lf 139650057355316) (lf 12684992677) (lf 12684992677)) (lf 8560262138234951729288) (lf 66528037642343)) (node (node (lf 101715094446217) (lf 3457387) (lf 101715094446217) (lf 101715094446217)) (node (lf 31339772715033) (lf 14362132566) (lf 31339772715033) (lf 31339772715033)) (lf 62127843434569) (lf 139104127639781)) (node (node (lf 14966579351) (lf 16107217008) (lf 14966579351) (lf 14966579351)) (lf 68723570810925) (lf 66526963769369) (lf 843863))) (node (node (node (lf 303109) (lf 3227925) (lf 303109) (lf 303109)) (node (lf 89464347826477860678582280) (lf 17046839422) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 46734412161093) (lf 140202699612375)) (node (node (lf 10403094675) (lf 3178821) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 109963645616186) (lf 16040452267) (lf 16040452267)) (lf 129206509461699) (lf 132506789388489)) (node (node (lf 10404368998033204142098) (lf 3408249) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115288719529) (lf 128657893703776) (lf 106115288719529) (lf 106115288719529)) (lf 1745091) (lf 1957999)) (node (node (lf 123705863938201) (lf 12214255623) (lf 123705863938201) (lf 123705863938201)) (lf 9298023808194401697964) (lf 136903761928345) (lf 1711436585126035516))) (node (node (node (lf 79790579942186610048679940) (lf 3440925) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 32438747488291) (lf 138548666662936) (lf 32438747488291) (lf 32438747488291)) (lf 8412670170696942895236) (lf 12986944728738600517664)) (node (node (lf 83417800140907063963435012) (lf 3211601) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030833321) (lf 123158187999296) (lf 132503030833321) (lf 132503030833321)) (lf 14027432139) (lf 1630363545496281162)) (node (node (lf 4093911069) (lf 3383707) (lf 4093911069) (lf 4093911069)) (node (lf 7084382990303170461848) (lf 131957099724906) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 12544200349672429617172) (lf 140203907735727)) (node (node (lf 29139809902627) (lf 15301927012) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405495) (lf 53332555817037) (lf 17114833089))) (node (node (node (lf 1679493) (lf 3424553) (lf 1679493) (lf 1679493)) (node (lf 1417261) (lf 138549740404776) (lf 1417261) (lf 1417261)) (lf 44535120437257) (lf 130307497435301)) (node (node (lf 118208171548823) (lf 3440993) (lf 118208171548823) (lf 118208171548823)) (node (lf 1499191) (lf 136352864600136) (lf 1499191) (lf 1499191)) (lf 7449731147) (lf 68726792478821)) (node (node (lf 8117414157133615939732) (lf 13422862408) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 104466155389082) (lf 53332287348821) (lf 13577312605488242360368)) (node (node (lf 99517413531813) (lf 11275477032) (lf 99517413531813) (lf 99517413531813)) (lf 9371806279240076607646) (lf 139103053766861) (lf 1144052859925168320)))) (node (node (node (node (lf 1335429) (lf 3244301) (lf 1335429) (lf 1335429)) (node (lf 100617059360931) (lf 15302008932) (lf 100617059360931) (lf 100617059360931)) (lf 5033730115) (lf 69825364451415)) (node (node (lf 1187857) (lf 3277117) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 116560447045686) (lf 3288719403) (lf 3288719403)) (lf 50033081294923) (lf 57731273269289)) (node (node (lf 7969822190145161576596) (lf 3342701) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524816023605) (lf 138552827412566) (lf 66524816023605) (lf 66524816023605)) (lf 62128917192781) (lf 139104127639725)) (node (node (lf 35736342749213) (lf 16912523388) (lf 35736342749213) (lf 35736342749213)) (lf 106115557187765) (lf 136904298930391) (lf 2039929))) (node (node (node (lf 1351813) (lf 3211543) (lf 1351813) (lf 1351813)) (node (lf 101716705222823) (lf 102264782405656) (lf 101716705222823) (lf 101716705222823)) (lf 97926090784102505085681668) (lf 140202699579551)) (node (node (lf 1269907) (lf 3227975) (lf 1269907) (lf 1269907)) (node (lf 35737416622125) (lf 123157785346106) (lf 35737416622125) (lf 35737416622125)) (lf 1053955576194228418) (lf 128108474212521)) (node (node (lf 102815008776339) (lf 3506553) (lf 102815008776339) (lf 102815008776339)) (node (lf 136901614297257) (lf 139653010145376) (lf 136901614297257) (lf 136901614297257)) (lf 1761427) (lf 62129856929839)) (node (node (lf 8265006124671624773776) (lf 12886007872) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1564735) (lf 52232909840411) (lf 16980484285))) (node (node (node (lf 6198790635083801870468) (lf 3277089) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 10994520702001000833058) (lf 102265856147496) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630687899719) (lf 15101321425)) (node (node (lf 99516339658901) (lf 3424597) (lf 99516339658901) (lf 99516339658901)) (node (lf 33538661720085) (lf 131954281152576) (lf 33538661720085) (lf 33538661720085)) (lf 14027432133) (lf 131407546245291)) (node (node (lf 6241624093) (lf 1187973) (lf 6241624093) (lf 6241624093)) (node (lf 34638576050203) (lf 136355548954736) (lf 34638576050203) (lf 34638576050203)) (lf 14295802005) (lf 1144046262788374702)) (node (node (lf 55528894275619) (lf 15704580202) (lf 55528894275619) (lf 55528894275619)) (lf 140200686117047) (lf 68725718605909) (lf 17114734817))) (node (node (node (lf 918828892453732484) (lf 3195179) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315267629) (lf 105565196386356) (lf 7315267629) (lf 7315267629)) (lf 99135754527527676485861384) (lf 129757741613220)) (node (node (lf 6715326495144419672198) (lf 3539297) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642742935) (lf 119860995244116) (lf 105015642742935) (lf 105015642742935)) (lf 14027448519) (lf 68727060930661)) (node (node (lf 6375612447) (lf 14362386518) (lf 6375612447) (lf 6375612447)) (lf 35738222026781) (lf 53332287348809) (lf 16175194321)) (node (node (lf 6641602578041397330052) (lf 12215001142) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 35737953509409) (lf 123709890928797) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 3162383) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 15704662122) (lf 1384489) (lf 1384489)) (lf 1614019) (lf 123710025195727)) (node (node (lf 663569) (lf 3350935) (lf 663569) (lf 663569)) (node (lf 4228243495) (lf 125356540198966) (lf 4228243495) (lf 4228243495)) (lf 58829979639883) (lf 66527500738633)) (node (node (lf 1269787) (lf 3408241) (lf 1269787) (lf 1269787)) (node (lf 35737953443865) (lf 14630568026) (lf 35737953443865) (lf 35737953443865)) (lf 123709085573321) (lf 139104127590605)) (node (node (lf 35736342732825) (lf 1105937) (lf 35736342732825) (lf 35736342732825)) (lf 139100906021045) (lf 136903762043033) (lf 16712016057))) (node (node (node (lf 319495) (lf 3424537) (lf 319495) (lf 319495)) (node (lf 6789194545579406164104) (lf 117657945423896) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907571876035) (lf 9371954918371161129118)) (node (node (lf 46730922074131) (lf 3539273) (lf 46730922074131) (lf 46730922074131)) (node (lf 62126769446959) (lf 131953878499386) (lf 62126769446959) (lf 62126769446959)) (lf 7315497035) (lf 1117024664621449416)) (node (node (lf 981871590655615122) (lf 3375485) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 136902151184565) (lf 136354743648356) (lf 136902151184565) (lf 136902151184565)) (lf 1744981) (lf 69826572574799)) (node (node (lf 2617548835) (lf 14228185172) (lf 2617548835) (lf 2617548835)) (lf 69823350956091) (lf 1558296054712582170) (lf 1720444884026638398))) (node (node (node (lf 368657) (lf 3195173) (lf 368657) (lf 368657)) (node (lf 129205167038635) (lf 117659019165736) (lf 129205167038635) (lf 129205167038635)) (lf 118210990497987) (lf 59930162274341)) (node (node (lf 7822122132367603810436) (lf 3359067) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11363464596172608667668) (lf 116561655005256) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906611405) (lf 1071986469458493610)) (node (node (lf 12684861595) (lf 12080021509) (lf 12684861595) (lf 12684861595)) (node (lf 1414163272302936090) (lf 139654620758136) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 14967054551) (lf 62129856946257)) (node (node (lf 55528894341157) (lf 16644104312) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866551) (lf 53332555767885) (lf 16980582625))) (node (node (node (lf 647199) (lf 3457325) (lf 647199) (lf 647199)) (node (lf 90673421238059478307651620) (lf 119858847760436) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 119311039013061) (lf 61029808136231)) (node (node (lf 48930482233365) (lf 3457381) (lf 48930482233365) (lf 48930482233365)) (node (lf 855785096552431766) (lf 128657088397396) (lf 855785096552431766) (lf 855785096552431766)) (lf 14966972619) (lf 68727060930605)) (node (node (lf 6375858207) (lf 15033475168) (lf 6375858207) (lf 6375858207)) (lf 68723570860085) (lf 66526426882073) (lf 8892402629997261095088)) (node (node (lf 1368103) (lf 12886089792) (lf 1368103) (lf 1368103)) (lf 11806208975238511067168) (lf 9298167940976811344028) (lf 3326211)))) (node (node (node (node (lf 873787397950718084) (lf 3293455) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 57727649128457) (lf 16644186232) (lf 57727649128457) (lf 57727649128457)) (lf 1613893) (lf 123710025162911)) (node (node (lf 1712273) (lf 3506497) (lf 1712273) (lf 1712273)) (node (lf 11879702695) (lf 136351656640566) (lf 11879702695) (lf 11879702695)) (lf 120410416455883) (lf 66528037642281)) (node (node (lf 50029859659795) (lf 3506545) (lf 50029859659795) (lf 50029859659795)) (node (lf 106115288719541) (lf 138553095848026) (lf 106115288719541) (lf 106115288719541)) (lf 8855446076609906966672) (lf 8855504637150434525356)) (node (node (lf 87045020344130017658339344) (lf 11274616839) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115557138589) (lf 136903762026649) (lf 68726792364093))) (node (node (node (lf 1368199) (lf 3162395) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 10201382936) (lf 1400875) (lf 1400875)) (lf 125907840344261) (lf 53332690018337)) (node (node (lf 29139004497941) (lf 3342667) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446953) (lf 109964048269376) (lf 62126769446953) (lf 62126769446953)) (lf 6241755205) (lf 1117024664621220008)) (node (node (lf 2214830107) (lf 3473789) (lf 2214830107) (lf 2214830107)) (node (lf 106115288604825) (lf 16107044966) (lf 106115288604825) (lf 106115288604825)) (lf 1531274456747122756) (lf 61030076833839)) (node (node (lf 11476967587) (lf 14630838362) (lf 11476967587) (lf 11476967587)) (lf 69823216705583) (lf 14967070875) (lf 140203706269886))) (node (node (node (lf 1417361) (lf 3211559) (lf 1417361) (lf 1417361)) (node (lf 129205167022243) (lf 11275124776) (lf 129205167022243) (lf 129205167022243)) (lf 963883583311200390) (lf 13134568226422339960868)) (node (node (lf 47832447000599) (lf 3539291) (lf 47832447000599) (lf 47832447000599)) (node (lf 103366442524820) (lf 125357748158536) (lf 103366442524820) (lf 103366442524820)) (lf 6376005711) (lf 62129722712165)) (node (node (lf 14832378013) (lf 12482723845) (lf 14832378013) (lf 14832378013)) (lf 105015911211163) (lf 14430036119) (lf 62129722499121)) (node (node (lf 99517145063587) (lf 17046757502) (lf 99517145063587) (lf 99517145063587)) (lf 140200551833759) (lf 68725987057693) (lf 16711950529))) (node (node (node (lf 1695889) (lf 3391797) (lf 1695889) (lf 1695889)) (node (lf 15906218155) (lf 128654940913716) (lf 15906218155) (lf 15906218155)) (lf 128106595131529) (lf 62129454243941)) (node (node (lf 84628054252200188107194376) (lf 3424615) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 31339772813353) (lf 139652204838996) (lf 31339772813353) (lf 31339772813353)) (lf 16040845519) (lf 110016824868412175078228012)) (node (node (lf 10671579287) (lf 1089638) (lf 10671579287) (lf 10671579287)) (lf 35738221977629) (lf 66526426865737) (lf 991287)) (node (node (lf 56628540153895) (lf 14228267092) (lf 56628540153895) (lf 56628540153895)) (lf 12953575585) (lf 53332690034767) (lf 3514795))))) (node (node (node (node (node (lf 548899) (lf 3227913) (lf 548899) (lf 548899)) (node (lf 96218610196643) (lf 15033171985) (lf 96218610196643) (lf 96218610196643)) (lf 7121298999747529801888) (lf 53332690001951)) (node (node (lf 1695903) (lf 3359035) (lf 1695903) (lf 1695903)) (node (lf 15906218149) (lf 102266795671606) (lf 15906218149) (lf 15906218149)) (lf 8560262142083443769480) (lf 62129454243913)) (node (node (lf 119307280490633) (lf 3506539) (lf 119307280490633) (lf 119307280490633)) (node (lf 66524279136297) (lf 128657222615126) (lf 66524279136297) (lf 66524279136297)) (lf 62128917192783) (lf 130307900350669)) (node (node (lf 14966841503) (lf 16643981317) (lf 14966841503) (lf 14966841503)) (lf 68723570810909) (lf 66526426767385) (lf 843831))) (node (node (node (lf 565253) (lf 3277077) (lf 565253) (lf 565253)) (node (lf 89464347826477860678565896) (lf 92369177608216) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 55530505183301) (lf 140202699612367)) (node (node (lf 1220755) (lf 3227973) (lf 1220755) (lf 1220755)) (node (lf 12819226791) (lf 116560715481146) (lf 12819226791) (lf 12819226791)) (lf 129207314800843) (lf 132506789388457)) (node (node (lf 102815008792731) (lf 3424633) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115288719513) (lf 131956428636256) (lf 106115288719513) (lf 106115288719513)) (lf 1745043) (lf 62129856929895)) (node (node (lf 123708011454617) (lf 12214919222) (lf 123708011454617) (lf 123708011454617)) (lf 9298023808194401697948) (lf 8265118743802991411352) (lf 1711436585126035516))) (node (node (node (lf 79791760533807327459983364) (lf 3490077) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827026554915) (lf 139648178307096) (lf 58827026554915) (lf 58827026554915)) (lf 8412670172895966150788) (lf 12986944728738600452128)) (node (node (lf 99516071190675) (lf 3342673) (lf 99516071190675) (lf 99516071190675)) (node (lf 7084346957107568115856) (lf 125357211287616) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 13758980293) (lf 1630363545496281130)) (node (node (lf 6241394717) (lf 1105925) (lf 6241394717) (lf 6241394717)) (node (lf 9150449853405299277976) (lf 136355146301546) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 14564368581) (lf 140203773485263)) (node (node (lf 55528088969251) (lf 835591) (lf 55528088969251) (lf 55528088969251)) (lf 140200686117051) (lf 68725987057755) (lf 17114800369))) (node (node (node (lf 1417373) (lf 3457321) (lf 1417373) (lf 1417373)) (node (lf 3288703019) (lf 139649252048936) (lf 3288703019) (lf 3288703019)) (lf 99135754527527676485877828) (lf 129757943210180)) (node (node (lf 118209782161559) (lf 3473761) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015777091751) (lf 138551887888456) (lf 105015777091751) (lf 105015777091751)) (lf 6375989319) (lf 59930565189709)) (node (node (lf 1302559) (lf 14227767301) (lf 1302559) (lf 1302559)) (lf 1548349) (lf 48934106603593) (lf 13577312604388730732592)) (node (node (lf 125905692598437) (lf 12080021521) (lf 125905692598437) (lf 125905692598437)) (lf 1581121) (lf 139103053766813) (lf 1144050660901912768)))) (node (node (node (node (lf 1597573) (lf 3260685) (lf 1597573) (lf 1597573)) (node (lf 783718705347707014) (lf 835601) (lf 783718705347707014) (lf 783718705347707014)) (lf 1450199766641705027) (lf 52232909938719)) (node (node (lf 139273) (lf 3211583) (lf 139273) (lf 139273)) (node (lf 7449485359) (lf 117659958689846) (lf 7449485359) (lf 7449485359)) (lf 50032947060803) (lf 66528037642341)) (node (node (lf 7969822186296669536392) (lf 3285391) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339638497305) (lf 139652339056726) (lf 31339638497305) (lf 31339638497305)) (lf 62128917192777) (lf 139104396091621)) (node (node (lf 35736342749209) (lf 17046683653) (lf 35736342749209) (lf 35736342749209)) (lf 139101174472891) (lf 123709622509721) (lf 8121032761))) (node (node (node (lf 1613957) (lf 3227927) (lf 1613957) (lf 1613957)) (node (lf 128105521160359) (lf 105563317338136) (lf 128105521160359) (lf 128105521160359)) (lf 97926681079912863791333380) (lf 9371954918371161194702)) (node (node (lf 1220629) (lf 3408201) (lf 1220629) (lf 1220629)) (node (lf 62125695688749) (lf 125356808634426) (lf 62125695688749) (lf 62125695688749)) (lf 1053962173398212802) (lf 136905372803273)) (node (node (lf 120409073901723) (lf 3539321) (lf 120409073901723) (lf 120409073901723)) (node (lf 136901614297241) (lf 15301656676) (lf 136901614297241) (lf 136901614297241)) (lf 1794243) (lf 69826572574823)) (node (node (lf 8265006124671624741008) (lf 13422362631) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738356244535) (lf 1558297154291458122) (lf 16980353213))) (node (node (node (lf 7379382255801213173892) (lf 3359011) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10994736874783114616866) (lf 105564391079976) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 98530627489893313900199942) (lf 15101304993)) (node (node (lf 117108525703317) (lf 3473749) (lf 117108525703317) (lf 117108525703317)) (node (lf 1387141674337476644) (lf 136352327729216) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 15906513101) (lf 130307900137643)) (node (node (lf 85837127663781805736280084) (lf 10200743941) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1414164371881812010) (lf 138554572243056) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 121510599237829) (lf 1080995317913600174)) (node (node (lf 29140078370853) (lf 16107044871) (lf 29140078370853) (lf 29140078370853)) (lf 140200686117039) (lf 51133398294557) (lf 17114734785))) (node (node (node (lf 253969) (lf 3309867) (lf 253969) (lf 253969)) (node (lf 4094009381) (lf 109963242962996) (lf 4094009381) (lf 4094009381)) (lf 119310502125765) (lf 1062977070777794724)) (node (node (lf 7895918115861830975622) (lf 3375461) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 104465954168998) (lf 123159530176596) (lf 104465954168998) (lf 104465954168998)) (lf 14966989007) (lf 62129722662989)) (node (node (lf 4228112411) (lf 14630469637) (lf 4228112411) (lf 4228112411)) (lf 68723839311931) (lf 66526963769431) (lf 16175177961)) (node (node (lf 8412490009117514285188) (lf 12482723857) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11806208975238779568176) (lf 139103053717709) (lf 3195139)))) (node (node (node (node (lf 1335443) (lf 3211535) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 16107044881) (lf 26940786663461) (lf 26940786663461)) (lf 13624729795) (lf 140202833862875)) (node (node (lf 1187977) (lf 3408193) (lf 1187977) (lf 1187977)) (node (lf 7449600047) (lf 12214648886) (lf 7449600047) (lf 7449600047)) (lf 58829979607107) (lf 66527500738601)) (node (node (lf 32437673631771) (lf 3441009) (lf 32437673631771) (lf 32437673631771)) (node (lf 66524816023593) (lf 128657491050586) (lf 66524816023593) (lf 66524816023593)) (lf 132505178579145) (lf 139104127590573)) (node (node (lf 53328528777241) (lf 1187975) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021037) (lf 123709622493385) (lf 16711884985))) (node (node (node (lf 581639) (lf 3473689) (lf 581639) (lf 581639)) (node (lf 8560118005452542083208) (lf 119856968712216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125907840311491) (lf 1843297)) (node (node (lf 29139004465171) (lf 3162443) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416605737) (lf 136351925076026) (lf 35737416605737) (lf 35737416605737)) (lf 5436448837) (lf 1117024664621449384)) (node (node (lf 981886983818403986) (lf 3391869) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101716973658265) (lf 138553766936676) (lf 101716973658265) (lf 101716973658265)) (lf 51133264076821) (lf 69826572574767)) (node (node (lf 2885984291) (lf 14362001415) (lf 2885984291) (lf 2885984291)) (lf 35738356211759) (lf 122610379350171) (lf 17114718431))) (node (node (node (lf 630801) (lf 3227941) (lf 630801) (lf 630801)) (node (lf 102816082649251) (lf 119858042454056) (lf 102816082649251) (lf 102816082649251)) (lf 118211393167559) (lf 1603340847951945796)) (node (node (lf 7822230218758660702340) (lf 3391835) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447589) (lf 117661166649416) (lf 103916265447589) (lf 103916265447589)) (lf 8707854109071898132676) (lf 129758144315562)) (node (node (lf 14832345243) (lf 12080685108) (lf 14832345243) (lf 14832345243)) (node (lf 1414164371814563866) (lf 139654889193596) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 14564384919) (lf 62129856946225)) (node (node (lf 88253503491431971867082756) (lf 16912449543) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200551866543) (lf 68725987057749) (lf 16980582593))) (node (node (node (lf 9961593105864873607174) (lf 3522863) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 11879686315) (lf 123157382692916) (lf 11879686315) (lf 11879686315)) (lf 128107132035269) (lf 6912794663)) (node (node (lf 84628054252200188107210772) (lf 3506533) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 104465886920854) (lf 131955623329876) (lf 104465886920854) (lf 104465886920854)) (lf 16040714443) (lf 68726792429645)) (node (node (lf 10805829787) (lf 15301640197) (lf 10805829787) (lf 10805829787)) (lf 68723570860077) (lf 53332287332425) (lf 1040505)) (node (node (lf 56627600613411) (lf 13422362641) (lf 56627600613411) (lf 56627600613411)) (lf 11806208974138999439392) (lf 9298167940976811278492) (lf 3350935)))) (node (node (node (node (lf 1089541) (lf 3326223) (lf 1089541) (lf 1089541)) (node (lf 89464347826477860678582308) (lf 16912449553) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 46734143692867) (lf 140202833862863)) (node (node (lf 1543675923) (lf 3522881) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 138550679928886) (lf 12819243183) (lf 12819243183)) (lf 129206509478091) (lf 62129453998121)) (node (node (lf 50031738740763) (lf 3539313) (lf 50031738740763) (lf 50031738740763)) (node (lf 101717107974313) (lf 139652607492186) (lf 101717107974313) (lf 101717107974313)) (lf 8855446076609772716176) (lf 9298240007368015970476)) (node (node (lf 87046200935750735069642768) (lf 11275395112) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100905971885) (lf 136904298930377) (lf 208915598770268))) (node (node (node (lf 1630343) (lf 3195163) (lf 1630343) (lf 1630343)) (node (lf 32438747504683) (lf 128653061865496) (lf 32438747504683) (lf 32438747504683)) (lf 125908377215173) (lf 53332689952801)) (node (node (lf 46731190542357) (lf 3375437) (lf 46731190542357) (lf 46731190542357)) (node (lf 91880723694654925561987088) (lf 116561118134336) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 7315497029) (lf 1925227)) (node (node (lf 1946378261) (lf 3506557) (lf 1946378261) (lf 1946378261)) (node (lf 136902151184553) (lf 16643981414) (lf 136902151184553) (lf 136902151184553)) (lf 1531274456747122708) (lf 110621361574202983892762670)) (node (node (lf 11476983971) (lf 15033171975) (lf 11476983971) (lf 11476983971)) (lf 69823216705567) (lf 999920078253801626) (lf 17114833145))) (node (node (node (lf 1679505) (lf 3227943) (lf 1679505) (lf 1679505)) (node (lf 837765199746654370) (lf 128654135607336) (lf 837765199746654370) (lf 837765199746654370)) (lf 1646665) (lf 130307766132933)) (node (node (lf 84023517546408279781031942) (lf 3318163) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101167217803412) (lf 13422608456) (lf 101167217803412) (lf 101167217803412)) (lf 7449747535) (lf 68727060930667)) (node (node (lf 12684861589) (lf 12483338298) (lf 12684861589) (lf 12684861589)) (lf 104466222637226) (lf 122609976533143) (lf 13577312605488510992464)) (node (node (lf 125905424130211) (lf 10200743953) (lf 125905424130211) (lf 125905424130211)) (lf 7084410014100092207262) (lf 68725718556749) (lf 1144052860462170336))) (node (node (node (lf 1302663) (lf 3424565) (lf 1302663) (lf 1302663)) (node (lf 11879686309) (lf 131953475846196) (lf 11879686309) (lf 11879686309)) (lf 8560262142083443769540) (lf 66527500755045)) (node (node (lf 88520954929301) (lf 3359083) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339772813337) (lf 119861129461846) (lf 31339772813337) (lf 31339772813337)) (lf 8781650092566125297862) (lf 132507057873125)) (node (node (lf 12819095707) (lf 15704342533) (lf 12819095707) (lf 12819095707)) (lf 68723839311925) (lf 48933972287513) (lf 1040487)) (node (node (lf 56628003266595) (lf 14362001425) (lf 56628003266595) (lf 56628003266595)) (lf 12953559225) (lf 69825498701915) (lf 3547567))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3178765) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100616656707747) (lf 15033573472) (lf 100616656707747) (lf 100616656707747)) (lf 1597507) (lf 69825498701855)) (node (node (lf 1695919) (lf 3391803) (lf 1695919) (lf 1695919)) (node (lf 15906349229) (lf 105565330604086) (lf 15906349229) (lf 15906349229)) (lf 8560262142083443753096) (lf 62129454243881)) (node (node (lf 6789122479188201341064) (lf 3539307) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35737953542185) (lf 131955757547606) (lf 35737953542185) (lf 35737953542185)) (lf 53331750395977) (lf 130307900350637)) (node (node (lf 8191210140627843104918) (lf 16644087928) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 95507501207548606221221916) (lf 136903762043093) (lf 712759))) (node (node (node (lf 1122437) (lf 3326229) (lf 1122437) (lf 1122437)) (node (lf 101716168335525) (lf 98966247473176) (lf 101716168335525) (lf 101716168335525)) (lf 55531042054213) (lf 140202699612319)) (node (node (lf 10403111059) (lf 3342661) (lf 10403111059) (lf 10403111059)) (node (lf 16040452263) (lf 117660227125306) (lf 16040452263) (lf 16040452263)) (lf 129207314768067) (lf 136904835899593)) (node (node (lf 102814874558611) (lf 3449251) (lf 102814874558611) (lf 102814874558611)) (node (lf 136902151184567) (lf 136354475212896) (lf 136902151184567) (lf 136902151184567)) (lf 1794263) (lf 69826572574827)) (node (node (lf 7084274890716363292816) (lf 12482723847) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9298023808194401632412) (lf 1794139) (lf 1711436585126035516))) (node (node (node (lf 79791760605864921497911300) (lf 3522845) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831894059) (lf 98967321215016) (lf 58827831894059) (lf 58827831894059)) (lf 1630279) (lf 12986944728738332016672)) (node (node (lf 99516339626131) (lf 3375445) (lf 99516339626131) (lf 99516339626131)) (node (lf 8855301943827497320592) (lf 12885737536) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 14832738507) (lf 1630362445917274154)) (node (node (lf 4093878293) (lf 1187845) (lf 4093878293) (lf 4093878293)) (node (lf 1531963) (lf 138554169589866) (lf 1531963) (lf 1531963)) (lf 14832804037) (lf 140203773485231)) (node (node (lf 29140078338083) (lf 1106022) (lf 29140078338083) (lf 29140078338083)) (lf 106115691372719) (lf 53332555816989) (lf 17114800353))) (node (node (node (lf 1679517) (lf 3522857) (lf 1679517) (lf 1679517)) (node (lf 3020251173) (lf 100067638165556) (lf 3020251173) (lf 3020251173)) (lf 99135754527523827993837576) (lf 129757943210148)) (node (node (lf 118209782145171) (lf 3490145) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015777091735) (lf 139651399532616) (lf 105015777091735) (lf 105015777091735)) (lf 7449862223) (lf 68726792478797)) (node (node (lf 2214846491) (lf 14228168788) (lf 2214846491) (lf 2214846491)) (lf 35738222026805) (lf 66526426882133) (lf 16175194349)) (node (node (lf 125906229469349) (lf 12080783412) (lf 125906229469349) (lf 125906229469349)) (lf 35738356228129) (lf 123709890928845) (lf 1135043461647171776)))) (node (node (node (node (lf 1204359) (lf 3293453) (lf 1204359) (lf 1204359)) (node (lf 819750800968704134) (lf 1187942) (lf 819750800968704134) (lf 819750800968704134)) (lf 13356277955) (lf 69825364451407)) (node (node (lf 270353) (lf 3277119) (lf 270353) (lf 270353)) (node (lf 4228243499) (lf 119858981978166) (lf 4228243499) (lf 4228243499)) (lf 58829979623499) (lf 62129454227529)) (node (node (lf 7969822190145161576584) (lf 3342703) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 66524279119913) (lf 123159932829786) (lf 66524279119913) (lf 66524279119913)) (lf 101553310987325458780586000) (lf 132507057823949)) (node (node (lf 53328528793625) (lf 17046741118) (lf 53328528793625) (lf 53328528793625)) (lf 103916399665325) (lf 136903762043081) (lf 1693419987324829752))) (node (node (node (lf 73735) (lf 3277079) (lf 73735) (lf 73735)) (node (lf 128104447402121) (lf 109961363914776) (lf 128104447402121) (lf 128104447402121)) (lf 97926681115943859833552900) (lf 8265145767599913156766)) (node (node (lf 15944596496403) (lf 3424585) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737416622121) (lf 12483084346) (lf 35737416622121) (lf 35737416622121)) (lf 5436448843) (lf 136905372803241)) (node (node (lf 120409073868947) (lf 3187075) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288703145) (lf 128658162139236) (lf 106115288703145) (lf 106115288703145)) (lf 1794195) (lf 62129856897103)) (node (node (lf 8265006124671490523280) (lf 13422878792) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 35738356244527) (lf 1558297154291458074) (lf 139104060407996))) (node (node (node (lf 7379454313395251101828) (lf 3522851) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102815948431523) (lf 109962437656616) (lf 102815948431523) (lf 102815948431523)) (lf 98531217821735768159698950) (lf 8302034753247350751392)) (node (node (lf 117110136316053) (lf 3490133) (lf 117110136316053) (lf 117110136316053)) (node (lf 1387141674337476628) (lf 138551351017536) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 14832738501) (lf 130857723322570)) (node (node (lf 10805813403) (lf 10201636888) (lf 10805813403) (lf 10805813403)) (node (lf 1414164371881811994) (lf 139654083887216) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 990910679573102740) (lf 1144046262788145326)) (node (node (lf 55528357437477) (lf 16107233392) (lf 55528357437477) (lf 55528357437477)) (lf 105015911309487) (lf 68725718605901) (lf 17114603713))) (node (node (node (lf 385041) (lf 3391789) (lf 385041) (lf 385041)) (node (lf 7315234853) (lf 116560312827956) (lf 7315234853) (lf 7315234853)) (lf 128106595147973) (lf 7449944167)) (node (node (lf 7896026205551422750854) (lf 3391845) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 104465954168982) (lf 125358553464916) (lf 104465954168982) (lf 104465954168982)) (lf 16040730831) (lf 62129722662957)) (node (node (lf 6375596059) (lf 14630821978) (lf 6375596059) (lf 6375596059)) (lf 33539064504365) (lf 53332287348761) (lf 16175177937)) (node (node (lf 8412526040113556504708) (lf 12483436602) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 11806208975238779568160) (lf 139103053717661) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 3244303) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 16107315312) (lf 22542605918217) (lf 22542605918217)) (lf 1630403) (lf 123710025162959)) (node (node (lf 1319057) (lf 3440961) (lf 1319057) (lf 1319057)) (node (lf 91277957943850287122169894) (lf 128655075131446) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 12175256455500821782594) (lf 57731139051561)) (node (node (lf 50029859676187) (lf 3457393) (lf 50029859676187) (lf 50029859676187)) (node (lf 66524816023577) (lf 131956025983066) (lf 66524816023577) (lf 66524816023577)) (lf 132506252353737) (lf 9298240007368016167116)) (node (node (lf 53330676293661) (lf 10200743943) (lf 53330676293661) (lf 53330676293661)) (lf 139100906021021) (lf 136904298930389) (lf 136904768684216))) (node (node (node (lf 1122439) (lf 3490073) (lf 1122439) (lf 1122439)) (node (lf 8560118009301034123400) (lf 123155503644696) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 125908377182403) (lf 53332690051153)) (node (node (lf 46731190509587) (lf 3195211) (lf 46731190509587) (lf 46731190509587)) (node (lf 62125695672361) (lf 138550948364346) (lf 62125695672361) (lf 62125695672361)) (lf 6241787981) (lf 1080992018976014504)) (node (node (lf 981886983952621714) (lf 3416479) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 136901614280873) (lf 139653278580836) (lf 136901614280873) (lf 136901614280873)) (lf 48933972254741) (lf 69826438324327)) (node (node (lf 1306066984232058915) (lf 14362402902) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 35738356211743) (lf 14832853147) (lf 17114718399))) (node (node (node (lf 9887797121271134814212) (lf 3309861) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129204361715875) (lf 123156577386536) (lf 129204361715875) (lf 129204361715875)) (lf 927851487757353094) (lf 1603340847951945764)) (node (node (lf 7822230220957683957892) (lf 3440987) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447573) (lf 119860189937736) (lf 103916265447573) (lf 103916265447573)) (lf 1695823) (lf 130857655943338)) (node (node (lf 10805813397) (lf 12214255621) (lf 10805813397) (lf 10805813397)) (lf 105016045559963) (lf 122610110881943) (lf 62129856716849)) (node (node (lf 88255274378863047984037892) (lf 16912539772) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551866527) (lf 53332555767837) (lf 16712081633))) (node (node (node (lf 1302673) (lf 3178801) (lf 1302673) (lf 1302673)) (node (lf 11611234469) (lf 125356405981236) (lf 11611234469) (lf 11611234469)) (lf 128107668906181) (lf 13208364209916567142438)) (node (node (lf 84628054252196339615170568) (lf 3539301) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1515577) (lf 136353669906516) (lf 1515577) (lf 1515577)) (lf 14966972615) (lf 68726792429613)) (node (node (lf 10805829783) (lf 15301910628) (lf 10805829783) (lf 10805829783)) (lf 68723570860061) (lf 66526963769429) (lf 991335)) (node (node (lf 30239724216359) (lf 13422960712) (lf 30239724216359) (lf 30239724216359)) (lf 12953575613) (lf 1826911) (lf 3449251)))) (node (node (node (node (lf 73733) (lf 3178773) (lf 73733) (lf 73733)) (node (lf 89464347790445215167578120) (lf 16912621692) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 46734412128323) (lf 140202833862815)) (node (node (lf 1812111379) (lf 3547567) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 139650191573046) (lf 11745452199) (lf 11745452199)) (lf 129206375243971) (lf 66527500509225)) (node (node (lf 50031738707987) (lf 3162487) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717107974297) (lf 125359358771296) (lf 101717107974297) (lf 101717107974297)) (lf 1761493) (lf 9298226494919463764140)) (node (node (lf 106113677910169) (lf 12080021511) (lf 106113677910169) (lf 106113677910169)) (lf 139100905971869) (lf 123709622395033) (lf 208915598770236))) (node (node (node (lf 1122313) (lf 3244315) (lf 1122313) (lf 1122313)) (node (lf 58827026571307) (lf 131951596797976) (lf 58827026571307) (lf 58827026571307)) (lf 125908377247941) (lf 53332555735073)) (node (node (lf 46732801155093) (lf 3440973) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783081) (lf 117660629778496) (lf 106114751783081) (lf 106114751783081)) (lf 7315628109) (lf 61030211084363)) (node (node (lf 4093878299) (lf 3539325) (lf 4093878299) (lf 4093878299)) (node (lf 136902151184537) (lf 16912449638) (lf 136902151184537) (lf 136902151184537)) (lf 1531272257522401300) (lf 140203907735787)) (node (node (lf 93469629776035) (lf 15033491552) (lf 93469629776035) (lf 93469629776035)) (lf 96114251527134608588390430) (lf 1810525) (lf 17114833137))) (node (node (node (lf 1286277) (lf 3375401) (lf 1286277) (lf 1286277)) (node (lf 1053937981860438178) (lf 131952670539816) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 40136939708425) (lf 130307766132901)) (node (node (lf 100615582834835) (lf 3375457) (lf 100615582834835) (lf 100615582834835)) (node (lf 103366241058964) (lf 128656283091016) (lf 103366241058964) (lf 103366241058964)) (lf 5302214727) (lf 62129722712141)) (node (node (lf 14832345237) (lf 12885991488) (lf 14832345237) (lf 14832345237)) (lf 104466222637210) (lf 999917878962077846) (lf 13577312605488510992432)) (node (node (lf 99517413499043) (lf 10201735192) (lf 99517413499043) (lf 99517413499043)) (lf 9371810785588751483038) (lf 68725718556701) (lf 1144052860462170304))) (node (node (node (lf 1433735) (lf 3473717) (lf 1433735) (lf 1433735)) (node (lf 12685025453) (lf 136351522422836) (lf 12685025453) (lf 12685025453)) (lf 7969930299079227113608) (lf 57731273498697)) (node (node (lf 101715094462613) (lf 3391851) (lf 101715094462613) (lf 101715094462613)) (node (lf 35737953558569) (lf 123159664394326) (lf 35737953558569) (lf 35737953558569)) (lf 1712209) (lf 132507057873101)) (node (node (lf 14966579355) (lf 15704563818) (lf 14966579355) (lf 14966579355)) (lf 68723839311917) (lf 66526426865689) (lf 1040471)) (node (node (lf 56628540203047) (lf 14362484822) (lf 56628540203047) (lf 56628540203047)) (lf 12953559217) (lf 53332690034719) (lf 3383707))))) (node (node (node (node (node (lf 1204357) (lf 3195149) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 15301640209) (lf 100617059377319) (lf 100617059377319)) (lf 4765294659) (lf 52232909938767)) (node (node (lf 927837191354318982) (lf 3522875) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1433647) (lf 109963377180726) (lf 1433647) (lf 1433647)) (lf 1663051) (lf 66527500754985)) (node (node (lf 7969714099905612644488) (lf 3309933) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35737953542169) (lf 136353804124246) (lf 35737953542169) (lf 35737953542169)) (lf 62127843418185) (lf 139104127639757)) (node (node (lf 1318945) (lf 16912449541) (lf 1318945) (lf 1318945)) (lf 95509714816837451367415836) (lf 123709622509769) (lf 13798732086665336766518))) (node (node (node (lf 1220741) (lf 3162391) (lf 1220741) (lf 1220741)) (node (lf 128104447402149) (lf 100065759117336) (lf 128104447402149) (lf 128104447402149)) (lf 55531042086981) (lf 140202699579599)) (node (node (lf 1237139) (lf 3162439) (lf 1237139) (lf 1237139)) (node (lf 16040583343) (lf 119859250413626) (lf 16040583343) (lf 16040583343)) (lf 981897982156300482) (lf 136904835899561)) (node (node (lf 120409073885339) (lf 3473785) (lf 120409073885339) (lf 120409073885339)) (node (lf 101717107875993) (lf 138553498501216) (lf 101717107875993) (lf 101717107875993)) (lf 1761475) (lf 62129856929871)) (node (node (lf 8264866511433774596240) (lf 12885426183) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9298023808193998979228) (lf 52233044189259) (lf 16980484317))) (node (node (node (lf 110512261243017) (lf 3211553) (lf 110512261243017) (lf 110512261243017)) (node (lf 58827831861283) (lf 100066832859176) (lf 58827831861283) (lf 58827831861283)) (lf 56630151028807) (lf 12986944727638820388896)) (node (node (lf 117110136283283) (lf 3391829) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 128655746220096) (lf 1482805) (lf 1482805)) (lf 15906480331) (lf 1630363545428901930)) (node (node (lf 6241361941) (lf 1089553) (lf 6241361941) (lf 6241361941)) (node (lf 34638710399003) (lf 139653681234026) (lf 34638710399003) (lf 34638710399003)) (lf 14832803989) (lf 1144046262788374734)) (node (node (lf 55528357404707) (lf 15704342535) (lf 55528357404707) (lf 55528357404707)) (lf 106115691372703) (lf 51133398294605) (lf 17114800321))) (node (node (node (lf 1679533) (lf 3162411) (lf 1679533) (lf 1679533)) (node (lf 3288703013) (lf 102266661453876) (lf 3288703013) (lf 3288703013)) (lf 99135754527527676485877768) (lf 127558718357668)) (node (node (lf 118209782210711) (lf 3514795) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107859607) (lf 117661971955796) (lf 101717107859607) (lf 101717107859607)) (lf 14027448523) (lf 68726792478765)) (node (node (lf 4228128799) (lf 14362001413) (lf 4228128799) (lf 4228128799)) (lf 35738222026797) (lf 48934106603545) (lf 16175194345)) (node (node (lf 125906229502117) (lf 12214255633) (lf 125906229502117) (lf 125906229502117)) (lf 35738222010401) (lf 139103322218709) (lf 3162371)))) (node (node (node (node (lf 1335431) (lf 3326221) (lf 1335431) (lf 1335431)) (node (lf 819750800901554310) (lf 15704342545) (lf 819750800901554310) (lf 819750800901554310)) (lf 13624713411) (lf 69825364451359)) (node (node (lf 401425) (lf 3309887) (lf 401425) (lf 401425)) (node (lf 7449468971) (lf 123157516910646) (lf 7449468971) (lf 7449468971)) (lf 50033081278531) (lf 62129454227497)) (node (node (lf 7969822190145161560200) (lf 3375473) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 66524279119897) (lf 125358956118106) (lf 66524279119897) (lf 66524279119897)) (lf 101553901283135817486237712) (lf 132507057823917)) (node (node (lf 53330676293663) (lf 1187847) (lf 53330676293663) (lf 53330676293663)) (lf 103916399665309) (lf 119311441666201) (lf 16712016089))) (node (node (node (lf 188423) (lf 3408153) (lf 188423) (lf 188423)) (node (lf 128105521160357) (lf 116558433779736) (lf 128105521160357) (lf 128105521160357)) (lf 112713432342723) (lf 9371954918371161194654)) (node (node (lf 29138736029715) (lf 3457353) (lf 29138736029715) (lf 29138736029715)) (node (lf 62125695688745) (lf 128655343566906) (lf 62125695688745) (lf 62125695688745)) (lf 5167996997) (lf 136904835670185)) (node (node (lf 837756402579759250) (lf 3219847) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 106115288703129) (lf 131956697071716) (lf 106115288703129) (lf 106115288703129)) (lf 981902380739608722) (lf 62129856897071)) (node (node (lf 1335331) (lf 14227767303) (lf 1335331) (lf 1335331)) (lf 35738356244511) (lf 12765570287955624935450) (lf 2089087))) (node (node (node (lf 237585) (lf 3178789) (lf 237585) (lf 237585)) (node (lf 129204227498147) (lf 116559507521576) (lf 129204227498147) (lf 129204227498147)) (lf 113812943986883) (lf 1876069)) (node (node (lf 117110136348821) (lf 3539285) (lf 117110136348821) (lf 117110136348821)) (node (lf 1387139475112755220) (lf 139650862661696) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 15906480325) (lf 130857723322538)) (node (node (lf 10537361557) (lf 11275378728) (lf 10537361557) (lf 10537361557)) (node (lf 11584834534455803985946) (lf 138555109113976) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1761367) (lf 1974385)) (node (node (lf 55528894308389) (lf 16643981319) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309471) (lf 68725718605853) (lf 16980582641))) (node (node (node (lf 647185) (lf 3440941) (lf 647185) (lf 647185)) (node (lf 7315365933) (lf 117659824472116) (lf 7315365933) (lf 7315365933)) (lf 128106595147913) (lf 7449927751)) (node (node (lf 1253401) (lf 3424613) (lf 1253401) (lf 1253401)) (node (lf 101167352037526) (lf 14227914836) (lf 101167352037526) (lf 101167352037526)) (lf 13893198023) (lf 68727060930637)) (node (node (lf 6375596055) (lf 15033171973) (lf 6375596055) (lf 6375596055)) (lf 33539064504349) (lf 48934106505241) (lf 16175145169)) (node (node (lf 8412526040113757855876) (lf 12885426193) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 11806208975238779502624) (lf 9298167940976811344076) (lf 3227907)))) (node (node (node (node (lf 1597603) (lf 3260687) (lf 1597603) (lf 1597603)) (node (lf 57727649128485) (lf 16643981329) (lf 57727649128485) (lf 57727649128485)) (lf 1663171) (lf 140202833862871)) (node (node (lf 1450129) (lf 3473729) (lf 1450129) (lf 1450129)) (node (lf 11879702699) (lf 131953610063926) (lf 11879702699) (lf 11879702699)) (lf 12175328513094859710530) (lf 66528037642313)) (node (node (lf 50031738724379) (lf 3482023) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524279021593) (lf 136354072559706) (lf 66524279021593) (lf 66524279021593)) (lf 8265082710607389065360) (lf 9298240007368016167084)) (node (node (lf 53330676293657) (lf 10201653272) (lf 53330676293657) (lf 53330676293657)) (lf 106115557138605) (lf 136903762026697) (lf 2072701))) (node (node (node (lf 1237127) (lf 3522841) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034107016) (lf 125354526933016) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 117111747322053) (lf 53332690018385)) (node (node (lf 46732801122323) (lf 3244363) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446957) (lf 139650460008506) (lf 62126769446957) (lf 62126769446957)) (lf 7315529805) (lf 1117020815994978472)) (node (node (lf 1286173) (lf 3441021) (lf 1286173) (lf 1286173)) (node (lf 136901614280857) (lf 15704342630) (lf 136901614280857) (lf 136901614280857)) (lf 51132995510293) (lf 61030076833871)) (node (node (lf 11208532131) (lf 14630469639) (lf 11208532131) (lf 11208532131)) (lf 69823350956087) (lf 14967070923) (lf 17114587327))) (node (node (node (lf 1286289) (lf 3326245) (lf 1286289) (lf 1286289)) (node (lf 129205167055019) (lf 125355600674856) (lf 129205167055019) (lf 129205167055019)) (lf 963880284776317062) (lf 1603338648727093284)) (node (node (lf 1237015) (lf 3490139) (lf 1237015) (lf 1237015)) (node (lf 103366442524836) (lf 123158724870216) (lf 103366442524836) (lf 103366442524836)) (lf 5436465227) (lf 1941613)) (node (node (lf 12684894365) (lf 12214902838) (lf 12684894365) (lf 12684894365)) (lf 103916399583387) (lf 14967038103) (lf 62129722695761)) (node (node (lf 88255274414894044026257412) (lf 17046683655) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 140200551833775) (lf 68725987057741) (lf 16712081601))) (node (node (node (lf 1433745) (lf 3375413) (lf 1433745) (lf 1433745)) (node (lf 12684992683) (lf 12080431156) (lf 12684992683) (lf 12684992683)) (lf 119310502109321) (lf 1908841)) (node (node (lf 84628054252200188107210760) (lf 3359079) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35737953558581) (lf 138552693194836) (lf 35737953558581) (lf 35737953558581)) (lf 16040714439) (lf 110016382146554406048989228)) (node (node (lf 12819112095) (lf 835589) (lf 12819112095) (lf 12819112095)) (lf 35738221977645) (lf 53332287332377) (lf 991319)) (node (node (lf 56628003282983) (lf 14227767313) (lf 56628003282983) (lf 56628003282983)) (lf 12953575609) (lf 53332690034775) (lf 3482023)))) (node (node (node (node (lf 172037) (lf 3195157) (lf 172037) (lf 172037)) (node (lf 89464347826474012186542088) (lf 17046683665) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 55531042021443) (lf 122610245099727)) (node (node (lf 10134659219) (lf 3457347) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 105565599039546) (lf 12819226795) (lf 12819226795)) (lf 129207314784459) (lf 136905372803301)) (node (node (lf 10404224882845128286226) (lf 3252619) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 136901614297269) (lf 15033221216) (lf 136901614297269) (lf 136901614297269)) (lf 1794261) (lf 9298240007367613317292)) (node (node (lf 106113677893785) (lf 12080701492) (lf 106113677893785) (lf 106113677893785)) (lf 7084401006900703232156) (lf 136904298930329) (lf 208915598639164))) (node (node (node (lf 40134926082057) (lf 3277083) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831877675) (lf 136349643374616) (lf 58827831877675) (lf 58827831877675)) (lf 7822338331541218279556) (lf 12986944728738600517712)) (node (node (lf 46732801187861) (lf 3178833) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766697) (lf 119859653066816) (lf 106114751766697) (lf 106114751766697)) (lf 100344827939109294114947140) (lf 59930564976683)) (node (node (lf 2214830101) (lf 3359103) (lf 2214830101) (lf 2214830101)) (node (lf 136901614182553) (lf 17046683750) (lf 136901614182553) (lf 136901614182553)) (lf 1531274456545656852) (lf 140203907735759)) (node (node (lf 1351717) (lf 15301640199) (lf 1351717) (lf 1351717)) (lf 96114251522628260181950494) (lf 53332555817045) (lf 17114833121))) (node (node (node (lf 1417349) (lf 3408169) (lf 1417349) (lf 1417349)) (node (lf 1053944579064430763) (lf 136350717116456) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 57729796874309) (lf 128108474179749)) (node (node (lf 100615985504407) (lf 3408225) (lf 100615985504407) (lf 100615985504407)) (node (lf 846777897163456660) (lf 131954818023496) (lf 846777897163456660) (lf 846777897163456660)) (lf 6375989323) (lf 62129722712109)) (node (node (lf 14832607389) (lf 13422362629) (lf 14832607389) (lf 14832607389)) (lf 103366643761306) (lf 1777753) (lf 13577312605488510795824)) (node (node (lf 125906229436579) (lf 11274616849) (lf 125906229436579) (lf 125906229436579)) (lf 9371810785588483047582) (lf 139103053766869) (lf 1144052860462039232))) (node (node (node (lf 1695879) (lf 3506485) (lf 1695879) (lf 1695879)) (node (lf 15906250925) (lf 138550545711156) (lf 15906250925) (lf 15906250925)) (lf 8560226109437932765320) (lf 57731273498665)) (node (node (lf 119307280507029) (lf 3441003) (lf 119307280507029) (lf 119307280507029)) (node (lf 35737953558553) (lf 125358687682646) (lf 35737953558553) (lf 35737953558553)) (lf 53331750412361) (lf 132507057873069)) (node (node (lf 12819095703) (lf 16107044869) (lf 12819095703) (lf 12819095703)) (lf 68723839311901) (lf 53332287234073) (lf 1040439)) (node (node (lf 88858040197222780681601030) (lf 14630469649) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12953559201) (lf 53332690001999) (lf 3178761))))))
set_option maxRecDepth 524288 in
private def p2464782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x341628587230d061b6c3ad4d038ac214e2680c2db05ae056c0684cff955e0dac5634b89971200ac3334c318ae630c267ec1db0cc92f8e01c8be299f715cc63d4cf98d3e19aa67bc1cf17463252254c5bb082e12a2408c92d10212e8e5d182ca99eb103c2544cf3962e165c56a4cf18a7223c432b4cef87a20bca676c7c3144133ae370879a99d30ae43b14ce78cf2194a5cec59717393396374842519c71e6c670cbeb0a71232649288c899bf1d6c499c93312213376478865299b72d7432a48ef924a23ba418c925106122b649288ac99b31ba461d4cd7884a1502499c935126533566628896990715a46414cd397ae1e325e2cbc50f1933461d482ea999f324c3e2889a999b160c3c64b9d8d4a2e72499c9330f35332e3408a0c9993330c44d4b9d8132024c5ce4cc78ef62882662c9171229330e3dd8c92998315a465fc4490a16118a65ec7bb0e992eb603c805b002e06e425386d2919b23345d682cc9977004c00b852e902b20540394cb98d3a1e3265bc77d13f9248e0cb864112461e32472c8e711c932d636d879a9967318c4f44cb18db219525c0cb810d8532be3748652994f025404983370b32329a656c1bf0ca932ae1b8879e995324f444082ca927f24fc4a0890e994f03340874ca5832e328e1bd8ca18c821e7c64fcbc311bd327604a809301c6326e195810c99331eec44d4c97822216b23fcc7f911c932560e7865499272884648c77b14192e6e5cd8072991f1f4c4f84c8d8b1a1e52645c5771913065c3204c87817a0b3a642c5731907142c31f48f9924a23e2640c0571292038c07280d08ff331943fc891897bf237c320492397be248a63fc2b9044131f615c875c98f7109429c4c798f86285263bc7bb143931d6296812e98e70ca41774c7186c61eb25fdc19717f5226e6218a188ff71fec44d4c6f8f761df45104c6d8ba614ec5f587a296bb2d744774c6b8efa1f1c5104c69863e0b5a633c50b0eb5315662a89fc98cb142c3b14c638f062832630c4230ca5317e2e9879a98bb175429d4c5b8dc21e72371c6e3084e194a62cc0ab05b5315e4c78945011202c405d8b6c98ab1e045064c538b1a16144fa842513f131460c880b901e51fae49787ea900f201c0394c4f84d6099c1f94c4d8f0227f2625c18f076a0fc2624c7751431311e19a8236988b02f429e4c438eea2832620c5bf0a7120164028054987f1e7c3fac9370fea21ec1664c3d817a14ea348c6911877109432947e98eee28623f3c7e90fcd30e649d8bb50a7530de1bd879e986b02f41664c33884a30c632988f10a7130be11f82470b5a16ac08b811d092612345b64c2d87621ec2615c0bd039e0c2c16748b3925a22ca1d1c40f0986110a1d0c3a300c60e82614c1b705ce0b6a613c4cb0992198a612c32105d5308e266843e9843307c56b858915a5307e2c6859b15f9307626684429807300c60e8a4d0d1e2b6260ec69b0d1a295a60dcaff0cf22c0260ccae50d2a2cd2601cc03165d305e185803f01f13056585858515f1300e56f869514b917862f185e083470ce40d1810c90f3300c43c4c13840608ca608c20505dd22be48b88ae981f1854606c4530ab9302e36b8662981317dc3204c0783e20bba602c5910f292ffe33b86a517fd300e49a885e98030ae41114bff97e225ca5fec1e505ad2f1e011801f178d206e1c482d68fe701cc3f9881a97f7142c3224be197c21502463c8c7126a237a5fcc31f0f291c36386806890cb1fec4324861924a21825fbc18305460f725facbed0f3d2fce5d98b9497e3008c010865697df10ec3314bbd87922ef25f6cb5d10f52fae5ae88c897d30f041764be787a20d725f2c37111052f8e151808697c323243238bdf8fea23825eec89317b724d443c48ed926a23b25ecc929106b239c41a4bd78fea248a41cc92d10712f56491892511292f4e3578ba6907724bc41d4bd18dd219e432a4bcf87220d725e6c31f05d92f2e1b5879e90c721f410f87f78fee218a5e4c71300d12f1e2e98540978b24845e1c93512652f062c28794977f008c00f853c977b0c641764bbb86420f2417848818ff622025dcc93510f20b3a5dbc31b05dd2ed63fc88cc976714f4478c8f1122e232a5d8c2cf175f23345d6c8e710fd2eae4558ba9926a231a5d3c3350f292e9632b8ba396ea21f25d0c941127d220e2e1879e90b7247c42d47fd8ffa220a5cfc021003e0b3a5cec43b09092e6e40a88a9923e22a25ccc31f05dd2e5e1b882ca91ef250447b4b95884a195a5c9c15f0be6131426886d297230a241244b8f881212bc24a842b171b22cc49688a09717199c33284cf0e1e01a25c4c6670cca133c21f4b8784b21b525c2c6d90d852e0e37086c0970324c447dc94111f52dfe3918b1e96fb28d405e8a7296f702ac29d4b79837e19a25bbc3d50c521ee25bac7f711e12dce33486630d4e07a25b5c00503a22daa2f0c5e100d12dc61ca870696df1b3c36a8285098e01a2409c1bf0379201e40987ed80aa1fb440347e78fce00125b6c00516d701543f3892d10091c1e384870700d12da61c4835c96cf1ba45b2c37b0f392d8e2128ad696c3001403987eb125e204a5afc81300e52d763fa893696b7076416d4b5996ae2cc459d867916912d5e5ab8b2b0d022cba5abc67b0d162ce25aacb5516ae2b9c2b58aea96af15d42b28afc96ab2bd458385611649) (ReplayFast.packedGroup 6 0x2c942e18b169aff189c314801089eb13ac27a84829afb0eac1b583ea9af7096438b4d798a12140c4034d77862e00fc1114d759652170c58d4d73887a19a26b8c2a1054a06f26b7c08509e21b5413c825a9adb28f451c8d05145935ae51e8ce9144535a627a84589acf2c842e18b129acb1dfc6b1c77b152533de67b8d5b968e1b8459a4d338e461b0267bc653166931b63708652938327045a086e1165d2dfe59f89d98f062a724eac4f90c622746040874c8c5f00a401382da8c5718bc041862a9373060407549ad937226b24e6cb7f16412726347869916610136049804c938b271452382ff1445271618882fd144d270636d86e9165926e64dc8afd0ae228d24dec0e505d926e62b58581146126d6473856b125926c644885c311cd26b65928b070ada28fa4cbc3710dd2265c4d4cbed0f39268e032812e933f1b3413c871e93372a6446d81bb05d5251e0dc8946932f073c5cb49938cf229624c8c2db05b20a040f54989860a073c165497d87560bf41f5496d8b2e254e352879484f31b3413c86d49293065c18883f2928f09d40f44943839a19524a0c67f19ed24be2b08c6c8033260400c492d92d224ba48fc965125924764ae891e922f255c48e490b9312245a473c9711215236e4c288e691af263446d48d392fa235a468c96111a522f64a988d09177253445e48b592f222ea44fc975116922764a7889e912325b444e488792922242442c947110d00d601280348037006c4424935805234ca043c2971ab50136012804c80930094024404b804a012a021c08b008501060458040808b022c0224043805a010a020c02d00810116016804480230044043400f801e021a006c00d010d00664e68018925f26d400c492d9362006248fc9a9003124764d18018922f275400c490b937a0062473c9d10031236e4ec801891af272400c48d3935a0062468c99f003122f64cb80189177271400c48b59382006244fc99b003122764dc80189123264c00c48879322006203ec07d003101ee03d8018807700ec00c40398072006201ac035003122164a1801880ff01fc00c4037806e006202ac89100a90016448800490af224442b482591222092039c8db00e5202e485880a8fe3242c3f847ef923e1fba429c91f10a520ae48f882a9043247c4104803923e200a439c92f116921a6497886890a324bc428481f925e207a3c3c92d0f0d219e4968866904f24b44134843926a210a438c93511a521be49a88849033250440c486d9282234214ac89d052906d644e81b4829722740a5484d913a221a41bc89d106d205e47388169097239c46b440b922e102a138c91704e11e1e48e8786897f22ec25f4845917a12fa205c89f08150a56439829484e321c4138484390da09c2420c86f04e106d642681b49033212c0da414b908a052a40bc8430295203e420814a80e72064039480b902e01ca02ac80f00a9202640480548fe3202c02a40058fe200123f7c7ef000930ce33e8c3299b31a0c66c4c51860e31420ebc67f192906660468198833702340cd41d58042075a0e9c02103a5036e01081d4805f00bc06d41ff806207fa100c0310401112e019844a889b00cc226442b804610aa5c7c023171d10a60118428885b008c216450d81221432021c01d0085010600e80408a1f02442874045803a0112060c01f018135863528c8c9a6709d4699481b8662206a6adc0971ab5349e1968d26993b164464e4c238056308a60ec02b1839116601d845888af00ec22b445580761152220c02b0881013601a804c8a37026428d45178132145a28cc0990a31034e01380d281a3009c06840d5804e0352161c0970585069604a81a4835702540d54049806a01220d6c0950359012e01a804a9723098c5c840e9806e03a2075c03701d5083601c820c81db00dc076443f805610fa162c097058907be01481ee835302540d4420f8072083a105c0390415110e015844283db00a40f641eb805207aa0f4c02903d1069e04a81a699eb130c67a43a380560e8a6afc6a70f2935760ec81e104b9356e13982c49ab3065c18383ec9aaf019c1d34d55808e04326a9c4a30d99354625184fa9203245c4804d4f808e043a6a6ca89124b1e0c577487b924a21ea47ec93511f9352e21c866a9a931dfc5444d478e061b3426186628dff05f41ae46fd8dfa1bfc0344d4584a20d6a408c81100e5350e13c825c9a83061c3234d3f828e0b32406c05511b6203269ec6db0f3934ee2e18ae8922b245448b88e29a2f345c3ad47eb8fd6001269cc5c31969228e48f88a29a6f095c1ad4d358db22bc2699c1b903d934c60dd835a9a5f170c3cd4d2d8f0a2a22695c25906b534a636d8af09a4f079440d4d258c421ee2691c419088a348a0d3c173029a069a691c4fd08f934763bd8aee9a372bbc68d8af50f8e3472690c78115cd347e3ec8aea9a3b1dec57c4d1b8eea2bba68cc75d1a2f1e7468acbc3122121d621c86628e2f0d841ad815116dd1c3e38086ce8e1b1c3c38647158e2a019c38b42bb857601cc4088874914f24b44534d138d1e31f2688cd110efe1e145854d1195161df454e4d0f967e34363be8b008e33019403187188bdb24dc47085d90f3e050432045eb8bda17ac0344d0b87f60fd41754d0980ca019c1cf4d078656038c684810d08de341a684c155035205dc1764d078aba0bb417787b717ed)) (q (ReplayFast.packedGroup 6 0x18433445b785720dec68c40619e123b044ab805f00c21c6c2db879105d516de005800900c2082c04282a5053a1ee42db86d49e1300ac01486669d83255c19486a70f8e3b0274ec0070012002c4858e9d0e9e3b0c4c2895700be0174013802907920f444ae83a512b60b7445e8b65127a1fec6d1894f06521a9c7604f0785720fac3ce8f059786224a2dbc5b7094d3c0e10582f29e031dd445a4eff8e461d7277ec64709b2143a77dc41b16d93be674e87a49def0e4416e4ef58b921e7a779c5c90a753bc615c8eef8a161d826d8c3771b613bb677488b492af255c3c189789dd7095c1b04ee98eea236a020ce3b00813b9e4498bc3186d3b9614e86ce9dc7095c1e983609bfb072c6fe4dd986f23762770c37b1dbf02f42e9857711993b4e323850b13031f0c4c049b192e2002c00480071da626c276ec2a106c13b6e37487a499af15ec66b42cf817a0b3a76cc05d00c2399c28f85f29b97073c6e54ed7813a047a1c0c3811c8922263f888889dab176c3cd4ed38016002400385d30a3e247a768c4e11d9f102424a43858fe222241c24ecd817a39c2765c7c71309376e1d78dda82830fc40a083ea896b12cc25a85389d9317dc6414ec7840e0f141784e9d805600a474e4ec591b63b0e3ba897898f71f444b842cf839e31ec1674ec180be00940148233046e0a641624ebf83f2086a75ec7c51d77263475cc77b12f13ade1bd82b90e563462700c027004a380275ac7c71d633ac44c64eb393520b324bec2b912f93ac63bd88b49d5f073c34782b91caa22541f54ead821e042c755c17503513aa60cb8c3d1d4f231c3204ea58f76242a751c78111693a8635787949d3f109c20f8b6c9d3b1b5c374866912e93a6e3be89689d3305ec1ed4e9783a2195274ac7050e0601a2749c3371d23033416c471d80ca018c38e4e8f8d561212746c41509d21162745c39b073a01a2744c2811d11145628a8482881b103422c4e8982a20e9a743c35d04ee0d82742c35d06be0a7c6a14e8383ca1992740c2b90d321d8273fc1cf1ca939f66898e7b91da2442720c50d1c822302728c37f03220fca616c79d0f360dfc1be84b51ca124fe616893f1a2539e61e8835a9cef12bc2144e75940a003c00688e696d707245b54e73863e0baa735c0330fda39aa738c3710b922332737cbaf0a7539b60bc80e89cd7138c0b8c17116bd02be05782cc9cd3003c00880369ccf009c015854c9ccb0244045846913e5398e0d98265049539863458a569cbf1f6455f4e5d8dd21d6a72dc93110da16aa426c84d1279396615883ea986b0c1c61a4cb18d1e073c6584e57917e14325e4c7111791395647786549ca71ffc0214e518a1a01544614e4f8db2194a726c5c70a71392e18683051595391e36b87ac8bb31e3c33145d79c8e176440285d70dde1e6a2ecc5d906ea1e7a216c42d11462022724c2b50ec5391e1b98e458de21e72721c311032e0fc2720c9430fd938fe7028caa9c7b1a9421d86669c77200c4044e398c7e05a43234de9837e37a271bc5a112a538d633286690d4a10fa719cbed195538c62af87949c5f0ad4378875c9c5b19dc3ca4e2b8b8638a66558c9f0c7d35e60488d789bdf0c1c6f74e27821604340aa81a89c4b142c395875a9937038c2c88c9a9b470d946d14e2389d21462710c6691c3f251c3694e1d9bf637da70bc50b1c2d38662e28e189ab30d946ac4e1b8a0e1b743ad4e19822e16b270bc69b1ba5212601f84648333066440588489c2b08241754d9b806600b46cd89aa9a7f1c043d6436f86de34fa709c7010cd11bd637a89428a2f130428b4e11883614e2707c36b032e0fb2706c9e5001a004400788bc9a77174c69d4e0b8cfe195a704c00f1139381e00788da9c0b24ec47286409b7f175c6df4e0396ba1e72700c0e3021537fe1658db31bfb07045b64dfb816e14ea6fbc8111bee2d7a6fcc0bb01f137de4028deb0fd537d65918725164117462e88dc498f721fc41a8bb510fa22bc05e8577007e109463d8c170c7a11a26f9c81116be20543f788050ba237aa6f8c1bb04b537be1b28ddc919b233429d4ded8116023c1114deb883a14e26f4c4190cd1379e4f489dd193a27f26f2c5610a75378e21286589bc316342424ddf998a232a6eec0bd1ab22f741664ddb86ca063c1f64dd9817e0b326ebc011001a00e26eac7050cd1374e01f84688ba317542e887ec9ba32ebc2a04dcf817a2ec46e24dcd8ba236fa6e5c695172937266428a3c9b8f142c2bf863e9b8b15dc61e4dc39416270c4034dc18d562d326dfc5050c7d36f60df86649b77199c331828303d136e615c83ea9b6f0c8c6dac0e305d936ce1b68db183960b2a100c223044206c41004daf857225226d6cab9064a2a1a6d5c69f1b42142c59c4da9918e14e26d3cda715d6158c56b4da78ac215a45684da58b7e14ea6d1c2b9060a0faa6d0c6a515b5367e410883c87770ae463243b987760ee44034d9d823a2db26cdc50b08cd3666048808d0c89365e58e8aff0bee2c3a500ca010022003400788909b2b10ac00288a49b2721b447d8c2f0d8536463be8a6e9b1f2be43be8ae69b1b17446c5c4270a71362653885f714dd361e5758ae90bee2b9a41dc83b16bd36166c28313061229126c2ca4b061a29a26c1c365131118266c18d85161a182457e4d858bf6180457d4d8396522c2c2fb8b1a9b03) (q (ReplayFast.packedGroup 6 0x1ba432586530e9e3da43f28c4d083206fc50680ef199e281404c809318a614744fc8ee913ea12143c886af13c2073c4f2852913693da65068c9114421f1c6244f6580263d927b3c6e90f353d960db89b49ec714a429388869ec30d8c5f34f5f884a174c78847f38362195239dc7f30e753d76055836305b11a2e2c0868a9eb70c2c6f34f598fa628727abc79305d9194634a803f0622065c15c850b0c8a23844718861115a33141118dd30ca231927aac26904de0fca7a9c4bd096e191a7a8c7ed1002010a770c3071dc13d3e28f8a009e9b16fc3204f4b8dc2316c32a8363037e0b5a7a4c6ed10093d1e296852b110d07b611b8235036e07b27a2c41308a93d0e03c805b0a3e148c29084a7170e221a7a0c37f0bba1e7a79fc5db084214e279ec0950126015c087810d013e035279dc32b0f292ee61588bb89e731bc415b875c9e6f1b5c3664f3583760d82799c0bd05a13cc60ef82dc9e5f1a6c600c03f06223002796c4190cc53cae20c8c0a9e5330dc793cbeb1de53c961b5879c9e4714a406882dc9e430df41f54f1f89b213943ad4f1d85720fca78dc0e302093c6616d809f13693c5e0c6864084570bcc11582ec9e2b062c1f64f138dc21952287c8c10a1d3c463748ee50ca53c3e2e98ce38db6338a786c5c90f3533b66488cec98df31bc50e4f099e0a0fb2780c5d3196930ee3468c3a9df334142e98911178632d273dc50b084a1d6c73d86529dd3174c2b98c329dcb2dd449c879a9db70dec7594ed9821e043404f80ec9da7120c20684849d97116420986cc9d8b0e441ad4ec38db21b0275ec77b156d3ae61778e9d05d93ad612c86d2921b0b6c16b815b12193ac616b8ea5871a0e3c0344ea385b60b5c332866702b6133c486c28500d11fce3f9890c9d370cd419b80489d2b159c61e4c3b8db230ea746c52d0a56245a363c2450d8d31863798c60921327a4007800d0022245a32cc0230042196237bc05512121bda745c561017e399c73fc8c70a7539a605389b8917727740078011001a22ea733c1950baa1902719c2eb05de05fc0754e01890a3a342404dd78146034a6e5c72314f135ee3c28c7a9a0329dc3c18a6498f71e0c5804c0788ea308a5e4c2db014626d25dcc2b7100d001e0038e8a9717001c7344b73800e2f225b8c0071d292dbe0038dd696d7001c6bd407d800e01f203dc00700f500de003803680ff001c03f4039800e00e201dc007007517ae00385ea8e1b001c3864717800e1c5a37ec0070df926d60038d008bc3001c2f0498d800e2e2a4c2c00716e501a6003806892f3001c5b74707800e1c1a4bac00716e1174605e8197005203e42e88801008925a645a8f0111b61eec4abc77b11ad2536751892c9123130c253427d84fa0b12325c6e90ca9179e13a825a8537054c098417189b205c206cc2d905ba0cd40f5405f86f61e92013c427083e2daa012c0d901e5002e05e88908013039c176400792f2002c00480071dd20094013829b12ae002c00480070aee15844a6892d0656017a012c02700160024003891f004a3b0c75e8984804b00942af8ed8804b157c733800b0012001c2f3851d136a25a43258025130925c67198b968c97157c0058009000e26d43258984804b157c4ab89710ada2534195802492cb05e4075495b82f204c245ec68f1cfd1a2e345878c804f009c4bc4891884a2ecc6e5402986ee07441684027801600240038957004e00a41948ee8805300a478640618566073410d402b839e2ee2014c52500160024003802700522244015895b12ae002c00480070eea1dec4c2898d063e0cac28e88bd117625947668ea480bb0d944a0402b92ae0184003805d1c0204c40058009112200ac4ba889d0cfe009c01489571d3622f4603887f17b62ed4490878d130a0cac28e88bb12ca02f4779853b121616fc63d4e9b800e002c004802712ae0c7c7744c0780160024003889d004e00a4015897512ae073c603832b0a3a22ec4b280bd05a20d8c1ae4e0192ae002404080e71e05301e0058009000e3ba24d8c0e705e526061c180b905a1258610582a51dc9009e7618027130925762e98ce4804f009c0058009000e3ad24a7c0d7180d18be0cb80f2804f002c00480071dda009c14dcebd12e1009e0048007001618bc45e802b12ea0a6c4b2895d0c663ae44c68027129a017c01285a112d2258421287bb12160dec2e98d03119224dc76d8980804f3ae44c68009000e002c31788bd053625944ae80291dc23a92012c05d004e0094756429b8536263428e8e9a8537002c0038009129e0a6c45d862f117a25743e28ea512e21e5c1bd89b11db2165c4b08e011df22602700c19712762394769494f8016001c0048ec48c971f4c76c429b80ba009c0128599021e042c73381750c963b643e981a880bf017c4ab40298016002400380291d61017e2c88e0080530024003800b05ea3b0c4c2862f117a3b2c4ae8305060e253c4a688b51e1e255c02e8027004a0f6401482e9020a3c24085402980be0094014823104661ab414d4f0f92ae0bb40718f0d8f0225a2765cec31d953c2e2e985389e13167c0d44ec18e86188c3dc429b85360b1275dc7670f710c8e19180e317d101861e880609d3b0a8c105402b8056002c0038009116a3b0c4c287bb00c31dec4c6402b9d763b0c4c2898100560ea474e402b9d8626143a7802b0052) (ReplayFast.packedGroup 6 0x16fc431421f9062218407b894f043d02561bd809385ee0b2a02bcc43143233b402b405b8822147421f40598d463a0a02bcc93012a116c02d8057082210fa02bc093188628643dd8099141227a45088ccf140a3da450a850b012a016402b807900b610d428e851f0a4627f425388870ad23ad41d28017199e281403b807500f2016c28e851f0a8a15244fe8a01094e2eb43d682dd0bee3ad450e8e0d1c5627b24f4ca1513d2326450e40938126226a4f4c6db0111025e2fd85c30c7d02565068c490132282404a8663012e024e02c805b0126330c38d49e18b220cdc3ca498f807e0c441114095812a31524c2cccf140a01dc03a80790bee218e7a38a008fd3105c25340938132282436b870101251c2e1e882ea812b025450a809914121a7c44d430381c60c7417740978132282436b870b012502562a78677013228246678a0500ee01d402c80790a16310c50c86a70a3a278450689f90fd22254489898f1c1a025404b830313e20ae467487610dae1c8439189850cd228440dc86ce860728340fc82e106061b5c0448f58860701e403b80751c1a27e404c8a0900b226143348013037e0c0c4ee833d194d0c0e01f8863190d025e2a789e100f201dc03a8e0d012a333c50285730a16379c181803f10661fdc4578467012e0ae43b086710441263e28e8a0d13c2026450480770f0627a45bd831f193a25140ef820b1d720bac64083a905b20d8c6858db913e11fa66218a190a3a02645048a0d0d4e1fa44c7878316f70bd44f080991412153c03b89e91bce3274188894513e2077c1058eb91902342c16c498f8cee310c50c809914121a9c2a7851d0fd222b44308831199e28144fc8573141a27842858c6313d2379c18f8c9d007e374c210841b128a06fc0ef8223043e3ae415a81f301ae315c07a4945936a3c640098eb88fd320c44fc8a0d0a9e1e0c181c9e100f201dc03a8e0d199e28142b98de7017a305c0cb809793e21f1c663409585f23d6a049ca1d0113024c4fe87e9012627f46358088812731344fc8ccf140a0264504809314323cf404483311ac227d42b985d318a624dc46489448127022479e8c4d13f2333c50285d30aea314c49b88c917ae025c5bd82f50132282404a809305b607944f083170606277478d89e8928b02645048f630a76077c62c4097999e28142ba878d0ee6288466587cb1429022644d8c53127a1fec49d88e5126221b449b88c91eee333c50289f11e7a0b1c62689f90ba61e5c04c8a0900ee01d402c805700f202240ef809713d20c7c7b189fd0ac214ec05582d9074a0d147a38a010bee399c32085ad032e063c04e80c11b3e047a04bc09914123cf46268ccf140a27e42e98f7718a624dc464893b11ca24f43fd808903be1e147b189fc8113025c4f089f113f2333c502898f011225147bc83631ef60b6c19b89dd0aee065c4a4853b0a72191c32083ed055a0acc05d84b30fda05c27bdc9f9013228246678a0500ae02ac16a80a30a7603442b98e3713e93de64fc8ccf140a0b5c16e8337015627742bb853a9eef333c5028f3d189a27e42e9879b113624ec472893711920bd44f880991412333c502807700ea01e404b89e106220bf44ee8de70ac214ec0558e3705b627d40ef877d14423d1c50087c30bee321450a4f3d80f201dc03a8e0d189a27e46678a050ba6310c50c8f771b8a27747bc8f3d065632ca7bcc59118a93dde62689f9199e28142e98f75919224dc3cd4f73837e199a7b8cf3f083637fa7a1c3711d653b9605e82fb05993b2e1b5897c995323246e24ca780ae035404a809300ea3cf47ba8104989b283428e8c4c92bb1a9c45e409781322824353809701262572648c0cd18f30ccc16d4c4786f632a24aec1e5188d24ce1b8879c917b1664325c33f0f29026603b807500f23244510864b13ba226c63c87c3142a02646538e0d126624dc45e89331272331449b88ef113602646488a210f7628743e18a1512ba193c02c805b0e3e31e432589dd199e281404b809300ee0cfc3ca86770d5e27d4506850b0caa34143ad81bf14221c841188f431ee124ce03c807700ea192c4ee889b0132329c7068c9114421f1c7b989f081333244510889b0f7628743e18a1512ba31e432589dd199e28144fc8f77066e1e5404c89e10d5e27d47748a0c8133226c6488a210f7628746678a0513f2174c63c8ee511363ddc6488a210f7628746678a0513f2174c63c89331136324451087c713e21f0c50a82b90f7628744ae864b13ba0cdc3ca8677012a024c086864f00b2016c38f8c79199e281404c807918ca344c4fa8721141a1c8c3298a11083211f42ac8eca9eef3244510889b0f7628746678a0513f2174c3e18a1512ba1f1c4f88c790c96277403b807500f2383479e805f067e24dc45ec8bd13c1257644d864b13ba333c502855f0b3216844fc895d13e931e644d8c9114421eec50e86e918f13dd62c880ec935326a41654f738f761f0c50e8b6714293dc66f886ce9edf06e40f5488987221eb21c3c889070d3db612c86ce9ed7333c50285750ad627e428e89fc9e9f2ea429c4cc9840a0baa325ca0d1922288432587bb1891192e3258b75127228346488a21143a1dd450c87c3142a1ba4629c79b199e281403b807500f2174c2e18f4f13f1192e3258a15192228843e1889a93cb105422c464b999e283433c8cc9143a)))) (q (q (ReplayFast.packedGroup 6 0x2ce456d8697062628e42c180d7058e1de465b828707ae1efc59e8fb714b20c5c01f8faf199a02ac490892717861fdc3e68ac5057228441108201037e06c442c82dd10a20d8c72281d49f6f0c6c6404fb599321e7a7d9c9b501a2018c0f54fb1978634ba7d7c317007e1e345ec80f499731dd43bb8b008b17077c16d43139f5a3eac18e87750eee2c046da830301c60ea41eb83c907b227c4313851d15de149c01c8205036e296416d82d7015603241b18313009a040c60643138eea2b1418987771602149458886271972162c2ae810d08a6061c56d85790d3a0fb45eacbd50f1932e63ba8ac506261ddc5808b1f035215d42df810d0a76163c5d48adb124232e27d6c7750eee14a45804fab8eea1dcc59f4fa987a21ee27d3cb2b1f4b1e0457f4fa381920b621ccc5c90b610e5e1cc839700d13e8636a827914093e7e295852d116915ae2ba856b0d0f1a1c5774bdd87d62f741654f9d86560ca40244d45872635127cdc6af0b2e0ca43ca4f998eea1de45494f9786c60d945f38aac9b5316fc2128da91b953e560ed86669f272f0c4414f918572390a7c7c1d905ad3e360ef86689f1309540074d739602151e3bd8b0a873b081435c439b8a8e0e6c1ce8d728a8f0b747c4854716e61eb27c5c35f02f604c27c4c0cf05b93e1e3d68f85872a0e4c0344f83891a201a6b9c06916e635ca7c0c4c70e3d3dfe582872316013df662d86e117011a1e28e8775160119ee33d8a570d0e2caa33dc67b0d26296274dcb250b7e2c5a02bc0571d35243602b890c9d63015c7584ea380ae3a8a003c057000d2e2e02b8b8a96e7015c5b94b7180ae2dc25b5c05716d5003e02b800e801b015c006401180ae00426bfc0571afd341e02b8d068bd7015c2f5470d80ae1c3238bc0570e2d1bf602b86fc8bc3015c2f0498d80ae2632024c0570091012e02b804a80d3015c034497980ae25e2383c0570e0d25d602b8974870b09bc1c2429b86be0d6c0bd829a9ef70ac4147875e9ef3055c7484f778eea2cf27b5c15102613da61938db4815f0c1c0574e0780ae004470348db80ae236c314862700193d8e3708c3291b7015c3148627001e35fc46d4f5f80ae17ac38d44cf80ae07947418667099e2432074c52901d13a9602b8ea49eb70a040af83a49eb33c147924f478ba633aa7a2c18f0c063812704c0570022382237fc3d306b60a843dc45e983061bfa223c44709fe119a2f2c0570bca17a40344f3d8da61b34150825a9e470a7c12d441389de104c25344a1802e128412e4f1b81ca0bca76bc01501d53b1e36d8a789d5f049c1af4ea986d63bd273dc5b10b5605b476b4e778ac63392736c78114dd3906662875c9be337345404de78efe2992439c2071849205e21285731b5232123f5c68d1e210dd62e98ceb127224045c28b83126221b4662893711de24ec3708f110dc619543ad875d083e06cc1328503051235e45af886910e61fac5c88495023a02d470c83750c76205a6e8c28106b537363bd8a769b9715842fb863e9b872ab46d8c7831505367e55581cf149135de17b8305148d35be0bf83da99db2ac43748aaa999f02f47a14ccb94d229945128a67198f0bfc1d58e0e998719f433c8ade996f015c0068b8a99672bbc653ca77163e2b147708a38993b29ec6e58a76993334ec57585c91619324e27384c10a31323e2bb8ea89903081c175462f817a0c1c3174c7786520d840dd820a98df015c0078011001a242a635c481090613242214c63837e2f4262bc1cf1b9d250657f8abd160a29441bd86e9060a250262ac047046d314e1528098989b2a147708a2698933b84518409980ae0262621cd3b0f350b3e18582ce9247147479147498b02248a3a3c057029e01a22f8c747010a1d222f7c5ef00ca17c25f1c0911c812eb63468e7a973b0c147574b7b8dd234625b7c68d1ebd0b3e34a82ce804f00840134199811a0662510c9771b85248e18a892280bb0c1402e4a1d860a36c250cc5731b99250e33f8942942b13e46b74a118d3a35da37ac67f0de905c60488170941b0c847634a09881239da502c29d1be127f62778f448bcf06e42f349f9814a39b24fac7c3167127c602b800f001a004445a49ed99ca2a1a4eec305132d259602b800f001a004448e489b814a259243cc8791b0510d602b8be28133003c5b7407596a61df458440578132282402b89f500ea1a9444d408983d219a203acc931886286403a8c7680f320dc46740759966022436b89fd13f201d44ee889b00ae27d404c8a0900ef0cac71b407593da01e403b8075086a38346678ee1140927b64f88c43143227b43e38a210132282402b89f505ea358465b49ed80f201dc03a84351c1a0264504805713ea310c50c8b9d13f21a944f88ccf140a27b419e89dd0aee02f45068a1d0112174c36b86650cc606fc20c8dd1190d28366218c8f143127b64f88c4314320264504805713da27d24fec05713ea02645f78a08886b0264504805713ea10d44f8889b066227b66b08c6b13f927a60728eb8930b174c68144359966015c4fa8099141210d42af8f6b14320c7c4a9494f85b20bac1b1888787520faa21ac89b0132282402b89f5199e28145ce86a5063e27e46b08e3713fa27740cb8863086a23844648c6f013228246678a050112174c36b8f2d1a05218e00981df136910d66678a0500ee01d403c89850c82) (ReplayFast.packedGroup 6 0x5163ba87771602135414483d707a205145de831304c5101636d831585723462131c51d0c2e0ea43ba8a3912ee270c5058ac5155a27c457783150afa1704292855d080a2c442c381af15b6098c345c7bf1679175e0ab81a484c715f418a836b0b923bd449b8931127a23243fe87fb1e7e3bcc29c834b07d602ec058841b04c62db22e0c7750a3a2bbc2298adb0f7e2cf41b5852516221f2477a8b39126e1a5c66944d585120f441d48145177a0c4c3ba877714722c045628b1f155a0c547078bbd158a2c7c51c83150f7a2ce45ea8a59176e0814202c5270a5222d218bc011001a003c4964289828a0bb418d82f505e62ef418982890eea1ddc51c8b01158a296430b851d0f7e2bbc59e857d0f921ee459c872118a61a6415c82010f1a2cdc49386db1c810a260a282ed06360bd417981f1177a0c4c3ba8777051217d451c8b01158a296458f86270c4202645888287053a065c2c087750ef21ddc2028b3d04320c5c1ad4405832e16044e189770f7a3b1459c8aad17aa1a6415c83af0f1a1d244938929125617143fb88e50ff6086c3228c4f1af10a260a282ed06360bd41798bbd06261dd43c48a39158a2c7c0d882888433170c2c081971416270c556836b129e220c1d783ad126e24ec49e883117ae23943fd878d0c820fcc2fc8219102a03dc07c882b0577026c01742898f721f9439f8c52836316040cb8a59138625dc3de87b916721c841528bd50d320ae4105878d0376249c4958ec5198a1fec556875d1d020fcc1d783ad1eaa069e1b48d78828b0c4c16387750f12035c65c80e5147225dc50581b1163e16045088289068a069c5628315032e0aec18d8a590aae3ea4390885116721f9434c82b90f2e1e347228929112a2384489883507e61d7407981451ea63d541c3431786c60e445ec8b3c8577039417582bb0c4e188465b829d06c23dac73c42bb85d63ea44288c53054a1f941008ec507220b5c0dc8d5d0415069e072831916d20e2417581a706b634c4201829d04e600dc5c5825d1afe0802144c775155a28440d88b1f1416270c4bb8313147232e4072840505ea1e2c18a831705d62b1452c87c11f6e2cf45c584d50c4e080459b87cb16721b6c3dc872110b2149449c89311622331448085c30eba1b0c6c98289047e17f415d44058eea170456287cb0eea0c4c0d88a110b822b1418c87c1167a0bac51c8b1f0b0232e459c868b080a1e345ab869917fa2962202caad141625dc072892112522f0c43888e50bae22cc42c85f50c4e188465b8b110412170c69785ab006e32d431f86ef09ae101424b48598f72314c1008525166e34e4588468b8eea2ce418981b10b822b1418c87c1167a28e458f858119720d8c3458a590d321e344908bc311063332345c775167228441898a3903622c7c2c08cb901ca3edc5c5862704022cdc69e893717ae1e3433b84cf16ad17063ba8aad14220c4c51c81b1163e16044e189771972039406b878907c6065c34583af075a381459c85c11622349439087e51c8a216444a88e112260fcc1b1836706d235e4323875f0b7a391a2e0c77503622c7c1898a390b02065c65c80e514222ab434583af075a381459c89c312ee035c722889511c221641f9836706d235e432286470bf2170451048598eea2ce45088cb901ca0ae442c4e4596722f5c7c9878d06361a6452c4e05832e1dd42c088511a4a2c4455687b90bea1ef459e836b17b3220c2e18e048d171dd45568a1103622c7c1898a39197203943458cb71f6e29645ea8b3910a23494588894f0f7a2cf2345ca110eea06c458f8313147232e407280d70c4e391459c8bd514b20c6c3454bd58b021a645ea8f908d172ce40cb85811f2622541f68f9106c6296416c82d703ca02ac59580f317b21a2a7c9cb3910622f5c079878d01562d5c34c82db03ca2962722c8510f7128463ba81b1163e0c4c51c8cb901ae0ea41e883d707920b941748aad158a0c5450887bd1c1f2cf44a78ccd8a4a2c42508cb1f158a065c18a85811672284416c82d7015603cc4188835112a24a47c8878d14b207945ab4a1196722b1418a836304fa0fb444a883117ae03dc3c6803d0cee1a6411a8a58929f0dac7078f93112506c63e481b090a31d0439f8b8a8a6f1b5c33241b19972154c3ba8b3919720c4c51c80e50f1206c429b84530a221474293807f10a20b944da886303b21acc024848290a31dd430b84530a3a2bbc2be8525162214443df82010f9a2cf459b8ac50b920c5465a8ce3126e10645eb847b0cee1e3229bc775167232e430b8cb707ae1efc7db8b3d14b21a643e68ac505721ee43908745166e1b6c29b86b19a2a1d72348ccb707ae314c3dc45378f3a3c941b186ff155906c63ba8b39062628e465c87770f122b6c025869703622cac3588537196e0f5c3df8fb7167a29643748317199a248447686910d0d14de3ba8b3901ca214429b885994b20c6c17582050a4e00da428c0850eea2ce41e482e505d209ec29b8a5884f708d4119827b058906c6189877515b62ce465c81b10a6e296418d81e50a3a3c6229bc69706261dd451c858301ae0c5c29b83c905ca0ba456282b91f5e3334055892b0ff6253a29bc03f062e1a5c2c186170eea1efc59e8faf199a24844938929178622bc41a80f7030e080459b8cb50b7a14743268aef09fa14dc6e942018e861ee20d8c64f0eea)) (q (ReplayFast.packedGroup 6 0x2ab456289f106e2368c4498bc310de34f45b2834b166e1b5c11c87430d9d085e01e81450eea29dc07a8a59061a1ddc5808fab0f822b143de8b390d32085c1d483d1155a0d946d18895056b21ec5eb82cd0f1a14cc5c542178eea12247d587c1158a03d452c87bd16720ae434c803d0b7a051453b830d0f7e1ee458f87210ad61e34493892b198a1fec740875d0c7a1b5c63883f2807b1dd401e8b110eee1494580403d8eea085c58f8fab0d161dd410b8b1f028a29dc7d5803d12422f0c61b87cd158900f63ba8217163e051453b80f514b20c343bb8b011f560ad459c86990f1a157c1b68a3901c61f34562837b186e0ae449b893d10c221ec3fd82cd07d60fcc05583a9030e0bcc08381f1007a08821b6ca7714b20c343c6857d17150ad63e48faa842f05143ba8a7701ea29641868fab0ad60ad42fe85f90916085c562836d12421e3434c8bc486db1dd47d582b50bfa17e42458217158a0f243bb8b01028a29dc6db8a3917522da434342178eea3eac2448777160215ac0a28a7701ea29641868a0b138625dc1bd8c37126e24f4464887b17ae1fec50e82cb0f1a070410b83f31292065451c851d06da2bbc1438e1c89171dd42448fab167a1f04562856b028a29dc07a8a59061a1ef459c86990f1a24ac3fd848b0f723ea41d48da31559122e186877516721a643c6892117b6287449587fb124e1fdc6628ba90572270c4bb87770e423a0431d83f307e20de46bc829104360b2429d8686856b1dd42b5814514ee03d452c830d1f560ad451c848b0f1a1a6459c87bd167a2eec46f8641032e1f2c562448b924224a45dd88e5167a15e432042b5856a1dd43bb8b01091215ac0a28a7701ea29641868a0b138625dc7d5851d15de0db43c6892112522ea45ed88711776239429d8dfb0a7216b42d58b3d0c8218fc09d84b30222059420487c1158a3e5c50e8dff100a20e408f436d81c6296433b86990d3a19ec59c8adb0b1e157422884530a5222d44f885c107b206dc3dc87650cc90ad624481450eea29dc07a8a59061a1ddc5808fab07ae0ad446a8bd70a3a2bbc2ba878d0d322ce43a087b8856b0f5c1438a0b138625dc2d685ab0222122c5568e1902361ee43a28741166e2ce42488c2f091a28841b681cb1b660ad436f887b1081122e1eb8edd1f5112260a2877514ee03d452c830d0eee2c047d585f50c2e18a43138621163e27c4588828707ae284459e85c31776224c46f892117b228e40718db7158a0dec61b8937126221ec4368a1d059a0b2c2d685ab013a04ec0e0811109122ab45b683608913282c4e189771bb6122c24784891bfd122e50589c312ee2054510848b0fdd2f662c086410f1a065c34c8ac5178b1f2c59c4bbb978621c43cf8cab176f16b41b18aad02222f9a508cfab0f8228425b4c5bf1b8928463ba8fab0eee2c043108b110c2e2c7c5088775028a29dc7d587771602189c31489f1158a03d452c87bd1672185c58f8699050e188458885f516d22e2e28e8aee96db0a741794b69861a1dd42ba878d124224a45d48bdb10e2239429c8a1d1bb216b42d586410c7e12bc0b284d714412d5e28e8b00942316fc34340f58eea1ddc07a868693630dc469e478b87ae0f640084579832e1f04562430f840e0bc207ac1450eea29dc07a830f06123eac3ba877716022b1451c83c91ed103d67d587750eee2c042bc80d701c6039c51c857d13621e2c59e8a11163e3b8456283c906421f2c07a8b3894231dd47d58777160215e40718a390afa1e2c59e80bd0f9a2b141bd82cd10fe2ed47798ccc81eb02f42be87750ba614ec6e788cf175223240df8837124224dc07a878d196a00f433b8b370f7208cc1008c52936302f430b86270c422c7c4f88b11040e16fc29d8dcf119e06fc41b862f01ea2b1401e832110b30af4118478b8eea1ddc58080e31472035c3ba8fab0f822b142be877716021efc58f862f105e2ea46e285bf199915e63bb8775160214a43ba885915b615e47d5878b116a08145dd82f305de2b141d483d1064e2ab451c8365017a0b3443b887f0ffa2ed41a5853d047210940de81db165521663bb877516023eac3c58fad116a08145dd85c105e60bbc56283d107ae0c9c556800f14720d9431384530afa02f4166855d0a4a21fc2c38b11176a369458f485187ae081c78d478b8eee1dd42938b008ef316fc64747738db63b6a3a4c0bd153e39c456646978afa15e451645c187b226c226ac37b07d90f1e20c8f728627039c1e382f285130f041ae41458eea1dcc0a28b3e84c7003400888d6843313e40c182a7001d06460c88df883ab0f1c21a8319078a32dc17741b18a52149c46b41458eea051465c80e7177a2b140a283d91972039c176831b05ea0bcc0f8862901020c4c1638775043206c459e87b90e42147451c8977141629641058b3915de1a6415c81af0afa1e344908927178633143fb8f411c5e1d7410d86ef0dd20754429880883630f6407382ed06360bd417986290f7e28e40d88b1e843305141ec8cb901ce0bb418d877514b21dd43e482190ad62c7a10cc77504c6086458f4263828a0f6465c86290f7a039c176831b05ea0bcc04087751f521d943b3820b167a34c40db81bb06c619941b0851d0cf604ac5e28fb484330c4c3ba8a390eea32e42928b11028a0f6465c87bd01ce0bb417a8775167a1dd43bc87770431) (q (ReplayFast.packedGroup 6 0x212622488489f8b2d1c36d8b4c820f147c3db81069f872b9c7e0c78115dd3efe55e8fbd8f022b127ddc08319ea38727dcc365069937e653d8a7714d629cc53c8ef914d90d0e3bd8ac4820f01d4083852b0a5a3e4c03d83da825f02141ed410787c2197c03a83d90a5614b401c8035006e367c17785bb1bf204bc0328151029a10fc71a82dd08ea1aa4083834287c3147c1f04fb58efe24227cbc77d062d367e67a840f00fd2e766cf8a6687ef0dec5ce43e187ee0f8403a8f969f5f003400c4f979f2e255e29589569f5b15cc57e49578a5a255c7cf4fab806e3ae234ec00d0d393e5e1d18e1d1db70f44722cf99121214944d1c785062d0fde76d83e18746387403a8f9707c20e8c70e8f99134639121f0c3e107ba14ac296803700720fda7ccc52b0a5a01fa4d1c011001a268c22143f787ee0bba7cbc0751f2537e60508df89f2714ac296807c9c9f2ccc5a28e4f16953e3e4e0879c9f0f1dec5778a5916562b6c53b8b1f059e28e27bbc06500ce0e927b9cac306f629d203ac51f00e9391e3c08b089c5f0ae45614e0f9382391c599407580ea005c7078e2f0cbe3b7478d800f0256060c2dd8cf5093e096421f86cf0d421d3278dc2a31e1f094c0de4edd87a60f540074e2f9c1e01d41d18e2f0306003c76dc3d3079a39b2723cb450db22d2a717c5bb0256149400783d31a49383e03a8e2f08da11d4723865f0d4a383c67a8eaf001e060c757800f02fe15743c64eaf854e0a7c3674e47802e110c1d18e1d00ca391c740c5251a4939b66b28b7e9c8f004c0978e458f6e16ea720c7fb1f2138be00b8441087e197c2618e0f9c1e38760c1817b0b75383e0078435053e06f2703c3d907ae003a702c51d1a4937fe0ee80689bf3053c0974dc1807a2f5e5eb8b3a80eb147c03a4bd99cda29da03ac01717b2197c03a84991b3b38d46c2c5250f1935b652c8aad158a368c53b4bd5821604340aa80d48fb72c7c5568ac514ee356451c478d807a1d9e6ce8b0688e72ac45648a7b164637bc51e42e38f062cf212fcaf314f6311451e407597b2197c03a8083002e004c12f847305c638d2239c07504be1d9c6b68083002e004c2dd812f00ca05440a6843f08ea11cc32687ad0fb51d9e041807504be2f6400b80130d4210fc171c065025e1d9a12fcbd90cbe01d40428083002e004c1d484190c461e34097852500ca018c0a78151029a1eb471a843f05ba11d423c846d08e61aa4350864d09f61d0c12f81bd041a0ba417183c9021a37045a78b4b164e29845668a411b0a2f526e0cb5516da367601e878116752f6603a8083002e004c22183a300ca04bc3c6876692432f64576478d8c4616ea3b3cd6d0b7501d628f80748c3f1dec595407580ea005c30f86ab0d3e110230fc0750f1a36743b3861f1afd1d9e03a878d0d4214943b389209b3b1a84311873f0a4a24823c6c075002e0e8c2928d7f0c461cfc3c64d7f8e8215e203ac51f00e935ee19a8f8e8fc70cd416b4777967a18063c18a9a86ab1dec58f8601160101d61aa877700ea1a943f18d6d8c3e34963a08ccd87162c2a638cb050f022ce2308cb090be31e0459e45e99ada28ea1c5c781167d01d61aa8777002e0ea422183a30882132475a847508f211b435785f118e2187c308838b00ea1f4c44487ad06c617a43a0c77b1a1d17a62208b4d14c62cd42f48a81173a2b3a1c5c7971a220f043f043558a3e1ddc20c83550c3e13c43088eb5071633321aac77708320d5429287e308ea11b42398c7109461d04666cccd19a72d4c3bd8b3c999b2d545b687811a1d32e63bd8b3898e33ad42f884fa8fc714943bb8017087e24842618eb50be11d0632683f90e810e2e3d6838b0fc52f662e98b1c97af1dec5a84777810a005c1e8862312521ddc352865f0d4e083428f81bd087e0d6426185ba978b2f145eb8a2f0ada2baa5ebc5610ace28d25e2cafd15ce15dc5184bbb8ff623d25b6cafd15ce2c147878b02942335ec545878115250d561aa84991f0d0d562dd83550f5924ae5438a97152a2a4c6828a8e92530f44292888e924f3ddc5a74921802e10fc26184c908ae13ea45acb650f362aec2e98ac0911f00f454c8785160d210601e8a7c8eef188c00b87b50eee1e3628f84430882132423684fa8eef147c1d147418932005c28f84430d4a3e1c3ee469d807a381a34ccea51d5d1a2e0bf817906c11a1e59e85c9162119ee0878d5f009918f63508bee831b0634320816f01ed188630c861504c7003c13145e98dae2cd41d184430d9a13245a384830db237022bcc03d16a115ae03483971f4514ce0db8664891f076c5c4448b998a22bc3ad8f2b08c50b7e0f082de808306540cb80408913223c1df436d822e367201ec03d1f310c36314862701310ad61ec861d0f71085e36d85b6828b32c436c8e7c828705f41b085e904ee097207ac5c9186d00f601e87751f561ddc5808217167a03d459c8ccd0b861f2458f40f58eea085c59e803d0eee2c047d580f5158a1f3458f85c3199903d63ba8fab028a29dc07a8a59061a085c59e836d0e9e00f42448a0b12ee1ddc580878907c60dec15c82b5112a24dc1f583f31a7a2d941c0816702862cdc25e82010fda1ee442387450fca27c431980e703360bb40778342856b05143ba8a77042e2cf41bd80f514b21a6401e830d0eee0ad4580436d87520f441eb83c907b2) (ReplayFast.packedGroup 6 0x21245d5c7bb1a492db63c08b0a9093361428f865f1c6a01944ee80fd00ea3a0428f852d01aa1a94353869f0a4a106433b87c519ba369c3c787910f8e06a433d86111092367c5b648499b4e21245d590129b3f1a7c3c08d9e9f1f1b6c5c08d3c9b3f2bbc81d8b389ae335c43a54c1da0723e7a4a6cfe514c1242e5b68b08911f408c57945b386f634f22a5cb41158e3c7452d446d84b20d8207ec51f13ba01d448584cd0a9630746118ea50cbe11b4352835d05ba0b5c6ce812d0b66034407e831d0aba223a485c9dd00ea367c2968889083219dc4a68443088201946c286ab0d5e40dc7c7852512153e3e75a902906c60e2470781070ca62dd4476893912223e3c5308b3d16962d1456687231a2540a61ad81b9203d33d62e98af0820f383c5958b33165e295c5618b2d12421c8c15c810720513376095862519e9242e48f889f0032242c473892d0dd2158466e8f0aa08331b45ae8c5aa07f1dfc545494d93ba01d46cf8d850d3e1a9481b8889083214944a68da70c222db43c0903d96722bbc59b903b9fde338a4a6c52d1d6a253281cc781125940de3e28e809f8b2d1c7e290358e460c52787cf0f001d367e26183a31d4a197c1ad835d086604b43a38251049a367a819c0e31cd940c62c28d24a05f2a543c18b3693bb3a044ee87bb1b0940b65958a59158a360c53b502b96ba194a810c7831521393e3c08afc93bb147c4ee4cbf958a0eac5494ba58f022af25cec7811609277603a8d85083219dc65f844308820e8c35586af0a4a1f1c3e28ba5204227745558b9d15522a8c7278aa493bb27745768af71e222bca4eec9dd20562ccc5308b0914fe073c727502ba03624dc4648d0315fe3c4458249dd93ba2c8a810c0670a5a40840f581b71ce62842727c56119e12e963e2900d1c9e2e945768af715de2bcc7d6ca4f157629b4374805c974b408c4ee85d3166629845668a7f039e2e946c149dd964e2c7452a8a7313ba2b02727c7c5201a019c2969021037e07ac0dc86d31c9e2bb457b8aeb1576195c1b58b5d1f99393e7078fef20463eb42e98a61159a2d1472782b90e4623b4814c9110eb93eb65938b1d14aa2b044e6836b05722dea65fcd850f8e19dc20c8d850f8a1a7c352865f1c6a14942969021205232fa231cda715422ad45548aad15462ac42318aa4997f369c65f85391f85369e6d38ad31f5a2b9a65fc8cb119222bc49b901b197d40a66c285250f8a3fdc3c090279fde2bba7fbcff7161140963c18a8ea0472d2c2e98b229fdf3fbc59e502180ca407c3e38f76a03f0b7416b833701a140763e58acaa0371e7c1f08a67186e2a7a65fcb3d16122d2c5938cbf15c540661f08ffb14cd405e3cf879b19fe1b6c5588bcb159140566da8944a0272d145908f0b15e1404604c8cb705e1403e36d875c814b029401b4ec79d8e29ea806cab51552174c551500b955a0ec4562500986360b5a803c781154940163c28b00a0070bcc04c8ff9007133d63dc8cf50b75400652a8b231e3a2b02134c76104d21d6a622ca2f149e36bc55d457195d629cc6228a348acb15945838af50ace28fa2b2c56515ce15c45174fff958a3c7452c4ffd86a20d34146824a88c7142c2248f0b1756118a7fac08101063fd27fdc37b153d3a364f882f30f063a327fcc20905e536666cc8a0295332cec3c18a989fef2bf42e98ae69fe33fc45444ff58e961ee2717ce2f14ad3fce04f80369fe30eac55d4fef8ba62c7a7f6c6cd05421b4a67ac4f319e93fae17982eb063a39a27f4c2ed05d600dc1048cb69fcf2c9451f857715e93f960e78a7e9fc70f043cf8ceb19fd3f8655a8b27159a29fc6ac8a409997332c53947358e6a1cac3928b368e6b2ce439a8b409fbf0cc416c4fdd96121e1454d4d518c461d0c6a84fdb9d5e094436786d309461d327ecca950db62a5a7ebc6db180f1c8c2db454b8a96301a426c3e110993f56782879e9fa72ca457c8a81159e323c5214fd195a62bf45818b011df22c1203ac52b00e93f3e68e8af89f7729ec65a8a789b3b05740af82dc80eb147c03a435986360b6a03ac3590cbe367403a45658afa15945184d9d899a367276dca5f169229f410b8aca92530c7416d484d995621341a543e186e20dac53443c195562f2c56143598a3e0d62083ce0f020d0d6603a852b1839041e4768bc30f36393a03ac51f07c224a403a86a51b8101d603a8183020e0f84757892907961b3427c83c10d3901d6494810707c2197c03a852b06b2127c71a8dc0925301d41e8891d8a4a2842219cea505b90d662dd83590da501d628f807487831a7c3a64075820e0f0403a852b08661a942968eec913b14b403d4433879610cc21f43c180ea041c28f83a31c3a0f047cc83a30022110c219c0671e790f0615386cc820f01d41f0810707821eb41c9839500d210cc7e743c180ea0f840838f931f7619dc494869f0d4e14b476d8e6d1d3a0f042958f991f3e247448588d711a6006444e80370e6a1b6c5cc85b71c1935fe484878313e124a608389290a4a35fa7e7c5250a5a25324d8cab316862d3c5a489b114f9212656e8a5b166e2c0c4248a3a9f9b1e7c2e98af11a7a2bca7e5cb4716a62be45728b4d167e3be45944fc99d7a2ab2083c1071d013916131877b13e10f2e261840f087d041e083807507960f247dd8e449f8f31ec54541079f7601d40838f9307b9))))) (q (q (q (ReplayFast.packedGroup 6 0x2cac3748d850cee2c7c81385610f3624dc47788c90a7602ac7f48b371e2606fc508831f125225127f4d02715de2c0459e8b1f0ac22ce459586e9155a1e6c49b88c90a7602ac49e87fb14b23fa45498ecb20231f1c5624fe9863e1f1c4c882d90a5a14ac4cf8f7720b534a64778c9514b109e628f8d851d021f1413c43a39a523fa213cc5251422149472390771b0a3a043e3909b0d4a149435383a30cee1e045378ae715fa2af48438ee1146236143c7832b04f21d143da874305da037c80842799b0a0cac35386a5009a1ee413c83d707b2427e65b800d17a9426e28f909aa13b1e0c523509b9d0236141d190770f8e14943e29092a133003444f509787ae3852849d0931c8e1abc3c09095928229ba7d6caf31f5a2a8a849cfa51c8d42465a5872b16a5274604189d0a11f1cd43918b468747147c1d185250c210e8e29283a31421422e6c2879120521ee481b8eae9f5f003c7d743a39d0236141d186a70d4a41dc33b831f0f8e149484587c5210f2e74843908d8f022c0a843c7230db6421c5508a4d062a2ae2843c6db1a423be48438aa8a11740a481b86690a5a14ac844c1df1f55421619b859f0192068433d5083884a2b921d1c5250746361483ec7c51a493fa6527831515750e8e1d18e46933f0c7c7038bcd1ce63fa40db80df12890e8e803899f20ee36141d186af20fa2b645978aed165a3be458e507d9b0a0e8c357907721010e8e6c290771a4a267c707867707462cbc5968a570e460c543e38ac2874741dc6c28d25133e383c33b87c7074624dc4778655037e284418f82db05ae02ac1b19083210a421c83e8a5116062af47bf8314a10f295456089cd062942165788a4f15761c8c18a5083960a2bcc4978b22933f41dc6c2899f0d5e3e968408fa499d7003467550818f0241fe5828afd15a62b9c3748ee8933f401c83b877b1b0a267c59a8aed163a248457f856120420c7c3e3852d0a560f0444f8937119214ec05582db05b206dc0ee8f771ce61c7c6a88e06933f28446c290771a4a19dc18f87c70a5614b43c08b0514a2412455e892d0dd224dc18a88ef0e422f443dc81bf1c0e0b5c7bb899ea0fb174c2b09053126e23bc4648bd10a7631660df8c58a0f714e45f58c5ea0f31f0c69250779b0a41d63e18e8097e7109416c82d7015606fc5f95073836e00e2815d02b1e8d41c629d9047817e411a42bc8b910ae074a837c75d20db23ec487506b85621cbc5bd50699562292463e8a9e9adb0eac6b6439f949e29545228a4b0c5e288a140cb730f5a19a4140839ea0cf2c840cb8a3aa0cb07941ac506396462bcc5648a7b0c5e28f2097c083025d41861eb87b8a0bf2a3c5448a651b8a289a6a9c08301021d2a6a8c7431aa5115e65a8b3684f3021425182790daa1b3412d8703002e146c6a8852508ad09e62518278a0bb2dc4757505b8e86267e251899ea0b325e413b83a4a0af05dc0bf810ca0ab0f04829c79b0f3e33b4374836b1591414659c8b2b204e3d9a2ddc06509a216ea827caef1fde317a826c73d0df63abe7578fe38d9e179c334426b91da2f0c47e826a9da32b9c57e8f47161133ae0078011113d31b63908fa884d733ac6368c5b0dc23c4c01184b906c60524135835b100a08e445986c31da21b121d1cfe3201a24841d186e11e4a2aec7a38ac0a0970f4c5b5807ca0932c247fb8abd17962a9271cc72f0ea238e45af5047816e009a2c0c655004e194a2bec5810afa2baa822cc930a3213b43664309958a0c2453b48598406216224fc2590379055e0aa815705b107ae0f581b9093d0a7e14f835c98eb01d426945bb98ea16ea73ac0111ce9410e1b28fb907de0654090503b812202343234f4b8122022c4fd844908cd317e5568bcb1589127e34c849f0da51a6634c80688de71bcc7a58b5d18bd38260068e08937b001c3d641d58632114c22881d5137a3fa23efc3e30fbd3c861598f209edf09d47b74f4b884e1bcc32941a5832a191a0b9c8ed17863d2a0a6c173029a069279ec1cf1e251a5e228803a8b071a5c517858315a1178679e81e70bc234fa79ec2810e02077c003849f1e790c561b58314a073037401b50378cba1c0c4864b7997b62f0c4998b970dae2de20b4c16f02d203da814c65b00e9408e47e86c0a0272b8c56885d315ad3f961e783cd001d15ae44481e70bc10cbe197856a9ba33abc69b4cdd9ba207a20f9c1c103e62062221c35d06be0a7c12e40758a3e01d42668cdd0a56110a746cacb06f629f266ec65f0a3e01d42668cdd1b09367e01e8a9899eb2bac2858ad099bb14ac71a4c1d94f230dc56349dd90f60252479c03b006e1572475ca4f15e22bb455d814514d921264728c8280eb14ac03a42cf859e29fa2dccfcd1642405c69e888e88eb334c3bd8aad06e229da167cae315ee29845998b27059e2902220ca8f0ba62a221d1ccf51641097e3e18e6c820f041c569857b1461041e2b18567145903f653c8af1158e2c843178a3a80eb277403a851f0a5a21241d180fd1d6a3fb401c803700fe01ec74640fd8a4a34946c2851f1092110435786ab08f211d4221806700ca277407e8075083233743dd87c50a3e14b406a85250cee383c3c887c7074e041c0d4835b06ba194c08782390b7223ac4798bc50f7223ec5da872120262e1412f48498a3e3614296852513ba1a941e588491d6a3072424cd850a4a) (ReplayFast.packedGroup 6 0x13643af4fa5875e3ee262ec0bf18b93dee05f853a9d2f1bb474b44758f5e11d2348c0e70d2136a62b08da88ca315fc32849e9802627a2020c08d0081050e0c181429ebf1d3c84745d1860e17425f1c65917c530b60488c2c9bbb0c1c6ee4d078b42341a1fec31907f93c2e33c906a8083007402041438102050a33dce370cf53a2e2ea8e8a801715ec005462f8aee18ba6e5c5bf1b953b3e3a2904a9d4713447af4787807a1e1a171c3e305c5188630b8620894302142504e69895e3b3a3a0c7af0e8138762ab8e689123103c4484c55867231526b6c08d011e0fca6a5c7010cc934b6664820507ae09ea690c603199f063c3204bad8e5a2d7a4f5c7010cc6333c332492d8f52352c003484da00a2a4a13cc2791d0120ee36c8bac84f31eec13c4773817a1dca2cfc7c51cd90ff60f2900907fa08da2b8c5710d121a0c52e457195be1a14526456387d2079411b8233057a083a231c77b163d112655c8ef9158d09e6292827887d3077c751427984f20f963e38d2484f309e469243c78b3e3cea13cc7c504f10b8e41a82ff144909e630882e304f216942248aef204e2c7c5628b010ac2317c49d88e50ac62b6c83c8b39190a142c2ff86030c8e065c51c83c7066e118c50843c7963e2b14580856118be24ec4728647126e232449e87fb12621ff449c8cc520f610645568a0b138629dc6fd8663078e1b5c1f283e9109a410c7bd883a8ac711248138c5f127a1fec6928b0105c61f0c59c85711a5a158a2b8cac5155a32cc71b8077067e35b454944499a4a15c417182791422112418f8463899e14b429590891711112613c82e30ae21f0c6908da7125a25644f58aa9201a2a9454f8a6715422ac4224850b0d06118c20c84210cc61b5c02f8937127224ec4568cc511ca119c6328e1d0c8d24b672782e30ae234842e98da704f21e0455e8a6f0a5a14ac1e3892d17120c140ed8a509c3b33a470e4e3390ca246a70ec2b7008135460ef8b88999f0f2c2ddcfed0bce1b4a2b8c5711a4916e619b8e368ae3401c3e182e304f2284469683e11a4201dc296852b0b7215c48398e331f3a1e4c70084390cc241146a88459090515c65e286670cca106436b8ccf0f3a174c49b88c90ae116e613c85b9126e232478584190cce198c141871b098e13442dd8e1d1fe93c2e5e28f0b0ae13c763c08a309a5b0c7c71b90a299c335e432343c792e20f1c667cce12035318e0bb81aa98430cfc71b49219a5a2b9a171c52505c5247655687c51d790b8e83e82e2906b0bdc17d8a2a85c73a043e382e287832bb45368af3132e293a171d07507822cf457b82e3106a29fc18f8600906b2d2c5668b27156a20d4520832b0eed20d61b282f5032e37bc05e83ab059a2a6c5ed832911263c7453042e387822b3413c87950abe247452088350a4a0b8c8518a9a923b2cf42c88e46906b2ad453f8365164e2bdc6f780bd060e0ea41d582cd153621fc41a862f01ae0bb21e0cccf07820c7c48e43c1999e41d413c879518422cac1e085910b423e921e0c921078224f43fd893b11ca2c745618aab165e1e542af8a37032e331c3238a910a16414c56c4c2184f21e5483a8c6315d62aa458f8b2315821ba4792893711de33643c08c2098c709e43ca907518c616442d08fad0ba6420459c8b011cee2b6a7d6c2790f2a16447e14c63999e09e43ca855f20ea3eb42e98c63155a2ce456290511472065c49d893d11ca1fec3238cc70a162a4c56d9053991a428a631cfad0ba6333c13c87950abe41d4829893711de232429d80ab0a4a1e045828c6305b53eb6667907515462bbc55d8af306d61ba43ce893711de2f440df852d1369333e83a90ab210e3eb48588ccf146e2b0c58e8ee114e9333e85890752156421c7d682f5212a2aa46678b22a16342ac195891ca12b41d485590871f5a174c80d893711921e0c3c0905f0652149484a4ccf94e628d43748ccea10f0bd45568b39165629dc6598997067e29627d6caa315da2bac55d8a6d15e63eb45b38329067e24f47f89087145d42ae292907504f21e542af90ab16722bbc5959027163e2b1453b8ce51dc22b6c2d08a38a1571e0457f8ae715fa2af4537907f21563122857c31f1cd942b61928e6ca15716843ca50a9963e429e3bd8b28a14b2b3c8458a80a14714b42958e3320e626d2850c0a1029e034284dc67f1e25422e7708a4284f3361413c87bb1d01421e3fd8d58a0ef073c5ee505b95fe29bc55e8a51028a2c0a808ca75148a344c534447388e62bca7d5c6a720520c7c296852b1f56077c431858b0cd203245b94fe98fa22c8a7b8c77f151d158e3c28a9284f3147c13c8aad1b0a3a047f48a7720b61a9c6d0852514b22c0480887c515de158c59e83711416270c4bb8b1f204e32ac4668937016e02fc464887b1ee2340a808c3052021416e7408d850f8a09e45958fe914ee3a0459e8aad20ee2ce46c29027195624dc43d90870d5e2b6c292905b1601421e3e3902c9fd33a046c287c504f236147f486a714b236847408b3d20ee2ce433b8b1f204e142c8438b370db632d449c8cc519d24042843cd8504f23fa46d0907716722c7c2858b3d204e3a04814867721161c8466f86d70cd2077c7cf4fe99b0a3a0413c907716722cac2928b011fd21abc56d87c520b72bbc59e90271ced3fa67408d850f8a09e45778e810a4a2c0459e90771672)) (q (ReplayFast.packedGroup 6 0x12546da4f47840e08d2768d04f16792e5659e8b9516653b063568c289abb174c6ae429f853e0d7a758c77b14713a563e78b529c67039c65b4b958cfa2e526aecc1d1e8e2b0c3cd8c37183a1b8453a4c8199022b442bb8a2c990315cc2bf8a2e98eb120c24084c90a31315e5548aeb158228d45398365186931263578c29867e301260dcabb145e0bfc5444c118d4e0cd43124bf3963a2c8c56b8c3b16412e3e5cc8435179909ee04c827a933f0ca475049578ae22ce452c869b15b5242e5a28a7f159a2d2c0a28a608c47188c57c45d18aee1742475c8eb15e5215e1e68c8090772ce452c87e38db2344a311cb3f166a2ca45a68ae510762d1a295cd5f065239b207fc52501fd0a1614283a68947038c6084495886a0bba13cc03700720bba135c67d17e5060e5318c57148504b64648e9481ff0f9407f412b867a38da07fc2790b4a04b416380ff15ce2c0457e8abd1a4a1f0c582818318362bfc0958b030f76383c7bf8ff716123b4466f893712723c44284850311de3314480841f17a2344c79c8d33170a12540d98856830703fc13c8d25025a060c0958b0316122b9c57e8abd1fee193c58085a5160a3f4436d8ef9196a16e449c893b14622f1448088e5032e34cc32084df171e242a093c1e50fc503fe83c852b024e09e42d28d250f76383c25180ff15de27dc55d8aed15e62bc457b8a4f0cf21c8c3c18d13151224441e8826a81ff03fc50845b59e0a25222a5cac720ce152a2b5cb2b1586295c5998b2d09331a1481a40ff8946049c2958279025a34943dd8715063e0f443858bcd0ad6004c00b81bb036e30a44cf83611d62251431184990b6a03fc7d4879509da31d22b5c12d04f2349418f870b0946049c29587bb1c1e264410580ab053a39e41b1878118922c7a251cfc3025a0cd413c852b024e34943dd878114222c7c5958b39167a0f445b78bcd1f6e2b6c5e985a11e32226c6ae836083d734546894127a0f209e4251852b04f204b44ab87e104b2004c1c88ec51af60d7c0938707203e3f6c0f5452b8a562842296c06500c61c6a295c12d04f234941e8831f0e16060c296856b0a5641cc1f4858b1a6240a405583630cd21b5c7428e331f853a163c08b1e9c671e04624c92f1679128e3c084a28d33077c24f45e39c66086a2b5c31f095214b475c852b006d129619b84a489531a9c19a84ce894b3a9475882d903ce0324034418387221eec2528c4903061e9c2f1856b0a5a407a0c1c39111122dcc3888713024e1a645e78e8504a60f7c0c18083095131262528391063e3eac1f482d70ad62dcc0938e84894b1c042b580758cd201d4332412d84f212947cf8ae7157a29bc6928c491f8d04ae096812b07aa3e4c18b4c498f762c241e8812b0f862bf47e88077189104ae0968ec102560c5a777c6831ddd3f066d3807717893e7e25282791f821e0458f8ac514ee34943dd8b3d204e0dec3cf893b11ca329c3e18b391f3e1c8450880771f522b6c2fa8c829f3f1e0413c84a51f82349481e8a10894704b484483d513e21d0c2518b871f3d40f63a78ac514ee1eec59e837b163e409c2b08a0b138625dc1e89089166e40f42d986db127224ec4978cc511ca02fc653807715b63484642850b084217fc5dc875ea11304b4760812b13e1421e03b8a3899df026465b8cef121142061bb8d78a0ff3a1c12e507da0e235e283dd08b16a541d61bd8daea0e30ecc15883f0a0d7142c5dc8760a08b293403b8a469fdf1f0c591463586f60fcc44988971786331402f86350ebd3d163ae8cd507e512962528d24834b06943f64e7d9cfa075a252c7bb094934a6674875b0e46296a44ec2b10eb9129683c8279094a29dc5378a6d14e629a453a8a7f0ef62a04694812d1f2622747064d2994ee29ec33c85d30ac225444ce89e314f23eec64e8f4506e912962528610913b0f5409544a59a523e9a096c4a5025a3b8a095c12b08da22727dcc3d31dba0f5400890989a5341e47e18fb91386282c5808b1f158a409c59c856106f61ba43d28937119221ec4c28ca70a7610948238adb01261684549832b0f2a19dc3578d289f732e743748fb9126e22d244ec52b11393ee637488ef11922f446738fb9157a2b044d389ef0ac2174c8384fb99c9e1ba447781d71dc21e0483f8a5114623e662d0864b8d5e192a252c74504ae3b3c25286d49f27128c3a18b871f3131de1768c7705e538a62d086ab0f2938563538e8284f309e43c6462583ca0fa4309c23704660a6410742798c2638a46928a7704f2188c31289f114220c7c1eb8e151f3d38a63098e291a493a2e3c18a849c5309e4311862514221e045378317063e0f5c70a8f928c27184c3c6430f864e0c3a309cfb91c52184c6924e299f72411469287c71a4a2b145568b0115de17d4311862513e20a1c50887c3167241ac19587bb163e3a2c2b08fef167a2f2c7148e3f126e1424281850b030e063c464887b14422b6c29d8a1d0b4202ac6a78a58a0d70b1c65990538f762cf2822c3e52089414674a8a42a0931e1454e50459f7217d41638d2514221e043e190450f760cac57e8b0515ce3fdc824893b11ca321456985a100ee424c3ca504595fa2af45738a311dc24112825c7bb156941163dd8b0890771c8c41d50438f062a1a806c00d0022003c4684ff58e462bc22c0cdfb0b01132e26585189f7309e43c64fad89ca) (q (ReplayFast.packedGroup 6 0x21ec61a8af886731f4c5a942df9d362bd215fcaed161e16fc58e42bd8a4e41cc16b423599322c6459385bf15ed083e6408ad70af628d2103ca75161e1de458e41e188de01320d1c5bf1fd1067674980cd0f56001c21b854c81db28144e340e1830203ea06fc06916e621d201bd139006d00e657b8b09163216fc6044037806e0ce4023810b034603846aa80c3033a00e4103820f046a03b406f8ed3090231d426481e100d103b601b80470672042c06180391aaa0674103820f046a03b401d42358aba11444794207807200dc6068085006e35540ce8339008e1e34357899f07fe10046bd8f9e807300dc023803909ea1abc6e08bbd1b3d00e601b8d55033a011c19c810b0186068c07d820f0d2e011c19c80371aaa067410781a301f6081c01c420f83b221640074039808e0ce401b810b0186033401c8303041e1abc776420f8ac631aa103c52701f7361431640ed8022283450840e1867203240cf8d4e806f00dc35780e101c6367a070c03701bf1abc3c640dda27614ea01bc03701c2037c5084037a2720ce402380ed1a9e0b7c07d8cb708a6113c01b801301ba083c200823481f744e416f8339008e0af462a823503b2081c2ac913681db44e419c8047019a030c06480fb08063fcc15f8481089e114465b80ed057a3d1a201c01703b20fa4609800f006e114c63542bf9fe610bc1cb8069057e100a89dcc990b7e2c6289cc58f0b421e32201d139046a100c174820ea273021404082bd046a10d420142df8672011c6a784830902067c264839705be01a289bc20f010a020489b4037806e03b40ec8205046544de22c801501d9380e3748e0317a10ab615683ad1c8544d63ec8b65159d305603b8e6c82bf0e2c0af8b7e91af148429188d682bf033c18f8bf905b60b6432f815f0a990e2e298838b182944ce4ae804d1ef3033c19b85991ef2043a898c1df03632cfc0d88b6c9d7f0bf475f512f967e44b628e8b6c88d3232c5d488af11be11a402086469a83237c6a08c9aa25714e457c51298fa22ca27fbccef066a2a0457c8329153a0cfc52180bd06762b3c17a8b1b224e2ca43e88b5306f617247fb512795022b3c5218af913ae262c31981971dc216fc5b4857716a63f4c6e788cf17521f3c2fe88810ff6237c5a68dd920e2313c6705125933e3e6c2cd858d19de2be45948b0b1b962c6a891c78315593b9e1bd82b91dce0faa890cab31e8629f20c2c7b30f6a0612841caf921062cd2880d10115e90e8e1d18af2a23f056c82c4faf80223eba830c74520c144764888762a23713f46744ed58dde3b52616cc2d19d10f861f08a6687830f0455149dd93ba24da88ccaf715462a245798a4f222f0dac7658f050f4144468888aaa87470e8c57b501f9b3a407a88acaf715e62bb487c8ad10d1a337a889ccd51f2144466898a488afb2b1456d8ef114b115d62be8a2f0aea28d2887ccbf0fb535665758abb14da3564517510d83f20882885c63b0ec11e2e1ec878b2213003413c510784ea0972882c0bb0a751b8e6c688f10dc5440e0df821aa1db037c8764e61955e0eac54a49c9832e28b2403c421100d1a4e4e48b490d262cba4e4c9c91cc2297a880cae1084a2cc25b1caeb16c62c726c2c51f19de361287fcaa9151e0eac56041e3931a078c0344e1b9c3641aa87ec3670fd943ee01e8ab2a1f333d45794bf397e62baa87bc53b15d543d612e8e789ff30f5c7fc46938d262972879c6e914f543c65978b1d146e295c717894915853e563548f949aab0ce46aa4025832e0bfc0124e6994122e3473444b9897212cc31f50ef8d663b66024847e87ff0fec1ff8ed89bab079c6ea50ed863a0bb2160cd5302f61ee20f0c2c103c208da875c00f04a63b741ad430f87ae0c3a874cab9150e25f452650e794e629ec6328a6aa1cb2d0c59886e1169d438e01e8b48a1c300f459250df839e29f2863d0c714e543760ca83eca1b72a1c3c28ad2a1b32c7456c8dc7146d431e1bd90c6a1af2b345308b33156a29fc15c81cf06ca2f72206c40d18e9435644d82f2a1a70c1451150d1952e29ec867c37b1fed1fd61bd805f05ee1fd2866cb3912ae33a452c50cb9ee615aa864c8ef17a1431e3fa805ea18b409458f50c38d1e3c42860cb39217f1e0c54b50bd8f0a2a3a85dce4f163d42e62cb8bd2a05b40b455650b7971236ec0f48067087d085e54f8ab114922abc55a821714cd3ece7d9899082af055c0d450b59a2a33a2859caeb188a2bca858cb4d166a1a34572507fa0fe0d82485c90b166542ae5978a3d14ba002c56f50a3959e42665a68a631a262cd2828caf920a22c2a6abc0651aad36e65678db914c53a063be8ad28883110482f4df59bea2ca2677ce810f8a03fa66dce0f0f4a336c2b549a387aa0f4c4d18ceea06b425465b9034a12b0ca442b5093850a0d6a847c68518f9422e34285b6a1132cf45998b4b159a29fc73e8a60a0f323c4673504f957a1e14542452d8a5a0a12810d021165540f644d8360a06b0ca4639843505d940a63748c32a04f199c14186629ac7358c54e4ff785ee30fa7edc33f1abd3f463c181eb95362a1454b8a47088207ac3d2456b9c1e15ac5974fab80ca018c38f49c7854a1b52473c97b138e283c40348d392e626fc503880689a3134438d48d18032239c4688ef911a53e7e10782349d4316347504f939d62290a24ac0e30656) (ReplayFast.packedGroup 6 0x28b2068cbab0a52034214dc31f05b1057628f8cee81a31f3c3dd87d107ee0e440ae8889053633bc221849505ae0b6405580d12142019438c835f06ba1b2412c86cb1ede15bc73683cf206a149c20a8bc50c5613ec27e851b1a1e151c3be8af916522c6c89285bf1cfd12563dd90ae888712540ae88890e261c041c8829b0f760fdc8508443215e218a24ac3910f760b6477b831f03be15bc2938d1085371eec702427594722ce458f8bfb15b505763dd83f707221e9c28a829b02ba17ac13a90af05ad057680f81b904ea15bc2ef815d092a0b643c884110cc5177e068806905b2036426687910cc514562ef8cee892b018c0ae80d887ef0e4419b82d901860b5c7488cef01920fdc0dc87d10f76125428a8d108adf01fc03e807b0019145619b82d901863a4467785910a4e01fc03d863111e50fde1c883f6892b1f3c3dd87d107220cdc16c80c301923a4467782d7092a15bc28a8b0b15f22ca458d8b4d0c4244c47b74621824e3e6459a8ae50a1636a228ac391066e0b6406185148adf0e44762835f079e04c22b3cae91bca2bea28ac741092b0cdc15e830287ef3e2c76243178f760bc61a18ace84ff13d463a427b8b7e371c4638cfa84f31ba46974263931e37a46e9422d832e15fc323415593c216440ab830301c608b40f0855c821b34d457640998e46423a01dc7011c4100d613f82c480371c1c3d640198b7e373a008c69d001b27c40068781062d00360068d7e801f23844648b68801b003c008800d04f200d42c888bb001e0044006851d123e32dc04c8b991c1a02f42c48e7504c600642c6900d0a160554442801b064a0ca44b28e09032e0ae401f869b182e20cc4188cc5115e22544708c651de2119c4a48f910c8a3d4c137829306f239aa01ac2f1001e0044006803b196e157472286171cea09ec4b285251402147448f85bf0bea055401a87bb18de0fdc3208187032e043445d43f78b7e055447088df11922f0c7798ef5186e02ac1b182d91c190bc60078011001a00ec65b855d1c8a185c73a826300321494500851d123e16fc2fa8155006a1eec3c887b318de31d480689f1190a339446888df19d6351c5e184a71e6e34ba131c4950fae1f0c13182f10a3a3e5a178c2f11176259465b809917323834008800f001a247c3e787d518de3b8473a42f186560bc20aac011001e003434e83f711760554195827882ab05547d7869d092b3ed43e1826287ef05547d7800d001e00442af869d092a147418b803b006a15bc2b6900d0a2a39d2178c011001e44220aac155201a125428e83170ad239d4178869c82ab1d3c34e855f001e0044006803b006a05543c88c7505e31f1472241558d3a05544b2827b8f8e39120aac011001e003434e849512da227c3a78cb701320f8c13d8e0902aa245c5cc82f11c1a25a41d483f718dd09ee008800f001a00d4357827a82ab055445d8e27092a1a743e2851d1cea15b418b415587c61a742af8011001e003401a8cb7021a042c0aa86210351125634e855f001e00440068035196e247c24a83170ac2159c73a88bb0c92427c5c786211211389e3bf82628c931a740078011001a247c24a83170ace22ec19589090ac239d4310c77f0f8a098a28ac6ab0a29125634e84951f5e1f54008855f001a003c34e852511e61f0c31844958022157c006800f0d3a00ec01a874f1c4e125473a8573201a1e4463a44958022157c006800f0d3a23cc3108e270c9240342bd88bb092a3ed2324c0110abe0034007869d11e600ec01a87910c92120a713c0110abe003400788f3196e026417789091c4e1dfc3104e278022157c006800f0d3a14944798035196e39d431885770f8e389c45d4935989641c484083f284631e5435687e0810f24d40438230a2732be42e98b52a26f2dcc29c5013957229ac2988633145a43f46c287bb15aa2b8c8098b6917d630da87ecae514d62ae42988a2d19de2b542df90b18bf6323a724c6df1c91055e19b8c9b1b6a05dc0ab506795d22c345b78b189ff72c547f9cb110f863fa63bd8b1a9eb31dec5884d7d9eb235f27d9c1e50cc201242424f9f9ac2015c6f04f498652357a39bc4910e6e1b027a3cd8513fd137e000809d073216b426f84969ddb17dc6c28a8c9d57065409e83f29d370ae4341850b007e065c32388e111c621844568cc518fe119c3388eee87ef1ba41fb4e958f862ca22f9c0630be5395628e8d109aeb0da487e4d5b96a617ec58c4d55a0ce2b1a6a7cc5901f132be6ba8b5298d72bf458485c315f5027e4c8809f1f6531563c28afa988322b46e94c1395d62d8c1078538981b356c5a94ba79de614f45b9cae3084a2cca1dbca8d076e2afa506ca3115fa322455e4a0586d61e8203cc07901f1271e3be8afc90eb1ab45d348599e863fec75947ab827a0e123bcca8f0bf62a3234bc77f150918b63dd8e6c8af32aa45508dc7156105662cc810f021615340ac8eaa899313242bc45638dd63d22264c8c915f2116c84184c90ac618b459485390ba63a52316c7d50ac7132422d9083166a23bc5a690b10ac62ca43e88caf16a5158e57c88c919de310458d44c991de158c31684c916a518b657c85732251158e57c85730faa2ca2264caf9166a2d3466c8b3e88df038c5ea43f999360fe46da444f8fae2b3a21bc175035510be0f38068880714747004401839e1a3c3748e5487ff)))) (q (q (ReplayFast.packedGroup 6 0x3e142538d3f09e61a5c4a386ce98831b4c2dd89471f0a1a5c69f452f8d5e33bc18f82db128a028c683852e96171a9406f461d8c3a004246bcc4111c11c3e356832920621e521dec51d11ae2c2c1de81db0cce150c7a49048877b2adc28f82c714c61c3c5a983711f2a1b5c1de8667037e344449b887b05960bd418587950b32290a688c79d16a50ef65b881370df62d3436b837114c6147450f89d7131610ec2a18ae50f2a344434d82f50fb244d45678937127224f415c887b198a1fec6be8763143a0fcc6dc850702ce0eb43f683bd167d3e5633186650b76251c7aec89109e61b3a387c7011a96198c2dd8947112213cc3874f338a3e235c79b82f5215a3cca79bc2590cc638c44488eb49e672b3c1bd86d70df62dc45a68b65127a1fec6dc83a91e5b34ac0a8846c9a231d3c3cb87e1064a344277dc7950d561f82015c30500553bae0f881f9153a0cac07182ee9cb734945fbc32b1b6a0c0c5fb81549cab396c3cd4e458b361f8226dc64f0e9e426453184db0d1e33a2718c6cf09e61b4a1efc3df010a095c1ad82a71c4f149c29289f98d9e1b5426384a687bf0f7c71382d687bf38c418f83df04b236a21efc35b06be0f7c0bd89f90022189c3a187930aba13bc36a4e3190360e241988e279ede0b641af851d214137760058aea9b5314a4293807a9b330dec7994be986422fa26c6c3cd1dd5338615c868f043532a63e98bbf9de22b3a5d3c083010a0f721a3cacf0572065c2bb86331636182432088df11d221c43fd85ad12920d1c7c84a1985721a6c67486d704c521462df8b1a871b0e3457c87ab9f3639521c6c5311fee0e323d3c7d3159d0e367508d2480ff01fc575438591c2237c4648bc3174e3d7477a42c5858a0e14677899d12a2278c5388a7b14ea2a043dd8a7f04f224dc49d893d119223943fd8cfb14d63e642c68ea1144a1f1c4cf82f50aee29a4532853b1b1a1e9c0cb80bb0bf217f43239071177235e41be83f2858b0e1416280d10f762a02162c2c506520cd468042c58d4e30a41c28cef1d42012c3d587e11432049c0f2838d136a08dc6088851058928666408a7f1c12238446f88c9178614e47958c428f57349c3e38a80870b33bc1a28ce107c60cec3e98ea10f561a9c6938d5f180a25444f18a7114f629fc535855f144a17ec64288e111be23245e1853b1e7e1e6c77a80bb07091eae3e983e319de0d1473a8da90ae632a43d58c85143236644bf8b4b1cd6232449b85ed0f360e1477a47ab8ae6238446f88c9178621c489b8cfb177e3cfc3cd8ef50b5a281c3d54da98f5e17ec4848b1520ce2b52670c7af1b9a03443f04ca9962a419c587469799de17bc06887bb0d2e37c23d3cc8514d63e646458a248d2f33bc2f787bb0d2e42a23bccea100951a5e7228e3119de17bc3dd87cf1b5203442de8efb19521de434b8ac9191e28f234bccef0b7a17bc0688da90f9e1e9c7188e451df61eec65487790d2e37145158ce11902150429c86a71e5933862c6899f19c11a5e5d488df190a404c2c6899f0d2e33863bf8e2699532b3c58d8b4d14860c1c5b4912717522a7446f83291bca3a8480947798bf62c5451980bd0bf62afc18381970aee26dc4b5860519522b542c6899f0ef20edc6ee837906ee14ec4678ba90ff6237c8388ce09953379465488e09df739147188cef0bde1eec3e78da90b7a084419f8c490b2230146af86771df6242479b8f8b8bf63d6279bcacf169a2b9459f908319f615cc2858cf118660744791c6eb08d13bee7538b4d15ca13244708c849d4f1dec40bcb3915b6205c5954e758ef62b6a735cadf19f62cba722ccef0bde1eec7e743df86be0d6c0bd83de9c6333bc5d585ee9c4f29946478a268a83081c2a090fc840f28dc1038ac28a83389c2a08a7b04f629c22a0c4251c4e150455f827b1591389e40b8a3c8a8302f40cb8ea70a8116064768ba90b0138865388abf161a323c5194e0d9d162b12704ca7b144a29cc5348de514d537a65948acf169a3796285822c9b5333bc3e985ee9aff0dec1a14d4799de2b3c58d8a4306f63bd469ac3ff126d256e0328d5712b60d7206ec8c91b4e42ec06e8fc29a1f2be45758ae921f2025a675c31f07d207946518eb917f2154c0754cb79e4e3c32651c31f1d7202040bf820b1ce531be3e38b28931f42a422d8211009a1a6c43087c715820ae460b8a8f02ae0c7c51a898f037e14744a24c178f062c7a5fdc20d093d2e3e2bd8ef30a723cfc05d80b11df50b5605582d51c6214ea500c25906bd27c62e18e5b1a5d25a6291852100f610ec7ca4175913603ac0ba81608aeb15d47f3471f8efa28c22c1c583147e2bd42bd8ae085070a0c38f49658f362d4a48fc5fb15d5245e56b85fb15c9242659a8b1d0bf62c3a479c65912e501fe87c863e80fb415c21a407b80f601fc03e801091a31ba419c48bb95ea172458b489f9b0a2bea445cb0918d628c45378a51111330dc7829074910b2c3c3478a5290672c545828a7b147a2c8c5a5856d0bee065c2e18ca28e331e547ce84f48e270c746da46499b0a2afa318c86d126118ae6c2862b0d9e1b347918067082518ae6c287030e0a104c79186d48c4318a43138010877b222c5af83bd0e5a423a2f5c50b0b86337a2efca5b06522a522b7c75307e5151e61a8ee5150914561ec8010892b3fd45794443826a06ac0b043f7884a) (ReplayFast.packedGroup 6 0x186430a82030fa21e5417889fd12310bc619482f084070b4430a8619002238746d4852d040631cc178452d8faa0b4430a861901fa1ad40d180fd0022387428e85250a52149c6d486b51232256c29689fd86823f94801495b8a4a14a46d482cf043211b47b58d2a8a5b2464129895b037a14b478d8d3092b741cc1778e6c8a5b355c2968e3485e303f473642d181fa39b42c480fd009614742928da90faa1f441788329040a3d2404381bd1f9e37c40df8f93017a0b445718b730af62ecc5ca42d19be23f3c7c980bd1a8e0d0c73a8d7f060e15ec168887f176a14f47798425161d0bc629280fd0a3a255c48c82f1145628f45128a3914862904511837b0e560ae468c86d70db6256c51d42f18a4a03f428e891905e2334a4adc5250a52149c4ad8da885e3255c2928da90a3a14a42938df105e22bcc55d8af915de293c39585b70dae1b6c4ad8af085e30bc42928da91be2255c2948527175e17243438b151636294c39585b70dae1b6c589895b84b23ad43678e3113fa129c3a682a712b615725d7c0bd186e24dc464853b0af639d457249199846334c7e789191f262ebc80d893710f637c41bd8c349847308c51590d31449308e611830b060e292a611ca69062229125d7c5c91fd21a1a48ccabb14562ae42bd84f687c32da45d78c3485cf2b0451a8aa906ca02f47378c3481fb36a429385290a4a14746eb87c701fa1eec3e187c50f6a1edc11a82e711c224dc629901b1f523422173c7c50f8644ec3dd85ef046a1ed41d488c905ce24641e883d9074204d40d5816107c211cc80d893d0ff6308c6ac8aa29847083c29d8539017a10641b3905d146d0f8611a8a7114da382453f83e11827327c77a4919919208d448c447394822c9c6e28af685cf23243e287c322761eec11a8c2312321f143dd823511921d243e183a907a211cc2b882e68e932aec5608dc5145515c633b86830ae2330c2478ad885cf23243e282810f8611cc391887b0f7608d402582e7065234b43c786a70e9232046094c239bf229fa3a4c8c9050211cc391887b046a0b9c7a48e0f18261d2488a8def21590b9e10b8365074630d462b8a2d05ce290207ec7c70a3a149407e87bb0f861f1411a8d091192308c82f4d09846a238449b8e0918a630dc7064c5396962b345208b271bca2b8a611c78322750a061408b2092331e0c82f4749945e28dc6198a2c89ef2aec5158a690e922afa22eca7b148a28945398e9b14d511565798abb149e28bc5688c1b1d350b9e51e8ef914750b3e6d48f891c4d03f6294852701fa18a43138e1d200503f63e3851d0a4a1ee43dd87c30f8a1c8411a82e705e60bac2e080d705ea1e441948957059e03f41cfc7430e8a0042167cb4b159a290453f8b2715ee0b3c5718577017a1172173c7c30a3a1f1c29287c522761eec11a87b91b52081422a874309ee0b9c17680d701fa2d2c5668a4114fe2c9c57b8a6115c615dc1838e9a81fb255c89d8df9073e2aec5758c8101f90e7e10780fd1592112456040fd986e24dc41880fd20c63f5c1cf42e78f260b9c2ae44558a4e115462980e71eae1572140d10915e1068e3e781a30fa2149401d86d71b5214747fa867709161f4c89d891905021dec428c85115f1246628e85252276308c4f5805b12322c545648af3169a42c453d49199ebe142c3ad891911ca371c116909898472c8c51a8ac115d627345398a55041e02f484784c59bbe14ea0d1cda90a3a3fd43e8851d0a4a19dc01d848b0f9e1f4c89d8281190227ac02d909f098a068a4f5d0fd15a1068e3e78b1515e62d3453d81a3216113167af908104c7142c15c8ef11226218445682628503147429290a72275016e3bd8a428077122c3e787010a3a33bc4f587bb0fa636a4293852900760f2c70989471c621b3c253874d00ca131404082a7026211b4140403b8a4e36a4380803b1d6a016c6118d091a7d27ae28e89eb0f222f864318da893d7122c28e87010cc6352c4f583cb01a2387a245c527224911760cb850b1bca2f8447088e31062122c22e80f8a2772b1451c8b1116722bbc58f8adb21ce16fc6085135815641927a6c5fb032e3d32898cb1f0f76429a608c8c71bc920d63c18a3885c70b8c41a8a688ef31a9c6148c11066a1de2893c7bb0719449628e86a70a5201ec0ed8b891d421eec7fb83291ac9442651d8b1316d229e2873ca3916222c7c5b48a76a15b2a9c5518a2916d2299a84fc77b159d42665608acf0bf6149455f4f8389223e0a840c77b14c541d641880f693730bb417589b90026082a3c5ce070f15247e48f8ae8a0af1e0452c4909991e28e2103c909040e2bb2824caad154230cc551418383062a0281ac33505b132265398c8914d140c615c874f14d61a6c87343f78fa22aa21b3c3f7145d069e1d683af06ce069a3fcc7f91bc9407e8308da91fd5403642589029f2f1c844bc4d899b0a362263ac861115a331450c44359f2e1e5213fc591066e1a9c07183030e2640dc75c81bb20ae38c421a40e984fe31d42ae808301d1354600b8d509feb1e4443149c993922ae27f3c2c30ee13ed6064831d05b13ebe06282dc8c3b031403d461b8c3618727d1c7bb04693bc634d8ef09f2f16243f04db989f203ea44cca2f15762bac0cb90b3113236144728ae9046a3022631cd11018a049416c835d02c20cc46314d11866e3e8a620cc4119de)) (q (ReplayFast.packedGroup 6 0x33c449b81bf1dea30dc1b18c6914f524a6071832b009a27a40ab8bd491a3361458a48b5819a24a2447cd850f8a2c542e18b2290270cac2d080e30e263ae41e88fe5181e3bea403c7bb0a791a565fa82ca8ba3311c61b4429885214f665c8b4c885300f45a48b390f021e0c5828a970b1a267c2b884290a7a1b5c53d87c717f20c7c35287bb0f8a27a470785270ba240541e8852e8ba33dbc83986cf0f6a39ca2b8cb390ac71e0428e8b048a830dec61b8bed131114f601e8b4915e61eec3e387c51696223c5648b2306f630dc7708937147a21ec01e8b4916721e0c7cc8a9714ba01dc4c48b2e885300f45a48af30f761f1c3e285411696223c5648b23126e24ec43d88e50852297429e8ee106f628f44c48b2f00ee430229ec03d169231c453d853d063e430229ecd85162a00f45a48d610a7910a622d8d85162a00f45a4842914f63e6419a8bd3147a3a842af819718122c122a0c03d16921eec3e28b4b111e1e6a29ec53d14ba2cbc53d8af30f8a2c8c2df854115be16343e387950cee1eec59c8b4b0f061e6c54b893713d223bc32a81bf202a0b6c4da83d11a0d15062df84250d2a30c229eca7b15e60cd475087c5164616fc73588c9126e1eec6978b4a8853361458a8adf1a5e24dc46484290d5e1e5419490c0885316842cb8a3d16d22bca10bce0f0f3624e46628217193a404210bce0f0f3624dc47790cb0ca61954479893110da24e44808cc510f620c446481cf039207445298a4b14b629644cc89df0e6e34a41bd8d330e46142468c8f8f1e16124c29684290ba20dd48238a230bfa30bc3fa892f042e291c82d83d11b6914b645088a510ce204402a8b910bfa3862247c0cd1d5911be2cb8efa8837161443a42e78a3a35ca171c2e3144e29941838a84855f2a3c7768a8a84f70cd45ad42699ebe2cfa103cadd1de2296a101c2a30419064e0058da90656064c251804c8347002c0d18207009a064c10142079b520cfc2518203951e1f146b141a38f06002c6d481a3067e2c7c3e284a31cd9068e58f800b009a064c549877f0f8a2cfa0c9c5910a3a14a4195846e801f2d9c20089368017080c0058b1f0406002c07e90a6801703f428e800f15f236a42938525116a068c58d8a4316d22ea446f8ae5169a142c4288c81001618fc32385f90bfa081c59f819315f22da446588af198a2b945a6850b143e275c4c585711dde1d6c134827b14c6021c4688b3484f70abc4038dd2840f03f40078a430a4a14744288c8115f236a429388b503462c6c5b48ba911be2b945a6850b0c8e064c31f85fd0bf2232449b8a1f13ae262c59f8f5f0e5e2d7c4088207166a00ec8488ed507021fb2103c5631865003e28e8d1d001e14947ac400f9b52149c292851d01fa22d40d18203040e17ec2df8c81035e09ec173899513b6252c51e8a23190a142c47088df11c623244388cc518ba14e46fd85ab0836108400287e71172003c40242e78bf616fc5b48ba911be321465c427b8b7e17ec13d8c81145a29345b4830b1752237c31f877b1b9e36ac0df8b8884f70bc44678ba91102237c8558c8521b228b46158a4c840f14742938da9010e17ec2df8ea6834732040d789e3133a254453d8a2514e229b45358a810a1616fc2fd8dc704f6238446f88e314ea23244388cc50a7214ec2d5841b084202ec05880050fce22e4402800f148a021e353848e801f1a6c72482690e62125a005c8b5040603f428e8da9035e14940058a6914f628945388a7314da29ac540895b0a1615dc2df80871bca122c47088e318ea2912005c8b5040603f428e8525001627ac007877b2275003e57c8b1b148621440078de8810f16fc2fd8540801722d410180fd0a3a14942938ac1146a2bac5868ad7164602f4107891f164e021c52a869b0572002c103803b1bea068c5c481bf1802217c4308ba9122614f4795875c834703f40d1408785ce080c292851d116a03f45608aeb161a2ca451a80bd041e247c5938b2315ae012c6d4848b057e2d8c346853d11961dfc5ba8a8f0cae0ca410281bf010e06f2173c2030a4a147445a80fd15822bac5868b29146a02f4107891f164e2c8c56b8da90a760b9c4658b750a5a1dfc2458a8f040e2d8c5f982050d1a195c12c88128a5b14741018aeb041e28d405e853b11961fdc29288b501fa2b04586891f164e2c8c56b852714aa14b434d8c01037e068c5c4491f99323ca245ac20301fa14746eb8da9035e149429387cf046a1f5c4ad88b5158228d45758b0d164e30dc05e820f1e4d22d60d787cf12b608d464088b5157628bc57c891f194a2bda45ac1af0f9e256c11a898d116a2b345208d5b191d263683d8ace916b06bc3e7895b116a17ec55f8ee1146522d63e789eb190206bc4ad82351c4222d43a482f116d237ec29c8c5d178e30dc34f848f1712265420d89311276308c0df87ef10da23944b8883d0b5a19040c7811e916b1f3c2f78235118a2ea4464886d11be24dc2d585ad0c82406c45a879f090e04440c386d706c63ad40b0835f1aba06e434f898c92b708d44f1899d12a229a45128a7114e629b45358a8114fe15dc2fd8c8911c2237c4648bc3171e0df43cf461996522be458d80191485185631885ac8a5b28d456b8a551bba2c72178cc811b8a14e41b38a3684071f6410142d186c23dac1ad42038b1203f428e85250a52149c6d482d11c3a) (q (ReplayFast.packedGroup 6 0xd7c1b188990a72232449b87a51fb903c66118235171e13dc1e9905e81a7361406580c501a603c4352858d197636ec218807b014e1e4c75c40f1818a064c06980cb0f8a03146c287010df61b5c65d87c70b4615c44ab80f10af22c22078c5a30ae2255c7df90bb046a17c4221855f1a5e24dc4648fc30a7210640ac40d38e0236143e280cb018a1bec36b87c701a63f04078832b00ee18ae308854592ae15c42a2857995fa2bec5288ad3157a34bc15c840c8a8b255c3ca8571046a3efc2a287810f3629646d590b48a8b2c345398a5515d61e6c1bd891f05720c1449e80ab0ff619ec0c383f28887294c5388ad50572017c206cd1518c903c63e280cb01a61bec38087c71b0a031402484c501e204d63c0913a81e3361406580d3197603c435287c5018a1c1437d8dbb081a02143a18a1504b61ee436a862b1926120a078c6a501a6032c3e280c51b0a1bec1e88cbb1b76103438c820081a71f1c06587c5018a36145b887030e021bec0c98da900ee1a9406983d11e59034e29480d3009208d42f786d70742110c04185c109961fa47d084850e42106409a851b203213d449b893d11921fec65990b30a7214fc0788a25147a288c8458a2a8a372c9c5668197148104d66118235026a2d2c53f8b3d14c22b3455a82b90d0a0d947a241359846406427a8937127224f44648cc50ff632cc85990010a7215dc51e8a23211e28aa065c51d12421f140628d8516e21c0437d86d70a36032c2cc85230a42150c03d85450f1e01ec3e280c51b0a2dc438187010df61b5c3e38667184613140df81b9026a17c22a2c7c7098a20cc2bc85f082b31e3c6dd40cb8df61f1438089210f8e146c0628d8516e21b5c291852100f6032c32d85450a921e5419584c5106617c42bc815902eb0f445b54159874205d40ac83d9088505663dc82f31f4213c444840cb92421f1c28d804d0f8a2dc43a380cb065605623a3c5210a4624843e386fb0f8a146c0628d8516e21c0436b87470a42148c03d84c50be220cc2bc89a901d626e41e883a913c927ae49b886118fd279680c879d127a1fec3c087da93731e4417649a981020f643dc8791137115e64ab81370e421d143a18e07001a058c4e281ab2032308c4ab85791a2e26a468c80910a161424281802113562ee455c49c5824611b2419c83315911d1e03d86fb0f8a03146c28b710e061c0436b87c70cce308c26281bf036e06e42f881350e8a1d0c3da800d05e61a2c80c89a90af31e0453b41ab964629cc52a85b7158104d636a84a7010613c40d587b91f520ea41d081350af216f40b080ab0e8e170c5398f4315511d1e5388f43154d15e62bc88df11d22f0c3fd84f51fc115e66298e0912e22a9c5148aa90bee15e228dc0770d4a165c21d80491c0113d680c87a0898b2c1457e888b157911fe8188a4488b3446455d43d386020f4c3bb82b91afa448a1e9c3d3149111561d5894e87a7298452a8a530756253c5114301938a28ac5258301150903b6577845515d503160628d8516e21c0c38086fb0dae12a407689eb0092116475287c509ea1f1c1e986a50a3636a44fe8bc50bde08d4631807b08221054700847f0f2613f416c80ab13ca2e542628746972b2c2457d8ae7187234ba4f2cb271eea43da262c8070bee294c5748b11157e131421a4747978a42f431f88e10e8e232429d8af28e8f238447188c9198a14ec426904f086a293a28dc1df0d322dac78d820c87a7116406287031d4a1f1c3e289eb01da12a46c287050e021bec1e9835d1a561d1c6d489fd05b208d417a90db109a2f143c08b0515fa28c45288e9b15790f4e38186fb018a11643e2851b1d4a13d407684a91b0a2dc4380820307aa0f4c3db8699002227f42f78c6300f6105420b84fa89eb1d143a186c9001a0f541ad445988b21e4481b445981da116427a8d51124314745084519a1d22a8227acda91421116606287c508b20cc417a84a913d6012407680c51b0a2dc438187010df61b5c28c84f5075204bc5ce855f0b1a165c65d8921046a2e5433089e508fd2e7602486d71da63ecc242851d083208d45c78b910a7e14e405582dd06c61ddc3ce893d0ff643142bb8a29144e28ac51e8ecb14452e4657b8ae9154628bc55d894f15d52e3e11a88c9126e3b443cd860089eb1bec38180c501da11641988519095227ac0248b8f0f2613d45c84b958cce1064218853900f623247d7893706c61e743bb4b918f261ecc7698629059d2e3e25489eb009203b406282010f721e4c3a286c91da63ecc1068b5b837a36a222cc4a913d6012407680c50e061bec48687950f8e0fa43308da90f8a27f42d1851908fe105422c8d6916b5146628c84eb16b704bc10049fd8a46148403d49eb81da0cdc81b8c05142103b606284a90e0a1c0c18f9037121a0fa46518eb9014e33ac03d84a5082e27ac1eb80ed203d27ae12d800d0e861b5221ac68519d10cbe51a85fb14650316380870516e21c0c37d90af206e243421a8397065e0b640628ceb1cd910d685784351a4927a63438aee936b44e459449898ba63712220c77f0881256e1de8a8091a3161c60748078bee23422b8cb390ae216445ce4571900e2ce42b887831e762a5a2b8cc71167215c485f494b9a5636a22b8c53d0f8a14f43e38ac90cee15c46778b1515e62d2c2e4842915be2c8c2b989291e922cbc73584251192) (ReplayFast.packedGroup 6 0x23441f243e19b0a00f458b8af514fa2b2c5598b25147e0d941f0430b83b60bb429483d105de36a47fc830d1c0e0f241d4852720e61474032846b05ae0b4421f803d15ea29f41858ab2887f2e2421f839d0ed619a2235c1db05de36a47fc830d05da381c1e883c9075214a429390730a3a056c16d83a10f7a00f41688af514fa2acc18583e5873a2e22185cacb11a2114c592855d1bde163c51f42d19ac2064a0edc03d0aa636a428e80e310c611ac2ac8e1d01ce149c2948a3f15ea29f416880bd15660c2c2c185750f9a2b2c1838365059a21dc43d87fd126e0f941d482e91c0e0d2c2888239037a076c02484830cbe11f21f2c7c90f721efc1f289b0861702f46c28b1708e22b2c3e083c9169e3324738830b14bd0b466c282e107a2266c1684471860e02f46c28b1706ca3b341668b4f10fe2ed45b487bf164911ae4a9819288bb2e9c1ee82a7059d110e2ae84418c52189c16743e58e8a1d0c34e43db83be36a21e9c5bf199d0ef6042808101f641820b7c16f05c634921a0cb1b153a2be456785c905ee1742171c6d70df61c045b881371b0a0314006810f02de1f147e183e5058a08d417183410f3624dc49c893b1192331447283bd18423efc6d3853b003e0f6c742903b0c0617dc2ff8b11136e0f4c56a43db95f62c044fd89b315fa2b4c2fe85f907a71a0c79f8bb918c90ef65e2853b16fa36246e28a311b1237142fb8a3286832c6459385f716110b8e11a82e30f361842171c3e5058a08d449d88e514223f04171807721763214197cad30f022b6a171c93b11ca24dc46490e70f022832162c571106505be087800d0d4e03146c28b71026e1c0437d8c29065e05bc1628f490b1a064a0cfc19f148505be11a89871696274c50d8a7f16322bdc5938a410aee2da44678ba9106e1fec46f8cd30f8e2b3428d8c53060e18bc64786470b1a267c0b785f90a122a6c5dc8934858b1c046c2810f065e08d400686a71852031437d86d706821f1c17183bd08ba0f4c53882c51a5e3c1466543d385c611741ed83d3194d0f6e2218abe87a73b843c18a26877b043c6a64341846a1a9c614879b126e24ec46488e50fc20cec6b081351a1e11045408b1b14862da4594432f801a1f142c4852a83432c443c08afa821f0034353851d0a46148403d81db0cce150c7a48a10801b003470280cb8e02003466980f1018a37340788039018a361438086d7019601dc352810f0ef62c4452c89e914723c3405e830b126e232443d853f21ce10643ec8667158a06fc6cc410f801a3f3a065c0f11b0a1bec36b895701962bcc5778ae9149e2b4439585b70bd6347c55d40cb8df6255c02680f100721c046c2800d16e21b5c065810f0ef606820d5c5711479068651c81a119363432087c6d70df61c045b88d85001a00e4078804d12ae032c05e810f196e2c545298b110e5616dc72f410f92ae15ec3ec8adf15b6293475b8ab8819708d43cd893712722324662810f01de02f409a8ef301962c52087c2350f3624ec4728939198a067c2b8810f01972c440658b0c833f28b451a832f1b91043e49b88c9065606ac3f0819f1936043c7e080ab1de506ae2c88d2481e300e400680c5150203c40d5420f8b2233320d5cb3f03262db2078cd8516361c045a986d70d4a03b44b68f33077903b603b8a4316a62be42e480d3159e1e6c1bd8d3481a701dc1928d611eea4142065ce2515a900e6736800d81a6003401c80ed0f8e1bec06287950f8a1c04680877720321b5c6c280cb046a0bd422c8b8f218a1a540df86670832340c7e3885901560e842f78b7101e205de04280810e8a0b3a0acca9314b22b144be8aac81e3083431080f10f720f6c74c817702c103c63648b5a81db003406987011b0a1f1406580c516e204dc37d86d70f8e1a9433b823508b21ddc80c84f5127a1fec86280ed0ae205642b98518801b034c006865d041e03c20acc5710cee05644dd8a7312de280c58f8a8f14aa2b0457581ab0f360be41bd87f51dce1cb439789370d2a02dc1da88c90382072c6fb41598ae21a9433b815900bd083e293834080bf1a9453b8ac51b56017c68a90cc82b33a2c1e98939198a1e0c0ac40ed846a308c89d813501da2d2c5308b2715c62b3474d8a40826b32041078aea81db44ec611823501da117409a90be88bb29cc51a8ac1017a431a09acc232026142c09a8abf14d2110e6978beb0e9104d622e805f1dc224e46628d6a81e3003401c80cb0f8a03146c287010df61b5c3e386a50f2203c409a8da70c5503c66d38b090a8a1312006c03901a6032c3e280c501e200343338431068228421e9c05f1a5e29c21ddcb010d0a29421a0c5291b523b3c5fd400d9b0a1c145b886fb0cc207a465d800d0e86114c5c38c9308f5003600980171d9e003476e89c481e31bec06280d300721e543e383410ae21c046c287c5019608d436b895701e2005c65d8b89034606fc1dd8a7116322a3455f89dd00bd0eee70687771a5e24dc49c887b198a056404a847e82b3291c1dd8a8681e342dc2088dba8073031401c80f10b2203f2078c0d3142100e63e380cb0b1a1684352855f01a61c046c287c5046a03145b886fb0dae131441980f1197636ec20c847108d610c403d812502b20d741b083630d9222643dc85390bea2ea44648e21217a237c49b8d2f0a3600e20acc6d70f6a1edc4d184fb0d96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e8443688df126e17b42d685ab0c7e11c43cf879b1daa135c3a8826f100a1ec441c88b30772125c000811e90ef21dc51790f915e6293c687869b11ad21de29c88cb175222bc46f819f10ee298c70b8b4c90ef17ec6e3853c90b337a457247f58bf616ac04b8dc70972102426b842b171a125a38cc589215103fe2c2858901fe3262388c3630535192608885b0899706ac564853d0f8a2c8c7708af3058e1e5c2b8851d10650e8e2fb8648850310ec35285970995085e5238a871de22a12044c0670e2202220f5cb1503562da453d41a986f60f8c16387970e9e0a0436d81331a7a1c8c4ef8999149e294c0d489370e3223bc46483a30eea1dec33c8bd119b2194c52f8a63208e1f143fa8ef314aa07ac2bb82170656288a140c74f06f60f8c52d868505021dec42c42818e9e2bc452d837b07c62c4c77a803d168624dc46482c7001e0e8c3e287490501081e52d868505722b741038c650e5a1cbc37786f111cd1d263c18781152a2c0c03b85f08e3324dc3ba8939198a23240998a5f0ef6298c3e28a55131234145118783208910163bd800f14b109fe5a98acf166a1c645a6407d8a3a068c2c487d90f8a1d247ed9085009a09fc736833701c62f341818ba700f909fe67785891fb6278433b87d1066e15c43e28e6d01c62f341e7830304fe3ae418681bb06be0d8c66988590e6a1dec52c8ac5080a2cda42ccacf14c63f1459f47a596a62cd48418b1b0ed7172478847498346278419b87c50d6a39b42518da88e8f053c2e84719801e298a0d1c633034504ce36d81328e0b1cbc5d646cb8dd23c92364c6db01311a763cb8b3713d232d232dc77b153918163cb86050cb51976784879e8cb730343bd865a8c0b1e5c4e087c30c09196e59586e1166d18ae41f8e7a8c5302f403c4605807a43922e8c5d102f20c322e8c0a502f200520d2c72d0ea2069471c458387ee43ea2a2c0bd1761148e05e891e89eb1a5426fc1bf1c7913160bf80ea88ff1a6c67441e9836e07a21fbc523154633bc55383f709ea1514352852319de2a9c551864f155a1744514891d155215dc3bd8ab708fe238446f88c917861eec262447f955a148c6778aa708fe137c48e8aa9154617445148577153e065c3bd8ab709ea15143528959134a160c32086470f2a17f417a87bb156a181446788c90ff624dc80d8f411dea2fe41be907d150518162918cef154e247455484df153e17445148197154615dc32085f7154a191c27e84f50a8a1a94856853908323e7a301cd611a4917462a284f500ee370a23fc47f1561097e03b825e8a8b148c6778aa7154615141fbc5c90b7e0fdc55a454588fe2ac46e184df153e2a842918cef09ea2ab448e8aa90f022a942e885450be3164449445d1954615cc5148de503b6238452488c9215a44d429d45798d4a2fba291c523155914ae0c38c9a8997121424084e909962fba294c27909ef327c6f244f59f921f0c26f8a9f09ee3f246c28aa709ea2aac558854514521f143dd8aa9156a14ac13c85c314ce24ec85c88e51bca2a8227bcfc90f86137c54f8aad14923f2427b8db084630ca411844f5955a3af43e38cef154e2a8c3dd8ab50b9214a45568aab153e1f1455485790f862ac467690550cf224e449d8cc511ca160c5e98a4920d213d46d845838abe16842c68a29154a065c6044579953e33bc53387c30a5514a66778aa715461f0c294904b15462aac67685c9209114a655085730a51137e26f8aac8ab316643ca45458a8a24745548d85154e2ad42e18579126e15622bccd85154e24745548ab50b862ab4464857915563e64550878119f62a9428e8aa28af31a9c61490068ab3406c3cd905503ca1b5c35386648a8b2ab43dd8ebc8a572ab45588ab51d7a2d9c00789371492232429587c515523e6416390ad1f3636c2295caad156a2ac45b3893711de2a8466c8523154514a63e28aa88a471e0428e8aa48a3315cc34684250dda0adc7a7891118c9144634686ed039a378a27bcaab156219e410882b909ee14645338511156a33b48888d1912260d8c4778bd1007a06fc6348ab28a332ac45558e7d19da2ad4288c7bb21f513de55890fb09eb1c8c55787211b0a2a9c1f18aab0f8a1eec5548ab504f224dc00788ef14ce2f4418f81bf18d2447c16d44df8f8e3af223fc47f155913165558ab51552170c29c841918161e6a23fc7c31d7901c62d685ab09be047c038849687370e6c23ec1df13f911c63028f1688d72cac56d8b3d15de2dbc58f407980f214ea21fcb270a162d2a1f2c79719b50f868878aac8617255c18543a38f2e432a1cec3051dcd0b060be82c082671a146034087802e021a098c3071b3100962b68024818f19e474b407b818e01ea092c12500f504a6094807a81cb039403d40c3818601ea054c0a900f5028e051807a8143028403d40a7814e01ea00ac0150261004e0098132861b004c09840eb802603aa185ca5914722b6c59c8c0115890af65778aa3092a0e8a10fc311043d076e1888e9a8353294c2e48a4e82133c9c77a40d58a3a14a46d4852703b60bbc1768ff9040a41cc1e483d11c0e0c3406a8bc9057a0fa4082804d02121f140ab4109887e0e743de8f76820b114c2c7855c81ab36a40ed82ef05da381c18583d90a520f441e482050a3a0b4406a83e503520f8408281090b1e01321f2c5290a4e41cc6d4851d0f92) (ReplayFast.packedGroup 6 0x361435e8b3716221b6c2308a39072e065c580856d0bee1e143208a9311be2f0c4388a05176e1e82230c0b90f621cd413487c51b0a1af42658c3708c224ec19f88e509ee3e642ec44f78e6a02e413487f51b0a2c4459b87c5139a1af47648c051efd132e05c8b370db61cd41348d8516221f1435e89cd0fea327419b89e10ab21e545808c430b4217dc49d88490899118652c80b9166e1ca43d8873504d21f144e68d850d7a1c841bd8c37073a0c1449b8931127a0ea443d886d0ff63ffc0ca818f14b2270c50589771b0a2c4450e84610f710e5e3d88735017209a46c287230f8a273435e8a39099629640248889193a0e5c18f84f70a3a1a7227bca9301721cd413487c5139a361435e8a3906220ae40cb87f50e4224ec49e88e50ff6379476583f307e217645568363075216340748b7706ba114422990eb0151132e05c872314721b6c26580b90e6a361419a8ea1089a12a427b44cb8fea30a451c8735017209a46c28b110f8a132c4e6439781721c8c52c873504d2361458887270e521f144e687f50f2a157c2c6844d12ae0e5a35ec9cd1ace170c3918b108b6730dc2d98d6689ab0d8c09344cb993a02e42e1845f0e4632d449d893d11ca1fec562821f860e087a22fca79158e30dc183893b127a23943fd821f8e420dec0cb84d507e60ea43aa87b90bea190a05cc7350fea06ac5a68d850f8a2c8c3dd8b4b043e29ec22f80b90f8e2b247708af309962f0205ccb410e6a2d3410f87210f762d2c53d8d85162a1f1459185c30356284c4bf89cb152e0bec3e38ac921a20dec0cb8c3701721a5432e8931127a0ea41d983b510da1fec3dc8c4f08c317d47c185aa88bf1eec6c287c50ae21f1c419421f8e6a2d346c28b150f8a2c8c3fa8b410f762d2c2e181ab0f8e2b240cb90c117f2157c10f8b050bee190446f8bc310e216ac2d686bd022228143d08f611561087e3fa90c117f2157c18f81ab0e6a2d343e28b230f8e2b240cb87210f762d2c6c28b150b862f042c68af315be1fe480b89371276232447285390a761d24323845f08c202ac16d9065037e087c52e47f99f520f442aa8bcc831702f41838c351e862f6c44987530dde1bc42b78e510316239a3fac73500bd1ec65648ac70e462b1224ac49515dd1d262df8e6a889b176456f405f889a1eec02f47118e4642322b1cb2b165a1c8c597444d84d22d321cbc03f0a16170c65a8937127622b447284671ba6366c7648dc72076101c1cb844c891f10942bd853888d72afc2e18acc881b103465a43978bfa2e6a09fc3370b323de4247405f872e19dc39a83890ac6176423586a7009a09a46c287c50e2227342858749166e29645888ac50db61c9c39485c305721fe402f813f0f6228e23a4c04d0e46296c5638d670e3228ec1038a790f621d22103ca5b057230dc1bd8305127224f466287fb07e606540c782068f63166419b9133091d1c662bf81da8e23158c39a85ec827f2c442e186db15de310c2b98937127224ec67188c9198a23942108ef31c92321432385fd027e2882235c3970ac6361423545ed8bda1f1c7af45ed8f8e2cfa235c5d9071211ac3918f5f165a1f144e68b6f092a1e0428e8b0288d71cd41c485d91c1e2cfc58887c5139a11ac69785c312762394294cec916ad13de2948b3f16222b143e289cd1a5e170c27b45298e463d7c3e285291399176656d872315b914a65968d67162614a4563456387121cd41cb81ab16822d3456f8b391b0a1f1458a8b230b8615fc2ec8b2f1ec6158c57945d98e6a2d343e38389218236142ec84cb89960c7c53d45d98e6a2d3459c878101aa2c121cbc4290d4a383c1c487350d5e19dc1cb8b47165a2cdc52d8d850f8a2c4c4e68279126e24f447787fb0caa075c0df8a79205e1f1c18f82db015631a41b186af14b62b1c15c8949147622d4578892f085a2c0a1cbc6a51c1e0e2439a86af0cee1c8c3938729167e2cac52c8d850f8a2c444e685c304f23c4449b8939127a23bc66287fb1e7a3c4c64e81bf039a0e5c54987c714b2270c4bb8ac505fa0ae46748c4b1af206541bf8ffe872f361458886a5165609e449e87fb127623943e286af14b20c7c63482db06c60e5c58087c7158a0ae44a48a39085b204c6834397863e0b6c0558c6906c6361458885c31386282c22d85f7125e27c45778a09116a22843e38a3910222b142b68d2087132cf45a58723168908668488b3c827b038c6da8eb904b23f94082821909e21b5207fc5850b1a1e5c7e54097812e3d6458d40978b223e4c29e855f0b0a16342c8858901fe1c641c488770832025c841813d126e1e6c36b85d8827b161457c859111922da4540831f17c1025e28585fb012e238446f88c9115a2f0c438879f0f3632d413c826f0dde0d8c01185ad0b5604f4204839713ee10b21cbc50b16d23bcc055829b13c6291402a803f0d3622e423384dd092d0e263cb85ef15be245c5728a4d15a228b41cb838911c2237c4648bc316d23bcc3cf8a6b077302ac388438985c219041c481971b590e5e5688adf19c60ee21c4c641032e2ae431f84fd13e6257c4d584190bda23245b48ef314d602ac14d82db06c60e241cb81bf1dea0fdc498886d0b56121c26986d70f621c946c947b18bda23bc3fa868f0ca917b646a8937196a09e43fa43b990ee26ac56f891712be27cc5728ad1145a14e44628ba91192)) (q (ReplayFast.packedGroup 6 0xd8c16b8791066e015c1ef8e008313298c5a68acf05722d4c374805b167e19fc50f898b13ae24e449e8cc50ff6158c3b184db0e421cbc259850d117e230440887ed02c604dc0c4837f07e60fbc17a831105fa0ea416d8a43153a39cc5b580cd0186082c67780151b19044e15c86e90cfe0fdc1b58f25062a3c2c49b893912621cb44778cc50ffa2f4437a86530ec6070c259850d117e230443388110fda092c1d78113069d05ee0bd830c88bf27f412c8979140111362cd87d10fb21f545a98acf00b603c42bc8cef15f22c6c2e48b7f0d4a2fe403b8a8114860dec69a8c36881b1b3c36984f3094d0f3e6ab8396879b2c6455f8a530dd216da1cbc35b079e0f3400840ed81da147c65740ed86f60bdc27a40d38fa60844298805b01a601dc2f88e8081a7359402dcb4d168e0e5c49b88ef00b62a040698d8501da2b941c68a6319622cd4352849481db0e5c5a680ed14c61a6c0698939198a01c42068bbf225110363e980d281db03b41cb893711de2d1c5a68b3518761032076c0d31b0a1a9c24a40d3999a14740698b47169a2d4c36d805b15020e5c49b88ef19de2c6c2268ae508be13dc59a80ed16fd13de2c48b4d1962192c531445f96a62a0452187d9159e0dec1ff444d88b6068a069cb47169a2d4c1cb8939198a2ca40698ae51a0a2cfa069c0d314c61eac0698a631652016c5408397126e232457c8d8516362da47cc8a4281a7016c5408b47169a0e5c49b88ef19622cd409589b516a61f845a686db01a62dfa095c44d02561f8202dc397126221b449c8901198a24dc4778a1f1316275c5a38b4d00e2016c53184f7166a1b645c28ec30d1e117c5a985631e2633dc0df81c3039a12bc40d83f7048a1f64594856f201e1d6c28185d90a6239a42968a088bb32ca45a986d9143e262c4eb8af9136a0dd46778b1b0bfa364a22fc7d101a20fdc0388b47169a13dc59a8d8500b6298c347840d0a621f4c22f8e6c89ef016c5318397127233145a38b4d00e213dc572869b0bb2177c6548b288bbf01c45a383971272331402d8a6309ee2b943e885d9969a1a6c2ec456f8ade2d322eccb530db6158c3ec856f98ce2ca22b1cb4d18fa2b3a27bc6a5167e1e0c54e84df97f203fe2c68d2480b7361426f846109ee1a9c02d80fe89ef162466640ff968e2d345a986db1636137c23083971262287c4c589d700e232bc3f08d2707ee03fc3048d9281ff03fc5a944df866a0e5c49b88ef168e2d3459a8d251d422b9461d84cb8a3a2be224ac7d100b7016c2064461866a357a226c96d0fc20cec0248280872f0e5c206cb3f225a2be21cbcb47072e10346c2844d00b714c402d838d08c22cd43e98b47169a1b6459f8a630d0a01c45678e6d1cfa2a04068845f07ed118602d838d14c614c45948851169a118430487d31cda01dc5218fd3068e1252230c38d14c62ca45a6858d0fa62b3c15c8e6d17f201dc5408a431b8a233c6d488370ff618bc4a48f9101ae0d8c1b283a907ee34c4179405b967e14c43118b6d0916016a226cb29169a3c045a9440d8a6233bc5a38397081a2cd45a686d9165214c40388c4316a611842268b7e892b03441fb44618a6210343578622889b14c459a8b4d0db219dc59f844d150203441fb87d308bf0c7c5318b2910a22c6c5a686d9143e262c4eb8acf1a26244c48788ef1b2619542fa8609037e05544a2444d94c62cd40eb88ed12221f4c851440d8a621a9c3528b3f1f9633bc666805b93b21f4c594885115ca298c5a68acf0be21c6402d439784d22d1c5a686db0a621e6c2e48cef163509a63e88b52840f1f1c560418b8f762c6205cc7851519024e36d840c80e302e439a826900e21eec1c4407181721cd413480710f8e0e5a038c0b90e6a09a43e38735017209a439187f50f8a2734038818b012612541038f9909961132103c07101721c8c3d887f50316024c6c281a908c23272049c559065640ba038c0b90e461cd413487c5139a361435e87f50f8e1ec40388c9d08be0dec61b8a3b126e21ec27b8559067e0cac52d8207152a003c04984df0ac513de39a80b904d21f1c3d887c5139a361435e8071193a1c8c22f8a3b035213dc7cc8adc89ef1cd405c82690f8e1ec46c28071193a06a424a87230f8a273435e845f1476132e3888b6f0b223f6c2b1407181721c8c3fa8071147611864f0871080e31cd405c82690f8e1ec46c287230f8a273435e87f501de01c46f28add0996065c6c28721092a15dc32386410eaa1d442fa8c431f521ee449e8a9507521fec17f83f0831702e43918a3b0e6a09a46c287c50d7a01c44e684610f62379456e8d5516261fd41fb8cff0316327426584951f9a15dc49e86470c821fec3aa85f7198e252458185df1d42296a265c59717f240ba0c5c0b90e4628ec2308cff07ee1cd41348d850f8a1af403889cd0f62379456e8b130e5e1cb418388890316253c52d84951f363982230c7350bda02e2038c0b90e6a09a43e380b90e6a09a43e289cd1b0a1c8c58988df178609e42b188e90ff628ec35e87f50f6235542d98c9d0f361d4c0388cff0ade252417a84cf14b501c605c873504d21f144e68d850d7a1c8c3978a3b11c2237c5e18b130f621e6c37886ef10e22324507897b0e5a0d143c08b030a3a12542bb8f411de614e447388050bfa20e445985ab081201c21cbc7b101721cd413487c5139a) (q (ReplayFast.packedGroup 6 0x1fbc2048ec30d8a1ca4124427f8fe2202441f87ef081239ea10cccaf0f3e2d4a0d8c0170819060e0c187e10c66060c069845b000e33bc1a18fcf04fe14f40d8877b19a6296459582b90d1e1ba435881e683633f3c39282190e621cac3438a5916222cac34786e903ce395449c8cc519d212b428688bf1e2222cc0d8427f8a7a034c7e7800703060d0c677863308b6334c13f868714b22c4450589c316561a3c307860d0dd2079c49c8cc518fa33a43998811117e143421390c284ff1dec003425f9eca117473941838fb2060a0f3c77b0dd21a1c3cd418381a6001c0c1867719de1f4c7e790a9046a06a4669853d0c3e33bc3bd86e914b22c444bb8a0b13861e6c49b893111de21b42d686f31e22195420f81bf0386073440d836d07ed06c620f849683533e2c8544183866232343a0800681a7002c0038d65064a180a005c6a501a6002c0068cef00e9002e00580d3182a001c677818319a6308c29e81e703622aec0d48aee84ab2afc0d48b1083cf2b1c0d48b3683630d0c0d487731471060e53f8a69148a29ec5368a711d8e29e453b8f0d1a2a02620afc16f00eb199403a866281a71a940058e6d013739145fc4075928e10e4218840c80171a94003800b19de1f443e980750136034c3bd8a5881a701dc22d80d31a91026e68e87d108c6026c078c8c901db1dec873409b91c21dec51c8b11158a15dc7a640759a961c044a386631eba1b4a005c6a509be39b2003ca6300ea2ca4005809b0d4a03b45a6805b02be2be407886630cca10e421881830fa606c42dc80d103ce077c2f080070092290c1fb85bb16161874428834708260a6c2c680e8836303b4005809b0d4a016c0c180f10cca198c218843900ea057c6208cef1f29060e04d800b0d4a03b402d80f10cca198c218843900ea057c0c1894719de10320c1c00b0136060c03b8b7e830701d4005809b01da016c0af8af91652290c2bb86a501e2198c21884390cca079c03481df0c3a2d4c4da84190a72232449b879f06c63f7c3f040f1813603b4078805a82bf1a94095870117dd03b6005809b0d4a03b454081830b2e10ec4b6815f00ae1c342428cf90a2610ba0c1c0750016026c0768a810fae2b3c3e786a5165226d46778e6d00ee0c7c5fc8a431ac2157c0cb860903622f7a076c44f0f9e2d4c04d800b00ea0dec07689b5186e24dc1ff825f148503b63e78b53030603b454e418392da10ec2cb86a51f3a100a04dce0500ea2cd4531809b150209545a98183060a1e9a0c1ca63166a026c5408af919de01d4005825516a61f3c5a68e6d00b62ca44288b3f0cfe073c0c1832b0fa62b3c15c8d251dd604f410d887907ed09565948cef16362cfc0e7806104aa2d32030c06104f109565948cef10a21504227409b8136002c03a8e6d1a4a0c7c2c68efb0f9e034402d8bf70a3a36a47b28b991ce6039c22e409b966a2cfc03a8b29066234943eb87d3169a2d4c736815d163609e449b88ef17a206fc16b83f50a3a4052030d0c9126d002e69284cb001601d4298806100160cf429887d700ea2ca45728b4d0a16026c4da8b530ae60134298859119de2c6c12a8ef3015640cc085425597523504736419199de214204dc00b0fa601d429880618be239b2005c0610fa639b428e8061064a026c841800b17c22a02005c2c7001505a60df8cf08137018428e8075136a2d4c5948ae5148615fc6778b1b0fae21da030c51d15f201d45948ae5148615fc2a78a63143e262c4eb8acf01361f3c5a989b51cda0b840b48b351832420c0d8806082d301d453183111652065c57c8ae5007e15fc34f81b1105e03dc07c80d7017a2a0418f8d511d71026e5218acf06222ca40cb8af915ca00fc2bf8a1f1316275c5a6805b0d36142c12a803b166a420c3288dd3115622c445688ed175220dc43287fb122614440c880f701f205a463f8f2f1f222efc04d8291038613946f94255965215fc4da81db167d01861888197007e15fc417885f112622ac46f819101ee03e40c684651ba6190404d802f09c61414414882d0fda202c03082911e4106c63e78b5315f22ea45e18ee1150233bc58d81899dea0ee4779417f81560a6a07bc197062203da03ac07502271f545a640758e9e016c0c48b3501e201d413f81b1002e1f643a7805b0fa2044c67782591d6a1b3c20684f31aae37443a6411384fe1d3c3e880750fb2044c59f8cef123201f45b640758e9e016c0c48b350fa22d4c3ec8acf04fe2a041bd8a63060a06c415c80f100ea06fc4a381b702fe2dfc4ad8bdd0f2233420bfceb50d9e13cc3a682a71ba23a2423640758362005c3a7805b03122cd403a8669087a05fc12c840c82ff062459a874f00b619a421e86650f2201d40d880170fb22dfc206825503760bac177817f07b909fe0d887d90e9e016c0c48b350fa2044c13f81df0cca19a43c8858b05ae152433480171c6a0f2c75a8f7684ff1d3c02d818901e22cd2134c07d1a49042657c8cef017a15ec0848b1a849714844fe8259081a38c41e7418984d2044c5728a630d361e5c327912f15f233bc3d241138faa2d342268b350fa22d4c37487d9159e2cfc531867f08b618cc4c5811316ea23b449c891109b630b2089cb3f089a1f543e887d904fe2a044eb898b143e298c319845b166a2d4c5678b4d00b61aec08986e90cfe166c5e886f50ca606fc20c81890f3a) (ReplayFast.packedGroup 6 0x218403a89e305a2284c035806d00a201bc027805314421a14047808b01221c8416688df11c62f0c66282790ec6281c36b82d513e603fc7328467083219c410e866885ab055443082d1142601ac036805100de013c0298a210d0a358435282f505f206fc6f642cd94063d1c2e18d85011e023404886470c8617d43dc83a901fe0b343b1891112362f0c3fd827918860fc450382f512d90b3636b86e9140e16e42bc89db0aee27da07fc0ff13e5055603a89e305a2284c035806d00a201bc027805314421a14047808d0122225447089130ec21c843958a1f1e8e1f143e38a0313de170c32185f50f720ea47c883f113b60bf40aa89e680eb0b44509806b00da0144037804f00a62884342808f012201d448989370ec21cac50f8f470f8a280c2e18c3702131f1c4f7407585a2284c035806d00a201bc027805314421a1403a88ad13e60b344fd81091e9615a450141098f8a0422166c06b00da0144037804f00a628841688a130d0a218416a89e700ea0b1c0c942198f8a100a03ac79700ea16342cb85a10b360b344fd89f719de276c11a812d11c101d61688a130432281c352806b00da0144037804f00a628843428075037e0be4489891b10c21fec16a89e712a60bd419289ef05f70dec6b642f99426023c04885370ec501d61688a130432281c35282c700d601b4028806f009e014c51086850422023c04882f910c2244c3b187610dae01c46c2807485f337b417a8794843301ac036805100de013c0298a210d0a023c04881cf0dd208645e842d580d601b4028806f009e014c510808f01160be4886421d837e0872168c7c3085e287a166ca030f2e0234048855f0b2e191c6c28234843323b488e420f8fa2280a0c8c7bb143d05be3dd80d282131df450f40ff940615cc2b489f70a3a27ea02dcefd0c81001e02d838d000d016e07f800703221f5402d81091502031470a4109832203fc3ea805b0fb2381400386a7041e2d4c0848a43078e33bc1a0816f1b79042607f87d9159e083c5a9837b1c0a0424572420f8fa203fa0c8c0ff0faa2d3459a8ae5167e19f47028cef15f203fc3e887a481ff349428e820f169a03fc594800704222be4677885103222cfc7ed8b350cf208641c687d315ca420c56785730a1633ec61985191e4508661078b4d167e03fc0038191199a3f6c59a8679067e33bc57c8ea10f4906465218b29059a064410c42cd81fe001c7fb87948433083c5a68b29000e1a9c3578b3515ca33bc2648b1b11c224dc42c82790671083e07f8b29000e1f3c3eb821915f2083c4c6887515010866003870f1cd9083e00386ad079d049e35384ce81ff0e2c07f820f024e1f4c0258007024e0cec57c8b5304321a9c1668a8104d70ff4312421996a62b945948b350fae2dbc5a6412795f2157c594800704d62a0410c833511c2237c4648bc3041e168c1688b53136a1e7c1b18cef024e0e1458d42d1800e122c8418191225509ae1078acf15ca2be459480070b460b4447084c9091641ea10ccae50abe39b41078a4315022be45948007167e33bc4288de90f9e1ab41358363043224dc4648cfb05aa419459a426b800e2a0419a826b024e2cd2168ca4315f20b1c59490a516a61f3c677885110b10b362af82cd1a4a2a743cb89b515f21a9c6148a43017a0bec6c28b1b0c323bcc0df88c90cca24dc36b8964859b0b1c19482d11a49058601e811317860dc43cf8d85117614743c6415d939e260c5b041478e7a1b3a090cd8502262f0c1b8879f007a3602089c1130f8a05740908bc312661f0c16686e9163a2f94587411382ba04842278bc306e21e5c59a893304321ba408941219b0a04842278bc306e21e5c0a38b1b04323bd42ca8af8828f04845e183710f2e0b1c3e287c712661e7c36b82350b32150c5bc86630d4e308a090c44f178604847a480071b0a1f140a3869f02c20b365918be5162905860908bc306e2113c7a480070f8e1e7c2de87c50f2e361411a8521126612f436b8345058e0e84226886f17b634f41c08d670a3a27f41de81af08ca0bd41958b9f059a0dbc5bc80ab101a10f4435840d1ffa08e40dd824f02220d2c03483a902c210dc179446593fa36142328e31081a1e2c21e82eb036e19a2232c239037633441a5414797b62f0c0a3412197b62f0c09081478f2a0bd44998b970dae36f2090c465089e11344378bdb17860dc43cb869f0d4e001c6c289330f3e1f1436b84bd111e34f41c08121059a35dc2358ac082431e7c6b38797046a16f42908345003e02ac0a3854d101a1fc421e89fd10d620fc20681af1ffa08e404e834b21fe05ac441812088cb113c22e87c7000d117619d8d5e889f11743ec844f0685117623183711786220c22e877b0a3e2c4222eccef089e2f0c22e8abf0fb21e5c11a8caa88bb113c5e1837108ba2aec3cb879f0fb208d222ecbc306e23bd2227cbc3186e1e5c227853119de1dec4f4444f8f5e1dec5c58d24889b2f0c01e8a17085e287c7a387c517ca280a217c06f00da01ac029804f00a21dec5104413807a285c037806d00d6014c02780510f8e2884201c77b143d07ce12381f287ff1ffc40088390fda12c425d8e7b0a7d0fd676a8f5118fd0f4e1818e9d1b690f3e6148d2487730c9c44d434f8a0617e431f43479e6236a219ec40908550a9e2fe83d28523112c26e84e30b550926406880910d6)))) (q (q (ReplayFast.packedGroup 6 0x17c2006c59d15d2003421d8ad508320b1c7ac80070f862c543e28b0d0f762c641f18b110d0633044558bc3024216cc1fb810f049500362ce8ae90a9e0b1c7ac80070f861eec1f1878916220034519823702262b5467986a512da3e7429641139eb2001c3e18b150d06044a11bc7c50e4201c41de810f04963f8a089cf59000e1f0c58a87c5161a142c3dd8b1906f6345c36b866304c61a9c529400d96220b1c7ac80070f862c543e28b0d0f762c641f1895d00ee294c56a813316260ef400682370cd20fdc2f381130d9e24443908ef08b3b3d6400387bb16321f0c58a87c5161a25ac2e98561186e24dc49c893b119233144728ee118ba3484519807715aa3cfc64185ff079e2c443418eef18ca1bc40d245958d4a165c28e852c8533251c66e4237801a092a119c1e50d4e0cd41198237053209f463486128017122c3e7851d0015162e042808101f50aee394846483ff0cfc42d81fe81f3065c18880f7057603e22c0c245047e11922b7c6911ce5158e51985f71469098e2bf82628a93015445243dd87ba1d0c26f4537a07a2f32299c07b19463b5a296c43b1c01147e12c89fc89f7137c3da87b709f513ce19b84f287bb27441ee451585f6241c37c4513922a319a288c3b9121d06762cb819c820310ec4b686a51c0215344b481008a0b06540c7840c8a07021439f8fe689ef019c2f941d983b20d6227ac3d121aa2f9a279c0cd0b1627f2278c1b705b513964038b0489c7138c347899289c7297433f8b388203040402444cf8636133a26fc3d70a2913767c689fc89b716ec33444cb8676395a264c18f079d1316302879a897b2d3c62d8b30861f038c18788da895b1cbc44e44a3964a2c1c2fb8d85162d04ae09580d2893b0de486e449586de0b520aec33b05a9013e027815c87ff013c37b43f5809e0ffa124c04f07e900b6027802d049109fe016804f04fd0696027802d034911ae016804f0e091196027802d1f05113e0278d74834f00b40d3444d805a013c2c0443d809e00b46fe4437809e00b439d442f805a013c74f4413805a013c6f9440d805a013c70d4403805a013c83543fd805a36521e7c02d009e2ee21e3c04f005a411a1b6c02d009e0db21bac04f005a0dd21c3c04f070d0ee6016804f1b25009e016804f004d05c60168170833300b40cc43a3805a013c6fb438d805a35e2002c02d00090e2e01687ee86df00b43f34341805a013c5af433f805a013c40a433b809e00b44084339805a013c4054073805a013c0394325809e1fc217dc04f10190156027805485f3013c40442eb809e1fb216ac04f1009087e016804f185d086656083a31579083e52f8b311676426c5a141fd8b3a3b620fac2ef098a0baa048c6d509e227e2046c1f503fa2962019cae90bee2baa016c02d138500c619384a2805b00b401e89ce805b024401689bf0f0226cc01880331b0a1eec3e287c30f8e26dc4e989bb139619e413c8061126e06fc47c86750f061c8403889a1011a2674634831f05b6056c094cda9024725e412c9058811b1e044d987c3006200b44df89cb0cf200cc3e289bb0f76274c6c289b704f224dc47c86750f06268449e87fb1276239447786e90b861f1c4d382c703ae087c4cc89951892064a016c031005a02344cc8123133a1dec4eb8d850f761f143e187c7136e274c4dd89cb134e170c342830513d630da091c12313a61eec0484123824602446c287c5136e170c4dd4123811a26643c089b30ef61e0c4eb89a10f8a1f0c3e38123063e26ec4e589a7132a358438c89aa824702343e387c50f0226cc2dc804d02ae1e0c4d0408d811a02463bd89d6811b1e044d986a71852265424589d31b0a1f143e389b71376269c2e1808b133a30dc49b88c916d214744d7408b8ef20cd406a4075967a27a462f406f9b1229ca036c3d51a561eec6d4878c80d709641288129024612740344053962a1f3c58b4051953627b454840458bb6362a00ec04f003a38ec022404f80d601b4028806f009e014c510808d007a285c03a89df01220bd419a833f13c6276c10c8a1b0a3a33bc4ff808b041d086603a89df007a285c048833513c60cfc4ed82f5082627bc1bd82fb112a21ec61a851d13ed024628e82191406104c4f7803d142e01d44ef89f719de27fc2df82d513e615cc048903b140e238446f848b11922f0c50d8ef31dea30dc0558363206a278a16ac03d142e01d475089de843300f450b806b00da0144037804f00a608645104091884a01ac036805100de013c0298a210cfa01d404885bf0ae611a467d42d1a0ea2382166c5331b5104960928068843b0bac1dc82f283233c640ec8da882ab0c6c084c6a9099d03fe648808f83b227f203ac075142e01ac036805100de013c0298775144102363c089fa80eb01d450d842f0321022e045808d13ee16fc2bb862880eb01d44fd806b00da0144037804f00a61e04510407580d601b4028806f009e014c510821900d601b4028806f009e014c510840314060b44509806b00da0144037804f00a62884342808f01223d1c2e1807501fe40ec4718cc50ec20874084407594063d1c2e1815510c201d41688a1300d601b4028806f009e014c5108685012235843e388d313de1ba410e8cde80eb01d44f1806b00da0144037804f00a628841688a130d0a023c04582f5063e08840fc89e6843b3d1c5018155115a) (ReplayFast.packedGroup 6 0x846353833508c20fa411984770ccd036e6c286090f862c140508d970d4e06fc0ff80f90db6361430480a11b2e1a9c0df81ff01f21f0c038800d15fa17e42fe879718d62c140b982190f36259c1088939127a331448087fb1a661b0c0d98d05091a099456980db1f32213c42a8a3106760bec0cb82b1051a0dfc1f741ff85c61992050c1730422361400686090f8608643cb80a1058a01bc374867916ce0dec49b893912623c2c47788f9198a1ff46738bd11e3e07243c08afd0bfa0cfc45482630f0601cc43581730bea0abc0ff86750e423dfc731831484c7101c225866f0bd502860b98d85001a18243e18219014206fc0c582af03a6098c2fb8e031645098e57e80611609074e1b1836b05360fdc1e88be70e8e2f32050c1730f020b1c0b9864f0422361400686090f8608643cb85f515fa2c1463585fd0bf20284374867900c224dc49c893111de23e466287fd10da12b419f88531152062c1578c6906b20d8c0ad826303a6000c3f981b3062a1c842f582910ce90c567d487b907ee09ae1d4834a84c71e5c1308f3918da0e920c5c78302e505ee1aa800682e72c7c05c8b008253295405c8a5081f32c8458180b98bee36140064029807e0ab401480f881432c2457f8b0504f2227a014c82b067d0096006803d162d003605c818b01721f1c7f98b150052294c55f82b9001a2c3c37480b90f8a1e5c1318b0d12d602845748235188624e449d893d198a23943fd8c7d19d2142406c8025146503661888c8b021e3944721837d05d60a4c0b8402581721f145868ff3162a003458786e90142310c49b88ef0052294c55f800f14e20cdc5888bd1037e0b5c05c87c5161a3fcc58a800d161e1ba40508c43126e23bc0148a53157e003c53883370f2e08d45888bd1037e098c49c8cc518fa1c84464802505b602ac06481290acd02860148a53001a2c3c55f8ff3162a003c53880b9004a1e5c3e280a1027e033419b8599009a156423c8e9305b615347b78b92814300a4529800d161e3fcc58a800f14e20ae405c80250dd21f141318b0d14660284390810f06c60dac1fb83df01b22bec47a87fb1c860ea43dc87851c3a2f34546410f8b6a1e7206cc52106c619540df82dd019e01ec22f817b1a55028615c831518fa34641fb891b06c61fec2908e4307520d741ad8d2b0142094406c40259fe62c540068b0f0dd202e43e28263161a00a45298b1300e209ac538810f157e0ae463e8d19122624441b188ef10622f0c0b98f1318860cdc18f81bf0a3a28cc54682dd15f602ac012426b9fe601c458a800d161e02e43cb826300521f1c1e64263801a00a44428ffa84b705446c641a18dd23c1a065c363071e3e5c68c402983422c440658029046a1f1402942378f76014a014c02901962ba2014cb1100522c540e0c7c300a500a60d08b1903822c340148a33001a2c3c3748b111dd23e6456a41a18f7602e2014cb1100a6062c0148a71046e2b545e9858d034109563be8006846f3fec0068b0f046e1e5c2989067001a2c3c2c48e7715f508de0148a71046e00345878875162a40a458842378abe15ec5e98ad4805300a42bb8b0d03831f1405c40538ef6001a014c0bd001a2c3c3c4802915aa335c5d488df046e2afc0e08b1900a637943e88b0c846f003458780bd00522b5466b87d303822c62014c23716321f4c11b8b19017a0b1c077800d161e2afc1838c3d119e2ea444087fb11be00a412a87bb0fa218247104255957e0c1c3c4805312d61f448938ea1161a11c41948197151a0edc8388647093a0e3211bc0bd0a760706464893703821f5c61b8abe838300345878f67162904861988d610d4e30a4025826a801b003455f810f8f8e02e67ac8006801b003453880b9063e2a343c18b108207409c33184850206309c38d41038cc6121424087031c4502e605c8ad50d4a32340d040b98172032e58887810a3a2bea05cc45b001a29c47ac80070f862c543e28b0d0f760f8c57482350ae6021c52980b91466076c58840b99eb2001c3e18b1507c61eec0068a7108b6021c52982b916321f1411a8b0d0d36024c58983371622032c08183cb0cd237540df81df12c2043c36780b90f8a044c38583bd04b5043e3e18b150d360ae43e28b0d0e421ed47788e7312262a344308ebe82070f8c7ac80070f761f0c0068a7108b6021c58a8a5305722c643e28235161a1a6c0498b1301962c447f686cd0f6a1d0c00890ed01731e0c5464087810e079423082330096040c63c403993fa043c79b400d81722bec28e80391eb2001c3e18b15024228cc05c8afb0b223f6c52982b9001a2a3417b87bb16320dec3e28b0d12d62ba411a8c370d2a433c1ce8937127224ec49e81bf0382072c05580bf016e0ecc1da88c9198a23943fd83a3071a0fcc31f81871f5a19ec36b87910cc900e67ac80070f862c540908a3301722bec2c88fdb14a60ae40068a8d05ee1eec58c837b046e30dc34a90cf127a06fc05587fb07e6061c33d87910cce3d6400387c5161a1eec3e18121146602e457d800d151a2c6458a82f70b223f6c11b837b0a3a2ba42b98ad50d2a06fc1f18431087200e471a42378f8a147411a40398072095205cc00d017104860068a8d18aa3d6400387c5161a1eec0908b18801b3d6400387c5161a1eec58c83e3001a2bec0898a33024314747708ae8822701dc2c88f490a3a)) (q (ReplayFast.packedGroup 6 0x3403b87c714822b3428d87c31696184464682f506523e7418f8a6114fe0a0457b857716d202f44678da9106e1fec0798f911b5e035c1d4836306ca0bcc6988ab482b71ddc59e8e4701ee2ccc06287c51b0a323417a832b06520c7c5208a7f129a147411a8af70a8a11ca07bcb3d01ee18020a0cd851b52005c12c8b6b170e27e4367820309363eac6ff81bc81ef1f1c59e80f71c8d04e66c2813918d20b6c07c815b07a21c2c5e6820b0ba211b209ccf6f025239cc3da86d50d9e131c1414129836e082a07ccd8518d20b6c0ad8f7720b20e94486874304ee1fa436940f781f21e4406286ab159a2cf43528b3316961abc53086770f8a2c9c5a28e0f01ee0264489891b11de1fec32a81bf18d20b6c1b18daf085a290207cc791018a03e46d485270a3a04a43d987b50e8615bc17641298d5e1a9435587c502ea14bc7b781dd0daa3e0436740f9818a1aac5a58b3d0d5e1a9433b845b0f8a2c9c07c87210e5a1cbc0948ab507a22dac6d44129959a298453f83051666253415c834506ca360c86b887d17b60ebc3fb88930676088c6d78e5281f32b3406286af14c229fc18286a5166625343c8878f0d562d2c15c8b3d0cee1f14593898721121bb407c83f721ae0d946c183af075a21f45ed8cc511261d841f98195071903e615c813d0e1601240f88ce110be217443088ed11ee244c32b86751a461d8207bc071121503163e180c481b700fc07b40c58f8e2cf47238d850f8a036c062851d164e2b8c520857f046a2bdc62988c7226d036e06d8b4b15c61f145938d85130e2cf4094823515ee15cc09c80f9166644dc619851917521bac46f81a482732cf457187c5164e2d2c6c2812915ee1e045848235087e04e457185730d062ccc89b8b731866146446586eb198a3bc4234413987c61f1408986008253147430840f98c220f8c3e281130eed03160628a6114821f1c56687c5164e2b8c2bf8b4b1b0a2cf40ed8781046a147458440db8f8e2b32062c6a70c2230a452080c515ee1f146c282350f8e2c9c006808b14fe2da45d488df0f86314a062c6110d4e2f04194877681732d3c5a18b4916761c8c7c74095881e198a037c06f0f8e05ea037c7970432361430487c3012a04a410880c5126e02e463580db1b2e003c37480f900dd036e06d8d85001a02e42e1896f0f2e31ac303860b1932173c2e680c5126e225410c8095025218243e18211057201bc1bd83050b660e045b283eb05aa1b5c19d83b3075a0abc12583f681b7361405c879718d6031449b82190c12036c07cc2630f39036e04a8129043236143cb80b918d632642798563062200342e1896f0c0e182c2e785cd018a225430487c304220ae436d86f10f3203e416a83eb06760ea41d983ad055e0fdc28f85368173031449b8913112a086404a81291b0a18243e182110572003461b806f01b602e42fe85f912ce1e6c3cf86f10dde0dfc0e982d505d60abc0b983bb06760bf4235910b20e1036e6c28609018a24dc10c8c3700de2bf4131879e818b03143c08172818b086404a81291b0a18243e1821105721e5c57e8c6b018a1c841dd80db00de0dec1828c37127224f466287fb0ec218ec1f940db9b0a18243e18211012a0314580872115fa1e5c6358033043204a406d81d30f060aba06dc2b91faa252451885b915a63bc468a879e818b1e5c6c28c6b0c121f0c1088095025208642fa87b907520e7403780c503a6062c15740c59b0a18243e1821104320254094879718d6036c2fa87b907520e740378afd0066232415c8fd51f220fac1f78a3105fa18e427982af15ce3ea429c8419018a3aba019cd850c12086404a81290f86084415c85f51b2e003c374868f00de09943cd8939127a33143fd8d1319d21c843dc83a900662bf431d83ef07e2074c17e82ae8067361430485f5012a04a43e182111b2e1ba410c82650f3624e46628d130e421ee41d482b9127a1fec49887fd034200cc1bf814107de0bf409c82af1f520d341fb41a1812a04a46c286090f8608446cb86e9043209943cd8939198a1a3c67484b31e2100ce6c2800d0c1617dc10c86090f8608446cb86e9012a04a434782650f3624e46628ce905723eb468988ef0cb206840198e770a1a22fc460833b05d60a3c1be81cd04e106866c2800d0bee18242fa809502521f0c1088d970dd20864132879b1272331468987210f720ea43478ce905723eb4007806f11de0a445f181a108b60c44026813f0ac5099604a81291b0a18243e182110432365c007806f0f2e17d42de8c9918d6099439087b907520a440d082f50622158c0668559027e166435a84790a990a466c2860904c60862132cd850f2e31ac04a81290c121f0c1088219001e01bc34782b916f6098e0e98785055d036e6c286090f86036c108c4e51645036e6c2800d01b6169c04a812904221a140b94211812a04a410c8d8501f21b6c30487c300e231f4811891081b703e404a812904321b6c65a8939198a02640b9409582e61e0404a40a182a2174204acd850142365c353860904321e5c63580db04220b8c741866300de106461b8937119221ec04a82af1e92150c2af853915cd084606d8d85001a2bf42fc85fd0c121f0c58289670142365c0b9821900e203e436d8d2f126e24e443d8cc5120234146998ad3091a3e64518826300de07941084263832e0c1c31a8981079d) (q (ReplayFast.packedGroup 6 0x2894522895114ea15dc0cb868505721ba4022864701b21d72085cd2f0f3e30dc8798f7281cb025c08c87c7005a03f46c2800d0136174c2988c81027a042c07281a105e22fac07a40e586521e5404b8d85001a026c2e981d31dea24dc464853b01560d640ec82271732149c072410b812e04643e3802d01fa1ad45fc810a823300b407e80971b0a026c2e985310f2e16343e187c70f260464601810b128a06fc09e81d307ca04e42a89060827b2b245618b6f1571042e6c2800d0a62042c0d08a688217026c2e9853105e2042c85588cf0dd21fec7b990f08233025c3c987c30f8e00b42c6804b0f1e34b46d4410b9b0a026c2e9853105e2232449b8c42805b025c3e38531005a17c4018c0311b5100b604b87c30ae20cac60285910f8e038c07e8f99005a04f4683810b03c2045622187b30ab900b604b87c30cee3614006809b0ba601c42628605126e24e44988cdf11de23e4662890110da13f42848bff0eba38bc32a8f1104ce05a463e8a5b0d860dd40d985fd0b5a087c08c8115005905a63e18071158a292c56381d704262e0c5348675090e2f3422284fa81fb025c07e87c7022503f607880971b0a003404d816901fa35843e3831f06522b245158a6902462da456388c9126e3c0207ec097039a03f20d4c4491591067e17a80d482d303c404d8531033e05a42af8577026a3d2451281ab1472288c09181331475067e0e6809682d3026c07880970ba61e5c090804903261a942c681230206106429c88c9126e30dc7dd412186520352078c7c3012f026c2e98531000e39b404b877b0fae03c40908cef0e822b145888a7714b217ec64785411472044c595412181e2026c2e98007012e1f5c356877b0a6233bc3a08ac5162229dc61485fb121103c604d85d3000e39b404b87d70ef61e5c298831f19de1d045628b110bf603c435688751d4230a42af8a391916065c1c284d5194103c604d80070ef614c4736809719de2c442fd85d30fae2b143a0831f14b203c434f81131ac20fa46408a3915b63ae46458197062200fc06b82d081e3026c003877b0a6239b404b8cef162217ec2e987d7158a1d0418f8797165603c45fc8c05191a157c51c8385191503c618f85310cee1aac56d85f10ae610940b4894481db24dc498893b119221b4472853b0b5a322c733809d0181025e00387411cda026c00385310ba603b418f8cef001a17ec04b8ea11d4e0484043409799de0c7c3cb8183012e01345fc86b50fc20fe45f040ed833e24ec4728937119223bc0788e6d0136001c29885d319de00340f585fb190a03b4003832b180a19dc3bd8a5914ee368459586e91929067e736809b000e1e5c2e9879f033e1f841918474833f026c00385d30f2e14c43cf83631cda33bc00685fb1be23e4c23a8c3716d20d0c462828910da325a078ce6d0136001c2e983291d42067c0d48e750136001c2988cef001a17ec2e9853d190a03c447041a98f2e14c400385710b2233bc0f38fdb0c3d067e0038531127623940cf857119de39d40d48c84833f24ec47289371192001c2988cef001a07ac0cf85fb16d23214535411f813a04ec08f415f8a6233ba065ca65186e2a1204dc21901361e5c10187e08137026c53980cb03ba14c46c2800d1932057c3e38c21158228d45be8523219e157c4cf8a8e82bf026c53981dd019608645918a55163e048c5908133040d048e6c286a502bd026e86280cb03ba1a9410c87970246080c04d41238a620774065831f1ac201bc3528bf90abe08642dc8a350c9e2c8c22d896f1b0a1f1c0068c991582074c77a8937127224c449e88c910da1fec29c90f70b5616b420484af0156027409d842b05b6419445088a5037e295441c805505720c443788f2104e20fcc0b38349023d032e10c8b2303ba14c43cb8b1d0dd2092c33b86af14aa33bc58f90a9193208c460b8a8f063e1f1c56081d305721e6c5bd89370e4227344778bd1037e31a407c838f0196048c385829d041508c658e8b1f215208c4812424b963a2c7c854902503ba08c45fc8781183d08c610c8b230dd207745398e4f046224dc5b382068463163453988ef03ae267c52a42198a6233bc0ee82190b1a1aac3e187970fae092c1188a55191a0c7c539832b16fa28d47ce8ac10a62003464c80f5126e232443d853f026210640df81cf1d1e2c743b6866a84971f0c7b880068433271c74a421199de00320eec2030a622b041088a7303ba04d45be8cef0a62247c00641dd8422077459187c30a621e5c00389c70b221dfc54782310be108462988cef163e00341088fef00a507765608a7303ba2c745b3893711de08620eec1dd2176044c862421995ae2c7466c8b1e8423172456b8531042207743a785c915ae14c40438a5521760cdc4c789370f3e0d8c1ed82d683bb118c59481dd163d084658e8b630fd5080e2318c6e83bb43847278d850a6204d464c8ad719ca2c740ee81cd2049077651a8d85161a14c45398523040d073618f80d4837b02ac77a8363206a0b740df8783061506865398a7b144a29ac5368a75031716fc6088cfa82f71f44062415b8b8e1084283848d097d00ae7058535005504ae2868055118503160628cd282031f643eb845d025500e63e28d85020200e427b8ea317dd04062cb8100818b2cf4062860081ef077c76e81ff1ae21ee2062c15b01ee03143e28b271b0a) (ReplayFast.packedGroup 6 0x1604d80fd01e2024c163802d012e361400685d307ee00142b985770f8e01d437486f10dde032c4f080c11d5241542dc8ab8818324dc49888ef119221b407685ab0b5a386408e832505f2208c45180c1067a14fa065c835144d01d60498097000a157c3e3809b0aee0fdc01685d30a6201d46408a2714562f4c88b8a2280eb361400683f70136174c2988c43126221b42d6811b023a386449d88e51272331449b88c911de27c400285770ae603f404982c713c219dc076816502d2032c03a8e5d0c861d8c1e7828b033105a62e98165095e142429f8cdf0ec603041458821067d059626b84e119bd03b65ff895e8197024c07e89e10cee0cdc6c2809b0a62310c49c8901126e2324163802d0ba604cc29f80c1103a208c40f833b064a0aac1b98d1900aa11ac56d4075800a026c6c2800d13e2135c28483f70ba614c4621893110da16b408d811d1c3224dc47785770cb201d416a838d11663c4420484970e520ee203acd85013614c4621893711de196446480f101260b1c2e9837300ea2074060853f0812195413381c71a320e2c03888b70d76125a03ac6591e22195420481c706dd015671b9020800b025c3e383f7013603c404982c71b0a00342e980cb190a18fc1a7850900ea24dc49c8931119224044368bc70a7216ac2d68e190812047408d81330dd203b403886bb092e22e4002805481db174c498886d0b5624dc4648539081238645e380ed05aa22cc1dc849681db174c498886d0b5a04742d58937119214e42048bc706e6001445c8497043e3df2002c64f0ba624c443685ab126e232429c8409178e209400280ed038e042a099c4090856228445288b30676015424b8729047a1bc4361407587ee00b46c2800d0a621e5c7548e8b00e9032e47088df11922f0c43885390f36405c82a85ab08321b5c24384da813b1e0c56d409382ca05a407e802d012e361400687af0136174c0658a9312ee02745628c3706f60bdc8678ee1127224ec49e8695017e28e466288e50ff616443e18fdb0ae229647ff839d0572072c0c783b3071a024c0918b3700e21b6c3af4093958a296415c85d315b6255c2be857301260d3c21b40cb812e1e0c3e3802d12aa05a407e80970136174c62680cb150a164449b893912760dec3e18fdb119221ec66288e5152e35dc52382cb0d0a04cc15c81cb152a048c54382170ae63cfc0d28c6482d303f401680970136059407887c7204205a43c18a97189a2a145b78591001e2a1c3258a4682d3026c59c8ac516de003c7708adb14b2312451c4165805a340207ec02d1421037676a85ab0812152421540d9945a2dbc51b409d8f8e025a02fc5d318263212016c05f005a025c04d809d1f4e03742d080d9065d037606e809700be157c016806f0136174c3e38fbf1942065c072cf1d14710376016809701ca2f641bd80dc81cb36140e980dd8f8e3efa06ccb6f01b1027604b805f0abe00b40378d85001a026c2e985310f2e193c07e809d06c605942d180ef01ca321447088df01ba21c405585ad053604445ec8be706e20fda0b2c09b012e3614006802d00de017c2af864f01fa02742e9845b01ca1f1c7df81d3191e2f6207ec09700be00b429880d90b461f0c21440d98f8615c204ec5d31dea328449b89311276232443688e5178e14ec29c85ab0b5a0d3c25c8c85013a10240b2842b07fa228441c88b30676047c24b872904823e3a02fc02d00de025c6c2800d0136174c07887c701fa3bd449d88e501b2321402f80e501de15dc6458fbd141903960728781210e2b6a02fc09b0ba600b403780f1012e1f1c6c2800d01fa3bd449d88e501b224dc4778fa70dd2017c5ec816902fe1a520b4c05f005a03f47d381a10f2e025c3e383a107a23614006806f0136174c0788ef5126221b42d681111d0e0e9c09b8bd9126e23bc464893b11ca03640b4842700461ba417087af0a6207441e382d501ba24bc3c3899f1281017e04d85d3005a01bc07880970f8e1e5c6c2800d01fa3bd449d88e501b23e9c3748939198a24dc47787af0a620c7c5fc86770caa06fc16d80ab01ba24bc4cf8b01157a2944847805f077a04e20d0c09b0ba600b403780f1012e1f1c6c2800d01fa3bd449d88e501b21ba4498886d0b5a044449b88c911de2f9c1fb8e19023a06845ec8bf918d219dc65641a18ba61ba40b4802712e205fe32a82f51c5905a6374898519ce2c0207ec097005a1f1c078806f1b0a003404d85d30f2e0d8c07e811920323dcc5f381110b5a21b4162893104f104661b18d85001a074c63481bf021503f61b180970f8e01bc6c2800d0136174c08c88df01b203f464288c510da16b40888be707ee40641b5831f12a62ae208cc3631b0a00345e188710f3616ac2d686d7090e04445f39019202e2fe4634865f09b503f61b1806f1b0a003404d85d301b2321407e8b6906f628ac03b8ab881fb03f42bb8c8b0a7605fc53440fd81ca158429d80ab053629ac03b8a2481cb28c403b8ad281b306ac6458ac8805b025c3e1809702321f1c01680fd1b0a003404d85d30a621e5c072899f01b20c7c5fc89450cee06fc08581d307ca04e484b8da882172b245618061158903666c2800d013603645648ac3158a29a452581cf00c103666c2800d0136174c0858937127224ec49e88c9198a23943fd81eb21ce03641bd8ee121e2100451140d98ba6))))) (q (q (q (ReplayFast.packedGroup 6 0x22b45e18cc5186e29dc22b87c5163e0b8c2bc8e1515b629642858a1880eb12342e385aa80bf2b140018abb0a3a2e9202bc2591a56355c0d8402d805a1f1402ac0070efa0b9a016c7c5001b001c002cd1d0007000c3ec85310422001402f8003001a01f403a87c5000e00b449b88c90c3e001400187c5000e1724758848f1ce900b62e4802d000a017c001800d00fa01d477a84c520aa0d8c1ef8d7b1b51003603a805f005a001402b831f00aa2c1457f8ad302be1ba43468425001a3c342e4893711de23246f18c590a7d01d603a859f000501d6002805f00061f14134853119de0034016831f10c6001404380751b52041a043c02d0a620c7c002805f010e25140df80030f8a001c42f877b061501d60168ba91786062202fc7d50005015e02a80030f8a40fc003402d80061f1469280050346000a002c53104221e5c001859b0f8a001408087d50a6200b4069899f0a7a001c7cc86a50b4a172402b805f20361e6c65a86d70186307202fc0030f8a001c3cb8531000a166c3ea80d30202267c0168f991bce24dc43d877f150a289c1bd854680af364438f85c9017a413c07a90cf126e04b4545400580061f140028d2480a30144537405580061f1412a405195fe29440078abc805b2f4c0c1400580061f543cb853100060014677800d0b92166c3e28007005a1f646f88343186e0dec49b887b133e31246b18ee51f2500b63cb853100060014677800d0b921f140038df10fb20d0c61b893710f600b42b88a3d165e29740e78130805b101430f40058b361f145e987d50305000e01680f1218203f4049802d012e026c2e987970006001404580550ae62dbc02887831655015656c8a8716de0272002c0fd012e00143e38003013603c4049802d1b0a00342e985310f2e015409e86b513c20c0409a80d900a2065c22a83f707be0d8c3cf805f127a1fec87840558f8e0b8c02a8da9002e077c71a80651eee248c19b82d680ab36a412c86990d9e0a941064005805a40bc07880710006026c07e8093005a361400686db1e0224e4662892b0f062b6c5b785eb16561de44ab4003805a025c3e38e0d0126025c07e858d0f8e2f4c04d80f1005a174c001879f127224f466287fb000a16e4352830100aa152c02b8a39032e3ffa02bc6db0132427202ac3db03fd001604d85d3012e000c3cf8937119224f43fd8861012603f42c687c7000a2f4c078802d00ae14ec055805521e22cac5488e2f14ae0cdc34282fd03f2440c16d40558ba61e7c49b8939198a23bc37484e300aa18ec02f82f5195a0b6a02fc5d30f3e24e466280550dd224f43fd85310f2e0fcc7ff87551fa1015e2e9879f127a1fec49c8cc50c7218dc02a8a911c5e295c17e83f280ab1ba42718ce902c9000e04980050bea03f42c68bd30136025c6c2800d0bfa17e4078802d0f2e0d8c1b5837f06fa0fdc02a800304f21ba42718937127224f447788c9198a1fec47980570c6e050472e40578dd2174c29d804501560b541e782d906761d8c3ae82f50c760a4c1f84003812e00b404980f101fa00142fa836b07ee16341b1805517a6026c3cb8a9114ae0bf402b89730005015e2fa858d00aa2a445958bd314ae07e434287c71c5e15dc31b8a3702820cdc16b8761037e178a02ac58d17a616e4352804901d2114c07b8da88007024c07e858d06c603c404d85d30f2e000c02a853b0a7202ac20c82d9066e015c51b86a502050156001837d06fe024c04b80fd0b1a1f1c5e9845b0136361400680050bfa17e401688cb119e23243fb87fb126e3b5416a833b00aa0f9c81085b9144e28e4511808d0d0a092202ac05f066e015202fca27060241c2001c36b07ee0df41bf83630126025c07e858d0f8e00145e9809b1b0a00342fe80f1005a174c07781970602000c4678ba911921fec46f89370c8e1e6c1c6875920e20fc47ec83a91295000e07e858d01262f4c04b87c7005a03bc18080490136065c1be837f06d6116c6c2800d000a17f42fc85d30a7614e405884190006236443887fb11be191c27e838d1bc241c43528a908007174c00189391276240447286470a120c94099862a8007174c76a8f01064a0b5413f883f1166000c24b8e7a800b026c6c2800d0ba603042bb800508b601d4645819711c2237c65088c9178621c41bf837d178e14e413c80dc800b03040778093000a025c3e3809b01fa03c46c2800d0a62032c5628ab9027a06a402f83631b520d1c8508a008197026c060857701de024c04b87c701e200b46c2800d0ba6322c0cb88e111be3284464886117860d8c29d80ab037a40d45498a470e322a1a060c0c1005a032a061cf371b5103060498005013603f4078802d1b0a00343cb8591066e01d406080ed018609e43748939198a047432581411a260596523878314b10506390814100e104762e99043102d03b62e9879708b615cc1c28c848187030403a809301fa278433b83370b22001404b87c701e200b46c2800d01362b6432580c306c6344416b8f6f06b60d7c3db8fb90ba20412061ca911656295c0fc82fd1c5e25cc1a285d30f2e1e7c2b58937127224c449e814111922184662886d0ff61c8411085ad0eba3ce40218eab07e9030604980fd13c20cdc2c88005012e1f1c04d802d1b0a00343bc85b9094a149c02680651d5a030c0ef82d706c6017c8218da080eb025c3e3802d1c19) (ReplayFast.packedGroup 6 0x23bc66287fd11ca1e0457389e10b2204d433b86ad08c215c487c8aed17a23c2c72e86e918c21c843968c65037a190c2fa85fd0f720d041e783a910d2045c7318352837b065426441b39a4a0014003802d17ee35920d4c6c30b021b020d2c0c5000600b400283f71fe22e420d1c7bb1b1d06863c2809a833300b43f0418d932214cc75c4185805a44c40c24189857241da0c2c02d163e00b4062800315d614747274157805a42ec6c28025005a00141fb815702e629645808adb14ee28e42b4819702ce2ce43e780c50b8638fa0b3c74f0ca200e459541579b0a00b43c087c3160a1eec44541498a3a361400d802d0be21eec01a4113807e014c026802d02ae006c6c287bb0a3a00d202bc2b9000a0fdc3c48f9112920ec41b58166807f006c026802d000a0fdc5628b1f14b22ce456d850b0572015c089818514ee055c01f8a3911c2244c1888f91032e15fc1168949055a11fc1d78f551ea609d40a480cb0bf228820c2c02d14b22c7c562800507ee0d941828daf1ffe14ac51c411380ae00b400d8b39163e255c00283f7112a224c44b887b198a15f4038803f14ee40b40b081130076031201fc8611062015c56d8a59005a2c7c562801b009a055c18f8a3906160c440cb857f007e353a02bc02d00362ce452c8b1f158a00141fb8789197e015c0a080390d6a2cac0c2889317861b2c06d4185857200141fb8da31c8629dc4f08a38803700143e780c500361a7c0e087c3000e402c736800315de1614016800507ee044c5fc8a770fb6058444941358006153c016800507ee2aec5758a4f19de2b4469d8689179624dc49d893d106222b447287fb0f06026c2f88a2f026a0c4401f8447031a00a200dc7cf018a000c026802d000a0fdc28e8abb15d6293c6778aef15a22bb469d8bcb126e20c443d8d830f0629b404d8157063e04c451780d70035060e0dc910682cf059c06241818b2e1a94296417f8006036a01ac135018a08d4001803515dd05be3e7816e82f7237c0bac63f0c82142c4e440db8f76031203ec7830135001606d807d018a000c0028925013505a655d85bf1581059e3dd814080fb1eec03e416589f213b432640db8a3a036a0afc185073d051657f8ec915b1038602b800681b70014508407d800e001402bc77f013500166c28004801f018c0a890f4800b003c1e887c70f76001403e81751a5611b412c839f02a21a2c5e6828500ad001600289fd001e1f0c1e880db05e63fe46988c7702a20b0418640db801e1f0c1e8800501221c2c19580d10a3a03aa068cd5303023ea2048c1bb014234c2045cbab018901f64fe8004803715fc06d400f9a4a1474002c07d003603140018cef000a1f143e383d1046a2aec3e18af3012224f43fd80d10a9e003c536808b03a642ca007c00315762bac527800f06f62bb40898c4481a3006c06280031f8502460018c370f3e074c536407d8036003600680c480372eac3dd87d3003603440058192806b2aec5278af315d62b440ed8a2e80371f4c06887cf000a33bc012801b00e21eec003807d11d5006e00d858d0f2e05ec06887cf000a33bc01a87cf020636a47b68fe501c232f201ac70912ea07bc6d4852704b2127c6958fe51cf20ba4229855d13aa024200dc0050f2e05ec3e985f101a21eec7c38006800b33bc1949095000a1e5c3e780d10fa605ec34b87bb028a057c3c7816509163a84614804b02ce006c3d68063006a07b20b3c39304fa07b20b2cbab0009057e00287bb133e34940688192800b0314001800502431f0c0298aee800b031400180050f8a3f3a002c0c5000600145768af30dd2346c67782350f3624dc49d88ef11ca1f84062800315d633bc11a800515da1ba468d8abb06520f445778ce70f022b9c7508f6915a237941b34005818a000c68d8789000a05043e1812115ce1e0401c4005800a03120a2c0071a3a001c01287d301a201f63bd8003018a1f3c038817b163e2b1453b8b370bf616fc6478a3900fa000c0bd8b1f0b7e323c51c80c50f9e2ce45958817028a3e6452c415987ee2aca0a0c00716a104f6249848d092904ce282864682630bbc7b28eb8825b0bac28740598df60162057c37918a202bc01741258e26137c07186270209047629380a4820f0c741e88fb517ce174417641039b52096471841019cf23ea412b862081fb054418640f78a021cb43ad40f184ae1c5a077c31d179e428477b40ed872e0286050836080d7095c128806b0022126c250812481d3186c3f240e185420a946c6835b01420bca06ec0a106b503663b0875d04da12dc175409787a21cfc6dc80e102fa025a069cd850049032e6c28b1081873a3405c407380e61222060c0490b29027613d89fc81372a4c04d8a9b0f76196a04dc00315122a4c3c0851d1515025e0a18f3505e5024e3cd879f1e8209bc25d83fe811b0fac0b383f2811729b43898ae6810f0f8c03ec74102263592016c02d02f500e601c807795de000c8294039958a00e451c87bb0f8a2c7c6c28b11167a170c03e40398f762b142798a7716721f1458f8d8516222cf42e18c371276239401c852915b500e656287c5163e36145888b3d0b8613cc53b8c37127a1fec1bd895d16721a9428e80770072056203ec7c5163e2cf40018aef00fa15b45ab407d8f8a2c7c0cb800315de01f4320851d00dd01f659c800315de238446f88e310c2)) (q (ReplayFast.packedGroup 6 0xd600d8bd90066006c0168789006a15c4582877d028236143dd8832806b349401c8035117a19dc4ae803b1f360614016800507ee361401287bb018a01bc2e1805f02c232ac46f8911126e0514477878117e21ba47888ad318ca03dc211850b037a190a01ac0391f3634940c28035005a00141fb8d85004a1eec062806f0b8605840bd403b8066006c59c8a7700723e6c0c2802d02e62c0456d850b0ad2349400283f71b0a00943dd8e2b018900e6019801b000a0fdc01d85990ae23efc6928d85004a1eec062804b14ee296401c8305132e2caa025c185018a170c00d800520320fdc019857106562f2c49e87fb0f0229bc528805105720c141f98c3f030e02ac33d403b9f7e006c5ec803b1a4a415c01d801b009200cc0ab818101ca10a40c2800507ee0d9400d8daf112a21ec3c0902c80770124019801b030a00141fb8789160229bc5188abd14a22c143bd8365028236bc0ab8895030221ec6c18afe806b00d403d8a30806b15a402b403380661f0c02a40338f9e03140018120803700cc19b80350f9e38a4062803b00062bbc3c08ae71d82006a01ac033009600d40ce8134806b00cc0168005006a000c06287bb000e1dfc72d809a806b33bc0128033066e012c2d087950cee3e6471b803500e215c40c2800507ee2aec15e8aed021a293c3dd80070bf624fa025c03b0066012c4f08fc30006022a025c03b006a001433b804b009a031400182bc809b012c35a803b062e08dc019802d00ee021c003404b8cee1a9c0c28035006615c401d8cef004a012c3dd81b30065012e03880c51c1e000c2f58ad0807700cc016813f01fe0132019c07d0a3a00d4029804b1b0a00940388033030a00b400283f71902023c03f85f90bfa00ec2df82bf0b8a2bbc5688af112c62bcc33e86d9081a41b40d4403b805a00d40198053009636140c28c81011e01c401d8aef15a243e45788a2f15da2bcc116867d0db2144a01dc053009600cc03e817f0075023e0128ac515722aec0b48ac715862b2436c8c3280ff00cc03e8053009600ec01a8d85030a32043dd8025030a00b40628e0f046a000c7d888df00fd00ee28e803a80a701f402987cf0f86106c006407d80fa3492025c053066a00cc02586a707d208ca03ec053066a00cc01a8185005a361401287c31f7e1eec062806f0b86049c7078fb111be24442f481970c8215b403dc57f15a5014e02987c30066014c00d8d2480a7014c01687e1006600b403d803f02e6023a03dcd85004a00cc03e807b0f02044c582407b80a603140c285c300661e040898fbf15a6294438c8a3080af15b4516405380661eec003877b007e1d02019c03300ae014c18f896d19de05bc066405780661a9419a90b917fa0794677892d0199014e03e803300a600e4508800b0331014e3e780c5000603045774033806a061400283f700662b145958a3900a6026c65f82ff00ae296403d87cf018a1154065407b966e01c459c91130fc5015e19a8ea12009014e01a8033166e28e45958977158a0614016800507ee0c7c02990b91d4233bc5778173004a03342df8c8b0f9e23740388b390db20ee2029c31f16562b1401a8185005a00141fb8a5900a60314001860506d6043c57782b913ea11ba029ca59006a2cdc56281850f9e01c459c8057107500ce6c280250066000c11b80c4806700d40c2802d000a0fdc2d2807d063e01ec04e859717f219dc35580530f76031470785c302321e8449b8931127a23bc43687fb11e643c432a8653037e0b6c63480cf074a147413089fd006616b42d581af081212bc1b6409d863e00d40c28af1157628bc5768a4f019a1f3c0388af30db2344c02bccd500ad01ee03e831f0b4a42e475081a3019900d603d809d19de00d431680c5034a000c60d4035800a0fdc03d8cef004a02740c2802d013e320401a87cf018a08d40018abb145e0dac0cb87c3194203e62fd8006806b027c002807b19de02740c2802d006a00ec7d187bb018a000c82a8abb145e2bcc5688cf512762394116403b99de00940c28007021603e201ac09f063e01ec677809d005a218c2548131194600d401d8ed7014d042e2df8d1c81f306146778025000e17ec7538d1c813f0c7c03d8cef013a03345d5809d00f633bc18f80cd000a3a846b087bb0262039c12f809e819b00b400283f7018a08d40018abb06d62f2c49e87fb019a3a8464686ab216503360168003000a0fdc55d8bcb127623940c28a2f032e2f14037864080f70274002807b2172165c024851d0302033418f8bf9031a1aac0fa81b70376082416d8c69019e25e41ee8bcd01d627443dd8138819b147404d8783109901ee28e8bab00f5023e0c28ac514b22b6c59c8167147101ee28e8d2500f60c7c490407b8f8601ec04785850199023e3ca847d011e1ad2066c1bf0f863614012809d0abe11f4062802d00de06142e1800507ee042c82a836b12763284472819702ea06aa03dc2db05ae033c6c280051eee0e94290890d04ee06c403d409d805a06cc07c813f019a1eec09a809d009904d60668599066e1564016813f000a11e474882db1eb6153207cc1b31b0a009419b8185005a001409a8e291c6e3e642b887bb00ee031411a800315da1ba40308459037e03e209ac1b30d761eec00283f71b0a00940c2802d018a08d40018aef1576258c568836b179624dc49c89311276) (q (ReplayFast.packedGroup 6 0x1ee428e83cb209a0f5408182ce8073000c39e87bd169e1f2c565803f052e09cc31082c30f7201641d48a7d1d1a0c1c32e40339b0a1304273876f008d005600189830e7a1bec3668487007e193c6c286bb0e9e005401982df15ea00e45aa87bd169e012c3e588d510962b2c464893b012614e201cc6a11b0a1f2c01c84c109ce011e04a84a68073163c3b8829704e60b0c0238483090a114c448401580062c94570805100720052028c0030ecd012e0018d85004a128c5a78d810b55005600a8003153100fe37d8146802b000c3e58acb0e7a36145708b250f7a2d3c6c080150f723ea428e8ab315ea0dac3cf8937119214e420c904d2201005600187bd169e0b843e58acb0f5e260c2fa86210f6e0c3c143871314be29f4746879f19420c1400a8937032a063c44988df10f636fc31f84ff06760ce416a888d1b660efc79040398ae600d628e8af480671bec31e4015800636145e187c91b021e7a007c3d11b0a003c040803305e63fe414e835b06c202a40a880148067003c6c2808507a203b41298da9001e000c01c8d85010a0f4407682a11f52162c3e487cd053a1c2c11c8e1d1fd60c9c02a803f0711003e00183d1006a0d741b1800f1b0a00cc02580510472024401c803d169e2cc48728a5f00ae1e7439089371f5223bc310820f1fd6437a01ac0031b0a0f4400780330122012c0288239037205e42e88f0f00ca053c219805f006a3ea202fc00300723614012873f0d26438c01e8b4f00be1f3406140519b0a018c5f380510ba1018e1e88cc9064e38747d487211b0a012c11c803906c600f402bc003169e2d0c7be8b3080a3000c1e88cc9064e38747d48d850122309402581b902f208740a681531e1e154c39f81650fc900ce83f805101b9003e1e88d8505e600cc102907f00ae0b04054800f0029015e1e8803905da0c6c5f482f3040a018c114822b0f92015c0a18621012e01c407d40638e3a350c849405780062fa43e483d105da0c9c18d82f500720d141708fa90e421cfc0088163001600f474680031b0a00943d78b4f16862cc48728b3b15962c946c08a3f0f3a3df40cb89390cba2404146873700e500ce1e882f30072361402b871500c606ec019836102fa1d947d4406387a23c0a02fc003169e2d0c5988a5f164a29f469c8b5d1e79015e00183d105e600e46c2820b002e06ec698803306c20d8c04182c102fa12ac3e48fa90ed200f45a78b4316622cec52f84bd0cfe24dc82088ef08323cf43c68a7d0a3a3a942f784d280ab242c0018693007a015201cc3d100720bcc02b8d311cf20a74105800300720f4417980571a6239e414e825d00ce018c03b823905da002c18d805e80ef0f44179820b0456078a038c4eb0ee1017e5f4803e80af0f4401c82f300ae06ec14e835720fd015e02b83d106c2054401c82f31b0a017c10282c1002a02a202fc00300ae0f441b1803905da002c1fd803d16862d2452f8acb16761b6c24c405787a20d840a8803905e6002c386805700be01c43108ebb059901c601c806f9ff236a202fc7c907a20bcc02f820b054a162c7d4405f87a20d841798d85036e00cc0be8ebb0cc9015e00181510e1a1f24088836307a20bb4179822b064e0814112866b083236a44d689fd1b0a009464c879f126e24c4464886d0a72361c2d6403987a2361401c80a106b500e601c83d11b0a01441508fa900ae1f2402f4057800636141e8803900a20a8414e805706ba342c7d487e50c2e00ea02bcd8507a200e402882a11f52015c02fc5570b15015e01c8d85014a04441e88051053a1c2c1508fa90bea002c3e486170f9a148444d831d007a000c6c2802516862d2474688bb0c2a34f202ac0031db62d0a029c4110cd1014683f825d00c6174201cc3d11b0a012c129803880971a2c0194039847200e43e480d11b0a0f44048870b00960c7411c80390c361f347d487c90372093400880eb0a3a154c02685d71d4a059426684d10cd101365f390a11e61012e11c80390f921f340058003007f00f406140399b0a002c01c8fa90e4200ec07380110e7e00f40018b431b022d2465a86db170100ee001878c8073000c01ac6210f1900ce1ad80fd06c100b6113822f0e15006e00b83d50a4e43b4208866903ca258438582d309e9003600180e90f71002e0018926800f160c012803d00062c945658a3f14fa2d3c183894e800b1f74001c0030f8e001400187d300190016003851d000a35ca003c255000b1f1c001c003000e026c63d80070341000e003809b0f0614740018033003606140168cef15de00fc89d80250b7e16447ed807701f2205a001c51d0016000c0bf8aba800700d40058d85004a036c003809b000a0fdc1d580330036061400185c315e629b41ce8a4e806b002c3d780070136449c0628003124a0614002800b0f5e449c00d80c5203236140128883127a1fec3578007013600b445e878307c1002e07080078066006c00283f7006a00e400180c5007616344cf804b000e002c65c877b14ee2b145958a5920160d941828188809705fc01c403b807600d201cc03900962bba01cc035003600e422d81928077006c0c94039809600cc3c4877b0282013401d80390851013601a83291d421474568404b8a3a00d201dc149006900e652786850f76006c5368abb149e0c140198005018a0af409183c0806b349401a817f1f85) (ReplayFast.packedGroup 6 0x1ec01780af00df036c071806f0c4102be04280d300be16fc02b80a90a722ea446f87c100e702146458080805f01443c1804b08b6026c08c814101a601fc014807d0dbe1b7401d808500be16fc07d807b010617d42fe85f90f82020406d80570152065c29c88c51196233c5d487f7106e22043fd88df0c8e048447b80018eb21d5c000810d005e0de461a402f80ae065c02887830096050401c805d0226021c1888daf1f2203cc1b18369075201cc06b815905e60a1c026820a800302a402b80810a9e01ec03f872300720214413833b000202bc02e8113010e0ab41888f9103ee056410d83a9021606fc07740018676229c413812100ae065c2a780d300be16fc08f862f060e321c01780790002007410a844b0ce9047e02b80830226047c043412180ae017c04180bd0176044c16a80870676047e15683871b5d036e0718da9020a3fe43a584df0f7103362d486c7023d01962d585ad092610ac09d8548805300a408c87cb028100a601d851d0232050401487bd00f500a601d86d7013604640a0807f0dca033402e874f0072048402e807f0dca1b9c3cb808502320504069805f0b7e020404d803901061b5c025800f02b22f2c49b893b11922394091802901b6015c0548197191614ec32385f900c9036e18e83e901b5048e02e84cf0071048604280810d461a84038804b0053017c2b980870a9e1e5c06985bf05c2003c0ac8bcb126e24ec49e88c9106223943fd8539054e10647c680db00ae00a411684d91915033604280d300be16fc01c82c70076048435186a1010e0334038412181020dec01c8121010e022c6de8694824300e467e8da8819b02142b98081012e022c61b88cd0d2a24dc05f80b71192384406641198f5e0252085c39b07220b6416b90a10215044e01c805d021f0c6c06a410d8dbe1b7416a410b86be0a7c0c1410987223b145e790a105b20b7418d8f6e8137026c04a4107848e013a080c5bf1cfe322a07ec5d5220903a60ca818f02b902c608b815c8137193c08087bd013501a607e80e900d1008e058802281d305dc083406981fa023c034800b01d21ba404e40698dae004c0834065817604b2009c51d0f7e1f0406980690e860e7c3da85c121da039c176831b0252082c077801703761b4c06c8065035a004c0af40698c421ee47d484df1c6236a436685e7049e126c0348d9d137903f600387bd01f9041e01e810180fe01f436c803881fb181400540fb80fe1b6c03e40f98eba12dc3b040f786060a8c38940138b4a004a076c5a5061903ae2d28cba81b3169425340258a4a009200fc01f04fd008601080d881d300f401c40e58dc240aa070cd85020d037636e815a81b70c741e940d183fa11ea066c0210879008e011842e81970f1443940c986660422035c25900d5031601e808281870c2402840c1807a021a001c003094502e600180b8809f000c02740a9800615d2052c003224102860019100813f000c877409d8006438a04dc00321c9025e0018e8c812b000c6e0409380062f5a048c0030ac9023e00188408117000c72540878006297a042c0031649020e00189828103000c565407f80062d0a03ec003169101ee0018b4e80ef000c3f2407180062b82033c003160d018e0018b5480bf000c57a405d800629f202bc003147d015600186b880a3000c59d403980062cc201ac0030d6500ce0018b58802b000c3ef800780061e3401e80031b0a1f243de8b4f1b0200545988b25000e00cc012874f00722acc5e58937119201445708cfb006901460018b4f1b021474001845b164a2acc5e5893b11ca24dc46489311676260c57a8d9f006215d451f82a7008a14e477981971916107c05d80b100b6191c2fc88bf025a0cec1b7823b038e07ec40c403980061cf401c85f500a100e6001873d007236143e487bd169e36040288d85004a188401f82571dc60d8c36881110f3e121c31885ae800f1cf4003808501020b3a003c73d0c421ee4003805509be012a02ac003007200cc1f180150e7a114c27784e90d6e1b443b882730a05001e001873d0c42001c028cfa91b3d001e028873d0c421ee401c803307c61ef43e4801500aa04bc2938e271b523dbc12786cd0586001c28b877080ab1cf43dc84df007200cc1f1873d1b5238c4366824f09ce140a028c0030e7a18843dc83a900721ef43e4803307c600546c280250d6e36a400b8f6d0d9e1b342f381bb000e0154071803d0006297c51f831100a101566c287b909be0ea4012810505de0bd401e8050800f18843dc83a91b0a35bc0978443094e163c0328f771246001a01cc0030f1a000c02a803d1676367c00180391566005459886fd0dae00cc02b8a7d00ba00c452f405988a6137c1794057863a032418184f11b51015600187bd124e000c6c28025002a1f2401986d70072015c02a86fd026e1d3c02385c3126e24ec49e88c911ca1fec01e898316622acc59d8a3f06d6065c1f7851d0aea2bd432086471dd20a9c02285f900b604b445f82a90675015e00190e080ab1cf41d484410f7101460018b25169e2acc4a78a3e8097000c6cf40479e4a34bc554403980061e3400186fd0e7a00e46cf403f8c421edc69b40399f52040412d86208067000c01e901c802b1f2401e873d00a21104001873d164a01443e58acb002a28fc0cb86fb0f7a2d3c6c28d810d9a00cc01c87710d42)))) (q (q (ReplayFast.packedGroup 6 0xa9c08c87fd11b9009e04a8013011e00f4040801f02b20d9403f800101a600a402f804b005e02142df807d010600ac44988df069e01ac02188cd0226009c05e838d021a091c02b80d70bea000c02988fb01b6037403840438102007404740278b7e0d3c1b28083119a044c05b8465071a104c027802701ad00ae06980850b7e020c5d488fd01da37ec01583ad08ca019200fc095007a00a4025802f010a01f404080190026023c00f891100860f44040808f060e01b2021c029012a034c009808f007a020402f807d009600bc0428019003e24442df804307a2233405e806d80ae01fc0008051007602647b4808680d7034c03f8001010a16fc0ca80ed017e399c46288cf11f6052c2d480659a660142013c41d004d007e327805f01a62ea45b48057003e2f6c1e88a1d010e3da401d401f81a616fc5d4853b0a7203b447e887100860f441a2807f0002020c00f81af00d617f40c782a700ea16b447188e900ca04440b58cc50ff6142c23f907f07da021c17a885680d7034c029823904860d8423286488087034c03f80010b7e020c1b1837906ee2f9c73c81110472010c46f82a700a623fc48189051192212c6fd853b0b6201ac1648465036a07ec028406b827a16c480686c480a71b0c15d86c48087034c43888fd0b5a17d463686c280570d942df8ba910de21c408c834b047e091c122821f0bf2104a013c8c91089007e5d4853b0a7237ec43880271bd6007a013cba910e237ec29d838b027a20f473d40238032352c7098701012a0f4402980231a5603fc75a4023814e0bcc1158960803302540098029005e00f400c87bd010a017c2b9807100c602a42af80390102023c03e80510066008c42f8911009600c407180870116073c15c821b00d207c402c81148047014402f80630152020404788ed009600c40158086803302543de8018803b022c18380c1003a015a00cc03d0026023c0408019060e015c04580c100960076018803a803300a40698013011e00f40408039005e0214019804b00be16fc013885f1126237c488803b0046021403e80d30b7e0d3c04082a700a201ac04183cf003a006417c82eb00ae200c2358403008600c404381cf044501ae375842720f2047a00ec0c703a20ddc5d140198b7e065c05e8019031601e462781cf003901a60008eff00fd009e04a802901a6004c047803d010200e401780850066012c02f85bf17522f6c0768dfb0a72113401386d700020b2c1b1836502b201365f38e7900da01ac1cf86cc804702fc1bc88cc8027004c014803d00be0254025802f0152018c04280e30e2603dc2b984df0c4204140384013812a00ec011804b009a1c04009404d807a00a404a803b0046012c087808700a21ef403e80d300be1efc04285bf0102020c000807f009a1c8c04c81591226244407788c911fa17e42fe853b0d861b0408d8247048a124c05a804e804700ec04a80d3005200f402f808101060b1c01c802f010a16fc02587bd00d2042403e803300a2056405d80130e0e1ea409b8fb501c2015c043810b11c2237c47788c91e9e250c32a853b0386008a085c3110572065c2df82a70c8e042c63e8f451236069c720410b8a121cbc235838d089e250c5dd8dae8177034c04285bf00a230cc038807d0102020c03f87230dc6042c0ca83690176015c07b862101b5042e2df810b11be237447e83b90bfa06a2085c5bf054e0d3c08540bb8b7e045c07e80bb023b2324407410b83520f3c83740e186360b64070900881df1c8c288809881c302ac0df853b11e21952051d06503ca014c051404d812a1efc014839107a2038473c8be7009a042c07781830dfe0a742c5811d05e5042604a802907220f440708108804703f401140ed8b963dea044cf85072a10e404480ed08d900ae0e7802a81f303e40958760823f109c726411b8106000403f87230351046608d8fa482270eb472c40e9847209aa06bc0e90c8e19142e282eb01ad0436320863f069e142407441018926124402740ff89863e12009c177002503ce18d851d13fa03fc10281f481af17f41a040cd84ae1d14367409b8bd6026a059c0830676013c05982d481371f3404240738d0a1a04043402f8f7e0252000c02f000203ec03d87bf012501066d48066805f02543e48001800200a628e803a800301fc028802900fa1c8c04d80fb00f604640a080d300720214041805f0b7e00ec00080710d0615cc01787c10102012c0718073175214e429d84190082238c6628ef1015f00c404340418e4616fc341857300e623f4438850b0dba1b7c36b834f054e321432381950a0a03a40de82d51226246c41c88ad11f203342d886bf015e119c33a81f7008102be33982950cc60ea4115805480e7142c46f8911069e04ca017c07d0f82015c042850b01a6017c2df8051010208b438c88e1010e23245b481130095000604d81190282034c03f8051005201f436f86dd0076021402f85bf0e4603ec03d808308b6012c3c1802f00de015c05487c1010201cc0cb85fd0bf202bc06b853b118a232c4678ba911ee1fdc41b88810ff6237c000864681af034c2fc85fd00ae017c2df80830176048416a82f9112620e419d88a311fa033421584930b6102be069805f0b7e235446c88c90ff6048429d4073810a017c2df8083010201cc08088df10e20192017c04b02320504014803b01f6) (q (ReplayFast.packedGroup 6 0x7604d80708037025402580370086013c011806e802f012c01e809500a201340208007000200f4005809501a61f3404285c30792013c01c803304f224ec78888e50832005c01a803b0016001c01e80d30b86038c073805700920e7c3dc85f50ab615546e3848100e1005e04a83c9009a33246d4803a80232dc42f280470a99001e04e8001812a1f2401d804b007a002c04a80070002034c028807f0a3a009c017893912021cdc49e87fb12762394498886d0ffa017c00880850b860204001801f003a05640438057005a0dac18882ad1292065c153865d0566031401e80170926119408b814b06a202b408340178b620d243624011809600f40058095000e00040288039010a00a402f8ee900e2000c0ac8011004200ea008c03d0016031404a80070002014401c8085004e00a402f8ee901a601fc2e1879b1272240439b893b11ca24dc46480810e9e015c016819701fa0114153805b035222fc39c833a801b00ac008400581a603ac1e88007019a00144b0800d05e60e7c00d80a6802700946d48103002e01dc0098eb4800b028c00240779f1a001203ac4dd000901be0c880048037006c002406d81920012035cdd50009019e0aa800480cb35440024037806e0012031d0650009018681b800480bb075400240599f6e0012029c90d0009013e5de8004809b0c640024047819e0012021c32d000900fe18d800480630c74002402d8f9202a2015c00503222342011c0f3000900860928004803f043c002401d800a0c7406a4015875e3c52002c04b000a00ea007c0f10019001601e8051005601f400e800f012e0204002808f01a6147400a805f01ea24dc43d8021033e007a010c073006230d402b401f800a008c30b86330056003c01e801d011e0204069851d00be03d449e87fb1272331449b887b0b9201f404b801f186a1a5402b8031010e0ae41ce83f3011a0ea40cd87b9108e1c8401040238056003c00c4005801e00ac002400f807a003c3e68092801f00ec011800f0096067c04a4023807a021404a803d00ba00e4015807d01a600740288061039e021c00a800f00960f2417a8cc913f9003e04a87cd009600f4028809501a600ac03e805d0106007404285c3001e03ec03f80031a5e02943918159127224c41b889010772008c69987370bfa091411f8247091a124c059400f807a021404a804b079200ec069805d003a010c02b802900be02a476f802d06c6003c695803f0dfe080410583130021010e1e48db6805f34bc3cd85c915d5003e190885700060f240078621040100ae017804b012a0bd40158027007a030c020c78101aa019a017c0950f9200f404a808f005e015c00e80070096000c0ac83710076000406980850b861e8c49b88c91b8a147402f402f8f9200f4025803b0f96020400e8007000605640b0889306e20144000807f0106034c04280471d66170c6ed8937127224c4464887b12021cdc28e805f1bb206a43378739015e0cfc05b81f3143a0e2c1d184650a6a102a016c01d02b2017402b8ecd00bd00ae0148014801f2fa40658e328007000c007400d80060032011c0030171002e001800a800b000c002401d800601ea00cc00300ed005600a803d0072017403e809300660064025800305ea01ec02f80d30b9200e402886e90f3624dc47781d7010e00ec00e8081060e00c402b401d879233246d4401980fa000c03d805f01a6172402886e900ba3c443cd893711de23245e881d7078e021c052804b0032025c759401980060f0c03d80d300be3bcc19087cd003236d40544015807a017400a804b004e00740404015800600f403d805f004602142e9805d0072020c0138081012e005461b807f12722404069801f187e1a5405b83c703920744072813d170619b402840278f960252011c7c90129007e1c185dd017e30fa00cc08500be018c6d24003812a1f0404a87bd0006157c00c809501a600a4025803d00be00bc04280a900c615cc07180710062008c380801e804700f40018029005e02a4031804b00be02142b9807100de025200fc11508a201642298961037606dc3698e130027130c06c4003812a1ef401e808100fa1e5c014809500260064327804b005e007c38080850046009c44988df1222000c069805f10be023c0ac805100560bd406a803a80570adc2df8365119a0fac05e83a900ae0adc3c0806701c63da4179808700e607c40e5821a8007034c047808100be02140ac802d06ca1aec2df807d0106000c28a8509097612c47a98dcb0c7e14e40c3819700ce17d4462805701c61ff443685b10222057c36780e90f71000e040805f010a0564016805100fa007404285bf010200ac1b28083119a044c05e838d021a015c21a80af000500b61b285bf032a03b405f81170239009e04a8013011e00f4040804b005e021400f802302b20d9406980190e0200a402f85bf17522f6c43885390832136c7098487037e16ac165819f0005008e02880190e02025401483d11a8a01341ca80230cc6037c1e58eb50f020102011c09500321c0402683d11a8a008c00980d3005200b402a8299011207a42e080ea803f034c014803d00be012c01780850b7e01f40408013011e000403f801f02b20d940158027056e013c449891100860fcc1f58197075201b2027c23f056e0d945d4886f11fa210c6fd834b038a0eb408086c48057) (ReplayFast.packedGroup 4 0xbcc17a888680270ad430b80d5059e1ee417288d0800b0004005803d0022025400680170dae03ec00c81590026001200cc0010016001c01e801b0c66005c040800d01f6019c04382b900a201cc04a86ef0de21b5c069801100be17247548939126224f4662886d0ff6006401d803d00160314003876101020dac069845b01aa008417a80571ca2044c1f582eb01f205c426b85aa8033001c00580c50b921c84396872f0d9a121c1cc85ab02da02c2008c007001600f404a800d002e020402880670876021c03982b9004600642c9801100d224445e1800300390046035801100e90066000801880471b5c03a400d8076000401980d3001a147401e800b000e00e402f80a10ed500767928158801b00ec000803d0016001c0068087003600d404980d300721ba40198017010200842c380490a3a017c2e4879b1e2224e420c8cc522361212006c03d0126006c01d8009803a00fc0108023001a0f64004401d87ae016200dc0010032005e0258017012a00ec02680d4802f00ec0058007000200f40198051002e01fc39180fb012a034c00e804b00360254027802101ce01743e6803d000e002c0008087006600e4028801700fe1c8c07d80d3010a170c66f90c309fa106404f401b8016001c01e8001012a00cc028801700fe1c8c07d80d30036))) (q (ReplayFast.packedGroup 3 0x172400b80050f3624e466289371192003404080510036004c03f86c9010e018c03680090156024477940138016001c01e801b0c66005c040836b012a034c008805f0b9200143cd893d0ff624e466289371192116c006805100ce021c039908f19d212b4390872d002603ac00c801d00ae02441888015096a132a00ec007001600f4006870300220254069800500a2005c02f85c90f3624e4662808100ce021c8478721002603ac0398ce909fa00c40308eb900a640e4330841501a10066003800b007a0014028801701a6004402f85c90f3624e46628081001a019c043908f0e420ae449e87fb0d9a258420b80a71d72) (q (ReplayFast.packedGroup 1 0x1c000800d002e0204028809501a6004402f85c9000a1e6c49c8cc50012056400183d100ce021c8478721001d0026003803d00160254069801100be) (ReplayFast.packedGroup 0 0x4b005200ec00080950006003400f8da900aa0192001c00b007a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464782 : (runProg 6 (evenMask 217) (s2464782,get4 s2464782 0) p2464782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  intro h58 h59 h105 h115 h122 h125 h128
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464782 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3352,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z924,Z3998,Z924,Z924⟩,(R u128 Z1633 128),Z2388⟩,⟨⟨(R u71 Z311 71),Z3570,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1100 70),Z4062,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1849,Z2652⟩,⟨⟨Z567,Z3806,Z567,Z567⟩,⟨Z1383,(R Z4126 u115 115),Z1383,Z1383⟩,Z2017,Z2784⟩,⟨⟨(R u71 Z730 71),Z3932,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1499,Z2242,(R u59 (R u57 Z3013 57) 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3415,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z976,Z4014,Z976,Z976⟩,Z1704,Z2420⟩,⟨⟨(R u65 Z399 65),Z3632,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1152 71),Z4078,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1890,Z2685⟩,⟨⟨(R Z602 u5 5),Z3859,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1406,Z4142,Z1406,Z1406⟩,(R u121 (R u105 Z2098 105) 121),Z2806⟩,⟨⟨Z778,Z3949,Z778,Z778⟩,Z1529,Z2269,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨Z162,Z3454,Z162,Z162⟩,⟨Z1015,Z4030,Z1015,Z1015⟩,Z1743,(R Z2458 u64 64)⟩,⟨⟨Z442,Z3690,Z442,Z442⟩,⟨Z1202,Z4094,Z1202,Z1202⟩,(R u70 Z1935 70),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u6 Z647 6),Z3881,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1422,Z4158,Z1422,Z1422⟩,(R Z2143 u58 58),Z2841⟩,⟨⟨Z847,Z3966,Z847,Z847⟩,Z1561,Z2331,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3510,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1057,Z4046,Z1057,Z1057⟩,Z1812,Z2586⟩,⟨⟨Z507,Z3760,Z507,Z507⟩,⟨Z1322,Z4110,Z1322,Z1322⟩,(R u7 Z1974 7),Z2758⟩,⟨⟨Z682,Z3916,Z682,Z682⟩,(R (R Z1480 u89 89) u125 125),Z2224,(R Z2884 u64 64)⟩,⟨⟨Z882,Z3982,Z882,Z882⟩,Z1586,Z2363,(R u128 Z3314 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3375,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,Z4002,Z935,Z935⟩,(R u1 Z1647 1),Z2394⟩,⟨⟨Z315,Z3602,Z315,Z315⟩,⟨(R u7 Z1113 7),Z4066,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1854,Z2657⟩,⟨⟨Z576,Z3817,Z576,Z576⟩,⟨Z1388,Z4130,Z1388,Z1388⟩,Z2025,Z2788⟩,⟨⟨Z742,Z3936,Z742,Z742⟩,Z1508,Z2255,Z3052⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3424,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z982,Z4018,Z982,Z982⟩,Z1715,Z2427⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z3645,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨Z1165,Z4082,Z1165,Z1165⟩,(R Z1901 u69 69),Z2689⟩,⟨⟨Z618,Z3863,Z618,Z618⟩,⟨Z1410,Z4146,Z1410,Z1410⟩,(R u121 (R u105 Z2106 105) 121),Z2810⟩,⟨⟨Z789,Z3954,Z789,Z789⟩,Z1534,Z2291,(R u128 Z3199 128)⟩⟩,⟨⟨⟨Z188,Z3472,Z188,Z188⟩,⟨(R Z1025 u5 5),Z4034,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1754,(R u128 Z2469 128)⟩,⟨⟨Z459,Z3710,Z459,Z459⟩,⟨Z1286,Z4098,Z1286,Z1286⟩,(R u70 Z1944 70),Z2730⟩,⟨⟨(R u6 Z653 6),Z3902,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1442,Z4162,Z1442,Z1442⟩,(R u105 Z2152 105),(R Z2854 u115 115)⟩,⟨⟨Z854,Z3970,Z854,Z854⟩,Z1567,Z2335,(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3519,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1073 6),Z4050,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1825,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z521,Z3764,Z521,Z521⟩,⟨Z1365,Z4114,Z1365,Z1365⟩,(R u71 Z1991 71),Z2764⟩,⟨⟨(R u7 Z695 7),Z3920,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1484,Z2228,(R u128 Z2893 128)⟩,⟨⟨Z892,Z3986,Z892,Z892⟩,Z1604,Z2368,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3382,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z951,Z4006,Z951,Z951⟩,(R u105 (R u65 Z1675 65) 105),Z2410⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3613,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1127 7),Z4070,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1866,Z2661⟩,⟨⟨Z580,Z3827,Z580,Z580⟩,⟨Z1392,(R Z4134 u115 115),Z1392,Z1392⟩,Z2042,Z2796⟩,⟨⟨Z751,Z3941,Z751,Z751⟩,Z1514,Z2259,(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3434,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z998,Z4022,Z998,Z998⟩,Z1722,Z2432⟩,⟨⟨Z425,Z3660,Z425,Z425⟩,⟨Z1172,Z4086,Z1172,Z1172⟩,(R u6 Z1915 6),(R Z2694 u115 115)⟩,⟨⟨(R Z628 u69 69),Z3873,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1414,Z4150,Z1414,Z1414⟩,Z2117,Z2814⟩,⟨⟨(R u1 Z795 1),Z3958,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1538,(R (R Z2301 u41 41) u61 61),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3489,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1039,Z4038,Z1039,Z1039⟩,Z1774,Z2560⟩,⟨⟨Z469,Z3733,Z469,Z469⟩,⟨(R Z1295 u58 58),Z4102,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1951 70),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z667 70),Z3907,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4166,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,(R u105 Z2197 105),Z2862⟩,⟨⟨Z863,Z3974,Z863,Z863⟩,Z1573,Z2340,(R u128 Z3302 128)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3531,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1079,Z4054,Z1079,Z1079⟩,Z1836,Z2613⟩,⟨⟨Z540,Z3780,Z540,Z540⟩,⟨(R Z1373 u123 123),Z4118,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1999 71),Z2768⟩,⟨⟨(R u7 Z706 7),Z3924,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1488,Z2233,Z2908⟩,⟨⟨Z898,Z3990,Z898,Z898⟩,(R Z1612 u64 64),Z2378,Z3327⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3388,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z970,Z4010,Z970,Z970⟩,Z1693,Z2415⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3618,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1142 71),Z4074,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1880,Z2665⟩,⟨⟨Z593,Z3831,Z593,Z593⟩,⟨Z1402,Z4138,Z1402,Z1402⟩,Z2061,Z2802⟩,⟨⟨Z760,Z3945,Z760,Z760⟩,Z1519,Z2265,Z3178⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3441,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1004,(R Z4026 u115 115),Z1004,Z1004⟩,Z1731,Z2442⟩,⟨⟨Z433,Z3670,Z433,Z433⟩,⟨Z1181,Z4090,Z1181,Z1181⟩,(R u6 Z1923 6),(R Z2698 u115 115)⟩,⟨⟨(R u6 Z635 6),Z3877,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1418,(R Z4154 u115 115),Z1418,Z1418⟩,(R (R Z2138 u41 41) u58 58),Z2819⟩,⟨⟨(R u65 Z824 65),Z3962,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1549,(R u105 Z2315 105),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3500,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1048,(R Z4042 u115 115),Z1048,Z1048⟩,(R Z1798 u115 115),(R Z2567 u58 58)⟩,⟨⟨Z484,Z3741,Z484,Z484⟩,⟨(R (R Z1318 u89 89) u122 122),Z4106,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1967 7),Z2754⟩,⟨⟨(R u70 Z674 70),Z3911,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1468,(R u105 Z2211 105),Z2875⟩,⟨⟨Z873,Z3978,Z873,Z873⟩,Z1579,Z2345,(R u128 Z3309 128)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3564,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1093 70),Z4058,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1841,Z2648⟩,⟨⟨Z553,Z3787,Z553,Z553⟩,⟨Z1377,Z4122,Z1377,Z1377⟩,(R u71 Z2004 71),Z2778⟩,⟨⟨(R u71 Z723 71),(R Z3928 u115 115),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1493,Z2237,(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨Z907,Z3994,Z907,Z907⟩,(R u128 Z1623 128),Z2384,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3353,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z925,Z3999,Z925,Z925⟩,Z1634,Z2389⟩,⟨⟨(R u71 Z312 71),Z3589,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1102 70),Z4063,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1850,Z2653⟩,⟨⟨Z568,Z3808,Z568,Z568⟩,⟨Z1384,Z4127,Z1384,Z1384⟩,Z2019,Z2785⟩,⟨⟨(R u71 Z732 71),Z3933,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1500,Z2243,(R u59 (R u57 Z3014 57) 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3417,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z977,Z4015,Z977,Z977⟩,Z1705,Z2422⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z3635,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u71 Z1153 71),Z4079,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1892,Z2686⟩,⟨⟨Z609,Z3860,Z609,Z609⟩,⟨Z1407,Z4143,Z1407,Z1407⟩,(R u121 (R u105 Z2100 105) 121),Z2807⟩,⟨⟨Z784,Z3950,Z784,Z784⟩,Z1530,Z2271,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨Z163,Z3456,Z163,Z163⟩,⟨Z1017,Z4031,Z1017,Z1017⟩,Z1744,(R Z2459 u64 64)⟩,⟨⟨Z450,Z3696,Z450,Z450⟩,⟨Z1210,Z4095,Z1210,Z1210⟩,(R u70 Z1938 70),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u6 Z648 6),Z3896,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1427,Z4159,Z1427,Z1427⟩,(R u105 Z2145 105),Z2846⟩,⟨⟨Z849,(R Z3967 u115 115),Z849,Z849⟩,Z1564,Z2332,(R u128 Z3295 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3512,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1060 6),Z4047,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1820,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z510,Z3761,Z510,Z510⟩,⟨Z1353,Z4111,Z1353,Z1353⟩,(R u7 Z1976 7),Z2759⟩,⟨⟨Z686,Z3917,Z686,Z686⟩,Z1481,Z2225,(R Z2885 u64 64)⟩,⟨⟨Z884,Z3983,Z884,Z884⟩,Z1587,Z2365,(R u128 Z3315 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3376,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z947 u115 115),(R Z4003 u115 115),(R Z947 u115 115),(R Z947 u115 115)⟩,(R (R Z1661 u41 41) u49 49),Z2395⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3608,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1120 7),Z4067,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1857,Z2658⟩,⟨⟨Z577,Z3823,Z577,Z577⟩,⟨Z1389,Z4131,Z1389,Z1389⟩,Z2028,Z2790⟩,⟨⟨Z745,Z3937,Z745,Z745⟩,Z1511,Z2256,(R u59 Z3061 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3425,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z986,Z4019,Z986,Z986⟩,Z1716,Z2429⟩,⟨⟨Z421,Z3653,Z421,Z421⟩,⟨Z1167,Z4083,Z1167,Z1167⟩,(R Z1904 u69 69),Z2690⟩,⟨⟨Z622,Z3864,Z622,Z622⟩,⟨Z1411,(R Z4147 u115 115),Z1411,Z1411⟩,(R u121 (R u105 Z2107 105) 121),Z2811⟩,⟨⟨Z790,Z3955,Z790,Z790⟩,Z1535,(R (R Z2297 u41 41) u61 61),(R u128 Z3200 128)⟩⟩,⟨⟨⟨Z189,Z3477,Z189,Z189⟩,⟨(R Z1027 u5 5),Z4035,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1768,(R u128 Z2477 128)⟩,⟨⟨Z460,Z3712,Z460,Z460⟩,⟨(R (R Z1291 u25 25) u58 58),Z4099,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u70 Z1947 70),Z2736⟩,⟨⟨Z656,Z3903,Z656,Z656⟩,⟨(R (R Z1450 u25 25) u61 61),Z4163,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2154,(R Z2855 u115 115)⟩,⟨⟨Z856,Z3971,Z856,Z856⟩,Z1569,Z2336,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3524,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1074 6),Z4051,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1827,(R Z2593 u122 122)⟩,⟨⟨Z522,Z3775,Z522,Z522⟩,⟨(R (R Z1370 u89 89) u123 123),Z4115,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z1993 71),Z2765⟩,⟨⟨(R u7 Z700 7),Z3921,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1485,Z2229,(R u128 Z2896 128)⟩,⟨⟨Z894,Z3987,Z894,Z894⟩,(R Z1609 u64 64),Z2372,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3384,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,Z4007,Z952,Z952⟩,(R u65 Z1679 65),Z2411⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3615,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1130 7),(R Z4071 u115 115),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1869,Z2662⟩,⟨⟨Z583,Z3828,Z583,Z583⟩,⟨Z1393,Z4135,Z1393,Z1393⟩,Z2049,Z2797⟩,⟨⟨Z752,Z3942,Z752,Z752⟩,Z1516,Z2260,(R u128 Z3097 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3436,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1001,Z4023,Z1001,Z1001⟩,Z1725,Z2435⟩,⟨⟨Z427,Z3661,Z427,Z427⟩,⟨Z1174,Z4087,Z1174,Z1174⟩,(R u6 Z1918 6),(R Z2695 u115 115)⟩,⟨⟨(R Z631 u69 69),Z3874,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1415,Z4151,Z1415,Z1415⟩,Z2130,Z2815⟩,⟨⟨(R u1 Z798 1),Z3959,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1539,Z2306,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3491,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1041,Z4039,Z1041,Z1041⟩,Z1777,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z471,Z3735,Z471,Z471⟩,⟨Z1306,Z4103,Z1306,Z1306⟩,Z1952,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u70 Z668 70),Z3908,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4167,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R u105 Z2200 105),Z2863⟩,⟨⟨Z866,Z3975,Z866,Z866⟩,Z1575,Z2341,(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3543,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1086 70),Z4055,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1837,(R u59 Z2614 59)⟩,⟨⟨Z550,Z3782,Z550,Z550⟩,⟨(R (R Z1374 u89 89) u123 123),Z4119,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z2000 71),Z2770⟩,⟨⟨(R u71 Z714 71),Z3925,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1490,Z2234,(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨Z902,Z3991,Z902,Z902⟩,(R Z1613 u64 64),Z2379,Z3328⟩⟩⟩,⟨⟨⟨⟨Z35,Z3390,Z35,Z35⟩,⟨Z973,Z4011,Z973,Z973⟩,Z1695,Z2416⟩,⟨⟨(R u1 Z370 1),Z3619,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1144 71),Z4075,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1881,Z2666⟩,⟨⟨Z596,Z3832,Z596,Z596⟩,⟨Z1403,Z4139,Z1403,Z1403⟩,Z2063,Z2803⟩,⟨⟨Z761,Z3946,Z761,Z761⟩,Z1525,Z2266,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3443,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1006,Z4027,Z1006,Z1006⟩,Z1733,Z2444⟩,⟨⟨Z434,Z3671,Z434,Z434⟩,⟨Z1184,Z4091,Z1184,Z1184⟩,(R u6 Z1924 6),Z2700⟩,⟨⟨(R u6 Z638 6),Z3878,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1419,(R Z4155 u115 115),Z1419,Z1419⟩,(R (R Z2140 u41 41) u58 58),Z2832⟩,⟨⟨(R u65 Z830 65),Z3963,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1550,(R Z2326 u125 125),(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3501,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1051 u69 69),Z4043,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1799,Z2579⟩,⟨⟨Z500,Z3756,Z500,Z500⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4107 u115 115),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1968 7),Z2755⟩,⟨⟨(R u70 Z676 70),Z3912,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1476 u89 89) u125 125),Z2214,(R Z2880 u64 64)⟩,⟨⟨Z875,Z3979,Z875,Z875⟩,Z1581,Z2346,(R u128 Z3311 128)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3566,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1095 70),Z4059,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1846,Z2649⟩,⟨⟨Z554,Z3801,Z554,Z554⟩,⟨Z1378,Z4123,Z1378,Z1378⟩,Z2005,Z2780⟩,⟨⟨(R u71 Z726 71),Z3929,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1494,Z2238,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z911,Z3995,Z911,Z911⟩,(R u128 Z1626 128),Z2385,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3372,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z926,Z4000,Z926,Z926⟩,Z1640,Z2392⟩,⟨⟨(R u71 Z313 71),Z3591,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1103 70),Z4064,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1851,Z2654⟩,⟨⟨Z574,Z3809,Z574,Z574⟩,⟨Z1386,Z4128,Z1386,Z1386⟩,Z2022,Z2786⟩,⟨⟨Z735,Z3934,Z735,Z735⟩,Z1502,Z2252,(R u59 (R u57 Z3015 57) 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3420,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z979,Z4016,Z979,Z979⟩,Z1707,Z2424⟩,⟨⟨(R u65 Z405 65),Z3641,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1155 71),Z4080,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1895,Z2687⟩,⟨⟨Z612,Z3861,Z612,Z612⟩,⟨Z1408,Z4144,Z1408,Z1408⟩,(R u121 (R u105 Z2102 105) 121),Z2808⟩,⟨⟨Z786,Z3951,Z786,Z786⟩,Z1531,Z2276,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z164,Z3458,Z164,Z164⟩,⟨Z1019,Z4032,Z1019,Z1019⟩,Z1746,(R Z2460 u64 64)⟩,⟨⟨Z453,Z3707,Z453,Z453⟩,⟨Z1213,(R Z4096 u115 115),Z1213,Z1213⟩,(R u70 Z1940 70),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨(R u6 Z650 6),Z3900,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1428,Z4160,Z1428,Z1428⟩,(R u105 Z2148 105),Z2847⟩,⟨⟨Z850,(R Z3968 u115 115),Z850,Z850⟩,Z1565,Z2333,(R u128 Z3296 128)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3515,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1063 6),Z4048,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1823,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z516,Z3762,Z516,Z516⟩,⟨Z1354,Z4112,Z1354,Z1354⟩,(R u7 Z1978 7),Z2761⟩,⟨⟨(R u7 Z688 7),Z3918,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1482,Z2226,(R u128 Z2887 128)⟩,⟨⟨Z886,Z3984,Z886,Z886⟩,Z1593,Z2366,(R u128 Z3316 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3378,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z949 u115 115),(R Z4004 u115 115),(R Z949 u115 115),(R Z949 u115 115)⟩,(R u65 Z1670 65),Z2396⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3610,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1124 7),Z4068,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1860,Z2659⟩,⟨⟨Z578,Z3825,Z578,Z578⟩,⟨Z1390,Z4132,Z1390,Z1390⟩,Z2033,Z2791⟩,⟨⟨Z746,Z3938,Z746,Z746⟩,Z1512,Z2257,(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3427,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z987,Z4020,Z987,Z987⟩,Z1718,Z2430⟩,⟨⟨Z422,Z3654,Z422,Z422⟩,⟨Z1168,(R Z4084 u115 115),Z1168,Z1168⟩,(R u6 Z1909 6),Z2691⟩,⟨⟨Z625,Z3866,Z625,Z625⟩,⟨Z1412,Z4148,Z1412,Z1412⟩,(R u121 (R u105 Z2109 105) 121),Z2812⟩,⟨⟨Z791,Z3956,Z791,Z791⟩,Z1536,(R (R Z2299 u41 41) u61 61),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z190,Z3486,Z190,Z190⟩,⟨Z1035,Z4036,Z1035,Z1035⟩,Z1772,Z2483⟩,⟨⟨Z463,Z3713,Z463,Z463⟩,⟨(R (R Z1292 u25 25) u58 58),Z4100,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u70 Z1949 70),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z661 70),Z3904,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1451 u25 25) u61 61),Z4164,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,(R Z2169 u122 122),(R Z2857 u115 115)⟩,⟨⟨Z858,Z3972,Z858,Z858⟩,Z1571,Z2337,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3528,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1076 6),Z4052,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1828,(R u59 Z2599 59)⟩,⟨⟨Z526,Z3776,Z526,Z526⟩,⟨(R (R Z1371 u89 89) u123 123),Z4116,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z1994 71),Z2766⟩,⟨⟨(R u7 Z701 7),Z3922,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1486,Z2230,(R u128 Z2899 128)⟩,⟨⟨Z896,Z3988,Z896,Z896⟩,(R Z1610 u64 64),Z2374,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3385,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z954,Z4008,Z954,Z954⟩,(R u105 (R u65 Z1681 65) 105),Z2413⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3616,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1132,Z4072,Z1132,Z1132⟩,(R Z1874 u5 5),Z2663⟩,⟨⟨Z584,Z3829,Z584,Z584⟩,⟨Z1394,Z4136,Z1394,Z1394⟩,Z2054,Z2800⟩,⟨⟨Z755,Z3943,Z755,Z755⟩,Z1517,Z2261,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3437,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1002,Z4024,Z1002,Z1002⟩,Z1727,Z2437⟩,⟨⟨Z428,Z3663,Z428,Z428⟩,⟨Z1176,Z4088,Z1176,Z1176⟩,(R u6 Z1920 6),(R Z2696 u115 115)⟩,⟨⟨(R Z632 u69 69),Z3875,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1416,Z4152,Z1416,Z1416⟩,Z2132,Z2817⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3960,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1540,(R u105 Z2309 105),(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3495,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1043,Z4040,Z1043,Z1043⟩,(R Z1795 u115 115),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z472,Z3737,Z472,Z472⟩,⟨Z1307,Z4104,Z1307,Z1307⟩,Z1958,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u70 Z670 70),Z3909,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1457,Z2203,Z2869⟩,⟨⟨Z868,Z3976,Z868,Z868⟩,Z1576,Z2342,(R u128 Z3307 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3545,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1089 70),Z4056,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1839,(R Z2617 u49 49)⟩,⟨⟨Z551,Z3783,Z551,Z551⟩,⟨Z1375,Z4120,Z1375,Z1375⟩,(R u71 Z2002 71),Z2771⟩,⟨⟨(R u71 Z717 71),Z3926,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1491,Z2235,(R u59 (R u57 Z3001 57) 59)⟩,⟨⟨Z903,Z3992,Z903,Z903⟩,(R u128 Z1617 128),Z2382,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3412,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z974,Z4012,Z974,Z974⟩,Z1698,Z2418⟩,⟨⟨(R u1 Z373 1),Z3620,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1148 71),Z4076,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1884,Z2667⟩,⟨⟨Z599,Z3850,Z599,Z599⟩,⟨Z1404,Z4140,Z1404,Z1404⟩,(R u121 (R u105 Z2093 105) 121),Z2804⟩,⟨⟨Z771,Z3947,Z771,Z771⟩,Z1526,Z2267,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z141,Z3445,Z141,Z141⟩,⟨Z1008,Z4028,Z1008,Z1008⟩,Z1736,Z2450⟩,⟨⟨Z437,Z3674,Z437,Z437⟩,⟨Z1194,Z4092,Z1194,Z1194⟩,(R u6 Z1925 6),Z2703⟩,⟨⟨(R u6 Z641 6),Z3879,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1420,(R Z4156 u115 115),Z1420,Z1420⟩,(R (R Z2141 u41 41) u58 58),Z2834⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3964,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1559,Z2329,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3508,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z1053 u69 69),Z4044,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1803,Z2580⟩,⟨⟨Z503,Z3758,Z503,Z503⟩,⟨(R (R Z1320 u89 89) u122 122),Z4108,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1971 7),Z2756⟩,⟨⟨(R u70 Z677 70),Z3914,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1477 u89 89) u125 125),(R Z2221 u123 123),(R Z2881 u64 64)⟩,⟨⟨Z876,Z3980,Z876,Z876⟩,Z1584,Z2348,(R u128 Z3312 128)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3568,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1097 70),Z4060,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1847,Z2650⟩,⟨⟨Z556,Z3803,Z556,Z556⟩,⟨Z1380,Z4124,Z1380,Z1380⟩,Z2011,Z2782⟩,⟨⟨(R u71 Z727 71),Z3930,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1496,Z2239,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z916,Z3996,Z916,Z916⟩,(R u128 Z1628 128),Z2386,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3373,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z929,Z4001,Z929,Z929⟩,(R u1 Z1644 1),Z2393⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3596,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1110,Z4065,Z1110,Z1110⟩,Z1852,Z2656⟩,⟨⟨Z575,Z3816,Z575,Z575⟩,⟨Z1387,Z4129,Z1387,Z1387⟩,Z2023,Z2787⟩,⟨⟨Z739,Z3935,Z739,Z739⟩,Z1506,Z2254,(R u59 Z3024 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3422,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z981,Z4017,Z981,Z981⟩,Z1710,Z2425⟩,⟨⟨(R u105 (R u65 Z409 65) 105),Z3642,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u71 Z1156 71),Z4081,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1900 u69 69),Z2688⟩,⟨⟨Z616,Z3862,Z616,Z616⟩,⟨Z1409,Z4145,Z1409,Z1409⟩,(R u121 (R u105 Z2104 105) 121),Z2809⟩,⟨⟨Z787,Z3953,Z787,Z787⟩,Z1533,Z2278,(R u128 Z3198 128)⟩⟩,⟨⟨⟨Z187,Z3470,Z187,Z187⟩,⟨Z1022,Z4033,Z1022,Z1022⟩,Z1752,(R Z2461 u64 64)⟩,⟨⟨Z457,Z3708,Z457,Z457⟩,⟨Z1269,Z4097,Z1269,Z1269⟩,(R u70 Z1941 70),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u6 Z651 6),Z3901,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1431,Z4161,Z1431,Z1431⟩,(R u105 Z2150 105),(R Z2853 u115 115)⟩,⟨⟨Z852,Z3969,Z852,Z852⟩,Z1566,Z2334,(R u128 Z3297 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3517,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1069 6),Z4049,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1824,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z519,Z3763,Z519,Z519⟩,⟨Z1356,Z4113,Z1356,Z1356⟩,(R u71 Z1988 71),Z2762⟩,⟨⟨(R u7 Z694 7),Z3919,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1483,Z2227,(R u128 Z2890 128)⟩,⟨⟨Z889,Z3985,Z889,Z889⟩,Z1599,Z2367,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3380,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z950 u115 115),Z4005,(R Z950 u115 115),(R Z950 u115 115)⟩,(R u65 Z1673 65),Z2398⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3611,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1126 7),Z4069,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1863,Z2660⟩,⟨⟨Z579,Z3826,Z579,Z579⟩,⟨Z1391,Z4133,Z1391,Z1391⟩,Z2034,Z2792⟩,⟨⟨Z749,Z3940,Z749,Z749⟩,Z1513,Z2258,(R u128 Z3095 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3433,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z992,Z4021,Z992,Z992⟩,Z1720,Z2431⟩,⟨⟨Z424,Z3656,Z424,Z424⟩,⟨Z1170,Z4085,Z1170,Z1170⟩,(R u6 Z1912 6),Z2693⟩,⟨⟨(R Z627 u69 69),Z3868,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1413,Z4149,Z1413,Z1413⟩,(R u105 Z2112 105),Z2813⟩,⟨⟨Z792,Z3957,Z792,Z792⟩,Z1537,(R Z2300 u61 61),Z3211⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3488,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1037,Z4037,Z1037,Z1037⟩,Z1773,Z2541⟩,⟨⟨Z466,Z3715,Z466,Z466⟩,⟨(R (R Z1293 u25 25) u58 58),Z4101,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u70 Z1950 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u70 Z664 70),Z3906,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1452 u61 61),Z4165,(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2170,Z2859⟩,⟨⟨Z860,Z3973,Z860,Z860⟩,Z1572,Z2339,(R u128 Z3301 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3530,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1077 6),Z4053,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1835,(R u59 Z2611 59)⟩,⟨⟨Z527,Z3778,Z527,Z527⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4117 u115 115),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z1997 71),Z2767⟩,⟨⟨(R u7 Z704 7),Z3923,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1487,Z2232,(R u128 Z2902 128)⟩,⟨⟨Z897,Z3989,Z897,Z897⟩,(R Z1611 u64 64),Z2376,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3386,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z964,Z4009,Z964,Z964⟩,(R u105 (R u65 Z1684 65) 105),Z2414⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3617,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1139 71),Z4073,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1875 u5 5),Z2664⟩,⟨⟨Z590,Z3830,Z590,Z590⟩,⟨Z1395,Z4137,Z1395,Z1395⟩,Z2059,Z2801⟩,⟨⟨Z758,Z3944,Z758,Z758⟩,Z1518,Z2263,Z3158⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3439,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1003,Z4025,Z1003,Z1003⟩,Z1730,Z2440⟩,⟨⟨Z431,Z3665,Z431,Z431⟩,⟨Z1178,Z4089,Z1178,Z1178⟩,(R u6 Z1921 6),(R Z2697 u115 115)⟩,⟨⟨Z633,Z3876,Z633,Z633⟩,⟨Z1417,(R Z4153 u115 115),Z1417,Z1417⟩,Z2135,Z2818⟩,⟨⟨(R u65 Z821 65),Z3961,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1541,(R u105 Z2313 105),(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3496,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1045,Z4041,Z1045,Z1045⟩,(R Z1796 u115 115),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z474,Z3739,Z474,Z474⟩,⟨(R (R Z1317 u89 89) u122 122),Z4105,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1962 7),Z2753⟩,⟨⟨(R u70 Z673 70),Z3910,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1462,(R u105 Z2209 105),Z2871⟩,⟨⟨Z870,Z3977,Z870,Z870⟩,Z1578,Z2343,(R u128 Z3308 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3563,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1091 70),(R Z4057 u115 115),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1840,Z2647⟩,⟨⟨Z552,Z3784,Z552,Z552⟩,⟨Z1376,Z4121,Z1376,Z1376⟩,(R u71 Z2003 71),Z2776⟩,⟨⟨(R u71 Z720 71),(R Z3927 u115 115),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1492,Z2236,(R u59 (R u57 Z3002 57) 59)⟩,⟨⟨Z905,Z3993,Z905,Z905⟩,(R u128 Z1620 128),Z2383,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3413,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z975,Z4013,Z975,Z975⟩,Z1701,Z2419⟩,⟨⟨(R u65 Z396 65),Z3627,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1150 71),Z4077,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1886,Z2684⟩,⟨⟨(R Z601 u5 5),Z3854,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1405,(R Z4141 u115 115),Z1405,Z1405⟩,(R u121 (R u105 Z2096 105) 121),Z2805⟩,⟨⟨Z777,Z3948,Z777,Z777⟩,Z1528,Z2268,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z161,Z3446,Z161,Z161⟩,⟨Z1013,Z4029,Z1013,Z1013⟩,Z1741,(R Z2456 u64 64)⟩,⟨⟨Z440,Z3689,Z440,Z440⟩,⟨Z1200,Z4093,Z1200,Z1200⟩,Z1926,Z2710⟩,⟨⟨(R u6 Z644 6),Z3880,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1421,(R Z4157 u115 115),Z1421,Z1421⟩,(R (R Z2142 u41 41) u58 58),Z2840⟩,⟨⟨Z845,Z3965,Z845,Z845⟩,Z1560,Z2330,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3509,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1054 u69 69),Z4045,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1811,Z2583⟩,⟨⟨Z506,Z3759,Z506,Z506⟩,⟨(R Z1321 u122 122),Z4109,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1973 7),Z2757⟩,⟨⟨(R u70 Z679 70),Z3915,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1479 u89 89) u125 125),Z2223,(R Z2883 u64 64)⟩,⟨⟨Z880,Z3981,Z880,Z880⟩,Z1585,Z2361,(R u128 Z3313 128)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3569,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1099 70),Z4061,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1848,Z2651⟩,⟨⟨Z557,Z3805,Z557,Z557⟩,⟨Z1381,Z4125,Z1381,Z1381⟩,Z2016,Z2783⟩,⟨⟨(R u71 Z729 71),Z3931,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1497,Z2241,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z919,Z3997,Z919,Z919⟩,(R u128 Z1629 128),Z2387,Z3351⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464782 ok2464782)
