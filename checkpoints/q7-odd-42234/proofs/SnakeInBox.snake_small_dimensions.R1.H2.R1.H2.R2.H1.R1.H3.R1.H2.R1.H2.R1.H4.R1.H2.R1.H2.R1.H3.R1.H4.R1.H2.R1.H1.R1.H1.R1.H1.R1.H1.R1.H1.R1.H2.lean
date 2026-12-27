import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 2072805) (lf 286739) (lf 286739)) (node (lf 8560118009301034123428) (lf 3375485) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 4765294659) (lf 123709890977997)) (node (node (lf 47830433718291) (lf 141304224751857) (lf 47830433718291) (lf 47830433718291)) (node (lf 8781505959783715651750) (lf 1966192) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 972891882010476680) (lf 12986944728738332016672)) (node (node (lf 10537361557) (lf 3277089) (lf 10537361557) (lf 10537361557)) (node (lf 106115288703129) (lf 136355548954736) (lf 106115288703129) (lf 106115288703129)) (lf 1712209) (lf 57731273498665)) (node (node (lf 1351717) (lf 3244369) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 66526426882133) (lf 1080994217999302828))) (node (node (node (lf 147339658756124) (lf 17249018041) (lf 147339658756124) (lf 147339658756124)) (node (lf 95669055742114) (lf 1245208) (lf 95669055742114) (lf 95669055742114)) (lf 55531042086981) (lf 1826911)) (node (node (lf 31338296188949) (lf 3187075) (lf 31338296188949) (lf 31338296188949)) (node (lf 132503030849709) (lf 117660629778496) (lf 132503030849709) (lf 132503030849709)) (lf 119860593524939) (lf 9445746396616225063072)) (node (node (lf 6375596059) (lf 3457325) (lf 6375596059) (lf 6375596059)) (lf 33539064487963) (lf 5704933443) (lf 136904835915945)) (node (node (lf 125906229469349) (lf 3391835) (lf 125906229469349) (lf 125906229469349)) (lf 106115691405471) (lf 123709622509721) (lf 8523735119))) (node (node (node (lf 3422724115) (lf 141304224522429) (lf 3422724115) (lf 3422724115)) (node (lf 11879686315) (lf 105564391079976) (lf 11879686315) (lf 11879686315)) (lf 1468229559387742274) (lf 105784551419033653416149022)) (node (node (lf 7969714099905612644488) (lf 3178765) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959840787) (lf 138552693194836) (lf 3959840787) (lf 3959840787)) (lf 14832738507) (lf 13134568226422340206660)) (node (node (lf 53330676293663) (lf 3359035) (lf 53330676293663) (lf 53330676293663)) (lf 1548349) (lf 51132995510293) (lf 7315677227)) (node (node (lf 95668787273890) (lf 3506533) (lf 95668787273890) (lf 95668787273890)) (lf 35738222010417) (lf 12765570287955625000986) (lf 1974385))) (node (node (node (lf 46731190542357) (lf 140754603065566) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154468903) (lf 119858847760436) (lf 3154468903) (lf 3154468903)) (lf 14564335815) (lf 140202699579551)) (node (node (lf 120409073901723) (lf 3277077) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685058213) (lf 139652607492186) (lf 12685058213) (lf 12685058213)) (lf 7449731147) (lf 13208364209916567371846)) (node (node (lf 864779649745649816) (lf 3227973) (lf 864779649745649816) (lf 864779649745649816)) (lf 95507501207548606221221916) (lf 52232775721031) (lf 8389501005)) (node (node (lf 89464347826474012186542088) (lf 3359091) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 141300197744801) (lf 53332555816989) (lf 141303419347121)))) (node (node (node (node (lf 1335443) (lf 1876149) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034107016) (lf 3473789) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033746499) (lf 139103053766869)) (node (node (lf 10256777031044749778962) (lf 141304224555201) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 62125695688745) (lf 105565599039546) (lf 62125695688745) (lf 62125695688745)) (lf 1044953874766004360) (lf 123710025212065)) (node (node (lf 12684894365) (lf 3309861) (lf 12684894365) (lf 12684894365)) (node (lf 106115288604825) (lf 139654620758136) (lf 106115288604825) (lf 106115288604825)) (lf 1513271052884099148) (lf 66528037642341)) (node (node (lf 29140078370853) (lf 3424597) (lf 29140078370853) (lf 29140078370853)) (lf 9298010295745849426076) (lf 66526426882073) (lf 7584211047))) (node (node (node (lf 13691617436) (lf 1153058409375531192) (lf 13691617436) (lf 13691617436)) (node (lf 1417261) (lf 117657945423896) (lf 1417261) (lf 1417261)) (lf 14295802051) (lf 53332690034719)) (node (node (lf 84628054252196339615170568) (lf 3260675) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106114751766697) (lf 126456722931776) (lf 106114751766697) (lf 106114751766697)) (lf 5167996997) (lf 6778806307)) (node (node (lf 10805829783) (lf 3260721) (lf 10805829783) (lf 10805829783)) (lf 11584834534455804051482) (lf 5839151123) (lf 16712016101)) (node (node (lf 1026919682631049378) (lf 3342685) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 140200551866543) (lf 15101272277) (lf 140203907735783))) (node (node (node (lf 82814444134824463330082835) (lf 1153060608667254972) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686309) (lf 123156577386536) (lf 11879686309) (lf 11879686309)) (lf 14430101703) (lf 123710025195679)) (node (node (lf 7969822190145161560200) (lf 3293453) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538661834789) (lf 125358687682646) (lf 33538661834789) (lf 33538661834789)) (lf 15906513101) (lf 13134568226422339960868)) (node (node (lf 53330676293657) (lf 3277117) (lf 53330676293657) (lf 53330676293657)) (lf 33539064504365) (lf 12544200348022960848916) (lf 1630363545496207402)) (node (node (lf 1384489) (lf 3424615) (lf 1384489) (lf 1384489)) (lf 11806208975238779568160) (lf 121510733373595) (lf 13577312605488510992464))) (node (node (node (lf 10182981046451145187346) (lf 1153061708313116862) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7449468967) (lf 131953475846196) (lf 7449468967) (lf 7449468967)) (lf 14564253833) (lf 9371950412022486253726)) (node (node (lf 1286173) (lf 3326231) (lf 1286173) (lf 1286173)) (node (lf 35737953542185) (lf 136354475212896) (lf 35737953542185) (lf 35737953542185)) (lf 100949364644900102929465414) (lf 13208364209366475784230)) (node (node (lf 1335331) (lf 3211591) (lf 1335331) (lf 1335331)) (lf 106115557187757) (lf 12617996333166656897046) (lf 62129722662957)) (node (node (lf 92919941079177) (lf 3506547) (lf 92919941079177) (lf 92919941079177)) (lf 141300197728433) (lf 68725718605901) (lf 8892402629997261095088)))) (node (node (node (node (lf 1122313) (lf 66527500640313) (lf 1122313) (lf 1122313)) (node (lf 32438747488291) (lf 3383707) (lf 32438747488291) (lf 32438747488291)) (lf 13356277955) (lf 123709890928845)) (node (node (lf 118208171548823) (lf 141303419248833) (lf 118208171548823) (lf 118208171548823)) (node (lf 62126769446957) (lf 123157785346106) (lf 62126769446957) (lf 62126769446957)) (lf 6107537483) (lf 123709890896033)) (node (node (lf 14832607389) (lf 3227943) (lf 14832607389) (lf 14832607389)) (lf 864792845361676440) (lf 132506252353743) (lf 132506789404901)) (node (node (lf 10773132750418941878306) (lf 3359063) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 35738356244511) (lf 66526963769369) (lf 69826572574823))) (node (node (node (lf 148439304618014) (lf 208915598770236) (lf 148439304618014) (lf 148439304618014)) (node (lf 7315234859) (lf 126454038577176) (lf 7315234859) (lf 7315234859)) (lf 15369609413) (lf 69825498701903)) (node (node (lf 119307280507029) (lf 3449251) (lf 119307280507029) (lf 119307280507029)) (node (lf 864788446912544936) (lf 139650862661696) (lf 864788446912544936) (lf 864788446912544936)) (lf 6241787981) (lf 811075)) (node (node (lf 12819095707) (lf 3195187) (lf 12819095707) (lf 12819095707)) (lf 105016045559963) (lf 48933972369477) (lf 136905372803241)) (node (node (lf 56628003282983) (lf 3408225) (lf 56628003282983) (lf 56628003282983)) (lf 1144019871287689374) (lf 15101272217) (lf 140203907735727))) (node (node (node (lf 84672462880915) (lf 210015244632126) (lf 84672462880915) (lf 84672462880915)) (node (lf 15906218149) (lf 136350717116456) (lf 15906218149) (lf 15906218149)) (lf 127007486173379) (lf 140202833862863)) (node (node (lf 50031738707987) (lf 3244303) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339638464533) (lf 138552827412566) (lf 31339638464533) (lf 31339638464533)) (lf 8707854109071898132676) (lf 128108474179749)) (node (node (lf 88521357631641) (lf 3350935) (lf 88521357631641) (lf 88521357631641)) (lf 68723570860061) (lf 14564368581) (lf 1941613)) (node (node (lf 57727649128487) (lf 3441003) (lf 57727649128487) (lf 57727649128487)) (lf 106115691421873) (lf 122060556427418) (lf 13577312604388730732592))) (node (node (node (lf 99516339658901) (lf 141304359002337) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819243183) (lf 1523770) (lf 12819243183) (lf 12819243183)) (lf 14027366537) (lf 53332690051105)) (node (node (lf 2214830101) (lf 3162395) (lf 2214830101) (lf 2214830101)) (node (lf 66524279119913) (lf 131956697071716) (lf 66524279119913) (lf 66524279119913)) (lf 16040730831) (lf 130857454854342)) (node (node (lf 6644080675) (lf 3195211) (lf 6644080675) (lf 6644080675)) (lf 103916399665309) (lf 122609976533143) (lf 68726792429613)) (node (node (lf 128104984289447) (lf 3408249) (lf 128104984289447) (lf 128104984289447)) (lf 141300197630113) (lf 53332555767837) (lf 811091)))) (node (node (node (node (lf 11275534473) (lf 1693419987324829752) (lf 11275534473) (lf 11275534473)) (node (lf 96218878664867) (lf 3506559) (lf 96218878664867) (lf 96218878664867)) (lf 1613893) (lf 9298167940976811344076)) (node (node (lf 117658348609682) (lf 9482770506746634698944) (lf 117658348609682) (lf 117658348609682)) (node (lf 11216124835161333678124) (lf 136351925076026) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 120410416455883) (lf 8302034753247350751392)) (node (node (lf 4228128799) (lf 3162411) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 16175079633) (lf 136905372803303)) (node (node (lf 125905424130211) (lf 3178841) (lf 125905424130211) (lf 125905424130211)) (lf 69823216705583) (lf 14564384981) (lf 69826572574767))) (node (node (node (lf 13825851550) (lf 1711436585126035516) (lf 13825851550) (lf 13825851550)) (node (lf 4094009381) (lf 139648178307096) (lf 4094009381) (lf 4094009381)) (lf 56630687883331) (lf 69825364451407)) (node (node (lf 88520954912905) (lf 3383707) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959857203) (lf 125358553464916) (lf 3959857203) (lf 3959857203)) (lf 7315628109) (lf 59930162520133)) (node (node (lf 14966841503) (lf 3473717) (lf 14966841503) (lf 14966841503)) (lf 104466222637210) (lf 46734814781461) (lf 7449976931)) (node (node (lf 96218610196643) (lf 3375461) (lf 96218610196643) (lf 96218610196643)) (lf 35738356260921) (lf 51133398278219) (lf 1144046262788341934))) (node (node (node (lf 29139004465171) (lf 141304358887647) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288719403) (lf 102266661453876) (lf 3288719403) (lf 3288719403)) (lf 14027382981) (lf 122610245099679)) (node (node (lf 120407194837147) (lf 3490067) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363446580124630417428) (lf 126458467762266) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6376005711) (lf 1892455)) (node (node (lf 106113677893785) (lf 3522881) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311917) (lf 14832803989) (lf 7584194605)) (node (node (lf 57728186064937) (lf 3408241) (lf 57728186064937) (lf 57728186064937)) (lf 106115691389089) (lf 1810525) (lf 141303419363537))) (node (node (node (lf 954848893111279762) (lf 141304358969537) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16040452267) (lf 1785946) (lf 16040452267) (lf 16040452267)) (lf 14564335753) (lf 53332555800609)) (node (node (lf 6241361941) (lf 3440925) (lf 6241361941) (lf 6241361941)) (node (lf 66524816023577) (lf 131956831289446) (lf 66524816023577) (lf 66524816023577)) (lf 14966972615) (lf 130857387475110)) (node (node (lf 11208532131) (lf 3391821) (lf 11208532131) (lf 11208532131)) (lf 106115557138605) (lf 999917878962077846) (lf 139104396091597)) (node (node (lf 128105521160357) (lf 3506553) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933595480224) (lf 68725718556701) (lf 2072825))))) (node (node (node (node (node (lf 548883) (lf 2072789) (lf 548883) (lf 548883)) (node (lf 8560081976655523119240) (lf 3391869) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5033730115) (lf 139103322218715)) (node (node (lf 47830836387863) (lf 141304224751809) (lf 47830836387863) (lf 47830836387863)) (node (lf 1450033) (lf 2031736) (lf 1450033) (lf 1450033)) (lf 1044949476048404616) (lf 12986944727638820388896)) (node (node (lf 12684861595) (lf 3178789) (lf 12684861595) (lf 12684861595)) (node (lf 136902151184565) (lf 138554572243056) (lf 136902151184565) (lf 136902151184565)) (lf 62128917192783) (lf 66528037642343)) (node (node (lf 29139809902627) (lf 3342673) (lf 29139809902627) (lf 29139809902627)) (lf 7084401006900703232156) (lf 48934106603545) (lf 1135039063399170220))) (node (node (node (lf 1417373) (lf 16712016089) (lf 1417373) (lf 1417373)) (node (lf 102266259734699) (lf 102264782405656) (lf 102266259734699) (lf 102266259734699)) (lf 1459212463857246274) (lf 53332690034775)) (node (node (lf 48930482233365) (lf 3195139) (lf 48930482233365) (lf 48930482233365)) (node (lf 106114751783081) (lf 119859653066816) (lf 106114751783081) (lf 106114751783081)) (lf 119860593516738) (lf 6913040483)) (node (node (lf 4228112407) (lf 3522861) (lf 4228112407) (lf 4228112407)) (lf 34638576115755) (lf 5704933395) (lf 15638257833)) (node (node (lf 810742502202319010) (lf 3440987) (lf 810742502202319010) (lf 810742502202319010)) (lf 140200686117051) (lf 16711885015) (lf 8523735087))) (node (node (node (lf 5570207763) (lf 16980484317) (lf 5570207763) (lf 5570207763)) (node (lf 11611234469) (lf 116559507521576) (lf 11611234469) (lf 11611234469)) (lf 13893165251) (lf 123710025195735)) (node (node (lf 7969822190145161576596) (lf 3195149) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11289668610479358230546) (lf 139652204838996) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 15906480331) (lf 13134568226422340206628)) (node (node (lf 35736342732825) (lf 3391803) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026805) (lf 12544200349672429731908) (lf 7449894987)) (node (node (lf 126455112851618) (lf 3539301) (lf 126455112851618) (lf 126455112851618)) (lf 35738222010401) (lf 12765561280206010400794) (lf 62129856946281))) (node (node (node (lf 46732801155093) (lf 140754603065534) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 123157382692916) (lf 4228243499) (lf 4228243499)) (lf 15638077639) (lf 8265145767599913156766)) (node (node (lf 120409073868947) (lf 3162391) (lf 120409073868947) (lf 120409073868947)) (node (lf 12148056213) (lf 125359358771296) (lf 12148056213) (lf 12148056213)) (lf 6375989319) (lf 13208364209916567371814)) (node (node (lf 1008894837821505688) (lf 3293509) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 95509714830349899919622172) (lf 52232641470535) (lf 8389500973)) (node (node (lf 89464347826477860678565896) (lf 3391859) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115557171377) (lf 51133398294605) (lf 141303419314353)))) (node (node (node (node (lf 1597587) (lf 1745077) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 3506557) (lf 1400875) (lf 1400875)) (lf 5570617411) (lf 121510733455517)) (node (node (lf 1252047977422446610) (lf 141303956250849) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 62126769446959) (lf 116560715481146) (lf 62126769446959) (lf 62126769446959)) (lf 1663051) (lf 123710025179297)) (node (node (lf 14832378013) (lf 3326245) (lf 14832378013) (lf 14832378013)) (node (lf 136902151184553) (lf 139654889193596) (lf 136902151184553) (lf 136902151184553)) (lf 14027448525) (lf 62129454227497)) (node (node (lf 55528357437477) (lf 3473749) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808193998979228) (lf 66526963769429) (lf 8523751535))) (node (node (node (lf 385055) (lf 2072701) (lf 385055) (lf 385055)) (node (lf 3288703019) (lf 119856968712216) (lf 3288703019) (lf 3288703019)) (lf 15369543875) (lf 53332690001999)) (node (node (lf 84628054252200188107210760) (lf 3326211) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132503030833321) (lf 131954281152576) (lf 132503030833321) (lf 132503030833321)) (lf 6241755211) (lf 843875)) (node (node (lf 12819112095) (lf 3309873) (lf 12819112095) (lf 12819112095)) (lf 11584834534455803985946) (lf 6107586627) (lf 136904835899561)) (node (node (lf 1026919682631073957) (lf 3318163) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 140200551866527) (lf 123709622493337) (lf 132507192058063))) (node (node (node (lf 10134659219) (lf 2089087) (lf 10134659219) (lf 10134659219)) (node (lf 12685025453) (lf 125355600674856) (lf 12685025453) (lf 12685025453)) (lf 15503843527) (lf 123710025162959)) (node (node (lf 1269787) (lf 3326221) (lf 1269787) (lf 1269787)) (node (lf 33538661834773) (lf 126458199326806) (lf 33538661834773) (lf 33538661834773)) (lf 14832738501) (lf 15906709733)) (node (node (lf 10625612834976808796184) (lf 3162431) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 33539064504349) (lf 12544200349672429617172) (lf 1630363545496010794)) (node (node (lf 26940786663461) (lf 3457383) (lf 26940786663461) (lf 26940786663461)) (lf 11806208975238511067168) (lf 122610245001371) (lf 13577312605488510992432))) (node (node (node (lf 86321931657363) (lf 140203706269886) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449600047) (lf 136351522422836) (lf 7449600047) (lf 7449600047)) (lf 15637995657) (lf 1843297)) (node (node (lf 2214830107) (lf 3408153) (lf 2214830107) (lf 2214830107)) (node (lf 35737953542169) (lf 138553498501216) (lf 35737953542169) (lf 35737953542169)) (lf 14027448523) (lf 131407277777095)) (node (node (lf 2617548835) (lf 3227975) (lf 2617548835) (lf 2617548835)) (lf 106115557187741) (lf 12617969311018801217558) (lf 68727060930637)) (node (node (lf 128104447402149) (lf 3539315) (lf 128104447402149) (lf 128104447402149)) (lf 141300197728417) (lf 68725718605853) (lf 9445818464107209818288)))) (node (node (node (node (lf 17716936713) (lf 206716307046488) (lf 17716936713) (lf 17716936713)) (node (lf 3959808043) (lf 3408255) (lf 3959808043) (lf 3959808043)) (lf 13624713411) (lf 123709890928797)) (node (node (lf 118208171532435) (lf 9482770506747171700960) (lf 118208171532435) (lf 118208171532435)) (node (lf 62126769446953) (lf 125356808634426) (lf 62126769446953) (lf 62126769446953)) (lf 6107553867) (lf 141302345474209)) (node (node (lf 1302559) (lf 3309863) (lf 1302559) (lf 1302559)) (lf 1116998273120764072) (lf 15101206733) (lf 136904835916005)) (node (node (lf 10773348923201055662114) (lf 3408215) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 69823350956091) (lf 12691792317210438565912) (lf 62129856897103))) (node (node (node (lf 1433759) (lf 208915598639164) (lf 1433759) (lf 1433759)) (node (lf 3288703013) (lf 131951596797976) (lf 3288703013) (lf 3288703013)) (lf 15369674949) (lf 69825498701855)) (node (node (lf 101715631349911) (lf 3482023) (lf 101715631349911) (lf 101715631349911)) (node (lf 1080961229026328744) (lf 117661971955796) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 7315529805) (lf 811043)) (node (node (lf 14966579355) (lf 3375413) (lf 14966579355) (lf 14966579355)) (lf 103916399583387) (lf 48933972369429) (lf 16175145129)) (node (node (lf 56628003266595) (lf 3440993) (lf 56628003266595) (lf 56628003266595)) (lf 1144019871287591070) (lf 136904298930329) (lf 140203773452495))) (node (node (node (lf 1220629) (lf 210015244501054) (lf 1220629) (lf 1220629)) (node (lf 15906349229) (lf 138549740404776) (lf 15906349229) (lf 15906349229)) (lf 127008023044291) (lf 140202833862815)) (node (node (lf 10404224882845128286226) (lf 3260687) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661720085) (lf 139652339056726) (lf 33538661720085) (lf 33538661720085)) (lf 1695823) (lf 15906676933)) (node (node (lf 106113677910169) (lf 3375425) (lf 106113677910169) (lf 106113677910169)) (lf 35738221977645) (lf 14564368533) (lf 7584194661)) (node (node (lf 31339370061861) (lf 3457387) (lf 31339370061861) (lf 31339370061861)) (lf 106115691421857) (lf 999920078253801626) (lf 132507192107241))) (node (node (node (lf 117108525703317) (lf 141304359002305) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040468655) (lf 1572928) (lf 16040468655) (lf 16040468655)) (lf 15638143173) (lf 53332690018385)) (node (node (lf 4093911069) (lf 3195163) (lf 4093911069) (lf 4093911069)) (node (lf 66524279119897) (lf 136354743648356) (lf 66524279119897) (lf 66524279119897)) (lf 13893198023) (lf 130857454854310)) (node (node (lf 2886000675) (lf 3244363) (lf 2886000675) (lf 2886000675)) (lf 139100906021045) (lf 122060287959238) (lf 139104396091621)) (node (node (lf 101716168335497) (lf 3424633) (lf 101716168335497) (lf 101716168335497)) (lf 7121298999747529801888) (lf 68725987057741) (lf 811059)))) (node (node (node (node (lf 368669) (lf 1693419987324829752) (lf 368669) (lf 368669)) (node (lf 102816082665643) (lf 3539327) (lf 102816082665643) (lf 102816082665643)) (lf 46734412128323) (lf 9298167940976811344028)) (node (node (lf 1253401) (lf 9482770504547611443392) (lf 1253401) (lf 1253401)) (node (lf 11216124835161333661736) (lf 138550948364346) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 120410282221763) (lf 9445746397716005191840)) (node (node (lf 6375612447) (lf 3195179) (lf 6375612447) (lf 6375612447)) (lf 34638710399019) (lf 1080987069898670284) (lf 16175145191)) (node (node (lf 99517413499043) (lf 3227993) (lf 99517413499043) (lf 99517413499043)) (lf 69823216705567) (lf 136903762043093) (lf 8523735143))) (node (node (node (lf 1204243) (lf 17249050861) (lf 1204243) (lf 1204243)) (node (lf 7315234853) (lf 98967321215016) (lf 7315234853) (lf 7315234853)) (lf 56630687948871) (lf 69825364451359)) (node (node (lf 119307817394325) (lf 3178761) (lf 119307817394325) (lf 119307817394325)) (node (lf 3557187619) (lf 126458065109076) (lf 3557187619) (lf 3557187619)) (lf 100344827939109294114947140) (lf 59930162520101)) (node (node (lf 8191210140627843104918) (lf 3506485) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844155546) (lf 51133264076869) (lf 7449976907)) (node (node (lf 127004935774371) (lf 3391845) (lf 127004935774371) (lf 127004935774371)) (lf 35738356260897) (lf 51133398278171) (lf 1080995317645164718))) (node (node (node (lf 46731190509587) (lf 141304358887615) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288719399) (lf 105565196386356) (lf 3288719399) (lf 3288719399)) (lf 14564253893) (lf 140202699612367)) (node (node (lf 120407060603027) (lf 3178773) (lf 120407060603027) (lf 120407060603027)) (node (lf 11363464594523139899412) (lf 131956025983066) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449747535) (lf 61029942616163)) (node (node (lf 123705863938201) (lf 3547567) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311901) (lf 14295802005) (lf 8389501029)) (node (node (lf 89462576903014139050622984) (lf 3441009) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 141300197744825) (lf 53332555817045) (lf 141303419347177))) (node (node (node (lf 954862087519248530) (lf 141304358904033) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819226791) (lf 1835104) (lf 12819226791) (lf 12819226791)) (lf 15638077577) (lf 12986944728738600517712)) (node (node (lf 6241624093) (lf 3490077) (lf 6241624093) (lf 6241624093)) (node (lf 66524279021593) (lf 136354877866086) (lf 66524279021593) (lf 66524279021593)) (lf 16040714439) (lf 1908841)) (node (node (lf 11476967587) (lf 3490127) (lf 11476967587) (lf 11476967587)) (lf 106115557138589) (lf 122060220711062) (lf 139104396091565)) (node (node (lf 101716705222793) (lf 3539321) (lf 101716705222793) (lf 101716705222793)) (lf 9445602264933327044768) (lf 105180088500219139439820828) (lf 2040037))))) (node (node (node (node (node (lf 548899) (lf 2072757) (lf 548899) (lf 548899)) (node (lf 8560118005452542083208) (lf 3416479) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5570601027) (lf 123709890977949)) (node (node (lf 47830836371475) (lf 141304224686305) (lf 47830836371475) (lf 47830836371475)) (node (lf 26941189365801) (lf 2064508) (lf 26941189365801) (lf 26941189365801)) (lf 1044953874094915720) (lf 123710025212113)) (node (node (lf 14832345243) (lf 3195173) (lf 14832345243) (lf 14832345243)) (node (lf 101716973658265) (lf 139654083887216) (lf 101716973658265) (lf 101716973658265)) (lf 62128917192781) (lf 62129454243881)) (node (node (lf 55528088969251) (lf 3375445) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808194401697964) (lf 66526963769431) (lf 1135037413527748780))) (node (node (node (lf 1679517) (lf 16712016057) (lf 1679517) (lf 1679517)) (node (lf 102266125508770) (lf 105563317338136) (lf 102266125508770) (lf 102266125508770)) (lf 1459221259950268482) (lf 53332690034767)) (node (node (lf 84628054144109948558278664) (lf 3219847) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 132503030849705) (lf 123158187999296) (lf 132503030849705) (lf 132503030849705)) (lf 1679437) (lf 827491)) (node (node (lf 6375858207) (lf 3178801) (lf 6375858207) (lf 6375858207)) (lf 34638576115739) (lf 6107619411) (lf 16175145189)) (node (node (lf 1026915284316102818) (lf 3490139) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 140200686117039) (lf 14564384921) (lf 69826438291535))) (node (node (node (lf 1812127763) (lf 16980484285) (lf 1812127763) (lf 1812127763)) (node (lf 12684992683) (lf 117659019165736) (lf 12684992683) (lf 12684992683)) (lf 14430036163) (lf 123710025195727)) (node (node (lf 7969822186296669536392) (lf 3244301) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1482805) (lf 119861129461846) (lf 1482805) (lf 1482805)) (lf 14027432133) (lf 13134550210374361710628)) (node (node (lf 53328528777241) (lf 3440955) (lf 53328528777241) (lf 53328528777241)) (lf 35738222026797) (lf 12544200349672429731860) (lf 7449894955)) (node (node (lf 126455515512999) (lf 3359079) (lf 126455515512999) (lf 126455515512999)) (lf 35738221944865) (lf 12765570287405265141786) (lf 62129856946257))) (node (node (node (lf 46732801187861) (lf 140754602934462) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468971) (lf 125356405981236) (lf 7449468971) (lf 7449468971)) (lf 14027382921) (lf 9371954918371161129118)) (node (node (lf 837756402579759250) (lf 3227927) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846777897163456660) (lf 126458870415456) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449731143) (lf 13208337187768711561254)) (node (node (lf 1008911880453079196) (lf 3342661) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 95509714816837451367415836) (lf 52232641372183) (lf 68727060930661)) (node (node (lf 97318121824421) (lf 3424627) (lf 97318121824421) (lf 97318121824421)) (lf 141300197728441) (lf 68725718605909) (lf 9445818464107210014928)))) (node (node (node (node (lf 1597603) (lf 1135043460841767092) (lf 1597603) (lf 1597603)) (node (lf 32438613270563) (lf 3539325) (lf 32438613270563) (lf 32438613270563)) (lf 6644359235) (lf 139103053766861)) (node (node (lf 87421443301523) (lf 141303956250817) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737416605737) (lf 117660227125306) (lf 35737416605737) (lf 35737416605737)) (lf 43435877294147) (lf 123710025113761)) (node (node (lf 12684861589) (lf 3162407) (lf 12684861589) (lf 12684861589)) (lf 136902151184537) (lf 15101206735) (lf 66527500738601)) (node (node (lf 55528894308389) (lf 3490133) (lf 55528894308389) (lf 55528894308389)) (lf 1564735) (lf 53332287332377) (lf 7584211023))) (node (node (node (lf 647199) (lf 68726792364093) (lf 647199) (lf 647199)) (node (lf 3020251173) (lf 123155503644696) (lf 3020251173) (lf 3020251173)) (lf 125907840311491) (lf 69825498701911)) (node (node (lf 84628054252200188107194376) (lf 3350935) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 132504104607917) (lf 136352327729216) (lf 132504104607917) (lf 132504104607917)) (lf 7315497035) (lf 6913024067)) (node (node (lf 14966595743) (lf 3326257) (lf 14966595743) (lf 14966595743)) (lf 11584825526706189451290) (lf 6107586579) (lf 15638241449)) (node (node (lf 1368103) (lf 3342687) (lf 1368103) (lf 1368103)) (lf 864796144299262110) (lf 14564368537) (lf 132507192058031))) (node (node (node (lf 10403094675) (lf 69826438225983) (lf 10403094675) (lf 10403094675)) (node (lf 15906250925) (lf 126455112319016) (lf 15906250925) (lf 15906250925)) (lf 15503909063) (lf 140202833862871)) (node (node (lf 50031738724379) (lf 3162383) (lf 50031738724379) (lf 50031738724379)) (node (lf 29140480991253) (lf 131955757547606) (lf 29140480991253) (lf 29140480991253)) (lf 15906480325) (lf 15638241477)) (node (node (lf 10625756950164884652056) (lf 3277119) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 68723570860085) (lf 121510599237829) (lf 1630362445313294378)) (node (node (lf 31338833174565) (lf 3359083) (lf 31338833174565) (lf 31338833174565)) (lf 11806208974138999439392) (lf 122060556427466) (lf 13577312605488510795824))) (node (node (node (lf 99516071190675) (lf 141304359002361) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702699) (lf 138550545711156) (lf 11879702699) (lf 11879702699)) (lf 14564335813) (lf 53332690051161)) (node (node (lf 1946378261) (lf 3424537) (lf 1946378261) (lf 1946378261)) (node (lf 66524816023605) (lf 139653010145376) (lf 66524816023605) (lf 66524816023605)) (lf 14027448519) (lf 131407277777063)) (node (node (lf 2885984291) (lf 3342663) (lf 2885984291) (lf 2885984291)) (lf 139101174472891) (lf 12617996333166656798742) (lf 68727060930605)) (node (node (lf 101716705222823) (lf 3252619) (lf 101716705222823) (lf 101716705222823)) (lf 106115288670369) (lf 53332555767885) (lf 9445818464106941382832)))) (node (node (node (node (lf 17717067785) (lf 206716307046456) (lf 17717067785) (lf 17717067785)) (node (lf 3959775267) (lf 3441023) (lf 3959775267) (lf 3959775267)) (lf 13624729795) (lf 139103322218701)) (node (node (lf 86871620378770) (lf 9482770506747171700928) (lf 86871620378770) (lf 86871620378770)) (node (lf 11215908654132681343016) (lf 126456320278586) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 6107521091) (lf 141302345375905)) (node (node (lf 2214846491) (lf 3424553) (lf 2214846491) (lf 2214846491)) (lf 1116998273120764056) (lf 16174948557) (lf 15638257893)) (node (node (lf 95119098552483) (lf 3424599) (lf 95119098552483) (lf 95119098552483)) (lf 69823350956079) (lf 12691900407449987498008) (lf 62129856897071))) (node (node (node (lf 1695903) (lf 1711436585126035516) (lf 1695903) (lf 1695903)) (node (lf 4094042157) (lf 136349643374616) (lf 4094042157) (lf 4094042157)) (lf 1026937276964839618) (lf 69825364451415)) (node (node (lf 119307817394327) (lf 3514795) (lf 119307817394327) (lf 119307817394327)) (node (lf 1080969475564880044) (lf 119860995244116) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 6241755205) (lf 1876069)) (node (node (lf 12819095703) (lf 3391797) (lf 12819095703) (lf 12819095703)) (lf 105015911211163) (lf 51132995625029) (lf 16712016041)) (node (node (lf 1324083581899038754) (lf 3490145) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 1144019321196232862) (lf 16711884953) (lf 140203773452463))) (node (node (node (lf 29138736029715) (lf 1720444884026638398) (lf 29138736029715) (lf 29138736029715)) (node (lf 8707709976289488486564) (lf 139649252048936) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127008023109831) (lf 122610245099727)) (node (node (lf 10404368998033204142098) (lf 3293455) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608782372) (lf 123159932829786) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5436465227) (lf 130307497435301)) (node (node (lf 123705863954585) (lf 3408193) (lf 123705863954585) (lf 123705863954585)) (lf 35738221977629) (lf 14832804037) (lf 8389533805)) (node (node (lf 57727649128485) (lf 3285391) (lf 57727649128485) (lf 57727649128485)) (lf 141300197744829) (lf 120960977551514) (lf 141303419363561))) (node (node (node (lf 117110136316053) (lf 141304358969585) (lf 117110136316053) (lf 117110136316053)) (node (lf 11745452199) (lf 1736788) (lf 11745452199) (lf 11745452199)) (lf 15637979273) (lf 53332689952801)) (node (node (lf 6241394717) (lf 3244315) (lf 6241394717) (lf 6241394717)) (node (lf 35737953443865) (lf 138553766936676) (lf 35737953443865) (lf 35737953443865)) (lf 14966972619) (lf 1071984270166769830)) (node (node (lf 3422871587) (lf 3293515) (lf 3422871587) (lf 3422871587)) (lf 139100906021037) (lf 122060287959190) (lf 132507057823949)) (node (node (lf 128105521160359) (lf 3449251) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933595545776) (lf 68725987057693) (lf 679987)))) (node (node (node (node (lf 630813) (lf 17249018089) (lf 630813) (lf 630813)) (node (lf 102815948431523) (lf 92369177608216) (lf 102815948431523) (lf 102815948431523)) (lf 55530505150531) (lf 9298154428528259072156)) (node (node (lf 18143619768341) (lf 9482761497348356702400) (lf 18143619768341) (lf 18143619768341)) (node (lf 97318524526761) (lf 139650460008506) (lf 97318524526761) (lf 97318524526761)) (lf 120410416439491) (lf 9445746397716005126304)) (node (node (lf 2080595991) (lf 3309867) (lf 2080595991) (lf 2080595991)) (lf 34638710399003) (lf 5839167571) (lf 132506789404841)) (node (node (lf 99517413531813) (lf 3277145) (lf 99517413531813) (lf 99517413531813)) (lf 11732417495893935505438) (lf 15101272279) (lf 7449927759))) (node (node (node (lf 1543675923) (lf 17249050845) (lf 1543675923) (lf 1543675923)) (node (lf 7315365933) (lf 1376296) (lf 7315365933) (lf 7315365933)) (lf 1468220762757849154) (lf 69825364418639)) (node (node (lf 101715631349897) (lf 3211529) (lf 101715631349897) (lf 101715631349897)) (node (lf 3557187603) (lf 131955623329876) (lf 3557187603) (lf 3557187603)) (lf 14027432139) (lf 59930430971941)) (node (node (lf 1318945) (lf 3522869) (lf 1318945) (lf 1318945)) (lf 103366643761306) (lf 51133264076821) (lf 7449976875)) (node (node (lf 127005338443943) (lf 3424613) (lf 127005338443943) (lf 127005338443943)) (lf 35738356228145) (lf 52232909905947) (lf 1144046262788145326))) (node (node (node (lf 46732801122323) (lf 141304358756543) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228259887) (lf 116560312827956) (lf 4228259887) (lf 4228259887)) (lf 15637995717) (lf 140202699612319)) (node (node (lf 120409073885339) (lf 3195157) (lf 120409073885339) (lf 120409073885339)) (node (lf 11363464596172608667668) (lf 136354072559706) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5302214727) (lf 61029942616135)) (node (node (lf 123708011454621) (lf 3178821) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810925) (lf 990910679573102740) (lf 7315693645)) (node (node (lf 89464347826477860678582308) (lf 3457393) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691323553) (lf 53332555817037) (lf 132507057856721))) (node (node (node (lf 954862087519273109) (lf 141304358904001) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 16040452263) (lf 1867876) (lf 16040452263) (lf 16040452263)) (lf 15638143113) (lf 12986944728738600517664)) (node (node (lf 85837127663781805736280084) (lf 3178785) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11511308769138242289688) (lf 138553901154406) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 16040845519) (lf 62129454243941)) (node (node (lf 11476983971) (lf 3178833) (lf 11476983971) (lf 11476983971)) (lf 139101174472885) (lf 1777753) (lf 1135039063399366860)) (node (node (lf 128105521225897) (lf 3187075) (lf 128105521225897) (lf 128105521225897)) (lf 9445602263833815416992) (lf 105181121531399715726917660) (lf 2040021))))) (node (node (node (node (node (lf 141841429446674) (lf 1876181) (lf 141841429446674) (lf 141841429446674)) (node (lf 8560118009301034123400) (lf 3441021) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6644342851) (lf 121510733455565)) (node (node (lf 1252017190694215698) (lf 141304224686273) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 35737416622121) (lf 2080894) (lf 35737416622121) (lf 35737416622121)) (lf 1044953874766020744) (lf 141302345490653)) (node (node (lf 10805813397) (lf 3227941) (lf 10805813397) (lf 10805813397)) (node (lf 136901614280857) (lf 138555109113976) (lf 136901614280857) (lf 136901614280857)) (lf 1513262256791076940) (lf 66527500754985)) (node (node (lf 55528894275619) (lf 3391829) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808194401697948) (lf 53332287348761) (lf 1957999))) (node (node (node (lf 1679533) (lf 136904835801273) (lf 1679533) (lf 1679533)) (node (lf 102266259726498) (lf 116558433779736) (lf 102266259726498) (lf 102266259726498)) (lf 13758931139) (lf 69825498701915)) (node (node (lf 84628054252200188107210772) (lf 3227907) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132504104607919) (lf 125357211287616) (lf 132504104607919) (lf 132504104607919)) (lf 5436448843) (lf 6778806339)) (node (node (lf 10805829787) (lf 3211569) (lf 10805829787) (lf 10805829787)) (lf 11584834534455804051498) (lf 5839151171) (lf 132506789388457)) (node (node (lf 1026919682362613922) (lf 3277149) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 140200686117023) (lf 136903762043033) (lf 69826438291503))) (node (node (node (lf 3422740499) (lf 16980353213) (lf 3422740499) (lf 3422740499)) (node (lf 15906218155) (lf 119858042454056) (lf 15906218155) (lf 15906218155)) (lf 15503777987) (lf 140202833862875)) (node (node (lf 7969822190145161576584) (lf 3260685) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339638579237) (lf 123159664394326) (lf 31339638579237) (lf 31339638579237)) (lf 14832771277) (lf 13134568224772871192612)) (node (node (lf 53330676293661) (lf 3522875) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311931) (lf 12544182333624451366932) (lf 1630363545496207434)) (node (node (lf 126455515504802) (lf 3408231) (lf 126455515504802) (lf 126455515504802)) (lf 11806208975238779568176) (lf 122610379350171) (lf 62129856913489))) (node (node (node (lf 10182836931263069331474) (lf 1153061708313116862) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 4228243495) (lf 126455917625396) (lf 4228243495) (lf 4228243495)) (lf 15638143175) (lf 9371954918370892693662)) (node (node (lf 981886983952629915) (lf 3277079) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515577) (lf 131956428636256) (lf 1515577) (lf 1515577)) (lf 7449862223) (lf 13208364209916567142438)) (node (node (lf 1008911880453062808) (lf 3162439) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 106115557187765) (lf 12617996333166656897094) (lf 62129722662989)) (node (node (lf 101716168335525) (lf 3473779) (lf 101716168335525) (lf 101716168335525)) (lf 106115557105825) (lf 51133398294557) (lf 9445818464107210014896)))) (node (node (node (node (lf 13020446866) (lf 2039929) (lf 13020446866) (lf 13020446866)) (node (lf 3959791659) (lf 3359103) (lf 3959791659) (lf 3959791659)) (lf 6644392003) (lf 139103053766813)) (node (node (lf 118207768879251) (lf 141303956119745) (lf 118207768879251) (lf 118207768879251)) (node (lf 62125695672361) (lf 119859250413626) (lf 62125695672361) (lf 62125695672361)) (lf 5167996995) (lf 141302345474265)) (node (node (lf 14832345237) (lf 3211559) (lf 14832345237) (lf 14832345237)) (lf 136901614182553) (lf 16174948559) (lf 66528037642281)) (node (node (lf 55528894341157) (lf 3539285) (lf 55528894341157) (lf 55528894341157)) (lf 35738356244527) (lf 66526426865689) (lf 7584210991))) (node (node (node (lf 647215) (lf 208915598770268) (lf 647215) (lf 647215)) (node (lf 4094009387) (lf 125354526933016) (lf 4094009387) (lf 4094009387)) (lf 14295867589) (lf 53332690001951)) (node (node (lf 88520954929301) (lf 3416479) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607913) (lf 138551351017536) (lf 132504104607913) (lf 132504104607913)) (lf 5436448837) (lf 6913024035)) (node (node (lf 10671579287) (lf 3162419) (lf 10671579287) (lf 10671579287)) (lf 11584834533905444192282) (lf 1744981) (lf 16712081641)) (node (node (lf 56627600613411) (lf 3375457) (lf 56627600613411) (lf 56627600613411)) (lf 1144019871287689390) (lf 16711950553) (lf 140203907735759))) (node (node (node (lf 10403111059) (lf 210015244632158) (lf 10403111059) (lf 10403111059)) (node (lf 12684992677) (lf 131952670539816) (lf 12684992677) (lf 12684992677)) (lf 118211393151171) (lf 123710025162911)) (node (node (lf 50031738740763) (lf 3211535) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538930286613) (lf 136353804124246) (lf 33538930286613) (lf 33538930286613)) (lf 15906611405) (lf 15638241445)) (node (node (lf 10625756967207516225564) (lf 3309887) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 68723570860077) (lf 14832836821) (lf 1630363544824922154)) (node (node (lf 31339370061863) (lf 3391851) (lf 31339370061863) (lf 31339370061863)) (lf 106115691421881) (lf 999920078253801626) (lf 13577312605488242360368))) (node (node (node (lf 117108257235091) (lf 141304359002353) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702695) (lf 139650057355316) (lf 11879702695) (lf 11879702695)) (lf 15638077637) (lf 53332690051153)) (node (node (lf 6241361947) (lf 3490073) (lf 6241361947) (lf 6241361947)) (node (lf 31339638497305) (lf 126459138850916) (lf 31339638497305) (lf 31339638497305)) (lf 14966989007) (lf 131407143297191)) (node (node (lf 3422855203) (lf 3162443) (lf 3422855203) (lf 3422855203)) (lf 103916399665325) (lf 122610110881991) (lf 68726792429645)) (node (node (lf 97318121824393) (lf 3375481) (lf 97318121824393) (lf 97318121824393)) (lf 141300197695649) (lf 68725987057749) (lf 9445818463007429755056)))) (node (node (node (node (lf 11342651529) (lf 206716306915384) (lf 11342651529) (lf 11342651529)) (node (lf 10994520702001000833058) (lf 3473791) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 111063963566275) (lf 139103322218653)) (node (node (lf 117658348617879) (lf 9482770506747171569856) (lf 117658348617879) (lf 117658348617879)) (node (lf 11216124826914795126824) (lf 131953878499386) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 12175256455500821782594) (lf 9445746397716005191888)) (node (node (lf 2214846487) (lf 3457321) (lf 2214846487) (lf 2214846487)) (lf 1116998273120665752) (lf 132506252353741) (lf 128108608659625)) (node (node (lf 99517145063587) (lf 3490135) (lf 99517145063587) (lf 99517145063587)) (lf 69823350956063) (lf 123709622509781) (lf 69826572574799))) (node (node (node (lf 1695919) (lf 1711436585126035516) (lf 1695919) (lf 1695919)) (node (lf 7315267629) (lf 138548666662936) (lf 7315267629) (lf 7315267629)) (lf 1630279) (lf 52232909938719)) (node (node (lf 101715094462601) (lf 3547567) (lf 101715094462601) (lf 101715094462601)) (node (lf 1080969475564880040) (lf 123159530176596) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 7315497029) (lf 57731139264549)) (node (node (lf 14966579351) (lf 3424565) (lf 14966579351) (lf 14966579351)) (lf 104466222637226) (lf 51132995624981) (lf 9150666052579048063144)) (node (node (lf 1324114368627269666) (lf 3514795) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1581121) (lf 1794139) (lf 1144046262788341966))) (node (node (node (lf 46730922074131) (lf 1720444884026638398) (lf 46730922074131) (lf 46730922074131)) (node (lf 1433647) (lf 1474612) (lf 1433647) (lf 1433647)) (lf 1035945575865442498) (lf 140202699612375)) (node (node (lf 10404369013426501148690) (lf 3326223) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 11363464596172608782356) (lf 125358956118106) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436465223) (lf 1062977070777794724)) (node (node (lf 123708011454623) (lf 3440961) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311925) (lf 121510330671253) (lf 7584194637)) (node (node (lf 57728185999397) (lf 3375473) (lf 57728185999397) (lf 57728185999397)) (lf 106115691389105) (lf 122060489179290) (lf 132507192074417))) (node (node (node (lf 810733705035423890) (lf 141304358969569) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12819226795) (lf 1753174) (lf 12819226795) (lf 12819226795)) (lf 15638143185) (lf 53332555800657)) (node (node (lf 4093878293) (lf 3277083) (lf 4093878293) (lf 4093878293)) (node (lf 66524816023593) (lf 139653278580836) (lf 66524816023593) (lf 66524816023593)) (lf 16040714443) (lf 127558852591782)) (node (node (lf 6644129827) (lf 3342667) (lf 6644129827) (lf 6644129827)) (lf 139100906021021) (lf 118761685827734) (lf 132507057823917)) (node (node (lf 128104984289445) (lf 3473785) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933595545760) (lf 68725718556749) (lf 203416228479026)))) (node (node (node (node (lf 630829) (lf 17249018073) (lf 630829) (lf 630829)) (node (lf 102816082649251) (lf 98966247473176) (lf 102816082649251) (lf 102816082649251)) (lf 55531042021443) (lf 9298167940976408625308)) (node (node (lf 31338296188951) (lf 3162371) (lf 31338296188951) (lf 31338296188951)) (node (lf 106114751783085) (lf 116561118134336) (lf 106114751783085) (lf 106114751783085)) (lf 113263389532354) (lf 9445746397715736690848)) (node (node (lf 4228112411) (lf 3326251) (lf 4228112411) (lf 4228112411)) (lf 33539064487979) (lf 6107603027) (lf 16712016103)) (node (node (lf 125905692598437) (lf 3359067) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405487) (lf 136904298930391) (lf 7449927727))) (node (node (node (lf 1812111379) (lf 17249050813) (lf 1812111379) (lf 1812111379)) (node (lf 90673421238059478307651620) (lf 102265856147496) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1468229558850871362) (lf 69825364418591)) (node (node (lf 6789122479188201341064) (lf 3227913) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840803) (lf 136353669906516) (lf 3959840803) (lf 3959840803)) (lf 13758980293) (lf 59930162274341)) (node (node (lf 53328528793625) (lf 3277113) (lf 53328528793625) (lf 53328528793625)) (lf 104466155389082) (lf 48933972254741) (lf 7315677259)) (node (node (lf 127005338427555) (lf 3457381) (lf 127005338427555) (lf 127005338427555)) (lf 35738356228129) (lf 12765570287955625001034) (lf 1144045712428351662))) (node (node (node (lf 29139004497941) (lf 140203773386943) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449485359) (lf 117659824472116) (lf 7449485359) (lf 7449485359)) (lf 13356277897) (lf 140202699579599)) (node (node (lf 120407194820755) (lf 3227925) (lf 120407194820755) (lf 120407194820755)) (node (lf 103915996881045) (lf 138553095848026) (lf 103915996881045) (lf 103915996881045)) (lf 6375989323) (lf 61029808365639)) (node (node (lf 123708011454617) (lf 3195205) (lf 123708011454617) (lf 123708011454617)) (lf 68723570810909) (lf 1761367) (lf 7315693613)) (node (node (lf 89464347790445215167578120) (lf 3482023) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 141300197744817) (lf 68725987057755) (lf 141303419347153))) (node (node (node (lf 1237015) (lf 141304358772929) (lf 1237015) (lf 1237015)) (node (lf 16040583343) (lf 1884262) (lf 16040583343) (lf 16040583343)) (lf 1044953874766020804) (lf 12986944728738600452128)) (node (node (lf 10805813403) (lf 3211553) (lf 10805813403) (lf 10805813403)) (node (lf 106115288703145) (lf 139653412798566) (lf 106115288703145) (lf 106115288703145)) (lf 8781650092566125297862) (lf 66527500755045)) (node (node (lf 93469629776035) (lf 3211601) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472877) (lf 53332287348821) (lf 1135039063399366828)) (node (node (lf 6789194545579406164104) (lf 3219847) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1597507) (lf 123709890978005) (lf 2039989))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb724acca1b079222de45b89589a17127c2ea4d098f7e1fb2683c79b0dc134163c58d038c5a213a680c51d0bde151461e883699ff2ca46734cfd83961f2a594cb29137933ee37f881299f31bec4094cf78f361b8a67ac70d102533ce29388a099e318842e64cef8eb620da676c5ef105d33ae2908523169133a6352875d08421b02673c75b10612d7635287530e121b02451c9ff11452296452841f16b92d5e0a3891f96ae00c2456c91f092e22b44bb4ce5847208cc1e64ce38e9e1d24256849699c31d6c59b4cdf8e661fba66ec05f05ad2fd60318bf499b705243404cd985da0ae41a182d499af1c8c3784cd591820082669c35705da33464198ccf97d2205a666c75519972cac4f94cc98a3a331e0318544969b0bcc40b48a191422d32662ca0319871d6c4174cc193f222d42a24cbf86ae20ca65ec06305ad32ee10782150b8216fc06680d1092a12445a4496f93fa25ba1c3c413097e10d21c2c38700460e1265cc2d905b60b9c1a083fc9883145c6204bc387022f0a65bc1bf0ded32d63d68cb3837e1bca658c15d0c2e1a6a657c86110ca0e9c5c04c8188aa3202656c4cf0052185c3c24cab8de21bdc3d681c09953132c21a4ca78f5a1fb2652c5d70b9a15ec027860f01c9328e094813507f12d663078b58994313dc27587ec90d30e943d88868993f1ebc28787ec993b0c240af80c6993716c434f4c9988961bc25bcc7ad16f1317e38d86f2927b24f462f8814992f0abc1fa4c9585da205a649cb651025324610382730de5323e3f782730fc9323645789b10cf9322e0cb8c8983720812643ca15190b30444094c83889632063d586f098ff005c0634c7d8c4619f263dc81b18f32eec4f84c7793721e4445c8a0f10ad31d645c89910acd31ce4178c71975e28025cdcb9b0acd26564fa899496b72d6c2b34c6f94222642636cb89137131ae018839d11a627544a64c69868e319e3aa883098cb238c4fe88fc983b136460e4c6385fe2fe2630c44d090d2f4e17f8bd298bf22dc4fd4c5d889a15ea62dc2ff055e0fca62cc9ad11af00c445688d698af0d341944c559172283c629c78b109d31464c38a051361313e3fa8546916324dc19488b11289313631086809897038c19f47758eea00a2624c7a5109d24564fa8914988f2ebc4dc4c45987e20ca621c7790fdd31063ba87ee98331de460c4c3f965224da61ecb29131130ee3c88c398d461b8261bc6a30dc930d635586e298671a8c3c886fd0dc530c646787a3006130be3168852985b197c615c7b310c130a622686f0984f2ebc4d74c2584f600e2611c8b11365308649a8954983f18c43408c1d89b6213a49aca051269306e3218574937728144dd4c198ef600a2477c9b711dd305e5928791176530565cc885098271e6c3744c11916227ca607c92511e327f44784c0d93e627d44ab4c0b82720eca604c44d0aed301e3d08850980b00c406a88cf11e727fc4794c038eca1bf45c34c018f36213a5ffc56709ca213a5fec797109d2fee4f786351172283c4294bf9855e0fea5fbc37306712fd628e8546922f0d1c41948b39166245a5f9c7f7126628444f04bf1888a15da5f7c7a910c52fb6279849e97d720cc5f4c9f117cf28145014be58bbe2f8e4578a0310652f861d18b3a97bf189c4294bdd8b3a2f6e28c869e97b3165c326857497af16742ba4bd58cb215ea5e9c2af07f92f4645c8a0f10a12f3e1a18326979b17fc2e84bcb916e24f25e3cbc7130d2f2649a8bc7915e2f164f8881697870dfc01448b5916a26324dfc9bf13be262a5e0c2d9177f26345dec9b712752eee502898697731b145dbcb5f12712ed645c8a0f17292ece4288bb193de2ebe5088a0e975b1b845d5cb8913dd2ea64f989f513b52e9e32b857a974b177c4194ba3941e22e44f78816922327b44884ba1864e250645c8940971f11345c74b9f8e4a10cc2444b9d8876159c27386e0973726545ccc9f514292e5e22686f692d727b44b54b958f3621425c9c43b0acd2e4621b86e0971f16642bb4b8d90fe1674326869e96c72d8c49a4b8b85720d3416a4b89942227125c3c6a30d850de61bc8028970b096410b4b83880612a424b842512de27f44ae4b8189f62dca5bfc7b509f600e25bec6a50ea61d225bdc1bb0e421bda5bcc7ab00712dde352875b0e8d2dd650089cd942227325b9c27f00712dc643a886096df1a943a74b6d8f122b925b5c21b06752da63d78b6790de21825b2c9bb16c728144f849cb93be272a597cb2f000d2d8607185d096bf22cc4df4b5b96b626425aec8a3000d2d6e45c8984968f001c0c78b4696b318340144b57919e2d560108b53914a230a5a8c7890dc52d3e450805d169b227c0034b4b80ca2d260038b478042227c4fe88c0968b1c243614b438062141c59ecb3d11992d064c888b913de204a59fc96f167b27f44be4b3b86ce0ce259cc765166f0d5c4184b35889a15ca599c4431663127420b4b2f8062228c4ff88ce965b233c0184b2b905e2ca64588a06964f278450889ee964b1c0c40a4b238e122052590ca7f163f1c0c4094b1d94ce1c0c5344b1b85da29ca58cca73162f0bdc51e4b1595761c0c55e4b1394e60bb452b4b1196222bcc57d86fd16012c465888aef0e062bc2588c6ff0e122be2587cac90b0a2b8a586cb0d161e2acc2c28ab6961f162c2c08ac6961b2afc567857f15d1) (q (ReplayFast.packedGroup 6 0x2544003492d92a224b2485c951121523a64a888e8806326ac0184975935625d2463c9d5118d22ae4ea88aa91532754454492993aa24a2453c9ed114d25e64f6899a920f27b448348e593da239246fc9ed11bd22fe4f688be858727fc161497193fe25c248dc9ff123524164ff890491bb27fc46e48d593fa23524a5c9fd129524664fe8918921b27f448648e393fa238a47cc9f511f1256e50289e28977281425d4947940a26824a1ca05128524c6508899e847f256c11f492f92b6251a274c9b709d103f64db80fc809326dc0244923936e2692490c9b7132d234e4ef88d28fef27ac3fb48fb93d21fda47cc9e50fed23664f387f689d325ec27444bb92f212ea161c9310585235649782c2847f248c11f48d3924208fa07ec8fb01f9232e47c80fc80932364024403191aa00c2463c8d3006100864658020918b231401048ab918e0082003c8ab000d22a64548006914f229c0034d5b8dfa356a636c6a318d933061798cc09b8f1a8c6e34c138d56304a70ac30f1c29382e1878e0a9a871c046a1486990fa21a2658c889196132562c28c949c23090c7084b8584562e126dec4bf1b79227e35186ad0d5e001c0c9889f13fa240a72dc14905d60f2272cc1110c3e395e013838a9ab335644284e5582b20ff2729c4fd09de1fb2728c7e709e21fba4e9c9df13a5393e2ce85729c9b005c0644e4b9746340a71ac2d5126f27d449b49cf940a273a467c0ff07ed230e71c87a10062233c4ff88c31c6a1d8c3b080209c93205c501ca0313e1391e09383389c8b04cc19c4e438a4a2aca720c5170d3938fe02a80a6919b23340184e3d848e088271dc64d10c938e62fa8e3786be20ca71ac831105e0d7c1ae85f3004138ce31988529c63017c1af82d69c5f03e416b48c9804226ac4644e2d8fe21b02715c5df156938a63f384c90fd9389e09683fa9c4b2f9c4c94ddb9bb61f22711c6270bbe353a710c15d07f1228e451800692c726ac4b14e1f8bbe353270ecabb1c371e6c5614e19852a2d4e0108b53124d102e205843c9c2f008421188c512c327b44b0495f93fe257a70ac7350b6a20a2709c04d020201ea708c17b0351383e00b80be9c1b05f419b4e0b802e16d40634e098bbe20ba703c75518a6381663888309407281450188309c071e1c4354e0198a62af26ffc5130d3137f63138c009bf7142459ecb3d006136463138d909bf31d4c3e54df78a321fba6fac34107e937ce32b886a9be30a0c0d681fe9bd310dc6f44def824e03fc0b14ded84162df26f5c4191bd314042404de78f96060414181fe9bcb0d0441849d78eca37724e2c9d71389378e2928ab49bc322446efc5190fd937763e58ddb906237665f389d88eff285442747758eee1dd23bec77d004e1dfa6ebc031119a24924b3c9fd12cd375636186c90d4e108a6e9c70b1a4937464288dcf872629ca1d8c44b0ded0ebe1d88033075d373650389b30bea20cc079867c982b18fc42949c9982a27226e5c2790441185e30a861700510e0e0128027070537262bf8d1e9b8f1bfc40a8bab0dc9278e4f187f69b8b1ec41d488629b870a943d887ec9b830ae45384dbf831a36fc6a148cd93fa23326dfcbb705a936f6209849e98db1b8463686c09b77043460c4c238fee308c2b34db990d621841d1889c9b6f00c404388d313aa239a6dac2910fa136ce15c82d4937f150c4df86c49b6321b44304daf85261f42595c6c1137b2cac4de4dad940e20ba6d5c6fd0d8136a64178c3d0a8526264fa89889b4f2ca43614da593ea26f2476c9f511d9356e3b28c3b1ab620ba6d1c599166936862ce869e9b3f0e341fc4d9d8016114c04a857a9b3733344094d99999a2c926cbcccd10293656005804f1a21364e43787a910c136464098d8f9762213a6bfcd7f10a52e663fb884f173227926c6c62718a5362e69b884e9b1306ec3794cc5902a27c45028cc49b0f245c6c2cbe91029360e3c38850941f28445078d818f1621426bfcbb1102935f650b87cf13bb277c4ee4d7b902635e663c8542977b221434f498d931a2ef416b4d77872621426bac7531ae135ce39287ee9ae31a9436148d191a200c26b7cccb1025309e613867c936b26dc4da4d6d96ea1d226b5cbe9107135a622384169acf002c0718d109acb1d543e54d63869a20ca457c8af140632fa6b0cc6f135d357e5918d5d8eca332a6adcb891401356650789d79422275a62ac82f18aa28026abcc71106535564178d5398e2213a6a8c70f1a7a20526a7cc531173283c45c8a011a9b1d5441748358eaa314c63888349a9719f44198d4997ce26c26a3c7890d561b8268ec4371a390eee1dd867c93e716444f94d45862601d418b4d43831a2e1a6a0c58b102534fe3a886c09a7b31544f74d3b8b162c7a695c58d1a5534e603182d89a6f285469ac9f5139134ce16c853f0d8934c62c780631a5f2f1c2a24cc18b1e018c66088189a5b163c17c8816991b0d0c19449e1917227843fb4c23932628144f14987991a261a4f9c2f90292205c33e8c2313e52d6e5ad8d189323264445c89af0cf934ae0a4867c9a5331bc4f74d27886e1202692c2930f95348e3c38d029a431e1c3f44d1f8a3a150a68ec7870dc1346e3c3884e9a3314742a24d17827e1a02460c021092e25bc4604d1599261b0a689cb650d852c9e3fb8b271031344624f85d69a1f0e4c5ef4d0d9792) (ReplayFast.packedGroup 6 0x3c3e1cc8f0d8f46214265dc183031233aa5e0c43712a1263e3fc8a82863b176c28f82b905de018c6638985131e24c45e585c1063a0b5a142c2ef047f018c5e08cc6819f0344067840f1426251c50d8cbb0d661244249873f1146228466a8b2d06920624142823e9e17148429188a09e131c446144cc78b1a331a783c06314393c1629688a69aff0e4c17b8d7e9e070e6c4294f0190062a12764c18d0d4a0bc440a89f113de26ec49a8baf0d863b246d94eff8d623bf6295895a9df7052c3414ef9836206bc5974ef786860b5a77ac8cd12b93bce6c788149de328546088eef9d0a2052776c13d07f119966d18b8f185213f409b86649dd70bc440b4ee98ee61f92773ca511d9a2c02772c293078d3b8e1a48ee183120b5276fc96712b93b764b78cd49db7213c6298ed98f362be2192c3251daf20045424c658afe147450a8a191312265463288f898eb31d44f74ed598a62b9a769c94513463b4665d83269d9f22dc50d4ecd85260ba41e34b998d561e6c5cc4ecb9426213a760c7870fc939ee2928a78864b0c9453e440d85121f3a192c319081a1ff47418325159e2b4c5228a5f05e21c3473d818d057227c44f789bb126a2ebc16a8853109e0d2c1a4839b07321a943d085c58d862cb43ae8b54864b3a0c7608a6f1476298c5358a6113be1c3429286a5102636444f889ef128e256c6378baf057e0b042b3856910a613940918399064a23442e28409114d3b0674182b90d4a3b045708a4715ba0634178870d1cf627c44f789bb126a2ebc36182d51d93214c42787a10eba1d7c1a58ec387360e6448f4ec1947a0ae429289e113de2a0c73dc2f11cf53ae61a082d491a7062c1a2828d041e234a491c0d116911fde6298a4e881b10345498a590d4a2a2c547851f0fee37044ad47f78d4a2a3c5488a8d0c462a2c2bf851f0bb6264c4d885690cfa370408b8a8b151e147c54885db13c223ec4c289230a8a1704031805d1d7223d44728086881b1fdc2064eb79592188c56b47f794ee29ec3118a78881b103458687f715722bcc5258ae314ca2b2456b82f1057214742ed881713e227bc4fc8bbb12b631bc632c9b50ace3ac433d47f7961a1fdc5218ab51566297455f85251d811fde3fb8acf148a2b1452f8ac705e2063428f8c648fef147476187f7147629ac530870d1a8227c44f789f9177631bc4da85671d6e15a23fbc51d0fee3b1e5238add031a0bc4632c8171d4227c23fbc2b90a3a176c3fb8a510d4a278447d89af13de2484491867d192a2d342b48c650b813b0e5248ae914c63b0617882b91d57205c754cea913e110362068eab0ff22b02206cec115722b8c5328ac915ae176c15c851d081a2eec4a3895b0a8a150c2df840f00ba12a47614ec58d562bba761c6b311c710940038964881b147415c85db132626c42b385690cf619f408b840d13c226142a2854300c6017420084af084a25744718086881b176c33d8eb1130a24c42e085bf01a21aac20686b31d4d3ac620684d70a8a150c02e84af1d613b0653a8a7714f229ec52b87f714793ade4a385db0a8a16fc2a1867d01e200f420484a91d6e3acc51d8ebf8572256a75ec6a511f13aee15d88a711e93ae608b804501d6034a469c75f11a53ade4dd8eb312b60afc4538ea7118a3ad6380875f13353ace35186a91d4d3ac6212895d12ce2284357843e9d5729dc2bf8a7a9d27256c50947f78a3e0ae42ed8eab132626c42b385690cf619f426b81170fee0ba41778c650b82268c4c48ea511f1319608b80cd01a2052c63280868fef135c0c6851f0fee1a9c3548ea5130a263c4988bcb0b8216fc6d980cd01a2129c7494ea58d521a9c3518d1900ba3a923fbc18d0a3e0ae447c88fb0fee268c45a8bcb0b8216fc68c899f1b660334253806306923abe0a58ead91562402755c51f05723aa6352895a9d4f1374752c43f1d47001c4b64ea185722eec49a895b05b236cc35386a900ca01741a488a119aa3a7e2f68e9d8842150a74dc6ab12b53a66530862314bd3a5e55a862315653a562ed8d189d270d245a44e9192663a3e35289e09d1b23cc5964e8b8bb6256c3a185be9d1314942b44c1f8cfa307c2f6891e9d0f3a1c17b82ed14753a1e52082f114b53a1651e82f114ad267e1a1899e9d073a0c7428ad50c6a2b1a742c6270c5a2b12741caed15a6188c5704e8195d2177c56e4e7f8cbe198401c4e7d89de13e42434e7b902e2054587870d149239e62c28a44827f2ba45808a350cfa19ec0a2813f1cef1414281891e9ceb2b3456587890e9111b623684730fd139ce51e82fb144139c63ad8a7c9cdf04b40b14e6d84f209f40bf4e6b837e1be2734c71b0de1025e09b80969ccf13e422b4cf78d5633da732ca711cc7373c4294d019a0239863ad8af69cbf314c5404e5d8f121d1a6dfc13301c934065088af698771a943ad86c094231a943604a058eaa1d6c57849ff8066199a4fec42f0901278e4f389e293eb04dc04c49ed8e161c3c57949eb947a0bd451049e995c6164451749e793ce2b1c2c48a2c93cf16142c88a2893cb1bcc23386f893c72ba456785871469277e5318a5f0b0a29aa4eac34d0eca26844dbcc3f106126ae01280e4834705ec0d149a58e1e20524d0c18d1715267e15c82e9031a0b520d1c2430345266e0c58b86932f1c046df497b8afe34024a8c6fd187500864a88020800f))) (q (q (ReplayFast.packedGroup 6 0x29ea7bbc2f105720d344f889ef17ce24d46b188311dd236cc79882d70972060c02e8537118a229c35889e09eeb307c7b9c5ef1ac6281c6088f4f15053d563188f5485a70b4c52b4f719cee19ea7b7ca690f22299a7b6c58b119a2cb47848f5b1a5e150c210841f19aa016c4514f6b8e3630a220dc58b119a2cb4784841b1eb634ba20dc06100ae335420d88a29ed325c459648a59ece278436282bf11493d9e35486a711453d963168f3485a70b4c53d4f638f162b9a169c2d315093d867848cc71eb7148429188a29ea301140454ec998623362192c58b102e27c449a8ee31e6227e44da89ef175e060c6188f5107360e64426832e85a73b2419282d3150d30861a18c209eaf14745694e919d220b62763c9e113721b0a169c7f905a63b1c7428a509d8f0b4c3fc8c1f85e22a0a604c5a5181112363cd8afa85a71fe415c85b7091a0edc1698f5b1506162c40b89f113de27e449a89cf175e26d47988ee31b660b6402e806303b60e6c1cc831b065e18c442688cd1d8e3352197c58b1eae052c60f41db8572162c40b89f1126a0b64031805d1dc63cc44fc89b513de2ebc4fb88b31286214442986330c623d8479e88cd165a22ec47e892519aa23cc784814b01aa1a0c197850502e6004c14c81da9ec3097c132826903b60cbc06a88f5117e004a7adc5b7031a060c0c48ea10b16205c4f889351e623d44618839b07321e8479ec58b102e27c45dd8f3c9863162c40b89ef175e214c318863310a227c449a8f3112862eec0c182b91eb606247848c309eb73d4c7ad85210a86101c4ad4f5b9152229c47b88d101aa3d6a750c80115e50b4e15c8a511002162c525881713e226ec49a82d305b23a8403187f10a3a14e450e8a450d8a1bec37f8709149a293c2d2844d1cd215cc64087ad0977196401c42d38b16205c4f889431002292c15c85b70976061c7a88f610c4218cc318884d05a6176478485d1165a032c7adc265065d0b4e0c3881713e224d4798894305723d4c7b182d31eb53d8e40b89f1177634bc2a58f0b084233527b0c58b102e27c425d88011496061c7a889351e6227e44da89ef175e2eec1db885307360e6460f8f570296018c3d08f5d919a2cb466a8f090842152a7a8c58b102e27c449a8f3113de2ebc5dd884f10a218cc31883991e7b23344688b2d19aa3c2420d8f53114d12363fc848d1e7a2ab42c5881713e23d4449a89bb0b160ae40c6870d1e323a827a9c52300ba34ba20dc5210836150a79ec5b70ff212347a986330c620e4c79e88511eba3d7e2c58a829ebb3d745e589fb102e2a0a7aec2b907260d0c2db8f3105ae0174541881713e2250c7adc3291e360c9a7acc5a50ae93d4e2db8f3d0572214c1cd839907262ab42c5881713e227e449a89b51e623b8c60f8f571ea6052a7abc8fd11fe23347848f55983a19ea7a9c06305b206347a8c801154d3cf650a8c111e7a2ab47a7c58b102d3cf650a89371e620ae450d88b71426250c1c983431d1a0ca41938db305ae05b479e448d857216dc5288a410b160e4c1a1848d102e214442989f10c6618c449a89431e620b5c194832700ba3c6a7a6c02112ca10927a5c57f1a313d263c88aa89e8f314c5554f458f162bc27a1c78b15553d063e481d50f993cfe2d184889e7b017406a8f3b91ea229c79cc5210d6223e2610c0631cb6308416b4f3789e6105424f448d943622dc50a893706860e4c2db8db31d1a12ec2464f358a3a15a2746c343125305041e444bb831e2004525448d942a24dc7988a1b116e284c4a182b907260d0c74683c706520c9c6d982d7005e00fc0b680d511ea23dc48388a7125222ac0c9841f052e17b424687670a0a12ea799c51d11f13cc615c834b1e5f019416b4e8d943622dc5098943142a24dc15c839306860ca419382d7078e00fc06a82591d193b2678e8ec915093cb609683f89e570b5c07683289d8f3c943588ec69e4b1d24256874e850f27c44fd8935128622dc1434ec99d92200c5614ec99006290c55f82f110022ae4386893d102a0d2c1a489f113de26ec4e78baf1d9218cc3188f2510a20e6418d8b2d1e4e2d52794c7670a0a1f22793c6a50eba1d22792ca4310022ae40c685c58d4a1e8c2e24ec990023b22791c14b0cfd0a1e15c839306860a1a49ec18d0e1a24f46d94f2198a62c0278fc18d0d913c763fc8a849e370994602428785ae0ca41e38e5b079200fc075828700d2237c4684f0f89ea36f2745cc2f1d160ca2192c32514ad3b1e35988a31e1e2cb2192c32514f53a2e4978a1a864b0c9454344a785061f3a192c2b91e020c9451e898f05e23a2c31386330c622ad456f8ec70b162b5c40b89f113ee27bc4fc8bbb126a273c4598baf136a3c3c59688d1119a23f449284a712b63ba47848cc70a861514203806500ba2d5445384af02e21a0c66c814a9e1317c42f68b549dd30bc4771c2b91dc5129e45f8ab50b160bc415c87f10a42148c453818319b20b646d9806500c614dc1a4814b16aa1a0c28084a70a0a004c56d82990e4a076c77481730f0e1d3a745ca3d05e229d42c5881713e227bc5d7884f1d163b1c56b878718a61e6c56d8f0915b13b1e178858b102e27c449a89bb101e0ae40c6870d1d8e3c6616c8f178fe214e43624e8b909e251c15c851f1d153b2655c870d1d913c5640a870d1e27200455c498f931e2a12788c4070849) (ReplayFast.packedGroup 6 0x27dc143893513ba2a7c66e8887157a1c3c6c0884d1f5a1f2471fc4b916a922c617786310c6618842ec85b7057230c458385d1019638fc4288c21155a221c5808799165a3c241a488b11dc538fe61885ed0be20bbc336866f0c6221347d68fb31e12221c1a48ee3160224e4499893b051e27744a088ef1c7e1f32142ca750b6e2a0c336863117923c247d681da827f16dc0168285150628f453a858b027e0cba142ca3d050a29d42db8a83186318c4319841b073230c2142c28514e93b263c58abc850b16dc541858b1f6e0a140edc2f10b163bac4f889351d92076a142c2f11dd627e44da8c110c6218cc1cc83931b9e2a1444388cd1eea2a0447e85051df504fe429839307320e6c177813f15822afc54f8591169a2f2444389f113f22af449a89b519ba3dc209fc2ef10a60e4c1cc839b109e0ae47de8b07155a221c58087971f5a23cc09f834903123b8c14289330a463d6c4a0820d065a006c06a413f85de1634031809b027e26cc4c489371ec23efe0c182d89f7b16345a6841b13f226d47aa4cdd85720d2c66e4c2185723082618c0630b1a0bbc15c8b4d13e224d461882d88837018c2c682ef05722d345e489f1177624d416c818308351fde52088870fed3eee0d689f713961b9a7dccac1153e221c7004f21960e2ab44438f20865f214c1c9839907362f247db83259dd627e44da832e83b70bc419281da9f6f0bc440b8b631e612f261788bc89f6b39dc77d4fb3909a37427d8ca37144a221c5194faf869e20c41188326881b1e642064fad87360e64596499b8ee2266a7d5c591102d00b60168a569f47214c1cc839b106620bc33d8f55069e12cc48f432b864e0cac16080d4983f0d1c0a483c8805b00b454342d38b0a2b4a016ca3d14f600b41698fa30ffa307a7d4c6a314f9307e60f8fa88e87147c3a14e2b8bde38aa7d4ca3d14f600b41698fa314f2177c6b18a07126e26842744fa78bbe189c6b18fa598e2214a7d1ca75057217bc6b18a07140224c45d78a790c4e147c42787438b7e1d0c47c402d805a2a1a7cec123023202aa7cdc1250c562cb27c6c6a30e021b12016c02d14f53e2649b89449e5717ec45589a68a7f12e42fd89a90ec60082016c53f05a63e340168a3c91eb23144838ce7032500b653a802d05e2237e3fe8a82805b29d446f87fd0059237e15c834d1e5500b62db82b9069a00b45038a01126e25045d782d70652214c01f863301aa23d446f8f9d00d12e862c88b4c805b16dc15c834d1ac620c42f98ba11f36214c50a8a13143224dc4a189b505ae0ca45aa88c5007e3e244bf88df005a04540348755150616447d0c5090d013cae71c8a07140224dc4a08f2a9f3f38e461f8e309f3b18c431982b9069a3e6c5038a01126e25045d782d706520c9c42880551e353e6e318863305720d346b188310be62e845aa8b2d0f46214450a8a13126e250c7c4832897430ae45d04f5f957e0bc47cd8817102a164458686fb0e0e1c3c5138abb1ebe2af27cdc2b9069a27c44f78be7126a250c5d78d631c720ca442985f30c663e227c6cf8d14793e4650589b50cf93e3629f8f8d1f213e6601e85290ad13e5e5aa8f5116593e46169853f183e3e427cac2ad0fdd3e4e0c482da9f233e342204f8f8f422332247c399073618c442688d1165a229c5aa848f0ec21ac43a34f8d8ffa29d27a8c6311eaa30742f98eaf0d0138fe1cc839b057218c43168671118e2cb447b88e716aa08c419680d51ea238fa220c441140e24dc4d084e914e93e1e21986d689d3201c53e444187320e6c15c834d1ac638e441885f31f0e24dc6088ee305ae26845aa88ab12d223847c6866d0cee3e2c2c880690006010c47c8b2d102a1614383844111861cfc42784e914313e364d088171f172afc4038af29f0f28541a688311ac617cc71c839907363e1c1cc839b0c622cb43b18b549eeb0e4c1cc839b1ee9011629480450ad13dd640b89f1126a3b8c5aa8b2d0c623dd27c4c2b91dc60b5c455803f11ee03527c3c8c3109d3dd650a89b311fe3dd45964bc997923ba27bacc1d02961a0229fca8705a63dd429f8a7a9f0b0ae45038a0111f225043a2832697433b8c1188ba112651cf6193873d10a13d7e6048c81185202443d680388a7f16dc15c834d0bde358c5038a01126e25045d78329064e21444298c2f04ca188431986311ebe3e142be853f148a231c47b85731f0211341738a4d10521e443978a4e8a7f281c1a68f8705ce14fa7c3c93705720b5c299874511f13e162f78d6314022ebc42986310c6621441a682b912820c9c1328329140e24dc4c485b71ef6231c59688f701aa019416d854502da3d6a7c1c06505b53d7e31886330bde358c5038c111ebe29447bfce851e9d3d7e2db8f5f1efd3e0615c8f3105ae017406a4f7f8bde358c503893713120ae41a68b2d11e63dec06a806505b615140c18f5a9ef7148c02e85449eeb0b4c7ba8f7b14f52ffe31e8bfe9efb13942b34b9b8c7a2e6c6244f7b947a3dec17385ef1ac63df429fc57d140e24dc6d28a0105720d347bc818d10520b6c37d806500ba14cc29f89e10d921aa435387710ede2d227becf7b05de0b9c2f78d63069a28845008baf141626d47aa8a07126e0e641cd82b91ef2063416d805d140e369459685b51ece20a447c86fb1e2d3dee2f78d63140e24dc4d08f798ff629f27baca3d1eea)) (q (ReplayFast.packedGroup 6 0xe34017850705113fae114828f0ed2185c3e885010d413e0e15c834b1f052d3e15c8ee31e620b645a78cd48ecf10843b38f1e9aa30bc46a84fe59fca0bbc15c878b109e285449b8803157e018c16c818d1d413fa63528fe78ea61b027f2c2ef1aa13f7e77d8fdf1dcf3b9c7f1c2f105d22ab2773ca811b9e1e2c4288a151436304445b89a51dcd3f864cf8ad69fbf22245424fdd80c6151a7edc59d16693b9e55683431dcd3f665838b0305e226926bec6e10fe2159a144c799051235f27ebcfcf1faa33542f9876b105d3f562fa835110653f464b088c49f9f0d3c7e6c76d106133f6619876519fa2e1a6a4c67b1a9220ba7e4c23b10613f061a788309afb35f44284fb585ea05241e54f9f8d5e06bc3714f938eb21f2a77dcefb14ad3e164af8b55031637527afc79b14cd22fe45f88c49ea3141425b87c89e47147c2a14f118d62229a044c14701f219f201ec03d01113bee0168a86986330c40a64e07926e0b5a016c02d14f51f1e1cd8399119a25f42fb85f91d861db414785070f991d0e3b587c883af0d34703413f9b020d3409f402d805a28f209fca13019f2f9c633402d819e0d3409f82b9005a3d7c0eb8fa714ea17bc6b18a0112822ebc1948853180e214409082b91402250419382650652281c49b88c7165a23dc7c285231eb603540c18f82891f30fc6b141d783ae373a106c2ef1979075e44687430f8e3f2c53a862715020ae41a68d63140e24dc50089411412274c4ee8989109a18c41cc839b1f5a23444798efb03ae017403280d5065a123c3b6828f041a1f347ad88a70ce623e42038542891f0ae46b18a0112820d341cd80650c623eb4479862700ba03541968399118e24045038a0b136a28244e98393091e3ed40bb853311f1075e16d81d703a6060c7ad85450ce61f3c5404efb85720d345c582d71dc63cc40c1805d091d380661f82d68f8f0ae41778f9f069a3f0415c82ef1f3e213431885f30bde19bc7c98abc8e873f247e687c70bbe28045d7884f0572281c49887431c011f1e7e68a0b136a28045d7884f1282281c49b891507260e641cd834d05723bec00d801f03123c8c7e58a7500ba3c447d688d711a238bc4798983117e244433f80d5002614241968791051e1f1c10681b703bd3c463cb8a809df73f3450589b514022ebc42782b9069a281c49b8fcf1c023bec00e806505b6060c0c68f111fa23eb2788c98912be3d6c47c8f110a913bee42782b9069a24dc1c9839907363d4477d818d05b6017429988f91ece23fc7d6814b09b619fa7a8cf511c5e19f277dcfd11df62a027e7c5f51f9d3f4e7d68f3911453f463cb87fb15e13f3e2f985ef1d861e5c55e4fcd9ac63f2e2f78a749f930d3415c82ef1f92281c5008937175e0b5c0318e009f930d346b18fc7906217bc3aa8abc9f8b149c2b34fc19ac6281c504893713a60b5c5c58ee31f813e4e7d68ec31f260a3c3b6893913ba1f327e0c0550306123a7c0cd631a9219ea7bfcbe715023dd61a68c6698430bac61040cf947a04fc0168f5f019e2a1279dc1ad18653b4603f8f34941f14742b348818e3e30a2067c88311023cec76880cf07260d0c1748293078e283c4a940cf85722a7c55186270a3e176c6c68a15142623e44a380ce9da30ae455e8adb15563dd4313851f0bb60e4c1a18a131286251c7684f3b8b6e3f0450a8a131436250c45b8f3b1efe29ca77dcb2d118e3c244808efa9e7724dc15c8abd15560e4c1a182e91d1a0b5c6d98329007e060c79d8f809f832a0462986210c5a3f047e1c3931b013f066e8879115422aa47dec5a316693e4e1778cdd1dc62d527bfc3931d9b0d0c7664f7595b6343c5554f738726214a7afc7fd027d3c8e15c83491f252fb60128bec9e373c6c2e6413f950629ec742813e89d31e6c5264441919a23f44be814b003a142209fca3d027e3c5427484411f4e3d7a78ac5ef1e9e2fa46b144419ee61102274c13f069a24f4274413f827e28546088f1515d6292457482f1102a1c344008ae2819f17842df80cf0b813c5609f8f75150628546088f1514a62b042c58eea9e2b28546088f151efe290a78ac2f11dd6162c78a45e18bc23c8a7dcc6a515e53ab633e867b022e052c2828eac9f6f0e4c1a18e5a9f67200453e4f75827e2854608880314a62c1c17888150e1a106a7b8c6b112b53c8e06685c09e431e6c57e4f1b8266175277dce771e4538be0a58c31918e2402458cdbd0ba91fde080804d00ed106e4038af4865f29cc4438a80864b040402680e5082612fc192413f9e0204fa192c035093d0c763c58a80850f0ae4192413f827e29ea142c7151851076e15c82d706520c9c02e81211e3504fe016813f03b6214c1c987f710a60e4c1cc839b109e0a14177828715822afc55a8a9f0b222d344438bc913e227e455e8935136a1e5c66e8fad16aa39dc2ee867a850f214c18e841b15b90a1653a885307263c842c5832e83b7189c3198631148e2b7c55a8add0b1630c45e48eeb1f6e076c4fc839907263eb44da88c715463c24480888702962b6c73b8682827f00b409f828510a60e4c14387f78fee294a143c85307260a1c7dc885307263c8420dc85307320e6c42787a108350a1e1438a74864b0d2c717428790a60e4c2f88f2110a60e4c1cc839b0b162f241924285947a19b433786310c660a1417788b115822afc5e48eeb13e2) (ReplayFast.packedGroup 6 0x33f441788310f9608e40b584b504b603ec5aa88c9124e242414a8b3703213b065aa89fc938b1e4437e876504ce097461989c50f953a3e1a685e518c30b5c5df8544979321fc71d4b51825e02524fec4e312770494596405580aa0af416b47cd8e5a1b4e00b84848a7f1aac5a844078e1a20520dbc1b7069a1f1c77d86d30f9a101c29f85b11ff914fe29f8af3069a0ae47478ffa8a7f15f47f58ffb1275101e18c882b070a224429f8fef069a0ae42038ff2927716c42d48a268a7f0d342be8eeb13e22f9c418875113de2ebc5e4866b0a321c943f287870a7e213a3e6c1b7069a3ffc53e8a830f9a06dc369900105e21f1c77d831910560e1444885190e4a3f4c5038a0118222ebc40a88170e0e160449d815f0d421a7c08886210712213c3bb8ec0927700645188c6114511f3618c81b710561b4c1c2834d0572026c00c87cd041a2f2c506893a8f9b1f1c77d809b003227f43e68abe9feb18e462449fd863206dc41586d3070a1f1c77d809b00320bbc28c87250f9a121c49d8a071822205440b87070b122aec2268ab292770d343e38ff51df51b4e0db89fd0da62a0c2be8fea880f018c106893312762f2c45a8a0d1ac620c42fb8751175e0e4c55688910d6a15f428c859d0e4a2b3c3f2851d0f0e151c4f0884f080e109431e895f1f591b4e0db834d0da629f47ffc93d15051b4e4fe8a831b9e0bc40db838d0f8e3bec4488fd3140e304440a88170e0e16047ff815f07ee29fc53b86d3016e30227e9cefb0f8e224428c834d1ac620c42ec87510d42057c00c8fd29feb358c41885d90ea23f4a4fecefb1fea27f27feca35145e24f6178893c9ff70d3417785a91ff93fd62d48a7493fb373c0db834d10560e343e38efb112240044068ff501360064448834d0a323fec5038a151ac620c42ec87510d2e1a84310815d02ae213c3c387eb054e0ab401489fd09f200e2800c80714e93ffe00c86d39122146439284890da610c43f287ef0f0e0ab4014815d0d421a7c2ec86211aa6358a7faca7d1fea24f45414ffd957e24f455c4ffb85de24dc60889a115e6205440b86fb0e0e16242438aef089a2b227fac2e705e20fdc0af8a348c27184c30880289fa7224428c8725090e1a843f787e509f6055c7d9c2a7007106de78e81b69d1f08344998e8f0a3a3fd27bbc71b0fc93ce631c884e836f1f1c79c81b71505229628c86a0836f0bc40db893d1f662a120dbca850f820e641c983491f660bc415c818d0e1a20544f889f713de26ec49a88b305b2017478b88a512b6243c49386a90d4606da7a0c51f0b813ce67808a74973f368c5684b6393e220524d6c2ad0fd51f3628c8b9e836f06dc14cc29903b9106e401841a8f8f016451e46418b1e018c5a6859596c60b5a0efc5811e6907663848a4a827f05c40c9405983be3bec7bb8a8100b204fa0ebc0ef1e5502a603180a880b3075c54080591eea281c5008baf141227747a0880f0cd61d544c482ef109a0e641cd81d9183a1f1c466897d1332190431a851f0a0e12bc2ca85428c830e6c1cc88d7135a234415c884d0f8e2624320851d11f21f3425785491e721acc02e88a69e8321341a682b91eea281c5048a01126e27745d78b8b05ae060c02e8fd30eaa3d027e9cc1d1fa5016654081d71ff621341a682b91fee06343858765106237745038a0914020a3c6d2893713ba2ebc3618f1f05b6076460e84af1f5a2d5402c8f669ff72a044ea8ff68e7b251450a873c9ff31ab447c4ff78ffa1fec55c4f779eee077a7fac59d159d3fce2d48abe9eef2a047bb8a828f9b0e641cd8b4283b31f240ec87cc9fe31d943e44f77869a0bc44d280cf819e27c229fc9f117ce358c1a68831097224d417882871d8618e47bb853e9fdf16c451a4feb9eee3baa0ebc1d715013f962f485eb1d853f7e50089310b7d24be4978a0c91f722d447d4fd982be1a6a65ec2eb19793b9e28e8a429d8f2a9c750c70b1a79316662c86409d2333dc57c41df9e3a077c51e4d758c9e192c01c4d5196ba32c66238c52969f2d7c46c491593ba1f223b3c39903c31e6442841df9dce3f7c15c8efb0632077c31081e10ece2c1c48a8acf0b3a200457989ed031a2d3c56e8803157e147c35287531d8d2d3e65886031fda35442e849158c4218d456e860310063a8455f818d0a3a2d3c2d88914969f063434d815f122b28d417780631d211d9e54282f1134a27c449a82b913761c3c5a7880114fa06343b382d91e2e24544ad4d5182ae03940278c1a8093147c15c805d01a201225a7c2f1134a27c44dd870f169e34f60c68d74969f20044018ab8922b1a9c3548b4e83c32c0458182f103c227c440a870d10022bc20f0c2f1076e0ae44dd89351dd2200c55e880115e2063438682d9102a018c78b805d13ee27bc45288b3117a249c00981e303c2096c14c41df9fbe2a040ef8d3d1fb1077e15c8efb1fca354451a815f0b62314c50a8a13142e369448a89371fd627745678803157e3fb456e851f11f2077c5cc8afb050a113438a86f704fa1ef4325850d0d3d3fb630186430d353fae77d8d510572200c55f851d146a16c44dd893512b6314c50a8a17122a27740ef86b51d413e0e28382898042260a0efca3502be0ae43358af313da063435386a30d521d9c5a782e71f063fac5aa8cd5117a243c4bf88a10026017465c82db05060d040ef83f7036e)))) (q (q (ReplayFast.packedGroup 6 0x1906179864100c6313a8b3c237078d45964098b650d89458e071833ca2c31d6c361515f869a0b5a39dc5bf0e76213a144c2890a112cae3b28b2aa2bb17bc6d4c7551b51456e5f391598bca20ba8abd0b10791455607185d49d27149474990c2a2a738340e04fbf85763efa8a8c7510fd1453e06380c9009602628a6c487202212228a5c031122606d28a4c34714e1451e15787e6a28b0dcc19b43718ea61d1a1b7c36f06e200a28a1c62d109e159c272843ea2831c2440941e184ba078289fc82f10661dac1a88cd49afb2e246378d7ca27b133c08880289e0b14ac782513b8e3611342ce86f10ae61eb46ba5139928e16fc7a0885309c2047c01f80ed04d6231c4688b2d11ee229c7b380d3057e256a89bc6271a82162c4f889ef13f236446bd8947175e26d42108f4110a63d5433d811f04d637ea89acda5126e3fcc36251338a3216a434b51318e3a44be0de86f2a25b0d341ae839d12963352895c4470ded44a61d38864a24f21cc892c7b522470e944315121910e0abc3f74c0d8ce219b4606511f90a2301c08c825f1659447628c88910d41446e223800ea2332c8c5b28b5ca04b40942e84c518afe019488a8c511a31445e28285ed21f944560a385f10cf9444e0868076a2230a4448f4fc588023f127b0c063029243c486f80ad1ec222f400a502da05a3462887cbe712b620bc71c84050be617bc70b4915922a27da886c635109d442e261849ea2134194409510782060392882c4c70905440e31a8d8ea203042c0b1493b89b224ea87fc63f072e215287ec62d0cf543ee1ab8838968f108420f8b46a1f3146438d8482a1ef15ac2718568814f020c2b4811b014d43d60c58185169143ce28e8547031a43c420f82d905ba1fcc15e904f0d86229c11e88c4a1e3061c15d82d8a1df31e42a350ed8e6220a2875c64d1b45123e2478b8aa1d318d46bf50e790de218a872c77106b220c2871c70d1035438631a8c52a1bf0d4c0c782dca1bb1e6c6bb50db86860ae44cb50d98c76214a86bc63d189143560ab83faa1a70fdc1f987e31125434621b85010905433e28887e4a19b052405350cb827a383a863c5ef218d43261458e76a18f33243fa8cc6a18b0e5c48f50c38c6a214a860c86f10c942fe5f38ce6a17b14943118568a17717bc68f50b98bde20ca08cc1190236214a85bc4f7093d42d613882b48fab21ac3ea8864a1670a4c1ab8ddca1632f9c4aa50af824a31aa856c68309b21422855c5e5106542a628f85e50a893b861a98ee0a14f0ea419b50a586a60b54851c233078d42862f78d62a13f17bc65f509d8e3a1bca84dc4e30dc1426613f83b2a12f179431a8fa5197d42561ab83c69e5f0d547974c0d902e30341e4509390a6301c62c5091914627f2847c3570c8142361c5833899930d5c03185ef211926360318583131a3322846c2d7126e281c65f508b911a1cbc4145089911e421e2d78828a10b1e2c5be508383821be2840c76f1e3e41fe25a882ea0fb00fc0694fcd86ba3f32694cd290ad541ee2848682a0f3189c42985c1071a032c19c436386c625264558948a0ef112c2414c97910e325a83ac581102d41ce2fb882ea0e31384837c403092d41b65f48f4ea0cf147c8334d5d8e1235744094361915625241b0506b8bde3532834c5ad01812d3e3858b4ea0cf018c7475031806640c2832c9e113dd418e1d1906186da0cda82fc367066d3a3613982b287230e44746505d873638ca82dc2f30c8141664398caea0af160468c505590e22182829c4af0962347a828d04f079203d40788d18a09f03ec07b8d18a09b1e5c318884ea0970a8c1405049850614043e850478c8e2192822cc85140d410e1a68e48a083332c40b503f8f523daa35ccbe70d7220ba5e5c70d17951ae65dd895b0d72150a5e5c2f1031a1a9436189b913862d7c4f08bcb13ee0b642998818a07b057c1fd503b8e1a0634689cd13102940e609c8133067540de3288b68936f26dc16b5035819203140948164a06715fc0a48987199140c601a87baa05f0e8c43c8864a05b3dec0c7818720570194814c421083e2d22813c9e11401409627a85d48d1704c41d6416782ce0584345812b10c9408e05f9021825a059280fc62d1cc9407617d88169ae3063c6b8501b804a008c3c250198e5e1222597c43908762cba80bc51f0bb6331a7eec51d0b063f7280aca071061404e28c8486a023104422b500f8b063322122c33f048a0e2a806c339048a0cfa805c7c917522052804c26102e6085a803c2930e1e1f3a802c35705d206347fd50038e161a943c586c11fff374c69ec9bb13b12d3e3528b4f1a793e162838f8512fd3ff6418882f06b60d642588f829ff7369449b86c31fe71fcc16a4fef825a05827f5c4a908453f4e2e885d7022213040144d5b8d520aec47c4b47830e2d1a67ec35d0ee220c2636c6a90576256a4e2c7650d461bf43c88cfd109e27143708c6d1ab6271c69a84b513762f9c4ed8b8710621f2407d82390042307433789830a0d27163c88cfd10a2271442786fd0d461d947e989db13b236945f38b870d8220bc41884b501f608e47604fd38f2233f442784e310a2271409286fd0d461d943e488cd11ae25f44b68fd30d822d7c504882f096219bc2834fd389c61004257843d0c5a141a67ec7910dfa1a8c3b28a151426285c6d28d3517ce27745c386c11866) (q (ReplayFast.packedGroup 6 0x465e8cb924783f60062922c08d001d490e4e28a68a483147428f8a5f0cae298291fc20b0e9148f66bb8c7122d548ee0dd8204a473024c06f8050a43b167c2b9485792b6284c42b46759aa6330a07ec131007103462d1921c80b717bc6618a0913a62df45bb8a01126227745038da514161d6c3528b2b19d21b0c3e487cb083e05b4116850304b239dc596891b12e23d6c4518b85092e034402d85e106a219d407e52378e3e48d609c86f30de248ce27c8c24a46329a43c58a6ea09705e482581aaa45f335448c8216a45b191401c522ba2d648a66388f72a44f06fc0bf52258f6a00e2911c7b10071488639785190b5e422c34b830d0616006480c8487082232a290fc72f0b5e11fa90ecb350945486e2bf86230cf548663ff8a56a42f2aa45528aab154e2a7c55086a30bde1d9490ac51d2427409c417520d9526063451f51c78ffa471a900c5d70b9a041407251db88fe105422b44a38ffa1fec3fc87ff0ae615d485a881d094647cc8fc920109e6105424491db10d604d4612803904ee09c4906808f002e003c0bf81ab004e127a906c5730aea42d4410881d0ffa1fec3fc87ff012a00645a88009040217440d484c12417008c30f51db8ff215cc2ba90b50946480420a84f310f21ffc42d91db241300cc3dd5203952e1d9454951db807209e424f8025004e13041c585d1066e44b602780e4a16b21948ed886089473c742b987fb0946281485a44a38ae613cc20a84a2a16b1fec3fc877d0ff629f485a8f1d24021ff4902882f140e34d440e84370ff61124222851b086a12248968abb24122af2896c7ff0ffa3c7490285751b4a34d49058091002e00e44178a0114fe1a8c901878710d60ea4896920ea41734d44c48f1d10f21ffc905921124131bf46a350b58ffa48043fc86190aea10dc8f5845f216a00cc09a92078f7621aa901c6a3241142d601287ff0ff221e401387fd1e3a481430c857510421fec0b29203012a002401c81a9216a14042688419105e281c4c4920d240e36944c4920b242236ae3518daaa423299c5728aa9218e28c2905ca6915ce2aac8638a32a40f2aec55e86a30dfa2caa85ac7fd1e3a481441088790ffe481c1d490b5184a07fc4178a07141228046d289891a6a277490686a52416483c89691c7a38e2a7a907ca690f12299a896cdc113c2147c8968ad8a41b1fec3ff920d15c5481e3fe8f1d240a208443c87fb0ffe21ac3c3827304fa07fc4178a071412262469a89dd240e482c906ca65154e28bc8638ff6a4171a949048af9149a1c2c3e452098dc21c0437e8a4ea40f2b945718ae70d461bf437052059c562adc2f28ad4a407023c03d80c888bf117c23284d0a40315d443c87fd0ff21ffc2eb85cd025e013c0828e5901ca112422291fda3fa00e28ffc4c1093d47f600783a923f7087c19b51f9a3ea175c2e6810523ef131c30f51f589d612f428d51f3870e175c2e681050996187a866c06305d643328f8c10d071547be1d383ab155e0d0c54d51ed84fe1eea8f5c65f23c947a622b91e7890a121c2628434a3bb21dc8ee8e3aa3cb11242b951e38b4e28c28f0c3a50071477e1388206a3bb167c326857510c215cc8edc135170147665648aa1159a29141ab876505d2265a8ebc0170411475600b8206a3a709f401c51d194e6332451051cf999228a28e6ce2b105d44b66a18a469d631fc4758501f86ae44b20dbc2c5036d01660e48058a0071d4c8014e8f8a3e3a3a6b8c3b7203d1f1e42587c6805b0b1401647b98ebe35c23dbc1010051186e3db80370f71186630c80250c3544b61af912c836f07240db46418b1e190202cc84b00b13a3e15c8e8e8f8f0b143e3402d909600b2833c2b920cd423e17c908ea0770bc481d43718d4a0dc286dc2e921b533261758cc89dc30ba4770501d8b124072753c4091d4d3ace2078eb29a0f1aac683499b8e02266a898c7ad22613fae2018fea96a3013c5a851cb883211fa8e4c48509da12228e2c4f92389471e3fe8ff714862a2c55e89d585d227528e2c71f0de1326664c803896ff1ecc5bf8c250ded470e5608b0b1eca2b428e0c9ef175e34125e3cbc70a8546fe2f78dc8a37b27c47a74b5782822d5a8c2c1e1230946ee00580e4a373169424450418b1617bc82051b7869a26da8dac631189146ce5038c11174146c61a688309407280c40a51af8e2a1bca8d6cb5f1412330a4a4c58521790d964a4836497232e4424051ab91c201a28d4c5ad0ab941168228830a02b0d5c80290149c5b2eec4dd8e2ca34f002403d51a5860a16b403a8e4ca3470f241e6825d052d46861d188629c5b38b42a1519f90e60eb28cec6a902d61b0a627c7090d4a313a62fc7a918bd466e3d3885104ce46424b1c963125546666ab8850a32f40648088486a32b08d414b51938d4a34528c8c6a30dc5463e0d5817ea18f0bac863518d8c4e213a7b2c57f1ec9462e2ef8cc2a3130bdc2034d598f1635646e951878412081c0bc81a8a30b1e643e7518381ea0f228c0c5eb0bd22d528bfc85322fb048c2b447c3930a2eec4c48baf13e2281c42788130f8620ba8bdc51d1af545e61ad91778bf220ca8bac5b10d3144461459110a2e71ae42124d83871a360a8b8c06305b945be041863f0ad13df62738f7c97ff31bc5d78bfea2db0e543d38850a2b7456c4f8516b868e20c28b4c4d909ce1f22627c7531a29) (ReplayFast.packedGroup 6 0xcd41988b0d26be4d646d4882b100a212403d8a5711360f841ed83b701923ec67d8935313762eec5fa93549b5318849b087370df636a40cb880c9b5300d46d4880ca67b17bc5714da98c424d7c004838d02fe4cf44fa8da8a6b31c8c9ac81790df14d8e3529164a6b318849af8009071a1bec0bf933d13ea4d64424880d1b524d865818b0b160e354457a535f95722b0c55e8d51157d36a69ad8b0d1b520c0406280530a8e152c28e85ef158d4d6e4c2898b175e2d7c4298d009b532814586807905ca0b9c9ad935d0bde36a43f8851d16562b229aecae322322ba29adcb0120822b9a9acc3b7161a224c1f083db105620140638a5726a626ec5dd8fb126aa2fd455c8abd1d42290a9aacacf15922d745664fb19f6228e451a8d51145d4d2e006865b26aa4d2c394800d0cb64d549a587fd0cb64d5e1c385cc8b0f4d5c9ac8a270b0e2ada9acc57f0b0628b29abcac71566163451453558b9a12649a2534b8d9a4d2c1989024a6974d2c32d85cd09ee21829a9c9f126a3204c541534f966e20bc54f934d8bde2a929a5c65b074600d4004889d0b9a126427984eb070e40942d485731016156c23a833501ba1a6404c802902c2031418981fd03f209529a4cb03155e2bd41769118a68f12640069345103a22529a2c80326871b3421a534189623caa99fc0dd021a0cf299ec27b07654cee097804f01314ce657e85e515b14cde012802707114cd64489256a6671bfc8c88bab10294cc62c5858115da190c569532f83420bfc172532d8eaa1e2435587030dc21d244e789c6a65706c43cf86e2853306bc14c5329898a132c3505327855e1c7410348b1a04a22c2992cd1f0a86147c5625323884e120c990c4bd082d4c7e0cb923aa63b1c241768d851671326e28c8c9aa637146434e53198a4a188c2c28566a62f0b044f053159012295a989c6f10df21c5c0e05311833a0b92987c09100714c3653e930b8ea62a02491c7170de5033606689229dcb0bdc77252d5889a4b52984c38709054c1e73f8da2a60b1c6c37a53038ea62b227ffcea10ea63ffa980c34d236224bc19452ff91e2034a873c7b121cd4bf62cc91e4a5f7061c45052f98e464aaa97bc72304014bd615181fea5571ecc955509d8f524272747c06315123a3c55752f388a6003a978c35707914bbe38b86f6a5db25ac46252eb84e21faa933c4fd24cd4ba69468aeca5cf1fb43f2824d05614b9648388c4a5c71dd43f452e18f5221f4433523fa47e0cda6eec2931bb94b7e22a8038a5bb22744324be5868e307c5f28954a5b7081c102824905694b665f38e08a5af092415952d58e461bd2969c545187a3532912c7b324493e3e22485789a530a943f44c278a3a308a1e1c26f05650efe3d18f8e8777160428e8d2925410ee62c2862d0bde0efc41983b920ea27bc4fc8baf136a0eec61743b98c5a0ee41e18c27185d0efe2f7862d140e28045058c11175e26d483a8c2f077e19f2968c58f16994b3e01b80290fb60adc3f1c77d04a91f6e3f187db04a90de61bd83789c7f0d5c4ab8a07142a42541e48b37197e08dc88f80f51c7d166e2cd8572a59b21c471d52cb94420be45394fef8d423fbc34b4d8b8f36362c67b4fb585263ed2964c99f0d462fca963c765105d460618f87489fcb27c44f78be7175e1d9c8c08fe50f2e3ce27f2c39b1f9e3f94466913ea30327bc5d7876713e22f9c7e78853180e18ec4668b2d230244fa39fc73f0b7d4b161e9885f0d39478609c865123c14a76355929ca5871ed4431529f8d564a7a960c36b06d200a295fc71519310dde1bb837500514af63528ce70eb635b295dca450e1a2b228b3c23d22cd428e11c90a2a573087419b52b7a56e292c3838aeea56f1bfc3868a4ca56b2ba42ed8adca56708f41b052b1a5622bd43fc8af2a56320043fd8b06a0cb14748329074a55f1bfc0c78b87047a0b52956c71b0f564aae22586f4a5531ea462f86f108963092953c6a30dfe1b02952c60b0c0e00a2951c2ed16494a862c08812a53f0ae4176929da0ca2c928b0c6a522c14a6e12781a8a5330bac02a529790f638ea94ac65b2527197401c52918c9a38ec43083ab170215ca947c25304a20b9246ec8dd11fd0a266a089f9136a27bc5d789f117ce18b428e85850bde340c71c867d19823d54429811904d638ba044c67b01120a22946c5ef19854a2e0a0862f1f214a2638f848308fe16d400c52878ae615ec2d28094964315f4590528589ee4a0e2eb8ba70b9a4a06082912ca4ff29fc53d8a831a762a0293ec04b012949ee1d4833704f221aa722c1391c8949e613e81c0a4ef002c0048435004e06a2689c7091a2543b6185888d21d949d60068220a4e71c843794b978e462e5a938c7b510d544de37f858b1b22176c28f8791226d44b6097912ca4db04e4936526f8e221bca936c1310ba149ae07f869ca4d3037419e526784fe04e401c52658e664752931c017229d498629886c4a4bf005c0ff4ea99d522c8a92ec7b30071496e28f895aa4b33534534525782be1a7a634c9f117ce31a283ec091089200e22e1c5c30b7e048483e52558f5e2182929c0170901494615087eaa49f1a94593524d874e4782925c2ad07f9024e049800ea49317bc316857f0a3a28545098a19131226545f389b51a3e34642b3882f106643f421080f708761dc41444d498fda1f9c28087511a91))) (q (q (ReplayFast.packedGroup 6 0x1ec0bf8181035607e439993d30132031454393d515064f5e9658814a7ab3b144f889ef13762ebc362939910a94f4e32185d511360cc442453d1866217529e4cec50c420e3437d93a327921ccc9af8a8710a628546d28c11102a350495082e726aa07fc3218181277e2b8a9e4c38d24ce225c0c0817ea73f2c2c57b939f2791400e5798a5120062ab29e7caf716121a949df53cd95f2400c55453b9a7463b149dd86c522ca26e45af8baf171227dc9e4885327964ee42b08d0715754f2e522918915414f2652a91891561071636681c490373a1440d53c79df63bbc54c53c595322a2c82d8a22838b003421a8387004a0712974d2e915854f0e76293a3277e4eea9e0c8910fd54efe31086c522ca26e45d78853277b4cc456153a3a7462c2244bcec50c421bec39b87eb112e190c9dd86c513722d7c5d789f710a62954558918916114eee55c8ac915ee4ee6246858127453ed64dc8b5f175e27dc42988151611270e36089c3116e29cc53d8a3d1f6a28820e2c1c5276f04e409885ce838b002407285d48337066c0e28035006e0ed29d3c02d153628fc9d38a92a767040407253af9df62a6a812cefb153107160e2819b006e00d4004838d08321bec32d85cd204a13cc27b84eb0196039408080ff100611cc23a84330ae61a6440587fd14ae21849d78ec52766227439b8dc107b639344f193531376250c62b8b07276b2bd45ae8b0298af281462b86c115254ece43e83aca7630ae462b53af80121bec38d8723013241a44f1935313762f9c54093af160e2d7457a53af940a46c451f8f1f1525071636681c4a1df43bc4094107818a031c083807aa75b29d49d5c51d14ed4ea655e851d15994e563558abaa70f2af45348bf514654dbe546851d15154cf623992cf88ba15ca0e2c19b006e00d40068009086a0e1c01280e5038a0ed22e9c6c1105e07c699e8ab8838b196c2e9419b806e07c4812833503361b44393871126dd066e0f8872f03e21ccc9c390251006066c37d841903e24e5432a864505a6188419a8037071a214c50a8c11038a0604967939d90163bba0e2c17f0e3607129cdcaf318762c1a1ebc3db07ae1faa967caf3160e2b3c5749161188e30ba0cdc1f1270e40941988803272a037419a838d08321bec2e6849909e613ac01484730e361ccc9ce869711224b3c0c0819b1d8a4d1c9d18e871d8a4e6a9d3c75b20754e760148803071a10642b982d310164e9c156825503024e749d153a7806e00d41d953a5972a2bf29d1caf315f62c1c5ca93a1988e30ea169cb0916160b4c409939f96ca34029cecec51d0a4e6e40a89f113de26ec5d786c5271f4e64428448d9d8a4e3c9cc916509194e663cd8aeea72b409406e8037006a1bec32d938d09e613ac23984750e361ccc2b98ec5038a4e549cbc87b0d2d4e56004809907460cd420c81650ab605fc834818113c64d4c4dd93938d8a29f29c3c1f10e5e07c43929386a723204c57d538783e2003420c86fb086a0e1c013871b0e664e1a9c5d38b14dd4e3e4288a151b4a3044362881315e50a261448afca68f4d1c585538d8cb617329c3cec5006e0e342ea85cd066a188432a86450cb62c340e2817f030206ac402938d270e2c1c8b28af4a71b2c248b28af6a7132bec526938915dd4e2e5848a5515ee4e260c69164a70f214c50a8da51822204c61d8af285132b9457d8abb14ce2b2c1dc8288a68f2c2452a8af71cc240ec53741f183e21ff49a3472b8e564dba9c1d34b27064e165858ad10c5a2baa9c1ca8726ee27149acd35915914dde572862d15954d2e5828acd0c5a2b9a9a3c1f10e5207c49a5800d08321bec21a8387004e131422e871f0e6a4d1c6d4535b96062c2c5688af515d61d4c3608c471a093b163528ec4a68f191432a8621071a175419a9377030206ac4028a85140a4d6c9a3885326f728546d286c914f94dde01b936ea6e336943608a7ca6df07140bf53659616362c57e535d98a64d1e9a38ad283e31b340f8515da2ba2c029a3caed237e2b0a8aecabf22ba2ba26d4c61b09fd07c69a5902526e2172c275847303e21a5c34c83e1268d07c69a58da9204a0cd419893710b96126406e802908e64ddc23a8803083207c4391880b26ba2c0c5838af514da294c3a9937ea6bb0e3437d8a0527024d944f182d326de06049bd935d26eb2b3c3168ae8a6bb3a14587935d0cda357a9b7c037006a095415b83d707ba453a9b2ca0527020e3437d9375140a4e041c686fb26de295c68093550c5a4d94524818d15c54e065278af1160229a49bfc6a520754dde01b80351b461cdc1d98195055209529b8cda9204a0cc440180dd066a4d2c01b84190b9a188432a864508e611d4217802926c20e3431086fb140a4dc49bb81f18e6e065412a81f102fd4df64f889ef13762ebc6298d00a6ef2814310838d0df61c8c9ba89e326ee0604169937b90a628546d286c926f32c3c57942d395da0b4c58453778012095415b83d707ba27d40635375a6ea06049b78d010d922bcc6438852a6eb0954141936f1a02214c9b9ca1713ba1e2c3e55371960a2bc43528853188e1b029b7c9b916be2ebc4fb88131b022c226d4d34b001a106421a8387004a11cc23a845d1b514db66648a2ea6d72714572536996062c1c9b3cc4f15e94d9668086c926b318b45714da9806a002437d85cd0baa188432a864509fa) (ReplayFast.packedGroup 6 0x2bd45858b0726c21a9438d873315fa294c6c58fb5039a4efa7d2c27104fe00dc09c86210bb20e3437d941f0cce1a1c3f593d326be20bc7d293f8a83f09ec13f86210bb20e3437d86430df2187c087810b238e4e8c7da8a0505ce1ccc0648e72a83b066c1c38ca9001650542eb541b950a50669e9838d238f3b148e3538f95822b4458392118a3a16046bd51c7905e281c5008da5175e4f74360938e9387002ca0a85d9071a1bec2eb813910ba217c32b865b0c8e309401c861f0df209c41d28099021e042c76287eb01824f4ca0c8735238e2bd44e18b02a38f161c41787ff2432281c8e38dc11312484468f91d8a8334f4c8ae93d713e2505e4dd8be7105e4fdaa0ac105026203929f8caf316122c1c9f88afaa82710c40144d379a6e2e529eccb6127b2173227ac03909ea45520cdc6cd0335504654c8b0716023dd4535473d972a2a5415c834d0e7a46c27e3cfc71065503e52b87c714e14c0615c9300a81b15ec2b985a716a1501654e94051615502e9168b0ca8132a645808a6b05721d54980540795362c2c529805914d950165828f7514dd500e32d8038a8033a1c40a53fd8eaa2a5a9f9c7551609323615c8c8ca76f2e54554508f95862a745588a6f14722c2415c908e9f6300dc1d641c58caa00e20cdc1c5276e066c45880e31f614f66209800ea76f071440193b6a7a3483452c53b7a76e0712025c04b001d4ede1c6880b14ae22c46e080cb14fa29c4542875b26013f9e5498a9914b248349b14fb18852003a44bd11914c9220e4fb8a09102645ac55643d7940a2a5c5788aab27e645821e7ca931532446454b41c5870e4edc1eb81c5112e17347f3885d079e220c1d943cf87ae0e1c44b85cd1fce21743108805105607149db84190df64f449af93d9076e0f3c44483e114ae175470980390caa4cec5868fb108e6030a9ecc5cd1fce21749db922d11354f461eb8387112e17347f3885d038a4edc44383b2a737069c12a535795ee1a949c54fe7a7a2212244bc1c5071a4ff444b8fe727364d5a9e1c72121054e6e31084190df64f0a7f3c1c50e5e225e9fe8387276e0e3420c86fb0b9a4df401c41c587ae0e1c0cd838d04fe09ec1cf83a904ee09c42ea85cd01c60cc406e800f038a20143fc8a571636188437d889696372c6c5414897950e225c7dcca1510a5225e608881515050716237845d08321bec213802904aa060444b81c50e3e4f620e2c62126be07147dc48978e5e1c6c39988969f734d7c5438fe710a628546d28c1126aa4a847dc4fb59f6a4f744298a15182220549cd43d787ae50021e7c3db079e21229fec387276e4ff2a00c387276e0ed41c393fda71a00e29fdcaf50d4a4d6a9bec6210caa19141698b0d10a628545098c1117ce204c55f8af3160e4a3457443d788de11741c3819b006e00cc13f827b04e217542e6847308ea0f5c9be93fd27fe500433387f927f55006444884907a61a829fdc6f90e6e4fec402884925360f3c0ff53fb87b60f849fd53ff910e1faa9fec3870baa17341eb937d075d3f9e9fc8853142a3694608935525422bcc7f38b00a7f32b4c58493d516ca4a829eacaf7160a2d74584537d80660e9442e91bb909220141c18103237610d21ebc3870baa1734310838d08321bec1eb93ff28024df49e1c71f27a94ece28e8b4ea6fb00cc23a84730c4209c413d827f006e11bc22e838d08321bec9af81c50cce4df49d98737278606040ff53b384f609fc9fe537d87b64fe2998c04d276507163109361140a190c37c8ec527464cc44298a151b4a304436081c4a663188457b8b0526624df48a05401870e17542e683af27ff09ec13f838d0c8e195c9ff8a850196281490c8a711b824c029ffc4190df62c349fe8ec522ba204c4f889bb17ce4fdc50285d2a2bb2c3455f8b07159e14748ae53fd88ba1be21ebc03308ea11cc138827f006e11bc22e87eb10ba4ff49e083d707c2199c9fdc577009e4fec5a853fd90ba0eba9fdd3b301914fe61ec86a0a7ef2bd47f38b02a7eb28144184e6196162ac473093dd27e72ca48b553f1938a2c029f7cac11a822baa9f4cc3b14f94f7e56092a115a14f766808b0a98af2a6c5368aaf133e294a0e2cd4115c5066e0cd93df0072315c0e286d127b9071662b819b038a4f7c01c83a9100636f42e68621071a106437d93e8a7db2a9c1ab8a64a7d72bdc5378b05156234045948b38a7d32a14543885327434e8453e53e79b4a30ea62bc19b038a4f7c01c843318ad4f7e09c813127bd4f8e1498aa698af00cc13d827702fe00240cd8dbd24024f8c62b84190df60e340c086211d8a2a1c9f2c853142a4e4e6d29392a7c709fc22e8e6aa7a728149e98af4a7c320c48c7ca93069a299262bc19b04e209dc13d827f00660714004838d08321bec6de88b10b9a032c07293b301fe21743238657013211cc23a845d08de030473587eb10161ff452b89e31d8a05fc6e09353030226ec4a186c518ae106a0e2c19b038a463c36893dd0072038409c93df9b7a173a9eec27b27b7087c0bf53c98752499e1d58038a31f07140cd800d071a106437d8435070e009401384c508e611d422e85cd0272499c01c8c25043e0ea473593c90e6a1cbc9ec8805231d4f6631093d59d8a2a1c53e8853142a36943608a0527a71d4c58153c9827200e413883a9073e087c612862100120e3437d93c9100a)) (q (ReplayFast.packedGroup 6 0x3c844275467950651244058e849a372ebc68d53c7a326206c20c86fb08e611d43999467284a202c9e35467883251846548435070e00942ea8a83284a36fc8968815009a0b9c062546594fa33fe67f8c3aa8c74e8442753e99b4a4fa2a30ca83284a517e7398814a8bb204c87789f10a3a26ec5648c3b15a1516e5748a350b1a2afa9f2cb1b14ad464e40d93e50e361ccc8c98891161e50f28c9cec508ba11cc37d919323e55126a128814a35b2bdc58591ad27b9464e405857323264d1aa1ec47308de1a5a649cb0919264f729d3cc3b1509464e8c98efb274e2a62a16cb0d150650ae409942593e226ec9f48a84a7cb4f9458785cd0ba236f425f84eb070e11cc3998035006e44cc34c880b01fe0e1401480e50012069c11387daa8372a4c9e886a50d89500e5498393154d4f9640d84190df647cc38d87331d8a4cf416993a3274e202c8c953cd95360e4c55753a395322ab41c993a2a74b0634536481b8336206c3ea90e725293e2e3048ca8903711cc2378f8b08ba512c39984750336206c43e87d5252a1ec47f3c2a70fd53e2e323887b0d2e2c3e2ff8ca890371bec3ea865d150a10647c58b0f10353e2e7c58a84903714bc20c88b126624cec4058313018a278c40d4f8b88323e2a587c5d91386281c6d28c1118762bcc58788129f172c344418af315722b240f8921091071d6c61d8b5f13ee220c4098a98903727ac7f389371822206c54c8f8b14a226845354fe7940e295c7f38ed99ce246c24e1ccc32831066ea24842b03351b263c58ed88337270ca2493cf08261b240cd84cb0bb2106437d872f0e6a1c7c9d287f928354eee32284fea74b00341d483a3274a0adc2eb8105066a0cc401482550ffe069a9bec4cb0aaa10d29a9cec5140e28246d289d30d822bc472e8aee8d93512421586c8a38f09dc138825498f74e1c56646c9a89210a40cd847308de4df4a2484110826270c2ec84190df64f3c364860318f6471c30d8fe926a60e7c01c865509fd4d4e5ac8375076609dc2b985c70679471ea258fe9961a3e9663b8fa515722afc5ae8abc98f71c8c63d4fa598ee4d548bd92111fd22c0263dcfa518f61bec4028b0d18ee4d5c9a993551776347c55b862d26bd3e96a16857298f70ea401c865b0f6613fa364c9c328924f3c0cd84cb08ea11cc237937d0822104c2ec838d08321bec9e98fa523e6181401493bb238e1bec9dd937b0bae0cc419a800b071a1c8c2b980990d920e7c1ec803909fe1e1c40693cd05c603147398815176631ea9e6c2e504aa01e41ee80c68d934dec1c68a87076609c412a81810d914dee57986a527991b269e9937b1e8a1b245af8c7713ee28249e5882f0b022b029bdd39f26f621429ddc5d706620cd437d83a9289600e427f87870f661cdc762880d033a095414193d327722ae4564921115e54ee63608b5f137628244ec87cb19862c0a7d2cfa5274b0ea4a01537da89210a49be89c303362d641ba86030e661c6c23794490822104c0068419279e4e941cf93e50072201427e81a70bae0cd4a1e53a586ea4e9437d83b3071a09dc138825503022a0c76293b914fa459436289b916be2ebc4fb942b276e46242c58a48a7732bdc5768ac30b1645929bec19b09961c6c4e194490826104423793a50e6611cc1c684190df64df48f985d70c0a038419a8331005215cca1e818127724cd49dd4c7b95862b4ca128c7aa7773b149d193bb2726459450a9425285550f63ed825525d61f5ca1e545996be2824a2bccc315094df64e194490826104423793a50336132c23a847308323e9609c838d0df64df47d28038a74b0ea41d580390cb61ebc27f51c79d8a2a1c9fd91c714264e920e2c1c51b4551563528ac8a8a7038c00753cf82724f3aa28c65728962e04430544983361554a24544f9d8a505aa26c9f113764fa2a25c6570ae551260cd94478d9a32a2a22c58f1441510e09a8038a8831e6c53f543f8eaa2a02a1ec4ff007150ee5288afb16022ab453587550f1242caa1cc21d001d50de6818a8ca86b2954537820d147150ce77d8a9ca8631814014542d82721954612803904fe1be29fed42d27fa20baa17cac10a3a2b42a15d42b158550b66b19258a8572e5455d49c38d9a270aa14cefb15164dbc6bd43d987b20f6c34f5427a81e2a1aa12c58f0b0228a263dcc7b1a3d495e43f9256a84729dc2c48581144d508652b834d1515507e1a6834714b550763518b2a93d73a1c4f58aaca8332a4c48b8aa6a5d709fc975519393be3bec5498a9b15324f443ad91929387270c2aa819aa82f4f4c9e693fb13e2204c58786c116be282441793ff95d6161456853fba7a6505a9e7c035026236f42eb53cd95e62c1c5958b009387066c2658419070e11742378ca9001650544e185d70ff21bec9e68139279e0ed29f2c2ad27fd4f3e5ac86fb0c4209fc13d86f91d8a09c413b838d075e2f0c12a818127ca4f3a9e6c1390c062d642ec885d10be195c32d8039184a09dc13886f90fd63b14423825503021fe45868c7726aa1b148bdcab922f62bca63bc9c116be22d44fb8813157e347c56749c38336132c23a8473195211bc22e83870bb20e3420c86fb1386507409c8c7700724df432286550e5e1c7c9fd93d3238d31de31085d9071a1bec7d2872f0e3e2a1c762941916064fdc63b8afca77f29349e68aee9f4b18841c686fb1f4a) (ReplayFast.packedGroup 6 0x2caaa7ac7ff05a50c968dd8325116126fe16994f50e3e26faa7ac7f905a54cde0c6848e937f0b4c3fe89be97732bbc5268aa9133e299a4eac7891ba526fe0cd82d3208e106437d94f5086a1174012802708e61cbc39a944b137e21e43ff886510c64cdc32e8e8d07ea0fe41868162937f411c5dc87ff13aa2a4c9e88a91152a2a2c54686a3137d27564ea8ab915822aeca0e8abc93ab2754a7e8af515fa294c5688a6d0d4606344dfc51d137d53f6a748a07131237245648acb283a2b324eac9d515cd26fe2bf89be9773411ca6487ff17722ae45608abb157a53ee5218a9f14ba53e63b290da9773525ca7889d50bde2bd45298aaf14da1a8c0c68bb9133d27565758ae31492298c4ea8aa4a9ef27643e554f58e520b4aa79d49715755296a528ad0a9e32c0c2f78ae6a92f525c57e504790ee411a169c6cd05a553be5dd8d1ea9db29dc9088a748dd7512c3758df2a45348a448b54eb922e31c46bb54e99066507c52c8cbf1511539ea0f94e5919e2962a71cac124222b42a70c82f0eaa2a5c48b8aaaa9bf281c608881529be0bdc53954df948a4a8452154dda8663beca668a3f14b21e2c1788cf11de5536e32185cc9ba337445384f499ee63d2442750dd95ca2a4486e8aa48247048c59650bb93e227bc5dd8baf109e1e6c57e8acb157642ec57254d990a61e6ca6354d785ce0b92a6ac6432679534e40989ef175e531653d94c5109d5346779884f05da28545508a9f299f304495054cd952e1f1c53454cb809e003aa64ca9b152217bc54554c7952a0e4c5545473826e51caa62c62d14ed4dd69ba8b08a9872a745858ab127e645aaa39c12f0b9d3d5e7ab8ac2a86f51cc6bb9437152153063e38a56a97f3bec53854bda1a607f41fc54bb853e09527a4cf49155552e61258388a96f2a7c5578aa521762a82a5ac5d10baa196c6de54b3a0b62882a58ca9115ca2b9c552929f14c508de3e782370f91508e55b8ac714c62fd45164583a8462b3c55f8583146952be32e819b0fa9233e1ab8a888207040c46754ad89ee00e2634ca8b157a31a454f54ab8b0229daa54c53f15c9529e0ac80c0a94b2b1c2f78ab2a7c70fd41fc83091bdd4f169e28a58a7434b940c85387a1de03e46bd4f8ba7c6292a40dc0391cd6003a169c2d31f16206c01a8dbd1e3516562ca88149cc72ebc5388e63150d206e1698f8b1036106437d93a10c424e1c32386431006528aa4cc9ef175e397a9c3c2d31f164e8440d819b08321beca4c873708e611d44018435070e00942ea91bb270e527aa51d35f2943526c9fc549f8c42526c5435387a25a039440184190cb6195c01c880524ee20148c98b0d1d8a20aca4f88730546218c13e81ff05ce0c249c3549fa3262c34762816527ca03049c3c98f102627c44dd8bbb26aa4e1c832949da2322ae2a4cc2d310065262a4dca7d150635445405499a9320b4c7c593a1086a0e1c22e802508e61c8c2ea80e5225a00242bb8667006e13f4841549985a63e2c9d0881b0cb6195c6de85d52376200c20c86fb086a00e4012847308ea1c8c893912d02ca0304402919314ae52645798a51159e2afc9d98b00a9332c3440989f113762eec9aa938716ba2ae45fa8a2ea92f17bc572549585e62882a40cad1158229b45fa8a36a8ff29ec2c28a76a8cf06540bf5463a0d203141848164a8231d948d85393a7a651fa169c81b0336106437d937d28ce5204169862126c21c8c54383ef8d92518a169d48126fa4f4c20c86fb267a17342e8847308ea11bc391848b1b7a0e1c7628035006e202c169943d0d3222541f880ff07de03940048a87038e1b249c942d3a8223b149e982d326f21b2436089b9139a1d1aa40d37d08321beca40948d0ab6154440588b10c8e195c94a845d292611d499d941113c641a406280ff06124082a08cec527c22bcc583941127ce281a9f0d3d3102627c44dd8be7276a1b049f054938f6a52460de86f8a8cf11d423984190df6519c20c8435070e00942ea91bb225a2a0ca2482e7018a39caa47d3d31dde3a144f88e4913764ed2a46c86b28fa1732a45d3d308320e1c2e68647161a45747d2881313e226ec9da8a1103e14e4e0ff8181272627443a34fb59f6a4e8aa44ca7f290f2a14a42ca7d290727145405425938a2aaa9b5d1b114c5324e310935f26c2324ca128a831a822b8c9b58ae6a9034f4c20c86fb19520e1c22e84730e461734a258ec50c8e51fe586915d282e204c4f889bb27ee1b040f8547d89ee36f2649cb09277a324a916c64924594fa69f48a06a8572c34a15915ca8f7055c88e53c79df62a645498a3f27a2296454a82f1278d51e61a6832ca78f4f1c40a547785420a02a3ace871de551ce55894719542340c55253c796ca3e328ddc5cd278e17528c9cdc114ad206e20c86fb23263e2c9d0847308de1ccc40183870baa04cc40d88850c861a8442491bb02be20141a08a5715063a14a3889f128462062a38c9bb126a506ca37cdb314fa51b60c68a3c9037464c7c58473100610d41c385d5004a206c399845d08321beca368b0d100a2a0c742881913e226ec77d941aa8db44b42bb53c782664cc29d0c5cd10060e1a8c9c81b08321bec8c98621278e1924321847308ea1ccc5418a8728925184173914f02be39949d08a84a8d7057c88e54699f6a0b9c1728e869f6b3ed440a940313e227bc4dd8baf1876))))) (q (q (q (ReplayFast.packedGroup 6 0x10bc9ad9501105e07c4a168c3b137227045d788b526b9068e0fc87330345051e0a391a2838b06e414041a3aa1e0b4ca328f0f0baa037478d862103f20714831948f0d9a0b840cd84190df61dfc9a2880310920cdc70684a526ae221c44281a327b64e24269865514d629445568af315f63f8c5868d8b031a06c41aa8353218a12323bfc62108320d041ba836d005210bc9ab938914d62944579877f15f54e26a0089f113763b14a3a950d1ebe1b140c684e89fc72c347f18ec528ea3d7c3cd9388a6af2c249de9356aa1f07e4399950e99ff2bdc67f8b0aaa1f418c36682e105a6519478785d501ba3c6c31081c5291e3b140cd84190df64d1ca8783371c1a068c10e93db00521954322842f27cf541c586917b21764e949f38813140e2ba49468abeaa275434a7f8cff160d543e20c950ea8cb0b4ca4786cd0336106437d84bf043a0cdc1a0837528c953fea0089f113763b14a868c7b98764e9436241f9838a1b3483182d3291e0b840cd84190df653fc3108f0f0baa3c6c06e951303f2200c19b8e0d26be38449ed8655294107f63648d8e83f30b4c0cd82e1038a1b34a47906329fe3c3c2ea80dd00121bec78d951306ea00a4217807b06da0ccc1a0845d08ea11cc30d8737083207f40b2949d0caa15dc01c8b51037239340fc93da83fb002403d86fb0c8a190c01c81b926760a040fe81070b06058463d55138c4210649b0950127ea0d0419b821d043e00a401c842f2a231954322942aaa03281c5008da5175e3b6c68054ff88321bec25f821d066e0d041ba836927e2295c9f29500a0c7418c16994b501c2523c366819b0df653fc32d951121ce00e2a88c419252a087c19b950f86825196a328a849fcf1ec443e8fe6a9ff066ca46506385a652d406e80e1291e002436681c505c2066c20c86fb0e6e11cc23a845d289653fc32d86470072087c19b83412a1e0dd4831802902ca10bc03d949d961a31ee99d8a5727ca0304541881513e22eec63d949d0c824464517550fa96a0384a7f865b0072087c19b83410372037420c948b085e00a40ca829d06d207fc1738a572a02542e5838cff15e554069e98a03269153fe20c85cd097e122c10e833706820dd41b493d314ae2a0c9a4949fa6a64fd225fc5cd0ba212fc06e8028a91f0b4c9ec945d9e1e4554007537381c20cfa0e2c71b0389400e9b18a110eb64e920e2c71505a60b840cd945d11620384071949f001e1c8c0e2455ba6e6314a0e2c8b101ba038c07084190df611cc23a846f085e00a410e833706820dd41b4824f27a64e7c44a9447037e0c4c0e2855b270202640628fef13c6523c801549fa91a196c22e80390f6a206aa2ec71505a60b8420c8435070e1174013872322aa3c6c2e681ab28ba527aa7bd3db037e00e2a2ec65b001e4f6c376881aa88f08740bf543b95024e2e7508a3c9aa71b246a94d6d8eaa35b46334fe39d8a2c349c58a5115e629ac57d93750eff06347f1879b226a1dfa0f5c1eb05014e969d28a52a6ff2bd4529937f14d950b6a788abca74f273c3a4539386ae319a4ead43b1d0e20544f889f717ce272c6338c3515f10b86405944708e60b82375c9f71396341a170c7ff05c10fb676293d305261b045af89bb141227646738a5315fa2c0c4ea8aae85273b149e98aef15ea2bc45258aa703e21e2414993fb29ed0b863668435004e009422e82d3033653fc8aa880508320fb438d8723274e1bac449800f285a0b841b38337043e0acc1fa83f90602058a170d3d30df651749c985730caa0b829c9c6a5272551765798af51572292c5538ae305ee4102a16c035006603843de833f02fa1be2375c6cd07da1c6c402819b0df61baca4553a78d9a0fb438d82d3100a066ca7f91550df6542c9d3942d001e0d9c19b950b1c1a05ec9ed86450b9950b638d8895287a191400782e1807206fc10f93db05c20cda9d3d4db29150fb636682d3100a066ca7f915508321bec1f693a70e66003ca2e942d0b9a3c6c31086550072087c19b834106ce4e7ca868cff160e294c57e8aaf0f365402a86caf314962a9c9cc9500a95f1e6c9248d02a85b201420c942ca8bb1b340cd82d329fe1bec20c880522aa0fb49d3800f08ba4e34a57944b0072087ca2e8336aa0f45ec58686c522ca31dc55f8b070bde2ba2a2ed17b068233fc542517b961a2bd456481f122f54e9e1f686cd05a62014a7f915508321bec39b800f032e3b149c985cd1e361954a8443ed8d9a10d401382d3100a11bc0cd94ff08321beca6d95070e664e5c1f69155034a05ec19b8367274d0fb620c82d3033653fc40291550d9a10d4a83873308de4e5c012945d223a22441b3815f287a0cdc03c864505ca0fb49e082790f7d517637d939722aa536c9d3d45d150629d453b92a113e226ec9d3539fa73e2c22a2ecec515e62bbc55c8a4b15ee003c5648aa728ba4e640b492a105ee27dc7799065139618fc020932b165e341aa83c2d329fe542c366845d08de455439b9507001e065c30d93bb2a11542e07086490b9d54269ed81b90071541e32385cca8bb2bcc55c8ac90b025172a82cc6715f137763c48ddca7b74f6c01c550381c200e2a80c2f71de54e5e3239396a9ff1b341c349ff806e27faa7cc9c5152553d63e38a64937f295453794f915610b4ea7a82d30e6a1cbc4df9426a9fb2bdc5858aff160a2b0c57686a30bde) (q (ReplayFast.packedGroup 6 0x1064215846f0e6a1c7c2ea877f111e36fc08180ff104e1a8225dc6550975174e27e87bc87db192401c4225844a068c20985d501ba3c6c0f581850336174c412865b007210a439a842b08321bec213871f00520fb410d8341066d22569a78a071b4a262450894b728464db455c48258ba6068c0f5818508561cd420c871f0efd174e0d184130baa037478d81850336174c32d88790072220c39a86d18da200340d38d7e8ba708940d184131e3607ac0c2819b112a174c40e882520c61f6a6bfc427097d324e7e58a7a8ba7188401c84fd082200349e18a8708321bec76d8a15142636945f38a8508564f4c76285d2912b10a40d1488386ce0c0c3ed42258346104c78d86450072066c0c290470baa03740f58225208e188420c86fb08561ffc4418e5f27d62c2a441d3d3142a284c6d28be714222bd45788a6510b34e4c553477f950e521c9df42258c42106437d888f0da20894390830b054637d43bf42258da2188400687ff04491f6e19b826d07e908960d3871f0da2106437d877f084e0d0411246d18da210b425fd2c1044b1f6c01441f5854e0fe2081c1031b7d07ae39781858346104c2e681a308260034005819b08321bec0f581850baa3c6c8dd8dbf220e008c07f884910060894366880508e611d425f81f50cae191c439949d27ca295c1e78343155a2a9c88c8aaa83eb106478d84bf0c421bec9af8859113607d4391935729ba32c20fac4190c421bec30d873703ea00e432a94a290b3188432186fb294112fe31086fb10de221c442871b0e664d5c9c4902487870d049fa418583461bec1e18657030a10ac9a341858786191c32d846f0346104c78d80390cae07ac00585d51b7e03a41ff84190df63f9c21584290e361ccc5868ec52a0e45ec4418a9b160e2b045298aeb155e2b44a71818b030a0bdc2f68cd511420b0483243c38346104c2ea81eb001636fc07f91bb1e3618840cd84190df610ac73083c3112a11cc23784290d424d7c25f8723192512fe9e9939f196212fc2c58a91149235fc55244bf9962204c4f889ef13762ebc4298a1128050f0e0058dbf01fe008c88386210822106437d88590e6e11cc23a8429097e535444983f91d1a0f0c37c44bfa6be4fe425f8cb090b31bec42c889329792166322803905460fcc17388589cc3066c0d181eb082610ac2ea800b1b7e03fc0118f1b220e46ec310800d08321bec869871b0e6639840d29469274539867308a9ca1a71bec62390d30e361ccc9e3830128c1311e44886451f660fe242cd449150512fe72f933b142a529c608945e83eb0a8c1f981f505011236a6c884e83d7068c20985d501ba1234402800b100601ec3668f1b082200340cd84190df6311c32d86570c8e00e487381eb0f6a449ca4986f92042069c13a826f08e611d4213949d097e00a20f5d0e70e6e109c0148375053a212442c81ea988f068c2138c469f1b29740c68a42988f068c20985d501ba123440186cd1e361884208800d0336106437d802906ea0cdc10d803909fa19543228b0d188e4d7c9fc8cb11f1a420e391908299632bcc580875319613e3637d81fd1025311e38d81a3084e068c20985d501ba123436688050c42106437d802906ea212440188870e664d5c9c48afb15e62944535879b031a213c6238f8c891b068c37d848d0cae10ac95c93478852522a95cc1a30826175406e848d0cae191c78d865b00721c6c21584190df63b1421495070302109c014821b054209541b7880c897f0d0412a448d8346104c2ea80dd1e36123425f8429268e109c37d84190856544401c819b0052086c391939f25720dbc19b5347a0c61bec20c80dd085610a4a88803903364d142138028a68b086c19b4cb195e62c046588a10a5732a0c31094991ddd47ee1b487daa1772af4a16921115991f6e10d94ba897f123431084190df612fc76293d326e2285476d8a86897f10ac0d1448d8346104c78d85d5097e1c6c06e87db08561234213836e891b1bec20c8341091a418e21392c0891b188424647db8336106437d842b0fb6418c58493dd16be27dc409880b2779418e19b820b08563b1420c86fb20c62c1c57d8af318761d6c3cd89b9139a1d22831c337084e188420c86fb0052086c01c86550c8a10a4a0590bb10251f6e39987da99ff17bc6aa41eb843607ac12a47db88563b14310800d08321bec0d39347084e10a401487db043600e432a864527cd1cae0c68a50897f1c6c0d184130baa3c6c06e819b097e109c014836f066e086c120872b007112fe0d184130baa3c6c21580dd0c42106437d846f084e10a4399802926ae12fc00681a719fe00e410d82a104a933fe31084fd135a53fc541472b89de13f43f544bf86824b04a89448d99fe542c9f281f9a8823bca0e2c2a30389068e0d182d308321bec0fc8341091a17342e893d9097e122c6de83330e3e0dd4127872f006e1cac9e9949f150912360d187f905a607e47878f1b0346123432d80390d9a3f8c1a084190df62a149f493f49fc721d46e2448d834607e41a0871f0c42106437d848d0e521dfe7628cff0d92213c50a8a131b4a2f9c9fa93f6891b1cbc0d141f983460b4c0cd87f903f24f6495c84be83f33c3c8aa8f1b03f2196c00791fb007107e678785d501ba3c6c31084190df61cbca2e8e0d066e087410f8029007213e427e86550c8a1be439493d31d8a) (ReplayFast.packedGroup 6 0x1cf62bd84670ae90a2614487250e5a1bec39e9406a20f0d3415c8326a1a70bc417d8a1e8e7b3bbc4f889ef18222f9c5d78a7114ae1cf40db8a3ca177273c3a346cb91260ff2144c6cb0511418e4f88be7105e2a12812c49f22a93fa606e838a9c4b389465f48b5916a4e327e9c65b24a93f2e19c85c70fa91fae3d787ea9f6b1ebc433428990020a22778c3a1073e00e20fcce8703f13b5619f82812a050a261448a8698e731cc428428990120a22746c417001d1b4607186d116c139be24d800e85131cb41444e618ba2173406e849b005136a66a38b029aff17646a8c48b0b991b3e0718b61201a0ce42eb92a518ee0444260861e85131bec39282890c423b6c50989cf17ce1b3c3648d5115f62c0458386ab18ce1d541a0923e9aa33bc476d42898df61c94367828918f703844ead00d1aa11b3e3648c7b15050a263678725100e0a2454146eb86d23834a2342898d92040c37d8c7b13aa354406e80290dd60a249ed81ad1c1a2a14777834113e227dc5f389cb19ee5412144c50b093213446d48c77086e112414446eb8d9231ec3758d519fa60ce2375c0e301ba003c014849b0b9a105c63b8437088a0a2658682890dd6204a4eac6fb0d9231ec30d8103004e008c6bf821b097e0cdca008341049627dc14089cb035a354437d89d49beb1a7423b869a9aff1b2463d900d01c632c410e817f066e06b41a08369280227dc4e589d51aa333dc57e4cb180722cce599800e98f70e34778885098ef1804a184c478b424cd25b5c39f03e927063b18b48916b12740074883893a00e2413c02724151a16743940113de30445d786848da3175c260836f0d9b0ce419e827704411a169db88511ebe2e5471f8afc85a7093c1c5410383361c7c08141eb807203842eb410382061a143048603033607ac2ec84190df60b4c22e84730e3615cc7f446858d0a1554081468585a6040c22e819b03d6176420c86fb08e61c6c2b9938f26f64f4c4178a071b4a30449aa8a1125422ae2169c71503371a143fc82d30d9a07ac0cd86850da2411c8f946d18da20b4c08184cb0d9a1a1421a800b08e611bc1c381eb0bb2106437d91f30bae181407281270d3e223c54293e913851b46169810309961b3434287350e5e10d4237838708ba07ac2ec819b08321bec8f985d70c0a0384014861b09fe00e410d8827111e220c36848278c364f4c76291ad27f61b249df89c713b21b8c0d6828105064ee43e58af08d0b0b4c08186850bb2106437d94ed15052096a85881d955a0d5c5354691997e2992342c1eb2679166e6e78a8688271a441fc42d385a607ac209819b103a2192209c2d303d6040c342845d0b3617fc20986090bb2106437d8ec5235a4fec50993831db51dfe12582808d0b1ca416944138e5e0b4a1f7d3af286653a4638943685a7040c2ff86090a9a176420c86fb05a610cc22e944b289e0b4c0cd81eb0fa90b4e08185ff0c1215340f585d908321bec169843308ba3b142b9941685a70b4c0f581030a9a4b3a169c42905a50b861a38a9c85a70fbc0818609086617fc95285d90336106437d82d305c21ccc76291ad201a038c007821d066e0d04a8594ff28024d644f889bb18f50fbe2148103254a132c0cd82d325820ce419b80e328710896960833a83d707ac3fc82248527147447d42258efe066c0f590470d0a040c26585d908321bec112861f0046042c08884130e6a1c7c1f7829327a63b14a2c86c08eff07ac3fc84130d0a07ac08186210bb2106437d871f235a3b1476d93fb14251a1639781ea88eb2bac5489229154907ae3bf8657020611d40f586850c06089431084190df610ac413862126be209444ac9f113de26ec5d78e5f27a9209e6588b08904b18844098d41277a2b8c6a88ae68eff040c23a8603044a2c3434285d908321bec2098fa48d0b1dfc0cd810308ea2d640f5868509760a84301860f0822132c37d841308e61c6c39988251506188420c8a87100a4e22412c88717860fe41fa8e6f016615da1bac37516d51a163bf810308ea180c5ac82250b8e17640cd86848eff040c23a8b590cb61974437846f00721ec49284685961a106437d8733201a2a0c402942888eb08940f581030c42176420c86fb08ea1a143bf865708564d7c9e9937b26c246b44178a07140230445d78d411da91dfe586915d29c6366c85d46858206132c11284750c3e0444085810f004607ac00685c70c4217640cd84190df61a1432b8659082646b438d8733034a0ce486993c729ae3ed2344c79b0ce91a16081822508ea07ac2ec84190df62c34215938f22f631dc61d4475844a188408185d908321bec323864308ea104c9af937b235a48445668d51159111d608184cb0c0a00a434486850d0e48b411285d90336106437d82a10fd61e1c20984750c8e190c3248621271e46b44278a1317ce270c4198341188d11d608184cb0c0a00a42e3819b2019104e21581ea844b10a40f5c10303360b4c26593430347171c80692a4830b087419f41038346104c0c287f90b9a07ac0d18413030a002c0cd84190df608940819047296a197432b91bb1b7e441c01180ff085611cc23a84290e6a1c7c1f7933b01821ffc2c38ec527a60a4c36089c1116a295c8c9889529010fbe43c83f91d1a218a081c22503d618840d181850336106437d8429020610ac38f94fd07de2a12081c4130016))) (q (q (ReplayFast.packedGroup 6 0x5222a45cabb15ca525c2c58d5ca9034f9440a4d11a25a11146885475a9c22a12a34ca23144a245c51b54658c02144c34b5461957a2714560545f959a271456853e386da0e7c9f18338a8bb010c0345459a62e3352a27c6a313760b0c2fc8cd5287230ea98bcf0b262e2282a24c239288f17e41b05439883e14d44ad82c1057e228283dccd516aa23344bf814120f548be15e88a68fbb22143ee41af835e2a1a3cfc79f02da48ba796c1391e5949ae77883388fbb180c42487dd24d63062a18d26901ba09de13b8338a4d7180c93585d0a4c30ae44f04939831a0bc416a8f19127224cc4f88b5f13c2498440c5429a5820e7c1fc4f19937624d478c895aa82f0bfc0ce81fe835f1ccc0d7540b923240229fdc34305da0f1a9fcca8d0572297a9f5ca910572298a9f4c0f523454f9e52c8f7314b53db67e08f6ca7bb1ee45948cfca7b317cc3b7882e9f831dc47e053d591222f4a9e3ca911ac6298a9e0c30902be0ff29dcca95122e2aa29c7c10f005119fe33d8b5509ae25fc33f41af835e2a0a9bdca071c7e158e1ca85629a2f00845aa8983165a142468b536d9f8a108a83fcda5136a41fa999c99b0ee24cca33fcb2d0a12050433f5333965233b28c1ca59207628fa8bbcefb1525431626b86e0a0ff19f433d8119119a25f4284842109661b027dfcc491d86214a7b6cfd51d8506c60d887a723213c9e5608421271e3c9625c86c09a7f27ec45b89f117ce0d6c8c18832939b2f9c4dd876f20fe4a9a4b5c4b7105d24a61af917683371bec20c8d3f03350d965aa836512522cb22b1d179218915862fc904f10650b0e210876f0d8106be0d78a7e83f3137c83741af83f20a2437d8f6d035e28f20e6c79b102a4ccc4f889f713de272c5d78d07172a138c1ca812500622344489896b036a102c0ba895a835f3b141618805035e1e6c4278d8b142a07346d28562835f0bdc3cd8ec50b6e06bc4e389f11426341c4098b951e4e26e45af89cd0ac106be1628ec50b6e26ec5f381af10262a1461d899b1986339c25a866d0a76253e07d8f2a8ac3138c2b0894f04c62dbc7928409087a125c4b88968929f138c092803111a2253c4b5839d081610f446c840906461d3a793ccf7039a158e8b08a84835f27dc4f789cb175e06bc67b42c38f360b142db881526663bcc4f889f713de272c5d781af9a0e2e5409284e3139e06bc0d8879b13fa23442b1891b12d635dc20582c312b5158e09284e3139e06c401888d1129e25ac1ce840b1f7e256a161c2c3003e085c793440b89c6158c2054fbf85820c8c77c840916dd0b0e4b8891b05853db61448a7c996322442e2c15f193508761b6884883f30a240fc8ec50df64db45268a6715de40ec17887510ebe1d7440a810313de2ebc4018abb26f6221c65885c510a60e340db8a9506da212410e83388b8b1e1c44386210b8a2b943018519278221241f3869c8b8b1e843d182f1102a27c449a8bbb1376063431985c51eda01947df4cb185e220544f78baf1de62144310838d036e2a541b689d51092087619b80e101c62d6410d821d19614dee5338a4d05e220544f8893515de06345dc8a95155220544f78baf13e224d44dd93b90f424dec42983970b8a01941aa82dca6f71e843d1881513f622dc4f78baf13e224d45dd89bb0b6e21349e385c526f6160482853c7823218cc1e48ae50682180c4428848a7732aa440a89ef175e27c449a8bbb1de62144310838d024a0e549dc93770c06221428c86970d3a27549dfc5b1277b049c07f8160a77318842db855f26f618c45728603110a4e8e28c859d0d2d4dee62c891f1eda0aec797536d851207e476286fb26f60edc4018a5714fa16dc9b693a3139627dc77753a394861e6c7428ef32713341c2718cf7102a27c44f789bb126a2ebc3dc8ce9172a04941338ec100623cc44a7839ca6db1e6c17888151de64ccc4f889f713de26ec4e789cb175e341c9b68b94a6f707e414486fb100650044fb89cb19ee27bc5d78b9504ce1e6ca3a8d0709c627c44e7893513763a1c76285b714fa4dec51d8a5b14ba27f47cf839319d2246c4b88f5b12b60b0e1618003092e1d1c3a7875f20114dee133812509c61ee49b68a43119a00c46748cd51226019487881b4a6db1ee413384e3036e40ec0c6936c83f30a2437d81f9076e4dec57e8af514a63c8453682f1102a3bcc99989f713de06c44e58baf2712341a9bdc2890df64dea9cfc5ff22654e363ad89bb17ce1ee461d91611986339c25a80fb0592443c7955389972a138c09281b718d54dee77789f113764dec5268a6715de4e0e0c69160a6f73bbc4f88e850f363bcc3109371915a29f29b6c9fd0d8a1d7448d89710802402424b8b6e915b273c5f38cc31afe2dda0fcc2890df616dc0fc468594ce2aa46708aee83f350044f78baf13ee272c4f889cf17ce26ec3428ec514fa07e46e78a7f150a30ec8cd9161109a1d6c67b8d071986339c20084b5047205ac5bb874909c622b410b5361888a003a9afc2f705f228729aec79b152942ee85d89f0a6b72a2c6bb8a9ea6af2a7c9508aa0a68f273c9a1d3430b993b965408a3d1dca29ca144c80105114d0e2458746a67b274c50b52cf940e304458f428985122a1a95cc5f90bee3352144c2891505494656692a1157948fe55d92a115950a264048288a4171ab437051ada2d2138c4ed8d351a0d) (ReplayFast.packedGroup 6 0x234e76281450df621bc43d949d0c42195c7cc8b0d102627c44fb89ef13f226ec5f38c6f136a535c8488afd15ea2abc54d8aeb15821474793911513c2159c39982bf058210e452988a711a623127ccc14510de53544f88be71f322a12a6ac6fb0e66202ca004f998a5e0514a4e86570c4221ec2db880b13863b1437d873328023a1c4f889ef126a31bca6a8a4b154e2a4c5718ac926f22994774834319b238e42f982b905ae060c66a895b1f3233caa6ad4d5271a2962a4ec14510de21eca4e94d129c727c4a6ecbe729b32a14a6bc9c3299207c43ad916b153e4a3455254d190f61bec619cc3314e95276405949ca94727c45f389c3150952760a2886f293a27c45f3894329465342a6ac75b290153462e880cb29762abc54d8a6d191a0e343ea54bb9ce2529ea4094e51061528e49a8be70bb2270c57a8aaf153629b44cf873314a5527637d87332801523e0ae869ca9130c241fd518395262a543519182a903507c4184c0f81aa303c14b544f9716295a9c4c65710c14d1e1d3865d10cd424656894a51542245c5464fed9fda204a756c1f1292e513ca644ea3811e003a716caa5122e2a42619cd4114f52e464e589dd0f2a464412d87ca92b33ab479a4145828a2a1a486c90d12b90a2602e8b46828b0a240a28a7c917b3a8c21e4473a0de09864ba892a839b25645ca4145828a2a0a0d7c6a3170e2d1c360419b8a3a33c20a2c19b297606bc14486fb0b6e07343a8814515f2299c51882f3102a27c44fb89ef1376273c4ee8baf1d8a1b24360900b0f960dc46298851095e30740f0906f12e224ea0a2c6fb051206bc39b94892976066c0e681450ea207242db86c908e630cc5c8880329021b2435181c913ee27bc45e89dd175e1f24130866f18012e4637d86c9172211ca619c6fb035e0a24a4494bb03361cdc0e681450d9211cc3a881c90cd62e4484888bd93e227dc45e89bb13ba272c00e8b870f961f244a88c33030e096c26b850712fa243648681b497231a8c9c44473900611ca45ec79113e227dc4dd89dd13962e1c95387c912a2063c25784d71f0505163a881c90b6e176430486031d8a09845338a3115764b444f889f9177624d4477814484c31b240e48b91117a098453a4b918d9229a45318ded14ba204c4f889f713de26ec4e78e2d13ba272c5d78ce906e21f2c4a88edb172a413483781e112e227f20e6c19b2976522414481af0e6e072437d8ec50d9207349a38af914ce28c41798b911029520667d8fed9e763fb45135389900622f29a3c6c9100611cc45e8b912123525440a48bd8d92529c55e83b7117911ce5348a5d143e163c5c88812839b06bc36482891d8a066ca5d94890e6e1bec2ec86090c06073457c8a6714622aec572949d05e64b446608473189e3d4c88c89f10fea2aa45a389351e5d073636481c914ae07341db8a75117a098613092d11fdb3504516426193e227dc4f789bb177624d44e789cb175e25446198fed145a162c3a98b5d16fa30045ca8f7b233a107c1309090917b28cc17992d113ee3bcc4e59388839b07349a388bd13e14d1e67d92a31e76289245ec93513ee27bc4e58baf12a222f41798fed29462a7a7f6c2f300c633048788f5b18a625a42054f3b8b22163c55b48bd944a0bb4a51414594620bcc2ec860916b2180c55d822915ca52740318cc121e2152c7ad8f0b084222f466a8015028a02b2765c267165d37b65318591143d066e0cd8a829bcf285442a4cf19d7e3b2a0cdc19b14fd11ce37d847310062aec6a08b9193e227bc4e78baf06e2314c2458cf088e718243068b5915762f0c154858b1a82313c4f88181139e37b412a419b851206bc39b93470612005c37d948f17221d440cd857d08e6204c4fb89dd13963cec6f34de9900629d25c8d48f051206bc39b93470612005c37d8103033615f440989f713ba272c61981ad0ea6379a0cdc1af05121cdca449347291e066c7f680170df6200c58694d51025066e7f680170b4a29ec3c883b703921bec4018a750b1635044f889f713f22e444dd89dd139626d43b48c3312a2066c21b85010ae61f3c310825b052a19ec78489269bcf1e446f38de89fdb0c2400b86031112057c2d88df51fda19248a75347950629fc0d793470df60a2439b81c929763b140e686c9002e5224a6c94d7154a1d4c40194810b4a2a8431694d0a9af072400b86fb039a535ca6cc75310061bec52e8a631a8227bc5c88baf0b4a341452f54d7a5460bb44f78baf294553563a98b90839b1b2457c8aab14d20bb40e65347a912180c0d786c905123b14a5d86fb150253545548a6705da1d4c40a8ef313e218849a354d5835e2a043a994d4a96f093c12581fea9030a240d794809bd31a8ca5b8de8a9ab0a240d785b129031cdc00b94bb0df62e44a4054bda97a4a8c9ab54bd94ba4a8452f4b918f221bec4f889f7137627744e587c90a02066e37d86a30f22066c5c84de98d461e445c389b913762e244ec86e11bd21f22a5dc805291152de2be8d149aa335441b854b58932126c22b54a78d922be45558a3305f207360e68ef2a94707346005489a9122a1aa50cbe7106245e44ad8359118a05bc4838190a8732f9c418882f047217e41b0943919a9527e5728585159552765728591146152664e28ae6a5eb2ae42c78a2e935306e497a45fd804226a42fe548f835e2a02a44c1af0512)) (q (ReplayFast.packedGroup 6 0x1f243e584d520de083c130c26105293546044877d02063b14693847d0e6e1bec7278d5115f2522c5774d518f0e4f4c8fc8fed13a2281c41785d9285a35440f84fed9a6a304437088131fda10dc2be9252a40f0bfc0cb82e4a21f08e41b050bb95f22bbca7992c69a4f11f404481450efa040c6938bcd1f9600cc09892069a4f2a14044877d02064f4c762847d0e6e051437d910f0f0e1eec0198d270ba21734998848b0aba15f485d88129a4f1df408193d31d8a1bec2ec860b0c0e20bc28d8a071a6a3044409857d1a22527c4f38d270dc1344639e8d112895443e044847d1c9f0514727886aa0070aa41f94e4fa49a227223eca8520061bec04487370efa040c23e81451c9e21fc28693d31d8a443c2e6848b09e6460c40989f117ce45ec4188aa9068e2a528c1c57d24a6160a8bdcbe7139e1d1c3c48a9722d62aaa887c5d90d1e270c5038d351822204c928923f0b06351c693c0171a4d393e2248e4e88fb400c04493d30df611f4586881313e22f9c83dca8520e3324c417447d811222749e98037006a1cdc0a286fb0e7a1124941857309ee15f42d2847d10d6204c1ef83db13e24a1c5a88be7001217440e385d903fe20bc0c09063a6ce2c0a801c0890efa040c9e980350e6e051437d8fcb20064bf443584f109f613dc2e685d90a9e120400b89e720c6204a801c0351f96227476283db07c24bf47e59003102627c49e9880b14ae464c9f08a8517ce20c48d8835d221e2a42801c57d24c6279a7e5c5ff179a16a4998855c9e7b133c2e64ee995822b448078a6c81131c940444eb59576525c9dc4ead824e00e249cc0db00721f7624c80288fab13042eb47d385ee336477483911e62060c79e479f8b8e40321c1c9bb17ce273c1c1412390f6048a044ca8314fa051404487d30f3e191c43e87dd0c062f0c82a87d50a2e4b123cfc145011221f43e986471d6a1e7c37d85191272204c2be92570b0524e643e89f117ce273c5428647198617642e6848b12722dda3e9c145011221f475683a320060db47e588630fa62122801c089028a3ab41d18eb50df621f4a72881313e2273c5f389bb1d8a16dc1c18a849d5b0514044887d1d5a3f4c801865d00720e94873500390d21f54793c3a700713ab675a8145011221f4a728a850df6204c4f88be7137645846618ce704723ab453a4eb594fa1ccc37d8eb513e24e7275ac803150a0514044887d1d6a196c32e8039028a21f478bc7b122453ad645689398f0e2182469c5cb09a122be560858115a1059e25a823901f60d8479585352941048e323939e8113051404481670246059c04481450faa0ea41d58fd300711e7e32b949c8247371494a408982ce0c6476287c1028a1bec2db886f10f61e7c310865710ba0224162880b161a204c4f889f713de27e44fd89bb17ce273c4e58c6f136a22dc39988af15fa2bd45578ac115d62b447938a53222a147479a82f726562e7475a8b5502460d92457cb0d07062bbc5258ab9154e2b8c8bd8ac903e24cac28e91790cf620cc4178b9d095e08f483d4383998630ec673875b22c212d41a080fb04720cdc66a820b12de1d24838874c811305143cf86570c4221bc43d8ec50f821bec4578b0d102627c44fb89ef13f226ec5dd8935139631bc4da87331d0e0e0c57e8af5155e2b045758a6d15a23c9c52990030a3a43cc3dc8b9d0a8202221c1c81313e22f9c4dd88d3102627c40f88382915f05143cf86570c4221bc43d86fb0b6e14bca6a89f113de31bc3998a7d115e2a145f389bb1d8a30ec67384b501f624e49c689de92732f9c67389bb22c208e461d938d118a297c4b0936c8f3f05143cf880b29a229f40a289f110de2a145f3814510f6324c661479f828a059c43787330df61e7a469c75b22c24d3c7c6928d14c51e7e18c8a7d115e2a142ec85cd091650044f889cf17ce26ec7628c3b0d0a339c3ad9161115a12d407d874d04721e7a457d4010faf27c45f387d715ea1a463488aa68faf2f9ca2b438395ea2a9c4578a6482cf051446981670fae191c30183828faf051446981671006539439987d70c42195c37d881313e224d44018ec50f82201474389391d0e204c4fc89b513de31bc4fb89cb13e224d45dd89bb1d8a2a4c54a8a8915222a34545936f230628fc52c941b222a33a45ce875f265643cc2a0907a9273295c15c89391572419456449399d0e0ae449c90651e2d24e615c8ab3154229141a189389e2f290c4cf8a9e8faf05144698167272e52741c18b59100a08a439988030df653944098ec510c21f543c387b10fae0e3478b8e87102627ec45b89ef18de27dc4e589f117762a545448a91151a00e4545936f147e29648288113173a4cac7cf8f3ca93b4e2439e8fd30faa1ec4a215397806a00dc3d783ad10cd3c5e1c18b59100a1dec4f888030df63f4c43087d50f6218345ac8935137600e409885d727ca464c24f895b001a089c423825514ae060466c82d9153e3c5c55343839fa621843ea87d30f62212440283830b9a49b4441849e82cf234c0a286fb293a53b4a7f873302ce176454294df1385059e28c86471bea4e5c2d8816701fe1742a7fce3b1f321674a2854ed828a527432388d3273d527646981450df65274a7294e3102553962be8b0d2896195c85a8574a93b527454254bb954e45ac549549da9aa27c44058be729753e6632b81350e79) (ReplayFast.packedGroup 6 0x281c47c851d239e2a82a86d0331445542e2d18828aa0f1ffc1eb9507061652faa83c7ff105253fc157948b2a0b168c3e090b1151a2a2c54e8a9b152652bc54850b18ffe3bea60fca9515fa2bfc5728aa9298e28c49dc90b1183d2ed66e78bb5146e2abc6108a6c976b373ca748bb5140150665608ac3144e2a7c52e94e921623eda6b8ca872a062a14a0c8a7714e649246b8550395822b0c5598a9f0c5a48a2a80ca9515fa2bfc9bb9229155153fe9e894ff0c3d4f4626793d0a9ff044408583fca7a3131c3f7423fa32653ec77d936f14b24f4411f8a22a9f73bec545473d9c2602fa1ebc3d70ff21cf2a7cca8d15662b1c5508c2114512d3e5538b4f148153b65648a5f15423ffc52254e58ea62992a6fca651476374c52d54d5801642dc2eb54d1954e2a4c5328af715722b8c51783931841522e77d8a94a86f1f1c57b540791f6150a39eca7f07ae1ca439e53b385de288239ec3d70ffa522ca1b83d7280e4ecc39a873d0b4615cc85a887710f22a1453e8a5714e253443b29481140e369476653b3a916464ca1b83d70e6a53545818af51582294c56893b314d9535653e83d723262a0453a87650d461cd453b851d13c226e452b8ecd9a8628f24f3cecd07220e3c4f351d994be0ae48ec54d1952e293ca168a6915560634174848ea99b2af4a7d8a8aa80f0f5c39a948b286e509a4dfd4cd280e50f4a6889bf15ed5336a668b04a9a32714a7a54bd84f6071aa5bcb030f222c2aa50caf10f222bdaa07ca9b15822c2c5758a37155e29b49e68c209dd33ba451b42938d460a4a99bd40f14de503c5858a9d15ee4cdc52a549da06221aaa1ed43d1539520ea418a86a9171ffc1eb543da9f22a5aa1ccaf115c607c456488b991723412a1bc72f07ad506e0bc800ea8332a9c9ac92289dcf3b9c52253ef8f3650da9cfc18122c1386e5608a9f15162ae45618e1b0eb648f29cecf5f14dd4e362c08abca6af21849ab8864a6cf2da401c5347a0624d1a9abce5d23d94a062e692810bad0a260328288a4c7242c0c843d787ae2a0a90acd951be53cce2f7921493af3ccc567447385161e544eb43d7811205141eb8d11100211ca7cccaf927523e6453452518a3a49827d8c06d001d344682a860310e23ec223dd19312b511ce044873707ae051437d93671a2221cc401847b161a11cc7d8c5cd09ee47b4432447390e6200c1db81c90bb22d647d2837f05522014114881313e22eec4f790310f0e3b142db926308e61d4443291ed04fe295c27b92010012089c12a818124c24e346278ab90a3a2b22239c81313ee27744f889cf13de3b149c687470e921f2c3e484a909aa084c23982949a2302249b3903107ae1bec68885d10b9a122c27b935710062c349284d1181124d9c81883d7028a1824306860f1a2220147d84d119cba34429c6d3a924c229a29b3c3d7028a200c402886110d621cc41e926d0ba217346ca8fb126af1cf4896804f004a4a1c222849ea6872aac6278aa6a58b2a4c6278a96a4a3204c4f889cf150229fc9288a7ca50b2b24566837123072b2c3c48acc9f63464c9f291829b2b00d47d84d118e7a34442d28d950129498e5498a9715162964546902d189d37e6532920f1bf229a2928c78906e148fe53d8a7514ae331c5104f25896a3c92904ca650d46299a8c1ca7514fe29f453b86a320c9349e555834314d10f5e54283d70112349c40486fb14e23bbc54089f117ce3dd452b5071a2d629ca7f6c5a101293f2e43f91289f331aac9304e5d89f64a12727c445250d35460278d950bae13042e84d278e5a0f5a4f3c6ad0d5e228c5978f9b0acd1f8e35788a08d2b1124a25447d8d5639721ebca85028a02241eb847d0d2a1cdc37d89e708f6349c6a88813247e15f42c19465002e482440a82e7102615f492891d3229e057c0ad94bd007200a413c8273296e06743f14d518d2a07246a888651beb09fc7934d518cd616dc7278a7e9a4f1a5437d84f109f613dc3be93d30206460c40989f117ce20bc2ec85cc93cf05141eb88608d2b17fc5e6943d1bea049c7e5447b88f6219223eca8507ae02240a286fb08fa539440989f117ce4f4c838447d828a02241eb886510c21cdc8f6847b0df613c427d84f70efa4f4c2e681030bb220bc2a78a070902304400b89e7102511ee13f8f9917024a1401c43d7950a05146a8887f1a4e11f404487370df61df49e98103271a204c37d814501121cdc43f938d102a0b9c2be8ec514fe3fb443587870f7609cc019827d07ae512c8c1858308f61a548a743d78df610dc23586e103fe271c0c089bb17ce0f5c60193f515260d1c5534fed8df62054173857d028a21fc0448fed24a24b149ab85830f1245ac00b936714121a4c4e993429fdb1bec40a82e7028a3e64a25857524c63094235846304e23fb40ff93e5033a31da9c6ca7f0cd607242db8e4ea6db4a8453b52638aea00e404893d69c9f29f44f88be713761a8c9318e4ea6cf453c963c12b026a031a962ca8b25422a32931d26315021d9460192a722d646c425a9439153d498e5f38e4f152e2a2459c86a317ce26ec54b9203180620c40b392a6a4a7393ca0c4fed8ba21a64896815b16a1393e417883324061d941a38aaa9aa3349c044873703921bec2db889d076e3b149e98d5116062bf457a8a9b15824fbc3c489f113ee26ec4e789dd17224ed467487470e92)))) (q (q (q (ReplayFast.packedGroup 6 0x10dc8e54cdd8616421a664c6c91a0516ce2d98cc8860f16cc183882899930c3c414423f872608fa65cc91714e52c3e55b8ab3153e2b0c52e8a2707263edc7678c2e8a7336544354473911614646648828810302045424303911616bc4148b0f1971020604083d708e60c0c2cf8575137e14e444783d90ffe20a4173830b16a217442ec93368a73020418189bf08e648742cf857519ba14e45778d71154d26fe2cf8575137e487266eca95287a26fe43b90b48a7329fc04084731a460c0c040859f0aea11cc1eb88290ffe48648ee82e7137e38545a885d10bb214e4a308ac287b3223c2d9830d10510c0e0408cdd111e11cc1eb85af10520c0c1859427111e16bc41490471f960e941ec8df58a1a00e266eccdd14f935c657b94a1140a48f266eca7119ba29fa11fc347057208fa69cd3a9138a3d5a66eccdd14ed348e43b948299bb1a8c66e84730ffe14748c988f9140e3426a408cef8eca2a0266ec47301020f5c5458abb15722af4a308a9f0dfa1a8c3b28ac3068e21dc43088310f0e281c5048da51a6a27742d786c10dc21f2420c8bd1886e140423f44738102222c91084730102222c1eb8bd10b3e15d428c8cc9961e1a7c34b810b0252058260fcec512b52f46040847317a20f5c60f8b0f9116146464d8697017a40642438411161d307e1eb8c1f1973222c28c869f0d2e042c0b080350066465c6844c1f9116411c5b887b117b70eb40958bda97a316bc04044738102222c1eb908683af3ebc0eb832881032a14040847310f21ffc8c98bd114ea307c549920315221a949ab8f331519307e040847324322f441a68c1f140220cc418942d0eca07c260fc879243221941c6886112824ec406585d709ee37d2239ca850ffe11ca5facc031501279e6648a228a73464c351941f1ac62a0450387650dfa23e44db8539165511ce5e8808101a22f442398ae3156e2b945738aa527d62b1c53186a30a3a409c59c447397a20f5c2398a9515762aa485d8a67140e0ae46648937146211d45dc447397a20f5c23985ef29d2281c5068989132a22dc5fa87f10fe61a8c904921715e22a4c5648cc90afe28bc7bd847514960ba44f34bf597a20f5c23985ef29d2281c4c48da517ea1fd460f8a97151a2a4c52c857f18060b342a24c1f85724862239ca8b15722acc54f8a5d157a5334a0f86a30dfa2ce415c8473140e282c50684751b4a24dc47c89b5116e161c5138c030a4e14a41758e5b19ba05240c7818711460e4473b8f9b0d012fd62f794e9140e23e49b7851d23b2297c23a91ce97a302045b887b10f0e3b1443a8fd310ca1ffc78e8039026204d41d385d70ba2464c24584c1216e10545d38bd129ad2fb65448aa7283e33ba5e8ca07141223e44e98bd10a3a2ddc5644bd196ee2ae25dacaeb15c62b94a4c8aec810329fc0408a8483372c2c5689385033502065438081290923ae4e28a7c8d730ae479944758b6a005c1f7d1f323f21222149d461157102060408a7a847f0bac03180a59c0e38fa040c08107de168c2ba85730ba21734896841517d9020604080a529e65402052c7ff0102029454d8ac115ea2c2c5689385155e29b4351820d8a3a3dcc080cebf142502963ff8081014a386c2f794e914022ebc9f740a5953a2b0c5588af71eae29bc15c85ef197e1a8c813408187de1ffc04082e706160c3453d80a50b4615d45a885d0814b53ec54285ef047d02063ff888d076e0f5c414857d052604045758ae3156e2a445728aed14c62b1c9f5834d0d46147475f88f913c223ac4c98a07130a24cc9e385f90bee16d4516942300c645bc10682db149206040c78b47055e08245aa8081002223fc0a780a482030a4c1eb888d105215f43ff8101152a2bf455d8aff15de53cc533948b15964ddc15c851d055e1ae46a48a131a450a4e1eb888d2a1504061eb888d105215f41f787ff101e48642e880cb02025324a5282b90b6a37bc14992b1158228dc35185f10a3a018c75f89e11326261449991c317ea02045a38d3919720bbc1578a528527532415c85ef069a2b0ca7d82af07f60e347454101911a4864414857d101e16d46f7810108ea2a6c9588ad11dd20ae414944759bde486423a8a9d15ee2b4c7ab8a3905721a8c47d900e88eb032c3e08475151a52bc5494475a432223485882b9069a358c1578a0107f625041c6832882032b045458ac3156653ec1a6862d055e20cc6a483fb14021e1c1c68bd080f30134080807887df29fc53d83ef08ea207c2b9857523ca11148ff928088eb1f041f7888d0bb235c453843efaa0e48643ff85d90f820f5c8f1882905ce0fbca45830f183d0fbe1eb882905ce17642db83ef0aea4a04260861f01d22ed45758ab715222bb455293c708ea507c1c994eb140e280427389371282076a5dac2e720662ed454d8a8929d20d5c5038989126e431c511830f2326483416a4bb5a0663bec1878bb5150d40ce54594fb061e50621f7d50d2a0640cc8bb93af1df650cc1f786a329d22a3451f87a50f4e281c505857f0c5a4924380907eaa07540c54551e3a4321764a828a9515762bfc5728aa9298e540461091e2aa0b168ca82550f987a431aa82d2190ffe1764a8290332a1b2bac5718ab7158e4fac9e386a30a3a409a819d033151a2a2c54e8a890c5a3854a8650338572540c70a94d10d46473c5689385155e40cc51b51cfa9d2) (ReplayFast.packedGroup 6 0x29d453d8a85150e17bc28e94330f36340c90b8a1491731ffc45c547985262ed42bf8aef15f22bf4a7987651a3230f46764cc995ee528468148b98ff6016c4078cdd117221e41d1886510c6196c3dd825704f21fe453a8a7b27a621e41d188650c420edc53f92191e3a0cdc1a085ef0afe147441c8a07141626244ca89b5275e403c79a85670cfa045c21d8e2e91731fec76287f927a622e45da829329063ccca3c85ef105e281c5008da5175e33245378af7160a0b3437e86c2a9071fec57e9487161551e62bf85ef1a3226144c48baf140e20bc66493f291732b9457c8aff15fa53cc45c4b93892e07e45c946dd8dba340a6eecaef154e292c57a87051bb937666ec8dd2a86f17bc5424d599ab229225adc51d16b50a4e1498abaa51709d4100405b8ffe016a92cc36f00520374366520ba87e33b2632cf7b18ca3f1492c48bba01a08820f1c4392415004e45d8cd5002606240f152598576238a90bc989247d016e3fd805aa1ef037419f50498cba0eac432500597ce43ea5fac1410d01016e3fc805a9153262447689371ec1016ea1b88a914be29745318a5b14ca29b45338a690dfa17bc2bf9259241e4a2c02d490d8dfa1a8c371890d12f71bf435186e11e5210e421148a99e3a29f453a9437115252945658ac715422b3465f86a30eca1bf45038a09165640146d2898913ba10645228c03218e1cd40c08a290b6a005c187820920921222454ca75286e14745fa8ae5155253cc57c857f06ae32fc3b2897b140e282c02e8063131226546ad89b5237e3b3c20f8007115225b447380870ad643dc21f4bf594ea1474a1b8bf5154a485c555857f057a1d9437e934f140e36944c493af035d2fd653d86a30a3a17bc2bf8cbf140e36944c488f91a320b345fa54619c8a40348f88050a86f1fe43e09437150a29d453b8a7f14f652bc53e5437a86e2a1aa2fc165021250c293ac03301c217442eb84c11cb2209c19e9275093d50de4078cdd25273f8c43a8fd3252621d47f19435a4ce2192a12d45f15910a4e1498ac2a847509455348eb95022a1c4758a84a69b0824102826f038d337666e8a82a45728544ca8f6499bb337490c4fbf8afe17bc28e8917140e282c4c4899511f226d48df8d191f8a0b0415f91150cfa22840a488db00cd3ebe8b5934d105d3a2e1b88ce9092d34e65748a9928c22c1a66eca8302033a2ca11810119ba1aac54a4cdd8c8e191466e86ab15fe223c2d7820d0f8e33c61858735105133763fc86470c421aac57f8aa915fa531c91588531426250c452c741220d040674594230c8e1914310810115762b2c54a8aff0a3a3afc50988a519ba1fe457e4cdd95762b2c28e820d152a0d3457f82b913c2280475f8a1315f246c4678883312523f3442984b90f2e3b0a452cf731551040674594230c8e1914324862102022a7401c88a526de083454b8791109e28546e088f8914b2a743fc8a891536229454b8791109e284c5f9cbe7272522965448a9b191e1d4459b8a01175e1232080c7f902011ca62d788a482033a2ca118a850c9219143238621020229d44478faf1a7233745f98e150e5250da5f9c73517e5337644783d919ba2fce1a682b9058a1f1c7ab8bf3286934e615c8d3913c2256c5008a131ac624a48d88cfd0bee1d947df8b049f5f0404106d4330e5e16bc28c90ed03af00648a64101857219ac2db81d702022b4c5508ad124520e4c1a185f70bf23dcc50a8a13126e23e45f389430a46148429b8faf064e0b6c462816d114d040628e82b9058a08344f08a01290200e43a88c8f02024fca647c88b0e5e146464741d785722a7c5618ac1068648a41c9922b1ee612e45098be71286075aa11d4230ff63b12a31c88d06160abc72986670272389aa30c7f1058a15fc2f794e91f02281c4c489951d62159aa1ed00f187a20baa11d42314e150ce18685b52115508e3fc942314e9509e8078a38a84729dc53d8a850a3a41faa0cc8750f62218a7a4c5b5002e1cd473e8667026e04b4705410182023d22106caaf15a2083458554179ef606ba9f7c4c90a354f8e154819f20654f1e2d881550d35310e28a8c42a75f01942f88544a6a73a7c9958b551e124cde0328544a6571da40c78b86a273147c89c48c38f46230a816c581205944fe7e7913ea507005c9414d598ea63562825d04b03514aa6335802c9ec30bac7b041db89ce076a4acc57f12b1450e2c29142940b28149a952838b5a518a924c70d2029488615193e2a0973844825521f900a295a0dbc84b036d2e6e21d8b9a97231bf45c847db873e1f6a90dc88d2441128e8ee84a2a4131bfc8cd4c518be2314288bc57f222d0166162805883671abc0d941b18e0206c2192c5570649478e355932aa19b163486640d1a3ba03428ecc5db2435475e32b9282a39f1c6c95451b7857246da7e5c6531f95472e1549416a32f0ea48735177857251e227ac4f516c145be37f8818a27b146490f49bf8c8626fa254c64720a907e625481f8a0df12a483750b184a644f283fc2b90bde409c6b150338612475a7a8cf5108493e6e03285f120ad3b3e3178795828219f20d9c79503661b8a745c0811505051e2948c9513e224d466c89fb116e26ec1a182b905da24f4957818719e6236c492814700d1386e8c988f89c0f53e452f40818ff202026b8c2d724c224ca040c7fb010133ce2948cf29a47)) (q (ReplayFast.packedGroup 6 0x331e4e98a0917e34fd454249bfa8724ac2441d4231cc20da419b45a7806a11542b9857b0b4e0252411d2f30ae6208c398483985a653da3cfc79f006e00d43fd805b0e3e112c64c84f110721fe43678883001a2dec6549288910747cc59948398f3e016c01b80350e3e32643c383b108961fec5b08839001e38345bd8341294220149e98dd914f920e601b8035110617323cfc05b0ff21ffc36792750e3e1e7c72c833700721cc410f911a8f3f016c38f89d501ba1fe43ff92750d9e00e43989423088e003c19b82d3244d1cc637b86f104fa1ef2239c721037a1bda1cfcf6315d90c0e37981bf02fa4dcc01c420d8d4a309a0fdcab915922bdc9ac8a0e820f1bdc8e986f082031054007408189ee13cc378405b80b6040432380812526040478e87fb0ffe48643fc805b0c8e020482383ab10ee21845c083a9205e26fc2d794652792143427b86970d3e1df42eb85d918ee038c19a933b06624ef408382b704aa06040d3800d086a11fc37d8a7306ae4f4c76288391b4e128a080c05b101e48640fd81010c8602020fdc7fb0ffe1fe402d81fb0c86167c2ba820d08e6223c8f2921b28ca00e41cf830288e7016c0fd86430b3e15d43fd8cc70e5e11ca188c735061e4752106c0e1026a27520fdc7fb0ff2016c0fd83110c8a0834475431183f6016c44787fb0ffe1fe42d7921b28ca0c0c1d0839f17e200e2181d2c113aa1b3c19b80e101ba186c3be91fa83f71fec3ff87f900b6331c44583030c8a19242d7872f0a3220a48a6942503f60c4405e87290f3e31da0fdc72f284a07ea181ccc70ff6016c39783028b67222c39885b2a77717442eb937d1fd313cc23f4107802e0c3c0834ed59daa0cdc19f824b1fd12fc628686970d3e17640af93d3287a2fc20ebc88f0b5e33c41ec81d6a3f7384401486eb23f6003c9dd8038aa374a2c51b543d85262a1454393db287a4a2a0fdc72f03f600e43f687ef04f2546680d8d03066d509684c94250765091e1239162aa2f1aac3a455158e0a34929ddc50d0886220c9dd50f7a1ee0b4aa89c5110c8a1fb415683dd18ee1a72702ce0510a50ac6158824104960cdaa88c2510351543e9a28028a9f731dc73054d9848e340c19e542584e21fb2a11cb61043e086c730800e853f0a7ca1453dba84a2b2a945ca31146627145175243a8462aa26eec119079137665428a73150228f46498dd91071128e9e98ddd15e1016e02d84750cae020481787f90ffe128c34488750b4651444324eb587462192251c6570b46128a344c03524e911d602d868908ea1ffc2d18cc721da52fa663c7fb0ff223ae4758a7e97e3299c5378a6d24862992374c06305b511d6344805b08ea1fe42d186e90c42195432c87ff0ff6331c44694330e5e006475a8bf10072087c1cf82a7066e4b041b4908b1c513ad632c86550016038c01c91e704ee15c475a4cc785262ed49e98cc715091ba602d85a30ff211d434494830ae615d4a1980910ff610dc22484451aa200e476293d3001e0e7c10f833706820d9c1b481ab24324f6c0d68a85150e20c43648a071b4a34d43748aef15f23a845264e0b9c16213a3c1c4cf0f05422e0d58e6c88eb1ffc02d868906161fec23a86550cb2168c39a908b0c3600e41cf82a329b24a2c10f81b91da94a2e5f880e3201a0cfc0d4928aa9b3005c81982071c2205e494d8336a67f300c57b44758ff6016c34487f90616168c39a91e5211615d423a8b511de2275275ac05106d601f2731c1c7040d354e01a803301c207ac11084c104491a2634480810c421fe43fd94d91cc62802348ceb515f91a263fc87fb0ffe48643448a8514f629d43488a071b4a29f453f8d531479382e63895068d2317bc348427784ee0cf26a9c75b1a8523b63f787e504e60ac2454c5ef29f51a2654387fb00b623b43ff81c9101e1fe490c8d530c42195432c8e0b14f61a245608afd256228dc55788a91801382e2d187ff061e005c01c82a528be499470580c904ea023c99f807a9aa71fe42d187ff1aa647942b98575061e49d4222808f0072003c15281b924c91a2653a85ef2a1a2aa43448aa697e3003c04a8bf0aa1b17bc52b94fb1441542e5008baf2909541e41988310eb607c2a06d40d0bad541615282068d234a34348550383524d32a7dd50f197d02b603180aca90715cc2ba9483089253eaa7cc27504f60cdaa57ca85197e295a610c487090a131428d48ed91da52bc3ff94be91db52bc040862100b6168c3ff919329f22a045438e65142a23b449b8d352a021feca688a751842254421b857700fe522aa80ca91156e2a945168a63068632f2a7cce150ff2226285dd0bb15f9308655494c71462299c6108a94a95f016c2d187fb29f252ba663ccc7150d53ee5a891ff8bae47fc2e854af94fa1ffca5754f98ff21fec1498bb51132016c0e48e150ffe48646a98621150e4f4c663948515ea2abc51b88a9942a16344544d538aea47946a88d529ec328cc2c68f609a6f34dc68354a1a94229f2a66c7531ba552bea578a6f15fe2ac45828a550f123ffaa57c6c92943295c5398a811ffe28f2a4cd4e514d1522e52b8a7314f643345105485980229faa41c5730aea10545a885d69c03093c0d54d538aea479493a80949a07094c1c54cc79aa633b202dc05b14ed23ee7008832917323ec663405b8ffe22e44078cdd252629fc02d88b90ff2) (ReplayFast.packedGroup 6 0x3c07185d709d613cc37a81c105561fa41298246a5632bcc3ad8b06a52706f4491527595d2298c81d8a48a05f24dc817944f15112ede4cf8bb71d414876223847ea3f74a0424f91ff004a44b28efc86b026247fc2eb91d5882a1bc28e2c03310d604c48ff85d7001a10549e145398f6614e25b8c7a916e14666113939aa023404461044a3a7da128a8a9cda51805376e3c48ddaa1f7061c67950f79b2a0eb461291dea0731d9453e502fa326281c49b902f14ad2fb65038a5721f62fb25dccbb9152940be1ab82d4a04b196c6154f639e3600e269ecd3d0f913c6e43c865d225139660408415020d355e0808d571caf19741d58c7a9c1b0384346c3ab0d19355e02d871f0202355c32d805b0606383401c83a91e890c0e01c93c90f6a0c0a706c1011aae196c02d80391c171ed40078e01888e1bc26abc10100b6359c38f8d569acf0ea49384d5780b6040401c87b31931342e3d984510de11eb66638e5920491a265ac8e5882f709d4625410180b61a240bd81010c92038409c87191cc21fe4310868d060639143c387fb06822a1c7058a848d1b00cc45d43ed996a00e20bdc17b00b61a2438c888d0202398408383ed089a199a1f6ce6107da1eb41538ca71c521a34a1448839aae213a344c1010d1204e402d8d67006600d43de8e568d131fe402d871f0d1108962e5849b04491a2602d81011cc2208c01c83110e26041c0bd87ff0d1253dc0df833f066e1fec2e385cb25821df4700830b08be081a344c05b02023984441417b8202016c0bd87190ff23984344800d196a00e432480e11c8a1ffc72c8cc71a1537de53b93ad0acd1a2602d817b0ffe1fe40808e0d006619240708df7001e1a2420a8f1b104e396411090388d13016c080817b1c1a1fe438c87ff0c9218843788787150e1a244274e0d8e321ffc73087f91046383400780391e8b0c446254e0d8e323984411800b007238343d683110e26222c3fd95190fcd398627c84fd0de105ee3fc817a9caf1c7c181421b959a4ea42b3417b8436040402d87ff1ace1c7c0bd803302721ef4181417b904600e4a7b821f21ee05ea6b3c05b0e3e359a706c66725e6041a6fbc137027251826b3cd670436040402d87311bee00cc4ff83111046312c9794df78436040401c80e1027222ee45d833e9acf016c10d81010c92220e411810700720c44625911a8e2709cc13786f2862309d413c86f28437016c08084fd23890406188805b0202086c38c888b0f56144404087ed0fca093463b85cc8437016c38f805b0622040410d87fb001a0ec404081bb0b9a4df42868e608437016c1888101006e1fe410d8d670e261df408186e9001e038c2eb84f71105359e02d80810bae038c00784510de213c44eac3d9111e16bc2438cf10031086e10d871f00b5086e18887f900b60404269803706320ec404085cd0bae31dc071800f1ace114420b86f109e2070437887870452176420c92190ff616bc243821b150a0d5c539421ba7a6005c5428833140e28046d28989175e29f435292bd0d8e061c10d91991cbe098c0928839842e246c596421b9586509c569410180b620e438c8101001a32d401c80e123fd0406188805b107210b400794fb0202086c0f58dbd082a44f210dc7190066086c41183368203016c41c8719062210b4080800f29f6222c12590b11bed05ee0bc817b0de61e7c19b483993aa0c4402d871f001a47fc0708039037e087ca7b87fb0ffe1fe43988823060609cc19b8839049e223c0d5830b040e11a44144839801a331c24f85cd0bae181407088389acf4bcc90e49d580b61c7c02d8731085a446a3eacf4515ed10b607187d516c10c4602d89d50e3210b465a8311006a169a6a9c6ef0fd11a265098be70d11331e0128e5699073a8452249d58ff210b4188805b0ff61c7c8f991f900b60ec40dd8e60885b0c4401b805b085a13dc040888389e64f0a216c31100b61fe42e685d7104e03740718029001e331c2168451082d1f563ea8d668d1329cc5428c93295d0c461888ef100b61c7c3fc831100b6208c3ff86889047041c6128b810de51e7e13f87bc86771d1c99e885086230c4402d871919060cea2d3c7ab19310cee02d87190676169c3fc86cf00b61c640078101104e354c22381068677016c38c833b0b4f32d41b4cc7b00710cee3fc86cf00b61c640078101067610540f585d70f5a0374379861f04de133c26387e8820317342e880e10202041a19dc7f9104e016c38c86f70de21eb48e9822101c21ffc72c833a8623016c3fc86cf0622169c02d879f06221ffc3fd882313aa038401c94f7043e06fc19b8369172e06aa411c05b0ff20c4436788228623016c3cf87f90d9e220c18887fb198e383438f83b09c1b00346548e0d03764b042638e6188964a22663c05b001e47cc374c45116610c46441805b0f3e398438f805b0ff2209c3fd93d30bb21cc418186ef0f7a09cc736827903020cdc1a083670356486453a831115022a144178a07126e331c3fa851d0dd228a2730c05b0ff21b3c007871f1bb3111c3984da7861606f4151820091071e7c02d88830b9a00dc27b8081093213cc39092c122a61be2663ca8518ce281c4c489bf992648fa441c79f0ff22d8402d880f0b9a174424580e10072508c441800f093e1ffc19b94f7004e1fec1a0904b0f0e2a0466389bf06e22bda4dfc371137d))) (q (q (ReplayFast.packedGroup 6 0x273c9e987469bb71ff403b87b516223b1413982791006197432d91d310be1e1c32b833f066e172c1a08e6d0afa278ca4f8ddb001e4a6c20b84370dc2272c4fb88151dde0b9c92f4ddb96224f4c00694310a022a146ed8a809cdb09e442f833f0b961ed476293d30f0e16dc40989f113ee272c9a486e1086e105c0078e6d030239e29a4caef07062bf214ed3d3053901de4058076853b26ec5f3882f276901de03b860927a61df432d86070a364a942ec865d0cae1ff42978039257a4e6c20c854d0206524c20c950f13c64de44ef9373053a06f400b820704060b9c1848181079e123c9a4550fa7a644bc93a52fb8afa4bec4f154939d8a2c44746914d27bb278c9bc801727022caca8e539ba7a614bc9cd89e31d1a089493a4e8d96223a329cdc52f0b5a4bea746d3d3102627c45f3882f153629b415c8e8ca5f751fc97d5373a7a63a149c08d5f26fd4bee8c993d324ea005c24486fb0e46204c6658e8ca4eb3a1440b89f117ce20bc9bf40778cba196c03b8038a1f71a9487d926080ef202c03b4e799a2a29f239bc4151ccd09be25a84af0cf50896391912e80ef01dc32e86570c421ff42978803044a00ec73c8419064a22c406d804f112e4a0c4f191930e6e4bec762826e912f4f4c9c08e85112e4de43848b2316ca284244bd3d3102e27c44dd8be7276a4e6c44b4e79844a00ec40180770cae18843fe852f019e278c73c8ec51622464c13751a9953649845364e79900614bc39bd3d30e6e1beca5091fd0de652540de881b102d1cde8c993d3102627bc637826f0fe21014a2a8567086e524c40d44058d4a2bd2137c81313f226d44f88be727c246a425a84af27fa19ec575422590064f4c03b865d0cb6195c3fe8225083210a42a89425001e32cc7628b1120224f844f1937913be005c81d8e7924e908963fe865704de278c03b880327a614bc8c982250e6e3b1458893e1102627c45f3895b080a3a349fe93f526d617cc8d484230a52259452f8ac927ba0d7c0104e8d9d8a204c4f8895b16062bac5688e8d0a5214148d45285aa662bf239bc80327a6197432d87fd0e6e127c20a86f129264e0437d8eef13e2206c4dd9372903727c45f3939b14ad1cde8dd855d1ad20f0e007881b037e119c3794225a326200c310852f004a009c2528dbf0baa122c24d800f044a3b1458891a9102627c44e7895b0a524a12137c0770cb6195c3fe85ad0aba46ec03991f50b5a200c9e9877d2a1e127c014800d082a11fc24086fb002e069c39b8eef27021be44f8826f04ea26ec5f3825507864dcaa87d1f5091616b440193d30c42009c24d800f286206fc37986fb0e464e041128eef13be27c44dd8be726e64dac8d885851519089640193d3037e1bcc39193810df639ac21b82250fe2204c4f889ef13762f9c63793732736159c52f54319cce489e23f8481002e1cda112d3d3037e1bcc37d8723102606ac4f88225244d4cb6105874ca5f74f4ca5091fd292a410c1e751fd94d21c2453251a9a7a6204c9f089f117ce256c202842312ba25848d493fd27ea4dac2fa88c5069e0d7452c51a9a0c62bd497d8a6ca0972f9c9e140778cba196c01c880b00ed3a365818afd15ea1e2448a4e7593e23b14235ca85070629f203bc46b075201dc9608bf1a862543a112c20b139e1d3203bc3a90ffa089458888030cae10bc03b85d5093652d4746833f0682087c00780cf13c6204c4f889e597ce2fc222fca6918ce29b2067c06f235101de1d4846b004e412c21788630ffa08945888ec510064f4ca9a865d0cae18842e580e300ee105c746800f06820ccc0e293812a3a033c7774077885e134428084a5004a3b1421b846308be11842ae80771cea527c8fe89e5066d47f69e9820b04ea09b41019381265a547273acb11102627e44da89ef18de27c44e78be701360edc76293d313ca0cdc105827504da080c74293812a3a29ec8058e750d0219ec907856d01ea045c7e68eae93cb0f941f5914e88d71ff440183a9113a218a112c8030752197432d86570ffa218c44e822508d6127c96091fc88d722749e98027085e412ca7b800f01c6312c13b827504da0d041f283eb25ee11ac53289df0d4a5482235ce8504ea4f4c18886f913ca1bec235855d229e014c4f185950fe65482112c429088e1be420b8275044954d6401877ca3fb45548fe553395f2299c54a941115dd54c6679895a9fb316ac7ec54d590fe3ad2690c2ab033a0822125c5011a410906071842d29aa175c27587e90482092c8b1552f99862bbaa96c87d10c954ae5f38a851ce24f0aa94ccfb16ca4a9aa93c0290f0a03743f487e510ba0cfc13692949d1b196c32e9523075209dc07183390b963a32a92c2ab041209443f455238072087c9e48336a9730fdca5c83fa91a7234c19c55219d0a3924a8e551f8cae14e2a8ecaf514da40ec529551981be47faa7dd2cb102d52ee7438bc4a95f00d48ef54a196061c2457a546585520fcc0f38254a33300241c29198a8c31ed4938944f90c20e9444e543da7a62f9c4e7942916ee52eaa14cb0306e22bd2a13c87d2249315e49a8be71386315c57a5425820622c480d80e4a78752045448a93147e492452c539ba3624834962536ba6d62a429b9c41b14a63a8453649158ea62454409533d97ce250c99e8b3726022a2299eca9b191a2aba374c6e900714af61d481a2848f) (ReplayFast.packedGroup 6 0x11962a983a90cae013440187fd0b6e172c2e48089150611947338485002e181e95b8e75280111963fe8a830b96003420b84370ffa195c2e580730aa61974a2f83a9009a1ec440185b70c0e070c6a2914f08ca29f43748bf100520ccc3bf46e9a56e50044f88ec509a21d44a8e8ec50705181e5898ec5009a1ff4044865700e6154c1d488030cb616dc1528017229a14545f8834105a6080c0d686070dd2206c738841a90371bfc3ad8afc8dd31ba46e38a7c8dd32bf4a4f8e488c0f20544f889f713961b949a445c99ad2317c0df800e89471bfc53e445f802e4532198c70d149d089e40989f1126a51ba0f4d44f10d5070618a82008357525452b40b9a3262c4c52b8a7122be2a12026c7fd009a17fc32385a9179a201c40185cd0efa02e420c842f1b7a040c01a80370a1a13cc34b8699090e21fc07f81610052202c00b82b7010252340d5919901c906ae5888ec527a64e043be833506624f9454282550946060468988248173013432385ff0b9a122c3fe880710064f4c5e685a90aba202c02987f701724cc401981551f96088c098869910d6144c3c390b7287a003422389f1232606ac5358b07103a2c6c4db41ab9626205437d86f7090a005c0e040b9809a17fc32385a90b9a15745e6880b0fee02e424587fd100e200c9e980e1035653547628b1103d22c045838afb103a1e2474641e9a7a62a14589881513e22f9c01c8de524f502e628684f3017106ae3238bcd01c216a42ff855d10161fdc2e68d670dd206ac24f850d089602e634c80b9090106ae3238d67093200e20bfc1e9038101de581847d15f9013640587fd150601342aa88df1006013421993d3083201dc3fe85cd091636f497e8a8502fe3b145888a0527c24fd49b589df0b0a0d34546417f80ee17340268dbd09e6200ca3e84330efa040c378404d900e1ff454187fd035618242ec88df00ee05fc58883d7009a47d42e480df08be11fa06fc4f3082a47fa026c17f0356182430585d911be01dc3fe85d72502181c06f804d1622117c2ba82272506278c44b460791be01dc2eb817f0446480222fc57d112d05fe0d586090c0e176403b87fd1b4605fc2eb91f50a9e206c005845e903706ac2a7807702fe175c8fa8da30ffa182430385d91036003422fc49f08be4eea40dc1ab0a9e01dc0bf85d723ea368c3fe86090bb2003c223845f08fd1ede9e98be7139e20bca14417f80ee368c3fe81ab0c1251842ec817f01be00e43d98c9908bf1c8c113417f835617246b4854f0c16237c89680771b4618243fe93d3254a17649009415001e049c432886b113a1e1c1138195037631fc0bf89e30dda082c4f88be7139e20bc2028748844f4f4c93a937326f106ae46f80770ffa17342e8848b0196200c9e981ab15e629ac5838a9928121a941a6838d1c063a320d5c0770ba2200c06585cd0916237c3fe81ab1d8a2c4411193310aba15f440989f11cda1e1c7628b11102627c4736920f17ce4a149e9886b150a0e34980845f152d088e818813110d506ae03b85d11006173446f87fd28c206ac013802304461ba401c80e5216e13cc04080092105088e03b85d111be06ac01387fd100651842e680350262049c24f886510d60034223889d0f0e089c2e88023225a200c9e9877d0b9a47d454282230aba15f42d686ed13e22f9c9fa88ad231d088e2a987f708fe31fc37d9381034e3bbc4f889f717ce27749fa87cb06820a0c12a41ab8ffa01dc2e8880328c217340d580df127106ae03b87fd0ba2200ca3093d30b9a237c737800d03561edc24f855d010215f42d687230dda206c9bf41ab91be01dc2e685d10ffa200ca308e6f044647d42458025093203948968ead02622194435889d0f0e2a140d5855d0afa16b437689f117ce273c9fa8b77231d1bb64098817292a47f20d5c5530fee31fc0d5817f0dda1bbc23f4c7f861231fa737cb331cde00a406c803891bf202c46f4ddb87524d126d6d423214d237e4038dad11bd2dd65ba8b769b5b1ff403b90110a9e18246dc92a5244e376c58893d30bb236b4542948313c635ba6d6c0772022153c2aa87fd0c1236e495292271bb6422c6d687ba9bb71ecc6ed522787560384806508b89f613c49134dada022176430586070c121ff45888ec527a61df45428dad1b4a304440a8a7d16261b0c0c084bea02301dc2e880e10ffa200c6dc85cd09ee1e1c9e9848b1bb63b143dd927b06822a14746c74716ea4fd26edcd67007101de4038076912f204c2a6c9f117ce4ff4542445f963e27c44e7847d0eaa2a120d1c78914fd01de46f865d0cb600e440587fd00ee1ed45888ec510064f4c3be865b10be1e1c32b852f0b6e117c2ec86070a36068c20c854d0206404495e93dd1d19068e2ec88030a5e16dc0d192fb1d19117e03b82790f6a200c42f87870cba195c3fe852f0b6e117c6258e8d13c601bc06784191162036c0279283112d117e3fe80770f6a2c4476288030efa1e1c32e865b0cae14bc2db8ddb083210a421788b10206003c22f8e8d1b7e15f44f180232022005c845445faa460d04960845f13e22166589881488bf4f4c4dd8be70d824ed422f885915e1376e03b87b510061e1c32b87fd0a5e16dc6ed8e8d0afa278c2ae91bb23ea1cdc9134e8d96223b14746881327c227c44fb84b517ce272c94286e10802108c4ae896f1cda39e626e906e9cdb)) (q (ReplayFast.packedGroup 6 0x264a6c824083871b3c6f9809881cb025c05c843308321ff4026880308d217346de84f30102143c97e80e513c6087a072c5ad090e005c5428a8316264adca2688148173025c02680b901ca21f40e187af225200e20e1c04d034f21f443040e5900e070c07285d9034e086640187fd012e089c10c41c3900e16b407285d9034e02e404b87fd009a11a440181c30f521ebc20d8039037e005c24487d910ca42d4095855920d1070e07285d9034e02e404b87fd009a11a440181c3295e106c0df83350262037e06f85d6866b025c43541c3875a21aa072c0970ba201343fe8469034e173407287f70aba15f440380b910061a2c435878715062a14a7d937113e103962d6855d01ca01cc998912d026215d4432886b0fb21ea48ed41a7812e013440381a710fa3ad20d3c7fd012e069c0e182271006278c2ec8332834f02e404b85cd0ba20384a56804d0ffa11a404b80b9034e15f42e880dd01c22d842e681c3100614bc64c886b0072295c19a850f093222d42798b1b0052120c11480190556519c3f481ad0ea20ccc54194fb13e226ec5f38a7d14f62a142fa85f30d0a371c95384011c2d0cce54187d729f5070e04b87fd009a11a42d681c301c20eac12285d710ca037c3ec847e8387025c02687fd08d202e42d681a70bb2200c0e180390a1e4bf4244847f13be4de400b844b16362a0c9ff92b7198909161d5886a83872a0c589881713e22f9ca2b8a7c834f17342e880e1007203962878fe881731ff40268803012e11a401b803310d202e42ec860b254a069c072800b1aa247fc9988165044e278c0e187750dae06040cf89eb150a53a48178a06844f1664a41416582ca16b412240e5900e1ff402684690f6202e40198097034e480430580e501be1bc42ec88691006106c0df8095174e08664f181c2837f16b436941a7809a025c3d883a910d502e604b804d10d21ec401980370ffa11a440185cd0ba2201c435827114ae0ea48e793310aba15f42d68a85062a02e419990f701ca11e4005910b0fd102e658d81a7017211920d3d2b1070902e676292b7034e20b43ad82271525025e40580b90aaa025a0c2c1bd01b7005c10140b9809a196c32e80390f6206fc026865b0cba02e401c8097085e22c406d80290542200c10c804f1e1e46ec3fe84330832195c23490210aa209144f1821f13c61ec4734913108b21fa43a88a8329f6061454244698e3602221c2ca6b15322bcc5568afb21b629420d3d4fb2a3a061682589f0812f201c04b40cf9d0e205a04bc80b009a196c32e80390f6206fc05c80cf0b8e195c2ac8051012e02e406785c70ab2014403f854f0012196c32e803900164af40268803070a4a9415085d90ffa1ec432b862108d21c6c1889131030a069c4ef937904aa1d443528a8308e340ec51e44698112399c2428017083711945414185870a0a8438d8e69062244c421b81a718ae09544c987510ada49d456740cf809a196c32e80390f6206fc32d80b90cba00e410c87fd0cae02e406789e31006061210cc00b009a200c071915507520ce424f851509863f9c66341c58f524c1205cc80b0171070e2348a82830b29f454194fb13e22f9c5428a710eb641c207fc6ff14fd02e694a80b9085210cc3fe804d1006195c3d8800f01fe176430592a50b8e155c1508219030a070ca13887d074a07140448ec50fce1d4454192b71dde332ca8e41c3a042106c4f183150386315c169c9f129f62a0a0e1c2a10e6606e40ca8200830b0ea40c240ff809a1ec40df80b90852003c02687b1086610643fe88030cba195c07f89e303865094659821f95062a14a7d89f113762f9c3428a7d0dfe30ea0e1c8b10ffa01343d884330cba196c40185b70752548c06e821f05a63b54a7b81b90c0e2a0a07fc0b9116210a400787fd0cae070c1928dbf01fe106e2d689f5018641a400b8312838716b402687b10cba196c32b88030ffa0ea4a9180dd043e340c1c590211daa040c15081b90fd20c4c238914e81734a54403804d0f6206fc05c87fd0cae182c401865d03862a0c2ec841b13c611a6a5194fa88cb4adca008c5713e1106e2d6902113ea1564122d2830626030a0e1d2bd017301343d880b9037f21f489140b9809a1ff40df81c3150601343fe80890cae095c40186210f8214bc2db9193162609144f1831529f627c44dd8be7126a29f405c80530aba106c0d68465150a4adc62b8c3b2786295c35f882d05a911963d882a5040e0f0c23c885d1b85106e762919329f627c44ad893513f202e402189b514fa2c4c4fb89cb17ce26ec54289c30d0a295c37f8dc70dc63c9427292af01f23cac4558d1723550f0e1008e1105010cce152802320361fa423c95030372081a122c5ad0aba46ec39b8485002e54ac95b89f1280106fe62f871b037e382a0e1c7fd150601343fe865b0cba09142ae83c3011216b42be83a90f62200c31081c304ee40341a08cc72a4e1404a7d89f113f22f9c4da833315c628bc66d8aa68667339c54241c3809a196c32e82450aba0f0c1d487b1100616dc0e1800f043e3b540dc8606838716b43fe83150b963b1402680890afa0ea43d888030b6e003420b846108d211940e1833309a21ba43a8841b27da5482199c0dd17e200a4199947688cb5494a8143c38f620f0c73484150b91091612287f7222609da122c3a9100601cc232824504ed) (ReplayFast.packedGroup 6 0x11ec52245558a3a256ca5d8a828aa7464c2798a99151a2a4c18ace870d4a4192140ccb5054a06f41408185062a4bda140c7b11c2206a4140825110ba1f9a2a8c00b009a0ea407190e70f5a09da2a7c34320b513ce55f8a9f15162ae452e8a4308f70d0c49e4479947a1c2c53e401380261fec5408241009a004c6ab805b0cae1ffc538847b08f113967638a4088f31394550851d08f1139653e8a57176e28f223dc7b508c911e68c98b4f14b511960de92728027004c5414433a94a3534568412385122a02009c1231012004a20dd06b15090e1621c87890a3a4a844f889f713ba256c16082bf11422cbc46d895d0106019c7a890ee86eb35f44f78b1e8247195c091804d161a1884588881313e227dc4fc89bb13ba272c4da837515962acc5638acd23062a845649355222a351c48a8f290ea6107c28187cb087a0a449764375950229f40918b11009a195c586881313de31bc00982c506ea27c428e89bb1d8a16dc674875316ba107c1c283ff939e29c44ad82c1057e001c53f8977172611f21c2c1231d8a2c4400985b707520e0c4028a8486eb204c4fb89cb13ba27c44dd8ab7153e2af455d8ab90ea6313c5ae87890a7e25ec69287cb233a2594148926282472a0c0098123066b2a043848333901229f2091ca810cae29dc5398013024609040268657161a18844048085902627bc63781df141e10dc28e89f113f226d44fb89dd13761ed453d9115010a524453e8325902627c44dd86a5189e2d74674895b083e0b0487a8a3c810b095c54992c50ea62d74674841f292228fc87a8daf0316021473b41238f6a0ea443188051139004e5418a810026048c144c70314fd048e52b804d0cae004c2db8621024629cc0268657161a204c4f88be727263b5a120c04d14e9048e58682571622204c4f7822702463e6454b4123902627e44da89f7139627744f889bb13de3b140918a5d14c6483ca728a5b14b2299c5328a5f1bf21b8c79481e3222a0a448ce94588247204c4f789f7139627744f889bb1d8a048c1208ac924a22a4a120c81313ee272c4f88935177626ec4f78c4f16ba3a843dc8241151a2a8414482b905da3bda120c1870a3a40b4a5892611e122a5448781b50a7d089e12b8a81043f204c4fc89b513de31bc4fb89cb13ba27c44dd8ec5043e2974531920f29ca296c5338a6514be37e43718f2903c635f488a843b03be0a44888919d19aa0214450421f902627dc4e589dd13e226ec762812314fa204c4fc89b513ee272c4f889bb16ba1ee4674841f03862b2c56391831542351c48a91150a0633544b3843c8387313c0c3881313e226ec3a98ce90f722d7418c89ef18de27dc4e589cf1776283c0ef828904323e6c5a38cd5010a24644b78f5d042e1e340e142198a3a2d7420f8ce915ca2db45ce8e8b122a2cfc2834123956e2acc54f8ab915760bb43a98d43189e44643c481871219004e54180130f6a013432b8b0d0cba196c31081230e2a46bc0de8107019e10dc4f78c6f1bed048e3da812323fa086457393a9159a2aac5788a97192a1a9493089ee84331bec384870f225e292a091cb0d102627bc09193a914d22bc454b81dd8d4a4982091c621161a204c4f887b5048208640918a6524821a9423d41239026095c11289fb116e27dc4ee89f1126a3a1c04b8ac915262a9c5258c5107223b8c3e98e770f1a401a04bc9f1137627bc3528c4f1d424834773926080271ed41d48863113a200454183a90cba196c00986fb044d004e02687b50cae2c3412b8621102627c44f789f913762eec49a8c6f136a004c55e8ae727522b345558a6915e2086c74f93af05da1ee421b867f012e52445274097831a43cc2a09362802701343108657161a204c1d487b510c622740918241043201343108657048217c440989ef18de27c44dd83a90f6a197432d80130606382c01d8c4b04ea1bd421b8097141e4d5204bc5350ace087a009c04d0c42195c12085f10bda1ed439180971d0e204c4f78c6f13ee22cc4f88bbb13764d545ae851d1e6a159c5328a4b1f16151c03f84371fba004c029805d03ba038c02841dd9cd6003c37c83ff035a22840c181dc812f1c8c40989f713ba27c44dd8097064a539452d8daf14750c96a1d8a7c812f10641d487b5012e218a10cc9ef18de27c44dd8ac70432147439181bd0ace10dc37a4241902627c44dd87b514ba2ae475082251485048e1d4865d0cb6048c113c3031e8a382a10fca5f15922d1c62741238f6a0ea4431889d0cae01345868fa50832188440989f9136a27c44dd8723043219ec04bc501024620ec41f88d3012d08665718a631d4229220e1c74b1cf22842091cb590b8e0dd204bc37717e101360268123012d05964f88be7150a295c6b18a7081cb44041fc40b9a56e205204bc80b012e1ff40268469100602e4219842f01ca21a443e81650b9a4a941568c9f00724f3c432416590fa51f46de850f193e1f94156878481cb02e42198097009a200c3fe81c3064a03943d4947d0f621ebc2e685d725023ab42ec841b0432005c83440e5838602e421980e50bb2086405c80e50c16070c1928429012e1ff443593cf1b2a47ec0b241c38172025c02681c328fa1ec43d781ea838702e421787fd009a025c23480e50c164a942ab82450386059411389e30ffa176421988030665070e026880303860ea401c92fd2676)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5ec40b410987ea0fec960837904a604241c4417b950a29ec0a3c9f113f22f9c4da88310d020d04776409f8cae040c0268b0d00260edc12b8621028e05ec1928ae7285a2c0c57c86ab066a2c443838a4f06de264c4d889f103be283c33e867b20ea10ec08b809f08810dbe28e8bbb17ce3a6c68c883300a60d04165932f16390cd628e92a113e227dc4f789f918222eec4e58c6f136a373468c8b9d03be154c33e4325862a1c0c3878ae515fa525c526906b140e282c4c48995182226d468c81df20ea19f4029809d00fe0b9c09e8e0f14610c56950827584ea27c2181d06b15f909d65f3841b14f505ee00981030c42095c0268657161a051c4008b11102627bc28e8013020605ec4008ec504db29c4930921e82f721cc1d2836d066e09e44314147876e01342db8ab7272a2af455d8b150f120dd421d8439028e20045608b1f0eaa27c44fb8c1117ce273c4ee8dcd1a9a319c3a38d650be608d446041478f122ae44098753189e27c44fb89bb13ba272c5ae87cb0a7e25ec11981cb12c60a52081c04d0cae2c3400994270f6a449c0818acf159a10cca528ad1140e30446ae881315921c3c8d781bd1489040e54182410206013400991270f6a509c32b8b0d074a051c83a92a105ce0cd40bd91af037a3a120bdc6fb27a647f4775817b03b24e020bdc2a3037a0f0a0a3c0130f6a509c32e865b0c4201344f889ef17762f9c6378a0f086e5244083851d224e1bec38a93d3150a4fd4417904f29e2532419281f08207013400991270f6a509c32b8b0d074a197432d86210482040c5808ae922ba2c1c3aa85ef105e281c5058da5131226544da8d1904de19f402980f1028e0c0c70580e31da201420a3c4190df61c8c38a8a5115e63a848b0841f14d6060487a831529ee00ec88d41038482004c1d287b50cba196c081907525420b9c37d83031c16312c071827504da2cec8d783c31d09040e120804d0026449c3da94270cae2c341d2862113de31bc50784371cd6040c705817b0de9040e31089ef18de283c21b949113e22f9c4dd8319076e1bec38a877d27a6040c18a937f19da051a18ace6b1676038c18a414795ce2bac5718a491a9a319c6278ea119d25122067cc4f1d42443a009c04d00261ec4067805b28321c6491a40cf8cae29dc0678657009a0dbc66e801301122c34310814707060b1453a846920ea4a841738a7f19f61c1c29486ab09e514a65538a41054a0684104801729f513ce53d8a851f7e29c2234c9f113de27e460884f317ce31bc4da869103be10e421d8bbb17ce147412b86ab12b6011c2348a850bde46fc33e883304de14a46e68d190aa7045c04e8e2e8a5317bc88a8ecf0c0d11a65528a9115d638b47d782bf22f217dc4e04383809a051c067865706de33740098b0d0f821884234851d0aaa27c44f78be70d221aac8d48383050317bca744147819e195c026836f19ba2c344028b13102e013431080130cae2c34067836f19ba20140a3851d0f8227c44f789f9136a0a0435583830aa2200429445519512498452d452998de283c21d851d1376095c52b91150d5649842a88a928707298c9308a90850327c45338a950572200460f41478f822adc9ca8a9f15762a2c52e8c95057227c44ad8f1305720bb41a18c9513e224d416b8cd913f622dc4dd89ef0dfe267c3dc90fb028e2494140436f8cae033c009804d161a1f0412b8621232e0dbc5748acf155a2bec55f8b070d5617bc28e838314d62024579928d140e282c4c48995136a3a7c507867b1d9e10ec6fd43838bde2bec5678cbf140e282c4ca89d7136a154c507436f809a004c8cb83a9019e195c58685b706de2b2c55094a515a21aac6698a5f10121564564436f809a004c8cb83a90cae033c0448b0d0cba18842db852906de20242e4838320ea4a8417392b7054a53ec04c801724ca348410482750372496419b802505be408a1c1c3a90b923b1412b89f113de27e45f38c6f136a283c54285cb08762f9c5dd8383154e2b8c0f89179237e20cc767826f0c0f0d6448f45cba92e54ba2e4d39515762b0455c855999f627c41c1c6ff070514a60268013232e195c0678b0d0f82188423485290aab2c4c83a4529809a188400987c10cae2c34067919708d2095c4f889ef13f22eec63789b5141e077c29485550bde46fc33d867d04de135c28481171679155600991971509154e21c843b057a0aec59788a11d9e05044be85ed1f41154637f8ce90f7200845aa8983165a14245fa452997ce14745728a63154a2bac21c8b371d3624a43b18761057a0aec5a44469956e4e5454f8abb14ba2b041ab82ed192a39244f889ef13f630443b18761126a31bc45b8dcd1156232466a88e1125611a44f08567057a0aec23dc439114111a63fa852919e60b5416b818300d20a060a491a2819f013432b8b0d0026197432d862105021ad43888cb52262208c08390e7086e20247058551232629d427980cf159e29ac69c85548503013432b80130c420a044028469196a382c1b78b0d14ea1ec423d44f393e227bc5f38c6f141e424223dc47b086e39a223dca77141e53744c9436f8f620ea40718c4b067209b41b785150fd242c42619154862b003c37c841704ea172c19f42818026196c32b804d08d232d47058551050213cc58691930aa629f423d8aad062a2a8223dc47b0d4a155223dcacf14be) (q (ReplayFast.packedGroup 6 0x2b1c54881dd15c507a653d8a7d0e121d4c48a87b90f96097473b41dd8a3a077204bc04d161a00ec009886b075a076452b8b13102e025c53e41d98e4652ba04fc801013e0eac01d925d0026364c5408a83100a004c04f83ab03b20134586803b14fa048c9338b13102627c44e78d93056e21843a98c4f2232060420c81e90d4a2d8407188410bae0cf4245932c83d3112c59986f902fa218441d883d107e09542e692690fb9076601d8723193105ee0dd83b0828f048c580833115e1048e4f681d914a1027e009886b007631ec92e403b806e013401d805b002649c4019871f104502160058e4e80772a0c20d8123010a00dc0098a7706e600ec434817b028e1104091841b009a004c01d886913e22f9c5388a85013e29ca0a3c013006e0dcc53f83c3009a538a01dca81009a048c20d801328c2051c0428a7703d200dc3c3837314fe1c0c58f89f113ee2f9c4e58a7b08d200ec6a88ba7086e36a43708fd70d5a1f8a234c41b002600dc091808514ee00cc0f4920108d247fc4d590b688d3004c727414795162a4454d8a97028e10b65f4906a8837004c1ba8a8102f6090493f81230a5205ec144880113ee272c4f889cf002600cc53f87891a8e10dc652848b06e229f21b9c57d289615d422291fa82f714a40918033006e004c93887b504f605ec112d1fb089a2e9a091c0850752048c3d88df314ed048e5408a7b02460dcc0268a751a76072e4f88be70835048e1b98123002608941ba81cb010a2c4c279858b102e27dc4e5852910020ea46f98787006e004c2168d6700663b1458884688a53021453b44f39626004c6b38033006e2b1c573838516da2c94355842d13ee272c234c6e1086e4a1a1b9c013044f359c53f4123809a004c1128d6706ea072c042803715662aec9ca8a5d153e2af458a842d0f124a8c4fb89cb0dc210dc0199286810b2a0c2af804d010a2c34009812306e629d41138869150a29ec2f78a7108820c544f84441902e2024589431597ce32e2113c04d00260214113812314ea29fc0f48787062a2a0428e855f161a2c7c4f889cf17ce1aac83587551d36319c8c08a90862b2c0c381831486e7089c00981230abe01340428b0d06e621a4a7183ff94fe0f0e67d8a7c86e70f0c11381230abe01340428b0d0b6e2c4440989f117ce42ec4e7851d1d8a4f4c4ad837327ea20bca7894c903e21e2418f8b7c86e70dcc58143c3844e004c091855f009a02145868abb15822ae467d89f117ce0f0c43494d6878701342af8b0d044e02145608ab70b6e09b2091c0130752048c3d8886a84eb128c53f4123844e048c13a438595ca1c0c5734275809a021411382410abe2c341c2881313e22f9c1818bbb0a3a0c6413a8b0329e23a6c4198d19105e413c165876125650e0e4e78be715d62b9c3aa8b6d0706545c1a0820b066d0e16042801307520edc96e427584ea204a1c1caeb18ce2b9a181cae506062be2136cabb157a2c5458f87550f1227c44fb8be7139e27744e58d4d1f8e11f43e587c903c617cc2fa823509aa2302113c04d010a157c586801324e251846b387b5074a09ec13891af29c62a0c40b94fb05ce499458c4085900201342af8b0d010a0904113801306ea2c44762851d0abe013466e881304da27ba113c01306ea089c53981cb875221cc432416b902627dc4ee89f1177626ec627875319d205ac3e581cb04660a5470c89271f3624140c84335902627c45dd89bb1d8a2bbc533833503850dd63d88b66844f2a04026855f161a0214120822719ba0dd453d86b504ae29fc53883458a3a2c7c4f78c6f13f226d44fb89cb13ba1c0c3558789253e351c5ce81e3068a15a488a838486eb2a04120804d0abe2c34042822719ba2c442db8a7f06e7204c4fb89cb1a8e10e476289f113de31bc4dd851d261a29f43608ce907fd089e1138a82844b0dcc11243458c5e235c59689651ea2484433782371e11089e400824107520edc2af8085009a2c3412b85b716220d1413c9145044e0dbe762881313ee272c4f889bb177614744f78c6f066a2e7410c8a810c5e147440989f1177626ec5968a7d26a6295a10cc81313de31bc4fb89cb13e2273c4dd8ec515ce0864571433595de33a419a43458752004c435433595ca2bbc533862f0c561ee47cd891e844f157c1134325a3ea4c22112cdad1bb62d62042d12714e601342af801324e2359c1208d93161a29ec0428a830c5618bc89380370f6a09ec8d7851d071a095c01988230df6089440989f113f62eec45b8a7114fa3b945968e9f209e0d145aa417b801605ec37c40858482004c938827b1b261ed46b3804d235e021454141df8d4a308a042c55f161a2a0453e8709010905ee20a92008027004c94a4147952e34ec54a41038bde27c44f789f918222eec63789b51b9a346450781df0cf619f426b8552813f324c48b4089a2d62a2a009c04d0026022402d8879224902265418103009a195c5868013074a188404f8ac702f6439c3d8887d054e02245688e290fce1fb43a881090a020b9c0a3881682f7013432b809f15662b1c0818acb161a004c1db82570b6e2b348c18d3b0e0627c44fb89bb17ce273c4ee89cb086614fc4008ac926aa1d4c6278915083e1f2ca8b81cb045a140c1308e8a813f195c081804d161a004c1d28621013e439c3d8887d054e022471487e70fda1d44280810905ce) (ReplayFast.packedGroup 6 0x2ac003825d00263974430833110fa0cd42b9857d174e37cc1ea83db009a091401a85a5250e2d4493e80090ba21764413816505ca335c0d2416582ca1bb21b4cac106cb2af46ae8ab8868b2b0458a8d9b1579097612280ab006a001c009833506ca001c0098345066a15cc2be8245009a09721a2c245015600d40038013066a0d141b2c3a30d9e4a1a1a2c00700260cd4026824523e602ac01a8b31068a002494343458076004c026800f16c2209c11086d10d12458a19ac007089202aa198ce5d2429091612280ab000e004c5b4803500760cc472e9357233e37ca198c0ab006a001c009833108922e9c9438b5116c2175c41e84f727110cc605580070b4a1a52122c007002602ac22a8ba7204a21cc01a8539048a025441e8b60848b11542d28572844b3cec513858b1459069e0dd909c82ff02447ac40ab800e004c01d8039056e37cc432817f0f761f6443e81a707ae0894026837314ea29fc19891d717aa51f403f8091025e4b2ca7d85d1090627c44fc85d900222f9c47794690156091440494e91509091612289c302922baa198c04d0026001c01d8039056e08944328df302fe1eec43e81a706e629d43c38437066211148fd85750b4a53ec40489f123262a145f3893529d217bca80433194fe3b14251826d975a204a0bfc0070026013401d8039056e089413692e123f237cc0d38331066a475c5ea947d025e47ec2e8800d0e2a209c3c186f7090605fc36b4335889a001a198c1a70026001c1b9803b00720adc112804d04da4b846f98787089a475c5ea848b0252024409791fb0ba2126c2ec861f0f6e044408789f1102e1bb41738e7305ca0fcc0f28b9686072a5c5498a9b2992357215bc1350262037c5d342258076001c6f9801321821eec0d382250076001c6f9801321821eec432803908a62f54097883d0ba10a2653e83711501069e01d801300720384706800d23fd025e06a816d065900ae7e792b9227d001e5418a77034e00ac003804d161a090454280970a3a29fc3558a7b14e2202483f8a56839740cc0bc81c6812f025c53f416b961a072c5408a85051229ea015c01300560e8c0b5952d150107669e98b111add05ae0268b0d000e00ac0d38a7502d60e8c0ec82898f8210b493f41d98f822b9458f838313e105ae1d1801315d62bf40b5952d160505ae381816a834f004c01581a71502013458680070056090414482b703b229ec40485ef1aba29f20ecc013034e29ec2f793fd140e26244ca8c11102e204c37d8a771d0a00ec009830324ba0762181ce8505ce17bc026851d237e415c20c8053247e069c0268153002e383c03f856b086e47e424141d983b2326215bc0130056069c0038db90f66004c1d1803b06d10a2e3778c208513001c54241a78f52069a015c02b150509b643588650f522272123cae519f62b8a015c02b009a2c340038241048e09765428a731926334c98a424794fe2a1404bca7b012e29f2122caa5155e2a9c04bd28d17d233ea015c097009a001c586803b002600ac29c8a810f5221ac1d6824529c61c448ef424590261bec8ef402b802600ac3d4886b075601340038b0d0076091495f8a8514e600ec3d4801310d60eac37d80391a1601346498a7d19a61c3452b8a3d02f6003c12386d0848b013458680070056090400987a910d60eac01d92bf102627c45f38a7b150a4a3453e421f916a06ec97c4097812e0a240268007161a204c4f88be7086601345868007102627c45f380970f8216dc0e58303102627c44fb89cb13ba2f9c3c48d4702d610ec5758aa50eaa08667fe87c883972adc1368ac082d7072c4094097800e1f040268b0d0056025c53d804d14ea072c2204097a9c60cc4409402b800e227400988610076412492e40078076004c0158873000e2a0443283a726cd001e53b804d00762c3404b80130056200443987c1268e2c4410c8cdd102600e426989ef18de27c41db85b7000e204c4fb89cb0f821e2429f8a7b14ea4c3453e8b9102d5001e55d8ae5000e2a5210cc8731d69001e4e789bb0a3a2bbc60f8b5d05820afc20f88a3000e229c4b48977087e3a2c507878f0c5e2342015ca8314ee025c120802b14fe1aac40281dd9626464c832402b805600ec0098a8110de41249b3409f8876027a015c097009a2c342db802b14ee29d4144851d102627c44fb89ef1376273c4e58c6f14f629fc3c486ab03c62e745398a7112b60b0415f88a712e63a2c6718213068900ae0158a7683870a447c9402b900a20040268b0d0f82025c5888a7514e6013458985b70f820864415803b00260914269802b038629f4589881713ee27743e087530f960a2c1b7821e838709ac3c4833480573b1453e881713f622dc4f88bbb20a226ec18c8c4f19d20774851802b0c5e070c1b242458f821eec12280388433086455b40978076004c04b887304ab21946158f26812f20040098d931502025c541409f8c56283a04bc09f100a025a0f4c7090d4a44220eec81713f622dc62790a313e226ec3848ce913de31bc4fb89dd17761474828825d16aa1e3c7be8b2c812f01340098539161a00ec8c98b1314ea025c3c380390226295c40b89ef03d2077455041e9902e27ec45b89f713ba27c449a89bb1e5e07a4852825483bb2a9c0ee8a8884ab27bc12a82b706631c2453e42b793ee277453e825d8ea6245486487ca84ab))) (q (q (ReplayFast.packedGroup 6 0x1cc2113c0070caa113439841dd9542160454f41a59cbe2a1a0b3ca7520ea29da067c16d09aa141c0c8890b13050136543800782ce033c003864710ee013402d902507b63d8a0b3c0cf0ff6001c02680cf1aae191c02d904710ee0f6c345816710c21e1c5b885d70ba2122c2ec81a529c1059e78e80ce82cb27c483a40df822a03ac61840cf9506001c32380cf01be05940b38e5d10c1059e53b80df000e191c0678165204a0f5c0ee81670f5e544c4334167819e0594812833101be29fc120851d0b0229c4540943f0f122c7c4f88be7139e059c74d41dd81be001c32380cf02ca4094198804d10564e5c1b74165819e089c003864702ca38ec15b803882cb0594003822714e63f2c01c41658662037c067822702ca29dc003864710ca01341db8a750d1629c453f86ab03ba16041db80070c8e17442ec831513e2087e67d833282cb29dc19880cf01be0904003864710c21ea42c083b71056059435a8a810866087a06fc0cf044e001c323904901be38ec1ba886081bf089c19880cf01be412401c8fd31501088e3b087631189037e003864701be3ad453940df809a001c335904901be00e42698a7514ee160422a40dfa09210b2067c0cf01be001c43f887b0662089c323831f068a2aac19a8aa90446106c01c89f116421a521a2c0df000e21ec3238345044600e42ce8694868b037c003887f10f620ac323951f00720adc0978df318361e1c2be85a10d1e536c2458a8129f64b2c3aa89f11c9250f41ab880906e50c7e06780df044e038c070803908920d12067c0cf14ed059ea8b831f18cd033e067816688d3290417d8a2482cf001c43f8a72819f033c003887b1501033e06783310eaa001c026816714ea21fc538916b140e3044950870908670ccc5894167809a059c10fc7552292392210cc76b20e5033e10f8331019e10cc269800710fe21ec33584691596460c5508acd0e062c7c3aa821888d30cc4067843309a6001c43f887b009a19ac2db846908d62aac55487550d561c0c3c48b1f04da27c421c8be7139e3534633847d2a2e17e42fb8497045e3b72235c00710f62a04003866b066210cc26980cf08ab1d5453f870308a911a655d8abd153e2c543aa84558f122c7c10cc9f113ee2f9c4ee8218819f033c10fca77009a059e2c08a74819f29dc1988433000e00d443f887b019e1764349868f02ce0b9c965914f14e6005c58b41679056205c4f88be71a9a20bc4198aab27a60d5c4048a68819f001c219887f019e2c64113803509ea087a067c433000e21ec54082270662090440b89f117762f9c4dd80350f66001c18c887f18ce353482785f702ce4afc55380cf19321c8c5204167902e27c44fb89dd0f66001c2698035063219ac2db8167257e29f20b3cbe727263534633875513761a943848c4f1422059c7fe8dae8867089c72b803886eb00e45c084f728a22e9c2eb85a116a10cc61988a8506ea089c00386470866344481b803888670dd4113842da04a00e21bac0070c8e2194301926c844f001c323822707aa0dd454143d59c7609fc4304375809a001c323822706ea0f541ed83d7085a10cc4348a80886720ac1b787b110ce09c46ef442d844e001c32383db06ea20ac02683d50f820dbc1d2886488371d54003864717ce273c6a68d7f08f90dd61ba8a8487b71ed44304375800e191c25483750f6a34421eac227000e191c1d488648787141c1c1c295125a260a06fc0070c8e174406f868f0ae5089e1138a8284bb0ae482d422784ba001c438887f10f6089c542833515021d5453f86ab0e060e0c4e389f11a8e2c8421b944a8707001c5f3917b29c2122c2ec94da86e7507c52c4335800e191c7ed4227800e21ec540800710e2191c019825d07521b3c1a28437150a089c3818d47138e2f9c19a4227800e191c1134345800e191c5d38fed0ae50976541825d009a001c438887f10f60d141b7ca7714ea16045428a7f14e629c4540943f259e45aa1a2ca77000e21c412e804d10fe21ec2db8a750b020d144048b13102e27c45f38a57150a29cc9c98a80868b16041d48ec51622204c23589f0866b001c3238d4d18ce17641a08dac8663001c4388a8484bb0134003887110fe21ec3238d670f6a49c413d91af04ba2a0a144d4ab14e9097653a8a7702cb4f4c5428a7314e22a0453e916b0e1202aea678a068077054ca4440139522279c52c4007800e1fec026800700b6004c7de8007009a016c38f8d57015600ec78d801302ca219443087a902624f3c8fc80df09064a2400b87ff14ea29ec542919323a248620b2c0ab009a0594122ca7b286e29d20b2c00710ea004c02680ab23e605949e9803b1e3600d46ab805b048a47ec8ff81270ffe208440f8e1301862a145f68989275a26fa122c78710ea111c20b848b28ea069650489d305110596003803b002600d4026805b238a477a01dc165000e013402d803b002630ac01c416582ca001c0268d57007621e41d64165800e013402d803b0026497443540ab8ff2001e0038a8280ef1ddc3f4400780ee004c00380ab04ba3974430833110fa01341228335174e15cc2be81650b4a2d442e885d9068a20242a6927e82cb001c009825d00ee02ac72e828480ef004c00380ab04ba3974430833110fa013412293d3066a15cc8eb857d09160594588881313e22f9c4e790bb00ee076423e942c82cb) (ReplayFast.packedGroup 6 0x57c586880508660df45598abf156a2d0485e437d961a10cc1be8add159e4ad4311899121790df640989f113de2f9c63785590ad60df4568876523990df640989f9136a27bc63789f117760eec85e843715be48148df8deb0d050516003814483d702d439a872d26761ccc37d808d009e01fc1848017006a00cc09a8153026e393402980710162009c1ee843708ba118c22b841508da07ac30b925705264fc41dd845483d729d41be81eb17ee18621becb0d0bb21bec1eb861908d60df42a283f7130a2eec4398baf13e23a0c72f8813161111b609a80b109a220143be43dd826a02c402987350e661cb437d807f07ba012c21384810a02144c26384bd28e62014586846c87bb04d405881370e6a1cb439986fb00fe003440283f1161a0f74240850123ea131ca39846d886611b440989f113de2eec63784ed156642f455a44ed88d614e42a2446d957e2b7456790bd1ac247621eec00d026e04d403f8387195251cc37d8805293a0f72235c51f0a3a2b12219cae915ce2bac571842da40a35721f8c513090232a434c43dd961a224c1498bb527e20fdc6a083410aa502d6046804f002e02d401a809102a620248d283dd001a47a21eec04f061202d40a98e4d011a005c171c2e3269902d6046804f00fe0c2400b80b51c9a13cc404815f02b21ffc2168039089239f427d84ed013212240048805269a071c0c0819d040e00a415783f107ba10bc4338b0d0a7d10b602784f3011a0c2400b82a32066081c0cb842d011e4d8205ac08d009e0c2400b807500da01c405781a1009602d424284450131068600681971012322401c80990892479a05ac04b084e0de401482a90a5102360278309002e1c8c2aa808d0072112c279848700da13c46148098811b1c8c1848017263e013c046813502a6003c726844700e2121c24284c501630de48018028809f0c2400b84330e464c7c027803508da15341bc404f802e0c2421987230aaa068405880b50b4a16b42d885b50072112c02783790ade11ac172456f86f21c8c2aa80390896202404c800b100a10d41fe84830a1e224a027c4330e46005c02783b48aab06f415182068a9b02340078447264511b605884330e460c2400b931f016a0b9427a8039011a04d400783f3088e11ae0f286f6876b112c1b4c50b0905013e0588433101206843918309002e4c7c05a85a50b5a16c42da842708b61334265800f06e6013c402836905ca13d401c83b10de207943d586ca86d30e1c391857d06820d9c1b48207037a0ed41fd889316f211b21b4c07f055e17541b441a188661c8c2d285ad016216c42da857d00fe0c2400381a105ca40cc1a0837d055e20241b4c5530a9a2bd45819141160d06862da85a508661c8c1848017263e16b42d8857d030206842aa834106fa0de41b482a303ca11aa1b4c0070e4601fc10381bd06d20e9c09b92e126d21536902854d140e26542ac856b1aba2b7456790bd15d115ae56d8ae7217a2b322accad715c642f45644369800e00e4912844b0a16120c20c84cd0fd2457483192050a9a0da450389892649155621987230612005c98f80b509ea11ac0f283fd07e6216c1d38c9888d74aac01c808d2256003a219c433061216d42d880b10b5a02d42358554868b2bf457a8b0715822b445758adf19f6176c31183448aab15f4404855505ca0604003880526d248140ec8a828aab21f45e9446b8866001c1848809016a16942d685b10b6a15f403f834106fa11ac0c085550ab20abc43e8c9f24ca318c1d38c248ab32c442a9881327222c0455f8add160e2bcc6018b2921551556003855488d70df41a08433000e16b42da85a50b6215f403f846b0aab1bec9a8855393e227bc5f38c6f0a9a2b4457590bd15bd1536902883288d70c2421985a5002e40cc10282a307a20fa40e3800913ea2192219c309016220242d285ad0b6216d403f843308d60b941a0837d162211541498bb527e24a844f889ef17ce31bc85c91c288d701fc2be85b50b6216b42d2843303020684402853e886702d41848017055e1ccc932903302f214a41bc81a1030216942d685b10b6a15f403f8309002e201429f87330a2a11ac219453f962211541498bb527e2147495089f113de26ec637856923863d949a5933f15fd10ce0cb81a109061064266880508660abc3f4820704fa071a29cd2050bb62b7a294ce6309eb00dc01982a3040e30941f944f38612005c7268487090a056426284a986f24c44014446b8612005c235808f08921114048800f0947322c01c446b8612005c2358207206605e4216c1c7006e00cc216446b886e01fc3ff82af100a202458893f108aa0eec405829288ab4f6c5694433962250aa216c4570016026220dd20515090f6e18480170e464c7c20d844b088e003c1b983db0071106e4048af710162b0c1629219161220145858309002e1c8c98f86f70de2106c00791e706e615f42d8810715da1eac2f78d5d1609106e184801700164c8c1bc82e5033a07940148159017e39341f985a5026a02621edc1bd19210dd62d3803886e702340a98e0e86df26ec8b081870f722f9c3528cc319ce3c94164835f12b623147828f2a868b16044f889ef13f22eec63789b51b924c6433d841921a10cd627884fd0d3d0cc69878574863f016c3218fda862b399463894e8856f0bac1ab85e51319090600386550ade)) (q (ReplayFast.packedGroup 6 0x7ae03a85a50b6202ec01b827d04f6023443541cb816a014c0b581e5009e0c24707815300e212a440480750b4a16c41e983eb017600dc13e808d1c52219c475416b809e0c2470782e507ce40ca05ac809009e005c18480b5027a02fc03680750b5a16d42d285b10afa05ac21b81cb03d62c4414993f108aa2ed428e881313e22eeca1b854483d701c418482af0e6649940fe9033001a506a0e5c0b5027a01d42d285ad0b6216d42be800703d60abc39981ca83d72c4421981eb160e2b049ef8c7909d907ae2198b111c5607ac40989f1177613b41b241eb88662c0455f8add15e61d942768c3d1c1105ae05a813d00ea16b42da85a50b6215f400b816b000e0b8c0e582af162210cc1a281eb1c562afc56e829d159d0b8e37d8733086607ac55f8add159e4ad414ec62316b507ae40989f113de2eec63784ed15664c6455a41cb853a02ea0b5c5a50b5a16c42da857d0612072c0d6816b055e49920b5cb1105264fc422a8bb50a3a204c4f889ef177631bc2a28671141d02d603a85a50b5a16c42da857d061202d421b846708c220240b582af24ca06b40e5887d1b8602ea0e5c1cb159e2b2c0f58ac88397072c55f8b0705bf2ba49ba85ef16b5072e0e58ab9157607ae37f8cfb175630da0e5c51d039607ac123851d03d60b7c4c98bbb0a8a53cc2f786ff15e90b7e0fd8a0f19f618b457f41eb93e227bc5dd8c6f0a8a07ec37f94f28397204c4f889f713de2eec4e58c6f0a8a07ec61b94f282d707ac588800705264fc422a8bb51a8214744f889ef177631bc2a28a0f0bde4e1205ac071039602d401b80750b4a16b42d885b50afa005c404816a80e3013c184807102b2383a0e5c809002e00cc03a85a50b5a16c42da857d02d705ac05d816b05060abc0f58b11000e0a4c9f88455176a350428e947913e227dc8778bbb13ba10642a28483285a17bc28094b70f9d02ee18480170396081a05ac0750b4a16b42d885b50afa0c2400b80b500da00e440484a9054602ec0b5c733028a07aa05dc20723a602ec28a87e9099a120a05dc1eb0b6e001c9f8816b08a902d603a85b5017602d40a28039053b013c00b8309017e0a8c27a82df206502d603a85a50b5a16c42da857d016a1cb439981ea816b005c18480b500ea16942d685b10b6a15f40fe880903d507f618480171a420a7401440bb802e0c2405a80750b4a16b42d885b50afa02ec40484a905c607ac399829c83d710cc58881eb102627c40fe8bbb09da3a5a171c5b10b4a02342d685b5002e051414e8325001e109c88285cc853b005c28a8483015f109c0074075809e0c2400b80c5193a0fc463f805300ea01b409e8153100a02bc1be80b508ba0b8c236829d000e11d40a283d688db0df40278c7f02a6005c18487230aaa00e214ec29d07af45342428c21098a3484014429d8e5a1ccc39a829c85c7013c00b8309018a01b40578c7f02a60df405a845d100a04f403a805307e232740078447082a11b4171873507ad0b8e0278c7f002e0c24062806d06fa054c05a800f088e0b8a236c00708ea05142e691f7229911769b0857886fb02bc0278f8f08ba02bc00b8309009e031403a83f1193a0df40038475028a11b415480290a16126424484cb0b9911b622e804f002e327418480c500ea001c23a814500da0fc4103903302f2003c0ce8443264600a222ec3f1002e1c8c22584870a1600a4216c19d055240ca1bec7ff100a013c63f813d002e0c24062806d00ea014c64e83d706fa202414e437d8612005c157850f040e40cc24381790886003a14ecb0d08662c440f5829d06f90f5e58686fb0e5a1ccc1be843303d60a7640989f113de07f45dd8c6f09da2acc55a8565263107ae5868abf15ba2b3c95a84ed0c46261a057c805009e31fc09e80170612031403a8053193a18840578e7d09f213bc37d872d0e661c8c39a8145090210640f5865f161a10cc0fe881327222c0455f8b0715e64ad4a0e41fd93e227e45dd89b509da19f49028ac083d74fc41498bb50b1643bc28f8ae115be2b6456b89c515b502be0278c7f02a6005c18480c500da327404680b526c2005c0278c7f02a6327405740b5832e26a401c40af8aee023633180070ccd013e40280af009e02d439a808d03d61cb44058091011e051439986fb0612005c3be81fd001e0f5c0cb841908de11741c389a9007247ac762829327e2186c27f864b176a35044f889bb053a48149fb44178cbe15ca0fec04f07e207ac04680b50e6a051400b800d088a07f4240842706f200a40ce91cb238e071a1f8c30900e20f760ac8e4c83fb11bc20b84bd09d61282057c1eb0122023c0278309002e07f41eb844509024c840278309015e39340ac84a8815f0c2403880af01610f5e0078197135200e4224848109de47920fec1eb0122023c405808d016a1cd4399872d0df6013c184801707ae057c057815903fa00e42548427001e065c4d441fd883247ac8f294fd05264fc45da862103fa35021ebc1eb101602d4396845d08321cd40468091028a1ccc37d804f0612005c726805300e202c4213804b02d2065c4d4803923d60a4c9f883d711262ed41fb858b1a820d9c8778303190a27bc3f8851f0a42281c56f8adb262e3f5a1ebc64b07e10df61be8ac1161a2ae455f842d157907ae405808d016a1cd40a287330e5a1bec027807f0612005c0f5914f027a) (ReplayFast.packedGroup 6 0x93415a452785da38fa27fc9250286468a279c5190e66121a278c2af0e663782276c2b9259113ae2d7872f20251346039815b018113162938f708943167422685788927044430e41a18c2237fa047c5a5002e0c14048808f0342003a23acac30bde2c2a237c571026e041a236c5a308d7113438f84678ae6398408381370aed118689c884e88bb49e437b445598123dac0488b7888871e446c78b1e82c31a5c34f810b02c110ce6b58d40885b124c3ce8746882b223c2d78cf087e32fac40a40678e1a20645b2916080832f9c5dd851f215620bc2a1823d01ee12dc66a88ab004223844b2804100ce0b2c7b883f08083000c020917287e32eec7bd81eb11410fae316862307c32a1c1efc00714f10f6e53f8a870f224632170c2e115610f5e2088caa87a72b1c28e8ab687a318d4507437d9eae001c1a2437394e645245424369867a0cdc0989098868b0d142358ab286cb166c538434588d6378a181caaf0bca2a7a171c713194d0b7e3268696848f46dc46789b6848740348f88338843729ec52b8a2114e63edc538420d831a1c2c3b28ffa83fb100421e41fb926a256c63682dd057a22841aa8cd483d70aec359895a814b0d5c05241e5882a077e040849e82d704dc04640b591ae25b428e8f350ace36dc001843e80eb4f8ca094071802e0c242aa80750afa16b42d285b100e101d6963803880e302d400b83090aaa00e40a98071055240cc12783fc80e3013c03881a920660f4400b83090aaa05ac01c83a1026a054c05f83a7016a385403680751bb207920e5cac31eae151a03ac053232604c409c838d005201ec00580750de210dc0f581fb03963a0c5ac926c8397072c57b8ad31eae077a0fdcabf15e62b3c9ba820c83d707ac55f8b0705be2b3a0f5ca8703964e149a5935914f6357431694a483973ee44ca8c11043645040fd40758f0e1bbc1928483099a32a442485cf08663a0c0e58bbb00ea13b41818a5d156a2b047d38ac282d7081c10282a9035101c603883a7104501c69f1801701c602d470a806d06121554027803902a604d41d081390262003c05f807100a600a44008431090610dc8ff816a83cb00e4038800e8397284c0d2c855150d05ae741816b142606920b5ce8317762f9c03a940514f6397c2768a1515662ad44ca9318816b01b400b83090aaa013c1ef83e1206600e4963813507420e9c09c81310afa16d42d885ad0b4a02fc44980b5100206a2071c4470856120a05ac053004e008c0cf807b001649dc2418437093e464c2eb8e83016a264c4f88a13043607ec72f9141161102d65dd807514ea29f423580af83d22a0203acabf256a11ac2a2406d802e0c242aa804f055e4c9c819803902a601b401182510486093c0cf946507fa4b1c09a85ad017e01ec93b80750dde1184a92407589061f64734406d802e013c1578309264e40cc0dd806d02a6155401481a900e2506c223842b090601d401d83fd026a043405f40758fb24c4a038c30900d60dca036c025004e14540d484310eea354c241404f8612005c0278071016a1c8c2aa931f01c600a403a82af264e40cc057803902a602fc03681fd088e506a057c515076a1eac26687e880eb01c40718029002e02d439183090aaa02bc036837300720ed4265816b0302013c707813d00ea16b42d8844b10120c942da88050b4a15f473086f10b9a1e1c3d98433048e0f6c74193d314ea33fc83140af80e2038c01480b50612005c391931f015e446c05a8309002e1c8c98f800f00ea005c05a87230b5a16c440483251ad1038e05a8723085902d640280750b6a169403885ad0b6215f40278309002e02d402988090952383c09e815303ca0d940b5818105c60abc93281ad039607ac028834501c6039ca7c80ba81c7145400584a501c633741b4862123e6120c22b94b509f63cf43f4436986d20f4c37f8abb15ca2b2c57f8a9506fa14744d889af17ce2ebc5ff8f6d185d0f4e5718ac915de2bdc0f8867d136626bc4ca8baf0dba07ea1b4c81313e227dc4fc89bb139626d41be836915c607c433e437da9e619f45724369a3222e1c3c39150868b2bf457a8b07270a1bfc9b242e3816a014c184804f00ea15f42da85b10b5a169400b88091c1e04f41b2816b03022c441718afd15ea2c1c5608aeb068a4f7c351800713f245949c289b50a8219f2171c309016a014c40480750b6a2c442d8804f1c1e04f42d685a50afa0b8c003829327e211545da8d410bde27c44f789f917ce2ebc4da882f2176332433e876526950b8e18480b500a6202403a85b5162216c4027857d0b5a1694707813d0866091c40989f113f22f9c4da82e283cb013c18480b500a6383c09e880900ea16b42da85a50b6215f40f283658df61ccc0a28433048e204c4f889f917ce26d41718ac115a22b7c2ed8c7c85c7481433e8cc31d6d091e2198b01157e2b745838af3159e1d9495a86231f2238220f2c04f061202d40298e0f02a601c4254801702d6065c0f282070546091c007429d8d463452123c427048e00e20f2c04f061202d40298e0f02a601c42548017001e109c0f28c25048f110c1b441e5801e01d42da85b1009e0c2405a80531c1e054c0b581e5039607ac09e80710952005c40485ad0b4a15f41fa80bb112609f44ff81fd0a2a1fa420a8751099e17345418e83068a48144178a07141630444da867d048d)))) (q (q (ReplayFast.packedGroup 6 0x175c34385d4809b016c390804d010320fc614404d80b61c8400983d90ff2001ca1980170b6a3d241f7401380b61c843fc800700260134185888d055e44c4040841528c653fc2e885cd1bde328407e83fa8103168c876404d8026016c02680811f7a4b5432c8b788103016c3ff804d00261c840dd81bd00b6001c08087f901023204979803917aa1b4c37884bb2502167c3c3848b29a2503c5ba94d680fb274c5bb404d8ff21ffc026801300b61c84003810100fa16bc4458519105205ec3c38b791ba219245428a130d2e2f9c2ec94e882f71bcc0f687ec80fb5344a0794d7140e2804352875b00fa05ec5878a8a82f705ec5638aa11152297a0bdcbaf1312147447c855127d6431c31693e680fb289c5118a2d143e1ae451440138ffe001c08087f900262a1c9e9817b150a06948c9807d03be018c7a182eb048d05ee519817b146d069654f8ac315163b241c9878282f728e434a8a23247a289203eca5b246229bc91e8a588027004c02d8721034a10540bd81ef00fa369c01c86591f7901f618580090ffe016c390929b0352008c03e92391046058c1f9417b8ffe001c08087f902f507be02d86551f79069615181a5111e004c3ff805b0e42001c08087f902f602060f7803925be398404041ef8cb2089a0bdca8702f62a120d2c2a30616004c02d8721000e1fe44148415048213dc1a081a523e647e4113803908960ec40f7848284830904113803925be0206040940c844f002c01a9518834b39843338139025a0fda009c05b00261c840d28e0083bf0d943c18a70834b001c02d8013044e06940ef844708e5077e02d872103be001c080922d0f7a00d49004227801a1c84979891d08e6174a0d2c7f9000e004c02d87ff0e42040422381a482f7464c0bd84f6834b1bc43c39193150e13dc0bd819b880a2b0454d819b14d905ee9e994390d4a50840bd834d14c63ccc52f417b94462a4452c94c926de22e2009c05b0ff24f4c3ff8721000e0404007817b03762dec37987bd04e61e7c0d28227089a13dc1a0801306160fcc6f791fe8027464c5398a75281e507c009422780b61c8400781bb0de61e1c0038101082a2a1c1b2885114262f9c24d41a580b61c84007800703761bcc3c387f927a61ffc0808621044e10541b281a50937529c542422780b61c840bd800703761bcc3de8033044e199a0efc0070936077a27bca8709ee397c4f28a1289ef29dc3168a7a83bf13dc8ea81de923b114c37844f789ee1ef485b80331cb1245e3268860841b0ba459c8357041a281a39bd2050e6e32fa487d243155d2436a8d8a389217197c92a48df953e289452d8e8f1545236e571875315cd234e0dd8b968ba7174c3de80351b39233e5478a8b1446405c52c45d39cfe174a45acaaf153e0a0455246158c2a2f0a458cdbb07f922b673d8a7689db29bc57b8a9d156229542768afe913b2ae45458a43157629742768a9e912f00d401987be80a30144007421b84362a1a44ac6a514c92176431813910c121561d383f8820b041419c4841953a0ae45374579a32624dc2bc8bb8907f168c38f844d1f7a20f627e86d2907721e48d0482d9ffe295a413c4df042e24744ba80310c7607e2412c15f11220ff240fc2a7074a0fea40ec7e907d21f921bfc37f0c2d206e2d8946a86ff0dfc92547f782be16c435047dd8c6a3dca22ec45d0de11f6644488488faf297c74c862d000e29ba3e9d22b1a09194e32886528f7713f404642b387ee0ff413882b28ca7194c01c47b789f204dc01c47ada1be0b6487882dd057a0d5481441fb85d2063438086a3137624d46a186c521be0b6425b841f0fea07ea3cecfdf105d1e4e37e8793218a1f2220ec8a3083a2d523c1c85118e252020d2ca01175e06921d9c35722e10cf619e833702620eca3bfc9bb1776505a3bbc6271aa9090e70982428e77456439bcc3d21511cc63d3839910a11c4e2ef8fdf1c111c2e448948e8df31ab477e46f5888e10a423f46ed9466162456646e988a61b762b9864b0da715dc23785728d9f04a434c46958f1628e2233c2250b061a542be85730c8619342334225844a516a233c57d0d2a160c2b98577026e1b3c365862108ce2bcc55f8add100a2c245808b070d271d942f28c5488cf119c39185830afa1a542bb8e730df615cc09b86cf0d96188440a880527a627bc5d789f117ce397c44a8ac30a761a4a233c57d0d2a119c2c146d1826e041a367c71b020d1b2e38a81079cc2041a34ac44d0b051a4e4178b0a83ef07dc1fe469194fa4504540468f8d4a29f2100c71d055e0802345d2c107420fe2344c15f0b6231fa256cabf0bca2b72207c88917860fda118c44b1cd105de4a289a3140e0ca419385bf106e05dc20784ad04620332342c5191b85198632f8661089a19fea4880388ce32ae43848abc8383036c0e0466393de2ebc4f889470e75197643d864d10cd13ce2d8801709e5196e28f92128caf19347ed408f888a023a323cab1000e2a8a317c13902fd18ae427826b10a5186e1848bf88c33161433e460b950e443453b45cb8b12205a2e4ca8114fa1bf453f45a7997a29ca2cdcaa31fc2291a2bccfa911f115be6ca886309fa21922b5cbaf126241e22b2c7651c110f5632683d48ab31d4c55c45538ec60d74418454d8bee14fe3b0882e86c70b6416a80f7047a0d8a29cc26f0a8514a63c49514856b) (q (ReplayFast.packedGroup 6 0x191a169c7970c723bca10dcf431ba105f65f58812813b164431190bd013a186202fcb13063205f44fd805f116e001c10d417d901e53ec40a822513c605f42c88a331646201c517417d8df60e145c78da3089a1b4202fc34316260c648c989f113f227ec49a89b5116e336416b8a79144229ec540805f0b22396c1c88149071e0f346728e770d021a0c31285dd2221002622682850e2a20fc37b845d02fa22741698fdb0af62d440048135097640fc40092dc89773bec19f8a7085a7227438a86f708ba05f465b8285107e39fc73086cb0976066c369864f026615f42cc8efb05a62eec19f88cf1521227660485a501221b2c2b9485f90c2218c1d48e7e8b37194ca1a44a18b36128234ad085160505de3fd81768d0b17ac462417782ee1a1432987b51d8a09e43d8885f0c424774003884b0ffa1fe490c8f1d06fa4f4c34a8831140e280447c8931057229c419f8a7914ea032c2f28f4090ef179453a469586820d3419b8a708d0b05dc34288770b5e33c400387fd0ff221947e58caf04fe00e428683350d2e495c0ae80190c3a132c240468582ee1e1c2d78877000e1a1413f87fd0ff2486434a83ab1e3a2e0401c850d0f5e0cd434b816102163854540861d099611fc37d8a731ce242cc51e469582ee1a1413f85af10ee22743d487b3007204ac34d85d90ff24f4c90c8a710ffa1ffc78e94e7106e1a54503489da43229c415c884b23ba1ff41be87ff02ee1a1413f85af10ee3c747628e7129ce278450088370bb21a6c34b812b1be91a5615c884b23ba0df475e8a7c8d0b21dc432459b84fe510a0bbc7ff02ed0ade3b2916a82ef21dc5c98a7114fa001c4258b85172e1ff43fc921923ba3c74431886106fa0d341c686210ca60e942cd86a315b21a545658aa902ee0adc70a85788b370e940038a71069a212c1be8a7d11f2278450389330d0a22742cd85e5167339c441b468590ee1cd45398b390d0a2a025cbc87723262e4e43188610752194a5c2c87710c648dc4304b7ba766295a15bcafd15760adc51848a99152358a31bc9bb2705020e2928637010615a2020c5e500812dd673f92fd02fe00e2372c449090d128e1cb8e32811f111422480170afa023c06280c71f62055425142698dca09a43704b73872e37725b8d15710652db643a8fe312161dda190c0250a2e132c7f741bf888a10a40df40f38c46177c4f889ef13f22f9c63789b5106608f44a385850a4a15a4079861912b6170408b804719aa0c8497f4b6591220abc5b24b698ec630045ca8ec11a0d2d9e309913296cb146466f4b618bd638da5acc6131fb11fae28887ea969f21ec6e2865310c12d262878038968316147254b3fa206172a59ec5250bbe38942b34b3399521a5a3f5c87d0fd51efe3f38e510f7d2cc64488b79219e2de401c82a70fcd08060cb8200965315dc2b98091020d2c865bc87e89637176440d4b178c7e45fa58ac2ad00512c463298866961f21f43d491a090ab055c42a4b09a66a3f9c32947a598921e9484d414f8232053a57dc81317d224a256fc63b072e214a56dc63b18012b5e35189bb17ce256c6018ac5859220c2523c15f1122186a502c357215520f6614844d107a2cd24ffd0570a863dec81549f5a32607a24f6c81513d70dbc4f843758a322244171837493cf18f45fe49e5889a190c2b949df830e251463649d78e66370a4e0c5811519139e273825f11991c2e15785190e6613c43f787730ef63064656870b02ba13f47968b7307f125ae83a89f117ce17dc4b58550937f45e42a68cd50ac60efc42849af939a482448f47698ed20d4c0c78ff3168926ae1cb8c14933f1e644c8c39510a1261e2b28a9692f718cc60049758c66046433e404197760104854497399862a4a4b1c2bd00ba0b624a2c7f10fea3c6249ec65310c924e66c9871d0d0a194a20ecf670d861b040c3841c925f29f448ac709150122a6497910690db21fc3fb479390da218a0edcf3103b51bf641594d688671a8c3c9442d901e06da1ebc5ef08650ece00683d685d71c2448a409f85d60eca04ac6ab085901ee2bf809e80d71bf4995400f80d6003a037c06f001d002e005807a8013002404a409980120262411c30315451ef609e86988f3f2c9440a8707149d1e562ed8794834b0bfc0d2478380a643ba3bbce7f2869115e00684568eb72b0455a8a8b144e2a7c5f28ab68d7318d453b4695a6722aea138c3fd04e20fda343c47515d9199e5728ba11461178603f8c7e8ba714742c08c7520e9167e28e858117fd15462c0851d1af241d229ac42b243913de0af917489371fd42c5854488e71fc441785350d81119626783f707ea042c126802886f7157c335862306f64d2a1f7c70d249d0fae4b3843e84e309c496b41038b0a27bc0818baf0c5503ce07980fb0c310ec6582837b800e2b6a16ac5df0eed09ce81582dc848f0d1c5d24241861a089e2da871f105107be62282d483bf38fc1ab8e34834b0dec1f9419b8272208a0bdc95d12ca246446688a100422e14314852d0bc104065108a5705d629ca07eca7b009b0fac53b401380b6004c026878708ca066a026c05b0e42004c0408007150e1ffc70a804d02021fe40bd85b301f9066e3908081000e326437986f10376111c00782270c923d220bdca871ba2284c5f394d7033503f600383650ff24f4c90c8dd1142650f499e848b0196) (ReplayFast.packedGroup 6 0xbc49d882d7050e223c29b811e8723010c5f391b104760d3441984b907221a120a2c14513c61cac57942dba8261b5a08fc5bb1e55010e49a82b9069a0b6c6d9894317ce46c441984b901f2010c41188ab11ee238425682f312b61d04193832d023e00fc3d880d4911f2f9c8d8871912860ae44ad81b71149207e162881f1d09208e5f387632361207e53d8a73148e5252021c3d9126a0ae41a682db17ce20cc8d88db30e321d8c021853701f212e445588e100d20bcc4038abe8f6342ac03447218cd63caa1c8cbe7069a20cc2f591b10972250c15c8721027e256a0f5c87f07222dec3d9924c819b03347bf417197ce0d348d888330bd6207a066c88f000e24d45f3834d057246c4419875102e239c425687b117160b5c1438223104607ac15c80cd156a14dc02e8f1112b507ae0f580cd0a6e2ad2411c88f17ce46c43a881711ce212b441187b190f60b141738e85055e1c9c3f587e70f6200e41d390d490472f9c8d8852f0ec60d3441984b90cd624d45c582871e56207e11180cd8972250c1a682b9019a1c844ad44bb903e194a0b8c171095b1c645414171904612b45f3834d106646c425c8943126a0ae41768cd912b60b5c14384bb02e223143588741065a00fc4534823895a2f9c1a68833236212e400382b91546256c066c6b30ec60332256cbe7069a20cc2ec888f10f6001c4a1882b057212b44118aa30a4a16ec55083290c9a165c5ec838d05be1a6c32e85110252488a256cbe7069a20cc8d884b9111e19ac0038719128624d415c8bad095a0bb466c82d7050e08ec29b8bb6975b223c43d852f175a2f36326859717b22ee685a8572975b223c33580070e322eb45f3834d106646c425c8943126a0bb466c828704762ede795872111892eb656e8525159d2e963518ac896f7218c8f0886095c3179455c49a18e4e451a45ac7271f0d223e1ef8be7069a2e9453d40cd92863bfc3a080cc8e4316ec782816d22ed0336066832c8e331fec1ec413f84764b9409f42ef8e320bbc5f3834d0e422b848558ac28e431c645f3882b02ee2ee238cc00705de2a1a0cdce6103351aee1628b7b14790f665f38ed885df1ff45f382ef07b2428453d43d985de2f9c1a68ff70d6a541a177c7211fee1c8435d8bb700b624d45f39411157a1c641ec8415144e2f341778a428e431aec4478bb700b624d45f388b50e425044843871915011c8635d8bb700b624d445a87fb058a422438c872129e922d61a682b905ce0c2c18682d7179a018c3fd8a2e8d772edc02d8bad126a2f9c1a6882b05720b1418c88b5153e2f44a088aab0e32222c2d7882905ce0b5c4d0806314821aec5124bd18ff62a9a5e6c34d05720b5c5c582c513423c1c7c64bb7976e29e25dcc41b1ac52ede53a8be7069a42aa5d6cbe7166e1fec73845fb97ce32fc4a18393276203bc59b84b9057200b44ad866b0b7617ea5d5cbe71ee92ea638e91468d771c842d983d91a1104fe35d813e8f2b1e5465f4ba78bd60fc25cbc2a71122057c41283fb21624baa5c2c027004618725c0c4251dbe10fa5b4cd85105d2c4e2c78a3895b333344d241458e22051250cc2cb0935278e38e81448c4b140c312867a939301fc62e49bd97ce24a2476c81317521f423cac5d90ab918a631487948d531aa43c6c2bf13c10bae281878d05d5170e45588c511ee229c20185c2907f1d845b4424f849e043401447a78b6a13aa33ac31d0cea50e22bcc579109d06c60d887a7072a27223fcc76f137a0b0a382c7fb11d51b4e63891588af31ae453c44ed8a2610c424444eb9b9215fc20c867b17a2283a1d9ca19136a28544ca89891b9215fc88b8c6486eb1c1451e42e986ea1592139c18d05d20d5c65f901503de281c3b882bd057624dc139913486eb454c50343698a2e18447f743218e3e16bc05b851928661fec4ea801906ea111c244937d28f50c1e183921884f70cdc1b4833d04f61bca183ca710f8e2a1a05ec5af0912121c20886d2816f1cbc44585190af202dc01384cd11d902de2bc87fd064216bc397888b1052146405b87290d2e02f40aa815b1cfa13ac01c8411191e1dd421a40b78af21ff42d7872f111620a419083070a321fe40bb87fb26fa0ecc208805b09d6124c05b80bd0aee1a7c2768037066a4b9a2bcc7fd064216bc397888b105214643fc913d203202f4350869f09f21fec41f89e305c600e4324857893c71cbc44585190b5e20a41909019017a1a8441f87fb0ffa1fe402d85798c3a008c80d88ec89db18841a286690066391497384ed0f0e15e241fc027099e23b22bcc3650af2379a190c51911161cbc2d7801909d6122420883210da71fec3fe84348c8f2ebc305420d82f63faa0d1c1a302ee20fa0d1c1a30da629da0d1c31d150e068c1068a7b1e3a1b4c540831d15b2068c323878713c52b6690c80070ffa48141be82c52726281c5058989136a29e453a923f0afe347c8ec85b5002e1064280848892bf257c212420d841a191c18e81a30f0e2a1c4f1ca7310f22202106ca3d1e3a2a047bc820d243124f601b8033011a359a467ca0f29de264a3c9cdb103361e4a440c863246a218241fc31d150d1b4e323878711011b463308da28d97147c74d464794fe1e2454045dd8f122bfa0d1ca810e3e068a2ccc78b06e112ee1ae8fc91fe50e4643f912512790e3e56f88cd077e3ce21c2c6230c5a))) (q (q (ReplayFast.packedGroup 6 0x96e355879104b6285c6c081e104c620d46b2425b8f2227744e587cb04b633da44ec79113ee27bc4ee8baf03c21f2a447ca2f0b122b22436d2b716d10c4e738882e83e7030c06081f3062521a63b1876119a921565748acf26ea188c0038adc906b4e9c4ec4823960e3a0447d8a6a903f3a14541481d874e539c8f747d7936a13aa3d8cba515951d065268a4b138a293a1c2caa5070a2a822d9c5b3286602da23fc73308fd1c8654c8a8d0ba62a2a317c15f0b4a1d0488e461190fa242c39045c5a71a2b32091c80f1032048c52790e315e112c62588506897712ec52289a5159912ee83a881514861c3c55e4333962e31aa180c80b14e90ace28f85db0b1634ba05ac58b14e902ae055880b016a27c44028a7b17ce29d45428ced101239c205ac81f015629ec53a858b19ea0cca055c80b0976207c159889115021c3c4028a8501562a1c1db8a75016a0c0453c85c514ee0a24950863d0c7e27c44fb89ef17ce27745d7861109ee140420688c7119a2534015839d1b0118462ec8d5d066517162d888050b890c0605a84bb056622442d8880501562a1c31a8a7710122cd447540b5903e29d4159889115021c3c4028a8501562a1c04d80b50c220c0453c4611856622442d88805015617164f2880911d50c061808a808977207c159889115021c3c4028a8501562a1c04d8621101629d405a864314f20c063498332816b29d453b93ad05124a8422189ef175e31bc2cf862b162e02d2159c5b1100a2a140558a870602057c04d84bb0c42202c53a82b31502146488e8741051217141fe83f7055a0e3463b885314f2010450945c58bb20d04858888310661e1c503881d182233e2159c7c1097618840558a87060216c44028a8502be013c159834106f2144c35085d910690ace3eb827105660fdc8e38139007213bc3228b850d4112ee2d88805150a057c02783010d3e1a6c2e285130a1a1764540837910161f5c13882b307ee471c404803914fa18bc1448d5c8157207c2d88805150a057c0278301000e21fc25d8a810e1e02ac92b869b0a260de440587b0815721fc180815f0ca619341d28a7707ee0d041bc851310da17643088833015629d225dc87f02be12ec2e2481f809e28f23ebc3fd049a0aca3d8cb8505651d0628c9335172e35d2390c86900711c66391844d0b4a2ca232fc65f1f691c2e4f88be71c3d0b3e16788328d0b1c6c17146418f3634dc204833a8c371f5c53145fb8e66451a2e5c153248a31fa2ddc41b068a48fa1f4c3e90b37081c10481bb253515e607e8df68abb15e46ab8dd08a6f17dc74e4015917e0052256c44d113910b6381878920150f6639985191b86194c2788b65055e1ebc01c815710aa42c434e439190f62d3c6e287af0b350a1e1578286865b005c184815f0d12453c09b813516b20aa401d42fd96ca1c2c3bc8bc2850f0c2493242858e4e310211dc437077505c63838814828b2de4142413f85c6326208fc1e1052903be17985ca81ab42b433e40cd95da162c5614097812e17ac2f488c8812f20cc417835b0ede232202cc2a90051010e20c855c805b16a488e4001819a2a1c5f3802d0392010c4948000805b025c5f3834d00b220cc49a82c525523a1c016811f0959010e04b8be7069a01644198943126a0ae418c81c9000203bc143832905da2a7c85f8807280500065f391b1069a20cc25c80430476250c15c88ab11ee000204bcbe70e3201648d8834d106612e4021823b12860ae45568393220e4ec40b680ef115633544d3874112b63c2c0a281c90bf5016604b80590086250c5f3834d236220cc06a813f220e05b40a281c90e82010c5f391b1069a20cc25c823b19aa033415c82c502e2256c77d8f0b0e4104fe0218be723620d3441984b90476016404b80d5115624fc470871901360edc49a82b9036e04fc17e82d712b614dca2e40d58e322eac5808943126a0d3441582b9058a0c6407485f501de0a1c574832905ce22440af838d2971025e1db8943126a2f9c1a682b910663dfc04b85f501de0a1c194838d103d025e5f391b1069a20cc25c80430476250c15c88ab11ee025c01681c900030e440a2800102da0c9c196839b01a905160218be7236208ec1a68833097223d204bc04317ce46c41a68833097208ec66a8f7f00b2250c15c82c50cd622440af811f027e10b44ad8e850c360e3488393b102da16ec7858f2a80b3010c5d58719128624d45f3834d0572025c5808a3300b246c4419839105e6416c7188055047612e445588c51e5623dc4838ba119ce064c4f7816d175e0cb482e80d4812f1a140a2802d03920f641c88be7069a20cc01681c9236212e4021823b128624d415c8a2b15aa0bcc7188055174222ac46289ef11ee241c673809687b31a1438c8145005a2f9c1a6883323621d440218181177616dc4f183d90d6a1b5c20c8641116a00b40e48be723620d3441984b9008608ec4a1893505722adc5138e3905e601545d08223115627bc48388f7012f2ebc0c9905d012d19062f78641145905165f3871910561a148d8834d1066010c3a881811d022ba40a290a1157e3e1c95846858e321a14541472b8ea22d92342c66b126a2f9c1a68833023e5254256c287085b0ae40218be7069a20cc8d884b9027e256c11d866b126a0b5c29b83911e55047e0218be7236208ec1a688330972250c49a82b9085a) (ReplayFast.packedGroup 6 0x3a49a691a72069052e02d800714f2147c53d85ef19de484a068c14b00f6295c08b805b000e29e428f8a7b0bde03443108e7f14fa1a8c83f8a7110be0ea413c8313067e280406589311e81084602d800714f229ec540946d05d1052e0618a7e822f295c03d80c300b63b1408b8b6d1b81045e02d800714f2147c53d85ef11f2281c5b68a71069a2ce203dc0c300b6001c53c8a7b01fa01ec04d87fb042229dc52b857f0a3e17bc0a58a071402282c4c48995126226d42a291bf1ef642f42df85c10cfa3f14113811711f241fc75d8150844f15fc5078f7b1d6609ca0a5c5ef197e15940a58aee8423084403d8a81286629ca108c7fb14ee486453d857f018603f402d800714f2147c2f78cbf06ae1cdc59e8a071402282c6a58989132a24c44da8141237e16fc2e091d904de1374121850920fe25f4478815082d7409c65f414b8afe147c2f7814b17762f9c4a389bd0a863f3410c85bf08063d320a5c57f0a3e17bc4c989b1029615144c48a071b9a3f344ac414b8afe17bc4d8867d132642f408b8a0f0872019402e895902960d7447e87e3042101ee52b8a210a5e161c06180fd00b6001c53c851f14f617bc0319017130a26245c48c6f1262281c53f85c1197e29cc43c816b0d76419c538883b1d6a1e1c3dd811314ee2d6c03d8045147a10e477c87fb14fa1c048c8416b8ff629f402d800714f2288453d90170bde26245038cbf14e60c2c43c851f018629fc351888111722a046e082af0f5e20ec1d18e270f75030e3fd87ff00b639c4061800714f2147c53d85ef0a5e0c548e640c38e3e16d441e805b04821c7c2da88750186089c187801702d621ac93887b305164b6a120c8790481089e07e8a7b00b61c7c2da88751502068c3ff85ef0ff653b42ad831281871fec3ff805b000e29ec2f7852f0e3e16d4236887501fa068c7388a81239a281c5058989132a26d406182271c2a0c3427594ec81871c7c2da846d10b6208437886f3089630940958135018629dc0298f4a8423147c2f790ab1a96281c5008a0b131224c44da85450a8616fc2e0862504de00fc2018115084a238c4ae88f1119a05443c782111ad909ce2bf8a0f1d624762121c7b10afe283c8ec80451d663ac20a8c03f01da034a040c0630081016e3fd8a7d010229fc53d8151010209cc3ff86a314f6054404082430f822a1c297805b14f2189c28f85ef147a48fc5108701266626145dd89890b1a1fe45d789b11b9a3d543158d1684e7090ca1987ff14fe29f42f78a57147a29cc3808272848720ac38240818e3e02043fd8a8701fa19d43fd824302a229ec29785ef0ffe50cc77d8a711aae0d141898315a42e281a121c7fb08da29ec07e86d9150e14bc2f787ff14ee29f418a857f0a3a355c53c846107a239c4189871314ae1cec503805d1ab63a9a0a8ca7b150e20ac29785ef0e6a1fec90c82c50f4e355c53c851f120e24fc2dd88a10b6a0c3c00b8e15113244c4189812f140200e45d78931024e4b1c83c900d1176090c0a8838a8b77241c53d8a870a5e1e9c6ab8a790c4e1fec2dd867594f617bc29786748b77241c53d8a870a5e1e9c6ab8a790c4e48641628735105617bc87682af111a50cc2be8d490f0e213c50a89890b7524fe53d8a870a5e1e9c6ab8a790c4e1fec2f7950b0625241e53d87fb0bde241c509892d97ce0c4a483c90714f62a1c29787a71aae29e43139484920f168c39a883c8f4f48643fd8a7b150e14bc53882ef14261e9c4838627002629e2483c5a3150e241c8768e64920f2a1c2368eda8f4f29ec90c90a1140e262429782ef1362264c16287350bde03f49d6923f0f4e29da39cc739109d22861628a7b2a1a29ca440c6a30eca26144c5898913c22d7c5038c03059220da27fc8a109fd21d643a87a911011cde297873714f123d61a88ec28643105419048e18c964792230c993132a2eec50a8d1f0a8a107c23048bf95be18ac59648b5877e3352452cc1d1bf50cee19d8ae690c301745a548358eaa2b9a3d7c86510c21ebc926403b874e00ea3ecc06f1d46031231bc07307b9041e6d1844d0cb2041a0a8c0171c9a03140a8809887bb0c241ee412f8896143c2434127824e04bc0634407880e18dc4f8479586ae0b747f980530d8a10643ca420d8f1211f4a8b8f29041a1f2a124c2050492081a0b5ce7d02d6023409680c68faf1bfc56446e1935626fa33bc71b0f521a1497344db89b63ff2320c7971659156e5038a0b131226543eb44b182aa4914060446f89ce33521e1cbc30fb10f067b58da3171e1c6c3d5846e827304e4919437b8ea62a9a19dc37b1599096e75180c0839f1c0c0e786ab0f2246b44278a15142634d44e786e109ba11f20e7c7030f220f041e18c53039e27444e989cf182228244ec8813105e1f2433984b0839f1c0c12d833b024a23444888b2d0f2211f4a8b855b140e282469a8c1113ba33dc40a87cb02e6073c0da455b906220bc07d822f09562d521e1c703142a284c50b8c1117ce273c4ee8813105e11f43e484ab0cee141a1e0c33b0e06096c3c8897d13061904466892d109e3bcc6c5855b072e284c0e78be7139e0a54418822f2a2d0cee381825b0d561e444288c731a6e305c19d8a151426285c25584dd1a6a30445f389cf13ba33dc40988312a2e1f2c3e48677045e0f040e783c28c831aac4b388cd024a18fc69b86410879)) (q (ReplayFast.packedGroup 6 0x1166443836d074643044318e450f7510c637186e70d5a10f220dc26718d502160428ea287af0d743b683d6882b14143a1440f8be61d845b443d18ec60d3c72443ab90fa0eac78b8e7e875721f489486108263084c09843a99f8226ba1c5cbf313e10e1620c90ee868b4e1c03286bf0f590c9e87283218b3e1b8218fce7122d50ad62c0905721be151c25a841f19aa229c15e8f2e82c314642ce8160850b146443d867684cb39c47024261964a27c44dd806b13ee272c4ee89cf0e063a843a991190e8e1f2c2198b9104c241ba0f6c8911c820f0a0f3c2af0509066e28c87250fc905de38391e30d561e945ca90af180104c63a4874b0d6212ac26f88c080b322245e1840f07ea057402c41218a262f0a015c767119a00aa08ac5ab02be005c3918637034209240144101855e2092076c0f706c100fe1a182b912ae255449b894305ae0c9c6468265024200fc0768c0481e30d0c15c82ed142a284c50d89371822250c45b8cd905ae20541938c8d079242941e381d501e2096408a803f181d031e2c085f705da154440b84b7200a27c202fc81713de2ffc4b5891e80270c2400780be800f2024403871500be2dfc1d583a7071a031c003817723262a0c53a8a57144229cc2a78a70800f201c003880102021d6c5428013044a0c82063c71500be2dfc1d59193074e04ac09a87b310b609fc3d4819b000e212c1c688070ff61c6400b93e506fa079c58681ed017e04c44008a57083607cc06384190dae0ad49f780db0dde120a0f9cac1157e334c54f41ed8ff6201c38c8b0d10960df41d5800700a6200452b841b103a23ec6308ac083cf201c38a93c70b6213b4060810f10021872098c18103ce4bbc21b81ed0262205c5678add157e4ad442a8a6b155a283c1a189951da504c64f78c6f02622b3c55f8855141d04c64f889350262186c66c838483db0d14546413193de31bc4f889350e42159c52f8cd91541031e5e3915c80bf202494992bf07560e9c09581350e2a1bc4223844b124606ec425880718520df40cd800700be1fec00b93e51002031c20c843108b2116c0f992c700a6003c0f6861d00521a6403b841b161a457440b8d2f18d22b02063c9230e2a1bc494992bf026a04ac1d388071852112c1d5805f10021fec9f28017232604c42238437063e014c1c5818103ce031c2be85b1075229ac52f8a5d0c36174a1d4c3ab000e2074686882287170eac8c986d714ae1d4440e89b715090c7e0dd805080bf0eac1d386f1086e066c003838d02020c7c3c98d9320aa381c1a28a5714e60d0c02f43458e422a443118a8e80bf464c9e2805f15050c7e1d383ab000e0e3418f81770b0629d454283218202464ca738a83278a205c4f88be7000242ac530431f82021d6c18f801315090c7e080858711be106c5428a83063b334c52b431596f249ba187c31104410c360cc871724750c2e09b86ce8407005c1018185037600e403784b0860f27e44da81171eaa31aa079cf0114f629dc1458a83000e29e449880fd115a28842ef85bf092203cc5a6880b14ad0bbe961865281e727c44a38be70bbe382439f80f285171ff44078a750026263a05eccbf187e0d5c0f7848f05ba1fd415d85c10b7e220c07684e1017908360c3809588fa025424a820c843f087c53f42739366281c50a8dcd0cf620bc4198fa309664aca121c90b1b8a1dda0e2c44d038909069af84688007000c7a6423f942a286c60888b7102e19e41e442279ce22cda108c6230c31075e28c85a91fce194c5b3869f055a055c3f5803883472b64526415195fa2b948d98e08829712442f185be825b0c2472a411793f226d44f78baf12e9042e1f987e107ed034637f916721460a72061cc01149902f665f8a011262214c1cb862b06ae22fc46888f31e0a17040a888fb057a034a05bc5f30a7d027e56f8ff5119901ee0058ea280b718d45d7893117fe22fc2e088f301a5004e3fd805b02ee2a1c297807b14e203442d99219017a02dc6e7809f002629e45399097047e28a204fc52f00b6034405e831f013e29e205ec72f0a3216cc20a921b01860064325864f017a3cfa068c07b14e2016c0bb8a8701a210543e3921881a3016c0bb807b14e22a1c90c87c700f6486402d852f01a20c7c53c882b02ee1ffca7390ab140e24dc4758a7105721c642d38a2081a3016c0bb87ff00f629c454380d1021629945348a5b0eca0c7491e410b8a5e016c0bb807b01a229c41778a130215034602d817700f61054183407b80b614bc4158d5700f6034402d817714f22a1c5408a7d0d721a4a085ca8703461572068cd570b5e16cc28c888b0ffe030c06886970d3e05845c293bd021604ac84640d18b5e16cc445872f105203443ff8d5702ee19a4722812d198e124c39440d18a3200d40b08e53248e39f2061c72f0a320c8490d89d509f2075a03dc52f1aae29e402d85af00f616cc28c888b0e5e238404f8cf1243600643279019017b02f401c84cd191d027e02d888b0b5e1cbc41482e7243216cc3e080b7039229cc2f2851f197e0d5c5038a0d131224dc45b8a7d1442356c031809f2532152486f8b47083e13fa03dc05b0b5e11ac02d8177105623aa02dc7ff0ff6030c53f8a7b00b6001c53c80c300f6295c08b80d110f229f428f85ef0a5e1a8c10887350b46052c15e85c915020ba44408b2b030248fc5a3830f002e) (ReplayFast.packedGroup 6 0x29d4280866b23ea2a043f1865d0356197c17385850abe146c01c808d004e131c00b82a30cce29f48c3870908ee204c06289f91c2626d48ec85ce8ccf19ac32f865d00720a8c0d580170a36131c2af808d23ea29d454082e70b0a1cb4285820704fa30944008a7510d6173454385db0c46353c333450b8cd647d4280865d0356005c32f82e70b0a0c343f187bb0a151f8e2c2855f0cd601fc99d80fd1e6a26544d991d90cf617642ea47bb802e10ac00980748a17005c186872d0aaa19ac8fa85010b5614746b480130052131c28580390f76054c5dd80bf1362384c3f0d1d90ba91eee33591f50072146c0a984c7017e014c70985450f63176c2ea47af93de2ebc4fb89dd13e2273c4dd852f0f1621446298621024a368c9ac86a50ea61b042cc8b7d22d23fac1318ef485e30b1417886928f4f18b422145dd8bba2c123c9c15f0b050bd6453898083a300bc35584e309be341c609874f201205cc1a38393036a0bd40e883c68f1f19142e8417f940e28540bf478d8f1a4c5a011c027004618723bbc62b071d1db643d88668ed311742ff80288eb7055c5bc45118a2213f43f2419b912e066a0f3c89103cd104e22e85ff162a224472887ef1de2104a3a5c8910c0a055c98d47438a22180c34e43ed8d620fb239fcb6b00711ce628c8d728d171c9c44882af02ae310434546b38f0e066a25fc3790a2e311a1f6c6b310c10c4601c83ed062212fa39bcbaf0e722782009c15900251bae39a85d0866f1c9c3df87e704fe09e419b45c7855601da2bdc20b20bd1526131883882ff158c5ca41638c1e058a042c57502fe021225fc645067d113e5d78bff0a91087624585cc82c7183401440b3910e20141b6821d20c20ce4307860d1c2203842e38029097e1bac15680390c8a0fd41fc844f02c602cc2bd4701910e0abc91087be88132cb44b886a516de338c00284091a0e304c380914a843b221c10e47358c860fa401c472f9e0a23120e2cc2503890dee1bd8aaa8dc321ec588408790e2021a2c6c86f17dd10fe2ac8abc85df2b442c685d31581021e1778864808b135c292843f12da23a404380450b8106ce21e896912da228c0d988d68cd3361467346598b02456c4094655876a00e2324c1ab148e1972259d24500710e9632e887f074a0a8c18ac2e7207a06aa101c51f204e42aa0d4cc250629065615c8d70830b1f2c25987ce81332a842d9857d03ba51fc2c488070a322894279801710161224217806f0c2600a40ad84d10d3204dc3db8099054a06a40c2406f89e6112c00b85190dea0aac1018251032a1fa403784b116f10a6e0ad85ff0d3105ee12c817a823f047c14d41038c5a040a1b4c6e106d1073e3aa81ce88b30eac22c45b78b6e19a230ec5b70c39039e2db80e68bab175453c45cd8b9a29e22e8c5d114f11916a298a78893b127453c460f8c1e29e206cc0d914f1171e2e38a7881bb037453c40e181c229e2304c60914f118363068a788c87196453c46058c9229e2301c64514f118063218a788bff181453c44998c0629e222ec60114f1114e2ff8a7887d3195453c422b893229e2006c00d08a611720bdc22b02f5023e182808e83b320ac0ec432d8b5a0cb21f2c3e507d11ca643d89388ccb1e2c41640718e4601c21b4c40527ed09c62ef827085db0d3c47a4107820e1992012c02506d104461768768820b04440824721aa3a16320a5c51f02950a7637f829c86ff22241bf40758e5a01d2036c72300d902c617f80b0830b1c8c0c2471fa796161a22cc39108b118de2d68636825f1c6c09743d990fa0f62232d0b108c914d638a853485fb222417e42318f5608c20d0c5a9034116ae39693e289530bfc25440e38e2a038a268c5ab09a10a7e013829e8e2f1674470471390fe2dea382c88f0a9d0a2614484948ddf24bc24a46718ce2159a373d1fd0ab907760ee85b28dc352842c646cf915e163235dc9e90a9d1ab658e855c8d273a142da467988561f322e7c5cf14f1175e2eb8a788cef32b434b46758e061b8a333cb030b1a110c57e428b902a205c37f86671bd907ce14581f28cbf0a2c9f2465d8516207a0a3c28b028d070614581c088cf0a2c2334225851608920ecc28b03b1184614593808b7f0a2ca4d43cf85160f3a2c1c28b0b0516ee145908e836f0a2c0db431785160c5a2dac28b14a116ce1458aac8b5f0a2c44d45a78516224a2d1c28b101916361458b068b0f0a2c567457f85162c322b3c28b157d15761458a6a8ab70a2c51a454f85162bca2a4c4a30c56233229fcae515fa177c9dc450985f23eaa27fd16b1c122a42275ccfb14fd117e399845e89c31ccc00b85b12299137614592cb150512561458a828927014c060448f8e0e33021e2ce71078911f617c8a3888db197432f922280c3163c2a1854500c240a2235cc831591116e22d825484e3189c91441f783ee09c2234d40b18250f16704883114c60d5c55241838306228a0a0c141072e0f2210bc91912de085c837874a86a70d5c1768cd3102e39242fa85f313de30443b18baf1c7e2d54251839508d1034637f86a305da4abc068818f057a21348b288a3080230e2045d0cd1e12022c1a9929886570e4c88f83c511e62d54115832a847f0e4c11f8c0d1ee5108e4af8b2c84df09bc211446988c218c4596446193e227bc5f38baf1186213a22dd1271cfd0956439912704a9))))) (q (q (q (ReplayFast.packedGroup 6 0xabc399820903025494287806d007629fa02cca7b002e12542be947f0b1629d40df87d8807712545428e71053900de39982af006e143c59080ba801f0a1c00b82af0e6608240bc87c1076e0cbc64b83fd0bf652f40a98b78800712540d5865d002e197c1738003055e1ccc143887d0076327c10491d31c5230940bc914702121dcca88400387be12540d5800b14f6197400b8a570cbe0b9c5408059150a177c001947f0b1620442c2871914ea29fc4038b7514fa0a8c3b2856505d21a8c5038a090302061c1638d3513ba07fc9098433035a14ac29688bd186d000e24a81ab001629ec1ef8059150a177c32f800f02b2054c540865d002e295c1738d5d14fa16ac396880700ea00a453a84a500061c0c53f80738aaa1952001c51f0bbe35741eb8afb102635ec01089f1000625945dd8947000210942a280050b85016624a81ab001e04f4540800b14f6200453e86ef00b237a2035c813189e54a44f889f7030e063c4a389cf13ba2e4404a405987be125432f858b0bb635044fc89b50cfa0844310811b04aa29fa007c495001629ec1ef800f00a601640358a750a3e162c2ed8545177627c46a088010ddd01ae401805987be12540058a7b001e2a0432e8a57150a177c02c852f100e29f437787651aba1594a3f8a071412280438c8b751b4a27744e9893114fe095c601806b041a4a9a02cca7b07be2a142ef8053092a2a0453a851f0b164b4a007c00b14f6125452b865d05ce3934707857d0b5a169403f8a7514ee03f42ed8949018a264c5428bbb17ce0b3c68c400b8cba005c24a865f05ce057c2d881330016032409c851300b2003c543887f062a0fdc154810d25820e22007c4950016143409981390cba005c32f85b1193a057c173884b001e01cc38c809114fe00e415181f680e7212c00784950266197432f82e70272002c28980590b62005c0af80c9193a01cc08a88eb0e5a19e410281990095045639186f680e7197400b85b105ce197c0af914f14ee12540998a810016144c64e807f019210dc2318249040a00a40398a7507761bbc381819914fe111c2e5400f8cba197c1738495026604e4005851300b2143400b85b1193a057c007803901220b4408a8457038d0b4632e80170cbe16c464e849500161434173815f026604e42898059001e00e404880c900a60b4439181bb090a172c20c8429085629d414493ad0dde43ba168c65d002e197c2d88c9d092a002c28682e702be04cc09c851300b2003c01c8091150203240298a7f11d61c0c40387cd14ea0a249d68384801f005c01981bd0372453c475830b1d45002e0d581330272197400b865f0b6232740af82e705a22a1c007800b00660a8c0de81b9229e0fec53f8ea31112521c185c4450cf1002e00b85b1193a057c00581371aea453a005c5b1002e057c064800b09ee1a7c0878889022a071c4758807234d04562d8815f002e1c640dd84470b96453a007c5b1002e057c0648c9d001e29fc39187190aaa09242438489229e093c3db830b022a043c265861d0ed10b460d5865f074a194c92b400f8b62005c0af80c903ee0aa412794870e5a13b42438205091200a40cc8411001d093e44486170d4107de10383fb0e5a2224a4341398b620b9c32e80170cbe057c0648c9d026a453c38c8a7f0272093c5c684870902002c543872d0c9635d4a438c250546222499481f6849f197432f82e70a26143401c924d05462a1c61281f7840e07fc396824f290e22240fb400b8b62005c27b84870902043c2ab872d001632a209cc65d002e16c4173865f02be327409a914f0e3229fc22284490ae23a8c01c8c25249a0a8c4d48a87040e0664231948711121a7a099c1ab0cba197c3248cb109e604e4143411b8d4606ac53b85a50cba005c52b82e71a82162c4f889f713f226ec5dd89cb136a01ac7bd813302361a0c28084d90a0a112c03282d10efe00848b287c512da107c21e8c38889715142a5851f08320f7c2408bc1150d046e6a089f9136a27bc5d789f7139627c45dd858b03560b9c09e811b0192014c2a285210a3e0f7c5438f5503662542099c58b0cfa04f406480530a8a147c22183e0818b12540d58a750cba0b9c28e80c50df6204c4f889ef13f22eec63789b50a8a3cd430c805300fe432a062c4950356197432f82e7018a009c15782870a1e1454819806d178605e4a5e8c96818b031420c8495035629d432e865f05ce04cc5408017090610dc5078b5b132a248402989b313f218644098d3b027a1bbc53f8e0f0896155418680e3096504ce44382af22421de460c8bc30259031624a81ab14ea197432f82e72422347c46786fb130a2eec21b8c6f13623cd430c867b00fe04f428080171c1e120c0628887055e22c489040c5892a06ac32e80170cbe0b9c54086ef0e061eec1868a7e817f03742ea402794ea19740d5866b0cbe14048fa8027006a054c28d84c7002e031409980bf13661f8205fc1ab0cd6197c01381530cba00d400b82e70a0247d428d84c7018a04dc05f8053026629d42c289890f623462062ca75035616142af80c500fe4cec2e791d91ac22522062ca7505ce02fc06280531c2626cc2e789891d29009e01384ef14ea140433591f515021f8c32e81ab0b0a005c06289b3182234ec409870914fa142c53f40c594ea0b9c8ec83df150e18b487e86810bb204f439e85ce804f) (q (ReplayFast.packedGroup 6 0x234446682b500ca017420e42598e12321a129c605007109467c187ce849f180424c85cc8497156455c8a5d0d4a092632f88151a2627c44fb89ef031e061c4e789dd175e07fe6298d810f1645a409281fe846f27c453e8217a2de29fa108d3c90f662e4a106c2bb245d07164378bef0f5230b442e81c48413061c78241f783ee2a9208fc63515422a34a2a8343072649842de811e840f081c5918705102d081e5348a330dda2d32073c64d01cd0816377881483ff15245be41f795da0e4c54840459f8a01120e3ce91160906fe1c6914506c906ce886884f0c4e2b1a0bdc17b21b906b650a8c110d2106865d8948482f7189c246417995220e7c6bb41599ee63d1a0a9cfc31519003e24e800e82732f7c8618ac6826f2bdca948afe81cf2ee42ba405181ce0142099cda5182223e436182c7102904b6092917c824f2a9c1bd86c08243368c98387b50cc1047e9fc83291519046e3a687490f42125a08ac5e50cb501c60a98070819316b431b87190e46005c0af80c90d11043644481090c2a04843fb410b9e0a3fe4453406d8f321902025c15f0b62012a01bc06d006a00da084c8892782212415486168193453c09b8135034200a419683e5200503166ba8330807700ec2fd40bb911212644244095909e092c33d4013855e3064443801280f7005c399918704a2082203ac7990529009e0af877d1112009c3c084c9049d01ce50a8a13142e36946088947139e27745ae8b451a8216645be87cb0f923ca420182331fd609640b6850312ba05ec10b404b802e393463f830d0096111c33c40718122169463f4059802e1cb48dc40278552094c9e04013870204b2007c6030b99002e3198631109a1f3c11b81e11bae047a001c4950356197432f82e7002e004c0138a7f0e46000c02c83e70b35000e24a81ab001619740138a7f0e3203f453b947f00260d040078a8114f6000c5438a5705e6197c1db86b5100e29d44008a85048a1f0c4418d4b07663e6c3cc8797023238ba013c013092a003c54081ab001629ec0018a870cbe1c0c3c8802714fa201c53a858b1a7636444f78baf298a06ac32e80170cbe0b9c2d2807300e204341ee40738122054c96381270c8604ea013c6d914f6125435a86a311d60db48c98de90f221c0c2c58d3b04da442422189f70a42147429184e30c66272c0d94013892a003c54081ab001629ec0018a870cba005c32f8013027a054c0ac80270e32169453f87030f2201c453e88eb0d4601cc20c807b14ea162c136843700ea120203dc49503561974013871914fe002c53d800f1502197c009815302b2000c543879100e2200c4754073801e000c24a81ab0cba009c38c800b14f62a0432f801302a6056453f8a870f2201c453e870300e501d60d585a5150214044018a750b1634ec4fc89b5189a15ca039d30d0b7e2d74a9486731a7901c638181ab0b4a197400b865f05ce1cb403a87cd239210dc01c8807054629d41038fbb1a75009e32f84950356004c0ac81530cba005c17380270b561cb403a802900e601c2013c4950356002c53b947f001e2a0453d8003150e29f48e09140802712540078a810356002c0018a87004e29fc3818791002651fca694013801e000c013809511d6004c24a81ab0cba005c32f82e70b4a31fc0648803234e01ea04ac027002612540d5865d002e197c173872d00ea13d403885a518fe47249874071892a003c5408003150e29fc0d5800b28fe03f422140278026003c00184950356002c53d865d002e197c17387230e3229dc02c85ab00ea0c344038029076a200401385a700e20fda02cc4950356002c32e871901fa29dca3f800f1502197c53e914113de31bc02c84370af215b42d685e080b312540d5865d0e321c8c007800b002e0b9c02c85ad229e00d46104059800612540d5800b0cba1c64a3f800f150229ec5438a7d228227bc63786ef14ee1c8c00b82e714ea4eb401380951ec9004e24a800f150206ac0058a7b00062a1c32e80170cbe0b9c31b8a750b16004c53e86ef228227bc63780590e461c6453b93ad0af2009c7b28437012b120c03f84190f06383a02cc003092a06ac0058a7b0cbe197431b8a750b16003c5408a8714fa45044f78baf13ee272c377801705ce29fc47583db0f222544307843729a616940648e130baa0e1c8fa8480802712540d5800b14f6197c32e863714ea162c0078a8100062a1c00b82e70e5a13d40098a7f01761c0c3c88b1f050627dc4ee87cf0a02016453b85a518fe41f42434059892a06ac0058a7b0cbe197431b8a750b16003c54080030f4e2a1a009c4950356197c32e863714ea003c540800b14f6000c543801705ce1c641868a77004e1f4c071807f0025003e24a81ab0016197400b8a570cbe0b9c1578733050e08240bc800f012a1dd436a815900b2042c09694bd0fbe41dc0364059892a06ac005865d001e201c52b82e70cbe02543b9875120f6281c4ca877502b229d43998287002e0abc104817900b204347268e0f0b4a01fc9d58a7701fa15a204ac8070b5600ec3998287002e0abc104817900b229ec4d087e9110e14042878515150a09140368029297a05641f9810d06d6393453885a501fa3e02007c65f0cba12540d5803b05ce002c3998287002e0abc104817900b229f48c3929b2a22003a01dc2870e660abc13e80bb0f5601b2007c00f002e) (ReplayFast.packedGroup 6 0x1941cb805b052a01b212ec801062a047ca3f8a8710060e0c2ec860f0c1a00a411488050cbe205c4f78baf070251fc32f881713f226d44f88bbb150e0ca436c806d11b60a5412e8dc921fa3e6c316841f056a33541f585d287070c5408f947f0b5e2a1c4018383100a212432f8377102e12944f78baf070251fc32f881713de2ebc1978a87065227c45dd806d11b60a5428e8f9b0c5a1d7c2278cd48707200c3a8880500d90e065718af11a0a2b22197ca871e8651c2194c6e72462186c7794315823e51fc5438803156e2af45598d05142a304440b830b900a197a17bcce90f723cc467542e3831a147c352881907de27c415d82bd13762eec3dc86c503f640a20b8c2f702e109ee2c0831484271ee466a41fb8a3e179c99b40e98ea2306436186c101d22d1a0f2ca8b14ba38741c980f126b5071e55c8a8b1566290c38690e883630cbc24c8c19108a037413b82130ba1047e24a8a87038e2014400811f1006079413d8a731d8a000c53e8a7514fe295c28f879b0dfe3bcc18588150c7218ec0d8903b13e223343af875d03f6019466a427b910a126430093a283cb071c89d811f90022a1c4018805023e000c13d82e3093227bc5d781c70a3222140f2862129090b8e4f78baf0d72521213dc32914e9079634b869d277e174208fc803100a000c0e3827b06ca464c0f282e3023e0cfc83a8e93068b1a9455c433f8e3e2b22171c71b0a32221424c823105c600e430293c70d3a0cc69de85d083cb09ec0e3871b100a000c28c888510060cc440b89ef023e2ebc24c8dd11cca1e1c3108e690fca17343bc81e486631c6c28c88850afa160c198801709e62de424484470fca1de421a411f93e227bc4a18baf023e399213dc1c70e36200c40280030a32221411882e300720cbc13d92e70f0e0cfc442857d0b0605545de86a1108e391213dc1c70a32221438d82e3046200e41978803100a000c13d878706620cfe40b864713dd0cc638d85190afa160c00b84f302aa12242238ca90d4109ee0e3888505c61f946c488451c7a09ea197c499065b038430285d08653205483a83158fae29fa08fc11f14ad096e00b825a861b167438a844d0db90c2e40a8ef313e227dc4f786390c763a6c4e58baf057633dc8b6914a85e7414c7c141db81e227c44298d77126a250c0ed42e9841a4a720e3c801038d0b46092841a859f18042b942c7879646541e442b589ae13642e942519e5e2efc8284185830a0942154c51d10a22c5c20d425d896e12e468f417582ea06d2124cbfb20e9084e3018038838f200c0e38249092a033e0678a8683a711340e940cf819e084c5538af11572500c5498a6505720d0c32f87c720b6305c517871915dd084e10986710dce17240a387090e322a5c5198d2704b9084e3358213153e3d0c555837b0cbe296c54486a51a26402c40a8ef32232061c26c89ef095e107c283931712f9084e53a8a810f1619ac1098a151822197c59142138ea60b1a0e9d4911aea3f6a067ca7d122a19ac0678a9f1e862aac1bd8a891ba228545098a171b4a30444e789dd19d20a74591859916fa1f243e584d50426083c28381d30705033e3358a7515020b143c5875304f228545098a171b4a30444e789dd19d20a748c4859916fa1f240e180ce84f31e2c6e84249950e12540e3880315021bbc3c58a751ba22854608936c838f2a1c124855f0cd6200c40282791d8a172436482cf092a0dec21f94990cbe071c40a89f113de2ebc4fb89cb13ba1d4c7798851056a267c577839703921b8c3d28c5911a2452c28f8e9b000a08320e3c4950b9220544f78baf13ee272c4f886c91d8a2bc457c82a9038e21444ef916d03921e941cb914a859f200c124880504f20c6454084950b92092c36485c91d8a0b3c5538aef14ca197c951900b1de6305c4f889f7113a24ec4e789dd1396246c3a481c320121b8a167c6c9059e2aa432f8a5b04c22c9428f8132859f19ac1678a1518222162167c6c9058f21444cf83970cbe402c88c8c1d08422d0a13cc3190cd609e40a38291092a0dec21f949928023a1c4f889f713de27745d782a9056b1e2c3a987571b02267c7c583970f9e30745a142a9926a26ec0a38af1149e1d7c352818d13be258c362902900ca1eb2148c1470c220a442d9854f0cca16d2148d4011d0e092c4f889f713de27745d789cf13761e2ca6f87cb09ca0a447c582a393be07fa13cc44d0b3a3f6c46987230c9e35d437485772922532c13c9099067d0a763528b448493200c402806d052a0924582875315ed0a569818acc8493201441588030cd601b4a4c865f087e0dec1248753092a41d44f78baf13ee27744f88935177616043ea87590eae43fc2cf899f123e2cb4466904f1e5e0194482897d05ba0aec28390070325092624a907513e22eec4f78baf126a14742c08af10ebe1d7463689ff0492413c1a280650d7a0b72124ccd50bfa18d43bb406d863201b424a413393e227dc4f789bb139e31b44ee8baf0f7207fa036ca8700da2b34564945514be1c24124406d950201b454f8aa703ba296c28e81e926861a9438482bb031e04cc4e889db142a07fa036ca8114fa1c24036824b0b02147495089f113ee27bc4e789dd175e0a1e3e5829104fb1c2462781e902de07fa036cec92462197c38492a113e226ec49a811113de2ebc5dd851d0f321e5c4ef89ab00da))) (q (q (ReplayFast.packedGroup 6 0x2a044028803150e29f400188170e1227c49d6930d14ae1a9475f813280b7200402d849480d72aec55e8ab90dfe10fc035409d977607ec04540878bb618942a1862326323f140888b8080b7021c40180d100b60f7c401880514ae021c04e81731bd2147c32f881713e23b144ad811f0292464a0b9ca750cbe29f45398a7b14fe29dc07e8c950dfe314404589f0813b021c40180d100b60f7c04e8de9100a295c0e2811f8cbe205c4f88bbb03f6205c4f88a7d0dde022a04ec6d9100a021c32f805b07be212c401837d14ea205c4f889ef13f22eec4a38c6f136a29cc53d809d14ed021e24a811f0afa021c02d887102e605e432692cd122e0f542b78bdb23d905e6093811e82e715f402d887110064a44144411f810e016c438811f0c9a4b3448b83d502e615bc1d691ed02562f720b9c05b023e021c762880514ae197c1ef88030292172440c89f113762eec53a851f02a707ec057c0af12b5047e0438ec5100a016c52b865f07be212c401837d023e0e448c9895b046d047e762865f0b9220644f889ef13762eec53a81fb13c202be2e48a7d057a4c340d78a7e810f016c438808702a6365408f8127015d047e32684a1122d02be02d811f02a620140578729050902be53e83df0a3e464c057411f80b6054c40291931096200c08f865706f9047e4018ab900b6201432f811f07de1ca4521415390e20844043414990de090a093c8030511047e55c8ea91579027631480458bb6150c2a28623263225248ec809d008904462f6853881a3044453a405b9002016c24a408b937605e43dc8bbb0d4a277c785895b057a40a42a382cd26c501b6352875f0115016e543805b01a2047c4018a75034229ec0e18a7c80b729cc53e8de900da034402d408b83161b0a02dc58b00b6049c0b989ef175e049c2af805b109e18ac25187a1100a231c5968a5711ce054c4fc89b511de27c449a808b1a55049e02d87c11006049c1858f4e824f162c4fc89b513e22eec4f78c6f175e1a94427862b094629dc3d093ad1eca256c74f80471b6e0524452868081a30344313806c81a3200c03686310c66049c76280d1153e2a9c554858b0f361bfc67d826d13e227dc4f789cf13962ebc61a93b704ce27f46358409064608547ad895a81a3049c0368803037e197c53a8a7d1e9e27ec45b89ef175e27dc4e589f1288229fc52b86ff01a106fe093806d0c6618c44018a752882162c0fe839514fe06fc53e8cfb041627c44fb89cf139610220feca7d1766070e2c584ea82e71154a7d4127824e01b4310805b023e20146f4865f1e9e27e4477845502e505e6674821282e72724a45415388aa2882093c11f01f90346351858b04da24d45dd89bb13be21448b689fd1eb603449d78e9f1d81016e24a880100b501b608f8a7a80b7016c08f880300da049a0a0ca9f0b162a92093c5c9186501b602d8ec50b92047c54386c9100627c44fb89ef1376273c4e58baf00da2a7c5528aab154e0dec55481270496162c76d8b7d06e24d0c44e8675063205cc116882680db047c543805b1502054c0a0855f0d9227bc5d78d770b9201b42c58d910b1627bc5d789f7139627744f88c530386128c4cf904d165a235c4b88f0912da05645778d47081607f46bd4159939e26ec0ac8b5c80db2a1c401880500d9054e36489ef175e35dc4fb89cb13ba27c44e789bb0b922b8c46d94a90386054a0a0c803023e2a1c02d8a810b9227bc5d789f713ba1b240a088511a0a05e414a83bd0f9505e636489ef175e35dc4fb89cb13ba27c44e789bb1d8a172477981c31a0a4d649bb82950cea054e8ce81fe828351fc4f78baf1aee27dc4ee89f1139e2b8c1e988db050d016e08f880300b6054c0a08a9f154a162c0bc821b150d05060a9811f1006050412c825d14f63d3c25692ca84bb2adc28484ad144d0966540805b150e27bc5d782788283054c02d811f28fe05040bcca15182211020a9c05b023e2a1c401815314ea05e4125caa51e862aac5538a890b160bac384881313e227bc4e78baf16fa41743b38851064608545968f5b03d105e654081790b1608940fb8ae30e3235620bcc803023e016c5408a7502a605e450a8c11102634b40a38709035b1c64517417980b62a0413c8a8682b341bc2cc4153a8fe054c5558aa704b20cba0a9d47f035a05065438179028234140a941418676056454b405b9002016a088c58b14f5035e5408d8d14f5016e02d8319023e2a1c40188050cbe01b408888db06f652647a7858b13de30445d781410bb23d4c9858af10eb2314c3ab899f0946413431388c716ae247c47b835500ca035c46541419006047c02d85af04962014088837b150e0c64036865f11b63d3c4fd88b713de2ebc608949910920d041bb8141094a4c2c578875918a6267c82686210c4e2d5c48f85d10be2019406588ca8497016c08f88030ea22014088c319150e0a4403681110e320892088c65f0632205c53e89ef175e27dc4ee89f1139e197c543824b02222aac9a18709031e0a8a088c9f1126a26ec12e81110e120a8e4f78baf13ee27744f889cf054509764fc88ef13e224d45dd81c915ce1c647b0424b950e1b9c44a8a6914b6298c9188d150e9241346c084a3038605b42a4406d957a19c4125405b90020c5412e851f023e2a1ca3f831910060e0c2ec88050cbe205c1948ba31ea634bc4f78139065e) (ReplayFast.packedGroup 6 0xf7c53d855f0022016c77d8a71011a02bc1188ef0815f016c1b680b30672037460c408d8006004c95b8a7d14ae29d440b89f117760234045d3af011502362908523102e27e44da89ef175e27dc4e589f113be251404588a3031a17c44b48a4d1eaa10f4683403b8022000c009805b017651fc08f8a7b0076116452b9193015e09542c687a9074e023426984f90de21bec40c89f1017e0d144ad40bf8bb627c44f78bbb12b631bca2a93191d4a29f2057d2b71d8a2c9a01dca8714f602eca3f803b063202ba05dc0d1002203645438a7b002203640098efb015f000c02d83b714ea189c40b89ef175e18ac5ef85db060d027628f818d0e1a1a940d782e2807751fc009805b076e3bec52c8a8d15160bc404e4013900201ac02d82fd0026201453b806b015e016c01d84592326004c24a947f0006149415788870e66310c64f8bc314fa02ec89382551e5a00e205dcec512b627c410b403b80762a1a057c3e1007701ac02d82fd007502a602d836d036202ea03fc60500fd027631a85db20ea09245d1862b060d00ee03588050076125402d82af110e004c40180a9244202bc565823100b60db404e8ef11c8e00e2057c06b092a201401d880314ea29fc38e800314f618b42e99075086e27bc68d86f0815351fc9d68a7d2326000c755403b80761b6424a801328fe212c035880314ea29f437f873301cd00ee36c8ec5092a004ca3f884b00d620144018003102e27c401d873300b60db415788870e02306442180bf01ba3284935403ba3264eb44ad4013900a2004401806b00b6221c0548013007502a603580d9150e01ac06c80af0152039460c877b00b6221c0798163021a125453e8a752326000c762828b13e226ec4ad852314ae03fc074410d80b6037491086ea81cb016c1578733110e310c5e185fb0f7e212444b827f01c903ce03587330152089405780d9092a03cc55b8ab91576387437f8d9081e702bc054806b01b209d4073c0030a3e3b1402d881913e226ec4ad8a7d23261c0407980e714c503ce15e80e881cf44dc53340d98756016a057c06b0e3a016c1578887089a310c5e180af16f21fb4a488b48815f328c7968c5c815301ac17e805a813b016c1b680879de20fe203fc05b02ae12642e881ed01b23062035c495100a0046400805b002201ac0f5807f10060a24043407f802201ac02d81eb10e62f245e6864d122e021c82c91ed0afa105a035c07f100601aa03fc01114ae01fc02d83df08b64c34178947f02462a044f889bb28fe11ac292809d0fe611c453e409d83d229f203fca8100b60044439880300fe01ac043857d01ce0432043c01100d63b142e4800314ae0f7c425881913e226ec5dd808706fa054c53a408793e2016c1ef8bc9074629d48c9925a80d703440088a7b0006172440a89f113763b145dd8a5707be01ac28f93af015d01fe40180030022016c52b83df10961b640f5845b28fe0df453d881713e227bc4fc8bbb18de26d403f87090ce2021c564407fa8fe205c4f88a7d013a29d2039d47f102e03cc4f74011950e2004008402786363602008ca8114fa004402d80ab0e1201cc0138003164627c449a8a7b100629d42c58a5714e23cc40454073950229f4008805b01561c2418c802700062c8c4f889ef139e2ebc039813314ea01fc52b4073964627c44dd89cf13ee27744f78baf1b1a1c241cf88db14c61ee45be829d02da07fa008ca7d150201cc0088e73004e2c8c4f889ef175e397c53d904d0c4e29c40548d8082b325dc0ac40739502068418c80111ce6051c013805b14fa29ec9868b230f161a944f88073139e06fa0e1c51f0bb615aa0dfcd810f160e342bd8b7c83432a0400881471dde27c44dd8a7d2716295a099c60902f102a67d6897102b10046402802710060894001881713e227bc4fc89cf175e23bc72f8a7b14fa295c310862714ea2a04054801101f902a672f86270006016c1db86c91d8a098453f407f93e226ec3a981328023000c1128723089a317403f8b510bae122c19280110b3202a451741338f720a8a093ca330b222b9a06bcbaf01ad009e5438801004d04468698692804f009c2e481110afa016c44486c9100620140018a81102a27dc4f789dd175e049c0af8ef3037e188430a869a824f511453a4027804e051c0888127100620140018a81026653040d04133800620544f78baf13ee27742be805b11120c641b6810914ea163c28f813302be06fe3c58c531b0218841c6869f07f214042534133945e04cc50f41af93c226e44998d32824f049c08840278222200c0868a81100a000c2be80272326042453a858f0a3e06b459189f10d1e256a0d0ca9314b20f3c5458709164614c4099410980b6222424c824f0c020b3c34b84bd1e6d009e086857d00b60c641b68a750b1e068428f8027145e287c38481331645009e02d80270211068602d824f059e02ec2618f36821b15f402d810d0b05012e184804a822320045438a7d022217244018a81102627c44f78baf139e06bc53a851f034104464028003102e27bc5d781111cbe18847ed41af950220144fa88051502000c40b870913de2ebc4fb89dd13e2273c18c81330e1248c4a4c8c4f0f9608cc13e41a1893205e2086c027021905260a486c282f3314c2cc8621043905ce52e851d14bd04ce3a9813282931d4435f8eb91091047e28f8e428223)) (q (ReplayFast.packedGroup 6 0x27e447789ef175e072401b801501fa2884429862b1f3a407a03dca7b005b2a0404e84530059010e53e801114ae010c0a38b03080e293a021c04307820272021c043003a295c36c809d0a5e01ec73880c9a8fe205c4f88be7106220bc07d8cfd13f226d44f78c6f175e26ec064870d148a292404c93d919aa259c07586c70fe21a9c8a140eb830e1adc1649530819351fc40b89f117ce20c441780fb19fa26ec0648a45031a42047e88dd48193205c4f88be7106220bc67e89f9136a27bc6378baf1376026478f86c114921fc49ec8c2f16822c5c135901e813303ec25a894f118a18b44b08fc504dd01ee008804328fe205c4f78c6f175e27c449a8efb14ae4e945689385109e18ac429807b0d4a1c8203dc3b70eba1e841b187f50665010e04e801d08a6058c008809d0cd6295c297814713da2c0a00eca7d150e02740778815102e1bec0968a8100f60274075866b019203bc40b857d102a1bec035807b0392295c04e852f01320d5c0f08b37140e369449b8043166e28045d78adf06ae281c49b8a0d116e24c450489d30d4a07a447e89250286468c00e8491029a2ddc3a680a30f461e848db90f1052e152484a40c981de205437d881700d601ec04e80c9025b041ca3f40c9902e15f440a86fb025a032441e82068193027418480c8825b0274738818914022ebc44882af09e22d94016878716f242c442881571b3d03be035807b14ae27c44f78be701de04e409683c482732aac1ab93f4825b02740758be70e3a33f45b08c6f175e39c459b882f154202642f48525221a430c09688b481df01ac52b89f117ce01ec077813923162b9a09cc0ef013a0f04157871d13de2ebc0d9947f0272213453d818f93f226d44f78baf13e22f9c70485df0ea20252077c9f117ce03bc377809d1ce2062641785d9005903be33589f1013a14bc1b740eb8e3a16a428c86f511a606c40e940bd8a4a18d4331407b8022295c04e807b15ea2bc457b8a4b01de063c9f68e49017a51fc22a86ba817b004457a8aa7166e281c6088a01175e2b7c50688b7126224dc578852f0cd603ac2928635203a01a405e85e909221e72034c01b03120a3477082dd079a0af40a688dd00d103ae89d8ac8817b004440a8aa715ea149431a81ed0bd602f42e081d501d60f320c7c01115e22bd40c786fb038a082c57141c580222bd44488163038a176430990b1105e0ab45008de1175e1e1c5bc910d19462e3c564418f80222bc457a8b690bb2177c0b18ae281df00447388af480f72a1c52b809d0a5e078403d81fb0df6051c38682110cd616a40fe8a4106ae2cdc7248a07140228346d2893718222ebc49888b715be084c47e89250086468c0a1801d029a03bc89d833e808708a40c790df0c263fcc02980430d8d084e0f48a40828724944cc8cd5234617ac0a180eb0b26149431a85c083d32b7c0f442119492082e70482d5140e1e1c0ffcc11102e3daca3f41fd9122058c0e285d90c2642c441782ad140237845d7878716f244346518b8f148907ee297881516d227c42ef836e80f700440f0807a83db2b7c66a81e9877e26441c741e19ce201aa0e2c8910e36058c28c8f950c2501be2d485190e3a005c03784f3091210bc014829b09a244c43db41bf871a38820d8cb8f01262de2016c02d0eb613c20d7c15d00fd06866af8765164627c45f3883101f627bc5d7870905a63f942b285e903420d8466a899f15be23320d0cb2313ee27744f889bb0e120a3c7c287d0830b16e43a6416b81f61b0c79282391e55058e38d85a9103651ec00c8b79025e3ecc6f041538a323dda0a4c267086104fe04089f0826727ac59140e581ca27c2091c39d005e07840c24115802223aa088c81713ee27744f88bbb13de14742cf82f3081a02ca03dc4050e4100de03d8036821b24b44f8410999260c4a07fc53d0a6605aa03dc2af061201ea079c89116ca1d4408a92130c0217649d140e99a0e33dc7658b9481cf11b4975803881cb2f9c02d40dd8c02167428c93a30d32174444893bc81b31a8c3d289ae818b14ec36040bf8a3a309c6919406817721ec3d4871b0b62146434287ed0fca194c12686768167205c4f78c6f175e2c5c02f40af94ee25ac2cf937b14e502a622a8288813b00442d1408d902e01044f840878c023f6a03fc36b010d01ae0088a8480b70044553822715e9004e070874b201a1da2008c801100a200c035849500b600444448013011a02a453880b300fe02ec04e8a4b0d2628ec0578a4281771bec95b8b790a3204fa057c6a5103227c44dd893513be0bdc75f409d811a02bc04e8a7c815f004c178921e813b004405990e313e21c340548a710932016c44480130d4a027452e8f8d057202ba059c49900b615f4084881b0b0502be4dd893502921b1204ec6a50e1a00440548a710932016c444921f057206345e58f190ea227c41e190e30a2e15f408487930d4102360098a3d14fa004402d808d02be2224009870d013a0db45b58a5705e229d4171857d05121c5c062409d8022016c046815f013a0b9c057409d94ae29d48c9809c815f0dfc40d408d802628f451080130222295c53e8a750e1a163c1714011900a004201dc0ab0449004624a8801100629d40088a7b14fa004c01d808b8e1a28f201dc00328fe004c52b881713e22eec0458ee7031a2512008c0d100760f7c54380130076) (ReplayFast.packedGroup 6 0x1a1a0ebc01112190756008890e83a7004418141c5802250ba0e0c01106e506d600884748367004412241b180223ba20d6c0110525063e0088bb4831b00443674189802250b20c3c0111e41058e00894c882b30044a6141438022525a09cc011279904ce008901a825b00445574127802229b2092c011146d04660088ac0820f004457e40ef80222baa075c011161503960088ad08193004430f40bb80221e12051c01114a502760088a9a812f073c57b406f814a028c978402d805a29f202dc627031d00b600e8a7f013a14bc01683df14ae1bfc40a89f100d62f9c7388e0906dd00b6035806f00b62a1c37f881513e21a8c4dd8be7013227bc5d789f7139602740168e3912f60362016c6ff0059016e02d8a6300de1bfc00e881513e22f9c03580970bea0c4a04bca6314de1bfc351881513e226ec5f3809913de2ebc4fb89cb01b218cc9ce8ef280b7007404e852f0cd6016c1ef8a5714fe1bfc07280ef102a27c44dd8be7126a01ac5b080c919fa2aac04b8b3712261dbc462810701762b342cb8795041203aa083c6ff031a16a43ca40ef81ca027400e805b14ae29fc37f866b0a5e21fc03580ef0c9a3ad45b18001020e2a5a077c01d14fe1bfc5b1806b00b6039404e801d14ae29fc1ef866b0a5e041c566852501dd041e37f80c881df004437f89bb0d464f4c3618a5717ce256c16493f481d72a043b28ad681cb007402d8a7f0dfe21ec072806b1ce203bc12180ea81df1bfc52b83df16c61a8c37f89bb17ce2e1c562895b0a4a338455040eba9ce280a072c05b013a007452b80e507b239c453f86ff01d6271c4f8916f0afa03bc3268573086e30e43c3876d25fa4932077ca77072203ac4f8916f0b120f7c2928a710d460ae41a688f9132e281c50e8b1b106d03ae4dd8ecc81cb016c1ec805b013a007452b80e513e202e2072c01114a621ec53f89bb1a861d440eb40c98d4620544f88be719fa26ec3b28d5f15ae300c4188f25030e03ec397894e81771bfc40a89f7139627c4351852518da256c10684391b8e09a40da409f8dfe20544f78baf13ee272c8cd89f1139a1a8c4dd8be7013227ec45b809f02320e5c69f8b53058d027e37f86a30f4a466c06c803106b624ac9f483f081331dc441882390d8501ee37f881513de2ebc4fb89cb13e201ec1a88ba680f72f9c7e086ff0d461e944e689af1d86436203ac51909e2347423f405b80d639c400e8ec50cd60274297806f0dfe2da440a89f113ee27bc4dd8be713962ebc5c38f25106208e44a780fb00b61bfc56d80d880df007453f405b86de29ba012c81513de2ebc04f8cd506b62e9a00ec011003a0f7c0128af500b62b8c2ef8a571ce20c4c5b48a071822205c5d0947f0d7606b422a84790c21016e008802515ea007452b809d1ce201bc02d89f10409016e5f381eb00b501be0088af507222a4c82180bb21d61c12012c01d14ae0f7c04e852f004a1c2459189f117ce01ac2b2836e80870ae45e74025803a0f7c0358043004a01bc5738e711c12281c6088817024e1c64a3f406f803a02743d4806f140e304440b86d128fd00965408011013a007403580750df6010c3d4839110f639c403d8a071822205c2be83d90a3202ec0a980250fda0aac3c2407b90620f64a7340758cd600b452b404380d600740218075028e1ea403781ff140d01d6021806b003a295c40a89f113762f9c0379383149d01be1ef8e71078a3824587936a80870074021814703d60a12021c66b00d6295c04e802d8a5e27b200fc7a910fa2ea200eca87003a295c04e801f005a010c03a87c10a5e01bc57187d516822b24391810680df357c591806f0be627c44f785f517ce2ebc7e6904d0042056203ac09d0a5e295c00e802d0cd629f4037c7090265010e021801d08f220543d7809c808700b400f801d14ae19ac0088479102a27c45f38fcd13761f0404e852f27a64fd4189835f129e4d0425a900b14221f52016c011003e007457a8b2313e227bc4dd89cf175e004457a87c106d21a542cc8c531b02098c26f81f9024a3da200fc01d003e00b40218e2315c5010e6af85df14f500de3b585e916d1007e00e8a57013a00b4297866b14fa1c2400f402d8022027400e8af5164627bc5d7801118a643843108b9e803f20544f88be71f9a2d844fb89dd13760b4c98e87651abe17a44648b55118a24ac4bf89610a0e37547f887d1031a01d200eca87003a295c04e802d006e01bc578801f07822b8c5538ac901ca325200fc01115ea4fb404e801f008501be5408037005a007452b809d00d601bc29783c128fe205c4f88be719fa27e44da89ef18de26ec73883131c922cdc1af8aa1154a02649ec86a514221b1c0758cd480df01ec00fc09d08a60cb45bc871d00de16a428c801f0c0600e40de82a50fd20704659951080f70274a73804380de16a428c8365003e1884132401f88a60cc434c401b80222abc54d93cd05720d0c0788d771ee6301c01f93fb16e60f2412f84e7124a0a5c00d801f214a3e24195403794fa00440168a57006e2c0c5278aab1ce2492201bc02d013a007452b86d90a5e00dc0358e710782032201bc66b14ae0274297806b1ce2022c40a8b6913e226ec5f38b3719fa20c45209081129d00b653e8043003a295c0358a81013a0f04016947f102e27c45f38cfd00f64f64a3f881713e22f9c738883106be)))) (q (q (q (ReplayFast.packedGroup 6 0x27c44f78bbb17ce273c5d78c6f0b3e24a42a98b1719aa008402f83bf12ca214413180bd146201967ee8b83084a1ac43a7400d8046002403f800d017a0844032858306320edc0ef86b5014a2eec4e7881713ee27bc10589cb175e05dc40b89ef175e077c06184e9148a3b9c31f863d10a2151c3558c6b1706098c3a740bd912232c40af881b0c0618143b4829f007100360f38727001a4b042ff8775082501fe543807f092902de40b89fb116e27bc5d789f117ce2eeca738e49040e29745338a5b14b2297c0b9856122da0e4c066407f80fe084400480230f82146439280b7017a049c096811901ca027409c90750686076a05ed4e7017a29745338a5b14b2297c0b983930b0241d469f8e4913de27ec5d788b70e6203368b380b2817b539c0118a71000225544f88a13102e15f42c181dd07263dcc6bb83c70c421e1c141829b25c502de3358023016e049c0838119038a02740c682b9030e1aac93088d9130a24cc4f789d31e62206438380a316ca1d443ba87490e8e17fc107881b036212ac2fe40b7804602945dd8be7040e29745338a5914be05cc83a85810ac227bc5d78c6f162e1cc41e8805e814b224428c89f11426205c2c18cb1103618842ff8769109e1dd43c389ac80ff01ac004859d0a32019430094e700fe299c52d8a5907263d7ca7581cd0bb21ef203fc06529ce00242af866b14e20d9403f8a7e812b1c1c51e407f8002284c4aa873114e62dcc84940658012008c019c8910c024e8c01985ff0ee901360008bc48067224430093a30e720ab43b4400d855e079c44892c1066e1dd40ae874300fd002624a8a7b001a02940118009042200cc06680ea8067189c0198127025a04647a7858b0566176c4f889ef13f2045c032805d128e2ebc4da8f411a1e3d5406988f3117d00ce31385df0066050440b804d19a627c44f9804114b900ce2ef947f102e27c404a8be725b232fc05e8a5e801300340528211040a02dc03580a50422081440b8033001a008c0048213027e17bc07f413f99a607cc0818aa0806700340528211040a00cc05bc0eb036a02dc5374033814a0034108806b040a205c4f880230e2204fc0bd80330427297452d83b914bd05ee4fc89b513de2ebc4f88be7040a320489887350072044c07085d10bb220bc4198f55047a084c0bd8a5c8427334c539413f97ce53a410985ef046d041611989f0819321a466a85e9105d02d62f2851f00b7205c09f8d2e801b29ec03583b7014a008c108800d03ee013640b89f1012a2eec56180b514dd003601180a500b604141088711040a205c4f88be7001a013456181b514de0df46978833105e1d84165823d07da256a026c205102e0edc019822714b900ce10288171926045c0268460801b32040068ef1062200cc32180c8840b15fc22a8224820b016ca5f40958bbe3044313811708c209ca02dc0a504222a1c01181f7102e27e44da89ef175e0abc1db871100b603bc53a85ef2082040c3a89131012a188453b80c999023bc401c80e10bae174408284c1019107de2bf8141895a0892077c8170412295a052c495042207dc05280eb15da03360da8a6f019a02de6698ab0814b07dc0528211028202dc5728a6301de2a94524835702e21c1c1f889f113ee27bc2fc8be713962ebc10d934e816f084405281f702823bec035858b016e29c20a0ca5d02322adc55d8a9f0282290c1ab81710e0e27bc1f88baf0cda30020fbc0a504221f041db81f715fe2b0c0758aed036a29bc52a80cd1e9e1c1c57d89f113ee2da41f88bbb1166272c11e8a19081e3a6c8f1886916aa3c2c65d8927053107de1db80a51df607dc5728a490e0e20544fb89ef13962ebc10b41f78422029477d81f7076e162c40b89f713de272c5d78215020e028c8da87070409085610880a51df607dc2c5881713de2ebc4fb89cb076e085453381771475085653f89f117762f9c2f7883314320edc365822c841727bc5d789f71396018c0bb8a1c83ef0edc0f2cabb03bf085452140a5814a125205ad017008102965438a7b0f82084410580a5016a050403580b7902e27e44da89ef175e27c45f385ef2082045c4198f55047a02dc0bdc9bf14b502de4f88be70bde20cc4f78baf13f226d47aa81171776273c18c909f14322aa49db86ab0f3637f405b414194ba046407fc353153d02960e4814115ca298c55b80ef03ee2a449f58aa5014a00040ef805d12aa27c4851889f01fe205a0a0c1c90282205c4f889ef17ce2ebc109817b047e08da0a0c58b028229c408c827103c908fe140801a846f04640008a8a84672eec2f2900f0081082e105821114ea29ec01187270b16205c035858b06320abc1db805b14ae08b64f88be70bde20cc2c589ef175e27e44da8f55022e2eec4e78a1914fe1aac3cd8b95016f3a6c05b8c6b0a4225bc1318ce28417082c53d42278206297a105c3b70422082c52e812714ce29647a785ef0b1641044f889ef182209cc1e8876117ce2ebc3188fd51d862e52105ca7100d63c5453a40b79c7202dc105421ba2da20fa10bcae502ee292210ac707102a27dc4f789cb175e05da109ca5b14c6049c52c94e7047e53a2108c8070045082e2a98cd4841327c4103c00114e108165ca8c0105a233da011c02d09290046008802283ff004430e41fd80220bba0fdc0110a7d07ce00881f282a300440a841e18022) (ReplayFast.packedGroup 6 0x299c52c8a5f14ba18d44b582490b0215442e98399073601be5cd84390845010e0178023100e034c01780090046201c3928519001e1764006866b008602dc53880490149010e40387251122015465886210b6e144427e875109e220bc5008baf1802214c06181b7152900be0118807001a00bc57f80eb14de2a744208ac3069a1aac101402f8012167401188070e4a003c0068043024e041c04e81190572147c017812d02720d0c03283c9078e416c09e8283024a017438380a309e6005c224844509da00e40ff810f04b606e40cc80da80bb147c15c88150b2a27c44f7805d1d7e1be45d786af1146447a017c8070232147c15c81071d3627c440a92d10e0e00bc09240438012008c403800f0bb200340218a6714b2297428f806f29ce296ca7483f129d6281c36d8e1a80df008c4038a5d0a3e29642ec86ab00de1c1c51d919301e501be40a8b6907e227dc4f7835113962ebc398883e8087157c01188070cd629c415c804d00020d346b188fb14260fc45038a011416250403b848d0c76012431c803d15762aa4a63820329d61d14021403d8002284c398803d11a1012604d858f00dd00f64bc88e5069a0ae401e85930092080c357810a80ef008c4038a7f069a0ae4383802f296629d2017c62f061228f2007c023100e003c03b8a6f005e296203bc0cd001e00240118807001a034c03b8583016e039409c82490231034e0758a9d15862b4c000816480ef16c404d8023100e1c9428c866b014a01dc04e40a5a9ce0292066c00f0012008c403800d103601545378a5f273a2cfc50f40558b060154075807f953a28e48338ac280ab160c08f80550572013408380e5024a04640c3863500c61aac613819511f2215c21d834b0692268c0a58ec280ab288c546935d167d003e0048023100e1464006859d00360154537812714b2297452d94e70bca0e4c914800f16e101be000895505722a7c513839300dd015654380230012006c2ce800d14e2015403bc2b9100e1464083812d027204641a1851f00ca0f2409e86990c422e62032c95712a6304447c8baf102a1b6c6bb405580120034011801b14e20ae440394e7000227c4509881500aa18847b9884f15522a7c36d820280ab006c2ce85190d3204f4000895506ca0f24539401b8b3a1464448911d0d2e05746ba8775054e1ce2006c00d0929003e31087bc801b008c00680090036019400780e10c0a00d40118519065a11742ff87690eea175c02a801901c6127a02ac711033e36f436b400f80ca003a01fc1bd2a09003e5bc80550e221464007876900ee0a8415582b1046206a2007c519001e0064071803e801f003c8988038801f4ab4301800f03761e3a032c06502aa038430280350a3216c429a869908ba127c2eb40658a3216c429a803f846200fa02ac05500270e84009405591221c445bc805502ba019202ac8910e222de402a80658eea1f943f385171629015644885ff06d61d0c39f403f8e2206a4188401b8046006c0758a6f153a00044f8806515a641d44038ac2803700340048023003629640438807005f297c52e858120ea27c44f78bbb17ce31bc5d7812707a2297c52e817312d6167c2b08b1700be3b0c786401b801a002401187c1005e019403f812d01ca027409c801b068603c47b98d7713560ae4603803f27f60f24273911f11fa03340928589102e27c449a84c51b6601540c140cd81ca19ac04d8807029a04640c6825080ff0194004800d005e008ca7380cd29ce008c4038583102e27c4000807e819b026c388866b0a32201c052c07f000225544f88a13102e07741c993fb079235dc3d18c070506037c3c39151260101fe5458a8d01a62a22032c009010e0032017c06b010e008c10880a50422021c01186b517762f9c4e78001046e24a49b78a8d0a9a154c2c09075004202cc4f78965005e1e8c5d78851109e098c3108cb100ca288a006c00d092900c65f389cf105e1d1c2ec821c801b2a1c52b807f063208440048023001a0334018810715522aec565835701a725ac2c09075006739244f889ef18221d8c5f3859f0ac6149a018c033025a046407281c5031a41d45cd86ab13ee27bc83289cb175e0aec15e916d135603a459780310e0e304c4898174806719ac3e080d301ea03e440b80bd0afa00cc2c140f986ae27c44fb89ef13f630445f389cf13962ebc45b8929166e32fc8b68b7309721e6c2a98c01107e088c434817f119222ac3838911123224ac48081d1029a468a07acaa103ba14744b590750d561e6c5cd89f113ee27bc8328be713962ebc63782bb057a24a42a982a919aa11ec60940d38cd61f0454f8ab301a6205c0b8857d0b06290c019c5190e4a00cc27980170c0613ec276829b0b8e00a2069c35713e227dc4f789fb17ce24d44e58baf116e2cdc65f855321ae45b44d584b900623cac49580f901ea0b5c8d182bb057a1c1c07440cd94fe01ac0118009042201fc53a80cd102a4b443838a210b3a1c9428c8601053628f4279801700b2112422284ed1b7a00a42eb819f01c2542432240cd8012084403f800d14ea157c18c866b13e22f9c49489fb116e27bc5d789f71396273ca428a7306ae2cdc8b68b732126316442684df09c61aac2a9886908d21d3a05ec81520ea1c1c52240338a321382006c07f0422002401186b5001a041c55d8033159614744b5858120ea)) (q (ReplayFast.packedGroup 6 0x201c20c92b301ee152c52e404994f60edc5438003007a205c024805b14ea040c53b405b8006201c0164049800600f440b89f117ce38e44fc89b513de2ebc016809b076e1cb400b85a5100e01c453a85ef19a2045c1ae804304323e5c75782570d0600e428086e480870004540403d805a162c800402580d6000c0778003005a201c06840239526261c548400180060002004cbe71faa417406c400180021252003c7a910f60a1428c80070d0a2c42000c06b0012000452b83df0422047c01185830079008e00083df00120844012400980d60004024887b0c9a0024011802f8a320584017812b252d008e000804910f6090c00494e70c9a295c1ef80232326084439293a319361764008815b03de060402140558bbe2ada024c06b0012295c108800c80871dd416d400d94e6324c0688cd2801312540358043000207ac021800d0002295c1ef82110092013453f811f14ea28840048a3c809b057c43e85190b62206c6588b0921621944329924d03e9012602183d90001010e035800d042200041ef8a57023e51fc01eca750bca016a006c3ab000100262f2848e80032a1c24a800906320844000800d00d629d401285e50b060c7424a8583023e012440b863513de2ebc6378bff162e430c3158c6a804b026c144808d14e900261088001001a00942c18009008600f2004c009131d010e2c19193023e205c02489f113de18d45f380430e6e45640354025801a0004108809b092a01ac144808d004a2972024c11f0b0e039452f8a29156617946984043846e297201ec0eb00fe29ba004ca710aba156c833856680030004004803d0c9e3f6a01ec145004500960268817004a2a2a000c0010929003e369884e80030004007800d00461ad4403811f007a29bc0938a6714b6297452f85e50c6a25ac12485810aa2174c1ca839700dd00f6403803d01d62ac45698049158500f6403811f0086041c09680e5031a046431a8249173607f401e8395072e10e436f88d1041a4192024c5810035010e403804320021794a558cd28087077405a8a9e804b01244f8401b8bca334a000c001001e00340048023100e006c533802500b9006e0358a570012008c4038001001e003402a83570036009453a85e50a3e0fc46988062804b193c021401b900e1c9428c801b004a29d200dc59d0c9e055404880170d32004400d40558c9e074c54f851f1a622894021c09117ad006e276938f018100065438a570046201c0078001001a006c02e805500d6008c4038a750bca147c0218d31102a018e3838a1c80bb041c55d8aa9146217942c78cd280ab072440386b500aa04b408c81251a5a147c2c780630d5627c44fb89ef1a6227845dd89cb175e178c15d82bd0a8e45b47fa8adf11c6452c2008c1280ab4004012c5e50a3e34c4510401b94fe01ac0118009001a003c00d809b100e000433580250086025440a40438bca0c644f889f713de2f9c4e58baf197e05dc5204025953e290c1ab870702e20fc44f889ef13f617a449a8baf116e45b456f80690049006e40381c909e610dc224803904ae29fc0358a750a3e29cc5028a0714021aac69a88f9175e304c15d8ff515be452a007ca87000200340048023001e049c5338043003501265dd80812151003e007806a807b363c83a400f8012008c4038001001a003c04e803d0087002404e80230d16224418c8043017a27c45f391590ea2066a021c807076e077a007c807001e006c01ecabb00862b2a00dc00f100e22441db831914ea179400d80bd13e227dc4f78be713962ebc8ac87510d6644340bb8a44803722440f38b65055e13c496087510eea1e1c0df8c72801f1c94448801b001e012400c862f007a4b041f193d08093006c2ce88070e4a1464448848709da11240ff8039054e06ba01ec8911962057c5b58d74801f006c2ce88071122079c15784f103fe057419a81ae80031254007800d0012008c02a803d15fe03ac5378a9d10822ac4a73800113e2205c0b8857d14aa201c56185bb01a617940aa8091002e124c47d403d807a049c5388055025a0d0c15c8139020e003c01a800d0012008c40381190a3e416c05b8065024a193c2ce83c707920554048805d0e0e028c00b83af0182384c09d403d94e20154006803d14b6008c4038a5d0bca3d7ca75403d94e201540078113001a00240008a13009a539c3358023100e012403b803d0abe18d47b981dc80ef000450982b929ce2aec55494c70bca080c6bb8745115100f60008a13009a0ae43988ff5118e26742c985e5215623ec503803d14150156007800d0012008c02a80eb14de2a744208001069a27c40758aff006a1464403809d15862b4c2f28581131a206451c87070b62117c52a4055801e00340048055024e299c52c821114ba01dc52f809d82ae224428c802e80ef147c2f2858112d641d41248b9b13e20bb45f14055801e00240068023013a201c052889102ae1464017872500aa176403b40559122055c28c802f1036015205bc0e50a320ae482d8249024a06dc2d8845f014502960268157112214640178288813b055c448809d04222a2c28c802f151a010e2c0810520e900be3278da0801f125400785d9001a002401185190e4a201c0178043024e01de04e82b901d6039431a818d0232041c02a85b10d5602fa021c00d0046201c017811f001e176435a804314de) (ReplayFast.packedGroup 6 0x1d946af8433172217ac66a88cd010629da024c0110b9200241ef8037102a27c44dd8be7152a2a4c90186a31abe20c42f58048809b0044540402f902a2fa49fa402380d6008c008800907be00bc112881713e22f9c01e883517ce0f7c70f8a80805f201c00480110b9220544f88a7b17ce0f7c2ef8312804701ac0088033004600bc00483df100e01343cf89f117ce29ec2ef94e0804700bc008800907be02e44f88be70066494c01185df15ce2a9415b8ae2805f0004008800907be013c40588090b9229c440a89f117ce494c2f2802e80af0004182887b0a321ccc2d884f3002e275c24484111a42194c5b38b3280230044035404d80120f7c5728abb20da07ea017ca9f048e2ada008c001101209d4004804d00ae39c400a801100b6193443d802e80b700241ef8583103227c45f3805a80232d8c00a8009009a015c73883df17ce004402dca7700b61964545401190f619349cb864d10f60f7c28c93a319360044656815501cd016e5b48059a2d6074a02bc0011ce200241ef805700b21bfc54a8aa915ca0d1c724858b10162aea02cc00115262b8c55383471c92162c4058ab880af39c440a8b6913e2177c5f38aa5063e2a42026ca7f009a4adc00483d9002a1bfc02b8ae3237a2ae2026ca7f002a002402c805b10320eac026858280b7002400a805900b60f7c4f889ef13762eec53e805d14e2288453a8a3d133600b202ec04d0011016e1ec800880b3000400a80091ce20f7c025803b1031012e02589f080af39c41ef804b97ce00f2024c003152602641b040439576163c518403381560002004c00900632024000402192b62ebc63786a90dfe272c1608b1701d100763008bd6801329f40358009003a2bfc54e8ab10dfe0d1c334401d94fe01ac0048a7106ca005437f8a75006229ca004ca7d001219ac00a802114fe002437f881513e22734019866b0dfe20544f889cd003900ce00189bb0d461bfc5f38099076e00545458e7116d2511c418401b800642ac07690a88013000400a803b14fa205c4f88be7002a4ba453f881713de2ebc4fb89cb13e22f9c4dd80150d461bfc04c80090035008657f8021158500c61a388151b0e27c44f789fb1a7e17dc5f38baf116e3f047b98d7716e611bc1e3401d80f639c400e402d8b1e147c2f290a90d52015c0304021953a39c435186ff102a27c44dd82c316d2179400ec6ff102a27c44dd86a317ce02644f78b6910624a9c1a8894f083e3354239878c803720544f88be702c625ca004c00914f500564058000801b27c45f3831e80070b14000c49514ae01ac001865f0002007402d800d003600545f98020802b00541d8401b801a016c001865f003600864f881668037003402d8289001a016c010800317ce197c7e6881713de30440578a74801b006c02d80030cbe00b4186800c804300741ab80030cbe000455e8acd0b8a41d40638032803712540358a7f14ae007400d8042803b000c539401b87164a8a00acabd0b8a006a005c6210061000e24a800b000607ac010400380d6000c52b8a870086008400a800b003a0124000866b100e12ec4f88be71f9a29dc51e828914ea1c3c57d8110802b295c543804b0092002c010801d0086072433583b7100e160c40b89f113de27e45f38baf11de3f3453a8059043224a447f8015029e02b4510404b8016007402580208093000c005801d061a0086010806a807b38248ac8ab68043000c005801d0042205c40381f68043002c00e800113e22f9c53d8807241629d2005c06b0006295c53f800b00861c0c59289f113ee2f9c4e58fcd004200dc5b088c5009229dc292803c80931e24021403d83c60ba2010c3df0092002c569803d14aa010c59289f117ce3f344fb89cb17761c0c01686b5100e2b0c49482190b0200844b287891f3e078c4308425039501260e78042807b0f7c021802d0016073c56981c9164a27c45f38fcd13ee272c49a8bbb0e061ad44038ac3043216043c481e30ac223244628909041a4194357886103260b62005ca7f001600f4031805d0632010c33583b7150e2c944f88be716c23f343818037164a27bc5d789f713ba0122031c3a31791017653f800b0c02010c59289f1039e0f7c00085dd27e61aac018404999aa252c02440599f9a08644948b54807b00f452b40498e061e4460b8ef30c76048a01ec04314fe082459240258c7e3c0a005c06b14f6010c01283df14ae002c02c8043004a0f7c2ef800b03563662012ca5714f62a1c00581ab076e009418c803d102e27c45f38e3900863f3453f8049182d0166518875502a1012640b89ef175e41344fb89cb13ba1c0c3c88443082a2d043198b5518d625a40a4400b80d629ec1db809b001601241ef865d0bbe010c0d1800b0cba0edc04d804907be177c02183751b2d012677d8a8714f6295c32e804314fe1e445a0865d00020dd43cf8791182e27c44fb89ef13f23bcc5f389dd13962ebc4da86330c6238e47e6841500b23e5c01082670091016631886330ce64614635404992da10c2005c06b14f6002c1ef800300920164385881680b3000c01e404980160f7c001802d01360004024808d200101262c588071579002e03583b7004a0c640008a87000600b40e480491ede1ab45318a6714d22d047798815007a305c52f89f113ee27bc5dd8be713ba2ebc20a800b0a0219bc02c882f19a2))) (q (q (ReplayFast.packedGroup 6 0x75417c81d6801b00044048015001a003c3778027051201ac0068a8114fa1d940e09044801f1c64007403b94860bec5134027804e001c01ac0331ce5007600e928b05f61d02013c001076e00340e480270cd6003c00a804f150e01ac53a8a711502119c0188a7d0d221d946ae870913ee27bc82285f90bee27745d7834f0ece38645aa87cb11da25fc3cb8506804f00044048001001a2a1c035801500761a444f889ef17ce273c5d78026801f00340188114801b001c007800d006a2c6426e80378e3a01bc0324035801e2a1c0068001000e2c6403584dd0e32202c40480fd1cca00dc509400f8002001c02a800f001a00d40358001006239c402d8b6509e20d041bc84cf0f0e2de4418874b18e2182a01ac0010062003c0558015000e29ec0358a750bde29f4a3f87c11ce20c4c5038a0b131226d45388a210d4a01647998a76801f00040038055001a44ec000800d150e0f0401d8001000e29d4226806b006229f41738021055e1c74007823100a204d40498129123a069462d878701620d0421395071ad22824245807c801f3174310844d0e3a39c401a80510c86003c3c38f6a80a32de433f40359ce200d43d5850f07d224743f4873b0266014c028407196f21bc2010c0010376080200ec0a305f60492006c001003a0d94543800d002a202414483ff14e229fc53b8a7d275a27c44fb89ef0d460082006c0011012001c038806b002a01dc03d83ff001a29c203dc00700e2005403b8aa9154e33ec4f78baf276d01de26e8b1900e700042798733011d01c60358015006203440e08a7f14fa06cc37f817c80d32a7c2c78a2480cf11f4558405f948229241dc8a42803b01ac0008007003a0152016c60304a500760008809055e00740168891000e0b9c0198a870e561464399805f002a160c1ff405f93e227bc5f38baf10620d0402f401d8002001c00e805480c7295417d8a3880bf1fb46c183f4803b0004016800705ce202400e8a87002a29d402ec5e5112213c45b28e710f0e003c6398621071a11949d1401d805a001c17380010c020174448801d013a4e8c5b2927d251e1da202ec001097e0402027c04f000100b6000802d14e22024000821f150e27c44fb89ef13962ebc53d8be71faa417453f8a7d236a0ea202cc7f505820afc24d8e9f0a86028420f82f501a901560558e72805b000400a803a800f001c035402580d220ba011c51d016500262f28054800f000440480070046002401283df002a01740a38671005a179402c8be924a501760038023038200ba016c0010e32119c0164025800e008c738805d002a01644f889ef17ce2ebc9298159004a018c02f405d8046001c033805d019e1bf454380d71401017602e8a8680cf39c40048087150e017453a8061a08229ea02ece7100460d940048da30c4207047024059902e20542e2867116461604564402583ba45ac03840238062000400480230156009423383df102e27c45f38877062500b61ef8e710cae0132012c009000e008c1ef8025028e07ac40a89f117ce2a0481c8e0914f500960008009004602ac0f58009024201ca011c001000e0024019801508ce205c4f88be7004600942f2880906250096561802d1515008e000801500662024000800908ce001c40b89ef13e22f9c0118a71004a2a1a011c0010012119c0438022804f0c4c9fa8a7103e2062401390848057051c5b44025975e29dc0128a8113ce00ac53a402d9fca2af2003c0090e3600b428c805d00b21ea443d80070d0a054c3f686530dc209341d6812b195a4c6a02cc0010012005402e806108ce205c4f8806710122f9c7388a7100b2270a033c00100ba002400a806108ce00b404388091ce201da030c0010012115402e8067002a20241b2807b00c2270c5038a01150e30445d790c3067d01ee738828900ef205c72489f117ce20bc02f82e080e3270454540678002005402e802d00121c6c033875100de119c0e08e4880df000428c85b110120c1400b8d210912133405d40678002005402e802d00122024738806508ce205c4f88be71386019c034c1d30bca0222033c00100ba002400a8467005a021c02f8a8680cb000428c871b0b620c1400b84f3263e04bc22380651f6212c2032cb791a5200e2031c1d30bca2b0c54587dd1565017e72480fb102e27c44f78baf139e2f9c031916b069e2a8454f80250a3a017c31587a30261018e5d78a8915162a341938a9280c3074c2f281c715850176016800903d600c40008009005a02ac00a8467102e27c45f389ef175e44ec1db8e71062639242ec80fb0682016c00c805d069e00a4089874b0bca17a466a8ac3077e182a014c71b16f22cc46f08133054e0ab40148039099a0ed202ec00315162a3451f8a9312d6019c0c5836080b70004278875b27a901360258816809313fc7048aa4806f2f9c37e402d802a00b401880090dfa281c6088205102d00b6000801500762024011c817002327c45f38108801301ac0008809002a004400483df0b92008c40a89f117ce494c2f281d315162ae415b8abc80470edc00885c9002a008c00483df0066013401b8049102a27c44fb89ef17762f9c6378fcf00ba016c5778a31005a2aea02dcbe71f9e016c2f28d5f14f9016e2c18ab900b6289a02ec5c9102a27c45f3887f07be167498683130bb2179416f8abb0a0210b202dc9cb13ba) (ReplayFast.packedGroup 6 0x2c6004043801e00241208aa7103227c44dd8be71d8a39c40078007063221b482280991e4a03ec03b4017801e0024120887707e221b411e80b913e227bc5d789f7139601a41ad80510086005c5898ac280870024021405180124bd2026c0091ce602e200bcadf01b1003e0048015001e0f7c00b8e710037137400d40259ce20c4c0128ae0802f001c1ef800900c2012404183a300f2000403d806500be39c46e58713044a009a007c015039200240268e711d8a005c3e08085001e007c02e8815005e2da4689835b06b227c44f785f700fa26ec5f3816f08e62782019c0090b060df40198af6802f3b14738804d002a072400484dd27ae2da44f889bb17762f9c4188a7d00a2005c07d84730a6e0264019cd150066442202ec1d51561014600b800900d2163c51c8a2f013e28c200bc009144e2a7c5618ab9002e2aea026c01500120edc53a804d0b06013e7628e71000e0c64409904513e226ec5f389cf062617e42fb802a801b204c4f88be70bca0034417404d9ce2005453a8049001201342f2882f140e304440982250b1e28e402e81d6809b04547628e71002a002453e8a7f009a20bc5038da51a6a30443608813083215f403a8224809b001c53a804900c200242ec85ef14f622440398601009e1d2c3ed815d0ba200e403c822b00fd00ae03b8099045e2bbc57b93992a2d003628f85e5000e0c64409817d1af627c411e84b7001900962f585e90d86026403e816f02da06144f0401f95e2025c577401785f2027a004c06b0062005c00486ee802f007c0128015002e196453a40038006290a012c7550055007e00480310dde0f7c012802b003e2a1c00b85812542147482289f113de2eec5f38baf18de167c8278219162e01340284017802e29da042cabb039e2b0a026c99f0c0d00ce0b7807c8057002454040258062022200bc031002d006e43b8b68802f006c3358033001200540468089002e051c58c802b102a17940e989f113ee2af455c8a4317ce27746d784db1ba5005e38c808d002a022400b88770055005e0468015011221dc00d808f0c9a168400b8085009a00242e4882f140e28244ee8d351502009453f8789186a37c46b2408f80120452046c01b0c023f6c00483df0229006e018801b00120224046882f140e3044015871928fe1a42015c03300122c64015408d802a324a044c0092619006e01880150036005400483df035a063c2f7858b03b1000e00181a08003417c000408397c20002040c467000101fe254800080fb000c9d0407ba40e000203bc00306c101ce9ea800080df000c46a406796760002032c2e5000101861b3800080bf0674000404d832e0002024c2ff000100961828000801300044048025000e0e44004403d90ee21b2004c06b0066001c01283df109639c402f87a900c251fc49e801500120df401e8049009a280437d8b1901fa24c40d385c101961a3464c406188aa017e000802507be202c00dce7114ea006c0244051806629ca020c0d100990096018806b004a010400a80331632017c22a88771ce22da44178051199d017e0198b19008b21dc738886c808301040128045150e00cc58c881713e22f9c00a805708aa0c4c0198b19102e27c44f78be7137619ac7388e4900be022c53e405f9ce2014c53e803314e6439402ccbaf064229da02bcb19102e27c45f3831300064adc58c881713e226ec4f78baf13ee272c5f38c11000e0c6453e8e711d8a29d47929045013217e41b08a7f00ab1e940bf4045804a00cc00a80a90089014602585812575012e521870d1571011658c92b7017227c44dd8be7062629f47388ec5018a29d2020c033004a005458c8a751ce2018201bc05f14890096012806a806b07a40644025804a014402080010e6614642d880170912106401b880b006a012c2f28f23177627c41ff40418002202c04d8045102627c40208a748037034400d405180a201aa029cab9068a05aa028c001004a202c18280170e6600dc2d8851909e6348424484110ed20e1c0278e670b99013e30085cc8097000401b880b006a01cc13d40458002202c0398288807f043440b4025950e00043998305002e3484019880b000e0c6400880d1003e006c38c803f263e088419e83412a0e281c50080fd132a2ebc53b8a7b10a618ac28e859f162e0ee4635401b80360c4c5038c1107fd0046000880b01a20044409401f8602000200dc1f10dfe050a006cbbb17ce006a003c007003e13740008809003e001c58c801f00d6072400683df008a1bbc5408a7d0eca012c33585b1002a00945038a091402369469a8c1113ba204c14487190c9a29d4042851f02d229c453f80030eca300c3518dab08660b0c20f878d14e6240c4be81910a0e36d2025c00100d600341ef880b0093034401340458002007c035800d07be015c738880b0092281c5008a0b1312265449889b500961b6438c800d07be047c035800901fa17040688a771d12047453d804514e9012e00f800d07be01ac7388049140e304406883fe806b2aec37f8ab8803f001c01a8031001a0f7c027806b002a29d42f28a7d003e2a04a228d5c803f00341ec8001009e29f400683df00d6005453a85e5044a3574540887d055e39c41898027140e1bec37f898914fe42a400f87a900a604cc71484a8804f012c409400d800e009c58c8007004e003426e400f80ce)) (q (ReplayFast.packedGroup 5 0xb42e8400d810e1764543818902f207c2001c03b15862ae40018abc800b002400580150102204c4f889cf17ce26ec4f781c90626001401285e506890016004800b002a020440989f117ce00049fa8313001e003473881c9139e26ec002866b00a62a1c00b8a72801f0004004800b002a020440989f1137627dc4ee8be7000e0c641db8a7527ea0c4c07d85f700ee08d411c91610faa3594578400d8392002400580150102204c4f88be7062621dc004800b002a020440989f117ce0c4c00093f51376273c04380048003002c00480011ce200540408813208a27c44f78be7175e0c4c07d800d0bd2074c2f2835903da2b0a006c01d1ce2002400580150102204c4f889bb17ce0c4c82280110cd6014c2fb80fb000e0c64000800d001e0d6466a82410032005c52a8af715a634041be83ef22c210640b7806f21f2011c11d401d8016021c008400d8012002c00a8081102627c45f383131ce241144dd89cf0392001433580530bee03ec043800d06b2005c57b86a50065005e7389045102627c45f3835900b227ba002c0fb1ce207840f891610d4a08e47928cd500fa25bc002816d0235003e520800f154d00365398001801600240038319076e0054040881313e226ec5f38e710626411407d8001002e00342f48ab9001e290a00bc009002a000400c800b0102204c4f88be706261764008874b00510006004800b010239c4822881313e22f9c18980fb000e01841db83190e3a012453a8021001a17dc03b82290d9a03843228b790de20c3c3798451184a0002007c06d00ed002e00583df001e002473980150089002e0078007063239c4762800b003e005c017886d017203ec4f889f713de26ec5f389cf13ba2ebc04c86c11e4a01dc66a896f003a1b2476d81e903f22dda00eca5515fe14a4582401780120074031400b9ce2003c004800b002a005c9af803c802f005c015800a802f00540058e71001e005c1db805d22b60132015cec51ce2001c18c8813208a27c44dd8be7139e0c4c2f485eb0055002e7628e71001e002400a8051009e0904021881910da41141ac89f713de27e407d89cb18de23bc00580551586295457f8a39026e0df456985f723c615045ce8b55014e2cb202ac04f001e39c400a805100ad002e0078e71002a0144004804f048220644f78baf13e226ec4368ec500163c9402f805503c1017e0078e710012013c120886d0bb2037202ac00f0012090440c89ef175e27dc4e58c111ce24114021835910da3b1453a80550285013e0078e71002a01441db804f00bb00240038319007607945614051801208942c180dd0bb239cc436400b9d8a39c45778af72732) (ReplayFast.packedGroup 4 0x12540358031001a002c0008009000e051c00183df161e0e44120800f1ce2177c020803f078251fa001c00d0002002c0048a871ce20054040804b000609048208e49102e00fc00789ef01f617940438baf14e6022c1ac8ac9000a008a001c00d0002005402580090016020473881470032001c7399041007e1794001800f80022b8c3868a48801b00c4006892f00010036018800b0012001c00683df161e0e4473884dd002a0102006c015001e003473880090016020426e94fb007e39244f889ef0bca074c2f5835917ce2ebc01a8ac2801b39c400780090016005404084dd29f600fc72489f113de17641a08be7001a29d4539835900b22a1a006c00b00021bec003844d001a0384038400f800e002c00a8a7500c2016c00785e50626280454381c314f5003e003800b046244c4778803901c2019a006c2770672302c2e8400b806209d4000c031000100161ca8f0c800301ac004800b00020f7c00a80811ce2009c0f5801a8007004c01440018016002400080150102204c4f88be7000a0c4c00685e500050036004800b002a020440989f117ce0c4c2ec800127ea0d0400289ef175e27dc4ee89cf1376001c006800f002e0c5c53e801100f24e7c0324017950e0cbc01b943903121e2ca66401184ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h53 h58 h59 h61 h64 h91 h100 h122
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u122 (R u121 Z2977 121) 122),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z999,Z3873,Z999,Z999⟩,(R u1 Z1644 1),Z2357⟩,⟨⟨Z478,Z3301,Z478,Z478⟩,⟨Z1158,(R (R Z4073 u27 27) u91 91),Z1158,Z1158⟩,(R u100 Z1847 100),(R Z2460 u64 64)⟩,⟨⟨(R u70 Z664 70),Z3472,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1413,Z4162,Z1413,Z1413⟩,Z2011,Z2651⟩,⟨⟨Z845,Z3691,Z845,Z845⟩,Z1523,Z2226,(R Z2802 u117 117)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u122 Z3091 122),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R (R Z1053 u69 69) u117 117),(R (R Z4017 u27 27) u91 91),(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,Z1710,Z2382⟩,⟨⟨Z539,Z3318,Z539,Z539⟩,⟨Z1193,Z4092,Z1193,Z1193⟩,(R (R Z1902 u69 69) u117 117),Z2487⟩,⟨⟨(R u7 Z701 7),Z3531,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1434,(R u57 Z2072 57),Z2682⟩,⟨⟨Z886,Z3735,Z886,Z886⟩,Z1563,Z2256,(R u53 Z2820 53)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3200,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1086 70),Z4035,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1770 u3 3) u36 36),Z2404⟩,⟨⟨Z575,Z3372,Z575,Z575⟩,⟨(R u57 Z1235 57),Z4121,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1940 70),(R Z2562 u58 58)⟩,⟨⟨Z749,Z3589,Z749,Z749⟩,Z1481,Z2135,(R u53 Z2707 53)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3782,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1598,(R Z2299 u61 61),Z2859⟩⟩,⟨⟨⟨Z434,(R (R Z3258 u123 123) u125 125),Z434,Z434⟩,⟨(R u7 Z1122 7),Z4054,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1830 100),Z2427⟩,⟨⟨Z622,Z3417,Z622,Z622⟩,⟨(R u122 Z1313 122),Z4139,(R u122 Z1313 122),(R u122 Z1313 122)⟩,(R u7 Z1974 7),(R Z2615 u59 59)⟩,⟨⟨(R Z786 u72 72),Z3635,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1502,Z2175,(R u53 Z2761 53)⟩,⟨⟨Z975,Z3833,Z975,Z975⟩,Z1623,Z2333,Z2900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u122 (R u121 Z2981 121) 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1003,Z3877,Z1003,Z1003⟩,(R u1 Z1653 1),Z2361⟩,⟨⟨(R Z496 u3 3),Z3306,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨Z1170,Z4077,Z1170,Z1170⟩,(R u100 Z1851 100),Z2465⟩,⟨⟨(R u70 Z673 70),Z3495,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1418,Z4166,Z1418,Z1418⟩,(R (R Z2034 u8 8) u36 36),Z2658⟩,⟨⟨Z856,Z3710,Z856,Z856⟩,Z1532,Z2233,(R u53 Z2807 53)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z3103 u123 123),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1057,Z4022,Z1057,Z1057⟩,(R u100 Z1721 100),Z2386⟩,⟨⟨Z551,Z3323,Z551,Z551⟩,⟨Z1200,Z4096,Z1200,Z1200⟩,(R u6 Z1912 6),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z717 71),Z3548,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1451 u61 61),(R u57 Z2080 57),(R u100 Z2687 100)⟩,⟨⟨(R Z896 u66 66),Z3749,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1575,(R u100 Z2260 100),Z2837⟩⟩,⟨⟨⟨Z391,(R Z3208 u125 125),Z391,Z391⟩,⟨(R u70 Z1095 70),Z4040,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1777 100),Z2412⟩,⟨⟨Z579,Z3378,Z579,Z579⟩,⟨Z1274,Z4125,Z1274,Z1274⟩,(R u70 Z1947 70),(R Z2567 u58 58)⟩,⟨⟨Z758,Z3602,Z758,Z758⟩,Z1486,(R Z2142 u58 58),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨Z951,Z3787,Z951,Z951⟩,(R Z1610 u64 64),Z2311,(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R Z443 u2 2),(R Z3262 u123 123),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u7 Z1129 7),Z4059,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1834 100),Z2434⟩,⟨⟨Z633,Z3430,Z633,Z633⟩,⟨Z1386,Z4144,Z1386,Z1386⟩,Z1979,(R Z2620 u59 59)⟩,⟨⟨Z792,Z3644,Z792,Z792⟩,Z1509,(R Z2193 u59 59),Z2766⟩,⟨⟨Z980,Z3840,Z980,Z980⟩,Z1628,Z2337,Z2908⟩⟩⟩,⟨⟨⟨⟨Z141,Z3072,Z141,Z141⟩,⟨Z1015,Z3881,Z1015,Z1015⟩,(R u65 Z1670 65),Z2366⟩,⟨⟨Z507,Z3310,Z507,Z507⟩,⟨Z1178,Z4082,Z1178,Z1178⟩,(R u53 Z1860 53),Z2476⟩,⟨⟨(R u70 Z679 70),Z3501,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1422 u91 91),Z2045,Z2674⟩,⟨⟨(R Z866 u2 2),Z3716,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1537,Z2242,Z2811⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u6 Z1067 6),Z4026,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1731 100),Z2390⟩,⟨⟨Z557,Z3333,Z557,Z557⟩,⟨(R Z1210 u72 72),Z4101,(R Z1210 u72 72),(R Z1210 u72 72)⟩,(R u6 Z1920 6),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R u71 Z726 71),Z3555,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1457,Z2119,Z2691⟩,⟨⟨Z905,Z3759,Z905,Z905⟩,(R Z1583 u91 91),(R u100 Z2267 100),Z2841⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1102 70),Z4045,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1784,Z2416⟩,⟨⟨Z599,Z3385,Z599,Z599⟩,⟨Z1283,Z4130,Z1283,Z1283⟩,Z1952,Z2583⟩,⟨⟨Z766,Z3613,Z766,Z766⟩,Z1491,(R u122 Z2157 122),Z2753⟩,⟨⟨Z958,Z3805,Z958,Z958⟩,Z1615,(R (R Z2325 u105 105) u125 125),(R Z2885 u64 64)⟩⟩,⟨⟨⟨Z459,Z3293,Z459,Z459⟩,⟨(R u71 Z1144 71),(R (R Z4063 u27 27) u91 91),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1838 100),Z2439⟩,⟨⟨(R u6 Z644 6),Z3441,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1390,Z4149,Z1390,Z1390⟩,(R u71 Z1994 71),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u1 Z802 1),Z3663,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1513,Z2214,Z2771⟩,⟨⟨Z984,Z3859,Z984,Z984⟩,Z1633,Z2342,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z3076 u58 58) u59 59),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1031,Z3885,Z1031,Z1031⟩,Z1693,Z2376⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3314,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨(R Z1187 u8 8),Z4087,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1880,Z2483⟩,⟨⟨(R u7 Z694 7),Z3517,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1428,(R u100 Z2054 100),Z2678⟩,⟨⟨Z875,Z3725,Z875,Z875⟩,Z1549,(R u100 Z2251 100),Z2815⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z3184 u58 58) u64 64),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u6 Z1074 6),Z4031,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1760,Z2396⟩,⟨⟨Z564,Z3341,Z564,Z564⟩,⟨(R u57 Z1223 57),Z4116,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1925 6),Z2547⟩,⟨⟨(R u71 Z732 71),Z3568,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1477 u89 89) u125 125),Z2126,(R u53 Z2701 53)⟩,⟨⟨Z925,Z3775,Z925,Z925⟩,Z1588,Z2281,(R Z2854 u117 117)⟩⟩,⟨⟨⟨Z427,Z3245,Z427,Z427⟩,⟨(R u7 Z1113 7),Z4049,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1826 100),Z2421⟩,⟨⟨Z610,Z3408,Z610,Z610⟩,⟨(R Z1293 u58 58),Z4134,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1967 7),Z2594⟩,⟨⟨Z777,Z3619,Z777,Z777⟩,Z1496,(R u122 Z2162 122),(R u53 Z2757 53)⟩,⟨⟨Z969,Z3827,Z969,Z969⟩,Z1619,Z2329,Z2893⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3297,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u71 Z1152 71),(R (R Z4068 u27 27) u91 91),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1843 100),Z2448⟩,⟨⟨(R u6 Z651 6),Z3454,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1394,Z4154,Z1394,Z1394⟩,(R u71 Z2002 71),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u65 Z821 65),Z3672,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1518,(R Z2221 u123 123),Z2793⟩,⟨⟨Z992,Z3863,Z992,Z992⟩,Z1637,Z2348,(R u122 (R u121 Z2973 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u122 (R u121 Z2978 121) 122),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1000,Z3874,Z1000,Z1000⟩,(R u1 Z1647 1),Z2358⟩,⟨⟨Z481,Z3303,Z481,Z481⟩,⟨Z1163,(R (R Z4074 u27 27) u91 91),Z1163,Z1163⟩,(R u100 Z1848 100),(R Z2461 u64 64)⟩,⟨⟨(R u70 Z667 70),Z3488,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1414,Z4163,Z1414,Z1414⟩,Z2019,Z2652⟩,⟨⟨Z847,Z3696,Z847,Z847⟩,Z1528,Z2227,(R Z2803 u117 117)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u122 Z3092 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z1054 u69 69) u117 117),Z4018,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,(R (R Z1715 u2 2) u36 36),Z2383⟩,⟨⟨Z540,Z3319,Z540,Z540⟩,⟨Z1194,Z4093,Z1194,Z1194⟩,(R (R Z1904 u69 69) u117 117),(R u57 Z2490 57)⟩,⟨⟨(R u7 Z703 7),Z3534,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1439,(R u57 Z2074 57),(R u100 Z2683 100)⟩,⟨⟨(R Z892 u66 66),Z3737,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1564,(R u100 Z2257 100),(R u53 Z2821 53)⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u122 Z3201 122),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1089 70),Z4037,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1773 100),Z2409⟩,⟨⟨Z576,Z3373,Z576,Z576⟩,⟨(R Z1237 u27 27),Z4122,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u70 Z1941 70),(R Z2563 u58 58)⟩,⟨⟨Z751,Z3591,Z751,Z751⟩,Z1482,(R Z2138 u58 58),(R u53 Z2712 53)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3783,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1599,(R Z2301 u61 61),Z2860⟩⟩,⟨⟨⟨Z437,(R (R Z3259 u123 123) u125 125),Z437,Z437⟩,⟨(R u7 Z1124 7),Z4055,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1831 100),Z2430⟩,⟨⟨Z625,Z3422,Z625,Z625⟩,⟨(R u122 Z1315 122),Z4140,(R u122 Z1315 122),(R u122 Z1315 122)⟩,(R u7 Z1976 7),(R Z2616 u59 59)⟩,⟨⟨(R Z787 u72 72),Z3639,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1505,Z2181,(R u53 Z2762 53)⟩,⟨⟨Z977,Z3835,Z977,Z977⟩,Z1624,Z2334,Z2903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u122 (R u121 Z2982 121) 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1004,Z3878,Z1004,Z1004⟩,(R u1 Z1655 1),Z2362⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3307,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨Z1172,Z4079,Z1172,Z1172⟩,Z1852,Z2468⟩,⟨⟨(R u70 Z674 70),Z3496,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1419,Z4167,Z1419,Z1419⟩,(R u100 Z2038 100),Z2660⟩,⟨⟨Z858,Z3712,Z858,Z858⟩,Z1533,Z2235,(R u53 Z2808 53)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3158,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u6 Z1060 6),Z4023,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1722 100),Z2387⟩,⟨⟨Z552,Z3327,Z552,Z552⟩,⟨Z1202,Z4098,Z1202,Z1202⟩,(R u6 Z1914 6),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u71 Z720 71),Z3550,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1452 u61 61),(R u57 Z2081 57),Z2688⟩,⟨⟨(R Z897 u66 66),Z3756,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1576,Z2262,Z2838⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3211,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1097 70),Z4041,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1778 100),Z2413⟩,⟨⟨Z580,Z3380,Z580,Z580⟩,⟨Z1275,Z4126,Z1275,Z1275⟩,(R u70 Z1949 70),(R u122 Z2578 122)⟩,⟨⟨(R Z760 u8 8),Z3606,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1487,(R Z2143 u58 58),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨Z952,Z3789,Z952,Z952⟩,(R Z1612 u64 64),Z2317,(R Z2881 u64 64)⟩⟩,⟨⟨⟨Z448,(R (R Z3263 u123 123) u125 125),Z448,Z448⟩,⟨(R u7 Z1130 7),Z4060,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1835 100),Z2435⟩,⟨⟨(R u6 Z635 6),Z3433,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1387,Z4145,Z1387,Z1387⟩,(R u71 Z1988 71),Z2626⟩,⟨⟨(R u1 Z795 1),Z3645,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1510,(R Z2194 u59 59),Z2767⟩,⟨⟨Z981,Z3841,Z981,Z981⟩,Z1629,Z2339,Z2909⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R Z3073 u58 58) u59 59) u64 64),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨(R u53 Z1019 53),Z3882,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R u65 Z1673 65),Z2368⟩,⟨⟨Z513,Z3311,Z513,Z513⟩,⟨Z1181,Z4083,Z1181,Z1181⟩,(R u53 Z1866 53),Z2477⟩,⟨⟨Z686,Z3505,Z686,Z686⟩,(R Z1423 u91 91),(R u100 Z2048 100),Z2675⟩,⟨⟨(R Z868 u2 2),Z3718,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1538,(R Z2245 u36 36),Z2812⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1069 6),Z4028,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1733 100),Z2392⟩,⟨⟨Z559,Z3335,Z559,Z559⟩,⟨(R Z1212 u72 72),Z4113,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R u6 Z1921 6),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R u71 Z727 71),Z3563,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1462,Z2121,(R u100 Z2692 100)⟩,⟨⟨Z911,Z3760,Z911,Z911⟩,(R Z1585 u91 91),Z2268,Z2849⟩⟩,⟨⟨⟨Z421,(R (R (R Z3234 u59 59) u61 61) u64 64),Z421,Z421⟩,⟨(R u70 Z1103 70),Z4046,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1786,Z2418⟩,⟨⟨(R Z601 u5 5),Z3386,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1286,Z4131,Z1286,Z1286⟩,Z1958,(R u122 Z2584 122)⟩,⟨⟨Z771,Z3614,Z771,Z771⟩,Z1492,(R u122 Z2159 122),(R u53 Z2754 53)⟩,⟨⟨Z962,Z3806,Z962,Z962⟩,Z1616,(R Z2326 u125 125),Z2886⟩⟩,⟨⟨⟨Z460,Z3294,Z460,Z460⟩,⟨(R u71 Z1146 71),(R (R Z4064 u27 27) u91 91),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1839 100),Z2440⟩,⟨⟨(R u6 Z647 6),Z3443,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1391,Z4150,Z1391,Z1391⟩,(R u71 Z1997 71),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u1 Z804 1),Z3665,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1514,(R (R Z2217 u105 105) u123 123),Z2790⟩,⟨⟨Z985,Z3860,Z985,Z985⟩,Z1634,Z2343,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R (R Z3078 u58 58) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1032,Z3886,Z1032,Z1032⟩,Z1698,Z2378⟩,⟨⟨Z527,Z3315,Z527,Z527⟩,⟨(R Z1189 u8 8),Z4088,(R Z1189 u8 8),(R Z1189 u8 8)⟩,Z1883,Z2484⟩,⟨⟨(R u7 Z695 7),Z3519,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1430,(R Z2061 u72 72),(R u100 Z2679 100)⟩,⟨⟨Z876,Z3727,Z876,Z876⟩,Z1550,Z2252,(R u53 Z2817 53)⟩⟩,⟨⟨⟨Z368,(R u122 Z3195 122),Z368,Z368⟩,⟨(R u6 Z1076 6),Z4032,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1763,Z2398⟩,⟨⟨Z566,Z3351,Z566,Z566⟩,⟨(R u57 Z1225 57),Z4117,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1926,Z2548⟩,⟨⟨Z735,Z3569,Z735,Z735⟩,(R Z1478 u125 125),Z2128,(R u53 Z2703 53)⟩,⟨⟨Z928,Z3776,Z928,Z928⟩,Z1590,Z2283,(R Z2855 u117 117)⟩⟩,⟨⟨⟨Z428,Z3246,Z428,Z428⟩,⟨(R u7 Z1116 7),Z4050,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1827 100),Z2422⟩,⟨⟨Z613,Z3412,Z613,Z613⟩,⟨(R Z1294 u58 58),Z4136,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1968 7),Z2595⟩,⟨⟨Z778,Z3620,Z778,Z778⟩,Z1497,(R u122 Z2163 122),(R u53 Z2758 53)⟩,⟨⟨Z972,Z3828,Z972,Z972⟩,Z1620,Z2330,Z2896⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3298,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1153 71),(R (R Z4069 u27 27) u91 91),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1844 100),(R Z2456 u64 64)⟩,⟨⟨(R u6 Z653 6),Z3456,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1395,Z4155,Z1395,Z1395⟩,(R u71 Z2003 71),Z2647⟩,⟨⟨(R u65 Z824 65),Z3686,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1519,(R (R Z2222 u105 105) u123 123),Z2794⟩,⟨⟨Z994,Z3864,Z994,Z994⟩,Z1638,Z2351,(R u122 (R u121 Z2974 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u122 (R u121 Z2979 121) 122),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1001,Z3875,Z1001,Z1001⟩,(R u1 Z1649 1),Z2359⟩,⟨⟨Z487,Z3304,Z487,Z487⟩,⟨Z1164,(R (R Z4075 u27 27) u91 91),Z1164,Z1164⟩,(R u100 Z1849 100),Z2463⟩,⟨⟨(R u70 Z668 70),Z3489,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1415,Z4164,Z1415,Z1415⟩,Z2025,Z2654⟩,⟨⟨Z849,Z3707,Z849,Z849⟩,Z1529,Z2229,(R Z2804 u117 117)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u122 Z3093 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z1055 u69 69) u117 117),Z4019,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,(R (R Z1716 u2 2) u36 36),Z2384⟩,⟨⟨Z549,Z3320,Z549,Z549⟩,⟨Z1196,Z4094,Z1196,Z1196⟩,Z1905,(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R u7 Z706 7),Z3545,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1440,(R u57 Z2076 57),(R u100 Z2685 100)⟩,⟨⟨(R Z894 u66 66),Z3739,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1569,(R u100 Z2258 100),Z2823⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u122 Z3202 122),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1091 70),Z4038,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1774 100),Z2410⟩,⟨⟨Z577,Z3375,Z577,Z577⟩,⟨Z1269,Z4123,Z1269,Z1269⟩,(R u70 Z1944 70),(R Z2565 u58 58)⟩,⟨⟨Z752,Z3593,Z752,Z752⟩,Z1483,(R Z2140 u58 58),(R u53 Z2713 53)⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3784,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1601,(R Z2302 u61 61),Z2862⟩⟩,⟨⟨⟨Z440,(R (R Z3260 u123 123) u125 125),Z440,Z440⟩,⟨(R u7 Z1126 7),Z4056,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1832 100),Z2432⟩,⟨⟨(R Z627 u69 69),Z3425,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1316 u89 89),Z4141,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u7 Z1977 7),(R Z2618 u59 59)⟩,⟨⟨(R Z789 u72 72),Z3641,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1506,Z2188,Z2764⟩,⟨⟨Z978,Z3837,Z978,Z978⟩,Z1626,Z2335,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u122 Z2998 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1009,Z3879,Z1009,Z1009⟩,(R u1 Z1656 1),Z2363⟩,⟨⟨Z501,Z3308,Z501,Z501⟩,⟨Z1174,Z4080,Z1174,Z1174⟩,Z1853,Z2470⟩,⟨⟨(R u70 Z676 70),Z3498,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1420,(R u100 Z2042 100),Z2662⟩,⟨⟨Z860,Z3713,Z860,Z860⟩,Z1534,Z2236,(R u53 Z2809 53)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3178,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1063 6),Z4024,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1725,Z2388⟩,⟨⟨Z553,Z3328,Z553,Z553⟩,⟨Z1204,Z4099,Z1204,Z1204⟩,(R u6 Z1915 6),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z721 71),Z3551,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1453 u61 61),(R u57 Z2083 57),(R u100 Z2689 100)⟩,⟨⟨Z898,Z3757,Z898,Z898⟩,(R Z1581 u91 91),(R u100 Z2264 100),Z2839⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3231,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1099 70),Z4042,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1780 100),Z2414⟩,⟨⟨Z590,Z3382,Z590,Z590⟩,⟨Z1277,Z4128,Z1277,Z1277⟩,(R u70 Z1950 70),(R u122 Z2581 122)⟩,⟨⟨(R Z761 u8 8),Z3610,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1488,Z2154,(R (R u53 Z2725 53) u61 61)⟩,⟨⟨Z953,Z3801,Z953,Z953⟩,(R Z1613 u64 64),(R (R Z2323 u105 105) u125 125),(R Z2883 u64 64)⟩⟩,⟨⟨⟨Z450,Z3291,Z450,Z450⟩,⟨(R u71 Z1139 71),Z4061,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1836 100),Z2436⟩,⟨⟨(R u6 Z638 6),Z3434,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1388,Z4146,Z1388,Z1388⟩,(R u71 Z1991 71),Z2627⟩,⟨⟨(R u1 Z798 1),Z3651,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1511,(R Z2195 u59 59),Z2768⟩,⟨⟨Z982,Z3854,Z982,Z982⟩,Z1630,Z2340,Z2910⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R Z3074 u58 58) u59 59) u64 64),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨(R u53 Z1022 53),Z3883,(R u53 Z1022 53),(R u53 Z1022 53)⟩,(R u65 Z1679 65),Z2369⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3312,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨(R Z1184 u8 8),Z4084,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R u53 Z1869 53),Z2481⟩,⟨⟨(R u7 Z688 7),Z3510,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1424 u91 91),(R u100 Z2049 100),(R u100 Z2676 100)⟩,⟨⟨Z872,Z3719,Z872,Z872⟩,Z1543,(R Z2248 u36 36),Z2813⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z3182 u61 61) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1071 6),Z4029,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1744 u66 66),Z2394⟩,⟨⟨Z560,Z3337,Z560,Z560⟩,⟨(R Z1213 u72 72),Z4114,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R u6 Z1923 6),Z2541⟩,⟨⟨(R u71 Z729 71),Z3564,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1468,Z2122,(R u100 Z2693 100)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3762,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R Z1586 u91 91),(R u100 Z2269 100),Z2850⟩⟩,⟨⟨⟨Z424,(R (R Z3236 u59 59) u64 64),Z424,Z424⟩,⟨Z1105,Z4047,Z1105,Z1105⟩,Z1789,Z2419⟩,⟨⟨(R Z602 u5 5),Z3388,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1291 u58 58),Z4132,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1962 7),Z2586⟩,⟨⟨Z772,Z3615,Z772,Z772⟩,Z1493,(R u122 Z2160 122),(R u53 Z2755 53)⟩,⟨⟨Z964,Z3823,Z964,Z964⟩,Z1617,(R (R Z2327 u105 105) u125 125),Z2890⟩⟩,⟨⟨⟨Z463,Z3295,Z463,Z463⟩,⟨(R u71 Z1148 71),(R (R Z4066 u27 27) u91 91),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1841 100),Z2444⟩,⟨⟨(R u6 Z648 6),Z3445,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1392,Z4151,Z1392,Z1392⟩,(R u71 Z1999 71),(R Z2643 u113 113)⟩,⟨⟨(R u1 Z806 1),Z3668,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1516,(R (R Z2219 u105 105) u123 123),Z2791⟩,⟨⟨Z986,Z3861,Z986,Z986⟩,Z1635,Z2345,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),(R u122 Z3089 122),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1035,Z4015,Z1035,Z1035⟩,Z1699,Z2380⟩,⟨⟨Z528,Z3316,Z528,Z528⟩,⟨Z1190,Z4089,Z1190,Z1190⟩,Z1889,Z2485⟩,⟨⟨(R u7 Z697 7),Z3524,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1431,(R u57 Z2067 57),Z2680⟩,⟨⟨Z882,Z3729,Z882,Z882⟩,(R Z1555 u27 27),(R u100 Z2254 100),(R u53 Z2818 53)⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u122 Z3196 122),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1077 6),(R (R Z4033 u27 27) u91 91),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1768 u3 3) u36 36),Z2399⟩,⟨⟨Z570,Z3352,Z570,Z570⟩,⟨(R u57 Z1226 57),Z4119,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1935 70),Z2554⟩,⟨⟨Z739,Z3570,Z739,Z739⟩,(R (R Z1479 u89 89) u125 125),Z2130,(R u53 Z2704 53)⟩,⟨⟨Z931,Z3778,Z931,Z931⟩,Z1592,Z2289,(R Z2856 u117 117)⟩⟩,⟨⟨⟨Z431,Z3247,Z431,Z431⟩,⟨(R u7 Z1118 7),Z4052,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1828 100),Z2424⟩,⟨⟨Z616,Z3413,Z616,Z616⟩,⟨(R Z1295 u58 58),Z4137,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1971 7),Z2600⟩,⟨⟨Z781,Z3632,Z781,Z781⟩,Z1499,(R Z2165 u105 105),(R u53 Z2759 53)⟩,⟨⟨Z973,Z3829,Z973,Z973⟩,Z1621,Z2331,Z2897⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3299,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u71 Z1155 71),(R (R Z4070 u27 27) u91 91),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1845 100),(R Z2458 u64 64)⟩,⟨⟨Z656,Z3469,Z656,Z656⟩,⟨(R Z1400 u27 27),Z4156,(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R u71 Z2004 71),Z2648⟩,⟨⟨(R u65 Z830 65),Z3689,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1520,Z2223,(R Z2800 u117 117)⟩,⟨⟨Z995,Z3866,Z995,Z995⟩,Z1639,Z2353,(R u122 (R u121 Z2975 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u122 (R u121 Z2980 121) 122),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1002,Z3876,Z1002,Z1002⟩,(R u1 Z1650 1),Z2360⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3305,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨Z1168,(R (R Z4076 u27 27) u91 91),Z1168,Z1168⟩,(R u100 Z1850 100),Z2464⟩,⟨⟨(R u70 Z670 70),Z3491,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1417,Z4165,Z1417,Z1417⟩,(R (R Z2033 u8 8) u36 36),Z2656⟩,⟨⟨Z854,Z3708,Z854,Z854⟩,Z1530,Z2230,Z2806⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3098,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z1056 u69 69) u117 117),Z4021,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,(R u100 Z1720 100),Z2385⟩,⟨⟨Z550,Z3321,Z550,Z550⟩,⟨Z1198,Z4095,Z1198,Z1198⟩,(R u6 Z1909 6),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z714 71),Z3546,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1450 u61 61),(R u57 Z2078 57),Z2686⟩,⟨⟨(R Z895 u66 66),Z3746,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1570,Z2259,Z2824⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u122 Z3203 122),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1093 70),Z4039,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1775 100),Z2411⟩,⟨⟨Z578,Z3376,Z578,Z578⟩,⟨Z1271,Z4124,Z1271,Z1271⟩,(R u70 Z1946 70),(R Z2566 u58 58)⟩,⟨⟨Z755,Z3596,Z755,Z755⟩,Z1485,(R Z2141 u58 58),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3786,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,(R Z1609 u64 64),Z2306,Z2865⟩⟩,⟨⟨⟨(R Z442 u2 2),(R Z3261 u125 125),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u7 Z1127 7),Z4057,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1833 100),Z2433⟩,⟨⟨(R Z630 u69 69),Z3427,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1375,Z4143,Z1375,Z1375⟩,(R u7 Z1978 7),(R Z2619 u59 59)⟩,⟨⟨(R Z791 u72 72),Z3642,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1508,(R Z2191 u59 59),Z2765⟩,⟨⟨Z979,Z3839,Z979,Z979⟩,Z1627,Z2336,Z2907⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3052,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u53 Z1013 53),Z3880,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u1 Z1659 1),Z2365⟩,⟨⟨Z504,Z3309,Z504,Z504⟩,⟨Z1176,Z4081,Z1176,Z1176⟩,(R u53 Z1858 53),Z2473⟩,⟨⟨(R u70 Z677 70),Z3500,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1421,(R u100 Z2043 100),Z2665⟩,⟨⟨Z863,Z3715,Z863,Z863⟩,Z1536,Z2239,(R u53 Z2810 53)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1065 6),Z4025,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1730 100),Z2389⟩,⟨⟨Z554,Z3331,Z554,Z554⟩,⟨Z1207,Z4100,Z1207,Z1207⟩,(R u6 Z1918 6),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z723 71),Z3553,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1454 u61 61),Z2117,(R u100 Z2690 100)⟩,⟨⟨Z902,Z3758,Z902,Z902⟩,(R Z1582 u91 91),(R u100 Z2266 100),Z2840⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1100 70),Z4044,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1783,Z2415⟩,⟨⟨Z596,Z3384,Z596,Z596⟩,⟨Z1281,Z4129,Z1281,Z1281⟩,(R u70 Z1951 70),(R u122 Z2582 122)⟩,⟨⟨(R Z763 u8 8),Z3611,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1490,(R u122 Z2155 122),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨Z956,Z3803,Z956,Z956⟩,Z1614,(R Z2324 u105 105),(R Z2884 u64 64)⟩⟩,⟨⟨⟨Z451,Z3292,Z451,Z451⟩,⟨(R u71 Z1142 71),Z4062,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1837 100),Z2437⟩,⟨⟨(R u6 Z642 6),Z3437,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1389,Z4147,Z1389,Z1389⟩,(R u71 Z1993 71),Z2639⟩,⟨⟨(R u1 Z800 1),Z3661,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1512,Z2201,Z2770⟩,⟨⟨Z983,Z3858,Z983,Z983⟩,Z1632,Z2341,Z2911⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),(R (R (R Z3075 u58 58) u59 59) u64 64),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R Z1025 u5 5),Z3884,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1687 u105 105) u113 113),Z2371⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3313,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨(R Z1186 u8 8),Z4086,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R Z1874 u5 5),Z2482⟩,⟨⟨(R u7 Z691 7),Z3512,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1426 u91 91),Z2051,Z2677⟩,⟨⟨Z873,Z3722,Z873,Z873⟩,Z1544,Z2250,Z2814⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z3183 u58 58) u61 61),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1073 6),Z4030,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1746,Z2395⟩,⟨⟨Z561,Z3339,Z561,Z561⟩,⟨(R Z1214 u72 72),Z4115,(R Z1214 u72 72),(R Z1214 u72 72)⟩,(R u6 Z1924 6),Z2545⟩,⟨⟨(R u71 Z730 71),Z3566,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1476 u89 89) u125 125),Z2124,Z2695⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3763,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1587,Z2276,(R Z2853 u117 117)⟩⟩,⟨⟨⟨Z425,(R (R Z3237 u59 59) u61 61),Z425,Z425⟩,⟨Z1110,(R (R Z4048 u27 27) u91 91),Z1110,Z1110⟩,(R Z1798 u67 67),Z2420⟩,⟨⟨(R Z606 u5 5),Z3390,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R Z1292 u58 58),Z4133,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1965 7),(R Z2590 u113 113)⟩,⟨⟨Z775,Z3616,Z775,Z775⟩,Z1494,Z2161,(R u53 Z2756 53)⟩,⟨⟨Z966,Z3826,Z966,Z966⟩,Z1618,(R (R Z2328 u105 105) u125 125),Z2892⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3296,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u71 Z1150 71),(R (R Z4067 u27 27) u91 91),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1842 100),Z2446⟩,⟨⟨(R u6 Z650 6),Z3446,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1393,Z4152,Z1393,Z1393⟩,(R u71 Z2000 71),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u1 Z811 1),Z3670,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1517,(R (R Z2220 u105 105) u123 123),Z2792⟩,⟨⟨Z990,Z3862,Z990,Z990⟩,Z1636,Z2346,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),(R u122 Z3090 122),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1041,Z4016,Z1041,Z1041⟩,Z1701,Z2381⟩,⟨⟨Z533,Z3317,Z533,Z533⟩,⟨Z1191,Z4091,Z1191,Z1191⟩,(R (R Z1901 u69 69) u117 117),Z2486⟩,⟨⟨(R u7 Z700 7),Z3525,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1433,(R u57 Z2070 57),(R u100 Z2681 100)⟩,⟨⟨Z884,Z3733,Z884,Z884⟩,Z1562,Z2255,(R u53 Z2819 53)⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u122 Z3197 122),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1079,Z4034,Z1079,Z1079⟩,(R (R Z1769 u3 3) u36 36),Z2401⟩,⟨⟨Z574,Z3353,Z574,Z574⟩,⟨(R u57 Z1234 57),Z4120,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1938 70),Z2560⟩,⟨⟨Z746,Z3585,Z746,Z746⟩,(R (R Z1480 u89 89) u125 125),Z2132,(R u53 Z2706 53)⟩,⟨⟨Z937,Z3780,Z937,Z937⟩,Z1593,(R Z2297 u61 61),(R Z2858 u117 117)⟩⟩,⟨⟨⟨Z433,Z3257,Z433,Z433⟩,⟨(R u7 Z1120 7),Z4053,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1829 100),Z2425⟩,⟨⟨Z619,Z3415,Z619,Z619⟩,⟨Z1312,Z4138,Z1312,Z1312⟩,(R u7 Z1973 7),Z2606⟩,⟨⟨Z784,Z3633,Z784,Z784⟩,Z1500,Z2170,(R u53 Z2760 53)⟩,⟨⟨Z974,Z3830,Z974,Z974⟩,Z1622,Z2332,Z2899⟩⟩,⟨⟨⟨Z474,Z3300,Z474,Z474⟩,⟨(R u71 Z1156 71),(R (R Z4071 u27 27) u91 91),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1846 100),(R Z2459 u64 64)⟩,⟨⟨(R u70 Z661 70),Z3470,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1412,Z4157,Z1412,Z1412⟩,Z2005,Z2649⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3690,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1522,Z2224,(R Z2801 u117 117)⟩,⟨⟨Z998,Z3868,Z998,Z998⟩,Z1640,Z2356,(R u122 (R u121 Z2976 121) 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
