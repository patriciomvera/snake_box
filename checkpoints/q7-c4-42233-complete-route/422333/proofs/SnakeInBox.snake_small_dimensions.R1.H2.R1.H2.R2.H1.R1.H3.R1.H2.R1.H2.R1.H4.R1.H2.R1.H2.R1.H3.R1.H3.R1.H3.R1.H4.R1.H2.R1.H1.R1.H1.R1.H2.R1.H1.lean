import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s1812694 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 1679437) (lf 62129856929895) (lf 126458065109076)) (node (lf 4228112411) (lf 48934106488855) (lf 2097368) (lf 4228112411)) (node (lf 12685025453) (lf 69825498701855) (lf 3482023) (lf 12685025453)) (node (lf 105015844126878) (lf 130857387475110) (lf 3285391) (lf 105015844126878))) (node (node (lf 1543675923) (lf 5436465223) (lf 140203907735759) (lf 128657491050586)) (node (lf 15100813469) (lf 1777877) (lf 114852675792889672658419772) (lf 15100813469)) (node (lf 12819226791) (lf 140202699579551) (lf 3277117) (lf 12819226791)) (node (lf 55531042054213) (lf 15638257865) (lf 3375485) (lf 55531042054213))) (node (node (lf 87970997764232) (lf 8781650092566125297862) (lf 111225898279995991999184976) (lf 138553901154406)) (node (lf 843815) (lf 53332555817045) (lf 115457138711701987074490430) (lf 843815)) (node (lf 319511) (lf 6778806339) (lf 3473749) (lf 319511)) (node (lf 12027664488512367419458) (lf 68727060930667) (lf 119859250413626) (lf 12027664488512367419458))) (node (node (lf 2214830107) (lf 1745091) (lf 974899) (lf 2214830107)) (node (lf 129204361715875) (lf 139103053766861) (lf 17249067249) (lf 129204361715875)) (node (lf 1423171021246398492) (lf 129757943210148) (lf 3440993) (lf 1423171021246398492)) (node (lf 128106595147973) (lf 139104127639757) (lf 1966192) (lf 128106595147973)))) (node (node (node (lf 13020446866) (lf 6241787981) (lf 62129856897071) (lf 139652204838996)) (node (lf 12819112095) (lf 12618104422856248573974) (lf 8389615723) (lf 12819112095)) (node (lf 15906349229) (lf 105784551419033653416149022) (lf 3195149) (lf 15906349229)) (node (lf 4765294659) (lf 7047274597) (lf 3441009) (lf 4765294659))) (node (node (lf 1237139) (lf 6375989319) (lf 131407411994799) (lf 126458870415456)) (node (lf 11476967587) (lf 1794139) (lf 114852675792886373586534460) (lf 11476967587)) (node (lf 7583703087) (lf 53332690051153) (lf 3211591) (lf 7583703087)) (node (lf 117111747322053) (lf 16175145161) (lf 3473789) (lf 117111747322053))) (node (node (lf 118757994430600) (lf 62127843418185) (lf 132507192074449) (lf 139653681234026)) (node (lf 11678310562) (lf 53332555767885) (lf 140203773386943) (lf 11678310562)) (node (lf 94905178124558541550665770) (lf 6913024035) (lf 3424599) (lf 94905178124558541550665770)) (node (lf 127007486173379) (lf 62129722662989) (lf 128655343566906) (lf 127007486173379))) (node (node (lf 6241361941) (lf 1761427) (lf 8389566565) (lf 6241361941)) (node (lf 1053937981860438178) (lf 139103053717709) (lf 141304224686305) (lf 1053937981860438178)) (node (lf 139100906021037) (lf 61029942616135) (lf 3391845) (lf 139100906021037)) (node (lf 128106595131529) (lf 132507057823917) (lf 117661166649416) (lf 128106595131529)))) (node (node (node (lf 1679517) (lf 14832738507) (lf 110620845065368920025317422) (lf 126458199326806)) (node (lf 12819095703) (lf 48934106603593) (lf 8523833435) (lf 12819095703)) (node (lf 4228259887) (lf 123710025195679) (lf 3162383) (lf 4228259887)) (node (lf 13624713411) (lf 62129454227529) (lf 3391859) (lf 13624713411))) (node (node (lf 1286293) (lf 14966989007) (lf 140203773452463) (lf 139653010145376)) (node (lf 6778298403) (lf 14832853195) (lf 140754468831420) (lf 6778298403)) (node (lf 483379) (lf 106390194929469984315408416) (lf 3424585) (lf 483379)) (node (lf 1026937276696404162) (lf 131407546245323) (lf 3408255) (lf 1026937276696404162))) (node (node (lf 10404224882845128286226) (lf 132506252353743) (lf 8892402629997261095088) (lf 10404224882845128286226)) (node (lf 319525) (lf 68725987057693) (lf 140203706269886) (lf 319525)) (node (lf 104466222637226) (lf 107598678076773038304280612) (lf 3391835) (lf 104466222637226)) (node (lf 1035945575462789314) (lf 68726792429645) (lf 1638472) (lf 1035945575462789314))) (node (node (lf 14832345243) (lf 1744981) (lf 8523800663) (lf 14832345243)) (node (lf 4094009381) (lf 1826911) (lf 3187075) (lf 4094009381)) (node (lf 1135011022429847708) (lf 108203214755541699262988326) (lf 3408231) (lf 1135011022429847708)) (node (lf 120410416455883) (lf 139104127590573) (lf 128656283091016) (lf 120410416455883)))) (node (node (node (lf 1433759) (lf 14832738501) (lf 132507192090799) (lf 139652339056726)) (node (lf 1318945) (lf 14564384969) (lf 8255135803) (lf 1318945)) (node (lf 12819243183) (lf 122610245099679) (lf 3195163) (lf 12819243183)) (node (lf 1613893) (lf 132506789404901) (lf 3252619) (lf 1613893))) (node (node (lf 5838659603) (lf 16040714443) (lf 9372026984762365821102) (lf 138553766936676)) (node (lf 15369281699) (lf 14967070875) (lf 70927023726687) (lf 15369281699)) (node (lf 1540260) (lf 9445746397716005126304) (lf 3211601) (lf 1540260)) (node (lf 47834058006599) (lf 129758144315562) (lf 1523770) (lf 47834058006599))) (node (node (lf 120409073901723) (lf 1080978823360118984) (lf 1007733) (lf 120409073901723)) (node (lf 102815948431523) (lf 123709890977997) (lf 70927023743073) (lf 102815948431523)) (node (lf 104466155389082) (lf 130307766132933) (lf 3318163) (lf 104466155389082)) (node (lf 57729796874309) (lf 132507057873069) (lf 1835104) (lf 57729796874309))) (node (node (lf 12684861589) (lf 12544308438262509764628) (lf 974935) (lf 12684861589)) (node (lf 11611234469) (lf 53332690001999) (lf 3326211) (lf 11611234469)) (node (lf 69823216705567) (lf 130857454854342) (lf 3359083) (lf 69823216705567)) (node (lf 129207314800843) (lf 9298240007368015970476) (lf 117661971955796) (lf 129207314800843))))) (node (node (node (node (lf 1335443) (lf 5167996997) (lf 69826572574827) (lf 128657088397396)) (node (lf 6375858207) (lf 12618104422856315822150) (lf 1900760) (lf 6375858207)) (node (lf 15906250925) (lf 69825364451415) (lf 3514795) (lf 15906250925)) (node (lf 139650796044462) (lf 1908841) (lf 3309935) (lf 139650796044462))) (node (node (lf 1812111379) (lf 6376005711) (lf 140203907735727) (lf 138553095848026)) (node (lf 123156108132508) (lf 15101272265) (lf 114852675792889672658288700) (lf 123156108132508)) (node (lf 16040452263) (lf 8265145767599913156766) (lf 3350935) (lf 16040452263)) (node (lf 55531042086981) (lf 16175145189) (lf 3391869) (lf 55531042086981))) (node (node (lf 118757994446996) (lf 1712209) (lf 111225898279995991999184944) (lf 139653412798566)) (node (lf 6912532515) (lf 68725987057755) (lf 115457101795695841518534718) (lf 6912532515)) (node (lf 11437512784544167936022) (lf 6778806307) (lf 3490133) (lf 11437512784544167936022)) (node (lf 127007083520195) (lf 68726792478821) (lf 123157785346106) (lf 127007083520195))) (node (node (lf 1946378261) (lf 1745043) (lf 1007715) (lf 1946378261)) (node (lf 129205167055019) (lf 139103053766813) (lf 17249067233) (lf 129205167055019)) (node (lf 12685107373) (lf 127558718357668) (lf 3490145) (lf 12685107373)) (node (lf 119311039013063) (lf 139104127639725) (lf 2064508) (lf 119311039013063)))) (node (node (node (lf 1638537) (lf 6241755205) (lf 69826572574799) (lf 119861129461846)) (node (lf 10671579287) (lf 999917878962077846) (lf 8389615707) (lf 10671579287)) (node (lf 8707709976289488486564) (lf 123710025195735) (lf 3244301) (lf 8707709976289488486564)) (node (lf 5033730115) (lf 62129454243913) (lf 3457393) (lf 5033730115))) (node (node (lf 1220629) (lf 7449862223) (lf 140203773485263) (lf 128657893703776)) (node (lf 11476983971) (lf 12765696389844770185290) (lf 141304224653533) (lf 11476983971)) (node (lf 132503030849709) (lf 106390194929471084095537232) (lf 3342663) (lf 132503030849709)) (node (lf 125907840344261) (lf 1080992019110461640) (lf 3506557) (lf 125907840344261))) (node (node (lf 1269787) (lf 62128917192777) (lf 132507057856721) (lf 138554572243056)) (node (lf 15436406946) (lf 68725987057749) (lf 140754603065566) (lf 15436406946)) (node (lf 105016045559963) (lf 1876069) (lf 3473751) (lf 105016045559963)) (node (lf 127008023044291) (lf 62129722662957) (lf 131953878499386) (lf 127008023044291))) (node (node (lf 6241624093) (lf 1794243) (lf 8389566549) (lf 6241624093)) (node (lf 1417261) (lf 139103053717661) (lf 17248952545) (lf 1417261)) (node (lf 139100906021021) (lf 56631493189671) (lf 3424613) (lf 139100906021021)) (node (lf 8560262142083443769540) (lf 139104396091597) (lf 123158724870216) (lf 8560262142083443769540)))) (node (node (node (lf 1679533) (lf 15906480331) (lf 132507192090855) (lf 128657222615126)) (node (lf 14966579351) (lf 53332287348809) (lf 8523833403) (lf 14966579351)) (node (lf 4228243495) (lf 123710025162911) (lf 3211535) (lf 4228243495)) (node (lf 13624729795) (lf 7584161893) (lf 3424627) (lf 13624729795))) (node (node (lf 1745045) (lf 16040730831) (lf 9372026984762366017742) (lf 126459138850916)) (node (lf 6778363941) (lf 14832853147) (lf 140754468700348) (lf 6778363941)) (node (lf 417811) (lf 141302345490593) (lf 3457353) (lf 417811)) (node (lf 1026937276964839618) (lf 130857723322570) (lf 3441023) (lf 1026937276964839618))) (node (node (lf 120407194837147) (lf 123709085556937) (lf 9445818464107209818288) (lf 120407194837147)) (node (lf 401445) (lf 68725718556749) (lf 2105473) (lf 401445)) (node (lf 104466222637210) (lf 107598382910851810972958756) (lf 3440987) (lf 104466222637210)) (node (lf 1035945575865442498) (lf 110016382146554406048989228) (lf 1736788) (lf 1035945575865442498))) (node (node (lf 10805813397) (lf 12544308438262711230532) (lf 1040503) (lf 10805813397)) (node (lf 7315234853) (lf 53332690034775) (lf 3195139) (lf 7315234853)) (node (lf 1564735) (lf 108203214782563847118569510) (lf 3424615) (lf 1564735)) (node (lf 120410282221763) (lf 9298240007368016167116) (lf 131954818023496) (lf 120410282221763)))) (node (node (node (lf 1695903) (lf 15906480325) (lf 140203907735783) (lf 123159932829786)) (node (lf 158331889238044) (lf 1777879) (lf 2072701) (lf 158331889238044)) (node (lf 11745452199) (lf 140202699612367) (lf 3277089) (lf 11745452199)) (node (lf 46734143692867) (lf 15638257893) (lf 3449251) (lf 46734143692867))) (node (node (lf 5838725143) (lf 14966972615) (lf 9372026984762097385646) (lf 139653278580836)) (node (lf 15369347237) (lf 14698504347) (lf 115457138711704186634747998) (lf 15369347237)) (node (lf 1540244) (lf 9445746397715736690848) (lf 3375445) (lf 1540244)) (node (lf 56630687899719) (lf 130857655943338) (lf 109963645616186) (lf 56630687899719))) (node (node (lf 120409073868947) (lf 1080987069898670280) (lf 958563) (lf 120409073868947)) (node (lf 129204227498147) (lf 139103322218715) (lf 70926889525345) (lf 129204227498147)) (node (lf 1548349) (lf 130307766132901) (lf 3342687) (lf 1548349)) (node (lf 99135754527527676485877828) (lf 139104127639781) (lf 1867876) (lf 99135754527527676485877828))) (node (node (lf 14832345237) (lf 14832803989) (lf 17248887001) (lf 14832345237)) (node (lf 12684992683) (lf 69825498701911) (lf 3350935) (lf 12684992683)) (node (lf 8523341855) (lf 130857454854310) (lf 3391851) (lf 8523341855)) (node (lf 129207314768067) (lf 9298226494919463764140) (lf 119860995244116) (lf 129207314768067))))) (node (node (node (node (lf 1597587) (lf 7315497035) (lf 69826572574823) (lf 131955623329876)) (node (lf 10805829787) (lf 12618104422856315822102) (lf 17181769944) (lf 10805829787)) (node (lf 12684992677) (lf 69825364418639) (lf 3383707) (lf 12684992677)) (node (lf 139650796044446) (lf 62129454243941) (lf 3375473) (lf 139650796044446))) (node (node (lf 10134659219) (lf 5302214727) (lf 140203773485287) (lf 139652607492186)) (node (lf 3422855203) (lf 1843417) (lf 114852675792889672121417788) (lf 3422855203)) (node (lf 16040583343) (lf 9371954918370892693662) (lf 3178821) (lf 16040583343)) (node (lf 11953940561512800755778) (lf 132506789388489) (lf 3416479) (lf 11953940561512800755778))) (node (node (lf 118757323341960) (lf 53331750412361) (lf 111225898279995991730552880) (lf 131957099724906)) (node (lf 6912598055) (lf 53332555816989) (lf 141304358887615) (lf 6912598055)) (node (lf 1531963) (lf 7181492323) (lf 3359063) (lf 1531963)) (node (lf 127007486189767) (lf 68726792478797) (lf 125356808634426) (lf 127007486189767))) (node (node (lf 4093878299) (lf 1794263) (lf 811059) (lf 4093878299)) (node (lf 129205167022243) (lf 139103322218701) (lf 17249050865) (lf 129205167022243)) (node (lf 12685107357) (lf 129757741613220) (lf 3514795) (lf 12685107357)) (node (lf 128107132035269) (lf 139104396091621) (lf 2080894) (lf 128107132035269)))) (node (node (node (lf 147339658756124) (lf 14027432139) (lf 69826572574767) (lf 123159664394326)) (node (lf 12819095707) (lf 1777753) (lf 8389615675) (lf 12819095707)) (node (lf 1433647) (lf 123710025195727) (lf 3260685) (lf 1433647)) (node (lf 5033746499) (lf 7584161895) (lf 3482023) (lf 5033746499))) (node (node (lf 1220755) (lf 14027448523) (lf 140203773485231) (lf 131956428636256)) (node (lf 93469629776035) (lf 12765696389844770185242) (lf 141304224522429) (lf 93469629776035)) (node (lf 11879694508) (lf 106390194929471084095537184) (lf 3375433) (lf 11879694508)) (node (lf 125908377247941) (lf 1925227) (lf 3359103) (lf 125908377247941))) (node (node (lf 50031738724379) (lf 12396644407632502292552) (lf 9445818464107210014928) (lf 139654083887216)) (node (lf 15436464295) (lf 53332555767837) (lf 140754603065534) (lf 15436464295)) (node (lf 103916399583387) (lf 59930162520133) (lf 3490135) (lf 103916399583387)) (node (lf 127008023109831) (lf 68727060930637) (lf 138550948364346) (lf 127008023109831))) (node (node (lf 10537361557) (lf 1794195) (lf 7852564565) (lf 10537361557)) (node (lf 7315234859) (lf 8265136760400524181660) (lf 1157564759124345056) (lf 7315234859)) (node (lf 16980091053) (lf 108203214782563847118798918) (lf 3457381) (lf 16980091053)) (node (lf 1663051) (lf 139104396091565) (lf 125357748158536) (lf 1663051)))) (node (node (node (lf 13691617436) (lf 14027432133) (lf 140203907735787) (lf 131955757547606)) (node (lf 14966841503) (lf 53332287332425) (lf 8255266907) (lf 14966841503)) (node (lf 7449468967) (lf 140202833862863) (lf 3293455) (lf 7449468967)) (node (lf 1630403) (lf 7047258185) (lf 3473779) (lf 1630403))) (node (node (lf 14295474325) (lf 13893198023) (lf 9372026984762366017710) (lf 128658162139236)) (node (lf 11611185315) (lf 121510733373595) (lf 139104060407996) (lf 11611185315)) (node (lf 3959840787) (lf 9445746397716005191888) (lf 3342667) (lf 3959840787)) (node (lf 1026937276964864197) (lf 130857723322538) (lf 3473791) (lf 1026937276964864197))) (node (node (lf 120409073885339) (lf 132506252353741) (lf 9445818464106941382832) (lf 120409073885339)) (node (lf 1400875) (lf 68725718556701) (lf 70927023841393) (lf 1400875)) (node (lf 855787295844155546) (lf 107598678058756990325784612) (lf 3490139) (lf 855787295844155546)) (node (lf 44535120453701) (lf 132507057873125) (lf 1753174) (lf 44535120453701))) (node (node (lf 12684894365) (lf 12544308438262711230484) (lf 7986798679) (lf 12684894365)) (node (lf 7315365933) (lf 69825498701915) (lf 3219847) (lf 7315365933)) (node (lf 8523341883) (lf 131407277777095) (lf 3457383) (lf 8523341883)) (node (lf 129206375243971) (lf 9298240007368016167084) (lf 138551887888456) (lf 129206375243971)))) (node (node (node (lf 1695919) (lf 15906611405) (lf 132507192058063) (lf 125358956118106)) (node (lf 123705863954589) (lf 15101272277) (lf 70926889492573) (lf 123705863954589)) (node (lf 12819226795) (lf 140202699612319) (lf 3424567) (lf 12819226795)) (node (lf 55531042021443) (lf 128108608659657) (lf 3187075) (lf 55531042021443))) (node (node (lf 14429708439) (lf 16040714439) (lf 9372022478413690945710) (lf 128658296356966)) (node (lf 125355869642914) (lf 999920078253801626) (lf 115457138711704186634747966) (lf 125355869642914)) (node (lf 1343636) (lf 6913040483) (lf 3391829) (lf 1343636)) (node (lf 56630687883331) (lf 1941613) (lf 116560715481146) (lf 56630687883331))) (node (node (lf 837756402579759250) (lf 1761493) (lf 958515) (lf 837756402579759250)) (node (lf 129205167038635) (lf 123709890977949) (lf 17249067261) (lf 129205167038635)) (node (lf 68723570860077) (lf 128108474179749) (lf 3375457) (lf 68723570860077)) (node (lf 114912455614661) (lf 130307900350669) (lf 1884262) (lf 114912455614661))) (node (node (lf 14832607389) (lf 990910679573102740) (lf 17181769944) (lf 14832607389)) (node (lf 15906218155) (lf 53332690001951) (lf 3416479) (lf 15906218155)) (node (lf 140200551866543) (lf 127558852591782) (lf 3457387) (lf 140200551866543)) (node (lf 981897982156300482) (lf 9298240007367613317292) (lf 123159530176596) (lf 981897982156300482))))) (node (node (node (node (lf 1597603) (lf 5436448837) (lf 62129856897103) (lf 138552693194836)) (node (lf 10805829783) (lf 12618104419557713690646) (lf 8523849851) (lf 10805829783)) (node (lf 15906218149) (lf 69825364418591) (lf 3178765) (lf 15906218149)) (node (lf 139650795946142) (lf 57731273498697) (lf 3408241) (lf 139650795946142))) (node (node (lf 1220755) (lf 7449731147) (lf 131407411994831) (lf 125359358771296)) (node (lf 11208532131) (lf 1777865) (lf 114852565098911132447113276) (lf 11208532131)) (node (lf 8781505959783715651750) (lf 1843297) (lf 3342661) (lf 8781505959783715651750)) (node (lf 125907840311491) (lf 15638241481) (lf 3441021) (lf 125907840311491))) (node (node (lf 118757994446984) (lf 53331750395977) (lf 141303419363565) (lf 138554169589866)) (node (lf 127005338427555) (lf 68725718605909) (lf 141304358756543) (lf 127005338427555)) (node (lf 34638710399019) (lf 6913024067) (lf 3408215) (lf 34638710399019)) (node (lf 127008023060679) (lf 68727060930661) (lf 126456320278586) (lf 127008023060679))) (node (node (lf 4093911069) (lf 1761475) (lf 13651140118578578866226) (lf 4093911069)) (node (lf 837765199746654370) (lf 139103322218653) (lf 17249050849) (lf 837765199746654370)) (node (lf 16980091067) (lf 1892455) (lf 3375461) (lf 16980091067)) (node (lf 128107668906181) (lf 132507057823949) (lf 116561655005256) (lf 128107668906181)))) (node (node (node (lf 1417373) (lf 13758980293) (lf 69826438324327) (lf 125358687682646)) (node (lf 14966579355) (lf 53332287348821) (lf 8523833451) (lf 14966579355)) (node (lf 3288719399) (lf 140202833862875) (lf 3326221) (lf 3288719399)) (node (lf 13356277955) (lf 7047274569) (lf 3359091) (lf 13356277955))) (node (node (lf 14295408787) (lf 14027448519) (lf 140203773452495) (lf 138553498501216)) (node (lf 1351717) (lf 12765696389844702937114) (lf 140754468831452) (lf 1351717)) (node (lf 16107577516) (lf 106390194929471083827036192) (lf 3408201) (lf 16107577516)) (node (lf 954875284611965122) (lf 109412288176133265261609002) (lf 3383707) (lf 954875284611965122))) (node (node (lf 50031738707987) (lf 123709085573325) (lf 9445818464107210014896) (lf 139654889193596)) (node (lf 3288653861) (lf 68725987057741) (lf 140754602934462) (lf 3288653861)) (node (lf 105015911211163) (lf 107598678076773038304280644) (lf 3359067) (lf 105015911211163)) (node (lf 963883583378350274) (lf 68727060930605) (lf 139650460008506) (lf 963883583378350274))) (node (node (lf 12684861595) (lf 981902380739608722) (lf 8523800679) (lf 12684861595)) (node (lf 4094042157) (lf 9298167940976408625308) (lf 3162371) (lf 4094042157)) (node (lf 16980091037) (lf 108203214782563847118798886) (lf 3359079) (lf 16980091037)) (node (lf 12175328513094859710530) (lf 139104127590605) (lf 126457259802696) (lf 12175328513094859710530)))) (node (node (node (lf 148439304618014) (lf 15906513101) (lf 132507192090831) (lf 138552827412566)) (node (lf 8191210140627843104918) (lf 15101272279) (lf 8255266875) (lf 8191210140627843104918)) (node (lf 7449600047) (lf 140202699612375) (lf 3326223) (lf 7449600047)) (node (lf 1663171) (lf 7584161865) (lf 3506547) (lf 1663171))) (node (node (lf 1237015) (lf 14966972619) (lf 8855513644349823500462) (lf 131956697071716)) (node (lf 125905692565667) (lf 14967070923) (lf 2089087) (lf 125905692565667)) (node (lf 12684927125) (lf 8302034753247350751392) (lf 3178833) (lf 12684927125)) (node (lf 1630279) (lf 1071986469458493610) (lf 3506559) (lf 1630279))) (node (node (lf 120407194820755) (lf 1008921229322191048) (lf 974965) (lf 120407194820755)) (node (lf 102816082665643) (lf 105181121531399715726917660) (lf 70927023841377) (lf 102816082665643)) (node (lf 103366643761306) (lf 107598678076773038304034852) (lf 3342685) (lf 103366643761306)) (node (lf 48933166964805) (lf 132507057873101) (lf 1785946) (lf 48933166964805))) (node (node (lf 14832378013) (lf 12544308436063486509076) (lf 974951) (lf 14832378013)) (node (lf 11879686315) (lf 53332690034719) (lf 3227907) (lf 11879686315)) (node (lf 69823216705583) (lf 131407277777063) (lf 3506535) (lf 69823216705583)) (node (lf 129207314784459) (lf 8855504637150434525356) (lf 139651399532616) (lf 129207314784459)))) (node (node (node (lf 13825851550) (lf 8707854109071898132676) (lf 132507192058031) (lf 126458467762266)) (node (lf 15100813471) (lf 14564368585) (lf 114852675792889672658419804) (lf 15100813471)) (node (lf 16040452267) (lf 140202699579599) (lf 3391803) (lf 16040452267)) (node (lf 55530505183301) (lf 16175145191) (lf 3219847) (lf 55530505183301))) (node (node (lf 117658348609682) (lf 16040845519) (lf 1974385) (lf 131956831289446)) (node (lf 1368103) (lf 1810525) (lf 115457138711704186634616894) (lf 1368103)) (node (lf 12617810068) (lf 7181475939) (lf 3424597) (lf 12617810068)) (node (lf 56630687948871) (lf 62129722712165) (lf 117660227125306) (lf 56630687948871))) (node (node (lf 981871590655615122) (lf 1794261) (lf 974947) (lf 981871590655615122)) (node (lf 102816082649251) (lf 139103053766869) (lf 141304359002353) (lf 102816082649251)) (node (lf 68723570860061) (lf 129757943210180) (lf 3408225) (lf 68723570860061)) (node (lf 119310502125765) (lf 130307900350637) (lf 1917034) (lf 119310502125765))) (node (node (lf 2214846491) (lf 1761367) (lf 2097384) (lf 2214846491)) (node (lf 11879686309) (lf 69825498701903) (lf 3449251) (lf 11879686309)) (node (lf 140200551866527) (lf 1071984270166769830) (lf 3342701) (lf 140200551866527)) (node (lf 1053955576194228418) (lf 1957999) (lf 125358553464916) (lf 1053955576194228418))))))
set_option maxRecDepth 524288 in
private def p1812694 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1b7e1a2846f0dbd1dfe3bb85b88ef31de432483c30c751de632487790c751df62ce877b87860d3a3bcc33f069d1cbe3978645078618da3bbc47302ea12fa3bac23f087600641924773891a121c2e74771812600fa397c3c1078e18d2372c6270586187236ec48b091a1702017c003005d16be1d980fd07f900be01785a5827a04ec08280bc8b370a7c2ccc3a10905165e14f8595874e120a07ec3b301fa0eea2c9c0b30d01156623685588b230a3c3724505852214122c0c4d70e5d148e24486dc801b148c00640018a46000227cc58109f113de2cc84f68b1f166c2c745658b4a16422a8c5a50aa1147e2d2851e8a1f16bc287454f8b5e153a2aac5650aa915362b2854c88cf165c233458f8b26119a287c58f08cd14362ca8466801b143c006450b8a16003227cc50d0019000627c800089ef13dc000469388da1a4a39ac46d0e691cde19e87368ab30e1c2ac46e588d61b92345c4750d151416236850482f711cc0bd472388e61c8a3a2c4db0e891cbe238872e8dbb11a436e46bd89261af23a6c3850e99195e24986568edf0e9c14c4739841e1ce23b6c1d5088116360fc8427076515f62c6857c8af716942bd476b87ba0ecc107835e87b30f5c1ec80148a2303740a840178a22005a3b4c0fd01d105ee0bd8301097d1d9e18182828ecb12243b1c3c109411d8616185fa8ebf113c10b84548ebb150c2a3475b8d6e1c523acc487094113ce27980008eaf0efc3014755815605422d6c5ad08851d4e24582c3093d030e23b80c306920dba3a8c40f09751d3e07281508e1311042b7c7090add1aae2a1858687eb05640a8806f0cbd0fa61f486aa87e70fcc00983f48ce71224339474d867a11bc202836e8e9711cc23c8618830b190c23886108307061400c81828e4705ec18384be8e171c2c32b44518e4612f2117c1cf045e08f422842e985d60ba400a474985ca0b9c00a474789c211f23a2c24b08020e2c1e084408e870a3c1394741842e095a2acc33d0ab1145614a85148b231644233473f89c21c0a39ec3a30bb51cee1d1847e8deb108c0be84cc83ff0a5437a4197857a065c0ff459d867a0cfc31e45118b3a144239cc19103fd1cde1b686af069d1bde23386f705051cd6139856d06a91c7e23a871e8a97152c1414693870a06840ed869304e51cce26e84ca8e6312241e1849e8e5f121c373472d890e127a395c15b094d1ca623583c703421c9e24f86a704e514fe2cd853e8e4b1094265456b8b3615aa391c7230b6914c62cd85308e4715d41b64721891e12f226fc4df0836132a38fc28306da152e2ba854a8dfb0a4c37e471d87360dea2c5c58d0b151c6e12581da8e3310140dd86b18d6212ea137c003000e09ba38bc39f08fd158e2b285628e2b12241e0849e8af315e41d747138e1e0cb2388c15b09451c3e2a2855c8e1b1a1c2d0470b888216b62d687098b5e1612383c03300911c1635b84ba8e070a6c24046f1891e1bc2067c0cf08850a6614c84828e0303041b746ff852a1bf6125832a89fb0304233836f09fa164228ec59b0a391bee2d985738b3615ca37cc02b04f11bde2a385a50b21141623a81bb03420a0c28282728deb068413946f389c211fa378c40309751bbe136805c8ddb0b6c25946eb89be12ba374c40f06d91b9e17d84ba8dcb0b2c13a86a7094d13fe27f856a8dc7092c22046e183760dc236fc40f06dd1b761e184a08db70e7c36cc4e508fd1b5e015813c8dab056c09c459f89ba12ba279c59f09e5142628480168a0f141c00644f183420d3a277c4f109dd1b4e0dd82828b0716ac28182748ab3068428ac34f0ada09ca208c017082214542ac85828da3064410781b28d9f031c1be46cd883e031c1bd46cb843206ba362c21903650e4e3628397072617b2364c41f08a91b1e2fb83950c751b1631b83950be51b0e1c483950bdd198e17186628d8307141bc45338b1a14ca35fc3bd06bd1af60ba86a48d77041400a46b9893e1ade34785a08d6b105433746b385f61a94358c689050515262cd85488a8b16bc2a246af8d0e159a356c24f043d156e0dd836c8a2f156c27dc01709f6145a29ec53d0b4a157a355c3e700291aa634785668d370fac34d46a789fe14fa1abc33d06d90d4e1a9845b06ad1a9617d8471097d0c7e18f86a3885e132a0e3c1c706f11a8625d868f0ab91a7e090801e8d3b0e7c23e45698b4a15a234dc3ed00291a661d4847c8a33167c28c469782ce054a34ac3f10029168e20d84cc8a8716942d144fd89fa15c2281c5030a8515b62b6858d0a811a4e29786918b4a14f2347c5af0b591a361ed84b08d1706fc141822b06d91a262a4859b0b651a1e2d7856e8d0b086400a468388da06841aa4681867a0d4233fc4e30cfb0a94240467b86c60d8410d83e9002919e61b18361043606ba33bc23d0ce119d607283ba8ce70cfc1df83ae8af316842d785788ce3049400f466f89c2132a336c21301fa0052335c0df02b119a60bf817d003d199e01d8039018915d62c68574818b030c06286538ca60002332c02b04e91406280856c8a0b1514282853a8cc70b8400a466182d6196232fc3b507760424289c2130029142628984f5801a13d4284465d88020dba277c4ef0001196e000800d09de1674283465987c60f8400a465788e605d425e465588ea0db2329c01709e6167c28946518a26005a27fc4ff0b4d) (q (ReplayFast.packedGroup 6 0x6ec1c3873686570a3c179832a904b17742ec85e10bb6174c19e82cb078e0ca6194849e904702440c042ef801e0bba410c39103420a5438d4761870e0e142f9461b8ec217f4163861a818b0bf40624043854e010a40fc28f070a06ec0d0824b0a8a082240ec125086d2056091801e819f11b406744fd871a13f2403c4db100d1df61d6877c8dd3136440a465b870a196a21ac46f0dd101b60368014886710cc00e8434869b11b41a640cf8722033a27ec47709f91c9e24487268fd711a43f548078722201a3edc4750fb503b624680ec901311b4404477d88d21df240ac4711029196e234865a85a3123416847d7891a1f5a026c49900991e1611f87848dd30d14374473188d21cc2103c38b040d13c619f84f08e43103c39046d388e21b4a37ec4710df91ef621283808237046c3de45938152164a40dc02b00851b06360801e90330bd4161832a902f137423f481585f61bc2409c4d70e59204605380c8901f0e6c241480d815202f2405c167096920263488272900f11a40d082cb0fd5201637d84c08ebb11c417d82cb05061d743964803867a0dba400c3cb0a0d1ffe0c380ab02b11ff623585b30b6214fc2a182730ff7127c115c1990d7d088e111822b08811fe605786808fef039c1dd47f580b6055a3f5c3c70fd60d3a393c3c108d61c9a3f9c2cb0e2913c6236839109e11fc623587450596161c3f7c5430e29033e12581a10882033c1a747ed85960a542ac47eb8a0216a424f47e982621f0a012c0470092009401f47e782ce05423f2c5cf0f5a1722390c46f0e411f7e07283b880f304f409c80790fbd1f8e09c816382c6059400a47e1827a04e41b0836300f2086c3efc1090029057e24f84a3079a057c28344f1877e13c23b6c21d00fa00522bfc24705ce1d2434d81690961091e25984af02d61a6a122c65902de12ca033c24706560cb412280670a110f4e006857f07a51da610781fc8cb70f1c340459381f2039a058c6810b2602c432d441f8852107a387c42509991bf618182848da7124418184be8d630bcc1424685859609ca339c42b0636134232ec4890fbd195609281868ca7038c0be81588b0b100c3904537810e00fa290c11f02b103c606080f089f3100c339416189f214840b044fd88020d1427e430585e61bf20dcc3050371045618784ce81e704540798508883f038c1da434d8a86127c3488565069a09ca1a1c37d083e03221a0c341068613ba295c33908f60cda103c1bb068a081a27dc049008a021c05144f584121c3c37f43fb86f60e041d081ce8653143c2d04249868a1c7a105c08d0301082623a86d2840f100432a41d587be0f7400a41c1806604ea0cfc011001e0fea0c4c1bd037e194a089c16d02de0052088c4b1095e05b40b7868481f712c4257836100fa1aea078c57106dd03be0a980fb02b1034e0a98157023a1da2067c5690b0d020e3f0834e80d713541e38469067a0e14237840500d60db42b885730ad2162434080d3088501ae26a840508de121c06784bd022212ec1c2833d078e11a404185890b0e15ac2a18681069e127c250820b00d603c40894083890e1354202846f019e12ec11480ef097a04440418385067a0f1c2348441002e13ec29b852b03120d3c28085a9093e0824194824c831308a40c4820703820bec12640cf880a0e1426a84690b6616d42b585730b16033a077c40508de0e1419e84d5090e0f1c23480ef097616cc2da856b0b161db41a740ef81de10142378385067a135424383c708d216242c385850ad6150c3478681069e127c25084bd01e2067c0358111022713d432e40ef880a11bc1c2833d09aa121c1e384690882110c12481d5069e159c280868f0b5212f424f84a10222197403580ef09e90446202838509aa0f1c08981110e9a15bc221465d8452020c328440b868a19720dcc40b03721ac228bc5a10a9e0aaa281c50308cd0c2628b8308828f051c25e47e18a0214320bbc49302ee103425e469587de1a523efc3450ac91f761df834e8fb70a4c36947d9873e120a168c2d102be128a3ebc15d079e1282067c74d078e033c34045458a8a076a3eac2a70b291f4e1b08365074e06ba3e8c25d04be1e3a2a2c5450a591f3e022804700e6028a0e3c3a1038d14a629481c08b330a9c2cc477789261dda162c3d506bd0136162804d05591f362a882ae8f970f6c25a47c987b60d92076c15d094203b40a44257841a095a3b0c2cb0ec101de03b8048859f03041b94247859e091a3e3c4ff09411f1601082848f8715d428647c1896612c41f886628f7f18b4201862a8f7b02ac07347b3854e1eca3ddc1a106a51e762ed87af07461e723dcc637080618d23dbc5df080617823dac33f0c251ece1d3847c8f631964258441388260de23d7c5db073617720ebc1d703aa0caa123c24706551eb606086de8f57191412585f08f531e7c25d453d8a7a09ca350c4050d421bfa3d3c7a70bfa0a442f547a7851e0a4c2f347a583761c7a3d1c39b08fd1e8611e81ce8f3f17743cec4050bc11e6e1cd83788f330a8424047978eee15942d8451b89f2146a3cac3a108fd1e4e3bf8791892612442e0478f8f1e1e4430d83030c191e4617a82fb0c151e3e318861905e618923c6c0e507e91e2e0d683648f13047c09180ac8f0f031c1c04785803a08dc1dd80fd01cd1e0e24684890b911e0624584890c41) (ReplayFast.packedGroup 6 0x60e135818291bb237420284030c79237631f840f0c89090618682408307060c10c88e506ba2372472c1830432097c0d9410b823a046408548e381ba0ee23dac7b50c1d238626380dd076a0ee40fc843a91bf037415883b891bb097c3e948db8bca176426c85e091b30b7400a446188c2178a228c5e70c0a17e430486010376114203dc07b00fa04fa46bc125099513f609884fc90eb049443a48d58bc6135c2ec48d386161f74447849f0b4e15ac1a785da8e8b0c2c3a248d18262020a3a2c5690a86127c3a248cf82c604fa466c3a9074210ea465c8c3035e004c07348c98c8e1eb432048c789460b2c30187630c0923163bc86490c9e18242fb864d0c861fc431847e58fca171a461c20f032206ba460c62d0c5222a4315446188c2179245fc5d50ba2177410385e08e43177c39085dc917b0644004473783761cda45dc18f039d22d6323840f0c81223e44785e0915b0a5430648a98182102a44cc6490c9a079430c86430bee159c3438206900f18ec30486490bee193c3268631067e201a437c1bb10dd060e0c188489107220c249848f0b91220e2e784970c911f763c185cd092e191a3bcc8990c9e192c26c862e8e8b18e432387dd0c950e9639784a083cb1de432741b583ca08540da41718022004c0b841e183c2063c0d8439d88e611dc321418384be060a185c72f0e8a18e20c1c883000e060c185835d0cd2221c00f8059012a0af439c81f701ca06bc1da839d074a10ea443c1210d53037c056430b8306220c003817303320e0c0d986d1036208543ef81e703c21aa404a8671003e05f43c383a910160bc4446830b115a221c2f1846189aa1782185c89705e21d2c230830b1151221e44b859d115a22ec25f85b30ad60d3c39787458c8e0efc32546a98fbe05cc1c18887057a223402c814f04ca007c34f812502fa02b43c38185015e16741d488ad06aa134c19a88990d510d562ce88bb06aa22d42b386470e8a190245dc6330c6a1c8437d87ac916b0d542b3868f0bba01ac3908644915b193c32186490c9a1de406085670d0e102a44bc8971159060e44188b5074e060a45cc77309261732453c4bf097a229420288a6898f049408e83b48307220c45a81e503c2001c0d986d1116e00442638182915b22b4327446188e6118432184fd0c91131e001805d057a007c08c8125098e114c3c38746911b223431c846d0c0d22d600381b1035e0d7410788b5116f025404682bc916b007c34f811d01591d1634787208dc3061430c86430dc217da2b7c2070ade1d12441c8831167007400d818091630d141b74891912217fa457c31b0579225631a860f0c6617b40dd8434830b22540c28618915b121c2478646915718d42078632914317d4450864a9153193431f86450c9618dc316840f0182135c40248939126183a453c62905f61842452c64d0c2a0bec31648a38376184a450c64f0c2e191c31786410aee081a124c64d0c7e191444f840f0491227e31f81bb0be5220e4418832830b11bc0c246a98c96193c30b86470c72181c31783bf08da0d3c35486e88b3b167431a83450c65226644c864d09ae18b244cc4d51131227600d8186913718c4304828f0c31226626d8630912f121c2448648912b11d40c2489385f6189a448c2cb0c4d220e00e80070636220c1d3835d0736033412f80ad035e053c10782bc9107097c003831b0da206c444181e7098a1202447c4db0bb12236234846b0bfd222e30685f90c2a184c1658726911311e423b8610910f0af40a584b4910b0b2c2ec488384be06cc0d8821503c209020b5c16b0029220610e83b290ff0ed41eb83d9106b058c41a414388e6050a43ec3bf067e020a43dc00b00910fb60b683ed096121e621284d090ef048406448758232114a338c23f012a19c2439c0b9027921c6005804690df11c437b486d877603f408d486b84da00223a3c47f09020a9c1d5451182d214422e0c497092a170229ec29f07521d1a195c2c1034214f4195486987ba0e6c3cd837b107a02ac1dd4867896612bc1f5c3eb02251e861bd87a106f90386070801e90c70e041bd839d039d1e2e21884cc84f709ec0b6816f0f1509ee09f886304f61a5425a486582ae023402f4863806a04fa430c39d0d81217e0b5816900291e2e00a86950f1515fe33a83b50cc2042410983fc85d305a417444e989d215fa2bcc33f0a460f0c2bc471b83421c6a42ec0f502c1216e179820890b301d40e045598786156242bc0c10c51114622d845708b210141c5845090ab041403e817090a70b2c3984851874220b2427c659076921360b581690296005433181f705791aae35584409097048c06445458a8a0a1a402c46f09821bec401474d88de1014402874c909309b4423c26b00112116422864f09161892422c4870922188a073c3b90766047c073484385c20b8c08987b0848b091425745778aee153414982fb0411210617d8718907f03041c78370907b08d40c981fc907710c4268483987320dea41bc39d06f520d602a81569067006c00e818690631084265414382ea04c40a1482f85221ca2382c4870e5a11cc382482d854e07aa208c68f0a9e12fc25d82ab022e089c208449d83420a4419e8209093a151a3bdc33f0ef520ae0fd81ce905306841488471067a06ec1c3849d0a8e15c410484b906d912762b48691069e127413948278342))) (q (ReplayFast.packedGroup 6 0x7dc44046ef8022087437749358892108c19c8089030124ce26383b50b260d92498c0b5027124be0988564825f04bc323492d8b8e16fc10485ba91cb18042fc88bd0bcd214e4728891025e174c42985d8914705f4401c78d0011110e18b84ca821f15d42c584091006043c22146618cc212ca3fac0dd0fe9210e45185d88aaf210c122406b80d618b216bc00d0aae0b5a495c0e5015901ce03980750275094e16c8253066924a6302806b0c0d095e2298257076d249e1eb891c924b02f40548834924704740a946ef8dde0af23a8c48f0ea124862f482fb0bd5246e12a891a923b07dc3ef48358a2207dc1dc4511906a00521b6c16312390886110836c82d72474288816a923f044c25a491d82a6054402a891c92370f5c02e891a923b037400a491b87ae07dc16c821e923307dc10f480d81f220321e8c1a307a20d3a2c4c5c7081e17220cdc589123103160cd80c4923302ec33187ca8b1304141ed80b9022607dc073435b80360c440cb422985aa0b4c283407986b60f7403c4223844608a42c4857308690d661ac805c922f1ea448ac4870bc5244e2fa890d8bce0b2c2f54831863620c20b4c1690cc5240e40580bb0cc523ce3ef80e5015a07e41da812308751ae635c84bc91b30b6446c42ef80260bba476c15302ae047407448e982ea16f246ac1750bc9234e00580409193044c09c48b18c22184c06088b0918f198c460c2b301dd22fe2fe824b0bcd22f619e855a915f0bec30948958be218ac31e84f50c05222e3c5801e80bb09ac02e46f186161bc432547e58b3a1f9242bc30d0622007a420c8bf0bbd1bc632385f50c0e18e4378862e8fcb15ac2b9834f11291f4e1e085de8f5723542f2477b89d612023a2c5db0ba617542ee849d0ba11cd648184ba8e3f06ec148871e8de30cfc20180ce8da3177c37885e086df08c411f845286bb138437a414d829a0ee210ac05902b1079e11d823f070107860f380c7003d06d62f88645108218aa0c1c39b074206c205fc9090c0901b6072815880bb097c02e806d04321b140b1835d027101b602e818300da09b44058199070608540d981b1036a0784446801307520e8405f80090fbe1b440ad859d0616223445685db069e14042d4836f0bc51b460a88523815204e21b7c523095204be2ec82cb0c0502fe136880b022a099416f8009030a1f7c2ce88970866090400f80df02a2056c2f2812f08c223742ee8127017e0dbc2f185710a860e9227fc0ab07010d563be84ff0a450b7e02c83110579085602e818300da09b4405819906960d741d1839b074e1f4c10a813902b60d543688171115a09943d388a1111614c445088c511ba225c45682df10ae160435b88c68da31b4442487450e6a02b23a2c14d01be23a445781da8e6b0334055878902b20ae426846d184da05c21aac26d101605c41aa86a98bc614c623585d28817193c235860886ab09940e88115086609040ad835506220b7c05f81e710910d560ad811504ca09b415e814d05be02fc056800885bf0e0c44b818508c2177c2f085e30ec61ebc2d385730815079e354801e83b70c7400f41718fbe0022036c20f0da2058c1ae815102a6233c02d806d01b222f202ec25f02e2076c16f84b502de044c107816d095e139c27284d30e6a06c41d085e5073a0e0c132805d110616742e985db08da079c47d85b30ae6163c09887e483cf176417d85d482e3097c0b8405d91e20ecc07383b904da233400d805c82e3076c0d883a1075206cc39a838303ce0664368801302e21de44468139015e02f405483b90b3a1794464835511a605d404941e783b606c41d083a903ce06d439a81830d8a1b440d98013002205c40978139017a02a40538003077223cc4768433061a049c00f41db84be1d141d3839b07461cd40cc83830d961eac25784d309ce09943d381850bca076c2dd85c30b8e1f942bb85be83b7237432b85b30bba14c42b988c10f5a076a386c70d0e291d1612f890c8e6b1d1439a839b0742097c0d8474589ba097c25784b104321b1433181050fa51cd612f818303320e0c48681b303621b441d48265122604544568013111a1dec05780bd01520ee43ee859d0e8a15c444488c111a618e430b8607051e1cd2489c1151223174c2ec890f8596178a486c35d12171dec3e948ad911e178a3d3c7a70bd222b42fc48f791ee185a484c64b059618b208ac4e30229241e24f85df07821782473c4930f51232646486fb11cd24062e786490c8604c4060834512021432482c6470c561a1430149038bbe103c2ee48fb8eee23ec2e449018aea1b82049c5cd0b860b2c2de408b8126022a47fc5810b85022e04582bc91970c4446582bc91fb23bc25d48fb8de2172a465c0850671228e17d85be8f57230c0d788cb07660ee447880110006017400d843a83b718f42f887ab1146076a474c4d111d20af23edc6010bf217f43ed85e691f31e2442448f78c1a0b2c2fc48f5803e1e1c00448f3862223b202ec05d01c208fc15e48f18766047c1dc48ef91de10143bb85ca91df1ddc2e3405780ae0022476c2bd066e021402e48eb80d61782474c2390e711dee0b8813881b7036c1dc46e78bca17542ec88b90dcd14de0ba877a805f012401785370089079631d86490c9e079427f873091cf17343208647081e195a3bdc5c50ef6172216fc2df0d8923962ed87310bbd) (q (ReplayFast.packedGroup 6 0x120a349c28f0d170b2c2ea85e50ffa1af2332c4ed08fd184e45984d08447088c2f145e789c611fa2bdc1a106a9088e2ed85dd0af6088c2f38223005e121615284848bcf138c3f6457b84461416017828d89d611fa111c5e30bb617640178483051a1414456829b054e174c16582230b8e18fc30885ef091a20ba111c2cb115a223419e874308ea088c11683c70b7612343f44577871617b2282c5050aeb00bc379406b8c5e189c314806b0c6115be49485fe8a0b17642ee82650a0a178a1f6c3ed0b65141601785050905103e3d5840e8a0b0a9c28285e48a8b199409d45058ba214142ed4537805e11fa281c33d03420eba017c25f005d08b60dd824b0d2500be017822d067313741b8855701e1094e17086630226041c258422d805e094c28184e705b61bb416b84af07b61a540378075032e0af411683388a0700bc1298265036b0e9c3d383a306b20e0c28185e50bba04d646e8883030a236c0da8345026a16cc36886571085140e1ed882489ab1f0416b8112875f140c139425384a61772158c4e705b61bb425781130426085c46586ee82830ac41ce855709a6139c3d381410b8a17b431d88930c1e124c38c41418f4e0e7419e83af0c3217dc3048631034206ec125871b0a8a14b434381410dc10ebe20284510b7e16ec1d785c288a3101419e84930cae16cc2b988e508da0fb6098858e85630dc42e586050c6e17cc236833d06e204c432684930c0a0e7449786150a8e0a44158820911ba2294273855687d70bec40f43cb9232247a1d7c5771179094e01783710756094c46d8265075d094e27382a30dda094c08943af8b7217641c181758bca176c2ea879f02ea0bec060880486e313941f6866310cd0c261f584b2805f00bc2ee42b18f86156a124c475104d088e2e5848d0d4d05e6404863a80d3192c31c85f50c2e01a432584050c9d051e10e83fc805f097c01741358ae6220445840f1828e133a05fc8dd08021922017c5e301e20f2c017813504ca02fc08a84e3028f132c459881c817f0e9c0178383017d031630180c50bcd04d607883cb06b204d408a84e3099610b41358181127a051a09ac02f111e03c401783cb026a0ffc1ac85e1074e0e0c2e985b90bb21744135848d08d6092c16586ab077a051e1b280b910d504d61ac84d100f224ca05fc8ad017e177c2e880c50fe21762062c5fd0ade17e205fc8ad0f4e1f742e586150c8a18142f980bf113e18b423a834508d6241c2d3853f0a9215cc2c7868504121a2c1b88135018903c613285e3030a20a43ee83cb074e00bc1c182a9044603c4205890081e3061446e80f109aa11440a385f1068a1eb20a3c1850b72237407884d5064e1f4c0a3861311621bec0bc4147828e177a078c5cb0c8a18141a2846b01e1088e0c287dd118a1de43d3824911ba11440da834507821c1429b82b1028e1fc42fc4179897612f40bb822302f20c220a3c4d5068a081c2b885750a8615ec2da8763028e0eba0dac185036a184a124c7a70c2a229412440a1854a00c4050887a905320a41e5445188d623a4228482986b201e4412470592422434382482586ca1cde05c88488dd3172c30a85f30c5a05d435943cb84ca0f2a09fc1a10bed03fe07f8101027d0f2e37485e280d311d40d08291117a1cdc2b883cb079201a2404c88d0c1217dc0d088988dd3176c374888d0706202427184cb11120ffc2dc833d091a03c2355c6ab093d202601787ed91d61792374c6e90bc51fa6098893e8eb7185430285910c5903c649780f08e87185430685e90bf20f1c3f646a7915a22342f980bf0c5a068449b86a70e851ba62dc802f111a22b42c4c889091a04c4412450d8c6e18d431388910c1e1d6c374402f8bba143435a85e50bc6162413283a30752002c01982a1005d16262c4877d89d619f2373c0a7001116261d4873d04ca162419e83a3111a143435a88b908de174428282b08d6711bc0dd86b28a0b174c2ea82cb0a0916262df85bd0b76170c049850485630ac4306440f8bbe103c373453788de16fc2ad85750b6a23fa282c2fb0a09143612f850d0bb901a6348806904e514361d1880907520e0c132850d073a17a430b86130bf2183c47b81a111621abc3be450d911a06142ce87dd0fd224042c487ad0bc6156c2b885750ad214dc47481a1126a1432034c06904ed1fa613f81850b3a1f7444689010b121eb42ad88290ae224bc2e647ad8be216ec3f487ac9053156c2b885750b6a12f446888290aca24d609885c491a316f4098850c8b1309fc0c288d10b120ac60dd82b091ef1864207861291a317c420785f6915722ac31d480984be2022440c57311a1202649a84e1099609941d183a907061e9c1ff888111ee2022440c8810f4e22342ce87dd128204c42e485bd0b9a16ec2e280930ab124d612f84e10996099426783a3111a112421183ff09c216743ee83a9070624d40c082bf01120cec14688091102250409885b891032224446859d0fba171c31e88810c81202644483ff0bd217e430788b1034220242b84941911214342ba88d18ab6174216bc3ef05c212ba034c06905ad220631986010bde0f0c1f1c1a111a10ac609887c3107d036e33182b107c6036a2d7c2b1110216ba49fc2cb065110de00d8019086d24f60ea83b105ba014c15e493b81720022023c0890122011a49cc5db126f127c1e385e09103) (ReplayFast.packedGroup 6 0xe2c3844169895e05a4258405b8322016c32941fb80b201b44244191885a038c0c881fb07750a260fc842b0cea212212bc2ef028d03b60fd80e5001100e62b78608804316e412b80390042177201cc4e709a90086298848500420fb418781850ba6175418784610bc6235417888e70b62147c2a185b30a921474232845b01da0d241a3845b0bc20a2401c84ef09ee057c16982d50a150a26144836b028514c6242802105e20fb418785d3030a11842bb81b4890b13ac1d1848487db008418785e486130a8c2ca42578bba0084187818505e2174c12b837105b6139c122859d1106179446e85d511aa130c2d9854904120c2423685ed05461202184c8d507da130a12bc5d504ae0c2222fc48d0926193a184c021061e0bc4184845e88c723ac2ed445f88c222340c281b50bc90c262e98021061e061417883088887110c2bd4309911a17940da85e309d6176c22185d1075212120dac49302621e5a0cdc2cb0d22150c3fd82fc82eb0c24375403b8bba16e40ba8345067a119422f845b08c6008417885450aca236c01d85db036a066c32487350e0a16ca01dc8db067a118c2e985d50bb623542ec85e50bc614c401d83a70ba115962a2856509ba155c26a859c8acb008417885d5115a095c2e985d90bc6178416584f50faa17422a2c54506e2174c2ea833d0bb60e8c3d584630bb21a4c2f1454584ae103e270873a84af0cf42ed41758bba16e42ec80210ba6095c2b2854511b606141788175036a066c44185e10bca1ea42d985730642177a0bac0210ba6095c2b288db05e2176c207838502e9103e0c2864d09261ea420785b08acb095c2a284dd09aa1d1a2a2c02104ae0bc42a245378d22150c2b287110a6d15162f188890a8a1e9c2ea846b091a04c437b81bb0ba11516456846b0faa162212bc02104ae0dc40c282f10a8a15661d486a68a8b23543d585450c2e18bc32785f5092614c22a2c48d08d61754098854484af0dc4010831d06360bc412b85588aef11ac2f145598e7a1bca12bc2570712178c2ea84430ba1095e27083890bc622242ec87a708da12341658559082a13340c08119023a095c1de87e88ab3177c2ac85d08aeb1234442849e866703043a64025866600922b4c4eb0d311516233854d0412174228dc4550e82113a24ec4e1084613321c4c4e1075211fa0dfc3a3037d06f60de86f681630e24058415f8fae057a228c4b70a890cae147832a88870e1c24e43eb88d6146a1c6c38708a10c861c683ea85fb0a3c17e40bf887e02fa18fc42508861c3c18f84cb064215a218ac42509c6132c1878315099a02542b4c69f0702007c08e83bb098e084c41e4411892210420afc48d02bd156e235893e8a8b0614453453988e21c6229bc45d0a8914c614986b28a5f225c403452d8f06241a24ec4690939146e26b875c837311c40dc44f5852a13d2282c4930e15043e1c2810e88fb03942bf424988da0922228c4751179102623b870087a311a41e843eb88ee22a217ec46b0d090be623a855a859b12242bc42c988ee20fa143c4d71031093626d87f0844711bc3a84209852208220c8c42d114502fe1b380be82830a4c42d4135896e22e2079c1910ed100be084876c8043008415882650bba09340108135044603cc35e802f045a236c14382c9030a0b341c58140859b17b43b08450859316f42e185bf0b760fac2e242878f4e172c31f84930dd108b61ed840881e7088c0c28135049a008401786190c12190c318889b0c9a066c31d846d067a0e1435e822d0bee0b3416481bb103e068438d82f905fa14bc29685690d0e1a0c1a786e101e622f20cdc3db03360d8209ac02f0502088c0c2853709a6220c126802f0bca237409a85c70c02195c09885b1050e026c42442878b3a18cc2368564826b0a1c3ea80210446093429b84e70bca1e9c0c48134888b09ac33c4287805e008412682230a6e139c2f285e10d4e1e9c143440f8c6e11b449743f784260fda1f2c5d506730a3c2ec433188da09d2143c135070a15da116c609045a1932067c5d90bbe033c2e842818536120a116c63b0c32190c318822d0bed033e1df80ce837f13940df424d86e20082111c339004106fe16b83e501f506261c7838d0be50086132802081e3084c1af409b81721f8201dc28f05960bec3fe88ef0b0100862f185b9005e088c010809b0a0a14c423081850ee60c9c2ee85e10ba617542f2879f0262195c2d985b50a3a15cc2c7858b068e0d241c680c102860dcc01d8039050206ec0df818909e61ff4094853905a60934222409b8aea00bc271847d05460454265812501e2060449e835f06c2230c2c940218bc6177435e87a701361eac14380210b7a170c04985bf0b9e16ec2e582fb09e900862ec86bd01360a1c2e987ab00410a1e04d81850d7a1e9c111802f0a360a1c2e185bf0b9e0bec207868912590a1e01782230d7a026c0c2851b0f4e174c235833102620a1a28dc3d508130d7c1b088c3017602e407343318f561dcc34542878c62103c315865d0b61026e2dc85d30d7a15d42ec88ad00431e9c2ea82cb091a222423585e10ba206ec27a824b071604c417c82fd004215842d38331093e0b443eb809b079a146a010c53f0a9215cc2c78275050e0d1c1a480210cce13cc1b984090ca11c162c783450bbd1bee05c86788ddf23c42c9c59307711af601786a7854e)))) (q (q (ReplayFast.packedGroup 6 0x2dc012803b09d6215c0f980ef089205c40c3833505b2058c05a87e282e3112400d8171087a02240df891b04d614ac0b180090fea2362077c03b004a02dc42b80ef04aa094400f816300b2055c124c80d027103be27580ef030e040419a845305b22364120c1070fc503be27580ef01120a9419d40ef80b204040a980ef02b2114c0b288d90cda0b7a0f9c02503a30a3401d41798c2e181c3208639049217d2080c12d01ee04040a84171803607ec21e40ed812e056205bc03b090a009204bc26d01be211a012c03b004a008201cc5490071022e0b384b28073180c31e82090be1009601d803906220a940058025090101ae04b851306bd01a624386b88073022c01d8169064e0aa4035888d007201a405b807501d902de1548327111a00e4034826b04da002407280b70caa061c1dd847d05760d6205bc26d04d601b43c682bb07fe05c41de80750c8618642fb82490c7501d623185dc80d7022c01d806b11b201d40c38849016e221a06cc8dd097901d601d806b11822362035c08b00d621240c380b9110d01ae13581d104da01ac219808b007605a4004807500aa0aec0bc815101b2037c00a801f049e09020bcc15b08c2178c2e985e10bbe11ac0bc876480eb0af407781591186037c054801f06ca07c41fc406b807601ac16e88d903aa237a035c26d04d601ac02a82bb03aa05c2035c03b00d6022c15e81f904b20db40c384c706b2075403a82a5066d025e1b1810706bd022e01d816900b2118419382a90116223401c8069012e1cbc44b80ed02f20e94396815b057e09b416f835b03e60024291815682f3169c2b9884081db190c0bc87610c75027e02c83ab05bd025e045801b003210ec01d816903f616bc135805904da22dc43580ed08fa055a034c6410c721d840348640811700ec152809f070e002c023803b054a027c02c809701de236404583ab866e08341ad43878036006421d806b04b20cdc16e88d903aa03741da416989ce0b6c376816910be085c19ac2a50669003e008800f07f90d66491815686a313940b4824705c61a6a097c88d09461d6409783c311210cce31c85f50c8e0e1c34186af0dbd0936220824b0bb1088e47483330bfd081e1d582808077099401d4189831218fc1cb85ee834f174412685de819f178406785da82ab177411185de81a70d7c25a81a710bd03160aa88e2816b20340a8406b90920f7448e403b8baa174c035803b040e03140358371111a034c2ee85d9112e1eac444859d051e02d41f585e305960fbc24f85b10b4e15ac29f8275005604f4057835106b217921f5c7ab11120a3c05a85e306d30f0c2ef435987d60da42c040b5912e1674313863b0c7222ac16584650b0101ae2e980d3018a00ec03580b50bba176445685e1061622341fa890f051e178c1ac815b027204ec057802b0cb615b413a4359911a0fd42f1838506b212a401585a7027a15ac3fc43f58c4e18e431a832105961c321acc88d06b21764147890f04ea14ec29f86870b4e12a4190864686b3135431443398c961914244875a84a7189c31c84ab0c6902d60b384dd0966094c09c406b81a603140c288db00d60ce401d8167051202d42f242899262198a05ac0c5067200ec0b385d905f6236c06985d3051e176c2368007030a167440583bd027202bc05a80a90a220fdc3f3821b042e05cc45b8187051200742d981d30ad615241ac8351070620b219cc8db030a034c062833900d72234185806b0072225c2f182cb093e168434785e505f6245a19cc8db030a034c062803b02ce04e440680bd0fce041c0b9880b057e174c19c85db0bb211b42d2802b04ea14ec34786870512190c32683210c910a2617d828886b311b41418351113e0e141c885ee8513237426040d38076034c42481bf81ca051c43f8417003e01640ab892702c506463d589150975051e20c80e310fd034e01d82890076212407280d3015a0334090812307e900e601c860081a700ec062884901a613b4035888d01ca236c05780b5124a14441de8147042619d41ff8775057a016432a874f02b611fc1c185e303221d6425482cb0c1106462d385a10ad61a3c2c086430d0218ea069c0e502ce1f9c0ab80550cb204e44708924818b06fc207803b037e0a240698849017213dc1d383590f4e0d941de8191018913be00884ee832302e443981390056056c45685d909aa064423582cb0b0612a20c8c64b0bea064432344f786c20d8c10d87e289df003c1fc40c58c021814062860689ab18f432084ab891216421a4c0b912550b260dd82c8837f06fc01d83ed07ce0e8c04d834888cb16c41f7c46b0a6d0d261f7835e837f0d240df803b01a613b444b81850f661e9c45088c508ca1804062860488cb176423588dd0b02119416585b10c7e19141a2853688cb11ac2c082fb059616c43f7889486930d241d183d50e6e0d821f7c1a710d50d2601d834910910fb60b187e3027602ec0188014869302e407288f307be0f7428840d389aa059c1a482b501a612ac481813881a7059c405869507de0fc402a85110d2e034c06f8187012a006c0cb42b587b6240c02ec36500ba0d820aac2b502a90a261f682890cd10fb602d867303f6007a1c5c0ef01d106fe3d581bf11b50b161d182c486d70c740bf84ce869313743e082d710bd081e1ae84e1106219a400f831d099d0646200824b040e) (q (ReplayFast.packedGroup 6 0x13ac20e825108aa113408181d0813f2124003802100aa022c04f801d003605a4069839b03060fcc082814702c6061c095414783e21ab2082c8d9030e2302069c849000e000c01080550116027c00e801b02d202dc07180ab030e05643aa82b301a60fcc0b581b10d5a058a06ec1470c09027e085884881170154010808b012f0e7c146408b84ca2124003808b004205c41d081cf012e027c0f0801900b210e427f8156813f029c05481510701025e1328849000e00840b883a1039e022c02a8003012e078400c843901ba058c15282d9013d025e0ad82651092001c01081710742073c02a816901160e6c1f9830b111a0e0c2308003112e029c082838111b20ffc0d980970486178c25085a90b1611042f04151836605420b8c02100aa09944248007011606ac0b581ce815b1ee431d408b80422124001800702f20e8413281cf02e2008442481790736022c07280ac82f30084424808b01ca040402c815702f224740b1416b8546120a097c1dd066d022e0fd816a80ab008402a839f01162124366889d030a008402a839f1092001c1a8808b02e6040402c8265025e16640e7412f873e0de41be83ff014e02ac0ab815b02ca19ec2f2874b0f56225c25e85b10a8604bc2f14185909206fc02a410b83f2109c33a4055811620cc02a802102160e6c44683a10116212400380030ef205cc0c2889703660c2c29786f104ca1d2c3d381cf0a1a174c47a838100b202ac0ab815b025e03bc2d388a5124215ac29f81a109e224120c2c02102160e841cd8849000e000c04580e504ca0614056c05902ae11f41bb80ad020a05e441a410b80aa1992080c0f10d3e19dc1bd4055811600841368849000e099402a81b302160e840e788f507020164080410b81160084424805503660dec34f8059021506ce092843882172124080c0ab02ce055a02ac84d01b6039425a815700aa1962045c26501160d441368021073e042c00d801d083a02dc360837903920024373878d01561d540ac805502b60e7c3d58101045e0ef41f4888d0366182431885f70c9e18ec16581a10d8e07920d9c7ab112e178c09785a70a7e174c36b8197911a1e9c08f827504ee0684489411f84a6183a085c021073e212400386cd003e0164076c15901560df42ac81ce818b18ac322810b0c69022e13280ed003a006c0458021018a0e840e286c10466047c42480070d8a214208fc0ed0042007400d80c507421b0411981c5011609ac42881b30436202c33240c58f4e03b404588db0042047c15f80c5118e223444b830b0a5e1bc4396850d0b5216842be868f0566056406a874b0da22294490872909f2180a062c58d018a095a08fc0ed0116008408f826b0362065c46d852f0de20fcc1858897072604ac3a5815b02c604bc0f8821f0b521684121858b0d1e1b444528441024e100c45741978116059c095411f84da109c135880281db047c136808b004203b412b8197074207cc0d581c30012053415985210871065e045811f01da095c1368215032e0084135800901ba0acc3358438842b00840f9c1fb083e007a076c11f09da00843ca80ec83570df41bc8123087103b6076819784d6073a076c25b023e022c0cb83f304da09ac04bc021001206c406e843901da025c47c80550576054410f86ba832f09b401081fb04d600240b5c16b0f1906160e7817191ea05ae214801e823f231c08f41478806180a093c7bf0c61047e010826d023e051c1d0826b0012049c0a6c37b018e02ac10a801e828f008408f826d04d6073c00480dd024f10e404b87e681bb0e0447a80ab04290316170885f0cc60b8c32c80dd0189047e0b583e103ee12d40a682bc819f176c2ef833f019d042e41085f081e30df440a837881170994010839b01161992069c39b127613da045c0210736022c00d801d016e034c0e28861046621440d5884910be1d52071c239046a0de2069c26d04d61b9c22240b786f608f41be408b8042022c15a839b118e009402a869506be12d40d5885e811700841cd88c7056a09b401280550d2a0d841af80d311761b9c1be4025857a065c10780f08043008433f803a8043099401d8021007600941518569007602dc06b84e705b6022a06bc5e300ea179205bc03b0612009204fc3110112027a012c03b004a008205ac6c3024e17b201cc60f0bda0b243194025804a00ec27484eb016e223405a80d70832047c092859d02a2056c0b1825505b20cd4178828d070600e206bc03b004a13ac05b80b509d2223406b8173023204740718383028e225c0b882550896058c288810b015e07cc2f2859d030a176c2e885d30d06159c347868704821c8425c85dd05f21752120c745097d07ce2ce86070c82193c060833282e3009401d84e9016a02dc27580d7023a046407181470706223443a83bd02e207cc17885e50bb617442e981a10fca16cc3a2815483e705e409c810703a3236419a417982c6052c0178213057905c632788b502f1038e3af844f0482144206bc88d007604ac0ad816304aa035c17881d10706038c2ce803982e200e432186090c3217dc31d84430c9100e62ed87450ba2174c0d085d502aa0d5401c85b282e3185c30386410c9e17d445a871e825709240a84127871e18ca077c487097e1adc3ac40e381c60ed41ec805502b1035e275833511b2035c0958453024e00bc3aa80ca816b) (ReplayFast.packedGroup 6 0x1e3c2ec832d0abe15742a1868f0efe193c20586090aea173a0d4c1c30211060613080a282e3178c16385d281470e7c23f839f014604261a181bc814713ac0048029004e04242cc80a311a504260b8801b0032073c064839f06f6111c084835e82e309a4004416d8b4e154c24384730efe12ec3bb82c3055a0aac025816d08d611a42e985db0f3a05c40ad8163094a06b435f417188e61dfc25f817302a505b6243872d09460814032885c82d7195c2dc4151879220020a5c61b0c4618bc1608606828f070401984ad022606a413e413f84320bb208dc323004a0c9208cc2750c360b0431141058b2e0122081c0b90203098413180088093002c01ac0350542216402440fb89ce12c425780f185ca044a073c39b016e218a05dc1d506ca02ec05c80e704220052076c609027e18ea012c0ed0bce0092076c25f004a008418a8059061e0ac40a580ed07060e6c44685d306160e843ee836704ca177c2ea87af0ba20cfc23c83e281db097c02c85b8808f150c296402584be011c269802500421c3c21284cb0202051a012c265008e134c12f802500420414076801f063a052c45640ed89a61e2c2188121023222b41cf81b2804b011c269825f004200941cf841b02d5009602384d304be0084082805b01da133c39984310302082c012816c81db097c010805b063a03b40c0810301e211e42ea40f18ba6177c2dc85db0bc211b42ed833f0262125c28785670b32020a076c31d008e134c082888a80b7097c02c404784ca03ec12f80210736011c212879b00b609ac07881cf06f603b406480a706c604260ef848281f7099412f805901da016c010804710f2109407d814b030209ac0a883a106f6046c45b886b03ee02ac05383b507fa042409c411b85de095c08d83b482a3097c02d8021008e1094265805910f209ac07680f1104606040e78089023a0de2023c26504be03ec488805b04be00840a58047073603ec2e985d50bb2178c2ef85e1051e1c9c0cc81aa81e3097c02c81510041011e132825f00b203ec02d80470042132c20d830b01e2174a023c25f0042166402340f18fba17642ef85b90bb60cfc078404789c2097c02383ff019e174a023c1710036097c010805b09a209ac0e7800b06f211ec023417182e2097c02c80ed030105c612f802101da016c268842f003d03ee12f802100b6137439984cf0d4610940e2808d02e200961cd87c105ae009401780fa82e3071412f802100b61ccc21284dd099e137c0b6c26b04da00240b8866302da0a220e2c25f0042016c26e86a301da007a0b8c4af096605c445b41bd87320de20afc7d70452057a0d5c73706c5066e04185de81db099402d825f004220ec090825f004210c400c801d10920dec1d080ec81e3178c09885d508f2156a041c5d109e2176a02dc31d0636007c18b81ab07ca0c5c2ea81bd04be0bc418d831d0106016c2168021020212740d585b9091a11ac1b385d90bc20b2c23c813101e206dc1418547069a1ebc0cd85da81e31e6c07885db074206fe41785d0837b020c12f802102021c3c26e85e2823b11ec438410184be0084216831d06360c5c090811d02021ef41dd83a11055020e18d825f0106108c010849d09c20e7c090811903671a741bf851b03c61b22041c25f0042040c04185990725020e081825f00b2008418b81b30c0a191431b85cb067e125c2cc846d0c5a185414785f3034204c423c83af01060afc48483bd0b3d06ce2ef825f00420c5c02c81ab0b3216e42ea84970ba2176c0d0846d067e0efc0988479010506ae12f85d28207097c0108431062e0e6c0d5826b020506ae41b80c71091065e45f8604832718a42fe85eb041218320c2c019003a040443c41838c8e0cfc31c417d8c1a0e343134179868e06f20b8c10907ed01ae071873906be13bc035410386360c74081416b820a132c266831d020105a60c9837882b3073c1bc4151885e184a0a6c4e10e2d052e20d866e828f0c6c0ed412b8ad6196a08fc2a10905045620085dc821710b400f410586361a8a081c1cf01e1037e1de835f0615031621483ba80b3008402a80c500360c740bf805906d6134443c811509a6137427083ff01be001c0a9815904ca056c06a80ab0b32073c1be839b019e180c30382cd0bfd037e02c817f0032027a062c055018a13841ae8831003d031602a8021018a0c5c18d80df07422124076c007003e073c218878681bf0154062831b0042212400f866908620532062c0df00aa0084076826d018a0e84005801f0d4611ec132803f0f9d028e03980a281db05f441d40c5804203b402a801f085e02dc36080a7088a037c076801f004201542178379039a1b040db84d1016e02ac05386a309a61ccc08580e30616040c15e8157057e056c09e802b018a047c2ff40c58ba60c2c19c888d032e150429f85010a66169c06284a909e217d2081c14b027103b602a8021001203b4080883b003d03b621781c906f1037e02a802109c60c3c08a86a30cd1022e406815680ab0154010808b073e037c42480070d9a007c18c8059012a03b206fc23b047e0de2062c0c50c05034e326863b072217da045c08b00aa00841358265057221240698019012a056403680ab08720fea069c01f01be056408081250742073c3c3409f87160562045c0550042079c00e801b10920ae43ff405580aa0084045809f073e))) (q (q (ReplayFast.packedGroup 6 0xc42f087d5115a01e40398281009206244698077029600a42f1803f0ee21b7424f80910b5213442c583ff014d014e02983dd07d9014e029810503a9029e12685d080a70f6c01d884503aa0f541de8077073a11840d480a7074e17942f180530142052a053c47f09da0a9424140538f3e1ae201dc053014e097c01d40a7873600941ed83d500a61992049c0930aea174a04ec177025216b202dc45f0ee61732029c26d108e027402d81d500a6097c010839b05760314213886d016d02761ef88d903aa097c13280210736038415e81f90762038c38e879b018e0a8c053801f06c6027409740e186220c3415b80c5803e038406240c7800e031c0734087801607741508707010e098c12e803e82df12cc17587b0827705bc09d4175800e072c0a6416b858206841ca851482a700cc27d413f853e07c206ec35308d21f1a02ac055019f139c33e405584be0084067805507360a0202ac02504be015403e813f0bbe17841c988db02a6066c0ba80dd0b79054e0d488db0ace1a3c2f284730b09034e3a586490b9e04c4326807701a6060a067c025027e01f412f802100aa05ac0a985b90bb6236c2e980cf0e9601dc32288a5067e06d2067c0cf0bbd05ae012874b027e097c02a807700fa03c4324864d0b9e17dc1cb813102d6060e31d80ed10f905ae0108153873607d4424413f84be166401040cf8806033a06ec6050c12065c06e85048227072c1bc40f181e200942ef848f0bc903c607887810226191a078c01501e1048609080cc807b00f4189828a826b20cc0f1407580ea178a089c4950c4502a624580a8821710ac08540978e1e1c9404a802d023501f608985d300fa060c09f81350e7e09c403b83710db20ea41cf838300fa139433f80970f4e222401680fb02220ffc20a859d01e2176c0d08273075e054c29d816b0d0e0e3430f416b84e201dc0d081db075e0bcc3d281310b8d04fe36c83a90ba104d636c83a90ba20dc42eb8135002a0dc436c839f09ca1c0c13880770bba17942ea85b902620cf43c88303052221ba09ac07d0bb5044e15084e5090104462668095099503ee00f811b084619ba078c5c10b92126431040d9826a0de203dc24501e201ea03bc077041102ee17984f480ef1aa400a80fb0222084c1cd802100161c0c14d84d309ce137406c81130f9601dc09f80ba80ef00c403b411387b606a40ad81130bca05ac10787c9017207420b5c45d08b20ecc1dc83ff01aa05ac2d8851f029216e2109c0fb022207ee0fa81d082231dbc07d40d9822210fc0c480d90bc907d600386fa83931bfc2e840d9822210fc25b88db0352044421f845b08ae116446e80d90b6615cc20485dc81f71f540e484b701f6044421f88db0baa17642e884570ba60a3c17d8459096e00540d486a50b66152414181b7022211b429c85dd0f5e026c0a641c983921e8c07d8015022210fc0e480710bca07d4016881d0e66025408d40fb89ce03ec0fd816f0d29082e26e87028223178408882098ba611b42ed41118d5201f6272873a80e301c41ed82450d1a044403e80ba83f712c425983f10e9107de152880e83eb137426784cd086e07ce11f811a83e3120c24083a909d9079e1c28407044211020f2c3b504720ee20f1c26704ca07861da83bb042607f20e8c26903a1077e26584cd0dea025400f41dd854200cc02241db8bfa170c314846d0262140a0c9c5d109ea177208cc5490a7e1e9c0c981190fb5055e072815683870b0c28b8752820f041c05e4187803a109c3fb41678926126430c80250c15054e09885be82731b4c34486fc822f124c24c80f98bca00942eb40e98976045c25f40a98496136c16186aa81170a74240407b89660b9c3d8402d9166133411f84ce802b059c0e0813902760164018802d00f603e400a808b09620874259408b82ce04ec016813903820164018807b0152002407c801509a6139c26e81c903b61e3c3a58153003203a432c81f507660ffc04584bb0922175a045c4e70bb216cc29f8167027600c40e08059005a01ec09c80a901f213740a9801901d2196400480151016086400d84e503ea0ecc21d818708f60d7c15f84e703b61e3c0e4802b038612440454187901e20320a9c05f06b2061c0a941db827600b40e8c267001101ee0b3807a839313742f241c588da092c19541c38bf61874305828f0661022e2d8855102ce04e4156804b011501ee43287e680e3059c25884b30d1a1a541f8807100f602e447641bd8f4206541be41b389b611a41e3875282eb1d5c2ff416d84b624620b4c4750a960dca0acc491060614e20a6c79b026b212c1be40e382d2038c0ac40418fb20a840204097857e00942708175029501060a6839f0502025c2ec813500b201040c180970f561e3c2f185db0bca174c2ea85d70b3217440d082fd0a7614fc347816c83071394123816709621a6c03d8071011504d62cc809700820e7c23f86db09a617942ea87a70e96176409a888d03520bec35285b30b6215242a18283036e104c4298183036a17320d5c60f0bd21ed4236839507c506a646a85b88303130c084c3030ba9028e16381e4808301041cf809a8083028c08481cb014604240c7804082130e7c08440418e2e13ac1cf80a3035206043d384e109ca134c00282c506be002c44b83bd07d20f9c223803107da20e40648019007e010404c826b0296) (ReplayFast.packedGroup 6 0x19c06385d90bca135c24d827100b60b2c011800d0736018c3fe400d8bb20b2c2f2846b004616c42a18813093609c402d82f50aa20aac10284d7094603d415680650b6e158c2d9857300ce0d2c028807f0316003429381a5052a1bfc0eb82870c7e05ac0ec843480ff0e7402880230b6615cc29f85b10bb2179417a82a9018e135c24d827100b60b2c2358273052a17bc2f98189080a050c1674051804616cc29f85b100ce031c2ec82cb08d609c41d1805104e6018e14087a680a30e8c16585e508d6150c1158812804717642f282f500ce031c26b849b059611ac03f802300a209cc0cc8063058a0552031c5e5073a245a011c5d9018e019c03f834b059611ac0b48023077a02840cc827300a30a542e840238bca0bd424d827100b6135c07484bb097e0b2c235875303861684113854f055a020400b86510a4a14643bb802304f209d40c58203052a0692011c02300c601420b4c4730bc901fe2f282f509ae126c138805b059611ac29d853f0a9e169c40984a308e603d415680650556081425f84bb01d20204113850880cf031c2e885db0bb20b2c2f284d7018e019c2eb81950b4e14fc23581fe80cf05a42f284d7093609c402d82cb08d60bd42ed85d1052a01e429d86910a7e153c2af85a7055a0cb440984a302f601fc07a839d01d2019a0bdc3670bca135c24d827100b60b2c0d9873105ea11cc0bd84110ba214ec03c41698bca135c16585b10a8606540b485d6832b11ac24d827100b60084020893882d3126c138805b0596179426b846b0b62150c0b483ad0946204c07a85b70ac615442d9853f05ea0aac156820500ca065403c85d0832b17b437f83d2818f156424d8108815702ac0f0405d878e11ac2d985b10ad614fc2a48543069e09dc0ca80c6807700ec02e88c30141033e06785e2832f0ffc1bc41958f8a0d02061c477070a15c42c383570186036c2798528832313842d1401d803a134202ec03b00b906161cd8425030a1e6c38e876b107a0ecc43480c882ef133c265817f084205da0bec5eb02fa18a204ec40d0139063e42e84a282371e442f2401d803a006408d41798c5e11a4313417581ca0402045c077011606342f184690bb501ee03b814700f604aa045c175011605e403b81470255022e0458076828f0a7c03e81470e8d06360198873020105e60bc80770742021a0c3c4610cfe22b20c1c2a100ed05e608f807682ef046c00f88d7099d05d608c807682d3059c24f414b806e026440d41438aa2150c03b814b0e2a127c25182ad05560f3c1e68065031a08940068142822b045430840c18bc206242ee84050baa175c2e885d3060603040dd829102d105c62ec80730ba9024e049849e800f1f7c1088006825b114c43a812c82df0eec11b81e082d7122c26b82c30ea6128c15582ad01ea081403283d282a7178c0df85da828714d40f7413586c6063c33c412b801600d203dc4e700f503f60e88195039e08d407e8186824f0f1c2ff4115867a183a088c11105d205ba088c661095d001e00380ae8213166408440d381a612ea084c7d501ad016e422805900b5034e08485d681a306cc09585a6818b1eac03e88da817f023400140b98202039432f8156815f0ed41dc823903f902b62cc8086805b04d40688599015a17541ff85e101a20454012802d102e22b42ef85d70bb217442f180f900e60a4c18284790ac2157c2a4854305061cc40db879b0bb502b6140802d8f6e02bc056820b015e0ffc05684dd02221ccc33f811b09ba005401640ad8c9a02fc1cd83a1015e02b405c803d01e2005406940b9811602ba056c6490c9a02fc1cd80ad067e0efc1d085f7015e01543128127018a021c30440af81721edc05740b9817204d633f81158f6e179205cc0b90bbd03e62eb82c30bc502e6068839b01721764185800b0bb6175c2e8833f018a03b62e98035854200d40a940d18bc2177420085de817f02fc32140b98bc2177c1d08114815f00942f240a3873605d2050c39b06bd01ce17982fb01f100fe12f8020807b097414b848109ce134c2f0803d03ee0284010803f0bc601cc014805384ce074405c890a807f07dc14b848109ce134c2f0867f004200fc03985e2807f074405c80e5007e1e24029843a80e701dc03985dd0bbe1c34190403d80ee0a041c182970902139c269867f01a20164103803d0bc602bc30480ed0146189201ec281052e19fc09a8429084e0dd401e801e815f0a0414b848109ce03441c184d30bc2176c2e9805900e60f1c03b872d0b4e15ac29f80770ba206843dd80af04f104d60e880e5026a1e32068c67f0bca0a04005867f052e1204273805b0b720e0c26985e10bb617442f183c701a2178c03b85a7093e099403940d18ba6068403b856b0a7e14743dd80d1028600dc132804500e61be20b3c3690bb5057e14a872882b30e6c116412f8522056205dc2c1017504a61798713028102be05786d68117139c045405d8dde017208cc10304f504160b381aa8127126c04940e780ee0462071c4d90d41038625b819081b70cf40f340c788d6057a062c46d02d502de23a8178814f11cc0da409188e21d9a03cc46d03fd017e23587f2804f036c4244009804e0022002c00500bd000e001805e80e705c42eb405383aa0792024c6e30ba100fe05c83490f1a221c066402980a600ec0ea83dd07b60f541de867f07da)) (q (ReplayFast.packedGroup 6 0x109c46483bd02d90066095818d0b32051a00ac31f012d004e00285d8802311bc00185b9022e174c01085d705ea0b04071400f80fa178c000825d0ba50016002829d0ef6021c067849b0cfe17942cb859b00e9000e00880030cfe033c2f2849b0002174c0c68087023e0ea403a4003802a01f42f18001000603142e9853d010d000e008803f0bb200442ee80030bbe003c2ea801500fa178c0b880f1028a175c07c80130ba2050414981290a8e150c2a8803d055a0f14030808b031d004e03e85e30002004c2e940158022000c00e85e10bbe17742ec80150bc60f0401f83210032175a00ec015030d006601e8570800b0014067400f84ba003a008c0ad001d000e001800f802a001e2f180058002174a001c00f00220ffc12e825f0bae04043a7806d00de012c00e80030222014c32c84d30bca1d2c3e887df0922034c0f687cd0b61000e00e825d0bc605c412f85d70916003c080806d0e9e01bc00180850096056c00f801107fe058c00284cf0bca1d2c07085b10a861544028803b055d001600781010e9e058c00e825f00da001c037801100320f6410d84ed084a0a8413e8137000a24aa00cc2a1001e0404036825f0fbe1d3c0378003003603cc0038019002209f409b848312560ddc066401d801e0404036825f0e9e01bc0018085000e007c14e833702c6085c10687de8023003c3c68100801f040400e814f04be098405f8011015e023402381e102de20cc35a8053001e0614014400781ca00bc003405389ba044200ec25f0bae00542f1848b04c205cc080825d02ea055c0ad816302ca02e41ff8671024a011c00d808902fe17943a581810b6616c42b985430aa2014400387df003a07b4107820d00a61eac0b882ab05861b940bc8759078e18b402081d302fa0a7c46681ea80a70a7419b40518bae178c24583bd07b20f7410e8217030e1d6425284690dca060c19b40478216195201ec54301161d4a004c0090da5007e3a7806d011e01bc001401d82c606b40818364802f0d1438f40138a7a04fa004c68901210006000800909a619f2004c0090026000401e801d0002007c15284830706011c24d8271000219fc02d80590b7206a42ea874b001217942ed846b078e17440d08291105e06e404e82d505a601440ae8507002e1c8c183805c80a303bc06e830701661422023c5d50bae0b1c000867f0012126c138805b02a5007e00985e0803b00740fb8000803b00241388013000219fc2f28021007a0302009c77d000100362e885d5025e1772004c001054615a424d80010cfe0422002c0cb019a0484091878c8003000400285e0800300240068001000a0074138849b040e00a402981d101ca0d241da81230199003600085d9000a0074006801f0c790036002802d0002176400e800d004a175c23583c1002617bc0c480a88027176426d805f0b4e15cc19040018bb2002413f801d001a00942eb85dd0002004a01dc1ed0fbd000619e800080271f542ed4009800a17642f084db002611ac2ec800d004a175c245801d000a05c444482cb054e1f5449c85d50b4e16ac147853f0a92158c00440138bb2007400281710026178201cc5ef09fa17c2009c2cb03261752004c6b104ea052c1964005801a0e2400684e10e7609c401d87a7003a22240b8800d004a175c2ec80b5008e01442ce8009000a16e2004c16709160b2c235810502621bdc05b850f08ce06ec2b3853b0a9a15542f683d104ea1f1402680b0800b014401d800d09c2009413881770dea001426681f3011e09bc04f400580760034012827104de00ec00684e102ee13240ef8231028a01440b8801d004a175c2ec800501d6004c004802b119e03fc08384528013059c2ce80b504e21e9c24582cb08d6126c13a80e70a7615042a985a70d0e140415684a700720f440328160800b00ec00684e102ee13240ef8231012a01440b38171003a00942eb848b0bb20b2c24d812d033e001405e813c800b00942358271093600ac00480e7000a169c39588ec80a300ec00684e1004a09c435a8415099a025407d823700a20f5c1dd880d04de1f8c3c240518d6a08c411b84e1082a13341db836f01ee04b2023c01d0bb900ee39f800c800311dc24582cb08d6136c0d9815f078e0e1406885a70b52150c19487eb014a15cc2c5810f026606740d1800109e6036c06185350ca2100417b81ef038500762cc8047001a00740c885e0803b176426d843f001a00942eb848b00a2011c02b8281001a09c400e803b0f361c74408813480af0a0400684310076026c06481bc807710fc2ec84db001a00942eb848b0075011e2cc8057001a011c262837b001a09c402b802510ee0a041374057801a011c27084d3004a175c24585d900a30e6c01d40478e2e17642f084db0f2a003401285d709161e8c01dc2cb0bc2176c0af85d0803f069c2f0400d803e1d2c00682650bad007e138800d0bae00840208271018e019c2ec800d0bae008c02c80210736179426b82cb08d6126c016801f01be06a4034401f8bb2179401d817105e209c40638067001a175c011802d00420e6c24d806b00b216e426b805b03ea028c0a681af0d96073410082bd00ae007c086865706020bfc26b82cb08d616c42a1881309460b4407a8508807709c406380670bb200342eb802308d601642f284d7059623ec02385b08047008402c803a801b) (ReplayFast.packedGroup 5 0x403e85590035000600480050faa00040a380188003002400287d50e8e134c005859d0026000c2dc80770042175c2e980010bc613742f282f5014d001600480870042175c2f08005050211fc2e984d30002178c26e800d0bc9001604380070012021c03b800b0bc203c400185b900720e0c04385e1000a002401085d7002617742e980110176179410585d4800b002c0168009000a134c2e985dd0bbe1c0c2ea8171002d002e002800f002a00d43cc84dd0016006601982a1023e001401a800303d2070409e885504f90056007800709ba01c4004807d0e8d003e007818d000e003c0c685d3000616e400980090bca0014062800f0faa0634011807d0bc2124c23985d705ea23f42db856305820722007c00f0bc6000400a8559010e174a00ac00901ad003e00181a90012003c2dc85e509260014062801300fa01ec00c85e108a200842d985b70bae1e3c29f8563014e005408a828f05821bfc09c8275065a174401b802b0132010a007c0030b7217942498005018a00240098703001e13b40d485e1003204c401085d705ea1dfc2d8851f0aa200a432c801505820aac0f680250771005611186008013004c001801500fa002400e83ff005a007c1cd870309a6137413281a90bca175c08d82f50f2616c428f8027109e00a6018813a804f000c2dc8131004b035440686d50291007e1ff807d005a071c001819702260dec0e68265015603f200ec009002a00741cd8299023207ea00ec01500fa178400480150026000c2dc80ad00ee0a0438185990706134c26e85e50cae16c42da85b70aa2162c2b1804904ca175c2e982c105ea124c37f82ad014e01342f6804f06820542004c0090ba9005600a801b8016178c000800501d900561d082990bc60004004859b0bf10026056800700fa17842cc801b0bae02b40098005000600243d1801d018a17442e985db0582005403c85df0a821404041401d80121e8c03e85e10b32006c2eb80ad0026176c2e881c50ba50026056800504fe16643d3807d0bc2006c2eb801300e6000c2dc84d309ba17940d48777001204e42db81b7006e158c00e8099023a09bc06c401d865e0cb416088be803702b401280410bc2179400185b9092600140628077002601cc3bb85b10a86006c2f184ed0002024c3d181268037004c03980250bca11c400185b9000a03143bb85b50b1616cc2a480ad04fe16643d3804100aa155c0ac802704d60a0c14281b1036e00dc0058393003a11ec3e78045003600c412d8659079500764248055004e17842cc8005004a031400981bd0d9e065c1bc88110092)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1812694 : (runProg 6 (evenMask 217) (s1812694,get4 s1812694 0) p1812694).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h84 h91 h96 h105 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u20 := (R (R (R Z4035 u32 32) u84 84) u96 96)
  have u27 := (R (R (R Z4064 u32 32) u91 91) u96 96)
  have u26 := (R u28 (R u27 (R u20 Z1377 20) 27) 28)
  have u12 := (R u28 (R u27 (R u20 Z1383 20) 27) 28)
  have u60 := (R u28 (R u27 (R u20 Z1384 20) 27) 28)
  have u76 := (R (R (R Z4019 u12 12) u32 32) u96 96)
  have u90 := (R (R (R Z4050 u26 26) u32 32) u96 96)
  have u124 := (R (R (R Z4099 u32 32) u60 60) u96 96)
  have good : Claims4 f s1812694 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1905,Z2807,Z4117⟩,⟨(R u7 Z700 7),Z2179,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),(R u7 Z700 7)⟩,⟨(R u70 Z1097 70),Z2392,Z3335,(R u70 Z1097 70)⟩,⟨(R (R Z1581 u91 91) u96 96),(R (R Z2646 u113 113) u123 123),Z3823,(R (R Z1581 u91 91) u96 96)⟩⟩,⟨⟨(R u1 Z370 1),(R u7 Z1965 7),Z2840,Z4135⟩,⟨(R u76 Z778 76),(R u124 (R u76 Z2265 76) 124),Z3180,(R u76 Z778 76)⟩,⟨(R u71 Z1153 71),Z2427,Z3602,(R u71 Z1153 71)⟩,⟨Z1707,(R u124 Z2681 124),Z3873,Z1707⟩⟩,⟨⟨(R (R u76 Z574 76) u92 92),Z2005,Z2880,Z4156⟩,⟨(R u27 (R u20 Z907 20) 27),Z2330,Z3236,(R u27 (R u20 Z907 20) 27)⟩,⟨(R u28 (R u27 Z1330 27) 28),(R u57 Z2496 57),Z3712,(R u28 (R u27 Z1330 27) 28)⟩,⟨(R Z1768 u3 3),Z2755,Z4081,(R Z1768 u3 3)⟩⟩,⟨⟨(R u6 Z635 6),(R u121 (R u105 Z2098 105) 121),(R u57 Z2922 57),(R u6 Z635 6)⟩,⟨Z1043,Z2363,(R u124 Z3295 124),Z1043⟩,⟨(R (R Z1502 u26 26) u32 32),(R (R Z2589 u113 113) u122 122),Z3760,(R (R Z1502 u26 26) u32 32)⟩,⟨Z1828,Z2787,(R (R Z4098 u32 32) u96 96),Z1828⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u6 Z1920 6),Z2813,Z4122⟩,⟨(R u71 Z720 71),(R Z2196 u41 41),(R u57 Z3110 57),(R u71 Z720 71)⟩,⟨(R u70 Z1103 70),Z2404,Z3373,(R u70 Z1103 70)⟩,⟨(R u1 Z1644 1),(R u20 Z2651 20),Z3828,(R u1 Z1644 1)⟩⟩,⟨⟨(R u105 (R u65 Z409 65) 105),(R u7 Z1976 7),Z2845,Z4141⟩,⟨(R u65 Z824 65),Z2276,Z3184,(R u65 Z824 65)⟩,⟨(R u20 Z1170 20),Z2437,Z3644,(R u20 Z1170 20)⟩,⟨Z1730,(R u124 Z2690 124),Z3877,Z1730⟩⟩,⟨⟨(R (R u76 Z579 76) u92 92),Z2023,Z2891,Z4161⟩,⟨(R (R (R Z945 u67 67) u84 84) u91 91),Z2340,Z3257,(R (R (R Z945 u67 67) u84 84) u91 91)⟩,⟨Z1450,(R u57 Z2503 57),Z3719,Z1450⟩,⟨Z1784,Z2765,Z4085,Z1784⟩⟩,⟨⟨(R u6 Z651 6),(R u121 (R u105 Z2106 105) 121),(R u57 Z2951 57),(R u6 Z651 6)⟩,⟨(R Z1053 u69 69),Z2372,Z3304,(R Z1053 u69 69)⟩,⟨Z1516,Z2600,Z3776,Z1516⟩,⟨Z1841,Z2792,Z4103,Z1841⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u70 Z1940 70),Z2829,Z4126⟩,⟨(R u71 Z729 71),Z2225,(R u57 Z3117 57),(R u71 Z729 71)⟩,⟨(R u7 Z1118 7),Z2412,Z3382,(R u7 Z1118 7)⟩,⟨(R u65 Z1673 65),Z2659,Z3835,(R u65 Z1673 65)⟩⟩,⟨⟨(R u90 (R u76 Z459 76) 90),(R u71 Z1993 71),Z2850,Z4146⟩,⟨(R u20 Z849 20),(R u105 Z2307 105),(R (R Z3206 u122 122) u125 125),(R u20 Z849 20)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z2461,Z3654,(R u57 (R u27 Z1229 27) 57)⟩,⟨(R Z1743 u66 66),Z2729,Z3882,(R Z1743 u66 66)⟩⟩,⟨⟨(R Z601 u5 5),Z2045,Z2908,(R Z601 u5 5)⟩,⟨(R u28 (R u20 Z953 20) 28),Z2345,(R (R Z3263 u123 123) u125 125),(R u28 (R u20 Z953 20) 28)⟩,⟨(R (R Z1476 u89 89) u125 125),Z2563,Z3735,(R (R Z1476 u89 89) u125 125)⟩,⟨(R Z1796 u67 67),Z2770,(R (R Z4090 u32 32) u96 96),(R Z1796 u67 67)⟩⟩,⟨⟨(R u70 Z668 70),Z2117,(R u57 Z3011 57),(R u70 Z668 70)⟩,⟨(R u6 Z1074 6),Z2382,Z3318,(R u6 Z1074 6)⟩,⟨(R Z1531 u96 96),Z2618,Z3786,(R Z1531 u96 96)⟩,⟨Z1880,Z2797,Z4108,Z1880⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u70 Z1949 70),Z2836,Z4131⟩,⟨Z739,(R u124 Z2257 124),(R u57 Z3124 57),Z739⟩,⟨(R u71 Z1144 71),Z2421,Z3443,(R u71 Z1144 71)⟩,⟨Z1693,Z2674,Z3854,Z1693⟩⟩,⟨⟨(R u27 Z490 27),(R u71 Z2000 71),Z2856,Z4151⟩,⟨(R u90 Z880 90),(R u105 Z2315 105),Z3219,(R u90 Z880 90)⟩,⟨(R (R (R u90 (R Z1317 u89 89) 90) u92 92) u122 122),Z2485,Z3690,(R (R (R u90 (R Z1317 u89 89) 90) u92 92) u122 122)⟩,⟨Z1751,(R (R Z2751 u113 113) u125 125),(R (R Z4077 u32 32) u96 96),Z1751⟩⟩,⟨⟨Z622,(R Z2060 u72 72),(R u57 Z2915 57),Z622⟩,⟨Z1035,Z2357,Z3272,Z1035⟩,⟨(R (R Z1480 u89 89) u125 125),Z2579,Z3756,(R (R Z1480 u89 89) u125 125)⟩,⟨Z1811,Z2783,(R (R Z4094 u32 32) u96 96),Z1811⟩⟩,⟨⟨(R u70 Z676 70),(R Z2142 u41 41),(R u57 (R u27 Z3015 27) 57),(R u70 Z676 70)⟩,⟨(R u70 Z1089 70),Z2387,Z3327,(R u70 Z1089 70)⟩,⟨Z1550,(R (R Z2641 u113 113) u123 123),Z3801,Z1550⟩,⟨Z1892,Z2803,Z4113,Z1892⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u6 Z1912 6),Z2808,Z4118⟩,⟨(R u7 Z706 7),(R Z2191 u41 41),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),(R u7 Z706 7)⟩,⟨(R u70 Z1099 70),Z2394,Z3337,(R u70 Z1099 70)⟩,⟨(R (R Z1582 u91 91) u96 96),Z2647,Z3824,(R (R Z1582 u91 91) u96 96)⟩⟩,⟨⟨(R u1 Z373 1),(R u7 Z1967 7),Z2841,Z4138⟩,⟨(R (R Z789 u72 72) u96 96),(R u124 Z2266 124),Z3181,(R (R Z789 u72 72) u96 96)⟩,⟨(R u71 Z1155 71),Z2430,Z3613,(R u71 Z1155 71)⟩,⟨Z1710,(R u124 Z2684 124),Z3874,Z1710⟩⟩,⟨⟨(R (R u76 Z576 76) u92 92),Z2011,Z2881,Z4157⟩,⟨(R u27 Z913 27),Z2332,Z3237,(R u27 Z913 27)⟩,⟨(R u27 Z1348 27),(R u57 Z2497 57),Z3713,(R u27 Z1348 27)⟩,⟨Z1775,Z2758,Z4082,Z1775⟩⟩,⟨⟨(R u6 Z638 6),(R u121 (R u105 Z2100 105) 121),(R u57 Z2923 57),(R u6 Z638 6)⟩,⟨Z1045,Z2365,(R u124 Z3296 124),Z1045⟩,⟨(R u90 Z1512 90),(R (R Z2591 u113 113) u122 122),Z3762,(R u90 Z1512 90)⟩,⟨Z1830,Z2788,(R (R Z4100 u32 32) u96 96),Z1830⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R u6 Z1923 6),Z2814,Z4123⟩,⟨(R u71 Z723 71),(R Z2221 u123 123),(R u57 Z3111 57),(R u71 Z723 71)⟩,⟨Z1105,Z2409,Z3375,Z1105⟩,⟨(R u1 Z1647 1),Z2653,Z3829,(R u1 Z1647 1)⟩⟩,⟨⟨Z421,(R u7 Z1978 7),Z2846,Z4142⟩,⟨(R u65 Z830 65),(R Z2297 u41 41),Z3198,(R u65 Z830 65)⟩,⟨Z1193,Z2456,Z3651,Z1193⟩,⟨Z1731,(R Z2696 u84 84),Z3878,Z1731⟩⟩,⟨⟨Z580,Z2028,Z2897,Z4163⟩,⟨(R (R (R Z948 u67 67) u84 84) u91 91),Z2341,(R (R Z3258 u123 123) u125 125),(R (R (R Z948 u67 67) u84 84) u91 91)⟩,⟨Z1457,Z2541,Z3721,Z1457⟩,⟨Z1786,Z2766,Z4086,Z1786⟩⟩,⟨⟨(R u6 Z653 6),(R u121 (R u105 Z2107 105) 121),(R u57 Z2952 57),(R u6 Z653 6)⟩,⟨Z1057,Z2374,(R u124 Z3307 124),Z1057⟩,⟨Z1517,Z2610,Z3778,Z1517⟩,⟨Z1846,Z2793,Z4105,Z1846⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u70 Z1941 70),Z2833,Z4127⟩,⟨(R u71 Z730 71),Z2228,(R u57 Z3118 57),(R u71 Z730 71)⟩,⟨(R u7 Z1127 7),Z2415,Z3384,(R u7 Z1127 7)⟩,⟨(R u65 Z1679 65),(R u20 Z2660 20),Z3837,(R u65 Z1679 65)⟩⟩,⟨⟨(R u90 (R u76 Z463 76) 90),(R u71 Z1994 71),Z2853,Z4147⟩,⟨(R u20 Z858 20),(R u105 Z2309 105),(R (R Z3207 u122 122) u125 125),(R u20 Z858 20)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z2471,Z3656,(R u57 (R u27 Z1232 27) 57)⟩,⟨(R Z1744 u66 66),(R (R Z2747 u113 113) u125 125),Z3883,(R Z1744 u66 66)⟩⟩,⟨⟨Z610,Z2048,Z2909,Z610⟩,⟨(R u28 (R u20 Z962 20) 28),Z2346,Z3264,(R u28 (R u20 Z962 20) 28)⟩,⟨(R (R Z1477 u89 89) u125 125),Z2564,Z3737,(R (R Z1477 u89 89) u125 125)⟩,⟨(R Z1798 u67 67),Z2776,(R (R Z4091 u32 32) u96 96),(R Z1798 u67 67)⟩⟩,⟨⟨(R u70 Z670 70),(R Z2138 u41 41),(R u57 (R u27 Z3012 27) 57),(R u70 Z670 70)⟩,⟨(R u6 Z1076 6),Z2383,Z3319,(R u6 Z1076 6)⟩,⟨Z1534,Z2619,Z3787,Z1534⟩,⟨Z1883,Z2800,Z4109,Z1883⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u70 Z1950 70),Z2837,Z4132⟩,⟨(R (R (R Z760 u8 8) u12 12) u32 32),(R u124 (R u76 Z2259 76) 124),Z3158,(R (R (R Z760 u8 8) u12 12) u32 32)⟩,⟨(R u71 Z1148 71),Z2422,Z3472,(R u71 Z1148 71)⟩,⟨Z1695,(R u124 Z2675 124),Z3861,Z1695⟩⟩,⟨⟨(R u27 Z493 27),(R u71 Z2002 71),Z2857,Z4152⟩,⟨(R u90 Z889 90),(R u105 Z2320 105),Z3232,(R u90 Z889 90)⟩,⟨(R (R (R u90 (R Z1318 u89 89) 90) u92 92) u122 122),Z2486,Z3707,(R (R (R u90 (R Z1318 u89 89) 90) u92 92) u122 122)⟩,⟨Z1754,(R (R Z2752 u113 113) u125 125),Z4078,Z1754⟩⟩,⟨⟨Z625,(R Z2062 u72 72),(R u57 Z2916 57),Z625⟩,⟨Z1037,Z2358,Z3278,Z1037⟩,⟨Z1481,Z2580,Z3757,Z1481⟩,⟨Z1820,Z2784,(R (R Z4095 u32 32) u96 96),Z1820⟩⟩,⟨⟨(R u70 Z677 70),(R u105 Z2150 105),(R u124 Z3095 124),(R u70 Z677 70)⟩,⟨(R u70 Z1091 70),Z2388,Z3328,(R u70 Z1091 70)⟩,⟨(R u27 Z1553 27),(R (R Z2642 u113 113) u123 123),Z3803,(R u27 Z1553 27)⟩,⟨Z1895,Z2804,Z4114,Z1895⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u6 Z1915 6),Z2811,Z4119⟩,⟨(R u71 Z714 71),(R Z2193 u41 41),(R u124 (R (R Z3104 u92 92) u122 122) 124),(R u71 Z714 71)⟩,⟨(R u70 Z1100 70),Z2399,Z3341,(R u70 Z1100 70)⟩,⟨(R (R Z1583 u91 91) u96 96),Z2648,Z3826,(R (R Z1583 u91 91) u96 96)⟩⟩,⟨⟨(R u65 Z396 65),(R u7 Z1971 7),Z2843,Z4139⟩,⟨(R u1 Z800 1),(R u124 (R u76 Z2268 76) 124),Z3182,(R u1 Z800 1)⟩,⟨(R u71 Z1156 71),Z2433,Z3632,(R u71 Z1156 71)⟩,⟨(R Z1716 u2 2),Z2685,Z3875,(R Z1716 u2 2)⟩⟩,⟨⟨(R (R u76 Z577 76) u92 92),Z2016,Z2884,Z4158⟩,⟨(R u27 Z916 27),Z2333,Z3246,(R u27 Z916 27)⟩,⟨Z1428,(R u57 Z2499 57),Z3716,Z1428⟩,⟨Z1778,Z2761,Z4083,Z1778⟩⟩,⟨⟨(R u6 Z641 6),(R u121 (R u105 Z2102 105) 121),(R u57 Z2927 57),(R u6 Z641 6)⟩,⟨Z1048,Z2369,(R u124 Z3301 124),Z1048⟩,⟨(R u90 Z1513 90),(R (R Z2592 u113 113) u122 122),Z3763,(R u90 Z1513 90)⟩,⟨Z1837,Z2790,(R (R Z4101 u32 32) u96 96),Z1837⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u70 Z1935 70),Z2815,Z4124⟩,⟨(R u71 Z726 71),Z2223,(R u57 Z3112 57),(R u71 Z726 71)⟩,⟨Z1110,Z2410,Z3376,Z1110⟩,⟨(R u1 Z1653 1),(R u20 Z2654 20),Z3830,(R u1 Z1653 1)⟩⟩,⟨⟨(R u90 (R u76 Z450 76) 90),(R u71 Z1988 71),Z2847,Z4143⟩,⟨(R (R Z840 u89 89) u113 113),(R Z2299 u41 41),Z3200,(R (R Z840 u89 89) u113 113)⟩,⟨(R (R (R Z1210 u72 72) u84 84) u96 96),Z2458,Z3652,(R (R (R Z1210 u72 72) u84 84) u96 96)⟩,⟨Z1736,Z2700,Z3880,Z1736⟩⟩,⟨⟨Z590,(R Z2033 u8 8),Z2906,Z4164⟩,⟨(R (R (R Z949 u67 67) u84 84) u91 91),Z2342,(R (R Z3259 u123 123) u125 125),(R (R (R Z949 u67 67) u84 84) u91 91)⟩,⟨Z1462,Z2547,Z3722,Z1462⟩,⟨Z1789,Z2767,Z4088,Z1789⟩⟩,⟨⟨(R u70 Z664 70),(R u121 (R u105 Z2109 105) 121),(R u57 Z2954 57),(R u70 Z664 70)⟩,⟨(R u6 Z1067 6),Z2377,(R Z3314 u96 96),(R u6 Z1067 6)⟩,⟨(R u90 Z1525 90),Z2615,Z3780,(R u90 Z1525 90)⟩,⟨Z1852,Z2794,Z4106,Z1852⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u70 Z1944 70),Z2834,Z4128⟩,⟨(R u71 Z732 71),Z2234,(R u57 Z3122 57),(R u71 Z732 71)⟩,⟨(R u7 Z1129 7),Z2416,Z3388,(R u7 Z1129 7)⟩,⟨(R u105 (R u65 Z1681 65) 105),(R u20 Z2663 20),Z3839,(R u105 (R u65 Z1681 65) 105)⟩⟩,⟨⟨(R u90 Z466 90),(R u71 Z1997 71),Z2854,Z4148⟩,⟨(R u90 Z876 90),Z2311,(R (R Z3209 u122 122) u125 125),(R u90 Z876 90)⟩,⟨(R u57 Z1235 57),Z2482,Z3670,(R u57 Z1235 57)⟩,⟨(R Z1745 u66 66),(R (R Z2748 u113 113) u125 125),Z3884,(R Z1745 u66 66)⟩⟩,⟨⟨Z616,Z2051,Z2910,Z616⟩,⟨Z1004,Z2348,Z3266,Z1004⟩,⟨(R Z1478 u125 125),Z2565,Z3739,(R Z1478 u125 125)⟩,⟨Z1800,Z2780,(R (R Z4092 u32 32) u96 96),Z1800⟩⟩,⟨⟨(R u70 Z673 70),(R Z2140 u41 41),(R u57 Z3013 57),(R u70 Z673 70)⟩,⟨(R u6 Z1077 6),Z2385,Z3320,(R u6 Z1077 6)⟩,⟨(R u27 Z1547 27),Z2626,Z3789,(R u27 Z1547 27)⟩,⟨Z1884,Z2801,Z4111,Z1884⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u70 Z1951 70),Z2838,Z4133⟩,⟨Z769,(R u124 Z2261 124),Z3172,Z769⟩,⟨(R u71 Z1150 71),Z2424,Z3575,(R u71 Z1150 71)⟩,⟨Z1701,Z2676,Z3866,Z1701⟩⟩,⟨⟨(R u76 Z507 76),(R u71 Z2003 71),Z2858,Z4153⟩,⟨(R (R Z894 u66 66) u84 84),(R Z2326 u125 125),Z3233,(R (R Z894 u66 66) u84 84)⟩,⟨(R (R (R u90 (R Z1319 u89 89) 90) u92 92) u122 122),(R u57 Z2490 57),Z3708,(R (R (R u90 (R Z1319 u89 89) 90) u92 92) u122 122)⟩,⟨Z1760,Z2753,Z4079,Z1760⟩⟩,⟨⟨(R Z627 u69 69),(R u121 (R u105 Z2093 105) 121),(R u57 Z2918 57),(R Z627 u69 69)⟩,⟨Z1039,Z2359,(R u124 Z3291 124),Z1039⟩,⟨Z1490,Z2583,Z3758,Z1490⟩,⟨Z1826,Z2785,(R (R Z4096 u32 32) u96 96),Z1826⟩⟩,⟨⟨(R u70 Z679 70),(R Z2169 u122 122),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u70 Z679 70)⟩,⟨(R u70 Z1093 70),Z2389,Z3331,(R u70 Z1093 70)⟩,⟨Z1575,(R (R Z2644 u113 113) u123 123),Z3806,Z1575⟩,⟨(R Z1900 u69 69),Z2805,Z4115,(R Z1900 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u6 Z1918 6),Z2812,Z4121⟩,⟨(R u71 Z717 71),(R Z2194 u41 41),(R u57 Z3106 57),(R u71 Z717 71)⟩,⟨(R u70 Z1102 70),Z2401,Z3372,(R u70 Z1102 70)⟩,⟨(R (R Z1585 u91 91) u96 96),Z2650,Z3827,(R (R Z1585 u91 91) u96 96)⟩⟩,⟨⟨(R u105 (R u65 Z403 65) 105),(R u7 Z1974 7),Z2844,Z4140⟩,⟨(R u65 Z821 65),(R u124 (R u76 Z2269 76) 124),Z3183,(R u65 Z821 65)⟩,⟨Z1158,Z2435,Z3641,Z1158⟩,⟨Z1725,(R u124 Z2687 124),Z3876,Z1725⟩⟩,⟨⟨(R (R u76 Z578 76) u92 92),Z2022,Z2887,Z4160⟩,⟨Z937,Z2335,Z3247,Z937⟩,⟨Z1430,(R u57 Z2502 57),Z3718,Z1430⟩,⟨Z1780,Z2764,Z4084,Z1780⟩⟩,⟨⟨(R u6 Z647 6),(R u121 (R u105 Z2104 105) 121),(R u57 (R Z2929 u41 41) 57),(R u6 Z647 6)⟩,⟨(R Z1051 u69 69),Z2371,(R u124 Z3302 124),(R Z1051 u69 69)⟩,⟨(R u90 Z1514 90),Z2594,Z3775,(R u90 Z1514 90)⟩,⟨Z1839,Z2791,Z4102,Z1839⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u70 Z1938 70),Z2817,Z4125⟩,⟨(R u71 Z727 71),Z2224,(R u57 Z3116 57),(R u71 Z727 71)⟩,⟨(R u7 Z1116 7),Z2411,Z3380,(R u7 Z1116 7)⟩,⟨(R u65 Z1670 65),(R u20 Z2657 20),Z3833,(R u65 Z1670 65)⟩⟩,⟨⟨(R u90 Z457 90),(R u71 Z1991 71),Z2849,Z4145⟩,⟨Z845,(R Z2302 u41 41),(R (R Z3205 u122 122) u125 125),Z845⟩,⟨(R (R (R Z1215 u72 72) u84 84) u96 96),Z2460,Z3653,(R (R (R Z1215 u72 72) u84 84) u96 96)⟩,⟨(R Z1741 u66 66),Z2722,Z3881,(R Z1741 u66 66)⟩⟩,⟨⟨Z599,Z2039,Z2907,Z4167⟩,⟨(R u20 Z952 20),Z2343,(R (R Z3260 u123 123) u125 125),(R u20 Z952 20)⟩,⟨Z1468,Z2562,Z3733,Z1468⟩,⟨(R Z1794 u67 67),Z2768,Z4089,(R Z1794 u67 67)⟩⟩,⟨⟨(R u70 Z667 70),(R u105 Z2112 105),(R u57 Z3010 57),(R u70 Z667 70)⟩,⟨(R u6 Z1071 6),Z2381,Z3317,(R u6 Z1071 6)⟩,⟨(R u90 Z1526 90),Z2616,Z3784,(R u90 Z1526 90)⟩,⟨(R Z1875 u5 5),Z2796,Z4107,(R Z1875 u5 5)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u70 Z1947 70),Z2835,Z4130⟩,⟨Z735,(R u124 Z2255 124),(R u57 Z3123 57),Z735⟩,⟨(R u7 Z1130 7),Z2420,Z3390,(R u7 Z1130 7)⟩,⟨(R u105 (R u65 Z1684 65) 105),(R u20 Z2666 20),Z3840,(R u105 (R u65 Z1684 65) 105)⟩⟩,⟨⟨Z474,(R u71 Z1999 71),Z2855,Z4149⟩,⟨Z878,(R u105 Z2313 105),Z3211,Z878⟩,⟨(R u90 Z1312 90),Z2483,Z3689,(R u90 Z1312 90)⟩,⟨Z1746,(R Z2750 u125 125),Z3885,Z1746⟩⟩,⟨⟨Z619,(R Z2059 u72 72),(R u57 Z2914 57),Z619⟩,⟨Z1032,Z2353,Z3267,Z1032⟩,⟨(R (R Z1479 u89 89) u125 125),Z2567,Z3749,(R (R Z1479 u89 89) u125 125)⟩,⟨Z1801,Z2782,(R (R Z4093 u32 32) u96 96),Z1801⟩⟩,⟨⟨(R u70 Z674 70),(R Z2141 u41 41),(R u57 (R u27 Z3014 27) 57),(R u70 Z674 70)⟩,⟨(R u70 Z1086 70),Z2386,Z3321,(R u70 Z1086 70)⟩,⟨Z1549,Z2627,Z3791,Z1549⟩,⟨Z1886,Z2802,Z4112,Z1886⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1952,Z2839,Z4134⟩,⟨(R u76 Z772 76),(R u124 Z2263 124),Z3179,(R u76 Z772 76)⟩,⟨(R u71 Z1152 71),Z2425,Z3591,(R u71 Z1152 71)⟩,⟨Z1705,(R u124 Z2678 124),Z3868,Z1705⟩⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R u71 Z2004 71),Z2859,Z4154⟩,⟨Z898,Z2329,Z3234,Z898⟩,⟨(R (R u90 (R Z1320 u89 89) 90) u122 122),(R u57 Z2493 57),Z3710,(R (R u90 (R Z1320 u89 89) 90) u122 122)⟩,⟨Z1763,Z2754,Z4080,Z1763⟩⟩,⟨⟨(R Z628 u69 69),(R u121 (R u105 Z2096 105) 121),(R u57 Z2920 57),(R Z628 u69 69)⟩,⟨Z1041,Z2361,Z3292,Z1041⟩,⟨Z1491,(R (R Z2588 u113 113) u122 122),Z3759,Z1491⟩,⟨Z1827,Z2786,(R (R Z4097 u32 32) u96 96),Z1827⟩⟩,⟨⟨(R u7 Z688 7),Z2170,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),(R u7 Z688 7)⟩,⟨(R u70 Z1095 70),Z2390,Z3333,(R u70 Z1095 70)⟩,⟨Z1576,(R Z2645 u123 123),Z3817,Z1576⟩,⟨(R Z1901 u69 69),Z2806,Z4116,(R Z1901 u69 69)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1812694 ok1812694)
