import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2475904 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3162431) (lf 1204357) (lf 1204357)) (lf 97318121824421) (lf 106115691372703) (lf 1908841)) (node (node (lf 29139004497941) (lf 12080021521) (lf 29139004497941) (lf 29139004497941)) (lf 7449485359) (lf 8560262142083443753096) (lf 132507057873069)) (node (node (lf 102814874558611) (lf 125356405981236) (lf 102814874558611) (lf 102814874558611)) (lf 34638307581975) (lf 8120901717) (lf 8892402629997261095088)) (node (node (lf 106113677910173) (lf 15436873824) (lf 106113677910173) (lf 106113677910173)) (lf 4501284810151336230954) (lf 8523620447) (lf 140203706269886))) (node (node (node (lf 110512261243017) (lf 3211631) (lf 110512261243017) (lf 110512261243017)) (lf 6789194545579406164104) (lf 35738356260913) (lf 136905372803301)) (node (node (lf 7822122132367603810436) (lf 15301640209) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040583343) (lf 14027432133) (lf 1648386740367253550)) (node (node (lf 6241394717) (lf 136351656640566) (lf 6241394717) (lf 6241394717)) (lf 31339772813337) (lf 136903761928345) (lf 991351)) (node (node (lf 93469629776035) (lf 139653681234026) (lf 93469629776035) (lf 93469629776035)) (lf 33539064504365) (lf 1008928926708908190) (lf 3350935))) (node (node (node (lf 1417373) (lf 1638533) (lf 1417373) (lf 1417373)) (lf 129204361715875) (lf 141300197728441) (lf 67077592154219)) (node (node (lf 819742003801809030) (lf 105563317338136) (lf 819742003801809030) (lf 819742003801809030)) (lf 106114751783081) (lf 1513262256791060496) (lf 140203773452495)) (node (node (lf 2214846491) (lf 123158187999296) (lf 2214846491) (lf 2214846491)) (lf 66524279021593) (lf 122060556427466) (lf 1007707)) (node (lf 125906229469349) (lf 103916399665309) (lf 123710025113761) (lf 3178773))) (node (node (node (lf 1695919) (lf 12483354682) (lf 1695919) (lf 1695919)) (lf 7315365933) (lf 954875284611965060) (lf 62129722712165)) (node (node (lf 119309428007063) (lf 116559507521576) (lf 119309428007063) (lf 119309428007063)) (lf 33538661834789) (lf 6174736469) (lf 508966138500743216)) (node (node (lf 14966579355) (lf 119860995244116) (lf 14966579355) (lf 14966579355)) (lf 136901614280873) (lf 6241820749) (lf 67077457805372)) (node (lf 100617059360931) (lf 69823350956079) (lf 59380608049188) (lf 3227943)))) (node (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (lf 101716705222823) (lf 105015911309487) (lf 66528037642281)) (node (node (lf 1243022086335823893) (lf 12482723857) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 7449468967) (lf 129207314800843) (lf 132507057823917)) (node (node (lf 120407194820755) (lf 136351522422836) (lf 120407194820755) (lf 120407194820755)) (lf 4353710855362368028694) (lf 8120901657) (lf 1007735)) (node (node (lf 106113677893785) (lf 139653010145376) (lf 106113677893785) (lf 106113677893785)) (lf 105016045559979) (lf 6376087583) (lf 141304358904033))) (node (node (node (lf 237585) (lf 3252619) (lf 237585) (lf 237585)) (lf 8560118009301034123400) (lf 292768064398032928) (lf 128108474212521)) (node (node (lf 30238650343447) (lf 15704342545) (lf 30238650343447) (lf 30238650343447)) (lf 62125695688745) (lf 15906480325) (lf 132507192090831)) (node (node (lf 10805813403) (lf 116560715481146) (lf 10805813403) (lf 10805813403)) (lf 66524816023607) (lf 1117012018828214424) (lf 974903)) (node (lf 55528894308389) (lf 35738221977645) (lf 1843297) (lf 3178765))) (node (node (node (lf 253969) (lf 15301910628) (lf 253969) (lf 253969)) (lf 1053937981860438178) (lf 141300197695649) (lf 67077457928234)) (node (node (lf 18143619751945) (lf 123155503644696) (lf 18143619751945) (lf 18143619751945)) (lf 132503030833321) (lf 132505178595533) (lf 8855513644349823500462)) (node (node (lf 2080595991) (lf 131954281152576) (lf 2080595991) (lf 2080595991)) (lf 101717107974297) (lf 122060489179290) (lf 8523833403)) (node (lf 8412526040113556504708) (lf 864795044787683500) (lf 141302345474209) (lf 3162391))) (node (node (node (lf 270353) (lf 14630838362) (lf 270353) (lf 270353)) (lf 15906218155) (lf 8412670172896167501956) (lf 59930565189677)) (node (node (lf 6789122479188201341064) (lf 15436415016) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 270246767524986916) (lf 121510599237781) (lf 141303419363561)) (node (node (lf 8191210140627843104918) (lf 128657088397396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136902151184537) (lf 123709890977997) (lf 572024230805094494)) (node (lf 6715398561535624495238) (lf 69823216705591) (lf 130307766132933) (lf 3260715)))) (node (node (node (node (lf 1351813) (lf 3195229) (lf 1351813) (lf 1351813)) (lf 128105521160359) (lf 140200551866527) (lf 128108608659657)) (node (node (lf 117108257235091) (lf 1638417) (lf 117108257235091) (lf 117108257235091)) (lf 11879702695) (lf 1679437) (lf 1067481769849749676)) (node (node (lf 981871590655615122) (lf 13423263798) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465954168998) (lf 66526963769369) (lf 2040037)) (node (node (lf 7084274890716363292816) (lf 136354743648356) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 104466222637226) (lf 123710025195727) (lf 141303956250817))) (node (node (node (lf 630829) (lf 1089553) (lf 630829) (lf 630829)) (lf 1342104577880981547) (lf 106115691421857) (lf 136904835670185)) (node (node (lf 1252030385236410391) (lf 16643981329) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 62126769446957) (lf 14966989007) (lf 132507192058031)) (node (node (lf 10805813397) (lf 15436562490) (lf 10805813397) (lf 10805813397)) (lf 35737953542169) (lf 549490837760466970) (lf 17249018041)) (node (lf 1315106070263595045) (lf 4362575901) (lf 436900847076180000) (lf 3293453))) (node (node (node (lf 1302673) (lf 16644087928) (lf 1302673) (lf 1302673)) (lf 1417261) (lf 9445602264933595545760) (lf 130307900137643)) (node (node (lf 3246879176145877762056) (lf 131951596797976) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 8855234388183685070992) (lf 123709085556937) (lf 1974385)) (node (node (lf 6375596055) (lf 14631370842) (lf 6375596055) (lf 6375596055)) (lf 136902151184567) (lf 6241869909) (lf 8255283293)) (node (lf 161631296618535) (lf 864795044384964764) (lf 8302034753247350751392) (lf 3277083))) (node (node (node (lf 1319057) (lf 15704580202) (lf 1319057) (lf 1319057)) (lf 12684992677) (lf 128106595131529) (lf 62129722662989)) (node (node (lf 7969822190145161576584) (lf 139649252048936) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 270246767524872212) (lf 121510330671253) (lf 141303419347177)) (node (node (lf 53330676293663) (lf 123159932829786) (lf 53330676293663) (lf 53330676293663)) (lf 9150449853405433594008) (lf 123709890928845) (lf 141304358887647)) (node (lf 1384489) (lf 69823216672799) (lf 1062977070777794724) (lf 3309873)))) (node (node (node (node (lf 1368199) (lf 3342687) (lf 1368199) (lf 1368199)) (lf 128104447385737) (lf 9371810785588751483038) (lf 132506789404841)) (node (node (lf 99516339658901) (lf 14630469649) (lf 99516339658901) (lf 99516339658901)) (lf 12819226795) (lf 14027432139) (lf 62129856929839)) (node (node (lf 4093878299) (lf 125356540198966) (lf 4093878299) (lf 4093878299)) (lf 104465886920854) (lf 119311307448473) (lf 1876149)) (node (node (lf 8265006124671490523280) (lf 16644882552) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 104466155389082) (lf 140202833862815) (lf 1157564758855909568))) (node (node (node (lf 1679505) (lf 12080685108) (lf 1679505) (lf 1679505)) (lf 102815948431523) (lf 106115691323553) (lf 9150634525732254580904)) (node (node (lf 100615985488019) (lf 92369177608216) (lf 100615985488019) (lf 100615985488019)) (lf 91882494649641645356941328) (lf 16040845519) (lf 131407411994831)) (node (node (lf 14832345237) (lf 139650460008506) (lf 14832345237) (lf 14832345237)) (lf 66524279119897) (lf 122610379350219) (lf 141303956185273)) (node (lf 99517413499043) (lf 106115557187765) (lf 123710025212121) (lf 3244303))) (node (node (node (lf 1433735) (lf 10201653272) (lf 1433735) (lf 1433735)) (lf 4094042157) (lf 117111747322053) (lf 1071986469458493610)) (node (node (lf 88520954929289) (lf 100066832859176) (lf 88520954929289) (lf 88520954929289)) (lf 3959857203) (lf 8265082710607389065360) (lf 508967238281003088)) (node (node (lf 12819112095) (lf 15705112682) (lf 12819112095) (lf 12819112095)) (lf 106115288703145) (lf 6510321749) (lf 8188166236)) (node (lf 127004935774371) (lf 69823350956091) (lf 9445746396616225063072) (lf 3195173))) (node (node (node (lf 10403094675) (lf 10200743953) (lf 10403094675) (lf 10403094675)) (lf 1433647) (lf 972891882211803272) (lf 7315693613)) (node (node (lf 1270064574955225115) (lf 13423247412) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 846777897163456660) (lf 778263) (lf 141303419314353)) (node (node (lf 87045020344130017658339344) (lf 131956025983066) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1531963) (lf 1826911) (lf 140754603065566)) (node (lf 31339370061861) (lf 106115691405487) (lf 130857454854310) (lf 3309881))))) (node (node (node (node (node (lf 1335429) (lf 3277119) (lf 1335429) (lf 1335429)) (lf 101716168335525) (lf 140200686117047) (lf 66528037642341)) (node (node (lf 46731190542357) (lf 12080783412) (lf 46731190542357) (lf 46731190542357)) (lf 4228243499) (lf 120410416455883) (lf 130307900350669)) (node (node (lf 120407060603027) (lf 15436513332) (lf 120407060603027) (lf 120407060603027)) (lf 4353710855362368127014) (lf 5973385241) (lf 9445818464107209818288)) (node (node (lf 106113677910169) (lf 128657893703776) (lf 106113677910169) (lf 106113677910169)) (lf 4501284810151336230938) (lf 6510338079) (lf 141304358969585))) (node (node (node (lf 6198790635083801870468) (lf 3285391) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560118009301034123428) (lf 35738356260897) (lf 132506789388489)) (node (node (lf 7822230220957683957892) (lf 15302008932) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8781505959783715651750) (lf 14832771277) (lf 1648386740300103726)) (node (node (lf 4093878293) (lf 139650191573046) (lf 4093878293) (lf 4093878293)) (lf 66524279136309) (lf 1117015867454554312) (lf 8121147447)) (node (node (lf 1351717) (lf 136355548954736) (lf 1351717) (lf 1351717)) (lf 4094124085) (lf 1144037465621479582) (lf 3178761))) (node (node (node (lf 1679517) (lf 14228168788) (lf 1679517) (lf 1679517)) (lf 129205167055019) (lf 106115557105825) (lf 549499634927362090)) (node (node (lf 819742003734659206) (lf 13423018008) (lf 819742003734659206) (lf 819742003734659206)) (lf 132503030849705) (lf 1513271052884082704) (lf 140203773452463)) (node (node (lf 2214846487) (lf 125357211287616) (lf 2214846487) (lf 2214846487)) (lf 94298575369917379513745432) (lf 122060556427418) (lf 1007675)) (node (lf 6641602578041397330052) (lf 106115557138605) (lf 141302345490593) (lf 3195157))) (node (node (node (lf 927837191354318982) (lf 12886007872) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879686315) (lf 1026932878649892996) (lf 7584194667)) (node (node (lf 88520954912905) (lf 119858042454056) (lf 88520954912905) (lf 88520954912905)) (lf 33538661834773) (lf 50583441154068) (lf 132507192107241)) (node (node (lf 12819095703) (lf 123159530176596) (lf 12819095703) (lf 12819095703)) (lf 136901614280857) (lf 6241820701) (lf 7248511036)) (node (lf 127005338427555) (lf 69823350956063) (lf 6980149284) (lf 3309863)))) (node (node (node (node (lf 89070240841860) (lf 3211601) (lf 89070240841860) (lf 89070240841860)) (lf 97318121824393) (lf 105015911309471) (lf 1621357445551783976)) (node (node (lf 1243039678521868309) (lf 12483436602) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 7449600047) (lf 119860593524939) (lf 1080994218402152652)) (node (node (lf 120409073901723) (lf 139650057355316) (lf 120409073901723) (lf 120409073901723)) (lf 4353710854812276670486) (lf 66526963769429) (lf 974899)) (node (node (lf 123705863938201) (lf 15436906596) (lf 123705863938201) (lf 123705863938201)) (lf 105016045559963) (lf 69825364451359) (lf 141304358904001))) (node (node (node (lf 368657) (lf 3187075) (lf 368657) (lf 368657)) (lf 8560118009301034107016) (lf 292766964886405152) (lf 136905372803273)) (node (node (lf 2080579607) (lf 15704662122) (lf 2080579607) (lf 2080579607)) (lf 62126769446959) (lf 15906611405) (lf 132507192090799)) (node (node (lf 10537361557) (lf 119859250413626) (lf 10537361557) (lf 10537361557)) (lf 66524279136297) (lf 1117015867454455960) (lf 2039929)) (node (lf 55528894341157) (lf 35738221977629) (lf 53332690051153) (lf 3195149))) (node (node (node (lf 385041) (lf 1884293) (lf 385041) (lf 385041)) (lf 1053944579064430763) (lf 141300197630113) (lf 67077592145962)) (node (node (lf 3246879176145877778452) (lf 125354526933016) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 132504104607917) (lf 123709085573321) (lf 9372026984762365821102)) (node (node (lf 4228112411) (lf 136352327729216) (lf 4228112411) (lf 4228112411)) (lf 136901614297269) (lf 1810525) (lf 8255266907)) (node (lf 8412526040113757855876) (lf 864795044787683484) (lf 123709622460577) (lf 3277079))) (node (node (node (lf 401425) (lf 15033491552) (lf 401425) (lf 401425)) (lf 11879686309) (lf 119311039013061) (lf 7315742797)) (node (node (lf 7969714099905612644488) (lf 128654135607336) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 270246767524986900) (lf 14564368581) (lf 132507192074417)) (node (node (lf 1318945) (lf 131955623329876) (lf 1318945) (lf 1318945)) (lf 136901614182553) (lf 123709890977949) (lf 572024230805094462)) (node (lf 8486285992611741450374) (lf 69823216705583) (lf 15638241477) (lf 3309867)))) (node (node (node (node (lf 1613957) (lf 3277149) (lf 1613957) (lf 1613957)) (lf 128104447402121) (lf 140200551833775) (lf 128108608659625)) (node (node (lf 99516339626131) (lf 1638545) (lf 99516339626131) (lf 99516339626131)) (lf 12819243183) (lf 6241787981) (lf 1080994217999302828)) (node (node (lf 981886983952629915) (lf 116560447045686) (lf 981886983952629915) (lf 981886983952629915)) (lf 104465954168982) (lf 123709622493385) (lf 2040021)) (node (node (lf 8264866511433774596240) (lf 139653278580836) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 104466222637210) (lf 140202833862875) (lf 141303956119745))) (node (node (node (lf 1207006484530167824) (lf 1187973) (lf 1207006484530167824) (lf 1207006484530167824)) (lf 1342130966160048171) (lf 141300197744829) (lf 9150666052579048063176)) (node (node (lf 87421443301523) (lf 16644186232) (lf 87421443301523) (lf 87421443301523)) (lf 62126769446953) (lf 16040730831) (lf 140203907735759)) (node (node (lf 12684894365) (lf 128655343566906) (lf 12684894365) (lf 12684894365)) (lf 66524816023605) (lf 549490837760466970) (lf 16712016089)) (node (lf 95119098552483) (lf 4094074925) (lf 436900847076114464) (lf 3326221))) (node (node (node (lf 1433745) (lf 17046741118) (lf 1433745) (lf 1433745)) (lf 4094009387) (lf 9445602264933595480224) (lf 131407411765419)) (node (node (lf 84122774184073) (lf 136349643374616) (lf 84122774184073) (lf 84122774184073)) (lf 8855301943827497320592) (lf 132505178579145) (lf 62129856946257)) (node (node (lf 6375858207) (lf 15034024032) (lf 6375858207) (lf 6375858207)) (lf 101717107875993) (lf 6241869901) (lf 8255283261)) (node (lf 161631833538599) (lf 1564735) (lf 9445746397716005191840) (lf 3178785))) (node (node (node (lf 1450129) (lf 16107233392) (lf 1450129) (lf 1450129)) (lf 15906218149) (lf 128107668971721) (lf 7584194637)) (node (node (lf 7969822190145161560200) (lf 100067638165556) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12685090997) (lf 14832803989) (lf 132507057856689)) (node (node (lf 35736342732825) (lf 125358956118106) (lf 35736342732825) (lf 35736342732825)) (lf 9150418326558640242840) (lf 123709890928797) (lf 141304358887615)) (node (lf 26940786663461) (lf 96111964126363120197550110) (lf 131407277777063) (lf 3162419)))) (node (node (node (node (lf 1122313) (lf 3342697) (lf 1122313) (lf 1122313)) (lf 101716705222793) (lf 9371810785588483047582) (lf 136904835915977)) (node (node (lf 117108525703317) (lf 14630920282) (lf 117108525703317) (lf 117108525703317)) (lf 16040452267) (lf 13758980293) (lf 69826572574767)) (node (node (lf 6241361947) (lf 15436529718) (lf 6241361947) (lf 6241361947)) (lf 1515577) (lf 136904298930377) (lf 1745077)) (node (node (lf 11208532131) (lf 17047535742) (lf 11208532131) (lf 11208532131)) (lf 1548349) (lf 140202699612367) (lf 1157564758855778496))) (node (node (node (lf 1286277) (lf 12214902838) (lf 1286277) (lf 1286277)) (lf 129204227498147) (lf 141300197744817) (lf 9150666052579047833768)) (node (node (lf 6715326495144419672198) (lf 98966247473176) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 97318524526761) (lf 1071978771065200842) (lf 131407411994799)) (node (node (lf 14832607389) (lf 13423345728) (lf 14832607389) (lf 14832607389)) (lf 35737953443865) (lf 122610379350171) (lf 1153058409375531192)) (node (lf 125905692565667) (lf 106115557187757) (lf 141302345490653) (lf 3260687))) (node (node (node (lf 1695879) (lf 11275395112) (lf 1695879) (lf 1695879)) (lf 7315267629) (lf 125907840344261) (lf 129758144315562)) (node (node (lf 101715631349911) (lf 102265856147496) (lf 101715631349911) (lf 101715631349911)) (lf 3959873587) (lf 8855378520966094717072) (lf 508967238281003056)) (node (node (lf 14966595743) (lf 16107765872) (lf 14966595743) (lf 14966595743)) (lf 106115288703129) (lf 53332555767837) (lf 8188166204)) (node (lf 100617059377319) (lf 35738356211759) (lf 1876069) (lf 3227941))) (node (node (node (lf 10403111059) (lf 10201735192) (lf 10403111059) (lf 10403111059)) (lf 3288719403) (lf 1044949476249731208) (lf 110016382146554406048989228)) (node (node (lf 87421711769747) (lf 116560312827956) (lf 87421711769747) (lf 87421711769747)) (lf 1499191) (lf 64877494992918) (lf 132506789224625)) (node (node (lf 87046200935750735069642768) (lf 136354072559706) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 34638710399027) (lf 6510338139) (lf 140754603065534)) (node (lf 3837174995301750325284) (lf 106115691405471) (lf 15571148966) (lf 3178813))))) (node (node (node (node (node (lf 1204359) (lf 3309887) (lf 1204359) (lf 1204359)) (lf 92919941079177) (lf 140200686117039) (lf 62129454227497)) (node (node (lf 46732801155093) (lf 12214255633) (lf 46732801155093) (lf 46732801155093)) (lf 7449468971) (lf 129206509478091) (lf 130307900350637)) (node (node (lf 120409073885339) (lf 128654940913716) (lf 120409073885339) (lf 120409073885339)) (lf 4353710855362368126998) (lf 8120967257) (lf 9445818464106941382832)) (node (node (lf 123705863954585) (lf 131956428636256) (lf 123705863954585) (lf 123705863954585)) (lf 4501275802401721630746) (lf 69825498701855) (lf 141304358969569))) (node (node (node (lf 7379382255801213173892) (lf 3309935) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560081976655523119240) (lf 292768064666533936) (lf 132506789388457)) (node (node (lf 7822230220957885309060) (lf 1884177) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1450033) (lf 15906513101) (lf 132507192090855)) (node (node (lf 6241361941) (lf 105565599039546) (lf 6241361941) (lf 6241361941)) (lf 35737953558569) (lf 1008925627771322520) (lf 1040503)) (node (node (lf 29140078370853) (lf 139654083887216) (lf 29140078370853) (lf 29140078370853)) (lf 4094124077) (lf 1144037465621381278) (lf 3211529))) (node (node (node (lf 1679533) (lf 14630821978) (lf 1679533) (lf 1679533)) (lf 129205167022243) (lf 141300197728433) (lf 60480388161578)) (node (node (lf 1253401) (lf 116558433779736) (lf 1253401) (lf 1253401)) (lf 132504104607919) (lf 114912858317001) (lf 9372026984762366017742)) (node (node (lf 4228128799) (lf 15436611648) (lf 4228128799) (lf 4228128799)) (lf 106115288719541) (lf 999920078253801626) (lf 8523833451)) (node (lf 8412490009117514285188) (lf 106115557138589) (lf 141302345474257) (lf 3227925))) (node (node (node (lf 1187857) (lf 1638535) (lf 1187857) (lf 1187857)) (lf 11611234469) (lf 1026937276696404100) (lf 7315742821)) (node (node (lf 101715094446217) (lf 123156577386536) (lf 101715094446217) (lf 101715094446217)) (lf 29140480991253) (lf 5906276372) (lf 141303419363565)) (node (node (lf 14966579351) (lf 125358553464916) (lf 14966579351) (lf 14966579351)) (lf 106115288604825) (lf 105180088500219139439820828) (lf 2089087)) (node (lf 127005875298467) (lf 34638576148527) (lf 7248584740) (lf 3162411)))) (node (node (node (node (lf 1122437) (lf 3342673) (lf 1122437) (lf 1122437)) (lf 128104984289447) (lf 140200551866551) (lf 132506789404901)) (node (node (lf 86321931657363) (lf 12885426193) (lf 86321931657363) (lf 86321931657363)) (lf 4058562945784431853606) (lf 128656686547147) (lf 1080994218402152620)) (node (node (lf 120409073868947) (lf 102266795671606) (lf 120409073868947) (lf 120409073868947)) (lf 105015777091751) (lf 53332287332377) (lf 1007667)) (node (node (lf 123708011454621) (lf 128658162139236) (lf 123708011454621) (lf 123708011454621)) (lf 103916399583387) (lf 8523603999) (lf 141304358772929))) (node (node (node (lf 630801) (lf 3219847) (lf 630801) (lf 630801)) (lf 1400875) (lf 106115691421881) (lf 136905372803241)) (node (node (lf 3691192343) (lf 16107044881) (lf 3691192343) (lf 3691192343)) (lf 35737416605737) (lf 8707854109071898132676) (lf 140203907735783)) (node (node (lf 12684861595) (lf 123157785346106) (lf 12684861595) (lf 12684861595)) (lf 66524279136281) (lf 1794139) (lf 17249018089)) (node (lf 1315079681447624741) (lf 4362575925) (lf 53332690051105) (lf 3244301))) (node (node (node (lf 385055) (lf 15704563818) (lf 385055) (lf 385055)) (lf 1053944578930204834) (lf 7121298999747529801888) (lf 131407546245323)) (node (node (lf 3246879172297385738248) (lf 15436283928) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 132504104607913) (lf 132505178595529) (lf 9372026984762097385646)) (node (node (lf 6375596059) (lf 139650862661696) (lf 6375596059) (lf 6375596059)) (lf 106115288719529) (lf 53332555817045) (lf 8255266875)) (node (lf 1368103) (lf 864795044787617948) (lf 141302345441441) (lf 3162395))) (node (node (node (lf 663569) (lf 15301927012) (lf 663569) (lf 663569)) (lf 12685025453) (lf 128107132035269) (lf 7315742765)) (node (node (lf 7969822190145161576596) (lf 131952670539816) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 252230719546621972) (lf 14564368533) (lf 141303419363537)) (node (node (lf 35736342749209) (lf 136353669906516) (lf 35736342749209) (lf 35736342749209)) (lf 7084382990303170461848) (lf 121510733455565) (lf 572024230804963390)) (node (lf 8486322024707362447494) (lf 69823216705567) (lf 15638241445) (lf 3178801)))) (node (node (node (node (lf 1122439) (lf 3162463) (lf 1122439) (lf 1122439)) (lf 128104984289445) (lf 140200551833759) (lf 136905372803303)) (node (node (lf 117108525670547) (lf 14227767313) (lf 117108525670547) (lf 117108525670547)) (lf 16040468655) (lf 7315529805) (lf 1957999)) (node (node (lf 1286173) (lf 119858981978166) (lf 1286173) (lf 1286173)) (lf 101167352037526) (lf 123709622493337) (lf 2039989)) (node (node (lf 8265006124671624773776) (lf 15705358442) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 855787295844155546) (lf 123710025195679) (lf 141303419248833))) (node (node (node (lf 1286289) (lf 10201636888) (lf 1286289) (lf 1286289)) (lf 102816082665643) (lf 106115691389089) (lf 9150666052579048063144)) (node (node (lf 100615582834835) (lf 17046683665) (lf 100615582834835) (lf 100615582834835)) (lf 91880723694654925561987088) (lf 14966972619) (lf 140203907735727)) (node (node (lf 14832378013) (lf 131953878499386) (lf 14832378013) (lf 14832378013)) (lf 31339638497305) (lf 67076384055322) (lf 16712016057)) (node (lf 99517145063587) (lf 4094074909) (lf 436900846807679008) (lf 3162383))) (node (node (node (lf 1695889) (lf 1105937) (lf 1695889) (lf 1695889)) (lf 7315234859) (lf 9445602264933327044768) (lf 130857723322570)) (node (node (lf 101715094462613) (lf 139648178307096) (lf 101715094462613) (lf 101715094462613)) (lf 8855301943827497287824) (lf 132506252353741) (lf 62129856946225)) (node (node (lf 10805829787) (lf 15302459492) (lf 10805829787) (lf 10805829787)) (lf 136901614297257) (lf 6241869853) (lf 8255152189)) (node (lf 96218610196643) (lf 35738356244535) (lf 9445746397716005126304) (lf 3211553))) (node (node (node (lf 1712273) (lf 16644104312) (lf 1712273) (lf 1712273)) (lf 15906349229) (lf 119311039013001) (lf 7584194605)) (node (node (lf 1269787) (lf 102266661453876) (lf 1269787) (lf 1269787)) (lf 12685058213) (lf 14295802005) (lf 141303419347121)) (node (node (lf 53330676293661) (lf 15436824666) (lf 53330676293661) (lf 53330676293661)) (lf 9150449853405433495704) (lf 995415378645057692) (lf 141304358756543)) (node (lf 26940786663433) (lf 96114251527134608856825886) (lf 15973810407) (lf 3227955)))) (node (node (node (node (lf 145137145610249) (lf 3342701) (lf 145137145610249) (lf 145137145610249)) (lf 128105521225897) (lf 9371806279240076607646) (lf 136904835915945)) (node (node (lf 117110136316053) (lf 15033171985) (lf 117110136316053) (lf 117110136316053)) (lf 12819226791) (lf 14832738507) (lf 69826438324271)) (node (node (lf 2214830101) (lf 128655075131446) (lf 2214830101) (lf 2214830101)) (lf 35737953558581) (lf 123709622395033) (lf 136354744402100)) (node (node (lf 11476967587) (lf 131957099724906) (lf 11476967587) (lf 11476967587)) (lf 35738222026805) (lf 140202699612319) (lf 1157561459784024256))) (node (node (node (lf 1417349) (lf 12483338298) (lf 1417349) (lf 1417349)) (lf 129205167038635) (lf 141300197744801) (lf 9150666052578913616040)) (node (node (lf 711652314142883974) (lf 100065759117336) (lf 711652314142883974) (lf 711652314142883974)) (lf 106114751783085) (lf 1712209) (lf 140203773485263)) (node (node (lf 8117414157133615939732) (lf 116561118134336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524816023593) (lf 121510733373595) (lf 1040507)) (node (lf 99517413531813) (lf 106115557187741) (lf 141302345490649) (lf 3293455))) (node (node (node (lf 1433759) (lf 12080701492) (lf 1433759) (lf 1433759)) (lf 4094009381) (lf 125908377215173) (lf 130857655943338)) (node (node (lf 119307817394327) (lf 105564391079976) (lf 119307817394327) (lf 119307817394327)) (lf 1378133375436881971) (lf 8855446076609906966672) (lf 508967238280806448)) (node (node (lf 10671579287) (lf 16644636792) (lf 10671579287) (lf 10671579287)) (lf 136902151184565) (lf 6510321741) (lf 8188035132)) (node (lf 127005338443943) (lf 35738356211743) (lf 7248609381) (lf 3309861))) (node (node (node (lf 84672462880915) (lf 11274616849) (lf 84672462880915) (lf 84672462880915)) (lf 3288719399) (lf 1044953874296242312) (lf 132507057873125)) (node (node (lf 102815008792731) (lf 119858847760436) (lf 102815008792731) (lf 102815008792731)) (lf 34638441930775) (lf 1777753) (lf 9445818464107210014928)) (node (node (lf 87046201075363972919820304) (lf 139652607492186) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 34638710399019) (lf 69825498701915) (lf 140754602934462)) (node (lf 3837174995301750325256) (lf 140200686117051) (lf 130857454854310) (lf 3195197))))) (node (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (lf 128104447402149) (lf 140200686117023) (lf 66527500738601)) (node (node (lf 46732801187861) (lf 12215001142) (lf 46732801187861) (lf 46732801187861)) (lf 4228243495) (lf 129207314784459) (lf 132507057823949)) (node (node (lf 102815008776339) (lf 131953475846196) (lf 102815008776339) (lf 102815008776339)) (lf 4353683833214512447510) (lf 6510288921) (lf 9445818463007429755056)) (node (node (lf 123708011454623) (lf 136354475212896) (lf 123708011454623) (lf 123708011454623)) (lf 4501284809600976371738) (lf 8523604059) (lf 141304358969537))) (node (node (node (lf 7379454313395251101828) (lf 3342703) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118005452542083208) (lf 292768064666533920) (lf 136904835899593)) (node (node (lf 1237015) (lf 1884305) (lf 1237015) (lf 1237015)) (lf 35737416622121) (lf 14832738501) (lf 140203907735787)) (node (node (lf 6241624093) (lf 13423296570) (lf 6241624093) (lf 6241624093)) (lf 35737953558553) (lf 1117015867454554264) (lf 8523800631)) (node (node (lf 55528357437477) (lf 139654620758136) (lf 55528357437477) (lf 55528357437477)) (lf 4094124061) (lf 1144036915530023070) (lf 3227913))) (node (node (node (lf 918828892453732484) (lf 15033475168) (lf 918828892453732484) (lf 918828892453732484)) (lf 837765199746654370) (lf 141300197728417) (lf 549499634927362090)) (node (node (lf 18143619768341) (lf 119856968712216) (lf 18143619768341) (lf 18143619768341)) (lf 106114751766697) (lf 123709085573325) (lf 9372026984762366017710)) (node (node (lf 6375612447) (lf 128655746220096) (lf 6375612447) (lf 6375612447)) (lf 101717107974313) (lf 120960977551514) (lf 8523833435)) (node (lf 8412526037914533249156) (lf 7084401006900703232156) (lf 123709890896033) (lf 3277077))) (node (node (node (lf 139273) (lf 14228185172) (lf 139273) (lf 139273)) (lf 12684992683) (lf 1026937276964839556) (lf 59930565189709)) (node (node (lf 101715631349897) (lf 125355600674856) (lf 101715631349897) (lf 101715631349897)) (lf 33538930286613) (lf 14832836821) (lf 132507192107217)) (node (node (lf 14966841503) (lf 15436775508) (lf 14966841503) (lf 14966841503)) (lf 136902151184553) (lf 123709890978005) (lf 69826438225983)) (node (lf 127005875364007) (lf 34638576148511) (lf 15906709733) (lf 3195179)))) (node (node (node (node (lf 1220741) (lf 3178845) (lf 1220741) (lf 1220741)) (lf 101716168335497) (lf 140200551866543) (lf 136904835916005)) (node (node (lf 99516071190675) (lf 12886089792) (lf 99516071190675) (lf 99516071190675)) (lf 11879702699) (lf 128657491869899) (lf 1080994218401956012)) (node (node (lf 837756402579759250) (lf 105565330604086) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642742935) (lf 66526426865689) (lf 8188248114)) (node (node (lf 123708011454617) (lf 131956697071716) (lf 123708011454617) (lf 123708011454617)) (lf 105015911211163) (lf 12913288357932669026334) (lf 141303956250849))) (node (node (node (lf 630813) (lf 1106053) (lf 630813) (lf 630813)) (lf 58827831894059) (lf 106115691421873) (lf 132506789159081)) (node (node (lf 3691241495) (lf 16107315312) (lf 3691241495) (lf 3691241495)) (lf 62125695672361) (lf 14027448523) (lf 132507192058063)) (node (node (lf 14832345243) (lf 125356808634426) (lf 14832345243) (lf 14832345243)) (lf 35737953542185) (lf 67076518281307) (lf 17249018073)) (node (lf 1315106069726691365) (lf 4362575917) (lf 436900847076180048) (lf 3260685))) (node (node (node (lf 148437157003280) (lf 16107217008) (lf 148437157003280) (lf 148437157003280)) (lf 1053944579064422562) (lf 9445602264933595545776) (lf 131407546245291)) (node (node (lf 3246879176145877778440) (lf 128653061865496) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 7084346957107568115856) (lf 132506252353743) (lf 9372022478413690945710)) (node (node (lf 4228112407) (lf 14228717652) (lf 4228112407) (lf 4228112407)) (lf 106115288719513) (lf 6510321755) (lf 8255135803)) (node (lf 30239724216359) (lf 851282596235411612) (lf 9445746397716005191888) (lf 3195163))) (node (node (node (lf 1187977) (lf 1884295) (lf 1187977) (lf 1187977)) (lf 15906250925) (lf 128107668906181) (lf 7584194661)) (node (node (lf 7969822186296669536392) (lf 136350717116456) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 270245118056103956) (lf 14832804037) (lf 132507191877809)) (node (node (lf 53328528793625) (lf 139652204838996) (lf 53328528793625) (lf 53328528793625)) (lf 9150449853405433594024) (lf 121510733455517) (lf 572022031244836926)) (node (lf 8486322024707295297670) (lf 69823216672815) (lf 128108474179749) (lf 3211569)))) (node (node (node (node (lf 1237127) (lf 3318163) (lf 1237127) (lf 1237127)) (lf 128105521160357) (lf 7084410014100092207262) (lf 132506789404873)) (node (node (lf 117110136283283) (lf 14228267092) (lf 117110136283283) (lf 117110136283283)) (lf 11745452199) (lf 7315628109) (lf 69826572574827)) (node (node (lf 2214830107) (lf 123157516910646) (lf 2214830107) (lf 2214830107)) (lf 855785096552431766) (lf 136903762026697) (lf 1876181)) (node (node (lf 8265006124671624741008) (lf 16108011632) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 103366643761306) (lf 140202833862863) (lf 1157564758855909600))) (node (node (node (lf 1417361) (lf 11275378728) (lf 1417361) (lf 1417361)) (lf 129204361732267) (lf 141300197744825) (lf 8855486620552901755048)) (node (node (lf 100615985504407) (lf 17046839422) (lf 100615985504407) (lf 100615985504407)) (lf 91882494649641645491191824) (lf 16040714443) (lf 140203773485287)) (node (node (lf 12684861589) (lf 136351925076026) (lf 12684861589) (lf 12684861589)) (lf 66524279119913) (lf 67076518273050) (lf 16711884985)) (node (lf 125905424130211) (lf 95507501207548606221221916) (lf 436899747296051232) (lf 3211535))) (node (node (node (lf 1302663) (lf 1187975) (lf 1302663) (lf 1302663)) (lf 3288703013) (lf 9445602263833815416992) (lf 130857723322538)) (node (node (lf 119307280507029) (lf 98967321215016) (lf 119307280507029) (lf 119307280507029)) (lf 3691421747) (lf 132506252353737) (lf 62129856716849)) (node (node (lf 10805829783) (lf 1884360) (lf 10805829783) (lf 10805829783)) (lf 136901614297241) (lf 53332555767885) (lf 7315628093)) (node (lf 100616656707747) (lf 35738356244511) (lf 9445746397715736690848) (lf 3277089))) (node (node (node (lf 10134659219) (lf 17046757502) (lf 10134659219) (lf 10134659219)) (lf 8707709976289488486564) (lf 1044953874766045380) (lf 7315693645)) (node (node (lf 1270046982769180699) (lf 105565196386356) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 12148056213) (lf 990910679573102740) (lf 141303419314385)) (node (node (lf 53330676293657) (lf 128657491050586) (lf 53330676293657) (lf 53330676293657)) (lf 9150449853405299277976) (lf 1008927826794610844) (lf 140203773386943)) (node (lf 57727649128487) (lf 106115691405495) (lf 130857454854310) (lf 3309875)))) (node (node (node (node (lf 145138219352073) (lf 3162479) (lf 145138219352073) (lf 145138219352073)) (lf 128104984289417) (lf 1581121) (lf 128108608430249)) (node (node (lf 6641530511650192507012) (lf 15033573472) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 16040452263) (lf 15906480331) (lf 1648379043718709294)) (node (node (lf 4093911069) (lf 131953610063926) (lf 4093911069) (lf 4093911069)) (lf 31339772813353) (lf 136904298930329) (lf 8523817079)) (node (node (lf 11476983971) (lf 136355146301546) (lf 11476983971) (lf 11476983971)) (lf 4362575931) (lf 1144037465621479630) (lf 3219847))) (node (node (node (lf 1679493) (lf 12885991488) (lf 1679493) (lf 1679493)) (lf 102816082649251) (lf 106115557171377) (lf 1925227)) (node (node (lf 819738705199775878) (lf 102264782405656) (lf 819738705199775878) (lf 819738705199775878)) (lf 132503030849709) (lf 62128917192781) (lf 140203773485231)) (node (node (lf 1302559) (lf 119859653066816) (lf 1302559) (lf 1302559)) (lf 66524816023577) (lf 122610245001371) (lf 1007723)) (node (lf 125905692598437) (lf 103916399665325) (lf 141302345490641) (lf 3326223))) (node (node (node (lf 1695903) (lf 12214919222) (lf 1695903) (lf 1695903)) (lf 7315234853) (lf 125908377247941) (lf 1941613)) (node (node (lf 101715094462601) (lf 13423149096) (lf 101715094462601) (lf 101715094462601)) (lf 1482805) (lf 1744981) (lf 508967238012370992)) (node (node (lf 12819095707) (lf 17047289982) (lf 12819095707) (lf 12819095707)) (lf 101716973658265) (lf 6510321693) (lf 67077457805372)) (node (lf 127005875314855) (lf 69823350956087) (lf 59380608049188) (lf 3211559))) (node (node (node (lf 1220629) (lf 11275477032) (lf 1220629) (lf 1220629)) (lf 4228259887) (lf 1044953874766045320) (lf 132507057873101)) (node (node (lf 120407194837147) (lf 123157382692916) (lf 120407194837147) (lf 120407194837147)) (lf 34638307680279) (lf 6510288981) (lf 9445818464107210014896)) (node (node (lf 88521357631641) (lf 125359358771296) (lf 88521357631641) (lf 88521357631641)) (lf 33539064487963) (lf 53332690034719) (lf 1153061708313116862)) (node (lf 3837174995301750308872) (lf 106115691372719) (lf 15973802150) (lf 3277117))))))
set_option maxRecDepth 524288 in
private def p2475904 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf3c5a08a348ebf152c3af88af0b722d1459c8762968b19bc5a1c71711451d7e59985b90a960154028875f0b761dd43c585a10a762d0a517c743145d2d0e4478037006a1c6c44183d115360e4c3a1888a9683029c27d4b3d881a1dea3afc54b0b722ccc3af888f167a2ce61d68aed8e36220a3afc07500e601c459c888715da2d0422a84570eee0ff41cd87031116197c3a1875e96831ca4039807106360d6c43d80ad167a0e6c22983d307fa2bcc4454aed80ea01cc4418aed0eee0ff4381888b0cbe1d0c1d18760967f1c4c4594b3d80ea01cc3ae87630e7e197c59dc8ab0d4e1c0a59cc07300e2100c229839b0ef61a9c4558b378e7e1d7259ac19f04912cce2dc805500a216942b385a696631a5432f8702965f19bc3ac4b2d873e222a595c4f108f12ca616b82e8964f108c2d84b258a222c52591c1a90bc52c0e3a28b0296431a543b44b1f810a0bb258ec50f153d16e62dc8897113e152c5894af980ea01bc01c883315f12c4e27f84e08b73225c2a585b9162622cc58dc50109c12c663a1875c962f06a41784b0d8e522c3258ac1770b612c4e03a806f007220cc449847f0c4e119c23c4b118e422c3e28084fa961b02b427d4b0b8d6e229a584c2b30db52c1e34a8700960b152c2ea4b038d2e1da257bc74515ed2ad6039806f06360cb455a4b0183ca17fa57fc1e50bf52bf6246854895f701cc03786010c0e08ac43f4af195e2176c03a806f007220cc449851715f3119c23d4af78d2e1c945674af585ae2b72579c2db06092bc6449861b114d2bbe1a2845695db1dec35688a695d7146444946678cce1772574c73f15cf19943ad4ae585b61c3a56ac31b06120c1c1ef82d715a92b8e0b98081019527764ee804e95c301d40398039006e1ab4348870095bf097412b842a95bb02b41834adb85ae0c1254ec07300e20ccc1918a9d111d2b660bb85b495af0e742134ad591060d644474ad386662b4616c839d05d12b3e2c08768959b187c4494acb8a9a1382564c61f0be92b1e33085dc958b1c7c38747a98f5200ca561c61711252b063a286610d2e190255fc22d0c912af643f8a8d114d2aee1cd875c95730e8c3ae4ab787fa114a55ac22903be221a559c4031563077c5424aaf8ab21cfc3ac4aad8cca1772555ca9311652aa604284e4954f0f4c552c39b08a52a8e28e8892954319943ac4a9d953a221a54fc08509c52a76201845495370eb43ae4a99810a0baa54bc73f152b198c3ac4a938a36224a548c04f0d3e1ef440b88248797126c23343c9879601041e44a8f8e7a1d72525c4d514952a361a68a8b83be08a2544c6b1150f078c2fb4a85869a0c42541c4ab0d212a06253846694ff256c46f860512a929f6358870494f7055c0b1845294f312dc257870494ef1acc266870494eb100c3be4a7386ca063c0784a718a3a175a537c6ad0be9283e3588a0e94db185c2fb4a6b8e8e2972534c1cd0bfd299e0e6830294cb0fa45204a63850210a2530c6a71409297e2c08a5d8e4e0f7c3b64a5b809e0fcc3dd882310051ff641687fc94b30d645184a2586b2289240ac82b10291efe1ac82cd08991e8602787a10f7d295e1d1838294ab15ec2984a53821a1522528c10d0731293e3438046949b19f43804a4b8d0e1c1a524c403144d291e1fb8312948b077c2fb4a43881a0e4a520c581147f1c943b64a3d8d821de251dc29d00c51f3641587cc9473059c20d47cf905a1f3a51bc76905160fca51ac313146711041c94a31859a1152517c39f0eb928b6356877a94570ff44e64a298afa1db2513c34506252896166845694471a542fb4a218ace150a50fc54f0eb9287630885fa8fd31f4441187e894370b641d182e894331d2c3874a17848a197250ac6610c85284e0ec8a118c3a17ea507c6af00c52836352865c94171c7c3b54a098cca1902503c665138d28163c1877894070414086810b001608e411f80470906018a4f2c9e50e7e260a500c66113ad27fe24f854693fb01fc27149f981fa0e4a4f3c54b09c127964f289e70486091411e889f10d6211c39e8741131225c424484870016018c02389f9021a104409d839293f70e4c0b3854293f3279c1218245113e21ac423873d0e8226244b889ef001627de086854293eb0fec1c949eb815a0c124f2c9e513d6279c121823d113e21ac423874112e2042c08289ef13be011c2a089f3895619524f5c9f30a9227aa4f9c9e7048627ac44f886b13ca27be2ce859b00c5279e435889f0e7a26244f789df0cba279c3a089710912018c4f8c40f073127be39e898913ce10441cc49e7913e21ac42389e7025a27ac08589e913be27924f4c6570cba09d424f804693cf227c43589eb02160e444f3865d0912018c39e89e893db0a740d049eb8e8225c24f4c40f1311279e0af889f10d60a8403186bd13cb1cf44c449e3839a27860d181a093bf1afc35e806293bb1edc4edc0330f3f1e7c3d549d98c06177a4ebc6030bb927563da882b1011274e24f848c93a312244e7c59b0a8127361dc839293971c9c1f4876a939319bc4e3c3ad0eb527163db804e938701fc03e49c186a603c24dfc1d90bf526f60ef85fa93770ccc48749b9921e26de19e88d8936b14144a949b39362243c19988f293630c8c19488f6935f26644c58603132d26b6282897e935726ac280850512c526ae4b684ff130d26a60878001008d) (q (ReplayFast.packedGroup 6 0x2f2641587b5009d2efe0ce81c896d7008407449d59766244c3948b6b177e27544b284450e2225b438c88fb06460b5c2258bc9118a02b44f7c9ef060d1ef640b87bd009d27be0e689ee9793244c47d82d70c52219c421802101d201fc17681a3044e2f245fec19f072127be3148bfe93ab2efc166896b05820a945b58bb312261ca444a8be717fa300446280ad13de25bc5f185a90cde1cf459786e10db62e3c24984c10d3627524f7c78d13de258a600cb6b177e2f9c222844b10ce210c01080e917fe259c0ec8bc99792002a5ffc5fb12cd2ff622587290f0e1e4c4b7896312ce2fec4628bfd14462d9a5fec0ad0e52073438a88fb05ae0c841834bfb8042148407849ef90ce225c33786db0d2a1e044f7896117f31d045e5c54f0eb12efe5d989130e522f2c314871911f60b5c5fc839b088e1c445df4bc585ae2f141154bf99766244c5e5871911f60b5c3148b6b0e52225444b8843089a05ac388896d176e0c8c5da822b0452068c0df81cd05d20bb41838123015a231404581890f8a011c41484910f5a0ecc0194bf78d2a17f44b34bcb9766244c3948be717960e6c1dc844711f60b5c5f98bbf92da293c1748bbf03460734115830700422fd605688c497e725943c3879112de25ac5f8c73d17df19bc3ad4bcb92ca2f9c5b58bb3122611340b58bcb12da2edc5da822b0346178a5f4c867112e2ee40c1896300c61604581896917cb1ae42fa4bcb97ce225c421879317d62f2a5dac01b00422314056832d019d2dae5d9891317ca1c6447d82d70c52029c394886710862fa4225844516a602fc0108b6b12da0c8c18381cd176a089a5f4cbb312262f9438c88fb05ae18a4053872910ce1c444b68323060e07341148bbf004211340ab80c097cb2fa4222886717662d4c5f280c296d700842908be516d52fa64b28be717d225bc5f8896f1766029c489872917de25ac3ca8be297df25bc4338bb30e7a210c368866f0f2e2fbc010851d031e03cc2268bad80ee2eb25f8c9651766219c421879112d61cf43378beb17df03040ab844d17db0e6c3ad4beb804208ac114871517d52ec64218bb10e2a2314010822b04522fae0cd81c904e209941c84be992ca2f9c0538bb312261ca443387870f1625b44b5866f0bbe068c111822b039a008446280bf065a01ec18389cd05ae23ea5f3c61f12cd2f960ae839297c7258c4d58ba697c31a542fa4bdf8bf607341834bdd8b8611325edc89710860e6c1de83bb05d2011c0d1873d08b61d6c5ecc65f0be12f5e4b7896d112a1e5c39e85a90ed2282c260815307de27525eac4d10ba12f4e1cd83bd0776011c39e84d30eb6197c3834bd197760e4a4eac9d5009d2d3e2be8b4e979f09141c84bcd8972018a5e5c393177611325e4c07907252f1e1cd8bc583460ba25dfc39b088a2efa5e1c66312d12f0639e866f0db61d6c152839b089d2efe17481a3044502ee0ab844701752ef60e68220977705540948192977300840c7851d01e12ede4b684fd13561424462802114e52ed60db800a97670d3418881df12cd2ec627e850712c6253c3c98baf8c621cea5d6c3b9077a028a5d5c77b0efa12e40b2806297531e5426b8704974f160427d4ba5814e0c5a5d1c399072204b44f44a4f86360c8c47d83b908991a3632f86568d131a24527468b8d1601143464ba18e7e28524efc867112e1d6c3b187410e861cfc2a58961125225a42a1810b13bd2e7e0ef8310973b18145844b9b93961dac5ccc3d9121d2e5e394872512452e56392899a9727079418c4b918abe1d7408f85b0971f0fc45c6c58d0ed92e2e38682e8971311042198310970f100405b8312970b24cc1cf89469707129426c4b8185b60f541814a3b803228ea5bfc6b5081e1dea5bec2c30d6a1c125bdc4150ef92de616c82d712192dde43a806296eb12342a24b738f021de41fe879c903f20ac40f4b718e8a1da23e5c04f01621eec41187ca96df0b641744b6d881a0c625b5c0f101e601dc0614b6985ae27aa550c73f15412d9e39e8ace96cb1cf43ac4b6385661b82526c07500e61a945264b618d6e1de25afc2b308512d7603d8afc96b70f4c2294b598e8a1daa5abc6950cad2d561b2844c817702ec5a9c07b07252d461e98428969f1d1c3b44b4d80ea01bc23f4b4b8e822cba5a4c07500e6197c33287010d4a22aa5a3c1d90bed2cfe390872511661e1445b4b3987b21daa3dcc7b9009d2cce2be852e956b0d0455a887e9657043457e4a9d8cc2177a51ac66f0bb91d7e05680ca8b7316e459f8b330a96014442b875f111e28d45958a9d110e292405e807b16712a762dc875f111e28d454e8b2b10f62d162bc8b0c967301cc0388403068a2734226888b07362c62595ca350ebe223c2dc807100de02741ad8aeb01e52a76038806f09fa142443d809d06b603ca51ac883153a227c2828a34953b1d7c4478b330a962ae444583fd0b7201cc03885670b76226c2298741157528d63af888f1666152c54e87210af20154028889f0b4216c429d8893146a221c2dc857900ea01c403784fb161a029c43d8519165603aa51ac8831572222c51a834f10f6290c1cd875d0e1a13ec06382ea95731d0c55c4a35880601cc0388037006a115451a844c953b220c3af888f0e422ccc2bc807300e201540288037006a0c6c1918a9d110e16ec3ba889f0b421134282853b146b) (ReplayFast.packedGroup 6 0x1cf430f8be11415293e24486b90ca9283e2448bc2940702ec1fb891307fa25bc39383d30e7a1dac4b387b58c3a2f82107c02108fd033624484ba8177253c066820f0776225c42183bd008e259c3da86010176259422d85fb0416080452740bb841e0b344b580cd087e0e6c05d8967182e30743da86011766244c301866f12da1cec28d8963185225bc35b89690e7e1d6a107c0cd01761ed43008bb112da283c4b7820f12ca180c5e9896a841f259c06683bb112e210c1de80470f6a1804501845b0bf6080c1078a4f8be2129423d4a0381762ec4507896f1766244c4b68723183a115461380cd141e25bc39e83b911f62ecc489896d0646210c05d8c1d175a061c5014a0f819a0e6c4b38c170d5a1adc618896a819b1ed43008967176e033410485fa819b225c4338c1712ce02ec2298a0f12de1cf444b8867182e259c05d8453141e1ed43008a4f1766244c60e8bb706360d94462835911f603346174a0f8d862f32066c867112e1ab43528a0f12de25a453d874501992ede44b87b50c02259c05d8a4f12da305c60e8bb31226219c421844f08a20b34160896b0c062594612871911f62f344b78bb7175a061c03186b912d21d145014bb7912e219c60b89670176114422782c1179a25bc5d989130f6a18045278bb712d92f36360806302b61df2527c36708a21cec601851b17a102ee4b38c17183a2ecc48980bb179a25b43918a4f18661e2c5f34a4f81761ed460e8445179a2ecc489896d0e46111c5278bf312ca0ee447d82d70c021e345ed896e986725ac1cd87970d6e30c65f1896897e725b4301896b0f161e545f3cc2712dd2f3605d839b0e222fca05dcbcd01761e2c3ca896f12da2ecc4898bb78e4630746134a03918a244c4338bb68177259c5e6896d0f6a25ac3018965182e180443388971086280c3c6896f0e7a30bc05d82c1058e0e4c1c88be7137e09225f3c6b9048a2f9c0314c2f92de2ecc489896d0f6a25ac3018965184a3074433836506b2231447d80cd16a602fa5dbc0c1019902ee3c6896f0e7a2f344b68bb31226309460e88670e32113447d818f118a02ec066c96d0e46107c0f88895176e02b427d858d019a0fbc5054c2d840217ea501c963179a25ac3cb8967182e219c44b88430d6e1b0c4b48a03152d2f363c3879312de30744b18bb31852244a501c54b0a9e25841c983911406042c5e68540985700840794c298e4e2d9a613cb6712c5309619189de9847161c4b04c21825211425d8c3670e22300c5d84c07860e1ede0e68a228f571cf4605804f0f6e20b43d58c070cda19ac0194c1f83ba17e260ec695182d306e3008be0983318042fa4c178f6a18042fa8966982b05841c947b58f6a253a609c67f0d02011a608c23d0721303e092875c981b09a41244c0b8abe30261da875c980f1d6c3ac83b5076615740194c0585160a241814bf787e22fae2c2876c810302041da82ea902f049417547b18066205c3d84be9827217425f3c10700152f8e39f8bd98cc61d6a5ebc54f12c1172e2e58706978b1bfc252870493bf1c6447d49d582b611523dacbb31226107c0f8889513aa0c6c1b3836506b225b446288fb0e460b5c4ef8bc512de1424056830507de0fc458680cd8b02013c3dd87b5104620ac3eb87a3003e0334067808102f92f4e44b884317a52f1e39e875a978b14245a2877c93bf2ecc48989d506b223ec16b836712da1c8c1b288c50636107c0f88895178e259431480ad060e0c1414389df12de0fc45f48be30f2a013c4b587b5178a20ac33a86730fda2f5c15a86de93bf275418d8bb312260d9c4b6872306b223ec16b8365118a02b41838bc712ca107c3c5878d12d6258c5ec89de9787152c2a049df8e460b5c0568305060e0a1c0e689650c5207c44b385f70ee21adc5e189de97b307343148bf6978b25bc39e86d112da1c8c36c8bc50eb1277e44a89de978f275418d836712da2ecc489872306b223ec16b8365118a07c45f38509015a0c1c182828717d22f644b78be30f2a2f1c4b54bd9883e22543c5878d17b225ac4b187710cde277e36d86d913be12fc1da83b30f3f0ad4019879f0fdd2fa60e68bf697b32d143c04bc792de1b444b687230cde1cf436c8b2f178b124c5eb4bbd80661eac41687ef056a2ee613f827d06052ed6121839093df068c5ec49d593aa23145da8bb312261ca438c88fb064202b416b89ee97570e6c1c849d5908627540108bb312262ed438c88fb05ae18a443388970e2225b41918bb905820b1c5d58bbd0312060c023806308b62f06262847a977b11445b5839b00fe0baa5dcc44f178e08aa3f0c8290fc207425d6c021175a2ee25dac96513aa2ed415282cd12d6259c30f8c0512de2f845e04bb59766244c5f488c5015a2754394844f08aa0e6c1dc816b11f60b5c1908bb112da14241748307176a068c5de4bb19766244c462844f077223ec190845502d60e6c056863117622f1400d80ce97d325944ea8bb312261ca45f582a5059a0b044b58c031756259c30f8c0512de2fa422883b90e3930163bd86950d6e1b6c33089689757275460180211766244c3948867112e210c0538bab12de2f8c5d6c51d031e03cc5d68450980718c4290873a97d700844ea8bb31226210c227839b077223ec16b8beb12da0c8c17481a318052fae3188bea98072f9c1154c0180f204ac0514bff8fa6))) (q (q (ReplayFast.packedGroup 6 0x261434b89829a13067c1234d078e92327a682c39d17e5340e4a683d5124534060d482ec99ff03d42a14cfd85020a240fd4cfb8a16271466c84e099f3148442047e981f21fa41194cf7931e1a5c4c64cf5928e1a5c4a44cf38db61b641548c8c99e308ec32b4cef8fca08ca676c0af060933ae1ce8171084d33a60ad845299cf001400c46718ce212fc36c4ce58cbe1782671c1a916dd33860d485e099bf1a942fa4cdd8d2e272a66dc2a50dbd33662ad855713b50e8619b82d9074114362868a9e99af0f643b64cd5914a2772669c1790b6d33460b58452999f0acc21243a1874233360d282e899971a5c4ac4cc98a2e257a663c2b3065e1092662c60f0c4e255a661c3e9060933063e0808a997f2c3448f4cbd8c1e17d265dc60d0be932e615486de996f0fb41f589dc996b125c3d44cb380da01a42da4cb1835232b2657c97f0af625ca656c6070bc532ae35b89749137226c0028007100d1f3e3e780f6822f050c08b80f6995305e4653c7af0fad32962ab84e0994715ec47e4ca192c615ec4b047cf8f9e271264fc2d90e1d327664e833d0666235a64ec8dd066e23da64dcc9b06560cdc4794c9b91ae0c8c46c486f873a21ba64ccc990b02161c4b84c99931215ec4be4c5f85b60c0a5cccb9918bd325e11b8658992b261c2a7897a992712c423f4c9187aa0e7c2124c8f848a2e8a646c4bf13b9322e499894707aa0e0a235c46b08de1c02644c82915d2215a643cc8711b20d0445e4c87865a0cac45c4c85923a199448c4c8382c20442640c9930c0e23c263fc15b032531f614d829f034131ee0f185fe98f30914609865698ef304c32a4c7580c212d432e8867048d31ce30b85f498e31d0c39f893298df05940604c6d8e821cfc4bb4c6b9306153c4bb4c6987b20fa44874b998eda316c5cc4c6798c231964d086651325318e0b0810e98c317744c94c5f924a29744864c5d8bba20a2626cc4d133a19944c74c5b8e4e0fa43b645a389721b3402e85a48b3f168c02f859e98b3016c02b85a498af1ba4378865498ab1d0c629c73d127131160b280bc986b311461a4c5182ca030a627c6050c122642013c06f004d3136331866f1319312e4bf85111195312648c887311e5311e46380ad122931162828509119121c62dc856d10e1310e3a0874312553106168826f187f098c32b4c3d8a0a217261dc8070a9e217261cc743157230de3ac866f120130d64c3850711a5305e007801309ed2efe47f85051211286e021810e90ef00642ff48758caa219c34941c3833a070a439c1a9143521c629c856f10ce011a437c2d910db0cbc435c1a905d121a61ea83250849219e32a82690cb9070e13281c290cb0b5c60b400b909e002a431c84310c9218641f886290bf20ec42f485d908e218242dc85110b92166429885a90af213442c48559082215a422c83910a920b641a882c9057212c4154829909220a2411c8371045204641e8810900f211440340639066018a400c83310011fde41887f6802b003400a482f80222efa013c00d004d008e0068022804b0034012401d80ce007200fc067003d018e4178062800f001c0314005800a018a005c87300152196433800a90c7218c005485f90be002a430c86b0015217643a800a90b721dc005485990e2002a42bc8650015215642e800a905b2164005482b90de002a414c86d0015208e42d800a90232184005480790d2002a400c85700151fde42a800a80b30164005405780ae002a00cc0190015005600a800a80b7016c0054017802e002a019c8070065013e411804e8f5f208c3d747bb90521eea3edc8290fb51f1641487c48f4f20a43d347f5905a20423f3c82d0fcd1f6641687d88f8720b43e142dd90560b723f9c82b10011f9641587e48f9320ac3e442dd8fe60b723ddc7f505b91ece3fb82dc809f1eec02740338f6600ca3d6c7ad00651ebe3d780328bfb0cb42fe4c338e9a14ba618c72509f52d3e38f8b4e95ab1c9c56a4a078e7e281a5fbc72717ed2e3e3938b8e96cf1c945b34ae386622b8a532c74914c9300e1b58c0297f70dac5fd4c2f869e2e1a15bc06b056d0ae603582b882f301a40bc417d80d205f20bdc06902f5272e3a489ca856b01ac15a44c180da1302261c06d098530a639e89c6984f1cf45054a098e7e28225dfc265177d2e0e03a8b82949b18345264a8180262a02232c01308c9009e00a802689b301d426c44dd80ea137226dc07509b5027e007809e8143003c05040a3801e028a168c07305a10b3e03982ce85ab01cc16a419180e206420cbc071032d008e00a8022833301c40cc4025802a00920c9c071032502f600b80bc8183005c06040bf802e02fa0f6c01903d907a600c81e88187005c061446180261182052c00f01490b4e03982d2839700440e5419580e206520f7c01903dd07ae00c81ea88cf004c23344638026118a234c01308d1072600881c8838b00440e241c78022071a0e1c01103852eee0388bba9803003c6004c25893612321e5c013079517f639180ad061207342fe4c1d8a122c3260bc1ad0bbd2fce0bb8331084d2f9e09d857717b701141e84bd3804203c25e8c4890cb52f3639e876a97871d1c2c3876c976f17542e7818f0a512ece244865497630f4c5204a7b897212c43824a038dfe12cc38340bb8176280c4b6896707fa25bc1e98a7b129d2eb6244854094f7) (ReplayFast.packedGroup 6 0x20ec70f840707ea344c00180011d0a216c4238c3d10721c6c69d88428fff1ebc3ff83b69d0f042c743854887eb20ec1fa8e1e9d2316742a04e8f807e19342464e8d8216150a745c10b0a8a3a1e32983989a271e342cc877c87eb000c0008e8510b6101c09f841f1d0e20d41fa877d0af216642ce8c3d0002000c4038847106230ec3a08b910eba1d641308d1287eb060c16b8723080e1d9400180010f1a1e2c3b88847187a002c1fa84fb014e05a407a8e8b1022042c4038c3b0e8214c2745c7430e1d0fd60c1832305ae1c8c09f841f001e003400180010af6201c1fa80a701d205a41b2810b104620f44398d0f1d13212438b886287eb20c46ee83f506093a1e00180011d0a216c19182d70e46101c09f8765083e20c40568ddd060a3a1c3be878d0f16211c00583f5809e2f2440183f51b231d0c6c84e878af23072742c407000600043c3877d0af216640b2815b108e3a1441687131c26210a742c00f001a0da40744e21810a377a70fce1f0002000c7104e1f8006000470f4e8387720e42740c0030002152c2a08c3a9cff0a541684e7d83be17fa675c3d719d539ee3a483ed17d539e619c8a989cef2ee436f4e758a02138a739c8351ce314644204e6f8c2620aa736c49309c104767358427024204742714e6b824e048c2714e698af616ba733c0ad02f539961558c050db5398e28e88409cc320c40568b0d060a37746bc4e5f83ba397616082a29cb7164c3be4e598d86018a72bc3a30eb539561ea883c9ca730144e24e5193b62714727c3ef180a282a726c2430cad392e390885a96731d2459c4a19800600042ce8a19100d392626b847a9c8f14044214e458e7a2a6a721c403145938e600680111c7139063038ce09c7f1dec3be86b50d6638f62cc80629c77140442d4e39859a08aa71bc6b50d66018a71ac543100d38ce2fb8291059d38c62fa85fb0d6207a2717c03d001a0044113822b05220b4a716c73d139138ae2ac884690d30acc4344e298a062c32713c0f301de055c0ca4e258e9220f2711c013001a11f2710c6c31055387e03186c1105538761fe87870ef9386e337800a9c33000c0008e178c3620aa70ac82d1c2713fc5864e11896a151a707c00f001a060c05b80e89c1b33e40754e0b82be105a704c72913d5381e28d88409c0b056c0ca4e038d0a1a0c0234e01808601043484dff89ae11fa6fec4d70bb137ee1c98267073137e60aa85d09bef0acc6fac6090dbd37ce30285dc9aff13046bf880a9be30c146ee83dd179136863ad875907620ebc2498da09bdf10341c84ded93ca1d3c4964deb8e8637a64f2892c9bcf227c003800510b937962a18549027612740234de3876619e43ad4de186960c426efc55109c537761828287060d376e0ef8355044d3766605870d0101375e010847c9bab001c00b4dd3831e03ca671c33719c5374635285f69b9f13542ec4dcd85961c0a6e5c18f08a1372630d88de9b8f180c4734dc58356177a6e1c0a7161d37063028dbf8cde1b826dec71312d536ee2a8894e9b731c444504db78cde1b626dac5530aaa32da6d9c18f0ba536c61988a989b5f18146d6c1a9153936ae58189949b5320242604da780fe13926d2c06d00d61b7a1f5c74907d6364a6d1c18f069e11422dccda300e201d42dc85d89b4701c403a85d69b4313046cfc03310193676042850309c9366e280896a9b330cdc197894a9b2f08cc1c34d958c2217d26a3cd6911ed0cee19d8d468d1b1a343704d938d361daa6c8cd891b1e1ea42ae86730eb1363e2af83a70eb9363633a8d8b855e1b826c4c3a51b0f19d43ad4d858ab22c4a6c1c66d0eb5360624d84629aff276c6bec1a70bbd35ee38b896e9af3276c6994d778f4e1eb26bac2d90e9a1c3a6b9c175024a16c268bc66f1a2d35c626086dc9adf0ad43704d6d855e19d436d4d6b80da32326b4c3d91acf1d243b64d6581720c4a6b1c61b0be935861ce8cc69abf117423e4d5d9aba1502653c5b10b5e050c0bc84bf194d35760b0854697ff2ffc0bc4d5b8b6a124c2d84d5983ce17fa6abc1e1062135562fa898a9aa704ac03c809e9aa3125c4ed4d4f80da01a42db4d3f845a195a12ac3a50eb609541c04cb98d3632e2689c5b10b5e05e424a8ca699a7344c1bc8c551216334c69f871311f5330e16d8cc29a8f0f646a14cd39a2624241bc8c55121634fc47d888111fe334c28885810eda2e441f683eb1a9615746a34d4d812a04f26a5c76d07d60fb43ae87590b5e0e946a4c49513b9334e69f88fb110223fc669855d0abe16043b683ed07d6351e4e289db074a1d6c33c8d4699a7220447f875d0eb228bc1d283a70b021db41f683eb177e334a6a3c7171201351624c84d89a870e7c0bb84269a83220c0028007108934fe47f8d3f121229041f583ed0ab222043ae8759074a0e9c4ee86770e22240269fcd3d11fd334e5e489dd0fa612546694d3d8a1634ee2ac84e097af15645eb4d3999321db269bc54f157105260a480f89a6b053c0a280ce9a67054c4e24d318e2e264a409c5650f5e204a697c007104534b6003885a9a571c5c4734d2985961c1a693c7130e222592692c7131129348e2ae89dc9a4311742f84d1f8b0216c268ec7171321074e0e981fa9a37343c4c44d198c2a17d268bc71112fd34563e687a89a270de4688cc55193d343e2ac8ab89a1b241434b89069a17)) (q (ReplayFast.packedGroup 6 0xc7416b84f907b62ee476244f9906e0fd441f883b063a0b5c72a88470006000442d8e73108633b427c8cd91a6720c467d4cd987520ba412bc257084913e672a8e730a46211c001800110b614144218cd909f220ac4238013001a187c23d84bd0ab216ba66cc3f5107e20ec18e82d70e5239544238505106213ec69984e1106216b466c83a915be0ba2739cd231ce53b260b5819502b239c60aa8eda87570eac0ba8426878f348c41a800300023b244318e71078d3b2677183c787ea0b7c01e803b06f20f1c41f839d10760f546918ec910693b8e691883519f20fd441f883b063a0e745b7872907aa33b416b8e55108e20c4001800110b6109412b8bb919f53b86353879c9dbf00f400180010732092476ec6b710553b6e1fa883f10760c740018001084e2b5c75dc39b1d753b662ac8e449daf090c1cc4e598d82396276ac2970cad3b4e150841a9da300ec00180010b2e16642c98c8300c6201c3a5874f10ae20444f8c24313e13b3e1fa883f107600ec001800107a60f54408877d07263b362c98c829d97152c2e94ec9863a003c0068ec101d605ac2134ec78aa23912762c3ad0849398e12483969cab348c41a8e631ca933b639482d7063a0f7467641f7854a073400680110c0207dc11288368fc31f843dc4ad7863a0f5456b4ec38d2e2d62760c83b0e520b5c1fa883f063a000c00080a701860574182816307aa3aee1c988109cab000441d87291a4620d416b83f5107e0c7416f803d0076003c00683d1075a3aec07580a70186057418281630726395275dcd23106a0fd441f883b063a00f401d8003000205ac0c2842707a60f541ef881110a60e4c1c881110b261e043be829b0b9209245d680629d631adc5644d239076348c4238eb10002000c1fa883f063a0b5c54c88631d27152c009800f1d253ac600180011d62216c75d8b1d10853aee691884700060004009800f1d76201c2b38e939d2613da75fc3d107253aee1fa883f1a931d0454d4d2380060004758885b10760fd441f817705ae0c7441883ad01020ba45f98adf07b60f7469181770a2220c43b18d490b6d3ac641d82d707ea20fc18e871310862a661d68a989d3719bc3b14d7d8a062a7a1fac003000235f442883f51d131c4c43143f59afa21441fa871110910fd66be885107ea394641a8e071081388e28f8e889c0f148470c8e229a031e44315873a87eb20ec00180011afa214438a884507ea214c4258e0710460b5c19080851a01381e39e800300020d9c30e8e39001619bc3ac8559108e1e4c703873a9afb000c000882b083e0fd44298e9b06f2394400080031072004400783b905f21c6c421871910920d644118d7d109e3aec7584d7d8c0e1cf4597866f0ac2158c3ad8d7d10621ffa5d0c69717413aee01e80030002215430b8ebb04921ac475ec2970bed3aee12186a51d7307a42fb4eb783d217fa758c3f510a6000c72888390022003c74d83b905f20d6439e839107a60fe450581e91ca71a542ff4e519d360fd4429803d0026000c00080111ca2208c65888490e7a394c30086090be2213c425865f0cfa17d435886af0492018c1fd8bab0eb5394e00180011056004441d83f510a6000c0008e51104632c442480130e2e210c7298eb10be13ad61cd8eb38a961d72729c2d706461cf40a887271062197c3ac875b0ab215842b183b30f52394c427867d1d6630145e44eb3909a1c9c4188b5907de2f22729c83113b6202c39e81511ca6130436c4e538e4e20c47294eb18c2221020a8c72707e20c140a8876c9cc319dc6704e5190760fd44298e511cc22102757c2d70e1d3ab66ee89c49d570ecc6c34d6f892635ba751c72707e202a41824e618e4e000c0008ea31cc2388c754c61f10553a9e1b28d129cc30c8c16b8003000213f428e8513105a210c54c85610ac60ecc7304ea38a961cf419182d70e4e004c00780030002211c2ac886309ee1464416884b0b0202b430f8c070ed139461fa88531076004c006800300023a9c728884710aa18bc7244e519d4e1cf419182d70e4e20c43ae875918162fdc1d9865f1d46212433b8e509d4f1cf442080030002002c59788490026004431485f11d4b197c3ac4ea38026004431285f09d4315f43a3876d0a620f4c07a83929d3f021474ec50f09c93a6e41d83f5107a214c74cc74905b61c9c3874e9799f220d2744c3691a25385638a88509ba715843ac4d13801e00346e94bef8a3e374a1fac00300020fd46898bef07fa101420380630b36165c4038c3b000620f42bc8c75186621325f7c0010006344c2bc83f510761dec3c687870f16211c42d800b1d1216742cd8c5100c62fbc00180011c2a218c38b88490cde180c62e4e15801e003400180011d2e111c22080e91c293a5e2ac839104862a5c4264bef907a2fbc42185591d2d2fbe3a1800300021c6c38b884510920e8c5f74e978e86000c0008e9915722112744c8470002000c01d8807190630ec3a08e97107a3a644228d0f165e3a2274cc719165e212274bcabb07253a561218062885b003c0068431085a03a2689c3f51a253a4e2898840886b10d42e94e85815e13ea70fc3910cae0e6c32f87629a27000c0008d13108a20cc01e803b007e1e043bc83fd080e1e343c5883d1352211c00587431a1e218c38b8849165e152c2a18c3a9a27003c00887810ef210cc21b82f887eb) (ReplayFast.packedGroup 6 0x15044d484b71d16123271ac00300021c4442d87171086140438c884503e602dc0ae882d010a2a7c6ef854b1c693a0676081f306220c640538e4b00060004388885b19da002c38b88430e3200fc28085fb0bfe13ec30986b71cb21b042bc884d091a02dc3be8a971d021e341bb4e4b800600043888e4a9d83000c000871110b61c841e9800300021c4442d8ced00161c644228ecd1d8220fc19983ad1db6333c4114edb807a0b4c0f9800d002238bc186822485a70a4c1694ec18006000438c88451d8207ca767c22703be20aa766c3d30006000438c884503e639bc4308ec188060fdc4298e739a0e20f2737c00300021c4442d8ced00161c644228333075a10941598e6f106d33b6001800119da20aa721c7810dd21df271ec82d1c42201a676c00300021c644228013002218342f8865f0cfa213439f8ced138e20fa706c78b1c8533b600180010e32211400880130c1a17c433e884d0e7e197c0f98ced07ee395c41e4ced80060044009860d0be219f4426873f0cbe00f470686b119d93836001884d0e7e004400985f10cbe07cc01e85f703ce33b61248cb58eb620ee00080030e3221141cd83a30722204239bc29d03d5108e06e80bc87eb0a7c0f543c7869e063c22643a98e861d6a13ec78b08061dea0fbc28704fa10920f9c3a9107239cc0018001078e216c760884f084620ec3918737075220e41fa883f001a00446768425054a21540f9862f1d9a08ac0e6835f1c7907ce1fa883f0e6e108c00180011c1a33b42138855084a07cc12d883110463b3c153884303ee32d441a851d108e05c43dc80030002383427e873707ea20fc2118ced084e07cc212825b10460a9c767884303ee32d41d48ed18f8a3b2604484e4996b383427e83f5107e20c40b68bc9196a13820fbce0d09fa1cdc21183f5023a20fa0f9c0010006215439b83f5107e108c6768425054a3b044278ec9039a07dc766882303e6177a767c3a90e3620e2766c00d002218bc1124ec99076000c00083c710b61c8c39b842306061c343ad4e2b898616da676c3a910721c6c4218e0d09fa13841d4883907361c6c4218559108e21041d48839001e004417c8ec1109e0f1c70683f50026003428e84d706ea18bc23d4423800600041e3885b075220e41fa883f107620c41ed83dd1c560ec41d784210e322124211800b0c0619bc67686e1191a211a211c3a9107238ac1cd871b10860004001883b07ea20fc1ea881107be214c1e983910846383427e803d1d92211c2ac85b10af21e0435a86a704913b26715839b07ea20fc41d83df10a61e247674e2b800600041d488391c561c646444e2b9c56213c1fa883f10760f7c42983d3075220e4353877b0f021e24739800100060ea441c8e55108e0fd441f883b07be214c715884f0d4e000c00083d510220f4c2ac875d0ec6348c3a0865f0726201c29f86549c57000c00083f5107e20ec1d4883907aa20441ef885307a61c6c38c88431092322466cccd91c563a6a745c6bd0d7e3a2c0314e0d9d92211c1d488390e36210c2ac8e0c9d933b044278013001a000c000885509ae11e2760c00300020ea441c871510b61c644248e978cde275a739c719109139c6257848c9cab1c6c4314e3d905a385605683089c1b0ea441c800300021c5442d8d338a161382691c39b000600043ae87631d362ba43a0865f109e215c40386a70f0216742cd806313e2090c29f865894331dec3be86a71c6e28644264ced8002000c41d83f5107e0f5440883df10a60f4c01d839b08420e4c36d86951d9a1e0266cc0030002336474d87810a96154435e86bf100e3a340314cd9800600042c98ed1100e33362a8875c98a3165c71e4737875220e41fa883f10760ca470a44f98aa21d043ae43c787521c5441c43a9878e20ec1fa883f0752214c1ef84f8878f0f1c39b83f5107e20ec1d4885307be39543948d23106a0b5c18e803b001e003418280a701d205ac7388194878f395442383a910a616041fa883f10760f7c39482df18a233341b7876f0d2a21041e3884b043a17e2666cd231d2d31461d4885307ea20fc41d83df0e520b5c18e8a668e6f0fd441f883b0752214c1ef872905ae0c745338c5102b2348c41a800d001e058c074805d07ea20fc72a883b0e520ea442983df108e160401e8737059e08743b786950bf2212a39bcc5102b2348c41a800d001e058c075873701d131461fa8e550752348c41a803b001e003400081950186106c07580e905260a7439bc841078f0fd4691883505be00340018001002214841b78ea904490ea672a8d23106a0b7c1fa800f001a000c00083c710220ea466687370822336239bc3f505be39540008003078e20441d48ccd1a4620d4007800d18a203ac39b80e898a333b402e800100060f1c4088c5102ba3b7c3c04ced87ea0b7c72a800100060f1c40883a9199a348c41a800f001a33660618e0c999b00f401d819502b233621d4c00100060f1c4088e551a4620d41fa82df007a00ec007800d075213e41e98ccd01d6065466cc1551d7d33361fa82df007a00ec1e88ec089f320ec3948e551a4620d416b83f5107e0c7401d800f001a0c140538ec901d50ea641d87290006000442d83f5107e0c7416b8e73108613e41d483db039e0c0a1d4c3f5107e20ec18e82d71caa211c1d48ced1a650ea61d48ccc89f320ec39483f5107e)))) (q (q (q (ReplayFast.packedGroup 6 0x2132628c1f3081a1dec188877d053e3142065c5a919f2348c429800300021c5442281f319da210c41f842d010a05dc6828313014e032a71bc5590a19388e622877c9a0b07cc1e9840d1a0a20f267cc83519f200ec007800d1c4d348e00180010e2a211467688431db220fa676c7131a4616a4000800310b633b4416883310921c6c42284df107e10b44188721075a2ba442b8e2307a6109c0b98e3710a61cf47228c291786378c33b88129c6f20cc42481f3082a10342098063107a314435e87430ef227243c4884e9c47000c000883310921c6c42283ad15d2215c0f98e2310a60c4c6228edd0f01388e00180010e3621147498e449c3f0f8c4ee4d238002000c42d8ced105a1c6c422883f108e05dc691842d03e60eb421383d30625348e4238ced0e36029c0018001108a00f401d8721017a31140b1815d1c1e201c1e885430726152c55c883c99db20cc424800300021c6c422883f085a07cc007800d1096348c28a88470e42376c07480a7016e383c40383ad15d2215c70f8311173e079c411806303522e2c6764e1f9066212421681f3001a000c000801107a60c3c21282a50442208c0d4886f17162044520840d10a5383e2bd84fa9bb707cc01d80dd032a05641894d238006000438d8845107e00ec007800d01e603bc60b81570a96065458cc5671a92201a216c003000210b4431871310b61c6c4228b19066620fa58cc003000220ac18d8003000210b4431871310b61c6c4228337106e0ce441a8d2303e62e7c2018b189a4714547534b1990a607cc1fb883d0e922c64423484d909a20da216c003000210b44288715108a376c4298d23105a0cd470f4d2383e60c6c00180011c46218420183110f0e383c691877b07eb000c72c83f49c4b07cc707840306261e1c01e873b01ba1dec22a8e371cfd388e00180010e2a388c4224ddb8006000421688510e2a21146ed883f1c470cbc70fcd23106d376e6ed842d10a207cc1fb883d0eca000c0008715108a348c4118335106a1c947118cd29bb7000c000842d10a21c544228ddb10460cd47284ddb8002000c18d8e38974f1c945d34d238002000c426c82b03e60034008861d1bb510b64198849063607cc01e803b001e00444268847085a20fc199883905f20e6c1e685590eba1cf4429840d1a4510b64268847063607cc00780030002004421682f9108a0cdc41b8e1f1c7a100c1fb8e2510a5387e18d80030002004400782f9108a0cdc41b8e3d163307cc1e984031482214a216ce1f106a0c6c0f9800300022c644228337106e10b42174e3d8002000c71cc1f3085f2e7c415442d83e60034008842f085a0c3c1104e3596320e6c419884903e600f401d8559079e1d743b183f70e121c3439e866f10a6213c3c58a189c3f0c6c00780030002004419f833910c220e417c8b1987360ee42ac8b19107921360018001109a213c415831b03e600340088e1f107e0cf441b861903be089a70fc31b03e6387c1ff840100c61abc71a88370c3238e271ac1f30636003c0088337068220e441a85ff05f20c3c2164e1f8f2a07cc39584df0636003c001800100220c4c1888b9f03ce208c19b83411c7e20e441a885305f2383c689871f07360ee4031851d1b86315426785790eba152c5db484d9066212418d81f3001e000c00080110da2212c70f8e35173e208c19b884c9c6b1b4470f831b03e6003c001800100220f4c20183f710a620f438f87490ed61a542ff830f03be208c19b8341107220d421682f89c3f0c6c0f9803d001a004441f833d106e26a60ef8b9f05a60882426c83905f20e6c1dc866f075220f241dc51d1a2520ce00180010e22216c38b88430a023b0400180010e2e210c38c8845007620cc429873d1076017c42688070222154455c8ebb0eb9213641988530e7a20ec030884d0e2e210c24489a90eb2152c2ac85410b22211a4d4c003000220cc429873d1076018442684891352004c008865f0be219542f9882a99db12243ae875b0a96197c65ac541190712e432a484d9d82000c0008ced001600f442682490cc632d241dc003000220cc429873d135207cc41d8c8300c6079c4154c838002000c38b88430aa2201c2ac88470a96214c7258719108a16542a1810b1ce520ee00180011c6a21844d48ec10e2e210c38c884503e62ae43ae8811073620ec1c9829700c630bc0858e3c9067000c0008ced001638d443089a91d821c5c4218719108a07cc4198a971572215c4088e1f1906018c6178a9f1059320e00080030e322114676800b10662ae44088a9710ae3b040f9803b0d7a39bc3c0880719061d0455d8a429c3f1afc14b8e1e9c6b26a47608003000233b40058719108a00f401d841f07a238d44298833152e28bc54d885710221d041c98391100e042c14b80631cdf1af42cd8780906726a476087171086000400181f3002600fc008854b0ab2154442388070b261e0441985430a820a7c25b815d091a3a3c18986b70be208440f54e358e32000c0008ced00161c5c42188451062004c008873d18523914755865f0ce6158c2f887a91cde0f8c1f08bc89353392c760800300021c4442d8ced0e2e210c38c884503e60c6418880a71352214c28084fb0af2160471a8847017a0d3c07080db107e1e647658e449d0305140a3876c9353000c0008e81105520ce7608781106600f401d803f0a86) (ReplayFast.packedGroup 6 0xc7418144bf897e155c41a4d1382ea156c2d84cf98e9e1c3a676c2b113b921060d5884099cf1adc2fa400180023792647c0011ba931e60008e0298ef00046734c59800231e2628c001191d01660008058982f000463b4871800221c202bc00100ad005e000801680b7000402d40198002006243bc00110ed1a260008688974700045d14c138002304a023c001008d27a600089e8965304ec097839496331d1c2c387689353187c2fd48538e421c3a428c51901d5213e24d848a909b000462c484b84ca091a41cc0011071212628584e2908f04d40c9483f86462ca241cc69510ee20aa41ac5810b5d20ce1d68762884705ac2ea42dd869a0fdc5cf41f38002006400b82d705b2217c5b6881081970d3418b400d8a363402001c62d0e7500060658839001a000c00087150e36391c42d40cb801a000c00080cb1c76032c00684ff108e003427e8003000207cc16e873b1c32215216ec00300021e4c3c2878f107e314442941f3819600340f9800300020d5c281882c81970004001800d10c60b74065883e85bb0b740f9800300021c4c42d8509106a0d3c21142dd8006000461e871310a1032e00684fd0002000c4318c1705ba216c0658c3c85bb00040018e88801f1aec726400d800600040f9800d001e20d41ab885b106621241a4884506a60b72421c6b70bfd00f635b877a80771d3c2c38cd6801f003c01d88390002000c00681f30696216c4198849068e208c30385dc801f000400188331092199442b8855109607cc006803b10720d1c1a28833109200f432f866f109e1a9430b8e33001a07cc01d8839068a20fc42586170e0212f426b884702ee003c2db48419bc60ecc5c5483d8d4a19521fac15d017900ee062803b07e920ee2c38b02885f1b9c2ea403b883e0b7c425800d106621240018001075a10bc5748857007a00ec16f841f07a207cc0018001138e30a43a0874310a6201c408840d148637bc737810b1d2910be419884903e6000c000866f0cca213c42b86a5085e162630c8a44885f0ddc216c61519bd0fd60018001001a07cc430835110b620cc424834d05bb32c441140cb800600042a58b1880c702ac2c484fa807f0ab40d381fa8027033c0fa8428801f000c00085591ca9003606581f300060004420800f10a6100c189831105ba10b442d842f001a1dec3be816507e900360f98403000600043c5878d1056211c0f98013001a00fc0f380630f021b0426e847a80c7029c001800100c510be06581f3001e214c20180030002210416e842d10b60c4c0538311106610bc3c5878d0c6a211c0f385f30f02018e0b280630b36201c418c7211c1d10be065800f10a6000c000884105ba10b421789a9109d10be0f98403062220cc36886350be61dea216c00303e6100c1888787085a186c0f5829f0ef510b63c381f308060c4c0008e251c450b760008003019607cc0078853080610ba007c841000600040078ea91079003e39e883310922104065842d03e600f40018001104620c4005866f1096003c42887151c321c4c422884310e620441fb8a470622079c16882dd0f26211c008c5590eb1003e0018001104620cc4248831001619bc39e800f00221d6c1cd82f91c822112418c0030002208c42089a9106120de41b81ea90631b4442080cb083e10b40f98003000233b4703885b109a20441fb8cf9062221140e688311076211a676c6d11082032c20f842d106621240f980030002213440883f7148e0c4405381cd19da216c3038cf9108a06a441881fb108e0a943ca80bd030e115267cc00f00220ee417c483190662124303873d106206a47308de3181607ec3d887f1056e0a0413f8c2699db340428d8ba7108d213641988491082032c216800f002221cc41c82f90e36210c71a8cf9108d20f60f9800d000600040088ece906f0a7c76a44238a2a344a16ec0010e7611540ab84228197210441f80030002032c42d82dd106e002c71788230026003423d84bd1bee1a542fa884a906f348c41e883f000600046ed8845073a0b64419884919da210c21681f310aa370c71c8313062221bc1758837010a076c42688349c7320f441f80030002376c422839d05ba032c42d8833109210b4006801107a6338c41b822b054a10926edc03d0076003c00883cd05f1370e16e8013001a133423d4d23908233b406582dd0006000442d8721108607cc009800f001a11ec23e84d7099a149c6ed884701d2029c05b8dc3174e018c2bc88530d6a10243c04cf9802600347244cd98b0e13ea50cc4cf0df9213605b806285bb000c00080cb10b60044007884d10720be41cd883310922ba442b803b007a0f341bc8ced108607cc42a82dd0e121c343a0873d100e214c206831119b2213c31786170d4e28640f5878118ae14fc4f842dd9066212467c81f305f620c43ad875d0cf2158c3d4872105ba1c3a682c75109c133e633b85610ec52136426884f0006000442a89a98c2e20aa426c42d0006000406586011066212441f81f30da22134411863503520acc6d6886f03f6215c40881cd0622102c20480630d7217fa426c6d10006000441581f3007a003400889a88197032c423800300021c54422883f085a21344298cf90f1e3146628800a99f3032c42380030002215428d8e190e75314639e883313922122426c00300021c54422883310921e14628883d10e6)) (q (ReplayFast.packedGroup 6 0x156436988b30a161b5c44547a58d2a2d9a36bc6d31166004c44f871f0e7a01946c785811a951b4e44988a70da6225c28bc51700ea01bc74546d38026227c4538ef30b6f15645b2401d9dfe007434a88a71ac6224a00ec01d114d12fe12d8261085500fe24b84950b6d0076009889f11663a3c77f86951daa01942c08505167e22bc34d801d02ee0cfc59285b50dae1b4c2158429024e0f8c74a8c8c803b224c5a68013113e14142c08e8f1dfe1a5476a806510f6146444b8d13097e17d42ff861f039a21fc19e82b3007e07f44ed87a500392cfe77f8695083e1d945618b3e9dab18043038ed499db33b40e44eff80262d9c44f4efd83ca072c0d04ef38cde22bc30a8b48974f13fc5d34eef8a9e2a8274ac25d0bbd3a4e34b8b9c9d1f004c44f888714bf1cf452f4ced80e601bc115819b0451200611582290336072201ac051006a20040048245021d20060298037100204341234b3f802601d4039879b0e092cb634d86de8027004c44b88930a262d32585c121084d2aae2aa855313b52a8e0328a5a953f00240874a938eda29360a784fa8027004c5518b4c91470ec440cc5630eb91ece038806f006a03cc0788077014516e6194830885570aac6764013802616e43d9872115551ece00987b30af201d403888190ba91ece3d988b7002621ec281807500e22c3427d8887014e228c2ea854b153e220c3be8a49081a3a52451c7b3116e21ec281805300a201542c98e9311362a7c3a0853109f2220c07a839b1492290c74a47b3802616e426f807500e601c4392873d0f6622bc40c85d50af21da434a870515263a3c294481990f6140c4f347b98d2a282a3d9c73d002621ec281807500e2228c44187b9111e20643928ef700ca1db458683d907c21ef43d9870e914721ec28187251dee1cf4009807500e2019454f8eab0a96158c2b089db0baa27142bc869b0ed11ee643d85030e7a004c03a80710f7220662bc89e70ba91ee6392807300e21db458683d3110e0d1422a47a7864e0b5c7734013802622cc3c9888f0f0a22dc028805300aa1e9c6a08c290f1e22bc337871111451e9e00980ab8e2a22ca009c87b00260cfc196888f1de6221a009cb0b1dde15842a88563167e21ec28185a900ca02ac44380ad161a29343ab87a7075e00cc40c8013009a0f6c2c783090512309a009c0650f621f8c4ed8d79138a0c240b6801303a11e9e59f80ad0b52019444787950f1a22bc45b8ef7165a096477887b90f42013c3d3880d0fae13040be86e1019e182400f4ef18d362d7e1f78c26965b019401989db101a2714260869b1c721b72526cb3f015a2c342d480650eb629344478795165a22bc6ee89eb0cea35e2526c065149a096c01989db10322d7c2c7816d07ba109a5afc06507be37942134b2d85ae220c3ca88af0cde1c644514a4d80ca10941ed83df07ba1e8440c858e815721ec2818ef3111e2c2c77785510ac2158c59f8065149a1e244578d8713b61e9459680ab02da13ec067815316be007a6c3c3af1b0d2cb6028805300aa226c2c985a900ca202c4e284c105562cb46fb86df10fe18044de88a6965b1a541458781084a10345964a4d9de6223c39584df116e1e645a68529149a3bc461388a71df71a546394a4d8e563bcc3cc888f16163bbc2b0856300ca276c1d7875b0cf219b445188ab149a229a77ac08505e13bce5858eef0ac2158c59f887b0a0616a403287950f1a22bc45b8ef31dea1a6c77b89c51792276c404867509821d6c77cc2590dc13bde055858d09f53bd62d487690b1a3bd433a875b04b21b6a77ac0650066276c40689c5098238e436f4ef380e601bc300860915793bc603283e107c62712585c05100a60154777855111362cfc43d870d0e7a1d0c39f88b7111622ac2c9878d0f0a223c459833f1de22c2c3c04ef187a610344f588869ddf21ec28184e09ddb15442704eeb8e863ba61cf875a9dcf0f7c4f54ee58c2626f2771c2b308553b7e1c8822d0c853b763e9817a9db718245844ed5948a21fa54ec60315393b3e0b785b09d9b096c2124ecb863208441894ec1821a0e5a75dc6650bbd3aa61d182ea9d4f19bc4574c0f876a0bc45c58c0e9d2b223c517888a9b3f367c2614e9380a6014402a85590aa2227c2c9889a9d1f185c4534e8b8c3611fa744c559152d39ce0868546967701d4039865f0cca2cea72ccc6f00f939565fe81e88edf0fbc34d876e851b0fbc34d82a9039e0a325a6cb4d1125394607980f100ee030a5a6ce51169a229c4518617115e180451a4e51914e01d4037861108fd39361fb8e4d02562732726c71900820fdc1a282f906220e441c9819f02520714100844c9c970e7c4864e49859a1bfa39bc3150e6e0c4a723c2450cb538fe1df83c1008d38f63a0854f0afa14ca4f6c64d04e627b45d14e3b881e1afc3c04e3984fe364a71ac7590eba19cc1d387a88f9f0a8420e805f0d9514de255813b008d052e29b852f0296046c3e74e338fa203da717c4d70a26173a712c619183d1fce1d183b307e61fcc3d44e23880e1c243bd877d0b3a166448a89170a9e246c35b86ad123a2a5448f4e19880e1df2708c6c31c0f10143bd4e03910e001c002885e9bcb1dac74082811389376e26b87950bb1375630b8cde9a0b2a6c68288329b8700cc40e867a9a471a5453448359c22150a416c87b000e0014416455785ae) (ReplayFast.packedGroup 6 0x3a9e009862b09ae146c680836906ce008c23f4e8b8c563a2a751c4071d1f350436089029d17146c23b4e698e2a240a72bc8f505b623ca71ec49d0919389627f8e689c4724bc0d488da9893312446c4df382c6105a6e4c5490a8204bc0874dc5808215da6d6c9350cde24ba6c7c07b021d350e47b88f3117623d419383d51a85323e0098005191d36265eb89630aa225c26bfcd630a92150409784a30aed358e257849909b935861e585490a8204bc25385769a27004c1218ba29a1304dc1e84ced86aa0e640cf81ea994f059454a4c8d882631d263bc6bd0ef131d635f877a98b70a84364486d88fa11fc25084668e1721b43854bff8cbe19546264bc3880a2a8a5d8c29304512e6e010822a956b00841144a95853e0076009801c8e632f5c3ac470b8e121c4438a890313162ad4394891b0e26259c38a8903152a1c2c398877d1736265c35a8aa302ca0c4c1ab8351119a2a644a24b9b8e162a54394891b0e621df434a871113161c4c4b3866f173626042cc8aa3053e0c441aa835111d22e744a24b9b8cde1c2400847318e26259c38a89030f0e1cc44a2831106262a6414f88cd016e2a8a3f9c3ad0fe52da63308df296870b7c5a14b3b864e2cea57ac32115e919a63348dc48d8f004c09580468d8b1b1403086c696bf01b46bf4b4d9966329a3f9c3b50fe52d2633786da84ab1d0c12a4b438eca334a59dc7251dcd2cb60348bfe961f1d245cd4afb8e3e1da23b7c7270edd2be63928ef695eb1ca45b44a9986622a62579c7431b1d2bc63a18d8895db12e463a4aeb8d623892570c72517852b563928cd8958b1d2462d4ac3852e3422425c19d10952a56389896710da1c2456186bd09721acc4ca877d132e1e144c0855915292b0e38a89030e22262c4368709156b1dec3c38783156a2512436c7150e261ca4436891b12ce240c20a8413081a24c45518ac3158a265c5028597159b343c4c04ac590da1ca448d87151206100c4a2871113161c244e44ac3882a104c55187151206100c4a2871113161c243598ab59392265a551c013000e0014415486d8e2a1c44394870910da24644798aa30d821b0c35687731c06247c71189c9121d2a8e43687290bea186c488486d87a610542018413081a22bc55a8aa31a321c54388886d120e240447a8abd8cde3baa55ac0130826105436088b3000a225c39a8c8f062921b63888d1910da239c4978d61131d21b64368dc90be921b61d6870b10d92a8e50886c10bea28ee30d893a9423004c003800510c122de39685f491671b0444b85fa915f077c50843f580f60fd2455c1cd1085229e0098005000e21da44fc8ef03be266244dc09100f9225e0098a3a803b001c63b40138026227c00e8d85112d223e1f48c5e90f738e459647b386660eb45c58a9a8da710341884071814e2e9a02ac7431cad014e042832105d501461cf88688073097412c81fa803b2d0c36987130da6226c02a805300a201c46a0801d007221ec009889f112e1ecc2ac83691066223a44dcaf10da501c638a86d2803b01c4369801d116e1e0c75348938a0a383a36bc19d03891b4e36b866f0da5221e03f82f88daf22bc36b88a690ff091432b46d795861b5c369c5dd1166007445b85db0c02180c45388af19be2b8228bc1d7062102ae1ea8af280eb0d7c28c809d185500e601c88a680e3007445b866f167622ba037c6a70f1601961fe877a80730314449806500e200e4009807500de01ce29384788073176c01c846680e3224c30d80650bb62be2032c89300a6014402a85171166019445580710156077c43f86070e3635040d4801d116e01d40398dad0bbe22bc32f86ad0c2e1c02038c6d3110e1ca40388af515d9019628b88b30da6007445b805300a2015435b871b1a820ce403288870e522bd2032c89301563b540ef806491170b5c18345178a2e224a054c0a9019d1b4e36988929107100c54246d3839a02ae01b88b3003a22dc01a88af0bfe1adc50088aa80e30c8419680ab110500de30d85fa806b1ab4536401d8bb601cc037805300a2015436988b30e3e00d46a0801d0c02181c44d803710fe229c443887b156a0b5c03882e9073602b4182830707a60fa40e6888b044a20bc1c84071803a00dc43d889b110e1b4c459860710fe1804039806f03462bec11281cd015a2b5200ec05500a6014401a8d41003a0196591887e803b004c44f86d311661c7c0388aa310f601540298051006a350419c8e7b05b207c403288a7003a221c1f489cb18be30143f0401d803a223c039806f159a2a32038c88b0da622cc02a805300a200d46a08013113e2a8c43d833910821cf4605801d111e0194038867713b62af4443834d07ee2e7c4534abd86721c7c0328abc80e3004c44f873d18160ce438f80650eb62d941cd855d00e2276c4438abd85ae3a8c4e28c0516bd01c60398071069a0fdc2264aa3957a225c02a805300a200d46a086d311661c7c009889f003a1604587873d14821da456282ff029e0a2c16c8aa2958b1b4c56288b2957b2bac5a64037806a1b4c459801d111e176c01b86010c0e21fc1b28ced15f500d601a871b112d226e36988b3003a223c039806f0c02181c55e46d79692229a01ac013113e156400e888f0dae0ee45d88aa111560e444e680f50026227c029805100aa38f401a889a9763004c44f8b3f8e7a2ec236bc013113e))) (q (q (ReplayFast.packedGroup 6 0x1cbc484828512160f4c6138bad1b2e24125d6c2851216396432f8b650a961cbc484871f07a61cf43b685790fea3c245d688fc9e130a144858eff87a62b8272cc72f12120a1448583d3184e1a543fa8e59120a19542448ae111f939663978909050a242c1e98c271b2f1a5c48389030d2a396259fc663120929b630685f68feb23e4142890b07a61cbc4848ae111fa2cfc47f8f091e4e159c7918c2702be350444b82990fea195c4828697120629b448347f5850a242c1e98ae111fa2cfc47f8f270ace3c8c0af8d4104f21cbc484871f0e7a22043b6858d138a1fd43f385790a8203d426f865f0eb62d9409385650062274c31f8eff11ea0e7c47b83ff11e60b6c6cb4f279e120a1448583d315c223f43978f271e46057c44b871d12063ca630885f69e473c8c2a14f278e5e242447d8f258a02279a791c72f12120a14485871f07a63c762bc8f1b8e7a1db2784c28512160f4c39789090d2a309a751c8970bfd3a3e0828396967f0a1459f890a9ccb1cf45204e33847a195a6a2c2930e012ad63178ab498330cb4479482182ce057c2a1430b8f2a3922142c1f7050a165c185890511fe208460c8cef8cca240260cc7171b0a23ea507c39f09f120860fb82850b3623f42cb8bf911fd0c2e0fb8285096a01843bb865d10ce240c2fa85ff033e2b0c206830b03d10a160fb81670eee225c2ff890283ef0a1448381f7081a1054201841311ea350447b8eeb145e19bc331854b120224144e8871711fa154447d430b8c3e23e20fbc90311e607dc3bc872f12121c8c1e98821080e0ff421b843d11ea0b6c5078c9b065a22ec2fa85ff0c260734109871d0616394405384ed01d1283e39789090e4629a462f482191e607dc3bc872f12120a1448383d30f3a23dc4d885a910410ac61d782b1084922ae3d487ad17921f6c4328e649043306439789090e46220447c85f50bfe184430f81cd1202235c181866f16c61c346d041f785423a8c0fb4535831e175a0fbc72f12120a144d888f705421c8c48383d31102046c47a84111d1d046e3a1839f05b628bc7758af118be0e0c1c084970236198c3d481f719dd0a1678483d30ef21e243c588ff11ee0a1420884150a690a163bc87890f1620841428d40904323dc47f83d30826103c29ac8f311ea0b6c1cf8743145e0e0c2a5854f01ea3512142c2850e5e1c8448442858ef21e2447f872f12120a1448087171a7a23ea0a6c5350a5e053407b42858ef21e2c47b878911fe0a14479840d11ea0e7c5178ae9120a152c2a789d111f90a1603087790f1623dc3c488ff0da21d941e9872f12120bec4d8841712060a144828a0f0d4322ac181428591021cfc3328aa115d215742af83af13b620845048649050a1a82507c01306f222043868a0f0cbe19dc33c86570caa08f42448485008e23f408a854f0a6a1ebc297814d1c65283e5fc8759141e23f2787c6b30ef139a631787069cb317d430b88f88e5f1c5472c89050e5e241c2168e689e0b058c03e4f0388fe3c06009821b004535162a188fc986f12bc6a2472f8e2a1b447818e59120a1c4c47d8c370a9615642a88f0111fe23f4244848712061cbc30d85f50e2a3c8c4858f031e021c4c47d855111fa3964482854b0a863bfc47a84890d2a3c6c7878d411e0a272c479472f8a86136c78b85fb1e3a2a540aa85d50e5e1742791c7150e2623ec2ac88ff1e061e143bc8f0f0ef930de3688c370e2a396448287110e861cf43a088f5121623f47918411081e350435e89d10912195425588749e471c543a088fd0e7a242c3a188f51e06396448287811d0e39bc78d8d40986f1c543888c369e4302cc02b4f1d89b617d478bc7330e5a173a782cf030e2a1c4c47d854b0aa223f42a1815d02122e4c02b4f038e2a3964482871112023c147818f171e3a241a78fc3511e313c763378b6512161adc4814f1b8d76240a78cc16502ce0c4a78bcf030e2a396448286a512053c5613182ce9e27004c2e0818d18261c0a785c1db15093c2635689029cb31c5438889010e2623ec78587151e12241c7898e590e2224043c784d70a36173c2a58aa09e271c5447c4f1183b2089a786c1e70bed3c1638a871311f615647824f0b9e0e23fa784cf0b1cb31c5472c8f089e173c0c38a87111202199439f8f0b1e1a1e143be87591e1f0a8438a871311f6152c2a88f0111fa12dc2a1815f1a813c3638a88f90c7e3c0c36886c50c3617ec14f86cb096e3c0454b4f0b8e2a3c2647f87150e22240438988fb1e0f15645504f038e2a3c0c4814f059cb223fa781c7150bea186c47c4f018e2a1c4c47d854b0aa2150447e4e5d833639740e54eff80260434082810b0912121c6a08047108a090476a8657054231f413883909dab004c2438105021a011c4f680589cb31c4c38a88fb1daa396448587850b2e16642c9877b1a8223f420784050aa223d451788f69cb31c544818ed51a321c543928ed50e2623ec3888901120e19bc77989051cb223f477bc55116c9396639e87150b2216546a087111202241c337875b07363bdc32e86570a7e121c1cb869311ea0104139826f1dd623dc77f88450bfe1e4c3898715112e079c229818f014a396277fc1e303413bde38a829704860a6414785f711ea1cb439a8eeb089e23da779c57916053b562bc87150d2a39a476a890b0e4a3b9e39e87689dab12e42cc86c31a81) (ReplayFast.packedGroup 6 0x40be300859b139e120c23186170c5e1c6c81781f68c43085c818862b0c421192818c5eb042e180423383cb08ca011425086170c5e391c03083d30a8e15041c785790b22166c25c90310342068c7ff83f720662e5c814876ca067178c4c9503183da0fdc7ff502f91d240b6591898a9fff0b3c3cd87029b3f2c9c6cf42179ffe1c4c10b502b8b022602803c9a50b02261210bcfff198a3ffc10b860108ce0f2c23280450942186c318900f0b22391c2a3838f200e1c540e5500780c206840f683f7200e1cba814c73d0e7e26827ffc5eb1ffd404e80989a2a04329044c0501f931236144b75013933e25b47448986a01f391c36284ba9fff085c41a901f090614fc257846308de403c2e785d1087a3ffa807c217201e20d41c7901f0906118c25b848907a6180480989990e424084626902918ce177480b5021934a26142c09020a027187c38d9012a03316044c3501387a618048098c4d0c022eb46338581203223940d4897ea04f23b44c789a31c82241a80fd00f106a0e2c082838f042e391c2a084b9203e116402390270c6a06cc13b820d034140a66d58c66a04f15e41e98601202526b64d68990a04b262428289a6a027404c0d081e5172e408e78d8c66a04326947968a3ea03f18cc31e901d83b217fa807c2170796403a80dc5591301406663385e1202f16044bf500f9c8e15042c8900ea02b15644bf500fa01e4042809c19b0bfd40464b2896912d628044b6500f989a26ac8078d3b12fe260c5008986a01f26942db8984842f085c38882170e26166c1e58540a01b4034462850712c5403627f85031191085e2f58216a0170b5c1814217842e0e2c41a4217842e166c804c541096e1de2803cc4d200e1cfc2ee898ca00f271c3ac893d200b15644a050018e421ca4490421da002242210bc59b07fa103402f80090f3a150424184af0796118c41a85130e3613d4238838f020a17440618047032203bc1b7821d042e09da801c73f132940064838905140224027ffc72d0f313ff62f584669ff7124c4094ff9820a04dc1cb4ff790862a8a7fac047090e305a7f9c6570cfe304c7f8ce3f1d1d3fbe0b1815d07313fb60ae807b01853fae2a889749fd3010c02283ce9fcf1e5429a43e783ca266a1f2c3e507ce27127f2c1c106b20be27cfc0071f3d373e3ca8dce9fc7128425385d89fc319bc2ef4fdf87fe11527eec2cd0c3208a27edc835184a151a7ecc6a90d56323a7ebc1b51e2129c626b8a709fab1adc3c04fd383b23eaa7e8c5f50bfe184c0f44fcf837a0be27e6c6130bed3f2e19e8cce9f93197c32b8c849f8f0f2c23d4fc5811e01f27e1c78b0ef53f0605a83769f7f10542cc878099e7302c7558cf29f7b05841cc8c1504ce09227ddc7cd01ed3ee62a6850c9f6f076c18c4fb58c3e3ece36085f89f6302dc18b4faf875a109a7d6ca950bf53eae30985fa9f5317fc35786b1000d3e9e1a68f689f4b0fdc1c94fa383be18642fd4fa185261c0a7cfc00510b13e7625c81670542001a7cdc401112e0d141ff8c8f06293e6635d86b9191d3e5e35786b1191d3e5638286fd04de0b3a7c9c7db0f593e46356878b0efd3e3e1a38b9e9f1b0d1c7b44f8b8d662a527c4c3c503253e1e3ce877c9f0b28bc1c18cff8a9633fa7c1c02308fd3e064aa8ae912b13dfe13582d09efb079c20983109ef71b043618c8e9ef31e743bc4f77804e03c22e6c0ef01d204a40ca85cd0ef13dd620687809e1316547844f738d560b0c3804f718d3a2f227b7c34f148d3db6203877a9ed72dfc3bd86b3191d3da60ef8314964f14142c0873d0ab21d745938a409ecf1be437882769d8b0f141e180469aa3150c2a08105090e011a12dc3ad0e7a3b142138c291536096c6f281211aa13d964338ac29ec70d5c1aa80229b6b36d44608329117936d619f832d121d2aae2098d968e9f182436c471f8e3e0fac55583ed15e21d3c6da8bc91c692aae1f58af10e9e1db42c58bc9138a2aac71a472387aa1c8a120c241000d3d86361877a9ebf07940eb863a9ebb1bdc2e94f5b877a0eec02349e393c60c0a7acc6c10bfd3d5e1fb831095232a445054ecd84c23b3212bc25d04ad3d561c78f229ea71aa43558004943f14b46218a1e93db262c30388e88027004c4f64537802614da000c013000131e60098c7898b3004c62c4c518026314260bc013182d001e0098006800b004c002468980261a225d1c0131745304e0098c128047004c011402580260092023c013008d27a600989e89ea309843ff4f4f8e5e242438c89909e9b004c1c88393047a04140234f4b8c2e1abc2fc4f49803a17e27a3c0130ade15b40234f458622036c18c4f4384e20722696c0131a592dde009859b0b3a2dda7a0c77b152a0c6279fc9a507be2522391c3290e453cf62e985d70946136a391c723023538fe0098e3e9e7709d413982f89b3f1c842c085050ab22d9c39e8c0b0b622c743b68e8105162cb26b9c5af1ae6367a79cc0130c3611ec23b852100451b961ea811a885f1b942174d2f802634ba79bc12f1b1d3cd6207839105361e0260ac16718293cce14f81e88ae7004c2b88573008d3cc62b685469e5f1cf43a0897c9e5b1cf44d24f2b8cb6195414d82469e4f004c003800510213c8e14c824680070d9c3c880029e13004c24380470ad603fc2a14e598c3a17da6cbc6c30f01363e0ae8d8e975b)) (q (ReplayFast.packedGroup 6 0x229a848c501129d3436686890a886b10dc21a44618936118283dc9a320f62422824c937134e341c48450339266198c49a49e19342198c4d245cd873e24ea125c061082d087610e81f71fb604343009090843b092c10e85cd13c240cc2bc83d30e264122847ce2311e941266388601211940ce819904908de423a824c541184a12bc824503398e20f4c300909d172a40cc633509da13a186c847509da10a40d4840c71b19a54176669903493c3173410e882120ba1e54840841d05420a4c381846d13c1425e49183231215420682e85cd043a31c4125882107a60ffc38990810af2164484b8f9ea103092c2e6905d0f2a38bc847505d843a092c1e9905d0af231c484e8b9518e21804840509d8af2180430a908ca12f42143b6505da0ba18ac847505d8c02319c842909713321c6c5d6854120ba18bc6c050978c2e423e6c08540a0d724bc83588f4a0eb24bc835ce230bc5173612587131042087420c85cd0af218041e99085204517360308c250a8110ce03d80bc843b092c0fb86011fb6057c219859b0eee1dd42c985cd21260a4c38187130e36087481a8c4d00a940d6499892f126e280449a45cd88da128426c443384963f6c0af8c7103ee18042a08c25093612dc257806108c6016c127846f08e201ec08180470e361c4c3bc8e170b9a105c21d843304ee068c83a45cd82be416420190430ba206442e6830d06a617fc31a4e178df218bc3c581c7079209da39bc1c704ed092e81a824b03ee0f4c84b908f1c2e1cdc8354eb78c3a3ada835c57920d6119284dc00500151cde84783cb08ca186c3188547021a1cd400b87369c2f27dc70b8464a11f425c1e9908ea133216c42b88291402002a847d0290c02423c30089f72121425e1e590370c02273c84950958c362a8a81ac24b079607dc2a389bb821a0162310c62112420c744a54621936226ea125c1f70496188250dca1b0a8d18861e5903707a6180463890350c42119450d85410b22423c30d8b950e2a414281ac3cb139e286c81a9093800a424642b8aad1051286e0028a1b08cd423e2bc908da10a4202845c99f158e268a844d0890e921d14499508992721d344d050858e421c944d3424b879615041259084a0d7186c835505980f24162842c3cb0a82421463883cb0a8215e41e9860118ce1c9484050858b264212843c055126142163008c4d0bba25944bf855918e21d62125c46505260a8412587030c2e18ac30083d30eea26643908c550af24202841cc4d0eb517be02e846980c21692125c46d094211a20fbc1f71042001c830824b0e2617ba840c76d18cd41fe2ee90798eb641de4a183ad120141a60dc827693c3128423145ef8bde07dc61285410af22084003840f07a627844cc872120d127860fb882120f2001a2f7c1f71042001c14c889713c217bc0d049e1a0c2092c38989e0a0cb0acc4a149e18496017414e829920ee068400481f7184a372483c89e107a63f6c08780410e36072c3178c550af226643909064a0fb0634023507b8cc6015283cc2a118f541de02e800908c6010c0878fdaa0eb31342f090738eb624bc1d18900a0a71c84393892093c341840fb821705260a8402e824b00120f4c3008c251fb6150407a810f0eea010c231846d0e061c6c82987f4849707dc12589e10bde41b483880070216059c2a28c25090e091423086570c22188c3665071853a41be11f81a0a0db103c208800693c3092c0fb83cb0a82059c7ce800718f62782835cb9720d340a43b6899a93c3059c003823f112e2782833d031134d41963b690319326268450089a493c32784818424b8bd6092a831c937125239e445f506185420a6432b424b88ce0f2c021824aa0bf1e54381504b8a0225ba81eceeb129940c630090308497092c81bc16702be1512125c009206d085e20a8413000d07de10b903d03ee412c237846d08ba092c24486551f3a1502125c05f00c2107420c80090c0220d40879059008204a4125871b0e262eb477e90610b22417a830c0090ba2417e5ca8c67133241740eb834d185602f418a505d9686236c497903912653bf630f8efca0b7141449650598256043a825c5eb2095415e4da895ca0ab2664390905199a624c2825c05f042e00242318043021e20d20fbd03d042e017c00483d30c02166c4e88541106a120c25b84af01ea043c094904b08de11742e8871b0e2607dc828904320a72de46268c7114ae1774497505187a618043178c71205e24bc827c2d914ad41363328ce0a09717ac231503d8bd640f2824c5cf087a1742823c07f12ce266428084e4a08b03bc07881310145410e2018f78a083334c493503f8e42266280ad01512c940f610b805f079600242338043206f043c2a350358b361512310c3cb0a8d085e2f582170c4218ac231849b139e15042bc8615172a18ac1e98f1b12bd40be2f18aad120a06a447546218c42085c1e98601205e40dc2bc84b51c8e319c39e90350c322e543b650358c4240dc25a8e470c02085c817859118ce1cf425884b90af20f4c81a83f7172e1db281ac0610c023ffc02284630c2e1c6c81a5037842e188441a838b205e04141c786010a82120c24484630c2e18bc81b503b91e226844c9890b207319947205037808e1c6c81a82cb04ee068c818503598ce2e541e98999193a262c55688a9128e096c4825033a0561db2818c5e31315) (ReplayFast.packedGroup 6 0x38166ae848700ba44542a181650b2a01f47028ffea22b03fc0848e05008d444688886550cae122424383cb04821c6c27a83c91e8a016414782370e06011c3cd81030a86170c09e4fc186320c447e08016a2231aac3548aa2a213334c49c910798aa1da2567ccd3125a2b3c49c502f929a2504567cc55159d3f0e2a090230a8d20f66c0883d0c71315e8608c569e8b00146978f271a5a350441490bd19c5315e10886a703ee3f0c62b81f70422441c884846f207e11b4817862f08e21a9c32a8e430796167429f871b09ea0f241b78f451ca204f46378ff500fa33c4422911110c13d161b7816b032e03bc0538f45126e24844a58ad712113d165bc8c9b1262312418283d51286237443988f69c0b33c402b4c5783ee0844883910908de11b4817862f13a21a9c13e8e430ef6167462b8657079614fc38d84f507923d147fa8cf1046e20dc7024f45808204f45618f45032d4446411882910220e7c671885aa21308443538d810ca9395e3a1892696f32de472b51078c2e00f46c08c569a7b260c69e8a40a1130c4c188801703c2323a820c3e91225408e0b090588423084430091092082441c237846d0c2e3a444cd90850af24224888845920461e546ed818d008e2c846e65023a10a408a888ce910b2a16444cd9085184a119c2a380430af2422483590230f2a0b145908702a047408c69e8aad221d441e108910920823a440fb84630086441c84285790c02440c4af510b8d620b1482f51078b2230942ca91070c72151c6c78fb720d5441e2a38d8f20d642e60f38318a083442410881f70c02410423686170c5e42e42bc910aa173441c54084670796151c021804518c6363c0b080090b4a018425c81eb1ffe0c5c1a290b8a083119438d90852081442e633903f2207422488149b19362188447951038eda44441f49102a213084488591050c5e44243ca8e91222544268848d60a22711bc23685cea223246464285dc9a87350c4ca510ba2163a442a08543220a309424d84af079611bc317805f00c238bc2e8871b02520f24023810f0012071c1278f66a21f24bc1ec8942a21b0424002510ba20a3584317821122131804883c71b217144166c08463094e15026a1caad131534f649983d9128d0846108846f08da40bc6a1862f08e207dc3008d3d0f16390c83a86b522030b1438150758b361674849506b800a043a817c5930f12173c748c567150134f63008e430b3a34f42778c711fb603d482c8fed0e360dbc077906a9a8707dc721859d0b36350c13e86b5152a381270bc01d1c0b323c18c4d4383ee390c2cd859d0c02424c0fb8601042218bc6a1871d09de3f6c07a84590d6a1dec37c8e0500b201ec0818319008e0a5c70b4e0583c20a8c1168c71205e24bc48082d9217a0e126a1c71b15020f2c2a085931a7b34f4556899112ca405458d4d3d933e25a469e8982842307dc83a86011b02118c23286390086011425084a71e62273c748854101ea41640878d8f0b260024002824d0d6a0b0c15187030422084c0ed878b18e21c6c70280e9220a350c5bc8927217a4404645891ca20b31c46a1904f220724bc5568932a0eb180430b86190d5a36042318465004e1dec3c08043008a3cc437c87890f161674702859b01ea043c6388009000a093415181e70e360dbc2758e5120d741d46a18b7920d624745c28c8aa0d741ac880d0bd00aa2ba464290ff87aa250a87ed0af0eba2a845c2507598e2350c82790749a87350c47f50fb932e1a5c4ca50f98b2212ea87bc40b08122a8a529ca5300b543d6003882aa1e70a641498276a1e3198c4a44e638812398a51fca3f2021422e5008968947f28fc58d908aa1df24641918900a1db08f432d50eb91360052874c993146a2692873c6250c5e118a872c73d165d438e086882a819b166c35e80cca1c3418411e86570cb6122436650df9636259a86ec163191d436e48e8663123d436658d886283ef17ac0fb50d7926e2ae448450d599a624e2869c56b008d40ce86890330eb1434655c90cf920e2a5c48250cd85b239e285bc05f216d432e54b8932a19302b445f50c783420162862c92912de341c47d45358f1a14d2861c5090a022312860c4ef15012f4611d8bd1000d42fe0b1815f00fa015a85ec3a3073e23da85dc743126142be4978a2f128507de0fb84ef215d3e861508fa0a17342146698933125e423c75d5051972a414285bc0610839424e0039092a16731343ac50af950207da51fc4e112c907de2f581f6843b184455141f7843a208451f90b3215e42a40fb83d3216321643928f1c843b208485990af043a166c85850b3904228fc10e81f713ee35442a0823d1b0242cc32b885900b2016c1e98695206e309c69650b383ee087451f89f700b2016c41080191fed40de315861b0d992d0e0028854947f17ac85781f7043a40dc41090b30e361c4c2758bad168628fc57680049687107420c85410912421444b8f27191e3e7c18a8435168528fe2bc81f721660f4c42c8c55147d42d66c08547021e010c23150b3a15e087441089d12163225c7fb50afa0c20872856c919065a232a81bc3cb206e42b465a8a1b8796286a856c2a10ca908762f5821ca15739cc41550a9800a12d4739507b926e41ec4cf50a78eba15644b48bd912d542964818d071261428e1918910a1431c8482989a6a13f1404431509d8d96))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a9c7fa51759c8e016c8b9c6551e621b320c9c5eb0795025e04b871303253fa60f38310832745cc04b8fe908ca186c0c9899b172a42928b9c715012d45068a080bc8327025c0c991718c1e186c38984648327025c3898192a2df19bc6704fe9998a025a0c9c1f7012e396c2f5846708ca010c022862b0c6245bc3c387150efa1dec7f4859d1cfe113c2298369032545be8b7871512621d0c8b0516f9cb645b680d8966a2d715644c24e5b8f0a396a8b4cc550eb9459e62a875d217a24e447a8e451249459658d8928a2c72c6c49e51618eba42f447a915f953624928aed0bd225223d272bce570eb9456e05b8c8ea2b31d743ac8b850cc624d45178948a2af0cf44a240978bd6025a37dc6fb08a9455618880d50631454e28488c2824304842155151930634ec4b44b43800e2d0a8a7c01d191e0c5a8a6c6630db5452e2bc8768a29324d46838906a28f01ec00b4b3f967e241a681cd03127145163118956a28724b42ac8928a28305948a05019a032269a8a0c15d0a8940be8178b3916ce24b289fcd6d13b932d62448cb4a27b08dc89dc2bd04ed44e612081a08197005c00c80ca9907122464151378b0224b289ac90b06662532899c94507b224c2898c489225f16442a050c78cae2a5486386cca25b258c47f8aa91191430e861896d0a06234a1c2c38507060a0c119512b800a040c0665129875a249288cc6a70efd30860968c20a20f2a1485e8bd91915422e1b780e882372254494896b122624f4224811aa0c7418c49444698cae11a4020810300b2091a832ccb31139418e1d188fa9f27113c229836517753cae83188f49bf33e4c0d64a8592920f5448f44498892244a51fc4e5024a13822d1d06511cd11c616d892088df229c63d887688db01dc00b444987aa24f2108d08b12c9025e04b8e9104221654882854308de11b46fc4211842228fc04b85a303ee180422485790b223cac31a8aa3210a3cc41e5871b150a195c34a8470950b0a5c8838a8522513cc632a829b0cb53cae51f80970b46112484285911e563cc400280071e4e3e7c683871b10893cc635d865708970a5c2ff4449842228fc04b85a31d2207dc3009105222615042a1846f08da1e6424484870ba204a422484470896011c6c7906b062608dc32b82770d2a068c798505d86460ce445e4f31a1d2178c49789cb1231168e748859313a244142a0854308de11b424385d102aa04a4234d06b019b447c0234097947e08440fb860120ba3cc488c80cd08d2168c02f805d02ca056c0b086cd22562134896903f0f2e15e432b826704c6114c03e8097225144b602e82470cad44ae2bc8cf10cae2b0c18c9106a25343a44a28d6911ea36b461445a3842228fc82e8f31223203342d18bb30b49441e8748931158a246a238d10721d111a654084670796010c02285471aba318c00485a308d1033688c8211147e4174798863308da11c40fb80cd0b3a430489484f50e362a8c88f859d0d7e3ffc32a86570ef601640e4853f15860a3c3ce807d04422a141b28c6ea253119c1e580430a8e195435f906aa24f1afc64b51259ffe0162891c7630eba1d0c6d65121926a2ae4483511f8d7e447611b8656a237042402b5119947e417479882111ac2445e38d9103931624c4846c997120641d633780549e63187c5278f2b1b02118c88286551e62010c35d816120d51dc63b88fd4a0bb28fc10886351e5607dc30090750ee21c6c82e4771949e00f42ce87711086195c14b88a6a0eb28fc10886351e5607dc300871b1faa41768428cd31ea540466d685e09ea736b4497908f0bbd3cae5278a8108ce0f2c022865b1aba09047954acf989a417251fc21103ee18048608acf20ea42342bc8a3f0b2a164461290850a8e3d4c70bd0111c2d41ce87d8768947f41d484685790c0241cc860860108ce0f2c38e80430a8e363c51f508da18218042a09073079541f64998055120941d6638860120fa41ce38d9067989a31c42ee9072a023076c188831906a610ca77ec6c303ba17fa567c2110c7a18d40fb860120ea404438d8fdb20ce15e40b09085159e16447a9909d03ce42e42ff8d8f00f60a6c0208efd002d419e31e846d08de18d42a08acf184a315c88985d100be01842ff8799031a11246c7810f062600240f4501188ce0f2c38e80430a82151c6ae8d8f0af242148338a3f0b2241ac85c9102947f40448338c4d18e226ac81a8a3f211a3bac2ac83e91282289c48b5075a1ce1c6c22c8fdb221231c483a86c30bfe31ec14b829100b2071c081804704ee44461cd9082a2131e0462b8540a1cf31341e585410b2626ac82a8a3ea16b015447f50b18a02259a83ecc4d0c022a041e585410b26417685990558bba40527a9d10320cd315e25b8c24959f421482e4a1b924a0f7c4864211a1822b3c62b82111aba0f2c6c0846f0c2e13ac38d905489d7061c6ed421198ae08440fb84eb0d561ba43528f530d522a547ec80071f3e3c9c81f8319143642d442f871b19a60fa4858911289d72b3c62b82110caa121c1e58d8109d61c6c2368617207e24c483e8cd288d319642348246a0fb1e546ed8dcd20f93ffe1208656959f43045674e058476196a567c211159e439c3178043008a126c882854718c600247954acf98ae084441e846d0c2e40fc8888d5d07961c6c27a8e050d2a1ba456785790b2a4422567d113159d) (ReplayFast.packedGroup 6 0x4348fc89f70a92438483084870912011c8f680049ebf438c7af882aa1c7391c12281a10912195c14f86cc9ebf04348fc89f70a9241845d6854b0912001454d83fb1289032e4cd871901953b8e08691e313ed032e8a290fb205240fc8fb91f101951b1602c8b42819726647718f5f0d8a068c0db90e307320e44086810507363ff442280cb237d438e8fc91128d8b3d7c7718629228a1b148c981050216011c87191fd034207548fd51fd820a011c08586c5047e47ee00384830a82128c25d50e3a3f221527afcee30c52451481f81bf1ebe438a8fcc10d13ee37ec1c985491e8e434c09d849d0aed3b8e8a28ee323ef15e481f902920e545e6481833711d13b8e8a291791dc647d608591939bf646228bcd0fb205240fc8f84ee38bda3b8a878d0d3214d3b8e8a287171dc5403e1dd8bfd23253b8e31d90fb205240fc8f88ee32312041402390f1201e41bc5fe839b22f22652807c4c50906403a878d0fb23e246244dd90f0a31300041c950f1a3e609245284ee3a07e40a487d91f10d8a01140208dfb021a3b8c030823522760e4413682a32312078400c50a78baa11cc2e94ee3a07e40a487d91f11bf604348f98239000e0e441cd83bb0f323b8c87890a702d6152c2a084af0baa26028f9c05b154547c61e9876aa3df15e477351ed82c647b2696c0051a5947b609c807ca3d70c6442f4bb5a0c22ed2869c56921a547a683086ab1a25479e24486a90ca9471e1fc91c6a3cb0ecc3ae4dc5808a37128f1c549093a38fc8f0c393072e0a6412451db9b9a011a7fec27107a1025e04b84a723b63ff28c5c94b075a24228b2d18b03d531a66348d02a117009c8455163a2ca28bc8b150d99a5a001c86c50f18eba1d6486791df075a43c28efc9a1120a39144a351dd899e43e28edc4ef012d47663328942a1c7438c6fd51d79eb60e5239cc4530e7211328eac94f0a16254a8c5c297231546e64d5901323722a5c8a851d38a7637ec7a351d184720e628e7c72519a5473630d8026a397245c2ac8912851b0a344c151c987220a3c227513b9eb644ec02351c7858a114a7aecf5d0ba147161bb8312a387244c56e88c4a1ff43fc49751c1814e2c428decefd0c79462e1488276a1571db48558b03231546e64b59183163544ee11a913aa36f24841ef894aa363250c52e8918a357076c15151a9875a25124dcc9b906520cac46e5171896212e438150ab928e297448e41f7858246b20c9c78316fd025e0c9809722e246a204bc1f7012e46dc2f581930e260f2a0fbc09703ee42ac2a0849b1e9942ae0fb8097179e064c8dc8e7322e220aa0c9d1ab0326025c0fb91b1237a064c0fb8097235646c48e090ab03ee025c8dc91b0a383391c29f90e6a37f20fc42f51bda36e126c8dad1b70a7e439c1cc823d0486011c09b882b236a42a28ddd173237314fc1c951b78a8e0e3432d51b582ca01f28d9c59d021a27c485451b1a356025c6a8823d0a86042c2a08489032607dc1c889f704e220ac6288c7d000d46be3538780a35b075415151ab832646a62f59184a34f262c8d2c6651329468e87d87690e8a26528d0c6b50f1644028cec99f155a26427afc23923260e447af83bb231340a44cd90fb231120f648e83df128d0bd600b801906360c8c18b885e8327025c0fb82f5149e003c2f5883d03260914003910582160e6241ec6170c3220f23b8cb231051064e17a87710bd6025c0c9861f1b02441473986550af2216c42c91958d2a2b3e3908ee683270bd43b885eb012e003c0c98601159e15e48ca810d1ce642a41e5816509ea01f28cac85b10b21c8441c8ee6959f27dc422800b104645bc414477183ee1dc217ac5eb159e185c30082f4a223267c4c6890511d624740d4883ea13319944aa4acf8bd6025c0fb8acf1fb6042c08691952132467430f910503b240a48cf8007047e44441c8519f897217fa8cecfdb020a18f422c804704720e448cdc39b2052420a8cad1090b36426400386c308dd2b3e2f580970326180423384650796011430f8e731aba15040e591952132465c2c88acea33328044a15197a0de078c00351958b36426483785f308dd464e11c81a0a323081c151518f80b2016c02b909ca31b3aac4ee518b9e7e247a5dbc795176d46263b5894507be246a8c3c58112a5460e8b5896aa2831cfc4a28997227f0eb45ec512f8472011a771c999193a3b8c39f91789dc726744a38ee311d5439e122839883271c6c0c95089928619944a342f592b22ab44aa4193832617ac54041938e2a064a146c55912d1064e2f58465012e064c73991830c2e0a3417a90891c8e1804567d029159d422643188290016217442c855921c90bd62f584652306185c0fb86010ee2439a146c5eb08ca460c30b8467008a025c0fb81931ce618048c0828d21ce0bd41dc83912112444e02c8248a1130ee41c8918117fa0674897906e85eb187c30b87992226164417a882310ae20a45b4800a85eb001c0f1823f20de0bd41c8428d812e07dc0c9918108ca187c30b8467092239cc3008a4f0ee2391c42c86550cb6216c431801910461fdc00585010e7a1a541169089147e217c1468b8f227d078600381e120dd42268448319069245028c1c097032639cc2f59183230b18046a151839c8e20aa8c0c10b0b2a15128bfc99722fb259c8bdc99520362a5a8bccbd9132d41be8378006a2ef)) (q (ReplayFast.packedGroup 6 0x4a423f6c0cb131638b406980cb133218d481f86010fda437c481873d132e19bc45285a9207e14b43ac8bc71bc6015457d8dab0eda0e6c09389310d360f4c6b784df102612447a650df8196034c31a8e2d207e26644cb866f0fda1cf43008759178e2bec3b681270d361c6c6b7c96721be2c440a7927f19a91fb64cb85a9083e07c4300852d0b1a1cf433788a50eb22f1c093929b0d362f243f6880f246a137c2b280311add48d6452858d0cde1cf43ac8bc725361a6c5e4880912ce437c91a8ef989823be294dc1270e7a1b6c36c8c2704b238e42498d78a5330c8c56d5293848a0682716c0d30196266481f8e2d2526262a94bc673252b15745b25293932e25144c0902b0e7a19bc9248b6515f61db42ae855f0d360f8c66a5291932e262c4b3901b21c938b606980cb25221c6c4cb898b120638b44a252918b52034c0658999207e18044cb898b12ce251439e8b2f0ac21cf43378967114a49245e38da10db21b8434d8421246a1db2947c8bf145e2302946c56909a2173a069c0d313354a2e33f9254a51309742b187fe837308e40dc8f66a50f0a3c3814ce982ce33a2747ce8f020a4a1614c83929e270b143558f12a50708d41c84c9798261aac64b52819eb60fe4229422186b206f4110527f8cf2177c12e8bc69a8f351c47a523da4ee48f293ec2cd06b21e54762844ea47f135491f527b8aba19dc5b252518d02494293cc905074624ca93bc679074a2f1a93aceeb128949ce02d848ca4e31d6402a9142a4db479c9368006910f068c443526f90c22844936c6ab1ffd49ae3ca8a24a4d32ae44815267925a2ae447f5265836608ec13b526386ca063c22b5261926228bc4a2525f924e4976517893aa4b704248f3906aa4b3204402b805b002a0064517822106b2284292bd0d31aa149562438e46a4a7218c2ac885c9e0b47e478280049fe33fc402340d381a618bc4ab5251877e0b2411e9243837a09da069c0d3133148e60858dfb23e148be628885aa447391c5e79101890e3d6a834c73d04b6387e1f08e1e9757102c2048d2c81a7032c069898a88e73d1c6a84287847641a2069c2870c02034c32f871b11d2338448140d3a202032c31c922f050e335c81f809701a623a439e871b19a6240c49881a9066e1da434a876d24460f4c4a2879b17560eb41788f4d00fe13dc2399242a4471db41e98cd723df3d6c7a64bab8a963d1c3ae823d17551b8e71f8f4c81a7025c0658639207e135c28985670dc644c427b859501a643ae34a91ee81a73ffc32a84790a7e008c06990eaa203032c31c82870af21b8c8154cd78cfe121c26984590ada12b2375c06900d610a2371c5671c5e1e549114287a45e032c31c903f050e23a44c58967114a1b4439e86e30922134c91f89810a162e442db87690dd61db2371c73d12ce2294368860119ae251437189810a162e442db87690eda19dc375c679051648e2371c73d0f2a1bac880865f0de61b8c3b68bc71e262a9a880c79509ae1cf437585950b221da455186952201335e39e8cd712621db41e98f4d1c7e2c8c481524f800e20a2926c0051a5d492e24384d30959490e3818657051e09b4167523d95e632da8edc8090985419683288950a16227275acc1323b537a63a48de8850f48f4065922f0c7223a475a902a83f733f4613827f050e07ea75ac5790dd6251419e924a8dd7135c91f873d0f2a490c34a86eb0d521aac6138aa307a6061c2298eb50ba948fe33f8097247d492e2d486012492259c39e88a3114a163428090df13b648d43ea82a707c210a4613817b051207f406484e4a1bf259c2b090dea49319e41d78bc6a48f1cf42c289c513b6157c1d8875ca48b125c2ee524389ae1e5492186811b99490e023818d21e1490611e8046a47f19fc243856909592c2e1d88b0b0eb948f6065898aa477121c2564819876a206291cc03313b620344e2923789863a042da46d784ca1b5a70fc8a31c3d48be9178994a46b163428089c513b648ce2b18e6b0eb948c633b85dca45f032c4c58601155948b63ca922b831e29c2914c15502520642913c5671c5d48964ca88e9120640e44c552239442135c28985671c5e3d7437881550252025c0c8847901c613da910c903128a281c4c5521f9f360c4a90ec4d5008d486e19e833f117148663208958a42f24d44e5891e96eb017c2ca8b748197032c4cd52158a8615e458852138ac615843d452118c52255a907c0b5002d032e38c80caa41b0b644815209825e1522065c0cb2411428e85188f8a41723ec1918912a41340fc852520780ae218402c8345229d2d5e1c0876b045a2d5a902c337068222ea901c9110656237a900c8db065624322f4c5e9012d032e2f380caa3ff3d6c7d251fd892627728fdc651072d47de1dd82690721191e1168647132947ce3cb8456a36f46dc4d351f19e8e150a8f6c10507a1478e4a7855912a546fe8f990a9a15227da8ddc40f236b104455151758b363c3a889d11307213d7e3598702990739cc8ba4b298816102400341bb87320a8c08580068197451406581bb165221648df8c831ebe41840b38f9e8377391c12290e3090e122432b81bb008e1b34082906121cd2ca638c80cb228a2ca46418f5f20c2059c5514f5f990645cc29c8487236a46ea594c73d228a032c7af91bf22ea20ac2438489048a06ec32b8d51008e1b348308b28a37f) (ReplayFast.packedGroup 6 0x122443a4d05838e4ab406581c7222e1df43bc82a125723414203815f0a86152c93052b98d7a12dc6388c4d254e150288bc0cb222e1e340e383cd932e262c4a28abd1261099e4f4826707994ade450898f125e250c3918918a56b05640b180f0a5673c9c5088e1b1dd542be85787590eba36b4337839f1291445e0e391172559386e00280071c3620a2958c359036a0be2957c25d0ffd4ab64cb898b126245b433792ab8e861d62954cae5123d27ce24389f2a54f152c3ac5275a4ea1e02952c4050f01499602b83c9036606841069264a53f057c3c05117838e445a948c2c70899341600280071052002c337871b1a0949d63ce8405224d49be26584baa4b724d47758948a4b31c6c481523b89561502917c6b5080a1dfa910c41123f2015a904c5430baa45160aa812920d5071e8a281c6a37f040c0028483008d46d624e85489c7b150c71e854899f735041d18f2687430cf41d08ceb19f546be29d8dfaa3232ddc35a840f245e474c8d951858912461490489d08fdb12243f641b9877e06e20e3c1c71331461660991e69a7f0e7c3a18eeb0702197c69f51638e4224cc572891ca24f101c5514f6b881a3dac7a04ff1a44226527a2c947075a444257ed06b15f93ad65bc870e9c77104c3bd41c7838e4612703c9431dd624ba371cc7121fa450c80a828d0cca3bac49e8f07128111a60bb875e838f032c35386e3038e1bc4234806f1c0d38ce0c685d49c0f032c92c865f0ef2166c7038d049a5f0d9422a4d059e4e01546a04469838e1a0406584691a0a164c92b4d058196071c3788469182604144f886a70cbe1b8c69789ab0ef2166c2ce8d05236628446a0800724a620ca682c59d0b36152c5f385390726285c2078d049a5f071c609846901961a9c340856f08e627442ce91b3154618e62078c5100b111a60e3865f0dc624c41d4d0bd0751071e0e3925b01961a9c0e3878b24b249b494886e3254a11a44e887790b2618e4317884510d71e2c7034845800a3c9c6a08d2f10520e8c671463981961e2c3538639254e0b34381446981961e2c95286a724b249b42a585670ade3d1c75a92a7099a11a429c91271e4e2ae46a04469a4b249d43bf41c7a522032c3538469038e2114317886b0ef216748d9926d10a921ae35385671e8e15b495382c90e05071e06586e3252211a44358e330b3a49b42c9859b254a1a9c04b8e3b0c5e3d1493681c7079201647f891af22ed3fc61e486a721e61dea71dc63909b21c0c1618aa29c67167493685930b364a943538f471c7618bc94f486b81964a8c234d291012e1b8c06586a70f121bdc43583c91c6618e4234859b0b3a1dd49368ff124762a8c02c9163008e040c04a84f7027a14ac06e807ca2c71be48b1823723213fc62ce859b0a963fc47a3446990d61bdc04b80cb0d4e46d44e88543247611a28dac86b1c66152c92f4e3381961b8c43583c90f124a4404b862f1c66166c2ce926d038e38ec7a28cd700b2458c02391af8206025427b813d0a32065a8b1c2371ecd38ee2ce859b1e8e14e48938f449c674a4466b886b01961a9c71989d10a8611a688a926d08d138ce371886b0c5e152c8df486b81964a4435388450c5e21ac2ce926d1c6646cc42a4e339c663d1a435c6a708e638ec11e8659235e12248da4845a5221b8c0658c9d22c63d1c6a891b313a21674937926d108a20a441183ad10d54a9e951859b09b14a96021804522ed4a8e3538778a53f0b2426c8702a5231b8c38e4d05800a21144318d0510c149d6202929ea4b701bc06551bfa2c21d0c84788f50f662492435c1f310d5458e06586a71c651b8e38d86e29fe314e48938bc3800a46fa371c0cb1fe21bc437186a724b21dec8ba8bc28dc7032c9488ff10de2197c371916280e7008c039524b8ec61d6c3a19142a2c7498493a91428dc719fc60981050dc627c420890d9a2ea2a8a7f8d29101961a9c86c8ff10f164964936924b0c5e0b3438191630086274426c516380de458c8bb5259880e16743bf524b81964a447f8809721b218e49258ec524b64a8c011806f00821a9c32b8f2324b14a8e020835b01320624953525b9fe2025c86c86392496032c3c592910d4e3ad402384bd099a33c44d5878b1eda1dec3bc84050af200146f392530b5d4966065877b0dee01ca8b1c6a719e206f416491e7223e496c92992589fe3259c7f89162a4b7496c002859d0a8546fe4088a2f10c1458e948901b22c53fc686c80cb2546010c02081050dc63fc44f88411048a46fa951c0cb22ee494486c80970c72492c02380cb0d4e33c41df90df1055436694880cb0d4e43646e2878b2546195c32a85390efe4a9479152a78f16289417c8451038a4a96203926ca5470ff43bf853b13994a86208906d000a218a94fc00510554a7603f8e74a1b3152c86c9260a3132504517892ca1b34a446e2854b01961a9c8f491e70caa45dc29c853d02724624782841121b14a6e2ce8aa29eab1dd47aa8548a523032c35385930f121de293fd0df10b148d60a1817aa19b233c4b490cd1265437e11e8ec09c5b369c5b54b57928a0ccc48147498e920f641ce82d916ad35be26e84788197032c4cd47ed90ce11ca069c9fd05f1032e065898b0fda034c4cc903f132e35bc39e866f1302240c81587690eda2d946058de30a0a1a6c2ae8a4d19a936ae38d89aa9adf032c06987ed0e36))) (q (q (ReplayFast.packedGroup 6 0xb3453d85a502ce27525c1c70517061bfa566c931159a259a63ac40518e934061b485211a014ba646a8b0d12454b9e20292e4a5c7001497152e58f061ad43bd4bfb8a4200843188c930b4a05940ad8bfaa5c7001c43152e1894a137296fc0a113314b7616381bf0ab54b6e28e81850ba54b6622d8046a5af147426b820e8f571a743d54e3595e238d2749c6611d2544ae084912a9cbb39740e44fbd82ce3ef2514c721145139361e08e4ca5ab1adc969c7850ef2165c3bd81671d45352e6598d4a9ae732cc6b94e1f8e7a387a6d0c06d1b4138d63a18e348b971e542e552078e522b92855c76521553c160868f04a05f1d948174de580d637926b7c0151add44ae5d9912aa25b4034896515998e2456287ecc7121f939764178e5ca27f1cfc89f51c987f247227dec05d1f793b563288ed48027091400947a78e521e9a789c5c31e2546162cd91849fc3016c9034a298e8e28a2712c6031fc115362a68e24a5a3185c5374c978082325a94cc721253118e635f8638a177166485d4221858e08828d9d1b313ed413e3a1904e9d17135c7454cc38e4e330a634c37918d1429620f90a4a45f1e2c917462185be18823fac71b0fe92e6e3b28c548a6f09d429b455b86ca2e6a043c0870ab639d2967c06900d610aa965c58302e216c2964c4151e4d479e33e91e6997f40344689007197d49d693a890aa57f25bc4a6890b12724afc46a40a18e220282963c51f06d61cea852d2c3064e22ea781cf311096196a774c24b0f013a460af8e3c86bb1e3c28d873b25923c0a050c0a11dd20d744ab44358f26147c1b4873a86bb1e4c08d851b086a1cec5ca899b06ba429221ac7930a361cec1b483670046396c21a8e9108f93ba64c589310e864b1c4cb89450cde3ba213dc2db064e09ea963c0a1258e3a9c4ab52c7a58e4b2c1ab834b12ce240c966cd9d11994b2e49880a1258e0c6c08d894512360f5416d92c51c1223344ab92c98f1e135c53880e708fd3c0e3c784d70bae173c09a90d30322017c02e8f030e0e1c1434086ce8b970b34114822b03363d0c0e4845704e6172a963c0a102361e3c39d92c58a36255a961c31d06422302050d2ad0142281435a8a610f0645d43be92c102be15242a1849d14ad4b060028dc914ae010c24e810f0a8534466b08d7f090104ae8b6926081432e5438a89311a22240a03cc0790256028295fc2d91531499e86d92670aed436e25590daa4cf04ec09a8456a1b7128c383508d8352262a662c969174e260a08dd08d198a046a846d0db1262262c933908ca08b323c0029044a57b001441452b9863e21ca959c29d03dd4a762558692a4eb25bc6be88d4a4df0b4422a4d6f80b635ba933c71502354996257849909b5493e8f18b64a423121c2b48540a413001492751b98f0e29d27aec98f131a2bdc4bf46fb9eba1e3c315862d004e0da40c7851f01e2175c72881630df53d761a8862b0c5a009c0c7851f01e203cc7ae80b50ad6028a8b1c19b003141068208928a25315a42418540a1b7436c08d5107882a2a8a86dc62b12ad433620a8de6a06713547624f37863e2422702c5411e6e152208dc11b133133fe20284071a592b4e4828ad3128d295e25b848c8fd324bc54e89348c77251c194891c88d324b4492890d08d222fa125c05f049518ce2098780886734540a44285845a458a13dc3d51c110506212842704f605043f441ed94220f54701411b8c6607b40e382850c761c5c08d8c7101961c644988a570d2a26c470290330752152c2a08543096e03d462d8a95219a0c646c78433025214742e884bd19fe26744758df7128d429e1a480bc9c0b24c43c689972066152c48190a70746063c5ec8e04a19b0ea485e8b7921b6441c1c14cff8cc6265a52bc7790f021e341e990bd14ae24145ec890694af0b648198cff14ad381686689049363017c02e86c88bdb1e3453a4285a42218ca08dc1ed0c66071c06582850c7638142f385ed0e3226c408d50f18faa05ea4d8c6bf15462d7485d82d5079209dc32989b0a1771e3470c4f8787a63f2a72bc3ad1f95381635e848924dd0a16065811b0d7e18cc2f38bb30e3218a40e381ed15462d7402284db1362194c1428543241204243c69264850b046c06586330bce07b4314871917661afc551854b050a1df43c6925e93631524702911a850b101c1428ab92252395a08dc0cb0c66179c5d9871903da1c5c3c0865520c2121c06587810ef21e3439081c715463efc88a8b5d02c626c42a18cf10236152c02b929d00f92ece35e8bb296bb434c784854083db18cc0e381ed0e2e46e22f4c07b16ba152424e854283db42ec31985e9038e032c93a862921e217b438c8d7f00e61afc35e8aa31f0e07b4933854b0a82150c329810925793e1e20a8c2f1f0d49d631987170e32478c933d26712ce24c46878902a177071c85d90f1237345b48dc50bba1e2032c0e38d05217649d43bc50bb8912197432a822d0cbe42ec1e98780a17742ec3ac854b2286472c2a282db22c703d41c351179ffe44ac02c50f18e2e18ca868c8890ffd432e86890cb2241410e24488669a0b410c3c046338196071c31991171a0a18d495f92b90d2a4acc1e692c122c61afc551818721e2429c163854b08a60e6c891516398e231343209162a5830a8489352b394ea1df4150841525654afe06591170ef14af60d08056a577) (ReplayFast.packedGroup 6 0x11ba5dac46f172b1aec5a14b5d8d2e25a2566cd0b13111bee2fb81e3033e44147a446378bfe11bc0cf910486db17ec54a85f486bb1874509821a843f12dc2fa421b803217ea050c19304361e142c98e5b0142103c20890d904361c4439781930b26028472d87850ef2387410f851b2376132c35e85cf0a9625141d6835c843f086c388872f0326164c3c287790142396c70e821f0d7a12dc6268541128a152c419435d989a1d8a10fc411081e2d0a10dc72b0e5e2b340c9821b0f26087c1ae85790b2216544ab851b12ce246c55193571f061cd48e48f5b0ad217640c7935286bb086c0c987930e221c544ab851b1d4e4a341ae83fb07f22a8c26585cf0a9618dc869435d9eb6464c8fc900e843f064c3c983f706a2291c188835d043e16442ca914e843f0d441fb81930f262e5410f818f0a3a4a347ad845086bb0a5c148839908aa063c1fa421f86a20fdc0c987930e221c548c98b95180210d40c7851f0df6087c079421b8e221c540c98b5d0f1e0d742c88595176a255c28d862b09ae1cec23f933d04360db40738dfd235e434a10dc62b267a48fc10d4bb583262d743c789570a3618ac26b873b1ec611fa1aec19316ba255c315835c972b464c1fa831296eb1e3c31692c696bb2e540c98b5d0af22dd4814907313352dd638885950b222a8c38a8bb504862dd474693511da643825bac3910732041429d853f25ce320a5aecb5d0e5e1c444c58945140e26525aec7110e2a064c5ba90c71e9a2d749a882a121c31a4c13a88751daa4a127a6d0c7232647e40828f4d25ce3ff4871882aa18f01142b48d50976b10246898243152a294418c831106ae31125bac1930e221c545ba8bb50ad6434c11e90e121ee4cd48fc92e71ffa431a870d0d3047a15ac2b4933709124cd4973865a837706ec1c8839904da47b231bc6370cbe43846264f838f26146c5d784351f054d5e26885c11eb60af47478046a6ab0a3c1c8500f872204144178047201e20aa9a9ce29119918de5b2899a843718ac601821b0c6e1c14383829b1c024b9c1c8533d9da64cf420d523f8c56300c10d86370d561c128c0c2691d813a362b48487230239cc7698a1710552d7620d859502163a3491f8b5ca6a34184870841b21a616546a8534f92d63674468534d800e0014508800b227e215a9a5cb0911d12dd62ca8b74a693243c71488c0a283240c8a08994a68f4c3497353458b2a37829a1ca5100b14d0611682a28b971e3c31685cb258e009299fc31923b30fd41cc483d990a20f41ef91d8a5074a0c023533d85261c1299dc9f7047e016231bca111f3e380c41687a71a810af615e9280843f18dc10f8454a5df0da40c792eea67308f463c865aa66f0f4c5ca92bb0d2a2f344cd5335a1a6437c5e7882a80a70b5c0294bb593ee15048988d511056001c0098bb504e2438a999ce81084d48fe870823d0a6e0e5a6f0c10b23f2439c02b4b758216102c1cc8dfb23f20e4c8698057247e067c5ba8de100860f42890c3fd0ef930e661c9120a66326943378992a65f010c0208692a65b22a44ee532b91422772347c4ab0d1d2c7e1908b1ea6530b0c0ed822899df15646775285a50a0e5a993c66512094c963ae8bc7051a199480a51df858608a2677d1df1e0e33bc4a14a999232232c54c890099df2d947228cef23bd4c8e04280d0a6430a5c14e839095330b5c54c531f953623ca98ec47f08fa128426e531b863a0c9446b4adb863a2b6a98cc27103954c56204840b003a0c52973c27507a14a2e13a89fe9d0f09c45da41938e2a064c98a87910e564bb474392e725153a1e3888e871316266c4ca916d0cca2d92743cb95262a3a1c481899b12363f6639e8eae9d0f064c39592ed07ee0d44188831323de010c022867f24aa3fd441b8fd90c5a2754743531792ce260427f916d09c54c56388931512ce26046268aaf13294c560c9872b25da4c541fe9308a62b1c444c0896713361cf44c589970cde0042989cba713354c3e2448546a51745d49798aa29fe709149878ff30d52001c0858397251638fa988c08f016601f2987c6ab04863fca981d30726062a8a983c639000e41b498349ff8d264a744ff41938e2a064a986c04300821a3a985ce7310b1064e3888192a61318e4737930715452db600e8c8f16da380a982cf75123d3d567aa865ca60337ec12452f38b3a10443be41939206064c97949f188224c1a0c9c1930e564bb49829015131e27c454b898c93e34c0495e9307241218e631c810d13e14c1e08590e726054af6207906d08224af2982c193128a45b44cb83ad1d354c0e2ce9220a603166c73784890d7a273c2a48dc5253a0e3c32c52a1881e4a8297ec99525fa2a8a97fcdc525394bf620786bf1a254bee24486a9142e016a97ccc151bf6342403e4ced862633b418c52f78eda1da41e9869518a14bd6814896f13123194008419383261cbc979c99b12ce2604978ced912894a6e02e810b0a86152424e8be70aee0e5c09c8f05091a48fe122805683271cac97681930f0645d494d878303261df4530906d08220014414885724a62a82789c2c50d563c4c22b8ec5247e2f12977c51f1ca14bb64cc8acd0e5d4bae2ac8a2ea5bf104c97250058e863bac8028758975f0d9c5d74acda5be2b342c98b951262341c4cd4dfd8a3637f22e5c3670b96000a6d8c94d1b6223524eac79106ce)) (q (ReplayFast.packedGroup 6 0x21340e587150bde1cb439a918f00c2467c2c881e512be43dc72a83d31d19463e84e9197263247222f7c0a12326183c30d861d109a072c8dd918f021a257c81485a50bde43dc8cf8fa503d146ee050884d0396164484e83f9231e47b452851938142342c0e5484d839602844268615172a464c54480070216059c0cc51938142213430a8715039646ec30a8d0b86da2e5625c85f4909b21340e5857901421c5468587112326187439a8b950216059c78c90e7247d2e5605081cb109a1c54685871123261874003919725162e528c9c36d00ba042c0b390e70d961bea685c0a10e2a21340e591930c0218743078d0b2516493c8dac10b236a015a685cd0b03963ef442685a50395342e05091930c1e1874300884d0396342c92b928b801e1aec121865d0a7e4a2c94252578b2a493e0028a11114e493400586951c362c22685c1cb0b2a02844268d0b213948fe8148b97210641dc91f89071216241447b8e9311ad48fe8148c4d138e42ac4a64d0b814221348f693431a161ce28f6c297053617fa8c9d193109a072c2d280a10e2a072c8ddc10b043646d60b2816725f146be3ae866f20ed466e9808398a327028442681cb0b2a0db2863c5951d83001410d4295852a0a442fb4be7852e0a6c2fb484d8142072c25c8cbd233e018402f884d1cc6079420d90c6909b028438a81cb097232f42c8806100be2f9c52792ff215221325f3c59100c2017c42690a91b8a2f9c1248ec09e2f186c5a14465961249320e5c4650142072c78b86150f1e1abc267821f0e0a1bf4137842ca1bf246457a88caa18f466c5fe4b5d96ba25aa7a6caf511a93c5e0e5846521be3d342a084af1e2d3d360e580a108ca1c447a690c6a1bf028423281cb0e223d3410f8541218f152c62690290eb13d3624486b9208610b68698540839702840e58615085a3d345448007201f042c71e4f4d8142072c21686151656086a67bc23d0d02195a5cad319172918de004805d07f61b2c31b4b95833606742ff8d0b0721072e67b8465172a40a405087150e22313471e810b232e387430e861b0396011426d92a71e2d3c1675d895899ef2e540508b2b231d332e2ee8c82998f332c4ad4c8399ee264a5edcdaf11bd2e560508465172a2f6c30d8c8324ae1cb43998f3d02b2001c8cb8273001d320e6f08c8297b72e5412284650142495c020872f1e9a0f4c1b6840b07f6042c1cb839b13d209c434a81a103b22e5c6634b9581422f6c30d8465218e495c26d8f05201e2e5443b500f93ee437c0028537001d3c1692b80410e2a01749a280571e0a0564052872d0a3e175a5edc46501420db49a283fb0142119492b804117b608f49a2805707a6437c4f48695201e17ea663cbcd134a253466388f0a01f1cbc5cb81cd179a25342ab892297b70db420593449657043459589f6976b010c5ed48479282245c2ab88fe88cb02845da8615108e2ed423280a10c2a403a7c1cdc50aee092409d8ec09d1b2e5c4af8f8323063b0c1464e638912464a5dace63176a02847468711189a46bc30d895f1f06460c1468697142546be6b08d7f014217ec10f81d90a82152c79c8f82a3271ae450b514f896e2c02870c239072d398e5da806108ca028473183f721c212dc75b821ea1c3294c5da4e8d81421c448704e63814211945da871500c2017c20d871121c23a3408689f71b8a2f9c73150e1949e122497f8540965746d45954bb58142438430d8465176a2ca41e9895f172e461c78d50e188ca0284807c36d07f6403a86cc90f23964c7a807c71525352ed623280a1201e0fec1fc836d176a4272807c0a1201e2ed486c810d231d43668078e3d176b028430d90d9021604345da50d98142186c30784650a92150c24e92ff0aee418409c8f0500ae2ed2807c0a106da042c05087150a8615245f3849d0aee086c7b1c139250a3c12685c2a10d95284e3a286408e730a742ff446588ca028430a8739108f1abc2fa47398142185439c8a89000e042c0ccc399033e17ea05fc0bf033205a239cd1f90142185410d44658142284c8fc84651b8a342c02f80610e224364746900f0bf6187430d82d11ec61ce44238369206f1cb4227500f95022ff40ec8f5b09463ce47b1d02921ee257a746d18f0141342e05091f91a1640a48078e8d1ec6186c4af90f70c6e0e4414d86ca9ec738740504e8d9a1602848fc918e88cb284c05089f71d1a3d8c814918f0e2240dc2a2810508ca186c2fd8bfd07364c944b790e113111196345902912be119487b8bfd072208e402384ad096617fa87bc39b264940de03084b7043e120c580861d1eb639542ff500f8c1e3872746c9f7014215042a1810b1d1a463c2468715232e0114388835d03953a362a1810b142627dc0508d5107762f3c00c887700b217ec81b8bb494273a3438880a1201e186c2fa84b321ee47e402d8a1315023ce287bce8d0142403c30d90e3843e1502870c9a51d122682807ce8d0e220284807854b1f06436697f8a4ea01f1c440508e8d1ec6257c626924e9f5b240416b89189ec727dc35c8c5100b53a360508e8d0c36342c70e4e8d8e223d8c2a58e8d1f0731345b2895e9ec71c5494d9193020a47e40508d0b213a4cec1c88ffd232e463a7a6d1f91bc23002746d1f9014237845da4e1d8bf617d414f86ca9a1747e40508de1176a186c6004c8398a21aec0034c019f5a) (ReplayFast.packedGroup 6 0x10de0848e3c837306e421b85670b2628844e88fd502be461644b8842886f1c5c0dc86b7086e3f543bc87ed230a210c2fa8897053a1864378815f082a195c8f8823b03d11fb63f692818d6e1de47ea87131e8e410c7e4879d237b101c45347ed9faa1adc4e885432572057c453443783721adc2cd859d09e610dc94586f98d6e210c44b8297007a1bc432b44378b3616740dc86b709e61c4c8de836c83731c5c21b81b918e2152c37c86ad21651be621b854b0fda06e43bc86f90f1643f292fd2810f0147b602f9256a09f1e04522908b082d1be638d90ca886f10dc3f681b90df21e0434a86ad26891be62a0821f0df1390e4df805684070b1c226820304ed1be62a1815f06d910de38b87ed037210dc3568e430c321de43c586f90de2413c2a5856f1e8e15b492f8e9115fa105c8f6871b267b00241e487369d23017c748504f87a631c42a1871b01ea2eb487e86f70eae413c295c92f15d224ca21bc437037210f6638854b216510de389863d0fda06e42a1843718e2313421e933d0f1a14ac34a8e07989a31c48418b851412381a295c5430f02057c73e8416887b01846cb84050dee1fd221bc7ed0a8236042a187130c7a06e495c933d0f3a4d1434a87811a0a101c21b843d1fda416427b852b01d2084c2ff5345989a31c490c533d8c7a3e0c3be815f000a3d6295cc7131f931b0c6cb8779080a1e723f6c7ed1f9218349454fc99f924a2a92fd25f24731e2c7084fc98fda18642cd859d109a06e43898fc916ee1c6c4224fc98b36167438987ed03721c6c4ae87210c321ab46ac85ff16f2326c0e68897052e1dec3c58fc8a3af025c7ed8e01021d3f2687e90b51f921d5c181911115d243fa85ac3a9125e236c72088f4a1171b0c60f4fa9932223bc49b8921257224223f6c7ed25151fa602a89331c461fa27b3d0b512591fb62cd859d0fda2d0a7a2c6610db11fb638b8f448def271c02a8924837306e435b863909e61fb47ea8411114d13ce2cd859d114d06e684586ad23ae1de42798e4308221c4c39a8f671e8e152c30692390c321bdc29e85ff03d2067c0dc839707362cdc88846f7a1161ab48eb873509e6390c20888a70ef21bdc25d4f678a82150c4fb810507160e3c453887709063ea402391631ecd475e279908b0c1a166c2ce884d23ae152c99d800524122a8442b533b881e474a8ebc59d0b36213484586ad114e2dfc02c878b021a39cc942848d0e362ed2845c71709e61c4c31e908b23ae159c51089f702163d6642a884d03b23d628ebc71321162dcc3608b2b1c7a042c4268854a1c74cec42b508b8e2e16742cd8b4309e63d1638991bc8df73d1c2b6853b046a475c3ce44f38e264a2c39a92390df61ab43bc87810f121e2c2088f4921c61c5c7a483d30a9615bc7a381952302002406185f709e61c6c5d681d92116437c5508f44a303016c0868549095e17e40f482c90e0209d48c046fba5164cf437d52398e6a0bec7ba840d0d8248e45b6533d8e6a159c51085410216087c5a1533b9412482237dd28b0e262dcc3608b2b201e1bea5aac18316a91bee37d8854a66f267c3328990a66b181c46f531f875a0baa980c1dd1f9932266a083ad19114be64c388ff25373904472528d912e17e2624cc4912194a2e2cd859d06d94a0620b926f853a17e292bce910f013ba63608ee8a4431ab450244e9821a488406089f709d201f205fc411021602fa927c413217148fe2098f608e6f093c39b51ed9b92453c93951c987ea0c626b2cd6500ad46ee2cd8a538912294a8c9c0050029463e3028a3483db07b479349eb96f224344f588be9763092c20b889717610aee11b82bb054543de26e8476a18f02b481bc3d506093e0e2cd8a3c9e7318542e04f178f0e167470c4ec1972a087c2a44ebd8d76307a75cc6b925753a36494890d1c5222fa72ad3491279342e35d865c839702940e58a818b3a18de20891f48b831ab47a441cb814a02840e5859b0b82213431b8005081e1cb47b0484d800e1b0c63d4637814a072c05085c10c3618da2e0c0a50396166c05086fb0b820014361840f1d7a294237dc00720da1b0c37d46c5881e3d8231bc59b0d89072e0e580a501421cd442686371502001c3968a3c9503028430d81cb109a0284052873500b62d0a426c0a1014a1cd4004810d13ee00142a4848909063e0a39ac40f1b2d18de2e080070142029436085f48b83086c05041cb814a02843c285931cb628f42078f17014a396c05085930f0a28f4207906d1d8106662fc8059052e2942052c1cb0b82165405080a50c2a21344ea81670216017478f81990d4a439c75c4199814202942e081cb0216059c30a81990bdf01748cd45c18142072c0528615172a21343c885a5172a170400390c68b831ac41628a7d178a170494040a5839617bc0b3810b014221340ad805d014a18746fd872d0e6a49ba052c711039617bc052884d1e3e2e5c05085790bea1a54773895e814b072c2f7884d02ce042c31b90e7014227342ca816500ae01f460a91ef026e121c0528d5d17f62a042518f388c6f17bc42680a11a16017c31b4d0b839617bc02e81670216466a2f7c5ef03960284685860f2516395473180069cab02840e5884d0bde342c307928b0c362d0c307928b0c3a467c25a84b9149e410c0f4865d188227fc1fb8351071a40da2f7c0a12326183c30d861d2052)))) (q (q (q (ReplayFast.packedGroup 6 0x1de38d82770b3a166c38b807703673c9c6a08e1b00a901de38981b9018209dc03b8717089616742cd86bf042606cc00484f3082632343af879d1d1e437c97088368ebf076c64688830f3913ce0608c6f00fa14fc79882bb8cbe0e2a0d9c21918c606cc56e42198086010434991248367318c2a3848700b2011c0d981d52271084e06086bf0e2606e413b80770e2e112c81f859d0b3613b47e184871ac611e423b8e8f0432084c89c846d00b20dcc04a8047223e0aec32f83d3175a1014234c62100aa27aa225c51920f90e2e843890286e7104c7db409fa0ba306445d40778e3606e406086b709e609dc2ce859b0e261c5c1c5844b0a7e121c36384f700fe027c04a807718fe011c88f82370cbe09d4137924f06e6242402a893686e730d406a8405089a0a8c0ee837281ab2de44d980d51d5211a204fc09f10ee01044ff8ffe8d8f13b4237807d1ab231ba225c44b0cb90e2e0fb846e84ef16742cd80c10c72078600e8ff681c74da406040d591fe22ec479875f11ed03060dc87130182159c2c9851314421c5c2a0868b01aa1164612809700be018426585cf0ba211fc3c681290322011c38d802105aa087c88480e3267a043a071c9af189a409c345838f071609dc4c581a313b2467206ac0c10b26159c2a081b91442144c27b871b1aa6035482c818502be17443c084d114ad03560dc80c10ace164c289854109ee288438d8d5301c601fc3898717021607849af80d5133231344d992fd1e6a0e6c9b9875b0e1a0baa0f0c5931442042c0dc85130ace13dc38d8d530a82078424680e389961744071847883c3164c24184d12631030638d86c709de07840dc86c708ba1c4c88980c10a821b1c0dc8c5708ba1a2c04b85f48d8f1c5c363854b03c240d2363c1e10e2641ec0f086c722051bee4d8929e8d8f06e406085430a8207843898fc90d8e011402086fb20d6043c52b821f001234142ff861f03d11bee06086c7008a150402f848c8d8f1c4c06085431f9215043638109237d1b1e0dc80c10a8631342a081e10c6a1bec363848d14ae13dc8a7821f0bfe146430f81cd0fd11bee0f080c10a86010c087815f0f021a5437d467186ca2f4a31ad27309d3010c02b810e83c31c6c38b81e089bb06e428c800909d10786060871303c2267c4cc871313461cd45b986c11a5a042c2a1854b152d078606081b90e26316c7a3856d09ce13bc5b98bbd09ba18d420691f90efa1e747ad81e126a237ba31ac7130372030462d856d09ce13bc5b98f47177a13744d78695189a09442a586710372030462d856d09ce13bc3898b731e8e2ef426e863521c61b2226ec6c109ba4c625dec411021637ea338c7210ec6433c3ac8833076a417438689e50e7e22a44ce898d123a1b6c3388e41177918d62598634a1c7316c2a5856f0ada313434590cf0eb220cc39f899d131a251c71281a32275316e06087130a82150c4fb810b16e6313425b8a95269a0fd487186c918b63cd418c839b26e6417402c8c7d03462e2c3ad50e38d2a1cd4871534d8182150c085871316e6150425b8a9518ae1a546268d6313ee06e428c84f726321b2462d8f3522aa0e6c02c8c7d03464d34482883f12394d3639f8640a6331cd4003919308f1030638b80c08ebf05dc193875ea5fb4d346a0528ba51624c287fc9030646246a060c71b0181216e0b78d6a887b1b0c60f40c18e26030483d87130182267c5bb843d0d86266221ec7131322268c3308b77081e216c4cc871316ee16742cd843d0371216e39f8abf14a110f642d8c1f20da4c648cb40c18b3a166c0608695087a0014871c00721c510f638d80c10d861c4c21e9112a0fb13dc7e18d630c691bee6388c4d0c8241f221ec71301821b0c4d786c30b3a166c4c58aad25f90306060859b0a96167421e8005267640d221ec0c10a9616742cd843d000e482400588570e7e2cba21ec0c10df610f281acc7121651bee389840f0df61dea060c71b0181307e30f8c1e818303043899034a1bf06e4389831911060fd456ece8f1ac6151a3f4cc9b16f21c843f488bb15ba23ca31ac47708f2008431a5067923243fc86f503598e2419c81a9283920e180c4805035a1060e8c81a5113935e419a747c6351cbb008c23d40c18b3a166c06080051387001c904800b10ae180c3308c5c81831c6c9b8840f01823d6c0f0ce8f25050306207877b26e216740dc804508b2078488983990736110411f829700b207dc9b983110182270c72e5373920a2f8c4834e5da0ba0bac386908283ef024428c84f683c3103c9b880451cba1c4c626859d0b360434889805907360e340f081f7204e2f8c88853718e264dbe207879d0ef54a969528f78a6db27c4696536b99ee11ca9b4c63915454d9e2a08543090e03fc6099114a3771af42448a1723754ae64cb89312572246a6c8cbc91b214d964a28eeb12614d8e32c82630e014d861a483129b6714546d9535f8f1a44829aec945132e385e1cf8bd881ab3dd420684b718ae2a541888e1706320ddc06a851509ed4d4e2069352a6b70b240de822a960f12f45835359867e23329abc9951542262a9a9c2fb1eea37ec35a86b302162db29a8c23900b61b229a4c78b0ef932260038c891421444e2cd859d20da103c942810d22254d16164822b04e61c02836c007047e41b41c852b9914a1c8c4a2528b8746240a0dcc1b912ad) (ReplayFast.packedGroup 6 0x13bc646900101c60f4c14986ff0cbe11a45d640e38d4e1dea06ac1bb00ee16742cd80bf0d4e1dd406a8d41003a001464780071e4e28440f98d3f063207b206ac077037202fc66b80d5019b304c06640d58b3a02fc277819700ee1a9c0dc82190eea06ec1e4871303c21c5c37680bd01c60dcc5bc80d5207e14ea06ac371186a0f2406a807f027a14fc32e8f31052e197c0f190b48ddb040c6a644ef80ee06e428c84f70136304c88f917684331bd41478656837716742cd85790e2606e403b81e1017e464431c93070fd2379c5089193187a11ec23e84bd0a322b6441640bf8e3602fa060cf49154502fe0608713037201dc0f080bf08ba11640dd821909de150210cc78b18ae30942668a770dfa0b2c34841bb837202fc22e80c1043206ec62b89f10a811b1e01088508c6b133423f4219837202fc22e80c100ee06ec62b86b50d661524595810b191106ee0dc80bf08ba1b1a05fc0c100ee06ec05f82190f1618d435986ed0ade15b470c8afc8ddb01dc35985432692057c960463580ee17063c5877889e7133438044dd886e2bf213dc1df1f65086638b82190a9602fc87e4219817e01dc0dd80c10e2606e40f085410a8608641fa827b09ba1acc960810902be0c64189837703ae18d226ec27b0182150c0dc80770e26078405f854104320fd438b8c7103761e0420a8bad09ba41ac2668483008e11ec01182c90e02197c37b44dd80860104700848d099a1c0423d8f01059e082c18a427b837203042a180770e26078405f82190e2e03d40dd8e0b0f021a545bc8c7109e6282448e92791915086628c84f720b2057c3be85c10f0102fe06080770e2e02fc3c59120817f06ec0608713037201dc0f0827b0dda15bc7a393530432137435980bf1911137638981b900ee078406086ed1e8e4d4c10c827b037611d4435421980ee06e426e821890d73d1c2b781e11912133472e84cd05921c049738269097614f41cb46ed837603042a0854313ee042c37684b719111bb60dc86c780ee1c4c0f085f51fe109ee0608713037201dc0f08519043209ec20884750efa1706376847684330864595427b80ee06e438981e1037609ea23ac4110f0109ee28c8c890433133423b41bb80ee030491781bb0a96086438b90fc849b14646eb421980ee030435a840f0f0106ee0608077245e1ad402e80610e2606e40f085410a861c5c3c08293175a104c20792d120b213dc28c837103762ec423a89d30e0106ee310899921fa42d44ca87570cca09ec49740c18e3601dc2cd859d0376001435a886b00ee166c2ce81bb000a06e4060845d1fe207de35a8c7283c3185c0e340c18e2e1c6c03b859b0b3a06ec00286b510d606ec060859b0b3a001499d89f0818301dc2cd859d0376001435a886b0b3606ec2ce800503c206e40fb80770d6a0024389821908260dcc1fa846d0a8e13dc24686c7008a134c0e3824d08f60304011437388260dca29dc909126e252c49088d30c42431a10cc59b0376167400281e1037201dc35a8c730431078603b81b9021a39cc2078393091a134c24f91a11769075601a8aa283771c6c2ce859b00ee06e40f0845d0376424c30085c1154506ee0dc81e108ba1c4c03b86b500b206ec2a58f470a760afc0ea8c7121fa48e43c581c71d4a1bfa0eac40f23a106ee03b86b510d607840dc805900ee1ad422e859d0376475c5438ff083773f6c38980770d6a06e422e859d0b36103c8368105047e0e6c7fe81bb232e0754912899f14af2ba44c84a2181da2144010836e83c316742cd857900ee06e438981e116ee379c0038857187a288438b92089443001c8c9873f1a82199472088230c5e11ec25e875b073633ec1d685b5142205ac3c582cd156d078638b81e093e3152c87e49eb86a60084994487186de03b20f0c0770d6a21ac0f0437386e6471210cc713207e31c475a41e3844620bc15141e180ee166c2ce8ff10d6a11ba071c03503c60162060c2c3235501de06080770b26159c2a084871442274407181032366042483586bf13d61e0432f84051d464d92071c71b01c5043e32f936481c7030403b859314421c5c2b389d101c607844f888211faa440a071c05d0d7e086408740778e3601dc060871301c621c427781b313a244342a149eba256447c8f8487181c606e403b845908ba0304389859b0b3a001431c86bf09ea21d429f807d014e21c422e910290e33a8c04b869304de09a415181cd03ba079c8008fa91936139a3afc60711d9139e5bc83071891025e04b8be70cad09de33788ec81c7030438980e309ce1d7c0d990f513e209da3afd1bb0fd909ee5b784f30352236445c827b11b913ce833890089cf03049408fd50d6e2744410846e81c7030403b81b908ba038c2739102889716742cd844b000d139e2ce859b26d1038e2ce859b0d6e11ba03bc0c100ee038c940856d1e8e06e427984e70ebe1fa408d88710d7a43da438c0c10e263de43c09043080e00123afc0c100ee038c94084e70ada1d7c0dc47e9a37627c4002475f8ebe1fa43f6c05f091237223f4c11b21ed1d7e06081b923764c1c6b744f381821c4c0d940e38e36038a087c05d0c72043a071c0770182038c3f682778e2e440a071c0770a861c4c06089d102162dcc35b80e283671afc95240778e2e1c6c03b8277018206cc225c6bf10e1084e31089b3121106ce2ce859b0365)) (q (ReplayFast.packedGroup 6 0x3bac49440c1853a210a04bc077012e030405087871c21030606080771356025c202857904221ad43c582c5038e1bfc382865f097a08644c1828d0b5d0aee22784551eb63b1413a8133079d086639f89810eb616d41cd8cd0842303040dcc197033345ec4cb40c180ee025c91c9013033203040dc8097247216742cd807706da31c43088c4d0eb245ac1468a01202906e610c8199812e01dc91c896d12d206e44b540c180ee025c91c9013042201dc04b86c3247226ac202857920ca31ec10c81990af2307c5888379083e18043088c4d0696409c15d8905018215644c688eb010e0cdc4208b1d16990aee55782ba869731ec4dd89cc857726144bf88e5152e2f8c54e8daf0cce4a2210ccd8512a508461bc8077012e48e44d58405083e16742cd857912da22544b1896912d602ec470873f17222a5c5f1855d073641b44a780cd12ca18445f39342819b2a746d792ae812f01dc04b86b5019a0284972861524dd031e0a180c7165907de80d9356819b01dc06681e192ce06566c28980819b025c2ce859b019a18341b640cd80ee025c066819503c22a2402c86e30d6a103c0868a5107260a3c71f84d30e0214dc24f8e72832b01dc0ca86e283e731c44b4893d125225941cf8ae6832b01dc2cd894f0b3a21344d5895d0af22c440538059021a369c03e40cd812e07dc03b80970b3a166c42681f30dc6103c06681e71f810336066836f032a25641088a991275084639f866500224be20cac0270a4639440ca812902660e4a0f9c619211503364b4893d12ca281c47d409780ee025c05081cb03e608641b880cd0e2a263c49a834b1291033604b8077014207cc10c81cb0e2a0dc406682bb131903361b880cd0c0210f43618210819b24bc066860511b50dc60668a7e8433025c0f980770396028410c8949126a256c38a898f0697241c21e886f11d9086603b80970396028410c898d12b21c5415dc933128e2414437843d11d5086603b80970396028438a8218844b35ac5b142198d86086430d8225087a08467868b7904220aec48c88f310de236215dc3d526361ca453385f8844b23d44978661019a388c2ef4219819a23e45ed8954842323dc46e8daf128507ce03b80a10d8632f20ddc34b1ef903560ee8e58819b1874845409781aa26640668719012d043e4e287c31d91033606a899501aa265c06680d58d8603544d1810f132206ec30288ef183e2572087c59d0b36043c4ae41bb81aa267c4d18ac71321035639080d500ee15e40dd906512d226744a389331622029c927863b0dca24720ddc07701aa1c842bc81bb12d624d4588874d014e493c95441e394d20c0a0ddc09701aa06ec2bc87191622029c92781e30e9a280448c81ed85b6214a0f1ca01125d06ee03b81b98b3a166c5008965021e253a04bc0972281065e03b896681b30a949a040cd9402262a04bc0970d86035406c899f1346242449b894b019a264479481cd03ce400449083d50aad036606a809700ee16742cd80d9021f18441b640d98e4203644ce89071aea24d206cc5791356419439086c30422030406c890511ea1d34588870f014e493c5bc40d984f203644a3898d12662b4c0438333035632944ed8ceb1389036613c8c1f01b224bc4a183a111cd03663908a9d1aea388a06ac6c326dd03366d786c3183e23ba060cc1f017f260c4bf88ff1b5e239204bc9570d861e7439c877a80ef06e403b80970b261e24913409780ee02fc35381b90e260784060856f1e8e304c04b878b01b1025e38d80c11e8e01dc05f86a70ade304c678854b019a025c38981b901aa065c02b90d70e421e041e98159082a37cc4d981bb021e4a3c8b080ad0e8624320ddc519012228820cbc0bf0e2606e403b81e1012e033406080d50d4e3d1c2b78c13032e33c42a58bc2832f1334244936281ab01dc353936a8183033404b8713037201dc0f080bf0d4e27449b380c0819b06e403b80bf19ae03542b780cc821f2de418288f301c72ae448640d583721c4c03b80970a8602fc35381e101aa48bc31c805d00c2335c087911681ab0174030836c812f02fc2cd859d01aa025a06cc2cb0dfd035603b87130372078406a80770f1631d204bc71b017e01dc06c80971e8e14e464b40d983721c4c03b859d0b36078405f80d58d4e030204bc07701c606e438981e1017e1a9c04b877b20c217d415d409780ee038c1e481b901aa16742cd80bf19ae1a9c27a80cd012e065c376813d00b214fc120865c812f01dc05f81b919ae035407187130b3a166c35380d9121224dc4a582d9037649b488b809700b2226c81f80a7016a188481b89208377197c77540d980ee02fc0dc8cd7019a1a9c10c80d509ea038c1e487130b3a166c2bc81e101b21c0488b8097097a04f40b589810a0a16d206cc72100ee02fc0dc8cd7019a0104353821901aa13d43ba80e30792117438981e10cbe06ec00481030dda01f40e48547014e036406d80b50ca208ac4d982a3039a139a0ddc1b908ba01dc2ce859b0d4e016412091ad2169038e0dc859d0b361c4c03b81e1017e1a9c31c80c081ab16742cd8713037201dc0f080bf0d4e06ec06a856f1e8e112c38b85391826325c32c8b77003a464c4258263044a211206ac1bb00ee16742cd80bf0d4e03540718d41000a001c7938a1103e61dec1e98d3e81c7035403b81bb0e2606e40f080bf0d4e) (ReplayFast.packedGroup 6 0x654060896707fa06e40f993490ab2267439f82110e3242ca108c5fd133907ce1fe8035269226120dcc07722fa03060ca8199006a139c0f985c114ea3414360821118e203044c289351a1e241c38c81b8818306640ca85c1006a29d42738d050d82084463881f30e9a1564060875f18e2139c68286c10d2a100c03b83451f1e17a41888527004617cc38c931d189a48623afc55909ce432a3a6c199006a29d410884031306379c3a68a2702ba150c38c854b165e25fa3a6c6631ecd084617d821116d917060ca81f30b821d343af871918e200d427381b88ebf31c449681ed122d1d36638803509ce1d342ac90ca8e9b24b44c188ff130a0e8c5ec45c183e600d40ca84e716e61b041fe8d850b811cb648f8323120d17f639f85591d12433c376891e8b83066401a91f51bcd0846201810b0422466c0f28b8883e700d40ca84e700ee06644b189690b82100c68286c125c607cc47d83451f1e17a418880230be61c646b08d7f08f6253a0f9c07709ce25ac33181f28b8301dc4b4803512c6066448985c10bfa24a416d872c8e7325946ca894e8e5b1cfc42946678d2a28222fec03509ce066403b8b7307721b0410892e28b83139c4b5866311f607ce02a81f31251139e35685c083e71cfc44a83fd01763e443c088e112d61a5436086630c124b8c09f8cf2832b01dc4d58195130e01dc69d896c832b139c0ca8077025506560f984e7032a01dc0cc80350bfa29bc3ce8a3d0efa105433380c10ab2379a2fec6e30c1a1e748ac8a3d0efa156486645838f02105482741f389ce065403b896700ee24f44948199006a160c3ce86ad0f02105497181f3145e152c10f89ce83e718340f94583947a1cb43be44e7832a0bec0cc80351eea10343be879d0d66160a108c10b08220e4a0cac211032a065a108c21100ee066401a84e71dd217f4356878124ae105a2fec96b1b0a2612273c03509ce1ab43c083d30e4201dc39c874d0bfa29b438c81cd13661d7c386873f060624723afc3d30ebe402c86c45fd8bfa36144c145fd8bfa250478389428bfb1cfc0cc86ad006a1e0420886011e9201dc2fe91cb12322a6c30388f311b226fc02d91811dc517f639f8199006a1e0420886011e920f4c19485fd16161bac3f48559166e39d454d8759075e19ac3d787c701111fa6300803512fe2a84303854b11ca27dc4df805a8f87358423d474d80ee26ac27391510e7200d4356878107a60de4390874d1282223448785590e7e3c1c59b8e750eb2250c091866b14da3d440e6862120151d3603b8739006a1ab43c083d30e421d3453681cd0e7e1c643af855721b11d7e6c288fe8e9b3614556897e8e7300d4356878107a61c8403b8969127a244c950874d12ca1ce455086070a9623844a789f700b607647da474d8d5a01dc53681cd0aae277a39cc07712d22ab44b2421180ee45f4368879d006a1df427382111152251c48e87231265084639c852d00ee0f4c74482108e73227449689170e462502273c79d006a1de451e819925e6166c273472d882a4b8a37cc26504911bb616b88528ccf105410b909a8cc3077c7e645e9816e4d822cdc005000e086c3088b428b0747d45b6453b8c12237a273c00509cd14e680e887689eb13bc4d1875f131d13be6278dc711dd139e36089c31a5911a64ad81b3836625720ccc0770332028401a81cb00ba1b0c6cb877908261014396925e88670e7c7c2421198e21c8444a892912d224f4489839f05b60ca4585875b0cd619b41c18433060906e62ac90b28367180c4aa4199842201dc01a81b908d201dc01a821112ce06cc0cc4469a45e04aa225c74315c911261948942837300d420781b90d6a1e020dcc639042206e221ec5831d090e8619489b686e70d2c2f4831886970c448538318853b358c7e34211806a06ee6cb829d00a31b0c2ff40358b3a166c0288aa300a201dc2cd859d000e001400e884324a6030401a800a8183001400388570e7e00745978855143a482204bc2d910a500d601a8b4280a3025c108805100ee028435f8d5880a301dc2cd859d012e18e410880a101824b9401e878703760dcc0288a3b06d90146028916b145d014603b80a106964bac48b805111c90dce1b6836f8c36249a0ddc097042201dc050834b018200f43c386bf0c7224a449e88e106de079c0dd85f711f6183c197887312c90dbe03b82110142025c060803d0f0e24f4972896b0696238431c8929073e21a4489434b8c3a3af2060c0770182028212acd0f126108461a580970c7201dc12a92ed042226ac2bc836f083e09e44988743018d0dc638c8902818f15645c884e31622031c2d8436f84aa26021a5c07712ce095604b8255130e01dc4b685590c7224dc3a186bf0eb2197c32b82971085095604b86bf1ab2095404b8211247201dc4d586bf0c7209e42ce859b0af22c44053884306da3bf40e682970c02195c32e865f0a7e11bc1a5836f0ab24aaa1b7c9171ece2c347e288c8869724b449a9143121a480446d924b0b5e02bc73580391ad5095604b86bf1ab201dc31c89290e421afc2ce859b12260b6c4218efd039a0a5c47086570cba0cac32f853f23860c1c02a846f014e3f1447d421180ee084404b86390255086649e892912260e7c3a1844906520b6c585825502830e040a083828423084404b859d0b361be466f4211812e1e74060803c838f))) (q (q (ReplayFast.packedGroup 6 0xb5210dd0bb1545085e08d80cd042e086c232c0350b2617b40cc8a10843700d408d859301f218ec85d82d4842f03e4066811b042e086c219c19915450dce01a85930865086e48d872118e22b944984217823601dc06680f9006a164c3be87790d5a0dcc0cc821704350dce2d48c710e4211d4954893481f30334979811b01f2065c7c1899481f3046c066837301f24bcc5519175132d0dce97980f906e62a8a1c2c40d0ef90dce01a8593152e152c80440f9a5e600d42c98f830ef21df400280070d2a1ab41fe800b10c2198c4eb92bd06da18043098464819b046c066837301f226520cbc005000e215a07cc933006a1e344a38789133a22a403b8969170a31c42c9852d0eb6361c626866f0ce6228c37887ad0f9a1f943ed8719032e03e436081af1f0e1e0207ccb85126631c497e8b3f027e0b6407c838486e703341b985fc8d3323741a088c08c77249463881ed121d17f601a878d0f122524331892518e21d6c85e8719233225221b9c0cd06e600d43c48935073e31c43ad8c4d0e4235d42fe4373819a198c63880350f1a1d6c1cf83ad06e628042cec719125d071e28081c688eb198c638875b1b0e0ec41cf892911123c9c09f838b0f520dc633182ab17921a646d086dc819b03341b88994871719cc6e94371819a00d43c68945019a00d43c489970cc61cfc3ad83ad019a28041b8898a819b0e2c03b80cd0b3a1b0401a878900ee140423a40cd87161b0401a85931eea1e343c48077019a25a4454899d123a251c31d86c1006a164c3c083d3023a16a439b875f8ac2138239bc2b113b61f5439b40cd806a1e343c480cd0a961cfc54b8759166e252462683ad0bfb1c6448340cd806a164c1c586c11eea1e3406689b90236017c854805b137e187c7ac40cd871617f439f86c1006a164c3c083d31eea1e343c480cd123e252431b8b0b015a1d7c6ca895a8ebf22b462690830eb2271c1d785611da21eb2066c5fd0d8200d41bc878d17c62a5c73585610ebe03346ca893a819b22344a1893b019a17d430f88dc8ebf17f454b856117c639ac39f86c1006a164c3c083d31eea16a46c386eb227e276c3ea8737140223cc3a6c71912311ce66d08b628e6f1bac31b80af015a0aac364c17b085118de3908a69061117f636080350f1201dc23ac96b14021ce21c5c0350f12046c2c9838b0d9211d4551438b806a046c2c98637071516762808968871700d43c48005000e2db442b800b0e7e198c3ad839b07161a543b98ede8717001400388570cc60bec00e85f91fa2180462e41bb8e32313208dc0350b2606ec1c58583023626621c5c4130ef9046e01a859303760e2c2c1811b0b3a31c449889970d6a48bc3bf894505260e7c37f865f0eb516760dd80350b26160c1c586d1257210143be45838d861de21c5c1bb006a164c207877c86e742f447a41bb806a1e240dd85830b3a0dcc4cb89950cc60e2a1b9c0350b2618cc14f841300ba01841b9459d806a164c2c18633053e104c0dd878d0f1201748fc834b2281160e0dd8999037600d43c68789257200d43c4878d0376164c2c187192281160e79a839b2006420a0ddc0350b2606ea274c1831a5d06662ce8b7a81831ad471d403784221224527923b1d7100d603b80c1006a028401b86b7116e1de201bc0c10e2200d40cc80371d221df20ccc1990d2a03043c180371e2e01dc0e58e06833300dc01a91ec806f00dc0608077039602840cc8035147a0b56003821a806f01dc06081cb033200dc3c384170ee61e0c050803509d2152c2a082d5229e085a274c0770182072c3c390fc8437001471e821b1b910b5634580770396150c2a0821b00b6120c081804709d21c541e482d489d301dc0e580a10c3a160a16ac2d50e6d086e00284e9091900de06080770142066401a87810d8200da10cc61b043500de00e8037168507ce394870e83c325ac5978964832f2b4c499412b926a24bc8a18b2e818301dc060819702564bb435b81e1091207ca0f0c0c1032e00d403b812b25da1adc3bc8199042208643ce85fd0be904ae0cb80c1006a04ac35e8e6f0ef20784201879d09121af43f685490206305a0f0c0c1032e04ac3a681e11766197c38c838a83c301dc0608197025600d40f0874d0d7a1de43c592ac8e9b03040cb812b09121af40f9d0430cba2b0c2ff41e1849639ba095c0770182066401a812b04220782095c077006a0664060819702561d3410c81f312cd1bc657892131c6908667ea86b7237904ae03b8197025614b403b80c10c7e065c10c874d006a3f5442183d3039a1c64378474d832e030403b8199006a1d34108884508061d7a422c035033203043a68211220e1fa63c08ee10ef91d3603b819703321d34095912700ee03040cb874d025600d43afd2ad0f1644623a6c0c1033200d47ea86b7114e1de4203879d0bfa337a378c72116f226cc42383030ab2243c517890c8bfb1adc30c86f10cae210c2e0c19f03d108467ea86b7082a229a0dcc2fb081a39bc6f08b6c832f030401a81970d7a12245b98549021a4bea0cbc197082200d40cc80c1032a2a8a0cbc0350182066498481959faa1adc2088779114e122473190431ea903060608999006a0654060807709ce404a060c19500ee00d4060819714ea1e2c8bf4197818206e40cb81f303ed07be2ad819b03dd07ce4c089311a1e0dc20dcc077006a) (ReplayFast.packedGroup 6 0x2f14956446780ea0d945b582f90886156a1a5c07506ca02640c48b6a83df064c28c851d262d07061b2802103de08a200cc365059a006455a419380ea0d9401080ef14e60d2c04e81c10b42119c0c980cb0941168603a802106ca03bc04e861f0e3221b2233c467094311fc23e931d09424d6c02341c18b4200841b2807501de027403f8a730382064c4d584e512cd16861a580210c3e11fc262804708d706f4163855a838301d4010836501de0274539846708d61c640e0446b804218d2233c6290c5e070220ec5a1006a16921a5c3650132035e0c48c2a80f70884023407581ae01d4318871b208e1c6c06b80750c6240fc065862f0c5201ec0538365069630aa0e0c1c112ca25ac4b08d8916950d2e0c789ab01ba070470789608383361406e40cb806a032a06ec9851bd625fc6c48b2e80eb01ec01080dd03061c6403a886c81bb01ec31c83650042023c31940d780f60d94010861f1fae11b431c407b86ca00841a5861f1fae3c8401083650696187c1e581c101ae037428c851d0a42323c03d8ec5083a30b417c441d9d8a187c1e58c8f0e32119c22b847b099a1e5a03dc34b0c3e008403d8bc087970774160822880f7035c1a587190382187c1b280211fae037428c851d0a4212a42538017016602d403d83cb05f218ec64785fb0bea080435791f287970f2c30f839b077217f411481dd083a11543cb8f9708d517f616685470fd907061a5861f0a32035c28e8365006a070417c855b07360ee416687190fd907061a585190a3a07042fe839b077200d430f8737080e05947c887ec8e6f3dec2fa45fd8696187c1b280211fae037431d85fd0402115c22687730be917f67d985fc8697037406b83650e6e211417c884707fa0e4c2268b531fda0574100834a908f1cdc27e851d0a32037438c8845108e00d46218d8909c20782425c4850975211e3c58a24908b1cdc01a83650e32037428c851d07360ee442287ed059a1e2c53b8ab514b2101c44b4845806a18bc3f6cd8922451f9605a8517002d1cde28c851d014e259c98989808c77018402e82c10452225c226463986ca0084615847f08fa062425086379d8a3f3c0234633802e030c0da81d7044d17f67908c8e8b271c644c9871b12de0d94010861f1fae17d442c886d016614741b689890d5e1ae42ac89a520522cba23ac163083902ce059818316d5119675d8ae905c30b843874373896612e42eb436186c21cec052871112721cbc4c9874306e61e4c3c7894d086727244d243738e5e029449c8d1b12dd0d861aa836706e6029468183611216248c1b58f4c86e70d844b7836b12fa154493a42d5875a107c16f8a1f22ce00d4495421b9256015447e421187be2d620dcc14502860c120ccc2ff0e1d033601a899a80ef140449e4037972a387201ac1b9006e00d42c9878500ee02847c1858303964b54066819905a906e601b80350b261e1403b80a11f06160c96a81cb1e2e0b5207cd207121d033601a8077006e072c2c980a125aa396c3c285831c163e0c71e4037819a00dc07c91bb126e00d435e85930ef21e341b9894a81f300dc06680350b2603e45b0899881f300dc01a80cd0b2603e41088998832b0c9c46940f9806e00d407c89370f1a252c49082db07aa06e207cc037019a18e49b64037819a00d42c9803718ee033401b80f9006a164c5b092a3132d05063408c3f0dfd046e137827508a503e606680370a5a00d42c98b6101f2046c0ca814118ea086a0cacc8d08c9046e07c841f006a164c5b0852d028232342194037819a00d43c4878d023646ec01b893506e6252201bc0cd023646ec01a878d0f120654492894500c246ec02f80350b2639bc20b8037149e197c38c83a886e73bac32f8bb283731d0c1b94195819a046c8dd80350b261e243c681b90d7a44a4498819505b2240c38c92ba832b033408d91bb032a24c20dcc0612376017c01a85930d7a39bc20b83d3006e293c330865f0e323bac46d8e5711e9046e01a8789019a164c08d8211132e033408d80350b2608443c68945006a164c066811b037211d401a85930422065416c8eeb120619bc2fe4475842224c21c3c6bf0c6508467ea8413042106e601a85930c7206e208dc0350f12033408d8997006a1e3407c852d028318fc48d894502820b6c4984141865224c43a1839f07aa2bc458581408237033401a87890f1a03e42c98fd50d6e0f4c08d8935123e252416d8d3e8237033401a878d01f2164c7ea83d30d6e046c487890d1a7e3bac5bc866f0e99046e01a80cd0f1a03e408d8217124905260a48386842f0b6c0cac74310a5046e01a85931faa0f4c35b80770652046c38682db05ae24a444485011b0e2c2c1c586370f5a02b4768411b865200d42c98fd507a61c8435040f9806a164c31c81952605033606680f902363e0c4cc411b819a266407c86c10bea033401a87891346267c08d89910c22257208dc601158d03e60668999019a046c69680f925e624dc638899f006a164c3bc90bb0d5a252c70b89a281f3033401a878d1296267c3c489a30cc603e4775893681f3033408d8a811a59033606682171f06265423a80cd042e3e0c07c8c71006a164c2f6893103da246a2fec719131511d607c80cd042e3e0c638917526ba24c210bc0f9019a046c10b8197006a31c449981992176247416d894707aa0dca16ac0350b26)) (q (ReplayFast.packedGroup 6 0x126432a49bb81fe151a4dbc55112dd26ce33f84d50df922de30c8cde91533d6c1fd8452914f063c28e8670862f077c18b489b92de15444be487792da15444bd46b18d621abc002486d8baa174c26b852890d71abc3c58b6100de12d48cf8f65141921a62498b6290c73b9c4d3486192f2241c4c2854f1a91217e3c68e1090a32594301896a9073098c168482d8a3a00843b84829929a00d449f427b8826105413d800490231da4145876c8dab0d94518459b8a0a16c2281c0050b2e31da237c7930e750dc636a842a83ab105400241978cb6195c25b848a803b18ac493401584961dec25c877c800b0014904859b1545002e5748aa1024e0dc2002c007000a2a8c00e80151f3e210c0cb81d5001608645008d2c83ab00540ea8f9e802b001c0028c8f003a005441c8868802b086469687650a06493400a846f032e40e49048aa3000a3004306909c900f19b43fec3b3178d1fde2b084738cd62d92237c0150e7a08646968007000a2a8c45386a500163aac00e8829105a323c508881110a20fbc390876902a615e41e987f71632201c4e291ef0fee0114248847313b620644314015843234b439e8aa30e4200543b58695114d005639e82191a5a1c8423786950ed215e40028d41000e0f4c7f08e0307e20fbc508881107720de43b28aa30a0649343fb801d10be1a942fd89cd0722002c300823d1ada27143fe8015076e276c3398bc6802b00540038005022a0444239923310c5217e0028d41000e3f8455185030d9621847184811843234b43908007000a204443483d31a0e0fa46a08fe110bd21a600282191a5a1cf4551872110d21daa237c00508de2a8a434c69508dd218630b8b4290a3214442f485d843234b46a08721000e0014683881090a30fdc18c480f8a2637fa0eac01d03aa2d0a2b2c80f092e1ea42b2825f1de9211e390833304b520e61e983df23d520b610c8c271a5920a600280071071208e59685b08ee3135c317847e8a072d0c00e89a915451176166862f17510c5e30c8dd084332d0c003800504322a8a10ec5791589027628d821c802b0274389809d09fa001c002801510c6140c41683170e2a411218bc09d1686425404e8007000a218c281882d06ae0dac00a84fd168621b44238aa285db161c535421d8c5637fa04ecd2d1046001c002886109fa00546478b43187a14042848863105a1c6c6a0809d10d6063c92680f110a20d3c03f8e03062e0b5c23e82ed03520874904409d813a380c5088d2d0a1220b400380050a02218c411885d001613f400a8c8f05ae1c5c414845d01d605ac7d789c907be1d047cf8035100d117603f931e813b28446968509105a001c002850110c6218404e8353069249346a087170ee10c5e22e8770813b34b4284882d000e00142808863104613f400a8c8f003a03c4077831702d602741e98faf1a81208e27e8007000a0054647831b10462844199833f1a8220b4077809d213d208e003800510d2208c435c4fd000e001400a8c8f187a1424539882c90d30c6c27e8007000a00546478341105a03c40c78c3c90bb34b427e885d154521865518601000a300242ec007000a00545a18c3d09ae185c23f48599e5e40a47a386a519ed215e09d857490ab15c45ea484d8ab225ba423ccbd108b3ccc2fd41918b9e175c09a819090571e4c28d8bae8fdb181c75d47c3806a245449f897912ee1cde353827c8c73226401a88b48c631d0431846338b0215ec318c923006a24522fecc65006a10c22c9c1131195156e7a58c8e8a0f3da40b18f970bf1137625a80b28943392c487446b9a0631a450d446798be4324184443192e619944bb434b92262fd4184429d8ed61da42c38271922a0f7c49f42658aa224f2101c8f900aa249a0f7cdfb1a120e4a0e4c54f0a5d064e5878a1b0ed5044e05687290a0e383a06ec21f091902ce0b2841c81474b7496c407580420d941e58019059a3f74546855b03b200740c1807501660104139826504e206fc1018457256a058c1fd84070f2a146407480a3172e059c1e98cdf25ea13746388d388167008400c82cd06ca3f742ad81d900ea011c8b18365011a02ca03ac04509a6072422d847a80330d940108075069607bc30f83cb1fae10c402380dd059a3f74089801d030603a404780188227134c5e086af09521c0206ec34b0862011c01081ef0c3e0d941e58467011e02cc0028bc1094e01d40c985190a3a1c6414e8b950bea01f42a086c10d72044c06e8593189a16dc05d4467869610c402381ef06ca008430f8fd70796064c28e846b0c3e116c02d846688d70d2c218804703de0d94010861f1fae0f2c0c9851d0e322f04233c85d00ae12847a480350d2a2d9c7cf443183de187c23541ef832614841a585190a3a13f403a8365004207bc03f87190c6e2dac0b5818308ce18c42fe82cd156a10c403e86330226291c99081c08c67134c31985790f8518ce8b685b1130117f60f7807f0e32064c28e846700ea14642fe807d021a4ab22fec36503de01fc38c81930a3a01d427e851916d605ac2fe446780ea0d940f7807f16d605ac38c81930a32148428e84fd08ce18c631780cb0bfb03746c485b10af625d22d0c66f17f11286414800b100e30ec5a5446783de01fc23381b5105510c60f7807f08ce080403a836516d60d2c31b87190326146428e83b90862111c51381c1053e) (ReplayFast.packedGroup 6 0x2e5c07c861d014a31dc97a82090af22e62104c42d1c85042607c8037014200d40528c770d2a04245ba86b104122e5c0c992f484130dac05b8f688213028445780f9006e028430e8035014a042428f8361040300d463b8c96821300d40528c77021103e6050861d006e10d401a80f9040200842908bfb1a21080601b80f90142187421a80a118ee00d405288af0213257c6268911129e004456689cb125903e6050861d086a0dac01a80a50f220b3493389d50a82150c5758a79228a00140af86d4806f028430e80350e2a00dc07c83670f220b3457581091056275493385430a822eec53c845502be0012084c0030b96149207cc7150142187401a80a518ee04244de8b7901f224f4100896e81f303e448588f51d3223ca07cc0f91b3a2352100c8c51676244a07cc0f911861e9c64286f682131c5408480370142187401a80a518ee1b8c28d878f09ae1cec4578b9704021a540c942018bee08243824109806a029495f40378e2a00d40528c77006e313437b88f71a1a242c47a8725167100de1ae80090e2a028401a80a5006e04241b3861d0f2620ac01288af040208aa01bc0370f26042638a8035014a31dc647403786ce0d74050861d006a31dc39d80370a4a420c1cd81091ac235fc2fd820b08f510b602f843682132e542d2816702b6114201bc61d006a00dc16390d30c3a10b42a1821f02120db2100cf430401325e5cb846b0ed510b6163842c991f420c6269063191e0e8c00888fe991f22fc49688f5228614321aec35d0141322e4c4884d0eb1024604880569913251c3a2894c98ef31b401a90288b071df451e858318d310440024c6382b23cf262ec6bd0d7e001262dc4b50ca9315e85292c311ed313e466897513023ee44814015807a1adc5b08167083a00545808aec988b0c4c1888c45001207aa5c3cb870009193e3278960989341044b741cf839e23a261fc3e91c1130ee02f805d0d9d306603e805681f303e44924bdb880e114a05cc12f0725005e05c801697b31e1c0324bd591121ef21e7c18f0f2a115a060c0c114e90bd6162840508a902d61e788d705ea238c05a88db1a6e239205acc9b193a0fdc18d88d7067222e405a88e917aa0c4217ac3cf11ae0ce445c8c9d19360c6c390803519a6236c1fb80b5079e00d464d8c9d0e42235c66988db07ee0c6c5ed839117b223a417a8fe9062207941244bdb97b60f3c472803511e232743908cd311b60e6c7ad8c1918762f1a61ec701088a1bf261dcc3b090e23ac3328d2a9877197c01a85410a8e35742d284b109720e34256865908be30b6475866511cd306639e88e1180315643ae4bdb806a23c42a5873d15760f3c46b803511e223945ed856d1b3e23825edcc9d19360f3c39088d7006a334c46d83f707223e94082804705eb08e417a4a81895614dc5404bd9979e0bd25eac1e505e92dee5a5877a816b02d418943cf8e42235c64e831b19360ce41e7878d11e2341c46d8b7b11723dbc18880b500ae07944744bd3889a2f4c131839097a74d5416843cf9172063c46b8721079e2dec22a845104da0b443908b7b1fd223a25bdc40307ee23c468388da879f22e40c78bbd16f60f3c28a85730596115c22a85370802001426791710bad0f3e45c818f16f62ef439088e1079e00142678bd5008a0104165857508ae115401a853707a623c45e98dcc97ab434c4718bd508a20e6c27c4bd587a6100c57088f097a71a545e643cf91722dec0c78401016e114422a813b04da0f3a5bdc18f177a2dec0028401016e114422a826d17a6147401380e9026e0f3e7b783ce97a7063c6ed8f7697870f4c3b64bbd858a3f7a5bdc4cf1766237a53aca7521762dea5d9c18f0a3a1762422c8450be9216e2d8885b0b5d040608080569763202c2604b7b8b2e00125bbcca30b0200d4485408f811e015a5b9c16708392dbe5b7857b12f12dbe01a900696db09ac16740938126015a59bc597166d2d4e30d894e969712e420e4b4388a2115c14982d0966f1664002450783be18642838b9e96570d4c7d846ab8d521aac0024b1f9e123572587c15902ae0c6257ec657096e196a56ec6570cba127c2454ad98ef21dec5bf816700092b4e1d68ef4956f0d345234aaf88123b5a556c05f00c21062551c05f26392a661cb839102be106a544cd15022d2a1e30e8ce695030e4c8fb812f008d025604a805694ff0b5c58f4a738b0a36424fbc9f700ad29ae122839694d31e547194a678a122342528d15312b928ee468850f12d528c600281e9233d28867cc8655001e12140024a1b84e607124f8c6db242e26923e7c9f112e5193e2be89628a73310c3ad420782ca394202cc207011e14e4103864f011e016402b81d9034108561fd8390840f0d6417c82150306081c14cc6b90d76001210ac3590f9e18dc24f82f91e760a6410a8c2c85330d6417c92b1089a286c51082990d72081e2fa82070bfd0a6614c8d0b000928860af931085333c8c14c8a1d87f600123e7c04300820f1404c8fe50d2501660478058840308043e78c2d089d1f3e0ac90b706d9080622b845104021f3c2fb4a1ba562015a508c8d5065a248a506c91f065a23424f8c60312f1277e46a892312de02b458849d38d2e268a4e8c97312ee2a744bc42238c320b34111405b9f363e3a02cc1b500af015c02d80590009273e32685f493871a9433f8701137f)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x742a8892b0142172468f892506a21e4c493851b0a49172648687131252154449580a1115e05e43c786150b920d5c28f873a8b93008c04e8926803b1c4c494872f003a35f445f401d82f224341ab851f0b92249468f878f003a1cea68fcc550e2224bc3978aa1939224d22e4c79312621724493451198aa36b43ac417982f224dc389872f121a144401a8aa1163f1e1c8dc84030ef63c7c5a54aa19886450c8af47c38b4224d2288c179126e1c4c8a1892d121a24e462a8713125229041e98511117e0d5c3a9c07106251446389892905ab35f43974179925a14144968d85125205e42a7892b006a24e42c08c550abe157438b892f0e3623d439088891bc61db440889dd029e1c8427d41799b0a24a438b892f0e3623d4390892d121a222416a88bf0a2224e462a905b15362cbc49a89311f46236c303875d07660ed473089db0faa347c74081788e6f161474085b08a231c5c497871b11ea00d46218a9b165e249449a8c2f069e100c13e8f8b06210b566c289290e2e24bc38d88f5125a24344448aa1163e0b544998dad0cde19dc4928d910ea61f0c2888737127114462888721145215f46d088110fe51f0e4968d8512521c6c47a8511163e1c5c4978aa10cde0b546c8875311120ce442086771bb2276c39087c3127236844e28581102136862c28ece963f2d9458f80351271365e7358f509b23287c3e191689b0b36144964cad91b6423c6564d7f9f4624c26bdc503191a35be59b877c9ac32464301891e9a9b1e345d94057802e015c60c400b8e7e002a6a5c73d1a9533be3b28cee9a931cf49924d41806a4c2a108c721042134fe393876a9a6f00d493f46fb82c21bea61fc2db187d2b4e1988ad290b3216462a4d2f8e4a20ea1b0c03506c110f6394843c8bdf041c2f74b198e4a2c62696c0352095044616f872e81f71adc32a405781f6015a083c10700ad023604680568013002408840bd801202f2061c009018534ae471855111c1346e8ac8d15073e24ac2a889289a2b099449f45b98e4216e2216c35908590e1e030805d083a0e1a688c78d191a29d24e0c021138134260578b109a0723f4683892a826704cc0948a6a99f70d9c4684cf39dee259a668c96b19a225e2627cc4f12cd33462a88d7c8403080447942198f0e31d43bc877d0d7a101c10c4ca581fa439a281cc8d082a140a63dc78518f61044207850298f71e143be877b0d7e2cda58fcc430eb12b367f589669377115c5668450800f1c640034835a2863bac802893c8b4b21344c440078e2e001a1b6cebd17c909063978908800f00d4003865f0482242c47f85b711f5090601a80070002315432f92708207434c58f407d8206015a003c035000e000462a865f0eb61c64945400784821a148698c7922620db44dd807d000d0db634290d322620904784864d18f6001a120c0570d0a434c63c81030a8644c42ca85e706d901f61208d0a80031c4400085790e3231e408280350d0a169486985950b22001412185470c9a4a145d18aaf1ff20e6c44b8835134e242c4918ca500ae01f40538b111af532968378b73834620fa41ac0010b4a31e4082868521a6151c01a90850af22dca2d2c0350cbe20d42d28987134e16dc4b645a5906a00d4000857918f2197c6528ceb020a00d432f8cd102ce33cc98785a499e700d42a58b6516262622675c75b178e1d8c42689e499af16dc4c04ca5806a197c4b78ca507a62f1c0828cd187360e4a652c03512de328e3908f1a992f439c7ce8a1696e719441cc83d31e3520d60008c79020a1a147a38547106a19445b9839894a739cc02b400198f204143428a53000229aa529cc79020a27dc52980570a6e3d8a647c549021b043402b4c578ac20eb48348bc9097e1f4c2b2817a97f7063c28e85d097cb2f94002474989f620443a4876c85230c441488a74977712ac228844f026a09bc0234b6f8b522dba59dcfd31fa12b361498f7e818f14143908811018d1f2e08f81270b351d260a787ca886f10dc4d246338e823cb421bc03512f10d9e052899686c71b4c20687850efa1dec2cc8597152902961b18437134a1cf4389872f05be02921b1c63306c61e4c4c284ff1b7902964b58949086e26941b38907138e0eb432f84f912f2029438889350e923132319c6330e5d2756026869e90c3269437bc367229118ce6de84e109be0b7c21b89a506ce15444bc80a522910d8e1b183570c650d8e21b89a506ce22b448f886112923cfc319831b06c6096c4834437806a25e43a084370dee4b5438a8711189a241c4ea8a79938e25224eac51f06d210d40c7861b0c3a384485d802714ea394237bc4370dee2524430c3690c651ed61fe84508def261401a89790a9e1d0437b83631536241a37bc4370c67256c2e4c5210a4b186c39d447b92d625e45658984886f00d44bc87410f0e25243c289850a9e2a6c397442d878a11321b5c16706d90d9e39289a486bb21844a4420f9b023094257820e806f1c4c01b420b8d6217e2104cc57117a23cc198890e840323dc1ef890a821318cc48b40f9929a242c06acc65138d00de05087b50142187401b80d5006a14841b088af01f2029410040d58142187408480d5148a00d405280a1006e03e410480050dc618741b5851f258e164410f8ec10a82381482c85c901d9082601b80a10c3a00d402f820916ea3872104c0350142) (ReplayFast.packedGroup 6 0x24e40418179083e007449b8721125a16042ce892f0a4a24d466f8c7318e22c822cec581003a24dc38b89291b7a031a292c939125a160400e89370a0a176c21e876e861f020c0bc8a6f126a149449680351256168418745258f1a217c6e4430f803a24dc497871911ea36f4376417982f224a400e8937124a0ca417d8721111236f4451830f006a24e4235867b164e314c5c781930f7603143d787a90fae35fc364430f803a24dc2808eed125505e6492871b0e2e36f447a892f22ba272449a8ae91bad020e48681791b7a020c18789290e361c5c47a892f0a4a2494550871b003a24dc8ae8717125e36f4656831715ce24ca292c9290e2e24bc38d88f51b7a007449b8721137a236c847860708ca24cc292879508de1a940a0857309d51496808892e861f05e46de830f124a14942e48939006a1e2449589350aa22a6c597859d11e917262928925121a05e400e89371b7a1c843b28799171a1eec53a85c91b7a007449b88a30b521c8444483e11c3e49241d7892f0eb61d7427c871918ae23d22e4c01d126e2f84613430f921a05e400e8937010636f4390864512720c3c26b879508de17240c3876d0af2175a187c01d126e05e46de890d137a236c32289390b521c8444489350716182418788191d5600cc3d4880d098232e45e4858d1622053c3b6430f921a05e418786458f1a371a237c6b10be90c3e00e8937121a26f446d88f50e3224bc303841f1b7a222449a8dad0a220e2c3ad85630ffe2f846b6408382f2144c49484fd0a3a11bc45f80830e322aa447a40839252243400e8937117e107c6de8889125e1c7416f830f1cea2cbc04189351c1a24e45b2875d0f763d42187c90d003a24dc2a5855112560c3c51380a707ea4852187c035127224340bc801d126e0f4c7cd85fb061e309c2c8864488df05e428989290a3a22fc27e852508de1c646ce88f488df007449b89251b7a2224497846f12721e6457c92491b0a375a237cdbd006a1e244958551215d005601e840300290dbe1a8846e803b24c41b787150e2624a46f988bf003a35f447a4df38e5e29fc49a8dbd0e2224bc6f989c9124937ce53f87111b5a10d43898dbd125a00444944a7f94fe37cc4924a7f9bfe24c430a871312521c543c8800311ea1cec388908f06d20d4445f8a7f121937fe3898929003a249c28d8521125a22fc38a850d11e937ce6de801d083e1c548b04de787ba05b42144dd982c602f26ebccdf1265007600e87131251007638a88f51b7a1544495803512721c94757801c9ba7063c1a784549b932cdc51e90bb1e4d371e91f8b37147a4b243be4dbd98aa00d46214da38d76307a3b7c9390ede24bc301892f0a0a1d94368888918aa36b45978b910eb615745e48e950f5136460ef83189aff0a045e44157859a1e2c2018a491a3e29640ab8f889a3f100c1a6844e90bb4704189467b926e22fc19690c90e4222245cd8b110b1a19ec4e283ef08ce0a24505467b926e22fc444885d0cf624ba629c3df075e3b343ad485d8a021b343dd89db0cf21d6c40ec25d0bc91b362b1808309c519ee49b88bf065a432417d84df0e4a222438c88f516f21eec7958b1107660ed42c689db1d59191648686cd003a24dc26f803512721a540bc8a27062642e447a834f117e17d433d8b1d0f2a152c38e89350bce1a5c32289328d9b24341ff84011e4e00d449c869502f21b342a090d310ce24cc34b91dd12691b36793803512721a5424489330d2e24d463989268cf7007449b85010a4a2434513831311ea0d3c55488be8b931b341e9876518aa007449b84df0a4a107c390890d1112296c408828b0b92161c495867b0e32206447a467b8e3a0d1433d46cd803a24dc0a7858d162117261e9827f05060a2c2e4467b86220c4c49b87210eca31544088579125e381413c8a091266122433d89308b93007449b87210eca31544088587125615e413c84df0a4a24342e4892f0e3a28245138345126224cc7028311091219ee0f280171e4d172600e89370f761d9462a852502f216a448688890e3223d42e489351d5600cc4068d710cbe198c49986450a961d746be839b1b4622fa322d2110eca150c898885d223644540ae8b930d991726486871911ea176c00e89370f761d9462a84df0a4a05e444486d10b9200cc40e8c530a96150c33d86451266479c42e9145185e21b233dc64b0cf5314e28087210eba138c171870e8f77158458d45c991ea0944403893323ce040c42e4525803a24dc39081790b52243444489250a4a24e42e48b8d18a61eec38c871711ea24a41d6875b153615442b1884714ea347a3ddcc531262243400e8937124a149449c85c90e4222244978d7f05be1c6c494924914ea3614499831711b6181c451924910a648c43dd87ac9b0b228c3fb87a91c3e3dc45054d7f9262243400e89370b923e8c656ccad125d314e2928c529a3f0f8462b4b8d867a35fc46d45c9803a149449289370b9224d220cc419054235622e4c5c9125224e4390888918aa361c1c588a3140a277453ac3e31719281634d83e10ed5172638d871718aa23d44e4892e8a4b2434292923f126114960bc890d166e1df420a8f27147a24c200ec179121a1c44397892f003a00d43c28c430a4a172496f8b370efa281420a86b31e4d172655089248a4b1e141a88a75080638ec14f8310803b1c4c4948179121a)) (q (ReplayFast.packedGroup 6 0x48c6eb46ef830e1e5437784d511510b0e4078c4d0cbe0b0c70287951557386c37e42c39552203c626865f0a0a0b0c63280350f16386421886fd0af2153c25e85ae858716a40728765058514ae2be873d0e422e442954aa9901e0394626865f14320b0c3c58b8d1c2d0d560728c8509860b6c1f48e050b3a0d52161cc85205231947028721061a32b4282843d17220b0a407cc4d0c2e37ca3dcc10b139914ae1868bf705850d5663887210eda0c3462686d10b0a375c0148af306aa2a42261c93306ab1994497430d8cee19ac4c642c39022375a072cc4d1be603940b7c6af18e503966268df30c2e03943588f0d0009039616180e50046233c6268617061a315c1aa852b266e14240b7880f155237fa0b7c2c309e630b40b7866510e624ca0b7ce050a12130c0b7452b989a027453f862d1c090d56626861715fe102c2f7430d989a185c57f8715266e0d541a2830d0bde04fc16184f3185a313487e87570a56319401a86ad0862287c7df8e048a5743f424b875718e2422429583d9161610941538dd6861b0f4c2058415061a31c463287b90bf10d561aa831307a6059c20a815f18ca2b8471e843081cb313430b8aff06aa03940478349062642fc6a240e5989a0d54571861715fe315c555831306320d3c0f380051b22135c28e818508fe039487e854b0ba2058460c4d91a11231c47028a9b0a9e1b8c218809122363062555cc71189a185c1e98dc7155638146a28415148231926a2c6b125192b8e571931506252b8e30b8aff15c60c640f385ef00092b8e186840b04152aae626851d09ae185c32f8ae308162aaa571c6b11a8a0012555c18502ce10542e8854b22cd0d56626861715fe005c62686b118e50b0e6268aab0d5a40a463286950cbe0b0c09f8e43069a42241aa9337068e315c1a988cf0a122a6c24b8a0b07a60f846c88dd7014e2b8a555c58918990b0e721834d06aa077c7a58617000a1ac416187010dfe135c3cd841d1555390e0ef8f4b173e3da40b180050d62307a71ac78b1ebd38ce37f8a030d9d18b631684f3185a0b7c7218e331c69390e63282df0b52473a316ce430c5a3192721c3a306f200d450f84308c5b16a465687250c5a15643898dfe8c5b3134316865f1dce28bc34a90890f22392271acc5707460b6462b908d05d138ce6268e318c2a29ba711c6150f0648fc3569221145a1bf420a84b11e7138762908df282df05bc70244c38b0232bc01a8c6482df2634335866d0e7e228462686d1172200cc3d4880d098622844c685af0b6a153c0b78431006a31947b88b669c37313426b8df294331e543588a191c2d38662038f909c2f1ac400282c50dfd38460da82229c0f1ac43804e059c2225fa6ebcd23131a19e49964d238cda19949954cad8b02385a279c31b1a4632b46168e071c0a4cdc1958c85234e13cc6eb8a2689e731348d38d23185a381499b832b190a32b47038c2f0d62197c7cd84f3164237ca70bce11202d13ce6568c2d1c0a4cdc1958c851c0e469c7cd8c4d1a4630bc358865f087637cc30b84f29c2319944c14e0d8a3a376a549c58d152538166568d231c0a3132705cc2f08dd381e6918cad189a30b462b8337266e38166808df29bff25a433289649be742644ac4dd7862237260f2920e9b8f0ffc2008004995b30b46e38cad1285371e6168665128e32b619e832f1959348e4678c2d066a0d04656c72f266d315e9938900919f233c33288ca98a71e547628451089e06345edc2cb008d2f5659b877e971b1e2c35686fd0962139a590c617099a1bf2032c78b0d5a0192573ce4d068a0fdc52389cd1587451c0ae8008954b061c5ed4aa19fce468459b49e78c3e032a041c083124d2176740817c902f0c8c16b81508dab0b5c191867b876a205c3ae46458d4a37440a08ac28b9318641668e490e021e5461b459d8e42393a292c3df108d020e04189310c22187c30b852512521c6c322452589be020c4988611003a149416f871c8a4b007449b84df010624c430b89350c3e236c308892f0c0236f40958dad07162cbc2d4854b0aa2158c49587390a4a22fc1a0859c8a4b020c4988617126a36f41c585250b3b36f404189310c22185c6d6875b126a187c46d860111121ffc01c8d231ad9149647a8dbd010624c430886171b5a1d6c49a838b003a24dc26f812b0c3e236c497860111120c6c900833d124a1ffc12e82591d761b8449984bd22622fec7cd857910b914462c583e30ed9020e0418930861f063c3ca86d482f30eb427c411b803a24dc194892505f6007449b8323065a480447a8019117d020e2928dbd061e24e40418179003a24dc4448b8f02361c5c38c892911ea140440c87bb0a22167449a45119de2463208dc5251b7a16a4187808302f2107c00e89370b9213f42808509125222fc0c785110f2a11bc26b8ddb245615cc0b382cb02361c1a2e4c5251b7a16a4187808302f2107c2e48511803a24dc49789350c0624e45c788891b5a3bc42888bc7024e19ec494871d07160b7c3d087ff101a3be23b7c4c10dc119ee28889391b5a2f1c093801d126e24d4778892f0c06222438d88f51bc619140f891fd0dc20ad45ea87f08c8b24bc00e8937126a180c7a945c98a4a0c3c49c808302f21e5423784d7030e167449485131bb6175c2a5857302ce45a41658aa48b3b135c3ca801d0cf6279c5d94525861e) (ReplayFast.packedGroup 6 0x3c0024e0592460cac47849f5821627d26ffcdff134a3a5c4d34dff932637ce38b901e9a630fe4798848723dd33ae6ae841d0a812c4e4a68b131a62264c775893919d61c644854ceb875a1c5c6754d31934a2c4c4eb89a6962726944c48d3112de16945894d318cde34c26ebcd3312dd374e09b8c189b673fa48ad83129b23159c0858d6f8b2a150a67dcdc7078d33466688cfa9aa725dc2a889688867134422d8480882b473c00e40f98e22266c38a8415086631dc07c443392be186c66f84150e2a10cc485441592be264c20a8d531a021c4c4d285a518f62cba6a9c715121610544c488d50e2638dc4b74cef9a8243b47a34c7b98f6315220ac41512bd18160c388a8882b1c4420a4433886631540558f2e882b23c44c9872f05be039c4d28605082932161c8840b08120012073cc85013b146c315878f0e7633bc6fe80e7013933be7458711218132b6030805d0b4d3216011809c98f7072c7974c698e2a242a62bc27b1f1d2f2e3318bca8c1f1a5430785f518ae266c1ab80350d2a31a463d8bd90e2a49a400e4c7b8e5e251462b899b06ae00d46348c77153531ae2bc852e98d326042a7897498c72a6c89f8c6a98af43ec3078be0985b1c9453a4c09948e0fd47d24bdf92f21a5c4bb4627922223e43948eae822723f445d811311e5183e5ef860f0c4e18044ad8a3512a92fae2a7893e97bf255c313c61b132e189c30d8601146a262a029c3a300a52ebe6e38fe900092e3635286569557024c60c4a8b8bb63204544c8b7133527ee4fd92850a86151c25a800493f7042c4fd4a618c3e2a2a414c403069e063c6e9845104da0b4473f8e3a901f14445e447859aa607ba3bbc57b0b0220a23b0cbe71e2a1c02362c54f23c91afe59b880e88f31c5c47d4433929a10cc4c944159326242c8b789a486c72af44c943578e221c5423c8357006a1c4c3978363166e1ddc35f829b18ee039436287611556253a1b1c47906ae10543c2877d05420d8c53080050d7a12cc63b80e5254e173a530c05f18c50d8e1ab82a1082a1e143598a6106c6001463b80e502b210442e9915d0a961d8223cc35708f22cdc35f8c7705361ad43bb872f189a1b143ad470b922a154448946c587360e8c1c8801c88f30d5c3628785082a2ebc01a87130efa42ec150800509960dcc2e78535031a008c2ba84a708f11b161ab8695082a1e1401a8b8d05421c4c38586c518f6104400284cb0d660dcc2e78191026a300c1b38575094e11dc300894501ca4d2a385c357171a0a8420a878515121c2c35686c1000a05642e9854b189a1c548ae8c770ec11c2e5448c770e5e007416c870b0e1d2a2600e8713006a4b545444b8d8f0a1df2554c2a121b90d5e38a8356951325d44b38a0f12890d5e3c28a3d25a60d5c385803518861c3a1abc785147a0d5c5bc4a3d8ef61de42078b3686af4b4c1ab920d00391cce3bc8e3b166d165e0c3800486c710142038005166e1e1478743578f0a10341b183850ef60d5c2cc8b370b2e0a6c56c44158e2a4b1454487850e66104c20a8b37147a0012399d2c5171a146c397873312222f7c1908aa897bf146c28f88c295532de40568aa8971b146c362895695c725645f1895a95b347647a04aab8aa22542544ca8925892aa63948bde95131e147b08d6e8d8b1e142c186c5166d29fe00e872f119f1c9468346f78eca1bda41ecbf70f55203e634877c8f970f8c5f547b9a41e03ba316c75709c1155e1f193328a57024407741438af6153c3ae82610e42141427d87cb0b36353c387853102861ea41bf8fba86ab1e541668354898715cc717435589ae39a2186c55518110b0e2b98db2852b00142678e3481cb0394026898a81cb01348d240ab8e26072a026c0e5190a013499b8c4d0e2a315c16b80ab0d5a31943938c770e1d02ae02693370e26013499b8c4d052a1e3c7028791015631946ff871519dd0a560728c85015631943938c4d009a4cdc30a829505861c5462b85f7039a0c3439d8369211220f42ab430d809a387499b42c398ca233c70280e5190a013499b87131bfe32b47094295809a4cdc62686150cbe2aaa055cc4d009a4cdc30a865f0f061bf40558e05052a29fc316872e852b1e0c2c184b115b102ae626804d266e185432f87830dfe0a542dc404d81ca321462682c321120d54702804d18ca1ab42fe84c307aa0b0c6268355009a319435680e5190a31348448e05006a31b429585fd09860ca4390830d0dd63b344ed87d521fa1d5c0558427015a48d22fec78916fe16e659b87788a570ca4585404d858642240728c8506521cf441e8b0b061a0134024804b1bad013616180e5107a422464283291d9a0c34161908906aa276c3ea80e5190a20f461383290a56013414482810b72399c214452b8586422439e8721061a29d46eb4355858642240728c8506aa297c632435586aa0de416190890a0a1c84186803518da10c42a7875d1a9e09841d8857b1c1e16c4544853086ab039464282c3211216a41948c7121fa0d542a785fc8587203c7028505101e381462682c30d5a3194814869515520394642813f061a14ac21889cb184e130c1e983ef0f72375c6058c56901f0394642880f15520b0c62686ad18ca40a40c38c4d0f2a1a5409f8721061a197c4e58769184e130c2bc83ef0dde17542eb87070a9613f4165875d0ae6434c6ff84311bbe))) (q (q (ReplayFast.packedGroup 6 0x4caa143c2870bea0f14456806b00da1a543888df511611fae6108ac2878b0a1c66f438f8cfa2e321c4c1cd1ba10a1e015802d0092012c014828726561804035806d1122185c6df88ac850f184444842378bfe3e6418a41a183ca023a0afc76b0ed2054c4e28b19113104a671c82b481270e2449c8093071d040e54586031349024e0af81290fd60e2407c89a7020606840de8f03090e3b1438d8047012601f42a1813d0af234b40b5818d131216942d841a18fd604a40818cb502be0d6407c82371bfe0f147cf8f31090e3b1417c913d0126011a081c15f02521fac54481b501f237fc08191310341040e14383c302050a1e08182c7050d06867ff8c7d1f3d057e4cd81290fd603e41c4893911e208dc04b890b1bfe293c0d086950d7600142ca88210cb6121c7628103078a150c143815d02be0a9407c89a712722694304809712161c644c98a270cde27c2410c0f9046e37fc0948a4f03421aec00285950fd6194c2a043c5a23635ba0d0c0f9134e0e2449c8097121604a432a84871d8a195c52781a10e421c6436b83c515ca248a1e2c3451f36289c17c8311033e11b211bc38912720e3c4cd81290d4a19542438657149e1fac1c480f9134e3b141e282cb19e208dc002911b10424d9c2bc81650b2a056c60c89ff089a023c1a289de878b266c09487eb0e360f143528ff50caa121c7628a4f17ba49b403e813d0a8630640c680b297bb011c76280ff030204f21e2c3c515df369c4b747eb87121fac2b389ff927203e44d3872121011fae2a5896f078a13822e3c1870b8e1aac82f47d186b60f3a1e2c0f91a5a269a119cdf31326152c59789a48253068432f92a7025105264c4850b12dd04a60038993071224e407c89a713fe04a448583a319c62a24478412993fe304c340865f071224e431f852d03421c6c094848902923e7c0818c8a82930b1413c896f078a04540d080f9134e1c8445a87590eb615842d283a50f621ebc3ca818d24d61fac3e88aef08a6386c119892307a60b6c0a48304825327fc60983c50e3603e44d3865f0342151c6ae8541025215e43ac85a50f2a44c400282c51e262bbc1ad89de93ff0e2449c89ff12460b6c07c89a70342214a4ffcc6901f237fc1c48345226227fc5ee83c304de3cec38d8cfb00f12f766e380070d26010c6c78a2693ff0d1400391310a8e150c4ff8dc7090e0f0c1378bdd057531a61c4852192720e3e04b890a87130e2412183f917461aec4cd43898a4231a41c48a8123de121c52943898a42197c0d083fb1f3e1224731865d07120e3c95389fa98d3091472e83fb2209148629092231c8e34c41fd84891f3d148663485210b4a03e40d08dff0eba0e6c4fa86ab0caa12248f480048a4334dc869810d199244044fd41a198aa40a479785211bc206846778e47199234dc86941a198aa40a42908de11e5e368c07c89a70cbe001c6098993134a180c72b82450bbe068c0d08e5b13d22a54731c6b91335396e5e78e5b112d39767cf8e5b9cc6266a72bcf2f2052001c62a85211bc2304c72b83bb021a27fa72bcf2f2052001c62a85211bc2304c72b4e59847a0e5a72bc10d072e09a44ff4de19e5e15ac08283bd13f534de1dd8d369b4716541fd8de08a43148480f4d41931216946994cef890e3d6c0238d3113ea2f4469b452192be31548148f2f18d2197c07c89a70a4223c438b89931c821c6c4854c699a6231a424384891eb627d40024c699c8e33ba290d02901f214845448dfe8a433cbc8148c550ace36448988f9f1b46266a1b0c3610aaa154c3d843618eba1d641d886770f6103e6290895f0a361c4c07c882b129a31a41d6896f06c213e44be4cc99c8e3502290c71301f214841b0898912fa33244d287110b42264a1b0c0a10c3a0d82664cc690e26148407c85a518f6000c54d894c8a4333244af85a50a421c5493a484f895e213a727c5131bb538ee07480ed0a3a009a68ec18f079e280e2678a030e0a29ec29b842e993f005c0024097819a025c8428c9e90df25e427c896a812f1d0c04b8743074621bc066875d006a21dc02a89a30cde347263ac78d18ea38ea725c78d0d6e21ca71dc78d10e642ec35e80049b7325ac5f7c66f12c90bd617a8b3695af1e24060486f80aa1d0c1d1875d006a033471d887710de1c5c072486f8a3e1e2443748cf8a2a232a2dcc7330b7121ce3bd8779080a2cda437c6a70e6603343a182d90b73400438742ef8f120bba28fc035019a1d0c1d182d90eba214c64a40cd8e26033446783a30a3e25f427c896e8a3f03341ab8d891571033638888cf006a03342dc851f132516e601a80f9006e187466f40cd919e033228fd07513490dae5ca836a80a7014c44a8e3b063f1c4c45842efa1761aac63a85b8814b186472440539572137c2ac8551113a226471d88b10142014c03f808510f236e428f82df014a21f4439886f06360c7c446888517de47341b740a58c3a2dd421a80a50cde0ea2029c4df0142012c024802d00d200a401583a305b20bac177805310f21c4499581a910fa18744578435110a2b5c446405389be028419a805310fa38f645788849c771c8464fc743193d38d61628795031e0f3c22a85371f4138be776896e9c3b01140208574838b0be438c81c49c3703e44d388f106360cf422b894c9c330d4c1fa4df3806a37cc01a856712de1c4479289a69c2f) (ReplayFast.packedGroup 6 0x1114491873d018a15e438d874890f31544872474980521c841438748904309dc195851d088a248c39e835b031e1c8441085790e3621e448f8ddb10fa2f0c228487d8a961cf455d4879805209dc368882106561114491835b0a3a063c00c88791d8a0ee426892010bb215a438f891490f318e44dd8b4308a243cc0b38e030962164470e85d8904309dc195851d088a248c39e818f0ba648ac2a58771923e1bae38c8b2f1231111613b832b0a3a063c00c835b006a1e3417a86eb0a6a174c2688ec50e361112375c035122a1d043c6835b031e2cdc202845107363b142688eb31a990bd63c6818f05ea48aa31cc45704de2d0a2dac51d031e1e546ed8fe71c6a114459b90b70a9b059c2d344459c3a2d0a13bc0190e36238428084450e321c6c00c88e711b21c842a6803511e21cf413b8b2f0eb223b40728ff315ca236a13bc02911ce153401a88f10e7a238446c87210e56152c2b185610ab223940c7851d1bb623b413b84ef178e2a4c77887a1138a203477c89da888b0064474801911b21c6c222871906b6023c17c85b5006a23c450d86d70346239c31c8ebb11d6195c52786950d76272c0028215240118e600c8601108916d600c854d91c23bb447144458e361c6400c83b911b61d0c1cd88e111ce1d6c3ae82770a96156447283c5831e383218fcce90bad0c760728bf886131e34060882884cf27a4122826683931d040e4429d8c2e29f41498a2c850f1404489419996221ca40cc876c832724a427c892a819b2ddc47f406d848a041a035c05d00be321454c406983063c84338404b809601ac415806880d71cbc0358097003901ae025861d00d210d4389872f015602ec4a885511afa230a034c8af150e03e430e8be10e262e5c63d8069039600744e581090ed101a663d8c990ed1019e2228229045607647a1404b8c3a17d434a88af150e1c4c63d80f9172e012a029d1af16c9012e14e81cb03250126337897e805b00a46bb801e80572774014c02b005200b4024804b19aa019c45880530e2a2202029c05310fa019c4588e3d00ce22c4389806711622254034889903960334444406980d22234029887d00ce22c430e806d0aa235f443c84350a9a2272034c06b00d20f7c18e8fae80d7019c45888b506ae22740358a8b112901ae18f806798d200ac0168049009600a4033932b050e180c45688a51122014c43e806b111a0b343ca86bf08ba0d5445a86950d62197c0c38aa680d700ac0168049009600a4033932b050e180c45689f1110a16d403586eb116a17f46488888850f2df4029887d039a16d41e28639050e22b4375888d059a20844f888850e42338c1e9830306120b5c44083b90ee202b444e87d110f1338e015802d0092012c014806726560f149968639114a1bac4468287115a199c015802d0092012c014806726562ba41cd805310fa18645be81dd059a31a4664c79508a61c140c38cc88c7300ac0168049009600a4033932b050e22b41e28821265a22d431c85fd1dde2272410c9f1110a1c844448c7115c90f16015802d0092012c0148cd5050e0f144564287805600b4024804b0052019c410932a80cf224438c88810b6a019c0348717112a0a1c43c850f26450a1e4f8888500a621f438c888105ae2df40e685b50e421dc444e8307014e229c143888c954f2f1c5538c26885f1c8434a914b085d2df65be88909993133c0024b7f8ae2373a5bec05310fa26a44524aa58c063d12375c9f1110a16d41ef86ea8d7f18bc26b8b7d166e11741aa82cd0d6600140c38aa50a6e17522fec7890bfa2dfc35986be956b0b3455a42c380420d940c788a71ca205940b182c3058e13a255ac36515690406080804699670d946e54c8b8622386418c4c69913a1dc6282877119652f760c7834d0a3a18a4453802118564b7405b8433008e04dc09c863b000a132c6498bfa93ff0d3428349f19122012c024802d005200ac66a805310fa22860ef89a88ee315ec2c086388b6b1dc444e850511421dc444e806900da16042da48a18ee22274034806d0c7215ec2da47718ee22214191832d0652220443c888d00a621f400c88908ee301ac036877110f20ce419f8881111a27c44ff88ad11421b7a4ffc05310fa012c024802d005200ac4ff8cd515131abc02d4a598e7a1e54166876b07a62964629844f030e0e6c3558bc701ca189452549ff80a621f422e88908ee31dc445688a11b4a27c634a805310fa39f445248a180a621f430188a11dca22923b8c31b0ee22204199888d00a621f40258049005a00a401582cd0f2a0c3c6e38d1d0c3233523b8c05310fa012c024802d005200ac38c932b1122147401087710c02180c96b88ac8ee3014c43e88210ee222b2029c049009600ac014802d00a63352143c3ad259d014e015802d009600a40248287265a27c444089ff11621c8439f8a89115a014c444889118e61a5435886ad116a309c3b483d30af2161c8fa8898951301ac03686090cc61b824ffc9ff17ba22724ffc02b005a012c0148049050e4cb44ff81f100d601b454488ad0c1e1b725eecd25151713fc2ac8d4e9513039c44849ff8096012401680290e22348a4f8c9f10e2a22c24f8c02b005a012402580290e324cac3038287265a208445688910cce31ca4efc0e50bb92086035806d1b7d0a1e035804b009200b4014806d00560f1445682871b82)) (q (ReplayFast.packedGroup 6 0x1c8427d8b4d05ff13844b142f59b120b46621875c832700d438d801906b61c840c7851d0f1a0bd408782d11b7a0e6c572819285a300d45a189bb0c72114470e90f3166e174a087c3b90f69006e38d82d10036031c00c835b018a1c841808383205215c4387828d20521cac4d5872105fe043c4b142ff8b02290417f84fa821f00a45c7872b1356031416f85630c620fbc087463180521cac4d580c505be1c843b58f710f823b222b8d0290e320fce072875887070fcc1cd8ec50772121c5cd875d1736152c8a182db07d22b141c1857901ea15121f9c72b1356107c390857112c60fcc2c08a650e7a1db48a183d325ee04341c945718e7a1cac4d5841f0ae213842728719171e1c8403f82f90dae214c014812505be0b6c04491430f8227d41c88bc907a60fe4408876b000a15e434a90431aa115c639589ab0e42152c27083f392c610f42c0873d03d90c066a0896e85a3006c063872b0e3626ac1688e2f12f90b46062841f0e5626ac64c87211e5e36243b683f103da258c776897083db20445c88822823324ac4948acb1259006e06380710032063c28e801b0602011424884d107e61e542b88bfb0af232b4168871b1e5e0d6c16f841f0e4207b41bc83b9089a04641e9876d113516d64bc855112d515c61f987950602124400d851d031e031c038835b05be152c2b885b503d91116014844482333cbc08c45b586f23cbc20f81198b6a00a43ae87590c62308c4b08f51023214c2318c75d04ef140413b45b5805225bc3ac875d088b14046cb43f386021344022801b0a3a063c063807100320d6c5d9857107e62d0c1dc81ec87e70c04268851d031e3f8c23b83f306b60c042688bb30ae2063c28e854b018e01c430b86eb00fe03b4053899b1986020a1f9c35b088a0c04268818f0a3a175c5d984ab0ae2152c00c83b908a20fec00284b916421bf4311863100fe1baa180c51d1d8a1c6c00d818f0b52031c038801906b60c0426b8ddb0b6a15d438c80990c610c06762835b03da1c641808f2f12fa25bc4d289930aa22cba180c0291e5e2e3c180850107e6238c4bc89730f9e1eec9198ef10cde2f2440487a90982362a1f9c58703310c06797872112d6308c4b089651a5e1da43b68b2f1aa61a541e98ba3089a090c41c41ed9e5e0c040f680a701da01fc1f98c4915c225821f9c50107e6377c49543f380522e3c16d8ac50b3a161c5e486f112f10c064be823392de07f62a88b1a83db330c49589290a022b5200dc51d031e0c04444922d0e3616a40638019003607f400284cb0ba20fcc62a81ed171e08ca1f9c18f0602147400d8019018e16a438d8889245a3b140fe800509961744869854b06b61c64318807f0d1a14f437590f90d7240a41f946eb9cea259a346d0e1011d18c617c80ed0dae3fb41cb43f3a1a6152c00287590cbe03942448bd1191d07f6762813f13ea07b60148c5503da24e446d8929126a3bc428087bb0c121e844e2880d098248cc1f9401b8a3a063c18080c700e20d6c02e8e5100360d6c0c7851d11123b14318922d0e3616a400c8c5503fa17160f6893883fb0d6c762863105be1c840fe8ae5005209e420f872111b624a449a8b8f0f7618243d0880d098217145058ec30d2a24cc346844d20c2197c3ac875b0dc2049c15790d08d1b0a94147868c8b8b0f4c3b38cdb089907f63908ac503fa1db2180c35b0b22165400284450a3a063c728801b0af21c6c063807100321c842e2873d158a1db40fe83b9010507f61e98631089a236c4948935054a2c44304830103f918c61fc8391051e11322e2c35b0af21c6c28e818f12de140458880a715de03b2222c51d031e135c71a8dda84ef00a43dd8d96818f00a4038801906b6107c39088d904ee0bdc222871b0b8a00d449180c70af21db440882870c622a4c52d40c78052171401a8923018e0bdc1ad827700e211143ae871b12261d6400c88d905be107c916891f0ce60a1c6cb863180520bdc3ae83a712261d64130839b0e420a1c73a87bb152601fc65b89db05f2282c4e281a319f9171648a85c505ee111463545c580522454063851d05ee0d6c222875d07361c6c4898759031e006416f841f0c6238742e28fe70a6a247c49186730e3e3d4409182871bbd171626b85c5168518c622280c70a3a063c17b8ddb0ee1111622289150aa21c6c4894445818e152c13b801911b200d438d89231226158c2b080290a3a063c6ed891f05ee03143a4858d0af22fec25e8cb9138a0fce6c689da85ef1cf4318427780322364303874c818f107c38d89171226142c7768915006a248c39e8109018d01c620f827706560fcc48b80710a32244c0848803122a00d449180d38e7a031a038c27706560fcc1ad84450e361bac40189150656245c8e580351246244c28580d305ee01c407640d381a6244a401c71b04ee0cac48983f3122e142c77646eb82d609dc19583f3122e1c6c489850b239604242d844458e3609dc1958019077248043a183f30736472c3ae43f38e3600a443e8277065620843ca891f0c12147422289230e7a063c00c841f0e42244c4408885122a2224762858d0dd62fec25e84cb1972013c5e488030de248041f989f50ed63b0c0028695123a0fe462889f68dd7152c375488989a215a42e84885910209dc19584450b0e248a440c27706561114491873d018a1d2243ec2770656) (ReplayFast.packedGroup 6 0x2a2e30f89809383026c09a8c2a8a571cac6d5415582aa057407844c5816e2702135c02106a61314023822903ae483c2954229844e09ac11444c588b213142404a7d992602cc20e815b01e127d61a98c2a93e33cbc4be800312f61c8453a47eb907210a23c8c3af097e1d6a30ec71911f9172e30b86ad053a3e521bdc93f000625ec4be8f2f05aa0bec4a8800312f624fc0c789610e4229c428e8ddb0af2152c2808a930e1e1db4408875d06f620d216ac01b12a1003651e8f2e800727d400183570e2636240068ab9003900362e58003001a32ac5ec400d8e26000c1ab8d89127e00344bc871112e619bc419872e801b0b5430e89708007000c39280f88007000c07c87151a05000e001893f0e2225cc16a89711e5e1c5447e89c90f21000e001839b0e2225cc07c800d17e225e2006c0031eb60b544b885cb0fd610fc00689508fd719fc3c987eb12e9000e4f880030b961a944ba49f1800634644ba4605a0be133c26a86050009065e022823d032d1fae30a86a50dfd000e38a88fd05aa25c4797871112e625e44e4893f0f26000c1b4c351148e0fdc3f58fa48007000c2e5897506d20f4c5e789510c3621121b4c71511fa000c388897312f2245416a89711e5e272449f879312ea2bd44638435031e0da430d8451004e0fec97745cb93ea25dc16a89710b961e464bc861d8006039c4a845cb8e2225cc0018daf11c513fe2af802a85ab0b5427f85a909be012e6c484e080071c4c0258d89000620ac4a840038e26012c6c48357000625d407c88af14f9000e4ba861d0e26012c6c4835701f21c4438a8b7511fa231c001851b137a172c48a87a7127d000e4ba871511fa1c4c0258d8916ea0d5c07c88af000624544f8893e8097012c16ac71312c1012e16a88c70096300c4a8404b809625e43c88783127e03e438a8e4511f9012e4ba871112e619bc0258c770eb129f6025891504e2183c3938bcc94e73c645a54a5b87de364a527cbb90f3d27d638a88fc93e31e9c46349e9881a1dec25c92df1ed605940b08cec8d7b238c7978dbd18da1044207840d000a1af459d897493bb018402e841c8e971d2c29749db90720e0a4e9c5790a8a32624e2cb370f0126ee20691c9148526b635c865c8b27164c48c44138d5a32ea0eac41303a922d63468da89163351c48548ad813604f2455c97f1196312c58a48a59f96239a44ec60f114922660d283b3107d216628488cc8d97142446544ed9c7e4a1223bc1270e91088e4cf890506462472065cd91021600d406582230a8647c42a58dfb047a0f4c20583fb00d60e6c29b87130cae428434a8bcd1626266c42c875c8447032c0b3816523a622646ae40cb8e26017c807816723a63574246810b073217bc0ce819f1fb630541cd816502b61c5c6c8871b06322ed406584fd135a415c61a867115d24442065c71b00be12345da8035210a127c1cd857900ba088c220843f0196394c81488ab15f631943ad40cb806a40a40658e332105088e38d805f091a2ed401a90850932127c2bc805d08ee088c0658c3b187a37fc48d88cd015a30c2111c5ff20521a5436588ab04461da481d44778e36017c2468bb502ca056c02e803508ee13dc0748519004e255c2ff82230d9511de38d805f091a2ed401a902909320e6c2bc805d00fe13b444e80cb08ee255a44ed0850bfe1a543658223111a1da444e890a9157269c5b8899e914b274c4cf489d93262c5c478489982160e4c6fd848721ce374c02348958cda19ac1c14891930e40642bd803512f5223664d88ef1e6e2482444c40722b903de09f80f6910b21e44c543619eb6113a014c02906c122060148dc290fb00a4654452580521492423c0291ff5203e014880e907b00a441e4839805235fa41ac02914b5208e0148d84904300a453948138052211a3f0c0290fc115960148564801700a40054803805237e2378c0290de11e7e014879e855700a415547ff805248f23f9c0290ffd1ef601490688f6b00a470f47b18052491a3d7c02915210f9601483e484b700a412d47ad80523dc2391c0290e451c7e014871e8dcb00a437247ab80523d423d4c0291155052e014814a8f4300a43f94777805237c23b8c0291af11d360148cb68e9300a440946eb80522712346c029179118e601487a0809f00a4027463180521ef223dc0290f5d11c601487b0806700a4019444580521eb2202c02913b50e0e01487a886db00a43d542ff8eee250217ac8350eb101360268758839f4cd44aa4193862a376418841198d4e32342818bd4818f11c449b40718cba12d456e402f8c3e0db200dc071018e006c38d803500320d6c06282df083e1cac0c989ab1b120e0c08782f505fe0f4c2028407000a046401486d10e5626ac3908c5f039a3d2c4c0843d039e2f244048445005e047c715444580522f243e08b2d011216c42718ca085ff00d417a839b0f16362439589ab08a2113c0b58183058a0014359877f0af216c417f410f8f1600d41ad83b914560ff40878c21089e060c1658009011e07121c1c72b135600d46c4841f08f60e0c2228119077228ac1fe80f5072215c4226816b0b6225c46f685308ae30a3c41c44458e5626ac01a8d8905be107c65084e300fe15c43ae8759071611122b8cdbd07720ff417c83910e321b5a1c1cd890e5626ac1c184e119410e0e1bc82f51b121cac4d58af1074e)))) (q (q (q (ReplayFast.packedGroup 6 0x1ed41c18405141620e43ea86c8950f0cf45eb8609056621a40908a87084a0ac43ab840517622d8a543c33d05660484304886917ae2a1c6b684e91bed04861d88120950f182419e886905662f5c5458145150e10aa434c67310d12a2e145860917ae18e4346880d070619d42608b62950f1d5c3aa873894ff10148784a7b8d1a0ebc1c140398cea00e43ad4a07831e0d241dc83f708a21e545e948a9812e1c7c47e4885918e24ac1968c3e90af0ca41ef8a5d105716b4213478f8f1e1e4e0c889988f1f07c44f6902c8e771c5c4b347118af6166a37ac2cb115118ae31887f0852b135c28991a1166e130c2eb82cb030e0a52313c26b13d6001230ac50f067e1cf453a84e10f6a1d5c61388390849146e1a284d5099e371c6294473930234cc4b34435859a498a1b7c44d0dea11421b4c1bf1a410d9e2ae847283231c4c0c843518aaa22520c8c03712cd056e1ef8912829b232c61f8918806f1c5401b40a18cae3c54381409d830a02dc07840378e5e137c01b835718f603e404e80a10006154440c8de315723bdc33b83830f9a0532050c09d09be072c00e80a10e5e1c4401b835701f241d402a86f70cbe03943c7861502b50276388809d12a9056e3228b8c813b1c4401b8357013a29fc07c409d806e137c0e5809d02b60644397411190561e4c28d836f0222186c1a84191806e0d5c001855109be03e46688b650cde35f4465415b806e056c26f8357013a072c00180f9086a0d9c30d888482b700dc26f809d0e2a072c00185510322241c0ad8948832300dc1ab80f909be072c001855118f6014a0adc03706ae391407c409d8396146c04e84d70f1e1c54753815b0b9e175c0c88e1d245204d40ac8ebe82b7146c04e878f0c561cec1b4871503960d5c2d38c1502b62ed442b8dfc86d3135c02f819114f63c04649435186a20fdc1b4831306220ef456190e7155e07aa088c35107ee0da4189831107760ef45618399052e2cd201bc7150222281c01a8003006e1c4431385a11315189e543862706ce04444ab8d0112892a1e0888903140e00d40bc80028c4f04444818627140e00d40018fb9006d189e4668111806e281c088861b19ce00d400187410ab21c441f941118222281c01a80030e821c5431347838f0628b21aec66f12a9044608880370ab2281c5438b1f151600d400184f906ba16843889076951700d400187410eb2197c7114a87940e2c7c01a80030e5e46a427c4a6f8efa3c645bd49e98f0627a41c24a07806e03e426f8c7b0ab2281c00e81cb1666000a503c72f1a1e00da2d9d20f1edd14ae1e58004841f14ac2d940378e2225fc26f820f1b1200dc4c2866f1bd61d62107c03501f2137c1074037930200dc4a9862b14de03e43928efb1dcd1e1e5ec878706a20e147ab8a470972329a4f3c107072526d6288884f90221baa3f3c1d72525183e34d8d3e8b831eb41c1452b8d1a476a274c4c100662032251c2970b8110560cd81ea8433103462840ab80ba10448cd40378e2202ac25182190e561c4c01b80f9006a362454b42198e2608643b28414843315e429580f8806f02ac01b901681571c4c0558579043203e420acc99041f072c53f40378e561d9464c84a3006e083c38a8daf019902ae20a8c990c1e02ac27486b71979160e3f386ea8157160c10780ab082a32643c1872b231e32ba307c0ab082a32643c1872b0b06083c17f860f0946198c3888b9d195d1cae5b789848b07160c27446c7825a2b0a2c1c7150156105464c8a870f06000c3a082ff06ba318c06640ab8af202ac20a8c990a5748842744415882a1c54066441585be1c4c01a81cb082a03e222cc6951975083e10788e4815702ac00e84591dd60bfa278c54f12a502ae05585791932160c274c20f1301128e107898288b3083c68b8984841f16042bd80f9006a000a0bfc40709d104ce4a48329123d035e04d80d681971cac2958bbf019614144d58717196225fa065c72b0a562efc2828c35135626d427e88e509461c5c4bf80cb0266260c0bf8459008e026c06b894109e218bc10789711bda093607289c682ff14144da872b1356239461a884f0499035e1b280d68267032c28284fd136a1cac4d588e5094630d4010852b177e04cc27b809b008e05fc4c0861f0902129424c8e4713cd05fe04884f68267032c28284fd136a1cac4d588e5094614ac5df8c3508b2011c04d817f00421b1c09980ea8d8f1b1c099c13313cf025c49646c793ea30ac7f680c306ca04f40b18ca5079105fe4f3809b02fe3c8436340cb8a0a239427e89b50e5626ac38b897f186a14ac5df80cb130603944278981140e275c4c24a07804218d403a8a071281213e54588e4819714144da8a8b01961cac61a89b5004226ac27e8a91049a213c23f4a918e5614140658deb10ce1a544c086b7204a326457d49e7805e2602065c4fd136a1cac4d58c35094601144f3820f0a562efc2828981005e032c4e0c0970105083e38b820f091a33aa107c02108fa324c107854089e328044c244a38e5630d425183650a0a25042a5872b0a562efc6f58a9a89471cac61a89b5004214144d584fd138213c4023845909462a2c24044f1952213f44da872b135630d42958bbf0a0a260416380210e42187c530822908fa245c0e684f105ae0c8c07780a7060d2a463958c35136a008427e89ab1382389c278850508fa) (ReplayFast.packedGroup 6 0x2cec4b94b71824e0b7c2f0825d248a1fca5a2c39b1d8a1d6c26a865f20bd22164428950962f19dc2024885800625ec3fd803112f20bec00d837b06f2135c3ca888513a31bf430b8974910b000c4bd82fb0036231c284803112f20b3447182cb0ee60b7c20f865f0eb21d6c2a58127110a011c6098689092225dc4b987f31137069c75d488589ae2d1453447fb806225e4001897b076e0b343aac8e30c0e2dd21dbc601006225e45d48950806322143aa897d000625ec58b89d1122a3bc479782df083e16a45c7868d0ff6202444d8759178e049c1db80311df1226e001897b0eaa25f479789d1122a3bc45c7868d0cde19d433989730706226c060923293a32214573892a910b000c4bd875512fa3cbc39089d10eda16343aa897d000625ec3908884962f1b44001897b0e321f3a4e8c00312f61c841f688858e3606ac4b0485f8f1a217c85d88730d8200123aacb750eaa25dc72589748eab000c500897a86f7000c442897a85a325441bd875507360ee41684755800625ec38d896101820d14471837b09c601fc17c8719185e068c4b986d70c0e1fb42ef89770cbe19bc32b86ab12f10dee001897b0e36258406087210a9636243aa8309140e0f144be8b7d12550b5623d87d680972c5458b8b15000625ec025891506520cb416a404b962a03040258b7483570fac34686f08183000c280897a809706ac5b88dbd1256012c58a800312f60dec1a089d112f21e540608b9b12f92a2654489749737238c0258b150636000c4bd872114b22e3622e895094b31a5452c49d191c6176c16f800312f61b4459785610ac62bc44ba8f8f100610044e88b7b805e25421bdc1ab16e236f449584df00962c54001897b0e42231c5bd830912fa0dec5bec97907d61bc4549868c86f7107c3ca837a96f7231c0d58b7b162906ae0258b15000625ec49f833d067e238c4638719035625ca5b8cb1516e22dd638c897296e32c540258b75000625ec5b888c7067e0cb449f891505ba25d25b8cb1500962dd45b88b1500962dd45be893f035706ac4bc882d12a12df658a804b16ea2dee00c895096eb000c4bd88e306820cf419588c7127e281c48a4b71922a2544001897b06520cb449f8019118d012e4b8800316e225844bd850b00952dc638d8b15962a23f2262c51901ae1314313802104d64c72313c5190c5e189a262c18309892c5618d800312f60ccc49f833711c60c8c48a809712560fdc58a4b6f812e24aa5a1c2cd079d2cee3118950966b0f743754b33966e1e7258fc1230fe52c5e38d8960962b2e7c4ba4af58d8e0e42361cb370d8625d2577c003019625ea459c97311371c5c4b0488992a2135c14e8974910f135c4a8484b8db225843d4c7170f9d0ba6001897b05d22ba471282d712ee25e448a85e30c2b000c4bd860711c60c5c4ba41b1800625ec4bc87730eb6097c23d87c70706197c39081b10bb610c41ce89750d4a254430b84d70dfa1e243ca897d0c2a24fa0d8c25f08e21f740d847739096310a3aacc6d1a223cba16ac8c705aa24fa35ec0031d2e25ea0d5c00312f6140426f81ab150e13820d5c00312f619bc3018eeb125614043b9875f11c606ac1c186bd07360eb447e83470eaa138c44385de8eab0eb447e800312f61c843aa846712fa281453a868c8d7b238c775892b09be1d8c5e3875b1136119c35e88fc83573bac495924912fa177c23381ab11f91d0e001897b0a021dcc337875f03e21ea492483af12fa1d0c20347a98652180c39084710f521f7443280ae8ee7158c7358e9a8e8700d45f1897712a200bc20885991fa9119e3b2840d068e2e7c2034433806a1d9404b8abd11fa1c641824121873e1d0c001897b0c120acc19e875d150e137c578886902421d22203c99b006a25d2182c973006a264a057c721015e0c140a98b10873b139451f808886d71eec01542098e2e25bc46a890b010a03e474e89a682270d9404680e881d71c6438b86111b2a22cc208840707a603ac0898357041207347d54209a00208242338b791242244c47988bd121e24341ce8e78822708240898acb0e523eac0e684668227082438b900116f200d47d581cd225a470c23381131b3a22f2075c6111b2a22cc0ac81630ee60dac01a802101d61c5c577841118e200d46c488890eb903ae38b861125b6147421980eb027215d2577c6b71b2906de0db86131e212b963528700959b1cdc41a41ed8e6e07b2565c713006e244a55cc73d172216bc3ac875d1a9612543d549c58d12373243bc6ad0b111a6690d8698907f238c01a88f08e171c2c3a8c55308091c2e4b08561080906be3ab8acd035e19bc4b9800312f62a1c471871911fa20fc772870a835f25842b185610cea11143ed866f000625ec54381ae8d7b238c6c480971256000c4bd8c6d1e5e212c43b87510d7a1f3a3a8c75118da3cbc6c4887711c617744b986bd959a4c0435e89c4828b10940a2842a801b003443bc6b71599212e7978c6d0f121a9c00648158006214c4bd45b5800625ec74f896080f7133c26a879524fa3b145128159031a225c03d458f98261aac6e6884b008d0d461a8868d04f2125c33685510ac611ec3eb803710ee205433185b50eae1cfc5eb8d890a96208c44d858f0f122cdc5888a91084e09fc2154a9182d648d4062886c86a30d442b1889486a30d444b04a8b871e1a943b048398e7a)) (q (ReplayFast.packedGroup 6 0x1af4271897300fe1c6443842718a3a00c449f8743004225cc314847e82433e3c47e404f8e7a000c4bd8765006224fc4bc85790e4235a45818a050eda29d43b4892b12ee09c4027868d12ea1f5c0908101174608f4018893f12f216a413b85a7096a467c5ca865503be180432f873911c509de0258031127e16a460a8f1907360bcc1e8875b0eba23f408a8371041b15940bd40d985b60e7c5c08c910702073406c4197990a057e36383988243059c0af80610b4e065c4bc815f0202103c495812111c6083410dc6bd12e508369808974824300c449f89790b5204820cbc15f032e1dd4444419782be01842a6415f87a615e4001897b0e422cdc4be8f2f0ed9040608086c312f90406001897b0d2a15e4567403192ea0b4439e820d052a000c4bd803111fa04040cb89790cc625dc34a866f12e6086c13b86730cea1c5c4b08819184e10144ba8695000625ec39086b902be10be1a78db282bf24541f7815e852b00c447e819712f219bc4b988c70e2e16d213bc3b70d7225d210dc00312f61c84681420d832e25e40808695006223f42d4873d0eb23aac3ad83b50871065e0808795032e1b9c13b854b043608342ea421b8202086c4be86b5166d086e080819704ee152c3b9800312f6086c21742778ee63a940cb421b820208360c387fa832f08342a5895109ae1e5401888fd012e24ac13b821b052a15cc4be82cb16ca1c1c311819701c909de3b9800312f6254426b81010d2a48b428e8aa10af22bec4be421b92c2000c4bd8b1d118d08364a884d70f2a1dcc0808695000625ec39089750d5a1ac44be8187229617520f1c2d70b39040608089790436078c4bb867d0419078e0f1820d92ea04044bc821b0f2a183444386fc83c7078c08089790f2a083410d8689031a114c37982c50c7e00c447e8097125625d41c88c0d17fa17e210dc97312a2086c08089790f2a00c447e84d708ba238c0d48ce513a1086e0808979000625ec3038276841b04044bc8887020225e401888fd041a197c10d89730d120ef402a892a843704044bc821b04ef2e34471421b800625ec0188e4111f9083608089790f2a00c447e86fd0e06180416688e316762c8c4b94101806223f4106897d1e5e086c755810084370ed43ad88190cde22ca106cc7504190406106800312f6086c0f1803111fa1cf4454892b18a209dc32f86550cae10ec257875d07360e4c036c243047a01b40028485020112be33984050e7a000c4bd803111fa16a4390854b0e92137c37588110af216d44638bfb12a110ee121823d000625ec09f8817000a2454242810123fd09de39e800312f61b4401888fd083e16a43ad875908721a6c4ba82770ac2124c4b084af122a205c31887f108760ad43d486e08877000c21d897a895f000c4bd82dd11c610ee38b86091cc225ca13bc39b0e7a000c4bd86d1006223f42d484770706137c3468817122a0b741c88571078e09da21cc73d000625ec3908afb184e10e42028771101638e46b84439800625ec36885610926212a106c00312f61b4401888fd0e4225dc6368663041a2f7c7558be3152e3b0c58183b50c860a0c3b8856112c225442a58513087108360f1820d12f910e64bb800312f6086c368803111fa16a43908bdf152e2c0c2bc85d1031e09dc26f8847154a0dea13bc5b5118d086e368800312f600c447e841f0e4212f410d897d1e5e3aac13b897717be198c5f18a97154a1b743a783b512e604a43f787170e1509de13b8439052712944df4277800625ec018821b12fa078c454892b12ea09dc797875b07360a4c4fc800504862b7221cc04710ce12bc24542778cbe003c32a8657095e126411e80051eb627e4023421b83c608363c6877a83c700c458a81e3087209dc797897d041a086c4bc4439800625ec13b897d1e5e00c447e87210f2a25e4454892b07ee3abc48a421b800625ec1e9803111fa1c84454892b0eda0fdc2bc89152532311c0c785d50872175c28a8e1c841b000c4bd827712fa3cbc10683d3006223f4390905f0cbe1d642a5821b0eda0fdc2bc89150baa4a640c78c4683c70f4c1498dc7122a078c4ba43b787f228720f1c03111fa0b5c001897b0e42078a149c4cb12a108361068293006223f44a884cb000a0fec5b7420d852610ec1e983b7041a21cc4be420d92f2000c4bd87211d8625dc62089750bfe08342fa443985ae000c4bd87211de21db42bc85d50ae62584755881902a20daa1dbc3b705262cdc4be857907a6000c4bd87210ee61db21dbc2cb087210ec2eb85d509fa152c2b984e112c10b4642f897c806300c44be827790be25d2018c03112f21e54001897b0e4209dc48a851b05a20b3444287050c3225d2168c277122a1c6c4b080c105a2231c471800312f6012c1db803112f21dcc16f841f0e3225cc57c92330f7606c40fd8ebb06d61ebc93b8834836306c431685dc876f000c4bd8755006225e41668a89076d1bbe001897b0c0e0dee38b897284ef00c44bc8795000625ec3b9837b0d2a272c49587210ed215e413b87fb0eb2061c3778b0494b30b341ac844e910b0d6452c4277800625ec01889790ee60dec34a87210ed215e44e5879505be107c4a884d70ff6061c2ea85d70a96144c3ae827712c11fee358897486f700c44bc8885110e1fec01889790ee62d143e8837b06f21e5420f870520be197c3ac8bc716e2) (ReplayFast.packedGroup 6 0x2c6090897d12ea09c447e800d012e24ac0328979020225c4058897718da198c38b8730816325d4080812104e223f4058897d012e24ac043816702c2017487386b71fa10ac61b68768820309c447e8101012e24ac4b98975024225f40328a3512f1048600687650b3d0406001800d12ea09c447e897b0f9e025c49580650b3d02c6001800d12ea25ec13888fd0b3e27745a5841d010e025c495806507fa25e408087cf01622dec1b8410192ea3f448cf812117fa25dc1cd8be28163000c4bd897500ca25e4471860907fa021c13888fd12e602c482681e902010a561e98ab08513195461b870084e3003438d81b19b1206c44b042578cda0e943ad421b868a0c42027c04f12e904865e790e702c201c60968008809f013c35b81211faa01c40cf88428243013c1e98087122a000c4bd87210e3623f402582d70d41013e006800312f61c844be804f07a63cbc69c404f92fa013c48a800312f600344b8863f0e421cf4090892b18a22f3c5fb86950d4a0e6c3b58979178e1d741f786730cea13fa027c97d17260794188821b12563144122804e843700344b8809711fa3e3c1a2834911c624fc19d88c6835f0034577412185b60fa4025800312f600344b88ac50b0a167441087ae8157058405540b1800625ec4b98c510862390447181d90bee187c4a84087801a02c46c481211256021c0328979035e23f42068ab111c6000c4bd80c186f606a471240b1800625ec090892b081a021c55888e300ca25e430481af11fa0034060857912e2166c54b816b12ee254435b80b1118e35f44b0871722de25ca058cab1069e2f4c2178d95073612d45ff8762810f03042bc800312f60034065872116820bec0608579000625ec00680cb127e086c47e8087075a0484495840d00960c640ef88e30e2e25cc0d482e8810f000c006897b12e225846c480871c6e1eec58888330f664b2c058825f0f920e0a10dc93f024224ac206800312f60034060857912e21c6c4b08d8916222c940539361118d0486006851f11fa04840d7c003018215e44bd8403144e029c38d8b1112c1030600680c1125625c428f88fd0242100c38d8fd51f2225844bb8e8912f10486006893f145e047638d8d888203210c4bb40c1801a000c39a840d070a3dd436086ad000a0304369831902ba290c220879c81833dd439a86c1000a10347ea81e50bdd013e7f78f988063177c12b84e8801b0034001897b02421404018893f0182137c2d4872100960474158804f122a086c47e8adb0f7616d47d782d52469013e02780c1001a012c018893f000625ec09082b10e4225f47978a75140a0402027c1af018200340258031127e000c4bd81210a020ac408e84df009e16a4138892b1eea317409f821b11fa1eec2da8a7f1f5d086e06086bd16e906be001897b024200c449f80c1001a1b4426f872112ee3b0c54b913f17c625f454388fd1a36119c471400d8182086c00680c10da2000c0188799127e0f4c02789751faa25dc89f861c801b0484018893f01820f4c26f804f001a0ec41d78421051206bc2b0870b10160a5434a877f0f6a25f214ac0c10b5235c2144c1210363000c58d897a801b0484001897b163603040908be312ee00c449f84df035e1d6c29c800d1e5d030609084df006224fc4bc8289122a012c3b980c112fa1e242fe8119125625dc1cf875b145e06c421383d706a106c64bc8773006224fc0018289122a048445184df018225f42fe892b12f628bc3c4811912ee012c1cf875b0cda1c2c3ea854b009e16a45488b11028e0d42060c0c112ee25e43b98031000625ec090893f0e4229d441183af1b050306060897312f225d43528cba818325e43b9803100060a2448a897b024224fc39081b112fa492453a882312ea25dc18b80c0836300c44bc8289122a176c027893f0f1217f40d8892b01ca3baa0d8c5030ef90306001897b11c6181c4a880c1006225e402581210ebe1dcc49f88a3052a10cc4be89f1249204040d881fa852b000c090897b0a0200c449f83ad0bb625e43b98003051224544bd81210eb6039430a885309ca0b942f14289806224fc4bc829507be000c4bd83290242137c2d487210ee6228c61383d5075e2e3c3dd810110720a2470a43d5884e2f1c212875d1d9a1c2c6f2429592a225f43c4800312f600c449f8329009e135c14a839f145e0f54213854b08450306060812086d30b5c40a412192a204844ba42d18c520da2090c961006224fc38b82d102421dcc21c8317086212ba283c3530a0d12be4e38276887304844b086170e2e238c3778cdf06e3277c4b9412185a2258438b8973000625ec4bc87cf024200c449f89790e2e25cc39e89c904ed0486001897b006224fc027872112fa09c4337892b1eea103434a86b7161225dc63688e308ca0482168c9610e2e25cc168861706e10b464b082d10e2e0dc44b942d192c2013c26b82d112fa1e2435686fd098609bc382443389ae1e242e543718d7a25e2168c031127e2454001897b0a4a09da080c00312f6228c1b5404f92a2013c0808c7312e90a562fe892a81b30f5406c42778e3623f2027c04f12e909c60188433127d013e027897d04e22cdc0808d5884e325444bc86bd12e61c5c0278915000625ec3908979006224fc194897d02021b94495857912c214047148b11118e029c28e8a3d0b7e170c13888e3150e))) (q (q (ReplayFast.packedGroup 6 0x495465a8047000a3a1c63e40938e7a012a003c007006a315409b810b0d56043429b929d0e7a2f3c1398093035e0f9c949413b8e7a0c1209bc03518aa04dc1cb823d13f6434c4f28f470a961cf46eb804a826f0d4401a8c550e7a0f041ce803518aa0d4439e83c100960e6c485813704ce0dc409d82f716e60d5a09bc03518aa0d4439e83c1176a0bac4fb930f026e2abc8da8004826f4c3c4fb80350e7a242c4a6870905ee0eac02381371832029c0b2800504860e641e98ada875708f413a865685d700d439e890b18aa0d441e083ab00960e6c38681710a6e0bac11e8dfb00fe19641e98c190912029c7f78005155e4a6417b43c1806a024a1d5c0350e7a012c1d5809322690eae01a835118aa0ee41cece3f0782121c13389f314a50dc650b90e709122ca21abc03518aa439c8388a390a850d4600e803518aa1c341a884870912194c3268399072e41841e983b715520e6c71f80050816084c1ab8c1900fe1cf4175c03505d6242a1abc035003a084c38687090e7a0bdc48589e317150d462a4801d006a31541a886950e1215e425c8c9714a6152c8698f4710c6032c0598c1900fe1cf4271896e86a308f41cb82750cb504d6010862f06a600d426b851d166e02742eb85cf090204d425386270ae909de3568732846314646af4087880629ba01bc66f1315007601b8087003a1c54389809711f5072e01a8002833b20f45b34191833a1be207cc5830461021e0c88713006e09dc4b481cb000631dc043835712c638c45e5896a810f021c5658351127a03e41ef87270396308c78d43518396021c5658729129e0d447538d01194240345fa84fa86a302ec38a88fb11c209dc4b4896b1b5e349a13bc71303960d4413b869506ae03e458c800284ef021c389803712ce0dc4122824304ed0dc601b871312ce195c32e8b53139d0d4638981cb006e0d444b3839d01f2193c0438acb0e4e000c3a092f70e2600dc4b3835106e20e7635b8bd886e31c4c01b8967010e0d4405d837100ba07a40e5800301f2253c30d85f706f71a5458c4371806e1c4c4a7861b17ca090c00789cf1a150d4601b8713127a072c00187411b121c5454d88fa84ef3adc2fa4271897212cc2e841b19eb60e420d7cc5d1da5021e389808682e304ec1e84111833e057c5fe40e7a5ee41ca045cbf90eb623fc1d68940810f072c01b8087127a022c0e58037010e24f43c380f91846000c3a080b19b1214ba043c087006e349c0e580030e821cbc4e4896b016203e401b81cb00061d044e4896b0222039c4a741119b123912058c40d0f0627a2045c111129d021e01b88af12cd013e00e8936809703e44d3400d815e1baa001c00d036209dc0438f2f18da32ac001897b0096013c49f81af075a1c840b88271011610ac7d7827f149a1a32045c00d12e202c42ae855f06a211143e28559010e013c49f83ad00961c3404582ea86a300340588d89009621041bd4271801a25c4058855d0abe1564043804f127e0eb4025870d05d62e2c3e0838315be022e0bb808a82e300344b880b10aba157c001897b0096021c027893f075a2e2c7978c430e1a1c842bc85ad1eea10ac7d78adf122a2ee41ee802a816302c40438f2f195631b2058c04f127e0eb4043804b000625ec0068971035e1c341758f2f18861c8405883d3081a3ebc1d5842517e624540b88bb909c21a3466040b1810e31b4027893f000600344b8804b035e20cc1d68b8b04be1c341758f2f0fd21dec2bc879d0b5e1b4424a8d72810f013c49f827111fa2a6c001897b009e24fc13888fd066602c44b98087001a25c4390855f0aba096c924835086d30f840154367875a0ccc3908a9b0eb6157c2ae866d04b60d4620287cb06770f8437540b184e202c447e42e59722356c1c1403f807e4a520b0c3d90e4220ac6b44101888a1f141ce4087810e00340d8408784ee25f44ba808706d22452060c6b7001e195c1228fd081631c5c006804f127e362454d404f801a25c4001897b12ea02c4027897718da03044be84e712f2198c39887170f9e0dc2060c04f18da000c006897b0e421d94172800d12e2000c4bd81af04e223f40278c6d181625dc1b38807006620343b280c1080a1c843758585246d013e001897b0e4200344b88975016218fc13888fd012e24ac090897d1e5e03040808c0b009e2f1c1d98471104a0ba4172816085d316144ea876882c325d4058827111fa003404b892b024204044b88f2f181625f40278bc7076600aa027c00d02c2362413888fd12ea02c404b892b02423cbc0278de306f5013e13888fd001a25d4058809712560484797897d018225e4352865f0caa05846c4804f0cae10ec4b8810118161014375827111fa000c006897b12ea02c404b892b02423cbc4be872105cb326440842d5835207ea0b0c10112ea02c413888fd000600344bd804b035e025c4958121018225e435289711e5e302c4be87210e6e1d643ae865f04c20e6c32a8657080a0914375806d1f4a078c48a410192ea02c413888fd001a06bc04b892b02423cbc4b8855d0eb2125464c85ae8183003464c827111fa000c006897b12ea06bc797897112fa025c495872102022fdc39b89151b120b7406088e28203000c006897b0e423cbc0d7897d102209c447e8eab12e2302c0808d6b080a15742d7412187fa3f52080c00312f61c844be8f2f109d) (ReplayFast.packedGroup 6 0x1be04580ab00de00d406d80028223153c47f410782ea16c206dc0011302153c54d9258816326042a792608117022c3538c72811702ac04586a7016221fc036800f000200d400185f50c32210c0f48a43073613c43ae40b1815601bc20f80350006041c38d8d8901b602c2083c41f006a000c8ae8a1f125a147c47f40f59dd62fe449640d997f22602045c0ab0cbe01bc20f8035000600043ac811d011501be00e806f129603844cc406f81b201bc05580d901c2260406c80e1126200d4001857b00021c8401a80030a9e14c450f837f0e1d03863c580ab0d4e139c4358f6d0839036601a80ab12822fac000803500060bfc29740ab8d4e02ac3c482ef01c217f4516801d0f122f5400090011332246c4a2893106520362070c5fd003a1a9c3c482ef0156092c070891b12620b6c00085b881c32d840b3918481bf00746da8921032a252a06dc57b231102c600080350162000a05fc01d12b902ae3c4811880e300740838035081a01c409680df0222014407a8c4d000202ac44180bf204d02ae0558051020e00d42068071025a037c06d822d022203d4626800101260384369835300022fb44dd40e18d2a04da05fc0350006220c09d87590a9e02fa055c01d020e00d409680f50006267c4d180e1015604ee59b85ec81c300740704107806a1034038812d01be044408386d2825b01c4206803500c2065c14b86d3020e00d4038840d00c2065c11f920f003a014438e815d006a01c42068061032e0a6c7ba89dd0b7a16ec14b878d027613dc36989bb06ee2ed4231812d0c3e2f9a09dd1550f0904b600e805102ba00d4038840d00c2065c14d8f7513ba1e3407a8c4d000226bc83f410786920bcc4dd40f5803a01c407a85fd081a00d408380df01b608b409686b3000a02dc61a8266825b007403880f50bfa029c7ba8579207e05c44cc41078bfa1ad417540f58bfa103401a86ad1eea05944ee841d01be04448cf407180a2103401a800300020c640388b9303ce466c07a81070bfa1ab413e8f750af204ec38d80b8820f01c4206831903ce2e4c8cd812d1eea1b04083412d803a0144038840d0632079c0ef8c4d172600d40018fbd166e2d2c0498ae7204e2fe405f4071881a0c640288035000604b40cf8070825b057c028840d063200040f58ab7025a3134049869521060e6c3238dee82bf0074028840d06320a7c7ba89dd0bfa31344d785dd1315057602e8061081a00d459e8f410536065a09bc64311d62634720890481bf466c06f8af4825b2adc2fe840d06260d1c02880350006000405cc0e5011502ae00e8001133e2f2c4c3407180e20e6437d85fd063a2602028c0ab1bde10340288319052e2ff418980350e2e1c6405c85fd02be077c1a98c4e81731c6438b80ab1bde1034028831917fa0a5c1248191181a000405c9165156e057205cc7170156290c07a840d00a20c646f78297006a000c00080b9000a1b047ba8579166e04da05cc40d00a20c640558bfd13cd02ae2068051063202ac0cf8297071a466a055c40d00a20c4c18c80b9025a06bc5c981df03ce09c417b80050e3202ac9a38441070906be09680b9081a0e64028831306321bec2f38719268e2adc2208f6f05ee2b62096c0b900a204b40d78271881a0c4c18c85f303ce2cf42208092835f007402880b9081a04b4765839907360c4c18c80350df601c40f58061053e17ac7a0848f1eea11043ce85bb0b7e12b438b8e3f035d04b605c840d073204b41cd8051062600041388347156e0f441a882d115c50d4601a875d10de2f8c6a94271817210341cc839b00a20c4c18c82f706a21bec7a08441006a1c6438b81af84e206ba1a8c40d00a20c6417b83991726079c083c10700090bde206803500be018403881eb0d822e547ba40b98736000405c42eb93ba3dd205cc5fd0e2e02e20afc41303d502e601a8d890eb90146206803500a2057c1c84051803a00d420680b901be0a6c59e829705d60e4c5c486d31eea15e4053805126020d4c81f871705ed0146907805084e300043ae827110dd014600e80a706ee014438d903f05ef430c27d42eb8172451a138cd2b150e34520d7c01d133e03864d1918b17c5037e8cd824900822b0a05cc40d006a036c11f80b881b73fbc03840b98e3208b406f8b370bda3dd411c8035081a044436981af016e036c07080b9000906be11680df0bfa2cdc2f68f75035e007401a840d02221b4c7d58376835f26c405e415d806a05746a98947153624120aec035000605742a8896682bb433c3ae8a97075a252206fc01d081a00d408886d3035e3dd41c2815d01be099e81f826682bb00743568f7b0f3a0574519426780021a5405380350006383c325898281bf007427e8c351356415c1a780df1abe1ba43ce41af803a00d420681110da6029c000857902ca2d2c05e8b01069e0d2481f8171192a252c54d890882e3032c27d413b806a000c00081379b1214c2038c39100e20e6205cc27102e202e40048a42800331dc0008741000501b632b806d0ca9024e00e877b16661e0201ec01d007a2ccc7ea40078c72209a000c03518aa04dc085810d048a000432e8ba310fe3b5424483b71652106a000c03518aa04dc0868245000214f4003865a8003007401a8c55026e042c35586330a5a043439e8001027637fc0499131000a31f40d18e248003042c0828df30002)) (q (ReplayFast.packedGroup 6 0x67c1a88eae8d8b1c641ee46a7831a174a083c793020e012c3628119082603ea083c1af020e1a9a06ec4af0a86127406e46a78eca1a9a373ce2102391b3601080be8227062408942d98d6232ea141c22d1d0503e614180f8820f041c02582d904961b1408c82670dba04b476c86e6820f041c16c82670496047423382ef0d991b9e38c82408d9b072c0bb854f0b61041e083866b8dba04b2083c4df0276041a286c49709c1041e23382d904961c3413381af0cda19ac083847b0f8e14341d68c008a1b156408380c50112138a16cc6c50a1a013c16c8f4e8a1b1b1436686dd025a1434133834f07ee1b9c0e5875300951b9e36e812d0dcb04ec77646dd8d8a1c5c08c46cd833e0b5c7a746cb8afa2ae2286c6c502321c64362811904ce14342ac86ca8a1b090408e86c50232099c28686cb8e2e04b2363c60d0f251b162ed83dc8d87002404746bf872e4a140c846bd88ce1db2035c05d032201aa35ac10b07251ace19a811c8d4f0ddc350c7450e1d198e2a0902300050dfe120837f05e6162413846598d5a1e4a29dc78917a9137629d895a8377365405f40158c7a00540dd86ad0bea183407240fb835e198c0cb40158c7a1adc6ac865f01f61adc01a8659002a137459e40158d6e03ec01a801509bb05741ea84dd1491196635b80350396217c59b8001007a3dd41e985ff0e36077c38c80830c961934666896a8c9b19bc4a188a50231192e1cf875712922cbc4a1463d920618d447f863d120e17f447a87890d5a0e8447b88f90c2e135c13b8705042623cc1528c908c7b1b4432589010c9a23e448186130742072c075863d219e193e75e803c8c9b1934481864b12021b440e58001167e1c5c5d688fb1faa15e4297464d8c96240412088d70c120e8448188f711f218445f08b088c9719bc4eb82408c6b16a431a46478e42224a31ec55108f114be2a8852e8c7315443ac46379782001231ac63503950e860e583a10c6b23fc06681c88c67027c187848e8743217c48143258742067c1928270892b1b6c24a86de8c630d1c721462d8496032c284882d1181189e390876c8bf3062c2b585d08573090c642412982520ae2014c74100510a461a28290820f157c08345758c1a17e2069c58101a5151e6388d3c83c300040f0412b800204aa036c87f00d9010602093388a5b14b42ba40098a5a0022245c52d0915000e2a380028a83150400145438a86000a311d11b00050436086800280fb01f4001456d8ada000a2b7c56f000514fe29f800281ff03fc0014105820a000a085c10b000516562ca80028b231644001456b8ad6000a2b4c5690005159e2b380028913122400144838906000a243c4870005188600089c88c3b0004605461b80021d7230ac001165d183e0008a9a82871d040a144658e7e11920cec73f03390d9e39f836683c70c8c0f145f98cfa2a2a2f9c747136917b61f7860e888322ac08c42c38a320b0a033c44100cd17ae3a2880e8bcf1c9454945e38e821d621a5c3510695175e1a891c28b9749ec3ff45c3873242aa12bc73f04ad09ae28c826a8b7f1e5468e45bd86f230e22ddc6171c1516e63a086c48b6b0d3c5c345ad8a1e1b322d3d2b7023108561cc8b9880d7085403545118e8e14421ffc78d10510c9e1938de682af2b5c0ab40a38c52028a03ac61f00e909ee1ff8f0a81d709ec075442f9b8e10ba06bc51901ad167e30b86348b37187c62b45858e4e223a2c1c78b0d7d15961a2921e8ab71abc590454d8a6e2eea13dc61f04f5152628988548a8b18a496e453d86b218da15ec045057914e63658118826704cc0cb453190b21e4a143c287033d040e081804a8a5335840cf45279476065a291c8510259147e941824080ef01dc125450396ae1e4a27fd0a3017d13d6877811889e3482c09644efa402013a273d09700951396640804a816b02d413842d38042147404e82d286671ac42c442d383be00842724229993a084c18d84b306660ce4460894505a624ec010861f04510b4e1098c9d09660ccc4a2858905a61ac225ac545000512ce64e8213063623dc19f88bb096a12cc47c802116ae139630f8f6904524ca42ad44b5993a084c0ef8b5689672d5c1098333067e22ec05b8c9d06363da2257c54900050b4e64e821306360ccc19c88c1016e3da44a2422983be298411482d3173d04d631789eb0f1204d2253c00123961d62111c91b065a233200ec01d0445084e00e8212891f00744464469803a13d2233c01d1121118e00e8a56887700745894439803a37fa063c01d018d10c600e886c885700744314423803a11a2210c01d14a106ce00e81b287cf007427743dd803a4cda1ebc01d17550f5600e8d0480e7007403943d1803a33fa1e0c01d236d0eae00e918a873b00745db4399803a414a1bfc01d0c410dde00e908486eb007483d4371803a430a1abc01d20910d4600e9000863b007481f42f7803a227a179c01d1b310bbe00e8c3485d7007429142d1803a0dd214bc01d06ed09f600e879884e300744774267803a261a125c01d129508fe00e8526835f00744cf419f803a24820cbc01d1345065600e879682e300743cd415f803a1c720aec01d0f3904ee00e89aa826f0074294412d803a25b208ec01d11a5046600e89908157007431e408b803a26ba037c7cb10221a3201ac0ab011601bc01a8003003a26ac06dceed12cd) (ReplayFast.packedGroup 6 0x3c6a15dc23100ba0904190811d0146197c247821306360aec0ca82bf030606240028c79058200043ad837507360edc22742bf84620aec0ca8001032e2e5c273805d0482028c109831b098e114435e83e9009e0ef463c82bf0039131e32f8055876e015402742bb800201741208321023a028c32f848f04260c6c0c782bb000a0b0404b875b009e0e6c1fc844c857708c4273865f0576129e1cd8bc68577084c02e80a3048208c427381970576129c63c801d19ba013c69786b4894f084c12080a30462139c15d865f01fb01741208321023a084c0c7809716ca013c2a580fd0d6a22b477b84f087a303fc2a142bb876e0a8a118c21301460f44247831b04620b34343878b057508c610980a307a201741208321023a197c247831b0462099c5fc81ca894b00043ac4231831e1e3422a854d0582001459b92db0baa129426d40a38462028a163c2c704ea498a118c05d0c7a0c8c05f805d0c7a0c8c3c986c11b29028e02e848f09ce129c05182410642047405f80210c5208c4278865f0b6d028e27f80a3013e129c273865f0426123c06b85b709e1028e02e8323013e123c10989030c2613fc010854501462f0402344a78636084c247805d0b120c8c47f809f031e129c00e8c7909fe008431484cb0a3a30ac6498be8894f01742c48323042623fc04f84e7094e1cb45cb863f261a3bcc33580470d1e131c5fd84fe8cd7027c24782130a8a13fa2c4c267042601741208321023a063c02f848f06361b34728851d017d129e02e848f04260c6c16686250d121a1c25385890cd6090413383210b7e0472335c48f04260b3402e831b013e0c8c2df88fe8b132e5c2738001091e084c166805d0b12027c19182130312139c02e831b148229941e988f51eb611322c4c00106360904190811d0312162431bc3d307d211347ad804e8b1316a435e44a78c7a1e2c1918a77017d017602e84fe853f19cc2024207896e05fe24485910a8103c62be854f03d9038e07882070ba501760cf809f00ba084c14f818301c61cb448b817f09ce123c57b858900390a7e48d819f013e123c30f80e300ba008418d829f0a322a8c728429f82fe067c04f805d091e032c48b84e7063613c45d380a71c590706244865481c7067c04f805d091e0a7c38b88f30636084c071865f094d038e38b8545038218bc55a8021059a08ac0cd8701099a134c8e58075008e4acc0c4844d077a038a14fc213091e067c04f81c1063618bc01082cd0c6e20020e0cab50c5e0b3414f81c10d5e01d231bc0210c5e4d142668075123511fe31782cd00c2133470381c082ff067c04f848f04260c6c23f82cd0c5e2ad43c5817f14ee2a545e288970576392223fc19f013e017448b81cb0a9e0004109847f0312060c396848f00420c6c59784f50a8a18a4051804712360f2c31b447f8396067c02e891708fe1cb4000854f0cd61c5c59784f48cd7245c0e5854f00fe067c42484f088ff017448b819f091e0c6c5b58069814e191a02ec05d091e26a448d405d891e084c28e819f08fe132c18d818f00ba001448d81d900d10176010805c88ff027c23f848e80bb0174728447f8a3a008448d861f08fd196604f882d091d1626017891a89730414001442b8e422c0c5639016866f0b7c19b80b4879306bc0cb82bf88ce2c0a0eac629004208c2083c3b7072503ee08380fa832304342a141078f26197c08386dd008a0f7430681d507920afc02e819100be176c7a78c8505450f2635885891e1a00142678b6d0e0107561ee82d907ba32ec356804b0cbe0f7430685f100be309438c824103aa0a8e04b804e83ab0f7438b812d057e075460a82a30a810afe1ee860d008a1b7438b812d0e320f24038804b05b201742058aff2336042c151c551054508d600286b11ab107560ea83dd0f261abc65d41d583aa1b740838793046a2cdc35683dd03ce29b211ac1070dba011412581d50af208d42a5804b054719ac0d742358a96072c25b804b06ee08d20eac1070546012c36e81d50cb212e2151c3dd0bb6152c022824b1c8a3d3a11ac765145e013c1eb8dfb0216001411a82bf08561a543c981e7054519ae2c3874a89731e243bf44b78ad215ac0234045808a1e4c08384cf0f2a197c35786fd0c1a0f72022c0450cd510fe0c386b0808b1b740838ad7008a1b14120404586ee1b7421f804f096e0474022854b1af912de2178792887f35d40d7429b8dce04b2022c1070f2a1b7432f83f707ba1b1c21f86b51f4a0e440828045008e0b2c11a8605000a12e425b8540808b0fdc21f83911f4a1e5402284d505361c2a363c65f0dba0f7408386c7087f01c43ca843f1dca1894166827b1c6510fe7ad84d5087e442c3c9443f9eb613540388795087e17540c384430e1110fe7ad83f70f2a1b3c21f8a47188a05943068a188d9f1354525870322e21834367429b858a0a6c38146c7820e1b7432f83dd07ee3e941c886c705960b14385c24917fa4722363c3f70f2a114c0c6818700120fdc3ca8453030e1c2438586c70dfd1c2e0308a9505360c648a383948e131e5430280050d5e1e4a37dc7950b2a061c21846f9899e16442ea46dd835e1b740e5804b0e8a2e5c0cf86c51d5e0902131c263057e2a62379d1c700091ba61f7868c8dbb1ba436e81af0096161c09685510e951ba607d86e90bfa041a377c32102391ba6362824118e2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x171663885c48c5348a42a14627821616542a145998652248a274ce6d09d1125624a85988c272ce402745d3903e1a8a2e4c105008d162635c85af0b11171e55780048b5f1654002459989d21b7a2c4c6bb0d721526002810b0a8515164c58d550bfe077c05545359b7a30b228fcf8f1f1a058c20c45198b1a3422003c0070d3d14161c98b290b22453c25a4375928626344c9898f06ea246227fc94114ba245a27dc4870006015602a810b0d5513d630c8b4689e30ddc2c388b082d3102c0b444e7920a343447b821111e5136e1008ae089a31aac32a4173934a0f6449a416d884a109c0b6817289032b844d24399a29e26b21bac3df1d850cfe2438002864b230c19f893a83af253419e88f08327075c0c94311862224ea190c46705fe0ca4084431186522442173c3251372092a161c18f0a2a2dfa0a9c15314990aae0f2819282e705cc15542c187b62cd2109cc8b072505962448540817b0fdc0f2831106320d3c05e41558ad212dc76282cb0d02171c22b40fd890e196a04fc3b909b5017600782c080ab041462c810c8023017424782130022015404f84ff00ea1e4a033c5c90ca9004618d8213091e027c27f805d0022012c03380fd039613c42a88001048204ec1738dde81fb072c010818f0a3a1e3461580e31ca204e4296859909a214d2033c05d0022012c27f809f091e084c38b80670f1a0b0a033c05d00220c84025401180ba13fc04f848f04260c6c07e889d02aa1e4c008812d003a2d9c133401d8a32035c30f8021031e139a008c05d013e123c27f81550f26187c07e80fb003a065c1cc80010042084c18d883b002213ec3ac82670af2152c0c7851d0902174c1ba8e5100ce1ad20aac05d01fa00740cb8399013e123c27f821306362c0c3c982bb08cd03f602e8197013e123c27f802104260c6c0aa818f0a3a229c728816302ca147c2a592db0ba2134428284f50f2619bc30f8067252203f4023450589fe027c02e848f04260c6c282451f89fe027c0aa848f0636084c02e8197094a19bc08c850585761e4a0aac05d032e027c24784ff00420154109831b04ce141428c81d509ea1e4c337861f079629f4252854b0a9e028c2a181550009141602e826700020904278813b0ab2138c173c2e70eb913ee581801c89b70bf400786b905830edc16044c789120eda25ec241009e0e8c0e58375143e392c133447f831e01041db847f07764a4223fc18f096e0c8c2438f5b011a011a191cf31000a16542a040418912010410342fd801e21fc32a8489090e0edc0028f5b13cd0a1634d86ea844f296c5fb86ea8383296c5fb8b2c80bb017427f40a38d72070202ec05d06460a1447a848f21fe028c1cd809f04260c6c010861f05fa23fc0c7851d114e0aec2408e511fda0e54417822703b23c8217ec05d064618f4485800116ee141431382fd18610a1602e8323050a13c4280847f1a7623fa23fc05d0646027c24784ff004211fc396828509e218f4485872104260c6c0c7851d1ca204fc0d544818042147495a8e508577063c28e82ba88ff123c87f8055013e084c27f807580ea017c23f4285891e43fc04f8213050a12f427f428580ba0b6c191863d12160fa40008055090223fc6138ac50d2a34342bc8ae10ace150c142865689030174191863d14ca242a1f8c65519ee0b1e2438046814701741918903098e136c16380a3091e01741918055013e084c27f863d121623fc01080d70a32299447a83f10d2a343432b8655047a358c023849b0901131e26d84c70146123c02e8323013e084c18d818f0a2a240c27f802101ae139e4538e5102ca058c2a480470586019c94844db80ba0c8c24789030c3e13fa263c71701450b1e16380a30e2e0174191809f091e084c28f84ff120612f6010851907e3167c03a42c78146027c1f885150426063c02e83230c7a242c39080010ed2282c163857907a6174431984bd0e5a36dc38b84f487e30174191863d12162d9c47f42c78c7a242c2a58a8e814713c416385630ac20174191863d12161cf4051872d0eb63bc433a840507df2e3c37542c780ba0c8c31e8a8f1215028e278805d0646028c47f863d12161cf460042738ed22c1c2d740a38cb213fa02ac09f091e084c18d805501460b3411584fe84630fbc1f8802a84570084317880104e608aa04fc05d013e1bbc12040a3814608c405f42b58d360ad2118c0a30636084c247805504620b1c190c2670396065c2d084f4858f00840c7878d0a3a0b1c94e80e2846301740518b97048206de16b811380021c3a051c05500ba084c247831b0e420c8c31e890b09fe000448180a30196033431382fd09f5028e010818f0a3a229c72892b502ca028c29b92912539028e30f85d30ba2019c26892910d2502360828a6b011a04f202ac48f00ba015419182311206084c04f8c7901460c6c27f861300420f2c0db80051e42044a15dc021185619c40db846c846308c4247805d00aa0c8c31e809f0146084c686890300ea13fa118c2310e2e13c2118c05d00aa0c8c247863d1216027c0518213063608c43418c79031213fc01086290a020aec1e982fd07d22b5447a8f5b0c760b0635a8004857718f4613890a8463017402a83230c7a242c32f8a1300390156051805d091e084c18d82410642047411884e7172e0aec16686890d0e062431b811d0cbe015418782bf88ce) (ReplayFast.packedGroup 6 0x107c1ef8a5d09ce457450585790d2a15042a18549090e0414086806d0026011a0e8c001023e1854337875b024e180c10787ce823f000430a866f0eb6049c77887210aa6047c20281d10a221baa08fc66f0f2d0446037805711e6242c0af89070222047c10088f907a20ea4000866a8753159c00088f70752297450588f50af21a5427a819087a300040af865f01ca19ac3528655090e028c30c856709ae2b947b982c9000a011c2ca83d0823f23cc08f8b650002241c47c841f0e42057c2a5839511fe15742af875b17ee136c31f80cd0f822d9a26dc901120a136c3d6881d0705136e00089cb0c86094c3f9420f8aba3a540e84111920e015c08884db12150446037890b02be083c47c8b650a9604441cace4f087e1172109c4cf031a1cc20e8c001080a1fcc3ef82db0b0a16740e8420f80de1864480865f01ca19dc352830b028623fa037c00100ae23cc485890102be137c46b860700de19bc30a87c70eb6049c107924916c629742d58846841f000430a88d70cde1d6c093890b0f8e181c39087cf0b5215746698e950fe501be000890111ae181c02b88f31216057c26f890700de083c47b8201249229745058b0b0af2084c3ac875b16ee1e62109c0010d2a057c32f80e50cca19dc1c1881f0d3e09e42ce8b7907e215bc2a4420f800201bc483890111ae181c02b88f312161c8420f811f0eb21d6c2a5839b024e083c66988ff11ea15745fb87f304ba226c0fd89050f5e1a941e982fd1826041425c86510729083e00089010eb6181c3ac815f09be1f2208fc001120e23cc480865f01ca199435282fd11ea2de41f481510c6d01be02b890b09b60004483815f023e01bc3ac411f8002107c480805711e6242c390815f01ca19dc109875d0b96334c47f87ab0afa2fdc08f8811041d172e48386a50cbe1e543c34213920e01be2a5879b0221015e000890b1202057c26f80570cde18543ad839b024e01bc0ef87a90b9645745d682128b970004337875b0c061c8416e88f507d61f3c41085cb1acd1f3e33787988f530004390871f0aa623d416e88f724921ea2037c0011202015c30a866f0eb6049c301890b0e42057c26f88d70f8e1f3c47b924916c621a41c188470b5601ba3e7c0011202242c02b87c70cde1d6c1cd87210f9e1cf41fb8fa515821c4c48247cf8002057c26f89010f8e1854337875b0c061f262d487988f8f000430a866f0eb6049c390871f0aa61e5c3f987a987062814288868c8f2f180c74a40579202241c3cb80570c0e235c47c8001062e039448281df1e961d6c1cd915d157e321202bc0010f2e23dc483890b1202492402b81f1062e24141f98ebb15d24914093880280af1e5c47b89071216240439087a90e7a1f1c2ee815f0cbe039400780a300aa1a943fa800521ce07bc02b83f08f8f000439088ff0f9615f45a78eef0f83204400347a980021e5c485890102be137c2d487a90eb21d6c3cc812711ee49242a987b3880a1c842c385f28f531e5c32f87a901c91d8626b86170ec11ea648388f90f3b1a9426b86170ec2195a3cbc907120227fc46b86070002107c483890b12021c8446b879719a623fc39e927b07ee1e743ac875b17f2157c1cd87f30726226c02a89048f3b000432f80e50d4a0bf4036811115763e923cbc001120e057c3cb87590a961e6e27588f88f33049c2ef924504ba1d22275c6170a260f1427580230d62167c5d482c500091e5e48387950cbe0394352878791f21e1626b86170df9155e00085568f07000471c84948f03000442e477f89d232e43b5477d8022228419b476f9de22f1c28c876b0d1a0964404876e8ef70eac09680011802099a115c26708ce384a03ac9ff045601d23bcc6190d5a1e2c1668b830e0a12c43bc47758d4a0bf23b9c5b711c908ae166836504551dc600088188cf7000433d41818f2a0d54166845d0cbe304c34a86ab03022a9a2e7c7890d5a00d430b851d09ae0a7438286fd166e09bc54185ce8ed700042f3836a85ab00040f182d511b11d8e00087210f76179c20287bd0dd6078c487474786a61d1c1694731877a1cc23aac7950d4a185c26b8ba9136605041628047096e063453486f90b5d0936000824d12850d363ca82cd069a1ccc199475382161bec3a7cdfb096d1d2e166861915191d1e30b8795059a077c1a6873304151d1668382408e870edc0028741830e114239fd00d0036475239eccd311e91c2e38589188e6b2bdc0d74733830e100422a4731876e114a397c35b03120264079472d919223fc58e89628e5311a4393cb2311d90e661cc87259b8e36ca1ccc6d715fa0e6450d471d869e1c567b78dc91ead1c4e5e7810c8e1b0df4761470ba02e2b12384c747120e261448f80cb163210f4377c1e3000d1b9e00d895485071d14761869707a60a0c50a46df958223aa36ec9170d9f3074464454982ca1522366d1371d191b1e5628e8c8d8b1c8456290c9180d1b0648f872b158a24d235ed20501690aee1b282ba8aff1d1c17d841f0b0e179c57088110afd1a3e2c3896b16322b84588828b029e001a343c34d03be08da2bfcd071069126e23486588917126c24541b98afe06e42d8467199f224a21edc82d12ad00c619483db006119ae47b88ff16ee2974479465b89ca2c8c47844ff9bd213fa32cc5dd131d18ee21d8cf519120bfc3b446378b3a1eba319c6190141)) (q (ReplayFast.packedGroup 6 0x57c1678171012a09ac18b820e85ab1bf461b8654812b000404b82d504d6025432f8c130eb615bc25c8105073647ea04ac6a50ab60fc4036887f0ade150c04a80b3183109ae000872101ca09ac3ad42d5800224b4492913706ce085418b8546859f18640af8567059e189c23742ad82be159c31386b1105a144c26b82ad0b22307c00242cf8c32457466f800101ca1d6a147c82d0a26135c147846b1e3a0ab62b386290ba10a3e28984d70ace077c1998595161e17420cec627066501d6000806f0192015c0af819d131e250c4e38075046305c4050407581ca197c2b3807503ff025c497419d80ae1ca403780c900ae06740b882730143197c07286a50cae19540a08617186e4a1c05041418cae050437f828f059d067600085a900ae057c26f80d50212181c4e388dc821300043ac8c291bc61d6c46e8e6108ed03e68ae875a81ab057c2b3865f01ca270403ac6a50146003c43f85af032101be064805700de01d4000898f01aa25fc4ff891901962d9c21e819d0ddd03560af8567072a255203ac06f0192015c06a807500022614390872b0196025c5c88de324f624d43b682dd0462247a03ac00113fe035404b8de303fe1d6c1da80f924f601d4156891080eb0004065809703fe1d6c1da89ff03e21c8403a802d02120ab65fb81e3005504260008109117a1db44088d350f4103e600080d5012e07fc6f189ff0e42245c40b895313fe245c16b861900ea232470480ad01f20c1c1c4898283ff27fc16686190cbe03940fd89c301462b94496913716f2243426c8b6700ea1b1206ac00103fe057c2b385a909be025c6f1893505ba035448f8b650eb60b5c40b847709220ab43008423003a234470483d301f2267406b91f70d2503e600080f90c910ab600085a9012e24d406a81a516c907fe0af89ff03a2159c1ca891100020b5c3ca82cd0c321d6c101839b086a230c70483d303fe114c35a8959031a304c50c41a58f321d6a037c15f0192015c390806f131e0694669892f03f600044bf8721202e032c3ad83b3076a2d94408855d0002179c99541fb8cbe1dd407241a58ace069206ac65f01ae0392037c00100ae1c8403780d508d223b44c281a9209a378c156861d03f60e0c40f82e90d190356390806f19a6032402b80d504e50ab693d8e6111c909ce000875b0e4209ae2f2800105c1035600080cb1bc61c8432f80e50cca19dc35282fd125a44dc5c88b67102211c4412869e80df032402b80d50002057c06485670b52015c39084df08d2218447681a908ca378c730899d01ae197c5b2806f0e91035e17e800f0b110356000815f0ace16a426f84eb039e025c6f180d516ca1d6c23b8e6111bd035632f80e50d4a0bf404140c980ae032406a899301ae263c2c382018002093418b91b081af032406a898f1326035c15b415380020c343ac880703c6205c2a9932a81af25541bd845c81ab0004064805702a6269445b80e50402035c06a894c84032fe44c440d7800222dc072815f12be4a9c1ca401d82be0d9406b88a7004200741e580b704d600120ffc0010f2a0b3450486490d2a08b45e28e5f1eb633220a9c0c900ae07fc0a980011bc60c3439089491852096c288867706d1054e0a9893b041e0eb418b8f8082a700046f1830d0e4209cc4e387590c5a154c1008b1915c2054c2e042738cca0802107c93b0a4a2442100c0011bc60c343908201138e18b40f742018e4219dc23888250b0e0004107876883ff015c04b80c903fe080449a898505ba3bbc384420183fe0b344ff86190e422c640658ae10ece080436e807512a508060008bf90a9e197c13941ff8002378c04b81ff040224d416e81250a510806000830d02be27fc0e887590a96154c1ca8911080a078c10041ff812e1c8423281ff126a0b74390815f03de256c5338365003907fe000872102be0b343ca81d10eb21d6c2a5839b072a498c21081ef8002161c58c85e70f81074630c865f01ca1a941854111822228a2092c0010dd90326000805702be04944c980c920f200044c787590a96153c4bf81a589d62552064c98f02be197c072863f019218040e782b7023e135c4a181a503a2125c30741a595ca250c4738251034a0b3c568800f125d0746000830d11010326000898f01ca1a9431f865f11ce1c840af8097125e01b418686570caa07444a190770c1e096c2a5854f0aa60f4c4bf8881097e0694156876103de07fc1788d8109ee032446741d183a20ade4bf857d0391074632f898f023e2552092c0570cb6015c0af812503a1083e408869e83a71c8428885eb0f5a0f8461341d180021d642a5854f138e390447288dd11da13ac46f412580ae074407281250c02337c2344125800219dc33c8721061a1014092825b0a220cea092c0010cf219dc18684710fe21f8c46e812503c6083a0e8c00100ae057c20f81d303a219e433b830d05aa1014107820111b1083e0008679061a19dc23887f10fc610140928201902e1baa0e9c65f08d2181c0e78677023e050c47241d180020bec20f865f00ae1c840af830d0cca19e433b809708e21f8c3f88805104a04940e888e50afa28a41748a3683a323b408f88de824b06a40fd82b703a5047e3ca861709d6135c6948572822315f40a5406f824a049c17840578002057c26f89011216015c479806f03e20444368866f0c2a152c3ad811f03a2) (ReplayFast.packedGroup 6 0x53c2a48487048606c20a7c5670a81045602a8115098e000a08ac14f00aa3d6c1c9406f800200740378115039626042a78615132e00d41f9414f8ada13ea094c579095d047e24484ae822b01bc00e8903133600044c087212056032c5c8927b1bc6204400085e719a90356000841f05f62b342a5833f23fd01be00e806f0c7a000439080d50116265c4e4894508ca31d44ca40d5800200d407280d5138e251206ac0d5006a265481c88e881ab160c4ab406f803a057c03789030002137c2d4808b132e19bc30a875b0f32265c06a899a80df0074037899b000200744818945075a16a40af84df012e2ba46f18c291c8a24c44ca865f0cee152c08f87490c4e045435583f0823f007448189450002378c6148677061a1eca06bc0010cf23a543ad406f803a266c06b806f0302255a084c795086a0b0c7ad40d780de0b3400e8903132a1c84232860112ae199c5d4406f80de00743c788e880df007448140658a26185c26b84eb023e15cc13a826f0e0a1ac40c3831e803b0004032801d01ae1adc0e5806f12fe153c31e875d0eb20e6c1d190770cbe24bc1fe806d0725035e000801d03960194037897f0a9e0fca037c065003a18f4390806f1c9641dc06b80011c9641dc35b80350c7a025c3ad892f0cbe02e4007803d108615141e981cd12323eb418140d78002250c01a898f11ce025c497875b1f96197c1e9800f007901be032801d0c7a217c12640658002007431e81cb0eca1c840328603139219bc07c80971d561684186875b08ca0e6c03789411ece4a6c0f882dd01ae245a037c6030eca1c840378e4b124a390446e80f701ae243a07bc1df0da60d4c4dd40b98c3e00bc208864e80df217c4a34065803a072c0378065130a2fe44c281cb0cee050a032c065003901be00e863d0172180403780f70002217c53c40f799ce0392037c01d00de00d42fe80e50002080c3ad858322b902e6000863d0e42025c2328109133a24d472586b71292271c32f800f0e1e2cdc16b930480df007403780b900ca11a205cc00100de007431e81cb012e378c186806511da24d44c2904d1cc2153c5fc899d07061d74307865f0d6e1f341cd8949001e21fc0368121148615e451880f70a65019600081cb006a039405c8bf900ca3d9a037c01d00de11a40e7885f086501be000801d0c7a1c8404b846500de271c084899d1c962522084c0350bfa24ca037c0e5006a1c9a00ec00100ae01bc00e89930c0619bc30a875b076a4914000809712723aac301872108ca27244a6866f19c223c416e892301af0b5c06b8a4f0db5035e2388825180a1a8a00ec06f00ae057c00e80d7021204a40a7800112fe025c7558152828b000443d41298da2137c094897f19062d9a094c0010e42272430a81290aba157c04b8eab080a28044a382270289042606b801d00de015c0d481a5021206cc0ff815f0ace083a084c001034a06a40af801d0ace16a406b81f100de015c39084df012e3aac497862704d6197c3ac89c70eb6250c1da82dd108e24647d686d902121b820d2c001003a16a4037815f09be180c33781a50c2906a6000815f09be01bc00e85a902521b44641898d189a1902094c0010da2313430186150f32420a084c69b0252054431540d78002007403780570e42341c75580d70212053c4bf8153925e1874000897f0e42405c408876d25ee0f4c086839307361d743ad855d0cbe4cac09f826a829f015c037866f04e5042606b805700de0f9c3688c4d021210ac4c6410999c21b7a06bc15f003a01bc02b84df0b52159c0a780010b523aac36887211a0e035c4978627053209ac32f89c70eb21d6c4a184770922054a06bc0010b520f9c75586d10e42341c337861502121d6c23b84910926398436c88db0d2a035c0a9c8750d2612241db91f6829f00041f38eab0da2057c26f8c4d21060fcc1da884719961b6203acdc7156100760378057003a0adc2d0807482230004088414592660b7448e401d80de015c06a801d12a903e600086730aa61d6206ac5a900e900762d4806f00ae01d400e9077128601bc02b80538e4200042c3830d1d561d6c14f85f2803b015c03785a900ea014c30f801d11962284064891880eb180c03a40c98b0e307204ac00110a5014e00085a900de015c39083e71a0e0c34755807511ce02542d18053128641dc0a28553140a4caa04ac001125e3aac18685a90e42107c04a80c90eb21d6c2a9839b080a202c26086d90dc20a1415288170b1624643b683f7078e053c29c8ad481930004368865f0ce6003c1c184051016130465c868d027e205c14c800512322ffc036848523fd02563688721131a31346418b031d86054c3c1858b106901d60008eab061a272433786150aa611c420287f1101613042ef8db70dc206a415a406f800201bc4d280570e4201d47d18eaf124501d603780751326269406480570e4223c427290d50352177c0fd823080eb01bc4af800102be03242b3806f134a01d445b8395055a039407c4075819201bc4c989a500ae23c406a8e4080df032402b806f00ea02544c7828f202e0802147c72112aa057c156828e812b01d40378057012a0b844ad8001130a25241d6861f16ce2a6c34a8857148a247a170c00100ae01bc4a483ad02be03242b380970eb6420c49a865f059f189c135c0a31c2d083e313802e812b01d403780c900ae))) (q (q (ReplayFast.packedGroup 6 0x6fe30682c9037e2b9461285f084db07748ef426388b6183438b82d90b2a042c1318627095e15ac23086890be23ff4035ccdf00d5098e0c2810b0b2a017c30684d70a3a17e42e886890ad212dc6fd840b04c62b9424684ae84c709b4131445b8e2e122c22d83fb87f61d4a22dc7950c1a1ac422d818d08c5122e3ca818f08b6189c2b486f5096d116e3ca860d0d62116c231c6890dfa1bfc26a8bda88b71e542b583bd0df21bca1cac3950a41114e04b8938872b087c02280a50bb61b444e088f5072a23dc8ae871707b223ec3dd850103020b842298ecd11010e5647a80a506a224141ca88bb0a121c5c2294395814a1c5c1ca909108a723ec12b87bb147e0da41b5874d078f1a7461343b3812e24a449289330f76060433687bc872b135c3ca922d078a16542b584b70d6227121c7c097124d0d463ca860d0c8a0e3a10fc21f0f250af633e8055008247a41eb80051bf612dc313426988b63d6c8ff84bf020a44bc086421f9336240c109821f04d226544a28967075a1eec0c0866d0f6a204a134c21f02120114052867d008247a400289450c1e152c3134169955e00142ca8185016e05a210fc109042601144b38957259a1e54916818f078a16442ca84b7057a0012084c109120508362bc819082271e5437c8dc708a901161bb811304261dec0898267042604b402580a506a20834669804f03860112106c267025a02941348045808a16da089c21f022623fc4a0820d042605e44b1420d822623fc10f8941075a262410989630c1e06042b1825b0aae0f841b5868d07461f4c106421f8226087c10986e512c50b8e0f183810d190ac644a83830aa6129210fc113131223fc05283510c1a084c09d8963012e1dc4496821f0386260c403836906d60c7c2bc82d901bb042c06e421f8276025c49689630ee209a416e8983122e201c0f1876a82270d44109813b043e25bc426890b09c6186c1718112843f029422c8b6683871834352838f0cfa0bf432a81c3043e122c2f840078a9e15f4773831f078e001c1588ab884d30b343528ac90c1a1a9413443518f26084c1ca835113122134485860f12990d464c0821306a20e564cd89810426259c20f80d286a3259c9788902862f025c494410780aa12bc24481068513034c49442778afa153c514831f076509a633e828884271c5c05241fb821a466a084c097126102960a080a502120c743c4827706a104261bb80a580de09040a080a50bfa0a8a052c45301f61804037804b048202941258cdf09d502960a0806f02be1e540fd81d113fe067c26f804f014a0424134811d094a02b42a58cd9072a10820fdc795042503ee03782410232118c12581fb08c601bc125804b048203ec1e0825a81f7114c037824108c6092c0a08317042a197c07d879d017d0c5e03784630482092c229831709d703ec10a44e78c4e01540bf85c689bf01bc25c44db80c21aa4302426980de05040af856704820b3430c8097009e189c3588a19178a1c1434884cf04d20edc72f800488c701bc120811908c611940d744bf87ee0e42231c06f00960504120815f08c61e4c25f84c10232065c26d916f04e1052e570831f0295136e08c81970cde1ff416e819f094a154c2aa8405098f2c640ff82848983159c313817f053200141db8d12897f01bc08c82410096118c0cb9075009d01d62b3817f00e9118e037814102be1e542298745009e0294109c065017d02963528795059a186405287050426304a229c06f0f250db62c58d66828301bc08c80bd0282065c13382d58b42072a0a0c06f04ce02f40e5854f006a03ec25240bd80de046405e8141049609040fdc621032d05061bb806f009602f40b887930496090423381b31ad23b9c0cf804f0d2a085432f80fb022a0c5c30b8140822b1a94007865505aa30dc31940bd80de02f43c983770096119c60d8ee6817b01bc02582670482046405e8197022a1cd41bb8467009607ec133430387ee1c4c7d241fb832e19bc5fc8181073608c493d861d080a089c181819f021a3e9208ac37706ad02f6037837708ce012c13387930972013c08c927b0482057c0fd8115035e19a430e838317f2118c1cd8ee708a60db40cf813f1f4a02f408641fb839207ea25cc097048104565b28bf90a960452242c1ff0d190fbe3d683ee88a708041b683ef8dd22f32000c00107dd10f60008a5a833300040cc41c180020702113c001044d03c600080f08857000452a430d80020c321f9c0010c950f46000852e8797000431c40e78002039a172c00105c9078e00081e28563000415843c780021cda0f6c00103d90ece0008acc8073000401c43a9800217b21d1c0010f210e2e00083f285eb000417a404d800201321c4c0010b390e06000881683e700040f9437b80021ce21b4c0010bcd0d9e00087ca86a7000436a433f800230b219dc00114090cce0008822863f0004408430b80020e2a183c00121650c0e00092f685e3000485742e9800246c2170c00116150ade00085c2856b000481042ad8002420a152c0010f5d052e000814a853f0004451428f8002361a13ac0011bc90546000815084e70004740424d80023aaa118c0011bc5085600089c6841f000410a420180022fda0ffc001171d06ce0008a5c8363000432441a980020e020d2c0010c850606000875a82a719e458b406f803a01bc4c5414f8ace) (ReplayFast.packedGroup 6 0x740ea8097124e0d3c38a808483ab0d3c20f87170c2207f414b8a46836f0b7433087a5125905f677883810211053e01d895a8213093430e80918dd64a5c202408781f200aa042c087010a00444818337067223340488bdd12ad024604380850022240c19b8339119a03cc390803b02be022c4c5866f0212255c1fb8515031e240c4fa8465030226541cd8bcf01210426079898b120641d44984085810a240a068c6750db609640c04085821201bc0438721010a266c0ea81b712350216042858700de0f4439d408580de03cc2038085123605f406888e911320ea40ff814f19a9034604380f300de021448d817d080e042401d80d1159e1634778814f049a33520bec7710e75053e03787bb0e75034616b840721f6052c4668e0907a60ad2042c4070212072c1bc806f01e6021c20f803b05f60fdc15a808511d218245678c270b1a20d413f82790db6453432f8995008245cc0028487021647fa042c03b010e01bc084840707ee0ad40798acf0af21634068824d010a1dc41da896717c6053c4ca40d189221eec7ad806512ce12fc2b38239032102160f885a9083e11ec3eb817d12ae2f7401688cd0a620344042873a856b1a5487d82a99a262e8c149c1eb047a12da12ac6eb05521252100c24d06161dc420241eb8c4e05fc00241d59a2201420a5c365031e11fc3428c79096e0ef404641178b1a0fb46b3409d813a366c0ea895a813b1c5c2934087930202741d081cb010e045a073c24d01ce2fe204ec903007610e4043809d13020bbc30e80f3049a246c466902b1de2080442d855d19a90276043809d0742052c4c041b992c61544396414b8396045e01d854f05de025c2dc861d17f2265c073c67307061f34390842b1c1e045c38840879302107c06280e7010e052c1d081cb091e1c842a780f3123623a416b867b01f2226406581b910fa1c420a5c03b08722604481848f01e6246c47482d7075219ec44c820119aa19cc2ae84a4810f039c043814b08060d3c03886d3070e30bc0f58c5d18a1052e04383a10296072a043c0e722f2260401d843920a2107c043821381a6259a0f6c03b23061cac0f640878076032c39080c5083e03c4037902b16ce468c34a808681cf260407383a10396031420f854f01e6032c18685b90af62d3432340f38076265a073c9031302039c01d8439083e0314084801101e6265c30e824d12363bc41008b2d007e3352079c06f0a161c5c05d40e786ca02740e583a10806145c2d9803b01ce255c4c081d504aa259a073c097016b24bc3e1892c813b240c01d843905f61c8420f89810196025c13b8931056a16048d180e7063e043406a408787ee2e8c11e80650d0615b422f8487052612b2032c5c923fd00ee01d8011010e019404e824104960dfc17983310d2a1ab4358827105ee04740258b2b06ee102c309409d807608a4032c213010e00ec008834d016a019404dd2050d660902032c03b0022021c109834d0f2a0c6c217818f02be2ef403285150586009c079809d01361ac40028047099e0b2c6e685d90a6e0f3a109c08700760044109822904960dfc120832f06621ab4358827105ee04740258b2b07a60ddc15f429795fe483a109c2130076021c00889ff016a090419a811d063612e438a804e8427021c01d801113fe0cdc47f86350076021c00889ff066e1af4390831b19a6072638a88f4810f00ec2818087039200ec56b8010810f00ec28181c90076004418d878b010d07263c98903039200ec19c83370452084c466426387ee0d82109c795059a00ec008830f086a063c6e38a03099e18940af851506e6176429b905e83931e4c48181c913361c5c4c08d9f12cd07f604b82891259072601d8337067208a4008815f12ae233431784c4814b0e9c2aa9168807700ec05284130f2600ec0528413039103ae35687890866135c075829d17a9072601d81cb0426087a0e1c4f9053506fe2a789628297025c496806b8af6072201dc377007601ac10981fc807700ec1bc806b0b0e052a022c807061a0b8c158403b8076084c03586d1037e01142358ae10a4106fe1b881bf06e22de435081ee808b0294022826306a201ac10981c283fb08cc02541c383860c5c05f41c3a45a0f142bc854b0386013c61981ae838707f4280829a8077098c05281c300760b6477282970c1a2bfc237840b1ac90b6601d81c304c60294035804505b2257c052845916310b663068ee509ae15d423780b708162e4c2f7403b8386084c035803b06e214841ca84f08077084c0e1852100d60b6418b824b0076013a18bd09103f90b660e1852104c6011405284d70e8e15d4109806b09e245741d9824b1d8e04b214dc31711f5070e052804504c60b64200834d0c1a0a6c0e18aff0bdd0a6e0528263085e084c14d806a837f06fc485429b86e20a6c0fec39503fa23ea14dc29b048110be16c805f085d082e486809711e5077600281dd04150e5604b8eed1251098e1318792859305e44b742bd82f2259a131c0a500d61c5c10fc1fd12cd06fe46a8e2112dd01ae02280a5043e18340358241009606fc22d826305b2092c08e85950f4e067c15e80dc837f01ac151824080d7029410f860d008a0e5416c8595021606fc31384af0a96159c2b584610c361a242f8839b00d506fe085859500be029422d84d70c4e15a42b584b70d1212bc0df879d0919)) (q (ReplayFast.packedGroup 6 0x10401c86b7028200740dd405187763042020c377003a012c020858700a20f44096405d87a62f32020c01d017e0074028812d0072021401d804b008202340cb824100ba163403a819f0752019203ac61107ee1c7403a81e717ce4cfa03ac3f70c222bfc0fd405d803a00ec0258041035e2c0c0cb40518e2e0212020c0850072014404680811eb601d4020805c80eb02047ad868518f212dc0828074811b00741ab4085810a007401d819701f60f9c02580390482108c450819f023219bc25285550aa6131c1188404810b007401d819702be014402580390482046404b804f09822b040d740818ad21a0c2438041064501d694281ea80cb0804375405186ee00e405e803b032a0074133804b032e0904028812d00ca0d5c1e48b6700ea067c100822680eb0fdc00e85590076090434a8ba30ae201d46be811c80eb0d3c7b78c2f04c61a0c5104065803a099c028812d0ab200e401d804b032e090420f8467027601140cf822b0ee207042d840518e2e02f2022c2dd054500e63c9801d810a007442f8050803b021400e803912161df44af4039803a004401c80450d7a0194105815e80cb1c5c47c89010d7a0214008831b03920214028831b0022019401d92770b7a15542a9874d15c101962b3872500c716442658bfa808b23e44508084807300740088051010a1c843be833705ba3b940af803900ea161c14a8f1a807300ec6268202803f0fb41b6401d811a007448588d503aa36744b7401d811a007c042801d007601442d48045120e22ec46b85090c1223e438b861111f628fc3bf8d6d0f6e00e2022c08d003e021400e803b00a216a420f804500c61c5c1b880d503720202031c045011a1c8401d8d07083e108403181b9036d018e39088d10902161c0314045810a01442d4801f011a027400e803b083e07541b88125049a01940228081849a0dc4390861104120b5c1c0843d0dd61a3410087d3118a23845fa85d7010218240e687811446033c0fa849480cb00ec092824d06e21c846838085003a01442d48065008b137446f8045129d019612683710e42107c308826903da019430488b911c208043dd87d5005a1e049914065828a053c03241ed876a303c4f7818080cb1c843bf80650d361e0a032c3f705f61c8420f88350dd63b0c613840512d21a5424882fd23ee01920a7c58d232a17d20a2c72111c21dc43b584e90289049601d934e811b021400e808d024a242c2c383d108f10496046812503aa08ca092c08d003e021400e80510b5204940f68717049a053c1044125810a00ec430871d0249023600f808d03fa242a105c03b120e0214390871d11ea045c0d5847883fb00ec48388d70c12021400e80510b521c5c47d85010f7628fc3bf8af10cea23d43b7871d11e50236042808d012e24e438e89230076269400f88f10c120d4c16b824d010a007402885a90e421c5c4b78201015e1bac6028254811b07f40f68051031e007c042801d007616a43908717049a082416b8381087a0274375820111c2182433d8405092219cc7ad84a50a96124c36c869516ba0bf40468c788413236414389130c1201120fec1ed00760496092891e83db007c04280510b521c7404ec03b0dee1c8468388db049a182400e8717218a1404022c7710efd007e022809d003e242a031c06301920c7c41a401f91761424042801d03e201442d48721083e3b94479803b120e10f40ff868d0fa61e8c0568717003e23ec0678a3f0f0102760228085003a0824022809c83c72344064891e813b0214028801d1dca078c0f885a90e42107c38b8371049a07b405d820106161dc43ea802d0f024c8c04e88bc83db1c847ec820a83c702140f887210076234404b893505ba247c056838103c61f844454045810a007402882bb11f2021400e8051057601144af41d5810a1c5c00e41b7829e24420a5c405050901160228085003a014415d8ee50e421c5c04b892701760804488809d887a0002022c085003a1c8401d809d012e24d416e891f029601140f7414b8076021400e809d012e24d416e891f03c601440a5899d100e1c5c4b5817d947e1daa0a7c2d70e4219ec126814e815309cc054414f887a0e0404340f18e42080421e83810dd5039e6028e76819b2fe4252855112c5014606683a100a2032c0a789530396025c0734051819a0e840e5803b010a0144008801d0e2e032c04b80d501ce049448b4051819a0e840e5803b010a2acc19b801d0e2e1844065809701aa039c4968ce700a1039e186854f01cd0356776896a819b00ec21c817d002206dc06680d50d7a021455883d31945035606281b7019a23fc0be8011019600ec21c8721083e03c45b38f1b063e1a5468683d319a61cf45d180d5071a0c0a0dbc08502fa004419b82dd0efa0e3a0bec03b0872021420f801d02fa23fc069847882fb00ec042801d0872107c0ea81b704fe007438b803b087205f465f41b783fa06dc4a941b98e4215fa0dbc085007610e400e8097036e07f40ea80230e2e06e40f641fd83aa021401d8439003a032c04b81b700460bec390841f04ee07b44ad88c30e2e07f40849187063d07f68f18da083db107c38b861103fa08fc134847c83ab00ec042801d0872107c06281d503da09fe4c289171de20e0437582010e2e258a0f6c01d0e2e032c39081ed02fb05f411cc0d31225075601d80850872) (ReplayFast.packedGroup 6 0x1c8421c9183051a0fac57b808c839b01a407582991b2a028c0e181a782b212942a8896f0e3e24a20accdad0cde1c7c4c940eb802201a430b81cd09ae069c10a80350d5a1e2421980eb053a1e14382859b0b9e2cdc29d826f0986105c0ac8a830861071e0e38076845314044944227916e01a210ac0110e32069c034803b1baa039487e8181170a085410ed03d127108560c081270e42085477583a5127a045c1b5869d045e069210ac925125224bc29a92490665082e2378aff030a02dc04780ec840318c400841a7839a01a442f81a683eb0f9470441a780221c640088069039a07d400d803b0402107c072838b0302152c093839b0406008c0d383a5041204fc37d85510aa625a41c1896f0f5a2c62104c6170d6228645d48e01058a0b2c023800509522f020d3c01d125224cc46d892f0f761fb40d387f28407004422e843f24d508063ca803b0d4a1d543c2865f182612940c6854b0aa210c44b78929043a244a0fac1cd00d203c40088795068a375430b80e503020e6c23784010e8107360e692d100d103d607a8bf9128107360e680690e4200ec6ea86e3203e116481741cd802201a420f803b03ea006c39f81cd03fb07f40ea41fb83f6248a0fec72103fa112c49141fd987e07ee11c891683eb03c4059c0111baa16ec11f8617071603942a580cd137a008c2cf856507ea02cc2a14017802e15920f6c8c90b6e23120eac8d51192299445e41cd927222fc89b8b0d121901a6008871900d1070e4b58d9b1dd9050e48982db0ce103662a5838a817b004400d8019061101a606c80690799026e0088347032501a607880d9013601a405e80b180221e341a284031af60a44227839b055901a60588981013601a404d81cb038603645fc81c90ce6050a0e4c72b123e307446840698022072c0348a48838702c44ab80110136072c00d8a49014e032c4188980838300440e5801b185e00ec066865f01ca0e1c62e85b518b60f520ddc2f1016a153c4c28941157a25fa024c049130906e64aa895b0b42254a0dbc4030fca2922058c09b0162072a06cc0f101b1058677688c481b3036404d803502c105f61e5892882f31294775826482c303949b2415f8e36259a0aac3cb12cd036604d803501ca072c390893101b22b5c225891a829f0074497814581ae1fca0a0d2290ba9049608b81ab132d042602f8591153e12d204dc0f1013503ee61389cb0e9a095c48e404380221e541a28043031a15ac62986f91b8d03ce03c854281e31c6400840c1803a010204dc99b1316026c3908931128a44cc1cf8427030203040a982750849033e1cf8a2f00de03040b092771dd62b8433b874881830f64170409b813602f649882171235027600d89568137262c0088345083e1c84498899b0076259c3dd80d30a02260493b8097022e1d343b581ab15c23c6c61382790d3a265c2bc89950f2a146c0aa85d514d2061c2c78004812f158c1d3861a811b04ec0be8962810b0f4c6e38f1b0af2059203ac01d09f22c7c6ef406f873e1c8451782e10ac249dc59c855713b61092032c0110a361e541a287330cbe0394355870280af122425d40538f621a3417240418a9e1b2a01dc71b0021007616f8011802200741d5803b0096072c02084f90259010638b80408077004400e824b0eca00ec0208717025a065c1bb8241067e0cec0324041803a00ec0cb8011049609043108118803b004400e84b3003a18f4485803b120e004447b87210082015c38b88fb0a020a3c022c29f00730cec3b5401d8076007401c805300ea01141d68011045201bc020861b042a44fc32f8085039615440e180c112d1021600e803b0022085432f83ad0c36152c0298039008a010413e843908a625bc164892313c20b5c13580a31b6216540c2832325b649942ea4075810a10da022c01d0082011401c8053011a0b2420680710d6e01d2046c039008a00741d681c280a700ec022801d007202141d68052808b00e40e5801d075a010401d861b0a96085432f808d008a10e416789e0808b072c046801104520074022913f049a0eb430d8215092e197c2a587210082155c19d81090f7a25a41678962811b00441148045049a00741d6861b042a125c39085210f7a0a6a022c03b002200741d682290c36085424b8721134a25ac6cf825b0aae158c3de83e100890076008822900de010401d8949003a182446e893b0e2e24f4046890f0136099404b892501e2253454b80b9128d026e046803b002208a403789490e2e24f43b881cb129a01dc1268762811b0044114806f008200ec4a4808d003b004401c893d003a099458d408d8c123b9446e401d802200ec114801d127a1dc44a4824d04021c840e5894d00ee367c1b4876b050a1e0a020c0410f2501d6008803b1a26024a020c039008201d448182bd039502160bc896a80eb1e4c4cd80110a0600e418e890301e60044126894512ce0c2c3de40458746097c3468ad31db90106008894480730044114801d8e2e01ba008c03b003a0104008807500720114559827107fe026a03ac01d017e00e4022807500820044308808519ce01c2042c01d0076011425e803880eb0074133803b032e046416a8045803a01040088039048201d404d804504e101d600e83770082004401c831b0e2a0d5a020c0410072217c02081cb007600740cb82670a9e01d454b81ae80eb)))) (q (q (q (ReplayFast.packedGroup 6 0x40c40ac85a9055a107c02280e5094a01a484880fb034a126a07dc011198e272c613891107a63e3a058c015001a02c4075c0e5014502c601d8015001a01a40268dbb0076003400a80ff039e319c20f804501ca06041d283a7073601a4026854b004e1b4439091e3029a02c408b80e901f61fdc07540e980221e541ad87d1031e0b1416586f908a200140b1859501d20e7404c921c829b00441a2851b073a16542c88bae81ff004401d801501ca003403483590c320b3407f80cd029a1d2c02d85bf00490536008879500d218641ac800d029a053e1cd818081ff0044034861906b200ec00a80e5001a06041cd89bd0716152c8f1879516861bec52c802501fd05365a1926b14b200940c380ffa16e14aa07dc01501ca1294058814d074a049c3908799248a39ec075c3830f5a03ea058c0b1123903864ac8ebb12a90116072838b0302049c4979245029d00560068069008a038407582f10aa203fc00a803b124e09940b9cabd12c9005600e86b705e2263c92d801502f903fe07580e101fe05cc49c40ff801a03ac022895b0e3e03fa075c0450c7e003439086d1006a03aa07fc01d0f8e24ba070c00d01c201a4022863f0076249c07f8e4b037103fe84882310e3e38ba070c06901c21b44022863f001a1c84075c03b212201f60f78e2e80df15440df404580fa072c00680eb0e4203fc01d909100de24e44928935125224bc924804480df01bc0b9c94d06c62692037c00d21220bc4390806f24b606047758af107d6049c3b5893c80df0fcc037898f221e22944a1406f8cde25ac4a4817300dd03fe03e81cb001a03ac31f806902a200ec49380ff12bd054628f801081d7072c03e800d084618fc03481510cbe0604252839b0a9605e4055803b0352069c07541a980220d1457f8a1b05f2273c33141798022072c03e800d0846054432f863f00d21c6c0bc8927034f03fc630417980223e3c200868682a3072c03e800d084618fc03481cd007603ac87480ff8e42045c07f81ab042e244a07fc0b1123d03ae0068926818701e429e407d8186003403e865f014706042e6892680fb01a411386a50cae054403486a5001a195424386570146030c113803b01d608d4041807d0b2a150c2a5925c80fb01f4023911d0476188c002407d81fe3ffc03e40eb839605c405082f4818700440e5863f001a01a4390803b044e009c0bc865f0cfe304c3408ec50262030c00684a50a96257c0068137083e1b440758579034e1e5435341a783f602c436640c380220d6c0c4809901d20dbc0e28163018504c6008867f1d8a1a04609865f004e072c1a2804305d6407c252872f0a960aac0e2808502620dba0bcc069044e1a9432b81cd02a3128c2ff40eb801a1b1c48840678d4a019a058c2db07d20e240a882a4801b004438c80b103960034075817900760bc42a88265122624a4391896a82fb197c6d687570cde195c542891f045a0b6c0d44179803a01a400680b103960054067c03b016b05e40be40b181d6003405a80cf0b4e19bc05840cf8076003405a82f50302071c2d484a1042e08fa05ac03b01d6003403488a108d202d4058821d001a071c2528181024e0bd42d480cf1dd60e9446e877f1279033e0068721124a24a41478038816303ac0588934816b03ac03488a1001a36b41f980b10cde19348878992816303ac00689a5131e25240b980ce815f19bc8c1400d81e2004403480eb001a02bc00d81cb10be02d40e48af101f202c42528bf90aaa245c464840505b607d2058c0490cde164a057c01d0396005401d80b101990036075800d015e197c2528551007608ba057c00d01d602bc00887190d1502be0088719002200ec006865f01d6107c39081a700360dc40c084a5024e07f42d4823f074a09044b788d51246158405682db080a02bc6ee86ea834f004400680690cbe0d1445084a50a9606041cd80630556286c17c866308da12242b2406380220d141cc872505f21224331400d802200ec0068063083e069c38c837101d607f42d4823f0482171449141a780221c6403480eb001a00ec031837101ca0e2c15688a108d2020c1d282150b52126c0d2899311e22da44d041a5874a049c39081a70d2e3b0c1be81a4834f25a43bf88ea82b30e2c156812b202a460c146870d17410036031863f034e003401d837102b107563908439018224b438f898482b30044075841f0e421c640f285a9046208fc0ac871f01cf26dc252400d80221c64031803b06e203ac0d38721047211a40ea85a9047e09044d2896f11aa248c3af8af10b5a13a416d840501ce0032120c721022e09040d58913187e2312120c8d1187e247a0eac0eb03a908e607580630076069c20f823903f908fe0758939126a24a46d6890d125e1eec51f86030edd08e6008806906e200bc2ca82390a9615ac2b481e113fa14f211cc0110a86150403c80ff090e14f20fec1fd0255075621c86c1047212940c0812703aa22fc89b8c1d1219075639081d515e20fac08b8c3f0122245a11ccdad0cde1c2a0d3c01100d200ec0e6871901d618fc0d382318d1e26920f2c439019a030402441cd80220d140518dc70aca086c7f481e5193d018e00880eb00d2006c1ad8c2f0e4a00ec0e680f101ca018c2528551045f020c4b7871f12d5018e008801b00d20d6c39280eb0076039415684a50a96020c1d28063042b) (ReplayFast.packedGroup 6 0xec02080850e3203bc1b888a103be0094110842300b63e3c006831b03263c8c0798c671c5e12244d640f3802203bc04280410076017c4508f8f124e0f4c02d8ca30af2256c38f808f01f503be00880851f1e0f4c0ef801912be03ae7298c26818704bc00640a78de20fac242408580820214498408f802205fc244856b0ad2030c257408580221c6c4b3899b0e42049202fc0110e32107c02f80850076010421c812b03f6461c56240858022017c0208439083e003400d81a70076034c0e3405f8022017c02084390e421c647c78fa707a6029c651872b202e2b8438d8ec30c2a33142a5808480bf00440208439083e2604069815e80830034020805f011e26e406f882d0621023e006805f008205e40068321041d0106008805f001a0104643801b011e1c6c0c78795004e381418d812900ca115c22a839b1d8a0f4c0c084d51662309a047c04100be0034277841f007601ee0d48e0514ca07ea020c01100be0104006831b0c320b34047879501d603bc012807b0e0a1c1c35880f30e3612ac0c381371b9d03be07881d1029e080a075c0110f2a0b3430c80190e360c3c5a18ec509aa2f1486d86b102ce0e72047c04101e2003402f80eb011e28440d3803b038e15641c58b6501db197c033408f80be010407880eb059a003418d803b05d604c44af808f0d2a1ac461383d316aa02de1cd8d48811f00440a6804101e203ac01d800d0636017c175813101ca02dc255849f059a18645e280a3011e03b47f680cd000503b600880ed01de111c17c82050bed02de0a682cd0082186405b80eb001a0c6c051803b05d606140c18011011e3c8407641858c3207720a6c011008203c402f80eb001a0c6c01d82eb0262028c30c814d1c02023c29e414d80223b14166870109b2018485b824f0f7e0624921804682630044166861900ce304c04c8189085a03b475e847481d7004402080f100be006c01d8dd5001a017c0d381c70ab20e2a06ccaab002102de35784c90e01028e00881d91c21017e00887190022003402f831b0082028c06c8699007604c409480eb0d4a05346d98419030a02dc18a81a11c7505362c88489034904c6008831b0c2e147410540d98022003402f80410146075c38d81e3067a06fa051c0110c323e3c7c68aad02c6351202fc0110e3200ec020800d0636028c4ff872103ea0aac0118017025227fc0a6813101b1005e0088dd50412017c00b41f580760104006831b014616ec0898129a1223bb44a740a3808200344ff80a3039216ec4af40a380221c6401d804113fe032c20f800d0e4207d40be80b3051204a40518131826207320fac03b0082032c20f800d06361c8406081f5194600442bc89ff0b76009c175872f0e4a1abc61781fd229e2a7c4e981a501b107f63dc808f002107d600883d30436372451340c19dda03044b141798b322532020c04102f200348ab88e880ef140403b81e5867a23820bcc041001a010c1ed817883c723744728b2711c106fe4a080d3127905e6020803b133605864c0896700bb2c9c4a24043a6b22512020c011001a01740df800d00ba0104021803b06e205e40b040418082255a074d09101b50106021804100ba266c1e2854b01e2063c3ca8a710af2003439085e30636197c27980e9093a3b9c34a865481d3004438d8ec518a614b46e3809915fa1b5c17c4043802201740068043037d0196008871b058a0b2c04e84b701d240cc1ce4043801a017418d804102260724078803b06e2010c032810991ce0d0446540438022044c0218795058a0b2c04e84b7008e10c437d8443000a120c25a810900f20712032c01d13da16a4006806516ca060409387990ac223a406b83410201044e008851b0f2a063c5de809d0baa15a425b8ec505961f4204ec5910b5d0176006805d0446004402e809c81e70044762927d24d642dc150859680bb010402e899b00221c641668065007633ca02ec04113360044006831b0e320b3403287210076255c3ca845d06aa1a54079805d0a9903ce00881130f2a129c52c8dc70b2203ca089c011059a063c5a181130ad23b120e4c8f1068223520e3c913065a2312079c04301e6120c2a040f3802203cc29e41bf813a321a020c041037e027400841bf84460032097c8bf065a2432094c721018101064cd801d0252032c20f872100822602094c99b01e204bc0068129037323340bcc34111d104a64c0812f019600ec20f800d06361c8414480a30252121c33f8c2f09a104a609484890022371c2da85651aae483a094c0111d8a107c0948663010a150417c821b13ba1052097c9811336255c00887190372003418d803b025e071c31782cd0cfe05e40df412f80221c640dc800d063600ec09781c781ca16dc4b3412f807604bc24481bf802209ec0c98c9f0ac904be0088193025e000c2a083f515da1592097c27b1b8a15dc0978247095e29cc32e4129803a152c2bb812f02522ae20dcc0110032255a0d4c8e50656245a0d3c917065a23220d2c4af0a8204bc60b417d91ca0d044644179899a1aa438040a381ca2bcc1c58181109a0a342ae83a51cf60e0c3a680878f5a2d62034c511010d01160f189a4801b004438c800c802b0f4c78d92e8801b011400a80e5001a028a022c069002a011401d81cb10be03fe07280cc8163217c3bc4045802a003407587210162005401d800d0846)) (q (ReplayFast.packedGroup 6 0x45432f84a480cb004402a8064804f003402a8027072e4a141c983d31472106c61384af02c61a5403d40978c0226f44ab4083802206d43f3405d801a0154557802700b1016e008871b0602004402e862f06be00849ad801b0e3605c4006807500b607dc1368fd7049202dc54c405b8022003402a8065001a015402d8397250a0e4c51c841b095e058c329807b8ca203641f840758022006c38d893d12c6297c4894065848a29ac71f867f01f90176008801b0e3608044b3840700ba260202dc011001a38fc269800d0e42015433f84870dfa43ac2574059801a01541c983d30816328c0028579023d009e008800d073638fc30d8d490a9613ea00dc0110e3200340138059003600441ad83b9039628ac1fe8e830dae15c417c844d0132060c361401b8022009c02c800d0e36016c503801b00ca256c03a8551010501d600e896f0f8e2592032c011001a016402d8a070dce00440138059001a016c503801b0e3616a403280750b5211a44af891112b61854337830b0ac61dba03ac011001a0164503801b012d0196234896f12ca25ac30a866f0f9e2f1a02dc011004e0164006871b032a016c00d895b12aa478c30a405b80220d6c1dc83f7089e15c425f40598022003438d80bb0032009c1dc841f00b2072c1fe805b0f1a32ca02dc00d06f24754066895b0ce619d403a405980220064006871b017601648488eec80b3004400e80270032108c006871b0176107c1bc805918ce0e2c15685630ac21fcc663825d01a23c144c7405980220064013800d12ae00441dc8059013d009e008800d00b6043c38d835b077201ec01380b10186063c3ca87d108a20f4c0328ae11c5d030e20f80b500821c84060ceed018225ba05ad1e3071502c600880978e36424203dc011001a016c1ad871b0772107c00d83f71c9a16ec50389ed00f601445e78c13038a20dc8aa407b803a00341bc80e50716060480a9245024e051202dc011001a1c6c1ad83b900322d0c02d407780220b341dc8a2b07fa1e2c7c9405ba3c6255c1c580ed09490106008800d077201544e6901f07a6328c2bc8106803f039466b400d801a010402d83250022003402d8041003e037c34c859b0085016e00887190082007c0e5800d00b601dc01d807b0aa20bc203bc00d0082016c01d807b003e00d427983cb0395016e02d8077001a01041884077801a010402d801f039601dc09985a70cde033a03bc041003e072c01a882d01ca03d202dc0110e36016c84880770082007c0e580d5124e0bc404b826480ef01dc02dc0110082007c02d81350e36072c05880d505e202d42a88bee817b14044b240b180221c6c00f859b2161025e507817280ef007c43b895680b7010400f81cb0376004400f871b006a1b8c020c0110e32004400f8041001a016c6438403063601dc3c68d11052213cc0a7844e80ef0034020805b0212007c0e5817d0a9e01dc30a80c280ef072c2a7807680b7004438c8041003e003402d8309017a480a02dc01f0076016c0e0809680b7007c01d8041001a00d4279801f019a072a020c0f1001a016c02090ad003e072c01d81c70aa218545068077806a0e2a02dc0f10022006402d803b003e01dc42f8097803e072c037895b010718544aa40778022006402d803b0082007c0e58721124e01dc0a1855118ea0c1a03bc01f0396265c03786151315016e0088019003e02c44ab404180221c6400880410076007c559815708064ab43c68d1105220ab41cd8d1e8083004400f800d063606da00fc00d0082007c02d81d7007601ec031872100ee0da40d5808280f7079449e406392920cf4476405b801a007c03180df00b6010a031c0110e3200ec006801f00c6010409980c503e2169c03d866f0302128419480f2810b04cc2948603089101ee006801f02f2010409987210b4e19bc0c084a10652046c077893c80c7004400f851f0109016e0a8801f80221c6400f40018002236200fc0110076016c020800d0636018c00f81c9190e04240dc8371012e020c06186150a9601ec6e385651fd20fd407dc09d0a8501ee39080ef00f5030e468834111d9025e02080c2803f0044020805b0076107c00680c5003e13bc702801b012e0cac488401f801a0c6c02d808500c60104234803b0e4a007c4c9896f134a19bc1e58c6700c30294103401f808200ec00f806101873bb411740618076018c020805b010a003418d87250e42018403d80c3010603be08b81aa818701044ad407b92d60784061854b02fd0186030818f0a3a132c03d40c388d223844b2866f12d22d748a681f913b1029635c848910cd007e042800d06361c94031803b2122132c11480411b3613f4030818f0e4201ec05283eb003e06ac375896502a603ba03dc09d0ba2152c1c58b650cbe0732031c04100b600ec20f800d0e4210e40318c8702fa40340dc81d502b2073432f81ed0b6e0d044704063801a107c01d80410256016c065807b0636017c39284390e4207540ac8489039a1ae45ff92ff03020e6c031405f8872084c4c0405b883e0104006872103e2017c2d4805b007603ec50881c70186283407890ad0cde185430181810ac615841d283eb0f3e10145d886e081f7004401d81f1083e031400c80f380820034493895f012f0074390895b15e20fac4a7830b012e11c420287f900020d0a077d27716ca02943a8405b8022) (ReplayFast.packedGroup 6 0x1be3da82730851018e01c8021009200ec0e585a9003624f4470896512de12940c0924910d211da01cc021009200ec0e585a90036013406289a5129225ac47680631b3612943dd81810ac60ebc3b5847b0f6a0cfc153806e8043012401b801b009a003407480f1012e00e430084230a3a00840a480f5094a152c0428603060a08341744085809a00dc00680e901e200e421180210036072c13e8049012e147401d808501ea12942a580e302d6148c2b181810a5226944a48f3f1b360ebc2148c2705021daa07ac65f189a05e4167810b256a1d3a01cc0f1007203d409981570bba0c120abc7210a020604735830b06d2057400d81538bba250a099c0f50072025c07881f10076072c00d893d12ca25bc0369249184e0cfc14287d9024a178207ac03901e2013432c4039812e03c401d81cb003601343908db9266203d4337867512862464280832907be0b8401c40f5801a013401b80f102f204fc0e59331009200ec6dc80970b52006c0628949123e3cfc099898f05c219e40a9836b0faa05ec5318c26812f00dc00680e901e201240e5801b009a0b4c04b814307a610242058179094a152c0f58c67198e309a03ac0f500e21034189815718ba0864907403780ea00ec01b815480eb01d401d8967080e006c18580370a0206047358721128a0da40aec33b14f503ae19d843d121d032e02681c280eb01344cb403781e2013401b899680df1f5c36440698e4201a2035c04d06ba256a024c0f1009200ec035404981e201242528049009a006c0e5843b007601bc8c191cb03023bc403a82ff0b020ebc04640758036328c0cc806c8093013400d81cb087600ec02480af007601340f0801b164e01d2057c0af202901be078803b019601bc026801b001a05740b9843b0e42033430d804907363a82065c0f1001a0584091801b01d600ec026815d02e610ec0f180cb0e4211a40bc818116ca460c093817d1282258c19d83af0ed505f600d87210b6e1604732893d063e0f8c1d7822482f3197c1358c4c8247102c0ab40eb82c2006c026800d0286077c1e9840d01d610ea044c0c509c6048c22287c501110586078803b02c201ae02680cd00d601220b0c1cb02c105ce2068385167a055c5a54161809a006c21d803b02c10136078804c803b00743e340118506004204fc09f0021040600e810082d3296400841679d0600420afc1c50021056e2b28010803300640084159803a200a0abc5e9002105469ad8010829f4ac4008414d803a1fca0a4cfd7002105167c6801082873e3c00841379e76004209ac01d0f5504c671f8010825f2894008412b868a004204cc099002104a64e68010824b00740d6411f85f20042044c01d0111046e1df8010822f0ee4008411587860042088c1bd0021043e0da801082130d6400840fd868e004207ac349002103a61af801081bb0d6c00840d381ca0552026c04d001a17f40268035039602de01d80fe816325141b4807b92ce2654199866d075e0602036c15b1279016e25b8002809b03c403d895f0076006c02d807b016226e402685a9001a02dc069861b094a0e2c1cd865f12ae1a940368eff0725034e00d80c50e4215442aa82650aa6259448992490a2211ec1c183df0fae309c0bd87ea816f003405b8955039e00342a5800313bd02c603d80b1007604a2058c05b00f6073c026800d0076424402c896f18ce13842a584e680b342442d4800d00b2152c27380e50302049c068856112aa007400683791e0a09743f9895906d20cca02cc059001901ee026805b016201ec01d82330036087c069855101d2099203dc0b1001a01ec01d821e81630044026805b001a037405884e518ce01540018569096e38fc72c40b1803600ec05880d3003616a4006854b000603940c080fd018603d4079c60711ba2364475924901e503f6072801b01a2177407ac943123226341d780f38a320cca077c91d01db0cfc19940038006004206ec00d009a016c03d899b001a037402cc61b07160e6c02a8aaf00b10376006854b09ce262c4f689de81a7129432f879d01c9030e470860712c902c600689ed016202de30d838b073602d602a928505260e5a058c0110a96350c001c055000501ee0618010809b02c405b805b0162073c00d817100760c0405a801f00f6028482a804c816b02c401d830100ba02d2058c0b100760c02058c0b10036034c006837915c22c643b3828b022213fa069c011001a00ec06980c38c2e030a069c06f08e502c600d817100b600ec058801f0142129480a85dd0c0e1dcc470401f92ce007c0068065004d030e237840b0bd102c6006803b00ba0e2c6a4839b0162185c2378c1501b902c601d916c80eb034c4a0405b80b601d44af80c301623bb4008871b003624f4074c2ed1225036e0e982b08187004438d850701d101d64168074816f00ec03791d509c2253a03ac01100b61c6c05b807512de0524776407580ea032c77640b78022016c38d813b0a0e036a02dc05b016e030c4af8011001a033c072871b003624ec0c083b1075e0e2c4a7856107060356390891112b207fc1f740d18f322592067c01124a2015425b8003800607ac24384ec818720b402d40b7801a016c0f8882d012e02dc283801d01ca06041c58127131648c42ef80d7100502de008925100aa081c0b4405b8036016c01d80b500f705c400691e312ae))) (q (q (ReplayFast.packedGroup 6 0x121c06c857680bb152c0f580ae80b3043c0ec929280a7000400680fd028a026c1fa846d00a60ab41cd86bf023d014e0ef800d01fa050c20582368083006c000800300760dc40068379083e02ec16e8eed005a0ab41c58127007f15840a6825901ae2634641914d131d00b600680010042027c32f84a50a9615642a481eb0af21b3c8e5402b8e420cec0344027801a0004010809f0a924cbc2bc8c15169631fc6518c4116b5006e020802701ca00ec0c0838b024e006c2a982650aa20ebc4b7896903a60e0a00dc02701ca00ec1c58181005616a40688561024e00341bc8041003600fc63380e503020ebc2ee80ed131900ae01380e50076014a00dc02701ca000401d837103020e2c09381f100c616a4068801b18ce016402e85dd075e03bc4c6802b0421006e0138001000600ec1b8838b01ca06040f880630b5203442b081270082080406f805d075e00b400d80e503020e2c0938561075e0e0c000872101de1774465898d01520fba031c127051a405475d825d248a056201fc8dd128600fc4a3405f8002253446080c9121d0176020802701ca054a013c6d100021c8431f803b06e201f401340518aaa0ec430d402780a2000c01d800d0d4a33dc020806500b605c405084a50b4a01740134051916e000a020c001001a0de420f803b06e20104072838b0302049c028805f1dda154c4b28969007e238202fc001007601040288023000603940c0838b024e152c20f800d06f2017c2d486fb01a215840a6825d0412038202fc03b00820394029d05507150146000800306e203940c0838b024e003408b841f06f2042405d80a31dda15840a68251009304348f040418002000c01d83710da20034390863f0d4a33dc020807d00b5010601d841f0092010201fc89b0299000e01f8003039600ec0aa804d800236e477685270cde02f2021c1cb008631d46dc80cc807f000c0e580350076034a001c0031a85005600085308007000446680030076259c2878eec8007000400188cd002a142401d8967009a1a644a2803f0b52266c00088cd0a12005451f899711d20a3c3bf404d800600ec00088cd0a12107c02f800d004201342a581ea807f251400088cd0e42260421d817706ce0e8c00f833b132d007e01f8052800700ec10f800d00aa007c0018051096d007e031801f1335018e0068055022e041c094857907a6328c4cd40518236396200fc03b00ba007a024c0010e424034060404780021b742c38988802b00ec00a821f0395010e0e5800118ea40347764015802a039401d81f103020e2c4b38127008e15841d780430037006c4c94043802a00ec4b38047067e01ea00dc1590bbd005600a803b03e200043908371003623340218967147e01342a885610092246c056894500a206041d7844507061f6c3bb88651315014600088cd26621d5c1ef816d132d01364b38a3f001a0de4252861b2662143409a82610f6a1dac4cb869b184d0126006808301fa152c2ac8191130215e40f58b110812076c5d2401b802a00ec31f800d0da2006c06780650092009c80f404980760034067805d1335005601d800d083e02ec00a804781ca00341bc81810716158c2b08046802b0034010800100760dc405d841f1dda005402f81eb013a12dc04783b700a10056006800106e2045c3908055020e3e9409485790029011e0a680d7131500e609782cd0e86063460984da80430fe4121816680370004390853103de266a000c0f1004200ec00d8001009a0f2c291401b8002008401d83cb003603c44b2403186f6238200dc0010036008401d83cb127a00c448984a50aaa032c07c8181075e11143ed80490b5200dc5af8b62806f06041d78865012900c60108001001a01d401d80e701e2000401d80cb00420f2c00e8964804303c4000800d009a00dc010866f006219d4339865f0036313499889430d6e003c01d80931b7201ac1e985510a0202e404488a4806303c401d8001009a36e42c383d08043000401d80ca80030134010800101e211a2015c69d0ed5000601080490076072c2d4801b018a025c4dc8039005612940c0812700c60c2c000894d107e248c1d782b308f610143eb82c1085205ec91a8147162100060068049003601340108097137200ac252854b007606041cd8085007216a4031830b024e00c4390804706760ebc20280011db60acc0378284808f0de446e814d04a235b4023808119e902160828099031604f2031c127127a238443483af0e9100ae01c8031009200ec026801b0042025c4dc800d039600dc2d480c50e42197c33986750056018c4a6883f13c20a7c159808104d611ec098813f02161f5c1c9817b16a1018e390801b039600ec04b8021137200e401586750a0228fc075876a805719d4339893d12de244c1ef833b067e0b8401540318092006c0108097039616a401c80e300c60214252818106160c144a6883f1246158c1d78b9d16c6319c1c180310c7e174a071c03b009a006c0e587211b724cc4337867512860a7c19d85010ed500e601d804d0036008404b89b9039603144a4896b123e3cfc6cd80390f763b3414f8100812f03c400680370246008402481cb0b52006c0268179007202144a6837b107d0216031803900421c8428081811cd60c2c1b4815d0a02006c1b4830b030239ac02485a9001a0de446e814d055e35b4370869b1169) (ReplayFast.packedGroup 6 0x21c924829f0fee0e0a00ac0010076072c0258007049604b400681af023249243fb87b4801b0004002800b9baa02fa003c001017e0004006803b0016001c0cf80050eaa0054011820907f6031c0f94015801600143aa800d0076080c22e8355022a1ac454186fa801b000400580bf01ba135c91683c51c6a0272005c001017e000401d812d000e067c005822b0239002e00080050c2e00ec09682670ab2072c02580dd003204ec271807f0016045c08f85fb03362112005c001033e29940274007800200140958007022627fc1558023002e02fa003c001017e00ec059800580021e4a001c5b7025900060788005000600342348001039617f401a801e8003001400184690002139400380e500760dc4061801b0b6e06041c5801d0736152c0938551001600c407983af00422632005c00b0006180400680150a0a042c2374015802a003200dc005000600ec06180010016001c07284e5039e11a4011800d0b6e0e2c2a8801b003b0074001401f80060e2c2a7801d92fe181c4724007800a000c2728469000200ec1b880c3000e00740f181bf0c0e405480b8440800f0014001803b018600041b8846909ca0f9c20f8041003a001c016400581e2007c0e580050006108c01d85230aa20e2c005800d017200bc08b8c150241007e07880050016000c00087210846007c072803b06e2148c01288a103020e2c09383750c0626944ce8949075e0086010876a804b0014001803b0a46000400f800d022e0e2c2a58551008a014c03c814f0219007e00280030846002c00088a10a5200ec1b88523004a00ac776800100160dc4450800d00b2001400f80330af206442a58569096e12940988029047a044432f90f3153100ce0d98e548057040c4c9402580020dc4776802c800b03c40068005039617f401a80b6800b00ec0028025005603941c581810aa209942aa83af12de036c4b44025800a00ec01580e5004a24ec4a7838b0302152c8f185610ac60ebc1c1803301aa257a019c00d033a002a012c02b01ca0014005803b0da207c400182010716060409380250ac200c41d780331036182c0ac85e480630e2c2b080e50302049c0068379128e053412981b0804b000406f893d12de25a40368021067e1f841a540058076003405d80050062000c3008109000200940a8800b0146003408b804900020424006800b01460b7408b805500ce041c6098c6f01b10016006803b01760014018c55100560e2a003c721000e011a002c00d001605bc57583b7000a042c094402d805a002a015c8b7001703c40054015821a014a005c003011600ec4b3800b039600d42a8838a80170054005899b000600ec4b3802b011602c400ec00d1dda0072015c0150076259c80d84e08017000c4ab89ed01160034005858300ed002e00189ed01160b34006811712ae1804005802b0f2a2ea40b4869507a6309c4cd402b807607dc4b3400b800600ec4b389ed01160004006800b20364034270400381e2000a00fc0010e4232fc0df833b051e02341b3801f02ea0242014c13107260e440829240804f344c01e402187c20f1a00ec05b023602d2008c021013e07ac54084b7014a0eda005c7950042045c08480388007000400680030022072c01d801d004e039403880cd0b52217c0c084a5024e15442a98265118a25944b5896912260ebc158802905660c9c0054029804e0394001803b003a00440e580cd10be06042528265075e15444b280290fba25a44b581251539009e00e8001000600ec1b880110396010c776804d127a25944b581e10a9e00c40c083b1039603e41d784450fb60e6c00681f101ee00dc489401d807600440e5800d006a17f407f401b87f60822008c01b0076009c1c580110aa20072008c001000600ec013838b0a96006c156839b00560034390805d0022017c168837500a601e4028811f0af2068c15b8ebb1341004600680270076006c390841f007e25bc4b28969002225aa01fc01b004e0e2c1568127001a0de401f405f8e4210e4146863b03c63d74749918280bb0034020854b0002011402983f500a202740f38409063101462a08051093239c2029d28501f5014613e8140808b10e4146918315824052013c01b000200ec1b880271dda00764b78965003a25aa013c02b0002000c01d801b004e01141688051030212941cd854b001a00041b88065001a00042a185490a8201e40078487026e1a4a028c02b004e000400d803b008a0b44001800d0cbe05e4007810b00ba186c1cd8a99182a29ac11e819102be12bc09c82c6808b00340018045030212941cd854b00a601440bf82b903d501460068c15083a01440558b9480a706440b28b29179d01460068001182a10745a5826b091212c443a84a900e5011600680030cbe05e4007810b08160e4c1cd805d0c35009e006802b000600ec00d81170042027c32f84a50a96010401681eb12de06540134041801a045c000812b181100ae001801b00560104029872113be0dd2015c0410002000c00d803b06e2014c031804d008a017c776818100a20ebc015896e80c700340018059003600ec000837100a6018c0c084a50736152c0c880658af2305414c806503d6090c942853f0cb9019621c91cb161a07b2031c00d00060164020801b0076014c32f8179001e042c02e861b07362a6460a8393047a06442578163096e)) (q (ReplayFast.packedGroup 4 0x2c027800f02320044725801e8023002c000800f039604642d08266801f000405f800b000200ec096800f009621e408c400f8002002c00b800304e200ec008824b0032006c1e9801d05ce333c1cd800f013a2a6411e8245096e0642007c0050d760014003800f04864a1432e810d090e004c349401d8002001420483d7013a1ae426580568037001c000800b000609c4159846902320aa434a8b4880330004005803b025a00740254011800a0004005812d002e012c08c866f0022006a00bc001001600ec096804b0232006443c80168033002c0008018803f2af41254017800200ec096804f00960ddc00f8017033d007e002812b003e01846e3872502b63fa41558c9e803f002c000812d003b0464337801b8b6e099a001c0050002000c75880be800703c4000804b0006005401d8ef70259000e00080bf000a000402588a1172e000c1e08bcd000a0004450804b172e000c01d812d0496067c08c800b053e492418581ff029500661258119157a013a001c0050002005400c80110076000c133401980020014450819f009e00ec000812d002f029c00540158016000433780f10231002e0038001032d001e078800b000e0004006c03b079604b2005c001000a002c1ee4007800200ec0e5804b000e092c1bb812d067e00340d78119002a) (ReplayFast.packedGroup 2 0x8015001a072c078800b000600040258ac10231000e0018001035d000e0788005001e210c00580050002001c00780111c96092c0018271002e0f4c009840d05ce333c1cd8411081e1adc0e584a303d2195c1cb932f0011005e0038005001e004472580130d6e009a009c0050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2475904 : (runProg 6 (evenMask 217) (s2475904,get4 s2475904 0) p2475904).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h33 h35 h43 h58 h62 h64 h122 h125 h188
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u97 := (R u33 Z1640 33)
  have u34 := (R u35 (R u33 (R u1 Z1644 1) 33) 35)
  have u37 := (R u35 (R u33 (R u1 Z1653 1) 33) 35)
  have u41 := (R u35 (R u33 (R u1 Z1655 1) 33) 35)
  have u49 := (R u35 (R u33 (R u1 Z1656 1) 33) 35)
  have u99 := (R u35 Z1746 35)
  have u36 := (R u43 (R u35 (R u33 Z1748 33) 35) 43)
  have u39 := (R u43 (R u35 (R u33 Z1757 33) 35) 43)
  have u51 := (R u43 (R u35 (R u33 Z1760 33) 35) 43)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2475904 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3606,(R u65 Z21 65),(R u65 Z21 65)⟩,Z978,Z1566,Z2647⟩,⟨⟨Z433,Z3983,Z433,Z433⟩,(R u7 Z1120 7),Z1851,Z2783⟩,⟨⟨Z612,Z4056,Z612,Z612⟩,Z1339,(R u43 Z2226 43),Z2908⟩,⟨⟨Z768,(R Z4141 u51 51),Z768,Z768⟩,(R Z1450 u157 157),(R u43 Z2388 43),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z187,Z3820,Z187,Z187⟩,Z998,Z1589,Z2684⟩,⟨⟨Z469,Z4001,Z469,Z469⟩,(R u71 Z1156 71),(R u70 Z1944 70),(R (R Z2831 u39 39) u51 51)⟩,⟨⟨(R u6 Z648 6),Z4074,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1378,Z2269,(R u57 (R u43 Z3002 43) 57)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4161,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1486,(R Z2430 u107 107),Z3328⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3916 u36 36),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1043,Z1626,(R (R (R Z2721 u37 37) u49 49) u181 181)⟩,⟨⟨(R Z525 u107 107),Z4019,(R Z525 u107 107),(R Z525 u107 107)⟩,Z1194,(R (R Z2033 u36 36) u39 39),Z2849⟩,⟨⟨(R u7 Z688 7),Z4094,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1395,(R (R Z2323 u105 105) u125 125),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z886,Z1513,Z2470,Z3412⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3952,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1077 6),(R Z1741 u97 97),Z2754⟩,⟨⟨Z563,Z4037,Z563,Z563⟩,Z1274,(R (R (R (R Z2138 u34 34) u41 41) u58 58) u170 170),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u71 Z727 71),Z4114,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1416,(R u62 Z2346 62),(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨Z935,Z1543,(R (R (R Z2564 u34 34) u49 49) u178 178),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,Z982,Z1571,Z2665⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z3987,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,(R u7 Z1129 7),Z1892,Z2792⟩,⟨⟨Z619,Z4060,Z619,Z619⟩,(R Z1347 u155 155),(R u43 Z2233 43),(R u57 Z2919 57)⟩,⟨⟨Z777,Z4146,Z777,Z777⟩,Z1456,(R u43 Z2395 43),Z3298⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3854,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1002,(R (R Z1612 u64 64) u160 160),Z2689⟩,⟨⟨Z480,Z4005,Z480,Z480⟩,Z1170,(R u70 Z1950 70),Z2835⟩,⟨⟨(R u70 Z661 70),Z4079,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1382,(R Z2273 u107 107),(R u57 (R u43 Z3015 43) 57)⟩,⟨Z860,Z1492,Z2435,Z3372⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3926,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1053 u69 69),Z1632,(R (R (R Z2725 u37 37) u49 49) u181 181)⟩,⟨⟨Z538,Z4024,Z538,Z538⟩,Z1202,Z2040,Z2855⟩,⟨⟨(R u7 Z697 7),Z4098,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1404,(R (R Z2328 u105 105) u125 125),(R u57 Z3118 57)⟩,⟨Z896,(R Z1529 u126 126),Z2477,Z3422⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3962,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1093 70),Z1745,Z2760⟩,⟨⟨Z574,(R Z4042 u51 51),Z574,Z574⟩,(R (R Z1291 u58 58) u154 154),Z2156,Z2890⟩,⟨⟨Z735,Z4118,Z735,Z735⟩,Z1420,Z2357,(R (R Z3232 u64 64) u191 191)⟩,⟨Z945,Z1547,Z2579,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3743,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z986,Z1576,Z2676⟩,⟨⟨Z451,(R Z3991 u36 36),Z451,Z451⟩,(R u71 Z1142 71),Z1905,(R Z2804 u126 126)⟩,⟨⟨(R Z628 u69 69),(R Z4065 u36 36),(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1370 u89 89) u123 123),Z2242,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z786,Z4150,Z786,Z786⟩,(R (R Z1476 u89 89) u125 125),Z2410,Z3308⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3901,(R u6 Z263 6),(R u6 Z263 6)⟩,(R (R Z1025 u5 5) u17 17),Z1616,Z2693⟩,⟨⟨(R (R Z495 u3 3) u9 9),Z4009,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,Z1178,(R u71 Z1993 71),Z2839⟩,⟨⟨(R u70 Z670 70),(R Z4084 u51 51),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1387,(R (R Z2299 u41 41) u173 173),(R u122 Z3091 122)⟩,⟨(R (R Z870 u2 2) u17 17),(R u62 Z1497 62),(R (R Z2458 u64 64) u176 176),Z3378⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3934,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1057,Z1636,Z2736⟩,⟨⟨(R Z553 u140 140),Z4028,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1212,Z2048,Z2859⟩,⟨⟨(R u7 Z704 7),(R Z4104 u36 36),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1408,(R u62 Z2335 62),(R u62 Z3166 62)⟩,⟨(R (R (R Z921 u3 3) u17 17) u51 51),(R Z1533 u126 126),Z2483,Z3446⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3970,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1100 70),Z1841,Z2765⟩,⟨⟨Z578,Z4047,Z578,Z578⟩,(R (R Z1295 u58 58) u154 154),Z2161,Z2896⟩,⟨⟨Z749,Z4132,Z749,Z749⟩,Z1424,Z2366,Z3245⟩,⟨Z951,Z1553,(R Z2590 u113 113),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3757,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z993,Z1584,Z2680⟩,⟨⟨Z459,Z3997,Z459,Z459⟩,(R u71 Z1150 71),(R u70 Z1935 70),Z2810⟩,⟨⟨(R u6 Z641 6),Z4070,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1374 u89 89) u123 123),Z2264,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z791,(R Z4155 u51 51),Z791,Z791⟩,(R (R Z1480 u89 89) u125 125),Z2418,(R Z3312 u126 126)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3908,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1035,Z1621,Z2697⟩,⟨⟨Z512,Z4015,Z512,Z512⟩,Z1189,(R u71 Z2004 71),Z2844⟩,⟨⟨(R u70 Z677 70),Z4089,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1391,Z2304,Z3096⟩,⟨Z876,Z1508,Z2462,Z3385⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3944,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1071 6),Z1730,(R Z2750 u125 125)⟩,⟨⟨Z558,Z4033,Z558,Z558⟩,(R u57 Z1223 57),Z2059,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u71 Z720 71),(R Z4108 u36 36),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1412,(R u62 Z2341 62),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z928,Z1538,Z2487,Z3489⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3979,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1110,(R Z1847 u99 99),(R u62 Z2771 62)⟩,⟨⟨(R (R Z602 u5 5) u9 9),(R Z4051 u36 36),(R (R Z602 u5 5) u9 9),(R (R Z602 u5 5) u9 9)⟩,(R Z1316 u89 89),(R u43 (R u35 Z2188 35) 43),Z2903⟩,⟨⟨Z760,Z4136,Z760,Z760⟩,Z1428,Z2382,(R (R Z3258 u123 123) u125 125)⟩,⟨Z962,Z1562,(R (R Z2643 u99 99) u113 113),Z3586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3610,(R u65 Z22 65),(R u65 Z22 65)⟩,Z979,Z1567,Z2658⟩,⟨⟨Z434,Z3984,Z434,Z434⟩,(R u7 Z1124 7),Z1880,Z2785⟩,⟨⟨Z613,(R Z4057 u51 51),Z613,Z613⟩,(R Z1344 u155 155),(R u43 Z2227 43),Z2909⟩,⟨⟨Z771,Z4142,Z771,Z771⟩,(R Z1451 u157 157),(R u43 Z2389 43),Z3295⟩⟩,⟨⟨⟨Z188,Z3823,Z188,Z188⟩,Z999,Z1590,Z2685⟩,⟨⟨Z472,Z4002,Z472,Z472⟩,Z1158,(R u70 Z1946 70),(R (R Z2832 u39 39) u51 51)⟩,⟨⟨(R u6 Z650 6),Z4076,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1379,(R Z2270 u107 107),(R u57 Z3003 57)⟩,⟨⟨Z845,Z4162,Z845,Z845⟩,(R u62 Z1488 62),(R Z2431 u107 107),Z3351⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3918,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1045,Z1627,(R (R Z2722 u49 49) u181 181)⟩,⟨⟨(R Z526 u107 107),(R Z4020 u36 36),(R Z526 u107 107),(R Z526 u107 107)⟩,Z1196,(R (R Z2034 u36 36) u39 39),Z2850⟩,⟨⟨(R u7 Z691 7),Z4095,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1396,(R (R Z2325 u105 105) u125 125),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z892,Z1518,Z2471,Z3413⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3954,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1086 70),(R Z1742 u97 97),(R u62 Z2755 62)⟩,⟨⟨Z564,Z4039,Z564,Z564⟩,Z1275,(R (R (R Z2140 u41 41) u58 58) u170 170),Z2886⟩,⟨⟨(R u71 Z729 71),Z4115,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1417,(R u62 Z2348 62),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z937,Z1544,(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),Z3505⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3690,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z983,Z1572,(R (R Z2670 u36 36) u51 51)⟩,⟨⟨(R (R Z443 u2 2) u9 9),Z3988,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,(R u7 Z1130 7),(R (R Z1900 u69 69) u97 97),(R Z2800 u126 126)⟩,⟨⟨Z622,Z4062,Z622,Z622⟩,(R Z1348 u155 155),Z2235,(R u57 Z2922 57)⟩,⟨⟨Z778,(R Z4147 u51 51),Z778,Z778⟩,Z1457,Z2398,Z3299⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3866,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1003,(R (R Z1613 u64 64) u160 160),Z2690⟩,⟨⟨(R u43 Z481 43),Z4006,(R u43 Z481 43),(R u43 Z481 43)⟩,Z1172,(R u70 Z1951 70),Z2836⟩,⟨⟨(R u70 Z664 70),Z4081,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1384,(R Z2274 u107 107),Z3052⟩,⟨Z863,Z1493,Z2437,Z3373⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3928 u51 51),(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1054 u69 69),Z1633,(R (R (R Z2726 u37 37) u49 49) u181 181)⟩,⟨⟨(R Z550 u140 140),Z4025,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1204,Z2042,Z2856⟩,⟨⟨(R u7 Z700 7),Z4099,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1405,Z2329,(R u57 Z3122 57)⟩,⟨Z897,(R Z1530 u126 126),Z2479,Z3427⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3964,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1095 70),Z1836,(R u62 Z2761 62)⟩,⟨⟨Z575,Z4043,Z575,Z575⟩,(R (R Z1292 u58 58) u154 154),(R u122 Z2157 122),Z2892⟩,⟨⟨Z739,Z4119,Z739,Z739⟩,Z1421,Z2359,(R (R Z3233 u64 64) u191 191)⟩,⟨Z947,Z1549,(R u122 Z2581 122),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3746,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z987,Z1578,Z2677⟩,⟨⟨Z453,(R Z3992 u36 36),Z453,Z453⟩,(R u71 Z1144 71),(R u6 Z1920 6),(R Z2805 u126 126)⟩,⟨⟨(R Z630 u69 69),Z4066,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1371 u89 89) u123 123),Z2260,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z787,Z4152,Z787,Z787⟩,(R (R Z1477 u89 89) u125 125),Z2411,Z3309⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z3902,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,(R (R Z1027 u5 5) u17 17),Z1617,Z2694⟩,⟨⟨Z501,Z4010,Z501,Z501⟩,Z1181,(R u71 Z1994 71),Z2840⟩,⟨⟨(R u70 Z673 70),Z4085,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1388,(R (R Z2300 u37 37) u173 173),(R u122 Z3092 122)⟩,⟨Z872,(R u62 Z1499 62),(R (R Z2459 u64 64) u176 176),Z3380⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3938,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1065 6),Z1637,Z2742⟩,⟨⟨Z555,Z4029,Z555,Z555⟩,Z1213,Z2049,Z2862⟩,⟨⟨(R u7 Z706 7),(R Z4105 u36 36),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1409,(R u62 Z2337 62),(R u62 Z3167 62)⟩,⟨(R (R (R Z924 u3 3) u17 17) u51 51),Z1534,Z2484,Z3469⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3972,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1102 70),Z1842,(R u62 Z2767 62)⟩,⟨⟨Z579,Z4048,Z579,Z579⟩,(R u122 Z1308 122),(R u122 Z2162 122),Z2898⟩,⟨⟨Z751,Z4133,Z751,Z751⟩,Z1425,Z2368,Z3246⟩,⟨Z952,Z1555,Z2627,Z3553⟩⟩⟩,⟨⟨⟨⟨Z141,Z3800,Z141,Z141⟩,Z994,Z1585,Z2681⟩,⟨⟨Z460,Z3998,Z460,Z460⟩,(R u71 Z1152 71),(R u70 Z1938 70),Z2815⟩,⟨⟨(R u6 Z642 6),(R Z4071 u51 51),(R u6 Z642 6),(R u6 Z642 6)⟩,Z1375,Z2266,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R u65 Z821 65),(R Z4157 u51 51),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1481,Z2422,(R Z3313 u126 126)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3910,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1037,Z1622,Z2698⟩,⟨⟨Z521,Z4016,Z521,Z521⟩,Z1190,(R Z2005 u99 99),Z2845⟩,⟨⟨(R u70 Z679 70),(R Z4090 u36 36),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1392,Z2306,(R Z3103 u123 123)⟩,⟨Z878,Z1509,Z2464,Z3386⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3946,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1073 6),Z1731,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z559,Z4034,Z559,Z559⟩,(R u57 Z1229 57),Z2060,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u71 Z721 71),(R Z4109 u36 36),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1413,Z2342,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z929,Z1539,Z2541,Z3491⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3980,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1113 7),(R Z1848 u99 99),Z2776⟩,⟨⟨Z607,Z4052,Z607,Z607⟩,Z1322,(R (R u43 (R Z2193 u41 41) 43) u171 171),Z2904⟩,⟨⟨Z761,Z4137,Z761,Z761⟩,Z1429,(R u43 Z2383 43),(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z973 u148 148),Z1563,(R (R (R Z2644 u99 99) u113 113) u123 123),Z3598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3611,(R u65 Z25 65),(R u65 Z25 65)⟩,Z980,Z1569,Z2660⟩,⟨⟨Z437,Z3985,Z437,Z437⟩,(R u7 Z1126 7),Z1881,Z2786⟩,⟨⟨Z616,Z4058,Z616,Z616⟩,(R Z1345 u155 155),(R u43 Z2229 43),Z2910⟩,⟨⟨Z772,Z4143,Z772,Z772⟩,(R Z1453 u157 157),Z2392,Z3296⟩⟩,⟨⟨⟨Z189,Z3824,Z189,Z189⟩,Z1000,(R (R Z1609 u64 64) u160 160),Z2686⟩,⟨⟨Z473,(R Z4003 u51 51),Z473,Z473⟩,Z1163,(R u70 Z1947 70),Z2833⟩,⟨⟨(R u6 Z651 6),Z4077,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1380,(R Z2271 u107 107),(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨Z856,Z4164,Z856,Z856⟩,(R u62 Z1490 62),(R Z2433 u107 107),Z3352⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3922,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1048,Z1628,(R (R (R Z2723 u37 37) u49 49) u181 181)⟩,⟨⟨Z527,Z4021,Z527,Z527⟩,Z1198,Z2038,Z2853⟩,⟨⟨(R u7 Z694 7),(R Z4096 u51 51),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1402,(R Z2326 u125 125),(R u57 Z3116 57)⟩,⟨Z894,Z1519,Z2475,Z3415⟩⟩,⟨⟨⟨Z315,(R Z3956 u36 36),Z315,Z315⟩,(R u70 Z1089 70),(R Z1743 u97 97),(R u62 Z2758 62)⟩,⟨⟨Z567,Z4040,Z567,Z567⟩,Z1277,(R (R (R (R Z2141 u34 34) u41 41) u58 58) u170 170),Z2887⟩,⟨⟨(R u71 Z730 71),Z4116,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1418,Z2351,Z3211⟩,⟨Z939,Z1545,(R (R (R (R Z2566 u34 34) u49 49) u58 58) u178 178),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3696,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z984,Z1573,Z2674⟩,⟨⟨Z448,Z3989,Z448,Z448⟩,(R Z1132 u151 151),(R (R Z1901 u69 69) u97 97),(R Z2801 u126 126)⟩,⟨⟨Z625,Z4063,Z625,Z625⟩,Z1353,Z2236,(R u57 Z2925 57)⟩,⟨⟨Z781,Z4148,Z781,Z781⟩,Z1462,(R u43 Z2401 43),Z3300⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3868,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1004,Z1614,Z2691⟩,⟨⟨(R u43 Z484 43),Z4007,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1174,Z1952,Z2837⟩,⟨⟨(R u70 Z667 70),Z4082,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1385,Z2276,(R u122 Z3089 122)⟩,⟨(R (R Z866 u2 2) u17 17),(R u62 Z1494 62),Z2439,Z3375⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3930,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1055 u69 69),Z1634,Z2729⟩,⟨⟨(R Z551 u140 140),(R Z4026 u51 51),(R Z551 u140 140),(R Z551 u140 140)⟩,Z1207,Z2043,Z2857⟩,⟨⟨(R u7 Z701 7),Z4101,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1406,Z2330,(R u57 Z3123 57)⟩,⟨Z898,(R Z1531 u126 126),Z2480,Z3441⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3966,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1097 70),Z1837,(R u62 Z2762 62)⟩,⟨⟨Z576,Z4044,Z576,Z576⟩,(R (R Z1293 u58 58) u154 154),(R u122 Z2159 122),Z2893⟩,⟨⟨Z745,Z4120,Z745,Z745⟩,Z1422,Z2360,(R (R Z3234 u64 64) u191 191)⟩,⟨Z949,Z1550,(R u122 Z2582 122),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3750,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z990,Z1579,Z2678⟩,⟨⟨Z454,Z3993,Z454,Z454⟩,(R u71 Z1146 71),(R u6 Z1921 6),Z2806⟩,⟨⟨Z633,Z4068,Z633,Z633⟩,(R (R Z1372 u89 89) u123 123),Z2262,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z789,(R Z4153 u51 51),Z789,Z789⟩,(R Z1478 u125 125),Z2412,Z3310⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3904,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1032,Z1619,Z2695⟩,⟨⟨Z503,Z4013,Z503,Z503⟩,Z1184,(R u71 Z1999 71),Z2841⟩,⟨⟨(R u70 Z674 70),Z4086,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1389,(R (R (R Z2301 u37 37) u41 41) u173 173),(R u122 Z3093 122)⟩,⟨Z873,(R u62 Z1500 62),(R (R Z2460 u64 64) u176 176),Z3382⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3941,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1067 6),Z1638,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z556,Z4031,Z556,Z556⟩,Z1214,Z2051,Z2863⟩,⟨⟨(R u71 Z714 71),(R Z4106 u36 36),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1410,(R u62 Z2339 62),(R u62 Z3168 62)⟩,⟨Z925,Z1535,Z2485,Z3470⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3974,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1103 70),Z1843,(R u62 Z2768 62)⟩,⟨⟨Z580,Z4049,Z580,Z580⟩,(R u122 Z1313 122),(R u122 Z2163 122),Z2900⟩,⟨⟨Z755,(R Z4134 u51 51),Z755,Z755⟩,Z1426,(R Z2380 u126 126),Z3247⟩,⟨Z957,Z1558,(R (R (R Z2641 u99 99) u113 113) u123 123),Z3557⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u36 36),Z3817,(R (R (R Z163 u2 2) u3 3) u36 36),(R (R (R Z163 u2 2) u3 3) u36 36)⟩,Z995,Z1586,Z2682⟩,⟨⟨Z463,Z3999,Z463,Z463⟩,(R u71 Z1153 71),(R u70 Z1940 70),Z2821⟩,⟨⟨(R u6 Z644 6),Z4072,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1376,Z2267,(R (R u122 Z2998 122) u126 126)⟩,⟨⟨(R u65 Z824 65),Z4158,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1482,Z2424,(R Z3316 u126 126)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3912,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1039,Z1623,Z2699⟩,⟨⟨(R Z522 u107 107),Z4017,(R Z522 u107 107),(R Z522 u107 107)⟩,Z1191,Z2011,Z2846⟩,⟨⟨Z682,Z4091,Z682,Z682⟩,Z1393,Z2311,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z882,Z1510,Z2467,Z3388⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3948,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1074 6),Z1733,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z560,Z4035,Z560,Z560⟩,(R (R Z1237 u9 9) u17 17),Z2061,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u71 Z723 71),(R Z4110 u36 36),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1414,(R u62 Z2343 62),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z931,Z1540,(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),Z3495⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3981,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1116 7),(R Z1849 u99 99),Z2780⟩,⟨⟨Z609,Z4054,Z609,Z609⟩,Z1328,Z2223,Z2906⟩,⟨⟨Z763,Z4139,Z763,Z763⟩,Z1430,Z2385,(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z976 u148 148),Z1564,(R (R Z2645 u99 99) u123 123),Z3599⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,Z981,Z1570,Z2662⟩,⟨⟨Z440,Z3986,Z440,Z440⟩,(R u7 Z1127 7),Z1886,Z2791⟩,⟨⟨Z618,Z4059,Z618,Z618⟩,(R Z1346 u155 155),(R u43 Z2230 43),Z2911⟩,⟨⟨Z775,Z4144,Z775,Z775⟩,(R Z1454 u157 157),(R u43 Z2394 43),Z3297⟩⟩,⟨⟨⟨Z190,Z3825,Z190,Z190⟩,Z1001,(R (R Z1610 u64 64) u160 160),Z2687⟩,⟨⟨Z474,(R Z4004 u51 51),Z474,Z474⟩,Z1168,(R u70 Z1949 70),Z2834⟩,⟨⟨(R u6 Z653 6),(R Z4078 u36 36),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1381,(R Z2272 u107 107),(R u57 Z3012 57)⟩,⟨⟨Z858,Z4166,Z858,Z858⟩,(R u62 Z1491 62),(R Z2434 u107 107),Z3353⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3924,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1051 u69 69),Z1629,(R (R Z2724 u37 37) u181 181)⟩,⟨⟨Z528,Z4023,Z528,Z528⟩,Z1200,Z2039,Z2854⟩,⟨⟨(R u7 Z695 7),Z4097,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1403,(R (R Z2327 u105 105) u125 125),(R u57 Z3117 57)⟩,⟨Z895,Z1528,Z2476,Z3417⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3958,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1091 70),(R Z1744 u97 97),Z2759⟩,⟨⟨Z570,Z4041,Z570,Z570⟩,Z1281,(R u122 Z2155 122),Z2888⟩,⟨⟨(R u71 Z732 71),(R Z4117 u51 51),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1419,Z2356,Z3231⟩,⟨Z942,Z1546,(R u122 Z2578 122),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3742,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z985,Z1575,Z2675⟩,⟨⟨Z450,Z3990,Z450,Z450⟩,(R u71 Z1139 71),(R (R Z1904 u69 69) u97 97),(R Z2803 u126 126)⟩,⟨⟨(R Z627 u69 69),Z4064,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1365,Z2239,(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u185 185)⟩,⟨⟨Z784,Z4149,Z784,Z784⟩,Z1468,(R Z2406 u39 39),Z3307⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3898,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1019,Z1615,Z2692⟩,⟨⟨(R u43 Z493 43),Z4008,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1176,(R u71 Z1988 71),Z2838⟩,⟨⟨(R u70 Z668 70),Z4083,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1386,(R (R (R Z2297 u37 37) u41 41) u173 173),(R u122 Z3090 122)⟩,⟨(R (R Z868 u2 2) u17 17),(R u62 Z1496 62),(R (R Z2456 u64 64) u176 176),Z3376⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),Z3932,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u39 39)⟩,(R Z1056 u69 69),Z1635,Z2730⟩,⟨⟨(R Z552 u140 140),Z4027,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1210,Z2045,Z2858⟩,⟨⟨(R u7 Z703 7),(R Z4102 u36 36),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1407,(R u62 Z2332 62),(R u57 Z3124 57)⟩,⟨Z903,(R Z1532 u126 126),Z2482,Z3443⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3968 u51 51),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1099 70),Z1839,(R u62 Z2764 62)⟩,⟨⟨Z577,Z4045,Z577,Z577⟩,(R (R Z1294 u58 58) u154 154),(R u122 Z2160 122),Z2895⟩,⟨⟨Z746,Z4122,Z746,Z746⟩,Z1423,Z2362,(R (R Z3236 u64 64) u191 191)⟩,⟨Z950,Z1552,Z2583,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3756,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z992,Z1581,Z2679⟩,⟨⟨Z457,Z3994,Z457,Z457⟩,(R u71 Z1148 71),(R u6 Z1925 6),Z2808⟩,⟨⟨(R u6 Z635 6),Z4069,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1373 u123 123),Z2263,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z790,(R Z4154 u51 51),Z790,Z790⟩,(R (R Z1479 u89 89) u125 125),Z2416,(R Z3311 u126 126)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3906,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1034,Z1620,Z2696⟩,⟨⟨Z506,Z4014,Z506,Z506⟩,Z1187,(R u71 Z2000 71),Z2843⟩,⟨⟨(R u70 Z676 70),Z4087,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1390,(R (R (R Z2302 u37 37) u41 41) u173 173),(R u122 Z3094 122)⟩,⟨Z875,Z1502,(R (R Z2461 u64 64) u176 176),Z3384⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3942,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1069 6),Z1639,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z557,Z4032,Z557,Z557⟩,(R u57 Z1220 57),Z2054,Z2869⟩,⟨⟨(R u71 Z717 71),(R (R Z4107 u36 36) u51 51),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1411,Z2340,(R u62 Z3178 62)⟩,⟨Z926,Z1537,Z2486,Z3472⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3978,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1105,(R Z1846 u99 99),(R u62 Z2770 62)⟩,⟨⟨(R (R Z601 u5 5) u9 9),Z4050,(R (R Z601 u5 5) u9 9),(R (R Z601 u5 5) u9 9)⟩,(R u122 Z1315 122),(R Z2165 u105 105),Z2902⟩,⟨⟨Z758,Z4135,Z758,Z758⟩,Z1427,(R Z2381 u126 126),Z3257⟩,⟨Z958,Z1561,(R (R Z2642 u113 113) u123 123),Z3560⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),Z3818,(R (R (R Z164 u2 2) u3 3) u36 36),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,Z996,Z1587,Z2683⟩,⟨⟨Z468,Z4000,Z468,Z468⟩,(R u71 Z1155 71),(R u70 Z1941 70),(R (R Z2829 u39 39) u51 51)⟩,⟨⟨(R u6 Z647 6),Z4073,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1377,Z2268,(R u57 Z3000 57)⟩,⟨⟨(R u65 Z830 65),Z4159,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u62 Z1485 62),(R Z2429 u107 107),Z3320⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3914,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1041,Z1624,Z2700⟩,⟨⟨(R Z524 u107 107),Z4018,(R Z524 u107 107),(R Z524 u107 107)⟩,Z1193,Z2025,Z2847⟩,⟨⟨Z686,Z4093,Z686,Z686⟩,Z1394,Z2317,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z884,Z1512,Z2469,Z3390⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3950,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1076 6),Z1736,Z2753⟩,⟨⟨Z561,(R Z4036 u36 36),Z561,Z561⟩,Z1269,Z2117,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u71 Z726 71),(R Z4112 u36 36),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1415,(R u62 Z2345 62),(R (R (R u62 Z3182 62) u64 64) u190 190)⟩,⟨Z933,Z1541,(R (R (R Z2563 u49 49) u58 58) u178 178),Z3500⟩⟩,⟨⟨⟨Z421,Z3982,Z421,Z421⟩,(R u7 Z1118 7),(R Z1850 u99 99),Z2782⟩,⟨⟨Z610,Z4055,Z610,Z610⟩,Z1334,(R u43 Z2224 43),Z2907⟩,⟨⟨Z766,Z4140,Z766,Z766⟩,Z1434,Z2386,(R Z3261 u125 125)⟩,⟨(R Z977 u148 148),Z1565,(R (R (R Z2646 u99 99) u113 113) u123 123),Z3602⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2475904 ok2475904)
