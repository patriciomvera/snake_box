import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2461640 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8389599297) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 14362001425) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 140200551866551) (lf 140202699612375)) (node (node (lf 1695889) (lf 3326257) (lf 1695889) (lf 1695889)) (node (lf 12685025453) (lf 14631223350) (lf 12685025453) (lf 12685025453)) (lf 14430101703) (lf 66527500755045)) (node (node (lf 118209782210711) (lf 3506535) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437260579666835947558) (lf 131957099724906) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14966989007) (lf 139104127639725)) (node (node (lf 4228112407) (lf 1785861) (lf 4228112407) (lf 4228112407)) (lf 105016045559963) (lf 48934106603545) (lf 1085498367919587536))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 17046683665) (lf 1384489) (lf 1384489)) (lf 96716463925156082222497824) (lf 999920078052524192)) (node (node (lf 1712273) (lf 3440955) (lf 1712273) (lf 1712273)) (node (lf 12819243183) (lf 136351925076026) (lf 12819243183) (lf 12819243183)) (lf 15638143173) (lf 136904835915945)) (node (node (lf 101715094462601) (lf 3424627) (lf 101715094462601) (lf 101715094462601)) (lf 35737953558569) (lf 16174948557) (lf 69826572574823)) (node (node (lf 10625612834976808796176) (lf 1187847) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 35738221977645) (lf 1777817) (lf 2039989))) (node (node (node (lf 1630343) (lf 3490067) (lf 1630343) (lf 1630343)) (node (lf 8560118005452542083208) (lf 139648178307096) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 869298094524989600) (lf 59930162274341)) (node (node (lf 46732801122323) (lf 3162439) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030849705) (lf 126458065109076) (lf 132503030849705) (lf 132503030849705)) (lf 129207314784459) (lf 109412288176132714901618730)) (node (node (lf 1270031589472165906) (lf 3416479) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 106115288719541) (lf 51132995510293) (lf 132507192090799)) (node (node (lf 11208532131) (lf 14362001415) (lf 11208532131) (lf 11208532131)) (lf 106115557138589) (lf 1567303803253391388) (lf 8389615723))) (node (node (node (lf 1679505) (lf 3195173) (lf 1679505) (lf 1679505)) (node (lf 129205167055019) (lf 102266661453876) (lf 129205167055019) (lf 129205167055019)) (lf 13758931139) (lf 56631493189671)) (node (node (lf 30238650343447) (lf 3473751) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959840803) (lf 15705260138) (lf 3959840803) (lf 3959840803)) (lf 14832738507) (lf 68726792478765)) (node (node (lf 10805813403) (lf 1187973) (lf 10805813403) (lf 10805813403)) (lf 106115288604825) (lf 12617996333166656897094) (lf 9372026984762365821102)) (node (node (lf 125905692598437) (lf 17046683655) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705583) (lf 9298154428528259072156) (lf 69827243663423)))) (node (node (node (node (lf 548899) (lf 3162371) (lf 548899) (lf 548899)) (node (lf 100616656707747) (lf 15301640209) (lf 100616656707747) (lf 100616656707747)) (lf 140200551833759) (lf 140202699579599)) (node (node (lf 1433759) (lf 3424565) (lf 1433759) (lf 1433759)) (node (lf 15906349229) (lf 131953610063926) (lf 15906349229) (lf 15906349229)) (lf 127008023044291) (lf 66527500754985)) (node (node (lf 7896026205551422750854) (lf 3441003) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437260579116744491030) (lf 136355548954736) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 16040714443) (lf 139104396091597)) (node (node (lf 10805829783) (lf 15435874309) (lf 10805829783) (lf 10805829783)) (lf 104466222637210) (lf 14564384981) (lf 1085498367650955440))) (node (node (node (lf 565253) (lf 3227913) (lf 565253) (lf 565253)) (node (lf 89462576903014139050622984) (lf 100065759117336) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 106115691389105) (lf 120960776274080)) (node (node (lf 3422724115) (lf 3277117) (lf 3422724115) (lf 3422724115)) (node (lf 16040452267) (lf 117660629778496) (lf 16040452267) (lf 16040452267)) (lf 972891882010476680) (lf 16712016101)) (node (node (lf 119309428072601) (lf 3252619) (lf 119309428072601) (lf 119309428072601)) (lf 66524279136297) (lf 5704933395) (lf 69826572574767)) (node (node (lf 106113677893785) (lf 11274616839) (lf 106113677893785) (lf 106113677893785)) (lf 68723570810909) (lf 122610379350171) (lf 1876181))) (node (node (node (lf 11342651529) (lf 3227927) (lf 11342651529) (lf 11342651529)) (node (lf 58827831877675) (lf 105564391079976) (lf 58827831877675) (lf 58827831877675)) (lf 5570601027) (lf 13134568224772871192612)) (node (node (lf 46732801187861) (lf 3244363) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607917) (lf 138552693194836) (lf 132504104607917) (lf 132504104607917)) (lf 981897982156300482) (lf 130857723322570)) (node (node (lf 102815008776339) (lf 3383707) (lf 102815008776339) (lf 102815008776339)) (lf 106115288719529) (lf 12544200348022960848916) (lf 140203907735759)) (node (node (lf 1351717) (lf 15301640199) (lf 1351717) (lf 1351717)) (lf 139100905971885) (lf 16980353243) (lf 8255266875))) (node (node (node (lf 1417373) (lf 3211559) (lf 1417373) (lf 1417373)) (node (lf 1053944579064430763) (lf 14631206964) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125907840311491) (lf 13208364209916567142438)) (node (node (lf 47832447049751) (lf 3318163) (lf 47832447049751) (lf 47832447049751)) (node (lf 93089501971846011145191444) (lf 17047437438) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 14832738501) (lf 68726792429645)) (node (node (lf 10805813397) (lf 12080021509) (lf 10805813397) (lf 10805813397)) (lf 7084382990303170461848) (lf 12617996332616565440534) (lf 7584211053)) (node (node (lf 8412526037914533249156) (lf 11274616849) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 96114251527134608856825886) (lf 1576312102153994270) (lf 17114710206)))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 1597573) (lf 1597573)) (node (lf 127005875314855) (lf 15704342545) (lf 127005875314855) (lf 127005875314855)) (lf 9371806279240076607646) (lf 14967087313)) (node (node (lf 1187857) (lf 3359031) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 105565599039546) (lf 7449485359) (lf 7449485359)) (lf 15637995717) (lf 66528037642281)) (node (node (lf 84628054144109948558278664) (lf 3285391) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 101167352037526) (lf 139654620758136) (lf 101167352037526) (lf 101167352037526)) (lf 8781650092566125297862) (lf 9298240007368016167116)) (node (node (lf 12819095707) (lf 16107044869) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 16711885015) (lf 1007667))) (node (node (node (lf 1613957) (lf 3260685) (lf 1613957) (lf 1613957)) (node (lf 89464347826477860678565896) (lf 117657945423896) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115557171361) (lf 6778806307)) (node (node (lf 10134659219) (lf 3408193) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 128655746220096) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1044953874766004360) (lf 16175145129)) (node (node (lf 7969822186296669536392) (lf 3449251) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524816023605) (lf 48933972369477) (lf 69826438324303)) (node (node (lf 7084274890716363292816) (lf 12214255623) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187757) (lf 999920078253801626) (lf 2039929))) (node (node (node (lf 630801) (lf 3490073) (lf 630801) (lf 630801)) (node (lf 10994736874783114616866) (lf 125355600674856) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13624713411) (lf 15906676901)) (node (node (lf 99516339658901) (lf 3375445) (lf 99516339658901) (lf 99516339658901)) (node (lf 8855301943827497287824) (lf 126458199326806) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 5167996997) (lf 130857655943338)) (node (node (lf 837756402579759250) (lf 3178881) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614297257) (lf 14832804037) (lf 131407411994799)) (node (node (lf 29140078370853) (lf 15704342535) (lf 29140078370853) (lf 29140078370853)) (lf 1564735) (lf 121510733455517) (lf 14020088513050138345532))) (node (node (node (lf 253969) (lf 3408169) (lf 253969) (lf 253969)) (node (lf 4094042157) (lf 131953475846196) (lf 4094042157) (lf 4094042157)) (lf 8412670172895966150788) (lf 131407143297191)) (node (node (lf 100615582834835) (lf 3391845) (lf 100615582834835) (lf 100615582834835)) (node (lf 11363464594523139899412) (lf 136354743648356) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1695823) (lf 132507057873125)) (node (node (lf 14832345237) (lf 12482723845) (lf 14832345237) (lf 14832345237)) (lf 33539064487963) (lf 122609976533143) (lf 132507192107217)) (node (node (lf 30239321546787) (lf 12214255633) (lf 30239321546787) (lf 30239321546787)) (lf 140200686117051) (lf 17114587355) (lf 140203706269886)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 16643981329) (lf 127005875364007) (lf 127005875364007)) (lf 4362592289) (lf 14832836817)) (node (node (lf 663569) (lf 3506487) (lf 663569) (lf 663569)) (node (lf 7449468967) (lf 125356808634426) (lf 7449468967) (lf 7449468967)) (lf 15638143175) (lf 136905372803303)) (node (node (lf 84628054252200188107194376) (lf 3457393) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35737953558581) (lf 16174948559) (lf 9298240007367613317292)) (node (node (lf 14966841503) (lf 16912449541) (lf 14966841503) (lf 14966841503)) (lf 33539064504349) (lf 16711885013) (lf 1666398938913718322))) (node (node (node (lf 581639) (lf 3211535) (lf 581639) (lf 581639)) (node (lf 101716705222793) (lf 128653061865496) (lf 101716705222793) (lf 101716705222793)) (lf 869299194305118384) (lf 7181459523)) (node (node (lf 1220629) (lf 3490115) (lf 1220629) (lf 1220629)) (node (lf 91882494582086001678942224) (lf 139650862661696) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 113813212455107) (lf 61030211084331)) (node (node (lf 32437673631771) (lf 3187075) (lf 32437673631771) (lf 32437673631771)) (lf 35737953443865) (lf 46734814781461) (lf 110621361578709332567638062)) (node (node (lf 2886000675) (lf 12885426183) (lf 2886000675) (lf 2886000675)) (lf 103916399665309) (lf 122060489179290) (lf 16711884985))) (node (node (node (lf 368669) (lf 3277083) (lf 368669) (lf 368669)) (node (lf 129204227498147) (lf 136350717116456) (lf 129204227498147) (lf 129204227498147)) (lf 55531042021443) (lf 1892455)) (node (node (lf 7822230220957683957892) (lf 3490133) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187603) (lf 138552827412566) (lf 3557187603) (lf 3557187603)) (lf 7315497029) (lf 68726792478821)) (node (node (lf 4093911069) (lf 1106053) (lf 4093911069) (lf 4093911069)) (lf 136902151184565) (lf 48934106587207) (lf 140203773452463)) (node (node (lf 88253503491431971867082756) (lf 16643981319) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 69823350956087) (lf 16980353237) (lf 139104060407996))) (node (node (node (lf 647215) (lf 3244331) (lf 647215) (lf 647215)) (node (lf 11611234469) (lf 102266795671606) (lf 11611234469) (lf 11611234469)) (lf 12027664488512300269574) (lf 127558852591782)) (node (node (lf 118209782161559) (lf 3359079) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499191) (lf 131956831289446) (lf 1499191) (lf 1499191)) (lf 7449731143) (lf 139104127639781)) (node (node (lf 4228128799) (lf 14227767301) (lf 4228128799) (lf 4228128799)) (lf 94905178124558541550665770) (lf 999917878962077846) (lf 132507057856721)) (node (node (lf 30239724199971) (lf 12885426193) (lf 30239724199971) (lf 30239724199971)) (lf 140200686117039) (lf 14967038111) (lf 8523817073))))) (node (node (node (node (node (lf 286725) (lf 8389533761) (lf 286725) (lf 286725)) (node (lf 88859811120682653817520134) (lf 14362484822) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 140200551866543) (lf 122610245099679)) (node (node (lf 1302663) (lf 3195187) (lf 1302663) (lf 1302663)) (node (lf 15906250925) (lf 125356540198966) (lf 15906250925) (lf 15906250925)) (lf 15503843527) (lf 57731273498665)) (node (node (lf 6715326495144419672198) (lf 3539303) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437260579666835947542) (lf 136355146301546) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 16040730831) (lf 139104396091621)) (node (node (lf 6375596055) (lf 1785989) (lf 6375596055) (lf 6375596055)) (lf 103916399583387) (lf 66526426882073) (lf 1085498367919587504))) (node (node (node (lf 73733) (lf 3383707) (lf 73733) (lf 73733)) (node (lf 31338833174565) (lf 17046839422) (lf 31338833174565) (lf 31338833174565)) (lf 106115691421881) (lf 122060556402848)) (node (node (lf 1204243) (lf 3522875) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 138550948364346) (lf 16040468655) (lf 16040468655)) (lf 15637979273) (lf 15638257833)) (node (node (lf 101715094446217) (lf 3473779) (lf 101715094446217) (lf 101715094446217)) (lf 35737953558553) (lf 1974481) (lf 62129856897103)) (node (node (lf 106113677910169) (lf 1187975) (lf 106113677910169) (lf 106113677910169)) (lf 35738221977629) (lf 16711884953) (lf 2072805))) (node (node (node (lf 1122313) (lf 3522835) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123400) (lf 98967321215016) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1597507) (lf 13134568226422340206660)) (node (node (lf 29139004497941) (lf 3227975) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607919) (lf 128657088397396) (lf 132504104607919) (lf 132504104607919)) (lf 120410416439491) (lf 131407546245323)) (node (node (lf 102815008792731) (lf 3441021) (lf 102815008792731) (lf 102815008792731)) (lf 101717107974313) (lf 12544200349672429731908) (lf 140203907735783)) (node (node (lf 11476967587) (lf 14362402902) (lf 11476967587) (lf 11476967587)) (lf 139101174472885) (lf 1567320846287601692) (lf 8389615675))) (node (node (node (lf 1286277) (lf 3227941) (lf 1286277) (lf 1286277)) (node (lf 129205167022243) (lf 105565196386356) (lf 129205167022243) (lf 129205167022243)) (lf 14295802051) (lf 13208364209916567371846)) (node (node (lf 47830836387863) (lf 3490135) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959840787) (lf 16107913328) (lf 3959840787) (lf 3959840787)) (lf 15906480331) (lf 68727060930661)) (node (node (lf 10537361557) (lf 10201636888) (lf 10537361557) (lf 10537361557)) (lf 136902151184553) (lf 12617996333166656897046) (lf 9372026984762097385646)) (node (node (lf 125906229469349) (lf 17046757502) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705567) (lf 1826911) (lf 14093884496544365527102)))) (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127004935774371) (lf 15302008932) (lf 127004935774371) (lf 127004935774371)) (lf 7084410014100092207262) (lf 140202699579551)) (node (node (lf 1695903) (lf 3473717) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486564) (lf 136351656640566) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127008023109831) (lf 66528037642341)) (node (node (lf 1253401) (lf 3457387) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 138554572243056) (lf 105015642742935) (lf 105015642742935)) (lf 14966972615) (lf 139104396091565)) (node (node (lf 12819112095) (lf 15436128358) (lf 12819112095) (lf 12819112095)) (lf 855787295844155546) (lf 1777879) (lf 1085497268139327664))) (node (node (node (lf 1122437) (lf 3178765) (lf 1122437) (lf 1122437)) (node (lf 89464347826477860678582308) (lf 102264782405656) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115691389089) (lf 6913040483)) (node (node (lf 5570207763) (lf 3309885) (lf 5570207763) (lf 5570207763)) (node (lf 12819226791) (lf 14631305280) (lf 12819226791) (lf 12819226791)) (lf 1044949476048404616) (lf 15638241449)) (node (node (lf 6789122479188201341064) (lf 3375481) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136281) (lf 5839151171) (lf 69826438324327)) (node (node (lf 10805813401) (lf 11275395112) (lf 10805813401) (lf 10805813401)) (lf 95507501207548606221221916) (lf 121510733373595) (lf 1876149))) (node (node (node (lf 6198790635083801870468) (lf 3375385) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 58827831894059) (lf 116559507521576) (lf 58827831894059) (lf 58827831894059)) (lf 6644342851) (lf 13134568226422339960868)) (node (node (lf 86321931657363) (lf 3260747) (lf 86321931657363) (lf 86321931657363)) (node (lf 132504104607913) (lf 139652204838996) (lf 132504104607913) (lf 132504104607913)) (lf 1053955576194228418) (lf 130857723322538)) (node (node (lf 120407194820755) (lf 3408255) (lf 120407194820755) (lf 120407194820755)) (lf 106115288719513) (lf 12544200349672429617172) (lf 140203907735727)) (node (node (lf 29139809902627) (lf 15301927012) (lf 29139809902627) (lf 29139809902627)) (lf 7084401006900703232156) (lf 14832853149) (lf 2072701))) (node (node (node (lf 1679517) (lf 3227943) (lf 1679517) (lf 1679517)) (node (lf 1417261) (lf 125356405981236) (lf 1417261) (lf 1417261)) (lf 14295867589) (lf 13208364209366475784230)) (node (node (lf 84022336846697872777953286) (lf 3342687) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11363464596172608782372) (lf 126459138850916) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 15906480325) (lf 68726792429613)) (node (node (lf 12684894365) (lf 12080685108) (lf 12684894365) (lf 12684894365)) (lf 9150418326558640242840) (lf 122610110881991) (lf 7584194665)) (node (node (lf 8412526040113556504708) (lf 11275477032) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691405495) (lf 1576329145188204574) (lf 17114579134)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 100617059360931) (lf 15704662122) (lf 100617059360931) (lf 100617059360931)) (lf 1581121) (lf 14967087265)) (node (node (lf 139273) (lf 3408183) (lf 139273) (lf 139273)) (node (lf 3154468903) (lf 116560715481146) (lf 3154468903) (lf 3154468903)) (lf 13356277897) (lf 132506789404901)) (node (node (lf 84628054252200188107210772) (lf 3342703) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 855785096552431766) (lf 139654889193596) (lf 855785096552431766) (lf 855785096552431766)) (lf 1513254010252525584) (lf 9298240007368016167084)) (node (node (lf 14966579355) (lf 16107217008) (lf 14966579355) (lf 14966579355)) (lf 35738222026805) (lf 14564384921) (lf 811091))) (node (node (node (lf 73735) (lf 3293453) (lf 73735) (lf 73735)) (node (lf 128105521160359) (lf 14630977560) (lf 128105521160359) (lf 128105521160359)) (lf 106115557105825) (lf 7181492323)) (node (node (lf 10403094675) (lf 3440961) (lf 10403094675) (lf 10403094675)) (node (lf 1450033) (lf 131954281152576) (lf 1450033) (lf 1450033)) (lf 1663051) (lf 16712016041)) (node (node (lf 7969822190145161576584) (lf 3473785) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339638497305) (lf 48933972369429) (lf 69826438324271)) (node (node (lf 2617548835) (lf 12214919222) (lf 2617548835) (lf 2617548835)) (lf 106115557187741) (lf 122060556427418) (lf 1693419987324829752))) (node (node (node (lf 237573) (lf 3162395) (lf 237573) (lf 237573)) (node (lf 102816082665643) (lf 126455112319016) (lf 102816082665643) (lf 102816082665643)) (lf 13624729795) (lf 130307497435301)) (node (node (lf 117110136316053) (lf 3391829) (lf 117110136316053) (lf 117110136316053)) (node (lf 3691421747) (lf 128657222615126) (lf 3691421747) (lf 3691421747)) (lf 6241755211) (lf 1941613)) (node (node (lf 981871590655615122) (lf 57349) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297241) (lf 121510330671253) (lf 140203773485263)) (node (node (lf 55528357437477) (lf 15704580202) (lf 55528357437477) (lf 55528357437477)) (lf 35738356244535) (lf 139103053766861) (lf 16980484317))) (node (node (node (lf 385041) (lf 3457321) (lf 385041) (lf 385041)) (node (lf 4094009381) (lf 136351522422836) (lf 4094009381) (lf 4094009381)) (lf 1630279) (lf 130857454854342)) (node (node (lf 118207768879251) (lf 3424613) (lf 118207768879251) (lf 118207768879251)) (node (lf 11363464596172608667668) (lf 138553766936676) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5302214727) (lf 139104396091627)) (node (node (lf 14832607389) (lf 12483338298) (lf 14832607389) (lf 14832607389)) (lf 33539064422427) (lf 122060287959238) (lf 132507192107185)) (node (node (lf 56627600613411) (lf 12215001142) (lf 56627600613411) (lf 56627600613411)) (lf 106115691372719) (lf 14967070879) (lf 8523849849)))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 6715398561535624495238) (lf 16644186232) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738221944865) (lf 14832836769)) (node (node (lf 1187977) (lf 3522871) (lf 1187977) (lf 1187977)) (node (lf 7449600047) (lf 126456320278586) (lf 7449600047) (lf 7449600047)) (lf 14564253833) (lf 16175145191)) (node (node (lf 88520954929301) (lf 3482023) (lf 88520954929301) (lf 88520954929301)) (lf 31339772813353) (lf 16174948559) (lf 1957999)) (node (node (lf 8191210140627843104918) (lf 16912523388) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860085) (lf 14564368537) (lf 2072825))) (node (node (node (lf 1122439) (lf 3244303) (lf 1122439) (lf 1122439)) (node (lf 6789194545579406164104) (lf 131951596797976) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 869299194305118368) (lf 7181459491)) (node (node (lf 29138736029715) (lf 3178821) (lf 29138736029715) (lf 29138736029715)) (node (lf 91882494649641645491191824) (lf 117661971955796) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 120410416455883) (lf 59930565173291)) (node (node (lf 32437539397651) (lf 3219847) (lf 32437539397651) (lf 32437539397651)) (lf 66524816023593) (lf 51133264076869) (lf 132507192090855)) (node (node (lf 3422871587) (lf 12886007872) (lf 3422871587) (lf 3422871587)) (lf 139100906021037) (lf 1810525) (lf 136904835801273))) (node (node (node (lf 9887797121271134814212) (lf 3178785) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167038635) (lf 138549740404776) (lf 129205167038635) (lf 129205167038635)) (lf 55531042086981) (lf 57731273482279)) (node (node (lf 7822230220957885309060) (lf 3359063) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3959873587) (lf 139652339056726) (lf 3959873587) (lf 3959873587)) (lf 7315628109) (lf 59930565189709)) (node (node (lf 6241394717) (lf 139269) (lf 6241394717) (lf 6241394717)) (lf 101716973658265) (lf 52232775721031) (lf 9372026984762366017742)) (node (node (lf 88255274378863047984037892) (lf 16644104312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 34638576148527) (lf 14832803997) (lf 2089087))) (node (node (node (lf 9961593105864873607174) (lf 3260715) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12684992683) (lf 105565330604086) (lf 12684992683) (lf 12684992683)) (lf 13893165251) (lf 130857387475110)) (node (node (lf 100615985488019) (lf 3408231) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638307680279) (lf 136354877866086) (lf 34638307680279) (lf 34638307680279)) (lf 7449862223) (lf 130307900350669)) (node (node (lf 6375612447) (lf 14228168788) (lf 6375612447) (lf 6375612447)) (lf 94905178124558541550665754) (lf 122060220711062) (lf 132507057856689)) (node (node (lf 56628540137507) (lf 12886089792) (lf 56628540137507) (lf 56628540137507)) (lf 140200686117023) (lf 17114587343) (lf 8523817025))))) (node (node (node (node (node (lf 548869) (lf 8121098305) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 1785873) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 140200551866527) (lf 140202699612367)) (node (node (lf 1433735) (lf 3375413) (lf 1433735) (lf 1433735)) (node (lf 12684992677) (lf 126456051843126) (lf 12684992677) (lf 12684992677)) (lf 15503909063) (lf 66528037642343)) (node (node (lf 7895918115861830975622) (lf 3359083) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11437233557518980268054) (lf 138554169589866) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 13893198023) (lf 132507057823949)) (node (node (lf 6375858207) (lf 15301640197) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 66526426865689) (lf 8892402629997261095088))) (node (node (node (lf 172037) (lf 3178761) (lf 172037) (lf 172037)) (node (lf 22542605918217) (lf 92369177608216) (lf 22542605918217) (lf 22542605918217)) (lf 106115691421873) (lf 122060556337312)) (node (node (lf 1543675923) (lf 3178813) (lf 1543675923) (lf 1543675923)) (node (lf 11745452199) (lf 139650460008506) (lf 11745452199) (lf 11745452199)) (lf 15638143185) (lf 16175145189)) (node (node (lf 119309428007061) (lf 3506547) (lf 119309428007061) (lf 119309428007061)) (lf 66524816023607) (lf 5839167571) (lf 62129856897071)) (node (node (lf 10805829785) (lf 10200743943) (lf 10805829785) (lf 10805829785)) (lf 68723839311925) (lf 16711884953) (lf 2072789))) (node (node (node (lf 9739988966106397196292) (lf 3162391) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8560118009301034107016) (lf 100066832859176) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 4765294659) (lf 13134568226422340206628)) (node (node (lf 46731190542357) (lf 3162443) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751766697) (lf 131955623329876) (lf 106114751766697) (lf 106114751766697)) (lf 129207314800843) (lf 130307900137643)) (node (node (lf 120407194837147) (lf 3506557) (lf 120407194837147) (lf 120407194837147)) (lf 101717107974297) (lf 12544200349672429731860) (lf 132507192058063)) (node (node (lf 11476983971) (lf 1785863) (lf 11476983971) (lf 11476983971)) (lf 139101174472877) (lf 14832853205) (lf 8523833451))) (node (node (node (lf 1417349) (lf 3260709) (lf 1417349) (lf 1417349)) (node (lf 837765199746654370) (lf 116560312827956) (lf 837765199746654370) (lf 837765199746654370)) (lf 15369543875) (lf 13208364209916567371814)) (node (node (lf 47832447000599) (lf 3277149) (lf 47832447000599) (lf 47832447000599)) (node (lf 92484965266054652776169490) (lf 16644784248) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 14027432133) (lf 62129722662989)) (node (node (lf 12684861595) (lf 11274616837) (lf 12684861595) (lf 12684861595)) (lf 136902151184537) (lf 12617969311018801217558) (lf 9372022478413690945710)) (node (node (lf 6641602578041397330052) (lf 10200743953) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216672815) (lf 69825364418639) (lf 140203773386943)))) (node (node (node (node (lf 1204357) (lf 3195139) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 15435874321) (lf 100617059377319) (lf 100617059377319)) (lf 9371810785588751483038) (lf 9371950412022486253726)) (node (node (lf 1695919) (lf 3506485) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 138550679928886) (lf 1433647) (lf 1433647)) (lf 8486466157489704943750) (lf 62129454227497)) (node (node (lf 31338296188951) (lf 3309933) (lf 31338296188951) (lf 31338296188951)) (node (lf 104465954168998) (lf 139654083887216) (lf 104465954168998) (lf 104465954168998)) (lf 16040714439) (lf 139104127590605)) (node (node (lf 14966595743) (lf 15704342533) (lf 14966595743) (lf 14966595743)) (lf 103366643761306) (lf 16711885015) (lf 1007715))) (node (node (node (lf 1220741) (lf 3195149) (lf 1220741) (lf 1220741)) (node (lf 89464347826474012186542088) (lf 105563317338136) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 106115691323553) (lf 7181475939)) (node (node (lf 1812127763) (lf 3277119) (lf 1812127763) (lf 1812127763)) (node (lf 16040452263) (lf 125357211287616) (lf 16040452263) (lf 16040452263)) (lf 1044953874094915720) (lf 16712081641)) (node (node (lf 7969714099905612644488) (lf 3408249) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953542185) (lf 5839151123) (lf 61030076833871)) (node (node (lf 12953329821) (lf 12080021511) (lf 12953329821) (lf 12953329821)) (lf 95509714830349899919622172) (lf 122610245001371) (lf 1745077))) (node (node (node (lf 237585) (lf 3408153) (lf 237585) (lf 237585)) (node (lf 58827831861283) (lf 117659019165736) (lf 58827831861283) (lf 58827831861283)) (lf 97322144410151951708749891) (lf 15638241477)) (node (node (lf 99516071190675) (lf 3342667) (lf 99516071190675) (lf 99516071190675)) (node (lf 7084346957107568115856) (lf 14631485526) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1053962173398221003) (lf 1071986469458493610)) (node (node (lf 120409073901723) (lf 3441023) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184567) (lf 14832836821) (lf 140203773485287)) (node (node (lf 55528088969251) (lf 15435874311) (lf 55528088969251) (lf 55528088969251)) (lf 9298010295745849426076) (lf 121510733455565) (lf 8389501021))) (node (node (node (lf 1679533) (lf 3309863) (lf 1679533) (lf 1679533)) (node (lf 3020251173) (lf 126455917625396) (lf 3020251173) (lf 3020251173)) (lf 15369609413) (lf 131407277777063)) (node (node (lf 84023517546408279781031942) (lf 3514795) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11363464596172608782356) (lf 128658162139236) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 15906611405) (lf 110016382146554406048989228)) (node (node (lf 14832378013) (lf 12214255621) (lf 14832378013) (lf 14832378013)) (lf 9150449853405299277976) (lf 122610110881943) (lf 111225344864161882050265136)) (node (node (lf 8412526040113757855876) (lf 12080021521) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691405487) (lf 14967070935) (lf 140203706269886)))) (node (node (node (node (lf 1335431) (lf 3326211) (lf 1335431) (lf 1335431)) (node (lf 127005338427555) (lf 16107044881) (lf 127005338427555) (lf 127005338427555)) (lf 35738356260913) (lf 14967054497)) (node (node (lf 270353) (lf 3424567) (lf 270353) (lf 270353)) (node (lf 4228243499) (lf 117660227125306) (lf 4228243499) (lf 4228243499)) (lf 15638077639) (lf 136904835916005)) (node (node (lf 84628054252196339615170568) (lf 3408241) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 104465886920854) (lf 14027448525) (lf 8855504637150434525356)) (node (node (lf 12819095703) (lf 16643981317) (lf 12819095703) (lf 12819095703)) (lf 68723839311931) (lf 136903762043033) (lf 811059))) (node (node (node (lf 188423) (lf 3326221) (lf 188423) (lf 188423)) (node (lf 128104984289445) (lf 125354526933016) (lf 128104984289445) (lf 128104984289445)) (lf 106115288670369) (lf 6913024067)) (node (node (lf 10403111059) (lf 3473729) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446953) (lf 136352327729216) (lf 62126769446953) (lf 62126769446953)) (lf 1486230763086635074) (lf 9150666052579048063144)) (node (node (lf 7969822190145161560200) (lf 3506553) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279119913) (lf 51132995625029) (lf 69826438291535)) (node (node (lf 2885984291) (lf 12482723847) (lf 2885984291) (lf 2885984291)) (lf 139101174472891) (lf 999920078253801626) (lf 16712016089))) (node (node (node (lf 368645) (lf 3195163) (lf 368645) (lf 368645)) (node (lf 129204361732267) (lf 128654135607336) (lf 129204361732267) (lf 129204361732267)) (lf 111063963566275) (lf 15369543845)) (node (node (lf 6641530511650192507012) (lf 3424597) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959857203) (lf 131955757547606) (lf 3959857203) (lf 3959857203)) (lf 7315497035) (lf 62129722712165)) (node (node (lf 1286173) (lf 1105925) (lf 1286173) (lf 1286173)) (lf 106115288703145) (lf 990910679573102740) (lf 140203773485231)) (node (node (lf 55528894308389) (lf 16107044871) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956091) (lf 139103053766813) (lf 16980484285))) (node (node (node (lf 647185) (lf 3522857) (lf 647185) (lf 647185)) (node (lf 7315365933) (lf 138550545711156) (lf 7315365933) (lf 7315365933)) (lf 56630687883331) (lf 130857454854310)) (node (node (lf 100615985504407) (lf 3457381) (lf 100615985504407) (lf 100615985504407)) (node (lf 103915996881045) (lf 139653278580836) (lf 103915996881045) (lf 103915996881045)) (lf 6375989323) (lf 132507057873101)) (node (node (lf 1302559) (lf 12885426181) (lf 1302559) (lf 1302559)) (lf 34638576115755) (lf 122060287959190) (lf 132507192074417)) (node (node (lf 56628003282983) (lf 12482723857) (lf 56628003282983) (lf 56628003282983)) (lf 106115691372703) (lf 14967038159) (lf 8523849841)))) (node (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 8486285992611741450374) (lf 16912449553) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 4362575905) (lf 14832771233)) (node (node (lf 1319057) (lf 3359035) (lf 1319057) (lf 1319057)) (node (lf 11879702699) (lf 128655343566906) (lf 11879702699) (lf 11879702699)) (lf 15638077637) (lf 132506789404841)) (node (node (lf 101715631349911) (lf 3359091) (lf 101715631349911) (lf 101715631349911)) (lf 31339772813337) (lf 1712333) (lf 62129856929895)) (node (node (lf 1318945) (lf 17046683653) (lf 1318945) (lf 1318945)) (lf 68723570860077) (lf 14564368537) (lf 2040037))) (node (node (node (lf 1237127) (lf 3260687) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034123428) (lf 136349643374616) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 869299194305052832) (lf 1876069)) (node (node (lf 46730922074131) (lf 3195205) (lf 46730922074131) (lf 46730922074131)) (node (lf 106114751783085) (lf 14631469140) (lf 106114751783085) (lf 106114751783085)) (lf 120410282221763) (lf 109412288176133265261609034)) (node (node (lf 32437673615379) (lf 3375485) (lf 32437673615379) (lf 32437673615379)) (lf 66524816023577) (lf 51133264076821) (lf 140203907735787)) (node (node (lf 6644129827) (lf 14227767303) (lf 6644129827) (lf 6644129827)) (lf 139100906021021) (lf 68725718556749) (lf 136904768684216))) (node (node (node (lf 1286289) (lf 3211553) (lf 1286289) (lf 1286289)) (node (lf 102816082649251) (lf 139649252048936) (lf 102816082649251) (lf 102816082649251)) (lf 11953868503918561476612) (lf 61029942616103)) (node (node (lf 1237015) (lf 3408215) (lf 1237015) (lf 1237015)) (node (lf 3691405347) (lf 15302606948) (lf 3691405347) (lf 3691405347)) (lf 14027432139) (lf 59930565189677)) (node (node (lf 4093878293) (lf 1187845) (lf 4093878293) (lf 4093878293)) (lf 136901614280873) (lf 52232641470487) (lf 9372026984762366017710)) (node (node (lf 99517145063587) (lf 16912449543) (lf 99517145063587) (lf 99517145063587)) (lf 34638576148511) (lf 16980353229) (lf 8523735135))) (node (node (node (lf 1302673) (lf 3309867) (lf 1302673) (lf 1302673)) (node (lf 15906218155) (lf 116560447045686) (lf 15906218155) (lf 15906218155)) (lf 14430036163) (lf 1908841)) (node (node (lf 118208171532435) (lf 3424615) (lf 118208171532435) (lf 118208171532435)) (node (lf 30239992635415) (lf 138553901154406) (lf 30239992635415) (lf 30239992635415)) (lf 14027448523) (lf 130307900350637)) (node (node (lf 2080595991) (lf 14362001413) (lf 2080595991) (lf 2080595991)) (lf 94905178115550791936065562) (lf 1777753) (lf 132507057660081)) (node (node (lf 56628540203047) (lf 14227767313) (lf 56628540203047) (lf 56628540203047)) (lf 105015911309487) (lf 17114587295) (lf 8523751489))))) (node (node (node (node (node (lf 548883) (lf 1729450434685173824) (lf 548883) (lf 548883)) (node (lf 96218610196643) (lf 1786001) (lf 96218610196643) (lf 96218610196643)) (lf 140200551833775) (lf 140202699612319)) (node (node (lf 1695879) (lf 3391797) (lf 1695879) (lf 1695879)) (node (lf 15906218149) (lf 128655075131446) (lf 15906218149) (lf 15906218149)) (lf 127007486173379) (lf 62129454243881)) (node (node (lf 7896026205551489900678) (lf 3391851) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11437260579666835849238) (lf 139653681234026) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14966972619) (lf 132507057823917)) (node (node (lf 10805829787) (lf 15301910628) (lf 10805829787) (lf 10805829787)) (lf 104466222637226) (lf 14564384981) (lf 1085498367919390896))) (node (node (node (lf 303109) (lf 3211529) (lf 303109) (lf 303109)) (node (lf 57727112241189) (lf 98966247473176) (lf 57727112241189) (lf 57727112241189)) (lf 106115691421857) (lf 122060287901856)) (node (node (lf 1812111379) (lf 3195197) (lf 1812111379) (lf 1812111379)) (node (lf 12819226795) (lf 116561118134336) (lf 12819226795) (lf 12819226795)) (lf 1044953874766020804) (lf 132506789388457)) (node (node (lf 101715631349897) (lf 3539315) (lf 101715631349897) (lf 101715631349897)) (lf 31339772715033) (lf 5704933443) (lf 69826572574799)) (node (node (lf 12953329823) (lf 10201653272) (lf 12953329823) (lf 12953329823)) (lf 68723570810925) (lf 122610379350219) (lf 2072757))) (node (node (node (lf 9740061023700435124228) (lf 3211543) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1400875) (lf 102265856147496) (lf 1400875) (lf 1400875)) (lf 5033730115) (lf 13134550210374361710628)) (node (node (lf 46732801155093) (lf 3195211) (lf 46732801155093) (lf 46732801155093)) (node (lf 132503030833321) (lf 136353669906516) (lf 132503030833321) (lf 132503030833321)) (lf 129207314768067) (lf 131407411765419)) (node (node (lf 120409073885339) (lf 3359103) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297269) (lf 12544182333624451366932) (lf 132507192058031)) (node (node (lf 93469629776035) (lf 1785991) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472861) (lf 14832853197) (lf 8523833403))) (node (node (node (lf 1679493) (lf 3326245) (lf 1679493) (lf 1679493)) (node (lf 1053937981860438178) (lf 117659824472116) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747289283) (lf 13208337187768711561254)) (node (node (lf 47832446984211) (lf 3277151) (lf 47832446984211) (lf 47832446984211)) (node (lf 1482805) (lf 16913219708) (lf 1482805) (lf 1482805)) (lf 15906513101) (lf 62129722662957)) (node (node (lf 14832345243) (lf 11275378728) (lf 14832345243) (lf 14832345243)) (lf 136901614182553) (lf 12617996333166656798742) (lf 1974385)) (node (node (lf 8412490009117514285188) (lf 10201735192) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 69823216672799) (lf 69825364418591) (lf 17114710238)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 15436226662) (lf 127005338443943) (lf 127005338443943)) (lf 9371810785588483047582) (lf 14967087321)) (node (node (lf 927837191354318982) (lf 3522869) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288719399) (lf 139650191573046) (lf 3288719399) (lf 3288719399)) (lf 14027382981) (lf 66527500738601)) (node (node (lf 48930482233367) (lf 3342701) (lf 48930482233367) (lf 48930482233367)) (node (lf 104465954168982) (lf 138555109113976) (lf 104465954168982) (lf 104465954168982)) (lf 16040845519) (lf 139104127590573)) (node (node (lf 10671579287) (lf 15704563818) (lf 10671579287) (lf 10671579287)) (lf 104466155389082) (lf 14564384921) (lf 1007699))) (node (node (node (lf 1351813) (lf 3244301) (lf 1351813) (lf 1351813)) (node (lf 89464347826477860678582280) (lf 116558433779736) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115557171377) (lf 6778806339)) (node (node (lf 82814444134824463330082835) (lf 3350935) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16040583343) (lf 126456722931776) (lf 16040583343) (lf 16040583343)) (lf 1044953874766020744) (lf 136905372803241)) (node (node (lf 7969822190145161576596) (lf 3424633) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953542169) (lf 1744981) (lf 61030076833839)) (node (node (lf 12953329817) (lf 12080701492) (lf 12953329817) (lf 12953329817)) (lf 106115557187765) (lf 122060556427466) (lf 1135043460841767092))) (node (node (node (lf 368657) (lf 3473689) (lf 368657) (lf 368657)) (node (lf 10994520702001000833058) (lf 14631108648) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13356277955) (lf 128108474179749)) (node (node (lf 117108257235091) (lf 3178833) (lf 117108257235091) (lf 117108257235091)) (node (lf 8855234388183685070992) (lf 125358687682646) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1679437) (lf 129758144315562)) (node (node (lf 120409073868947) (lf 3473791) (lf 120409073868947) (lf 120409073868947)) (lf 101717107875993) (lf 14564368581) (lf 131407411994831)) (node (node (lf 55528894275619) (lf 15436144742) (lf 55528894275619) (lf 55528894275619)) (lf 9298023808193998979228) (lf 139103053766869) (lf 8389500989))) (node (node (node (lf 918828892453732484) (lf 3375401) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 4094009387) (lf 128654940913716) (lf 4094009387) (lf 4094009387)) (lf 125908377247941) (lf 128108608413863)) (node (node (lf 87421443301523) (lf 3375461) (lf 87421443301523) (lf 87421443301523)) (node (lf 11363446580124630417428) (lf 131956697071716) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8707854109071898132676) (lf 110016824881924623630434348)) (node (node (lf 12684861589) (lf 12214902838) (lf 12684861589) (lf 12684861589)) (lf 1531963) (lf 119311441649815) (lf 132507192107241)) (node (node (lf 1368103) (lf 12080783412) (lf 1368103) (lf 1368103)) (lf 106115691405471) (lf 14967070927) (lf 140203706269886)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 16107315312) (lf 127005875298467) (lf 127005875298467)) (lf 35738356162593) (lf 14966988961)) (node (node (lf 401425) (lf 3473719) (lf 401425) (lf 401425)) (node (lf 4228243495) (lf 14631256122) (lf 4228243495) (lf 4228243495)) (lf 14027382921) (lf 15638257893)) (node (node (lf 84628054252200188107210760) (lf 3441009) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1515577) (lf 1712335) (lf 9298226494919463764140)) (node (node (lf 14966579351) (lf 16644087928) (lf 14966579351) (lf 14966579351)) (lf 33539064504365) (lf 1777877) (lf 679987))) (node (node (node (lf 319495) (lf 3162383) (lf 319495) (lf 319495)) (node (lf 128105521160357) (lf 126454038577176) (lf 128105521160357) (lf 128105521160357)) (lf 7121298999747529801888) (lf 6913024035)) (node (node (lf 84672462880915) (lf 3547567) (lf 84672462880915) (lf 84672462880915)) (node (lf 91880723694654925561987088) (lf 138551351017536) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1486246156383649867) (lf 1925227)) (node (node (lf 1269787) (lf 3539321) (lf 1269787) (lf 1269787)) (lf 66524279119897) (lf 51132995624981) (lf 69826438291503)) (node (node (lf 3422855203) (lf 12483354682) (lf 3422855203) (lf 3422855203)) (lf 103916399665325) (lf 120960977551514) (lf 16712016057))) (node (node (node (lf 630789) (lf 3244315) (lf 630789) (lf 630789)) (node (lf 102815948431523) (lf 131952670539816) (lf 102815948431523) (lf 102815948431523)) (lf 1613893) (lf 1062977070777794724)) (node (node (lf 7822122132367603810436) (lf 3473749) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3557187619) (lf 136353804124246) (lf 3557187619) (lf 3557187619)) (lf 6241755205) (lf 68727060930667)) (node (node (lf 1946378261) (lf 1089543) (lf 1946378261) (lf 1946378261)) (lf 106115288703129) (lf 1761367) (lf 140203773452495)) (node (node (lf 55528894341157) (lf 16107233392) (lf 55528894341157) (lf 55528894341157)) (lf 35738356211743) (lf 14832804045) (lf 16980353213))) (node (node (node (lf 385055) (lf 3195179) (lf 385055) (lf 385055)) (node (lf 11879686315) (lf 139650057355316) (lf 11879686315) (lf 11879686315)) (lf 56630687948871) (lf 1071984270166769830)) (node (node (lf 118208171548823) (lf 3539301) (lf 118208171548823) (lf 118208171548823)) (node (lf 846777897163456660) (lf 128658296356966) (lf 846777897163456660) (lf 846777897163456660)) (lf 6375989319) (lf 132507057873069)) (node (node (lf 2214846487) (lf 12885991488) (lf 2214846487) (lf 2214846487)) (lf 32439015923739) (lf 118761685827734) (lf 132507191877809)) (node (node (lf 56628540153895) (lf 12483436602) (lf 56628540153895) (lf 56628540153895)) (lf 140200686117047) (lf 17114587351) (lf 8523849793)))) (node (node (node (node (lf 873787397950718084) (lf 3514795) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8486322024707295297670) (lf 16912621692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 4362477601) (lf 122060556402896)) (node (node (lf 1450129) (lf 3391803) (lf 1450129) (lf 1450129)) (node (lf 11879702695) (lf 131953878499386) (lf 11879702695) (lf 11879702695)) (lf 14027366537) (lf 16712016103)) (node (node (lf 119307817394327) (lf 3391859) (lf 119307817394327) (lf 119307817394327)) (lf 66524279136309) (lf 16174948557) (lf 69826572574827)) (node (node (lf 10625473221738958618640) (lf 17046741118) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723570860061) (lf 2040025) (lf 2040021))) (node (node (node (lf 1368199) (lf 3326223) (lf 1368199) (lf 1368199)) (node (lf 8560081976655523119240) (lf 138548666662936) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 869299194036617376) (lf 57731139018789)) (node (node (lf 46731190509587) (lf 3342661) (lf 46731190509587) (lf 46731190509587)) (node (lf 106114751783081) (lf 125358553464916) (lf 106114751783081) (lf 106114751783081)) (lf 129206375243971) (lf 109412288176133265261609002)) (node (node (lf 10404224882845128286226) (lf 3391869) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279021593) (lf 48933972254741) (lf 132507192090831)) (node (node (lf 87650737709102135901454371) (lf 14228185172) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557138605) (lf 68725718556701) (lf 8523849851))) (node (node (node (lf 1417361) (lf 3391779) (lf 1417361) (lf 1417361)) (node (lf 129204361715875) (lf 100067638165556) (lf 129204361715875) (lf 129204361715875)) (lf 11953940561512599404548) (lf 57731273252903)) (node (node (lf 47830433718291) (lf 3424599) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691405331) (lf 15436824678) (lf 3691405331) (lf 3691405331)) (lf 13758980293) (lf 68726792478797)) (node (node (lf 6241624093) (lf 1089553) (lf 6241624093) (lf 6241624093)) (lf 136901614280857) (lf 47834326425623) (lf 8855513644349823500462)) (node (node (lf 99517413531813) (lf 16912539772) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705591) (lf 16980353181) (lf 8523735103))) (node (node (node (lf 1433745) (lf 3211569) (lf 1433745) (lf 1433745)) (node (lf 11879686309) (lf 117659958689846) (lf 11879686309) (lf 11879686309)) (lf 15503777987) (lf 62129454243941)) (node (node (lf 118209782145171) (lf 3457383) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638307581975) (lf 139653412798566) (lf 34638307581975) (lf 34638307581975)) (lf 14027448519) (lf 139104127639757)) (node (node (lf 6375596059) (lf 14362386518) (lf 6375596059) (lf 6375596059)) (lf 105016045559979) (lf 66526426882133) (lf 132506789224625)) (node (node (lf 88858040197222780681601030) (lf 14228267092) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 105015911309471) (lf 122610245099727) (lf 8389599345))))))
set_option maxRecDepth 524288 in
private def p2461640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7bc43d8bcb932a0d441884ba7898e16e243dc96d12ca07bc3d9892d1032221c43d488f8b8a16ca43dc027004a2f5c188896906922e9a1b9c821111d0bfe0be80530002254c5dc837312fa0814087810d01ba0bf417f8bed132a2f4c0f78bcb10f52fc616582429797009c012865d0f4225a417788850b22208c2ba89470bc61f8c5e54bef8e861f9a5f6c67d12ca07bc5f48beb975e26225f4c67d033a1a143408991130a2f344ba8be585962f925f3c3c500dd2f964ae89550042162c29187890c4e18a43c585f50bf21c14383808f00de0abc0b9843c979b06742c58bcc86e705f4029800112a60dcc5dc4be3804e00943d9892d1282221c1774bd786860c421b9c97d03de043c08680dd05fa0dcc5eb899497c3207c46c4bdf8a8e23d647a891b11ad2f4e3c78029004e00945e987a112f225a42a382ef17bb23645edc8ed11192f664a088d297af21ec0148027004a1e743d0898512d218ac177864717ab2d7c4454bd38b0e2f462ba85ed13012f3e3fd899c979b148c3fd8627179717dc4ce4bc9900a26420f1c2ef12d20d540f1823c978f24ac5ccc949128d0dce4be81ef004e00941b989890f6624b440c888705de25a45cc8bb38f5626125ccc62b083f00a40138647082f2ddc3d943478c0215ea174c62b0c8d08160f7810f021a05f406e8029004e00941748205083e03944b68b99132a0d1c4b48bb3082e1e3c3c882ef111a207c46c854717871e7c4bc483992e21f0c4cc441789e207bc1a38969033a014c4ad8027004a00044a9841712e204fc42a8311062a203c1a683d1080220e44ba899d00f60a645e189471046221417983a517912f0e3f185e30ffa1fdc4c089911332172428d8624882f0d1c4b4841705aa2214411889d178e25d41c98bc306f12f1e1a6831097670d1c4b48bc7176625d44b88393082e0b544428823113a2f0c1bc87c317931e6c4cc4bc387a20c525d8c7eb0be226025ccc96d0cfa07bc4ae89550d221a244c889890cf219d424187430e8e023c4ce831507ea1fec4ba486b925221aa20fc20502fa014c000895312fa2ee40f7841f132a07dc43dcb991311107e3448bb11311081617481ef021e04340be80dd004e0094011887b01ca25b420f8995068e25a4102823110e220644438311069a2e9e4ba841d883a0bca20bc347176a25a2102c96d03de014c4ad80030002254c1478bc9040a105c5d34bab86f2106e411889c882f0d1c4b484f1178e25d420d8bb312e20b5420b8bab0f1a1e3c41188db11f22eea5d9cbc30629105e2788bc712ea106c20b834712d20b545d5894917652f260298001176d2f1e4ae8955069a0c4c1fa83f3011d107e087810d004e008c20f8231178b21cc40e8376978725744aa83ff07fa023a5e0c05312b600040a08bbf90a62ef6405885b034121ee0be80530002254c43d8bb8976b0b54013802505dd2ece159819d113a0de41c8841b12ea0d342204bad804e00944438ba985de2e925d3c07b176a20e25d2c7a112d121ee086810f03de07dc20f8bac86ef24cc3d943738052009c0128ba9090a24b45d3881912f2234c47885470f26191c5d242e983de0a4c20f8bb303ee0ba43418689130a1e744ca42e992da05f443d837306ee043c08680dd004e0094011823110e221cc40c881d110e24cc1744bbb88ee158427d8662977303b45da88469767107c0be829300a6000c0008953176608145dbc869176b203c42a8140976726240f7810f021a03944be8bad176319f45d7c4850cf12eb64be8989004e008c1188873103a24cc5d448c3907624a44614ba997322ea220fc17d00a6000420f81409757009c012888512560ba61748969068e2ea63d9899497370d045cd4ba78b1215da5d2c9850d2e19e25d1c7430f112e862c585f70c4d2e7e3d98b9d96ea221a5cdc3c30881107e429880b083d0d1e1a38310883f216c029895b083e06825ccc4850d3e19e243dc05500a6000c000813f049e2164488887a972f0b541cd82ea972b0b4c18d81f705de199c4428b93929223e25c8c62b0c8922ee22384d1096a117c462893911752e062868b80971f098c3684b8d8c5a1b5435f4b8b855e2e263a2808e970f1cec3684b858c5a1b6435e4b83929224125c0c2af011d2dfe271827d00dd2df618c867f0f1a0ad40fb81d50cca08ac47c894910dd2dee3ab87e696f31d243f34b7791e22dd64a0892c96e703a40738b6a96e30c043328b6f912e2db648d88fe96d707ec0fe8b27964e002a5b4c5090fcd2d9e1c481990b652d960a785b296c70fbc1c44b6188b2190a5afc81d11e92d76072830296b707dc1804b558ac615145aa88da96b3181c302808e96af206444382ec96ab208c4684b3b8016075c59d4b538ba601ba5a8c3bd16692d3e36586d10512138c0374b4d8b2615da5a5c2ab038d2d263aa8753011d2d1e41c882d80b6203c4164b458e3a19925a1c80900152d0626386ce967f032459ec00b1677016c404893910552ce64a48890966f1a2c3224b358e021bfc0374b33898a2cc630285ae965f0ebc1c44b2d890a15ca595c47b1653130c22a4b2780f6203449d8838964b20e403d4b23923a25244954b2188a21b2258fc33114f52c76560868515892c6e58c8a7b0662297a58cc31f064a298a58bcb1715e22bec33f8b08962f2c5c575868515dd2c5e340868b15f12c560a8800d00dd) (ReplayFast.packedGroup 6 0x208443a400181ba009c0128023026e000c000879110a603944b6810f12ea0dc409f8995067a0464426884f10a2206440e881f110e21cc49a82ef0f6625a43fd899d108a2fe44b2413f826e043c4ba8ba5027d0dc65e18852827f1e440128023027d0006001817d01ba214c072896d17860dc4000899485d300a401382e880032fec4ba8001066e25a45e4c55d07ee26743f987a713312e2e384878a83c71c143c5400197f625d409b802500460464426884f10322074443887303c625945c58969176a2f244b8839100022f943f9899c97170d044ae8955004e008c2ae831107e60fd40f7808f045a08a433e86890d220acc4c489910a362e2c3c441e38046009408c8851103e24d44268819110e0d240f18969176a2fb44b84bb98e122ee20f1cbd70f6608440f1898897fb0fdc2ae4bfb804a008c19e8119109a2064469885510022ef44bc4bf98cfa009c01186890d2226244c887430cea07bc11482b317ef148c3c4484592ba25545eb8343041a2114187437181ba000c42980e512da2f0c1b88317174a25d45f6897110de208c48e87a112d20ccc16a89650f3a1e7c188898512f2084429289890c561e625fac72117e718ac3314be98c56199a437c8d110dd2e961978ba4883318ac390867f0cc90dc609b8025004604644268819110e1e844b48bc907220dc45f4899c86e3008c01281190f4225a45e4884d1032221c013841912ea0d345f6897106e20bba5f6c3eb061d2fae108867497d32f944b8837117512f9620083889787160c2c08bc313292f8e5df887097a712143394bc9804e0094011811905e62f344264bad8556023a429cbc912f904fe08c884d10322eb2000c05500a6000409f885310162f3e45283ac979b25044434bc981ba2f225e5c58b0ae92f262c58bd0978b17b42ba4ba9804e00945d44bc18a461ac41658788977f25044784bbd8f4a26625dcc70b00dd2ede4768850976712142bc4bb18e5619aa5a4c81b125d254e49c8852919716342ba470f8bee1faa001c17d00062f02087c10f07ee0fac4ce87c712e1043e4ae8955021e26643e187bf130225c44ce838f0fd60c541528b58821f25744aa807912e21f1c3e4899d131a26043f487eb0eaa2d62086c6e30cfe2e42001c003021e043401380250e1e26543cd89990f4225a446583a505e5232e446881f11b221be5e188558052009417f470f8e1e000c072896d12ba25543fd899d080e21162048845011d211e3a4851b0f0d21162fd8b7917911c3e5d8899d0ff6265420cc79b0fee266217fc5250a8d080e40e887281db1e644428949123901e61da838880af1c3c037400380ae25f40be80530002254c001807917720f440be813701ba014c4ad800101da26741ef8bbf027d03b60ce886e80f325f406e80790406267203cc17d00a600044a983d507b204fc07688551276211a001c05712fa000c087810d02fa014c4ad800112a601e44c4841905fe03b45de884485ff26541e8819d026e03744ae89551196259417f867d0d22264424286730e8e1d1404785f90335232e4ca897507a2067409b886f133a0f7c3fc87f312e226444cc83b5059610f217dc7430fd101e64ca83d10006043c08680dd083225d403c896505f625b41a4830e90f70b2c21f42fb821a043c001899500f2259406e841905f625d44ca819d10f625a45f1867d0d0a1a044c88be5130921ee4ba83d1033a0d5443d899d07be25c41d7843a90f70f440ce813710df26044ae89550c0216cc2dc857b03361fc422984e10a0a2d24265480f928224fa02bc057132a000c086817d00a600044a9880f177121a6108831084071634101480f974a009c01282d305de0c0432ecb391109196e40c88fa80af25f4001810f021a05f406e80530002254c02b8bb88abb0d04187441f8a46189a101c5f70ae901e634482fe80af015c4b2805312b60004101882311220c0416d813f10a6202c42d82ff0d1201e217fc02700462f14116420392ba2554013802310de08b433e86910d1226444c484850ce61d1c3a2808f1302180c2bd405780a6256c00080570f2a0b4c16d8969027e214c405885b040601e64c480790341080e5d98681083d078e3408bb280af0674180889110462214495805703c6262403c8975041e009c01282ef12d20d54101899d0fe61fe44cc8991078608161658440840725744aa82030c12182c047420392ba25542bd848b0ce2023c1fd87ee83c72fa43d940578f6619f402b8bea80f32f3c2fb880517de264202bc7b30cfa009c01286850d0226444c2805712ea0b2c0f140578d0a2f344c84003821e043406e820505fe039443d805700061e443c7867d12da25940f78029004e00945eb896905de22144468823103e236c46c854712f201e42b084730cbe19e44c44079826e178c447898080af25b44b281ef07a20c4c1a4841912e9000e06e820505fe03944b6896503de2f2c06e820505fe03944b68965000607bc5eb8315062225a41a482d512ea25c42008bce80070374086810f040a0bfc072887b12da25940f7817d01ba014c0138025000600044a98bd712d20bbc4428823120a24744a38057176e080a02bc17d12ba255402b8053000a000c00089530cb619743428799132215744c081410fc6215442c899d101e204c43488cb03fe01e41468293096a2d6436087e70e7a263243dc96d12ca)) (q (ReplayFast.packedGroup 6 0x300e16a89f6974b18b4050809b1722191c36a8457142e1ac42554ba3836e1e6c50d880b0ff627ea4a3c79b14361e8c5058ba50cfa1a2c50b89470142027c5d14ba58f46282c3d389ef0f36286c1988a13013e026c3d9892b125a208c40c889111e230340e481d5180627ac5d2807f00be07bc105821104ce27cc18083d107a60e1c4fb4c0d8c5a028404f86450da61b5450b869b0f15300e16989f3013e026c0e481d513d608445d2c6a3047d25160db879b1436202c4fd8945128f1fec5114945836e1e9c405805f00ba0f2c3eb8a07120a0e042f885b2920b17c43f5480b836e1e944ff87a314161e9c4f7879b143615f450989a112ba028404f8091010201fc48283910fae1f541da89f70f920b5460189451446202c19a89eb0ff2285c3c587870d3a1d92405c62d0f6624ac49688231032247444388f10f320bb417585290a4e14e406481cf03ae002c32188090db6202c415c82b00b525163e4862d128e1fa41fb8c0f13e6247418f8823125625124a3c2d5013e0274606892d1032221c4a383d11749303660683f7128a0c7c4f94c0d813e027421f83170f65300e050809f0cfa1a2c608494785aa1f2404f809d110e227c1bd8137128e2e9621f831705da0bac06381d513ce0d844f549478fca16cc5034905942606dc3d18a0b0c5a1e944ff87a713de1e6c50d857d013e027460683d11806110418b8c131046224447c891d128e30644968819182e0fc41fb8c0f13ee27cc38d87e505aa0c0c482879901ba2e9429284730af6280a60bca130f36286c050809f013a020403f8a230ff2285c60b869b141e1d9439587870fc61f4c60dc5e30c49305e050809f013a305a60cc3d10f46282c3cd8a1b0142027c04e894514461fe43d98a170cfa305e3c587890fa61c6c3128c158bc61f8a609c3170afa2214468892b0f661a3c4f5858b0b420d2450189e713e6149406382d305de18fc2a349458142027c3d9867d0d021a2c4a24c038f8a1f246018a22981f0fc43f389f705aa1e6450385250c02280a5d2c62d0142027c36986d5142e1e2c3a1867d0cc6283a482c88713e618b448e89ef13ee0b5450387990a4a280c4828891013e026c03e86bd0966164c4f380c7063a0c0417781ef03920dac11f84991749303604f809d0879302e1f8843c98131494063854497bf1a8c19f89ea836f06dc2cf8a1a96872f7c321493f8142027449f8624928b285c5d18a0e927f17c4503481b90162d0a0dbc1b7014202743128a1f0a9b281c2f88c0c84e717b450341b79426287c3e0857d1342257404885bb0a9a27fc2cf8a1b0b16168450189e70a4a251460589ef0f56282c31686d91036150c2a2845b08b2031405e8c09125624b44118819123a23c449f87990c8a1f440db82731679302604f809d0f6620043f9831706563022603cc0713e5206e04f809d11a6206c46a4c0b9816031c602cc0f126925165098a1f0f82028404f867d180a1eac4f789450da61b5c608c78b142d301633e809f14162ed43458a16928b30140638945181f2f842a24c0d8fe6288a605c09f013a1ecc18b8331063e1fcc604c9fb13e6288c603c3f7087d301604f809d100227ec3e887f307220e6c511843d18070fc44fb4c01818e0bb240dc819103624b44a187d110020e444fd87b3062e1102462c93911892ffe22884df08e12fee315862d15f61cec58141e38a42078a5f3c3c717cd2fe63a382150ce92f961a4830c97af06b42ef862297a31f9c3f583fb1701214e2458852979313b403785df0e2d2f0e2748470977b1d1c3c44bb580be018405087170f152e962dc85af0af602d42ea815096eb06240ca843c96a717545a9495b8a1213f43c4495587ee1faa473c361035e04ca46fc5a10c4d22b62418672914f2dd43d9489d8e8e2e22102c1af040921d6069859b025d21ce3c582a30f0121be10382408af317d4240857890a71d14339484d91de1c8441189470fc5211633e86a90d3e014a41ec73d0fcd20764a488ee883b24c446f43719292236a174cb9311dd014e174898880030374000899510a603944b68053066e0cf44b48bc912e90ba6174898480ab20f448888ac80a7214c072896d00022654071837101ba25744aa841d12ea014c4ce83f700aa1ecc3f587e90bfa17ec047874b0eb22644342898880ab0fdc2ae8969004e0094011892d126624d440c881d103e221c439885105e604641c8819d061e0c541a481ef12ca08a4159843c80a70154029895b004e009401187f313321e9c4b48bbd12f2215446988d91032207c426888d02320bcc5da81a1075a217449d88a6883b214c000899506e2009c0128023100226643d389690f4a25e442a88d311b2206440f884d111a107408c483f8de617243ec483987ee1c3a410c35510f5205e1aa8204902701ec40b883e8bd320f440988e70bd100061b880dd108a03944b680010f4225a44108317065e20e2000c0dd00022114072896d10ea0c5c1b88ba512ea2fb44b8886f104622743d089690f360b54187899907a22ea61cd837a90eb2114072837101ba20864b687a112d220844ba834d17da25c43cf82d512f22ea45ee885490431e844b48027004a1e7c3cd89791332208442a484f86e60bca41cc9750f362fb441c484592fa16344be80dd17a1208646c83a5103e2234179470588e615ea09fc14f071d043e382806e8007) (q (ReplayFast.packedGroup 6 0x1acc3de4c9b86920c341068bed137e27fc64d8acb193b1fa43f5850f032e023a64dc34919331fe43f98ac515920b2c1da8438992f07bc06e83128e270e3c1c38165169d043e383810e8e231c440368712918324e44604c9584220c32649c2db07be0dea648c06b00d21c52647c5dd0bbe01ba646c06b00da0f2a645c3f501ea0c3a644c321190f0b6c642c3d30601247e48f879896e318cc5b84c8383ee31943314bad807e2eb2640c74b08061fa263fc60916f131f6160874b0f1131ee4e3808e98f310243f54c7785aa0b4c53c4c7383aa31cc6014c7593b6023a4a3c62b0c5a2bda40cc947103230f241bc939106d31ce5ea82ea98e311442654c6f8cc60ba43214c6d8f3220642b04c6b85aa0baa634c54311ea191a633c401062931965b7830098c7250c3e84c618cfe190a62fc3910fa1235649888d498bb028404e862691e724c44794bfd8c561a0c5fe4c5998b2280a62dc6330e5609ca44dc8b71135316602e80a1013a315e2c5862697b7006c24481030af524662b0866311c32db447048d992362462469c8d917b60bb2453c8a711a5315636a8c5098a71a943c54c518c5a1912627c30316e60c0241dc83b00f5017e19e832b066e27ec4f9805f13dd31363a187ef87ee1fba60fc01b029e307a625ca130e7a1e1a02ecc4500b931263a1873d141e18cc5094c478d361a94507862b141531162e28a06974718ac5d14c3f8ec61b22619c71d0c66198a603c2d305d530162398c32980707545c8481d903a22425fec1d50c8d2f7e3cd8a1a97371b4c32148c3918601ea4d1c0c705dd09ce0fb866480bb09cc02e465b83ee1e64332865b123d23f64a688239262225240fc93111f9183e177853f0c8d041e07c834b026501862c280c7180a1eca02fc09f013a2e6a02ec08100fa0174511860d0c1e172402f8a1f0fe6286a02ec06100ba041c2f885e0903323744a0891e820f27fc50185bb013a026c307810700be207c50d89fb0afe268c411892d1032234c61680b9025a279c06387a713dd208e3fd88011446208c50f49a3813a026c18b833d0266279a411c0a1013e1ecc33e8805142e1e243c587430e06283c3408a0a903f27fc501805f143615fc08385e30b76027c04e806100ba268c4f3882317be17c45aa85e10f662ff44f780c7188a30b407288d913e6207c1fb888d087a0e441da8c0305d92ff633e80a1013e02741e18441087a0d543f289eb0f1230fa5efc08100fa288c30685c917bd208e2bf8525013e0274495892d1046206446d88d3187a30b44f980c713de0d045fe844114460f0c5efc7f3143d2d5604f809d062e0cac60349a38afe1494050809d013604cc0968317017230b446888d31046206446d892d0ac21ecc239867d095d017e50189ff0136041c04e89a30266279c2c085250bc616ec04f806100be01743d0879b13de287c2f080c70be230b451188d11046236c61e89f30fee27ec2208bed0799268e0838a0313fe178c2dd809d013601744b087a116aa279c09680d90036268c050809b00c225843ce84710961268e050809b0102268c03089610d5211c434f848d09512d563d089ef062e14942c080c7185a234446c8823103e236c4468c3d13e60d341a889fb13d61e6c3ce8a1f14160e940ea82f28ad311cc254410781ba27fc50185250bc616ec050809d0136041c4f78569143615fc2b18c4511b602e4063882313ce234449581350a860c5c22b8c4a8ad327fc2dd85e3020e27bc06e8a030a4a15a44f38581018e2d522b4c9ef013a026c02e89610ad203c41a980d9026915a606e89ff14061494050809d013601f44d1806112c227cc08482d30032006c05880b5026a0c5c1b3836513d627ec5ef8899103e238c2b48473095e1aa423884a897bf01fc02f8305060607dc1e883d907a6283c51189f70fd20e3c3a68266820f311c08387a11435041e06e8a030a4a028404e809b00fa268c2bf856311b6208c468892b0a86115c5ef8107026a0c5c6254bdf88ae280c2bf8c49003603c44f380a1013602044d184b1095219f42468bdf0f65312e3d9867d0961312604e809b00fa268c0828109068a04d2623c0dd140602e43d08a1b0afe31162928b549887158c620c371125530fe3488a16987b03942b14c3b9046236c2b14c3198620bb261cc39105d530de2f88624986b14942a14c338e36198a618c371110930be38d87e6985b14942a24c2b925a1eca614cb770c89309e3408b238f322c8c3d94c25842e19ea611c2170cf1308626585ae983f132c2dc4c1d8e56198a60cc2db0605305e395866498270d042204c118a56206a606c0e5174b0f4c1814ba383ee199a5a3c5270a522cf24d0c62d0db6116c321495d84e61892048c9a112ba024405e80c51679251e3e482db0f3125161aa89ee91f318b436a868b0c85203649d880c91e32d1c03d480b85a60c0a26ac6c10d7e135425a42ff818e0bfa0dbc57d1426028404f809b036e1e6c3d387a3143627bc505862d101627ec1988945128e283c34087b3125624b4411881911f2221c4788ba3144630344f58805142e2e940e486b10f1208fc38d81ef0cc9303e2e48a06974b028404f8b91174a1b4c24c878a981b1a0431680a1013e01f402e81d517221b4c36a8a170f0e1f6438d866503de07dc4f98c0d13ee10041c487eb062a02d42d48152981b0cc416a839305d5) (ReplayFast.packedGroup 6 0x25ac48f491d92c62472488c98b122123b64c388ec91c7259c47148c792e6231a457c983115d01e61f58078811f2584047403b805600ea4a4c02f196d012e015804a8047024c01140478126011a011c0330045011e0198046811f25640474017802e023a00ac015011d004e009808e803f275c00f49419386007a49dc9bf003d24c64dd801e925326cc00f492793be007a492c9db003d248e4f1801e9243274c00f491f935e007a48ec9a7003d24464e7801e91db272c00f48e39356007a463c9b7003d22be4e3801e810b021400f40838106007a020c041003d00fe01f801e807700ec00f4087810e007a01ec03d003d016e457805a801722bc0054881915e2202433c8af10cd2056488881490cb2444432481192522042431c92910c521264948848905324a441442e592760b9245cc93b118d21de49d887690c324ec43048439262210a45bc941123d06fe4a081be913f250444f484192922102057c8b7015d228e45b88a2889b23b4226483191da20c2441c8ed11c51e66493879890bf24943cc484392421e62420c91d0f3120d64918798889b22e422642e591060b920dfc85f037d02be42180ae90632104057405b906a016a417c82f00b52056418805a8017205400548119022002a02ac72100a931be3158c6e96e700d45b94b6b806e2daa030c33700c12f6e00b8bda97a301045e84bb5813e2ed25d8c633176132ee1b38cc299170d9c65d4c038696322a45dc68318050aee04b82ba8573025c15c41a1812a06820cfc095033d0ade04b82b683b3009c0ec41db804e076a075c03501d5080601b820083ff00dc0ff4479807211e222fc02908bd144e01488ba88bb00a422e40458132144a011c0230089011e0118046970b1f045c24cb784f232fa5e1c03117851236020848c81ab00b406a40d7805a035a06cc02d01b10b3e04f82ce859b027c16642d1813e0b420d8c09d0361012e01d804a970301045c04103807a040a082c03d0209086e01f821a821300f408440db805a036a0f6c02f03d9087e01f821e843b00fc10e4471806211c20f5c02f03d5079e01781e683d300bc0f441e5805e0792638c4df18e12ffe0188bfe9953160c61e4b8980da0f3a497c0490265227626285ae912b1454254417982f226fc4ff83ed07de023c44a8cb70596227434e878909fe19ca44ac17907d629f41f88acb137e27fc1f683ef011e0f445608cb7059632a418b836306c210ac1aa8423158e28bc53287f305a62b2428d8b8912622254497830301ca2aec2fa86250c4e177c2be8ccf0f652e263f98ac9199a27fc4bd894d17122ee437985df158618943e28c1497131fcc5c48ac8999b1c6c39587870de62b0a654ccb7059605e41f88acb13fe25ec6548ccd158e1fcc56483b517722e22667c9ff12f619f43408cc5021e2afa666c3b3035a1102654c3631951332e26286c8999306a42204cc78a1e14043c44cc58f06140c3c54cb782f20fc45658ac50ff21fd4563879b159132c6262874f0d912c7602484ae917b1314288480d8086090a391c31d16b905e60bc872305962b1445e880d158d22f634587ff117a2afa406c1790cfa0d8c653472382f219f44068abf0f3a2b1c58e89bf13fe32c456587f90fe61c8c5624cb1963a26fc4ff87e90eae1d6465b480d963a05e433e89bf13fe32ac563868b158a0bec4068aca963b2b040bc8cb10f3a2b1c58e8cc515961fcc45e4cc5937e27fc3f4874b0e9232de3f585fd011d32c60bc8abf0d0232ac563491b8f3a2afa485c91b121532be242858b094d32b6024813499570d8c6554ca18d8a16da444c9311111241e4a08906993b058421d4c9b83260e225c4c7d90b922af25acc5210c4925e637a86f700dd20de12d838680f720dc03d493984fa099a14dc29b05320c0247fc0c307520bb2474c797060917a62f4807a91b71414364483380b623a441948918f06139c3c4480d8fe61c8e56483b5087a148c5fb81a7177a2e220bcc221193629f4391831706c62b1c1b08a2f06aa29940bc8acb13fe25ec4068ac505961ac43f98ac919660ed45dc8851835a10f2406c221193629f4391831706c62b1c1b08a2f06aa29940bc87f9159505e61698c9d1962160c07287b3126624ac49a891b129223b447f889111b62144182817906052026406800a82f303944df89fd12f226f44ff87e90fd6178c61e85670a5614b455e8b590eb22b041f4847700162dac40481791272045c4128046993b1c6c3f44c9984c20e1a45ec7a31591221e49d88bc8e471c8c15f8cab158e26fc4ff8c9915961fa43f585fd196d1c8e64d8a7d1942327451780e5087210fc1c883af033a2994169831d19562b1c2c187b3125a24ac49a8941129223b4443889110a20bac1828723039232ba655c6b3194d327666082bf1956330c56389bf13fe32746564cc38d6616943de4cc1835e10fa65fc1c303d532f60e28386997701242d281328e47010c0248a2f01ca0cac08b43e983f618dc33240558e461c9403d805507d132e61318386996f143c0474cb589ce12a2650cca1158e32c46564cb38a461e2a658c70f157532be0f7823a9943328455d4cad99322b2a655c049035e16840994ca582c20e2264dc34919362b1c6528ac519531abc653c59f0f7932961a48bed061a326c56389ff137e083464e8acb0f36328e3fa8ac899431acc2c887bc993f)))) (q (q (ReplayFast.packedGroup 6 0x16843114e2b841a0fcc18943a183ae0e841754e2984c21b2a713c00d001e00444574e259002249a711c3d9060138663478e189c4315c43134e1f931635342428771095538762e288ae9c370fdc17d4e19866a0754316864511de23dc5af884106e624cc17785330f653836015802f1c19385e29184b09c2b06640c9838a9c2717ec5bc4e118fd21fac3a587491c1f17f40474e0d85960912705c7f3124d38262dc88ae9c0f1d2c3a4808e9bf70044007800d1bf5381633986790e8e086a701c62f0c62206a6e9c1f71ba5356e016802b1ab538063fa801e9bff06743124c318a4a16040638c31187937f62e488ae9bf7181c4574df98c0a22ba6fbc3f10fd537d633380e31a1937ce6a981d7039e37c60648def88b6116459e4ded8a0e16da6f5c191081537a630088ae98a3075c62846fb8dfa1bec037471780d601a438b48e18aca23843334de78d5a12c26f2c47508ee2c9a6f1c89b0f31362629285811b11378629184ae9bbf113c2464ddd8a4618a26edc8fb0cc937662c08c089baf0c0c5abcb57112537561c4827b071d0156169867f0c5622ec4cd81f711de0e945c98b390cca0c14180818100a9374e5c986649ba30a4c0dc824e92730e241c682a71271373e1d2832d03aa373a62ac62d1b3e31526e7c8f3111219143ca82ea9b9b06340d84dcb9b3e190a6e4c5b30b7205cc270806e9677073c59d4dc78c620b5c45b4bdd85da2f742a24dc5831e040a14bc303052e0c126e1c0bb05b20bb25a2c633168937062f1861e9b7f005400b803c9b7b06bc09a4dbb8e7619d2503cbd51ac9260e2e48a071306323a6dcc5210c5136de164843c9b6b0b243c34d998bda36625cecb9d05d936ce2bf8d269b631a2c5284daf818e04526d6c79f123536ae0dc822a8a7b02b469340eb8a4a030429e80ea9b5316fc2de8d029b4f06bc3114c01865e30026d2c5251495368e3468c5583aa31526d0c5f90bea34726cfcb5f10691c36369864a845b00cc01b89c903aa08b202bc70d00ad367669981d5141131760d7834b0875017662e809d014201743144107835e163c0834d9997ae17246c98d990b65366e26487189b33069c0a880b51789365e01c80350ac908c6118822d051e0aea6cac633116d364e2e485ed0c45355616a83991aa9364622d86e50c95363e36a86429b1b0cd41968ab49b1726bc56e4d89818e151a6c3c58b1659361633187930ac103ae07585629b0707dc67746378c6e07cc3324d818c7220426bfc333180135f629585609af714942b04d798b222cb26bbc505099535ce6b985ae9aeb2c0c3168af09ae7064c2db4d71843219ea6b7c163016603526b6c39905d935ae0e582ee87c30f8c1f08b249ad31bac4d34d0785b6341a4f7c9ef0026005c00a891e9acf0d2c68440ad82fa02b40a04d658c561a0c32345c18b8220544724d63802a238a6b0c01512490296052852d0ac5357e164878a9abb1cac57d4d5b81f204c26accac70f522bc26abc1cb16792eae5d588849aab03241784d538a5203042a24d5196da20d26a7ca6f0e3e29c26a6c69b17a5352e45c8b249a9318c431788089a8f149c29488089a8b07141324d4390ae05026a0c023045934fe2928ada9a7b2ae41e98a8e9a77234c6164d39908223bc3224d3796be19122ffcd35042e15ec2ff8d1c9a6b085c2458d1c9a67024c04b823085230a4414c822a9a63150c22588b69a5f1f642d98d2d872204dc1bd4d2b8b2212c2694c5270c72210a693c5250ac5349629288429a470b541cc8d2181920bb268fc18d0879347600b8013007d192e0ea864a9a37141c6384d198e7619ca68bc335072f0b541cb4d1585de14e63c985390c8d2d1e0e581d1168d344e32e89ae9a23149c294881a921f031c51246ef8dde016c48741bf849a06fa506ca0d139a23c2687c0f90ae934360fa81f3164d342e38187809a1303e41874397872e07441754d0787be0c0a682c3650095340e1f183e111e131ee5038c7a88bf117c00588be9a03226c1804cff8c5618b456f874d15c133f616a88b699f7204442b4cf98f8e2ba267bc62b15bd33d667a833b0662290a67aca49066a298a679ccf306520cd452f4cf394860c7c52249af872626ba678c7c7152d33be16d83008d9b09543664ced8a02142c2574ceb84c61c4a674c0e50acd339e6738a45067e28a2673c32b06522892672ca870db22a0a671c19302a5338657a868f14b9337e15482ad038d337610a867a99b7098c4bc86ca99b3023428386d11356099266bc69b0ce533563e187c11539334e020803d0aed3346285848c999f1f045704c178c66305a666c3d507be29ea639cc7319872c1c36c8af4997f1c7435e4cb783260542639cb0713c62bd25fac9470db2190a5d1c92111da278e316864293a7274c58086d915dd277e57a8a5d15fe2e8c54749db8f861efc55249d788d612a2348c68d0d222bc24e9c6d70dc62bb24e7ca3301ca2a024e5c0ff061d271e3e18a9693870b3c14189bf84ee1b2a4ddc06b02a126de020803f0cf5157e45b86670abe0c1238cc6c913561c620f2c1c303c926ce0ea8b96935f0b5419681d505d526ae364827d0da1079613c81e4934f074c5c8499b8d0631ca4acc67f17e9007e4c9801e928325fc4a0493b92f624ea498c977126124a64b78928924f266c4934925932e2492491c99f124524864c78920923f) (ReplayFast.packedGroup 6 0x19d44c54c098022003c006802f12ee23943fb892691cb1e6c03343d785a60c641eb80e9060507460e88d5687470e8c69043cb8bf61f9a033c011001e0034492802f12ee019c4c387a31c49019e173802f12fe0044007800d124a25dc03280630c7a1ebc40287fb1326267c60483cb00cd170e40a88e50b8525fe4b989630022003c006859b1c3a25fa610c02d005600340988135031204224bfc031005a15524b9c02f0022003c0068973124a0b9c4bb806500c60044007800d100a1fec4008993133e249c4bf8c0907952e765ce87b29813384c640808f080a37ea4bfc011001e0034033c8af0be2172400880670fb21f9c37987491841234e063858111a630224b9c96f12e625fc07282d3005e25dc18c8011001e00343cd879f124e25ec1d280c70b02167c61882ed0bc622345f08bb71812044c2dd819d0c4525ce0178977001a003c008879b124e200c4c987318d5a387a017c011001e003401789971c9e003c0068011005e265c3988e4a92c31ab47004731805e265c398879d130d22ae0fb8dda8e6300bc4cb8961133e1cc44b183650022003c00685a51c02229635687bc8e6325bc007800d002200bc4cb87a1123e25844cf873113161a7c018802b0fea264c2cf8e168e631fd44c9873112ce0d8c3578e0c8e6318ac063831d05a607540fb868305de222c4428b6d167219943ef8300805f25844cf8011001e0034017896b0f4e382a1d6c21b0cf500be017896f12c2267c008800f001a25cc1d68e0a88971cc403d43ad8022003c00688e31c660c7c169836f08260044007800d0d1e07543f98927076a112c45287f9132638843d9892d12662efc5e6820305de0bac0ae83ad04e209d411588bb18a207bc4c589210022019c379873b0fb21b242e484c90a0a19ea225c31f05a600340078011124e075434787f9132638843d9892d177e2f3422582ef11560baa710c7a512f616144b181af1c41112e0ea895700422efc5e6864b0c8a0bbc22586311c4d22ae0ae800d001e0044493841312be255c0108275075a22ac41984d90c8e18c43178e2790361e94060897a92e725844cf87f312e503861f380e10605387e018802b0a46162c2584973844225bc18f82d3005e25844cf8011001e003449383b512e624743fc89930f4a25ec71385c9018e16144af89570022003c010800d0fb21e8c36986f3130e263c3e2862d1caa14944a08e1f0f6624b449a8bbf179a2edc628864513420bb40e78d471a22209c728882a9c3f00c4015867d0d02387a72ac85f0f3222dc5f08373125a151c177863f0f65394602381590231390e063858512be0084030854702be135c454c3ad102a22a2719c7a3130d25ce1b0802f076a00b4015800d035e36f421d812b0b1e0fbc084402f92de25844b98e431ca200bc4b18e3312ce0d842d08dbc9c77226c49b87b29c6700340078011124e1e8c4c3802f12c6267c49287a7123e0c7c72981af07be0b6c3478e331c421ecc4958b390606037471d4e21806200b40158011001e00342be857f025a25042918e210951394e0068011001e38fe3d2893a805f0044007800d124a249c017899e9c670044007800d124a267c3fc801e805f0cac007800d00221e9c48f83df05b600c401587a30f4a261c4bd8585018e1fe44c9802f0602224c44d8bd9179a24dc17787b30cfa1a0431f898b0a8e148c25584851c6500be015802f03de394c1778bcd125a1ecc33e868f1c7d394e0f7802b005e07544b382cb0d6208fa728c00d001e00447218e4f8f36249a721c97312c225bc721896b1c9e1e844cb4e4f92c21fcc4cf4e43933e0044007800d1c8639263f989249c87390c1cd899f07be0b6c008800f001a39242c685990b4625fc4bd891d1c9b03940638dd69c93267c1ef8011001e00347248e010022003c006836311c60d9448e8e4305b61edc3ce89871366221459c83030602037407281ef03ee25044c5857510a619d42fc8747011d39263de86ad1c91392e3cf893a9c93267c008800f001a38026dec02d005636f2721c02d00560c5c18e831f12c6265c2d18dbc9bf3111c25a496192c2390c008800f001a1fa41fc83fb1bf2023a721c9610fcd390621586228757205445483aa9c7f259c165823e9c63181c3f54dfb8bfa1faa62ac68d18a925864b08dfb1bd30fec3f5496192c21d2c7218de88d0f1a1c71f4e09908224aa6f4c96f12c21d2c15483f90eb20a8c1568755131e37a47208e091c613906008800f001a1f043e489271c92231a718c96f0022003c006801f130e244433f8633005600bc7208e3f116e24944b3892d1c6208ec3d2831706c225ec3d98585123937a6008800d001e1fac6f4893b0f3e1e9471889249bd30044007800d0a4a37a2718c011001e0034718801e9c870044007800d1c86007a724c3f11c8f0ed41c34e458afa1eca721c011001e003472187a3124d390e3ff879d132d3826008800f001a0b6c70483f1118d390633f802b005e38fc4b383630d6609024b0c08f0a1e25843f54e098022003c00682db05a6231c4b58b15875e0e1a4b0c08f00ce0194284850f12c2018c1f88b150022003c0068e089c7f1c74319865a9c7b0a8c1674e3b805a00ac0d785a1025938e62bf8c2c9c6f057c0ae8c2c9c6b0044007800d0c5a18ac490874d131538ce292897e9bd337a44a04e318ffe249a717c1af1c5b)) (q (ReplayFast.packedGroup 6 0x37b42d9491d93ce005400b801312392dfe169831906012d4e5688d83152911162228d7c801b00346e44b51801a36825a7c00d1b7d015e00680568df7003437d4b3b801a34d259ac00d1a3917fe00685fe936f003466d499f801a33aa042c00d0109020e0068082807b003401e4087801a021a01fc00d007d265e0068cd2808300340204993801a26da087c00d021d263e0068c8e8e2700343894979801a25e24c5c00d1791261e0068bb892ff00345f3497b801a2d4a4bbc00d16fd01be006806e92e700345a74967801a2cd24afc00d16a1255e2dd891f98f6028404e8c3680ab0c6c02a48e39be630b22a3c16502a112de3fc8922889b116c22c8b3a85232eec23a84b7089904b6291869b0955044e2b284f70ac500c65c889a70061041e0fa82910cc9023e071856302f6044a031c56312e6044a018c1cd167900be292854703aa008422c82ef05e61e5416c8e370c8a204413a882e805b0d241f58c948057075c2e14021839e0b5c177401186920c4a007c0e502250036006800f002200bc4b3899f025a24946ab87fb132624c460d800f001a0044031812d124a355c4c985230056041c2ab88e300423944668897e8043003c006801100c604b449287a7123e385c4c3802b12221a0401683350f6624b45df88bb03aa359426c8bcd17b2041c4af80210b2e16844bd891d018e116417782f312ae38dc13a882a8057018c4c5802f020e259c4cf8063005a385c4c3803100560044007800d1aae1fec4c989310a461a6c3d384ab0962247c24185970b4225ec48e8525066e031c4bb87470e7619c4047898f07ea18b43e283151caa063c16a8079118d25de007800d0022018c4b3899f0ff624c43d3891f005600c46ab89930a4612c42d0891d066e385c4c3802d17ee1e0416586d30de6238c4c7868f03aa18b461487b292cf018c4c5802f0022003c0068d5712ce264c707893092cf355c4c987fb133e384c6ca8e10825b1e6c031c011001e0034493806312ee20044cb859f001a003c008892700c625dc40089971006264c018802b1cad018e006800f0022249c0178063133e1fcc3fa89971326042e1a680658b3e2292031c02f0022003c0068065003e355c4cb834d0f42018a032ce0f005d018e01783f7020e155c0328063001a0c3c09683cd087631740c48104820f0044007800d128200bc008800f001a041c00f8d57132e1e6c49388030fea398a083c02f0022003c006810b1262041c4b38c1b86923832398c101061d041e008800d001e042c1108731124a306c083899e9837003c008800d021624c401785f707ee308460d8e070fd9041e008800d001e00ac0178931020e247419f8e17130e1a3c01687f3124e1ecc3d387a5125a247c4bd8bbf17b22f340ea80c705de0bcc3ca879705aa191413a8e429843003c008800d021624c401785f71899042e008800f001a042c49388010e62265a4b1c6af0f79042e610870f1c263652016c02f0022003c006857d0216258c6de89251c1625046ad834b12ee200440287fb124e264c4cf802d1ca5382e008800f001a36f4492857f1276394c49388011c4e24c26dec10b12c615f40178011001e00341a987bd0f36249c6de86ad12ee3486401801e821715f40178011001e00340858e6512f616042c28941132e3964398801f1a4224c43cd89270fea382a690c011001e003400f84130ffa267c2fb870f0fce34843a98d949ccb39943cf89969ccb003400780110f4a249c017858310021fcc4a08e639c1624c2713c02f0022003c006879f124a160c4b1834b1c4d38a63a88e289cc31d343f44e5f831e041272ec7710c49396e34e8bea9cb31a7c018802b090a16442564e519c2e00c40158e509caf148c6f34e51895212b429186b49c970e4c71ac2d51335306e017800f0112040460d4e0d8d623832719c1a7087d389e2cd8dbc92af255c01082d905ae206a6cacd95005d389628d8780825b00bc20087e9061a1fac156812c9c4314942b24e178022003c00687a30f3a249c4928e171c3f1ffc00f4e1d8b5e143c3644e178022003c006879d124a1e8c493802f10021fcc498899f1c1f0fdc7084e0b9072267a6fec34b01f22fb26edc0f90b1e2f126cac4070812023a6abc02f0022003c00688050ff224c44cf895507ee04b42fe85f70fd20ab4186831506960412690c02f00c61f9c3f582af0ebe102428181b10c4d3406155821c9837087418a4c09834e18820ddc1bb03660baa16fc2df0a5222da4b9c19d183525ae3e08d94825b17ec70740678b0230f2016c011001e00342c2857f12c6250401685f7025900be033896b005e25dc008800f001a1e9c3d0892710022492472c82f10c6076a033c97312c600bc4bb8011001e0034033894111ca249c604899f0bee00b44018993025b381c3f3402d8b1e00b401581a501ee04b2671c79903ee3402610c99f0ff6262e3cd8996840321ac100497f9bfa187a4b7c2af081d019e033879b1812267c173802f00ca018c008800f001a249c1e7896f12fe1f0c3e088c7124222bc2f887e70fd61d4c3aa8405011d25be017897712de018c008800f001a0f441e988c70fd60e242f88ce292ff00bc4bb83a500ce30244cf8011001e00344b989630aae168c610836711c625fc4bd852512de0b4c18c880313261ab43ce898703aa0bac4428b3910820c043158e3503de) (q (ReplayFast.packedGroup 6 0x1fd45318a7106c621ea713c7a10f3629d43cf879d1c4e29dc3fb87f514c639c45384e73977e2f6432187cd0a8539c602e86ad0a46167c452861f06ca0d8c737c04b1bce12bc736c44f178539ae21586269cd31ab47354e2780ba1e7c3d08a650a4a1e6c53a879d14d61fac3f382af1cd229c4371880314c60fec1fb83f117a227bc52f8a610eae140c3a987c305b629b44a38a6f0d0e19fc5218e271b9539ae2cf84a69cd30abc38d87a10f3629d43ce8a6b107a1d0c3a4894714de27bc3e08405032210245308a5f05b620d44858b85096616e45344e6794c20b6c52f4e6589c2132a5d2c3191749398e54f8a99148e2a6c4fa8a79136a015272fca9903aa291a72cc5b90b5e059c0a84e57816a0542729c05d0fd636443f34c6180ba004c5a744978c563182249c493092e13ba619cd5118653946106830c9c9b017413087129c97101c7084e438c1238ae3a987e69c231d543f44e0f855e1d7a627c4810ae52df602e879b15fa1e74579862b0f4229d43cf8ac91b8a2b642928e1107a2383c3f3871b055e2df45c08e0d09e21d4c3a48503160a2c2c36a867f189e2a341fb8401156e2a8c16a87c9190a372c52d8e2788ae167c35984a6989f19fc3158a1d13ba26641698899147e168c31381af156e0c6471388ef17262ce43318475189d389e6d18c8b9976296a44cc2d30a4a03940638581063a2d74449889917b22edc44185450b76018a5bece0f0fce1c6c1e8879b1b8a2b643d08a750f3e2b243ce8af30f620fec20481950316101455b8b35154631dc18c839316fa393451f4b5796ae2d725bec5250b46189c315852319162c2c52d8b7d1c2f03b44d74e0f8f36383a708c79b0fd6383e2f88ae69c1b017400a80170026249a6f2c48d1bbf12b425784e508e13716387805d0b1a17dc2ba87e70ae636460ca8b809b072b3c5548ad5149a0e94371832d133535a602482449a8b01241214d0d855a287a628c1010ae9287e02e8a1e97bf0c8c5ef4a0d85a628325fac6b717e91d7636e8c508eb71d6c046875c81d7031c075444d804e113266cc0391bc92d1e0138b46986300dc6864a0d863a30c24c4c9891419324e3168d82990b0cb47254c5f8d1a36424d3c683134d31662878cd8983b18cc60e4c4b8d0635a2624c7471909311e3e38c92988b0d247154c3b854a351260cc0b51b89302e25684ff0961244602e80150026005c4884c0780ba00540098017126122b64568bac976b02d472f4bad80ba004c00b801513252d560cb8314966b2a343cd8a8a944701745d64a1f802a2cd250dc1c908ae195a50bc92d179a31aa509c2db0609283e1ef8cee94170c6460340bb81760bba4ffc401061927ee07c8345062127de00d815093e7031c18e82ec93d70f645bf49e7863607543258bd518d525760e181e692af098c365494584120c3248fc3d3183120661ad859d01a632b202ac6e300a91c8e1f887e88b331494470454d85a60c12289c3f717c9035616987228143006c06a409f9bce377c257409d8c561992048c1ed038d0206373882a80ff091412181c103d501f614c8b2480bf00640a8405d813a02444ff805f143e01fc03e808100ba166450d87f3123e288a04ec091188a27fa04dc1810ac5024604885a100b9024602f8a1f013e30ec50d87ff0fe6285c5118091141e1a6c3a18bf68123279c02f8a1f1876286c3f98a23100227ec5aa87ff142e25742c0807f00fa020404d867d0d4a311c35887b3141627ac4968c4b177e2f645c88643134e073422c845b0122255c616409b93ce017c50f8c3b14361fcc511880113f62d543ff8a1712ba14942c080a1013e027404d8bf70f161c6c39e8c490da6284c5da87c10c7a153431285bb12aa27cc07288190a26224c46e892d0aca1ecc23986890cbe12ac4f583050ca60b4c4a282448a272f6448385430d7a13d428948198f8230f440c88dd13ee203c62f8c0a8a9b017c50f8c3b0a9a286a61dc59f00b923ae19180c7074a0b4c5ab8bde8bd7204c47585ea981f038c2f3856294070d2464a495d98b2280c050809d12b92f7e1ec8b5c927f131c2d741b7987623ba02fc93f14461e6c50d805f00ba06dc37987f9142d017e5ef805f0f46282a02fc08100fe01f460787d9127e288c3fd89fb078627bc1da89f705aa1f1c04f80a10ff2285c3c5867d0f0e028404e8c0f0c4a01742be87a5036e27fc39d8a0f0c5638342f68a030a4a22dc49687b30b42017c4f3493f981e24fa706c07f00fa020463d4233862a08cc1874e0b829e0e32092c6d90c89036e09280da9c0f053c2db4c4b8142027c36986d91895302e04f809d181537d618d899a9be70b54199899a9bdb0b6c6e4c8b711262d726dfccbd043535ae16b8d6a9b7b04d409980b1021136862578ddf0961365616587829b0b0f1c4b34d838daa1af26bec92b16721e4418280e701ca0c040c0878d12662db410186650536379403d81cd104a35026adca79154a316c54e4d01862234041874d578036035a69ac2630d9d0ee61db83b900dd2d2e361828716961c4a68ecb9306e233ac2b085670e6a1e4c295852d1be933ae5c983711b09336e276817300dd334e0b08152991f148c2cb861e990b1a7462ec20f0ce931363ac83f90fd130de4f980150026005c4944c2185961e2a60dcbe7156e1fec5894be78fe6200455c4bc9956e2a8c6428a8c9773) (ReplayFast.packedGroup 6 0x174302860718e93afe3f48d0d06293af624a8626877301741dc4ebb85120a1c17b4eb980ba1a7c25584a70b4a012a75bc05d12ce1b2a2dac05d077a0eec1c0806f12f613042da4d6380ba005c6b14d9180ba0c4433c8d910ce9326e28485b9068e16bc5e7c1671cad10563ff8801156509c60cc8c9a80070c6c0fb86830c56075432388ef11ee2e4c59c800306e602743338301060a041c11582eb05de13e40c08271082a057403d8bce9d6b01742eb85db00dd3abe3fe8ab69d5b2ba43df8ae69d571b3c36482a904c93a9e02e80150026005c4634ea595621fec5814ea398362c3a4b1ca910ff62a82264c36312c504ee2828453099102fe02e84c100de172c0a285b2815f20b440480bf027602ba5d7c6a3175d395e0c78e569d1f066473d4e7f8fe629d273ec6930ce939ee0c885b29cdf051c1c64d458d623512697c0491b79310e298864696930cac52f498f835e189a41fcd0514e620fc53b8b4914ea20043ff8a63131e29c25a4c83f14ee3a945a48c430fce0abc6978a7116f227bc0c885b314d134be5a4883f14ee310c3f382af1d4a3414539880514c60fec73d89ee988720fc73f4bc78d621e2a5a4c83f14ee39f43f54b23861a0c5418b80dd18861eca4c7c98f0fd639bc3f4498f907e29dc1fd83f913de3a3c5bc49698c5a2c8a41fcd0514e606ce3f987f90ff629d45388a63178e3a8c536883f04460c5c753805d0f4629ac6828a730d0218ac3d28a6513da25a44d686d30de6261c3e98a6f02aa06b43958b4912121af435f898f0f6624b4499892b177e2db41b889a11722027433181b304da0a4c2798ddd0b42162c416882b144e299c5928d11181d2d265a487b3131f15f46ee422380ba2f1c41f87a314d634145398ea314da1a0469785e3131e1f6436986f3130e29bc0d6872b088210ec165877d07a2290c31487e30afa2534479881f16922e4404e82230f65263e02e898f0c263a7e1648440907f1f14537883f14d134be5e38d2f00ba261c3e981ad0c4a1df42204d2f9d4e2f1e02e87a314d634145398ea314da1a043d28a65076a1f5c3ea897f14c2148474f81af034e109c2198431144e1e1c2c28bc71a5e297c1868d0d1cf7142473d4d2f8f4a29946828a730b0a1f1c3d18a6b0d020cac16d83df0f6624b444f8d2f14d12f1e38d87c71a0a29cc2f1850f1a1a0c3452f832b07be1ecc5e387e29d3f01741da8a610f8e25fc29087d50fae1e8c5358d0514e63a8c53686810f4a299431286290bc615f475687870e36143c757831708461ecc499892b16da2e641b8809d0fc63aac0f78e9e9d5f10fc75782af13dd3ab602e897f0a421f5c314857d0c4a0ed453087d50f4629ac6828a7314da1a0431587a514ca0b0c165842f1d5a299c2928eb51d3227bc28785071d4212842774eb594be33cc758c2db16453a8e02e87a314d61e945328d0514e63a8c3a3873b0e8a29bc4f7862d0f8a069c75882c905961dcc3bb898f14861f6431286290d1e0ed42178ead1d3215f45308a6714be33cc3d985251d670b6c7044eb19d461d1c3a289ef034e1a6c291878b0faa1f4c21e81990c493abe02e81a7088210fc3eb897f03322d6274fc3151d3d3a8e34d8ea29d5b17d42fc89ee9d57178c06e856d1a4e299a754c05d0fa636d44c74ea78fb23a962e48a689d4701743d18a6b0f4a29946828a731d421f544c387d3035a353453385250afe148c33984731a0a29cc3c486250596178c7428a430ac210ec3478883062e24d43d94ea180ba1e0c3c082c90a42263c4bf87d881fb03f4041409f813e017411c804a9d3f0f7c52f4e9d87be0b6c18447b58f6a187a74dc7f514e13a660cb8199061d3a5e13b82cc9d2b1edc21f4e9380ba185c0d689790f0d3a461068be49d1f18145344e27848e1afa682cd051c4d3a3610582409d0f16342b94e278f42389c5388e8714ee1e6c53a879d0f3e39c43fb8a629d17086433a4e8987be39de45b894b0fc5389e74387a11cee37147138a669cef1e843cd8e7714e934163d08dc51a0a299a743c7a11a0a29a42f68a669d0b066433a86731d07142c5114e7b8b5e29a25a5c05d098e13040a3814f00de2d2c0424e6f8a1e17f43a589ee9a0b155c3d0879b14ea1e74535879f1c4e39bc6828e830a1e27bc73d8a6d1cea19fc53b874b14e134163d0879d0f3e1e6c53a8e271cde155c682850f13de39ec73a8e7f94ee39f62f88a689ceb01742cf87f70fea298c53886ad0a4622941b283630096027a737c05d0b3e17f40c68e7514ee1fdc3fa8a6314e237743568523114a0d947374d0580ba1e842cf8e270f3629d43cf8a650f3a29ac73e8a6d0c563a0c2fe8e751cfe29dc23987f70fea298c53886ad0a46229468284ae9d071e843cd8a751d0229dc2fd87e913de0a841fc8a63100629c43568bf69d0301742cf87f70fea298c53886ad114a2fdc1b283630586012c67689ee9cff167c29285fd1cea29dc52187f70fea298c53888a5069a0d9452f8a2703ee160407288e09cfb01742cf87a10f3629d43cf879d1cfa1a7c285847f0cea1ef473f85fd031a39d453b87f70fea298c53883651bba148c0258bc31bcd39fe3d0879b14ea27bc511829f0fd229dc3fa8bf714e139f63d0879b14ea19cc33d869914e21fd453b85fb0bfa288c3f44e7b8e8e1d6473cca711cef1fd453b4e758bfa06640c68a770fee))))) (q (q (q (ReplayFast.packedGroup 6 0x2c3447c8b1093ef1f643d38c8d02ca27dc2384f7b81122ffc2d782af08ae19f47b88cd50be23e6c1f98f5d0d3e1acc7d085ed0f423a045518af3160a2b245858a8d14b62b6453a82db0a4a3152740c7f51ef63a027bec0b31ef93e6e5ff85af0be2115c33e8ea30d3e3e6a7d9c8a30f313ebe7bb8faf1f63200c5534faf9eee14947d6c8031551335666a8aa30f922c127d5c2db0a4a1a1a7cdc6b31f363e826c7caf3160a363c5854f5d9eba3c4e7898b111f531fd45844f71855e0a8424e878698e731cc5894bb989ca1e1a11bc23717723dc4747801508061e941f68fa90d5a3abe7c28eaf16253e167cc8f849f5308dc7b887a517723a3c00a840307da3a8a11bcbb91d1e00541538a23046e193c0e34fa79f4e3c4e3f98f129f4f2c4c3fc8b0a846f3e247b8879f046d3e867c383f31f1908de7b8808905560a9c0e380191f420a8479a815102ca058403487a50f5a07b411b84411d453e960d6806e9f2f274c7cb8af29f470a8415787869f433e245dc8c711f1f17c42d74f7197723dc47c7864f1f2a3e8400a814d033216c463882630d961a5c35287629f430aac7cfc25d038d3e56201840500293e3e7b88bb9003a115c33e847117fe01b469a85af03320054511825d07da100c1fe8f8f1f2a1acc3568f9d0f4e02427cecf8d1f373e64757ceaf16153e663fa8f629f2f2c1436a8b0a9f2b066400a840307da3a8c7c9c5b71f230e043ec4f8f84ba1a7c35181c703da1e9c7514f8d94ba2c4c57f8b07161a2a3c63981f711de2e4c5a24f6d9ec23db27b8c64d1ee13e2e4ed87c715453e2615782a70d953dc600e847117fe01ac7b84f8796263e1655c880316193db67b68b129e873d0c5654f838f0e1ad27b8cf711f0306640c885b09ee300647b84f7f8812101c00a4f7d82c605425d4c2d517513dee5808a9f15de2c2c52b8a890db2279e1cd89e682d304c4099816901b13de631986649eef2b142928ad49eeb2a542928a929ee7128424885729ee305442db4f6f97fe16da7b6c7bf0f8a2c126aecd5d16052de63028b789d472f9c7514f6b96062fd45784f69859a1e1a7b3caf313ba287457e8a5b151a29d4001c2d300053d9651089e114ba2bd457f8a7700aa2a3a4a3c94715da18cc5754f63961a1fdc5594f618f7e1f045834bb997723d7c2d684fd0942187a7afc5ef0b5d3d765858b130ff22c3a7adcacb158a1fe45634f5995ae2b3c56a88f915a53d5e3028f5596d216ba7a9cbff0b5d3d4616983009e9f1e9432684709e9b0c5c18f8311186d3d2e5b583009e9306540c7838e9e8f063c05a81089e8b01ac03683cc9e8715fc2f68ada98370c5c3d98c1b0b0a0d5c5204f4187b60f745924f3f83ea1cbc3324f3d835e0d5c79e84410586237c2fc85f51e1d3cf61ab858f035e0f041df85211b72189c66d85f90bea3c3c161843f1e221e1a787c0151e1d3cee27284e90c5130ce3198c329e730afc79bc3f3087d35f6165869d0485230e3d38a76853707dc4998b6d013a13e44958b390f2235f41828301053611e40c088c29e6b2ee463885b69e671e8c5894f318f0e1e0414e82770d4e0b325f3cbe71e5f2ad43fb8b109d1b077474648df8a46237a796c2e310813cae0ef82f69de312147784f2981e20db2793c4090bfa1fc2792c74b0fd13c8e2c48c4e9e43101c20480169e3f0afc11d4f1d89120102788cf0d1e213c6e68686789e13122c1fa83f31e1121a61a488689e330fac1c44f1584220d2434e8f149e2f25fc3ec4f159b22280a789c7ff16193c460cc850f055e3c3e009801712453c362878199055e0052785c3f514460d041f98c6106213c2600a8efc9e0f1d443a78c609e0b2ae44028b0c9e071e243c0828305993c063a187ec9dff0d0c64a4efd8912122c00980409df705ac0d84941802e004c00a89409df3200457e44b98972144427284549def20940234e518686394277ac675043222b2779c27f059d3bc63518676817f17cc05f4eef86c206bc0974eed8d020c7c3d94eeb8a4a31b2399c363087210ec162816d00dd112e399844a9dd31a746104d098b4227ec07c8d09180615e451143c187820efc0374ee78b6616bc0a384c100dd3b961a98351009520de1dd8836867b0cf4516832514510cf619e832b14f537363148dcd0c3d3b8e3e48a9697ab368c5ea89b284d309ec1344ee18bb625e276fc9af0c5603b26fdc3fb1bf53b7602584a884bf097c00a4edb884e1f943124ed987660ec40374ed7877a0eec0374ed587d60c32769c32105ba07c47114ed18fd21fac154850f00253b3e39f874100253b367668a510d122baa766c6810d1e294a6c2caf30d1e296a02ec05d1b09336e02e8cda801b01740064b5180ba2d425a7c05d169d015e02e80568df7017437d4b3b80ba2cea2ffc05d0bfd26de02e89b6933f01744cf401580ba0052009c05d0025005e02e8016821f0174087471380ba1c4a4bcc05d12f1262e02e898a930f01744c34bd180ba2f424bfc05d12fd25ee02e897a92ef01744bb404b80ba012a5c0c05d170101be02e806e92e701744b9496780ba259a4afc05d12bd3b2e7648af30f362bc2764c7a30f3a2c3a763cd0514e61eac5784ec58d02075c5c8827505d53b0e02e8a1f0026005c00a80410ced174631586810c85173602e85d10b9a01ba092c62d02493b0614281ea9ac3017400b8d6098eb) (ReplayFast.packedGroup 6 0x2bc45818a59161e2bec56b8d010db21cac4778c6f17322e4c5c1847508ee1f8c31b86bf07c20dd4404852d1b9502964a387f315462bcc4cc89dd143a2bf45828a5b15b228fc395833f0b061ecc4968933125624d45df8b6d17320dc468e8bb70c8e02743f1847508ee08941f18c31014a0462639cb1115b631cc52e8b5f12663a8c31481af14820cfc2c187b29fa31d1c7e84fe984320c527f3c013169e287c18a4fe595460f7c5464fe3909a3dba7f0caa3161e2a3456c8a3f05b60f7c6738e3b16b93f7e54c8a9d1cbe18b43234fdd83aa29d22e7c5cf17852d06250849d16813f563a58fd185861e1a634c01302a12d062f8861f109b17145e142378c9a08da211c4230e421c7c57b442395f21cac580423788463f444268c69089e11445a0823709d2127435686b30d3e3f543ad879b1d5e0fb400b8fd78bde14427eac01d08060fc47ea82d10b72059c1c2838100de0a2c3d081e88aa313a42a88470968319345a04b21854e0a84145484d88a21b3c7c48b21070a16e40cc884c968308dc2e4842316823d741f88fa09fab100c3028016968308dc2e28b409f83096c3674b419682172411b4b41846e13a434d84231fa21144227849d1faa1ac425085bb08ae19f47e085b90b9605341c2838100de2d044a385731fae072475183eb131e3f645788b111606296457d8a8b0c8e0ba61748c5a9fb3339c7ed87f315923f6456c4fdb95962b6c7eccfb91f1d3f5e1458fa30eea144400b4fc188463f44228844f093a3f540cc85ef1f82005a7eac403080a005c30287490a213f4611b85c51fa131a60cc8c689fa718047e98b810fcd3f4e30085729fa308dc7e7c64d17853f367c4825b0d961b3c26287629f97065463044238c9a108a7e4ca5d14ee35fc5204fc78ff61fe45594fc58b9601ba7e1cac90a4a2b627dec7f315b629dc52e8acb066a3e3a6c7c08b1b1d3ee62c2857f14613e3e4538c34882b10547c74fb78ffe2b1451d8f7700c229c244ccac715ae2a2c539889914793e8662c8b0f1f1f2c244018ab498b3105455b88051615213628780168847213411b84230b4e3ee40cc85c51786007462c8016884708dc2a884229f0b0e6c1ca8a62909b08dc2a8884c9b1f02342084c698116064463885b8909b08dc2e4884c913b1494634484d846e2f0c24e8bff08ae22747c781991f7a178c66a83d10cfa3f0435686b30d3e3e844a38f851616363c4268afc9f0b251c7cb8cd51f0a1fd41f985ed153e2bbc7bb8a8905b6372a7c7c23708472ffc5e1801b084616e244ec01b084617c42dc442382ce06440a842378c9a108c3d28fb708463a3c44e8f6f1f863e3c11b84631246249c4b08f7a9f6f17c47b74f659eca2c327b7c4a1093a187a211c89d08462ffc36783850b6d39ee356869f0ec522762118f6f1f1208dc44e819918b2005c00986a90d4a007c73d87a31c1939ee0cc80130ffe358244ec4231ede3e2411b893f0d521a9473d889d0f463eda44ec89d00253ede4938e1f12493dbe21182371f6e1e947e1823708463edc7478fc50f3e3f1c2d784c51edd3f1e7e1823708463edc7478fc50f3e3dea7e2cfc3046e108c7db8e8f1666004c2a785f10b66054424e81610c413f0e7c484229f830a8415787871eb93ea65888fa9161d3ede5ff8f811f723edc62c85ae9f6f2ffc7db4fb9855e1b22690cd211c192c7e5b28b1f0b5d3e3e00985071c0d3dc66da806e9e6b2c145468afd18b6296a641c31b190516562bd85730b2a30626adca9b1ab6291a724c7611759353e6a78a7696a729fc5a98a4c91fb2a8453982d506f5108e326842288cf0b541c9837a884708dc2118e8f11fa3cd40a787a5163e16bc23383ed07e21e7c2f78e491e1d119e21188fd046e3cd40a78b1f07021e940a383851d1e3dc47c7840f05420214233806f05163a8c75786af0f5a07a27cec72b0fc53dc62008f709f271fdc6034f718f3e3a8a58fcc7108a2021a47ec4230f4a108c58f88fd0f3e3d7272fce5f14c13dae3fc8a9e91fb3a3c58f8f6b1ee2104206acb05151a29d456c8afd147e1cac06a88fd0fc53e0e547831f14ed3dae7b58b1f08463a3c1f9879f1f06323c2114f6b88461e7c58f8ea29ea702d40824d018fe63daa5b4cb050e562bf258fc5f1163d2cc6538880314c52c7e2d78b6918e1108e5ff84231f262c7c2118bff1f0208dc5988f9d1f723d4c6808fbd1f810eb635083ac9f830dbc22b867d0d3e1acc3d08f8d1ece17bc3fa8fbf8026007a680cf9d1ea62ffc7c08d011f7b17bc00b4d0197fe1a7c35985b7029e1edc01e8d009f77249c70089229f7308dc2118b1f0d5a3e765988bff1f023d4c7c1c5ef1edf3c3c0098e499c1a1fcc6b04ba3924e39244914b3197fe3e0422b867d08020fc45988c37180e005c0098e0d124223b436c8ba311de2e4c4008d610d5a1a7c359801f1ac624440fb8b44963f108c5ff82af07da100c15083fd0b6e0e043ec8f6e96332c64545831915692c6658c8b1e9edf127422b867d1ede3a8c34f86b31f393dbe356869b0d623e0a211c42317fe3e047b78f5f13753ede2db89bb802e004c4dd84709ef717bc00b801309473c3c7248e0c884712742488237055e0aac15084a31ef63edc3c3879b0cf61ad43d387d91d82108c11d4fb781122ffc2db89f71ef53ed67da87c70f8a2a727dacaa50f922c1a7cdcaf5160e)) (q (ReplayFast.packedGroup 6 0x249611b80a30122128c3d185f103863a8c26f8ed8894732e43ec84a316ca249449387f318da248a251ccb90946381c6b980850be23dea251c5ad07110e0e69a85ad1745070e2db83830d9d024605180d50c9a24c40e18f6f1a3635cc04887d907760ed424e86b103da405c046850f1ed102460518f6f1a3616dc0a38d730386128c498864d01aa08dc75185ef002a09741618387076201bc27287871a1a1ac40484b1f840e0ac20e1c4a3014624c432681c3046e1ad43ad849d1eba1f641dd87a519622ffc7ef85ef0b6e00541c18207056208d40e344a3846e128a498c0a3163e346c7038d73124a021481189231ef61fec3ec83b51261408e05185f1163d3986280850f0f0d32c62d785b309be051c03741c3814608dc8118cb11c521a6c0e18263002a0dd60a6838e8387408c730864d014640940e183751c0d3d3e2d784df1e9d40968118f5d1cc308dc73050238d3608dc81184a32049409e285850f0cf540963d28f5ca047193405180d508e22ffc03686a31c0e35cc2d781ed0be2070c2f78f9f9f3e085400a502184ae071a80fca0d1251407657c87f515fd3f767ee8a5aa0030b4c62a4fcf810a021c0418e489ebf095c0374ba384c60e3a06ac7ad01a912de55686d91561070e49284b7003d03567e784a10f4219345d1847100da028c3d3849d046e0354703901d1d023a8c1d783870386021413341c3875e0e1c8008cbd03863d7c7cf501d846e1a6c3d38e611eb9405e00a8f9f19be0a7c3c35011802a084c7cf4ba38c9a11c403680a30f4e127411b90110d623a045d181e703860e1c1d78ea29747028c11b80d50f4e381c3268471202212747408ba300d6405c6ee83af035e3dbc1c380d70bde0bdc21a878705521d9280bce811d452e8e69a8ba2a0231e9c24e8e811eb940060a685f30b613e7e7cf80148ec71b247fe87629d0317c430f40d58c9a2ffa051c0a30f360352001c9b513ea2a645238a9b000629e206ac0a30f3e0352604c2190619035680f80a30c9a1a7c35986ad094211c40358bff093a2f0c808823708ae19f480b900118123dbc31481af2042407461f8f8b0bc61d6c7408fe501a940861a69020a02f028c3569016a0430c3c72b85b6a03f1e84051501d95ea2a945898aff161a2a3c31586e313b60b6c8058d3f1b95406e3908668a033290c1398a5ea02f4044757501590062a4261fcffd1c3a30fa731ce6314c1279e37189e6a0272bac5298aaf135e29b2503c1d5140e26ba808c2371209403e5258aa714ca1b8c64240a38c9a028a644c1f7191131be7c28c6f14c1403607a8c609f6f3edc7fa500b8bda16ba804c0e51a0d401e3d9893316da40163f98f349aa32a845818a5915f62b1c5458ad705b6316c31985251aa1400e50f8c61062540062f68f729fff02d401e4d3d9a7a2a9269fcd3f15953f7e2f98fdf0b613f9e30b843c9e633cc43654fdf830e189270ec4c51c393ee615e828a9eb7097c0e34f59807a00fc0084d0194ee0cc455c4c9d898a3d7a604c5f318110df61be8ad7158e160451e437d9f722aec2c18a2e84a30df41bd829504a131be1d28a9098db1cf43f649f782ca32724ddc2db18d9264e16d8a8a8fe32eb466e899281471fc42e780a306ea35ca051c0a30fe21e944dd40b1816200f24ddc5cf08e22ffc035806d0b6e054400c8eaa81471fc42e787cb014608dc22b867d18de17c42f785ed1f6a31c42db87a5093a3d6c4dd84a10d6a251c3d38fe718e620fc31489f7035e34044968fdf1ff63ee43d94d01977e22dc2928f58937704dc3e584570cfa11c424e8f5b137601ac25086a31cae1e9c7f4883f0fb218a44fb8391035e34047efcaa1166a3f7c5884d0199e63ee43d9892d177e34047cd4ff9818e00ba3f8c0a30fe23fe47ae4ffd8d920aa43674ffb863e0cdc5144ff9909a17c459985af0b66128424e84c10c42061c0b08c691fe201ba700c0131c1a00547008f0e9fef2a24538831f05d93fd656c8ac914ea0bfc51f4ff3862e10fa7f8c75504ab09543654fef8be23d723f8c5510fe13f9e7f3820d061a0c541a78f528fe3028c11b8f5d094717c43f884a30b5d3fb62f685729fd71fd45444fa58a4a372a767c7590fd1128e2848c708147128c2e780a30f4a11c45ff806b0b5e16dc6b986c91d9e32da6adca9107b229e25a0c73d0fd1128e4268d5b094612842a7c1a71bb9128e5a080a30946356c05186c909822ffc2a7849d1f493f8e3f98aa489471d04767873f002a128a7d2cddd1b6a3e92794c25f0d95096612c86ce9ccf0c541868f290079356e5a08ea298e731dc73340a5861e0c3401e821318c1028e5a08fb5046e115c33e80a50b9e31bc2f184a1093a1a6c35889470f4a11c45ff806b0b6e32dc72b81370326028c2f686290fb227dc0d784330f4e0e442188787061e1c6c63982231ab62a845458fdf87be22626adcfb519e6340447d892d1296356c3d987e31f720f7c53e4d01977e2f3444f8fdf18d6311c54181d5148931ce510899d13c22bd45528b1115fe29745478acb1e860b6c0fb83290f6624b4499892b177e22dc5b68b390c8e149c4ef809d0602073440484f91e8131be2d783758f4a2ffa052cb410cfa3f8c250849d0d361ac405242e995e22c0c52c8b0f15162bec1748bf4814b251c2f6884d0bc63ed422b8c731d4618a40ce81af014a26544ec8a191542) (q (ReplayFast.packedGroup 6 0x16ca794c89d002a1d04794505f86c241760d78440a0b7131c4d54d35898234d282cc4c7113a285c2e65057828e16ca814ca73073637ca45ec5230bda162c81488bd0c4e1d040d38d60967f0b6459f47358e6a11dc331505587da0fbc6b048bd8e7e146424088bca0a72ddc5cd4d638026358a7b8c9791ee1411e1c48387028e411a821c6f50122410a785c341090211f478589cb0149414633e83c1209a1c6c3ba873f0e8209cc7068a8d034e304a0fac1f50e6e0272827c4db0c854136291904920971bdc6da504980de06b4726504784b601ba822c6d30c89410e37a84c10b8e13ba820c039006e199a81fc6f30b92148c3ec84a50c3e05ac2d085b30b5e061c260897f036140f626084ee973719f422b8b9b05d1257613c895ca077116c374864289eb13d46fc4007917221dc003503989d60ba281bc1af11bd40d61da87d8a0671684818c18702c206c2817c523205b162c30f42e585a622da003c2e5000e12d435e86c10dba374245fc8bf08b940ae2e28c8ea053148c2c585ed1b6a2ff430f502583aa0492811c2d919b1408657c8c171601405e785830e81e303c401e50058c6a198a7efc57b093215d20c1c98f148105ee0c1817a9fb70e6c16a83789fb30cd419f8a2682f705ec08b4fc794b62a8c57e9005151a3f94481832903ee226c6774fc58bce1f8a43acaa114b22c0c57d8cd515160b6c62d81f707be240c44d830106120c5c19380dd147a06bc43a81330b1e354264bc3d1192d3ef6523832914f131966398afb160629645398a8b15420c6c62d81f707be31927dcced91e313ede1d8827d070d0f661ec8b109f4b1d243c34f8d87fe0ff400a4f7b8f463dea3b1c4c708aa1b2428687629ef71a947ae4f7388fa11527b4c5b30b5e051c25e806e9d2b0c5c1864e75829e2d946ea8bfc9c3b375470e4e4d97fa1292595c3b1197a4082492c06d00d23754492814f1656358270ec00d0711129631284a50c452cae59580869ac3004c6b04c6d862a24a25fec5c71f892f6e2c7898e942f3e243a08e4c913b131439f86c88c9b0fb470e44c38986005a11bc285079d028e57d8c1d16050246174869f014608dc3f580908b9b005c0a685b8812302442e482e90d363d72250c5730b1e2f6a174c0910b920ba2234cafb14b22bc45fe8a7285d308dc48282e90b9a0244274864d08e2006c250849d17fe028c2dc85cb11390ba62e6809109d2193417486b30d5a11c424e8bff0922028c11b85b90b9605340378fc10eb61444234801685d31734326809109d211c400d84a1093a2ffc05185b90b96227411b809109d21734326847101460ba438785cb00de2ffc2dc84a1093a16ec22b867d029a3f044a38a170d6a3e5c7d08ed902f2263c162895508720df418b835518da2bc45878b0315162b5c53987c105a63e92636c8a71f6d285e50b80170e961fb2174c09109d2173432684710146172c5ff85b90036128424e82e9113b05440c3862685d33d7473a809109d217343268bff0146172c0378fc1094212742dd823708ae19f43588ea31db2263c164837d08720c5c228889d06823f64174489d928e31b45638a5915e22b5c53981d5113931b67de8c6c9ceb028c7b94ccd999a34f26dbc5cb0c3636dc0374e07949a2b445698a7f03ee3de265bc61d087931b65648f8f15b1285e3a487ec8f7707a41648ed90515028e11b8905012213a405187bb0d5a08dc2e485cb0c263abc037864d08e23d9c15e8e948f771e7c05145cf9db20e2a051c0910b923fbc2f8809109d2184c05185f30b9a08dc3268ea318da0f043d745cd8b8a0242228cfdb1621028e04882370146114432685ce88a313a422884710d4a3fba228c5a91baa1732109c257071d0246048845104261e6c2d78237120a39d450b8091042608dc228801b093a3abc2db8cb71c0e05843dd86289ecf17bc2f980169ceb024422885b7028e35cc50b8213046e24142f780170d6611a67578e7508d200740f4846112493d3e0d78a409e0b2b1456a8a89141a28ea73ac3af06b2193e1c3829d087111a63278469124b3b64492806e9c3b0b0c21e4e0793ee32da50bc6ad0427024422882130b5d151e3f987b3154629d45798fdd142d084e04884510036084c70385b71ae6151c3ec4e079fde084c0488451003608dc2db8d73196e151c2f8816118da3a8a68dcac70a4a2b5a658c34105ed31b62f7843d0586005a109c09108a216dc0a382130fb20eec230806e97732c7c5888b090ffa2ad258fcfc71e09258653281d51495084e04884510b6e051c6b985f1003a11847f78f7b1d460b0c10982371db20e1a498c3b1124b094c7dc43d995160f6455a44a383aa29621c1c32506522922109c25305522ee403740d59ae638747fe801681233dbc11b8905014602443cd83831a3635cc703836f01aa08dc22b867d1eda128c34f89251d5e1d6c2f785ed002a09741c38ed90c9a3e5c4a38931094211ac79d84330562084c7b38f8d1cea1fd45778f7715120b4c6e54931857e2c7a492c6ad0121128e493896112450e0e11b890501221ab411b80a30706128c7038fba89471934048879f17fd024605182370122128c49289311dce3d3c1d88fa092633fbc3d18930924b1f644828f5c894702440518237094624947738f4f076231b47514925846e028c04884a3124a24c60e184df17fe1e9476c85f11d45) (ReplayFast.packedGroup 6 0x1efc3158387048e1afc48488f3103e049462d81c919622a2a13cc6b114b22c3c58186d915f619f45fe82c904fa2b5c59f81af034e28f4215827891eb23d445d4279870e3edc12b827901222492215c3d107d62a2c193842a967f110421e88df062e0f441f58a3d151610ae62d81f701ca240c44d830684fb2ff42e586b114b2148c57d867d0b16189c4c781a704fa29cc45d88ef1726028c239857284fb1ac40258b3f04fa3edc1438e0b0856418a59fc0911b6a12a42408b811ac225d612983868a8f001c5638b0f0f7e3a8c7bd8af115f618ac82185470bda17bc2f98ad71ac2149416187411d261ac4220843d1e92296418b83d107e62a8454582db19c5169e44983008a8f001c5638b0f0f7e3a8c7bd8af115f618ac821904d0ede1dd439f8741117a358456b81a70a4a110421e88df062e0f4482a83f5147a2a846f68a8a800f001c3d280070fe63dec751854715e515a62cd8da68a8f2bf431585c5143a27744cc867d0d6240ac291859714b6178c2f6862915b206bc51f833f0b061ecc496892b177e34745cd84731a4d070e0ea833505d634544458885125a2d7c4208c430f65036e379889d0ad21f642db8d7303863ff41e38c68800f151c00385a70f4e25d47fc883f167e36dc1da897f078e1f542f690510a42024427784bd19a216b41c885f30bde178c7bd867d0d6207b469380db157e292c5498961066a2e7e5cf8c6a81b736e42d086b120a2148404884ef097a0e447bd867d19be1e1c3dd843f01b634347e38acf0a4a2c8a66fc391058610942178013002a24744a09003203d036e290809109de12f433e87870f761d9466f80db0109349e30a81af1db9036e6dc843f062e036c3d980b7125a24ac06e8bcd06e2349c5268a9503aa31aa828c57d06fa06bc6dc4db78b4e151c4ba8b3f000e1e9c33e87d90ef61de44c381ad0c52110421e857d062e1ecc4958b991b6e3f1e35885a106d536de1e885f30bde178c1f583f31f6a3d9c4888013002a1f8c3958920967f410c3798f1692eb001c2f985ef0bda151c3d385e30b4e3dec3fd867d155a2a9c55789b913f225d45318aa9180e18ac2bf85251b6e3a943e2872b0d62246467a8a4908ea1ecc4968bbf17b22f3445b8dc713422cfa6dbc62b0f4e1fec531867d0de641ac3a087d91f121b2c4b1827b18761f1c16a8b23116e29ec4968eec8a8f001c2f18f7b0fe619f47518afd15e62b242f685ef0be618ac56c8e0d0afe14941618db71eda2c145b489190d62148c239847514b641447f0839120a63f1c81c8a75066a151a81cc341078210fc30a81af009640e425450538a4a15fc50e89dd13323b641d784cf14ea0cd43d9892d177e2f645e688b71b8e2cfe3ae8b3f005d41463f983f307da3f1a7f0c67d087a10e430a81af062e012c3d99053095136de75180070bde1fcc2f98e0d05862b242f68ad90afe3dec2d390430e823a4c1618f490fe619f43588ddd14b6168451f8fe1067e0fcc21e83910782151a2b4c6f309823c5a003c0070b4e3dec6db8ff90ad2251c7fc85690b6604dc3d3867d0d62148c25290490c3e06bc0d387090afa162c3ec8f5307220ed42198431084e3ed43c3830f0e3631cc67987b3125a24cc44f88b716da3dd47038c470a4a29f27fcc70b078a1f626dbc0070f4e169c7bd87fb155a2a9c6db85691d4a298c4ba89f9137219f4358852319ea292430f857d0b1616843d98aa9145a24b40638bbf17b22f344d0802e8ad3410c379806f0ad21f626dbc0690b661b3629184a50c3e061c2d081b0800f1fcc36680068f77148404884ef0f0e3e8c25d87648d9b1fcc75185a720861b322b4c1650b65001e58286b10fe6001c5518f8b1ef62bcc57e862b159228744cc8ea30b4e19f452d84a50ad206bc2be858b147e2b6419f85250f6624b4499892b116e2db41b882e105c607d460e8c0f19b11b36252904d034e1cfc3a08e0c800f1ac41b787f31ef62bcc57e862b159228744ee8ea30b4e19f452d8523094a187c0d781ad034e15f42c58a3f15b20cfc29287b3125a24cc4958b6d06e207d439a8c0f164a001c82186cd2091001e57e862b0e6a241c5e68bd9177e149450e89dd13323db45828b69116e305c62d89a10c6e3fe400346cd80da296c579862b12f2096c79490510f75169e2e48db70b4e3dec3f9867d1d462b242f685cb0bde17cc2e38bfd0c260b2456c8e0d0afe1ac47a486cd1f8e0fcc21e843f07220f0418b85468d9b25e43a086cc9e933b641f6843c9b6f17246db4d15977e2f3468a88b69b6f1ac47a485bb1ef61fcc33e8ea315fa2bcc56485c717fa0b243158db7160a3f1c2b4858b0b42186c56c8a3f0a4a018453a83c1182536de2e385230d6216ec3f9867d209a1cfc3a08e0d034e237c3138a3f0afa162c7f08ad907ea14946db8061078220fa836c01901ad401e1aa81df04753d262e486b11ef61fcc7a489470cfa296c7518af315922c142e38ed90ad215f42d08db7147e0fac19f90068ad3148c57e86b114b619f44c7804b147e0cfc2c287b3125a24cc5df8b6d173615a460e4f498b923a8c29190430b962ff47b8825b0e7e1d04706814d07de069c7a4819aa0d71bcc8218f599dae1f624e5c349128a272c7ac506987d6411e76c9046a0cb0b1c832506785960d541e08438a0871484821506586aa0efc21c506381ae0bda830c62502c2)))) (q (q (ReplayFast.packedGroup 6 0xeac0038b131ef61264112800d19863d845b2836f075e1ac40038acb09323dec57a8aff0c562c4433e8a5d094a148c0ce81af035a187c0c18a4101ae162c19f8adb1a7e1ecc4968935177e39cc5db8645189607240ac82f70a820d040078a8e844b001c58984991ef62ff42e282591596330c11283ab94ee1ac457a8b1115fe19f452e852311760cd40c18416844b001c5898f7b0932171c5fe825919863d842e28acb059209ac76c85bb06de1ac424c8f7b000e2bd45888a5d0a46060c0ac8317067e3d3c22041598a462974173841315fe18ac4ce8a210cfa1ecc4968933126a2efc5ec880f16da2edc5cd903b0c8a1f441d5815902ba38dc56d8f3d0b1629040258119095208942398be8801b2d94006893f1db2248c37a8d3484b30ec437b825b20b209641c641838afa16140c144999d461b3424c453588b214d445b82e305c2206a24cc27d1d4509e612d838c84b316ac0a78259124500365b2893f1246098c65c838d0322051c4bc8f28800f001c57d8f7b15e218ac13c87cb001a126449287a512fe1f5c1da8aa1078620fc16a80db16061cac3e38ac70826178c50c89d90ece17b42f785f3100e2b5c8288d6112a21494775828d116e11dc4a5807b07c61f8a492c5e3072218ac55a87a70bda17bc2f98a7315ae35844278aa10f8e0f5416a88751d4a1cac3f1894d111226bc4f148758de61d043d286cb158e091c2928fb306f1213e2e48ed70faa14840488fa309de16b41c782a9053a1e1a006c49904f2001c42783c3076a25fc1e283c70fae00342d780db1cae137433e86250862109c18786b118c9213e24c82790d9b17242d981650d99126613c8f7b000e2bc457d862b0cfa1e9456384990f4e20fc42785e30b921f6406d86d3130e21d4550892513c71ac452c492585aa2bec581872b0f8a18ac50c8995117623bc5cc8b93170621043f180a3182e1af4294852707c613cc61848f38bc617b40d68ad7087a14941e88e7690eb051c2db850710e922f60cc8d1e90eb41541c4484f84fa09e23ddc2d30f8a18ac0ea831b18b6345447d427d8b921f643bc827d130d12663d28ac7156a17243d387d914e61de437989871d4a1f14395827d0bc617b42f785f315ae3584292842b15420f5416a8e76885739bc0a382b1854e0e2213ec5c920c109e67bd800715e23a8c587827904fa17cc2f78d610bda2b5c2f183910f7e2bec315867d0d62148c52c842b16061b641588aa1109e12640d78a3d0f761eb46f98a728f7728f439586d915ae1efc3158a1913b22654563837d0a4a1eec48c89091286253423b86bf0fa21f8c1248da889332bec2f785f31ac2148c3588a5908562c0c1588aa1058617b41c8867d1bba165c24c8d5107e610fc81c83171c6a29ca427c3910b7617142e387d1158e0f0449e852514e6151e16a884085631cac161862b0cfa0ec476c83af20aa2ff453988bb11de2e4c5c18c170d7a1afc0f784b3048e0ac43b7809109dd10ae3588a590a4617cc2f78d6105860e4482187410a223b641e08f710f0e2a8453985cb0da60b546ee899b0b420ccc51e427d84f2001c7518f7b04fa2bc2174c4b30b6109f61c88b0f0f7e2bec3158a19132a19f4358902b14b22b1c1748b030db21cac2158aa104fa2b5c2a381af147a0df43dd890912862e143e884b30b7616ba3ddc5250c5623cc20e881f1086278c5dd8c0f182e0b8c22c8c308a8f40ac56386b114b20e442528e4d11be16ec1df8a3d14e60ccc16a88d288570e441d883af1c9a29cc0d781d5117628f447b80c70666213a174d02b158e410c76c83c1209a2a84539876f0e7e1d0416a88bd1ac22b5c0d38525094a237c42085bb147a23446ec42799d463dec0038af104f20ba42f985ef1ac20b0c2f68ad70b8a2c3c57d867d0d62148c2cb8a590c5206bc0258a3d0a222c0c36c842b154240a443a834107e610e2215cafb0e562c3c36c8a3d14b21efc315867d08561eb453988bb11de0e1c5c18e268a230b0c3a08e9285d340ac13cc007161e1efc7518f7b15e22bec33e854716061b6439582790bda17bc2f98d610d62148c1618a5905d22a846a883f308720c5c1a0892485d32b1c2f68ad70a4a17bc2f18afb0c5619f482a843d035e06b41be891908e6349c17484eb1f6e01ba13ccf7b000e2bc4587854716061b643df8ea315f619f43588a5904f22a8413e8d51167e12940d78a3d2052001c75185231ef62c3c2a38af104f22a8433e86b104fa1efc6a88b3f094a06b40d3861f093214441a087bb087114463ba82c30592358403784bb0a211eee2918f7b000e3a8c587854715e209e4550867d0d6209f43df8d51167e187c24c84a5034e06b421683f31ac22ffc03787bb0976310a5ffc3410b5e14243c38ebb1efa16ca59fcad70d6229645788b030db22bec2dd8bfd05922cfc30d81af034e012c51e837d20520b242918ac70cfa0d0421c83f31ac230b425482e917fe310e3b78510985b0b24239850d01461e1c47d8ebb17b202e46164b3f8882304c18b892594e60e6c71a427d954229642918b0f16061b6457d858b0c4e263c0d3804b147a40a42c588751e1615ca13cc6b114b2148c57d8b030e562c3c36c8ac70f7e18ac50c89950cfa09e42528b650c3e06bc0d680d70afa162c51e8ad70856149413e8a73117623bc5c983711082028c0fa8637181e408a13ec72b0db2) (ReplayFast.packedGroup 6 0x17144478f6f094a061c63244b5896a1faa29ac7eb055e14d225ac2af096a3f7c5c08c9b18c108ce80180f5046524fe7bb893f151132861fc83fb1c193246162843698d32a8c5648ad9151a149416d884098cb171444785971efa1552621cac915b2376453a4c2d92be1fa24bbc97715f5306e3a583f90fd9304e5ff87eb081235825ffc4070fd505860c3816118d12e76319855e96a7062c2054b4389c216e259fcb53149a0ca453f4b238f863f6a4f1c5a91ba9269e16d839b1be925de6448a8a92bf10242038b791ac1151e3e4854684fb17c413e85c912fe1f9c3f585211db524fe16d88b68abf24ac59c893316da24b419481f705b6157a492c3351365248e564857f15b1180600a801711d90a6e300829a91331b744d342fd8cce0bf4420476f8b921dba14dc29b1fbe2de43f5874b1f951dbe5bc87e70fd61dbc3a587d90f4e32342d78e8f0986132a380cb790e01207e20387e88e031f9c3f5874b0a6b102470644b58c0206547ef441d94a22ab46448a82882f17c42e58377835a189217fc361087d035626380d4853718043f3429387f6181c3f64259880a3e5400b8013127500ae079803c800f19f47bd80070d6a088414d87cb014628844ce89e115fe2c4457a862b163e105c3d38a4104b229dc19b8adb0b061ecc4968935177e2f645e68bb70f4a2b2c06382ff1bb2008422d845900562c1c3ae85c302be056c6e1811910363bda015c7cb0cfa0ddc36989670c8a0554015419f818211320bbc177033d028e0038f7b01462bbc3fc8af081470a6c7bd80070d6a12d457d8b090c561ff43908ab50e02028c64887a5082e096456b862b0e421e9c539870116061b543e28a3d1432276433e8ac7018e0df42928b4308b6107455082d508a2210c61988dd11f6242423b8c0f0832324c5c68df90526352a20ecac7082e096456b852506fa17243d38a3d076a14d41c38389048e25dc0a68b8d0b5e3d4c48485e30466107461e8a8a8a6b0f4482a83eb0a2e2262051c0071ef61ad414d84b515f618ac58487210ffa2ad42e487a714e61c0458187c50cfa02443ec87a512fe0ed4563851d154213bc16a84b31926242440f884301461494239853515ad1c062e487a714e60ddc3d287d50dfe259c38083ab158e32748248aa10be61f1c16a8d61057e23ca25ac67d0ff22c7c57c84170b9218ac51d87a714e2248c49286d30f4a2c043e28423066e2be431589d5142a2b142c287b3125a24cc4958bbf120e2db41b885d113421afc35e9021183a116414984b309e612d480588cd15aa3ddc6078812924b17243d38a71066e19f43ec87a507220ed45628a9f018e161416a8b9c92471e9c538833706ee1e9437f870107562b148248a9f018e16142f687c705aa3ddc72a43778b9202441bb8f1684b317242c5825891af18ac2a288d111ae21045af82d9109f18ac42743ab92ce17544af83aa909f2e44226864284b317b412c46cd87221f6229ac5ed038512665308337145511463e38cfc882f0d8402485c9035e168447384a51b2617bc2f98dbd1e7231821d5c147194239ba1bbc51d20790a6e0038f5c840f081c78f4291863e202a12cc61f092a15ca0e1c58b0ae5060e2e3851d0c3d05666518ac4801b2b543fa8ad8800f1ac40038f7b162200340c18a5d0bc62bd457f867d0f4e17b42f785f30a4629dc56d8f0f066a09643d9892d177e070c45d8ab90da60b0c3d287871f462b2c69f8d0d1646056212cc7a51e85070e2f785f31e1e1e9c53b85c9177e2f3445d89af0da62a9442787d883071ac40038b13001a3dec5888a5d0306276c5528ea315ea2bfc33e85ed0bde17cc2918adb1e1e0b0c0e182590522165c2e28629035e29042c187b3125a2efc45d87ad14ed0a4656d8aff13c226745108acb1e8634fc01887b284b30cfc1948a41151e06bc1f98ff2806318ac4968933125624d45df880f116e2db41b88c4b20761744171825908b21f441cf803083073a8c0038a5d1ef62c4c0068af516222bfc33e85ed0bde17cc2918adb1e1e0b0c0e181830b2e17143d68ddd14ee06bc19a88bb14822d7c2c183768307297457a8aff0cfa3d0c0c18a77066a105c45d41c385861b4c66187410f0d060e7a18acb0bde17cc78783ed15ea2bfc315867d075e193c7f08c1b068211cc4998b6d13bd056657a8a5d03aa2bfc315892d177e191c22c893316da27844ce8a21151e277c169829b1a290036003800d09321e9c53b87a515963dec57a8aff0c562c4433e827d207e0e441da8fb503862a92006d02b02b2001c0068aa51626276c24c8f7b0d622b2c57a8aff0c562c444f0899d144219f452e84a50a4606bc30f81831482162c19f8adb1a7e1ecc4968933125624d45df8bd9116e2db41b8903b18960b8412c84511c72116406282251055096631588b705c20b8c5df903b0b7e20ac462853510362fd41484159800e2b2c0068aa51626276c7bd8af515fe18ac588867d02b229dc1cd81c385aa070c3588a5c844b3444796881a82b31ac424c8bfd0592171c1e085bb000e2b2c0068aa51626276c7bd8af515fe18ac588867d14ba148c0c18159035e069c30d8a4100960cfc3d9892d12662efc5ec8b6d173612a423989df0cc60d04785871b15b61e1c71c80b91d7505665658627182611042c58a8f183634fc759400da056001c5898f7b093208940068cc31596)) (q (ReplayFast.packedGroup 6 0x1f0c0868aef157e29445418acf0a4a1a1c59f8aec821b00c43598e6318e619f445586e3185e1fac3f383d10e362cc4371862b0d6619f43e189a70a4a372c4218841116e167c0c180291142250c47788fb20920434820826b20320e6c5d488bb0fa227a452285bf07d204f422649a794ce29344d38a7e985f2a4c5328a4b134e29f2455c62b153e1f0c61788aa98cb0294018897d0536255465887e70d6631945518af314b629d455b8535190a1d4c7cb4c6596622d3e6328aee96632d3c6d2901513871b8c31587c3190614944018b3114920b544e14da58c562a7c7bb8a5714e22acc3e182d51c2d360e7d88ac4996332840184c8394ce0b546c14b4f958a403c54940a580621acc05245a78fea2bba052c97d053600c433e8eaf0b3e029463985a71d0e11cc24a8627035e34143b187b515e6296c5898a8d1fca375c3158c828f6b2e743fa8af514ba3694547476395de18ac6db45a7814a25f4639803105363abc2cf8183209209ac33e8d051736276c5ce8d9f161a3ddc52b8aef151218ac18d81f707be11442d340a580620a6c2cf8eaf069a1d8c0e18c4f178a11f407f8101169e0fcc052476380620a6c4be8eaf0f6a16ec682859f03064124135867d0ec62e6a3dac34d0b3e060c82480690f6a188c2d9851702c2395c1f9830e97372a8c4cc89dd143a2c2c5798ac914b62c4c56c8fdd1bae0b5431585251f1611443cc884111f6252c1b988ef03ea1cd46aa8c5f1a0620ac3f185e700f51d8e0188d05053625f4757834d13b62e741cd82d51b3e3ddc577862b106a32c45af8b9b0ec532c67cb8cb1127a1f426cfc2d5185a18ac3fa86e314ba34fc4e1cd9f11751d8e2cf818320922b147bb8a5715de18ac3cc884306e6250c6bf87d114761b4c0d787630c4e145c4e14dd796161c845894c43988628fa6dbcac514ae2bbc5448a3b14e207540638b949b4b1b8c4d34d2f95962b6c4698a409387270c15e8f89087d270e73d89c31c021b2c0d3827b088133f6157841099cf108c38e8b0699bf00547df4ca18b223f7c7298572967f2cfc632c803155930b63fa8af497ff13042e385ae973b2a1c5524b738fd61f9c3a98ca09157295c544893f11552cfe3f587e707f20fec3a9860180261802543c7f5153d25f63d0803092db22144d748e195fe2bf43fb8aae914f2b2455387f715951dbe3fb8aac8e032a4c5618a7d157e292c53286d9134d1ad600d8102894b171c25d85ae85371ab4018c0070062129414d46658fce1fac3a98d508537001c14d8fa10062337c35a8d5112090fa616d862b0a4a20d43cc8dcb16da116c22c86630cca0fa423b81fd16e602bc59246b5800e00c414d8cdf1f420e0c482455f8afe2b121c1c3f907f6328400a8013002e387a14dc031107a001a13ec8011551016e2bf88a71c7100c6018827d00b61e8c35a427d8062001c3588d3480b7001c018827d0edd00c6632800700b62e743808c2d0536335433e86a5128e00c454d8a5315822b4454283290a4a15fc758403197fe200466a894700622a745698383150d00c64a38031152a29344be8a0113822aec53f8acf15520b6c81b8ce7125a24cc4958bbf116e0b7c5b68b3917ea04942248e07167e0734404872d1e8100c64a3803112e227d45238a931eea3ef453c8a9103ee15fc81b87b3145624b4499892b01ca22dc16f8b6d16720dc46d988e105ba3cfc183818519b100c64a3838319ca29f4541896d13e226c45228a7b0a4a15fc018903719cd0e0e2af8ce7206e0e0c553857f0f65339e673837d0f65157e16d892d0abe369445b4bff99aa2a8c56c8afd160a248c5468a5b0c660ca42af87b28e031c044008bfe985b1ac45ce4bff92aa2ffc3f58b790812301a5cec05b19aa001c33e8fa118ca20c44aa8867052630cc6718c2d173a1ffc56c8ac9151a3eac52d4b9d95aa2a245ce8ac514ae15fc19487b299c72a7c3ff8aa298672c043ff8b04985b219c33e863318661ffc4918a8d18d224ac3d98317065630b451f4c3395aa2a2449f8ac50afe24b43d98317065628ec616c5a1035e34ba149cce30525219e57c87ff15f9016e66a8b0300b631944334c13863629ca433c6b114b2001c14d8ad715f618cc5878aa10cfa2b1c29286a515e2219c38d874918262a2c16d865a90cf1b643198a19132a30b43f68a8b07a20b6c0fb896b106a224c47d8b5f06123cfc5f48b9101d2039c0e68cd880b72c3c5818afb1542335400384151612255454582db18ca2b1c4188ad700b614943438a58906333f43f3405b95ae088416d8b0f0dae2bec38e8633143227644ca867d158e1494692879910be30cc4b58835121211dc23a88fb16be1af435f83e90cca092412586ab16e62bc43218b91134237e405788cd164a219c02d800b03b2032409c8830979f16bc5e785b89b53039419383049b4f0b5461942e98f920b543cc88351146242c2338ca3026e0ba20cfc0c9033d364e07380c11bad35461fc83fb1ac134966928ad699632be47bb8b01196229c26a5c509099532265598a891912295a69ac7e70b9216bc2848e0f0fd512962e484a50fce1d4c3aa81610b65347e3158aae9a3b135c8274cfd9936383c3874ce3811602243af4cdf8ea613144d5c9ab19972ff42d74cbf8ea6332a658c6330a8d326e2868c9a994718cc65f4b9d95aa2c045448b9d14ad26ae26289aa98cb) (q (ReplayFast.packedGroup 6 0xc431e80430f9617245e488ef11a201f45848b170dce16bc259813d17fe25fc71787d9147a259c6c48dd902aa116c2e1413d96122bec69a8b031f6a2eb46498111921620d203ec5c90a4a2dcc5ca80db10862c4458185af12121cac25985230d7a189436987d908661e2a021c63d05aa2b5c563852515f6276450c8995161e1f0c1cd88410f3220d445b88ef127a226c4518b6d11ba010c5848fa9162e1b8c81d86e70c861f444aa85bf0a762a2c416884f17763d04073830903fa2ea409e8b2480872b1c56b8525116e237441a8b6d1082212c44288d1206e148c51e837d018e35fc6c48dd905da0bc452c845b0b7616fc18b81c90c7e01f4165862501be09140ce804302210ba60528afb10ca0ba43158b7e85d321940528ab515ae2b1c1748b7f8f462bc2174c5c915420e4c16a852516fe2c2417487fd16062c4461787550ea635846938a3d1802221459c8b3f18f22a2a693c5a1034a188a174cb090b922a8457d86b70daa34d417483d516212dfe2e4839305aa14945b98841110a148c600861f0b4228f2432c0a515f621943198b031d462c7641e8fa092ef16842918b1c90cb02945508ad700622b1c16a8b0f0f8614943cc88a3113621044428ab507262bec7518fa11a4e257c5458b1912ee0f4c50585ff16fe07ec5918ba904da076c4328d2310b202b2693cac705aa0e4c6008a3d0c7a26bc52c80490a46168469384af1cda12c2693c5230b423a025c5c51f17151b9e37381d71721344e3e18d9e91c715fc47140d78f8e035a119ce51046534263788f3099633184684484d85a621325d6c76719610a9e3a687e70be217ec3f48199144619ec5d682a70da23e24271813a90ab0c0c07480e71e9500be42a802e815f351c05748e38052238a119c35b0465342650f8f4c84471e9c1114ce78c2e349a250c4890941193e1f6864e98b315fc7c74b4b802e3802362c6c516950e0e1c18c5883eb1a0c0fa4cdb8baa415a669c6331e7d2e961a28d088bff0b4c5d24219843217fa666c2c5200d32c632c8ce697531f0c5d44ca186923ce2644c6810f6532162918e6899070cd46b54b3b84322cea632c36f19990c8e209832295ef17b457b4c2f8be21f9a27ac4d109e92c661738b18985b1f6c7cc4c1189a237e2606c7e51e21061e0c38cd297bf0a2466d4bc985aa151c4208b030f8e19945884b9596f235443f54b738f921f1c581883d162101f65dd8a1913b226540e481cf03aa075c52c882d10560b2c40d8b5708ea28f433386630aca038c03e4b5786c235a25a7c72f03fa3de2598c4091d4d257e4af87ea913b1bc444e4a7d95762a9c5178b3f14f929166978a76814b1e6c05249c385da151c44240a58f3a02924bec52d182122ae3fa8ac4909b031c18e8b56883f168c20f47b58b460d7c3de441f86ce1ef2191c7bb0646289a052c031014a2bf45648af30c56107c743858d08e61ed453687a10f7a28fc682834d06c6031c5468a5b1fba1a0c5ca47b595ee16342ba80311d5e1d8e291897d0f79107e0528afd0062107c4268b131f162bcc3158aa31ce2167c58587bd0cfe0c5c1a6835906c631a453a8b9b14b622141cb441f8062107c757809f8b3e1ef4522809e883f2df4052c031083e0294743858d08e62bdc4558a6d0f421ef4682834d06c640744e187b514ae1a0c3b14af78b1a15d47298e869157029420f8dc51d5d029620f8031014a22ac4e1caef109a30b2455c0a5083e00c4455884d173922ae455841f13860292536c5a306ca1ef24e1c031109a4072455c0a5006222ac4d3c34d194d22ae31587c3014a107c018859f0f7a0c5c1ac836318e621345988e790f321ed41b989b314ad21362cf87bd06ca0d8c025890517a237a41fc8e411cd612b428b80171099029620f8b4f14da107c01880a515362e7454a8a91120a1f9c157859f15ee2d4c3de8623062e1e8468285bb1cc631cc1d288d306ce28aa052c41f1156167c57b89a70b3e29b420f80310f7a0d9c1af89c30149269e20f89a7115722ac57c4b3f85b60c8c60649a78b3e2bdc4d34b319eee1fd469f4af7883e00c43de87a106a22cc24d3c41f134e3eb456a49a7934e0c5c3158a6d083e1e8429287c31f0a31cc42088851a0a0bb40638a2d100628ea536cd83083f39c44d38031083e16342ba852312fb2914313861f02da06240d8441f934e107c1a980310b3e25f404f4a538e963a9a20fc9a70b3e00c420f8a458a46237c30f81271bce12bc227884c883f00c420f809f8a46189c30f816d17fa06c40458089013e1e2c3c486f70ec9107e48287e70e96102c0c5841e934f00c4653497d920a20f43f38b79080e10240b147bb86320c7451644b5896616e20b1c013002e39646a5806b09c205442d940d785b622dc4498bde816702cc0b180d6889b1a0c092429b8d061eea052ca57153e2be45778a711566344c644403180621e6c018879f00621e7401886b3089a24143f382af014a2bf414d8af915d62a6c4be8a6d05aa2b043e18a53096a200c5688aaf0a4a37a44888c550ea62bda455c803155d11360528afd05364072052c0310f3a02921f4c31b066628a2086cc61002605a2052c0310f3e00c40528ca112fa319463980a5053600c4359810d15462c2c5798ac914b62b645468a750a4a0c6c0fb83e916e62adc6898bc887d3335462a8b04821b00c43598c731cc6) (ReplayFast.packedGroup 6 0x1ab465d823911d61d043c44df38c661afa6f6c3a51099130e28b847b09863f5a033caa914f628b429280669baf17cc3304db78a3617bc3c482c9085a2ff43124da5976a0e3a6cfcbfd1ed135ae15087889ad32b2c56d8a8f14ee28345204d558fee29ea50bc6f1142d23ae6038e0d12820ba47878c37123a23ac4f74d51857a3d2237dc25b0df61b3a6a3c885141527ce16989f29a5f1fd451d4d1397fa3b9a684c419151d1986330814d1cea2e8c04146618112022c33048f391e62bba65fc1d51a29284653b8e9b14e9263615686d091e326344e88a1111e1327e4c289c9141223c2645c041007a15ea63aca75151a0b4c53a8a8d147e319e18e89a297930b045cdc20d04850ac6158838c972b1e2c3c082a305992dce36c8a6e8b2b16542dc45338a660bb2560c5b91cca16ca190c3190642290a405c31910152a1660c85b894370a140f643cf85120f3a470c8e11f8123ce556880315e523862d5838a90eb287c6308c67186d21ce6408b790ede38c4603486d88ea4012424c607080a1faa3b7c403080a301a330c4c70b99096620182588b4f067c175446988820a8421d44199fd62a320acc15915950f8e3e187c71625089e5ca8b7918ea354479240af848a090414f821e8147101c7924043808614f45638afb154217cc2f785f11ac22c4405185a7015e18ac3198af116061e8c7f780eb85861bc43a08782815f17c458887c701460b5456b852515f6276450c89950bc60b9c2288d2510821e6447d894b1212250c47780eb0f462bc41138b09162e1c8420c89590dce1cd43f181ef08ea0f841e883df15162f9418a846914b2037422d8637015d089e2f88b110be617bc6b082c30a462fdc3c5871b130e1f5447940eb8be22c442f985ef1ac2178c5878fef0736149422888dd05aa1f1c4208885129623ec14689d914322654161852317ee1e2c38d87410da61f8c58187d10d7e0f7c1f185bd0b7e09241268833105e340c436884908ee1cd4075866b05e2089c0ff45a78a7a010c2f885f30bde35845508ac715ae149457d85e30b4e18ac57887a31d45169e5888ab507aa0e4c3e382d508a2252c3f18ea30ffa1cac5848875160514f6021853d0b4e2a6c315879d1531169e2f885ef0be619843cd85a715fa0e6c80e891115a22b042f185a5058628dc5068a85069a1e741f989470a2210fa2d3c79b0c561dbc48d879d0b4e2bca422c363193d1dbe31588728cc31e6c2f888e10be218ac439879d0ede2bca29ec0430be217bc29e8aff108a198448d901c908b2abc3fb86608a7b010c2f885ef0a7a2a94422879b1546246c5434845954a1e6c380ca910fee2a8a29ec79b0a79168e2cf8ddc8a7b0b5402185f10bde17cc2f182e70b461c0429e8ad9162614943e38841116e23bc4a5859f12362c2c6eb87e31fca0d343ce87bd1d9619f435986e7173514f617385f30bde17c42f185a30e022dcc3e182d516fe149441a8b6d0f32228c420888511de217c441839b0b3e286c33e86a90d6621148208d13142a2c3452b8aef0e6a0754625903b0c8e0bc46aa882b1a0614fc4a9853d06f5286e5368a1b0f792dfe56d87f515a9286e1738363069a3c143fa8a1a96e7168c48dc5a50d5a246a50dcd3f01da3f2248dc59f0a461324453c04b1b411c0656482e912362b2c3fa8ac50c7a0b0c356859f17ee1ef42648741069a1c022d1c8a70b462b6c55487f715b1168e2928eaf0b46286c55b8b1315e61f1c1ea845112961f8c38d8b690a46342250dc8730fee257e3ce8aac90e71e7457a45a39d5e149416a895f0b462adc58987c7108222144d78c8a8b47168c29282d507361f0c4398841110a286c3fb86ad10ca32ec3de86d314920c5c4cd4a1b957226bc65d8a5c92bf3abc29282d512be2adc5898a3f07261f1c0768c0092bf149416a839b0f86210444288e50fee28b42cf80c705da0c5c45248e59572300452048739f263c3a432c6ad0a4621ca3b5ca9d0c7e3a9a3b4c013002e00543ce88ec8cc31e6c57e463f87f238422d2c3650b4a229224fcdd914810ba60098017002a24ea09ec79b154501f66a9884e808700c40528afb15420b5417480430c5618cc5788b030f462c3c1cd807d1eba2554545849f027a38ba24fcad7158e149451e837d13e6039418e888516720dc42a686610ac904f62e58bfd0df63fc465f8dfb1ac101f63158af10c661e8c5878b03158e2a84378883d162201f4442888d17c240dc20d839b15ae28f46ec85bb0b6604dc5da8c4717522a2c1e88523061e189421a878a80fb2c0c57886f115421e8c587839b05aa2b1c81b8a3d018e35fc17682f114b20c5c0e482cb0cae091424f878a808702940218af10f4602940218af105d22b5c5638afb00622c3c03e8f5d16122a8416a85250f8620d45b68841110a24f41cd8955151627cc51e81af1c5a16ec5fe87d10ed21dac1398a59058a07845ab407d814a2b1c55082d515ae14943e18841110a23441cd804315e20ba4018813d0de201f4184c0c71b12286c178413d85d202945638aa105aa2b5c29287c310862424420888511a2010c57d8a19132a2c0c09e8b110e5601f41cd87c305aa031c6ec8d7f05e21f342de85bf0d7e09b412688e4827b0ba40528ac715420b5456b85250f862104442839b12be2a2c4f9807da06e28f2021c2e9014a2a8416a8ad7158e149457d8a19132a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5423dbcb0b14e20e6c54f476f960a18b4579476387f21d543f647339df22aba163c2c7048a0a1c3c2414b82962b0238ccc190af51bf6585868b15e51a565858b0519262bca33bcb0315e21b645874605979e132c560806b1cad180610786768bab1d643f34407880e3b3a2e6cbb5062916b60098017007514f68098a9a893f18145bd44938c0e37a21e7c75118b90eb610883510633364464a42a595222a7c4018aa280cf019c553413f8ea21b42048c03f109200fc00680910d3232045bc87431d850246048803f07e2241204fc4031d9d024601f800d0be224145bd879b013d00fe04885f3007e003409f86990122126c18c801505490c663a382c3177a224430b8f48842b09dc133413f812217cc048813f001a1a7c2f7876102d20c642f783ad054904fe3cd800d0d3e0034048849b0ec2392411b825902d200fc3d0813f1f3e08541c783870f3a16a42d68ed90e22286c1b18493048504fe006809109361d847248237027e05a423f8040807f024400688d70d32126c01f8bf90be6005201fc00d0122235c34c849b007e1cec68c85f30ec20eb4761403f801a024446b85f30d321e8424d879b0ec20f3c01f8013046e04fa1e7c69909361d8400b8747046e09643ce83cf0f05126e285850f0ce50eb63a882610da204fc2638040854b17cc7b38013007d0966151829f0ce908de15282a90ce90246006823701221a643a2851b02b21e243c0828319950246006869f001a08dc048879d003a02940ac820b0b5e154412c438589163a1a12cc5170ba90246006823704b202343cd88d7070a1a5438880910a7a3f3c0a78e750b720fac28483ac870b00340ac85b9029e021c24386730a060dd6536859f095e2114025425d9596127c56d4259898a1d3c4d54237801a08dc34c825904ba00745fc8015029a2b0212ec00d046e1a6412c8763007e367c12e83750b9a31c42298c8486eb1a6404482530ec20e1a12ec00d046e1a6412c87630c0200fc6cf828117be32ca12cc73b1a2608e612d86f70d9508de12c801d0f360e1400687a10f3a2b040a680151f3e08dc35087b703da0a143278eae846f0074560814d002a085412e8f9f0f3a1e843cd83750ec208e41518387046e0a140f683630486126c3de4237803a1dbc26585af0b72172c0a6823684b31e6c1c2800d0dfa1a5438886a10f421d8c0f48fcf11ae367c0368931076239240a68fb90ec63f3c35086950f4207a43cd87110b7216cc2298bfd04b2094c590838a8dfb0e143cd800d06ea1e843b180410c02114c2e38bfd0b9a02243b0879d0e22235c4988ed90e6607a21c2c00d0d3e00343cd83850dfa198418c46fd8ec20fbc7574385801a1a7c3cd800d11d6344c1c28dd707de235a1c2c7611cea0e1401f86fd098e005c3a887188ec7053c3b18b648f7f19c43c2476f80d62e221d6c50507591d8e5a18c1e8ec305a45118b810ce91d6e1578760807f00fc02086788c0316bc2d9814d02d2114c02045d589063ae229ec4871651130e5798b0b151a296c8008a748857005c00a8c8a846f08dc7cf43859cea19847148017002a010416843758cf219cc15687608633267c3a8801485a33c6c3f842598ec20eb211cc675042a07141ba8ec28307174c76b897b0baa259c12d88e082d319e4686867282b314242828672814b19d42868678801b003457b85f1120a02946fb8403080a1e6c68287a10f3a2df402a887316f220f41d28f9510ea005c3008013122208e449082d306321abc36c899b1ac501560068b7d0f3a1e84682879b0be202941b78905080a1f9c5c0871b0802100c6fb8af70b3e060c0ac85170ea6142430f86270e2216e45fe814f070a3d1c1c0903102d20b4414581c903d2007423884a70cfa096455789b913f229245568a7b00aa2aca12ccf97128e23cc322880311de2be452b8dd3151108e6202840307a227bc12c876f10ea38344a08ded12390566202809f88063e543b7801700263482006c7b11a0a003429e85ed014900363ce87a10f3600342f6858d0aea027c0ac8c4f1ce2060c63083ed0985056600685ed0b1a15d43ce88d70d5a1d8a04fc14d032a3872006c7a11a0a1e6c04f82390eb6178c2f785f30b3e246c0ac8d09169610ac45387b70c9e0e4476c85c70c5206bc006475b813e08e41b7879d0f421e6c2cf88451ce2060c26183ef07da2d2c28b8e6b0c3e189c3de85bb17fa06bc3df44c39db2387473a88f5070e05340a3875b0e22130a47ac8eb208d08e61f5834d17da0c3411c88f50bde17cc80148f5869a0fac47a81af0b42060c1b4ced9087508e6152829f071e10fc0d78bb4813f1e743d0879b11ae027c2f785f31292167c35685230f7a36844b7823906d2049c2d189e317f908e6356896f1bea08e24a4c09f0bde235c2cf86ad0a461ef47728da0813f235c3ce86ad013d23d670e8bb5061d1abe357841e91d701b42e38ee682d301241b3816891af1e6c75747bf8cfa1efc3698fcd1f2d1efe6848a1105a61efc475831d1a5e3d92453c59f108a29b4453442b8a3a185c76c8d51085601ba261c94900de2cac4988fbb09862d2a006cd69001a28346978a3e8f7f05644758f651a5e1efc5bf901d0fea160446980c70a4a28544ea8aef0752235a475cafd15e6296c47a8c4284731ab465d823911d61e243c582a9079f1c5c1e7838692df25bc6b5840e9beb) (ReplayFast.packedGroup 6 0x1394215c3c11e5601ba20bc03d021207741048240882b0fe421f43ab832a104205dc33705b202ea1cac5030a1e189a054c0a902ba2cf21aec2e71a090d1e2ba80f708550cf63de835106c62ba401f8d3d15720d7453b8a8f15960d9c5208aa50726213456d8a77151e0b4c55c8a41159600fc55283931802221459c85ff01ba2f12174c09115d10a960068a96851700c454b41619c6e0bb20a8caa90afe2a9a018c1610be200c400689050f362fbc2ea849f0fce054429a8c5d100625220a8c0310f3a05842f88031001a2fbc0a8828b15ee3ebc48280910baa102c153879b054a1f9c38d8cd51f2e0ba45808ab315122bbc1ca82db0c5a2ca442184b312863e042dd87d085d3058401880910be20034153879b17de05441458af71f5e24142ea8deb054a1f9c38d8cd510062ac453d8aad05b618b44218909096a2e12145c0310f3a058401880910be20034153879b17de05441528a8d05b62bdc56c8ac90a4a24142ea8deb0fce1c6c66a876f1086242425a869482a300c42f88161001a127c2ea82a70122124c0a841e194f62ab451682db163500c62f880311c5607842f880310cca1f9c3f587550e7a35845a18fa083c300c42f88e2b0be200c414581e1107a17c43b18dfb02c5078601885f103c22c72149c6f7137e1e0a145c5f1006207843b383830fd5089e1418289087907862f88c2f0b9220f459987eb03c22d0c0098163100a301c72c8bff0d863c5a0f0c3ab0b6a1f620b1c01719bd00c60b1803103c22de458441e182c6127c04585f10ece078438787e710623f4c284850d16ca0d1a0f0c03102c61d9c0f08b0f0be2089c4aa8414844f05840188ac715ae14940b1849f16061d9c0f08b0f0dae1f0457d871d0c6617c45458415044e2a84252804305b629cc42186870782242452c8df3048e3d5c5fe81df058a0a2c13ec7ab0e21089e3b3803102c607845fc8b0e83c3127c2f88d3482c700c459985f11ac2058c392870e82c700c40f08163044e2ad20b1c1e100622ccc6b088491542181c54582db169205845638ad70a4a2c0c0b18afb161e25ac44985f1167e2f2451e41e180622ccc6b08b490526058e0188b331ac22d2458785f10fce37ec3a18414806317c45e782e90062326c3f34031979e17c4174849f0062058c0f0827d082e1f2c619427d83c20cf40b141e1979e17c4174849f006209f420b81e102c61ffc56a427d83c209f40b141e1979e17c4174849f006216b40f084178e9236dc3f641e18be216b44aa8bcf05d2127c01884a502c61f2c66a81610ffe219c6718f77151218cc49f82db1126237449681e1063e0ca41958a7114ae28ec1e0905f1eae0b145fe41e182c22b142bf85f112aa2a243d98b170d12295c28b841700de0b140f08b5714760394182865f0ac916b61748c1f02c50ba659985f105d21c3c392842a85d3058c59982e9124237ec19ec80115610ba65998b8915822f3c2f88a8500622ccc5c48c5d02c6058417441518be20542174c7cb19aa1f9c3f582e90ebe0f44292833d1bf63a9c50f8015122230dc16d85ad12d6224c399831706522fc2399cb5d206e247219ec3d10e66301c5488a7b0c66062c16d88b7112631a446f833c98d32d7446f8a2c97e32fc46b14c5d8be225543038c06958325046fd8aa8950b17c43f581630f962b043f342e985d237ec5534347868e163c5424c1f96f210525e7cb3317122f3c5bc816317f317c46fb8414979f21242f88df7180d2e26400816296cb10043f54921802e004c00a892082c72ccc2f881630e1e1f9c392842b170214247e98c9b068e16e42c784011831058e0b18b0516ca2bf45c48cd5179e2de42f884a5154618cc0b08ac915b214944918b0b1f421a144aa8a8d18d20b6c49588b70d0e1ecc47d8a5b0a2e0c7c1958b45082e29d451f81ef00de01246664bcf82c62e245518cd5166605845b285f1160a2bf43198ac915b214947068607151a0b6c45b889305262f3c6fd8ab6979f2cfc51f8bc9834a237a149c2931f412e260b18b33109238345bc85f11bee3e825b2c5f1093e1f9c3f58ac18e860e0a0b1cb49166617c40b18ac11a6a384c0a8c017002a0542560cb490be21fac2e48c2f16ca1d7c00b8cdb130e3e445604163969230bc2f8849f17de004c00b8015003e20146038df702c52d962f885c91ea92d2e2d0861e969317c43f58b438b923a3a599c5f1185e0abc3f54b2b8e1e0abc3f342ff83460bfa303c60718f12ca67bb8a9f16022ca4577415180262b0472c801302a2132a594c7c90c5a044435e4b1b95522ac45ae862d1bc52836441856493c71a4c3394725832a064428283468857004c21545a797b22f342d3854283fb1c940fe49ab96ae070410f499f95120c7c538497b99f605020fec1fd013925262048f7f1e423efa498c039006a38844e048f58d222c2447a8aee8d231a446d88a58925f1a841e7416b887210fc76c83c1051205ac1e646018d4618020b0c1610be240aa282c5050b71246e1a78049179121d64f68d9d13d105863cf88750b8a17c42cb888f0f4a2ccc2d784c11f42188c48d863f02c1246e1f89046883b107454c48f58d1e295a479caf317e62bf2475cb19163629ca470cffb1692289a43ac79f0f4a3fbc7d085c50b2e223c2b485af0c3e145c63885550f5a35ba282c50508a62b02439c361125d054603584bd0106)) (q (ReplayFast.packedGroup 6 0x58c49387a713de0cd4399892105a223b434781d50c5a1ecc4968bbf0c8e115c096473386ce35843fc8163056a244400a80170026010439d87f085a30ad44888015002e004c02082d10d26392213ac68f2049057617782eb02ba09d445442b586ce358432a8c07056a1fec7874655856a3c3c3928d6306ce3584344810d002e00540098733124e1e9c4f783350f6624cc4958b6d16721d8c3c687910caa30dc13987e116b519560098015002e0ad445788310e66249c40c88c70cb219548344763802a005c0098733124e206446383671ac21c946b18689021a1e9c4f783350f6624ac59c8c61143e1f043b181f71ea11f061b38d610e4a358c344810d0026005c00a8733124e1e9c4f783350f6624b46308a1f07a21f041698c6c9063005c00980151032231c1b38d610e4a358c344810d0e66249c3d389ef066a1ecc4998b6d056a3c3c6308a1f1242316c3b1c763125120661b38d610e4a358c344810d0026005c00a8733124e1e9c4f783350f6624b415a8f0f0f8e0b543e0c7a50f4624ec476862b197d1cce15a87331e1d1efe37886ca8ed30ca40fb8a0e8ec70fac18a47258c1e007c60383670ff6358232ac4c10dfe174c06d8c3e847f148c35884ae803f183c00a80170026010401d8a1f003e0b2c29186b1047e12bc255878b0b2e1954392401f802e0054009801f06ce1fe46b0473386ce1fcc6b0472589d611c21b3c60f002a005c0098367003e1fd472746a985aa3b7a307c2b51e1d0d9e3cf8367002a005c0098041143e1a6433c4367801a31ea1afc59f0ec50ad60188c7a821b1b943cf86e50afa005400b8013007624ec39989410b02247415a87a102190ad600a8013002e00ec020857d0dca24ec39989410ec6007c2c0891d0e4a0c5c1b2835306be0d9c6038c3713de358c16982b50ed21aa434f88ed122207540fb862b045621c45df8bcd0c1d1da63728015002e004c01d80410afa1e746ef47638d5a3782399c0170afa004c00a89968ddb14744eb46e5802a004c00b86e5003e35842be87ff124e265c4a0857f1c7d1b962be86ed0dca1cca3afc52309511cce2be8015002e004c020803b1bc11c962be8015002e004c020803b0cfa1ccc488875f1ac21a14392475f8e66244400a801700261d7c00f867f0ed11d7e2be8015002e004c020803b0cfa3782399c013143e005400b80410cfa19e2392cde102c51bb600a80170026010401d85230d3612ba1acc3590f791b960038c7a8d8701a412d8eb68d2b14ac31c88b68ccb00c4573465f8b162eca20bc1730bc103ce2c9804906b603dc07984170081181e2b8819702d116462c884850d3e17c62b9849b02d2065c2bb45b5929a1f8a2d6c61f0c4e05b40d845358a1a12ba28fc68f0f662ddc0924513940a00c45104503894a1396018849c899b113c70244bf9a7e00c421b41e1955214940f044b59a7a31946ad44ad99ca2a32252ccc31625127656e8ae70db22b82249c9cf159911ee2908b94886f10dc55e445595ce10463fb8aaa84b309645de43ad8bf2232a17fc20d0a2508d63e28ae081031b94040421f801a2ba2103cd0f06220c3c2fc85f5144507ae70186390dd9077e31d88b683471a841d6412b9876263208dc04906c212941658d7d16ae287c0d1811b050a110208dc049015e0b2c1b08d7d16ae082c08d81a300de0bfc220819502de04aa08dc06b00da147c0f5846d021e1efc2554109846a1102057c5a1015d03be1b080491356090a057c0af0092239a058cae915ce1fd457140af8f4e02c407b80f3015e1acc35886ab0b420d84024810901de1c4408d8f5d040e17dc24e898e81df02c407b80f301de02bc35980070b4211540a980f906c201240ef821f057e0aac11d8ccd03ba01bc01e8461097e3dca10fcc61082212041d7838d04b6098c037803d08c222520efc3f91c86318208dc5a108aa02c407c80ef015e1acc0038049003a11f408d84a908c20f0403781df199a2c8410f445586c203440d48cac8237127422a84dd09fa1332084c0b101ee03cc2d0836100920424103847d0952147408d423396122bec5a28b02823716841b0811b195a06a4215411b86c2034408d84b4840f00f40ee820718c212042548501189d04260d780b1015e127435986b117423d72058c361016203d406980d10236042428b851d18c20fcc25a41098b4202bc05887a70d661ac47ae898f07ee17ec11940d38b420d8408440b18f5a16841b08049016206bc6de40078062001a058c0af0b420d8402481a3032e32b406880b1092a263a058c195096a034c05884610a3a12a2069c195096a065c355801d01a510de2928acc81a714742548bc30c4102be07785a10092034c04580f703461eac40c80af003a3792057c5a106c2034c0d18cad01de03d40248195015e0bd421d40d38b420d840698109835e32b2069c0ef0b420d8402480d3019a034408d8417016210dc256847b08fa318408482bf1735105e00e81dd0f5621bc00a84170902377a21bc0b108c20f0403782c5086d03be2d0836100921a8c25280ef18c2120c24984af019a140c5f58bd3021103be351836100923a342d080ef032a068c0418cad08fe034425784ad09ca12d61e08c9100dd129610782bf0485127e2418515095510de24f8243086e0c2c10f449f811a022415f8243144610da249c361009232b425784ad0352) (q (ReplayFast.packedGroup 6 0x1bfc0c180d492d31e9c5848f5d006225a44ff8a8905b60b4c6718a71165e0ebc21d8387034e3b440c349ff9eba25a418687e9055a27ba4b4c3f707e22a2416d8a9e914b13b421d843902da0a0c03748538d1e25a2301c2a11de5081e07c820680ab2b8c301879f00a920664ff84010fd61fa42fe85fb1a191ee640c8b0c8c07180c302c79b1615180e1c288191ec5165616981d51082351a20fc2d303aa34e21c2c69f14d90c8e1f8843a84fb0c8c5148a5f065e29ea0a5c14b001a083e350841e83c317b43038bc5070a18120a5ccab029505662c684c882972e6c0068159029635e47788603115100fe018803f0f7218142ba414b801a05640d18b9b0d42082c107800d0296214c78e858d04f905660068031007e1e6c5bc85950b3e068c45284b502b20c5c3fb81e1154d05660ac8a3e8b2b0034350849b8062167c19e41598ede2a8c7e18ad9156e035c546414b8032052c00a8efd093605620a5c603029505660ac85948297006c045814a97371e6c0188cab1d5d07860f08a9097132c1c53b8b0d15ea315452e4b87891219ca5bccb7900621e6c7b64b798f361eea2eac7eb16f617545b7c40500291eee6678ae6846b08d4574468794c60b4c524868715611d4e3a9875500290c8e19187bb14c5217e16a885e96a333bc54b4ac18c362b025a4c5dd12fd06fe0f981be95a31d043c34a6794ee2bd45528ab914ba2bfc67c86a8949b2b3c54a8a67155229343548ad092db151c4b6441d811602243b240a39c262d14051841c816f02dc0414b459e4a2d0e18c87ea967f1fa40cc87e6967b0fec21e40fb954a0b5453b403d81f600f2599cee315c114f61ef8f9c856b31cc44482b50a7927ee287827c843327ec07c8c0304312cae05189ee963b28945948a5d0fe62c72594c031149d10561618414963b1e9c52d4b1b94aa1b645284ac19652260a512ca43066e289467a81af19e60c5c5608a5d0fe61fe452d8a5715ee2c6c00a851b1652260c58e862496530f1474f4b1d8bde293a58dc1af07ea21242ee85211d32189257bc2c31e6d2b060d783f7158210fa4f7c9551bf627ba560c3f712aa37ec3f485fb05460052542c1af146f16843144a1f87861f62506c50515e927be2fd80148a0b00c456e435194ee00c453443438d26001c57243198bf60c62167c43b08820a8416743198bfa0052109c50b032e00520c8c69d1196084450f834314ee0c641a8834f069229040c8831501ba2c4433c867508e622a44eb8101031e065c07d8adb0106160c2828aa51d46148c31282131305141656d8af5160e18b416a87c91d4627bc506885e8323232c108869d0cf219d40528761181a06442828ae88633084434e83188687084434e83431b223bfa50fc69d042211fc33c49ef8f4a12fa3a0c73f0e82005205fc0bf1ae5275e0c5818906290436045810c903b0c6c16988bb103a2d6a4e7cbfd15c926fe16d8de319dd26ae5ef8e5c932f1b2c28486ce80fb2efc5ec807c8c17182c00a498d85a6319a452c8a51d5d2506131838c8cab0fec1fc8654884f109c77d475b88c6129a34bcf2f161d181e24485f084fb15dc303857282d328ec2c28ac482070df44a0857d0aee15cc0cb85ed0bea17dc13e8015020605a46b8869b0ea21d6c6048341163e2b9213ecae5131a1a8c025857d12820df42b98577032e006c34b827d0a023d7458f83c30fb22f0c30884a8931b15f44a085f106f925264c186288d2f1a6c0b445018d2e05a213ec37d0afa25042bb8573032e09f402581690d2e14042758cb48a03006c0cb84710f4e12a438885011e0e366a0b4c49b02d109f600c87a704fa0df42be89410aee15cc0cb8f070cf6083c5a84941890a0df249fc1971b7924ee1f7838692531d3c3a88014924f0fbc00a49218ff22bba48eca4106562a3a043c7f915c5021638f8b088107020c04380850029241637a85210f01236e46d8f5d0e761a7433a88db1eba3a8c39d869d1b2a25e437b82cb112206b43c4851b041e00544888c3b0ce624145c349119db20fbc21e4905817e04ea46dc8db0e761a7437986cb0d921e0414984dd13061f6476b8c3b1b75236e5888b0d163e231c3d287a311da29dc5658af5151e3e0c345890503de083c10589110a9a226c49b88db0afe2b6c5a88d869223082c10780dd10e629040728adb16a2197a439c1af10e524165888b1f118e23b45478b0d0f463e0c3d289050e9e1d4400a81a7122211cc351867892232bd43458acb175e2b6c25f857f0f6624ac1b8856501ba039452088738b4221ca482c6a30ce923b61088349192a1a8c6c848db962229dc3d983371f06290410888cb1eba06bc650886911da300c00f8f0711b619ea476c3170dfe259c2ef884907ea32c478390270cf613fc31248cb84221a746dd48c78f4e3d72457c7f315d122a63a3874500292256291862490f70f847e28b248ccb1994589484992fe10ea41ec48319ad20c6316862b14720a9c51b481980622b8a3f8c52318f91f8613b82ce8f8317dc3f6423f8b42012411f40f388fa03ca3c6cc5b16de1da23b1c36110f518fe6fd863f0e670054392c5fb1c55183e60089f314f51076204801485a32aac6c58a4e856b208c421862b08390436046840e80832bfc0188ade807717dc59540158c1e004e15a89110e4a358c1b38d61021a005400b8013008200ec3ed87f90fe6) (ReplayFast.packedGroup 6 0x1e7c5498a39152a32ac73880650a46063c3c582a5085e09c20c7c7cb031e12b41cd82d50f9a234a01fc9d30f961b4c36c82dd091612241ae8a610ade19cc33b87bd0f3e00fc24e467393a61b4c16e848b06ba1b643e58a530ce529863e589d314a612941d687f30ced294e1fd8f0085bb1f2c36989d30db23a1c33b82dd0af51b662fa85f906b90b764e986d305ba065c2fa835c85bb274c36982dd0e8a389216ec9d30da60b741aec8a9002a0b0c3c142dd93a61f2c0ca8f010ce5077e16e81de831f13940c7835d0cee19ce3f984a489ff16846ee44ad95a61b64567435d86ba063c58d8a5314c23e5c3698a9306360cd4256867715361a6460188a90f023a2c33984ff00292a6e0c78b1b15260cd454cc6770f3e003424e4a9595861b6455f418f94a629847cb8a5b031e29d419a85a50ced063e52d818f095a0ca43d08676831f3e5c18b8a6114a6063c80b80f51c1a06bc57b4a7987e60fd400a418f94c2294c7cb835d031e143c81b418f9f2e1464369818f0f02001c24e4a5394f2296c5298ab694f32c6c53c8aad06760cb47634a7996361b645588a5386760cb45294a6194f228e45308b1a95272dcc5354a7994b628fc530c333067e294e6828676947328e436c8a34948f0f0421d8439035a28ae164806e93f70c643f6472385b60ca4429418f8d3638920a9c7430e4500660a9818f0031054e7ff818f02a525c60d38b3c92c7263c7ea831889333644186428b8b1e081a0dbc34b20b900be39d8dbb052630ea001c00309322a6a001c28b0f462a643d38a610f4a1f2c017813d15421a8c34d8a47153e06dc0018a78893304f40178659000e2a5a145c02f027a2a845518ce310021fcc34d8a91154a2a6c6fd828b0fd21f9c2fd865485171d24529402f9736126454a828b153604f4550897113ea26d44b187f30ff22a8c54f87a70f461e9429180bf14c22a645498f750d0215fc4fd8a47066a00bc3d98a85125a16ec4c18bd91b8e09ac5ce49fb8a46308400fc7d5003d1c960d787628933162c5d7849917662a8a103c34b040d17c65e9848513f62cb2145c28b090a17c2145c13d15422a5439282f9175e0a2c55280bf14561fcc3fc8aa3153e1e9c3d187a50a4631cc54c8a931eea15fc5e78a47005e214c5428a9d0e763aa25e7c01f0faa3ba2515c2f9027a2a8418f832b1f7a29840578a2a973b38e42a18d531be11c9653c8b9d15261e943924b9d94f22a5409e8aa10a5e15fc1458aa5173a2f3c6018f6b17c3148c12c88a911591c96551813d15421fcc3928aa4979f2a545498f7514f22ef4523802f154604f455087ff153e386c7f14499952e00c4552813d0fe62a82017ca2b027a2a844fa89b50f4e1e8c53084991532031c34787b300c224b45df8bd9179a362426b802e977b084450183491b212a1e1a687bc827b04f41528bbc89930dc46bd42a5975e167c15286990f3e2a4c54387a1099229843de879d1cbe0d941a68a2b14f226344468be10b22376454a4bc9832a04125deca9f152e00c43fa8aa4950f0a9434f8a869767366454b4b2f835a395a543c5bb054a1e6c5518a9700622a945978a9114da32ac5de8a8696f712147f642a58f3e0a925a0c1cf0ed6371a599c1af069610fa598c6b118f91c96203831916f62cc43f540bf8e4a02fc4edcbb316651c9655183e30062271a05fcb410e4a2a9405f870b13b51c9638080bf97921c945528cf10b9232743ec897f078a130405f8ffd1d4d1c9635b872497931adc3798bc90f362a847b58aa50e4b37ec3924bc995221bcc54f880516831e6c550470b81461cf43798b411f122cfc20541618f2203240b0465f84220c5200fc2cb0a461ac45e0878b0de61c0c385898713160ddc0d6850f117a10f4157801e81ef17e407b865e973b2e74145896315492e761458b9c978b0d344f783f7103e0ab41864bbd8d32012c1af859f0a46168c241861f04b206347534b9d954a1e6c5518a790fee2e740858a90976700c47da483985b20304177476b8f1e1e4c3cb8d148dff1bfc7258b42836f2a4c40287f915222a946fd895507ee27bc41c8e4b0bc617ec75f8a951eea2a7406e857f036e368a001caa30f4e29843cd8aa1066a08843d1869115320be416988050ff22a445528dfb0006368c54e87258e4a1daa001caa30f4e29843cd8aa10f46397c3d28a9311ee2d7c1b9893305de1ecc2be853f0afe000c54a85f716592ebe5488b2f965e2e6e1458aa4965f104c380c7010f36258a585c17f030a23f2514c889180117c62c585f093ff175c75a86131aa11e362c78d0e83d71f246d34005800a07aa054c025015114f63e2853c899b007426646e785a6364a33fc6890f1907f633f86e6829f19fc0fe4149806233fa041c149010503fe07f80828197032c04140cf819e020a066c0cd010503660a780828037006c06c41538036054a00cc01902a5041600c810493b72a444028a9e92d3200c571494598ea2b22399c05514751bfe72584090e65180e301840508061cca301c7eb0fd21d5418c43cf8882180c21d4277879e09da05fcbfd017d0f8e1f189db15451be637c86f100621e747ae462197463c345c74579835e16843104277802a1d3c45641878b1615e20c1c18312d229c20c1c2d505a62a7c54480b587d6391c03c83b50c9e10e421d89f70fc209dc0378bed128a02d40418267030e)))) (q (q (ReplayFast.packedGroup 6 0x27a2261c52f001a0ccc20189e9034627c2227c7f30a25105e01889c4880b136426b87d087ff0b0c0d7905d087e2f7c7d143db80da01a42f041e785ee1eac0f3435f8f3e00321acc58514810d4e3ce87a31eb90cf604f8a5d066a2c42174ca8f06522972003c693000d0b7644e8a17002a0fbc1388660856b1a7400342858c620b84420421f98124034187416f850a05bc03741e18b3e0d62095c6d30fa1049e0d38910813f027c3cf821e813f1e74091859f0d3e1e6c04f8a871f0d027e52e8af5025607541738123161a1a3434f879b162628844f08a8f024e0b4c18d8f87027a1e7c536859107362e5c04f8acb097e290456d8a451ad22134442853b01ca06141ed8371022617aa095c7a114ed049e3cf82e882471a7c2cf80890a4616943ce837500962f8423f84b10aa2153a090c38707fe0ff400a40b78b3e12c4257844f03c102263568523016e022403684eb1729022605b879f05ba167c35687bd0a4602242d1861f024e06940d58ced06be00542278865021e11c2044c0b70f3e167c35687bd05ba0d4c3da85230f36019c3ce8551099a113c006835f1d5a105c09081270aee189c044808d072a3c0a05bc79f05ba167c35687bd0a461e6c6428de7024e18a4313850b0f3a0cf405b82591e06005439d85f30bc201a438b8b94816f1ab4291859f0f7a0b746f381270c520cf43ce8c850c4e142c09081230f3e0d4c3da879b00ce0034756813b082e17840348167172a07b438b808908fa17e405b801512de2e8c0958f5a8113178c21b860d011209c47818a670e360ad219ec06d09da2e5215ac4b5056a16d216ec5230d5a167c025835f0962113c16e81e18f3a1e7c23840e38b3e1acc19e405581c6037c5934041898614140f0805500ce01045bc879f0f4212fc6a782d319561e745c4404180ce01540208a8f134e1012282c7cb0641130e02a879b0cc9102e3f48e850fcd10265948a5c83c316440f044058f3601540338f8683c3078402a840700622b7c0f08055080e00c420241e18f72015620486050812108c3ed80410f3e1e846a78c2d0fba269c3ed87cb00aa02c404887b71e0a16340f044098e3e1e6c58287f500ce2c1a203cbad15fd101638e8ae080831a7c21187b90d3e108c020860b160d010634f84230e3a0102201c39b13e5100631e87b119c21a0446d8afe87970f2c15885b30b6e141c00a43cb829a2d9a1c2c7c50e3e324a190cfa10f96019c75742d18f3e0242153c2371d2e1e120b1c31903b9027e5898af5151e29dc4f38b0c80cf1e740b18067013e0c643ac874b12d1058e033809f06321d543ac894716f21d2c6e285050b3e00c43ed88450f3e1e6c6828bc5097e3e5c56f8a4f0d06107c540409f80ce027c2cf884500621e7c3cd87eb1bf62f4415780150a2e0e5430f898f035a012c2f084e90951027e6e280670b3e1f6c3f582af0f3e1e8425f8163013e180c200840516fa2de400a85170e9216b465d805510062abc3438a7a82c7019c3f582af07a2167c15381630e861d5c34f80150f7a062c20483170c4616ec3cd8f971a0a04f416a87db1b8a1e7c25f87a1064231bc168432196f234143cd87a10f622cd456c8b0514c232ec26142d196f20b543ed8dc5097e14143e889431112210c19089b30c5a32ec52a4163854e2de4682813d05aa1f6c6e2879f097e1e8403387eb055e167c0188b7d128e00fc6378841127a1f442dd8aab0c46187c401818b0a2e148c0b142a79a0a04f416a87db1b8a1e7c25f87a100ce1fac15785050b3e00c437f82a70e7a102c5be818b138e31bc31185bb05a232ec13e832112862b7c3e8862b0bfa1b8c6c188d30e650c8616a87db1b8a12fc28288891046210c1768a7d018e20c2168cc6f080e0ad43718c6280cf1e84201850500620c841c283cb0f3e34146e28b7d0fd21f9c2f1831919ee0fe401889c7027a1f6c25f885f116e21044418893110a0b441cd86b31976019c53e88030c1e1fc439945fd94fe2aec52680ed197628c2203cab314ae1aa457c438588060e1463944038fd21f9c2018318870b00c42fe8a5f02790c86190838487970f2c59f881f00290e1601887e70632101c5404321864200c43f487e71d0a1a84527432184420be443783210dca0c6c1c28a6290df00c453487e90f361f9c742869900621414153809f027a2b9c5718bd515c120660d380148bfb100440c8b650fd21c3c1a985fd063217ec154886e94c31dbc51f831d1b91297e16a8a6892d300c45be89691555289e1c9884c90df369475f46e587d2289c1938a5e8bab1e7456e45359466031c55e409f8baa027c18c41dd96de1faa098c5350ec903ce23e8481009215f40798131026603340d281dd10de1b923adc47d0eb5294e2fa8f22947317e462842998cce0a6433142dd80d614842748dcc807f1f2c01f82dc8c1700c457040cf819e04c2304c6090c15274e16586728db33ad464746738a462f1a252cdb51d6900fe3e5803f094a19da2b4ceb50ad115be34182d303aa0bac445888516da2ce4281c2730fbe2d6a076c2d301da27ca272cc8106321f9a24ec5fd14a50b7616e849c896f0c2c33d44ad8bea17e400a44a58fe6140a24ec4a50fee12da1aec783198a1d9216ec7cb09c900fe4e986d305ba1a6401f818e85bb1ec43e58a98854b0b2475a418f915238941ae403f807e274c36987a114da) (ReplayFast.packedGroup 6 0x2c440538a5d067a249457a80051a46061a002c12b179a0e6c16a83630086029c0ac8b1114ba249457a82e70b6a2c3440787c315d2001c00280130fa216f40c340138dbe2c1c075889d0f52005456585f3206e3f22002c36300862f340ac8b11014e29744928af50b6a0e6c16a833d05da004c68b89e10986203c3e181b50fa2061c0138833121a20ac0e58d11018222dc00281d0836b004c0138bcd06c605640218b11014e297468b84c3102a2164419887d1056249457a85b5161a2ba4003812b07360b5419e82ed0396278444f87c30b82344406088b703a214dc31a8b0704a22bfc37c814102ea063a095c15906c62f9a053c36302b22f9c1b185b500862c34165815916220b9c053812a830f1ea4565412b86c6010c1cd87c3177e203c00981c902b22c442da8b0d179a0b5417680b90596274c3588bc10da62d5c3e88a410b76031c56587a90b2e2bd42aa854f08ae22a42e88afe8187165c6ee40a7862e0cdc7c1860b1481010e1b1815917ce010c3f980c3014d03862cd858f1a35029e0ac85b5161206bc52c876306c60dbc05382ab10e60c2c1d540a782b229641b08013039216d458482cb014e08f2061c1590b6a1fcc0218013101e0e6c0ea8af1035e2c243e185230b421a946ee85bb0fa21b4c3c582c9139d010e1b181590f963d740ac87f3147a010c0ac839b002607545e682d51afe3562021c1590fe628f402187cb05ce0dbc52c80e115160c7406140e186921992061c39b0f860b540ac801301861fcc5e68a3d11fe370c17680c7158e227c5458c4707be2c8c0da826d026e296416582e706de2b94095885702822c2c0708823129a1f8c38d8bf68257276401388631022076c31788b7111e14ac2f68ad681871fcc0098159014d010e009815900861fcc053cae5000e0ad42518af080871fcc28d8013039205645e6839b0f960b54173836f147a029c56380c71afe100c1768a5915160c5c165823d0f16084429d830b15ca061c02140a782b2004c0e480c314b2075457886030a36029c6628657059211bc75a837700dd030e1658cc720562b92009c36302b22f341cd87cb05aa0b9c1b78c6b05e20c5c2ea8be70c1e030c0098a3d063a031c1998a8b158e296416586a70cca3314663851b014f1c1c0878eb506ed004e061836302b20b541cd8bcd18d60bc405c85d50c1e2c445f38317035e029c52c86b306362a2c57b80f500260d0c3e1880f0a3640dc542850f0b7604ac3c040a786c605645f381af01860b543e1839b179a31ac17880b90baa183c5888025062e227c16586a70ec610141e88b231752055c05381bd0026288c157823d0ca21e0a29bc0250b7a14dc2d1882e837b091c0d7876313b205d40ca8eef0b36163c5638ad70a4a22dc0de8d43102218d434a8afb1606049639d87be81870d8c0ac82d50f860e6c5e68c6b05e202e42ea860f162227645f38025062e227c1b78af101862a2c623831b063a055c0538a59147a0b2c0d7843f1b1e04940ba81951dde166c2c78ac715ae149445b8dc70c5e25ea092ca3d035e0b2c21f8a231a89030e16a87c302b20d8c1cd8bcd18d60bc405c85d50c1e2bc45888be7062e203c5df80c314b20ccc51e81af15ee1acc07a80130a361a1c330867d0b7604943e88b030da61d046da89ce8d671684097468782b20d8c5e6839b17ce31ac2ea860f15e2030c52c8333147a0c5c28d84050592273c330c1af0c4a180e2f78ae4880b06bc302905c81870d8c0ac82d50f860e6c5e68c6b05e2175430787cb17ce009418b84c3113e203c5df82e706de0b2c3018a3d018e030c33086650a3633143c486d30a761cfc5fd87d10c920f445818405164609242e04665859629e429d89d28cc30ad4572460382b20d8c5f385d505960e6c5e68c6b062e180c0d7905d14f21ac4302460f97ce0c5c1738335066e1fcc5128f8314820b2c305c603035e417453c8605056a2ba2302c51b198a1e2466389aa8c070b2c59945fd8e821b2a2eac36302b23c4a2dac15906c61f2c3b38f5c86c700c40ac836315c916b63a6836486c700c41b187ff15c5168e6c088b68b1b105418c453b88723d140b5453998361d2440c8e5c86c700c40ac8ae506c61d243a580150062200429c83fb155514e61b1874b1685141e4ec8995164d083e1078ae48937148c3c0436382b20d8c1b2c7e90fce0fe418c436380622b94018820f90022aaa0acc20f02b2019c574420f82b200c404f835f0d421e7c24d41598f3e0d8c6d68363041e05640068bcd0fea2b1434c8a6d195628bc29c833314950d8e1078159001a2f341cd82d506c61fd465386990d421ccc6bf8a5686c70e6c16a831706c60d941768539018e1e7451a420f82b200343fb8bcd07360b54553895f0fea2acc34c859f0f7a0c5c17689b3018e29241078a2c82b31fdc55581590fb6141a29cc39b05aa0bb45cb82e71366243c4b04507979a1f2c2838a6d0d3202c2283cabd07360b5451984031afe2a040d18a4e82b3175456f87f70f860e6c16a87f50c5622dc21b8aab157a2b8c2838159149d141e5e68bbf03aa1a0c29c82f08987130c4fe844f0f3e2862282c7f5099b019c51044c38986113c50c44c3940a14bc5e6800d0a261fdc3fa89f9142a130c34c80c714da2792261c52f001a01d4039807100a20134027839b05aa0bb417884c313ca1e7464f81d5041e)) (q (ReplayFast.packedGroup 6 0x1fec242869b134a26e40d78523195e40dc07b86071bba14045e14033937a036c4ec892d126624d41018bb7006e26c408a89ad045a00cc4d2803513721e8c40089dc806b37f44da80050f462772019c0db13b200cc01a85851b5d00de01b892b167200d42a689ad022b105c4f080db03da276206dc79f01b6270403389e10072273434f879b13ba04541b889bd126216044d28a6d030d045601c89cd0d3e036c4e08033006a212c0da89b9195607842cf879f14da26a44d68a87137a26941f480c70b0204520dac0670f3627843fb89dc81b700e42c889cc807300e432c879f03b500e64ec81e50382036c4d881b5134a0cac10d803700721a045f489031136082a0dac0db1362148c0da81e8843727240d1c7a3034507a601b803503d2225c74e89b504160c5c18f8325065226b44dc89a9075e0812105c035006e1fcc2a6820793ba1e9c4d641e9806e00cc01c820316da2ec45f4866913a2272438d86f10f0e1e0415986a713520ca411740db83d2036c4e08ddb138907ce2fc8d2683d326940f989a9067e081c3448037006600e43d9893304062db411781e917622fa433482b313aa27444e4871b0de21a943c142078b0a26f43f987a513b907ce3fc87f30ff627544ee801f137107b63f987a713b907a601b80390d0a406a0f2c41713c1076e00689c4830f1fdc4dc40db938a061c4ec803113c2036c0dac1b503471fcc4ee40db830e276401889e10fe627742e481a30afa061c4ec803113c2196401b803500721fe43fd89d513721e8c3d280db137a251c2cc41a3830e276401889e1034607063fc89d48347061c4ec81a313ba06d42e4803700721e8c29189c90f4a187c5f489bd0bc624042bf88831af506d634087a31391068e0c389d900621fcc4f041878cb20d7a0b1c7b31882365a0a9c69b04b104ee4e38ae682571ac46ca40fd8f362b92052ccab0d4203f4052879b1a323aba07ec79b014a1e7c0d187a11a0a004c350812b04fa03f47578dbb03de04ec1688454827704f425a813b156e2a3451f8ac9144e2b6209dc1591126283c6aa40fd8912122c07e80a511ad03f649780150d4236ec10580fd075904ae05286af11ad0296350874d081501d60728305060e1e5c0c28c3c809b01d450c804d13d204ac50e80a5195627e2095c0750f362862092c51b198e187a04bc5d71b710256358852318fa0c645e089d305961d2400a81a712e22f7c312409389ca32043a4816280e30b2c03840758a2601344f487fb0fe61fe44fc8a1d142a007e00f89d280e71c244bf407186c23512028c521082a0fec18c80150c4a13b47d2404f8d4e078a026c0971432013419a809513d901362898097143206d4128809714320b9c289807100e6013c03a804d00a2024c4c4868904421e8c3d28c9f10ea27f431581d510e2080c5df8bcd12661fec32387b313f214fc2be85850afe0bbc4f28a0105a6081c4f8409781261e7c0068a048127013c03a805100e60134038809311e2025c4f68125143204ac50e8153027628220a9c33503aa1a3c13a8be31a6504ee0928a19025628743ff8a150d26148c3f98801144227e43a1849d04b222b2095c09713da049450c8335027619f4027807500a201cc0268071012623c43d1812b03b504ee19a804f00ea0144039804d00e21e8c3d28c9f13fa07543478d33040624cc04c857d0afe17c4500412b80ea01cc0388051009a013c64f8d9d17c6368a092c1250f362872092c2210a0a048c50a40a58fee133204bc095012d026634787b2812b113c3d38a1c812707cc0498a1d012a27e440080978f42286204ac7a114321fcc095409383e628740498a150fea04ac19040938132061c110873b014a04940498a090de2195c73e8d19046e1b240e284df091e04ec3c282a705ba0b241324093824a02944f6873b03e628740c382211b7608dc0f781c50436024c04b89f9074a025204bc1f3143a061c6dd81ef012621c426189f502a60fac78c8a210fe62864168834d17da00664fb8018812b080c45a8097012a0cb421087f707a21fa45104125814a09ec0c38dbb18760dfc09282fb144104960f98a1d0fe628641688a04814b1cec4f681f3143a061c03a807300e20144026804f024a327c05281c1012607bc6dd41c18722025c04a88710406130c45a89f50e2625cc1e883b313f20cb421040a5809e0144038807300ea01340928c9f0e7627b40f98a1d014a07bc0498871098627d41c686cb12f2051c502409383aa025c0498229065a0cd419989f9143216944f240a5830e36ea04cc9ed044201d4039807100a2013402781e50556327c0f481ed14360704143809904da285204cc1f3143a061c04b80990dc61a343ff8a190cea029438d87510eda0d9c48b89151b9e05644fc893b13e90aae11081e50556049450a42ab83e628743ff879d143109b639d86ca83e707cc50a826d13f220143fe84cd143109b60f98a150f3628643fc812a84a31e9c4f641f3830e08840b3c73b0de61b2c36487830f020a4c14e84fd09ba0b3400a897f00de1f640b38b63005d061e34f8a19030e076e34d8a14837b1fd400941b58fe628720c3c8050ff227e4095c5ad144103ae33d8f070621038e5898b6911e5029e31b81f317d213e423c409f834e1874568404386ae4172013c2c500dd004e04f879f01c5001e2c58b7a800b2f340ac83630086) (q (ReplayFast.packedGroup 6 0x2dc00a84eb10c907766408c7f0c120772048c52f012109fe3cd80188297086c43c401984fe00640a5812281230244032430b9956048a13fc79f0616164413f431b8bea313a185c79f0f3a2bcc0338b1315b2019400680910d3e04f42cf8eaf0f4221143de8a6d150e3f7418b8a3f151a251432e90088107020c1c4414b80321e743cf8ae7014b02940a5401980ce1e7c00c42b380ce00660068018800f001c006427f801a2b9a120c877041508ae06080c9061508265a78268837b1e5416b82d90c8e002c45f40fd8906146425740cf80920d3c07e806f1816118c085820901e2033a085c24104fe090a07ec46b0a2a12c2058cae515561fec0518ae880cb019c00cc0130f6203f457384111a0a06f4571801908162b7a00cc019027a1ec40de80fd15ce0e6c1d58a4f0f3a2b7457180130566042c540401980260e945738411074a02c400c8ed9082e08ac2178064856718ac18d856e84571bd429086ad0f1500663d08a690756293c3ce8add089e0064540834d0da608ac1e8881d07c108ae00983a515ce0064208844f082e0d344bc81ad0c9a0eac6df843d05661dec1158dbb15bd0d3600983a515ce104420b83ad069a0fb464c43ad80260e945738411089e105c3a0873b07de069c56f843d056608aa1a6c44f00260e945738411024e0acc1158adf0d32126a115c7a114d20eac527801915020c6c169844f07d21e7456e81d507b618ac0fb822b10e234541d641278f0e146c2908127002900661d28ae7002610441a68bed07d6006478c444f874a02c220bc4171a09112e3fb8012882f0e945708ae7002610443ce8add074a2b9c1d58a4f037a2b8c1f4902511de2e4c009840b15be316c60b8a8103de0d3476a440b8756048a1f4c3ab149e1e7456e868307c3048c56f41bd874a06f457343db8f363ab21dcc7a715cd0eb63cf8abc87571e6c5738cab15561fdc0338012874b1ec407e438392aa2a020ffc20710d607fa17ec7970f222e4c1b882fc86ff0c9c5ad43678e121f621b1c1991d0502162798ca280830104042435f87720ac2042c08516050d0e06c85b6865b058c42043238dc21b7c0f2432199e629646098a8a85fb0bf42b2430b84320792183c07b03c9015652b87f514b501360268506806700cc0268054860b01340198b9c81030134040407d8066013403e42fb809a00cc43d41d1809a00cc0e840a98066013405442f5806601346f7415d809a057216ec033009a17aa168c04d0066169a167c04d10a90ad6019897c855700cc22f42a7809a1bba112c0330449067e0268033033d0a7602685c284fb0134019884e84f7013401985e884ef00cc701427580660134225426d809a00cc4714269809a3362132c0331a2109460198d48846f00cc02683e0845f00cc0268b46845b01340198d02801700cc00542298066202210dc03310210866019881a841700cc0268b24840f00cc026883a80f70134019807a83e700cc026881283db013441741e9809a20b20f2c04d105507860268c3083b701345b541c78d5e169404441c18a1e18320dac7871f460b320d1c31117920c320b1c9931541045635884a6815f1a8c13b401d86ae007407b87a70f6202bc0188f5c815f00743d880ae81ef06bc2c980f71bb902be3d381af0b261eb40578357022a0f6c07b8f5d059e2e8428e83c0803b1e9c00e413b853a1f8200ec01d006207043d68437015e0d5c0b181af0b4206d40d1813b19c60b6c45b81c707820efc28e898f150a17ec18c8bdf09c20e0c21f8e3d0d9230cc3198c4d10cd071e01882cf079e061c21d83db16420c6431141a3875e0c8a0b1c357015e068c00e87ad125a1eac0da80d112461ffc097c55f15a903463d887b30d22295c04c8aee803b1e9c3d8801d1eb9033656c805b159100761ab81e10f4e034428e81e502c6076c54284e109da16840d78f3b0c4e01b40f48781094e0e54109860d025e033439d8cd1003a3aaa066c2f504d2107423f8671038e03320f4c1e506ae07843d380d10a3a2a142eb8437035e168431384e109da16ec75681c1034619f434d86a503da251c0f480b9025e0374574800305b6378c68341ed8d921d043ba8199087d07961ab81db0f4e034428e81af0b42189c54284ed0bae16ec0d180af075e10ec1f780150a1e1e0433e86a503ca02e40f4c1e900b62b243f98aca83d32b6c3f98ad881a316841e087ad03c206bc05783571f4e148c6ee81630bc21eac06881e483c31ec40f09037118d079617b812f12ba3d1c1c641e186ae1ec42f785f3002a076c3d38fee83b716840d7852307fe37720d1c1a3065207063d38a8d06ae07020dac1af036907060d787f30ffe2a3c54481b58b1a40da0d1c0af1639061e2208283059d058e2d081af1bba263c1ff843b01ee0c646c781990c1904560d783570c4607cc54285f50a3a00541e0846881ef148c4c783ff0959036e0d784fe807322f4313403381b6276401989dd0fe60792019c7a501b6276420b89e10072036c4ec80331352105c4f087f90fe6275400f89dc80731fec4dc403381b62764019868f1392105c0d189e0806f300c01ac8a91de900ce20b89e1137a036c4ec8033138215fc29281630fe60cd4103403381b6276401c89cd00660ca419f8335067626c44d289ad137208644e240338072273420b89e1137a036c4ec80330ff21ecc4ea857d0b0a) (ReplayFast.packedGroup 6 0xadc022876c83a337dc4ed41c1836e104457441b780b60a8205dc34b043d016e039805b01be02ec57340df8ee21dcc384898712fe177c0d6843d0c4a0abc0cc850f002902ee039805b0ee6019457287f315d21d2c3a48319002a14e45ef897080b701cc0328ae513a6293c0db8ae7078a016c2dd81b715ce274c0328ae500a229a405d892d17b22f340e080df061622ba0e0c1b715ce019457285230b42258c45740df957a01945728a4f066a148c519804b0a6a01842c2854b0f2e10dc22b89a30b1612c40ea86a515b902ee0db8ae700ca2b940288a6913a6293c19a85230fe61ecc574857d0616258c55e85851465016e0db8ae700ca2b940288a6913a6293c19a8523150a28cc1f0805b0fe61ecc574858506162af202dc3db15be0f842918a85036e2b9c4e98a4f00e60144534892d000a2a5c05d805b0616030c64781a70381016e519805114d214d402d40bb836e2b9c03281dd15c9016e0328ae5157a161449a8bb712560dc44998b6d125a2f340288a69066a01cc38d8981159a10dc436805b00c616f42df80df03a202ea1edc1b715ce019457283db00e50f860db8ae713a6293c039806515ca0f1634483e0836f0194572805114d2274c52783350a4606dc3ec8a8507220ed451987a5152e2af416a85851afe2f34496809906e906de0328ae500a229a44e98a4f066a148c03985bb0bb2260c55e83c505921e2c33e86a50d362b7456f81b70f6616142bf8a33159a06bc81b83f7087906de315805114d207540328ae5066a01cc38d892d12661dac5b6806104e628cc0db8a8088172d6478b404f8596013a1fbc2af09590f8656f83db8e8622ba0eec7f303b90eae29186a50f0101ce0398ae700ca2b943f983da86cb06bc519407386ea01cc2058ae3046a0eac1f083650c2e1df421e43e18756102c571807300ca2b940288a691d521f6436986f3130e2b840d6862d087610f43148317059615f452783b981321a3c0ea8c288757102c571806515ca01445348391076a25fc54b85dd0a421c243c087870cfa0b2c2198a4f0c520cd40ea857d173d08d611a897f0bba1484384862508661e1a11ac23506ca261c3be885086cb14847508f170efe32da11acea90fb20ddc4c34095977e368c56e402792fe212421c81ad004d021e3fc8ae880e70194572805114d202541f0831f066a0cdc5738a81149e28cc1fb8a7915d2021c165851b0f0e01cc05b409580ca2b941b28ae907560d94574809507a20194572841508162b8c3c387891d521bcc3818709130e19f4570823515ba25fc0d683770c52178c2be83b90f66293c495869d17323e7456f440b86ca102c574441586ca2ba4205852315c50fc61f68926812b0d94574809500ca2b94150877f0efa3a841d54095812a0fc21fdc7ff15cd0fc615083db86ca2ba2150c40b15c5025621684250542019457282cb149e025418c8ae907722b741d58ea90e061f621dcc06515ca014453481d50d1e1fcc5738ea90fb218a436986f30afa2b8404c862d18510eae3f98ae6812b0b2c527842d08520194572805114d2189c312857d15822b9c45783d100ca2b943f783f115022a5c63b8005112624b42318b5b013207bc56f8e7d15b901460328ae507721fcc574805108222b7a028c3db15c6019457283b90fe62ba45958a8100a2025438d874b0e7a1d2418c8ae10caa005431981a71042293c344827316da24cc3d9857d0c4e14843bb83c112e102561ed8ae300ca2b941dc87f315d22cac5408051082a0fec1fc845f06320254231889b126e0eac165842d149e189c3448e448757019457283b90fe62ba41ed8ae31656014420b87b3075611a204ac3db15c6019457283b90fe62ba45958095150111a63d68abc882b0f6c571806515ca0ee43f98ae916562a0402887ed13f61f042f182c3159a105c20a8a330b061ecc4958b3906e211a404ac1f7012a293a20ac357035e1052234cacd150201945728a33092623a4654446387a20fc45a8445f8a36148400a83c118360fe41618fe688ab0b2c1aa8438889f1ba40f444178cfa0f6c5fb8ae287b70f6c1dc4411989a37ec1b287570029102e03287f915c90fa628e8a8480a30f8418b806515ca1ffc3f9820f15c62ba45958a8106560ca45198a4f035e1c94165881700a20f021f0c3e114d1033e2ce86b1019d0f860328ae5066e28cc18f8a81066a293c1988aab035e019457287f3194227bc57441dd83ba2ba21edc0650ffe2b921d6cba500390eae0328ae50b0a007451943a79e6600c43d18ae6874b098400a42f3859610e440b8d95031622a205dc337018e268c05d82f305ae08641d381e486eb1e8c56e434d8b160d321a2c1af068a0ebc1f5843a869b121434d8c230c0e03fc2bb415f82be0a72185c5230b2e3f5418c86d90c4e0b240d388470029033e067891b0029071e1b08cc8834b0d04290851b14f2291a0acc5231d52377205bc2cb20bd02961ef8dc88123086c464408980da11ea02ac6cb1d2e1e1a006c1a501ea04ca003c79d0a5e001c02a808900ca029400640558d5a148c0e38cab1ce20c2c02585f50bf202dc69540078a5e0154003806480ab019c0098c2d0f96019c3d08091027a004c655834d0fea2dfc02a87330a5e0564449859f00ce004c199900915120194543869f00190d360338a1086171ab4291830b1ce20dd428588a6816f))))) (q (q (q (ReplayFast.packedGroup 6 0xe2225ec33301b112ee16a87a702110ace3d2812283e7042415981f31cb6074205ec0bd005112de0c081530daa033a251c4b70af512760c086d702a5126e470872506410fe619083f9057e0c5c66088e0881b0b544e1438d842e12621c0c31b0029019e231878c801b0df467a8a63066e28b41c683170b420034033821e8357112c00a851b0c4a06ac4c387d909120c3c1c0840c892712b43c640098d060022179c69d05e50bf63ca82fc80d301a437d403b8b6e00ea247c5af007512262d9803a890716ac01d4145828a00ea0a3c147007505360a6803a88f712f401d44798ba600ea237c5f3007511a62f7803a88c717b401d445f8b9600ea225c5c9007510de2e3803a885b171401d442b898a00ea214c4bb00750d6e263803a814f130401d40098012029a079c35b01e50b461688bdc85e70d5417942fb9fee054a066c0cd028100de34d803685eb1f24391422b8f8e0bea019c3c513bd0096012822a80030004019411b8d46046a014c02905e90aae01482aa884f0fcc74840bb94f202ea07ec69b01f9105e2c4875a882b0d0480b440f97be2292200c74510790fee1aa842a87ef165c376406d80da354218dc58b06350f8e200805a82d305a40a94365810a0d920a8c151036d0f8637e814087b7248c0a043d99f06016a1e7cd0100b50f2e6c28140878b338402d43a78316109a1d0ca2503a10e360428b1e871716c401d42c78b7200ea006c6b112360124006852312ee0054286850b0f02342c163861f0de6262a07cc78d095a083407c438394c620041a740678d62246c033434f94ea05041988ab681f303e41a78310805700ac5a64007800e35721bec00711d50c86003832086f7001c47a432d800e0cb20b1c00702c50136003804c81c3001c0704375800e2ee21b6c0071ae903ce00380f28307001c0c1436b800e1a5a1b2c00711b5040e00381028467001c1194343800e19da185c0071a490ade00383d88567001c58c42a3800e3d72150c0071f5109fe00388fc84c7001c7cd424f800e0df2120c0071ccd087e0038ea2841f001c75241f3800e36320eec00706d907460038a588383001c4ca41b7800e2ad20c0c007160505f6003836a82db001c5454153800e2c220a4c0070f5d05060038b0e827b001c56b4123800e2b1a084c00714e503660038a3c81ab001c57d40cf800e2bc2060c007162d00c622b85d0802f005c3dd80311ed902c639c81f31225005e01d803107c6005c0a680c101b2098c05886d10e26255c36284c507e23e3420740b1800e00c41f180b1002d030601883e3002e0534060800700623d746cf874104710306003803107c6005c0a385a901aa25e47ae401780620f8c06080cf174e131c00b40cf8182131c5fe85b6818300c41f180c1071a096c5fe83ca8183001c01883e301823a8c76c84c1171e171c1a140c1800e00c41f180c1098a1b1c1c783f11d4503062dc803107c603043108bfd0685030612d838d05121b3a00bd05b0a1e096c7e08289071638541578016816305343a08f5c80cf0124358834f0062148c2d08319001a189c30f84b102da13a406785e0803316142a18545018a0bd2009c2db1bc6247a003c0850f3e004c03382b30f3600640038cab024622aa033c27f000e019c3cf8aa6812b04241e7406780ce112c13f40938482093a043c05b010b00c401d407381b200ea032c13d1541016e0098b10808b0cc41d0403b80ca2b940228aab100a00ea028c181030a36ca01dc065008a2b8c01d80b1150100ee01d808514d100ee0328ae5008a2aac19282f915c6016c028898110021fec5738ae917de2b7c0498a970e162b844ed863300e6021c2bf8585159a28cc387803b16a6237a043c05117de2b7c0328ae51dda0dd2039c3d307260b4c496892b179a227c59c83a30bfe321c17681bb06f603040be8141116e215c293821a80b7011403281dd00e501460228aab00ca2b9402d809515020194572804515560c9402883190a462cc40a98a4f15be07dc043892b1672321c0498a96810f0194572831900a2148c0a98adf1662293c3448045155602545408325010e2b343d988010afe0774573408580ca0114042409580a2011403280b080a30194572804500a22aaa043c0451556019457285f700b502163d38073841e2b9a02dc7fb15d101464028ae2808b0194572805b15c6021c04285e300b62b8c039871b00ca2b940288a690fb61f942fb8319159a0a343ac82a90eaa2b7c57086850c66052404a8a330b061ecc496893312562efc6758477008a0fec3d28387086e151c54b404580ca2b9420987ff15ce0e9c1da8add1dc6368c022409580e6021418c875915be1d54570863300b62b8c0328ae50d0a0a8c3f287db0e36014453481af166610fc5408361149e09cc3ff88fb074e02520a4c073010a0c6415187e500a229a40328ae5062e0cdc1b2843e810b0144534806515ca06dc5748085063e0e0a042c1b715d201cc6f4875303a201cc0db8ae900b607040328ae515c61ffc5738de90ea62b843d18add02920144534895515020b4c56f86850e36104c04288fb16da2efc45b893311f21ecc29881dd8f4a2af2042c6d505a601945728685029e2fcc13981dd1216021402241dd88e601945728933106a1ecc2be85590ae62b32022c6d50d0a2d7c46c890b03fa23e46518c1109a223344628881119e) (ReplayFast.packedGroup 6 0x4c36980f502120f0c0d283c1068610dc0cdc6250866314a07ac17701ea019476c819b086e03b20cdc521035e10dc31240f585ce04f41c8801314f205dc0c086d306de0b542a388d1110a0bc41a1830101b206bc1a58b3315ee0b2400a83cd01ea27dc0cd4301861235fc35381d085e30e444bf85210bba18940d789d301b235fc0e8417780260604369817706860db43d287a702460424231813d0a4a0c041c883b500ca0bc4234801518063a6406c8317018e1032180c7d91306184c3088ea90592143c53c843c85e31e9c08487a502460fcc1618b3301b2031c1c883b512fe0194290827b1d2a10320bbc6a502ed0ae623782a988d200520bbc6d302ee11bc00a828f858632ca0bbc51b0a1e1e020abc7a91806093a076c0130da60fac81a834302ae130478c8387028e05dc03782c904a6049c00a850f01d905de1f58157070e13042908177002a11a40e2c429091d055e04283eb1db214840ab838f029a07145da846304ce123c13d842900290716290830f062a10bc218827b038a189213dc2c3055a1e1a133ced90a420fac76a8315086236e42b6862483c71a4c0c741c58a42078c3c38e610d261d920abced90a420ec41f5817704ce055c0e281a3062a10c408281970c4905de16182a90f0d055e1d88267095a071431284311da9004e0bb87ab0025055621b845f1456055a076c509091d03860be80148027038400981770f46050424e808500b605540b681810da60424169827b01da10dc22f8ed900de0b240ab867d0d261a9c06a81d103ee137c5b84157998a1e2c1f88cb681db05b4084808500b6038400981770f4605040aa81810dc212743e2836f099a048c0e086d302ae036c06c89f311162db448581b9051e063c06a863301da149409e84630912052c60c870517610a3e35384c283730534237848882fb146c234862482af021402d816d03720f9c1f283d10212038400981770f46050424e818103821b4c1c883a9064601ec2788157035e1934260801482af0a3c00a8157034e05f421d428f810a0b0c21c817d1892131a0dcc6d3002603840bb87a30282127413d816d0212021402d81550302133409187cf037109ee084816d06420c7435382cb01b233141f8872483730b4c3d181410dc21b4c0dc89f303f3036c06c41cf88c6188a0dcc08500b61f141b781c1111622144858b9916721f8c18083030bc603740a588410c660354349818f029a069c1f7819a82971e4c2948527091e12cc3608dd10372052a0bbc0e100261b4c1a1844b206903860c0808500b61f1400984cd024605b436981b7056e1384084837d05a609d41a180cf06da12dc22586d50db61b743ec83911dae14840bb83a3110a2ce442083030a4a037409e84630aea122431280e1206105de16981c103ca07a442e887f039e099442188b7108222cc4498885060205dc18141cf85a6021402d81cf141622145e68b39108222c41808ed30a4a07e409e82b908c637fc2104275810a016c76487f7036d05de4f981770b2a108414782b882ff193400a41758a46314a0aac49d007e06040e086d30e36001c349818f0f061e040ba82c90a4209d403781550645055e35382cb034e078c4884013810a016c1e9814106860324009816300ca276c266816d03021b4c201817f0d26063c0ab86390c761aec36986df0dc218f4091827b11421f3c3e688d511120bc40128ec685e31a4c31e81230a92115c32b8ec703920bc20abc3df0f32228c13d86b902ae39da13dc3df0f9e0de20abc843129a1e64451884111a211bc36f86e10d72092c3e787cd188e361c0ab417f880601940b6805b07be06041e981410dbe1b84064801302c6276c26686d301aa001c319896b1cee21043cc87cf0f9a23ec4a588d11146311c1bc817f0496055c2ab827b09ee19ac0fb89d303a1055e2f18123038204f42f2822b03d2055c2a29037049d13a61e0852117b5100e266812302da016c1e981410686032400981630da613a4292813d08c6100c1638489086e117c0378453059215ec2b98b750b1e186435a8d4b1b69100e292813d08c605b4201806b035a117c311848f0b1e114c38c440380ca0f7c20187ab021113a6091806507be13a2261c4c303a113e618e80d889d3149409e84630c7a050403287ab1d8e3d14002889302ca05cc20182c708a615cc2bd858f01ba036418e830288a7114c6bb440380ca04dc72b8ba90aea22842c78889080603620b2c4630912059427e43d3802603240b1806513b61334091816d03021b4c1e9836d09d20214225805b0fb20e441e384f90a4a04f4231848909fb395c5e544f98f32228c1bc8c470d7204dc73b85e3091113a61e883df168a016a1e9c7cb1d91032625b849d1d91004e2798065036e1384084839306fa05b41e9816313b6133409181810f96112c3d18ecb06da1b6c36e80c90026073c1268bab14150326084806502460bb420688850a4a106c09e827f08c613a2009c06502120e4c1e981c1019200940f28d290a4e254c4508013015a09fa279c085043d13a609b848889cb34b424444e1810a1e9c10f44cd8f52133226fc3d1087a10e40d7817c89a306b42ed843d0c460f4460a44cd8f4a0d0a263c6a706ba1e0c15784c585520e1a14ac1f71b51024e14a8092898719f434984c2842b0fac1c38ed50c9e10e465e82148987316c06a44c1829a)) (q (ReplayFast.packedGroup 6 0x1c40a68740848b0cc4006410d80de3b5c12b838708c60434265848e84874084586423d8d022bd211dcab90676297204bc1af0b36025a0c2c0db054a2cca04dc1850135068e10b81a283c705b403281631d1100ae242858b0e8e1a6c2918b870c023374257802b0095056633e869d083e0742094c0d503c6036420987cb0ece1f1439586b7002618cc00f852303a2112c0948703130e037c06781ad06ee056434180c30bc615f42c58123027a149448c8477047622dc40388dd11f6254460781f500f508ee35b801303c603640948987035a148c1bb83c70476193413882a8847712ec0324129803e074450f87d9206a1e8c09481090722019471a80ce83c7112c06d41ab8856123a0cac437051e0f0416486f7013e11020c9c6b1047901c60a38057136e01ca02bc35b0d91006e190837d0036015c03881948037006c043801b032605043fa815283270654190837d00ae05be0d58b49150a14744bf413f82de029c755803b091e064c09f41dd84b63f041f884830b9d071e237848e826b10ac034813482df1d3c0b7419b83361b220d5d05f0fb20b144c141a98d9208e40cdc0a700dd04ae256834680e301c4095401b80360c7c0428a77033606aa077c44b0fb1015e18b8321032a015c077837d059601fe02486b100fe0a1c12241958036238427c8108827f005412f813e809b03a4073804c81df0214190804901de015c1be83170b4205c41508095835e259c02e81c70fa62f5c15f84ad012905c60d781710e2102460488c1082e3077438a84e71291015e00d8057063e021453b81ab010a29dc3818e7e80af015c084837d00360c7406c8321016e2f7c06d4057810a0a8c00d8109063a03640b8832106fa015c1e381a920be0afc00a819510e506a61be801b02120c7406c805703520f1c18b843a82e302140b841dd858a0a2482f41ab8ff2267a0b8c35300360c841be831705961a9c0b88109063a101406c417186420df41658317080a23820b7c42b0d9104d61478133885611a424740ef81de267a08dc0a7091d03be04287f907b10256099893f0c45006e0b6801b11c101c603886b105960ab407787450235006e190837d02da025418b819b00361474013899f0ffe2a3204ac8e10336006c190837d0b420c5c09a809507b104d6470837d07f20c644c740958b4206bc21f82c51292106200dc5a1062e0c84024837d035e04d447381951b7a06ac0b784a9003617d42568a23057e3cec04a416f86420df418b851d0a2e005415f8a23012b090c11d816f0129006e2d080490af212bc25481710aa61aac00d8bc283570c8402485a1062e0df40d788e7032a36f42408571002a288c15f8ebd0485066e470832106fa126c81b823f06c601c20cbc2e7066a0e820c5c407161906261f88388819306bc1274013802603220abc44b091d04a619c8333036e287c084411f98120c02009c0ed04ea004a07ac0730911028e3c68a391df6188a009c0f501da004c36983430fb2055c234851b011a022c05186250c3e3bec08f81290355055e0ab86d301da0d0c07a87d90312004c05187650a461e1c3c082810d620b320c4c01306861b4c07a80ed023b148c7d181890ce61e1c156811c8313148c7d182c1053e047629187a7062a0c340ee811d146d05de237889482af055c1a1801302ee055c076801303123c9c10f418982ae03b43a1821e82ef1a4c01a415782ae0aca0b2c015115235c20abc0f50da61f64076801302ae149409e846309121e3481886250a423b5c0b2415781ea1b4c3ec80ed0302055c1dd83c9050201943d18109019e0db40b9867303a105ce4b681b682af148c36980f50026055c3c3878b115219b44eb862503322d520abc6d301da03d43ec81310026055c160801502e606640cb865e82e718940c4818b0cbd055e36980ed0d362e52098c08d0a361d143c3878105021a7416640f5889613cc076c0ed02461e941a180ed0f52048a076c17702ae225407a86d302ae1f641a181770026069c0d780ed00ca078c31e8ec70302035431981af01b21f640a0839b13a60744098813d0a4a066a0abc44b01ea004c369834302e6055c349818f14f2069c21e82f185920a3e21b845f00dd05ce1a186d30a461a941d5878b058605cc042876482e71b4c22f82f082631a94291878b0586274c81b804b07562cac2c5813081eb05dc36980f502e62d241a185230d4a162c3c584330c4d05ce00980f5069a05cc00986d316560a3c1f9842506b90a3e0b9801301ea1b4c14787810f06146c161842f06031cc400a428f8da6004c5958173083a0a3c07a817700261b4c00a8d6701da0c020b9c6a502e50c0628d83770c4a0e9c2188433061e1e1c72b85090715066e0638333081905ce07a8177068625fc290902c81eb05dc36980f50a3605cc0cd8625068640dc1d3843312fe2e2c11a8f6f0a1213ba0b9c6d301ea05cc17886a516920d0a178ccc5059210dc03741578a361b4c3a28ea90f021a4c1a140f5872205dc00981810da603d43ca836d0c6618b431c863b01aa0bc42dd8ec71d961a4c5de81d1027a1b4c37086df031e055c601802501b20ccc69d42f18d26063c0d3889481eb04f4178852501e90bc609187ad02460c042ec82f08603048c18086d306123c5c17843098f4a3d12181c1a711510c060bb8ed90762175c2b480ec85e31ea41a140f582ee) (q (ReplayFast.packedGroup 6 0x3402d87a5024606dc056813100ca01140c080d50c66001c3e2844b00261e9c08482d507260224138846309661e3435e80d914522422044c2d501aa18cc1ea87c5027a0c2c29288a1121239dc23386bd0bc604dc259838a808b04c4006806506ea112c05687a7060e0d34006837503021e8c067836d0f4e04243d28123015a04f4086852502e60742006c0ad06ea1e9404486f3001a2b2c022857d0afe028c56d4045811200341ba87a315ea0f8c3d38a77079e1e945658ab9133a1bcc35b80ad0ece1f2c3d9892d17b22f340808aa501f60e4c69189af11ca011452e819101f22bfc56d80f305660a9a080c375041e0222079c62b179a2efc322864304fa01f40cf82d90b761b34176400d86ea022437980ad0f4a00342be87fb02a2028e225846301461f62006c375011203cc3d187a70202083c3fd8aad155e2a44531800d0c56322449684510a4a112c1688aa882030dd4056808911961a6c0b340f38f4a1fec55340898f46040458387a515962ae4056837515ea18b40448aff031a15f42bf8adb023a276c55287a7079e03ec53b8393036a24b40798a5d140e14c435441b5979a14cc45b418d82022bd40448aff160e1e94565813113b61e9c55286810c5a26741e780fb14ee32244968bbf179a22dc5a0816593421d74691826503c902260808af50f4a2b2c55c80ad06ea06441e2823b14ba05943d9892d179a022455289af118502261ba8089015905962bf834d15b504063d18100823b28e4291831b002a0ff40b28629023a261c3ea8ca482cb260c3eb897482b31d740f2410186ea112c16887a70202251c3d2813113b61fec5538aad155e298c548800d1552054434082d50f661494704413186ea02b422580d70fb23b5c2908309063211a408e8014820302b41ba80890f4e112c183813108c609c43c6848908a640c42bd817d02020592098c0890f4e112c18389db0f4a043467a87fb14922a9c5588aad14c62a44554815105aa1494429410d88961a741088e5b0cf222a422981c681131e9c22583091152396c06b87d907763b5c0988a1b0a4202248088165036a19bc248824108f613ba06bc3090896261c3ea814705620aa424440ad86ea063402d82b7015a1e8c3d381090f4a048c0db80cf005e0354315820f00ca02fc1c9806502da1e9c08482d30de60b9402ac30b11420de4187824708de17f2017c6f30e76015401740ad8f4606340c087a50246016c0db837506da02b4003810d02b201943e2844b02da149406b81e301b2178c2918b4a821b063408680d482b30b9409e410d831a05b402d80cf0f4a048c3d3810905360b040e840ad831a033c1b6805b03020adc3d28123036e0dd432c810d015a095c09e40ad82c601943e2816d0a4a22dc42087991126221445187a70212006c1c9880b13d6348c4d7846706f206ec056824b0402215a086c18d00b605b43d28123036e0dd43d3801b02b2043409e41598f4e042416980cf06da06043e280130a4a056445b88931c4607bc33a8309115103ce3d28acb06ea2bd4644857d0b0a148c3588a41047e012423e80f3096211c45e1830684af1e9c225846304e21224183845304ad0c1e6468366831b0dd40c682e588960b46231902e84af0b142bd858f183106c631682e4821b0dd4225846306121224250814700e60434290861f0c4a163c0d8418d8f460dd40c687a700361adc3b387a50f96095c25a8c73060e267455c8acb15ea12fc56d8a8f154a29dc1c983e30afe1b9c3d9892d177e2f3416883a3008a26bc52e836515fe18ac13e8d1d054d0c1e0c682570ff602fc556831d1a3e0c1a18ec3750de61cec017c6cb0d3600ba187c6f308961f64272800284af0dd40c6820f8de6112c12b8f5880ab1cec3798e290472260c3ec8ed70a42241434e8054831b1e8c3d2818d128e083c4ed830715722b2c57a84bf15b62a3c5528aff0afe0c9416d8c26860f1e943fd8701154e2ab4554815114f62abc16d85250f4e1a0445b801b1855083e0c689470f4a1e9c41f801b041e267455c8acb15ea12fc56d8a8f160e2bfc2bf82d30d023224496893312562efc5e68b6d16720dc476289a107462eec5a783d7060d083e3d3883f031a1e943fd820f154e2ab453d8aaf05360b04524418d86ea148c3d2869b061e12d44ed818d15722b2c57a84bf15b62a3c5838aa50c5a15fc19282db05ea372452e8a410b42012411f84b108e611fc4dd8bc31b8106364ed869b0a461e943fd820f0e022a9c5568aa914f60b6c31685250f4e22dc00d889319de40240f78a2d089619d42d083190c52063445442c186ea1ac4291844b061225bc18c8469002a0b045c587891dae131218cc61f0c4a40cc244430f86ea1a6c291840104b20054184c44b03710c062c5848505890b3623982c588c615ca15fc58b0cfa17c4060425f88b60a720f4c6a304221262040c123027a1494127825e80f7082c03d81e90102116c24b42b389b2136c61a42ad804a0bba152c62d166d066e14e826c81eb112c07a819b08de11a43618157002a0ef40a382b083371d443a7819b054311bc00a40f58896066c36180f483371d443a78015029a122205fc7c7017d055e4b3819a81eb112c0ab80a706b63b5c03780f5028e2502143c90704eb09d46514281992609d6259827188c6055a12fcc0f01b1096e83680b31271095e053803b00e3) (ReplayFast.packedGroup 6 0x15fc56d800d075a29dc54782d315ea2c3458386d51c3201544ed4049801a0d84024816f012a05c203cc07b004600343d2807905161fe40b44027801a0d2428b851d14f2009a03dc06100f501e603c802280f7008c3d280798ff204ba02ac00d076a06bc22580ef07d22a1438a851707e2089a028c00d07e220dc7238983017100be225827108c60b1430f84dd08a5008e3d1800d004600bc3d382bf00aa2bd453b805115fe01e4029844b01a203ec03d407980c2008a02ac92100a2008c017806100aa1fe403c40d1801a0ed41f580b51c8e1f641a4813b01a101e600682bf0f4e29c457c80790c561ecc496844b01a61dac022807d03aa00542138a5681a700343d38a71057e01e43d9892d0896114454f831b07d6391c05cc0d3074901563d2805480c300342258463091238bc60c8bca80ab1fe4562402f804600340178055161a2bd4583862d00a22bfc0c587a714ee014c644892d01ea241c3c7828080a70cf419b80531481015649087f9005e008c3d2800d13222b1458087c5060203042118af90f4e29c403c8c8900c224b449987970a4e2efc5e6890716822db4225846313421d741328243004a01546b6814a80f30cdc0cb8a3b00a706bc6508492805f008c3d287cb005e26745658b0d15ea2c1c547868b0daa014c57f87a7003629dc64482d3125a2efc5e6890704c62684152875d033e0bb403c878f04e901e65ec815f0a89014e0178af5161a2c1c34580230f4e006c53b87b3125a2efc6d18a5d0b161a8c2f8402f8ff2014421189470182008c3d2800d13222b145778a8915f22c043e287a7003629c464482d3125a24cc68a802f177e2f3448382df16822db40eb852713420864121802503ca112c231814b07320bea028c301004500be05c8aee80471e940068023018200bc3d3805315962c3456d84bf15ea2bfc53b805100f203ec03d833d066e109c0758a4080f718ac00687b3125a2efc5e6844b008a01f400a84270812075445d81110c8d01463158a77133a2a3c00d82d31dda24b4499892b177e2f645e688b716da2ce41b881fd02c2053c5dd807b01d201441484053805e008c3d287f9001a014c03c87a715de3ddc5388af90c562a7c228892d1912065c19b8427147603ae60180e7802a01f6225813280f300341da83eb00f202d47238cb906960d24130821d0b99014e3d387f90182006c3d9892d177e014c5e68bd9125600343e58ac515de2a247bb8ad514e22be4169862b10823b1405f8161076a03bc369864304be01f2017c02301821e9400687cb128e00bc5658adb097e2bd457f8b070f4e29dc07380f519120cf419b80eb148103d6586800d125a24ac5df85471b462a9452e83490169039e53b8af5161a2c1c36a899d151e006c1698eed125a2efc5ec8bcd116e098c4d082a503fa039a017c7a5005e1e9c3fc800d15de3ddc5388061032e0cdc51d80eb8b4205c40b7402f804603043d287a700361ecc49687f901f229c2011c7a50f4e008c0178b0d15b612fc53b810101d60c5c0f4833c81d72bd43458acb0f6624b45df8bcd001a1a2c53b899d0f96112c07a8045154a03ec0758d230812075462f8d1710720a740f28c5904ee042e088864482032c3457a868b14ee1e94565800d160e18b436a810b0f660c5c19e8337016a08445208aa501f6276c2a38dcb11de234415281010b7609b2085c62d125a24ac5df85471b462a940168a5c81a321444b34061801a2b145388b0101a216ec05c818306960d2451d837b00c100be01187a7005e042c225800d008a03ac0cb883e8217008c017844b0f4e1fe418b8a71032e0cdc1088a3b0203003435183e9009205bc0858714805f248401187a70f4a1fe401740eb869208444348a03084e03ac53c8213035500be225800d13222b147bb8ad514e2034458080f5008a2a7c05f892905aa00bc3d9892d177e2f645e68b41116e348c31788ed14ae075468b82ef10720c14014802509b6192a068c00d0c5a02e40c182d506922a7c1bd80d114ae0ed449681d50fb22efc822402388961e9c00d87a5004604040868acb151e2b6c25f8af514ee0f8c3d98933040624b45e68bd9177e26743e580f5154a348c02280af0812075462f8d17131a0a740f6830503e220a46a04045808a0032088c6d30c8230e43ec410d8ff2008a080c0230f4e006c3d287cb0ff226745658b07151e2b6c25f8af514ee18b436a868b05a61ecc4968bbf17b22f3445b8263054a26843ae80e782c2066a011c7a700361e940068b0d158a2bbc5448f7715aa29c416980b900462c02069c00d076a0fbc3ec83890286259a011c00d15de03d454f802306f602bc022c46f008a122478b814512cd008e4c884130f6624b4499892b179a11441018b391a0e402406e80e714760944439882710fe295c01181d51a2e08c205cc7c510a618b452b8e550172031c0698a3a81f32c345778b0115123ddc3e281b0801b021400640f382221afa051c633014502f606280bc816313ec058400992662db40f288c100120992056c47504d2086c125872f11921352051c92d116e24cc5b6892b05fa0b7c0ef8208811318b436e81d30c8901564d08158808b11e408d402f8cfa2fac1bd400d8f4a0dd4056800d036e016c09180450de61e8c067802f026201542c580a280ab1e9c084806507260b541ea80bf01aa18ac3798054808b)))) (q (q (ReplayFast.packedGroup 6 0x2bd42088aac8127000c04980850546087c39d8bc100060214151821f013700e40284093810a024a01cc5970071024e00180510546087c05287f314ee026c049801e814b000c3b780a500060a8c10f80af80a2026e216809a814b000c53a821f0546014452d80af0772024e2be80398d36148c04980a51d6a0a2414187891152069c01c40af8da60292041c0830029029634d80930a46357c75a409b81860c0c5e040938d36165c06d854f009622a407e8bf7010f0b0c00a408185962f041a480d30326083468684ad189d01f603e89d280ff0fac4e98bc105960d245f2840f01a60494686407d85960d8403f404180060102038c14712f201c203dc1af15ee124a030c58b0a4640bc31485110959017616680e280ab000c1b5405180060522026c3b301a1012657987f315e9011639d869b0a462fdc4828293058601bc14781ad06ee05f415040418fe62b22017c7f314ed00962df80288047000c10f4021829a06e46ea828e803f000c5898af514ba2c1c0ea851e802f06cc53b400d802e000e3d187a70f4a003400f8003004607440848021005e0c5c00d833301b206bc012805d030d0096006802507d23c5a017c0210006008c06781230212007c1bd804102da00bc2928061027900be011807d00a2019416a844b008a0054146807b00b602fc00f81d102a6024c06a8301027a0124369841f0c6218bc02a8b39005e341c2f2804c80ab18bc31882d503aa23bc4428c5f072e0ab2024c44b008a24a403e801500a2003478b8255027d0106011807d00a2019416a844b008a0054006801f03a207540918a790092036402089a30f261494445813d16be09c432280a70da63c5a024c34b16660a7c1864041801a01f453c802300a2019416a807b00b602fc2258045002a007c0e881d50246036406389a3110a22341b88841176e18ac06a830112523fa409e824f1d1635c406e849500c500be1ef8b9916721f8c68387290e4e0132012c00d0fa62d2400f81af0696110421d813b132e29e2010c0030046033c0918109003e0dec1b680870046054c00f81d10302368c4778b8300261f140208385171a12cc12380210a4a09c409e4021803e07446d188ef083e151c0b6805500c9000e010800d003e000c0e881090246033c1b680850896012402d80e7004a006c19980af01b225fc3ea81af0a423f4407040258092021402d80e711520204032844b003e07440c0800d004a14946a6813c804b075416a8547110a268c0fc4003803e021404089db000600bc02480b5004a294452e8a550742259452180a514950096017808113b6021400f809b141a0d444ce8acb160e03ec0cb8e19004a1b4c07740b58cfa2f8476640a58c5a1ecc4968bbf179a2d040b2845081370294024802f0102000c4ed844b001a026c4c28a6b15da2afc01280ef015e037c4c38a83035a19fc0be8aeb002a0b0c21e8761144619f43bc867b0f660ddc31484730ad624ac2f184c9159d009602480810006007c00687cb072225fc3ea84cf004a24b43d9867d1d9a22a4750402585aa2f645e68d171a460bac17681cb053a00941178d30815f112c00680ef01be261c0d6817d14f210f411a82c30541029600f800d062e065c111409b8d1e00bc040800313b602644968bbf179a026c5618a6f1682348c0ea8d1718d620e41c880290e1a03ba04dc02f013224b434780810006112c00f862d013629944b082d5014900be225800d0afa00bc06d824e814b2efc5e6810b0c8d026e316868f0102000c4ed844b001a20fc16a81d51c323454369892d1e2e0264290857d005e0324314409587e200540d3843a81271c84315865a810300341da80d701dd012623780b880430034379844b01de3fe402283c70e82055a00fc01f0041009e4ad82c680431e8c011800d0042009c02d82ff13dd009e3d28023012a04f409180cf02a6024c06a87210092004c0c087c50a4a0034010834905f218ac0608221004e02d4032844b0f4e2a1408482d508a207ac07988dd11f611dc126824b010207fc11940498046048c04a8023027a14940a9809301aa1c8400680210692033c31580c10f4e02d4084806508a223ec04e81ef0135008601180870f4a008c05280cf02a6024c06a81810e3a18ac0248181002602543d3816d0212006c01040a58046021c3d280950046033c049816d01aa18ac3d3801b00921e9c08482d3027a048c29280d900fa014403280bf0149024e00688ed0125026e5f2807d14f1024e04980498b420122049c02302da1e9c00d800d0822016c08480cf012a02bc009818106da01043d280218f8a04f406c80e505a6048c12780c70a4a22dc3cc8dc901e623741b9809b07be044c01082ed04de024a057c0af0896011200fc01f001903a60e481ef0325039e006812903010256172809481a7069c1fa843e81a30fc421e40b9801a069c2258489081605144c340958f46003404a8061084e112c02280e6812b0c0401180d5010a016c0c087c50026033c0a9828711f6256423984630385008e042802280f718fc006407994f2047a034c1dd085601a202ac00d07d6391a011c7a300f2008c00687a5159616142bf8a4115b60a2c03c80230f4a2b2c2bf8adb001a161452081af0afa015418d812b00f62d244c187d3057a3e2421e407b801a06bc0e7405580f2008c2be87a515961614520804914ba) (q (ReplayFast.packedGroup 6 0x16c067805101aa1a0c0e8802300fa036403f816d0156017403240ab82120b4c077800507be224c5ae80ab027901fe028842d002203bc084805100fe0194002894b17820d2416580d30e8206042cb80af024a0296686810480bb029402e407f8b2e01fa017c0230022016c0178130812f0fac0d7809706960da2057d02f0a462f0435885e3095a105c29e82af01e50236046873f024d00be028802f013f02bc01c402f802200bc0c0801300a210b408480cf01de0354003809f03a2075445d88ef11ee2e4c5c18373183a316c0a58b9708e605b412380650186323c673846b1db205ba04fc02f00220124028842d013e019402ec04900a210b40618c8f13a601740d6846908d601bc1f88fb6813f0b2c00880d5027a060408480ef00a2001444988fb182e07bc2cb80db0d62049406c8105201205b2024c0ab00a100be028842d0022027c052802f008a0352017c01101de0424032839b05aa033c0288049133600bc0e840498022033c31580ef0212019400288fb027a1cd443882d50fea104c0e080510a5e1ba40b881d103aa26cc083888b110a2d7c20d810d1aca14ac024812f110e1172097c0ef021201941cd8237041604e409740499366221420d81d50dd21bac0028871009208b40f2887f16460ad415d8daa82e300bc028410585960d2453c8b3303260c4c21c80d3020a3b020b7c3eb070d05ae69b8110813f161c2168463013e188c2448b2f0ae903ce4e5816c801b003407940ad801a02b2051c00d0145000e001834e82d3000c1c14167801a077a0b2c00d0cb50586006832c82bf003414240cd800603320aec00d1b910566006885282af00344df4153801a39da0a8c0031f85053e001816a829b000c3b7414b801a37ca0a4c00307c105160018c4282870034112414180060f6a09fc00d061504ee00684d4826f000c5b4413180060a8a097c00d04fd04ae0018f348253000c7f2412180063fd208fc0030795047600682de823700346e5411380061c5a088c00d1069043600688408217003445b41018006266207ec003160903e600687e281eb000c54640ef80060502075c00314e9039e0018a3e81c7000c56440e180062bf206fc0031625035e0018ad881a3000c57940c9801a1afa060c00d0d7902fe00687d08173000c52d40a180062a8a024c6eb089d0046042800300920214008401f8b76036a008c0030546000c10f801f00a20044216802e8023014405580108127148c5e08c050229004604980110fe62bfc00f8adb014224b4644858300fa2902050c051085a2bfc01f8bbf0ba2115c02ec00300a2165c2918bc113a601f408a85550a1a1c5c050848c8023000c00f8b130546087c05f805100ba000c0498afd0c561a044cc805115b202e40608c89126624ac5b68b3906e223cc39a8be90fba1f7c0f7842d0ace158406e87970a560b3c5468011026629e205fc003043e0a8c0498afd003e014405f8b6d1266322406080ab15b10306001858300fa28fa05fc0030126087c1518afd0d02007c02880e308e602fc05c40318a46274c08a86d3006102fe2c382c48173000c239809315fa18ac340805115b2165c29189d300fa04543698a3f08ae160c3218b77191101760308ee113a500be2cb8bc10a9e1d0200fc00301260144766805d003e00bc151821f0fe62bfc52e862b017223ec4968c890afa02fc56d80c10e361d041398a39151d02fe2c18a410a4640dc06d8eb50dee36d438d874104e606640c28a8e8173000c3f9821f054600140528aa4810f1d043c087830a36021a017c02f00b9029621681b9191e030c23485110029007e001805d00a200bc151821f0fe6007c0528adb015710b416840a58b06290421680da80bb000c0498ecd00a229d457e8fdd16260a8c10f87f900ba02ac55180a5013f018475a85d70dee0b2405f809f12221d02052c00315fa18ac52d8ad9014a224c47d892d191202e454682d30a0502960018afd0ff202ac55187fb14b626645df8bcd1176359426c815d05a62a341f580a48157000c35b8a5b0156224c496876919122a342be80b915b228e43a080c180c23b8405fc523094a018205cc0030b0628fc05ad03701b6061475a8a790dee0b2473040ab800626645df8bcd1176359468b8c6b09b20e64153405d8006003458987fb043e0a8c7ee809315fa29d4766805116d2017455180ab0b0e02d447d894b01c63cd404e84731bfa07bc2b9804b095a17d44ff82c304ce13441fb806f04a6048205ac00300ba02ac2c38aa3160a296c57e8999177e2f3445d8d650da61b6c22b815d05a62a341f58dfd1472012c2918a530ebe005413d83150ae210b464740ab80062a8c5828b1316d2296c57e8ecd15b202ac47d892d1e6a32241f580b48157000c55189990a5e2efc5e688bb0db605741698a8d07d602ac5b68933191202d62c18185147d02ae43681bc80bb000c5828b1315fa296c4cc8ecd0172161c05588fb00b902ae16a862b177e2f3422888bb1aca226463582ef08921b6c1cc80ab016902e6001800d160a2c4c57e867f151a2da44cc8ad9017223ec496894b01c632242c1855b147e1f8c1e881848173003416a862b177e2f3434a845111762264635852d0db60e6405ac1ed037e086a052c00305a62a3422b89990a5e165c0c281bd0096110c3af848d19a210b40d540938006024c57987f31002) (ReplayFast.packedGroup 6 0xa004c0230006002401480e10142037c06880d70d02011c07a80670b0638ec8044047800600a406880e10d0218ac00480d701be02841a0801701c605440a087b3125a24cc495890702162db45cc837102be0b8c09881a5008e000c07080d70c561cd40808229046e002c466821b0282054402b81950091015e09b80fd0456092c09d40498c561cd408080db01ce303c103873703ea0a6407c80b9015a178c4e980fd06ee25e2023c47510da1f746bd4029800600243f987ff15fe267456d8aa515ea18ac3408029151e012416d858301ca1ecc49689331256042c5b68b3906e214b42958b5d14260a5c1ee81fb03b609a43318ce90e5a02c2014c0030fe62bd457f86810c562a940048adb02620d040d28017097e2b2c2bf87b3125a24ac5df8bd9101e39cc085815f2076116401485bb1c72000c2dd828f032a09ac01f80a9017d00a6340857f0f6624ac315815f133a11640a1885b104a24b408582e304520dc44998b6d17762efc81d8935176e203c5ec841301b62904014807700a2016462586eb073a068402380bf0a820462028c1e50b7e0062014c4590afe00041058db300c605ec0628047189600a2004c01700a2008c00480e101420344071805700d3000c644858500cf0074073405781ea037c4958b391a0e03742318bca8013008c02880170fe62bfc5658af5001201360018c890b0a012600e8a4080131fcc5528051151e0b6c57a8aff0d02005c5658131004624ac59c804916b6297457a862b154a2a3c16d892d021601340048cfd1781012657a8aff0c562b2c49682db02161a041e8800980062bd4315892d177e40ec4078463133a155c024902f0b760a3c05f826b20ca0e7c0048a5c80a7000c23181af06ae163c0ca86228093000c231803f0b16148c02680610c4e012421a819480a300bc011404f800606941a080d300931b4c568803e805f000c2c58a391e160b1200dc23d15fd005e3d6800280230b9c001c003010a04c2002c1b902660052001c011000a005c001801b036e07cc3a187f700b5006e0088073002f0014008801b1e2a0e8400b8fd9097a042200bc0110036001478a805701350016042801100360c5c00b8109000a0364199832f03a206dc165802f009e1a9c4e9810f029e06b453c8605088100be00b800500920144084801101b20cbc0db833303a20b2c5e085970d6200bc2168124805f004418b801b0596034c0524005804600140248017027a035408480ef0f52036c09185bb0a4a01a4032839b00fa060400986330a8e00ba002c01700b6042407780110036014404b8065000a252c0c29037016a0f442f1800701f1005e00b8011066e065c12280531482004419b8197048a020c029c2cb0022006c39280b7035e29e4302851b0d4e01442cd83950c522f7c3c340498022006c0298109009206dc197806701b10126084801100360c5c03d80d906660744036804880a7014c00b406d8a46162c4e9806d0102194c08a4053802201cc00d8053062e01ec19b80838fe6039a039c24502d101b623e848114f2272a008c0850021015e0d7834b15ee015c04580ba80af1a4c45480150cea278c28d8217090e1e04078810f01961aca026c1a70a4617e462b401f803e00861f78020803f1a4c454801f035a013200fc6931152007c026c10f0f021e0c2908a2a803f117c1d9817d02fd004600f802300221a4c291840104b200540d3846f0c4a117c147810f1abd007e011808300da035402d8109003e004402b8007009a048c0e88087027a149402b81810c6603b4077863d0a461a9403480d90096027c44988dd11f602ac0b68073095611cc057407388da119476c8fb902de051c7af8072815f0fac034824f0aca19ac06e81ef062902ae1698294813f14943198bd9120e25ac6c48dd901820b5c16c84d7088e0aaa036c01f010600440368a770046037c5658aff0c7a015c583804d0c662974344808715b612fc2bf87b3125a24cc495893517b225ac5b68371176e0b5c16c8cd3177612fc56d80df159601a4520825d018e36242de808f05560b74222406d8366008c03687f301c101b6041801f0022015c0268041013e18f4034824f0fe6039c06b8151017204dc07e80c70d1218cc06687b3125a24cc5ec8bcd02162db40908c8305b221b426b82aa80d340dc0d780db08d211bc147806d0029015e378813507e2015c3a081b9086e01a4147404d809e1a9c0268ed908be043c0aa401f8106004400f8aff14ee2a9407d80231596016c06f8005125a1a941cd808700fa2b6c25f8b070afe18cc3d9810d081a1a2444280c714ba2e5c52082cb03922d5a00fc083002202ac084812300ca008c077839b05aa0354043807d027a060407685250c6604fc2068943018e02fc00f80d8815702ac041802300221fcc08080eb01c2038c0a880a102820b5403e813701fa18cc2a3811111a22214495890b1a461ecc34480b913a61b4c08780c90182117c12480db028a134c14e407d8d4a148c378807d02ea069c23782c9051e1892055c023013f0044043c463205e021c22f810e810f118c81782f102e9020e3d48010809b0b2c0278ed9098e043c0d6817d009901fe0be8a79087d01f6378808680af01c45d186cb0d9206a402b826108560ecc041405d80e20b1c2158188805f24f405f4011810a0144008809f00450046017867d0022))) (q (ReplayFast.packedGroup 6 0x10c0328123019e0b2c017813d049e149403b867d13a6006c01284e3002a31145da803a802b01f416580d300860ae401a80148037274c5e0807d0596034c021808b008e10dc2078bdf01062e0403f8d570aa2186c253401980fa022c023800300b200dc1658048801f00040e0400981de0006000801b001200a40a44009810a008c00c800f00120064035801b000200e408f401b8052021400d80010fe60f1200dc08502620214011800900d600e400cc029010a00643f9801b0001006600080d10d020382007c01f0011000601480850002008a002c00500f200ca000c131009a0104000814d01fa0074073801701c61614068802d007e03d402b80b90f6624b449a8bbf023a2edc4d0808906022f6400e80e701c6161408080d702a2059c00c829d02b60314007402d801201ac0168030809b01740984041802e04c4020800101c204c402e80df026e005c07180d1003a015c034892d12662efc5b6809d025607bc02782cb032607245c886d313a50106004806b00620fac049403380e209e40024001810a00cc0988023000200740048017007e012c010805e807f0024035801d0d3a024402782cb0226096c327809501061d144484033801204c4000873b04720012018c01d00123c640b7807d0166257403d4001810a04c4011803100ea00fc00b804d128e007402580410fe6297457a8aff148201b458380990a3e24b4499892b126a074c0e68bbf16da0dc45db864319a6115c22c8033097e2b6c5dd80011b660b7405e808e8067162c017875f08e600ca020c041159501363f9801d009901d6098802300bb0024035809705720172026c359159500c60428023002e0074004806b009e05e4018824f011a1fcc098807f012612fc57a899d15fe290456d8b07059606741f58a8f123a0394026892b126a028c59c8371176e01d4358811703de2032018c009002e05e4027806b003a023401f87f30262024c57a8aff14820b2c1f58585123a1ecc4968081177e11cc2c58030811b013c004806b012e04c403f82cb012a06b44bc808c812f0fb4130808680070654001409388aa000a048c2f30005022e0d28002810f2c54001408387f6000a03fc817000501f61a08002802300440ec407b85ee000a03cc3b7000501ae1d7800280cf0efc001404f86aa000a013c35700050076042801c800b0a3c00180710009007600e8022800b00ec00280a706bd00760018009068a0072004c0850262008c013804f00ce0022013c027000600e44e98bc1078213b402c88a880cf0ba43f980b9065203d202bc0f50656039a027c023004e002418b8f15009e010c036404f804e002478a806b009d00f6001805700be022c1fa8415148e00f4230847f0259013e3f9804e80c7000c03c8745091617d4612806700c603fc25c8a46809f02e419f80e6804f009c01140378e8225e43c340278006009c0708009009e039c19f80b90f560344340832b01ea0b2c06f80a102020c5c06989d317821b4c38d874101fa005c0718585006e035c0a880778c5601cc2f285e700de23ec5f9809d03de064c0e4816b17220b8c17088ef170602b2037cbbf16c201ba039c62b123211dc23a806f11ba23ec4a58563013a325c07c406f977e241c085864301820b8c1708090809f002418b804e80d7002418b8042809f000c021801c804f009c004807d004e002418b804300ed01260018043008e0b0c16482b9051e01bc44a805908660054214838b009202cc0f34043800606940d78af70572189421b828f07820b240214027804e0024027807280a3000c1e09067102e363c1578818809f000c00e80278006002418b807b0596005c02386b113a6013c21b8bdf081e0fec40b8a790166184c013404f800601ac3f982cb00120c5c0698bc10e822c1c38d89d30f56013c57f8adb15ea005c56584bf00f629042c186810c562a944ce807f004a133c27584e300a223ec0498615091d01465ec89071ce6042c064845905c60b84124821900a10206315892d12662efc5b68b9101d2199a012c003008e419c012846914f101ee00182cb035e081403f8437078101ae004806b00f601f63f982e880f701ac004828b00ef1fcc036ca5d067e2902035c06b00120c5c231806d00e71fcc48e406d800613a4102406b8596002418b80d3006f109c1c04035808e0714012c00307f602cc2444009810a00a4001802500d604c40118009002e054406b80df014200d407a8129003a0b6c073815d008a053201ac0d1002e05440a080e3020223b401b80570172047c07380fd0132056449682e305c22efc5ec8089003216ec34d8059006901ae098802b0011019e0018341062215742bd83f51675018e78484a2804b021409880850046002420880030012005c012801d020600ac3f98aa515b612fc5208a8f00c600a457a406380060b6c0228b0705ea18b452e815d06aa2f0416583d11c6622a202fc69b1152063c5fb811305860b24037801509d6127a02cc1a702ed00e60018bc10606205a015cd87005612b2012c00911da015c1a680370072093c01487f3133a2a945838a5d097e29045658af5078a147c04c862d02b2074c0e6892d05c62f6473980250031015e001869b06820e3468c8401006a11fc01e84148013021400187ab00110126045846900be0e2a023c003068201ac0d6845f148e05f453c40298f56) (q (ReplayFast.packedGroup 4 0xf7c0ae400b8006011401c8bc113a6019c454898b00b100260138523206e036c1ff82b8800f00ac0014005800601f403180431e2a068c025803c80070214014800100aa0004004800f01aa033c315805b002e048c00180050302004c003800d02da00440e8868318b623ec5b68bbf120e04744a7844d17ea030406481cd08b2091c0058087119a0f4427a80f880230014035804f059601fc05b80930c9e06b41f882b90d62274c4ad825b091e10dc041400d800a01ac03e82148007000400b812301aa033c315805b00ca00540b6816307be00340e8868303ee004409e852502ca055c0038317064e000c0fc4011800203540fb80cf0d060f7c0088181000e2dc418b832701ee0362008c001019e1a0c1ef862b00a603641bf889716da09cc38d852300c2412c147400d8002016c032801502da0f7c0b1801702460354067862b044200640c08013000e006c09e813f0a4a24244a68161001a054c06088ef0492093412585e50456218445c80111822192200dc01508c62f04817843700a10066027800300b21d045e04015801e00040048065002e048c06a80cf0c56016c03e8043003206040098007002a0744341802f027a093c29280730bce179403788fb129607d460b886d0456078445c82e3027e046c48484f517090056007800100fa) (ReplayFast.packedGroup 1 0x2140988029010a008c000800901b2005c0918007027a1494002816d010a016c001804506da002c0e8804b064e017c010806502c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2461640 : (runProg 6 (evenMask 217) (s2461640,get4 s2461640 0) p2461640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1603 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h45 h58 h59 h64 h100 h112 h122
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2461640 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3277 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z921,Z3995,Z921,Z921⟩,Z1573,Z2420⟩,⟨⟨(R u71 Z303 71),Z3551,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u70 Z1097 70),(R Z4068 u45 45),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1777 100),Z2649⟩,⟨⟨Z519,Z3791,Z519,Z519⟩,⟨(R Z1344 u59 59),Z4158,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z1993 71),Z2788⟩,⟨⟨(R u7 Z703 7),(R Z3921 u45 45),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1457,Z2227,(R Z2906 u128 128)⟩⟩,⟨⟨⟨Z35,Z3339,Z35,Z35⟩,⟨Z951,Z4013,Z951,Z951⟩,Z1608,(R u112 Z2483 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3593,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1144 71),Z4087,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1839 100),Z2682⟩,⟨⟨Z561,Z3837,Z561,Z561⟩,Z1380,(R u112 Z2051 112),Z2811⟩,⟨⟨(R Z763 u48 48),Z3940,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1492,(R u112 (R u100 Z2267 100) 112),(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3408,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1001,Z4031,Z1001,Z1001⟩,(R Z1639 u128 128),Z2560⟩,⟨⟨Z431,Z3642,Z431,Z431⟩,⟨Z1196,Z4117,Z1196,Z1196⟩,Z1886,Z2726⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3875,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1402,Z2135,Z2836⟩,⟨⟨(R u65 Z821 65),Z3959,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1519,(R (R Z2351 u45 45) u48 48),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3489,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1045,Z4049,Z1045,Z1045⟩,(R u100 Z1720 100),Z2610⟩,⟨⟨Z480,Z3721,Z480,Z480⟩,⟨(R u57 Z1234 57),(R Z4135 u45 45),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1940 70),Z2762⟩,⟨⟨(R u70 Z661 70),Z3902,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1418,(R Z2191 u59 59),Z2856⟩,⟨⟨Z884,Z3977,Z884,Z884⟩,Z1549,Z2380,Z3226⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3317,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,Z4001,Z926,Z926⟩,Z1579,Z2425⟩,⟨⟨(R u71 Z311 71),Z3566,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1103 70),Z4073,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1786,Z2656⟩,⟨⟨Z526,Z3805,Z526,Z526⟩,⟨(R Z1348 u59 59),Z4162,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z2000 71),Z2793⟩,⟨⟨(R u71 Z717 71),Z3927,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1477 u89 89) u125 125),(R u100 Z2251 100),(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3353,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z972,Z4017,Z972,Z972⟩,Z1618,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨(R u1 Z376 1),Z3602,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1152 71),Z4092,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1847 100),(R u100 Z2687 100)⟩,⟨⟨Z572,Z3854,Z572,Z572⟩,Z1384,(R u57 Z2074 57),Z2815⟩,⟨⟨Z777,Z3945,Z777,Z777⟩,Z1500,Z2306,(R u122 (R u121 Z2980 121) 122)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3425,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1013,Z4035,Z1013,Z1013⟩,(R u1 Z1649 1),(R Z2566 u58 58)⟩,⟨⟨Z440,Z3665,Z440,Z440⟩,⟨Z1204,Z4121,Z1204,Z1204⟩,(R Z1900 u69 69),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z618,Z3881,Z618,Z618⟩,Z1406,(R Z2142 u58 58),Z2840⟩,⟨⟨Z845,Z3965,Z845,Z845⟩,Z1525,(R u112 Z2358 112),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3500,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z1054 u69 69),(R Z4054 u45 45),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1725,(R Z2619 u59 59)⟩,⟨⟨Z493,Z3756,Z493,Z493⟩,⟨Z1290,(R Z4139 u45 45),Z1290,Z1290⟩,(R u70 Z1949 70),Z2770⟩,⟨⟨(R u70 Z670 70),Z3907,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1422,(R Z2196 u59 59),(R u64 Z2861 64)⟩,⟨⟨Z895,Z3981,Z895,Z895⟩,Z1558,(R (R Z2404 u45 45) u48 48),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z933,Z4005,Z933,Z933⟩,Z1586,(R u112 Z2463 112)⟩,⟨⟨Z315,Z3572,Z315,Z315⟩,⟨(R u7 Z1120 7),Z4077,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1828 100),Z2665⟩,⟨⟨Z549,Z3823,Z549,Z549⟩,⟨(R (R Z1372 u89 89) u123 123),Z4166,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2005,Z2800⟩,⟨⟨(R u71 Z726 71),Z3931,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1481,(R u100 Z2257 100),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3376,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z977,Z4022,Z977,Z977⟩,Z1625,(R u57 Z2497 57)⟩,⟨⟨(R u65 Z396 65),Z3615,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1158,Z4097,Z1158,Z1158⟩,(R u100 Z1851 100),(R u100 Z2692 100)⟩,⟨⟨Z577,Z3861,Z577,Z577⟩,Z1388,Z2119,Z2820⟩,⟨⟨Z786,Z3949,Z786,Z786⟩,Z1509,(R Z2324 u105 105),Z3052⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3437,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z1027 u5 5),Z4041,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1673 65),(R u122 Z2585 122)⟩,⟨⟨Z459,Z3707,Z459,Z459⟩,⟨Z1214,Z4126,Z1214,Z1214⟩,(R u6 Z1912 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z627 u69 69),Z3887,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1410,(R u122 Z2160 122),Z2845⟩,⟨⟨Z856,Z3969,Z856,Z856⟩,Z1534,Z2362,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3509,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1071 6),Z4059,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1744,Z2639⟩,⟨⟨Z503,Z3776,Z503,Z503⟩,⟨(R Z1294 u58 58),Z4150,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1958,Z2780⟩,⟨⟨(R u70 Z677 70),Z3911,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1434,Z2214,Z2888⟩,⟨⟨Z900,Z3985,Z900,Z900⟩,Z1564,(R u112 Z2411 112),(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3331,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,Z4009,Z942,Z942⟩,(R u64 Z1597 64),(R u112 Z2472 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3578,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z1129 7),Z4083,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1833 100),Z2678⟩,⟨⟨Z553,Z3829,Z553,Z553⟩,Z1376,(R u100 Z2043 100),Z2805⟩,⟨⟨(R u71 Z732 71),Z3935,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1487,(R u112 Z2261 112),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3384,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z994,Z4027,Z994,Z994⟩,(R Z1635 u128 128),(R u57 Z2505 57)⟩,⟨⟨Z421,Z3629,Z421,Z421⟩,⟨Z1186,Z4101,Z1186,Z1186⟩,Z1879,Z2704⟩,⟨⟨Z583,Z3866,Z583,Z583⟩,Z1392,Z2126,Z2830⟩,⟨⟨(R u1 Z804 1),Z3953,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1513,(R (R Z2328 u105 105) u125 125),(R u122 Z3094 122)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3446,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1037,Z4045,Z1037,Z1037⟩,Z1701,Z2594⟩,⟨⟨Z472,Z3713,Z472,Z472⟩,⟨(R u57 Z1226 57),Z4130,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u6 Z1924 6),Z2758⟩,⟨⟨(R u6 Z647 6),Z3898,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1414,Z2172,Z2850⟩,⟨⟨Z866,Z3973,Z866,Z866⟩,Z1541,(R u112 Z2367 112),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3521,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1089 70),Z4063,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1768 u36 36),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z510,Z3784,Z510,Z510⟩,⟨Z1322,Z4154,Z1322,Z1322⟩,(R u7 Z1977 7),Z2784⟩,⟨⟨(R u7 Z694 7),Z3917,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1450,(R Z2221 u123 123),Z2897⟩,⟨⟨Z909,Z3989,Z909,Z909⟩,Z1569,(R u112 Z2415 112),(R u64 Z3269 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3279 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z922,Z3996,Z922,Z922⟩,Z1575,Z2421⟩,⟨⟨(R u71 Z308 71),Z3555,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u70 Z1099 70),Z4070,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1778 100),Z2651⟩,⟨⟨Z521,Z3792,Z521,Z521⟩,⟨(R Z1345 u59 59),Z4159,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1994 71),Z2790⟩,⟨⟨(R u7 Z704 7),(R Z3922 u45 45),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1462,Z2233,(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3341,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z953,Z4014,Z953,Z953⟩,Z1614,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨Z368,Z3596,Z368,Z368⟩,⟨(R u71 Z1146 71),Z4088,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1841 100),(R u100 Z2683 100)⟩,⟨⟨Z567,Z3839,Z567,Z567⟩,Z1381,(R u112 (R u100 Z2054 100) 112),Z2812⟩,⟨⟨Z771,Z3942,Z771,Z771⟩,Z1493,(R u112 Z2268 112),(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨Z141,Z3410,Z141,Z141⟩,⟨Z1002,Z4032,Z1002,Z1002⟩,Z1640,(R Z2562 u58 58)⟩,⟨⟨Z433,Z3645,Z433,Z433⟩,⟨Z1198,Z4118,Z1198,Z1198⟩,Z1889,Z2729⟩,⟨⟨Z609,Z3876,Z609,Z609⟩,Z1403,(R Z2138 u58 58),Z2837⟩,⟨⟨(R u65 Z824 65),Z3960,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1520,(R (R Z2353 u45 45) u48 48),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3491,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1048,Z4050,Z1048,Z1048⟩,(R u100 Z1721 100),(R Z2615 u59 59)⟩,⟨⟨Z481,Z3722,Z481,Z481⟩,⟨(R u57 Z1235 57),(R Z4136 u45 45),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1941 70),Z2764⟩,⟨⟨(R u70 Z664 70),Z3904,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1419,(R Z2193 u59 59),Z2857⟩,⟨⟨Z886,Z3978,Z886,Z886⟩,Z1550,Z2382,(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3318,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z928,Z4002,Z928,Z928⟩,Z1581,Z2427⟩,⟨⟨(R u71 Z312 71),Z3568,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1105,Z4074,Z1105,Z1105⟩,Z1789,Z2658⟩,⟨⟨Z527,Z3806,Z527,Z527⟩,⟨Z1365,Z4163,Z1365,Z1365⟩,(R u71 Z2002 71),Z2794⟩,⟨⟨(R u71 Z720 71),Z3928,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1478 u125 125),(R u112 (R u100 Z2254 100) 112),(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3372,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z973,Z4018,Z973,Z973⟩,Z1619,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z377 1),Z3603,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1153 71),(R Z4093 u45 45),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1848 100),(R u100 Z2689 100)⟩,⟨⟨Z574,Z3858,Z574,Z574⟩,Z1385,(R u57 Z2078 57),Z2817⟩,⟨⟨(R u112 Z778 112),Z3946,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1502,Z2311,(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨Z188,Z3432,Z188,Z188⟩,⟨Z1019,Z4037,Z1019,Z1019⟩,(R u1 Z1650 1),(R Z2567 u58 58)⟩,⟨⟨Z448,Z3666,Z448,Z448⟩,⟨Z1207,Z4122,Z1207,Z1207⟩,(R Z1901 u69 69),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z619,Z3882,Z619,Z619⟩,Z1407,(R Z2143 u58 58),Z2841⟩,⟨⟨Z847,Z3966,Z847,Z847⟩,Z1528,(R u112 Z2359 112),Z3158⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3501,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1057,Z4056,Z1057,Z1057⟩,(R u100 Z1730 100),(R Z2620 u59 59)⟩,⟨⟨Z495,Z3757,Z495,Z495⟩,⟨(R Z1291 u58 58),Z4147,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1950 70),Z2771⟩,⟨⟨(R u70 Z673 70),Z3908,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1425,Z2201,(R u64 Z2870 64)⟩,⟨⟨Z896,Z3982,Z896,Z896⟩,Z1561,(R (R Z2406 u45 45) u48 48),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3324,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,Z4006,Z935,Z935⟩,Z1587,(R u112 Z2465 112)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3574,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1122 7),Z4079,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1829 100),Z2674⟩,⟨⟨Z550,Z3825,Z550,Z550⟩,⟨(R Z1373 u123 123),Z4167,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R (R Z2033 u36 36) u48 48),Z2801⟩,⟨⟨(R u71 Z727 71),Z3932,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1482,(R u100 Z2258 100),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3378,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z986,(R Z4023 u45 45),Z986,Z986⟩,Z1627,(R u57 Z2499 57)⟩,⟨⟨(R u65 Z399 65),Z3616,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1163,Z4098,Z1163,Z1163⟩,Z1852,(R u100 Z2693 100)⟩,⟨⟨Z578,Z3862,Z578,Z578⟩,Z1389,Z2121,Z2821⟩,⟨⟨(R u1 Z795 1),Z3950,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1510,(R (R Z2325 u105 105) u125 125),(R (R Z3076 u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3441,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1032,Z4042,Z1032,Z1032⟩,(R u65 Z1679 65),Z2586⟩,⟨⟨Z463,Z3708,Z463,Z463⟩,⟨(R u57 Z1220 57),Z4127,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1914 6),Z2753⟩,⟨⟨(R Z628 u69 69),Z3895,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1411,Z2161,Z2846⟩,⟨⟨Z858,Z3970,Z858,Z858⟩,Z1535,Z2363,(R u122 Z3201 122)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3512,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1074 6),Z4060,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1746,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z504,Z3778,Z504,Z504⟩,⟨(R Z1295 u58 58),Z4151,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1971 7),Z2781⟩,⟨⟨(R u70 Z679 70),Z3912,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1436,(R (R Z2217 u105 105) u123 123),Z2889⟩,⟨⟨Z902,Z3986,Z902,Z902⟩,Z1565,(R u112 Z2412 112),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3333,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z945,Z4010,Z945,Z945⟩,Z1601,(R u112 Z2474 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3579,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u7 Z1130 7),Z4084,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1834 100),(R u100 Z2679 100)⟩,⟨⟨Z554,Z3830,Z554,Z554⟩,Z1377,(R u112 Z2045 112),Z2806⟩,⟨⟨Z735,Z3936,Z735,Z735⟩,Z1488,(R u112 Z2262 112),(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3385,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z998,Z4028,Z998,Z998⟩,(R Z1636 u128 128),(R u57 Z2506 57)⟩,⟨⟨Z424,Z3632,Z424,Z424⟩,⟨Z1187,Z4113,Z1187,Z1187⟩,Z1880,Z2707⟩,⟨⟨Z586,Z3868,Z586,Z586⟩,Z1393,Z2128,Z2833⟩,⟨⟨(R u1 Z806 1),Z3954,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1516,Z2329,Z3098⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3469,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1039,Z4046,Z1039,Z1039⟩,Z1710,Z2598⟩,⟨⟨Z473,Z3716,Z473,Z473⟩,⟨(R u57 Z1229 57),Z4131,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u6 Z1925 6),Z2759⟩,⟨⟨(R u6 Z648 6),Z3899,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1415,Z2175,Z2853⟩,⟨⟨Z868,Z3974,Z868,Z868⟩,Z1545,(R u112 Z2368 112),Z3211⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3522,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1091 70),Z4064,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1773 100),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z512,Z3786,Z512,Z512⟩,⟨Z1334,Z4155,Z1334,Z1334⟩,(R u7 Z1978 7),Z2785⟩,⟨⟨(R u7 Z695 7),Z3918,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1451,(R (R Z2222 u105 105) u123 123),Z2898⟩,⟨⟨Z913,Z3990,Z913,Z913⟩,Z1570,(R u112 Z2416 112),(R u64 Z3271 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u64 Z3282 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z924,(R Z3997 u45 45),Z924,Z924⟩,Z1576,Z2422⟩,⟨⟨(R u71 Z309 71),Z3563,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u70 Z1100 70),Z4071,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1780 100),Z2652⟩,⟨⟨Z522,Z3801,Z522,Z522⟩,⟨(R Z1346 u59 59),Z4160,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z1997 71),Z2791⟩,⟨⟨(R u7 Z706 7),Z3925,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1468,Z2239,Z2908⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3351,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z954,Z4015,Z954,Z954⟩,Z1615,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨(R u1 Z370 1),Z3598,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1148 71),Z4089,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1842 100),(R u100 Z2685 100)⟩,⟨⟨Z569,Z3840,Z569,Z569⟩,Z1382,(R u57 Z2067 57),Z2813⟩,⟨⟨(R u112 Z772 112),Z3943,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1494,(R u100 Z2269 100),(R u122 (R u121 Z2978 121) 122)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3422,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1003,Z4033,Z1003,Z1003⟩,(R u1 Z1644 1),(R Z2563 u58 58)⟩,⟨⟨Z434,Z3661,Z434,Z434⟩,⟨Z1200,Z4119,Z1200,Z1200⟩,Z1892,Z2736⟩,⟨⟨Z610,Z3878,Z610,Z610⟩,Z1404,(R Z2140 u58 58),Z2838⟩,⟨⟨(R u65 Z830 65),(R Z3961 u45 45),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1522,(R u112 Z2356 112),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3493,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z1051 u69 69),Z4052,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1722 100),(R Z2616 u59 59)⟩,⟨⟨Z484,Z3746,Z484,Z484⟩,⟨Z1237,(R Z4137 u45 45),Z1237,Z1237⟩,(R u70 Z1944 70),Z2765⟩,⟨⟨(R u70 Z667 70),Z3905,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1420,(R Z2194 u59 59),Z2858⟩,⟨⟨Z892,Z3979,Z892,Z892⟩,Z1552,Z2399,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z929,Z4003,Z929,Z929⟩,Z1584,Z2434⟩,⟨⟨(R u71 Z313 71),Z3569,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1110,Z4075,Z1110,Z1110⟩,Z1798,Z2660⟩,⟨⟨Z533,Z3816,Z533,Z533⟩,⟨(R (R Z1370 u89 89) u123 123),Z4164,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z2003 71),Z2796⟩,⟨⟨(R u71 Z721 71),Z3929,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1479 u89 89) u125 125),(R u112 Z2255 112),(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3373,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z975,Z4019,Z975,Z975⟩,Z1621,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z379 1),Z3610,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1155 71),Z4095,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1849 100),(R u100 Z2690 100)⟩,⟨⟨Z575,Z3859,Z575,Z575⟩,Z1386,(R u57 Z2080 57),Z2818⟩,⟨⟨(R u112 Z781 112),Z3947,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1505,Z2317,(R u122 (R u121 Z2982 121) 122)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3433,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1022,Z4038,Z1022,Z1022⟩,Z1661,(R u122 Z2581 122)⟩,⟨⟨Z450,Z3670,Z450,Z450⟩,⟨Z1210,(R Z4123 u45 45),Z1210,Z1210⟩,(R Z1902 u69 69),(R Z2750 u125 125)⟩,⟨⟨Z622,Z3883,Z622,Z622⟩,Z1408,(R u122 Z2155 122),Z2843⟩,⟨⟨Z849,Z3967,Z849,Z849⟩,Z1532,Z2360,(R u64 Z3172 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3505,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1063 6),Z4057,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1731 100),Z2627⟩,⟨⟨Z500,Z3763,Z500,Z500⟩,⟨(R Z1292 u58 58),Z4148,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1951 70),Z2776⟩,⟨⟨(R u70 Z674 70),Z3909,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1427,Z2203,Z2882⟩,⟨⟨Z897,Z3983,Z897,Z897⟩,Z1562,(R u112 Z2409 112),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3327,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z937,Z4007,Z937,Z937⟩,Z1589,(R u112 Z2468 112)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3575,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u7 Z1124 7),Z4080,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1831 100),Z2675⟩,⟨⟨Z551,Z3827,Z551,Z551⟩,(R (R Z1374 u89 89) u123 123),(R u100 Z2038 100),Z2802⟩,⟨⟨(R u71 Z729 71),Z3933,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1485,Z2259,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3380,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z990,Z4025,Z990,Z990⟩,Z1630,(R u57 Z2502 57)⟩,⟨⟨(R u65 Z405 65),Z3617,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1181,Z4099,Z1181,Z1181⟩,(R (R Z1874 u5 5) u45 45),Z2695⟩,⟨⟨Z579,Z3863,Z579,Z579⟩,Z1390,Z2122,Z2823⟩,⟨⟨(R u1 Z798 1),Z3951,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1511,(R Z2326 u125 125),(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3443,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1034,Z4043,Z1034,Z1034⟩,(R (R Z1687 u105 105) u113 113),(R u122 Z2587 122)⟩,⟨⟨Z468,Z3710,Z468,Z468⟩,⟨(R u57 Z1223 57),Z4128,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1915 6),Z2754⟩,⟨⟨Z633,Z3896,Z633,Z633⟩,Z1412,(R Z2165 u105 105),Z2847⟩,⟨⟨Z860,Z3971,Z860,Z860⟩,Z1538,Z2365,(R u122 Z3202 122)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3515,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1077 6),Z4061,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1760,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z506,Z3780,Z506,Z506⟩,⟨Z1312,Z4152,Z1312,Z1312⟩,(R u7 Z1973 7),Z2782⟩,⟨⟨Z686,Z3913,Z686,Z686⟩,Z1439,(R (R Z2219 u105 105) u123 123),Z2892⟩,⟨⟨Z905,Z3987,Z905,Z905⟩,Z1566,(R u112 Z2413 112),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3335,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z947,Z4011,Z947,Z947⟩,(R u64 Z1603 64),(R u112 Z2476 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3589,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1139 71),Z4085,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u100 Z1837 100),Z2680⟩,⟨⟨Z559,Z3833,Z559,Z559⟩,Z1378,(R u112 (R u100 Z2048 100) 112),Z2807⟩,⟨⟨Z739,Z3937,Z739,Z739⟩,Z1490,(R u100 Z2264 100),(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3386,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z999,Z4029,Z999,Z999⟩,(R Z1637 u128 128),Z2541⟩,⟨⟨Z425,Z3633,Z425,Z425⟩,⟨Z1191,(R Z4114 u45 45),Z1191,Z1191⟩,Z1883,Z2721⟩,⟨⟨Z592,Z3873,Z592,Z592⟩,Z1394,Z2130,Z2834⟩,⟨⟨(R u1 Z811 1),Z3957,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1517,Z2346,(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3470,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1041,Z4047,Z1041,Z1041⟩,(R Z1715 u36 36),Z2601⟩,⟨⟨Z474,Z3718,Z474,Z474⟩,⟨(R u57 Z1231 57),(R Z4133 u45 45),(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1935 70),Z2760⟩,⟨⟨(R u6 Z650 6),Z3900,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1416,Z2183,Z2854⟩,⟨⟨Z873,Z3975,Z873,Z873⟩,Z1546,(R u112 Z2369 112),(R u64 Z3219 64)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3524,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u70 Z1093 70),Z4066,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1774 100),Z2647⟩,⟨⟨Z513,Z3787,Z513,Z513⟩,⟨Z1336,Z4156,Z1336,Z1336⟩,(R u71 Z1988 71),Z2786⟩,⟨⟨(R u7 Z697 7),Z3919,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1453,Z2223,Z2901⟩,⟨⟨Z916,Z3993,Z916,Z916⟩,Z1571,(R u112 Z2418 112),(R u64 Z3273 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u64 (R Z3290 u48 48) 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z925,(R Z3998 u45 45),Z925,Z925⟩,Z1578,Z2424⟩,⟨⟨(R u71 Z310 71),Z3564,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u70 Z1102 70),Z4072,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1784,Z2654⟩,⟨⟨Z525,Z3803,Z525,Z525⟩,⟨(R Z1347 u59 59),Z4161,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1999 71),Z2792⟩,⟨⟨(R u71 Z714 71),Z3926,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1476 u89 89) u125 125),(R u112 Z2250 112),(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3352,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z955,Z4016,Z955,Z955⟩,Z1616,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R u1 Z373 1),Z3599,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1150 71),Z4091,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1846 100),Z2686⟩,⟨⟨Z570,Z3841,Z570,Z570⟩,Z1383,(R u57 Z2072 57),Z2814⟩,⟨⟨(R u112 Z775 112),Z3944,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1499,Z2304,(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3424,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1004,Z4034,Z1004,Z1004⟩,(R u1 Z1647 1),(R Z2565 u58 58)⟩,⟨⟨Z437,Z3663,Z437,Z437⟩,⟨Z1202,Z4120,Z1202,Z1202⟩,Z1895,Z2742⟩,⟨⟨Z616,Z3880,Z616,Z616⟩,Z1405,(R Z2141 u58 58),Z2839⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z3962 u45 45),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1523,(R u112 Z2357 112),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3496,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1053 u69 69),Z4053,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1724,(R Z2618 u59 59)⟩,⟨⟨Z490,Z3754,Z490,Z490⟩,⟨Z1269,(R Z4138 u45 45),Z1269,Z1269⟩,(R u70 Z1947 70),Z2766⟩,⟨⟨(R u70 Z668 70),Z3906,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1421,(R Z2195 u59 59),Z2859⟩,⟨⟨Z894,Z3980,Z894,Z894⟩,Z1553,Z2401,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3320,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z931,Z4004,Z931,Z931⟩,Z1585,(R u112 Z2462 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3570,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1116 7),Z4076,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1826 100),Z2662⟩,⟨⟨Z534,Z3817,Z534,Z534⟩,⟨(R (R Z1371 u89 89) u123 123),Z4165,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z2004 71),Z2797⟩,⟨⟨(R u71 Z723 71),Z3930,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1480 u89 89) u125 125),(R u112 Z2256 112),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3375,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z976,Z4021,Z976,Z976⟩,Z1624,(R u57 Z2496 57)⟩,⟨⟨Z391,Z3613,Z391,Z391⟩,⟨(R u71 Z1156 71),Z4096,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1850 100),Z2691⟩,⟨⟨Z576,Z3860,Z576,Z576⟩,Z1387,Z2117,Z2819⟩,⟨⟨(R u112 Z784 112),Z3948,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1508,(R (R Z2323 u105 105) u125 125),(R u122 Z2998 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3436,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1025 u5 5),(R Z4039 u45 45),(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1670 65),Z2583⟩,⟨⟨Z451,Z3689,Z451,Z451⟩,⟨Z1212,Z4125,Z1212,Z1212⟩,Z1905,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z625,Z3884,Z625,Z625⟩,Z1409,(R u122 Z2157 122),Z2844⟩,⟨⟨Z854,Z3968,Z854,Z854⟩,Z1533,Z2361,(R u64 Z3173 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3508,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1065 6),Z4058,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1736,Z2630⟩,⟨⟨Z501,Z3775,Z501,Z501⟩,⟨(R Z1293 u58 58),Z4149,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1952,Z2777⟩,⟨⟨(R u70 Z676 70),Z3910,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1428,Z2205,Z2886⟩,⟨⟨Z898,Z3984,Z898,Z898⟩,Z1563,(R u112 Z2410 112),(R (R Z3262 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3328,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z939,Z4008,Z939,Z939⟩,Z1595,(R u112 Z2470 112)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3577,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u7 Z1127 7),(R Z4081 u45 45),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1832 100),(R u100 Z2676 100)⟩,⟨⟨Z552,Z3828,Z552,Z552⟩,Z1375,(R u112 (R u100 Z2042 100) 112),Z2804⟩,⟨⟨(R u71 Z730 71),Z3934,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1486,(R u112 (R u100 Z2260 100) 112),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3382,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z992,Z4026,Z992,Z992⟩,Z1634,(R u57 Z2503 57)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3620,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1184,Z4100,Z1184,Z1184⟩,(R (R Z1876 u5 5) u45 45),Z2700⟩,⟨⟨Z580,Z3864,Z580,Z580⟩,Z1391,Z2124,Z2824⟩,⟨⟨(R u1 Z800 1),Z3952,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1512,(R (R Z2327 u105 105) u125 125),(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3445,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1035,Z4044,Z1035,Z1035⟩,Z1693,(R Z2590 u113 113)⟩,⟨⟨Z469,Z3712,Z469,Z469⟩,⟨(R u57 Z1225 57),Z4129,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1923 6),Z2755⟩,⟨⟨(R u6 Z638 6),Z3897,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1413,Z2170,Z2849⟩,⟨⟨Z863,Z3972,Z863,Z863⟩,Z1540,(R u112 Z2366 112),(R u122 Z3203 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3519,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1086 70),Z4062,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1763,(R Z2643 u113 113)⟩,⟨⟨Z507,Z3783,Z507,Z507⟩,⟨(R Z1316 u89 89),Z4153,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u7 Z1976 7),Z2783⟩,⟨⟨(R u7 Z691 7),Z3914,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1445,(R (R Z2220 u105 105) u123 123),Z2895⟩,⟨⟨Z907,Z3988,Z907,Z907⟩,Z1567,(R u112 Z2414 112),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3337,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z950,Z4012,Z950,Z950⟩,(R u64 Z1607 64),(R (R u112 Z2482 112) u128 128)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3591,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1142 71),Z4086,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u100 Z1838 100),(R u100 Z2681 100)⟩,⟨⟨Z560,Z3835,Z560,Z560⟩,Z1379,(R u100 Z2049 100),Z2808⟩,⟨⟨(R Z761 u48 48),Z3938,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1491,(R u112 (R u100 Z2266 100) 112),(R u122 (R u121 Z2975 121) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3390,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1000,Z4030,Z1000,Z1000⟩,(R Z1638 u128 128),Z2557⟩,⟨⟨Z428,Z3641,Z428,Z428⟩,⟨Z1194,Z4116,Z1194,Z1194⟩,Z1884,Z2722⟩,⟨⟨(R Z601 u5 5),Z3874,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1395,Z2132,Z2835⟩,⟨⟨Z814,Z3958,Z814,Z814⟩,Z1518,Z2348,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3479,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1043,Z4048,Z1043,Z1043⟩,(R Z1716 u36 36),Z2604⟩,⟨⟨Z478,Z3719,Z478,Z478⟩,⟨(R u57 Z1232 57),(R Z4134 u45 45),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1938 70),Z2761⟩,⟨⟨(R u6 Z653 6),Z3901,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1417,Z2185,Z2855⟩,⟨⟨Z882,Z3976,Z882,Z882⟩,Z1547,(R u112 Z2371 112),(R u64 Z3220 64)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3546,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u70 Z1095 70),Z4067,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1775 100),Z2648⟩,⟨⟨Z516,Z3789,Z516,Z516⟩,⟨Z1339,Z4157,Z1339,Z1339⟩,(R u71 Z1991 71),Z2787⟩,⟨⟨(R u7 Z701 7),Z3920,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1456,Z2226,Z2904⟩,⟨⟨Z919,Z3994,Z919,Z919⟩,Z1572,Z2419,(R u64 Z3275 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2461640 ok2461640)
