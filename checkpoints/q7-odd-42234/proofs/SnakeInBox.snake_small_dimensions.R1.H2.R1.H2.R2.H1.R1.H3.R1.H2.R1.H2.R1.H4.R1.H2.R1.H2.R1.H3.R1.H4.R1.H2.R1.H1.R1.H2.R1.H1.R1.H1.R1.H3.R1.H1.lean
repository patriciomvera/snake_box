import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2314781 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3375425) (lf 548883) (lf 548883)) (lf 139100906021021) (lf 66526963769369) (lf 69826572574823)) (node (node (lf 101715094462613) (lf 3309935) (lf 101715094462613) (lf 101715094462613)) (lf 56629748359235) (lf 68725718556701) (lf 1666398938913718322)) (node (node (lf 12819112095) (lf 2064508) (lf 12819112095) (lf 12819112095)) (lf 7315628109) (lf 9371950412022486253726) (lf 16846250171)) (node (node (lf 7583703085) (lf 128658296356966) (lf 7583703085) (lf 7583703085)) (lf 6107586627) (lf 7584161895) (lf 3195139))) (node (node (node (lf 1433759) (lf 3408201) (lf 1433759) (lf 1433759)) (lf 69823216705591) (lf 119311307448473) (lf 132507192090831)) (node (node (lf 1269787) (lf 3408249) (lf 1269787) (lf 1269787)) (lf 1646665) (lf 139103053717709) (lf 16712130775)) (node (node (lf 6509830169) (lf 117660227125306) (lf 6509830169) (lf 6509830169)) (lf 7449747535) (lf 141302345490653) (lf 139104127525053)) (node (lf 104465954168982) (lf 121510330671253) (lf 16712016073) (lf 3244301))) (node (node (node (lf 117108525703317) (lf 3408215) (lf 117108525703317) (lf 117108525703317)) (lf 1144019320927797406) (lf 104576584825608357357961242) (lf 8855513644349823500462)) (node (node (lf 6241361947) (lf 3359103) (lf 6241361947) (lf 6241361947)) (lf 119311039013061) (lf 69825498701903) (lf 136905775456473)) (node (node (lf 1333122668064800776) (lf 136352864600136) (lf 1333122668064800776) (lf 1333122668064800776)) (lf 16040845519) (lf 9445746396616225063072) (lf 141304358985967)) (node (lf 12416630936) (lf 122610110881991) (lf 131407546245323) (lf 3408153))) (node (node (node (lf 118208171548823) (lf 3490145) (lf 118208171548823) (lf 118208171548823)) (lf 5033746499) (lf 1810525) (lf 141303419363537)) (node (node (lf 14832607389) (lf 128653061865496) (lf 14832607389) (lf 14832607389)) (lf 12175328513094859710530) (lf 140202833862871) (lf 8389615675)) (node (node (lf 3154468903) (lf 131955757547606) (lf 3154468903) (lf 3154468903)) (lf 123709085556937) (lf 61029808136231) (lf 141304359002353)) (node (lf 105016045559963) (lf 66526426882133) (lf 16175177963) (lf 3522857)))) (node (node (node (node (lf 145140366901257) (lf 3522881) (lf 145140366901257) (lf 145140366901257)) (lf 1564735) (lf 136903762043093) (lf 69826572574767)) (node (node (lf 119309428007063) (lf 3441009) (lf 119309428007063) (lf 119309428007063)) (lf 56630687883331) (lf 139103322218715) (lf 2056439)) (node (node (lf 14966579355) (lf 116560447045686) (lf 14966579355) (lf 14966579355)) (lf 15906480331) (lf 53332690051105) (lf 68726792364093)) (node (node (lf 3959873587) (lf 139653412798566) (lf 3959873587) (lf 3959873587)) (lf 14698602707) (lf 66528037642313) (lf 3326211))) (node (node (node (lf 1543675923) (lf 3162443) (lf 1543675923) (lf 1543675923)) (lf 69823216672799) (lf 136904298930329) (lf 132507192058031)) (node (node (lf 10404224882845128286226) (lf 3506553) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 44535120453641) (lf 9298167940976811344028) (lf 17114783927)) (node (node (lf 123705863938201) (lf 128655343566906) (lf 123705863938201) (lf 123705863938201)) (lf 6375989319) (lf 141302345490641) (lf 9445872513899808129212)) (node (lf 135252682399894) (lf 9002984002601856041108) (lf 61030211084387) (lf 3162383))) (node (node (node (lf 1237015) (lf 3539287) (lf 1237015) (lf 1237015)) (lf 4228259873) (lf 121510733439131) (lf 1974385)) (node (node (lf 4093878293) (lf 3473791) (lf 4093878293) (lf 4093878293)) (lf 7969930299079227113608) (lf 52232909938719) (lf 141303956054201)) (node (node (lf 1342130966160048171) (lf 119860995244116) (lf 1342130966160048171) (lf 1342130966160048171)) (lf 62128917192783) (lf 16443613417) (lf 141304358887647)) (node (lf 34638710399027) (lf 118211661586583) (lf 137454793089226) (lf 3522841))) (node (node (node (lf 117658348617879) (lf 3408231) (lf 117658348617879) (lf 117658348617879)) (lf 46734143692867) (lf 53332555816989) (lf 9445818464107210014928)) (node (node (lf 2214846487) (lf 139648178307096) (lf 2214846487) (lf 2214846487)) (lf 119860593524939) (lf 122610245099727) (lf 8255266907)) (node (node (lf 7449468967) (lf 123159932829786) (lf 7449468967) (lf 7449468967)) (lf 1008921229322191048) (lf 13208364209916567142438) (lf 141304358904033)) (node (lf 1126004373065261210) (lf 53332287348761) (lf 15906726093) (lf 3309867)))) (node (node (node (node (lf 630829) (lf 3195205) (lf 630829) (lf 630829)) (lf 8523341883) (lf 123709622509721) (lf 69826438324303)) (node (node (lf 119309428007061) (lf 3539313) (lf 119309428007061) (lf 119309428007061)) (lf 12027736550504854511682) (lf 121510733455517) (lf 16980582645)) (node (node (lf 8191210140627843104918) (lf 126456051843126) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 14832738501) (lf 53332555800657) (lf 14020088513050138345532)) (node (node (lf 34638307680279) (lf 139653681234026) (lf 34638307680279) (lf 34638307680279)) (lf 12544200349672429731860) (lf 16175145191) (lf 3482023))) (node (node (node (lf 3422740499) (lf 3178833) (lf 3422740499) (lf 3422740499)) (lf 140200551866543) (lf 9150593986187843240088) (lf 131407411994831)) (node (node (lf 120409073885339) (lf 3219847) (lf 120409073885339) (lf 120409073885339)) (lf 99135754527527676485877768) (lf 1826911) (lf 9372063017957162926262)) (node (node (lf 3691372583) (lf 139650460008506) (lf 3691372583) (lf 3691372583)) (lf 14027448519) (lf 141302345474257) (lf 69827243532351)) (node (lf 8120639543) (lf 47834326425623) (lf 59930565173323) (lf 3293455))) (node (node (node (lf 47830836387863) (lf 3277149) (lf 47830836387863) (lf 47830836387863)) (lf 3825606689) (lf 122610245001371) (lf 13577312605488510992432)) (node (node (lf 10537361557) (lf 100065759117336) (lf 10537361557) (lf 10537361557)) (lf 8560262142083443753096) (lf 69825364418591) (lf 9445854497302812229816)) (node (node (lf 4094042157) (lf 131955623329876) (lf 4094042157) (lf 4094042157)) (lf 62128917192777) (lf 1908933) (lf 140203773386943)) (node (lf 34638576115755) (lf 8191327264458147414166) (lf 62129722712141) (lf 3277083))) (node (node (node (lf 18143619768341) (lf 3539303) (lf 18143619768341) (lf 18143619768341)) (lf 1459212463857246274) (lf 68725718605901) (lf 9445818464106941382832)) (node (node (lf 4228112411) (lf 1736788) (lf 4228112411) (lf 4228112411)) (lf 5167996997) (lf 140202699612319) (lf 17114833147)) (node (node (lf 16040583343) (lf 138553095848026) (lf 16040583343) (lf 16040583343)) (lf 1728595) (lf 135255904026855) (lf 141303956250849)) (node (lf 4094124077) (lf 53332287332425) (lf 139104396091597) (lf 3473719)))) (node (node (node (node (lf 385055) (lf 3162439) (lf 385055) (lf 385055)) (lf 8523341871) (lf 123709622493385) (lf 110620845065368920025317422)) (node (node (lf 7969822190145161576596) (lf 3473779) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 127008023109831) (lf 139103322218709) (lf 16980549845)) (node (node (lf 6509830175) (lf 138550679928886) (lf 6509830175) (lf 6509830175)) (lf 1695823) (lf 12986944728738600517664) (lf 141304224653533)) (node (node (lf 11437260579666835947542) (lf 138555109113976) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 119311307530389) (lf 132506789404873) (lf 3178761))) (node (node (node (lf 46730922074131) (lf 3391829) (lf 46730922074131) (lf 46730922074131)) (lf 860289795624386718) (lf 52233044189259) (lf 140203773452495)) (node (node (lf 119859250970779) (lf 3441021) (lf 119859250970779) (lf 119859250970779)) (lf 128106595147973) (lf 53332690034719) (lf 206716306915384)) (node (node (lf 3825606695) (lf 123158724870216) (lf 3825606695) (lf 3825606695)) (lf 14966972619) (lf 8302034753247350751392) (lf 1720444884831944766)) (node (lf 991289) (lf 12617969311018801217558) (lf 109412288176133265261609034) (lf 3277077))) (node (node (node (lf 10256632915856673923090) (lf 3375457) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1441184869865881632) (lf 9224371956933029675162) (lf 141303419363565)) (node (node (lf 12684894365) (lf 117657945423896) (lf 12684894365) (lf 12684894365)) (lf 58829174300739) (lf 123710025195727) (lf 2056315)) (node (node (lf 3288719403) (lf 119861129461846) (lf 3288719403) (lf 3288719403)) (lf 114912858317001) (lf 1892455) (lf 9445881521099197104318)) (node (lf 94905178124558541550665754) (lf 9076798001593970114710) (lf 68727060930637) (lf 3375401))) (node (node (node (lf 84628054252196339615170568) (lf 3457387) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 14295867589) (lf 53332555767837) (lf 1007667)) (node (node (lf 6375858207) (lf 1884262) (lf 6375858207) (lf 6375858207)) (lf 6241787981) (lf 8265145767599913156766) (lf 17114816747)) (node (node (lf 7583703087) (lf 131956428636256) (lf 7583703087) (lf 7583703087)) (lf 5704933395) (lf 135255904018630) (lf 1157564758855909600)) (node (lf 68723570860061) (lf 48933972287513) (lf 62129856929895) (lf 3391803))))) (node (node (node (node (node (lf 17314627602) (lf 3408193) (lf 17314627602) (lf 17314627602)) (lf 12685099164) (lf 66526426767385) (lf 62129856897103)) (node (node (lf 119307280507029) (lf 3342703) (lf 119307280507029) (lf 119307280507029)) (lf 47834058006599) (lf 105180088500219139439820828) (lf 2023669)) (node (node (lf 14966595743) (lf 2080894) (lf 14966595743) (lf 14966595743)) (lf 14027432139) (lf 1843297) (lf 16846119099)) (node (node (lf 925745) (lf 131956831289446) (lf 925745) (lf 925745)) (lf 6107586579) (lf 66527500755017) (lf 3219847))) (node (node (node (lf 1695903) (lf 3424585) (lf 1695903) (lf 1695903)) (lf 69823216705583) (lf 136903762026649) (lf 132507192090799)) (node (node (lf 50031738724379) (lf 3424633) (lf 50031738724379) (lf 50031738724379)) (lf 44535120453701) (lf 139103053717661) (lf 16712130743)) (node (node (lf 10625756950164884652056) (lf 119859250413626) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 5302214727) (lf 123710025179345) (lf 9445872513900345131228)) (node (lf 135252682408119) (lf 9003002018649834406084) (lf 136905372803273) (lf 3260685))) (node (node (node (lf 10470228117) (lf 3424599) (lf 10470228117) (lf 10470228117)) (lf 4228358201) (lf 104576584816600607743361050) (lf 9372026984762365821102)) (node (node (lf 2214830101) (lf 3383707) (lf 2214830101) (lf 2214830101)) (lf 128107132035269) (lf 69825498701855) (lf 136905775456441)) (node (node (lf 58827831877675) (lf 138551887888456) (lf 58827831877675) (lf 58827831877675)) (lf 8781650092566125297862) (lf 7181492323) (lf 141304358953199)) (node (lf 16644513974) (lf 135804653084887) (lf 1126030764565946570) (lf 3424537))) (node (node (node (lf 118209782161559) (lf 3514795) (lf 118209782161559) (lf 118209782161559)) (lf 6644359235) (lf 53332555817045) (lf 141303419347177)) (node (node (lf 8117414157133615939732) (lf 131951596797976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 120410416455883) (lf 123710025162911) (lf 8523833451)) (node (node (lf 4228243499) (lf 136353804124246) (lf 4228243499) (lf 4228243499)) (lf 132505178579145) (lf 13208364209916567371846) (lf 141304359002337)) (node (lf 104466222637210) (lf 48934106603545) (lf 139104396091627) (lf 3162411)))) (node (node (node (node (lf 1245321) (lf 3547567) (lf 1245321) (lf 1245321)) (lf 4228341815) (lf 119311441764505) (lf 69826438324327)) (node (node (lf 88520954912905) (lf 3457393) (lf 88520954912905) (lf 88520954912905)) (lf 56630687948871) (lf 123709890977949) (lf 2023635)) (node (node (lf 12819095703) (lf 117659958689846) (lf 12819095703) (lf 12819095703)) (lf 14027432133) (lf 53332690018385) (lf 1711436586065690716)) (node (node (lf 3691405331) (lf 131957099724906) (lf 3691405331) (lf 3691405331)) (lf 119861130461395) (lf 8121098345) (lf 3350935))) (node (node (node (lf 1812111379) (lf 3195211) (lf 1812111379) (lf 1812111379)) (lf 105015911309487) (lf 136903761928345) (lf 140203907735759)) (node (node (lf 10404368998033204142098) (lf 3539321) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 57729796874309) (lf 9298167940976811278492) (lf 16577781975)) (node (node (lf 88521290514584) (lf 131953878499386) (lf 88521290514584) (lf 88521290514584)) (lf 7449731143) (lf 141302345490593) (lf 9335178535360133824700)) (node (lf 1515577) (lf 9003002017000365523092) (lf 67627415085163) (lf 3211535))) (node (node (node (lf 30238247673875) (lf 3359067) (lf 30238247673875) (lf 30238247673875)) (lf 4094107697) (lf 121510733373595) (lf 62129856946225)) (node (node (lf 6241361941) (lf 3506559) (lf 6241361941) (lf 6241361941)) (lf 8560226109437932765320) (lf 69825364451407) (lf 136904835801273)) (node (node (lf 3288703019) (lf 123159530176596) (lf 3288703019) (lf 3288703019)) (lf 53331750395977) (lf 15906709701) (lf 141304358887615)) (node (lf 34638710399019) (lf 122609976533143) (lf 137454927306954) (lf 3162395))) (node (node (node (lf 117659959230615) (lf 3424615) (lf 117659959230615) (lf 117659959230615)) (lf 46734412128323) (lf 51133398294605) (lf 9445818464107210014896)) (node (node (lf 4228128799) (lf 1490998) (lf 4228128799) (lf 4228128799)) (lf 128656686547147) (lf 140202699612375) (lf 8255266875)) (node (node (lf 7449600047) (lf 126458467762266) (lf 7449600047) (lf 7449600047)) (lf 1080978823360118984) (lf 13208364209366475784230) (lf 141304224751857)) (node (lf 137451571470490) (lf 66526426882121) (lf 139104127639757) (lf 3359031)))) (node (node (node (node (lf 147339658756124) (lf 3227973) (lf 147339658756124) (lf 147339658756124)) (lf 4228309039) (lf 136903762043081) (lf 69826438324271)) (node (node (lf 101715631349897) (lf 3359091) (lf 101715631349897) (lf 101715631349897)) (lf 118211393167559) (lf 139103053766861) (lf 2040053)) (node (node (lf 1318945) (lf 128655075131446) (lf 1318945) (lf 1318945)) (lf 15906480325) (lf 53332555800609) (lf 14020088513050138345532)) (node (node (lf 30239992635415) (lf 136355548954736) (lf 30239992635415) (lf 30239992635415)) (lf 12544182333624451366932) (lf 16712016103) (lf 3514795))) (node (node (node (lf 5570224147) (lf 3211601) (lf 5570224147) (lf 5570224147)) (lf 140200551866527) (lf 9150593986187843141784) (lf 131407411994799)) (node (node (lf 120409073901723) (lf 3375485) (lf 120409073901723) (lf 120409073901723)) (lf 99135754527527676485861384) (lf 53332690034775) (lf 2039929)) (node (node (lf 6912598055) (lf 116561655005256) (lf 6912598055) (lf 6912598055)) (lf 14966989007) (lf 123709890896033) (lf 69826438225983)) (node (lf 3825655833) (lf 52232641372183) (lf 59930565173291) (lf 3326223))) (node (node (node (lf 47832447000599) (lf 3162463) (lf 47832447000599) (lf 47832447000599)) (lf 1441185969646010416) (lf 120410684874907) (lf 13577312605488510795824)) (node (node (lf 12684861595) (lf 102264782405656) (lf 12684861595) (lf 12684861595)) (lf 1663051) (lf 105784551419033653416149022) (lf 9187586568371679461560)) (node (node (lf 7315267629) (lf 136353669906516) (lf 7315267629) (lf 7315267629)) (lf 12396644407632502292552) (lf 2007277) (lf 9445881521099734106334)) (node (lf 34638576115739) (lf 9076798002144061571222) (lf 62129722712109) (lf 3522847))) (node (node (node (lf 13745439023113) (lf 3359083) (lf 13745439023113) (lf 13745439023113)) (lf 117111747322053) (lf 68725718605853) (lf 9445818463007429755056)) (node (node (lf 6375596059) (lf 1753174) (lf 6375596059) (lf 6375596059)) (lf 6241755211) (lf 140202699579599) (lf 16980599019)) (node (node (lf 130854635831471) (lf 139652607492186) (lf 130854635831471) (lf 130854635831471)) (lf 5839167571) (lf 130857454854342) (lf 1157564759124410608)) (node (lf 4094124061) (lf 66526963769429) (lf 16980484301) (lf 3506487)))) (node (node (node (node (lf 647199) (lf 3227975) (lf 647199) (lf 647199)) (lf 8523341855) (lf 136904298930389) (lf 110621361574202983892762670)) (node (node (lf 7969822186296669536392) (lf 3539315) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 117661570236615) (lf 123709890928797) (lf 2007253)) (node (node (lf 2214830105) (lf 139650191573046) (lf 2214830105) (lf 2214830105)) (lf 5436465227) (lf 12986944728738332016672) (lf 141304224653501)) (node (node (lf 11437233557518980268054) (lf 139654620758136) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 121510330785941) (lf 136904835915977) (lf 3211529))) (node (node (node (lf 46731190542357) (lf 3424597) (lf 46731190542357) (lf 46731190542357)) (lf 1144019321196298414) (lf 52233044189211) (lf 140203773452463)) (node (node (lf 1286173) (lf 3473789) (lf 1286173) (lf 1286173)) (lf 119311039013063) (lf 53332690001999) (lf 1693419987324829752)) (node (node (lf 1333122668064800806) (lf 126457259802696) (lf 1333122668064800806) (lf 1333122668064800806)) (lf 16040714443) (lf 9445746397716005191840) (lf 14093884496544365527102)) (node (lf 8120639513) (lf 12617996333166656798742) (lf 109412288176133265261609002) (lf 3326229))) (node (node (node (lf 10256777031044749778962) (lf 3408225) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 4765294659) (lf 9224371956933029609626) (lf 132507192107217)) (node (node (lf 14832378013) (lf 119856968712216) (lf 14832378013) (lf 14832378013)) (lf 58829979639883) (lf 140202833862875) (lf 8523849851)) (node (node (lf 3288719399) (lf 123159664394326) (lf 3288719399) (lf 3288719399)) (lf 132505178595533) (lf 57731273482279) (lf 9445881518900173848766)) (node (lf 94905178124558541550600218) (lf 1777753) (lf 68727060930605) (lf 3408169))) (node (node (node (lf 84628054252200188107210760) (lf 3309933) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 116561924391109) (lf 68725987057741) (lf 811091)) (node (node (lf 86441664369572614550798358) (lf 1917034) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 7315529805) (lf 9371954918371161194654) (lf 17114816731)) (node (node (lf 7583703087) (lf 136354475212896) (lf 7583703087) (lf 7583703087)) (lf 6107619411) (lf 1908841) (lf 1157563659344281824)) (node (lf 8389107757) (lf 66526426865689) (lf 69826572574827) (lf 3522875))))) (node (node (node (node (node (lf 1122313) (lf 3440961) (lf 1122313) (lf 1122313)) (lf 16912982202) (lf 123709622509781) (lf 62129856897071)) (node (node (lf 101715631349911) (lf 3375473) (lf 101715631349911) (lf 101715631349911)) (lf 56630151028807) (lf 123709890978005) (lf 2056437)) (node (node (lf 10671579287) (lf 102266795671606) (lf 10671579287) (lf 10671579287)) (lf 13758980293) (lf 53332690051161) (lf 9372081034554964132026)) (node (node (lf 1450158) (lf 136354877866086) (lf 1450158) (lf 1450158)) (lf 14430150867) (lf 8121032807) (lf 3227907))) (node (node (node (lf 1695919) (lf 3457353) (lf 1695919) (lf 1695919)) (lf 69823216705567) (lf 136904298930377) (lf 140203907735783)) (node (node (lf 32437673615379) (lf 3449251) (lf 32437673615379) (lf 32437673615379)) (lf 48933166964805) (lf 9298167940976811344076) (lf 17114783975)) (node (node (lf 123705863954589) (lf 123157785346106) (lf 123705863954589) (lf 123705863954589)) (lf 6375989323) (lf 141302345490649) (lf 9445872513900345131196)) (node (lf 1107989974287310998) (lf 8117540287063797563540) (lf 1117024664621465800) (lf 3293453))) (node (node (node (lf 14228324501) (lf 3473751) (lf 14228324501) (lf 14228324501)) (lf 4228358177) (lf 104576584825607806998102042) (lf 9372026984762097385646)) (node (node (lf 4093911069) (lf 3408255) (lf 4093911069) (lf 4093911069)) (lf 128107668971721) (lf 52232909938767) (lf 141303956185305)) (node (node (lf 58827831894059) (lf 139651399532616) (lf 58827831894059) (lf 58827831894059)) (lf 1712209) (lf 6913024067) (lf 141304358953183)) (node (lf 16644513944) (lf 122609976631495) (lf 137454927315179) (lf 3473689))) (node (node (node (lf 118209782210711) (lf 3539297) (lf 118209782210711) (lf 118209782210711)) (lf 97322144410151951708749891) (lf 53332555817037) (lf 141303419314385)) (node (node (lf 1302559) (lf 136349643374616) (lf 1302559) (lf 1302559)) (lf 129207314784459) (lf 140202833862863) (lf 8523833435)) (node (node (lf 7449468971) (lf 138552827412566) (lf 7449468971) (lf 7449468971)) (lf 132506252353741) (lf 13208364209916567371814) (lf 141304358969585)) (node (lf 137451705696443) (lf 53332287348809) (lf 132507057873101) (lf 3244331)))) (node (node (node (node (lf 1638537) (lf 3424579) (lf 1638537) (lf 1638537)) (lf 4228341807) (lf 123709622509769) (lf 61030076833871)) (node (node (lf 101715631349909) (lf 3482023) (lf 101715631349909) (lf 101715631349909)) (lf 12027664488512367419458) (lf 121510733455565) (lf 2056403)) (node (node (lf 14966579351) (lf 119858981978166) (lf 14966579351) (lf 14966579351)) (lf 14832771277) (lf 53332690018337) (lf 1711436586065690684)) (node (node (lf 3959840787) (lf 136355146301546) (lf 3959840787) (lf 3959840787)) (lf 1744981) (lf 7584161865) (lf 3416479))) (node (node (node (lf 3422724115) (lf 3244363) (lf 3422724115) (lf 3422724115)) (lf 105015911309471) (lf 9150593986187843240136) (lf 140203907735727)) (node (node (lf 102815008792731) (lf 3187075) (lf 102815008792731) (lf 102815008792731)) (lf 99135754527527676485877828) (lf 9298154428528259072156) (lf 16577781943)) (node (node (lf 123156108132508) (lf 136351925076026) (lf 123156108132508) (lf 123156108132508)) (lf 7449862223) (lf 123709890961617) (lf 9445872510601273245884)) (node (lf 466999) (lf 9003002018649834291348) (lf 61030211084363) (lf 3244303))) (node (node (node (lf 47830433718291) (lf 3391835) (lf 47830433718291) (lf 47830433718291)) (lf 4094107681) (lf 122610245066955) (lf 62129722499121)) (node (node (lf 6241624093) (lf 3539327) (lf 6241624093) (lf 6241624093)) (lf 8560262138234951729288) (lf 69825364451359) (lf 9445854497302812360920)) (node (node (lf 4094009387) (lf 126458065109076) (lf 4094009387) (lf 4094009387)) (lf 62127843418185) (lf 1941737) (lf 141304358756543)) (node (lf 33539064487979) (lf 135804653068439) (lf 1941613) (lf 3195163))) (node (node (node (lf 117659959279767) (lf 3457383) (lf 117659959279767) (lf 117659959279767)) (lf 46734412161093) (lf 68725718605909) (lf 8892402629997261095088)) (node (node (lf 6375612447) (lf 1523770) (lf 6375612447) (lf 6375612447)) (lf 1679437) (lf 122610245099679) (lf 8255135803)) (node (node (lf 12819243183) (lf 128657491050586) (lf 12819243183) (lf 12819243183)) (lf 1080987069898670284) (lf 131407277777095) (lf 141304224751841)) (node (lf 137451705688218) (lf 48934106505241) (lf 16980517101) (lf 3408183)))) (node (node (node (node (lf 1679517) (lf 3260741) (lf 1679517) (lf 1679517)) (lf 4228309023) (lf 119311441666201) (lf 69826438291535)) (node (node (lf 6789122479188201341064) (lf 3391859) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 127007486189767) (lf 139103053766813) (lf 16712114389)) (node (node (lf 2214846489) (lf 131953610063926) (lf 2214846489) (lf 2214846489)) (lf 15906611405) (lf 53332555735073) (lf 1711436585126035516)) (node (node (lf 34638307581975) (lf 138554572243056) (lf 34638307581975) (lf 34638307581975)) (lf 12544200348022960848916) (lf 15638257865) (lf 3547567))) (node (node (node (lf 3422773267) (lf 3342673) (lf 3422773267) (lf 3422773267)) (lf 140200551833775) (lf 9150593986187708924056) (lf 140203773485263)) (node (node (lf 102265185861787) (lf 3391869) (lf 102265185861787) (lf 102265185861787)) (lf 114912455614661) (lf 53332690034767) (lf 206716307046488)) (node (node (lf 6912663591) (lf 117661166649416) (lf 6912663591) (lf 6912663591)) (lf 16040730831) (lf 141302345441441) (lf 1720444884832075870)) (node (lf 8120639543) (lf 12617996333166656897094) (lf 61030076801099) (lf 3178773))) (node (node (node (lf 47832446984211) (lf 3318163) (lf 47832446984211) (lf 47832446984211)) (lf 1441185969646010400) (lf 9224371956933029675210) (lf 13577312605488242360368)) (node (node (lf 14832345243) (lf 109961363914776) (lf 14832345243) (lf 14832345243)) (lf 50032947060803) (lf 105785658228184424664121374) (lf 9445854497302006923448)) (node (node (lf 7315365933) (lf 138552693194836) (lf 7315365933) (lf 7315365933)) (lf 12396716465226540220488) (lf 1941701) (lf 9445881521099734106302)) (node (lf 94902964506261946789871642) (lf 9076770979996205891734) (lf 68726792478797) (lf 3211553))) (node (node (node (lf 84628054144109948558278664) (lf 3391851) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 13758963909) (lf 53332555767885) (lf 1007715)) (node (node (lf 4228112407) (lf 1785946) (lf 4228112407) (lf 4228112407)) (lf 7315497035) (lf 140202699579551) (lf 16980599003)) (node (node (lf 1450033) (lf 126458870415456) (lf 1450033) (lf 1450033)) (lf 6107603027) (lf 135255501365446) (lf 1157564759124410592)) (node (lf 8389107771) (lf 53332287332377) (lf 1135039063399416012) (lf 3522871)))) (node (node (node (node (lf 647215) (lf 3342663) (lf 647215) (lf 647215)) (lf 34638576148527) (lf 123709622493337) (lf 132507192090855)) (node (node (lf 7969822190145161576584) (lf 3252619) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 126457663258823) (lf 139103322218701) (lf 17114800375)) (node (node (lf 53328528777241) (lf 109963645616186) (lf 53328528777241) (lf 53328528777241)) (lf 5436465223) (lf 12986944727638820388896) (lf 141304224522429)) (node (node (lf 11437260579666835849238) (lf 139654889193596) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 134704738771141) (lf 16712081641) (lf 3178765))) (node (node (node (lf 1243008891927830546) (lf 3473749) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 1144019321196298398) (lf 51133398278171) (lf 9372026984762366017742)) (node (node (lf 1946378261) (lf 3506557) (lf 1946378261) (lf 1946378261)) (lf 114912455614601) (lf 69825498701911) (lf 1693419987324829752)) (node (node (lf 1333122668064718856) (lf 128656283091016) (lf 1333122668064718856) (lf 1333122668064718856)) (lf 14966972615) (lf 9445746397716005126304) (lf 1720444884026638398)) (node (lf 8120639513) (lf 122610110882003) (lf 109412288167125515646877738) (lf 3227927))) (node (node (node (lf 10256777044239291965458) (lf 3440993) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 5033730115) (lf 9224362949183415074970) (lf 141303419363561)) (node (node (lf 12684861589) (lf 123155503644696) (lf 12684861589) (lf 12684861589)) (lf 58829979607107) (lf 123710025195679) (lf 8389615723)) (node (node (lf 4228259887) (lf 126458199326806) (lf 4228259887) (lf 4228259887)) (lf 123709085573321) (lf 61029808365639) (lf 9408965512754617893054)) (node (lf 94905178115550791936065562) (lf 53332287348821) (lf 13429734148749316948012) (lf 3424553))) (node (node (node (lf 84628054252200188107194376) (lf 3342701) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1630279) (lf 68725987057693) (lf 811059)) (node (node (lf 10805829787) (lf 1966192) (lf 10805829787) (lf 10805829787)) (lf 6241755205) (lf 9371954918371161129118) (lf 17114816699)) (node (node (lf 401453) (lf 138553498501216) (lf 401453) (lf 401453)) (lf 5839151171) (lf 66528037642343) (lf 3162371)) (node (lf 8389107741) (lf 66526963769417) (lf 62129856929871) (lf 3277117))))) (node (node (node (node (node (lf 4899151881) (lf 3473729) (lf 4899151881) (lf 4899151881)) (lf 16912982172) (lf 119311441764553) (lf 69826572574799)) (node (node (lf 101715094462601) (lf 3408241) (lf 101715094462601) (lf 101715094462601)) (lf 56630687899719) (lf 123709890977997) (lf 2007251)) (node (node (lf 12819095707) (lf 109963377180726) (lf 12819095707) (lf 12819095707)) (lf 14832738507) (lf 53332690051153) (lf 2072701)) (node (node (lf 1966257) (lf 138553901154406) (lf 1966257) (lf 1966257)) (lf 14698586323) (lf 7047274569) (lf 3260675))) (node (node (node (lf 13825851550) (lf 3490121) (lf 13825851550) (lf 13825851550)) (lf 69823216672815) (lf 123709622395033) (lf 132507192058063)) (node (node (lf 50031738707987) (lf 3473785) (lf 50031738707987) (lf 50031738707987)) (lf 48933703852103) (lf 8265136760400524181660) (lf 17114783959)) (node (node (lf 123705863954585) (lf 126456320278586) (lf 123705863954585) (lf 123705863954585)) (lf 7449731147) (lf 123710025179297) (lf 9445872513900345000124)) (node (lf 135252279746710) (lf 9003002018649834406036) (lf 1925227) (lf 3326221))) (node (node (node (lf 14228357269) (lf 3490135) (lf 14228357269) (lf 14228357269)) (lf 4228325409) (lf 121510733439179) (lf 9372022478413690945710)) (node (node (lf 6241394717) (lf 3441023) (lf 6241394717) (lf 6241394717)) (lf 8560262142083443769540) (lf 69825364451415) (lf 141303956185273)) (node (node (lf 1342104577880981547) (lf 117661971955796) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 53331750412361) (lf 7181459523) (lf 141304358953151)) (node (lf 1531963) (lf 122609976631447) (lf 130857723322570) (lf 3490073))) (node (node (node (lf 100066162573463) (lf 3359079) (lf 100066162573463) (lf 100066162573463)) (lf 1613893) (lf 68725987057755) (lf 141303419314353)) (node (node (lf 2214846491) (lf 138548666662936) (lf 2214846491) (lf 2214846491)) (lf 129207314800843) (lf 140202833862815) (lf 8523833403)) (node (node (lf 4228243495) (lf 139652339056726) (lf 4228243495) (lf 4228243495)) (lf 132506252353737) (lf 13208337187768711561254) (lf 141304358969569)) (node (lf 1126004373065261210) (lf 66526963769431) (lf 16980484331) (lf 3260715)))) (node (node (node (node (lf 368669) (lf 3178821) (lf 368669) (lf 368669)) (lf 4228341791) (lf 136904298930391) (lf 61030076833839)) (node (node (lf 101715094446217) (lf 3506545) (lf 101715094446217) (lf 101715094446217)) (lf 12027736546106405347394) (lf 139103053766869) (lf 137455464251602)) (node (node (lf 14966841503) (lf 123157516910646) (lf 14966841503) (lf 14966841503)) (lf 15906513101) (lf 53332689952801) (lf 1711436586065559612)) (node (node (lf 1499191) (lf 138554169589866) (lf 1499191) (lf 1499191)) (lf 12544200349672429731908) (lf 8121032777) (lf 3449251))) (node (node (node (lf 1812127763) (lf 3342667) (lf 1812127763) (lf 1812127763)) (lf 140200551866551) (lf 8265118743802991411352) (lf 140203773485287)) (node (node (lf 120407194837147) (lf 3195259) (lf 120407194837147) (lf 120407194837147)) (lf 99135754527523827993837576) (lf 9298167940976408625308) (lf 16577650871)) (node (node (lf 123156108132504) (lf 138550948364346) (lf 123156108132504) (lf 123156108132504)) (lf 14027448523) (lf 141302345474265) (lf 2089087)) (node (lf 3825655833) (lf 1761367) (lf 61030211084331) (lf 3260687))) (node (node (node (lf 30238650343447) (lf 3440987) (lf 30238650343447) (lf 30238650343447)) (lf 4094042145) (lf 122610245066907) (lf 13577312605488510992464)) (node (node (lf 10805813403) (lf 1245208) (lf 10805813403) (lf 10805813403)) (lf 8560262142083443769480) (lf 69825364418639) (lf 9445854497302812360888)) (node (node (lf 7315234859) (lf 128657088397396) (lf 7315234859) (lf 7315234859)) (lf 62128917192781) (lf 2007273) (lf 140204310388959)) (node (lf 33539064487963) (lf 9076798002144061571270) (lf 68727060930667) (lf 3244315))) (node (node (node (lf 1253401) (lf 3506535) (lf 1253401) (lf 1253401)) (lf 1459208065542299714) (lf 51133398294557) (lf 9445818464107209818288)) (node (node (lf 2080595991) (lf 1638472) (lf 2080595991) (lf 2080595991)) (lf 5436448843) (lf 140202699612367) (lf 114248139091603012690067514)) (node (node (lf 16040468655) (lf 131956025983066) (lf 16040468655) (lf 16040468655)) (lf 1080987069898653896) (lf 1108016365787996358) (lf 141304224686305)) (node (lf 1548349) (lf 66526426882073) (lf 16175177933) (lf 3424567)))) (node (node (node (node (lf 1671324) (lf 3342661) (lf 1671324) (lf 1671324)) (lf 8523341879) (lf 136903762043033) (lf 69826438291503)) (node (node (lf 7969714099905612644488) (lf 3424627) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 127008023060679) (lf 123709890928845) (lf 2072821)) (node (node (lf 53328528793625) (lf 136351656640566) (lf 53328528793625) (lf 53328528793625)) (lf 8707854109071898132676) (lf 12986944728738600517712) (lf 141304224719037)) (node (node (lf 11437260579666835947558) (lf 139654083887216) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 12544200349672429617172) (lf 136905372803303) (lf 3383707))) (node (node (node (lf 1220629) (lf 3375445) (lf 1220629) (lf 1220629)) (lf 140200551833759) (lf 1794139) (lf 140203773485231)) (node (node (lf 119857371906203) (lf 3416479) (lf 119857371906203) (lf 119857371906203)) (lf 119310502125765) (lf 69825498701915) (lf 206716307046456)) (node (node (lf 56628540203047) (lf 119860189937736) (lf 56628540203047) (lf 56628540203047)) (lf 13893198023) (lf 9445746397716005191888) (lf 1720444884832075838)) (node (lf 466969) (lf 12617996333166656897046) (lf 61030076801067) (lf 3227925))) (node (node (node (lf 47832447049751) (lf 3342687) (lf 47832447049751) (lf 47832447049751)) (lf 1441185969377509408) (lf 8191345281055680184474) (lf 13577312604388730732592)) (node (node (lf 10805813397) (lf 116558433779736) (lf 10805813397) (lf 10805813397)) (lf 58829979623499) (lf 123710025195735) (lf 9445854496202495295672)) (node (node (lf 1433647) (lf 139652204838996) (lf 1433647) (lf 1433647)) (lf 12396716473473078771788) (lf 134156258181316) (lf 9445881521099733975230)) (node (lf 94905178124558541550665770) (lf 9076798002144061472918) (lf 68726792478765) (lf 3277089))) (node (node (node (lf 84628054252200188107210772) (lf 3441003) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 14295834821) (lf 68725987057749) (lf 1007699)) (node (node (lf 6375596055) (lf 1835104) (lf 6375596055) (lf 6375596055)) (lf 5436448837) (lf 9371954918371161194702) (lf 16980598971)) (node (node (lf 401455) (lf 128657893703776) (lf 401455) (lf 401455)) (lf 5704933443) (lf 1108016365787996358) (lf 1157564759124345056)) (node (lf 68723570860077) (lf 66526426865737) (lf 1957999) (lf 3359035)))) (node (node (node (node (lf 148439304618014) (lf 3375433) (lf 148439304618014) (lf 148439304618014)) (lf 34638576148511) (lf 136903762026697) (lf 140203907735787)) (node (node (lf 7969822190145161560200) (lf 3375481) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 126458200178887) (lf 139103322218653) (lf 16712130791)) (node (node (lf 6509830173) (lf 116560715481146) (lf 6509830173) (lf 6509830173)) (lf 6376005711) (lf 123710025212113) (lf 139104664527037)) (node (lf 105015777091735) (lf 119311307415701) (lf 16175145161) (lf 3195149))) (node (node (node (lf 1243039678521843730) (lf 3359063) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 1144019321196232862) (lf 104576584825608357357961290) (lf 9372026984762366017710)) (node (node (lf 4093878299) (lf 3539325) (lf 4093878299) (lf 4093878299)) (lf 128107668906183) (lf 53332690001951) (lf 141303956299993)) (node (node (lf 10920940896786848202760) (lf 131954818023496) (lf 10920940896786848202760) (lf 10920940896786848202760)) (lf 16040714439) (lf 9445746397715736690848) (lf 14093884496544365527102)) (node (lf 136901614297241) (lf 119311441748167) (lf 109412288176132714901618730) (lf 3277079))) (node (node (node (lf 100615985504407) (lf 3473761) (lf 100615985504407) (lf 100615985504407)) (lf 6644342851) (lf 9224371956382669815962) (lf 132507192074449)) (node (node (lf 14832345237) (lf 126454038577176) (lf 14832345237) (lf 14832345237)) (lf 12175256455500821782594) (lf 123710025162959) (lf 8389615707)) (node (node (lf 7449485359) (lf 128657222615126) (lf 7449485359) (lf 7449485359)) (lf 132506252353743) (lf 56631493189671) (lf 141304359002361)) (node (lf 94905178124557991190806554) (lf 48934106603593) (lf 13429788191944845393964) (lf 3457321))) (node (node (node (lf 84122774184073) (lf 3285391) (lf 84122774184073) (lf 84122774184073)) (lf 47833655337027) (lf 68725718556749) (lf 679987)) (node (node (lf 10805829783) (lf 2031736) (lf 10805829783) (lf 10805829783)) (lf 7315497029) (lf 9371954918370892693662) (lf 16846250203)) (node (node (lf 7583703085) (lf 139653010145376) (lf 7583703085) (lf 7583703085)) (lf 5839151123) (lf 62129454243913) (lf 3187075)) (node (lf 11658900734477227884572) (lf 53332287234073) (lf 62129856929839) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p2314781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x298441c4b8187f606ec35c4b7f838602525bec84710c61fca5bdc841116e2252451c1bb02421ae428c878f8f1e228a4f9c9f316d12de60c1813e96ef048428c4b7595ca227a5b9c053076d2dc637c85c496df060c3284b6d86e60e3a5b5c5fb0e692da61b983908f3b004c16f88290f392d9e37a84890e4d2d960908ad896c708445374b618de21d843924a478d4e291a5afc6f10ec21c8a5aec6f10e45202646682550f2b1e544044b5b8c16158a5acc4bd0e692d5e37e875496ab06240cc4b5386a2193a5a8c3510cad2d3e3058564969b0df43be4b4b841606625a4c46104ce0eaa5a3c1350acd2d164ec819896871bdc0f2478191621e023cfc79f003d2d06029819a967f16fc2dd82f505bd2cf6371860b15e92cee08c821504ad2ce6231838e93731e74009477f9372228a3bec77f0ef92cde14383b48f1b22d43c6888191421ad230cc01f0c321ec442a8880966b050c220843f0146029c599c2dd05ae277239dc2110e7520a6456882896630e1c22c4ac986ca2b22597c30f0616155a596c389070a12b2595c6290ae12ca624f8016961b0a645864b27862209ea592c6290ce12c66592858d0b0e2c644c14b25927e009c2c0863912752c8e50487229643001c03e4b1f92ce10244ab4b1d884e14fa58dc2950add2c6631c802694ef102c53b4ac78d322b1a58bc04109360eb258ac5990ae12c4e3728aec962319cc0b78668961f231c54d86b4904b22344124b0d8c4e15ba585c5cd0aad2c2604e809b01ae011a583c52b01392c162598518960709f42bc4b0184422afa57fca5b11412bd610b8736907f06ac57a47978f2e20fc1da4afd8d261b4a57dc70b15f3293c4594af78c3e284257ac6930da12bce1c38af18df61a3a577c4bd15db085c39c4aeb826a161c09e4ae9850e12f455f8ae7945e0ed2421c8a5108527ce4f983b495cb230c41f4ae383060502570c5430afa2b7e143856295bb0e1c3474adb83ea0762557c31f155d214e45688528f67215c3c5c01f0f161eca56cc3510a352b5e18a801695570e245554ad58e061a3a569c6150e692b4637f868e959f0e243474acd8bde005a3f0c7950fc11f7645287dc959709dc2ab4ac98bde19ca563c5ed0e492b162f88016936f26dc41d4ac38d2a107c560c5a10da52a4e1178a92957f12f439c4abd89e62aee31c875295730a5c2b74ab78e6a2ad652788588f1f1e3c42e49ed93da2302559c59d0d992ac62cb86cc955f0c8439a4aad8b421b32555c4d707a52aa624b849b002d1f1e43187c6954f1a8450d4a53936218045294aa58dfa07b2551c3850d2a1a3a550c5a30d992a7e305856a9003125c13983a28fd71fac4618800953b26c454dc78f11451f2e45687ca9533228c452880494af1a6452b4a9784ee0e8a54ac739065a1cda549c6fd03cd1f3645887cc952312f451f8738951f0ed419587348fbf181c39a47918fbe094c3c88806951b229c4fe8564951709e400b4a8983ea1c3a543c7910fbd2a1635481a895071284251801694d71a9c5354a818c4a1d5253fc70f14fb228453dc8b7116929e620486d094ef0e141ea4a7588261b32539c6f508b129c63c6886894df12dc39c4a6d89620f4a535c385080a29a627083d2947328e409e4a6789da0f62532c5f70ae1298e1c2840507a529761c38a5c94c31e3452fc8a10d712976242845894b722dc41c4a5987a60f5426f829c94af09dc24c83a294ab180435e8a538e6e294644f8a4f91862302526c5631497288444f4a49914622944444a4789d60f62522c4670e1d290e14285629483209444688a6947f23043cb889f0d711fde3cb87f68aef18942bb4a3d852e289a51cca390fbd28ee13e8a26904f164c36647938f26209a51cc791114e1aea51bc5e70de61c9251ac6ab144b0a5c5124a33883e1b32518c28b076a0cb42b14a2f908622944634a2d852e15d2515c7ad1037227440d4a2986f6131414583b4944f0e1420383d4944b16542ba4a238d560a5c2cd85748fcf1f4443f87e69443230c4334a1f81c212ac18383150b91287634e876708521b42505c3071415286e1c2840907a5286619f8a12942f18ec19f8026942b1a7c3474873918621ca509c171004d284634e87650ea5283e3a2868e941b17e44ba4a0b86121c8a504c493092a005a503c2330462009a502c6970d1d280e31587610ea5280602b805513f527fe3f889fd911a21b24fdc137137b26f400149f98d4e08cc27a875c93ef014c0cc49f5826a065a4f9c9ed107d27c627884ef004d27be3c68839072127b63cb883693d708044e449e98b8a27342e549e78bce17124f2c0b11391278e172801693c318dc3d5c635004d1e7e3d5878380261e0c3cf49df8bf215923bec77d0005277600180130efa22b43ce49db832e276644f89d791861faa4eac5f3002d274e1718016939f273c3d449d1846207924e7c8ad106127361848016939702c400b49c98bd6005a4e3c2e709de11524e2c6990e55270e2be86b49383088439b49bf852e0f3a4dec01f0f0222c43d549bb8f56007a4dcc70b136f1e3c45c49b583621ae24d9c06307a926c62be86b6935f269435c49ad91f215f447e49ab929a15f44a849a99352256c1fe893493530f9c1f58938934f241c1f5890a934b06c447549a19342268c4a383e71295268e1f983e112b526864a9896307ba25ea4cfc0d1002d) (ReplayFast.packedGroup 6 0x94a426c1ad026a04fc00483e916e5212e2be8a548fff1ab40d440138ffe004a001c7ff00051eee3ff87ba803f215400f47a390fe1e8a3c4c87f0f111e1e43f8786902b21fc40a4785913a1e123dec89d0f791ede44e87b68ddf22c4377482b916220aa3f1c8ad0fc51ec645287b084cb22941324847916e2252406c8b710991fe645b87f88f5f230c3d7480b9186212a07dc80b01f51fee40587fa8f93202c3e447d390c6211a377c8af0ddd1a0644d86808f63225c34047af91261a023d3c8990d010996406826481f71f4c07d401f8f62007a3d1c7af003d004e3d380128f431e8400947898f46004a001c78900051e1e3c380028f0b1e140014ceb8e02172a59ac6eb1669325e3808c96990f0fac6434ce98e02079239dc6e70e752c063738b0095c317e45704a9f8a862a7a50dc5951435270637389c094071bc450149c78dfe271a673c6db0e6d2bf62d08afc847b1a8411e4af78df22bda62bc69518ad28f63558a3c93f31bf44fc4ce5860a0baa671c0e1040d3386173845499bf0a642bc4cdd91821cda66dc2e70b85223633583350ce521e6446887899af335c35c4cd995361ae2586c6ab16192ae63558ab890eb22dc43a4cd7916a228266ac10903cd334e1bd89468bcb179400b47a98f52007a668c6a709c21d5a5d4c2871751333e15882b304b609c2666c16b02d2065a3d2c01310aa1e92665c4c706f60ed2664c6dd198f173c3864cc588ce2522445c88b111a217a661cb6b15f22f22660c049033532fe36d870c8f031e040014813913a204a65ec67f16e532ee41988119162204265cc0d1008d32de2fb8cb584fa15ba659c6df08ce1c2a45ac8b7116a1c32658c5f70eb932be1b08538995b1a3434483d29957182c39a49cf939e007a609c4b718250f4634583d095fb1a842098afc99531a8457e4ca78b9e253a652c4eb0eb9328e52586b4993f327c2b14bb78c9e219e5db886699430dec4a44c9f8cf60ee264ec6510e1a326e53d8886993309d42ab4c9783da079406989e8992b007c3d48798992717342e24819915a2062648c6ff0b89323e0c4822103b132361c3848f0e4e2cc4645c4551913034c505801694370a542ba423d8216043c50d423b847a008411d4c878b060a1c35a8b750775321645c885d08fa1c3c0628518990708a4640c4d10e7130b63568574977b014c1f683b890db19e433e8c2d0e6d21ae2b4886b10da229444688c70fe22ef439b4c7f845a2862594c49d165131f623184b7114531ee00a820298f31a840df8063034d31de087823e98eb1a743b286cc98e70d442fc857f0b9e193a638c3dd16d931be0fa892898db0c3c1b44c6b835a0624634c20b032d225644a868098cf07043674c658c5a08c43aa4aa18d42104c5504c6389ea009a630c5ed16bd317e11b875698bb1c8c62dc0e10405316611a802698af0e1420483a698ab1a74353896298a70bac22d47a9915a1ea2628c0dd15892dee3408b7b0769313e3bd875280b3007c02c87af10fe1efa626c75f0d3a2ffa5acc6db16b1312e36d870a98931bfc56e46578306195a623c6a30d1d311635181a8936f1c2c4db838e9077229441d4c43853615ba620c62f0ea530fe2fa8556987b109414d4c3b853615d23e1c8a50f8530c61c486a10d2230c2616cc2d119130e63508ace986f09ec2ab4823914a208a5e5c407179530d634d868e986717dc2bc47f590161fd2618c6f50d1d30be37a8ace985b27f42b14c2b84fa01241ec4c298df61a9c5674c278dc61cda612c3891409308e3578ace98431bd45024c1f8bee1712225c44b03cd30760cc86790e6d2f2e3558bca98371d8431286a517fd304e3728c1298330ed42b18c1793fa211260ac29f059d304e35a8c1194a21cd2601cc030e712ac634f8ab0971f0f945c74c0f970a1cd2606ca89181729f435b4c098b2615c2603c4030d793016356856e9807294435b4c0196ea1af25ffc6f10ea52ff60c1865497f7060c4648bf98caa2fde446888a97eb1bcc4f34bf38d6a2fc657f838e97df16545654bed8d4e0f3a5f5c76f0a7d2fa61c283ce907320e445b88a10d792f9e108873697cb1a9c3a94be38c020a1c573873497c3014c0d78b73042e2df40cc4bdf832a15a25eec1991402065a3d6c7ad003d2f6e2d28556949b0a1c1dc478d949a1ad23adc5890f1a2f223acc7590d121d6a5ecc5910aad2f5e379868e97ab164c3674b618bda2d825e9c58f0d792ad655a851897a3048428c8bcf8f1e1af25e6c51d10c3218c4304bcb870a26fa5e4c6dd0b9e1c2a5e3c6a707a52f161bd8b72978704845b98bc1977e1462544c6e115112efe5728858977b19e40cb4a798d421a5453c4bbb8c021cd25dcc67d0ac923064608bb7918622125dacaf90e1d2ece3858af90e692a7654e88b897631c043474baf8a321c3c5d6ca7b10b502760df809c975717e45d4c5430ac52e6e1fe858917362e9e1a883fd0a2d2e9610486510bee1d5253bc06314ed09161228518914710044514ba38d4e0e143474ba18d5e1a3a5cfc3f30d692e76355868e96d71b8c5b54a2b8bce1722146c28d1456007a5cdc78f0d692e6614b859b08260b3a5cbc3f313852e561fa8b76972704d42b24b9187e22e3e1a8851694e304d4340856514e222525c6c1351717085c5768b89832e2e1e46387ef914a1fba5c2c8c7170722944354a618722)) (q (ReplayFast.packedGroup 6 0xbf41c94db392f217ec4bb437786ee0de43c04db18f5226ec3d68785137236141354a6d8fda23140cc8739009229b2556c42b155936be1b989669b5b082c48d4d2b8d42105c6954dab882a0a5c1ea4da9814211626d3c15f02d204ea135c37704d60e3a6d2c199199a1ef402d4da38d5e35da6d0caaf0a2d367e1f986b89b3b179c2f68a0919160e244b085fb12bd1f9e05587e7029129d63508a749b3728243934d998856349a6cbc41305a136562ce86ce9b270dcc1db4d91800e04fa6c7c5911ab9363600382b29b170e246abca0919171bd43938c8b08b132364e48724971b1a4437a848f0e4e1c8c1c38c8d0bce17cc00b80d301ba11741d58a91867233920e9c0dd040501fe68f8a9100fe240c47888f712022e3447f83f303a62e7c35c857b0b0a163c4d288f911de16d614b8c2c83a723c447b88f508c60dd425b88a1113e20345278441087e1ce439a81d30bee211c6ab85b511f52e3647b88f5096e23c435086911b160f6c6928b8c9b1723c447b88f508c60dd425b8d8b16c723dc5b188f49b171a4435088c7119620ec430838f04ce36343668557082617b46c54d8d8b4216746c5c8ef172223f25c6c6a107b60fc41fa86cd0da223bc44b859b03122e3447c4d898c3a15ba6c3c9750c0225e251bc697146d361623c84750f051f1641287c49b071bcc5154bfd86a22ff26c0c37706f21df26bfcb9111c50e0e1c18784980708440dc8c028523096c14849b38d5e26ca6bec6951af7102435086cc854b0a94151851680ff01fc47b4d79870a102c6bbc06307a501fe03f89031aeb12dc47a4d738a8e357e1c088469a6f04cc4de407f80fe240a5fdc58f0d6d01fe03f88f6947b304435b407f97f62a4403f8900944f299439a407f9a3e23fc47a8d4d11f601fc47c85850c16150c39a8c13118e0ff42008b83153623bc46785630d6e09f44d286af00c6289a03fc69b070a34dc6af88c7153635841ed83fd080223bc4678277147a0a5c1d4807f059934de69b859507fa23ba6b8c4651adf0d2c28b4d6d8bda19a26b5cb2f06d135a60c1825297f72a445fd89009ab3060c42a4bfb8d36102435086cd0b42164c2ce857b1a3e2fec2588be904fa35644bf8997131225146a683511322150c2fc85631442359e4428bfc9ab3359c25b897912ea35343008d5912ed359e4b7896b0c0235344b68d598a86158c4fe88c917cd2fee34d84090d421b342d085930b3a15ec68f890311ee23f447c88ef19ee18041a88bfa9aab04d45a74d5193160d4449e4a91952224044818d511342343468f8d591aaa23fc47d8d5f1acb231c6b1ca9b1ac306e435c4d5f99e21cd447585f70c16357447c47978f2e227a6aec6ad0ae1356e43085169ab315ec47b88ff11ea34dc60988fb0bee355e34b86f30bce170c39187251416354a6a8c9031aa223ca55bc601156e2e426a8cd0d1a3e35446aa88fb11e223dc47a837307ba118c67b88c7118a232c41d8843101a21841c8838f076a0edc21f84410a2e1464014825b05ae028c15180710f7709bc01e87bb102d355634b86f30bce1c8c39285570622354e07084a69aa316742d08d4911e223dc47a8d4511fa23bc1b98463076a353e5df8b8e9a9335244a583df127135261ee83e512652a465488d491205353634d86f30bce2a0c3914d498d36343468f81c711ee23d44798d4907b60f941f488ef119e168469386d711f206ac0df8897026a33cc1088b871a1535261bd869b04222afc46388cb119a1fbc42188610f2a0ed41db8d451a921a7c35188f911d604d40c48d4b835a065a6a4c6cd0d9e108c20f81ab119e23bc09080510506146412b825508d211940a88d4782ee1e7a6a2c5930b4223e414388ee9a870a1c60c4d418442066269fc5430c16211c69ec8c50e6934ee19f829a9a73164c34f856e9523347c48188f711fe226c47981b904222a4269bc57b182617ec30588fd0b2223e20bcc1790ca934d611282230f3d34ce3c387b89a63165c3674d2f8d4634aa693c69f1a4d34b635184231a5706fc36840a7814e2772694c7b70f41349e2cd86cc9a4b06ac36847eb83061faa59ac80b10e62cd42dd4d119a2202a2691c7850f9d34860df86ce9a3f1b9c37689729a3b09bc3be880e8f7b1ef43d64d1b99e2346642388c49a2f1e243eb4d1580062072689c8f5096623ca688c7cd1375343e37386e5124534366868d0f12d2131c4ad4d0f896e12f44ac4d0d92fe259c25989729a1706240cb4d0986660cf41674d07869e0d243cf4d05836a06f44684d03837a001c0a045e58bca1712680c5990add33fe37086dd125133f619e829e99f71b7c36e896c969f150c5a74cf992ee119c4b64cf399e633de108873899eb17e42dc4cf395da2412678c2210e7133be1a88007056133b627b834109fa008408686450ada0f5227dc02109fd13de27d802309ed295637086db1261283608680689187230c50683fd08062372506c93908022352461c97b11ca0ffc4a048b784e60b22458ca0d12ed22be0db81ad11a122b646d80531219229644e88a50e1522561d480df074512362468894914b23dc23388f4913b1b7c3708922913723dc47983e711fd226600a80b48763211c2b383b10335225e46781bf11d52256248801691271a5420f887f8b361b4a431c20b035a094a42ac121036e09623f5c189041606b409a81970fd6) (q (ReplayFast.packedGroup 6 0x3886204859319512b063498ac09c3f0f7470ec3730769386e2cd8ab89c330b4c6c1487f885621fa04ec063082e0272131c263051d385e2cd85709c2b1a7c4494e138d2a107c2d0827705a2155c166830f1c230cc41b64e0f870e383634a8a149c1707bc4e24e09883e2a5a703c38718ae29b40218b3108ae005437f833705d5378e6f184549c0b17842ab4e03870e2a5a6fcc3511bf138063f1814894ef09f43578a769bff0f941a88b8f018e146a6fec34d0ba2193a6fdc80d088937e62c68d8c9be317dc6ef4de58bee363a6f1c10908b9374e356868e9af71e8c3eb4d4b8a360be428c4d03838a068a67bc6f314090ae637982b88567163c6814291800e0ac414882b296c70eac536c0d1008527662c281350d6e276468542d98b2a2ae215cc6970bce1caa0b2c1df03b205340b28d85137503ee3998df10c9e0c043c1407f8bce324203bc6e719ed01d60e3807f14aa240c03a88f711ea119c5b1407580fe071c52a89031bc623c447b8437070e29b415c88c7118a232446687c30fde208c4218a7b0ff221d45fb8de108f611f403b807511d606241108adb0f0626e43e587e301f606cc0cc8d0b009e012c077813103b2077c3be89bb0e1205242a3861105b216e207dc18904422b6c34a88cf084603ea56dc1f70e1a053c0eb40fb844211f423d89b90f9603ec0c481ab033203bc56d40fb84420624368869f11f204d46a540758f2a23c434a86a31a5a233c6e986cf0da215ec1ed8409083e23cc47780071bca35ec3c187a10f6e37c46fc89bb00a2045c07d80751b9600fa6fcc57b0b3a23f41a8860902f137c61128223137535ee0fb870d0bb635ea6f2c34705060ac26bdc59d11f92c062c988f88f8b168447742b980fe071c52a89031bc623c4536838711ee2c0467b807788c21a5425884bd0a12141c28288f30d4210245538d7b18ae2fa436883a3009215ec01b827d0356020413382b9119e23bc03b87c505592c066f188f111ee2c044678a89117e1e5467b8695097a23cc35084090da2374e0d58d249a8306246a04d25842237b2580cde311e21a5447b8d2d084623ac1108cf113822c042588dd311e629ec3508d251bd129b603f81c714aa240c6f188f111ee23fc53688c7118a2a6c53d8a8908c2379446781bd08021ae26f2c8f711fe37941c38c030b1e37c26f2c4b1097a23cc6f285851bf1379625e88f309621ad435b8401134a35e44674a6d91fe01fc0e38a551206378c47888f714da379467b4df780921ffa6f2c1bd08021ae44538a8711421fe453d84370962130c26084bd11e6379423d847d1bee1cdc6fd89bb0f9a1e0c0fb870d029e076e0eb81db031a02aa6fdc1bd0c2e37ec6fcc8f90b1e2f2c4774df7870e088411188eb13761abc3c181f70e1a175c6fb4de5897a23cc26084c3096206f420086b9114e2a1c4508a7b0e1e1c2c0fb81f90b9a379c6fc87370bee37ec4dd87830baa37926fdc15f0c2e05a447c813f1796001c4774df9897a23cc26084c3070e088411188eb13761abc3c185d51bef23ec34d8ad094db23fc6f188f1070e23dc4678df7117229ec54d8a6d19ed37c64778421152d29b625884bd11e6102c6bc88eb134a062411086b714da16146f84df7919e23fc6f188f1070e23dc5448cf71be712c425e850511e6102c6bc88eb134a062411086b9113e275c0cc8d0b009204d41e98df18d5623e26f3c57b0b1e23bc565c69b1595378e47b84771bc62d8e6f88b629bc7378c0db8de71bc623dc6f98df5835a23aa6e9c70f0e1607dc0fc8dd29be7233c47f8477042237bc6f8cde1118937be55f873911e612c46bb4de78372378e47b8de311fe08446f388b3117e29ec5278795157e1ce447984b11bd2233c6f6c1f51bd7048412a4de98d420e246bb841711d606245364dd391ee12f447986a10712130426185cd1ba626ec3c185d511f61a4c5684de79bce23da6e9c5f70c2e184c30488f911f623f437f85971ba5379e23b8a889bcb324447d4de39bc623da6e9c5c30cd22c3455c8dd29bc7367c45084771bc329ec5444ddf8b2215c2662c477198934b634a8d2c81df03bc01780aa9bbb04d42b44ddb81ea03ac03d485181f212ec4dd448389061e244284dd98c2618242ee4d6f88f635ba6ebc02906fe0eda6eac3470a35374e17283689ba301240d44dcf8f4a21ec2ee4d798d5e35e26e6c5cd19212a5e34d8a969b970dfc01783b69a47348c0554dc98f9626e22dbc5b7029135de3518389082e35da6e3c9fd0f4d2a3e2678a8e9b7b0cac1da4ae7899e2b9c5694da18982368262ec7a91b7a26ea03fc07f1206240437386f518ba23c41c3848f0d322e34645872311fe12c4601858b1b3b17b447e4c5d9202367447f821118b9371647e860111f1362e47d85fb11f9351601d807c98bb1a4437381c718ba0e3447b81b7035a233c47586a31a4234ac55688f31a9212f41b98abf1a8a2b9a62ec6f50d22366c0f788f71b161ce4466879504a6060c47e85ed18b9366e37a8d9a9b171a4425884bd1b1623ca6cec6e7120223dc1f982111b39370e09088ce9b83166455c4dbf882a0f4c024806316aa23aa6cec6f511ee1a5c0dc86b9113e293c39b8739157e12c46ce8b2286ef0fcc3d489bb1b0a36fc1bb8a609b7f00ec01c8dbd937209ac3c04dbb852e15e26dcc4bd1b2536de30589769a431a8c6904db596d2) (ReplayFast.packedGroup 6 0x22ca764c33908b93b1e08382389c8f391c12a4e55880a3952762c5e9002d3b0e09a8545033601543c24ec1982e159a3e4c13500a60a1c2c38007177a21144248a870f921fd409f807b0492067275fc5a305a13af6198829e9d770a2414589bc9d731c943918eb781c2005a759c2011d653ad63fa86809d672a0c00b83130e453ac62f085c49d5f12c41da4ead86ce0b3a755c3670a813aa60f28ea783da3a9606982069d4703540f54ea18d1207b274fc1f50fd53a763278a490d6d3a6e34a83ac82c305840a34e998306162c32a4e038e1a1c2c0fe81fb05f2380a161c4990d2a1c8c39382c3002e0c3c74bc5370a82040c09542c381b203741614e958dfa08bc0f24e938d0e1a1422c845f01c20c1c00b4e918f063a22747c8670ca13a3635384f30c721d72745c10500cd3a261948e8781f226ea4efc19902ce066a13fc37d04fe0ee236bc54313bd1b5636a86830dad3a162658ad29d0703740214e818c3a15c273fc3d5067a0a7273ec40307da258a73dc26717b139e613c8bd89cef132c39a4e7586ea1102739c68d0ede1c9a738c3e11b2539be0dc86b69cdb0e245684e6b8d36398a734c48108fe34d2733c47108e634d2732c7cb01dd1fee3fd88be85871a443b68499075a0e9c2a0853b0d160ccc18586cd05860daa731c387090a0e9a269c7b309a5209e34f88269cc30cdc14d4e519706210c1f68e509cbf20c41a94e5d8dce088c72dc6090e6d396606b85409caf1a6424c8e55870a0e9a646c6f319191e663418687079d00263cc80089ca7150c4234e078912135c29d4e0386a6004c41a4def80c61ffa6f4c6ad0af1349620c84851c0526fe20689be9807162c35b40fb8b2a15c203ac1c7120623dc37380fb180601d41088e53096212dc25e88f511e637bc7038a89117e29ec3ca8d25119e35dc6f44e078d420e24230847711e21a542048c57154e2fa470380610082020405a8e1f08ae382619b829c9bdf1a841c482110dce38242098737079e0a5c47c860b11f6395445f8a7b0f2a34944678def1bd337d46f44e558dfe0e24544846108ee115422c88f105ca267c62b4e5384221b9c47b8739118a233453d87951512118423b846711e223d434a83871a4a233c2118a8b87460e9c0208a8a9ca30a1c711c5630cf60ed270fc69f0b2e1b4a692c1b71a49385e34f85709c13231453d8a8908ce23d423b88f1070e1184704407581f61c1c3bb807485230ffc1484dbf88fa07e43874c3183ee176c3864c218d3e385a601c0fb0e0e1dd403a4b8b8b3216d2449c59f15951e6e3568a648e3315ec2b840fb920623dc03a890101f61dac47e8719096e12f447a8c3111e51c660c182110dce23dc39c88c917ee1c643cd81ad11d61a8c0d588f70422060c3738739119a1e541bb88cf1c6a23ba38cc2110dce1ce44648bf703061c643cdc58d06a22d4432a85cd0bee17ec47d86f30b891c6610886e70e7223343ca818304ae046412981f103e60ddc46788c917ee231c42187dd0d2223bc38c889311e22e2c32a834f1a0e1e0c3cd8009027e04c409988971c4621fc47c4b8b8af6160447c869f0aea288c13e8e1f11e5224e4778183112619541a78d070f061e6c004813f026204cc44b8e1511f1224e0c186e70b0223e434f889317de225c2e681891716194c0988d0686ef06dc0b2c12104ad03ee48089030dce23dc47f80fb11e20fcc1bb858f173e228444f88a911561fe44eb8a4f10c21e540dc821118062a5439b8abf096e130c47988f5071236fc0b288eb0d5e30820b2c3f3031206646d28379005200bc0b28a609bd71aac5024dbf842204846f5825703e607c40bb89bb1b0a1e0c1a5851c86ef23fc0dc88ef11fe23dc48080fb11e20fcc48186b9113e275c5278377119e08446df4e41882a368a6dfc6e70e722afc25884b711e623d41c484151b7e368c35588eb11f237ce09a8d0a86ef23fc47b890101f623c41f986b911561e5444f8a4f1142296c48186e7042204846f58739152a095c0f884c302ee0dda6bac6af14491c662fb85fb17ea23ea07dc8ff037223fc48188f700ea03ec38c88ef07fa163c35c88a1113e1fe45278df3119e1de448186e711ee08446018abf096212dc71888f311ea35e42478a7311d635d405081ef191d37ce47b83fd0d7222ac3ca88a7104a163c34c890300de37cc47e83511736363425884b71c62099c47a848f16c629ca6f9c6e7180637ac25b81ef11ea123c6ba471991fe1b9c47b8e41091e1c6447a8de7096e300a07dc8ff12061b9c23080fb119e3904477858f180623dc4818e311be5390634c88ff11ee09dc7288e41118e226c66c40fb920623dc20086b911561e5407d8deb842237aa07dc461113e293c72888ef0b1e229c5fb86e703de033415c88fb1aea23f45b585fb06a2130439b865502fe03ea6bac6e70bda271460186f51ae9394634c86e704ee39044798211157d393e0a481d69c9b041405a4e4b850e0ab2724c20d041e26f2723c79510c9389671282ac9c8b0d3c17f864e9c87151c3c24e2d84fe38b2720c385080e0e8a71fc40b074d38f637a8a6d08b138ee0ae813e9c731a641c3848f074d38de1c3848f152d35ee6bd81229c6b10ac5604e3387b61b4a718c385070e3432717c277075138b61be83b49c571a8c5684e2982fe176c3284e2797ee194a712cae5103d388e34f86a31221)))) (q (q (ReplayFast.packedGroup 6 0x3f2e03283d29cf333143854a718b0229c23e4c3ed0f912f460d78fca8c7f10045e8463d8d3639e2254c63d004a18fa252c4a5002a12a27cec67d1f3926de36e89b6951b161454647c9835a1f2256dc6e115b534fe3718d3e8e5b17e43964ae18b062b825e8c1bb17a13d8e1f18f629b7f1b846df4e798bde39e2618c6e1186135ce3748d7296b7150c5ad4abd8d4e2af281cc57f1da140de3058c269e971bfc7a54e858dca3a126d5c6ab1b5521fe34f887e955b1a4c5564cf18dce33c2647c6e7191d319637e8c649eb31a747ac4f7d8c5e3df27a2c6af1e892fbe34d8bee904f1a4c4134e57880a395a58dcb1b004d40d64aa899d1b722592819c6a90d1d30be3578c2ea0631a8c817c1bf1c6940b60c48f34a05711dc6385029870a09ea813c4b708ce145a524ca490d79409638085c4a047001c0db8140976f0d442bf85f9176e3b426b3ce231acd40863178b70a03f12f45b550158d52405280ec6970e45406e26087de9e0311dc7808c4aa0331b6c57750178f063a1a80ac22f0345404e1c5868ea02307d4431500f89822b4a806c6a51fe9402e0a8813aa01326ec803c1fb0f0540162c98e169dff3bfc4384b558b261a7c369413d8fba04f23fec6910e4507fe3fe81fe948f0e24523488384162d5201fc7b9007d186e441861a962b1a943128b14a00711dc625500182a6055412c4fff86020bec28e4dd5898237527fec6f717413fee23185189b730f746dc46c18d820e8a589c4b716253fe62f187229fef031c12a4ff58dfa1a3a7f9c37b098e2cda7f8c70118693fbe23984710f05327e1438c9e9fdb01a40d44feb8e7203d41db4fe983fa12043874fe788fe09b41c74fe5837e1b4a7c6c17b1f193f8e0c086509fc310fc38582d30b9a170a113c609044e339a7efc78b10ae13527eec1fb0bb6335a7d6c05109a20eda6dec32d1b792a3e5728a4f151d1ece3d98fac9fb71634571c007036e2b8a7ecc8c7118a20ec53d838f1faf1c2c585c26716153f563708fd383ea1c327e8c1fb04a53f3e18f832d0c9d3f362fd8eda9f97085c4fb4fc98b121ad25d2cba504a5350e0c182588e5b15fc2a18d428e531cb434287289f8f0a6c2bc4fc594a2309a7e1c58b16dd09461288b508c9b193428d4fc1822e14627dfc15304a53ef63b1872699471734325872b03de094a570c3eb19462b822d6c43f0b5a1cd24dbc5cf136d3eee4fe88c916b13ee67a082549f6f11dc5e44c7398e611dc7dac88714f62f227d9cb850e6d34661bd8d191ea93c765728a4f1e3a181c7d8c6770e693ebe0fa89049ee71a9437c8f729f5b1cc426a4b478cea2d1a7d5c79504a5396e38085c891071e2c441415d82ba396a0fcc70b0e1e17640fc89b89c4728845728e229a870fb46a14fa9870a1a5420483a29f4f0c5475b438387020e0a7d2cb291f453446222843f01e203046884fa38dee1c9c3918201158935be6b785170a320d1c062879e966b1ba459a450d890a3952284c50d0e1e141628485051e41143645c88bf15361e5435c850d04a93e8639b8a951e92057c4dd4f9f925e31a448c4f9d9e761e127cdc87d0bb93b261c38ec9166111e608f84790a313e663458f978346069c08580689d7b0b4475e82cc9f2b23bc47e88f30afe0a1c60c8f938bf223ea7c8cdf3032e066409a805311bd3e3e47c88eb11fa1fac4764df392ba37cc4904f8d83021e7a7c5c6e5098e1cd27c4c42100853e1e18282e89f0b034c05a4f8389323e063b787229eff035405b4e87863e3a1a7bec6a50af13dee355857896bb1d8c5ae4f7987720ca41db4f778b4610943664f75884a349a57fcaff07253dce31787549ee31d843aa4f6f820a01a27b6c105016d3dae2638b6a9ed31a643474f6786f63d9625983b49ec701442648d929ec301940d44f5f899e2b4a7aec37b098e0eda7adc5f719213d6634a841b0ece1b427abc21b0f3d3d5637284c70e713d4e37887610ead3d461bd84b3076d3d3e23b8b6c9e9b11541a085c29e9718d4277875c9e9303ac07687389e8f1d7432e87569e8b018c2088aaa9e870f8435c4f4194f6200a79fc6dd0e1d3cf60b3815b04a53cee0c58379108d3ce609088a30a3a0c7c1aa4f3784d22772326c64d04b13cd636e8e529e670f8c5b94f3188da1b7c3874f2f86ea11b41c84f2d8ee22ac2795c3510ca93ca630f877a9e4f0ca42b14f2587ee1ae2791c17104813c8635c8f1f9532095278ec4cf05060ed278dc6f70e553c662fd8c269e2f1ce454a84d29e2b29f44da4f1383821b42788c6110f5108a6114819901ee1ce2787c02b01513c36114804f03313c2e35c8f0996ea0ee2783c38707553c1625b86e50e72110410480a103cd1ff63c487fc9e0711fc38542df84ba0b7a780ca7d1b3d3bfe3fa819a9dfb1a743aa4efb8d161a343a94ef980ae0eda77bc0b303d93bd61438bbc8eb70ff43ad4ef38f5e227a546c135036a2a346014ef18c9e1ad4153856294e317e42a18a709ddf095c06282529ddb1d8c5ff4eeb85ee0be45b640c39dd2095406380c316d13ba606680c916d13b9e20a83d29dcb05ec66686509dc7136c3ab4ee189662e3a76fc227199a1cda76ec217032d3b6e3738be699ab043c66a4ed989ca280a76bc13502753b5636d860119393b4e29e86c50a71218e0c188629da30a1c5d54ecf81fe04b2766c373166e2efc5c84ecb8f5e) (q (ReplayFast.packedGroup 6 0x293c104903711f61a5c2f0890111fa18046734f3981ae14e221ec69311fe425c35b8f39207e1a4c47f843d212e1adc2bd83db2132418c84750a18d0e1a0c013908302160f4a831cab920c642760b8909b821e009a84cc69311fe426421e503f8d2623fc21e90970d6e0f6c84d88ef213a40fc84c509f85260f3a84ec69311fe425c35b857b068241cc847509b8af616242c183eb11fa23e458688f2a13323cc1f09090a12f1a4c0dc88fea127269447f508d8c1623ea837c1bb119d324e087906e94bf15c447c443d8d26358447f42ef8d2623fc17787510e9a10f427284f30666226c6498a5f0d6a15ec83986691359297e17784b1087a13cc47984ef11ea0dec34988ff09ca226c52f88fb0dd223dc104909711da08bc47590930362227c57283b5115221844eb88a114b61a6c34b88f1120211dc23c8c710722175c2ea825b137242343d05097914229ec177843d09de23d434d869711e2240484ac1f51e61324e177843d09de23d427288f70b9a425464988a09a6734cc01e50958d2623fc177843d09e6139444d8d60a1270bbc21e84f309de23d434988ff09ca226c47b818f1926422e45089ae992729ec659908694bf0bbc21e83390ea21a142e5443d85de1d44087869311fe1a1481d802711d606c411888ed087a23ec2e285cd0d2e24047ea88b915361adc2bd90730bc226b221ed08705de043c013823111da1bac81d88eb03121a4c47f81b1041207d421e86b7114229ec3fc8fd503ae16cc34d884720f223c221ec43d11fa0bbc0878027046223b4375903b11d606240b6874d0ea215ec839866b11f2173434d85431faa23c445c90790f6110f6177810f004e08c4476903b11d61a4c47f81b10ea2082434b8901018226c435b88f90af641ca177c6970d0e240421e88fd05de08bc11b823511da009c52f86392116324c4508a7b1faa2a242e7846111f6271c34d8d8191ea345e23688f099271a4c73788fe94bf0bbc11a8237004e08bc476843d11fa240434988ff11f2297c45081b91361297e53d88751512424c84842ef887a23ac1778a5f114229ec43a8d171b0223b41198231004e1a6c34986850d06313c47e89010d0e23c48498bc911f6324c36f88f5138e0b9c2458ec50b85324e5e488fb0d0a324c385509391f223f4343868508c211b447a8455138e0b4c47d90530dba173c700c5430b7136066c088eb14be10f447e8901041203026c0c8eb0d2606c447f4d1791d6297c4558795113e2b944508a5b0d061a1417787530d2623fc21e88fd120208243bd81b10a06030447682330462009c6c08e0104fa0a6468b88f2a1231a6c4784e6583f606041294d178d2623fc1f5869b11e20dcc7f380c303063c2c5de825704a6015c09181fb1a2d380634185789b031a0c47782950af1297e34988ff087a23f46c088f9036226d452f86b69b031a4c47f81b113610bbe34988ff087a23f448081b105de26c44da86b711f2297e1ed85890d3623bc47890631e8623ca177c1b102e217dc47e82091142229c53d887517ee27f406088ed0466009c31a863911f623e44d686dd0b9e2f242a185651c521c3432785bb0b72033417781610fc626e2060c8ab0f2a227c4eb88a10ff229ec37081f503122a247ea8c311a1607640eb83010182173c4dc8f3d1c0110f648082090d2623fc6c081710c3e1894315874b11f623e401386dd0466040411b88ed11d607d40c481b114be23dc84888a1113e29ec3fc8f3513ae2a247ea8adb03b2066418080c1137210f47325091936a1adc1ed85830a7e0d9c4774a5f83121a4c47f85032122425452f4d819202082434988ff0d0a1a0c3a9876911ee424c84a8d81046608dc47688eb031206c435c90911141360648086830d0a1d4c3b490931b02009a84ac8f70d2623fc343868307b6100444d83fd07a6233c5f688ef00c20a4c013509391ee082434988ff0d0e1a0c11a823111d623b40d8818921221fb445081990d7201241ed83d3113542460fa86e10d0e1a1453d87f9151207642308467014242026c0c69311fe3604845908f8b0a23e2845c57b0d2623fc341856f052a3ce62c788ee9b031a0c34287530ed223dc324890104121a4c47f869b11e20fcc23b86b5114229ec54488ed045e23ac0d8908b11f61b747f4870f0e1605542ea89b90f421e0c4198d810f6e0fcc35a88a910c2227c4eb88a117e62984846800104d23ce401e508d9f3a0664014877c9e1f110c21f80f31e1d422e3428eb0a11318ac3a950878d2e2402842c37303123bca841c4df09c6009a840c45911e941fe1b58536a0fb2fdc3284bb38db62eca83dc6db18962be45764035806a02a283cc37306ea23cc27588f4a0ef3b6c57c8fd4a0eb103c1e750738d0615c2838c2e5139541be26c8026a0db3f54835caf900ed1866527880b0e721cd421f816b064e1862834c5a3084a0b1a833c8ed031223aa832c30705d5418e14b8798a0c30f742598516a0bf23b40fa8f8ea0bb042c11c505b8d0e1a1482cc45f08aa035405a50578eae40f43a9505591d6233c47681af041637b2829c8fd1f273e4c47c5051998a252c2368968a09f0cbc181836ca09b01841e9504b81ba081a5bdc37307ba2dec340828b05121fd45ee5045846a4112824c4f3208f18d43a950458c6e1d52821c64b04a541060b88640a07f0a4c3cc503d8216286281dc23718b1) (ReplayFast.packedGroup 6 0x1d722a4c4dd0a913c2634d8ad6956b036c00b43d78c263c42126c3e106e63c24869424598ca443c3aa424387ce12f436d847707ae1c3c1218f43113e22a45278861048a2afa121c4bd0486093455a8abe87af11dc36d84bd117222cc45e8a9b149e21847a18abf048e14621e8c3d107ad44de2368442a26b010400b5071a0e21162899c387166241c68388454a2631fbc3d8854517b944be0dd81211e4144b60df800aa2571a842048be89f7b126434c86f11f7944a6378876319a1248e37586e91245449e34c89d50a9603741d65125883e168c63a51238d221bdc34751218d5a08d40d1511f8b163a7288ec60b181e2d3a559c7711565446e2c98556a23329ec522511783060dda69dc5711a7615d288ac6ed03ea08445448fd504aa094c23884731f7e1e0c7d05113916644465278eda9fdf07342dd4e678dda228444f8a7b149e39747f78e670c0e39da733c22518621bb473387a903f13fbe44f8a4f1cba228453d8c310dda1ce454a84cd0f5226ec7f781f8a21f18ac013510d80160b22060c20b0181442e2c286b6a21312645ae51078346017c0e250d18a864342882c579220715c42ca829aa20318ec3aa44e789ce009a87fc6650a7543f608380b6a1f7165458d50f98402005a87bc7270e4608044ea50f58d1a279a879c2d70f3d43c638f8578a1df1d847d14fa58ede3e92876c38511e543ae0f290e983da439e0698f6ca1cb04140f650e38d1a1a2c31c875d067a15e2870c287098e24da7dfc1551f7d291621b889d1489437e34b86931331437634988fe9de70dcc7798f4293b7161409a89db0d6d436e29084a4a1b30dec2598b36a1af0e1420583a8a1ab0fbc35e50d387c21ad2526c3eb1499434677989b0a19f034c05b50cd8dfe170a865c4f509e6009a864ca830be9431e1fb8fc8a18b085c4cb50c39442275c60b867d033543063458ad6818306c406050bf8a7614fc186836a8183030435b50bd89c21bf46688be50466286403383d6a1771dc455050b99eaa0fbc51f50b78b360b2c163842b001542d64da90b384160302858c6f70402078400b8a0905ca116a81ec6ad034e15d481e8570a15f0f6c6b050ad846a06a2855cc9b0c9d42a619d90a58712117c5238455214703547264347850a0d1c1584e259c4a0ee2534c40f14d13e7633c8f9ca1430f9459b5097842e1cf25f0c6790cee12f45f05091a10e267436f8972a10f1b6c3728970a07f265436d89969f63082c7cdc1b117b92b5e13b8a970aae225456b4c9393fa232443787d30c020f9425e8fb1166d305e09a85870acd1e6614383ed2072305c1dd471f866e0ba22a4c2e5002e122c0578458887b18ec3ae42ef8d2e1c7c21e889f149e228453d82ef12060824343868512021b6c39c84b10f3217346258461192623ec81b88f90a920a6419b88f308aa3d5447a454985de240c104843d113e293c4808ce7192623ec81b88f90f3217dc34185490add324e480843d114229ec17789030f3217346258461113e293c10486db0e7212c438f86870d0a324c670cce111e9324e480843d114229ec17789030f321734853909094bf035c095479985de240c21e889f149e082448086db0e7212c467385f70e3e0c644508a7b14b61a1452f88fb0b860b9c19b88f51eaa12dc26688f311ee1e641ed840d080a104447788f1119e0dd48538f3121463cbc01d8fe702aa26ec00986091f35297e1778903087a227c52782091202339c38f90370bf623e447e8a5f11ea3d5447985911619297e34982ef1206082421e889f149e240467385fb11fa40dc47c86db0e7212c42fb871f0d0e1a1434185910ade2c3419b833111e61154334903f0ee91c7e21e889f149e0bbc48182090d0a1c7c52f85cd0d2e240436d8ce70e7217dc25b88f51926425a801c5cf11f5297e38f869b11e210f44508a7b05de240c80190868e3f10f444f8a4f05de240c10486850d2e240467385f714be171438f8d8aa11f043c847509791fa173c84b471f8e3e23d4649c2ef1206082421e889f149e240467385f70d06324447d90371bbe23e238fc8f70d2623fc38f88ef0d3623c41fb843d113e293c4508a7b14b60bbc48182090dca3d541ba8a950e6e1ce447984cd214a428420888cf21521a5c4808f2f1e623f9c851803b02aa26ec0098c92a1530bbc481843d0d3623c44508a7b210e429e2368c4aa14b0bbc481869311fe10f444f8a4f04121b9439c84cd152a1a6c478871f11de0fdc4508a7b14b6055c4dd908721470dd42368f2f1e623f9c625815501921e0a52fc68314bd40fe21e889f149e0bbc48182091eaa376647a8dbb8916121c00b4c9390fa376238fcdbb11e640fc38f88f7087a227c52782ef120608247aa88f50d0e1a142fb817119ce009c6498901020e122422c503f8d06428c52fd03f0a92297a851c2ef120610f444f8a4f04121a0c84c88fb206e03ec47c50998d0a171284bc5c511f5423e0838a72a0c71a1405881ea8e3f10f444f8a4f05de240c1048f5511ea1a1425e8abf0e7a1b6c37386e30bee240447688fb1922172c38f907103d536ee6dd843d113e293c177890304121a1c3418027021e042c1ec829711f2423c2fb8ce7210d36ee21e889f149e0bbc48182090d0a05c46dd906311f136ee3418dbaa11f10f444f8a4f05de240c104868520c740dc47d85c5207f0bbc481843d113e))) (q (ReplayFast.packedGroup 6 0x27f460b529b850e305a6f9c9211216082c6f95299920e2cdc4884e4b920e392c4885297a412242294ac68b03514a4e4a6894712964284499529192ee1b5c4ba528f925a26144c98e9f122d4a364ad8477128d4a2e672927709de1d62944c20b12294a1e1058908a50b015475d528388ee25d2940d2810c022454678892aa503249c6788910a4ff00843224a498d4a292293ec683035149ee3ae927708a949e626b8be8a4ef0cec6725275842e2412939c22113b549c60578016a4d31154934845ca4df25944c38b37128549b60ee81df03ea082c48c526b92be25dc9308abea4d304248f4526791b20fac46a526592f623941fa8952a4c7182c76d5261842224a24ecc92f133224640da820b13b1415682a88f6a4bf497c30085fb1301497e4c1860b1315497635583cea4b7257c25e8976a46b043c91a5259a3da495e44f8a4f24ab423439b52539d160f42928c4eb239e28645f251cf89d6473a927c10b004d493648985cf1229492e3a3868ea46f0dcc91b524996b22482923d05f120149160da89daa48725541b98964a47f253c91f8956a48323f45e488faa47f40dc4a6523da3c223f291dc1710ea548e61fd83e111b120e641c8b6c8a6b06ec29a523787c22fca4ecc92f1232261c4ec8998a2a705c48a952358046041c672845ea46706c435b5231970a40da747c1830bf2173c747522f8e06308a916c07518e624ba915c98f123235544c352298e1e11dc4a78cc712a1480647988fd11da23ac47d88f1240223e2913c3eb07c224ca90ed21d12ad362e6c58902a44b0c1413d5223924e18044955221913e293c39b89029be737cc485521f92f225d44bb9209121d48764a283df12cd486e4c88945132e259c4c4828706e6150c2fc8c18a433266c4c6894112c6261481b8287170a2d6a90bc9910b9e265a3ccc94f128e2424499894d11ae1e644a84c7391fa23e447788f711f631cc478521580ea24c2909c0250471423684688f8a423263c3058986a41f0dcc60c520d949e2b9439c867711ee1b8c49e89812142257a905c3f112b5482609a86d6a40f434c1fb8934a40b481437386e31251481649886eb1321480e67f892f0dd6263a900c18906e629c24dbc9a112a626644b18373136d2e7e4aa8b9f12f947fe4aa90d312c947f649e83f7129d47ee869894e8f33014c3cc51f987820a6a8fbc943131e261c4b28ae1132947d668286b6a3932e146aa51b1a36247228f9ca550dce24ba8f8c7390e6e46e430091baa3df05c42e251ed934a1ada8e4d1c9133947ae087810708af115c346845aa3d3034405a51e78af6167403a891d126224844938929124a24ac1438c9316b5479647c88f311ee240c47e88ef192647828f1c9a91282258c1f2897aa3c323e447988fb207223ba8efc3890d5e0f3a57fcaff0d6947762a18564a3b725441b98960a3b3253c2a1894ca3af26644ca898f1232261c8eac5f923a7150c54651d18d52313a8e7c38917d947364908373123d472e37d84ef08b5472636d86e3131d471e3b48536a38b06e435e51c38d6a26128e0c89f149e1ce437188faa37f261c4ba8985129a090c4ae51bd933a259425e897ca37725d425e895ca373265c4b084bd12f146ce8d98966a36f265c4c1911d131546d64c18287127d46ce4a289971322262439688e8a3631b6c36e8990936f264c4c68953136e25ea8d7c963097a25ea587cb0f0e7146b63bc8722a35746ac8d688d707d2252a8d6c3dd07c623728d5c95b128e0fd446c51a992b6251c4b0895f136f11dc4db51a791ee240447f88fd11f623c447784770eb52aee3528abaa34b0b048d1c30b04f546868768a96a33f1aac1ea519d816203740f550e5821643928cdc10500d946664c3846d12d515de34485970aed179638085e4a32f173c36e85f90a8615f42b185bb232b21d44344117822e146407b807aa32704cc3078564a3230e1c7648ce508b9463e24783870d36366c80e85e713aa034c06e8ec908ba33941d5518d8c42188c0134b1d86ce2c728c5c37b09660f9c1da518988322b5a524c62f14912ae63178ab8a30f16240dc8183014d46165f683d30532460e0308026a3031d643ae86f10ef5292637c875c814f0ff45248b508147028c053517f837235a28bec6251bbd45ee2c8856ea2f3440c7be4ad78d36165456b51778b1625e28bac1a9079615e28b9d1610ffd1fee3fd81d8a2e302cc013516f80c6104465683d119a22f9411b8a18a2db08dc013516b8f9602a27b8c6f10c5a3dc284fc407213d0ea61d48895008545a61d580830745148629285210745459e2728eeca2cb1bc47b4516395520e9c8a08042a2c3019489c515f87f60fdc46a515d846e3d828adc29922b308ac1168026a2af037c0215155a2a2377a8a9c16d0cdd42761a0909c9a8b05f40a0411b823635128a8c6270c52009a8a7c1850ce13eae7d588bea29b07d42e78c9d830632728a5c027229318e466f511981b204aa83ec5cf20f90176014805c83e707cc6834ca58df6329229ac4010b1614d488b4da9951207642308da89bdb07d46f691191005443e316910ea28f002c16751458df218d43ae5143802e09e41d15141802a035c1b58538a27f29ec6594a39837a001c51c513d86620a6a89dc41d15520e9a89cc6390c76009a54cc29307a114d654c86bc885b003404d80950a6a10b2788c22f0dfa) (q (ReplayFast.packedGroup 6 0xcec3118549004d266e53681ec829f240c4cd814f096246c42cf857b1ebe1a6c9038985128226344b1860b181e2ea2903c5510af646c42588f5f241e481c47c520f870e0f6c4d484850745481e35a88a7113e27f45278ae50e6a1ce4569860b127a257c7168287190e495459b4f5fa41e43fc44f8f5f11f143fe35a920711e13d7e5278ae50e6a182c98e499b829e12c48d8859f0af6135c7af869b133626144c6911d026a48bc48b499b91f2266c999860b260d3d7e47f922b13371ad444f8a4f211a1cd20a7c9031336167c0a791e30af6499c7af8985128226344b1897b0c164c545ac4f5f8af6478c93391b111f21ad444f8ae5149e229c4fe90ff127a257c4bb8abf097a0a1c7af8c87166e38b492ac0f50cf60dfc96450ff8d6a227c527860b24aa23ca0a7c8ff0b3e053c4cd91b10aa215ec87f88f8a37f29b424683aaa1ff1a6c91791ed114e27f487f91bf26660ff46aa8906a1ff1ad447d88a713fa1a6c1c38b5b04fa496492b840b074643fc5f45259891a2cc292bc69b14da3a2c1d583d921ff118487f522ba6520fcc99051bf92ee355448750ff8d5e47b445088a714f627f4915870f03de07941049258829f266c2cf857b029e240c87f89a124ce46c48df9257131a46bc3059316a4af46fc737889f149e23cc92a87330c164c7a92acb5911ed053e4cd859f0af60e2492a845508b20b4c70480b12362071c9a383d9079e10d4031890311fe06e473792571142229c44f92ff10ea27f452793270e6603e4984854325fa2d6c5a785bf0b720a140b3814f028e007c3f452558af6240c8d892552603082447f9257a4ae39ba92acce303c948664e980269473244c09a8a38933736ec2cf857b26924d2c2bd90ff0412266a87fd1b12431266e8d8899b24aa23fa4cdc57b21fe266a92ac57b24aa43fe0d181a9038a022404290fea4ab39bc44f8a4f0372495445389fd264e4bfc3999341260223ea9a5c68b08b202c48d8820703ca082490cd21903721adc44f8a4f24aa240a9a4cdbb0712116405980b10b3e4b2c704857b268e0f641e7841100ce153c9175347a3621abc10381e5041223fc92c8902a68b1a841ec5343842236b25bfc00d16fd4d064ae895f121604d48ee533f92960d44499533d99a214bc8e753039b5e4c0a99dc6a120e94ce606489b8a66f04d4484533592ca250c56f8986a66724f41fe8976a64f4c9c98c53239312264448d893124124b3e4ff8c6aa36f260c48a8135236d2fe65fc885ea57f247449d8c6b120d26de4d089b7259e4c8c35a88a114b629ec5e492bea663480c91489772406490466392faa65f0d04321532d921e11dc48452f7a5ee25da995c3df07c6235280bc15d02a2405a51cc93d1472238287fd0ff0a714ac693092af169e27f44538e6f2561483e4c689851282254c4b185430c16483a994c93307fa252a880c6a522012d064848b4111ad4af695e8734a41f0a1c1ef920ea6174c2c877531da63a24f2993c6b7113e293c3718a3d0e72182c97f53258e724c645b590c4a647254497d923712c14c861fb8938a63f24f44a7895f263a2dd4869531d929e26044af91fd26370dcc59b531995da244a98bd3070e6a26344a0898512c64c56463854317062b7a90ec69d0ead486e90e921aa6271a743b28c64a6231a44395530f8e0641c2986d25f0e694c2e3418f7093971c0c22a8459060a272a984c21712254c1e0dc8a3c9d671a647595305867a0d042bc5303931225144b3891b0f9223a2862d0c512294c065d492fca5ff085c48852fd92762cf448351a9a352259297dd2db12a14be643a85baa4cf26644ce898712ca263c4a186b50a86499a97bc477129d4bd622781eca5e702cc26e8456a5e324ec1f5895ca38f136c8e344fb804a13ea970d2e11339486e90d8956a5df23f447c88cf11d604d430081b304422e244e04c93a42a23cc03a891d124a249c4958905050e324c09a86010ad14bb65c988eaa5d723e43f588eaa5d30e1c934919119ca008c8f452e791f24b9663588eaa5c71bfc2e452e1926226244cb8e9f12354b7e31b8026a417082c4884d499a9224d49058946a5bb4a0c4a6528da51a259296dc99508ee25e2941d283130d3b8e34e86fb0ece3b8a835d06b1511444e8898a88a5b30a741e852d78c023b6a96aca5525a531ae09a8c6aa5a71c3c968c1f511d94b3e4aa923712c94b3633a86e1124e24ac5468904a5970e2426b8454a59334dc2b352c783721adc962c89f149e4a7676d88ec9337266c4c88989128a246c4b38543036a0fac143929d0d754b0e0d180810351499e3058a4b15bd39f69338e7d07de24d2960c0c704b14afe4c7895f12ee3d3c4a752bd8e72498430592ae948329046c652bb8b9e194295cca5f0a75400e80188fca56f23c447f92b5a1a623ca6d6cdad1261299e1c48a66a56724bc4928477123d4ac6108892ca55f084449352ad821a4ab28d7d1af13354ab608284569b5f36bc4ab5281a5021cd2924cedb125e492449252ab938223aa7a6c6ff05ce3d32939c1b524e54aa649284bd12414a9e37f82e709b21152952c97515be24e2951c95d16e6237a5dec93f11c624548da8bbc82a719540a9864ea47307744b1895307c623920eed239128e0fbc46b414983ba07640b181489a87350c4b052a191e623c494fcf4f11ed392e483890f12160d44725529d914e) (ReplayFast.packedGroup 6 0x43329bbc57b1cdd4dd61188c96a6e71aa48225371914229ec9b7cfd511d94db6341932994122d7a0f0c94303c24ca29b5c66720751c5638a870d0dc24aca9b4c6fb09d62f929b3c965251a2a24490536595122492404c809206d4d8e4e484950dea27ac8318726a6c306c410a8bdca6bf10041fd894aa6bb413c1b683350b854d6e47b8401119d4d660208e62a56b4ad447853578bb24d5623d8c4aa6a7265496b892e86f30de401e52c793721e0c3d4883302324b1a9a8c0b508b54d3e3fa819c98a31bd42478699158e3fe43918ac518a2034c8c88f06a69b0dcc484534b8fc6058299ac38726694d260b08b3e99571b8c6555347824200f299ac6990745188e03b88ec8c43188431153339512249a994ca8912394c9e05886ff1b7607ac06c853ca2671bfc89946238c46009a990cfa301621a1c5394f5784323d5a899c48d22654c7e0c68ebaa62f43e4983c6ff03c903b60768256a58f0d5428e4ff791561e544508a7b03fa3fdc38750718dfe282483852b785ca0c5a7e8c17d1fa13d5e7f48f569d531c0c75452b189023ba438752af8ede1ca294dc0fd24cf033c095525b86ce103429b51bf9e0e1084536515f82c216fa112c5f9117222ec5c18a9b17ee08945d5414f829e240a83ec04900f540fe76d818320fa23220a7c14f11fd072e8af88d7080624ca0a7d03f029e1bd438186ff039540fe2cf814f0e061bfc2bd903e8e9b249c3058928844b46fc35a414f920623fc112814f0e9a15ec2f38c910bee4b1a0a7c14f11fd492e76d891e829f053c3a682250af6169492585cd24be39bc47e88a717ee2dba925c2a124be48140dc924b11f639bc47e930703de229c44f88ab17ee27f4527879506b603e495892af02ce150c2b181831d320ca4328825905f61ea42878e5ea4971a5c3958d9b09121de2917d17f1229488601184dd18a5483643c88c8829f08948ef85ed029e47ee03a88eca3bf17b4244876f2039470645c8a9b138508961128902a37f0a9c32751bb890211fc4dc519d809a3aea64ec1f51939089611288fea32f47ec4af5111a48a260a734c5450ac5308e0da924c97cf3f3c194888917062d6a113c927125624a48e98904844b1d348f98be70af6465c1508901044e23b403a8d25044a153c611422591e2240447e91f3256e23cc450889f22220f841b98a7b044608945478c310f5239a40fc428d87b20afc1e9422791fa419c4d291ed114e227c4fe8a4f13ae089c6e292aa844f249c4828601151a04d411382290e6a15140cd856907660ca4146519797ce1692888c89f2113293c6e2873697bf0fac1438bdf193d28e68df92588397497c8f9857b0b4a23f448088fb1472173c476807511f234944789089081a135c7a291df20de233c13e89b107f6465c91081cb19ad4226478890111e64adc1b988a124423cd453d81c9198d2f9e4818be711fd3d6e3c5883522212f9e3a690890bc2167c2a8857b17cd38ee07b919c97cf2f9c47690ff1eb638ea87fc6b521fe1a6c9074e3b842248ba5f3d1bb23e623b403a8f451eb641bc35b889f149e2f9a099c1331c7546ee8f991ed113e293c4768f5b17cd4676076807aa2230abc15882f706ad42262bd874d0b3e240c47f903f947223b484688ef00ea40fc35b86b5037a0fac4678f4511e540fe888889e947347b445389fd11f623e46aa88ea8e9b15340a7442d878640fc36d89871232180484b43c38e721cd4862860125fd0d6e92f873683c307844a141c38a9e070a0f0c93308ee24e20e1c3c30b3e053c2bd835b03c21da410380b1233a07b43a3874d045e08cc3478b3103860e2403691e3085a23fc51c86b511e6229c4fe88f90a8623ac337d29b11dd0786332823103c2281c0c291cb0c560cbc3374665a4ce07b21adc55106b607940f586650e8e02c4347801708a60c5a1e1c54f0785199e27790888787053c33383c2a2e3250c1438964947328e44c0466799c607ac0f2844924950f0e0a78ce306b707ac0f280b10462281c00b81850c560d6c337414f829e0f0c50482b90402005c1e6c2e51cb50f0e48188ff029e154434b83c324be12a42bd85a5141246b439581ef040206e40c380170d6e0d8444f88ab062e293c3ca82e31d520824613917f13150f0e48188ff0aa2053c34b8fa50b3e00342bd8a09203a1cac332865d0cce080400b831705c63aa410481e122e2043c258844d09fe281461783c3079a070c1d18b09238247d28b8ca7316620e2491591c5113e293c90691bb206e496a754c1ed02e645c20a7c14f1d52396c17282e71922005c32280b123de07b2754cea912052bee57d8736a62b11841698454a60307b497ec1e524cf02c41034ea98af63aa48d8930083d336ec0f44e939d26079a0f4c53d058a14ea0a7c90303d2053c311862124cd490e921926ea4cf1724228802724af043c0f641e983d223fa526c373149907a60a786230c42167c2a8857b03d2499c4d492570d0e009c05992c99b76116292bd20f24ae43fa933c6b524af32442fb922f0412495677b8026a45f227c52788a713fa1cdc6738675266907a62cf81e907b61884648829d07a243948c646238c463242903d1ef03c907a62bd86b5113e293c0f489009ebf47bc7af41e98712188464885f70c46339c10480270166116467181e8a19b38241ec4f5f8c46325a310c2e70c424332607cc910b92))))) (q (q (q (ReplayFast.packedGroup 6 0x18d466d4b9f9b76152422a49db815e115a248c1290a710b1669285a4843b153c10e421f8df60cfc854421d843a087c048814f0af6124482089db173e240437d82c50d162142162c9a10d6a228443a8a7b24061bec1629240973f30a40a742c588c24bec96e92f708aa173c16249db843e024410e84910c8200842a8814f0df6490a248c091043a087c0a786fb0af6008c19f833b214a12444d086b51142240443a8a7b0676008c90185f713b60dc492092fb25664b7497b8cc70a863cd42e78fee93b71bec82c44918aa20e1c9c8845f092202d210ec54f0439089e218910c843b053c6df821d0d52276210ec21f0bee36fc4c3857b044e2e7c45389fd113e275c0a786350c6e009c072892f01221bec5678965184624640c481b5026a276c0cd8569043a4a126dfc227043e053c2fb80910af63b0c35492cd23da228453d8dbe9d87089c10f814f0c6e18d42fb80910df615ec56789a10d6a228453d802718464b346dfd39b25a5308e37d823710a31dec3ab4227843e053c31b86350bee1bec2bd83870d36089c6118965130e24bc4be802707ce039434786a91232062409a81b50d7a229c44f89fd13ae2b945c9819b1a1619ec02a821d10a1308e0a78551043e4a0c2fb80910df615ec4d186a923da4b344508a7b0d360e1c96984611661268e37d869b15b9089e37d8ba2843f02440a786fb23a2089c48c8995130e087c8ea898e858b0b4c67a421f8aa202440a786fb0b4a087c34d82c4843f089c0a786fb0122474448c81b5130e04d4497818912fa15ec4aa8b9f25ca276c4d188a7113e259410f821d13fa275c5728373033601544288ebb0acd21462a287811d7621441da42c5891a0b149c84227829e1bec04891d10af646fc9739203044e4b948f688a1114e227c53d89fd13ae487c94b92291b7e26dc385911103ee0bfc611924d039249c45e4898112be421476187a0a4e349c44c153298526473a94bd21f25f64b7497b8477252d444647982270e16308c9268189274244445e48980844f089c493892b0bf224a2973c14f0df615342e252e5829e1bec3bd8be4a56f0b9c2e551bf829e1bec941869b070e15442468b31952e46fc5984cf58a8633d2938c96113164ea448a42c5870e123454b8b31058a49c2941c0910b4949c60578ec5256e49c2921c48d2721483e0679350a2d31aa43ab817122d93ec61448a009ba306247d84c599ef213521a1d1db271a245215fc35d00461bec1a191cb26a20afc0678538935329ec43a870d18de16e42fc8fd512550ec6497895512ca24641b981890f5d0786353909e8387005418a935083430a1c0d04091812223fa0d0cc6b13fe305a048c14f0cbe053c04886fb21fe15340e14091829e197c0a783b109b6167c27589a9096215442bd80910d6a227c572924321fe0782048c4db09d613c427784b121fe02444c3896512860a1c4c78543004e26a40dc86bd114e27f460b89190d5208d46e84091a1fe480c26d84eb0d3613bc27889a90d6a068462c8090a1ff1bec9cf4f47929a4a0c99941e19cde227c57288a114f607849b389a924064b4c96e931b11e137464d48987131e250c4b28543050e06e435e88a7113e27f45728c170776374448c41a1913e275c97388ec812326a435a88a114f60e1c96984611e0e0e8c2199169012206821d8c14f0762197e34b85ed26510ec62cf8551029e1bec2bd90ff1e8e1a0c35486a725ca1d642fb865f0c3e480c9079379130e24bc4c783b123fd4de63ac861f0bee1a9c354868b0df64de49bfcdbb08b214f49bec0fd019e02d29bcc9a90d6a229c4fe9341113e275c95f89a90d6a229c4fe88a114f6480c47d88f725a62ea423b894c87630ec44b2520fa41e1ad444f89d7257e229c4fe934111f62ea447c52e5829e1bec87f8f4725ca1aa44ec937927394b969bc9203029e1bec87f8f470d5227640a786a925ca23b49bbc20b11d54b962bd814f0d521a9c2cf876913521ad444f89d711421fe437d937708c22cc4050937d25ca23b29bcc14f0df6198c32e85c4a1ff053c37d857b272e4dfc9c9939f240643fc4c3892f131e47fc4b293790763150c1d88918a1ff053c9cb939321fd4ea62a183b0a74f0d941af82eaa6fb249c48881f526f943fe0dc857b0aa24dfc2cf90ff113e275c10486fb273e480c9b58df320ce23e49d0c89f13ae22849d093a306e63cd29d2c10104714e8e48f93371a1624229d0d085122619f44ed51978df6465a832c45920ca117a5a0c94d266e2d029cfc61f1d614de637d9378a72f24040a786630cba4e4c9cb939da406053c3b49377273723c49ccc47711ed4e5e37d85c4a727053c2a886fb0d3612349c95377a6ee4e5653e92d2a7272cc4783810723d14e4659891e91e0d4e3e375938ca6db1d8430f85e326da2ffa9b5c6fb0d524daa8cbc667004d32963538ca49b9b29ec6e68fd4a10b253c4af919712524214489538d8312211a1d8c89f13ae229c4fe88a1036a04d40c483b0a71725541f08964848b08bc3548244a71327ec2b353878ace064c3d752f7a5ee263a788c6a91e214e1650186a927014e0e4938921123a473459b53818046009431582390eb14dfe37d838909d61a9c9b486671e8e18b41468026a6f31aa43339378a6fb06240ec537b846a1d529bcc6a90ea63d1c866c62d22d90a3627586fb0216041c22f86a7051a) (ReplayFast.packedGroup 6 0x63c04a4b8f98ea1d94690842e84a323b447881c30d26020c8178d4911ee23cc370847725a622e441d83731e9e099c2ab85cd0dc24b4c45c88bd10c222ec5fb906711fa23ac4778b8f04160d442bf84bb0a3a0944898502f83ea1b8483386fb0d26020c57b8a110eca18b4315921d0472041c83283711ad6061433985cd0bde314c230871311721fbc3d8854325053e662ab8c93a44a17220e1d1fb11da479c37d869d0d26020c95581f511e240bc347837103863e648968c930d923af413a855526ba308c60a41c38df6020c99888b9107646a413385570bea0c2418a81c323d64eb28d4d1ab253e46a296bd0850eb94aae8f39246a45b2ab40e051e78d26020c63a842b0df61d9490e8a110c5640ec3b2869d0d26020c633507587121a8420783d320ea1bec3b39056843b06240d7821ca39309f41a282c6a0b71dc41b390459b7614da6b3c6fb0712104c013810702164d1422f445b8d0e416c9388015060e02d422c428d91e6240425e906a8107020c146869108b60e1c5c6848f0d8a15441d1445b851a020c22d859d1ace35de37a875f24861a446cd921d189a1ff42f389d524e2410406991ca9acf28241464d578c6a40ea22dc083051a1a4437a8d570eda12245b392430ffa179c4ea80d301b2314c22d832f0a79355e14686f5010616843488d670d420e249c986c51aad359e2ce85a10af623f41d492151a92180403a8921123a249414384bd06a2359a697c42b1a5d284e37d869514250a3614688f8875301d4493428d81061a4c14683a90df6284e34e8adc851b24049d08083075235dc82280830b420a3437d869d0ece1d4c2fb8a1311da3a7c475504592021bec34e87670ea617dc2bd88fd208a480c8a64ca7994e32728a6d14d11d9411637d8767192535de48093a120be35dc4804e2b8ea618d48b44d77a742020c1d4818f0b420a3404a4c938d3a48743a99045046e1eaa04acd49001a23b447e88f111ee23bc47981f508ee0d44143837303062a2445c88bd117e20ec42188610f2a2da41dc851d10aa00dc0248113119e225c04a43a981061a4c2d08551274215ec64983891c564ea4204939d0dfe0ea46bb921524be4722715ce2b12014726476890311d623ec8e492aa9c572954649838901061a8434985a1274215ec71593970dfe23b447e93ab229b453447d4e2b95a248b2649c0830d2616842a893a10af64b5c1c393a923ce38ac64952d792024e8404185a10af623c447e88f306e6295447689031b8a23bc0fa92d7042241dc889828707be231c462886d0bb6176424088430f621fe43d083b90a8a076401787849b8f371c56f428d87121bec041869d05194ec64ca8601133949fe011927ea68b38249a253af8d3a48743a9908520814eb6162875ca757497c2fc8990a7530e1c242841b0745284e2bd892b12c246d448a8135259e15a2146d3930d8a487466d8be5051a412450953518dfe00541728487173e4d42855d0ab0e1532763708c9ca7431674041539d8d4210249c9534fa69e21229cdc4291a5d4e4e1c4939307a54e5e350840f07122aac9c9c3cf1c12278a9bfc9670c16257a9bcd08d12054b9e49e860b12891e9e4a7860b12ad0686497894303422462340c7a70d0227f43fa8adf257d4b961b3937ea5bb0e1c24786991915336e37d86a717ca336c3ab52438be6124c80e50a39406009a66dc21f2081278e22a90a308bd1fee0fa8b6f19361c4235ac45908aa089e05789e28107020c47f414f83121b840fa8fd504161fea041c083029e089c35a8a090d2e1bec90f801524e2490c22b46b5829e1bec66d868b0eba08241c380910106089c8888389134215ec35a88a711562fdc3ca8a0925ba173447e88f911f617e45b752dd8d2e1cac0f7917f11f93b0e0c18ec2a4e30cec1754cdb8106053c66d9270a59b260c94bcc6b12294a0e4c08c6b122549c634b86fb14e6487c921c0d30a9a1caa90fc69713aa080c395521392ee048447051ed924e24ac48e89291da224828eac6fb140946fe2479390a2231bec3b184890fce0b1488886870d162d9c3ab8f85237e4102888c7e709121d8c37d9110a37f0cec22b511188aa322c19d8683221b41043ab4b4584162d12854c1b1122542964ae85f912c1421601192129fdf0a2c5d54ec384ae370c47b42278106053c34b85e7044e12245ae4227810602442f3814f0df6154434b85c905ca324431b8c230b4a413c76183870712114c223829f05721c8c11381ef0e96005c01380d90222017c7c74ec38106179c0a786fb0b920b9466d8dc9857229cc6dfc0d3002d336e5048082998f1a1c2e08b5c8fcf12243b18eed1df61a0c645454f9b9203ba10ec20b13ed039e129825502b2039c3f34083812215ec10e850301061694150854f132a261c497898f0bf2150c0dc81830d6e229c4558bf713fa1e5474c86511756464c17d85d3063a0d4c41888330f521e0c1078eee93b73a644c5454f8122020c901857b11da07d473788a114f623ec66388fc858b008c0108640857f104403340838a9e053c9738637043a02442d282bf0df6020c3458b9f004d020e0a792e70c6e087404885a5057e0b140138af1010607a676285c10916276a041c5f70df615ec2e48dbb05ca114c00b812503d21d2c73782050222229c0718bf7008a020c29c83451d3223f215fc63505ce36ec15f4c238df6)) (q (ReplayFast.packedGroup 6 0x87258cc90111e6025427884ef09620dcc37088f7004e07d423b83dd02ae1c3c58c88b9117a06344218861076a479c75d484d8b02060c63581ad0fe21fcc3f78a8713fa1f4c4028a31109a2cec64a428da0f2182c48188f7120211dc14650798c16025427884ef0df61a7447b9079004e24049ce86e108ee40ec8338b18a77718dc03f53b58dfe12243b685e70ff94ebe9d793b4a7734c6c4a153b5a76a1a4c2ce8f4f24c2257c49e8739276f28bc98d53b593221a4c2ce8f4ea7672c4401353af8bc22c429d6c6cd27571b5435181c09d5710947554b118ee2168c1b38b10a753179c31b91ef0ea94e863388c6d98da19aa9cec7650c5a1d529cbc5f9129d4e162f091eea707168c2158c74a6eb0c3c1b65373a52a1a3a9b5c6a918bd07e661881f8a4030f9c90047fb8dc21fea5efc58317bd40fe2fd903ea3e31cbc8f84ded838e37b268cc6e51a310b0e3b682c2a2eb08d48ba511d8dc644727afc6851ebd48262c09208a6bb18ec6ae513786ea44da991c64926454d6637c9372a0931a9c82450f18c5e4da437c8f73157a1a9c3a984f5004e172c8f7830921e14d4631786f90d3a1d9c3a984db09ca1d540878d39004e4d162e591ef06121c7a30cc6e50c313d5e36d8f56909b42844264ec3a0de3b0a0fcc6e103f108962bf8224a64b1cbc99247158e0e1c52574c3e515d119be33e866ea6871c040f550b5836242d278ec4cf1e394cf63498f128587106c1614ecd87e23b32573c28b15cd20e61f08838a6431a646e9512f87ce44ba8bac63b22e9029e2c480a6a30b1aac8c2514181be450285ec6a72179430e09a90c29d731a5c75c4e2b8df238aa0f4c4dd03d1091637e8244a5d31bec99e52078e02481a928c49526410e861d092e8a24f1bec92847218e42449a8c9c5432325452e354914a94df1b9453751378dbe44da2a4c6ff0a914186231906097c30fa45f05335883a4d6298dc3df26354cc631b9374a64715649d54e938d0a3a4a985c6ad0345199e37d8666a59308c49855279880a49e27fcc6f31ff126fe35589bea13f0e1484f52ab8d4e45728b7c4e122dd432618a90c8a1b30f9486c50498df2412221ec6a50879430634190c094d31a84534506986ce41a2759c6f71d654a8e0e393428fcf136c3f3529f891e4cd2933c6952751490e37a9242a3bf1bd48ef51f98e0207b273ec6b31cf947ce19e91f8a31f1bd48c751258d2a44925aac69316a90b7e17882de9b371a5c6cd4a0d8e5e47ca1e3c3c714193916722826ea403083c08c8f20a3cf12fc8d4c1190a313cf63028f3d0ac938ae3548e2aa29b183c09b91dca19b12f465550758ec21aa49c28bff219a3d4a7f6c7610d524dac7a94fe58bda40725a6c5e119212c6676592d295a306e46cf40958106025458c8b4d15a21a4437a876d09122d9c3fe8c8b18f6272434580d301b21b3422b853d084a0b9c1b54d778bce3e62568cad123f5359e4c4858126452d364768b4d012a1db456880749a434a8c4884b4d95a2025434886f501062d343518d211412322c393838918f6080c0698c530046009411f8fec969b2b449028b19012a1a445a68c8b071248025a6ca0901292c6604a860b8d221dac3054ad1812a1d7c37a869115a2366c9218d770e423ae2568c0950d221d7c305c6f5248617b475c4095812a0e24350860b081e1a4c04186cd0ee241d45688901163223b2578c9ff0ad1182e7f280950d422bc46b389010c161b243bb86fb2725182e5a680950d26020c35086cd082e3f940d5838915a2182a132c6a104c9359e8a680830d262bc47a78fe50356025435086cd082e359c480860b920623e4305891f1296235c4a781f5042204844044d678d421bec5f2921d0cce18b46b34af1812a0e2435086930106104c36691a915e21dda8d4c0950d42104c34980830d9a45363b291faa05f161c2c0893e9fcb0254350869301061b3c57e88f1169a1ddc7a789010c1723e447b890308ee4b544598a4f11f6182c94e4c378d261a3a5a6c0950d421a4c132c38915e109461848556816b0dfc5a64095920223b412880830d26025461b8d5711e602d458c86ff11f223f44788903119e18041b983e31db641dc88988c70b9a17642ed84811076155c4dc8267072600e43be85c90512151416982649aaf1a8c2148fe4986f02d482f4b1991fa240c82988fb0b9e41da128c0950ece1a4c041869d016a094436684251dc61bec3a98171046e2c6447686fb0ea6355c37085f7229a23f2436c53d24ce115a128c69301061d9c34e86cd084a3b8c37d875302e24ebc11c81e91f3102d604a85030d26020c324877104a22e3c05a86a31a421b341ed8f4f11e623e452a8c37239a24c448e892911a61d341438587000e150c5738b5b1832371c43784d110da1e4c10c8f5a986f30dc4784f4f8dfe17847cc4c3786e62954477890311f64de414385870422150c4368dc6816b020c5c788f311f21a4c8178c37226232e48cd8f4f0852003404b8129024e02d2898c68920b71a2c9644c378d1617849a88c36a05f1dc434986cf0d9a10a40e04f4fa0ce23b447888eb06e6233c10e87ed1e6a23ea5c7c42520b509463b8869301061a7437d8ee318ea1b3c33384292076070204ac901012a23e20e1c2691a6d025604a81c300ea352449292b3124224c496a84bd1172210c9c1409581061a4c0e18251171e) (q (ReplayFast.packedGroup 6 0x4a52326c073060612c432693df261e486c9ffd3db27814d36381876d262e1c9a987c4dd09b206fc013822b03451936039830309ba1934984cbb1089e11346758f2323f11936039830309b21c0c623844f0c9927364e68556a6074d344855195a32a16e282dc6db15f50c0e039826506061a2c351930f0e06500422a890305a6416c8d893ff24be4bfc86293090a86173c2dc930310ed50066dd8072a0b725944c3899d132a250c4c7905b12314c3e03993019b764c3a181c07304ca0c0c8d893010412240c9ffd25f0e6e4f6e4639303970648f2980c07304ca4bce3819300a0b70a1c2bf93da860701cc6dd930f060602c42298ec51cb50c0e03983cd06060994381845705ce0dac32691f904123c8c12091ef03d63b1406c853908524c0a181c0730e0602cc82d830295eb497c57a4ed381661c0ca0092f2860701cc059870327fe501c0808dbb23d64884a0183031da54ffe039826527ba4ffc01180210c8a02cc83c820926074c0c381868f0b8a07ac1b885cd03de502436d9089997e4224459540992ca261c4a188e70f922462a03c0b3280b1c0c0f6540381661c0c9799221244a09429ffc02300e610a409393ff001a500c08580972282011aa01c0730852049c0598703022236ec95694018a720c0c91053ff80460f341b593fd9b7614e29eec0b30e0608b40f642658e061db42448b671646080487c830f141614f429b92f3085204aa039c69300e609949ee53fb97062e4a3d3c7a712994fe618a85f49e8f3d1c4c353f7924a31ac48753dda7ba47ea61cc70318714fd6339866902de06129f9c8ef0b0e35527d1c76b16463e8c9f8c49515894fbe0328026906b20d41aa5319a6324bfc39c53eda7da24cc1fa88d4a7db0fc41ff88d6a63332ac98c53eb959a155a9f4c2cf059a0c2c1b652cda59a24aa9f3c21703314f9688b88cea7c72ff448e53e180c606fc58453dfa05e260c2c6893aa7bb01cc35086930e062b3a909c9772426354428d53db842e48c69188b5aa7b31cac18b90f8a7834f0497f93c119564c229ebc86724111fc65fb87f0a7ab3a2c22f53d387120f3c7048454a6c74d8c59153cf8d262ec2971c70325c64f3c22e4b8997121cda9e8c6db08ee12f439c89ed16d14f3e0588ec4879b17a41e644af88be02c425753cba78a009a5dccbb9032d4f1638193c4a78f062c3c24f2b9e5626229e0d25f0e7927ce1b989f2a77f4cc49d452b78bde326290bc0150be93d2e1b9847717853cae4ce89971322246c90b93230b0248244338b6e80e701cc4794edd8afe3caa76bcd49206246aa039c07311f136e631a92b680e71acc14680731b724f1c34e86b3051a17dc2fc88fb266227c499887030eba08cc64fcc9f004d39a61178c969b731acc1468073120617dc381908d1d62371264fc2e719d517ae7a593c080e723dc359828d0bd64efc03988b9111223c49e389010c9216045b78477248217349e54bf985121df22f5c073118e1acc1468903097a2d64866873d120217ac47d464da2b247e2305c5cd10ba201423085150e5607bc326425f842605ec12b413f86a23e3432a407391e2182c12f89030b020dcc42188f7097a42844778b830fde01cc467903111d64bb40d681350cfa3b72039c18307ba210c1b984bd076a0a2414590a11b721f7441d8121036e01347d68bf91a6e347409f807307252f361448e6884bf182c47886b3051a160441d93bf120223dc81583dd08ee2da434e8b831086208c12f8183179a233c76b88ef050e4c6c64f8569097612fc0148d369daf1f748188e3511d606ac76b4bcd87ba048401c8bcd19df0a1c6774bcd8efa203c68e8e45069e2f3444753cba662308c9d4425f8512097c2b1460b91e20dcc34993cb11ee23f448183dd0b3a182c480847716b21b6c7ec53cd8d26167470253cb8d660a349e3c7030d3a4f1a9e4c2131d754f1e47e93130eca199c01393c589e24f0e119875697f30d3c5fc8d4aa78341e401353bf8ebe4ef66cd9317a48643e283ec12120f9047608e85188493231c444885d0a361cf412486548bd7082498b85eb07994ebe0bd865096471c0c59153a9804e4c7e1199079816647e27ebc7390e6a393e10485f7192d364e38180b308b2338c0f54d1b80ae4a12240c48111d92b062128ac08e771b84373899c8903025426d84d909ba12c447c88f1004e240c0ab86e70422346c33e854311f64ed49d7890111fa37140fa906b20da1cec2ed847f090223144dc87f90fc6393a68dc09509b6240c26e84d9004e055c47988f9096223c41b986231a36231c4758843263623bc81888cf07c61b9c42187b1076a3eb498f428d851a23fa68dc6e70312346a60cc47714b629ec7eb902a909b0624487428d91f223b41468075012a12c437d84ef09e2213258cc3dd0a8a19d40fa84770e1e22e445e883b108621848158b692636364c28b80291dd63472426c69d0a8623cc47888f711f6009c0ab884d12021d7c9d4484d87ba19ec33a81f508ee1c3c45c88bd1076210c4308b691b260ed48f380291d750a3647c88ed11e201d41468095163223cc1b984b109de13c43af884d0d2623dc47e802707ba4d6482988fb1f2a34bc46785810306306414582891b3607bc42a880510862e0c6c986d700a2013469b484d91e6213447b4c9594021b5a426c3dd06e623f401388eb02ae213259dcb7316fa) (ReplayFast.packedGroup 6 0xeaa4f1c9e305d6419400a8e4ca5af18e496b4d318d3a1d946984a118c4a2842a09cd9320b1504611a875c94730e1c51c540f8b423c22096c12d01ae036c1d3540d883e3c22a05c86717f9501e2ce8c74a807305c33f87c8a803167463353ff804e3bfe37d84ef157528ce34a85a1146533be1f4858119dd305e14381350366014c77f8c16a7bb1a443b686cca77318cc2e553018e06113c9808ef784663bda980c0730b264c029d9c027053618ec2bc5301889e4c0427780730d3e4d36013863b0ae14c261189100a603113c3818073260a164c9805305846210f2980c0730d3e2b5401352e79576281a92bcb2b004d2ed636d8bb50e693f1e10b89189edf0cf41a0856e9e9f25848ed83b4889f3dbc128870300e63d3c1c4844f24ae1a7c01381ed216205c42cd8fc6a5c705bc2b8522d8a4614a43664f6f84a201cc34f930484a301cc2c980731ede0942822c093001536ce6d989509f470a6499d49e586ba4112132d32b16d90946128870300e61a7c13285970ee227945958027016641943438389187927963b885970d3e362498086870712279261ec57513cb30f4366426580e6164c4f2870300e61a7c13285711da742240f242659e9e1a1c039869f071227942ba829b04a21094132864d0aae081c15a8dbb01b214e2740c93f0bf624f24f2c0730b2601cc12889e51c2e01cc34f8ed3216204041c48687187607a42128e5b0aae111c29c82b50ae92796980825084cb1a44132425180e627942cb869f15aa09444f28fa300e61a7c2cb90b101663a04381922d03d544c68988954a45b338c629920d802a081a740c9e500e6165c34f8e80a26325f41ee89649edf1a7c56a49e580e61a7c7b789e4a16f282422b4d9386760cdc6f449e580e6164c12889e500e61a7c8588d9322b21ddc039868707121a7c367922d187542c62ba8a190ae12796039859304a21a4403989e51c2e42260b88642a0f31b8c2dc920d184d279638190b114121cac4f281ea84a3094403985970d3e2b5403985970e061a7c59592549f471a447d15045852a42da7b7c59315a93b4e83c8ed29e9f1c0c039869314293b4e64b8633004d36ce2fd894e88a336cc4bf444b842e2e22128c70300e61a7c3498acf00e6164c34f8ad50d2601cc2c9869f08961ddc3678251155a07042c9869308a2357401090790c85112e03985930d3e2b542254c3986760cdc2b74ad58ae20cfc2ba444b80e6164c34982510896164c3498a090e06025405889d50aae0f34395444b8e064d8c2f38ad50e3a112c2e44ad58bce0ae42ab83cd84ea43e2128c0730b261a7c61d409588ae314c182825080e701cc1e684db012a3b8c119869d0df61d9c3a98c390852281c19d833515a930e626d8ee30d3a1bec3b38753140e0cd482243cd8d260f325c7c3310a7d2b26973893a89031a842078ab2879b01cc18184d718720252181c073090201cc1818425079a1dc42d183670d9a1a8c5c78ac909ba040429f4b8f80e60c0c1e687710e062e3c26c84dd27662b346dd80b122623aaa564cf23159209025c2c5430b752bd62c08b6e8a3f46c44c3899d132a24644c78af5170a48221e6d2e31ede08240398303084a16847a7890112061b6c1e6934d06b611844628ed314f6090401290030e1a07bc14f93090162005c1b08275058d0f3610487030db60f348f785cd1d8a02c48449308879b1b6c1e682090482008c05986450a3e17349a1908983de4222769c4dd02023b4a9a6c35b118a29ec92053098e0607aa28fcdbb0a3d4b8e039830326124b8c212800b1ede08ac11682090b424d348d893b91206002c1ad88c514f6400c6258461004e13641ae82cf0a720cdc94d8456a773261c4ce8995131e009c1ae8581059e09f4918534d9d7a009c17385551cb54c268188302a5c71c0c212876d09121c9c10090f906c23a5a799c3731e653dbe03992f31e9f12249a6464da42e081a181c07306061202299c6db0e722be465f452d9ede07b228fc0b30e061714910430380e60c0c326852d09b2137428f802709ba16743b881c1275a1b3c29185331e462b260b686708a3f01cc29684dd09b21934181859d0e061dc421486cd1e9e1a2c01385331e4605b43388ac90cd6147c566915381620bac22e45339f4a1c0c97e8ea08a5b193418180730ee24b8c296802506be09042998dbb0e0614f494d812b226303640f3452d80e60c0c971864d0a6616747d287030ee2070401393ad0d9e1a2c89880b1159a155c103922503ca115429691528a6700342ce8fa50e061dc421486cd0d1644c4058919b19722b3404b8557040e48940f284551e4609040b685330ce14b8e2ce80730ee2008c01080b322621b3497194030c8e122c2968acd0cd14b8e9e69079244a2c9c8f5464d860601cc38187710d464e6c32684d909ba009c115868f24370f1c94a464d80e60c0c3b8939b0b3a4f74326802506be453c19d8ad59b7621b2326c07306064f743b8939b22b2114635187030d1e01a494a430380e612040398dbb060612c432686a308a24ffc4c48945132e15fc90d44518c9a1a8c3458073269a0c0c26e84b10e064b8c22891f9048247bc0f585cd03de240c21688c7118a210c53d8cbf12ca25549dc89868c9b01cc9a6830309ba12c43268ad5261246c4a008daf236550069ed930c95ab01cc181864d09b22b541e3930fa2b2)))) (q (q (ReplayFast.packedGroup 6 0xe1c59847ab8df627423a7c48d0e9e27c2139c48d0d361bec1c3822704ee3c1c54b842114da1174277822704e60baa3a7c69b044e09dc37d8231070e0e8c783842113350ab617e82f70a2d09ce00a8273055914368318016873b23ec47e8cc912010ab61c383a31f123c1a113ca1311fe0e7437d939f073a0ab411386fb070e2e7c1ce8387044e12144e392df044e1bec1c382ad0e9e29748f48e6b083a0f6c34d850d282a506c1ce87ab11f2268c8e288a114f63244725c5cd26dd299e35494108f571bec4ca8987125e259447389c3113e275c10e90331231089e11390ff07391ad61c3845914da3c1a310c69b1745089e3a78227055a0e74a0a8a130df61dec72586350f561884353875702160a7453346219426478ca0a86fb055a18843a782270ef60e747258635221a268c8e288a114f61eac1c3910f11da1b8496984610d69443ea0a82ad0e9e089c509877b073a38ae71589d88f5718841ce87ab1c95443649d8975004e0ff49b58a729c971d3c1138a130ef618841569415070e1bec8e8875917ca269411c91e30d72041c450845914f611844ec8c87a5a61b844764a739306249ca168910844f0ab41ce83870df6123c34c8a7308aa089c643474f855a44cc1ce46218e9e0ab41ce93310c6e008450986fb26d21884643877a8e9f284c8f194150e9e268c8e288a114f60ab41ce93310c6e008437d8621190e1dec8e8875923de17349b789d8990f0e1c24791bf04f237223a7d41511f118863418699189d0ab61ce90ff055910ce4c38927029e24421ddc5cd0c410ab650984eb09b6478ca0a84b1073a1bec3a7894113e225ec4c289631326055c99882870afe0d441dd82ad04ce10cc3bd899926b24a3a510cc311e8239921ddc3510afe0a1c40f882514422b94711885f166e38b41dd86030a3619ec1bf80e90242159c50080588867123c1c38e4d253e49a421982e522691d3e50984db231e1dec27591e3282a13c427784b1073a321c6b1910d0b0647144508a7b0e9e392c230941926ca2e6c47e474f9426463c27584db23c650541ce84ef09e21dec6438d63221a12c4133874f26b2009a725ca1309d6136c1c38e4b08661a6c1d1510d927e250c48e8027216a4d644834e4b873a13bc27886fb25be1a6c783804113d1358e4c18927004e50b49ac8910990f13bc9df4c5181ba005a3a7c583238a229c412874f11e6160c8e2889f15ca229c4fe8825050e321c7168b37055a388c01980570cf60c849c4474f9c9624521d0c7450d322bca1cec74f282a0e1c37d839d090a115470483a10d4e49e24d1c57d0b0624fa1d0c6fb070e1d3c1ce848508aa0b4ca0d941514260e844a0898d130a26644b189a31ac6264a4d1c5430dba17e42e7919520710e8637d83870e9e0e74242845518a21d3c1ce941b13461bec1c3848508aa0b4ca0a83a107b623ec47791f7240623e42a18583238a228480189a887431bec1c3874f090a2974a0a8e6b074247a41d182c5020e38e6341875c93f708544fd4d638df60e1c242845518a34e9c3b486fb14ba12148e3853d083a4a6a4d1c3870e9e0e7424286fb14ba1154a0d80b10df6081c00b82e3285d0e761ce8a1311fd0e76246839c8e8f480c48092d30b5f358c45c439d8e9e50541c386fb08aa116470487470b5e1a9c9e983d908160414745910f1e2244341ce868e8b5f284c71c86fb13460e1c3a784550d3633943a38c5123c6505422c80a10b5e49ec81990848b5f480c35489a520ce1ae445088a714f61fe44fe890111f223bc47688f311f6160c9368fd50b5e2ea25edc68313991d1e5ed94150df60e1c3a784551c12116450987470d4e4f4c1ec840b020a009c745833b140a47423a3cbdb0df60e1c3a7845514261d1c3bd8e39134649dc945923523a208e24d1d4150e9e38e40418a130df6268a71ccbdb0df60e1c3a7845508b202c405992188e8f284c1c386fb0e9e116422a94150d321d1c04189a3074238e43478433060a1aa48cd8017019e2dfa3a3c74f25ba2f6c1c386fb08b2115405991530e8e45928a9c1e521f20b8c013510d8d364e425edcbdb0c5a314437d83870e9e11540128ce50042116488693910d060bbc3ae510d8df608c497e4bdb804a1d3ca0a8a130df62f6c3bd91530d4e44345f2515394262f6c3bd86fb070e1d3c22a802519ca0084a0a91e30d364e4411887570d5250aa5edc0250df60e1c3a7845519ca1164a0a8a130d32393406889d517b5283e08c8f8c8e9f1234a129415142602443a784eb09b60e1c37d869b134609e427884ef004e136c27783690aaa18b437d8a0f0cd1268e34d83871e0e0e8c9348433008227323a7d425282a284c04889a30e9e1d14341942509b613bc1c38d6b0cd217bc8a98acca863483437d84ef285d454e27786fb22a550be50381e4a85b42d44c3542589b613aca0a8a13231e50b44c689931332173ca12542d9426505427584db13461aa48f1942b934a1ae4a14c8a713fa48f28c7c69b070e1bec507918ea84f1a647598726a84b25044b1898d12f6264c5db89848cc7198c648541389d61a9437d941325ad508e61c8ce50aae485c4e654219a0a1ae2a0fcb6f13295076352863b189d506e3b192dc98a31d84628486390c6241aa0cc99512fa2e6c4a150ef8d3243ba9d9c4f12765505e47b88fd16a223baa0ac6a5134539361c3848f0d32) (q (ReplayFast.packedGroup 6 0x3edc4c04d1b9e161e760c9856688f712fc77c4151929e1b744a689511356270c2e785f91142229c53d887517ee27f45e4922919ea19443278bcd08f611f40a8831b0f39141e15d8b2b173e141a642c1531ce12e7e37d862d01221d8468d87531df63e22283d3bb11fa089c1d789a1165634a4283828d11ee055c47c8b9f11f62bfe1b989c3113e2b944548861114e27f45fb857d0a8617e45708bab14622f340a983b708f22bfa5cfc227075e26845958d2906e60a344e1889f15ca229c4fe8bf70afa055c8f689290542150c2fc8a31179a054c1db804907422e7a509c89f13ae229c5fb88a10dd606c410581890332211c02a80570a8e1e044dd83491425182e64289ba8a0f23fc59589ad1d5217dc69483af1656089c4d0860b11f223f499888fb238a229c5fb89fd179a0dcc44f8ae502ae150c5d48a3111ee054e25f878b1376205c72292370a0e054c6c24fb196de2cc674c85d31a0d1d0e6fe813e8c17089c1d789a1165634a41b991c5113e2b944eb88a713fa08c475493bd0e8617dc34b93310df60edc1da804926e623e447d91dd0c160dfc48a460b844e0ebc4d08d29238a22a44308b2b06e64cc411888a713fa227c57283b7076a2cc423c8ea90bee4ef43a180490df61a5c9b988f9134a2fdc54d815715ea3a642e9860b23ce341a598cb3112f13aa61188025030e3aa27c4c16d0d0619ac9f88c8a9e8f06c435e88a7113e27f44eb8bcd1ba134a611388f086ff0a24145837f14020eda68dc62d0ec21d62642c0c3190907560f8825302960752008cd9f1142296c008847518b932167c6878303e2094a595c3af09df18ec3528579004a440a15dc4ef09e20aec01347158b2615d21ddc6dd07ba0dcc0d888a3136a2984450889f11522a6c52d8a7b15ca2184642902b1e7e375c28b803d05ee07ec69442bb85760eec11380730d3a18dc60445af932a261c48c8b9709d7227c5728d1b1c390eee11384eb13422cac7d882bb26620a342d7822709d6268459582bb26620a3447c8d63044e12c427582bb26622684595828d1f6213bc2788715086e3d1c7c4822709d60aec998828d09e225344aa891f0b0a47144508a7b07763f527a3c5a716323d1c804d3671e2a242a7a3c64902ae20d45bd8ed105160a244d788a1113e29ec4eb90ac9da33b446b1c58523892dee7a38f15122120d64928927125e4acc48289b5114222a47688a5b10c20a2c143902b23ce145c3c582ad10692c664a38955123e24240fa86e1250e06c44da81891fee228444f88ab14f61fe4572879515b6075c0ec8dcb01cd1c564d081570ef64d646b190090e2a15f44bc8961125624549448995163206c40c486e116f51c568e288a1113e22a47688a5b14f6275c430936705160a2438a90ad9ba2418e48c8747a65a2a2238ac925125624bc95984792056479c28b82ad1a0e1d1c2ed8714a013251c4a889ab1c46247a7d8d3bb05753e2644f8ae51ce201241d04d1b9a3639c2711c909250e06c40c486bd113e275c572819900aa015c75d8e23076a180c1be8dd097f307c46834b2b857618dc27586a509de45e24fdd0d31142229c44f89fd15ca39c470e8745809229ec1b98b311f6e261c2a18a85130e27ec48c431d92561bac1a142bb89de089c37d87450c5a0c74039869d273a1d942cb816d20e62ac42b993a105762c922d7c5af26cd1d1e23b847923ce402205ac8a1113e2a6c53d8ae5190a3f542eb85d5137202d442383b5031a2fe218ec2271f622cac275831d051a26843a388f0939f228453d9203120223dc23b92d28a1b1aa49bd431d91fe13ac479822709d626846b0822709621d1432484eb134223c428682a102ae228444f88a914b62b944308e1d1ce223dc7c484772056145c28c82ad063a0d5407489ce9f131d147c489008a1b13ac59582271342143414688f11f621d1e48093990e8d3ec632f87448a1b23fc27588f3044e13ac4d08d610e8a089c7c484b109d62cac47880911342228444f8ae5263a09cc53d84eb09620dcc93786dd08ee3064387943103de14327c4ca0925912cae3a286a50b222caa768c8a1113e29ec5728e1d26cd39ae1d8889e8e8b1d1411380730c761a746044c95a51a2f244b24aff851217e41b990d31142229c5fb86eb108e06343be8ebb0f6a203c028803d1c8a2bfa4fdca311f621b5a1bfc37f0cfe06c44fd8bdc973f249c4828a3119292d0e1a8828316a2283c28d474591fe13ac4798745135a1d1411384eb11e212c44d091c5114e227c4fe8ae51c3a39c402488fb20a623e45e691dd051628041d088ea966301244ba929105160a245008a85121d284e2fe8e988e8b1d1435284f109de16549a64745844e13ac4d0874514260a3452e942923892bce99f8950942713bc27586a527651d1611382310e8a1d248d3931716851d1637d822714261a0c3a291a7141243da52ec9a3127616244c14a1384622d5c37d92f523aa1dea4f8c94712a224cc768894c84e725d44a589392636256a113c22721fe09ca4e8c0210d4a42c4524499b93a2117a3a7cacd11250e8635490ac844f089c13b848d044e1bec1d0869b13350e8634d94150e9e0e8457986a9248d0e8613986fb091e39341d0921f01ba0ae21d0c69907424d8a1aec35d066e14e404582c884e7089c13b8273044e1bec34d848d1335274619b9064938f0b14083875c9337) (ReplayFast.packedGroup 6 0x22ac2a38a5b0ff2275c3ca821d0332030c02a87850efa1f3c3da80ef03aa00f43d0847514c112fe47f89a5097d22062e98fe28fef1ea43be80551ef112fe0489067097d07260c1858b041208340e4875d04b217dc08f8fb0897f23ac11389a101221bec15d805b18361a9496b80271a5222049bb87f70bee039447b88f30d72227c4eb8c6911561e544538bf71142296c1b980c3097e04c45094881812223b23fbc6a522091efe25d8e1c897f082c4ed917f02622fe21d9c18904160dcc6668dbd0c15055e4238880816b256c492890f06e64e3a048c2bb00b61bec0488f11045e18e492a40918576306c352805b044e02441048233277a1d2c87d88ff11fa268447888fb1ac222ac3ca88a114b626940e3870711e623dc47780c3230e45fc2e885d303fd024635286fb05761d7431c925500b70aec113805b00e602442c989d08123016c15d80910712089c03986fb004218ec980869d087a1d4c01289e307a61b148584091804a089c02d80730c761a74882405b897e024402d8c5505761bec05a823500b6089c25f895312f6266423b86fb0576024462a80b5046224b454488b30fee07d43708171189e258c10489170312076405093850df60e240129064816b1d5c1d9875c80b7024415d82270df602d425f805b0c6e299c0ab8507270a32923a3ca7b0ff21efa283c9a12011055e37d82bb00b618dc25f8091189e1a9c479405b844e12fc05a8091004a0aec37d8507106a22643168a67135e02d425f82270df60aec0488507113218b45338ca504122d1c21b8025106a153c5bd808302da055c4508a7b00b627643a38899016a0aec5a380830c5a1bec1138091097e141c652816d086e009441a8a670412153c0ab8b7b00b6228453d89d90ff20e249018b9f83121efe0fa8da880b722a4430889f13ae228443a8a7b2406249449792b3125224147f4870b0a8606c479d85cd0baa175c33687890f4a26e41a287bf0fd2147428b811902421ea402d860d064a457c0ce454fa406255448f894f121207d44da81890362228444f8ff719ae1fe44eb85d50bae07642a78198968f1bec11382bb012202d425f8507113218b43538dde9663009437d89e30741226611384bf0576009405a86fb0122141c01086a7189e0e2482c9065113249c2283c9a10a0e18b453390088a0f5074283895c9657306c5cf4851924a082c48748358d4e0e2437d83db13c60f4a25fc4bf0e2f1a9c1c491d4897f024447940b5812208c405a862d194a23ca05ac4bf016a08c499880910576089c37d85070d4e2142283c9a112be25844e18a7d192912fe37d8231057602d4982809112ba1a9c6528757076718b43bd40b584620aec37d9305266202445cf8d29076602d43548f110eae17dc3d5901503de1c5c0d584bf07e61ae445388ab17ee1e54617815712be25846a1811f02322cc457a44bf959e256a05ac6fb016a0aec4d28d2901221bec9828b9f076623dc1f986b9114e27f4998895f12c242942be934087670aec37d93050122257405ac6a71849024647f83af1656089c28389a105761bec21b8091010602d41d9862d14ce2dec5a38d6308ee12fc3709395135d12fe3168a6716f619241d78157120a20d44da84bb097e22843d68a5b2056099c72589290bc238148f78e389c9726d44508a5b205611dc1b985431df23cd41348f9c9ac70dcc492890f031226d44508f351b9a25da5a3c373075e055c4be892f123206240d8820b1e86228444f88ab14b61fe44eb8ae50f2a066423d80c300aa3aec76884bb0f521e8c00887d11372213607781d4876710dc37d822705760ebc4d085071656024405a808311f2213431b8a67189e0ecc47e86831386228452d8a7b0b5e27ee81582671c96155a2d7c925216a243a1d9c373075e26840ab899512fa24bc48c857d1386229c44f8bf713fa275c572847b0b5e12ec4dd855d076206d41d98bcd15be054a1d9c919031227ec1d98b4693f709342b0819a8abb12ec2be85450f020154526824d0aba054a426c6fb044e0aec2838b2b0122020c21b83af134202d447c8157004a358c2fb904113f623f41d789a1138621343548850909b228453d8373109a4bdc5448928909b29ec7db8f35109a24924fdc98f132a25f4570857d1386229c4fd8bf713fa12ec5e681529ac7480c47c83af1342299c627868319ca39ac4508d629cd70dcc60c892512ee40b44874ce5a406263c4ca85431cd6270a3a2c58b238502d61d7894b129a255448f86e10e8a18b45339287121226d40fa81b10a122c642a180b48e8b25440a8863714ce42d448444af83621422048cb2b044e141c01282bb0df64cc411887450c5a02443ae86830d1642b487f855719ca0c4425750ff959a02c475050ad804a501422a80b11f1333944e64ef9936a22a443088a114f6296c0d886dd07763bcc25d84bf031626ec3c08f3f1fd209ac0fd92c68e8b2cac4d687449d5325d42be89788e8b141c1138b2b266234a41d789a1238a228453d8d8506e6227c57289d7114e27f45fb86fb057608c40ab877b0eae1d6435485f703ca07bc5e688f70e8a4bdc4c7898b12261c3c33a8a3115be15942b18e4582a60dfa3a2d1c5114e27f44508a7b1b0a2f3444f8ae506e6150c5d48a310ac61d144ca92db1e7d1d161b991c5113e2b9445088a713fa2fdc0a98745076d36164ba8983130e))) (q (ReplayFast.packedGroup 6 0x2db423082b903de3e3a0eac6fb13cd02ae0c4819900aa1e1c00c87d101560752224c9a1129a247c4d589090362082c35e889f13ae4e8a1ddc6a9045e17aa1d8c05b004d07260e4801080ff01fc00841c980b6072431a93a883930aec02d81c9193d02d6901898f130e246405a892e869333944c340198f4226e43c287f700aa277a008c8ff044e26846b080111a5200644e742df8d522aec8b6875680330064354801100b60aec37d8f11045e1d5c3bd862b24a9097e48f92870a9d07369018955125e263c48c80b58a8602d20acc1891de5006647988eb044e268400880191a5210dc48088f711f606c47a1847706e6298444f8ae508f6228452d902b11561e5453d86dd1e7e3fa438581fb0baa0eec3d080130f0612ec3db882f13760b7c10981cd02b2150c47c41658df63bdc013401d8162274a00cc01d044e004435280190a0e45f4901895112f2262c48a899525b624ac10581b103ea14241dd401982a200620acc8ab0f2a228443a8f3b0b7e00f40ac8164839b06c42d5815f03164d1c12b41518c4a1a946ef401d844e00444d0801d02a219242be89ab12223c546c24151844e00444d091c5114229ec0a88c9512bd054611389a1002247144508a7b003a192421b81511b0a23ec0e688f683a3380c3274151929605444aa41cda38a228453d8fb70c16246200ec0110c921dec11389a100b60aec37d84370d4a1d4c3ab85f7041200642a7823901ca162c00e4091a16a24a2043c5af12f9007632489a1238a228453d801d25ee49044c7401d9342141c8e288a114b6229c5fb808711561e5444f89d714f60dcc90186491f6e24bc48c83b1142606c40c48547003a05ec12f80c31dca277c32a85150e86174402a8d1d136d021e4be89250182243a00cc6fb00221dec15d86a51576016c9e5401181220aec0088019130a3fb44c985810032089c02d80110d52024414682bb1e223fb411784bf066a0cec4c9895312c60dcc4c2897b13421bec34b868f216e02c422489d527b21cac13390f904ea25040d4828706a2012471240198032004435482bb0122021c50188fc810f0aec02d86a9010e45b47a940878d5240ec3209180803323cc11389a10122004400c88f90df60aec02d80871a5223ec21b831906e615f411381d1172e227c450887511561e542a185f9114e27f45e688ed00071bac3d7818d1c921bac0c68003105e2cfc0e6917e83a315f44a5892512ee22c41b991c50dd6150c45088a71156211c43a89fd0f2a06345e68003105e2cfc0e681d122fd021e324808682a740ec3ae40878d52190401382370eb9006647988fb044e2684048801100b61aa4117864905763c44162808711f217dc2be89c3114e27f45e68bf7113e2b943208319066a0cfc57090150352012400c8e712326054a00cc2271386229c4fe857d0c9227c400c8068810f23e44e188a713fa15f4324805b05763c443208335067e17dc11786a912ee150c95290150352071400cc08701120b3c2a882c8802323fc00880190cbe262a00cc0110032197c4b040198022024400c834889d726948338ef2869334a41a489a50a86089c7a188a10cbe0c721a4c65f130502d60c481b11de50066008805b057602d400c8914816b269415d805b0122004405a8d290b0a0d221d9c56b032e0a247ce43499e86229c4fe854317261bec2fb88fd0ec249443a98ac50d062c8a05ac98300331d849288ac516461a0c9e290a28023024411389a10032253c4bb895f122642a44c083731e8615f4450889f1156296c4eb8ae50f2a11ec0a280b5125206241058f471ba2333406183b3000200420a2c28b0f7d02d60e38227129e3d0c44f89d7114e27f44c0857d12ee1c1c39784371f262f3405a813704262ee205ac373113e2b9423d88a717ee22844c089bb0dde1e0479d855d09d500660488227134210dc1a488f30c921f3c1b980b50afa3aa4493891124161bac0c481b11de63d0c2a388a1113e22ac5098a5b0ff2275c3ca8019028a277c06181df00aa348a05ac373238a2284453889f10ea27f457280b513a217e42a18bcd1462182c48286eb108e06343c2882d167e051457f460ba38a229c5fb85f906e6150c44f8ae513fa28c45e686d715c2182a4e8d1c5113e275c1b989271222284c90581b10262342a05ac9750a8602d23e7c6491296253448f8909135617e47a3801d0976388a1a4c64901220d2448590a523a62572305c137140232121a4c58b0122269415d822713421ae445389fd113e275c1a488f715ca2fdc02d860b06321f3c47c88eb15c22eac5e686d7026e391244cc6510c9e3bac7c647cf81223e4a2d5c5ab0b523bca305c649097f190401381c98df607221a4c227129a482448441c9816608cc750875c81230aec60d88fd012223fa0bcc5ff02f102460dc88fb044e268435c88ab0f2a12fc04882bb18361a9402d86fb0c16039411b875d0bee23c40e48ec300be1ffa0e4c6b911561e544548861114e2fdc45086a511da23dc47986eb041a0dcc0e4858b1d322204683884717fa0d243e7460b93421ae44558795114e2fdc4508a5b0d4a009c18c8639230243ec104858b11e223b447b88f311de461c5fe81830ba217fc12b81190c151f3e23c854702a512fe04882bb1836089c4d08437097e25444bc8961132624ac4c59289122a476c375818903621ae477988a1113e) (q (ReplayFast.packedGroup 6 0x19ac2e68cd68ad7073418e82270e0e1bec00884db003614bc2818649012113c62e7801109b61bec53d887517924c5467a431d839a08c437d81ed03ca034c3838206839b1bec00884db003614bc113831d09e226644c3855d0ad618b49b481cd12c915ae4c3801109b6089c66d938b19c91576012916914cd14be352863b0ea513c600884db0fce2cac31d9110863b006c00884db0df608c498287570eb21aa431691d7029f1a2c341801109b61224645401b8042004426d86fb0ed21d8c00d8389063a26344cc89930dba173c21980a109e224b47ea814f1176245c43c8235087a261467a82d320b113c600d80110ec60c744cc8769132626342e784db0df608c498284f1194a261445d85f70a0f2fdc57a44338d4e0e2400884db0df611644cd852f079d0c7600d83890022136c18e8b310022006c18e90151e8a071218ec01b00221d8c3b4831d240624042838509086624a448990a9130242cc4d845098d4e0e24008892b122a06240d885090fda22845a589b500920f6c555450992564a2453d87f90a1110ce90185cf0866150c2be855d10d222845d590af04fa473a2aec0110df629ec4d4924105a6118496544338712004426d86fb14e610cc1ed80a11336473a2a7c91f121226ac06045079202480c3538389004a004426d86fb087a08244f18aab07b610446829421114229ec3fc85090a0e24a485989128a13004426d86fb12562e7c48a450794f64b44664431d91f600443b484db0df64c14010801b04620afc13e8ca50bee0c744c189150a8616141a4c563149648ca18ec0110ed21d8c26d86fb260a008400d82bf04fa0c741a4857d1756141c43443498022136c37d930511f10c764c78919130e26542be923314962eaa15fc6a70712004426d8a47057e0f3a00dc0110ec61da4277801b11fe089c48088fd11f6173c47c857d26e24ad200dc6fb0022006c11a87630cca3a5200dc4ef044e00443b18769063a254c4c68963122e26144cc899306e61b742a185cf003624b40c48ecb1fa90c76277822700221d8c3b4850300360246048892112c22594485895d0afa0302048d203097e0f841a48a730122241448a924d23823f52048c37307c20c74048898a863b26d444f8ae5114e27f45fb88a114f6150c18e90390b9e15f42fc864f1462380a283ca7b09e1006e11880110ec64bca00cc37307c23bcc2a2801900364d82278ccc903de1eaa25fc955129e24244a689ab12a21b742e781b10d6e2b842fc88a1114e3a7453d89fd1fde380a15dc6a90df613c462f405b8c5a1432008c227002201cc02d807f8d3a18bc604405b8df6004434e8693159e089c00880730d3a01fc34985930df60aec50894232602480c02d8507097e3b5c28482370ffe4ab423093f90aae099c48092d3117220ec95044bf844e004403985930d264c0403f86fb0576284425f854f08c24bdc04a80a125f64acc480932d0b9e053a2a7c227002201cc03f86fb057628442a790031201153e113801100e601fc37d82bb14224c0490189010e1622fc3ca88ed11fa404447545098b261a7458d8a170e29141e0088507044e01cc2c9869d15a9141e113801100e6164c34e8c3a897f1a74113930100e61bec96b43b1994e255203fc227002201cc15d86fb0ebe313490e8abb0c5e01fc08386910b26366c92180951f4e3ae203fc227002201cc15d86fb0ebe2aec1d8401180fe004486e8c28895f502c5c9407f80220aec35384af00fe1bec25f8ca50eae18ac3bd44bf85de30a221ac0230712504a0eac21f210a329203fc0110d4e016c013915d00fe075415d805b00220e243538027095e4c7c37d847b0216291c1e9829d07b610d4a1088ab0f2a415448044bba6be235c1f988dc83ab01fc15d81d4895f1c5c008443580c23b9a0fcd3f712e901fe02d8011004e4aac21b82270576004402d8027051a07e403f883504be26944e786b8851b0e2437d810b020e266c52341f98576016c00886a7194a3d4c320917300b6004465282bb0d4e3d4c32086fb00fe0e24013822713c6419452383d326fa02bc14b8435008e2dfa0e4c38920e101fe15d805b0022009c05986fb07124192008c01103920aec113807f051a075637d862f0d4a1d4c0ea877b097615c20eac62f03a901fe008807f010f0b9c31a86fb0b9501fe15d8011010e1aa403f86fb207611ea0a2cc31237607e2043c011044e01fc0e485a713420aec37d84370a0e12bc25f808316f6157423d8509010e153c1138437134a05122a7c2ef0a9d15761138b7b0576020c21b85a7095e1a0c284854f0dc2021c60c908a810f021c6b1861f12f1153e4928905136a228452d8a7b13f514264be892f123206d40a244bf82a6004223dc75d1e521d5a0a2c3730d72228444f88ab14b629ec3fc89d715ca1e54831814508f606241058c690186066409b89bb00aa1f344268db0895f252c4aa8b19123e242494386e103ea12ba25dc62f0cc501fe008807f0bce308a03fc07f11e5054e352862f220901fe00882bb0392089c02d86fb00fe112404181530d2e179c6bb855704ea3ae43a588f90b0a089c2248697010623c437d85e71aee155c13a82670d5248dc23082b9002e009c05780d9220e04420a9c2bb0d521bec0a94449a2da292203fc01105764db40e48227134201fc31780830d2e179c2ab89a504ce1ae44508a5b0892) (ReplayFast.packedGroup 6 0x27f44508a7b036209ac05a41d18b5e009a0c8c01b0006089c00e81d103aa1bec00884db044a16bc281872f086e009c18c83b312a2258448a83e1136a2284453889f13fa275c57281908767004426d86fb06be199c3458dbb0a7a115422c80cf13a5064653d896123b6260c48a83e11e6a150c0d8837f1f3a0a2426a8f0b10ae015c0c8878b0c1e064a1bfc6dd1fd20afc66b870b03f611fc3d042bf8baa175c3d0419387c20dcc7ce83b30512064c78541d1844e004428184db0b5e075401383190df6089415f81d0844b1aa4117875683a319243838225066e06c448583e103a10cde7a189b112b90afe36e85af0022136c45088a714f627f45e48461057e3bec27888f8857f004426d833b066a21b429b842723c1089625f894683ab16bc9ff401d91f60074001801b057e10cc353838900221da426d86fb066e271c013831903aa3d1421a83db081a4f7c8e288a114f623f40088503044e173c1128fd506fd10d6353801109b61bec994939286ff1b744698927170213c445042258b9e1b7448f88d7129a26ac7ea81bb0bf208942b543378dba10cc35380110ed2136c21a8027051a041455583db08221ffc2848d050b9e16aa15fc01d0022006c21980b3004e0cdc22d80030ed20afc47e43378022136c37d837e857f004411386fb057e09f419b8293259611845e488b917062a6c31690c7127615f45d5462d921226ac919445b8df60a64746822f057d007647d801d00221da4001845b124225840fa8cc911722a6c0dc80110ed2182e601896088b7182c22d45b38b66075a30fc3eb2389182e001801d0372173c11385bf07c2247c7ea88b91536300a2dfc5cf0e0e480c2d5d2d119ad007600e88fa84d7176478140b594f63fa41f083730f4200647ce867d0512346a00ec0b5003a0c640088769044e000c28186dd04d616ac4a3895d214a25841fb857d0b9e15ac0d581b1202a242a2d5c6dd063200443b487070a06089c1f083eb129a25444d584bf0bf2173c2b581ab202915ae74e89b114fa380a135c0030dba02d400e831900221da4281826b12ba42944b0857d1386173c45088a714f62fdc4fe864f1c060a848f0426b80221da413588fc89ab3d3c78580f709a9116e008876911f909ae00885030006007418c80b504d606ac0d8901503a3173c36e89110afa0742135c01d00061ae44508a7b0b9e1b7400885030ed20c6405a88a713fa2fdc8f082a11c0626b432b41d18bf22b844e188a1114e29ec5fb81d0816b007400d80b50c721a94011822704d6251c1fb90fb126909ae31c86a50046089c1f083eb21f624ca05ac01d0c72004426d8f110ed2089c001856b129e262c489895f215226d44508a5b0c721bec00884db0d4a1d7410488ab0f2a030c1b983190a0602d4029805508b611fc1358d3314c1116e4da88ab0f2a39943c187d508b515ae479801109b6007431c8f11134a006c00e8023000634a41b986dd0c721bec00884db0d4a1d741048f1106321da4281872f086e1ae4450889f14b62b942b58915016a3fdc02b805521f624fc7f385ab03f6175c66b45ab8f4226e43c2885309aa38b22b5c0031a521ae44508a7b179211fc52d8cc91dd222ac3ca83730dba18e437d801109b61a943ae82091e220c642818fdd0f061f54475845b816a015c0298f8d02cb048c12b40b596063c2a00ec01b02c9000e00d801109b61bec2ae8003071233445f2828d004e286419d9127043e291c22f8411045e3a2a001c01b0aba116c113856b003a02d435482bb232e000a05ac965016a255200ec01b0aba116c00884db0df616ac2d780270cce1a2c6dd8455003a11622d7c23301663a849e245ab800615ae113938b12ca255400884db0df610dc3528eff0ea61d5c0139169046615aa22dc01109b6116c9de91df2221116e2d7801109121f9c26d86fb1dfe16ac22d8b671f0a115c5058c528b5f004426d86fb029e1d5c244908f020e47ac3438a0b244116ae00884db1dfe1bec0a78a070ead0dfe1178f1106760cfc97492ca800726544c789870bf215f42a1822712aa10dc4b2938b23fe0dcc3c688a1113e22ac145828910ea1e541bf8003125d0dfe4ca898f130e17e42a1857d044e47fc45389fd17ee220444f8ae513ae22844b2895527161e348fb801109b6140c21b81c706fe2464354822f1e22405432082c503520cd40348427010a4ff21bfc5430aca0a241458373229a0dfc2d586791f3608543d945ab90ea211c7ce87e5105a4d222b5c373125e480c352898f12324b5c0d881890416009c7a18ef301ca228444f88ab0a8e296c3fc89d715ca1e5410e8b4b01860154055877d0f6a00f46da455d80221d8c48041cd8022136c37d87e7029e05c43ab401b8df6004426d801b0aba0c740e688fe863b33440b88be4839b073418e8cff0df6004426d801b0a5e020c1138707086e15ac2df85af1316257c31683e10eb242a4637816d0b5516be21b82270022136c00d81cd0e0e0c7437d852f010615ac2df8cff0b5e33fc3838503012218b43ac816d0cd619c42e683670c160fdc1f089348c17182c4858921036207d466b460b935e22842f58a7b1fa624122f5c3730a862284453889f1e6a27f45728189123a160c143879d149916fe4a389510c5a1d6412f816d07d619c41b389328b5f25344ae8927130624441f0862d0eb205b40d881f50b57)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x231439e890283bb1a5c00b89d5193107664aa896512e2118c58241d789f2000c27f41d596ea39c20e6c1d1039a0e420e8c37506e625620e6d05108c625c20c9c177041a0dda0c8c5950aad054e391830f0a81053e19a83410a7d051e2d0841f218104de0a28557004a05bc09b8668828b155c4468673026f0b046b54111a3060f4a077c503075e25cc68684671785039e6798af925a902d63a4874b022102ae31a862f0539025606e89d48123085c7e29232810f231c54d8f4280331b8c51e4011a466294484b40038df6000c34e801109b61d9c3a9822700e63bfc8b4801881070ec44a840198022000c77186fb09b61d9c11380730a5e4c047638eff26a2164c3498dbb0129000e47f80030df636e400180830122039c04386fb0022136c05293bf016a089c9cf895112c2260c495891525120f843708189036200644da40878df6004426d80030106029404393bf1c5502460018083086e1bec113801109b6192405280ab010e02d40738090816b004426d86fb07121a9c668831d004e042c08380b481cf4d640ee40b59556291c22f840d1c1102ae99881d0814b1a9462040878022136c37d814f039a1d5c013801109121f9c8478cc723d5020e001808700221da447e80030106029437d801109b603bc07393ef0155029637d801109b6000c04180ef016a1aa4476855d026e34a4052867d0cfe05140d58027046e068a0a2c1f50dc226c445088a7113e22ac53d89fd15ca1e54618826b1fd223cc2be8f3d07c228c44dc87a9041e35a2052c1b91a5207d437080110b4e140c39784371362228444f8a7b15ca3fa44798a7b18621b841b983e1014a051209bc01109b6039c47c40ef8c6e299a073ca49046a112205ad3310775020e11380110ec61da400193bf010602d4495899512a2260c48a92890dc206240d8850912c23d0c00cc8a1113e3fdc53d87f913ae2b945448adb08fe006205ac0110ed21d8c9df8227086e024405580b51232241448881f50afa039c0138637194a08246e68803245d039e1c4801109b61bec030810523ea116445084611bc102d621b822700221da43b193bf012202ac0248389036202d407386e10312082c5a581930fd9039e11380110ed21d8c9df8437012202ac0d889271362227c4eb90670362012409a819a816b06c44c3892f136206245a240ab8d4e00445558a47081a0a72048c5a70a061cbc04880ab12162414488890926060f8437081f51386228444f8a7b15ca30c40a28fe920ce029642987e30f961fe442385450efa05240778dcb014a3162055c54f015619e40c48921003a249a055c54f03620cdc4558795113e275c45087f901561b840fa820b14422d2c7fb81d703b200bc07340ab8a9e06c419b889f15ca275c45389fd0a061cbc49091cd124e00741f0857d0cea28c4055819703322f7409b805705123f7c70e40ab924e153c0d88337114e27f42be91cd12420f8444f8ae5003a19d451885030e5e08541098fdf1ce24a141da40919232261c4b2938b12aa24bc2be83731386082c0d881891142229c44f88ab14b61fe45fb89fd13ae2b943ca80c31f3e066409b805700aa3aec70e8fdf1b7a3f3c5e680ab05fe0c0441c4083800600443b48763044e4efc3178083125626544a889150dc206c42848dcd12c222847a140838006004411393bf09b618bc0418389137e157405a89051212241c04890c6816b4efc2ae862f0d4a23b46e688a10e3248ca048cdcd1141020e0a98002803b0f840d88fdd0169006e3f48146800723fc00884db0df600740c8801b0006087c5f240038322004426d801d00363bfc00182270a061bec04186a90ea636ec19a833b0046004426d86fb2396483c29e40838e0e4e04048401b803a006c00884db0df6020c668828d004d020e0018191003a006c041895f004e1c1c90189290576244c0c48227129e0f8400884db215242d410589b513163fdc450889f14f61fe40c989d715ca2a2456d8efb08fe006431289808107000c0c8801d0036075404181dd8576009a041c6fb044e004428184db0e0e0b7c9018083128e24844ae890b03ea062410581dd1e6a0dc40c941dd8362200c4508255170226d408988d907ee2c7449a41938022136c37d874681071bec11380110a06136c38382df240610dc0ee80830eae064c34583e10022136c37d89b5114229ec3fc825f25ca17aa12fc01109b61bec493920b173d020e37d82270022140c26d870705be10dc0ee825f0bee480c1048ec70106064e488854309d5020e1f08373036226d445088a7113e29ec4fe89d706fe0d0c34380830a86064c79a408394f6004426d80830df64ccc23080948687004426d86fb20c9097e00884db01061bec3a98efb0eb21a0c763823908be116491a848b13990776013825f03ba0fac0938b1d12650b7e32080910d521d4a0eac0030322007400d801109b61bec35287530c4a0b7c013892112c20aec0ea890a85bf006c0018227003a064416f801109b61bec352875704121d4c312903b07c20d0c48a89a50b7d0d0e3839203036226d42df88a1125629ec3fc834303ea06242d98fd485bf1bec00884db0d4a1d4c3128227123e0b7c4a8890903ab162c0604191803a006c00884db0df616bc1128191071233445f280271432449c19d8a4708224f520c8c19111f502d62be83e1136a227c57289d7114e) (ReplayFast.packedGroup 6 0x12f4637c003120531a66348c6e99bf1a7c66dc5931a75333634e875f1559331e2598ecc997b1f747ed4caf8d4232a4367840f0eed32b620985a117320a5c16c833527d131b62c68c6c994f103c3684ca5896e2ada650c10f03ad327e3798d7699331ff46a98724992b27fc8ee4b5d841214d215acb2916b9061625b8b6a828b0ad48d14137828a04dc0c244e789ca139a5fec58d17f9322e378875f243a1d54162834103ad286637887670d46334420784e1046e1b44776819f14320f42642c69d0ece1b323c8c58d036e060c0fa82110f222b8a637c6f30bce28dc75b87fc98db2ff44608eda98d31bcc5058a2a98c7391c4e846418c82217262fc5570b923e1c19d85c498b333a44b9c0d323f103be4b983e901dd3156334835f1f0e171a629c6991f49313e348876d2735159640288b91cca3fa42b249f1804627c2626c8f5120623ac47988f1098e11b483d4c4383123ad46854c418d1a30ee2e2833b0b9130be3188cde98530e24612c5c50b960c241744c238ea61d54632909a915b0ed41dc84b311593076380822b03d9304602080e1074d2fe635082991ede44aa5f1c023004a08fa5efcd4f21b109060f581e5020e09025e2c6011f152ee61c58a14973f2af45038b97957a48748808c6296ff23f446788f711de27461a889d096f712dc5d94b6d81aa005a5b3d1b126190736421883b03a2352413981cd25252d964ab894b12922bcc8134b4b86ea0fe4797838f1fce00ec01c8f36968f1c0c75842238c2e088c39b4b4599221c7c2e34b3f8a8a357a4a0c0270c6605ca3d9d19f0f664972472ce7d12c623941f6894096772aa48a140ff89c632b407f8538897712ec93241cb839623944a983f91281194e4458652966322743864b2b8dfe02bc22e4b2588c236ec848870a964710a47964b1d880a0f3a1d2c3a50d0e0eb214ac2951a012c664938911043a237a582c3ef17892c0e344868d20992a5e20c8a9695ff2c34344868d0f6e0f4a2d6c89f149e228440685ac95c3299c6b74adb8b22495a567ce591d2d1c6638c853695773d545178f5c95330ff48e245b18b6210fa53fc6f900064d12539c4990e4d299e39a816b0e71295e1f38518949b0d4423390aa9497009c2729046863b1a5c16086f12252138418e9085274a42fa160c6f70582275424f82010e4d291e1f786b89463179c379901d0aae28861888eb8942f1be43aa4a13881e4f72508d39712a1280e842875506821d5a500c0b9025e038a4fdc313074527c6012824093c70fa45e149df91be260c4ba8b651275276e247844e93b3102414b859b1796274e68493e88f0f247449a88d512661e1c48349d182420ffc28e49cf896e01da4dec4e1063926de23f85d5189515961358782836b0ab41c741338bf22bd207ac6e91ca5002644f89d7026a06d445389fd0b0a159433e819b032e03d42a2856915ca2a1c5ef805300aa3aec3be8009026526be16089eb076526a609a87371712266e463867d27f522c637c8752911b066c0ce818b279121f61bd86e5098e2f8a426cac10b422134366486da80619ec3e44665897a1992429c42510a5217e24c8ff890af051c56148538b463ab2426c6c70a520b3a41cc69909320e9a41ac41914ad0df61be8547108d0d2610b8c1d0e6e1cf4024867509620d24416c27d07a1207e3bb88269007070436946638a06259447383e90cc507560ea8f428fef10343f3c29707a11f9602a8a010ad218144de47d581c212b23e7c497195d1efe0c293a08f6f018492b46298a124b8c3148c6c8f671aac1e585748f57002c168479d9b56370403091508f1b180460889c28f0f0f8c59d47478a6e14fc38cc0db02551c5e53f86b68bbb29ec52d86df06ea3cc4385838f02aa032417f878900261ee443e8a5b06ea0e3c17f86df101a177401e802d0056211c2d89136864b1b7c000802b226e39d419282e08e2312f4259891b0006243237dc91b0df612dc6ad88ca8df7244448d8601096e1b9439a43b1876233ba2b0c1830afe0d4400381210a3a217442f87dd10462fdc5bc82b10ac23b72375c6db0c0215fc1f286eb097a19ec5f146ef8aa2499a375cfbb15bd1b5e20d8e628ccb0fa433246638cc6239a077c37b01dd198e33189188ce330e4621466792b6259423389588ccb197c80c4663933a46f45f08aed0cbf231c3f788430cbd096e00381210f86208c03d82b11b1a0a44025825b1a29197e65e8bd08c83208c6c6462d82ee095a260c8c51196233453d88610f2a3fa438585190a3a095c17d90010982130c6a3460f898e38722f5cdaf000607422dfcfaf123116ce0f581e5020e3c8a2a7c20903ca16ba0e8c54f03a2251a2d7cdad254649d22b5c8ad12b1157610b890c8a9f0744650452f91b22ddc4ad4509a5c62c9227cc12111ad13c60fa871089d71dc420786cc89b7412c0f344d58dee1264a1344bf8dee43e40f3445b9db649d439b44498dc61b944b643bb88120e1435083ba886b008c0868433853a44aa1ddce7f154d027e02983e91ea1026e211809f01363a6c06d8ece87672ca439343b1903e2b9486c439f8d1234ea1c9c281050a26f208ec46902390dfe828897112fa118c4aa4343a7da24e41fc88dc861f137c54c42c18dee0b0216fc6910eda0b06594872285770adc13d829b073e3952146cc3905d5097e08681d6844f255c6d78392843f)) (q (ReplayFast.packedGroup 6 0xf1c16f8c84878f1b7c478846d11d6240c2d9870f078e4b522d9c217116622fc527879515da2a5439b82571dde13343048d7a878f07bc1e3448193e216cc61443c78b6630221e2c68709010e7620b838527c10b7e2708767143a31dc55e8085217d083e16f820f070a0e2447e88cf11ea23dc47888ef08c60c364e88cbd10b90b7e10780b9070a0e243b5837f2122233c47a88f711e223bc481890107ea12dc5bb885d10b620ec53d8b4b03f61c3a107c40f01720e141c486870d42083c1e283c709be0b7c2758a130aea1b4c448830c85bf167410784df09c602e4346880305be0e72401c20f078a1c563508714873b02e41e384b1070a0e2434683710d420c34401839d11234c3c0e048038712357c84e91f9219e33a21cec30d2122069c795851f263223d44628a7b101a0e740f781eb0142345c220420f881e02e41c283890d1a1a1c35080db041e070436887710eda0c3440183d1053a00944f88ea70481200e8728066841f036c20786870d42164c40140db81b6164c10747c182561c660a783350e31127e095843d820242fa107c0db081e02e41c283890d1a1a1c35084eb142630b456a857107921ffc858915b02e2422408088cf035e08244808c5f0b9a17a41078461164a22e445f883b0f2a23f447a88f111de39945a540db81b61dc43b688cf017210f4480411b823611bc4f787c0887b0e24848838527be23e447e88f511e223bc4818dc508da060c1df8b4b106e20ec52788b91d0a1cdc1358f56877f176c0fd8ed4861b2404478830d25aa22cc5278903077b23b46e28eda835f06dc46740db881e1a1c35086cd035e0f440328d6b01b61674095d0bf18c604aa06dc40f0d0e1a84366857b01720e141c4868d01b614dc29d834506be0cbc19a929b22321c9c0f39091120236041de430d88da23d206dc40f0d0e1a8436680b9070a0e2434680db025614fc18682df0959036e230857b093e036c06a80e1212214fc0a781e7068a0d7c19783bd92024b5445d8bf7077a170c2e6865711f90ef648092d511721f741de88df13062b8c49d43bd91fa4c8c80190aa835f0a7419880230e8d02e61c2804507121a3434383bf087a02e40d7840f09c226f45f283bd20760cfc6b543bd89c242f482e908525b106be343868d07120e1402283bf087a02e410481af0ed623e41de903b045e13cc6218be50b9a17dc47e88f715ea22443ca93e49ad71a841e8819f0da10ef61df81af070a0e243b588f90d0e1a34022843d01720ef450384f317ca08cc033833f07a20f6c6a184611b090ef60d7843d210a1dac3468389070a01141df843d01721a845eb933d20820ef45f241af8d0e1a341c48385008a0efc21e80b90d4206bc27a903b280113d6279862b17c906be1c48385087a06bc1178daa835f0e141c48209035e366a05cc75f0eca1d9c1bf80b909e927a644e92d281731d9c3b2875f094a1d2c1048d6b035e08bc11b8205017204bc07189e89b570dfc47a88f116fe24049688bad975a3cc20d7c83b06fe23ac47e88cf11ea23dc47888ef120206bc0fd8b4a9b531ba44b8443d877e0e1434686a1087a13cc90e91451ad71d7c3b287671ad5366e1bf84f590ba2dfa21ec43d077e0e141c4868d0d420a7427a921d0eba1d7c3b2876706fe366c1e880671d160b148fc8901113a4b4c45e886116fd293636f8a4c9b371d9c3b2875f07b623e41bf8d85915e23f446788f70ac223ba27ac43d0d1a1a1c35083bd09ea009c9ce8f1309c20e141df875f0e92357c6b5cc73120105ce0c381729abf1a34614443da4360efc1c2868d0d4248743ae875f0eca1d9c955890113c231ca1dfc68d0d42357c5cb8e8d1ad610f401392ab0d4207042c98b55077e15d26b5c3c50e9215e26afcd5f0e9635ac6bbd03b053237a26b5cd5f0e9635ac6b7c1c116a935ae35086c5077e15ba6afc68d157a40ec34386a103822f52652c54311f50b7e2a682df070a0e242c9857b17ae1dac47c88f711de357c46b8ca511c1357e6af8d638ed623f26afd32303062ff444487dd204533b639b88c70fba2b8a652c8e311b623a423186e919492f5e35086910ed61bcc2f38d5b0b262f5c0398c690ebe1b143b68d5f19da360c62085c505d2191400a8307004205c405b91f9243d357e3798e09145533b61e783d5021a33b427e83390b852f5e350869117ad356e35086911aa62f5e1c28bd69aa71a4464f4d4f896e04847fd4d47896e32aa6a1c6f721ed34a637b875f173d348e2cb8771081e070436a4a818d4a2a0268dc2db21e534567b9862f014a043c0eb8a03067a37a2161c76b058532661438ec1166d310e3928c7b1931305e1058c428cf719fc33d837b126e236c4868c1712d5344e47a837511e1342e01180210c8d341676c8d0500b645b2682cf7109ce3d4a680c755021e2ffa491c92312521bb44b64cff8d3e23e23b5c5ed0b3a1dac348855714421a2467f86cc9443288480e4cff99fe1a442ce85ed0ed604da67fc6910b3a17b42ab876b083646949fa4b7796ee23da679c4130b360a5c3d94cef83061924477858d282d31de534876709c23bec2b683d098c742fc00a80db20fd08fe2cf92b6841f31dc11f853900460daa106c499255d07ce106820f03e207ca0d7c121035e318a5e1c4b317852866770888b91162ff218ec75f0d42284c2078a190b420c72672c8f31a26) (q (ReplayFast.packedGroup 6 0x22e445f87ef0f2a4b34300892720222442248c6ff1ba50af600188ff0d261ddc6cc4251800607a412891fa853724c448e89250dd624820f4c1e9070e1a6c37f82bd0d1d07a62f088fd015e23fc14d80af000607a42f382510a923b1405d8491124e25344c3898912ba0f843a288a1113e29ec5278bd50aa512460018dbb0a9210dc63785030b9a12442d58900892318042be88b9117622cc54d8bf7149e270c327873507b648e41a284b1092116ae300857d0176173438685ab123e2484869826b07c2229c44f878d17ee293c3278651202e1cda2d5c5cd0e1630c42d5847f11e116ae300857d0176173447984830f06434c453889f17ee293c3278e5d0e6a3a1c39b45539cba09ac618879f1a6a32022a4c73b14aa24ba15ec29b015e179c1288ec50b9a1a0c48088ff000623cc52a82bd266a23c41f08459837216aa15eca55119e0fbc0d785aa853702bc0f48dbb04a21bfc0018ec50bc217341c484d708b2033c15e829b082214e41a288ff134a23f448190670a92249c300911e8a9323ac93988f8857b1abc2a98e6c8537419c48192ef11d907a605786ff1d8a17a435a81e905ce17042a4829b0d5615342b8429b9b76441434586ad00da153447f88f10ae623cc4d2837307c209f414d8ad51e1612c422c899f019e23ac02988cf084e14e415e80968a9307a42e082e70a921a2c1c4910483d31bfc9dc85cb0c6207a401346b59b761bfc7628387254e1ad45958c8c8d6b36ec1c3869b1d8a4cd469286ff0b8215541d186b523e615342b94ad584fa23cc47888ff134a1e5e1b983e10f2e3d0a057cc770d261bfc76285e9133e02bc36b80730d3e164c347845315aa323263bcdbb18ee1a2c1c38073194e115c2e08c08994f1bfc26e84d9089a32369dc802698ef36ec37f84590962094400185e70b9a240c480906d11d92fc63498c4684a3000c48182511d8a02c42f384b117e22402614d1f9213a33aa5f8c6ff0b9a07b40f5820903de14ca3b9c5e71201094676280b10dfe000c2f385cd24b209448fc9343041207bc070845908ae0e24173915917e23b1405891f92686038422b82e722b21bfc00185e70bc2496412885e90ee603640f785cd264e14ec1b583db084e22bc4808c29187b1b6c4814c2999ae23fa5f8c9011342240c36d8533235e1bec0d88cd697ab0dcc1f08a8e977f0f841b98bf11e852ede013863116350c3e206830e970f0ebc28184b3170e46e22f9c0c5019a295a250c5f304f2128418b4b9f898e4edc7aa44e58a761504272836a970f000c4b74b7b8e02311a5bbc46716f52dce220843f017a09744ee4b25970e27d2251c72709463232591c33919d52c7e34f8593155a34ea584c69f0d262f52580c6fd173d2bd66ad84fa94e3043c8584a398b3616d250ec69d0ece329a504c9751b6e25fa4efc11f0a35276e6558b5b096209f48954945a2a215ca331c66312f91c4610b89028df7243c388890a8d8b293c22d44fb941213ea33bd0890af113fe0df841700c6003458444fb89f601cc2c9869f15aa000c27d84ff0cee113e22791fa8cef01cc2c9869f0dea1a44965876d187913fe27d80730d3e000c22786f509fe4c4433b8c7b051919de27d859300e513fe27d80730d3e0c242c9828c89f71bd4348876b000609241c68387091e13fc5c6876d0cee4a7c7d48e4d07b6108c362841f0d7e49a416986fb0e56173451c84b109f64cbc33889db1322265c4bf8b1f128a2edc4c449dba4be4c3446288cb10ea21849098e0113bd1bee33b84ff03a6393233bc4ff091e1bd434891910cee034c1014677891e1bd42aa872a89ff1bd450e876d091e0e1c34880030cee102421186fb1c9a1ad45368ec909fe423c4e5ce8303c51bee37a848f15e919de37a848f1601092633b86d90df6000c8d892050ed61a4498089db070e28743b688f716460f6c2048423083e29c412486e3236612c44e586b48493262c4c888e112be260449e8d5124be12f42bf8e5104912c8e37d8003236248144ed86d926022c061c3869107462bd68c880b104f2275487c931095c723ec371890294e31bec001920526020e1c8d886910db2285250ecb8d260127be973921c9353146c5df8b72931f33ec6d4898e8df71bec47d48918ebe222e5418d42900708bc3aa82c51d2a07b410080b68df71ba447a43c58d220f12224ca7111f50f163b682c0863b0e1447788f1071202ac18e839d88c623d218ec38911ea02ac3af82df0d420e241c28649063a0e7425b8902873b0fc41a886fb172221645278b1312050c7628187771206164c60485f7063a354c22488fd181217dc477839d0aba33745fe439d896e118c4458b90863b2544499894912122ff44608b12815702ac47b83c511f90b7e107800d073902ae10780ab001a0e7447540ab81561a1c32482df205e083c20b83890d4223dc3b6831d0da231a40d582c1124616ca225c601089502ae16f88f70c92156410784170d1a1a1c35088030da206ac44884e1243a2f940559041029e0cfc4d440ab89c2412405590bf135302141e848918c9240bc1c490910b6715644818dc50b65200e1c48649205e15643b39091120637140d685b3842e26a21e3d1f91d4a33a216fc8f7078e0b7a18ec76b06390f1e3508b0114250b7e107800d073a23dc20b806f070a0e2434686870d4223ac47a88f9120206b459188fd0306) (ReplayFast.packedGroup 6 0x107471e4b2b8a06343c506848f0d321cbc90286d90d6609448d6435584de32ec1aa4b23a2a2370258cc4e300c21fda58bc6f10d52341257dcf43114229ec23f8bbf05fe312a4dbcfe9136e26e47ab83d70e6d2b6610d8c8095ab182453fc2190e6d130e2618f490a3129562618fc0949b296c2ee8f2e9497000c9024a1d8ec608e49ac84e70ead28461c286ab1ed128063468297081a1eca4e3c8391353010459d499d880e3c224b9c5cf0bf62932474d1590ffd239e1b5833109be2fa2153c4111b450a8e15182a7071d234e3af86f11df9200e2c68cec89831b6c26047e580ae1f92073ca5501cd046e0018802807700ec08d45ad8dc616b21e1c72f0785149e1d7852691330fa44d447878ed6322a332c72f16cd03be33280ee8e3304244e3429b87ee0a6a111c6e7044513c637084f08d8b0ff456c430380060c0a0f0c38503c11ad69da84fa8107253448f8a11010518c60e58a1d017115860db85608aa71dcc620454b8ec61c647764507822614e21d4c6f90d4e29fc3ae432f88c646a214dc37508d609b45f941f986ea11ac17b8bf2825f010424d8277074903de31888e8813712cc1a88ee10a36119c04d406b9d8a03dc28381f9093601ac0978385152d01ae0fc85e10bce17a4762806b01ee141c2a9869304a217349ef832f0536261c9d893531182507a14dc5e10bd23b14128869300d603dc28381f9065e179c2a990910b9a0ea42a5829a875323cc1d484c711e90a6e20d849b0d461a4c1c28e55053631e4895916301ae0cc4364454b81ee17842f48ec504a21a4c035850703f20cbc2f385532122173425883a9a5a20cd44628a7b16610cd639a807724450cbe20d849b0e02311c1c280cf075214e41b5832f066a33aa1d4c7010752034c05681e50a02427459143a9a3f230a419c9158819f0364067934283f317842f38ec500d603dc35185070aa6094484885cd0eee28cc35a81f911fa34347eb878711910a6e3498385081222542a586d283f334b435a81f900ea0ea414d88fc8a0f179c480855304a217842e688fd11ea23e46e288f1214e141c45d46358e02404a318c8d511ba18c46bf455380d6240a0fcc1f912c903de2f3825100d6178407b854da7be14f6848848191d606b42d988f887634f7c1638903120223ac6e29091035a2bec2d985aa86873f1c4ce42c78e2223aa07bc5e111fa17842f3806b1d8a173412882c701ee1a4c2d083b112021c0484883430d4232bc34781ab0a7a07bc2408ce88a7b1c3445f84a58f2a35a21d8c701041225cc2a743438b9a179c1288c4d120103de07b88fc858f09dc349814710ae28cc20f81c1162e1dda07bd2e112024b442d7909111e21c342a9919911661804362406b80d60ec42f385e1248d01ae2a6806a81734fb41a1894a80d702e403580f7094a1be434e869304a23b142f08555202614f431a829319d6413c163453da662009c50385ca894b1be4349869d0d1e178447e85e704a203dc03585cd202602ac47a890119661e1c45d40b98df21a74349853d094a105c05c868e8ea31a7439dd0cb0df74f0c01344a580d6129229ec06b0826129612886f90d3a1a4c80943b184a21a4c37c806b07620e2c81943b180d603dc1288ec50bce14f416f9031076208bc62c43b1808a129410292ab1401026e4be812111cd01ae37c8693174601ac07b82510bc204bc04d8423076114f637c869d186d026e2f080f70d2601ac097869d04a2026c2a586d3037e0ec204dc06b025e003407b8ec50a7a01040df809a8a7b01ac097853c8b9702b48fc453d8bc203dc12883b191e623dc47e88f511f2233c1d888ee875b119c47b41f9932a261c4b8897d12860ec4473412fa062168420f827700163af2035c0f70df21a7434982511d8a17a42f0806b0b42215c20f8277281a07041c28041075a3e9c06a93430e760b1c38f829f067e172a035c6f90d262e8c2f085e71d8a094407b806b001a04bc2df9247233601b408591f8825f17842f38ec501b2033c9a1924680d717340d788f30cf65024035853d025e0364067810103c607e496888b9166114f633d94090a7a1bec33d94090ea2226425988f6913325ac3e488da8a7b23f433d800d0ea214f429388450f0f2fdc6774751927224dc46a890708ce1d161f48bc28b7f010421180968a7b0f6c1f283ed11ba010404b45279a424a641db8b3700a6235207bc69d1d8a17a42f08767113a08e407b8f590936106c51981c10252139211cc6f926b208dc52540f7915a227437c87670d3a094476285e90bc2280c07b8429155a318c3a882e90b9503de4569067113a1be43b3869d04a23b1405d85e90bce17842e6933d081e03dc29381250ea618dc11c40f78e5e17ac457869d0ece280c1ed842527be0dac29e88b9117620ec3f7884317ee37cc58c92cd257e2d041438b37077212c47e780f70ea617dc44c453da81216fc258853d08c21d122dfd4090f0e2cc43a28fd50b7e16ac469886d1241270e4ca89791256238c9448ded12dd2696485896512ba3a7c49048ad8df21a743b3889d046608c4525486390c624720fcc7ef108607e495f8df316320f9414388ac913b1d9c37c869d243a1d5431b84e68e8b2274385473b86da0ccc84291448dd7131c10b890a8d9314e4364853c8d6b1a4c20483851afa152c44a463191ba12dc46d45aba33225322a9c70b15f6)))) (q (q (ReplayFast.packedGroup 6 0x280c8f7843c825713845f68b8f217d036e0418693190a16843b388270d3a2acc06d88ad113a08e437c806b210a47bc273849e81b7020c3498c850b421d9c413869d15660abc270823501b6143416287c081b713840418693190a16843b3869d1566036c2f9933b02560cc43a3423581061d9c11a90bc855f197c47980830d2632142d088ef0ad623ec0418693190a16842bd8767104e1a745598003055e23b411a84c5078a19ec2fb940915be1b2c43787d317790abe47d80830d2632142bd869d1566071c38985230ea61d9c04188270d3a2acc349933d119e240439686f1055e12c42a5921c8ea7020c34e8ab311f91c4e47e86cb9d1e40e232fc7670106209c47c456b8ece020c4138ca511f110f62738027004610f22a5c0830ece1a7482082c5210a4e6c2a5452d82e2493a291c00303a22d9c4b2837b12e114363ac9085093d131637e8b570ea608c427342af8de2459c680850d004d08d63b386fd045e405466881bf0a59054e046815281071b2c04141c3965e0daa041c40f11e6148c262823509ce1d9c34e808317fe17dc3b58237004e0c6411c82490f3223b4397840f083617ac212842907b6000c9ef88f111f223bc65281af050e2b7c6e3886f10e206343c987d30fc2233c47e88f5000e0abc7b181c316f1020e29184c5046a08dc013876704721e64207841b084a10a4281808306be18ac2ce914e810723b400193df01062404124856b14f607d4542865f12de238c389898a8cbf4254664896c8ad735ec2b5457f8b9e04ca2b5d3df130625bc471893f0cbe262a262c7990a460824397840f083617ac212842907b61d9c2b587ed1042210443484c511da06244578f90898b149c258869d00062424483890d11a2244414384c9098a0ee40268587000e0abc1348d370ace15a42a185f71162244a2b5c693081e1e64476872f083617ac3b3800314f615ac484890d122215fc489909518d224622bfc003121a419c07a456b91f21e64476852304121cbc207841b0bd6109421487670afe1be4035856b23de235410e84e70fde2bdc402893f0d26404463489428aff062412488470a8635ac470884900a61fd40d981988ad70a1c3cc88ed0312103c291872f083617ac212842907b6000c37c806b23de139c57b8a7f177a0ee42bf856b0dda2cfc51492cf0fc929fe3cc88ed10921fd463547998f32295e1e289008f33148c1198231004e1d9c37e869d09ce1d4c31588ad049208bc52b872f081e106c2f5842508520f6c00187991a4e21a44378a7b0fa62ef46b48959128e29fc4af4d6994f62ef46b488751ad6173c67a8d7f126629fc49b4d7f977a0a1c1dc856b08722f226b4c707130216ac5e44bbd977a2582693c42514ae103c29182330462009c3b386fd0d3a139c3a9862b115a48f23ccc3db247a1e64434886f14f61f4c293895912be258453fc46d1791148e207841b084a0f6c3b3889d0a46295c6b48a7e950b24f4664893e94ff1bf490e84b10e5e17ac69388f88a5b1bf42968a848a472274207841b084a10a400188ed0a4629fc3658d7b849223bc47888f511f64784467871310d11b2e212840f0ece2c24365869d1a7535ae49e88e11dea244a5a5c46d169529fe4808a7f0a46192444e872f081e106c2f5842507b61d9c378921d0962349e47d85431f2929fe47c8a7f0de2240253fc7671ad5148e29188fc8e2711b452d8a7b169607dc2eb87128a47227447d852314fe23e2291c7670d3a189469387590b2e148c2844a7f8ed629fc44e82490836109421480030a0623d448088f1119e23bc23692d10b0e197c52d8a7b0e26175c5a54c17826a305a6b4c7670dfa4c4c6b44d6ba20235a6273921c94ff103c4794a578ece1bf44f7930909cd28ee98088f1214e23d2460cb6f11823e2a32fc00710d2197a1dbc049147501461bd84c900a20eda3a8c46d1499185e26f909e8be71abc2718fca87cf185c53f41cf9f721c3a074c76526261bf427a8750806312cc23388a1113e22a453d8ae510c21c3c0aa880d07ce0dec1db85f314ae211c22080e9006226e40e7916a9847175c65590371d222d6a199c7650d3e1bf44f78333184534863b486fd18ca139c3a94d0f8d56343a5fdcd2117f529465288f8a9abf1a247b047b785321aac3db4d5389a23faa693c4e70eb134865288a6e9a2f0f844da4d0f880a0a641e74ad38ec22ffa30acad30c2a3c9a42fc76f10bd341681e81a299f710444d94cf394a23d52677c4cd04361ce2676c1bf10fd33ae3bb8d26998f0ce46504cbd88524f7265dc625181132a613386930aad329e34a841b1e59323610a811504ad1d161bd8744991745442b84c818d2a107c6934c778bee4012637c7e11fb5318e1c48cf298b31a7c69d47df899e1f7a623c58113ea19f45c9465fa326197a61bc3df10f92f862318cc684731a8c11c889c95671a4c5594bc3a6ea2b2a519c14714652f062048ca89683119c5a04b678de20b0a5a0c4b31782436232fc3ed050e0dec4108841077228a40288f5a897b2f8457783e9097a197a598c69508461b4a2afc67d0abe066a595c36b00460ccc95c4a4ba0ce434250eca871fb5248e5258922941b1aa450e46d98bce0ad21a4c601069107a6373872f240a343c50686d9070e1a642478b2b124a07a43958723166209e46e481d30a4a20e2598c48f0d320e1c726929f0a42) (q (ReplayFast.packedGroup 6 0x233c02988ff07de000c48181c90bee0b1c5e8819d0cf219fc0c581690762227c5278ae5151e320c1dc89bb04fa1e042b9827f0b2a23ba01fc0db11fe23ac0d688f50006240c0e485f7058e233c47986ab032a0bbc1d888a1113e22a44558a5b13ae1f1c430879504b60cc447b935b0a6a0ddc47e817d1b8200fc477433189ae2aac0248e8b03323a4c833403f800e04841bb807b00fa09546ea81770096013c06487a31b6200fa12dc0db11fe23d40018903032a0ec44558795113e293c17788eb035a072416388cf04b60cc447e834b91ea17dc5a6433191ea000c48181830a6a181c304917f191a134c0f793070c45065647986ab01b623fc47581ad11ea000c48181c9058e233c0ca8e6d04b70f6c47985f711fe23d400189030ab223ac0d688fb15c6184c30882d911de001c2c78c07114e227c45488ab150e209452787c70f2a1ce46a28e3b07ae1e2c269881d02420a4403e825506964ce20cac8f511e6036c47f88eb035a000c48181c90bee0b1c4678195046b0b64477419591ea23cc1c486ab0006240c003858f180e100c44f88a9149e1f1c0ca88fb15c6184c3088739096238ec1e9907d09a506563558e6c81b7070447581ad0d26036c34f833111e60654481823504b623d41f18e6d1b150f8e0e08e1f1a461024227425b8382036c47581ad066223cc0ca8903046a0b1c34988cf086e096c47e876b1c3e348c48083db081223dc82888f10242130212dc8f30c0e388447983e311de156447883f9087a1634589835104b6231a0cac8cf07c623bc00386930006020c69888f511ee23f409083ff0b1a2d5420488f108c62dfc42e88650f861f743ca807b16f2065488b433191d6233c1f188ef0d2610e447883310006020c69888f511ee23f41bd84b302420d4444c4331919e23ac48184bd066223da21cc8eb07c623bc1f680530d3e0e341b9843912060b1c55d88f5260223b437388830fe61fbc3e988c707721cdc13e8c3288730dcc0018083090223d21f1c69f0d26166c70a86d30d9e23c41ed8413084a23cc47b84bd19ca240c7a5875f1201036e0e088cf11d606b447c8439026a23c403988f51a26036c4778afd11e6014c1f1850d0d3a240c163934f1eb9143657e88f31582120206dc8f9119e23ac43688f30d42143447b840f01b62acc4818dc50469143646788f911d621b447986a1087223c41fc807311ea1a4c0e081ad0242118c2b088fd0ed6167448086cf0eca240c16384c189822c4a24fc6e5055d120647b84b308c6278a21cc8eb038206b447c8135119e215c4778587000e21b44798bc10776167402488fd03062de43ec8a8713ae430c403819d03363234109818b07250cc620d8b5483931cbc16388eb066223e40e48737118e2a6c1d8c8cf170223c447592332842163c1f7935b11de43b48c441c991d61cbc16388cf0cf21b6c37286e715c6240447a88ed0762227c52789d70e7a27dc25881c911e50ec646788eb24662e04a10858f11e20f6c71b88ee86631614198867924890cc639b88c7153647d211ac72f058e23ac1d8824911f60cc413e823511f204d47d98a9e846b0ec41988249119e1cbc1638235052e23f440188ee87630704467872f058e0ec421c823511fa1cdc4668795222e10f647b840f16a910e636d86e5120223d46318bd68763070447581ad0e5e0b1c47c83b112021dac47e82af0b0219d433c92ed078b27fc4fa43b191d604d435086db1712419c57e820f279d0cc60e0872f058e23ac12488fb0e2a23e439b88c717062bf49f942af91f21cbc47e8581090108d634981c1119e23ac0d6872f058e1dac6918e1f120223dc1ed840902421cdc47884770981070e795925f034216ac0c181c308da47644849337129e085c88e85cf087241e20e1c90d12da4aec4338d54834306844888913249a3ed409941a1842e497c1ad905b118e173c3f78b83130206b4623412b9e82404207fc0ff155204aa0c3c8ef120216343fd412b881e140c05589a918ad03fe0d086a1081e1b4c6ab812b0a0602ac3d98299038608d43668a13001a020c0c38c090d1e0abc07f90b112821c14198852b0796025c0238cb901ba078a198c40f0d420f4c04286c8855f1a3c86d8b2707a62c0c2ab852d12824fe211ac40f0d42135c55580851b761b22095c6a1081e1b4c0d58a1301064f7c095854d09ae1c0c9e9848500e50686350840f001a140c05588fd03421db4363823500c60abc041857b0b261bbc29e42af8106164c28180ab0d4201cc1d882391762400c28f423991da24040fa92ea846b2c1c1e941a18b261a84207850301562964350840f0da2140c0558085034212c485f853f06624cea0d0c6a1081e1b44042804903564e6c2c9857b11fa020c0d083c511f223ac48089030db616ca0d0c0830d42103c36881ab11da16bc0958e071a3e31a46b3925f0e7e231c3f78d4111d504ae2a488f90b6623aa041c5030d3a1d9c04186931566321436885a101b606840558a69010a04aa0d0c23504921a4c3b380db2736020c34e8ab311fa32142d0882711e608e415788f920ce15ec39785f90a86127c21e81a10d9623ba24fc5eb0d0110f688487211f790abe3b38083104e23e41e2823911e6020c34e8ab311fa1a4c64285a10af623bc3658900847323ec11ac6930ece036c9cd869d010632142d08827156622b444e86f900d6) (ReplayFast.packedGroup 6 0x40c42d083d718990af635982bd00e50f5e34f8a2c876f21c43fa8cc107750ece3bb8a328763384c34a85a104ee2f0404790d687270ddc4474381902209ba1bbc1b7000e163409083ff06a21f1c3c9886100fa36344e8803716910cae0df8b3085ab24f44bb89d111c10a462e78270846317dc829869f046215c213fc6910ebe1b32138d0111e8213c212dcad9145e3eb211acc7724bd054e348841b0eda1b4424c86f709aa29cc16183a502a643e2118c59320a508761ff8560842b4c8c4c44213922a244c5d5891081ef23d420b88cf11fa0f6c2048413082e103c109821511de03dc3839091075e240c1a884b7204e217442d8859104629ec4068a4f0e1e1c2c5e481550bb208741c083750e6a163413886010c0e203c40c8290843b110421f80bf04ba0d4400980070b1a20bc158832305c103de07b88d715e625445b2858d0c8103de383909106ea0e3c41b883d14b620ec527882510b622e407b870f0e16055410e8df9132d087652a84b715c1085620788f684271024207844f20a107261f589a3166e2dd48e2419b8b1e06f435d419799de1ea41eb8e76832b0fb47f9417d94da136a0b4c697076505863818e0f2601055e3728607099628f2098c6290f7d027e04f80612272302204fc417104e1aac1e98749181101c634b8fa4809f23ac0d688cf01b623fc01f88f9026a1614027890100e223d404f8903058e07240be8dc5211a42e492291f511ee178c479867d20ce229c44f8fa513fa275c34186871ebe159c0ce90831855027e03888f5009e240406d88ff007e23e42c288cf11d606b437881570bee0584478816911ee4d6c35d889f13ae2b94635809f11da23cc0ca87610262414a0cac6a717ca1d5411890ca82d31a6437888f90b0a1d8c24c8fbd02d223b41018c6b01ba1fd472a88ab21aa23ca0b4c69918a605a20b0c5f70de223fc47c8585035a0fec35d889f13ae31ac47681610ec613143418fa502d326bc829416191fe23dc231816911461a9c2588ad323022d7447e41578b0a23ac09a88cf02ae23c41fd86bb114e227c00489fd13ae23cc5c985690cfa15142af819700960824109878122523a2447b84631145055e2c288eb02ae1a6409a888b1a9a23b447d8c9518d5055e2c288eb026a1d848fa88fd114e227c4558009151a27f44eb88f30cfa09fc2b4819b0d4e0eda098c6f10ee61712038c04f120200fc06d88ff11d606b400189030392371484685f70bc63242027c0db11fe00fc47c858511d6233c0d691f5113e275c63588ed009e23d4001890303921b6c157908d0bee2d1a027c89f15ca275c47f8135009e23cc1f7805306f63c2c028888c809f1b7c44f8a4f11fe013c258821d15da240a027c8ff114e27f444f89d70262013c02580490dbe31ac47688ab0f2a228452d87070b0a04d40ab8ff7032e19f42b38b9304fa0cac1e883db00e223c41c28405080e0f6447b88ef0d4e2fec48140719fa211b47978c5d00e218b20abc2090e22084c35386fd0eba17dc2b491dd04fa0e4c47d83d111de103423d413198d623b42c28135033a066c10487110cfa1a9c10e86fd19622e4a01fc0db11fe233c47581ad007e06540ab89010dbe0ec4450889f1156296c53d880d149e1e540b088f3042a240c163911515da2c4c6778a951fee3f4425888f7046a01240cc819d0cfe062c09887a313761f443c18781015211c416a8442846b1aac3fb88ef1696298c478421591d606b446780db11fe00fc0ca815712020ec40b088f311561e544508a7b042a23b482a92d111063cc40248a6b11e1085646780db11fe00fc0ab890111d606b40ca83b102c223cc10e88a717ee1bf498286ab042a08d447d42158dfa4c1410a89f904b6009a10ac5f70c4a085212dc6ab229108d631789f9185e009a10ec4b109c223dc23388a282c3227c57288a717ee0fbc029837b043a3c2c582809f00a23de47ae88ed04fa12c447b89030d4a1bf40b082090eae29243ae876911f617dc10ac8fd0306162c95d4161843a014c4558795114221d436f89f7033a3fdc7e8867d02623df400f89bb11f61fa43c18d1b02c217542de4157832a00fc06d88ff119e23ac0ab88f307de014c10e88ed042a240c1638aba842b1bdc352816911ee1d8c26286390c76082e27386fa82d323cc1bd805307de06b46728f5113c607543e9846111e222a4877816882af1c1c0ca803f086e036c47f81c1119e23ac0d6825b11fa060c2c5823502ae23dc9ad81210a6a471410a82130416229c45488ab17ee21843ca885504fe0ddc1f180c908d204742588bcb11e2344c53043e383fe341c7ff865686ef162c0aa8b6f066317dc16c427f919e23f463788ee82af1bc42c586ab086e233c4758763225213848788abd137a0bbc77688fb004e17dc29686e9046629ac3fb88ed20ce23c43188d1311de220c0ab83b10536001c0258547114e00ec3be8bf7110226e211ac0db11fe096c47e88cf11d606b448181c90bee362c379827f046a229c54382d91fb623ba13fc8ff07f62844478425b81b623fc47581ad04b6240c0e486ab1be108d65e9823482fb100463e8b1311e2231c54d817d2389096e355917c832b036c47f87f511560ec20bec58b1b3a379a0b4c8fd0b16471201fc0db11fe233c47581ad11ea000c481803f07de12f447b81690fea22ac5c08bd311e23494477416991d6))) (q (ReplayFast.packedGroup 6 0x323c0ef814d0b6d0a3e40e828e8c9b0be41a946478b162582305c60b1e861adc2c589508c830dd423183f314c118d62c48b528c67020c18980448c631be43aa8be523de432a316c1bb136118ae26f82a68bf31dc40358c552799171e36f846719661c3c21f844102aa0bd405f8dce8b7b1a5c518433f8eda0cfa2d9d227126a0fdc4a345ab99ca23da2b5c80d1ce915a60108023029e09022b3d0870e5e0dfc8d58d0d0e72231c465884310c23874297455f905e0b822aed0cb230915362be85f91d39152e20e869b138d1516093854084171bf43b48d2118ca18ac105453f941643e2096c68b0d0610744d4913a813b0e142118d79013a040c096453d896e4c3229bc69f197514ae3c786b88a473204610865917dd147e58c8b228a1b178430e850d21323812286c61d0b8a32442e38689060a1c7c6c4450192fe0fcc4ab44f99002005a0cdc4031482066a278c4111605136e81d81a289ab27d409a8af0895b2aa472a449188e61c5a243cc0b0e15120612e82e088a7378c0eb8454888f162454c432f89720cba21eca8306b31c0439189eb0e4d0af634b8d42840b1e243d087d10f0a097478740c5818a032403e41a18baa308a099c735087a1cda092d09126021522071d06725dd011616585a10d26240c11c800b035e0114350841315fa12740e08777073a038c2da806b00e6240423d868d0e020af447688fd25a22d142fb81a081c70b2c0228903144601cc48088fd11e223d480188fb11f2429c64d8132808b08e40d782cb120601140719301120223f447888f311ea400c47d8f6b15f2429a071c903046a23b4480835911f9011624086a304720b2c2d08693090e01cc98086ff04a212441028191008a172413a8c2d1922005c2298447056e18cc0718ceb024a2eda243c2cb1206121c476890111e223cc47a846d098e41aa243c4810d260e2c5bd44818472036a21ec6eb0ab90e761b0827505a10af62098693109a0f3a11cc2390d3e302411c82cb057a288c349887f03561a7c47e85f7073a4c0431a439d920623b4480835983ea068211cc2cb057a23f481885a10d2601ac0398239059f155c380843c8597168434989030902121c37b84c104920b2c167903114460aba167cafd08261a4c2d086f7098208d4049800b038232b447b835912a2253c4a6839d17060b3a1acc6930b42024c37b84c1049208d42098afd001632b447b81c1095a2e0c47d88fd11f20b3e37b85430b02158c13e89d307a20b3c9f4819f06b2132e87c81e4895b217446384ad0e6a12dc1ce896c895b237c4b583f51a9d0e764638d4711e90b2e48186930b42120424386f7098208d41248093095a0e7416544ad8902024c256839d91ee0e7447844ad81261a4c2d08481090e1bdc26084ad11ed13062f38c5e895b40c42158481012634342d0890304924c9446388cb1076210c43088f111e6129663883dd04ce145c8e48e1c859734340e8800b11ee1cd44f691ab0e6a231c465884310c214bc28c8517076a0d1413e82cb04ce0e3c27c449d8b421a4c53a4487890e23b2049c5a10125121e2d0807501271db404944818d6a113a23dc557087b09d41f643e987d2217443288430f2a3d9c0288f510326467221cc6ff04a2324c88d442d824206dc03d43e38e022dec1f68c4107c510960e08b0887db17142e4833b05d10f8e906814e8343084476d84a51199024e212809306c2068434986cd0d123ae43498f7507c628cc03943e38106240c04190910626109434986cd0d463dd415741a18d260f8c21286d5037e020c7ba81a112050cfe5c6807283430c4c0358249055d053e8ac81e481271094049800b087a1d1c3498023067d024e21288270626024c041814f00d60af20a7c4250daa1a4459485370a82411421c4093884a0fb40498537156a14fa049c3ed084a1b5421e800b012615048968827029e32f43448eb8829f0c4c041846111fa1094480842d09b20ce40a79091155a1a2448185c3034110b64808461096211ec3668689120610b436d88c514f64b5438781a103de481c66a802688f71a1434a823900e61f5475184ac887b109434984399a120cfa1f6c4250daa0c4c041827505a2002c896809311fa1504230849d090e0c1c84883ed047224044818e5b03410fb62128826867f10947ba86cd0d423052189c5a30ee20d9c21c833f06264fd219fc3ed084a168c3b886d506ce0cfc75585370126049c0948d09004e2b34588433f867e10942d1877107da0d9c3b580830d263cb485d8073095a04a49fa853f0bc20fec8a7814f0c8d10e634990690ee20d9c21285a30daa0fb475f80930a7e3cb485d8cfc867f1dc434a8f770d16168c6be8ca707da109436a8367067e214c047913a87f700940108500867f0a7c012833f229d0fb63b885a307c7109434993ac87af1cbc0c788f911e623d41638b251ea90af6480890311fa0af41c683e3046240c42d083ed07ae23ec2e783fb260241dc47643fb8b9e31321f6c24900e6070c2c0896a857b240415e83ed12060fec47d842b11fa40c42e78277120608c412482af20ee2fbc56b8c2113ca23b4326868d1da50fee47e8231206224244a785cf042e41dc61388ed118a29ec51d43ed8766252a15ec90311fa08c428183b3057a25544a4894f0b9e2dda1f1c38d120623f447d89010b9e11b41f1903111fa09240d043e3886e) (q (ReplayFast.packedGroup 6 0x17be012802103ad14362c8850c80fb17c4394405d824206dc216805d00f9177620f868d281d12ce46d84b311b90a46485896512be199c14845998f2223ba2b3c027045629b44e54563911222145c18a4f13b5157e13b8ebc886b10d41dd455591f223ec82993d72575061e80181868aa3230447943c387860b822a7c7a510f6177a1e2c3c52411152613b88570b423af40ec83a4886713f421945118ed6024c70983b10015114e01b80830f0e1d7c3b5845320823402285c38517e113ce08f81190e85135630088c083c313cc0f044bd870a38fa246cb8712c111ee1b2932084a323ac12888f288a700dc0eb802724764872225c6530a350f5e54183a4878720ac4dd43658d5a0d0e1c28d3a862700dc20d8ab286134504021424b926a16344b041d9811e002a0e9c9390b1a25e20ddc8ef0b1a23f20b1c27d22f5056e37c85c8829b1ea472f414783a60eaa09ec88910ba16243628a0f16a104e6311890282272e9c1fe8bce81df04840dd8f1f180d02662be81130a861804077813916d6026443b887517062a6c4438ef0827315f446388c917062a6c5fb8ef08227150c371860117ce1cd446388c5170621d42b1832319e903be371857d0c02044c09e8b6b013221dc43c8875153622ec44391c50e16193c285864c813315f404c80ef01f226ec371860119ea2e140a388b911762e0c54d8bf7169e1adc09c8650828f32fc38580cd029a0bcc3c1413d8afa231c46288c9153629ec43a8bf7238a1c2c67a864f05e614441a9411381de15f404c883104361ea2077c57d0dc6180439b8a53118a232453d8bf7197e092c32840998a861b8c30080ef11923c640ae816301324aea077c60117ee27f4328815b169d02be2eb85d51371026697c888680db227c57288a713fa4e1c1dc40378d3e1a8c350869d12061964057806d1a1a04f4848830901de0c4c4c3897d12e20d0c577837b15d2231c46589431076210c430842b028e0dfc8988955206a07645b484a50092044c01b86c30131051e09e83130d3e261c036897d061202bc4b8837b0d3a240c84886a306862ba40a38942862701b418988f6867f2184252431386121a7432c89030d3e4064463884306260cfc47c90d9028e23ba19fc0af11e90c4e32c869d12060c2480c806d027a02bc3508d0d06fe41ac47a806d0d3a04f40579091118a29ec1bf870f03de23b435081d1101a34343448441014207aa077c30900da1a7409e80af21221a84686865912061a8c33180ef03a20dfc8d5831311b6235c46e821720324f442b388c503661772189c0530626085c55d40ef8d4601b434e86a1027a198c18480af0cb20cfc07788f6867f01b434e813d061202bc848865912061a7c46d88df11ba0dec10b8ae9028e19d2189c0ef12d10c2635088f284e701ac23d41b3901a29ec1bf8bc90e161c3c220843f0bb6176405f82610646004c2af413d8d3a02bc481813d0dca23d209ec76b0d3a1a84057806d0d461a7c09e89031a1a0f0c463884303a223cc465886111fa01146a4929304e606cc2318ee111dd06ce4b58b37126d04f63b586a111e61a8c34e86a1015e01b468689030d3e0f0c463813711ee210c34e86a1015e01b4686869f11f2051c85088ee826f23cc1bd88f481c7038c4764095826a001c0d9813c80db01b404a83130d3a0112036ccff00da1a84057809503a2196434e89030d461a7c19f8135061224d449b88d52656085c263813716fa149a184c6a10cb2025405781d100da0cfc34e89030b0e0d9446c83f9042e0c244b086a1015e25643b5896508da1a744818659042e1b9404a81d10d3e1a0c2ce8fd90e6e17dc2fc937e86cb1f2446d8217173d0cfe46b89470f9224ca184c601061225643728135035a112c4cd87368613180409a81ad10d6438484b88c70fde2e0c62343038226095a036c0af0d3a240c351869f00da09ee24f88f480db10a43b8859d0daa06ac34e80af0ed6025448186a10d461a7c344827b0b9a01ac2f7806d18a232e42a781eb20ce3134181427b8b3a1dc404a86830aae4fd41b2827a80db10a43b8859d0daa003403780af0d3a240c35086a30d3e1a245668129012e01b4872906707ad0c0e90884d4812b04b404a859d0ee2106c9d5419591e623d4467819511dd06760038aea812b106c344868b0d06067441c876d093205a404a8722833b1a7c34e80af2122240c35182ae826f014c0d9819c815f1a8434f868306061a2409b92670b3202bc8c8841b0dae03443458683167502be09b83090d061a7c35085990d164a9c18192670dae0cfc34e89030d461a24057827918a2171432292070a920aba184c6a10d3e1a0c1819267015e09e432f4251897a233a09bc2510d421a7c34183030d3a240c35186890d16123418484530aa2464413c8017133e02c41d388ed20ce1afc211813725dd0c262aa82510d421a7c3418303091a1a243458f070746108c536845d1d920c2417544538d161a0c360855684a31a8434f868306061a2c128848d1e9a1a2422982e5002e1a748fd9133016232848fc4675897a235232fc6890d16303c1f646598d4623aa2dbc28707be27ca26ac919130e250c8b8858709a90f5e0d583d7112d16662428302865b1c0472d830707d9077e2cc8a00806724b44908797123d00be3fc8189138233c41108d411dbe08a41968da5003e00cc01787e9108e) (ReplayFast.packedGroup 6 0x23f43b28d94864f1b7c1ba84771e6222e445988bd1076202c4308391071e10fc22082ad172200ac152c25d1a39094615280f704a2004c2d5800311ea0dd447b8477064e216c167432783de000c47a86df101a11040508a9325a10b3e2d588f708ee23f45c88b9511de40c446742a584a2004c07b800311ea3cc445e886111ee16ac23b88fd172222e4421883b11e623bc2d084a484a30c9400940f78ca603da122c06b0df21a4c7cc40f791ee03dc1fa88ce81ef23dc07b86930026000c47a837508ee1c1c122800b04a216842098273059a099c1c7883b050322e4920425181ee1a4c1c6803705be2ec4639424581ee23f447b84770026000c4f488bf0f2a4b446ac88ce81ef1a4c1d7818f0026000c47a88f70eca501c5508d2b07b602fc47680e791de4b4423b89e9117222f445f87c310c21e54073832f096a017446740e78dbe11dc6e18bae817f1d9412286c2802723dc48180e711ea1a4c05f80130e0e0e3409280f70b3a11dc25b906b11da19240c78037036623144658861172a225c7198a4c83671ce439a82090bee325c84640f7817e165c00988f708ee240c07388f5096e0dd4349818f0e0e0e3409280f70bee1cd47ec83db07ea225c70f40f7817e00dc6ef40e7871a113a05fc69311ee1c1c1c6812508ee02fc2d580f700e623d40e880e7036623148fd8a7b101a23f43878fb7088207bc05081e70e0223ea0d9c0bf0b5603dc1c689030e0e04946e2873481cf23dc23b89030e0e0e3409280bf0b5603dc10491f111fa0114465886101cd03de05f838d006e011466d40bf91ee11dc1c680bf117a218407b8a23089e06cc48140f7817e22cc52788f712061c1c1c6812500e623d447e84b7177623e205fc0130e0e02fc12887771a5502fe47b8477144602fc07b8707103d02fe1c680bf248109461c68045071a01cc47a88f712060a0449f88f712060e3403988f5096e1c1c092847711fa2adc47c41b391ea23f425b80e7972223ba009c38d0026113c47a40bf80e61a4c21c40138d2623dc383838d024a11dc1ba82510026164c7ec82cf07b6207a009c8f708ee240c12888c514f6312c383838d024a12dc1ba880d087e0bd43878155088202fc4658861118e2e0c16780e704ba004c40b826f07e22e4415290271306171c1558b5a81cf0b3c12888c7170620ec46288f7120612dc1ba843701ce1c1c1c6812508ee0e3c1f88907127624fc9ef860103663772167c251118e20ec462837501ce23dc23b82cf071e0fc447742cf8b3a11dc4818a7b18961734654425191ee240c25b837501ce1c1c1c6812508ee0b3c1938251071e099c19f93cd26310cfe48186651fae4a02128c3f104a10c9e47b8903096e1c1c1c68125006e164c51340bd805602f405442cf920612dc1ba8707071a049423b88371076202c45c8c4b0e1e03c60aa8441017e10fc17a87390e6a299c07883270f3d0946589890681cf1bbc47b860f1206094434986eb0b46240c1c6807311ea12dc383812508ee10ac07388f3067e0b3a377c8f70c1e1bac2d1864912060e3403988f5096e1c1c09284770d262bf40d580e70dde0b3e98c806b059d1bbe25b837508ee231c46287ef14f620346258f31087e11040aa82f5017e23ac25b821711f227d42e387a105ba4f1a375c38d0089183e2cd88f712061c1c1c6812508ee00dc3498a230b5623cc07383dd06e630649808fd9108223d439a8cb70c1d09ce00185a10d261be413946d7806e15c236ac1bf26151ad6312907318e90c96349940681930dd452d8a7b101a3f9c1c7870f179209a406487a113721e144148324850b231c464883b17ee38a45a542818dbe11b432493df071a02e41ba84370e0e12dc14088df12760d445c8800710ba216c41181b305610a0625b846d0dbe0dd43008ab70e6a235446388c5119220ec53d880d17ee0e3c1c8826b1c5200e45b94093927a02544c0407992021a443b5876d01261b5452b86d700f20b0c24c841b0d1a0e8c1d38acf06162caa03cc8ef0daa233c47883f90106240c4768211006e1ad447a86eb17ae284c207820f11f615ec2c988f9000e40dc91888c704fa0a0414283d5009201e2375c8cf120623b410888f31eaa287446446d79ac624020a1c8730b7216ec16e82d70286277236ac76d0852313c041876b12061ad4413827a8127024c480433f918e0cfc46546d399de299c4dd46d18d2a00dc4ec8bcb1732166c916457795520e9208ac9f1184901ee69c88370bee293c7c54079836e1f0c3ee807900f62de401c81151a6d152620f85488ae318bc2b8442d800e10b21e0c7650b2e18948398ab115021d641e085768adb18ec6be90cb0ada44aa365c693006e3fd2246c48d12f11b2601b8c348d871bf411240a58df202920c9c00311e9017600381930f7a0172360c6fd13dd1afe01b859b16351a8e0d889148d43131c51e469f9b8a3e2a34ec4730f051a06359889a8c0f181c4dd433f9076210c19f467b806e17dc50b82308ceb1a541c284091f522254255465f870a1a4c2fac03717610b362ab82d1059a2cbc2fa42cd8aae0b4416685e91c21196637c80371545194e3499031001a027427f45318ee201142d0841f04ee157c16885311f51193634983e380d60f8a288c76b0a22011212fc25f0ffd09161178245021a31122f8c5f1014917e637c8755198e170a2f8ca711ee5))))) (q (q (q (ReplayFast.packedGroup 6 0x229205ac39907361a6c13b859501f6286c1c283870d1a2b2c2e68a71216205c408080b505a214e400580f100821d3c762898f0c8608cc48088ff04771a0422c40b58202041c2968b2f0cb60db4628853b03d602d411d42a59e12108401f42918b2a0a163568d048503160c5d441438dd2211c0c6814284e736f4132c5ff1375096e233875a84ab070c83340319142203453d86e908ce32cc2d88030848b119c5cd42378d4a1be42f842359406114a0ebc0ff1a75070e54190ee835f1a9c27a8c650e75067631285911ad903ae12980eb04b1061e0fe92c08303162c0a04131837a3642051c47308e22f1430088c7118a23245c18a7b0ff220345fb8bcd186226e405187e310521df4222818d1a7e052417087090636193a092c1b1042e043c2828aec821f231c4668a9b0f2a1ae4289825481fb1a0c10540f78b9a03dc53686b7114229ec386804303de4d0c90b40f7883209dc2bb40f193aa01041eb40e98b3e09dc20c83670f55039e34d8e2e81c70b5c235843e81b722a4430889f149e130a064c407234102a61c2899c813f0e1c364409b8d2a17d204ac083006e2b0c519912d0a61024e6778e850f5101ee0c083be805300a40cc40138d26004a01dc4df1f45004e04d807b002600dc2078ab301fe00ec6b7809b00f6004c01b840f156603fc28180ab0076027c47a846d0106240c07185f50502004c281809b00f602ac20780370106240c383838d024a027c47a803b156603fc07185f5012612c499d827d27be2e0c10981c327be238c49f80951305024e9ef846d261a46dc46388c514f6312c5e4924d0126238203dc03b013e23d4236837501361c1c1c6801301060494481803719be01ec55983db085223cc26385271082210c53d880d118e3cc40788c4a80f723cc054809f0136337c03d40a9813623cc1ef88ee80f723f404d88f50026020c48188ef10fa23e201dc09f11ea026c0098083120600ec2c9859d00f623bc47988fd186e23e203dc09b0076167400980ff0a0602ac2c9857b013e23d42368083120623bc46788fd1b8a060c142807b1db62dec476403b813e23d4236809b0026020c4818503006e1c1c01d80ab09d632bc0d588fd0376060c03d8b7b11da4b5496882111f5501ee47e80130106240c11a88fb2482326c95d403b8026355c04f88f508da0dd404d8707071a004c0418125120606bc47788f3119e0fe400384c704b600ec835807b007202a441b88b304ca2c2c62540a9898e293c4058a8f0da611043e680a880f7131c1ba85b713e60e4447c827d00f5027e04d838d006e01cc2c98d3b00260e340398593013e355c04d930111da020c481803709d623f42cc88ce813f004c04d838d00e6164c01b8cdf09d603fc06d409b871a18cc009c09f0136004c00188f506ea0e3401b80c90d2623ac47c80e70eca0c942ce80e915421b3c20b9067048a23bc0d588cf11f63cd43ed819c81cf027c47c809b11d6004c47b838d11fa417c0d680f7026a060c2c086fd11de31cc035813b0b8a1f742fb88891db903264798693019201bc04d809f0026000c47a88f711d623e407388ef270623f407bc8f904e616040c1855481cf0f7486c8be10ea22102064c09b013e16ac009800311ea1b7c1ba88f708ee0e348d588cf11d623e44798f331082296c4068391071e10fc01c825d05e21f2468e409f8136036c04f8a230d26004c01b838d0192000c80940c98b5623dc009809f0b3610ac35a88fd01361b5c00188f50e0e1bf447692d105220f74193409f8192004c01b809f11fa1d94312859707821d647b785ef0f7d027e00980e701ee1a3401b809e81ef004c07386fd11da1be447b86490136000c47a837508ee0e3401b87071a92164c920829111722c7c4218741196a3d92073c593002600dc2b89005002618e431d802701ce03f447b80c9002611dc32482310e0e2a940c388ec81cf004c31d8639004e0034073838d18b2105c0308097197202d2073c0c900262e5c58f40c98d26164c00980c90e96385a064c8f70026026c6cc80c901ce23f43608477006e03dc45e88bf10c21e542c986cd25a2105c43185ab1721039e36080370c4a165c84281308193026c00980c916022c7a064c10f210a075c20b88268137032404d81bf0026039c31c903b2615039e04d81bf01922c2400980e70192026c0df912111ee11dc3b280f7117a218404d80130eca23f447b80c918f216ac23b8b91046e1afc47740e781921b5404dc0c9002600dc04d80e704a345d486540e7871a004c064809b075e063c00188f511ee073478888ed1c364fb407341cd8c72458481d87fe81ef01fc920409b91ee11dc009809b000623d479881ef1d2a27a204dc8bd10c20e3400980c9235616ac00188f511ee11dc383852f0b2603dc150809b085e1ad447e40f7871a004c47b8477117a21848d585ab000623d436f83751166202c21f8517063622e441d838f04ba0bc41aa8649059d032600980f701920e34128842f05420f6c2d5800311ea23dc23b8273039a000c4f480bf2481073636f837508ee22e4459883b10160e441c7843f088200ac17882a48193094421588ef01ee16ac009800311ea23dc064832f08ee2eb45c840c984a210ac1ed80f70b56004c00188f50dbe23dc23b838d0e0e0cfc47e8b9110ba216c0e68a7b1cf20554064433f8c920cbe3498037037e) (q (ReplayFast.packedGroup 6 0x1ac10784130fcd01ae20b83d1052e0c7200ac03b002a01ac2fb865f01360dc41c388f519d247e406980a100fe033c05f89c9120638c472d86e502660b4c6fd88c4819f00541e3407f802a00dc0a983c680d7005464b4069862a27ea00ac0690d2a1c0401b868f070e43f400a83ed020e00ec0468c2500d627c2034c6950e0200dc034868f268601fc1f68e5b0b8a47bc6208305140e48343b5911b0c89027e5fe88ee80ff4d0c4f585cd03de1a5438080370d1e0e14104809f019e01ae03f806a819f24042d585331205027e9a189eb040e033c906806901f61c0401d808313e20ba46128c29011a178404f927f00a60daa07dcfa7065902fe34a875f0879027e20d8538811b278479140698d2a1c04034403b80761c0c04f811a80d300dc56e403b80d200ec37e80bf045e020c08d80371506023407d8ce315261c647bf408d943e33a2034c03b045e02341e3803b045e00dc07d81a90076023437e80bf045e046c80a81bf02fa043462b8068821b0b140868f1081f700ec37e822f02361a543ff8a1521c603ea046c22f0106046c3af88d3064e0bc42b6863904bd00ee01d89010dee1dac08d8037150628141c281950a9206cc2a9808d21e906ce480876b00f247920cac0530b2611ea068cfd72619012606880d518ad00ee125870702361a541f187070076240c12588f5023606541d993df036601244c1898112e624ea024c90311ea4f7c0d984b708ce1c1c3bb8d2d0cca232c430804905aa262a024c707120623d49ef81b3096e19944638b830eee34b401b8b5b04fa0b441c2840907aa01241a442d18e0e240c47a93df036612dc33288c717062d6c4648bf709ee15fc16841b392f225dc4ba85cf0afe13542b1895a832b1c1c01d824b023606cc0ca88f68367167413b8857083e44b42af8d9706c619d20cac03702361674195824b032a0eec02481b30693231c3e188cf11de0ffc21641b3920623d425b824b0dca06ca0cac24b120623d425b80370236167419588f50dca23e40d98a2f0329092e01d811b006e014c2c98365279e092c69d80370236014c2c983650d2a374c1a48d5f1915092e383890311ea1ddc1188d7d11fa092c2338cf90cce074c2e788c086db32cc47b43498b2e08b411582918522009a19fc7011ba500ee19f811b006e014c2c9803b1a75092e1b6858d04960d2449e4381840e078a1b6d0030aa10d262638cc28077046c20d859300a60d9401b832b0d2a17cc01d856709590cfe08d841b0e0e240c47a8037156602549ef88f91b8a23f43268183200623ec32885630aa10236046864482371a4c08d833b92020cbe00988f085bf1bdc16f43278ebe1b0a16fd30117710236115808c8237046c37b9301006e404a08dc6f72602046c26085a117ad046e16f8d2902350b7e28882df1ff90c6e25b8ab711dd0bc6348875f06b2046a170ce850da5046e37b876b006e1d7c08d42d184fa46d48958960859f1a6421e4241a40e17242e282410676053a166c5ff275d093e03186ab07b2456c0d441db9ffe4d52014c02d0051052e1088fa1049e1f343c1814b03b5043e108810f0a0a01da073c40701cd0b0e1c089ba854b1ab48aa41f78bae07dc66b42918532251211dc5f713cd08ce34d900c843f1abc031830f22b206a20eac367081a1d1a07ec0fd1f4906662018b20820319ac294866c81f743a40a740f986ce167c334406d80da1aea078c5890c3d02d62be8348811b30740f290e70351022e37b87630d522834262811b0eae18ec273400f801e048a02bc057033203e40ea40818d72227c36d8a8f15f61e7a029c59500a63c24210841f0102071414840818b2a0a94029c2770b2a2b2c345838701f617dc04080b500a60f5c1d28aa921920c54255862f0119014e045868b0b2a15d420f9093084210641ed827d11d623fc1c3837121da1ae444f8ae5076a0ee402984b2816b022c040868b04ee165407d85f714360e141c3868d159617342f6861d159a2c5492b898f011a0e9420c84211c6201d447680ad03d607b40f782090cc622d410f408d8d1a17342308aa91f4e0354718807503d624c45d9892e8117020434582770b2a03ec50d8385070e1a3456585cd0522022c2f6861d0a462c544c7808d074a2aa47d38075029e24b411d892e811b10840e2408b85220204045800b011a107c0e2408f96ea462a046c69b04ee16541eb83a515520b32045c0810d1609dc2ca80fb0bee286c3468acb08420f5c1d28461155243247d3862f029e2404718890325a22ed2040c68b0b2a03ec50d8acb0732022c040808d00824b0c762903b211102362ca8acb0d1609dc07d8399011602041488a1b070a0e1c346800b00860b441a28bc3011a0b0c0e2408d8bee173490b862f120623d447e88f31f16060c71388c8811709dc566865b00821eaa040c39904ee1654565808101e200fa040c3990b2a1a6c13b8385070e1a343458acb0b9a0204166800b011e38d402080b51d8a0402040c595159608cc041885701160704047808d010216fc76242338d1616541cc8385070e1a3456580b50466022c7628041007d022e1cc868b0d3609dc2ca80fb14360e141c38acb0c86485c61f83fb00860e7404587ce8467165434d8277159617342b884ef242e30fc0218b2f05a2022c08084e70f9d04064c79093120223fc34086b919ae22840f78a7b03ca) (ReplayFast.packedGroup 6 0xee47880b9007201ac00a88ed0ca6002c709808300e900e601d80b9013a01ac00a88ed006e1a4c47888f311fa16ac00983dd06e6240405f800311ea1d7c3788463014217340c1809b014608c447d8a1911de33b44678b950242217442c844b10762cd41a78391071e151c01c8d1c813700ec4788013120202fc3af809d000623d42318693002a23b4479806b0b5602e447e88f917c223bc69788cf07d22e5201dc037015a00ec1958d2d017e000c47a875f11f2240403585ab017223f4479809d08ce2f7c3e2403b80d600548fd800b015a1a5401d809a8207014c66d40ff91de233c47e8393013d02e605c8537017d02e603580b901fe4494192840908461a5404d40ff8ed60cea07dc11f141d0356480809d08ce22bc475806b002a23b44e1812b1511033e3798dd2819b1d7c24e40698ebe01a205fc06b017300548fd40a3a1e23452034cc6900d1027603588f6813701ac47b88f911e623bc467800311ea436442289fd104a0a1c1f28121013624043b5875f27be001c1588c691aa208c45d4409b87ca2d02041c3af11f20114475808311fa025600188f511f2003403580950d2a027404d875f120223dc47788cf08ce087204ac06b09fe02e404a88f6814301ac00a8c4281370eec00a88ed01064f7c53c850b033e1be4378867b1202400c64e4095800623d447c84ff11de233c47884630ac1020e47c876b1202017400a88ed08120c9403cc06b00e9017600983af00d60054476894b00e624cc6628587151222e445e88bf0f861fbc41188610f2a31ac47584ff11ae02e40db8007068e045c02e406b80f2004c478831308361a5403c808312060054476803700d6025447e81bb207e23ec62481830106240c1d7801511da01e40fa82110dc223d409b84c71eaa23343ca825303562d546e288f90146444a04ac8fd002a23b403c8083120601ac34a88ef11e603fc3c888ce80d7005447680790dc2020c4818053012a0aba034c015006e1bc43af8234808b063c34a801511da011437c80490cb225843f589a503de1d7c25140498df24e7a022c083031e005401b804512021bc40248787210a114a024c76b27be08c409a818f002a23b40249297192a262a024c76b0ebe00dc204883f0462020c00a88ed0312063c0248069250624f43f88bfc80d31dac3af8037081220fc9ef8135002a23b40c483b723b901260c7897710a20f12022c8f30812005447681f50fd60c9447e4015808a23e400a809b1206012419284230d2a1d9401b859d00d61b3a00ac01511f900ee20f85a10abd00560c18581007623ac04d8903009201a44808045002a1552034c69511210126359809b1206011447c804911e2004c86f8013120200ec0418015006e23f43af823111d601a42d08ccd18cd0126022809b120623e4024800303a2020c47a8015007623ac3b5890106fe16ac0098693128e47644a594070e8a0f6c46b842b266e24cc2c38c988137026c480801509f61dac022803b04f5026e01d88eb042e028446387ef1706026c19780150b9a00ec47582170092011447c88f32006224c0d6866f13e9026e01d88eb042e026c050c0130e5e011401d8049002a09241ad923f26320c4c2d5409b918a29ec009803b11d6085c3978045009200546258cbf019a07ec04d93010f4e25244a7894723b241e423882dd1a324f1c3d0409b918a29ec65f81fb1896033443a88c7170600ec475821708c21cbc0228049002a09240e3937911f223ec4798543170a152483c88ef05e60a1c4dc934b153d0126024803b009d01ae01d81c0809301240358037082e1a4c0418ab3047203fa035c0490676012403580450ed623f400a8231007623ac03488f880d71dac66682ca80cf019c4a5406991ee027c4448b83241223ea033c94d23b212bc4994049809200dc1c286930d1e1c0c47a9123120201143658903081200541248017167609e403485570b3a400c0354049806e0e14349868f0e06011401d86cb0bba012420483bb086a019c6088041095a10cc4f881e280d74de405088f6809301241c28693006e1a3c3818f6d016e04245534045806e011434a806b0b9a026c0298593223609e469d8385081202ac0f1899f16da0e9a055c037047a42c204dc06b0b9a011434a803700a6164c88d827918a243e469d8ce318ad01ae022803b11d6005412480bf0dfa240c05586f712020584035823100a623d4050809a817f164c0228053006e0d0c706406b80d61dac0228053001a164c0558695007600dc05f838508122e745fc8d6f0f661edc57f8a7109fa040c08485bf070102fe02280ad8b26014c62c40ab80760114653803708361a54029859316aa075c0e040a1896e44fc69e409b92ee25e40e985cf042e33745b74045808a23c400989010d2234a416f404591e2004c480876b007623ac48180150462092410b873711922fdc47e809b008a027a04dc8f1002624043b586f70596337c0558dea80ff2c7c212406b8b2e18943b293130666453a00ac01500d60cbc03c406b80d62404009801511e101ae348801526021c0401d806b13d62724674934301aa02b41ac875f011a0452035c01526021c0447a832d0ffa1d7c481806b096e23da035c015260223d419687010ffa1d7c48186e51cb60b4c34880370d1e31042e2838b06e21dac7eb88c5101a23f422280a123f247bc84e852d0c8a))) (q (ReplayFast.packedGroup 6 0x1be42fb800511ee017447e88f9032617342f387731d8a17a400a806f11e61a9c270875d05de02ac47890c701f711b43bf40ab955212b41248f3880df0dec0e4405191fa23e430290530c0617dc00288f700ba064c1ed8b710b9a179c3b98ec5002a42bc05d88a1113e29ec572870b0e1a11b423881fb11e21e0c202841d137623cc02888ce809b14747ff84691f1900fe07d851c80170d4428d8d7101f5001600288ef0266017447e81b907fa1af44538bf706a20d0a002c05d0a0606e447e813300de00140c1800b0d021af44538a870301002e037813300ba23f4026800b000a06e447c803f16f22a1c45386b6807f04d44758063007e0f441d090ca80df04ec026c13300ba23f428181b907b61af445587951152218444f8ae5114e2a1c15088f90326060c16488f30b56462c7a88a29051201bc21088cf024214d442a80510c7e0474026851b1a9607cc69b8467201607fa037c8f306f6140c2d5805d07b61af44548861113e2b9447880ab08c619048308bf308f207e40378dd70f750b2647e8183026601740dc83db0d7a22ac3ca88a717ee10541a1804f119e02fc29a885503e64054476413b832604cc02e83390a0606e419d86b711fa04cc47c81931142229c53d8bf7150e27f41a18345059209f45d588fb027617341b68772827723f40c1805d03721be409d85c5026a278495588ea8687017447e81330cae3a642e685f716e2414a19dc1930266017447e83390a0623cc34085ab238a229c44f88a917ee2b94430918b04fa0b241a2904f1d32145c82980450df228aa19cc05d04ce09dc478837507e6118c5f9433380aa1e02015c02b1a3902a647b805d01aa0fcc05488f0822b23dc02e83f307fa0452018c8f700ba23cc2d5837b114200c42ea913e863f47144508a5b063e3bac0fc84d285f7194417d8654865f04a41718538835b06b460b40358cfe00d2138c33904e10cb6491926a81c71ba407140998b9e0262045c22f0115073626f81cc865710dc3824327886e129a05bc437016d0ba621b82e8864b117447a431d88aa23d218dc49511e902c605888f4816702cc47a4315889a23d2189c48f11e90c3624988f485e713b447a42f189ba23d2173c4d911e90b9626b88f485c7122c47a42e1891223d216fc48511e90b5617388f485a713a447a42d185c623d2165c2e511e90b161c488f485830e1c47a42b18dea23d214ac70311e90a4e37f88f484ff1c1c00a870e806b19e401a42418e02090213dc6e50da5065e371819683930a840e44025804a18a2138c42706b9097e49192bc84a31b94170424b8d322a2a049c6e5012507de36e81f68493239c1b7423d883213e20dec2f706a9038e1ba80e28263163c0984199837a066211cc6a50ae108d63568c8a8227162408942318d52136a0cdc58f033508963728cee843b18dc1d4420f8d2e327a0ebc69b167503261d780c8833b1d840ce408b81fa022a0e9c68b1a75074634c8f82839b0e14687412f884204ba0e5c69711150716313829481cf0e1407341c18d2e2d820d7c6fd035d06fe351809c83771a5c630407f8c8e01fa0dbc4e309e106ce34c885e83571d8458b419f8d2e0b020cac6fd260905f69c5809482c347f40514069a5e201a20a9d177017102864d380a0826f26ac0394133935a0172095c45711e9046e22f88f4822f1d84378822520e90456478810d912623ba084c015132a02543c689868027004c6814033802600ca083c01311c9040e00981ca81ff004c25d40f3802648e206ac0131135033600988c2817f004c0e240b9802625ea056c0130ef102ae00984308147004c4c640a18026245a04ec0131325026e0098774812b004c4cc408380261dea03fc01312c501e600989a080e7004c4a9406d80261ac2035c0130b4901a6009898480cf01940d3405d802623fa01ac43f088603cc01a4045875a2402001ca7b000623d49688a4511ed00fe3538293207606a201dc6310bf100e61f5828700d900de11786a9035208bc37e800321d5005600a88f50dbe240200ac003187a2402009c0bf007e00e401b810311f202e400a80130ab2491c2ac803a807f02fc1978901007602fc19789010ebe00e4009807e80771a4c01c801300d100e6035801511da01d4349803b007e156403988f500720054009906711d602e403588ed27be0174480875f18d208c447e86ed0ab2019c1ba8448807f23e401d8037007e105c05f859304fe0cea01fc013009d00ee00a88ed002623ac01d8039075e156402280788077102401c80b900d623f447788f9104e164c01f87770076064a01fc0390172027400a88ed1ab61d7c1188c6d120500ee2c98013007e10241c28bf90156209c05c88fd00d623ac04e801511da00dc480877708ce1574138802125c625048014039893a004c05f8039000623d405c806b0ebe0ec406a4039817e0cbc0668900802700e401d80131202020c28880830076004c48080cd0071020e01d809d071a020c03988f508c6005447686ed007223e404d831b012a240a041c03918f200ec51c8013120202e42c98af511ea23f404e846311de0c34467403b91e200e401b8083007609440e6912b154e35dc3ac829900ca452c26d86c726b9020e04188f900d600e420480b9103e00e405c8c7900161b441c28695013a028411880fe81430e1434a80ce813702e447e40838ab2) (q (ReplayFast.packedGroup 6 0x21d434b868f003a17342e885d3005a002c47780530b2a064405488f104ce2ce2005c05d0b120ff41a88113088e11842348463114e227c45488ab0e561e0c4788bf715ca21843ca81ef21da002c07582730ca900b6002800911fa00d433f805d0372064c25c8ce50c4223c432083f308c6367c1c7802d114e099c5fb81910aae23bc2bd835104d21e140bc87ac803b1a5c378800911fa00d433f867d0cf201740dc80050d4a064c01b803911e219041f98d9f071e22a4430801d01c60b5c1368ce50b720cc4477401d8a06017400e88ef0b2a077451280bb0b5600b433f8679114610fc01e82dd0f7220541374039800a002447e805d0a0606e40298ba311de16ac0894037800a002447e80350a0601740c9846508d2118c4788053174623bc2d58447153604f200ec3fd06a200fc053400980ba06e400281930c4a00e44548861001223c41f98463003a306c2588517068a067200ec193001223c4231800500ba140c0dc86250072228453d804911f619f44808cb31512000c2e685d50bae00dc00e88ea8013001402e85030372189401c88a1009223ec0c980091202000c01880598dfa1882004c00500ba140c0dc8625007222ac3ca889f15ca00d40c986f10ec2070c12a8a81158e23b40c78009041207bc0c688f30d02094c89792011ea205dc02c40358cfe19e402e8503037200140c98319096a00d447e80490c4a23ec16d80391142203421f804508c61bc43b088f1150240ec12a403980ba140c35c83fd01aa37044774035832612d402e85030372001401c8b9b006a23bc42785950152336201cc00500ba140c3528193008a118c378869711e21a3c02990ed11de03c4141808e806b064c25a867f0cf201740dc8005173610fc47782db0646014c2ca88fb11e22ae43cb88f280370bdc08c85150a1e26ec21f882b090100263b086f1022e016c865400591f201740c980050c92012447d86e9001223b401a85030ed200e448081b925a2006c478805111de160c35b87171142229c44f847108e629ec41289fd13ae2b947ea85d7057e1e0c409883300de233c20180ab06ae001c66740ab8a861834521406f80ba160c2a1819318d6464c475916f11e60dec1438adf07d618341da84c913750146074812f0e9d006e480805d11da064c236801a807300d434b85ed056900d601a81c118b606ea01ac05d037223b40c98901008a006e2c28c0c801323e4002804911f6150c02e8193038e006c48081b9006e002447585cd0baa175c02888f10072011408a89b5114229ec79f81fd015e0afc3e58383101a03d40c58b33006900e6024803711d623ec2a181930dd201743b481af11e6224c1bd88ef0b0600e2028c05d038e064c02488fb0dd20dd4236801d0ed206bc47983e11de62efc68b8a610316228452d8a7b101a4ac4102401d88da0dd402e86e911ee04543208d9f1142296c53d880d1e760e3c7f482048037192402e80fd0ec217b40dd81c3037223dc0d7811508c223c447985ab0d721e5c1458287177e22a41448861037a145a004c00511f201740dc8585009200dc475805d120223ec2a181930dd2121c230846d008a23c43b4820b035e1a2c4798a9706f600e4477400591f2017447e813300a203b400a8901000a002447d81b92006150c07b89b10a9a121c0fe81fb1142229c17c887517ee1e942dd82cd0035002600288ed0dfa03b4480801500a2017447e813311f2064c0378df511d626c44508a7b001223c400e846d1e6223cc24381ef0d4e17340558ce905de1a3a055cc41140e33a2004c00911e61a9c8768ff08013002402e406f800a23b4076822f1cd2278467485cb040d0016076890100ba04cc0c9800511e211b40dc8c0c800b23f4076890103ea03dc47d86f900ba04cc06088eb0d3600148769032800b03b448081930266017400288f711fa07d407b88fb01563034239847111f226c44508a7b18621e943f48fd50b9a229c4fe87f908c20304475801500a20ebc08e88ef00de2b7c21d867d029104760c9841904ee2a5c1d2815b18820a7c174823106c2076445b40f79202017447c8cc903722a72076c051000a23dc47e813311f2064c3788763033e05a447680ed11f604742e689d50176037407b8e5711e60dec2a1805d026a39ba07bc543032623b4376805d11e20dd407b81350c5a434c467916f11e504d64508143113d047647b80fb8d2e0ad207bcdf51495014600288f720a60144076c6970db1014602e88fd11f202ac4d888a114f60142055c1b900b90146480801500a212c447e88f90c0a180c2fb805d0266064c4558795015623cc26489bb01da23b47888df501ee121c386847108e6401a07bc64b0bb617643c181fd030e1c5a076cfd518622a24180869c815722ac3ca890100a212c482986f911fa23e430286030bee0174353875d041202ac73488ed25a206e48218fd4815717dc25886a70eba082445587951536240400a81931bea1884478846d0aca1c2c4dd864b01d9014682986f90bee001447b81330326014405588f30d4e1384206875d1dda005448080fb114203dc47881e117d229ac81d8a07043a417207dce6f00b903de236837514f620347f040ab80a2414c2fb800511ee0174099819316e217342f387731d8a005405588f1025e06e446780f707de1162055c3e101f64712028d0530bee2dc402888ef20a6) (ReplayFast.packedGroup 6 0x4437b8dd30932045c0bc85e7057243e413c8043075505e69ed8128822f072c37b84990d3205e415c89c5022e05ea0c9c1e91f161cdc0c7c2111241010e24c86f3138a0804021418d9eaa1b94529895c8277240c34f88f2825323cc48188fb1ed623f205dc3850d4e1014270813a8023000c24c804f083a004405d876f18a60d9c2a08129158a080c10640bb9206004441a8053093e0b02008c011009e107424c80a18bda02ec125401180ba12640278011070a062a008c9030932013c20e80a1002216bc6fa854b058243b47aa88c715361ae41f588ee8317107412540118bce092c16090ed204a17dc004890311d6131c00840a1809e107424c8903049637d416090ed0dca04fc4638a9b0d720fac050893f127a3a0410b8a53012224ec2bd81d281af0d9c74b854101ae036473983a6830f1a64160811883031b942638fd682d7307c22d40d385820374069816b075505ee160908102d614820bcc2c10562126434c90f9026a282c7598b63064905de954825e82e7265c108892a82e3240c10888ec82db265c7aa896082d70c94548908082d305a44bb892524c625d209fc13f0279047608e890282d312dc12f415b924a114476d4151861609220a1c14312be25840a4cfcd1241050e2638f5500ee49847b5892a827f1b942639324827b257c4858961042e3c6209dcbc720ae2fb209ac2c1026a29b41929081060a148209ac2c1074e0eac29283050639047e37284b714790476537831305821cbc34c80ad023212c439c81e906b22b8a08cc2b10e4e0c746449080822f02c44ea411381621792088c41101f50406304860681fb0a4c2e182cb002d03ee841811081ef0b54173831c81eb1a6c0eb8041095903c6058832481db08544cb40eb83da02cc0b9802681d337bc00940e3854e1abc34d8051080a39542f983cf14be0a741af853881ab137c060c6990ede1ca472b80dd018208f414e40c19cae037467d804281771a343438f80815f05b40b88100815743940d440a98d164a54053c1a300c602fa011c02300ca138c81483d9057614ea052c5910d5a1a6c028863d06ca314434784ad073d023e20285f30549020e011830f00c60752037c497093612643578b2d1639016e91289cc80b33764840404d85620b8480e40498dee155c51083110e3a3a8c193404582364204183828c807f0a545d0403d852a0af4392830d21f100ee2c886ad1a7500e637b82ed099500de1608dd280570c6c0154035817e3e5a018c2c5173900b62e985d1137100ae1868016803b018c93e400b85e60b4c01340098b16163c49f4003800623f40a88004800700242e6800311ee03ec00485cd000a192448090212005002602e81b9180629f4004818300ba162c0dc800311ee001435281931806229c44f8bf7150e2b945b7865706420d34005801512021c2c386846d08e64b440fd88f104660dc487683eb0282369c154879f09920ed2005c8ab0f2a229c5fb86f10ec605a40f78ba4801301742c581b9000a000c47b86a5032623bc0298595180623c445088a7113e0dd453d8bf715ca2dbc32b85f706420b642b7800911e609f477683e11d5d002600a8e031201000e0c9800500ba000c477859500a623c428181b91b3e118c454886100160dd405488a114b60e3c156880d0c82002411c88fb0dd235cc01584408017000c4778005146a3392001c0030b9a064c00588fb00ba0ff40dc86b91142229c4548a9b14f62fdc4308cb3120200746b88d9d07fa0d444ef8034803b01740c980030b9a0ff40dc86b9114229ec6598901000a12c460d918711f9000e02e83fd0a0606e4002801d11fa189401684b119ca306c48086b91142000c4fc81950b220a42016c05d07fa06e4295801d11fa00b40c9800b11f601741fe85030372145c28c8345024200dc48086b9006222843a8800300b223c201bc005003a067447e402d8a06064c230804508c62d7c34c88f0803b002c47d805d07fa00240dc81930b120d4412d86bd1202229c4548a9b0de22fdc430801d1ae21b144ef8119006a00b42fe8bfc806b04f42fe8634803b01748c384b5097201741fe85890d7a22ac3ca88a910c2229c5fb88a104b624041a8801d005a1474026825908c2382a016c5d30ba2047c279878304c900761a8805d0b121ba41fe88f106ea118c423851d0b5213ca005c05d07fa140c0dc80050ab2064c39785a7009223f42c483510d7a22a445588610f2a002c0418707003a12c425c84b519ca2924104802d1f7e00d447884630536147408f854e806b1be41778ba2805b0ff42c486bd114e2fdc053863502f6186a00ec5030092002c041805d037223f400286f90b4e15640c9811308c623c434c801d174623ca00ec3fd0b121af445488610d8a0464089846106a2277c0c98d7111561e5444f8ae5114e2fdc397918b05062d0c09f861b02d6328a005c05d07fa140c0dc804911fa162435e88a910c2227c57288a717ee001431786a5032643c405288f30b5600ec6ff918b1ae217345a140098a06001402e8193001223f4005890101060074477824504b612c405288fa803b017428181b90012064c00580451202020c00280530b2a23c411b8d9f14fa4902005c00500ba06e4004801d1142002c31786a521ea33da00ec8fd18060172005c8fb0de2002447e80350cfe017428181b9000a1a940c98a5b101a)))) (q (q (ReplayFast.packedGroup 6 0x265c2f58967123624c41f08f4303122284453889f115643443d7837d14b62fdc4eb8ae50f2a030c441805700aa03bc3be802d1f85041649180110176362c22d40d781ae240a077c5ff1b7a09cc3d687811036015413183b881af004406b925f01de041447e857d1362229c44f89fd149e275c09e93c1179a133c08686790dc61cc45ee8912821b0b1c52941059302257497f8087184d03be92f894f121204dc04840d78022035c05d813e81af2b8c00480e911fa067c0088d8b11e2035c489890b1e86227c5278f190412010a074c69701160f340c840d78022085c39b80bb918e2a6c30540a3858a0b941e7403985960c5a000c78b00020a3a00fccf31e85003e16289be80130174481800900721a5c05d82090de6028c16340098072179c34b80bb0432084410d88fd0b4e140c00887070b660024453889f11562fdc5438a4f0f2a035c1078921123a3c743d1801f0fae21ec0b88f8b011607bc2bd81b903062dbc0a082fb04b2177c003800e81af02247278f8b11e5035605880168183307401340bb91fa00e400881710176231c54d88f1218e23ba05dcedb0e6e1b9404488ec81531b9c47640a589a2188a051c0a9174102762fb90248113179c34b808b1cb60b2c87c40398a06004401c89230112028c4c8893d131624a40b0894f24c216247e48b0f113e22ac527879515aa2a540dc818322fe095c77781f11e921e7c3d1826d063e1f5c0cd812281130224481408b85620b843954089807223f402e88ef002217ec47892c5218d002600491c480631a5c1588030810b00444b0817312a2265c04e8923238a2c3c450889f09a2133c52789d70e6e0d6c2fb8613137602143568de9220a09f45f18df70499021649581bf122a06249f3837d066500e601c805c80d70b9417082c5063900e647d8903001223f42fd86e30d2e021437b8503002223c404581b901221adc00c8907114e227c2588bf713fa293c78c8ad50112082449d806b0a861854049803910620d4c74c408b8d2e1bdc00890c7113e293c5b58f190962082403590c7113e293c0458089218e228452d889f149e0dd42fd88a717ee37f44fe86e311022b540cb88f913722eac23782a31d31022e863889f149e022a035c19f0d2e1bdc17082c500863c6c18e8201244a37ac03589cc8143300c0c181570032023e453889f099a2fdc52782fb1d322b540a640898dc61aac5d080891ef617dc39b820901d1022614c83c911d1021602e8903001200442d991c5114e27f40448085247902262d991c5113e293c094408591f600442d991c5113e293c47e82e116d612c478c82090bf6229c5fb808b0d5a1ffc0d180bf0112021429c83451d31022e1638f1880871bdc4ea871b0162079a020c6f705c2067c4ea871b0162079c8ac82e71b2604aa008c05d0006022c2f68043002206e448188f711f2045402088ed011e273c4638a9b0b0a1af2047c0410022022c2f6811500861a641588313058227140f7808f04ee051a047c2c1120623b410888f911ee06e447785830d7a03bc44f88cf149e04e425885ab21020c7420584bd23d2041470483d08083004404585ed022a23dc02181b90d321bdc020810d120623e42c186bd113e293c5728b1321b223ac47990ed1741010637b8011011617b408a804311f206e434c82c100822b8c9bc88fb021a240c2c186bd114e227c4fe8a4f05021cdc4798ba1058d022e0218011120602b46a681cb124606e447b88fd026623e415788fb11da084429a884b2462233c53b868080870044029804323f617b431e86f721f22a0c4e24043802206e448180ad1a9a072c0218211002206e447788f707fa28fc08e404392462494494892b123a17ec2c4811f147a0c4c2588186800300041308d1080830c4c37b8699059e02b42f18f1b21f20b2c1928035822602cc8c640118932004402086f103563ef40458763017631ec00b80dd01b200d420c827707ad00d663d86a909ca107401a404180221264021876f01420e1472b84050be601040478a5f0bda0a9406a853a80831abc72b838509322e2c06b861701820104562408f880a0e144d9862b011e0a72050c0430932029420e80a0814b010c62981b30022035c08385ed041a074405282b100ba06e448186b9113e293c12f84c7124225749bf8eda81af1dbc24c86990832035a068c8f3098e04e2021c043070a101407a80431cae126434c8405070a0e8c00885f30d5e29b452f883504f2054429c8cf70962420c26f80d1022e017400489030372248c92f8a3c825f23bc20188ce822f1abc05f81a703460f2c33b40d1845612fa021c0110932010c20c80d10d161a3413b83a5022e04bc90f801706c21284961827122b1045e08b80d1906a010e02e801100861a3416090ed01a2240c09a88c7153605e209ac1e90326131c0a185f7066a179c2e18e611bd1034609a804321da004424c8179113e293c068890282f3002473740d18582131c372841d0d1603447aa8f8b041217dc2bc87ff0346441489e833d010a14e209ac043022f00443458034808712640c58043022e240c0838135113e293c0a1819302e31bcc11d4117820e04d444f8a4f022e240a09ad06f0d71045e1588011022e1a6424c80431a9a4c8409a82b903d20cd42588dbf2101045e0218011022e240c9ed892302e20d6a08bc2b12641010e24c818b0d32) (q (ReplayFast.packedGroup 6 0x243a015c94b088e28d4499401b805223f400d80011206227c527815b00562dac25b80308057006c4918001015a240c930802a8053006c00086811aca00a2015c69714de1ce416284b100560462014c90302b60cb4014901f029100a624680771255006e00080ad1206004437b8697057a06e400d803d0e4a43e4188819124561ae447e889f149e010200dc001015a06e415e84610dee240c00885cd13aa3e9c18d802900360fcc4bc804b02a639ba00dc37503721ae44508a5b071e22a4430889f149e203448186e5005e2b5402584b71b422dac28c801b0a2d012e4538bf708a23f0a020c8fb030a23da017c37512063c144bc4029929625446d9858b023d008e34b82bd007a0c6c4ea400180ba0004017890300021dbc2f6804d0052008c038805500820f841fb804b11e6015c2bd88ef06ce03e43398d0b02de009c841808280af39bc44f8a4f1db6015a020c0411ac2227c527806b0b0a249a020c041238a227c527805700d74de476d40578d5e24a44938057206d01066b28040808706e488540238022164411a80230ede17b434b8bd914421a341ed85f30085008e2c8876f0bda1a5c5ec8a210562004403881b911e20dd413382350d5a1ae4450889f14b6293c1c784610e5201f41018d8f01b217dc76d8f8b124235d4011404184be131c4af892124c62572014c05d000200a4017c6f30bc61dbc020402d8c3a1712014c029000200440428923010e01ac017895712362644498898906ea00b2017c0010052021c0358085124616bc008802f1212244c48883750a8640dc46390670f6100be0008df50bda00a4043806b010a248c2d783af0ede0044833802f0d6e23c41ba8f2500962e2422d88c70f62156c47c404b8bee03e4564402f924616bc450889f0112293c4eb867d044a116c54a93e71dbe1d3401787ad2506012c721406b8ede0ac417082c505ca01ac840811924b63824341807e8113248c2d788a1113e293c91f845b06ea4e343a64087810a00a400089030d56248c3b780110d2e17b46fa859117b22c34510868d03be022435c8087113d022635583db02061ecc07d81450a11021e5278df108b501f663d807c810b01c4000407f81460f642088e8a805300043b780290de6178c020cb29203900b62a181ac805300046fa802900e20044020895712ce246c4c889890a8600b2020c029000201c449185af0bda1dbc02083670b3e03e433985f71a1605d40b7845b004e231c466834115361e5435c83db06062faa020c029000201c449180110b661ae444f8a4f26f2116a014c00100e217b434b876f002216445ec826714421a241588df50086248c2d780410d72255c4b3891b132224c4450889f177e062452d8d7313ae11bc11389f7005234ca021c5ed0ede0f6c07985b306ce03e48a88b290a89010635c889f149e299422d402d92460564498400981660bc4840400180ba0004004802d008235d447e8903037223e430092c5221501060168001001216bc51a90670082246c9228988808302a4157402d80021a5c37b802d0bce030c5fa927f008202348f78ba118821912020c08919d2080405b91f8805b06e434b800100121bdc01680391aea240c35782a10a06497c37280430082294c02bc209014e06a2021d25f0d5e262c4c1910b113e293c6138209043e004a020c6e51302162c0504039858a2e82016cdf5008200e4020800900021034150850311fa497c01689b10afa229c44f8bf713fa293c4eb93c1016a244c10991931e323a640c1832904360bec0a64041801228d40004039932e246c4c8898901da474a016c9811222162c048400180ba06e402e8903005a00240088001008202a401c804300ae01fc19b889f149e063419a84c7031d01fe2f386f30d2e1654356819104ea172461c82e880af251c48f84c7017601da021c95112c205cc02b4039808200040168009002223f402a8039066e227c52783bc80730b842f380390d2e022c37985950322005c2e480d9019e0c5461682b7028a14e2020c00100120a8428180110112030c5fa85f7008201fc19b889f149e3e2c021407f8dca251c09b86a0808325444b08a511e850006016800101520044020807f010a257c49085fb01763b6a042c02d000202a40088009008201fc2818f43114e227c5fb8a4f17aa029456a87a9106223ec15085fb0b16060c74c82fb06a501fe4c58961125605cc1f08f43010a227c2bd8a4f1db61e6c1ad40419b6602ec9254001838e002415085030022015404380410002257c2fd80438dca01fc3058a3d02ae060c0474041801200b402a8087008212a419b889f149e2b8c02082e1033e1bdc34b8042810f00b4004898b12c21b8c1f08f43113e293c5728087098e3e2c665930d0bee09f42ca8c04810f262c371819f0dee00b434b800905c20104254804386b60824021808b21f20d8413a80eb05a20c5a02ac01111e1010602080e8805b37d4016805c80730d8413a8038805b240c00880bb00aa02a401685e70de605aa02ac903005a022437280c3038e0024150801100aa021c000890b12ba085c52940c38bce1a5c004819104ea43e4120400186ea1b941f08f43098e1e34450889f0f2e20345278bd515b21ce456a8000810f25848628057810e05b202ac0890dca251c48484c7042e02ec39c402d80120a8400880d7124616bc082899112ae) (ReplayFast.packedGroup 6 0x2ec2031c69b00e64b4449389250b0a010c07088a1114e227c08e847d08ce29ec03189fd149e241416080b901e61abc0d08131125100fe1c2869b007d04d635b86b907fa161449d40b9a5a2249405c8177148a0d2a087c8f7010623b4968810f190d04c6149868e82530e1434d840b112a4faa060c6610a7100f616082df001200d401e80c081471abc202838505be0a5417280a3054e0c740258e0881ef078c0f28a6d0d0a395201ec29301ed005600a803c80030004195410980020422092c015161d048e00a814a81b7005406d411d802a049208dc0150fbd046600a8486822f00545294115802a4ac2089c0151dbd043600a81ce820b005478b40fb802a403a07cc0151aa503ce00a83e681df005456c40ed802a2b52075c01517a903a600a89b681c3005438b40d9802a116a06bc01504d5033e00a8fd6819b00040be40c3802a3fda05ec001237902ee00a8a3c8173000492440b7802a3c3a05ac015203502b600a8fe8815700547ee40a9802a0572053c0151e91029600a8cd681430054573409d802a2a5204dc0151b4102560008ce28127005455f4091802a2aba047c0150e69023600a87368117005439c40898002026a043c00112310216000809481070004480407f8002250a03ec001040d01de00a870c80e70004497407185820b7c149831c80d7002c16a811a80c7005445a405b802a1adc44f8a4f012626e40fe849080af00542ec8471090d002614a800880ab227c1bd84c70b5a1862026c46108da0b94019804b858a0b9420683670a724a6c8404049802a23ac6fa840d06ce0ebc481850305ca0cbc16387371e2e17dc11485e520cd010600a86b9113e2b945278d53010100e617282c507a5003e172800e802b000400a4033858a3902018ca35245500be06686b880570b140058ce1210202cc0134029858a0c748408e0924a5008e0b38130803723c41b988f280330dd46694011839a10145e583088003000c0088001003600640188023017201cc23189030dca12dc01586e5096e273c01488ec80570dd4462880d1c3210fa014c5e3013a1cd2011c031003600642f180010022008c915807511da1a5c2cf80490065008e00081b9004600c400d80190bc61bcc00886b91142296c014895712fe0dd4231838f04ce1a5c2ab92151b062fd461d865d0a7e053a014c011000206e435c889f149e00c400d80190bc6169c32486e5005212dc39a85f7204a00bc231802a80670ae43798fe50d2e178c10090f9047e179472d865d00b500ae25b83750dca228444f88a901b6296c4068a4f0c322184015838f087e299c742825d0785008e02e8903003200c400d85e30b4e19240008011022a37d435c889f149e00e4112837511ee12dc2318619139e008a018c031000247ea018c01b0032178c0198019003600d401840338596396a018d0f9268500ae23a81b4803301740008011006200cc01583db01fe48ac03c850100aa018c51a81b900820fcc504897500861614453801913fa12c44168b5a8083252c3d3894d0b0a047a015c903005600c400d85ed0d2e0004008802f0082118c6b083751142227c52d8a4f071e39ec0b440419ac200040158925006200cc00d889f149e05a46f28eda805f252c48f8d65139d00ae48181c70062006c324804b008200a401589811aca008e23184b70dca29bc12882250f9a008c42d88a10a32091c35c402386ea296c011402b88c612dc1ba86e50056231c46288cb10762a6c4068861071e00bc8e2402b88c612dc372873514ce1844112802b13761ae432087cd114202f42b540418002010447b404b80620004008894b00821e9c4a685851825010601884b70dca00cc00d859103721ae444f8a4f0f361cd2019c0010022010491580790a02015451a80330a0201e49158a3500960152020c0310002358444f8a4f008226444bb8b131225010648180310dd2358444f8a4f1142296c00080110072013402084b7263101361ba801b0bda1a5c0008bd904ce0e3c23188f68073252c589890880630004008803100f200e40088001006214040268055929e0fcc4bb404d800200440188079245628d4026803387e6243c504803312e901360008011006201e49158a3500971e9c4a6890900671614048403191f6240c018803300731a5c1588038806700c4000803303721ae444f8a4f0b5632ac47c40338dc60ac400d800100221ab40dc86b9113e293c02585ab0e6a01dc01985f702c5012e2c886ad185a35741528c7f015500c64818031037223ac35c889f149e2cf447c4041921e25d40d88a3f167900c600081b90d72227c52780310dc600f62d58aed11d500be21f851704ba0b6c15581bc8057118c1ba86e50e6a1ce411280770c22091c13d85190f9a217442d883b004720341c880bd1ce9006e02e8001015a006c5fa85f70b7a15ec0dc86b7113e293c37985e70d2e1c8c51b80e10056240c017811f0046080a017c6f31b0e3b6c49290f91416396a015c01b000202b44818011005216f40dc857b0b2a1adc9158075114e2fdc5fa85f71826008c9f1892a8037017400d802b005e162c0158e6e805f0044000802f15a22542017c04312e900ae44f8a4f0002240c00d925f015a3b6c014802b004623b2015c6e50a7900a600088f680370004481801111fa00a400d802b218e2b444bb8451127216542da81530122))) (q (ReplayFast.packedGroup 6 0x1aac6ef85f700ce036200bc367081a0a5c8a3400d89c61aac28f8411024e018400680971bbe011c06f80c10a7500062c88b0d0d561a6c31e8385080a006401084e302220f4c085850d0d1e2aa425680170002037407b40198b222c343559256801f0174004800f0032240c47c88ef004a23ca00cc00f0012005415080510032240c04188f911e223cc23684c715f6007c1f08bbf0f2e086410d8026801f240c004802d001e020c47c88ef11e2160c2368f250536038444f81fb149e00d2007c02d0056003c00a8385080a17cc04188f911de0b1c2c186b7113e293c81b8ce711f617dc014402d802a00ac007802d009e02fc357803980ca08b40d2402d881a0d9c2718127036e14e404a85688057240c0078009005a020c47c88ef0b061adc450889f14f6293c079802b11e23cc414d81fb00b500ae04186b7113e293c45389fd11f200541c2802b26f223ec05d8ce716b612c4163827d00de038a01ac0f300b500b600781c700120054028808311f223c423683750b0a010c07081191142227c0fd81fd14b6203452780f31d0a089402d89bb05fe0bd43e680b7072900ae8c680298bc24092007c00f00b9009e05082890585003e041800f08c223e4968858501c100962c183eb18023fca007c00f00121924481808311f223b4477858304221adc60688a1113e22ac061847114f6293c3ca802b1fa9003e00a864900a2003c481808311da4b44014400f802a01441b38009081a240c04188ed11e24b44236821120d6003c086400980120172007c4b10a0d00260128015001e00d4013802d00763764004402d9bb202cc17882950b22002409586870d1608fc14685e10059009e01a803900763764013403b8b22074a013c03922a20a542c8803b004e011434d850d007a00fc05880d303d500f614a9081063a02c47c4403b806a0a542c882e7007a420431e80d48073164401d8dd9007100ee34581c5009100e614a80390d0608fc2868017016203c401d908080931a2c92b4045a2a216440138035052a00f401f80f11cc215ca01fc591159a02bc03e81e4807b0a54840831d016219c49128bda80770b9c1754039838a2b6a01ac2950b221aac17282c5161a2b6c0598009008a0b8c30e85e101f9003e4818025002a140c324808311da003c968821100520e340298035020e1ae405288a11156030c53d879525aa3efc180848280530844479808311e22bec1f08f43014a228444f88ab0186296c53d879500523efc6e7402995ca293c04181f711e623c400d8afb01d6045407c80811a6a184c673400f810623b42c88503075e003c01488cf025e1ae444f88ab149e275c3ca8039054a0394968929d0422094c0af8104807323b483388eb0442044c7868104806b1a6c31e82c105be107489a83a680530b143558411005100c6029803a80531ecc3db8038804b01744818029004a23c404188f9006223cc00d83e11e86228444f88ab14b629ec5278ae50f2a045407c80f3010207ec05285d71f7e018c47d403191f200a400a8031211a010c16282e5113e293c0468209058e1abc1538012806300d414a82e5058a0162014c90300ba00a4012808325a223c447c88ed11e6006c10883e11e86030c052889f1156293c3ca82231f7e0102014c0250c92020c968802911e223e447688ef0422160c79283f70186303444f88ab014a11fc527879500573efc81b8dce80530054206836705ca009496888f111f223b41088029211a23ec889880908c2141a014c8ed002a0a4c2c28043181a227c230804d149e275c02582230091009602e8903002a01440158029004a229c4fe803111f223cc477908d050223ea018c02905821a6c01e806d176100a602882c1080a03d414a82df01461014172802880570054028802b004a228444f88ab14f61fe45278795010623b447988ef25a24b5403b80ef04220fac79083010186048c129402b802a0b7c16082e501c6419c2d788f9248a23aa012c6b70d721614034401580ba23dc01f8649002a00944818083096e1564233802b00621ae445088a30ea223c2012c903007e014c00a8591096e009403f83fd0d72227c5278b13011e1e6c0434025807e014c31e8015011216442ac864900561aac586802506d21efc2fb8b770b9a4fd2015c4670d021ae406d88a1227e015447940159206020c01f801500e61ae445080790136227c52780890b221aac586802b146a00943df85f7058e0232015c2c50b2200ac15282f300e90056481803f0d360b0403586810d72227c52791fb052a374c00a406b858200fc34d806b23f5026e478824311e501e653d810e80eb1ab414a80b3008901ce03c922b01fe0b143ce406b852a2e7201fc05d120623dc01f88f100e6020a015c035058a0a5460e806b005501ce1f9807280570a5460e802b004e025411681e680e71ae44548861113e293c4508a7b14b6192423b8f0101b609fc04d815511f202b407980e90f52373c3da82ff1ffe0e3c1cb812106f1018e1048062807f00fc02e4063806a47e201fc90300ea018c01f86810d72227c47b8a4f00e623e447d90cd11e501ce0398e31019d00fe47b807500c600fc35b86b9026a15ec20082770252010c46f403f870a227c5278073017200fc47d88f9113e293c16390368173227c52784b7211a023a039c69b0e023ac42fb808f011a12dc10480351d42) (q (ReplayFast.packedGroup 5 0x240c47e80830d6e229c44f88ab17ee293c3ca80ed03060044007800911e603bc08d87a30fae0034029800b11de0b1c00380c301260592006c00911e6000447e800312061adc44f8a4f01da228453d808311e2006c05683e101560102005c0050006240c0c080188013000447e81830006240c35b889f149e03b44558795114229ec04183af00120b1c0618e65013a022c12b80a70015002600088fd0006240c35b889f149e03b44508a7b0106003447880ad0012089479881fb0029002635b889f149e22ac3ca800f000a1aac4538bf700220b1419f82ef0012004a007c0031206000447e808302724a74968873322fd003600086b7114e2fdc00888a114f6000c48188fd0106003c0068e6711d9004600088fd0006020c8018d8b1f85003e002800312060064087800f0021002e00b801509a50026162824f003a08ac0054005800a017448180091bea007a004c903010606e40048001026623e447e8dc511e21adc03d81171142229c44f8a7b17ee293c06b8f5701223a62004c0830372000447e88f9013223ec6e2813300121adc08b80bb113e082410884b1149e23b4006870102760b0416f80712102325c05885c100fa0902004c05d120606e4004801f800223e4163811711f900264818009003e240c01080830372000407f86b91142227c52788a910c229ec47c858511ee23f44788dc303b603ec03d8f57022d00861c281b90d36007c0008021005e22a447788f711fa0ddc46740218192455c073401f92060084004c681003e000400489028043240c0dc80010042297435b88a717ee23dc47e8dc5013d00860dc8001026623dc6e2811f017612c4019401f8372000434086b9113e293c47b8dc516b223ca003ca4711521f1c4538a87114229ec2c583ef004a001c00f80c504fe031c0658198803f227c527811b000e008400f8783113e293c4538a87020226ec67380a90045007e35c88a90f8e134400f402582fe0aca010c5d9069a046417e819a803f376c092401185ca000416f869b0022395200cc2950d3600da00bc0b513764d5c3c1401582ae015c3cf400f858a0b94153400d8d5e1a6c1c28bb0801302f4084400180ba06e4001890300ba003c0068001001223c447982c7003d003e0078015017e16441424015802a003c2c8823500be08b43ff4015800200344818009002a00040688008802b231c4628a9b14f623c400a8085019a358200ac46d25a90036000800f002a005c006804e802f0004018800e801b014c2c8812d1a7500060078009002a1aac0008019001a005c05f8039009d005e00a800f0012000400c800d0b22005c081890300ba1ae444f80bf149e) (ReplayFast.packedGroup 0 0x1740dc800111fa162c00280010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314781 : (runProg 6 (evenMask 217) (s2314781,get4 s2314781 0) p2314781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h26 h32 h58 h59 h64 h81 h82 h114
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u83 := (R u82 (R u81 (R u65 Z821 65) 81) 82)
  have u85 := (R u82 (R u81 (R u65 Z824 65) 81) 82)
  have u89 := (R u82 (R u81 (R u65 Z826 65) 81) 82)
  have u113 := (R u82 (R u81 (R u65 Z828 65) 81) 82)
  have u18 := (R u82 Z845 82)
  have u84 := (R u114 (R u82 (R u81 Z875 81) 82) 114)
  have u86 := (R u114 (R u82 (R u81 Z878 81) 82) 114)
  have u90 := (R u114 (R u82 (R u81 Z880 81) 82) 114)
  have u96 := (R u32 Z1587 32)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have u20 := (R (R (R Z4032 u26 26) u84 84) u90 90)
  have good : Claims4 f s2314781 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3614,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1517,Z2242,Z2811⟩,⟨⟨Z556,Z3824,Z556,Z556⟩,Z1749,Z2348,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u71 Z720 71),(R (R Z4061 u26 26) u90 90),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u6 Z1925 6),Z2434,(R u121 Z3149 121)⟩,⟨⟨(R u32 Z1178 32),Z4153,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u57 Z2081 57),(R u20 Z2654 20),Z3319⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3653,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1547,Z2264,Z2835⟩,⟨⟨Z580,Z3859,Z580,Z580⟩,Z1799,Z2372,(R u121 Z3028 121)⟩,⟨⟨(R u32 Z758 32),Z4080,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u7 Z1968 7),Z2464,Z3204⟩,⟨(R (R Z1369 u83 83) u89 89),Z2161,(R u114 Z2687 114),Z3375⟩⟩,⟨⟨⟨Z460,Z3718,Z460,Z460⟩,(R Z1585 u96 96),Z2299,Z2855⟩,⟨⟨(R u6 Z642 6),Z3880,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1836,Z2390,Z3086⟩,⟨⟨(R u20 (R Z977 u18 18) 20),Z4110,(R u20 (R Z977 u18 18) 20),(R u20 (R Z977 u18 18) 20)⟩,(R u71 Z2004 71),Z2487,Z3239⟩,⟨(R (R (R Z1422 u84 84) u90 90) u96 96),Z2201,Z2729,Z3433⟩⟩,⟨⟨⟨Z507,Z3762,Z507,Z507⟩,(R u1 Z1653 1),Z2329,Z2893⟩,⟨⟨(R u70 Z679 70),Z4027,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1875 u5 5),Z2414,(R u57 Z3112 57)⟩,⟨⟨(R u7 Z1122 7),Z4128,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z2048,Z2613,Z3292⟩,⟨Z1457,Z2226,(R u114 Z2780 114),Z3515⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3619,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1534,Z2252,Z2815⟩,⟨⟨Z563,Z3828,Z563,Z563⟩,Z1760,Z2358,(R u121 Z2935 121)⟩,⟨⟨(R u71 Z727 71),Z4066,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u70 Z1941 70),Z2439,Z3178⟩,⟨⟨(R u57 Z1229 57),Z4157,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u121 Z2102 121),Z2664,Z3327⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3661,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1553,Z2268,Z2839⟩,⟨⟨(R Z601 u5 5),Z3863,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1806,Z2378,(R u121 Z3038 121)⟩,⟨⟨Z778,Z4085,Z778,Z778⟩,(R u7 Z1976 7),Z2469,Z3208⟩,⟨(R (R Z1374 u83 83) u89 89),Z2167,Z2701,Z3382⟩⟩,⟨⟨⟨Z474,Z3724,Z474,Z474⟩,(R u32 Z1595 32),Z2309,Z2859⟩,⟨⟨(R u6 Z650 6),Z3884,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1847,Z2395,Z3097⟩,⟨⟨(R (R Z1027 u5 5) u17 17),Z4114,(R (R Z1027 u5 5) u17 17),(R (R Z1027 u5 5) u17 17)⟩,Z2019,(R u114 Z2578 114),Z3245⟩,⟨Z1429,Z2211,(R (R Z2751 u85 85) u113 113),Z3439⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u73 73),Z3786,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,Z1695,Z2333,Z2906⟩,⟨⟨(R u7 Z691 7),Z4031,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1900 u69 69) u97 97),Z2419,(R u57 Z3122 57)⟩,⟨⟨(R u7 Z1129 7),Z4132,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z2059 u72 72),(R Z2619 u59 59),Z3298⟩,⟨(R Z1478 u85 85),Z2230,(R u114 Z2785 114),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3633,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u32 Z1538 32),Z2256,Z2820⟩,⟨⟨Z569,Z3832,Z569,Z569⟩,(R Z1772 u3 3),Z2362,(R u121 Z2973 121)⟩,⟨⟨Z735,Z4071,Z735,Z735⟩,(R u70 Z1949 70),Z2446,(R Z3182 u64 64)⟩,⟨⟨Z1334,Z4161,Z1334,Z1334⟩,(R Z2140 u58 58),(R u114 Z2674 114),Z3335⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3689,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1575,Z2272,Z2844⟩,⟨⟨Z616,Z3868,Z616,Z616⟩,Z1824,Z2382,Z3050⟩,⟨⟨(R u20 Z903 20),Z4089,(R u20 Z903 20),(R u20 Z903 20)⟩,(R u71 Z1991 71),Z2475,Z3227⟩,⟨(R u32 Z1382 32),Z2185,Z2706,Z3388⟩⟩,⟨⟨⟨Z481,Z3746,Z481,Z481⟩,(R u32 Z1604 32),Z2317,(R Z2881 u64 64)⟩,⟨⟨(R u70 Z664 70),Z4017,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1851,Z2401,Z3101⟩,⟨⟨(R u6 Z1071 6),Z4119,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z2028,(R u114 (R u82 Z2583 82) 114),Z3257⟩,⟨Z1439,Z2218,Z2756,Z3446⟩⟩,⟨⟨⟨Z528,Z3792,Z528,Z528⟩,(R (R Z1718 u2 2) u50 50),Z2337,Z2910⟩,⟨⟨(R u7 Z700 7),(R (R Z4052 u26 26) u90 90),(R u7 Z700 7),(R u7 Z700 7)⟩,(R u6 Z1912 6),Z2424,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z1156 71),Z4138,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z2064,(R (R Z2642 u83 83) u113 113),Z3307⟩,⟨(R u32 Z1483 32),Z2234,Z2793,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z3642,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u32 Z1543 32),Z2260,Z2829⟩,⟨⟨Z576,Z3839,Z576,Z576⟩,Z1789,Z2367,(R u121 Z2978 121)⟩,⟨⟨(R u32 Z749 32),Z4075,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1958,(R Z2458 u64 64),Z3198⟩,⟨⟨(R Z1345 u59 59),Z4165,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2147,Z2679,Z3351⟩⟩,⟨⟨⟨Z425,Z3708,Z425,Z425⟩,(R Z1581 u96 96),Z2278,Z2849⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z3876,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,Z1828,Z2386,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u20 Z956 20),Z4105,(R u20 Z956 20),(R u20 Z956 20)⟩,(R u71 Z1999 71),Z2483,(R (R Z3234 u59 59) u64 64)⟩,⟨(R u32 (R u20 Z1393 20) 32),(R Z2194 u59 59),Z2721,Z3417⟩⟩,⟨⟨⟨(R Z495 u3 3),Z3758,(R Z495 u3 3),(R Z495 u3 3)⟩,(R (R u32 Z1613 32) u64 64),Z2325,Z2887⟩,⟨⟨(R u70 Z673 70),Z4022,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1864,Z2410,Z3105⟩,⟨⟨(R u7 Z1113 7),Z4123,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z2038,Z2594,Z3261⟩,⟨Z1451,Z2222,Z2767,Z3508⟩⟩,⟨⟨⟨Z551,Z3806,Z551,Z551⟩,(R u114 Z1736 114),Z2342,(R u57 Z2925 57)⟩,⟨⟨(R u7 Z706 7),(R (R Z4057 u26 26) u90 90),(R u7 Z706 7),(R u7 Z706 7)⟩,(R u6 Z1920 6),Z2430,(R u121 Z3142 121)⟩,⟨⟨(R u20 Z1170 20),Z4143,(R u20 Z1170 20),(R u20 Z1170 20)⟩,(R u57 Z2074 57),(R (R Z2646 u83 83) u113 113),(R Z3315 u96 96)⟩,⟨Z1491,Z2238,Z2807,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17),Z3615,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17)⟩,(R (R (R Z1528 u86 86) u90 90) u96 96),Z2243,Z2812⟩,⟨⟨Z557,Z3825,Z557,Z557⟩,Z1751,Z2351,(R u121 Z2930 121)⟩,⟨⟨(R u71 Z721 71),(R (R Z4062 u26 26) u90 90),(R u71 Z721 71),(R u71 Z721 71)⟩,(R u70 Z1935 70),Z2435,(R u121 Z3150 121)⟩,⟨⟨(R u32 (R u20 Z1181 20) 32),Z4154,(R u32 (R u20 Z1181 20) 32),(R u32 (R u20 Z1181 20) 32)⟩,(R u57 Z2083 57),Z2655,Z3320⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3654,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1549,Z2265,Z2836⟩,⟨⟨Z590,Z3860,Z590,Z590⟩,Z1800,Z2374,(R u121 Z3029 121)⟩,⟨⟨(R Z761 u8 8),Z4081,(R Z761 u8 8),(R Z761 u8 8)⟩,(R u7 Z1971 7),Z2466,Z3205⟩,⟨(R (R Z1370 u83 83) u89 89),Z2164,Z2690,Z3376⟩⟩,⟨⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z3719,(R (R (R Z468 u66 66) u73 73) u90 90),(R (R (R Z468 u66 66) u73 73) u90 90)⟩,(R u32 Z1588 32),Z2301,Z2856⟩,⟨⟨(R u6 Z644 6),Z3881,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1837,Z2392,Z3087⟩,⟨⟨Z1013,Z4111,Z1013,Z1013⟩,Z2005,(R u57 Z2499 57),Z3242⟩,⟨(R (R (R Z1423 u84 84) u90 90) u96 96),Z2202,(R Z2747 u113 113),Z3434⟩⟩,⟨⟨⟨Z510,Z3763,Z510,Z510⟩,(R u1 Z1656 1),Z2330,Z2896⟩,⟨⟨Z682,Z4028,Z682,Z682⟩,Z1880,Z2415,(R u57 Z3116 57)⟩,⟨⟨(R u7 Z1124 7),Z4129,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z2049,(R Z2615 u59 59),Z3293⟩,⟨(R (R Z1475 u85 85) u89 89),Z2227,Z2781,Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z3620,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,(R u32 Z1535 32),Z2253,Z2817⟩,⟨⟨Z564,Z3829,Z564,Z564⟩,Z1763,Z2359,(R u121 Z2937 121)⟩,⟨⟨(R u71 Z729 71),Z4067,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u70 Z1944 70),Z2440,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u57 Z1232 57),Z4158,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R (R Z2112 u73 73) u97 97),(R u20 Z2665 20),Z3328⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3663,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1571,Z2269,Z2840⟩,⟨⟨(R Z602 u5 5),Z3864,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1811,Z2379,(R u121 Z3039 121)⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z4086,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,(R u7 Z1977 7),Z2471,Z3209⟩,⟨Z1375,Z2168,Z2702,Z3384⟩⟩,⟨⟨⟨Z477,Z3733,Z477,Z477⟩,(R u32 Z1598 32),Z2311,Z2863⟩,⟨⟨(R u6 Z651 6),Z3885,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1848,Z2396,Z3098⟩,⟨⟨(R u6 Z1060 6),Z4115,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z2022,(R u114 Z2579 114),Z3246⟩,⟨Z1430,Z2214,(R (R Z2752 u85 85) u113 113),Z3441⟩⟩,⟨⟨⟨(R (R Z524 u67 67) u73 73),Z3787,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,Z1698,Z2334,Z2907⟩,⟨⟨(R u7 Z694 7),(R (R Z4048 u26 26) u90 90),(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1901 u69 69) u97 97),Z2420,(R u57 Z3123 57)⟩,⟨⟨(R u7 Z1130 7),Z4134,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z2060 u72 72),(R Z2620 u59 59),Z3301⟩,⟨(R (R Z1479 u85 85) u89 89),Z2231,Z2787,Z3572⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3635,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u32 Z1539 32),Z2257,Z2821⟩,⟨⟨Z570,Z3833,Z570,Z570⟩,Z1777,Z2363,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z739,Z4072,Z739,Z739⟩,(R u70 Z1950 70),Z2448,(R Z3183 u58 58)⟩,⟨⟨Z1336,Z4162,Z1336,Z1336⟩,(R Z2141 u58 58),(R u114 Z2675 114),Z3337⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3690,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1576,Z2274,Z2845⟩,⟨⟨Z622,Z3873,Z622,Z622⟩,Z1825,Z2383,Z3052⟩,⟨⟨(R u20 Z905 20),Z4102,(R u20 Z905 20),(R u20 Z905 20)⟩,(R u71 Z1993 71),Z2476,Z3231⟩,⟨(R u20 Z1383 20),Z2188,Z2707,Z3390⟩⟩,⟨⟨⟨Z484,Z3750,Z484,Z484⟩,(R (R u32 Z1609 32) u64 64),Z2320,(R Z2883 u64 64)⟩,⟨⟨(R u70 Z667 70),Z4018,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1852,Z2404,Z3102⟩,⟨⟨(R u6 Z1073 6),Z4120,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z2033 u8 8),(R u114 (R u82 Z2585 82) 114),Z3258⟩,⟨Z1440,Z2219,Z2757,Z3467⟩⟩,⟨⟨⟨Z529,Z3801,Z529,Z529⟩,Z1730,Z2339,Z2911⟩,⟨⟨(R u7 Z701 7),(R (R Z4053 u26 26) u90 90),(R u7 Z701 7),(R u7 Z701 7)⟩,(R u6 Z1914 6),Z2425,(R u121 Z3136 121)⟩,⟨⟨(R (R Z1158 u83 83) u85 85),Z4139,(R (R Z1158 u83 83) u85 85),(R (R Z1158 u83 83) u85 85)⟩,(R u57 Z2067 57),(R (R Z2643 u83 83) u113 113),(R Z3312 u96 96)⟩,⟨(R u32 Z1484 32),Z2235,(R u114 Z2796 114),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u7 Z296 7),Z3645,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u32 Z1544 32),Z2261,Z2832⟩,⟨⟨Z577,Z3841,Z577,Z577⟩,(R (R Z1794 u67 67) u97 97),Z2368,(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨(R u32 Z751 32),Z4076,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u7 Z1962 7),(R Z2460 u64 64),Z3199⟩,⟨⟨(R Z1346 u59 59),Z4166,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2150,Z2681,Z3352⟩⟩,⟨⟨⟨Z434,Z3710,Z434,Z434⟩,(R Z1582 u96 96),Z2280,Z2850⟩,⟨⟨Z633,Z3877,Z633,Z633⟩,Z1830,Z2387,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨(R u20 (R Z973 u18 18) 20),Z4107,(R u20 (R Z973 u18 18) 20),(R u20 (R Z973 u18 18) 20)⟩,(R u71 Z2000 71),Z2484,(R Z3235 u64 64)⟩,⟨(R u32 Z1394 32),(R Z2195 u59 59),Z2722,Z3420⟩⟩,⟨⟨⟨(R Z496 u3 3),Z3759,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u1 Z1644 1),Z2326,Z2888⟩,⟨⟨(R u70 Z674 70),Z4023,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1866,Z2411,(R u57 Z3106 57)⟩,⟨⟨(R u7 Z1116 7),Z4124,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z2040,Z2598,Z3262⟩,⟨Z1452,Z2223,Z2768,Z3509⟩⟩,⟨⟨⟨Z552,Z3816,Z552,Z552⟩,(R (R Z1741 u66 66) u97 97),Z2343,(R u57 Z2926 57)⟩,⟨⟨Z709,(R (R Z4058 u26 26) u90 90),Z709,Z709⟩,(R u6 Z1921 6),Z2431,(R u121 Z3143 121)⟩,⟨⟨(R u32 Z1172 32),Z4144,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u57 Z2076 57),Z2647,(R Z3316 u96 96)⟩,⟨(R u32 Z1496 32),Z2239,Z2808,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3616,Z141,Z141⟩,(R (R (R Z1529 u86 86) u90 90) u96 96),Z2250,Z2813⟩,⟨⟨Z559,Z3826,Z559,Z559⟩,Z1752,Z2356,(R u121 Z2931 121)⟩,⟨⟨(R u71 Z723 71),Z4063,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u70 Z1938 70),Z2436,Z3155⟩,⟨⟨(R (R (R (R Z1210 u72 72) u84 84) u86 86) u96 96),Z4155,(R (R (R (R Z1210 u72 72) u84 84) u86 86) u96 96),(R (R (R (R Z1210 u72 72) u84 84) u86 86) u96 96)⟩,(R u121 Z2093 121),(R u20 Z2656 20),Z3321⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3656,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1550,Z2266,Z2837⟩,⟨⟨Z592,Z3861,Z592,Z592⟩,Z1801,Z2376,(R u121 Z3036 121)⟩,⟨⟨Z769,Z4082,Z769,Z769⟩,(R u7 Z1973 7),Z2467,Z3206⟩,⟨(R Z1371 u89 89),Z2165,(R Z2698 u84 84),Z3378⟩⟩,⟨⟨⟨(R (R (R Z471 u66 66) u73 73) u90 90),Z3721,(R (R (R Z471 u66 66) u73 73) u90 90),(R (R (R Z471 u66 66) u73 73) u90 90)⟩,(R u32 Z1590 32),Z2302,Z2857⟩,⟨⟨(R u6 Z647 6),Z3882,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1842,Z2393,Z3095⟩,⟨⟨Z1019,Z4112,Z1019,Z1019⟩,Z2011,(R u57 Z2502 57),Z3243⟩,⟨(R (R (R Z1427 u84 84) u90 90) u96 96),Z2207,(R (R Z2748 u85 85) u113 113),Z3436⟩⟩,⟨⟨⟨Z519,Z3764,Z519,Z519⟩,Z1661,Z2331,Z2902⟩,⟨⟨Z686,Z4029,Z686,Z686⟩,Z1886,Z2416,(R u57 Z3117 57)⟩,⟨⟨(R u7 Z1126 7),Z4130,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z2051,(R Z2616 u59 59),Z3295⟩,⟨(R (R Z1476 u85 85) u89 89),Z2228,Z2782,Z3521⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z3625,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,(R u32 Z1536 32),Z2254,Z2818⟩,⟨⟨Z565,Z3830,Z565,Z565⟩,(R Z1768 u3 3),Z2360,(R u121 Z2940 121)⟩,⟨⟨(R u71 Z730 71),Z4068,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u70 Z1946 70),Z2442,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u57 Z1235 57),Z4159,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2117,(R u20 Z2666 20),Z3331⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3665,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1572,Z2270,Z2841⟩,⟨⟨Z609,Z3866,Z609,Z609⟩,Z1820,Z2380,(R u121 Z3040 121)⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z4087,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,(R u7 Z1978 7),Z2472,Z3210⟩,⟨(R u32 (R u20 Z1380 20) 32),Z2169,Z2703,Z3385⟩⟩,⟨⟨⟨Z478,Z3735,Z478,Z478⟩,(R u32 Z1599 32),Z2313,Z2875⟩,⟨⟨(R u6 Z653 6),Z3886,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1849,Z2398,Z3099⟩,⟨⟨(R u6 Z1065 6),Z4117,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z2023,(R u114 (R u82 Z2580 82) 114),Z3247⟩,⟨Z1433,Z2215,Z2753,Z3443⟩⟩,⟨⟨⟨(R (R Z526 u67 67) u73 73),Z3789,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,Z1704,Z2335,Z2908⟩,⟨⟨(R u7 Z695 7),(R (R Z4049 u26 26) u90 90),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1905,Z2421,(R u57 Z3124 57)⟩,⟨⟨(R u71 Z1144 71),Z4135,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z2061 u72 72),Z2626,Z3302⟩,⟨(R (R Z1480 u85 85) u89 89),Z2232,(R u114 Z2790 114),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3637,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u32 Z1540 32),Z2258,Z2823⟩,⟨⟨Z574,Z3835,Z574,Z574⟩,Z1778,Z2365,(R u121 Z2975 121)⟩,⟨⟨(R u32 Z745 32),Z4073,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u70 Z1951 70),Z2450,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z1339,Z4163,Z1339,Z1339⟩,(R Z2142 u58 58),(R u114 Z2676 114),Z3339⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3696,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1578,Z2275,Z2846⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3874,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1826,Z2384,(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨(R u20 Z907 20),Z4103,(R u20 Z907 20),(R u20 Z907 20)⟩,(R u71 Z1994 71),Z2480,(R (R Z3232 u59 59) u64 64)⟩,⟨(R u20 Z1384 20),(R Z2191 u59 59),Z2712,Z3412⟩⟩,⟨⟨⟨Z490,Z3756,Z490,Z490⟩,(R (R u32 Z1610 32) u64 64),Z2323,(R Z2884 u64 64)⟩,⟨⟨(R u70 Z668 70),Z4020,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1857,Z2406,Z3103⟩,⟨⟨(R u6 Z1077 6),Z4121,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z2034 u8 8),(R u114 (R u82 Z2586 82) 114),Z3259⟩,⟨Z1449,Z2220,Z2761,Z3470⟩⟩,⟨⟨⟨Z549,Z3803,Z549,Z549⟩,(R u114 Z1731 114),Z2340,(R u57 Z2923 57)⟩,⟨⟨(R u7 Z703 7),(R (R Z4054 u26 26) u90 90),(R u7 Z703 7),(R u7 Z703 7)⟩,(R u6 Z1915 6),Z2427,(R u121 Z3137 121)⟩,⟨⟨Z1163,Z4141,Z1163,Z1163⟩,(R u57 Z2070 57),(R (R Z2644 u83 83) u113 113),(R Z3313 u96 96)⟩,⟨(R u32 Z1485 32),Z2236,(R Z2803 u86 86),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u7 Z297 7),Z3651,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1545,Z2262,Z2833⟩,⟨⟨Z578,Z3854,Z578,Z578⟩,(R (R Z1795 u67 67) u97 97),Z2369,(R u121 Z3026 121)⟩,⟨⟨Z752,Z4078,Z752,Z752⟩,(R u7 Z1965 7),(R Z2461 u64 64),Z3200⟩,⟨⟨(R Z1347 u59 59),Z4167,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2157,(R u114 Z2684 114),Z3372⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),Z3712,(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,(R Z1583 u96 96),Z2283,Z2853⟩,⟨⟨(R u6 Z638 6),Z3878,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1832,Z2388,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R u20 (R Z975 u18 18) 20),Z4108,(R u20 (R Z975 u18 18) 20),(R u20 (R Z975 u18 18) 20)⟩,(R u71 Z2002 71),Z2485,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u20 Z1395 20),Z2197,Z2725,Z3425⟩⟩,⟨⟨⟨(R Z500 u3 3),Z3760,(R Z500 u3 3),(R Z500 u3 3)⟩,(R u1 Z1647 1),Z2327,Z2890⟩,⟨⟨(R u70 Z676 70),Z4024,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1869,Z2412,(R u57 Z3110 57)⟩,⟨⟨(R u7 Z1118 7),Z4126,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z2042,Z2606,Z3263⟩,⟨Z1453,Z2224,(R Z2776 u50 50),Z3510⟩⟩,⟨⟨⟨Z553,Z3817,Z553,Z553⟩,Z1746,Z2345,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z714 71),(R (R Z4059 u26 26) u90 90),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u6 Z1923 6),Z2432,(R u121 Z3144 121)⟩,⟨⟨(R u32 (R u20 Z1174 20) 32),Z4145,(R u32 (R u20 Z1174 20) 32),(R u32 (R u20 Z1174 20) 32)⟩,(R u57 Z2078 57),Z2652,Z3317⟩,⟨(R u32 Z1497 32),Z2240,Z2809,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u20 Z161 20),Z3617,(R u20 Z161 20),(R u20 Z161 20)⟩,(R (R (R Z1533 u86 86) u90 90) u96 96),Z2251,Z2814⟩,⟨⟨Z561,Z3827,Z561,Z561⟩,Z1754,Z2357,(R u121 Z2933 121)⟩,⟨⟨(R u71 Z726 71),Z4065,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u70 Z1940 70),Z2437,Z3158⟩,⟨⟨(R (R (R (R Z1215 u72 72) u84 84) u86 86) u96 96),Z4156,(R (R (R (R Z1215 u72 72) u84 84) u86 86) u96 96),(R (R (R (R Z1215 u72 72) u84 84) u86 86) u96 96)⟩,(R u121 Z2096 121),(R u20 Z2657 20),Z3323⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3658,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1552,Z2267,Z2838⟩,⟨⟨Z599,Z3862,Z599,Z599⟩,Z1804,Z2377,(R u121 Z3037 121)⟩,⟨⟨Z772,Z4084,Z772,Z772⟩,(R u7 Z1974 7),Z2468,Z3207⟩,⟨(R (R Z1372 u83 83) u89 89),Z2166,Z2700,Z3380⟩⟩,⟨⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z3722,(R (R (R Z472 u66 66) u73 73) u90 90),(R (R (R Z472 u66 66) u73 73) u90 90)⟩,(R u32 Z1593 32),Z2307,Z2858⟩,⟨⟨(R u6 Z648 6),Z3883,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1846,Z2394,Z3096⟩,⟨⟨(R (R Z1025 u5 5) u17 17),Z4113,(R (R Z1025 u5 5) u17 17),(R (R Z1025 u5 5) u17 17)⟩,Z2016,(R u57 Z2505 57),Z3244⟩,⟨Z1428,Z2209,(R (R Z2749 u85 85) u113 113),Z3437⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u73 73),Z3784,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,Z1693,Z2332,Z2903⟩,⟨⟨(R u7 Z688 7),Z4030,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1892,Z2418,(R u57 Z3118 57)⟩,⟨⟨(R u7 Z1127 7),Z4131,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z2054,(R Z2618 u59 59),Z3296⟩,⟨(R Z1477 u89 89),Z2229,(R u114 Z2784 114),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3632,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u32 Z1537 32),Z2255,Z2819⟩,⟨⟨Z567,Z3831,Z567,Z567⟩,(R Z1769 u3 3),Z2361,(R u121 (R (R Z2945 u89 89) u113 113) 121)⟩,⟨⟨(R u71 Z732 71),Z4069,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u70 Z1947 70),Z2444,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z1322,Z4160,Z1322,Z1322⟩,(R Z2138 u58 58),(R u20 Z2667 20),Z3333⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3670,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1573,Z2271,Z2843⟩,⟨⟨Z610,Z3867,Z610,Z610⟩,Z1823,Z2381,(R u121 Z3041 121)⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z4088,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,(R u71 Z1988 71),Z2473,Z3211⟩,⟨(R u32 Z1381 32),Z2170,Z2704,Z3386⟩⟩,⟨⟨⟨Z480,Z3737,Z480,Z480⟩,(R u32 Z1601 32),Z2315,(R Z2880 u64 64)⟩,⟨⟨(R u70 Z661 70),(R (R Z4016 u26 26) u90 90),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1850,Z2399,Z3100⟩,⟨⟨(R u6 Z1067 6),Z4118,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z2025,(R u114 (R u82 Z2582 82) 114),Z3254⟩,⟨Z1434,Z2217,Z2755,Z3445⟩⟩,⟨⟨⟨Z527,Z3791,Z527,Z527⟩,(R (R Z1716 u2 2) u50 50),Z2336,Z2909⟩,⟨⟨(R u7 Z697 7),(R (R Z4051 u26 26) u90 90),(R u7 Z697 7),(R u7 Z697 7)⟩,(R u6 Z1909 6),Z2422,Z3129⟩,⟨⟨(R u71 Z1146 71),Z4136,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z2063 u72 72),(R Z2641 u113 113),Z3304⟩,⟨Z1481,Z2233,(R u114 Z2791 114),Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72) u86 86),Z3641,(R (R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72) u86 86),(R (R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72) u86 86)⟩,(R u32 Z1541 32),Z2259,Z2824⟩,⟨⟨Z575,Z3837,Z575,Z575⟩,Z1780,Z2366,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z746,Z4074,Z746,Z746⟩,Z1952,(R Z2456 u64 64),Z3197⟩,⟨⟨(R Z1344 u59 59),Z4164,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R Z2143 u58 58),Z2678,Z3341⟩⟩,⟨⟨⟨Z421,Z3707,Z421,Z421⟩,Z1579,Z2276,Z2847⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3875,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1827,Z2385,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z916,Z4104,Z916,Z916⟩,(R u71 Z1997 71),Z2482,(R (R Z3233 u59 59) u64 64)⟩,⟨(R u32 (R u20 Z1392 20) 32),(R Z2193 u59 59),Z2713,Z3415⟩⟩,⟨⟨⟨Z493,Z3757,Z493,Z493⟩,(R (R u32 Z1612 32) u64 64),Z2324,(R Z2885 u64 64)⟩,⟨⟨(R u70 Z670 70),Z4021,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1860,Z2409,Z3104⟩,⟨⟨Z1110,Z4122,Z1110,Z1110⟩,(R Z2035 u8 8),(R u114 (R Z2588 u113 113) 114),Z3260⟩,⟨Z1450,Z2221,Z2762,Z3472⟩⟩,⟨⟨⟨Z550,Z3805,Z550,Z550⟩,(R u114 Z1733 114),Z2341,(R u57 Z2924 57)⟩,⟨⟨(R u7 Z704 7),(R (R Z4055 u26 26) u90 90),(R u7 Z704 7),(R u7 Z704 7)⟩,(R u6 Z1918 6),Z2429,(R u121 Z3138 121)⟩,⟨⟨(R u32 (R u20 Z1168 20) 32),Z4142,(R u32 (R u20 Z1168 20) 32),(R u32 (R u20 Z1168 20) 32)⟩,(R u57 Z2072 57),(R Z2645 u83 83),(R Z3314 u96 96)⟩,⟨Z1490,Z2237,Z2806,Z3589⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3652,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1546,Z2263,Z2834⟩,⟨⟨Z579,Z3858,Z579,Z579⟩,(R (R Z1798 u67 67) u97 97),Z2371,(R u121 Z3027 121)⟩,⟨⟨(R u32 Z755 32),Z4079,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u7 Z1967 7),Z2463,Z3202⟩,⟨Z1354,Z2158,(R u114 Z2685 114),Z3373⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u26 26),Z3716,(R (R Z446 u2 2) u26 26),(R (R Z446 u2 2) u26 26)⟩,(R Z1584 u96 96),Z2297,Z2854⟩,⟨⟨(R u6 Z641 6),Z3879,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1833,Z2389,Z3084⟩,⟨⟨(R u20 Z976 20),Z4109,(R u20 Z976 20),(R u20 Z976 20)⟩,(R u71 Z2003 71),Z2486,(R Z3237 u59 59)⟩,⟨Z1411,Z2198,Z2726,Z3427⟩⟩,⟨⟨⟨Z506,Z3761,Z506,Z506⟩,(R u1 Z1650 1),Z2328,Z2891⟩,⟨⟨(R u70 Z677 70),Z4026,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1874 u5 5),Z2413,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z1120 7),Z4127,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z2045,Z2610,Z3291⟩,⟨Z1454,Z2225,(R Z2778 u50 50),Z3512⟩⟩,⟨⟨⟨Z555,Z3823,Z555,Z555⟩,Z1748,Z2346,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z717 71),(R (R Z4060 u26 26) u90 90),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u6 Z1924 6),Z2433,(R u121 Z3148 121)⟩,⟨⟨(R u20 Z1176 20),Z4146,(R u20 Z1176 20),(R u20 Z1176 20)⟩,(R u57 Z2080 57),Z2653,Z3318⟩,⟨(R Z1506 u26 26),Z2241,Z2810,Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314781 ok2314781)
