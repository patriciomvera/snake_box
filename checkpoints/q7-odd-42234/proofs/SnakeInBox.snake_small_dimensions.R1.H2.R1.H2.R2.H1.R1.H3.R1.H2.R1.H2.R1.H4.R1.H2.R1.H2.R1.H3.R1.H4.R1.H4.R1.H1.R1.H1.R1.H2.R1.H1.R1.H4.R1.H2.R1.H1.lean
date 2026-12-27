import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2473862 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1135045110511911098) (lf 286725) (lf 286725)) (node (lf 56628540203047) (lf 16107044869) (lf 56628540203047) (lf 56628540203047)) (lf 35738356211743) (lf 52232909840411)) (node (node (lf 927837191354318982) (lf 3350935) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4094009387) (lf 16107315312) (lf 4094009387) (lf 4094009387)) (lf 1459208065340948484) (lf 1859779)) (node (node (lf 48929945346057) (lf 3522871) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466531) (lf 136352327729216) (lf 1466531) (lf 1466531)) (lf 58829979639883) (lf 16712016073)) (node (node (lf 4228112411) (lf 3309933) (lf 4228112411) (lf 4228112411)) (lf 16711622809) (lf 62127843434569) (lf 69826438324271))) (node (node (node (lf 565253) (lf 141304224522429) (lf 565253) (lf 565253)) (node (lf 8486322024707295297670) (lf 12214919222) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691372703) (lf 1810525)) (node (node (lf 10403094675) (lf 3293455) (lf 10403094675) (lf 10403094675)) (node (lf 15906218149) (lf 128653061865496) (lf 15906218149) (lf 15906218149)) (lf 56630151028807) (lf 15906414757)) (node (node (lf 7969822190145161576584) (lf 3195205) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103366442500244) (lf 131955757547606) (lf 103366442500244) (lf 103366442500244)) (lf 1053962173398221003) (lf 138004616011979)) (node (node (lf 1318945) (lf 3408249) (lf 1318945) (lf 1318945)) (lf 103916399648939) (lf 14564237461) (lf 62129856913489))) (node (node (node (lf 110512261243017) (lf 70927023841377) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222821) (lf 15704580202) (lf 101716705222821) (lf 101716705222821)) (lf 96718788228421268019740704) (lf 53332690034767)) (node (node (lf 10537345173) (lf 3277083) (lf 10537345173) (lf 10537345173)) (node (lf 12819243183) (lf 138549740404776) (lf 12819243183) (lf 12819243183)) (lf 127008023109831) (lf 131407277777095)) (node (node (lf 120409073901723) (lf 3490127) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015642742935) (lf 1032288) (lf 105015642742935) (lf 105015642742935)) (lf 14027432133) (lf 68727060930637)) (node (node (lf 1335331) (lf 3473791) (lf 1335331) (lf 1335331)) (lf 35738222026797) (lf 122610110881943) (lf 9445818464107210014928))) (node (node (node (lf 1679517) (lf 70926620958785) (lf 1679517) (lf 1679517)) (node (lf 58827831861283) (lf 12483436602) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595545760) (lf 1004422578034032798)) (node (node (lf 118207768879251) (lf 3424553) (lf 118207768879251) (lf 118207768879251)) (node (lf 62126769446953) (lf 117660227125306) (lf 62126769446953) (lf 62126769446953)) (lf 128106595147973) (lf 66528037642313)) (node (node (lf 10537361557) (lf 3408225) (lf 10537361557) (lf 10537361557)) (lf 66524279021593) (lf 7449731143) (lf 16175177901)) (node (node (lf 11342749859) (lf 12482723845) (lf 11342749859) (lf 11342749859)) (lf 139100906021037) (lf 66526963769369) (lf 13872528070709319761976)))) (node (node (node (node (lf 1597573) (lf 8389500989) (lf 1597573) (lf 1597573)) (node (lf 127004935774371) (lf 16912449541) (lf 127004935774371) (lf 127004935774371)) (lf 34638576148527) (lf 122610379350219)) (node (node (lf 401425) (lf 3547567) (lf 401425) (lf 401425)) (node (lf 7315267629) (lf 16912621692) (lf 7315267629) (lf 7315267629)) (lf 13758931139) (lf 15504007331)) (node (node (lf 84628054252200188107210772) (lf 3277117) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12282388627) (lf 119860189937736) (lf 12282388627) (lf 12282388627)) (lf 113813212455107) (lf 136905372803241)) (node (node (lf 86441664369572614550798358) (lf 3375473) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136901614182553) (lf 62128917192781) (lf 132507192090855))) (node (node (node (lf 1613957) (lf 1153060609606779068) (lf 1613957) (lf 1613957)) (node (lf 57727649128487) (lf 12886007872) (lf 57727649128487) (lf 57727649128487)) (lf 864796144299327646) (lf 68725987057741)) (node (node (lf 12013756563) (lf 3195157) (lf 12013756563) (lf 12013756563)) (node (lf 3288719403) (lf 10201579544) (lf 3288719403) (lf 3288719403)) (lf 56630687948871) (lf 129757540286628)) (node (node (lf 50031738724379) (lf 3227975) (lf 50031738724379) (lf 50031738724379)) (node (lf 1499191) (lf 14630518874) (lf 1499191) (lf 1499191)) (lf 5167996997) (lf 129207851638955)) (node (node (lf 35736342732825) (lf 3506553) (lf 35736342732825) (lf 35736342732825)) (lf 105015911276699) (lf 14497120404) (lf 111225344864161882050265136))) (node (node (node (lf 237585) (lf 70927023808577) (lf 237585) (lf 237585)) (node (lf 6789194545579406164104) (lf 16644104312) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691389105) (lf 53332690001951)) (node (node (lf 17044108140563) (lf 3211553) (lf 17044108140563) (lf 17044108140563)) (node (lf 16040452267) (lf 109963377180726) (lf 16040452267) (lf 16040452267)) (lf 8486466157489772093574) (lf 1071984270166999238)) (node (node (lf 981886983952629915) (lf 3408215) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 855785096552431766) (lf 138553901154406) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906480325) (lf 13429788193594314162220)) (node (node (lf 1306066984232058915) (lf 1105925) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 68723570860061) (lf 122060287959190) (lf 9445818464106941382832))) (node (node (node (lf 385041) (lf 141304224686273) (lf 385041) (lf 385041)) (node (lf 129204227498147) (lf 13422960712) (lf 129204227498147) (lf 129204227498147)) (lf 1597507) (lf 1004422578034032798)) (node (node (lf 100615985488019) (lf 3195179) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030849709) (lf 128655343566906) (lf 132503030849709) (lf 132503030849709)) (lf 119311039013061) (lf 16175145191)) (node (node (lf 12684894365) (lf 3514795) (lf 12684894365) (lf 12684894365)) (lf 16711622839) (lf 14027448519) (lf 16980484269)) (node (node (lf 11611218085) (lf 13422362629) (lf 11611218085) (lf 11611218085)) (lf 16980123837) (lf 14564384921) (lf 136904835801273)))) (node (node (node (node (lf 1335443) (lf 141304224768237) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 1187847) (lf 100617059360931) (lf 100617059360931)) (lf 69823216705567) (lf 122610245001371)) (node (node (lf 1450129) (lf 3244301) (lf 1450129) (lf 1450129)) (node (lf 11879686315) (lf 100065759117336) (lf 11879686315) (lf 11879686315)) (lf 13758963909) (lf 15638225093)) (node (node (lf 101715094462613) (lf 3408193) (lf 101715094462613) (lf 101715094462613)) (node (lf 12416606357) (lf 131954818023496) (lf 12416606357) (lf 12416606357)) (lf 129206375243971) (lf 61030211084363)) (node (node (lf 14966595743) (lf 3482023) (lf 14966595743) (lf 14966595743)) (lf 34638576050203) (lf 101553901350691461298487312) (lf 132507192058031))) (node (node (node (lf 319495) (lf 1720445434923434046) (lf 319495) (lf 319495)) (node (lf 89462576903014139050622984) (lf 14362402902) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1581121) (lf 14832853149)) (node (node (lf 1243008891726479364) (lf 3277079) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 3154468903) (lf 109962437656616) (lf 3154468903) (lf 3154468903)) (lf 118210990497987) (lf 61029942616103)) (node (node (lf 87421711769747) (lf 3424585) (lf 87421711769747) (lf 87421711769747)) (node (lf 1396149973103861782) (lf 136354072559706) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 7315529805) (lf 9224444023324234301610)) (node (node (lf 87045020344130017658339344) (lf 3375485) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 102816351084699) (lf 52232775721031) (lf 141303419363565))) (node (node (node (lf 368669) (lf 70926889590897) (lf 368669) (lf 368669)) (node (lf 8560118009301034123400) (lf 1106046) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197744801) (lf 69825364451415)) (node (node (lf 47830836387863) (lf 3522851) (lf 47830836387863) (lf 47830836387863)) (node (lf 8781505959783715651750) (lf 126456051843126) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 57729796874311) (lf 1071983720075411622)) (node (node (lf 2214830107) (lf 3539287) (lf 2214830107) (lf 2214830107)) (node (lf 35737953558553) (lf 138554169589866) (lf 35737953558553) (lf 35737953558553)) (lf 5436465227) (lf 132507057873069)) (node (node (lf 11476983971) (lf 1089553) (lf 11476983971) (lf 11476983971)) (lf 11658900734477227884572) (lf 53332287348809) (lf 1859763))) (node (node (node (lf 1433745) (lf 141304157569216) (lf 1433745) (lf 1433745)) (node (lf 129205167022243) (lf 14630920282) (lf 129205167022243) (lf 129205167022243)) (lf 1450199766641705027) (lf 106390194929471084095537232)) (node (node (lf 6715326495144419672198) (lf 3522863) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132503030833321) (lf 12483280954) (lf 132503030833321) (lf 132503030833321)) (lf 7969930299079227113608) (lf 136905372803303)) (node (node (lf 14832607389) (lf 3424615) (lf 14832607389) (lf 14832607389)) (lf 101717107875993) (lf 14966972619) (lf 69826572574827)) (node (node (lf 1368103) (lf 14630469637) (lf 1368103) (lf 1368103)) (lf 16980091037) (lf 16711885001) (lf 136904768684216)))) (node (node (node (node (lf 1089541) (lf 139105067180221) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 10201653272) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691405495) (lf 999920078253801626)) (node (node (lf 1812111379) (lf 3162383) (lf 1812111379) (lf 1812111379)) (node (lf 11879686309) (lf 117657945423896) (lf 11879686309) (lf 11879686309)) (lf 43435608825923) (lf 15235326117)) (node (node (lf 6789122479188201341064) (lf 3522881) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12685090965) (lf 119861129461846) (lf 12685090965) (lf 12685090965)) (lf 129207314800843) (lf 1630363545496281130)) (node (node (lf 12819095703) (lf 3309941) (lf 12819095703) (lf 12819095703)) (lf 1414164371814563866) (lf 1080978823360086160) (lf 1080995317913600174))) (node (node (node (lf 1368199) (lf 1720444884026638398) (lf 1368199) (lf 1368199)) (node (lf 89464347826477860678582280) (lf 1106016) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 35737953509409) (lf 16980353181)) (node (node (lf 10537312403) (lf 3490073) (lf 10537312403) (lf 10537312403)) (node (lf 7449600047) (lf 126455112319016) (lf 7449600047) (lf 7449600047)) (lf 127008023060679) (lf 1612345848116068390)) (node (node (lf 120407060603027) (lf 3162443) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091751) (lf 15704342624) (lf 105015777091751) (lf 105015777091751)) (lf 14027432139) (lf 68727060930667)) (node (node (lf 725166411895472272) (lf 3359103) (lf 725166411895472272) (lf 725166411895472272)) (lf 9224227824150619963546) (lf 1540279456911376406) (lf 132507057856689))) (node (node (node (lf 1679505) (lf 70926889525313) (lf 1679505) (lf 1679505)) (node (lf 32438613270563) (lf 11275477032) (lf 32438613270563) (lf 32438613270563)) (lf 141300197728417) (lf 69825364418591)) (node (node (lf 47832447049751) (lf 3227943) (lf 47832447049751) (lf 47832447049751)) (node (lf 62126769446959) (lf 138550679928886) (lf 62126769446959) (lf 62126769446959)) (lf 99135754527523827993837576) (lf 62129454243881)) (node (node (lf 4093911069) (lf 3490139) (lf 4093911069) (lf 4093911069)) (node (lf 66524279136281) (lf 16107159664) (lf 66524279136281) (lf 66524279136281)) (lf 5302214727) (lf 139104127639757)) (node (node (lf 1351717) (lf 11274616837) (lf 1351717) (lf 1351717)) (lf 139101174472891) (lf 48934106505241) (lf 2039929))) (node (node (node (lf 1695879) (lf 3195139) (lf 1695879) (lf 1695879)) (node (lf 1053944579064422562) (lf 15436226662) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 13624729795) (lf 106390194929471083827036192)) (node (node (lf 7896026205551422750854) (lf 3408183) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8855234388183685070992) (lf 12885688384) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8560262142083443753096) (lf 128108608430249)) (node (node (lf 2214846487) (lf 3359083) (lf 2214846487) (lf 2214846487)) (lf 12953526425) (lf 16040845519) (lf 69826572574767)) (node (node (lf 30239724216359) (lf 15435874309) (lf 30239724216359) (lf 30239724216359)) (lf 35738356244527) (lf 1117012018962432152) (lf 16980598971))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 2072701) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88859811084653856798556166) (lf 16107217008) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823350956087) (lf 1558297154291458122)) (node (node (lf 1187857) (lf 3449251) (lf 1187857) (lf 1187857)) (node (lf 7315234859) (lf 16643981329) (lf 7315234859) (lf 7315234859)) (lf 112713432342723) (lf 1859747)) (node (node (lf 48932092846103) (lf 3391803) (lf 48932092846103) (lf 48932092846103)) (node (lf 1466515) (lf 138551351017536) (lf 1466515) (lf 1466515)) (lf 58829979607107) (lf 16712016041)) (node (node (lf 4228112407) (lf 3342701) (lf 4228112407) (lf 4228112407)) (lf 106115288604825) (lf 62128917192783) (lf 69826438291535))) (node (node (node (lf 1122437) (lf 139104127525053) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 12482723847) (lf 1384489) (lf 1384489)) (lf 105015911309487) (lf 53332555817037)) (node (node (lf 12013707411) (lf 3326223) (lf 12013707411) (lf 12013707411)) (node (lf 15906349229) (lf 131951596797976) (lf 15906349229) (lf 15906349229)) (lf 56630687899719) (lf 129757943185604)) (node (node (lf 7969822190145161560200) (lf 3227973) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101167016476820) (lf 136353804124246) (lf 101167016476820) (lf 101167016476820)) (lf 1053962173263995074) (lf 138004616011947)) (node (node (lf 35736342749209) (lf 3424633) (lf 35736342749209) (lf 35736342749209)) (lf 103916399648923) (lf 14832672917) (lf 62129856716849))) (node (node (node (lf 6198790635083801870468) (lf 70927023841345) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289445) (lf 16107044871) (lf 128104984289445) (lf 128104984289445)) (lf 96718788228420168508112928) (lf 69825498701915)) (node (node (lf 1253525) (lf 3359007) (lf 1253525) (lf 1253525)) (node (lf 16040468655) (lf 11275321384) (lf 16040468655) (lf 16040468655)) (lf 7896134315035445444742) (lf 131407277777063)) (node (node (lf 120409073868947) (lf 3178833) (lf 120409073868947) (lf 120409073868947)) (node (lf 855785096552530086) (lf 128658296356966) (lf 855785096552530086) (lf 855785096552530086)) (lf 14832771277) (lf 68727060930605)) (node (node (lf 2617548835) (lf 3506559) (lf 2617548835) (lf 2617548835)) (lf 35738222026781) (lf 119311441649815) (lf 9445818464107210014896))) (node (node (node (lf 1679533) (lf 70926084087873) (lf 1679533) (lf 1679533)) (node (lf 10994520702001000833058) (lf 12885426193) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595480224) (lf 122610177982622)) (node (node (lf 100615985504407) (lf 3457321) (lf 100615985504407) (lf 100615985504407)) (node (lf 91880723694654925561987088) (lf 119859250413626) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 119311039013063) (lf 66528037642281)) (node (node (lf 12684861595) (lf 3440993) (lf 12684861595) (lf 12684861595)) (lf 12953526455) (lf 7449862223) (lf 139104396091597)) (node (node (lf 11611185315) (lf 12483338298) (lf 11611185315) (lf 11611185315)) (lf 139100906021021) (lf 66526426767385) (lf 141303956185305)))) (node (node (node (node (lf 1204359) (lf 8389369917) (lf 1204359) (lf 1204359)) (node (lf 100617059377319) (lf 16912523388) (lf 100617059377319) (lf 100617059377319)) (lf 34638576148511) (lf 138003676373211)) (node (node (lf 663569) (lf 3383707) (lf 663569) (lf 663569)) (node (lf 4094009381) (lf 1032209) (lf 4094009381) (lf 4094009381)) (lf 13758931139) (lf 15772442819)) (node (node (lf 84628054252196339615170568) (lf 3277119) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12550824099) (lf 13422559304) (lf 12550824099) (lf 12550824099)) (lf 120410416455883) (lf 136904835670185)) (node (node (lf 10805829787) (lf 3408241) (lf 10805829787) (lf 10805829787)) (lf 9150449853405433495704) (lf 62128917192777) (lf 132507192090831))) (node (node (node (lf 1105927) (lf 1139548160517701820) (lf 1105927) (lf 1105927)) (node (lf 31338833174537) (lf 13422362631) (lf 31338833174537) (lf 31338833174537)) (lf 864796144299262110) (lf 68725987057693)) (node (node (lf 801725406134829203) (lf 3227925) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3288719399) (lf 100066832859176) (lf 3288719399) (lf 3288719399)) (lf 98531217785703672605851654) (lf 129757942939812)) (node (node (lf 50031738740763) (lf 3342663) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339772698647) (lf 126458467762266) (lf 31339772698647) (lf 31339772698647)) (lf 7315497035) (lf 9224444023324234498250)) (node (node (lf 53328528777241) (lf 3539321) (lf 53328528777241) (lf 53328528777241)) (lf 105015911211163) (lf 14765555860) (lf 111225898279995991998988336))) (node (node (node (lf 368657) (lf 70927023743073) (lf 368657) (lf 368657)) (node (lf 8560118009301034123428) (lf 16912449543) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691389089) (lf 69825498701903)) (node (node (lf 30238247673875) (lf 3277089) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819226791) (lf 117659958689846) (lf 12819226791) (lf 12819226791)) (lf 8486466157489704943750) (lf 1071984270166999206)) (node (node (lf 981886983818403986) (lf 3424599) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 855784546461073558) (lf 15436071014) (lf 855784546461073558) (lf 855784546461073558)) (lf 15906611405) (lf 16175177963)) (node (node (lf 11208532131) (lf 1089543) (lf 11208532131) (lf 11208532131)) (lf 68723839311917) (lf 118761685827734) (lf 9445818463007429755056))) (node (node (node (lf 647185) (lf 141303956250817) (lf 647185) (lf 647185)) (node (lf 129205167038635) (lf 14362001425) (lf 129205167038635) (lf 129205167038635)) (lf 4765294659) (lf 53332690051105)) (node (node (lf 118208171532435) (lf 3309867) (lf 118208171532435) (lf 118208171532435)) (node (lf 106114751783081) (lf 131953878499386) (lf 106114751783081) (lf 106114751783081)) (lf 128107132035269) (lf 16712016103)) (node (node (lf 14832378013) (lf 3539297) (lf 14832378013) (lf 14832378013)) (lf 106115288719529) (lf 14966989007) (lf 9298240007368015970476)) (node (node (lf 11611218085) (lf 13422862408) (lf 11611218085) (lf 11611218085)) (lf 139101174472877) (lf 136903762043081) (lf 140754200363224)))) (node (node (node (node (lf 1597587) (lf 141304224768221) (lf 1597587) (lf 1597587)) (node (lf 127005338427555) (lf 1105937) (lf 127005338427555) (lf 127005338427555)) (lf 69823216672815) (lf 138003676356763)) (node (node (lf 1712273) (lf 3260685) (lf 1712273) (lf 1712273)) (node (lf 11611234469) (lf 102264782405656) (lf 11611234469) (lf 11611234469)) (lf 1646789) (lf 15638225061)) (node (node (lf 119309428007063) (lf 3440961) (lf 119309428007063) (lf 119309428007063)) (node (lf 12685041813) (lf 136352864600136) (lf 12685041813) (lf 12685041813)) (lf 129207314784459) (lf 59930564976683)) (node (node (lf 10671579287) (lf 3506545) (lf 10671579287) (lf 10671579287)) (lf 1414164371881812010) (lf 132505178579145) (lf 131407411994831))) (node (node (node (lf 581639) (lf 1720445434923302974) (lf 581639) (lf 581639)) (node (lf 89464347826477860678582308) (lf 14630469639) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356228129) (lf 139103053766861)) (node (node (lf 86321931657363) (lf 3375385) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243499) (lf 117659019165736) (lf 4228243499) (lf 4228243499)) (lf 127007083520195) (lf 61029808136231)) (node (node (lf 102815008792731) (lf 3457353) (lf 102815008792731) (lf 102815008792731)) (node (lf 1396146674501730326) (lf 138553095848026) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 6241755205) (lf 9224435015574619766954)) (node (node (lf 87046200935750735069642768) (lf 3391869) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 7010609527555859234970) (lf 52232641372183) (lf 141303419363561))) (node (node (node (lf 9887797121271134814212) (lf 70926889590881) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8560118009301034107016) (lf 10200743953) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115557171377) (lf 69825364451407)) (node (node (lf 47832447000599) (lf 3178789) (lf 47832447000599) (lf 47832447000599)) (node (lf 1450033) (lf 128655075131446) (lf 1450033) (lf 1450033)) (lf 44535120453641) (lf 1908841)) (node (node (lf 1946378261) (lf 3359067) (lf 1946378261) (lf 1946378261)) (node (lf 66524816023607) (lf 15704506474) (lf 66524816023607) (lf 66524816023607)) (lf 5436465223) (lf 16980484331)) (node (node (lf 15235080355) (lf 1187973) (lf 15235080355) (lf 15235080355)) (lf 12953559227) (lf 66526963769431) (lf 16779067570))) (node (node (node (lf 1695889) (lf 141303889133760) (lf 1695889) (lf 1695889)) (node (lf 837765199746654370) (lf 786449) (lf 837765199746654370) (lf 837765199746654370)) (lf 13356277955) (lf 106389051217826615441096736)) (node (node (lf 7895918115861830975622) (lf 3178801) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607917) (lf 109964048269376) (lf 132504104607917) (lf 132504104607917)) (lf 8560226109437932765320) (lf 132506789404841)) (node (node (lf 8117414157133615939732) (lf 3457383) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614297257) (lf 16040714443) (lf 62129856929839)) (node (node (lf 25841275035683) (lf 14630821978) (lf 25841275035683) (lf 25841275035683)) (lf 9298023808194401632412) (lf 14564270233) (lf 1153058409375531192)))) (node (node (node (node (lf 73733) (lf 139105067049149) (lf 73733) (lf 73733)) (node (lf 8486285992611741450374) (lf 11274616839) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691405487) (lf 1126021967399051418)) (node (node (lf 1812127763) (lf 3211535) (lf 1812127763) (lf 1812127763)) (node (lf 12685025453) (lf 119856968712216) (lf 12685025453) (lf 12685025453)) (lf 47833655337027) (lf 15906709701)) (node (node (lf 7969714099905612644488) (lf 3547567) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12416491669) (lf 14362083414) (lf 12416491669) (lf 12416491669)) (lf 129207314768067) (lf 1630363545428901930)) (node (node (lf 14966579351) (lf 3342709) (lf 14966579351) (lf 14966579351)) (lf 105016045559979) (lf 1080978823225868432) (lf 1080995317645164718))) (node (node (node (lf 1630343) (lf 2105473) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678565896) (lf 15435874311) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 96718788228421268288241712) (lf 1135028616763637916)) (node (node (lf 10537312403) (lf 3522841) (lf 10537312403) (lf 10537312403)) (node (lf 91277957943850287122169894) (lf 128654135607336) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 118211393151171) (lf 13208364209916567142438)) (node (node (lf 120409073885339) (lf 3195211) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015777091735) (lf 16107044960) (lf 105015777091735) (lf 105015777091735)) (lf 13758980293) (lf 62129722712141)) (node (node (lf 864779649745649808) (lf 3383707) (lf 864779649745649808) (lf 864779649745649808)) (lf 9224218816401005428890) (lf 12617996333166656798742) (lf 141303419347121))) (node (node (node (lf 1417349) (lf 70926889394241) (lf 1417349) (lf 1417349)) (node (lf 58826892337187) (lf 12214255633) (lf 58826892337187) (lf 58826892337187)) (lf 106115288670369) (lf 122610245099727)) (node (node (lf 84022336846697872777953286) (lf 3309863) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737416605737) (lf 12214845494) (lf 35737416605737) (lf 35737416605737)) (lf 99135754527527676485877768) (lf 66527500755017)) (node (node (lf 6241394717) (lf 3539291) (lf 6241394717) (lf 6241394717)) (node (lf 35737953443865) (lf 138555109113976) (lf 35737953443865) (lf 35737953443865)) (lf 6375989323) (lf 139104127639725)) (node (node (lf 24741763391523) (lf 11275378728) (lf 24741763391523) (lf 24741763391523)) (lf 12685107373) (lf 66526426882073) (lf 8658034793))) (node (node (node (lf 1433759) (lf 3219847) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 15704342545) (lf 1417261) (lf 1417261)) (lf 15235342531) (lf 106390194929469984315408416)) (node (node (lf 1253401) (lf 3424567) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497320592) (lf 126456722931776) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1663051) (lf 16712081641)) (node (node (lf 4228128799) (lf 3391851) (lf 4228128799) (lf 4228128799)) (lf 16711688377) (lf 8781650092566125297862) (lf 69826438324327)) (node (node (lf 56628003282983) (lf 15436128358) (lf 56628003282983) (lf 56628003282983)) (lf 35738356244511) (lf 1794139) (lf 16846250203))))) (node (node (node (node (node (lf 1204357) (lf 8658067517) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 16643981317) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823350956079) (lf 1558297154291458074)) (node (node (lf 139273) (lf 3482023) (lf 139273) (lf 139273)) (node (lf 3288703013) (lf 16644186232) (lf 3288703013) (lf 3288703013)) (lf 13490495683) (lf 15772475619)) (node (node (lf 84626873552489231146975240) (lf 3440955) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12550856883) (lf 12885934144) (lf 12550856883) (lf 12550856883)) (lf 12175256455500821782594) (lf 15638012073)) (node (node (lf 6375596055) (lf 3285391) (lf 6375596055) (lf 6375596055)) (lf 136902151184553) (lf 53331750395977) (lf 69826438291503))) (node (node (node (lf 1220741) (lf 1153060609606910172) (lf 1220741) (lf 1220741)) (node (lf 31339370061863) (lf 12483354682) (lf 31339370061863) (lf 31339370061863)) (lf 105015911309471) (lf 68725987057755)) (node (node (lf 10403111059) (lf 3424531) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488486564) (lf 136349643374616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630151012419) (lf 129757943185572)) (node (node (lf 1269787) (lf 3342661) (lf 1269787) (lf 1269787)) (node (lf 103366039732372) (lf 138552827412566) (lf 103366039732372) (lf 103366039732372)) (lf 1679437) (lf 130307900137643)) (node (node (lf 53328528793625) (lf 3449251) (lf 53328528793625) (lf 53328528793625)) (lf 103916399583387) (lf 14765719748) (lf 111225898279995991999184976))) (node (node (node (lf 7379382255801213173892) (lf 70927023808625) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447385737) (lf 16107233392) (lf 128104447385737) (lf 128104447385737)) (lf 106115691421881) (lf 53332690034719)) (node (node (lf 1286293) (lf 3440927) (lf 1286293) (lf 1286293)) (node (lf 11745452199) (lf 102266795671606) (lf 11745452199) (lf 11745452199)) (lf 8486430125394151096454) (lf 128108608413863)) (node (node (lf 837756402579759250) (lf 3342673) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 855785096552530070) (lf 131956831289446) (lf 855785096552530070) (lf 855785096552530070)) (lf 15906513101) (lf 13429734148749316948012)) (node (node (lf 2885984291) (lf 3539327) (lf 2885984291) (lf 2885984291)) (lf 68723839311931) (lf 122609976533143) (lf 8892402629997261095088))) (node (node (node (lf 918828892453732484) (lf 141304224751857) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10994736874783114616866) (lf 12886089792) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933327044768) (lf 122610177917086)) (node (node (lf 118208171548823) (lf 3506473) (lf 118208171548823) (lf 118208171548823)) (node (lf 91882494582086001678942224) (lf 12483035194) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128107132035271) (lf 62129453998121)) (node (node (lf 14832345243) (lf 3473761) (lf 14832345243) (lf 14832345243)) (lf 12416639145) (lf 100949364644900102929465414) (lf 139104396091565)) (node (node (lf 11611185315) (lf 12885426181) (lf 11611185315) (lf 11611185315)) (lf 12953559213) (lf 14564384969) (lf 141303956185273)))) (node (node (node (node (lf 1335431) (lf 68726792364093) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 1032197) (lf 127005338443943) (lf 127005338443943)) (lf 69823216705591) (lf 122610379350171)) (node (node (lf 1187977) (lf 3178765) (lf 1187977) (lf 1187977)) (node (lf 7315365933) (lf 1187966) (lf 7315365933) (lf 7315365933)) (lf 1614019) (lf 15772442787)) (node (node (lf 84628054252200188107210760) (lf 3350935) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12550824083) (lf 126457259802696) (lf 12550824083) (lf 12550824083)) (lf 129206509478091) (lf 9150666052579047833768)) (node (node (lf 10805829783) (lf 3441009) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 101553310987325458780586000) (lf 132507192090799))) (node (node (node (lf 73735) (lf 1153060608667254972) (lf 73735) (lf 73735)) (node (lf 57728185999399) (lf 13422878792) (lf 57728185999399) (lf 57728185999399)) (lf 864796144030826654) (lf 14832853197)) (node (node (lf 1220629) (lf 3277077) (lf 1220629) (lf 1220629)) (node (lf 4228259887) (lf 102265856147496) (lf 4228259887) (lf 4228259887)) (lf 98531217821735768159698950) (lf 1892455)) (node (node (lf 50031738707987) (lf 3375433) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638307581975) (lf 128657491050586) (lf 34638307581975) (lf 34638307581975)) (lf 5436448837) (lf 9224444023324234498218)) (node (node (lf 53330676293661) (lf 3187075) (lf 53330676293661) (lf 53330676293661)) (lf 138001528610987) (lf 120960776175764) (lf 111225898279995991730552880))) (node (node (node (lf 630801) (lf 70927023743041) (lf 630801) (lf 630801)) (node (lf 8560081976655523119240) (lf 16912539772) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197744825) (lf 69825498701855)) (node (node (lf 47830433718291) (lf 3359011) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452263) (lf 119858981978166) (lf 16040452263) (lf 16040452263)) (lf 1646665) (lf 1044962122311188646)) (node (node (lf 981886983952621714) (lf 3473751) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515577) (lf 131957099724906) (lf 1515577) (lf 1515577)) (lf 8707854109071898132676) (lf 139104396091627)) (node (node (lf 11476967587) (lf 139269) (lf 11476967587) (lf 11476967587)) (lf 68723839311901) (lf 122060220711062) (lf 2056419))) (node (node (node (lf 9961593105864873607174) (lf 141304157634800) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361715875) (lf 14362484822) (lf 129204361715875) (lf 129204361715875)) (lf 5033730115) (lf 53332689952801)) (node (node (lf 118209782145171) (lf 3326251) (lf 118209782145171) (lf 118209782145171)) (node (lf 132504104607919) (lf 136351925076026) (lf 132504104607919) (lf 132504104607919)) (lf 128107668971721) (lf 15638257865)) (node (node (lf 12684861589) (lf 3359079) (lf 12684861589) (lf 12684861589)) (lf 106115288719513) (lf 16040730831) (lf 1957999)) (node (node (lf 1384613) (lf 14362001413) (lf 1384613) (lf 1384613)) (lf 139101174472861) (lf 119311441666201) (lf 140754200363192)))) (node (node (node (node (lf 1597603) (lf 141304224768189) (lf 1597603) (lf 1597603)) (node (lf 127005875298467) (lf 1187975) (lf 127005875298467) (lf 127005875298467)) (lf 69823216672799) (lf 138003407790235)) (node (node (lf 1204243) (lf 3293453) (lf 1204243) (lf 1204243)) (node (lf 12684992683) (lf 105563317338136) (lf 12684992683) (lf 12684992683)) (lf 1679557) (lf 15906660549)) (node (node (lf 88520954912905) (lf 3473729) (lf 88520954912905) (lf 88520954912905)) (node (lf 12013838485) (lf 138551887888456) (lf 12013838485) (lf 12013838485)) (lf 120410416439491) (lf 61030076604459)) (node (node (lf 12819095707) (lf 3539313) (lf 12819095707) (lf 12819095707)) (lf 1414164371881811994) (lf 941365585509941392) (lf 131407411994799))) (node (node (node (lf 1122439) (lf 14093889002892771967038) (lf 1122439) (lf 1122439)) (node (lf 89464347790445215167578120) (lf 14630838362) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 35738356162593) (lf 139103053766813)) (node (node (lf 10268876947) (lf 3424537) (lf 10268876947) (lf 10268876947)) (node (lf 4228243495) (lf 119858042454056) (lf 4228243495) (lf 4228243495)) (lf 118211393167559) (lf 1612349146718330950)) (node (node (lf 120407194837147) (lf 3490121) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437260579666835849238) (lf 14630764634) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7315497029) (lf 9224444022773874507946)) (node (node (lf 106113677910169) (lf 3416479) (lf 106113677910169) (lf 106113677910169)) (lf 9224227824150620029098) (lf 1540282755513507910) (lf 132507192074417))) (node (node (node (lf 1286289) (lf 70926889590849) (lf 1286289) (lf 1286289)) (node (lf 1400875) (lf 10201735192) (lf 1400875) (lf 1400875)) (lf 141300197728441) (lf 69825364451359)) (node (node (lf 47830836371475) (lf 3227941) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737416622121) (lf 131953610063926) (lf 35737416622121) (lf 35737416622121)) (lf 99135754527527676485877828) (lf 66528037642343)) (node (node (lf 4093878299) (lf 3391835) (lf 4093878299) (lf 4093878299)) (node (lf 31339772715033) (lf 136355548954736) (lf 31339772715033) (lf 31339772715033)) (lf 6376005711) (lf 15906726093)) (node (node (lf 12013887651) (lf 10200743941) (lf 12013887651) (lf 12013887651)) (lf 106115557187757) (lf 53332287348761) (lf 1024121))) (node (node (node (lf 1302663) (lf 3162371) (lf 1302663) (lf 1302663)) (node (lf 1053937981860438178) (lf 1187936) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13624713411) (lf 106390194929471084095537184)) (node (node (lf 7896026202252887867526) (lf 3309873) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132504104607913) (lf 117660629778496) (lf 132504104607913) (lf 132504104607913)) (lf 8560262138234951729288) (lf 136904835915977)) (node (node (lf 1302559) (lf 3506535) (lf 1302559) (lf 1302559)) (lf 136901614297241) (lf 14966972615) (lf 69826572574823)) (node (node (lf 30239321546787) (lf 786437) (lf 30239321546787) (lf 30239321546787)) (lf 1564735) (lf 16711884953) (lf 16980599019)))) (node (node (node (node (lf 172037) (lf 141304224653533) (lf 172037) (lf 172037)) (node (lf 8486322021408760414342) (lf 11275395112) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 106115691405471) (lf 1126020867820175514)) (node (node (lf 1234000593027235859) (lf 3244303) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 15906250925) (lf 10201333784) (lf 15906250925) (lf 15906250925)) (lf 56629748359235) (lf 15906709669)) (node (node (lf 7969822190145161576596) (lf 3424579) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12684927125) (lf 126458199326806) (lf 12684927125) (lf 12684927125)) (lf 981897982156300482) (lf 138004750246123)) (node (node (lf 14966841503) (lf 3252619) (lf 14966841503) (lf 14966841503)) (lf 105016045559963) (lf 14832836805) (lf 1076488969238724782))) (node (node (node (lf 1122313) (lf 70927023841401) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 15436144742) (lf 128104447402149) (lf 128104447402149)) (lf 96718788228421268288241696) (lf 1826911)) (node (node (lf 1220755) (lf 3195163) (lf 1220755) (lf 1220755)) (node (lf 11879702699) (lf 131952670539816) (lf 11879702699) (lf 11879702699)) (lf 127007486173379) (lf 1612349146650951718)) (node (node (lf 102815008776339) (lf 3244363) (lf 102815008776339) (lf 102815008776339)) (node (lf 101717107859607) (lf 16643981408) (lf 101717107859607) (lf 101717107859607)) (lf 14832738507) (lf 62129722712109)) (node (node (lf 864779649745617040) (lf 3408255) (lf 864779649745617040) (lf 864779649745617040)) (lf 9224227823600260169882) (lf 1540282755446259734) (lf 141303419314385))) (node (node (node (lf 1679493) (lf 70926621089889) (lf 1679493) (lf 1679493)) (node (lf 58827831877675) (lf 12215001142) (lf 58827831877675) (lf 58827831877675)) (lf 7121298999747529801888) (lf 122610245099679)) (node (node (lf 87421443301523) (lf 3375401) (lf 87421443301523) (lf 87421443301523)) (node (lf 62125695672361) (lf 105565599039546) (lf 62125695672361) (lf 62125695672361)) (lf 99135754527527676485861384) (lf 66527500754985)) (node (node (lf 6241361941) (lf 3318163) (lf 6241361941) (lf 6241361941)) (node (lf 66524816023593) (lf 16644030584) (lf 66524816023593) (lf 66524816023593)) (lf 7449731147) (lf 16980517101)) (node (node (lf 1315075282931302404) (lf 12214255621) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 12685107357) (lf 66526963769417) (lf 8121032793))) (node (node (node (lf 1695903) (lf 3227907) (lf 1695903) (lf 1695903)) (node (lf 3288703019) (lf 15704662122) (lf 3288703019) (lf 3288703019)) (lf 1017924579749298371) (lf 1892579)) (node (node (lf 18143619768329) (lf 3473719) (lf 18143619768329) (lf 18143619768329)) (node (lf 1499315) (lf 128655746220096) (lf 1499315) (lf 1499315)) (lf 58829979623499) (lf 16175145161)) (node (node (lf 6375612447) (lf 3441003) (lf 6375612447) (lf 6375612447)) (lf 12416524441) (lf 1712209) (lf 61030076833839)) (node (node (lf 56628540153895) (lf 15704342533) (lf 56628540153895) (lf 56628540153895)) (lf 69823350956091) (lf 52233044189259) (lf 16846250171))))) (node (node (node (node (node (lf 1335429) (lf 8389501021) (lf 1335429) (lf 1335429)) (node (lf 100616656707747) (lf 16644087928) (lf 100616656707747) (lf 100616656707747)) (lf 69823350956063) (lf 1558297154224209946)) (node (node (lf 270353) (lf 3514795) (lf 270353) (lf 270353)) (node (lf 4094042157) (lf 16912449553) (lf 4094042157) (lf 4094042157)) (lf 13490495683) (lf 15504007363)) (node (node (lf 84628054144109948558278664) (lf 3522875) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12282388643) (lf 117661166649416) (lf 12282388643) (lf 12282388643)) (lf 12175328513094859710530) (lf 136905372803273)) (node (node (lf 6375858207) (lf 3309935) (lf 6375858207) (lf 6375858207)) (lf 136902151184537) (lf 62127843418185) (lf 110621361578709332567638062))) (node (node (node (lf 1351813) (lf 1153060609606910140) (lf 1351813) (lf 1351813)) (node (lf 26940786663433) (lf 12885426183) (lf 26940786663433) (lf 26940786663433)) (lf 864796144299327662) (lf 53332555816989)) (node (node (lf 12013723795) (lf 3178773) (lf 12013723795) (lf 12013723795)) (node (lf 1433647) (lf 138548666662936) (lf 1433647) (lf 1433647)) (lf 56630687883331) (lf 127558517031076)) (node (node (lf 32437673631771) (lf 3162439) (lf 32437673631771) (lf 32437673631771)) (node (lf 103366442385556) (lf 14362329174) (lf 103366442385556) (lf 103366442385556)) (lf 5436448843) (lf 131407411765419)) (node (node (lf 53330676293663) (lf 3473785) (lf 53330676293663) (lf 53330676293663)) (lf 105015911276715) (lf 14765719700) (lf 111225898279995991999184944))) (node (node (node (lf 7379454313395251101828) (lf 70927023808609) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128105521225897) (lf 16643981319) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744829) (lf 69825498701911)) (node (node (lf 1237015) (lf 3522847) (lf 1237015) (lf 1237015)) (node (lf 12819226795) (lf 105565330604086) (lf 12819226795) (lf 12819226795)) (lf 8486466154191170060422) (lf 131407143297191)) (node (node (lf 981871590655615122) (lf 3359063) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 828762948696850582) (lf 136354877866086) (lf 828762948696850582) (lf 828762948696850582)) (lf 14832738501) (lf 13429788191944845393964)) (node (node (lf 2886000675) (lf 57349) (lf 2886000675) (lf 2886000675)) (lf 68723570860077) (lf 122060287959238) (lf 9445818464107209818288))) (node (node (node (lf 253969) (lf 141304224751809) (lf 253969) (lf 253969)) (node (lf 102815948431523) (lf 13422362641) (lf 102815948431523) (lf 102815948431523)) (lf 9445602263833815416992) (lf 122609909481630)) (node (node (lf 118209782161559) (lf 3522857) (lf 118209782161559) (lf 118209782161559)) (node (lf 91882494649641645491191824) (lf 126456320278586) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 128107668906183) (lf 66527500509225)) (node (node (lf 10805813397) (lf 3490145) (lf 10805813397) (lf 10805813397)) (lf 12416639129) (lf 14027448523) (lf 16980484301)) (node (node (lf 1351843) (lf 12885991488) (lf 1351843) (lf 1351843)) (lf 12953559197) (lf 16711885015) (lf 141303956054201)))) (node (node (node (node (lf 1597575) (lf 14020102025498287898684) (lf 1597575) (lf 1597575)) (node (lf 127005875314855) (lf 1089662) (lf 127005875314855) (lf 127005875314855)) (lf 69823216705583) (lf 138003542139035)) (node (node (lf 1319057) (lf 3195149) (lf 1319057) (lf 1319057)) (node (lf 90673421238059478307651620) (lf 92369177608216) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 13758963909) (lf 15906709731)) (node (node (lf 84628054252200188107194376) (lf 3375425) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416606373) (lf 128656283091016) (lf 12416606373) (lf 12416606373)) (lf 120410282221763) (lf 1925227)) (node (node (lf 12819112095) (lf 3457393) (lf 12819112095) (lf 12819112095)) (lf 34638710399003) (lf 101553901283135817486237712) (lf 132507192058063))) (node (node (node (lf 188423) (lf 1720445434923434078) (lf 188423) (lf 188423)) (node (lf 57727112241161) (lf 14362001415) (lf 57727112241161) (lf 57727112241161)) (lf 860289795624386718) (lf 16980353243)) (node (node (lf 15944596496403) (lf 3211543) (lf 15944596496403) (lf 15944596496403)) (node (lf 7449485359) (lf 105564391079976) (lf 7449485359) (lf 7449485359)) (lf 113812943986883) (lf 61029942616135)) (node (node (lf 10404368998033204142098) (lf 3408201) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1396149973103861798) (lf 131956025983066) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 6241787981) (lf 8781713157805590528170)) (node (node (lf 53330676293657) (lf 3219847) (lf 53330676293657) (lf 53330676293657)) (lf 138001528610971) (lf 1761367) (lf 111225898279994892218925104))) (node (node (node (lf 630789) (lf 70927023611969) (lf 630789) (lf 630789)) (node (lf 8560118005452542083208) (lf 1032199) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197744817) (lf 52232909938767)) (node (node (lf 30238650343447) (lf 3391779) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040583343) (lf 12214599734) (lf 16040583343) (lf 16040583343)) (lf 48933703852103) (lf 1071984270166769830)) (node (node (lf 1286173) (lf 3490135) (lf 1286173) (lf 1286173)) (node (lf 35737953558569) (lf 136355146301546) (lf 35737953558569) (lf 35737953558569)) (lf 1695823) (lf 132507057873101)) (node (node (lf 12013838499) (lf 1187845) (lf 12013838499) (lf 12013838499)) (lf 11658630518499585654812) (lf 1777753) (lf 2056371))) (node (node (node (lf 1302673) (lf 141304157634752) (lf 1302673) (lf 1302673)) (node (lf 129205167055019) (lf 14630469649) (lf 129205167055019) (lf 129205167055019)) (lf 5033746499) (lf 53332555800657)) (node (node (lf 118209782210711) (lf 3440941) (lf 118209782210711) (lf 118209782210711)) (node (lf 106114751766697) (lf 138550948364346) (lf 106114751766697) (lf 106114751766697)) (lf 8560262142083443769540) (lf 15638257833)) (node (node (lf 14832345237) (lf 3408231) (lf 14832345237) (lf 14832345237)) (lf 136902151184567) (lf 13893198023) (lf 62129856929895)) (node (node (lf 1417381) (lf 14362386518) (lf 1417381) (lf 1417381)) (lf 16980091053) (lf 136903762043033) (lf 140754200232120)))) (node (node (node (node (lf 873787397950718084) (lf 139105067180253) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875364007) (lf 10200743943) (lf 127005875364007) (lf 127005875364007)) (lf 96111964126363120197550110) (lf 1126021967399051466)) (node (node (lf 1543675923) (lf 3326221) (lf 1543675923) (lf 1543675923)) (node (lf 15906218155) (lf 109961363914776) (lf 15906218155) (lf 15906218155)) (lf 1630279) (lf 15906660517)) (node (node (lf 101715094446217) (lf 3506497) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685090981) (lf 13422805064) (lf 12685090981) (lf 12685090981)) (lf 129206509461699) (lf 1630363545496281162)) (node (node (lf 14966579355) (lf 3277173) (lf 14966579355) (lf 14966579355)) (lf 1414163272302936090) (lf 1080978823360118928) (lf 8855513644349823500462))) (node (node (node (lf 1237127) (lf 14093889002892771967038) (lf 1237127) (lf 1237127)) (node (lf 89464347826474012186542088) (lf 786439) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738221944865) (lf 16980353229)) (node (node (lf 10268876947) (lf 3473689) (lf 10268876947) (lf 10268876947)) (node (lf 7449468967) (lf 11275075624) (lf 7449468967) (lf 7449468967)) (lf 127007486189767) (lf 1612349146718330918)) (node (node (lf 102814874558611) (lf 3539273) (lf 102814874558611) (lf 102814874558611)) (node (lf 1396149973036613654) (lf 15435874400) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 7315628109) (lf 1941613)) (node (node (lf 106113677893785) (lf 3441021) (lf 106113677893785) (lf 106113677893785)) (lf 9224227824150620029082) (lf 1540282755513507862) (lf 141303419347177))) (node (node (node (lf 1417361) (lf 70926889525345) (lf 1417361) (lf 1417361)) (node (lf 58827026571307) (lf 11274616849) (lf 58827026571307) (lf 58827026571307)) (lf 141300197728433) (lf 69825364418639)) (node (node (lf 47832446984211) (lf 3162407) (lf 47832446984211) (lf 47832446984211)) (node (lf 62125695688745) (lf 136351656640566) (lf 62125695688745) (lf 62125695688745)) (lf 99135164195684672269221896) (lf 62129454243913)) (node (node (lf 6241361947) (lf 3440987) (lf 6241361947) (lf 6241361947)) (node (lf 66524279136297) (lf 138554572243056) (lf 66524279136297) (lf 66524279136297)) (lf 7449747535) (lf 15906726061)) (node (node (lf 8338730055520019054755) (lf 10201636888) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115557187741) (lf 66526426882121) (lf 24965513336))) (node (node (node (lf 1433735) (lf 3187075) (lf 1433735) (lf 1433735)) (node (lf 1053944579064430763) (lf 15435874321) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 15235326147) (lf 106390194929471084095471648)) (node (node (lf 7896026205551489900678) (lf 3359031) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 7084346957107568115856) (lf 119859653066816) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8560262142083443769480) (lf 136904835915945)) (node (node (lf 2214846491) (lf 3539303) (lf 2214846491) (lf 2214846491)) (lf 12953526441) (lf 16040714439) (lf 69826572574799)) (node (node (lf 56627600613411) (lf 1089632) (lf 56627600613411) (lf 56627600613411)) (lf 35738356244535) (lf 136903761928345) (lf 16980599003)))) (node (node (node (node (lf 303109) (lf 141304224653501) (lf 303109) (lf 303109)) (node (lf 8486322024707362447494) (lf 12214255623) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691372719) (lf 1126021967331803290)) (node (node (lf 10134659219) (lf 3260687) (lf 10134659219) (lf 10134659219)) (node (lf 12684992677) (lf 126454038577176) (lf 12684992677) (lf 12684992677)) (lf 47834058006599) (lf 15637979301)) (node (node (lf 7969822186296669536392) (lf 3178821) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103366442500260) (lf 128657222615126) (lf 103366442500260) (lf 103366442500260)) (lf 1053955576194228418) (lf 130307900334251)) (node (node (lf 8191210140627843104918) (lf 3375481) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 138001528627387) (lf 14832836757) (lf 1974385))) (node (node (node (lf 40134926082057) (lf 70927023841393) (lf 40134926082057) (lf 40134926082057)) (node (lf 128105521160359) (lf 15704342535) (lf 128105521160359) (lf 128105521160359)) (lf 96718788228421268288176160) (lf 53332690034775)) (node (node (lf 10537345173) (lf 3244315) (lf 10537345173) (lf 10537345173)) (node (lf 11879702695) (lf 136350717116456) (lf 11879702695) (lf 11879702695)) (lf 127008023044291) (lf 128108608643271)) (node (node (lf 120407194820755) (lf 3342667) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015642841239) (lf 16912449632) (lf 105015642841239) (lf 105015642841239)) (lf 15906480331) (lf 68726792478797)) (node (node (lf 864779649611399312) (lf 3441023) (lf 864779649611399312) (lf 864779649611399312)) (lf 1548349) (lf 122610110881991) (lf 141303419314353))) (node (node (node (lf 1417373) (lf 70926621089857) (lf 1417373) (lf 1417373)) (node (lf 58827831894059) (lf 12482723857) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933595545776) (lf 122610177982670)) (node (node (lf 100615582834835) (lf 3408169) (lf 100615582834835) (lf 100615582834835)) (node (lf 62126769446957) (lf 109963645616186) (lf 62126769446957) (lf 62126769446957)) (lf 119310502125765) (lf 57731273269289)) (node (node (lf 10805813403) (lf 3375457) (lf 10805813403) (lf 10805813403)) (node (lf 66524816023577) (lf 16912466044) (lf 66524816023577) (lf 66524816023577)) (lf 6375989319) (lf 16175177933)) (node (node (lf 11342749859) (lf 12214902838) (lf 11342749859) (lf 11342749859)) (lf 16980091067) (lf 53332287234073) (lf 8121032761))) (node (node (node (lf 1695919) (lf 3326211) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 16107044881) (lf 3020251173) (lf 3020251173)) (lf 1613893) (lf 1925347)) (node (node (lf 31338296188951) (lf 3506487) (lf 31338296188951) (lf 31338296188951)) (node (lf 1532083) (lf 131954281152576) (lf 1532083) (lf 1532083)) (lf 50033081278531) (lf 16175145129)) (node (node (lf 2080595991) (lf 3457387) (lf 2080595991) (lf 2080595991)) (lf 16711622825) (lf 53331750412361) (lf 69826438324303)) (node (node (lf 56628540137507) (lf 15704563818) (lf 56628540137507) (lf 56628540137507)) (lf 35738356211759) (lf 51133398212635) (lf 16846119099))))))
set_option maxRecDepth 524288 in
private def p2473862 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x173c6334c35989227744f68103018e33145068bc706d2173c3f886d303e220ec00f801b19da276411b88dd111626e461a8832989327b464b8c49141a040c2e780c70fd631fc4268a01191a327263fc1030b9e031c63f8c9c992f27b408180c71892283464b89f9179e27d264bcced13b220ec0fe8c9699db173c675c703182133a6325883698e30d841af89d913ca0bf41a68c7099cf007c00d82370da61b7437386e313f227a450087d50cfa28243ae8ce589261a8a63cc08118f227d2671c763196131c661383e918e1337e1a6802100360d6c4ec8bc7041e1fb44fc86d30e1627a45f5ccdf09462fac4ba4ce18fda313c369870b0e1227e44f48a0109461dd435a4cdf8da607c4107870b13f227a425186b899bb0d3466dc92d18ce1fb43698bd90dd627e25ecc021003617c45ec4cd98be2335e38087f099ab128c2da4c69883231a2669c20f0d95316e010801f00362f1c1b481f10fda1b4c62f823718b627a2668ca0d199f191c4194ccd8baa27d2665c5770f91332626b89e8998f12e43644cc587ea315a661c82f198330244af4cbf8596020265ec88312c532ee2f38c66997306741544cb7908e192c33c85578aae20ba62fc01f00361b4c3858c5e996b179c659c37b0fdd32c63b28064995f2e2c46e4cad8faa28125e1cbcb097227e40fe89d917860e143f84cab821e32a64d48ca792d222e2652c83313d22fac4e14c2f803a006c0878c2f1165328e2ef89f499431fac38386f5192a28044fc87751061322e6458a04993f1c1c3f54c9d855218f464a88331937213c4fa4bcf8bbe2f3a64cc77b0d79325e154863d106632564df888311f60cba647c8f71376243a63fc2a90fde1fac31e8c6f18fd2f0e5e18c8e9927220c4d14c91934626944894c8d8de21c2464689f898ff237463f4c8f93f21c2c646c1fd13b1322e2f089f49913124c2d24c878e163042642c19d0859320e419856310613206201832e917b26bc45e4c7f98fe0dfc4ec4c7f8da6007c00d81fd047627e417086f1140131f61b78a0d0c8e273c4e4841f0842020400c84470b6a125c17e8bc706420c7c0f381ed03de02f4062821b00ca005c3438c7498f70dbc43387ed139e0fa417e8bc7063e119c11e82990df60be263cc647139e272400c8847106626fc441894b0faa16d4504849707d20bf41b18321063e02f406281ef03ce005c0328c778d0231d62468c738a1211f2638c7d5141131be44589b9106531b61f4836308c131ae1ef83b698d30c141a24c6786d21fba632c49518c716ac630c31d0d51317e11b89d898bb238c21d88851229316e26c89d90946083c4fc4c59892a019262bc2fd06d20d1262ac88511c5314e24485a498a31da40324c4f8dee0e143f64c4d839a09d2625c637104926ce4da89b29893100c5064c478cfa1bac3644c458bce1fc2621c36f13920bf45e38c330596086c0e5831f088e31062f387ee97672ecc4dc4c3f8bce30f637587f098771fdc30d4c39908e30de3218832986b18f42e44c3385fa0d8c1a24c31939e272400c87d514120bf41b28c1b03da081c18f832307de0fc405e8065002e12543b386810d5130be44588f7065d30b636e86e718572f3c4fc4c298cba1732613c1ed063d309617a84669847124c0f6875d0d5530863b686ca983f031c60d4c1d87d6019260dc2fd06ca0d1a60ac7031829306643387ee982f125c2e54c158bce3042609cc09125930461bf87f0981f12342d24be197c21f82606c8450eea1f844188c0b933e30264dd89b8980f268c4d2898c980b269c3f04be58ea60fa45f249cd926626444d349c786120c1c00b4001939a00044e3806d040a227446cc99d11b1300e4338c0186de1fb25ffc37b0fd92ff64e789c906de0d24210841f01012fee1b1834697f3179c5fbc86717eb0dbc3f74bf3892613e25f8cbe911c92fbe2f38bed8dd61faa5f5c4d917d3221c49a4be78ea62f963fa882697c717c43f54be1909228325efc94b134a26fa5eec37b10d61fb25edc4b90d9924a64ce892897b327a425184d897af1dec418464f8c9e12a42da4bd586c62f225e9c4970d692f463108602979f27a45e6c4b9179717942e54bc987d2119a5e3c2fd06d20d1a5e2c1af13e92f0e25c85eb0b952f064dd896c977f12542d0832507ce0f940324bb18a7a2ec2154c5e70b91098e1548262977b24e44d6891e97771a9c35285490ec201925dcc577177125e64dd897897730b3c0404bb78d12005a5dac96d176726ec46e4bb18a7e20921d1c3a30c352ebe34187d2975b036406b8ba497570cbc35b8ba991fa2e9e4c88972974b07fc1008b7d96fa000a5d1c1430c352e860698330973f07f41974b9d8d0a1f4a5cdc63300c92e66185830d002d2e5e3968735054614fc032488f913621ee029887b111d2e563b786b690eb21d40014b938d16146c3994b918d161a3400b4b8f8006014c43a89ad11192e364cf8b8b937623da5c4c06d0b1a22644d68942970f25b435a475b8eb61d640324b8585fe0f4c1db4b838fa22dd25c0c40d10612dfe25c85c696fb01b443c89af11352dee44d806c96f326ec4cf4b7788ee11d43954b75841e1b325b9c6a9103a16aa5b8c0bd0b512dbe0f38303062a005c5b6c48d0b512dae06185a896d307b43534b67958e2d961ae8aaa96c7173c2d2849316c32d8458d85dd160d2d862e985d71615) (q (ReplayFast.packedGroup 6 0xfae412882707d62e6a67bc03f021d33d62f38b2699e71fdc5ae864316612e6e31a8b9a99e3212c5ae4cef87d20c82676c4b70d91339e2f485ca99c30fdc21e4cb182d6152c6584cdf85ea117a66ec4870d4d336e0f482ef04a533461038346926726444994ccd8f1e1b22664c7370d4533160f886d0996f10346674cad853e0192652c4031061328e1c087ec991b1a143644c7b83e20d1a63cc88b128e16d263ac5f50fe131c660489b08d631ac45024c49911625b435c4c318c8e276620188329217191c66788e397be16d245cc9a51295221e1c087ee8d6300044ea85f500022754442800113aa0e0406389cf13920064061811f0d621c0c023488587021fc2358c38119ad1abe4dd89468b670b8411d40018b66281435880d313ba31c4000441780da105c44f89851215040e0f686ff0d49000635880d313ba16cc5028103018e000450689e5139e272461983f5083e108463c40018d62034c4ee80d10b66281408180c71862276450689f51092007400d81af0c8e043c45988b5116e22e44458883110a221c4a389b912c6238c4d485b5199e20bc65b87e1080a339c3578000985f1b54616c4a30d692f8633f87d28d6327b42d98a05018e273c4e480190d62277417e8be113ca30cc1b1841f08420d1c04087d5186228241f48321063e031405e81ef03ce005c032821b0d0e12ec63a4c2b83da1bfc33f874b0d492f8635889dd13da16cc5028103018e007400d835f186227646168be11352221c45c8c8c8aaf15542ab46b18b66281408189cf003230ac35889e50faa28241f48c2f0ed21d9c0328639018a20a42d385ab0f9e1a845df4c2f939e006441688270c6e18e43e687cf00ca07bc3548c258b460c925e2c37718491ac65068bc510920d6400e801b021e1ac445d87e1111226aa615c5b3140a27b408180c7107630bc4f28c7b141221a450689f514020d6462487e10daa1b846154c49803a006c4cf89a71352222c4428887137224cc45c810f189220cc417840d0eea1dc44f089f913fa1fe417f8b9c98fb0bfc1e9831e98f716cc6564c5b86ee0bd422e4c498042006c31e866d0b9217342f28497199130be5e2883b0b6628141ac8103003a006c08788b9110e26a43f086b114192fae19684408d631b4c00d801d021e22cc44589b9080630bc41881f10d621db44fc867d0d952f0e0368881114516ce0638bc301a627742d9834d020603fc5f58cdf13ca337444580fb137227d462b8a0d0842107c1fa82fd139e333c4208a0907d231ec19081670371310e2c5867897d72fac41d8c57178e0fd462189e510d627d45068a010c8e333c4dc888b12be19e42c58c4898870b2c17e87e3069a03ec218835b18862762624c5f113d1310e4e789c9003217c40f6804506460c7c12985a1018a0a6c35580650ebe0bea5f5c34d0fe21b4c41d89c90042006c62b8bc705fa0fd41658beb13b20d6c4f2886b088e27d45068a01063e333c0e589b90436222c37a892d19452fae36980210036321c37b89e917d627e25ecc96d137624b22d9cbc301a6277406381031886312463e89e506de1fb4369801b003a316c08781a1003e30cc5e38cdb07ea107c0f8888b141a31ec4b68ce11412276411b88e5110e24d45ec89f90de21bd450089e9107e16ca63ecbc5003a006c0878c5b916e2214471893318b516ce010801b11ba23944458887137224d441985b309b1310e4fa883b13ba310c0d789e5141a30cc1fa8ccf137e220c4a58c7c9887006c00e810f1166222c4dc8c5710760fd46684bfd8286187a5e1c9ed0206031c5e180ff17fa179c1a687ee97fb179c41d8bfd13ca21ac4fa8a0117fa27941a6802100360aa42e5863d0fe2125c3698c4313d2162c26c8679193732f44984c438dea1c2c4ec8355188627725fec9cf13920d441ad89dd13b2315c5e3820b0b9617242ba819d01012f0e4f685e717862ff465989e497fb031c08189ed17862ff2624cc6713b92ff615485cb0c7a1fbc5068bfd080631225fec49719362ff2650c47309892ff63f586d30042006c5fe8ca498930da44ee4bfd8fd61bd43858c6713f227644ee81fd19412f0e4f685e7189227b408180c7198a27944358a01141a219c50489f51076273c4e4802100360aa42e5863d092e15d45e189e90b16135c49689311116220c4dc89630ce2188431285a513e211cc32e84c5010233344ee821717f9333641d89c90032103441789e10ee22e643ff8b9d13f92f0e15485cb0aea125c31e84b9178627e2662ca0d18920fd4063840318ae277264bc783105d312641d89ed0206031c64b89e510d627d45068a010bce31244f4858b0042006c15485cb0c7a125c26b8c6f125931fe3fd87d298930aa45e5863d0aea20cc4dc89bf1116220c46e88fb18fe31244ee4c97992e2832651c9e90b16137264ec3690fe1325e41d89ed0206031c00e801b055218f441989b9111622cc646cbc5021d040e666810299171d7c0324c5f87d220a261acbcf1355040e0818c8a979f08dc473c88911cd040e4f681030b9e031c61a89e5179e32ca35ec7750d792f3e2e7883b10d6328c4fa8a0d140227a45e78bcb096a0aa44fc84970c7a2f0e3ba882f137226fc445888311ba25c463f89dd17861aec62f86d90fe20e144ec4c7f86de2ff43f881f118bd31265e1832e986b31244ee8c3518fd23864d288e098ff) (ReplayFast.packedGroup 6 0x21a45ea471f94ea211c32187d914aa173c53685f9099a1e844d28963137e1c7a3d0c093011a252c4d185b5092e13cc36987e106c21c1452c471f908e333c321882f0572284404186750ce206942ab806d113622644d789ad1276250c38f89a1133e26d44dd8955128e180c2da852708de163c6b785068e3f211c33a81af14ca19c466783f5105e0244047881b14ba0fa41ac84630fc221a43d08a808867031c546871f02a3190c2e78a110106188407d85e90be617d45368a69150a211c2db8949128e253c4da89bb12d225544af899f138618146dc86750ce2333c4178a8102a205dc2ab876d057236b403686d3113e1f844c28433119606c238fca8d0c86031c2e780930122023c0378a150c42295438f8a6d01ee16dc4a3894f137625a44af89c310362a146bf883b109e340c532836f08ca119c1fa882310721db43e34d7f8122023c667867507ea06bc53288671b05206e048808f108e333c33a83f5035e29941f4836308b91c7e52a8a8d0b3a173c31085e50bce29a4542871f104220745db881b14c92ede4238091011e21a454086e11b72258c4b389a512d2268c4e187e110660d341fa845c903736d46f486d30dce1aac0f68a588e3f2a345428a5500de2854310871f176e344c3e987f910363634190832503da0e2a5eacd7f0f8d2ede4238bd505fa29943e981af1aae2e4666086748e3f2a344238093012201c44e98a1500e61c7c0768bb7172229e453e879d0ef620bc4dc89bb12be36e45408deb8eba1f1a38fca8d108e031c0378a1514ba03c46e48011014a1c7c6f58a61081a20cc6cc83309bd71f443e68c6a8e3f1f443e6807100de015c216842f07b20eec413871f04e937a60d788610cea32f665e87e09a3b0d8468e8a589bcf11945324de592d2259a638c06f142a030c6384de38026050c6ac4de189e229a21d8c51b17260ec430f4ddf891a377635186c108f9376e047808d070217d46e34dd9835e35d46ebcdbd0ce9360e1b784649af30d4c1af8d8314ba295406f80c31af136f6357895e9107220c039806f0ccd220e5468dbd1512220c4208a749ba720bc6e6cd950d7504460378a15022231c604f80f0910731c452e8a8d1b7a2a2431e862100e601bc53a86650c12182c6e68a850bce374c3f8834d1105374e54686d30df6374c38086eb150229a453c858b0eea20bc6eac7a511f726e4445c9bb1311220e1bd837f0702299452c8a55080627640d789b9137e222c441895f11f619d419783310bbe07f40638a69179a29e26e9ca8100e601c439b873914fa1bac33f8dd18f361caa6e7c2ff076d37366de8dcb8faa2a226e4c08f011a0d341ac8a550bd2371e061812298e336f45448c711b8b1f545424c71951a36f4544863d0c4201cc0378a1513a6179c1b487f10fde20ec332860b0df62a0443882fd0fa6370c1df844718ae03b45c88a7d0e7235bc638880e9b871a4c18f4dc1811e02340738dbf86ea04826dec07300de18bc3324dbb8ede1ad26dcc85d0b1617743384c17818e305a6dbc0bd064936d6047808d069a0d4c1af8a5d14aa039c2f481209b67039c6734db181860e2a6d7c5ef110d36b604980910f9220743e24dab8126024443286f10f9136a64b88883137e20ba6d3c07100ae005434587350fa60c141394da5860e09ca6d1c5eb0fe136860d786749b3f29646cec1fd0d6d366e2c586709b3326fc6cbc9a511f536564df8d93934a25c26c8c7f50ea61caa6c7c08f011a039c1b681209b1b0244047807100de2f5421784629b170fa42314d8981ce04825eac091011e2f526c3c94f1b0b25a447f4bb7942a274c3438bb69b07023c046834d06be36060908a549aff208c2314cbd997a268a6bec2e1047135ee1b78a649af3023c046806f142a03cc07c8367024535de357899e9aeb034c2db4d7385c21e9a6b8c3f518ae29726b7c771105d35b64278c309ad718bc30b4d6986de29726b3c373068d35961bf87ec9a3b0244046834d06b234726b1c6d30de2354c53c4d618f9a357e10a86d09abb08543664d5b835e310a6acc51f0c3d355e3fc87f714c229c46aac3fd186d24664e2843d1113222448c4d53894635463bd86b49a9f191c4174d4d8b16215c3d74d4b86d20bf418f4d498b161e926a3c8630b161eba6a2c3f5081a118c1ec8a609a871dec35b4d418eda1ada69fc0d31a7b0fdc1984d3b811e02340378a1501860c8c08c830305fa03e269cc62108fe16aa69bc3010606005a69ac10d11ef23dc4dd88b29a6702b41914d318bce29b2697c841151934b63fb86169a571db43644879935e21e2694c771151923b60d6888f911e01b2440c8ed0a0a220449f4d2785160a142214d2597b213525c3c9bb170d348e3bd8ca48803069c20084409a430dfc1294d1f83e21ada446c88d00a521de31e864310ed3476128820f14b9346e1b08a5890ef185c538487590ee21d268cc25d04c218143018129025a140c27e8b8e9a2f21341fe8834927326b449c4c4b90d2345460e87631895345641488270c72338a689c0a701e134461078250983b0fb460e4d0f8a8a15043514d0d8f22084c3654d0b86d60d0a684cbb10a3933362608ccc826b04d430c4d07802a12fc36486cd0f220862682c7910f9133ee1f587670ed233ea681ca8110962a32680c9fb19ff19f43534cfd87d61d943b18cfb9736019467cc3ed1051))) (q (q (ReplayFast.packedGroup 6 0x1aa2702c7290779380e3ba877114f21a1453e4e0183da09226ffc06f00aa37f605481449bf71dd454649c793a628544e34df98f321b426fbc67d1beb0bf43e94df39bde372a6f8c9d3142a34dc3e94def8c5e05426f5c5b50d6a36b65d3894c9b4f024c0468a1500e613dc27c84850995367e5b789149ad326ec4dc882e9a8b024404783f51a8a35a42324d458122023c6a24d9b8ba2366a69dcd3b14a935ee08d8a5482a3054402a80590c752ede534849700e201bc50a807314f213143ba86d70026005435a80f112e20da417e89a50fe226fc381883104360fd41a14b9985fe268e33f89478ffa1f4a3d0c5e30fc105de3808bf282a30544538888302ee1e845428d7b107620844098b99150236b437486fd0dfe21a43698a7514f229a452c8a8d14ca1774321835d0fc2268c4cf89a5137626fc4a388331b3e33545364b99976e29a454687a1150a0544538862114ea2fcc36986ed173229e25dbc7a10f3e35ec4108a710c422edc53a4d9f87ea01bc02a840307fa29745308305076e051c05285c8976f2a3454285dd0c862edc4394d7b8f422a140bb815114e2188453a8de7150221746d38bf314d21b842c58d9f1af6296453c8a8d0cfa190c6f58ded83da1a926f5c7370ea629f43b88dd51add2fce049808d17e5379e04980911bd5369e3698d7b14f21bb43778a6914b2367e0478a750bba21740488a8d0c8636e44b18967134a25a44d189c30fc220cc1a6835d07ea379a6bdca75151a2e663ba885d01260234321882f137e26e44d289bb12e2257c6dc8a6909262f4c27847a182ee054453888a315022e6453e87a10da61c04375870314d229e452c876f14ea162c6d387ef15021c04534858b0e0629643758a790da62a346818643105e26fc4e089a5132225c44c78d9f0f5a29741708d7a9b4f20ec4338a8d14ca190c41782e113821eb45b7c991131d1e860bb8b9914fa228c540815114e2220c4e98a150c421fac41d8813103a2a3453a86430f42369c33e86a516de1f4a6d3c493142a01cc53c8ca10b8e35bc6d38a6c8f4329d44518093011a274c50a80730d4613e433e86810d0629a42d484c5002e171c05b8a6d14aa17443d04dab8dae30b26cfc6d30e06367a6d3c9bf08fe124c4d28a6912621b5c6d2c5d10946360e2c584d4973301c402b807300b21fd43a9867f0e5a1cac28e801504e61e5e17f87d282ef01c402b89d3142a01cc02c81770f2e36945428da71b561fd43cd86eb0d461a946c1848d0a3a1f4c3998b9904e536ae03880730f31369e03880731b4d36960bb879700e201cc6d28da78ea61e623cbc07100e619fc33e87969b4b05dc540876d14e2369453c8a8d108a188453a8643105e26e44dd895f1b7229a43768ce49b4b05dc03880730d5a1e6a6c8c3030fa5360e0398059002a073428e873282ef1db453886210eba360c38787890cfe2a3453c88a3150a29d40bb85dd14d2363637e8ce491471d74049809110ca1bec3e541778c862844048808d0106211c41789bf137a26e44d289b5137625c44d1895512be19c433a8d8d0fc20d3435b86b50c0618140f8855308de149c0bb8507127e2434451806d03f6296437f82509b1b1b4c36d86a31b17124c5344d838eba1db40a88a7101260244047808d0c4235fc33e86e90d461f2c546883b10ca21a45428a6514ea190c24985a3105e29a44df89b90bba26944dd89a312be19d40d78a5502460d343f086e706fa29626bfc07100e61e726b1c67d03da1bbc3534bd587fa20c25e4c77509462f16471882e96f3034c1a88d75080622766c3833090470244047837b17911c7e44e806c88671ba4351415194e2023c046805500b229d431d859f08661c7c08c834d02a22a3240dc37914c905462fa8a850bd229b431f85f314d203ec2e7862102a2211c40d8a810dc232f46dc481b908e18842e7863f1046333c0c1882f05721db450880831b5a1b4c3f089a1133e26d44dd8955128e180c30285b50ab2026c251806d14f2227c40d898510d222c453289d901b5208e4df89b9134a26ec4a589a312be16d43f084d189a219c240dc6e9012602443ae87ca902f26e45bc87e08e3f29d42e780930122188452a871f150a17c42f38a6914da18fc54687a110ca208c37887cb102e206a411c865151a173c049809114f2128c2da894d129e26444b489731386208c6d687c70e9a358c53e482390ca2a340498091011e01c4039876d0f3a20bc41c874d109e0fd43e58a650fd2119240dc8650c7e173c04980910c4236ac378876d0f121fb43e58a7d0e6e208c1b48a5d1aea25244a789b512d225544bd89c30c0a1c6441c812504aa0e441fa83b914c11e86546863f00e2015c4e98a151502340c2c5867112c625844b389a5136a25a44a58955138635d42da8603105e35bc52e84a309f61db453e8a790fea1a146d387d30e6a2e646d2471f951a29542ce8a750b9e188432188470e3e179453487a1134a268c5e2896712d2270c40d4bc58122023c6dc8675150206bc532886907d2119c5e2834d14b2226e37387e09037211c32187a1134a268c310882f10661db41fa881b12c226d44aa860309f6226c5408d6f14fa19fc6c8489b9b5a1b4c3f083610dfe296240dc091011e36e433a8a81035e29944348d8a8f43211c0498091011e18844b189bf1b7219d44178833150206bc3b683f514ca) (ReplayFast.packedGroup 6 0x21c0d841b3810e06ca058c01d0161077604482e2803f007c0ee40db805e036a101c031040508160188204895700cc2564481806612aa010c02109011636045858c8b23022c2c8458f8116163a1d1c7cf07453aa63808da29d4f0dec63e4e5786ee395a712c0931c49328601d8ca099e321746784d13806e344a2ccc0930b31132e01d84ca898700ec26144c78076131a264c03b0991131601d84c4808f00d4023459b8126166a2cac0930b29165e049859685f3024417c42f781220bda0dec08f0379010e01a8042837f023c0df4045806a0112131c27d04c506e604781b8977300ec5dc40f1806e03c2079c03701e503de01b80f681eb00dc07a421f8072087a10cc039043103e601b80f885f7024417d41bb811e06ea10ec0390439088601c8220843700e410d4b938ff62e4a731c08f1cc534be29d8d2e9c5738ac59a4ea58e061fc2751c5db1ae93a8633f87550d493a7e47d88309d3b1fe41ec8cb108cd15b63e1856d0f953a6e28c86850f261caa74cc6850da12646660867892ff26444bf4e978082048a74ac1f1092e1b32749c3851cbd3a464cf8c091add1c96392861c92f726d44bd4e8f89221aaa746c7550e5614ec3514cb1904e32c44144e8b8e9e1d440324e8984d60ed244cc89900d93a1e286872a9d0b0a5c13a4e8389b613742358480856f0ae415b832e9d0319344194e7f839a0ed244ac05312ba225273ec6510b6939ee41f858b1baa353a4c7c98f1322259273cc9b3129124c64d2893109b521e643c8002924726744914e77855a0aac1974e7584de0ed2490c9af124139ce6a78e7191f61e9a737cbdf1ae939b62fb87f083ff07fc35b4e6b8a7e1daa734c77b105d399e24386a29ccb07c41284e638316057c0dc4e618e121fb272fc7030fd9252e4d2894b0b6d25b63d2888b911625b272ec70b1b45396e38587f09cb3145c23e4e5783da31f272ac4910d452e5e1de83b502c62e5a729c7370f5d322e3b08c8a924f26b44934e518ff61cb2727c20f068525c64d289710d6d393620683949c972e044188e4987fa2b1a723c215069532e631788290c36185c15181631762019244ec0d3113a3902214c1991971109e214807b084d391632c88329c8737545c04d5d8d123572720c0d30bb216e271fcc71106138f635d8971134a26fc4184e3b85c20ff421d4e39821604240d78ab7007e2c2a71bc4c30ad215dc3e24e358c7218dc0324e3388aa111c1a14e31833a10aa717c58b0ede1b5c39c87a49c5b108407183449c571ffc5784e2995d20f1457e4e2780521a9a712c5450b29388e1a78e2187ee0cba70fc7091ac92eae0fe8baa9c330784352488383fa220c35a4cbf807232fa70bc025005216a26ffc6fb0d5535ee2f385a69ae306642e64899935a2262697c4750a3d26e659885f11611259e01280290b5522c603680db113e2614458417782a218bc0bb488397520cba0bbca8914ea34bc0bb8a8114ea2edc4418a790c4226e42e785f50be2295453486fb09462a343238d7b10d629940d7867512c6259c4d289691296270c2dd8ccf13b2031c6b84d7b8126024470b87ca93732a340bb8a810c422edc4418a750df629e42d78dff14d2128c2e880930122023c046807100e6191c70b87cb0f8a21ac3b6879d14ca353c33f89bf13721a8c4d289bb0b46252c4af85bb0cea031c0d78d7a9c2f191c3a58a7d0ef6238c6a74dff8e0e369a0bbc88314f237ec0bb4de185c21eba0bbca89110629e43108bb714ea37fc0bb49738126023424b84a31bc105de42b81771bb629a452a85d10b16128c36b89730d6937fe4418a790be229a436b8bb7094629d42c585f514aa173c54488570c4225cc36b84a31bf61ad24b9c96d12e626ec4c8895f125a253426d85b901fa19ea69bc7cb0f921d2c3ce4c3193a6285469b488398621a140a887fb11061f4c6f882ff0a3637fc30f4e0b8be205da618c6eb1c162edc0a886210fd620ec70c886b14ea2a345328647186226e44dd895f1bb629542ea8da0986329d4546886b14ca20ec6678c311c2d38763ff8e1b860a1f4a70cce0b1bde1fc4708c37b10e1382e33e86eb0b9e2edc0a886211c1620ec53a85f514aa38444358a8d14ca191c0d7867512ce25a44e1883313b2385e1fe8a5d14c21ffc6fb4e0b9bde382c708c05900ae37bc3b5859d0d45382e3f68a8d14ea2edc04880930f921db454485cf0c8e210441785f5137e29544d28369129635d452e4e0385fe37fa6c2c9bf116b269445a4bb782a218bc5db4c719c16270249acd851269208e4338822976f2a246388bb71bc734bc53a4c719be634c45424bb782a229d46f98a85110629b42e48bb700de28546ed8c7114aa03c468985a9151a17240528a5d00e6016470183f5081a378c5304e038b92029406385c71512380c7088e1590d632ca708ca5d00e201bc039805914ca10b40d783511bc629841e2843d191e0cc26f1c7ff1bc60ef43e987290c3d380e5408e03106226e44dd890f1c220d341bd837f14ca29640d78e1385c21102708c7f10d3e0c8a701ca810eea1dc47018a7914fa12fc3fd8df0976f29b46f98a851106179c15485c7176e179c633836910e2370637d87f0976f179c1b787ef10d62a0454687f11b821bac0bb8bb69c1f26944984b7f8bca2dfa706c0bd0641240648d89009c172e9c35a4e09892e031c2e64e0783da)) (q (ReplayFast.packedGroup 6 0x8ea7c0c47f0d510fae3fb83ea9eff1dd457d4f7d95fa1dc457f4f7b8e021faa67cc7f70c6a33e27afc3871ebd3de62f584f89eef034c5474f75801e002c01c4f738e961c327b8c7190a561c6a7b7c67f0eae1aa27b6c03f09b93dae33e86e90d493da625f85f89ecf1d6c4134cb98fee18bc41488250546259c65c87530ece01940b1816d0c3a16ac7b2c5711a5d233e46783949ec71e243644f618ee22e02467c8cf13893d7e2f787ee9ebb1bac37d8f5b966e1dd459d4f598eea2e027abc6eb15f53d562c585df0ce13d4e31e80c705513d4623584aa9e9f302c7594f4d8b161dc43d24f4b8bce1faa7a4ca771476223a7a3c5df007e06bc0864f458bd23d0e07385c89e8307ec0fb8b7c9e7f17a42d24f3d911a3cee3118f398b0a19c279bcd0f0b293cd6170843a9e67039c1a24f31847608e40e182049e5f0b844e94d098fea1d4c6848e3510493cb60fe8d429e572d342c58b0e9a131da433f87f5104e0a7c14a86a90e5a1ccc24685731a113ca637586fb1e26162c5a24f279bca19c2792c90512ae34641c94f2388fe076467f4f218b6a36f46cd4f1f97be20ba78ec88913893c6e2518dea9e331bec3524f17881a2e7a78ac1fd15f53c4e375870116193c461c387f29e1f10341984f0d937a20ba785c57709853c26246847c9e0f19f43514f0585ae1eb2781c411081e223a780c7d106893bfe37887ec9dfb17d41ba87ee971f04b45c74ef18bea3bc277dc58b09b53be637a87ea9def022c04386789deb30744134a7194e2003c005800d12353bce17089c89de30e1c3f743ed8fea209441483ed0eb53bbe5d8847d0a92151c4124eed836221fc4654481806615642408003125524f643e893c9dcf3b9c7748b291dd7194458d4ee98c86191c58c4ee796822c9c31f8b3499e733cc59e4ee5967a18945984ee38ad615d427b4ee187ee0f1421d4b9784e22e5a76fc5890b06223a76ec7d512b93b6e06283e706413b6606985ba9daf3b5c555836115213b5e1ac8357151d3b561b0803f04753b4e5a0862516693b4664580651d9f12543544ecd85920b340eb421384261b42765c2711d161cb2764c07f0ae23b1e39a89f304e53b162ba857108f9198603a80790cc13b0e01d80370b953b065518a9f1c5e2a5a75fc56b0b313af62ec8d749d6b392475a4ebb87fa10345634e4990663acc7244eb99d662b546b78ad29d6f1dbc38b4eb595ba27645624e27804e389a759c40d10653ac62c5803f09b53abe32f85790cca01ec0cd879b0d82172a756c5790f363aae03d86669d3b009c01283229d1b1a34331c3010fa5197e331807d0cbd355e03c80750ccd341e3d987b70e5533f634587d299c3066c0794c0d9b0e0cca518ca3114a329442ee85e31539294658585e1152d28c659e8aa50bbe2c4a514ca311451293634386c8808f02340234a49948a2aac1a88a8e948b0d6c1a78a9094832a6c0698acc946328c458d85db153928f62d4816f0b4928e60768344946b0a443964a318ba6178454c4a2d92d2174c4cd4a29967a2c8c2ea8aa4944b009c0128326944300ec01c86d0943b0d341c0836915462b540d78ce0943317c450ac6f50fe1284e1fb834f0875282e28d847c93e71cac14b873493a706bc1ad844293930fdc1a781fd065e323c21d49bb90d23a724dac84f1aad26be3438d06935b1b5460649a58fee33f24cec8411a9d005e5018016933727bc4ce499993ce266a4cbc9df13312616505899692d327dc4c2495d940e25a24acca0f12b925564ff895892a727ac4aa494f93ae254a4a0c9fb129d24ee4ed8940923b278c49d491b93e62472256c7f9095924364e9891a920f27444864035804600d2015c9cb0055020600c8906808f008c02340438046010a022c0230089003e0078080801b0034040400b8016020200bca45002d26765188016933728a400b49999442005a4cbca4d002d261651c801692d3292400b495d94a2005a4acca41002d2556516801692a7286400b494f947a005a4a0ca1d002d24ee5128016923b28d400b491b942a005a486ca13002d01de03b801680eb01d400b403b8076005a01cc039002d00d601a8016805700ac00b49079392005a03cc079002d00de01b801680a724340294003921a000a036c95d00d9224e4c2889290ff261443f487d933a21f246ac99d11a922ae4ce88aa920726bc49d48e9935e23a2454c9af1151235e4d688d688e32694238409d934a02720e4c9b5039123c64da895491df26d448148a19376228244fc9bb113d23464dd89528577246c15d48a5923622920c4c91b0311233e48d89069177246c45d456592d21592466c96912b1231e4b4894e8faf265c3eb48c593361f5a461c9990fad15964a0856488e3247423842bb91e20aea147c8ef051d072646781c8914b23440e448a1919a07220c4c8c70311227e4618188912f23140c4409d914a0272036c8a100d9224e44f806c80a7225c02948919122014a43fc89300a5000e43f800290fb21f40014e73908239ca5dfc029177d2e5e3fe8b969bbf1a1c6ef4ddd8d0e3772683c00f1a0d2eb60178bac974b00c45d24cb1811e32c271bc03b1c6d33f64348cfc9c5f215c7174e478cfe3a321d8c7fb076135e66da8d789c5b21246914c2f8ede30ba686c3071c8d31ae1b68e2c895b0bfc63542e78d123432172c08905cd0b8e04482e48363) (ReplayFast.packedGroup 6 0x422202ecb730012001c002863d215a005c51290a7133e30245078d6f12aa43143a98009000e001431e90ad002e2894853899f1812283c6b78955218a1f3c3e88827104a0fa402e89e70e56100c3b6883687430e84139405d801201742b886090a3928968628009000e00141a690b513320fa45124967a16619d43108966a18f0024003800507824222862c0050012001c8628984978b195c5e250c5898e3b72861c20b083e0d22860c845141d389e3e88e26a17f275c2f4899a96e700240038005098e25743e88029004a009c3ea8b731309429e01480252162429a85ecd97137e20ca85dc7d5130942e61bc8a24a16f265c1fe8305123942d60048007000a131c4ae8353212542ce01480252163173c2d450af84de1cb2856c009000e0014263895d0fa200a401390ab8faa26143ae86a8a15306ac33d50a78012001c00284c712ba1f443f08e278da6389a852c19d032e0ee2851c1990231428601480250012001c00285ab0c5e246c32189f6a13f2fa448b509d8d921b343c88218898f421c26340e581ca06ea84dc24f04a60afc17d50998806283a84ac2e1142542462518dba898f00a401284c70b51423e091811f031a06ea263c5cf212a283c4f789f7000a001c0049091130a423c4b386210c5e17c42fa891b13d6131c84c8941094633544a4894d117223c45d38963137e180c27d909d1096280c84d883b0fd9426e3e787d10012001c00286d31bd635443b6909aa13b1f3c3e88009000e00146cd882f14061db43bd909b92aa1d3439550998dd6423c3e88009000e00143f686c9107621943b68017105e33046cd44c793de0014004800721222614507894f212a27dc84784c705fa0024003800513be2de44cc8867212f1bac3f6509593de283c4fb8005000e00248478e170bea173c4a782fd06f6277c5bc89e6a1270bf44cb509193de27dc4b386211c2e17c40048005000e17d44a789eb0b9e1f440148009000e001401386a70dd61c0c36986fb128224ec00b84a3007e215c2c584db126625947aa908f8c8e283a846c7931d8d422e2b8861ca1130bfc48e50878bce385a842c0d3066223fc4638d74a043408421e5083832206ea840c3ef105220b43e782a1063d41fe4318d9aa0fb1d5c3aa8064a0f70e0483cc0c3064141de1df8324a0eb16e4839cdad0d712f665ec84daa0e3129c2548b7ca0df0fbc1f88064995b209c41286a502e232b2836c13b0c3941ae23984caa0d30edc14a83bca0cf0f1477950659b9e0eec1638e84879b0b8437187ac83530f340d48442a0c707b43ab8755063e0c8c0b68064a0c329d4006800b12d13d8e3428f62a0bf0da41a150578066415a82ec5e70b8d415e43d9056a0b7222c3d35059832603c282bc55f030f061c5bd505586620ad41995053841e0dcc1274faf90d63eba62cc5a70b5205c462c50518d3a1a7c2a64ec78f9e1f44763504f891e4062826c00d001e00da825c7890d9541262e585751941411e2f185d9164510ce24a8432a08b022c04284dd14cd410e329882e9bcf01cc038879d1bcd410623f901a84ff071413f8264978b1ddc24f8bc4a07f043445d8950a07b26043a2503b9b2630b281ccb6f0f4940de04580890f59103e20790358ef220c2628c76718a140ce33f8753004e00a43544f678fea3d9a67dc7f719f5331e33e8cc6a063157c26d502f8de21fc2816c35b1f8d3d462ef8f509ffb162c2ef8f551e7219e43158ffc924700844918890a0570b743d75029847208dc14282e4a04f0d6c0d78440a04b07dc35b48a9915202c27dfc3fd1f7d3eee3768fbaa04717c48045021911225aa7c0c1d91f01407e24d85b4a03b124c80c501b815a16aa80cc5e50b49405e33e870ca02b17a42d342ad855a08e2809c62f0b4d40463178c88a01f1fd47e7500d8bee335a805c7410f49325e3c184a118e2325a804c4930b51401e16e87430f4d401636987f0a007022c76f4a158bee28526dfc0e70bde36fa800c8d112bd3ffe1fe88329ffb06944474ffb8ad2165a7fcc5f119113f767ee86169fef1d2c3514ff590f23f227f9c3090fa53fc6374867d0eba1a927f2c6271fc93fbe2e88fed8b16366c0ad86789fd7161c39d87a49fd30c1c7f3c68d0fa53f9609486049fc700fc26c4fe1832e02aa7efc6671fbb065c30e41b18362224c465452f8cf214bc33a4fdb842e1b427ecc47f1ed93f5e1ca8fd591de24427a8c03f09b63d4426e4fd3806600b477d8a2a9fa32bcc4348b10998f1bb46634fcf8ea620aa7e6c7530d513f2e45a89629e0b1de47824fc98822103c5bd4fc787fa3f027e2c5f319113f0e29c85949f830f147dfc1af08793ef62e98b269f7719f46724fb9892633fa0bfc17f013604ba7dbc18302f604327dac00d12753ece006895c9f532b5c7d48aa49f6323bc1ca4f398c523ce27d7c6fb18013eb63bd8b46919323245bd81b11f5715fc33c4fa98c7a191c7a28b229f4f179c2fa8a98803b007400d800102153e9624986aa9f4732245334fa1813616da7cfc65711c6325a7cec6db15713e6e3fb8829104e1da45cd4f998cfa1a927cbc67d0cfe2cdc7cac77b16713e4e59d877116713e4633f86a49f1f32544184f8d83a209ca1f5ccf90eb60faa7bdc5f71ef53e2e58283f715b53e1e0738f869f133e1410a85cd0cb63dd27c3c5ed0972172a7c2c21509823dd27c1c0850112)))) (q (q (ReplayFast.packedGroup 6 0x24ec4a789970dc61d9467c815f18f6246c4b484ad0bc224744ac87e10c863d3a3b2c00500ea06e20a6c00507d201d403b8869137605341bc83632132017c3b290870372118a84cc86907d242643ae882ca13300144868e34a10f209c83bc7f9085d116e0b581b8829b00144dd890d134a21a41f4807508920bcc22d814d0ff212b462f8cb182ca051a0a6c00500ea24340a68cb119c640cc0628172996300144868cb093770014486886907d201d401c803700ee26ec179875d196338d441649bb800a21a41f489bb08be119c83b8cb119c61f3c0b38320a0ef209c3e78347085d38061bb8e00830f15540c35053a0a6001417f891d05fa265c20687d120661d4c03b807907e21d7406280170f32169c2d58a210b9e1a844a089ad069a0c9a829c005121a3142819c0051f9b243431c8c509d3b1db43ba8a211281389e2c58e429c2f173c7618a2c9a03191c3384c7b908a25625c4c0d302111fce38487f2941f1ff43428795215d281e0c980f2940719446b749ff8de6334a1fdc63f0b69062609583fb0311275e01f89d693f703bc1a549f784360b3486549ef88c211743df886c93cf031c63d49df8ca216da4ebc49d09b1274606383f50689272e328883282fb18fc2db402990ce1fb2011c6f720a5006630b85790e5500260bd817d1065001e16082fa800b002400380050046257400c90b90051131e165821a804f2f646dd40198032008c5034025859a086a011c9d7004600940138369064500a62638998803300a4013801913f619f43548023004a1f4c4e588190649272e0048007000a42ea00cc009000e00144ef893b1d3a34043ec80230052009401386ad098e279c4f7801705c227dc4d389ab16de2e9c4448a030e6e1aa4355867f0e1a27fc266876f0e761cf43d686b50d6e154c0fd907713a2272c221843b003205ec5c44a038012001c00289df1276340474e89f7134e2dbc26389e713de005c17087a70ede255481990ba93ef00a401290b10fc127be0048007000a00a401390ab216619fc4ff84c713ce0024003800513be24ec74e8d010fc2267c6048a0f0ef62f5448e90d92175278e10d834a93bf275c0118025004e0d9419149db8cfe3f324ebc009000e00144f1895d13ae280c4ef89db1c4e1d7485d49df8012001400389f7128242644ef89e312ba385c2e78e9d1a0227bc3f0899f144b2e2c5cf49f793ae280c01480270dd233fa4f7c009000e00144f190bf12b9275e4fb8009000e00144f1895d098e279c42f90991c2e173c74e8023004a009c5128323064a1f841df89ab111210ec21e82e1035e276c1be89d693c7002400280070046009401383230702253c1928e9d13be283c86d898507be421c4f789e313ed436e0048005000e436c843899aa1b7436c32389f6a1b7131c4f3884313be100c0048005000e008c012802706460e044a78325077e3a744ec89c5111210f40d789f6a1b3008c012802721af0f7c19250bf898e42fa74ec023069a3a7286ac2e121a7162c3d650d1850a10ea867c5e90b51433613783bca1970b1439650c98fea2e7232bcc910879127e32b849f0b69431e3fc882aa18b1dc441850c18dee1fc285fc9e7217321245075099898e279c84c89dea15b042c47b8332a14f1dfc44c4d018052009c36986dd1a01105620a8331030a20ca850c4152127033c1984e278052009c37f86aa99bf18bc2d5490990fe24224f5c86919bd131e00280070012131c4f5898493c7278c20686471c4d131e0048007000a131c76e444586461114192508588da141277dc9010665389e2ea908499d303642db43cf90fe24241e74b738b9a17942624a258da600a401386d51a01131e0118025004e131a4f5c023004a009c4b3c3e90649131e1bd832280bb0f4c1da40238012001c00284c712ba42b400b90c1004500664e889cb003206b40d38ede80b7104474040238012001c00290930012001c0028a25214e267c5c58b730662017402d80c72172266c2e68a0f214205e42e485cf092e259c1978c09134e24cc71390ad002e27dc674802301fa42fc3ba89fb09723bec4f54ce98eee33a2850c05d0012001c0028a25214e267c5c58b730662031c85c899b0b92173c2e689a91bca4314856801713ee42fc3ba89fb097227ac2c590a10cf142fe51290a7133e2dcc60488308047275c0038009000a26644e889cb004a008c0d081b1023207e41c189daa173001c004800500b6266486283e9144a429c4cf8b8b16e60cc406990b913ad259e85f8009000e001451290a71352379486290ad002e00a40128e170b5618bc2e7862113ee246c4b3867b0c7e162c4cd85e512a542fe0048007000a289485389a91bca43148568017005200940ad8e170b5618bc4fb891b0356275c2f985e913d627bc85ac63f1b35016e02d89f6a11311040ac843a80b742fc2188009000e001451290a7133e2e2c5b98331018e0cbc02e90ad002e272c00c90b50b16254c02d908920060364067899b13ae17b42e4508996e600240038005144a429c4d58889035a10f41e1908880b707c402d8023004e0a9c0fc820105f6276c4fd86f9049942d651290a71352379485a50bf96e600240038005144a429c4d58889215a005c16f90c7087542d685990c5005200940048007000a385c2d5862f0c42246c33d8671035e18fc85f4b73941e00240038005081a) (q (ReplayFast.packedGroup 6 0xe401d8079121a1d743a98c510ece005c4aa851f074225743df8ff91336254c25685a70b4a19a4060869b0c2e253c366891b12d217544a0863f0dae1dbc78d44ad800a09e41d0895d1ff2254c3df899b00561d4c4aa875d002e243462887d1007200ec2e789690b1603142d5847f0d361b344a086d7094634946dd43a1800a01e401587530ece147c4868c5104f21f3c01b803b074219a42568bcb092616ac33081610c3919a6002807900561d4c3b3851f121a314413c87cf00ea3b0c2d381610c3a19a2256c00512a609e4015875d002e31ec673875312aa1cdc3e880390076173c25689a716de204c2d5869b0d9a25043b787a50b1625a2409c00504f200ac3b383a100f21d4c28f890d18a21f3c03a81610c3a19921d0c00504f200ac3ae801718f6339c3a98955121a31443e88039006e00ec2e6899b1026254c2eb84ad134e2e9c61789410d9a1a6c1d0481389260e8e06285aa874316ac0028ce7006e00ec2e6899b12a6175c256899f181209e43e881611876246c4ac8e99065719444174279800a3f34015c005006e00ec13c8017074218844b483a312ba2174673832b095a26a46f2802b133617345e5863d1b72254a015c0050746257413c801719ce0e844b4885d065612b44d48de5133e1abc60480790c6e165c317891b121a38d413d8621006e00ec01a802b120e020431f817d1b7219d43388953034205e483b8765129e06ac6ba8edf132e0c1448e840f12b11d962f9811a87470e844b4863704f2005c486876513321efc43183a313351efe0028812874700141d0863900ea243431b8765037626644b4807904f2165c317891b0c42005c01b803b006a18fc1d1895320ee17c427b870b12760b8408d894f035e175433a896b1112409c3df89588ecb00143e788671de90e8e00283a10c5e246c4b4863f0c4209e400b87d1007200ec2e88d9b12c622e466a89410dd61b321d0c00504f2005c3e787d1006e00ec412882b10760fa44cc83a312360e844ac8bfb12d23a643df85cd0c8620d44cd89bf138622e46f28c5f12a617443b285b498bf17c462f4765800a20ec3e88039006e00ec01a84a30b16250433c86cd034206bc3f187e50242253a1d0c00500ee1f3c41583a1074620941f48999107609e400b87d1007200ec03c895d18be173c18985ab19ce12b44d389a9174e37943b2899b1a0e1ccc4aa849312a630bc6fc89409a0f14ec28e47658eca25a21d0c295074133e614d82fa99cf00143e8803900761b4c36a903298bf0c4c2d343a3800a01d43e7882b074620941f4827917f7001403a807910e6199c409c5e71d850e8e3e7861b0746058c0a247bf880642da13cc005121a01dc03c800505fe1f3c3e8875d102638d431786370c720fbc0f7851d177634543df8d0704f20a92409c0050f9e20ac8378313092a16aa3b2c005006e00ec2e68ce7179618f44a78d5b12a512b63f087d5130a053417e899906a6265a195c0051c2d05360028039006e12b47a78005095a1d944ac886712ba25a441d814d002e0fa403a8037007601dc03c899710262474217840d18be2fec4158cf91d3a414c4aa87990ee22e044df88b91b2618bc48d86650c860cac3e885cd0642266c75180c3129d0cae4cb895912ba00144b48039006e00ec2e686d1133628b44a0817d135a1b5419550778b46167c2785053800a20ac03c867f0e6614f4317851c9d3b0a4c1394e99800a3a7267cc005029a1d9441d886712ba265c4ac8813123a103462f83e900ea01dc2178bfb105612b418f83270fa23a6467c50338d9a250274cc005121a38d42d18f6e99f300144ac8017007200ec03b803500f224344aa87990ee21b445c08941137e1b546c986b703fa24ec71a82ef04912fee256876512b2219c4ae83e920a62fec18f4c5f800a25644b4801700ea00e401b803b00ee01e43e687f70fea246c33289550f32190c2e686d11ade266c51689410daa26b44df88b91b2605f4195c32b1a852fee00284ad0eca2564433895d029a0fa403b890d20a60a8419081ed18a20be40b3845c9027001425683e9121a0bfc3fc8c7d0642204c415875320ca05846284813800a1fe417f8075121a05bc317814707760a4c71a44ad800a1d944b4895910ce257441d814d002e0fa403b834d06ee0de41b1844d1276253c4cb86e30bc21f844cf8c0918be247417f84ad0ff20ed441587531d0912b600282ff095a20ec03a890d10262fec0b28147076a2e6c149832498bf001401c803b081a2e044d6876d0ee2250474c895497f7001403a816f0c5e246c0a38643095a3acc48e4765800a053400b83e900ee01e4486876517f60d341bd837706f20d8c4ae82f9129e265c02f829d1ece209c3e687f912b21e6448e840d144225044b485e113592fee0028765029a0fa403b890d17f6317c3e78827053a152c17c806502de07b41934c5f800a243418f82991c692fee0028765029a0fa403b882921021f3c61382f88ecb00141f48075007200dc03b876518be20a43e78bfb20ed317e0028039006e33e462f8f4f85fa0d1a62fc00507d2243462f876500ea01dc83b8c51104d33e600283e90eca01d403b836320ee33e262fc0050eca0fa403a80770896119c1b1907718be33e6819882688970fa4225816b02ce20a44ddc7cf06411d960a6801707d2117c231834d06f60ddc1bc836312ba) (ReplayFast.packedGroup 6 0x24403880731af1379e33e8a790cfe378c544815b150a024c048807100e61b545408d798eba35e26f1c15b1b8935fe0a183ba98e343b45db408f8122023c0468071069a046406f8a5d04420d5c1a98a591c02299243bc7d106d60d1234bc5d71e35056e0ad84779c1629a20adca8d0d2e2a0453a858b0cfa29e433f8a7d0ede1b5c02c80730d02147c23b85cf02ee31343e68a110106273c43b882f192e26fc4e089c31b262dbc6f290911a8638bc7f587a50f5a19c433c8a6d15121cdc39e82ab02b617bc412886710f6295453281a316f51a5e53a84771a6219f433f86fb1bc61a5c4518a8914fa29e423b8093012202342518d7f0f921f9c1298a8d14b21dec4ce86df18e135fe33e867f1afd378e049809100e201cc6bc4d81974e27044ce44779b022a040bb85a508ee169c3e6807100de01cc02c867d0cfe1a0c7fc8a79098a29f428f890d14d21b5c3b780a1016e027c30e8a550b9629c4536907d0c7e29d26c0c1770b4a024c048807100e619f433f86910d2a35e63ce87c4972306bc5c848778f9a21da69dc1430c3931366268d0314e9347636b907c989b378c5448c4d11462a12626cde3151220ec5468845150219f433f8de697e7029c3e9481b9af229e440d85d717e629a240dcd7914f231348358a691a3a031c69d86d30dde29646c087e11352231c40d90eb203d384e1828946903734ec3698c4d1a3a031c6bc8a790dde29646c087e1133e43ac69d86d3189a34740638d7914f21bbc52c8d810fc2269c62a881b0dd22a048358a691812384c46c8a5d018e28444e790f514aa033401f887d21ee3cc41708a6521de30ca709cc4d20d629a46bc8a791a761ba45408da718121b4c68e80c70dde29646c087e1134e315440d8a5d1422020c8798e1321ea2954068803f0e3e43de16b81f3047143d6047808d06ce0482879c0c71422023c0468083019a035452a871f02421de41b68837080a2992709cd1d018e35e453c8d3b0dde29646c08a11139e21e44578e129b03023c0468d809c2731348358a691af229e469d86e91502369c604881b0dde29643698d1d1422020c3f089a7135631544448e1301a200fc38f877905ae20dc15a82389c272974063808f011a295406d8121030605e41b68e1314c9206e6bc8a791a761ba454086ef14b21b4c68e80c720d629a46268a11011e023404189cf01a6036406b835714aa1f84090899f18122e2c357881b21d6407c6d390f116f9206e1ab81f51902206a878c4130ef220da6d3c6af093d34ee8358a69189a35e453c8d1d018e34ec6d3899f181243c20a8c48d02a143c66bc8a790faa2a2433e90f10d461a9424681e702a3243405e85a720260542878c7d5151231343a9875d14fa2a048758d6e9b4f1f543f08a890dc21b9c5408a590cfa1d746f64d3b811e02346d34d1d9a7643ac2db906b14d2313404980911172231c4df89a91a3a1b84540882f0eda1f143ae8dca9a3b35e453c8c4d011e02343f0834d1a3a371c52a4d3b9a7637cc2d24d3b8d3e35e453c86ef14b21b4c62685af21d616dc46389a90fc20d341b08d3a9b030d341b08d80a1df0fd4419506b9af229e45f9c6ed17e5369e1a681211a3a29526bcc5af20d643ac6bc899f21da43bc6d38a68a1df1abc66a4da78d5a16bc6d386fd09262a044b98775170d35e66bc90ed8ba629d26bcd0eb0b5e41ac6268091011e1f843ea834d151235e453283e908ce21a454087751bd6128c6c58972a0d71ab4049808d00e61b4c36d906b14d143ae3238a749a5b34b453850e98186169a835c4f720d613e2626c84714e92e1620c836300be439c0b08167170a0ecc22e87fd057a313418f50e786c60c82872c3c51589438e38483730fd9438617f83b4a1bf211441750dd958a2bc47968ae8a1b72714444843aa1b30d1c2638344a197216477050bf87ee284c7eacfd5072542e63fe82710e6542ae191831f02da42aa85bc2ff063e42ce1ed83dd00c942c6180868306460c7c35286a702da1524855c2a300c94266185830d132d422e37b8c10a10f0dfc1c08042919b23344e15081859e10bc03e8798a0fb176478d50778d061aa2837c5e70b49418e2a5817100c9057e30b86190ffe062c0af8144a0a70f84413504d8fea0e841f88828a0671cec27e87169f9b20a441687cf0b561a841924f9b8de63e2610686ca9f0b2974006800b001e265a7bac30106061efa7b3cf4f160621245af4f4f907a21545824ef596062bbc7108ad89dbf275452988948e8b014c4c18744998b10345c0832f0eda3312768d08b0c353b2e52a800d001e002c4a74ec39d160cbc19881fd01a62a7a74cc2e110c62722745cb9f163938d616f888e800b00148374e17800a4132628c00518a137e6002907c9aaf00147b34d25800a418a656c005195931660028c589a2b00147cd43eb800a0faa684c0051f0933ee0028f7499cf00147c44ce3800a3b421f6c00507d9322e0028d0898f700147654b97800a2e5a03bc00500ed317e0028d5680eb001403a4037800a00da03cc00500f100e6002803898970014761403b800a00ea510c005144130760028e3497f700146454bbb800a33ea5cdc0051d1526960028d14923700146714813800a312a3adc005183919a600289a48cc300145cd44ad800a2eea032c00500c90e86002875a84f303142d3402b800a09e401587cf0fa2))) (q (q (ReplayFast.packedGroup 6 0x1cdc6fd8a651f9e21cc4128dca9f9f2a344df8a75136a372a6fdcd29137e1cdc6fd8dca8c97192c3bb90de9bf729d442e85af176e01543fa83e91f9d01562d78bb7151a29d4038806f00aa01cc02c8a7d1ade190c31e8a710fee30ec30b882b0a3e0f6400981449a53263453a885d0b1616bc5db86d302221e943d78a890eda37ec7a68d2914f93d36047807100ae1fd43a9872d1f9e1aa40e683d904e537ee53282e114b21bbc6fd8a789c171bec5ee4dc58dca3d326c2c3c5212934de24685aa82231f545428111138f1c0c048808d138d349e0618d2186fa0c8a4e3c1ed1a4125ce0f6893186ee0c7a0d4cd7b013e0aa2088cdc514b206a44988a790da6382c53486e515022a340888a5d1f5e299415a8c3d06ea34da15aca751082382c52c808f00e201bc03985cf0bea179c52a8a6d06b606bc3238973138e130c364876d0fa620bc4e189c51bca222433a8fc7056925ce52c8e0b14d2295401f8a6d02ee29d40378013091a03cc2d58c57015a0fd40878d85199d04460d486d314b224c453c8e0b151a0ca4088808f00e201cc693876d188e1b2c10c80150986179c4b9411182ee29d431e864714da35ec2f387f102220aa2693ca8d14ea210441789bf117225cc2e785f50bce29546ba8a6c92e729640d4893114f2382c53486e515021b4c61e83811a6d24c636e86df08ee2a120d4c1a91b890ad63128a610ffe29c20d4ca5914ea023c7058a691bb629542ef81a90bce29b415a8a790dd624c424b86c90eda25cc2468d2714ba2a343238de79cde2672693c6eb011e1b243b686cd03e229d47058a691bb629542ef803f1aba243404a8a8d1082379c323899d150226fc4e189c51f5e22d44708de5111229940d7835b021e19d411b8d27224d25ce52c81a9056a29e4375808f1262125c364876d0d9a179c5368e0b14d229d403886a7039608648208a811cf62a32498ca5903520ad453c86eb0bce29b453a8e0b14d2376c52a85df007e023c4988a81151a191c4b984d908fe1a9c0ec904114ba0d5476c894d117231544df8237133a30860f88c20a083023c37586a31bb629547d78a6520821ec482bc3690fd941061ad8a75035e023c37586a703b2382c53485df007e05dc36581f1046e16ac4728fd9815a329c087497394ea191c87d493194b206a415a8a790dd6179c5368a751c1629a46ed8a550bbe00fc047807100de01cc42b858b09b624b47078c09131a1e943b68c470d96130c009801501e6086462b83f5199e2a3215ac5e714da29d47058a691bb629542ef803f094625cc540858b12620ad24b9ce0b14d2179c53684a31bb6295404980910df625cc532886b1f5e1fb43e48a5d069a1db40fe80d30d763bee77d897692e7382c5348ddb14aa05dc5468a7506b606bc25185df007e191c82041a994b206a461e8a7912e63704540497394ea382c5348ddb14aa177c01f81770b160ad47078f6d09b611fc4b9906f14d90ad653a858b10ae3f620d4ca591bb629547058a69069a0ad437d8a8103520dec5324fd9931a37ec3d241a994ea162c42b85df007e020c4e781a8856b0d3453a8e0b14d229646ed8a550bbe00fc04189cf1a6e2a0442b858b06f629940d4c1af05c237844c68993132a23847078de5111208e411d8f6d09b619ec33c8443088206a415a828b0a66415a6f3ca751c1629a42c588571bb629542ef81770f4a39ec4c68a6d1c1e3f648374d378126024403880731bce29944358bed1a6d379e5468a7510820d3452c8e0b14d2295401f817700e201bc03981af06d2297489988b3116a3024489911313b23f1c538863d14c21ffc6f3513394ea382c53485df02ee043c08680ad01a635ec5364f1190d63c42898c5d302f924261ef882a87a324241e8512f818616aa896c2710e5931c62e78c7121d144ae10383429d2f0df42f980c31d2d44a6067810ca24f29d404189cf0c5218ac456c87f115a02c2892c333195e08da891c08f00de01cc3e985c70ff61992820cc79116624b4087904109b14486144828d0885447e29b85310cf5447607680aa9f57192c7d5511b85fa417a88cc08f0fa5445e4808c809297252c4df50e18ffe43824b8c1fd12e144560378055222a00441388144a22b01c402b890d028609ca889c84f0c862762888c4790989443e2f88c86a21b191c2ea8ba11b0e3b62885ce0b150944261b98ea4a20f40ec4df51059bb62952881c65119a944063718a58a1ff1ff46e750fd86a60cd271ac2d91c6943ee63c892ca1f3031c62b50f7978e10b287ac0d10cb216da879c36b1c9d43b60a190eb8ffe186a83ec1e7064941ae37285b3807e0d6c2d94e038ffa1caa700c47f1991379e047861b1c061f4a6f1c1d9046d0f2e1e5843a8aab15542b187a49af31dc45ea4d1b8a36185a5bac6ef16e931362018ba0985f069433a447b88f6131211fc47b0995056e144843a82a30d2c11f8344811f378c54486810d06243405e808f0d2237bc2d5408f82a2023c0ad8a850d061a0448680bd0cfa29e433f8a7d1bc62a246268091011a379c6bc8a810ede1f844d38933174e1ad435b849703e238045348c2f14da2edc2d585a714ea11fc34c85e90b16093452a8f6d14b105460ad8a850d06378c54485cf18e205442d2408f82b62a143418681121a02f433e87d1069a023c1918a5503da346a700c093011a124c2794d798126) (ReplayFast.packedGroup 6 0x29d402a8a6510b6023c038806f00e62f54417883114c2190c2018a711c3a2972041c317150a271c52c86df14f20c5c5428057226a023c37d86a503ce271c0d48a89151a05dc02a8a65010613340388073091a243405e8d7b0b4e130c15a82190d990c5e6e581a9951a10e453a805514ca015c4518a8510c244d4041808f00e201bc03983170352267c6048def10560f7c5308fff17aa18f4321876d14e2185c61d8d2f08ea4454396431780ae228c5429135011e0c5a21cca7500aa299402b88a3150a218489a808f00e201bc03987f70ff22a345388a610c863ffc4df8c9303520c5e36986e71bda29620d4ca7500aa299443085dd00ae44d404787e106ba040c52c405780aa299404184cd14ea01bc0398a81151a304c0d48a8500ae29e465086d70eea0c5c54487f7136a19944df8d93185a41745364317951a06a4542805714f22a043ba8c1314ea0154532886300e201bc0398dc914fa1fec3fe8a7114c2190c3128d17138637946ed8f5514a906a66098a8d14ea2a042c5805514ca17743708dcb14ea218c038806f00e61fd43fb89b514fa29c44df89c113861dc43218c9316de37943f087ad087219e202bcc130106123402b8055099a023c038806f00e605dc37586a5062e21c43fa87f70f32199462386cb0986072c0d4890c862f0c5c02b808f0dd61a940bb8083091a2a3402a8a65099a01c4039882d0fd63d2c54484c3139e1b344e382b504310c5e02b808f0dd61a94609805511da0c5c3f648ed902a21c2464c4a309aa2e1c4964835a20a2a1202cc1a711d9015e5408057150a1b847e78a7d0e6e29d42c5805514ca2a34464877114da36d4603405780ae01647e7876b106a2044609c083091a023c6f848359f9e01c4039879914fa020c34d873714ea2a042c584cd091a304a02ac083099a29d4038805700e6016402a8d2d106a1cdc89a8fcf0d362a043b58a7d0f32162c4338c139e9629b426188c9188e1b5c53c483580aa024c04888350df621ac3e5483581062a3402a817708fe29d4038806f00e62a04681858b186229f43b88dc91512219c6a28df30fee3a4c7788a7114b2295432186e50bbe20d46098f6c9b931ce40884c319a5a023c038805700e630c43cd8dc90f9e1cb40ea890d061a09ca6e4c083099a01cc0388c31151a29e454087750dae328453a858b1a0601bc88c87fb0fea29c45448643105e26fc4e18d931bca30b46948a6d0b9e448a618c0591a5a0154047807100ae01cc37586a51baa004461889a30fa6372413987fb0eda14743974df390ce20926e4c08f1b921f4c3fa8a889bab079c4864dc994ea2a042c58d03151a01540bb808f00e201bc03987d30ff629c43328625035229b42e8899d19823402696c48d0105309e3758bfe80ab2a14041805700b22a3402a86a1226a3f3c5408a7d0ed61b843b883e9180e12341a68c31063d01565428a8d14ea211c2ee80830faa2a241f48def091a20b4618886915021b8402a89bf192644dc3f08a59069a309a694c6430c4a19c202ac3e9201e29d453e8055227229b2603ca750bba1cdc89a8a810b1621743d28535980e1f82041c53514da020c53a808f0d461cdc89a8fcf150229f46948a8510ba1b846968a791ac6372452c89a716de406a696c08f01061a8c89a8a811a522a143708a7510ba162c7e78a7d0e6e14d4536876f0f4a41044c64d2994ea023c04186a3226a2a042c5805700b23f3c3b58a7d0e6e14d45db8d2914f21b5c540876f14ea01c40378073151a340c3d2898b131225ec60487171ade13ec31e86431a5934a602b8059011e020c35191351f9e1dac54087370d4e076429a8a6d14ea358c4118a5914ca1b941708d47131a23845088a55110b17bc4424a11807e0d6c11d4535810629d4047853514f21a8c39b91351f9e2a0453e858b1ac6296437288c8939f023c03980150396130c36648c9950229d45468d030ee2375489c4535810629d404786a30e6e44d47e78a8114fa162c36b876f2122364c4c6912681071b4c6948a6d1be62a1437d87030dd62a0452c8a79151a128c53a858b0ba2284404189cf1096191c3ba8b8712be26244968fed0cf21eb43d284db09aa0b5c17082dd0a6a00fc113887b0d7623245d3817b138220da6f9cd2914da13343ec8a8d103617e46f9912ea2772a3489cc6471add44de3f0834d06ba0d841ab8a6514aa29741f482fd20f1406e53a8dc515193f3e39b87531f9d350632385bb17be333a694c08f1a522a0437d86ff0dd22a1452c91351a820d341b0835714aa297417e80e71bf61aa40e590d89a8334a454091350df61ba453c86ff14b21b4c04780710d52079c10d8d410b5e2edc8974dfb85fa039c1b383469a83023c89a86a903b229d454285dd14aa00fc6a081fd1bf629726a0d1350126024411b88dd18aa2f044d387e1107635043e34dfb94aa00fc5428a750bba16bc5db913714ca21840d78dfb1352329c80d810ea26f0bf401f8a750bba0d8c1a38343018e0fd454688470fc2269c4cf89a918aa24cc6048ca7046e20c4419810d0d6619b426d51358e6e1d747e751279a061e92694c5af176e34a48378a849a531b4c69490419926372653a885d0bba37ec53287e1069a16bc5db808f1b92169452e85e905fa29541b08a5903da1aa418f873707d23f3e0888a889bf736d43f04d298fb21e7c2d78bb71a52)) (q (ReplayFast.packedGroup 6 0x1dec34b5155817e0c828a9c20f068d45461f383e500c9453e0608064a29b186c30b813b0a2601928a5c37506e6010a744c7fd07c23a22385c70b0be20dcc3f8514986ca0bf4855513da27a2a541a98a90a27b0d7c1ac8ac6934b269489e9147904e209431b8004a28b0a5413b513f90c644fa76aced5105d36a63bd8da91a85450e4338be4a2830e4c12a872ca27f0b84813513d8ec60012785c6cb1e161b3289dc1e70d5109b6136800ca2730d8c76d513780fe3b3436886cb0dda130a1eac3d707aa019289ac6ed012144ce1f183e100c9449e414882507c63142891c4fd111d44666288ecea1a30c7c6d8832482b70a340ad428b85164342831c34f03ea320202ac05520c5421e02a9086a157015485550b780aa42da858c0552161001602a800498a301546284df980aa37e2692c0551a4932b602a8cac98b3015462c4d1580aa345265cc0551971342602a8d0899cf01546734ce380aa338a1f6c05507d9322e02a8c8a98f7015463d4b9780aa2e5a006c0550019002e02a800a801f01540074c1d80aa30725fdc05517f52eee02a8bba973701545cd49a580aa269248dc0551235204e02a88128eb701543ad466980aa19a2330c0550cc12efe02a8bbe895b0154256404380aa010a022c05500892ee602a8bb880cb015403243a180aa0e82658c3bb076a06546584d8986e2362288ac0550c6218b403251118c7e3352885c0c302d6169a882c35f0bb61f82880c7f71669430e340868312b942e615083249f6701540078fb2a16715d42bc8d60a1231fec395507180aa30743b550598a92152c2d5504d80aa07b46f686a70a9242aa820cb5908062bfa816cbc11bb5406e56781fd166d3fb620183309c7f1dd436b8e3e9f9f01548594fc7853e3f0e0b883f29f830a8c150832689df015437a84f309de17dc0214fb580aa003c7da4a8980aa0d1c3668a890d953efe0f683229f3705946094f8d9f1a21444298b3a9f1b2cf442b8b5490ab214442a8afe9ecf17247a6c09f01e13d26250857f09b529363e886cd149a3d0616682189e13174466a4ed59b2a1ada764c7330e560b241394e9d80aa0034005800f12393a6e16382729aaf01543198635000a355a70bc055209a20926f9cf6716b537c656e884915d90fae02a886707d537be02a849319121a8c3538a3d0a960a840324de992ea231c2e8864719a9376e0fe86df0d711fce1c2886b0fe537566d685ba9b9715bc23c851c9b93005428b827484070894155820297b71be45ed4db581da0d2a6c7c1e11d99362e03d807f0986361600980f29827064c6094d458dd21b2a698c6ed0d9534b609d83ba9a1733046674d0381d601d267dc5671f8533b6206833681bb037403a4cd796de1e9a105c20b1a1532fe0d3900298e3085c3654c4d8aea01ca61dc0d320e930c629e851e982702940a24c0786a20fdc52c4bb780aa002c70b4b8784160d0a0dec1bb037a059c020811e951b0154006800f00162612544c19917712a16166807180aa01c2540c351189929562f08a5494fb212c89c4a39861228e253cc05502c2019253ac03320e129b60188f408d2f1b6c34b4a698ede3472532c84f205929864278fbe94bb216c7e34a5990b63f020d8c087036127e64fc8f4894ab0d7c6f44a0790b23612219c75f08650f3642f83cc890311bc24049cf8af23b224e3c6e71da926d636b9090921b1e447cd41878116061a109c6890425228e34690b8906b1fec74d436b86d6430a411c6811e11206e1628f8c88ef15bc8884439839a3a7218bc0a520b105de02a800d0016003c4a0411180aa0034005800f13310246676808c811f0294503408d80aa002c007800d1441020e55f820f168d01ce02a8cbe80e3003467d406f86ea403202bc4930b5501560378057150a01cc52c805506ba299202aca8d00ae2a1402a8a6900e629640388a6d00de0d8452a85f3103501ce037834d00aa29a4048808d03da1c14129407180ae2a14037805514d20d5c1b08a5d14aa17b46c7406f80aa29a4038806f14ca208c5448701022101c60378a65010601545348a75150a023c36986fd150221743f0899f18122a1402a8a690dda29e453a86fd150221740388073151a1e6c3ba8177087229b489c899d14fa2a246f78f4c811f2a1402a8a69151a124c53a843914da191c4238083011e1a8c18b91351f9e1f845408e9114f910e62d78bb700aa407453441a9881a0cba037c08300aa29a453a806f137e324c0d48057150a21843f08493062f023c35186a7226a07b48808a80835301545348a750da61c0454288610fc101be041806e82ef01546c5411182221cdc02a8a69011e3392041c05514d2020c885409386d2335a041ca750bc231c452a406f80ae2a146e5805514d2124c53a8a8510c210c40478def00de1a8c36987050dfa44bc3f08a59150229544d582e1035e222422183bf10e620b2037c05514d2124c6f7901914da29d443091351f9e2a0489d8a7c80af11dc02aca75011e024c048805514ca015c89a81a915120c5c54286fb0d4a1f140ec876d151a020c0378a5d138e0da417e8a590fe2173c0bb81af06b600fc15a89bf133a34c215ac8b511c204344f3823682ef0c5c41a406f80aa299418b8a85138e29641a7806f137e22d453a8ddb14aa06bc01f913280df06a45448317150a015c89a8a8d0122024c37d87c50eda) (ReplayFast.packedGroup 6 0x1a7c24a9286a513002c76e52878ff648b4215921b085d4a160ca861a89c313843ff869123960ea43e94edd9dba2612941c997130a25644aa80171276250441f9281a49249fe6ca8bd6a0b70b8442c876f0e72416a93dc7ff1746498430b5267801615c469dc7ff1a75138624a848d09c2499c34f921324f610bc03b927da2a236de1818db6a4f7125427092798d3e486e17e921aa4ef2d4456c8b491e5a2b0286ecae721ba2ab293ac7990119476620f865b23b149ce573877515d549c660986189d172b2c7458ab2a4df2cec59b8b39159e492455b5251a2a20c92910c39515d913862709267085601fc90984270d22123403b80bd0b4e0c243e986130156170433351a3964247ac2de4e3f894638fa60dc0b901551386933842b00fe34bc90982c105960b3c213869107ea1b4c30b86190f9e1fdc91285a7091a124c2e7925100ee37cc0528347069a306c1b391a309c21b4493687e10faa267c5a8922116bd49b65ae8b4f16262c8c5a38bd7094636546a8401d803a27528d1cdf30b9e11fc36985cd23ca125c93687e1134e24cc3ea91a3162949b65808b13167a2afc5aa8aa5007e44fc84f84d8a4d72d4c39c8b58a4d32bd45798afb136a2bfa933c07d1a5e48aa932cafd17ae2bea054c7d30c36185c0549260a4c71dec41c52619a5e11d403c525fa332172a92ec2fd0645495692a8618a3b3002c546d1d91519496e4358bf4a4b317242e38bb701da12ec01d5257817a03ca270c4e124a5495691285a6a46748cc7ff523780fa48da929c473098549466bd85f50fd20d1c05280f2a49f2d443bd8b48a3cb13ac3e387e310dd477e8ef91e4a49b0df419044eb89d615042ca4c5f9896317a925c00b002d49260fe8b94a48f211c59d524585fa33ba921cb59168221745ae522581424892920d1e916be2d5c4258b3ea47f018403183f2a47b2d7c5ab884d160548ee0f182a4a427484c91b800d058e01cc341869f0602075a91cc5bf098548de0ce81950c3618643fd8d2ea46b21c43f752298f9a48a2919cf1d14c948869108b48a4633654796522f906620c48fb877523f148b616782c70e5948ae0ce81950c3148a63e781d6a44f0c1c90d80c503c60192912c1610289484e03e921300fe10bc183842b0d3e125490d522396c22c4c59185d11679485e9028b5d242e2d7a910cc0917ad42ce183807f00fa004441a82150fa6075c859827700be051430c856f0ae6357a90fcb5f16a236a45a4521da0362ada90dd15124330d8c18f521790a62d0290ac7d516b9484e3ff921186162eba224c44d08921f1a902d20f240a2d6a907c83d108e2cfa906c37920f137ce7a78df29f5b3eb45a7520b962a2c9434b8b50a4132d74903c7d516bd48164208b3ca4070bdc43787c6a40307f46d451f3962a47cc5ab51ff86fe0c7a8fecb5f23f72c943238b3ea3f32cdc3238b1ca3ef2d645908647167547d65a58afb166e2c7455c8b43153e29f478e913ea3e72d7c5928b51167e2d246f489b4a3e32c845ac8b45169a47ac8f7c77b1bd547b65ac8b451b522d328f5cb4509462c428f4d1e716b2210459d51e7907e215c5a051e596b2210c57f51e39646191c59e4fbd96823ef45ae51e18d121f4a8efc85910ae2be28eecac915aa2b4c5688e2f159d476e7c68b5716b6217459f51d98faa3eca8ebc7d51519475617f87ff0e5a1d3c5cd8d2d9f9e34b2398c6311af51cbe39887cd0e5d346e0918ea5008d31ee3fe8c7a88171fec68d44098812102c5bd51d383da0ddc19351d18cfa172c2e4857508f506160d28675030a04328e7c1fb0efa1ada145c00d0515435e17f90d6a39b25246ba51cb9da234bc30e51c9a2be0c928e3c78b0f1a2eda8e2c7c70f820af414886ff05ed3d3e7a78b0110862d72241c48309e614e423e51c380ca45448aa51c18a8e45428dfc6ff209946f631f85d30b6946ee3e98301060600ea8dcc7d1064546de33e86c90da21bbc10c51b581d617328d9c47f1ac546c61818301233138065b789330f4a380426a51af8bd243a28d6c5e91a8e030c2d38547183a00148d5c1e9064d351e06190ce997f32fc220453590be177429a8d46a35319f437786ca971f04a45c74f3590be0d7479a51a78596086289ac67d2269469633e86ed1bdd468e56091a1954e2d5c7588b3ea33f0c1c03a519d8c4216928cdc6f909662e0a8ccc4bf00752dd633e8b74a32f03bc210834aa31b1304210841f2319465620c83b6a3270b043e348ad82ce06e20aecb1715521e844d48de5194e173c5458a0d168206bc52a810f0a5e0574456428b8016003c4ac423b85160b6c11d519181da17328c7c42100e60bf41b1841f176e0d1a8c6c00d22fd462e3ca8793176d46263c78791176d461e3e487c1053a0bda8c2cbfb0f89460e28d8ec8a3030bf41b28e4ea2ff12fc260800b007545f6007800b001a266a8bdc2fd06ca454a66bc73919ad45e610b8d090b99400633a90010c0945de3718ab8992317843718c91227d0bee128824f05320bea8bac2fd06ca2e1a8b9c361007e1f84654810aa2e30d8401f8c350fc145be14c82f8a2db15a4261516b8bf2169a8b4c2f71c6d459e0f38322a2cb05c42d5516383de42ac3544c9199221f828b0cb4b1ac62b0a8afc303060225628aec7cf0c3a185c0cb8666a2b71dd46f55159857e0be2853c781214d455e1b68c688d2f))))) (q (q (q (ReplayFast.packedGroup 6 0xdc18390b31a5e49d476682130b8a170c92a459b9852339c93a9213069515ee19d869f151a27ec2bd92c523964894840457b86761a4434f8a8d13f6124c24a870d0b3615ec30990b300f24b4c06f916a8c2734bc333927522ba186410b9137014b029401b457b9a1a30a493a921300f20d2c3e980bd0d8a1b0c05586150c2615ea976cbe9132530a6686821700ee0c241a549fb951a1b4c03e8d2f1ac227ec37e86e90dfe131461492ed242e488c9048c6f25e53e2e7c58af0a5db125434f921b0dd201f46978d6106763f743e7834b068a0d340f886fd0da637cc911920925e249b657692ed24d94bc63f089a7133e2e9c60492b91a864762976c3fd16014ab657383fd15f527ee546807d1a5e358419d86d323b6124c7ee89fb0dde13149568c2923f7482497987d523e535860cd92f093f72a3403e8d2f06763f743e78493092a1a7c348870d13f6486c1f0865d0c3204d409f819300ca01d42e686c510da4bb414a81d687c3124c8ed86d3244648241f08c6f8faa358459f8b252552267c3238c6e93f70cec54684930e1a01f46978fdd092a01ec3cc86d313f647ec32e8619026a04fc0c9806500ea17342e486c50b42078a97ac40315b947ee97a92f724121f548fd52f7a3c62d7297ad22323b6482475a89bf138a324c4448d6115da2afc5ad8b551602281c56b4d618faa1f84560835715b127ee3e7807d1ac2130c36289fa9ac31f3c6b0813f01d202f405552f395da4aac93652f183261862977d2cf105d4bb67ee87cf0c3204d409f818b00ca01d4231829103ad4bae6b78aeaa3b31f545a44d4f9a9e2f5457791d915c905ce0b98064a5d3489480a8e62848f27bc123846280331fec28c80189eff3dfc57f52e782223a747ff828aa5cb0bf41b2831e9bfb12548a84c7f82c637f2546c7fb0d2231fc18083031a3601e403b8a8ca5c72cdc6168b0aa5c32c746ba8a9ea5bf2c7c6ba8aa0a5bb2c445518ad523d63902144c7ad05121e92745cae115962bd41fb8e8aa5b72b2466a8ad0a5b32ce45ca8b369def3bdc53952d795da2afc5a38b551602419c56b4213811a084c51052d58a260012969c09f006d4b4639582c90e654b3e966877515aa3acc57552cd95ce3acc56852cb80f61e6a964c13f00e9467e184919ea58f07a418f52c5a55a1f3c1b28343047a081c01c809f21014b0e2b98d2e83c71f3c3e681e303ae0a541924d618f9a358451052c195ba100c5624d4f960a2bd46a78af8a57f172c3e980ed0d1a00da95ec6172566187295dcb251692335458a52b9963e2ce494f8ccea56f0d141a1803704222eda95acf1d14c14ace0cb9224a5632a642eb8a96a55f304c30e52ad8f9e0542955c40d15ad4aa6577840d15b14a9e5778b4916a22b643bd8b80a54b18646098150a5472bbc1fe8b02a5431dec5ea529f95d20ff457e529d87160c8294ac00b02894a3694588311b2a4a32945d28b0eea1dc45a1528d906227045b787ad168a2c446168b20a5172d143bd8b4ca5130dec19052818ffe1e5a42fcb5710be2c0a1f0cb4f16262d545918b3d16b61dc439c8e7a873706741f0433b8736168c19d85470d3e498617f928a885f394439985190f350f8e5ae8b4f157e2d1c5aa928115ad0cee1cd869106761fec916842f0ff600541f189cf033a003a217c33b0ff61a44916842f0ff637d28ecc99d15c110be2178d1b8fa63a34181807487c71fec009851b07c50cee246833a867f0cfc2758b3b109a2be2275c84b109e2bfa19fcb4116b2218c582433b867606741cd860b0d3e1a4424985a30b3a13ac375833f0cce48dc1b4925c867f067432d87d3098a172c19f8d13084e0e1c7af84511a3513ae1cd833b033a1a7c2a384eb0cce01fc91b921b085513ae944839b0c5e168c249833b0d3e151c32d84eb24c2067494691d924fa11141808077085d4a261cd833b033a182c94486671bee48da944c6e907360cec0ce860b0d22196c0399275059e46ec368523d86020c0c625433b891a0cea1d3d1df247905be0b7817106490cee34f839b0a8e1b4c2d1859d0c5e0e9c19d86eb0e064a2494a8426a5131a7c90d92888677168c249869f0a8e0cec930c70d21024a64213523780fa48da840c36524b90cee2d1869f0d22151c19d8427210249f4222830114410cee2d1869f0d2244546fb82fd24ba183c1928339067602ac14a9229253e25721d3c39b0b461a7c34885470da61ba437d929d084e49f422283a70f9e0c04930529d8a8e486c3179217092616742d183f5253a171c936929fa22a18bc17e925d064a0ce419d82951bea48a430787d50156261294ec4c500fa15a4946529b95c2034c5495299a2a2474a94ac3f5088a4a54180928299230d7c648485990aa2d5442c8b00a52f0d9c92e5261a4c2187a94ac30308894a4e0cc819500ea0c240555291a2a20c82947d151064d4a36215886f23270b3c8c95289a4ce109a943d287167e213c58152879086210457c526790e2319a91bc07f085d3a665778b3f15b22c0c5a48b571d322b02909c307061201e2270cb3f0ba62c921f1c3a70c3d0f8603e81951a5e187a1d4c8671ebd0e9e0b2819502890e6e90984e10ff64a1c348922d0736123491b83a924ce01e494486fb0dd61e6c72883a713450ea63fd861b0752268a1cdd00f07c20f8c1cd80650a761cca945cfcf06494a1e91b84e10d22) (q (ReplayFast.packedGroup 6 0x2764569528f9fba0064968800ea4fb37a46164e058dd61e6a308c7d10ffe184470243a58ffe18741d28732a4eb4a2c417527195a6100c57e520786164782738cd6f0ee239c2901c26703ad47265a2883f169545765ab877116bd41068208ad4a0ff2bec2018ad09de74b6c565408d811a1ffc17f89989d570bfc1e9920c9d331254930479d8f3a480a71ed0911ac34b443cd4d0b9ac203ca64ac07f1d5531fe10b834284574b4c86c408d811a1fdc317915c815347ac590408d811a1c0438186eb0df61a7c3488495015216742d1822a9337103464a8b8084571b4c115837b251d08ae920887118ce221c3f7834d0456253c7ba87d3064a182c1df905d0b923a6424b80c718de4a2c4b48aad15ce2b7456281fd080638f24b4d28b1c9626fc4e08d9716de3c3c8ee494fa482342c8f948c9a1662d7a2cdd2bd239634bc19dc07d244902a624a808d0e021c0c375869f01520dec93e921b22a20c9c18f80c322be3dd4180891d12a6250449d899b132e253c4b484a3081a0d5488640a9811a1bac37d869f0d22166c05488c918fe1f3c90387010dd6169c87480c51de60cec32e865b1e9a13142e54ef38df61c0487486eb074e1c0c369907e9ba32bf45698b431de62aea63fc69f23963f7495e899918fe169c3f4832691931fec96880191ba102a604686910d3e1bec37587010b361c0c3698477119234bc2b880a920ba4724903c5a10fd20c8a8e4c3a721d241fe43891f30fde0d34685cc6f2516353c4df89c1138a365c6c98b6f11123a2c93790dd23ba38fc75d8ba11d8131be5788b4b16b22b0c582906715b5266634887d291930e9c115c7fb1b223a34115459b86d249742d09266867749c42e442d1961e4924558424795f60fdc568422b9276247400b8997133225048338984811b091c31782470b3a151c34f869104561ba437686ef0b464454046921316262d5459e858b16ba2bb48ed862116020ff40f1923d064a0c8c3e982950ff649d42cd41e3967a488c5918d0b1a01023611586e9048e1bb42d186ef0b3a151c34f869106761b4c04691db240e454490d922318de4722046d1150dda1ba431088c9247a0c943e9829b052a182c2e485c70d8a1b0426082d103c62884075808c9193476c90487d5164a2d5c59f8b1516064a8c3238d0b20fd08ae90b82470b3a151c34f869108fe1b4c46486fd0dfe168c88a822b15da2d1c5ae8abf24262c041fe9255247a0c94191829524ea2b5c0fe8e2311fa2e9c35b876d1ca2350c5a75275a47a37d430585c901da0cf40eb895ca4ab2cf45898b5d24462c8c97b8ccf17be3352909d27d24a20c044ae422ba22a08ac90487d5247a481c5778b4915822cfc58a8b0325460c942ee835d052a1f844cf8c0917aa2f5c3b68e5116a1481e91e92508457488c90487d516922c945608b3f162a128c32392bb129a231c4998ba71352136435c822b0fc12326123859d0a8e1a7c23f86d3240e2bb45ad8b4716ba2d543ba84930e1a2c4c2d18b3d0b16232494c9081247a2c0472583231a420f144e2834d154a222453048c99626488c4648b22a40f091c2a3869f09261c342d1929924121f548408b4916ae2c0c59f8b1525462b642ee8353135947ee3ba8bd49c4707f471151e58606257242fc0e3176d215642a885ea2d7095485f515d905612540024247848e12543fb8a8d800a20aa34bcfff1efe20ba123c6d3151a091c37486ff0d2e485c9049047242e482489bc7d5216749dc6ca92a6a08f2bb45a78abf168e2b5c3bd8edd9e5a36545c04697951a1a5c34f82470dd21bfc90b84950da6486c9048edd15da2d3c55f8b5b168e2cf4580877b17aa26fc4e28d931112350c53281f11bf62a9276ec6d3151a091c37e86ff0d2e1a7c24a921b2412485c8d78a311dba1f843ea8b0306ba2b0276ec4950d3e486c37f86e9134e267c4d58ba71812222471f8edd208e2b9c5a48ab915f6299454f50478d2237d424a869f24360bf4369877b1aa2350c417849703e218f42e385cd2322168401b81e303ae09dc164807f057a479276ecb3715ca4a8457c4e3f95d22d4459c8afd157629945504697848e1ba437e8a8d0d3e1b4c24a921b242e1a5c9368b5c8d2f48243ea8b3f16922c9458a8b510c8e1a5a4fdd2b1208e176c583493195be0ff457943e190660f8494f457b80e22edc1a443e18ef64ab2123c9fb151a0cec2bd8493048e0f8230ac5750989091e4368615092a1a7c8a88e3f048e24c497487cf239538fe30a91db0d3e1a4436992091c7e2bb45a78b1316b62d5456b8b3d0b163b363b88ecc9c7f125493e91af14623b5c07887e1133e3024614863d01522efc2e44615a3b61a7c34886d31c7e1bbc904928b0c2a3ae45768b4f16262d6c5aa8ad7167a162c766c7391c853ae68d7913d14621f8230ad28b0c2938fe8ed86d30b36481c8d7838b227a28c43f0899f18123ad431e80a9064616847b34ce78646114c1924615934e267c5b78c09254e392c41892f523b90f8624991db0da618541f04931a2a224c2054c7cf060202a2614ceb925d62ba230ac6ef23f5184e3ea8b5716922c9458a92a91c7d166e8ed8aed169e2afc5ad8b5d16aa2c0456b877117aa3c7450343e395da4aac1f1457b93f62a34348833b0af6124c2cd870d0c2603b401b8307258a1f4a309c151060e0c2476e459b8d3e1a4419d859b01da) (ReplayFast.packedGroup 6 0x203c38b862109f64af2990c9b513ee2c8a861d0b30c262d545ad8b4f0e722d1c9168775150628148ed92ab0da61c3455f9333167a2a948618b2325ee2f4c4ce8e731b5237ac4df82d703ee22e487a85b7019a29d2861cdf50bca2dc4861522d8c2642cc5aa920b23b64aac990870503da48b433f8f6f0d524cbc6fc522d96262bb45a3877515ae2e044e08b6f24594c863098ad7168e42cc5aa87750da6482c57691db170226fc6c98d9d157d184e90590b323b64aac369861305fa1f5499b870503da42041b28b15017a030c6928aa726421e841af8b03243618b495e853f0a1e1aa43418984a66f1f54859861323b64aac369870d167e4ccc9989321266b19fc6fa53338be62daa998caa70bc227ba990cb4916ae1dd44d3899f174e302435a9275092e18f499091fc98bf173c6fa933123a21a0434180ed18bd34960f6867f1a4a1aa2995c0df006d2f4e2e78b6b145108ae17e86a906461a04341822a93ef37d45e991908c2742cc8ed920b25561b4c3ea8b4915de2d5c56c8775170226fc6c98c930d6e07f456087050c262c546a38aa706b21e822afc69d0eaa42aa2aac0bf064d10be2aa855f131a364c6a8421193ee4cac108842ea663173c7a18a30a1674aac859874b0cfe1aa40f7920b03ce3b242898065265f031488e4591978625142c8532b83a227da156c1fb055942ce90b90b28b23136426d852d0b2142ce904920b0dfa1bfc369932b16922d6c5a88b1521664c9c1a6836306ce4a8c5538bd7265b302c3d0532ba4161bf437f86d3208e1f545898aed168e2d3c3bd8abf1506281436993271bea0d341b1836721862c04552809517aa0f141fe89bf138a364c44493191a8610f4250849d034629b2993c2fd1bea1a043418693045646e2990d1911be9411e3ea9046a5571a6c04650398b1640e2820c833105e41043ba907ea4170bfc29c868f0fa546569458830a20f18f48ed8b5516ba2d3c6b789c116de4c9a848c305232938f688a8ed09aff4aac5ae4ba3a22a186a5b1cb1509462c9253cc4250846003229cc5390c5e242249ed107105d22061868d7e8a732e6429c479d8a3611f484885771c7914e6904879d23b6023436985fb251614e4440863d24ea26fc4de89c11b2625ec5b78a79140a291c5a38b5516b62d3c86193191b521ce404a87170e321e942a8852708de14140e3893c94f31a4c34186810faa261405e92610c5a16aa440c8812656430a440c6830d021f5499589848a731e7494591db071a023436985fb0d5207b429c863d24ea26fc4de89c11b26324c4bd8b6f14f22d1c55f8b5516b62d3c98c90250e7239c438b87190f4a098c2a8852708de220253cc79d011a1aa40f6870d03de476c36991150b5640640618b6313dd14e604686a903ce07bc3ce85391746257488a920a8a7307b438681e703de4a2c8ed86d314f20fd441889bf19262e8c29c89ef0186447688a85aa97470bfc0a19321174514e62e791150c36185c09d80650a1e14e401d803509e129e60f381ef05fe44743ea91150b56261430d86170a1e29e2993cb4716262d54916cb5b169e38bc59e520b8c36185c09d850f00c944760a19329174542ee1bc91c29f67002c7d9479d97321e7284cc305213139d69168e748f3b48243ce863d0dfa1b4c85d911d168e2c4c5a78b230ef630b45d389c1242e20ba88ec63d23b21f5490550bb8f3a18f437e86ff011a1b4c90b82ff1a8e28c485d8b47157e2d3c6d481fd15ae4c740a180bd223942ee6a3863d13de267c604882f21761dec8ec50bb8faa2d424f7c7e10faa2b041b08aa68f3b482437e808d0f3a4cac5fe911503de1aa44f790c297fb16942d580c30bf127be88a81ef0d521a0434190ba8f3b1bf4046932b13de2ff430d86170b561e74993532b85fe00440a18ba3017a4c84316932383de49825fec9ef0c36185c2d5847726461aa40f781e714f2143c4a049ef85fe18b488a8fcf03de0c94354859f26551e7690b86fd011a351c51886d317fa1bfc76b87e10f3a2c3c55d8ad3154207f48b881d90d521a043418955174602f431692608f3b267c60489a7174e0bfc90b86d31aa22f5c24b83f50f3a00440a18ba320d24c823cec08d1a8e1bfc99186a903de445430d86170b5604ec731879d06360c744f7532ba63617225fece1d0d021a0c5fe9191a3224c8a994d06922290b9644c88f305c94c9e86186a903de079c53c850f12b94c9655b8b391e5a2b3a991d31b0b991e760f781e700ca142c287853900ee1e72990c61f0a7a3f3c98fcdcf07760b1c13a531da1861f4a5fec47717fa00ea98dc6810d0600da98ccb471aa22d3a98bc58b160d4c5675d8f8aa6272ba45788ae715ba38b4562531195662c746ce8acaa58b498417f829325894c3e58785dd16714c3617983d505494c2e5a58ac316a62c1456d8af124922ea471151ed957a2d1456a81fd23d9375661684a31ba94c2623187e508b94c1e17f9068a60b2b7c5588b0d1592388c579530385920b143685247a486211492353018bea43a297fc37b063d49a69348afca5fb1fec94752fba50e2d7c5a0885b16094be6417877b25414bc63fd92d087c30f8441752eba5d22d74580884f16794ba69748849108e2be2974cb4110c22c12962cfcf07694ac641992a11ade4102955cad708062c02046c48d01192d9e5b392a786a60d5c55752a195fa))) (q (q (ReplayFast.packedGroup 6 0x29dc7da8a66a52b18349944d59a52a003c6ac42e3807e0b8a95bc38308c94a3e345851b251d4a9602f932e81c3038401b526da57a16aa91dc9bf1b2e2a0248cc91917ad48b643c8186910309ac440520b8336199a901c29f05360922392c13b0e4a347a70bc59709e1355e3fb8d571c2d47ee7e09114a3832cfc2f08aa68bdb17b46a391c1090a48f28e0cd471f8a470490651e384e2075a0b4cb57160647ec577416782ce05a4190518390d220b423381b71235228e3a788a2a2930c2c901513786160eea895c2c7076d41860079060a20f2c1c3238b0aa08f0c1c8954fb58116021453584a309b53ae61b28ad69c4f0f6c0f482ff063d34b63fd80150d16460a4f9c68b0a3627ca451c513114528e63fd8a389a3f0bfc69680649a2b00144144cd786b629825cbc68d06162e5a5e9c78309521ad251cd1152299282e134923a87c70bfc7e783e292bb021c04484408b0f002c7da43e38ff60edc1da813b07c516061b182fd096a12c48c78a39256d14e63458a0a87c709ac03243cb806600c435c415185b60f2a06fc0df0fee0544904423b818e30ca0ffc0c70219054606f87f7242e037c3fb87ff0ff61f3c3e692ab0da608ec5a38b5b169e2bb43bd853916aa1ce40a88705157e0f8c0ff8b0106c625049999115154a40642d591e317a602b493a8e711b5226fc112822703e222d408580c7068d07fe5ea82e119ae27020a8c0df0fee08ec5ad87fb169e14e45aa87390ffe1f3c3e692ab0da617ec386910703da1aa40ff836525ca4204334914912820f9c02a853f0c32304c912842102a107fe5898b47169e1dec5768a47140a1f349798ad71702390c4df89bd0b02161c6c9897b26321adc0ff87190e2e125c24e81f104aa13ec28285cd245211f449f8037012a000a29cc0df0ffe08ec3fb87fb0f9e1f3495586d30dfe1bf455f85391a2a0d8c4a08edb222a430c2d5806519c6030c0f390d912ba304c28788230c3217146854d15968e1fec5a7877b0ffe2bb43fb8b5b160249b45ea89bf138a364c44486b703e237ec5528a65167914e68238b5a8477037c3fb87ff0ff61f3c3e692ab0da608ec29c928b1a2a1c141bb81ed12821aa4191831f0ed6015439b816d0a7e347c71389c116de1f545ab8b150f4a162c59f4e278ffe1fec3e7919524ea0fd431e92a49a3f4a2c3ea8aef16ae2c5456c8e27167d345629c823b01be1fdc3ff87fb0f9e1f3495586d30e1a44dc1b189410faa4ccc88a8b3f20324cc48fe899f181249d229cc23b01be1fdc3ff87fb0f9e1f3495586d30dfe1f5489b924f06c614e44a091150b4a16ac2e780c313dd32468c783449283018c8b145398ff61ffc3fb913706c6269c4cf8ba7181220c41fa91d90f9e347c1a1423b81be1fdc3ff87fb0f9a4aac369823b251614e438281ed0d521cdc3348941137e27046c98c9316de1f545a48b5116062d5c58a8ad91b761e941a984cf0fc119a68a4923f25c914e63fb87ff25561c3429c87d526664a8c5818ac1167e3244553461386ba0d7c54745398faa2d5a11dc0df0f9a4aac36986ff04761aa43b0932f17f508ee3fb87ff0ff607bc3ea911516922d449518b03158216945eb835d0423173c40b40df81be482c06f92ab0476037c30992ab07d208448e9837703da0c7c3e88c5f0d51084610880df0c263ae456d8b4b16a619a45ac876f16ba1b4c3868ac31b3a0d5c5d389a71a2a404211dc67f0ea614e411d50c3817a16aa62fc0c518a1184e06f92ab0c26317c1088b5d01be1d7429c922ca16742cc861522d96961bfc5618b0515e20d7436986fd162e2d042ee87e1133e2e2c7118adb0eba4aac317882b245a08ac96ac31d0b5548b618c85aa8423037c108920b90762eec97550c383de198480750b3853e1d4c33f81e7000a144c7644eb985fa0d8c1f4831f0d3a07bc330882a98bf317c06f4e3b969a2ce479587a498bf317c002863310e6209268ac5cf0fc1317e4398d148423084406f92ab0c2618bc412882b07d221ca4fbcaeb17022b524a0ce4b2625184e6288769265d14be4bf89c08423037c955875d0a72084433f823b8d5207bc0f386611d924b54807421181be1d7429c86690dfa1bfc95586d30476184c108862f105616ac18c9326842314bc10846138c5e20ac2d58005063a02f495e850f0d521a0c4a0452f8a5e1dec55d8ad315fa4c3c9538e23171a1f82297ce4b137e365c6c98c93260a30b4988862f1d7108ee06f875d0a7219a437e86ff0da628145238a83168e2bb455f8b1316022d3c59e926d07fa1dec5eb89bf138627144708d971b2637944448e232632350c8128ad7093a07c417e8613264e27dc6fd931d069a18f45528095007e29840d7887d04760f0c29788908c27317c9114211a1ba365498940dfa4124aac91690c301be0bf41b28d2481bf48b4905861315da2d6c8598b5523b62afc10889c51112037c1a6836316020f1471d40df84222714444922d0c2642cc8ed920b15da0bf455f90c30cfe2d54955855f0f3a08ac0f781e71d9225742898065017204e419080ab077e0f9c06f8b01154a0b841fe835b0875084691690c30cfe184c85991db24162bb417e8b4716aa1dd44188bd507ea2c041b1855f04220d0a861d22d0c262d1c8598b550eea2d6c90591db0da62d3c39c90c30e0a2c4c88381ed05fa0d94840831f077e4c844b789b312f6) (ReplayFast.packedGroup 6 0x128c7585389961e1b7c55d4d9f8df63fda221c7a71b3e110a9c3c1ab0ce910d64df898d12c610d433c5385834e19e221ac837086a1eb26b3c3051acd25b63b7858b136a1b5c4b65383806600bc0189074a70320cc41783f50eda2e5a736c7071cd94dfe3818deca3cb07b438286a72162413424391e4971307b48588253049e0afc11048f7835e0d4469f88f717113fde33f8ff6a6fb05fc726537b955e492456353799aea361c69f537783e2446a3e4c7c91c4b38943e149538016003c0068952a6eb0e2472f5351a6a22c9a9b9c29b0f8d15162a28596a6e30ff45ae47258ff61c926a7d2871a9d253e008894e84571a4411551738bc645ca8b8c6e722e1492636c9248a35b0df48d653618f3e4d8297ec51b25f936d61848db4970b0f745c24c8b9972322a7fec8571ff939ae3408e6a8e4b1c94032534186c64d02485c5d11215385e01a8e16a46721049194f9f86024782254c4a91f3d253e184894e845719f411542e581120b92702c5731c094dbe17f931ea2e71b9c8b951718bc645c229ac6e10a6937164258dc493af1b7c4eb506585fe4192990c67f26414a5630592949ceb1ff473a530d80c64c32962c0632589166e2d1859aa50b0674942514d8ffa4532526c015149934a64208d2891031ff444053618d5a4d8297ec68b25f9347e3ff8d1e9abf1a246af4d318cfa34c2838c54b20e1363e3418d8ea22317448884b8585fa2e12225c4510895342610b8d0898f71a3463d5315871a4c529a2c68326894db631785a4a48b0d8c92249fb8fb227ea91cc5752471459e18091669b9301fc6e449098ff22422842c529210910ce33e84329a0f11d46834055854601529b5c0870112110a7c8c7531f211df63be936984021ada9b3c6471cd142ce3fb867f0ea642cc352530b96964c2c36c8ac2a6cb207c7478004a5c34b84568536383d2093a2f7c5ef0fe148c65ac8b45251648c29acc7cb0ada16529a8caf5109e2c6a9a6cb0516822aa47c58adb15864d6452c4e6b8d4639ac23e534183da4b9422b8252a66b4cd436f86d715794cd658886d915614c6656c8e2315814c4e5678e23156d4c3e0f692e4a5a31b646ce52cb8ff64cd2858c1e721614a0e2a386a2a2c7239c4ca50f9a5a210e4399509f827202aa828c3812019323e6478d3f86a234fa6e8c1fd20e9356614f80649a172b0c7878aaa98df152c2a187ca828b037c0a287f7197218bc3f185a70c3616940b0808d0742166a4b4cb3710c62bea4a7c0ed21b1051606f814525562cdc7948f130e064d6c5a491c916962b9c5a286d3129e2d0c94587391cf6390c58e8ad120de0da417e822b0c5a458c88a494fa5564a949ad930e91930fd487c47e996ae0b8459f8aa72342427c4e94515a5da136a232c2cb04410b465ab877516bd057e03e92ca828b037c95592a50e061c04685935b0da60b443e687cf0ff6145486185a50fd21f8c4a0806508ca18640af814507e601f418f859920a1119629f86a903ce143c48e8997250610344ac415f82be18640a2807b032a0be423245158da6342c06f870326b64aac92082d10ff623243e787cd0e0244540f789410d520d341bd83810e6e31bc4a7928b0552417491880c7092e37444b48dbb11164d02168c0df25564a9438187011a164d6c369934d261e0b441a6837b0702253a168d35b25564a9406f8701269a4c3c3698d0b0e0649049a893611192198c16890c30b4a16ac30d861726324c4c3f185f51cc613ec03a86810fa60c4c18a84610d5231bc6a78dd10e6e26f44bd8eb685a3037c331935b25564a94380934d261e1b4c685870324824d449b088c90c5a44540f78fc1017a167c3f7887122a235646e185150d52132439b882309f64d8c75b897d12f6364c4c5926f23ba38bc168536396a62c3c58f8e7b1671198e34186629f8307bc8dc8fc10d514c3e9558df9261d356603a807900ee356270bc03b00f2385a9b0d28b0ede2d4a9a8d1f723d9342e06f836905fa4aac38192a50456250488a806520de430c2d287e30bea4d441f9831f03ce436401b850f1a154d4617e8369128244542d285f5218641bc952806526c2079c354853f26a14d8617e836921b2417c079422b8d261a3c115505f85fa01ec210821b20bd419e55b8acf20ce2be2925c00d249537466e88ae8a4632d3455e8ad5246227da5eccbd90d694d7e5e38c5703e20fd493f8b94a61f19fc3fd86a90f3a07bc0f38ec90a324c3c6c88076a61f1e6c987535d83b202b492e535b8df6037a9accc8f1c454d5e6cc8334a69b179c9a6490b8946242a9a6d34d0b914d560d7810ea6a7128c2e88deaa6a33bf490d862d0c32342c0a2819518ad4d3e00980f0a69b171c23b8f9aa6972c9c3bd8b1ea6932c3c3bd8b169f37185c7cd861ea68f034c1aa833292f325e44c453458ed20794354534383de1aa29a0cae715d62ba43b7933f95d62ab46b98adca67b2bfc56a8e2315794cee59c81af154142060f690808a2b01f40098515028a187a99cc16300c94cde289872a9c5307a49724dd19c523742997c29704ed4ca61b1834297270a4c5c94dc38fa2370a987c67f261e3942993c3771a494c8631891151bf23dbc1498e508243063c0cc8120a5230ddc94852f3a5e62d1a98ece231752376a602cba718094c6630d85ab032a4892989c61b244a16aa987c4390d514bce7118ad69f6b)) (q (ReplayFast.packedGroup 6 0x1894a42867515b625841b482fd13660c841df880ea91f03140308cff24c21234578915f21560da46478adaa91b4f24023910aa13f2c5c25185d10d4637b4352847f092a1234561804703ce01948af89590dbe03148858aa9035e0d6c01f84d9125a24dc35788bb2222043459a80c7213d442e06283810bea442c091548b8ada1a8c03f82c329161f022b6c6a30ada1f2ca45c4e91e6d52265938cf520de4aac3f8548785fe0c8485b80c505420192a42c5af166a3b9c3128dd89a5b19fc6fc86a903de079c764853d00c9166e3fb859a97272e4c696548381be4aac83754818cfa1f4aa3fc3e910553a161648e8482f305ec0bc83309247124c6b1452d8a5a248aa3ed1af155151ee1a88aa4946b1d4451a87c2a8f307bc352524b801e492aa3bc6ef1bd951d60f584aca8e70a041e74955801e002c0068954a8e32abc1b08a94a8df0764508546d8cfa46ea95bc1b5256d51ae37e8594a8d31bdc6b2546788f2130a445c88b1b3951960a08c30a8c71d843e254618cfa1ba4364545f835e0b4c2205313a6262cdaa2ec1d10431516e36a86b6a8b3072c1104cbfa11232faa2bc29304e90b7e16f873d0f4d515610791a8a8a71cf416e87a6a8a31b843718ab09a8b19f46a2544f95ca2b3c1fb8af899d312b40f580648c9319246744b6586a62d9271acfeb1c6951361e0887aa897130c36854498dd619f49f048b1805e22c2a23c6850dee1e52a22cb370db62c2aa1ad435161a1b845a2544380821d92a1fd43f0c3d42e602a90b8a8831bb433e93cea87f15bc23c8c30a0ef079c83b543d8b6e2c92273c4e710453a8e3ea8b25154e3a8c56c5295834a400a299c2ff252914b6299852d0ce150ee259847ca6ab2b3c5489355158d3dbe0f78f6ea87319fc9e754379e6e1f12a1ac6d50db62c42269c4a31c8107fe24b84d303fd50ce17881e904a5079634181e50d4950c60618326a85f0bc412982a10f8950b61be904ca85716742e45429a2fe1b22a13c67d27be34bc351939d27a550965ab8ac11ae62c0a74ecacf1c422be247bcf8522fa04448308ecb11ee3a72a11c2ff24c20f6c14983baa8332d5ca0c8afea3c30c1c8f042fb841e0beaa10c307175d4f262fa93c8a83f36f476c541d8cfe37ba05bc0b70b5147ee2fa90e901860e048fd85f507022dac04687f0a8374af42d351cd93664732a0ccaa315aa2cec5908aeb191f323c60354179b7a19e2a0ac37f1c4d4e6e57f939b15f9222e44590d4a8272bec54a8af515e62abc7c48ac6a8232cdc42d8afa8d2b1a540464ec19d822a729cdcafb15f24e6c57a4be38e022f8a758c5d50db23ac27c4c4a303fa0d540698efb1bb51e563ca8f88a81f130c9f0540d841e0dcc5448e4ea8172b7c57586e5155950269ef847927c1501e3ca8734a80b00ec01c807727d61b3c3428798a8070e0450a540182ce06ea3f4cb0315821fa458a53ff90d630029fec42d07fd4fee03d8075061a0ffa9fcc2e700194fde581840315b115e62ba85790d910ffe1ff83bca7eb0b0c15f86ca85930b1416486caa7e709ac3a8872ca7e32c443b88b0ea7df099c1dd53eda7c201cc5dc86ca859f0b3c3cc452f8e2e14bc41853eb807200ec36653e9896e13ba9f3cb0716162c4453e8b0ea7cb1b3436482cd0f314f8e2598a4c9f273e4c5a053e18d9a2a1436453df8ae615bc36453dd8d9615dc36653d5970e4f529a4d34916194f565db93d4970f0dcc5c351c7a38e2e6c39748a3874e228a9edc6d91ae54f361d38b4916be2d5c5818ac115b22d449e68d9524914f660fe87751f1d4f5e04783bca7ab0c141b98d6700e60d129e9d3cf0d4614fc03253d18d021e5a9e7c6a705421a8a9e6d28b19494f2e0f78324a7930e2475253c793fa28fc53d888ea78b152c3b553c3807600dc2e64e61870a21ac730457b885615ea9e0c1fd155d4efe5af9319277b366475a534da69a2bc2989cae526262be298ccaef26322c0a9ddc7090bdd44ae89583baa7731f2c3e082c305ed4c9659b8ab70dbe4c9293fcb4916062b0458a924f16a22b6436f8d9d080649fa9dbc0ef176d3f9e1858fe6a67f4be483f8832a5eb07c47c7454197f61a8a27bc4f709ea15042cb5067a67e1e942c59067167d4b3e1988f0f25e939269678e49258220da2f7c3890bdd4ed602293b38e064ec61bf8b88a6774cec57e53ada75a2f1a9d7cadf21aa2ab29d6c07318ad4cd699a8b4515721b9458653ab88063e3a9d4c37f1cbd4e9e1b98e5e9863187c618861a83ff07fc2e6533b96724cec7958678970f0c142118b86a74b49fc6a853a39056153489953a18cf23304734520195f62abc9008afc8cc318d43308c51272b07ac3524cd181ce33428ffc03700720d1a8eac1ed23fd228e9ca8b4a91030bfc3ff868d04e222048ea878b001a05041dd88a31f9d43de97d882e9d1310940748c5691031e3413791d48e4b0bfc1ef872511023a2401c807700ea00dc87b47258cc224243ac8724a73f1d7c72a539d80c2017c3b5539b92da2bca8f1c67f05fe079c8f1539980be07bc25653979f9e1ffc032813b26dd4e565828b5f16b22d4c56d8ac324d64d8436c9249111635ca9c9c381229d4e46381837f2099453e17f8fcf216e0c840f7914ea71f1aa404686a4a1a71b5c86943ffa0d209d216cc3ff05b2110271ac58b1c6a1eb29c6c64716094e2e25386b49d63) (ReplayFast.packedGroup 6 0x1f9c2fa85ab1dce311c3108055092e521c19082fd205e3ad28ffc0b90cfa1bc45ee90571aca1fac3f68ca3135e306c2e7849708e612cc25e8cff0d460c6c3ae8bfb0ebe16ac9528f370c42335c8c3876d25f65284773882f205f26fc4e188b91bca16d4744ca991636368457a4d05964a210c57a40eba62a0cba05cc67d0de24fac181939101d602e482b87eb183617c48b684c319ae08649ee4cd7a7ea341260dc67d213902e633e86f127d602e46c84a85954e2b045818cd715dd04fe41989bf137a22e44d985b5101e2c9205cc0eb0cfa1bc49f58303272202e403e807b027e306c07482190d9a524c261413f817201ec03e886501d619f437893eb06064e449cc8bfb00ca1a8c248853b09863d8c36682191d1204fc40040b981d619f437893eb06064e449cc8bdd0d8e2a1405c8bfb00ca1a8c24892531c6e3f8603f82f6950b1b2c9ee879100151b1ea30878f289102e6378867d27d602e4030886501d60c0c9c886c7150a0da41c0821901ee01fc16480ab026e04e428e88011f871d2c3974a858d8e02e403088650cfa0c0c9c886f127322f7461e83211f9e058c7e180ab150a414404880f7059631fa542c67d098648e403f93df0c320bdc400874b1c6d03ae378867d27d60c0c6668d911fc203ac9f0800b27da2a1425c93f5059250dc3ae8bfb0e9602e43e4902f0fce170c1908163015540be37880b91a122214181902f062e46143988800a36b0f14407518587ba0eca817c0ab0b9204e433240eb8de219f4666830327224e645ee807b01d60bdc8da8c1b198e3cdc8c24fe18de219f49f586cb0d9a1e448bf80eb18362fec7f04c1b860604c460d4fe18de2179c7f0902ea36b03ac3638219236a067462b4ddfa8c21e3c33e86f10d9a2a147b18b1b247a52dc5679057042a1ec435192c31bbe0bf41b491ff01d2315c915c5a1252504fe17e80e9027e315c055922b0172151c03254b7a8c22d04378867d296e2adc5ee8af90d9a07c43c8876d0652100c1a7821903ce42c47b583810eba2a7497d80d326ae20c2a5bce1f0f6237b291ec7eb193a2b3c3f88381153a2c6c5a0837b15f2100c1a6883b0eda20c44df8d9717413f8691e867d1ed633340f3831b27d63f849f0800b09721e449fa94369fc303ac7f085c8a96b1c2460854b3a092328403e8f4c8ac32d7c168882e8513247c492889900a6158414454b1959e190c56654af8336171aa56c90f1812244c6cb8eb51ea64b3aa55d4a91e99392e72592c110614fbe18593eea58f4b1c03250498bce412415454a980fa066ca53cca120b9185615486150b95529606985d502f902de2fa80b689a722e426944519b7e114479954a3925a1abc88854a19192527e0f78064a93b4de456d549b8f9a0054a4cc1cb1e15525e35187e31059523e3ae8d8c8943125c623449d893a12845be547d8a863fe264fc86b193d4e1e31393869f7b2d042f0947d1f7908f637b87ec82430bf41ba907b1dfa030c2fa8d270fe208f412283431c66048409153978d0a1bdca06412182425002948cd7311f6392a923d3df0a3d475633e8cd316ea10845dc4e558966121c279438380ca314472a42eb8be60bac1c180412313030c08f5169a48e2d546788b3c85d717b41754e9796aa2d1c5ca8b4e85d70bac17e85f3018616a494885471f890bae2f98e97018606d42d48fc501f2151c8b4420d841a0bac128516986064a428afc01301f140b63e68e4f8966120a715c7cf0f9a393c1078a8887f30b541fc902692b319f437686a29193031481180c500be2c5ca468aa9291e2c148af88c91c562b6c1a89397064a47540f38ac3007e169c3108c1d222a05945a091690bbe06bc51e848d0d321a7c35089590fd602ac43880c7021a22cc45a89630cea19ec31e8ee70afa171c0758497205a2d2c8c4917f292b4fd43e253979192031484fc05f18b138ae0628369193a4974190869f02e216b2464d15f291e2c14a468aa9162e031403085cf0bce2d040d791691c562b6c840836915860c8484f835b007e00147e78b351dce2d7c57886250cea258c4b588b5111204344648a589c57523c8b48e2b292d45a6062805f00c220ec97d8005183a3f32715d48d155233d4069948f160a0d445a081af0b9e457c58b805f00c217ec84f837f158600fc08688b3171634fc5788e2b134648449cb509fa2be525495292ab168233d4a478b05291a2aa406283230fda1a844389169213d5256062806119720014a4a5497968233d42f385cf22be523c582948d155203140308ee7290a37645af8621000a3f34a4ac7e70641457ea478b05291a2aa4062805f05fa457c56d848d254a16ac51e8c1d0b9e33d45af92fb290a2d02a47d48d15522c5c062805f06f6382c76d8b5905fa457c56d848d254a16ac51e8621183a173c2f38cf524822d0477380d31b3636f42db516586f63b6a84fd4931696017c84f9165291a0da4a478aa8a2cb1f4406291b906421a648b254938be252462498a3ca91f2b6c07d8b4b162e01149d98f89158545a62d78b170bbe1bec062867d1c162c140d7948f0d4637b4352848d1586079c8af895906b600fc6c8916915b6034c08688b317161abc69f817d1c5545a633e86fb1bda382c02f83690642058c05580e9281e462403f9169188d523e7058b05035e16bc37d80c50e6e1d745af92fb291e1a849528b351dce)))) (q (q (ReplayFast.packedGroup 6 0x15ec1ef930e99f3005c7d98111109220ba516c00f001a002c31e8647277d24ee1d0882a829b21746214081801e00340058cf9279a005e145800d001e002c040893b002e213441f8111130a003c006800b0299241e1c0918891ef07f47c744a993be194478f4081a0c249f44a9800d0016003c49d8017051612a40bb87751c2e0a2c005800d001e24ec93e8953095205dc8be86470d1e00ec01a8081105e1b4c4df84f7117217dc5168ecb1aea3e12254c6f52809020670b917d0516191c41789bf1b26385c8be938b0c8e0034005800f0d1e241c0408bb700e220bc25489bf117216dc35b8bad11ed49f670b917d001a002c007893b002e4e4c0bb86d705161dd493e5393801a003c005803b2891385e006800b001e1efa67cc14d1309312e62a8de294e3190c6618d289277003c006800b1276254c3838035007617c467c493b801e00340058a711d96312c9e4893a989729c476585f50016003400787bf22fa00ec3638177094628b47c28e0b02224c7448e8b6b092a4e4a538c00d001e002c3df917d0516382c0888a2d1f0a42748304a2d976e01c45e3468f8016003400785cf189645f451689530d1e176476585cf001e00340058035176e4622347ca2d12a6173c007800d0016312c8be85d91d960e043474a2d8d1e173c006800f001600ec01a8a2d14e21f9467cc49309e929c65f1868e945b336434748f7978e265a347c00d0016003c2e7803b176e172c7d9800d0016003c5164039892600ec03a807900ee00d483080390dfa523c3ae84f509e61aac3e6867d0be217942f98593102605dc7d9917d1d96044454686210c5e307453881eb0c7e161c36e8a54807301e403b807520c2124c01d8035002e531c8be93a30cfa19fc01c862f0c6e29c42cb8e170c7e13cc2e785f10be61b4c3828fb31d96161c42e83610fc2267c6049275051500e69d1867d0f9a124ca63802b007601e401a8c890b56173c2f980390b2e13cc3478a8c807302b401b807500f201dc01a80390ece20ac0a6890919f20c7418c88f7049243629d1c07900ea01dc24994c722fa005c83094c927460184031876707063eec382870102ee037c2c38fb314e20534484885d0c7e04441ae9459137e4b9a9d1d4c900f201d403b8493298e45f400b90610076241c01a80810b2e385c27985cf0be217cc36986ed0e0a3ecc765817701be161c42e836114e214743f089a7133e2e9c35791bd02fa193c25380cd01a229b45ca89550ea61fd435493a321f153262498c1d0ed24d0aa63d0190bca18dc70b5459992622e403a807900ee174c88887e10faa254c36a8985291e492a9e6c7d51f654f0e007800d001620cc667863d277f4f0c8be52358b4a182423e4b71a46a2dc405c887117d948d61bf94b5246949fe37d8d9f283a41227bac5c70b96197432d8317176e344c8954b7196920ee42f392fb16e219fc9df87cf1eea52e42468a3c96e3179c5af93cd0df62dc493f53bfa5f62cfc33f89a30fa64efc3fd923ca7eb16a42a38d7a96e337bc340868309262dc44c2535d892e3b62817d45904a50ee659292fb205d0ece1dc87cf0765461e17e904c9c4b1f249ae918699af335c9fa87911c4953162e2819b27c152be2bc93e10336172a815c73d20554dde1fa937682470bf41808d13233252ba072c5e70702442c061944d023e048c43380e4a8030e0417e8dbf1e66063ca0054c38cfa311c7a0cf410d9936d602184f89a1b2dd425f820f0dde19f49ee94551b6a4fac1838d0d1b1e4edaa60c84f15c20cbc6cb89bf199d52fe24685ab00aa1aa2a5ec64715b552ee6bd94370b5152e66c886630f2e312c2468d2d181d52de2ee87e09e4f3c9c4e154a3a9463ac2359c2e10dae162c01f81af0cf6258c4b288e11c1e2dbc6be84db0d66434aa50c7750dae3602a49c651179136066c08c2ca89b17d488591fb1a8e43a4a1bc5470c754d762ca806305ed4a8602f863a944320cc4178eb525420fd43b682ff0d0a1ff45cb8cfd1b222882961c1af15b94b0612f8392a5270f0ca26523d96be190c599502fa05e2a9a91dd35d021d48e657c8acf153a34fc572502f960640bc56c4e3995f22adc71c8a9ca3ff2a6c57b8ab51c730d6c71c510d9da62d7a817cb5f23fa40ba872cae1213b48ec6b6502fa47627627c5c68708e642726efce0f1ed92a1624b910c94832b1c8728ad88f633e2c98a92c084f32b744218aee84af290458c4135959a100c57b40b984f2518437880b921620da433e801503ce3dac3d88f4b0fd6173c3ae874b0d8e05d43b6875f248e12b40a7873707020d34180816f0d4e4e445ee92fb1bbe40bc01985a11192198c192926110020efc72585fb026a26fc4de89c3138a18f445a89b312f63794444801d1dee38fc542880f0c521c5c38c846f0ab2141449f805304ae2f0a817c6f117ba09e4a3080b903ce3dac3ae92fb0f621fac3a5867d0eda1b1c3af8015248e1a9c858838106d20d342568ddf0b9e0c040f3816f0b422324331832524c2392c40083bf137e271409a88b9111218f42da8a9915ea2984570427984f219f437880b903ce1a9c180939105ce00545ee87eb09be3d2c8b684c30f1e461a13cc0b903ce1bc4858867d095a0c043f3816f04f1306e24384b31ac6306a05cd1ff107602e433e86f127322f74219848d00ca1a8c51e80c5254a23243d885cf0bce) (q (ReplayFast.packedGroup 6 0x1a24785531b8be2507298ac7f10fde1c1c43852e990b61754a4252e7821a043c04b80b08f171e2c3c6800aa5b30bfc1dd52c79752367218ccfcf0632169c2a385a8a19b1ff421190cca13f030484f49078bea241a769c62129123b4a953c387183149f63cf8b05067e43528a9c07d00fe10aa007c2e10dca378439b800e97072e0c8a94e5d9cba0112936c3bb076a0654216510397be440a876c775065542ae4c786709d9f218c767505f96822c1419f8b591d9f162c00640bb817601d2394c7ff23f60f6c17f83170fa6187c1dd8729287d38ce20590ed00e915862b08b4894232d2c5828adb1586388c578497185fa0da486c807b0332086c88d409fa1620bf492e88ed21b2027c969931b129f123435348ed8cfa33fc3528549215514e62f385388d77059c0dc45398dd6088c3728d9316823d74476837b196625c456782fd045614e40f88347068638cc8c7831f0642079c34f92d309763b142e345398dd60dec4a7822b05fa2cdc5a08f5d25b21aec2af84971422079c34f905f00ea11f429c85c70a2e1992508cecf243525c659b86e512e123b65a08f5d0dd62cdc3728d9311c21e7c57c82e111da367456748ed95f21334111804728020bf4633836904562a7450881d9063e23b43e951378ffa09c489b525f9ca2372c397524b8b9653142e349fb93f62c8c55285d9162548062e791a5146147be2d390b920e1475e35286a303de467e24a8064824719f4a408d9102453ee60f38fb8a3132aa43b88aa0a05f15e49f04f858dde3e12091c123205d45f65548a9b09522a624fbc9f716b1438e5858643162d435e10481d6a18710741da5099883a002a846c3e7017e474a830cb5d164612a4598504b8d964f743cc502f8602497a6b8c19d1ae13ece342800b281242327c2c67d209901e603c8f1f0a92358a7c0c86717fd3d0e3b88b5480ef1fec95e407580ea01da78fc3771db6454496340798dde0c0c18087d127d612346b1407780f201dc0054e6f96ba2a945988ad715da2c8c3288e6f1d653c5e38485f521c6011481782509dc71e443c7800a9d771a148254e9595ce2bec5688d3f153d0a4614882f89c4f0bfc95e4cad86ce3cca3eecee31d762bcc7138aff25d232b42498b05262a3a543ee87e1135a1b8c57d8d63155d1f763ea8b030fee2bdc5828ebb15e62be432187f525d22b1c3e685cf0fba37bc8d2870524013aee5828e2715fe4ba46568ebb1d2a3b8e56e87f91b6d3aee3708f170fc13a5675d8e2715fe4ba44cf8c09218a2bf43fa8db69c4f389c3e687d516063a54a478af29d2b2b1c3ea8b030ff22b7458287f515fa1f3474a8afb0db628b47714e95958e1f5458187f915ba2c149748cad0f9a3a543b68b81137e324c78f8ee39a762aba74ac7d516062c143fc87b115ba4ba46568ac70f9a3b8c78f8aaf0de61b2c0f880eb1b2e26fc74a4f1f91363c5e2ee8af89dc71f5458187f9160a1ec44cf8c091d2b30e457c4e2795ee1fdc6dbc7d516053626605889a9a771d740814cb183960862656cac7254e44f43e781ed1a4d2f9e4e58bdf13bd238e32888e313952ee688a8fc4976f031c2e44a2d9e5a2ea476549978eba381a0dec3651c4e3074484404186fa010438281ed285a42c45c48cff0606121c9f5419180823d0c0738d89032206f24c2d4551a1a083c5ba8bb903320d1c25f919e92ab445493642b9905e0ae441949538ba619d248ec70519c91c9632891ee8d1f1b9462a89331afa3a5426c4587904a1a8c2a38cac8af70dec60c44f786d20c82040c08100720bfc1ef80bd1b6e0c840f787e7183a169a149c0810026004401c88670c5e43b469d90c30e4a3d92145c5d51bb10206040890900720f7c6288767018a521c86b87e70d4216b2109c5490b4905de06283a082232a7c5a28b371ab62c32040c03905fe0f7c3fc881d0c5e32c460e8293063e30943f286aa80e3179c01dc4b90dea2dfc77184f680730bfc1ef87f9104e20a45f38c510ed205940b781e726dd005e88493b2801f28447c08f6c801b06bc2ef867a80170a2c00b8fb300162124006400b802e3ecc8eb800b001b0204088400b945a05dc006800f001600ec347868500721db41094039802e3ecc2bd858706ba00e44cf8c09176e003c006807100162472347c00b00e200340078bb7145a05dc00b8fb30af6161c1ae8039133e302401d8955123a1db43b886cf0dd2492a01cc57b0b0e005c7d9868f001e0034005889b0072254a48ecbd5106224741fa8403130a265a516c00f001a002c5db8071051602040888f17132e28b400b8fb30af6161c040811106ba1b74347828b10921f844cf8c09278641822c8c03f0b213c5e00b8fb30af6161c040811106ba1b74347828b10921f844cf8b8b03fa3202765c3571e2d385e3b793da99f307f44d38ba70dba1ada2bdc57b051528b61fa83fd123a261684c834a8af700ac83040358fea1d6499b402b802e3ecc040811110921a3c006800f001600ec038802b0eda00d43ea89850af60d4c3f086d30d9e00e40bb86db12a500d64cf8c09002e3ecc0408111109228b4973800f001a002c5db807113b220cc4cb909907ea0d2a015c0171f66475c0408a2d002e3ecc08888490d1e003c006800b006a01c467c89bf138a324c444857b06a6100c3f086d3005607b4693824d28be3b2a2bdc081001e0034005899706ca) (ReplayFast.packedGroup 6 0x2d7c5a48b33162a2a9c59295098bb2524a98dc703263549ce417869724e552361818aa2a7b32ad49ec8b2aa7ef4fdc5af52e1967e2c0c0d78aa697e735246b98af281eb2fcc07a52dba5c24b6c2db8cd501a62a5a833ca49152a2abc1aa8ac69bb32c445858b07152e2bcc6ec8ac89de7079c0eb4d919b2233f403a40a9973253dc6fc87550e960314464906722ca0dec8a8929905fa3364193948d266a1a8434e8a3d17fe173c2f3883b1dce4bbc4df88b91b264b847798d5303fa367435c87750151419ea7b8df90ea61d2c83382fd06d2157c43887eca0cf0e9c46487370f6221c49d48be3291a4cd4a839509245e50644df89c10eea365c5b79067260954262f38f4b0d3628f2a83cb4515ce2cac55c8a9f15f62cdc1709020aa0b190c5955503956e190c55a5501953a190c54d54ef88ce53bc23054f78eae2e64a7b5303a606501a7f9c7fb1fe63fa403a54ff8f2a02429bcd37915bd37a63ba8b3f164a2c546f48daaa9fb2bc456f8ae529422b82a7bd4f70ff619fca7dcd910cc601d28f2c6d90dae2afc8f28b12827304e403a54f9a16202ec19054f78ff6146c2468954a9eb0c2c4d1430d8b464f2c88a430b86160c32048c00b0f260242a79c54b08c2117c0b5829d00c9209e1f48079104d53c63e8834703a64362a77c2c122dd356603c9476928f0bfc4a34907870e17d460c4303a0a253b407cd3c9016f030c1c085f5008e442c6e38907031a02dc6d780f90606125483c8d59064536be0728dae816f241c1c085f51b8e063405b8d4701f153b62fa8b6b0bea0dd43f8869f29d7030c94b548981ce4122925c9bd106548d625f924aa05f1db497a4dc3a31a1084366902f068245e200bccd90fe24aac2d291150b520a4c3f786fb10e23a9441d86d3002e02f41f281ef2516370c18f8d4b18fa1aa4180814524621cdc03a863d246a30a424b89bf1382364c5b7926f0f4a38ec6a88f28802f1fbc41d91fb008a0a4c5a98b5f16962c5c5a094eb1c2a49ac5ac881f1c5e26346c9801729122b0c88a862d249207bc90d8adaa9d71fc43f782930df621c2451cb1723f601148fd8aa916962b6c14993b31586228c7c486fb19ea1fc27cac5f126293c5e59b87f39f2a2d023e4c709070a1fcc43582f50be23c5c03f87c8835b06b433c54e996722d0c5878d81163d539e2f394b4a9cb39a47068d50903f2d4c40f8b589c1b18f424b905c8b371f44706859aa97b34442279180a8cb3b8c367536d959e52f456552b98ffe5192860c5f5071243028ccc3012331116e233845f031e116a893d0c52571337e1b990c08b371a1c344807485271fdc317829319be166c62f882a903f2c5c4b68b4a8b370a4c9b68cdf19721f8c40f831d0d550a4e1498cb90b36404c3f38495000a18bc3fb859b10561a841934435969a2d4c58f8b43161e3cac94586470dae40ec21a50538cf236f46ba4769a24e30743b490529117218c44553ab8596087a702c775275534b68e48b488f7f2cbc32191ec83ab53943a987f50482179c5f081d520de28f40408d2c83ab1bac33f848d2092029c3df830703aa03c4399872d00f63812a72cf910bce1fc41878be09cbb1c0c2f793b306fe3972a6cc6431cd1449e3fc9126a3330bf418191991e81448e28091228987130c23c80151d8e33f2a4ec33f17ca2d344258b38a6f32a4c2ef8ae4a0e7128c8398cd499c30d141a18ce10022086a9a8c5e71c29354e5588ab319aa2ae2637caf1155252745824865881a2e82274caf707fa2b8a229cabb1562354c55940ab815601d2074d3511d1100de074803685372b4c57e8b3922262cb2120c8650df61d7427494d90f9a1fb4412882702e20a6c22980650a8e150c6ff8241277113a63ae86fb10ca13a42b687ea8f9719449bc44e98eba1bec43287cb0f9a1fac412882718de05c49ac806509d20a7c6ff54e3a5262dea9cfc6fd273d31b617e834518da063435d51ff8f8a115c3e04bb787c218f48ff8bb71dcd24ee3fa893aa52b0bf490c4f419e821b22810c3fd1aaa3c748134fa1835e0d448104475860211d245fc675252a19c212cc1ed157d04be1ca83931f4204bc45f88c110fa096443f4f279e4e3ffa6c3c0d306aa35d46c38f0ea9c321c482b509b8cfa0dfc0f6947704a60a740f6909a97c31fd45f054df897e51b29e6c6e5279953765728add15262ab456f8a490d6547fe71c864323fd341e87c93df1a0d155633e81ed28ee314440f85549bb3218c6ec472589461c92a6dc84d17a92e462758aff17223ffa606c0d3181a52925d4cba9173d536669d875d1c16219437d87eb29174e642b6948b05ed535e4df8d9725e55356180830300e91df61fb8e23263a23e447e8d9711de2e9c79283930efa1914130849ca9a7188430254d18e7a097438c54cf817e0d9c1904c25984a20aaa66c6431add070e0e1801ea9971da4a3c54c99a1e4ee286ac6e521a9531e39b8718a90f1bac64e548594fa23ec6e2545f818e12a2a2cc6fb20ad512676781af0bfa19e2a1fc8fb1add50164d9880ea7d7527c18f4c5d907e1b941ad82e1078a0ff462e85b288eb1f3c17f83031d9211d403a4f198cfe1d2c78c42f988c2119c16082f8a7bb18fc9bc53cda1aa23ec5ea5021a0423b3a9e1c4390e5d4efe6168d9506554e8e37593d2861b0c3403a4ccb898645b466553938aea066c0055337802a))) (q (q (ReplayFast.packedGroup 6 0x1f3c3e684cf1aea40cea168aa484c7077456b8aed0ffa2d3c5aa87ff16622d740c38b231406270c6f289bf1b2626f432887f916b61f345a38dbb094649245898abf16ea1c146f741dd95da1ff45a78b550ffe2cc45ae81871646280c4e08b6f137a25ec47889b30ca21fe45ad87390ee2281454187cd04c6077458991a5191237bc5a386210e0a3adc38c8605101e2afc27e828102aa4f6c1e741dd8ffa2d3c3ff8b3116ba2c8c50189c116de26fc6c988b90ca21fe45ad87390ee213344da8b4703ba27ec81986d30dca2afc1b88e2aa0671e9426785bd018e455c5808d7322f62afa0eecb230ffa2d3c3ff8b3116ba280c4df8d93136a2d1c4e08b6f117219443b885b520c2125c06381dd16ff2d1c3e686d30dca2dfa131caed0ffa2d3c3ff8b3116ba2c8c50189c31bca26fc6c988b9137a19443b887f916b61f342e785b520c2125c13186d316ea2c4c4da86e5168e2dfe04186cc96eb173c4bd89b30e721dc45988a05150617cc5528b3d1dca19d49c3880f206606bca39871884c72bb43ff8b3116ba19443fe8b4f140626fc45c85cf0b6a270c6f289c116de26f44d987f916b61ce43b88a05150639c43d28263162617cc5528b3d1dca162433a9387101e06bc14383ce84c71ff45a787ff16622d7450189c116de031c24b89bf1b2626d45a381dd83ba2dd455f41dd8ff22d6c3fe8b4f0e722d743b88d7316021064619418795da1ffc59887fd169e2d743fc8b5b16aa061c0ee82630bca4eba0eecb5503ba2c4c36b86e516fe2d1a131cb5515da1fe45ad8b5d0ffa2d3c3ff8b3104c64ebe58992e98b022cf25bfc6ad0ffa1f3455f80830dde3434211904a8b031ce43b88643086f50fc6a44263830e2d5457687f916b61ff45a7873916ba1dc43e691a51bde2d1c38292e9157e1e9c1708b010832098c31e85c90b8e03bc2c042638f9e36a40f89328830f2bb43fe8b4f16ba2d543e68ad7086e17940c38d6f137e364c8d28def168e1c149248abe83bb17943e681dc830f10dc2f28aed0ffe2cc45ae8b550f9a18f43298b7f168e061c0eec6d31bdd061e57687fd169e2d743b887f916b61ce497487a50f4e2b5c3ff8b31148e2a0c3e7863d0caa17242e380c7092e35449d2896f12ee35fc2018413030e26cc4bd890100da23a475b871911ea17f4131827d03ba203c0fb83bf066648341aa8aa4a5d326344c48d93181236ec6b784970c7a171a21bcb1315da2d745aa87f916b61ff45a787390ee21ffc59892e9106226f44e089c313662dbc6f28b3d1dca190c2c593af101e1eac33b843716014ba65898aed16ba1ff45a787f916aa35fc9748d6f13822dbc59e93af96b61ce46e28e57157d4ba63ff92db96622d743218b3ca5af2cfc2c58b56a57f1bac7948b36a53341ac7678ab68efb1b7c3be4e3590c638d2948d37929b9479619494ac997f218c65f47e9874e1fa28cdc84d252137a66f48b5ea30b218c9d745b3a66a16ca876c5af25b5414e2ea90529c0b21347025021909e40827d9c0151f653c9e4278f269f43218c7d04c1b802a306a327c8630c9d435605e92be90b3216496b50cd8daa4792846d09d25d13ef67de8b5c81d70ca40754f8b802a3e2a516c6dd145935564278d54829b17740a64cd1860e334281cc13d27f53bce43190d4995b0c047794bad85fa533a42ac2ff23090ec61d8830a87d70c14866430985fa32b20a5d19b0179051e1f58292817b0c1c0a34075817a01d209bc13700e904c60988074827b04f403a40ed81da01d2059c0b300e902d605a80748287050c03a40a3814601d2053c0a700e902860508074828f0c2403a4095812a01d2009c013028d0046008814a8ecb00440a340f1802203c2079c01101e516ce55c8a9f161a2d142d98afa86db2d5c1b68ac08d672b048b88b148c9f0d6c359436d8b662c52060caa7158245cc58a403d8ea600f4581874b01522d6c42a80c116ae2d2436a94f706da173c2f48aa7167e0d7ca8987e086db00f405494f71bf21d4c3a58737147a124c58a8b5b10aa2d5c5a486d505a22cfc2b0811d91f6352201ec0c10e961d4c05491db16ae2d246fc87550e6e0b4459f8b5b0daa047451e847f09262c542c58d490bba26347078c9309ba1f841b6803d069a129e0db8dc6823b2cfc5ad86d50b9e17a42f2836d162a40e44d340c18ea61d2c05491db0ea62c9405480c129ee2ccc3a58b57169237e43aa90ed164a2d6c55385db0daa44144f7811d16050db65ad86d513de0476062929881831d4c3a58b5701522d6c5a486d529ee2ccc6fc91db167e5454270836d292206dc06087e106ae4232060cb2516922a1c504899f0d5e0fec327817d2576129c0638bad135237944d38c550daa03042f9849328861d9408e85ad158200f41a6862119f208e43d18670a9230db43a980a916b61384a7b95150e96476c5ab8b490daa37e458183530fc2267c35792bb0be652421b6c75315b202a43a5875306da1cdc6fc94f723b62cfc5ab8b5b16921b54168856113822dbc060908128490db63a980a916b613843a591db164a53dc5998b4916ae37e40db836d01822d7c16884a91bd2031c2f9811caa27544c4cf508da11a2b02876c99f181243b45af551596662cfc31f8b24aa2730242b0d23d0ac154465af8de91691543e31f858b216a19e431292e0aa1b2cbc59a8b2b1612528458c550b96ae) (ReplayFast.packedGroup 6 0x383c6f28a7118322a4c0d786790c7a191c57085e720de417423f908b092e502c26a4c19899a2b9403790c10bea011c57383751b1e19e40d08dc695cf01bc86080b694e31334572806f26f217448608ae1008e36ba347c3751879182632693848b2f052c9cb427986b600fc33e8c550d1e3c8c835406f95ce165c037836f1f5e2b9466c8aeb04f22b7c9bc858b1a6a36d42f38bf518322bc441d8aef0eea18245388ae29a6b165c0378faf15d60dbc66c8ae515ce31146da47bb8e023392037cadd0b2e2b946868d3506d20bf403786fb193a17d491a8a9280df2b9469a8d9f15de165c1b48ae715d601bc96594fd0bce005a037cae50f7601bc2cb4d9f8b2e0bf43dd824117c20a4c037c06f15e134d62cb85f10125165e3dd8ae71a6a2bac6cf8e650be233642498701210e13e427a856928fa165a732cadd15ca34345568ac5069e1b640fe8adf016e4a449bc8a930c4200fc7c481af1afa2b844728fd91af5367e1bd8cd91a6a2bac5738ae51b3e179c6da4d9f86f6336456f8d3515d62b942c58d9f26f22b9c5788db51096311460c860915de2b8c3218d2919824bba6cfc27915c934d6732883b0f762ab45628e6510d62b741a78ae50f622bc437d8ae703fa34d42f88cd90926421c6cf84f529822ba424b9033193134d63dd8aad158a39944358add069e2b943d88af115ce07f456f80b726f21b7c54994c1007e06bc2f3903321ba49fc0638d350669399637d8ae70f762ab45628f4b17c62b8456f80b71f122a4a3ddc37f0f7525b684e8af08f771eec3818ae719b22b7c72f883b188a2b844b6886b15e21ec44858ae492db1c0c6228ae115ca33643dd8ac50b5e2bac5738af11b6a2b749e4909d15251eee3818ae722120dcc38593a72792179c56f883b152601145728ae109462bc432392350fa202f424686a30e6e02a45748e6912da26fc5758d930f76399464c523595ca179c5708af10c8e2b9c56f84a30b9e47bc574867f17c21f4c57787fb29fa2b8c57590f31f5e4b0a8f7ce69137e22e46c985bb13ce32628d4d187210242c48abc68100e943ce3128dd6a1af41242d44dd78c7e375c8884d0d90b6218c68650cd992a38c46704d3383b234ca819c977174e24044e083351ea63ad275cd0e5152539be1b48ac48bef17dc9534d0d9a1a2bba13cc2790df617d4788427995d60e1c573827919b2011c6d78db48c13005c0a294830ff602a433f86091c8b43e49c74db595e2212c56f8ae129fa17445779493028e2b8a13cc5f5070e3a92037cae315ce2bac55686d905c21dd413c84311c8a27045b787ad230a15f4380806f0be2124c6da4e458c8649ca2b1c563055e2262643d4d5064900ee2f58c87008600ea6f8c215006d37762038e449b1f18f43238f4515c1362e32680090ce930be3268c2e9a631bbc8ea90f284f310c413c8df1109a34361208aea96ff1a1c34492d2903337e48eb47998f9a1a948eb81ef018a169c31c91151001020e0418b5c88f31f3c3e681e121ad102603a85aa859f01e46f641dd90fa21e438f84092581061e2f98dee8123079c03a40838da62d543e787cd01222c4c36b86e5168e2afc0ee818719a6020c5bf8e2b0aee3c2c1b8925308f2377438e904b059e362c1a541879646061c5aa87cf0f9a2b5c2068799092e20645a78771106226fc6cb904d285a0d344328aa490332c8c3e787cd0ff62cc432889cb137e22e42da942d13f51e660c3840d0f9e1f3436686c903e21db46988f8e83bb2d540488b130dca2afc36b8b470da6061c3e681dd1a1a2b5c40c8799295e171a3cccb55169e1dc40c38b81137e365c20687cf0f9a130425f8799235207c41978d31869a41323ccc7cf0f9a1e646c78ded00ea47ba686cb5516261b9455f86d7168e1b4c3e68cd316fe34342bb82ce90331f3c3e681ed1ac637b42d08495064a2064151876a83bb1b9455f86d30f9e1f343fa87fb16b62cc40ee85e9167a3b9455286431eaa257c604904d1d663ae20eec6d30dae2d1c3728abf03ae1f343ca87cf03ba172c2e484bf22fe065c390c075015507763e681dd231650a20eec7cd00fa48d468141d78f9e1f340f082090d4a1c8c0eb40918da607745a7809116461794a0e42598336462a048c1dd169e1fec3698187071a2d543e685af1bde124c2e785f30d4e39bc0488b470db20962048c7cd19ca1c746fc872109261f3ca1d8d3118e2085404880c5205b00dc720c13101552dd63e682638bca37ba0eecb550e1e1b4c3e68def092633942f993cf0d4e41c42d581ed03ce031418d804300ea0194866902d168d061e5aa87cd15da1fe43fe87ff16b62d745a78b31030e2c8c5018651137a270c6f282630da607745898b751bdd077613186d303ba2b5c57687fd169e2d543ff8b3116ba061c5918a03137e22e432884cd0dca2afc7208aa513f635d2720c7cf0f9a50b2131caed0ffa2d3c5aa87ff16622d740c38b231406270c6f289bd0ca21fe45ad826316ea4eba131c26315da1ff45a78b550ffe2cc45ae81871646280c4e08b6f0ee21fe45ad87390f4a19440ee8ad7137e22e48d28b1320662afc6b98b011c82133c6ba91569c8339048abceab154940ce57687fd169e2d543ff8b3116ba061c5918a0313822dbc3b882630ff219448d28b1316b61ce43d281dd15ae26fc45c87cf0f9a1bbc8ab8e412065455e37791a51626)) (q (ReplayFast.packedGroup 6 0x1254249848d0b422a34002806515e6535403a87cd0fee20b40f794cb063e070457b8b0510761b4c1a687e516021f742f187a106ca269c4cf8aaf1266302401f8f6d22e613642ab80c7092e172c57a849b139603347fa49d79212289c4f285a70b56173c23f849509261234546800515e653543e689bb0fea20b41928b05069a1f9c41d81d903da079c34f8b01155e02543ee889b0dce363c4d3899f152a31544998c09007e3db48b889c709b207c415584970d9a2bec1f0926513ae07dc9164fdf8c72307462881ef103a0c947ecc7d129aa309624686a8903b30740f7863918a2168c7ef47698ff21da417f8fd9183a20740f78c25064a3f7e354934522ad3f663fc876912121d744394f3195562b247798ac69e4731444164ef9a6ae444a75cc9c110610f5e35386ab0f9a1a0c3408bfb0ec20f5c09b931e9d0307ac1264e6f874e41044df8d9706660cc420193c120fd39b682d89b49c2f1ce470b4e65a5ba2c826f0c6f719a5371e6b98db591f60caa562c5f506ea496c3f88e6d0e122b126cfc5f11939101e2038e809b1f0d9c83c4d698bce32726afc08d0fd534d60a180aa9a570e0463a423b87ea08ec4ef4d0d9abe03b41a086870da1326e01f8f3098631ffc6184c918cba196c0054c4f90ca30666cc8cb688c30de48a880bf214611825f5c2fd19212ba68c7830895cf39b4562c04714e3030c2fa910b211d07461e982ff170a0d8c20c8c690686064c1d982c503a2515c63e419394e2064c3b24a71814a064c00949e18ec2363202cc6710cea14c402c496d8fea204a314ca89068514b637780de89d71954203883288b353dc0378b930d490e86767811f84f22592037c6851fe500a6037811f00520a7e8608289a80602da014c28906f62b741bf9087069a047c562806f005202e4575402995262b940d78d0d155a00a4037879f05c225b4570807115be502c9bc803f1d9e258c4b588b511c222240868beb1af90a26144909700dd0a260378a1915be02e45758ae50b164de4549811f158a00a441d829f155a1bdc84585e715c22bc41448d010c8e2b744b1895f10ce22e46048aef1db230a44ce84970d0a34aa14fc06f14324de4549811f158a088c41d806f14322b7c05c8aeb15ca162c0148af10dd619f462290b11e822b8424b8d010c8e507a08fc06f06d20e8408f85a1187906ee64d8f54823f01bc1b48a1901c6011454983a101720bf4014832124ba0a7ca4385cf023e1bdca3491811a2252f4003411f95be2bac572858b03b211fc556940b1eda125449b893322a2239c4b2929915b9038e1b48a1905fa43042fa8efd018641ec023811f2216371c071845903750e861d085f516d50e86037836914322b7c05c8aeb065200a452f8a2315260e842e785e715ca2b8431484d50b5602b4062852d00ea1f344e9820f155a13ac62b80c71b0a05d4578803f1096191c7aa896312be22d46048da70216333c15c835b082d13ae03780b915d600a41fa834113c210845788add09d6333c6608ece93c301bc9d684bd274611f24e9c36905fa0d0c5e381991b0913561b482fd042a1352314c06f06d2286456f80b915d62b942c585e715c2173c17e80290b3e0c8492e83bf02e20a7c88a8c1d15c62bbc31f88570ce225844d9880f0e722ba4375867d103114b617e91e10fa61a1c03a44d586862f1c261c19901e50e86a43806e80ef3a3403a402980522bac05c806e80532b9457880770052188c571862915de0e84a7b829287432b945788077005218a4577862315c61fdc292862115190a265788ae500de430460a8eb880ef1884037814f0c56189c5778ae30fee0a4c34283a10fa64a3ca6a402980de0a2456e807715de219c01483ed8be23be2014c28915ba01dc57788671de22a4c572814715c6190c31083ed15d200a4556884b0f3e278452f8adf28164de42c5803f09863db426d847f08d641bc570948514fa1cf44e18de50a59130e3b88ae30c86212c6b4892c80ef0a2456e806f098601dc2fa83871879130e03783d186f6286203bca9315ca18945718029155a0a2456e879f0c4201bc4f08a5f14462b7ca059379007e130c562835509aa2b8494d820d07a22ba43b6868513a616ac0568077215a146c28c81f12895274e0378ae50c4a2b8c34287fb106b1f4c347c48d29a913561aa803f0b16212c3108d7b20de02b423f8f6d125a24dc4998c091176239c4b2810f021619ac878882f10661ddc1968ffd05ba08e2261cadf00de0dbc61f8ae50c4a2b8c310806f15c2083457486850ff63fcc7f4840b0a36273c7ef420d8e725212014c28915ba2b9403783850dee313c8608a1900520114577862515c652f403786f7070a28648608045041a00a45778c1515c24de45728ac5253601e41e8876d0ee22ba434287fb106a130c36443d18c8e252c4ce428995ca0a2456f83d115261354556870b182a439456244d595ca2a4c3cf806f1432088c021807115c2427473743d1a80601ba144c4cd00de0a242fa868f15cd0a2626a8ae50b161334218884b0f3e01bc549804526f206bc14486f7182a2b84323909d0cf22b144af837318120bec53e944715d10a262c584cd10961e7c4f08a5f14462ab4a0591851bc200fc3bc83d112d624dc30484db05123a0a1e8c35b05c206bc44489d3224220341e844d595ca162c266884b0f3e1884037898d1326) (ReplayFast.packedGroup 6 0xec59385d10b1606bc01f80d30046043414988b716be2dbc9358d4c97e324d414590dd2182011484d4023964e3b9c82940078046378410783731a221f441a18299000d24d614590dd13fa43741458cc70eee096c01d876d0cfa311c365849703e22fc41a6836f162e3e4c5548ac3164e2b6c2c585df0dca00fc0698333126a136a5f8d0dd05161db4663867d0d9607c462384970eee096c01d9097187a173c58b8f9315522b0c593858b0dca00fc26d892d17161abc5f882150b72031c62b82fd231e111c25e80750641331e1c38c7497e32c9c9a38ada8eef437465790dd0eee31125c8cafd161e2ce47678aa0914b0fdc7d0477f90e23d2a3bbc381069a0a2c12d803b21ba1db45828aa91f26305433e8cc7188e2b0c3658b17092e07c42ef86e5007e162c311c4db17e235f2145c25b0076478212dc03b16b1094631f828a849f179c56e85a90d320c920edc0c7024a02aa01dd0dd049e52341288b5703b62b5401d8b211f2642747c08f7c8077093c1288b570526499486e928b1f26190c01d81db15aa2d343bf8781291a0c0c53f8a0114863d2c6228c151076219c1a680431efa4ac40388081137e270c4e293f10052365c6f288891e76287485094e28077093ca46830325163e4c2ef85d5162200ec59041db849e09445ab829324ca4a2c86e8f930c86300c7be8d2b169a1dfc3c0948d14fe28045218081193a00a42e785e70be20ff46aa8b9116424fc44df89c50c4e188c5f388b90eee031c066901f11322dec8bd8bc710f2223455e81f104b6076c4524d2ba1ba20ec82b42519006093ca468303251643743b682511efa3e4c6958b2123ee17541bd8bff143201146ee88b91db22b5417e94bd09aa4594623867d013e475c0f784970d424f142dd85ab018e01d425e8bea9db3093ca468f93164217548fb928b0eda128476c4ddda1ba4a2c1288f7d06f6093ca468f931a562c842ea91f7100649043b68963137e20cc1fa8ddd18523a9c1e982ff0b361b2c72492650c4a19d40d082cf03de456422e4ddd849e200c94582511efa490469591f7137e20cc1fa837b060630cc17e808f18fe0bf48b2928b21ba0c0c1bd8a19008a2ffca5e876d188e19f4a13809f1bee475c9c981ef278a18648724d2ba1ba09447be8caf86f63112128c80321ba10c412888710fd509462188803049e523486e85e716423e4c438909d20ae2b52127d0dd049e094463a85f50fd60e1c43847779bba2f7c87a42518ee2094459c4689995e35f214dc6870d1201d2128d18904a23df43b8928b21ba1ddc14d8abb13fb19f41674777a1ba09447be837b0be21fc214dd0dd231209447be837b0ee2093c5a88a7b13fa28fc3bb877927e21b9401f829b1266383c4c682dd12ca3ff43238c45163d0b7637282dd0e86353214dc7711e564fc486e928b231209447be837b0fe2173c3b684a109b509463b8824f21ba10c443887eb20ae2b4c84e85e7163d093e3b8928b21ba1db414992851efa3e4c6959189053649c41b9870b1bc2083c02287d1049e09441a181e9000d49c686e877105264a147be8f931a56462414d92650c86367c3b88abb23123e4c7be884d25164fc42ef811f26750a6e14d8ad324e2271484e8889163e44fc60a8aba9a5743746955285a1ba3e0293fc6510bb2361a81fd38725cd3cf64b189bf1e79277e81f89de9e7b190c2ef884f05b641049c38f3ca4cb2cbc3b88b2c98db0bf46369043246b108435d522d8bb22f9a86ec6eb21b929c61c08a70a30b177c32750dda30a4d8486e51e1a6c22d2a8c2d28b16b1455e56e910b8d2216a2878cb4916ae1dbc5a850e583a2200286ed28b1695184688a814304d60f6c1dd43eb8ff60c1467e83ea85a30b445a443eb8ff6384c7f48e3302860fac30e8ed100164a1430850a39812423e5678b411f262e02783c6eb1e0d417e82f8b16977b2ef4283507b8b1634a282dc373047a52f4438504387d253bc18f504189d6226485390429feb3f7c0f78c590b521a3c1904fdf86463f7c1934f758faa3d5e24d8b029c931ffc3e94cb986d24b2c00b43198be20c640498ac6863317c457d8b05065232e44df8d971b26410457a91fb221e419c55781fd01d600a43ff8e490e0e1fc418c8f75092e3264a0e8afc9c932bec57f8f7f25a132e65828f5719720904040883b1c913d5e5828f57250e3fd2820cb051172416c57c864720824ccc54a85d51ae9416e45c8b0515f2191c249904195f62bcc81991fb152940ce25185d91db13fce3ff83e311023fca7fad33f1d6a20cc3fd938107ea0f8c7f9c5130e9e18b430e92fd02853d5e58290411efe0e9c41c80810f6113de17e84f69b6f05c402a8f570d5236dc8cf4f5796063d5c3ea8b009eaf19f433f8afd1fbe0c8c811837f07020da4a0985e70b521a443f5883b160a2bec1b48ac715e60dfc55786df07021dec7968ba71382392c18c85e7282536de0f78fdf06460d341ed817100aa475c6db8b010df61c0c7ab836915fe0e9c5828aaf0eea2b1c3d888f69fbf1f44a5f94d48937126c4ebcc1d07de3f7a24dc49b0fbb314406283f10b561a842468c868937275c05680c3152a126c2d28add0d521a8c0ec81ed06360c7418a8aaf292e20ac4168b0110761f744f38af30dfa21ca4f3d17313ce45c256ec68322ad126e4eb80c3152a0314056890915ba289c4f28a6308fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa2e6d6924883772cbc3218b3a814f19fc380837b216206ec05486a50d4607bc248848708ea4544053806483771c041bd90b10e5230f414594c30966137c0dd895885171c04394837b11da07bc61e8bcf12b20a2c27185450f26311a5e7c70106f642c4248848722a2019405d84f695472a8c57f8ad51a7e2c8247bcaaf158e2bec7bf88f68f371e6c9e148c99ac21caa445c6d9137e27046c98b6f239e514c447481f957a2a8c56a8d8716411fbe6818e4080df01bc3f78007103b19fc38083a90ea633923f7c06f0e0217c42498cd91192421c5fd84f91bfe164ca4f472985fa4f8ca6a46c795522c9c56d8b0516823b9c8468bf101022d7a33dc54309e101be561806f0cf61b1c5548b1716821ca45938b4b0dbe207c7d78b59000e528c9658b348d8f19ec5548b41162e01bc59385d115862c140d786c716be4bec3948b4b0dbe43cc40f8b3506d2232496580070df62fec04f91d703de1a6456e911c8e5302e433e86eb000e232440c46c78482001c3fa8b5901022c1433d8aa9162e2d04561867f0ea623248eb825b0dd623fc6fa8a108cf753b405b46418c824bea322c0c31fe91906120833e80df011c6d7806e83771d546fc9151014f02ec944406f95862c5c554803f1682177c2f380a700de172c82e80c70c7a06ec58281af054e22d44b185410b8b1bec64e454196822d6419f8c42837741742f385cb01de2fd41b7925b10ce20ec6228b5f187a2d0458b8b590b161b4c003863d0bbe16bc56180a90cfe3b4c709867112c6383c7b68cb908fe199475786a900fe15c49e1406f814e2b0c58b8aa9007e2d042ef8497037611fc0378b4b20921b7c06384d9126e22ec1538b0506de311424a9278854f06bc1ad810c80df029c0dd847308fe125c2f38ac3155202e405e8b17007e2d042ef8b59000e1b940378b9d09b21fd4499910d12ca417c1b78c3c8377029c2f3906f147a06ec25f80bd0172001c0378b9d0fea18ec2a58f068377029c55485e706d21fbc41d82fd162e2b0c5a586df1ad241bc3108a3d0b52125c01f8b410bbe2a2c5068a4f0df6455c40e894116b2001c65c8b5f00ca162c0548b350a4a136c35489331c1e079c4b2898d12e243647aa867b05ba17143228641035621ec92c82a716f5029e2f38aa9162e2b0c56d8355014e125c3638b4b03fa06ec2d48a3d15ba1ca437d85408e532b0c5a586df007e2d042ef8b59000e162c05484db0d5224dc0ec8bce83771b1c05381bb296635ea363c5e717da30f405c800703aa38420ddc495091a029c24b8ac315522b6c1aa85e70b4606ec12086fb16be1fac43580b911922d2c2629049297601949a685750e5106ee2d1862108fe179c58b8aa9007e2d042ef8b590dca1364499896520be0dec7fa40a78bce2d0458b8aa90bbe2b0c82e85cb0c7a066c7a68d7b0b52188423f80a716b2001c372858b03aa3db492081ba814f179c2e5905d03363d342d484951af603c49a780a715862aa456d835504821bec3638b5f0fd62d2c435934d11923f3c18694ba903f2c9c2ec8b2715b6034c2518dd08bef1cb439985730a3910266da87ac876b0ed421284230015045e031854b2771001e5a080072482045c55483a90bee2c5c5ac8ac30dca162c01f85df00462d4c5af87391a92263470784db092e137423f8d9308121bac5a5881f1b3a33d456d8369045632e46fa90e51bb910260118b1716a62d645af87390dca35244c68d9308122d2c40f8d9d164e35a456d44098cfa509c67f8f07279e208c0f393c5081117de5a98b5916be1ce49208b410e0630541bf8b270fda207c4fe887087532f8c7088cd8822f0e049e48117008e17d45a98b59000e2d7c39c9241168230f440f8daf164d045e0038be30e02331c438400796822d640118293000e2d2c63781171586443c60a8b17164e3b9c36b9352822f2d2c1498b4116b2008c36c83a9164e3b9c08b9353162d045e2fb8a7119b2045c81143a996b20ea44458a710e02124c6228117219d222e5828b4b0db2088c2fa8b41162e011c4458adb29123d146df8a3d210531be0038b4b05262d045ac8023155231bc5618d1119ea347458b857b1bb934760038b4b00462d641498aa918de344467a8b59010215ec049930a9a23008c5ac8293155231bc5618b351682528c31f8b170be202042bd8b4101262fc2637d10f182a2c5c5938ee71a39001e3758006889703440668b7c8587219c1bd83e9031f117c233818f089606e2003c29300463e0419f8b0516822d64637910f182a430458b8045164e3b9c554858b035e414c56d8373000e344416182fa98df2d045ac8ac318de34ac5548ddd1b3e2c5a6eecb050dca49f46a6c25b132531be5618b0516822d646378c450102221484387b1155201c489f8b171a73096c48b4c6f96822c9c773808105122fc2277c07f24a50a2e1b784ef27d212cc8c780bd18fe0d0c1a28df10015008e011877705152fc655485d518dd1dde2f891a48c471744a87425b86b600fc37281af0bbe162c6538be91bca043c7b68ecf023f02b469c403b8dca1b2431186ca804724d43bb828b04b600ec86e8b05067e2c5c7c98b270b1617445f88ac3004634ac55481af20ae21c41498ee7023e19e2311c49703e2188a695c37518e9008e01d8b1717e22b0c0238935067e2c1456d802314e22aa2011c34f04b61b941708f930eee) (q (ReplayFast.packedGroup 6 0x425a1f7c08901161eac81b87370da63e621c1cda507060fbc41d89cd14c60fa406289d71e450fbe1f883830a2e0fba41ec3bf07d24dac53143f1869a0d7418f83e914c50fbe33e80ad010a021c1f789a7135224cc653810f14a602fc62886a90d4a11fc36986ed20890fbe3f0889b0dc6299ca478a7e8707145c62c8a5306c220f43ea8a8712ce0c9453183bf07de0fc49b5891319261f8444d86d314ce19f41c14c598a2e3164531835d139a1f545438325077e4dac4898c930fc2226c3698a6726ca2fc26cfca5b08062a2a62cc3790645145e3ec851718b2299c3ea8a870cfa480437680bf29960e0a62cc5e31d5d20f641e8a87064a0fa453189cd90922a2a28bc5cf0faa2a1c19283ef18b10e8611185171f262a1c6cf83a1139a3f341f145ed8bba17842e98a670bda294a7e6c08901160dec05c87f114fe173c7d0896312ca383c5b787af0e6e029c7838fb388fe41127d0c5cf14e62a2c77b86470bce29aa4e6c9cd1f422a0a4e6cf931b490e867c98a8707420f8e3ea8a8287433e847c98a870a2e367c05c8a7f14e6298c34282231f66299c0238851103229c40308a5306b60e844e6936b12ba18941e283f514de0f8c52f4fb3817220727d0c0b914fe1b9440e8a669b3f2a1c6cf8f639ca2298a6cfc83b17fe367a728c8431515372e3a58ff70d0a1e24728872f0a76372c7b14f938d0a145c3a98f7d1eff275c4844f7d9f22532c3a986a30fea43e429d8c1d1519341e34287530d463e443fa80812166341a76cca631da721345454e53908a2a2a4e6c5170d0a02240428913122a23845b78239184240da2f6c5ed14d5214653985df0ba2294ca268a6a890b12142d442598d0a12fc36885c704b2172a28bc6eb15061bb453386e90da6145c42885dd14e5145e3758a8306c2145c529485194fe2a0c3428089010a022c42889a716de31544998f8309ba076423f89db0d52476c7294517939a1bac541834d06ba0d5c5318a5b05fa157c6358e7d0d86085410b851700160c8c19081ef07a64544139c2730a1a1cba73ec6850da2462c1a345178d0a1b0c10a8217016a002c28b872b0e5e1ff440d843900c6486a4e6c6ed14ce1ba453f86eb15061b4c34289cd1cfa1f4a4e6c497010a022ca6a82fd097e296c53583570bae136c4e688509d5f030c5294851913620ec4288c8b150d39f654187f51b4b1f545434cf594660cac51746c7965e39f459044d38cfe51e2110c2fd21cd0786a6a8f1e80df19fca7b8bf519c9001e03784d321161b1c0038b5909a62d040378b4b19ea2c9c38180a90cfe4c6c35286a3162e07840f5847f091a12543f586d700ca369441d80bb1266169c4b28221183a3aba67acc1500dd32161c480c320f243a48fd85a9213e50da363c06f296a134e642806f09a61bdc2f885f5008a179c1bf80b928d2001c43894470d0a02043fa82fb0fa61b1ca6a82211da5321603784d311471bdc4fe44d38be217d4022806f2766134c0378695870a150638191a889a72d042fa8aa9160a06bc5a585f1162e33d42f385cf09a6090434a8b351dce44446de85408d2b134c120800719161f8c04090b289a72d042fa8aa9160a06bc3208b4b0be22c5c67a85cf00de2d7c8798b350442228c00388710d2a2b6c64784d315e2258ca0a914d0c7a150234ac7fb05fa415c7f48cfd0fa601d434a85aa91472d7c0378709077601bc38485f10bea01141bf94331682173c67a8b170c822aa458281af169643cc59a82210bce2b6c4518c8f15e245347f98c9519093b4e28d8fdd1f653abe5a08b35221a42d2752c74b1c811cfe39b873f0d4a19fc5a74e418cfe4e3a5beca47140a2df2703c34315ad214e5988853165137fe2c58e829be32ca442b8b2e9bc32c8442b8b1a9bbb12345e74dd1870a3a926d6c83f1515367e541883d907a2a2a6b0ca7310822a2a330c6e709b1093617e8dfb098e3cca110c221049a377403783bb86e646a2126c62f049a1bac90442f182860eea110c661049a08843178b5e849b037c6cf806e844319846b086830cfe48540378631000e2fec88a862d279207ac1788dff09260114126822100fe0b342ca94629ac336b46b09215000e4454a7b81eb271d35864018d609b5b200c9048dd100dd19866d686611bbb18bc9044dd1a22a18c4a3a466180de19f438186611b7f51a46dac0b910e136b633e862f241201bc38182ce9b3f1c0c06f4d6180de48226afd1b9064e01549c74d1d8b4616747fa4d1b8ffe49ec7b2861c9a231ba406f4cb98de6037a5cec2fd173919ee2f28d47203216a451e804300ea0194258867a98c31a8c9e7876a801f003c9044bf58dda037a007cb4116ba2fd458b924316b221cc5828c8b18c2003c9b089d718de16ac5548add018a37746288e071585003e2c585dd169619f48b0835d1136269c5b78c551266003c5548c6f93ae44ba630c9d7188f12540028c43905a317c7e64bf590e62fc624989d70eb316ac56e80c518a2318441643a58a261d6431983a490bf31fc42f83449767536c5d9906a92b302d42d445f7802a1a342fb41cf8fee18bc41540a38cfe1fec9c78b9312b21f4c0e780a3202616a44388d5e979f02f43e949598bce19fc3fd938f21f22e4c289895903de079c03281391745256633f87fb271e43e428c8b931a36199a476c4031395138e1f49043063e1aec26fc07b22dd) (ReplayFast.packedGroup 6 0x12c0358049009a041c4fc810515061b7453f88450eea40dc4c689891b26324c60487e10b9e437c35a863d0b62125c2e38a6a87c729cc545806700d2012c0358049009a041c4fc810515061b7442383e318aa269c3f085cf0bba275c7d143e395160414541884700ce01a4025806b0092013408389f90dba022404282391f0607f40ec8a5b074a298c1f1883d07be243c52f8c0907fa35545eb8a6f1d4a29ea1f1c06700d2012c0358049009a041c4fc8089010a041454186dd047207f452d82fd1f0607645458847010e0c7c1928367015a294c2f08cab0fc10e9617e83e92431041653983e314ce0414543824114fe019c034804b00d60124026810713f214545378a8b028e0a4c31787751096298c9e68a5f201e19fc1d291328a2b0f8c533806700d2012c0358049009a041c4fc8105150e090453f86d904460224045851714a6528c28a8a6b0bce15ec5318ed3230a096c3108993122e35ec3d6883d018a24ec0114517808e17d45388bf7016d14561f18a67020a2a1c1208a7f00ce01a4025806b0092013408389f929460d541ad8a6b14b62fe453143e3951629cc0338069009601ac024804d020e27e40828a87048229fc36c8775109640dc4c48c090be2404440e8a6f0c8649d2082c10507c6200c1d443e387c629ac0828a7f00ce01a4025806b0092013408389f914ce29cca508a8a87c70f8c47085171c1e041453f8dad00ce01a4025806b0092013408389f90db2200c111808501162a2c3ba903713123aa46048a670a2a20bc70684da8a2f019c034804b00d60124026810713f2041453f86d9011202141a68369047207f452d451594ce011c42843e3820a29fc6d6806700d2012c0358049009a041c4fc86d90112022c1f143ef8eea10221f1c98d0f5a1dd45454105820a382c5314231989224b2082c223086204141a6835b15ce294a082ce51020e088c082936b12ba0efc1e283f514be367c17f8d4b09ee446c62b81cb043625c4969807f058a0ed41d987ff02c2004a082ce5100ce01a4025806b0092013408389f901120214489890f122e23846048de5020a1b4c7d08a8b07c632740ec8a5b03fa08c21f1c06700d2012c0358049009a041c4fc82231e324f1c04f8d2314b5027e1b4809e820b238445a806700d2012c0358049009a041c4fc8089010a021c7c1823903b207c40fe8a5b05fa0da45e38323018e02b40828eae870721ac77f4107820e088c17e838307c60a2454143e38706041ca6a87d5150e0e862468c6e8707041c17e8a5b05fe297c025806b009a01a4024806707424f1c52983ef10760f8c5438517150614541c18a6310d22a2c53f8771081a431447d903687070e8408382ff14be0bf452d8a5307de0f8c54385171506145441d83830112021c1fb84411226324c90087e08a2f0224149886714de298c545902114e50f8e1f7883b020e0bf452d82ff14be012c035804d00d2012403383a1278e022404583e3017229fc01187390f5626246048b8115150fbe1f78a831b4a145c53f83ef1506294c9008515020e0bf452d94d507061f3c3e885871352394c3f045879bca329c04280870116043406380d314d612fc77785cd1a2a18f4310867314e5145e1f781070f9e0f8c4d28a868a2b041c11186d30dce161a1f7c517020e1f3c3e8804b00d60134034804900ce0e849e382230112022c3cf8023184e298c1f785150f521b4c37285878e52299a28ac10705fe297c17e8a5b07ee294c4ca8889227e29ca1f7c7370e722a1c37585868707041c17e8a5b07060d545294383820e0bf411a8a83069a088c50a80b6846b0d5c17e8a5a820f041c0ec83a101120214045867d0706299c1f78a830dd61ebc53f80230dca23947c18235069a07c484b87f10d9a20ec2e784970a2a40da472c6eb0cfa022404588e511c22fa44c687ad0f5220ec39b8bed0d46173c7d947af87de02e454143ef87de2a2c25bc84714e50fbe545838314ce1b9c08381d9009601ac02680690092019c1d093c7011202141f78a7f0ee240dc4c6898911c230247c18235218a0d341ab81f107ea0d0c52d43ef8706299c373810703b20e8437483ef096e3e0c62a87d5134e2a1c3f0875d0ff2173c3cc44b78dd2041c33e834d06ae0d741b08a5b14c6294c0f781e718d642ec7718d0f0ebe1b248ff86a3064211cc05a43ef8faa10cc543875d13ae2a321c1c107096e0e0c0ec83ef14fe1bb433e86e31ca6022404286cd0d9207c43b6823522c640da25bc3830dda19f41d084931f764f3c83884b71ff22a0a25bcfbb0e6e0e0c53f84b7020e0764044808b0dc62454470898d1ca61eba48ac089010a3e0c11a834d06ae0d740f88a5b14c6463c1a1438387060fbe3bb8a82870719f4a478da4820f0e841c18a83139a041c1918325069a0dec1df8a6326d624545b78966820f0e0c54189cd0446030c5298043020e173c76c83ef06f61fc442886f514cd0fbe1d080b914fe0fbc4ca888914c60d6c9b5895d077e352c6cf4ed987062a0c4e683a10482020462c8a7f14be298c1f7835b132a22244ae883d07ee352c52d49cd939a29fc6d68a871db231661f492fe939b09043788bdd1ec62a1a083c38315060e84083896787de145e05c8a7e87df1e7c01183ee820f030c52980ad07062a0c0428087131a22d40878107069a0d541ad80c7063e296c5318c33088e))) (q (q (ReplayFast.packedGroup 6 0x1bc519802f006604141e5406f8116291c51b85d32706022c5238a370ba6293c019802f0c8e16ec018894d174e326451f86db00de28aa126c7d5149508c63ea8a468117293c0458031006628dc3238231129a254445c8ba71202258c4df8c99147e0934521824114960fc44208a17199e17541fa8467143e4ffc5138fff035e00a433a862107d5119e5278031005e33b47f9802887e317d46958a1f1e2235b4513424d806200cc35e4231949e28dc323802f006616f20a5c84b105d022e0458a470da600c401986fb0e02290c51b8231145617447e9410592ea231c2de8651149d022e3698031005e00cc83a85db142e175c51580898b9e124c5b540878d061a044ac406b827202aa034c2fd041e46041b2917b15122dfc190406795f22cec55b921d1af90136138826b027a04cc288806480972cbc1208b3080932be47308b3a803700ac00d802d111d00ae0158a83096e052c5438a8b01120fc4535851500ce01a4025806b009201344fc810514ae021c0458a73049a175477b93a108ce257c53d8c09133a1db43ba8a7f0f92298c84e83fd14b6297c1f7c305134502265298a8b07de00ac541810514ae0e240448a7f0e1231d2044c06700d2012c0358049009a12dc4fc802b1506022436b8cd914cd0fbe0158a8323f629ba0a5c02b15060fbc537814b23f6294a0a5c3f114d600ac54183ef14de29cc126814714c62a2c1208a7f0a2a019c034804b00d6012402684b713f2041452b85d5213a3bdc52d896502961c2c36b8a6687df2a2c1f78a5300562a0c1208a7f07e229ac28a806700d2012c0358049009a12dc4fc810514ae54248878a6687df00ac541824114fe041452b83890bea2a2c802808987e229ac28a806700d2012c0358049009a12dc4fc808901160fba28ac02b15063584543824114fe2a2c4258a72896f00ac541810514ae1bdc25b883b1ac912de545810514ae00ac54186f7096e29ac60880b90b9e29fc5398fa1049a119c4af83f5181246046b78a5b14f61034342894714bd12de0828a5700562a0c37b8c110056179c5414467810e022c1268991199d0fc60828a570056305454141078cfa51da042c13b21d500ae54584b714e6041c52d810514ae021c045802b049a1f548298a8714a607b4061845e80570fc453385dd0056041452b8085010e29ac3ea8a8703da275c8d78a5308be02b456e80c5021e34ec62888b714fe1aa449986e11f65117e4eb85ab092a12340028c8687e3041452b87d5150e1c140f6849313ae1a9c1f1cadd0b550dae38281ed063e1f4466e94d485df2b7435342eb826e0192083c107020a295c0c8c1ed29d5041e0828a57036a00ac5298087010a041c0828a57210202b40878ca7135222dc4998a7306ca01ac0348067009a0124045804b14ce06444c289f90db61e8426e87d510ba11fc56e8a87132e29fa126c647151506d61b2870523510646529810514ae06448c0917b0332361407992d32101064653381070056041452b808500d601a4033804d010e012402589f90db63ed449b88bb021e02b48404107820e294c2f08a72820f041c1268a6a820f173c0828a5706ca29cc2f685dd032100ae0828a57069a29cc0158a6306be0d4c5298a5b020e173c2e985dd14d606460c88a66820f041c53f802b14c60d4c52d834d020a295c37f91a8820f00ac531835314b60d7c5298a7310c2041452b806b00d2019c026804900962a2c0838a6b061237ec1fa820f13f21b543ba814b1d71041e545802b14c60d4c52d8a7310c20d340828a57010e022c323867912ca257c0a58c090dc229f45338a7b0cfe041a015c34d020a295c0da8a7f0faa2a1c0158a8b05d6296c1ac8a5307c61dd42aa8a7685d7041452b823583da0e920a5cb6f126608d2015c34d00560fa40a5831e80570fa43e7810514ae00ac1778c1d105100ae1a6810514ae00ac52d835914a60fa422f846702960c9c18f81150f9e0c04124882708c9052e08281ed14ad00ae1a6802b07d20bf422f923508cd00ae0da8a7f029629cc42e808701160bac545802b14d6174c33c896312ca383c5b78235846a40da015cf45020a295c5458a73069a0dac79987cf00550dae8c785751b6500ae073836b08be4adc79988770eb600ac05e85751ddd0bae5458643177629ba0dac10514ae0d340da8a5306b2296c6d282f5248a0fa443489eb08ce108445641b5836a296c3ea8a87018649120daca8b14e60fc40828a5705d60d34194851522a2369417a886913d6119c91b81b7036a1654015891b232514565458a7307e20ca40828a5705ea0d343ea8a8707d221a43b1845f08ce460c91b81b50a86464c01543f1820a395c52b43e3908a041452b82eb14ce1b84044808b0f5a26246048b811d56297a11ac76d020a295c042808b0ee21dd453d8a77041e1a143688cd3092e1be426d8a668297041452b86e10daa299c53b814b1a61041e3829186820b0414541823514d6041c126c5d314e5041e11a8a6b020a2a0c1f1835d14c62a2c0338069009601ac024804d020e27e4043808b14e6211c32393a10cf229ec4b28b6f049a1f5453f896d150d0936545806700d2012c0358049009a041c4fc810515061b74044808b0eea1eb211ac10515060f8c1b08a5306ae296c11a834d020e088c6fd824d03960fc46d243e3820a2a0c28a83e31b491456545806700d2) (ReplayFast.packedGroup 6 0x21e6016887890fb00ac0168f2490f700b443e4875805a21d243bc02d00562dea38fc02d00561c7a428c02b005a2262424c02d00562f0a422c02d0056224a036c02d005601b241ec02b10fd209e015889480a700ac029481d805622423e4c02b10f51ebe015888c8f5700ac53647a9805a00ac68c475b80562e923accb49164a2c549278aa70df3034c6ea43198da20c620bbc62f151a05dc80946d195f24e3457a46bd891a04e48eb467395e6427454b46618df617b65fd91d68ba71b7c61645bb8dbe07f44418f8f094634122c3c3d32185130e1a384c306851556a468abd24fe2cba28ac6511b0d135e32092ea896f523459093dd1675123e5678ac710c6216c56a824115b112166048b8b1d6a2842232c6f90d0a53fa1e5cc290c8649921b8c3d321fd0bd636e8b4485231f6490b4253a2aa0192126c2bd0521092e86291f7106501be12583e500dd092e2f980c3020a42ec24785a882ff0e4c1cc815502fd08c6082920c80df4834a6a85f300dd0416a6a806f81861212016c105148e00b4126403383de3474354402fa9aa53e2016c02d144e01bc51d802f1f7600cc52181cf90d210cc374875b26b220b41798c1c806728dc0828a4700de28ec0178fbb145617740168a2710ba1b847e9892d07d2275c604900f039e28fc51994cd149d00be51b806f14761cdc3ae8753148628fc52787710066469401785cf04962f7c53e4033820a291c42e8a2b0bba1b846a492ed1fa500c63708d48805f04141298a46805b0414523824d020a291c0198a1f006200bc28a8231020a291c0198a1f06a601bc51d8031005a00bc47e8c550cfa0bd45218ff1291e076451586e722490bd61188105148e00cc50f8353006200b43718d7c846308c45258a1b05ea285c0828a470066287c1a9806f147600c4016802f066623fc90081ed194e042c056845e85eb293c0618033143e04145238031005e100c87e88ff1b2e231c4df8a37222628cc1188a4b235a404c51785cf049508c608282308067293c51b8105148e12dc517806f147600cc2ee85e114563e1c50b4033820a291c25b8a2f05ea286c1ae884900de28ec016802f0066285c1538ca7135219f423287e114561b4c1314033820a291c25b8a2f05ea286c1ae884900de28ec018802d00663e1c33e8a2b0dce226c1e58370896f041452382f514362124016802f146e174c125864712a222e445d89bf054e3ffc3ea8a171446292c18283df1b1d11960378a3b0cfa0414523835d006200b401986e7113645c41e5c9a703b231544998d7d0cc2290c23f86e90d4d0dc60828a47006200b43738c3511350bd60378a3b0dde0bd450b837123510bd60828a4706be0bd40828a47116612da17ac105148e0bd42d7806f147651543b6867d109230245ea8cf51c3a288a17ac06f147628bc1b28984820b01bc51d81050eee28aa125c02f006616ec3238a4e820b092c51781050ba228da082ca4f049628bc0828647146d04161258a2f05ea133401780330b7625344998a37020a3f4a17aca4300de02e451d424b84960da40378a3b0dd63d2c50f883b149e092c1bf8a1b00de28ec05c8a4306f6289c1708381142e0d34018802f08060cd46cb8913204e28da125c06f187e28ea082c06f147600b401980b914861b942c58a1b2366135a037c24b020a01bc5178031005e3d2c62086d3069a0f2c4bb890106660da450f424b820a01bc517802d0066291c3ea8a4b13ae2fc48d78a2b142e1b6c2f183cb12ea2fa426c847f0eb1041651b824b020a291c0378253945e179464489d70499092e1258587020a291c51585dd1fa624b45e083ca849704145238555148621a4126411583da0ddc17a86ff2162094c12585bd23a64b941b58465008a045462d45bd86ee1bfc0f682f504a642c48a883e70ebe12b435586812372124405a80448b0f15540828a470da61b5436d86dd148628ac50d81ed06ee0dac8a8875f1d1d15560828a470aaa292c2c386d30daa1b6c36e8a431456308c50d4587944e04145238587143e0d4c018802f00663bec35c4587820a155452588730eba161c7bf8a228b0f04145278a470b0e286c36e82fd0aaa292c513883b00660ff49d28be1147d161e51b806f145e155452581ed25ca20542de8a1707be288c1df9081015a04142c38a27148e00b401785e1021622d44898a61149d16f6840836519a202d42d8c6811be9161e5138a47069a0d7c1ae8a171436334484080b510e61a0469d4555820a08c228ad0fd0806293a25bc2fd005a00bc0f681b52102349c51580ad142e178c085446795ba16a20f5cbb51af904160828a1b006200cc0f58a4b0482219c0408a43149e289c51187750db23734a6d41eb949e28dc0378a2f0d5a07ac51991fb0bce285c23394830fca4aac88a8f6f002d119e0378a2f0bce00c40178033188a32741a6837b143e289c201833511fa365c5d389131932297451f83f1973200a20f5c83b00de28bc018802f0c86179c0f58c45193a0d341bd8a1f144e100c77c41eb806200cc36986fb14861dd46e9410580de28bc3568e5d06fe1502037c06f149d022e7d281eb183901be045806f146600c401780330ca216f44a68ba7193228fc0828a470daa1b6c5218a2b0cfe1d2c6c6410580de28cc01780330ca216f44a68ba70062326451f808b0d5a19fc05487bb14564dfc36f8a1a8117)) (q (ReplayFast.packedGroup 6 0xefc46740858fb248243ea9115167e483c0f7883309e24e3c4df8b4901be2b746498fa51abe2c541a685dd0db61f8200cc7d924121f541fa82a1010a0a5c00c92a325520d8c76d85330c5a44540f7921a8a6714b43e692af1e0114b69c791d703de4aac6888bf500ca3afc2a6401987360814299867f25e20064005429787ea0a5c3ff8617222a07bc9628add271d0a5e15083f525464aa41b18edb052e1f349c78c3303de304c88a8618852f185c7cd91151e0200ca042c7d50fb248241508085052d0a8617f82fd25510a5e3ea94f716a21f64904829717f645745ab873707ea437c4de897b0e32095415090e107361ffc02a861685431f6490487d529ee2d4414b8bfb22ba2d5c86f89bf11720fd495192a90ad60a84031862d12aa169429685cf1866031c2e0943c85431dac150921a8ad71524350921a852f018406292a5091a1a84a6a92610ad502163ec92090faa18f414b80610c62031495280850d4215ae92892a2852f18f41fa87d924121f545fd852d0c2e187c02a830d222a21b48fe8d47053a0a5c73190e108c64a8a296c3f50ffe4a8c95483631866304c30c805510da53ca010c529004110be3ba842f105e26fc4de8d9312f61ad42ac8eb68a0b050c68d44f18cfa4e3a14ac02305291116340868301690f6e062845e87931d7c355439b87360f243ff83af239648440a143c9a5020e6c1f183af8ffe4454316860d07b6508c9f78074875b079c5fa86a687370bfc3ff83978d021f4a155c0d322e50a567a18b4e840b1ffc14a8205072e2e6400a8295040a050403d87ff05fe0ffa14ac14100f61ffc9088295222a2e8c7ee819d055616ac1cb850f0a36019413a816d21490e5e90894f520710aae3ff848d29ea472a14ac1410ffe0a54246830b29ea0e6c83442958ffe0504983814100fa1ffc0ce90eb052a1bac37d815f26424f4495c42058282109420e819d21d61ffc1028ba2852b01f49e794390d024ae2102c62d0ffe508c0f790b71b62168c56e852d0d4d080e3ff86810d060bc20cac7fb11023f3c135814325b105663e787ee82632d743fc8aed19e62cc43cf8083140a23bc4bd81310e323dc438d8b130e7a140441789c113862dbc6f281590c4e17fc441839882b3162c7aa867702b204ac0948187915a222a0acc39707320564441413192f633cc5ae809d168e531c7dd40af912a220c41b89bd11de0e6204ec79f167a33c40418e69137e364c6dd88b91b5207c43b88b31013a2c8c0578abf02622a9451494a520c2307c56b41318e0a1f340c340af967a33c473489bf1b261dc43cf808316464e2c5e99025239e02bc093c493266502be5918a05154a28a42259060813b125c3e6849304c617945e587050b8e066c55f866503fa15ac56b84f11b66010a001ccf10ee21e7c04181f10ffe02745b787a712fe000c38c409d95da1f3c4e08d171d6620dc5808ad707ea4ca2001c2ab0ffe2bb42c58b130b12160c5ad87710f3e33c40418a05038e097404e89bf137a270c6cb8d93136625ec6f28717000611bc6a88b47015e3f1455281270c5621fc3d788d7040a080c8504127954a281440783c9240222fa057d11509265102001c77112f61c5c4d987ff15da17ec2c4858316b633c450280030c421414407893f0792014a04eceb3106e39a4208820511b21c7a001c7ff15da17ec2c58b130b12160c3b88a0512f61c5c2828fc5127e240c55280531092000c44680c9015e06ac093809d112d01ce26084bf0f9a04c403a80c50d82079c0398cff0d5201ec3628df9195a0eb49974131898212fc3e787cd088a06549f686eb0dde04c407680e10b863fd42d4838b092a1a7c9284131897e11140ca87cf01560ebc09885ab02ca183c0a44131888a130425f849502620a520cac7cf1a060654055444589821f3c3e681e722ce01cc192845f088a01ec0cc819d08520efc1cf923f0b920a542e785e902de16ac3918479195a08541c547238f9e05bc02f84b9092e1f3413b872328ee3dac35286d30fd21f5450d8aa48d831f3403a85a100e606640ce85c880e7002c03982c719590a5603281ef0f9e1f34192926108be0a5415191d7271e1b0492f880094372c0455f835b092a12e458984c1097e03ec1fa87cf0f9a017c06285a7167a4bac2e181af0262079c8b3832524c20e2c19c83bf195a10f4163891704ee096c3918f6b16a904c63e787cd0156058c09883250d3e4fb250bc0d315f22c2c201922c942b2ca48468af694231dd46618f5493f33a5458e49eb8ce62c1a4e6c28505c9269643a87ae932f21443d7499583fa0d3c7024991958226165928b151f122a9a4accab312b22ad455c8abd151e54245584967961a2c745958a9f01a61764254495d83fa3b524accabd107e2b02015c02b16f91d160158744911700ac776402d805a00ac445444b805a00ac2254059805a00ac02c493b805a00ac8204937805600b479e41dd805a00ac0ee4915805600b48914563805600b42b14417805a00ac20b48e580564a4a45fc02d117d04be016802b025d1276016802b09391df6016802b0ef91646016802b0b2122c60168cbe915b00b40158e34913300ac45843cf80560f3a172c02d05c92256016802b171d224e016802b214d22460158a74911f00b40158ffc911b00b40158fc8910700ac0168f02836300b40d8487f805a400a001c02d0005) (ReplayFast.packedGroup 6 0xefc9048b57160605a495189c511123cd200ec4fb003a124c048c29707b5007627d829707b612540028097107613ec14b83db092a001404b89d709061fd43e7848d121205cc00e856b10d23c7c0488ae5161605741b190a3133d15ae00e8b41093613ec14b89d709061fd43e6890902e6007400c856b1a762ce45728b0b156e0ff41ae889b1342267c4778c0917aa3ffc38a8601073115ae14b83db092a001404b87d910e50f2e1fe8fb082e7173c4eb90e914a100763ec801d02e6488c52889d7235d05ce2e789d71911007600c84fb02e60072147c4b11045007600e856b012f275c621401d93ae17ec41d829712120f6c241847f0926125424687f50c1a46bc00e8869012207841b1809702ba269c4cf893318120a3c370858b09ba0f2c554803f15850f2e2fd8643079620ba147cb59079627da0aec091069a170430740979622438c58b8599161d00764eb91af102a1fd43e787cd052e242441d87d9093621cc69d86130cee269c4cf89a91356324c62a89331812329c44486bd003a438c58b8fff15bd007600e86e70d822d4c5788aa9035e00fc7f18f6d054e043c24b81ff018e02b404b85cb0c7a0c940ae81d904ba0b6c1e09121051d1b0632182b9106635541f0929f15263dac49b946e8d7b2b0c6aa8aac8cef1f3c3e687d90fc21b4c8eb86a5018a53e40f3838b02b2195c33b889b1f3919de58686dd1561195e6668ee318e2002a306c9d7052e120c3e683db0926242441d87d9164e3b9c5708b070c1a126c4398fff1a7626fc5598c9306ba226a306c9d7052e120c59387f5163e0f6c246883b10d22c842ccce910b8105ce00c87d909f616bc31f81731b2e22e464985b5092e208c4eb94d50b320a5c41d83db0906124c24a860d086221a404885c103c23f441a6860f91362af2306c7d90b3220543fa87cd13ae0a5c484883b093621cc69d860d069a41e4309460d8f9a1f643f086d30f321a942fc81e71b1e3d04982889b1aa517064eb80910fba0d341bb83db0fc2124ca28459993ae2fc46238bfc812353541f48cef01220c7a2c1c4fd29a21ea4155c5ff01a905ce00c863f09f626fc0b98f750b5e1f644eb83e9201e1f74416882b12120f6c41d88690f9e124c24a848d1e3e48342fc85a7015a01d49138c29162e2b0c55482ab15b505ce27d81730ad7001424a876707b514ce33f872a8a5b15742ac8dea82e700640b9862110c226fc31f84fb0fba403c21885af0fb220b441587cd0f9e1fe44398d8d07b634ec246852d1d6a0f846c786e90bf21e62296cd8d162e2b0c1ae889b133e1abc2da8cd5092e2d2ca308f6b0dd21e4477181e723ae1b3405d902d043105ce4308431137e258c00c863f0fb213ec33a8671035e15f40b989d70a5a00143b48a931ffe2aa2296c4950ece15320b9c86112c618fc33a81a112ae181409289d718de030c24a845f000a07bc0b944f190ba36e42ee8cbc81ab1ebc441839904be098442880d510e90eb61ca83930bfe1ea2150c1af06be195c3d0401989f6006415083ad09cb18bc3fb8483951a12541ed43ad8542006427d89d707b612541d68005107620b21edc9d70b56031456e91d70d5207bc0f3831d00ca01d4416854d10461ef427285690b310eb600c82a113ae24245718493092a12345848005151a5354807882d0f9a440459683ad00ca475c0f786d308be0c7c06185a1069a2a6c3d085e3133e26a46048ca707b62cbc7b090c5159a0d8c27443db88be030c05687cd13ae24247b588691a762eda1d6c01913ae1254002900f165a0a8454691010f9a20b42498b09091a242457187d9029e03141ed85a7137607b40f3869f0b9e0d3455a889b0dce269c4cf8b6f18120eb4434849b09d22ca47ff8bd517ae3ba43b68b2b235e056436486cb1a120e2a1d6cb2d13e22cbc9328d6f28a643147f5855b11050a8600c829793ae1f72035c6a10b5500663ea8019166500c6a6a8bbe803313ec00c806b052e1f54a7b8b510fb24824907803122ba1c545fd875f018a4a9424686a129aa49841928aef077e058c1c9861911de18f492540318fb2482490787d5167e0a5ca7b8b510e6e20c44df89bd1382271445c8c9312f62dbc444871904aa00c45fd87610ebe03149528d1f0b4e124c24686a115de173c58a94d506460c94928834d077e2c0c44d8a611582348455340318fb2482490787d5167e2d5c0188b151912124c7e2901917ea173c2d58b2523fa3a8c56e85b5036a0eb463084970086120c03a42978faa53dc5a887370fb248242a58631222a2cfc9078bfb16ae457486289c116de02140188b1509262fd463040858fa22b7485c406b80321f543ec806b052e445404291fd03de13c49c780df0f9a1a0434186ab0c3e0294a15429780d600643ec92090faa185c30c87cd0ff64e3c5a881ed03ce0a5c35185a50b561b4c68885cf0186476c8ae8831181627ba14bd2ab0d7901ae00c87d50fb218f40428297054207b4560806b0a66031456e852c8a671f6490487d50b4e16ac2e78493092a123458a806529aa3b6c6f98b0310660d746c4406b83ce0c3c18d85a70b56124c24a848d00ca01ac2e081130bf10a8672084f1271e0e6c06f87cd0fa21a043418add28361aac30e8325177e04e41f94297803218f404287d924121f5402f81ef0a5a390427887cd0fa22b741cd924f0c3a0c945778839024a)))) (q (q (ReplayFast.packedGroup 6 0x30e490441858faa2c5401f82230bba0d643f0899f1716269c4998c550d6608e473b828510920b94495858b1ea105e600c801d0faa2cfc08d8aa702f62b640828b150bba0a441ac87e1133e26a46f28ca7171630244d3893318aa28243ec84170b824e1c79d82a1158200fc2d68b490bfa05e432586b3047239dc142899682f32e2c0c28fb702f2033c2ff889e8c9707e40f8803f14122144904891f105e3a0c3b68d4525ad17f62ac855109b50a863ea81ed06ee2c0c52a86210b561254246926129aa2bbc19283f7077e0a822d6c01d0faa041458a8b3f0bba0a440bd8ad902362a9c1ac87e11352329c4cf8b8b134e2e9c4998c550fb2088c01f81fd173e36741c58f490d660ccc11c8183055a16b421889cc8b8300743ea8019167e17ec91e4417803a1f5400c8b3f02362a9c0bd8ad9020a2c542ee829106b21f844cf86af294a2c944d48de5194e269c62a85fb1fbe07640f686b3158207f44e38b49247a3f7c0f68ac1154e2cfc50485fb270e3cec2e08b03082e0b6c455881c8b833f7c0f685c10b56125424686770d3e454401745c18cfa2cfc310867125ae10cc374863b23323b6a08dc7d5003a05ec56c80c302360d341ab85c11fbd046e00c85fb003a1f54082811b2a2a2c940618291162a2cfc2ee84fb0fc226844cf88f10d5e05f48de85fd018e125c7ba882306f2535476d91670cee02ac2d5812529a517f600e87d5020a2c5459f85dd05221f844cf8c09003205ec56c87d92226482208dc0c3219e17a48d78495091a3fd431d94d506fa05bc0b5804703ce038408d417b852200743ea8105162a2cfc2ee80190bf605ec581864b16ae053406194eb0d8a42040ec951515820d7417087e109e2269c4cf862116de315435785ab1de608cc95d86990d3e30820a6cb03167e177455392e106be1f844d48de51d9e17f40a646c581860d9c2f48ff48c9700743ea8105162a2cfc2ee8291003205ec58187d906ca2b041ae87e113523794653899f0d5e30242fd9209247a13ac15c8d55187220bc57783f50aba2144453841706ce0bf4799914f08664aea20bcb3f154e4b8401f903e86cb1bfc0d8c365235105ee3ec82fd0faa2c5459f85dd0bf610c41b18edb0d82125420b908104423f7c1e981d915de16ac310864b0866482491e817b154e4cc4359899f03e230241a183f5187105ee58a8b49192e03ec6a38b2525764efc6eb890b12921e140bd88f11fca06c2325c7d90faa0bf41b18edb0d82105c24a85ab0c4208841e98aef21022b041948b15167e17742fd8b5725ae482491e84f11b720d844b1896112ca257c55388b911e22dbc6048d470c0a3c14325805b164a04b444c817c8d83527c90d44178faa2cfc58a8525092a1b0496b87d516ae1f6456e843105fa0ca42fd9209082e395c99388010fa5105e3ea80c3154e02b458a85dd14122b040609331007e269c4cf8b6f126630247828e830c9630e44908183111a105a360c0630faa030c5538add015a0bf41b18edb17f6338c08181d913ce2b02230c05f00c216ac2d4816b0bf242ec1bc846129aa457c08c4677892a12348a8806529aa4f2a307c2072405183602a85aa8b5b00743ea8105162a00fc1a6855d0f460b8426e84db1eea11ac0108363123e2b644288fb72125060635490170d55057624a848d00ca02540a789a4820b0a440ae87d5003a124c00c85fb167e06042ed86d30d3a1bf437687052a264cc40618105064a01542d645db892616a456e8dee830300743ea8b3f0522057424980190bf6173c2f285f3164a54540c085db036a2b0430692e10c1e1b8c5ab85ab018a2fea307c0430e6e124c4f789a7133e26a45b786af1bca46f433c84970afa13cc37e86ed284a00f4878460d8faa2b043ec82fd06c63b6c6fc8bfb16a22d5c37189ef133e302453e92088bb71f545538b2515b23a8c1ac80d312a2231c45d890113520ccc3f086d30b5602b456e810b0d4e08bc2e0c1ed1581060600c85fb003a1f542f29515164a17cc2e78b3f0522057427d86210a96167c02a863b029e05942e091d304423b5c0c045c18faa2a9c59f8b0325c209444a98ad912c60bf445c8325237a05f40f3838f892e031c2b541818faa00745538b250032474c560822115b23a8c069894912a222e446388f1117624044b189a90c0a0cc482a83330ce21f840c0822f0aa2042c43b809911510a4600e829083bb0ccc095812d071e07d40ee415d803a1f6490b815c8b33031456e934300c905763ea801d1f762d240b98ac10dba124c00c85fb09f6057403185c103ce19ec5928599018601d455388230bb6125c4f7899f167e1abc8de45998faa018c0b984930bf617040f3867b164a3eec5a48ac10dba16ac2d486210b9e17cc59f951513de26844cf88f10d5e18148de817d1d4604942cc45c18faa3eec5a4817315821b7424986a91f4a19fc3418add2372442c37e90f10cf616ac1a685cf0be618843f08b3f2a2a2a9c67c8a5515b20d8c7ba415d803a124c00c84fb02ba170435486018fa22b7419245c18faa3eec5a4817315821b7424985fb03de079c032867b018a28f459285ab0b9e17cc0b28b3f2a2a27bc4cf86af237a05f47518599892e031c17e856b904602aa0aec7d5003a05cc56084931f9e45440ae86fd1b1a3e9456e8fc70b5505ce0f687051f4905763ec801d0faa3eec5a491511f9e) (q (ReplayFast.packedGroup 6 0xbb43e2422f886619f49cc8065018a0a642d581650bf246644d78f410b8602aa0d5c3550032281436984fb0926176c2f285cf16462cf497b80d31aea254445d890117420ccc82a81fd03ea08bc5a38fb7021a042c33e944119fe50ec0d580ad03ce16ac04a911501622cc4453885109fe21d202bc6d303da1cfc24981730d4e1f4456e80572172416488a879182de18ea39fc105027e006455286d3008a1cfc33e82cf0f2204fc00c8b2315ae2a945809209213a2cf23c8cd63091a5354369867d059e52043c891df01051e466b1848d29aa520424a867d28ee07b43d1890d273212b43a58ccd24c209dc005847902b11cfe00c813f162604143698b4717121b5c1bb8f4f00322c4c5a38b89069a0ddc0f682011679156e251889c840300645808b5507921e8c9308aed078a2b5c1fb81af0bbe1e4460389131222245c6cb89b311de37947108d3d236a0e4c33a8201019e1cfc14187130ab601b481e47a3818a2b7425643c9892a0f223c8cb011dca202c75292091afe24645a7413f827e1e1e9e4801d06fe443c2a093b482f74f241c28cd9008a3a4c00e9341276504fe08286d309f605ec2e785f10bce04fc5ee8185266a1d84223875b1565111e003837b21622ffc323899d137e22e42da85b7092e031c41194c300ea30cc22382208ec30dec33e876d00461b2c40c894700be3b6c40d87cf0e691d6e58386e5164104fe0bd85f1020a04fc8ef864b10b62adc05c82ac827f04fc0034251953e2cac568862504a1192e5798761155d04fe0bd85f50bce17c42e78105003213ec09f864b0eb62bcc3b0c6df01722bea3adc5cf0be2179c2fa864b0da602e433b82ad0c8e1c8c87688b9137e3ad487b933f0eda02a433f8e028e4702e41b482fd216225c486c8d85011e01d41de8320855b0ab45854677960e1b7c58e43bd86d20bf405c90d9018e191c2db88b9137e333c7ff83f50052446c1ee821b0cc20b143e683bc8c972abc55b8ab1151e2acc05c81af0c8e427455c8aab094643cc1b482fd156a47bc9659388827f17d42f385f10da606144389057027e2abc5478aab213a2aca09fc6d30be2179c99a887120ae13bc09f8af30dca2bfa277c67d0d461a9424681e71e163d042778cb0827f1b4c43887ed0be2415c99a867d030a179c2e787370c9633fc33b81e706360c3c3b680231e8216ac4d19321092e188401487b11dce0f1409f464b8bea1b4c2f8887120ae419c99a867d0bce125424685a10d42498432586e5283119de43887ed20ae19f42fa85e70be2173c67f93cf06360c3c2d5862120e244544d18ee7005250649e68dd88c972a5c5588b1115922bcc17084030c96498406280751032019414a92f52291192e57980291dc2244c8f28d971a7e2c1a0bdc6d30fe21fac0bd8e10830b2c2c55b86e5167505ee0bd80b9030a2c2c55b82ad8dbe2cda0c2c10502f6061424694d50da61fc41c08c9d0172001c3f5886b092a0d3441d82ad0cfe2b7434c85a724c20c9431080290f620efc2f68d970b824c1406390491d16242c4fc45ed920a244c4db83931c7e1c4c40742ad8da61fac41d886b193a1fc41c094d50172001c1a68661018a169c0b7863102ca079c05580c70b8226fc156907f186e2caa156c6d30fe20d3464e83810b8226fc3f5883b055a23fc65385ad0bda540c4ec8aae8bdb1b7c0fe8b09053a2bca156c6d3193a1fc41a687eb10760ab420b894729624cfa2e0c8b51b2e0cb420b85ad95222b245638f471555105e1998fed27810cb683f833115a10ab60149305259e342c36f8ad0853b444c6cc8c80830b1b4c3f88185053316a451e829195ba17b20c2c6d3266a33fc18d85a882f71b4c2ed41058da600645ad8105169205ec6758ac10dbe176c58a417b80322d6c0828b490b9e17c42f385f5162a2d8c36f86d715822d5c73083b91cc22c9459f837316be4bec8fe890b25460c144d191ef16a105e61b293b2820b00640828b5a829b0a74740411b84124cda084c05f28c60a6425641058da602e45ab801d15821b9458a80798be2176a00ec1ed21160dfc6b185a11fbd00663ea8019003a041458a81090fb61f7c37386e10db62b045ab8b4903da0d942198f6b0e96358c56c8bfb00f22d4424680c51606140c27e94d51a4249841928aef077e0fdc08d92e10879046e56c8b0315de0fdc50489131222365c4778ef507260e5412e81c71129042600e87d5020a2c5400c8291023605e40628add030a2b04084947717f601e40a68b5682131f5400e8185158205e40568019167e046c553817b15b2041458a85dd05220d643f0899f1352329c60485fb1692042406782ac82132a9c59f810925c204542b042ad8faa00740bd8ad902362a9c1ac8105162a2cfc2ee82910fc2269c5d3899f17160adc0bc8a0909f6032c15682a10aba1ad215bc2b726d10ab63ea801d02f62b6408d8aa7019605e40828b15167e177414883590fc2267c60489a7174e24cc504801909f601b44c382a10d721ad4196875b1872140c2368d830f0d0a8624b82a0830b05e4056801d0faa041458a8b3f0bba0a440bd8ad902362a9c1ac87e11352329c4cf8b8b134e2e9c4998c551412006427d803f22e617f408780cf019606bc0c28b491bb62e7c24b82ad0543208c24e81c100e9061606787d5167e2c542ee83590fc2267c35794a518121f643568185065a) (ReplayFast.packedGroup 6 0x44540f7801916ba481431686310232037c5a3805709f620bc4df8d930d6a125c41194d5075e1dcc5a782e90bb6167c06c42e989f6015c31e801916ba481441789bf1b261ad424b882313822dbc0f78b3d16b62c4c6c08e2f16462d5464887a317f60ba4909886f26b10e6e0ba801916ba046406f8b4709f6187430b81250c7a0e6c576941b257a16ac24694d50ee62d3c3e992050d3239a41928bbf137a0efc1e58b008ee719fca7b8e448737185c836839b0d7f19fc40c412380322cf458984fb10460cdc24b8b2324464bdc790411982321bac08c84fb02461afca40859590465352240c5b70b6a033424041238b2a048c08c86ed0bf1165609185f50bd217cc0ba801902321bbc55f86e916aa476c6fb8ad70b9e2d6c33e85951602201406185ab25563b943b948058b9e18843b9c4832411165600c8b3d1626162c97b8b23140a030c02b84fb1d560de45768fdf03de1a7434f90f917fa25545a7862116621ce46cd859512c625844b28773117223c45b786491fca40ac48a47ef85fa363a241c40309051f7e1be91aa8d7f1afc3ef47e980ea169a091c0190fd204643768b130dde2afc3f78aa5007e48046fb812315ae2c8c1aa80d3100a02b408588b30d5e4bdc6ba48059fea169c2d4838b0a8e123434f92128fdf19f418886448fd31bac08c47dfa3621f4a3eeca9d152a218ca46411982ea046427d867d003a13fc39b8079008e1f6c3ee85cf0bea1f4c3cb86631bee53540148f41091a125c9e786a712aa0c3c84b8007107601e400e80b900ae13ec4388ee70ec2207c39f89bf138222e45b785b50f4a4c5c58d47dd823219f43f883118fa653541888b6c8fb736bc2f381228faf21c482b83b88f7b01fc03d940e8e7f001c920882e8d13037405545958b1642ac6a4446195322bd46ad8b0688af212c7214409a0ce2cec5858e9d153a2be455b803f0d110f1e432832f13aa2a5454d8a8f03e207e484a82e10d960f043b688b108110b3e0ed8674836f22543024119823205d627d845a823300645ad867d09fe1cdc08c87d300322c0433e84fb05fe53545768823091a12fc24b86a716460c3c18a8ff50b56173c31092f71e9e16d473c91b4823319f427f873700322d6c50284fb08620b3c3e982ff29aa0bf4394919915da208c2468b13008e2c8c24b93cf0d4e255418783151fea16ac2e786210a962cf497b84570c7616d407d81b7029e11844a488b9023220ec4d9896322be203c33a8f3902ea0f1c44544ff906a1a8a241c34f00322c4c5918b3d25ee078c6b68551137e365c45c848289df454424a92d50d4d1396061920d1bfa16aa241d01f01ad116e4eb82970905115ea1d8f6880af006422b8a0500ae200c36984fb13ae0a5c04887d709ca120c4848493092a2cc43e687f515da2c4c0028ded23ae2d3c04b8abf029e13f441d86df107a020c5a3825d10d22c041c782db078242fc56b445780ae1b4c27d89d7052e02440408483092a12343e687cf0fea00148eb8799012e1f9ca7c413f923620b460e82f308b5041659e863d0c8633cc6b58b3080af1b4c02b81b1027e015c369801909f62afc0828b130dca1b7c5aa8b47071f10cc33e939900ca031417e838f091a13447b581e7205a195ca078ee300fe51848b68e370f820bdc22b822089a312346fb84330cfa4e6403280c505fa1a843a594eb02de49842d385f90cae01ec8168277042a48a21c7c4330cfa4e6403280c505fa0a6467f86a30b56079c02a8bad0bf2195c8168337897e208a082c019027e2afc02b81050da6176c2f98043066e031456e8ce517f62d547c680830db237dc5a34337803204fc08286d30bb617cc5528b3d0bca4bdc59185cf0926015c17e85ab0c4203640f781e7222a2cc41168fbb0d46485c5a3867f0d022d3c0ed86750ce206bc2be8b0109e60d8c24b91ef2411076e4b18961117223c42db81db0c0908b63108019167a0bf427d80550a96088431d8b011e9e05940d7867512c622e42da838f0b6d036624985ab1f4a015419240578da6015c11480d90be6176a114c0c306fa07b47ef40d9803204fc58980570da62afc37286df16aa2d1c219867d27320364351848d29aa06ae85d886f025f4ee49ac8fe10b29036602b86d3003204fc5898abf0dca2d5408286df168e19f49cc812f086601940238ad70d421d2c14c92a51a8e2d3c2e78b3116464bdc281850101b22bb4755914f1e9e0d349048d7f217a035a06ccd4725ee2c8c06185ab02d64a947728b31167a2c4c56b80d9081a482206cc0c3140a036447f8d97118e379443e85b5100a134206cc0d7069a08b408c80c7066d035e197833103ea07e406b80d9005504be5898abf0dbe2d1c3728b5508661b4c33e939900ca053c0618ad7140a33fc7b592611fbe123439b8aed069a0de4a6a8b0121a205bc1fb83c502c62cf47a790e90b9e17a40898b2325ee02ac097832f03e208a48b58cac825f0f141fb88f911fe26cc47788c71bca46d4324901f1e7218940974057803204fc56b86d3154a015c55f81ab16261b9436f8b55168e10cc33e939900ca03141178cff1fbe1234909838a845f10cc33e939900ca03140f3822f091a1a84a6a84ef0b4e19f42fc8ccd29023d042ca815922fe3b8ca4a44ef83ce08bc24694d50d4210cc33e939900ca031468e8165071602ac2778ccd1a063d042ca917f1dc6))) (q (q (ReplayFast.packedGroup 6 0xd345808aed061a4054591408580322a94145848d29aa00642498b13092a021427d845b16b63b9459e818115ae2cc408c8b4700ae0b3c1008b551f1a0ba40628add10322d3c1d7c58116b90ba6192925124c20efc58088a515d9080600c8b3d16b61e7c3d18fdf24a20d346f98200859f0a2c24694d50032124c5898495010a13ec22d8b5b1dca2cf40c08ad7166204645a380570d221a6c5ae92170c8628445aa86ff157e07f41aa8da9053a2d3c580872b24a245443da80c500ea282c032428b810a006427d845b16b62cf40c08ad7019a2cc408c8b4700ae16ac06180c515ba2a9435486a717f637e45aa8f8d169e0a2c589858124110a2e80c870516462afc14594a48303006408c808509f6116c0668181056653ac5528b5b1dca2cf417e8b31168e124c24a848d162628c490d8b011be606bc6eb8b231bea198c4cc8add01da06c42d3832524c202ac0b1814900f648ac4f1418183020334159c0d10b55060634c8df4819b13ec22d8019010a04641748181019a03fa0d2d1571be903fea758aa505fa05bc3108b31167a0b9431d854b0d521aac340868315ba46e48ab9081064a0d8c2e78b011be648fc0d780ff0cf62c8c97b82ce81ff173c34186810bf203b40558125073a0d2c10d807f08f6464431e9000819b060417e82e909f6116c00c8085166204645a3805703da079c59e80cd162603442d485cf01fe0d9c2f48d8f16464bdc02a91111e3622e43b689bf034a1cac5ae92171cd22d3a0d2c681265653c207fc5cf16262cf40f68abf03ce07bc17e8621168e2a942fc8df50d021a4c07680ab21b205941b180651602150c3278b5510de045a068cadd1be903360f381ef03da0ba400c8119168e015c27d867b16464bdc06680c3018a2b7403a8a2900ca4e7c4118b5d16aa125c8ad40cd83de00640f681e705d219ec97b8b23099a2cf455f818105fa188427d845b16b602145988119168e281402b85a90b9e17cc2968aa5008608b490b80ff03ee07ec066817d129222e44d98963270e19c433a8527035e069458088510442250c3d783bf0b1e1d0c40740cd803204645a380570a5a02145988a0509f60344066844b1122140c6f58b4f0eda14ca07fc0190b5217cc55285cf03b202145988119168e015c27d82b3018e0ebc1fd84971046076c0558675024a03fc07e8605046e239c4ad43af80ae13ec4a4894d11e22e9c30286b9024a125c2b542b3803202145988119168e015c27d817d20ea253445c8497174e258c35b86710eda15f427986930dfa1cac74b418185d213ec22d8019010a2cc408c8b4715ae060458983af157e07f406c81ef03ce19ec59e8b23038216a42f98aa506aa30320e0c0191646015c27d80c300ea2a94514882301a6125c83a40d980322d1c1d78abf03fa2cc402b84fb01b2030c0628add154a1aa41aa87371bf22fec5a78e9716aa140c280876f12de25dc4bd89010e320ccc5cf82b3019e034c065802b16460704147807481b3006427d80d90d521a9c02a832529aa139c2d440d98c422d6c3e8867f0b520c9406c8b4f0b9e17942f983bf0dfa2c8c55292f7242e2d548e68739101d0ebe382817303da1a9c02a86008303006456b82e909f6116c0428b3102322d1c26681810b5e0a1455f822903da17e451e863b0a96119c35442e580c64a82142c4a31bb625d4463911116790606266801915ae0ba427d845b010a04645a38a0500ae2c8c6a38aa5075e0fdc55f835503fa00fc0c0867f050a07648928237019e032c46e8bc11716376c6ce82b70eda127439a825511410a1633f86a91ee61a9a0c0c4fb02320ba426680191a8e2a9455f803f08b602145988b47140a015c5a78501039207640c087d10d52152c31d816b0d1d06060ec81fd06aa10c40b7863b0a96150c354818115ba46e43cf832519ce11543e3876d1b3a25dc473890104720ccc73b8285019e0b920e4c03f03fa0d5402b9125046e033c06588df11ba2f045c58ddb1b3a0adc38a81c909391a3e062915100322d3c27d845b02322d1c02b832524261f4441186a90d4e125c9ce87b90f6e118c5ae921707ea4e921fbc1ed06ee3f7c0628add0d52152c31d43af80320ba45918d47154a2b5c31084fb08b62d6c08c8b4716020d441d7854b167a1a3c5a783f703da1aac37f8b551c5e263c76743f780320fda347c019010a2cc408c8b470cfe1aa40f68abf03fa0a745ae43af80322c041748d47154a2b5c31084fb08b62d6c1d78b4f0cfe3dbc0328b3d018a1a3c0f686a724c21bfc5768b55078a2292347c2e90032351c59e83f795ae2a94580835109f6116c0428b3102322d1c55f81fd053a48221d7c01916020ba46a38aa515ae0ebc55f838b007e006408c8b4703fa1c3c1a8862109f6116c5ad80851662281402b8b3d0c76017c062816502e23f7c8b3936f03b22bb489283c501961df21d7c70f05d213ec22d808503da18ec02f816f0fa21a9c35486ff20e10ba627d845b010a125424694d505d21e421cdc77b277d0c3625183f70ab64c745528229157d0ba624694d50d321f4a042c01902322d1c27d80df16ba05d45ad839b0c6244543168b3d03de0ebc174861f079620145fd8055010a3184347830c900b07bc02b80191f4a1aac8eb81e5162612342ce80a51b02474459143cba9ee39021d7cb5d0eea1dec5aa8ea5169d0ba631e81750736) (ReplayFast.packedGroup 6 0x20fc02b84fb0bce057c261cad323ba0fc64c689891b263024a7241a5a8420692183c30709850ef69eb8c56834b02141b480850a8216c408c80bd179e436496981a50d3249720d2c4550232021411f83f1017a436496980c7179e19fc0d285cf02ea015c00c85ab0c4208ac27b8fc120ae445441d80071dce119c27f83bd09ce2d2227fcf9716363c6c59b44e78032046411f808508aa0fc40d28bcf0cfe02f486c80c725a616ac3108fc1222a08ac82b883b09ee001c23383bf0b9e015c1de8b43163a2cac0be84a912921c44a0244678b9e2c1c9a484a913710ef682b883b21b2023c06385cf077a008c2e780071dce45f450882ce877b415c41d93ff000e3b9c1de934b19863a221dec4a3077a47bc57e41a5834a1fc21f8c5e706d24424199c5b105d302f407690d8847f11ec04241c580ea25c46c24183892613d427c8569047e37ba080d4a92091029e042847b010a060c053832908aa046402293b3151e2ae48338aaf156204040e28ab28203029c08081190652021422a80452766060c5579067157205d41d3805709f6179c003815f08062aec8ca93a5137e125c6cb85cb018e3fb20f5c96512d62dbc4448e2f180e0fc455d41c58ab6100c0034183810a0dec08080a7065211540ba811900ae13ec66c804527662b045588abd156e215c2c581830bce31148ab800702be1e5c55d8ecd0051060e55e8ab115722acca5080068203021470580a708aa021408c810100f31bec03c804502f22a3c5578ab3156e42740034101810a029c22a81190df631140038641069a179c1948e5d06222a3c55c8aaf156e1f4433f824f080606bc55d83bf1231029e194845502ea021408c822303d6029c70586fb00f2504c2f38c4505320c4434c87d115ba093c6db8d7a814f11540ba80850232015c27d8101014e2a9c5a4835503fa060c59280d3066623f45d382d11b39060e19485e702bd029e08081eb04460ca422a8085023213ec053867f01521eeca0987970bce52e487c8311018a3f7a053c101010a046427d8183014d057e33f80a90e561f4c464815f1a2615dc2e541838bce19fc05486632972251c02f8ec8814f060c080822308aa021408c84fb038a2d1454f8b1d0cfe029c5868b370f2e1dcc59594a50c4a36f485a41c583060404042811900ae13ec003867f01521cac3b68ead0f2e13fc4ae81451dcd060e0ba80850232060c0428175074e20ec22a811900ae2a9c5a481fd1966173c2f385f116c630ec592410188aa05d4042811900ae008c080883b074e060c5538b4906aa07f46ce897712020ccc0698cb51649060e0c1883f000d060e1d3883b291a2d145f18cb31622179c7c48de08203021401181eb08aa088c194811900ae0ba46ce8975118e040457f837b08f62cec73285e7002e1efc003410180ae021401182e91b3a25dc48081fd08aa05d408c8101154e0d5419980c701a62c94154863d243d040602b808500460ba46ce8d93131a115408c80fd154211ec76040fd83fa015c0118d9d12ee24041aa833301a6031c4ba8de501fa201c39c8b1f055211ec59c863d1eaa2c3a07ec057004636744bb890106aa2e7c0fe8333030600643588d93131a401c3d287a70a4e154416b885111a6250c3d780fd08f638ea07ec5510a4e07f402b8d9d12ee24041aa833301a6006435880c711ce25d46f2896f12f61c6400f81c9046e040407e858d038a11ec31e82a9160d07163158674803f071400f42e9810a008c22a81750232015c5a48b43168a2a7c39c847b166e2c342c5803f0bbe35244c68e0f1172136c26e85fd08de008448f892712723d44a52908483d705d4042811900ae10c40f58467074e008c1748b4916862d1439c8d7313123024652800685d3015c0f58467010a008c22a8329148a07f46ce897712020ba223dc70100f1119e08c808502ea11541948223086207ac52286fb00f2119c2f38f4b188a2dc414c83111076001c24a869920921f4456e824f080649840638d7b077e00a419886211b2e17b2233c08502321154194843103d6291400386410806116c6408f8f1b2e3c5c4df8ccf26962c7222dc32903fa406c54f909d163907ae042811903d619fc05486fb09fd0ba6640800683d702142188175074e11541948a450232015c27d867f01521cac3dd87330eda0ba45538b4916ae2c540fe8d9d007e07aa174c2550862088c194879700520ba417083c5217d1156181808487f7177c23042b18baa43b2088ca9f166e09044e189c51bca222489f8ab9182a443c58e91f90baa0442027c057137e26f46c988ef0d6e1ad41c983950ab211bc15881c7025a04ac43b890310f2013c28343f7904e26043a3430d97524922174cb4515aa2af4963933c859f523458885df23e10ade9718b1a85431994a53428b823a5362045c7050c72314404542018186307441087de83830f0c0948fd7087906062c59448819f1dd46e340cd83fa0a72042c01903022b5c0668119168e02140f681e7157e07f40678b13092640640e085aa819f00640c08ad7010a07b455f8119168e03340fe8201154a0d540ec8a0500ae13ec0e4803f169e449411b867f019e032c46e8bc11716376c6ce82b70eda0a84035872a8403015c00c8fc521d22c4c2e785e916464bdc83940858032060456b80cd02322d1c1458493092a123458994d5010a030c7ef925124c2)) (q (ReplayFast.packedGroup 6 0x8c566802910962f1427e850314fa12a44de89c311de23c44bd8de51fca53441558d9a82eb057c32380fd010a05d454b85d51aea22e44df818704821fd49f3418782ea057c1258b1482eb057c32380fd010a015c2e8818702ea092c5538d75117226fc65b882f00521ff43ac80b90045061e2e88647010a015c12087f50fee1fe40118029081a20e44df89bd1382270c45c897b16de37946ba849f0c924b7c4ea948d153613f42c5884b29a23fbc0c3867882bf03f45838acb13da021402b801902be2c9412087f50fee1fe45908b1f00463b9c58c80290b16212c27e8d6f08ae26f439e88f1118a3f94029415f81fa2c1c5658a99010a1f3c3e6880302be2bd49c88a4908062acc1588b1d01722c8469c913e85632bd420185bb019a4d2c3fd8b18849703f40af808502ea092c4f587cf0f9a191c9c882b120ce02e40e0941300f2116c88b8950856302143e787cd00ae4e4483382b1151e2a54a46820d08a2100c6b68aa1153e26fc4e287fd0ff61bac6cb8889078e00a2158c5d10c8e034c84e8d751cde2bfc55788b9041a26fc510424b8f9e1f3454e8b0b1636285c57c939101a617645948a4908063fb45bc87fb0ab6365c8fc8b39137e02e4125415f810a03f40ba87cf0f9a13ec1bd8e0b2722057c54e8b0b16362adc06985d906aa3e2459b86eb21621d847a084a9092e2ca444e87ff082d057e04287cd0f9e4e4407e815f15322c1c5908ab30bbe162c1588963137e34a458c87fb0ffe008c5c08028856300fc1aa80571b2e383c6c990a11eda136c2fe846d0a52008448f89271272214425591cf0a0d057e04287cd0f9e4e441bd84fb0c8e057c4df88b903821bac61e87610b9e111a0e0c2b121da174454b415f933a32dc0af893482eb4904705864081fb0c440ba85e7010a13ec07e87f50ff2275c14b80911af61e64375832c81fb07042f380fd107632cc1d340fd800e0dd418881c102ea03f45488ac9155600fc56a8a910bce015c567858b0bbe07ac568877517b2125c2e585c70c7a066c5088f4d0c4235ea0f5c5e70a5903f61ba8311038205d42f3808501fa14b455b8abd15622a3c2f387cf0f9a2ae40f5837b188a11bc2d289410c424454a818a1083d72ae45588abd156e162c5478ac10bce1f3c4388aaf1e9607ac237919d001903f618881c101fa179c2288a9f0a5b30fc7088bec88a3523404280570eea36745d389c117021cfc01487ff2a0103f618881c102ea179c04287cf0f9a03f4228887117da3d2c2378a3d0b4a16a418d86a90a9618ec3ff860b028911be2f392ab0d3e41240808f4d1af605bca5d445190e23102196d4ab209103f61aa8375038205d42f385af00ae0dec61f8c451fea02b4228803f065a03f459f82d116924b5c2ef81fd17b2305c856432d807e02142f38ff5015a311461f835506ea0c440e081750f9e1f3402b84fb16762d142ef81fd215a031c2e490490b9618f42ba832d23da01ec3fe855f0f361aa207ec08500ae11bc01487ff0ffa03f45a18b370b022caa237c355010a0e34206846f00461dd47ad87fb257e177c9ec86431a523304966446f881a00fc1aa80571f1e2e0490e81fd03f226fc79485df1b2e383c85085fd1ea21156494871e88a30d540e08085162a2c4478980fd03fa1dd43fe8f8f082f10340144375810a1f343e79390865b0cb42ba8f66865b1314650934f0b4a17243058664862330540ba80b6838305d40e093bb016d0706a73817526a2419c2f380850f9e1f3437d80b90c82001c3308299018a1cc423f848d209204046bd82a1018e03c4310816f0a9e02540ec81c115562adc55795030b8226fc4ec41c1a0ce0afc0e08ac916162c2457980cd16190afe54a8a9d15222a7c0668a9a8383419c02b803f03822b3c90e9124838300fc83380570b82177c4b18c2f038222dc4598c5512662e2c11b8fe3065a11bc3d5841713b9070683385ad054e3c5489241758bce02143e79109008e07042e28174838350047af837508a105d60e08174849f177c7b6892d126630244b28d290ac10706042836f188a179c3e684fb02323fd406280ef03721b0424a85a50a961aa40f3831d01da208c25d918f0016446c15f930882eb05d40d2c5e724cd05d604280070ff200a412087f50046179c5fb87f7100644240239401067e06940e08a8f156205d455b41c180ae07044f28a9515e62bf457b8af9007e177c32184fd0b1635bc4df89bd1c1e23c44bd8e831fca534411fc0531249070602b801929b60b844e08b6f1ae61eb446288c303823cac59c41c18a56536c4de897b11de0ff417094d10e260e4c1e180531dbe27d481089f0834b0904042833f000e1fe401487f70fea200c00c8a01291a012c55e8aff169a2cec81084fd035e0d6c1fe82db0382060602988c482eb540c55d8ab5155e177c6b78cc10301057e3fe8028823317245e38c570b96067462640a79082191c485937720e5021622a823f008a029c0ba80850232015c0d28a9115b22b4456493b302be382c5679067158e177c0d78e0b091e2b1c56786fb000e13fc56585e7188a0a6418884950d321f4433f8add049e2b4c93083bf0f62246227fc90b1b0243cc1fa87b10ef62b347f98ad282bf029c0d28119047e02140ba8ad915922b4456a800702be2b2c273d4a1159d057e0538119034a2b4456a808508aa05d456c823f000e) (ReplayFast.packedGroup 6 0x1f3c3e687f90ffe2d745988eab03a20f4c72b8aa515ae034c05786fd092633941eb8bfb240a28a40f380c509522f9c2d5877b07ea05945a38e85076502be00c8021157e2b5c55280850f9e2c4c7c48b4708661ba411787a324a1026600c802116aa021402b8431015e2bb43fc87ff1be62d7459880991646054458981530dd20e6c5a341538862008400c8b2302a202143ff8b3116ba1fe46f98b5b0f9a21bc772922302a608a455f848315ae0d9c322914f0ebe522a0a9c0212446006459e80850f9a4e645898b2308622a942fc81af213a0a646eb8ad7092a2d1c1b284d1025d054601080850ff21ffc3e787cd0dfa124c672939f1bde1a9c5fd8fcf031217cc0f680c5253902660428181004200640428b5d0ffe2cc42188b3d0c861fe45ad8ee509fa140c6f981510d8a02640a98cc1057105460108019010a2d743ff8b31167a190c3fc8b5b1dca10c46f98a0515ae35fc88989bf138627146cb8de51112054c11480c30bd2351c32290e9157e151c1a682e520c6054493081e702b9054e59e8aa51462368204cc01900422c4c59e864306ca1b1455f8aa514620d6c0d7803f0cea258c4b0895f116a23c4604810f0c0a24ec04c8153114e02c2057c01900424dc40574189803200845988b3d0c7e2d6c04287cd0dfa124c6728def0d4e2fec2e785f303ce0314552822d0b55060637e8b74815f006401080af16b9035621892eb1dca46d2064c6fd0bb502be00c802116aa060400c8021015e2afc218808525d62cf43fb80c916b60f1406a4181803200840428b3d071a1c3c5028b31100213f43218d55100626f447788f11fca06241e08180831300640108a050759032601080850f9e1f3400c87f719722d6ca16904d154a0d3452c40af804210c404292eb00322cf43e680af16621fdc5ad886f078a34449cc911501aa29940648aa505a62ee406190e90ada16ac2f4848d0d42495466592971fbe2d1c36486cd15ae0d3481740d59222243c4778c0907261c5441840c9804202143fb87cd1a224e6400c8b5b078a088c21892eb167a13ec5328a13154a2b5c5dc86c5071e49545a340af804210c49758019167a2814280850309fa190c6aa89bd138a23bc47888891fca032455280d502be02bc12e83c1072502be3d788511126097c15d81f3015d057e0108431010a4bac00c8b3d0f9e069c220843f069a0efc83c40d58c8635544de88f11fca23bc4e284fd0a06140400c8021140a0b5416d8915034e04ac0c4860501aa18848d78b228193008400c8b3d0c8635544de88f11fca271444488ef09fa140c21892eb140a40840d783f905b624543d7812b03120e64064826110e90086042802101fb17c43e687011bdd0086010800681e72b2454b8b071616323c579409188fe377a010c0210dd602140af802101720da407e87cf0f9a34ac64e9057012221c476d80f323ae015427740f389aa02140ba80b906d21f3c3e684fb25124a542d0807508fa274c25e821717d6463c005916f031a1172048c15f20ae20ec64e85cf01fa008469584d501720da404287cf0f9a13ec3fa87f71f0220540118ee7064220bc2d08075137e270c23e88b91bca125c36385b508c22c6a010c15f06d202143e784fb0042327482b80f3102a0c842d0809081e7057c01090571a560da407e80850f9e1f3485880f3272225c486c88711b0a4b4c76d86c10642475c2a584ee81e7057c1b4802100ae03f464e85cf20ae20ec8588d2b010a1f3c3e684fb27fe0d943308061018a43641908fcf018e023c0b88029022204840798b0716161c8c579412196922cdc54f8ab924662bea088c63d0c323b9a079cd2b01e62a6458d8af5164a48cc55940f3a0ae20ec64e85cf0b6e41cc45c81f1137e43bc88d40218df604440af836901fa02143e787cd00ae490401091fb0ff61ffc0a2802323e653a431e8c950c161cfc9c892ab002e33842d589bf1382173c0ce8e31231e364c5b791f11d8a0adc39c80751a9203cc9af8b0c80430444920815f01fa02143e787cd00ae0c0c9c8950b12b204842ae80231eba1c3ca86802104862c443ba8b0c84870c0c92082430bbe093c95f858b014e2c82121ca99291a528454f402188da14a45de8020824303f4088924100ae0c0ca858ee70e7e26fc4e18d931bca0adca86862502422c745868f290ba23402090c9bd136626fc6c988b902be0da407e808500ae1adc0f8911b178e274c18383f5018e4b4c8d184f7077e0e7c40780290e72013a088c15f0222048428b411181fa02143fb8ee70ff200a412087f50046057c1b480570032061c3208697137e270c45c8d931bca0adc93482cf07fa044435b81f1178e274c18380c725a613dc40a8c670b9e119c66a8460830f09041b483a510ce0b0c1218c6c82eb0dcc37b8e2a82bf057c0ba85f5016e43a4100888682eb057c04285f50f9e321405b415f81fa057c58d815f02ea092c0c38b0a849705d40af824b167d061e54e80850ff200a412087f500461fdc00c85d905562de40c3865100950aae04282410f9e2be443382c306f631647c0824309c5061e5408d9929b505d6567815f810a015c0af817515222b242ea818715b221041558ad51c1602e45638ad1035e13fa155c7cd0f9e4e445558647294208345688ad30dd61ff440c802922ca48cc563418793ba191c04282410fea1fdc3fc8ad515a6))))) (q (q (q (ReplayFast.packedGroup 6 0x4b6a027c019004202140018b4f0ffa2bb45ae809d16021fec5988b47009e355459e404f803200840428003169e1ff457687f516b6027458083c516ba0ff43fd8b3109f626f402788ef0eda1dd41c98b5504aa3f0a04ec019004202143e78003169e1fd406a8abf00ae2a943fd8b310ffa2bb45ae8b5b167a485c7728643013a2b5c2068eb3137e270c6cb88b91bca52945918355015e0cc45a380c7179a2c4c06b8f5516a9035699384951e3d02be1aa8b9e813b008400c808500062d3c5ae87fb16622cf432187f5242e015c3fe8aed0f9e1f3427d83631db620646fc86c100c6125469286a903ce00941a1834707ea108474d88330372471c397886d0eda462ca778b47077e013a012c81b0e5e1b0c0124057803200840428003169e1fec5988b5d0fea1f3c3e6805704522afc04e874b1b1a2c4c05786e9168e03541bc8645167a485c2e785e90c862c8c92a9073050a0fd40f88e0681ab0064010808500062d3c3fe8aed16ba2c041fe87f51be6027405786e9168e1f343a58d8d04522afc3fd8b31167a49546aa86c529ad02be04287cd004200640018b4f0fea02743a58d8d04521f3c40c939900c206aa04ec019004202140018b4f0fea08a455f87fb16621ff45768b5d16b61f3c3e68b5523b6027440c806100be42ec59e8ee5160235541fe89bd138a26cc44480d5140e1cdc56b8ce50d8a2c4c2c581e2813b021400c802100062d3c3fa91db16aa08a406187fb16621f3c04e8b0109ca0de43108d1d0c8a459c6a385cf0be62cf459192f716261c3409181db1b35027604280190042000c5a787f523b62d541148abf01f61fec59887fd15da2d745ad8a0507fa0f141708b3d0c8635544df89bd138a22e44d988ef11e2222406a83951fca281c21d815f0a561d0c09687c915ae0d3445786c50c8a036c59185cf02f902661aa88651b323d82013c6ef0361000e00c80210e1e02643cf8003052a2d72001c099003200840578b5b0e72021459e8cf1004e4bdc5918a0500ae2d7453e8e7b137e26f44e08b131172364c4bd8b6f09261c643d2809d0ffe4ccc0018aed154a28a45ca82610901027604c8019004202bc5ad8739010a2cf46788057004e2c8c5ae8a7d13822dbc3d285271ce626f44bd871904fa39ec589849311e226cc97b870f140a2cc44008ee5013a0e344078605168e05546b183cf1b8e2afa057c0990042021400c8b3d19e2009c97b8b23140a015c3fb87f916622bb45ae85010a0613f43b88a03137a270447788f112f604c45b78fe529a21c4c3d488830b061e943378be6804f0264010808500ae00640578b13167a33c401387f719e6037c5ae8d6f0e2203fa013c019004202bc5898099167a162c06c879f0e1e02143e6805709f6060458081510d4e1a8c9e78d4703ce07b49e28aa514622afc2d5803f00ea0cdc4118b47092e009a0c0c099003200845ad8085167a02bc589805716ba1ce467887710b02352459889890ffe3024a6d8aec82a3123424a847f013200640108b5b0e7202bc5898b3d0b1602143e7805722a207849068abf154a28c47b68e0f131a37145ae40df96ba1dc43cf8b3d22d233cc21b40d98032008406c8b470dde2afc0578b130b5e02643cf808500ae2d743b881510b9e17a459e9169154a162c0c08b5b0fee33cc06f4181807e162c39c85811b8a2cc44c689890ffe383c6048aed0bfa3d4402d840f08a9054604c802100322d743b880d9168e1bbc55f80af16261e7c042805702a22cc43fb87ff25562d6c8ed8aed167a28f42d28739279a162c3168b0108ae1b0456b4151804200645ae80af162602643cf805702a22d6c8ed92e882a317ec04c802100322d743b880af16261e7c0428057167a33cc8b4858b01bf35bc4de89c102622dbc38987a481b3006401080af1626026404280570d5a037c06c8b5d16621dbc3cf8b3d22d2536414580ff937a1c4c09840d9803200845988099015e2c4c3cf805716b62cf47c683ae815f02640108085003213ec2f2815109260a3c8d28c8917ea16a45a380af00ea079c06c80ff15ad02be0578b5c82a32dd404240af99e6027204cc021010a00645aa80af0302054400c802116aa0264580818990d2054a0a8c01900422c4c057809916022d543878a05010a1f3406b8b47022a2afc0a8806100c61d7c24a8ce323ae351c0ec80df154a07248728ad682a3008400c8099160202143e781cf0032008404c8b01010a1f3c8a8920d154a2d5406b8115157e2d1c589870f140a1f3456b81c903b2494406287a317f6019406f86a905e61234152807504ce200206bc021010a1f3c3e684330dd23c7c8a89399241a01940629251044208ba057c019004202645808b550e1e02143e787cd1646054406b8189034e2d1c21986e91e3e45449cc920d00ca44e405741a78042006459180850f9e1ab408a81a722a2483405781cf86c63b6c36041a780421ab404287cd00c21d7c8eb80df1001062600c802101322c0406b8b1316462d5404280570fee012c5ae815d168e488c392415d8eba073a0a9c3e9012d035e00c802102a22bb4591809916022d5450280850f9e1f34a4786fd092633944f0939f16b637bc5fd90bb1e3e173c76d92a5154a3b9497b8189157e0d345988ad70a02140c0698d751292254447788f1120218140ee80d682a3008400c8b2301322c045aa870f010a) (q (ReplayFast.packedGroup 6 0x15cc30f822f8d02050a116c63d0302200c4388195037606ac3d98d2b0406081477187ff1c360da4a784203840a1ffc0478d850c3e15cc61841bb8ffe06ac70d8181100621c410281bb04061f8c3f287b7011a1bc42d494f1158a495a101c1ab06d206ac6958181100621c40dd87ff1c361fc410181d3060d080e3ff863d0406186c30f8ba30a7a167ca114203860a023c0a1868721b106ee3ff8e1b060a081431e870906e6043438593d5008a06ec0478345073a0eac10141bb8c3e2e8c2b3942e835708143ff921106060bfc3cb80f70d022b7469a4195840a1ffc31e8a390f16018c4f98194830318f40c081ab045a0724773822f00521fac2f881ba845f08b40e481ab000e06043688803071a415c9b6822f0eda1e246a791f9137e365c3f58e230bea01e2117c1ab045e387c0ed422f835608b40e4936d0da20f140038ee70302069c11791f913920b4c05487c2845f0e343fd86851d7628d440d8dca845b08bc9b6822d03b606ac0c086d1034e001c20187eb017247e45eb89bf1b263cb42f886df220d08be0c09056845b387c0d541dd966e073c58e41db956e073c55941ab83ba1c3c01186d103b600a40d581a7000e07ce1fe81e3800614ba0eec1c903b63b9c051d4f70145076e0c086d10c7a3b9c3ff87eb03b6072451c8fe71c661674a1c41db800e1fac2f8910723ee069c0ed81dd20ae4db20eec7eb039e3e9c3b884031062270c6b2825b1565076e77380070fd617c488387ff03b619f43cb41db963647dc00381a723f21b5c2518e6d274a2adc20193a726d9072659c81cf163d06ae31e873703922cec39c8b390356076a0e4c73723ee1ce40e78b1f0392076e0518ee6839f191c00341c98c7a2c7c0d5c1b91dcd060631e81ab1dce001c32386fb23ee060439b8739163e1bac0a281b98762268a0c0d1f7000e191c3758b1d0eea47dc00386470da61b440d3880307521c0c58381811566264c12d8303153106ae36881ab0df606e20ddc2050ffe28e47f3878b0ea209ac4f983b10e5e0bc467d937283732c6c36988030c7a2cec3758b371dce0ea43818b0b156e39b459c89a301520ec20d5c63d1dce1bac0a241a790064bec0d3883b17fe069c40192411dce1bc49ad41a79006485a0c0cbf31a922ac20afc75307d21fd44eb882a82bb0de4a1841519eb605440dd415596ba2c5c5a58aa915862b6c0fe917082a31dd4a82413589763962096c493010e3632094c637183a18bc3fa82690bed02263ec8a2901122d82091c4071e3a100208cd06f065a35ea086c38918e903fe2f3906f147a18ea04ec413206902161bd8ea90e0617bc022934113fa2e2202ecf0511f6103a025c04b17320172025c08500962bdc594886b10ce0ea459980ff0dd654345958703156a1b4c584800710762cb41f8809c80bb02140258af7165221ac43383a9166603fc375950d0fca1f8c7fa80c506062a6c8ab800716561c0c5848b2f107600a402e8acd1bea1b0408c880100c61d5424a80ef0d5241bc0f386210a7a2844012863d2236107c92c405d956a0d5402e40ff810a012c57b886710d60ea45848b29165e2ccc003883b198e2a6c2ef80ff0fce179c58c950d0cfa05ec8588ab5041a2cb440c894707ce031401484f7159a095ca61840d092e350207fc04b15ee0dec3f840dfa79e1a8c27c80df1a1e1daa06fc6a309f213d43aa8ffa8097012c00340db83e21db46a2404b8606012c218808510e202e454d8b2b0862021402588710df62ca40d78787156a0d6c59980db159a04d450a8b190bce311406f87d129aa0c3c4a740df8f0e2ad40fe835b01be365c6c98e23066a00a406389a30b962cb424b8c9881bf1e1c55a835b00962ccc042883b122626fc52e8bd7025200a206dcb2b156a1f641b48c9d05fa311485890d90b9e26e458c8ee7018e00fc251810d18f222ca025c431010a20ec594808109d2036c58c8ccf137e364c06f870306fe07b4025936506d5012e38181ed1f222cb458c87d900962c244da801d1655037e042883b086202042748b2901b62c6466789c511121f640258ab5227e2a6c828851681b70204014808504821f64025883b182a2ad406c8b0901b6008c18181d481b3275c7fc40d79b2636aa042c085000e035c07f8b2b01be4ea406c40df81be2a6c06b80851666048c50a8b188247048c59786fb1e9504a64d18b2c8247001c0428af71666210c07f8b2b01ae037c54d835108061dd441889bf1b2e2e7c9d48ab481ff037c54d80d7000e021457b8bef1632427459440df9ef64dd406b8329016d03663568af7156a0d3c3ec804b109a0174040802881af2b3406b8b2b0dd6415a06bc007159a4e9c55a87d901ae2ccc0258be31612021457b884d0eea036401480dba79a2ca206cc0d700722cca06bcacd19762b34a2c8be306d2425ca868b28813b2cb45948b2f1be2008c37287391a9102160428e0b165d02166138b2b1d262ad45f18b091de22a6c1bd8cb31882173c5948b191dce128c87d8eb080bb10349ec40578b16505c784404f85fe0172010c67d291e057200fc67d29321a9200cc6e91b95000e00c80850f9a00845028003169e1fd43fe87fb16b62d745768b3100ae2a9404e8b011be60ff41e2804f01ae3ffc4de89b311de0e541c981290bfe46d439b852b05063eeca3b881d0e8a2c4c55f88d5003e317206bcb4f0ff6) (ReplayFast.packedGroup 6 0x2b441818a910c4218bc142d4b1142100ee05c8ad5050a00ea15cc83f15b50a161868ace807700ec1e88ac900760a1456c86eb1f010a1605c8ad500760704565936d159e162c1818a910bbe0dec02b8aab0dca00fc4ee86eb0cfa42c47a08adb092e136c49689331c1e30246d38965131a0ae416e888e84f3389c18041c186f630fa06fc279138100ee05c86eb00762b64683802315aa1ddc563830315222b3c02b8aab03822b2201dcacf00ae0c0c8338ac715aa010c5558a9110061bac33e80df159200fc2ef858b00761db40e0cd4d1e61015e00e8acf15a2015c1c28e610622024456a936d15962b240e0828515b10706a508ada80af443c1818a9103822b2c2ea936d158e06bc2478ad115920c3c120805715a90c3e0e08acb15a22b24181804515b22b6ca508ad50e124ec20e0c1c10c420c0c8878118838339741818a9103822b1c0d7848f26da2b2c2ea867512c622e488790ec83830c3c56c830315220e14730831101222b549b68acb1592070442b8dbd1ea90c461c2870318890c3e1818a91182a2b2c2ea936d04822b545688285158e123c0d7910f00ae2b22142cc151596090456a8303070a219c5f2809105090c364258ada8603146c3fd8685081616ac4e784732606002a179c685128d04b62f9812c85e326c446882db8006180a16ac49518dd0b363099470858b11148dc42bb8b0a19b4472843c8563000c38b42ab817e111425642a7935237944cf8c091b15087e9ef9466843b087410f93ab059a2e5a152c043210e3efa14cc36905d225c464e822b05fa268c09a918f0cca446c2e3847700490a3e1b58d6309224542145caf925f63ffa142cad315222b245348ad084fb2bf457f8ac715f60c345574269827a0eda12ec76d191a008a0d9c25d036507e63bc81f91f1d097642288ca84b73e7c03a424f870a1bdca5e420398323c3a049c58d00a62512048c5f11cb5023645c8cd4810f02440468b25010e2c545af8b3f23fa4bec2e882030772093c5a48b6301260c144d18b51249e47bc9b38373137e2b0436f903a8127021c046824f16922d8c048820307722c9458a8b3f0ba24bec0498b5f2546350406381b106d20bf485890d8849f093c048820325c202341dc8b25010e2c5459f85d125f647f45818b5f0cfa38740148fff1386379433c80b925ad093e025809104064b8404683b9154e2c940438b15167e17440498b0316be06c43eb836905fa42c405c8ac121b20d6c01f80c713bd080e04982031a562b62101c09116062d7c201809125f6024c59f808d164a021c58a8b5f194621c405c890b16910246046808701222d24049824b1f5e39844358ad915821fb41c3898481231bac5ee808d164a021c58a8b3f0ba2228c560809115b21bac101804b16be2d5c92086e5198e2a9ca5280d3129a12a4499876d09424682048c67d0dd6080c025808d164a2d7c1b78c011f5e1fc441d85cf01224754669820f0eda517c1a440918dd61fc402585f516ae021c58a8ac10dca2cfc37587f10b9e4b5c33e8b5f011a2c94553803f0122093c12d847f1bba13743e7892d18121abc4e589d102f9096e78385ab018a37e2127c59d0b3e3c1c02a84f6840702345928087162a2d7c59f8093198e01145538203169219f412792d704b6416c56080911c261162048cb570dca17445a88a7d290a26fc0488cc884b7024c0bd8ad904062d240498cc7154e2cfc0468b2516be2b041aa837b032a42c49548a852985093e0498bdc8407024c663808d010e092c7d78e610405092e6f48b568127023404386fb0dd654445ab408d811a1bec442808d0df62f74049808d0df635a2049c5e716e102365ab8087162a179c0498dd115821b940238b5f167e490496b81eb1692092ca268aa7011a41bc3108a11247a18f40c0408d88fe1a6c046824f0095092e65780938bce2d5c0438b1516be2c0c1d38b3f10e21fac5f686d30e062d241688ac1279a3bcc577898907e230245a885610cfe1ff4a7a94f7011a1e72043c0930e02368c1b480930e0217ac1258b710926021c6f740938be2024c82883b90be2092e64f83a88487420486c422d858a517210dc1cb0435080e4c88ad8839300fc15341bb860241f20dcc75f250506aea7b87fb1c89043603c8e0b021a01e4401863d1dce0ea40c08195034e01ac3e794d5091a4a949e793d312a901ae0d3819506f606043f890b102f647ec8b291d700d601d42cf85a1279e4f4c7358619011e489403e807b17d6132410c904a80d70dec944832300aa01aa0d3c37b0fa22b7494491b907ca1a6488e41958ffe0bfc1e9879715ba4a220c0c6eb028a1ffc75386930f2d043631e8ee70ff653dc1e5867f03722e4ca7d40df892617c406f40799dce06044018871017206540c0880310e21c240868223035601e49b64195832a00a40d5936d0da2001c1fe83c50302200c43881a70c7a076c1a780b9028a47e48fd81fd1c463e3c47c8d9711de244c726812503761dec71f41bb8c7a1fec5d1875109a506ae0d592cb039106ae0d581db0da2001c0ca802907fa069c31e81bb028a47e4695877b17ae26fc6c9836905fa3364858910721b225c436f85d31b0a4e9481291cf13da2c6c04a864d093906ee0c088031b6906ae0c0880310e21c241dd41958302200c438863d0ffe08140ca81ab1c3606ec3d98d2b040608b46b393d503a6))) (q (q (ReplayFast.packedGroup 6 0x2b7434c8e9884871794804423393ae12541f142318d0619f4222932b06ce090a0e5c0c3249906263408c2481b32ca40258b310bba022480e8b0880d31624805403780962cc419c803702be2cb201bc38f031203641478b2f00962cc401b8b1916520cf40e58ae300d22b341188a9b04ae0d641018b3480d303641f486d300d20cc455a41898096062442982331665062659a804b16620ce401b8b2903122b3458c804b16620fa4155899f181229f41cc8b2f00422caa155c2fd06d6483454d418980962cc401b808916322ca41868b3303122b8c1198b351dd232dc4df88b9192635d43f08a9b06ae0d42119cb2900962cc4423885d2202204c5974189861a2ccc0258b31006e022458c8b290072072c72b883b165e2ad459a8a7d06ae205a01bc03703120cf2118c6d300962cc40378b090dce2ad42de91d303da0aaa0e5c7f9102500de5978037051e036201bcb2900962cc4597885d006e0cf41f48231166a072c4d3899f174e30247b08ae30ff20bfc72b8ab52492520459541cb80962cc43f0835913ae46bc54d418f86ae30146ed411f83ce32b418f8c7d22890366595804b023e2cc201bcb2900962cc456682eb03e2036424b818f006e2cac19186b91782267c1c481ca806f0d8c26084bf042a085c8bf803717d5072e1b58a9b1e8a15d4574418f81b2125c1758acd05fa2ca40258b31165e21740c7820f16561b546dd8ba7134e0dac54d91af1a8e151c78f418f80962cc406c82eb159a0ce41d283e9039607bc8ac818f231a131a06cc2eb159a0e6c1078217067a0e941f480d922de19f40c7918f08420d046e191790d3a1a7c2b883da831f0bf41b183091866117407786ba81b3012c5988b29159a2cd442382eb041e2ad406c81f110d2063c6d98a9a831f0e940ec83e906c6012c59880fb06d60d844d38c5504660b4c0c7439b9652012c5988b2b07122b3417581f101b236cc54d836b134e2e9c6a18b3481b3012c59880d91656047e19186d5165d036636982eb159a012c5988d5d041e0a3c10b8ab5165e1b9c584811f01b235c461942eb959a0bf4175839b0686465c59786d3231e0c8c26094648647012c5988b2b0dba0c8a1cdcacd06c62cd40258b311652211c1a1918f07ea0bf41a38dfb15360dac4cf8c0910621db41cd8b2d17ae2cac2608d0c87372b341758b2f12da0cf2175c363166a012c5988b29108e0d0c8c783f505fa465c6fd8a9b0f3e0bac1b5899f181243144188833165a05442608e7c86d72ca40258b310bc20c343f08b3306c20dac1d2434386c60bf41a14399908e4d9a1c7cb2900960e24598438d8ea604a40f38a8d092a276a1c4c84716690e1e6328fce86eb178c67b436b83da2ad21a8c22915690cf60258b3106731f5459942eb965e012c59886e30dc21b5455a8b09165619f45ed404d84de09ac026800b0a1a3724175433588364262198c04b16621b9c36e8b0906022caa196c1370571074620c81d0851f012c59886e30dc22ad45848377051d0c8e08a8ab483a330cc5c281d103260dc218dc4af18ed06361b182fd231e117435d818d17d50c4662987e880831c140f682c5230e0102118c04b1662173c2ee85e1161208c454d430f8e0a5072186c04b0faa2cc2180c92300a90ae616483b2823f3b8c89a40558dda124c67f81e7023e0ae4376867d04c637bc2f885f309261ca46728bfb018a16ac02a832107160594952874b0eba51041648c1b0fa602ac40080f7083a215208fc2fd0dda19f467282b90e962fec3ae84932882047c3e98301018a4a942d5880102ca0b2442a8339084a3b8c6a242c9859209d2180c6ed1f710ae6376867d0926510467282b918a230741d142b98dda19f46f785f300860c342f88493288233fc672872903ce0c0440c82b910da03142d5805502d6059419080ab0d960cf48d3915908c60e2a186c4930dda19f46728e552876159c2a243018dda124c67f81e7288219f46729071273a16ac9e9943b00e90ae638e87d2850b42c403a8100823f1bb433e862909265104376867d19ca083c10a8df71bde17cc0218101018a01d47278064820318344dd40d98dda19f425c80ef01da121ca04847c80af117c2d08add0d5100eea6a8d9080672b6c06c8ad90066210456740338606015c01d82dd15922a440198acb0bb22b442518aab0dbe00fc0808ad50df62f74567936d158e419c0d78c7912be22cc496867526aa047c7f141018606015c01d80d905ba2b240198acb15b62b642738ad0806700ec56d80d915b22b4402b8aab0606179c08086fb15aa0ae43ba91570602251c0198ac720ce392c52087b105c2436a019c03b060202a42f3810122ae036456c86fb15aa0ae4181805705ba04643108ac915b62b44548837b00662b3c88a828486032b6c01d8ad102021bec56a80d915b20ae402b8aab06060b7456486df0985040601d830300ae0b7417781012092344c06381190b461254622834d0bce1fac41d8adb15a22a441bd8ac7060207bc85c832524c2134c1df87b115a624640d78ace86032b1c310830300ae00ec16e8ac915b62a4488a8acf296206bc2ef85ad1f9619d2177cc450bce16a418d82ee85bb010c38080fd0be2124c0c184f5096246ec56e900881b30364567830315222b242ef824115aa2b6c425803b15a20b7408c8acb26da2f2216ecacf04822b5456d884b0076) (ReplayFast.packedGroup 6 0x190405280a101020904043810d03d62e6403c80331c2a2f7400385cf0da61c1c4208eab16362cdc78b8a9d0df22c2a052c0811c1602840408241010e043405281eb173201e40198af515f6064c18c800723f62bcc97c8a95137e22e481941938102064c01b4195a2220c8c4a441938482021c0528af903d62bec5cc8afd000e060e3bd838e8103029405081eb173201e40c9819515fe1b4457e8afb15f2020404387392736443c18c937b030600da0cac08103263a9c0f680a1010e0434003819506f63aac66c8b99004602840f580790066005c12841958be206545cc80a103d6021c0868007004601e401980b704a325644b3933512b908160e694568327020492040a5814a10c43204183864625ba052c7d9014a0aba07bc5f10e02060a052c33103d60c0c052910f05b9029621880790066064c4df8b990606364c0f580a1008a4ecc07b8023266a0adc988810d054a174405240f780f207ac2188033060601149d982ff014203f415280f7086201e40c989bf1b2607ac5cc93250606028401b820504a22c72102cd9303d601e45cc9325060622e40508033054244449a58204854b27ac58542a19b2622e436f83512649081621881eb00f2028401982ff060603f415293b305ba4c4415b909d0ce630b454f40f78ffe08143e9921101ee1a0469a419383d601e40508b99021a4cfa0b8c303153d03f60628add0cc103c633b8ab2814b22e487640a18606179c050848d0b521a0403c87970ffe02947b38ec50cc90296050848d0d02179c51e85a90f2e1ffc0408c0f002a2e6403d842901e20aa40cb80a481e301ec3cb87ff147a02042d48b9900f20c5c052c63b05ca084c13a86a9063a0eca050c1eb00f2028490880fd1cba02dc05280f100fa066c262905c814b179c30a40a18142179c0f58b9900f202949698d03048616a42d3819300be18c431c8171006e021c150807f04ea0ecc1fa842d1ba20e647a5844d18890e660f58079000e2e6436986fb004647a441889bf1b260e3c9374193814a4b4c1178161a6460192052c0a106161c82050c5e703d6058405080a50486435a0b0c16124221ffc0c98765032e0aa210cc7bd04310e2641789bd051323c416d40cb903a032c43d41eb8102021c03c801d05120bfc5cc803307120f4c1bd80070706166c01191e91c9200dc1c78a9d03d620bc61f8ee683d728645858087137e22e40f58340871f190c1918f0c871302040438079003a0a2417f8b990066001c97d80b9004621c41f6838f071200dc3ff82050dd639249038f4b05361a1c07b8d34871f2ce459d8af9156e061439c84031d3e35ca1c4c081010e01e497d80b9000e2e6432192b106d70c8c4de4351951e52945594341821a3af458d40bb8176056219ec5a70b52122431d42138a96084a19cc54b0a7a1cba117c5e727e901e618280790ffe08bc67e83eb1fd21842117c36900f20c143ff87d3045e1a0c33e868129e2005c96983390b3a141219cc079060a1ffc3e986830d02050c2d5862d28464452117c07905261c2c1b9833908321c0c69587ed008a21c41179433222908be19c870b06e601e43818c45060a1ffc10293d51a56011419e87d31ace074c1178ed0867b0d0404793631c790ce65c3837300f20c143ff87d3208e08bc1ff407980f20cc6040808683a32acc5838ef3164101e60e8807882c305840b28d7a864723c4067c62505b501e618289a31006001c9438323006e01e41d48871274e4cd406781a5168a2d0c2c08b0c834b001c01b9335019e190c312880310e23bf49439275138637940d28b911699069640188711dfa06944018007250e00dc99a80cf0c8649d44df8d931aa227045b789590cbe49a470b82ea819f200c9438b3b15f22ce459b8ab70e72385c06783f1163501e64018007250e0c8c01b86fb06720cc459c8b0b166e32742e785e700f22c6c8818e6886731bec2498cd90be2452c0c18f790b2603fa198c3650df635a419841c98bbe0722198c007006e190c31286fb1a56200c9438323060a0da464e90b10b9e436406381c5011e0c841ee8fcf0cc22fec24a87cd0b56150c198882f10661db41fa87c5077a0af41ff4331937e270c45c8de502fa3a22191c0370dd60c8c05c880329c10c8e18283010dd6268c33e940d000e0dbc1c18c69126a30fc61e91e9018e173c2548b1b16422acc58f8b070eb61602186ce8700c90bae24b91eb20ba2c82171c02915d90aee56e8190855f001c5ae42ab8a0613f44d242a78d7a2aba14bce750e661cb49368573076906462d5845f092a1a8454640d98e9619fc3968d8d0e5633ec8e2404b8d1a44b201bc0d915c6012c01b833d07be1da206cc04b166200dc57b80d906a60d741af8acd156a064454d40d9861a2ccc0258b31165203642ee85e116122a6c4eb8fc4851f0d9c17e8005175a4faa06cc0d9061a2ccc01b8af700962cc45948861166a0ff44f882970fc2275c4cf89a913560a9c6048de511122f547ff8c831dce40748d78b09153606bc006844105760abc43b40d9861a2ccc01b8af700962cc45948861166a0ff431080d9052e1f844cf89a9135630246538889080e2f547ff8ee70cd646bc21e844115360efc1e083c3055e158c45388f3051e4b9a14bc2970da60cc455a81ed1bda2b7422f428f80962cc4594803715ee2184807901d165a2c2486282e284af)) (q (ReplayFast.packedGroup 6 0x22f447486f502fe2c1c13f906a817300d401680790052021c06f80f3160e2bd408680670172216c1e28a991642177c230896b11123cbc00e8ab281e71bac05c877e81c7419c043802d0c4a00cc1d3807900520f1400180e3180e2a3c5038a1c81c701e401489131222365c4788d3d1ea6180a06fcdb507d9023614987f71739015628d87fb1fba09e201ac035000e01e403385af005a00a400e80b901461bac02a80230526353c0438871137e271482b8d97111200cc833941901e6219471f820d151d00d603c80670b5e00b40148037006a023401980b9003a1bac02a8d07010e0e9ca0c80f30c46258c4b588b9111252941a88a071529023601a868500ce16bc1b482fd017213546c887f510e2425a01ac03500cf038c14f4035805a00d42ea85d106022a5a01ac035006e00b40e785af00f200a43ec801d017201540118067006602346ba8351152a1f74a468a97279a0aba046c02d039e16bc03c80290fb2254445c8901137e2a8c0a582ae80cf02e401186eb0fb2415c41d806718ae031c25482ae80cf20ec3e6807907ea001c8a988e3092e4f9201acdf7006a00dc01681cf0b5e01e4014803301a62a5455080b9096e1f74033808700e31bac33e89d70fa60644a6a8315091a33fa033c3c50e721894178880e806b00dc01687d902fa22e44df803528d202e441d802306560aba01acdf7006e00b40be8951120201e401487d90066419c78782ae805b00b41b4803300ce2cec03c802915f203d455b815101f601c458d92391b2e244c5038087137e513c00386411d662e04893922f1dce1db43fa86851aae00d43f3817680e319043ec82af005a0da401980f5156e2be40338b3b02a20d6c0388b37243a3812038c5e7005a0da4019808d010e01e40338b3b02a203ec07a8043156e2be401480711616061420481f101be008c847919b137e1cdc29c87990fb5037e2f3868504b21fd4a7d408d80f200a407a8ab715f2019c59d82e102a20d6c8f290ca80cf054407a80fb00ce02e416e80a480cf0904043810d00ce26fc03c80290516001a033cb1b00f200b40a880fb1b2e0da491c402d800e019c58d807900522be41fe864102a203d455b835b13ea037c59b808d16763d6c91782e10db226fc4e089c51b262dbc44493db0f5a10ec220908902b614c41e281a307ee2f4c016408d81be2cdc00380671636190457c80790052090437d80870fe204342e78fff1f2a26fc0468b0a81bf037c05c8b3a81bf30f42e790970dd6001c033807900522be41fe864101ea2adc0a8879f10e217c46838b0b01be449a033cc3f01ea2adc0a88ea9161600fc0038af906b601e4014816b055a2cec7ad94db176626fc0ec88e10a72027c033416b848202942f5931482371bac33e89d31e1503d660a815101f603d408d837f012201140bc411b82360dcc0b588711cbd05ae03c816b006e028c149416b81ea001c320811b16762cdc58d81512a121c2c585411b81ea2c6c0a880fb00f2513c91c8d97137e001c320922e81eb36fc58d800700f200a457c83fd0c821bdc0a880fb04822cec07a8293224e00dc4df8d9724720dcc66f85cf17ce238c0638497170503d61208b1b000e01e40148af907fa190437b815101f61a143fa811b0b2e1194213923901ea365c4df89cb17aa3ffc01b876d04ba18f436584b304124b240cf861b02d606fa08dc7f5288e1a141208b1b000e190437b815101f62be403c8029008a046c11b92391b2e26fc5ea821f0fa508de37b837305f5087e342824100f21db412e821f1d8d06ce48989bf2112110464184eb036505461818a9c815f190417e8369014a4cd403c8029046e2af457f80af291a2c440d785df007e001c1fe8a61077e352c0ec82b5137e2f5493991952596054211bc369046e0294620849b10e108de1b48047280205c403c8029046e2ac4547858b0bbe06bc003877517aa270c6f286790c7a540c0a28c44846f011ca00817100f200a43ec8193152e0abc0f5c7752799064e03c80290fb244fc1fe82ae82e30294023807900522bec59b8ab9168a05c40c99401153e44fc1fe8b4a8327244c47088b502e22c3455c8b3715f60294023940106d22a7c2d9835b035e177c01f923a82e31f641578ab915f600cc1a780790052091c0528b4505c225a459b8193204e05c20c9c07923c9029602380790052090404386fb014a2beca088b37188a0d340038d6900664794603944d153d029637d85e7193a064c0f58ab700f200a400383fd0df63d2c41d8c45069a00cc80d80a50fe63e3a0c9c0070df63d2c41d8c45069a01e4557836900661ec405281fd03262bf20f5c6fb188a0e0403c80290482021c2f3800707fa0f1437d8f4b107631141a682ef2092031c0f58a8f035e297448c8913157622d40528c9d0b5907ae12086fb00f200a400383fd1e9620ec622834d06d200cc05281fd23ca38fc0c9c77b1f1d02de03c802900663b0c7878f771d1502bea46835b1579029619480a5016e419a052c641000e0ca405b807923ca0ca408c8621014a2a3c15f86310cfe1982052c79f00f200a420680a515f22bcc55785df0dbe07f4057803f1f1e23f447f87850f0631546f28237047230bc4e640a58482021c19480790052301c55b82ad1616406c989803f11fa312c78c40a1807e40a2040caf50da22bf457d8aff152a29a45794079814a) (ReplayFast.packedGroup 6 0x740a38867011a021401b40b7814a01a43568007291a0c0c54e884b0eea021ca508a99002e0e3c01b4049803a0dec03484cd009202dc7d38cb30fe2033c06b80c301ca08bc023824522a2057206bc01d01722a3a05bc049000e0294a46801d00d202dc01b814723f6021ca508a9c816f1ab402480b7000e0294a468069010a20ec5e485d102a1021600380a5291a00740348ef119662a742e7884b2925012602480fb0d5a02940348007016e02340439241019e021455e8ab7002e28443128036810b00741bd8049019e021462040cf803a2acc05cc70302f50236052801d06f601a426680790052450c4338f810586023462086d305a600cc5908b1b081a162c425928c816f00741bd80b7028e219c6208ee6816f18f4003801d06f601e4043810d0bce31140a28ceb2a05012607d801d06f601a403c80290b5e1764251800700920fd4206803305fa0d1406385b9117226fc0468087021a0294920800700d22f2405b8b3a811b023400e40b7800e1ab4052801d00d2021c92094a124ea035455e404980d217642d786ad014a007405b8b3b009202e4a848bc9006e04340a380868173029400e806910764904a4e81470e4a00da05bc0a500d2073c784890b117220ec920949d137e498a057c0d31a810296705801c81470d0454e409192f21c5a024cb3700d2133400e8431055a1b5c0248ab680d311ec0348b070bce00740038b0b26a20dec2bd8b11188a021c9208091161a1dd404f882f137a23c400b80cf006d005e2f3801d06f63fd40628c4522ae005c3fd94b8813f007431e8643030200da048c069160e01c60e0801c80d301a423d8b0a80d30074038836f19b200740388069120e02360c38c0280d301c4034808d003a0dbc860823d008a093a046c06900ce01c42d7806b803a0bf41b78edb07061bac33e811b0d8237dc04f91d7042e12548b781010a7e0a1418e8823097a0632034c303010e00740388faf1622215c0469335156216bc58689e906de001c3ba899d137e26f44e082fd1b2623c45b78edb2716409403490070d82018c24a8091006e069c88a92cb0b5601ac58786b7192a4d7c0f8811f038902460e78079005218940db408d803a1a54038c07120a203e2038c033011a01c402185af0eee03da038c033011a01e401481cf0fb22ac40388a971b0e0aba046c0790052073c00e8e61070a02440388a9701a6023401b8147000e4904206894b1065023600e8e61070a02445888079005205f445c89bf000e212c65b4081912a181a016c071005a2a62038c5d1010100d64318f2e803b00741c0900d003a0e045388c750bea030c8fd8047048a00d4642832729aa427c19e401d803a038c06f402d8bbe2c1a00ec071010e007407180af014a0434051802d00f200a40038641016e0f84046812105fa27144448e3f0df632742e780b90c9603c48f784a3152e299455840b9803a028c0718071010e02bc05280070c8202dc03c810d07c226fc6c989c5111238fc37d802902421dec05c86b703e22f1c88d89d301fa027c047915309ee482c7e3923f0a3e1862057c071010e028c00e802d00f200a401183a7000e21c405780d70bce3104633834d00661ec47c7827d23ca07f46038a8e81af02bc0388871003a01e404380a301c602dc1b482fd034a415c8668144815f001c07180a3003a01e40b88b45255a47d2040c5d5152d01c603c80810066419c0518293006e038c00e8241266a008c01680070c821ec491886431f1e09f4a838071090a07f408c895f151e2ac43108ece8103028c1498241003a01e4040883b000e541c01680a3052600dc04080070c8620ec071801d04824cd401180790052126c34b89bf1382271445c8d9316de2224057845303a2444407482ce81030da4051829301c600741209335004600b403c802918ce31042e78081000e1904773865f086a2f541fe9507274a26fc4e282eb1b26222406b845301d3064c54b40e3a21e007416e40b7821a190403840a3814617c4380941c81470c0c05181d5060602dc06fc37f0a82038a06bc77524e626fc4e180d71bca037a071c045003a4eca06fc3fb153102de03c80290146322c003883b04820c0c00e802d016e00cc83387b100e227ac47b81db23ee07ac0ee40b785fa2f82051c641014603a49d4801d000e021c086807900520c0c016807101be04849658c6724e600dc2e780b6814703a403c8303003a179c6208c67069a0dfc05280070c821ec447b80a301c600da074c01d10e203a460a80a481d320ec00e8871060601140bc80df810e043400e800700f200a4181802d024201c49658037017235541538af5152a2bcc36f85d5014d02e6043802d006e0074003807900520434090808d016e173c6e040b7938a22244e18de5137e22e431280e92222354c54b8a6515e501c600380790f62419c038408d800e01e400e834d06fe0da405287b1021a01c69de80b6806b4dd41009300803b007405c867d0dd601e47be85e700e23d2c4088798803b1f641578035003a2acc57a802d01720904590807900520ff406f82fd00ce2a64046913f1dce243c6048d172192008a06fc0350172007455980df00ce2a6206fcaf5005a0904590886300f200a4019834f07fa07e41708123227e40844898911121e00dc4708d9711de302414980eb1e1e2e048628c830d0a07c43b688770d96)))) (q (q (q (ReplayFast.packedGroup 6 0x1d5c26941758d0632b20b8c4e100f105aea2280a882bb186401b41558c3e00da0a8c08d01520134869807082971a0434180ec81ff023402680af0db203fa0a3c7c50f820bb4042402981c200a2003c0071f59051600392f6820b001c0824131800e04c2091c00702a9003e003800e8057001c0154121800e1da2041c0070105046e00389fa8233001c900410d800e3ef207fc0071d2d03f600392f281f3001c6bf40f7800e2ff207ac007242d03ce003922081e3001c8b440eb800e2162074c00721a10396003920481c7001c91140df800e3ea206bc0071461033e0038a288173001c67940b7800e33c2059c007071502be0038abe8153001c59e40a7800e2812052c0071601028e0038872813f001c5a74099800e2b5a046c00716a9021e003886c810b001c4374079800e2d6a038c007162501ae00385f880d3001c5914067800e2a9202ac0070e1901360038b468093001c89e8ad728f62c02019c30b04d100b6396804d0e5500a605980aa804745fc8db401d9a8e151c0e58d27235a3f3c7e340179c360c1400b80ab028604f400584230696085c3328b730b91005e18281d314f20d2a003c7d9055e008c019801d000e450c04380790092019c00b8085014a01a4014840d248220cc4df88b9014600b40118033014a007400391432482021403c8029081a20cc4e18de5137e22e40438055006e01a431294a51b365232016c0230066029400e80072286490404280790052103441989c31bca021c02a80370092019c00b8069099a2c6c590802d20f5008e003804900ce005c03484cd05fa4e5c035400780e202940118055006e012400e837b01be425c043883b071e001a038c0790092019c00b80a5003a0dec03484cd00522cec54e8b1b167202e484b806b156e20ec0198099000d015603c804900ce005c052801d00d213340148147000e490402a8b3b153a2c6c0388b390f0e2adc04c806b006501c603c80490d0a1fec3e994d50a3606aa02ac0a5003a051c9208069099a001c03c804900ce011400b837b0052027ca468b21011a01c402a8033222a034c1018355157a1bdc66d408d814a005c04f8b21291a01240338069099a00b400e81472482001c042837b0046023441789bf117202e4375806b21623d049ae8032813f01a4266804900ce005c04f82fd011a1f4c0ba806a813f01a42c580790092019c00b84cd005a029400e81472482001c042837b005200cc2068eb31382270c6f286710c420154011808d01721bac8588f41092e38043728ab3015e2a3a046c67d0091015603c80490d0a1fec3e98f9f00aa5352038c0490ff62e72024c04900e200da024c049002e2c7459b8069014a2d1404280df010e472431290b506462582038c049002e2c740528b45003a2cdc03480790052051c8fd8007010e34b454f80b9157208345a192cb0066034c1aa8202802f01c400b8049014a01c45a2801d166e179c2bd8087000e0dec62286d3188220ec0428069099a01e401b86250b022d0c04f808d1a8e03fc54f82131eaa257c60492cd0172455c35481e70531027e038801d0bce15ec03484cd00c6017c17290e90d820462046c01d06f634746bd80c5233d021600e837b011a0214622809f000d02360248b37003a0dec61f808581be04340434049814a00741bd8069099a01e401486ad0092088c05b80df010e001c92080850c7a043404f905d028a179c59d8f5b0a7211dc7fa9157137e03147ac883100660fd46fa86c12236200403184950eaa44ec0124085810a029403480a71676177c05286ad00f2001c06f801d24820dec04685e71fea0314067876d004602a44af8c0910664bbc1fa86c12236018c24a881b067241ba054c0a500d2012411186ad016e033c01180a9000e1e0c3c2876d01be021c0468017006e00740538b3b0c4a280403c924106f6179c7fa80c522ae021479c93870cea30bc0d088510f5e09ec032849520de1aa419c831d049a10e41639308819f029435680df010e023400b8037014e2cec0039241071d029e052806900921ab405b808d002e00dc06f80072482021c0428775105e26fc29c86251421023605280690092037c0039241014e021c042803f0dbe01e40148b2113da2c6c3ba858b0bbe0232053c7d9055e00742d780a500d2012411186ad01be021c08684a3010a176401f83030dbe0dec03c924118f224b426c847f014e2b7406789bf245e49d497783f501520bf41a286a903ce0712067c069014a012406f808701ae52842d7810d094602142ec86df019d029e03480850bb2012401f84a30dbe00742d780a50446037c043810d01ae528463c892d09b211fc1bd807900523f042d591150aaa029c01940df803a219c0a940d78d5a02947ad8b3b0b5e01a402486df23ce043449e40b780d2012436f86ad014a00741bd8bff1f023114003883b010e043405b80d71eb624f206bc069016e00747c0808706f6311408686ad0fe2173c5ff883b000e012436f80a500f2528406b89bf014e4bba06bc069016e128c00e8f81010e0dec622810d0fe2173c003808500921b7c05280cf917240ec81986c700464b2c01940b7803a3e04043837b188a04343f885cf17fe20ec003804900d2021401f86df014a01e40148b2113da2c6c3ba858b011b20bc02e89bf1382270c7078b6f1bca3d24803888e810b02dc00383030d5a) (ReplayFast.packedGroup 6 0x1cdc04f805913ae02040268021052a023439e873b035a125423f80f105c603eca3f80830f9e02a4321830100e2029c281805d015e34c406f8c2900ca26fc4de814f08e223c405b829b0932181c12f812b10a10176054830100e2029c28186430b1620bc02e89bf137a11c447884990c0e3f940958851053506b601080f1015203ec32182e328fe0fa433e86a30dde02bc2d285cf0b56008404187cf011a02a418080710b16029c906907701ee019c03a803f08d20cdc27d8157125e25847419387047d055e05388f1051a02da040c09f13ae0b8c40180590152029c39b808100a603ee101947e80a7014c4de94d8810320ec16140538c86000c3bd88f112f60b6c3038fe50e3614dc095825f050609841c880530f9221fc040883910ee270c252856481cf0a244b040df8cfa1bbc9ca4059813e02a405284d7045e01e407d8067051e013415f89bf137a22e447880590172080c06f862105b5037e06f8fc500e1037e88891af00d1016605480a509ae0afc4e18de5137a23c447789bf1172365c03380790e6e0ad419480df00b20b8c01c80a3025a01c407390c72266125479f82a100d1039e0388239222201a42f48e1b01ce474202cc07900b2188416d823880b302941fe807909ae02a40538737105620941df80a3072a0e4c3cf812d04be0a0c03880590b9e038c6079015017a2ebc05a4059835a14c42bf805302ae01620d6c1ad1e4e14dc02942b5814a026415a82e31c4608a405742b5824201e2147c0fb00ce08bc10c8078851b09840404219860219f411480c305aa0e8463789d708be405414781e70d3e086478540fb845e01e426b80a9013e1cdc07d812113ae0b0c171825b01460a34026867d0602041c7f884330dd2079c54680050d46475c3cc848d005e01ac05980bb0cad0a3615b80a507fa06bc48c8bd70786270c1468de5223d0a363cf80a7056a0a3402942c3812e451c00287cd18c90ad605283fd014e1e7c15b805314c20a0c7ea422f900e0a1439b822f056a019a15fcbd71cd2100c06f42b5825a01c44018085014a02a4114823d015e013400386df1b0201a4362809901f209fc5d5422f813e0a1439b82b5056e202411742b781f60294024835b06ca02ba117c803010a08f402680a5015206bc26b891907fa03e411782e306ca02b456e80af1b1a01c401f810f1166386c60494d9040108f61808107047908be05280a9035e135c1fe80f905c608bc33a896112be23c460482db1cd208046fb804c845f03e405283fd05c60c1405481450c860804a108df50d02052c11780aa856b03ec06b80cf0567090c156cadd1b190a7e0388301009908f67b584330dd20a7a081c1ed0206095c355421f847a087a154c14301550a9e2f28493203241dc51e89d70cf6018c13d42a585aa0a3a150d36717be3c2214fc1ef025d0a6e39e873b0f5d014e02989830e91099e122824100ca07bc986826724c208ae0c48074833b1b4c374819c83730d8c1b28edb1a3a1b042a1843320ee0a640348043019e06e2021c36500860d8c3408add045608847fa91ff00d613cc2bb84ca837310cc02682450372363436982af0e4a01c214ccdf706650a5e1b18edb0d821254159425b8b9e322406b42318f9a4e7c2458237181e03dc219847d0b864362117c3970285087e1188064833b3cb40264149845e087c0054105832e0522079c2af014a0b8c1fe8203047220ac1df84d7015204140b68299052e16940ce824d024a304c12d806901e6333a12dc5cd097e096a0cec2e3077e135c05282af015218f42b8819d1dc6199c00585e90b7e019c14d8eb500924ad214dc29b1fb5067615780a505c60ff426b80a9045e066c0ce8069199e271444480c3077e02940338a61069a012418983448533093c9598036852f3d94697833b0499041615780a5040608e441583bf09ae16ac14b8203047200dc092810505c60ff441980f3937a23bc0794297840614ec5464293992a0932145d451157a1b9c58841cb83962a9a142c09f0e72023213fcb6501320d3c057427d8f4e14c43d641319bf60b2c18440b7816e04c2025c841071d00b6025802c834b1a040d2427b8bf618ea13cc5fb100109a62fd8664802317ec00840138bf6004a12ec5fb0a4509662fd852084a317ec28e41498bf6052201bc61d006d093e30b8036849b186c01b4247a59200da0a1c143006d04e609c8036848b18b401b42418c6200da11ec635006d04ee09d80368283050401b42398c5e00da11bc50f006d08c63198036845f197401b42238a3200da10fc65b006d085e2858036841b146c01b420b8a2600da101c7f7006d08063ff803683ff1fec01b41f98dae1ce442b876f0b161e944c5897b00063ada00ac687002a12fc7a041eb899e07fa098c7f7026107763fe829683b7104c0fc401f802a007a0ebc84b2799075603f8cd683a7035c71c41d1874e5092066c34f0199073e078908e83971acc03c40c1818201e20b4c3a702d100b63fe802c838b1bfc674419193ae06420e0c36106e906fe37084f08003000422541178a86045a090c3df024106de42786088357018ca1141a7883e082a0d2d4d5046104d63458134834719f46ac41a185fe161a0cfc36317d5064e37781d6830f1f4423a41858d0a1e520c0c685280d05f63fe93f282f7470403c404b8ffa012a020c37d008105e631b904e82ef)) (q (ReplayFast.packedGroup 6 0x1ba43f08123133e30245c58c392625005e02e8c8b002e208405e4017805e1fbc03380a5015206bc02b805d0fea322c15780a30e9a20ac0948621047218e43218017019e039a00bc2fd0bca33f403b90d501da12d400b80ab020a172202bc02f00ba02940cc805700e21fbc03387f50e9a02a406b82af105606bc3108239183a190c7148675015e258c4af803f116a30240878d55106602b417183f5258901764eb805c81cf039c33a40bd800a1d9c24a823318c5017601782a5015202940cc806700ba02f402e8021013e029415780a3052a20a43fc81f305c502f61ef82af05c60efc046829514c2243c6048d170c86079202ec05d01731d7403087cd1b19017604f82af0152029403381af033201741df83df000a0b8c3b183fd14c22464487804d18123554079405d81ae01c415780a9014a019c0d7802f033204841b2875d00c20b8c05787cd017200fc05e85a700ba01aa05ec0ad018a043c8eb88b30dd2029e60483e080bb0abc1fe80610172080c3e68365015e1d7403880a900ce06bc010809f014e117c2d581bb0d3e12348eb80bb012a053c081804d000e246436f90210a5e0a1c6d481f70555015e0518c8a805f275c157802f0fea403c3a98191071a001418e8057062100be04f802f01320294201809f00420a540f1402f813202940cc875d055e02a403087cd040634ec889829d015e26fc0fe8d93009a02f410c823d00ba475c0598815005d01863ae89d7151a064415d882b00c2018c18e8ce2833308c412382cd03d218dc104834d037a081c0bc804503320c443b381ed00ad066617e81df033103be17e834522ea03bc0059047062201d42d085c318e506f61188247059a07a431b806104121fe41ef81bd1052246c0514207869a08241188247059a07a40da820684930ff45f342078c6e01ac1038310848f0b540f4c23104120bf41a680050fde0c8418f80c500ca07a41664231841208c4052423f80ca03141904231854a019c1ad80af210207b49878add018a44640024207840e0c1a117c00703c506661039047068e09240cc82c10855089e13f8b6701490826024849b045209fa102c215060d079611c863d03ca0fa405141e58406209441482a3049e09345d8933883c3088c127414d818a041c3778d63092a12340328075041205320e6c1ff04161cca0e2c1ed1fb203520dcc3211a6e5352016c02d06e106b610083d3035a283c19a800b0282373a0cbc13b032e31ec0a1419783fe0834345872a81170c3c0454181835a082c7648037049e065c0c041ad8d0a1e4c0d64181801609b40c04091800602420d6c2230e55060e33e8ccc82df082c127415781e2124c1808b4b168a1b8c0ab87e1133e30246b791f92032275c8ec415786020d341b08a9f0be619120a3c6d90daa02ba085c08d0db21dbc157806900ce033c07880a9028a10bc9b38da91ce226fc0fb81fb0003089c45a8d9302164e2c000413d89261c145b4408b8e0a124c0458b68826726f4096c97b0561022e096808b0f9a0aea096c705092605cc5b487d115ba16ac85c93c4825731fc9db834482130d9c8a741038cfa1ba432b40bd8dfe067405740838dfe040a040d39f2732470a014cd47091a53542f48d4721d2151c13d816f02ca079c014407b86420c940f680b280430084157405d8cfa1ba47c586a280b33d049f080ef033d0086054809f0e6e0164010807901ca0a1402e82e300f6013400380bd1b1a020c03886d30dfe020405780691dba02646fa836305fa09e476d86c1092a091483b80fb84620ba205ec04d022a039405780bd013210340fe8edd1f1e1b7c1aa8071025a019a05ec7d10f9a06940dc8296810700e40268d8d00e2045405786df29aa475c76d834d01060d8c04c4083881a2eaa040c04d1b021b7c08a80ae80f710cc374803903c23dac0f386e9007210cc33e82e301ca02a403d806929aa475c9cc807522a23b6c85d8221069a019c627809880f71ba401c867d0d46020432b80bd00f6520413c824681030c04374867d199a3cdc01c8f4101be51b405d91d680f71ba433e865701da02f403d80ab2902168413c81490b9101760108079050a016439b805d0cfa0c0421986e91ed60f5401c8081199a0cd479b80830256042407d865682573dac37481e5039a4fe40328133076504267a080df01f701ec09e82050765037e771814722fd020e374867d01be0714041832c8103395c00fc30108661ba401c801f07aa3dac040841d08363b8c658946522da38dc22787c081031ba401c830b0cfa1a8c7b583010102494c07d949b1cfd03ee33e8f40810301fc3c78cb10d95007e1ea8f6b0dd219f420c87bd003e08141d9813d026e3b8ca07806528c215a4084405d804201e414280e500b202a404f8737009a001c02e8201010201a49b389bf1b2e3aac72b826700ce02bc07d82ff052e026207dc1fd268d02060268737022a02bc04082b300e102de56e824281071a0c70c408184021b7c040896f174e25ec4e08bd707ea000c38d8255009d02066a18d9d03e2026420c83050102386a02ec04d01ca01e40c180a880731a0424686a28043016439b802107b200e486388690c4208e414a805c8103052c1a5405d8152190c01c883b0711008602c809f01521cdc17189d701020134010808d01e20a5407d864328fe0174786873b0e7a02dc389815680bb) (ReplayFast.packedGroup 6 0x3b6c36080d1038a015435f90b1037a0a620e2d01d0a960a9a068c0d5210206f40684135822a0bf41b18edb0d822fec031849520ee0ba414c8039037a144409a8025231e0d0a077c2fd06c63b6c85886c105d243641228c0f046e170c41140d586ee07b47ef80c51bf20712030c37703da3f7c56e82fd24360354122806101dd03ee08a82fd06c63b6c5fd86c1092a091483b80fb052d0826a6a807524a1081e1bc85e90c89080e122904e82df07fc122814902dd043e08794ea81bf104406f4009801244a204ac201012907d62ab903083d71964208883283d3179404541e5811603b20f0c131139603a20efc78d215d074e3b68e2483a31e2402b414b860a080470d92110d02052c03a82a8839f090403241cb81ea04340ab8e690251005e09d82010482005a0e4c241048a01920bec7fd02fa0c3206fc6551065001600280de8053001401441c1800a072a0dec00504f105ee002817a836300141254199800a45720cbc00505a10646002836c81830014060418f800a4b820c6c005077105e600293f682e300140b8416d800a07420b5c005263105a6002816882bf00143344159800a27ba0abc00523f9054e002924e81eb001407a4141800a4aea09fc00524ed04ce00292a88263001495140e5800a0392095c005141104a60028b50810f00140434085800a0212091c00515b101e60028078824300145534111800a2d5a086c0051691042e0028b3e820700145af40ed800a2c52074c0051649032e00283f2812f0014560405d800a2bba01bc201048a1d3c01b40578e5a28d43e182bd05ed003e09d8b9b012d001608880cb00ae0014074805d107621a43fc800f011a0b8c04c80af0152008404f82af1ec226fc4e08d9316de49246e2829e8197001406582fd06c600141f48869241a3b6c09f40cb801e023405480f1055e044414a8021013e032c0078111013e008415780f1000a0e940f781e7248a02b41b182fd07d2015c057808d0406087c6fb8299105601340a28767028e36a41298e71044a042a065c643026635ba051c379094d003e00283e902062d045ac80f101d2275c02e8121201e04343e687cf040620445548b5301da2b0c37183610fc2267c35780a315b649141d28363015a03140ec81e713ce1b0403a8b1702f20c6c593800f033d028e0868b590dc603c41b087e1135237944d38ba712662dbc5a08a0d2492055c58b858b007e028c7b6902b09b611fc23586a90b560764056859922e245cc29281f50195040e0818121800a0de41f480c313760172081c103000a0fa417e8235248a0e941b180e913ae017476d8add03ce080c40891d70d8201d4188811b21b20154153831b1b0a137c0c6411b860201ac19b85090227463c095410380ae3b5c078800507d203a44eb825b201e01743e687f90406204408189bf19261f843698ce50515040e078810280bb275c00283e900b9015e07681ed0f9e535402b81888223057c002410f8262086c6fd4105a31e217a005c14903c209340a0800a820730a432181cf15c903ce20681e281db00141f4897281d3054c00240e78f12351206dc0f9106102f611b854c817330245c58e4b01b60cba049c27d01261eb2019c271006502c647c876d11de4502053c56f04a1028e31390a8806f082c01b8097832e05043c540958cfa386a03dc09f0042078a03bc16d02c6005c2d5400589ae0012017c099055e019c17187cb00d1003e0639130800b003c00286370179005e01b8f650499003e00780970172028a007c9d7001d004631f8643164d003e8078017033200bc17e87ef00ba1f343fc82030022035c03b800f16822aa458b8b05035e4c3c3ae8ac30dce226c4d389a91266329c0e481c1018e02b422f81bb0b56076434f847f091a45c48eb8f6d1fc605640f881eb0696454c1344077805e1fbc06b801100ba080c3fc87cd05fa005c0cc80770eba01ec3f086d300061a8c3cc91d70d4a00e42d081e702b203b408180ab02d604943218607119a0f8203dc02f00ba1fe4101807700221d743e6899f181201ec36986a30f32475c35280390b42079c0ac810302d6190c1f0407b80ba080c00b802f0ff2004403b849b133e302427589a7174e1d7498787cd0fde01ec056845f037616ac34f848d23ae056404a814f020602c41f088a70c86194c4288b39156e473c59b407b9352329c4cf8c09014e0f8441983f51262460403d40a7933e302427589a9194e269c499879f01ae18f432190e30ca62ce454e8ae517aa1db478b878113fe2adc0e98e090b2101de05180968023017410187f9005e1fbc00b8199023601ac2d380ad018a01dc48d801116822aa458b8b05035e4c3c561889b19520702008c7ef023601dc03585a7018a03dc60784950f3201d412e86d30dd200443f08111014e267a03dc3fd15ca2ab454981af038101de007807b102e01da03dc6d303620a2a03bc07715fa2bd45018afe80ef01dc58f8b211af22b8203bc65113963ffc94f8a0315d501861fa919480bb20ac02bcc5f032100be03b80e3002e025c01790e90146030c10c8229074201840dc81bb29aa080c08980ab024a015c56d8b1716962c9c56186db0946063a02bc05d1dd6015a03bd1af005d01763218057a67e26f447880030c0d00be06b80170332048404b87b1014601843ae87cd0f9e080c69d807b01d203140ec91d70da6))) (q (q (ReplayFast.packedGroup 6 0x23c9c9815c8073017401c8043069a030c03782071fbe459c0f787d502e206c417e810d217602f46fb8105092a06f408080d180fe1e4c13940bd85fa046c24a90ba80fb04b44b7405d8346010c114805d0faa055a02ec2290072021c0da930f00be454402e806b21022b7424a821301790176987915121020bf40d3805d00fa489402e803901a2091410b814902b900e60a080390266010a01cc141008600e43ea8171812e0d5c091415782460d64090403982d200e20a0c039008605041a680df05fa1bcc10791810cfa2a220a0c2fd0072010c1a68edb08661b02089c2fd0225043e04b8361024100e60218039021e04ce3ea81319eae0d4c091410f8072010c1b280df8faa02e67ab835d012d015e0ff872b0e5a015c105822328d6471201cc0430faa00e4090836106b2025c1b2812280731f54021803902460d5c08a809680731f54037836501da042c2ee810f0fde055c8a880030282071424a894901ee23c45e8403181863f7c0f781c9006206e41f3803881131bf4733405da76e067a028c3771f09010e07a87d500ba010c08180b90222066c07680890266014407686e1020606040bb405182461b8408180df01d2175c3f089a1133e23bc6048b8b1b4e103c0f590c503523c3c422806d118223ac02840df8dc20604091867d0dc2040c862812903fe537c10c8b8d198902263ea80b90222066c07686e10206017402186ad0652009c04b817101823d5c09880df113606cc04440df85c21b844cf8c09081e320c06f8c3900da236c0bf41b391361b1408c417f934e324c62a8c9b0365030608180c101d2022432887e1133e3024357823b1065030601380ed020603040bf8181937e324c10c417f87ea05da0b8c7d50086009c04b80b9033603b402e81711eae04440818233025206640eb810a82e31f5405c8111033603b43708103008605c407480890fc2267c6048103022203240948a7d021505c601380ed0dc208cc09480c107ea107c8c690c5029208442e340c186c60bf461983430612031c0f880c11a660702028c17f038e0994140805126f902e63ea81030086066c07680e7017206f40b88123026606043ea8f5700ba010c10480e903c2175c12480d3137e048464982291136025a104c4330dd2060ca4094df04b216520c0c0ed02d2025c02386e70dd2022c219818100ca267c05187e082e337dc02140b98faa066c081820900861f5407381230266056c07686e9011619f42198065018a09042d58171091a04e40dd807701720b9c4cf8277113611e404b42098086066c0fdc0e70dd2022c33e843300ca031412085ab091a04e410a81bb05ce45140ba419b8602010a0c3c7811061060660481779872042a097c085299204ba0b9c085025d05c62e790e9023104e6a6a81390156491c0ae8579298a066ca0740318b56169c34f848d006105ae0ff8df9018a16ac246803a8237021c17e836300be1b0412283110b56030c08d8074812707fc049816b02da198c104416d9ede16640e785aa82d707fc33e86a302ee061ca40405982d21ba433e94df00b105a637489fc8147173c051811882b710cc8a886e90116019406281bb034619f412085ab0372169c246837929aa04e403580ab199a170c02c40e78dd2022c00c881b01cd03260ff8b9c812707fc3428063048a0602045c67d2731014e33e818300b1010e02184d70faa043402e81030262014c0cb811102d21b544d689bf138227142e78d9319262dbc444945b0d6a024c114808b02e1024e08886d51eae04ac04b816d079a3cd417081fb02b6154c26783c31162024a029c7d50206010c0988f5700ba043426b80c900a603b40b5812302e6025c066810a82e7010c3ea810d0192135c02e81030262014c076816b0db630ac114815302424cb4725416b86ca05ac04b4053821a04ac37e849302163fdc0a9812900a6078a0b5c6dd020608647ab805d133e30246aa810a81931f540868043019205ac36986db0dba03b404b80b7008206320b5c7d50192048c08180430262017408684d702d6054c0948e4b145a078c4df80970e6e324c114817302e105ae06487d50086043401e867f185636340b580ed120226ac10c40c98faa040c0218f5700ba043426b8365012e1b74119815317aa26fc64987e10b9e032410f40438faa043402181110daa065c078823101de040a0b8c0ed0f420482077c10b0c8620bc4df8c9301de1f82021c7d5022a025c118810300ba043407a810b0c86010c0918ecb1b323aca021c7d5020608c4085864301ea043408a80970dba04d40b880430fc235dc0a042318faa08c40888103021a018409989ad01df05c4103817a80c3021c08681110daa065c078810300be1b0424a82450b4a173c3f0899f181220bc0ab80610406015407742318faa08c402e42338cfe07fc6fa4231821a045404b86dd020603ec0918ecb145a240409489ab007a19fc6c6821f81da086607a94b7021503ee07d81c4817b475c35481ed00a9020624a82450b562b742d28ce520ee13b405e807480870bf41b18edb0d8212545fd80811b1a164c0214209892a123434f820880732fec8eb80390fa21a0c56e87e90b561a645df408186c61bf417e81a5010107161b182fd1db62fec3608495048a16ac15680f682cf0bd455e40b7816e098a02fc36305fa017c1f38167261e0be2068c2fd06c6) (ReplayFast.packedGroup 6 0x3c003809f09ae013404180af0296036c04c89bf1b2600e4796403d8012000c26b80a5055e0b8c1fe803d013e0084117403d802200241578003014a0b8c1fe83c509ae013433f874b185608cc0ff80af0132089c07e81fd01623e3a001c009022a02bc157804d01f6081c04c80a901ea019c0fe8003006e0b8c5cc809f0042001c38b897d1b261adc01cc19d0dbe02dc0384037801204540578355009a07f421882af0f3e10341978f8f11fa365c00387830f0a31544df867f0e96016c6c6806d00e223d436f80a0803b00748d7401180f2002600487d5006e04443718011012d00de3ea8037001200e4180808301da1b9c04b4011807207b401b81071ac615249308011060201140a64037801200e43ea810d0daa1b740888083012d007e062829080131f540818011006e046401e81570012135c05a81790fc204444cf8c09218a010c09440098faa004401e8157024600dc18080ed0232040c090812b0072395c04b803f003e044407887e1134e267c4d48b6f12663024653809d0012010c09481991ade3fac0fa8851123e37fc085401f8072395c1e9830100220bfc37484330032022c0328073018a007c19286a100d616a201ec7d5006e0c0407680110232040c0908039004e02540218097021e04a401f803d1eae135c3f089a7133e2dbc62a8c09009e24ec4698051022206640c882df038635f2028c03d09ae1f5401b804302520044013810f02321f844cf8c09007202540818f57009e24ec45389a9194e0c040768121012e00fc3748433011601940a7818f25cd00f63ea8011006e009c0878039012a0c0408180e5018100de3ea81030022048408680511eae0d7c01b8111007a048c0bc89ad132a173c2f181e5012d00f602887d5002204847ab835f09ae043405581290112015a01bc05109ae1f547ab810d0206004401c8083006e048c0598061021a00e40418097024607f4008867f007a08746c691e3038207641158fde806f00dc00887d5024201447ab835f09ae0434055812901131f54081801102f6042c3f08c0b29b100de01c80830faa01447ab810d0206015c091803700c304a409f8d951c5900de0088039006e063202bc03900a2135c3ea8f57020600440908b99029603a4882899f1812072a028c7d5020603943ea80110072395c087810300a2065c07780510faa004401c8e570206018402b813f174e269c0bd815880af00e4100803d0082015c005816f0112168c0b64061802200e472b810f00c101463ea80110072395c087810300a2023c05c815301dd02e608680391cae025c09181fd07a6004417f867f007a08746c691e3038207641158324811f01443ea80110072395c08783d3020610645c2822117f603bc56e876d005a054a028c05d0071004e17f805107a60d8c20c8b8504424a540478c6918fe079c8b792d304ea11741d9818b002501ce1e986e9011610cc03280c503762e1417f80510cfa52040298015059201cc09b8854816b004401c82ff0dd2020c219808b01663f3c11f40a78ffa19f43748c2b0e9602140e8401985fe01443fe867d00321ba43a58789045a3fdc0d6872b0d9e391c5bb80a681570fbc01c400f8e961ff433f81df1856003c05f800b0292055429e8fce811f018c0f790b6810707b437f808307922fec03ac0c524c1017603a825715ba02242d540578072395c05e803900821ff41e98011252a0d8c20c90910436023c1a4404f880a061a021c2f3007100de3fe82ff006e003c7e7912b25b2002c13581ce80670f4c3fe81a1083a00ca020c7fd083609bc027401180720bfc02b87d50222004402086e3016a025a008c0570faa010c7ab833f0022048c05580cb01d202e44cf8c0900b9032e01480ab8faa02ac114809681731f540748043002204c402b833f0fc2049c2eb80ec81571f54008803905fe08040559481021902ae3ea80430206048c02b8111132a3d5a02ec8ed0205004600880570faa04440218f570452049c05c8097021603b4170853480231cdc0d280570faa0444021803904521b143f780ab024e02e4085838701da004431081be8083015ca1a804100ba059a05ac37d1f090226122824102c101d617f82010fa5015e3ea810300720bfc04480430172025c26b810b00ae190c03a810d0cfa1ba4045812701da04bc37382190ebe267c0848c0902f220ca03ac10b0dba049c01480ed01d208646bb911080af00e417f8089008601d405a80570cfa1ba4045812e80af00e417f808900861f5405c809700ea03b43738219133e30244d38ba7016a02ac042810309ae05e409f88310cfe1db402b40bf8402021417f867f001e077c02b81dd02921c9c0aa40bd85fe1ff433f821d23c6364205ac2010e962fec1ee813b017e06ec83240ab821206943f78245070d02261be81ed058a46fa03ac08500820bfc055874b0cfe01d4007808900ae02d4344878a8157080404280bd0dfa010417f80cb0d021a0c2228143035602ac9b780dd01c23f3c9fe81170525032e10086fd273e4e647e78065027602fc0dd936e817b06949cf810880eb003c13891370d1a3f3c3a781cc80873aac01cc0430072037c0218039045201241a681ed210206d4987815f0312031402280750c1e032a02ec6d522ed00e602e804300721f54087406f840a0bf476d86c1092a16ac03a8237104612f48c7819f18fe)) (q (ReplayFast.packedGroup 6 0x2415782950062000400282ff04025202002c003000e0024006800f000a0264157829501e2002a002c00700020024001800d001e001400980a5004e02bc157829501e20c0403886e5012235ca009c0070006000400b80130029005e0008095002b001c00a81bd1bee000200ac00905c6000c0038009001e0034157829501e200540f980a4802b000c00380010cfa0bf41b18edb0d82091424a85ab018601bc089811b00fe085408f400f800e002404f400d800e004400180090509001e00082f300060014008800905c6001c05780f1055e003404c840d001e029411383c505c2281c0ed90bf1226244448782551b2e23bc60490631a7a32047268c83082a031c0f88125013605d4015846929aa1c82007c003002200240068099055e0b8c07880a9001e190c1b58eb2801f000434280930eaa37e48a880c5048206ec0b5400d800600241718087001a003c05280050012000400880a9001a01c42c582af01921894321801501c63c9a00ac001001203240038028801f000c02f80010d82018c6fc8363000e1afc24a9077001e044c8c780f7068614f4012400f8002018c068400d86020002003c0010dde041c0f68ea11bf201d40048001000e041c0d180a51bf2358c01386ef0452123408c94d5005e52040c2819301761c740114007800207fc6b1848d29aa5202000c00500220024001804d000e027c3b78285001e000419f82af01f2078a003c003002200240078001000e02f40754007800e19fc09e800900e202a40018009000a013436b800f00020cfc15780f90eea04744184007801a001400180090002029405782e1001e089c0268099067e0abc07c8775000e28944c48150801b002439b867f03da1aa423f8ded0da624740388001001e08a402480670152035c0018009000a004400080a5035e162c3a08743001e026419f804d055e03e43ba8831137e270c4e28e0f1bca222426e800d036e3eac16c862b0035003e00880050012013400a8071002e0b8c1f7800e802f000c002800900220abc026877500020294a6d89c31bca0cfc01b801500e20bf4054858b2942075c03480af0466007406b8d28802b000c0028011001202a402682af0eea0004052833f036a049c057814700ce0b840d7835b000e012c739844300d20f140a582e2800f000c00480050022049c03380af092602a4052833f0e6e0a1483b8f6f0cf601a44ce89c3138a37944448007101a00d2005c0f305c5000600880050012013400082af0eea00c2000c009000a0044026800100e2002c007c09f03f202a2005c011000a0024026800100e20abc0058069294202a2005c0050012000c02680d5015e08cc04c81fd00020154157877501e2002404c81ff040e1afc033824106aa003c020800a800300140088009009a0abc3ba80a900960002007c0090132266c1714001800a00440048001013202a402682af0eea049c033800f00d205140678de6801f0014001800909260134157877503d2080c2f28243015e166451e81fd0e6e37e407f807d013d0006001808700be1b0400880090006001424880a9009a0abc3ba80f1024e06d40408203048a019c06780af028e1cdc3aa8069028a16ac739809f24ea02b416b842f1b5226fc0fb82250001001600180090119000e0048011000a02a405282af001e026400191130c860daa001c009000a003c07c8085055e135c00184330dd2022c032801f060219f412085ab091a005404f8021002e04e40dd807702c60754923827702ba11e42bc81d303c500560028003014e039a007c01100120abc00284d70152029400186e9011610cc180867d05fa009c3e981730e96003c3128643037a0c8c084896100ce04646d0400f800619f418082fd0fa608040fd40058012000c18086e9003e10cc8a881bb055e088404c808b00ca05a402380a3015e056c33e80f5001e019c002806900d6034c28a85a717ce0b8c0b283f500320ae2002c00306021ba400f843322a206ec110815b02d2022c032867d0306005402980591e6e02ec002874b00e606f2007c009013201941808047014642ec755820729aa29341718069092e10344714007801205140548067019e3682001c0110012000c1578007001201340078083015e00b40528003055e0fbc04c80cd015100b6008800900060abc0168007800e00c2016c009001e020c0578eab00ce19fc3a58d8d00e200fc02686df00060abc1f780a901ea026432181fd06aa00b43b6878b105e00cc4df818911c2378a016c7fd05fe1cac0168cfb066a112476d817c806f002415783fd00f500a601480ae801f0044004800f00060abc018c04b0151003e00482e300060abc02680070cfe1d2c6c68071001e029426b83fd006201a425180e311c500c600482af000e003c0528c2b015e0b8c00180298022002405480290c8648cc033400f801219fc3a58d8d00060abc026800f00120044034865100e20654054400f80120b8c0018135040e026405480f5006e019a001c05d00120abc171800f014a0ff426b800300d201340188bd5137e364c03d80090cfe1d2c6158d8d015e174c038403180120abc007876d000e07fc04280d8801f0024157800f000e045405782e3009a03ec04c840d03fa00c40728f8e806300241a683550062019a007c1ff0e9619fc746803b091a08347b78ec8800700241578003007a) (ReplayFast.packedGroup 0 0x88003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473862 : (runProg 6 (evenMask 217) (s2473862,get4 s2473862 0) p2473862).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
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
  intro h58 h90 h105 h106 h112 h114 h123 h127
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2473862 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3155 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z916,Z3931,Z916,Z916⟩,Z1540,Z2291⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3328,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1065 6),Z4008,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R (R Z1718 u42 42) u50 50),(R u121 (R u114 Z2522 114) 121)⟩,⟨⟨Z536,Z3579,Z536,Z536⟩,⟨(R u121 (R u90 Z1251 90) 121),Z4099,(R u121 (R u90 Z1251 90) 121),(R u121 (R u90 Z1251 90) 121)⟩,Z1866,(R u114 Z2687 114)⟩,⟨⟨(R u7 Z700 7),Z3816,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u90 Z1417 90),Z2017,Z2821⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3200,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z950,Z3950,Z950,Z950⟩,Z1566,Z2329⟩,⟨⟨(R u65 Z399 65),Z3388,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1102 70),Z4027,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1752,(R u114 Z2586 114)⟩,⟨⟨Z578,Z3633,Z578,Z578⟩,⟨(R (R u90 Z1318 90) u122 122),Z4128,(R (R u90 Z1318 90) u122 122),(R (R u90 Z1318 90) u122 122)⟩,(R Z1902 u69 69),Z2734⟩,⟨⟨Z739,Z3859,Z739,Z739⟩,Z1459,(R u106 Z2158 106),Z2865⟩⟩,⟨⟨⟨Z187,Z3267,Z187,Z187⟩,⟨Z988,Z3970,Z988,Z988⟩,Z1612,Z2384⟩,⟨⟨(R u106 Z460 106),Z3446,(R u106 Z460 106),(R u106 Z460 106)⟩,⟨(R u71 Z1144 71),Z4046,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1789,Z2626⟩,⟨⟨Z622,Z3686,Z622,Z622⟩,⟨Z1365,(R (R Z4146 u112 112) u127 127),Z1365,Z1365⟩,(R u70 Z1944 70),Z2767⟩,⟨⟨Z792,Z3884,Z792,Z792⟩,Z1483,Z2203,Z2906⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3283,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1022,Z3988,Z1022,Z1022⟩,Z1636,(R Z2430 u112 112)⟩,⟨⟨Z504,Z3510,Z504,Z504⟩,⟨Z1181,Z4080,Z1181,Z1181⟩,Z1828,Z2664⟩,⟨⟨(R u70 Z664 70),Z3759,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1395,(R u7 Z1977 7),(R u114 Z2792 114)⟩,⟨⟨(R u114 Z875 114),Z3911,(R u114 Z875 114),(R u114 Z875 114)⟩,Z1516,Z2242,(R Z3077 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u58 Z3176 58),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,Z3935,Z928,Z928⟩,Z1545,Z2304⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3339,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1073 6),Z4012,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u106 Z1724 106),(R u121 Z2529 121)⟩,⟨⟨Z550,Z3602,Z550,Z550⟩,⟨(R u121 Z1258 121),Z4104,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1879,Z2691⟩,⟨⟨Z709,Z3826,Z709,Z709⟩,Z1421,Z2025,Z2833⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3207 u122 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z958,Z3954,Z958,Z958⟩,(R Z1583 u127 127),Z2343⟩,⟨⟨(R u65 Z411 65),Z3413,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1113 7),(R Z4031 u127 127),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1763,(R (R u114 Z2592 114) u122 122)⟩,⟨⟨Z590,Z3645,Z590,Z590⟩,⟨Z1322,(R Z4132 u112 112),Z1322,Z1322⟩,(R u6 Z1912 6),Z2745⟩,⟨⟨Z751,Z3863,Z751,Z751⟩,Z1466,(R (R u106 (R Z2167 u105 105) 106) u122 122),Z2882⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3271,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z998,Z3974,Z998,Z998⟩,Z1618,Z2389⟩,⟨⟨Z475,Z3470,Z475,Z475⟩,⟨(R u71 Z1152 71),Z4065,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1797,(R Z2641 u123 123)⟩,⟨⟨(R Z630 u69 69),Z3718,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1373 u123 123),Z4156,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1950 70),(R Z2779 u50 50)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3896,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1491,(R (R Z2219 u105 105) u123 123),Z2910⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3305,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1037,Z3992,Z1037,Z1037⟩,Z1640,(R Z2434 u127 127)⟩,⟨⟨Z512,Z3519,Z512,Z512⟩,⟨Z1193,Z4085,Z1193,Z1193⟩,Z1836,(R u114 Z2674 114)⟩,⟨⟨(R u70 Z673 70),Z3763,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u90 Z1405 90),(R u71 Z1991 71),(R u114 Z2797 114)⟩,⟨⟨(R u90 Z882 90),Z3915,(R u90 Z882 90),(R u90 Z882 90)⟩,(R u90 Z1520 90),(R u106 Z2253 106),Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3186,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z3940,Z935,Z935⟩,Z1550,Z2317⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3375,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1086 70),Z4017,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u114 Z1731 114),(R u114 Z2570 114)⟩,⟨⟨Z556,Z3615,Z556,Z556⟩,⟨(R u90 Z1298 90),Z4109,(R u90 Z1298 90),(R u90 Z1298 90)⟩,Z1884,Z2703⟩,⟨⟨(R u71 Z721 71),Z3830,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1442,Z2035,Z2839⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3233 u59 59) u61 61),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z972,Z3960,Z972,Z972⟩,Z1587,(R u106 Z2362 106)⟩,⟨⟨(R (R Z446 u26 26) u42 42),Z3427,(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,⟨(R u7 Z1122 7),Z4036,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1774,Z2601⟩,⟨⟨Z607,Z3654,Z607,Z607⟩,⟨(R (R Z1345 u25 25) u59 59),Z4137,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u6 Z1921 6),Z2750⟩,⟨⟨Z760,Z3873,Z760,Z760⟩,Z1471,Z2175,Z2887⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3275,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1002,(R Z3978 u127 127),Z1002,Z1002⟩,Z1623,Z2394⟩,⟨⟨Z481,Z3486,Z481,Z481⟩,⟨Z1158,Z4071,Z1158,Z1158⟩,Z1805,(R Z2646 u123 123)⟩,⟨⟨(R u6 Z635 6),Z3724,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1381,Z4160,Z1381,Z1381⟩,(R u7 Z1962 7),Z2783⟩,⟨⟨(R u65 Z830 65),Z3901,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1506 u26 26),Z2228,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R (R Z3314 u112 112) u127 127),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1048,Z3998,Z1048,Z1048⟩,(R (R Z1661 u41 41) u49 49),Z2456⟩,⟨⟨Z521,Z3543,Z521,Z521⟩,⟨Z1202,(R Z4089 u127 127),Z1202,Z1202⟩,Z1847,Z2678⟩,⟨⟨(R u70 Z679 70),Z3787,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1409,(R u71 Z1999 71),Z2808⟩,⟨⟨Z898,Z3921,Z898,Z898⟩,(R u90 Z1526 90),(R u106 Z2263 106),(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3193,Z35,Z35⟩,⟨Z945,Z3944,Z945,Z945⟩,Z1561,(R Z2324 u105 105)⟩,⟨⟨(R u1 Z373 1),Z3382,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1095 70),Z4022,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1747,(R u114 Z2577 114)⟩,⟨⟨Z574,Z3619,Z574,Z574⟩,⟨(R u90 Z1307 90),Z4123,(R u90 Z1307 90),(R u90 Z1307 90)⟩,Z1892,(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u71 Z729 71),Z3848,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1454 u25 25) u61 61),(R Z2062 u112 112),(R Z2856 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3237 u59 59) u61 61),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,(R Z3964 u112 112),Z976,Z976⟩,Z1604,(R u106 Z2374 106)⟩,⟨⟨(R u90 Z453 90),Z3437,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u7 Z1130 7),Z4042,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1780,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨Z613,Z3661,Z613,Z613⟩,⟨Z1353,(R Z4142 u112 112),Z1353,Z1353⟩,(R u70 Z1935 70),Z2755⟩,⟨⟨(R Z787 u112 112),Z3880,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1478,(R (R Z2194 u41 41) u59 59),Z2898⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3279,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1009,Z3982,Z1009,Z1009⟩,Z1629,Z2401⟩,⟨⟨Z493,Z3501,Z493,Z493⟩,⟨Z1172,Z4075,Z1172,Z1172⟩,Z1823,Z2654⟩,⟨⟨(R u6 Z647 6),Z3739,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1385,(R Z4164 u127 127),Z1385,Z1385⟩,(R u7 Z1971 7),Z2787⟩,⟨⟨Z845,Z3905,Z845,Z845⟩,Z1511,Z2232,Z3052⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3319,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1056 u69 69),Z4004,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u65 Z1679 65),Z2460⟩,⟨⟨Z526,Z3574,Z526,Z526⟩,⟨Z1212,(R Z4094 u112 112),Z1212,Z1212⟩,Z1851,Z2683⟩,⟨⟨(R u7 Z691 7),Z3801,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u90 Z1413 90),(R u71 Z2004 71),Z2815⟩,⟨⟨Z903,Z3927,Z903,Z903⟩,Z1536,(R Z2274 u112 112),(R u121 Z3138 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3158,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z921,Z3932,Z921,Z921⟩,Z1541,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z315,Z3333,Z315,Z315⟩,⟨(R u6 Z1067 6),Z4009,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1720,(R u121 (R u114 Z2523 114) 121)⟩,⟨⟨Z537,Z3591,Z537,Z537⟩,⟨(R u121 (R u90 Z1252 90) 121),Z4100,(R u121 (R u90 Z1252 90) 121),(R u121 (R u90 Z1252 90) 121)⟩,Z1869,(R u114 Z2688 114)⟩,⟨⟨(R u7 Z703 7),Z3817,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1418,Z2019,Z2823⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3204,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z951,Z3951,Z951,Z951⟩,Z1571,Z2331⟩,⟨⟨(R u65 Z402 65),Z3390,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1103 70),Z4028,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1754,(R (R u114 Z2588 114) u122 122)⟩,⟨⟨Z579,Z3635,Z579,Z579⟩,⟨(R (R u90 Z1319 90) u122 122),Z4129,(R (R u90 Z1319 90) u122 122),(R (R u90 Z1319 90) u122 122)⟩,(R Z1903 u69 69),Z2735⟩,⟨⟨Z745,Z3860,Z745,Z745⟩,Z1460,(R u106 Z2161 106),Z2869⟩⟩,⟨⟨⟨Z188,Z3268,Z188,Z188⟩,⟨Z990,Z3971,Z990,Z990⟩,Z1613,Z2385⟩,⟨⟨(R u106 (R u90 Z463 90) 106),Z3460,(R u106 (R u90 Z463 90) 106),(R u106 (R u90 Z463 90) 106)⟩,⟨(R u71 Z1146 71),(R Z4047 u127 127),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1794,Z2627⟩,⟨⟨Z625,Z3689,Z625,Z625⟩,⟨(R Z1370 u123 123),Z4153,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u70 Z1946 70),Z2768⟩,⟨⟨(R u1 Z795 1),Z3885,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1484,Z2205,Z2907⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3284,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z1025 u5 5),Z3989,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1637,(R (R Z2431 u112 112) u127 127)⟩,⟨⟨Z506,Z3512,Z506,Z506⟩,⟨Z1184,Z4081,Z1184,Z1184⟩,Z1830,Z2665⟩,⟨⟨(R u70 Z667 70),Z3760,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u90 Z1402 90),(R u7 Z1978 7),Z2793⟩,⟨⟨(R u90 Z876 90),Z3912,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1517,Z2243,Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u58 Z3177 58),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z929,Z3936,Z929,Z929⟩,Z1546,Z2305⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3341,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1074 6),(R Z4013 u127 127),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u114 Z1725 114),(R u121 Z2531 121)⟩,⟨⟨Z551,Z3610,Z551,Z551⟩,⟨(R u121 Z1260 121),(R Z4105 u112 112),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1880,Z2693⟩,⟨⟨(R u71 Z714 71),Z3827,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1426,Z2028,Z2835⟩⟩,⟨⟨⟨Z88,(R Z3209 u122 122),Z88,Z88⟩,⟨Z959,Z3955,Z959,Z959⟩,(R Z1584 u127 127),Z2345⟩,⟨⟨(R Z417 u105 105),Z3415,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u7 Z1116 7),Z4033,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1769,(R (R u114 Z2593 114) u122 122)⟩,⟨⟨Z596,Z3651,Z596,Z596⟩,⟨Z1330,Z4134,Z1330,Z1330⟩,(R u6 Z1915 6),Z2747⟩,⟨⟨Z752,Z3864,Z752,Z752⟩,Z1468,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z2883⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3272,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z999,Z3975,Z999,Z999⟩,Z1619,Z2390⟩,⟨⟨Z477,Z3472,Z477,Z477⟩,⟨(R u71 Z1153 71),Z4067,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1798,(R Z2642 u123 123)⟩,⟨⟨(R Z631 u69 69),Z3719,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1374 u123 123),(R Z4157 u127 127),(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u70 Z1951 70),(R u114 Z2780 114)⟩,⟨⟨(R u65 Z821 65),Z3897,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1496,(R (R Z2220 u105 105) u123 123),Z2911⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3308,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1039,Z3995,Z1039,Z1039⟩,(R u1 Z1644 1),Z2439⟩,⟨⟨Z513,Z3524,Z513,Z513⟩,⟨Z1194,Z4086,Z1194,Z1194⟩,Z1837,(R u114 Z2675 114)⟩,⟨⟨(R u70 Z674 70),Z3764,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1406,(R u71 Z1993 71),Z2803⟩,⟨⟨(R u114 Z884 114),Z3916,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1522,Z2257,(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3187,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z937,Z3941,Z937,Z937⟩,Z1552,Z2318⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3376,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1089 70),Z4018,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u114 (R u106 Z1733 106) 114),(R u114 Z2571 114)⟩,⟨⟨Z563,Z3616,Z563,Z563⟩,⟨(R u90 Z1301 90),Z4110,(R u90 Z1301 90),(R u90 Z1301 90)⟩,Z1886,Z2710⟩,⟨⟨(R u71 Z723 71),Z3831,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1450 u25 25) u61 61),Z2049,Z2844⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3234 u59 59) u61 61),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,Z3961,Z973,Z973⟩,Z1593,Z2363⟩,⟨⟨Z448,Z3432,Z448,Z448⟩,⟨(R u7 Z1124 7),Z4038,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1775,Z2613⟩,⟨⟨Z609,Z3656,Z609,Z609⟩,⟨(R (R Z1346 u25 25) u59 59),Z4138,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u6 Z1923 6),Z2751⟩,⟨⟨Z761,Z3874,Z761,Z761⟩,Z1475,Z2188,Z2890⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3276,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1003,Z3979,Z1003,Z1003⟩,Z1624,Z2396⟩,⟨⟨Z484,Z3488,Z484,Z484⟩,⟨Z1163,Z4072,Z1163,Z1163⟩,Z1806,Z2647⟩,⟨⟨(R u6 Z638 6),Z3733,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1382,(R Z4161 u127 127),Z1382,Z1382⟩,(R u7 Z1965 7),(R u114 Z2784 114)⟩,⟨⟨(R u65 Z834 65),Z3902,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u90 Z1508 90),Z2229,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R (R Z3315 u112 112) u127 127),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1051 u69 69),(R Z3999 u112 112),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1670 65),Z2457⟩,⟨⟨Z522,Z3545,Z522,Z522⟩,⟨Z1204,Z4090,Z1204,Z1204⟩,Z1848,Z2680⟩,⟨⟨Z682,Z3789,Z682,Z682⟩,Z1410,(R u71 Z2000 71),Z2810⟩,⟨⟨Z899,Z3922,Z899,Z899⟩,Z1531,(R u106 Z2264 106),(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3194,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z947,Z3945,Z947,Z947⟩,Z1562,(R Z2325 u105 105)⟩,⟨⟨(R u1 Z379 1),Z3384,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1097 70),Z4023,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1748,(R u114 Z2579 114)⟩,⟨⟨Z575,Z3620,Z575,Z575⟩,⟨(R u90 Z1309 90),(R Z4124 u112 112),(R u90 Z1309 90),(R u90 Z1309 90)⟩,Z1895,(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u71 Z730 71),Z3849,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1456,(R Z2063 u112 112),(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3264,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z977,Z3967,Z977,Z977⟩,Z1609,(R Z2379 u112 112)⟩,⟨⟨(R u106 Z454 106),Z3439,(R u106 Z454 106),(R u106 Z454 106)⟩,⟨Z1132,Z4043,Z1132,Z1132⟩,Z1783,(R Z2619 u59 59)⟩,⟨⟨Z616,Z3663,Z616,Z616⟩,⟨Z1354,(R Z4143 u112 112),Z1354,Z1354⟩,(R u70 Z1938 70),Z2756⟩,⟨⟨(R Z789 u112 112),Z3881,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1479,(R Z2195 u59 59),Z2900⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3280,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1011,Z3985,Z1011,Z1011⟩,Z1630,Z2419⟩,⟨⟨Z495,Z3505,Z495,Z495⟩,⟨Z1174,(R Z4076 u127 127),Z1174,Z1174⟩,Z1824,Z2655⟩,⟨⟨(R u6 Z648 6),Z3741,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1392,Z4165,Z1392,Z1392⟩,(R u7 Z1973 7),Z2788⟩,⟨⟨Z846,Z3906,Z846,Z846⟩,(R u90 Z1512 90),Z2233,(R u58 Z3063 58)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3320,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1057,Z4005,Z1057,Z1057⟩,(R u65 Z1682 65),Z2461⟩,⟨⟨Z527,Z3575,Z527,Z527⟩,⟨Z1213,Z4096,Z1213,Z1213⟩,Z1852,(R u114 Z2684 114)⟩,⟨⟨(R u7 Z694 7),Z3803,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u90 Z1414 90),Z2005,Z2817⟩,⟨⟨Z905,Z3928,Z905,Z905⟩,Z1537,Z2276,(R u121 Z3148 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u58 Z3171 58),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z924,Z3933,Z924,Z924⟩,Z1543,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3335,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1069 6),Z4010,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u106 Z1721 106),(R u121 Z2525 121)⟩,⟨⟨Z548,Z3593,Z548,Z548⟩,⟨(R u121 Z1255 121),(R Z4101 u127 127),(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R Z1874 u5 5),(R u114 Z2689 114)⟩,⟨⟨(R u7 Z704 7),Z3823,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1419,Z2022,Z2824⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3205 u122 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z956,Z3952,Z956,Z956⟩,Z1572,Z2332⟩,⟨⟨(R u65 Z405 65),Z3405,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1105,Z4029,Z1105,Z1105⟩,Z1758,(R (R u114 Z2589 114) u122 122)⟩,⟨⟨Z580,Z3641,Z580,Z580⟩,⟨(R (R u90 Z1320 90) u122 122),Z4130,(R (R u90 Z1320 90) u122 122),(R (R u90 Z1320 90) u122 122)⟩,Z1905,Z2736⟩,⟨⟨Z746,Z3861,Z746,Z746⟩,Z1462,(R (R u106 (R Z2164 u105 105) 106) u122 122),Z2880⟩⟩,⟨⟨⟨Z189,Z3269,Z189,Z189⟩,⟨Z993,Z3972,Z993,Z993⟩,Z1614,Z2386⟩,⟨⟨(R u106 (R u90 Z466 90) 106),Z3463,(R u106 (R u90 Z466 90) 106),(R u106 (R u90 Z466 90) 106)⟩,⟨(R u71 Z1148 71),Z4063,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1795,Z2630⟩,⟨⟨(R Z627 u69 69),Z3696,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1371 u123 123),Z4154,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u70 Z1947 70),(R Z2776 u50 50)⟩,⟨⟨(R u1 Z798 1),Z3886,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1485,Z2214,Z2908⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3301,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z1027 u5 5),Z3990,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1638,(R (R Z2432 u112 112) u127 127)⟩,⟨⟨Z507,Z3514,Z507,Z507⟩,⟨Z1186,(R Z4082 u112 112),Z1186,Z1186⟩,Z1831,Z2666⟩,⟨⟨(R u70 Z668 70),Z3761,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u90 Z1403 90),Z1979,Z2794⟩,⟨⟨(R u114 Z878 114),Z3913,(R u114 Z878 114),(R u114 Z878 114)⟩,(R u90 Z1518 90),(R u106 Z2251 106),Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3178,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z931,(R Z3937 u127 127),Z931,Z931⟩,Z1547,Z2306⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3372,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1077 6),(R Z4014 u127 127),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u114 (R u106 Z1727 106) 114),(R u121 Z2532 121)⟩,⟨⟨Z552,Z3613,Z552,Z552⟩,⟨(R u121 Z1261 121),Z4107,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1881,Z2698⟩,⟨⟨(R u71 Z717 71),Z3828,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,Z2033,Z2836⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3210 u122 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z960,Z3956,Z960,Z960⟩,(R Z1585 u127 127),(R u106 Z2360 106)⟩,⟨⟨Z421,Z3417,Z421,Z421⟩,⟨(R u7 Z1118 7),Z4034,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1772,Z2594⟩,⟨⟨Z599,Z3652,Z599,Z599⟩,⟨Z1339,Z4135,Z1339,Z1339⟩,(R u6 Z1918 6),Z2748⟩,⟨⟨Z755,Z3866,Z755,Z755⟩,Z1469,(R (R u106 Z2169 106) u122 122),Z2884⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3273,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1000,Z3976,Z1000,Z1000⟩,Z1620,Z2392⟩,⟨⟨Z478,Z3477,Z478,Z478⟩,⟨(R u71 Z1155 71),Z4068,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1799,(R Z2644 u123 123)⟩,⟨⟨(R Z632 u69 69),Z3721,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1375,Z4158,Z1375,Z1375⟩,Z1952,Z2781⟩,⟨⟨(R u65 Z824 65),Z3899,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1497,(R (R Z2222 u105 105) u123 123),(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3311 u112 112) u127 127),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1043,Z3996,Z1043,Z1043⟩,(R u1 Z1647 1),Z2444⟩,⟨⟨Z516,Z3525,Z516,Z516⟩,⟨Z1198,Z4087,Z1198,Z1198⟩,Z1842,(R u114 Z2676 114)⟩,⟨⟨(R u70 Z676 70),Z3784,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1407,(R u71 Z1994 71),Z2806⟩,⟨⟨(R u114 (R u90 Z886 90) 114),Z3919,(R u114 (R u90 Z886 90) 114),(R u114 (R u90 Z886 90) 114)⟩,Z1523,Z2258,(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3188,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z939,Z3942,Z939,Z939⟩,Z1553,Z2322⟩,⟨⟨Z368,Z3378,Z368,Z368⟩,⟨(R u70 Z1091 70),Z4019,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u114 (R u106 Z1736 106) 114),(R u114 Z2573 114)⟩,⟨⟨Z564,Z3617,Z564,Z564⟩,⟨(R u90 Z1303 90),Z4111,(R u90 Z1303 90),(R u90 Z1303 90)⟩,Z1889,Z2716⟩,⟨⟨(R u71 Z726 71),Z3832,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1451 u25 25) u61 61),(R Z2059 u112 112),Z2845⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3235 u61 61),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z974,Z3962,Z974,Z974⟩,Z1595,Z2365⟩,⟨⟨(R u90 Z450 90),Z3434,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u7 Z1127 7),Z4039,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1777,(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z610,Z3658,Z610,Z610⟩,⟨(R Z1347 u59 59),(R Z4139 u127 127),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1924 6),Z2752⟩,⟨⟨Z771,Z3875,Z771,Z771⟩,Z1476,(R (R Z2191 u41 41) u59 59),Z2892⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3277,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1004,Z3980,Z1004,Z1004⟩,Z1626,Z2398⟩,⟨⟨Z487,Z3491,Z487,Z487⟩,⟨Z1168,Z4073,Z1168,Z1168⟩,Z1820,Z2652⟩,⟨⟨(R u6 Z641 6),Z3735,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1383,Z4162,Z1383,Z1383⟩,(R u7 Z1967 7),(R u114 Z2785 114)⟩,⟨⟨(R u65 Z835 65),Z3903,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1509,Z2230,(R u58 (R u57 Z2947 57) 58)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3317,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1053 u69 69),(R Z4000 u112 112),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1673 65),Z2458⟩,⟨⟨Z524,Z3550,Z524,Z524⟩,⟨Z1207,Z4092,Z1207,Z1207⟩,Z1849,Z2681⟩,⟨⟨Z686,Z3791,Z686,Z686⟩,Z1411,(R u71 Z2002 71),Z2811⟩,⟨⟨Z900,(R Z3923 u112 112),Z900,Z900⟩,Z1534,(R u106 Z2265 106),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3198,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z948,Z3946,Z948,Z948⟩,Z1563,(R Z2327 u105 105)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3385,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u70 Z1099 70),(R Z4024 u112 112),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1749,(R u114 Z2580 114)⟩,⟨⟨Z576,Z3625,Z576,Z576⟩,⟨(R u90 Z1312 90),Z4126,(R u90 Z1312 90),(R u90 Z1312 90)⟩,(R Z1900 u69 69),Z2728⟩,⟨⟨(R u71 Z732 71),Z3854,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1457,(R u106 Z2154 106),(R Z2858 u127 127)⟩⟩,⟨⟨⟨Z141,Z3265,Z141,Z141⟩,⟨Z981,Z3968,Z981,Z981⟩,Z1610,Z2382⟩,⟨⟨(R u106 (R u90 Z457 90) 106),Z3443,(R u106 (R u90 Z457 90) 106),(R u106 (R u90 Z457 90) 106)⟩,⟨(R u71 Z1139 71),Z4044,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1784,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨Z618,Z3665,Z618,Z618⟩,⟨Z1356,(R Z4144 u112 112),Z1356,Z1356⟩,(R u70 Z1940 70),Z2757⟩,⟨⟨(R Z790 u112 112),Z3882,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1480,(R (R Z2196 u41 41) u59 59),Z2902⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3281,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1013,Z3986,Z1013,Z1013⟩,Z1634,Z2421⟩,⟨⟨Z501,Z3508,Z501,Z501⟩,⟨Z1176,Z4077,Z1176,Z1176⟩,Z1825,Z2656⟩,⟨⟨(R u6 Z651 6),Z3756,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1393,(R Z4166 u127 127),Z1393,Z1393⟩,(R u7 Z1974 7),(R u114 Z2790 114)⟩,⟨⟨(R (R Z870 u26 26) u50 50),Z3909,(R (R Z870 u26 26) u50 50),(R (R Z870 u26 26) u50 50)⟩,(R u90 Z1513 90),Z2240,(R u58 Z3066 58)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3321,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1060 6),Z4006,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1687 u105 105),(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z532,Z3577,Z532,Z532⟩,⟨(R u121 (R u90 Z1246 90) 121),Z4097,(R u121 (R u90 Z1246 90) 121),(R u121 (R u90 Z1246 90) 121)⟩,Z1860,(R u114 Z2685 114)⟩,⟨⟨(R u7 Z695 7),Z3805,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u90 Z1415 90),Z2011,Z2819⟩,⟨⟨Z907,Z3929,Z907,Z907⟩,Z1538,Z2278,(R u121 Z3149 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R u58 Z3175 58),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z3934,Z926,Z926⟩,Z1544,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3337,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1071 6),Z4011,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u114 Z1722 114),(R u121 Z2528 121)⟩,⟨⟨Z549,Z3596,Z549,Z549⟩,⟨(R u121 Z1257 121),Z4103,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R Z1875 u5 5),Z2690⟩,⟨⟨(R u7 Z706 7),Z3824,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1420,Z2023,Z2830⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3206 u122 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z957,Z3953,Z957,Z957⟩,(R Z1582 u127 127),Z2333⟩,⟨⟨(R u65 Z408 65),Z3412,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1110,Z4030,Z1110,Z1110⟩,Z1760,(R (R u114 Z2591 114) u122 122)⟩,⟨⟨Z583,Z3642,Z583,Z583⟩,⟨(R (R u90 Z1321 90) u122 122),(R Z4131 u127 127),(R (R u90 Z1321 90) u122 122),(R (R u90 Z1321 90) u122 122)⟩,(R u6 Z1909 6),Z2742⟩,⟨⟨Z749,Z3862,Z749,Z749⟩,Z1465,(R (R u106 (R Z2166 u105 105) 106) u122 122),Z2881⟩⟩,⟨⟨⟨Z190,Z3270,Z190,Z190⟩,⟨Z995,Z3973,Z995,Z995⟩,Z1617,Z2388⟩,⟨⟨Z474,Z3467,Z474,Z474⟩,⟨(R u71 Z1150 71),Z4064,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1796,Z2639⟩,⟨⟨(R Z628 u69 69),Z3716,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1372 u123 123),Z4155,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u70 Z1949 70),(R Z2778 u50 50)⟩,⟨⟨(R u1 Z804 1),Z3895,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1490,(R (R Z2217 u105 105) u123 123),Z2909⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3303,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1035,Z3991,Z1035,Z1035⟩,Z1639,(R (R Z2433 u112 112) u127 127)⟩,⟨⟨Z510,Z3515,Z510,Z510⟩,⟨Z1187,Z4084,Z1187,Z1187⟩,Z1833,Z2667⟩,⟨⟨(R u70 Z670 70),Z3762,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u90 Z1404 90),(R u71 Z1988 71),(R u114 Z2796 114)⟩,⟨⟨(R u114 (R u90 Z880 90) 114),Z3914,(R u114 (R u90 Z880 90) 114),(R u114 (R u90 Z880 90) 114)⟩,(R u90 Z1519 90),(R u106 Z2252 106),Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3182 u61 61),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z933,(R Z3938 u127 127),Z933,Z933⟩,Z1549,Z2312⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3373,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1079,Z4015,Z1079,Z1079⟩,(R u106 Z1730 106),(R u114 Z2568 114)⟩,⟨⟨Z553,Z3614,Z553,Z553⟩,⟨(R u90 Z1297 90),Z4108,(R u90 Z1297 90),(R u90 Z1297 90)⟩,Z1883,Z2700⟩,⟨⟨(R u71 Z720 71),Z3829,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1431,Z2034,Z2838⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3232 u59 59) u61 61),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z961,Z3959,Z961,Z961⟩,(R Z1586 u127 127),(R u106 Z2361 106)⟩,⟨⟨Z422,Z3424,Z422,Z422⟩,⟨(R u7 Z1120 7),Z4035,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1773,Z2600⟩,⟨⟨(R Z602 u5 5),Z3653,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1344 u25 25) u59 59),Z4136,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u6 Z1920 6),Z2749⟩,⟨⟨Z758,Z3868,Z758,Z758⟩,Z1470,Z2170,Z2885⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3274,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z1001,(R Z3977 u127 127),Z1001,Z1001⟩,Z1622,Z2393⟩,⟨⟨Z480,Z3479,Z480,Z480⟩,⟨(R u71 Z1156 71),(R Z4069 u112 112),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1804,(R Z2645 u123 123)⟩,⟨⟨Z633,Z3722,Z633,Z633⟩,⟨Z1380,Z4159,Z1380,Z1380⟩,Z1958,Z2782⟩,⟨⟨(R u65 Z826 65),Z3900,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1502 u26 26),Z2223,(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z3313 u112 112) u127 127),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1045,Z3997,Z1045,Z1045⟩,(R u1 Z1653 1),Z2446⟩,⟨⟨Z519,Z3530,Z519,Z519⟩,⟨Z1200,Z4088,Z1200,Z1200⟩,Z1846,(R u114 Z2677 114)⟩,⟨⟨(R u70 Z677 70),Z3786,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1408,(R u71 Z1997 71),Z2807⟩,⟨⟨(R u114 (R u90 Z889 90) 114),Z3920,(R u114 (R u90 Z889 90) 114),(R u114 (R u90 Z889 90) 114)⟩,(R u90 Z1525 90),Z2259,(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3192,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z942,Z3943,Z942,Z942⟩,Z1555,(R Z2323 u105 105)⟩,⟨⟨(R u1 Z370 1),Z3380,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1093 70),Z4020,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1746,(R u114 Z2574 114)⟩,⟨⟨Z567,Z3618,Z567,Z567⟩,⟨(R u90 Z1306 90),(R Z4112 u127 127),(R u90 Z1306 90),(R u90 Z1306 90)⟩,Z1890,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u71 Z727 71),Z3847,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1453 u25 25) u61 61),(R Z2061 u112 112),Z2855⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3236 u59 59),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z975,(R Z3963 u112 112),Z975,Z975⟩,Z1601,(R u106 Z2372 106)⟩,⟨⟨(R u106 Z451 106),Z3436,(R u106 Z451 106),(R u106 Z451 106)⟩,⟨(R u7 Z1129 7),(R Z4040 u112 112),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1778,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z612,Z3660,Z612,Z612⟩,⟨(R (R Z1348 u25 25) u59 59),(R Z4141 u112 112),(R (R Z1348 u25 25) u59 59),(R (R Z1348 u25 25) u59 59)⟩,(R u6 Z1925 6),Z2753⟩,⟨⟨Z777,Z3876,Z777,Z777⟩,Z1477,(R (R Z2193 u41 41) u59 59),Z2896⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3278,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1008,Z3981,Z1008,Z1008⟩,Z1628,Z2399⟩,⟨⟨Z490,Z3498,Z490,Z490⟩,⟨Z1170,Z4074,Z1170,Z1170⟩,Z1821,Z2653⟩,⟨⟨(R u6 Z642 6),Z3737,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1384,Z4163,Z1384,Z1384⟩,(R u7 Z1968 7),(R u114 Z2786 114)⟩,⟨⟨Z840,Z3904,Z840,Z840⟩,Z1510,Z2231,(R u58 (R (R (R Z2972 u26 26) u42 42) u50 50) 58)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3318,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1054 u69 69),Z4003,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1676 65),Z2459⟩,⟨⟨Z525,Z3572,Z525,Z525⟩,⟨Z1210,Z4093,Z1210,Z1210⟩,Z1850,Z2682⟩,⟨⟨(R u7 Z688 7),Z3792,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u90 Z1412 90),(R u71 Z2003 71),Z2814⟩,⟨⟨Z902,(R Z3924 u112 112),Z902,Z902⟩,Z1535,Z2269,(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3199,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z949,Z3949,Z949,Z949⟩,Z1565,(R Z2328 u105 105)⟩,⟨⟨(R u65 Z396 65),Z3386,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1100 70),Z4026,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1751,(R u114 Z2583 114)⟩,⟨⟨Z577,Z3632,Z577,Z577⟩,⟨(R (R u90 Z1317 90) u122 122),Z4127,(R (R u90 Z1317 90) u122 122),(R (R u90 Z1317 90) u122 122)⟩,(R Z1901 u69 69),Z2733⟩,⟨⟨Z735,Z3858,Z735,Z735⟩,Z1458,(R u106 Z2156 106),Z2859⟩⟩,⟨⟨⟨Z161,Z3266,Z161,Z161⟩,⟨Z986,Z3969,Z986,Z986⟩,Z1611,Z2383⟩,⟨⟨(R u90 Z459 90),Z3445,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u71 Z1142 71),Z4045,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1786,Z2623⟩,⟨⟨Z619,Z3670,Z619,Z619⟩,⟨Z1360,(R Z4145 u112 112),Z1360,Z1360⟩,(R u70 Z1941 70),Z2761⟩,⟨⟨(R Z791 u112 112),Z3883,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1481,Z2201,Z2903⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3282,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1019,Z3987,Z1019,Z1019⟩,Z1635,(R (R Z2429 u112 112) u127 127)⟩,⟨⟨Z503,Z3509,Z503,Z503⟩,⟨Z1178,Z4078,Z1178,Z1178⟩,Z1827,Z2657⟩,⟨⟨(R u70 Z661 70),Z3758,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1394,(R Z4167 u127 127),Z1394,Z1394⟩,(R u7 Z1976 7),(R u114 Z2791 114)⟩,⟨⟨(R u90 Z873 90),Z3910,(R u90 Z873 90),(R u90 Z873 90)⟩,(R u90 Z1514 90),Z2241,(R u58 Z3067 58)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3327,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1063 6),Z4007,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1693,(R u121 (R u114 Z2519 114) 121)⟩,⟨⟨Z533,Z3578,Z533,Z533⟩,⟨(R u121 (R u90 Z1249 90) 121),Z4098,(R u121 (R u90 Z1249 90) 121),(R u121 (R u90 Z1249 90) 121)⟩,Z1863,(R u114 Z2686 114)⟩,⟨⟨(R u7 Z697 7),Z3806,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u90 Z1416 90),Z2016,Z2820⟩,⟨⟨Z913,Z3930,Z913,Z913⟩,Z1539,Z2285,(R u121 Z3150 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473862 ok2473862)
