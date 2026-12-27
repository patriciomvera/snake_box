import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 17114734831) (lf 286739) (lf 286739)) (node (lf 6778331173) (lf 16644087928) (lf 6778331173) (lf 6778331173)) (lf 69823216672799) (lf 6510288969)) (node (node (lf 1302673) (lf 1040475) (lf 1302673) (lf 1302673)) (node (lf 8560118005452542083208) (lf 16912449553) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 111063963566275) (lf 53332690034767)) (node (node (lf 7896026205551422750854) (lf 3219847) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 91882494582086001678942224) (lf 119860189937736) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 114912455614601) (lf 8302034753247350751392)) (node (node (lf 14832607389) (lf 3260743) (lf 14832607389) (lf 14832607389)) (lf 136901614182553) (lf 16040714443) (lf 136904835915945))) (node (node (node (lf 172037) (lf 1974385) (lf 172037) (lf 172037)) (node (lf 56628003282983) (lf 12885426183) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866543) (lf 136904298930377)) (node (node (lf 1319057) (lf 16980484285) (lf 1319057) (lf 1319057)) (node (lf 837765199746654370) (lf 138548666662936) (lf 837765199746654370) (lf 837765199746654370)) (lf 918844288368394372) (lf 105785658223678075989245982)) (node (node (lf 119309428007061) (lf 3162383) (lf 119309428007061) (lf 119309428007061)) (node (lf 4026990628) (lf 123159932829786) (lf 4026990628) (lf 4026990628)) (lf 1486230763086635074) (lf 15906676901)) (node (node (lf 14966595743) (lf 3178861) (lf 14966595743) (lf 14966595743)) (lf 104466222637226) (lf 123709085573321) (lf 9150666052578913616040))) (node (node (node (lf 1122313) (lf 132507191877809) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 16643981319) (lf 127005875298467) (lf 127005875298467)) (lf 292768064398032928) (lf 122610245001371)) (node (node (lf 172051) (lf 1153061708313116862) (lf 172051) (lf 172051)) (node (lf 15906250925) (lf 109963377180726) (lf 15906250925) (lf 15906250925)) (lf 98531217785703672605851654) (lf 140202699579551)) (node (node (lf 10404369013426501156891) (lf 3211553) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 101167352037526) (lf 138553766936676) (lf 101167352037526) (lf 101167352037526)) (lf 6241787981) (lf 1071984270166769830)) (node (node (lf 87045020344130017658339344) (lf 3342715) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723839311917) (lf 6174736404) (lf 68726792429645))) (node (node (node (lf 1417361) (lf 2040037) (lf 1417361) (lf 1417361)) (node (lf 3837174995301750308872) (lf 13422362641) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 141300197728417) (lf 68725987057693)) (node (node (lf 47832446984211) (lf 141304224686305) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040468655) (lf 126456320278586) (lf 16040468655) (lf 16040468655)) (lf 8486466157489704943750) (lf 436900846807679008)) (node (node (lf 6241361947) (lf 3260721) (lf 6241361947) (lf 6241361947)) (lf 3825541145) (lf 8707854109071898132676) (lf 62129454227529)) (node (node (lf 1335331) (lf 12885991488) (lf 1335331) (lf 1335331)) (lf 1135011022429847708) (lf 999917878962077846) (lf 132507057823917)))) (node (node (node (node (lf 1204357) (lf 132507192058063) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 17046741118) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405495) (lf 5973286937)) (node (node (lf 1433735) (lf 2072701) (lf 1433735) (lf 1433735)) (node (lf 25841543503907) (lf 92369177608216) (lf 25841543503907) (lf 25841543503907)) (lf 5167947843) (lf 69825498701911)) (node (node (lf 31337759301653) (lf 3326211) (lf 31337759301653) (lf 31337759301653)) (node (lf 132503030849705) (lf 131954818023496) (lf 132503030849705) (lf 132503030849705)) (lf 128107132035269) (lf 9445746396616225063072)) (node (node (lf 2214846487) (lf 3293515) (lf 2214846487) (lf 2214846487)) (lf 1116994424628641944) (lf 8781650092566125297862) (lf 132506789388457))) (node (node (node (lf 1220741) (lf 62129722499121) (lf 1220741) (lf 1220741)) (node (lf 56628540137507) (lf 14362001415) (lf 56628540137507) (lf 56628540137507)) (lf 7084410014100092207262) (lf 1117015867454570696)) (node (node (lf 1543675923) (lf 8523735135) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 105564391079976) (lf 3288703013) (lf 3288703013)) (lf 1026932878649892996) (lf 123710025195679)) (node (node (lf 7969714099905612644488) (lf 3293455) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 32989107224596) (lf 136354072559706) (lf 32989107224596) (lf 32989107224596)) (lf 120410282221763) (lf 61029808136231)) (node (node (lf 12819095703) (lf 3162479) (lf 12819095703) (lf 12819095703)) (lf 104466155389082) (lf 132505178579145) (lf 16040681643))) (node (node (node (lf 79791760605864921497911300) (lf 132507057660081) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322024707362447494) (lf 17046683655) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691421857) (lf 120960977551514)) (node (node (lf 237589) (lf 141304359002353) (lf 237589) (lf 237589)) (node (lf 8707709976289488486564) (lf 125356540198966) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127007083520195) (lf 9371954918371161129118)) (node (node (lf 102814874558611) (lf 3195173) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362543159) (lf 138553901154406) (lf 4362543159) (lf 4362543159)) (lf 7315628109) (lf 1908841)) (node (node (lf 123705863954589) (lf 1187845) (lf 123705863954589) (lf 123705863954589)) (lf 95509714830349899919622172) (lf 52232641372183) (lf 13429788191944442740780))) (node (node (node (lf 1679493) (lf 17249018089) (lf 1679493) (lf 1679493)) (node (lf 97318121824393) (lf 14630469649) (lf 97318121824393) (lf 97318121824393)) (lf 9445602264933595545776) (lf 123709890977997)) (node (node (lf 87421443301523) (lf 141303956250817) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226791) (lf 139650460008506) (lf 12819226791) (lf 12819226791)) (lf 44535120437257) (lf 141302345490649)) (node (node (lf 4093878293) (lf 3211583) (lf 4093878293) (lf 4093878293)) (lf 66524816023593) (lf 7449747535) (lf 57731139051561)) (node (node (lf 11208532131) (lf 14362386518) (lf 11208532131) (lf 11208532131)) (lf 35738356244527) (lf 122060220711062) (lf 1957999)))) (node (node (node (node (lf 1335431) (lf 17114718439) (lf 1335431) (lf 1335431)) (node (lf 1026913085091496068) (lf 10200743943) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 106115691372719) (lf 66526963769369)) (node (node (lf 1695919) (lf 68726792364093) (lf 1695919) (lf 1695919)) (node (lf 11745468587) (lf 109961363914776) (lf 11745468587) (lf 11745468587)) (lf 55530505183301) (lf 52232909938767)) (node (node (lf 3246879176145877778452) (lf 3227913) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 132504104607917) (lf 119861129461846) (lf 132504104607917) (lf 132504104607917)) (lf 7969930299079227113608) (lf 59380608049220)) (node (node (lf 6375596059) (lf 3342673) (lf 6375596059) (lf 6375596059)) (lf 4094124075) (lf 62128917192783) (lf 136905372803241))) (node (node (node (lf 73735) (lf 508967238280806448) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 15033171975) (lf 96218610196643) (lf 96218610196643)) (lf 1581121) (lf 1794139)) (node (node (lf 10134659219) (lf 69826371108926) (lf 10134659219) (lf 10134659219)) (node (lf 7315234853) (lf 125355600674856) (lf 7315234853) (lf 7315234853)) (lf 47834058006599) (lf 140202833862863)) (node (node (lf 7969822190145161560200) (lf 3227927) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 34088619008022) (lf 126458870415456) (lf 34088619008022) (lf 34088619008022)) (lf 13893198019) (lf 495453140528185382)) (node (node (lf 1318945) (lf 3342703) (lf 1318945) (lf 1318945)) (lf 35738222026781) (lf 8855378520966094717072) (lf 15839346858))) (node (node (node (lf 7379454313395251101828) (lf 141303419117745) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786663433) (lf 11274616849) (lf 26940786663433) (lf 26940786663433)) (lf 141300197744825) (lf 68725987057755)) (node (node (lf 1237015) (lf 141304358969569) (lf 1237015) (lf 1237015)) (node (lf 4228259887) (lf 138550679928886) (lf 4228259887) (lf 4228259887)) (lf 118211393151171) (lf 53332690051153)) (node (node (lf 120407194820755) (lf 3227943) (lf 120407194820755) (lf 120407194820755)) (node (lf 35737953558569) (lf 139654083887216) (lf 35737953558569) (lf 35737953558569)) (lf 14832738507) (lf 57731273498665)) (node (node (lf 106113677893785) (lf 10201636888) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021037) (lf 48384350666774) (lf 16175177901))) (node (node (node (lf 918828892453732484) (lf 16712016057) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716168319113) (lf 15301640209) (lf 101716168319113) (lf 101716168319113)) (lf 9445602263833815416992) (lf 139103053766813)) (node (node (lf 118208171548823) (lf 9482770506747171700928) (lf 118208171548823) (lf 118208171548823)) (node (lf 1450033) (lf 123158187999296) (lf 1450033) (lf 1450033)) (lf 3837319128084159971336) (lf 141302345474265)) (node (node (lf 10537361557) (lf 3350935) (lf 10537361557) (lf 10537361557)) (lf 106115288719513) (lf 7449731143) (lf 132506789404901)) (node (node (lf 1351717) (lf 15033475168) (lf 1351717) (lf 1351717)) (lf 35738356211743) (lf 8120901719) (lf 69826572574799)))) (node (node (node (node (lf 1597603) (lf 17114718383) (lf 1597603) (lf 1597603)) (node (lf 25841275035683) (lf 12214255623) (lf 25841275035683) (lf 25841275035683)) (lf 140200686117023) (lf 123709622509721)) (node (node (lf 270353) (lf 17249050813) (lf 270353) (lf 270353)) (node (lf 102816082649251) (lf 125354526933016) (lf 102816082649251) (lf 102816082649251)) (lf 112713432342723) (lf 69825364418591)) (node (node (lf 119307280507029) (lf 3244301) (lf 119307280507029) (lf 119307280507029)) (node (lf 8855301943827497320592) (lf 131955757547606) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8560262142083443753096) (lf 15906709733)) (node (node (lf 3468267126628559306774) (lf 3162463) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 105016045559979) (lf 101553310987325458780586000) (lf 9150666052579048063144))) (node (node (node (lf 1122439) (lf 132507192107185) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 15435874311) (lf 127005338443943) (lf 127005338443943)) (lf 35738221944865) (lf 423388948615217178)) (node (node (lf 1220629) (lf 140203773386943) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 138549740404776) (lf 12684992683) (lf 12684992683)) (lf 56630151012419) (lf 122610245099679)) (node (node (lf 32437673615379) (lf 3195163) (lf 32437673615379) (lf 32437673615379)) (node (lf 101717107859607) (lf 139653010145376) (lf 101717107859607) (lf 101717107859607)) (lf 1679437) (lf 128108608413863)) (node (node (lf 35736342732825) (lf 3195259) (lf 35736342732825) (lf 35736342732825)) (lf 8389107771) (lf 6241853509) (lf 62129722662989))) (node (node (node (lf 630789) (lf 9445818464107209818288) (lf 630789) (lf 630789)) (node (lf 3837174995301750325284) (lf 12482723857) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115557171377) (lf 6510321741)) (node (node (lf 47830836387863) (lf 141304358772929) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449600047) (lf 117660227125306) (lf 7449600047) (lf 7449600047)) (lf 7896134315035445444742) (lf 436900847076180048)) (node (node (lf 981871590655615122) (lf 3244331) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136281) (lf 15906513101) (lf 66527500755017)) (node (node (lf 7084274890716363292816) (lf 12214902838) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 864795044787617948) (lf 122610110881943) (lf 16980484301))) (node (node (node (lf 385055) (lf 1153058409375531192) (lf 385055) (lf 385055)) (node (lf 128104984289417) (lf 16107044881) (lf 128104984289417) (lf 128104984289417)) (lf 40686628405315) (lf 1135028616763637916)) (node (node (lf 118209782145171) (lf 9482761497348356702400) (lf 118209782145171) (lf 118209782145171)) (node (lf 62125695672361) (lf 136352327729216) (lf 62125695672361) (lf 62125695672361)) (lf 128106595147973) (lf 141302345441489)) (node (node (lf 12684894365) (lf 3342661) (lf 12684894365) (lf 12684894365)) (lf 136901614297241) (lf 14966989007) (lf 136905372803303)) (node (node (lf 55528357404707) (lf 15436128358) (lf 55528357404707) (lf 55528357404707)) (lf 34638576148527) (lf 53332287348761) (lf 13503521126143398363182))))) (node (node (node (node (node (lf 548883) (lf 16175194319) (lf 548883) (lf 548883)) (node (lf 6778363941) (lf 16912449541) (lf 6778363941) (lf 6778363941)) (lf 96111964126363120197550110) (lf 8120967257)) (node (node (lf 1433745) (lf 1040443) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123400) (lf 16912621692) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1613893) (lf 69825498701915)) (node (node (lf 1253401) (lf 3227907) (lf 1253401) (lf 1253401)) (node (lf 97318524526761) (lf 123158724870216) (lf 97318524526761) (lf 97318524526761)) (lf 128107668906183) (lf 9445746397716005191840)) (node (node (lf 8117414157133615939732) (lf 3342663) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 864792845495894168) (lf 14966972615) (lf 128108608430249))) (node (node (node (lf 303109) (lf 62129856946257) (lf 303109) (lf 303109)) (node (lf 56628540153895) (lf 12886007872) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866527) (lf 123709622395033)) (node (node (lf 1450129) (lf 16980353213) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 139648178307096) (lf 1417261) (lf 1417261)) (lf 8412634141899923931268) (lf 123710025195735)) (node (node (lf 101715631349897) (lf 3211535) (lf 101715631349897) (lf 101715631349897)) (node (lf 4026990612) (lf 125358956118106) (lf 4026990612) (lf 4026990612)) (lf 1486237360290627659) (lf 15369543845)) (node (node (lf 10671579287) (lf 3195245) (lf 10671579287) (lf 10671579287)) (lf 104466222637210) (lf 132505178595529) (lf 16040960203))) (node (node (node (lf 40134926082057) (lf 141303419347177) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875364007) (lf 16644104312) (lf 127005875364007) (lf 127005875364007)) (lf 292766964886405152) (lf 122060556427466)) (node (node (lf 1946361877) (lf 1153061708313116862) (lf 1946361877) (lf 1946361877)) (node (lf 12684992677) (lf 117659958689846) (lf 12684992677) (lf 12684992677)) (lf 98531217821735768159698950) (lf 9371954918371161194702)) (node (node (lf 87421711769747) (lf 3244321) (lf 87421711769747) (lf 87421711769747)) (node (lf 855785096552431766) (lf 139653278580836) (lf 855785096552431766) (lf 855785096552431766)) (lf 7315529805) (lf 127558852591782)) (node (node (lf 87046200935750735069642768) (lf 1105925) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723839311901) (lf 5906137108) (lf 68726792429613))) (node (node (node (lf 1679505) (lf 2072805) (lf 1679505) (lf 1679505)) (node (lf 101716168335525) (lf 13422960712) (lf 101716168335525) (lf 101716168335525)) (lf 141300197695649) (lf 8389369933)) (node (node (lf 47832447049751) (lf 141304224686273) (lf 47832447049751) (lf 47832447049751)) (node (lf 11745452199) (lf 131953878499386) (lf 11745452199) (lf 11745452199)) (lf 1646665) (lf 436899747296051232)) (node (node (lf 2214830101) (lf 3309873) (lf 2214830101) (lf 2214830101)) (lf 8120639529) (lf 1695823) (lf 62129454227497)) (node (node (lf 2617548835) (lf 13422362629) (lf 2617548835) (lf 2617548835)) (lf 1135012671898615964) (lf 122060287959190) (lf 139104396091597)))) (node (node (node (node (lf 1335429) (lf 132507192058031) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 1187847) (lf 125905692565667) (lf 125905692565667)) (lf 106115691405487) (lf 8120901657)) (node (node (lf 1695879) (lf 8389501021) (lf 1695879) (lf 1695879)) (node (lf 1342097980676988962) (lf 100065759117336) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 55530505150531) (lf 53332690001951)) (node (node (lf 18143619768329) (lf 3350935) (lf 18143619768329) (lf 18143619768329)) (node (lf 132504104607919) (lf 136352864600136) (lf 132504104607919) (lf 132504104607919)) (lf 128107668906181) (lf 1876069)) (node (node (lf 4228128799) (lf 3342667) (lf 4228128799) (lf 4228128799)) (lf 1116998273120665752) (lf 1712209) (lf 136904835899593))) (node (node (node (lf 1351813) (lf 508967238281003088) (lf 1351813) (lf 1351813)) (node (lf 56628540203047) (lf 14362402902) (lf 56628540203047) (lf 56628540203047)) (lf 9371810785588751483038) (lf 1117015867454570648)) (node (node (lf 1812111379) (lf 8523735103) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 117659019165736) (lf 4094042157) (lf 4094042157)) (lf 1630279) (lf 123710025162959)) (node (node (lf 7969822190145161576596) (lf 3326223) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1499191) (lf 138553095848026) (lf 1499191) (lf 1499191)) (lf 13758980291) (lf 60480119693382)) (node (node (lf 14966579351) (lf 3211631) (lf 14966579351) (lf 14966579351)) (lf 1548349) (lf 132506252353741) (lf 15973843146))) (node (node (node (lf 110512261243017) (lf 141303419314385) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322024707295297670) (lf 17046757502) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 141300197744829) (lf 122060489179290)) (node (node (lf 86321931657363) (lf 141304359002337) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433647) (lf 126456051843126) (lf 1433647) (lf 1433647)) (lf 118211393167559) (lf 9371954918370892693662)) (node (node (lf 120407060603027) (lf 3227941) (lf 120407060603027) (lf 120407060603027)) (node (lf 3825655849) (lf 139653412798566) (lf 3825655849) (lf 3825655849)) (lf 3984911095072614334532) (lf 62129454243941)) (node (node (lf 106113677910169) (lf 1089553) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187757) (lf 51682952798278) (lf 16175177957))) (node (node (node (lf 1417373) (lf 17249018073) (lf 1417373) (lf 1417373)) (node (lf 128104984289447) (lf 14630920282) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933595545760) (lf 139103322218715)) (node (node (lf 100615582834835) (lf 141303956119745) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040452263) (lf 109964048269376) (lf 16040452263) (lf 16040452263)) (lf 3837319128084159971396) (lf 141302345490641)) (node (node (lf 6241361941) (lf 3277119) (lf 6241361941) (lf 6241361941)) (lf 66524816023577) (lf 5302214727) (lf 66528037642313)) (node (node (lf 11476967587) (lf 14630469637) (lf 11476967587) (lf 11476967587)) (lf 35738356244511) (lf 1777753) (lf 69826572574823)))) (node (node (node (node (lf 1597575) (lf 16040911055) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 10201653272) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 106115691372703) (lf 66526426767385)) (node (node (lf 927837191354318982) (lf 68726725247036) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102815948431523) (lf 117657945423896) (lf 102815948431523) (lf 102815948431523)) (lf 6778593349) (lf 69825364451415)) (node (node (lf 3246879172297385738248) (lf 3260681) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 132504104607913) (lf 123159664394326) (lf 132504104607913) (lf 132504104607913)) (lf 8560226109437932765320) (lf 59380608049188)) (node (node (lf 4228112407) (lf 3195229) (lf 4228112407) (lf 4228112407)) (lf 4094124059) (lf 53331750395977) (lf 132506789159081))) (node (node (node (lf 188423) (lf 508967238012370992) (lf 188423) (lf 188423)) (node (lf 100616656707747) (lf 15033491552) (lf 100616656707747) (lf 100616656707747)) (lf 35738356260913) (lf 6376104027)) (node (node (lf 10403094675) (lf 141304358887647) (lf 10403094675) (lf 10403094675)) (node (lf 7315365933) (lf 126455112319016) (lf 7315365933) (lf 7315365933)) (lf 56630151028807) (lf 140202833862815)) (node (node (lf 1269787) (lf 3277079) (lf 1269787) (lf 1269787)) (node (lf 30790016876566) (lf 131956428636256) (lf 30790016876566) (lf 30790016876566)) (lf 14698537163) (lf 60480052314150)) (node (node (lf 35736342749209) (lf 3252619) (lf 35736342749209) (lf 35736342749209)) (lf 68723839311931) (lf 8855446076609906966672) (lf 15973564586))) (node (node (node (lf 237585) (lf 9445818464107210014928) (lf 237585) (lf 237585)) (node (lf 57727649128487) (lf 11275477032) (lf 57727649128487) (lf 57727649128487)) (lf 106115691323553) (lf 6241869901)) (node (node (lf 30238247673875) (lf 141304358969537) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449485359) (lf 139650191573046) (lf 7449485359) (lf 7449485359)) (lf 127007486173379) (lf 53332690051105)) (node (node (lf 120409073901723) (lf 3309863) (lf 120409073901723) (lf 120409073901723)) (node (lf 35737953558553) (lf 138555109113976) (lf 35737953558553) (lf 35737953558553)) (lf 15906480331) (lf 66528037642343)) (node (node (lf 123705863938201) (lf 11274616837) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021021) (lf 423386749323493398) (lf 16980484325))) (node (node (node (lf 253969) (lf 16711884985) (lf 253969) (lf 253969)) (node (lf 128105521160357) (lf 15302008932) (lf 128105521160357) (lf 128105521160357)) (lf 1597507) (lf 139103322218701)) (node (node (lf 118209782161559) (lf 9482770506747171569856) (lf 118209782161559) (lf 118209782161559)) (node (lf 62125695688745) (lf 125357211287616) (lf 62125695688745) (lf 62125695688745)) (lf 3837319128084159954952) (lf 141302345474257)) (node (node (lf 12684861595) (lf 3178821) (lf 12684861595) (lf 12684861595)) (lf 136902151184567) (lf 7449862223) (lf 136904835916005)) (node (node (lf 2751766563) (lf 15301640197) (lf 2751766563) (lf 2751766563)) (lf 69823350956087) (lf 5973401625) (lf 69826572574767)))) (node (node (node (node (lf 873787397950718084) (lf 140203773452495) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239321546787) (lf 12214919222) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309487) (lf 136903762043081)) (node (node (lf 401425) (lf 141304224653533) (lf 401425) (lf 401425)) (node (lf 11745452195) (lf 126454038577176) (lf 11745452195) (lf 11745452195)) (lf 125907571876035) (lf 105784551419033653416149022)) (node (node (lf 101715631349911) (lf 3260685) (lf 101715631349911) (lf 101715631349911)) (node (lf 8855301943827497287824) (lf 136353804124246) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1663051) (lf 130307766132933)) (node (node (lf 10805829787) (lf 3277151) (lf 10805829787) (lf 10805829787)) (lf 105016045559963) (lf 101553901283135817486237712) (lf 8855486620552901755048))) (node (node (node (lf 1237127) (lf 141303419363561) (lf 1237127) (lf 1237127)) (node (lf 127005875314855) (lf 15436144742) (lf 127005875314855) (lf 127005875314855)) (lf 292768064666533936) (lf 122610379350219)) (node (node (lf 1677893651) (lf 140754603065566) (lf 1677893651) (lf 1677893651)) (node (lf 15906218155) (lf 139649252048936) (lf 15906218155) (lf 15906218155)) (lf 56630687883331) (lf 140202699612367)) (node (node (lf 50029859659795) (lf 3244315) (lf 50029859659795) (lf 50029859659795)) (node (lf 105015642742935) (lf 126459138850916) (lf 105015642742935) (lf 105015642742935)) (lf 5436448843) (lf 131407143297191)) (node (node (lf 53328528777241) (lf 3219847) (lf 53328528777241) (lf 53328528777241)) (lf 4362575917) (lf 5973254165) (lf 62129722662957))) (node (node (node (lf 630829) (lf 9445818464106941382832) (lf 630829) (lf 630829)) (node (lf 3837138962656239321096) (lf 12483436602) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 141300197728441) (lf 8389402717)) (node (node (lf 47832447000599) (lf 141304224751857) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702699) (lf 119859250413626) (lf 11879702699) (lf 11879702699)) (lf 8486430125394151096454) (lf 3579091739248066953248)) (node (node (lf 1286173) (lf 3309867) (lf 1286173) (lf 1286173)) (lf 4362543145) (lf 14832738501) (lf 66527500754985)) (node (node (lf 8264866511433774596240) (lf 12482723845) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1135012671898730668) (lf 119311441649815) (lf 16980484269))) (node (node (node (lf 647199) (lf 1040509) (lf 647199) (lf 647199)) (node (lf 6789194545579406164104) (lf 16107315312) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277955) (lf 1135030266232406172)) (node (node (lf 118209782210711) (lf 3162371) (lf 118209782210711) (lf 118209782210711)) (node (lf 62126769446957) (lf 138551351017536) (lf 62126769446957) (lf 62126769446957)) (lf 110514274869385) (lf 123709622460577)) (node (node (lf 14832378013) (lf 3162439) (lf 14832378013) (lf 14832378013)) (lf 106115288604825) (lf 16040730831) (lf 132506789404873)) (node (node (lf 6778298403) (lf 16107044869) (lf 6778298403) (lf 6778298403)) (lf 34638576148511) (lf 66526426882121) (lf 13503584177088541343790))))) (node (node (node (node (node (lf 548899) (lf 16175194287) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 16912523388) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 96114251527134608856825886) (lf 6510288921)) (node (node (lf 1695889) (lf 745531) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034107016) (lf 17046683665) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 4899512387) (lf 53332690034719)) (node (node (lf 18143619768341) (lf 3252619) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751783085) (lf 125357748158536) (lf 106114751783085) (lf 106114751783085)) (lf 119310502125705) (lf 9445746397716005126304)) (node (node (lf 1302559) (lf 3162443) (lf 1302559) (lf 1302559)) (lf 1116998273120780456) (lf 16040714439) (lf 136905372803301))) (node (node (node (lf 565253) (lf 62129856946225) (lf 565253) (lf 565253)) (node (lf 30239724199971) (lf 13422362631) (lf 30239724199971) (lf 30239724199971)) (lf 140200551833775) (lf 136904298930329)) (node (node (lf 1712273) (lf 1153060608667254972) (lf 1712273) (lf 1712273)) (node (lf 3288703019) (lf 100066832859176) (lf 3288703019) (lf 3288703019)) (lf 1026930679425286276) (lf 123710025195727)) (node (node (lf 119309428072601) (lf 3244303) (lf 119309428072601) (lf 119309428072601)) (node (lf 3758391316) (lf 126458467762266) (lf 3758391316) (lf 3758391316)) (lf 113813212455107) (lf 1062977070777794724)) (node (node (lf 12819095707) (lf 3309933) (lf 12819095707) (lf 12819095707)) (lf 855787295844155546) (lf 132506252353743) (lf 16040960171))) (node (node (node (lf 79790579942186610048679940) (lf 132507057856721) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6715398561535624495238) (lf 16912449543) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115691421881) (lf 122060556427418)) (node (node (lf 1946361877) (lf 140203706269886) (lf 1946361877) (lf 1946361877)) (node (lf 15906218149) (lf 119858981978166) (lf 15906218149) (lf 15906218149)) (lf 113812943986883) (lf 8265145767599913156766)) (node (node (lf 102815008792731) (lf 3277089) (lf 102815008792731) (lf 102815008792731)) (node (lf 104465886920854) (lf 131956831289446) (lf 104465886920854) (lf 104465886920854)) (lf 6241755205) (lf 1071984270166769830)) (node (node (lf 88521357631641) (lf 1089543) (lf 88521357631641) (lf 88521357631641)) (lf 8389107757) (lf 50583441014804) (lf 13429734148748914294828))) (node (node (node (lf 1286277) (lf 16913465572) (lf 1286277) (lf 1286277)) (node (lf 128104447402149) (lf 14362001425) (lf 128104447402149) (lf 128104447402149)) (lf 141300197630113) (lf 8389369885)) (node (node (lf 84022336846697872777953286) (lf 141304224555201) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819226795) (lf 136351925076026) (lf 12819226795) (lf 12819226795)) (lf 44535120453701) (lf 123710025212121)) (node (node (lf 4093911069) (lf 3277117) (lf 4093911069) (lf 4093911069)) (lf 8120639513) (lf 5436465223) (lf 66527500738633)) (node (node (lf 2885984291) (lf 13422862408) (lf 2885984291) (lf 2885984291)) (lf 1564735) (lf 118761685827734) (lf 139104396091565)))) (node (node (node (node (lf 1597573) (lf 140203907735759) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 1105937) (lf 125905692598437) (lf 125905692598437)) (lf 106115691405471) (lf 66526963769417)) (node (node (lf 1433759) (lf 8389500989) (lf 1433759) (lf 1433759)) (node (lf 1342104577880981547) (lf 102264782405656) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 6778560579) (lf 69825498701903)) (node (node (lf 48930482233367) (lf 3178761) (lf 48930482233367) (lf 48930482233367)) (node (lf 106114751766697) (lf 138551887888456) (lf 106114751766697) (lf 106114751766697)) (lf 128107668971721) (lf 57731139018789)) (node (node (lf 6375612447) (lf 3178833) (lf 6375612447) (lf 6375612447)) (lf 1531963) (lf 53331750412361) (lf 128108474212521))) (node (node (node (lf 1613957) (lf 508967238281003056) (lf 1613957) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 14630469639) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9371810785588483047582) (lf 1117012018962432152)) (node (node (lf 1812127763) (lf 8523604031) (lf 1812127763) (lf 1812127763)) (node (lf 7315267629) (lf 119858042454056) (lf 7315267629) (lf 7315267629)) (lf 47833655337027) (lf 140202833862871)) (node (node (lf 7969822186296669536392) (lf 3162391) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 34638307581975) (lf 139652607492186) (lf 34638307581975) (lf 34638307581975)) (lf 14698520779) (lf 60480119693350)) (node (node (lf 14966841503) (lf 3285391) (lf 14966841503) (lf 14966841503)) (lf 4362575931) (lf 132506252353737) (lf 15973843114))) (node (node (node (lf 6198790635083801870468) (lf 141303419314353) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 10200743953) (lf 1384489) (lf 1384489)) (lf 106115691389105) (lf 1810525)) (node (node (lf 85771907383428) (lf 141304359002305) (lf 85771907383428) (lf 85771907383428)) (node (lf 3288719403) (lf 131953610063926) (lf 3288719403) (lf 3288719403)) (lf 127007486189767) (lf 9371950412022486253726)) (node (node (lf 120409073885339) (lf 3162407) (lf 120409073885339) (lf 120409073885339)) (node (lf 3825655833) (lf 136355548954736) (lf 3825655833) (lf 3825655833)) (lf 14027432139) (lf 66527500755045)) (node (node (lf 123705863954585) (lf 1187973) (lf 123705863954585) (lf 123705863954585)) (lf 106115557187741) (lf 423386749323493398) (lf 16980517101))) (node (node (node (lf 1679517) (lf 17249018041) (lf 1679517) (lf 1679517)) (node (lf 128105521160359) (lf 15033171985) (lf 128105521160359) (lf 128105521160359)) (lf 9445602264933595480224) (lf 123709890977949)) (node (node (lf 118207768879251) (lf 141303419248833) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040583343) (lf 117660629778496) (lf 16040583343) (lf 16040583343)) (lf 3246987285079943315464) (lf 123710025113761)) (node (node (lf 6241624093) (lf 3309887) (lf 6241624093) (lf 6241624093)) (lf 66524279021593) (lf 6375989323) (lf 66528037642281)) (node (node (lf 11476983971) (lf 14630821978) (lf 11476983971) (lf 11476983971)) (lf 69823350956091) (lf 6510288983) (lf 62129856897103)))) (node (node (node (node (lf 1335443) (lf 16040911023) (lf 1335443) (lf 1335443)) (node (lf 1026915284316102788) (lf 11274616839) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 140200686117047) (lf 123709622509769)) (node (node (lf 1187857) (lf 17249050861) (lf 1187857) (lf 1187857)) (node (lf 11611234467) (lf 119856968712216) (lf 11611234467) (lf 11611234467)) (lf 6778626117) (lf 52232909938719)) (node (node (lf 3246879176145877778440) (lf 3178765) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 7084346957107568115856) (lf 125358687682646) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8560262138234951729288) (lf 57181383196708)) (node (node (lf 6375596055) (lf 3277149) (lf 6375596055) (lf 6375596055)) (lf 4228341803) (lf 62128917192781) (lf 136904835670185))) (node (node (node (lf 319495) (lf 508966138500743216) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 15301640199) (lf 127004935774371) (lf 127004935774371)) (lf 35738356260897) (lf 6241869899)) (node (node (lf 10403111059) (lf 141304358887615) (lf 10403111059) (lf 10403111059)) (node (lf 11879686315) (lf 131952670539816) (lf 11879686315) (lf 11879686315)) (lf 56630687899719) (lf 122610245099727)) (node (node (lf 32437539397651) (lf 3326231) (lf 32437539397651) (lf 32437539397651)) (node (lf 279253966913847318) (lf 136354475212896) (lf 279253966913847318) (lf 279253966913847318)) (lf 14698504387) (lf 131407277777095)) (node (node (lf 53328528793625) (lf 3162491) (lf 53328528793625) (lf 53328528793625)) (lf 4094124077) (lf 8855446076609906933904) (lf 1941613))) (node (node (node (lf 368657) (lf 9445818464107210014896) (lf 368657) (lf 368657)) (node (lf 26940786647049) (lf 12214255633) (lf 26940786647049) (lf 26940786647049)) (lf 141300197744817) (lf 8389369947)) (node (node (lf 47830433718291) (lf 141304358904033) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228243495) (lf 105565599039546) (lf 4228243495) (lf 4228243495)) (lf 127008023044291) (lf 53332689952801)) (node (node (lf 120409073868947) (lf 3162411) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524816023607) (lf 139654620758136) (lf 66524816023607) (lf 66524816023607)) (lf 14027432133) (lf 62129454243913)) (node (node (lf 123708011454621) (lf 11275378728) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472877) (lf 51682885550102) (lf 15906676941))) (node (node (node (lf 385041) (lf 141303956185305) (lf 385041) (lf 385041)) (node (lf 101716705222793) (lf 15435874321) (lf 101716705222793) (lf 101716705222793)) (lf 4765294659) (lf 139103322218653)) (node (node (lf 100615985488019) (lf 9482770506746634698944) (lf 100615985488019) (lf 100615985488019)) (node (lf 62126769446959) (lf 126456722931776) (lf 62126769446959) (lf 62126769446959)) (lf 114912455614661) (lf 123709890896033)) (node (node (lf 14832345243) (lf 3195205) (lf 14832345243) (lf 14832345243)) (lf 101717107875993) (lf 14027448523) (lf 128108608659657)) (node (node (lf 55528088969251) (lf 15301910628) (lf 55528088969251) (lf 55528088969251)) (lf 69823350956079) (lf 53332287348809) (lf 69826438291535)))) (node (node (node (node (lf 1089541) (lf 140203773452463) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 12482723847) (lf 56627600613411) (lf 56627600613411)) (lf 105015911309471) (lf 119311441666201)) (node (node (lf 663569) (lf 141304224522429) (lf 663569) (lf 663569)) (node (lf 12550791339) (lf 131951596797976) (lf 12550791339) (lf 12550791339)) (lf 125907840311491) (lf 105785658228184424664121374)) (node (node (lf 119307817394327) (lf 3293453) (lf 119307817394327) (lf 119307817394327)) (node (lf 3825508373) (lf 138552827412566) (lf 3825508373) (lf 3825508373)) (lf 50033081278531) (lf 15638241477)) (node (node (lf 10805829783) (lf 3318163) (lf 10805829783) (lf 10805829783)) (lf 103916399583387) (lf 114912858317001) (lf 9150634525732254580904))) (node (node (node (lf 1368199) (lf 132507192074449) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 16107044871) (lf 100617059360931) (lf 100617059360931)) (lf 292768064666533920) (lf 122610379350171)) (node (node (lf 1677893651) (lf 140754603065534) (lf 1677893651) (lf 1677893651)) (node (lf 11879686309) (lf 102266795671606) (lf 11879686309) (lf 11879686309)) (lf 56630687948871) (lf 140202699612319)) (node (node (lf 10404224882845128286226) (lf 3277083) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 104465954168998) (lf 131956697071716) (lf 104465954168998) (lf 104465954168998)) (lf 5167996997) (lf 130857454854342)) (node (node (lf 53330676293661) (lf 3277179) (lf 53330676293661) (lf 53330676293661)) (lf 4362575901) (lf 6241689621) (lf 68727060930637))) (node (node (node (lf 9887797121271134814212) (lf 9445818463007429755056) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 3837174991453258285064) (lf 12885426193) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115557105825) (lf 6510321693)) (node (node (lf 30238650327059) (lf 141304224751841) (lf 30238650327059) (lf 30238650327059)) (node (lf 11879702695) (lf 123157785346106) (lf 11879702695) (lf 11879702695)) (lf 8486466154191170060422) (lf 436900847076180000)) (node (node (lf 2214830107) (lf 3178801) (lf 2214830107) (lf 2214830107)) (lf 4362543129) (lf 15906480325) (lf 57731273269289)) (node (node (lf 8265006124671624773776) (lf 12483338298) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1135012671898730652) (lf 122609976533143) (lf 139104396091621))) (node (node (node (lf 647215) (lf 1024091) (lf 647215) (lf 647215)) (node (lf 8560118009301034123428) (lf 16643981329) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624713411) (lf 1826911)) (node (node (lf 6715326495144419672198) (lf 3187075) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62126769446953) (lf 139650862661696) (lf 62126769446953) (lf 62126769446953)) (lf 119311039013063) (lf 141302345441441)) (node (node (lf 12684861589) (lf 3211591) (lf 12684861589) (lf 12684861589)) (lf 136902151184553) (lf 13893198023) (lf 132506789404841)) (node (node (lf 3020234789) (lf 16107217008) (lf 3020234789) (lf 3020234789)) (lf 69823216705591) (lf 48934106505241) (lf 13503584176538181550126))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 140203907735783) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552483) (lf 17046683653) (lf 95119098552483) (lf 95119098552483)) (lf 96114251522628260181950494) (lf 8120901705)) (node (node (lf 1302663) (lf 1702429936700833850) (lf 1302663) (lf 1302663)) (node (lf 1400875) (lf 17046839422) (lf 1400875) (lf 1400875)) (lf 55530236715075) (lf 53332690001999)) (node (node (lf 13745439023113) (lf 3260675) (lf 13745439023113) (lf 13745439023113)) (node (lf 106114751783081) (lf 126457259802696) (lf 106114751783081) (lf 106114751783081)) (lf 128106595147913) (lf 9445746397715736690848)) (node (node (lf 2214846491) (lf 3195211) (lf 2214846491) (lf 2214846491)) (lf 1116998273120780440) (lf 16040845519) (lf 132506789388489))) (node (node (node (lf 1122437) (lf 62129856716849) (lf 1122437) (lf 1122437)) (node (lf 56628003266595) (lf 13422878792) (lf 56628003266595) (lf 56628003266595)) (lf 140200551833759) (lf 136903761928345)) (node (node (lf 1204243) (lf 2089087) (lf 1204243) (lf 1204243)) (node (lf 3020251173) (lf 102265856147496) (lf 3020251173) (lf 3020251173)) (lf 1026932878448541828) (lf 140202833862875)) (node (node (lf 6789122479188201341064) (lf 3260687) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4026826772) (lf 131956025983066) (lf 4026826772) (lf 4026826772)) (lf 13893214411) (lf 1892455)) (node (node (lf 14966579355) (lf 3342701) (lf 14966579355) (lf 14966579355)) (lf 103366643761306) (lf 123709085556937) (lf 15906463915))) (node (node (node (lf 79791760533807327459983364) (lf 141303419347121) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486285992611741450374) (lf 16912539772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115691421873) (lf 999920078253801626)) (node (node (lf 204821) (lf 141304359002361) (lf 204821) (lf 204821)) (node (lf 15906349229) (lf 123157516910646) (lf 15906349229) (lf 15906349229)) (lf 118210990497987) (lf 9371954918371161194654)) (node (node (lf 120407194837147) (lf 3178789) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515577) (lf 136354877866086) (lf 1515577) (lf 1515577)) (lf 7315497029) (lf 130857387475110)) (node (node (lf 106113677910173) (lf 1106053) (lf 106113677910173) (lf 106113677910173)) (lf 8389107741) (lf 1761367) (lf 13429788193594314162220))) (node (node (node (lf 1417349) (lf 2039929) (lf 1417349) (lf 1417349)) (node (lf 101716705222823) (lf 14362484822) (lf 101716705222823) (lf 101716705222823)) (lf 7121298999747529801888) (lf 105181121531399715726917660)) (node (node (lf 84023517438318590189256710) (lf 141303956250849) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040452267) (lf 138550948364346) (lf 16040452267) (lf 16040452267)) (lf 48933703852103) (lf 141302345490653)) (node (node (lf 6241394717) (lf 3309885) (lf 6241394717) (lf 6241394717)) (lf 35737953443865) (lf 6376005711) (lf 66527500738601)) (node (node (lf 23092294615075) (lf 14362001413) (lf 23092294615075) (lf 23092294615075)) (lf 35738356244535) (lf 999917878962077846) (lf 9298240007367613317292)))) (node (node (node (node (lf 1204359) (lf 140203907735727) (lf 1204359) (lf 1204359)) (node (lf 774711505958748292) (lf 1187975) (lf 774711505958748292) (lf 774711505958748292)) (lf 140200686117051) (lf 53332287234073)) (node (node (lf 1695903) (lf 8389369917) (lf 1695903) (lf 1695903)) (node (lf 102816082665643) (lf 105563317338136) (lf 102816082665643) (lf 102816082665643)) (lf 5167980613) (lf 69825498701855)) (node (node (lf 48932092846103) (lf 3211529) (lf 48932092846103) (lf 48932092846103)) (node (lf 132503030833321) (lf 139651399532616) (lf 132503030833321) (lf 132503030833321)) (lf 8560262142083443769540) (lf 59930162274341)) (node (node (lf 2080595991) (lf 3211601) (lf 2080595991) (lf 2080595991)) (lf 4228358203) (lf 62127843434569) (lf 136905372803273))) (node (node (node (lf 1105927) (lf 4169459615997977296944) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 14630838362) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9371806279240076607646) (lf 1117015867454455960)) (node (node (lf 14295127719955) (lf 69826438225983) (lf 14295127719955) (lf 14295127719955)) (node (lf 4094009381) (lf 123156577386536) (lf 4094009381) (lf 4094009381)) (lf 56629748359235) (lf 123710025162911)) (node (node (lf 7969822190145161576584) (lf 3211543) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 34088619008038) (lf 125359358771296) (lf 34088619008038) (lf 34088619008038)) (lf 120410416439491) (lf 57181517430822)) (node (node (lf 8191210140627843104918) (lf 3309935) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738222026797) (lf 8265082710607389065360) (lf 130857723052202))) (node (node (node (lf 7379382255801213173892) (lf 132506789224625) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 10201735192) (lf 26940786663461) (lf 26940786663461)) (lf 106115691389089) (lf 6510321755)) (node (node (lf 85772108734596) (lf 141304358969585) (lf 85772108734596) (lf 85772108734596)) (node (lf 3288719399) (lf 136351656640566) (lf 3288719399) (lf 3288719399)) (lf 127008023060679) (lf 1843297)) (node (node (lf 102815008776339) (lf 3211559) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639543) (lf 138554572243056) (lf 8120639543) (lf 8120639543)) (lf 13758980293) (lf 57731273498697)) (node (node (lf 123708011454623) (lf 10200743941) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472891) (lf 51682952798230) (lf 16175177933))) (node (node (node (lf 1679533) (lf 16712016089) (lf 1679533) (lf 1679533)) (node (lf 128104984289445) (lf 15033573472) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933327044768) (lf 139103053766861)) (node (node (lf 100615985504407) (lf 9482770506747171700960) (lf 100615985504407) (lf 100615985504407)) (node (lf 8781505959783715651750) (lf 119859653066816) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 3837319124235667931144) (lf 141302345490593)) (node (node (lf 10805813403) (lf 3326271) (lf 10805813403) (lf 10805813403)) (lf 106115288719529) (lf 6375989319) (lf 66527500509225)) (node (node (lf 93469629776035) (lf 15033171973) (lf 93469629776035) (lf 93469629776035)) (lf 35738356211759) (lf 5973401673) (lf 62129856897071)))) (node (node (node (node (lf 1597587) (lf 17114718415) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 11275395112) (lf 1368103) (lf 1368103)) (lf 140200686117039) (lf 136904298930391)) (node (node (lf 139273) (lf 17249050845) (lf 139273) (lf 139273)) (node (lf 12550774955) (lf 123155503644696) (lf 12550774955) (lf 12550774955)) (lf 97926681079912863791333380) (lf 69825364418639)) (node (node (lf 3246879176145877762056) (lf 3195149) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 8855234388183685070992) (lf 126458199326806) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8560262142083443769480) (lf 486445941139210276)) (node (node (lf 6375858207) (lf 3342685) (lf 6375858207) (lf 6375858207)) (lf 279256166205571098) (lf 62128917192777) (lf 9150666052579048063176))) (node (node (node (lf 581639) (lf 132507192107217) (lf 581639) (lf 581639)) (node (lf 100617059377319) (lf 15301927012) (lf 100617059377319) (lf 100617059377319)) (lf 35738356162593) (lf 6241869851)) (node (node (lf 84672462880915) (lf 141304358756543) (lf 84672462880915) (lf 84672462880915)) (node (lf 11611234469) (lf 136350717116456) (lf 11611234469) (lf 11611234469)) (lf 47834057990211) (lf 140202699612375)) (node (node (lf 50029725442067) (lf 3162395) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015777091751) (lf 138553498501216) (lf 105015777091751) (lf 105015777091751)) (lf 981897982156300482) (lf 131407277777063)) (node (node (lf 53330676293663) (lf 3187075) (lf 53330676293663) (lf 53330676293663)) (lf 4094124061) (lf 8855446076609772716176) (lf 68727060930661))) (node (node (node (lf 630801) (lf 8892402629997261095088) (lf 630801) (lf 630801)) (node (lf 2066251531580122365960) (lf 12215001142) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 141300197744801) (lf 6241869853)) (node (node (lf 30238650343447) (lf 141304358904001) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449468967) (lf 109963645616186) (lf 7449468967) (lf 7449468967)) (lf 127008023109831) (lf 53332555735073)) (node (node (lf 837756402579759250) (lf 3195179) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279136297) (lf 139654889193596) (lf 66524279136297) (lf 66524279136297)) (lf 14832771277) (lf 62129454243881)) (node (node (lf 123708011454617) (lf 12214255621) (lf 123708011454617) (lf 123708011454617)) (lf 139101174472861) (lf 122610110881991) (lf 15906676909))) (node (node (node (lf 647185) (lf 141303956185273) (lf 647185) (lf 647185)) (node (lf 128105521225897) (lf 15436226662) (lf 128105521225897) (lf 128105521225897)) (lf 5033730115) (lf 1008927827197264028)) (node (node (lf 118208171532435) (lf 9482770504547611443392) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737416605737) (lf 131954281152576) (lf 35737416605737) (lf 35737416605737)) (lf 119310502125765) (lf 141302345474209)) (node (node (lf 10805813397) (lf 3227973) (lf 10805813397) (lf 10805813397)) (lf 136901614297257) (lf 14027448519) (lf 128108608659625)) (node (node (lf 3020202019) (lf 15435874309) (lf 3020202019) (lf 3020202019)) (lf 69823350956063) (lf 66526963769431) (lf 69826438291503)))) (node (node (node (node (lf 73733) (lf 9372026984762097385646) (lf 73733) (lf 73733)) (node (lf 30239724216359) (lf 12483354682) (lf 30239724216359) (lf 30239724216359)) (lf 140200551866551) (lf 136903762043033)) (node (node (lf 1187977) (lf 16980484317) (lf 1187977) (lf 1187977)) (node (lf 12550758563) (lf 136349643374616) (lf 12550758563) (lf 12550758563)) (lf 125907840344261) (lf 105785658228184424395685918)) (node (node (lf 119309428007063) (lf 3326221) (lf 119309428007063) (lf 119309428007063)) (node (lf 4093943829) (lf 139652339056726) (lf 4093943829) (lf 4093943829)) (lf 12175256455500821782594) (lf 15638241445)) (node (node (lf 12819112095) (lf 3342687) (lf 12819112095) (lf 12819112095)) (lf 105015911211163) (lf 123709085573325) (lf 9150666052579047833768))) (node (node (node (lf 1630343) (lf 141303419363537) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 16107233392) (lf 127005338427555) (lf 127005338427555)) (lf 292768064666468384) (lf 121510733373595)) (node (node (lf 1946329107) (lf 140754602934462) (lf 1946329107) (lf 1946329107)) (node (lf 12685025453) (lf 105565330604086) (lf 12685025453) (lf 12685025453)) (lf 98530627489893313900199942) (lf 140202699579599)) (node (node (lf 10404368998033204142098) (lf 3178785) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 104465954168982) (lf 136354743648356) (lf 104465954168982) (lf 104465954168982)) (lf 5436448837) (lf 130857454854310)) (node (node (lf 53330676293657) (lf 3309947) (lf 53330676293657) (lf 53330676293657)) (lf 8389140541) (lf 6174736452) (lf 68727060930605))) (node (node (node (lf 1286289) (lf 2072825) (lf 1286289) (lf 1286289)) (node (lf 3837174995301750325256) (lf 12886089792) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 141300197728433) (lf 68725987057741)) (node (node (lf 47830836371475) (lf 141304224751809) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819243183) (lf 125356808634426) (lf 12819243183) (lf 12819243183)) (lf 8486466157489772093574) (lf 436900847076114464)) (node (node (lf 1946378261) (lf 3211569) (lf 1946378261) (lf 1946378261)) (lf 8120705081) (lf 15906611405) (lf 66528037642341)) (node (node (lf 8265006124671624741008) (lf 12885426181) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9298023808194401632412) (lf 122060287959238) (lf 132507057823949))) (node (node (node (lf 9961593105864873607174) (lf 1024059) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560081976655523119240) (lf 16644186232) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624729795) (lf 53332690034775)) (node (node (lf 7895918115861830975622) (lf 3195139) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 91880723694654925561987088) (lf 117661166649416) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128107132035271) (lf 9445746397716005191888)) (node (node (lf 14832345237) (lf 3227975) (lf 14832345237) (lf 14832345237)) (lf 136902151184537) (lf 14966972619) (lf 136904835915977)) (node (node (lf 55528357437477) (lf 16643981317) (lf 55528357437477) (lf 55528357437477)) (lf 69823216672815) (lf 66526426882073) (lf 16175194343))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x12341af809317622b1c2b1857d00360cc45d980d10e1e02dc5efc0b906492f5e2e38bc7166e2e645d187a9053a0a7c14b8a6f146627c45368a3113de19342a8807102b62f5c1f2840f0846107c578809317622b1c2b1857d0afe006c45d80a7118e232459a8b5b16660d542df848d092a2ecc3dd805d065e245410b88fd0e8e23ec5988229000d2f5e5cc8ba3052e29bc4f8855100e205d41d14bc797462e6414e829f052e29bc51989f110f621f459c8b210a6a14cc296801b012601c45e38155084606041d14bd3978e2cdc5cc8ba3053a0a7c5378a3313e22f645e98bdf15e22f5c59988c91672220459085350a66006c049815517c70e8c0d68644978f2e8c5cc829d053e29bc51989f110f621f459c8b210a6a2f1c00d8be182aa19125efcbd917322e8c3d4829d14de28cc5ee8b3710f621f459c8b21081e2f1c4624bdd97322e8c14e829f14de28cc4f888cd1672220459085350a66006c049815517b710341d14bd997322e8c3d487a7053a2f6459b88a507322e9445e8b3897b329bc519887b10fa2ce45908bc711752f5e5e9843110422e645ea839f17ae2cdc47a887d116e19145904bd7973220842188bd317aa0e7c1f28ba3053e28cc4f8885f166a23dc1af8423083e2ec4563801b06622dcc2e14bd597322e8c3d4829d14de28cc1d18bd510be23dc46281a70afe024a5eacb3711ea21f4462864116412f4e5cc8ba30f520a745378a3307322e9459c8899118a2cdc5e3887d16412f462468710979f036c1984bc9892617bc2df4bbb84460cba5d9cb1314da28c44f78b350ebe0d54198832f0e260384071821703c6001c3a388ff17762cc25d1cb99053a0a5c5378a3313e22ecc5d18b3910f6220459b8b2102a605340498b8900e21eac33785870c852e8e5d98b99053a0a5c5378a3313e22f2459b887d1642054c0a68bc7174601c43218bcb8abe1eaa5e4cb9917660e7c5e58bc911792f2e5cc8bb3053e0a5c5378a3313e21fa45d18801102205140a781a703462cc4431885f00e2006c5b0872b095612042f48499162612d45814bb9912e22ea5d9ca3314de2ee45d9864b1642220459c887d17962cda5e6c5eb0bbe2d6a5e5c3a308462e8c45d8bc9912a1eaa5d9cbb917320a7414f829714de28cc4f88bb31642220443e8b39166e2ef43d587b50fa61f345978b3317920f940d6841f081e024c5638af10b061afc42f8b13166a0d243af83310e22034406d8483152e120400d8b89019602da5e4cbb907452ef645c83a2976729bc51989f10c922f1c59c887b166e2ecc338807097732e6414e8a6f14660e745dc8b39177a2cdc43e8b210c962f1e35e86bb01252ef65dc8b3917320e641d58a6f146627c41e78baf15e22f0c599885f113222fc3d58b350cfa1fa45d1881106be061436081ab16622ef45e2c0c106452f0e4648bc1900222f25dfc34706920cfc5634bbd962629b451889ef0ea60d7c5ae85cb0e5a0c8425e84bb042e078c003834511fe2b1c5ddc90104562dd25c7c00704062e3a5dccb99073a0a5c53789f110f6220459b8b2107a601c45d9c66f0c912ea6337807097332e641d38a3314de2ea459c8bb317461ecc3d68b9913e22ebc59b887d164214cc0498bb788420ea25d9cba916722e6421183a8975f0f4c5c44bab94de27c429a852b164221f459b83d307a201c25d4cb9914de27c443d8b3717520e9c5d2c87b166e0f4c5d24ba98f622e241e983a6973329bc51989f1175205cc5cc8153174e2e8c59c887b174a2cdc5c487b0974f1eb43d982c70aa601c25cccba902e629bc4f88b21174e21f45cc4ba994de27c45d4815502922c841d0887d17562cdc5c487ac975329bc51989f11752054c0a683a117561eb43d98b890a662cdc049887b175d2ea65d98b3513e228cc590888110fa2ce459b8bb700360e841f28bab083e103c3d68ac715e21ed43e687d306aa2ccc597875f065e2ea43894bb7976e0e845d58bb10f652ede59088811672108c1d04bb393e228cc53783a1034a2eac3d687b30aa62ec400d8bb3029a14cc0388093058a2ed617481ee97672c8443e885f166d2ec65378a330a6a14c4590809311022ebe2108b38975706945378a3313e20bb404988170b022ce43d8887b11022cdc590814d17112e9e590887d166e220459c87b114de28cc4f883ab073605cc1e783d115e201c42958527174e053c0d3801b0f5a1fa4400881116662cc45d58b35175b231c45f4bab86be1d4c39683211753085c0f881ee974f2c844408b3914de28cc04988190f592e9653789f110f6220459b8b2107a214b40384ba39032205c0494ba180ba070c48b89bb12812e7e4918b9d80ba2e6e480891697332e2459b4b9791fa03045cac8fb000d2e4e29a87b09723001c5c7c05d11f626dc48a4b8d8ebe1c4a5c5c921136e26325c4c7db0fb201c25c3c533170b1aec3214b83899e177a5c0c4c516ff14bc2404b7d912e22fa5bdc8bb118a225c1cf864496f308a41158b77800e01fc47f89bb12452dd6491807e96e703445b8c0b9016d2dbe23e87aa96db08dc049809f0142293c5b5c375025d2da607985e496cf08ec3a14b6596ca2c4c3068afe96cb17dc2fd8b0296c70d3c1af8abe96c32d7c59f8b470e962d325afcb5f16761d4c59e4b5f8e9a1d7c5a24b5b96b62d7630185f116252d6e58d85ed16692d660ab800900e1) (ReplayFast.packedGroup 6 0x1c14531864d1a6b124c2df4d3387560c82698c6a70e0934be3f4872a9a5b028c04f8377198934ae25585129a5306d43704cdf8146027c1a3835919bd349e12087469a4b028c04f87490ece0a145294c0f8926303a691c5971069348625a872e9a3f0f941fe846d079e296a68ec7e90e59346e12081ee9a33093c21d4d17890e12b42774d1581b6344e1f383309a23088c397425584aa045a687c3470665030e0dc80c3022134360ca8b769a17001c4a788ff937623fa684c0a5013e1e0c2678512973f2e7c03f4d07855e0aa42214d058b2e20aa681c1b707e2110266ac0a301420d7c1a78cd514bd3406061832299ff031c2e14cfd875a10f267dca0b1392025406980d716f133e610b872c99ef0d7c1d6832099eb2e8c52b4cf38b9e299a5f7c0a5014623245f74cf18f061cf2677c23b068933b648a805c99a3029405187490ebe3342675c67d0e0933a63a4877b0efa298c5298ce784022f9a672c0a301420d1c1a78ce388ce102452b4ce1881e11b266fc2830476295a66ec7651991336e2418512972b23f45ca4cd9896a172a66bc2af172133566668a5699a7031c2e04cd190ba29ea667c75f14f5333620a846e9997031c1914cc989261c424c2c9b713090f7623e854f094d0f6e1ee806b07b5319e2d58c66998f0dbc662c23b0505304e1eb8c12998708fc3a14cc1901608fc39f4cbf86de0cf265ec1d50cea1c0a65dc8bb117e10645eb4c9989ae326265cc55b094132de2ad84a6996b202c42d4cb3814202945338a6f0c2e1c1a658c5e309fa17a2657c19d035211b25d4c671175132b62c0857510b5230e20b880f118532ae40685a310b5329620a88be980f0dec0eb812e93df301c4f789d306c62ffa651c6230e0d327e266873c9937133c611c7ff0e792db63bd873e93df32944f785eb17e127be603810f01a227244e189ef19462ffc1af834f13be275c2f285e30b061abc5b6809293df301c4f78c9b13c6183465180d10bca12ac5ff834f193e308a654c31308d1326e64d8ca593ce325c6034c9b821e273c0258c0701a227244e1861d194604bc2f285e3099606840498ca513be326c653c34f17fd32964e480d1021e273c30e804b194604bc09681770bc6068421881dd18961ab44f58881140d328e0118021068e0c9264fc759193d308e61189d699431d243a14c9f804a007c2774c9d8d56132c2f34c9b93ae2db62088b6d06853266404873c992f17c45f84c9589561d1a646c217065d30ce10b873e980f27fc5ff8347180e3234012802110f217ac2e14c0781a227fc5ff8347180e277c1a489d710be30cc19f4c93842e0d02646c85f140621844f98749004a008c6464c9190022f52647c5ad0ffe214a646cc8d0e2e1edc4fd4c8d8e921e146084c8b80fe100c644c927135a25aa643c2170e6132162c58704990712d43954c818cd622924ccc9b7133124ae4cf890b80fe242c4954c7f916231f62208c7b904e1b8263cc5970dc1043e0878bf098ef165c63ac67d0dc131ce0aa83a898e31f7c038410f821e2ffa637c3bf087931b634688b098d7133c2f24c698fc62172633c7df10b931263f18c4898cb1fac3954c638fd61d2c3964c6188120cfa62fc23b0e7d317620f83a298b71afc62cc81b1175315e267873c98ab0d1c19f4c53842e0d12628c2e90125313e255872a989b18542f14c4b8d46178a624c7e500e1311e17383a8988b1ab445f4c43899e179a620c3ab074530fe0d6842d05ca0e9a49bc9b7126d30f60d6842c98771adc3224939937624e261cc7b70e961c4a61bc33f08b60e8a61ac31308dd30ce501887f10f6276c20f8a0698631ac46164c2f8d62232c616c817117530ae35a8c298a66192a613c3cf0745309640388bc984727dc610c23b0681307e33e85e2983b105419f4c1b8d7217a260cc8011175305e1bb8340982b14d43254c1387aa01c2608cc0b13e5303e2cb84f2980f234c46f8c06981b12ac2f44c0b804a008c38a4c098d6e17a2603ca0710f6280a602c3e5068925464d9895098071ffc39f4c01882a0d125ffc02300420c925fec4bd0b9615cc3954bfb899e1d0a5fcc023003e09825fbc92517eb26cc4bf4bf38d2212f42e54bf1804a00842e14bef900e216a5f6c8d90c2a1ab43834beb87720c825f4c34b06492f9e249871497af16145eb4be5903a16140494bdd853e1eca5ecc7ff0f652f5e176809297ab233c45d4bd38a6a0a7c00d4bc78aa619225dfc2230e592ece255848309012ec64068ba5919222ea5d1c0e301c22de25ccc0b90b8124065e38b37174a2ce45cc8ba317622c4c4808863165d2ec63d4829d053e0a5c5378a3313e22eac049857d0a6215fc2f4801b118a22ec076840f0a4e02c405a839903be225c0c180709757108c36088c4974b2f1c59b8ba317320a7414f829714de28cc4f88881174a2c8429a85330a5a006c049807102aa19c45f1490194de28cc5cc829d17460a5c4f88bc7166e2ec41e980710a4e024c0c285510a720a7c5d5801b014e0f3c57883990756171c3d48a6d146227bc5ec88c5118e19f40d58b5b177e173c2e583230642032406381fb0406017448a891711fa240447d8921125a250400380e5038612dc21e83ef00fd2ec62e38bc7166e2e645d187a90f4e0a7414f8a6f146627c45eb88a517ba231c4648af1166a2d6c5998bd517a60f941cf8423083e)) (q (ReplayFast.packedGroup 6 0x37aa6fac7511ab935ee5338d7b1bea378e5438db790f62a0a6b7c5bf0ee2378a69dc3e51b49347e5438daf0cd629bc3018a77141602544e4864d11c6347c6b78d3b1bf61d24458868f0d1a1cac39685c10b7e11d40548b789af7299c6fc8df5150e295c3728d7b0bbe17a40688db71bf70d3c1984d7b9af629ec2558dfb1bfd37e65338d7b14f61b946fc85e91c02225c05280a3113e1ffc42c4e01895635ec53d8dff94ee225c69d8d6f1bfb1d243954dfb814a028c44b889f10b21cd442e4cdb99b616fa6fcc64d1b5e299c3358a6f0c0603cc6af4df59af629ec6bf8df49bef03442f44df59bca35ec53d86e511aa30626f2c05f00c619ea6ecca4f01e6295a6dbc3e514ae028c05083fd07e6296c52f83cf08ce047c6f04d7b9b6e295c6ec86e5014602846bd85e901a2225c451834f06620f9445f846d150e0fcc52f4da987fa36a41f38a87119a297a6bdcdaf1bb219ac5378d7b0bd612ac6fa84cf14c61dac6f24df58956376453b87530dca225c6328a871a5e22ea6f9c0c70b8937be41384409b6f36bc6ec866b14de35ec2f586e51bde18740798a630bd21dac2cb84ab1b6d37c624984ea9bdf293c6f3c64d1ad137666bd805f00c619ec30c8a4f1af617ac6ad4d918f6e33226bdc6e50c9a35ec2f180f31ad2293a6bdcdd915061b946f38d7b14ee295c1a78d909bdb124c2e24d9181a2295c6c88deb90f62a1a6c8c8111b2135ee52b8de701a237645418d7b0dca177c43d8a871bd6313c3f48d919b2223126f5c6e5014a028402f806306aa19ec52f88d90e0d37a61bd84669bcf1b942f14dd99bb22a1c3728daf0cd629bc3018d7b0bbe12ac6328a77099e298c6f2c5971b6f36dc2754de3892629ca6f0c081141e03f46efc0b5074537663728daf0cd629bc2f180d11bb203cc52b8ddf14be0d5419883e516f9377e46688bf19aa36426ecc0d10c06293c6ec8a5706b2377452f88cd1b2222fa6eec1bf1b89376e1f284409bb303443018dab14be375e0df836b1b8b031c0884d7b8ed635ec5314daf8dca0294050805f00c629ac6d786770cf237144408a869bab1cac25585de9ba7232440388ba9ba336942f14d3b814a028c69d4d1f8146028468f4dcf8e9631926b9c5f51ae5373605280a30f6a1ffc42b4d7b814a027c3a487531af6145a6e5c4b51b93165c2754dc78c0e16fa6e2c8cb0e0d370e47087069b83120c2df4dbf86622e8c1974cd5868e3352492c92500fd36f640088c09b7712d42e84db98a7a14826d9c0d1024d36be6d785eb0c9a36cc2e085bf1aca188c5318db7892636d64318a729b6729ac43e8a829b63204445d4daf80be018c33b4dad9192306269dc7e91a75358605280a30e92358266fc36d19be294a6d5c8cd194936a605180a107ca0f9c2378a5e9b4f14445314da581a20cc26d1c29f075136863db87109b3f192c6cec7a90751366e40088f89b3308045294d9791a6028c050841506e611ba6cac0a30142119c45b84709b1b02940518d8c9b27107c45e4d9187ca0cc26c7c7b5100221626c6c80110b5362e40f87aa9b130eac2334ccd814602844668ccc9b0f0f941974d858b2e183436c4d83895634ba6c0c0d10bc935fe4648d3c9a9b18446a646e784021c4a372c06300be1b9437386ad0d6e19da6aec2010e2923f63bc885a8dcf2a1c3738d5d00c6017c33b863b0c7a19f444f88a30f561fa4458888307ca23f26bec7b50e2135ee2678a7697ef2fdc03f4d79814a027c267877f0c36145a6bbc0c7064935d63008d738b2e1b626b8c201064135766ae8a869adf02940518d6d8f9a21726b5c0f306e204ba6b4c60b19a5357637286a3110229aa482c0f3025d1b9e372806300be19ec35186788dcb021404086e70dca1b2a47ec3a314b51b9e031805f0dce19ec35386788dcf020404286e50d8a18f431d863114ce29bc6ae867d0c9a028c04f808300c2217c4318897113e228c69e86290c561eac3d8810310222ef452d82a1003207840f581ed0dce1e6413d837514ae17b450589c9014a027c04a85cf0b9616fc2e080a901c612ac23a84830192001c28988fb120623f4482893f1276256409f8d690862070436e4d6994fe295c1a78a5f070a0f9c1d687930f060cbc21d839714f629dc11582fb0515354e25585ca8dcf029404f8085141e018c4e684e1094e144a372ca670c9a028404f86e50dce354c53f85f10b82359e05c81291acb031c5274d638142027c1a3836b025e293a6b0c85b10ba201c3ee8a770e9a29ca6aeca671aa629fc2f886e70c9a35746afccd3149d35762f880a1013e2e640944d5394ce027c37380a11aa604bc52785f31ab719346694d538dce299c32680a1013e0d1c6aa8a4f02520e041bf80b914a6354c52f4d5984020c926abc5ef0b8135562f98cd29aa7217c4308a8314e60efc10083289aa30bf412f4d4d837e1b72373c67d0dce35345374d4f90be29fa6a6ca670bda34fa373c0d114ce19f43738d4514fd1b9e33e86e701a2299c6a68a4f0be6173a6a6c0a1013e017c4e68d4d01d60de406681309a9b0344050809f0102283c52b8101016204c41a3838106fe294c52f83330662088c1f283f314ee2a1c6a5c811117935260688d4794ce35162f885ce9a87036c2e74d418a2e298a69fc0d10b9d34f605280a3100234ee3e688589a730bf44164d378bd6029405088d10c42) (ReplayFast.packedGroup 6 0x14cc3214ec98a66204c3d54ec78a661622762c34d179d3b0e02581309d831e9c3244ebf82de11aa75ec1a707453aee2d587049d731f3c3e880709d6f0a5c1d04921924201fa75ac5270f553ace35388be9d63162c3704eaf8e520cba756c1b10dc53aae15883209d530b6416b832e9d4f0834752c2970591247602e899d12393a8e34985ca9d4318bc2f146fb8df6217274fc8550ab2216a74ec1a108dd39a606d8e689d37085c74cc0d106653a5e3db882a9d2b37dc1994e9383aa11b2748c4cf19e13226644807e91ff23fc0034e8f8956179a746c29d05dd3a2e17f8b9b80ba2e6c4af4977936625da744c2d1059e0cba743c29d07413a160f88e5a9d070eac1d04e81875639fe05c83229cfb263c4bac9bb12e939ee3f4882c9cf31e5431388789cef02cc0b880cc9ceb07ac1094e738096049a738c1b108cd39be1e788ee9cdb204439f4e6b89561cf2734c34d0665399e0258627025d399602585189cc720444624e618fd2231272fc6890b9d3976114872c9cb71ed43924e598fda1fbc03f8c890809395e3ca861b10f139562cd8b8b971601fa729c29f074139460f883209c9f068c1d14e4d8d6e2312725c21704f539260cd816f03b5391e0b783a29c8b20b40f882f104f5390e4758e418f2a21e271fc7cb0f9a219271ec531090138ee25584809c7323b42d6885a9c6f0ea41d08173174d38d63da87ac98e31f84638497b936e25ea719c23b067938c63b18d389c5f09041a24e2d896a174a715c0db0ba538a606d85fd0ba1389e20e8bd69c4b19cc33a80709c47193c3418d4c84e309cc13885189c431a1c3708e1f8aca172a225c45b08960cf270ec06d00de0f6270dc5ed0b7d38663a6872e9c2f104c70ac0ef067d384e2ac85ae9c230f9c1974c51807a3142707c80f084222f2706c309101e216a705c6011a69382621388be9bff109c36088be9bcb290c0494921936e2482632c67f0b952f4e4038a7a922f29dc48a8a871b5e04245418c6514fe32cc3728061139a283c031864d122e1f9c2f8887f14b620442e087ad0f56231405c839f17a60f94207841f016e297c52b80d113530d54198497f918a22ec20788f8922f29dc48a8a8702121b9402f8063100e22ec46a867a922b04246db4289936e26a2084ca7305121b946328daf0cd629bc53b8cb30b8e2d6c052809f0c9a16fc48a84830926293c3158a630a22146425587350f061dec2e085d10b96294c53d810501b604243448a57150e36ac4628a5f07ca379248aca77196636bc2e38c650cd62d6c537864d0b7e120c24a8493091a170448b8689122a2a1a48bc0b914c6040c53b8a0b014a028404f80951392172c2e786d90dba12ac06885650312058c289812709821e0c1a3897d12fe294c4dd89b3122e250c02e81c11a3f07f4491c3bb06412456372881117710a266598daf0b8e31943358b5b14de29fc53986e5141602544e4864d0e9a37fc3158103051216fc24685c10e562ff439785d10b960b5c5d180a90d1623ee03f80e5124e26b44994289996612ac6d78c650b8e19ac32686e514fe29bc5ad8dff0c5218ac53980a5013e347c52f85bf0906125428985c105122a1c6bf864d196631946d7866b14de171c5ad86e514fe37fc31586290956347c52f8a730e9a16fc24a809f014a120c28985c105122a1c25d84bd0e4e282c0518095139229ec3cc88fb0b9e1a2c491872d042e0324705827b03e21c4c3dd805d122a26dc490807f05ea20cc36a8e089c17282c04a89c906ea295c0608b789c13085c3a68a0b0146027c04a89c904f607c438987bb1052017448a89b7124201fc16a8cf586be1102491c74d141602544e487e90fde01fc49189bb122e33d43718823104e1c4c70480c900b93826157843f1a7b0f944624cf5812a272436a81bd00ba1eec17d883491f702e46328daf0cd629bc65984bb097a171c5ad86e51416028404f80951392193406885c90152049c36e834706ea06dc52b8b790e5a0cbc3f483e5112e2302144c0b914fe29cc25d84bd0e9a1c9c50580a1013e02544e486890b9e1b6436e80d1015206dc0de8127051229ec3cc87eb06ea33d4396428989c6282c04a89c910421e4c2cd8a53131a263c4db89bb11f6248448b800700fe017410e81fb0512079a68fcdaf18ca32cc2e3866b0c9a1b9453f8a6f16b637fc314862b0e4e0294050809f1a7a2a1c34485bf0b9e120c06885130b8202e4093837106f6295c68f87989a7b29fc39380a50146028404f88cd1c0a170469e85bf0172120c289879906f611bc0938ccd07ca03441988a569a7b233469e4e05919a33526ffca731bfe38145434e0781a21742702c74d0e4e171c50580a5013e0254040805f141e272404285bf0906124c2468d4114c614445fe872f0ba2138410b80d11746005c23f8a570c96055c701c41f068937fe34485bf090635042e54da7918e22ea6afc2fd10693506052809f095612d46d34d378e961c42632ccb31bfe29dc37280a5013e017c031864d10be218433d8a731a6e2a1c6af86f110d2239c53d874b18ca12ac25a8d409abf029405087070bd618946af4d3790c229cc05280a111a234dc3834dff80be018c6ff885f0cf537fe3728daf1bfe2a1c700c66b1b6d37fe4688db09af7231c6d84cb39af629fc42f8cb29bcb0bf42204cb3950635ec53f86e51bca1b3c6598df991a2))) (q (q (ReplayFast.packedGroup 6 0x1ee47d7c59510553eb610087169f57133c3bd8c229f53120c2e14fa790c62d0a7d2c53f0dc53e8e23d85e89f43218c5914f9f8cba19645ce4f9d86c63dd27cdc86316553e662558dce9f2f217c5944f958c9e3e427bfc6591efd3e4e079812a9f2318146694f8f8f6a348a7c6c7c700ba269a7c5ca7514722e7a7c4c0f30bc53e1e0e086e29f0b088410e8b769f07162c36c4f81924225ca7bfc5930db13df60f887249ef70bf421d4f7986e23dde079833e9eeb0ed40fe83209ee725ec4b94f718bda17bc5814f6f86a20cba7b6c2fd06b610ea7b5c3fd06613da63b9873c9ecf14ec2904f658f6a3baa7b1c0d1067d3d862cb84f09ebf027404c86e09ebb2cbc58a867f16453d6e5358013001e00444d94007892e001c4bc415d831202b40ae813c9eb312342604f57910622145964f55926224927a9c1c11ea324244a24f4f90be2caa7a6c6591e9712542df4f4986be0d8c5544f4786c60d3c5524a4b875a292a7a2c88311022b6a7a0cf411e862c843498b129e871a0c3448b109e832ce458f867f16593cfe14887ae9e7b1afc36080129e7715e42c185169e730f9c1d9843a9e6f0a7c71b4f358b2a16445cf4f339e662a941b68a8a9e670d641ab8a889e63069c0ac4f2f96861d9c55d4f2d85ce0bac0f74f2b847e1d1a794ceb90f553c9e048857f0f66290c1504f258ef61cf2791c5830afe1202790c03f0076179278fc58309c13c7607e85e49e370fb41fe8abe9e33069c0ab4f17811a1b2278acabb169634445694f138b0e207c363c08d0d951b0e363808f0d853c4604580870d953c3e41d88430f553c3643f8f0b90f62ba2784c1ab01fd3c1e0d581009e0b1d8c3b68b3e80a3027c0284f03940229fc0384f01952a036c5624eff81f20cfa77ec87d1df721fc56d4ef9862e0b0477bc2b50f593bd650685f7142d3bce03681569de300fc01e87469dcb1eac52187e6947f07ac51f4beb84022faa73acced03122482525c35b1ae1291e29a848094871eac15d87b2947f0adc1074a3b87ce28de1a88bba94670d44111825f008e28be2fc8d42945707fc3894a1f8bde336250dc74d1815006e4fe801a942f27a450f4a1393c2286a507c9d9142d28165028a12941b27c450749ed940228324e1ca09138527064f289c0937f27444df49bd93f226f24ddc9f5137526e64ea89b8936f27744db49b393da26ca513c409184d024e4e68092935b27344d6499d9396267201cc027007100be4e2802e92e300744b84a23805639d24e3c2db1dc901460138050809b009c026404f804e013a023c097008d011604b80448093025c02440478062011a022c0310089012601880488127271c04940138026024a008c0110125003e0078092803728fc00d4a1f9456006a50dca230035285e50d801a9427291c00d4a0f9466006a506ca430035270e525801a9383289c00d49bf9426006a4deca3b003526ee51b801a9373285c00d49b7943e006a4d9ca2f003526b6507801a933b283400d40898112006a043c087003500fe01f801a807b00f400d40398072006a017c02f003525c64e1801a8117022c00d403b8076006a02ec97100b9001e4b8800692df25c44b7493592e224d203fc99d00fd26264ce8988923726b448d4909935a2422483c9ad120d26064d6898092c326b44b04913935a244a481c9b31205252e4d9894a926326cc4984911936624424dac9bb1369268e4dd89a2932726ec4c949879376261a4abc9bb12ad25264dd8948925326dc4944955936e25524a6c9b7129924b64db892c910f26f444349b59372221a494c9b5110d249e4e08886923f26fc443407f925201fa48dc92700fd017648f805c9233246402e490992360172003c909000d241e48380069207240c0034e598fd63962716c5fb1c593bbe3a78cc8974700cc5d14b79806a2de26c8c7551b2132ee01f8cba81870d740614c37883e30da73cc3811cf1389e01f8e269ccf0e047334eed86e2385a775c7510dcd35864648d609187235c4614cbd91ca32f25f2c03f17c9039e01980e68603026c18041c1813207020e1c09903850bfe04d82fe840b008c10240e580660392117c035045d08b601a822c897f00dc25f44c3806e130a260c0370981125e01284968b3302742cc4047803e011a022c01f0089166e04e859a8093007c0244e75856e39d2772c0a31dc9384e0528e12997300b465c4d2d8f0234b265bc02d196d16d605285b489c300fc27044d9807e136226ec03f09b9137e01f84de89b700fc26d44a5805a1292028c03900a116de05285b68b5f02942d745b3814a16ca2d8c0a50b61033601480cc862f028c18b431581460c5218dc0a30635076605081d883bf02840ef404d80720132027c039009d076e05081da97af00fc5eb40fd807603f207fc03b01fd092601e8248848b00f4122410180760402250c02d0941033e01480ce8633028c18c4215805608520eec0a103b9092e01e824a848f00f412344a7805a129a251c02d094512a601684a8842700ac109421180560842107c02b041d39260508e489cef00a473b43dd805a0f72774c6170bbd3b9e2ff8d429dcb0ad418c4ee3837e0d7421e4ee1830219ec76fc06f07c53b76025812e9db714cc3d84ed989ae1d1a76bc7050dfe075c3164ed58a661eaa769c1d108e13b462c3857910b53b3e42a857b10b93b36646873e9d97) (ReplayFast.packedGroup 6 0x69c1d251738d622ec28b8c6b30125448e890912303b945be33e8d44a2db453c50b516b81a245a60d88126a2cf06c421e516586260a128b1cd4513d14586407880d0125457e32289b2a2bb019c013802b05020a1416e8318a2b719f48accdab1411455e4de8df51371455617e8258a2a71fac4165151917a1b0435f84170125453e01480272031453639e8743102a09128a5c5f31a854526098812d033a07728a3c88313b945163e687aaa0a300b401380690a2a414428c51438bda334a8a0c77f09b144fe1768423227b205c049513b881e234c45f51398f6e006a89bcfc7040607ec89ac0c922671254898c48d172144be0d18644a25b15fc324512b8052009c0e580ef024d44a63229127834a10a2892c8191179448e0cf88bea24306840ee47c38f860f04449511f8fae1f54038511d896a38a288dc78f0a31446625d84bd16ed445e33e85caa22b17cc67f51138b5a145a888c47b09c1443e2d68708a21b036c551510b84022aea884c3a305720ea2883c2fd0eda20ca882c33121ce0fc4490510383420762880c41f074143fe480888515b943f643f90fb92022b7287cca6f0022003c50650f78c8a192c0c0855100e12e3e0fd8b8ea1eb00dc5ce90eaa1e70ee419150f18d7e206c46250ef91b23112876c1a301f943ae2b790e9832e2dd2873c33105aa0cca872c4ad0ba1438e11d83770501438605d8322a1bf1e340258514a1bb0044009803aa1b7075c09850d986c635c2309c6130bfa2c6a86bc2010926409a86ac09d012e13cc53050d38b561c22868c31110b1425e3519096a19f1f3445250cd8ebe2ac2865c0d11a89430604e809b218243263b190c2a18f031c08950c58182240a861c7b7106943064308a70a0b3247482c50bf8be2172a85ec76d04bd3e4e1b88f92a1770bd421d50b986ba332a85bc5750b6142d627c847b094524ae495869aa16711fc2be84d8a1631c0c38485790b6142be4c68598a15b1abc3558fb4a15702e42e150a9904a0962853c031006a28d4100825ca14b027404d8832a14702840528cb30e0942867e8820114e1427e0eb837108d54276326909b8f6a229284ad095014202943728708a133075c30c8d6aa12f32f433590910c8a073c0ab80b51895425605080a50e0d424e01b80330ba1424633586a30e05423e2cc908d80ba2642845cf751f760c945cbcb9719d9422624a87b91f59421e24790858ca616fa841c6191f1142061b1835b15f141fe1d68f7aa0fb292c591507b818e356283cc615170541de22b8342a0eb26c43fc507386ce06fc22050718f7620b2836c1f51ff940d610e872c843321fc4418b5710be08627efc7b90f763e1e48889188433220c5ab8abb150a29245038b391fbe2d541b186031f3a40d48368b431e5e08046b88a4b064a0e4457e80c701822f9c389871511c6151c24685bd16a2246448489111206251402381e704c208644148f8720df1b640c686e2a0db220c835c86316ad41a6099864aa0cf16542a3882aa0cb06f40b586dca0c712b42e550618152039a82fd043038541761b08ccaa0b7027479a5059934a1f1282bc7ab20ab226c3215053875a3db2828c5770b65411e8238642a09f165436c4f518dba1b640c481c10b2a3d42826c5f50b2e35cc0b386e0a0970ff45e75049842e3252823c1a70c9141160e0904392362512820c6e10a821b7281fc2430e8d40f611e833ca0772afc4718acc9a031dd462b43b7876e340281cc90d008a13c281bc09d01321b8a81ac3631f753e1e79a8f86a06703442f150318a9a16ba817c48f09e540b67c2872ca05717dc58f418f95322b2458a8b051fae2cea056c18f015a04fa814c1970d0e2dd2813c7510e29409600889b8a04700444f64ca7994e275a153c1e5054e0a2a810c92d01c9407e3db8712a03b02a42e7501b86222172087c021003e043c089501981e604b280bc3211eea40560f98b90a02702b42e74fdf9fbe0e3478650118c3e3e22807c21718c540363c78878a01715c42e550099eee2aaa7fdc9211ff62dd2803c493200b12ac27550038c0624845ba8f9f0b8216fc24a848d19da02fc47f5001892613ba7ffc77b18ad3ff6301892116ea3e7c2e080c5017a3fee676848911fd3fe626785e89fef133c3a34fdf9fbe3fd64418b389fbf3f7c7f9c88316ad3fc67cf8f909fdf24845ba8925120633b47cf84889fc707b41504c1f81a2307a7efc88315763f7c5518361018e0c941008fa69fbf220c7f18fde9fdb03240608ced12322e547f5c9111fd308747f3c04704b93f8e4418abb1fc62bf45258fa69fcb19346e04fe391062aec1b186031eea3eec0818a851492281c4318b431e5e08046b8871317ce1c5419283ab072212542de848d018233b402e8919172a269c48881e70f8e011c10d826115a60bc441483710dc606c42384fe1875a3b8a7efc85f16a93f7657e83e715a53f6e2e58fd98956308a7ebc0f318d718746354fd58482135c7da4fd38926170a7e8c097013609827e7c2d305ae09627e4c6031f913f364318a709f9724845ba8ced1f3e12542e24fc9924224945ba8ced1f3e12244818fc781821702244c4890b7d3d561988ea91eaa039a7e2c4930e2d3f0e3f58af485e720b441582f31e693f0614a87ac9f7f0eb47dec1b708793eee1db8fb981920c8a7dbc1a108d93ed6009800f00793ece021825e9f63)) (q (ReplayFast.packedGroup 6 0x1c448cb89c1091a1e0c28c85150b1612ac41585d10b9615cc0708d0ca3e300a40138009025a04c40ce810084a3276439c89e106920034005800904a244c68fb8a04a1cb439447f42518e7227844ec8349001a002c00491f113da09444f88ccb018e182c89883e507e610d450481111196036c6228a16a263218c4fa89d9018e1ce44f08349001a002c00491f113da09444f89207064a08044ea81fb0c16332c1de83bb02060e1c4e589c5004e00740158331065e034406d80d3042e285c140827b0e920bc4220810b241226cc32991310b8548263518c4b0bd21854255900113c9481e004800b001a47c46b489eca40b0a741d4520390fa28128fdc57b01250946006800b001247c44f689d90e72040c1c389e10692009c0158611037e47ec1978441042e0bc413d89b904a248060638116a3f73e44004800b001a276439c89e107ce26dc1f98a0907ca0d2432691fb1996193c50b83ab13661adc1d086430f5223128ffc67f1dcd47f639c89e113b20194006800b00120f941f383f3136e282446388bd117e1adc35f86c1188f3cc46238092a3f7276406d85f90e7227840df83491b8943d61dd90f4a3f304440d88702a3ef0efc66551f18e722784004800b001a217c50283bf13b20d2466551e58f6e224a6f6c6091bd91ce6006800b00121ce450091e523b1475631291d4a01b23a480651db8f2245925f4c0c704022fa28ddc2450e7d1ce64ec91bb1412476c006800b00121ce48f891f590f628128f9c1fd173947c6006800b001226e463b838d10f608043b3834f064a0c848bb91ef82d210c44e5801d05660f244b3891d0a8e1c528f6c40101ae0cc28f5c4910a8213aa8f4c37b21b5479e01680270b5a185428c47398e7247968dd91e190f6282239cc9d923b600340058009140a1ce48f089be89d3045c274859aa3c30e34218834f018e332c19282af23bf031c30589cb003a35a42e1816d0a8a47761e4890912c93e3e3af8c7790c627d239cc00d001600241bd91e1003646ec50491dd13e2476c1e789d9069e219c4e580650052009c00e802b23be049c09681b1039617ac39c82f108a60c1c1d1809310c605642b1853313ea1d7c63b82811f1e26f43cb87eb18c61cac30e89e90d1212ec8f1cba30b9d3e3e3c1881313ca3e3c3d54c7785e200b4013800d00160024135824b10261eac3da88350b16165c4e084cd0a251ce6006800b0012478400d89f123b60f3c4ec8065004e01a4015827b050a085c19783e507460e840ac82e30126092c299878310261ce44f285b718ee16228f0d1db079e009c005802b06264594654827b0efa102c1254ca991c632a28efc37b23ba27c48ed83cf13b20d3c032802d004e0034005800900560344198833307ca085c1d183a104f6068c16d831302020564049801b0d6a14cc321864d0c06477c0d8811d0dc6162c2cb89c1099614428efc3cf112e11aa8eed1db079e00a4013800911ca075c86d846b024e18642068100a3b746ec8e3d1c713b9476642f8a04a3ab0dfc86d51cb892644528e3c8831411436e014802721b546ee8dd91cb238e103c20b84190126002c79351c7a3aa472c8dd91d90d7a1aec04991c7053a0ea432087b28a3f11dc28f51c78012002c00691c6a3b30024005800d238a28128ebc29d012547568dd91cb119a002c45e840f082e10647938092a3a72fd42605151919a45428e5d1bb239547462278702a39f038c2e751cd87421eb41d587b51125472e0058009001a231445d840f119a471e4ee91bd90fe28128ddc00d001600248dd8419237a285c36088bf119a28148e2800d0016002443f89b71b3f054c6cf51bd93b246f48dd51c182a619126cec1531b3a191a8dfc049022546f6006800b001246f44f6834f08320194014802700d246fc4e881cb238222fc35986bd0356049c1bd89b9238e281443189f50cee1d9c100871306421ed48e4c3ab1149471e004800d001647128e0c1cb0b8e1064453800d0016002446c88cd116627c477a8a052382173c06881af10fe26dc0a991c590fa26ca8e0c1cb069e0614218800d0016002433f86871366470406881af02a6470e43f89dca383272c4e290e723820cc28dfc00d001600248de89ed069e10640c288a70862272c4e285ff01b6439c19891bf117e236446689f1140a350c34391c1923625ac43f8404a37f19f477351bd88320034005800911a622fc33e86b30d8206ac0d089f113d246f451789bea37b00a4013837f024d43ce06390f2a377206489e5185805a009c006800b00121d243aa9184a373103c8dbc3cf074146d61708316a36719f44624fbf87d63efa8b1c0d101e6458a8d8c365199546be32685c098db1fc463651ad8fe21a5c45851ab8be217028d4c44102ca10ea8d3c8cb1175469617a8ea91065468e29f85410b7d46868cf843d02ce058c2e0519f82da05a42e0519d8c3a178a8cdc21700ce009c01582cb043e08ac18c89d513f21e0c13f5199906610dc371519785ea3aa441650b783ae1c0c3828623216d465633f8d72a32720740495191846e10441a1518f87ce27728c6c2031245462e14e87aca3130b943d9410d8362034401480270bd6043409489d0a30f0fcc19751858a2627028c1c201230316f4192517f864a1c3c2e2517d83ae11ba8b2c027005645928bdc5ad0a3145e626789f8a2ef1d9c3735175835a) (q (ReplayFast.packedGroup 6 0x27841a489c5001a002c00e800912920f941f783f123fa22fc46289ed11921fa48c9801b137a3e3c1908e5d1f723cd441688330562416a79ac6031396271400e843705f63cd47e486e10ade1caa4a4c5c702c227c412889d90e7227841a489cb003a0cc41908323087a10ec08682a9015206dc7cf892f01cd04360b089f10e7227844ec8349087a06dc21d85c704a22744014802701a2043409481270c3e18741c289e5049a3f1c073892f06420cbc4a482a903c634d410251fb8e72058403281dd0b8e27c412889d113b227841a489cb00ce0034005801d001228141f183bf227a47ec2f5861d13ca196c7e3889306423ee4198843d056206dc2df80e7091e2e7449751fb8e72278412889d113b20d24014802723e736940944c4786920cc20b0c06700ca1ce462383e323f62824004800d0016058450b86ad04a2274490a913d23e5464e40d9192a27b1ce44f089d9001a002c00483e507ce26dc1d0913d1189485630c8029004e07340788128a3e7276439c89e106920024005800d188e281412889d102c2285c6d283bf0c3200a401391f2a3f71ce44f08009001600346238a05077e09444e88161142e18644ec83490052009c1f9833101a247ca623cc4714120024006800b02c2285c8fd86a3110226ca8fdc73913c227646238a0907e60d246d291faa427217c500521185c61eb28fdc25113a20024006800b02c2285c30c85e2a27f0a743d9504385da10b2623c25113a20024006800b02c2285c30c86ad119622ec45f8c4705da410c89f811b01e247ec383513f8c32273401480270252179c0e68bd6a087276412889d1001200340058161142e186439c89e1069200a40138da5025905860b0885f2085311e39c89e113b20194006800b00120f941f388bf117a26dc35886b30d4e311a5dbc29d176d410e0b0904314122344006800b0012281443f887d136e26cc35388bb227e22fa821c00d0016002412889d102c2189439c806700ca410c50283e304a227444ec873913c20fcc1df920f869200a40138d1723e7459c094504390be058280ac3ef043e0cba63bc3bf087505864ec85c70d9e09444e8873913c20d24006800b001227b40b0862313ca410c50491f31f72483480a83ef1d1211040e189411286244463b520d86920fc4817c0e30661405639c89e113b20d24006800b001227b42f885c704a227440b08623208628248f98fb913ca272c4e2902f121e2dd425885cb0ba2159c07084eb09e2124c2478485008a27d480a8321077e482e4318a04a02b272c4e2801d03fb07f480a502f8e7227844ec8349001a002c00489ed0be2171c12889d102c2188c8218a0923e63ee44f289cb138a007463b890d1222248425885cb0ba2159c07084eb091e121448c88ff077607dc1904fb9877a3ee263bc5f113960034005801d001240bc1df83bb140a2e7424785c3063e1c5463b51f393ca00343a487590ed627e44fe88070e7a1364358918f91aa22ea817c5f106460c8406089cb138a00748c788ff03e607dc022902ea31f272c00e8485095a16fc27584ef0a8247cc02250e5938a007419681e321c9094e1788217004e00ac3a4825304fe2752821c25113a2058431189e5001a002c00489ed0be22764367873913c20d244e589c507e60cc48d080e3240e463c21e843b03863a24821518f93b217c439c89e10692481c004800b001a0fcc8d0833101c621ec50289cb138a00741dd918f16ea2e7424785c3063e218c4fa92098eca2f9a903c69723e312c42e5518f8e7227841dd8009001600344ec83490be20fcc8d0833101c621ec50280e1065e09444e589c5003a3a247548225088222c40e185c9127e25044318b95173a27d4244876523d540be5ce91a3205d45ee0d8812899fb0d241f38cfca27b0b9c89e4d1793b2171c39c89e106920034005800901a204040d1833103520f9c5e4c3a3136d0586006800b001227642e3825113a21ce44f0834900ce0194014802702c227d44318a0507c60efc5e4812901a204040d1833103520e8c8c74bc984a2274439c89e113b20d24032800d001600240d881cd087a0f941f383f3136e28241d183a102b21a9c46288bf05ce1bdc765809282c31ce412889d10b8e47c41c2800d001600244f6870b10ca22245e489d90e7227841a489cb138a00740b08321064a33dc1dd83bd01821c5424a848d123a24644ad89031a2e124c4f24d1793b21ce44f0834900ce009c006800b001200ac686801b1a2e162c8d2828d03ce085c11489f90f061cfc13f82e10631345e0168027001a002c00485110a3212ac3c189bd045238625e4c00d001600247c7876513fa34344e041618be207ec101824d0d9e09444e589c5003a05844fe8d0d13ca124c5e48cdd0b86152406480c11232244448180451a2d343601680270f2645ea0b0c9d90e7227841a485f103f6080c4e589c5001a002c00e80091a1a26f45fe92070e22465c24a848d1b7e0fc44928b7512062e740608fc701c20584057520783f6080c4e589c5003a1c3c3dc85bf0b8603240608909123226544818667097618cc2e54d0d8be207ec101824d04a2272c4e2800d001600740048d0d0e1e1ee42df85c3019203044848919132a24444818667008a22043198d171412172c4e08811095633c2686c73913c227641a485f1139627140168027001a002c00e800919ba) (ReplayFast.packedGroup 6 0x1ce4033806502023c1c0d48d17242a22fa399c06700ca07740cf819b242e448a0a0c009001a002c129873913c205844f889ed13b204344f485f706921d145e487c51396271400e8fb90e660ccc2e785d1028240a47c79185018216fc872848f21ea0c82399c10d13d20024006800b04a626dc39c89e102c227c44f689d90bee0d243a28bc907ca1f14906825113a2272c4e280650052009c00e80d1065a04a439981b103ba066c71086dd07462dd41d591211f3d2f264ec816104a2274439c89e1069201940148027066203445e481288f8b276412889d10e7227841a48029004e0fbc74490e7088203448bd474593b204344f4816113e20034005800913da1ce44f0834904a227443a2824d070a1f1480a873913c227641a4810d13d205844f885f71a3e3ee490689cb138a00745ba8fc91f3e2e7410d91a3065e0ccc39986d88f8b17dc01480270d0e38848b58d448e8b04340b0862913b227a44f8800d001600244f685f70e7227841a48253136e27543e283ef1d120cbc21d82170456466c1df89f9140a1d1433e8dd28f8b275439c89e113b20d2408689e902c227c4006800b001227b42fb8fb90c52483412989b700ce009c01587c506620cbc07082171b72480c0f18229064227e41d583bf0f06281413f87450cfa374c4e3831908420e823a2c7830b9612ac8d287450846464a901c5f71396271400e8fc90d0e172c88c8d0b896e342c1174db987760c844d1c2a908751f1608681610c52138c39c89e113b20d244f489f1001a002c00489ed0bee3ee490682531396271400e83e50282038419687330b9612ac8d289bd223212f45ba890b1272261c4d1813d0f8a36e445e51f38642079c1dd828c9b7300b4013802b0fd239743a487530e9a144c4fe89f5106e1c923e2c9f1001a002c00489ed0bee27842e584bb097a36e450288f9077e196c4108321112616fc0fd81f70a8e1f126dcc5f7114e2224493864f0c7236e42df51a593e200b4013800d001601a400487830a26162c36c865b0c9e28144d991a50d7a1aec8c98093237b08e43a251a5918a374c40d85b28e670f9433e85c90e66398c4fc47339cc21cca0a0c73913c227641a4810d13d205844f885f71f7248344e589c5003a0ccc2e785d10cfe40a43438939124a05045fa8f35230a16fc23a8b79098146164e5801d0da63e7c1dd91219a0e0c827c7c5f7139600741918f8f0b813cd606080ae979306c40ee819f1293066c5e444ed877a06f421e425384a61ce40338065071a0f644f083ad13b20f9c08689e904a2483c4e84253801a002c004825310be46f2129c73913c227641a483ad064204344f483e7065e078c10b920d1f7205844f885ed13962714013800d00160074004802b13da18a421d82f105523a241278fc913aa1a1c13f85cb0f0612f44de410d8e7227844ec810d13ba0f9c1d68cfd03622522086c9d9001a002c004825113a2448430f85eb0e7227840b089f104a618744f284ed034a069c0cd81531366193c2df849313ea04341f98a09117e23144318d9a821b09444e891210c3e1ce40b0825301e217ac4ec89e1069227c47e38029004e049c1c2824d1f7218744f281850b8e0cc4086832e89db1ce44f089d9069209444e8816104a603c4006800b0012448430f85eb13e23ee430e89e5030a171c01480271e6a0f940d68423033e0cc41978a09024e0e14440824d136619143268fc7021b04341dd84ec9e6b094c39c89e113b2019c03283a307560f8c8c283f314121b0479a88bea30b1ce4128816104a627844ec834913e20c8c0608321030a171c4e5801d17920cc421d81b101ce0aa40868f9f125d3cd639c825113a2058412980f113c227641a4800d00160024890861f13da27c47dc808f00d218742d789e5030a1b0446288c9035e1fa4408801b036226f426d91850b2e2f242218e5d234a3cd2890c73904a227440b0825301e20194014802722412f2639c89e113b20d24006800b001210f467e83ab1791448609491210bc5094e39c89e113b2094c50483f302c227c403281dd0b8e09444e883490052009c006800b001247cc4f686031f720cc419780d10252049c30e838513ca093443d8a0510c627d4249876517ce170c18f8203018210f40db84eca3e71ce44f089d904a628241f9816100ca077412889d1069200a4013861f23e547ee3be873e9f1f0eec7cf425384a60024006800b0d6e26cc7c78a0110be480a7c7c73902c227c4004800d0016094c35b89b30cfa01940ee825113a2193c30186d90b1647ec4f28d8513fa3e3c90152178746485646383e2a3fb0d2468951fb805a00a4013861d025244f62ee85109f1f1ce44f0816104a61afc049806503ba23248b08e0f117a27741f283ad1291094e8fd873902c201940ee8f8f075644f4909873913c20ef41dd825113a205844f889d90692272c0148027003a219c30191fd06620cbc06882530252049c30e838513ca09342f484ab10c627d424984eb09de164c7c38044a3fb219c2e3816113e209444e889d90e7227841a489cb0052009c00e860306620cbc22080d1036e04a4093861d070a279412684ed000203047e385c3064a196424989819232244e4a5820489db272c4e2801d01ce24bc4998f9f173a244c4c085931efe123c244804511fe13b4114856f09853e3e4ec91fb0e72058403281dd13e2))))) (q (q (q (ReplayFast.packedGroup 6 0x405443c8e7910be18944f28a0513e2489e24992258cb616fa911d131140248760058009001a217c8fa51c58a66200c3d55015919e40526cec02700560a0410b811f13ea0434006800b0012006c8ae8c631b39469608f89f5001a002400590e3137a1e443ca801b13ca45666c891d8a1c70434013802b0f02438a898d1c5226227c41b289d1068e043490e91a5021a44ac006800b00124564502887d10fe21ec4d989b714120e848ebcb5923ad4566086922101e6458c4f4867d0d124562910c33f021948761b289d1068e00340058009243a281490fc3cf13ba04344418a091b56105419f867d22c548761d5811f13ea043403380651112196c1f08893081221ec3db8a09242327f48afc8d7178144c64338347001a002c004915f13fa48444de835f2262284a90dc0f30c3217928b4c10d0052009c1f2833b22d210fa908c347021a009c015921113c20da44ea877d04760a02908c34706c627543be9164a2bf0d1c086800d001600248af89f9242238cc90d52119042471c908521b86c626e290cc10d06821d1c06884ab09ae17444f45211868e04340338027005627841b489d5239b08ec719921504f5457e8af91c586be27828afc867068e00340058009226336cc1b289be9b670434013909921b6188c6d949cd8c46436a08fc00d0016002443089ed021a009c08f860b0c0617c44e889f1142e42644e689e0823f0034005800910c6281408f91e0a247190c39cc5870f55047e005800d0012218c50289cd1426047c898810d0e7221fc4db912322be024c7768cd3137d457e004800d0016218c502913116b24712891c81905c647324e6c11f22620034005800910c62814033806508620f8c4e68a0910fe26dc43e83a3074226cc0a982e301262d6640b86bb11891ce608f91310012002c0068863140a0434016802b0c9a196c32a89f113661a9c46287390c8a190c17581a30f460cfc408872504da091a4e6c863001a002c00491f4823f0024005800d10c628148f09131021a0cf41a38345001a002c004886113da218c502811f01e626fc063860b028226cc35b88bf224623648fb89e08e7344c446289cd00ce019403486450e722d62891d131118a0034005800910c6281403280690cf621fc39c89b6823f0034005800910c227b4891801b2262043419e9211137a0d14068802d004e27a42f885d10b9e12ac25a867d138223143f4915f01fe0dc408f837513c214444dc858b220d457e006800b001221844f685f110c6281408680ef034626fc0638cd3028219348af5211a26204341a280d1001a002c004886113da48444f485f10ba212ac90bc8110e8d4846898810d068a03ec8c987470bba2312898c3e5001a002c004886113da218c5029123003644c490889e106be0efc90b8f7b1371485e0339215021a009c015915d066e09fa90ac2df06314846006800b0012218c502810d241f10542048f0ca2630f94006800b0012043489891a5142544c6006800b001221844f68863140a448c00d835f077e10ec21e82fd036227543bb878d137a27948988a17241e47dc4df520f821a00a401380f3241d44c6006800b001221844f686072246006c4318a05077e0d7c21d82fd13aa10f40d8810d0052009c25a85d101a244c44e8920f86ea049a898c00d0016002443089ed06be218c8985171848e0bac9085123a2e227a4006800b001221844f685f1224626f4015802d0f961c943c389e519b219f44318a05021a21ec43f8a09136e480e20f91e9918a20ec45f51c7821a469620a8409238d466e1b8918581e631828bdc0f30c32312a8b8c009001600344318a05021a21f443f887b136626dc50486b7100245ae20f88c4a24700b401587710f961c92890c425084e024a87ac2e9048d43961758246a02b234c8ae4f8f81a2318268cc9e1001a002c00489b910ce043410b8f8f07ca34627c7c10d067a0d14079838a9a33107c4ee83ad1a3233da783c8d71de936ce4f28029004e27a43168629096a075c6d985d09deb105445e4d9d882a2822675c5eb001a002c00489e91dea17fc8f489d09793253c116494985aa25224ecc1e306412526167843a8f8b06fc6a687458dc6159c2cd4739902e20646ce80928e6720a42214251836233aa0b0c6b122e1050632a85c0821b04344ec873913c2050450483f31791043608687c50e7227844ec814114120fcc0b0825113a20d240328029004e0cc40688127036225240ee410d8bd604344f4816113e2050450486890e7227844ec83f306923c1c439838511620cbc3f485cb0e8a12ac394873313f209dc3a04f078282282439c89e113b20fcc68bc34919191f1639c89e113b2050450483f30692323468b819f04a227440138029035204a42f58127011a1ce44f08161021a27a44ec814114120fcc4f886890692019c3e2831504ee22c419785cb0fd21ca4255874113f11f1668b819f04a227440138029035204a43e281269a2f1ce40b0810d028209444e880650052009c00481dd020210b4094812705be0ba43e2c73310e61d1608681610c511cce2f5810d13d205844f8814114121a2439c89e113b20fcc12889d10692009c006800b001200ac313838504fe1e0c4de88b1065e1ca42e542538b2e20ca0a0c73902c20024006800b04a626dc0a0873304a2274401480270e8a04a443981268e8b0504004810d13d2) (ReplayFast.packedGroup 6 0x279608691a5021a00b40138009067e0cf407f85dd0d56144404986ed05ba11ba4e6c6f9023a04348958d9d139a27926cec10d082a36ac466833d117a0bac91449e593e204740868a09236a0cfc06880f324711be608e811f13ea04340148027001a002c00489e51b3a27b4249915913d216fc37c89f10c5245e432d89d1140a04b406891631cbe456a37cc11f13ea2794249800d001600246ce89ed0df245644f485bf0c9a04740868029004e45246d981d713f2049c06891630cfa470c5028dab141248ec4d9921f021a44ac0328009213e055c32251c3823a27943a491cd2386427e08f810d081238cc84f88ed0f414736444811f13ea124c0058009001a0474086806700ca0f842048e331aba26e28a4c11f13ea2794249800d001600248a451c785421eb2802d0050bbd37b60638deca2b32794006800b001204348ac833f01e626fc8bcc11f13ea45a62498cfea2b3471c08e50e38caa16fa6cec6f913ca04740058009001a36744dc811f13ea1d2467346f993ca047408f89f5001a002c00486f91402124c87189f123aa452667f89bea1c7047c4fa84930012002c006885f244a28126cec11f13ea0034005800921c6476c4de915900351be64f2811d023e27d40868027001a002c004802b0eca1be44ea8281046e08ec8b28217137a006c6318e191b3a282425a872d067e285c3f480fb01261afc46246f98df22792890c58b05e2215a649c4870e291be608f89f50eca486208ec11d22d2279208ec9e1001a002c004914913da473408e915d137204348bc8a09244227a437c84ab0ba2324c06889f9067e133489046f9801a002c004801b05fa047c4fa875f005a009c03485130a2a162c41a91070f6a1fa491e91210b661be445e523d821a019c00580910af215d446287af083e0a82910c00d0016002400d82fd005a009c03492210a2614542c586150c3a441c4f885b3137e1fa483985791a79488608f89f5021a003400580090956132c2679121137a0cf410b8e18a2f32784006800b001245244f691cd023a006c8ae89b9023e27d491e84ab2442373c8bc8a16a47b00b401385130b16441c3f487eb0e7a27e2910c00d0016002408e801b023e27d408684ab1b9e17444fc80d1099a0cfc8c9923ca3cf162c289411d823a27744f0800b001200341d6811f13ea44c408691691382479c91e833f067a292c19189d5018e08dc91089d0a47b27744f0800b001200341d691cd229227b408f89f52262009c01583e521b22754142923785e210ea890d1210219479e8e6800d001600248a489ed005a009c2d185130956132c26689e9192626f208ed1cd005a009c006800b0012047450b91691382479c4f892372326168c2658512a46f2784898810d246e0cfa8c9c10d083a106c0495169a39a00340058009229227b44f0811f13ea0434013802b0eca124c90c89d5050208ec14289bd05e22f9c2e180c7063e27448b49192823b002c004800d005647348a489ed023e27d40868027023a27943b2921913aa0a0411d89bd096a324a08ec00d001600248a489ed239a043408e84ab0ba2324c06889f9067e0d0412184cd083a024a08ec00d001600244f685c7021a00b401480270a2614542d685a30c5604744f8812701a203bc8b18e5f012619f4504880f08362312649c11f13ea04342e88e1901a2324a91dc6930b9d48e672f89e8a46f0434006800b001203440798ddd137d48d60df8110a44303bc049521d911616fa8e6d131001a002c0048749023e27d44f089c5003a47344fe921d13aa1e4c3be89e5137a124c3888be7056207ec2e180c1018e032491085430a9212242798b95121a0112910c9cb138a00745ce8ced121e2e5402284af09dd48763a4811f13ea00340058009040248644e0877b137a409c24a8fed891a047c4fa82011396271400e83251a3e031c7f65219823e339c4fa51cda2620034005800922921d2408f89f513c2043441091cd13721e6410082fd149609644db8217067a107420d8093102648628e6c821226200340058009229227b43a4811f021a47344de8797243a488419e9233823e27d40868009042e08dc3968c630fd22824462867d0356458c04986bf1e1148760068009001620848e689bd023e27d44f0810d00ce00a4013802b07ca485413d82170676318c504841f13ba0eb4665843d13a206c473951cd821a019c013802b23994526006800b001247648a489f123c223448e18161821a107c45e833d117e0bac0b0514980160024006811f13ea1b3c90e89d12446452431389e913ca124c42f8a05245f196c70d521da43a282408689e12262031c0df922f067e034408852319e1222fa917c10d07ca107c7f089dca29301940148027229148b646488bea45719fc2e7411d821a019408e81dd033e0cfa46fc00d0016002446f88d323c22812911c10d0c3e453a8daca09021a46962049146a327043419f80d101e636ec4f4513180160024006834722622804086922314124694509841511a60cfc8c989bf06c2275491581ab117d464e08683470016003400491a51426105419e88d3225648ac45e90e58016464c8725161821a44ac20a833f11a6019c43c811d117a11bc8b091b4a45704341a3800b001a00248d28a13082a0cf44698237117e22f4914c587012546960058009001a0d1c08f89f506b60d744ea89d1234a)) (q (ReplayFast.packedGroup 6 0x1944f8802b13aa0ddc03389c11a1a1e548ae88df10f10196086800d0016002430285ed13a2285c1bc92228057047c4fa800d00160024015885f140a019443d8a0917d605844db40678bd60434006800b001218242f7916d13a1019646891e080570434006800b00121cda00ec06714120024006800b023e27d4086802b003a27441ba89b904020dc44f0837913da33dc4db811d13f2019419b919310261d1c39f84cd0afa3cc43d0406580120034005811f13ea0434015801d13a20dd44dc820106e227841bc89ed19ee26dc08e89f900ca01a43da8ec91a3227f40494d19902a462a4fec10d003a27440068009001644c4015837113c20de44f6811f13ea0dd44dc820119ee26dc0a98d33074501a608f917713e90196004800d0016047c4fa810d005600744e88375137208041b889e106f227b4898876719ee26dc08e89f900ce282403280691a320e8c0ac808f01de14dc1a2821704b20bf44fe87ff1e631eac3e691f49a330024006800b021a00ac00e89d12262047c4fa837513720804699406780120034005811f13ea0434015801d13a20dd44dc820106e227841bc89ed19ee26dc08e89f900ce019420f8d1913fa201c61288c511920f8c8808c5d1e62069c086841f23ad3466004800d0016047c4fa810d005600744e88375137208041b889e106f227b4898876719ee26dc20f811d13f20bf412c82171a3220443a3834513d2231425580d10cfa174a84fc3e51a95422e46488bc9867232c45e49dd878a0c824e5c7cd0ffe1eaa4e2c1a301fd007608f89f5005644c4086800d00160024063801d14260dbc6ac89b8803b031c08f89f522624144063811f13ea44c46ac801c83731fa4619401d823a27e489889d5018e047c4fa89cb005a009c006800b003a00241928fb903f6170c24a8493091a2e744e0908b121e1e0c50b8049099e045c28a81bf0c2a27c208ec009001a002c086802b13ba04744f08375137e047c4fa9131049a031c8288ccb075a26dc7dc91f70372285c2e085c30012002c0068a05021a047c4fa89cb003a12542498b9d1212243c4ca8049022e06fc4f8866711022824356841f119622fa0dcc11f13ea44c408e89e100160024006810d005627741bb89ed06ea26fc06390510e9a09344e589c5003a2ff42e184950926123419281fb21160ef48d080c30372438422180d911fe0b445ba508b9396271400e8ced173a2e5448780d5237d41461dd82030651405625a8c649fdb136c2f44eb181a20d126d9ceb10a21322664484069b3b036434a85ce9b131a9c8c749e585ee07fc12c49dd821a00340058009137200ac89889dd14021cde1bc873693bb047c4fa800d001600244dc82010ea204744f0913122ee409c90c85471fd91cde4df80c70df3047c6ac89f4823b047c4fa802b22620434006800b001210c41b9837106de27b44df89b90e9a08048bb86f9142e1cdc08e8a08939b03ec1a24737821a047c4fa800d0016002420a87370d6e273239bc10d082a047c4fa8201204e151c006800b00121cdc50287b724211cde08f89f50402409c08689cb138a019400e80091b56454479887e9144e1cac81a89dd08ea422a37cc11f13ea00340058009005604341b989ed22620dbc4dc917704021d341b885c70df2282439b89b3110a0c8443e91ef06491cde0868415023e27d4006800b00121cdc35e89cd9b5622fc50288d722711cde0868415001a002c00489b901fe0d1410b90e50e5a096445e882511ae27f237cc11f13ea00340058009005604341b989ed08620dc44df836f137208048bb811da26221ec44183210566477a015c11d021a003400580090df200ac5048415067e0cf44e689e513da1cdc6c488bd117e06ac8724d89842e043420a811f13ea00b4013800d001601a400488d711b236244de82471c3202442558d9c9b1341444f8810d005a009c03482431b12231439d881b1b3b16cc2894d8981a200340058009035617646ce80928e6f0474086802b14121054006800b00121be44e689e5067e034419e811f1b12235c46c879913e2090c39b88c50356024c8788d9d8d7627a491589b29b130474086802b1412105400586f9139a279419e8d9d13fa1dec6c44d9d821a105419e811f10421e6439b88bc93cb002c0868415067a234c4f2877f1b13091c17588bc93cb234c0868415067e00248b088790c3648c24e6c10d023a00ac5048415067e1be400489cd14021e5480a8e791cae48c24e6c00d0012002c08e810d0056282420a8e33137a1be44f2801b067a273419f49e58f2645924e6c11f13ea1d34919402b90f60474898811f13ea00340058009140a367450489e5139a26fc015907b137100ae08f89f5021a009c006800b001200ac14091650476085c00d8c6313792796909811d1b3a2824898810d139a27944f88db3234a01940ed8d9d001a002400589bf021a0cf484f8d8913b9427e03383cf074211ac23382e311c609ac18b4d898432332c1358d889b6704746ce8a09021a104c19f80d101f648e26cec10d082a36ac6ce81ab067d279608e88e52262273408f89f500160024006810d13ca104c0e7833d08d611bc1d5826b1ae226e24f2c009023a1be408689e50c2a03fc630914693cb0474472800d0012002c4df86f9226204344f28db3067e034406391af23f136ce472810d0822024c2d08de70dfd) (ReplayFast.packedGroup 6 0x40743f588b1032640b248ac91523f1488e39380a5013e02143a487592426298a90fc68914de020404180850d263d6c050867d014a380438051f994e647e4537868914e647e453785f70b8e229c0428081243d47e68fc9094a43f1b2c90f52218c8a3d6a90fc083010202142e58d4109060f742df864f2433190c7ad51f990ce1d348fc52138a2e444428c521189c211fc3d551f9a422297c38580a50142027c43d8a83021223843808a7b0cfa1fac6e788b1095612d46a083f314c6120c28b871503f647e2908c8e51b6d47e6393870b141602940508095021223843808a7b0f3219f43f58c631b9e093445889d1097a0fd403f8953045947d63ea849d0f56161424051f3862621528adc77722b547be1eb8b8883eb0ccc07080db065e064c39684b51d52446449081f5121a3f9a8f0c6071a69416632d85bf1f8e032482c8892a1eb0d0487a833ea3bf0a7c3d851db921626c25dac7a3058a2ed471b51d78842475640c88c4a39b0f340a681828bfb17f466c51c38d72054432251bf8abe060403851b582de05628d2c77d232708e439f518f883222fa8bcc8cd22db20748b2c4171179458e52b8011001e004c507516191c60c4c42e515d95f62b9c7088ad0a2b71df43f351598b5a23b43845151804a008c38b514f86be0efc39b8fc7064248747dc905985621be42a39058a25b44b432251498bda44aa8a3ca4f0022004c00789bea26f0d2419751318b2a196446f512b837a197436e4e4b97762c5a6b0c3ab07ca028c04f8d6091730f94051809f00c2017c3da88a50756335445c83d91ac30c84222841503e2080452b8a531c960cba45cc39b0732191445c87ac9a63232c6984ccf9ac2333a87bc2fb173d277610189dca1b711d42e549578bd60d1c12684e321e2293c30e837514ce255c52b4e358e16028c04f90db21ee29dc3a68e19042e09fc39581f114461fa471a8712a1ef0d1c2f5881118ae1cfc62f8a67042e295c19783e5222e231286dc4ab21b629dc408873ca1b7027c05284ab0a26120c051874d0e2a07c413f82170e5a1fa486d4009801243da856c0092159437600490dca23f002488f4fd580123f527dac0091f693cde0048f36811300240444f1180123c42794c0091e51021e00480868077002401d408b8012022a01ec00900793c860048f20807f002401f4ef180123bc2638c00918e138960048e249c6f002471b4eb980123ae2624c0091891304e0048c12975300245d44071801201c25d3c009174d2e260048b88975f00245d74957a41a17ac505809513921d243c1879314ee29ec5fe912b097636fc1f783e716ea255c4da864f245616fc7e3832d1a1a47cc88c512b97fa4834505809513921cac2e88e190fde0cb41148db92005436e2f5834710c629cc12684e31112229c50580950102272404290db119623345378a5f21e2293c30e837514ce295c5fe84bb241a36fc1f283ef07ce231403f891f0c621b12878c0951392439606381bf20a2045c7f8890f0091436e0418081010a22ec45e83e521b6299c30a86b70c3a29bc7ad8f95149d436e2f5834710ce282c04a89c90b8e2ff403484bb0c560dd46df8a569b2b07dc5ce4069a12a17c466a80a50142027c0418081010a188c52780c719a6170c32684831a621c140348f5b0cfa03542e590e51a5529ae2558a6b1a6229bc32d8a830cba17c466a8a0b014a027c04a89c921d2170c531848308ea1444289874921b617c466a8a6b1a62171c433862b0b8629bc32d86590cba229c04a808100be2724053832506460abc1d5891d00ba25e424b8d5914a6247c1c683ad02ae297c322837b1b2943a62e085c30c9a124c53990e914d634c4537865b1e0534c605280a11a6143a60a08f0390c62a0a372c06300c2017c7818f31010a02040418f5b0dca19f42f585c7014a027c3168a4f018e173c06a90e51f533ea428950e5818e3354505809513921d246b486570b86436e19183ab114a218c3da8a7320331be43894f318cfa17ac6a94e43830205d41d24d0da26e1702675c7830e852e3e2a7853694130afc18c4a0182e6055a4fec2b90f6127e63f4874693eb0adc15049d5801227524f8c17708d927a61a7832093c3159c87449d58fd21fac77889bc93a31a641fb88b091bf1a2436c4737877e224a37cc495091a2e3a128c009007a00fc3a4874d137a05863ff8740823f2ff425d852308f104762e8856f0b9d04361108fcf0e59024e06c85cf031a0442034c5cf04a20442033c1ff03ea2e42032c36f081238ca016d05119d900ae1b28ccb111e0d9406380290b86123424a8ccb064a467c101890912322654481866701aa18dc057402983f60c92013c415003b0dbc1a1400d8f9a214a005c79110f1002600e85eb001a002c004802b068e009c500802913a2019c03289c113e2436c4f0835b13aa34343ca915c805300a42f989e88053009c50083470bd600340058009244626fc033806506c20d744e089f113aa390c5094027868e17ac0868029004e0034005800906be0d8c1b28a1313aa274480c8cea805700742f5810d005a00a4013800d0016002401589ed0c0e182c30185f1138227444f88a1701e604a403489f9099e179c376851080d3047c4fa800d0016002401589ed003a182c4e8810d0bd617c450b914f06ea26e410086f90b76409a015c01d0bd60434006800b0012))) (q (q (ReplayFast.packedGroup 6 0x2140158a831bf219547ad86630cca19346988a4f0be6171c36780a5014202544e4887b10fe222c5438a5b11aa1a9c46c88d114f61c0452f8a7f0c5a0dac27190e9118a1fa44088a770ea62ff4416882b05f6423a926c36b23ed43a61f2841f179e295a6fccd311aaa293a698ca671a6237e453f4ecd8f6a1eaa6fcc02b150637e47664daf805636da698ca4f00562a0c6988daf10f62a1c46c91f714bd36be0158a831d3637aa698c365149d23762b38573105500ae6da802b11c2237453f88cb014236bc05292570cfa1c046988a670c32293c385889524b23cc61d591b09a6300ac0508daf014a237453f88cb11c2495c33e87010bd62a1c4318a7b0d2e1a644728a5f0d9e34c492c83ab06be3cc408188ad24c13cc601588dd14fe232c4318d3124b20eac92d4d31912a00aa5c8c3f3179d01a629a86428057217c53f80690f6a42545c88a730056299c30a8cdd14c5334602481168057217c53f80690f6a42542f586cf141602544e4886314e61f3453d875f19ba1c443898a631a1a188c0158a4e97231f4c0344b678eee2d9a372c2fd088501a66a78b9110ce02940508daf0e0a19f484a85eb013e34c474d88631afe01a43728f3114c6173c66c90e901a229dc05c881124ca049a5c8c863150e36bc45283ab014a0284382867d014629cc66892630d46299c6a280d1172221643f487ff116229dc1f2872d042e0cb49264b91a12a02940508daf0e0a19f45398b910926298c311925a972329ec2f58a731a8a034450580a1013e02544e485bf0b8646c40b580b90182293c0938623068e298c831832119ba080c0fd87b9172149963a3873d04da1e82931d0951b5e22941d580a501421c1404080850d9a186492dd1b1149d49666d78a7301060204042925b1eb6496433e88a511c2495a92ccdaf150e029405087010e0a17ac47092570d264964533525b9b5e2a1c5398a0b012a020c04089c9010a496c45286e911c2239453d8a5f0c8a190c3af853506be220c52d8155135a078414f87ad0742207c1f2842d048207bc0f88db91f721c4c38a83250f7212345cb52619416025421d843d23420bd482f5257950e495c6da525b814a028492d87009b5f19ac6d7525f98be294a92ecfe30f59496e351825d14cd495e4728a5f14f61d7c92b85eb0dd2496c52b835507e612b445887f10662461c068925d149e036c533861514c617a42498cdd0956208c275525d8bd6282c04a89c90c32188c5338a6301c60384831920916ea078c47f525b94f61d7c92b85eb0e16239452f8a0b012a0cac92d8a6724ba0fd41fb925f0206188c53192071a8a124c49285c312624074072525f94ce351406883e511561d7c4338345067e085c3968a7704760e2a92ec5eb10ce29ec45887e90fd6172c2e78a7709561cf43a382170476294c3d0836905fa188c220825f0216293a92dd2570bd6496630c8615149e45a453152578e16042405280a101060204042870104ba299c3518dd991023d6a6b1c3551ac60dac6ec47338e661b8292ac2b11f19494e06b81b5022949463278f5aa49f08ac7fe524d868a295a925c2ad087549261a2826d067d491e6b088bca48b05541d352438f6e29ea920c28d03cd48fe43f8a5aa47b058c91cd08d0b3548864c7859aa43f020c04080850cb6195453786a71eb548662fd8cd8a3f319f433f9218a14705543244d8f814a028c6c74ce1814602846704ecd8c2e425274dca670d5a428a700c46f081e0f82386c8670b8e0cac816870d08620e125f7c5f70b8e028404f80830102021432d85c1017204a406881010b9e48ac05a867d24411c362e3832b205a0d1c12e8a8706f6297c70083bf15061c3453788cb21291c3612e8a870b8e0cac816837b14be0d1c3868e01077e2a0c5f78a7b077a0eec90688631d9a1ed474d4ecd814a027c04288110e7a1eac1ee847f0a32136274dca0b1392465c82d882b106a1fa42198ecc9c03028c050809f13d20c8c0f880b904fe3a6c094470d8b8e0cac816837b14be0d1c050809f1c02034409480b90e19359e1df83228e1b17c46b38323064a1c341df8f0314e540b6050809f010248c2700c25d150e029404f8e0114f61dac531851709563f662f885d09c030294051880710b6235453785f7122b3f642e8425d8be248cc12e44ad87fe1fcc458425d9c0247e45318a7301a2124c6b34107a3f2298c48a8a771c020344816923314e6245c3b2921f01a2282c050809f012a272424985cb0b7e170c25584ad017205ac80e8129149e036c0838a5709e615043a182170476294c033825ca467218c6db4d678142027c6b385c2a05b028404f902ca46304c409780b1020138060418081010a173c91d8e5f243e3d6c7008a6ea4530d8c6ac51f9922a47e448b921f0b9e24548fc922901a2245c90f80a50142027c9188a4f025242ac2418d530a2148c653b877b14f61e0c5298749122e487c5398a0b014a027c04a89c900c603546a985110906129c2df85c308e605ac38887150f72019a914d1f92447029404f80630a2e146423d84a6a43f0294050867d0d121c0453751f9922a29dc052809f0eea145c28c84ab0906029405085cb0cfa1a2453787010c9a16fa816c347025e337c52749158b8e282c052809f012a2724911921f0be2245466c8a631a8a172c25584bb097a350428b84830f1a1e1c2e18a5314f6) (ReplayFast.packedGroup 6 0x14d474d4d1b86ba47da60fcc1f1ab629fa684c64f0db9307e60f8a77098600ac537872b116212ac33e868914ce17a42ef80d101e617ac6eb8a4e983f130c0158a6f0e16020c04080850e4e245c60f8a531a5a08ec53f88b11106220433e868914b63d6c53386450c86055429a83dd1d3626b468481ef14c607c49044c1f89861c2c1268c1e992717b472f4c1f8e4e245c041808100c202144588883110219f452d8f5b0c8a190c0aa8535042a26b474d8d1a898700ac5378a0b012a272452b83f30986294c1a88c931ab629fc3b38c1f116240b453d868d0d1e087c17e8e311f6224848d492598f7633b2674c751177d324e6498a771b6e1fa442f8a57005636dc38581090986294c1a883f30862229c53f8ce914f623dc17e843b075622943da917699d3130c52980a5014645dc3da8ce910ad40b61f991369927295c2618a5311b70fcc51b44c3814a028c2618a7b19261fa48168a7f0f22216c46d8db6a43f028c04f828503d20a0a87bc285050607a4109502d94ae130c53d8c930fd20d546db80810106021452b88811eb60fcc4538431085a1f343d587ad0a6a3a6c441833114b6034414f89ad016e3a041d14e9b8102017c74d8015053e055a74dc08300c226b40aa82a09d2311fc26d4cf180560294051885b10ae22544794c93898629ec6ad8a7f183f295c1f98083114e0204218842d0e16021443d88b111062204541867d14b63d6c08487cd0c86191429a8155135a0a7c3d683a10ffe0eac53b874d13d207c4486ccf903dd130e410824d14ae0fcc0158a6f0862229c3858a0b012a356c53f88f706aa1d7c63684c30c2206fc486843d08820eac17a892512a2307c3f58825230e08bc63fc1e30e25307e52b83f30106229c0408431085a021443d88b111062204541867d14b63d6c08488a507421e9c32144c394fe0d541f98a7f005629bc30184c314ce1a2412e85cb116218a425587e90fd633c453b44c3949e09342e384c314c6187463f8331183e22c263fc7e90fd63a4453b490d87e61a3c0db8c7e898700ac537860318da1d7c04a89c90b2e124c27984eb008a2434487897b1926130c3f5882b1f6247843dd865d1739324e249802b14de180c04a89c9192633742df82b11f3d37e605a86449ab721ec698c85f1505345e0b3843c97372e6c1804c778d2633621d9c0431aa100ae0158a83076637aa448c663091e16fa34ec0a1013e017c098812f016203321d9cd31020600ac5418d5b11aa23644688a7b14be29fc74d8df918ee199432a8663243e345c53b88911a8a174408e84ab0d3a065c0c683b305fa294c90b82170476295c21fc35506690ece408843f08820ecc462469d914e1b3c84a869d1022266446283e521ed224668b8a771ab63a6c0158a831a6237e44688a7f11aa29ec0508c770c9a029490f87010c46298c32a86630cca236452f88a702061b3c04a89c911221fa480588c507ca40b484a90f713321a742e584ab0e7a49644848945038610fc22083b387660d5452d841f14ad49661e087bf19ba10ec53983690eee294a87bc02b15061b3c04a89c9127e33b40e183c1087d42565058095139240e617a90f6a05b038c92c8a569123345c53b8d5b1d3600ac5418d311bf2234453f88d514f6028463b864d014a487c380862314c61dac32a86630cca236452f88a702061b3c04a89c91ade33b448c8909133224444a2902d0b9612ac258903901c6064c0c48a5711220bf4529823b242d22464168891087d40e60158a830d9e282c04a81c312420bd4408882d118a22441f2843ea05b1dac0ca85c90d3a163c2789107008935be3df82fb1059345e6ad8e9b00562a0c6988df911a229fc46a8a7b014231dc32680a5243e1c043118a630ed6195445386cf096a33642e881950e56282c04a900b0fde495a63bcd5b1a6237e474d88d114fe236452f9039090631dc3868d4114ed1c363868a570142027c2e080b9025204c440880d1067232542e8470d8b8e028404f808301020cac386902d0b8202e409480d1020220442e8801509561d1c136824498ef34c481c8d5b11a229fc46c8a5f11aa29ec0158a830dd2188c531849314e621fc6b78a5b14ee204446283e5083e295c1aa8d1714a60bf463b4d178eee345c39f4df994ce18646fc50398b7e3a6e6ad88d114fe17ac2f88df89adf356c4688a7f1a62120c6b78d411bf302940508a6719661ab43804d418142027c2f88d410b82174405c80d1025135be6ad88d114fe235453d87531a62282c050809f012a27242f586190c46299c53184b5090a172c2e885c101a2065405480b9024e2ff43978f8516f2294c1ba8a569ab734c4081802b1506282c04a89c9212a3a6c2f586250c4629fc5318df91ade29ec3b58dc7090a170492d8a77096a33642e8867d032a02a46ad8a5724c21fa43988e5d04462de45ca858f2071498633e88baa4b700ac54180830102021440888bb0d4e36be43e8f5a9adf37e469890950c46298c2f58d8d1b5e35bc53b4daf9a6242543118a63100236ba6fcc02b15060294050864d243e1c126d7c0a3014a21643da8eef0f9629ca47ec0a50146201c47e4d5ba4b222fa698cdf91a62293c2f980a5014236bc6ad8704a4b3107c91f4daf9b5e2a1c5278d310be600ac541921f19a52e461a98b90a4af242c4cf869ca1d30dbc719500b8ae6402a6fcc0810106)) (q (ReplayFast.packedGroup 6 0x2a1c4088c1f14c6326c53f8d2d14a6010c3b4802b14de183c10b87470e7e12ac3bc8f6114f5326e66f8255150e326c83d4cdf94a6085c12a8a8719be297c671c415197d337e12a8a871936307c531802b14de183c10b81bf19be0d140688dc499bf00ac53783e5083e3f8452d4c9b868e0db41b58a5314be10547194c1f842e307c52b802b14de09545438c9b14fe184466f8ce301a20d141f2841f082a296c7f08a5e99bf095490b8a86983f307c12a8a87042e036c66f4c1f869a307a671c4ab099e17445334c1f842e307a66fca67099e485a60fc33107ca307a64dc25519362a1a60fc255150e307c53f8c9b8efe39b260fc255150e00ac5378611102223143a3867d0956133c7158a6696db201c5b642559ab629fc12a87490e9a307c53b8a4f19be35dc12a8c1f149e496c52b8d5b14fe1d7c53d876514c61d3453b876714a61d24051809f03e2349413f82171a1e036c64d8a6684ab356c53f825519ca294a12ac88314b636dc1268d5b14fe338c527836504aa297c05180a1079e33c452b8d631aca11b44718a7b018e3772740c5910fe220aa6eecd5b14fe338c5278365064a080c01491ed005629bc3088255141602544e48ff112be37747fe82ff0b221fc44194ddd895a1fcc744882d10661b448bf4d659ab629fc1b291ed0e1604240158a6f04aa297c50580a3013e02544e483e508a20cbc45282170f6a35dc0f8820303f6337413f8a630f261e0c53d8a7718da493a6b1c3cf19e2295c05180a1013e119c1f2832f042e09ec0f88d7699e3028c050836f0812119a671c25514be028c050887b11062a0c52d83cf1ac6294c1bd8cf119c5358e6ad8a7f19cb220c52d825514be21ec54183cf19ca02544e4820122ee0c8469dc3250e2a0acc064854723b933c66ad8a7f069e095452f80a30142027c67881f10402294c13d8217065e0ccc1f280d108ce3a040934cf18146028404f89e9064a0eac05c84671a76049a60fcd5b14fe095452f870b00c21d243b38a5306f647dc6924b8b83e21f163da871289d306fc63c42559b6e217c12a44c3a236444428b4255805629bc53f8603005629bc12a8a670d1229fc6b28a770e9a307c3fa87f70fd629ec45384310fd233c426187c50dc21b7404a89c90b9633643948a630b361e4c4c78a5309d23e7a3e2c74d005629bc5058095139206f40db892119da172c39484b514c61e4c52984e986d22792261c02b1e9a29ba12ac02b14de29fc6b28a770e9a358c52781bf1bba1c4412a85451f4909560158a6f14fe359453b874d1ac6293c1b581bf1bba1c4c6838c1f0fee1fd43f58a0b012a2724261868f115e01fc4908441087a258c676830102d20952261c02b14de29fc6b28a770e9a358c527836b037e37743898d070986307c3fa87eb012a272437084e9173a263c2cd84e30c5d13a66b28a77005629bc53f874d1bba1c446b18a4f06d6307c3fb87f50fd6282c04a87c5171613a26ebc02b14de020c04080850cfa1a0c7ad8dd70c8913a60df86e120ca13a23e2c02b0f8a29ba6eec02b14de29fc6b28a771ac6293c0df836b183e1fac53d87f70fea1fa421888a71416029405180950f6a41b442c88f31112497c3e38ddd134224843e2c68f2255130e0158a6f14fe359453b8d63149e06fc1b58c1f0fd629ec3fb87f50fd210c445380a50146130c06881110f8a1ed442c88f3111241b4846925f855a0acc221508d805629bc50580950f8e37744d090650d1e2482836c5490a861b8a6eec09513923e323e2c36b005629bc0df874d012a272438987111a0e124c2de80c5092a42343e244c394fe359453b8d630986307c3f58a7b0fd210c445385e50956386410b8ddd0f9a36da6eeccf1010a1eac748879307160d026b1cc1f1aca29dc3f58a7f098603cc8368d631bb941b626180f314fe359453b874d0c3a49a45314ddd8142027c04a89c9025204bc05c837520a2294c1009177204e0ca42a383bd077e3e326b2ca7f1aca00ac3018a6e9acb498c5338a7f20da130c60f87e924be358c6ee85e5099e298c7e992691ac9499e1558300a0db498c5338a7f0986307c3f4925f0bd641b45319267149e03cc934c4930b86124c26180a1013e02e409383751aba294a7e7c2011f9d499e53f926314ce41b401581030c5d41ce0b68b9ca0db00ac53784c3183e1fa492f8a0b012a27242678c571ffe18743a3878314f6293c10b8a530fe21fcc1b582fd20e6279412c83f720d9498e0158a6f14fe130c60f87e90e16171c344825d24c629ec9339269020618aa934ca63005629bc2fb86890986307c3f4925f012a272489591310b9612ac39e87470f06085c529836905fa279412f8b9d121e011a933c02b14de29fc2fb84e30b9612ac39e874704761e82931ca7f04ba00ac2e38c1f0fd210c44538cf10ef618a292fc7490ece497a60fc4c3183e496e3a48d5b14fe1d9c3a6875f14a629dc53d87ff18bd47de90f8212983f130c0158a6f114e1c2c5058095010602044e48085183e0f941f683f707ea296c6ad8a7f23ee171c34485f70b9e21ec365888101a22a0c7ad81090b96191432181550a6a26b474d81e11c5e0e8453b83ab22320d7c0548322a3ef00ac53784c3183e0f946ad8a7f0862299c301835f1bba0d1419f82170e5a29dc11d8a53071608047eb920914c537760158a6f01a203cc6ee8a4e9baf) (q (ReplayFast.packedGroup 6 0x351a08cc0bd149e04641bd837514ae33ee12a8a8719aa00ac5378a3314f6297c38581091112282c04a806100be27243018fb919f622941d583d913d20c8c1c682030182339437c87b919da16fc327892899f73ee43da8ce506460eb445c4ce5805629bc3018a0b012a27240608ce5203216fa672c5bd0e2122e67dc802b14de180c12a8095139241442e086590c9e247448f411984aa2a1c66a870b021222e408c8ce494d708cc19e411984aa2a1c05c80bd149e00ac537869d0c06187408c8a670682170410b823b0c9e29dc5358e1899cb02e404180a3013e017c19281f1050a09ec3c1824b19bf005406648b9810a020c040802b14de1c2c08480bd149e028404f8e73026203442f5861d14ce04742e7922b0cfa1a2c7ad88b91bf2040245cc255150e33540158a6f146629ec3858109199a22ec45f8a5f0fd20f9445c8fb1105a13b484a4cd794fe00ac537860d146629ec2cb80bd012a272424984f319ba1eec5f38201008a243c7cf85be836b06d453d4cd184aa2a1c3db8d8f14f530ee3db8eea983f19041d14bd3887a110c168830096f7200446b810b881e22f205ec0bd14f609545438d7f021528ce12a8d7f150d042e0858a82836b09546c68a86821700ac53780c58cb63e4205eca331506042c53b874b203e07c43db80a3013e3bbc53180bd018a21cc5bd82851dd6294a062ca331506042c53b87b71dde06d453f40bd805629bc5198a83021629dc3a587b71dde298c32d8711091a12543028483203e282c052809f012a272428884ab0b82224c39780bd018a31fc66b4b7b8f2a36620daca3315060d943db8b7b14662a0c3db810b14ee1d2c1b287ef0fda06d25bbc22d0e5d28ce6a78255150e28cc1b58e0514bd28ce5bb87e916f61ed45194b7b821629dc3a5802b14de1cb466e882b105a164416781b4946700ac537810b14ee1844063874b0fd21cac255872d042e0954543870b021202544e487bb1fe2243c4a791b10756229445a88b3119a297c0df8111022e03445bd85c10bd20d142cb88290da2299c52b8a3300912dee0158a6f0c22031c0858a77037e0444014874b0e561cb441982cf220e1b84878822d0ade12bc67d4b77805629bc30880c716ee3f4c5314b77805629bc0858a770c22031c5bb886704aa2a1c3a58103014a027c0418081010a138c5bd8eeb0e2243c42418a5f0a22233431588bb0d6e3d6c32785c096f7138c0158a6f021618444338255150e1c2c0848821014a027c3da87ab07ba144c3cc824d21e2297c466924711492dde0158a6f021629dc3088255150e1c2c084874b010a018c255872f0e560b5c3f6836716ee138c26381b50f6a1eb46b187aa836b042c53b802b14de18440638029141602544e48eeb0e26080c7f88ffd121e06d46684b77810a298c7488ecd19b90d9e255802b14de020c040808514ce13842e5847f23f1042e0858a6316ee0d9c53f8d7914ce23f45298d2d1cd2295a48bc0db066523f61b0907a86cf095454388110216298c081870b10ce0d941b3878320f6294a1b3c02b014a027c031873d18ae132431584a70a31042e5bb870b0e4e245c12a8a8700c2018c2718bd311fa29ec0858a7f183e297c1b38a530f022dec3f383b381060184042806310221eb43d5873f0e7a11fc11a8fe309b226b429b815518750d9e1b383b2983f042c53f8c1f14a609545438d9717d2295a60fc70b0146027c030878106fa487c109828496f7353c085c02b14de23f453d859717a62ddc12a8a8702162dec52f8e05119a307c41587e9117a0f9420a832f14ad307e12a8a870e161c9c48b88cd1c0a1ed44528d611a952dee12a8a87021600ac53788fd14f6165c3078083010202140df86e30dc219f460f87b510221eb446283e51fc2296c5bd9250983f00ac53788fd14f6165c0df860f17a61b8433e8255150e2ddc41587e9118a0f9460f913714ad307e0158a6f11fa29ec2cb81bf0c1e2f4c1b5825510561fa441a82f51abe294c371823b0e8e12ac8f58ce4821700ac53788fd14f6219c2cb8bd30c1e09545438a830f6e042c52f88f9037e20ac37087e924c1042e385886709c623f460f87a114f62a0c3db802b14de165c5e98255150e337c52b882b106a0b4c0854cdf882a43a2085c8fd14f61edc0158a6f0b2e2f4c3078b770e4e09541a68cdf02160cca66fc02b14de183c278857124a6349260fc8fd14f62a0c3db870b00c2018c3f3802b14de165c5e984e30e4e245c12a8a87010a20ac3f48d650e7923f660f8255150e23f453f88c9150600ac5378c9b8cb6478260fc255150e23f453f8807014a028c42c87b519b92f4e12a8a870eca1d8453f8a7b11fb233c47e4b7784aa2a1c10b8c1f14c62ddc3a4876117a61cfa5bbc255150e326c52b834d005629bc60f8a630c1e085c05280a319be1d1c39f84ab1ab61df4529821b043e010c27884ef0b1a164c2438b77022a06fc6db8a5f0f6a235c42c4b77941602544e480d701a62dda6dbc02b14de282c04a89c9036a06ec5ba8a2b173935963d587ad08fe13646b1c5370d6e3a6c3224d5b983e298c0158a6f0c1e29ec2cb821719be401c3a34d2594160254687410b805629bc505809501ae042c37088dd1a1f476c3fe4ce5906a2a1c393802b14de02544e481bf05f61b84371867d11ba23143fe83e5135641cc21e4cdf84aa20445434c9b84aa) (ReplayFast.packedGroup 6 0x29fc3148957020e1ed45438725017a29cc4318a83005629bc32d886114fe018c02f867b00c235a4527869d10fe2fbc1b88a5b06ea107c1f18a3f0741097605e8a7319e6243405e8a731a4a1dc453d802b14de299c43385f509c602f45398863150618a432d825d1ae635a454388110cfa293c38688bb118a1a742288a5e9a4b2434533802b14de17d42718d2514ed06d620a81b51a63107c19e4d2590ce299c05e8a73005629bc4318a830c52196c6698d41149d243605e8a73121a29ec3c2878914fe294c1b1890d14f602f4539878514fe00ac537860d141602544e48d2514ae218c541865b10fe453c52d8a5f08123de47c88a4e9a4b02f45398a7b0ee229dc3c48a5304460cbc1f28d2514be2f7c8af8de29a4b02f45398a7b0f0a29fc3b88a770f12294c111832f07ca461c5438801117a210c0158a6f14f6282c05280a3012a272442c88c91506196c8a7490d817a29cc4868cf390c229fa486c0bd14e62434668d233150d243605e8a7310c600ac53785970c1a33446798a5f10ce20842718a8311f21ef4486865b1b0924362e38cb30e9202f453980830102021433e88bb1b621fa453b88331a4a3d6c32186450a6a1ea47488c09016a1c7c48689ac9a4b00ac53786510d021a1437181bd212933ce5ef8a83005629bc41084e3017a29cc38f865b1aea21fc33e8a5b1bd6219c3a480a3013e103c46288bf0fd2204453b879f19ca116c67c827a99cb00ac05180a119e2119c1bd8de11d4133464ab8c0f95062f7e05e8db496e7029404f861d0a3128ce46683cf19c1255e05e8a73005629bc04a80830102017c4e4808500c6222433d865b10c229fc301887b150e1cdc43f887d1126297c52d8f5b07560f141e3840f19c217041d183a111ae031c74d8a7b0a6a190c33e86b71ea233ca12ac0c7069a0c8a0dac3e108cd046627586d119b1042615782ab04b102f60da8a830212095408c80bd149e00ac537869d0cb60dfc39b8a5e84ab042405e8a4f005629bc2f58627244e298a0dac85f02110466084811919a234c208cc10904aa2a1c46388cf24862a0a084c255150e046451980bd149e255c0da8a57112a22e4079810914cd22e60418061067e0d0445a841f24b9042608c8255150e28cc53f80bd149e00ac5378603113206d452b870b0212020c040805f010a0344075922b1a8a3d6c33e86450c86055c29a8e9b2201176e2fb922a836b095454381191466233452f8b7307ce296c1f288c914f622e452982fd14fe0d541958957036a02f452780a1013e0204100825913d20c9410b8223075602e453b8127026220443a38ddf0bb604025b9c8b914a6095454381191466233452f8a7f06aa255c05e8a4f0142027c1008bde9173095454381191466233452f8c0f042e2dcc53f835512ae222405e8a4f0142027c19980d1024e02e445c4c0f96e6296c4ab8a7f0e16028c04f827b03e2303c1f28a231d0627a2607c09f0146255c13d81f104aa2a1c08c8a33119a297c53f8355017a293c0508bdf866203445ef812696e7095454381191466233452f8a7f06aa255c051809f1b520cbc10b827b03e233da4abc255150e046451988cd14be02f4527802b14de028404f834716e6296c6728a5707ce0cc40688d2514a60eb467e8323037a02e40948957181e298a692c24d0709339605e8a4f06ea292c5294b73868e29fc0da8255150e046451988cd14be232453d80bd149e00ac5378a0b012a27245b98a5706ea107c529820105fa096410b834501a203cc53385f71a8a35642e8867d0d160304462881114ee043410e911896e70cac1c6834714fe06d412a8a87023228cc4668a5f11121c2c1c2824d1f722dcc6078a6324461e0c53b8d2519ca22e2696cc4f0a21349612a8a87023228cc4668a5f14fe06d47dc88c914f6222405e8a4f1416028404f809513921ee43dd88b9123233b405c80c102520344199910504521fb44818cfb89721caa607ca7f005629bc301811904aa2a1c51988c914f606d405e80951392124c2cb84f319ba3f7c0224b7384aa2a1c08c8a33119a297c53f81b5068e3ee40158a6f0c060cac1c2824d119229ec44480bd012a272445c8ce50f721eec5ce890f008a255c6078a6292af095454381191466233452f888914fe00ac53789571c6928ce08c8a7f017a293c0158a83146620843db88f916e60dec8bb8a5296e704640158a33104223e454187b704aa2a1c53780a301422dcc20784670756333a5b9d23f150528ce08c8a7b150628cc41d8255150e210c3d68f0f11ae297c53f80830102018402f808507c60d7c1df887d10fe0c8c7ad8a5b0a6a0a7c74d89ad18ba295c1d183e516e60cc266ac29f0f5928ce5198255150e029405187b51002215a519c02b14de28cc667c65b112528ce12a8a870232235c1df8a5e836b046453f8255150e00ac53787490e9a1d7c6678a7714f62a0c6e688d719a9046653f81190e921d7c0da4119823228ca66bc0f3068128ce0158a6f150633445198cd594be196c39b4a3384aa2a1c54180bd149e33541bd8a3314a5335605180a100c2017c700847094673344373411994fe1c2c0848cd714c6046452982011466335452b89e907561f144524cd5817a293c12a8a8706e23332519ca3314f609545438cd5040202f45278a5f19f60bf45258a5704b2296c10b841f068a22fc06880f30cfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22f440c8b729a4b218442f8b411a4a2c746a38d4115720d2c6b84d479a92217c6a38b731966353e20c842315f60eb45734d479032351c45e8ae7082e0eb457d4d4190be21845a08d25163a35246a788191a8e22f457384171a822bea6a7c85f10c22d045b98cb30832108c57d8d4115cd352635f8c2c96e7217c45f8b730d8232ca6a3c421224935061f38fe11542187c73c8b0d0c02124c2cb8d410956179406891fc9a831d2c2754d258e96349445f88bb07ca1fa41768817196610642118afb15ce336c5508a3b157239e46418b0c9a4b17b433e85cb097a12ec33e8d1f161a17b43a58a811406350c2e78aa1174639e43968ab9069608048548eea9a3f17b466c4d1d961a452c5508e7919e73bac55c4ce18996177a66dc349179d333642f8b4911a2333466d88bb05da338440b8cb299e339e45864ce191a2336c45d87e907ca217c6288b1d10c22d044338419084e06a40cf842315f60214573834919c22f3c5504ce199c22c34672c4b50e9e1caa670ce6714962ae266dc85f0d6206b43538cb316561084668c88515cd333642f88d1117a22fc35886b3103232ce01580110026003c50245fd805619f442f8b1d1692218419e834506ee21cc4388379009a2a8478485fd002e2c342708c9f8a2a145c2aa84a698a32344622802b0c2e1ab42f188bb0bbe303e0d48bd697d7234445d4bdf8056109c21280830022004c0078f2121ba21cc1a04b738d7e22fc462886b0b0a177a543c04b05092a0e025828294ff0bac0404a7b81f6178a040c02b010129de01586c11e7a00440079163007a00ec1a24a6f863e29ba539c02b02e201c2537c02120b1299e7af8f5094c71d8468240678046019a37cc0230df1297e3ad8bbe94b700dc88c4a57806a3e12292c52523e9294e04c9044949f27dc7c54a338be63672515c35b1a3d282e3b1908893eb18047bf49e18ea228aa4e4c5871e4d271640591a4935b02744f04957806e43aa386c36f23211a761718fe286cf15f474841eb83d627d2107c0b521d906d628a85770a31041e0158011001e004c4de40bd86b62faa052c02b0022003c0098a128147327c04a40a1816a271204fc415119a352a04ac02b001e004c0088ef0810b2b4442f8ace810700ac628408180223ed2030c6032449017e5ab8c93163900ae4e48095141600ac53780bd14e6041c531805f10c621845418a7f12ae0efc32d835f0c061ed443f887b17de07c415885c1019241642df87bd09062e7448c872512d225dc3a4878d0eea125c5298a7708ea0bf4688872f088610ec11081b7080d017e05e8a7319e6297c05e8a7300c2294c781802b14de180c05e8a73020e298c3c680a30142027c4ab865b0f6a017c0408a570106293c1bd8285050607c410b832501723a647394083817a29cc0638d770b8a07c42418724810321fc52d80bd14e6041c531878d0146027c1b78cf1050a018e1d58e5080bf00ac537865b00c6017c444867b0c0602f4539810714c61e3405280a3013e0d1c1a783650506295c527823b0d3a18741b38cda80c300ac537836301022f7c5418603005629bc4ab87b50cb6093405e8a7300c23704392406192ae1ed40838a63017a29cc052809f00c202140f88723041e28fc28980190f5a35dc5278b730e1a1382040c0bd14e633440da80bd14e6041c53183630eea29dc0158a6f049a219c52f8a0b0146028404f80951392020452b838904460ccc19780d107ca064c0418a83119a28cc2368a5b07563dd41fc89e9064607cc05c80a9025217ac30e8a6701923f2488c890d8d0e172a041c0bd14e6041c531878714f60d8c3ba8a7714be06d40408a5704460ccc19781930e92282c04a887f181d020605e8a73020e298c04180810eea093402f841506e2293c5ef8a8310fe296c486845b18ba0e8414f8247068a377c07f89ad02b2131c24d8a46921b3cc467041b5817a29cc0838a630eea093452f80a30142020c030805f121a091c5438cb314ae33340da4cb394be2a1c05e8a73020e298c3c38a7b06c61dd453b87491416028c050809500c2017c1118333065e0f940c9846708de23341f0838d181f39645df4a87817a29cc0838a630f0e29ec3ba8a7700561d241268867150e08643f58a5b181e10245df8a56981f00ac05180a108ce39bc237490d817a29cc0838a630eea1d2452f890d149e00ac5378bdf1506196c6b4490d802a29dc040810714c600ac53780a1013e017c066869d121a049c30e80d10202299c6498a87082a0cf410b8d1d236524360838a630142027c02f80cd0d3a049c30e8d4887fb0ff419748b9877e0ece1a48320820f02f45398861181e29fc4ab802b14de18340838483243902ee05d832484bb11f4250410784ba02f453988631506255c3da872503e2218453f80a501462fbc52f810714f6217446b8dea820f02f453988631506218453f802b14de196c12e89570f6a1c940f88bef14be21fc52d81071966299c27188211b0a19f41d9890d081e22fc45c83a119ca28fa45cc0bd14e6255c3da872503e20eac22d91b113d2293c52b80f311712fbe1af83bf064124360418085150e207c3d68dd70f550ece05e8a7310c62a0c4ab87b5020e32cc12e84e3121a0ecc6f5490d817a29cc4318a8312ae09743da8725147e1eb4386c8111bd5041e0158a6f0bea171c12e84e3017a29cc43188611506) (ReplayFast.packedGroup 6 0x48fe1f988b0a46b48cc5ab887d165948ce43d88811655489e5a7887b16a14896594888116a9488e3d887ab05ce0a82838c2fb20e1487e0158011001e004c4db51f987ce47de1aa8dbea3eb0b94150475d84461d74397400b86fa23a400551eb8afa11fc29b51b38cda19128d2c02b0a5a01c433681470c8904d65ce88ff017e04d40574bfb8f062fea8c8c0f90689457e1048f2ca237207446251198e061c1430a85b09ba3068c6e8511185da0b943d651058ee21cfa6f8c6070eca37c2878c7750e7d43b64708852a1d705341d350a98056227c5d49095852e1eb2846c6ab19c12a0e3c98a82a11315342ac87aaa0e706b482cc1a50c8941165fe8dbea0631644415501987820bec21d4d178786345c449500799da465c490500583ae1c1a7fec04b0c553f8e40688ba9fbf1e4c42e4fb59a7e0d127d2c31108e13e2e0d687049f0b00ac44f90d11c493dfe015885510a60c442d58e25182622927bcc0f7010d3d860d480b68987130c015827500993d461c08ec29e4f15d48184f0381d2021a750c3731d3706ac0d6833e9d330ad418a4e9180561bb40ea8eb910b139be11b8cbe9cdb186c1b34e6984861cfa728c1ad0e7e1cf471ac583010538ae01585350a5a05340aa8071176a0222702c53509b13806015878f0b5a188480686ff06fe0df40268df9a236145c23d8cb69bd71e3c310850e9baf17b433f86d89b932b8c56f8aa718762b826d4cadf04022a9a66dc1a908513336325864302ea055a5efc86110be177c2f18dcd10d236a46bc8d97199a15f41b3847f0a32375c46281a901062f7c6da82e505be336c076804b1e4207bc10a82c51b91336e01585df08fe15f42f18dcd10da21a4430885f19b60134107801504fa191410985511bbf01ac33d4dd78bbe178c6e68da9199a15f446985fd116a375c0d186450f5219341d48ddf10c2378e43f8de195c61edc56f4ddf90fe377639b8ad49baf20646da4dd1816a055a6e6c02b117e303c45d4da98bfa359443088d31b51372646287ad03520b946da4da99b5237243db887d1645372643e8b269b8b1d8424986011b9137063a7874b161136de0638a8c9b6b00ac00790dc9b5321f46cec73715dd366657a8d1b1535359632d86551641336e01590dd1e42336c07e450181da033409844fb89f614042b04cdb97be40f2666c02b0bc621a4469886110be35e46cb864b0c86068c05a81750c9a3b8433d81570abe336c66685190996131c6d490dc999b00ac46985fd10c233343d591df23ae161400989ba999b33345a28eef1611336e0158ecd23be475c2c280131e4133363db8ccd0e6e2bd2666c7b71b221cdc57545fd90c2217c5a08b49199a2cdc2fe88cf10d62d3c3a58cdb1aca2c3430084930b2e36348028b1c9acb217c66685fd119e2d2466d8b3710d221ac4698afb169e35945958d9710c235e45a0850f0a3236642be847f09c2178c6db8645034602d465980391b6a01b4037815707c636726dac1a3196602d440c88c51b6a10843f3806b02ad36de43585e310be234c57d88cf166e218443385510cf601ac3f38db5116a20643d48e4319662b9c07d80f1075a021455083e71dc536d646287ad03520b946594d9995f62cdc32586430c9a3b840ba867b0abe36642c287aa9b3336642f184c7034602d465981571b5300e46cec42105320e826cccb49163a17b4020874b150229147c885c11c363f1c55080c90df2012c55c82fd06b609826cbcd8f0c96190c0ba85570cf5363e2ba854d0b6536362f68d7f8e9612d42498dc89af30f74325864302ea156c33d4d6590c2217c5a0864f1aca177c58e867f143e2c342f68e1b09063e0c2874d65895635e45688d65163a17b46324d658c9e3e246b24d7989561d2c1a48d83118a0f946bc867f1afd35e61f283491af235fe6e88b1c9af317b42e54d6381e2178a66dc85f119e234c435886d10d222dc4598cdb0d7e1adc3608cb3165622146b14d659f222a826b1cd4715cd336e33e885f166e2c742f68d3f19b5358611b833c9ab7031c1ae923483bf07740ef81771a4b012c0964cdb90c2217c59b8afb0cfa219c19f80851a3e2c3466d8d251966351c57383e71fc228ec5508ab91cce012c0ee81770259351e015829d1c6d3496015867d03421af40d38b2b229622145508ae7025638dc1d182971a3b05f41f14cdb8b0615e42bf850f1dca15743d545fd90be33345a485fd19b62f02678c377075207b41234cdb90be219c69280851a3a353c66d8afb081e105c6784cdb9a9e0f9421883ad15ce1084659880d117619f435f857f163a336c5508a1f161a290c3c78e79062a3b4268ec86710c2217c5a08d25010a324440081ad1a3a32cc70784171a8e2bea68ec67d10be21845a08d490afe2c743d587b5143e34726a3cc91035a200421883490852024417287ad0f6a3bac55c87911c1a384c73c8ccb1541349642f8427084a107c678ccb315ce203445d86bb16e7221459545fd90be2d246668b37169e349456885fd06ee2dcc45e88bf067a0cfc40b81ab14fd2dce6a0885f16e62c741f28427082a107c6598afb15ce205c45d8fe10cfa2a8468f8cf08bfb217c5a48ccd166e2d3c6928ad110c22d0455c85fd082a107c57d8a4b15cd17f6430885f16822d246668b37169e34945688b730e9622f445f87e9102e33e42fe4d41884a44925b9cd4917be)) (q (ReplayFast.packedGroup 6 0x111c4524ef38026003c77984a6a74b238c42c53a382e637429c2c1f104f502ce0599384a74314242aa84a8a7134e24839911100214e7e17e8af2a73b0ba414cc29903dd4e6e210842300210e6e1cd8648a7333c344418ae6a72f2b949cad1b115194e4e55d8b5506c62aec5a58bbb15a54e4617687aaa71f23b442c538d835a0694323538b884e109400853898a661eac96f8642a70f0864573538582e2055a39cc57f0e714e0e5b28b0b163617d459a4177825a04bc0bb80cca7032cc45708af51fc22a6a9bfcae315ee2ccc7f08a9ca57b105495e44f98a1613e42ef537d957635745a1537b862a23cc42c4df596822d246fa8ab8a6f32d5c58e8689166d4dae9b58b14a6ef2cc43448b16a6eb2aec5a18c3b16954dce5a88b190d122cca9b8cb390bda2c7a9b7cb1f245e2ce29b6cb1b0d122cd2815cb3920562d529b5c689165d4da638e84a6a6cf0f4c03853658aaa12829b1c347069e0d048b15361829a05f41d3535f96f20cba9aec07126b714b479453598352068c1d45357834602d408053559692195459253538e9a1cb29a8c6030be22ce43518b1ea69f0fe41fd8b74a69b1abc35592e180224b82869c8ed21a54d2e2aa855b0e114d261839347882211ba9a2c3130efa0a0a9a1c06f0b5e15ec2ba87aa97ef2ea41ea86710cd6289c204815308d211b41b881da83eb088c396857103ea0ccc1978ea9097e064c5fb5341900620146da533f90b2214c16d82b50f120c5299ec4990a2615342404ca38b5a328a99dc67f0bee172a99cc6bf0d82458a99bc23525e14cd639e87470eee0912999c0f70bd14cc64088c56a65f177c2f184d7265b03c46da532b921e0112994c96d080d4c9e0b18a52a64b1ddc39f532386d23dea990c3dd0a254c7e36086bf01014c7646b88bca5f703ac1c552dd80ba269c3e452bf884e1acc462507fa0fe1afc95f88b7116629dc967c243068a4bec2ee8f2aa57f41fc35f86c1102222f42128094a0ff4b3c95f88bb100e41fa967c01525ba4b3c212842725a54b3e96e88c50e76464295fd2cf118a4afc71792fd0bd14b3e2128427116a4b3c969809501164c2498dc33b0e8d41fe62d8ca5117e4c447a483e5083e1094213921f259e003c05289b920fe006a98cc153020d4c5e079931586e20d0a845c80f21154c4e11b8344a62310942138012a61f08dc1a1530386ea4c0a986c6b1234d4c2e3278b24a613004c2688f3ca60f109c07a8344a60b08ec5fd5303884e4c060778342a3f7201c8fd52ff8a6a1eaa97ec4d5007d4afe07d92bea5f727341a29191257e4bbc01d52f98c16181c54849cd884e273297bc37500a204a297ac4d71c4e106c20e8094a5e729fc3a152f18eee1d0a977c4d50e8d4bb61b78c20a5d710241d152e784760dbc3be92e6a5d3304c45252e7981e43a2972c0fb25b14b8e16f8858a5c3003c00989c2a5bf161c0d682ed00210bde4d182f704c14b7607c85e8a5b70d043a392d9902a204c6da52d79012202c6da52d58a6a488a969c4d509ae4b46007803ea59f0904008881b1db14b360bc81d8a597004c0078011142d4b2647c88bea58f0a0c14082bd06314b1640b88c48087010c08952c3857a0c5a960c42506794afe40d881d1b694af647c88baa57701440974f3d9e7a17a28d2c6a923494ae6402830910ad4ade1bd81d702554ad616e8316a5670dc463052b19c1e22f44068db4909b213442182c8a55f1914321814d255b14b403852ab86f20ddc0264eb787a23ada954c8cb18894a9e9538a8f06aa2a2a953c36b06b22afa881c70922061bfa6ebc64f1bad4a960268510a5470a6c00852a18e8e1cfc3ba84d8a53f207445e529d90961c0a94dc3cd079601c294cc77501454a5e1e983d100e14a5614f81eea4970acc92549a3855e268a949c3510436461a948c39f23e94a3e4018805001d4a363d587b105ce200c812528b8c623bf2944d28915621d6c59d52898e9a1d9c55951ef966a193c594402b805647ba5dac02b176946fe01591be801300ac00450ad805642b286ec02b21b9447e015911e9fab00ac7ea4f3780563cda794c02b1e5100460158010801f00ac00740138056004a79ec02b1e7931c60158c709c4f00ac7134e258056389271bc02b1c6d3ae60158eb8989300ac6244cbb805632ea609c02b18252ea60158ba897cb00ac5f2404d80560132027c02b009d2f5e0158bd680e300ac0384ba780562e9a5c4c02b17112ebe0158baea50f4a145a0885f167d4a16431886116a54a0e01583a107460a5c0a68070a50300ac466840f117a22941d083a3117e0b9c2c38ebd0c7a003c0ac527f86420c9438a81690a8e246293ec74d04061c4c93dc2b3064149e63bd8809099a1d0293bcb2b24eb22045ab5273805602040078013002200fc3a052718e9a1c42482c375120936ee2fd8dbaa4df0b0c109526d86ea3dda870c35d21c1408e01580132045379601586bb0d7a3792935ca2b173949a65a883f315ed498e38187070aae16c2930c6ad188a22ec176842919b6067c2f384ff0e0d48e636c90652471497e0158b890f5949762ef85e90c3a03f2294c02b00e22ea42948642a4b700ac1e983d1073601c45d4852d0c8d409601580132049303e01583410e86303c39f52538b0249463258c090c86493e0ba8dd09d7b06b475e5247896616342785243802e0054253806f0425) (ReplayFast.packedGroup 6 0x142485194bb0f5622cc45294428a133bcc78c8c1f29a9128e78c93690a12128c2a794b88a134da47798f1929aa4dec38e84a50f3a14248ab537ba3be19046d15157890652e42a7929726f6535c8ab537ba97219041d48297053a1ea403883cd02fa455c9bd93cea6d33c647798e5329aa3c6477994e1114a4da42a78f0ea9c353844008c1f0f555386a6d94df8a9e4a0aa6cd4b90c82368c1d48297053a01c40be94b329b24f3aa6ecc1f2975536e85194b2a97352e432454d9835602daa6bc6bd02aa2edc9e75157a2ae26eaa0cc80f11ae5062a69c03b007a0d1c1a78343141d129678c8ef31d923464252829f002235760a983a8894b1c7478c87491aba1e0c2524d5d8906534c4dc8d5d13755356321854f26d1534e1ee90a2a9a3160c2c38746a99f0a6411f8010a99b0a4c0f754cb84022ae2934d2691599532657a83f31595531e5028a0d245e285aa62c011047a0a62a21c9ed0112022c0439442a987054c354864685330a6400854c190024d72a5fd1df011652eaa5ec6a529771eaca2c881ea9730e743d854b78e3a0f72a5ac69d0f5903fea4380fe8d8f024436354b38112022c0439448a9632d245a08b4f15722b44674c7eb19d152be121833ca95b30ec55d4d8ba8b2448c6c54a3b95d22d2c55d8afd14762b4aa55cb3b1566292c57a54a986360b22a53caf507ce2b2a9d5cb411572292c57d4f719ee24eac57f4eb391a23aca78cc71d1e3152969f18ad8a9474f8c57654a1a80e39342c284da9b972d2458e8b4f166e372c586549f90fe2b5c5708c8315b152760778db4a9374f8c58e549990fe2a9c5708a5f157904663018b1f27c612d408c54978d46190aa4ac19316e92a46427846e8c272a4430985ff15fd524e0b38442a92302046da8342a91f02d401d4fdd9fba2ba2a46cae70cb62b72a43c1ab290d522e1f98ad4a9134db45aa54878346191a99fd33f0f5952160c18070a24714cc8915483a5464f9aa40c03b007a0072a3fcadd0d122b62a3ec35f15f93f0e7e18af6a8f7487ca3cc88325c151de3688832a7471a8c32293a30bcd50f6047943d0d721912a3ad4730d5250f432254738a661a9432153e78f5a29fc9f3881ea8e3013c1c3827a8dcb2abc59986e515e151be41982ad10554f969f28b1b0be62a7aa36c87f15b15146007814b28a13afe0b98ebea8d709ac2335469870a049a4f8c17d13e1519e035814b01120a82a32cf5f14d9518e234846d06f63922a30caf707ce2b32a2fc5c302d616fa9cfd39f1561517604a8f2b1de14efe9df888328b72c7c5698ee715454efe9df8abc816302c401d4f19996e0f7478c8642a8b31eac17387b0a8af0b8c3a35455869e0d94545545391062b7aa28d43900e1513ea2587eb289b220c571544b91062b82a24ccb3288f21ec9705445852251140444f19996e129c1ee806d00de3c6279fc8191e7d511611881eea887003c6598107002226ec00d87b724e1510667f8aa0a87f081c0f7543d811a207ca144de39bc6224aa1dc87f15c550e640c943785221eb2a1ac151010d50ce59f8b531b422d329d8d0dd046e0cf41a28375276150c640e82390e8d50be56a83f3157950b67868b56a8574a8c3d65423852a1ec278cc6491e320054911537ba08e14b404694290c8a06ac35480b728464deaa14c14702a2508c0385427834605441a281ed010d4bee1a2833d25f600ea059c64301661922a12c00f204a487c81189bb07724362a11cfc1010d508658e8b4919b22c32059c1a70165507e25d85ca95232a4c2fd8a90a83b090c1a250dd801e43740408344a8372cd43028a9ea8330c2c42c53e1801e055a9eecae716a62ae45688afb06ae0f9c9ee53df8cfa192a779d3df27c23bcaa0bc2e505be0b229f0c47d0f6244445b7839f0c9606b49f0541588421aec0095413869e2b22a08c2970f61503e38a8b4289471e243c984a2a81b1adca038bd71175502e58e8ad128133b1455054078d6e177a779cef3280b1c7465b5403a2220a5ca00c7ad0f6214cc40f53ff873e192a9fec1a91b694f7e38e93dea7f74f249f193c1163d4fe631d87ab0b0e207a9fbc87f15c94fd6614800ea7e70d5c5dd5389802e14d49c453f184322ba29f7cb391f222a8a9f6c66d00e14f6604793d8a7d70bb445d53e996b616fa227c44f08a21c1a9f3c1ef01114f9630585f11525401646c9004a7c717c42df53e18b0e004a9efcef327be18ec9c881ad196e00644e48012a7bf4f7c7794edb852a3b6c00853df87ba32dc00b9388a7bb2b445a48bbb15714f6e43f8adea5c70bb497153d9812210ba9ebcae715a22bec5a48a3b15714f5659b85f716394e269c4864aa7a70c449d2538982ea06940ab4ef38e3a3bca9bad37516a13bce77983dd0f620e7c3244ef38e3a3bca765cecb001d3bce9c48ef2a7a32d549c6c87b16a53bce1ee938d27223bcc4e486429de70f747798648a79f003c2bf90a2a79b17a42ef861f041d4f2e2f892caa7932b949e3c88316a9474622891d084bb153c12e53c595c21fac57153c39fe62b9a725cac31c962aaa9e0c88315b1273e58785ef163d043e08789cea77f2b647738a8ca77b0eb48d853bb812210a29dcc34f15a54ede35a93b58026003c79053b389a200fa9d8c0b501fd4ebe1df8f6c87370e6c45253ad801e006a9d5c60116254ea65b18acf06922be29d3c8e3274a))) (q (q (ReplayFast.packedGroup 6 0x15b60de86e28a3f15b428f553b91da075c6515539879e2292a9bc3630f8e269448e80c90649431610083630e2a12348bb903524fa4312a9ac20106c61c548bb8547021a54d43fa89a107ee492c3e389a51f7224724d0c3631242268493e87c6aa6b08041b18715091a45dc81a8a2b218b49fc8628324aa67066ca98c16f03b154be2d686150dfd54b647685ad0c2a1a8c86893ed0dfd54ae5588bbf159154a607c84c7007d549e3038ad68417218c1055525a0e6020aa91cacd154a4c8c55f45e18d4618542f055218c9605d488f551f91062b92a8ec0eb007550068b8950f047a5002a8dd51b0a0717a428185e2aa3703e407d803b290614cc39c8cccaa3305d4325551785fe20caa88c34f1581082e10595112859545643f8ae8aa27052c322551184164e62a87c1ed22e1543655383571579542e38d878484171c641055509a5364baaa83c7a7074d5416913887b16922b4457d87eb247d0aee1e582bb0741510ea218b54aa07196c59c50238846107c210800f204554069e78be0a0470f94210842322c6041c81193f32049536635d8fe2a7432c3425a8b1c9c87203442c420b90c6082a52bc41d08360042105c25d14ae082c72194ff13864e8439c94d9222206b497054dda22206b4a19420ba3be0a7ca7e852d0a661eb41058071103e05348888da29c87295c721873929b244440d6938ca9b31ce4a5d85350c7614b4a6c94dc9c87295c12e8749244e21ec5a487eb0e5a085ca7f93a1297e28142968533053e07bc10587ad255e01c440f91111c854e860aa94f917c2192ca0191110a5a14cc03893a1001d53fe29a84810f561614a5d54fda3be0a7c0f785330f5a0bac40f54fb898e1202a7cc15517c244241d1864b27da06042a8867aa9eb4424a7a54f7a7da53caa7ac009074553ce382850d0e054e4e5c0808a94af1e243c391c527f6295c9708b4b161e4e4c33e86a90d722ce468f8b1ea72747149fd92e102a64e4c6cf8645074644240c0935ca7270f9420e939294af295c3c3867d29e61aa435c938310f65082a79d1c527f64e3643d8cb294af295c9c653a183524e82a19c00f20454e860bf80b694af4fec8e287870f121d249d08a5716ca53c40a9864527da0a5c3d687e9286553c60088013001e4b2c2fd89c094af53c40c281530c8a192c326853510f6280c5408b4915722c3458e94df096a17047ec8fc7090a02e4a10920701a2295c05b93790e6228148d287e91f8153c608380110026003c96589c119b21a2487c94330fd21eb414b94e9a7da4abaa52c345141d50ce43d94e69d0f444474353ed8cd24fb29d0c7870f1250cc8e293a127f60f9443d8cb3081a10745d65433a38a4fec7f681530c960d9c2ef94058bd203c431753fba2224da29f4c3670bd14e869b48fed02a6367c8d9910926b94da64028d469fdb004c6da8feca62b102498a50b583e608740f34f198a5e004a6efc06f1bbd3bce3019368975b2d2455c8b5315f62b441b48bba8d8f0b0c1f144a3941e26f44f693f313710a4e325815505260a3c01f84d10e3909763c2825d0946156ca02425d8f0a1b1c7798e6304b91c7600981530c950976251871d0cd6097478c847b0ce21b1c23e864b1ba2005c0ab8c1b27d10976251871d175253c4251871d17521e143ba825c8e3b1b1c251855b0c9a1c7485a94f31e32005c23e864b02ea37440ab8c1b09064fea3c2c6c71de64e84a528bad2742529436384a30ab61c74253878507ba192c3388017286653a2a52c71d0946156c36393a10cd642d4254850b0bbe4fa2a19c71d07ba128c9d0941117514e8638e86c71de64e84a7a8eb31af14e8638e84a30ab6129c00b84a90a164e841ee90b50d8e193477984830e9235e4325866d29ea53bca79815703361c1c46a94df294a50caa7ac4a30ab61c7425386c71af219b41ee864b002e12a428593a129e6055c047819b0e0e3c3ca5d54f38946156c38e86c71af219b403894f187ba504278dcf1b1fb951a60289468a94b21fca5254ef988a1bc4a0354eda0464f8c965425d84ba5042a75c6f508d90e26236846903ae0e22a74c157011e52eaa73cb1d161a320c5a454e5807e00ec2f354bda5360a5c729821106224a6c16454058ee61dfc25447858f0a5392363d405094618eca7386c70d6e1ad4a5e877f297552f636386b50d6e5014a7384a30c76156c2548773297522ce94d83a48d8f1b1c35e86bb094618ec2ad94bd1166129aa5ec86128091b1ea7394050946156ca5e94e90d8e12a43bf93f8a9d352f4251863b196e5164a6a54bda9ce5014251863b0ee652f4789cf130f5552f6a02877329ce128c31d94bca9cf128ca0287850ab653963c784a8a9c72cdca70c87f15b9515e1739456a80b5014251863b28b25354a6d93e98c9a120c9f454dfa9362d4aa02d4050945536e35a86b90025535635286a90025531e1d082db08d14a7694e87008947128c23e8c1ea96f0efc6b85443959e0fcc57c42ef846e0bba9b4c6071605455e2bc858710b1307e8239123116751640094509919e383a252cf211e21128e2518f19296e52e2251c4a31e323bcc42f84a529be190a252cef31e32394c2518483094a3acc35b94d7298d12967798f191ca6307ca6d44a3894a3c6477994d50e3a128c28484832972153c94b937b29b2535ca214509894a1c742518ef31e3253549bd84832246) (ReplayFast.packedGroup 6 0x553c03488a51826559ca8f55a38c26558c33e87cd03fe1e4cad180690c8a190c29683672b4a20eca14958b13da02d42f455a58c8614b432280690f9a229460981730bd2559c6e855a38cfa2ea4a8f9591861e1f34ab883d12b29184e105956303fe184c33e9547aa8e514a581c3ad06be10ea309c67d0f261d24ac886130e921e4cac8867d160653c49bb4b038e9219f444487931042302ca788b032b3a43ec249920919ba3d34ad0d45f24a92c0e57f8689160553c63e687930cd62384aa788a5238a52f4322817300e20ae45d3883d100a1c140cd93e08c2717ac30993830cd62384aa7929d0dfe074c0e6883d0b4a01c4a78829124bd564633e95911112208460594bd11062b5c52c959f892648248f08cdd28be152492a54bd8f9a55c4aa283d1061e0a5ca5e55918bd63bcc3359590ab3b027404b8a65096a13c2acdc35f2a222bacaccc40913a5565e2b885691be1553e2d5954eab2b0a5c922958713d9564e4ec822cab23525c1b385deab1f1c140b78644ab1b1fa4641558ba38a562c00852d580324b52ac5c8052855562629a84811b063ca2ac3c207052a0b22ac2c04509e5560e1bd81d708e1560643f89b6aaff14d4521557d90fe2b82abdc87f15ad55e65a08cdd161955de29691deaaeb14b40bf8070aae7196c5064f61a9f23d8400755718a6a47149fd871caadf01b49ae556d829a192aab5c7e919f155a69fd8010a97b0b2492281f1040e48244e053ff829a19120ffc1ff04164ffc3da8b3f156e3bac5a3544397520c445fb53ff84161e74ab1825d2aae07fc9ff88e3182622948e28ba9110652f29ffc1ff04162adc59f8af927fe292c57253ff84161e740ff956304ba555c9ff944326ce06b420d91c528654ffe0ff956304161e7412e955728864ffc9b35443956e2be45a38acf288628daa5ed4bd15c9559eaa283d1052e49144f68e531f824ffc1d3815320854bfe79b92ff13d94ffe20e841b286614cc40193ff0f5d55960aa94f918560ea435c829d001d558e1058864aabf477c729852d253552f6a7d94bc9a5301745ce89911a5155263fa84bd0e5534a65ba859b1a5153ee205840d286553de29a94faa51f45dc5534261808e09824e9d29b2505268604c809b088107fe105882103fe29d44fb8ab31676556444489a11662180c7a6820106c645dc19082b32a6d26863e6866b11c222941d590d883ff07fc105879d09c620843a489a10f9a0974aab89d313e629c49478b2f11062b7c91e92fba52e1f34452883b250647147878e872a8e41cca158535279e26ea91ec6030c9a16fc36c853f2abe48f2947c7cd04ba555c33588e10b5a550c45286a90d4a304ca7b8805251e535400889ba93a71f3412e95570e924becaa48aaf0c06220c7a68aa713a62aa46099283238a3a1c2069561801e40924e9c60314a228544e987cd11122084895835f24fa24744d287c724e21c4c37c80a701823f1c191864d07564a0c8e28e8720e64092aa4d2fb0f9a0974aab84e30e9243ec3e688210c06302c7a693192a92193491e86d92abf1fd4aaec5650e55552644488212a92302c7a4927d040254dc8bb523d8c9a2ea42e086dd0db20a8c91e55578f9a14b42d4866f0ac1552647192e8a6cf4a0c75b9366a5f71f343a4866b11c216b4aa188a52a9e1aa43528c1329ee1fa4402928f14fe22c439694d5002240941f2822325f6283aa7bc8590f5a0b6c15f83149343082c4d0887b168126866be81ff13424c644d0887b21f6180c7a68363104253daa9ac1f51a2153de50194cb1dd649f4a9b535b80da4d6a98cd46520db180c53649a184161e742d6954f0e9241b435486a5218a26849cc887b15f632cc476929b1d232014185840b1d2211b2862c87b150141b6105879d263241b43a4954d181616b4aa7887b15f653dc3f490c4a6331d24aa5506d8e922686aa68c0b104221eca9a41ff84161e7433e95491342550c0ff906d04322b82836c7cd2a8a0a5c1e891c51d0e4c641d341ff8cfa550c0ff906d04322a9a836c7cd2a8a0a5c1e89245238a3a1c1d38153204908760df861120da1b8c29f927083ff1d24aa587492aae553433e954309c6087415181ff204e1234aae86890d1a1a3c4928bf5097e22a4395555d8432551456e421d8e925534605867d2a861f34271821d04322b7486295450fd2425287dc88321f5556e75b8ba893432684aacc87b1691553e3e7825d2a9d26864d08d7d90f62ae24d0cd7d2a92082c4d0879c93c3166c37149a18e92555caa684e3104221ec5408b370d1a1a3c10e805b1342278210ed5572a9a302c344868d0d1e54fc10e89249afb082c3ce8d7d2a91555e11087f70e59555624a94df2aa7152438854f78b5a23b4a7b87d121a153de03881d529ed554614b8070aa9f1f3c29686690ac135f63a4954d181619f4410954b10f6532c1b190c52a6a45dc08687150fd21fd457d85471afa268434c8b1caa9b00dc01a872eaa970d8c85055498cfa082c3ce88652a86551c10c8adeaa8f1f34aa2829707a22e4c92289bb1ca647149fd83a7034a0042aa2cba9255d550e3e6866b11c216b445294f30dfe05e431186450c86066c2968c1303b154b62968560843b2fd410e4d7d91da16b430a952d0dfe1f449f647858e92120c6be8784aa83492c4f0553f8d1e400a10ec005043a12fc39747c1892a1f04388553d9f3e)) (q (ReplayFast.packedGroup 6 0x512aab7cba90fb619bca019366aa9f0464ab1866b17521f6c151867104161e643a48a2304ca09cc161925f0f621fa42c0863f103e0e9c1659111067a4ea45ff944d1106429450e8ae115ba2b5455e83f31cba48fca9fcc6d2a7d551e2d3952caa87174425d8b79066555063db865b0c06407c2e0831f11253a0e1f28e82aa2f16f41914f159e2a1c02a81c07f20b6258ca8b54f1966217dc58b4e499c920e8aa6eceff14d652caa5ec05d28c7265c33353d3944609ea9bec217252949561618e86a30718542ef4f1589fe177a4fac883151920f6546887f154114a63da940283ff19a42d386fe83eb21ec58e411984161d240ff8b551686046433e852903ea1e4c4fa831326a220f435186b50d724b8459c8b0f1112281c542882119ba1ed492a85390b5e20149d24c9b879e102c5fbd463074520f6587883d169527d610581ff16862d2c0fa8793161e2d5408c852917ee2ce466e8821111219f44fa92090562281c5428afd26a244ac7c64bf7a6a219f4351883d99b22c7a0fac5291112082c0ff8b4316962d545038a8510421d243ce8abb09c607d44718bf683eb082c0ff8b55023214a43ce81f527e207fc57e820b16aa14a43ce8abb06d21d245a18b4b0f0a22245038a8510424df410091770a8e20f4a9b83e52a8120f6aab936683eb138c55d867d16862d2c3a488e10d461a9435485ad163e4b841b19351107a3bac57e87b506164e3c9718a7f1f6a07d241ec6a50d524b84470866b1dd6292c3da8ae9107a2292294c20b03fe2d0c5aa8b570a521e4c5878f1519362ce278ac1ff0a521e4c58781190cfa2d545a586a324322c7a422c7b527f514a60ff8abb16ae211459c820b03fe2d5432d83630a51211642281ff04161e7408c86a50d5216b49708f151eeb2aec5a18eeb16953c5618587b5100a4e3a422c20b03fe046457e8b5716aa20843a4935116862aec5aa83691492281c542937d2306453a08cc20b03fe2d0c5aa8119108a238ca5e8f150f262c3c2498f7525f54d0e47188a508e207446244f7586262ce430188e30c9a2ea4451889f1be64d0c55193d306f632a423892e30396200c9704f1583fe2d54422811911c622241058b431696281c54288210e921e7455d84e317ef08041b18eeb0e2a1ed424a81f517ee2ba47ba953697ef0f3c20488a507422ea415a8bf683eb2d0c55d820116961c542468a49140e2a1456981f51e2952f6422811911c618b6335862ca5ff047c5ca484583fe50b40ff8119108a2f84a6e80692536270c3e79576908b19340ff8b570232082c5a18b55108a0f2c9f68b390a520d8c55d879323c22c3a422c64d03fe2d5c08c820b16862d2c5aa874925fe2ce43c28529277210249758e5302ea0554ac494d28a532d0c5aa86031a6a2c3c3c98abb22ee08044468320823307fc1058b43297a046429483ab16aa436455d87490f262c3c4448a07150a2084a788b392a86196492a4529823252f40ff92970fc60f4c1e8852917522f84abb89c2823352f40ff820b16862d545a58749108a2ce4a8195470c8a190c9f887930f9a01a48e2852d161e0d9c4528493023220ec2f487ad285237449519466aa8f07fc1058b4316aa1934aa149e199da2e74490898f036e2782aa1cae915fa0eb4aa35503a97a07fca81484591c22112a81c7cd29ba55c45d4954f279d52f60ff820b168652f4a819542aa9f18fc0aa94231385540e5ab83ab16aa553cab787b5058e224ca749502aadf01a45f089c32382562aaa7c3ab0c9a551ea3e91e106422c3c1008793157552f6a5e954383fe50b2a5ec1ff297a53765f0806913860a7c72983a7034a053475c958aa97b2d5c57e8b5510fe2ba43268b571492281c542882125fe2ce4301914ea79f0a5c1d352ff8cda4fb475c92ff052e200c40292e102a60e9a97fc2972ae23f0492289c2907b19ac94b88a10b56097497185610c820ea417382db10b118b6316883c9f6f06b47db48458cd6229442292ff18914d6e875814d05ca0e8a97fc66b2b1d0a3e14783a0a5f71f348e292fb114a192482394b928b20f5c9f052fb8f9a14b497447e58fca0f54452483daa9e1f3403888a502e61912316c7e5114a0f4403586451ba20ae40349543238a1eb426d883d100a17a438286ff27c20734316484b802643e2309d29b081611b21cdc90f2b0907feab1861303fe547c3e6825d274e4bec296952d2146212c41e839b25fd4bee3e6929725064714a6e41ff83fe184cab1951f2b225512309c6132ac607fc10594bd26b6514c3e6825d274e4bec036806f2a5a20f49ae53a7975218eca08535b8f26551c9ad8b07289627dc53a888910421d24ad08b3113ea49529adc8890f260934410935b1106276c52c95272b3e2b5a9adc7492a8e5684779954d28ca568487d874918161f3444488211e9a49549ad88b107ca55bc41d88a5297214b49b3535b8fd21fd43fb935b0f9a20849b387ab035a14cc29a958b0b5e4e9c9e75255a3c233745f3865d24a94f3e0d6959b13822bac93e8fb9279e2e7420d895f16ea2b041808d02aadf4d9c75b956eab431f34470954f2acf4a5c45255478f9a19345d4863b2822559aa5ec6132ac607fc10595470e921e4c444882129e23bcc6059465110643eca5e8ad70926337490489f52b4152f63c994bcaacf220c8f08ad68c27558c3e6867d0c26568c9b6866b11c2) (q (ReplayFast.packedGroup 6 0x362c891852d287a041c743944a937b0dec326866f1752304c18686032b0e26f40768b9902592836696820b02321e643cb956304ca0c0c1bd804b0e9246cc2f5850d0a16187463182171c8a1ed45068c130cde54b2506c74918c6085c6058a0d142d39163f58e450e25285ea9694ff224622943a48c63042e373caa687eb214a302c1bd8431049a43ec50b807102b607448e3949514464a8c13d8185028e0bc43228833105a19f42c887bb11620b54a81549583de1eb4137881f05da119a8e3c21304f60c1c22a881f26ce471a50bc7eb06f610c408182a3061a561c13d8a230f5a285c40f84bd2b121a2464982cb1f3e52544584a0d86f610c4081864d17520a8c3ed830d2b0e09ec5118b93142e56245064a17942e49149e055898d12324c8d586dd02c6299a506ca0d248a49fe4418adca36734b410581190f321e5c02591b30f6a49fa89ecc2b0b66192432283dd227946ce8d98d2d041604643cc87972ac609941818f99809609746c58d8f1f3214428d9cd2d041604643cc87972ac60994181837b009619bc5d487db061a318c8d982171b1e16cc13d857b14461eba91ec155011534b610581190f321e5cab182651a5a304c015866f0a5a0974908c5611cab1674a5d4d2d93f629e418187491caa34b42f5861d26e62c642e7872b097612f444180d115c61cb410b8ba3262a2b32696ce5506062ccc1bd804b0e9234b43ec8b8903a204c4097817101a21e143958c9309562c642888c2b0b6534b63a4825d2422362c6c78d2ca42319bc5d4830d0e5a1cac10b84ab04f614445118d8f0b6615ec3d74e5586062ccc51e89fb14f2138c3a487e90fea1fdc72a85eb0a1a142c30e9373163248f47a68c9311062b8c90887b517121c4c938815b04061be45ce80df16e94846a9694ff0f5a448c51192831d0e53f420693ac9cab1fdc3fa87e906062ccc1bd804b1caa48445c481d1025e03446498b19120a22ac6fd8acca4231d2412e94ff1b161eb48918d8f0a5a288c28884ab24221cbca1e8217254609ec00d8307001d395651e8a7909c619345d487db1f82180c12e8e5501a2324c58c94f701da006a72ac12d025e02e40d885c50dba1b8c24a868f1ca90c0e1bd804b0cd623940eb8623180e53cc84886a50d5248c49a48db484cb558c10581190f2e0994181951f175e54fe12e92970cde14b4abb952d214613fc24089ec860704641329563060623dc9d18b890ce2546e14d951ea7470464ab188a52ade547a181d5630cd60c0c5c487db2a3e053495786a50d5250cc1ecc29d074d0c0eab1866b0232082c3cb825d2a8e53fca39947528663a1ca8f4265aac609944508119060654fc132951b04161e5c3cc804b2ac6448c6c58d8f0a5a4a5ca2593a3201e56241ec817902e605f40048ec31ce606ac30e86caab130b0c15f827aa7471fac02583752366220c30e8ad515ba2af456c8689247d0c0e13295631142082c08c87970c4654fc132951b0f32012cab1874904ba551c94b944b27460f640e9817d026204a41ba80d111062b541818abca7471fac15f82c3181642946318dcf042e12ac13d93a306ea220c56a8ad9157a552425d83f3174637eaa9fc2652a36558c08c88a11b165134760c52d252d0996a8d95630232099447b88a50f6a2e240ad829b289a512c10581190f2e138c3cc824d0e921f163f58713004649c4852882d105655346318dcf05520b3c29f8c7f0aca11d46768b9d129a25ec5ca892112be08b425f80df05fe0c0e1f98dfa8537053476090ea84cb546cab1820b02321e5c3cc953f04ca0c0c14d87b50f8a512c10581190f2e188c3cc804b24ff1fac3a4882b0b1646ca3e2c1d300d6188c02592af0d4a1aa43e251b38e921fac3c28d2ca30704bc9188db508364a0a14dc30303a601b4311804b0e92097445294ff28e651d43e2829b068e0dd4a2587eb0e56220c2558ad5157a14441f9923f0dd60cc48c185c915b10a6e09781311b6a032c058829b27cd1f16036935b250636d45b5842c86072e2412e94ff28e6362c296807128ea0c0c16482970522220c90f4265841604643cc95632a3654fc3cb862300961d240f88a2304ca09cc93f806b04261f148d9554f875a0c8a8d9c1d3026205c403587ad0f6246cc2c0881f234a1a8c96f903d246149fe0f88b891726362c891925f0a5a1fa440f80711d0e44441518207067a02249d480a717fe42944418a1d15c22af4389927f0e2a123472e8902aa7f22243a48b4515ee1e14a9f954f00da56243da871324e2080ca2681d300d6056c4fd8a790d9e18c40a692af03061a8c05c8b190be21254a5e85c0ab1353fc891888328ea2b8ca7e8e872759553e5c48d8b110614b45718071052e0c0c164553f8e9207c4511826f19ee1c4c57187b5248a2e4c00d90eb2b0e55dc038551baac6082c08c87970f321d245d4866b0546553ca8d83d1057e5134ac4834706ea2ffca27953eab13012cac4827aab1f0d7c57a5589a89a403ca25551baa9e0464ab1866b17521f6c151867104161e5c3cc804b0e9255bca2695890606561c164951b04f60d1c1ba8bff2a7f42944418a1d15c22b7456a8abd0e5a0fcc72e923f045654faa8dc1192ac655bc5d487db04ba53fc335820b0f2e1e643a48217007a0b8c12593f92a3603ac92483e50e5a4ddc45843038fb6271c181925f0f62160440f55898fd6) (ReplayFast.packedGroup 6 0x138c126811f15461844872411f80962d445a58b39168629245038a850c62180c4cb88a50756362c28d8d8f0a5a4a5c57483231f7633dc060927d0df2285c0fd87b919da26145ca811f08f22c7c255861d0a21265e5248a850c9a55bc7e38ae91f7633dc181c6f90b7d024e105802d168604645a88b551492281c54295630f2e1e64049830315461b3c44487490c6244f43da8b8902b63c52049c02d15fa082c5a18b4b02322d445aa8a49140e2a14ab188890f2e1d2431880930f6a2e240ad947d171a080c9388a17092a030402e8323075a249a049cafd28fa024c55189f5018e553c574409396a22bf45a5947d0d9e2d0c5248a07150a22243a486310206024c57483ad19ee3eec93e83230182285c37c87b9173a01744a089970cce4f8c58f917b15a633f48fe89bd8312070a016c02d041604643cc87972ac62cfc4de8b2f16762cf43f5824d0e923b0454c8e55230646cc3da87d917121f6c740945302b61ed4416843106ca28d453889f3029a4abca84867d159247b4256950305560aa44f451b3841604643cc9563005a1e5c4de8b2f1d8239548c1825d28a61f16a7f87c51b15460e54c864d1f213b06016820b0232558c59d8b3d0fd63b043ed87d9230622c444183e526ce2b7a8c1c67d2a8a514a760c20b02321e643cb9563005a2cf459f89bd165e39547608e5516762cf43f591831162220c1f28adf079e4db494151838cfa01a432187c528a53b06218810313e619343378ba918260a8c3ed830d2b0e180c12e9589162a53dc4dd8a0d28a5395647b888315be0a6cab788a51d8252e24dec9bd1ca944f6472866b04ba551c9744e5591062b7c14d89f58cd60974aa38e55252e4a8ca7f912309c126f659e8b3b0cd61fac025862306062bcc4418adf01261f645c487db175e074c957867d0d461a94354923f23060dd456440938cd60974aa3929725464a0ca7f912328ea3a1c216917b09c100b601695630126547c14dcb890ce20a6a049c09304ba00b408c956304161e644de89f52a3d285e38986f90e2127d650b853513e93ed69b68c1293eb285c3e2c52d13e9024e0498119005a558c105879711ee4e8ca9f951e82e303e4281863d016d024e01681712ac6024c3ed87c516362e240ad87b50cd61b3c54f8a7d13fe22243a486311f6a2be41eb951a9f6b1c4424a8fb4a12f55244904fb586ba031c6aa905129791f1635195452a3d024eab1866b005a0464105879704ba551ca7f912328ea50cc88893672a3d00b63e29563005a024c5c4888305362b8278ac60b01872e34388820301851f163a4820b02321e643cb84e32ac600b43da824d1712056c3e281192ac600b40498b89289a0a6e5d7829a8187125437c805d28c63f1a049c7db175100b612e81712ac6082c08c8797005a024c061944b252e4a0c88890732246041a72ac25d212e3c52049cde7153500b612e820b02321e5c4de80c30e92082c08c87970f32558c0b8825d137a46cc0168c13114a53fc9f288e5181627d4a2687eb1b9e318c85290fb11062a3456c8d2d018e1a246498093005222c406a82d514b527d68918c13250610348e3402d805a030e2968e552a5900b601688f701862292016d3e5005a030e1d5913c805b553460594ff224651d427092a313ea51343f58dcf18c6429410b8365005a4efc441947b15b244447da402d910615bc56a8ad9243e27446aa8cff0b92031c16589210a8a030c01652a3a9fe51d489188a525063a1ca0180112a02551401c86e90dd614428d9c9bd02e2558c10581190f2e1e648d992a326db14b46c552a384ba425ca7b8749287a448c8e3944d11061fac4ed8a1d14b22a3456e8d2d243e182c06393530596444410b8cbf0b82170c6bb927d157a197438791ed1d023f2a8e3cc13114a4a0c74384510106500c00895010072471a84bc8e52a8e18544529297212d46ce10581190f2e558c4de81711e2a23dc45283ab1b1614b489ed29711064e5278ac25d29ee551c351861528ea1914a988f149f33363c2d9857b0f5539167c88a8c9b6703242e04d2d86ca2a32506c297248926f6ab1866b0c9a05c408c956f13ea220c7c88adc84cb0b8c0f6824a82e305c408c8a7d1482082c3cc87972ac609941818b350e9226f458d8a0d0f6a1f645c4815b11062b940a69509159e1c4438986f901c2324a506c20b02321e643cb95630606012c12e8a0d0a1a220c57283cf1a5a54b450b92830a6653ea696c3cf17520c34a7f9594941b2c6c9b68a0d16b6172c25585111b1e547c50bd0a323be53fc4f64a0d96364db459a864d16b6172c25585110b16237a4dec20b02321e643cb956304ca0c0c1bd804b0c3a285c08c820b0f321e5cab18265060605c45a3825d137a18747cc8b4c937b53dc3378ba918260c34aca951e82e3082c08c87990f2e558c1328a0d06062cc45a2837b0862040c3a489bd0bd61434285861d26ee2c5c2e78d2d01a236cc3da87d91712056c0e88e73017205c42e18a3914ea220c3898ae10df254240708aca9b6754b4609912328964a0c743840d020d26f61818b3106f6012c4de9377162e53c43c285cf01a2172c09784ab036236ca696c9f70c9a2ea41519588937b0c0c1bd804b137a285e3ec8b890ce20744098812f02e244f24dec30316620dec025825d29ee26f450b80b3879e304c1eb852d0c9202cc6e8812c942f))))) (q (q (q (ReplayFast.packedGroup 6 0x4ab4210842328664e8ca6c53bf8a664db4a8c8b86a74700b404992ad0842108ca19939190864712956c093005a4ab49c88dad211637929c8c093005a4ab49c88de5272b1f3488853919b5a00b29bbc80f11794db675c91c4a55b024c951cae5252321fc5a9528f8c9a1922946c425286547f62f88b1ca3db29d4ace8a60a38f004400989baa3672c1459d8cd91629460e21288bca27b17ac5ad94070d6e37342f15095884e32ca82cc6b70352069408f864a924f16f438a411f8a064fa2049c02d1002024c42187cd023e2dec493502383aa1c12493c02d124e22ec35d9165094632ca7f8c37b08dd128e43f921e823f024c3e8802d023e128c35394e8894700b40498843023e3ae40a68bb7100236243e687b510422d6c45d86bb0d7a128ca6b8013014a32cc00895730e6d128e35e86bb0c9a3b8431d83a317ba1084a0a84a29853108479b8088823f047c049802d1002210c6c487cd0f6a2e1c45d867d0d7a1a9c6148793204621fc7f893dca0474a3c56f4c29a7062ddea10887f15ae2b8456e8d1f15b1047e01688010126210c6c487d10f9a1ed43a493ed0f8a536445d867d0d7a047c27187931e9230a45bb8ff19a8232ca08fd5792046047a509d46702ad213660c86bb0b5d18b6036806f2981024e50980930f2600b44008ff1109a18b4a6c88bb117a1af4ac59059114a1eb415c91f4a0b32ea4337830f0b5e2162316c02d0d4e18b2426c02d10023fc46c48a1301261e4c4268ef30f8a047c60c867d20464092426c02d10023fc4426502599b22d22811d4e11a3e55f260fc535183d3fc601688c910c9284e0498793005a21945e188c9100210842118a132b163bcc7f84a139002213635388ba8947003c502899d142600bc4b8914e812700b43ce8093109a200446b89272b16408c96a8f0729b222f41f284170945408e40088d7124e562c86885a31e0e22f41f284170026128a426cb7b0059024e0168801012621344328ba917861eb4839958b23e930a643f8da917de2b52426c0930f3a0974016884d1192555c5d49566909b024c0168801185253040a6884d0d76408c0169095109a535c35e86bb1e92200482c83ab0f5a0a7400990251ae226ea84ad58b0846368a82cc02d109a1aec35e94d7116e0e8414e80131966029481289bb04022fba614c02d10024fb47708c2929b2408e81188bc985300b4614806d298130a60168071029a213445b9282909b00b48f48c292045024e016880100d63f0484a80931192536445d88bd0d7a213431d88a505722e9a426d39100260294007921f251a292c4dd4093805a42544008fc104220f6c04994d9117622f435e94170026082e007820a812700b40498ddf212a0f6c4008fc10422213414890590d761af465980132849416603491e9041641647655095805a200484a44a3801e128a822cbbb15793fc62118d891176536433e9415001e4b2c0838cd913813ed64498e5590fe52326f3c6dd29c1362635b88ba96ef4f74abe93db181649c443f954d14b22a9c55e848d2a69249e20c86bd11811f16a368b1c84175604502411faaf62c3208cc0ed007502ce45b92910c95024e4008d88805b047c218802d01262ce41058b43169604645a88b551492281c542956311121e5c2718799049a1d2431880b30f6a2e240ad83938e2607ec1019271142e12542468b9d00ba253c4af897d124e044c17f882d106a1fb482d81391e6a037c06e84bf16ed05c6025837b0c3a05da089c7ef0e5a0b3c41640b384ba00b408f8093167204641058b4316aa29245038a852ac61e5c2718799049a1d2430180b31546031c1b281710f8a2ba419183b7076a35dc7f881f1121e53fc8918d8b009214b40899077142e029c06a89c3163e50f4a4141719bce2a8a059c25d023e024c105802d16aa558c08c87970f3205c43e280b31f6a2292059c17101664ee48918eed25c2444473740b395d205c41bd804b16721d24301825d16862d2c5248a07150a3eec059871324e2285c0f8848d132e029c191838f07263cd406894ff224605dc4e194830c3a3bb458f904515a502ce59c874915d22d0c0b8837b0096180c12e8b510f7241dc05c80b31caa304c230952d1d0314340984e55963e02e41bd804b16a22d2c6c591230a5a395403881d1024e060c9ab80ef1b6a44449d84e55818202e459c8b4324fa2a145038fbb19da26143018a490c620c34ac38e811caa16f40fd92fe81670dec02594f70c3a02cc098812d03a211940768dd113861924ac392aca0ef0c94837c70f0b8505c61bd874904ba2d445a5866f1752304c151830d2b0e27d4574817108e211a40e5911129fe4b8421789c30a6603ac521956b068105c659c87490c0619347e3810304ba10c45a18a49140e2a1474093b90b7e170424680b9019205c458f8bfd1e2a3d3450b8b9d19da1a2c7608b9516ea089e113872c9e2b299c2e74ec18fde208c8378b7482e353dc0b889c29d032ce43018fc7168629245038a851f76285c3dc917f19da02e472a870f0b7d39561bd804b16862924503940f064212341c88b9503ce085c114827b15a6288c5c989c301d641dc73949f5852e28345c989c2823f00b4049820b02322d54ab187970f3223dc57e8b4316962d445248a850e9251f43c2811f0f6a2e2414d8b8d24e2056c57483ad0646265e06086f8823f2ce45a18a07150a) (ReplayFast.packedGroup 6 0x2dc43f488191a7a2d245868cb31a9e44be6418b1c9a7b2dc401682950e321d2408f878d1daa20642518d4f1a793f0632594232869353e82c8c451a9e0d9c325864303461bc46254d4f8bd253bc8974b71805a0a5438c8ed5023e22ec46287ab11b24444296853524a632cc3e094291d8e06a46a793a91f820c8c5b88086a4a700b446284a320b250a476381a90c8a3f04326808710fe02dc56c9025817246aa76ac8171da93b1e9f691a50c8511462c29252823f11443f482952a16024c01688171032047c3c6871f1b2e409476384e1254a4cfc5a48cb315724b2452f8ad0a67f206440b87e909465264964c4271dda4b22952c62b25494096a7b85031b6a068c07b80fb0076192c12487a903dd3b1e0348b779bbe2dda08fc451005a206440b87e9052a1d2408f94e7052a114401688171032047c3a48d3d8fd2527a08fcd3d1fda377c32186450346047a69ec02d1fda41645bb84db280a52825bbc53500d2548496a44519a7a00b4049845115a22ddc55c835716921e7c5738a8114061d247638bbb163a088c1ab833301c20fe41fd8d11072a42d452d4b779a7a00b4049845115a20a543a4878d267e2ddc5868b49163a12d459b860d1502280c7ec80e301c2372c81284850d0e2de439750458996501a69ec295270a1e34016809308a234f443f8ae1154e54348224ec796ee132c6cb8ec6a70b0a54a858093005a4cfc5bb84df148e1c6445d88c5222223e420c9384a77b50aca288088a70b0044007958096ef00b445d8b7711f14cfe29987190f552dde7268b7720b2105c2818feca57b14cc5214451a57a231214ac093005a229c3a486310f2e0a5499f86cf08a2280c5228a81169222ec3f48c4f23fa2c745fe872d0e56205c25d89a915a208ac5d18d45103232cc0c29256a67f0a540498797005a1d242288b4f140629145408b4916822b9c59b88bb0fd23ec4396872b102e26a45688e5d0456313c58e84bd09762e8c6a2868b212b04d45ba4c4f872622fa4d4c8bf05da42523c2c5331dc9114614a80930f2e00b43a488bf11760f943f482ed0726205c3c28451107710642514785884e128a228c45113de55f4396887f0e56296456c8abd097a12ec5d1439385da41642818bd724a636d214ac29516922d04016839311b22bec049883b0f321e5c3a48785163a47f4aaa8bfd1692236457d8ae715022914501863113521fa4395872d0976085c8fc8ad1103232cc98193bd154126a65408a4514061b3c46283e50f822b441aa91f7234212349f1927d29791f0695f842519651e165a487490c2a501c2f184ab01a21cac3f488c507ca4164659842513522b4214ad57d005a0e4c46c883b01261e5c3cc933f116a1fa436784e30e92313c3e093db10321fa43a4872d0f0a1cac10b84ab148e128c19e9249260e09cc01d81ef0f520a549f69486989f1d2430a8c4f280d0f7e5d382b907bd1f0643f954d15be276c5718a5915aa378456c8abd02261f0493885f117fa0d5424691f707e2242c4c88599106a0bec21990070cca378a99fc02d0726236441d80930e92231499f9384a723067c0d4812ea70b23141f2887f2a9a2b7c4ed8a5915aa378456c92710be22ff424691f7157a4afc212921ea67f0f940498797005a416428180d11b6a1094228c87f15aa26a455e4393812623e441d87970f3200b43a484510fd2206445a933f169e280c5228a8116922d045738b3719661cb47d881850e56085c65f8ad1072639741159383163a12f425d8b75174604d609a87bb0e260aa44164393842e12ac59b860315ce19341c98b1d29be12f410b8a81148a280c65f8dbf15a10e4e3268b370c062a045228a030862138c12688a70c6249442f48cbf0a5a03c4568867b1542056c1ac8393018e45fa99fc093267d4e0e32281a30a0544e60078011227226ea99fc74910fe2b7c571954115b9114604988f9107600b4228933e9b7f1234686834f06420e3c6df4451812620ec2284bcb8a5a2f2a228c799005a1d2422888c4840f081c0f7826b2b0d4cfe8eb88c4a4070edc82d51d7882e10646594e55861a119a228c8f9082e106422a84510026003c0408011137600e400d9385203d2dde20b90591b6920ee049802d102e14cc41d8ee5109b157c321483b8a6600b440b87aa8c5b355458e4093805a18b44269415005a024c426862d1076218c40087cb16ed20ee049862d005a2134a6c802d10c6210c41d939116ef475cab887ad28660a7c5b2484d812618b45a3802d109a1e1c35b86a727062c6c33e8cd9161521360168dad254618b6049802d0c5a218c426867d0d761af435b86a70f0e1f2ca07956900264b2c87c800f020e347c4e0484d812618b401692030f0e1e2440087cb23ae55c43d691c5053e21345b292cb001e041c8b189c1137212d43ae4b65884653e4043484d97563fb2316c0930f0e00b472a86bb0d7a1a9c5b288c910021f2c316884d0f5a50ac99f90d128320a825b2c02d1caa024c3c386a70d6e2d9433e8b769cab00b46d68e54a3d3066c0b793e09cab00b48f4802d1caa3062a0bc19524ad4e8e0cf84289c97392c55583571585395604987870f1200b442188d511ae3bcc41091c52222395484a93dc9cab395443f89db143a29648a7d14f15a94ab631e910881274ab4049802d274650566f2940fa7f63ae40a68bb6a74700b48f48093005a)) (q (ReplayFast.packedGroup 6 0x140e281905995c22fae43f8b48935326a445d48779b6a003c0bb4503823e2184946811f282a21dc5f590590f2a140c30d85df1b9a234c89793d6a0b3416408f4beb90ee5054946811f17d61e549c18ab915a20d2c11193bd22b94e0e08f8795225f21fc6e44beba82a047c9468749225e2d045868b1d17d6372a897d28d28a12fae64187e917d521dea0a811f251a1d249c1887728963acc46883e5117644bc3ca94a31353205c4d454a3a75e2cf456f8ab120a62bca9d7d4a310fe2a9c9d78ad4a9472b8c55a8a4b15ed44be3f4912f084e1094a51881726224e2ca55c00f1375528e3f4887f15b240f66728ad690ef047ca5185030c3603e407d85df0996131c6e68db529ca21dc212903ca947047c69e8875117e35046a484271fd9512ea25879529464eae9d58ae6a9474f6c3ca94a30f6e21fc6eed48d1bb9528e5718ab5017a2bdaa25c749289651469ed943b0f6e21fc7778ad6a82b047ca0a8795251a1d24a2890bb1e1a520aa28c11f282a1e54946874928a221bc69e5415a51a527a664d41510f61edc6648b0ea943191432183672799527ea4f93c31e16220ca568b42a93f51345a8549985d2092aa4acb4f0fd62d5a897d12f1619521e4758468a9072d3c5868b57163a51ee3f58c82a8eb18b455054638abe1f9aa28cf0d2897372c5a0543d956a2cf45668be9153950d658f942d9aaa2a8aa12cb4129961c4aa0cc31708dd5056a298b42a81f00449d650599a7a21d445f88bb20b235241768feca80f124c5874d9190f6364458754058a5a19a432153e1a22210aa6e5cb37163a17b458684931b954ef646988bf1176205c8eb53bb91a622fc45d84170832205c8e3c00f238d4e1646988bf1176105c20c8817243d4e0e4698ca4a53b52ac570528d823e3244946942ca49f493c548528d823e32449cc4a9191ce1e3c3c8805106fe075c312812f0e0e48c40d48a90a49f0dcc3c7879100a2075c312812f02624a74075866d019944f60f4803c9a7b34f42f150bb8c2e312c69ec5df06ce081a181cdbf16fa205c62742078c86493c325411f823e218c69e411f8606081c08f802d102e2064a1984191a7a2df646688be872701a4a1a86448607047c57c8207005a206440b94331a7a0e4c5a38093169a1e6458d8ae515f20eb440c8817286606143f48a7d13fe1d2418180690c8a41cc0a881a313da07849248acf27520f9c6d290bb14b61caa181cb1b15ca2be41d68b3f14fa2904326866b16b62df456793a907ce36941814b7d9032205ca19842716f90e4e10380930f2e047c572802d0726140c07892a901f62a7c59a8acf21f30f9c7f050698192265a103c02d1a7a36fc1034da581c20cc2103c11f005a41a40348b870c8a190c296913d023e00b48348b871a7a1ed457c8ae50126469c1038acf07ce2cfc3cb8a7d14821d249d48da516b60eb487c95170e2143e62e080c121f144f6a1493bd286536966d28502a1f317040648a1696e30a9c1cb43038b820ecc0648302840f081c5b850699a7a2ee4016500397963b9269ec11f2545313e20b841928652dc694688c494272b7456a8d5b151928065998af71ab62a724aec08f277522d621288c4840f109c4624157811e005c29781570c95047e08f8093040e218c3cc428b814a33dc90f4207823e218c08f8093005a1e5c10388cb0cd653cc8d38817103247a4322420781261e5c08f802d0e92284c3f488171032081c4668dab227a313c45f83e5083229fc0078011002636d408390f9243e4b2c8b19363133a26ec017897126a639741158dfb24fa3eec0718bfd1f91081e0168a131032205c0498797049a047c444874912ba19140348643026614b43d187a9116a4ea45008b7116b60a2c8398207113222fa103c14702a201c4103808685170b341454b718a064e0c6da4a01914e18c45b848b59a7a29fc0078db514020d1445a88a49a7b41cc0d1924892bb047c0168819102e024c3cb87490c9a2ea444b889f11460a8c89e8c4f117e0f949c48d3d2752400c5ff906912b9400e3f48adf13b628745708ae314b22b7490f8abd0c0606149a9822904561cac801933f8b2215bc36c4d3d917e109c9c5800f014a34f490f506996060eb467b82f103e20b2414387a920d20e5a929cac71f222a2a6dfc8cd1175284e08f802d1176231444b889520ae19140348b8720e61eb429694512856284a4acc5452aa50b3605283e722c50a2e5ff828b15e62bd45108a5d157e2bc457680a512ba49f41988bfd05963e7c4ac428b875a2c0c14582cd072d25765798af5144229746df8abe85172ffc1458cf692b3038c5ba428b9346268458183ad087a0c8c1cb816303ca0a2c4ad895912aa24744a5895d040a0c043dc8fc1892a1c426dfcaed29462ff46df4d3d99ee53b44dd899d005e25c46864ba1875a2bda5b8cadf13b62b8452c8add15aa221c301835f1e9a49f47dc89088e3f16142c0848101150c6e46c8ca4852b1bc4321411f823e1b3c14a8093005a1d2469e92530e321c7c5b887e910320c6c5a78a0315022b9c55c8cb3030a3b1c964836305462bec17e9107075a3ee441684430a8646c45d043db9282070a18dc8190fd2128c76392c906360f6c16487a92a1e190c7e0864b2712068c1a29498a59323648c752a5877e4c8a929c8170a66353e95e93ed0c8534f614a811f005a1d243c687191daa) (ReplayFast.packedGroup 6 0x54faaa3c81111a222ec35386b1117a06b4a9fc0830e8e025417287b32222154c8f5535f8662038c070935ea00f454480350e586ba439278ac5ed1e2934a67af8d28a4733d7c91c55318ec2320a179d0a505e534360128d0ca4c3185493046fb91da1bea7b0c1551ec13ed64448fb499370c1c64d536381024d8aa63c5ed13d9044e3a5811295232a4468a54278816531a967c1a5284d3e1640e92ce9c571e9c7154e0191da3e12628c8e91c012f7e6288bde94ef1afc53b4bb5853e2ed2898c5ed226144e60099138a77f1aec9df5529882632fa9ffc67127fd4bde97b812aa03f1d7c80f4d5b8c0a356a928c6b724a13dfe4768f7ea5030f3c940546786be13b297dc8e325f530a640c8c28a5931acc9645389829a519a9a4d38900d140561b793488beb17d480a4deb8b5a37aa7eac2431fa93c6e1c68f1a99471a8c65147e591c61f92a90c6a7234d147e29e851ea69b1ab49a651b5833646d25c7c47d171d46fe16391be8607220c1818b54aa372e746768b75044e2e52a8cc8831b5a2d52543c37b150d543e7c886d90dc61a2c0e0541f99da3f245ca868b283d50e68338496a3d320cc36a84409feb0aa41588d070daa20d27dec3eb1f793b2e67b835f1f7e1d4c1d68323019203045148a6513ce4f0c742ccfb10c62c5267dc75324fa285c0fd87b91f9233b43f68cfb17292f16064865d23552ee604c809b0885055e7fa8e8509862d6c08f8b3515f24f1c6fc8a9f02ae2f144f6c0c90cba17020abc34721024ea455b804b2a1e055c075833f0682109c21280831d96205c5dc415793da01a429a86711752192c1038b89019a055ca1c91e91ce5543e5358233084a4b1aa85c68b293706dc36e42278fde089a5e2c63110c6265e5a683ad16362d1c53e8a4113fe2d8459f8bc5132d4f0e3f789490e59265e1d683230642080c0fd899727861ee450b53c399da26145ca84bb22514bfe3f68b74a25311e42e586870a453a16261811f22522b94573948d15b22b541df93e30906378c7da8e8517dd44a62619291296e4eec26188f916b64e6408f8631075a0d7c43f8b49140629145408b1d169e2d5c3a98cf706463eec7df81f117fa4bfc5a091290f6a26a4568915d07ce465c1148db91f9144a63928483293622ec4d488bf0c9a206489452ff81823d3493e81fb132e0174676898b25fd3fd62618b5b10424f0c6d68ff515c22b9456e8ad915aa2ba4344835f1926172c89584bd29e6287452c89db111253eca81c86315bd53ee9de927d0002037c7e454f387ea1fdc4584ff589864f0c6d6882116b64f1ca7d94f31fe953ee4418afca9e722241d6835f17fe0c8c7dd80c110c6220c5a58a49150a4ef45a153c39042130ca7993c32733229c9cc54f396b629645728ae7143a2b74a468ad50b8253b65378beea787130c5ad93c3296f43f459b53c3a7864eeaa0ac7cb23894f0e410811f075a4a441af887f1692280c5228a81163a2d5c4008cf706463ee40f880c1277a2d043e587250f5a120c1438e1b118a19341f2864502660e5a9dec74d1e9a49f47c68a16a77721fc57d53af9a360eb48d88b528987217c261537fa6fe2b8a736c5e31cda17a28f3c4ab23cd4e8e30d85e32a52177a6bfcd7f16a14dfe57b83ed26fd4e0e5518fe115f935fe5a18b1f16962ce46bf8b0ea3a350545a1511d90ba3b3c2d744c390c2130a879c8bb117e536440793e8a17729fc1414f518c4e3d4281ec6251e170e0443c4df9875a42e26eec7ef14a53726a2c94ec999325744624cbb951e0f9c54541d991ce16b40ec88788987130c9e185fd098737742618ee90c2e178c43f8cba9947185c2f18ca31dd132ee7858ca391a23732261c4c31bba047c6518dc916762b7c65d8b05167a1d549dd8cc8997732ec4418b429b93377465188eb023e21fc5708f0b15b222ec65d87e920793456475862506fe21e265dc8eb0c4221e41bf837d009a3acc65d92c9082e474422785150b42004c65b4ca3a7b6130c6ee811f10fe2b847858ad91d66234445d87e905da339456b862119464e8c78588d110f21c0c3268dc91aaa0e04546435386a63452651c4c31bba047c43c8377293e3acc1f293ae898753cc1a384c306fa0dfc6518adf21e62a62651c87f2705130ea798ddd11ce047c26186170bc642ec2d681d999461c1c37f817b033a0762261d4f309860ddc1bc8df927062b7a6fcd4f309860de41a38c912779130e6ee94f3068e21fc56f8ad5157a130c1c094b7154d130e56c8ae1023e2a3488e8ad70c42130a651c8e70b5a328c37f81231bf1130e47385ad0e0e1bfc0bd93ed03b2023c26187d110b953ce6ee811f10fe2b7c47388790c422b5c2498625151a17ac67f46fb86260a0c14281e924de084c23882c50df54ef61dc8ccb10f62a8a9c2c349069a2a3a6eed4ef1bba4ef4a778ddd10fe4e126eecddd0bfa53ba6eed4f310fe37846ee53e98c363fb40d281a927d2192aa79cc9129dd53c659b887b1671365e313804b1af2365c28c54ef9e1a4f0aa76c1eb0f61539e5ab8afd1a362a8aa6fd39915d1535e58e91431541532e6aa8a8ca9833f8457d54ada51a2d0aa51d4a3030205ec23854a39d7219ec2ab885ca8a339dc093544ba6f25082281c0f921e9047e08f885f0a05505655d88fd15454f5e5878aa3092637ca9c1caa711fa2a32946cd35161d44be5878a631671))) (q (q (ReplayFast.packedGroup 6 0x103c42f95d28a13017c58f885f03e9017e422805f11d2208443381571afe103cabc94d9117e5704083867d1c06212c50f8a2f138255ec2844d7f90ce055c480884500be218442f942d0bda35fc32d944b10f64a347c8957b1545512e2f68ac916861a245178a992af646ca6bfc5ed26f235fcabd944aa85b2114433815708120dcc19e833f13a601b403787cf2aee4d748b893410f223a746cf4d7f95a2452c550405f90c22114433815710be017c469840f117e3b545db95c12ba219f4ad98013109636d4701800f143e28bc01c89c1228e0dfc313817680bf217c43094f10bda017c32d887b1afe4dd4aab942cabb30344649405f90c253c4422886702ae2d245ab9379169e525468f8b0d00be56848a58aa12bb22ae4aabc7952aae365a02fc37318c2034402f55d984461d5c3964b65ab662d9496555d782aa10b40079501074646fc8e255b3976e00449cd95b2a96352c45ab55d5979601c25e3c7e728c62f1a9fcc5351b1653fca2c93f91af1270e85189c2aba72edc5ac95b32595094e3aa8252aba32edc5ac95b3020d573e86d84c09c0702046da8e0322c515a67af86d90ad2476e8ed87faab9b0eec82d40b381661ecaae5c3bd1739572617e8abaab8f0fbc17a8440ab8b12ec3954509953a142446794d92b82451aae1c14d0751570635e95bf884622fa422c86110893ebe3de8faeaa7b20cc17a95bb0d1e1a345ba953d207156eeadd86e0ab7b06dc37055bb916210dc419456d8ada2e72adcc74b10561b447c84d29837e4104694484590be2112adbc2f5105956d621195b2985352acad991c7176f30a40aa8bb6ab67054c6d18b64a95710849cd8423002652aa5b2c08d0d7a1c745b255b18842108c052471d8a6a1c72614c819053a30a429a87b29dab1aec5ac8533102e2e143258ddf28c60e7c3d74845908a219c76a8b1d166e2d2457d8a03148a2a042fe9287292a2d3c5ab9379229241c62f6874b0b9612f489894f313a224848388cec9dab211476a887b29e22bf45a18b510cb656ae1df91e49dab211476a884510ce055c87e95ab2b6256b405255b1ab56196c1df88932b5a44e276acb871daa56be6ef9462ab5b108440c8d46ab571af4ad154d79d7a442468e80b699e30cfc6788344a7df36e46764c91a0d20c82422c85f19222114ad585790b064fbc0fa885f192256ac42285790b064fbc2bf886702ae4db48e2814d0f6a1924326887b166e2d2494394d71dde56b458653ef8cfa2d2c58f8b3916ae196c50f93ef161e56b6313878f0a1e120c70d55ab908a219c0ab956d8a6655b49b648459922217c4338157108a1b2c75e81a7035606b477083a9221219241f1817d016e5602422c86702ae217cad18845271a56a69fd87d11d724abc770935a908b217c648886702ae2d2c59c92e126e22d0c5ab865b0b8250d405c95a52b4e3d4458788451ddd569e0ee817926b556965a18b4b1576211477555a3811a054c322864b0aa23b8433d83a702fe3d84ac0c535053e021a648c85f10ce055c28488cf29b2324433e86bd001e041c0098011259600e4ac08f1f143e27043c78627193d568643d8ad0a24b18949184f3f850a0a0416e824a989f18ec5d4889b1e7d265e2b2923882af055c6f18ae5132e1a9c9e349979bc62b940ab8997278e1aec6f28c4f2522233489249979bc62b9443f9285132d567e90691370b9608a452d4ff386ea4c3a4cbcde3166a2c6c5728af902ae18c49e3887f16a63fcc33e91491bca2d6c4cb834706b64ea455b84251ac13fce7b28de49c830df47204de382ae378c353959b10be3fca887c621221d3fce0ab8de30d4e3fcaacec04d242556564758d1503ae0dfc312957b0f2201449188131025e03ac6da80cd061610444f846fb86fa1bec0054ed195e642e454c4e9d91d20df41898ed10d9606b474e4e1390b6384c42a5591801e004c00888611375560605291471a3632ca6f1cde315c256044418b4aab0356045704de382ae378cac895952b37217ca6f5595ab22217c7f9559191a61af435d95812b1355f490f558190fe17f2abec417224955ee1bf862720193fce43f8ff2aaf3105c9bbc8cf26ed555e313804b0f2a3cec36581ab0342399a4e0c00f002600444e0551f9a82451a6f1c1571bc6547c42f8ae6aa631f2c888551f82ae378ca8f885f1fe5547e0ab8de30bf93d969ca908a9bc722247b2887f291a2b541df88611bc554667e38a16a28715642d94f65911221fc56c948d29be2b7433e9143151a1aec35e88cf243e203c45e82df1eca218456f4f65943e2b5c3c78e7910aa3d945534303861a0834543415782ae130c1818ae482af555c444928702ae555c33584c315ca2be41d68b1b168e54645a6951f16aa548446587e91032205ca989433161655bc85c8a9eaadf188c0e68702aad7127c03855698ae6159c418556399da24645ca894b01820c8c193835b0409555e26192a2aa1f2e5449f89732a1e14fc2cb849682af130c572830302ad31a62d48c68860721fc1818b52aaab3d34aa98b9d1f3e36caaa9c7bb04061c4a0abc4c315ca21fc2618b4716362b940ab8b0b096a2cd45a99553169a37149435553898654645725239804248e2a9fc5f11a194d8e3ac8c829be7181c6f9460f9b6a4d8a274c60f09d1140e00a8502a76f1ae49db4f85884a3e1262dc8111b12352c62d88bb0d82) (ReplayFast.packedGroup 6 0x333c9c14f1d80be365c35c86b510c203b442f837d14c6002c189879121d6187c0278283050a020cab2913c94c71ae435a94f1289244bc2058d4714c64dea6cbcf1d10c2017c076885f06fa141c30d879519c240342f18d97041e53d4206913f8816512278ec05f01da217c1be8507294244fc777c86101da017c7778f1d053e477caaf87ad0a66102c40f538395a22a84946c34d1aed44bea78944908160a74ab294b30a6a2e4c3d98a638f6a1fa4531887b16a244bc5a14a6396822d3c5318b0ca27f23a4189879129453bbe02f8d790a0e03b4a5095af29fe52cc736d56502aa10342058c2b1fd9379e33d814d0c9639b429a803a8a0f03b4204805f06e6318407d833d0a0e1ad4a48852f94fe351a283c0ed0812141c1b9833d13a601bc29692af0abe477c8b8450780be03b41b98c6101f6102477f833d0a0e35845358081290214bc268864b0c86053442f867b0ab6291a076c0ed10be53ba46dc0f306f2236a47ac309046e0a0a46dd28d1eed13a632d883d037e379a076c0ed00be13a442f8861227e23d435a86b91dde21ec46d48f590be017c47a861b270603b289fc85f01da23d402f861b1bea4edc9c148db96922bec55c88db15a143ae29a94db100a44fa47ac4e901da017c42f886111ea1ad435c8ee39dc63bbead292e09dc721ec3024df588364da26f6c85d10a60b8418a460596822c342498df489d313a402f80ed1bda217c77794e689d3017c0768ded0c36138c42f8a3b1dde13a49c186b910f62a8457d8ad10c0a0fcc14f958b1dc63ae41d590eaa70756a467085e32b4636d2777c85f0c360e040258eef2b523384ad188769ddf012c35a86b910ee4da41848083150528ee30d83770a0e28ec6b08ce11a5303ec6da460590422d245018aa115f62b44522860507e63b8c1d583bb077a3bbc33e94f311621fd46944eef8bc64f5ca7280f72aca575c17292449bdb03b442f8ded10c22d0c5a58b0f1dde1ed402f88f527f6471435c92e0a6eb4f343254deda6ea2184076879110be017c43388f50d6a1ae4aac9383070213a443d8deca70721ec9438b0d19661d3c24993690612020c13e81f10e2923d6ad488f49bdb20845018aa116822bec5688b0d150237b41f9874f0926196432e8ee307763e343884ded95422d046f68b0ca6eb03b402f83771ac2217c28388f49477141c1bb8c170bd239b419f82330c96107404181552765141e1bb8d610a0e4eda47ad56d2b463fb22ecc9910b35141e1bb8d610bb1140e2ef85e306ce4dd2274c87b166d03b628184e901da141c51d450389d203b4261867d0a0623d46c893829ed70cc47b5948aa7072ba47ee938316714dfe56e8af11bf22a5a6ccc94704093646a278883285e22c247ace7910be23d2281c85f10c2140c283c85f01da130c33e84e92a09140e5a58b5116ae36445a144e981da017c42f88f526fe13a49c385031b322184a4f45038c3603cc1bc85030bca141c43c44e980be555c30f937f01da130c33e84e8aaaf4dfc02880ed098619f402f850309d32184274537f90be23d402f80ed09861ae435a837710c25374a248237068203cc027833d05ca0b7c17691110f6609ec1628641178d140e07983790a0605da274d1d126fe086456e8ad515ae13a454654dd86ee395a2ecc6b50d7217640408c16a96327dc53a8b3115ea2a6c872c60521c94ede35a86b900224eda6b0c41b1ac1512e1068724a7f32afc5638d5b15154f5e2ef85e308fe4dd6107864aa023106c20e94489e7f53f474382c304293c76ad786450c86054c2998e2b1fd91426176881e81db218407682310a1121ce162821484e3177c1b38642846321ec9ba40ed8a12222447a886100be03b430d8e791cae0ddc9fc88731e420a7c78e86b50d720044118943f03de3cfc3f385590aba09c279fd11126f53c762f18ce12b4603f2439d56502aa30ac43986b92896003a439c1551856178c5f095a31dc256bc7438db481db1424430888929e2196c02f80ed009e4fe44398f1d0bd621ec9eb8b429e3b005402f90112b5e3cfca5086b50d72136c78e4f3f853e0ddca6e823314ae50fc35a92ae90e752cca58956502aa30ac439886f2aae3cfc511926f2489555e07c841b083a02041a053f9911214d49fc95af00d21924a6d814d053a1ecc17683a129b30b1c1f154b1a96655940aa8c2b09b6177c2f286b91b6a512e14e9111248a21161638bc681db1424444886100be187c1c0884501da40443da887b16962d0c7778b0ea0230a7c8ef87ad0a660d9c40f82ed26f6177a422c53527f256bc0348649208e536c73b95a702561774523855d095103b607694b28a13218402f884510be53c45a08afb1692280c5ab8a81148a2d3ca588ab90e96525477587b520222a843028509161a017c9fc944b053e53f48ef87ad042a14cc92a881ea897186ca5993a3276e106cab25011a02203cc1bc8f770d6a295c87a484590c2017c433884510be53c447a8b4115f62d245018b57150229145a78aa10e9652541ae8605037e14245868e5706ee3ec4a8280850d1e1a341f995c716ea56e4771924b2b9550b644e92970a5a428a946c083068135fe01d803d068121161c0885f11ea2d0457d8b4914062d5c5408a45169e395c3a59495161a53c430085098b2e298c3dc87bb2a7903b607681550bca30ac26d405f90ce055c422805f0a12)) (q (ReplayFast.packedGroup 6 0x102ca2485a1089e1bfc43c823127d907fe058812300be07fc0288275152255b4a7487d104f24fec206804284f31e544e9427590c202c442f805f1e3a09d42068e6c83ff02c4430885f00be1bec0ff840d04eb3c745da41ff80be02c41be94f5029a1e5494d8071061a521a091c05f11d610241b98c61067a09d409186a50d525242091c3730812017c47586050246075c31181ff253611aa13ac2e305ba0ea423781d70141048e1b9840900be23ac43094f50c0a39dc68a81d70c4a493c13c81308163017c26e88e701621a943548cf10f2218843c785ad10f2484c8c482750706048c88792ad27d91e4602f80b10d521a9426e886110be3b8c678805f01621aa435284dd10be1e448798c1726d133c602f80b10d4a13744738cf10c421e3c2d688792556484a678c05f016213746fa93b68c0b53d4050833e81631374430885f00be55b405894e9052e1f44a088b9327f60f742708deb19e21e44302887b1ae11e464738791207933c6ab690f30a0e305e1f2937b10f6520a058c86110be017c6fa80b11b6a020460b834106f24eca26ec05f09ba2184354885f0d4a51246cb829d19e2428ca4590431b4133c61d083a9029a18f432094d91d8d1376430885f00be13743ca8cf319e2522c1768da18fce0b1c7728d899c560f62679c79529ea53e40a692831cae536436394fd29651e560378669255d1bde0258177870205da26ec05f09ba188442f8861016233cc37b90110b4251cc299866927da3b94a018bd70f6a1e5443d8f748f2b1e54287848310f62d2c5a88b430e96368237bc05f10be02c426e94f5029a39dc37b8d8928e614cc33493ed25065364a084d89a8920a746a383a114fe513a679c05f10be02c426e862110c2362480885a128e614cc326866927da3b94a018bd70f6a33cc3ca8517009651d26c4c85f00be02c426e886129ea39dc37b8cf30f6a50041a28d8906791bde310879506ee4ec443c833f28e61bdc7a880a089bb217c02f84dd0cfa1a9435489cf289254146cbc41b1a8e0a7453f8c73068a0cf41bc8f0889bb017c42f88610e3a3bbc6f384dd09be365c0344de7a382379c8518cf1291612a414e87e7058a0b1c523939d248a52ca6f3d4f927d2379c5da8e531e6e365c53f940ca38347048518cf1291612a414e87e7058a0b1c523924528894706a7c93e91bce2ed414f8f3727da365c53f943e9ddf017c42f88610e3a02c45da866d27da0a5c6cb90111dde53e4a6c86c71cae4f9a6cbc6691b2d14a69a08eb90f5d08c63a48529046144be47586211c823454ace50eb8b4e1bb494d90eb26b601c20fad12f03ea452c43d8aa0846308c4a125189a0864dd421642758f1e39e413a90f3100a216a851c6690a5a530c821918908593b1e8518c1f297d33c621686a902a647046788ec6a9174444a01842d27da1aa49575483963e2b4c7628aa2a6f72d5c9bd8ad099e72d246798b40a6f72bec1f9937a81631aa4058544fa9f2024472b8089281b0a64a04ca3f2b861b1a9f4c6a90a0d010e8a392cb1382458cab080db0be6031c1a6804295232a4435490ba8df7239c3c886fb207a013a9ebc891173d35c657e8b4315a62aec1df83491ae14ede33e86a50d524b2c4e08a1f020d4ece8a3956111fa471a9c3c2c504254deea048b1ca6eb0b7c42d512f963e2b4c8a58aa2a24b1f2c9fd50f3814a4b2c97091631722451a875c3050c2509e63cd827908dd42ee1bf81d72249403614b911f0f61273e5a58b1f139e33645874c1786ee305c041833e9e7f0dfc0eb862502553c7638e866925363bbc206840b2892365e6cb87849ddf4fb45068e531bcd39b65f0806929660a7c38e8e371b2f1fa443d8d96976b2f843219473255e379c0088bb51d0e0b0ca7e4e578a6a01a49f691bf2821379ea59853500d219a42548ee5148e1c7c26f4d9796962c7c5878ce5168536261bc80a099e3500c14b91bf074d1c765a48b411b821c72531d5a115a51c76a418b488a0f03fc0a994f91b46021a07fc08d011e1c72058c153011a107467883a9221253e407793ed2b0203fa02fc05f01621adc261913b10be141c53188cf21e6503445f4bdf881e22fa283c6b710be2f7c6cb886b1b1222fc210841f17ae141c9f44d97811e56d2531c08f2b45141e2c09374801723a41be800b06261e4430f8e13009e42ea058c85f016253ba15dc06d00d61f9a124c9f3146a29c45cf40ed807e00ec2f440b190be141c076805f0492186c15d957b01621ad435c90eb1bce395c79040b18bc633849eb820f016253d400a840d01f90aee02f82490c36217c6cb80ed05761ad435c8de710c25124205829d1a8e274c53f806f0a5a08543d882990aba53dc25242bb8c36177c2f184cb098e02c414f935910c251242058f3f1a8e0aec10a8f2c81635394058956508163d82124c85f1b2e141c076805f10c2298c12486b50d7243ac6f389bf1caf00442059368937f129430f89be9bcf1ae435a95650816003a4dfc9b91376283c5f489be8493017ca508ddf1cda379c00c829f2ada085426d81ef279a092400483d89bcf017c6f3852d0f9e4dd4ab8803e94c7217c43080ed00be298c42f8eee9bcf017c6f394a09b2f017c6cb86b90d6a03b442f837d0a0e3c7430d87951cae4034a78944908160c1c14e8d470742274c1d48a7f075611842968e7704fa3d44a5d81f10f6a) (q (ReplayFast.packedGroup 6 0x1e043b9877f108a01440408db527664c5485d42758d4a18140fa82750d4a1c7a11fc08500be08fc3bc8a370e3a330447380108e3b017c042823f0ef228dc42f87ff1846033c9ae814d0e3a1aa44e74b7f95f60fcc5684a918b962b0a38ec6050e3a49ca51dc38318e528de2c185870e7908fe42f823e8e6b172c58c423f80be021411f873510c21e44473c153035a368a3c8c84500211cd602f823f010a1e443a487810ee628ec4228a3702a6239c0438535208e56bc3d5825d0e6a291a51bc00f002628da51dc05f0f221dcc3c08749047e021451d88459a32205414e87b30c8221141ec4a3b8d5253540078a37814a0254659956100361fa489c8d388f231e4411f808500be28dc36581f50c0a559497e4a378f22017c0428153139f06b447385030a6a411c77083a291cf06ac0d694d690e71b2c96981f48f23017c11f80850d5207d4302871f8dee1c7640a829d0f6631cc29a803e8def1aa4a6a800f0a05129617082dd0e7d0e0e17182e70e7d08fe42f805f0c2e017c04285830b0e3da439e857f0d4a0244047886f1d923b94ad7855d2a02130c252408580be08fc04285331026353a042c23f00be02143ff94e9019f0a5c3e887ac810b08fc02f80cf010a1dfc42f838329d221a44379263033e0044a6782c51a310e0e2838274810b033c14f823f10be017c43394e907060f94302841d081a054c1d383ab058607bc11a80848707141c1c182c5299d033e02f86f70efe1dcc3c08749047e217c3ca94e90b6201ac0678791019a1c7438f881525b23cfc9d9479197c2283400791bf1a311c7e38e87e9102a32cc05280132ac244e469c801a8e3b3bc429a8ee4819f53a4035885f011a03fc9f480871ec2067c06788690c4a1c1a37bc23f10be017c3ca94e900d61c7404680ff27d2021c7b081a9081a033c37b861f18951c7630294f90706140c3eb85350026205477246f780be08fc42f879529d201ac37b8867011a03fc9f4808720e63d841f281a9033e283432680b9019e0eac38e874309b2399c042c08510f62d4457e8f6d157502165a7808515722bec1a48f7a8e3b085c1228e670e3a21ec57e913715a51c7658e8d5716191bde37b86050706536494146f7883a4fa2227c73b10ad09e60368ede847f113c11f885f00be1de413c87ff053e185c39f87ad0c0a08d43e5840d0ded1bee59b85ed1639113e11f827910be017c3bc956d00be1814206844e8c2f14cc4098bdc847f08fc42f805f10c23b2429995af0c8508fe13c823f0c2e103420580108c2f017c30b87730f0208fc42f86f780be568c00894cf10e6346230bc27910be017c302840d2b4508fe13c805f0c2e103411f86048c2f185c11fc05f0efe1dcc42f82790dee054c0aa839f047e01a4ad78b928def017c3bf877310be09e432586450aa214d4ad7867b222205fc7b08087047f03b411f461790be09e402f8605089f054c227460583ea020c5eb873e889f017c322864b1dc2154429a867b0a060a4e0bf83d91ec109e613c885f29f2017c3bc844f10121cf42698292889f017c3bc844f0ffe07fa227c85f00be1de42274503807a00fc3a1444fa9f20e0c3ff8eb91de2053460a427980be113c42f94f904f2140c04784d70bbe17a430f80fd06e60cf4430886f048235e438f873c8a07217c13c886129f2017c28195af0c8601a43d18f3701d914a643484688987134c5bf444f80be218413c844f098656bc764805f04f2130c430844f2b5e140ea7c85071a321376009801101d9130e02f82792ab6113e5f086430c8a113c26b84c30b024f3469380ec889f217c322814d02a6190c5f080690a5a03b494186c7299d09e613c886100be113c764955b2b5d113e13c844f00bd130e048808f1e32190a227cbe1102601a4149cf37011509e6430805f10be0a4c3bf82792b5e0e0a149c85f10c20a4c13cc85f04f10e0ea7c85071a32004c138c011007e09c2149d5af29f2017c2838d19002608fa13cd4f900be141c034823f0efe09c401f82759e6e20540084271a5e6517211fc4d928ba2054a2441ff8e7e08fc0f68d5d24e507d63a18a7f0e79076640980a2824716042be873c81631cfc2c2874280bf02c402f86a709863acc46888bb2276328c0fa8621102e108c2108db5001e048c37b81d883eb02c4430805f0d4e234445d87e909863acc6518817084610844e091c7020e339496541d9884610841f28e0325963b148a34123884610841f295b11c06041c51b95608163017c43380b11bc61a8c26140b180be02c435186171dd2178c118812311d607646708db5081609e20ecc6a30bc608c413883670cd24fb494d82930742102420585031fda075c2bb87068247017c05886a30c2e178c43081f502461e3c0ec41238162017c30b86a303ea33842f182311b6a07fc430885f0246410c3ca94e928063b9403594d91b1108c60a981a929e907fe42f93a3147603ec52b94c5147e50241d041f580be02c43518ee906ce192c0a9861704e24fb4149866d0bc614a402f80b10d463ba41b3864b02a6185c13893ed03ea2f5c52141f590be048e3518cf28163217c02f80b111d6048c0ff867d0d4a1aa4118862114c65124875912f10e2509c94d86690e12075c0fa423190be44fc430885f04621becaca9369276508c638e887b139d07fe058805f11d6218442f81ff0c4239046288279081a) (ReplayFast.packedGroup 6 0x2bb44ef8abf15ea35146a180e101c612f425d8a5b17462dd455f89df16c64d7c5e2839514a6079c8208d94a4c743c431888a70cfa1adc1658bb702ae222498c8f6f24c627ec58c8b45159a518425e84bb06aa4d7a931c631114e19f435b82cb176e055c44493191ede498c58b8ecb1625498e01b8631114e19f435b82cb176e055c44493191ede2fc49279263255b12f425d91f91a8a2d8c1d691b106463efc955d01d11f5498e33e912b1a8a2fc41658acb06aa0f9c19780e101c6342e01b83ad1b72414c4ec8d0b1f91493e01b8b31158e12f425d91f8a1e318c4453867d0d6e0b2c5db815711124c647b787350b962a4458b89e714522c4c576835507ce0cbc895822907ce0d547df8db91f921fb43954f6f943a2b8456c8abd0b96173c25e80e3189f26d45ba404d8c56013464f423f8d6e2d6c11f8c4f09563d945db86b70cfa44e2627c8190d7a1aec35b8c231e4a35c211fc6b716b62edc33e823f11f2352c1749217095644e211fc23f0d6e2d345db8ae515f22d6c40c86bb1ede35041218747189e43c459f924f14962ada927c24310321d1c255924f16693dbe35b8bb715ca19f47b7524f908a08e49928783167e47066e28b0a9edf2c6c56785cb07ce12ac90b9431042e3dbc55b423f8d6e2d6c40c8bb70cfa470457b8ae30e6a12ac90b903f042e51845668355047d470635b8b5b10322edc33e91c1084a0ba4172921724be12ac33885cb225e2a44589926315d9470635b8b5b10322edc35d8d4b189e47045898aed15b2498c5618243249e1d1a931c6b70d760d541f3832f042e485c927c73f21e212ac58a8dc515fe443e3c1910ea383206433e85cb0956485c17191bd912a1eb28aacaa71b524552878c7d321e2307c26c51bb88d211bc94d82c702f20f828c4cb49166e2b4425e86d90dc2350c071865d14a544fe32d912b2a1624841e08ceca273172c3e2510f9636443c555512f96b6172c56c510f875a4362879cadd0bda2b62875c2fd157107e625d80e301c2546c52d87bb03f21c4a6f3c5970962348c6f386e0a1773e7c5ce90a3a3461b6281ec929123e01fca8581930cb24fba808c78323793fb65848f7b99ba2cf27bac87f15793db604680910c0a398a7a8c5f70dc121ce1a288729e7f04545264f2b809609fa11ec425047a0d1278ec375009623d21c2c38502553c668508a5085df0c241774f09881e274a778c76715693bbe3958b48922f0d9448b4ee9811e14cc6664ce199c22312771c38704f93b8621293129dbf083413e4edd86f63b72763c9e915a13ace2a2853f0db13a863c191929d3b132424047998f3201342894e6d882e20644604e67ab6a50ca72bc0690c86191429681471d7250a26face4d1176106447c415182a2192a6f5c0690c8a136c0d18c088967165ca37825326a63ec439582cf19da12cc4904de996762c149b18b149bcf06dc81c4de3861e0a1416288569b432cdca608ae69b2f2d048bb8ab89b13106404a4d71902235c429a84d9242e020c1718d4b10861eb26b8c6f71e1e0b946a54d5d8ed62c126abc761167d353e5a7875f1681098e186846704c60b22679cb4f157234e457d471b8e360972678c81d2236338645d841711f1332646b916c998321fc56a44c38986004a651c1cb1bd1314611c9324982f06fc54c4bc7903633225dac80717a928ee11d92c6939f02841a249bf8d761af400948e9801e004c01c48e7801e004c00d4873859a487a438c6bb18b1211640a91928f0b204c3c2471d8a6a333237bc8150f6508fe1978acc83ff017c00581ff0d7a108c73141ff8016017c11f86b70d7607fc3bf871f0dee1c7238fc0190022136440e8f2a8e3b002c11f805f0d762edc00984a9810200fc90b41ff801608fc35d805f03fe12a437bcbb7001d07fe008939b103a07fa254c00b047e1aec02f8bb70026140a11fc00b00be14a437b84a90e3e017c3b9823f0dee017c00585290e3a1e4640880948e3b002c02f881b0116130c6d38d788def017c005852902aa4fd2294c421223512a625480110c2e017a254c00b00be140c13a86052236004a13ac81b09a61cf211fc00b010b551c02f400b810a002c354805f04ea1de411f86b91d3a06b40a9808d1d421ffc6d191ba8017017c04282750ef228dc0058cc10021002e11f805f04ea1de44748085146e07d425486cb0bae21e41b98861099e002c26a860510e628ec4df44a9946e12a400886f68953202c1858cb51d3e1bb43094275810a09d40d6815300be08fc0d0808d09521e04884886910e25062254c861010a09d435c885f0d52023c33e8529095212ac26c847f208e193438e44a9810a09d435486b90a523dc40d681531b46017c0d5873d0952021c63980b70f5202e48d79046895314d424084a9208d14a604282750d7208fc0d681531b46217c35481ab0a52021c05b89d3017214b4823864d0f2221ec9b885c08f231bec2e0471d8e3a21ec5a78b41161a371459b471d963e2ce45a88d73161d12a62ad84a88a5314d4042827500be08fc0d69047099212042ad89d284eb08fc42f808500be09d438e8773108a14a438fc617002114a602f8085047e217c13a871d0ee62114a24885f0ee621143c094d10afe161c76492bd048a1ecc77c8bc708120dcc1ce85288e3b28dc30281f50d9613542eb95651e4221843c8427580be217c35186a504ea))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xa941cb4cc980b619647fd81e319ed30064d09039173a0ebc21d49ef95c62b7c3af8f4d173a3fd43dd871285ef02442e3881d05d24a8421283e50e4e0b2c04680890e8e18140f0871f09561d242718ea11fb200cc4f782f7157a2954564952316ea3d348cf83af17390bde019835501c2036c8d089a100fe2dd449289531222011c197822f05ee3e7c7fd46b7802e1adc3a34ba18b8e04245ad911b05d220746a987468d77171c084911b084a0b9417483e5103a22ec6e98b5b166a2b1c59983550662038c90b84ab0b961aec4dfc7ad0df7497c44d95128d770424294911b05d2485c5368a3105ca207439382cb011a024445386050e921adc26c8ea1155e1eb417e87b52ad2343c41646b788fe33321c8c2fd04c1042635d86bd021226fc040800f002200fc1c8921700bd0e4635e86bb021200444df800f10961adc965867d1bca0e4437d8cb32ae6024c70184a28127041c008800f007e26744b8802f00722e84254801b012617b450f85bf1382120c7c18512895317b43a98d850b7e436c75985c11a8a172c6a1901d0dba038c25e816314a612a411380069743041c2f68011001e00fc4ce8971005e00e42e0922f1a8a287c2e5901d22561b64a85848321b63acc4e084bd0b16144c3a48093003612a40038497044e3e0237dc1090d761af41c881071bca00444df800f133a25c4017884b1b6a020435b92cb0cfa1bec1958e03243e2e8460080a4974317b48a4835f075a3ef48d883231a8a172c06084bd11f603941f4892f1b7242ea37dc8890d761af435b92cb0bda00444df800f133a25c4017867d22c61bec1a789ed1a8a038443193bd238d1bee35d86bd0d6e4b2c2f68011137e003c4ce8971005e19f46a285cb10c6471c4f684a88c5b218c8e344a981c212f425d80e316f21d4c2f68f4d03f21fbc396439182121aec35e8011137e003c254423d8102485a084c6b7176e042402f823d1a96231c1c890f310fe1bea1c8c3910cfa1adc35d86bd176e042402f823d26ee352c463887f0c591b9601988fa8c5b2b7456c948d1aa62b8c0fa877f1ae62b5a1c8c10900be08f46a588c70d6e19f458e8d53047a017c6a588c7047e234c40c8bb71ed24eaa11fc781108908f602f88190d7a1aec35b82e905ca181490b87b30efe3812084cbb70d6e08fc1ca87c5047e1b941958bb70d6e04240ab8b5b059619f45d0823d0cb621fc2e085cb1a8a424c98c86dd15c2407425e8189020a23ea11ec67d0d6e2d6c11f839502122edc0ab86e517422064783843105962d3c5408b491406291457385cb1a8a12ac25e84bb01a208f438690f1157227b41b18f9d0c5a196480b941f072242d2316ca030c5a299a5d0c395176e538a372cbb70d6e08fc1ca87c5176e1adc0848157047e0e542188b5b10320b2c33e86e51742235c185809310b6162c2e58d4521261b6432d9188974310c4165838f0cb621fc50e8ae1157a17042e58d451a861b7425e80e3264d0e3e5a78a811692280c5228ae715a21d4c2e58d4517fa12ec5d180e101c6462452d89210b2a2b445018a81069e27b41978ced071e07dc76346e5847e0e54a5b4109847e0e545db92a3047e0e5435b8bb70f8a1adc5ad88190cfa04246a9903e821308fc664839508621adc5ad8819176e0b2c35e86bb0cfa2fc42e58d45212612ac90b81f52862085c17187490f5a1ed408494e310fe35145a78ad11572350c071909313da3e7482d82f30dc2402c529410997e22b745718ae7291a2af4a868aa71f6a1b64071919f0212416a1cac8cd2af908fe5db83951b2a1adc1ca8bb70f8a19f435b82cb176e2d6c11f8157072a1b942ec832b20b22e8489c8037095612f46a280d1047a4c6421290f11d0a034419582cb24c64ebc7df88fa9d0b21fc59b4ba195ba52346a68a59143a44e425e85c11a8a542c95545d98f8a365441082cb0bb2416489c8037097a12ec5f893191741176656e8a1d14b22b84573948d227212f425a922f2a161b644858eb30bb11b965ad82cb11f2350482c9139006e1f1425e84bb0dca36569dd8ad48dcb2fc498c86e5174347e439ac87f15a11b965f88add15c62b9ca46912b245e542c36c8eb320b644fc3df8fb4872b3d9411f839510c62d821cacbb70d6e08fc0ab8b5b059619f498c8395065610946ca86e515e22bb451089df15ea172c6a284bd0956034411e926321e21cd45ba88fb14b635a46bb81f71f3d1cd66a280d1178a172c25e8a1f13be2884165818901b241045478ff315523e745ce941f121e07cc7f446e5872a19f45db86b702ae4c641658735006e1b9458b89e716263a1458c46e5895600dc212832b26322edc1658bf11a8a034411e86e5207a12f48789263225e2e847df91b111f5498e1a3930f1e9144be895832b05963efc5ba88fb1a9a06fc32c8f9f20720ebc22150f1814e407404485c30906291a81ecd4501a200dc19582cb168a563c1d68df91f7e0c8c54d901d1fe623ec55985910ae2441a372cd4501a200dc195931905962cc425e835f075a4dfc19191b11fe64074372818911f51cd698c87350b962c5c4f38a2916263a16895835f075a33dc7df832301823a126cac6b716b608fc33e8bb702ae4c6444482cb114e18c456e89db143a2b545708ad9225e173c89584bd06be40f21cac67d176e1adc0ab931911120b2c45386311ede43c401b926315e2) (ReplayFast.packedGroup 6 0x108c6cf8f0481270bdc08480ff116a024c5b28a0d902e14cc5c2864b1bbe0534aea48b58656107c5ac85071c05024e07f81090126205c9df897e81272834211840f07ca03fc08482f701662d6c6599163001e004c008884b020e56c44b8802f133a55cc04986871ae625fc45a87e90ea63dba6b9c4231966103cad885c1001e0044009899d005e2084a764c29979619ea506c0ff021253e428382f701662d6cae88b59118a22fc65991630026004442587e9100225c4017801b2ae623e43a984312b8a3974506870b1f6928363a98cb32a8230a207fc2f7021228347b680ff2596108c6b94f6d902e40bc45d4d7396b223146cf92ca941b0cac20f8b591d6e4d9c7018ba90a5a054c32340ff90c635cc40b87e9021236b444482f701660e345ad88a70c622d845ea80ff08463db408340ff8212222417b80b3071a229c31888bf141a03fc7b6c84b22c6003c0098011121a27bc4ce872d0456313a506c10701ff03fc0a98da3010e5514a168a0c9ae7218c0848f0516b60bdc5f88bd51eda22241c688a70c62231445d83e5207a40bc05294ab1096458c9cd800f00263d34486899d123e47dc4c484bb1ae540f678280b3020e40be2998b852a8a226c14b87ae8167398c4088423117602542998617257a02ca80bca8703d2092a7fec34f15853fa61a78acc99c32464676890319c20384873498186460c941da89809f6b2f147e3950f0b7d3e0e21393111f03003c6bf4f6fab8a47da7b6c8cd17bd243625e890c9ed340e421d4f65a14a2fc4416882b234640e2782c42311893bc6115872c9d8f109c9c5931127592f965b3823b1d424c0c5f24ea184764c926f2c037006617445144d5781ca0472670c921172a038408e4bd5806e00cc473cfd9145122d6211939b11cd1f9e37d8b4d1de22cf237dcf05219a2ada35bc5d9169a2cf43b28b088bb317646ab8b0a8a0b2c2c2498b3e85ef042417b805f03fe446c40e82e517aa369c45d85051eda44443d9877310ea56bc2a987e70bc619140358dd08a0b042404682f700be20740ff911b05d21adc0488f6d2282485a17bc10905ee105c8ea42f78a0a0bdc5a981090df610849fb46fb917e231440788f885ef141408482f7163620646f28e4c872b005c1ca4505976e22d45c58ce110320bdc37d81090f8a3934a9888bb1d42141482c4b8b8c062b7245acce110320bdc5db86fb0f8a3934a988109176e1bec40c8ce105ee1f1472688bb1d424164763850590fe206472688bb1d42047c9a482df05d20f9446188b501222b445a08afb27ba1d341aa833101a230242f184db0a0a13f413f8b8b25713b1e08488c31042276c50e8a5915ce52348a74ea19eda210c8884ce18212206467086fb82122edc40c88bb0df60234048871d912a50aa37dc6fb0e393a161ee8d8f0e3e3ff428746fb9032231445d82e50df6444238ec08d0e3a02226f2c8bb05ca46f26b8caeb1b8a2bca6aecadd15be371456b4cc995ba2b1c1f38af08bb31d7c6ae4395898e497217bc5c7072a0bdc5db815685ef042417b8cc9101e1f2c88888c4815b02b415242f7872a04245db85c705ee2d6c16588a70c623324410880f118622d42ec90591ae237943a693da9bcb43f49ed8cc1245e1254249865b0b82424c345868717e221fc3e18a59157a27844858355017e262c70295429ae32a045018a45166e2b9c5a08ad115f61a1c345874d23b626fa678c9af0ff5332617b8109103233825b6cbf1233e33b415982af0e2527be34591ce872b0bdc2e3810919e2446c174808d01223db45b68d7085ef218c08489ef19920bdc1ca8af685ef171c5ad82f7176e055c08489ef16c2424c66482cb10320e5445a8af515aa2bc45798bfd1bc9381634585c901c21cbc6b98b789bcb2afc52e8bf116c655545ba934f205d332643182f70b8e2edc0ab8b5b05960424453863116c22fc48498819116a342c6648a79168a2b8c56683551c220ebc17c85ca999318c445382cb0b8e2d6c17b8bb702ae2d840848819116a222466443af8d0e0f9c8fc8003075d35ce24691289a17424c5f88b3114da2b7492785cb1fb22ff4a0b4cc997e22e846648d0b1ae6026452a8cfd14b135ce343868b08622d8c8498bf100fe247c5ba8fbb19ee55547fa8ac91f9208a47084d0ba12610c42e394650b964ab47b74cc988622d8c8498bf114da2b745978ac7249e3eec1f3872b018620945814ba188622d8c53a8b3115c22b2c1f38e11241a3eec6d283af1a16172a4bcc68b12162dd44bc943927c61b44a378f9e93df203c5d249bfab8a47e238fcd8f26411aee40c88b485f312ec25e91e285ef171c5ad82cb011a024408488a70e4e446c294881d1ba645e417482e50d6e4a8417b8af315e2297451089df15f22bdc3af8f4d242e12ac26c85cb0d161a1c03f8b75135e1ff47b687ad24be1e0c3da815b155220b417c8b9c85ef171c40e810922360ba404685290d6e0b9445d8dd316b61aec5d082f715ca2d344df86870d160b2c5208a7d16ea02442e3881d05d24a8459f8425159e0f9404680890e3e3a8455b8351148227fc7a689ee85ef1a1c34580910b8e207417492a1084a0f948bc82cb0c620bdc05383af159a2af450c89d714aa2b245ba8f4d16c627be8d08c00875f1a1c345835517e2424c8d089a112362dd4490893d027e27bc19782a5199233b2152c3af0876)) (q (ReplayFast.packedGroup 6 0x26044c5c0f123392606483872b12f3529c9c049078e562b823e2c7350f8920ee3d190548f8b013408488bf05ee04d444b8dea8e6b042417b804d026a13767318b8518b512ce5788d7115ed082e6ae8ae2826b003c26e4093aa8a1f6c14b83d1248a2e4c0498e5301d9024e211939b002603b2026c1090126013459a815715ca204445d81350a664af405687b3169a1a743a384ab099a2c2c9488dc505e504d60498109009a055c5728b3516b60bdc9488135075e398ca1981a507ca2044572864b0a360bcc5678af916364ea4a638da504150bce444928684170eb4190832314fa29044ff8f4d14962adc0a8820303f641a43268ced07262e5411a8c9508f1054664885be815b14cc5ec92bd1e1e1a7439f404d8212024c026881716b214cc95e87b323ea0054774404d82a2024c17b8109009a02b41d7820b082a2c4c46287e90f8a2d6c08f905905e6538432d887f243e532c1b88e1485e72cdc5738cb3169e1d4c17990350e5a2ae410b952885e727b43a98185148a280c540870b096619647768aa128820d9406391b11aee120c4c083b503e2396c17944b39dda51d21c7c0b91ce5082e08482f7041602b60a880930f8a0bdc5ad809302a202b4026838f10762d6c0498151009a02b41c7810905ee04d482c90fd10fe2c4c2188abd15c6398432d8753143a276c3858e5d2b8a3ed21c7c10905ee04d421891d71626042482c8b37169e24343a98ad114062a0438588c50fd257141c7834f26bd0e3e5a787532b8a2cdc4868ad115ce29145018a8107f24d8c4bc838e826b398c4088d88815b05440498b5b05ee042431887c5026a41642708429030a02b4a70887f07ca41644ed8a1d14b22b5455e83550c560efc6d29467064208ac11489a3121a3fba056cb3715f62b9c5688355015904d60498151009a042473184b307ca26fa026c15101260bdc0848135075e1cd420a8b13118a1fa482c811f120e21fc5ad8b6119662d047778dcb0e5a12ac10b8a0d2a523bb40264907920e2b7239ac10905ee04d4105c151012613849a4938b084e082a270c8c51b3622fa09ac15101260bdc453863109c21cd409a84190946475a09ac09302a21f142708151021218c445380930e6a2c4c82c8431296e241c43f8b5b012605445b09059296e241c4868bf117aa04243188a81169e2b445a089ef1e9a2d8c1c7890b16ea262c7028fd90976398472e813496c71fbc7784907920e2b9a589c8d71b79241e56f874d2a822b8a39acb5b0f8a41644838d95162602b41aa8734815b2fc439a8de5121a27bc1f38e1113424684198822b04522dd40708939015a3fba483cac7165e1d344834b1395ba287452c8ae7291a2b7c3a685c12a8253b2270c15101260bdc0848e631022025445d83e508324d2447c84e10e7e26fe10b862b96c645741978f7489c320443bd877d108613643d6921703df07b4122415182a2205c084853320ae22ea0a8c151021236b458c82f703de0ebc58b87531b564b2c21388c50fd22bb4589872d042e0d1406880ef1ab62a4a0f7c86303dd12ce731881126924a820f7c09302a22b6456182f7259606140848dad16322c4c5148a6513ce2d6c58a81ef023e2c5c31583e50832449c9a48e4b15da13841aa8e1109662bfc742864a8c57054458a810901262c4c17b92cb158636b458c81ef162e2b645be8ecb15d912ce3af8dc509261ca4a2f84b283df2b64731881108324d2457683551c22085c3a3873f221e13620a8c863012605444df87e902120bdc1d78dab1b5a2d6c5b08bd517e207bc1f28ec7084e429490f884b020e02948e3890d1e9a0d7c7df8bc520722c0a0f7c1091b5a0bdc0a883af16c2024c4df811f117e342c5b684e11ae607bc56f8ba10a5a1ea43d18dab15e622fc6d68897113219141d68cf70346051c76881f1067e01c41ba94a883df1fa46d58dad16b633943968217260e0d1404380d101de18ac50982071b1e1ea41ee81ef0a1e07c467b8aea9ae70bdc86e4d0b82120bdc1d78107117e36ac6858ae115ea4a745358df906ea2a6a685c89707252e863258147259e2e243d84b6d912e01a24dfc10905ee0ebc08f8dad118a4d24763938b084e13840078107199a218c425800f11d226ec38f8d8d13810ebe7318811084e02520a8c863137e20443f481091b5a024c5ad82f716c22fc40a88b7d07ca10649a49163001e00444258107069e37ec197899d121a57145d14151821236b44df881116c20bdc5ad809317aa047c3f488a70c620ebc55f8ac715962af48b18ac9121a33943968ac10e5612ac0a883e9059e2c0a0a8c10916b628345638ac91e9a06145668a5517e22f545ba8925124225445b6815106d22e820a8caa5045a3a140f08151010d2e8617e8e3108861eec0de8b9c941b01a47f28a46875f2fc4444890713de28341d78a5d15ee2bd4579890d1cba5714396822b17463d3484a43af91122fc44838a0d13de0d541f389a1075e2e847448b0297432e845a24a0d93de29645708ad5121a571450691f6920f241c5984cc98446097a4dfc9bf021236fc17b80930852313e45d8b85912e41ca5b2c6d5106526fe08488c4875f0d544868bf1141a0cbc4df822b0e520ebc2e54a0d87ce0fbc627490795e23324685835504560cba152c33101c2241c670893d027e0a92049c2f70212024c07fc0ff141a399a07fcf6d2866) (ReplayFast.packedGroup 6 0x21fc1aa86cf114e276c50e8a5915b22b842f8875317fa1e14197833126be08ac07184bb24ae172a3c2cae10ea62b642f88a59143a2ff436788a707ca0fc41f792571a8a0cb42e2ce610e590a965688b49163a47f457d8a8114062914573875307ce0d548d0915d066208ac11480e301c2296c2e5925720162374ae282a509bb151c2a493e2866b013446a88d9119602cc41d804d11aa236446580b3066a13747ba804d11aa236446580b309ba330426e887f009a1a9c26e83551cc60f9419880d1189618649268a8c89bb013435390791cc60f9440888cb11b22b4457d8ae7161a0d548ae8d13042e034462586f10c8a449c88887b519ba2d0499284dc866b013446a88d9119602cc3538e6326920f9436785c51eea013436788d91196235405986a71cc60f949a485c5198251b41aa804d0d4e398c9a483e510221b3c2f88335065e2f3c071821710fe424c4d092172542378468b873f095613643a485cb0f0623742598aa68b8b20445688b1d23fa2bec5408a4515ce0d541a9915d1a26468410b80e3242e1cfc25584d90b961e0c55c84b32016159c88340b3809a1a9c5db80b32b6656d465980131b6a003c08380a522c626744b8802f003600fc3a9835518124b2c2f88bfd0f321edc3de921d111a4f0c41e83e507e21e145ba87e912ea320c2e2483da6be10ec41295c48f331d4c2f88bfd06aa013436791970f320f941f8878512421fa44c6882b1906468c2cc47999a2e0cbc80c83310452038c0708b751ff6198c5ce4785809a1a9c462473584aa2a32084c04d0d4e0c6c08480a48d7b013435390451a7918ae46e8e1f10551716ae28496866b1744824833489ef013435388c507ca2b9c75084dda0a62ae2061cfb9018512ce17e821f20be1102231c04d0d4e548417688be88a34fac62242f7869e49f45e28f4d121a27bc5cf413383963fc2084c6bd1c11024e4079182809b0134430804d0212017c40888bb11a6398c5da809303fe0bdc105912719b604cc32285e308a221d439f4133809a07fc17b810900be398c40888bb11a6024c5da820b224e04cc3bf873f0c8a11466ef95af2969082e1d785331d9221343c24133809a042402f8811117607fc731934902661364434873c826707fc02f887111a62f1a07fc47f09b1024e026805f021235ea026c09301fe2b94948809301fe2cd40268109111236b45a681330a66494425584cb23824a1a099c0ff01262cd402682f7021250cc09983af10c6109c72687e901f630242558b471b5a2d8464389cc826750cc5728acf0266302407881a9153e2df487c8af88267218c2558133168e36b45b08d2f2866313c726413389ba50ca07fc09305ee042407f40938212024c026820b08a204cc6158b871dd2052c614420b8266024c084820b102e50544bf421d8ee21cf2105c1330126013440b853318562d6476a8bdd029a05541cf808b1d722e4a099c863012601340848bb1102e14cc6a48c2b170e2d647b68dbf24a204cc44d83e50956132c3d78287041612cc1d683968127013417b8109026a024cada862b023e087421380fb117e138460485e310ca1e6439a84f7067e0d141b78463048e06bc0f4814709d3447c392421d8c56024c08482f7009a04d410e87990f8a042402682f7026a024cada862b043a1e6427484191c9a047c41e925118361e8c0d186450c9a538c722887f15424e0c0f880c70e4a120c2e2483d809a042417b8135012656d4315821d09d210645898e4d0fd21e64255883d10762fac3a9872a907b2b74a468e448f3356d4078898b181237ac5bb84da89d318ac08482f7009a04d404995b509c24d240d481a51812191426d864d131620f47c8937e843b18ac049810905ee013409a821d08322c4c27487990f8b182c3018a968f330134049810905ee04d4ada862b043a106458984e91c9a1fa45b0818520b21e6401b84ab24a2306c29680d103461914326867b02b61f1441d887f214a280c59b8ad116824e0c1a790e71f8e33ea41dd43b169d1f1656e8ae315be550457347998e56416239ac62f1a7913a6ada80f1131630246f584db1bbe518c96a421d8c56042417b804d026a024cada84e1035230242559059043a1fa44008b610e550876049804d02120bdc09a84e1034a1914325852d0cf6056cada93490c5606a460484db13164a9c2f185eb20b2138c32684ab1bea20842748adf043a1d3448344e9809a042417b8135012613840d495b5269218ac60484db131620f41f2887f1b410876087883d15ba287452c8ad515be2b9c274821d1c321f0c2b982d713c118ae08482f7009a04d404995b51cc620441d783e5083206a40cf81a51bea3ffc2f1864b0c8a18bc296867b02fe18aca34821723f5024e4318109009a0bdc09a80930f324d2439a81a91812136c4c584ab084e10646d68b610f8a1fa44c047c5809a042417b8135189e1e66431804d1c9a1fa40848b7d0e6a36b417b813516c21e6407d8c0909561f14271898b067e0d141c58217049a1cc4a588b3a8f331cd40848dad16c2013472688bf10761fa45be82f7012604d40c289bf2666494460d85df0a6a363c1ee80d101e2068c01d85eb0c5e4a9c322879917522274151958717fe4dfc5008a1305e220cc4bc898127f200dc19883330456480c65d49bf8e6a04246d68b61009a39343f48b7d05ee024c09a84ab0f8a))) (q (q (ReplayFast.packedGroup 6 0x2e457d8b5306be553c57349cda21234741d149bf95fa359c5ab49a995c62b7c6e78ae0930349a457b8c47159925fe5238d832afd25e63dc9258920f1f6c71248ef84460cca474c82b0e5616442cb886988ea12fa41fcd651656193c59b44e99f120d0419f86af0d56020a109c1ab0d89000e48589830b9e172c47d8003098107ae181956a81d3012c1bd884d03d617ac30e862301d107ae28b939109924b42074c1eb00960dec42680e9089e02040e58213061a2a1c1618470842703a41098a87088e012c1bd884d089e020420682a10352072c09380b903d639e413184e911de13247d444e9817206940d68071019a005c274925f10c913a639d871f0a26157465b88a50c8e21a2227c28305020c3410940e981d2106430240e986062274025883f06f621344749273081a021c22780e900e2127c27448e986062274025883f06f6213447485130906127c03888ef0502113c431840d1966212c91792ca91df0204074803c91d322741bd804b0e762f5c1418281081a0c34227489d98be2d9c2098bd6889f07c40f58e79009620fc1bd884d085e072c0d481270172021c065807110c61c84911852d113a0c941a7883b158d07ae131804b06f6213422a845705062a1c04093910352103420c86270c46049c0f588ef089e218c109483f8992126c289444f80d6083406692430a261cec92f426380960dec4268313268a2a1c04081cb089e0b1415b82c304c64e44611873b09fa378a227c04b06260dec9a28a87046a113c0e58cc7109a01c410980e9227a132424d8513107e04cc23881a902fa049a41fc83f266903a61bd80cb01d1113e036806f0b52084c24f8c71089e144a45ac8cd083211aa44ed1ef0b811b2e1bd804b202e0a0a362c6c5009a1b2a44dc1d11d8521d6026802c90d352dc41dc83b0b81213611c8307050520f633f84a88de319fc378483b9aca193c59547958122023418382830106119a074c0e9039639ca3c2ce330476303a05dc36501751bc62f88e1b26761b6424191e68af715ec2c387068d7b178c07881348d4f217c5ab44f78df2170a251c22f129e254c47f807f0d0e12dc2e54463a5163c340268ada875f19546aa433ba33e0c8a152c9ef163d082e0c581890661047e5e286f8821317c457640b3836e31ec6814085a80e2d0a026c04d010a02cc08483af15ca013440b9521252104260598109009a1a9c6d8833b117622fc40c94330846055a084c0b3009a232c95180b3176e399a059c04d0d4e082c616820b0212013435380b3183201343538e6d25921e62059c20b0212047c02686a701663064a1d428b8fa23bdc42a411f809a1a9c105811f021230645a740b3823e01343538bb7116a30640594109841618c402686a71b620a2c08f833b054a04243c284632afa4b2425141099a820422231c04d0d4e36c419d82a5023e2bec8eb88be867701343538c4508a204d40d481a506750a9608f828b054a10c402686a71b6218c43c2887f10d10a96218804d0d4e36c436788a70c6226a456882a5107a311422880d1224e0cee6258c090c9618541b3428b9042047c02686a7176e22d405987951e11047e02686a72a4219ac6d68463117e0cd419d800f0f32047c0528ccd280a1e8c974411f8862013435395210cd6118c40888bf07ca0cd408f833b243e004421488e9075a0d7c8d8951f05164c8c21d81f12ac20bc41ba8284867701343359072866b0a6c92d88a48417013446a88cb066a0ebc41d8335075e013446c84f719820cd427b887f04150a562d08e6484170cd41d7804d0d4e235446c88cb09ee082c08f835f009a0cd427b88d901220ebc04786a716b210a41f28533077e0c841918c6f264610ec9cb81f1017206c455382f106ea0a1413e804b06760a5497b420b81220ebc047804d0d4e205c5ac842907ca082c750887f254a2a9a27bc04d11b202441d7808f16b210a429988cb11aa2bec27b884d0d7a1bc4a4b484d909a013446588d910e30d7c57d484d809a232c46a88d901220ebc04786a716b210a457d84f716922c7408f8ae707ca1d4c1d690b90642414c5818aa103e22ae41788375050a09f402582171a422c3227bc3af102e024402686a709ee082a1d7c533102e01343538bdd29d2192cabf923c866b013446588d5066a21341d7883a8f33004ca0743af866a0ebc02688cb109a23644388d94875f013435386bb075e1e6407d813490e30134353833511962134434887f009a1a9c465884d10d21aec1d78b49163a47f4659804d11961d4c5228a8110e20fa417a8b0290e3013495f87e9084e061436788a70c622ff43969257042e3ac46a244dda346137441548698d760ebc1958ae715b22b8490f8869257e1fa41af87530be2487c0c28a59143a276c8d08bfd1eca1ef44468f6890d317c43a98a59143a229c1f288c50fd2206490f818517fa1cb416a8c88875f398c21283ae909b01343538bb711690cd602688cb11b2235405983351076013446a88d9119602cc4268f7515a1213602688d511b2232c0598d950c62013435388d511b2232c05987850f3203441aa8d13009a235446c88cb016618c435387850f322b841aa804d0d4e081c29a80d106620ccc1f282170446393455388190f52487c8d280f7287e03b241ec3551a262b9a3ccc04d0d4e312c60486150de201a426d47858d9e229c1528f751982) (ReplayFast.packedGroup 6 0x9c13881b10f1e451c0098011001e17d44e08db50102009c8b182711096002ca19837f133a25c4017878b1376189c0b8879325960bdc5b1801a8f1f458c0268f5b1096002ca19837f0022004c007803f23fe4b2c92e867d1a111e2e0268f5b04e2212c3c686270e473e548a346278e4e36d4040802722c601347ad8271109610c4005943300260044007899d12e200bc365817106264b2c00d864f107917d60268f5b04e2212c005943306fe17d4965864f0b7e124c8e381350cfa36143cc83130f12010a14dc0110026003c01f808102c109c613892cb00260044007829b269a03b214dc0130022003c43d8881110628144d989b711ca0f3c14d8c808bc30044009800f007e36d430a85e10bce3d6c440934c8c4316b43c9851684e309c431092e08c4b002ca1980110026003c01f80810e921d4c3a181068c4301347ad88d900260044007888510fa26dc502840f079e22f48dc8eb70f4a389445243af97e61d4c25a8cbb1b7509c6005943306fe004c008800f0072020413889c10c42041c1d78759096a0c4c312828306de0dec8b1914701b637ec39588af0ba5189613889c100161884083837f10ea31dc7ad462184e2270445385c700160dfc0088013001e00fc0408743012a1d243be87770fd2006c4dd8883136e21ec50283cf092616fc32688e5114a1ed4415858b0536227c3668ed684e30044009800f007e00e4040827119d60eba138c31311da16b43c9827f0a2621743918270875f229c0098011001e207c43d8881110628144d989b711ca42a41e78377853622921b9c3130f2638e2138c55d094d05863be81608087004c008800f00720204141827f068e0dec0f88d77228d002e1b9800b109601347ad80430c4a09c48a34177a42e041a021c0130022003c02189b90026004400780391b6a0ddc0bb914686ef01347ad827184e24b2c42f83af1965010e02180a50022003c00983771c0626dc525959086ef0044007801306ee006c3c881070eae010c052800b10962344111913707ca22f43f48bbe8087002c425804306e61e4443081070022003c0098377003626ec31089fd2ac2080461c85fc8c43004c008800f020e188413892cb06ee00e46da808113821e6c25a8c07004e451c71491628c4323ac68a887906fa21849d9437390be5122021c86f0016212c31086251b6a020431383730085189e0098011001e4b842818626808709c40098011001e00e4040804310c20df4227400b80161e2c3c881068f171c9c005804d1b5e17f2005c00f0022004c00589c10f1e1e2c083478f8efe140a3c5d2e10e4e189e0098011001e220402f89b280170044007801306ee006c2cb82712596375c4d9804d00164b842b4c883136d09c62b4886f04e2017c7ad885f0be721f4659437386e60d0e20a83428ad300449da43778ad20ddc8b192cb0022004c007803f007217cc4e0878b10960dfc3c78627228e340c970804d10ee3d6a3c7c0110026003c01f80390be627043c78c9e8ad317cc4e0878f0022004c007803f007215a2681c0db192521de33f8d428be70044009800f0be61de402f8f5b10c226ec8ec849306fe438a2f9c0110026003c43089bb09260dfc2f98f5b10be438c65945f38022004c007803f1846017a2b4c61b193d0dde0098011001e0ddc1b98d7e86ef15a41bb85f3228e031c052835d2ac23564ac8478b8c42342a2f9c0130022003c1bc8d7e8ad3004c0088f8086ff17ac0088013001e00e468192cb0be6451c43b8011001e004c01c803f0bd6328468192cb0bda212c2f789c11a16006c2f991470ad20d1c1bf8379070202948b1956105fa34743c5877f1376041c100822304b1347665080110026003c68192cb007200fc2f585ef193e2702685c78f2225340e00985eb001e00447904ca18022003c00985eb1e424f2ca1945698bd60044009800f007e00e43a48ca1020e340ca1987590ea615a2681cd03138217ac0088013001e00fc01c8749193f218464f4d039942041c3a7959084e3004c00782709943003c0408011002600fc65045698f32270428b85ad0c06212a0aec6d90dba15a45ba85951272261c0ae85218a4218e267dc06b052e497a671c0ed2595094600780110026281442f80130022003c4dd804d25c202948b183f30cfa50cc45889d5009a4b8433e8355230e180c7a683f311623aa489580110026003c4ce8971005e1e641288db919da2e747c6894d12be1c443898c7f22ee08bc18090690fea340c7e54cdb809a4b840098011001e21ec9054ccd9a06571cae68442998f0fcc19888b101a219f4747872a998312d46e747c1917622f435887c0988718546214cbb97461cba65aca23138e09ea648c65b16ad32265be85be98f717740d581f498e3186c267877f0bbe28dc0fa81ab0bc9313e6358fff01e24b5a058cb6709aa08ec3bb80b11d4246442818e2f22be34a24fec8eb0c42390223ed1bf0302156c23e89fd00e1270e60f89c2985b01345628aef164e20047834c2994d201345424c1990fa3022607c6890cfe3026569804d15892fae4408ad297b3308c3ff91eb0f552f1e93c8db4976f15fc1094bb58ffe21525d0c3a7074206948214b879fba3c6ca174b859e022c425becb0d09262d025bbc5ab1bd92db656283f315dd2d6632a8afa94273c6c19744a5894a32d2506cc9315b1280611b8ce293c3)) (q (ReplayFast.packedGroup 6 0x193c42586570ca605dc12680130022003c4ce8971005e44dc6fd8db91232252c13983250b86078c10286f9092603844e085e1259509ce0b092e1009a3d6c12e8657002600440078971133a194c0bb8027014a002ca19827106aa36e45ce895f128237ec32a8a050c9e212c465864d049a031c2de89bd087a11041d5831f1d12229418088630f6a189438b89ba84e30584970804d1eb6004c008800f04e109760b092e1009a3d6c0098011001e0974138ce0304e1097601380a5001650cc01c816125c201347ad817706fe0044009800f007e26744b8808110fa281490b81071f8e16fc6b49147226e08acacf92cb0026004400788631e4226ec30e8493138100e60b092e1001650cc0bb8027014a0dfc0098011001e00e46da825d141e380c4db835f075a46c42e0914701720dd48b3812684e322144db425d84ba002ca19837f004e02941aa817708760bc421e818d02c24b842e081630022004c007803f133a00e44b8802f01020cbc1988e890152485c08382291b720c847fd81f10ade15cc6fe827e84bb002ca19837f004e02941aa816125c201347ad85c10022004c0078177007e26744b8802f010205a412e832f066206540549217020e08ac1148ffb0d2215bc2b9868125961cac42587590bc2270212ec027077602920bbc16125c201347ad85f3004e0294005943302c24b8412e8e0306aa05dc96583e525520dfc02680130022003c4258f5b12e200bc7dc864f04e210d421986dd0dc619f4666922d0f3109c60b092e1009a3d6c01380a5001650cc12e8e0306aa05dc96583e525520dfc425864f0b82004c008800f133a00bc0a8862c84bb009c1f28db5010221ca0bbc16125c20044009800f02ee28140268f5b0b8e0f9401380a5001650cc1bf803f133a25c4040825d136e380c1f89217020e2f0c00d862504e2232c42586c5267619fc17c85c484e305849708011001e004c5e1801b0c4a009c052800b28660d7c1bf803f0102485c0838e03133a25c40178863117a26ec3f48fb909ba554cae28e5d19c1097601383e51b6a02041a282cc82ef05849708171809a36ba0b0d38d0022003c009817100360584425802702ee22044d981bb8022004c007803f01021d1c08387eb04a105de008800f002605c40dd8a0f02c2212c01388a71b6a02043f4881f110603b44db867d1102140c4d98345184219ac92d827704e60cd444a8ea5255d05c60dd81611096009c6da80130022020400788e102ee09743f4888301da05c44db867d110226cc335833484bb0584425800b2866009c05288a705361f341af827083770584425800b2866009c05288a706560d541f9842d0376041c12e87990f9a05c43f482719bb22384335802d114a21541d5923682e3004c008800f02e1097605283f3001650cc1aa80130022003c4ce802f0fd61d4c076833111020654395872d0ade1724115892a8377009c0b0884b03760252128c0130022003c44180ed136e19f467d94e88377229c195842d0026004400787e902e3220c07689b70cfa22044d98eb729d105860b888ab004e0294005943303760d54197832b001e00440098881136617d49c6888906fe00fc04089d50f3205840838cdb0e5209442e58ce28377003c0088013110226cc0b888ab0016229c01380a50bea4e343f4837f007e02045078747020e00b43f587990f9a35fc1a38375228e06fc22091210dc105de6028a0e82e3009c2fa80ed814a36d400980110102003c458804387ca0fcca524027801650cc0098011001e009c1a7825d141d009e12e916302ee009c1d58254804f004c007801104e2212c01392e102e20dfc12e916302ee220c4db89b3007e0204227804302c203b496580db1cbd03b6008800f0026006c12e916304e2212c01392e1086209341bf899d12e202045fd80ed0a06270433e87490eee31e42cb84ad137606eca3788331f623a2a021c00b004e4b840098011001e00b4391887b1162281433e9545061a010a391c02725c2004c008800f07ca21ec50292830c4f14b43ec866f25f6362a2fac67d0d1204d4965444f804e4b84009800f002205c444189b713661fa40098011001e21ec502872321524bea0bbc25d22c6003c0088013007236d4040914702ee0dec1d58321064607c405c827b08ba049a12ec02725c2004c008800f290210242b441778022004c00785f5140a451c1bd8171136609c4005802725c200e404086271952220c4db83a107464e240bb8ba900e2218c5c4844f10ea1e0c12e85b52a59189e0078011002605c44d982711096009c970837f07ca189c347820b11621b7432692fb0e47275400d4627804e0f940078011002609c442592e10c4e22c433e868919c5189e01392e100160dfc197914706f6003c008801302e226cc4ce8039005e02044548ea90e4601fc31389af0b961ca44ea87f88e47009c97080130022003c01c80810fea1fc408393450f31189e754832f066209347aa8925000202a44a88325045e07c4393802d050117d6013944682ef0c3415b827a82e3009c44092e0804f09c442580110026003c01c8081009a3d6c01387490c4a1e64189828306f61c8a013c0810022004c007803f02ee009c2fa89c1009a3d6c138884b0e4636d40268f5b04e2212c00594330026004400780391dba0dec093861d01724b2c32791aa804f17d44e08db50102) (q (ReplayFast.packedGroup 6 0x2cb40a6826915f911fe0568eb90f9a2d5c3da803d0c4a2b4c5aa8afd06aa21f4596814d0efa0c240e48269877e4a3c44941c98ffe1f345ab8eb90f9e1ed43d381c90a6614d40a6800f077e1cdc21d864d07ca191479b8c730d723c420e4d1eb184502b63ff877d007e02b45ab862515a62d548f98afd06aa214c01e8b3910422a1452487ab1e4e3ffc81594ed137d02b63ff877d007e2154184830f10a61eb43d5854d0aea01c40078c030e7a1a748f592971d7a4ffa01fc62515a61df43ff8b55015a238c3e68afd0f5a1eac4e28c030e7a048c10b823508fe00fc00781c900de1a740a7889906aa361c1d141c98efa02b43e687ff0f5a1eac601873d046a2714091800f0392085c3128ad316aa238c57e835500e233ec7088ae8839311fc01f806d00d6050c8f5869d0ce250b45f140ad96ae00f447982690f961df431287ff16aa2714601873d046a072443e8b2d0b8a1374ab680ac8b8b2d0c587887d165a003c2e292fd238619348f045c5810a4dba0e4c77d0ffe300c10b862515a62d542e281c884d31df418980f7007a189456987ff16aa215c31082170e7a15dc2d781c984c63ffc5518917163d03de3ff87cf10ae15343d5403d8efa1ffc5aa8723007a03dc3e785ab10ad03de5aa872311c200f43be89c501ee1f443cc88e10efa00f44e280f70fa23ae43ff873d0392003ca399234839318b491a8141828e192207bc7ff10ae1bcc37585a5001e395c5ec403d8c4a2b4c47688e10efa2144423830f061200f437786fd01ee01c40e481d3001e2a8c64c8b1f0bfe036c48a40f786121df43ff8c030e7a09a43d5854f0a56048c28c800f09b206742f1403d86120c3c3ff878b00e200f475a800e807b1ffc3be873f011e0c3c3ff878b26ba2cb4038830905e218945698afd06aa2d5c3be823504d23ce43d58ae90aa2153c295803d029e1cf407b85eb0e02146485684d881ef00f4047878f01ee02dc05c81408f1f12ac58f84d90a32188c88685d08f170c3c3be87ff00da1e3c3c587aa8f1f0c240078ec900da1df45ec47238c4a2b4c3be87ff16aa1c8c1788313061e0c2457e83550f2201c43c7800f085a169442987cd16ae3ce457487990f3628dc382479b83a64b34a9983a28f1f1ffc3be878f0e7d1e669f692348f231f3c2d588528f1f1894391831306120c3c3be87ff046a099c134878f0f9a38943d687ab10a6229434e854d252d1e3e5aa8ad315fa0d5410b8b570f1e1ed475c884903921e4439b8b1f0c9a42b4382479195a626fc19980b901a2036c0938aa28f1f1ffc3d588530a9a1e2a391c72316a91e2e3168c228e471df43ff885b10aa1ed42d687cb168633745874641a5361034236462da34a47aa313c1d70c463b72312c23b0c431df460145f58caa2cb22f9c80b1012003a2f0c8e5182611aa2e2c4cd1e4915a62a08d5e8a07173c2e580e500f6130226ec09129a228dc3be824488a321ec5aa444f91b245b21bfcf2b1dc50cd615a8316859b188c02586208583220c44282b395fa013457741df80963e2407989050342077a058cea1016208ec5b38bd703520d0214dc04d05ca44443d987d523d509de5408aa116f2035c1f88330814b4ce436086bf014909ce019803506662862138c37b186909762fb86dc84a330c4007423d9a82352495481bb884e003a0b0caef20fa2ab2092c95d117a161c45f4107812210b2076c8b111021fac593402d9b821cb200dc5971bad00463568450801f002c97080110026003c01f802d047a041a005d38d002600440078569001e004c008801b02c2558443189bb0402002ca19876706c622244ce8971071a00ba04ac02d020e0044009800f007e1ffca2e4043864a0c840b482b323b900be1908d3b0e25006e316800f010200440098db5005a041c021800b28660584ab0836908620dfc4ce89710ece00bc4e0809501da220433e85f51366212c62192cb23421a5c09287ff003634e488384dd2496423a092c0ed0bea094442540958022004c007802d020e00fc3f4945c805f002ca1981612ac21d9c2188889005a041c1bf80130022003c4ce8971092600bc3f487ff01da006c44091e10bea34e43dc87bb28be52f2017c02d012a041a016c0130022003c6da8081014a283c6028013001e00440528a0f001605840b8802f25c21c9c6da887b1102220c50289b3136e00b496590f5026a3c8433e88b10fd21fac3cc87cd274e1eac296864107164a5c1d3812502420a5ca42402d801650cc0b095610eb600bc970802d143e22a4641402d8022004c00785c7005e4b8444189b7110226cc43d8a05138200b442586c50d1222c43f48cfb2a8900b6393802f0016003c008801325c222044d9802d110626dc43d8a0502c205c433581bb0f9a23842d688a507a237b20ddc0110026003c01792e110f6281444089b302e21c9c00d881f03750296005943302c255840b880a506d200bc9708223230d05c601792e102c2558400594330eb60d8c0b89163177e22ac5dd4171801e0044009802f25c222044d98171140a09744db87270c4e566212ec02f28f105c6a23802f8026004400781711376002ca19804d1eb60584ab0875b133a25c401783630402409c5f38885091a26dca9a8e0282e3004c008800f02e2482a0aec7ef02b905de160831882c3002ca19837f004e0294138835502c24b840268f5b04ba) (ReplayFast.packedGroup 6 0x2d5c501815b069e377c8d88afb15420c8c25680b91b5e193436e86d9041616445294de1829a22bc0078ebd083a06041d487a70281377e1af83f3076612b489b8c6d087a36e40f181b71f910a4e6d1879b053e4b7c0d6929b0f662bec2bf8a5701060a6456881f10765002688f814d0fae0a4c004879a8527447c0a68c150fae1f4c3d28ddf00c646fc1494ddf8f4a14cc6ecc64b02ea0554038852500c5372e0eb86230e0107660ec800e993b185464e4a6b8c06170205ac409236e289c1e7942708d211ac75f8335056a01c46308a6b016a018c8da87d92ab6307a3fcc5c70d9e19fc3fc93729b8b4cdc99a4dc1902233ac05143ff87fe3aa44584dbf8bee172c70d825d0db2436c0e08565127e25ec2604dbd882a19e26dac2df258536be0e891cc89d303cc27448db969e21f491387f9809a2c9a38fc07900f61fe21bcc3790c3e3e245b488db1dfe1c7a46dc61f16d2135c7c481ad11b51c7e97e85dd1c5d0c660d6860482ef0a1414089c705ba0c640bb806f0f6247ac38f4dad837a1b826d2d38515160d7455f4c0f958e303c5614da189aa1cf26cfc423001d366e1f9843a9b2b1fcca374d8d86220ae47db4d8b8d7e3f8a6c4caa11f222cda6c1caf11f222a3a6bfc8171032003a6beca9b164a3e545984d7b846a2fea6b9cadb1f2a2a3207fc2e5207e03fc37b41259a9620446d881ad0d8a04944e485831a4d35c63398c129acb0c2c9d24d5d9c2e003a69ed38b1f0534ee0d592b09a5f2bf4690ca4b15753476188911c9a1345cc68480930375345657783ed15b5342e05b80629a13422c5f0922c8e6b1cd455e4ceb917a06b445d40f5883211b201dc0f50075338e17582dd10a91bce2c386f29933234c08546b1917e1064007458983ae23b4238452f8616105c23740eb8a5e0d945448f491e8e0d1c2c480eb154e086420a9009082a171c43f8ab9193236aa075c52f155e3d1c7a48409068e0d945448f77155617dc0758aad2566034491540eb8a5e0d945448f491e8e0d1c0268219154e1024075852f009a3d1c7a48219154e10242c486b119c64bac0a68eb919d5338e297804d15763d2410c8aa7079e35f2656c85708be214a358cf490a5e013410c8aa71e8e16243588cad15711ac647194428b1314bc1b28a891e923d1c1a386b10b12013410c8aa719c62ae41e78a27029a055475b8ba9171233ae7298c1f29a5338e29783471e8e3d241b28a8919c616263588f77155a1ac443e8ab90cf2086455383cf0b1119e64668dab1dda188660288bc8b13289c66d91b501d703ac19f452f9e920d1c7a383650cf223b446c8abb11062a9c3588a8903ae336c1e5929b079a3bb4959833d01d616240ac93ed28e60cf4297800e8b130ea40f682e3048e534c00792d909a6149c2cf86210b1215747914cdb88ce336c15a83a099b74ad419e46799512075c33c86b108de11ac15f92b5067a1ac620a84091576220c55346799512075c3588cb31572336c037806b0cf2338e0268cac99b732cc55c93ed10fa2ab2659cce31c4932b643d8aba8d63075c6568cb30d62003c20980ef08d611bc15f8cdb0c460144093817d25660f8266dc1d722b24aea358c1d70b4a1c1435286b1246932ce0eb8cad1966003c2d287050afe161c66d85e10fc61eaa671c3d51f49336e3e68ccd914a111c8ab4cb383ae104c2f086730b563a6c3824cad86164d1a64fc31d0b8530e665292c918713266783880d04260cfa640c1d718f7188c3844c7391ca229261cc6b1001d30d66a48d411bfe003a618c1ad0d8913d627a936497c31ac45f04c058b0e1b125f0c6b3001d2f662c18b9b8356003a507c3752601281601e8b4a93fb200c402800e93ab469482349c18ea224647f5913286530d6c6ac40bb8c16031c3dd85c3018e0d94014870f01760ca40b691329377067c0ce834493731d2c3f689b7aaba20aa083c08f020d26ce47f848b173926763c9837e92e31eb42c087b0922f204c76c45538f5a1ecc2a98536922b06b400748f38b96174433f8f0091d70dbc63048af8836481244cc2fd0ec6096243cc40d0a0d21de0478091085521ce3278b2c90df1d2caa948519612382c59e484b874e0e840d2842c907b1b04007480b85da108c3e2c817001d1e960348be100c51e6e14f83a68f3350543e59125019e1eac3d6800f26ba56045f0954502fe3d823c7c8ed204505c620c841702e11e2e22492cc8e47135437ec5df0d561bce2f28c7b0bbd197e3e2941a8c5b003c12294d08c434b643d58d190a4e003a304c77503eb28dc0fa45c5a5f22a7c3048b0a81130224591403f8aa647ac01f44dd835648c223fc81304df20540074269881a003a0e4c26f08e102b60388677061a560a045c5e90bc6133c31740898ebe2c9a043c8e5039e3e2c2354063810e022c044800e807f1e8c39e403d815a1f345ab8f0d015a00fc01e8b5500c61df43ff831310b6162c3e7929b0f9a2d5c75c8b390c4a21f4596814d039232b43d38f2704c60e947ff83e5290507265ab887d165a4a3c5ab887d165a192c33e93510db1018e056803d0c4a2b4c1268afd00c61f345ab87b516721f2c5a18b5506aa3ae40ad8821150a281c39b89dd1d12197c5cd4063815a3ae43e68b570f6a00f43ff862515a62d5457e835510fa2cb40a6803f0efa11fc42d82691e4e072411c83d900c60dfa134cb5710fa))))) (q (q (q (ReplayFast.packedGroup 6 0x447c0ad8b7520722e741dd843a82bb1c8438c828504fe0cdc1c340d58f961f4c4308b53008e10c42e38b4f1692052c5958a81148a447c0ad87b501aa2cdc41f8603246a05741f282d11cc219f436e818b13e10b4630187530b7e10c45408a45105620b42c882d106361b740c58d6914a50c6e41682d110561644342892517ea23a20aec7d3029620fc88f815d03a236220aec7d302962cac5a98b370f96447c6b486030b8202e42188b4f0ea629140ad87b5154205745868d850b2e34142b986851bba1b8a0aec61d1f262b446fd80d127e63b7455c40d58fa6011c0a580d511b248d206cc6530a7e16fa06ad23521de35248eb404782ba1f4c58e886116a6011c55085ff02962cac3e58b4f16921d4c88f87b511022d5c5f980d515a20d6477380db0cfa1a542e880d915f6236418d87e911820f945e7431b83aa1d4c3da882b0b161c14326947481b32a8406d8a4502b60ccc3948f6481ab1f4c3e58b4f1692052c595886116a62c7488f804711022d5c0ae8aa10bfe1d4c522815b0f6a2fcc06a85cf0cfa1a5418d8d5115f503563e9814b1656035493b841f19a103563e98b1d008e2a8406a80d901a221845a985ff02962cac5a48bf302ba1b3c3e58b4f0ea62a04522911f02b61ed44408b57095220ac416853b19061cac2e483ae8a770b2c17a8be106362bea1d7cb75121624e44c883ae89532d245f986cf150229143f487ef1cc21f045ba890b0cfa2f8446c89391322336457d83af0eae3b8455c43af8b3214ec2a08639110a04f20aec7d302962cdc0238aa11f2a2caa023c7d3163a1f2c5a7886116a62d240a580471bea0ebc0ae8431166e2a045228a03107e12a20aec3af0fa621845a9804727aa052c6fa8b370f962cac58e8b4f16921d4c5408a451406447c0ad87b515f622046328bf3245627bc25d91f902b920ee3cd806282bb2cdc5958c6509762fcc5408a45107e05747b243af8fa621845a9804727aa052c6fa8b370f96040c5958b1d169e1c2c56883af15f620fc2df8d851d66436c24b883b24564074a85902112e50ebe3e9886116a6011c0a583ae8ebb024404686c50d750ebe1b893d5166e2c745959235245610547b140478fa62c740a58b2b169221845a987cb223e1f543da804723fa23bc3ae8623075e2b444408b5711f723644ba43af969e2c745a48b0d1502280c1d79421090a18cc2df475d81a210c40e98b4f150229143ae8627157223ec095834706e22b44071822314be0cbc4f8c8851cb123ee5a7875302fe22045ab88d91902162c2d0883502e20bc44f8475d83a61d7495b817f1bc2236493a475d961a12d455c8051025e0dc43ae8ad091df1f4c58e8b5311de188c47d49759a8230e2477d11f03a61f4c58e814b165625d447788810b9e2d5c33e88d9200a1c0c2d091bf02e211aa477c34706e20dec56888ef157125d658e8b5311f736ec586404783a6056c3da8afb0d9e040c58e8b4f16921d4c5408a4514061c2c8fe8bf311022d5c0238ad11bfe351450f94210b96034431184bb16d62ae467987570fde468c2cc88fb131e064c0c4897496d7012c5b5453d8ca616fc29e863892eb2e7417d8cf491f735145ba88fb12ea40742e185c10ca6125a6ffcad117e61d4c522867d0d2a35467b287e922d63342023cb1d23fa2d243a98bf30d9e040c5408a4514060d546fe8f650fde24944908911127e070c0238d511fb21ca41994d5197e603842e48cbb000a1cbc1968633087a11041558ffa808f0d545a4875323fa040c58e8a811406351450f94210b960344023862309560be46a88ab90096437c0948483215537f634a8df981c635126facb2b166e19fc58e4ded95de346c54a4deb91062b6a6f2c17902de1e6a6f0c1d521612dfe5bf8b569bbf02e4068812c9b6b2cdc57d81bf154109466a0842704a123464688db5084610841284db591a222fc45e8d9b90322f823abc7571abd32463f58bbe988311c46da846a93ab324459c4451908a076214cd3ed13a9052e02687d3001253ba05bc14b00c502ce2f185e90c2a136a004c861001219f488f814d009a1f5c05986a327da1aa4352800f053a192429a87a307b238dc45793610756020c2288b55163e2b4c14c8063219602da14cc29917ff07c44f44451801202cc35486a5223e05343eb93ed001e192429a829d0f4638dc04187d507b24a6c1d59361115e1a8c3e987cb0cfa21ec5a78b5315a22bec9d48451016e018c14c820921d6366a228d0cb163902ce02680b308a202cc02687d30f96002488f87d50f6a31b40268bff188221ec9dc4c41829a0134a84887b28f92ffe0a6804d02b62ffca84887b077e2bf25ffc3ab188206b45ff8dbfa25a36be1ec800e97ff06b41d5867d009a19341ec800f18562d6c43d8bff1bca4c645a88b3915a62c7c1528d85077e12a45178dbe98db21ec4498c9112010a4e6d192df17b902ce3e987cb0012447c3ea8b4f166e2d4c5408a45009a2d5c501867d02b6180c1498ddf15a20d3c2568de10c9a19646d783f3077648fc6368f9f01662dd26d7ca8114060e340ad8afb1b5e0abc8ee4daf95a20d3c9c18325017236ba6f0c6dd0db2082c2c8905b07760abc9468a529bbf053414983ab0f3619f46f042938cfa05341498ddf15a237866f08c2b225a2c74326817f1a8a4f8c6c280d109062c3405b93929bbf180c5408a45009a) (ReplayFast.packedGroup 6 0x254474926d15b1076e573885f15ba2b8c259836f11c60c4c973888115b621d404a8ad911d249b419f846908de03ec1eb81da91d3238c2088413001e1f34767409591022b6c1b78c9301a21c3419f87cd0826471404a44b395ce2b74126886315be276c52c8ad511d22b642598375151a472c87244b395ce217c572860319260344344886315be27b452c8a1d18422b843a68bfd29e612ca474c85f15ca2b74453860310c62b7c41d84930b7e011c326864f151a2b6c1ba80f324da0d0443b952490772b541268add13b6296456b90e5151a1d5e1ba87298c3a077a33ccae715ba2af4394875715ba1ca4553885f15ca2af4696835f15aa20ec5748a01082a23346528a770cf120ee42f8ae506be2b54696834710c62b7c41d80d101e6283241dd2ed0682403c570475795ce218c56f885f15ca180c4f68f4d154e20844ed8a59143a20ec101890912ca23a40608fc7064641dc32783c919ba2b6c21890e515ae01345468ae90fae1d5c5708ad90fd61a2483848e994b22b9c4318adf10be2b943af860313da276c7a6883b040633b40fd8a1d172a44cc2df8711008e193432787b5151a2b6c4948375224623a45708c211c6603bc888921e91d31fac63195c5042e335c56c483b95ce218c56f885f15ca1d7c4ed8a59143a2e3438a8979091a25544228b95005220ec6db484581820c9241dcae710c62b7c42f8ae524122b5c0258375171a1eec3da875f1042276c52c802f08621f5c5708227051a079c10b833d068232d488880ef0f5a10ac40b8d3c8faf012c1ba87d58f06211451d472990c62b7c42f8ae50c062af44ed8a59143a08041b1872915d227b43e087d515b2356434480c10a07282c1b182010ebe45dc90487150f7625e424689c1125a25ec28147d595be08043af88210f822a343ab8be715ad1f061b1907a8eaf03cc30e8fd70bca1d2e25589a88e530d8c5058abd049a276c52c8a1d009a2b6c1288add1716193c4f68f951a6a16fc7e3872115b20a6c570886f13811c86915867f04ba06245c680e5125a25e2128c8cb04a2350438ccbe1117d1bee574869fa59230bcac4465395ce217c572824d10c636a456f8b8d15ce09344318da910be2b941b1832501821bec329816915be282c4ed8a59143a010c3dd9155043644cc38a465390c636a44f445e79a96257418c8db08b931c4c38881fb1365163e564875f1599139e30a86fc828700ec0a18d0a89cb139427385be8a7f231c45e453d966e165c5a744b3943653ea1a8c351096514eeaa6951a85ef17c417b450f8e965552254c04d13850ebe3af9540870f01344fa431b8656284a14dc32b20fd0a56303908684ef183463c42318bda24320aec7ff1e5105663a58b6282ab01349a8414f90221eaa0a4c1ab0461018e0a480628287050c0314101829e018a07cc0f900c5032e0658062819b055403140a7814e018a00bc017019903f600b8158802b00540ac40d9802a03f206bc0150201035654a887d1541013e5ac8aee808f182c67f403990c2052c3eb911f0faa1f4c3e587b5169e2d4c5a48753008e035457d804f0072180c3058607166e2a8458680d7157233cc17e87e9292a0c6c1f2815d1759035e0e98afb0096241456880d7246a09dc35680d884ef206440b8ca081b323141f29033188d035e0e9804b0d5e03c42f38129098e032c0be8a731076278201cc7d310c22d4c06a8afb06be2d24023804f02962cac3e585c7169e1d4c5408a450f6a035c329848901b2421c2df85c10eae20d44158b0d09062ae417a87e9292a1fb43f5878d06360e1c45d88f90d9e09dc14a8039030a242c4cf869e807300e414d85de852b1684265850e84ef194c2df838707ca120c8438b0d140614f444280ab15ce2eac8b5842115a2003c197829504ed0e1e33e86ad1d662cda18dd4950fd20e1a06bc7d30f962d3c4308b5316921d4c06a8047009e052c3da923501ae20b43f4831b07ca0e1e73088bd0d5a23e218dc7d30f962d3c4308b5316921d4c3da80d5105a1fb43f787e9223e2bec1af804715022914501815b088210ec0ae8ad1077639d4623415d8f961f4c5a98afb186a23e4356916b16062b9a06bc7cb0fa6447c0ad814b16a62bec5a78753246a2cac5408a4514060bf417d8919122205743f6882720720c6c33e86851cc2035c59b431b8fa61f2c5a7882715f60bf43a9814b16560b4459b86ad1cc2035e1f286ad030a1fa44428ae722d61084568800f06aa0cc419780d101ae1ca464e804509e22c320aec7d314062a0488f815b15f61f2c5a782fb00ba26443da814b16a61d4c91a8b2b148a20ac0ae90390e5612ac18d82d1166e0cde35685de86371a14319859909ca16fa168c64f293505763a989b6809f1f4c0a592350fa61f2c5a78b530ea617ac57d814b16562a045228a03223e056c3da804f0c2a187459b883f11f22a846da8d4d0dc619f434286810b2a22ec81c8e7a809f1f4c3e58b4f16a61d4c2f58afb02962cac5408a451406447c0ad87b5161a421c0ae804f0cfa1ab459b883f1ae905763f48819102e20ac416800f0b1e061481c404f8fa62d4c0a58b2b0f962d3c3a985eb161a421c3eb87b51176231447c92150c32013c168815d19e50b463e98afb16a62a841b587cb0fae48541f28b4f05a206cc22082fd02ba2ae2168c7d30f962d3c3f687ef07ca2bec5408a451406)) (q (ReplayFast.packedGroup 6 0x2ba446581f915aa094455e83490186296450e88a510c60eac56f80d313d20c8c834815127c6549c31a8ad880d3030c7a2885f15ca01a4431850315be0ae4a02406981863d14335885f15ca07e456a88811112296450e88a510c60eac56f835f0e960c8c0698ad90d4601a40a841f9818623940fc8ae91e8a19aca3988a518260f54296829928b2487a0fcc8e50d3d030e44487cd0fb62e243ec8e25018623940ea885f15ca07e455e834f0df63d1444094730e962b64351911883f3030c42f8ae50fb638944728b8903aa1f4c56f87b504a22ba47a29473053245dc90f9015154d030e49c8ad5018609445748f450fa62b7c069835f072635a456c917b1519030e55e885f15ca0d3c3e98adf0f9a2b8c36787b51712056c28a81f91196030c1f2832f042e1f6c90a8b8d1b521c440f88a59143a034c66e953f15ae2b64930837e83f32b8c56a8711171a2af452c8a1d15d22e1c0fc8f6b1346065446e823c81871ed43e98adf10be2b9428a8abd069e1f345718ad50e222e345c4815b1112296450e820301862ba46a58c4515c22b644dc920d047b125480340c395c6276c52c8a1d0d9e22040fc867d00d2030a0b6cd0910021f345e1911119d610a2069c64d1112219c4ed8a59143a1b3c41d8633066e2b6424985b90b7a2b5c2538a8d272e34b46bb816d055e13dca5e88810c6e2ba405788cb047a034c55e44a7894e3d1457488cb0d5a00446a4956f243d129e02686a3094e2ba241dc51512b10cde28a888913b62964367863315b220ec303920928be170c38882b1297a220457488cb047a0c7c39a8619066d20ee3198ad90c9a2b5c31ac047151a18d447288cb15aa2ba415c8069094d18d630a863515d23d143519091189619140e98dd08c6b185435692a9234e55bc5eb85de866f276c52c8a1d0d9e05ac0608715040607eca5e8ced172a220431a847915d212ac19b46338a2a1c2c44489db14b2287436785f11076517c2e187150e220ac4a5e8ced110218cc57485cb203a232c2558da903f62e5483184bb15ae2b84a1887831b8120ee32684930b7a2b5c41d8363069e0d7c6968aa7157a2b5431181d711ca189c3818709202a06ac2d0860e907717c44448a59143a1d2c19d8325110218cc27b8ae91a8a03841288abc8e972b9c2f8833b13b629643678adb10c62b7c28a86e9072652f410191810e290e4e2f8804d0cd6218c56f851515d20cec52c8a1d23563f1c2df81510df20eac38987b5114a0ae4a0283928dd325647a545158e921d7c3a6876515c62b8456b88e10f9a323a19dc0c90675129e441939910c62b7c25386150c322b5c5468493008d129e7a29405273219ac32284a71ba205bc38188950725129e6258f4480d310c47a288a7273219ac0348867110617ac30595270be22a3456c907922f650145708875157a2e1c43193f3094e2a9c02585190a2a16b43a5450391063d149cc885f15ca23944708ad515c60d7c4318adf0ebe0ae41c985eb0c16549c2f88a8d15b241e48bd8ae1157a1fac6634393a7323d14335888310be2b944728ad506be218c56f82b90c8a23845718fb909661d7ca398c1f0d9e276c52c8a1d110221ec06187b920ee25e4a5e80c1018e47842df9133151a2b5c0f08623016e0e4ca4785e300e2487c56c829105961eb43f4881513a2425c57042b991064e644728ad506be23845718fb909661d7c36789db14b228744408f4510f619f437786a30dd207e456c8abd0be2351406180d10f7241dca5e901d018e4784546850315ae2dac55341f995ba4e647a2866b10ce10c41f988b10fd207e447087cd114a307c1d58e1d0f5a4e5c15c8071053205cc0be958b1a16046441d41f987e622c43f4843127320d3c440887b06562b8c6c8886315be461c10b86530e7e2a9c3c18ad7121a47820b3c70b1e8a17dc0268ae915be27bc3af89db14b2172c0fc8e210aca402c36c8fb128de059c5ce894112b907e6195804d0bee2b7c57484ad13de537c444897509c6172c25585cf01c207e43af89db14b228745ba892517ea267c23a84bb0e2a2b847648973243e36a440a9010933f130447f87eb1cb925d63188ad7121a36120fcc7b5009a2ba42fb8adf095a1d7c4ed8a59143a537c4ba8b890206056c0fc8ad70b2e36149038277106a294c4ac903883f3056c2fb804d15d212b43af89db14b2287427190bf1a8a44c40fc862ba01618aa0fcc75f124a2fd438881f92b9d25d66a18a8c92e72af42fb84ad13b628740c289730c9a2ea446f86dd054646ac0b1905a92e7411c55e88890b8e1b3c43388210ca62a9c85f84ab0f063a124aec5cf247e036c0e0490d95ce243449cc85f15c9243656b860715be1d84249945f0e222b7c3dc87bb15ae29644ed94bd0c02165c5ce890f15be1d8424984f317ce0804477c047008923a618985ad0f2635b241dd0cb15b119e635780f1188512ce3dd82031719118e42f8ae72b36076e0268efc812b1ae490f40938eee2274874402788c62b7455e8ae710c6217c56f8ae50c0619e40138aa71b523d344f683630ece1c4c4ed8a5924f63e32013cae315ce2b7442f8ae50c06218c56f809515d201344648adb0c9e009c2e080c7151a382c56b883b0f26012c3788ad8804f024c783836f082a3294406833f0356009a04acae315ce2b7442f8ae503b634b41af8ad506264b9c4408adb10ea) (ReplayFast.packedGroup 6 0x2bf4a3e8fb91686180c7e38a8514921be419083ab16aa51f459c8b51168612cc3018fc70ebe0e345428a071492478437485bf1ad217044f68151161e41a4551860919da44cc5c68abb12521ed43188e8719e60cac1ba87290e4133ce569884b050e288c4e381e7042e08a4795878316950dde326887306ee33cc94b460984021db41b186090723247448c896712220e441e447219f8e2cb45428a070e422c7a679c52d0fb219bca5c4141830205f40a085351a15335e07983450486331c0074cd1a95e527419f4cc78c3225ca662c01918b1330e161817d00e1328640287ad05224d7224fc5a7093e1462647c8af083a003a353cc790d4d2e866178ba098f3222443641a5834a0052635cba70f3521b64368f0c98b31eb43d885810a6d3116796881e9873217c618c86d29dd30be1d0841d0836003a60dd459001d2fd6048808d0d9921b60ff9234884f2d446828b3881472f8c73480a310da109c74d88c48a7f369c18c853e97e7234c5f1c8bd1ca222ea5ebc5831b4d181639e84d70bc623140d4860490a3193c4284bc383fe2eb643f846297071ffc3d64a058e16219c797874d14092d8e6df815317c52d663c18cc4960720ac41a82a905a63a2a159c67f0d120aca573c78318bd2b766d18f370c2e054c13747558eaa320a553c4b515d52a1e1c18e9910ad29ce308867f2456041412e46098f762e3206cc4cf1a021dd43a1914d03da29cc30490790bd2083c06c81a9102208641d480268c1329cc3ba914d198620f451b86090de60c6435781a70432368c6b98adc94e731ac30e8a7294f731ac30e84cf14e734043ba80f10bbe161c9794a3b917622f4210883c9437193c6a64a1397c225d2506c217242d27d63f792fe91a3195456241db91a2076a4f8c2ed27f9076eaa381db0bf9278645e88bb08422f824e1c8bb23062f824e0d30d19d6460c00749b7818e2a524cfc78118bd25d66cf88be92e71abc53d495d8e5e0b5c39549398c3a012c78e8d6b03963e2479d800e907b1afc41e490d91da0c4c420c5ad1fbd20ee46a8e0f0ec32f8445d474b839e23b442085ab0c811c5e3be823b0e811bee46b8e428de71ae435a800e8d3f0dd431a46538bca177c07881f48c6f155c2d7463581e63082319c4831e45179e7ae91b28b931044209800e8b732f84460410b91ae201c08540fd81fa068c00a40fda91e068c07e456d89ae177a07ac1cf01e915061878fde89ef1fb4411856d1d810a66676897904061c5a013c46315ca009c56b860700d2218c56f84930b7e150427b8ae9009a2b6c32782988a83009c56b846315ca01a44318adf0406482227bca1d14b2276c0138ad708c62b9430384f700d2218c56f8765092616fc02385c301820e6c4448cdd110224347c6439b80b615242a085c91f5a0e6a274c61909d116263bb887489ef179c231802715ae124c0648ae50c0e170a273c8d7100222f445d87ab0afe05c21acc3710b1106e63ff8c0305161a72069c77d062647cc42b88ed1e4d009e01380d315c21dec5718783154e1dd423188651112194c27b40d388c6009c393887515b601a400884e6812b23645008c38804f025456c80d315c2118c57289db14b22874034801110c6139c56e802715be2b6c0dc82f7009a2ba434483fe812b034c570846315ca276c52c8a1d00222b7401381b9012a10c42dc8adf0e9a01a44448b8b24fa1ba401789ed123a07c46d4896707924e5c191861d150e0dec02580b9018205440988a170c9a119422e909a812b16e40698ae106b20044013832b170e2b5456e84e315be025430e8a8d08c62b944ed8a5927e6439204ac46315ca034c570835915d200440138ad515be1d344408adb06562e1c0dc8cc70fd21fac57180690f9a1eb48e291371bf64fcc511821701a22a9c1bf85e305b60252138c1d711da09c2274c37109d114564328e3f21d90d661ac85150d5a177c2f18dcd11962b9c026887d15b514560268adb00d2139e0138add08c62b944ed8a59143a22244318adf17160d3c3a6864f0b7e17047e38495019241a450b927d123a44cc7c6895b0452089c9204359809a2b6c2f586150c3a2b741ac8a8c814b05c405288be86b3193c66940d381a6139c1ac933115d1139e62b84cf0de62e0a1acc0d3089e009c62b84cf0e860bac10b846315ca187454683591e8a0ccc0ec80d11835113e26784e68373118c1a78ae481a700440694167a35616fc7e3913481a7034c57484f715b2118c5728add0bee1a242dc8adf02ce3f6c571416795d22b742318ae515b21a240b340d389ee06e456c80d30a2a2b72069c8d9089e034a2f3cadf0b73218c03441b995b20cac2318ae515aa0d540088add0a2a2ba45c391870d1206e4458451588c62b94026881115b61cf4281c4ab267513de0088026824b316c6a584150249129e2bf8c308853085c8c34393842e300a19bc68f2b790ae63b085970c021a2490385cb2b761b846f387f3036e24844bc429980222b7211ecf4515d107e60eb837108dd034e5f08c592592487a061c7931c190046008806995ce076ca7740119272540c061864d03f22b540348ae91196094455e834902da2b8c8f08ad71f7214546b48a8d1c4a0a8c44489db14b228743678653154e004456c85f1241a1ba46768b9d1282070cae3892117fa2b843c185e68023232c35692a90022262c21440c380d2))) (q (q (ReplayFast.packedGroup 6 0x342a51bc52d253601c463684271db60e1a4dfc0d9282a449425492e10a5a10344e9488d911248d435381651e1a2d541e6888d140a0f1c5a1488d9e1a0f3444492350d4e05941e3888913aa1a9c5aa8b390c061704786923500da56645698165104229245428b430c0629bc389888d13d11f863538b55140e292454287b502962d0c5028713199e0abc0fd817a8f8b05341e68b628f330c3403844a9a3be12a23b0d271169507e618988ed03f11ca646c957d0e511c6e35688d91cda1c6a3a5c8d91022184a394c8d90c264b243e2471b91b23524964800e8cc3235433046698f1247ca18cca370631198696489fd0c2755f43b045898efa47ca284c363069e0d945288a55149a0c4c20a81f889430d3c52a409394e2024c53a444f809a28b2106c4971ee613020bdc6031f8e16fc4f6913281b32184431804d16aa2d5c06c864d02f605947869125282a4b8420e81530a0e368c33e863b0de605541098b1f26de170485f8483017212ac2408d0a82f7013443194ef01b219b49f6900d052e18fc2998c8f0751052606683a681b3013406c817b029241aa0bdc04d0d4e21d20a4c889009a03640a4886102ca4fb4336814b2a2a403414b863f0a661eb42849108829301344308b55009a05240bd8b3908622b4c44480d916961c2c3268a07149218c4614860310fe3f1c57489ed02964494a0a800f030a1034283867d0c761bcc36c86dd28b61ec458f936f2346040c143823119b2436c0038f5316f207dc0f3417b809a4fb433488ed06221f8442a885d1d9e1bd4a8a874b0c26003a0a4c04d1042222406c817b0c9a18c46148afd077e017c5aa924d041a2a8c59c93ed0fc20c840f8872509064f8c58f86a30c32177c625847b023203c4ac540d9809a05ec3188c29029221845aa80d916720c6c4108863041b2d5c57e8a49137e180ca7640d9809a2b4c0a488610c6230a45248a070c9a1c2c0bd8afd16aa4fb4151866b16ae083455d844f161e1ca41df814b01b22c7c9f184831efa0c82227c3bf0c0e359c4f480c903e622446e384852ac50836026814915fa19ac5ab886116aa4934551866927da19343bb820d02961c9424193e3163e113c30c8723094105260268149154619344308d6916a9052602685890d4e0524330871b27e2052c3ff87990c761eaa38dd3ed11da0c443f08bb4829301344318b5702ca4fb4a8a83cb0292052c7648d19001d16263bb837b009a21844318b570b1205949f6830d041a0c0c76f823902963b24392800f2a2a32e423e81488b132184026803c82f7013446e834710c621845aa858928fa4ee41b28aa31dda052c38d831314ce334c42b85570cf606040bd817508ce17242ba85790c95334e026886116aa51f438d93b906ca2a8c77689fc94cf0c4c9f688ed1dbe47cc7678a7e8e37052c026886116aa0d9455193b928fa23742c48863068e05949f6871b289523763538abb06c62d5238dc71b0906219c326804d11ba45ec9f18b1e91bb156c241804d16ae059433d8313030205ec23385c926de03cc49c86b51f4632e2330c77110e9109e0a98bda878f5054892800f081a3af428341998b221a0436c413996aa2d443af8b39171a1c4409c865d150a2924686413996a22d543af8711092a2d545a8875f0e22120c5c6816511120c6c2188b39150a281c524820103f6080c55d8b0319da24645ce858b0b2e16444bd8911161e012424690690df2170432786d10dae0f1c58f84bf02722d2c3c184cf0a26012c5518365022d04e64a681130e5e2484494822d02724d3c06e8198878f172c2e780df0982044c7e5416596aa2d4459c8b57075e05921bbc3c70cc2224a0b2c37702ca2d4418d8b3916aa27545a18cd311ba2d5c3df87bd16722d544ea8a07150a334c55184270c0610c42e080b91e2a1b745338b1f03623d4c30e8f93031637ec5694cd38c06334a46ec67d16ae1ed4551951511ba48d4636800f0a66448ca0891df1bb131b62059459170314b44e948dd8cfa10344c585071e81109e30189ec86ef05945a8831b16ae1efc3de89d516722d5458785970c1a3614371818d08622a1450385c102c624244a280c7038105965a18b5706362d545a88b39150a281c524837713aa180c5c08b0f0ed6165c6c28ccf106a0aac21388dd0dc60b4c0c6816527ad2e065ab887d11262cb478683ab02963a1c7c88aa30292003c39c85331702192c8ef80cc829305240e58153081a1c8675e81ae86ef27542418b551672180c2df431b86360ddc39048738c062ce21bbc37706362d445ab87b716861ed45878afd16aa2ce491a872918da1c9424180608e531dd443a437786362d5c57e8b5106ee2d0c39487b50f7a2d545ab887318db07c45f7487396aa2ce43068b57246a0d7c5428a07149227540308bef1f723f1c24184850e4a07f42c48aba8e530c6c390cb5715fa21fc57483bf18d90dde5aa831b16a2138c5ab870b010a1edc3b5871085a31a14168431b86ee2d5459c93f128fa2ba457e83ad16aa46c4551832301823e9c57e8ae916aa3efc7dd8cf70c0609341d68b51150a281c524875f096607ec37c85bf0c9a19647cf887319da253c5ca87110f6a1c846798b4b0e520dd418d4cf3a78627d439584b91f911ca61268afd0e4e38cc18dcad3063625241174721a0e64f821bbc88911ee2d5459c837710c6180c2df8b3916aa) (ReplayFast.packedGroup 6 0x102441749d5894227545028a7893ab08445288097013207e449cd20114990d6e08a8a6d0422294446c8a0117c22f7c6d58a5904b721fc54041158c06128404b8099013a096c0688115149a03cc532922b06b630a212dc60304b62a041088a5106de01dc03a807300ae014c02a8c21149e1d3449c8c1d150924e64468a79013202744ea8a4d147e24e437049d58942025c04c86112401096e1088a5106de128404b809913aa29e412d8a4d0c2221fc52c8f8f0229096e49c825a93ab026c04e8093218525be7af875b8cfe1a2461446fb812e0274249876509e513d63058a4c89431d6c4ea8a790df62a044b788cd150a13d42508a058126223227ac4f520d91bee4ea8a7909ea29b41a78a550126180c37d888d185125be4b784f514da08445288365069e293452a8a3f1ebe17ac2fb860d14ca2984079926d08a62daa4b7c4a112de13d45368099013a28fc5028f5114c9223644690a4940b13d45368a3f13aa29e404c8a051f12187413b8a60940b084452884f5140a2a141088a5101e61c34379888114d1281620a8dab117a04cc2c38c0514fe4c5a4eac4f514da0d94526834f14aa27545408a05147f01dc03a807300ae014c04e80550cfa36ac542868914ca03cc7c488630bd2187412484ab1be229824eac9d5146f21ec5424a059ebe24e61088a510c1a24e43c98a609273084452885f70c1a299449c8a6093ab229c4dfc87d18511bee328903689eb13d4250452f8b5623b4297841917c2003c382855f0df513d627a896f86ca2932284c1cf13f913d627a821114a20d7c52e81d70a1229e404990a50fd2223454288d9082a40542dc488d8fd208445288097013a1fac53a823b0e8e317c255878309e22982049c21114a21d7c3a980928a130d7c52e821114a223b41388509081221e6542882f910629623bcc21114a21d243bb91ec8eeb0944542477394c21d943bc44f589ea1d6e1af8a5c8db717c453244f589ea181c53044f5894217c4532821114a2182c526804b21310d6e34486e084bf1fac419421186b629f41b18210842b21fc52c4211842243141ad882f14f90846039807500aa01dc02980570422293c1ad8a7d0eb613d4540821514ba0da44318775049108561ad8a7d06c613d45408a8518520854536864f06b629f4301807300ea015403b805300ae0844527875b0136025c04c809d04be1b6c111867d1b56295210ac4f51502085453c8a85119201cc03a805500ee014c02b8211149e0d6c53e875b049a34244318f471e3113d610a8a79150a01cc03a805500ee014c02b8211149e0d6c53e875b0136025c1b1887f09ea097c52c8a55042e107c1a283c714ba235c69d8bde842b2a14039807500aa01dc02980570422293c1ad8a7d0eb6026c04e87731502085443f82170446296452a841f106620d41a287e90f6a1eb43d5916b053a15fc5cd482f80e601d402a807700a6015c1088a4f0eb63f441008fcc8ee72a14039807500aa01dc02980570422293c1ad8a7d0eb6026c04e877314ba233441984f50fd23bd452a477391120d6c53e836900e601d402a807700a6015c1088a4f0eb6026c04c809d1fa208046af84f5177211041d687c9080e25bc4d347718c9e1b8a1adc35b0ec7217c540435b86b6430453c435b80e601d402a807700a6015c1088a4f049a0d6c52e886104921d443b18a612af629341b08f188ec701cc03a805500ee014c02b821121ae293a27ac07300ea015403b805300ae0844527809b012e0d2c664435b86b60f1e1df8bb88727193445243838c06096e32d903684af036c08a421187262a0404d807700ea01cc02b8053013a01541088a7904ae43241244257842229e43b8886114fa1db410a82170ee61cfa10ac09b012e0d8c85e421184220e4c3b8824d0ffe096c12b821514e21f2c392910518460e0c3d58b6f03da153c27a91eb10ae2a1c1e383110541095e12d82110ee2093403b807500e6015c029805504ae1ffc3e5872518462dbc27a8cad150d096e02a805700e601d403b8053111a095e1248215842a085c100809b012e095c12d835b06c60d843b48a5d14fa2934abd8a60842b1dc46014211849a01dc03a807300ae014c02a8a3f10f20924108821503d20b143b18b8314f11d8e1c98a810ee2026c04e87b70ec61cfc3f4882e90f3093451f887914f222363e58b8290f307c443c886114f921e61b1876d1fa10e4e7e683930f8b217c53e439386c60e4c53c87630eeb1c2c85043938ee2093442f8a7d0ece0a2c4718a5d06d21dc404d80970726097a145c7ff0f9a1eb43d5885510a60a2c16d85750a9a0c540078c1300e222940ba8bdb03711dc603b807500e6015c02980550e921dc412487752a9629f23bcc49321a91dd63a487790efe217c53c8a6115021edc2498fac8ee71fa485247718eea1dc453c877314fa1d2404d809706c6097c10b89f921491dd63ba8a610ee61d242558a7d0c0e1d1604b809d09e1141e502875f16a112a63a286dc870f222478692350a0e1f1443c8a3723be12a41c393ec90f31a9c4449235029621923e2d2350cda1f121c3c3cb070d1f8635488788cf714d460f941127d9141e44492351e1a1a9c5aa8b3902ca275430187e1111a16fc24185c101721a9c0b28b55246a26fc5a18a05146e477c0ae84a9169619ec5e587e913fa1cac20681530a0e06ac533c4ab148e)) (q (ReplayFast.packedGroup 6 0x1f845328da125a6018c20681c71ef21c8210ac8ed03aa216c320871a8137015402b807300ea01dc02981150492026c04e889d106a1fa43da87b71502085453a825f150a22ac250809314aa323412b425f84ae08445288239042e024c52a84a11b0e095c45e88c511964c7c4068a6c842b015402b807300ea01dc0298115049222743f4825701261c9c1b9411584ae024c03b807500e6015c0298055042a29e408a825f149e1d4c85287e906e709943d6425f84ae085c0498a55094208445288239046a097c530833301a20dcc2f5860d0bf629b453290ad0bc50dce10a8a7904be29843b5821114a242943f487771cd61d1212fc4a1012e026428a809314aa08445288257042e128453d8a650fc229b419980d10c4e29741e38772822b085453c8257042e024c52a84a10422294404d809d0f6a097c53a823906e61dac530838310620ccc3f480d11a0229943f0811514da29343138a5d105e0f1c5428a8117c2469a1c1c21514f20dcc3b58a6104be29d43058a4d14f61b6a1b9c7b5042a29e404d809d1069097e3da821514f2026c04e87531069085610a821114a21e2412b82170126295425080970132097c52e831311da319c1b983fd14b24a6cac1851486e730a4431887d1501097e12b8217012629542508e11105e0dca10aca6d042a1dc452e421594da08544718383150108563e58a6d0422294418988631502097c3f08a650f12095c76791f319c6217488e8a7f042a4c7c51b4215996232bc94d821484bf1f84532821114a21e2412b82170126295425087df1d3e338c42e85a90aaa2984392860d04123d7c125867d0e763a5212bc25f04ae29841088a51012e027430386fb14e21ddc97884ab09e21dac446471b8b4a003a12fc25714c2181c12f4373950a1d6c52c425f80e601d402a807700a6015c527887914da024c52a825f14f20dcc542875b14b21d0c1f283e70e3629723a1c09314aa21e45368373150a1d0c53286ad04ae29843ac809d012e128427884ab1bee0cc21b9c87b06e63f3454047799d5e22c238dc4a1012e21e4536821114a20264138893884bf095c530875909421d0c532887914da026c04c90a504be1fa454286ad0e3623146ed8a5c8e87095c53085fb0b8e0844528809700ee01d4039805700a6027402a877904921d948f684f109561d0c3be8a7913f222723bcc25714c217ec2e38097013a1de44d0896f09e126861088a51095612d49788a7492df1d643b58a75111b300c53c487984ae2984306837314e2027404c86e30cb61dce4318a8086e71dcc12bc21114a2095c53a837314da1f845fd8a64901b29943f0c5f712dd0dce1b98a79101a1fa444e8a71111a0844528825714ea1e0c4088a8517f61d0c53284ab0126295425087e110f2297244ec75f21491f864318a81217e1a4c43f8a690fc22962446c80d0422294412b8a750f0620540ec480d8422294412b8a750f061cfa1b9c21114a2095c53a878318050d6e0e6870881eb1e4c2d68e0d17c20dcc4868313101a003c0e780f5237e1c1212bc25714ba0d6c5368771905e30a404c809d0c061dc2417c093105e295243cc3f313410d6e52e809314aa0d6c542882f87e613d21adca5d06b61c64540877591c205b43adc8d51076383c4068a128e33024c52a84a1013602642208f3907ca0fcc52c8a8511aa383c38c435b94ba128453c835b0eb60f1c540475b8ea6024c52a809b013a13d41f383f314b22a1446588330fd227821adca790ea629740498a550136027427a83e507e62a1441987e90eb6231212bc09b0132027412b8a5906b629e43a988330fd21fac5428c29081e22f446288cd11b2194633e8a8114da194436f4515949a182c900435b8422294412d8a4d0c16293425080970132480212dc31306b5095e12d809b00ee01d4039805700a6027402a825710c609243a6851514f220cc3f487eb150a22ec309875b8cfa4c6228ac2570422294404c809d11d229b430186e30c9a193c97d8a6884af238c4668a7904ae2a1227ac4a113410d6e1bd8a8284af026c04e825684bf026c04e875904bd095e3f587531065077e0318070822b024c52a84a1012e026412b40938942026c04c809314ba077c22083e5022a0844528809701320cf41a2837513a9045608a835b14f10456039807500aa01dc02980570422294411d8a4f042e024c52e84a103be0f1c540811510ce218c12493530fd21dcc24fc7930b5a14521adc07300ea015403b805300ae0844528823b149e024c52e84a103be0f1c54081150ea622343ba41df8db613d408a809314ba12841088a5101e6331c84186ab001e3fcc1f289a0822b024c1088a5114da04542f586110c1a17dc5268a6114ca0dd40ef411581262974250821114a2026c04b80991ebe1d6c532844107ca49b449c4093905e29941ad809312de29b2049c35b0942025c04c893906b620bc53281150422294424f8a6110f229d45b38777095622743a281f9012629e243cc759096a1d1224fc1d706de188c3c6862700963b0c18180ef093e01c40be817f0f2a003c2d08f3b1b9520be1088a5106de21e4540920f105e084452884a1012e026419f926d13ab034479f482f90f22a04907882e90f3218c08ac11506b70d6c36d882f8422294493684f486b7102420a8878822b015402b807300ea01dc029824906b62a1408a8a6d13aa) (q (ReplayFast.packedGroup 6 0x1dc1b18a40833701dc520836300e629240e390a682af01dc52080310066182c863407380e628540ab8a2900ee290402f8a3906c60a6c139407380e628c40268a2d0c9e01dc52081571452017c51c8d6914221a7c50c834f04e501ce0ab8a2900ee290402f8a39006200dc3569079144a181c03987490eee400451a407382ae28a402f8a390d5a41e45128077148201cc5088365033501ce30c8073103a464a0cdc0771482181c0f641778f06133c30e865282af01dc0ab41238eca400203bc033006e01dc5148177146217b4091417780ee28a40ed8a49006600dc2ea8693145a07fc4418a1c824717346498177089e292203bc05f147201dc50a805f147231c45128861146a1da40918a1106c2429a091c05f1472048c01a803306f2187c50c819b142a0d2c199419b8f023c2a02fc1d90336017c514954d042228d43a78751144a2854a6e8e790c3639046d28272842b22f445d91111079084643081d99482066c02f8a2903b2292411c8215148228841af8a4100be28a40ec8a490336084461a8a18842300d410842159002085211cca3d0ea6553210acd4902e222f2108c0330665081e508860b06ca07b60188033218d066e0f68a49009a28b40918a41006a00dc70c8a3510c6066a0f6c12314820766aa6874d146a071e43181d88247071c0918a4883b321ec52241c7809a231c516819b90fa2912094cba7053e0f7a02fc05f145a00cc01b8129148217540bbc6930cfe1a9c0ed8a3080bf017c0abca41025300cc01b8fd880bf1c9c02f412390f6217c52241158ef6129207fc5f1158503de43b842b05da03fa05bc0b71a1503d677e8b7281ab17c43038afe81a721f43958b248037108c1d0829707460514038809d1d7a22fc00d88970846394c080814517121eac45f88cb118e20043f4819b0346398c026808d011e218c5af8e7701a6158424085b5095613ec27e81290e5635f2069cb5f0a7211cc026848308f6126479e8bcd0bce170c2df945f01a64c2c59840d3801a00845ea9271005a1c5415881e3172d006e21183a3074202747298101028a2e243d58ebd117e232c4638801052e01c40d1804d011a023c5a68b29166a225c069847b09323cf4585801b1635034e59a8561090216d465884ab16362d6c632409d853e0a5c08081450a5601c204bc08d011e30bc425405191c61f3402880d5013a229404b87ab0f6227f40698ba901ea109c6c68157040e32c2069c7cd10be014407b8b46812f014442f8b470f9a139c91288e30f9a014406a809d114a2ea4338936d194203d431d8311001e32bc2138cb102ad014647187cd012e1ffc3d58051114a15440698ec9175219ac2d790d081a71f343ff87ab11c60144452855110be025c0698ab70f5a0bcc8f5874711fa07b41718a9f048a3bb4a1985310aea547486892b30d39014604b87ff0f9a1eac069805110be2adc3d682f311c60f3c60983d507ae1a7429585270a9a21643a3830b08b2117447e84d90542003c54f8cdf01e2049a06ac85f11c61f3406a88a5022a21d43378ba90cd6347208ac85f168e1f3407bc4e7244903d6471885f10ea406c5d440d590be0f3c5728b4701aa4f1a04bc7ff012d027642f8c13079e2b9404e88851f2d03563e684e6813b19bc97d40998f2647ca04bc8e30ef61f348f9828a8127384c2bb885a80ef015c61c4075981e2a4202bc23f0f0201340ed881117e61cf439f84ab046a01d404980770702025c04c8861013a015c51193870f59027602681db1dfa3dc458e809b9bea172a04cc0770f0220441c08097012608fc5f9873f046a01d40ed804d10c22f8c435809901362c3458e8b37165614f46eb409b9ee2013404d887d1621026e026883f10221cf425585cb0cfa398c211800f024609d43d9839f0b8202e47038d0a8133012c0ec80572722288c71b4097919e2f8a03bc1db0f0220444cf873d095608fc03a8093009a035403b8b1d166e37d45178ad081271cf45eb853e80ef21f487e8b11152a17e44794075902220f462d886b0c0901ce41e932e80af012c0bb40498cc63d2a00fc00d003e3e1c0244055801a007c0188b9e80a7193c705400d80a6431400687c480a7003453e89bf0ec500360068a6d00aa015c039807500ee014c08a824901261d3453a876514c2128404b80990fc2299426786031ebe19f42ef85e90c3a2752006c05500ae01cc03a807700a6045412480930ebe29e43b28a61042229440068a810136297447680f5146d026e0068a8100aa015c039807500ee014c08a824901261d7c38c8a78801b015402b807300ea01dc02981150492024c3b28a610ebe29e42d6874911c2003402a805700e601d403b8053022a0924049875f14f21d343ff8a748127026c53c84a100aa015c039807500ee014c08a824904ae085c0498a55013a293c9a987e901ee29740e38a5907fa0cbc54283e52639071e2508257042e024c52a8d8700aa015c039807500ee014c08a824904ae085c04e8a4f26a61fa40498f371a8e092a07bc4a104ae085c04e809304ca29547088bb909ea3a0c52c409d813629e42508257042e024c52a8099013a1ffc07b8a5d1c2220bc27a8a59150a30a41f2875b04be194446240f784ae085c0498a55094203dc52c83fd065e2a141f288d7184903de1088a510efa0c4c07b8c230ffe095c11a8239019e4a6c038821514da) (ReplayFast.packedGroup 6 0x110a02fc61903ae017a48ec36d1f65246e54d8757160d246640c883c921719fc12e490986f63b4a481c3132b0523fe3a6924b13461c4a2fec5fd0f5d23f614f8e5304f23312479c0a90661239e0378b7691a71eb474c8858919f0734077812e825706c409548c79c1e362c41e897491874bbc2a94125883e22dc09248b99f0a20f244ec4d7263617a244dc8bf1d3618820afc0ab02be04f2448d0270b760ca23bfc101074508ce119929483b7076c0e1405780ae30c22fec533001d076e14589448147166402e899080af17f402b81db0efe204405184cd809a204439f873d099a13242a981ef85c607ba430c41f1e6d1dfe0ed877f0bf9076e58681db166e1804026883f10c23222446c6d508851e263c48b3290f305cc07e4877978621f405e417b818203240bd409386261df4049873c90db1064099486b9be2208c66e486795ee0d5456643b7952a2b6c1b283b68e330b540c98718847b3d5c11e44d189a238f242dc37b113520c61398962857b0a0415e8282905f0dd476143b993c248d21bec71b220d02f67a78bad077220bc05e8b2706fa2ab44308b231932204461d8b24905f0ee40ed8889107e2bbc05e8b2710c256ac59140bd86fa2ab44178aef10c22c8c100885f16560ee44678801117a02f4231841f11722b12417c85f16560ee45bd8bac8a471fc4185437d90be0df4417883e86fb20c4590886116460df454a85231cf2382c580452390b62c9c46783b98d4e148c1dc485b8a462cac4308b230f6e21ec35388d31b3920c642f882f83b6216a1dcc87b16550df6081885f165620bc41883ab0772118c1be81db10d90df61be885b11a6103c724846a90b731e4595483190be2cac417837d19960d34562885f246a01a40ed88d3193244ec61a8e9b180920be0818dec8a47219c7cb4319863236c2253c8bd094e1eaa18cc3191a95121655683e5246a01a4595840f0846108420f8aef001e20bc45b847910c22ca223ccaad246a01a45958aef1042003c417886711f21b3c5628355246a205c2b18b2b155a0cc419780d1042e4c945928753106232745808607112230341978b250452406419889eb01a6216c12f82570e36261406e8523066a121423c485b9a2e20948d44831958a0d54197822b066248cc4f58b110c36038c25d863b217d20be40b8ac513d628ec45d89e1162219f42c190fd1b8a21845928b2906aa17dc19782f90b952036048808d0d89202e179895104591fe66098c728fc306b471a47df97c223123e2c41f139e31723c4c7f916311e0603f896306010ce619c8d0a8ee73aa436d421d961a2cdc3068631163a37d4a10933b100e12ac10e41bb884a06ea3b8c2db215d1dbe2bb85e88283054c88483a302820f8a3b4cb5516864d4c5a547638fde56da161d1a710164aa215bc0cd0c91052615b8b93058630bc0a4853328451d4659a8b1b291219fc0268b2886973d1c55b834b159d1d3e72e84270e551d16592874399b22c020bdc33504ad00c616d8256801b00c4006817a8e7700347a94609801a18221c8c00d07210e6e018800d07351c860068b0289ef003401884f68533003414c4167801a00c40b3471b806200344fa42b9801a00c415c47198062003464540bb8062003405d46fb801a25e237cc031001a5462372c00d006226ca0fec00d006207f2017c00d005d1b6e00680311a1d1a4e0068cba800700c400680028ca700c40069132894700c400684a28087003402142f9801a0be2328c031001a3382320c031180118ee018800d24ad0d46006803106a10546006803102a10bde018800d05ed047e018800d023d187e0188f648c3700349af4605801a1b92287c00d0a1d14ee006853a800f00c400345f9801a3a2a2f3c00d006254f22eac00d1f19173600692dc8b5f00c400690708a9b00c400690388a7f003401890688a2b00c40068ec089fb0034a5e44fb801a00c450b44f5801a4392273c031001a47da26cc00d2a6d12960068031125512860068031200d11ee006926a88b300c40068a6e80cf00c4006806688a300c400686f8889f0034018953e887f00c44d6442b801a255a213c00d14b50ff60068f9e87bf00c40068fc8878f00340188fca873f00c45294383806200347fd43818062416a1bcc031001a40a21b9c03111fd0d860188902866b00c45ca430b806200345ba42f38062003449242db801a00c449042b380620034485428b8062003448d407f8062003403f4275801a2422139c00d12390176006805c84df003448c425f801a2e7212bc00d19d908fe018800d1cb108e60068ba2843f00345bc421193fa3ca2103caf105662bb20ffc5870d9907b640089c283b31ecc2bf8552827304e45a141c7838e515c0f741c78f6615fc3648553011a0064122419b8f06114207ac91704dd01a607a8068806b235c6c5803482af087c1158ab282470b6c19a40b18be22c6203bc87b183101ce3278a6a80bf23643568702806f1aac357800e806b230c00740338ed63412018c0771482081c0ab8a1500e6292403b8a4100be28e401a803303b200c434f8a2114320fcc21f403180be28e40ab8a1503b205dc5128031146a0dec058819a806301dc5208607006200dc091419b943209cc03b834f1481055e0cd8a11038e055a0cdc19b00ee29043b78a250eda28f402f8a39006600dc62788e683b301dc5ea8a40838f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xee62298447089a0b7c22a83e5104e234459583b91df5234646886131659234677c830d1c4a1c14043867d001e03b42c18b250e8e09ac39e4827888e11542fa8b2b0f93380486747438bea2caa251c27512890b4e2cb87b71d2e348c16982fe886f02f45948365152a0d3c562835f15de0d1c21b91851df5122e01b9082886f02f45948b1106ca2a541a78ac506c62ab41af8aef068e222477e9235081228046308eed01a2003c8b792c487d3038421343e787e20c2a1dbc0bd16521d7c3db83550e261c4429f8d66872f2f8447c42a798fe0cba127c0bd0c062ca20f2c37910661cac2b2830a830f5714396872b03c6109c1b9920d179102ae1958aad136e0dd49368e3316222c943f5872d2a9202aa0b6c2e705d622bc1d08879068904fe2c3823b102a2e6c1a240ab83c6202a054c38d086202ac68a8b2d07ce2b1443f8b2b07d20fac1f280bd165233dc1af83ad064602a441089eb04a22c840b6813f0886341c17e8aad10c62c8c0fd81870cfa09dc12781e51601061e73181871649093e83288d083cb2c8405e8b2916ba18443ab8a94830f2ab456280bd165227ac46286bb258a1fa4007872d042e202c1168a0f137225341db86fa82db02f4594816190c6022209fc0ab086e02f4594835f075a0c8c0b1887f16560e342188d15165a0f9c562825116420fa41f583e519ee02a409f8b0102da218c0b0416d90fe2cac1c684310156345459683e7158a094459081bf152a06c405e8b2906be0eb419180b906ea20bc3ab8e730bd62c4406881e50b9d04fe05e8b2913d6348c2cb82b110661fa4462867d1b0a152412b827305b626942b88df10f9102ae05e8b2919ee21fc595835f075a0c8c0548db9087a10ec17a8fa102c60eb405e8b2913d607ec3af816d054e0e5c0c380ab027e24ec49e893706c209d437d848b0e2105b605e8b290ebe27ac4ad895504e61bec7e040a9871a08f4593838d015219f42518b210d5a05b458840a9964e0eb41c680bd16520d7c4138979158a0f9c0b682a919ee0c8c7088d131b7210ec4a4824f015204143a1497992de258643f8b2a904f21fc5958cfd12de2b121bcc833105a0ac42a1825e83cb171c33e8adb075a02f4594835f16422d747a08fbd0d0e05b459381e507ca0f9c1f48ac506f223143f48827088606fc36986d5152a4664883875301122ab45f28b24904f2b6c1f480bd16520d7c1d68b2102da2c9c7de85c716ba0bec21b8bc5164e27ac1c0878187fa1b8a0f2c0bd16520d7c1d6832319ee13b46dc843b05ea01fc4ad81e501562dc20f2c28b127a02f459489eb027e0f7c0f2839682db2b6c43f8b2b075a02f4594835f1042209c33e823d12de374c0b68ac5164a2c841f382a90ad24fcc3438db90f0210ea0b6cadb10fe2cac470843102d9209e56d887f165610c4251888316422cb4470816c89472b6c4b084a310fe2cac4418827165925862e3896092eb05dc5924961817a2ca456d83ad06be208443f8cf706462cac4418fbf165a209c56283e71c22344c6dc843b1fc2093c4a480a90e87039c18089611265128e05e8b290d9e0eb456283e706aa10c44f58b1116ba3ef467b83231c2210ec0f8901d042e078c127894905e22ab4251899d0e85209e4648bc103760f9405e8b2911922b6c1af83ad08760bc43e6882692df48b45d881ba92db02f459487670e9a2ab43128b248beb17d477e4957911248d2254c66327c6151c39b4067a0f22c02027c4350951012605e8b290f6e1d7c588887f15b617c44ab80491112013c1e18e310b8216fc38987e9246a1234033916b0cfa4072027c0bd16521edc3af8b11077e02f459485f111261c4c1af804e894302f4594875f0be2255c3db80490c5612cc1aa875f124a12824abc665233e479249ccb4b009a2c92495cb23009a2d0a492c0e30662221e0cb8d448a431484443491d853a003a489c07f265123461c086e0911f218c56846218c423292413d1571761201e46387cd1002129c45d47df9ba6201c61287170b0606ea32acaad009a2aea2b4c22b07de0cba242c65513d6198c12f42a987e2082c21e41db904a062c38d404f955a19943318889107e21fc56d80bd1652222c91a85690bea26dc46d888f11b2013c48e81db0ea60aa404441db9112198c332888b246a21fc56d883f0bea236c05e8b290ad226dc44788d9009e24742de91b1155a1c4459181db05534d5462884850fbd076e33286630cb627ac3b189130fda209c1548d070316076a413c9eb0cc6199448987ed164607c4556825f04de243c4be830b12960114102800513b21cbc0c582f1104e13cc58084bf0f1a012c906828506ea23420c5c43b0316110a489cd6f0e5a09bc0f18912923b02f459489eb0fd2204440c881726aa003c3a9872b030a20ac41685650a99223e444883f0bea236c91a888b0c9a0ee43f488111032205c9aa8be1001e1d4c0e68c85105517d6444923511aa20041dc4573817a2ca430580c706ca17042b4c88f06450f0e952836905fa0f0c3b68569111634e21e1c3c3292515a63b683690ad20bf45fc857303160efc22145698f7a15a22b9c2d907ca0da417e876d0cb619542b9807f05160acc16d896d128a264443f82570f7e0f046af887b0886166436d84070386088c48e4573911220fc2b987ed0fe215c49aa85f5217e398c3568b1087b7097c1ed49218386) (ReplayFast.packedGroup 6 0x2c1708b2703fe2cb45f08ac506b22c0458880bd165217ec1aa876b20c60b2c4f590bf1a8a1d1425584b101c6038462882f30e8e2ab41b0821705fa07cc12c435983fe2b141ac8b2b017a2ca459380ad15de2cb4005887f15b60b84588867d0be2452c85f8d45152a12ac068862313c21bac3778391155a0f0c2e080b907090e4631180ad15de12840258b230f1a145a1acc1ff165a0ba6061800b186507fe593867d015a2bbc0ff8b250fd648fc562832b017a2ca40ff8b2505c22c4433e8b270fd61d543a980ad15de1b3c2f8872b0b9e12f439694f313a20acc188899105d2000480e880b0b82170c88385450b310ba625e832b13d6181421381e31aed0b9605e8b29217e351425580d10e7a1d1c9248217205a2b120ffc0ad15de07fc43d8b2b164e1c9c05e8b29015a2bbc1708b11001619f436785f1217e351425582e5158a2db4256923f179e038c8d691a105e60a2c8c38951128a085c1a881c30e822ab411784410eee078c4128b8d16450b963a38863042e08ec5918aad04022262170c0c3001600dc3568b2d1106045209fc29d185e21e41d441159a8e2b6a061c00b0cfa0f940d6813f01220ba417280c3022a2cb436680ed11862c9208ac13f084202b457780a915b5030e09f83e5017a2ca417088b7084a2b141ac8b010b5a030c08a8aad27e62c921acc0bd1652002c09f82e1116e1ab458895311646108456d8425158a02b4577835505be0b2c1f2867d13d6138c3b285fb1a26038c070835907222ab43be8744872302b45778a4b15b50d6683188550f6a0a9c1b091f105e50b8609f8b2d272a48ca09fc1ad07ca002c0568be11eb610b42bf8583027e2c9c8a2923482db02f459487670e9a2ab438b8b24827f002c33e8821017a2ca459680ed246a2c943a3823b0f562ab43da87d322ee2c8a005c58705c2002c6cd8b2c80171fa40058aad246604fc5938fa1017a2ca43b68889015a2bbc1b488a713d63d5c25991071a7248a41008543018e03245f38391064104fe5569233015a2bbc05e8b290fd219f44f5813f10c62c8c3ff880513fa22c45928037030a48a41fa90350e562c440608426827f2ab405e8b290ece3e82005cf45015a1fa433e800b16da22c2005d233017a2ca42c387e910c605b409f8b2300162c949a981ab18a50c4605682b595de07fe05e835f165102b615a80ad06222cb40fc81ff11ca48ca170c2ed122907fe18882b5015a0b840ff81a7047a309c91a42e186b20c4405682b5006e0b84236823d079e48d21acc311056a02b42c381cf001e0b9c11e91b724690c460568d9b056902b60568729165902b6056923283ab0dc46684161aaa23162056c8e5015a0ad46f583cf114a389475b94110b0209a2056c87b1656209c3da887b165623940568b27017a2ca415a87e9120e1c142c58161105502b615a80ad0e8620dc41c88ed0fc63124609867503aa11b438281f985da06b42c3800e815b1d0c0568b01121a2ab42d688ed03f2229464083ab20ba2a520fcc0ad1602243455685ad11da193471283d5062221743a4877b164a02f459482b50fd235a45df8a9506b22b12056c0bd1652167c5918765015a339c55640ad8b3e17d459581f9164623b405688a50756111413889b7064511162cf85f5165623b459180ad114a0f3c3fc8313056a0bb430985090bc2111429781ad085d02b605e8b290c9a02b454a84931be5142628482b48c270ad440185c883f323b405e8b29069e0d8c1b28ac5155a2a540fc81d7015a172466685e191da3aec3fc459f856a218c400923488170e84729840b0f550ee60ef87aa871323b44608e910b710ad615a8b270e863e841dc82b5164e0e2447685e10c26167c376884908d9184e2f082b5164e23b43e445e1856a2c9c47680bd16520eac60985ab0fc6216418990d915590e264768389182619cc2d587e30e0a117442c438991da0e242cf8c4910923a4a2cfc5ab11da3dfc3fc884f29d50e264768e01114a1e3c62442b587122cac4728613165a37ac05e8b2907122cac47282b510420ee41e78d4719f60e8c71288a511a22e2433e803703aa3afc588846d1a8a3be41b7837b17090e2644483892469102e1d181df853a0a5c04e800f0a4e14c40ef42b5856a2cac4ab82b516560e2646c887f13c22b6a15ac8e50c2602f459483b9165a0e2454a82b51e622394205846d03aa1bd403887db11490ad6410858b11ca167c43182b48b3f422460943899042162c2f0838907720dec2cf4389817a23941dc8deb079e218c15a83888bc323942c58821077227045968deb079e218c20582b508da075475b80708b3f4224229c8e51826178423481d50f310ee605e8b2907720d3c5628415081208f2056c8e50cea389433983d501590ee622392350772114c2cf8b270f9a4e3a2cfc453088e2cb41f288210b3e3d5c008840904d22b1467d8e2511a20cbc33e821701da534459248d191ca2294382882783aa2e222cfc3cf0479114e22383b908a609a411e440b8ce615644524269881609a2229c8e5017a2ca42d285a10aea15dc2cf8b011826218c5918a430f56124c03887b524e20754592926508e1111e46c86128773115430983b910c648d21dcc3b90b16111c16f8455056a16944278849001e3dfc206844d9df62caa15acb2305e202f45948b27011220d43da87b7165622943d682b51c49)) (q (ReplayFast.packedGroup 6 0x2ca40338105164e1db417e825904023e82082c8c9184902b600581250091019e02488b900160d1c0338aad04760ad420a88cd068606ac3104067801602f4594836906da2bbc6de8a94809305b456d80491b5602a4577404982da1132005c0670092002c1888a950c3202b44628d631afd02b60ff8ac5015a2bbc05e8b29020a002c02480a915b6019c1618b2b076e2c8c1df83e50842108c9918478862302f459480ad15de02a456d80670092002c92682c3165507fe03380490016094459590830ae62a52033c1ff00ce2c920ffc1ff0092002c83c4067809207fc30a8b2d00ce041400587eb1ba907fe596887b015a2bbc05e8b2903fe0ba61af8fb883ff2cac4f580bd16521b3c082806716023e840c3c4b30c0e124c02385c31b8e03041cd84fc80cf0124082800b017a2ca43a9876b00ce2c920b1c71319ba268c05140ab99f63892024c0ab16563e840c38163158a02b457780bd16520d7c0248105162217c48d080a901561b3c4f584b304ae13f49f191ab1aaa113c24980b9136e0c8458086091252188c55691ad06ea20bc025812d036203442208d450d3215320c3c0bd1652041458885f11042061c59180890dd1061e0558f9a82c702f459480ad15de0414588835f0be2058c0248c4701c246840558b2b1042218c59180890f7213ea0b1c0bd165202b4577810516220d7c0248db9188e0384762920d0be246840558b2b1042002c36789eb04be25040e184412b8e15348d6900b165a232c43180890e9e36c459240ab809202f45948b110be202b457781050d9e27ac21b91a1203202ac5628c47095215cc63784a3137902ae4ab8105009210dc0568aef017a2ca458885f12032468400586cf13d621fc56d916b1afe0614254857307b631ba024c105015a2bbc0558b2b02c62c8c02483b71589058e0ff8105104202f405680ab11e22ca41f2800b030e1d4c0b141878e1602f45948b11015a2bbc08281ff05c2208405588f1165617c400586cf10fe061c56d807d07de0bd416c82d5158a20cc416916b2346222c40893e3164a571439884e5092e39f42cc42e18326221a0c3c1ff020a208405e80ad015623c45958b2915de2c441f285f1001627ac17091ab1cc6231459287e909522fbc7e380c92b8a07f40c342e181562cac08281ff104202f405688f110fe229c5948aef16220c442f886cf13d6222c331862b06160b6c31d8913127e3b9c332854d090a0f0449040ab90c602b457781ff11962cb41fb83f507e6222405e8b29020a2c4418885f10d9e27ac59180ab09661ee41c8825f09fa24bc1858d551f8e355a055c0ad03fe232c5968aef07ee0fd45b680bd1652041418883e510422c8c04480aa83ff0c441f2800b070a0b841b081ff165602f459480ad15de041458883e50be2208436789eb16da0fd41fb8d1510c64a5c59180890a7202ac1c882e505d205448d54391a8be03243878324815702f459480ad15de041458885f113d602aa170c1ff165602f459480ad15de041458883e50be2208400589eb0722229445f87b5165a2db41fa83f710c62c8c04480ab8c560b6c389820101560b821c8c1ff16560f94005839086c307fc59583e500160d841c8ce25117e0f940568b2d1d6e34521b0cb11017a2ca40568aef020a0d849f18433075607fc59583e50be2208400586cf114a1ed445f8b2d07ea0fdc4318b230112124c24a862b0ee220d21b0c3e500160d841c2c8bf16590d861d581ff1656193445287b5015a2bbc21980bd16522c4408285f1233e208436789eb07ea0fdc4318b23011218ac41a82db23460ba414c41ff91120f9400588bf246904160ff80ad017a2c9c0828ac500162bbc3678b2913d62cac188886316463ee44b682f31622420c54a89b70c1635a482886e909f90bce7dc85f10dd20b9417491ab089e054438983bb0ba90ba62de905109f90b962df8715040613f2170c5f1235641442e185451f72095a09ac0fb0bd1041605e8b29015a2bbc1aa8b270d9e27ac0548adb03fe2cac470886316461d6c59683f3026a2c0430387cd092636e408283930b7d04d60568aef01522b6c3ad8b2d07e6218c59188e1017a2ca41aa832b001627ac2d68135188e36e40688c4d16222e1431186ff0c9a389444f81670a824a4c55641358b5a238400580bd165217ac2f8860b1b861bfc5888a9503a60734451908d0bc604d407e83d883ff17d459341639cc62c92082cc4707564a5c21e8323055214e4082816307b505b6408916a801707fc2fa800a81870acc83a400b815a2bbc05e8b2906be0d841798ac5165602b457780bd16520ba459681ff10420b8458880c3001619f44f58863164642fc6a284ab01a205b41a28217070a2c043a2849305ca4f8ca2f85c3222a2ab480e820113ca3eb41cd84d8870b07fc05e80ad05d2218c47082e117ea002c2d687cd093e234a1b0c0bd16520b842f88b1085e702f459482e1162217c41748b2d015a2bbc1f980bd16520d541708b11001619f42e5832f09561de410b874716490ba61748b2b0bea07fa0f6c8d503d907fe17981ff165a2f84061800b06c2232c595887f02290d866a08b2c86b312ac85f42f383fe2cb45f080bd165202b45778b2705c22c44061867d13d62b141ac8b010ed617ec1b08b2505e62c8c1db8b2b11964a7a1b0d063096a1cac2e987ed0d250bce0568aef0cfa) (ReplayFast.packedGroup 6 0x1d1c6d0826d28d500ce0058b21017a2ca4364819b0b0e15fc58087ab0f6a00ca0fed179107903f6052801d164a002c2e386c3119a427c07e41e5978a3c5207ec01d164a002c05285c70d8623346a5801d164a002c2e386c300922b1405e8b29069e0cbc10b84190d8a160c90b40a5803a2c9405e8b2902ae2cb407e80a506c62ab400e8b2500ca3d12052c0bd1652007459280fd02ae2cb4444843113d602945938f45071a0194556876d10c62c8c0eac201005d029605e8b29014a2c4408890bf095603f400e8b2502ae002c31287ff0f9a451410c8d270f5a2b6c0ef8a2681fb0294588801d164a055c5968111017a2ca4562834f11062b6c0ea80fd07ca103485f832f0be641220eacb27022202f4594801d164a04fc1a78157165a0ffc0528b1100162c844f78889086227ac898914b178a05b47d0834f11061d7c101802e82db0e0439d86e081fb00745928157165a220c56d83cf236e0e8c72981df1395029600e8b2502ae2cb407e8ac51106029456d40fd817a2ca400e8b2502ae002c0ea8aad04322b6c8cd80fc8223002c00e8b250cfa055c7a08b2d02da2b140ea821902222b6a0eac01d024a2c920b6c01d164a19f40ab8b2d1e8a0074592800b0cfa055c0528f4082af23346d8413f8016093c59041258476245c2e490e882230074592800b16423d0c33e80bd16520294562806523362ab407ec863136e48a459140a5879e007459280bd16520d3c03380a509ae135404e40a5869e17a40688333042e1d1c72780f4813b394c1d183a102020a747ad406787ca09a4030cc8d122d007605e8b2900162c844f58061165600743018067013a0f94207840904d22cb45628563069e4fcc5568dfb065e0344114822b014a1a3c4f683df24fa3e82052c26907ca22c407687e911c60c4c3e693a522ae1dba04ec00b164202f4594809d164e1d4c0308b2b00ce180c00e838d086227ac0528b2d0fd603f4076872d13da0b544318b2310de3ec41398967079246c454a919b158a10045df89e90bf2079207ecb2d164e3e84062c67d0fd6002c59080bd16521d4c30189eb015a373c58084ab0bbe17a430e80d1152a26dc1b281110da61b548bf882a813b019c0308b2b003a238c1e780bd16521f344318e53114a2c8c1d183a102ea1d340ef80fd0f561fa44fe872b1d7a3032033c09d017a2ca400580611656007403380c51e822c444f583e5081209a45628563069e42fc25d861a813b0184595801d00ce0f3c04e83a30742394c4fe81df2289027605e8b2900162c840308b2b003a019c0628f4111c62c4430183cf0f9a394c45283a30742193404e810127c62ecc2e540c591c60f3c20780c52459019e0058b27003a01845958067021a2cb47a080ec821b0f3c466840f17be031645e8c05034e2ef2033c0bd16522c440058b2104621d4c3018061165600741c6843113d60b8411f886316461cb428782d5061500760338b23003a124c0058b21017a2ca4306874d13d62f9c10180c5121e0ff42df40c58e9a2f9c100849311de1d345f381fb04063374249860d09e613bc2a184af02f6170a056c4930c1a1d342cb920924e2080410185bf09e602ec1fe932a803b019c59180bd16521d340308b2b00162c844f58603015a2c447a28b2d119a03142878bfd020a2b1420a8dab0c4222f40c281ab0fd20c2c3968221042e0074556410582b20bda062c061165602f45948adb00ce2c8c0058b21015a3d1459688cd16222c04393843113d62c9c61687cd10020d3c17b809907f2055c19740ad80c22cac11e80a5919a02b46a4957d0149019e7cd806180c23bea031c395023101860308b27017a002c21b8889165210c459089eb0c06196c4f68063246a03142e08c2d006a103c5898459162219f419089ef04ba0f1439d4063817a2ca40058b210cb6180c0308b27111248d42df840f162619f47594061817a002c4448b2908622c843a9883f0c0627b403085951f5e1b6437187ed0fde0634062839e80c302f4594800b16421d4c0928437111220fc30189ed071a1c9c4f5806304e62ab44ad8061075621ec596840f0b8216fc729831f021a0a3485a817b08ea034c688806680c327ac05e8b2900162c843a981250c0610dc4f6825f1f8e1c9c0308ccf064204140fe847501a504961e287bf199d018e05e8b29086e002c59083af1646222491a840f107e180c2df85c1018a09344f687530e4e10c44f5826f1222252c022812502f6081423984750642034c1d583a307421fa472981df00c6447c3d5412584de25dc12f8005044e125c2fc924704a6145469141058fda1452033cac508121c9c00587e90fd62cb48b588bd00ce041453b86bf027d04163ae82471a62112c1b887c480cf102445e916b18c20d1422d824700ce203201ac8d7006a20f44079164806b235c8c78034815b233461a4067a20245ac14e883c802b394c6d181a702e60052024c00b00ce20fc05e8b29015a2b6c20f81050216002c02488b900ce2cac588867d164209740d88811024a355454a4125a1d20dc466d81d5075615fc7668892820b0cac024867d11722c4405e8b2900162d740338aef017a002c5958b29164227ac41f8bc51a3612a46a28fc70e6e2fbca8580e5056224b412b40ad92c2019e033809f15dd019e024800b117220340568067068a2f6490b406784762ab410b80ad017a))) (q (q (ReplayFast.packedGroup 6 0x76c14389c71446079c10b8cb504fe0dd43c18ac504522c920edce870f621eb44258581185d068605e8b29002a2bbc0e3800b16423d340d041c786be46320d0c821029e2c040058b21002a2bbc05e8b2906be034c00e8b2d032e27ac2ea825704e645dc4b18aad034213d454a81c703b60fdc5b6843505b61d5c7108b1083b7002c590801515de02f4594835f003a2cb40cb89eb04ae208458081c703b6048419b82da83b70074596800b16421a34458900b0fea25d458841c7803a2cb4005801515de071c56286250eae2c947a094f2838f007459680bd16520054577835f00160ffc2b489751e8106865568793104202f4594801515de0d7c0058b2106422f4c0f881bf152a012c0d0843b05e20c041428e8906ea2b120d0c01515de002c59081bf152a06dc00e8b2d16da0fd4312896d0eae0b6c59295491621065e1de84ed064622b4832414f81a602f4594800b164227ac02440fd861e0b22024c76513da3d3466e849324124784158804704020ff42ea890f0b2e561200ec0d316560054577800b01522b6c00e81a1164602f4594875f114e034c00a8aef06be002c59080a913d624a44da8049164a03f437d83bd09da06f419193c30886076c0b588290e5610ac36f40fd80922c944f580bd1652002c590801515de0d7c06981a11646229c0548929136a12cc08980fd061606140db8d7f029e180c82086dd04ae05ac1de8322829f005457780a915b619f40ca819722d6311c562404993d602f4594800b16420054577835f01a6068459188a7015224a40b48aad123e26244da875f0966012456281c703ea0814580851b0c1a053c0ff87b50a3e1c420b4c20122ee48a419081690df508160248ac5114e005457780bd1652002c59080a901a626d449481a116461d7c1af84b313d6071c0fa8b010c1a07fc33e8e6307ca13b412b86fb12b212442a541ff8db236b44ac825683eb204400a8aef017a2ca400580a915b61e0c0cd93310e7a108c5888b5d0956445c73141c7817a2ca400a8aef06be002c59089eb0b22165c2ca8b0104ae066c276818507de0c2a0d0c0d31f3504fe17e87532786110c0c581bd07020df2090c25f2441045614e84211c6d034e0058b210cb6034a088d5ad001d03f63a987ed2061034e05e8b29086e002c590801515de04fc1df8321111248d477e887b13d61cdc3da82b101a603f40888b01022a04847ad81a10cfa45ac56282a9038e2c94731814f07ca15f45069136838f1d642b4828b00fe266c4d786a119061fec3de84f6834304fc069801515de02f4594800b164210dc0888b01077e0c841918d8508b1048609f80d3002a2bbc0058b210e6e1ed407e81111602045444492351dfa2eac58881210cfa1b6427285ca8243222491a8efd17562c44211818510f610dc00a8aef001602f4594916b1cc623045628b2511f215a43ac882100fe33c4641411580162c8444492351dfa158c2c6800f0db22eac3438b1081a7005457783bf086e02f4594800b164204fc19087370562222491a887f10f627ac3f48811100235fc5928b27030a1edc3a987bd2786034c39689d9267e0b6c145894704ae25ac10284ed0446101a088c01515de0efc21b800b164204fc190873705621ed41918889246a3bf44f580fd02220f9420f842318de13b421d8ac51eb606dc744913711e6158c4ec83828223005457780bd00161cdc3da80fd111248d40888b11107a1382088c01515de02f40058b21086e04fc39b84e3077e0c841588323111248d427088bd0cfa23e436c85cb1042150c4cb40fda3163bf2052c74d06be00a40fd8c7f24fa419438a85470ba902760798f890bd2135497a8f77068a38bc090833902023f52049c4cb001d00ce6bf87aa803b2c9c4648806802b0074592801500662cac43f8adb246a019e2078e62802b00745928067012600cc59580bd1652005459686c110fe2b6c5888049035a069c046867d1b4620441ac933480cf00cc91a8b2300662cac05e8067040221fc56d801d164a2ca4085901f164d019e0198b2b017a002c033887f15b62c8c00a81850cfa10dc00e8b2516522c844f58aad00ca2b140498b2d0d82042c5888b5d164e27743db8377171a1c440fd8eb321b61942049c0332465019e59180bd001600cc595801d164a2ca40448765160221fc56d810b1f561b0a00ac033246a00cc595887f003a2c9400a883d103a105c08a4015817a002c0198b2b086e00745928b2908622c844f586c3101a301436280490b0615fc43f8adb0216103c59380151646022403389dd0f6e09341bb819b1dca2c0429c883105a500562c1801d164a005499a4067803a2c9420780491e6e091490b4033803a2c9400580a501fa2c440fe803301223c5a019c86300662c9c471801d164a029407e8b1103fa002c3ff87cd1f564514049857f04323d6c56d840d079e102a019c01d164a029407e8b1103fa2cb40058821006637ac1e7823d0d92135c2c3857f29a23be43d581c717121024513816f112a11b2019c01d164a029407e8b1103fa2cb408880bd165200cc3f48125158a0d3c4418adb079e019c72981f5011e06840ff809c83eb0074592882100162c8405e8b290d924b4c0cd81f529a22c04932826b1ce209da019c01d164a029407e8b1103fa00cc11ec0fd1622007459280a503fa08f41e78ebc847f193400641ff89aa) (ReplayFast.packedGroup 6 0x2d2203bcb4110f624aa01dc077009a00ec108887b011214d43248c150cfa53bc1d483a3053a11f40aa86f30902354c58f4077809a00ec108887b011214d4324864d182a53bc0fc81ad0f660a740aa80130c6616fa01dc057009a53bc11e803b07b20e8c1d3879b052e2d8c9f680c5001e30ac5ad80b710f60e1c03b40c5835a06a432595751a1501de02b804d29de00ec1d382970f362d8c9f689010c9a0e8c1ec887b011203640b28afd1686208430185bf092612542e087c30172342c0d4800f0ac614cc9ef923880770134a77823d007621ec12e808907560314094829303020ad403b40c5809a53bc11e803b10f6097413c80c50f4a44b411f88af001e06b40d58140847f44b43d2804d10f62bf403b823f00e205f468580d10356003c14e83a907ca311a11fc297058e1eb2062c04d007621eca77823d04ba08fc04483ab018a46fc1918297221202e43d783e51a1614cc0689359001e22bc6fd807684bb01341c3423f809a00ec43d8089070e51f201dc03b047a0134a7783cb253614b45ee82b704ba08fa01dc23d009a53bc13588af052600ec685817d139a53641cc841d0bf900ee02b804d29de08f414988af16a6547401d80f91542003c58e912d0bfe02da149cbdd1b4614cc52b426b80ae2bec5a983ab047a0134a778b7f15a209ac149812903020ad65ff804d29de368c9ce8c3d0c890a4e685828d81a2311a135c17d139a53641cc87ac847b015c02694ef047a14cc3d487a307520e9c888826913e207e41d5800f083a4ea43228181018a1b1c135826d9cfe342a135c057009a53bca66826b10f60364432426b80ae085c9d48b5715f6461c568423d8c96015c02694ef047a161c14982b70c9a4fb40fc83a9053a1bcc9e88b5d04262e64685423d852e0e9c16387b084230134a778535182a1924108825d047a55fa12ec05716a64fb43018b36847b161c14b9411058e0e948ba82ed0025041e02694ef029a18fc08380cd04fe08f47949002847b0134a778107019a18fc0a9823d00260bb4a2c855f237e4a0a127c711090625fa11ec057009a53bc08380cd04fe2d4c0a989fd1a9e2d0431f814d0b0a09b2083c63f009a53bc0a9814d16ae0a7c5ee87b113fa157c8df814b169e01c49418b41058a533410b80830c2e318c5a440b784220134a7780b7019a18fc5ee40b780ae0134a7782110c9a2d4c11e806d030219b40bf83d925061e6c59b80b7049e003c0838afb185654749bc8d4d154108f602694ef047a0a7c635423d8422193411e85331856192c58e867d04ba34fc685423d809a53bc007829d174e0f62108c04d29de14d411e814d02a6084402b804d29de08f413f863d04d614d43268b531a9e0a349f685bf09062df44bf8e9d16910a360268b1d26f2172c2558d79148d08f61358b1d0a6a0134a778c150cfa08f40d683a308fa354c240423d982a006402694ef051a55fc9f6823d0d890a3660293ed29aa19ec14b82c705da0e92135c53500320134a77826b047e305435c86f3053a22bca2c87b3237e034c1d2426b8a6a0134a77814d02a609fc108826a84ff054c0a6853500124034a2c80710a4a003a135c057169e013429a94ef16ae2d4c5a08d4f04d609b652384830ab61c4403887b5282109ae25584d51b9e2d2211fc04d29de08fc127912d0c9209a45c0424f80ae034402694ef16a6093c13485331856192c8b78b1c849f015c02694ef01a22d4c1d489d3053a1544325867d0de6351458e423f849e08fc05c91ae847f342c02694ef049e08f41348c15047e0ea414e86f2847f093c58e804d29de342c60a823d04d20e8c23e823e847b3054026823d0d4a1ce40a595ae84bb015c5a990251639093e02b804d29de2d4c324852d0a6a342c5b180b907564a6c57d835f064508fe33e8a670b9508f65ab923529de024411e85330c961a9459b8b1d2bb2015c91a912d26da05fc04885330c961934a77823d163a2d4c6858f2309064f8a11ec6f32ad9081614e841b05dd07b602b8b5315422bec026801d03da2cdc6fa8a1a83ff1a0c0fec64f1ae907d60fe81568393105444d88bf03920cf4175883c839322ec8c1883c834328ac1c0405790be21dc02b4173809a00720a7cc1715e504660e48c4081fb1b9418540ed8c9e2bc205ecda31ca605cc05e40d39afe410a062c18107c502f6a6c88fc815315341a484432b8e0eec018409788c62b92044c6a716a900561e8829701f9002e05e8b2900162c8430180d316563e840058b21002a2bbc05e8b2906be034c595801d165a065c0548adb13d61c2c0a78b01038e068459388f7011207d41008aad0232025c0fd835f1e9a003432688a507560f4c5d395170fd21c442f386d10dae1cca04bc015003a002c5938b2d01a62cac57780a915b62ebc1d083e5012e066c59280ed018a3d0208cc1fb017a2ca43858089002a00745938aef038e2cb40548adb053e07fc08c87b50f4e1c442418451014e120474e84ab1b9e2c9208cc01d002a2bbc05e8b2900162c840548adb053e23dc59680d316560d7c4f588a507564a5c1ce83230a7205ec05c89b708e6342c068811919262c420ffc0bd1652005457781c700162c844f5823e83eb02f4594870b002a007400588f7164e2bbc0698b2b038e2c0459080a915b60d7c4f58321064a2e341d587b50f72229432689b7018e00343048aad0096)) (q (ReplayFast.packedGroup 6 0x20f45f087ab0afe1b142118b8f00ce004c0ef83a30756015c005887d16a62bec91a835f064207c439280d90f0e0872033c00900d200fc3d6829d246a01dc41e806680ef002491a8069081e2312033c0570012002c43e8b5300d248d401f87ad00261eac0ef829d00ce2b441a78be10afe1b141098ebd07564a6c295826c80cf103c195916b1b2623ec61b8a77176d00fe02b8009001621f45a98069246a00fc88f87cb0072236c03b83cd0e96019c480867d012222e43ae8ebd253202dc5864091801248d4005887d007e00e4034807700ce1d2c48080132b5a024205bc83f1b09024602b8b53107a4cd42818b1c80ef015c0049235001621f401f80390f96004c0348077012228ec5d588f90d5a14a496993348123015c004800b10fa2c7491a8069007e1f2c01c8077223e2d4c57d835f02b6004c08a8057001621f45a98ad115f648d446d806901b24cd41f28423095600ec1988bcf001e4cec10b80e30ac64c941a88ab880ef107c05b403f8f6a00240349235007e01dc20f916b012202de6a380d88123015c004923500d2002c43e8b5311f624046cb8a0111d620f4062407780ae0024005887d16a600fc6a788db16821ed4568809101a6041c00780fd069e015c3888009001621f45a98b8d030a2c74034923500ee2d243a5890116ba48ac070811e80ef015c218800b10fa2c745a98a03110a48cc08989b9051625ac202832f06622f3c9f9807701a202dc5508ab90c4e2c3207ec1070012002c43e80fc820f002403495ad2469034e069800900d248d45d58d47001d02463da803f0012002c43e8ad101a648d40488107107a2312083c0570f6a00fc004800b10fa2d4c6a78b410e22015c3da803f0012002c43e8b5311b62d045c680910f6a00fc004800b10fa2b440699235020e042c46c85b88217015c2188009001621f458e8091011e2b445a98d4f11b62d040098a0300d248d44808df516ba4cec4f7922b1d6612ac0858b4900ce1cf4316824d0f062c3429e904d0e41042e58e8ad1140605640fd83e8820f0024005887d012203f63da803f15a2034c91a80d980ae22f41cb88c481a7015c004800b10fa2d4c6a788db168201a491a923307ca1084211840f001e2bec2b18355171a00ec0f18711232e0cc406880d9163a038c069807f0db6254c718822e81b3015c005887d00d248d451d88f9193a2df2069c05716a61c44501848d09cd01de93884870c3500fe004800b10fa1ed40349235007e0cac20f916b1e0e20ec4808077040a29dc0f68375067e031606880d280ef015c6cb8b52807f015c3e887cf0012002c43e8b5300d248d4568803f0eb6042c4808afb06aa01dc55c91fb22b6271461184ab00ae085c004800b10fa2d4c91a832f26760f9458e931f1cc501de02b8009001621f491a8b410f6a2d4c12687670e222df43bd84cc807f015c004800b10fa2b444108b4116a648cc5a4803f00ee0d5c1118e1926a615c416c87fb135e0ccc0c9807e80ef015c004800b10fa2d4c75c882100d248d49198ab900ee2bec1f783f1018a38649a985710ff60acc4d840c5801201a491a83e50eb62404005887d042e0cb406280d380ae2d4c58e8b5d245500fe02b8009001621f45a98b490e9a2b4475c815b0f6a004c5018069246a4fcc55c803f00ee2bec1aa803b045608a438987110662268c06880d30842108c007856301b22c7407180e101f903660ad8a032612029c32940d3801201a491a875b016e031646388c5108e3a3441e40b780ae002c43e8b53163a37d45ae90db00ae2d4c5018b1d16ba2ff411c407791ae103c1e6831307122fda01fc0570012002c43e8ad116a601a491a821716f62bec01dc355065d004e02b8009001621f45a98069246a218479b8ad107ca103c57d835500261e6c1d5807713d1004e02b8009001621f4034923510c22b445a98f37081e2bec1aa8bdd00320a7c2a9857d07ca076466a80130072323490b401380ae15d4004923500d2103c0d281751bca002c43e8b5315f60d541f287b516820aec009803b108600fc5a4874d0e2601de19781f126f900ee02b85630012002c43e8b53140648d46c58db11bea2d7458e8b4924e2436c273401391aa1c12004c04d29de00ec0a98013019a0a7c00487b31c6e3354715853304d2295c2164009809a53bc01d8013019a0a7c004863f016e1ec2004c057009a53bc01d815313fa236c06986310026033443d800900ee05940629473001e3cb40f8901e8013054c0a680d90011034e01d804d29de004c0668153029a041c09480098012034a094c03b020e0134a77815313fa236c0628013019a0534318807701a61ed43d1864325be161c56e8c4503e22e32069d577224601c400792551e59031602b93d0816f015c0a5804d29de00ec0a989fd0fd2004c0668107237e518c43d8e53058a0e1c0699295042e09043b4401380ae0134a77803b02a60534318853504fe01dc009808916ae141c062864302521fa44fe88db02ca19ec3db80b70e2224e42418815098504a6abf95d4818b015c0268013011218c4a77803b04fe01dc2838535029a18f460f8eb902ca535414e86f70f662d2c3f480b78f6a14d412780710e56157471d401380ae18c402694ef007609fc03b85350032054c0a6887b16a6041c3d28c1f0f6a3ae446d8d4f0e22120c2408f230956004c6e7829d0dee) (q (ReplayFast.packedGroup 6 0x74393867d06be081c0d78365151e03cc7a485e906ce0104578896f28fa1a0c00587cd038a190c5d4866f061e225c88e404186be2bc400e8aeb0c1a1d643938365151e3d2412681af15ee165c02680f3008219f42f484ab06ce13c402289111286049c371818d13da0702093c64d01da0206321800a808306bc1af8365151e00745758af7009a03cc57885970c1a1d643938f49068e09dc6c281b10c9a0204255836709e2010448281270bae39dc076816f8c8e002a040c35f003a2bac57b8f4906ca01345478069835e09e411e404d95e21d6457682071c5a320c82682770fde1fb40c4839e803b1c9c1af8365151e3d240d7875715da081c00e81c50f261e340058af715e621bc57889df01da079200ecf49035e0d7c1b28a8f0eae09fc146821706be3d240d78365151e1d5c576804b15e201a41258afd009a007407686f080d301a47a481af0b460d7c1b28a8f0eae2bb4025820716ba0d1c0478af10b9612ac28984831c36170c32680ed0172002c09381dd02de44b2034c28d1e9206bc11b808106be0d945478757040e1c9c1a3806904460cfa125caf70ea61c9c7e1872c844706bc1f281bb083a088ca3e4069835e0d7c034824b10fe0a4c20e8ad4852731540d7428d86be0d945478347035e3d241a0875704ff2d7406882070b9e2bb212ec7831842097447a8bc6835b06b42c1808084f33d240d7823701e617a498f86f328fa09b6440800a84d7192c005408d8c4a2bd2034c069035e0d7c1b28a8f01de02341a3947d1102002c4418ad50f9a4714007841d067d097611d8b59057a4854719424fa10600dc11b823c849721c408a423f8bd215dc65884da847b03cc1ba83408473047c0a580d304a6042a111c883278a22c202bc0570695087e02b87e6843b015c3b4421580ae1d42108c0570635022e02b808a8273015c09c403d80ae00f2102c0570d6d07e602b85c483e3015c32f41ed80ae14120ecc0570bb1071602b8874835f015c9d441ab80ae4f920d2c057272d060602b93c882f3015c840416580ae18a20b0c0570715055602b8ab68297015c59a414380ae27fa0a0c05715f104de02b88f68253015c567411f80ae2d3208ac05716a5042e02b8b0a820f015c58d410180ae2d6a07ec0570c5d036602b8a9e81a7015c5a340c580ae1e5a05fc057167d02f602b87a0816f015c3ce40a780ae2d8204dc0570cbe1d5c7794091801201a63e688c900d220045d28215094d01a600486610ee900e643180088027031c039400980ae0024005923500d221f45a980130fd235fc408880108462d2446d8753014e00e4033ccf9068900e602b8009001621f491a8069002635fc408842300ce2d0404880a716a62d2406881a301f60e8c58e80391b76126c586403980ae0024005887d246a01a40098d7f1022108c0338b410072024405380191692200405b8725017a45c43cf83451a62026c077929b071502f602b8b5324921e3406880fb161a36ec58e40b780ae0eac004800b10fa48d4009881116922d4c40088db0ea61fa40f88cf9001248d403480a71a620d1c19040a780ae02dc004800b10fa024491a8013102201a46bf8067168200e45a98817014e120c5c7849b093a50445868071008e181c0a28aa1038a16fc2e1864d0172060a053c057016e0024005887d16a6024491a8013102201a46bf84231692200446d87530fd20e843d480a6816f015c0048069001621f456883ab246a004c40c809100322044125806716822d245a988010fd202f405b809b2536282452f89e9157207c43c6837e8137015c0488009002648d46bf800b10fa2d4c295827909024b2425584c7163a4f5404d40b780ae0024005887d017a01a40488013246a20445a48b531002236c3a987e9017e02dc94d40bf80ae0024005887d075648d4009881901220064408824b15a22d245a9880111b61d4c6bf87e91412297c4f4872b157207c425593a128e203c479e40bd80ae0244004800b10fa48d4009881100d235fc0338b4100722d245a9880111b61d4c40b87e909062e3c24d849d08fa504458680710b62011c0bc8aa11b8e1cac41f93a10d66186438040b78a56029e71d872a81230024005887d246a004c40880691afe108c40c80911b460e8c05b80bd15a2029c48c88bf035e342c23089cc817b44241d18345067e091c1b783e3139a050a053c0570012002c43e8b1d00d248d40098d7f084602446d180a710222d245a9880111b61d4c0c287e914061cb43958e5d0456109a05bc057001201a491a80131afe108c04883a30756368c005887d16a63c0c8d88aa0812300240349235002635fc0d381a30202002491a801300d235fc21188bf00ae002491a8069002635fc2118e53001621f44088b4916a6200446d8753030a1fa450180bd2592116c480883f18c2180c2df8ad10e5611d47e3872d0332087a03bc22b045201dc1f484bd05660b6c4c8859910561bec09b80bf015d01de0ac874e80cf015c38588648027004c02b8864807f0ee43d64013807e0024005887d00d248d43d687ab053a019c57d807722d62b440098bab118a003c1f2857d051a17a2009c0570012002c43e806715f62d4c91a806900ee45ac5688355007e1eb400987ab03be0a7404883e50846003c298852702c20cc4a0580d10196342a048c009246a231403bc009246a01a401f87ad053a) (ReplayFast.packedGroup 6 0x46418695a102e323947128708823311bc47295a0802f188c1a38057009606bc0eb8131180e06a4918817715960b340b88bed0a22005c0cf86ab006e5684041830711ca4d2c08c417180ae06bc1a385a70b42003c0b88307033e020c08cc28304f6330cad088e50231005e311804b1b96145c288817f0f1a005c65b42cd80ae012c3118347035e075c60381a9246205dc56584cb0bba003c0418171060e067c14184ff2b422394383423da8aa015c0d7823d2a760b343f0825a84ef51540f2861d00ae012c27189d7068e180c43782e304ee1b8c2b385950b82032418e86f900ba1c544118983091a12fc39542778c0651541a3827685c7180c36e827783622e6409841a783362b2a0b7c14d0015000e1a7800282cb44c434485f70ed6165c826827700d2481c2e781890e7636541cf412b80ae5154367858b1b1e04ac04785b30b6a155c0258165034e0db20b2d4550bee171c1be935706f104ae3678d8f0b163fa4a2a83470b8e0ddc171857906fe05940e085b70aae375c0b9816f033e39dc344812b04ed0dfe17185790b161b3c6c7837700ae51542fb804b06fb0d1c6eb8173033e1a2446f86e10c9a06c4a28816e85c7162c3678d8f06ee015ca2a8015068e171c2d985b5001e1b14037855700960c1c17190f70a1a04b473b83799bae05ba171c6cf002a015c007830728aa16d402591431b1e0d1c3c6828305d60b8c3d743778bee171c36780d1069e303c2e7436d9bae002a1b1c36301190cf694b83a2862b0b7c0404309a95e34a419f42dd819a0ce215fc5ad10b2214c15f87930629046e47085ad25c60b74420885905d6046a16ec8e10b5a4b8c18482dd023716b44708345067a058408d8c7a8347068c1a2434d869a03621abc32d06ad018e7c485e31316018a1b0c5430a92237a1acc59b0db10d5e188807086a3054c1d14341818e0d748378d76861f238ca9c408b811603446ad4245861e0b2400741ef837a06dc01841bb8376206c45c889c803307bc12287ad0f6600643ec857f06810b0e2b284c112fa260c4c3893501ca404c7b38638856712fc4be898306e6089c159423da8aa09c402b420980ae236420b8307008b0d1c8be9454808320b42a18832803b00540d78f4906ca2a3c0228015035e3d2400e8af506ca2a3c02085c7047a2bac3c9804b0c4616b49098a8f059a15f42c285c702122a3c31182090ba203445b581d31e5108f600a8365151e01040d7834f02f2007457a8f490412024457e85fb0eb233646dd9207032a1cbc4ae880b00021812104c4ab24360b345538aec80830d945478f49035e00540208045849e2bb2020c015035e0d9400e8af500822bac0228af70ea6486433e86bb28f62bf2022caf70ea62a3c2458aed19061fa43f58afd047a0022020c365151e3d240d7801d002a0d1c02280410412122c57642098c46012c467800f0b8e082424181091fb2377c2e14251860208ce16980808413171c2d085110a3216142628f1f0f1a082457e916b024d082657a8af31b9e2bda022caf7035e00541b28a8f0c460d1c7a4804b003a2bd43a984ab24360424022800905822b541288afd1f861cb410b82c30906170c05c831d025a1c54a8e8af3041208ca161c6230096144486f85a70b4232d494b8c2e808b00540d78f49003a2bd41b28a8f15ee188c255921b0ea6011457981090d9e277c00486e91112094457e8881058e1204241945f05c9016602c82c2857b1a2415e403f99aa00fa1a5c8c90fbd0d0e3188676868318c429b400b8c92002a19cc64500150336066800a865b19c4005431b8c7e002a0a3c147001505360a6800a82a7054c00543118cde002a187c6b900150c0e354800a86031a9400542ef8d46002a16fc66b00150b4e299800a85931ad400542c78a6a002a162c52d00150b0e2a2839a857b1fac2d7415182a20c8a15dc02306f103a63c180e8856f01b46f042b586e2357214fcfed023d05ee6f480be8137026c0804021804205ea149c8e5196507ae3c681ea84c71e0c1314025804a194a003c025000d0a362088e6e84ff239447442798f1a0c0a136c6152119077e14f81de84bb329c0a1424b90ce047a07fc0ff025108f646589c0846f141c04442238b1e04a201ec091007907967fe8106821304240a041dd9716025a0e2d58f01a50706a88810a835b504c05f419fa77202220a4d47d011103de797808881d7067c3c5408d81d60552034cc970285011624d90de808306bc7a48365151e08dc025801d068e4b04a3e833d05be0a0c0e2826c803b0d9454780151e9206bc1a3801d00822baa00ec04b0c46233c00e4041868e06bc7a48365151e01040778c20808306bc7a48015068e0d94547863509c6010411d804515aa38cc6b08c2125b6183c71390b309a62f74a8e4045871a03dc7194041847634c456a887f04a22bea00ec23b0096097200acf49035e0d1c1af836515e22a3c00a8af5003a0104575860d0c6a081c31a8aed0476308406880ef25b232542e9404180961f5200ec1af1e920d7c046801586be005400e8aed06be0d9454780691e910076022835f15e2007468f8aea802b0d7c00e872706ca2a3c7a481af068e0d9c00a858309be049c6b0926d035a08f200ac04106be3d240d7804d15f625bca3e8015024f0b0456a40158f9a477c440800b0f4a2ea40a48014809b222400440458012))))) (q (q (q (ReplayFast.packedGroup 6 0x99466f8e810501094e0d78057002e021c02f80811b1e22941e7823980960d1c3c181ff9b921ec434e8280810323941318d711902169c609405f809a002402f80810296067c02681af00ae005c043823904c5020602f819f009a047c08581ff010106b614b941104d20c6c4594081809a020402f819f0012021c0d7812b832603161e782791a32204c134812a8103017c0cf800911120134085811f010e06bc1a380d3018a23940a58883012e0f3c0d692871982041c74382530c9e0914040833905a6207c01f42538c02165c3f5825305e235d4371867d0d0606c4040846705a609a20d6c601010e015c0d7864d1aea1a0c196831100e20a0c69a81ac84fb197432c83c904ea2592062c04d00be067c00481af018a08e61e78192818b017c0cf804d0326013408f810b035e015c00b80870012098c0a588a50c9a017c0cf80d30fd60d1c43180c50c020adc134897104ca288c13e82f104710ade08f810b0296165c756846a80bf05cc0268009023e017c0a5864f021618044448d35250d017e04381af009a042c00b805710c6098c3a581d91ae2034c02f84472b1a041a142c83d1232462a141c30d07963a9a13ccd1919aa1eac16982c7058a09a4007929b0efd09de3f985228353204c0d4423d847a1eaa131c8e52b0622941868e2484b71eac067823d858a01c20f5c0370d7907a60a989fd007d046608c809883cb239416f88a4810f021c00b4039862631244718038802f005ca2a834c83831aac2b6412f83ae18643ed812e822b193c2f685cf0b8203441c74087809a0d1c0d7808702e604544668b8900560744235840f036b221404b4115809a0454043404583ae23945c4802b1212227c65e8307006e01120c9c883012d021e0d7804d033e021c4418881012e2e24015818383a20cb4065c14d0f36060c06582c7001504be71288e502e20adc2ac807082570d4400740f181e2187476e4115822a21f40b9408790f60452026c34f002d00e61eb8908802f00e40949455035e04ac0eb81931fd201340cf812f002e07040d6876500ae0d1c00488e52b060bc418683071c4a22943da88350b16021c382800f11020c02095c009002e070456381ad0252222430689d70091013600b81c1035a05cc0268053158d01360d7804d15a22334094812f28aa0d1c0eb846b081e04aa0c9c1af025251541a3812f00ae0c4c0c993430011069e1628080832706b4094864d002e47840e0413191da304c1eb83cf189235c42d593d925c624542f0412f801206bc1e7812b957a22144418c08808b04bc26e8702802f005c022819f035e220c43d8abd079e2b42041c8831579005e09480831fd2515400b8ac7008a067c02b804b026206c409581770c3a2b2c3a987eb0326120c39584ab034e14420c9c12928aa015c09581771596005c56380831fd206bc09881cb03a201140cf87eb032606b43a98603193e1c520d3d4550c3a162c3018c750bbd064e3a994550c3a015c02581af068e1e340f590df036a12ac0078307190e0a0a095c1af0252515409881d100ae064c0f5812a832704a4a2a8017181e07945ae81af0262072c0d880831fd22b1c022819f00ae10c40d686e10b22069c3f58c63110608f42e741318252020c7f49455002e01140cf81af0862064c56587530fd607a40d6813116ba079460785cf1106318caa4823d8e3222c2098c1310252515402b804b035e0d1c30e82238a023b72104c61d1dba03c402587950d96003c18681b5099601c42aa851683d304c4094945500ae012c0d783470f1a07ac3ca812b0c3a3b740da932c8257015c3c681290106515400b8ac700962d740f28c0f025634ac2e541938252515400b805702ee2d740c984ab00e9064e022812928aa005c02b817716ba020c563819f03ca1e0c02583470256064c64941318252020ca2a8017158e01140cf805700960d1c30181e902621e0c0bb81e500ea04ac64984ab0327144c0688483215639ca098c0450252515400b8ac7035e015c30180831fd2067c0d6822302b6012c1b289d708620d1c5658a6317d61fac4378dcf18c60cb47d884ab0262079460785cf1162064c16a816c826318740988e7700160f746c7851083d301140cf887b111d06a616987aa82fb1d4c8a940838252515402b8083068e06bc0be87dd001105f613c81190f26096c0258313050a07a4334885711c6168c2d48ad104c601c4a4c81d108ce0f347ba4083835e015c094945502320d1c3c9825b00960c4c14281e921ee49bc51193870105046612d879306260bac365880904c5020e041825b00960c4c3c9828503d2378c2d1826329322b441d08f748107096c02583130f260a140f48821086240ec6548471013252640e585f2808b04a4a2a8057009606bc1a3804506261e4c12d88d710da32ac1428a7f1d3e020c0f491f323761f749c34045801204a4a2a804503623fa400b8ac710c606b41118173025206bc301864f0dba242c33e827702ae2b2a022c129002e2b1c0b98045017201ca022c017158e04a402b83471d8639cc30e80d10bb6079200bc057009604a40d7834703ae188c11e81190262005c2d3845303522b4c46c804508d60c340be929b07c106a64538057035e04a408c8347047a005c2d3845314c50466a2a823d002e015c0d78623068e06a408c819e835351540d7820917c2401208cc62303ae) (ReplayFast.packedGroup 6 0x181c3b58b4b02561cac01687bb0f72482425781e300423f4a141c60702f60c34141804715464824127910a85071dac303945f1fa6171c57e8a0715a60d544798c470532011c49680e724120c7c154417b85de0a0a041c0cb010a2d0c587860715fa281c3678b1f0b864784a2f8ce50c9a2d2c011830d029212cc88a8275128a482418f843d04e2070a011c0830045032e0428b43161e181c57e8a072b2e05ec16c8281019604ac3dd87b910d612ac174825f01ae2b4c90d8289808e2a8a065c7e90c0e1dac57e8a070e4e032c3fe829f05120c34174829885030b645038b1f28be0b8436d82db0df649c20bdcb0f1686181c57e8fd302920c54904831f0875032e57e8ad306aa1fa4303876b140e1c9c67d81d3061a0ba414c8ea905121ff2011ccfb050608f418182ea80230044575886315ee1b3c4448af30c0e1dac011401190c600441f68281004e0f940658eb70601058640a88130612003c66b816101f633ba065c20507e60fd41f683f707ca035445580cb15be2b644ed831d15ad032e06a86cf019605ec4f18b0515fe220416f8083160e2ff41048fb906871ba4051417b8196035475b8e25069e22040bd8083902a204c04182b681970d0c0658ac0868703540658342869f1b3c44480239102008a1a6c2db0a9a1bec416434395922b0c4eb831d8926481ca2f831b85b61bec30f40838606003a008c8630106004444188b115be220433e82df05060c740bd40118502020c102831b110622c444080110cfa0b7c18ec265067208cc16282c703be0534066929717122e8466a431b8d9e222406a88810dd2008c4f18aff235a2744051835f2341028e30f854d0f76021e051883280471ba424991e119ba4824a2f86670f76008c043428385be0adc67d8282856f2054409827b801e054c19c408385021fa404182b7063a09ec18d431d86d20dac1aa8ab11532093c564431b8502020c15b8b0504ee1fa415089f319f6074c14a82e91b72097a15bc7e9056e09ee13d82a0862b209466e42cd8df60b32186c49521090b362cc854d10690ade3f887f304ee0b6c3678889061a0d7c10282b705990c363f48cfb060322040e942b79326181c24982b717e20a54a2f825f0df6268c7e240838502081404187e901960a8644180108197220414f40838d9e222406580830542514a041c08305c64f02150c0d50fe61fc413b82a1059b220c56b42a1859a0d5404140cb8fd20a8458a8ac9110233ec16f823d07a62e440658a9885431fa41508881030a33ec141823d05d70c041e9814d1b5d0b8e34c8df8854303543f987f10d9e09dc16d82e313c62b041aa91a10dd20a82171c01711120b361668069234222040c342cd8926264c16d89e7056e0a54a2f8298856f124c8f086e928be199a150c6fb04be268c5c6423d971208f214fccfb05060c0c180800f053a0a4620d8e3683a70bbc14140cb83a6032a141c2df062a0b14163929700e20b740a6879a8503218c584860713f61b3c4448205167a124c44091e10dd2482414f945f056213f213dc18511020bbc16f8265067208cc162814d001e2e24a1b807084f3249475480c284e31a540c48d4484cb0bbc18a413f86e60cd409f8d98846b485c4088235017a1cf2131c6dd0db206642ca81ee84a70ef437d42398a561eaa111c2c503d2002a104c35f003907fe442801083a3436c161419f91022c3c58f84b10d22172a0bfc9fd1e52497c2988291001d04c633f8683163d04ae3b08b4281e3134400740d787de0f9a043c275132901367ca80d8802f01340d7801700a20022037c2c70f5501b6098827080bf238c22493d9085e229431b92e280af072c07840178012005c02b805f0096013404381af068e01b4609806f01ae2294466819f110204ac1118181019601c472a80e9852e25c413440d780da06bc02b8017010e017c1a380d701d2067a06bcc13010205cc4668343121201ac0e8817f060e22d42358ec31ce6003c207861d01ae0a844b840e9910206bc02b806d065a01c418688a700de304c00b808700be0204025804d068e561c074818104a604564b881ac81d3012c3c1884d03523e6400780e9194501be0268889250901b64318017009a017c02b806d02ee041c0d78087010208543c1823900de052c025834721ee119408a806f018a0b140ff406d84c606bc11c88cd033e013402b8017010e017c040814b00da19f434181a680db013413181af047223340cf801700ae017c0258087068e08243c6888104ca01b424c854f0a16088c9188edd0302477c7814265919a0b149084223835e23340268057068e115c2328253236e0602036c06d0096088c22b846504a646dc0c9425384ca4f4a111c61d0096088a104c86304a606bc11c88cd009a01bc0368057002e021c02f808100960d1c87b845508be119410481070202172c0c084ab0746394c99e80cc84a706bc11c88cd04a5098e44b823984720c440368263009a06d2131c1af010e4a04129c881033d08e60d78087114a0f3c037806d00ae005c02f804b068e094c2a782391b921ec4911826519be0a0413d850b08ba3b0a11cc057002e021c11c4253810e094c2b0804d035e22941e78097110a0b12129c1af00ae005c043805f0102363c2ce82530396306a129c05f035e015c00b80870102363c037834704a622941e7806f00da012c6e487b12446)) (q (ReplayFast.packedGroup 6 0x2d0c0418b4b000a281c00880df0226185427186cf15a6056407a872b10de12ac7dc816900b60fc409e41698e5612ac72e8565137212e441987b900420c8c219813d9b020cc207ac0cd1686004400280df0226020c5a58ad302b2281c27186cf0fda3ee402d83f104160aa401d833108820aac11480dd104a00949384083819a2d0c008800501be044c26781871576080444c82170e8e1fa407a8d390cf2020a08ec4cf207e070a089cb51019a0a8206fc6150e92029c26786fc819b0014065c881008d021e1008890808f074c3ed80cc805b1d2462b80a680531104933843c800b00140a48029000a02245a18b510ebe2c7c2f88afd00221b3c01680470c5604743dd87b900ee028c8838abb010e2ff45a540a38aca159c85f408781122bf43eb8083833e2a8a03bcae9011217c457e8a07170e2b4c8d0835304be25044de8cfc808f00145a18029005a2ba40448b510ebe2c7c2f88afd140e004427186cf1112011c0c283eb234201dc55d819b16960874ae288ff075a22144ec86e9010501de3af8e3105fa044a023c0890ebe17c450384e30d9e3eec1a1402d81122d4458f85f115fa0044805802d008d016e16d80e500b6032a016c6cf15d201dc5a580890ebe2c7c2f88a07111200b41f591a111fe0eb444286e909fa0542016c6cf00ee2d2c3f780890ebe2c7c2f8900b140e138c38d82db005a0a0424a8fbb019501de3f48ae71a41011e04485f115fa281c5c38ad32342011c4928ea911fe0392014c00502920e34002808916862d443af8b1f0be22bf4503801109c61b3c06f807715a6028c5a5821d17fa21bc0148abb05fa0884043817b027900a6044875f163e17c44378bfd15a60e3450384e30d9e22241268169027a1ba419d825f04ae253c494822d0d2a28cc0148d45154602e4068862306ea34920b4c2f512920ef4043413d9226468407240a381122d443af85f115fa281c00884e30d9e008c0b4830d027a028c2b186910c56047485f87b501a2159468c9107001e2aec20e8cee827b02240c2818d0336572203bc011000a2bf45a88b4301be02243af8b1f0be2281c27186cf027a2d2c10e872b02b22ff417c86e9124a01dc31d413d871a02245a8875f0be22bf4503801109c61b3c0118dfd061a05a405186910c56047485f86fb01c215ac25b8937066a04f40fd8029124e18e20b4c0230112195c06491aa81bf0e340448b1f0be2138c444900b02d22b4c0c88b4b0fde02243af8b1f0be2402c50384b306761ba4072825712521a540c68d45104a037c27d41918fd202243af872700462b9c55d82fd031a3f3c36d418d85c209c4220416981121d7c2f88a070d9e05a45a587ef0dd2249416d833b019505a639380231bfa1b6c1f782d7226d04263c18784805b468437d8fc10c8100161508005020e00b4084401d82820d740d78179003a0362089c7bb010d042605f811f0282050c00888810046029c069810906ba05e406c81552a9200444408347035e188c02588cf022605e44e8816882270b7c165811329e505a6437834900fe03944a983bd01920c9c0fd822d18c5044e33e8233001d0426440802301a655240a188810046034c27186cf13a221bc7dc80e505ea021e020808681cb0c2c16d825f0df6125469b402d800a047c3f5802d01a500763eb8154800b0e343678889000a277c57b8af315da04243af888100462bd400e886f005e0cec37481fb09fa059a002c88903c6071400289f3162a17c4104888113a2008c0538b3b0676552430f80790b9a0eec75540798a8e15242df4005838a078c00884e30d9e1d7c07289e7041222047dc8023162e1cac9a9800500fa26e42b785650df648fc4589107106625342199592800b4d4c3af872b022601e41fb88b1032206540c68dfb1e6a110427d82fd0df625344bd822d000a12fa089d35302d253cc089869b13321bea0b4c75f02d2129491f40e58ebe17c444089d10dd20824034801109c61b3c44485f10ebe12cc7dc826f014613f44988697023a35a47e3923f01c905a616d8169101631fc12989d8838b078c00887eb038a00b459d41c58fe21fac27186cf11121d7c44088a91156008c58b89f7038a17c48d084b3217e1ba4172826f091a474a0f1c6cf111227ec59e8b190412220401180a705e5070e01b9078833f182c1a04187899e185483c8d7b0f061abc01b87230bca4044a4780f905ce410c1d4417b85c246820b0c4fd089d032e4c682cc8023218c0658011017e07b408f808902c2034c4408883012e05ec066c2df04ca074c177833904660b1c1e8829702a6003c06683a105da50aa0bdc7b51a6d058600880890542032c008817b0257220404440cb8022042c08380bf023e02240658cc101a5032e0088089005a0602041c02109fa1702016c88100470b7c011401190c61b3c008802d15d20214587860728be22145a18b51161e1dac5038889030d011e1aa8ea9124a1b6a016c011010a2d0c5a88b0f0c0e032c016872701060f94095817b061a067c0b08e37008e0a742458aa2833f1dac303945f1fa6171c57e8a0715a60d541f783f10532011c060892d129a039c904833303c60804117412b810602145a18b0f0c0e2bf450386cf163e170c8f0945f05c21934011830d029212cc88a819f04ea15344a2920903860c7c2214083810a2d0c5878283010500b65a18b51161e) (q (ReplayFast.packedGroup 6 0x8ec10f8ab1034256ea034c603000a08443af8015016e1d7c7d880690c0603ac458912b07ee0fd41a640eb8ebe3ec403486030d1e065c45680cd8a9a47a202ac00504220154564936b247d0156301800504221d7c00a8055016f1a342c895ba80ab3ec40348055116244ac1fb83f5063501563478c0f07e6033201bc05b0c0601dc3938005026e08443f48055065602dc00a80f90b8e03ac4f988a911062b7c07a803705f60eec21d844307ca06fc0a78e37013a0a740c781fd048903d63f987f105b622ac0db8def066d03ae3f987f10c0603ac3dd87b910460cdc13b8c0b01e903ae8a880ea81f31fa405b80bd11062b7c67d888101e308f419683d3029a05bca8388a4817b01a43f987f10c0622a407887bb017903c603480eb915222ac3f987f10c061ba45c689a301f1015603b800504221fcc3f887e900b6180c07880eb15920fcc1aa902d1b7213b410b8ff70e8e081458284ab0b2e13ac2788337091e0152075c00504221fcc3f8805b0c061d7c07589d7002a12cc45488ab0dd203e60f78c7c81d71fcc3f883f306aa03ac3dd87b9104a110412e81ee81e301dc00282110fe61fc402d860301e22b2458a83f306aa27bc89891a11b720922078c069000a08443f987f100b6180c07887bb0f72208c19b827701eb07bc3c0406980d2279a078c75f000a08443f8805b0c061c9c8a880eb158601d4607913122560ae425980370e2225ec7ac40eb8ebe45443f987f10c060fcc1aa82a7115244ac5c687110662268c012803701ba0b6a066c4ed015215345b240bd8f72208c03cc1ef0dc101de02d8603167a27ec0028211111201dc03c80eb019a133c05e8815102622041228135001d03ae30189fb24d2260445880d1009219f47fc8b0880f3084430189fb0f122c6445883e524d235148a480d1068a3d340e3823b0baa45dc55a407780b6180c59e89fb000a084444487e900ee01e405e80cd80922c2205ecff718ae133c12182411fae2a7471182450bd213e407d80f101f101e6002805b0c061fa459e89fb0e4e08444449269049601e410b82d70e8e3fdc2558b091be2565c7bd85930186492c347912b0ba901e65668005205a084203bc7e900b6180c4fd8727000a08444448789163201dc05b807906c2172c8958015095617543a382b1055a085c11d8259156902de3a48c5f043d01e63f48603167a27ec3938f4d0b96402c89584ab0e8e1cf410b823b156a02f41b484e313ca097c4be8bd1098101de566824b217e15c413c405b800a43ec1084037a256095c32c904e8063180c578400580f202240c9800500f2022403b88630f9a00c447093fb0236229494b85ab006e041c06685ef00b604f4085403791c2229494b85ab01ea00dc84180b70e0a4b3407589bb033a492419f826710b9046e00287cd02d1033608387cd27f6033403b80d30282238445283ab252e16ac08d82bf13fa0474311835a823b42e406c411b98ee042a03cc03110c604745a18afd00f217c4305811b163e2a8c574824f1a4101e608e800510c62d0c11b814915fa281c3e688e1104222240c58ae91f76071c0bd80790ba9062e002811d0292218c5a1823715fa281c3e688e110422224066830d019e05ec0c3c1c70ba905ee38987110df214fc32691c90645046e00287cd023605a671288a302c70a5c0ed411b8f9a4fec2f588e1023504f64fe82be823b020c002411b914a4a5c1e985ab22061c2437f81cd006e27f415f80d4822f34cc45240f58c2a25cc47085ad04da003c20d80f50e12046c62488a11c8d03d671288a3051d033e32b8db2816f02dc47340cb95ae45a45464031800a00c40448083819e0a8203bc083054100c60028031002e032c03b886301ea2bf45698b4b02262d0c50387cd11c2208444493fb006e045c068927d1f72311c1f28eb71c4a54bc4528b0f252e337429c85d4822f31342f180850c320a2207ac0050062032c4408076819700143e688e10ffe020c3d68863004e06e43be82a11a5e2d0a03bc8e105be0bbc13283392a5e0d9c08b85e90c32083a018c863002e1b3c0188b8705422bf45a18b1f15a636e462382370be21ba403b4031800a005c06580cd01ea281c57e8b43163e2b4c5a582370be237f42b486e917fa0cec93e803081eb0014067c881019b1f3447082df0446559a065c00501060a8457e803d1686348457440838ffe1f344708d19019e389445292970b561e443be88d280b723842f581ab039a370c38488a31d7900164318004803f35a45514005800a022400f8192808f0a84044401f800a0334044400584120012008c0cb054100160088afd000a220c0658ad48023004400280df0c2a007c02d8083008e2d2c07a872b0956044c08bc2ef0bbd044e4428ae881eb016c00880050106007c57486150fd2221416f82ef04ca0ce44b982331f12178c163953301f21c743814047823a011c40a803681070044002801f00b62ba45698d1301a222141778c4c80b7007c1504047823a4b94621401f8022001406f81130d9e011c0668a071686020c5a580f5003e1cac255921b1546182c0cf8d69027a0c344dc882b105a195c870843302c5007e5a58b43140e011c1c680df09c61b3c44487ed0fde12cc7dc805b003e2aec17e83291416062c0638608803f09341278aa30c1606cc0638117061a007a09ec19f1ad2195c27d40f5819a) (ReplayFast.packedGroup 6 0x19fc99d85db1bae465453981d08003000409580790006001403f8ef302023eac431809b006202963018b2f155e021c598407f800a0004001888900fe218c59c864f0b7e01cc0678afd140e20845a18237061a14fc0c38712807f00fc19e407f9102000203cc8630002000c00288890256005c4108881140e2bf459c8b4310e601cc3278237019203040a885bf08a20eec24a85d50e2501be7d58ef28003218c000800300de016c0c0406f800202240c980030f9a01bc00187cd03d201e419e9111187901e63e681e9252e4f3c01440018006000402d807915fa220c56a40798006000402d8821000a222403c8a0716722d0c4398ae9046e00540e38fb9075a0c8c06084fb1e9a175203cc0030002016c03bc883004d016e3e681e900b601be188822280b722bc94b83a3074e107414b800f00e20b4c196816e805301a419c832d00e10006002800110e6180c87d40018006208400288890002281c57e8b3916862b4c11b835500522d2c02d8b8715d223fc03783ad0dd20544a8b85d524e101be0de83b10879016e1aa8237140e22241c689ed24fa247c37482728053000c002803d014a4fc2000c0031042001444480b700022e1c093801504ba43ec4418abd15be2b8403c832f06622eec3a688ff1e9a27b42b482290052175400688b124e213ec2de87f501ba0f1a000c0b7000a005412e8003104222241c6800115e22bcc57a874d24fa00bc37489ed03f61754006927104fa545a000c0b7000a005412e8003104222244808001115622b4a6483f507e62b244f6927d01161d349a9825f0baa31fc4a780768003001448080030f9a07a405b801504ba2084444800100b62b243a68f4d11fe27b42ea92710df2545c32683ab27f60ce461e83a280b7000c3e681e9104201e45dd83310ad2034401488b10fd201bc66a8d0b0172170432682dd04464a5c61f83a280531a34347828b00fe24cc4b18029037e1b4c83085c08003097459d8acb1e9a01e4197833113da36e412f85d5125e253c4d5917700b602f445883ff0e3e000411740bd8cfa1a3c19c9061235d02de0028015000622240528b8704ba208487d8883157a2b7c03c804915b23eac56b40a580061f343ff87ab058a01bc0f48d1919aa096c94b83a3187a0cb416e409d874e0cb418895508117196485140798d120b8c45890bf20163aa43bc80c280030004073405b8c06031c7e984f48017193c301805306b1000e43180050422220402d8003000a08440c9800b000a04dc02a808b252e01e4196816f0f462292045c7d9058a01a416494ba80d30c440d3405b8006002c06980bf023e00140a5814102860844083821522920af2005c00300d2001409b8211011622c444183e5012e220402d88151026003c0a983a307524a5c3d483110015022e0018005029604dc108867d0d06220c02d8097056e0cb4188807997124a5c0b1807080d30014108813700061fa402dc8811106025c67d80f0806f541c0b7400390c6000c00282111112029c01b89df15e22bdc5798fc315ea180c00a8c6310de010444188b1005e0b544f6850f03f608044a7895f05fe08b44198401070101064378c630c061a343478883005e27b40fd80e5001a0b3ca3b40378006029c00282111112005460890fb00b600dc3018069167627b402088b12b7653cc1fb808b0b220c2c1c0854d0576248a020c60313da1a3434788ad1b7201e417a87630082173203cc30b00f20ff407a408b8cb216548cc407984921534a3783bb111901a644480050422000c00a90fb014e016c01b860318223ec40758fb1182202da01bd0fb014e304459e8b450c064d4c01b85c700d244aca7988b1014a1ba41f9927d04e617544a98077a2ee08b2034c6030e561a343748049032e49f412f85d512fa21a493840378f122c64a799549006d016e00282110006005487d80a70fd2016c3f58b3b017a2204441805515c1016e002821100061fa400a90fb014e304459e8b4511021fd43fb80371106015457140378c061e2458c8d1f22563d3493e812100f1000e431805b000a0844444803713be2bdc57986030ebe000c034801500ee220c024802f15d608049828aa880ef1d7c4ef820715da22c46498883005e0f94068820119de2aa2034c005006e08443f48069006e2bdc00282110fd2000c02d8af30ebe180c4ef8889040e2bb42e584ab0e8e08ec554801511060752001c05b000a00dc57b8af30422222455f80031102220c56a801500ee015440a8813001e09140a982b704d60c443d187a9252e076a03bc75f1f62180c4ef820715da12b48a589ef178a00bc101816c800700dc55f800504221fa4001806991062b54440805599f608f419683d3029a0ce41ec8244800700dc57b800504221fcc3f8805b15e61d7c30189df0e4e22241038aed110627bc8a58c9322620b6c0b280e100062f140178451053100de03b805b000a084401b8055019a005403481d9043e4c145fd8429159101a64418adf110201a40458245053a2054148408b813a022c54c406993e6180c56483f3247e01a432c80f5a0ce16fa066c03700b6180c03b800504221d7c7d88c0b019a03ae45895bb22560fdc1fa8591069903363af8fb1002a02de45680698d1e1a3430189ed019901560028211006e016c301807700aa01a44f98b1526d6274445883e507ea35148a480d1068a)))) (q (q (ReplayFast.packedGroup 6 0x273a005c00100162204a2982df079e07945c4814d006d002e000800b014e3044218801515862c5c440815911061ba43f5886f15b22efc1e781e50f6a2e240be815b0bf100560538c1111020004367888911061ba401383cf03ca1ed45c487110e26056c10181608017029c00b8c110d9e00044448b3d168a49f444082a106760f3c0f287b50e221be424a84fc800f0004472800b000e2d4458f8023002a0d1c46e8365047604248748aa3082617240eb847f25b6160c2bb90b30e0a290c7124015968607fc00a40238002102475b8e250002239451380b5004a0dc4050401580021d7c50388e50d9e222416f8023001a2ba400a8fbb0caa08045058f9d09fa4f8c00e8712804b000497688e5079e102475b88a5283a0c5c010ce93171100561b7823b25da43a414692db0b922f64119400b800210c444480170016193416f8e250546001c5038b1f168646ac9f180c9092a05441398967110a0f22005c017000223940058015000e2b4c58f8b43046e00840ff83cf003622940cd87b50dce2aea010c237140e138c367888900462ba47dd800d033619541008a0b1f3a4a3427e826f02ce086c4888fe6801b0034000401d8f6a1c3c08b401596a2220400a401b80020f3c20688a5074605145c4401580465132006c30300d20ce43fc81471711002e00088e50d9e22241028007140e2d4458f8b43010a2c3c2df85c3222a05ac06080590e221ed43dd88a509fa0f3c0ff40079102008c15040058d0a082c36e4003925e0c2c07390e68003218c00080cd00060014048814b020207c405f811f000e029c069814b0c02042c08081f10282002c3ab808702a9002e0698601021617ac0b981430252005c442809702e622147dc815910de193c00580e507021a043f686df002a0c8c06084fb0f721bec49b800c802b10e4419400d87660c8c0fd815f0042147431c400b9f7205cc0c28d7f00161ed466a828500c5002e3898d3709f614fc06e813b015d001e300810b017e00740bb8155043e080419285bb0e2900160008091000600040a0800b06ba03641a38173017e03340a58005023e029c00380d30c9e21bc0678fc70b7e1be401287b503c2221404b841f067e03bca8e8d7f047200fa005c00102e6000c0a080bf019a052c002811f014e001c32780cf1f8e16fc37c84510f6a0c841d583ad012e3174880801b03be00ca003c0d30c9e04a400b8fb902b2050c0a886f910de3f1c2df83ad0df60094228895504524902002c001000603340a58141000a005c0bc835d011a03641a587d70179001600080cd0006024408f81730296193c05f81410286033c1868f9500a63f1c2df80d90216114400287d702aa087c17e847b121e0982002c0bf08a204a407083b3004a0eac1d681e1012e00143898749043e20440cd873d084613243bf40058f6a20443d6828703ce085c10d873f0f060552001c0cd0002002c00181010062026c14d80a48007033400a800102e622240018bf1019e001457880ed15e62bd47a68fc70b7e1d3437c84510059001600080cd002a000c0058005012205cc5978f951532193c2df8fc705a201cc59d8bf106562cf4053888515be107c0038b1501e649b41a28ab1273e085c515872f04b211d40f9831f027d001e32781990b7e19fc2ed8d1f21b6022c3028227000d001606680150006002c0008173111200140488000800b0c340678bf10656029c87f864f1f2a0b440298fc70b7e11442468cf7038e054438985d50332182429d8ab3123601fa001c00b0656033400081730e4e000c5798b2f00e6031c54c82d1000a2c5434f829a8007000400580cd11120244393832b02e6000c57880ed1b06014c5758fd7040e2bb436e80790bb5000e4088173019e0c345f887270656229c00684b304ae09d449b8985110a43fc327807305a216fc0cc815f091a148433e916b1cc606ec001400d8e4e0cac0b98b3310a20b44573800505362c62005c0cd000205cc444800b0c0643fa005c091002a05cc12e800b014e033c0068af3165e2b2459e8b3b0c9e01cc16881990ad23f1c2df828b061624f4442815f007609241ef826309120a54114867f05661cba01dc3bb064207dc7fa837308ee18e2006c0cf014e0c340068af101da01cc2df86f90a7e00b61608042801b0c3406780a721fe071c327807305a201747e385bf001a14fc4d3848d0e261f1c0cc853b149e2b2c1f782250075002e00a809104ba05cc067888521fe193c7e385bf00162bcc57b84510ebe00ba005c17321fe193c2df8885019e2044393825d01220b440058ac9167a2b7c0cc804f162a00b445387270ee6419c030854d0152035c21a82bb0641013e32781990b7e19fc99d919521b6022c106400ba1fe0b4432785bf1f8e01cc7ca8885019e1c9c12e830d009205442468451038e095c12f805d004224b44c789a70016171c073804f159a494c560860902ee2a92027c0eb06622e34027400b92f60c34327800b03322e3426080eb00e9002e32787891632002c05186d881d71ed43e387ad03320a1c16d822503cd00b601681d880c320445d580610221038610183bb0765033600080c382e607fc46595ad13c22f84adf8d7e817b05cc05f8053021502de75e86c480ff2bd458b82d1000901e60c480058c9e16fc2e0867f2676176c6eb8a7321b6139416140038c9e2b5456c8ae305a2) (ReplayFast.packedGroup 6 0x2d0c0038b3910e60004017804106e2040c5038431008a0124587803702122c7c5a581390f6a012c3268eed051a003c1698f130465012e3af823110de3d345e28fc70b7e3c54246868b0a7501265038889009101161b88103140e10c402980cf0c9e2c3c01b8109163e04c45a5886f1e290106003802116722a8c1b2861116a201045a1402f80422d445a1875f000e005c5038001086222240178abb04320752017c00700422d0c0228873005e040c5a8875f15a6005c59c8a07000210c4444837b00362ba47dd8049161e012c0278b1f054a04147a68b4b0f06213402a80570f6a1eec37d81a90e7641dc0078e210172072c16d8e7301a2439a02bc62b0ee620b202ac24d05e23a2487b82a30bf1013e0258ae91f760dec5a88b431672281c30e8177169604e493e81590f72097c83b80b91d8604b402781b101a219346fd86dd087e1b8a027c04b06f6040c218812d10b603446e88dfb06720fec33e816c805f00845a8875f000e005c59c8a07000210c44448873019e01cc32780c10b7e1144442802e808b001c0108b39154618445a88b43002e01065038139018e02ec8bf402190c60082014c21906c60752010c0210052220c0208ae2807f000420491b680430084a298041005100864418020806f03cc02780570e1a024a010c007005200843af803f008200041b884311112276c0228363006d01160ee89db065601144d48ae109561fac0568c6315ae143c4b4804f28fe2b6445882e105aa100a027c61d16d10116081869f02122b640b28ad680832204018403f800e43ea010c029000e00845978a99018e01cc4418adf006300042048a271d6e46dc14e81df007d008600380290002008410c80310812289c75b91b7053a077c440803f82a605340078b8900e21eac2c3806880630d8c6d48d7715190086003875f00520004218888921f600c46088021110606945468ae11f2221bc13e403186de07c403281091106032a014c07700522cf400389fb071a00042188889002e220400d821f03aa2ad2014c03f0052087c0188881006600ec022403f802e00a43af838d000210c44448c0b007e0754552403f800e00c401490fb0ebe0e340818001086222246058881006600ec30186e9005e27b401f820300f601f4346816c807f180c3af80010862222401789ed0402080c55987eb008205640728401116100ee5c480c5000100ce00083cf0305006e00083cf003500c60188032806f36a40174031806e016402a8007006e00ec344803126d62aac5f48a928063001c01b81f100763ccc087838d000210c4444803f15322ac482e80311aed00fe0038037043e07c4799810f071a00042188889009e0154003803703e200ec3418f33021e0e3400a803e80ab00dca1e800703e200dc799821f021e0e3400084311112016402a805d009e2a6202ed14b15562fa458a405995922a2c3e08aa480ab001c01b821f03e200ec4408f33021e00041c6843111120054022803f009f0754544404596761faca95403f97d200042188889156649f412a827d1f2100ee5978ac7152e2fa45574037805200ce003801704ba0004218888924fe220c56f8ae3151a1cd43af802f00633e44157827c8053001c010c001079e220400dc02100363a1c01882451d7a30140148cfb047900c6119827a805b177c2f18367041e09aa014c001079e01ac0a6816f00520b4c05b401b8042000444a8b891936006c0b782d3001d0086000832d06222e240388297022900560008015065a0c4444f8071035206b200ac001018a225400d847f00a9001e00a80070be22c7c000860b1546181c58781d70bd6239413681eb004235c4712889f060a444423640218002075c01088e50e0607fc177400b8016000200ac863002a001c000802d09d207e41368024805b001c00088e503560dc405a8076802b004400a40218002239400e86ab0af602ac38140158042029c003801501fe02c42f88b1719222aaa010c0070bd600840e08025803a01da010c001000e17ac06a81ab03ae01dc000801d1026168467d8170803b000447282691d6e46dc7128032802b00042f580d50356002e025808106f60112003c86300022394003802d006e2d0c0128b4b001613a400a8aa3018e46bc010801c801700dc5a18025169600045a88a07000e00b447284311112005c018830d03fe221443780cf079e09cc4b3800b079213ec84e8150804b00dc0008007004a13a409291d0804b001c012800103fe00ec712889f01d23ada01dc037000e0094000802d002e033c5a1830d15a62d4450388e511120e341e7801b114a1ed401d8abb04024a341908fc50c1100ee000819b025e021467f8aa2806f00440034021800223941e78409016a46dc452836f02460082019c01b123900c600088e505be0994177802306720b1416390b7041e02ca016c0df0409009600082df04ca0bbc01182c520f216c460988d0802b23741b28aa303ae4054245400b800210c444480c1108a0c8c15783c8800f00044728007014e002c5a88b1f16862d2c0128015003a23741b2828d15463bb400781ff0045007600088e503fe0b7c0068023001e0a3432a82011dd6007438a4025940e2b4c00b886f067605645fe80e501c60b846fd400b800e002c00088e5002a0a82011c2df04a1005600083cf0812289c05a91b71ca60dc41b7829d048e)) (q (ReplayFast.packedGroup 5 0x7943f2800d07ae27f411e40139102006c03b401180821f34000831311c6216404c8f272289002e0eb806d1205001e43180030002002c003802f0111001e001800700060004005836f11ca02d40c9400b80060014000800b011205cc061800f821a06d2005c8a70006002c440801b0301002e0028003017e003c00881290016041c06c81ab01b648ec01180248023000c0698107023e042c66080890186052c10a8d1e801f003c0108012801f0004007836f0212000c00780110002042c11d836f0e96022400281070bde32fc77685c925b6008c2558ea28023000c00280108017188c005400f800200b41bd81d711ca00c416f8023001a003c183847108de00ac8884031800600043a5812a805b000c002802d01b204a400b80010e96022400281070336023c00e904b012d00b60018011820e03640f69114800b218c01680110062001401a804b0072012459c8b4300a62c3a024c0050062004401688810073012c000837b007200d418988e300360124122806918264d0c484847119520d5c0e5805f02fe27f4079823f274900b6002802d00970004189879311c631a460987cd013245844fe8caf1f6e32c2016c005006a00b40228088805b004407e8031000a220402482450bc6177c01680fb06ce27f48a240498f9a000440294591e4e3592008c005002200040eb803906f6186414990d30ff100d601a800080230014000827f00a219840088045810a0a22020c0010f9a0c4c471836f051a01044fe800f0b4a4e92020c1cf082611ba018c0050002238c3ff87cd0b11001600180050186004404440058002001400ac863002a00660018018802b000c0098155017e022408f8129002a00a667480d2802b000c04481811102005200cc089110200c40c9401380060224003c8810036064a002c8cd006d000e43180050032000400380031b56233420a88bd0b0e1fa40b988fb186a350410982b5043e019c5988013153500660008007013e000e00380c30032000c0144019800e0014000815722f223340b9881119d60064a68800e800b00040038005005f025400088cd06de0722002c0050053001c00088cd02e600dc061810d110a2b8a002c0070052030c001c0a7000e00bc6088017000223340b98431006e2d740868003110a2b7a001cf950c9e0c340a880031586012c56540038c9e06647e38f9513da0014020890b162e143c0014041873e1cec0ac83b515c100de6a4957d107a1ac2017c00721fe05ca014c007004300040ab81f522f21d2c4668811063204346758783001e160c11a89c8800f218c0108b5116861d7c0038a07000210c4444802f00522aea017c02116a2) (q (ReplayFast.packedGroup 4 0x82002c863001600040028173119a00dc0074005801602fc0a5800502aa001c09480010112014400a811f020e060468180d9110200cc01d80288017218c0018005002205cc00587cd00020f3c0f4809d061d0046001809121fe00440008007002e0014218888911022d0c58f8a07157603dc100864f27c6004c24a838d00861c4a008c003002201bc00890ff000600d4440864f1f5652b2008d0ff0c06001c00b8003006a00149448821111230444408b4315762d2c067830d1dd649f42ea40078002001c00280910f9a004400983cf0812289c01f830f1ca6077c0ba914502ba27f48b881a2802722040894011800e0244002805b001708640134007800600640008dab119a105445e858702e6052c6a082b5009900164318011000e0014009800104fe0144330800b008900460038041000b004c00380050022024458f4011800e004c008801b0002238c0028091007a1f3459c8b4b0c9e04c4a1a8a1f02322c3a00dc011002605cc4958ad3002e05cc0038b39140e022401e801b12722ba417b822b07f20cba008c013000e0094000831311c601440488011167227f432784130266007a012c00700020dbc18988e3002227f42098e9b08d201a4609400b8002238c0054013800e020c0094021803a0c3c2d288031c01003600087cd05be) (ReplayFast.packedGroup 1 0x1200040038003000a008c00e80c3008d001e00280010006030c0954001800a00340ff80010f9a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h26 h42 h58 h59 h61 h64 h117 h122 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u106 := (R u42 Z2117 42)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u117 Z2834 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z860 26),Z3934,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1553,(R u42 Z2234 42)⟩,⟨⟨(R u71 Z301 71),(R u61 (R u57 Z3117 57) 61),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1001,Z4011,Z1001,Z1001⟩,(R (R Z1687 u105 105) u113 113),Z2384⟩,⟨⟨Z526,Z3320,Z526,Z526⟩,⟨Z1186,Z4104,Z1186,Z1186⟩,Z1832,Z2483⟩,⟨⟨(R u70 Z679 70),Z3647,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1421,(R u71 Z2000 71),Z2682⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2859,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z905,Z3953,Z905,Z905⟩,Z1575,Z2266⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u122 Z3202 122),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1051 u69 69),Z4030,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1741 u106 106),Z2408⟩,⟨⟨Z569,Z3382,Z569,Z569⟩,⟨(R (R (R u26 (R Z1291 u25 25) 26) u58 58) u154 154),Z4132,(R (R (R u26 (R Z1291 u25 25) 26) u58 58) u154 154),(R (R (R u26 (R Z1291 u25 25) 26) u58 58) u154 154)⟩,(R (R Z1875 u5 5) u53 53),(R u122 Z2585 122)⟩,⟨⟨(R u71 Z721 71),Z3810,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1476 u89 89) u125 125),Z2042,Z2699⟩⟩,⟨⟨⟨Z141,Z2895,Z141,Z141⟩,⟨Z939,Z3973,Z939,Z939⟩,(R (R Z1612 u64 64) u160 160),Z2317⟩,⟨⟨(R u42 (R u26 Z431 26) 42),(R Z3261 u125 125),(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,⟨(R u70 Z1099 70),Z4065,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1769,Z2427⟩,⟨⟨(R Z604 u5 5),Z3470,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4151,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u6 Z1920 6),(R Z2643 u113 113)⟩,⟨⟨Z760,Z3872,Z760,Z760⟩,Z1496,(R (R (R u42 (R Z2140 u41 41) 42) u58 58) u170 170),Z2770⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u122 (R u121 Z2974 121) 122),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z977 u148 148),Z3991,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1629,Z2345⟩,⟨⟨Z490,Z3304,Z490,Z490⟩,⟨(R u71 Z1146 71),Z4084,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1798,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u6 Z642 6),Z3548,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u26 Z1389 26),Z1952,Z2659⟩,⟨⟨Z792,Z3914,Z792,Z792⟩,(R Z1532 u90 90),(R Z2218 u105 105),Z2792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2838,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,Z3938,Z875,Z875⟩,Z1561,(R u42 Z2238 42)⟩,⟨⟨(R u71 Z309 71),Z3158,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1005,Z4015,Z1005,Z1005⟩,(R u42 Z1698 42),Z2388⟩,⟨⟨Z530,Z3327,Z530,Z530⟩,⟨Z1196,Z4109,Z1196,Z1196⟩,Z1837,Z2487⟩,⟨⟨(R u7 Z691 7),Z3668,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1425 u90 90),Z2005,Z2686⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2875,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z913,Z3959,Z913,Z913⟩,Z1581,(R Z2270 u106 106)⟩,⟨⟨(R u1 Z370 1),(R u61 Z3225 61),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z4035,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1745 u106 106),Z2412⟩,⟨⟨Z575,Z3388,Z575,Z575⟩,⟨(R (R (R u26 Z1295 26) u58 58) u154 154),Z4137,(R (R (R u26 Z1295 26) u58 58) u154 154),(R (R (R u26 Z1295 26) u58 58) u154 154)⟩,Z1883,Z2613⟩,⟨⟨(R u71 Z729 71),Z3818,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1480 u89 89) u125 125),Z2049,(R u117 Z2742 117)⟩⟩,⟨⟨⟨Z164,Z2901,Z164,Z164⟩,⟨Z949,Z3977,Z949,Z949⟩,Z1616,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3292,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,⟨Z1105,Z4070,Z1105,Z1105⟩,Z1775,Z2432⟩,⟨⟨Z612,Z3489,Z612,Z612⟩,⟨(R u26 Z1376 26),Z4156,(R u26 Z1376 26),(R u26 Z1376 26)⟩,(R u6 Z1925 6),Z2647⟩,⟨⟨Z769,Z3900,Z769,Z769⟩,Z1505,Z2188,(R Z2778 u53 53)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u122 Z3089 122),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z983,Z3997,Z983,Z983⟩,Z1635,Z2357⟩,⟨⟨Z501,Z3308,Z501,Z501⟩,⟨(R u71 Z1153 71),Z4089,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1812,Z2467⟩,⟨⟨(R u6 Z650 6),Z3608,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1393,(R u7 Z1968 7),Z2663⟩,⟨⟨(R u65 Z821 65),Z3920,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1536,(R (R Z2222 u105 105) u123 123),Z2806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u117 Z2843 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z895 u90 90),Z3943,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1565,Z2242⟩,⟨⟨(R u71 Z313 71),Z3178,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u117 Z1034 117),Z4020,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1705,Z2393⟩,⟨⟨(R Z550 u140 140),Z3353,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1204,Z4123,Z1204,Z1204⟩,Z1847,(R (R (R Z2562 u49 49) u58 58) u178 178)⟩,⟨⟨(R u7 Z701 7),Z3696,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u61 Z1437 61),Z2019,Z2691⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z2883 u64 64) u184 184),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z3963,Z925,Z925⟩,Z1587,Z2276⟩,⟨⟨(R u65 Z396 65),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1076 6),Z4041,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1751,Z2416⟩,⟨⟨Z579,Z3425,Z579,Z579⟩,⟨(R (R (R Z1345 u25 25) u59 59) u155 155),Z4141,(R (R (R Z1345 u25 25) u59 59) u155 155),(R (R (R Z1345 u25 25) u59 59) u155 155)⟩,(R u117 Z1890 117),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z739,Z3825,Z739,Z739⟩,Z1484,Z2060,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨Z190,Z2905,Z190,Z190⟩,⟨Z957,Z3981,Z957,Z957⟩,Z1620,Z2332⟩,⟨⟨Z474,Z3296,Z474,Z474⟩,⟨(R u7 Z1118 7),Z4075,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1783,Z2437⟩,⟨⟨Z619,Z3501,Z619,Z619⟩,⟨Z1380,Z4164,Z1380,Z1380⟩,(R u70 Z1940 70),Z2651⟩,⟨⟨Z777,Z3904,Z777,Z777⟩,Z1516,(R (R (R Z2194 u41 41) u59 59) u171 171),(R u117 Z2783 117)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u122 Z3093 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z991,Z4001,Z991,Z991⟩,Z1639,Z2365⟩,⟨⟨Z507,Z3312,Z507,Z507⟩,⟨Z1163,Z4094,Z1163,Z1163⟩,(R Z1824 u164 164),Z2473⟩,⟨⟨(R u70 Z664 70),Z3613,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1407,(R u7 Z1977 7),Z2674⟩,⟨⟨Z845,Z3924,Z845,Z845⟩,Z1540,(R u42 Z2226 42),Z2814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u117 Z2847 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z899,Z3949,Z899,Z899⟩,Z1570,Z2256⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u122 Z3197 122),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1041,Z4025,Z1041,Z1041⟩,Z1720,Z2401⟩,⟨⟨Z557,Z3375,Z557,Z557⟩,⟨Z1213,Z4128,Z1213,Z1213⟩,Z1851,(R u122 Z2578 122)⟩,⟨⟨(R Z709 u143 143),Z3750,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1456,Z2033,Z2695⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2889,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z3967,Z931,Z931⟩,Z1601,(R (R Z2298 u41 41) u173 173)⟩,⟨⟨Z421,Z3257,Z421,Z421⟩,⟨(R u70 Z1091 70),Z4046,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1758,Z2421⟩,⟨⟨Z592,Z3443,Z592,Z592⟩,⟨Z1356,Z4146,Z1356,Z1356⟩,Z1905,Z2630⟩,⟨⟨Z751,Z3867,Z751,Z751⟩,(R u26 Z1488 26),(R u42 Z2128 42),Z2765⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2909,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z973 u148 148),Z3987,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1624,(R u42 Z2340 42)⟩,⟨⟨Z481,Z3300,Z481,Z481⟩,⟨(R u7 Z1130 7),Z4080,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1794,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R Z628 u69 69),Z3521,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1385,(R u70 Z1947 70),Z2655⟩,⟨⟨Z786,Z3910,Z786,Z786⟩,(R Z1528 u90 90),Z2203,(R u117 Z2787 117)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3103 u123 123),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z996,Z4007,Z996,Z996⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),(R Z2380 u106 106)⟩,⟨⟨Z516,Z3316,Z516,Z516⟩,⟨Z1176,Z4099,Z1176,Z1176⟩,Z1828,Z2478⟩,⟨⟨(R u70 Z673 70),Z3641,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1411,(R u71 Z1993 71),Z2678⟩,⟨⟨Z852,Z3928,Z852,Z852⟩,Z1545,Z2230,(R Z2829 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u117 Z2835 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u26 Z863 26),Z3935,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1555,(R u42 Z2235 42)⟩,⟨⟨(R u71 Z302 71),(R u61 (R u57 Z3118 57) 61),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1002,Z4012,Z1002,Z1002⟩,Z1693,Z2385⟩,⟨⟨Z527,Z3321,Z527,Z527⟩,⟨Z1190,Z4105,Z1190,Z1190⟩,Z1833,Z2484⟩,⟨⟨Z682,Z3651,Z682,Z682⟩,(R Z1422 u90 90),(R u71 Z2002 71),Z2683⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2862,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z907,Z3954,Z907,Z907⟩,Z1576,Z2267⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u122 Z3203 122),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1057,Z4031,Z1057,Z1057⟩,Z1742,Z2409⟩,⟨⟨Z570,Z3384,Z570,Z570⟩,⟨(R (R (R u26 (R Z1292 u25 25) 26) u58 58) u154 154),Z4133,(R (R (R u26 (R Z1292 u25 25) 26) u58 58) u154 154),(R (R (R u26 (R Z1292 u25 25) 26) u58 58) u154 154)⟩,(R (R Z1876 u5 5) u53 53),(R u122 Z2587 122)⟩,⟨⟨(R u71 Z723 71),Z3811,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1477 u89 89) u125 125),Z2043,(R u117 Z2729 117)⟩⟩,⟨⟨⟨Z161,Z2896,Z161,Z161⟩,⟨Z942,Z3974,Z942,Z942⟩,(R (R Z1613 u64 64) u160 160),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u26 Z433 26),(R Z3262 u123 123),(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u70 Z1100 70),Z4067,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1772,Z2429⟩,⟨⟨Z607,Z3471,Z607,Z607⟩,⟨(R Z1373 u123 123),Z4152,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1921 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z761,Z3896,Z761,Z761⟩,Z1497,(R (R (R u42 (R Z2141 u41 41) 42) u58 58) u170 170),Z2771⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u122 (R u121 Z2977 121) 122),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z979,Z3992,Z979,Z979⟩,Z1632,(R u42 Z2346 42)⟩,⟨⟨Z493,Z3305,Z493,Z493⟩,⟨(R u71 Z1148 71),Z4086,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1799,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u6 Z644 6),Z3550,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u26 Z1390 26),Z1958,Z2660⟩,⟨⟨(R u1 Z795 1),Z3915,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1533 u90 90),(R (R Z2219 u105 105) u123 123),Z2793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2839,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z878,Z3940,Z878,Z878⟩,Z1562,(R u42 Z2239 42)⟩,⟨⟨(R u71 Z310 71),(R u61 Z3166 61),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4017,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1699,Z2389⟩,⟨⟨Z532,Z3328,Z532,Z532⟩,⟨Z1198,Z4110,Z1198,Z1198⟩,Z1839,Z2541⟩,⟨⟨(R u7 Z694 7),Z3670,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1427 u90 90),Z2011,Z2687⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z2880 u64 64) u184 184),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z916,Z3960,Z916,Z916⟩,Z1584,(R Z2272 u106 106)⟩,⟨⟨(R u1 Z373 1),(R u61 Z3226 61),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1071 6),Z4038,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1746,Z2413⟩,⟨⟨Z576,Z3390,Z576,Z576⟩,⟨Z1322,Z4138,Z1322,Z1322⟩,(R u117 Z1884 117),(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨(R u71 Z730 71),Z3820,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1481,Z2051,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨Z187,Z2902,Z187,Z187⟩,⟨Z950,Z3978,Z950,Z950⟩,Z1617,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z448,Z3293,Z448,Z448⟩,⟨Z1110,Z4071,Z1110,Z1110⟩,Z1777,Z2433⟩,⟨⟨Z613,Z3491,Z613,Z613⟩,⟨(R u26 Z1377 26),Z4157,(R u26 Z1377 26),(R u26 Z1377 26)⟩,(R Z1926 u166 166),Z2648⟩,⟨⟨Z771,Z3901,Z771,Z771⟩,Z1509,(R (R (R Z2191 u41 41) u59 59) u171 171),(R u117 Z2780 117)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u122 Z3090 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z984,Z3998,Z984,Z984⟩,Z1636,Z2358⟩,⟨⟨Z503,Z3309,Z503,Z503⟩,⟨(R u71 Z1155 71),Z4090,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1820 u164 164),Z2469⟩,⟨⟨(R u6 Z651 6),Z3610,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1394,(R u7 Z1971 7),Z2664⟩,⟨⟨(R u65 Z824 65),Z3921,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1537,Z2223,Z2811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u117 Z2844 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z896 u90 90),Z3944,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1566,Z2243⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1035,Z4022,Z1035,Z1035⟩,(R u42 Z1707 42),Z2394⟩,⟨⟨(R Z551 u140 140),Z3355,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1207,Z4124,Z1207,Z1207⟩,Z1848,(R (R (R Z2563 u49 49) u58 58) u178 178)⟩,⟨⟨(R u7 Z703 7),Z3743,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u61 Z1438 61),Z2022,Z2692⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z2884 u64 64) u184 184),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z3964,Z926,Z926⟩,Z1589,(R u61 Z2279 61)⟩,⟨⟨(R u65 Z399 65),Z3245,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1077 6),Z4042,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1752,Z2418⟩,⟨⟨Z580,Z3427,Z580,Z580⟩,⟨(R (R (R Z1346 u25 25) u59 59) u155 155),Z4143,(R (R (R Z1346 u25 25) u59 59) u155 155),(R (R (R Z1346 u25 25) u59 59) u155 155)⟩,(R u117 Z1892 117),(R (R (R Z2620 u49 49) u59 59) u179 179)⟩,⟨⟨Z745,Z3854,Z745,Z745⟩,Z1485,Z2061,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2906,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z958,Z3982,Z958,Z958⟩,Z1621,(R u42 Z2334 42)⟩,⟨⟨Z477,Z3297,Z477,Z477⟩,⟨(R u7 Z1120 7),Z4076,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1784,Z2439⟩,⟨⟨Z622,Z3505,Z622,Z622⟩,⟨Z1381,Z4165,Z1381,Z1381⟩,(R u70 Z1941 70),Z2652⟩,⟨⟨Z778,Z3905,Z778,Z778⟩,Z1517,(R (R Z2195 u59 59) u171 171),(R u117 Z2784 117)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u122 Z3094 122),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z992,Z4002,Z992,Z992⟩,Z1640,Z2369⟩,⟨⟨Z510,Z3313,Z510,Z510⟩,⟨Z1170,Z4095,Z1170,Z1170⟩,(R Z1825 u164 164),Z2475⟩,⟨⟨(R u70 Z667 70),Z3632,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1408,(R u7 Z1978 7),Z2675⟩,⟨⟨(R u26 Z847 26),Z3925,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1541,(R u42 Z2227 42),Z2815⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2849,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z900,Z3950,Z900,Z900⟩,Z1571,Z2257⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3198,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u117 Z1043 117),Z4026,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1722,Z2404⟩,⟨⟨Z559,Z3376,Z559,Z559⟩,⟨Z1214,Z4129,Z1214,Z1214⟩,Z1852,Z2579⟩,⟨⟨(R u71 Z714 71),Z3754,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1457,Z2034,Z2696⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2890,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z933,Z3968,Z933,Z933⟩,(R (R Z1609 u64 64) u160 160),Z2304⟩,⟨⟨(R u26 Z424 26),(R (R Z3258 u123 123) u125 125),(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u70 Z1093 70),Z4047,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1760,Z2422⟩,⟨⟨Z593,Z3445,Z593,Z593⟩,⟨Z1365,Z4147,Z1365,Z1365⟩,(R u6 Z1909 6),Z2639⟩,⟨⟨Z752,Z3868,Z752,Z752⟩,(R u26 Z1492 26),(R u42 Z2132 42),Z2766⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2910,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z974 u148 148),Z3988,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1626,(R u42 Z2341 42)⟩,⟨⟨Z484,Z3301,Z484,Z484⟩,⟨(R u71 Z1139 71),Z4081,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1795,(R Z2457 u176 176)⟩,⟨⟨Z633,Z3524,Z633,Z633⟩,(R u26 Z1386 26),(R u70 Z1949 70),Z2656⟩,⟨⟨Z787,Z3911,Z787,Z787⟩,(R Z1529 u90 90),Z2205,(R u117 Z2788 117)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u61 (R u57 Z3106 57) 61),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z998,Z4008,Z998,Z998⟩,(R u65 Z1670 65),(R Z2381 u106 106)⟩,⟨⟨Z519,Z3317,Z519,Z519⟩,⟨Z1178,Z4100,Z1178,Z1178⟩,Z1829,Z2479⟩,⟨⟨(R u70 Z674 70),Z3642,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1418,(R u71 Z1994 71),Z2679⟩,⟨⟨(R u26 Z854 26),Z3931,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1546,Z2231,(R Z2830 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u117 Z2836 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z868,Z3936,Z868,Z868⟩,Z1558,(R u42 Z2236 42)⟩,⟨⟨(R u71 Z303 71),(R u61 (R u57 Z3124 57) 61),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1003,Z4013,Z1003,Z1003⟩,(R u42 Z1695 42),Z2386⟩,⟨⟨Z528,Z3322,Z528,Z528⟩,⟨Z1191,Z4106,Z1191,Z1191⟩,Z1834,Z2485⟩,⟨⟨Z686,Z3661,Z686,Z686⟩,(R Z1423 u90 90),(R u71 Z2003 71),Z2684⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2863,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z909,Z3955,Z909,Z909⟩,Z1578,Z2268⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3208 u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1060 6),Z4033,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1743 u106 106),Z2410⟩,⟨⟨Z572,Z3385,Z572,Z572⟩,⟨(R (R (R u26 (R Z1293 u25 25) 26) u58 58) u154 154),Z4134,(R (R (R u26 (R Z1293 u25 25) 26) u58 58) u154 154),(R (R (R u26 (R Z1293 u25 25) 26) u58 58) u154 154)⟩,Z1879,(R Z2590 u113 113)⟩,⟨⟨(R u71 Z726 71),Z3816,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1478 u125 125),Z2045,(R u117 Z2730 117)⟩⟩,⟨⟨⟨Z162,Z2897,Z162,Z162⟩,⟨Z945,Z3975,Z945,Z945⟩,Z1614,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u42 Z434 42),(R (R Z3263 u123 123) u125 125),(R u42 Z434 42),(R u42 Z434 42)⟩,⟨(R u70 Z1102 70),Z4068,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1773,Z2430⟩,⟨⟨Z609,Z3472,Z609,Z609⟩,⟨(R (R Z1374 u89 89) u123 123),Z4154,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u6 Z1923 6),(R Z2645 u123 123)⟩,⟨⟨Z766,Z3897,Z766,Z766⟩,(R u26 Z1499 26),(R (R (R u42 Z2143 42) u58 58) u170 170),(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u122 (R (R Z2998 u90 90) u106 106) 122),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z981,Z3995,Z981,Z981⟩,Z1633,(R u42 Z2348 42)⟩,⟨⟨Z495,Z3306,Z495,Z495⟩,⟨(R u71 Z1150 71),Z4087,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1800,Z2462⟩,⟨⟨(R u6 Z647 6),Z3602,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u26 Z1391 26),(R u7 Z1965 7),Z2661⟩,⟨⟨(R u1 Z798 1),Z3916,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1534,(R (R Z2220 u105 105) u123 123),Z2794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2840,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,Z3941,Z884,Z884⟩,Z1563,Z2240⟩,⟨⟨(R u71 Z311 71),(R u61 Z3167 61),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4018,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u42 Z1701 42),Z2390⟩,⟨⟨Z534,Z3351,Z534,Z534⟩,⟨Z1200,Z4111,Z1200,Z1200⟩,Z1842,Z2557⟩,⟨⟨(R u7 Z695 7),Z3689,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1428,Z2016,Z2689⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z2881 u64 64) u184 184),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z919,Z3961,Z919,Z919⟩,Z1585,(R Z2273 u106 106)⟩,⟨⟨(R u1 Z379 1),(R u61 Z3227 61),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1073 6),Z4039,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1748,Z2414⟩,⟨⟨Z577,Z3422,Z577,Z577⟩,⟨Z1339,Z4139,Z1339,Z1339⟩,(R u117 Z1886 117),(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨(R u71 Z732 71),Z3823,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u26 Z1482 26),Z2054,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨Z188,Z2903,Z188,Z188⟩,⟨Z951,Z3979,Z951,Z951⟩,Z1618,Z2329⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3294,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,⟨(R u7 Z1113 7),Z4073,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1778,Z2434⟩,⟨⟨Z616,Z3498,Z616,Z616⟩,⟨(R u26 Z1378 26),Z4162,(R u26 Z1378 26),(R u26 Z1378 26)⟩,(R u70 Z1935 70),Z2649⟩,⟨⟨Z772,Z3902,Z772,Z772⟩,Z1510,(R (R Z2192 u41 41) u171 171),(R u117 Z2781 117)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u122 Z3091 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z986,Z3999,Z986,Z986⟩,Z1637,Z2359⟩,⟨⟨Z504,Z3310,Z504,Z504⟩,⟨(R u71 Z1156 71),Z4092,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1821 u164 164),Z2470⟩,⟨⟨(R u6 Z653 6),Z3611,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1395,(R u7 Z1973 7),Z2665⟩,⟨⟨(R u65 Z830 65),Z3922,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1538,(R u42 Z2224 42),Z2812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u117 Z2845 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z897 u90 90),Z3945,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1567,Z2254⟩,⟨⟨Z315,(R u122 Z3195 122),Z315,Z315⟩,⟨(R u117 Z1037 117),Z4023,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u42 Z1710 42),Z2395⟩,⟨⟨(R Z552 u140 140),Z3372,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1210,Z4125,Z1210,Z1210⟩,Z1849,(R (R (R Z2565 u49 49) u58 58) u178 178)⟩,⟨⟨(R u7 Z704 7),Z3746,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u61 Z1443 61),Z2025,Z2693⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z2885 u64 64) u184 184),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z3965,Z928,Z928⟩,Z1590,(R u61 Z2284 61)⟩,⟨⟨(R u65 Z405 65),Z3246,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1086 70),Z4044,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1754,Z2419⟩,⟨⟨Z586,Z3430,Z586,Z586⟩,⟨(R (R Z1347 u59 59) u155 155),Z4144,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,(R u117 Z1895 117),Z2626⟩,⟨⟨Z746,Z3865,Z746,Z746⟩,(R u26 Z1486 26),Z2062,Z2753⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2907,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z963,Z3985,Z963,Z963⟩,Z1622,(R u42 Z2335 42)⟩,⟨⟨Z478,Z3298,Z478,Z478⟩,⟨(R u7 Z1127 7),Z4077,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1786,Z2444⟩,⟨⟨Z625,Z3517,Z625,Z625⟩,⟨Z1382,Z4166,Z1382,Z1382⟩,(R u70 Z1944 70),Z2653⟩,⟨⟨Z781,Z3906,Z781,Z781⟩,Z1522,(R (R (R Z2196 u41 41) u59 59) u171 171),(R u117 Z2785 117)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3095,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z994,Z4003,Z994,Z994⟩,(R u1 Z1644 1),Z2371⟩,⟨⟨Z512,Z3314,Z512,Z512⟩,⟨Z1172,Z4096,Z1172,Z1172⟩,Z1826,Z2476⟩,⟨⟨(R u70 Z668 70),Z3633,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1409,(R u71 Z1988 71),Z2676⟩,⟨⟨Z849,Z3926,Z849,Z849⟩,Z1543,Z2228,Z2823⟩⟩⟩,⟨⟨⟨⟨Z35,Z2850,Z35,Z35⟩,⟨Z902,Z3951,Z902,Z902⟩,Z1572,Z2258⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3200,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u117 Z1045 117),Z4028,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1725,Z2406⟩,⟨⟨Z560,Z3378,Z560,Z560⟩,⟨(R u26 Z1283 26),Z4130,(R u26 Z1283 26),(R u26 Z1283 26)⟩,Z1863,(R u122 Z2581 122)⟩,⟨⟨(R u71 Z717 71),Z3756,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1462,Z2038,Z2697⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2891,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z3971,Z935,Z935⟩,(R (R Z1610 u64 64) u160 160),Z2306⟩,⟨⟨(R u42 Z425 42),(R (R Z3259 u123 123) u125 125),(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u70 Z1095 70),Z4063,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1763,Z2424⟩,⟨⟨(R Z601 u5 5),Z3446,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4149,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u6 Z1912 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z755,Z3870,Z755,Z755⟩,(R u26 Z1493 26),(R u42 Z2135 42),Z2767⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2911,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z975 u148 148),Z3989,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1627,(R u42 Z2342 42)⟩,⟨⟨Z486,Z3302,Z486,Z486⟩,⟨(R u71 Z1142 71),Z4082,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1796,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u6 Z635 6),Z3545,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u26 Z1387 26),(R u70 Z1950 70),Z2657⟩,⟨⟨Z789,Z3912,Z789,Z789⟩,(R Z1530 u90 90),Z2214,Z2790⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u61 (R u57 Z3111 57) 61),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z999,Z4009,Z999,Z999⟩,(R u65 Z1673 65),Z2382⟩,⟨⟨Z521,Z3318,Z521,Z521⟩,⟨Z1181,Z4101,Z1181,Z1181⟩,Z1830,Z2480⟩,⟨⟨(R u70 Z676 70),Z3644,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1419,(R u71 Z1997 71),Z2680⟩,⟨⟨(R u26 Z856 26),Z3932,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1547,Z2232,(R Z2832 u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2837,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z872,Z3937,Z872,Z872⟩,Z1560,(R u42 Z2237 42)⟩,⟨⟨(R u71 Z308 71),(R u61 (R Z3129 u53 53) 61),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1004,Z4014,Z1004,Z1004⟩,Z1696,Z2387⟩,⟨⟨Z529,Z3323,Z529,Z529⟩,⟨Z1194,Z4107,Z1194,Z1194⟩,Z1835,Z2486⟩,⟨⟨(R u7 Z688 7),Z3663,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1424 u90 90),(R u71 Z2004 71),Z2685⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2869,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z911,Z3956,Z911,Z911⟩,Z1579,Z2269⟩,⟨⟨Z368,Z3211,Z368,Z368⟩,⟨(R u6 Z1063 6),Z4034,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1744 u106 106),Z2411⟩,⟨⟨Z574,Z3386,Z574,Z574⟩,⟨(R (R (R u26 (R Z1294 u25 25) 26) u58 58) u154 154),Z4136,(R (R (R u26 (R Z1294 u25 25) 26) u58 58) u154 154),(R (R (R u26 (R Z1294 u25 25) 26) u58 58) u154 154)⟩,(R u117 Z1881 117),Z2594⟩,⟨⟨(R u71 Z727 71),Z3817,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1479 u89 89) u125 125),Z2048,(R u117 Z2736 117)⟩⟩,⟨⟨⟨Z163,Z2900,Z163,Z163⟩,⟨Z947,Z3976,Z947,Z947⟩,Z1615,(R Z2326 u125 125)⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3291,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,⟨(R u70 Z1103 70),Z4069,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1774,Z2431⟩,⟨⟨Z610,Z3488,Z610,Z610⟩,⟨Z1375,Z4155,Z1375,Z1375⟩,(R u6 Z1924 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z768,Z3898,Z768,Z768⟩,(R u26 Z1500 26),Z2170,(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3052,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z982,Z3996,Z982,Z982⟩,Z1634,Z2353⟩,⟨⟨Z496,Z3307,Z496,Z496⟩,⟨(R u71 Z1152 71),Z4088,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1804,Z2464⟩,⟨⟨(R u6 Z648 6),Z3603,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1392,(R u7 Z1967 7),Z2662⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z3919,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1535,(R Z2221 u123 123),Z2805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2841,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z892 u90 90),Z3942,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1564,Z2241⟩,⟨⟨(R u71 Z312 71),(R u61 Z3168 61),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1032,Z4019,Z1032,Z1032⟩,(R u42 Z1704 42),Z2392⟩,⟨⟨Z537,Z3352,Z537,Z537⟩,⟨Z1202,Z4112,Z1202,Z1202⟩,Z1846,Z2560⟩,⟨⟨(R u7 Z697 7),Z3690,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u61 Z1432 61),Z2017,Z2690⟩⟩,⟨⟨⟨Z88,(R Z2882 u184 184),Z88,Z88⟩,⟨Z921,Z3962,Z921,Z921⟩,Z1586,(R Z2275 u106 106)⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3231,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨(R u6 Z1074 6),Z4040,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1749,Z2415⟩,⟨⟨Z578,Z3424,Z578,Z578⟩,⟨(R (R (R Z1344 u25 25) u59 59) u155 155),Z4140,(R (R (R Z1344 u25 25) u59 59) u155 155),(R (R (R Z1344 u25 25) u59 59) u155 155)⟩,Z1889,(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨Z735,Z3824,Z735,Z735⟩,Z1483,Z2059,(R (R u117 Z2750 117) u125 125)⟩⟩,⟨⟨⟨Z189,Z2904,Z189,Z189⟩,⟨Z952,Z3980,Z952,Z952⟩,Z1619,(R u42 Z2330 42)⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3295,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,⟨(R u7 Z1116 7),Z4074,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1780,Z2435⟩,⟨⟨Z618,Z3500,Z618,Z618⟩,⟨(R u26 Z1379 26),Z4163,(R u26 Z1379 26),(R u26 Z1379 26)⟩,(R u70 Z1938 70),Z2650⟩,⟨⟨Z775,Z3903,Z775,Z775⟩,Z1511,(R (R (R Z2193 u41 41) u59 59) u171 171),(R u117 Z2782 117)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u122 Z3092 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z990,Z4000,Z990,Z990⟩,Z1638,Z2363⟩,⟨⟨Z506,Z3311,Z506,Z506⟩,⟨Z1158,Z4093,Z1158,Z1158⟩,(R Z1823 u164 164),Z2471⟩,⟨⟨(R u70 Z661 70),Z3612,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1406,(R u7 Z1976 7),Z2667⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3923,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1539,(R u42 Z2225 42),Z2813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u117 Z2846 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z3946,Z898,Z898⟩,Z1569,Z2255⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u122 Z3196 122),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u117 Z1039 117),Z4024,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1716,Z2399⟩,⟨⟨(R Z553 u140 140),Z3373,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1212,Z4126,Z1212,Z1212⟩,Z1850,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u7 Z706 7),Z3749,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1449 u25 25) u157 157),Z2028,Z2694⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2888,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z929,Z3966,Z929,Z929⟩,Z1595,(R u61 Z2286 61)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3247,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1089 70),Z4045,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1757,Z2420⟩,⟨⟨Z587,Z3441,Z587,Z587⟩,⟨Z1353,Z4145,Z1353,Z1353⟩,(R Z1900 u69 69),Z2627⟩,⟨⟨Z749,Z3866,Z749,Z749⟩,(R u26 Z1487 26),Z2063,Z2764⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2908,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z972 u148 148),Z3986,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1623,(R u42 Z2336 42)⟩,⟨⟨Z480,Z3299,Z480,Z480⟩,⟨(R u7 Z1129 7),Z4078,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1789,Z2450⟩,⟨⟨(R Z627 u69 69),Z3519,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1384,Z4167,Z1384,Z1384⟩,(R u70 Z1946 70),Z2654⟩,⟨⟨Z784,Z3909,Z784,Z784⟩,Z1523,Z2201,(R u117 Z2786 117)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3096,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z995,Z4004,Z995,Z995⟩,(R u1 Z1647 1),(R Z2377 u106 106)⟩,⟨⟨Z513,Z3315,Z513,Z513⟩,⟨Z1174,Z4098,Z1174,Z1174⟩,Z1827,Z2477⟩,⟨⟨(R u70 Z670 70),Z3635,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1410,(R u71 Z1991 71),Z2677⟩,⟨⟨(R u26 Z850 26),Z3927,(R u26 Z850 26),(R u26 Z850 26)⟩,Z1544,Z2229,Z2824⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2857,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z903,Z3952,Z903,Z903⟩,Z1573,Z2259⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u122 Z3201 122),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u117 Z1048 117),Z4029,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1731,Z2407⟩,⟨⟨Z563,Z3380,Z563,Z563⟩,⟨(R u26 Z1286 26),Z4131,(R u26 Z1286 26),(R u26 Z1286 26)⟩,(R Z1874 u5 5),(R u122 Z2582 122)⟩,⟨⟨(R u71 Z720 71),Z3757,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1468,Z2039,Z2698⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2893,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,Z3972,Z937,Z937⟩,(R (R Z1611 u64 64) u160 160),Z2311⟩,⟨⟨(R u42 Z428 42),(R (R Z3260 u123 123) u125 125),(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u70 Z1097 70),Z4064,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1768,Z2425⟩,⟨⟨(R Z602 u5 5),Z3469,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4150,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u6 Z1918 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z758,Z3871,Z758,Z758⟩,(R u26 Z1494 26),(R (R (R u42 (R Z2138 u41 41) 42) u58 58) u170 170),Z2768⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u122 (R u121 Z2973 121) 122),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z976 u148 148),Z3990,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1628,Z2343⟩,⟨⟨Z487,Z3303,Z487,Z487⟩,⟨(R u71 Z1144 71),Z4083,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1797,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u6 Z638 6),Z3546,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u26 Z1388 26),(R u70 Z1951 70),Z2658⟩,⟨⟨Z790,Z3913,Z790,Z790⟩,Z1531,(R (R Z2217 u105 105) u123 123),Z2791⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u61 (R u57 Z3112 57) 61),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1000,Z4010,Z1000,Z1000⟩,(R u65 Z1679 65),Z2383⟩,⟨⟨Z522,Z3319,Z522,Z522⟩,⟨Z1184,Z4103,Z1184,Z1184⟩,Z1831,Z2482⟩,⟨⟨(R u70 Z677 70),Z3645,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1420,(R u71 Z1999 71),Z2681⟩,⟨⟨Z858,Z3933,Z858,Z858⟩,Z1552,Z2233,(R u117 Z2833 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
