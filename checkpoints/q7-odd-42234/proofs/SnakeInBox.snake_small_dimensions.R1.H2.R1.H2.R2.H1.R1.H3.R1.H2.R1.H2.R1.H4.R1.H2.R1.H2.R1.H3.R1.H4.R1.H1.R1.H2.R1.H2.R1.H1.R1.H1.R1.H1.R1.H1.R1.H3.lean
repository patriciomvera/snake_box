import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1835613 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 132504104607919) (lf 139654889193596) (lf 132504104607919) (lf 132504104607919)) (lf 128107668906181) (lf 15369789603)) (node (node (lf 120407194837147) (lf 3178833) (lf 120407194837147) (lf 120407194837147)) (lf 106115288719529) (lf 62128917192781) (lf 16175145189)) (node (node (lf 12013854883) (lf 1736788) (lf 12013854883) (lf 12013854883)) (lf 9298010295745849426076) (lf 53332287348809) (lf 9298240007367613317292)) (node (node (lf 32438747504683) (lf 116561118134336) (lf 32438747504683) (lf 32438747504683)) (lf 14161584323) (lf 9298167940976811278492) (lf 843831))) (node (node (node (lf 1695903) (lf 3195163) (lf 1695903) (lf 1695903)) (lf 12282388627) (lf 129206509478091) (lf 130307497681093)) (node (node (lf 4093911069) (lf 3408225) (lf 4093911069) (lf 4093911069)) (lf 105016045559963) (lf 1080987069898653896) (lf 131407546245347)) (node (node (lf 99517413499043) (lf 117659019165736) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405471) (lf 1558297154291458122) (lf 132507192058031)) (node (node (lf 129205167022243) (lf 128656283091016) (lf 129205167022243) (lf 129205167022243)) (lf 11953940561512800755778) (lf 123710025195727) (lf 1711436585126035516))) (node (node (node (lf 1220629) (lf 3375413) (lf 1220629) (lf 1220629)) (lf 101716973625493) (lf 7315529805) (lf 131407277777095)) (node (node (lf 10805829787) (lf 3342701) (lf 10805829787) (lf 10805829787)) (lf 35738222026781) (lf 12544200349672429617172) (lf 62129722712165)) (node (node (lf 127004935774371) (lf 123157382692916) (lf 127004935774371) (lf 127004935774371)) (lf 9371810785588751548574) (lf 999919527894007962) (lf 62129856946257)) (node (node (lf 15906218155) (lf 126458199326806) (lf 15906218155) (lf 15906218155)) (lf 1630279) (lf 8265145767599913156766) (lf 140203773386943))) (node (node (node (lf 1252047977422446610) (lf 3408193) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 105015642841239) (lf 6375989323) (lf 62129454243881)) (node (node (lf 123705863954589) (lf 3473789) (lf 123705863954589) (lf 123705863954589)) (lf 103916399665325) (lf 119311441748167) (lf 130307900350669)) (node (node (lf 101716168335525) (lf 128655075131446) (lf 101716168335525) (lf 101716168335525)) (lf 141300197744801) (lf 123709890977949) (lf 141303419347153)) (node (node (lf 11745452199) (lf 138553498501216) (lf 11745452199) (lf 11745452199)) (lf 1035945575865450695) (lf 141302345490641) (lf 17249050865)))) (node (node (node (node (lf 1597603) (lf 3178765) (lf 1597603) (lf 1597603)) (lf 132504104607913) (lf 7969930299079227113608) (lf 15772442819)) (node (node (lf 102815008776339) (lf 3424597) (lf 102815008776339) (lf 102815008776339)) (lf 12953526453) (lf 114912858317001) (lf 15638241449)) (node (node (lf 8338730055520019054755) (lf 1867876) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356244527) (lf 14564384981) (lf 62129856929871)) (node (node (lf 58827831861283) (lf 125357211287616) (lf 58827831861283) (lf 58827831861283)) (lf 15235342531) (lf 53332690034767) (lf 17248755897))) (node (node (node (lf 1543675923) (lf 3277089) (lf 1543675923) (lf 1543675923)) (lf 1482805) (lf 120410416439491) (lf 130307766132901)) (node (node (lf 12684861595) (lf 3514795) (lf 12684861595) (lf 12684861595)) (lf 105015911276715) (lf 14295916691) (lf 130307900334251)) (node (node (lf 125905692598437) (lf 126455112319016) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117047) (lf 122610379350219) (lf 131407411994831)) (node (node (lf 1053944579064422562) (lf 117661971955796) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 117111747289283) (lf 140202833862871) (lf 141304224522429))) (node (node (node (lf 1243039678521843730) (lf 3506485) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 828761849185206420) (lf 13758980293) (lf 127008828350631)) (node (node (lf 10671579287) (lf 3441009) (lf 10671579287) (lf 10671579287)) (lf 68723570860085) (lf 121510599237829) (lf 68726792478821)) (node (node (lf 100617059360931) (lf 131953475846196) (lf 100617059360931) (lf 100617059360931)) (lf 1581121) (lf 53332555816989) (lf 13577312605488510795824)) (node (node (lf 12684992677) (lf 139652339056726) (lf 12684992677) (lf 12684992677)) (lf 118210990497987) (lf 1843297) (lf 1153061708313116862))) (node (node (node (lf 118209782210711) (lf 3522881) (lf 118209782210711) (lf 118209782210711)) (lf 855785096552530070) (lf 16040730831) (lf 57731139051561)) (node (node (lf 123156108132508) (lf 3383707) (lf 123156108132508) (lf 123156108132508)) (lf 139100906021021) (lf 122609976631495) (lf 139104396091621)) (node (node (lf 128105521160359) (lf 105565599039546) (lf 128105521160359) (lf 128105521160359)) (lf 141300197728433) (lf 139103053766861) (lf 8892402629997261095088)) (node (node (lf 16040452263) (lf 131956697071716) (lf 16040452263) (lf 16040452263)) (lf 99135754527527676485877828) (lf 141302345474265) (lf 141304224555201)))) (node (node (node (node (lf 147339658756124) (lf 3326221) (lf 147339658756124) (lf 147339658756124)) (lf 1080969475564880040) (lf 8560262142083443753096) (lf 1603340847951945796)) (node (node (lf 837756402579759250) (lf 3408215) (lf 837756402579759250) (lf 837756402579759250)) (lf 1531963) (lf 132506252353743) (lf 15638012073)) (node (node (lf 55528894275619) (lf 2064508) (lf 55528894275619) (lf 55528894275619)) (lf 69823350956087) (lf 15101272277) (lf 69826572574767)) (node (node (lf 102816082665643) (lf 138551351017536) (lf 102816082665643) (lf 102816082665643)) (lf 1613893) (lf 69825498701911) (lf 17181638840))) (node (node (node (lf 12013707411) (lf 3162407) (lf 12013707411) (lf 12013707411)) (lf 1387141674136010772) (lf 981897982156300482) (lf 1062977070778040484)) (node (node (lf 14832378013) (lf 3457381) (lf 14832378013) (lf 14832378013)) (lf 855787295844221098) (lf 14698569923) (lf 131407411765419)) (node (node (lf 1026915284316102818) (lf 139649252048936) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 105015911309471) (lf 122610245066955) (lf 140203773452495)) (node (node (lf 7315234859) (lf 126458065109076) (lf 7315234859) (lf 7315234859)) (lf 125907840344261) (lf 122610245099727) (lf 140754468700348))) (node (node (node (lf 117110136348821) (lf 3473719) (lf 117110136348821) (lf 117110136348821)) (lf 11437260579666835849238) (lf 14832771277) (lf 1044962122311188646)) (node (node (lf 14966579351) (lf 3252619) (lf 14966579351) (lf 14966579351)) (lf 68723839311917) (lf 990910679573217476) (lf 68727060930605)) (node (node (lf 819750800968704162) (lf 105565330604086) (lf 819750800968704162) (lf 819750800968704162)) (lf 106115691421881) (lf 53332555767837) (lf 141303419363565)) (node (node (lf 1433647) (lf 128657491050586) (lf 1433647) (lf 1433647)) (lf 127008023060679) (lf 12986944728738600517664) (lf 141304359002337))) (node (node (node (lf 117659959279767) (lf 3342661) (lf 117659959279767) (lf 117659959279767)) (lf 1515577) (lf 14966972615) (lf 128108608659657)) (node (node (lf 1335331) (lf 3506559) (lf 1335331) (lf 1335331)) (lf 139101174472877) (lf 999917878962176198) (lf 139104396091565)) (node (node (lf 128105521160357) (lf 123157785346106) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933595545776) (lf 123709890928797) (lf 1859795)) (node (node (lf 62126769446959) (lf 131956831289446) (lf 62126769446959) (lf 62126769446959)) (lf 110514274869385) (lf 8302034753247350751392) (lf 9482770506746634698944)))) (node (node (node (node (lf 13691617436) (lf 3277077) (lf 13691617436) (lf 13691617436)) (lf 12148170915) (lf 58829979607107) (lf 13134568226422339960868)) (node (node (lf 1286173) (lf 3440987) (lf 1286173) (lf 1286173)) (lf 1414164371881811994) (lf 1008921229322191048) (lf 61030211084331)) (node (node (lf 10773348923201055662114) (lf 102265856147496) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 69823216705583) (lf 1794139) (lf 132507192090831)) (node (node (lf 129205167038635) (lf 119860189937736) (lf 129205167038635) (lf 129205167038635)) (lf 46734412161093) (lf 69825364451415) (lf 208915598770268))) (node (node (node (lf 14161207443) (lf 3244331) (lf 14161207443) (lf 14161207443)) (lf 103915996995733) (lf 1679437) (lf 1892455)) (node (node (lf 8117414157133615939732) (lf 3391851) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855786745484361882) (lf 1531274456747122756) (lf 1071986469458493610)) (node (node (lf 1368103) (lf 109963242962996) (lf 1368103) (lf 1368103)) (lf 140200551833775) (lf 999920078253867210) (lf 8855513644349823500462)) (node (node (lf 90673421238059478307651620) (lf 139652204838996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1026932878649893058) (lf 140202699612319) (lf 1720444884026638398))) (node (node (node (lf 954862087519248530) (lf 3473723) (lf 954862087519248530) (lf 954862087519248530)) (lf 105015777091751) (lf 15906611405) (lf 62129454243941)) (node (node (lf 53330676293663) (lf 3375485) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187765) (lf 990910679573102740) (lf 139104396091627)) (node (node (lf 1035927981531652258) (lf 119858981978166) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 106115691389089) (lf 68725718556701) (lf 132507192074449)) (node (node (lf 11879702699) (lf 125359358771296) (lf 11879702699) (lf 11879702699)) (lf 127008023109831) (lf 141302345490653) (lf 17249067201))) (node (node (node (lf 50031738707987) (lf 3490121) (lf 50031738707987) (lf 50031738707987)) (lf 35737953542185) (lf 1712209) (lf 132506789404841)) (node (node (lf 11476967587) (lf 1490998) (lf 11476967587) (lf 11476967587)) (lf 7084401006900703232156) (lf 999917328870719638) (lf 9298240007368016167084)) (node (node (lf 8560118005452542083208) (lf 131953878499386) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602263833815416992) (lf 139103053717661) (lf 1040487)) (node (node (lf 97318524526761) (lf 138554169589866) (lf 97318524526761) (lf 97318524526761)) (lf 128107668906183) (lf 9445746396616225063072) (lf 3219847))))) (node (node (node (node (node (lf 141841429446674) (lf 3514795) (lf 141841429446674) (lf 141841429446674)) (lf 106114751766697) (lf 119310502109321) (lf 15772475619)) (node (node (lf 102814874558611) (lf 3211601) (lf 102814874558611) (lf 102814874558611)) (lf 12953526455) (lf 62128917192777) (lf 132506789388489)) (node (node (lf 15235080355) (lf 1753174) (lf 15235080355) (lf 15235080355)) (lf 9298023808193998979228) (lf 53332287332425) (lf 1957999)) (node (node (lf 58827831877675) (lf 117660629778496) (lf 58827831877675) (lf 58827831877675)) (lf 15235326147) (lf 9298167940976408625308) (lf 712759))) (node (node (node (lf 1695919) (lf 3244315) (lf 1695919) (lf 1695919)) (lf 12550824099) (lf 120410282221763) (lf 130307497681061)) (node (node (lf 85837127663781805736280084) (lf 3440993) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 103916399648939) (lf 14430150867) (lf 131407546245323)) (node (node (lf 125905692565667) (lf 119858042454056) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117051) (lf 1558297154291458074) (lf 140203907735759)) (node (node (lf 837765199746654370) (lf 131954818023496) (lf 837765199746654370) (lf 837765199746654370)) (lf 112713432342723) (lf 140202833862875) (lf 1711436585126035516))) (node (node (node (lf 46731190509587) (lf 3391797) (lf 46731190509587) (lf 46731190509587)) (lf 103915996881045) (lf 6241755205) (lf 131407277777063)) (node (node (lf 10805829783) (lf 3285391) (lf 10805829783) (lf 10805829783)) (lf 68723839311931) (lf 119311307530437) (lf 68727060930667)) (node (node (lf 100617059377319) (lf 125356405981236) (lf 100617059377319) (lf 100617059377319)) (lf 9371810785588751483038) (lf 1810525) (lf 62129856946225)) (node (node (lf 11879686309) (lf 128657222615126) (lf 11879686309) (lf 11879686309)) (lf 47834058006599) (lf 9371954918371161194654) (lf 140754603065566))) (node (node (node (lf 100615985488019) (lf 3440961) (lf 100615985488019) (lf 100615985488019)) (lf 100617327796375) (lf 14027448523) (lf 57731273269289)) (node (node (lf 123708011454623) (lf 3506557) (lf 123708011454623) (lf 123708011454623)) (lf 103916399665309) (lf 119311441748119) (lf 130307900350637)) (node (node (lf 128104447402149) (lf 131953610063926) (lf 128104447402149) (lf 128104447402149)) (lf 106115557171377) (lf 121510733455565) (lf 141303419314353)) (node (node (lf 12819226795) (lf 139653010145376) (lf 12819226795) (lf 12819226795)) (lf 1035945575865442498) (lf 123710025113761) (lf 17249050849)))) (node (node (node (node (lf 13020446866) (lf 3195149) (lf 13020446866) (lf 13020446866)) (lf 864788446912544936) (lf 8560226109437932765320) (lf 15772442787)) (node (node (lf 120407194820755) (lf 3473749) (lf 120407194820755) (lf 120407194820755)) (lf 12416622761) (lf 123709085573325) (lf 128108474212521)) (node (node (lf 1351717) (lf 1884262) (lf 1351717) (lf 1351717)) (lf 35738356244511) (lf 123709622509769) (lf 62129856929839)) (node (node (lf 10994520702001000833058) (lf 126456722931776) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14161633475) (lf 69825498701915) (lf 15638143161))) (node (node (node (lf 1812111379) (lf 3178789) (lf 1812111379) (lf 1812111379)) (lf 1387141674337476644) (lf 129206509461699) (lf 128108474179749)) (node (node (lf 14832345243) (lf 3375461) (lf 14832345243) (lf 14832345243)) (lf 105015911276699) (lf 14698602707) (lf 130307900137643)) (node (node (lf 125906229469349) (lf 128654135607336) (lf 125906229469349) (lf 125906229469349)) (lf 140200686117039) (lf 122610379350171) (lf 131407411994799)) (node (node (lf 1417261) (lf 119860995244116) (lf 1417261) (lf 1417261)) (lf 125907840311491) (lf 123710025162911) (lf 139104127525053))) (node (node (node (lf 99516339626131) (lf 3522869) (lf 99516339626131) (lf 99516339626131)) (lf 846776247694688404) (lf 14832738507) (lf 131407143297191)) (node (node (lf 12819095707) (lf 3457393) (lf 12819095707) (lf 12819095707)) (lf 68723570860077) (lf 121510599237781) (lf 59930565189709)) (node (node (lf 127005338427555) (lf 138550545711156) (lf 127005338427555) (lf 127005338427555)) (lf 11806208975238779568176) (lf 68725718605909) (lf 13577312605488242360368)) (node (node (lf 15906218149) (lf 123159932829786) (lf 15906218149) (lf 15906218149)) (lf 127007083520195) (lf 53332689952801) (lf 140203706269886))) (node (node (node (lf 100066162565266) (lf 3547567) (lf 100066162565266) (lf 100066162565266)) (lf 828762948696850582) (lf 13893198023) (lf 62129453998121)) (node (node (lf 1008911880453079196) (lf 3408255) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115557138605) (lf 122609976631447) (lf 132507057823949)) (node (node (lf 101716705222821) (lf 109963645616186) (lf 101716705222821) (lf 101716705222821)) (lf 141300197728417) (lf 139103053766813) (lf 9445818464107209818288)) (node (node (lf 16040583343) (lf 138553766936676) (lf 16040583343) (lf 16040583343)) (lf 114912455614661) (lf 123709890961569) (lf 17248952545)))) (node (node (node (node (lf 1417373) (lf 3162383) (lf 1417373) (lf 1417373)) (lf 1080969475564863656) (lf 1663051) (lf 1603340847951945764)) (node (node (lf 981871590655615122) (lf 3424599) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638710399019) (lf 123709085556937) (lf 8855486620552901755048)) (node (node (lf 29140078370853) (lf 2080894) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956079) (lf 14564368585) (lf 69826438324327)) (node (node (lf 129204361732267) (lf 139650862661696) (lf 129204361732267) (lf 129204361732267)) (lf 46734143692867) (lf 53332690001951) (lf 15571026104))) (node (node (node (lf 14161191059) (lf 3424553) (lf 14161191059) (lf 14161191059)) (lf 11363464596172608667668) (lf 1053955576194228418) (lf 1044961022799544484)) (node (node (lf 12684861589) (lf 3506533) (lf 12684861589) (lf 12684861589)) (lf 855787295844221082) (lf 14698569875) (lf 129207851638955)) (node (node (lf 1026919682362613922) (lf 100067638165556) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 140200551866551) (lf 122610245066907) (lf 140203773452463)) (node (node (lf 7315267629) (lf 128657088397396) (lf 7315267629) (lf 7315267629)) (lf 125908377215173) (lf 140202699612375) (lf 139104060407996))) (node (node (node (lf 98966516703378) (lf 3359035) (lf 98966516703378) (lf 98966516703378)) (lf 105015777091763) (lf 15906513101) (lf 1071984270166769830)) (node (node (lf 14966841503) (lf 3449251) (lf 14966841503) (lf 14966841503)) (lf 68723839311901) (lf 990910679573217428) (lf 68726792429613)) (node (node (lf 1035923583082487970) (lf 109963377180726) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 106115691421857) (lf 68725987057741) (lf 132507192107217)) (node (node (lf 3288719403) (lf 131956025983066) (lf 3288719403) (lf 3288719403)) (lf 118211393151171) (lf 12986944728738332016672) (lf 141304359002305))) (node (node (node (lf 1269787) (lf 3408201) (lf 1269787) (lf 1269787)) (lf 35737953558581) (lf 16040714439) (lf 128108608659625)) (node (node (lf 2617548835) (lf 3539327) (lf 2617548835) (lf 2617548835)) (lf 139101174472861) (lf 999917878962176150) (lf 139104127590605)) (node (node (lf 6789194545579406164104) (lf 125356808634426) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595545760) (lf 139103322218701) (lf 1859763)) (node (node (lf 62125695672361) (lf 138553901154406) (lf 62125695672361) (lf 62125695672361)) (lf 119311039013063) (lf 9445746397716005191840) (lf 3162371)))) (node (node (node (node (lf 385055) (lf 3162391) (lf 385055) (lf 385055)) (lf 12148170899) (lf 12175256455500821782594) (lf 130307766132963)) (node (node (lf 1946378261) (lf 3490139) (lf 1946378261) (lf 1946378261)) (lf 1414163272302936090) (lf 1080978823360118984) (lf 1630363545496281162)) (node (node (lf 95119098552483) (lf 105564391079976) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705567) (lf 52233044189259) (lf 132507192090799)) (node (node (lf 102816082649251) (lf 123158724870216) (lf 102816082649251) (lf 102816082649251)) (lf 55530505183301) (lf 69825364451407) (lf 208915598770236))) (node (node (node (lf 12013756563) (lf 3260715) (lf 12013756563) (lf 12013756563)) (lf 99517816152213) (lf 5436448843) (lf 131407277777123)) (node (node (lf 1302559) (lf 3441003) (lf 1302559) (lf 1302559)) (lf 1548349) (lf 1531274456747122708) (lf 1062978719843958954)) (node (node (lf 10847144907794660253730) (lf 116560312827956) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 140200551833759) (lf 999920078253867162) (lf 9372026984762365821102)) (node (node (lf 11879686315) (lf 119861129461846) (lf 11879686315) (lf 11879686315)) (lf 1026937276696404162) (lf 140202699579599) (lf 141304358887647))) (node (node (node (lf 116560313417877) (lf 3522875) (lf 116560313417877) (lf 116560313417877)) (lf 105015777091735) (lf 8707854109071898132676) (lf 57731273498697)) (node (node (lf 53330676293661) (lf 3391869) (lf 53330676293661) (lf 53330676293661)) (lf 106115557187757) (lf 1761367) (lf 132507057873101)) (node (node (lf 1384489) (lf 123157516910646) (lf 1384489) (lf 1384489)) (lf 141300197744825) (lf 123709890978005) (lf 141303419363537)) (node (node (lf 11879702695) (lf 126458870415456) (lf 11879702695) (lf 11879702695)) (lf 963883583378350274) (lf 123710025179345) (lf 141304358904033))) (node (node (node (lf 10404224882845128286226) (lf 3162443) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288719541) (lf 53331750412361) (lf 15638257865)) (node (node (lf 12013838499) (lf 1523770) (lf 12013838499) (lf 12013838499)) (lf 9298023808194401697964) (lf 1777753) (lf 8855504637150434525356)) (node (node (lf 8560118009301034123400) (lf 138550948364346) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5033730115) (lf 9298167940976811344076) (lf 1040471)) (node (node (lf 106114751783085) (lf 139653681234026) (lf 106114751783085) (lf 106114751783085)) (lf 119310502125705) (lf 15504023779) (lf 3227907))))) (node (node (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (lf 132503030833321) (lf 128106595131529) (lf 15504007363)) (node (node (lf 120407060603027) (lf 3375445) (lf 120407060603027) (lf 120407060603027)) (lf 12416639145) (lf 12396644407632502292552) (lf 132506789388457)) (node (node (lf 12013887651) (lf 1785946) (lf 12013887651) (lf 12013887651)) (lf 1564735) (lf 123709622509781) (lf 62129856929895)) (node (node (lf 32438747488291) (lf 119859653066816) (lf 32438747488291) (lf 32438747488291)) (lf 13624729795) (lf 1826911) (lf 17248887001))) (node (node (node (lf 13825851550) (lf 3277083) (lf 13825851550) (lf 13825851550)) (lf 12550824083) (lf 129206375243971) (lf 125909316706469)) (node (node (lf 10805813403) (lf 3473761) (lf 10805813403) (lf 10805813403)) (lf 103916399648923) (lf 14698586323) (lf 131407546245291)) (node (node (lf 125906229436579) (lf 123156577386536) (lf 125906229436579) (lf 125906229436579)) (lf 106115691372719) (lf 1558297154224209946) (lf 140203907735727)) (node (node (lf 1053937981860438178) (lf 138551887888456) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111478853827) (lf 123710025195679) (lf 141304224653533))) (node (node (node (lf 46732801122323) (lf 3424565) (lf 46732801122323) (lf 46732801122323)) (lf 846777897163571364) (lf 7315628109) (lf 128108608413863)) (node (node (lf 12819112095) (lf 3375473) (lf 12819112095) (lf 12819112095)) (lf 33539064504365) (lf 119311307530389) (lf 62129722712141)) (node (node (lf 127005338443943) (lf 126455917625396) (lf 127005338443943) (lf 127005338443943)) (lf 9371810785588483047582) (lf 53332555817045) (lf 13577312605488510992464)) (node (node (lf 12685025453) (lf 131955757547606) (lf 12685025453) (lf 12685025453)) (lf 56630687899719) (lf 9371954918371161129118) (lf 140754603065534))) (node (node (node (lf 118208171532435) (lf 3473729) (lf 118208171532435) (lf 118208171532435)) (lf 105015642742935) (lf 14027448519) (lf 62129454227529)) (node (node (lf 123708011454621) (lf 3539325) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021045) (lf 122610110881991) (lf 139104127639757)) (node (node (lf 101716705222823) (lf 138550679928886) (lf 101716705222823) (lf 101716705222823)) (lf 106115557171361) (lf 139103053766869) (lf 9445818464107210014928)) (node (node (lf 16040452267) (lf 126459138850916) (lf 16040452267) (lf 16040452267)) (lf 1646665) (lf 141302345490593) (lf 17249050817)))) (node (node (node (node (lf 1376393) (lf 3260685) (lf 1376393) (lf 1376393)) (lf 1080961229026328744) (lf 8560262138234951729288) (lf 8634112179769926238370)) (node (node (lf 120409073901723) (lf 3490133) (lf 120409073901723) (lf 120409073901723)) (lf 12953526441) (lf 123709085573321) (lf 16175145161)) (node (node (lf 29139809902627) (lf 1917034) (lf 29139809902627) (lf 29139809902627)) (lf 69823350956091) (lf 15101272279) (lf 69826572574823)) (node (node (lf 10994736874783114616866) (lf 128655746220096) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15235375299) (lf 53332690034719) (lf 17181769944))) (node (node (node (lf 10134659219) (lf 3227941) (lf 10134659219) (lf 10134659219)) (lf 1387141674337476628) (lf 129207314800843) (lf 130307497435301)) (node (node (lf 10805813397) (lf 3391845) (lf 10805813397) (lf 10805813397)) (lf 105015911211163) (lf 14430134467) (lf 131407411962059)) (node (node (lf 125906229502117) (lf 131952670539816) (lf 125906229502117) (lf 125906229502117)) (lf 140200686117023) (lf 121510733439131) (lf 140203773485263)) (node (node (lf 3288703019) (lf 123159530176596) (lf 3288703019) (lf 3288703019)) (lf 125908377182403) (lf 140202833862863) (lf 140754468831452))) (node (node (node (lf 117108525670547) (lf 3408183) (lf 117108525670547) (lf 117108525670547)) (lf 846777897163456660) (lf 15906480331) (lf 1071984270166999238)) (node (node (lf 14966579355) (lf 3482023) (lf 14966579355) (lf 14966579355)) (lf 68723570860061) (lf 119311307415701) (lf 68727060930661)) (node (node (lf 127005875298467) (lf 139650057355316) (lf 127005875298467) (lf 127005875298467)) (lf 11806208975238779568160) (lf 53332555767885) (lf 13577312604388730732592)) (node (node (lf 15906349229) (lf 125358956118106) (lf 15906349229) (lf 15906349229)) (lf 118211393167559) (lf 12986944728738600517712) (lf 17249067261))) (node (node (node (lf 117658348609682) (lf 3178821) (lf 117658348609682) (lf 117658348609682)) (lf 855785096552431766) (lf 14966972619) (lf 132506789404901)) (node (node (lf 123158188531870) (lf 3441023) (lf 123158188531870) (lf 123158188531870)) (lf 106115557138589) (lf 118211661586583) (lf 132507057823917)) (node (node (lf 128104984289445) (lf 116560715481146) (lf 128104984289445) (lf 128104984289445)) (lf 106115288670369) (lf 123709890928845) (lf 9445818464106941382832)) (node (node (lf 8781505959783715651750) (lf 139653278580836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119310502125765) (lf 141302345474257) (lf 17248952513)))) (node (node (node (node (lf 1679517) (lf 3211535) (lf 1679517) (lf 1679517)) (lf 12282405043) (lf 58829979623499) (lf 1603338648727093284)) (node (node (lf 981886983818403986) (lf 3359067) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638576050203) (lf 132506252353741) (lf 1925227)) (node (node (lf 55528357437477) (lf 98967321215016) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956063) (lf 15101272265) (lf 132507192090855)) (node (node (lf 102815948431523) (lf 116561655005256) (lf 102815948431523) (lf 102815948431523)) (lf 46734412128323) (lf 69825498701903) (lf 140753059381432))) (node (node (node (lf 10403111059) (lf 3162411) (lf 10403111059) (lf 10403111059)) (lf 101716973740197) (lf 1053962173398221003) (lf 1062975421309026468)) (node (node (lf 14832345237) (lf 3539301) (lf 14832345237) (lf 14832345237)) (lf 855787295844155546) (lf 8043744303020015894674) (lf 1071986469458690250)) (node (node (lf 1026919682631049378) (lf 102266661453876) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 140200551866543) (lf 122610245001371) (lf 9372026984762366017742)) (node (node (lf 7315234853) (lf 131955623329876) (lf 7315234853) (lf 7315234853)) (lf 125908377247941) (lf 122610245099679) (lf 2089087))) (node (node (node (lf 116558702747794) (lf 3391803) (lf 116558702747794) (lf 116558702747794)) (lf 101717107957927) (lf 14832738501) (lf 1071983720075411622)) (node (node (lf 8191210140627843104918) (lf 3187075) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570810925) (lf 972894631594852500) (lf 110016382146554406048989228)) (node (node (lf 1035927981128999074) (lf 116560447045686) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 141300197744829) (lf 68725987057693) (lf 132507192107185)) (node (node (lf 3154468903) (lf 138553095848026) (lf 3154468903) (lf 3154468903)) (lf 127007486173379) (lf 12986944727638820388896) (lf 17249067249))) (node (node (node (lf 50031738724379) (lf 3424585) (lf 50031738724379) (lf 50031738724379)) (lf 31339772813353) (lf 16040845519) (lf 16175145191)) (node (node (lf 2885984291) (lf 1376296) (lf 2885984291) (lf 2885984291)) (lf 139100905971885) (lf 972895731106496662) (lf 139104127590573)) (node (node (lf 8560118009301034123428) (lf 126456320278586) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595480224) (lf 139103322218653) (lf 1728691)) (node (node (lf 62126769446957) (lf 139653412798566) (lf 62126769446957) (lf 62126769446957)) (lf 128107132035271) (lf 9445746397716005126304) (lf 3187075)))) (node (node (node (node (lf 148439304618014) (lf 3277079) (lf 148439304618014) (lf 148439304618014)) (lf 12550856883) (lf 12175328513094859710530) (lf 128108474425541)) (node (node (lf 6241361947) (lf 3318163) (lf 6241361947) (lf 6241361947)) (lf 105016045559987) (lf 1080987069898670284) (lf 1630363545496281130)) (node (node (lf 99517145063587) (lf 109962437656616) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405495) (lf 52233044189211) (lf 140203907735783)) (node (node (lf 129204361715875) (lf 125357748158536) (lf 129204361715875) (lf 129204361715875)) (lf 55531042054213) (lf 69825364451359) (lf 208915598639164))) (node (node (node (lf 14161240211) (lf 3309867) (lf 14161240211) (lf 14161240211)) (lf 103916265447589) (lf 5167996997) (lf 128108608643271)) (node (node (lf 2214846491) (lf 3457387) (lf 2214846491) (lf 2214846491)) (lf 35738222026805) (lf 1531272257522401300) (lf 1071985919098699946)) (node (node (lf 96218610196643) (lf 117659824472116) (lf 96218610196643) (lf 96218610196643)) (lf 7084410014100092207262) (lf 999920078253801626) (lf 9372026984762097385646)) (node (node (lf 11611234469) (lf 123159664394326) (lf 11611234469) (lf 11611234469)) (lf 1026937276964839618) (lf 140202699579551) (lf 141304358887615))) (node (node (node (lf 1237015) (lf 3350935) (lf 1237015) (lf 1237015)) (lf 101717107859607) (lf 1695823) (lf 57731273498665)) (node (node (lf 1297071879269629980) (lf 3416479) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 106115557187741) (lf 12617996333166656798742) (lf 132507057873069)) (node (node (lf 89464347826477860678582280) (lf 125356540198966) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691323553) (lf 123709890977997) (lf 141303419347177)) (node (node (lf 12819243183) (lf 128657893703776) (lf 12819243183) (lf 12819243183)) (lf 1035941177416278210) (lf 141302345490649) (lf 141304358904001))) (node (node (node (lf 10404368998033204142098) (lf 3195211) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107974313) (lf 62128917192783) (lf 15638257833)) (node (node (lf 15235063971) (lf 1572928) (lf 15235063971) (lf 15235063971)) (lf 9298023808194401697948) (lf 53332287348821) (lf 9298240007368015970476)) (node (node (lf 8560118009301034107016) (lf 139650460008506) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13356277955) (lf 8265136760400524181660) (lf 1040439)) (node (node (lf 106114751783081) (lf 138554572243056) (lf 106114751783081) (lf 106114751783081)) (lf 119311039013061) (lf 15772459235) (lf 3326211))))) (node (node (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (lf 132504104607917) (lf 8560262142083443769540) (lf 15504007331)) (node (node (lf 120409073885339) (lf 3391829) (lf 120409073885339) (lf 120409073885339)) (lf 106115288703145) (lf 12396716465226540220488) (lf 15638241481)) (node (node (lf 15235113123) (lf 1835104) (lf 15235113123) (lf 15235113123)) (lf 35738356244535) (lf 119311441764553) (lf 69826572574827)) (node (node (lf 58827831894059) (lf 123158187999296) (lf 58827831894059) (lf 58827831894059)) (lf 14161600707) (lf 53332690034775) (lf 17248886969))) (node (node (node (lf 1204243) (lf 3490077) (lf 1204243) (lf 1204243)) (lf 6863008549520194945170) (lf 129207314784459) (lf 130307766132933)) (node (node (lf 10537361557) (lf 3490145) (lf 10537361557) (lf 10537361557)) (lf 103916399583387) (lf 14295916739) (lf 130307900334283)) (node (node (lf 99517413531813) (lf 125355600674856) (lf 99517413531813) (lf 99517413531813)) (lf 106115691372703) (lf 122610379350227) (lf 140203773485287)) (node (node (lf 1053944579064430763) (lf 139651399532616) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125907571876035) (lf 123710025162959) (lf 141304224653501))) (node (node (node (lf 46732801187861) (lf 3473717) (lf 46732801187861) (lf 46732801187861)) (lf 846777897163571348) (lf 14027432139) (lf 131407143526567)) (node (node (lf 14966595743) (lf 3408241) (lf 14966595743) (lf 14966595743)) (lf 33539064504349) (lf 121510330785941) (lf 62129722712109)) (node (node (lf 127005875314855) (lf 128654940913716) (lf 127005875314855) (lf 127005875314855)) (lf 9371806279240076607646) (lf 68725987057755) (lf 13577312605488510992432)) (node (node (lf 15906250925) (lf 138552827412566) (lf 15906250925) (lf 15906250925)) (lf 113812943986883) (lf 9371954918370892693662) (lf 140754602934462))) (node (node (node (lf 118209782145171) (lf 3506497) (lf 118209782145171) (lf 118209782145171)) (lf 855785096552530086) (lf 14966989007) (lf 62129454227497)) (node (node (lf 105563922088092) (lf 3359103) (lf 105563922088092) (lf 105563922088092)) (lf 139100906021037) (lf 122610110881943) (lf 139104127639725)) (node (node (lf 101716168335497) (lf 139650191573046) (lf 101716168335497) (lf 101716168335497)) (lf 141300197728441) (lf 121510733455517) (lf 9445818464107210014896)) (node (node (lf 12819226791) (lf 128658162139236) (lf 12819226791) (lf 12819226791)) (lf 44535120437257) (lf 123709890961617) (lf 141304224686273)))) (node (node (node (node (lf 1638537) (lf 3293453) (lf 1638537) (lf 1638537)) (lf 1080969475564880044) (lf 8560262142083443769480) (lf 1876069)) (node (node (lf 120409073868947) (lf 3539285) (lf 120409073868947) (lf 120409073868947)) (lf 864792845495992488) (lf 132505178595529) (lf 16175145129)) (node (node (lf 55528088969251) (lf 1966192) (lf 55528088969251) (lf 55528088969251)) (lf 35738356211743) (lf 14564384969) (lf 69826572574799)) (node (node (lf 96218878664867) (lf 131954281152576) (lf 96218878664867) (lf 96218878664867)) (lf 8338874188302428700867) (lf 53332690001999) (lf 17181769912))) (node (node (node (lf 10403094675) (lf 3309861) (lf 10403094675) (lf 10403094675)) (lf 1387139475112755220) (lf 129207314768067) (lf 1062977070778040516)) (node (node (lf 12684894365) (lf 3424613) (lf 12684894365) (lf 12684894365)) (lf 102816351084699) (lf 14430134419) (lf 131407411962027)) (node (node (lf 810742502202319010) (lf 138549740404776) (lf 810742502202319010) (lf 810742502202319010)) (lf 105015911309487) (lf 121510733373595) (lf 140203773485231)) (node (node (lf 3020251173) (lf 125358553464916) (lf 3020251173) (lf 3020251173)) (lf 117111747322053) (lf 140202833862815) (lf 140754468831420))) (node (node (node (lf 117110136283283) (lf 3424567) (lf 117110136283283) (lf 117110136283283)) (lf 1499191) (lf 14027432133) (lf 1071984270166999206)) (node (node (lf 12819095703) (lf 3539313) (lf 12819095703) (lf 12819095703)) (lf 68723839311925) (lf 121510330671253) (lf 68727060930637)) (node (node (lf 127005875364007) (lf 102266795671606) (lf 127005875364007) (lf 127005875364007)) (lf 11806208975238511067168) (lf 68725987057749) (lf 132507192107241)) (node (node (lf 8707709976289488486564) (lf 126458467762266) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127007486189767) (lf 106389051217826615441096736) (lf 141304359002353))) (node (node (node (lf 117659959222418) (lf 3195205) (lf 117659959222418) (lf 117659959222418)) (lf 855784546461073558) (lf 16040714443) (lf 15638257893)) (node (node (lf 123158188531868) (lf 3473791) (lf 123158188531868) (lf 123158188531868)) (lf 139101174472885) (lf 122609976533143) (lf 139104396091597)) (node (node (lf 101716168319113) (lf 117660227125306) (lf 101716168319113) (lf 101716168319113)) (lf 7121298999747529801888) (lf 139103322218709) (lf 9445818463007429755056)) (node (node (lf 1450033) (lf 128658296356966) (lf 1450033) (lf 1450033)) (lf 128106595147973) (lf 9445746397716005191888) (lf 17248821441)))) (node (node (node (node (lf 1679533) (lf 3260687) (lf 1679533) (lf 1679533)) (lf 12550840499) (lf 58829979639883) (lf 1603340847750348836)) (node (node (lf 981886983952621714) (lf 3391835) (lf 981886983952621714) (lf 981886983952621714)) (lf 1414164371881812010) (lf 132506252353737) (lf 61030211084363)) (node (node (lf 55528894308389) (lf 100066832859176) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705591) (lf 1008925627905638600) (lf 140203907735787)) (node (node (lf 129204227498147) (lf 117661166649416) (lf 129204227498147) (lf 129204227498147)) (lf 55531042021443) (lf 69825498701855) (lf 2072701))) (node (node (node (lf 12013723795) (lf 3195179) (lf 12013723795) (lf 12013723795)) (lf 101716973740181) (lf 1053962173398212802) (lf 1062977070777794724)) (node (node (lf 14832607389) (lf 3359083) (lf 14832607389) (lf 14832607389)) (lf 846779546229620890) (lf 1744981) (lf 1071986469458690218)) (node (node (lf 1026919682631073957) (lf 105565196386356) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 140200551866527) (lf 120410684874907) (lf 9372026984762366017710)) (node (node (lf 7315365933) (lf 138552693194836) (lf 7315365933) (lf 7315365933)) (lf 954875284611965122) (lf 140202699612367) (lf 8523604031))) (node (node (node (lf 116560313360530) (lf 3440955) (lf 116560313360530) (lf 116560313360530)) (lf 101717107957911) (lf 15906480325) (lf 1908841)) (node (node (lf 1318945) (lf 3219847) (lf 1318945) (lf 1318945)) (lf 68723570810909) (lf 990909030104334484) (lf 132507057873125)) (node (node (lf 1035927981531660455) (lf 117659958689846) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 106115691389105) (lf 68725718556749) (lf 141303419363561)) (node (node (lf 4228243499) (lf 139652607492186) (lf 4228243499) (lf 4228243499)) (lf 127008023044291) (lf 123710025212121) (lf 17249067233))) (node (node (node (lf 50031738740763) (lf 3457353) (lf 50031738740763) (lf 50031738740763)) (lf 35737953558569) (lf 8781650092566125297862) (lf 132506789404873)) (node (node (lf 11208532131) (lf 1474612) (lf 11208532131) (lf 11208532131)) (lf 139100905971869) (lf 999917878962077846) (lf 9298240007368016167116)) (node (node (lf 8560081976655523119240) (lf 128655343566906) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933327044768) (lf 139103053717709) (lf 15168323762)) (node (node (lf 62126769446953) (lf 131957099724906) (lf 62126769446953) (lf 62126769446953)) (lf 114912455614601) (lf 9445746397715736690848) (lf 3195139)))) (node (node (node (node (lf 1433759) (lf 3162395) (lf 1433759) (lf 1433759)) (lf 12282388643) (lf 120410416455883) (lf 128108474425509)) (node (node (lf 2214830101) (lf 3375457) (lf 2214830101) (lf 2214830101)) (lf 105016045559979) (lf 1080987069898670280) (lf 1630362445917274154)) (node (node (lf 125905424130211) (lf 116559507521576) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405487) (lf 52232909840411) (lf 132507192058063)) (node (node (lf 129205167055019) (lf 126457259802696) (lf 129205167055019) (lf 129205167055019)) (lf 55531042086981) (lf 123710025195735) (lf 1711436585126035516))) (node (node (node (lf 7748434236364146507923) (lf 3440941) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103916265447573) (lf 5436448837) (lf 128108608643239)) (node (node (lf 6375612447) (lf 3309933) (lf 6375612447) (lf 6375612447)) (lf 35738222026797) (lf 1531274456545656852) (lf 1941613)) (node (node (lf 100616656707747) (lf 119858847760436) (lf 100616656707747) (lf 100616656707747)) (lf 9371810785588751548590) (lf 990912328639266970) (lf 1974385)) (node (node (lf 12684992683) (lf 125358687682646) (lf 12684992683) (lf 12684992683)) (lf 1026937276964864197) (lf 9371954918371161194702) (lf 141304358756543))) (node (node (node (lf 1252030385236402194) (lf 3375425) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 105015642841255) (lf 5436465227) (lf 62129454243913)) (node (node (lf 106113677910173) (lf 3441021) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472891) (lf 122610110882003) (lf 139104127639781)) (node (node (lf 97318121824421) (lf 126456051843126) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744817) (lf 139103322218715) (lf 132507057856721)) (node (node (lf 16040468655) (lf 131956428636256) (lf 16040468655) (lf 16040468655)) (lf 1035945575462789314) (lf 123710025179297) (lf 141304358772929))) (node (node (node (lf 102815008792731) (lf 3342667) (lf 102815008792731) (lf 102815008792731)) (lf 12416639157) (lf 62127843418185) (lf 128108608430249)) (node (node (lf 11476983971) (lf 1638472) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401632412) (lf 48934106603593) (lf 9298226494919463764140)) (node (node (lf 1400875) (lf 109964048269376) (lf 1400875) (lf 1400875)) (lf 13624713411) (lf 9298167940976811344028) (lf 843863)) (node (node (lf 132503030849705) (lf 139654083887216) (lf 132503030849705) (lf 132503030849705)) (lf 128107132035269) (lf 15369789635) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p1835613 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fd6003808f17652fce538869c97e31dd42178a2d055e15025f7c3ad17db18bc320838e97d70b243ce4be9842e0aca5f3c5d10f3a2f9657188a097c71e4c14187f097c31c0c3e24bdf809e092a5eecbcb0eed2f6e08b861297b31abc15c4bd78d7e18425eac3d10cf6143c2074bd38a1e1e4a5e8c503179f120c2e6484f91a6213a547c11704562acc5474bcd8c061ad25e5c005000e18325e4c1f70e8d2f1e1ce84b8978b168c2fa4bc3850a2e325e0c4b301212efe142826a977b0a2c3c74bbb829a19525dcc14d0ca12ede2af87b0976b10cc29c4bb3886615025d8c7cf0f5d2ebe3e787ac90d318343bb4805900a21a25d6c54f09762c643d04bab8f421ffe3ff88ae975309fc10a8244974f120c3a24ba589061d325d1c6c90f412e86364879a8d971b2c1cf8610973f19d43f0878e8fef235c3fb480b90160072187c0d9061e0d3a404c80900212b061ce86108feb2b0430847f38fea1fca5cec8e3100612ea5cdc39d1733184455f84b895df12ac577441983060624291852100ea01e420c8415144d2e5e5598612972b0c343dc487b91aa21ea17ec37f08920ef217dc2fd00260bea5c9c4a50a752e463d887af0af22bfa5c7c03700d52e360a3817a958b0bcc5624b8b88a6113c3174b898e422e1e0a5864e970b2e142b986f30f592e1657587ad0f5e15d45624b8394ca10c25c0c7c30f8e0cb45414b4d87b22d325bfc459003215d437f4b7d88aa0eda5bcc4ad07ae2de432684f90e421c7c5bdc06900492de600483d716ef19345bac6510e4205425b9c9d90a1a26fa5b8cb6f133614344cb4b6f8a1e14544de4b6d88aa0ef25afcb5f16da2474333899c96db19ac332892696d71c843b64b5f96be27a25b2c2f10de61bd45b24b698bf618ca5b3c2f10de21bbc5b2ca4300322d8e17987b085e31eb43d782f114852d864e4850913712d7e4d1866912592d765ae899f0cd224a25aec65b0cba2472521c56b1485123e391848f0ed92d6e19487c696b30bbc1234b57879e19325aac731004929e63908a7896a719dc3274b51839600625a7c20302f921de4668876969b1c7c3264b4b8d7e18ba5a4c1c900312d1e301864c968b1c5c5364b4391be1e625a0cab30465224e4698892967f122c22d4b3985ee0bd459c4b3d8bfa1dda59dc4cf04952ce63778018966f07f41b74b35842e0b641224b3385920a62598c7730d6d2cbe0478540960312ac5804887910e23744504b2d86fa0f72595c27f0f252ca604782b8964f0bbc3d8483391a620ca592c1e706852c8e58d879c96432b045474b1f876618ba57fc6ef15fd2c761948ad096371ffc4224b198ffe222257ac31d15e92c5e0a3864e962b087419982b2962716ec588c7310f852c3e1e8864c95931f1456487c6961b079c0124b0b8a8e1742584c6750f192c1e13f8790960b210c4304b0385121e42421c8dd10852c062cf84f2915b23744564aff8de2006257ec68d0f19207e46a881e95f71a4455b482191ae208257cc2ef04f60dca57bc2e505652bd610e826895e7085413f826895e30b0c3ce4aef8b622bb6216854095d71bd400c4ae98cfa2b9e146878e95cb1c743e24ae391ba236a570c50d15bf1fbc3c64add8a121e4a56dc5090f212b6628687d70b5217dc27984f7095a11943c683f507b92b5e144878e95ab143c3c64ad386462882568c21504f609a2567c5a909e52b362da84f8959710bc2a0484b900a212a564c5bd158f1c940124ac585e20062401c80311192b0e3f28790958312f455fc8b1119a222a55ec8a910912aee4398ab991ba221a55bc28b0f252ad630a8ab39002211a473c8e911cd2ac62d984f8955f151c3ce4aad8fca214e141878e900f201c4294aab8fa61eb2554c2830f212a9e1e88a9a954b19bc3c64879900621e2551c6df0f5d2a86289878c953f0a243f6878e953b0f443284a9b8946141c27a4a99842a09fc1354a978fd61e3254ac3d10cf6143c328877109e920ee41288c310752a4e164822a9523115400c4a8f873a1852546c0b70b02112c22c86ba95170bac00c4a6588962992544c4a30a1213ca543c1d303151bb6319863108ae1bb400c4a858c6618c422b83b6950711cc5374a818e6611cc0124a7f83421af253ec6c10d3929ee0a0867d0ca129e638f802494ef1c5435e4a758d921a6a539c6c914361a6c538c8d9116f23a445b4a6f83d60092536c7d50f8529ae0cd82b894d31c144ed4a67889a14fa532c44d0f59298e3ba82a50a7529860c882b494bf0cdc19a802494bb18043bb4a5b8e461f3c3e14a59866e16f43e54a5781de035252ac0b70565294e047853a900320044584a518b72293e2db8024949b180c3bb4a4b8c6a18bc344812e949314fc523c4b3148b12c40054a438ad20062520c2e9144928fe17482e7003128f61118a3b844a002a51cc6b70d7a073451bc44d003128d63e687c694671f343d64a31884e0062517c72f102b1cb4012480b902a1fe600887f910151fce3f98002945b182421786ba94571824514c60b0015289e00180110fe623544044a258dce1b9400c4a23885a16dc29c4a21842e0b641594a1f8ee6281a50ec6cd14370b3c3cd4a1987a213c250bc39d133528561e38a1388520e3a508c81500391ffe3ff88de941f0e0c1bf86b4941b12b4505c4af001528260a08650940f051c3284a05823a0922501c0a70031) (q (ReplayFast.packedGroup 6 0x2f6a5c4c607171129de3018a7694f7181c53d4d2f8d0e2f4a67ac1bd19e933de3f28cf699c70a2459a4a87850e338a0d6c1ad150d315e2248c569a5b1a243c94d2b8376083a694c21d1985349e05b85831a4b005c1814d23885a14e2690c42d0d75347e1ec86549a3b10b435a4d1b88ea119c3b64d198ece11a43b74d17885a180c39486b49a2b291c29c4d13885a11da466c37d0ca122f646688bc9a230f44285840691a71aac29f484591a6211245cc8dd1171343e05283729a1b0ec431b4d0b8dc21ad4224862e9a130f5c28b4d07819a0aca36dc6db0dba0062682c1990561204e409801c9a0707040d24d018b521f1a16bc55505ae1e7244ec0f90561203e008889d101d33fe044800a99fb1b0c3cd4cfb8a8e26aa67cc76708a61db2465c8cb119a2292666c0b100312cc666687448fef1fdc001488396620ac2437c88311ae21ba67bc2df0f5d016601780a700b133d607c813499e7040407f82b099e3151c3cc4cef837a0ac2676c77114122832675c1a1056133a623a802499cf0f2427a4ce58d8626ca671c12b166930861128c2099c30f242784cdf8b661f2a66ec4ab0eed336e06080a501d1336628a8cd7801e05f266ac6890f1d334e1bb8371015e03a2668c0d10049333e3a38ccd8f36332e57188c699930ec431746f985720ac40548a388def1bdc00b86f897bb00f45ee4cc7866e28ba662c249005a3212661c14704cd33063338bc8997f0c5c14c4cb9997232f63be8cbb8f06272265cc9570ef6259a65bc94f0f0625ba65ac9f50ef62702659c14d04dd32c600a80130df532be25285650f622e4c656c539039a02a45328018995717ec1e786508683033c0698a88867f0d0400f833e9773181c5dc4ca986622a0a653c1e5034932962bc85770031328e2b985750031328600a801705f1327e069834299371f543c64c9789061c1432f86c30e89323e27e84b8990b092412280b300a931ee4bb82c3131931ce229849898370bbc60d4ac98d1e2ef2458cc8f0faa2b2464d81dd0e4a1f543e185a9191e317c6428c730ed61afc32b83391162325c63d8ca1128a276c4cf8aff05ee1ec45c88543193e26c2650c7d518be323c64b88b119361c940ee83390f8616a46428c7b18e61dac35f86570f0224cc4a9895b15fe0bdc3d88b910a86255464fc39d1733140c5cc4c7b8d0231ea64ec9450f0224ca64dcc8f004a0cec64b8bb099331e0448b4bb191f22b663c0890a9163323c3ea8ac9192e22c464787d518be297c56c8bb10dd2242264bcc8f0faa1c7460f8b090cea1f142de8c9589ca322658686529163323c3ea8c890a1232544584c89991e1f5462f8c890d7e2ec464a8ad89913323c3ea8c89192b31b4649c72519230cd43e24c898faa317c4588ad909f61ec42a18c88991f16ec52d4c899202322447f865b121532265cc8c7d873a23fa63bc1ff0e4a1db263ac5bd0b760092458c7d518be2b645d886e90d7e1ec42a18b090f1a195c347874f0f861f142d485bb0b7a2e44012832b067231f463a8c77022e184c45888cd1116322415e8981130e31fc4bf4c8992da25ac4b88c7f8a062f1a63ec97313120af463e4c5f8a1e2bf256ccc7f0e4a1c8c38b87d518be2b642d984ab0ad21f1c01280cb019e150427c838508652b6662f80b70faa31fc39187250e3a322400b80250b7a1f1c06280cf15b22a242be4c8998be02dc63f87250e4608a417c8c89191b16f40124c8b8d0218da644c7d50e461c94643c7c719070cb40124c5f98fe317c5d74c6b8152006262fc6e918be242438e8c6b121531fe3ea87c30f8a16a42dd85bd18e231fc3c7878d0a1e320c142833d03ba32163b3876d0dde1262641c22919020a3a63fc7d50f8a1f0c2dd85bd18e216a432b86750d021a343478c7318fe320619c802498ff0aec19e81dd0ed61afc63ecc7718f7279463cc78112b931de63a8c5904f209d44a84c75922e1e04494481d89462072639c75f093211443d64c7186560092636c02514be31b2637c025067631b62de87c698d71f3c5d7874f0f1e09c415d88ff0cb62a3c47a828518d31e0447c4c5f8faa317c4808baf0e9e1e34633c5091205316608b8c5917b5319600380091839318e29d853d071610ca630c0a90a7d317e38e8c5d8efe242a409c8d51025316e08b861118b32acc1154c5786fe10ca62ac0b315fd314e3bf89be903b1424269405f803a017c40b88c310392afe25c8abf0c2931463e687c2989f1b243cc4c4d83ee1d32625c6590c2131261208632988f1b341ce8c458f32310e58c84b89113234c4444c418e4e1f0a61fc21d0eed30f6332879918771ffc30948af91a622ba61cca470eed30de3ec8790986b1fb45844c33851e1e4a618c7ed160530be07e860c90eb234c43a4bf98a0e2fe25d9c007006a2eca616c6b3057130ae01d8090985317ec6124c27800e0f5c03584f8984b08543bb4c238d9a2b0246dc8dd11b5308601a82b2983f1f3c38e87c2983b089c3bb4c1b85ca0cf260ccc0d10c92f3e2808bce982f05043274c158cde193a46dc8db0f31304e167879c9823187c3bb4c0f8e96303646688ca98170f14604c48307d1301e10d8776980b128c2784abd8bf604ac3398632911b223455e822c98071b043094c01800a002425a4bff8cda18ba5fec78b06ed2fee3e98b5a914f22a44534bf9894628625fbc6c30f31) (ReplayFast.packedGroup 6 0x3a2645486ba9d0f12cc742c2210eed39fe2a48e7e88ff11fc36287449d07087c740c60b0eed39fe03a85229cfb033401f4e7b9cda14fa73cc0cd0a7d39de06e801d105139d6217800a9ce7053c32a4e718292099a737c9c3168e2702736c0a7005e014a735c0a709ad39a641388609ccf19c45874e658dbe1eca731c6df0c6939860bf86b683630b2c3cd81b1052d397e223849899f7153c67d4dcf89f6373a72ec5fb163d396e2a389049cb3197430a4e57908e21dc1f44e5591c6229c2e84e538d02214a23dc47b0ba539463b9864e9c9f0ecc268410d821a289a726c3ad09a1011602284ba872b204c1ca8a109c1b15943d687b1094a38346564e4b928e1c1c4a44e498f621ebc37a8a42872b20241ca87f69c8f17f43184e458bf637641eb8a849c8703fc0d14e419c4228941784e3f93260c1c4b3488d911a12ea71ec4ab1c7213e471dc5b1004938e61ec80249c6f01cc29d4395872a12e271ac90d1c671c1c4874e3191422f42717c6030d6d18661ce86189c5b143c6e34e2b938a38a638389c2907701f441d818c9c4f27a438389e69c4b2634383898e9c470a0c47c4e218ad62d8a162c2c5022608aa70fc50f08213876606888a9c37182c0cb86b69c330af406c834c9c2f031c1ba4e158bfa1b8c31a4e138bf619b43184e11822e1862706c2f3158a299422b853f1c1a135a656c7b10f5a32b429d4caf944a1eba630c5650f621eb40e684a5195e318436f86f3003202a4059853f09ae383e2368c5698c315943d887ad039a12946578c6101660064532853f1c1b00bc6b74c61839a12942b284d309ae144c22b83b900320dfc6304e0b8e2a1932704c39d111212e2703cbd1121d38164c4866f1315380e3d787b10af22892700c58b120937fe3608dfd89061c1c3a24dfb8a121e326fcc68d13fd37de15e822c9beb18cc31781cb025d2e0e36f8b83194a1eb26edcdf50906376c4b14df592fe0a0c4a94df393ee120c4d04b838dea17f43d781c9037e18d435b86bb075a11bc5c14df18cde1a046ef848313e137be44384b890af1eb43d78a651bd1106642b889908320a5a6f6c39102162da26f5c5fd0dbe1eb43d7862f08aa37a605b857c9bcf145c3c64de582a2002407b8a849bc7378c4d684ff1335378e27e8501132923ce40288f29bc307dc13c834a9bbf19bc343899e9bbb11cc1ed4ddb8506263a6ecc5fb0cde19326ebc4a7075a0e3a6eac5fb0c5d374e3b982689ba319d43c74dcf8f220a0c47e4dcd80ba09a26e5c079144d37262898dc78cf61e326e2cdb30af215dc5128ac50f5d370e19d80249b5b36b448048718742000c4384dc1902e22dc20c869c9b7f26e46dec77b135136ee4f68db98ef626fa6dbc9031b6b1dec4894db38f5a1ec46d8c2f3144936be10f81529b5b240c27e89069b5729941c7845708aa1eb26d4c2bd16f116666d48dab139616644de4dab8b1616444dd4da993c627242c389d69b4f064c35c4da589aa0df427a4da388ce11c42074da1860e0b0c1a54d9f9236199c4c746f983421be2240c48108fa202a6cec9c3138a2704382869c9b37014417682469b3335fc4894d9793c6151c4eb4d95818e03a26c9c3b50c6936460f281e90211363e0a586549b1b1b6c35a4d8b804611b46c4c6bd1186068a6c3c6770c993616238846d071d360e487890b192e23fa6c0c0d100e135fe3be88f89afb243c62688f49af711c41f14d798efa35de3bc895e9aeb0c3418b89509adb35b46b9c9fb0d9227b26b8c7050d3535be06680909adb18444f64d6b8d9218426a9cd5313ee1b244f44d518bfa31646a84d6993ea1e044b34d678b7e11d42e2801f01a21cf432084f49acb11d439e8d63803e171a6b0c60b0b8708643bb45bf8b8600842df4d5f894e18243bb4d5d81a201b26adc6050c9929a653489dc9ab308643bb80fd0489355e123824d043204c26aac8f504ee23e26a9c6c30d9a279a6a8c4a50bfa0eb421784d70d6a230c29f86e11405353e4ae8d3512653536004810508621af26a5cd470b0213426a4c3ad0015351e26a80b509a1351610d84a90eed31662b18c589a87019c1344d4183761ada69fc37f075234da61ec005043630f269ecbeb0f321b344a14d3b85921b3469a8b1b0f3534e600a80909a6f1ad44618700915303e44544d35822e2a4a695c6591251316629485671186006261ec04f184f092412381c902612eb6252842f084e14a41dc84d0970b144c33d879296f309e408b822a91d30c1c13b834a9137087c44d48dd8bfa12941d688d7885e0e3a46ac51311a31a1c3c948c38d6a070435e48a9837a04ba44dc2210015225e32e8c58912b18145bc487d89fa2eb2435c7e9170921762568c2690b70764695401190ba0042001c85d00050076461801c8ffb230c3fe47fb91a21fea416c8d11059215646b887c906f235c41b483591aa20d2418c8d51061206e46a881a907f237444b482791ba215240bc8e911292046435885a814722a4051480d9152226a0dcc83f0371028e41380a2803b205c00e4011902200423fec80d0021000e3fe80028ff71fec0014a7f8c1629fa547c669151d308e3668c3c97df18145f74b9b8cb62e6a5f6c60517d92f7601d8bdc976712cc5d94bf58cbe308a5b3c4b317e91f9e3f38b669a1717f46854cab8ce232aa699c68915cd32ce10f8cb295ef085c57b4d318cba))) (q (q (ReplayFast.packedGroup 6 0xb0c4a74b978cd2045c5cb8da8a0b31a3c82bc2850f1d415617282170561414e360869a9d7f283c75f5051900a0d2a827c26b1f4e09a2826c0b516fa412e00380549cd339a414b504983421aea820c249048a02cc8205047842e0914822c2e105c60062821c2190c02092412286310c6602cc22b9041839a006281fc0d3004940f633e8ab6a0770a2c0065039801a102a560c6c1158140d62519034a06f180431a50358a121342819c459016e0062818c7b10f5a0ba457f502f944a0bdc3d8502d915e1852815c1450c9d40a62de9027865a1f1a812c7d320471ccc19587c4a0431f64574501f8bfe1804005501d97f22a9c80dc0d100d5406610c90178436002a80ac21b0c0608640058215042e3624226837f070a193432a8151157a19e438048c18c9e19341e5814d0015004600888c10da9404e027805101253d062528f411725402e27e80472016404644384baa01f12a4253800aa01b00e46ae500b81b615442e850098eea099c13580cf00d93cee2088f3b0819401e0198056a00b02cc02950038efe24f2800c705128d3ffe4e2896f1bc2260a7fec7c71aba09ba7fdc7830f0227027fcc40116f93fde124803319093fd63c581729fe707d44054ff1816e02ac15a4fef88ae0ee26e2c7e51b893fb622484309fd707141074fe9815202427f3c2f519493f9636686129fc706f40d14fe1815a0dba7efc2ef01621ec27eec0ad06e93f6e05880e89fb302ac0494fd7816a01527eac6030ca93f4e123824b051604c27e8c5910b99289e3e887ac822b0b3c3d1410f822a043c5134fcf85020c746944fcd8d1a3efa7e5c5151b8d3f2634787949ddb1fbc7764eb79d6e2a4a7aec6030e563d727e3c7270f893f16064806c9f871d4c2fa4fc18fc63efe28a878c9f7b30346604fbb857a225a7dcc06904dd3e0e0a981e91f053ede28887d70f210c5618a880a8f9f1f3c3e34fb58a9e12e27d9c7e50f1d3bde33e8ef69f6314e423a86b49f5f1cb42db87ca9f5b07741074fab8f961d5c3e34fa9803e01b27d3c1e702a53e960f481529f4707dc1678cce9f430d2c3cd8f9f95c621827cec7dd06521f12731c5fd1cc53e6e3ea8b089f330b941254f978a961e727cac54b09753e4e3f58b089f2307dc7c7c4830e953e362a78bea9f1719e43274f898f9a0c0a7c3c19f05713e164308ae318253e0e0f086b69f03067c35e4f7f83d60d127bec19f066a0ae27bdc2cf06953de60d282b6821b044c086458f8cfa1e4a23dc58f08f53dde0f282b89eeb1a3c1474f738f221e34344828e9ee31b343d14f6f822e308a7b6ceb50f353dae3838a7c8da3054432a42d585aa1b427b4c4a509ad3d9e1ac85f29c330b64158434f83be0832185c30b1c3102861a780a106953d963e887c29ec7168c3e34f618b0e2f3a7afc7e90f613d760cf86b69eb7034c06682b49eb314347abc7ef16053d560bc817d03b6083a7a9cb8f00420f727a8c5f50f0a17c2474c1f711d13d3e08b866703ee3c5c431834a9e9b0e7408b8abe9e97193c32a8f498cf60f6a7a3c3230fb21f1a46dcbcf11b622827a2c6910f253d0e3948d889e8311b429f4f3f81960cf2763c5051d8d3cf637186e100311bfe00a80130dfd3cee1c3846507c53ce617a82f700312a463d787ad05ea0bdc5484f378f5e1eb431880b716913cd622b87ac9e6731842b287b10f5a0b9c1748f3188ae0062797c497081d3cb61be83e29e5702ac15b4f29822e24c2793c2b3037e0ae2792cbe9056e078c6814f23825618c2790c1171e2d3bae3b88eeb0c213c7e111800a9e3b199c38386111e37330478cc8ad118d3c5e45786129e2b1294767855b1cda14ec5d6853e9db315bc3d687b1039a3b6400c84530bde17e41b28f13818e039a76cc0af01663b62788c27f1532099c016833100d93c3e19982b09e1b04ac785c6e30dc209141248f0981660062783c44b00313c1619d806c9c17180c70546d385aa1b4c3cd4f0384fe099a780c5bb0e621f2a77fc7df1a013bf6064806a9df7181477cc60700153bde0a3828502f1394e3f68e529deb366c5454d898ee63622779c7150c9d3bc627a847116593bbe2398b2c9ddb14445544eeb87221342774cab31cb12ffe1da8bfe9dcf081c3b54ee581ea06bc0c64ee3805a014a770c7ef15513b7e36687449dbb236440b85209db720444724ed98fc615bc26c85f90be6119c227878d07fe126a76bc1cd05f13b5640e84d50ada3b4e1f78ed186fa0ee2767c4a50ab6134a5b1c66716c53b3615d822a9d9709c43c84c03995e15d43d84b63822e300a435c86b0aea2d8a764c5ab0b4e0092575c6f315d53b1e25184d29d8b231c3a24ec38d821842733c5fb1ccd28662858a188d9f19d43c942cb85963b0c40485530d9e1e62761c555059a1e72738c02500161d3610f8e7083e707cc3a642cb85961b46368879a9d830dfc75fc4490771397673684d680c319c472e40298052018275ec4a50aca134a75dc48312393ae631886350d0e0eda75bcb1b17d53ad658d822c9d67153c4804eb187661352757c6570f253ab65f58eab97ca1732754c5fd1d4f226c3bb4ea58a123a8e33787929d4319ec5874e9f80c609a274ec21f00153a6e2878a189d330c346f0c2bd1bc13a5e232849c9d2b35bc29f4e939cda134a748ce6d10393a3e2898e4e9d1b20747368b929cf339e429c4e8b8c6a) (ReplayFast.packedGroup 6 0x2bac6c951d18ee229fc35b8a41039a113438051cf85ce32928e6cba10d922fca8e5c7710e621f2c2388654a3930c7413351c78126006406582e7238b065415851c38f8a1f1c0f28ce8a3831c6438d80249fb30adc15880cb1fb146fe15882b3033246f60438018a37719dc38f91b9879e194a8dbc5670ac600628dac01500a946ce0548092a3633ce43d791af8396092a8d6c5850f8d46ae364906ea3531f1484c826ea34f1dc48d2c45708b2135a8d1c12b1e4618cc8d0c4572081467e2f985f708a2126a1fac5a91a021f0c0f5833d2262031427b83f50bed46762d48d010f860cdc54184f109ee466e257806aa3331fac62f5197816e0bfa8cac1cd039609328c9cf9f213539562a78c4e8087153c021879901b2164c72a50398cf640e28c8ca250d6d3f0e3a88fc2978b152c2a78923178a2492882c26b0ca24414327518f99961d128c6c46f095615045588539231702ac8945189a30e13cc25184af00a9461e016806a9a0f034c68351858ee619446ad918383d20542567c50d159d46062b68571003145fe1108005153209fc0168c26a2fb158c29f517b83423f4a8bcc6bb0d6a07940d1517780de03528b9c6b522e61ae28bac7171b1a1ae43e291738c1645c60f181a2a2df085413f8246a2db15a42b58f39195d40be81787aca2d71f947204e4f8766393c31786331a8e11645a84fc9851a1fb47e44e7d8ee61dc40688e7ca2d311ac1c28430a2cf109c00c8561010214ea8b2c67d0c9d2a7633f8a9ca2c7019c1375161823e36428afc00700d9457639987caa2530324894515b815a039a8acc6c3128d454e0699152a2af152c3cc51558ce2193a8a9c0cb0a75454604382b6a29f0f342784831906220aa168c2d103ea0d2a8a6c7230f852156067803e906f118c72f47f7893617ba365c08b1966002a2e5c5b90049106e332906c859b143c83341ad828205e2051c50d09e101e60a7864e8087153c62788e1117a29f453a88d9102e303446f88af11c61b2483686cb0c261d143a3839701ea06bc23e81d30902284441b88550fee06b420d8079008639fc16685cb0145452e069832b0b5a00928a4c5a10049451e0a791458506099a8a1c73300494506216913f885e0f6a89ec44b086544ee27e85870b9944e64ba91378f02253a89ac973022e24626a7cd4f122d44ce1398279122d44c6067833ca25f150429c80ab012144b60098582a25725e43668972a25300d404851278f8e44143e14c098cca0e742818c08a24b196c32c89a2a00325248008944a247197432c892c99f733ec4d6854b13950fde1f883f708b5448688f85410a7202ac2288582a23f118c223849ca23b0bf42a08539015611542c1511b8286099a88cc0b30605445e14282b901fe054a88ac0d12131444e19c910ca22316ec887c72d0f85443639787c4a21707ac39c5109881a103c22783bca20f07740bd5105819e2a0a881c10b0e6d320619d8c80a18b26fc4c189c512420b3c3668279112d42660f48024a0e301a4279506f8cb641ba7f2c65b20e13c763608f1c9c8b128c84c4d438cde391239bc6591fc91cd61108d428aff1cd401187368af715ec00a857ea0e719948394f4f84f23d3a855c6cd199d3eee33290c49e2308747884e459cce391269fc3831a7d35363b98d4c9b4b129c6d24bff84f23eea23dc50108f51bae3758bfe9b1711d46c54bef894e2fba6c7c6071b1d412630590489fab1c9c7ea4f0f843a3c3a6ebc5ff1bad390e0f08e42a0cf11ac85546218c42419a7f1c0f91fc53bf601a8efca2031034232841096af2d5c0124fc5806a3f1287fc2df0f6143f615d8041048d43ee2a78c8ea1f300140928c84a1ef0b3c87ac273045543ce1c084a3076d43c61118776a1df128c3bb50ed8b16151c2e650eb89c21e32874c38b0861439e10e833304cd43960028052a1c708546428cc5000a413a6fec66b1bf9438660087769edb0b247b650df858623a2504c3db14114376164879aa1b720740168a88a1b304040a850d79f3e23a262dc27518b5435607c8130a1a70b943d950d183421ada558c4ab1561433e09f8266a19b0c8c3e250cb870e0f8a863c005218d43263e98b26a18f03dc64250c5873a430e2a7906c96a71c745a950c189b2134c25383b8a17f2c0c02950bd800e014a85dcaa900d542e62a78798a16f1e2413450b5826e0422859c2151e0542c62558c3ea15f1b245d086130576042c12250ad81ee04c2855c38507b942a62578776a14f1b643d64d3f875a34fa2acc00501210b4e16985590f39155e2ab839909713fce0f88ff29b5f09a46d7826ca14b19bc3c750a3868a03fc15c50a189621dda529c4b314a5427e1c8862ea13b23b4475888915c612e43cc8b4b87222d2a84dc2c30f3542663ba84af212f01541255095885e14e2849c1a30d7942463398a06a11f0e043bb508d87120f72845c38907c5422604782b6a10f1b243095085859e08b2836c6cd20d931163618c44a1071e240bd50818a26016a83fcf9f069941f62e284f2a0f7153c5fb507987060ef2560c665158141de047853ea0eb325c2a788c715c62fda839c483073a1d1478c8610a0e3153c837c39d20db184440088e10f3141ae1c183b8a0d309d444b506787063fba832cd81007d418e6798150a0c300e401b8776a0bf103c7968410a0bb0c7482e80a71441417613d8246a0b7)) (q (ReplayFast.packedGroup 6 0xa2c8f252cda59a32d496752d185160912967c9e3134e27ec4fa8d6d1e32325a966ccb513fd4b2e20284a51e820a8404382ad0012001429c841f07720064200869109a64b0c0908052a59327cc963c78112c94b164ff89c50b22277a961c023039e08446718052978b181c3bb440580861014343866f178a4b062d892bf996a244a95ec9c70efe27ca95dc9c5254f1dfc4f84fbd920e39666c1890c9bf3055c0844405808600241828391077a0bf41dd844f2092100420283ef0cf61a442bf8e590b62168495387711f7a4acc67b90d30f660aec6fc8cb58ef232d26fcc3bb13fe24c44f68df9129a3d3c4c952b394021dec4e34fbd9b5a3ef2953c5a10b62412429f82a1254d4abe07e8776a54f1ecc6d68fbd1221480e4f189b909fa27227ded2b90efe32d272cd0490afe11da5e2cbc50c561804021822300120edc9578449209214f42bf82ad0c8604225e2c60104463372075c54f13b1010e111802300120ccc2db80430c021a1c315866f0d121ddc0ab84a502120edc15684490a79010e2db92b30646088c00280431e82129415682a1010e14e43bb841f08de03f483587c30d22480a021c0090b6e4acc19183330446008c01083910cae0ef417e83bb002a113c82485390a7a4aac200867b0d221dc425582ad0f7a4a9c0ab80eb0212042c4888dad1aa61c0c95c92bb1202010c5e284b9188a222c4c6892b1f7a279a5e2c54f178a27644c38cc11e323962021c98b13b627bc02189e4a57727a44da89df0a9e2afa95cc9bd135227144e192b78a9e311295acffb12ae1dfc4af52b3a566107c40552b38a7a0a843d952b192a6258c4b0895f192e256a957c62b0c02088c00483b70892113c29e8477055a0f7c3228108a55b286c3cc89810a9e261a955c539094a0ef41dd844f07de11da954c2e900314a9e0f592410be217bc06287bd004a15fc21690489b1b00642138d8ca2a341148a852a5819e032415c52a383ce0d12950c56710394a7e4f9854b139d4a7600a801706014a6e3418b1ea12b12c484a529982560a1c12652978ee217ec27a84f308e2423294ac44f08aa17e2949c0e906e94a4617a86f10f5d3e6610b8f989bf31afc4f682fd077a1ad422789fb081e1b046fc528f894a3d0462b853ea51b4064125528b8aca129472487ad0dbe2bac05480b31e8214fc62b84d68d0b1dac3b281d903761a1410541ad823a06b2944c7270f954a1e80c877696972d2c47052858ee60922941c5fb0c9a19543398150a50312bc03284f8a4ff17ec339927d823e2a125a5cc0d10ee1d145a583e8a4f7049c12652798bf619cc3274dcb80ea372a909c3d1242549de0f38150a4eb0bf4205527398ea2fe28e9c5fb23a549c619d85af0f9549be3618fa2a4db17ec3388e4ea4d72d8c3608f1aa4a3033410e82b91a0e06fc0d252498b7a16ec934814f24a21dcc10f9248a4a3053c137925109de363a934c221004a053c8b15267859243748a7cedb05312aae55587b105e62baa283c507229d49960748376a4c7003c0b9526189aa351c029525f8bba497a50fc67f0796287a92fc5d909a1497633f91b8a4b716b47b25259820e340a0eac02507a6075292bc33b00c609ba8dcc73123713e2e38e8f8aa4ab0f5c005525380d2450a928cfb922c6450c77d9249a492002a7dcc33b1f71493e167834ca49b0f64925c32f06620092848c5fb212149261eb8654a48f08840a7832522c5491618e82b29b0b0e3c6c28434a487019c77d524188ea034c537523f80ce12bc27c523d864e0c94012523b8e561ca401252398eda1d940e3820a941716f4034833b003e32cc32581d5141613e291bc42f22f148d60fb9233a0a22392918c21504fa330a917c1f7199d48b610a827d240948ae0a78e3909f138de2a18e36a453332c3a35227804a0ce484c87caa44b05ec0bc81c3041d488e39687caa443085413e911aa43f00641da84d0a43b0054056849b0be1486e302800aa433321402a9217802604c290ac1c30419484e33f8652a42311941ed520f829e0ce413351438e62450a8b3c12d208218d20eacc75095a13e20d7c3330f9504ee2d2916681e703cc0ea81af0275483608080fb02ed482e10c800aa41311643f2920906ea02c400c81c1056a0ac466d80c1044a157c049520988b2071c00c80ab1fe20acc0ec8223041a1b640d24ccd851a0dc41b982031999481e64987c50e460092902c14704d5480e01180210032024c216875d04221bdc0e7475d8ec61d740e74a8b85da2a2a798c81d206a02cc7984831906214ea518c4a5172620c629c8087146104ee09d8831023148063b886bd1186390a8ffc4b300152c161a58b05045547f6142800ca3f714246024d0585ce34128fcc6910a2647de14287929e2717e478985eea3eb402409f800aa3e7144c3468c9a9fcf1ebc7f387aca3e315141ce8def227547be5b18ab31a6947b60df81a6a3d70ce48ae51e9823e18ca8f3c6e10cde3764327916901fe1af28f2c11d0489478e3d88b390f5937763278ddd0ca1478628887ef0f21477e0068408833b0674012514b8f86452c3e251dd83821eba8edc5c10f95476632a864f0ce20f6a8eac7330f89364e8ea82f505ee364a8eac775049647542638aeb0f65475e15b80cb012547563ba805104950b7616e82db0031474e3388b56901728fc3d94415882a202a6c9c7710032) (ReplayFast.packedGroup 6 0x10049b25371894a4dc4269837f1d82002c348822126f300b48275375894a19ec9b25371894a4dd429e536ba4ce4c9c986937126d60d1c9a993778b3e32e29bad2e309a54dce13d8c26a6e34c549339327261a4dac1a3802303d607749a587ed0ed54dbe1f783a515364db6016800aa6d74c54933932726ce14249b4c675257d4d9e3f68aa8a6cb3b0429c536389e63014012936180ce4d5e1e9800aa62b499c993930d094a010c1828343067e4d4c9ab931526ab14449aa535f809e002a9aec3ef25d14c5601187f10b8e4c549ae86930a120a143c8535d87de0e9454d935b80ce002a98ac7f10b0a0e4432b881d0a121e44583867d008209c498a89eb13f22644500892f1e3a27f298ad3151aa64d649ad861112e63db44a1535b9156200447388e10f724c843838c7aa6b325e47b68948a6af4c9c986926706864d4c0ee81eb004612949ab935926ab4d5426953598bb617743b553578b8e20749aad2e3251d4d4e99384a50046315c29c52e986fa0f6a933d327094a010c94780cb25d216dc3e087bf0b4616cc586934b004a032c97183050722195c0ee833906561dac933837d0706195496fc91112124b7c9a8c983269f1dfc4c552df9aa6184440088e1213625bc3bf8974a4cf01cc1c88657001600ec2698bdd08021e2c33e8c2711ee4b7c933897b13d627e44c8892f134a1b045cb52679aa6499c4b9891912d24d361678f4ea4cf354c933534b87fe113c24c52e9a64e4a3c06592e3094a14e4224837f25d14d2609981ce8da319f436853478a0626f29a2ca470a7e4d0e047800aa6830aac3bb5327a64e4cfe17e8043148e14fc04782ab2673002c1c18776a66f1dfc4fa532780864c9c17e92dd266e4ce469c8025148e14e499ec5b1267719ec95f533985fa292299bc2fd266b0094999c5b71a294cc63bd92b8a65b27b44dc89a7140227fc7dd89e286a70d4c2fc532b9dfa13d2993c2fd0086291c29f9327003e34e433d8bdd1fd21eca993c01f05fa010c523853f1a7214e4993932b265a0c9497d52e3805e4b8a996c2fd148e14fc29c932b003e34e420084050cf64cb4997c59f257d4cb698f833ea657007c69c83390b6619ec95a532991c2426a993c01f0d1a34e2992c03500d94c8e3c883590bf13b0e4f589f91d8627f2990cd530f354c7e00f8023261213d42e3531d803e008c98484e70b8d4c6e3bc890a9adb35b4500531992f6252c4c88da9125d34e61dd83bf000e34e2341c015002e0bfa202c3ef06fa0eea021c40500861a0c9868025066a1294111832f178a35a298bc989059e250a98ac9ed129a27fc4c98d6d0ffe2872977c9ed129a259c49889f5132635cc13a82cf112d4b9e3c38d58880b010c341930d004a07740f181eb161a1294004865725de180431583b30d6e04249738c57043e4a3c29c8405015202943d9930f1b1e1a0434487850f160de4989c911121e242c3c0931192a2253c4b08917058607dc38286c3199d4c3e27283daa61b034c0658b92a61707dc4c45309864a096c3f88790a60f4bb41928d68a5cf129400292e7251d4be66a992f913d54c163be895ca60722b4463877d12a625844ad89631bfa245a977d2ef0c164bc2977c01f0d0612940048005251e0244971801525d34b841dc46838086002497492ef0c0218ac52f9301004a0234069853d18ae109c0d083b70d6e19c4341873ca603088c0f392ff8336042297ec33700494bbe974804300120bf41dd83ef25de034c0128335065e4bee33d8d68a5f327e436089fca5df14f429c808d095600940f5833525dd4bd697a92caa5ef1de44f952f58ef224a4979c9f113de3c744c552eb8efa2552974c04325d21a1c97552f183d6078c35b52eb80864ba41f78009077a0bf496e8015000a009404881eb25d614fc25592ef9b1e4afa976c931140227b44fa897d13f6264c4ff81f70e0a0b0c8554d699af235a2975c005012214f401281eb190216cc6c792b4a5d300241dd83b70c0218ac00a8449080b101496ec0d3019614f2202c005004a2c3404881e30a7e1dd408440438086101496e8401004212940028f4125cf4b8c26952d9843e4b64028812100314b8e0538090a5bb010c96e840525c612940108023068e4b96300821f0eed4b8e0108043080a002400283b9002a02447a052dd880a12940218021000a16dc29c8f4108de024405392dca5c3100426952df93ee25e44f489fd125a258c3648c5b8592316a96ec4a509a61e143e152dba0062512960c65502021dda202c009258218043158405083e3ae2969c92912ea262c6f08944a55712ac2784405a58218ac3008043004600840048005080a0d1c9698eb9002a024495552d995164b5e13d8244a5ab10041f784f0a5a7087c31586010046002468b8671029a0edc0848017034d1016960862b0c02010c0108009000a1014967c091002a3ae2960c0430042002400283bd05fa0eec00a8091080a19ec955d2c10a7903ae07589ae880b16dc29e404384464aac2528a5d2556129402180090d1a19d41dc8449080a4b0429c52cb8ef22792961c6151ad6251c08b892aa55f32d44e452ab808600243468681077510162db87232555010e1118405094a29741118405094a2f147a082a10f66021c1568043000a0e4496585b108da168482492cf08021a441d784d300324abc96152cf8cae4b3696692bca3cb)))) (q (q (ReplayFast.packedGroup 6 0x4c7419f92fb27554eb65458246a7573b4c83583b90caa1ddc00380090d26089c1468127151609329a5d3a50b62034c02184551da64bcc25284c909ea00940f5855b26964c1c8db868d274241ac99c8261067d4e96983804325e6132425284551da613c499d93a4a7530cfc9d3c7f1160d4e96021845525e64e8e2528ec10772001c9c853a18fda3b9a9cfc023068d4c1e02192f30aca13242ad84a508aa150c98380d30f7e1f042d985b726ba2c349a580250f22077419c832b0ed64e7c0038009074a0e0c3bb8655044e0a2c349539f8722195c1dc86910cf64b249ced2f90f32348c46f8861115e18444b9895d131227a486f8926a7371ddc9cd8d45051d4e6e0058219051d4c1e97984a500864c1c003939786fe4e42983d2f3094a4cf402191b70aca13242b3845507720fbc9559307272e1a34348867b27361f643e1846f0a822f74048539b867a084444d87770c1a2f2c081810701fa01b40e78a9905f5348e97c8d22a7332f2c9c85397a67a00929c8c3530a814cf601080cb18ae1502983c04325e6159c2528023003e315c2a080910cf62f72979c04308aa0bf42028b6d20f20efc00384b108020d4c979855f0a82034c983933d0b8e008c1a18347267f1f94554533d89ea1ddc986c261171d4c1e2588009000e1efc2db8c810f5e3ce460e52f3808611541df907916da101417e8391261a4cfc06992f3267a0092979c6570d1a1a4433d93071ad21de4192892925e6279299fc04308aa0bf42028b6d20f20efc200930d096213c499d530d800e0d4c258854101a63a163e085b30b6e2c3464086552569348e4568ae30f323b0a1a9c0ab01960242021c0431d0a0d4c99f861d25e2348c1d6930d27324e4a691d33f0d0e4e441a98e85270a348a9cad04504954cfe99f930d06a64e449ca92b71d0a010c9b29396a7334adc00553979d82348a9cac3531d0a0cd41978f5d1ad14e4e529800aa723010c742835326c7294c84a800aa67f4cfc1a94d23a482348a75fc68d0cf61cf2691c6b50d721dc4156853e86a73afc9868e8506a618749788043075a4c549788d2300153afe74283530c3a4bc40218ebf2647034c98acd8b00493afe74283530c3a010c84a86871d7d348e2598d2300494b86065800b096614ea75fd385262a0eda1a9c35300863a14991930d094a4cd49b18007004a3d0423a92e325c23afa9b1c0431d0a4c8c98684a526c64d961d2800aa6c73b0429f8091002a004c8b9d06b22f13afe75f917307714cd625285390a763b0497192e086a7010c7429323261a129401181eb03c607749338a0f1d7e109c005840107de0ffc26992e3009e00b40268b931536006499a85c70d2204cc0e783531e261f8c9c043538fde0d4a99ac04f03ba078c19587bf0f5a4e043488132a6470bf496e9267004a291c29c8d8b08ea41e48b9c01722e54c5600b9178a4cf07ac6d391729d0b010c9338e85262a0eb49a1928ea62b010c933862b1d0a4c549b2861d0cde1a1c9c293351ad2087461c531f94a64c0c29c53158046078c0ee8a4718ae41dc29f800b0542021c1d5931ea56f00942369077896641da742ce8526ca499c02192b7262a0eb425283b3076a1a043379363068e008c005849b07ba4e449c985c70a221fbc9915393903a142401684f4a72319bc9c7d1fb257d4d8e33784a5064a4afc2848e3b26c52f7e10d8bde9deb085413d8ef504894c5695b9267262a19bc6b4538d8f3a153c4d98cfd13694e2e4fd8a011372269c4ff89f520ea278a9c4cefd09f14dc612692e30a7d4c567428325256e4d9493380430cde1a1c9c2931526e24afa98ac66f0d12054c141861d0a7a4e24992826b0eea4c529c4c4ab26294e1e25084769c97392c4a64f6786b63d9a9c2c44906fe0eda9b0c4f326c24aaa967d1290a794ade742926700860cac30e8a4726ca293c98a4e85a6ca499c30e8043259e0cfc1a18023148e315c95b87b30a7e02a47428090a56f4b3c0218a47067e499c30e92b7075a3a140055381809e013417d931f839e006295bd38126ca4b3c1a180230086291c93383910d0219bc3438b2d257e0cfc2cf931f09f64ada9c1c215198a09aa9c0d365259e0d0c0118c57008634529b7c9770d8625e29b5c9fb0d8627fa967d2670c3a010c96783ad094a4a3c3bb803b00154b3e9b292670c3a010c18292cf0f7e16dc3e085a30b661eb462b8b0d26ba19543408687148e14fc0398c811222240447d885990b225fc4c6898b1ff7263c83a898690b30b0c14c8859181a3fec95853658042315c96e5355857a0a629a9c949128a24e44a0894720ea24ea95bd2b725ef4bdc50052b7a63626e44fd89e3256e27fa967c043259e291c29d85390196315c993c02306794b3e933862b0c3a010c19d9315096212cc98192cf0a794c563bb853b0a7200ec9815267a64e499c021928f011e0aac98a5339894a1dda98ac4a526714c0e1bf800aa4cf4c9c9869267251e1eb497187851d79499e993930d094a010c933931526d64d941a3935326aa4c349b28347004612942e3881d26de0d1c01185c70a1220741c89303165a461c27a5303a5f2195c33e891326064dfe3be861112b94d969b2930d26e236da9bec21504914de69bc800aa26b44d449a537b933a279c49389d91bfa27a29bac77b12054dc61928e3a8a0b14149b15365a61a12949ba828326e2) (q (ReplayFast.packedGroup 6 0x1df44b154158d72008c0d14da78e5e369aa09d3f10015504608d8108a7cf14e421684d3266a4f9ca07c01f0e7950364bc8beb1291064e39781930d6d502e045800aa8131b3486e5407a512180c68b8fc70b721eec7ea86b703c20092a02c53d0be2030404853ffa7fe0092a01c61128031ffc86e53ff82864c9413753fd8f964fe429c53fb824e09129f0c1fd06e11c4e389928f27c2134a9fcc46f18ad45262d29148a7ef1c4c94784d30b724b8a188c9690622253a9fac2c905354fce9b684f4a7e3182c0ce86b6a7df182c0cb86baa7db00649f5c04d001528a627a877700ce28a29f4c53927c214fa9f3c53b140600bc70d800aa7cb1dec4e153e384ce002c0a48024a7c3033497153df829e09ba738c5b10b6a1cd47384d6d93da27ec5008d6d0ffe313a9eec77d12c94f6e4b991350c294f664b9830d13114f5e76083b908aa14e29eac97b061a26429e9c977061a26329dec11712954d062b28b6c99d308043b547638ab62db2389c539266a008462b425f8c1a041c01281030e4a1f143b181ec84a74bcc3ce8c4f18f5010e129825f09620dfc1c18ce9267a010c337934087ff0ffc386870713dd0ffe4f8871313ed010e129825f19d212c499e838306fa0dfc0218c3f07fe4ef471d8cb8a77b30fc0f581e70caa35a29dcc289048d010e129825f19d212c499e838306fe010c22a83bf0cf612c49a0c3ff165f30fc6b443ff89624f249a0425f84a6010c22a93d104be0ffc30e862b0cde1a2475c84a5236e30bc9dc43ff84be010c22a93d104a63b4c1de83b9094a46dc1ff867b03324ef49dc860b165e14a49c753c5865e0092597c6b903d63afc23a8b2f00154ef619a83371a26009212fc04308aa094c12f861d0c563ae425293c29c7738ec8fd4c2f866a0c8c10893c484bf010c22a93d11ff2094c2a183910cae3b4c1de83b9094a15948db86910cf64be4617833304be4b24209879911be238445788bd0c22279c4f48d7113c930be6b4832f277a4afa12fc3350646084412f93c1185e1dda9e0c2172781097e12f87770c1a065452f81cf0b6e0a842a053d18d021a341dc53cf83c607740e74f79865e08747bc53cd8a8202ac2c14ce987060dfc25886bb25e2283c156854101a633a29e5c611100222b447088c70e8e27f462789f6a7930cd45275341a68215029e3c1990d754f1612f8776a67b034c99e53c3947a1dda9e0c22302654efe3b9860b27414ef61988e3b2555344e2db872d1a254eee2d992aaa72b085c9ca53b9a5e2066435b86bb085a1cf29dbc0cf00494e6e4b086c312c54c8e361829d8e0a3e8a12fc2a9053a073a129c04308aa097c30e862b04a64bc49cd93230cde3ae49d7cd69094a3a9a991c00926464e427fcc4c91ff14e6e129825f0c3a4bc4315804308aa150c9db93910d0219bc3448eb9094a159c2b291b70eee226c9cb93af065a4e6a9d7c30505f608440e7817f193a23ec96493a3275d4ede29487c10d694ed6122824d043601529cdcc2b15da00929c8c4b127214e5e3bb8d61202d4e46003842f2721094e12f825326114c3633792be96cb1f945b253098cde4c1e98d89129d0b158400c4c7181a616c4586802503d61952129c25f04a60df498480d30c3a3a12129d3090086149c12f861d260e0ecc26482530cde4afc06985b10eee0f7498684f484a7010c98384c904be4c2406985270c3a1efc2db86890f2231c43bb825327354dbe9d4936f0f314c260219309000e12c49cb53ab84fe438a9d4cbeb273f25245fb8946a69702d405b824aa613097c02184550a864c1c252855b076613242b2934b261219bc9d4939f07ba13c495f53a9876618ac9d4866f25ee4c6c4be89fb13ea25344d389e313fe4c745f553a99dea4ea29cfc021273d4e9613e937ca697010c983856704be129430e933d1d4e1ddc615854118ae11bc01187c30fb20cf298ecccb192d4a665459298a62b07ac3e153098d02097a983c25f0c56187402184551d714b361ac835b0bed3486084800a868f0854125425f84be010c690852924ce034c966855b068e4c1c2e38d17257d4c1e0698a4ea59b11545b6907900124c52690c34704be010c22a8ed3259a10041ff9307094a156c2b384cf0aca46dc1d2931d0d1a32e49a586910cf64c240f58ebf06863484216889b05063e9c2a0912904d54c266898e1b004a4bc4933800b26124e929a5ce83269534860cb80250c1634829b9c21526e54d2e06780cb0016088401f531d8086097c9669307074a133c1ff8401068e1154769934b065a0cac98e534b894a4d2c348867b275607ac3de833d0f22032c14785411ac21ab49d9cd4500154eae8db8565094a150c1828e1b0f861e1c9d580cf0196002c01f8c3d0ee61adc0bf92c9193a44e49d8c2c9275f2fac76d8296a7570cf49789267001601c49d2c7730a5e00fa9d1c2c9058624da9d0c03f00154d2e19d8339263b20546898024a60f0bf45b6800709624e42979c97315e22622966c45527460efa1a3c25f00860d1c06985290b62499c01243478956010c22a8ed3068e10042784347895611541df84c909e1097e02184551da6195c97984a50ab615948db9307274a034c98e85c70046119c23a8343068e4e8499d839120d61ddc12f865525994c769d280d300864c1c97991b70aca1324267855b094a115476985b1161a13d401281eb2696) (ReplayFast.packedGroup 6 0x1f3463087ad0f5e11545b68a430392187475c4193808610140c98e5708020fbc55a93bb1d3b30dc14192b498b71b3462d4e57894a3b041dc93d7002a11548be85b90b6e4fa46b7802509a62f743978b418f0a1f1255ac1930086101494e8e570722195c3488b41156a25ea5a0c691008610140c9929d1cae0bec25283911682150c8db8e9d1ffe25cc89a897512f244ac49a89690e6e1ffc08a4fff85f6518c46f88af108a500c7ff89e9125a263c6d48948a8072794494898b1b5225127ffc6571ffe500c97c92c313ce249c4c4829d1285500e6d393ef0422054c09981cf11361ddc13386af26231e1c3e24e9d8a524c443e5813327f21ab407d877696831a44200929d1cae12941c8871309a601049f48e9d12e6246489a897512f224d44b48737059e09e45a04e9d9d3a27c44f28929131651d44a24e9d9d3a27a4496898f12923ba608b8ee91b513a7632b8e9d193a31e43669402a6271ffc3084e9da62600c474e546984e234ea989c7770d5a182c3e2936d0f0e413a94ec7d51f562b1e3e285b90b6e2b1a72bc4a51cae3b041dc8693002a1154341828b28ce4fa41234e5787de10049dd8691094a395c2678ff925693ffe8368c789ff3085413f937d0eee03f46134e57880212943898c0b89a62c0e6b0935e8327101425280430c3a1ddc0c98b030fb23fe43c5929d28ce343c29f4b038fb2010c3e385b315524ad20c9c405094a18743bb86870d121a0431580431ec60e4432b8b0305f6395c2a18ff9236e5184988819312d625ec4b8897512f224d44b78969078a120c28082cf07d221cc571879c8327064c44d92c88327518495d8c0b28c20bec44d8c9d17d6238c47288a7100a4c4c113803b0a8216142dc85b7004a064c7ff5313820a4fbc0e7821103be1f2c2c28fffa5264c4c7ff8920a6272f3c47f53118a521f2c9fc872f0d6208440e74e57880a129430e86810d121ddc0218f6316061a1c1c886571cae1e14284878b253a1f1c3e294670a7e39e42db8085264a4264005826d020a1aec989529391f64a4c4c5830712bd4a4e988830711f9395e252946109a6010472b896b123225ec4b8897512f224d44b78969078a120c28082cf2525395e0188e570016087c9644e579cae4aea9a3c77f1389395e9d180310082395c494898b0016251413c821f045a257c421886111d14a763c287c70f8a50942dc85b724171cbc0124e57a7460104605889b193a395c3c089569caf395c48e891b078a120c28091332415395e72b897f12a20f14241850104ea482a72bc78104f2254c11683c50906140472b529384f2482e72b822c9817276c44d946e96073514905440580863d8c1c8865718162db41de83bb05fa101400a801708021a3434893bb268e1f6458187c70f8a4a742dc834f25254d1e7b1934728d2323e6478973226a25c44b6947912dd323e64789af136e41b44da4c8fa8e6323c4f5892f138e252ca3ec11728f1323ea3188df1112323c4df9477a0da2712a39d47713bd51a6341801528ce005ca3980170eee12cca34813101ee3c0c95a547989fa2afa9a3cf63289a4d1ca3c89af136e26c44da891f130224eca3dc6cd17fd51e6a3694770a9e2ad64f5892f1322252c08b8ab51b5151de4f089d9124a25044c3947584f234ea9a3c683002a519c00b934728e71dc49f4824b01fa3f4a9a3cf63289a005c3bb84b328d2042c09880f90d763b0c4d789b7135a260430a82c30ffe4e32761d2f9283a51b49a3854f125e26444fc8ec303ee1c144569429918e1d1a9a3c9e113b224944c38a69058642ae0fb90aa9817010c30e862b0d021a1c75c8b7d270a0054a33877718161f643e387c50b7216dca1694290e71302e32b839100863d8c34086870c3a2df49c2862b1d720054a338777095612cca34947318152aee6f1896b12f625c44ba896d12f22aec4b74c0b9bc6302c25c94309bc7378c4cb93471351302e445888910ee237ca318c0aa8e718743438b7d270a18ac75c801528ce1ddc25580431ec650ac3bf9471a83a26c2a15d42b138d51be3c0895aa8db27f42a789dea83b50744f9546b8a9e2442a34c015212e1a0c1448c84a8cf1dd429f8e7918553d8e3eb8f62a8cb0f7427b54638f3a4e8c49a8c1312d151869dd8cdf08e60f72605c9f3138e27f44f08c0b134950de9d194371269517e95e945d8f3a1e6463d86c312f22bc44c7545b8956167c29c4fb593f227747da89b2a8b313cca2bc47107b951563618746a8a712ac2cf92d4a8a312cc14d544f806a002a8acd159129138fe71f897c959b12ac566544d92f625c42a7896ca89725d4186898aa8930344064853ca88b1694a22853ca88f1a1435b5445818217d2a21c0a518553ec62168fb0a88307ec0e74d21833a348213ec21504fa0912a1fc0a9185550f621685a10a71348635b90991a4150ee84c826ca87314ec29f85b718ad0a6e0129433001506ce3a581b30e89075e14d829903ae06320cbc6b1032e14f404080189577120c1e28fb515760fa2a1bc2cf12d1343e0548d0ea86b1eec1ba54338eea05241375431936250be3bf89a8a85b1dd46c88a469fbb02cc7ee542b937a153c4d45429a70a509ea0c8024a84b315c9fc85b70f91508e4c7830712c54c2e9858926a84300946c7800aa83f182c9b654058b4a5012a0ec54f13b5506e1438248a8331ad40f286baa82f))) (q (q (ReplayFast.packedGroup 6 0xfbc3b180431c1e41dc29f82a524c61eb43e687870eee002c5e2810304ce35a2931c763238a0fbc6908e0f0a7e0a940438e7920ee097ca508bc5294616dc2d98025156a1ddc07e8103294a498c1de83bb002e100474e8302a4c7498ca53c401200a134a931c3b90d26005c18181fd051a498aa52c7d51925528e3b183ef238a3484707853f054a0aeca508bc50722195ca51946da8da4bdc3bc89ef29162792a51c61d293319bc5974df9987e37e28e2cd2107de1d8c0219499263e46f411191c4a943383c9a254999c1e4d1411182b1292f041c3bb4d2187de1d8ca4c949714a614e429d883114c602340e4842d0016182c690549780861d8ca4b934500861d8ca4b83ef185a527e51d8776a9331d8c0218ceb29324e4a75fc73d1d7e19bc760549d855e1aeaa4cc0430ec633aca4c9344a9371aec1578776a93314d451d82b2a92f412429a8cee985b1dcc29a8c2c99d7088c6755495854e1aea677c22319dd51b64f689fb2916280294ec9f3258627920b8c13f04ce05c40844ce98e4a1f7467451bd8a7214ec22491bca3ff023415c4fb588e211d432a4e718446181c94e814b004928ce0ca810887df1d8c25284b307de0bf473884ab094a514c95f84a507de0eec348868d077a005c00a94530ec6097c021839114663d8c09b84a5096612ac3ba87710cae4be4005946d0fb20c0ca1482b1056618440bf8533115622cc6d687cb116e200c3818fb514fa243a1f7c4a509661d8c34393851ce21294255945307de1eb47fdc7cd257d0fbe3b884a50c563ae400b801528a61d8c12f804323fe0fbc25286870d0218ac25587750ee23d8ca3687d906060ac4159817f0a661f2c38192bd121a4d4c3408ffb121e2fce3618bf319f93fee34386810c1e0b3c702897f1ff62602a36c7c70f8a16dc6c88738a8a719bc33d83baa7cf058c0f653bda77a24ba72bd46d136935961678cfc827b1dd43b8813c99df068415c425f8ec6010c10b8d6504be115426791b7208a33bc9ca425f9aca12943b182171cae097c20084cd0f163b04124877720ee03f4005425f8ec63594252821709a6013ca488d65094a134c02787631cae085c02193e71d820ee49eb917d04be16c41ee94532655097e3b18d65094a395c02184d327ce4f5c760825f257d524e10b877684bf129473c84d3009e085c2db87770016434c10b86572092041c12f82b112224be415d89091dd620044709320a7cf013c02893e6a9232f1400553e7842e0ebc8228019238a002a72bc217156935966b28b6d0d0e2df26b2ce5708020eec31587630086359483b82170f16321209ec025027a4a7272bc7630086359483b90d30722195c72b83bd0776005434686910cf64f9c005904929220aec16c948fa5f250a43088801115a2384463948f125e27cc4fe89f913221c146605491842e0ac407c9096a91f2e843d1948d920e153c4d95429a5f227944f589e9124e26244f380eb0e0a07dc6919428a91735ac3ff8ba0a91314cc15c54878efa255aa40c08d0b4a14f272bc7630086359410b861d0d0219bc34393e71cae434c1c8946129024ae66f192b9257952163bf89c6a5734ae43bf948393e226c44f7941d1889520683b8e70a8a72bcc13f944927c54f9e7b1945b257d4bfe382922ea5f71c1c4b1529da5fe0092738d0490015386e35a94190e79359610b844905fa411431582b117d24e540478a03032a4c0a3b1c043032610143b193410f5a1ecc3c287870fc21f8c3f2929d19420ef41dc84a51d7a1c4c348867b27d202cc9f3846d003235a47388d650b8e386c44d80d1209d4a763b1840526821eb43c287b31e72112494e84a527d23af294ec763080a4d043d982f71e72112417a87ad0f0e064c02183bb0d2219ec97d946725391d8e202819328a61d8c33d8ec107721154a3a85090f1632e4760801508aa519c252804304d244a48be54018efa4dfc4b289332802253aa3ccdfd13cd5056a24806c8ec71d8ca2984a5080a064ca0a868d27a23b0400a801708aa51d428485390a7e39e46b785c7000a2f74011871928f1358e0118d62a8d32e8448654158ec6514c202819328d23b041dc8015002e115425294750a1214e429f8e791aca35bc2e38005282a2f72a3cc1a30d7151d625293e909a551a6a2984a50326010ca3492bf1ad24b541418e70a8d31a4420081930ec610143f8947928ea4bdc3bc879112ea27c44f2892928d22512a3cc1930ec610043f88b071ad11d8ea2984a5080a1d8c2888ecf28f219eca3d547f829e099aa3cd4530a223b3c2028763094a51e4346947aa8f3514c2888ecf080a1d8c252947928f73b049f44c5b93da25f450089ff1262253462d8966a8f31014a2985111d9e1d8c5a08193080a514c1d785110ec6129499793e6a8eb27b44be8a0113ea27fca39c931129a51ec4c95453880a064c1c8865707761a3433d945321864bdc3bc89f113ca26c4a0e906ca8a710141dd867b0326514c95f50c393da28044ff89b92186278a9d7c289042a4a7678190ad21c53ffe4b189171bc2254272bccdd257d1016202866f0c3a064c9d74b41894a4fa49478c5700424b8a55ac61d0eed1016315861d0326101475c463b8f0e3c4a202c687270a2df430e801528ce1ddc33783ef89564afa0c9c04307de064c337867b1d820ee41dd801508aa1294a3393e90eee134c31d8b4087df) (ReplayFast.packedGroup 6 0x14a422a85430722195c6ce8583002602c405b8da720f20efc348867b004a0d3ca0c942925f218444598801100623847d8945d136e36b425c4fb1a8524be4308880111c20acc10b821d291e4b249cf82cf189e26326d3c169008636dc7b18d9d0b7216dc5638529072218743378687004a50646f192bd0a8624344808c45121d36766db85b726ba010c7b18ac702d216142a183910cae35ac6ce867b280e4be448486111166200445388e10f323ec26cecac71b6e35ac0b491b7099e13242dc85b700863d8c29585290a4e150c1c88657228e064c003800907060e9401287770d26369c0fc8d9d0516049c816824c9b3b4be42c282271a460a140a188a10f2230dca2f87bb11be23840f688af117a05fc3088d9d133a27645e789e8a28f3c9c3b993c70722195c0128191056a40b615d92f91222242498987a285e31f941784fb193c226944e38bcf13f93b0e1ba878706dd35ae0b4852b00860eb48db8d398ec628ee12f8a3b1e4d2b1e0b4852b0a52149c22a854300860e4432b86810d1a1a3c33a93d11da641ac1df8007001213242b384cf236e159456393690b6a38ec6d28777283234e46b58ff900d535ae11392f71ada095c3c887ed28c6237c3bc88af253934e661f8191042e4f0496482b5238a4bbc15d92cb0f3a522c8de88df1256045c8164ac78faa2b1a647c1e503c2195255dc5b70b7247540124a6183c24f9a42cc2e714c11c4e79088de868f229c5e7425f8446065415c416984be001c258837f07060a4c0b4853885271ecc29f8e790eee0a947f441698e26097c1bf83831a4212c4004800700860e4432b816905263d8ca1c85b70b7216cc9f48d6f1fd2009400980a510b22aec1d286910cf604c41a792b5068e4be4a148611116a212c647944d1d86500c48f893b17fe26021a7c7d906ea0d3c3e24abba87235bc00a85b30722195c1df93f70f0a1e2c8ea94a325bd21662dc84b12872001c6b7801500e63d8c1bf85b3070600241c8862b074e0eb43378689156a4af442c8c251a72195c33792bd15764d4c164890d1ad623846068d83120d35aea2e8cfd1cad34e63ec82832945216632b8227265e240447d88592526508a149c1690e26161412f837f070634841be8009000e010c1c8865726624ae469c930d05261004348867b218651b46b48c5b160e1fc410a8283275e004c02a8c2698b74bdc3bc897505922512149c391077e0054a3382930cfa52646b44293a65a4dfc00b801525f2195c3498131228e1a0c84b8c5b1f62053c32a87030f724f4c6b588ab100222dc470869d28c64c84149944ca28f4cb49bf92f9228e316c84b82bb26e14dfe97c944113f94dc699088df115e4dfa986c391074e4c32997c28915164dc2986c66f27164bdc3bc8ddf13b626c428194829a734ae4998837f09624c3469c867b265d34e600f8d38a61b167c986533b8f220a140354c5ba5f2500462d5331a2924ae4a54930d26760e44959932d1bc64cc2a54c5b10b6a009295cc37f0962001c95c543588ea1cea95cc53f27d235bc9508db68aff16940124169a95e097c1bf84b10a7e021c73c8713070634840b4857f0b6e16cc01292b9286a0e0c1c892f90cae1ddc10b88f712224ab446f88af0c222422a1ac3830cde4cae61f92b4a5730e0c1be83910cae0eb41d283a925f230fc3bb8019042e0a9415794ad03f219f40e7810b257a242430888b5115a212c46392db256243dc9a8457f82d252bc12f837f096214fc04387130706348402192b90afe4caca1a867d1ad20874a4cc285223550d61c184b10722195ca1a83a30cf60064a47819105760ac410e8d68a86b0e4432b932d25f230fc3bb8217260a18443be88011266259447092aca6570e0ca4c52b989620dfc73c94a882d352bc12f837f096214fc0438e790e260e0c690804307224cac2db85b30fb20094a5891d5286a05a4a598691257152cea1a800902661a4c1d191c482d31f643e281e5074a0ea434982dd19b605a2995d4af04be0dfc258853f1cf2010ca5980230b8e0e0c1be8007187e1ddc15294b50f0a4caaa5bc95b0a9e2552a20c9f9134a26dc4f5944113c152d666d806b06e61e2c27a54b3896252a601285b1295152c610b82d9051252aaa57c25f008612c47b1859f29513ec697c88ed11d622bc571861113d627a44f389431aca26222bfc38306fa0e4432b83ad074a0ea400c94ad0cfa07e42bf8fb1057651b2a56c1910d261ddc15293c1039e077c0ed8654a9570ac40ec8370a9530e0ca53cc3f197150d631583ab238b0b748e280189d2b16d471d471384be0dfca1a868d0d0212c40038713077e005474a4713808619d438985090f0a2b1c95f471384be12c41bf83831a4250d43408712a947343c6b7543584be0dfc2588383187e39e4a1a93d5a7aa244aa1ac5b727b3529401253d58cea35e269ccd390a7d42fe7ee90be89ff240c27f88fe9ad74f646b593d482d305a40fe943482d307f41b7816903d9528636094418e0e41caa13c93b022e247a9f3c1db039d4ef682282b0a4c70b6c8e2c191288146f64a1894b2916251a7d8c19127ce073a78ad3bd13d537e63be89609a4312c473c8fb1284d0fbe00582db19d50bf62888f1484bf0fbc3b1825f1a4247149318a530a7214ec98f91bd14c6315c1538bc50392008c6fc93d7294e0bf26fcc61d0d1237e2931d1c51a42)) (q (ReplayFast.packedGroup 6 0x52b605680af048d33866709018a94723ec47e8af11221397e3b58e5f0d711d760ca81210eb928ce1118a32a937088c15b502d8ebe40b457f4e1781a6385aa4cc1e305652f0629c8bc10a79429e0c882b0972315945c890a70f5a2bfc62a80a9291f4a3c7b4548385ba0c7c1ba547d800a0152a3ccbcb28ef08943bb546d894a1342867c21f219d46fe16e91bea8bf0b840938217048948de0048609246d51064b88beb128150a6304842f1185508e4ba8af11315501e4b58af112fd40b605785f490ab08948168855004950068a884270d75454610b915100314fde255808f044a40b457782b90b6a4f9e0cf80248df3182c11186f88627089481642d386260b4a518d1b7146146f6304842f23794f8e10b9045237d4aa68df8d0525514f6e79c87b2a7a709ec10a83cd079248f439a93e291af182446b53d18aba116a86aca4310612f5e213845a8327195c1c88bd703250c560de90d485a70b4c18a53cda7961dd489653cb915a2b8c85753bd8182029605280e6a75f045c843512d91722b8c627912d14e94e7603383c900154e3e91e8268a2cf005c8b3537b809e3da29bcc9f713ba37cc3a253718042169463153698a8202ac79e522f858648ba9aec2150c6a09242ff860126f13c2e3148f0a87f313e41fc84f29cbb4c348db8e5ca67712cc60351c5894a4712998ca47180e002a8e2c05123894cbe1648296a65708542558c250bfe180430f937925094c963138192a48b08749225313a36e3d02986d1b717254b7e96f89a4a5eb10cc83b52ef871e002a96fc9950a9e266a6efcddf26654ae62db914ca54f0aac2148540a53b0b9c5215089844a4222949d0d3025a290a8e2d1b709ad348e10b808f1a46294a8dec3c9071d451e258853b0a72021c2118018a25b150c2098538a05b023c5298f27056615048db8e85016e112c2c14a15942a002a7d8c2db19e628ca7b8c77505713b6e7f885829d0b15747424e95a0ce13e238cc42d0e321ad270dd23f203d37be79391b69bbf10a40054d6d885200926b5c0172259348e2a0844b208a28ee5f482b703c606920fcc1c9060505a61448c26808705a422a81930cde19ec0fc834f0aca159c252867d1d8219d42a180430722195c2a08a3b2252348c94487c70f961e1c3ec87030c8609b497c939d125e27f44f5899103ee4f2a691c19302d211541a7866f03f23b4c8fd8db69477064c0b48455069e1294337867b20d61ddc76081f90a820ee4004855b0aca46dc769867d0cea150c1c88657293630fca5693c1054a0abc97c86d1080a073c381873103de35b451a8799279627aa51ac8df11c222bc606861126f510162588025011a15020c9c1f9008628ec51a81f9032605a422a8405077e0ef425892d5257d28ee0b48455032610141de84b103f2010c51d8f63223928ee0c9816908aa10141de84b11da607e488e80a3257d10160fc80431a4628d40b48d23147610140fc84b106fa15ac1bf8541225213e495f4d23947610141bf84b1032607e40b484550086348c7b193cc9a73030c8cf4a6194c2054a691c16908aa07e40c98a3b080a12c41bf837d257e028c9e64a3b8c5618740c981f902d211540218a3b0d0e3ae47b187c7270a12c43e693cc965f1dd42968f26958f26b42418994947718ac30e819302d2115475c84b1165d1d8e8228217212d149e4a38c131319064e0fc816908aa150c02183910cae12942b384cf236e159429387c71f561f2c3c387d90ec63b4c8fd8a3b0326001c1bf854100e60244010801f0e7228b40bf81bf037a093495e8d23158e1dfca3b4ac793e2262c4a28975059e2b1c7b84d23928625cc9798ac79db64fd251dc1f902d211543b18ed323f6149c02187c70f0e46dc2528ac7074a28ec047808d264a3c7c13492b4958f41ac9954ab5908a43da447c1270491149e0fc816908aa149c3b1c169236e12940fc8043075a1d8c12f808f0016088c55a45279da64e3a200d395042e06f49de425f8a82097c793822526050d3e337867b077d07ee0df86ba83f305a4295852908aa010c1c88657158e0d3c2cf85b30b6216d40fc81fb0d0e1a4433d9079004a386c200852705e2223a62dc2151ad1223e97a89128a4f160c8618013016a02dca368d6918b609fc6ab44018802216452144018a86195c2c180b1016e3fc47d881d91d8507ee0fc834f0b6605a422a9309077d07e60b4852b008646dc0fc83a51a7107e60b48565236e159c264834f0b6a16cc2cf8ac70a5614a429384550a86010c1c886571ad63b4c1dc906b1d2a13d400380090eee50640fc867d191e223c3c387f1112e1fc40fd92f91ada100454582271ce61c0c4878d23118e1d14607906d1b3b278424189a4981f249c4ce947913b1225e16e82b4911f1e4412b806a83f3195c34981f926761e1c3f8946d057610066ca836e869f2b1c0b4858508aa150c02183910cae36dc7b1834f1486159417887cd15221ebc3e282bb05ce06fc3818193145a2aec60783bf08021a443c882711b5a223c4e189c5137e24844e0893d0d82225a447cd9d1b4e12e4445888f1002212c9ed877f2805369e48f89b3135e2604935893a9b3b24b44da89e913be51f44a44c0f8d0e378c32b8689181e4a9c3bf8ddf13b626c46f78bd0981f27144d489bd132e24844c18bd1090607dc60788a4869f36dc2dc85b700863d8c56381690a56) (ReplayFast.packedGroup 6 0x12cca8850f98bd617f487c84ab2a2e4e5a87cd2b5182317ac344827f042a438c87c8a471821538625984b12a214cae6b485eb0d124afc13f932aa9bf1b0c4865399971e13e2976c21921f129a6038803e8bd717ac8fa8a692a9947d625594e723ea1a44973d5410f0a1f1c8c687c329c2444453751f58956539c349850f07f213c4670918b079a0f2489387770fb21e1c861860b2a464b9a861d36d184d29a6534869129ce17ac32b95430ef2430c4dc91bd873a269a534c5eb1ad2539c53484ab0d26143c27883f90cae1de403493d325d929a634984ab0a1e13c41e483cd19c20fe496a95551ac21ddc8c591bd02aa4db435686b302d20cfc0f682130386071412545eb94d2539cab586f7008617ac95f51df8a2a2c1a2f5cf630fae1f0ca90910b150654fc234846f23be0a2c3c891f5264e2a2ca6f80191782080c2f58378a3eb08548fa8777273214e28efc6930a2a477aab5ca69257e3d8c3eb87c30e5e1cb4a9e5563aa3a0092ab0cb072569463e8c78798aa53247c91789809a3b14547ab4a69922253ac68e94e714d21a44a94899d13d226bc4f3907513b154a6534869129ce558a534cc5329ce4afc68e92f90cae55aca7188df115e184c08592b504fe08549be824500820aecab6956f14d2558449089c3130654a49174a69924a261c534922eaadf26cc48f89810e0a48baab6c9c5136a21f44ef556baabe4ad268ed4e71a3a1a44ab4c9092ac71dfc4e289bd132e26a47f2c6cd1fc93476a7594e70ef2558c4f689af13b203ac4df84fd18f209fc10a95552abe1dc425984b125e6002c46f8889097601049be824701ee04843418f030e0234746405563aac64ad2ab3c78112a955963ec87c70f860cac1968814aac7539c95f865704fe5554aaf8771042a1dfc4e28921299a260c36688df245e22bc38187370f96042c64082450d06541aab0c54f09fa53fc46f88af11121cdcaae84baaabf1f645ad555d821601049be555b8a125502aacc921130624f413c8a8e96430e7412382450082042c590555781ee002aaa0c4ab2a8213caaaac27f1ac208547fc8777209e18249b654e79216539caa9c7791225554677a85630a7a505404880cb15e5553e08590e2aa9b1de44f6554b8ef226e2aa4c2bd151d551e2868902aa8b001c03555438a1a12ac580954189e2419c8c5553f804200542ae841f178154f6012833b2569539e3ea8fab29ce4ad2a9dc4a50aca32b28c6c7c3231a1f1aa9cc6f30ad21eb28c6d18d2215462e29c918b0a8147b609f941123da4772a9bc8b71189453e161909b060e453aa9ac6f5024618d2a99c97912322f244b4553188de10caa97caeb0f6618d40e482f8aa5b04ac9d2552b8fa2157c7b295212a5612cc5db87c71fd254b4885552b9eca157c3e8952aaa5b11bc29e552b8a7211bc88587c6aa53270438289c4a7ff32c43d9532780424c9a635c021000e10a40488540832f072463541718e5a05c451286a30a7a020405493ff0f7a1ec20b8c72f0e5a1eb43d987bd19420094005819702e146f61fc91bd00ca009241dc34b069a074c05e883aa37b46f40055527a79e0cf2a92c98f057a2522a91c683086538de571882726de38dc59952ef88e611bc97755218042007c39c551f839a092aa8ec7df204d546e79e86a30ac2546a9f7c54127de502a68ec72d1a39546e040853caa2722e4571951326dd4636239918caa27150c72b9471291a14e43619512976700d45d98541089614eaa8cc5fd0eee226ca8bd0951ad64da270ac4a526d21b8c70a9515837a28b29b4c42f212a4da491b5513882635c2a88c1250015543e2b391b71e7a38540de86b6aa1b10b4461550b9e7a53caa82d5050f8d54263e381eb1b85541e2168d36aa0b07ac25594e1150646340125503947206fc17f5501a5e653fe3cc879d22561b34161898ea9eb0a1c08e824ca75b0a1c9d654d793e234f44ba54478502226c1335335a66a53d28bac01508b22f02773c33700160c4e25983128e3317f438c4ce98bfa1c5c36b917529ae1adc9f894471dce33a40d1541d93625074a1154fd81520bfaa7dc44b0a8153e695c8024a9ef2e4c7b480cb25c553d65c992e31ed153ce2fe92f10d6e3f8c31a54b3885a52ca3aec2e10eb941a616490689cc30b0c571882721360a5c35f8e60a40f0ccc9034def8a5637baa78c0070865348e6b58d22a9df3da46138249024246daa46d48d13f153b662989e4a9d71dfc4b74fab895616cca6792b91f561c94a708024a9cf4ae4a7354e986721f12a73c7c31f561c946e154e59312426c4b954e18b66033c06594e10a81538e129944d01d65234364909b130239544c354e187f23a52a6fc5a30ac203942fa54dd866a536e37c800aa9b34e8c3cd54d7a9ae16dc24c5175802a005c8ba54d78e2e1f0a690c609085e3482a6aca9311ed471600991c4a9a708dc6af54d1934a4b7ca0354cf8b661f0a8bad1750031235e25888d6a99b271ca15898315e225baa65c5b925c15326a0389a4a2eb109c8ba54c7930e2bc44b854c58aca12943d887ad05ca3ce422b844d29874fa47b454c1944a15aca5fca410f6152f6269946d1cda4a3aa5dc199211152e60e481c502e5234e04388d322a14ed614382ef0aca290c2b58127276945b68b6902ea96b0c8418f8024a967230c518545fa8be46da8fac4b1096647d2a57c1a10211))))) (q (q (q (ReplayFast.packedGroup 6 0x2f1c25d8041218a2f4c9d589531ad608548cb8246a18b1dfc95a89c522064df27f2c90f1f7623fa5fac909120e54f47f2890b1202153c3c0877f02e22fd447c828523fa243c32c906d07224314255850f29f93f9648587e702e254f45e98901120e2fd6484854f17ea237ca068fe5280d2fd6457890f17ea23faa9ed3070faa1f1c95c8a6d0e4a05c464d953d1d2b12ac28780250196033c74a8540974725a44c4898d27462e8aa95c2831ad153f68908410832f4b9c12382490d06065a9d5c1710f26143c255954d042a14ec3bb92e7250a091c7fc812729f94bae10a84b309624024aab8c84a5cf00bc0538054a3db1644481502d88b240b28b6c1710f1d40b6228876e9727145c3ca4a278cc6249a1fcd2eb137105c61fc8171094a31842b2878509a62e4c26880a7008628945a0417182e21a1c340930725ce1f9e96a890a82e30fe498387cd22da05c42af8bb7144e0734816944505f254ac054958482e345b498387e70d221a3c97393ab256a1a3c34892e707f21f3462891ed195a1eb43d887710eea12cc2588ca1039a05c437d51ed87f21f343e3833b0d1e31440f585691486561c885957308de0d4c2a087710eea47b4523558783d620529d5c7e70d1e4c1c34892e707f21f3414693aa8fcf0fe49838c510f9a54143f392b4ab0b1f3462887ad0d4614f29f7c117160938869f787710d751f9e1fc930718a21c0c3e6916d0fce388487c890f2a0a242c3bf9583937e24f44c1892124d6270aac0c9430d82251aab9cbdd252155c64a18915198224da720c72d190138863f38693260e0fe43e687c718a20bc45c08e211c820cb4885846f08d255cc52187ab038e55c43c5800d08122db42588c6aaae303a41bc47e7a2da0fe498387cd0f8e1a3445887e714b632049dac28f2757145c3c85291800e12cca988540a2db4c1c1fc87cd0f8e3144948916d221611bcab985692b023ce49d593b504fa4d729d5c3f9260e1f34948916d18a21f1c885846f2ae65604ab893ab26b955ce3e687c70f5a32c4ab955818ad2290c79c957f83961eba231c0a9015e318c29e84630be955f6033904eaaf73924a9c8f38a88b2edc2af8e21158a29942299445178155e64a689a71e9a24c2abbc39d157d55d63f1855f176e1eb479c844d08a651148ba53b58fca4ed45935573a5ba2f02ab8c2f10fca0a2471082ef164e290ca8dc1cb232a546c12251df8fc6477aab5cf190c25558e360890ca5231f849488a4323c52ce659c87b0aa871a2413f861b184954a64f289451252500c69d955f04ea257aa8dc03100a90fe61fc890aa9d723ec408c2c916662044472879ca9cf1dfc4904e15894a17f470a8ea6a90b09d447c4ce59242260c93789c28bd73394a9443f9a9ce17ac1fc868725ce4b563bf89028bd70fe499285eb257e12ac96a8509290a2a2296acd69257e12ac1fc868729ce550c3bc9519271532663bc894c87f30fe464c8a890a1212942f594eb25aa5212a75c3f92ab63262a42c4d5005a498264cc911256a539c2f58c99257e557cab84c999222314c95a94850d9a0fe4aa98c99094a17ac32b955f0efe25bc4cb89bd29b2120c46f88e1115e30340c98c970e8a270c38187c30f961e1419c833b09aa00949718aeca90b539c4875335972639b47b44c99894a156c99593351d8239e21fcc5eb29ce554ca4294eb09564b9c34883f90a1e13c489387d70fb24b2463c8c9d227255ac36694d911be22bc6988c98a5cf12ac97354eba56a5216aa985eb29ce195caaf951b2ac63d8c3eb87c3285e1a44ab7897b13d624bc4a589912a122ffc39692f8a85f521419d833918a650bca7593a30efe00944cb872d073a522c4e1551b8956546c1fc850f00ce01a427883cd0792449c012800b0f0e1d3619c874caa37546caa087850f8e444c8888dc2aac7558ca4295718d2255be3bf90c5a18a24f2ab5c979125a395c4a4898f2ad3045c13c8eb6aac755a4a425551873a268aaa6c4ab0a7614e48339388aa7f09d469d54738ef24bdc4ff897d28e627b2a07c9fd0e1a2802933c021281d3bd622c87008c3f2984933826e8bd717ac77a86872ab6187c95a55238846002a2e1c6010b85223e9bd821b009e223c8db51f591ae31ac1f04ef58c3e3bd48fa92b4a6bb1f1c3e1932722154b66a9087caa2cf0a2461b4f03a60a27b277acd690c3f17ac13f82151dea4c9434491c50c36459c8db8019206a4dec30f82ff048a0494827800b0846505230fc21504fe459c8db937b206a471400c861f024a18d422695508c3f085413f904f2a4601b230dc61f0c364d7277ac2150bd61294a738ef523ea1ddc96c86f71796010c8e293d30c1a040c54c8f051e054f4e10a877718d60e34640918b15e54b6610a84a51ac255546af869127ae43e43c2935f09a943e63e387c322261cb46e14ef5842a09fc25290f90dee010c9958ef50a2647e426884d5160e30f42b187f125b2413ca91806d27a647eaa91c215003e0c9c0a98f029deb43e437b804326563bd4349532b894a156c28884d09deb4afc2849035160e158c8db87f1024e3bd287cc21504fe12946b095551abe1a449eb800b26f6013c8db812726f930460558c2a8bd74cac2f5868729ce304487c92b52a3755043c2918ca1f3304499585eb0d0e4c942fe90f92a863d8c3eb87c30e5e1cb41f088d72ac60cf4a8d93970c6a) (q (ReplayFast.packedGroup 6 0x4a2c5c1486b8e4e533c3018fc716261f0c2de8ce88fd31fa4435559d8e4e1f5c3e185a30c0616b43e280d319d32c3432a802503c61af4978844d22d128d65af8a3487eb142c1fa47198e3233a2469c8d3003121560478854a80b5204a0251e78c0e479a13ec27b04f938865168e20aa8730a4aa1463b850618ea8e3d1c701293b662888ed8aafb13f4ace54ab844255f230dc5fb0c353afe2378ebea6c30c7ca554a3b842e28ea7d8c2231f614b0652393608a0b128c28252498e664922928c607258147460d091d0a43b007c9285209816a48723d5c7ab241146c600b91b0a01715448054f25842e3c92a87c5fd2a1d511e1939446a9630c7ca584a15948e2852200c01708012d062678b4098e3181463852e181a64b829dfc771277d51462589450a4ff002493f51858012461289dc545227538f60a78e3c9bd72e0c6f54ce18eea3382a6ec72f29b954762d7951ca56f4adc5295391a72242529e4c0d32791479610c91e4a2971f7c8a54f31839a3cc25ddc607177545f62518506a2ab17ec8aa51618c02458282ec4a522f93f7e10a905c86c30d847ef5587829e38e2a9ac3492b0d501e2cf9406a8db1804a9a54438aca51b2a16c77128594c3e238930ea09b133c82646eb8bf61baaa1fc2a5287d40360609442996b1ed465a44eb89d640327f6c37f1fd940ce0e690329c8f1b7c723559d808e15444465599a19e04fc19c9224aa83164c06c85d08e331b5c38c553d8056075aa94c5fd0dbe18bca948630aa330af487a551793ca26c44ed89f113de4b4c4cf54fd8ee212c454254719ae22432166c4f3059a13e2686c7a71a1a3ce2a22d2e70a75508e22686faa73b143c279939d09e14e2e4c3898d25a625fa5d9cbb3260d118e2af9575176e1eb40e694451942118c17c531d92d64b4e36090729d2b1dbc68c849897eb35d44894bb397661f340b8878d17ea3a543f34c2b896215025facbb30f9a1f1c95c8c81176622c495a4bb38fce2fd40b88bb30a1a1e4c25584f31856095c033918da03e1dda615c7e71766501c6b44bb398562ecc14187e71ad243e60b887d90f1a3ef474a4bb398561f9c2558bf502e22ecc13f903b21f21e2427984f1231a1fc4a7e95412316387c67083cd167a315a8c6cc2b21f22ecc13f87d51ad143e65d987e702e21e3487c8e95185644de13f8d689d2b1f0c8c687c722221cbc74a50f982e22ecc615827f0fce1e347de8d68976730ac3f38bb321f21e24aa050f9a60e1f9c5fa953d1766463487c95989f7b1f0c3e392b90e4a3a525d9cc2b0fce12ac5fa81710a1e1e3427984f1079a0f247de87f123162ecc2fe877704ae00dc00580fb020218cc31883f10d7e1b8c35187cb060a3eb40bb92c9193a44dca3889f128463e7c9695137a26e536447288050f023ffa5d9cbb318ae10cc80f95949f7b1f9c28781710f1a0da63ea930684fb04ac13e836902f9198e7de86630cbe24b27dec9a30cc22472615c90b0ef2244c7de87e717ea05c43c784ab0fb21f546154fbd92221f9c5fa81710f1e3ef43f6958d1a5e545c9c5931d2a32566e3bc89daaa2f1f9c5fa81711a5e12ac2fe95170eee2a1407d800b095600ec01b8aef07ba13e2a8cc54f26de544e4708c0d1cb14c760b88bf51f7a56343f3878f0fda34bc255896d136226b449d899505924c742fe95170eee2a1407d800b04420fe298ec9b513664c749c64fbda60e24443f38bf502e21e3c3ea8d2f0956566ca8c9513118e3ef2a8ccbf50fce12aca8c559b8fce2fd40b8878f0faa34bcaa685432b32518c4708c0d1f79566625581710bfa545c3bb8a8501f6089c01d803715de0f7455855978fde2b5aacac44d0c5d410e0929042ab27563448955918c660e9c80c558f88aa18baac6c7d90f1d02962fa80a50a79562e9c28e88ab1323e4ac3cfe511ed56163bf89bcaacf04945425529a70a53fea0c8fe30d7553f68908771171612742349331a64e1f2a615c5c3185617f4a8b93309857170c0b8946f29fe065c3b9821b1856005400980ab0dfa53f429c54ff8a7615046b5844b0b06465c37e80b5048e1dcc10d94fda60618baa37c0212a421f2c065933d0a7615046b5844b0dfa10cca17c5ff0c5d41a606280ec988723f418388f88f43310c3d04bf592222fd40b8942f15c241a2a03c4ab0a1a13cc05187d7224d41a6485942f17ea1434834817128de1f5ca038d68a8df50bc5fa850d275550be5fa942f0fde05c442992b4a85f2424485946f20d22fd495a9125285e1f5c95f542fa57e05c4a398bf51ec650bc3e1547384fe1e3aa37c90b17ea14548348171256a4eac3eb94078f260a1413f9472a75705c43c651038d9a243a834cbf502e241a4881828315c24ad2881cbf50fd605c4881916d8a1a1e3289cc0c301cd440e47d890b12122fd43f581710f1a41a495a827f27460a145fa89010b921dfcaac8b70a0d32fd40b887eb0f1d3f9613988fc97eb24449838bf52abe54f47f2827105120a3489c90c52206395ca3880eb0a9e52dc366894120d22492881d139121e34f446f88452a521e046a750c5935e24ec4da8d3b123d3f969838bf50fb245b25fac91117ea431413f890b18f22fd4862827f28de54f45fa90c504fe440c81d8171256a12ac88e91211c3e3f92881d567136143164848907121624042a78bf502e21e4c27d953d0f0253fc46f88af1112) (ReplayFast.packedGroup 6 0x439c3c493baa5830084ae042cd8fce4c1c2d98bb3001e06bc3818d2306660c4c3e38aef050a0b34b0f90cf223601a401292f92a2e377c96085431ad61e14107817d0216420c8928613100223843cc89b72cfe2782841d607135d348e2d987cd18a253043e395df0666442c541846f26ad2bbe3f393070b662ecc25595d92cee5a3caa68d6b210651bc6918aef2c25348e3f393070b662eccaec954d1ad651bcb4081a52d06407c6918d2721112bbe2558b3d1f5e0aac577546fabb216cc19a8f7d06265a0480f9682a1071f9c98385b317665a3c25596772bb21a24b16800f28de420c0118159244a1e24a67846f08e64d5a841c5b3004a0cd466f87c72132077c841546facee0084ae9946ead1f12acb3b95d90b660ccc61f83132cb134f669e940caa5717fc6124cd3aa5634ba64ccc9912890c96100832519a55a3600a80130e010d9e1b39498ad17089404780252d1300fcb43d63729315a163bc89b0ad0712acb3b8777042e04bc318932514955a0622c86fcacff27ac4fe9073134959f622c862eacf7008400f808d001610140d2844b112d3d162878f448f571f943d590feacf307fc0a1817aa83b50744f945278a9e149ab3bc60121e15266a4c82b6aceb1dbc3b281df0415348e3008d23203d580e25582170eee09fc30e90e301fa002c2ff8ff9062a4b9cb014ce7801601ac67356738f3a1e6ca4686c901d54d5e25593890a81149e2938e552ce62622740c2231d010b36b3a8285043a12ac5df84f9059a09a409f854106622c340479356aceb0a1488d94a8ace71e6460985270d92250a8d5c8ff121a46ac48456718fc24162b37c8ff0a062402b36c54f132151aea358900acd723f447b8c13122159a6207840d089e1272b33c689051656fab32c9d913be266c56089dcacc72a645868af2acc30a147a2565f8cc627c4494866b133d348e3f384ab1a465532b2ec97f20ea2632b2dc98713be27844ee8d65128159662ff800aacaf069415a5655816a016ab29c28519a9594625584f109e60f341e48efd227b150489e853aac5b12ac27884f320ce58b2b27c9f9129626444fe926b125d4e2e4c0938b131d568ead18954ac9b14e423b85690941592e6d389b4ac9327bc4a389f71e3624aab23c40d07064422b22c7791315446e10e832f2235590e4f889290d82330213bc27304ee2452b20c93312c225444b1926b122d568ead18960ac7f1ecc22d8a3eab4725744af895b12c6568c4a9563d931e4e2c4c45581ab022522b1dc95d12c21b044b15639825218dab1bc0b300b558d669682851ad10a4e14987b3084628fab19c62f0f660eac51f56318ad6290c575962f825218c2b16cefd0a8158ae0e48136ac53072c09b56278a1e56bab12c1df02f5588e0e6830294cf0734533562188ae0efaa60d4c12539587e10e90b1050a4284305800b0e6a023c033833115de2c34135561dabda4f1ab0dceb50f3958663f6885295cf1fb43478ae6ac2f0c8c3ec82df21fe15a4666cccd0f555856711878eac27574c012561182564b42b07c7d515914bfe4f28989124e27ac4f3866125fd55b6ab689fc90fb276443e89eaac1b0ccc8675607ac0e27a2b05c705121958267e282b8ac0f27944ec89eb133a41d44f35605800a15ac5218121212d580e12182b6ac034f7450055ff862a04c40e4908891a70b9446994bb0015234e52190d30dca234aaa5d54b1361299e3808ef514cd57f62dc8ee6abef0054afb55fb90fa2592afcc6310c66115c3b195f780261bf2afac5fd042e0494a5755f3802604b437655f18d120a2c8d152938bfa1b7c94995ef8c6a010c31855ed8a5e0ad27c7c65f1f1d57aea52833729f1576e7be8faf2bb557a679381a4abcf0a3c3c755e58b22244aaf0c4832bc1578e10e8266abc33fcc3a555df8b720cdc3e355dd935a378c4ca8ac7174a3fcc06c85930ba5154e2aa85531fe5576eae88024abb31f347249539147d575e52f80250b721f1a5dfc21d177d3c6e78d8d30abab2f2c74354dd989a1d14382892aa53b1eb494e87ae9efb5374112808f1ef9574e00f85b92b9e3b9aae8c01f0b7202341898cef0016573e2178404a9bb1cbc0cf94dd0c12573621786bcab9716dc7d7842d0e5a29fc52393330a8235ac77a82ad0d715726677800aab8f35ac77a55c58fc240c42b4856b147e2bfc3d755c3844a341c7939119007d445e10e8269222e09ba850c6092141570600f808d0a7615042258d271ad6160c15b80b510aa570421980090349570621781a100154bf6a5287d52572172c3ea94a525fa1f1aadfc12b20862ebe0be817903b6056259ccb39175d44368868024ab6b16dc2dc95b4ab7b0a2c348878eab77415c14295b98f7e00940a1826d04ce088403655b797ca2f42adac0252b670ce4ad255b1851a1a443ca55af8d221e32ad6d5ab004931ce3b68c730ecd56ae195910cab530094ad3c32b2b4b1f5439287c4ab471c1496955a18e0a26ca82bc69120ad55664cb82bd2ab1567e6d488f4a957001c0048226a867114c24e53bf804a087c64094330eed4bae02385510975489e0349226a3e313f48f8463b8f1618ea8e3c005238d3b663f18ed8a51712ac975461d800a52aa30dc61d0c35492619c9248a43b034c90e47ab8f5633da638c3d718e1495e30493bea2c7088492b4f31a0663cc27efc22122c533a61718fde9707))) (q (q (ReplayFast.packedGroup 6 0x5af633e81450ca12d260528a3d00160eec3bb96ad0e763dc40c8942d010e14dc158845b16915aee18980a52716425400596b9ad6a1be2b5bc3db28425ad6395802494c7029453196b38c0658fc2b496b196ce3beab1fc0a514a63beaafcc3cb230914be5218b2f292a0e3c297885926af1cec3684a63abf2298a86ac7071365298e9ab813d014a294c531963f0cf643543ba84b1001647fc39d8191285a0ac41739055026d47fe327814b01fe47fc0124fa98cf63ea4460563f814a298c5299357027a127ca53877509620f6c1dd800b2d5a1cec7b88191285a14dcb1f90552c515ab632a942101fe47fab4dcbbb1f5332cc7d4873aac3b2434719ce33122552562b48a3f148615ac51281992c394d5e05292a99a5232e286ac7770a7214ec9ab8a3c94c7298c3ba92a90dca109c3d994950a79298e3bb90d514c659f637387b29a530a1469455f994862cbca53545192aa256c4a9907312b94f8e60489a097e328945f85357870a02345ebc651213219323b1c3db14f6002a09ec0a50bf619bc09e84ab216259dc3bb822500164954328864d26ae46140a2846f085e1cea09ec0a50cde17ec3b187f106261e3c09e802100464a4cb5683cf2d362d5c53d814d01ee1ca4afc828e827b029433787630fe21e3c18985fb2d5a04f4a28828f042e1ddc258951127c62f5c1d8967caa2319bc2fd95112bf12f5e9f183b10dc22e2c5eb5451862619bc2fd94511182007c9c5873a827b1d8c3f880a506265ab433785fb2b7a04f46b58d272d625a04318862f023e5a62b58c31319d6002cb4fc3cb074e235a09ec313014a19bc2fd969f2b2a0234012813d028a59dc29c86512d5f0e14005569f86264e2c84a80252d3e002ab56c0a50a2e2a925d9c5fb07b657ac5424763814a19bc2fd8bb30042008c94996330ec60f3c8e984692d5a57b481c8a5307625a6c51f8cf2ad5b17ecb1881411a291d8e01185fb0ec657b4ac5563388de11ac32655ed8ad2290c51f8b2f187e418aac5ca530a7212c4aab94fca527193c23986509767029433785fb17665ab4ac592932bd9562e33785fb2b16290ca378b2f074e4f0aac5d595010e2bac317958b0f6557b6a6086df1c8e58cc3d488a92bda1aeab56c5fb2c6258ccaca808d010e0094575813d0c5e59dc98f56338dbe3994317958b876228fa5d9c0a50cde17ec5d996ad2c664a4cac556ad814a19bc2fd856914862cbc61f877728de0edc9749184ac6717ec5299595010e2bac318862f2c664ba4af5d5570ca1565629e8c6308925652ac5c6df1c8e562c3174bb3814a19bc3b1c5fb24fe58c4529800b228e1bd4b1940a5a60e0b342d18bb31ec60cdc3eb8f47014a145452f848d0bde17dc2b080e6814b0b3498385a31766348c3b187d71ec63d1ca0380a4aa6b232446f8bc917ee24aa8d5d2f90f4630ec7de40a58b461f0c19b8a5f0e5a11bc23480a5257a150c48091ab121540dea9a88f88ec70b3498385a317663d8c3eb87632bd640da3b1d307059a168c5d98f63066e0cd47a387d70f8600942378469014a46342ae85611d0a12cc3b15037859a4c1c2d18bb31a463d8c19b8f470fae1f0c52f872d08de11a40528e85231a1dd42588a470a5a2df40918195206e5a7415b518d8a82023c155918cad57009488dc28522355aa600b855d10615a9e06285f6ac0f3dfcb038344ad4b003420856a38cc22f2278fd49921123c7a09ec01f0046291c08f813cad4319847d14f1b93e627ac4fe899112963c6c4975689844a023cb44569f8446458437c569dabee588ab4dd69914292926742843314912ca61128b28ad330e9c0054b5d9fd605f21aec31d1ad1081e24885a10eda081c1ae8e850be9289e5ae8a27133929260cd82a714910db63f582071d0a17d41b6878ead2f41141509033089a14f2b4ac21717d20ac4043808f062a425a513ca2713c95a4e1478790ad231fac3b685db0f195a3e42a800aad0755e44f6567f839604d2b2cce85228d29ce4e18983127a26fc53989c69ee306447b8853aac93007c01181e521320ae41588177010e07e29b8c4950bce4dc2b0fc68f152d581e0ee876cac0700246fa419194a6066c0c8914700154a7610e8c3f290217fc047929d20ed5146189948100da51429f0c28d27c1574e48686c3121d57463f78ee1063a0a0c2ef83772bc6076c012529d88663c9c94e4a37a8de28dc3174a4b802e113452555cb8ef227023b1c12d0ec557267428830ab47041c08182b92a9b3f1413755179f8a09a2a40d6772cb230faa37c633039618ba6bbcd7712cd4eee139961aa7174bfc04683132b914bfe00f80212b9d4a7600a83029a471f8c2af8bb7253a43fc1748a3f08a629942fa948101cd0b363f384ab260e16cc5d982cd0a1e4eec27983cd0792449c3e687d52242420c012833519be0c4c84c800b2cee4474691806a9f7b4be497f89e89a47143cb3090e7001a1e1c70f42cd8fce4c1c2d98bb31e8e0b343ea8fab1f7a1e32577c3230f8d0b363f393070b662ecc1668d2327162bbcae58ad92b454e2e3f393070b662ecc6919083059a2bbc01283351efa337cad187030f02545a841c02114b20cdcae89520859b1f9c98385b31766348c57784ab043a06bc61f8703059a580c48892c128de572c23792f921064d4c29c938b1a4e59241678f0f02fe4732a37c5b306661f1c0d79099211a) (ReplayFast.packedGroup 6 0x6443bb8c3f055614ec2a0856b14ae002c1c2935703d62fc60f3865494af2fc400543bf896651da0c8c00b09621ddc29782ab0ad615045f883852d8504f6052813d0cea57141898a5709563bec5a690f1077e064252bc13d2b8a0c4c05286751df6295c38f92930c9a0f54b64800a94c7378c43e84bb097a0e7496f487d90fa26fa52bd5c50626029433a8a570fda0efc1118b89004a023415988530f1e0d948bb43bf8fda571418980a50cea0efc00584b10a5e35acb3d8bd7004a0f2c100872118e5295eae28313014a19d40c88223171247fc0128715011a3c9c15982b901fe295c00a80b718c5295e1818a35a16622760378a568323571418980a50cea0efc00584b10a5e06441c284050a821c84043864f0b06076c22c84510ed114be29c853b011a5abc5eb43bf86265b0436d800b010e291c5654191ab8a35ac05286750ca219340058721213212c40d2808d2926349c15a413d814a04f41f783130f56064425583bf00420f6427c90b100d50efe0528191095643c41df43f793ba27dc9f189e6877f029409e83ef03220c4c3d583f70a5e12ac88e83bf14c614ea297c4ab06260294b6095c70a72425435194da87ef12ac1f783130cde59dc53192550a760fdcb614191814a04f41f783130f5606446b5852f0042008c44e96cd146a3b6c949867d0cf608345358fdb1d853b6e0048b6d07de33cc0a082dd08a229ac610c3cf207129ae5a4932c946b1eac0528a4700164474509c3d5142522760118d6b0cde4a4c44e96810c6218bc07b8455034a3b6a44ec7290df237641ea800a8f573bec052452f8322029409e83ef1ad60c4c3d59681113a28d400482230a5e19f433d932d07b62d24b5682b103ca1cea297c009014a5b0c29783da946b1eac052813d07de0c4c0c88d6b2d02227497c8543001659ec2588025292629ac33e867b1bc64cb49bf8db90f32238c51a88a7142a0e744d489ad136a2b1c7e84a6ba5f25b0c1e5932d27ca4dfc6dc8c4f142a237c457813514d62d7c51a9087073a509a535c28d028a07f40ba489d8cde18c431796c306fa115451e800b05ba22723d5c191014a04f41f783f72b8e5b021fbc3ef2d821b8479e91bf010e3fc43ba86ab0a810fbe3d587e515d1064609e80a514a658fc0c88a6b2d8e002c1f783f70a7a021c61083cf2d75308612f86f7147a4cb41dd88310cfa2d2467982b1032a006422d846908ca19525a4d37f1b724be415d9673146a28541ce8dbc942b1dec4cb4831a52633cc16e845b08d2119432643f7804611bcb19841f08d62eec33e82dd20c619521f7d6c714a6029433792932c66555c679958b0c660ec416e4191827a097c52980a503221dd425883ef001620c437b8a150cf65b0c8ff864b0e76077ca1681e51ee20ac429b82d905ba0b6c1fb8137051a05ea50ac13d04be0fbc41886f7032212c4529849f07b62d22418c0a5032212c452983ef001619bc5d9852f9f5232e21f7c191027a097c52980a527165ae45224191827a294c05285390a7602341f78025032228f4a4841918322097c8a3838505b65b0cb5e82b10cde4f0437b926287df04f4529909507de20c212fc7e521fd04f6052813d142a12ac8e6825f0626571c88e8efb1842345c29750f184462f12610c0a5142a12ac12f83131df604f488e91cd2b8e5b04297d0f1077f35ac0059255071e112c2c18ff1191e069212fc0a5142a4734255813d0ad228fc12f83d909e213e42878c211df60efa12fc56904be180cb58425f948615a42559495187e33745b38223147a298c92a825f0a5e5b0a8e6c4ab14a614ec77d8a638eee30fc1119255271128560528a150ee61814303800b011e0c4c5298f27148528565318023004204f405291cd0cf60f3c5ab84692c9a4aa41898a15001229ec5b69038942b291c88e8a14a55359340528a630046473433d9293255257b2b26ca63014a47341e78a532d8e5afa8e6ca63027a0294b6283bf06264cb46dc91cd07aa002c51e8bc50a5a0acc15c8d2701fe42cc65c51cd827a0efc05296cd265a4dfc97c85430f3223846068313004600848e684b11ada44741c751cd947a002c3bb8a7b0a5a2d7c15982b9057605fc07f86550e0647349bc43bf814a008c010856914860efc59787770446089451e92ef07aa35b4b2656cd9a2e5254ae356c594c604f40528a5314d65b1c00583bb2d8a1bdcb6996d1242211ac22d90452d995b4e09e80a514c629ac37b96c70776294c0058a3d2da24844235845b0a7a021c00c8195056207e4b648a32ada35aec05256cf8c322682b63c023004212c46b68538ad8b02945318a53027a28f400596c508d614f4b6382e52d9b4794b4a56c7ad9619f432296c70f621e1caf18cb8ad974a4cb64c14d19715b1e17382a721695b165318a53014a5afe00596bb99723dde5dd8cb308de5052535ca530e524254a6d4a63814a298c1898efb14c60c4c09e80a52d76571c535867b2d825b0c1e58a3d00161ddc8ff852d1eee1cea535c13d14c65aecae383132d8a29acb5f83da94d70294b5f8a3d00161ddcb56852d14d61ceab62c0a52d834e2c7ae8024ad77298c18987f1014a5aecb60867b0f1e5b0c1e58a3d00161ddc8ff873b285a3dc40c88087056208f40fc56c38ca219340f4873aad835b041ed8385096214e2b60c49f14c604f4b5d86f706262d24b5fc4b1294d)) (q (ReplayFast.packedGroup 6 0x6231dd29301ee58cc7d88e85106114b68df8b6704460024052813d02de07e401180211a46474433e866f28a61bdc296863b167e4114b4a834522ee09fc29e8245048e04845014b3f883e2cfa31dc0a5027a05bc010802316ce46fc29691d10cde19f432b84ab044607e469192c1029a45dc29e80870c760c1415681090216389695993570b06392c97c8e2513fe264c9a689309c4b4d5c72592f91c4a286c46f88af1ce14d5e7bb935726e3593c4f55357a5f21dec4ff8993129a3e8c4984f77ab06271231dc14d000a578c7bb84650c754b067e891be9467088c15882b3032a021c29b8b3f003114b61118e850a5a065459782b7068a07240a68a32a3a346fc2558b67014a5b2c0b751bfa37e2d9a86ad0d5136939c63098dba9c570f640514b67814a05bc523813d03f2348c5b3866f0dee010c50993c29c4f1dec7154a7394e6389c4c94a738ef629ca5b3c13d014a05bc5238023252658cc2a0808f16ce39c4858cc3f02a139c60a38cb89c4f27fc4988cc113d92e4e4c48d9f0c2107e68e6842d0e5254345238e850a7105be09e80a502de19d43f581f917260014004822317120094046913d09561e3c3c6851526e21d8c1ed8651177203fc15b82b906a2031414785f50aba41125c9c0a502de291c09e81f917250fae16788fc83f31fac33a87151c160644ae4965909560faa0c8c1990dba1ada0b7c13d014a06447138009216212ac0b787ef15d24744337867b07b60c840128e71296258ac0fc432184460024002801f06421cecb5651d1ad860fae3c6851507b507e611180f701f207e432a416fa16212ac7138009014a05bc33d83db03220fac738801f0e762eec65c43eba16212ac7138009014a05bc33d83db0322001407b86551d865a6c65c416f9c4e088c0c880a502de0fac738801f011a1cec15b80ff0c9d0fae11180f701f2193c0fccec3056105be85880a5027a12ac713800903225b0c1ed85150f26001469181f902de4114171823d207615742498e71280a315c208416f80125b0c1ed800502de58ac738801f0e76230465c416f844605048b2873b03be3644761816f2c9107e609e85150012001469180a52a225a74318862f024607e41f58e85015e17c2858d1bf1c4d421e84396ce9c4f291c09e8191014a2e4e3d594a716cf495405145839c4e27b20c8c0a5027a064487884ab1a46160c9258cb890ab0fac2f84583a7165ae20c8ca47014a0644337813d1a465aa4ae4858310aa294ca5d802520663d7242ad6b5001610bc69b4583ab92004ca498d230b05064609e8d23014a291cb5495c92926004c0c88583803e4bfc005805b10a906467b883132d82002c371842f004a1cac69b413d814a0644ae2813d0ee2181c3018efb011e294c3d585411ad6008c20f85828f57023c5b38a52827b02940c88675027a1eac0048b892162008438f8b4d25262d5c326814d24220d143f6876d06ae2e4a858c7ab027a492c0c895c50446029433a90b0959b2b344db4fa99a4e318c692c0151a492b364f084fd138d1eae05281910cea291c3d5871f2c6619342a083d526851eae0c895c5027a029433a8f710642033c198808d1f521504112800b070a2b3465c4191814a064401187ab0ee2181430386030016023c529854108964744954cd6b0b07160c0d280b7211147460c887ab0ee2029430386050016023c2a0846b08de447c2fd8a5316da112c2a186030ee6008c010813d148628fc8448d03037a33dc1a2923f201219f431f917f122638a63bd8e2913894026329826504b2051c01f82450f2640e46df804109f62d7cb418dbf0976222c3bd8dbb1002271449e892116c6270a714ce292b051eae09e9009063a3f443d551cd885a47323d5c7ab237f088c5e280a4a01340243d581910046008409e80a5068a05348bb92930cfa19bc33d91bf0956378c8e692f9265a36fc9bf8db923a24a9e3bd942aa3a31e6450ac8df111212e41ce8a14a39b1ca453f51bf8446524c29c85411ad60ab485a50098f56088c3bb900904be14b476d5009827a1eac05282230eee33740028191004600841a2814d252645dc8df82a10a5a1ec43c39008a37f3b6c29e517788de11ac5dd4edb844615a45218a3f176b065415b47ab827a064452383bf0eee4a9c0054191814a06443b886030f5658fc0478b67a9f62d9a0c8c13d296a064405291770cde19f409e8edb249646fc7e8822300120294a498fa91ce204dc00b8d6b176946fe05291770cf619bc33e8edb044600240028191027a06848df84ab2d6e023415b91d10c8604240e481372d2e50028dfc223014a524c7d480251ce258a47ae5177827a3b6c925822303220294858cf7106423ea47e8c4ab19713ea6a4995c09db704f4a5a8a47014a3b6c7d4813d1d863f44046808f004a2c34197865524aa32e27e8c0a5292604f476d8fa91d8606442a0853b089635ac69384331ef20e145f893569f53291c052866f032204f47d4808f055a002c84a95c714593ea6052866f032204f42a0853b089610bcae3858325e202d4b474edb832204f40528f711db65b0c523808d29264b042a0838514793b6e04692ff001612cc76d4f7197ae2c34541864e9db7524c29d85411a4e112c2178583001602d4112949910a9064605296b3027a02940c882232496337465c4ec383d61cea52bd2fb2c8106461df8a45077e) (ReplayFast.packedGroup 6 0x7e42bf863f0cfa17ec30186050ee604f42d0836d1df6023c0129499011e00948bf8a45065e34945948f27149129163f1855f147e176e53290768aff02940fc86070c0a1dcc3b8813d0afe176c238800b004a171c04784ef09ca526401f8793047e58da31dc6c11e9d178e52b89b9129a269c4988a8f13d9176e2bf80a503f217ec30186070c0a1dcc3b8813d0642008c2d8846708ea002c329808f256e20c42a18b6d068a051c12c95ff0f1e1fc43d490088aff02940fc86030c0e181409e859f0b42081c1ed832186422c34761865286430c84012865300160efe0f08b28864350d40f28b290015081e052813d03f2160c10385a10c06181c30287730a2a1e343c987e30016009404790772932383c2198411207634920fcc13d014a07e419086750fda0efc2da8853197114ce00f8a68877f029409e83210cea0a4c1df8b8900490efe0fc80a5064219d43f6813d05262f5c1df85c707ae3dc45b38a4500150efe149857f04031c841008b6b19f2178ca414321827a0efc04680d3064233bc523813d077e16d4a534321827a0efc06985b503f20294299801f00421cec004822306423d248ff4533827a2cbc1dfc13d014a0efc2ed84b1096612ac299800b239a171a299c533095612c43ba80a50b423c5452345db83f20efc8b5813d014a176c31d866f14ce29ac8e6802494d7029409e81f9077e45ac2ed863b0cde299c012916b0cde299c33e90b11f6918ee1498bd70b8e0f5c9e145db814a45ac2d085db0cde299c01245db8b423dc4b5c85a10c7615fa1dfc1f9027a02941df83ef04be0c7418f852b004a50d476d84710da20a4a1dfc13d014a0efc33e866f0cf6176c3ba84b1096612ac299800b1e2a3ed42d080ff14d60ada2edc0a521e202941df866f0dee010c97c867b0cfa07e409e85db265a4dfc6388a3d0016023c5a485b1004a348c18f9499248e0f0459482bb02fe59cc46f88e110ea22f45db877d25f61a72691ce711a452d2699685c71ac62d247da924502a131c60038a13004a31c492a85c69a47323c5944c71863e323c1c785350846225a1dfc13d014a0a4c0128f710ac20efc3ba9488877f029487880a5027a0a4c7b880250ac22ca42eb8bd703f2002c72583850fde0efc1ba85df0f190efe0fc82dd0aba14fc152877683f304f405281f90cea0a4c1df8b89004a16d406980d1167f32cc65c43bf814a04f40fc8675052657145239493077e1c540c88d8d010e2cfc2d28e26967f3dc431d8024877f029409e81f9165e19d41498f71077e002c0128a458ac22ca21dfc6750526001c0128e4b0e42175cb48429388e211d432641f9827a02940fc83bf052600241118bc519ba14cc78a801f01a633bc39d91ff1e925ab2149c3bf148a2cfc0fc813d187e348c1494bb787ee26ca42cc9ff13da19944d34293814a04f41df87771c4a002c0128bb70b8e49546388c8f0526216415a8a431e3e28fa149c0a5077e14ac29a8293071e0d3e22b834e976f1f8c2af8bb7147e50fc78fc4230a7d38960058e4b17ae1f8c2af8385176e50fc29f4b3f83f204f40528b3f0eea12c425585331c4a3c5400f80d3057233bc07f873b1e953c56012819b05723dc40f5867b07b6363a712ca47167f029487880a5292607e409e8b3f0cde176c78a8a67004a0234712800b085e39e4ae386b50086190446b4f158bb6029459f867b0cde04f437b932d00862cbc052867d0cde524c0fc813d0b8e009478a925509de5a2278ac0a5292607e409e8c8f1ce22ca4005838f0a6a0ae410e8a578efa37e452b930494cf3d74395819f0d7a14d42178a671e3d39c67618bf09c97171c92a8bd6967f176c0fc813d014a2cfc72585c717ae3dc49fb92549c972cfc2ed9493027a0234713c0d31c4a002c2178e791a4e0acc10e8d229c4b034406995c29a4716d465c4bbf8f3a1b3498b4b678b8e38e45eb4b3f8bb607e409e80a52d862cfc00f8d630ac23dc45949254967f07e409e8025165f16d4539d21d197129a651e8831abd20ae231dc72b033e1af45948e748bb730fc1b645d783be076c32745838bb617843c6456183c20794327436da6ee04f2103c5d70bb21e320fcc13d014a008c7da847108ea193433e81f90eee30fc86c41f9804600843ba8a470a660534851416f834a422209ec0a5027a348c0b787710c0a181c30181f90cea1fac1b682070a5b1eac005420780161c7c103831286db1fac33a878f0c06181c302877106da1fac33a8d230042008c005871f09220c4c91c834504b2096c5df41f9827a02940b786030bf6181c30287730ee207e43f78ae906da348c05280211c56002c047831314a657fc18e856119c6016c53441f9814a05bc301877103f20db63d58efa83f304f469180a502de180c2fd92f90c0e18143b88021004638ac005808f0626294c2a08305068a150c209846f08d607e432b867d0c7e45fc712852d06da1e6478a452d9c4a392c2c18e271e510db64708c0d25f229ca0fcc65304b21e3c2f4879282df04f4052816f03f219d43f5871f092258cc3b68765038e3a142fa853d06da4ef20fcc0a5027a05bc0fc8d2316ce00248df84ab0a5a18ec33794530dee20c418e8cb894671c1c486483190622cfc16e8a3290632cbc742463b8fde088c00480a525261e3c3c680f701fe1454a7e83bb0dee18ec1a88357039e0adc7428087167e)))) (q (q (q (ReplayFast.packedGroup 6 0x2c7b187c70f8a16cc38181df1a4e0f846c68ad7044e585c71383ad1be9389e488890f2cbe242497c8e271c53539c4944e279c4e400c3c08d311e324ac2713c99f13de276c4a28e2589062d8c78c87449b1b12943498dd7264a14a426b84d11fba1e2c9324d27874a144c8b392609a47338c3ec92b92b5133e619482831b5d338e3ec85b9204d31c6395902a98671ca4a834bb787b62f5a5d5ca851bea04bc00b83b696cf051c142910519852cbe3f1878c88c71f8c2314a6792d225e448c897712f649bc49a4a63ac660e145eb434f814a0d3c0214a45a432309a51ac4b1085e44ba43ec78f0bba1e4a1eac6bf0c5e4be21dfc72b0d7907e62a08539015631aa090c0a5027a048401085b9066e0234aef8f4725123d8c3e6831303f2088c5e282b3057212ac7d480ff05c628d21b3d2f92ada58f443e8a63111622244008c0d11be4de45e490af125d07e604683370b72007c01095fd106212c410b853b1f5235acb2b4121827a04843ea94a529f1048609e80a507aa07e4090821d0666299c1df8007011e291459482b30b6e470c01287cd241e3df413f836694cf0ccc303814d2286439c988864e877f04f41ea81210666087405283bf14ce16dc012920f0f0e47521dfc3d5024204f405283bf0b6e0094399800b029e181432743d5827a02943ec83231e8e47545274121827a02940fc81210b6616dc1ea867d0cde19ec6f18ba116ce001c112808f004a57fca4c83351efa475415d8b290f9a1e1c0bf83670492010448092f910fa2444597890c9743002401283db0e66363a5b3c13d024202941ea867b0cfa19bc32b85b703f2009419a8f7d148e002c8ea86050f9a524c4878911121a240497c8b67262e2d2440088e11caa596a5b3ccfd11be22bc4848b499582421c48e811712712a3e3608ac11e3231321eac13d024216dc2d981f9014a2a3c1ea8225011e0094a4c83351efa475415d8b290f9a05fc2b085fb12024be40478225096636b4038803f008221f45a48b2f12212d264e1878312c12cbe5d088df11c2222445e869f082641dc2a184ba951f181c111802514be1ccc8ff4a6b866a47521eac1f9027a04842d98a6b0b6e02940128733148e002c302864f292605141ea4a6b827a04842db80a5004a0fbe399800b0796356a090c1f9027a02942bf8a4507de195c33e866f0cf6299c004860704460094a2987311622473462887cb0f0e1ddc97c86f7060a12ac5358a69121202948e68223024226044da89b3123e2b1c4db93cb118e3132090c0a5239a04f439882230c0e321408580f701f2048432a82b722a2119423582bb08b624442a18bab210d29a66f192f914d129ae6f1830525f20a84973824714d32444487890d121229a44c0891f269a24ea534c5e325be153c56087ff2cb5299e052866f03f2291477d81f9148a029409e857f004a04f40528731148e002c5098c5122392916052813d0afe0014259808f14a600942a08731085a107c62892a88aff0cd48ae43ef814a0efc303813d004a1cc494996330f962d5c07b83ef29fa46321f7c1f9077e00940528607027a1cc432683d916ae378c3e58305252603fc07b814118a24734b19822307de15fc29e82b70a860aec97c8c8504e224443d188df11ca22244028901097229144c489e926160d2a522d5510bc7311c47f457f810e0a8484b43ef877e00940528607027a1cc432683d9252605045ab81f907ab145c61943bf827a029477d820686db114424e4207801608047b8915d0049080639883d50c9907e609e8f63014a168c3eb816f9622297a09ec0a5027a07e430286070c0605bc04680d30a6505be052816f0cea0804b0c8207040205bcae280a50cea07e430186070c0a1dcc09e836d0b623bec012832f24d10db62e38d63001611c42338475011e4adc32988311ad6051c1058f7920661da2103c201014a05bc33a81f90c0a04f42cf85a12ba2081c8a483db0e42053c3294201814a05bc33a81f90c0e1dc409e820106da1fb45738a9f0f1a3bec1df85b109ce5a2a1dfc5c71ac6145c0a891ba86db08040b795c5014a19d40fc86030c0e18143b98771027a3bec0478a4500461c846b1949906ce0db43298b0d077d0db627784e5007e08fc3c943679a4a349c97a43218bf60f44287800d2c8d0806052816f0cea04f43f5832104024522190c0a5027a05bc33a85830fd61684b038321004a2ca40ec8b6a8643029477d81f882df02940fc86030c0e18143b9836d02de0c74141947f0016023c418416f8afe0db405281f90bf6180c09e816f0cf632e42d88025063e0fbc524416f86da02940fc86030c0e18143b9813d02de16c4190800b09ca38e4047878d06ce1e4a0b7c57f06da02940fc86030c0e18143b9813d0b8e358c005847108ea023c95b8653106205441468ae91f660d546b5816e8aff0db405281f90bf6181c3b98771027a167c2d087ef2ba22ba40388efb011e57fc012803f19c65a1a1b6c0a503f204f42bf863f1df6178c1b685b1278a3f7a1b6c0a503f217ec2bf867b06da3bec33e863f0bc645fc32b8603027a358c6f192b70a8636fc6dd8e292af1295e48388ff294224322f1c0a50afe19ec0fc85fb06da3bec047867d0c06181c3b98a4529320aec2f182e514934cb49bf877d12aa256c4b189531f7625722f1ca570bc6264c899894c948b0d14418436d814a) (ReplayFast.packedGroup 6 0x1e3c19e851104e2032c2a0853b261a244435186b10d5a150c2b384c9146e1f044c5898f12d2261c4bf89890cb24e8c2418b318d9a2cc23e0c2fb0f8207bc0e7810b11ba2e46979940d0d9a3c7a46ec8df108a383447b47c18a6a21844328ae3181a535c979940d299251043669125174914d67bd88f6845f20442db85b9221a168c21488150b7203b4630871905f6348c0078811094a1f0419e822f03c607742fe877718b21adc35e8d8d1e7a14d401880b8845f318440a8d23122210a447e88110f8210a42dc833d1722360440a9327161a078c0ee800f11ba1c640ff8f671f5208bc7a5d103121108be0078719102a12947a5878f02e6195c08581350396010c26b80411212184c45a884b11ee40dc1174f4b801e1c6440a8811094a09c43c58177026a072c00b8a2d0772135c0208a4f1e953ea6252852b18b2132c3b9860927413d9e63084a50f222eb413886b90d7e2bb426884d50a8601047a7c9111e2b3c54794c9691eda24da78acf1f149f237c422908511ed2376252860b27e21ddc62c8aed241a03ec7fa84d08e332e4440a88112b7a0a2c5de879119aa05c42db85b907c21c6488648159022237488988150f8e3ebc2e54815a2260cec52788150f85293e19d8a4e91bb204446e94c12bb62cee66393c90f85237646e85110b464eaa46ec811167610a446e95e702e207fc40887c11e2a144cb494f1598c2327496484a5051e1e3c34993252a1e135ca7980410d7e23f46aa8f6d11f523765c888111676003446e4b919bf616cca8287c296771f1c3e28faf0b72482a46ec4a51022358463081ff08524c9c46e85130f1a05c42dc87c1067a078c59d84d109a634fc9af4b3ba36e158c2948c59093a1ae43b9908b081240cc0e58b3a91bb10a499384a5102235841f08b910bfa23749d94b9183fe204421484a50d261e3438c87c327221cbc9eb833d226253dc9cb80cb0996495a38cc4a51ac210a42dc87c1067a078c38c8b911a633b0457686b89723235c9bd800a8e3346dc2948c5909961ae43b981cb2a3d07fe40892b923e61c5c5a285b90b461c643478c7303fe009238cd2fd10222d14ada8811168a168c2dc91f30e321c5c3e28f2925722e442148f1503c6077472f86bf0db62bb48e288fd257a242c4848d311e97426c47d4d3191be22bc47a8d3111ed3c7ea6c811512692bb676086210d7920465768021004616dc3e387c3150638ec40883332569204657685b72a7610a495c84a50f8611bc29c854100e6150c01080230f8e2a0c71d8703060a4d740b894730f1a1e3c28982852cbe299c95e881125b52bb65768f1f0e72172c3e14f1f9e3e3ca67d58dfa9e3f2bb495a8dc32b6a1f1a60ec33d0f82032c2a0913d000e00241c68c1c9e2b29b43e285b906792bb657695b30e4a533c95a4ba391be23dc08a8ba29db7500c4ba4e558c42010a576caed0f8a533c19c92b49a4f1c144854aed83ca077c00f909903d61c0c2528aed1652349c3bb8e550a262a843c687910dee010c930823709a939562528d270eee10a400f870303d642640ef81e515da2ca43e385b31aba395410e93bf15e609b400582fb04e20a14b2f8a671ce24be437b8f1b0266536496d93a3039e237c7b68fbd236e22bc02092c307223da2738c3ad1bea1e2c9304e558f8e389e2d992b49c1b0b3c1154d8d8d12599c90682269a4f007c38181eb2132077c0f28aed0f8e16cc3b98ffd25692ca62528565298a1ec4799900509ad2bb63e385b316522bb474392b49a47144cad74ce5894a50e47b44aed98c21f1c2d98bcb1542003c57696530d1233540bb966711f624441388625025246dc7b4804125b6243ca6f8f6c95db2f2c550842918c21f1c2d992b521664af495d965f11ee33943bf8929131649bc4f744298fb210a45768bfd8b6e2c42576c7d90852408c515cce3004910a670687d9094a28ac00284290b6e3d1c3e387c321f205c4182846f15ae4ccc2a0854300e62444576897510222512576d4eb200510a6214877319c61f64012832b0f8e1f142d99099228a4ad2550c687154128ae67187d9094a28ac2db8f471db528ae51584291c1a2bb46918ce30fb239c4012832b1caa1f1c3e2800d0b661c0c0ef908b1a4e002c3008d8d0a2659a485f8bfc9b1b1a4c7134d2788521f646718d23145639c4012832b0f8e16cc84587c503be1c0c5768e551c1a12942ff8d271b1a389e56b8e269c1b1f64b0b8e0c945728ac2144aed8ab614442d18f631ece3eda214cce30fb212943bb8429000a088c57680250b6e3b6e3e1846f225d2bb63ec8ce308522bb425287770446318407d8219043e0014691832b1ec61f1c3e28e550b661c0c0ef8edb17fa1e342898e270c6218ccafb94250992519a76dcfdd00a52bb6ad580250b6e443a214c4a50eee338c3ec842900762bb476d85b71e821f0c2b192909db712943ec8ce308521ddc01d8aed044a31840188e871a8a001c6918025227a0cac2d985a30f8a395438181df17fa1e342898e271bea13249474bfd894a2ff49928e4b8dee010a5fec4d709aa3f6c5fe4aedab5600942db8aec8853338c2528e4b0b6e002c2148f47225d392e67187d91ce256b47254e7199c61f64aaf8329050616cc3e28d5d2875392e6718e4b051a3edc0128e55851a1f6419593e103fa1f1c1bb80af1b29392e25287771a46338c3ec80250656)) (q (ReplayFast.packedGroup 6 0x1a9ca3a8543121e2f2c1c886571072064c83689888327010c35f811511be22bc0c9890894c313549308221005a09a2408c51311a21a1c1d991fd2202204251ac719012247e428981ff0faa1f3421484a525f2298413f8a3507220e945988b4109a6150c4878bad179727cc4c8892f13d625ec5ff894a975b3ea49b7906d11be19644228eda96630ccc61f821d2b461832530c1ff0faa1f3437b80910a261e4c0218a358e3257540488513094a2f2c930482d843a37ba30fc171035e30fc87381031f49024604881ff078b1f344884091878a1c6404885fd1d0e129474181ff0c3e1eec6a8800a8c3f07fc25285fd0eee1c643e683531c2a0eb444d43c5894a1c640488e8303fe1f341a987d508520f1413882850f1209fcb2f813305f620b42db85b90f762eb4a3a8543236e158c62c87730c1241ac00584d5004a0104016861f0d7e3ca447b88739eda04544b98713123120b60ff87cd0e3209fc2528e83050a04cc3ea965f0f1209c41a9824f0fae10a474986ad07224f5c76080071a7e42542a08a350e06150c039890f107220b44b489871bb626249d18b30907341b44a1482d83561a54167879d11be23644578845100e08ac89a940326aa4fd4184817f01ea3b9471088390d7e20b47d18c4b02311ab67498429094a07fc3e6871906a60bec3ea84d524c239b474385410d5a1a9c35987cb039e0ce410843c58122129438c8e8303fe1f341a987d508520f143c988730b6e1efc3dd8fa707c255545308ec1099234fc29f800b1f8a08848274a6185f604cc46b800b0442413c133802d1ed2150c8db8a610d7e3394a6c8f1f12d1339646f88fb108a55bca01487383fe1f5438c84a50f9a02441a983c50f263a0c3eb8ce510e6555472e8017002612848fa83df1a26002c1108e87209e462c03186ad004a223e19c87ca90e707fc3ea8719094a1f341a983c50f2633947418873042a223c6b8cd5f0015339625293d709924252439c4290e3207fc3ea84a50f9a0d4c1e2800f2b321f5c72e8017002612848fa83df1a2632046c6889b1d3e002a1e2c6931f4e05c21a9c3331efa3a047d7961281231c640ff87cd085212940488f0525ca0d4c10a827f184a17fc005804f26fa091c0968625238a0bfa1a9c4a50e32024497281ff1e0a1f543eb8429078a21cc3c287891f4e0d4c7438d491be90d4e0ff87d50e3202441e284290fae3c1443987891f4e12949728773203e413c7e2802d19ca150c9b788e1181a24341a9890a90e74d4496d82cf094a3eac16784a51a5a1e4c9928fb107d309e447a43c5885207fc3eb87d526a24b6c252871901224b94782800f02e23ff43c483c51cba400ca378773209e462c209890d121e1b0c6b843c5885207fc3eb87d50e3202447828ffd09f612941c884c927fa14e41828413121e4b6c9a88d710d8627bc4ee8977138626846f98e37078a197c43983e8a0073974094817d038e18da72ec4a51cb935c650d88e1117a24346b8890a9ffb05c49a892db059e12943c98fab84e20a147d88b4109a6150c9b788e1181a243448786c32cbe3ff44ed899f09063eaa7fec29d29cd3ec626884d50a860104b0d4f058e3207fc3e68429094a0ccc10e9481011e0c4c58a85b71bde4a74947937a86a71dfc4e289bd192e265a048c42903fe1f5c3ea93510e321f342528bcb25b63c141428fa7012206bc199821d28f254840368268812307fc38c84290fae1f343ea935117964b6c78282851f4e4be404884131216286c47088bd28e2243a048c1ff0faa129429c85410ace2f741a992d901213e9e2db85b92b713c1616792f91f5251a4b2f88df11c23c84606892d124a24744948c9712552f2e38c84a5042a09fc3bb8bcb1e0a040c005838d1f4e050c1c191c514a24f4ca2f85389f4f054c0f48fa7209e35743e54f0584fe085454c8f0504cd1c6638c81ff0faa1f3495a85b30a12420c7d89651256a16cc284962c9feb258c7ee89489f6312947be8e811f613f7616793ba9f7b0df49eb4fb18aa600927d5c9f12cbe31344944eb59d6a04522a9c4a50aa53ea698b8fbc8e6f22bc39b4eeb915a2b8c7758543189d154e2db872d085a52cc2a08609268511ee24188a1118e11ec2e985d5174a164c2a94e2792b6254c499895d122e120c3668f211192313238cce2702e207fc3ea87cd0fae10a42528519256a1424544955b1dfa462cb28853b261a150c0d58c790e32244263cc5fd1c9d1c6688f85090f2609c438c898b131e2624366865920da0e4426a8411008240ec78a4719920e1a54284879304e231e41178b9111be23644728a4f11ba22bc4038805008213541c8871912ea25e48958c4b12e51c6647b890f10761c641838e1f8d9a257241dc2cf249e4cbc59980db01ea00ac41d4c79a23e003470f8391121e31e449489e51ef7199c8364c7998f219648364719860e1c644af4f679d26005c25295212ae644bc9fc92609d27129498691b71d2538360038009044e357a6c6c7cb02e22cec7d7846f0a822f748974b3b804a4264b124815a64e0cf45869106902312942898e8f0766393c2b1908b0f8312742034719a136237c52788af008213541c88c4b121108be2898afa83ff204440a822f03fe444c142878f14a205c2117c8112982576c59d881083ff205469181ff102210a42528c610e3208bc3e387c302e20c14381872f0f1a) (ReplayFast.packedGroup 6 0x1f3438192f9121e24443568987131225fc4c68483225a3b12356c909121a414c45e932911f5132e0ae80910f460f9c527801f16be10a40d48c2f1f6e12942a1856509964be448788fd0d5a1e143e387c301961c0c2a0841319ca24bc4fc89eb179254dc8294ce596be094c4708c0d117a2f249bc8a75124d1ab6488890f25f22d7c129890711c2303435694ef0ee643643278a358e061d145e48eba8d5b238460688df115e1bdc97c82110d5a28d400486070e06337e1ed864c949f10a404881a9149e30be3989330949f0094399915d0f86079c3c286531ee220ce30283da8f471f546e843e7885202442db85b9102216140ae8fb7035212945af83e72886134497c8543121e07fe488825303fe238c4c38983068e25fa0ffc253120e238447188e5181a229c40281ff03ee2e944a990df12d50f9e04885b70b7220445d0858502ba3edc1f391c5187a35bc528800b0f461f34a6247a38122181439981d109f610a425292f910661e148ea81e70caa0e143d14833a5f218142528a630f4714fc2a191b703561e8c4c789871306264446d897e8f47243c4888253120e238c45385d10b9a036406d848087cf02442db85b9174206a421484a502660f9c003802507b620cc63091d505f61bdca9387a29067024439981a9085212943e6878505f61bdc32981e103b6073c3d1d1b709ae010447e890f25f23554488890d149e53646b2893487cf089c00582078c0a1dda0aec091094a43c40ae85fb0cde1ddca49946f0f1e08946fa91b71cba1eec93c8ddf0b720514012415d840e16dc2dc93d9040e30bc04885b70b72204425290f11f6e0574a498c3d243505760d48d810b7216dc0488429094a0574112808f004a00fca4c8733066a01343e28f271f110576252809121e204cc2dc8585035210a45288733066a475400587cd0f0a1814531864f0ac2175c09c815d1cf6135a0aec6f725f22d7c2a191b7039e0aec48887a311be238447188af10663034453890d121e242430888fd1aaa07fc62681f716c605741f38938985f12943c884d10f7e37bc112821724c1204633e858f0f1e1eec012814522ca187e3298605261d081e04882070acf1c7453642078352003c30f8207094a02447db8811094a024487881a9085239742b387cd19ca1f3437b80130266337c90d8c2e99bf15fc3e5873119be00922b3c0910afe14be5fe95d6840f02442bf8fb70852129433e878f0f9a1f54912814119ca002c10386050402159c2974ce5894a001c112808f1dce01c452984cb007d081e0058605040e0cdc66fc08d1139187e04884a50d9e163c3c9861f1023524c38ccc3d1df5187e25284d5008213442a1944308524be40d480910c72187c1a989fc8c3f244430f8e0512fe24dc7b7891a8c3f355447b85cb859e3ad21a9cff5131d07e65af9535115e28d44638ae3022a4e7a0d4c091094a2eb40d486030e4e29347438c3f001610bc6c488c3222656cc8db87cd1a7e530a0d4c4a501222eb41a9828504fe06a42fd8e871ce2002a0d4c353012212940d48ec10b9607e42db85b925d2187c2b19475004a1e245e5461fa0d629443998e7283f33b047de93d70c0a07e464087770f8e09543c386508b973b042528091175a30fc302906b0ac64d120d4c27f050a024430f81a90f122ff45e585cb0e3202420d4c4a501222eb4099944309a2135493085631cda088401681a90b6e16e4012833927bd06a60038429094a44f4948802314da06a410886f72701187e13f80910666087430f878917fa577c66f461f894a510c26892611bde0c4a1a9c4a501222eb400783530bf619bc6148e8700161e3c1d68df51f4e400a1a9c4a501220d4c5d6861f1d822d0440884c9251e14e473c93331f8a3394974878f17ae1efc6e948118d9e1e4c75e8e4a8c3f12940488353001e187c40885b70b7233943c787bf0f7600940a78e5128fd33962dc85b70f0a337e0128bcb86724752408c4a501222eb421491eb10221e3c3e687d50dee288c10886ad238a30f49e9800a8d5b0bec5c98e5c8c3f0244252879309aa1ab430f85b70b723574b319260975b087c5e24b9383524d220c9c193225d28d65af93790e8a1d1cab8930b16c63aec4924a23828e4892408c0910f0a1c665fe95090f851ab604884a50f26351c26a861f24c208549e994908c3f0884743802d0a0f18fc1354353866630fc10e860704d2483c7e2883083ff24944908bcf1239064e6b691770015024621484a503fe1f343ea8719012216cc2848a8900ce01a40c98507273a47e46409227004a4b947418cdf2166079497c87031ece3a349308f0f1e36150c1c882bb1f521e8c46f88e1115e30345c992c3121a448cb214193812216cc8fd85090e321294aad8333187e0e24a3040918e3207fc3ea87cd0fae10a425280910a2647e44088a3506a655540c982710f0e47f430f83910d4e288c7d7842d0a860c144878b310b6e150403986ac9663264449789eb12f6252c41cc1f7022e0af458246ad90721ab44b4898914c334ec48d4839928a250c32c88388d5b0b3c3ce88d9100e2ccc47d46a79e5a59a230fc719032647f40ff87870fae1f54048881123f2129451a95551d0604cc28992610d5a10340038d7a832707fc3e687d70faa1c640488811094a47e451a95551d060d4c28984290f26187c3df8a61074a010c00586bf1d0e))) (q (q (ReplayFast.packedGroup 6 0x193c1e58101001600c46a284d30a8646dc62c81ab25120c144888f4b11fa098678a89071722236447288dd100e201447b883b11f506a60c5809102ba2e1433d8429080e06a43988c2f237209643e541a9880e057404884a50a2649b433d878d0f9a47cc97c818b0fae2e14138842903520e441d28b41227a134c0398543236e0984045802522ba0c14487852d045e14d44c889891ef6246a29ac91104a62364403853505860a6229ac9731ef62462296c6f725f20bec48893cf26de2e8c085884511ba53544b442618a26129433d8b8524da4be40d48b4109a646dc2a186f704e209845e28105175a03ec10c82fb039e07bc47e891126de23944028535188623ea203c15d01221294289926d0cf61e343e691f325f2062c3eb8b85085216dc2dc87bb03520e94203800b0c0e2f14080864e880f144c252867b170a49b497c81a91682134c29585430722101c8fc8b2b121e14b44c889891b3e41b2296c90f0a5a24bc4fc89eb12f6252c2a9cda915662d8a296c8f51ef62422203c67b170a101c3b99064880f00943278d45028a0a3a0d4c2710a26129426884d50a86158c020849d082240ec7a7418b82ba144c048867b0f1a1f5c8f98b85094a43c40c581a90afe101c0108731079e46e45ab81af1ab605443b993930016059c0478071081a133c01f4407894a1eac130d365094a13442b1800b093a0f2c20341a98316129404890f102ba144c33d878d0b6e16e43df802507de08940478def251e13420aec091094a05742d98a8923f60f641eb81a903fe2934944803706820984035440592ca09dc59841ffa31610cc89e8015225106a604885b323f60f5c1ec84a521e2062c296415d812210a425281a902ba180c393818b062616dc2dc81ff004a4ba46478dd915da1ada189c7270c064a24617939107b63f54326925103ce1b420ffc15d031602442528a4d0e4e180c2db85b918b22e8426b93e9006239d20c5c091094a29347408f7d044a154c0058a512b9d05760d48091085212940ae818b0bf619bc3bb81ff06260eb41a98c2f227a4ba45db803b0ca2007c3b190d886a716dc2dc8bb686271294a378633236e08d407d84d70062089a0ffc4a5012217ec3bb866f21e25764a49822500160eb4a3786330c5e37d48db816109ae3e2cafb8052831706a4048842903fe0c4c0ff818b02ba06a404884a50c8e0d4c7de93d7000e00243028777230a0a2c113435382ba062c32381ff1d8206a404884290b6e16e497485cb28ea1e24012873306a507fe04881ff1f36062c760815d01221294323861f0afe4f5c30282010809187e0ae818b0c8e129404890f11d8216dc2dc92e90b9641dc30f46478f0e010c79986f68c3f486c5eb45cb8ac6159483586f700862f5a0ffc09103163b040ae87890f1613245fe95df20ee4ba477d8bd6831706a40488429031607fc189c7d50cea1c741a98c9a83ff129418984d5031605740d48091085207fc61785cb24c239b4003913c8b971294297c237009e1ddc5e2921a83ff129418984d10a86510c0c5932b02ba06a404884290b0a16dc2dc81ff0cfa0a2c3c692610f76001c01283db0997051432941ff921e4be45af81fe8627062c995815d0352024421487890f162ff463092f9121e0d4c38187330626150c01285b929ee1f1a1a9cbfd0f861f142dc833d03ce187c7b84313946a24420c5c09103161f5495c871d2bbe132a0c5c4a52656191c29784d1236e06ac26a80410a8610a4a2192f902ba09c40d4809110220a2c9308e6d044a0c4c2a08777060a104c488835311fa293c55d869f0b9619940c545cb8b96250234fc5cb1285062e241918f0e160a446278eeb20da308c4708861073622f434f817f01ea062c844883d0576203c06d834c9577172c4a34a4f8b9624e2408c28f2926013c77d452f812215fc0ae87890a5d191e0ae81a90c8e1294268852b236e13540488429102219f4145878d24c21efc1128dee90230a3c11b82e129322942323c5b90b6e02443c484cb0e662942265cc9100490f9e10b939505c206f415b415d812212940ae83e70bf619bc75183ad0eee1324947803b0016040494992e90ca10f9e0ae80910f463edc0d48429094a3b0426584c9099a4a3c73c807307ce14e42db92e90c8e1e3c6308e4a8c8f1e8c4088b5f17421f343c292f9121e2f5c4888773184e23f4713914f11f50f9e252815d1d8202443d184cb099243c498f933325d20f9a265c7910f261f3472543e7894a02448788ec1099241dc5288733066a002c55d87851ab5057604887a3094a05741f385fb0cde51bc317878f236e1f3426b86fd089a4fa21f3c15d01221e8c7db81a90852129400783e7185e132c33e858f0f1e293c3e6801f25f2243c91288730e06191c3bb8911146a150c26b853b1cda08ec0be81ef1212354433288fe9aa31d1c66788c7279a31ea51ac25311c2303451a4d138cca2e9a51ac90711fe120c3a28665121121ce3e580cb227a1504356c3851ab5132e04887a307ce057421484a509961e4ca2184d109aa4be44878543008223f4488842904a6238460680910f462d7c21481a9185e3edc2528d55120e21cc47b8c3d0d5a28d45f8c01f0f96032c89e8541001218141c286d08d5b2e84012912f00161ccc8ae8605070a2fc2265c0910f462d7c1f3815d1f6e10a425284cb0a7253dc20987c70f96) (ReplayFast.packedGroup 6 0x2f3e317883316d251bcb4081251a292e864d292d313d52b363038c268f571f2c19d8a8f10ea1eac99942bf857a0c240c38e691bc1028605082be9577051c93c4a8f828e497250bc5b912ed204633f88110ee2305c52348758c0e05049494815ac76514231dc9ad142e27621e2c03f01220294090915d0e66078c5368c510f862a3c25583c50c06389c97886bd0cde1e14ae3844d0e0213cc29d801322510f1601f8a8f095602440528e9b003e1ccc090915d03ce0f143e18c5114da0ce41958305004607fc89e8ab109e601cc97183c10f0a1e247b8800f0ee617ec3038815184e244448794e311be236443a88070c762ccc47b4a8f807e007c04880a50e6604848ae81e7078a008c55d8a8f1c4e3d247ea4abb81220294399801f00461dc4523864f0cf62e82547c02301220294399803f22ba079c00f8121078a0d4c6288a6d25f20ce4195913d00e623ec4488e7494a327f48a78962912324448a788f88ff325c44f0895b13ba261c4ec86c9229d18ee4b6897112e630244b545b992d62b044b9447f88fe57822dbd11f24e90afe7f987f9057e0d2a2d9c2bf0ff10f1600386050caa12c41c2912e86a717ec8ec40eb8cde17ec5eb403f94a216cc048803f1efa1cbc052860306a656947e387d90f9a0fbc55d85b7078a378c4488acd0cf603ac2b084b30d6e301c35f94d911ca20142dc84fd1306255c4e290df124116e64c3863b13bd16de04880a506a63f1c3e695a50c061cbc7be85b90b6e16cc0a78e730c9e19bc33d878707b63a1c907842f285234dca0c8ef528cd0f1601f8091014a0fbc1a98fc70f9a1f64ad28f7d0b660f1465b8a8f130653344ab89c512422e1e16190d6951f0f1404885850b6600fc7be80a506a656947e387d9157632dc2a68ec50586024405283ef0c061cbc0e8863b0a9e2bc446f88e311ca222444988a7100a43ecaa08bcf0b9a0e44214847908fa40e433d83c101d61374013878300bd18ee4ad8925060e437c7308860878b00fc04880a506a60f147e343ef8c0619f4638435381220294301872f0b7216dc2d981e703c63dc47ea86bd0cf644fa01fc091007e02943ec902286030dc41bb82dd15160734057830081d71ccc5c383ee807f16dc048803f0e4a0294ad287d50cea079c0ee8b090ca631cc1f98b6a807f243c1a980eb007e14b647a8667121100fe048812106a603ac2d985b70b72029431d852d0ba6240447d8d810cae1ccc1458bbd18ae1f34259821b25f2065c01f804111fa241c481878312ca0b0cafd463b921a14b447d86570b0a2a3c6d687330c7514b62968b5e81d70d4c075890e9d8b1e0c4b143538122029439985b70b6619bc2fd8dd906a6193c0a78145029637d497483ed051e3a8a075c90d012202942d985b70b72048455d80eb0ba621e275ac78311f13a7e78c8ba481d736b4075489192e213f44b740eb8e661614075867b11f62a3c31dc63b029e0ce45e5864f0ca61f343b983c125f2483c137827100ba3a4c44884dc9d2724f44df89211a76271a448c89115c65364488463b8c7639d62a689828c7739c41838783127a26fc49082bd0c7539c64ae89330aa6245a547d5bb10f323e41e1c783120503ae29680eb0f9a2f2c1e1893d130626fcaac896e81d703ac49c899d12fe25ac48e92df2ad22692075d2f910f203ac4008a8f11c253644c840eb958238dc4a189eb090603ac7564a8f900222b447088c729b2596c5d281f7125d21e6547896887870f0c2a8c78312a50f0e1e1854d8f0625421e1c3c30f0625721e1c6c1158222cc456880310f2229c4638783178e256c2a6855107863022547c97112e624642418a8e9577024448043538122029439981210b7216dc2d9866f0bf639c46ec8f7106a64ba48ea84b114c618bca3787cd0eee57dcb4094668ba709fc10a920e8a5b19f429643c389060f0c5d28abb0ba539c62fd91550ce2052c5eb8a4707964a1a265c67f099539464ee89d912822d8c4924ac7958e26d2527c7b1149e1eb2725d58513b538deb3289ac9c4f007c01192890c063dc241dc00710760092710c147237135466a885409c2b06947874df383c20ac26efc3390292087c1374ddb8d9a25226cfd033235d34de00a80131a6e1c0421794129b1b1a2c8f44d6f8062002a6b6c6710bf651ba6a8c46b070a44f2648d52101961f2a63dc335214d29c634d8a71264131662fd8776970f3bec5c34443a7b63ce48d7443f888610fc2e64c578cfe05141f786070c9d2f761e5838e8ed3251c4a48cfd1295076676083b90d72113c0ec8768840b0814093817c97471804091863097232bac00c87b3039218c255dc0d91fe5293e6588ed6946b2f747f493ff1add284e0e69422941354dc3a241938b66008c1ec8c2f247e064a41dc08b227920ce2fd963318ae18bcafb8a369023008443947ab8f961eac19c8147004a11ac32947ab867a30bc296469f9df62824005464793fa24bc5e489908c3f189c02145cba5f22b8c45c857f264231ec53a94e48aff27f44fc905313d514d64218ae304a64c644f5452d8e66051432788330ca510a64bf895311d224721f3c04f07cd101e3028a13004906a62fd83ad2cee527a0c5c60504010576252856509ad0246048815d031616cc5fc418b82ba144c048867b0f1a1f343eb84a524da2e1413891f3085214640c581a90d2a180c3938a4d0c9a)) (q (ReplayFast.packedGroup 6 0x14d412984b3096222ec33788330bf61f2c1a992dd2aae35acb4086308a6b17ec3378b57150203aa1fbc08b007e0244052856707ee11ee04880a50bf619bc0c5929303262a14743955687ef0244052808b0cde0f140128253096212cc5d942538122029445d808b0cde20cc2fd803f0a7215046b596810102563c00c4193812204840528bfd0fb230ba045c091014a00fc0c9808b09562ac41298d1511760244052803f0326022c25582530e3a4be43818e9b19c604845048091014a00fc0c9808b0956094c38e88bb25f23a6c3818ce302421eac62b847b00e6354427884fb0bc5022e0c9803f0116370c3e34277923225ca0ffc67d1779022e0c98ce31176024409080a50faa4be4045867b04ee1c0c3de81ff0ee21dd452383f716ce0534859826726e209c4a7188e1181a23d4486890f11f655c48f7890887ef024409088bb0faa07fc0c98ce31cea12cc13b87bd007e14d4039802100de227406a80150162318a0ffc2770f7a022c45d87d50326338c0488121014a00fc88e912103fe0fdc2a1853b00e651ac3fc41ff804215342bf81ff0d9644f22bfc67b079618145b390388a9b226c50f83cb20710fde3ea803f012222ec88e82770116064c6718021024202941fb913d00e639d429ad2f9112232da1fbc7030faa0f2c302838f0826528c47088bd0afe243453a890884ef0244052808b0cf61f540c98ce3004222ec090803f0f96094c40883050676032c3b88775096212cc3279557121e09dc2a1942b291a513463180150d06425c2a681f91ce109de4878e75034e19ec13b8dad001a3214488878928ba237c44484b909760e44020841104961a0c24e42778a6a218465b81f91ffe24ca0fcc2770f063a4a0d3c9a90f062552045c8bb0faa4be40c98ce30042024409080a5078a00fc1fb87030f7a022c3b88775096212cc00583db0ec62d7c0fc81a70a86513472b84072c7a11ec039853d0826172c46386471792153c492447bac7a20543fc44078bd626da0fcc14d17721e1c13341a78e06048497c87ab2c7a378c23d8b5f014a21dc76b8815080e01cc209853d1ad6069c8cb81f90ca2555c1b38a138f063dda1b3d34b212d07e6381963d16be378c97c87870c86042409b8d57008212ec1b3888b05863034323408b87ee1ef43ea819319c6008445d8091024202941e2803f223a284c0fc85430a7639e40458a07870a0f6a0fcc091117600fc88e870325f2064c6718021024202941e287ab2c7a2944045913d0a8218142098517121e172c46392f9140e1944595814703f1281e97c86570cfa3394323408b8dee0324045808115e632cc77d82fb00160e3ca91801916aa19f45034a518326338c381809111764be43d5963d014a00fc3258d51216603241368285121e07e60fc891094270fdc38188bb0faa4be40c98ce30122048401f8b931413150ca26853b1cf201cc20987f914122054b1e4877a8a2258a439c30704e6094240ad2f914a24be440a914f174227e23d5c9b7136a26bc5638c471329101eb1e92f90b96231c3239379058629c21fbc7d50326338c01088bb0122029401f87cb060a094c3b88775096212cc3b183db0caa1934aab8787190a29a2129c7cb0676008404880a517e221ca0c9c091024202941e283f70fb2094c0c9802487ef024405283c5007e0e6e588802484a7284c45d8091024202941e2803f0fb21f543de833d04a619ec5ab80250ee2388488e91211841094e0488121078a284c3ec833d0f7a1f5445d80a5007e101c3b88775096212cc012800b029a45dc5dd929322ca0f0432b878704d61eac6b581a7232e042409b8d570082150c6f1839b0976222c444880110ee237c1fb825329a227ac56089fc8f573f1429e439b936e25b44da839b0bd5101e0488121078a284c3ec833d0f7a1f5445d80a5007e44742038b930a8614e43d5917719012e4e45d87d525f21f640488121172626dc4da89af158e26541cd8c478cca463a5c9c09111761f546f185e3921e24442f189088f571bdc04881210a7614e497180250016107c04280190f563fe417d8b548f57024409080a50cfa1eaa5aac211172511ee4bc897312f6311c4b5439b9bc64be44d689a9136e26cc4c089b5135e2654a2e87090cca23844718ae320da3034453847b0736036caee4a13812202941e2803f16aa1f2a45dc091014a00fc3e68c510f8e2c443938e690196284c55888ba942719bc2fd8e492a7256548198f36917739a47308091014a00fc62887270f9a2c443e38c1f11761dd425884b3001629ec50985691dd64d0424e90391dcd3bae52182f52c093b9e04880a5007e1f343e38e690676338c45d84b30962002c7308a7b276922ee01f87cd0f8e39a4065833b19c6398404880a518a21c9c3818b11183e04841e28cad267a30742a085431486104c88f82f50f5e1afc45d95bd207122ee6f18a091212243434d88bb11122f1c2a8c551132d3b5e4de878312b528264d989b5135e2b1c4ca86651412414a734c091014a00fc3e68b11078a0092730c091007e1f343e380a518a21c9c5408ab11b870cec43c4a138f5a1ec450992dc9233330448c4d81811a44f20c9c0210956064a336c5fb0cda193269bcef5246d02860508a10956312ac06780cb1aa22ac268ad25314162ac46598fdf24a9315e4b8897712f24c744b94c1781fe0542604cdc32511) (ReplayFast.packedGroup 6 0xa145c98c0918233bc45444c098a12128c5f88bfd8042034459691fa97e3461c03584d3000e15dc1dc4bcf8d1e1f846fd4b9389461354930802d000e2a24a2b84f480cb40745538bf9005a019475e85c51b4611d40b3921296ab1ec43738ca296a303dc6ee42338766144c74784d90ee20104319810b04652bf608b86670d9a3c5a55ac7ed15f92ac64d789cd0a8a276253accfb13aa27842a289b694e359bc4834a698fc629463d787ad05ce328a515d0331fcd282633e878e92ef180c4b9c67d16cd25a62a284b8926b58cc219491981a2170245dc3cb074e102a244c01915d633221e3c7730eea0e3a1d1c3a3004a0f1c24445c18b8200fc2e3489d88b215f2448c891097507f60a281fd02f51226244840a912333ec2a289d4911f2a2c93d801890ef17ec338862e902b11a423a85f69023049480747f985de1f943d747ab8fc61ebc3d685731e711d8eb3091f90a2a143c05289b913c6272489d89d68dbb085c123904700a22d421a9c5fb0cde4a4c1a946d18bfa1b7ca9486d108e6190439e906728311b462fe86b50d6e0e1483393850ce618d407c88a924aa12bc94346cb820a1dcc6a686b7089a1af234fc7751c9917ae56791270145178e16781f71f0a0d2a2dcc1010eea1dcc949864f0e561a8c73c80248b471eec3de80d48aff00fc35e81051b1245c4011801f23b5157627884f50b7616f401b800b004a1cbc6a645358e5a1c9c1ee44638bfa3cf431a812d024a3c1c8bc43b7aa2a48da13bc61f206a0292129c03f0b621394b6141a7807e16c41e896c2812326e48de89ec807f094c01f85a30fae1f0c04880a517fa54240d34253807e168c3eb8091014a2ff41298a2a834f0244052803f0fae2ff42d182530ace0484ace84631ec63cfc2ae83b70aba00fc7b180910242168c3eb80a504a63cfc29a82770f861c0c5fe959d08c6159ca0392f9034e15fc25884b30f1a145434f8b5f11fa1534162457f807e024409085a3014a56742ae8f630fae094c79f87c317fa44f46a880090c0a19440a88bbd1839069e01f8091280e069a2aec03f0122168c0528567280e0b14048803f014a567409085a308c6159c3eb87c30e063d8c1298f3f0a6a09dc32b867d0cde101c97c867b280e39d42a6d09b245e237c4958927123a22bc5604407880e26d213bc03f0b461f5c3e18703012202945fe856702425674231896d12ee25e4361854d076e02440528121007e168c2b387d70f861c0c4b6959d12ee25e4361854d17fa501c4b98277096212cc3c685150b7225ac34f88ad0cca231ca9942778122048401f85a30fae1f0c4b980a50ace1c0c4b6959d12ee25e4361854d12d244b42a088c7082609dc5388bbd059e07e22a6c9790cae19f4337867b2a663c642dc4535807e168c04880a5024256742318910876f2a942fd88332b2a14542a0855d1d0a12c41db946e88f71b746a08766880b04b431843f78e5e223a1eac6731e450f16606847918990afe19987c684c34c5468042538e661f0a0fcd3a31269064e2fd928681171c94a74403f812200fc1e280a5024222ec04592890e4e180c9c887c30fb2064c3378dd91a1607e46048f3f10f212ac74d8d43250e14ec1db810b0a8618bc35f8253132225a44a889371fca3ada129c91111f6426c81b88dc83f3024405283cf08f5064e01f8091014a022c39387c30fb2180c9448567117604841e282611e7e44c40c984ab0a7613cc15f87850c9d064e0488121078a00fc052808b25121c9c3e187d91176159c130833d1e7e4e441828603032619ec32782bf25ba14eca6584270eea12cc0a080ff01ee1adc35f87010356004c0e6909702421a5428c890f07aa1014129944d03f252da1eac99112d225444c4891b2a7e24da129c25308090c4e862896c857f35acae38e430d6d0986301928918120cec2168d1722ea30ca0c9c8bb012200fc052808b0e4e1f0c3ec812125124e4418286030d2a159c1e2851903260f6c7ea864d0cfa1e1c36890d90626001407f80f72402240435b8c85084e1afc4888701035623f4483854f04a73554130408b807e0244052856711760484045866f0bf620cc15f84ab0eee14e42a0825318210afe04880a51176022c337803f0ace20cc2fd8121078a0fdc15f955f1b5a3a1c46087310a6a094c19d8a4719660534a2490b30a8635acb40862f07222444a3188df111212e448042bf87ee0244052808b0bf619bc09088bb007e159c1e281930a6a338c15f8543291a565403983d5130259b44c343d59cae513448894b70d86453a15fc091014a22ec01f8567011619bc1fb83c5032614d412985fb148e338c09082bf0d7e0f543188391021604942a689811306261c4c8898d131e13f4622454d92224e6ca319159156a237a15fc03f012202941e2808b07ee064c29a8ce31cea024405288bb007e159c045866f07ee0f140c9853504a61dd42fd8a470afe153438180bb0242178c488879911be23844728889108a303440285eb057e2f3c6d6890f0c8f24341c88c44857f0afc162cec513890afe161864712ae256c4b08917126609e40fb82c5057e55f424087488c8f437c3c189208bd717ec4b8896f129e43ec1c88b69179e042c87b89348bc726dc4b68955136a247c2e5c2c321be3e7c3cf457f8bf6050408f8d8d0c62042422b81c10df9153601f8091014a159c1e2808b07ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c2c046979abe4eca2d9c1b704fe3662220c1b705a709fc6bf41b7973e06dc48842c1858216ca0dbc675153e23f416988fb0cda2ce43678c33036e143c48084fb15e2237c4448e7a836f240c38f87a3036e579448342d3836e30cc5cf87a30d9e2ce438f866d0242166426d850f1d8a110416989e0888313ec22086970f32237c44489050b162d8404884b88d2f28042c589d488832d4c2c589d0836f30cc4808da50cda2e7c33a86cf09f62ce438f8a9f122206dc4ec89bd16e22dbc16994c71c12237a169c71f0cda276461986cf16723b144ee8c4f163218ea0dbc7a3122619d454f8b390d9e2e7c48884fb1d262ae444488a111be17343cc8441294619d454f866d16721b3c5cf8c331b4a244444488df0f3a06dc442881711ce04844818ec513a224342908417189e1a5c4c482d30f713b1633a8e0b0c061384a494e939b4a240c3368b390d9e13ec2878e7b897231f44844d71809e35c26fcc77b137936963d18db499bf1ab477c963319bd30ce36787a31ce92ce63368b3904fe08546fc8c33187a3bec99c8da49ceb244c738c77b18cd369659c827f173e1c7c6d24e698a8e24426cbc9bd138e151c4dd4c33967209fc6fc8b85001e19d45958509173e1e8c10a85430e3e2a7c9188b67240a59e410281ad019e3bec1a192b70b7e4acc619877b1b2d30ce61989bc9cc31dc42588a47029a37726fcc71f167209fc5cf8a7502421e8c10a86751656150c3368a9f032e4a2c6b98df91aba139c2da8e3d04d537e633a871f0a862ce413f8215173e29d40908a9f032e4a2c29d4a45984e00b45224d5d842a09fc6b18c9f21662bcc0a690c3000e35726b9d2050a7614fc273846d12312ce638f867516720a2cb078ab7173e35cc2848df91cc21df475989e29cc32ce41458b9f1221396e3b884b10966002c0a08ddc9bf352dc4b24d739672583c65c4c338a86271c2a389bb228e4e4a59cc5430e3e35cc59c8911120e00fc72d4b398a8635cc4888543167237e461985470cea241425284d309a23984027800b16ef18145bb4e61894a395e10c8bc49c7f013ca484c338cea30ca6fccb391b87142465c4b7786fa2dda6d2c9071cb624426b9c7e123c52ce638f8d990a8600fc3ea8b3914e918ee4d6863b14e212e26abc77d12251c7e33a8d150fd651cc5de871f0012181465c87eb0cea1c74327815103ce355c2c187c89a83254482d896497df0b0c47e471f8cea1fac5de8a9f1a2a1e3428a871f17dd311e15b82b101963dfa38fc3db2422008c38f4bef8cea1fac5de94731a2a2fbc6238cb90cea1c74a5281510ca5311e33a87eb28e62a7c623871d14da1f1432985af03ce0cf2623c6751a2a1fac5fad47319712fbe33a87eb28e63454303864d17131c7465c43119c7e2fd41884b539ae628024e8c9cd13aa1b244e844bd9f2a12f43fac9a5073a27aa375c39d0fe919b65a9866d0e3a19d4375904304fe17ec00481251c261d4465c8b759bf6317c5424b5396a617ec33a86eb024a18cc10c95f11712002454f878d07da2a146fd921107b61c7e38f923896a71bac0928e130cea410c13f85fb0dda08649a587d50ea232e46a1805110391bae2fd867516a6001c6a087eb0dd62dd45958bef1bb223046844bef9a821fac5a9875117dd2dd65a98b7507ae35043ea8cb896eb17ec33a866d188e2dd2375cd410faa2d4c2fd86752be61bac1d684a7003218bc6a380510a121e2426b9033048e085465c4d4196a617ec33a9473177a1e3c5ba837d070e2da411a877696a717ec33a800b043657c46918d4128e61e345ba8da50a2614545a94da5a4220f6c6ab815125252d4e33a85fb0016086caf88d4128e62dd43c68d230a2e0fcc6ab815116a632e26abc5d716d52dd62fd8b750cd9350669187d51b6d348e2fd800b095e301a68bc2c30f3d34563f5916c996f16ac28684f297df1c542fd86750c5e4fe4390871f1e460df4012865102a22cac5f7889500d2034c5794bef97de0e9c28b4c4795921d447914c338f1a1fac4834c098d1e2ada596cc11165a00848c34bcf9e4e446415948cd89a6135422a83b9000e0df46d2806b01a213c2032c50909462f3c60487cd0fca1f8c6238793156e09c41428c3300ca32dc46685770aca1ea468a87730c061814303906b09aa01049b693f315120f642c285c51a0e244c67288ed108a23dc47e8df711f5345628484a30eee345414985c501a213d41eb83b909aa00c49304d158a12128c8fd8a8907ae00dc1dc9260919b32dc6238c090f9a14243c982850fc630cc032800f156e1f945e784a3206a20747608c1d119a2fc41be83d90772005400b805321b600c42e2801f041e05dc324877699cb37e43be896312a2253c3838b9497e3128c27a84f101a22fc2466c16119c60ee483588cc99c7005400b8053000a04d265bcc4718121f342848793050a1f8c6198065001e2adc3f28bcf094632dc2fd83b5075a339440e8ce3151213d42388d150252047c9f64d15875a17ec2518e470c62383c57586f5183a013462c85c50016483400f820e99cb32943d2962e99c74db48c3811f10ea050400f8e470e7649e2664cbfd230d32de6238c09206a32943d2963898c71f346b44bb584462ed262bd3fb0031311e33e8c33981230be3e69306983b3af42b28e7a982314242518c10981314242518d231bf61e44344867d0516) (q (ReplayFast.packedGroup 6 0x3c944698639032a1f343f2821705ca110c9738033005a52643bb862501220d140108d07250213cc287908c81230b9479287e30f9a1f840ca84b511a6131c2218033005a001497381c1009628948698543042e18e431284db04fe2a64aaa824502c62adc7a2810b09f61de44f68b6110b2024455f44c78c46131a312c639257d188e17282172c22003431184b5032a001479287e3095e1ddc59e81c1010600d40178aeb048e3e6486987870f1218942be845108224a5a0e0c21705ca0adc51d80130381234e0ca8217098e12bc3bb88d30bf6242a469c4c7042e06542578777096a001479287e305ca1d8c22192e700960adc0e08a3b0c06242a0e0c017038215f48694443896a06540028f250fc6085c1728fd3002e004c2be84428ec706f40ca84af096a3c943e687e50fc6085c172804f17be142403283411ff20c541a282b7004600d483e44c7898e240a311c1951e4a085c17284a9009e2f7c123812d0f12329426944c79e4a1f346da44b5832a001c0028f250f9a04f42528fe514a641dc9bd88d31c1d06f60ca8005042e0b9457b802f08023f4a0cacf250fc21f343f1821705ca065486981bd024212d43118245048e010402a92e7002a32c415b8be90d2a1aa435281a10d560c5400584c706625aac61f84ad070e36b478885bf08ee058c0a3847909421d8c4fa877b1cdd1d8e4e4877b1372278c4eb87630a8a40424e4c7791391188e79284b5037a04840ca90d30fc21f343f2821705ca0a2c13f87870c46092c84b92e7002a004c65882b729323b1435281a102a2193c6b44623842e0b940e583150262415415b8c471f56002407e80cb002a32c41a286bd004610c225ac623032a434c37a86df05ca085c0de81211e4a1f343f292e7056e52645f48a3b00121804976812501fe09fc3c38345150a297406784b5152a35a2311c2e5042e06548698f250f9a091c7cc827f024a188c00584c78eee12b465c41bd832a434c79282e5037a2bac37980510dba3e643c4862d09b106f60de819521a63c943f0821705ca131c6ac8d031f7a30f400c86fb00a245ea61ecf2508ae114ca218fa9001a30f43c384109f7b3c9486987e10f9a3ef437d8457206a510c2688fa90ee2129c61e878716563774489890b0efe521a7deca250dca01448604d03842e0b940f080ff1a063f4c0288a249ab33c943f087e510b6085c17287890f0a144c12286dd001e03e418a86e5034a07840bd44c79e4a06f40ca90d30fc21f343f287e3042e0b9482a82b70196131c12386dd20261b942268457094a14e481a94431ac6171c3c2943508e235640058d5b257d131e10b82b7019609fc81d87870f12311c1a292a3004650cc1b38771094e128c252864f20be404c7f784d886cf13442698457140506f60ca90d31e4a1f3410b82e5002e004c0e086dd1f5609fc25287771df635a20cacf250f9a085c17287a51fca3f641b38ca5037a0654122824b001609fc26387770c0a35a21b3c36701f206f40058fbd016a3f7c12385ff0f0e423c3174fbd8016015400c82471fa611543c3942e9e4b0b943d88f251f7a00fc7f2c56502793c9617287af0f6211647c58217000a3f7c65780191e4a00bc8d84fdf802602d47e94fbd85ca1ebc3d884591f16085c7ec81c1194a00641b380b501f23f4a7d8c58f1d460c527d5c21705ca3eaa7d7c3050f71221e4438bd0987b085c1728245048e30f418a80511f57475c82a4fa9842e0b9414591e527f6091c36e804f00a21b947928093003e032c0d290549f4f14241e8867b17f23e7e6d196689f370c541224887910e31fa7c5c21705ca1ebc3d88aa315d61bd4055934b024a28ea7c4cddd070e19427c2c961158225727bec7d92b5644447bbd02900493d9e3668cf084c316a41304f6385ea1eba7a7c99d0d822682745c7052d452d5636f85fd1d1506ee0dd817694d329a45208b549e930a0c136c32904d93cde2898ab49e5f14543468f2e9e533ca43c84f338cf62f4a796c28b036d3ca63c9868f0fe13c7e26a845510393b261e891092c8e0e046ad8651143207a47644f1b9372153c5004c73842a468a3fac7f509711266639849924713c6627780d117ad3c5e86487f91e2b32c444e41f38d8e07ca718c9090a8a38b4b378f15073a12e44898ab90b1638c278ace2d11fd3c1e10a828921662b44782c14d14893bc633e8215245a490c5b34eeb87a22f5475084692d8536868c98da09dcf17ec6ec8ecfa3061942762c773208a4e5450182b729321aa492c4b7b825618b4b524673a1220f5c0a386730bf64a4c55d8fdf0016087c659916116f53a4e82f80211b4639ee2f785f71c2302c40734e09850a34b26d2c7ef0a2a56c20fdd033016e18240fd4c33a06602dc304863503f711541bf81fb00312e7e25383ad09ae40cc31a4b6f8b22161c4b3803f12b11a7e2518d450b861ddca49800b075a118c34f4b538a1212ac81a84d318222cb48c385b518092ce630f932a8fff1e643ff8e1093ab37641eb8e670bf619bc6a180f702c22eaa4e8c5111d9d110638f8441120d126624c8017041511064ea8441167219b433a89131212240c4e887d51936237c62f8dfb09f6222447f8bc7120127560db827f1d6927462208913007e241438e867519361f5433689090f2e2ce454f8c4f19e2528c48686bf042e2d147058a4d0eca0fcc1c3930e8d9f) (ReplayFast.packedGroup 6 0x150c2bd8f0d0fc21e9479289010f9a244c70087a91fb23f5447f966f17a2379c25c88a10d120e4441f862f0c6e148c6bf87730bfa180409480731ef20aca7eccab911422f4447f8fd58a1e3ef6b308d7e9f6b27c44cf888713c93ea64d18c7f13d13c96090857b1e1a3c663e68db6868b0adc15880cb06893c36090857b12be32f4b388878997b22c4b388d9892bf32f44af8d9d850a23e24afc90712be2404b138d9d0a8633546f3c90911fe221c487495f997a257c4ad89bd050a28246d5c77f13b5257e65e8dab12be19f46f34daba0ae23e24afccbd120204846d589cf13e227044cf895f090647c4b2994ec9b5732f44808d9d0a8636ac3bf89969b571dfc4ab8dab1146594c4448c7f137d36ae5e889c4997b2b6412781210cfa28243c68f0d0a2e32f478c8f250f8a1f1c8ea87310b8203346d58f95844630045e24dab8af614cc418860507961dd43288dab02ce15f451f849d11763d0e65887ae9e4b0cdc19a80250e6221d492e8b1108e2119c0c5928302ce2db42054f198cfa1c9c62083ef0c063f1c0698b569e1b3bcc6ab4c8d96263232779cb1314be32363e391d51919378e3978c749b63232c2e64d9d8b0a36743e182bf0f8e07ac19b80250e622ec26cec9130242366e482858b120d0d76191835c999b0b743f28ccc939714444e584d31c9a4faa02cc059179d22464448de31c962244a184d91937226b44d58ac721d9342613f90430256315c10a904f165601b42718c249633455c58c8f9498af085413f904f003e033c0a990b297af17ec5b491a10c612d663c5850925da19bc10a90e3209e18ac2719542969f52b40744acb89622b2a59dc1a129352cd6912801f167506ee25484a700161dc41d98d8c8237046c0dd941095db181c0a58d910c9d2a1e30283d709e2169c519c4f51e3213c24e5d181243d2666028857109a5192e51989128bdf328c2f7902f0f5a114c37d44c1804a05447da43f985262f5a143c7751fed05d63018727187a3f520afc60300461ca4849404f8c06192c02782870cfa2d3c8f2817507f2057ca498217150e2cd412381cb006646d438043f98c0611348b48aec82bf2d3c8f28175050e19f43c984fb15ae1fbc3ec86030c96013c0af845707f21dd410d800b071e2f7468443f98dc2005c8f2867d0c061afc7e98b6700820fe453a84bb1112237c638879927b9057e5a791e502ea19f456b87ef0fb20fbc325804f050e057c26082451e1a222e0e587008983010453a867d0f2613ec1f786bf042a086c6c4823b0016015438180130e022af41d38391001e145c0be84db03de2d64260888b1112303446f8c71282e315c3a489990906272a638c7991401315ea0b91571b3a1d225acc4fb136a26ac4db8b61158e26b487688cb0e9105d633e8ad70fb20fbc301864b009e04f45238c070eee002c0ba842f1cf211647eb815e969f19f456b835524621f646cc46ff8b1626b236ecac70b9919e692a864d25de5b0a180c64f25261cea0bac603004a298c7a1404f8c96013a06fc7e515ad013e06f820508ae11640278abd050e0c040a0811d0c0e04240ba86f70d4a45920bac679041205d2027c04f0952135a180c00b01be18142538776840b0a1c6cd8a8b18ad037e1438219043619f400580df0c9608141d684570dfe223c11d86dc840b192c33e80df043608643b9800b0eea0a1c55e86f704120814226845917ba135c11d8cd6840b192c33e80df157a1bdc10486ff043608643b9800b0eea0a1c5458019040a003c1e58bdd0c9a298c3a883008c9719f41438fb286030de4062830081bf037c11d82190eea0144512804f0c060a1c00586dd0c960064101817d001e0f2c5ee8aed8d46193236ec457074a00640078b4e8c97180c6388775002e113480a838f17ba192c007817881bf180c33e86dd18e2037c8d2815e8dbb1dd42548ef282bf0a1c8ca9299275a1c0438a901481bf19f414391950c061b7c5128db10dca32945ac824d29ea1b743ba821b00163f8c26b83a506fa2bb4328872902be426406f80b901960dba779c4a7283604740054ec5810214fa710c6031de538463ec8852951f195c5478b170a5a243a547ce110cae38845478ec5121d2a3e8108a8f050a3c460078a229d8b17ec2964e6f8f2647f46d14e219c22195c3028ef90bf61dcc012927122c60cec03181470c921f141348b5f0f1247f4b344e118046007c8f59249067217043eb87c48fbf1f7c8114d598b7616f41e884cb00491f6e3ed85a90f91340e70885ee98930ce419d8e21004930f672186bc8ce72aec339814721222a0c067826b17bf0f5c44d4af7807e2bdc35b86b522e2005c8b44af7807e1b84371916922e21af2561c689212217ec5b38221043e4954528c77b130528ee8db94c293eb0aec40688e31f2d275e344958c9393120c2a3918e91a754743eb95ab10b300942d6910e8aeb2944575857505d21ec23b5c68711aa0ecc550903b082217b474784d90ee231223b1c7d70f191896495828512c1188e2868b2e898f567c48444438d7228e43b5838d092210c21f3d5a11369070699387c508ea1f1a0dec09701da02e20cac2891585024622b84d081130b9410b8f250fc61f943e687e1032a001400388d30c72131c0de80910952013c3b182471fa609fc81d87870f12005c26a83e707720224353816380460d12048c4c7037a))) (q (q (ReplayFast.packedGroup 6 0x1444289850904e2315437886bf02d6242447a91e311ee1ec415d9031022e11441158721108e25fc40086690c2511464be896f0116082c22884990efe1c744ba4721822e1ec415d822b15662ffc08b8617172e0e444d3899f09ae022c38e8c1f0ee20a4c24c46ef8db21ba46dc877b12de260c5cb89968dd31dec49e46d98ef624821bad3070a7e14ec23684330c0a31921abc50d1971041e2878cb8815f1f8482c8d990fc203f4818905904aa2bfc3d880af05e6041c1ab8fc314d90d5e841858318ed041e45887e103820dd207ec2550de21b640b587e116fe3294083875501fa22c43e287c306c61e3c1ab81dd0b82082c094905903810ff682c8cb881fb36dc3f0878f07fa32f43f080fd0f1e041c12a86f104160a3c011801f03ba4c1c9348efb0bad041e3f0878f020e0a143748cbd19711ba612a86d90de205ac5bf81070fc21e3c14288b108a20dd628f83630e3a4ad21b1c7c501a61f0a083c0fd0fc21e3c0b582550db21bc45bf810706c622c422883750a3f00942e0872514d90dd637886d915fe02c40558a432066150c35f8375051e2c5419d87cf0f8a1614381851f18a6179e47d85b38efe15ce49e892117fe260a28fc9cf13de25d476d8dc110810dd6196837488a3346c52d4363a60e041e12a86d90de240cc57f80ab0fc21e3c1b1810710a603f43c68ca502d62dfc22885171b6e123e045871d183e123c012851b81a61f12031c063001511463788ca502d61b645bf85430d7e1142083c21d05660cc415b8f7904b229e4083864e88a3143c21a88ff121223d447b8669022e184c45988b51006212c47e84c718fe25b221ac50f09b62504492899b16e6261c5cb897086c703f43f0878f0f1a095457f80b10de232940b586d916fe40cc147837506c622c41fecd571c450d8e28b8b890eda0fcc6c386530c0e49da07ec7e10f1a1e3c12a86f1194a290c0b586d916fe40cc57f86ef153e09fc0448ac906c622c40e0851701fa10d43b987750432086c00592b516ee2f721b1c5b31ad103f69a58fdf01fa438212ac3fd0fc21eb43d780b70f1e1e341b180191e722b1451f81c50ede179c74a850f0a260fcc6f4803f260e194422882550eee291c53d8bb9051d095612a8101044d114601f8e8719710ff63f087ad0f5e02dc3b8878d06c6006479c81c50ede1d9c68c85e71d2a144c84083f31bd200fc9838e0b14f21c8477d8e7d10750d8e3f0878f016e005c81685730aee11441b1967502522b2417c416b8fc21a0437483fd0f1e1eb43d780b7038a0d8c00c845508a2322c0b5967487fb1ba434087e10ede1e343d687af0bce40b405b8e9500320ff40e48c8a88c3143c33d83d11d3611d451942e58fb24332160c6c10cce2f2446388b920a63c7421e88c511ce1ee42308a7d104e2b8c28c859d0a36162c28f8c4f05ca061c14c82c114210b96360866717922324457861302161df43bd88c7117229f40bf910f12220b944b7894f12e214343f18b0685cb085c1728f99056e00bc0538faaa21f49ac47b5097a52a3b4a7aac7d70b521f0c32084f68fef467c00a80b10fed320e8118b131906323257cc00b004a474c1d392ee864b007c19240c3842a09a457c80c3169d3d0e03982b49d9f42fc3e24c7d98fa2402428cecf0c99213e10c90968d8b3d84187c8cb1f2102861838851109e30344318ba5061e1b14050489d8f6222743d74c6f85ee3d0a619d111222631ba372c6e518650f562fd828b02560f540be81c71ea944362868762a2131e4c3c7850d0fe1441e1eb92869eab04ac7aa51039f3e59a427884f70042466a87ec50f0d0e2f541e88e6708d259a287dc0090c02559a87ccc010b8543de3e68912a1b7186c6124de98f5a37a43d750d78c0204ba7c5c7af0f622bac314934a9547086c025824a95233e2c36f902f15462a4405b8462a1a7012c00544058dea1012841c5ad210543266009676a18b17ec50684ad2ace143c73383d10e6259a27c8c66b1f2143063e387c52a4242fe23a85c0a1632a0c27b50af8d0251ca854c7e51a65428e1be8ee6a0d32834a4948bb91760f2c24e84691bb12fa60258083048e2fa405c828920d1425e10b821b260645e2201c6892b7e34b43198403001d424e0568eb986e60de40ee820c986717f436f8aa30f5a02dc00c81c918663ae2847c5fd0d7653fc4548a3f02523992844c6030cde54a472386df011228fc31787b3270a04a474446e58dca1eb4532845516a912263438488a10716bc0124a378cde28da668c47119a141f600486071bb941de25290950a721a8c21683db20cb376495f505b8a2631e282ac5fd0c5e18c4a7f88a9208f3fb423786b6a07f33ac0548ceea06f06a46fa502b8f261e4434687f0a0534a4c3288ddd25d2580a460c00517722304239873aa04f283462c501d8fc61eb276ecedd0f31405633f82850f1e1e4c809c5150fe1058e0108162a023085c15b5009851e05dc00783fb08060f1a801c7710d6e11bc35d4d1f8e52347a7fec771095a12ac7fbc6b70d7a11342184ff588d61af2649c7c30f8a324c81f4fe994e2317c6d64f87865e3e1a6aec27f251630a40448ff91aba51124d6c02100460d0a36ec6dd13593d8ea8d8f629fb31dfc4e744bd914622844448ae3097a43f47cb4fd5844a42a2792c7791f693c367a2800e8253241c090857b1e1a1f84482890f0242) (ReplayFast.packedGroup 6 0x16a413087c3093e320423987e0893f16a48ce9131264e519222dca0d095a12bc25584a3200e118c08d816b012e0c1424f808b1216116c6408333186616ec22887c30d7e1c0c3e783952cbe23f448788031082233c40288fb107623da420d6a31d76537241dcde111e9200e4a0892512e22f2460c8de08fc313dc12d87908f9f3c54527449f941a12b425784ab0946401c231811b02d6025c24f866319022ec2390c78d1eea1e42331c5bb2299127e25584a314ea283425684af200e118c08d816b012e242c5d88c81066630cc2dd890f11ee1f0c3318703086e222447e890d12221c84609965311c218ec6068d82886f237ca318910812f1f343eb849f0fae242c3e6857b14ea1ef4444843718d20ccc19d82fb012e03b405c89010edf29c425c839118fa542c4844437921631a43ea8333121e10dc331c6570cbe198c892834d133910de3eb890d0faa243c38287cd001e1c8414295990f0a2434487870514ea1c8470492f9086d1c865338407120e23fc14d8910893f29d446f966a82d705ac22dc11b176110de480890911fe41bc48844358d8627221ddc90711fe0a6e48790751219083e506819d1ff905ae25784ad02d616f42dd84eb053505ae08d846309461dd43e387cb0f9a1f543eb816b04ce3ee41428911145e083a0b5c7c70faa128c231811b0fae1f343e58a0d027e05ac3968911041f597c48593530776083c4c043bb841e263cb2e8986841f2434487932311e905ae256877507ba426403490b709ed046e506877502d6323478083bb22ba009408d814d1f71046e0b58c8d1e020eec08d87d70faa1f3423184a3095612bc2568771051e083c3378ea3150a1384af543bb895e12b427485bd0f765082107c91116be29d43e592890e0623d497c964b0f3223f446f88e1115e22246068e3717923ea208dc16b191a1f5c25184ab0f9a15ec53a87d51e02127c231800f095a28343ba87710cfa49fc53d814102360eec27084e922ca163c8ae92890e062a04138820f086e1bdc0bb845b021633d400c843500fe0ae221ac9012c7a10d44fe89f91742278221ac8dd28b905ae5068771086a1ef426f816b0282459226fcc8107b22eea0b5c4350f7a137c3eb84ab09461f3453a87bf08c612bc1478ea3122205ac52f83370dff0f6403584f682d7518c46f884502d623ea26fc7710f0a1384326443588c62c4c64086ff051e1e4426f84630dfe0a3c3c8850d0f1e19bc4358ef30f86159c3818721086a27644ee86c113bd1c8625586ff09460a3c3c7866f120a195c2e4890f11fe1c843b3ca4f1e2a1142390c91125f2272237fca0d0cfa43ac53d44638fb2320c2318bb08da31f64257951d1dfe14342d4914b217642c2231c7d91552137caaf43ab872a022c2fe86df046a19bc1d580a508c61b943e687e50f0a1f8c37f86d1141a12b42578721270a398c45490030d6e10c439e80150896007c0f5809319de54ba390c4ad141a1b7c5aa904921e62df46508e648dff1b7c2fe906716aa3bbc35a46d189e213d40688d670b8a11b435a4463875608d42fe808b01122a443e687870f0a1b449768a0d167a309427884f50436406a1d5c2350cde1b7c045850909462e0c59e87cd075640d45c98d470112118a1d5c66f0bfa0eb460880370016087c082806b0d761adc00f8ebe846b1b7c1ca86231c8e0eac37f850909461e4c59e823501f635bc51e8ebd20a91bfe2fe86df0c5e391ca94938501123a221d5c5fd0dbe18bc72383ad07560dfca948089211d1bc62568009000e3d1428783c9050a13c427a80d119cd0e5606d8c2f2ca62ec21a6c60124f907c6b33828b1e1906263bc90f681b701942fd80db1faa0624005927f02822a720c4c0db03ea022403286890c4604a42fd808b001212b41eb8d5b08c230fcb5e81f1031107d63e68ef283e317ec84486df07562e2c525845a83131bc439d802110b9036e2fd90a90d12019404580db1bb25af48488a7b141a1184007952907aa1bc4632800b2502450c6cc40db8d12188c483808b00ca1a241e885fb07ae2a14085812b0dfe0f6460a800f166a09c4142952924fe002c01380db11fa23e447b951911f5036e47e88fb07a259bc04589011b322a043e685bd0f8e0c1401f88f71086218415e830b1092200c4208807108a243c582834d052e241448681f103ea036c0c48545083216241ca46ff87a201942fd868907ae2a140a3816114121f346cc46f198ea50d2377c215043649544284415882e10522f3c6031f8e1c9c62080d30b8207046c58471177516ce04585111db21e42247c779126105ae48488f511fa36a447b408b811622c40b544518f5e32846f442f394a2264a045c08b0cea4c1a12ac6ff1355082e27884f517e203448c384d482d7022c33a87e681fb1dfc49440af92122404482890711ea23fc2a28669073a2afc08b88f681171f843c684510a1e4dd405787e101fa478c3c7825515fe1ec4179878d08a20a3c28790310de21afc0b589130116082c24794ed11fa16cc2f389748b671bbc2d989448ddf23d45ff890a88a311443f080af04aa2bfc07e87b105e6478c81886bf02d623fc48488fd11ea19a4377893b172e25b2377c39d0c2222d442588f72b3e23ea228c7e10f1a02bc12a8aff01fa1ec417991e320621afc0b585090a261bbc05787e101fa478c3c7825515fe1ec4179878d051e)) (q (ReplayFast.packedGroup 6 0x294337890f05f3558c48441cb844a014c052866f0cfa19ec32b901d039508960458053014a00fc35f844d0202195c33d867d0cde1bec0e687b10fc6072e0458053007e2424489890111fe0e7430888ad118e241c47a890f1bfa2432080c1010d5a3be449a415d87ae356a080c46f0e7654c400f8efb14c5014e045803f096e12942b2805318c21f8c0809443206a05743c2851327d208943d981cb15d61bd4028804d1cba358ca1a8cdf196a4cdc5b041cb8aca1294029810102ba4fa411287b3089a022c0e58e6d05f21bca0e5c08b0202014c2b282250f6612940ae93e9089a1bec0e59035007e2ea465c42258202510c2b284a500a605749f48c610f0a40d43f2808b007e1e9c1128637096a4dec9ed82390846002c5e292be896b159425293e91cda1bcc65082f99e8253c2112c0b30392090c17c410180a631842b2803f16824a3c75e881d0f0a144c1128101257d08960298b411d7a144c2b2928f094a022c7608e790a7228d42b284a500a62d0475e85131d8214e463087e3103a39e42e087e5007e26b42c2928f1f8a1e243c280730722022c14987730c4241ac13487b305763284942810b121a00fc4898ce511d6209c484822512f232fc4b1422591da22bc36086168203159425283ad076a17ec6ee8b910eee0404042800a811f022c48740538bb61f8c25a8565094a022c01f87450a12023c0ae93351cda358c7a085c722a6089402990050de6004c15a9677034908962b2800504491bce029900527fd023e2ed87450a261e1428487e90fc61594252808b007e4a3c043808f011a1bcc76085391ac61704a1a8471196a43c46ad800a8e8b159425a87448fd300fc4894745894a52f2379c3b515d6202a112c4a5007e023c1128a531e82358c2e391531061176e01f8fe502421ec451f85db165105be0b787c68ddb19ac0fb86c11d3e2d8a2e8c7cd21fe33dc1918459199915d610e8333057e1f1423a95210e7246a40f28f0f05720ba401a809288c71f8c2ba439983ce055a12ac681193502be335839d015d06ce3e6886a82d7287457e88de815f1b343ff400382d6241c04b8913141a12ac25180af11ee59bc231816b0eea000c4da81b30e06435438689b104aa150c53a87e51b6509564d582550ee21b7445188a1115e20fc29084130d6a29fc90086bf23ce193c8b289af0cae2f6c48f41b384aa2b1c4ca966f03661b7444f88e70f721df43bc830512aa26c4141814d04cd06ce4da854314ea1f943d887ad158a1afc3bc86f3136226bc57485d10cca55ac3a240038956241450684a3015e23dc23186ed0b161514b3780f111fe243c47a8bd10906228c45088a5111220fc60692eb0972011429083930732000c3f9887f036620223f0c10b15091bb625184ad141a0a340f985270b1615147924527941a29ec270858e83e71a241a641b38cd607cc0d9870f0839118e47b80af012e128c25584630dda12ac251809702d602bc23188ff0fc20e5429347e1922629d4b3787e11c02244447e8c132b6e243a3f0ca75130209544db86dd17ca304a376c913120224142a2858b1bcd174608b88f48a4f0eac2518097015e118c47f84ab122659bc47e890f1202120c48288f50c9615142c58db11f21118e0b58906815f05ac04b84a3200e283425584ad0eea1dc405789071202022c48989111c02022c47f966f01e223dc53a890508c623f40cd804509724bac6098681069a2a141c988d911c6046c08587fb102e229c75b88230a46174406c807a88c7022c2bd8a75110a2ae444488171142237c29085230ba2518c956879d082601cc06b86bf0576412405c82b70a4e03e434086ec815f025c0578e530fda12b43b8868116ea118c27084af2aae19446b440af89562b9c251816b08c613ec05744638fda025c5548b091ad10c7e480819bacde063e25c8c7d121105ae04b850d02d62b8477093d502d614343f78791051a3b8457084af03361fa434986ff031e169c231418f863e28343ba8771004a052c0848c8f031e13a4651919f06ca3d7a37fc1372c5655fa0cdc50d02d61fbc18f8791051a09c457086571dc2025c25184ab095e12b45068775260e19bc3f084e90b4e0094a10819b0e561bfa3f0c4a3095e01ac32b84ab141a1dd427b84630c820094107819b0dff4be448888f5120a0c4c8ab890f11be22bc50b8f03169234ec4a3431f8042038c2d5919e8337066c18f82b923660ac20b5c16b0fc2169c2d584eb09d212bc2568a0d2842490465986fe8fc30b0437fc0971b3113b659889fc88c7008437f42c18a1a025c2558a0d0ee205ac0a6845b08c619d433784ed060a212492583d91a3e2eec3f087030fc6244c97c88f5058222e49b842c1928e24dc4a4893f0582250a45cc65711fa0b3c9908fa311be3c844f444ed8cea28340a6850d0eea32cc13384ed00d21e1c5dd88b181ce217640a84691a05212633a8a0d029a14343ba89ad10061e1c13584ed00d229bc5dd480381ce1fde062919e88c705ac22d811b141a128c25584ad0ee234543118bb909da32cc182924d11fa118c4878901120a23dc47a854b0bc5127e4308e9883f325240fc89152156250a231c9fd129624bc598897b03ee2a1415e810b1609116e3ba877112e505ae04b9306823723f41f488f681cf467c3fb80e6812f128c80384ab095e12b45068463023605ac04b845b0a1a) (ReplayFast.packedGroup 6 0x14fc2178745947a2cf239dc0250e522d5a378c4db0b92161c37892c482eb180c46181748df71dcc1358103209d1bce0ee92148de300fc4e946ef9d8234fc7f786b48983180c3938fc72b3a31042f38363066a13042e0846d14fd1ab6591822a846b08d401a467980120f5c773461785da0dba2b5c0d31ee115a62a3855f859e304c58d8b788a0f0f441908bb9141a04f225ac545073a19a45cc446180ca094a219c6c3231d108e1af8692880b12948db84d109a64a3c1d78a0287f7144c81543758a1230221afc197007e4c1a129c5091bf61e4c0e5c28d0fe1065e0168035007e19f40cb85090a26144400781cb1e5a2ef414587f11972086e5c6835f2461072e01681970a26003c284867d039641f406d8374840f29e432940db8cfa0a1406d41cb832e00b40a381ad807e370a0d3c95b16de255a0cbc58f050a0fc209ec461161d00b601f80a5005a01542558d99020319f41428f45175a003c06dcef7171a070c09a4055807e36da016c0a50cfa00fc796903d051600b477d813d00aa0a4c12996c30a2e0fec1e581ad001501560168055034e14f47eb8c2b032d01560528f2d0cfa00fc08080db002a01540cb41a7805a0294796867d25ce065c06d803f014a00b497381970962002409e8efb207a3cb433e8035223a2f7433c8516832f4064310800a827b0a2c052903d0cfa2ef479685dd0a2a17a4286800f1cb606b4005853901b700fc2118100805b0a2c052903d0cfa2ef401f813d006a12cc10d802d0bba17a43f781970a7500b610d8005034e029401a8f2d051600fc1038fd3005a48b406d8967265a3d1465d40db814a069c002821b040e3f4c016922d0efa02941458f2d007e036c0e54207806a00fc0528f2d0cfa2ef43f8828b06aa48c465c8f451491069e14580a5207a19f45de8f2d007e04f401a8017024e069c10d92d11516071466c87f0834f049c0098017007e321402a8101111e519c2f487f080a70bd43c587851ec500ee10c86ee806b069c01a85690abe15ac521808b00a6029401f813d0cde17ec37a862f1746081c523800d0eee00ec14984052d8643f41be8b7c8077291c01f803b06fa31acb61403b948e24d4005803b0a8110166b18293286a5b0c327837d113605420d3c7e9034e00d42af808b00a62424487856926ea10cc052867d09561bc474d83d10a1e2db42d887c0834f00d42af803f0116014c4848db7034e12d2178c37906e203147ed42258cde1012103c5fb2c61072e4b0895d12aa258c4ad94a112a5069e0458053014a19ec2558e9b0642069a06dcf45197100d602980a503960bc406d87e3040e08940039019006a0fc601f8d98869b258c7c28952806b12cc0038005007e04f413f834d148a00d433e8d73156d0d3601f8af315324b845924225840e036c3f182f1039612cc0458053014a00fc09e8909069a14fc73c8539007600d4042877707e2089425ac90f122610ce52b890087f30a142c74225807e19ec1fc82250b82327c85b8e6e87f338f454a43f18b0a022c02980a5007e04f465c85b112260fc433d8f3307a20c8454a850f02ce59a21f8c90f1212339447688ef115e303471b88ff121a19946ff434d85e200fc029813d039612cc003834d086611b4235853b006a13e46db4375807e32e21a6c44d19421eca103c1cb0966014c052803f027a17ec7438c070eee00ec29f853b06ea383c00a8a3681b70bc40e5800700a602943d682070cde17ecabd953915d61e3c743893501b60a3a103c08b00a6029401f81cb05e204f452781ff09661eb43d881cd28464fa429f80731ff232b42c282bb122623ec67288eb104e081a178c1cb0966022c02980a5007e04f45b282f10fca32c43d88ac514ca14fca3391290eee3664141850710a5081e65f88f88397022c02980a5007e04f40e58efb040e2d941788cb128ce33746db420780a6029477d81cb007e04f4103866f069a2baca338b910f6618c43bb94e119410d3602980a5040e19bc77d81cb007e0d341f88293252614e40a68fd087e3022c02980a50396081c1a680091df6036c00680150cde0fc424e83f919ba2f5407d8a8487f300fc02981cb040e02941a6866f1df650541fc959501023dc459f43f98396022c02980a51df6081c1a6800907e219bc5d9803f1ac6230465c43f1814a19bca2d87e31f962eca1a6c66f1df6002c523853f1cf214e405483f9052639241eb83f081b7022c02980a50cde00fc06d834d148e14fc73c853901520a4c72483f18fc617021a6c66f00120d3408f8875028229ec6c6916507e21cec2eb8176840f022c02980a5039600fc09e8207149e1f8c25a8cb10f6602a429e853f09d612ac2588d630016327c59f44b5807e014c09e808b040e293c3f180a51df6072ca338cdd0eee505411284b1001632e465992dd0685081e0e5808b00a6029401f813d0c2e0154a3384b50c42081a30bc01519624f6a25ac1cb00a6029401f813d28ce12d4103c00b0962081a25ac053014a072c01f813d28ce181c66e9415096a55d42d085a52cc632e225ac053014a00fc09e94670c0e12d2112c03f003e358c5e041cb8116014c052803f027a08943d982f10396040400a84231942015400590190c2e18861458a048c2f022c01f8053014a072c08084230016181c112901d0f6604f41788ca1203212d666e8d5d1971072e0e5808b00a6)))) (q (q (q (ReplayFast.packedGroup 6 0x2c2ae810522d214d435e406fa0c201ba250c9050b0e241a201c403137a26ec4e48996880723fc3bf89cf1392276a083cf3d020e4ad2063c7d7047a031c070d11306762162063c04b11a61f5c7b9850d2569012e06382150bfa038402543bf8a124ad21ccc2890fb23ae2025c6df018e085c10a804b0dae1afc95a8f7d06a5091e47c88fd044e091c47a435391f223f447a8227121e091e0fb88fb1b422442113cd5511f9055e0fb8da0818f012c0268f3d0dc21b7c36b86bf0bfa57c43bb8353001a031c822819d077e0b941cc868702ae283434b84031b5a15ec53a87c317d2002c1c083871e76102c3c48479048e010448384b1044e1282258c9c7137626a45ce8cf0844f1bc42c389231356273c4c282271c3a12ea250cdad120e173445184a1111212ec4da44a1914622944448c0d0976242c47e8227123d055e2fe81252bea1be4980815688071b848228d070d0e17f43bb804d1e7a1b7c50686970b8215ec238846717d25a642054399818e1b8482285fd0eee0e646758a0d0fcd0e6620186e10dae012c063819d094241141df83530bfa1ddcaf8804d1e7a1b7c1cc8337066a1efcafa80250d2e15ec5f4800b070e0e2c23b44038096031c0ce86df0dc241141df82e506a617f43bb95f1009a3cf435f87c50f860e6419b83352bea03b40128a0d0d2e11b42bd8a750d7a244415680b9008222445a143bf8e5e1cb43528025066e0ac20cec7d7047a0cdc19a8858818f0d4c2fe95f10096031c785878705121b8402685fd0eee070487483bf08061f143e186bd01a60672063c3530bfa1ddc063840321f610b625192b4885310a44b5440388061dda1dfc5fd0eee1cbc3528157077e100e50692b4877f0494084423d8fae1f1c3e2872f2105031e02580c70a2a1d8a063c3bf051217f4af8800d06a6012c3bb804d1e7a1b8436f86d70d7e100c0639327047a13ec287851321f2240453a85370c5a432c205423d801a1afc82f8b7b082243bc1c88a75047a240425f804104960aec964879b11ca201447d88f911fa243c86f88f4847b29d444488df283a1e6496340c78dae1b840258353077e0a2420185fd2be200343bb804d1e7a1b7c35f842d018e1e246d184b0818f1e3455087c509f6143c480857b14ea42fc87c80cd018e14dc11e8241017114de3198391074e12e400588891546237c15d879b259112c63c487bb20be16f4107442d8bfa57c4006835300961ddc3e392230f961e2439786a520be2dec0ab810914190efe2fe95f1001a0d4c02587770dc21b5c82087932b1a410c3c7862d141a1f5c34b85170806102c1c383e31af60efa201c49d08ce0efe993922286a717f43bb95f10dc209fc78590412086413c01c8d08863317c43c485f4844f198462641d3842e2cf20e5c2170bfa06840928ceb26020d12083c509094637ec3138d468097316c02540e1851604ac201404b8dbe3cf437086d70bfa44dc785904101c22a2c123804b1a1235a2070d13722124afa043d29f136102161bc86f306e5020684d88fc809b00fc983804d0062021c37185fd010219bc042933b01c20a24751904300165a7c28b40e18dc6021c026866f010200fc36f86d700621fc45fa40999e36278a042c5fd094a03846a28352810312ac2fe8081085e4da41eb94a9191e0efa040c5fd19ba170c80b404d8bfa12c404084a50dc6021c0708ea7236e00c401f8f3d0cde3a3c3bb842d0b72089c042804d261a134c95083190b8d020636f8911010e23ec35f8031120e026404088de8133437485c893a8103222435f803f0dae00c404089130ef6243c00684b1120e146479e809911c223644718c0d100e229c47b89011206074c87e88fe81031afc36f8087006200fc36b84b1120e17f4371866f085a146479e809907de009404081cb020e145c25585b50a76150c48889130f32238c45388d9100e238460688df111223dc47d890f11fe074c48041078dae1b7c01f80310962072c2fe86e3010e19bc21683ef004a5a7c29b81068397163c0e58aa48ac31e644884537828e511c80a442d885a1ca461e929286333cf40408ec50a761a8c9878dd883a7153c281848317a201142ea85970b2a14dc38883190e92074c9974537942239dc410830d00fa4d52258c0a50dc646dc25884b329523a32259c03f257d12c6371808701c246dc252803f00623cf40118e8f07ba12c46b184a50dc646dc747803f20ed12c6252850925422d4c74193f286a7170c005433fa1a6091a070c4a5085e0eb451d40318dc63a140438f3d0dbe17f40708005000e12cc042853b287a272c2cf85a5014a19bc6038bb70eee3f2c01887ef0bca04ee17d80b881c31b8c74285fd01c2002c2589095085e45244e580a50cde15841df40e1810e00fc79e86e106a604ec10c812520820a2413f833f01c2029402889d081c3049410c85fd0eee19bc5768cdd094a14c4a7e806f0e76038406a43538dc63a140438f3d0dc217f4501808113a2029433785b90eee14dc3e0872924024a4a09dc6e31d0a3cf42fe813b094a12ac052866f0a6214f421686a319be30546ec83530a2a03dc0128b6901c22152298c5a50b4214c43e0c025033a0efa09dc6e31d0a14fc29d943d02761a8c2cf802506a602943e089d086a700240a583528f831b8c742943d007e015c747932b25d24192043c1211e7a021c37184a5236e) (ReplayFast.packedGroup 6 0x10bc1498e790b81215607b812e909319bca9448238cf612ac09e4821812a25da408c3d10956167c27840e181c208f2405c681152d18de9ad8c10893b0ecca19849d163e18dc00b90d68fff31cca9690430ff717fc9af47f38faa41623e8ce03145640ba3e0c2851e511e86a7f95ee8e271c4c50d473b8a1e2bec0068e2d17aa19ec1e88b2b081a440c76485e10946028a243c3a110de121a39ac8111b25018e0a680628de71814303936c8de318f4846445788ae1bf2371c0d124751a9e3618707139118fe24d84650b4e3012313cfb70a121702310c7cd0f89187631f814d0beb403c3bb45e58cde37c44ed45e38f2e46aa2e3c03f1209170e25b8e308b73562446e4575807e15d22aec03f0ab916d63cb94e281db403c07641d98e3607622d0c89b145115fe25b8fe88a6709e42f144f3819a324214ec661053912be80c90c282eb1c9c0ba41f3801207ca027cf2d009d12a62528c1c885b12ac73044078956396a201ccff0a650fde50693f287cf291c98f4219843218821f1c4ad150d0f4e506939c86a712949454351843a3e1a14dc7271799095e2538e4c812b287c44d4083a2d600d2005c083001500ce019800a805f00bc00540398072002a013c0270015001e00380948127001c0494005800a024a035c00500d501b6002806c848f0a6c4834213936225b41f3840680cf07b403385bd0b762c3439a901f1849019e03382130e6a407c0f68c2484270cec5864067a5da08540f680210046019c1e68e1b247e2be4642812b02a5019e011802125da08541098067198a002c09583d302a6450c6ec4221920224147cb89108427003c011802125da08540f68b1d09e648ac827812b048a3354b07878516b907b63ba84a3095e12b40f6826b2aae0a1c6978002841f1f4442e8f6483db138c50684a325da234400141bd935a0d0c0f5820e82ab243c47e88f51bc223ea09dc023003e17041fb40578fce045401b804b009a3cf436f86d70d7e17f409d8a7512222ec4b298e0909f6143c3cc88e3114e015c7be815480af24440018c3f0af61fc448582fb0eee08844838057037a0cec2de87cb0e06243c47f89050cbe27220aacd91012f025c489413b806e1a24886850d2c69045601b86890096013479e86e10dae17f408a813b02aa14245c98e09075a30440f684610ae23b1c59691870b5647ea0f6d0ef1ea615720aac03702aa144470492b483ab39a47b04155920e1b5c36f804d121e00dc08a86bf1222240c47f89050a8e161c46d413b806e1a242fe84a9094e002c08f86330986382421641158d1206ec82d40c78ef2251201bd31b006d025e47f89071b36381a01bc037122500f63f78fbe806f012c01e809702aa04ec04b803d0dbe0134063803700961b8c36b86bf0bfa195c34381150fb256ac61b95651efa0834123890f06a21f143818403257904ee01e86df009a031c01b804b0dae1afc0ea813b1efa045634386571222242c53a8907022a1e044b1411591fe120c47e88f7022a23846068d7c8277075401b80c70096013437186e10dbe1b5c35f813b0d0e29d448189110b6a243a0eac097007a012c0aac7930f1a1f6414740ed97560e046fa4097807a1b7c063803700961b5c35f85fd09f603b412b80970eee3df448081550f0a07b41a98a3d04262e3c0ea42138bfa025c3bb86df009a29d479e86bf0446296419b807f1bea1a941c88911056a0aec3d041ed809a1b842fe80230e5e35345d58df529560dfc7c041558dae012c07682571efa00f437182130bfa025c3bb86df0d7e44441a9822302aa31b419a872f033e07b212bc0ed0b8504ee3ec95ab041a04ea076c4fb006e031c025804d0dc61b8436f86d70d7e17f4343850f001a03b43ec95ab2b1a083409d9565048e0aec1a887c50e5a50cc12b83911bea102c00483e284af29d448084b91112237c3cd8910848f56ac70b8025217e362c2368c010afe1dda09dc7d91e8e0b9416e8e17217d03b601b850f0d0e13ec01e86df009a031c53a804b0dae1afc2fe890f048e43246fa8391120212e44448905120e237c6788910807b1b7c02680c7006e15ec0258f3d0bfa095c2d086870a1e38442dc8df5074e002c1108777200e00f401c904f0f12444c0a9826f22c60ccc076813a8b43095c36f804d018e00dc2bd804b1e7a17f42e38c3300061f643c48c3f0c3a0bec2d045c784ae170e01b80c70a2d16966658ba484af031c01b82570dae1b7c29b804d14ea012c35f800d1206243c2d289110b6b23f447b811511c6229c48389051ec223fa2d2c04d006e095c2dc85a50b6916e660092e48b6b1a1c063804b0dc61b5c2fe8df50d4e008c3968d8b03461f2c35e8af7223e103a2d2c68704ae00dc063804b009a1b5c2fe8333219237d43538e6f2445095e29b8037018e012c0268f3d0dc21b7c36b8257141a1694199903e8b4b12bc02b87750af61afc17d81bd00423ee487492010e06244448588f7121e23d4b5088fc84af30cc29b86df009a031c01b857b00963cf42fe8c3f0eee3a0c17d82210016095c6fa87870b43015c0de801f067601a46d742578c4e0df43c9825709e900de79e85fd006e1f9c87784a30a12087c6a382211a9114de3ec8aa88a6b2e9c5e4897e820f24947d18986806f012c08387d9006e12c614788d4806f013479e86e10bfa1f9c87784a30a12351c60883ad006e)) (q (ReplayFast.packedGroup 6 0x1ce2070c07506ee1d8c34387d7154a202c073819d047a038402b85fd264e4bc4841880281cf01d41bb87630d0e1f5c552880b02b616a40e880e70d92548445840e78b5201d41bb87630d0e1f5c3c8880b04fe0b044d680a301ce119473d41d186ee1f5c2d6919c82b71f5c1bb8075154a1f9a0abc6c3053901d603a815706ee1f5c0ad871d0e661cc44999083004a00843fb415b82ae0ddc3eb876302b61f1c0f581d10e461d64b53802483a31f5c1bb87910ec601d40ab8693051a200c010885c82b701d40ab90830e4a07e43eb83770f221d8c3498285256901d603a88f70fae0ddc0ab820f21061ccc0fc956080eb0fd41308157041e420c392872f03f2242403a898313862714248855311f501d60ab820f21061ccc01f8fd9091a226411487d706ee1e4413887630cae280c1308157041e420c39787330e4a07442c28909092223ec0ad8a4f0a86328c2918521035601d403b877f082a27ba248c2290fae0ddc3c88a0304c216b4147448d92121f5c1bb879104e21d8c32b8a0302ae083c841872f0e661c940fc848d022e38a2246c845115e184c35f92f91d9a1eba1faca0302ae083c841873303f238a2130c37702ae083c841873303f23a72107c15706ee1f5c10795650f223f346e387c7259a1234885420f82ae12440f583770fae1e447e68dc7140609842f7820f01c20a3a107c37722165484107426186ee1f5c24883f514be0cdc13043f58fae0ddc3c882710ec6195c5018dc71f9a055c24881f912120fd407092b487eb23ec88583f5160e4c9a248c7d70f8d0fd60ad8572865707ac9db4261891a39ea0fcc3770fae16a419581f900420f3424684f10da239ea0fcc32b0b5244343eb81f9159e1f1c3688a5f19020fd20fcc32b221a19ec3eb837702ae07e4248826100491246a9080cf04790cae3eb837702ae44340fc85a906561ccc3988f551a720092195c7d706ee055c88681f90f2216a4349828b000617aa0fcc5a90e4a1c8c3ac80250bee031468041578fae1f7c0ab87d706ee2c1c43c416f8d9a426a0abc32b0fae0ddc3c8876302de055c0fc828d0d2616bc3ed92b483f30cac3eb83770ec605bc0ab81f909221a3c36487398b524ad2364c7c9264e200a248c7d706ee1e440b7828e86571f5c1bb8791140605bc248862106c6496c012832b051d124650183770fae1e440b7849111a60a3a248ca0306ee1d8c34687d70f2209c40b7815703f223ec48484910e721b2464e47398fbe2482364c7df0f55124626d92b482df055c3eb81f912120ddc070816f0ec61e44554828509220ce43e485a90d91056e39c815b12951ce6487877f13de27cc8f789288d9323ec554828518ba15ce4e089c3138e1b242b94491a10624d419d80251cf61244246869283f31f143e183352105056e49b900103f1055eace890906ee1f5c50f8f9302b62aa40b78157128e27e439c89f682df496c1b194e90049055e3eb837702b62aa43c882711f963e4c4848a1f02de23ecace92f902ae24dc4c791ef1321055e0b788fb02ae154c5cb89a282af05bc47d87d71292252c0ab81f7286e426c3e488e5060a41420adc8f902b6287e1bb87630cfa23d23efc5a90f85056e0ad824f06ee1f5c3e1879121061f7c14747ab938e27148f789c28e7305ac4c6415786ee055c4a545af86560cb4012908306ee12449668c368b5b1f5c19982bf0f8a34042d790830b5a079450f45ef81121f5c1bb8f57160e07043d5808b21061f0c40185ef11761b9c39c433da64e0cf458687330ca90e6e3bb8c27050e00cc90b904a86ef28a41bb87d714560ce419d9083073528ae75a954689372e2c24d46e595221b92514c50d0fcd287e10e96092351285ea4288f681d740a45028023003e052c5db80eb14230df46fa4a059bca40a21bbca0514210836852890881c7038c1b9837705d60832508c90b12671f5c4994a058efe551a499d1d521061f1a0abc7d7154a1d8c33e89152b3a56043c8827102de23ec84191d512920cac19c893702ae24ca0b7c7d702de29ac8414a038a2a1a443b149fd8a1a3b824f1c67d162d272e301821d187e3d748079049034245dc9258025254a32ca192c6750fda0a0c1928cf92abe3e7423a89189377267448e897f0e2624e24dbc5a722f926b62d590709357115483549a7a0fe1e7224ac015092a1154789499b8a1209fc5c9497d80864caa4bdc509186125e6ad386631eed25d63ea816f08ce324a4b9d24918e925c65dd935b04ca181432a496f8fd6354a4b6ca79191125ae28491f71afd1d9633a87d517961c742b38ae50eca0cec233802492b709fc0db49598ada20724abcced09e9255610a938e929f24343648908926b420c3e447dd8fba1c7486640c9926a03240024935a89e0324049492f92aa455c4ac48efa20a099a46ece2108f6390a46dc2cf1f2d22ee3f18fca8ce719ec5f18dc682033bc40804489850a19ca19fc86b1f8e0ca42f342f7809a23041db8630844b19bc112821504fe31cc2449043001a005417b88bb067d208633e8b671042087c10a800f01b5163e2878e2d07a21fbc881800d051a163a468c9d51829233e2888f929183180c75345b38fc616ca45cc51115bd223e13f8215029a223a448c215175a1ddc302935e911f099c54c887f819e01b243ac5111eae128c81a89991e26113c31f486f8cd6313242ccea7212a) (ReplayFast.packedGroup 6 0xd43498bbb064e403c2d88a4f0a86243420c89a3123a25fc2a989388833243447a860f091a1b04ac089d3131e54946d4884508311236246898f172e2522246c8fd0aa623da193c7cd00ea00d428b8b070ecd030e10a80c3091a0c9c5a745d98bb238d43f445d9921a24442f7867d11ea176447f85f91c6601d42f7866f25f2243c48389051212151c7b384b51846238c08b88a71ec22404633916711ed185e2888f568bf3243c2fc86170e0e067230bc0750c9627da2fcc5f9121d169647a85a50c7e185c4dd8547139a1bb449f463f930a151c4c845a58b4a26244c8897f1ede24da2d2c1f70b4a185e4f589a50dda252a2d2c9bb0b4a2fda2fcc5ef0cde176433e89070bef23d497c891111fa242448288ff1ece120c665886e8bdf243c2f5d60b12151766487890d0cf6349a2d8c8911ff116b610e90a10b5916bea0789f28b5b129461f8e8326c64d0c1a8853f1e8200949708c2c8adf11b435e453b8fc629a21ffc98b13e2598449481f7165e1f8c8ef8687128a046c4f2811707fe300c53482bb28962c121ffc9f107fe49ac4f740a38a1a12b405184f50b565512277c66f0cf1122601f84ed014a17ec41184890ade13bc4708c0d2ba614ea2d4c66f1ba914ee487890d11fe23d46fe891289df142409088fb0a1a0b343cb850f0f3a1e6415d86bf09de51749d492f90a7645bc5ac85fb209a18ba277c509024212ac28682cd0c0613ba2b9c6c31bf91416482856f09da1424286850f09f623fc28283911226366c63e890f120223d45e889090cd622843538ae3121a1e642fe86bf261218ba282c90109722ae4450809689df143428482cd09de14144608d6b05ee34da2b7c50d120d14ee141853b004201a44aa453b842a0a0c1668b4f0a7648f4a3f80248a77085414181210956008c2d883d909f2331490a853b12e211bc29e92e722520bb48b7453b8506048478386170cde20cc96744ef8956142428682cd0a0a13bc39594a9212a2302282c4ab0a121434166834f11820f5c46b44ef8c0612ac327815d0c9a05342729587281614ea276c5090a1a3acc48344918c06337480c803b085e0f5c1a783c686031c5435b4101891204020fec28508b62eb450481470fe207f410d80db0bf62164180448d85de0214122440f9cda2f3a160c8fb02163adc47b404984920b04126400180920004a9e43f587661a1c2898411081a119424e4377954e0f44207825d0eb6194a1accdf50c6618bc07b875118290cae33784a321890bd651e8c5885831dcc5cf90188497329417a824a84c318043fd424b8af23294575812d04c2092c3b99019075a18d2130cca5025a15e457584cf0c6a51b43fd420f922e254c7c8895083bf1f0c3e2833518e90746486815711e905de2ff935a829f07dca2a890c827f128c286813f029e05dc2ec856d0ae22a248fd8ee31da213520bbc13f029e1f8c3f784a3001e143403a90351d8e010473681d106fa0ee400a801719c63494872936d1512304465b85851c72077c33e83f907de0514ac492f902ee3eb442d82b511f6083c67288ed11d6211457194d9129637dc4c8420f94023db44a641dfa06a07441be8ec7027e0ee400a90e526da30442518cb71c72053c3f180751ade3fbc76087ef041e077c4a6420f91ee1fbc08d8a89094632dc81a837d1d8e01043f1807504c20a3c43e863d053a083cb00429d89464f0a107c8fb041e3db2130c7ef0fc6561c1378305065e2a0c0f184ed11f61ae44b78f6c83a304fc7639035029e1f8c3f784a30a1a01d405184f5047a169c2d58015016600948c3906b03a228cc98341f98ef205ac49441df9402264c4f689ff02d624c20e8c1d10cfa4c1a0e8ce6d0082046c3498e73191e1c0c3958ec3056a4dc497c817311f5053e251850d03a2028c27a85ab03be053c8c3895883bf128c0e880a30b56169c012850d1bf6195c3c8813f13fa0a1434981f90a8615b48c085710ade08f426a8391077241ac0048e73191e04cc381872b03be4dc497c86f71376073c15d890f08364c2c667423da17a43941fb41f98a1a40d4763915b0bf24a5431f41d18a1a1e441388dfb027e128c0fc804103a227f414289ad0d26456c1ec83d70c8a467c012889b09de09bc182832f11f608f484b9034847b15bc2768909121e1b340b941f98946143476a41d19bf604fc25181f906fa3b4c59680150c7a0742107c90f0efa387a0fcc50d1bf604fc2518b931a8e18f41eb81d1a1ca35bc3bb41739eda23da09fc4a30a1a04fc6fd879110ea2c1c145856d0d26053c0adc63d220d053e251850d014613d42d58143a30e55141dc84d4827f14342518999001e04fc05184f50b4e16ac2ec925f004a3b1c8c3827f042a2cac0a18693029e51fc379832b0ca9050e0a1922103ba05cc093811d00320ea49ad413f8a1a01d409f8b2b1ad2143409f84a307c640640ad8e3f1d8d056e28683e32032128c2b683b91c7e135209fc50d0946003c3c3815b24be1354268918103a226b409f88910d2504fe10a93fb2972050c09f850483a31434251899900ea462401086f1260e128c883415b89463b4c1be856d089e40640ad85a70de21dda0cec0751225056e28684a313323d5c54491391ea1039e05380c881c302cc15a407581c2039c46987d706ee01d43c88aa510161f0c3e3910b06b22052073c37700ea038429b87d7154a))) (q (q (ReplayFast.packedGroup 6 0x8c0b38cfb00ba2464233890f058e17bc66890390c8e240205dc77304de374c32487891f3d017e2c2824f06921c0c326864f00f22d5c1e083cb19a2053405d889b004e2bcc90e8777201e33ec6d69463121a237c38587091126017c26e41678bde04c438181672c3a0c8448841678e0604c42f7805d058e244422e961d18a20d1c31087cd0a26034c3c785c1004611c414991b90316119c30381512042059c0e0840b12be3cd41de445d858e17bc71a81310e0617ec6ec83cf122610a6628856b0c411066289926d0766403c07b8b68858f017443c88ff120e028438181310bde5874190800f063e00fc02e890f0906106448688f51206241448881d50d860b1c4524419814223f2190cc510c421f3419c80d30f1e009412c84710ca50c7e77b89e3028e0a145c6877304ce070c7d642518bf63c8a050c05d0142240c3c18e22833b18cc07b8df4828b11c462840a1826238d4ac9405d8bde01740a2813101420a341448271121e38d4381891306c60b9448888fb11ea24240c9cd3b11ed058671a819c828b01742f781310e0605840a287ef0a1a1e520b0cadd161e3d14190414582622b7402e8fb3014238d4ac6932c814304c402e8e35014237ec3ec891281431c0c09885ef00ba17ec3278e352b260a244ea405d8bde38d40988703083224442f781310e06057402e80a1028a4294751850d0fe20bd447d8add007e29d42fd864f1a8603dc0858e67001e243ca2e890d11fa1b0c0c98bab2032019c0b0419395760f542dc416191ca20144708c0d0bf616e416191a30852241c47a848310dd0516098805d15ba1e3c3c9850d2c3a00fc3e68a7525f20514098805d15ba1e3c3c9850d0a1e587401f87cd25f2243c27d8e3714ea240412e87f511fe3eec48440a18ee21934270879280bb17bc48781310e061174b0e803f00ea017453a80a10ee228343278ea1028203dc6a192f90bee097431d40a180ba17bc0988703014205842fd89d50c9d0586b0e807508ba00fc02e8a750bde1c0c97c81610326094412e831f1c6d097644488df0ac109466ac8e9a83271174b0e803f00ea017405092f902c224342f7890f02621c0c006828f151e39442d283d10a1e3e7c74d416194ea051640088e10ac10286b0e807508ba00fc02e8a75121e17bc09887030516051497c873b014220042fb88e10f3227820a2c15d03250286145805d2c3a01d401f845d121e17bc39d85f71c6d017622e961d04e217bc098870302ba37ec02e87730bf6181c050865307a204e4020802f26da4d7c54487bf179e23ec48892f902e504e62518509103a26ac26a40a18c0e17ec251850900ea192427883f718ea207426a814508aa00347d383b880bb04c4b0e85ef0e060574326864f00ba2a242de8c7521de561c0a29019051d0176b0e84a30bde04c4381815d278623ec32781391d4201d4487890d0e121c2c138805d04ba05849b68141120e23f447f88f911ea310c0fb866b014209420b0c5092c3a128c2f781310e0605749e188fb1d42193c22e8075007e2434487881d09aa150c22a8581077257dc3188161122223f447c88f50d86172a22ec5ef1c6a04c4381841992260d8e1a387cd18a218841b18b1319290e663f88aa4868f1f343c6433d85125632178d3af125904c671a8130858f30344374131826217ba11bc5451f5104c633d88ff0bb21c0c4898c51058e31d481288fd0bb21c0c489862118a20b1c63a90250f9a077c098836305e20d1c19e87731b1e283433780350cfa19ec03a8905046e0104613878b0416243c484890d0d8223d448384b5120108de2ec87031226188462882c718ea40943e681df02620d8c1788347067a18143b9866f1b1e19f433d8657046e2b349af890f120201d45388909121a1b0437542378bb21c0c489862118a20b1c63a90250f9a077c098836305e20d1c19e87731b1e2834337867d044e31bc47d867b060a01d432b878b046e082c8d88a711fa60aec1cc890f261607dc3a186eb123d0e661a5886310c221944578827181a38dc14b890d121e1a645d2434787ae13a431e9286846f1e2c120823f046e461c72287770c7a13d2178c5d90e06244c62882c718ea40943e681df0cfa19bc09882f1064f1424b4942f18f9a01d401a8766858f19ec0988551121e176448987030c421f341b18c51026219f433780750b82240c1788907121a242447a80750e061f341b18c510b8200d416382e511ee1bb447e42c7942e1c2c241850108ba1c0c62885850f9a23ec0e0834911ee045c5b188ab116622d44258817114e08ac15d82c70f62150c2e789051cee01dc29142f180461f3403a808918de306c0e08d950f621ebc1cc8289038e0bc2098c9130bb204c433e870318a21f34a748c750bd64aea098c5d90e0618841998c510f9a53a463a8329060a161403a8131064e10642f788fb0c7219bc70289e913b226fc4ce8943149e20ec2a1834710cd106662887cd06c653a4012847118ea01d413f8b070a2e106434985b11776403a20cc61b0e6a3092193c67b0d0e27944f3870513d104c62ec87030c420ccc47d8c510f9a53a463a8329060a0d8c30783270cf6106413f8b0718de144c02990e3026242b40368a988833400408d841913ee24ac41c898c8833243c38289290aa6262a193c60f18a21f341b194e9004a11c4310833311f631d419483050b0a) (ReplayFast.packedGroup 6 0x27657182c90f2e0882043c3a70e7e2b8c6098827061a2ccc04e8a1b088a1afc0d888430f2e0fa4549880f021622fc36a8695129e384c20c84b7014a1de4043441995c6286c1d3873f104e0c340d88c13088a2ccc04e884307d2203c45f86d50d2a253c35f8a930216384c164822d0082150c3da8779257e20744d843e9869208a408d83a707d209cc47c8901121239c470443e984e62b8c7c683e911f2242448387eb2ca50e9e5718c13104e0c34599809d1436111499781b10692210c1648229074e00ac4078809105e20f440f890f143a106411582710ef6046c48184ed1a5a242220cc0f50232304c04e830d121e35946f08ee510be006c38888e700fa14745ca43a7845a08c413c80f5121e203c50e83a684133f24347828d0412144c66b43f38c0620821f6c3a507cf42f426a43cf948e0f9c707853e86a711f42c485cc84f7085413d835314990f2e73c85c10a710ede317946f0df907ee26984d503f60ee21d3c82f02310e7e1cb91cf1c050e5ea5f87ac8677291c05b80b31d8a10bc9d041cb8012182c1b041ad83923c220b4c5fd2bde0edc2528ea7035a129401f877701f635bc75e84d50fe2010c3c6406380c605a43f881cb1c5a4c1a0e5c06319720cec2e5416982d2074439d80630cf6072a0b4c5c900c607441f28913014a5914aa5839f121e05a43bc92f7125227940fb86670d9a48a41cb4169aa961c1c2d7870f0e1a4a7c49489cf13ca199c36683971dba23846068c4d08761214440906d10f605a21cfc90f03a2552c48980632c8a02942e483e525ee554c94f8929139e2794333859d0b361b341cb88e1181a2f24626871110262204242839f1ef506f686381bd2165018e68e8062872f1de4366929f0f3105a61cb841c80c70cec983828917a605a40e880630e5232e40d3d23d1e0d018e30182890f262f4c32683ed07e6018c65c41699226074406f8289196a137456b800d02d20e9c2c2877d034e223c7839373148a48f41aa92e715320f3c12290ad0b6e35ac29e43a7922632d471a83a711d6244457192f9254e1e621d3c9130f7232e41828f0682d3244c0e88cb51b5a4be453a89111b7e1e6446f88890976010465c888f02d107460e8800d074e124c6db43b18fde3f2a1d3c0311226334c65a41d18bfa244c0e885530149074601881d10bfa1a1c1449043079600dc318862f025a0ec41d3884f1516106400c43cb8d0e0a2482184dd1d46173c77383cb07da117443b45cf8d0e13741448bd7025a565c75185cf10ee018c1f994330e5237622e7c6870512410c1d883a715160064869916e83a317f43438913044e07442dc937483a300c4343858f197100c634380311b6e34bc14781d10bfa16e405282268b7304f41e88bb91419089e3438037044d07462c98db7006200344898493014a16e4488890f2c8a074448545b9929624dc48a8949127624fc8ac8947128a455c6658e8a844f17f431885b90c5d00c601886870b26172c00682271ad2124e34385fb1dd5089e2c986870397172c65c40318d0e164c2e5800d1ad200c487e8cb880631a1c2c985cb0bfa089c48981cb0622124c09286310d7e00c43be896312ca254448b8d41246a24ba249c6870b26172c6b48ee707a232e20e5c687001a145424985930b9617f482281cb20d232e2249c493076210422e5d47320262caa2dcc8a907620e9c1b045b58bfa391c36f88a90c5e411c35d45a58d0e2b522c9c00d0ac2244c3bc877b120643f448545618d0e3f022a9c82326e913a6506877689c317f472386df29fe18bc7f683b1074e008c7f18360892f125c7b344dd842a57e480c44b581a22e3a24bc73711bd12361d6874488df180c9e1445d8dc23cf45458419a1a64ee21ffcea30cda30d414743bd8a1230d44bd8b928287128c28491fb09ea03440a14345987e08746af900f03420d848018344873709fc10a888f07350de6065800486e3085c34b81a114722cea1b0c6b70d7611bc21843459a4a0b1a19dc67b260d0ce60c58fbf0cf601d46b485150ef20ffa0f3c2b1188e0d140f3864e858f492c158418b892e1fac3468515001a3cbc208837d092a062c1de88cf1bf63a4a0c5c5151015059e3f78d3282c30a2c69640dd954223543f88289051a027e00683f481331f9414482ef06e20de4062836101d1017e0b0805d80ba240c71a8913026217bc163805f1d6a02566248285012a330a02fc167058e017c04f8099120d027e3cb85ef121e38d409887030d7e4dac36192f9131a376443b87d907da1e3204cc1311c6a243c2f7805d058e059c02f818b067202644fd8e11131902663cb87030e161c2419d83c51326026463889b92406237c4718c451112224c4538391097610642c9801d1052018c23c85d5013e0372031c283207230841e5923d113651fc133826900c6009220cc2830b9a11e481c8c2107820f2c91e84dd113637321e2ce1111f90cee3cb8b850a2602ec141827f0ce6262449b803f16c6241440088e119e10ce602f8e3502621e0c4b389510fb258520c5c931123638443c1891680bf23d402f8eb4817710648aa405f9c6a1fa471a891302ce243c1a48797058e17bc0988703001a017c1998339067600948e983cf23722a3c97c8259170a1e3c2da85b70f7e23841e2847680bf17bc1638703026200340b3805d121e1f143e5805f0176246473784fb0a26)) (q (ReplayFast.packedGroup 6 0x140447f46eb999230421a1c5110fd62c1a133ce410685087e10f82668dcb403c28486c91c121b8c2ff83ad184a2e4a371c89b26b6413a36ad35f18ae457a232c3b3081a1044232908b1e76393a369cbfd18211b4622a8ed30285119e3ea8a6d0932119c91c46cf8e061c3431089128687499c1a145619eb6171204fc0650116158404f46c98d920eb44cd46c98946266c9728636841f083c4b146a7a01e135a2ddc5bb22f91a662518c248d2b005c367468b8bfa19fe02687a08cf326744c488e918323e42339c0b3217919b67f38099164e071c652465d8e4e362232ac3332a9a2c52325d35f09a519262d8888f201d191e24188fe8c7f008c00f8bb68c7737ec03285eb15b918ce47f85f9921e17de2418db1174d17be06d91f9001d17ae3f2828e8bb3166c75345d78bf62f0c2eb8a228bab4f3c85345cf875a403c9e145cb91f60c340aa45b7875a3a9a2bdc57b123516be26c84d5194a51b4807459d8b3a199c695459d925a19744f8459ba01e128c0a683008af725fc335898e8a8323fc335890e885f19ac47a43cf922a24e4335894886b317ec1ac438d825640f41458abd099a012203ccb4d14f201e40124281a6860f3a069c023050248f459b408d81a60024217808d003e0e3401f855914e50e3600f808d085e156401f80d3094a15041c694a68ab31294a548d5123f510be06984a525fe10bc3048e79236e06649e381cd1eb50cee4a7879881a70234069930d007e28f42ac8f2681a715ec51e84a501a603446f7833b1cf115ee51e808d004212946c080d30572525c201433b811a0acc793842719de0cec00c456b894a0eb43a2928e8ab30cc41a08cb88aab3e6c35b40dd81ba07422a9cdeb0d121b9229fc577194a2b1437a87ae8a3b27a404589ea8a171de449444dda092112c0e5426784d621fc13343b989a212541dc4493819a42fa242c78f0f22143c349447d8d7a11b47fb446b807e3c5a22ec2b5088b032427a443b87a219fc6768a18885319ec339858e88330b6410b8aef26c231d20f8c1f1051604ac0da806727050fbe33b8b6b03ba2b921f4c27f0eea1dc41cd8a45209d0f2e4d4854513790d8e7b38908863729d40cd890685f718cc1be8a8482833d9c4ce40c58cfa1c9c810860313c6193c1f78141018a21e20a2c64d028a10a2062c6030e4e193403a803f06c605747508a0d18ea38e49448a591e7e03141a0815f272e15ec53a8d6f086e0bec05c890111121dba18bc21d12ed0c063b88f8885af092c26b83b5075a3ce494642d58d1604ac12287732b2109861308632859708748e44293842a0bbc96b42318fda374205dc3a509a101863388dc901761d4403042218f9a0742106c5fb0cde18c2104cd0f0191076630183d70caa13c437184f482bf1ddc506838707b611ac461815e83af28448c241b58d121ffa0d8c3850ea20df45f641a38a162042000c0011226068c571879700ea0c020d1c03f0002244a04ec0010fd20274482418d852615aa04ec001122601d404e81118a8e241a04ecae317d5021e1d684c31d4d009e3e28cf90e5a246200dc28d1a59000604e800108323bb43f7851100362a946bc401b8036000420c87ef013a3bb4288884304521e44146877d1a9d006e00084190fde02742888eca802314444054001920e083439f808715c6437435f80010c1e00440858e1304410046106800105920274043884304561a041388add0452004408d958913062b0c9a740118f6a394c65c400195c60b243ce854321ba111435f82d7155e083439f809d010e209c421894f0d2a00044c489cd0fda00440da81b104620c5c020895d1ed2010c429400195c643744a7869505921e7422282d7155e083404e80870da6006c4c2880f0ffa20f440c80010216045c1048922800312dc413884305920004118401b95c643744a782c90f3a150c35f820d013a210c14884a51a42006c118804109ae207426980430a260ee476081d927ae005400b83cb20ba39e423a8559034634c200dcae321ba1afc164879d0a86348404e84a50da61a5422282d7155e021c413810b022e044440787fd107a20940eb877d05963a0c013807d00360c6c0c6932e859725441048916841b2b8c1069409121d0836106959b041a4b2c6bc890f05922b8c557879d0a86437435f809d19fa1de44e789ef094a3484754420d920e2424487809d0592210c2fd8ae321ba1afc3378631021608c43ce8555088a12dc4138cfd05aa0b2c3fe88351032000204ecae3041a02747c68906813b083420c809d014a1ed457182c90f2e0a4486e86bf07d2183ca049673136a180c38a87ed0cea237435b43e995c60b243ce90dd0d7e029442189af0cde17ec318810b045609c475184ed1b7d083620c87ef013a02944218ae307d20834a04843b0f2a14349ba443b8cea243a106c419013a029442183e90fde08321f4c271051a0a0c54983a70216242433785fb16d20ec41f44419810e23f21f4ca850012428a1d3cd3511e90c0653a8bea84431ed43bc890f1ad22794729898a810f209c5718a1b061a1afc997817f074e021c307894f06020884b428ae314361afc413830d265e05fc1d380870c1e253c110834907d2183c421822905221de476d43e9874e0fa4347896a87d30e9c5718a1b0d7e209c186932f02fe021c307894f044232d2180c4b7013a0294110c6030601) (ReplayFast.packedGroup 6 0x153c25b87970e5e1cdc46f88e31112229c9838429012e048448788ff17a21edc47b8d99096e1e5c21489070a9e066c05f829111f91ce63668bda8e6f4c1c3978d99120e1e5c25b854f0852000c39b850507320cec3018c3f1a7a23ea1ccc79705220e6239bc4b7024223ec9b7804d1a791cbe6cc82851e8a000c0809306809b02942fd8121009901ee015809b00f51c9646f867f9112066a0a0c54f11da23ac478888915c6229c11b8bd10281188e07f8ff686c70d8c4874227807e089a214c50f08510136026867f270a16a21a5c2e50fb20a0c15f82cb15ea11d488a42918cde17ec1418e111d461414244812109560bda0aad04b0026424a023c545008e0f0c1838291017e23dc12784b715b219bc27790fb1a4502fe47a88ff06921cfc2998155122221941d58c0d00be3e42023c30706921cfc1488545049e12dc538800f03e623fc0ed84832b1223dc15e888d008e0f0c1ca8911086e3ab404e89a7111202fc2c488610aae0d2a2f6c45b0bd9176e349833f149d14ee05680ee8673244419c853b11ed0d2e7f9834a8a63291c30185308a7701d43f1872b160e14346db446380ea36d219cc911067201d4489937500ea244c311866f26350ce639283391222118c47d853b00ea36da29dc7e30a1a1e4431180750a76131c142867d1ad114ee3f1850d0f2201d4489884310c21df474c8d9d11e9118e0478910867301d44898d7f00ea24443f184630a76022439283391226172439785db00ea1f8c045853b00be16cc23180890692244c4da8da7050a1e442868dbc8e5f022c02f89a313422674887891d050a1e443bd8b708bb724442318725121201d43f1853b1226022c1ce890d121e3c7447a82850ef6551c3c842df8bb60b7c104472b91f21ca603a8d568e4b158c47e46d382ce19bc45c80ea8cc7265c59089a88c6f01d465c456380ea244c3bd877d120627f447c4339922214542b1933f165e1a443f180750672244a2c1c0752aa5158e03a88bb1ad110a621487f11c5911863818b4700bd0a1e10a8285274a2ea4059828728fa412c43443f3814a0fcc016421b9f4e2fe45ea867b0b05081625185b080d7128c60284f501a201aa06dc28d0cfa086c06d40e9820637cc0a940d38a1212941af84610f823a0c102863700861b4c1d48ed31e625a3407480d31c75081628490351726158c10a82048363058c7fb41a38bf62d9c58b909108b606c444d40dd967222e201ec1a30149006e343803d156a006c06e443188621ae2265c1e1182d12be39d8bd3207643f2226c3d10faa01d48fd92731f4e1eec265800c804f11340139564889b0ca43ec807521810c5601f82152aaa0c545d48249095e02cc19990e715e6054c0648cee862b55543b883150cc642cc3de86bd0d6e1134445466381ee054a257c771042a00fc5d4824901661a0ca8182ff20821cb40df90e90d75119e19986f8804701d438e85670046119a035c06b2a8a12ba2dec7d50cea1c74584872314da198c2de84e512d91c8e3ea8ae48e1f1b4413e44578946142403a803f0d7e4be422b872d0e5e009463a86d323f640d45c99067211a1a546b0949322f1115e97c86bf00ea00fc22b870f09461424391471180ea0174381803f0a12128c22b86951dea1c44391c45508962e4c26a86b51ac218249af471180ea0174381803f0e1f080c83586ee8c831ccc6fd8c750c8247ea083c107122a48bc49b4107813a231c29a81068e1b008c3e54709803e0cdc41846fda1e217ec337903686e740649c88acb201a0dca33bc5fd0cde1c9c9448e271bb2305468591690d6a230c35e91e722e206bc0a84627815203222e3c5fd00ae18c2073c0e722dd164615d82c322de23ec073c333162a039c57945878cfa1f5414291eb012a3c420b4c04d02d115962c885870b8e244a250c907094247b448944a1920600fc25045358a6a2e9c48e44938906267a1eed16907ba11cc35a41c38aee32942b28a3f238e2ed20bdc77109a505e60bc81c302f50fbe33b871d07de48e2196c7af196222720bad5650fb20cf414491670832144c3498fc7065a05d4313441985121f6403a8ad315de106424982e484130a0c57a831d04124912375c6cd03ee3e82370c21d0112180c4e585f50dce05340d090b48a07140c7a645ef8a0a4e9a2f6cbad01b5115e81a881d18221bbc69f941e84fb40d4375881c84a3116c5d685ee8407128c28490351a8e1602027c2891a5e1fb43f286890256003c13e817d2b7e080c55e8251009e115a206d46f0c5e10442068b8b0df910363178411081a1b8474b45cf83e6003c0ed411f8bfa1a2406281150c6218bc08f85ce87ab47f423240318fd600c434385130766119420885ed206900de2fe80370689076e0958689051605e40be81db07aa3fac5d48bae8e0f0e54045809f00611c1619995b3240e034406691168de71c1462040279efa56ac03a8329004d063633785fb031a19bc708833d154a17ec6999023191a1bcc502815121b206742618bc48e0b06347e344e780ea022c1948bfb155218848608c7509ce07a47a446f58cd61b0471246f38bf619bc814865118ea2e022a9cb830aa51bc61e38a3c8b83085c70c40238046007c2e0417588da11c40ba441598023582149c5fb16a218c20c1c187030610520b6c28d13ad030e3ea90ae8133022c13f82930fca02640b680c28a03))))) (q (q (q (ReplayFast.packedGroup 6 0x293432780ff1419061e00e802b001a043c2de81850f260a3c01d803f120a241c02f818106561dda0c0c7970a9e06020bbc01d0056003408785bd030a05dc3c641858f2e007401f8905120e153c30185fb00be06064a78b5f067609744708237181a14d20bbc02b0f260a3c00e800d021e16f448384b70c9a1944428803b0e061c9c39887bb213203fc87d84f7254a253c5af80c311f61534487410f8cf638b428783d10faa440a073c5fb11a102fe01f86031c4e1934327927721b22f1460080ff07b23ff204dc54f1f2e1e64a80810d05761afc10b855480f714d4366899d1f22249a022c67d0cde017c19d8ccb0cae19bc4a785348057011400e802b12e60074022802b00b301ec02c87ca80f71cc43999253190200946598a0b141a3ee45ef84f880cf174c63a806719021cc402c406784fe085404b8af32166019c78240599902137c1ec8a0d12e213e2015c045003a00fc48289070a9e12dc04d802b1f2e1e6415d86bf00b201ec2e98ba901ce3f8ca2e87271c5d01ee483854f003a011425b809b0056016401f89050f321afc7cb82bb121e02fca318f67050a3c3c98b88a9041901663cc86bf0ec900ae47188a7096e0074022809b007e24144838797120600ac337805907ca075428b8c9b121d016625b801d008a026c015860f120e153c47188a71b5a128401f890511b2205c29085cd08be237c44484b906f610f4243805900f5026e14185370a2e19ecac6402b920e153c25b8dad0942238c45385cd08f2011400e802b121e1f5433a8c9b0fe60fbc28b402b920e153c47188a7096e36b425085cd003a00fc48288df111212ec46c88170a46026c29084b906f610f401588af008a120c48488ff0d9a19ec04a852d11ea043c30940bf9f2e518c15d821d0666545c58a40bd87d25552013c2830fb2563482b868d004d01ee2a78f9717ce237c46c88e31112205c45384bb097214842918353087e2f44015837b017a0e84438886d103e21ec409807b083a1c2c0c28bf2808b01143f3407d857600fc48285911752042c0c040598576241c2a783eb120613f425d804122de23da022c01d120e02fc29b80590fe61f5464d804f0d1a15fc583804511f5016600e80bf0a6e016401f8905120e153c25b879700fa59840bb827f16562c1c8718657021606042c885e32aaa0c543a68a0c8303263c4c48497131505de00e803f120a241c0bb898f1312262c49b891b022e125a0bbc01d007e2414483854f021a237c48788f702af242457e88f4821b33c43ce8c131bb64c5a03ec05900f902fe02c801d0a1e02fc3ea807c8187263c4c48fbb12fd01f67a5807c808b046c02240bf80b20074619894f0a1e01f6483854f096e1e5c12e819a80f3097418d4059803a016403c8687078901e602c801d00f23df447e407980b201e400e8907017e05b403e898a817f01e402f801d007e2414483965f017e27c44cf843513dd02fe03c83ba80fb59744c74059803a12dc02c827103da01f40f892ed017d01f648384b700b209c4697966f069201e42a787970236242c0868689086e23fc44482470972015c2fe909e80b301e400e84b70186016427d8a711c1223dc487890b11ea089c03e40c3803a12dc0f8827f25da07b405fd52b0dc50166483834900f200742a784b70f2e02fc10e833300b2030c006810d0d0e143c11381570ee210341c884b91112237c609939e82af0074199821d007e2414483854f2cee30fc1e985ff0b0a31d49ad93a104de01cc0f0852313ea3c3a086c21d00f2242c0018b3d0775030e199821d050a3d140f981ed04d205dc61f40bf920e0d2403c854f11f6518c48588e1181a243c05f82850d123d1447f88f7192e3adc486810b0b8d02fe1a48907003a23ec48588f5008a089c47b807d82ae243203cc01d120e1fcc3ea825501861a047298c5f0f1e13ec138804f11f6011647a88ff0a9e518c46f88890972155c1c988f71d6e0114975810c809f1f5438282be803b244c3bc890b017e01f4483854f1226366400e804f096e19d46db811b0a0e06042fd80790b0a162c44a8905150a048416041819b3236dc03e89070a9e244c00e804f096e000c3929463067605063018c3e80f336646db801d0cea02fc03e89070a9e244c02784b70bf601e45a685b9003e01a4b37909d02820e4425c88851112205c46f87990f3a518c35f82bb02420cc4709890511523d0c29141418bf619d41ac8df5093232cc3818fae817f244c6cc877b2636240c04bc45b020101f648987791b3200744ad890a809f1de425b93672c320a0c7298ae709f6195c346867513ca24a44cf839d009e2afcaa78944809f19a4281401d9b6e36644838913096e153c04b827f003a0294482858b00fa3d147929653009e173a03ec0a504fe08543cb80630a0a2cac34992ed0c3613a200ecd99012e09fc10a890712261e5c25b854f1de210a4538801d00fa24142828399160e050425e87f10b9a3c1c18283550f7245bc487874100822c6203ecd99096e1e5c2148a711de2241c2a7849100be01f45af894f0c6500766cc84b70f2e10a453880971de2241c489854f0b162414248807d0676237c444801c80fb12241cc401d896e3bc4248812111f6165c2ca858b0a9e12ec020916f05764e3446c88070f6e0a5c14c809b005601f4412881f003a061c0c089a10aae202204bc9071226) (q (ReplayFast.packedGroup 6 0x55404280e50bbe0dcc9dc947d1871038e1758a8b05da3a1421394670eee14c45e0801f25ba038a098c4b7000200743f780a515d2565c1a786570512013401e807512261e5c4a786f7026222bc843810b02aa2a2c0c281a7083e122c9e84155849a09140aa9018830b1df4a0b89611582254a098c4b700020074acb8657007a3d6427f804d00ea244c46f9321057632e414482150ef6198a073c04d000200f43cb84b7003a01d448980e7026214340c28905014a0484580859f095640f447d84f11c562d7c24883d71c6a40640c3818f11be4c843be82bb1a824d6c8b7920928f9063e4a7804d000200f400e8075122612dc45790870216331413f877d0699061e4a78b5f131215344f4418581ce0606484803d11fe0134487839d0a96106a098c0e7009a000401e818504fe05b44e289bf132e04c43668665073a24148ab854b11be22bc44486192aba12fa098c18501ce000425b80a507e60e6a073c001007a039c057866f096e01342e790fb026200ec2744131803a01d465c80e7800209fc3cb804d003a01d4061866f22120602026c001003a1c7c3f5804d0a1a2c1c057c0eb0039013600e807500021c7c95f40018002242447b804d120a152c05780e7003a1fac82c803d0262237c44488f511fe2f1c2af8dce826324142a58beb18263e5c47d82bb041223f2026c0af01ce00743f59059000200f425b80a502423e4c33a8dd111f6143402682710262253ca6c88df115e21140a78943122a24e41ce86690c21053e1d38908815f039c000803d003a01d448984b7029e2d7c06180af024223ec9ba890f0a1a000c4fe859f25560f5c460894f1c6a153447e40af807a23fc482854b029e000448488f711ea02bc487414f807a003c0738001003a01d448985ed263504c630187151c42382c23d8e43228229da091c7eb0e41000600e807500023662075c0751ad1000600e80751b6e03ac0008905007a007400189fd11ee23f4340890f11b6239440288e1181a1a2434086570246087459e8131029e23d2091c01d00ea244c47d8e9911e903ae00089050a9600f400e807512261e5c02681810a1a000c68a91091c1209c40758915126e25241e781f7024617f461f88fb28c650dc18692328247252400e8075122638d44a3939f19965152075c01d1a2a01343cb8075221209c4286854b007a12dc489877911fa242c16785fb07c61f8435640798bf619bc07540638bf619bc570804d0da5000603184b7014a19bc00e80750f2e000465c8ae11a2a0a3c8844001803a01d4489877b096e0294337804d00023454481404d8fde214a000c4b7014a19bc3cb803d009a20cc090801d00ea244c031890f085a23ec2fd94370002218403c850d1602167c95583e3221238ac17d935b0936048c742853d277a0c6203cc77b05e624f474c892080c712dc052866f007a013400e8797080e018c419807901ce0fe42f485dd0a71039e395801c80f301d4b2983571549018e03a87eb1a2a0ff2000c4b70f2e2b8c0008768807b007403a8913096e00f428a880b1f7a074201ec01d01ce01e447d801d0a2a1e5c25b80751226018c0c0803d120a063c3f78da51c5a061c1648f97121e237c3bc850b115e27943338738831f007425b8181007a24143cb80750a2a018c03c88fb122650dc7cb88df11ca2114402818f03821df43bc94030cf6141c6ba8ffe8383007403a93070a2a01d448983f91afd063e00e84b70f2e01d428a806311ed061e03a8fcb1931061631b801c80f301e40c0c90302db118c00e416b8ef6055e49e813d937e24840b5898280c72bec031410f91be055c48740e78fd63f3203cc797096e007403a80e7260e1a446d280790a2a38b41e8895708760fe41f18ced1dfa17842d385ab147a1ddc688802520f23494a4c40e78f2e12dc00e8079018619ec1d88507051e2f4a061c01d013701d498340798a2a01d457d919900c5011e1bc82b680571f540e0851b0a3d00760158c69121600740158878803b026c48384b7003a02fc0628047129e00fc3cb854f00f102fe33e8e2d0a1e0f4467684f10f763562023c09b0cfa17ec02383d119da04f2023c09b003a05b42fd80c50cfa241c2a784b70f2e59bc2de81f31066283402382f507ae0e3c1c884b91112237c487907b1219011e015801d007e241448388fb11fa243c02388f88137026c33780be81370074015809b01ce3df4006810f0185039e3ec89788187253c483801d007e241402f890f16be272447f40bf803a026c3ec8f7d096e241c015800d021e59bc19e890d0bf613bc54290a51756039c07b88ff11ea1c0c38e8651121e0f0483d84830cd62d2a04dc01d00560034087803f120a241c2de809b00be060433781d48137061c00e802b001a043c2de8185007e24144838727017e1e1c33784b72cde153c061809b11be05de444818e817f0074393802b001a043c2de8185096e05dc0ae864d261e02fc94441d582ee0074015800d021e16f40c2803f03da0754393867709ca19320f6c01d0b7a243a0eac01d0056003408785bd00be00fc482890711fe2434361842f1391066e4bf857b086a26320c3c01d0056003408785bd007e2414483854f10d63bcc02f88fb28ba243c0c088e1181a083c48680470d8625fc2bd89c882ef05dc1eb83d9003a00ac006810f0b7a061401f8793051e00ec0c387271fee) (ReplayFast.packedGroup 6 0xce4044808b028e04840f281ed187e3a0430483d326b616841e6820d003e0cc467f9116841b1e5c19c80250b8a1f3488941ed811607b450681a1041a492c26e818505921cf20f2c6e7148204dc16f8771141a12b40d080e719d6492c7878265079a13dc0f2847c85bf2904512821d187e3a0402dc6090d52002c15b40038112022c0a3821d00060ba4526805b0d260b7a174c2e905d7097498342e981161e5c19c805d052202240a3812105f5016e0448003187e051c3cb83390242087452682d71d021824175878926b61ebc6f482e914ca016c9d082a1054e09bc7d286b885bf02240018c3f0f2e0ce40458121043a0bb416f87a520660cb444e86a91e550b7e0448003043a0b7c1cb8a4d0f120b5a16fc1470f2e0ce414880890116048402e82df05f707d448982972c950bb661f808b028e048410e878f0f4e0bb437d82eb1962032415b949924b10bb63e689130f2e0ce414880890116051c090821d149a0a5c02e964a85d73a0430486e2828f01843cb83390252051c16fc2c9260d0b5e0448003187e3a04304935b28b21682164c7cd072e09720a3c28502420c5c04b814721ce244c3bd89a9052f12dc14b82c7858236da14cc9df130e27644a0829913b90b0633d80970a0d0a5e25b8001122203b40458339052e243a14cd26b12490a5e52b890881db0874044808b0bf619bc3bb8b670b26000c86480ec85231f9416f4047808e0ac2136d0bd09ad098695f825d81161f342ba4257862e1b82123c9130ef6017c4898cb504a2560a120c6570f1e1e34142851316bd08de87290bd0c1a17d2119cca5017508a610a826b218e413a111c4d705ae0ed431693da841f1b5c2fe86b725361ad441b8684841b182c8684209873e1e9444181991949081e8128c7483f31f4c8128b11190d07ce3e9853f0fa62aaa0f8c3d9040d07b650681a12005070e2bc81c283d333ac67780cd015200120f2c47524ce1712082c7270c16293492881051fea1b2a0eac0cd0e11030e19487d304da03440614181a08a0ed431a812504861a9a05dd00f017606020e8d00f017605b20e2c21d058e070631382b88377403c00a83b509ae42f47368d6f0565069e18e8ad119d20324510418f85620ae417480c8830b08740f281e906a20ac4313826e81cf088ca57406192020004488401b8ce217ec00d85131c9d006e030801b0376003428983b31ada19c42fd85af09b24604206401b8eea19c42fd8b1f03760ecc6b68b69030a21548aa84c501ce006c0c78041195622a4251900f001a4394736841101660adc24e85b304e21afcafb87271226244447d8f6d0dd1039e1d987532d49006e0dd8671030a039c26281bb0ce20ecc2fd801b001a103200dc4c50ce206140dd8075003612c20c7c6710bf623bc1d98d6d0ce22da40a3814d10aa061e8078c28830b0ecc807812516d1060680784d109a60ebc9f6416da01e192a0b3c08d1a4228f49a182b91e824f9a098c6030de504562a18547120a129460540eb95ba128c2848b9309aa090413040e7970a17ac6e440e58cea38842658e0b0c0630d479b8509003a29da071c2151499030e7678b5a8023004419c40af881e134c26a84550b0202ac52a4085876a0eb41d984a3007e04542fe877707ba1572018c5111c1201d446a8aa123fa00c2026c01111f900f60d08ceb1a4a072a008c075122635e4008858313ca00b42888075122600f4b3081f9031627c201ec5830022279403a8913005a1444114803d0ef6270409f8d150fd6416432b87911db624a44cd8847022e0e444008614807b00b400880750a2200f4b0f813f257d00f60168011007a01342c189e500ea244c1148797125207e4513871313e21afc04287710689021610e8d5f009a1fac2888c3f077215b42b8918120d61b6c0cc84d51cda0ae415b8331038a4704221404d8ab64cac4e884a50b5a51ea01ec07512261de403a89130022253c50d88df13ca00f40fc892913e23c840c58a26807b00440168511045200f43f59059024500f603a89130ef61df49578d7723f204fa008c075122600b40088511006f38246bf401180ea244c3bc80eb005a004403a89130a2208a43cb89f1125207dc04088fb009a00f42a18037182638d44f788e10d8630347d187490cae597c7578479076647f4208404d80ea244c016801113e224a404088fb01d608a43cb804d0b5a00da040c09d093d0136494827913e20b3c71a89ef0d8635947d188df0cae597c4228232807b14442ad932b094a15ac12b9677268500b60008900803b58cc5034001803a01d405780010a1a36ec00e803d010a030c0718905096e048447d8603015e0d7c01680751226013471a894f02620202000c01d007a021406180e3120a12dc09088fb0c0602bc1af802d00ea244c0268e35129e00047ab8187010302044578611073a268c2a6897e8103237c04040e3815e0602016c01d00ea244c02680850186180c0578001007a12dc32b8b5f156e00b427d850d120a038c6dd40af896e007401e8001009a039c0b680850bf617fc30080af04fe0392073c1670b9d03963718902815f02142fd80ae810b000400e80e71eb20a243f78085214a01d495f40859212007400080e7007a3d6427f804d00ea244c042890501c7152c50a91570d9a1dec4e2408581ce0134000801d096e04c43f780a515d204847ab828901c6))) (q (q (ReplayFast.packedGroup 6 0xccc1a5821d01420344057846719d633bc0d08a2f01524a94579803dac4600f2057c003013e087406880a106660d2c03a900f0bea293459e9555081e02bc40e84d70a2604ec83581531a4a1952068c09f066601d4001821d01a217d409b814726b60e0c81a41479f8a0ae47938831194e1c3209bc09f000608742fa900f01420ccc1a5807515e609a420780af103a135c3c48383057e1f1420190be81a3027c050801f0666087402e80d104de377c6799117015213cc00240d1813e028400f83330696000c10e80f92166103c068881d00d90346a9080d1035d03e607f81c119e5017604f801f00ea0174488834b0666000c10e8cb30c0e053487890ef21ce42cc8e5890f1232071415f865502fe03e43c382bb2d3a18c499088e1117a243453e890881430ccc03a80030f9a18840c782c9073e190439890bf123232cc90e409f8142244404580890522027c001813704ae017c12888fd11ea243c486910f121104de0018e750142244409b809f028e244c0c282d719690616001821d0bea02243068383172609820a3c003043a17d480782910112022c8fc8513026608cc009814707da18320a3c2e70dce06640e785d50421027e05089110006087409b85f5011217ec0a3809f11aa144c34383d4828f087400181370bea17ec37292be826f000c10e8009026e180452e84a3257e006c33785d8826f000c050891105220224045813704ae43c4251890f0116091a09bc14700060284488813700ca0a1410f4137828e000c10e80a11222070c1488089026e554c4c589e5031624a209bc1852c5659f409b418b9222022c4f8805f221e27ba0c2c60b01cd051e001821d029a040c3bb84a3257d0506488808b0b3a14744f28661124d04f62258d4a81db128c10e8d5f1d024d6a063cae319e10286489931b0142000c00d866f0b3617ec61f40a1818e24144898003030a03b409e8fcf05060c741658231170a05345af900f028202840a386450316277c4ec89dd1ca222ac40088ad116e2384463877b1ed61e649908747137a05fc2a184ed057607bc22e8fe109a5062e5af891319e2237c470890f115e30344e49379181e24e45b1891c828f2b746db413d920a244c06380ed0f2e000c09e8251028e241c17988f70a8e1dec6dd855f124105ae678879b12820b3c4c34147800608742518509015e19d40018add06620cbc12c81f1004904f63cb80c701da061448280030fe237241208251137604f4251814100ba0a644e4890e827b000c0768251122605ac48740ed818e1e5c001827f12b6069c3f88adb03fe1922063c9130006144477680ed018e233c0a3813d04fe2e1409f8db8827b27a41fc8927131207dc0c280031286286c4708c0d0316279c02f813d28aa47f4757418b8006087452684a302d504f64f48927131207dc4f3805f28aa1dec5af821b0279051e00185110cde2cac1fc801b0b361bf2063c0031dda244c0268147018e000c2888e09122609fc595861b0ef6000c34c95ca828f2424076c003028e03b4467890e830b000c35f89cb129d03b607692be828f03b40018511028e0fe495f4147922603b495f860f00063bb4324816a81db03b43078003094630fc0a38eed0a22587c1a188cf0fd6062c5c9849520d5051e0018511094626b4776813f23f226dc006802504360cbc0088c992166598c0f081c481db183c0018eed0a22244c07687eb2c8a0fe40a3813f001a086a0a3c0031dda0bca076c60f00063bb42888b07126e01344678dc9027e0bca027c5ef1221007e1998723009d000e0308003003e022c3cb833900ba0a440448147024208740c2964b219207b409080ed257d0616001801f04c2007c00187970672048410e818503ca07b63e683330f8a063c0ea90be83cb0a5c489418f8f9a0afa0c2c1211f29007e00182a1003e097431092be803f048400182a70542079400f87970672022c0a3821d030a054c0f6820d04de063c35785170eee0d1c01c926722bd08363cb8339011604844828333041a244a0f6c12103da0616197818483db051c0f2800d00061e5c19c8dad0e06048415382a1120a054c0f6830506620ccc65480251226166423487b9081623b41c88889120e25a448041ed843a07b413742a798023a0a0f6c121030a051c0f2800d0542000c045821d1f8a063c67782b30d5e07b451f8777007213ac1c083a31e76499c3c482be854307940018db7028b180c3938144841b16643bd820c84d71514480420d938a26f44df89a90796221c4cb41e58006079478c8903041a3f1c6da420d866636d20f2c0031e32079400183331b6d07961cb8797067204840a381e50ee2182c30480892caa0834001821d031e1abc3e292be841b0e5c10e93a101562894657857d05420a9c532826f0d7206140a941e5828e0484001821d0eee30040f2904f0f0e0e5c106825d86664afa106c21d04de3e0c0a98a25033e3fc20f2c12100063004045801f028e1a4c3cb833900720e1c1c081e503da1e2c8fe878722be10241cb802106d907b60a38121043a063caf1819f02a507960908003180200e4198915e803f000c3cb83390112051c090821d2192154c2da8b3d0bfa1b7c3c3866f1f0609ac01c838b07022d52001c089028e0484001801f0b6a1a1c1d5401f803e07d412e401f8006048448980ed2635000e00182c105d6000c28782c10f2e) (ReplayFast.packedGroup 6 0x1bbc07680ef0faa1f12077c913120a1afc2df847702d611e43b0875f11c61e3445384fb21da241a074c9110672022c31085bf270d03863108cb8819f000c1728cb8817713446a5845908961ad205bc0330df20174068819f0332403c0018d5f0bea2cf430186b301c20acc05b80cf02da134426980bb20d6113c9b6827d07be03bc69282e5023e03a42df87ef252903be01986f90bea180c00180b71abe01740cc80cf017609f41ef900f09a64db49f58b3d09a241ac22780e10d6603440cf85b30c4237142df80ef01d311dc06a8024819f00cc37c80030bea180c1df40b78066038415986f9201e357c02e8199016e460400c80cf01d24e8405089190f9636da074c05d00661be40cc8ca501c217d4301900f1abe03a208fc36506d61e42067c0330df201740cc8ca501c20acc05b80190bea180c8078d5f0006008406780e996062f3c1729306819f403c06793a081c3017400180330df217d4301900f1abe0664005802f0032028495a40d1833e06640468a31236e00942368f41268a0abc850405d80661be402e80710ee6573451e40719abe4d0c15c405d80661be402e80710197357c01782b880e301740198217147a42f473680e080bb01c402e845908961ae202ec03300e23fc437c900f00ba371416e85810562220c2888a3d0db634fc26a407180661be480784d309ae144c2468d3080bb00cc37c900f003201749e19191032234fc26b84d50a22160202ec0330032100437c900f0ee6180c2fe8d0501d2160403a809e8067000c01982ab055a032c6af805d201e4d0c01785f500162cf403880af01d2034409b8a250aee058c21840d180660ab402e900f0556357c01785f5167a000c0658071015e03a4005934301a2058c03a85810842469c35c40e982f6135c2898d3081a3000c01982ab00ba17d43018a5f1ad101c601982ab00ba17d4301835c80bb3a04251800300ba0c8c65c405d80660ab474084a50556357c3058379002a0d840658003015e3fdc23e8163168a04dc0744033800601c474081a1094600cc8018a5f197100ce00188f901a201c459d8a411d02128c0d0860b001200cc02e96230206297c396847d168a03a6b468057023e19da064c1a120661372038c0330006403c07480711abe182415480c90a120d0405786bd06fe0e146a3823d09a9044609b8cb8819301c46af82a90c1203a4001811101921af2088c0710856297c081c003197101c680793c30e8a28f4074803300ba2414001810300ea0cdc19a8025026e2444088891111f201c4020814711ed01c680793a100e216ec09c41479fba23f209bc7cd073d040e001900f2786180c6b4409f813e2442076c511024503a600188f901a30c8c6ab40cfa01e01c4050c5091e3d00ce10b8d5f01420b649dc8b3b00662c0a050c00301421dc480784a316760b8c1b880c9815e0cdc65c40a1842e357c0018e812926074c58193a1019e028405780c903320a7c7e940c9a0221ae48d39044815f28bc7bf40a18d664044822844b0892135a04fc04d1931017601f801f922635fc001c21d0006007c01f84a500ba357c460930680bb007c001821d006a027c13f828300ba103c0508f27236e523a050c01f006a087400184a50eee0284057809f050609fc02e840f027200fc7e2826f02064d0c30292be80bb027c13f801f015e028402e821d000612943bb803f122602341978025019239b409c9374819300d4488894f007e244c2ac8f410a860cec46f86d90ef636ec49e89970cd23c82057c01f007e000c10e84a50eee17ec050809f0d924afa050c09f23fa0a0c13f801f006a087400184a50eee144c202801307da028430085fb1d621a1c9a1840f08ca0cbc2ac40a1803e00d4488803f013e0a0c001827f0a26101400980a121ca0874252877702f6150c878805d1226142c3bc898b13ca157c4a240a1813e09fc0018513003e1294202801307da47f410e8777011a18349a1867b1e4e0cbc12d802527423d042679100813f017400f8035043a000c2528777007e027c46a8513170a1e4c202868d002e1bdc4be83fb063a0b2c16e80e8813f017410e801f000612943bb809f0a122b7456d8e55206a13546a391b7014202bc1c4863d0dc6108c3ae90e4815f000c00f808d1c7647ec197882c814318042fd86e4813f000c00f821d094a1ddc04f85fb0965027e00f80351222017410e8003094a1ddc01f8913011a027c30386050b624d0c050832f063a00947a085430db21dec1798dbb0abe24f2050c21d28fe20c204fc4b3003d017602e800323f20a1400f809f15ba00fc10e808d2d56003c0509205257d02861328fc502f24c4a04fc6890d1e19f4211405da2360a1400f821d000612943bb808d219e09a44189343071238ec7e2401f843a027c199801f050a446cb06826900ba20c406480130152385202ec09f0666087400f828504d2000c69480ed0fcd007e04f833300060874050801f00ba1f34310818f194a0e7c23a81d505ce31ec012405d8006007c80780a1013e0ccc1a58075043a1a5402e80b701f242cc57980c9057207840a98a4d10610176199821d1e1e2c5405580c904de07840a98a4d0349007e050809f003e0ccc1a58075000608740e18695015e017406880f9162a13cc055800481f302dc18140d1813e0ccc10e90b301f22bca057cceb0c16068454640a1813e)) (q (ReplayFast.packedGroup 6 0x1f1a009c9810a8a261a005c7cd1971002600480050242002c08187cd1216215c14d400b800631a2004c00500160e5c0948009148228940098003015600543bb8a0d056e1a9408182e509824ad200aca2500160e5c05586df1482022c0018775002e1a9415a81eb198e009400a802108ea11cc9cc40158d4a1a8c51e800502421cf42b08014804b005c512800b072e02ac52086a5056a331c0814017944a002c0048a410026000c6cc87c518a20aa42b78a5e802b1dd41eb8e9b2c420f1a009c77300b5002600281210006002430581a1002629045128ceb167602ac03f839704be1f3405781b08027001409081a109ba1eb4005c7cd003d0016001800b022200cc009900f094a07a40058003000a0054ab28cb8800b002c00984a50066403c0f48003005e00cc009900f19d606842e080170016244425084a5120a33bc03980a90576129c02e80050d7e1b6c79e87f10e4e00943cd88d9102e392c08a8522804b244480787750a2613143c4821904921e6c5af810b11be22bc3098908800b00cc009900f19d60b840058911094a33bc05480050042032425387750ee206040128513098a1e243c283db0432092485686510fcd00960198013201e33bc03984a5120a005c00584a12092104c292880d11c633ac054800500423fb43b880c90302017426c823f04861e4c07387570c860d8c72540178066004c8078cef094a33ac0548005018203240f485110b6617c42f987ef002a41142298447209100566778ceb015200f2009c0132786002c00186032569004e00980331abe182415780150d760dfc00b8ff11cd5005e0098d5f055e182400a86bb06fe10947408017042e0094136800b000604442c040258026357c1578609002a1aec1bf82170a220f9a00ac0131abe0abc0058033000600547f88459144a23e431b85810efa1fa200acd5f042e004c00a84d7014e42f200ac6bf1abe085c74083a9074a0eb41be967f002a289436d8019038e009485e84d2804b357c10b8013054a3a04005805d0e0600cc001851119b60094038808d217e4d8a038c093019a00be3e38cb8804b003c48887890f0a0dbc0be88f716be461448788fd02ae3e8c07e401580ba004c005800300fe28bc65c40139d02017401980030146357c10b80130d4a1a8c15a81cd2066290400a83a9075a006444b8701026a02cc53b871b0ea21d543a784d302b240243c740158ce6135a009c03300ba028c6af8e810026009403884d509ae0054288802e802b00541cf4071875201c400c402f8a26005c00580031abe01742648581084a1bc423983e10e4e32e2012c03300ba028c0098090802f034451640158f5232940cc82b4802700cc02e80a31abe085c3048e810016000c00a80b3016a02b415a81670f6601bc0cf86b1002e0e441d283ad099a18dc488890519720a6c00985471b56365a00bc03300ba028c6af800b0de2351c23985110a260f84012872701ad0056019805d014600541bf86b11fe2135a00ac00b0006005414d92b4802b002c081401392222414381829b145e1c5c2d187910f1a195c349828d121e005400988de802b2efc0b54013915e392c00988e111c6303445380151dbe1b346258492802b26fc7b0899c80273d9c086898880170174019800309463a0400980150016028a00ac4a30a12351c00a80ce8027004c2518e8100ba00cc00b8019014200bc04f80a3947a2f649e1409f8946005c00c80a10123357c10b90bc805f00bc6af8609084a527200bc01309463a0428480330332005c268881d019601c63b98a3d06fe4f1a00bc03309461424009809105ce066400b800300e23c9c3b98a3d278e28b41c280a30b0101c601984a30a12004c04882db05ce0b840cc80171d0201741528d5f00e211bc67f8581145e027a048c19905620ad43b98a3d278e28b41c284448027128c284805d00661a8404886a51e62524c9e182b50026006451286db1e7a3a440588e6d09a902c628484a3074a0df409f84f10a561a52009c0131fe20d9a02ec03300061be4807805d033202dc3b98a3d0162142405c80910032351c067c3a5075a0df40a1409188b2024205cc6b5141e10946a380188163017405b82af147a1dcc01986f901a2067c0cc900f000602e435a8a0f084a0e142158019004a351c288806f019e16fc06a80b1015a135a067c0030f8a1e146ad92b48173017405b82af054628f43b980330df203440cf900f000603a401280b906fa033c2d98621041228942df84d7015a01bc06a40cf816e28f405c837d00ba067c0748025019e0abc10b877300661be40688199201e000c07684d709a2144428983e100de42f429d80d5002a16fc39187c5018a038438040ed816e28f405c837d00ba067c0748025055e085c3b980330df203440cc900f0006460422c80bb0032144c05883e100de03542df87230f8a031477a80e18f0a075a05cc05d033e03a401286ab0d7e033c05b82af054628f410b877300661be40688199201e000c6eb83c7074a0ea400c80e112221bbc05c9181099202c4037872101aa1f542df40b9920a01bc05c87210246134c3ea80ad01af16fc06a40b989f6144426684a10172035c0b588e3114e2c2c48340e18066000c07040e98066000c47c80e908e21f2c6ab40e980ba1aac06780b7147a085c3b980330df203440018dd7078e0e941d480e90f2e) (ReplayFast.packedGroup 6 0x1ee33e8285012a282400785870f760c7a03ac00b120d01ce43585e680af34ec4ec404d91fa242c3c088f90062243c008c057009a1f3400888f680af00fc48580312cbe002c0308a710f9a30cc02f80710d7e241c4208c1900ad01c6005800308a1004600188fb122214245c983910062597c005809d118e01c4042871100f60042038c00311f6002c02f8070809b00c40264071a9be041a02bc03711fa00c403087cd1866017c47b803f120a000c47d883b12020c142a291ad11fe016c18788f4809b2b6c6fd86c90d2500de018890f11fa23d413f890b006223fc3bc8913006e00f4488806109462b7402690db0e2101363bc8913007e24140fb8f8f118e2b8c557403d84fe1f3456d879128e6121411484e321b500de00188fb05760b0c488821504fe1f34a398f8b090900c6485808b122200b4018850904aa554a018c08b12220004480890b00622b6c3ea9552806300c413f8c68806323dc018836915b500c614788fd144e266c1c889091216093c0458911000650dc47d948b1dd2123c31287d5186500464ed89251dd22762005c00900ea0044467800b068635a2005c3390022233c0054011802201d44898511006e0044231803100ea244c01e82511afd00c62888075207a08bc0b0813f255d004603a89130ef6013447e803100ea244c48780571afe144449089150946004433785fb07c63a9a02bc00311f60ce447e80751226020447b404d80621cac48184a30a220854595827f0c361dda018c03100ea244c09f9374806301d40188271170a4c1a018c33900ea244c018804d170a591400188fb121e0b0c186850b0dd64b2a026c00311f60ce44878bef00ea000c026827f062200c419c88fd11ea1bac484404d806201d401e8b851b6e01c48fe821a808f245449b8943061a1baa01ec00b067100c628883390ed6006c0268031193900ae03a803f00063df42518509005600f4032827d0d2a011c02e8ef5016a133c2c08b9308963584581860922f1011e2848689010a03aa01ec0030946142401e85fd00ae02148778d4709aa18d407d869f1c1a35ba01ec4a300561a4c56e805d051e534c581402b80ea000c5a287d50e2e00ac888820f0f8a128c2848c7503c607746988e5f1a8e1b6a019c8c71cb100be48794df018d0096289868708c900860458060803f1e044c54017a5f229d400089b5158e463a002c91300025a12001c00500062ec2005c04d11ed00160128033002e1afc00285fb005e19bc001801b0b520eb414e85fb052640a431f8150800b007c00b86bf000a253c48887af001600bc0028017129e244400f86bf0f6600cc00184a30a12008426a863b0cf61b42010c02f094643c4284801f002e1afc3d98577000a00d40198003099e0084023863a8043128c30283d71b0a301200fc0170d7e00bc002801f129e244451f85770f5a00843c2803d094640d405090f10752011e1fb863d278500f60028017003e253c48886bf005e28fc2bb800b0f5900860028017003e253c48886bf005e28fc2bb87ad000600cc31d800a803f005c35f8033004a00bc2fd801b0cde16a431883b5075a06b40e4812f05ba28fc14980f91039005e00b866f005e006c2fd8033004a000c37e900f09460c040a5819d076a130c3c68793003e0b741ad9062803f005c337802f0066009437e85fb0036128c180819d09861e341da80030996129c80782930eea008400f803d000a01cc3e695f72d3a011a039c1e7147e1fc2010c033004a00bc25286fc803f009401780170006007c28483fe803f007c0814017800623e400b8d57003f1f74010401780660094002800311f2017c00b8073003e17445094073805e01cc6e48017000601fc044c7d9197101fe00b8033000a017c0128003142623e2039c911002e001402f803d004a000c5af801f007e24140398550803f040c00bc005007a005c482803f006a10a400f8033004a00bc25190f10266001401a86f7011a1424001805d1cda461c2ac84f524c60f5c8db828109a1007e00b8905007e00f400280350066009401780030fe20c9a00bc02f000a017c01e8033004a007c0fa80171de624440b588df11c222bc606844d05322d7c29a937912920bc44f44073858a272476b4071919e04fc5c28015051d00f603a801e8067000c47c8729000623e401984191aad00ce00188f91aae00940448911007e241401089070066001402f890f29be243c06388c711ea150429a4033920e0224010800500be00fc4828911004a00bc00d894f018e231c48488f511fa33044874025805e00140128089207a0e341178f2d122213ec2848511129e065c2508907120a031c2a3890f1142016a012c67d005e000c012828d20422b7465c4025803e00bc33e80251bf6128c01989110006562400288f9007e241403a8021089a43c402f803d129e05ac46f88e1108a303447b805d008201c4842898680e3151c7ee898912fe344c4c7405d8a12128c466405b8c8e173201ec5fb006619f401780050fe20bd40d482010b520edc52f84592d3a06ea005c003001500ce0178065004900be48080011222007c0fa8025800621e2010c6750e3a159c3ea94a5192625d491c87a30eda11c40b28652802f0c8c3ec8c8c802b38b433d87ed0b1d00260168338800b002419c8001000a2402004c009000a0182004c009003e1f340ef8cc71bc6)))) (q (q (q (ReplayFast.packedGroup 6 0x14c00c8439120a000c47d8fb500d201b4487848317a2228c45088a5111220fc6068c7f0a46148473f874b13ce01dc20b8ff280db3d3c4d1406991fe2e6c2fb89e880a326544d989af136a1b042fb404b920a01d4005891125f229d400080c711421b72021c07f0085012601980370076022cb078375000b00144884033807600cc95f4039806e0a2c012800f0d12410c0ed4033807200dc1458025000e00ec03a803f120a583c0248911005a06d497c80c70065012601b803b0016009414587cd0f22145c01ecc5d18cd00e601d92b4806f00ec4858c6900ea009401d877f006e240a012c0390d0e00f4012827f28e62354030808b044100f601c8687051608bcade82d50256343403040398076242c01d8049120a00e425b80011222022c634827f042a012c1148a45218e087c01e955280970004488818920ad0126003803b001600fc166803512260b4c1fd40398076001c03a800b000623ec28c8c6904fe24042898b071656195c34695530f9a244497c854700fa1e7c46f88d9115e205c48486130c22042c1c8937d1752014434182ff1a96080c0d5900f0942148c29080f106f610f46e54007800e009647c803b15b1001e0038021004a09fc01d8007001600e402180450f9a0182022c7911866145a021c0a5120a01d413580428073009410a827f0076001c2fe92ed2be208a462b806107562cf48af8038808701d405289051226162c7929684804b00ec00380a500c2009402180451ff6415a022c0a5082a02f2021c0030d0e1382012c007007609fc030808b042a000c7a28d2f007a08a4aaa8069037a2912003c03b0006001c1178513001a010c012804504fe2c1c595804901021a343b8821f01ee03fc0a4937d1752014451c826715e601b493387cd0629011601d92b50087001c117803b094601140248043010a35a2024c007008a08bc01d9554808b144c3438c788087001c2898043203233841e484b51535010e0038513094635840e8800b1abe2c0c26a804500921a546cf803f0086028a024c003232e3f4a022c03b18c61f42003c03b000e022c022806509460eac6b086932aaa017456e94d326bd011600387d10f9a0112003c0070076242c0158b0718d100ae3bf8c66800f00ec00580070fe200ac024807f00610126003804580764afa015c03b051609fc01892b4800f00ec003827f00564ad2003c7d50076002c00380490a120112024c0030f2601243498127023a403c02584d509a63b0422a8ef522e5012e11d8d70809300fc001804b0bfa049431594ff201e04f426840458faa00fc482803b09f61e14022804b0bfa0494096862f109e1a5a022c9110016128403a85470006540447188a700b6243a003c91100ea00fc48285470faa000c01d800b000e13ec28487850942171ca8088e3114e016c95d40078faa00fc01d800b0006011429d805100922ea4122802b0ee61dd480c806f000e01ec69f80ba80f7168c517404980a200fc001868304720bfc6af9041037e072c9af40458092092412687750d0607ea01dc045013e00ec03d867d0e06022c02f86031d420eac049808f01221f34022809f007601ec381808b00be180c75083ab012619f404780910f0a1e1c046890500ea59bc489858b1202151402d88a31142222441f84bb0a421df4020841311f24df47d886bc80f71c0c045805f0c063a84001846102ba193c1ec901919ba188c0af403b813e0114045800b00f60e5433785fb007612bc04a90fb204d01ee022808b00f6243a049c4a30a120194045873b1cae16c402e820b07ae4d7a047c08f00890236248803480f701ec04f8045011601d439d808d120223fc48492d31219019e03388cb00b5023604f808d0516149c08080c51b31023604f804501161cec03d80752cde000c47d8491120a02443e689130b1624042a2805b011a227a048c09f0922241403a886b0b86240203dc09f008a022c032850909461cec03d80930c06038c3bb820b0c8a00ea03dc00311f6011403d87cd1226027c032808b0e7601d401a89050b16019c462808d91ce2e5447e406796be019a03dc09f008a022c39d84a30a122b6c583852f00b9019e17c8534809f1a740c1869a808b01ec48180a90cfa19bc0558045040a019a022c091011a02a433e800b015609fc488800100ea013c3f88b0715b613b44da8491008902ae6cc891100ea00fc4828547015219f404680910156029c3c3898f10d60112055c0a90cfa018425185090cde01ae0ad806a8153244400080ab01520a2c56e890081570234005827f28e62b7403387f0815302340488911014600fc48280610946029c054860300762932054c98f00ea017c0cd40a7922201d42a388f9000623ec48788f5170e2bc2051c9110002002c3f88dfb12010246005867b013e0244257409f920601ee03d806109b601ec005808b013e19bc2fd80a30a2e089475a409f8116243c04f867b0ef6244c3e694731d69028e1a38db4813f136c03d800b1b5a027c48280750aca24042a2805b02ee228a050c54509061b148f88926813f00fc6da407b89b61dec3c1891311f2223c8078c2909b6223c807895b00f616c204ac66f0bf61cd412587770446406411d83ad16d1024e25185090c0607649434091811602362208910810b47cc2de8030804719d40114081842a309c36a904e80ff002c03285091e51) (ReplayFast.packedGroup 6 0x8c00e822c804701d4008800d11f2004c00188fb108e211460688df0efa05bc48989110f9a21ac02f892b0d8214d200fc075001a23e4008806512221df4489803f120a151c7ee801d8082017200dc0131216243c00688f9000623ec15e83070022004c03a8de110c62184422809d1b5224443be8679122606cc02f4011800e003400d801d064e006c006801111fa00fc48280130f9a029a00ec011001a23e400e8981000224443e68e2d003d007600d8011007e2414287800d000e007448887cd2d25007600688f9000623ec1838013000e01d40008547136a24ec299891e8037004405f800d176100466cc800d8026001c00188fb003600340008911003a004428796610046244c383890f0ef225144c589e51252512c15e827903ee4fba011c011001a12dc00e80a50002244400d8013000e002c00187cd0b4a30cc3b34011803a006c0038023121600cc3bc8913002223f2011c00d0002244400d8395050a12dc00e80a50026001c005800300861f3401c401d800e23dc00188fb000e003400d8097096e0b0400e811b11fa242447a954911fd007600d8097001a12dc16080011222004c3378235120a243c00980011222000c25b884900be19bc00388f700ea1514003811b000623ec47e84b72cde008c46488ff1f2223d2006c9010036003400e897300b10076012890a801b00cc012890b0016244c00d85090026001c00188fb003a046c00689110fe250dc5528047013a218448485cb14c1003600d8013003a003410d8509000e00bc01a805f11ee01d448989050b1623f44898013000623ec2e588f3172900d625185090c06293475383d703b2098c27a402f8026001c0058003006a12a4a2181691d810096009890f006e00bc01286390cbe240400d83e5007e241400980750a120194704891108ae1c444e4403980e201143e74037805e0a1400d807f120100be01795528067004c487402f804a0f9431c801b000e0132012c0130c721de44898033005e243c0038025023600dc47e4025802618e43bc8913006600bc487801b0a1e001c01240378036143c01f89050c72004c003800b000623ec25185bb190200341fa8037122205043e686cf186646b452785430af20fb444d823709aa0e4448480390c2222ac45a8dc11096251c6d4892a807356043608ee9125500de0038075000623ec2a389090cb21b34836839109aa01040b940338ef2244c01f89050c72006c009800700ea0a147a28995134614240328add1c12244432b899d0a8e41b41c88b92805f006c009800712fe00444d14025923e198401283470f9a1a1c619805f1b4d0096003893b1302247c13c80130006244410982270625006e3f3801b120200bc00d800b0a2e0fe4005851700022444009800700ea000c6db803f120a1f34039890f154a017c01288ff014258f2017c02f00aa2412017c01b00ea09ac00d8901003600b44888f19003619ec00c90571206002c6d68013121e00b448888fd00ea159400188fb000e046c00982bd201623d40fb802310c6226445185cb10760c2c291913b12260c2414a81450902243436381130371008e15e8889108a12e42638ded0455006e96a801a803b47e4007801c8037006c8fc800f121600761428013000e19f42eb825080371f9c6db8075007e241400e8dc900361f344888547000e23dc0038003002623ec0878d3c803b007433786570026001c0058003005e1dc43ba900f0c3a087c3c380730046176c37f8ca5021206fc8ee402f803a19bc01f800b000600bc301813b0e4e2934082833f0cba1f343c28ec1017500be03a80310cae004c003800b0006008c3e685db0a8600942b2802e804b24f44cb89831242270c4e286ed137d008e009805f000623ec003800b1222243c97c8106803b01d4005859b004a1f3400e802300631404481401d807e000c301813b0e4e2934082864d003a1972012c0070b36004c00181310f1a13ec0118321175a1cc464091ad004a293c2a1802f8026017c03a8067121d00962fd80871be9008e009803f120a01d40058911121e12842a3805b005e2282009c0130cea00943ea802123e637ec01180130cea00943ea80211bf621e2011c7f30045009604589110002240400388f7000e004c01289130efa23e400188fb00ea022c488867526ea00cc2848dfb001a2b741bb84a311fe23f401888f4806719d46fd84a30bf616dc1ac4031921215a45cb855f120a1afc4a785431a422302012c913002619d404589110002001c3bd877d11f2025c82c89a903460942009c013260d006600388f68027008401e802123e6326c34780310fcd001e003803b00ea000c47d8025006e0a2c019804900720d7c482804300260194488845711fa151ca898d16802700dc003804900720d7c482803b00be009403a800b000623ecb378013003216242c6804b0a8a2ac42a489b1132a26cc4da865b0d8211fca9b804e8097240403a8037000e012401c835f001600ec012966f002600642c2828b0066010c02f800112221f3462891ad177a0cb4a9081eb0cae306c143810b0096268cabb89e88097012c03695771211012e47f90731211004e482898b12fe2604009898d1312263c3608b9a803300dc0248039000e0d7c03a890504d601d400380250092017c01c966f006e00ec145803300860d7c02587cd177a195c028879118de)) (q (ReplayFast.packedGroup 5 0x2d7c1388041000a000c47d8f6d26b227244a040158022004c00188fb000a0f940038509186a04fc3cb801511ee2d7c48788f50032242200ac0070a1230d433e82528027004400380130fb2244c00a8ea5050635fa00ac00700261f644898011000a0f940318df90022001c33785fb000a0f9403180130fca24443ec89130efa23e41418ea309f6166c25087ed001e000c47d8015127a271404e8483118e3ab42a18d9705ee07f44e185730db1005600380130fb236d2009c007002219bc552885311f21e0c6334011802200fc00992bf014a001c3f6800507ca14241de8dfb26ce4c9438740138022000c00a801f002605c400e868b0a5209da00ec0150046007c008803f122602942848007010600141f2801d01a635e2011c011014a00141f2800701ba0bf200fc4b300210056008803f122632d400880a5000a0f9428480130846187c5c94013802200fc4898007014a2b741418d788023004c4808007004a244c3ec80151b8a004200ac905002a24442a3801f0b92128400283e5004a244c018800311f600a40178023268e120c3bf8026805f001c70887f3064900a600f92b4804f3ab449e4025803e32d2011c905002a151c002800311f625144e089f1013a22847b0401f921600542e495530a1200141f280070fb23df429b8dfb172623e413e86570da21e042a181f30bca09544f7891113e2017c21940158136241a009c00112224c1c00387e500263df400840138002244400387e5067212dc00283e5256a0a0c02284e68023139c5d8400591fe001400888f9000e0a0cac685370cf6143c0134011800a004433d8ad8801b000c00689108023001c3ec8ad5078500360008312800b00346cc8005058e4afa002c913000e001400a8d78800b143c003933f05820012006c8ff001a00440038f3700264c1a00ecc991222244c003800311f6243c6bc87790a160a0c4f28eaf0033045c3668c3b2811004e00383b11c5a1f9421440119b6e003628980070a6e23e43ec8dc915b1002e4478186800f003447c87831206003447c87811216001c005800d11ee0064008800311f2004c47d88fd060e0af4487883b10c6211426390f50cde17ec00dc4ef0fc1002e00688f91aae00640628061007e006400980070016000c1ca87cd0ecd006647e800d11f21e0448580190036183c28484db001a001c552866f003a241400f863b1221007e00188fb001a23e413982bd060e004c03a809d0a8e269c42688611fba1ab49d8890f01b223a416880f501e60464439882b103600a200ec0110026002c01f82350fe1006e00c80110006003447c801311f60af4139801b0066007c4858b5f124e) (ReplayFast.packedGroup 4 0x2414487877d11f20a0c85289071202162c1f2854517a219fc45140179222004c016400d802a004c008800507ca001c00188fb007e408400b88f90032244453a80011276247c13a800d1d6e19bc2fd801b00f1006600b88f90022001c00c83c2802f001c3ec803f00220a0c4298329214a195c7e38be1002e244400c8022802f0054009800507ca1e5c00b40158042004e0098011000e005481082511b31005647b8015011624440098011000e19d4b0c80e5129e08c4138800311f6437446f8845029d00564878007003a09c48f08907003a09c400280150022120c00f88f5142e008c00a8db68047008c003401f802a004c00283e5000623ec48893750942244c01f89050a8e00c4013401d802a004c002800311f6007427d851111ea007c48893750942244c01f8905004a120c2a380279d5634f2012c0571281007e0038dc500be007447a8511004a007c47b4025800e005400889bd1dae36d41418023955a0ca40fc86210c86030a00fc0131212001c6e280230009007647a8005002a001c00e801f1b8a158c99f805f1dae23dc011c6f51219007e00e800311f6064c488401d8026242200ac011000e142400a8911267e23e46ab8019840e07e200ac013000a0f9400380110a1230d409f8015007e24147be90210a6e30dc02e894f00be))) (q (q (ReplayFast.packedGroup 3 0xd7c38c4017801a004413d80068023004448540138022242c003800d000214241448add09463a9481e820500d5000e0008007001a0a240018585002a004c28484a315ba47ec8b389130b1624140ad8170802b000400680070c2e241a009c007001a000430b84a0802318e49838007001a000401591668013001c0068289036e242c0038001001a00ac6184001800e003414489010002244404587e501be0bbc00490a902aa18a43fc4009801200141f28007001a24040008911032a145c04580111efa11aa008c00d0012001c48080011222037c04c8d98801b004c0048015002600440028007001a244c00b80830fca) (ReplayFast.packedGroup 2 0x7fc00d800b002600141f280150062002402f8017120a000c5af801d12224be42a385f8803b003400080070c2e19b200dc0130112001a005c00d0002004400980070cde002c19e8cb88033223c00c80db15d1006600680010022004c32440178002129400683f1042a005c3bb80110002001c00682890bf6)) (q (ReplayFast.packedGroup 1 0xc00589130fb25594810818d02e9002e6bf800100060044301800d0026223c10a85f4800700141f2800d0022003c009800700160064008800d0036) (ReplayFast.packedGroup 0 0x3800507ca003400080090022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835613 : (runProg 6 (evenMask 217) (s1835613,get4 s1835613 0) p1835613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  intro h12 h58 h59 h60 h61 h64 h76 h122 h123 h125
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3903 u12 12) u76 76)
  have u66 := (R (R Z3904 u12 12) u76 76)
  have u3 := (R (R Z3943 u12 12) u76 76)
  have u67 := (R (R Z3944 u12 12) u76 76)
  have u8 := (R (R Z3979 u12 12) u76 76)
  have u72 := (R (R Z3980 u12 12) u76 76)
  have u124 := (R (R (R Z4029 u12 12) u60 60) u76 76)
  have good : Claims4 f s1835613 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3335,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1198,Z4167,Z1198,Z1198⟩,Z1839,(R u121 Z2523 121)⟩,⟨⟨Z610,Z3689,Z610,Z610⟩,Z1406,Z2025,(R u124 Z2684 124)⟩,⟨⟨(R u65 Z832 65),(R (R Z4021 u12 12) u76 76),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1532,Z2228,Z2805⟩,⟨⟨Z1006,Z4091,Z1006,Z1006⟩,(R u65 Z1675 65),Z2379,(R u59 (R u57 Z3014 57) 59)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3443,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1258 121),Z1881,Z2573⟩,⟨⟨(R u6 Z647 6),Z3759,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1457,(R Z2063 u72 72),Z2727⟩,⟨⟨Z876,Z4038,Z876,Z876⟩,Z1563,(R (R Z2297 u41 41) u61 61),Z2839⟩,⟨⟨Z1048,Z4108,Z1048,Z1048⟩,(R Z1716 u2 2),Z2410,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨Z421,Z3563,Z421,Z421⟩,Z1309,(R u6 Z1921 6),Z2626⟩,⟨⟨(R u71 Z714 71),Z3817,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1484,(R Z2143 u58 58),Z2754⟩,⟨⟨Z928,Z4055,Z928,Z928⟩,Z1583,(R Z2328 u125 125),Z2862⟩,⟨⟨(R u70 Z1093 70),Z4126,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1746,Z2430,Z3257⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u12 12),Z3615,(R (R Z496 u3 3) u12 12),(R (R Z496 u3 3) u12 12)⟩,Z1360,(R u7 Z1973 7),Z2654⟩,⟨⟨Z769,Z3877,Z769,Z769⟩,Z1512,Z2198,Z2785⟩,⟨⟨Z979,Z4072,Z979,Z979⟩,Z1623,Z2359,Z2899⟩,⟨⟨(R u71 Z1148 71),Z4145,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1797 u67 67),Z2469,(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3372,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1207,Z1847,(R u121 Z2531 121)⟩,⟨⟨Z618,Z3710,Z618,Z618⟩,(R u124 Z1414 124),Z2038,(R u124 Z2688 124)⟩,⟨⟨Z840,(R (R Z4025 u12 12) u76 76),Z840,Z840⟩,Z1536,(R u124 Z2252 124),Z2809⟩,⟨⟨Z1022,Z4095,Z1022,Z1022⟩,(R u65 Z1682 65),Z2384,(R u124 Z3097 124)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3472,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1269,Z1889,Z2580⟩,⟨⟨(R u70 Z667 70),Z3763,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1465,(R u121 Z2100 121),Z2733⟩,⟨⟨Z884,Z4042,Z884,Z884⟩,Z1567,Z2304,Z2844⟩,⟨⟨(R Z1056 u69 69),Z4113,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1724,Z2414,Z3200⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u12 12),Z3569,(R (R Z443 u2 2) u12 12),(R (R Z443 u2 2) u12 12)⟩,(R Z1319 u122 122),(R u70 Z1938 70),Z2636⟩,⟨⟨(R u71 Z723 71),Z3828,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1488,Z2154,Z2758⟩,⟨⟨Z935,Z4059,Z935,Z935⟩,Z1587,Z2333,(R Z2883 u64 64)⟩,⟨⟨(R u70 Z1100 70),Z4131,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1774,Z2435,(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z519,Z3619,Z519,Z519⟩,(R Z1371 u123 123),(R u71 Z1994 71),Z2663⟩,⟨⟨(R (R Z787 u72 72) u76 76),Z3881,(R (R Z787 u72 72) u76 76),(R (R Z787 u72 72) u76 76)⟩,Z1517,Z2207,Z2790⟩,⟨⟨Z986,Z4077,Z986,Z986⟩,Z1628,Z2363,Z2908⟩,⟨⟨(R u71 Z1155 71),Z4149,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1820,Z2473,Z3306⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3380,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1214 u72 72),Z1851,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R Z627 u69 69),Z3718,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1428,Z2045,(R u124 Z2693 124)⟩,⟨⟨Z854,(R (R Z4030 u12 12) u76 76),Z854,Z854⟩,Z1541,(R u124 Z2261 124),Z2815⟩,⟨⟨Z1032,Z4100,Z1032,Z1032⟩,Z1693,Z2388,(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3498,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R Z1294 u25 25) u58 58),(R Z1900 u69 69),(R Z2589 u122 122)⟩,⟨⟨(R u70 Z674 70),Z3780,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1476 u125 125),(R u121 Z2107 121),Z2742⟩,⟨⟨(R Z894 u66 66),Z4047,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1572,Z2313,Z2849⟩,⟨⟨(R u6 Z1067 6),Z4117,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1731,Z2419,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨Z466,Z3577,Z466,Z466⟩,(R Z1343 u25 25),(R u70 Z1946 70),(R Z2644 u123 123)⟩,⟨⟨(R u71 Z730 71),Z3854,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1496,(R Z2164 u122 122),Z2768⟩,⟨⟨(R Z945 u67 67),Z4064,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1614,Z2342,Z2887⟩,⟨⟨Z1110,Z4135,Z1110,Z1110⟩,Z1780,(R Z2458 u64 64),Z3293⟩⟩,⟨⟨⟨(R (R Z525 u67 67) u76 76),Z3641,(R (R Z525 u67 67) u76 76),(R (R Z525 u67 67) u76 76)⟩,Z1375,(R u71 Z2002 71),Z2676⟩,⟨⟨Z792,Z3885,Z792,Z792⟩,Z1522,(R Z2217 u123 123),Z2794⟩,⟨⟨Z992,Z4082,Z992,Z992⟩,Z1635,Z2368,(R u121 Z2942 121)⟩,⟨⟨Z1172,Z4154,Z1172,Z1172⟩,Z1829,Z2483,Z3314⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3417,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u121 Z1251 121),Z1869,(R Z2567 u58 58)⟩,⟨⟨Z633,Z3737,Z633,Z633⟩,(R (R Z1451 u25 25) u61 61),(R Z2059 u72 72),Z2704⟩,⟨⟨(R Z868 u2 2),Z4034,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1549,Z2276,Z2835⟩,⟨⟨Z1039,Z4104,Z1039,Z1039⟩,Z1704,Z2394,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3521,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1301,Z1905,Z2594⟩,⟨⟨Z682,Z3803,Z682,Z682⟩,(R Z1480 u125 125),(R (R Z2138 u41 41) u58 58),(R Z2750 u125 125)⟩,⟨⟨Z898,Z4051,Z898,Z898⟩,Z1578,(R Z2323 u125 125),Z2855⟩,⟨⟨Z1079,Z4122,Z1079,Z1079⟩,(R Z1742 u66 66),Z2424,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3594,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1353,(R u70 Z1951 70),Z2648⟩,⟨⟨Z749,Z3873,Z749,Z749⟩,Z1508,(R Z2169 u122 122),Z2781⟩,⟨⟨(R Z950 u67 67),Z4068,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1619,Z2348,Z2891⟩,⟨⟨(R u71 Z1139 71),Z4140,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1789,Z2464,(R u124 Z3297 124)⟩⟩,⟨⟨⟨Z599,Z3658,Z599,Z599⟩,Z1386,Z2011,Z2680⟩,⟨⟨(R u65 Z824 65),(R (R Z4017 u12 12) u76 76),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1528,(R Z2222 u123 123),Z2801⟩,⟨⟨Z1001,Z4086,Z1001,Z1001⟩,Z1639,Z2374,(R u59 (R u57 Z3010 57) 59)⟩,⟨⟨Z1190,Z4160,Z1190,Z1190⟩,Z1833,Z2487,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3337,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1200,Z1840,(R u121 Z2525 121)⟩,⟨⟨Z612,Z3690,Z612,Z612⟩,(R u124 Z1408 124),Z2028,Z2685⟩,⟨⟨(R u65 Z834 65),(R (R Z4022 u12 12) u76 76),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1533,Z2234,Z2806⟩,⟨⟨Z1013,Z4092,Z1013,Z1013⟩,(R u65 Z1676 65),Z2381,(R u59 (R u57 Z3015 57) 59)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3445,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1260 121),Z1883,Z2574⟩,⟨⟨Z656,Z3760,Z656,Z656⟩,Z1459,(R u121 Z2093 121),Z2729⟩,⟨⟨Z878,Z4039,Z878,Z878⟩,Z1564,(R (R Z2299 u41 41) u61 61),Z2840⟩,⟨⟨(R Z1051 u69 69),Z4109,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1720,Z2411,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z428,Z3564,Z428,Z428⟩,Z1312,(R u6 Z1923 6),Z2627⟩,⟨⟨(R u71 Z717 71),Z3823,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1485,Z2145,Z2755⟩,⟨⟨Z929,Z4056,Z929,Z929⟩,Z1584,Z2329,Z2863⟩,⟨⟨(R u70 Z1095 70),Z4127,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1751,Z2431,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z512,Z3616,Z512,Z512⟩,Z1362,(R u71 Z1988 71),Z2657⟩,⟨⟨Z775,Z3878,Z775,Z775⟩,Z1513,Z2200,Z2786⟩,⟨⟨Z981,Z4073,Z981,Z981⟩,Z1624,Z2360,Z2903⟩,⟨⟨(R u71 Z1150 71),Z4146,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1798 u67 67),Z2470,(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3373,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1210 u72 72),Z1848,(R u121 Z2532 121)⟩,⟨⟨Z619,Z3712,Z619,Z619⟩,(R u124 Z1416 124),Z2039,Z2689⟩,⟨⟨Z845,(R (R Z4026 u12 12) u76 76),Z845,Z845⟩,Z1537,Z2254,Z2810⟩,⟨⟨(R Z1025 u5 5),Z4096,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1684 65),Z2385,(R u124 Z3098 124)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3488,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1291 u25 25) u58 58),Z1890,Z2583⟩,⟨⟨(R u70 Z668 70),Z3775,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1466,(R u121 Z2102 121),Z2736⟩,⟨⟨Z886,Z4043,Z886,Z886⟩,Z1569,Z2306,Z2845⟩,⟨⟨Z1057,Z4114,Z1057,Z1057⟩,Z1725,Z2415,Z3204⟩⟩,⟨⟨⟨Z453,Z3570,Z453,Z453⟩,(R Z1320 u122 122),(R u70 Z1940 70),Z2639⟩,⟨⟨(R u71 Z726 71),Z3829,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1490,Z2156,Z2759⟩,⟨⟨Z937,Z4061,Z937,Z937⟩,(R Z1609 u64 64),Z2335,(R Z2884 u64 64)⟩,⟨⟨(R u70 Z1102 70),Z4132,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1775,Z2444,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u76 76),Z3620,(R (R Z521 u67 67) u76 76),(R (R Z521 u67 67) u76 76)⟩,(R Z1372 u123 123),(R u71 Z1997 71),Z2666⟩,⟨⟨(R Z789 u72 72),Z3882,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1518,Z2209,Z2791⟩,⟨⟨Z988,Z4078,Z988,Z988⟩,Z1629,Z2365,Z2909⟩,⟨⟨(R u71 Z1156 71),Z4151,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1826,Z2474,(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3382,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1215 u72 72),Z1852,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R Z628 u69 69),Z3719,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1430,Z2048,Z2696⟩,⟨⟨Z856,(R (R Z4031 u12 12) u76 76),Z856,Z856⟩,Z1543,(R u124 Z2263 124),Z2817⟩,⟨⟨Z1034,Z4101,Z1034,Z1034⟩,Z1695,Z2389,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3510,(R u65 Z403 65),(R u65 Z403 65)⟩,(R Z1295 u58 58),(R Z1901 u69 69),(R Z2591 u122 122)⟩,⟨⟨(R u70 Z676 70),Z3782,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1477 u125 125),(R u121 Z2109 121),Z2745⟩,⟨⟨(R Z895 u66 66),Z4048,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1573,Z2315,Z2850⟩,⟨⟨(R u6 Z1073 6),Z4118,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1733,Z2420,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z3589,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,Z1349,(R u70 Z1947 70),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z732 71),Z3861,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1497,(R Z2166 u122 122),Z2771⟩,⟨⟨(R Z947 u67 67),Z4065,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1616,Z2343,Z2888⟩,⟨⟨(R u7 Z1113 7),Z4136,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1783,(R Z2460 u64 64),Z3294⟩⟩,⟨⟨⟨Z580,Z3653,Z580,Z580⟩,Z1376,(R u71 Z2003 71),Z2677⟩,⟨⟨(R u1 Z795 1),Z3886,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1523,(R Z2219 u123 123),Z2796⟩,⟨⟨Z998,Z4083,Z998,Z998⟩,Z1636,Z2369,(R u121 Z2943 121)⟩,⟨⟨Z1176,Z4156,Z1176,Z1176⟩,Z1830,Z2484,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z3422,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u121 Z1252 121),(R Z1874 u5 5),Z2568⟩,⟨⟨(R u6 Z638 6),Z3739,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1453 u25 25) u61 61),(R Z2060 u72 72),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨Z872,Z4035,Z872,Z872⟩,Z1550,Z2278,Z2836⟩,⟨⟨Z1041,Z4105,Z1041,Z1041⟩,Z1705,Z2396,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3522,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1303,(R u6 Z1909 6),Z2621⟩,⟨⟨Z686,Z3805,Z686,Z686⟩,Z1481,(R (R Z2140 u41 41) u58 58),(R Z2751 u125 125)⟩,⟨⟨(R Z921 u3 3),Z4052,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1579,(R Z2325 u125 125),Z2856⟩,⟨⟨(R u70 Z1086 70),Z4123,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1743 u66 66),Z2425,Z3245⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),Z3596,(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,Z1354,Z1952,Z2650⟩,⟨⟨Z755,Z3874,Z755,Z755⟩,Z1509,Z2170,Z2782⟩,⟨⟨Z951,Z4069,Z951,Z951⟩,Z1620,Z2356,Z2893⟩,⟨⟨(R u71 Z1142 71),Z4141,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1794 u67 67),Z2466,Z3298⟩⟩,⟨⟨⟨(R Z601 u5 5),Z3661,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1402,Z2016,(R u124 Z2681 124)⟩,⟨⟨(R u65 Z826 65),(R (R Z4018 u12 12) u76 76),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1529,Z2223,Z2802⟩,⟨⟨Z1002,Z4088,Z1002,Z1002⟩,(R u1 Z1647 1),Z2376,(R u59 (R u57 Z3011 57) 59)⟩,⟨⟨Z1191,Z4161,Z1191,Z1191⟩,Z1834,(R u121 Z2516 121),Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3339,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1202,Z1841,(R u121 Z2528 121)⟩,⟨⟨Z613,Z3707,Z613,Z613⟩,(R u124 Z1410 124),(R Z2033 u8 8),Z2686⟩,⟨⟨(R u65 Z835 65),(R (R Z4023 u12 12) u76 76),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1534,Z2250,Z2807⟩,⟨⟨Z1015,Z4093,Z1015,Z1015⟩,(R u65 Z1679 65),Z2382,(R u124 Z3095 124)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3446,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u121 Z1261 121),Z1884,Z2577⟩,⟨⟨(R u70 Z661 70),Z3761,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1460,(R u121 Z2096 121),Z2730⟩,⟨⟨Z880,Z4040,Z880,Z880⟩,Z1565,(R (R Z2302 u41 41) u61 61),Z2841⟩,⟨⟨(R Z1053 u69 69),Z4111,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1721,Z2412,Z3198⟩⟩,⟨⟨⟨Z431,Z3566,Z431,Z431⟩,(R Z1317 u122 122),(R u6 Z1925 6),Z2630⟩,⟨⟨(R u71 Z720 71),Z3826,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1486,Z2147,Z2756⟩,⟨⟨Z931,Z4057,Z931,Z931⟩,Z1585,Z2330,(R Z2880 u64 64)⟩,⟨⟨(R u70 Z1097 70),Z4128,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1754,Z2432,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z513,Z3617,Z513,Z513⟩,Z1365,(R u71 Z1991 71),Z2659⟩,⟨⟨Z781,Z3879,Z781,Z781⟩,Z1514,Z2201,Z2787⟩,⟨⟨Z982,Z4075,Z982,Z982⟩,Z1625,Z2361,Z2906⟩,⟨⟨(R u71 Z1152 71),Z4147,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1799,Z2471,(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z3376,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,(R Z1212 u72 72),Z1849,Z2537⟩,⟨⟨Z622,Z3713,Z622,Z622⟩,(R u124 Z1419 124),Z2042,(R u124 Z2690 124)⟩,⟨⟨Z847,(R (R Z4027 u12 12) u76 76),Z847,Z847⟩,Z1538,(R u124 Z2255 124),Z2811⟩,⟨⟨(R Z1027 u5 5),Z4097,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1685 65),Z2386,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3491,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1292 u25 25) u58 58),Z1892,Z2586⟩,⟨⟨(R u70 Z670 70),Z3776,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1468,(R u121 Z2104 121),Z2738⟩,⟨⟨Z889,Z4044,Z889,Z889⟩,Z1570,Z2309,Z2846⟩,⟨⟨(R u6 Z1060 6),Z4115,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1727,Z2416,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨Z454,Z3574,Z454,Z454⟩,(R Z1321 u122 122),(R u70 Z1941 70),(R Z2641 u123 123)⟩,⟨⟨(R u71 Z727 71),Z3830,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1491,Z2158,Z2764⟩,⟨⟨Z939,Z4062,Z939,Z939⟩,(R Z1610 u64 64),Z2340,(R Z2885 u64 64)⟩,⟨⟨(R u70 Z1103 70),Z4133,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1777,(R Z2456 u64 64),(R u124 Z3291 124)⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u76 76),Z3632,(R (R Z522 u67 67) u76 76),(R (R Z522 u67 67) u76 76)⟩,(R Z1373 u123 123),(R u71 Z1999 71),Z2674⟩,⟨⟨(R (R Z790 u72 72) u76 76),Z3883,(R (R Z790 u72 72) u76 76),(R (R Z790 u72 72) u76 76)⟩,Z1519,Z2211,Z2792⟩,⟨⟨Z990,Z4079,Z990,Z990⟩,Z1630,Z2366,Z2910⟩,⟨⟨Z1158,Z4152,Z1158,Z1158⟩,Z1827,Z2475,(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3384,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 Z1246 121),Z1860,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R Z631 u69 69),Z3733,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1442,Z2051,Z2700⟩,⟨⟨Z858,Z4032,Z858,Z858⟩,Z1544,(R u124 Z2266 124),Z2833⟩,⟨⟨Z1035,Z4102,Z1035,Z1035⟩,Z1698,Z2390,(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3517,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1297,(R Z1902 u69 69),(R Z2592 u122 122)⟩,⟨⟨(R u70 Z677 70),Z3783,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1478 u125 125),Z2112,(R Z2747 u125 125)⟩,⟨⟨(R Z896 u66 66),Z4049,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1575,Z2317,Z2853⟩,⟨⟨(R u6 Z1076 6),Z4119,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1736,Z2421,Z3211⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z3591,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,Z1350,(R u70 Z1949 70),(R Z2646 u123 123)⟩,⟨⟨Z735,Z3866,Z735,Z735⟩,Z1499,(R Z2167 u122 122),Z2776⟩,⟨⟨(R Z948 u67 67),Z4066,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1617,Z2345,Z2889⟩,⟨⟨(R u7 Z1122 7),Z4138,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1784,(R Z2461 u64 64),(R u124 Z3295 124)⟩⟩,⟨⟨⟨Z590,Z3654,Z590,Z590⟩,Z1377,(R u71 Z2004 71),(R u124 Z2678 124)⟩,⟨⟨(R u1 Z798 1),(R (R Z4015 u12 12) u76 76),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1525,(R Z2220 u123 123),Z2797⟩,⟨⟨Z999,Z4084,Z999,Z999⟩,Z1637,Z2371,(R u121 Z2944 121)⟩,⟨⟨Z1178,Z4157,Z1178,Z1178⟩,Z1831,Z2485,Z3318⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3427,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u121 Z1255 121),(R Z1875 u5 5),Z2570⟩,⟨⟨(R u6 Z642 6),Z3756,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1455,(R Z2061 u72 72),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨Z873,Z4036,Z873,Z873⟩,Z1561,Z2280,Z2837⟩,⟨⟨Z1043,Z4106,Z1043,Z1043⟩,Z1707,Z2398,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3524,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1306,(R u6 Z1912 6),Z2623⟩,⟨⟨(R u7 Z688 7),Z3806,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1482,(R (R Z2141 u41 41) u58 58),(R Z2752 u125 125)⟩,⟨⟨Z925,Z4053,Z925,Z925⟩,Z1581,(R Z2326 u125 125),Z2857⟩,⟨⟨(R u70 Z1089 70),Z4124,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1744 u66 66),Z2427,Z3246⟩⟩,⟨⟨⟨Z474,Z3613,Z474,Z474⟩,Z1356,Z1958,Z2651⟩,⟨⟨(R (R Z760 u8 8) u12 12),Z3875,(R (R Z760 u8 8) u12 12),(R (R Z760 u8 8) u12 12)⟩,Z1510,(R Z2192 u41 41),Z2783⟩,⟨⟨Z976,Z4070,Z976,Z976⟩,Z1621,Z2357,Z2896⟩,⟨⟨(R u71 Z1144 71),Z4142,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1795 u67 67),Z2467,Z3299⟩⟩,⟨⟨⟨(R Z602 u5 5),Z3663,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1403,Z2019,(R u124 Z2682 124)⟩,⟨⟨(R u65 Z828 65),(R (R Z4019 u12 12) u76 76),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1530,Z2224,Z2803⟩,⟨⟨Z1003,Z4089,Z1003,Z1003⟩,(R u65 Z1670 65),Z2377,(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨Z1194,Z4163,Z1194,Z1194⟩,Z1836,(R u121 Z2519 121),Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3341,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1204,Z1846,(R u121 Z2529 121)⟩,⟨⟨Z616,Z3708,Z616,Z616⟩,Z1412,(R Z2034 u8 8),(R u124 Z2687 124)⟩,⟨⟨(R u65 Z837 65),(R (R Z4024 u12 12) u76 76),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1535,Z2251,Z2808⟩,⟨⟨Z1019,Z4094,Z1019,Z1019⟩,(R u65 Z1681 65),Z2383,(R u124 Z3096 124)⟩⟩,⟨⟨⟨Z368,Z3456,Z368,Z368⟩,Z1263,Z1886,Z2579⟩,⟨⟨(R u70 Z664 70),Z3762,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1462,(R u121 Z2098 121),Z2732⟩,⟨⟨Z882,Z4041,Z882,Z882⟩,Z1566,Z2303,Z2843⟩,⟨⟨(R Z1054 u69 69),Z4112,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1722,Z2413,Z3199⟩⟩,⟨⟨⟨Z440,Z3568,Z440,Z440⟩,(R Z1318 u122 122),(R u70 Z1935 70),Z2633⟩,⟨⟨(R u71 Z721 71),Z3827,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1487,Z2150,Z2757⟩,⟨⟨Z933,Z4058,Z933,Z933⟩,Z1586,Z2332,(R Z2881 u64 64)⟩,⟨⟨(R u70 Z1099 70),Z4130,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1773,Z2433,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z516,Z3618,Z516,Z516⟩,(R Z1370 u123 123),(R u71 Z1993 71),Z2660⟩,⟨⟨(R (R Z786 u72 72) u76 76),Z3880,(R (R Z786 u72 72) u76 76),(R (R Z786 u72 72) u76 76)⟩,Z1516,Z2203,Z2788⟩,⟨⟨Z985,Z4076,Z985,Z985⟩,Z1626,Z2362,Z2907⟩,⟨⟨(R u71 Z1153 71),Z4148,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1812,Z2472,Z3305⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z3378,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,(R Z1213 u72 72),Z1850,Z2541⟩,⟨⟨Z625,Z3715,Z625,Z625⟩,(R Z1422 u76 76),Z2043,(R u124 Z2691 124)⟩,⟨⟨Z849,(R (R Z4028 u12 12) u76 76),Z849,Z849⟩,Z1540,(R u124 Z2257 124),Z2814⟩,⟨⟨Z1031,Z4098,Z1031,Z1031⟩,Z1687,Z2387,(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3495,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1293 u25 25) u58 58),Z1895,(R Z2588 u122 122)⟩,⟨⟨(R u70 Z673 70),Z3778,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1471,(R u121 Z2106 121),Z2739⟩,⟨⟨(R Z892 u66 66),Z4046,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1571,Z2311,Z2847⟩,⟨⟨(R u6 Z1063 6),Z4116,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1730,Z2418,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z457,Z3575,Z457,Z457⟩,Z1322,(R u70 Z1944 70),(R Z2642 u123 123)⟩,⟨⟨(R u71 Z729 71),Z3832,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1494,Z2161,Z2767⟩,⟨⟨Z942,Z4063,Z942,Z942⟩,(R Z1612 u64 64),Z2341,Z2886⟩,⟨⟨Z1105,Z4134,Z1105,Z1105⟩,Z1778,Z2457,Z3292⟩⟩,⟨⟨⟨(R (R Z524 u67 67) u76 76),Z3633,(R (R Z524 u67 67) u76 76),(R (R Z524 u67 67) u76 76)⟩,(R Z1374 u123 123),(R u71 Z2000 71),(R u124 Z2675 124)⟩,⟨⟨(R (R Z791 u72 72) u76 76),Z3884,(R (R Z791 u72 72) u76 76),(R (R Z791 u72 72) u76 76)⟩,Z1520,Z2214,Z2793⟩,⟨⟨Z991,Z4080,Z991,Z991⟩,Z1634,Z2367,Z2911⟩,⟨⟨Z1163,Z4153,Z1163,Z1163⟩,Z1828,Z2482,(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3386,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1249 121),Z1866,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R Z632 u69 69),Z3735,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1450 u25 25) u61 61),Z2054,Z2703⟩,⟨⟨Z860,Z4033,Z860,Z860⟩,Z1547,(R Z2271 u76 76),Z2834⟩,⟨⟨Z1037,Z4103,Z1037,Z1037⟩,Z1701,Z2392,Z3158⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3519,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1298,(R Z1904 u69 69),(R Z2593 u122 122)⟩,⟨⟨(R u70 Z679 70),Z3801,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1479 u125 125),Z2117,(R Z2748 u125 125)⟩,⟨⟨(R Z897 u66 66),Z4050,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1576,Z2320,Z2854⟩,⟨⟨(R u6 Z1077 6),Z4121,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1741 u66 66),Z2422,(R u59 Z3230 59)⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u76 76),Z3593,(R (R Z471 u66 66) u76 76),(R (R Z471 u66 66) u76 76)⟩,Z1351,(R u70 Z1950 70),Z2647⟩,⟨⟨Z739,Z3868,Z739,Z739⟩,Z1500,(R Z2168 u122 122),Z2780⟩,⟨⟨(R Z949 u67 67),Z4067,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1618,Z2346,Z2890⟩,⟨⟨(R u7 Z1124 7),Z4139,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1786,Z2462,(R u124 Z3296 124)⟩⟩,⟨⟨⟨Z596,Z3656,Z596,Z596⟩,Z1380,Z2005,Z2679⟩,⟨⟨(R u65 Z821 65),(R (R Z4016 u12 12) u76 76),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1526,(R Z2221 u123 123),Z2800⟩,⟨⟨Z1000,Z4085,Z1000,Z1000⟩,Z1638,Z2372,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z1181,Z4158,Z1181,Z1181⟩,Z1832,Z2486,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u71 Z311 71),Z3441,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1257 121),Z1880,Z2571⟩,⟨⟨(R u6 Z644 6),Z3758,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1456,(R Z2062 u72 72),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨Z875,Z4037,Z875,Z875⟩,Z1562,Z2291,Z2838⟩,⟨⟨Z1045,Z4107,Z1045,Z1045⟩,Z1710,Z2409,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨Z417,Z3530,Z417,Z417⟩,Z1307,(R u6 Z1918 6),Z2624⟩,⟨⟨(R u7 Z695 7),Z3816,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1483,(R (R Z2142 u41 41) u58 58),Z2753⟩,⟨⟨Z926,Z4054,Z926,Z926⟩,Z1582,(R Z2327 u125 125),Z2859⟩,⟨⟨(R u70 Z1091 70),Z4125,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1745 u66 66),Z2429,Z3247⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u12 12),Z3614,(R (R Z495 u3 3) u12 12),(R (R Z495 u3 3) u12 12)⟩,Z1359,(R u7 Z1962 7),Z2653⟩,⟨⟨Z768,Z3876,Z768,Z768⟩,Z1511,Z2197,Z2784⟩,⟨⟨Z978,Z4071,Z978,Z978⟩,Z1622,Z2358,Z2897⟩,⟨⟨(R u71 Z1146 71),Z4143,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1796 u67 67),Z2468,Z3300⟩⟩,⟨⟨⟨Z609,Z3670,Z609,Z609⟩,(R u124 Z1405 124),Z2023,Z2683⟩,⟨⟨(R u65 Z830 65),(R (R Z4020 u12 12) u76 76),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1531,Z2225,Z2804⟩,⟨⟨Z1004,Z4090,Z1004,Z1004⟩,(R u65 Z1673 65),Z2378,(R u59 (R u57 Z3013 57) 59)⟩,⟨⟨Z1196,Z4164,Z1196,Z1196⟩,Z1837,(R u121 Z2522 121),Z3333⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835613 ok1835613)
