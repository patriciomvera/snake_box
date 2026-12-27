import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2473151 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 9298240007368016167116) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 12214919222) (lf 99517413499043) (lf 99517413499043)) (lf 68723570810909) (lf 48934106587207)) (node (node (lf 1695903) (lf 958563) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 105563317338136) (lf 129204361732267) (lf 129204361732267)) (lf 106115691389105) (lf 16980385949)) (node (node (lf 118208171532435) (lf 141304224751857) (lf 118208171532435) (lf 118208171532435)) (node (lf 132503030833321) (lf 16644522042) (lf 132503030833321) (lf 132503030833321)) (lf 118211393151171) (lf 7181459523)) (node (node (lf 1548445) (lf 3211591) (lf 1548445) (lf 1548445)) (node (lf 35737953558569) (lf 138554169589866) (lf 35737953558569) (lf 35737953558569)) (lf 1941709) (lf 132506789388489))) (node (node (node (lf 303109) (lf 7449960527) (lf 303109) (lf 303109)) (node (lf 56628540153895) (lf 15435874311) (lf 56628540153895) (lf 56628540153895)) (lf 139100905971885) (lf 53332287348761)) (node (node (lf 1812127763) (lf 2040039) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 109962437656616) (lf 11879686315) (lf 11879686315)) (lf 9445602264933327044768) (lf 6510338079)) (node (node (lf 101715094462613) (lf 3187075) (lf 101715094462613) (lf 101715094462613)) (node (lf 92484965266054652776169490) (lf 123158724870216) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 114912455614661) (lf 129757943210180)) (node (node (lf 14966579355) (lf 3187075) (lf 14966579355) (lf 14966579355)) (lf 136901614297257) (lf 16040714439) (lf 61030211084387))) (node (node (node (lf 79790579942186610048679940) (lf 1076488969238724782) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663461) (lf 12214255633) (lf 26940786663461) (lf 26940786663461)) (lf 4362592303) (lf 123709622493385)) (node (node (lf 86321931657363) (lf 136904835801273) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243499) (lf 117659824472116) (lf 4228243499) (lf 4228243499)) (lf 55531042086981) (lf 1008928926440472734)) (node (node (lf 1269787) (lf 3162383) (lf 1269787) (lf 1269787)) (node (lf 103916265447589) (lf 119861129461846) (lf 103916265447589) (lf 103916265447589)) (lf 8560262142083443753096) (lf 468430992672604198)) (node (node (lf 106113677910169) (lf 12885426181) (lf 106113677910169) (lf 106113677910169)) (lf 9150449853405433495704) (lf 123709085556937) (lf 62129722712165))) (node (node (node (lf 1679493) (lf 132507057856721) (lf 1679493) (lf 1679493)) (node (lf 101716705222793) (lf 15301640209) (lf 101716705222793) (lf 101716705222793)) (lf 105015911309471) (lf 14967070875)) (node (node (lf 47830433718291) (lf 68727664902204) (lf 47830433718291) (lf 47830433718291)) (node (lf 35737416622121) (lf 125356540198966) (lf 35737416622121) (lf 35737416622121)) (lf 1630279) (lf 15101272273)) (node (node (lf 981871590655615122) (lf 3227943) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 279253966913847318) (lf 126458870415456) (lf 279253966913847318) (lf 279253966913847318)) (lf 1053962173398221003) (lf 62129454227529)) (node (node (lf 3615787041520735256611) (lf 15704342533) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 1548349) (lf 6107586579) (lf 132507057873125)))) (node (node (node (node (lf 1335429) (lf 9298226494919463764140) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 12886007872) (lf 125905692598437) (lf 125905692598437)) (lf 106115557187741) (lf 423386749323591750)) (node (node (lf 139273) (lf 1007699) (lf 139273) (lf 139273)) (node (lf 102816082649251) (lf 119856968712216) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744801) (lf 1008926177527169180)) (node (node (lf 7896026205551489900678) (lf 141304224686273) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8855234388183685070992) (lf 117660629778496) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 8486466154191170060422) (lf 59930430971941)) (node (node (lf 6375612447) (lf 3342667) (lf 6375612447) (lf 6375612447)) (lf 35737953542169) (lf 7449747535) (lf 128108474212521))) (node (node (node (lf 1351813) (lf 110620845065368920025317422) (lf 1351813) (lf 1351813)) (node (lf 96218610196643) (lf 16107044871) (lf 96218610196643) (lf 96218610196643)) (lf 9298023808194401697948) (lf 48933972287513)) (node (node (lf 10403111059) (lf 1892535) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 123156577386536) (lf 11879686309) (lf 11879686309)) (lf 5033730115) (lf 6376087583)) (node (node (lf 88520954912905) (lf 3326211) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339638579221) (lf 131954818023496) (lf 31339638579221) (lf 31339638579221)) (lf 119311039013061) (lf 1062977070777794724)) (node (node (lf 8191210140627843104918) (lf 1089553) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136902151184565) (lf 53331750412361) (lf 4501501009324950700074))) (node (node (node (lf 6198790635083801870468) (lf 508967238281003056) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 2066251531580122365960) (lf 12885426193) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 4228341815) (lf 119311307448473)) (node (node (lf 117108525670547) (lf 8389615707) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702699) (lf 126455917625396) (lf 11879702699) (lf 11879702699)) (lf 125907571876035) (lf 53332622901280)) (node (node (lf 10404368998033204142098) (lf 3293455) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103366442524836) (lf 128657222615126) (lf 103366442524836) (lf 103366442524836)) (lf 58829979607107) (lf 16040911047)) (node (node (lf 123705863938201) (lf 14227767301) (lf 123705863938201) (lf 123705863938201)) (lf 4501284810151336230938) (lf 8265082710607389065360) (lf 59930565189677))) (node (node (node (lf 918828892453732484) (lf 132507057660081) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560081976655523119240) (lf 15704342545) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 864796144030826654) (lf 15101288653)) (node (node (lf 47830836371475) (lf 141304224653501) (lf 47830836371475) (lf 47830836371475)) (node (lf 62126769446953) (lf 16644489270) (lf 62126769446953) (lf 62126769446953)) (lf 56630151028807) (lf 15101206689)) (node (node (lf 2214830101) (lf 3178801) (lf 2214830101) (lf 2214830101)) (node (lf 101717107859607) (lf 138553498501216) (lf 101717107859607) (lf 101717107859607)) (lf 5436448837) (lf 13282160193960214593576)) (node (node (lf 93469629776035) (lf 2031621) (lf 93469629776035) (lf 93469629776035)) (lf 68723839311931) (lf 522465940991524932) (lf 139104127639781)))) (node (node (node (node (lf 1597575) (lf 7584211051) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 14362001415) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 139100906021045) (lf 423386199232135190)) (node (node (lf 1187977) (lf 679987) (lf 1187977) (lf 1187977)) (node (lf 1053937981860438178) (lf 128653061865496) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197728433) (lf 1135030265628426396)) (node (node (lf 18143619768329) (lf 141303956119745) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959857203) (lf 126456722931776) (lf 3959857203) (lf 3959857203)) (lf 44535120453701) (lf 3984965149814424109092)) (node (node (lf 6375858207) (lf 3318163) (lf 6375858207) (lf 6375858207)) (lf 106115288719541) (lf 14027448523) (lf 136904835670185))) (node (node (node (lf 319495) (lf 132507192058063) (lf 319495) (lf 319495)) (node (lf 127005338443943) (lf 16912449543) (lf 127005338443943) (lf 127005338443943)) (lf 1564735) (lf 136903762043093)) (node (node (lf 46730922074131) (lf 17249018073) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218149) (lf 131952670539816) (lf 15906218149) (lf 15906218149)) (lf 13624729795) (lf 123710025195735)) (node (node (lf 119309428007061) (lf 3227913) (lf 119309428007061) (lf 119309428007061)) (node (lf 33538930286613) (lf 119860995244116) (lf 33538930286613) (lf 33538930286613)) (lf 128106595131529) (lf 61029942616103)) (node (node (lf 53330676293663) (lf 11274616837) (lf 53330676293663) (lf 53330676293663)) (lf 106115288604825) (lf 62128917192777) (lf 130307900137643))) (node (node (node (lf 368657) (lf 141303419363565) (lf 368657) (lf 368657)) (node (lf 3837174995301750308872) (lf 14227767313) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 4228309023) (lf 136904298930329)) (node (node (lf 117110136316053) (lf 1007675) (lf 117110136316053) (lf 117110136316053)) (node (lf 11745452199) (lf 138550545711156) (lf 11745452199) (lf 11745452199)) (lf 117111747322053) (lf 15101321433)) (node (node (lf 102814874558611) (lf 3227927) (lf 102814874558611) (lf 102814874558611)) (node (lf 846777897163456660) (lf 123159932829786) (lf 846777897163456660) (lf 846777897163456660)) (lf 129206375243971) (lf 1071984270166769830)) (node (node (lf 8264866511433774596240) (lf 14630469637) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105016045559979) (lf 5839167571) (lf 62129722662989))) (node (node (node (lf 9961593105864873607174) (lf 141303419117745) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 2031633) (lf 1400875) (lf 1400875)) (lf 292768064666533936) (lf 16980336853)) (node (node (lf 84023517438318590189256710) (lf 8255168575) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 91882494649641645356941328) (lf 116560715481146) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 98530627489893313900199942) (lf 9445746397715736690848)) (node (node (lf 10537361557) (lf 3211577) (lf 10537361557) (lf 10537361557)) (node (lf 12819292327) (lf 16644866148) (lf 12819292327) (lf 12819292327)) (lf 13758980293) (lf 128108608659625)) (node (node (lf 29140078370853) (lf 1187847) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860077) (lf 522464291522641940) (lf 139104127639725)))) (node (node (node (node (lf 873787397950718084) (lf 7584211023) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239321546787) (lf 15033171975) (lf 30239321546787) (lf 30239321546787)) (lf 106115557138589) (lf 53332287348821)) (node (node (lf 1204243) (lf 8389566517) (lf 1204243) (lf 1204243)) (node (lf 4094009387) (lf 98967321215016) (lf 4094009387) (lf 4094009387)) (lf 7121298999747529801888) (lf 53332690001999)) (node (node (lf 3246879172297385738248) (lf 1157563659344150720) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 3691405347) (lf 138551351017536) (lf 3691405347) (lf 3691405347)) (lf 3246987285079943315464) (lf 130307766132933)) (node (node (lf 12819112095) (lf 3309933) (lf 12819112095) (lf 12819112095)) (lf 106115288719529) (lf 13893198023) (lf 9150634525732254580904))) (node (node (node (lf 1368199) (lf 1080995317913796814) (lf 1368199) (lf 1368199)) (node (lf 8486322021408760414342) (lf 11274616849) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 4362592315) (lf 123709622509721)) (node (node (lf 46732801155093) (lf 16711884985) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719399) (lf 102266661453876) (lf 3288719399) (lf 3288719399)) (lf 46734412128323) (lf 123710025162911)) (node (node (lf 7969822190145161576596) (lf 3244301) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4279914871868140961812) (lf 128657088397396) (lf 4279914871868140961812) (lf 4279914871868140961812)) (lf 7969930299079227113608) (lf 56631493189671)) (node (node (lf 87045020344130017658339344) (lf 12214255621) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 7084382990303170461848) (lf 132505178595533) (lf 1071986469458493610))) (node (node (node (lf 1286289) (lf 132507192074449) (lf 1286289) (lf 1286289)) (node (lf 128105521160359) (lf 14630469649) (lf 128105521160359) (lf 128105521160359)) (lf 106115691405471) (lf 9150593986187843141784)) (node (node (lf 7822230220957683957892) (lf 2072701) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452263) (lf 116560447045686) (lf 16040452263) (lf 16040452263)) (lf 7822338331541218279556) (lf 123710025179345)) (node (node (lf 120407194820755) (lf 3277089) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339772698647) (lf 131956025983066) (lf 31339772698647) (lf 31339772698647)) (lf 129207314800843) (lf 57731273498665)) (node (node (lf 2617548835) (lf 15301640197) (lf 2617548835) (lf 2617548835)) (lf 104466222637210) (lf 6107619411) (lf 68726792429645))) (node (node (node (lf 1302663) (lf 9445818464107209818288) (lf 1302663) (lf 1302663)) (node (lf 10994520702001000833058) (lf 92369177608216) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 292766964886405152) (lf 15101239501)) (node (node (lf 100615985504407) (lf 8188051518) (lf 100615985504407) (lf 100615985504407)) (node (lf 106114751783081) (lf 125356808634426) (lf 106114751783081) (lf 106114751783081)) (lf 127007083520195) (lf 6778806307)) (node (node (lf 12684894365) (lf 3350935) (lf 12684894365) (lf 12684894365)) (node (lf 1515577) (lf 16644882534) (lf 1515577) (lf 1515577)) (lf 1712333) (lf 136904835915977)) (node (node (lf 88255274378863047984037892) (lf 11275395112) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 68723839311925) (lf 119311307415701) (lf 139104396091597))))) (node (node (node (node (node (lf 548899) (lf 9298240007368016167084) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 12482723847) (lf 125905692565667) (lf 125905692565667)) (lf 95507501207548606221221916) (lf 52232775720983)) (node (node (lf 1695919) (lf 958547) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 109961363914776) (lf 102815948431523) (lf 102815948431523)) (lf 106115691389089) (lf 16980287693)) (node (node (lf 6715326495144419672198) (lf 141304224751841) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 132504104607917) (lf 138550948364346) (lf 132504104607917) (lf 132504104607917)) (lf 127007486173379) (lf 7181459491)) (node (node (lf 1302559) (lf 3342663) (lf 1302559) (lf 1302559)) (node (lf 35737953558553) (lf 16644964464) (lf 35737953558553) (lf 35737953558553)) (lf 1695823) (lf 132506789388457))) (node (node (node (lf 565253) (lf 7449960495) (lf 565253) (lf 565253)) (node (lf 56628540137507) (lf 15436144742) (lf 56628540137507) (lf 56628540137507)) (lf 139100905971869) (lf 48934106505241)) (node (node (lf 5570224147) (lf 2040023) (lf 5570224147) (lf 5570224147)) (node (lf 11611234469) (lf 116559507521576) (lf 11611234469) (lf 11611234469)) (lf 9445602263833815416992) (lf 6376087639)) (node (node (lf 119307280507029) (lf 3195139) (lf 119307280507029) (lf 119307280507029)) (node (lf 1482805) (lf 125357748158536) (lf 1482805) (lf 1482805)) (lf 128106595147973) (lf 129757943210148)) (node (node (lf 12819095703) (lf 3219847) (lf 12819095703) (lf 12819095703)) (lf 136901614297241) (lf 16040845519) (lf 61030211084331))) (node (node (node (lf 79791760533807327459983364) (lf 1974385) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 31338833174565) (lf 12215001142) (lf 31338833174565) (lf 31338833174565)) (lf 4362592287) (lf 136904298930389)) (node (node (lf 99516071190675) (lf 1153058409375531192) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243495) (lf 119858847760436) (lf 4228243495) (lf 4228243495)) (lf 97926681079912863791333380) (lf 1004422578034032798)) (node (node (lf 50031738724379) (lf 3211535) (lf 50031738724379) (lf 50031738724379)) (node (lf 103916265447573) (lf 123159664394326) (lf 103916265447573) (lf 103916265447573)) (lf 1663051) (lf 495453140528185382)) (node (node (lf 123705863954585) (lf 12885991488) (lf 123705863954585) (lf 123705863954585)) (lf 1531963) (lf 132505178579145) (lf 68727060930667))) (node (node (node (lf 1417373) (lf 132507057856689) (lf 1417373) (lf 1417373)) (node (lf 128105521225897) (lf 15302008932) (lf 128105521225897) (lf 128105521225897)) (lf 864796144299327662) (lf 14698504347)) (node (node (lf 30238650343447) (lf 563017031416119356) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695688745) (lf 126456051843126) (lf 62125695688745) (lf 62125695688745)) (lf 47833655337027) (lf 17248821465)) (node (node (lf 981886983952629915) (lf 3309863) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 279253416822489110) (lf 128657893703776) (lf 279253416822489110) (lf 279253416822489110)) (lf 1679437) (lf 62129454227497)) (node (node (lf 11208532131) (lf 15704563818) (lf 11208532131) (lf 11208532131)) (lf 35738222026805) (lf 1744981) (lf 139104396091627)))) (node (node (node (node (lf 1597573) (lf 9298240007367613317292) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 13422362631) (lf 125906229469349) (lf 125906229469349)) (lf 139101174472891) (lf 423386749323591702)) (node (node (lf 270353) (lf 1007667) (lf 270353) (lf 270353)) (node (lf 129205167055019) (lf 123155503644696) (lf 129205167055019) (lf 129205167055019)) (lf 106115557171377) (lf 1135030266031145116)) (node (node (lf 7896026205551422750854) (lf 141304224555201) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8855301943827497320592) (lf 119859653066816) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8486466157489772093574) (lf 59930162274341)) (node (node (lf 2080595991) (lf 3178833) (lf 2080595991) (lf 2080595991)) (lf 31339638497305) (lf 6375989323) (lf 136905372803273))) (node (node (node (lf 1613957) (lf 132507192090855) (lf 1613957) (lf 1613957)) (node (lf 100616656707747) (lf 16107233392) (lf 100616656707747) (lf 100616656707747)) (lf 9298023808194401632412) (lf 53332287234073)) (node (node (lf 84672462880915) (lf 1761463) (lf 84672462880915) (lf 84672462880915)) (node (lf 12685025453) (lf 125355600674856) (lf 12685025453) (lf 12685025453)) (lf 6644342851) (lf 6376054863)) (node (node (lf 101715631349909) (lf 3350935) (lf 101715631349909) (lf 101715631349909)) (node (lf 33538661834789) (lf 16644636744) (lf 33538661834789) (lf 33538661834789)) (lf 128107132035269) (lf 1892455)) (node (node (lf 1318945) (lf 1187973) (lf 1318945) (lf 1318945)) (lf 101716973658265) (lf 62128917192783) (lf 4501501008774590709802))) (node (node (node (lf 7379382255801213173892) (lf 508967238280806448) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3837174995301750325284) (lf 12886089792) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 4228341807) (lf 136903762026649)) (node (node (lf 117110136283283) (lf 8389615675) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702695) (lf 128654940913716) (lf 11879702695) (lf 11879702695)) (lf 117111747289283) (lf 53332622835744)) (node (node (lf 87421711769747) (lf 3326223) (lf 87421711769747) (lf 87421711769747)) (node (lf 103366442524820) (lf 131955757547606) (lf 103366442524820) (lf 103366442524820)) (lf 12175256455500821782594) (lf 16040911015)) (node (node (lf 123708011454621) (lf 14228168788) (lf 123708011454621) (lf 123708011454621)) (lf 4501284810151336165402) (lf 8855378520966094717072) (lf 68726792478797))) (node (node (node (lf 253969) (lf 141303419314385) (lf 253969) (lf 253969)) (node (lf 8560118005452542083208) (lf 15704662122) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 860289795624386718) (lf 16980386011)) (node (node (lf 47832446984211) (lf 17249050813) (lf 47832446984211) (lf 47832446984211)) (node (lf 91880723694654925561987088) (lf 138550679928886) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 56630687899719) (lf 17248821409)) (node (node (lf 4093911069) (lf 3211569) (lf 4093911069) (lf 4093911069)) (node (lf 12416639143) (lf 126459138850916) (lf 12416639143) (lf 12416639143)) (lf 7315529805) (lf 132506789404901)) (node (node (lf 1351717) (lf 2031749) (lf 1351717) (lf 1351717)) (lf 33539064504365) (lf 396363501956268052) (lf 130307900350669)))) (node (node (node (node (lf 1335443) (lf 7584211047) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 14362402902) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 139100906021037) (lf 14430036119)) (node (node (lf 1319057) (lf 549502932790951986) (lf 1319057) (lf 1319057)) (node (lf 1053944578930204834) (lf 131951596797976) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197728417) (lf 1826911)) (node (node (lf 31338296188951) (lf 141303419248833) (lf 31338296188951) (lf 31338296188951)) (node (lf 3557187619) (lf 128655746220096) (lf 3557187619) (lf 3557187619)) (lf 57729259987013) (lf 4280113054993776934948)) (node (node (lf 3468267126628559306774) (lf 3342687) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 101717107974313) (lf 14027448519) (lf 9150666052579048063176))) (node (node (node (lf 581639) (lf 132507192058031) (lf 581639) (lf 581639)) (node (lf 127005875314855) (lf 16912539772) (lf 127005875314855) (lf 127005875314855)) (lf 35738356244535) (lf 119311441764505)) (node (node (lf 46732801122323) (lf 17249018041) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 16644374568) (lf 15906349229) (lf 15906349229)) (lf 111063963566275) (lf 123710025195727)) (node (node (lf 101715631349897) (lf 3326217) (lf 101715631349897) (lf 101715631349897)) (node (lf 31339638464533) (lf 123159530176596) (lf 31339638464533) (lf 31339638464533)) (lf 119311039013001) (lf 57731273252903)) (node (node (lf 53328528777241) (lf 11275378728) (lf 53328528777241) (lf 53328528777241)) (lf 136902151184553) (lf 101553310987325458780586000) (lf 131407411765419))) (node (node (node (lf 630801) (lf 132507192107217) (lf 630801) (lf 630801)) (node (lf 97318121824421) (lf 14228267092) (lf 97318121824421) (lf 97318121824421)) (lf 96111964126363120197550110) (lf 136903761928345)) (node (node (lf 117110136348821) (lf 8255266907) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226795) (lf 102266795671606) (lf 12819226795) (lf 12819226795)) (lf 125907840344261) (lf 15101321425)) (node (node (lf 120407060603027) (lf 3277079) (lf 120407060603027) (lf 120407060603027)) (node (lf 1499191) (lf 125358956118106) (lf 1499191) (lf 1499191)) (lf 129207314784459) (lf 1908841)) (node (node (lf 8265006124671624773776) (lf 14630821978) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 105016045559963) (lf 6107603027) (lf 62129722662957))) (node (node (node (lf 1302673) (lf 9445818464107210014928) (lf 1302673) (lf 1302673)) (node (lf 58827831877675) (lf 2031761) (lf 58827831877675) (lf 58827831877675)) (lf 292768064666533920) (lf 14698586269)) (node (node (lf 87421443301523) (lf 7449862207) (lf 87421443301523) (lf 87421443301523)) (node (lf 97318524526761) (lf 117660227125306) (lf 97318524526761) (lf 97318524526761)) (lf 98531217785703672605851654) (lf 6913040483)) (node (node (lf 12684861595) (lf 3277113) (lf 12684861595) (lf 12684861595)) (node (lf 12819292311) (lf 138553766936676) (lf 12819292311) (lf 12819292311)) (lf 1679563) (lf 136905372803303)) (node (node (lf 55528357437477) (lf 1187975) (lf 55528357437477) (lf 55528357437477)) (lf 68723570860061) (lf 522465940991410196) (lf 139104396091621)))) (node (node (node (node (lf 1089541) (lf 7584210991) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 15033491552) (lf 56627600613411) (lf 56627600613411)) (lf 139101174472885) (lf 48934106603593)) (node (node (lf 1543675923) (lf 7852564565) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 100066832859176) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595545776) (lf 6510338135)) (node (node (lf 3246879176145877762056) (lf 1157563658807279808) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 3691405331) (lf 116561655005256) (lf 3691405331) (lf 3691405331)) (lf 3837319124235667931144) (lf 130307766132901)) (node (node (lf 14966595743) (lf 3285391) (lf 14966595743) (lf 14966595743)) (lf 106115288719513) (lf 14966972619) (lf 9150666052579047833768))) (node (node (node (lf 1630343) (lf 1080995317913796782) (lf 1630343) (lf 1630343)) (node (lf 8486322024707362447494) (lf 11275477032) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 35738356211759) (lf 136903762043081)) (node (node (lf 46732801187861) (lf 141303956185305) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228259887) (lf 105565196386356) (lf 4228259887) (lf 4228259887)) (lf 55531042021443) (lf 122610245099727)) (node (node (lf 7969822186296669536392) (lf 3260685) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4279896855820162596884) (lf 131955623329876) (lf 4279896855820162596884) (lf 4279896855820162596884)) (lf 8560226109437932765320) (lf 61029808136231)) (node (node (lf 87046200935750735069642768) (lf 12214902838) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9150449853405433594024) (lf 123709085573321) (lf 129758144315562))) (node (node (node (lf 1417361) (lf 132507192074417) (lf 1417361) (lf 1417361)) (node (lf 101716705222821) (lf 14630920282) (lf 101716705222821) (lf 101716705222821)) (lf 106115691372719) (lf 9150593986187708924056)) (node (node (lf 7822230220957885309060) (lf 68727664967788) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040583343) (lf 117659958689846) (lf 16040583343) (lf 16040583343)) (lf 8412634141899923931268) (lf 123710025179297)) (node (node (lf 120409073901723) (lf 3178789) (lf 120409073901723) (lf 120409073901723)) (node (lf 279253966913945638) (lf 16644784218) (lf 279253966913945638) (lf 279253966913945638)) (lf 129207314768067) (lf 62129454243913)) (node (node (lf 6644080675) (lf 15301910628) (lf 6644080675) (lf 6644080675)) (lf 855787295844155546) (lf 5839151171) (lf 68726792429613))) (node (node (node (lf 1433735) (lf 9445818464106941382832) (lf 1433735) (lf 1433735)) (node (lf 10994736874783114616866) (lf 98966247473176) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691421881) (lf 16980386005)) (node (node (lf 118208171548823) (lf 67077592039486) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030849705) (lf 126456320278586) (lf 132503030849705) (lf 132503030849705)) (lf 118211393167559) (lf 7181492323)) (node (node (lf 1319069) (lf 3178821) (lf 1319069) (lf 1319069)) (node (lf 35737953558581) (lf 138553901154406) (lf 35737953558581) (lf 35737953558581)) (lf 15906513101) (lf 136904835915945)) (node (node (lf 95119098552483) (lf 12080021511) (lf 95119098552483) (lf 95119098552483)) (lf 68723839311917) (lf 14295802005) (lf 139104396091565))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 8855504637150434525356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229436579) (lf 12483354682) (lf 125906229436579) (lf 125906229436579)) (lf 106115557187765) (lf 52232641470487)) (node (node (lf 927837191354318982) (lf 958515) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129204227498147) (lf 116558433779736) (lf 129204227498147) (lf 129204227498147)) (lf 141300197744825) (lf 16980287645)) (node (node (lf 7895918115861830975622) (lf 141304224751809) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607913) (lf 109964048269376) (lf 132504104607913) (lf 132504104607913)) (lf 7896134315035445444742) (lf 1876069)) (node (node (lf 2214846487) (lf 3195211) (lf 2214846487) (lf 2214846487)) (node (lf 31339772715033) (lf 138554572243056) (lf 31339772715033) (lf 31339772715033)) (lf 5436465223) (lf 136904835899593))) (node (node (node (lf 1122437) (lf 7449927759) (lf 1122437) (lf 1122437)) (node (lf 56628540203047) (lf 15704342535) (lf 56628540203047) (lf 56628540203047)) (lf 7084401006900703232156) (lf 53332287332425)) (node (node (lf 10134659219) (lf 2039991) (lf 10134659219) (lf 10134659219)) (node (lf 12684992683) (lf 117659019165736) (lf 12684992683) (lf 12684992683)) (lf 1597507) (lf 52232909938719)) (node (node (lf 119307817394327) (lf 3219847) (lf 119307817394327) (lf 119307817394327)) (node (lf 33538930286643) (lf 126457259802696) (lf 33538930286643) (lf 33538930286643)) (lf 128107668906183) (lf 127558718357668)) (node (node (lf 14966579351) (lf 1089543) (lf 14966579351) (lf 14966579351)) (lf 106115288703145) (lf 8781650092566125297862) (lf 59930565173291))) (node (node (node (lf 79791760605864921497911300) (lf 62129722695761) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128487) (lf 12482723857) (lf 57727649128487) (lf 57727649128487)) (lf 34638576148527) (lf 123709622493337)) (node (node (lf 117108257235091) (lf 1024123) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468967) (lf 123157382692916) (lf 7449468967) (lf 7449468967)) (lf 112713432342723) (lf 1843297)) (node (node (lf 50031738740763) (lf 3244303) (lf 50031738740763) (lf 50031738740763)) (node (lf 101716973625493) (lf 125358687682646) (lf 101716973625493) (lf 101716973625493)) (lf 58829979623499) (lf 495452590436827174)) (node (node (lf 123708011454623) (lf 13422362629) (lf 123708011454623) (lf 123708011454623)) (lf 34638710399027) (lf 132506252353741) (lf 68726792478821))) (node (node (node (lf 1679517) (lf 141303419347153) (lf 1679517) (lf 1679517)) (node (lf 6789194545579406164104) (lf 15435874321) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 864796144299327646) (lf 122060489179290)) (node (node (lf 47830836387863) (lf 68727262249020) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737416605737) (lf 128655075131446) (lf 35737416605737) (lf 35737416605737)) (lf 56629748359235) (lf 15101272225)) (node (node (lf 1286173) (lf 3195179) (lf 1286173) (lf 1286173)) (node (lf 105015777091735) (lf 131956428636256) (lf 105015777091735) (lf 105015777091735)) (lf 5167996997) (lf 57731139051561)) (node (node (lf 11476967587) (lf 16107044869) (lf 11476967587) (lf 11476967587)) (lf 35738222026797) (lf 46734814781461) (lf 132507057873101)))) (node (node (node (node (lf 1204359) (lf 1957999) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 13422878792) (lf 125906229502117) (lf 125906229502117)) (lf 103916399665325) (lf 396364601467912214)) (node (node (lf 401425) (lf 811091) (lf 401425) (lf 401425)) (node (lf 129205167022243) (lf 125354526933016) (lf 129205167022243) (lf 129205167022243)) (lf 141300197728441) (lf 1135030266031079580)) (node (node (lf 1253401) (lf 141303956250849) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497287824) (lf 123158187999296) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 8486466157489704943750) (lf 4280131071041755430980)) (node (node (lf 4228112407) (lf 3211601) (lf 4228112407) (lf 4228112407)) (lf 35737953443865) (lf 6375989319) (lf 136905372803241))) (node (node (node (lf 73735) (lf 132507192090831) (lf 73735) (lf 73735)) (node (lf 127004935774371) (lf 2031623) (lf 127004935774371) (lf 127004935774371)) (lf 9298010295745849426076) (lf 123709622509781)) (node (node (lf 1220629) (lf 136354878636214) (lf 1220629) (lf 1220629)) (node (lf 15906250925) (lf 126455112319016) (lf 15906250925) (lf 15906250925)) (lf 13356277955) (lf 6376054815)) (node (node (lf 119307817394325) (lf 3178761) (lf 119307817394325) (lf 119307817394325)) (node (lf 33538661834773) (lf 138551887888456) (lf 33538661834773) (lf 33538661834773)) (lf 114912455598217) (lf 61029942616163)) (node (node (lf 35736342749209) (lf 10200743941) (lf 35736342749209) (lf 35736342749209)) (lf 136901614280873) (lf 53331750395977) (lf 131407546245323))) (node (node (node (lf 7379454313395251101828) (lf 508967238012370992) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 3837174991453258285064) (lf 13422362641) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 4228341791) (lf 136904298930377)) (node (node (lf 99516339658901) (lf 1007723) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819243183) (lf 131953475846196) (lf 12819243183) (lf 12819243183)) (lf 125907840311491) (lf 436900846807679008)) (node (node (lf 102815008792731) (lf 3227925) (lf 102815008792731) (lf 102815008792731)) (node (lf 101167217803412) (lf 16644751446) (lf 101167217803412) (lf 101167217803412)) (lf 113813212455107) (lf 131407143297191)) (node (node (lf 123708011454617) (lf 14362001413) (lf 123708011454617) (lf 123708011454617)) (lf 4501275802401721630746) (lf 8855446076609906966672) (lf 68726792478765))) (node (node (node (lf 385041) (lf 141303419314353) (lf 385041) (lf 385041)) (node (lf 8560118009301034123400) (lf 16107044881) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1581121) (lf 15101288605)) (node (node (lf 47832447049751) (lf 16980484285) (lf 47832447049751) (lf 47832447049751)) (node (lf 91882494582086001678942224) (lf 105565599039546) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 56630687883331) (lf 123709622460577)) (node (node (lf 4093878293) (lf 3309873) (lf 4093878293) (lf 4093878293)) (node (lf 12416639127) (lf 128658162139236) (lf 12416639127) (lf 12416639127)) (lf 7315497029) (lf 136904835916005)) (node (node (lf 29139809902627) (lf 16912449541) (lf 29139809902627) (lf 29139809902627)) (lf 33539064504349) (lf 522465940991524884) (lf 130307900350637)))) (node (node (node (node (lf 1597587) (lf 62129856897103) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 14630469639) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 139100906021021) (lf 999917878962077846)) (node (node (lf 1450129) (lf 8389566565) (lf 1450129) (lf 1450129)) (node (lf 1053944579064422562) (lf 16644243480) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 106115288670369) (lf 53332690034775)) (node (node (lf 18143619751945) (lf 1157563659344281824) (lf 18143619751945) (lf 18143619751945)) (node (lf 3557187603) (lf 131954281152576) (lf 3557187603) (lf 3557187603)) (lf 48933703852103) (lf 4280131069392286416932)) (node (node (lf 10805829787) (lf 3260777) (lf 10805829787) (lf 10805829787)) (lf 101717107974297) (lf 14966989007) (lf 9150666052579048063144))) (node (node (node (lf 1122439) (lf 131407411994831) (lf 1122439) (lf 1122439)) (node (lf 6715398561535624495238) (lf 10200743953) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738356244527) (lf 123709622509769)) (node (node (lf 29139004497941) (lf 16712016089) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 138549740404776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1613893) (lf 123710025195679)) (node (node (lf 6789122479188201341064) (lf 3178765) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 2213861519564692815892) (lf 125358553464916) (lf 2213861519564692815892) (lf 2213861519564692815892)) (lf 128107132035209) (lf 61029808365639)) (node (node (lf 53330676293661) (lf 12080021509) (lf 53330676293661) (lf 53330676293661)) (lf 136902151184537) (lf 101553901283135817486237712) (lf 130857723322570))) (node (node (node (lf 630813) (lf 132507192107185) (lf 630813) (lf 630813)) (node (lf 101716168335525) (lf 14362001425) (lf 101716168335525) (lf 101716168335525)) (lf 106115691405495) (lf 8265118743802991411352)) (node (node (lf 6641530511650192507012) (lf 8255266875) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452267) (lf 105565330604086) (lf 16040452267) (lf 16040452267)) (lf 125908377215173) (lf 17248821471)) (node (node (lf 120409073885339) (lf 3277083) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638441930791) (lf 126458467762266) (lf 34638441930791) (lf 34638441930791)) (lf 120410416439491) (lf 62129454243941)) (node (node (lf 8265006124671624741008) (lf 15033171973) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 105015911211163) (lf 5704933443) (lf 68727060930637))) (node (node (node (lf 1433745) (lf 9445818464107210014896) (lf 1433745) (lf 1433745)) (node (lf 58827026554915) (lf 16912449553) (lf 58827026554915) (lf 58827026554915)) (lf 292768064666468384) (lf 16980336845)) (node (node (lf 100615582834835) (lf 8188182622) (lf 100615582834835) (lf 100615582834835)) (node (lf 106114751783085) (lf 119859250413626) (lf 106114751783085) (lf 106114751783085)) (lf 113812943986883) (lf 7181475939)) (node (node (lf 1286299) (lf 3277117) (lf 1286299) (lf 1286299)) (node (lf 12282290327) (lf 128658296356966) (lf 12282290327) (lf 12282290327)) (lf 15906480331) (lf 132506789404873)) (node (node (lf 55528894308389) (lf 10200743943) (lf 55528894308389) (lf 55528894308389)) (lf 35738221977645) (lf 14564368581) (lf 132507057823949)))) (node (node (node (node (lf 73733) (lf 7449960551) (lf 73733) (lf 73733)) (node (lf 30239724216359) (lf 15301640199) (lf 30239724216359) (lf 30239724216359)) (lf 139101174472877) (lf 48934106603545)) (node (node (lf 3422724115) (lf 7852564533) (lf 3422724115) (lf 3422724115)) (node (lf 7315267629) (lf 102265856147496) (lf 7315267629) (lf 7315267629)) (lf 9445602264933595545760) (lf 53332690001951)) (node (node (lf 88520954929301) (lf 1157561459784024256) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959840803) (lf 117661166649416) (lf 3959840803) (lf 3959840803)) (lf 3837319128084159971336) (lf 128108474179749)) (node (node (lf 10671579287) (lf 3309935) (lf 10671579287) (lf 10671579287)) (lf 136902151184567) (lf 16040714443) (lf 9150666052578913616040))) (node (node (node (lf 1122313) (lf 1080995317913600174) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 12080021521) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35738356211743) (lf 119311441666201)) (node (node (lf 83417800140907063963435012) (lf 141303956185273) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449485359) (lf 109963242962996) (lf 7449485359) (lf 7449485359)) (lf 46734412161093) (lf 122610245099679)) (node (node (lf 7969822190145161576584) (lf 3293453) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4279914870218672078868) (lf 16644735060) (lf 4279914870218672078868) (lf 4279914870218672078868)) (lf 8560262138234951729288) (lf 495453140528414790)) (node (node (lf 106113677910173) (lf 12482723845) (lf 106113677910173) (lf 106113677910173)) (lf 9150449853405433594008) (lf 132505178595529) (lf 130857655943338))) (node (node (node (lf 1679505) (lf 141303419363537) (lf 1679505) (lf 1679505)) (node (lf 97318121808009) (lf 15033171985) (lf 97318121808009) (lf 97318121808009)) (lf 106115691372703) (lf 1794139)) (node (node (lf 1237015) (lf 563017031416119356) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 119858981978166) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8412670172895966150788) (lf 123710025113761)) (node (node (lf 120409073868947) (lf 3227941) (lf 120409073868947) (lf 120409073868947)) (node (lf 279253966913945622) (lf 138553095848026) (lf 279253966913945622) (lf 279253966913945622)) (lf 981897982156300482) (lf 62129454243881)) (node (node (lf 2886000675) (lf 15435874309) (lf 2886000675) (lf 2886000675)) (lf 103366643761306) (lf 5839151123) (lf 110016824868412175078228012))) (node (node (node (lf 1695879) (lf 9445818463007429755056) (lf 1695879) (lf 1695879)) (node (lf 10994736881380318609451) (lf 100065759117336) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115691421873) (lf 15101239453)) (node (node (lf 118209782161559) (lf 7382745150) (lf 118209782161559) (lf 118209782161559)) (node (lf 132504104607919) (lf 128655343566906) (lf 132504104607919) (lf 132504104607919)) (lf 127007486189767) (lf 6913024067)) (node (node (lf 12684861589) (lf 3195205) (lf 12684861589) (lf 12684861589)) (node (lf 31339772813353) (lf 131957099724906) (lf 31339772813353) (lf 31339772813353)) (lf 1679557) (lf 128108608430249)) (node (node (lf 99517145063587) (lf 12080701492) (lf 99517145063587) (lf 99517145063587)) (lf 68723839311901) (lf 118761551593620) (lf 139104127590605))))) (node (node (node (node (node (lf 1204357) (lf 9298240007368015970476) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 12885426183) (lf 99517413531813) (lf 99517413531813)) (lf 106115557187757) (lf 47834326425623)) (node (node (lf 1187857) (lf 1007715) (lf 1187857) (lf 1187857)) (node (lf 129205167038635) (lf 117657945423896) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744817) (lf 1135030266031145164)) (node (node (lf 7896026202252887867526) (lf 141304224686305) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7084346957107568115856) (lf 116561118134336) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8486430125394151096454) (lf 59930430971973)) (node (node (lf 4228128799) (lf 3293515) (lf 4228128799) (lf 4228128799)) (node (lf 35737953542185) (lf 16913465468) (lf 35737953542185) (lf 35737953542185)) (lf 6376005711) (lf 136904835899561))) (node (node (node (lf 1220741) (lf 7449927727) (lf 1220741) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 15704580202) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9298023808194401697964) (lf 53332287332377)) (node (node (lf 10403094675) (lf 1892567) (lf 10403094675) (lf 10403094675)) (node (lf 15906218155) (lf 119858042454056) (lf 15906218155) (lf 15906218155)) (lf 4765294659) (lf 6376087631)) (node (node (lf 101715094462601) (lf 3227907) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339638579237) (lf 128656283091016) (lf 31339638579237) (lf 31339638579237)) (lf 128106595147913) (lf 129757741613220)) (node (node (lf 14966841503) (lf 1187845) (lf 14966841503) (lf 14966841503)) (lf 106115288703129) (lf 1712209) (lf 4501501009324950700106))) (node (node (node (lf 110512261243017) (lf 508967238281003088) (lf 110512261243017) (lf 110512261243017)) (node (lf 57728185999399) (lf 12483436602) (lf 57728185999399) (lf 57728185999399)) (lf 34638576148511) (lf 136903762026697)) (node (node (lf 99516339626131) (lf 8389615723) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449600047) (lf 125356405981236) (lf 7449600047) (lf 7449600047)) (lf 117111478853827) (lf 53332622901328)) (node (node (lf 50031738707987) (lf 3260687) (lf 50031738707987) (lf 50031738707987)) (node (lf 103915996881045) (lf 126458199326806) (lf 103915996881045) (lf 103915996881045)) (lf 58829979639883) (lf 16040927463)) (node (node (lf 106113677893785) (lf 13422862408) (lf 106113677893785) (lf 106113677893785)) (lf 4501284810151336230954) (lf 132506252353737) (lf 59930565189709))) (node (node (node (lf 1679533) (lf 141303419347121) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123428) (lf 15436226662) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 864796144299262110) (lf 15101288661)) (node (node (lf 47832447000599) (lf 17249050861) (lf 47832447000599) (lf 47832447000599)) (node (lf 62125695672361) (lf 131953610063926) (lf 62125695672361) (lf 62125695672361)) (lf 47834058006599) (lf 17248821457)) (node (node (lf 4093878299) (lf 3309867) (lf 4093878299) (lf 4093878299)) (node (lf 12819308727) (lf 16644833376) (lf 12819308727) (lf 12819308727)) (lf 7315497035) (lf 62129453998121)) (node (node (lf 11476983971) (lf 16107217008) (lf 11476983971) (lf 11476983971)) (lf 35738222026781) (lf 48933972254741) (lf 132507057873069)))) (node (node (node (node (lf 1335431) (lf 62129856929895) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 14228185172) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 103916399665309) (lf 423386749323493398)) (node (node (lf 663569) (lf 811059) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 126454038577176) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115557105825) (lf 1135026967093543068)) (node (node (lf 18143619768341) (lf 141303956250817) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691421747) (lf 125357211287616) (lf 3691421747) (lf 3691421747)) (lf 1646665) (lf 4280131071041755430948)) (node (node (lf 6375596055) (lf 3342673) (lf 6375596055) (lf 6375596055)) (lf 11511056563710617518104) (lf 7449862223) (lf 132506789159081))) (node (node (node (lf 188423) (lf 132507192090799) (lf 188423) (lf 188423)) (node (lf 100617059377319) (lf 2031751) (lf 100617059377319) (lf 100617059377319)) (lf 9298023808193998979228) (lf 119311441764553)) (node (node (lf 29138736029715) (lf 17249018089) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992677) (lf 128654135607336) (lf 12684992677) (lf 12684992677)) (lf 13624713411) (lf 105784551419033653416149022)) (node (node (lf 101715094446217) (lf 3211529) (lf 101715094446217) (lf 101715094446217)) (node (lf 29140480991253) (lf 117661971955796) (lf 29140480991253) (lf 29140480991253)) (lf 128107668906181) (lf 61029942616135)) (node (node (lf 53328528793625) (lf 10201636888) (lf 53328528793625) (lf 53328528793625)) (lf 136901614280857) (lf 62128917192781) (lf 131407546245291))) (node (node (node (lf 237585) (lf 132507192107241) (lf 237585) (lf 237585)) (node (lf 3837174995301750325256) (lf 13422960712) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 4228309039) (lf 123709622395033)) (node (node (lf 117108525703317) (lf 1007707) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040468655) (lf 16644472884) (lf 16040468655) (lf 16040468655)) (lf 125908377182403) (lf 53332220182560)) (node (node (lf 120407194837147) (lf 3211543) (lf 120407194837147) (lf 120407194837147)) (node (lf 103366241058964) (lf 138552827412566) (lf 103366241058964) (lf 103366241058964)) (lf 129206509478091) (lf 15503777959)) (node (node (lf 7084274890716363292816) (lf 14362386518) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 4501284809600976371738) (lf 8855446076609772716176) (lf 68727060930661))) (node (node (node (lf 647185) (lf 132506789224625) (lf 647185) (lf 647185)) (node (lf 8560118009301034107016) (lf 16107315312) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738356260897) (lf 14698586317)) (node (node (lf 84022336846697872777953286) (lf 140754468831420) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 91882494649641645491191824) (lf 109963645616186) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 56630687948871) (lf 141302345375905)) (node (node (lf 10805813403) (lf 3162419) (lf 10805813403) (lf 10805813403)) (node (lf 105015642742935) (lf 131956697071716) (lf 105015642742935) (lf 105015642742935)) (lf 14027432139) (lf 128108608659657)) (node (node (lf 55528894275619) (lf 16912523388) (lf 55528894275619) (lf 55528894275619)) (lf 68723570860085) (lf 4280040988602572242964) (lf 139104127639757)))) (node (node (node (node (lf 1597603) (lf 62129856897071) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 14630838362) (lf 1368103) (lf 1368103)) (lf 106115557138605) (lf 1777753)) (node (node (lf 1712273) (lf 8389566549) (lf 1712273) (lf 1712273)) (node (lf 1417261) (lf 138548666662936) (lf 1417261) (lf 1417261)) (lf 141300197630113) (lf 6510338139)) (node (node (lf 3246879176145877778452) (lf 1157563659344281792) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 3959873587) (lf 16644571200) (lf 3959873587) (lf 3959873587)) (lf 3837319128084159971396) (lf 4280131071041755185188)) (node (node (lf 10805829783) (lf 3195245) (lf 10805829783) (lf 10805829783)) (lf 136901614297269) (lf 16040730831) (lf 8855486620552901755048))) (node (node (node (lf 1237127) (lf 131407411994799) (lf 1237127) (lf 1237127)) (node (lf 8486285992611741450374) (lf 10201735192) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738356244511) (lf 136904298930391)) (node (node (lf 46731190542357) (lf 16712016057) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 100067638165556) (lf 1433647) (lf 1433647)) (lf 46734143692867) (lf 123710025162959)) (node (node (lf 7969714099905612644488) (lf 3195149) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4279914871868140961828) (lf 126458065109076) (lf 4279914871868140961828) (lf 4279914871868140961828)) (lf 8560262142083443769540) (lf 61029808365607)) (node (node (lf 53330676293657) (lf 12080685108) (lf 53330676293657) (lf 53330676293657)) (lf 136901614182553) (lf 114912858317001) (lf 130857723322538))) (node (node (node (lf 9887797121271134814212) (lf 141303419363561) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104447402149) (lf 14362484822) (lf 128104447402149) (lf 128104447402149)) (lf 106115691405487) (lf 9150593986187843240088)) (node (node (lf 7822122132367603810436) (lf 8255135803) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226791) (lf 109963377180726) (lf 12819226791) (lf 12819226791)) (lf 125908377247941) (lf 15101321377)) (node (node (lf 102815008776339) (lf 3178785) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638441930775) (lf 128657491050586) (lf 34638441930775) (lf 34638441930775)) (lf 129206509461699) (lf 57731273498697)) (node (node (lf 8265006124671490523280) (lf 15033475168) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 104466222637226) (lf 5704933395) (lf 68727060930605))) (node (node (node (lf 1695889) (lf 8892402629997261095088) (lf 1695889) (lf 1695889)) (node (lf 58827831894059) (lf 16912621692) (lf 58827831894059) (lf 58827831894059)) (lf 292768064398032928) (lf 16980336797)) (node (node (lf 118207768879251) (lf 8188182590) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030849709) (lf 123157785346106) (lf 132503030849709) (lf 132503030849709)) (lf 118210990497987) (lf 6778806339)) (node (node (lf 10805813397) (lf 3277119) (lf 10805813397) (lf 10805813397)) (node (lf 855785096552431766) (lf 131956831289446) (lf 855785096552431766) (lf 855785096552431766)) (lf 14027432133) (lf 132506789404841)) (node (node (lf 55528894341157) (lf 10201653272) (lf 55528894341157) (lf 55528894341157)) (lf 35738221977629) (lf 14564368533) (lf 132507057823917)))) (node (node (node (node (lf 172037) (lf 61030076833839) (lf 172037) (lf 172037)) (node (lf 56628003282983) (lf 15301927012) (lf 56628003282983) (lf 56628003282983)) (lf 139101174472861) (lf 53332287348809)) (node (node (lf 5570207763) (lf 7852433461) (lf 5570207763) (lf 5570207763)) (node (lf 7315365933) (lf 105564391079976) (lf 7315365933) (lf 7315365933)) (lf 9445602264933595480224) (lf 6510338127)) (node (node (lf 84122774184073) (lf 3162371) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959840787) (lf 119860189937736) (lf 3959840787) (lf 3959840787)) (lf 3837319128084159954952) (lf 130307497435301)) (node (node (lf 12819095707) (lf 3252619) (lf 12819095707) (lf 12819095707)) (lf 101717107875993) (lf 14966972615) (lf 1925227))) (node (node (node (lf 40134926082057) (lf 1080995317645164718) (lf 40134926082057) (lf 40134926082057)) (node (lf 1384489) (lf 12080783412) (lf 1384489) (lf 1384489)) (lf 4362592311) (lf 136903762043033)) (node (node (lf 83418980732527781374738436) (lf 141303956054201) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3154468903) (lf 116560312827956) (lf 3154468903) (lf 3154468903)) (lf 55531042054213) (lf 1008928926708908190)) (node (node (lf 7969822190145161560200) (lf 3326221) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4279914871868140847124) (lf 138552693194836) (lf 4279914871868140847124) (lf 4279914871868140847124)) (lf 8560262142083443769480) (lf 495453140528414758)) (node (node (lf 123705863954589) (lf 12483338298) (lf 123705863954589) (lf 123705863954589)) (lf 9150418326558640242840) (lf 132506252353743) (lf 1941613))) (node (node (node (lf 1286277) (lf 141303419347177) (lf 1286277) (lf 1286277)) (node (lf 128104984289445) (lf 15033573472) (lf 128104984289445) (lf 128104984289445)) (lf 105015911309487) (lf 14967070923)) (node (node (lf 30238247673875) (lf 68727664967740) (lf 30238247673875) (lf 30238247673875)) (node (lf 1450033) (lf 123157516910646) (lf 1450033) (lf 1450033)) (lf 8412670172896167501956) (lf 141302345490593)) (node (node (lf 837756402579759250) (lf 3162407) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 252231819058266134) (lf 125359358771296) (lf 252231819058266134) (lf 252231819058266134)) (lf 1053955576194228418) (lf 57731273269289)) (node (node (lf 3422871587) (lf 15436128358) (lf 3422871587) (lf 3422871587)) (lf 104466155389082) (lf 6107586627) (lf 110016824881924623227781164))) (node (node (node (lf 1433759) (lf 1007733) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 102264782405656) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744829) (lf 16980385997)) (node (node (lf 100615985488019) (lf 67077592039486) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751766697) (lf 131953878499386) (lf 106114751766697) (lf 106114751766697)) (lf 127008023060679) (lf 6913024035)) (node (node (lf 1286293) (lf 3227973) (lf 1286293) (lf 1286293)) (node (lf 31339772813337) (lf 16644915306) (lf 31339772813337) (lf 31339772813337)) (lf 15906480325) (lf 136905372803301)) (node (node (lf 125905424130211) (lf 12214255623) (lf 125905424130211) (lf 125905424130211)) (lf 68723570810925) (lf 1761367) (lf 139104127590573))))))
set_option maxRecDepth 524288 in
private def p2473151 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x186c63889c498370de462e89ad1146230c64089cc8c071c5c4f48603114a26e460d89b511320dec4f689051381306e61588a5137222c41bc8c5d135a2ffc4e48897113627b44ec890513820e044d88c1b041623a43914c2b985626d444e889913b227b43c3890513620e1c4e04c2b917630e44e48897113627b44ec890112061e143b689e513aa27144ee862518f9180e38b89e90c06229445189b9139a0d5c1bd89c11222329a301c71706f227a462e89ad136a229445188b117fe26e44e689c90c06270448889d50c3232aa301c9cd0c0632924bbc6170c7e312c4e6471793d231744d68717136a32246158885113e22744e489d90c96328c46188a511421e143c389b913ba27144bb89b0994731744d683a3076a0edc4dc89c1136222844ee8ca18442326e21f835a991327a438b89b5191222644f68903120a27544e088a319362732644cc2b13d1320630b8c4a9857322438b8c2a98e31d4c3c28779190125de010801d04421d7c126471798ba26b46388717194225dc6518cac995f10fc62f4cad91020ebc46188a511422ffc3a989b913ba272444d89d90f0e1e144d889c519530884275874092ef0ebc30b88c317fe272430d897699431c5c6388c5d135a328432586511392275444b89ed120a270464dc69b193623e2650c71718ba26b41d78ca113aa240c4f6889719513286638871718ba32844d64c3998ba30e44d64ca1875e22845ff89dd13921a6c44b89ed120231cc4f24c39875e2ffa38bcc7118ba26b41d78ca118721c5c651cc5d135a192c63d89c8994331c462e89ad1942328a655c3af0e2d32866388ca1138224444ea8c5d135a0ebc30b861919532ffc4e44ca198e232846524ca798be2752652cc5d135a328e1d78c4b0e2f2ffc38b4c4b8c961c5a61cc617075e230c45288a117fe26e44ee89c90c3627143c88c4b187132866448c710c07180c64fc43f11f12ffe4d3801b01a22ffc1a58c9d855e0d3264dc43f191125de44d89c50f0a2762229c07108a6251c4cd89769933082c64bc7830e45325621c88f899271fec648c42111dd323e275873c991b082c3c187e10e4516262c38588991717ec1a74c27874a309a4c9c4050691252e4c9892b80e224ac4a54c89914a26e2643c3ef079132162188c5e980722646014c83886223e2640c9dd18ff305c4ec4c7d804600742d8875b0a3d31ee011801f0bd531de256850698bb317463b4c798fea01a263bcc7113d131d641288f498e7204c47a4c7191462732637c69b11f9305e0118021182d31b626a872098d71fe443e4c698fea21f262ac7f918a9319e4098c658de61cf2631c4eb18c31bcc3a04717986e2722388c71111021c5a62fc69b11f1317607389b9114a27a262dc82711ed316616b80848b13162447a4c39804200743a98c3898af1a4c47a4c558ff601a2615cc2b1369314e40988f698731e4461c4c5189aa1c92627c81d0e89313618b835a989708844d84c498d2623e2623c1a708d117ce47c858f11ed17ae2f588830be5311620583d8988715342594c41903223d261fc305094130f620883d898771a8c47c4c39849a26c261bc023003e30ca61ac4d700d130ce2e885ee98630fa446f4c2f8d7615643324c2d8ffe01a2615c021003e0c3c19d4c298d2e23e2613c305094530961d98c23860a09b2610c41d00d1304e4828c12983f008400f833a983b0cec4da4c1b84160d2260cc4e90e79305e3798712982b240c609c8c513d925864cf8960867f227c19d4335866a221419f4c118f02303e26a8540981b1fa44774c0b89de18242c7873c981313843044c078836128a602c41b11dd300e18883ef066d3006187837d06752ffe2fe834b03022ff62be806897f7226c25f871297f31bcc38745f989ae17e41a7841917ef105c0344bf591a62fce2e9889297e31c94391857f0fee01a25f7c7250e4615fc26c4be98b422fa25f6c6f50f821ea25f5c6f50f8a1e9a5f4c2db01092e8644c8ba097cf1bd43d54be58aea0a9c0344be3901e2d825f0c2210e7d2f7e13f83da97772eec4668b6297bb1f043864bdb81da03ac5ecc223044a2e765ce800497af0f543324bd5815a17b25e9c0ad06752f4622c83d8979f039c1ae4bcd84420d6a5e5c0e70c152ef62c087b497772eec1438bbd14be275c4628b69179319d433b8068978f12fc5e2c61b0bd12efe39387210f0e083a5ddcbbf14be275c4628b69178a0f744628b69082a2eea5e2c7bb175210541ee4bbf94be275c5df8173118a2eec5b48ba90f752f063db87bd056615d40344bbf94be275c5e0815d02a22d441eb88c9177e2da45d487b69783275c50d8a5f07ae067c5df87b70f7a15d45e08019177a05542ac8069010a0ac45e1c2d703d12f062ad8bbc977f067c52f8a1b13ae0b6c042859d0f7623144678b6916a205545d44bbd919e2d425ddca5f13ae23144678b6916a2104c2a980689773250c5dbc057124b249449b4bb5901e1cfa48fc91f00092ece2ad87ba976302ec5d7c00500ae247c4d08934975b0a9c1eb4bab8c1213842594ba98fe21fbc0344ba7880a0f625d2c44911ed2e8e3e78ba187f223725cfc4f50aaa12ca5cec0711246268c4a14b9b928601c25ccc31711252e5e25787b4972b0e7c09e4b93819617f25c8c1fd06992e3e06885fc971b082c3924b8b96e22de43aa8b8297132cf45a6861916cd) (ReplayFast.packedGroup 6 0x37a62758de78b62145a5dfc07500b626ac03b805d0fd21edc3da855d002e12bc1478721177e10446f2c8af11dd377e03a80771bbe29cc450883e9bc71a8c3044de18aba1eea6efc80d1972296c36880970126377c6ed8a5e9bbf241c3784ddd8fe6025c04a89010efe21f26edc6971ba7233c47a4dc38d2e23d265cc6d11b861b143718dd3197229ca6ecc20b0ee21c926ebc43911ed375644d8d389ba729cc6e18651146e296c2ec86170d46352a603c09501260ea46034dd18f0221f26e7c6f50e1d37363b88720928b25140384dcb89d618326e4c43111fd371e3b587209b8b039c6a04dc394b6016402e868914be29cc3238631149e295c2ec86951142185c6718a669b8317643054dbf903a23d26dec44911f136ee2ec86950c15349600a815d1a4936e629c8a4e9b6f231c66d4db5918e237a6d9c09301220ebc3258da09b6307ac3874daf9192237a673c8cb19cd30c64658c309b5b07d41264dab84420d7a368cd690da201dc03986c10cce1b0a6d4c03f049936764628097012a36726d3ca6f1b4b1f3c46d4da3907e1ed26d0c0d1027d367e46280950126320c2504d9d90fa366e3df88da9b330fe46cbc89911bd36564878d939ae6292a6c8c093012203f41d1813c9b1f203c6c6c6fb0e79362e1f183369b130c3c19b4d8781960d3a237c46f0d9136161dd80d10781360e44e81f517f134166828a4a9b0307d43894d05812a024c47e88f5086223446824d7f91ea23f4468843107b2291a6bec097012a21ec47388769af7025c04a89010ee621ea698c8cd1a6135e646688f49aef1efc3864d758c4e35ce0db86c89ae302e419d4d6f8de62f826b6c6251ad716c436346d18da235a64518a729acf0c3c4494d658172358e31485ec9ac312fc31485e89abf226c6aec1f5066d356e17484709ab307d43884d578de6224a6aac7e31081354e05685f08da301dc03986d10d8135462e88d389a9312d42f44d1b8ba2338a368c6d114e6294c0488d1b0126352409e8a3714ae18742e886931a9722945e58a429a93295c529869306f2352451f8d4b146e0e8c1db83b5148628ec525830f114232845334d4f83ea0cea6a6c61b1a2d352e6a48d3d147d35262e888a5075e290c51b8d4781ce18743054d43913e18646724d1b94e6294c6a18a3f113e295c68d8a371a8b18746724d1b947e024c04880591356346c07a83a301b204fa68dc0dd0126024403989f31486042c18780a5027e0de41db8a3b06be088468d4d438126024403989f31a8629cc4528109075e04fa6a1c07313e6029408588a514e535062e8860a9a7b187469e4d3f815a345a69ec89f19c934ee17488489a7312fc2f44d37901a21da69ac7c50e1d34ce2e885e89a63204447a4d2f8dea1f043874d2d873a290a695c3171a5317444494d278ba617b2692c55f0cc9348e4518a569a4310e462f4d1f89d6347640e873c9a3722845334d198d3623d268bc5d10bd934562e88d13897e17ba688c0e71a1f22945214d0d914a11aa685c0e71a130c5c1ae4d0788621124682c49f0816291a681c81d0e7d34061c884a299ff10cc1ae4cfd8baa175c5d74cfb815a0d32491c9a312452ee65dc807099f313843064cf781ce0d7a67ac5b1108d1eae187835c8acf1eac3d485670a9533ce4668cf1903a1c5a677c0b5067130ce05c8c3299db0f8c2394935926a015a675c1f517f533a61f088de99cf0fbc46f4ce58ba2248605c85ec923f248448f4ce389d61822670c3f911bd337e05c833899bb1f144ce4cdb8f86236a4cec4bf0e1920a60388829129226444ce4cd9887223ea66bc0b903ea0e2c19d4cd58dea334e3e2870c885312bc2b884dc884f10a4031842699a3242466786831841333e477868518a9333637986f516f220ac5bf4ccb918a237a634c5c518d133261cc823304d9308620f8c20998f15ec2bb8720998b19fc61688ef0d023082661c5730ab933062c080690d02202265fc57d09b132f65af8637168932ee2be84dc994f329c65d8aa10ec62c8a65dc7670ec22aaa65cc093012e295c52f86370de132de5a28755168d329e6538b6e996b32ac659c7ff179132c63a980290056271c3b2872513b532b665587fb179132ae477841d1791329e5948765156132966518b250eca2ab2651c7570eb22a82644c1970346127a640c3b1039a04f263fc64f0de131f620d834a98e305ec62a4c4b860a126a61cc2d904d930ae4678c9e983b21f460dc2cf10e53056114826a9827234447c4bff8f7e1c824e8c80d11e926c62248c5e92ef0abc0344717887e23da301cc5d135a269c00d89e90c0626c438b88a51372234446288cf119a26f44f689d113c225dc4da837b1382102c4778677175126c6301888b10fe27a462e89ad0042007c38b88d1118a23344de89ed13c230744bbc9a700360ebc20888ef069605fc5d447178c0627a460989c1182a275445288a3114226e44e689dd118a10fc34d89ed1202279440988fc8c0727a462e89ad0e2e0de43018977114a26e460d88c317fe26d444e837d13b21e1c4d84bff91861d4c45089dd114627344408bff1392226c4ec877f0f0a27944e28813191d306e45089dd1146273444186170ca619444e289d509d61a6c304497786f2306c3a988a5114226e44ee8977136a0df44d8878718fd25de45189cd18ba26b44bb8023003e2ffc4e485d10bde)) (q (ReplayFast.packedGroup 6 0x29c0b880d89ce7079410a4e71808e04d2737ce511142243c4828911166e2cec59f8e6b166539b60f383d69cd7204c4f84e6986fe0d7a733c0470ca604f2732c8c911b5398e0738a849cbb3974730cb3711422cf272fc2a307ad397672e8b3b121e2cf272ece51167a204c4828911167e27c45994e5b84461bfc39f4e599c920f6272bc28d07ad395626487209ca7101424e4e519c9a2cf2727c1e7047939364518b2e9c97229459e4e49832a05bc0e84e47838a056c0d44e419c821cf2722c5570965390e2ec8b309c8322343064e3f9226171c43d4e3d8fca1ed271dc20b132538e626987209c6f085c06e83769c6b0f7c1eb8173178131e603889411259200e3fb8c789003200403388029c671bcc409873e9c631d8c69d4e2f862e11241e44e2d974a23dc715c43915a938a60328063100911964418e2288c7119403f84629c4f1144712c6ad11f1388e07386230c19388644588f69c3f2aa45b28af705d210e42384e1d8a0a164c2d088769c370b541484e198d0a1a0c0344e178cfe1a040344e1580ca019c2124e138b62203c3ad87c3108d384630c8d329c1f0d341a4817d01ad383637d88929c172bf41f48b1297df2fbc704c02b0e49381e2bd85c8933b1bcc4ce4e058df61cfa701c43306b538060f5824c9bff07fc3914dfd913617a26f8c3171799146e25f803f0a35316601c8c589b73235c4494d9f804e00ac2fe4d9d95e22bbc57b8af50c4a174c69c4d958efe1ca26c9c311061e2b4a6bfc89f113a2cd26b4c7570e19343e2ec88929a0b1bcc37a8b74981f07d438749419342250253bc3111125299e257855e949f13ac525c6950c1122ee056811880ef0164539407580e203bc4a3899b12a501ce188833680bb0374306405b84421d0a02ccd691142016402d866b14be0174039807500ee20fc45d88eb11ce2284533805d14de204c02d80590cd6297c6b4869b1afe198c3da48bb9142299c02e8a6f1026016c02c866b14be35a434d8d051ad22284533805900b619ac52f805d0d3629bc4098d0f11f901ce5378a6714d6203c4668d1880bb016c02c867114a624046b4866b14be18644508a6714961a6c3c58d1b149d016602e8a6f00b601643338a5f14ee35a44508a6700e6185c3258a37181e230445d869b1b3e364a607ca770d36365404b809510fa3674607889514c535ae1878bce80e70174537805b1ad2228402c866714be01cc3bf8a6714ee025c04a8c0f10ee344640689f0981f1f845358087903a27c2039ca770bfe298c0438a670de6303c52784eb00e61cf2607c78b181d291e4638db293e3231468c49a7918a236a043ca670ea61d5c0434073901a23145318895012e02540398d9b10ed01ce40688c514c6225404b80951b3622bc43c405d9142299c40988a114ce35a40398a4f09d6016402d866714be34442ff89a700b901ce6b488a114ce29dc02c8d1100e617fc4d38dfd14c61bcc3e789f11ad612d438649f19142299c3798d6900b234442ff873d134f299c3a9875b010f303c527405d93e2024c0488087134e1d0c39e888d0dfa1bcc5318a47149e187c2d88d4b00ba183434c8a3701ba2f6c6f8813c9ad7025c04884e109d636e2039c881112a298c5238a4f09d601ca688c0591ad222845338647149e13ac3ad8d11111a204c39e4d119142299c02c8647149e1d6c6b484eb00b6199c52f85b10c9628dc30b805d8a3a183408886ce80b329dc6b488a114ce1b4404b809300b2017452986910ba235ac37886170ca2193451b8a4f09d634443064d6b912e35a445085ff012e02444f980770dc6243453788c51bfe293c6b587850a8214fc264850c9bff22845338a6f118a225c6b485d109d6186c3ad8c6714c617a446d84b50f7e22bc3904dfd8c8e291a6fdc8971b492f1e2e88bc69bf3226c4ce4df787d223826fac89711b537ce34d8d309be30e8c5214d699ad2295a6f7c1b708e537b64688ba49bbf07d46004db38f8a236a6bec8c51b3135ee37987591b0135ae6d28a629aab233447b4d2d87c6357a65cc3b10931016e36880970126016402e8cb900b61a243478ddf14e5016e02d8a72981f025c04889f300ee14fc2a084c70a19292e04b809500ea01dc6be8d5510f9016e6078d6b00b619ec5258a5e9a0f025404984311a0e34b42504c07812e025440688791af61f8c533881d14d5292e52d8a631b66301c5254d07812a024c6834c07980e28fc44e88cf114a228c4508a4314ae299c6f5c30f0bb2355a6d9ca5b0d2e233c47c8d0f887e343a6b5cd6b1a45369e3aa8c669ad7303c33d8a5f120a292c52d88cf195e343a6a5c61f1ad5303e36880971972024c02c805d0d1a1bc402d8a5b14e629dc4648a63112a24346d3405b9ad2016a5dfc80d11ed01ce3ad873c80b732e402c805d177e29dc3478a5b1192295c2ec86a300e6237c1f0805a80e722645398a3f1b6628dc0398a4f148f1e1460740738c46352a02dc6d1012e32e4049805900ba2efc34686f100b6292c4888a7280b7295c52d86a30da2025c65c809300b201745df868d0de211b452d8a77119201d4039805b00b201dc02e88f911ea327c2188439101a290c52383d707b205840098015052215743da87e1114a245a5dfcbbf14e5303e04b8091181d376e4098dda9bbf240c3784ddd8d4634c25dfca5b1146295c3518ddf177e29ac6ee8d3114dd) (ReplayFast.packedGroup 6 0x27f64e58a0493f3270c50049f7937627f24f7c9ef13f127ce4eb89f6935727ac4f949a393c6268a4d0c9c71341267e4db899e933726bc4cd499793be265a4cac9db132926464d98990930f26fc4c3498593a626124bcc455188902564d58978806b009401a4085805239ca026c2c90129012e012804c809300940244045804a012a00ec089003901060448040805b0224022401d805a0072020c02d00810116016804480230044042400f801e0212006c00d0109006651580189413284c00c4a05941e0062500ca09003127f6500801893f328cc00c49f7943600624f9ca2f0031268e51380189343283400c499f93fa00624cdc9f70031265e5118018932b287c00c499193f200624c3ca050031261650b801892f327cc00c407b80f6006203cc079003100ee01d8018807300e400c4035806a006203ec07d003100de01b801880af25e402b400592f20012499c979126501c64c8807092df26444c3493b933624ea494c99b125125964cd8994924f267c493495d933e25724a8c99f12a125364cf894c9263267c498495f9346265a4a4c9a31309251e4d1896486432684190493f9342257a190c96f064101c64a480709277251c0384057927e015a49cc93900ad24a649d8056800b24a40024927924e0012771c58100d117e601585f8933b1d5c4ce4ee1912e345a5edc02f17b52f660188bd898e3024c6384e1d80763872656c90919592e8e44a8ba2816b226405a4edf91323a5273cc8d11361313e37d8c4e9ccf0edc73c4e338eaa38ca6c1c3b71ccd16ce44c8ce685e31d646c140f1805e03c2177c08d05dd0bb604682ec85d7023417841b9811606e20ddc08b037502fe00f80be83f302341754021804207e2077c02f01dd089e018822689e300cc27844f3806613ca261c0230985010e04785b2803b00740214041803a01022dac08f0b69011600e8044817b007c05e4edd918a2e825f5c8c717d539ce1518e729db7241473d4ed78752264a04ac0951dad38ee1d28e3a9c0f025c7034d918c7e364263bc03b18ed32fe0158cbe997700ac65d450d80761432282c03b0a09142601d85088a1700ec28545078076141a026c0350099173e04b85ce8b93025c2e445cd812e17322e5c0970b95035601380d481af009c06b40d9804e0362184c09506110c1e04a8306861b025418641cf8126073a0eac09303a9012601a804883af024c0eb404b806a012a0e8c09303a12fa601d8be8820700dc0814105806e0412084c0370211041e01b8106847700e411d4235807208d2085c0370215136601584d881b7009c06d430b812a0c2a0e9c09303a508e601c8238847b00e411e4237807208da26ec02b09b9136e01584da89bf00ac26f421580520852108c0290421084e0148212841f00a41074e498126392273ac0271ce9299e2b88a66885300ac2144ed983fa081c1484ed785420c2a76ac1b7071211ca769c1810d22019c2174e4f9c9e2cf2761c9091d853b46023813c9d9f23146424ecd8ab21eea764c5b70a71393e7278a0f14a6115c22a843113960ecc45088a3165e3b24182890f0f1a230c7618b3f1d9a2ccc328864d009609b413781e304793b364628c5e9d933b245998ecd118a233c59f866b16613b364508b371c9e2cec4098ecb886223da764cb3b1c9e10c44508b371026228c6378b2e9d8f13ac7454ec58fc623ba761c40b18e2128a760c1c709453afe2d1859510f53af643a859710f93aee2ac88350f693ae65e58a849d6f011c29f4eb58ab21692737c4311cc3231447b4e4f9c9e2c6c7308e6f0ea6294c4e5875b0eae2cec59e8b35060a0ecc487849b0812101c0348803198e21f2759c047027d3ac635188f49d5f1a8c5984ead84121c8a4a1c16f093924de4628e95104201c44a189a3126e236c3e687cb00ad3aae26484b29d53134c3944ea78fd61ed42b887209d4b05d41ec4ea383420f62638cc7111dd3a863f287e700d13a7e14383d6928325040384e9d8a9e1ed274dc2a7052139be7378b3c9d3315f43934d8d89d6363274bc1ab0d9d3a5620088de9d270b1c162835a9d231144747c6a111f102d605a840106713a360f283d6927b015c4c8893c9d171a8c742c5d90c113a064638e7f8f862372737ca5313960ecc4518e6f1cfe2cfc7408e8516760c1424d84a10812101c0348305165e0ecc4618e87101a27c43728b329d131bb443e4e8790ea15ec43d4e8591462cbc4e58a53076639bc73f8b3f11422cdc4098e4b15b23a0446186171c9e2c6c27589f11666194454280e71c813a0e0cd84a09d03228c5978e4f16361e1c3bd878d166a2cdc59d8c6789d6319a734c30f01ce39a273fc40b11de126c24e82ad0b0205ec0344e7d8d2e34c272ec1cb093d396646288dc9247248c0024e4f9c9e0ecc59e4e51829a0f62492c2eb00ae24944b5497f933e25fa727ce511cba393c3c48e7d1cfe0c1459d8b3d14a6230c450864d166e39645994e7f9c9e39f43c48e5d14a6272c24d84a10812101c03484d3167a230c32687210e4a39240e887eb03fe0f7c03f82909c9f393c59e497d931a268c4be4e4f9cfa39747258e51141e294c4e588a10f22230c59b864d1666393c1828b3b1cb3204c4f88b3f0816396424e4e4f893612842028409080e39240e883df00fe39cc72782669cfb397473c8b3c9cf7102c4774e798f2239de32988c29ceb))) (q (q (ReplayFast.packedGroup 6 0x3efe3b587229f7b19c459e4fbb9a622e0a529c00514a63da47dcc69b1f6f228c5a74fb591462d3c7d9ce791ec5294e3388aa314a61a6c7264a539396294c7d98b35196a32545834fb39396294c0fa8a27160e32b459d87631a5e2ce40c2c6750cee06127c6cba911dd34e669c8abc800b00147c68b669f6312d42f84faf902237b27d6c76d0efe3e6e5b0881316c900167cd80048bcb22342f287129f373e6c7d44fab902637b27d4c8d10786228c4558f1e9f4f174c4904fa5961e1db45884fa38b6218ac3634fa181fa04e2490c62712413e7e2f089269f3b325454f4f9b8d2e228c5ad4f9994ca28845dc4f978d2e2d6a7cac21f04362e722d6c5ad0d8d3e4e39287210562083a7c8ccc70b913e3e5598f7717053e3645180049ea71a5c6394cc3998638627a8c2211a05330e3ff88ef055e0a9439387b70f76133c2ce8cc2800b234479c80051ea63d446de8aeb1f0322945c34f63914a2baa7a8c8d11e723d447b18f8511a23e047c5cdbf16fd3e0646883c31f022de27c1c5a70d8d3e064548f1e9ec72d9c47a8f81101a36fc7b18b7e9f0323d44068f6316f21dac7c08b830ede20445938d6d16f93e0659c8d3116753d8e3f487b511de15cc7c14f519e7223447a88f3911a23d8c7c04f89896a07ac3924f819f0a3ce44688f811b7e36f47c3c8a515c93e163f488ef0e4215f47c1c1810d113e0679c88d1114236f47bfc8a515c53d8e3c28f7b1ec53df62e886089ef73dec599861b16413dee30c861f16353d8e3b6877f1ec62d646398b549ec71db43bf8f6316ca31cc5b04f638bb21e143bf8f630c1213ac6398b289ec71db43bf8b371eea35b45bb4f539e7223447a98f631ed13de63bf87229ec73ce47b14f7785d20e1c2384f758eda1e145924f73876a230a7b7c37d17993db6224835c9ea72e1c79c8f529ed7133c2594f5391a20f0c47c843911ea3c7c58b8f6b103a3c4e4548b78800b3ce446880051ea62dc2002c3c3000a3c4c5c38b4d159e23447b68f6f16b53dc6226844b17713dbe1888d0e9edb2acc5138b170dea3dae4f58a731e8a2dfa789cf3911a23c4c7a84f4b914a2b6a789c8d11e263d2a7b4c8a51b7a2baa7b1c8a511a223e46de88f51ec620747afc8a115c53c4e2ec88d11ebe23447898c5f1ecf11247ac4f65828e2eba789c8d118be0c442ec88d111261bcc78988a116f53d8e2248f0f1ec62b92789c6f511a222941e184491e7e3c4c7b1c9bb14863d127b0c08f01161b327afcb6913ae297c5548ac5144e0c445868f4516c63d7637a88929e8b1a143418185975230844774005800a10c40c24d9d96be2d1434a8b5289e7296c008800d001e26120c2cf391e7a23e2002cf451e72001457c8af315e22bdc30c8af50ba63cf45228a030c12182c36386c911f223d42c28185058e24ac4c1898f1b3a17a4279850f0982204c2da44f395e22bd42e98d9d0bd2143c25d84f2800b234479c80051eb736f47acc8a5156d001679c80051b7a3d5e4528ad8800b3ce40028f529eab25444a24f539b7a3d364528ae0800b3ce47a680051b7a3d0e4528a9a800b3ce40028f431ea322946de8ada9e8718647a840059e723d0c0028f519b7a3d3e4528ade800b174c304860b0d8e180c2c285d31e9e1be437b86f3006617a468b84bf016600127a7c5d314ed0016279800513053d0e0fa8a5514222d0c5138b091b7a23e456d844d08960e747a14f4d9e723d2e6de8f49914a2b727a3c4c10bd13d165c48f391e7a2cf45b38ab316e22d6c5678b01144e2c5c18881f514e228b478f8f4506f20e6c6b88a9492af255c0dc4f45944e07d447c844d08963d0e7a1838b0ba61b1c3648589127625640dc81690bd93d0e36481ab093a3d061f080729e7f3cf47154a2787c6289a79ec8d1119e2bd279dc8d11c553ce679b8b510d462d0a79bc6970d362d0279ac2810f713cce2ca859f0a7d3cc621983e908e13cbe1468e348b5716bc2d58bb89e5b14a429788769e57034c20c834a9e53039c3074f2795ca1f145704f2583360742791c80300d2135c3934f2185aa0b640f44f1f95d236f45804f1d851a3a843db4f1b9d421ed278cc0830b361ef450d828e9e2f232c4638afc9e2b06940844f1395fa36f45724f118c462f2a785c59f0a19340e37d8d029c5738ac7854f0f8872112456a4e2b91f236f47154f0d9b7a2b9c6988ae499a734146694f0b95da327c5694f098dea1c3277ccef916fa1f145b74e0980523822783c5a3107e3c1603f86c09e0700a4013834c9e0301f403c86c09dff215c42f87b4820b06940824efd96ce2a543158b2a97c72f8c5b140918ec62dc2025c09100953bee77d8a9b070629e277dc38d070229f277cc7c30f9e2db277bc9eb14e601a277acae1198a2ada779ca8901ce2b72778c17f0bf928ce368866f14653bbe46488cb15e93bb618482ad1dd70a843db4ee9895e132c7724a2f802628ba773cb67169a188454a46078c0e0d7a772c7b51436202a770c727142f079450b4e7394f60e8c55b4cc583ea300a622cae107462a32519c65f0ce6286c0344a2f819628ae1a6834b055e0842513c311070e3572511c433070211c250fc55b0965286e3da82a70f79285e151820e94270c5c21983811799283e3108bca83e707cc5fc499d91362672506c6191dc128264858cc4940b186c68d401993ce0062500c9cf1411) (ReplayFast.packedGroup 6 0x410e2ed86089f7316cc7dc504191463ce22d5c08f0b5540f64508f7ea05f228c5084fd3914a2b9a7dccef7000a3ee455a8fd3120a40fc54f4fb99dee0014817903d16323ee481fc439182540f67dc890f170a23446de88f515d6204c4548b7aa05f2414480902ea07723447d25037930213c2817d037205e1a6c81ccf7711462c22817c8d1078623e447a8e2b087240ba81bc8d1162a10e462f8ff69ed323447b45035871633bc1f58bb69eef10e41f18f76a067164c2e65031914a3c3a817c81311522c42816c7e10e413bde2d98ef6a0571c9c813ca170f75403650b8722a01302ec68b4fef8ed61fcc3914f1f96fe1bd45b84ef796ce234400283c31dee23e447a8439170e409c78f41b9837224ec4ac4ef79dee2e1c7cbc6970ce22d6a77bcb67000a3bdc7cb88d111ea23e421c8dbd170e409c5744fdb87c60f2277bc8d1000a0f0c77b8f1f15663f6c59e838b0d3e1a841888627017240245c389e9145a2ba42248ded14d62c5c4848b83103640345cd4fdb967a1a6c34f86a1170e2ba45a6844906fa37b47ed83e31fde2c5a814c7e90e4d33be18883ed19dd4036490900d06753bde0028ef711a223d447c8439170e409e58b89091706204c7895009811e022c3674957889a112c5cd45a98b52139c28e4005a01200144628957204d07ce3ed81f29edb0c5c7b64def887237ba4abc9571eb5409e8048acea04b15bc2e44def87d237ba51fca3f001a0044007899e92af400c562418b9ec2298c364894102d2255a050c18b0142052228cc5a909ce146234cc1910d322e6a811c6f30eb21c4a810c00f1321407600789aa9ff71a6c7fd901ca03f228c56d501d9dee2ba2077c8a314a9028e3078609014603ba80dc7cf17f140665db8a631735405e181887ca02b20745bc5013914a29020f6c1ed175d40460c386c8a01f02ec19e500d83da3fc2805c5d7016617b2804c5b30009401e3558c74a00b1f6c3ec8bae9fff229453e4ffb91463d2a531c69f14c53d9e4a08ffb173500160028ac5159e3d9c4688ffea0071a6c4518ac0a0032b344098ac89fff228c62f8ac0996732cc4774ffb926a12e44914a538df21bdc4914005800a294c5b488d115523fec586843907c60e1c5b38a2700e62d7c0f588f71f5a1c8c3f487f311422f8c5b24ffd903a2d8a7fdca5f13ae32d45af81f5195a32ac0c28b650f7e2d8c3b18dce9f6b2d944088b6294a7294c7da4ff9887229aa7fac9211fe317542eb89229fcb079c1474fb59f6a2e1a7f1c8d118bd295e2248f6294a7294c00288d114ad3b56498821b003a0932535c3e31da9295e52b8a6b1565364634d8d4094d729ac1bc8a5706fa0e1c58b8d9115d223e477bc69b1e8136462188a7313d636446554a6b94ae29ac77b8ab29f97022404682509def3f94218844d0892112c53989eb1fc63f2c47a8ef7103232b45c14ef79fc629c451689411dee2ba27e5cae914e228b434f89411def29c453989eb13d20c447e583eb00e60cec49a83e10172158c54a839b093a126c0e38ef7055a32aa7f7ca7313d6229c6568b7910262e0a7f2cfe311f223dc62f869f0d423f927f3c4bf0eca17a44468bfa9fcb2d345388a2d06220cec05980b91eaa3f5a162c2bd058a092a7f1c1f513d629cc65a8b7094d7295c5358b168973175425c85e894d7295c53586a10d3e1a6c21c88f71f9a0f8c76a8fdb86220ce40598a2d14e23d561ae8e931eaa03c27ebc8ab15d13f365748f4191562d32535c8f908722c5a531c5890d8d295e7e68a6b06fa0e1c1c58d2314c61a6c52b8fe11fce3f6c6cacf411955298e7eb8fcd1b2a0df47ed8fe31e82298a7f1c8ef083a3fba7edc37d03ea3f9a6cac38b06fa365447a869b14ae3f9c0fa8f409b2323b45e482ad0935295e5218a371b22295a7a0c7bf0cee3f6c38786f51fda2ea47c34d9591de107402c8bc9000e002400588a31a322802691c8a515a929ae7e68fe514d63d046ca869b1fc6348c7f08677195a2ea47fb88111fd3228c5a44d959b2a3f5e68388f89b2b3f5c6ca4fdf83561b227ebc8f9086236f47f84f419fca01647e68a6b1b2a01cc1f18fd69b2b3d044774a6b83d607d45358a6311de107402c8bc90056276c3948d950eda279c40989de94d707d47d2805914d63fd46598ff50cee31547f44a6b83ea07ac1e188ef0cee10947ef8b0f14d61c8a7f9c81316213f7e479869b11de0aac1f081f5101a3f7c7f98d5b1fef228c5a54ff38efe21d27d2c3c3180f22947154a6b961e3e943bf88131629298e7fa8ff314c6301c3f48a6f102229aa7fac9db0fd21fcc4f1881113cd3fce33b8cb5195a3fa65d48b6f10222db27f2c8f50d363fa447b8ded08623f946838fe31fe30c44039833b07c202e47f5849b055a3fbe5e48fed914a26ea7f5c3b5073a29f27f4cfcd03ea23dc6f68fe51a0e3f9e4528fd89fcb22947164fe391de107402c8bc91fc3228c4e74fdf91462d121f5c3eb03e201ca7edc7630eb23f6c6568fdd9142277a7edc8a116ed3f6657089bb19693f5e3df867713862f245d48c550ffe2c4c58a8b0f0dea07d43b1870e9fab175438088929f9b3f347e9c69b1fa3228c5524fcf850a1eda7e6c8f51f3a26cc51d8cad156220440c28aae9f970c441f68fc981760ce2529c8d1000a294c7de8b869f8f066c24f4fc58022003401c4fc38fc23efa7e0c7ed0e4d)) (q (ReplayFast.packedGroup 6 0x1fac03450a9875e429e068834aa14b01940318808a1471e2c2a050a189d6388a84fc4ed09de2e7284ec421084601a25fec8ef0842108c5fe497791de1c8c0c08976a1371bec84cc4eb212f1d7c3a0446589d61192801c5d10c3a400a84ac5c70a7d424e256850ca1230fe419b508f82ea0f72846c3d907be0a94217508b87b20a941ef5083857e077413c508187b20f741698e9aa0e3082c391506f8ec63c22697c89d1a5d4166387903b911e0cda81cc20b0fda1fac1a4834d02fa01a252fca5f001e00344f950318df20c4c4494fe9912a0ffc3ed88dc80871bcc3aa881300861cf27ecc0332061010e462881311ea16347f4803311ee3f640c887550de61f3c44a9081108e2504495898b13061c342c684a70ad213c434d8042a0632edc7b44fe990261d5437987cf112a211c288870c9fb30b0c7194fd1913e0fbc19c4f8f874e264a081c19d02053da62c68f4983222e6a6cac35d05860d7a68ac5db09c61832057c0af062a0ce261ac5fd030230d25fbcf2b17ed344e3c480470a792ed637d8bb49a0f003c008803694e7073409f4a578d4e31d204bc6231699024e2d981ed000a29cc52b84390622344c1f080931e92194404b90471501025e32883e1121a341c04b9047135d024e2248fd9089241fc7ab9031121a024c6684d13887211247e88f490c2e194431b864d1a2a2a045848b05017217446ca8d13161d36564868d949a2b193431b86510c2e24342188d071ed23e3c4ed89af139e34544e34f8f921a3e3a7a4d031121a2284049844911a20c4445289bb15c632b483e8f4915ca174c7064fd98c863d5a7e8c67b1ead3e8626b8dc69f3b1a9c47a4f8f8dca127c1818e1699df1a8c5a24a738872112421881ed0622001467789eb14e62e1c58b809715d2241c8388a9501720e2c7b4906e9eef0aac0c0842c9ed3241c6cac7f311dd33be21c81ed13d629cc5c38b3d19a22c5a66bc30310f1307e4099080947707344fd41ed8b6607b24fdc39b1f4107b600289fb03da2ad451d866b154e1a8c7e84a3b9562234451d8f9c94b70e2466f4a3b920626cc51d907d1f1d12f62e88aa283db27ec0028cef03da12f452d866b183e40e2653ce0d1625307e3518f771615296e3358b590d463fda0f6c1ed14b62e12537c523095a136a52dc8d1114a22845758b7b1297112462941ed86221b14537894b0ca2190c31b864d1ed2329c0f68cbd150e335c59741ed9ed2252c32686430ca2185c48886a314b607b41c5837d151a26bc54481f51b2907b68418311183e23446978a1d14c22a3459a81ed16453da64a58637122242247b483531fb23ebc5a44fd98d46296c7ec4f69929618dc7a5870512221a8c52d88a51ed1252e48888a52076422c82c8ded102224440498fe91fc241f2357c94b0d5d422e04989bb15c241f43b18d2f15c9416604986a320b21a8c6f688112107420c3358b56a107274c83e50598cd62b7281dd089122222940498fd90d463fa44088ded203d3f6638289e3102237b47b4cfd915b929be48889e714de41f45be88d1114a2b9c22488a116ee207447b4cef93f63da481d44bd970a3ddc58c41ed807e174405c838b0622224c2f78119067633bc1f584bd095603840f64fed8c4641627b4c9fb000a3da47f690829a5f07d46974fed9222234447c8dbd1a0e3fb483e4d1581723452841c8d12105422648880590da1421e4688dbd15c1421647a8d3110262dd2704c9110c9a024c3c28e090d022822841c8a51e1927ee4fd8ab2a0fb1a0483e4f8f9a622aba4fdc9fb1f1d4206047808d1099112e468844b20d930b63fe8c2c9f973f2c0fa8a60a0e307341cd849c94b719ac52d49e38da22d5c4f18cb48da341c43f4802900561c9a049c6d1012541fe33d89ca93f727ec0028b8313d629cc5c3868120fe2dc404881f520fa34bc5bf507f8d0229cc4f58a089a3b1bec68e507d9f1a025e20e8e168127024c04b86f093a719ac4e9507b806600bc3065079928224b400e507784a2093415c82eea0eb015c4c7500f86220fb4807507389821f446ac5071981a107c5044bdd8dea2f72837cd4f16e141ae0e2849e93f700144fd8f8ea0d312f42f44f8f962e10e47c74c9591a2325458a5053870e2c5a801c0b90bdd3e3e58b83e31f1d27ee4858b86800b001470f8ac520a627ec801890f20ad4166275873d111a18227adc38d1bdd27ee82c8e1f11a228f44fd89b5158a2b347ad86a10d3e41ac834906d903623da835c69f0d42234451e89fb136a112c834c94120c2419e831893520cb1f5446d506387e6237a7adce1f1eb6414a830c3f120bf1f5c46e4f5b91a23d6a087cd41021e345a82ec80d1cc1416e127824d05360bba82cce1f158a00145689053120a400c82bd03f157541561c681b708ed414e70f8acea0a31bfc10d873ea01b1fa43b7900d0f6d413e257857109b541363b78c6c9d3313ac28b45af9d3241322b6c5af0ada211a826c7270e46215c3c08b9709b1412e2e985e89f73138c8214ef7836a1b2270fc0051dee3ee45548e1f16d2412c4878b0d11a20e1c1f788dd0f7e289c6018b5f03d63de2825cfb9000a3bdc70f8b6911a22d9482588f710222d8c40683ef11a223743df87cf16be1edc7d6900ca0973bdc7dc84491e9d387e55483c3120a240458683e3070e387a824c7230e4e1e1426c50478716337a822c4d50bf9) (ReplayFast.packedGroup 6 0x4d24e9c8b913a5367e275822110261d0a6acc2e91a8b16c442643f593761a6400d89af061e01844e1837b00be009c012835d01ba1dec09b41f187ea07c419b4d1587ea0cdc14d847093530f841ec477b8356074c0cc819500c2270c4dd837b00160024003847313520f843bd4cff919e1a5c64f4ced8c6617f2658c30f06f633fa539c8d31125279e2c6873c8d33001c00580090d32280445189aa93b70b443db49d785b611a234cc9d300c2270c4dd843f00160024003801b135e17fc3288699076e2644187837b06b6273e1108fdc93970fe4238443d861e0dec21e80ed06b9271e44f83f71f9126fe35584e70c1126a61bd843319d926964088d548ef70f644c34699804e0094003843b827604fc057c1970215027e25d89268037001c0058009135626ec187806113860dec0058009000e027c4f7802b003627f2015c3f91132337a00dc9bb00c2270c3bd843d0876001c004800b013e27bc1fc88990056275c1bd8d9f21fe185c32389cf138e039c18789a9134a006c057833706be34540ec89230d322e6c2738f288ef701844e180070012002c04f89ef07f200ac4eb81b713760dec239409f80160024003809f21f916a616a83de813f00ac4eb89bb00160024003862101ce027c4fe86711b76261204fc9bb01ce188403089c3036e0dec05c81168057228c4e7802b20fe187405c889f21d100ae4dd830f00c2270c1bd800b0012001c4f7889907f200ac321809e8057001c004800b13de226445189cf0056009c6a290e0813f337c4e540619376002c0048007005226fc4f58ed7133e0c3c03089ef013e41fc3358985119e174c844409f800e0024005806113de27ac4dd802b004e027c87c899b0bfa275c0058009000e1dec4e5409f93ae027c7f0418b81720cfa04fc617013e26bc32586532202272a04fc69b0016002400380e70dee27f43388dc1130901860048007001626fc4f589bb00c227f40048007001600a476b899f218e367c325899b06fe275c31889cf0d36191c4e38617061e062c4c88cb1007e1a6c07389a9134a006c08c80e306be36542d4860b1a2a027c10c8b9c8317002c0048007076643ec6a5801880c327ac03086171146273c30c861d13ae29cc4d740618012001c0058029137e27ac76b899f137601844ed818b133600ac0058009000e00a445188a10e4a273c4cb8787132226ce1108e688ef743f437bc69b2161062e0048007001600a44df89eb1dae267c44c88c5137611b44d2810d13ce275c37b863f139e174434d8e9118be113c0c585ec8def43e44f540618012001c0058029137e27ac76b899f118a26ec3bd89af076a01844e386f7136643ec6fd801893cf194453946f7897e0c3c4d489a500360df40fa876517f60cfc6ac86f90dee02ec059900480c30ed40058009000e194c53989df0032018402190c493bf243c3c588c28ef726ec0048007001600a44df89eb1dae267c4f389df0ef6377c4c8477b913223140058009000e0ecc3bd90db1b4a0062881c89911b9279e02189e71bbe26cc1d990fb8f1a436a6efc0b91132377a879c821128143c6228835d031e23e282fc3ff20bd038e22880e306b940463c187289897242462549bf937e274a271c4e31739274e0058009000e26aa4dfc0070012002c87889ef137643cc4cf89d313ae40444df837f21f628047d389fd21ff18c46cf4fa7913e3e9a4dfc9bb000e002400590f113de4044879899f137e234418b89af1fc243e42ec864b1396227c88150119376001c004800b21e227bc879899f137e234418b89850ce2272c44f901106fe26bc7f090f90ba2440a808c0070012002c87889ef1376274c4eb89850ce2272c879899f21fe404405c89af1fc2194c880d101138d440e015800b0012001c01488a1116a1c944cb8d5713b5440634d800b0012001c4508a05132d43fe0048007001626ec87c899b21f643f64518a00a1f726fc685c4491a1543e60138025000e0ed4451813f0276070408550119fc2275c8088009000e002c879899f113e345a4e9c9bf11a20c5c4e990898012001c00590f3133e41fc44f88930012001c00590f9134642244ed86f31fb943e637d8fdc94e70ed453949d3a0fe174c4e94a73804e009453950f78ca229ca878c9bf0016002400390f10b66267a878c00b0012001c87889aa88f70d3423d834e895312a42a550118c323f824bac69d202124a6076860a880724a44ba84029a5f1d8c6974fd181723f42878c027005243c287ac40b07ad43ce013802908360d3a878c3a9069943be20283d6a1db0b3c18450eb91a2113474750e980160024003866b1a4e2612873c16d1a2d31063558c40a1cb08c417c82dca1c708bc22d8376a1c317f44fe50df85161eda6ebc8d11bad436e012802921b543760d381a107b5436e182826ea1b30e146f850d785d2415286ac6f70df2247a19fc1f5067d434e4628da4a1a3020428350cf85d243364098848a1970fe419c4d5d87f23572864c2e91445431e3218d9ea18b1de44ef50c38172430644f83389b1f13ac6c750bf8ba2351a85ec13f0276065c0e950338fc61ed2030c02b004a018429e90330a8142ee2ec8ce2a17306dc36750b78eae42d63798c8ea167130425d8baea16318646e250af87062f3a856c69b1e753b8e1a5834911de03341588ee291cb1f6c1fd88e49b9f07dc6e750ab8fda)))) (q (q (q (ReplayFast.packedGroup 6 0x40a8edc53d0b2615028ecc077001e00340088996a3af1f3c8b051d580ee003c006801113f1316603b8c589f8b003c7e251d3802e083a8e8c1eb096a1ca28e7c4491899473610b8c4ca397004c1028e0ea39322641fc8d8986f636228e3c43f238b0884889509b8442426a8e1c41b2383242447751bf8d2e1b1a8deca1707ad35c644f8d70a37700540af51b9918a32ba8dbc897134d46d639a89f0a367232c46d49b7919626da8d8c0b906fe0ce28d7c3e9219126a621889a8a35b1a7c63a51ab81a246a61d5834c936f22644db51a7874a0d228d2c43f2225181e3038bcaa347243c7b951a183ca08428cfc0ad06a1467614687b6a337004c06c4d09886634228ccc3ab0c92034475942bb88e611e415d82eca32f039c8cac30f06bd464e1d390a6a323234447b518fa146424c29f518d853a0a7c23c518b925e00728c4c6f30e7d364630c8d90a30f227400251858de6460e3ac8be09c632044718518184de09b40f18214a2ff12c4283517d847a09928bdc3f9061e0ce2774c4cf1dd139062758e40a2f323e48bbc18d0c1545d644b917387fa237a834c89720d145c646288f8a2df225c699516d91660d2a8b5c383061e45728b4c81b089e39828b3c0e50d5a182a8b2c205069d458e25a8720a2c3232c1f488dc8b0f161c2c78846a2bf20446eb515d887e2f3a8adc34d014a383a8acc15d07b941d683a85b4a2af26342da51558f8637d28a9c7bf1339454610b8740a29f1f3c3864cd3912a334a8a6c43f11f9452e3ad8cf4a29304fc09e80a50215451e29f90930a8145163f584cd0f6a1684259514387220d2a8a0c30510e944fe20883d6a27b1f043d346079122181a89dcad31ea22bf289cc17f197e44de00a80d6a26b0a343dd4bc3869a0d240be8bc2a2670d24898c40d081e01a2897c34d06921c8c392817d0afe2f0e15980688f5b1eb41588bc31c6944b614583d705b61eda895c2bb20d944a61ec83df03020a940345127875a0ebc02451258caa012429d51238c46338a7cfc581030201a22efc5df1f3d44863408e1718aa447e20988eea23b40ec38941f3912a07ca88dc90f223612740de8068a237243c181849a9487290c007800d002227da02cc18100b20a945e0511992120c1443e51178196034c0b04a378c323bda4cdca37001e0044006899aa22b0c3c44e8d56a2270c3c1bd835aa077220481d405980b23862888cdf106b60d7411080e7151d443e54c8ac9156e2aec5098ab89be32d1c6f88af2a08714bc65f4bfd894e410a003c00717f92fde0038bf6a13b001c84e4d07800e341a616c007185942ae00390aa9f1b001c7c64f45800e3d1281cc007207125de0038976986b001c61a4cb3800e32ca0c2c007030932ae0038caa9f8b001c7e24f23800e3c8a661c00719853c760038f1c9e5f001c797407b800e01ea780c0071e013c6e0038f1a9467001c5194079800e01e201bc007006d01f6003807c8073001c01c403b800e00ea638c00718e13b0e0038ec29c33001c70c4803800e200a70bc0071c2d38d60038e349d43001c7504e0f800e383a667c007199d33060038cc098ab001c62a4cd1800e334265ac007196928260038a089843001c6104cad800e32b25e4c00717912f960038be497e3001c5f84069800e01a25e0c00717812ea60038ba89feb02e40db8fdd02363fd4497802ca21b13ac6d3510b8afe136a527c5d9149d363e3ad8d8e9d63233c75851098c9204da47dc8cf0d2e23ea883c5710ab94416155830aa1ff05cc0af50fb852a0ad22fbc17f0d1217ec2fb8538a1cf0a8c1474095812a24144d54ee385460d3a04ac00721ce106c03d90fb012a0e9418482ad11dd025687d841b000e02541a4834b055205fc70c8ee301ad43ee003841b21f6025487f8f8d21ce23bc6168581100a44061588348a1ff106c0bd90fb094543f60bb849ea1cf439c87dc3a9135543e60bd81d0a1d305d40b050e79212106c8738305060623bc3f982110691439e0038909083631c42514f498b0e3d22870c17f21b70d2c1a783ad0421431e0bf834aa18b121461e5005800e40120eec1dd044d4226356844311f941fe34d86c6a0fb18342c6860a858b087c162873ea00b242c83e4fe18ba217bc0fa8fdd09760cec19a888f062a439c3878927053e24e27eec1ef06260cea7e4c39906ed0cfe05c833e9e0719344ef4ddf8f1a230a6d7c83721bd0cfe3b2833e8a371d64275851a944f22745134c3b808600624edc23705b2276a5d7c49d093221b448a4a4b8bb2292a19fc1f5067e223c5fd4a4b8d46182a4f5c5bf10e5045e0db811693a7110c5dc49cf919e30ea4e1c5d91495001e00388a513d526ee2e8860c8313168c3da4187830e062447c49b787de23724d7c7f30e4d1dee174875d10911a660c88452896f1e0c39243f587260d32013c2c3004d00a60ef81d9066d009e15c8470804b1b3c2c385b4803712dc5d7400b8ba24282004c0e706c1001e00d89b7004e00a41a783e11376001c004800b004a0c5c4c383f513de221444588de87eb009c014806188220d3a012c0251376018421f89c2804b009400d89b706f23c0a02fc8971b5d00964dd835b13d6006c4db89bb004e002c004800700520d341d689cf1321006e00d89bb00c2270c21f83f48037018434c805f13a6009c00d89af004a26ec18789c306f610fc1ae80dd0ef6) (ReplayFast.packedGroup 6 0x106c1a488ef0562160440252db9b7e2d2296cc9051e894b5e33e8ea0a5ab07f41a452d38ff24272968cded15e54b3e0248538a59b0f740cf8160a59710242038068a593105420980689b0b0d246c2834ea243241c89052c787f239fa962c4eb0d462c7a961c6a322454b0644a8899158d446e416882f001901de03b911a80b301dc02c4f9f80ee3e7a893c077224d44a603b9128978701dc5e1513380ee44ca892c0772249448603b9120a25f01dc897500580ee4012003c077000d2fde03b8bf6a13b01dc84e4c2d80ee30b24f1c07713c542ae03b90aa9f1b01dc7c64f4580ee3d12368c0770da140e603b903892ef01dc4bb4c3580ee30d2659c0771965061603b8184995701dc6554f2380ee3c8a661c07719853c7603b8f1c9e5f01dc7974f1b80ee3c6a007c077001d003603b800c802301dc0084ec380ee3b0a70cc0771c31200e03b88029c2f01dc70b4e3580ee38d2750c0771d41333e03b8cce998301dc6604c5580ee3152668c07719a132d603b8cb4941301dc5044c2180ee3082656c07719592f2603b8bc88bf301dc2fc4be580ee2f925f8c07717e1012603b8048808b01dc0224be980ee2fa2034c07700d12f0603b8bc0975301dc5d452bf853e100a874c3dd07ae067c87452bd8baa175c5ec52bb8eea20c427e8750a57301dc7e2800d0022003c01d8750a56f01dc339866f00d14ad60bc90a6a5670e5494ec0d1253934d637a8d34a5630abc10a52af80ee427447792ad85620d3a80ec07700224072955c923176e0c4c0f852a980ee386440352a780ee082c83887250afe2f0a952c43f16294a8e56f822116c14a8643f8c52a53f22648f045cb8de215e42e5513180ee44c294ec077214e0d345fb82af25370604215529985660ac41a85297819a0e9c1a550758d8e3bdc83a529580ee2ea43db529380ee104c5e4502180ee0044810529182ea4832751c1a71d4536063ac86f3113a3602947c015002613740338214a51b01dc33c867d00d14a2e30f8ce2a5132224943c69b17954a1646288cf16b949fe4628b84a4fb01dc93c927f0fd223b45d487f102ea05fc93e83dd051a436c941c8cf16b54a063dd87b505aa0a3a93fc8ef082249f693c8f3c930f01dc007800d0022261a93dc2d3051d49e603b86750cee42747c6527780ee24140c2527380ee1fcc71c8976a4df0ecc6ef8acd11422b2440988a3158249bc55e879124e6230a93ac07709aa1c843928ef10b020ac4034526f9bbe2b3427588130eb649bc39e527392222414562927193e22b42937c3b31bbe2b3444386f3158e1e1c461891124db2b14935c69b18e5425e11090969bbf0ecc4878ddea4d31664258855ca4cf005c2ab8290a4cb01dc2a9866d00d148360ce920ca4c705dc0e7526182aa0f7292fc2870f6d497640e8acaa4b71e3c8f45259922645024adc7bf22c124fe49f895aa4af07343784657808e195a92ac78f10f92fb65f681eb04e20ad2929c6d7093d494618184a2a49f1a8c47f4101820201e2926c1a30155492e3df89a6a4931efc2d388729f073e0c43d518fa31e098603b82610091491e1db8eb2a04b16448125245933a2af2921c449062e0d8a920c0f300f148fe0028ab8a47b010c566523b90ea0a841834df98eae37e291cc0770dba072c7508878821f043c36452378c4a17a291ac2710f5148ce116826aa463112447f522f89d648b640e8c648f5b01dc2ad855302aa057403487ad00f548ae4628c82a45320748c252278d2634c2912c8c511e9488e03b878b0b8e19344ef83b507660124851853f244312b465d521f8f16193429b521d9b6e2b2a90dcab9062e2ada90cc5730abd485e30c86950d8d485657c81f515393bd677a8a9aa4270dec1c38a9aa423018c348520f95fe1f3c57c520d8152057a905c7570eaa2ca2683c077001a341a904c0f701b204fa903d2030cca05d4902c5790d21480e2c8856f0b99379e30c875509d612fc6f35201885219940ba857d0d21045e05c8389022d07560e981d502ee011c09d51ff8ba244528fecbcb152d47ee46b9114a3f31bcc69451f78c32346a8fac2f1156935ae1bd8d6aa3e70dfc5e751f180ee003c008800d13dd47be28691ed8a7a14fc2bb84dca3d7011c13751e9808e09b28f3c2d91f8b01dc7e240938646024a0f6c23f03d947961c5818aa0df1f0483750ad88da42b270fc3231c3d45761c1915c99a71e7c669501b86fe35aa6e7c755203520ee3e48dce907301dc0b880688d1720e4041883a8d0f1a1c032868aa033231480c4093847e024a8f1c76119e945564639154a29f22548a7509f8066427a087c61d021d478619181ec8b5f1f842d74fe791363f9a8a2c8cd1b7d3e560188f949e1b2344786454d8a9a451228dc61d0a35416644e9058a007227c80141b9811606e27ccc9dd1f313cee1e18f3a9c5b2344716513d8dea44f2015c3890055417e44c905ea037225480d41f1870e07c2818c89d2061418e465906291cb22544724fa18fea3e82839c76320e5418646590609b9f22746e745e591361792490c89f1241146630f8518a08f227c8234f198b463c620f9c75903e5477e44a8a46a3bb20746aa4d27912e349a7eec89d1fb93d260478f4894af233c52b4f6980663da2805c89f201536f64688dbc9c5f234471750e38732438a7f2c2d11fc945fe2cc917ea1cf079487341038152)) (q (ReplayFast.packedGroup 6 0x2daaa31c4291976518600a945fa8b61992a2ed3d911b5516e0ba819f02bd51663a3883ea8af44c41a75455918a3122a29c43120b951463c58779107d513e580903f162d4fae5b88b8727d62de2a26c2db0f69512e4fb89a300322644a038996804f00a4013530f96022dfc9878b86a89311c46c34bf787222fdc1a4544796fe2cac5bc939b169950c69d785d1286151165c08aeb16f63d4455a5443a8862cfc44f8ad0a887226444b8abea88351049f78ac0a883364c8f0943f95fa4e947068afaa7df2ae455b8acb157e4fbc564543d9d322d3289dcafb22762a72a1dc5cf0b494f2658093c9156515c62b884af09b14c3e5c1930f159d50e65818ab503da2b426f8cadb1be22a92a1bc471069d45be30c916ea86b2c045678311079150ce579929f158150c63e18b48a85f29ac54b542da74a2bcc5698aef15f650ae8508a7e9fb70c447ed53838d261d4c3608f010b46165426384cb00d222844578cd7270542661109098a853299c257807ca8370014960d2c12835485690a8ab8a84f0e44a0b5425a7ca001292ed25d159148be5b88b7f16562d349178b78a8472baca10cad1169e406c54b541f872228aaa0ec81d11fd506e5b9889d15a1506658089b7159d505e9f293d2a82b2e0440e8b7aa8270eac1a554118a5615dc2e4540f84260ad2a06cb79167a2cac68d8b4ca817003400c54098c4a2d0aa03c22117695016574837b162d500e3d58ae8a8032d849ffca0516854ff64848878a7f74fdc9ca53f991362dc29fbc8d1119a2bf29fac8ab0d814ef605393bca7e7229423153f1968a2f3c5464f179e2e2c0c46a8b80a7df0c5c9f6c5d11c194fae0218b82a7d314ac2bb84dea7bf1c749ef53e796ee2ac45738a9313662d2a9f2cb8727c7226456753e1913a1c4a9eccef927b22dca9efc2d727bb0a240f453db8d264e7a9eccb810f822e129ebcb6b23ba2db2837cb7720de2dd29eacb3915b22cd459d8b37154620448c253d3800a2c029e8d3cd279f23144688b02a79b23e447b937710264de29e5c2db05a61eda9e4c1ed159d4f1e44b8b3ca78b244c43c5355a6aa2dcc44d8b3ea30f4f0c5818b73230e2b429e1d2c1000a4f0657c8afb00862bfa9dfd3a901a6080403453bd82e2057a9ddc7530efe1e1c9b993b5113200145778af315f64e6c57e53b5a76a2b329dccb2b169a187c5b353b78622321a9dacac915822b2c6c78abca7672e0c5bc8ab3162e2dfc5c382e9101e1f0c42453b1827604f40bb80d8a75f2cec2e88b4aa75b2ce437d8b36a7574a8c55453a988e24e9e1c88348a74b2bcc2e88af0a7474e049d0d39927394e7e9c988f8a73334149609398a73b2db45a28b6b16464e6e2758d1ca7331c4c6698acb03ea2aba9cbd393272b1a4c6415393918a23345c05391890a120443c538f96fe2dc45c38d35912a34d29c6c43127172dfc8ee8b78a71323dc80ad01516fd4e1e5b6881d16d54e16183891910f10dc60f4837111594e0e9c19372a5ab0eb496a5373965a4dcc5c25383918a4214916536b875a0d22916cb7716fa2dbc5a5936b24594e065b98b7b156a3604568537f903a23f29bdd37726f64df65a7869b16d14dee9bc804326b34d645a2537996c21a6c5a3537796961a6c5b253759be62dd29b9cb4f1702363c5bd537196964dbe9b58608a6db2ddc6818b7ca6d72ddc2758b289a0b34145b686fb16d54da65c28b7316f62ad45759367844238ca9b2c043158d4d8e57590bf152d4d865c38b8316fe455459e535f969a1a6c5b3535d85fe0ad29adc81113e14d6634d8b5ea6af0d241a783ab01ad4d5644a889716694d4e9a99355150a188459953558c321874545535396862cbc3138a86a6a3406c5a6534f882a01a29a6c529269715dc26c534997b20d6a9a3c00d203930ee61d8994a68b01a42a98f1aa6871edc3f28ea124c344c4930419d834606741ef534185ae11a2054c19d0152042a99fc06500ce10b292bc91324ad111e3c08c6c888b11142238b9aa67b082c1d2835094131a04504481f843e207c39f533b88b6128299cc3050eee09b299bcbc9083a19dc335897908aa056c24d849f0736074299ac89b0e194cce43c887305920a843c18306a66334cc2f485d316814cbe262853b0ade12ca996c06908e221b2995c1fd24654ca62b99134a64f15f42384c7f8b8e31fa992c64126314c8e103835082d305a40dc53218f9e399298fc0d119d93d960a18f64a63b0b5c11a531b885214ea98cc76f24e94c5e3179274a62b0e6c1bb40d58bfa3bc406a531385f20992988c55b0f694c3e3e189b6a61b11541ec530b807e0462984c2cd10f14c1e43d8873055a0c1a982c55b25014c0e91a83d6a603003401d52ff802200340078a00a5fb24b401652fb8b0201a297cc17f01ad4bde024853e861709b413582a90615164e15483088a0b164c28252f5840a0d32979c20d17861c9a978c4fb0c294bbe1d881cd02714bb61658308a5d7160448292eb093e05ec5d68068a5d716041568ea500d143ce1d9849b093a0bfc0bd80689a2b208c879493f8eee4462436c0cd0695217e436885f056911c620c841700d109062a98068804f0fe4013847111320cdc68a8241044e24fc0104737918a10fc39b88f6a5d3176450752e787460e8402452e588263a7a971c39317854b8646a88d315e94b4e66792d311de4b7e341909ca5bb) (ReplayFast.packedGroup 6 0xd9448c8db329365276456843108c24e2c1438ecd0f6e446c4d5549b915611a40d181a70c29523ea2b82a3040251861ee945982ba26aaa03d3e509072dfc5c18db7170d109e82183650afa1d4c65d8cbf0e3a148c3b787890f02109c336806909064ece9e582870f6e1eec9cac559107d120e335940708aa4eca213ccbb0afa4e5424193cb2932109ca2c855917ae1eeaa2cd3cb115a1854a26c1a31a0d109e22a830d06e6109c3488ed302aa05fc1ee80ab051a26aa241c483280f2dfc5598b791706501c57453f595ca1f0c57353958afa2fdc8998691000e121448e448388aa24749b0847b9792104c659442797924a4c14382b486cb15f421883650e3a120c9e593952086109c3bf876d0f0e1e14824804b0cce17ec33888a508c611ac0d18199114611ec09b93d128b200129e8cad3153a2ae457d8af3136629fa9cac0171a1a3c640d38010884f120c9e584270cce4f440d38a3308d6168c9fa4427a086120c1b293cb0e3a15f465f85230a561dbc3c4878129324e54336866b00d2523ca2693a9084e5182a4cc65f0f6a168c41f50438bea410a9e8c48306ca4f2c38e8431096a4e5426a85fb0bea19c4a4c846328ee11ac0d1847b282e1dc43c185070c2a4f42a4cc75328c2505c3b8878311564ee45958b7917062d346f48b66a92f27c457953958e3a15f465f90430a461dbc3c48781272a523e23581a328e318544565395a4c64ea45fb891d2729517e58085b3159d4e5693c86909a1b00542ad945e89070d9438e857d096a120c0d393950992133ca38877f0f0e228c68686b30cda19ac008806905a60b3415a948f114a11c42314d0d834e3432a4ac905196951c6a38938ca9271acc36a86d31b660042a38c365272a133c241871d0afa1dac3b888a724c6069c454846328ee11ac23886c105a60b3415a93d38cda01a29cad3d30ce23c5c9ca8482a7a7120c0d383650e3a15f465f90490ede1e243c093d3179219ac931909d000e24749d4848708d60b4c15a53d3a7ee5134a3888ad06ce4f4aa38c6b117ee1a42241d4710905523ea2194392922523ca19861b15de478455e549195e2478455f548f9a6650caa42cb3b25422cda987d30f1671487690e8acca9070d3c1a4839501ad51e659e8b4d1656186ca31cb3d1a662d329f9d44311be2e1a987d1dd166d2fde0bf8181069d120e1b2871d0afa120c33384d50ce617ec2fa867128c64c3c3b68bf708c651dc23d850728f24eea5fbc76d0e3a10c45fb93f328b351645bd92a11709516644c8acd25422b229f9c787000a2bf45818db715fd2fde5fb93f2a61f19c42fd84d50e3a15f4a41879b261e51642315477810251da987c3f5261d520e33886670bf61c743b888a908c611eca0b546386ca1dac3bf938ca8c30d9c1a65459a67a4c3aa0fcaf301ce29fa99ec4712679120e1b2871d0afa10c465f90432092148c3b7878126c219ac33b94790905498e59e8917a83e4f22241d3f72799119e24184850de1109e48b86f10332498c23382d705a60b3415a8427018607a403d544da8864f22a0fc89f159d4f4e1a483e1170e4f1c46f4a67862e38321b8cce905690d965338371034e197ca268365172e11fe2d1801086cb299c1b8865f289a069c23f92b71d9a19c42fd86670cc2520c2be84db0a624f4c360846b08ce3c0475d85a30f7202ac87382a106ca0dbca248265230d4f4e0d38ecd0f161e3ca37846b08ce507c9e9447f9976005c78c801086e3520c533857d14de518429594630cce17ec33884c706e211fca2c53c3800a4f0c5815459a56e5164a42548996e22de43799466a8b3020403f948928b23f3a984c2a50f753b361428ecd001d11fe21888a927a10dc695b86710cce1e2c3ba878f115a51bc23f882f105a0dc422e8987001e507c0024371a8de4c24a44828506e208049e9447f9d6a3f3ca44930908b6335c9c8898708fe0d2c002548983465222a46c00d1355522e1f783e9157552260cf80ab00f1521e57c8c31161d520e5339483034e197ca2688ab08d5520e533857d14de520c29788ab0c2a068ca42d3cb08d5520e2be84df209e19cc2fa9474a90351bc9ec93fb91b62e1a533c43127f619c49ed8a66a613119c48c8db385b64c22533d3fb0ce217ec333857d14ce51843c88db327e60ea4a13c471069536ce9608f17000a2bf457c8db31605299e533857d14de4fec33985f528f219c478b85fb0cce10c4a37946129024f34580877d000a520c2389485284e0d2aa41d46b08cd52069fd94610a5619c43338a67256e17ec3c7948128f6520ca42d46b08d5520e2be8471228552062188919290151862be904f28c2136aa40cf17177e21e415482ab06020d3ca3dd46f27a5299e0418a6728c251eaa3fc90f19ad51ee9fd866701065044533857d14de19cc2fa94790ce212d426d947b0f161de478b947d88624f32a3dc07f1e2e1d4ca37947b08c651f4682877d16021994002815f28924e3e0f5938ea8fb1d4c21894670eea4e2aa3dc2cd05b610c422d891910f222a49e65479a8ea22ac30a8a67034651de041846aa8eb18549068664a8e72c0c5758b1916f6284c55a5471802a12bca2f546f96e222545c3546d96e22dfc6698b86a8d702040cf8a670cc951a6682946796e22e1c8a78b82a7f710a465d801528b64fec3324d0d8d82020c686546586064ff2837caad20de))) (q (q (ReplayFast.packedGroup 6 0x41425a8cbb0bf64adc3ca87530e221d1c3db82a51dc51c46a379439000a2be490a920f0e21530e1038348a9832b840218ae6a97f010c58a54bba80a2b3aa5cd40f11e9523659d8043166d4e260829388a8f73c345804105a7b60412a24cb71113a2b3a79acaed087e2b4a082c10506ca52e42be904319764adc2988a6f09b63b34181877528f611c479a944910ae127c644849b03360e44a385449a8f63f3c03c944905461eda79ac57d08e232ec95b83030a6204141b28f3510ae127c24d83a721f13cd62be8cbb256e17ec7e78f350ab252343db4f359e6a1ee48739436a91b0a04a4654b9820a15f465d85fb256e14c426d8ecd0a561dd4a5d807f297252fc33187b328f6530403c80ab145603fc07983c0a98308040f4834d06d608eaa5fd4bd00f2056433281a5015552f614287baa9732464a5c54bb923252e4417911b105a003c4d554b99dd621e2a5bd185148552d65848b0d279e3462a59d04f0f3220ac3da54a7a77a0d3a90dcb4f16f6338c5964d939b26486aa43cb4916c6527462f539f88922b62082d3db02093c06656944e820b14c40824a2f960236f45744105a94e0d949cf87750f1e521c65d84d1145e0414959947a945f51bc580949f07220012082c8ab28f628bc780810506ee078c2fd834ca73f1a4c3a9939f0eee48bc4559486a73f4e7c4548798a9632d9c54a862716794e7e5808ae908924e7aa57cb0308922baaa53d4a7294a1dd43c78531295e521a057c13f145e02bc09d54afa94a4804268947b08e20e442fd834aa95b2cb45bd8c8f169d52ae40e8dec99ab2dc45bf8cd5170d52a657c8439161d529ea378b8727ee0f4aa52c57d09b5528e58184391631527e5808b1708724e2aa4ecafd08722c4aa43cb0115d211249c5546b83ea2b429edc67119754e0e006815e8a63199c65d43d599a62dfa1e9d48711be477c7054365886215f41b283d50a6212bc23f946b07a61c7426484cf0efe1db445293db270611a476d949ba7265202a49cb7716522d2c57393af21422a4aa40c8f7281f503c409881116e9503e5bb881d16f94e0ea0383e12262104ca2193931146237c9b9535b9ada2c121e9c3650a6211fca3584ad095e005c00a83d50afa503c33386730ce24adc26388a526b6173c1e98011114611a4450868b270616921e9d39327b222843cb83d3040e4b0446d88a326e50f4e2189407273e0f4c3498664a6b70d941ea8531281e229495b85fb0cce11fca3580170f1a5204234840726b6084ca47c3a906954d6ea0792b706ca0f5429888a508fe51ac25784ad0cce520423488a30ce219cc00b801527064d6aa40c8af291d503e1b2853108fe12bc1ea857d09be1e2c3c887790ea64f6c4528de526aa503aa33c6b30b49503e9c993d911b651126f2c4131bc94f6e2188bc900d205549ed86648a630f541b2857d084e14c4a07871d0eda41249d992b6a81f14c42be83d5084e0d9426e84db256e1de49d945318afa0f5421384310a621c743b690490cce19c49c98c4991464f32298c57d07aa109c1b284b509ba136c2fd86710f221de42989131116e0d2a298d3d925824e4c46d9380884f1dfc3c584da87ab0d942188427095e11fc298871d18922f2433584131966503c48e8487056a0f54332869311f223345bf540f884e0d9423f853108621dac9c54c49884e14c4267836508fe31249b0540785a60b3415a53df8f862c52624c5310e3a0d94213847f28d612b4257857d189219b4034949326b719941ea83d3056a21bc9ad4c498a6215f41b28427095e11fc267939308621a440aa8c490cc914c61b2842708fe14c49ef8671290111fe25787bb27962e5c1ea8665034e11fa9efc531096a1d4c5eecb3d27f22dc45bf8bdd17054e2625a875327114e3e00887470b494e265b88b7f0dea519a75dd3d928de1c345b84531884e12bc1b28531256e4e5c2988ebb0ce24e4c21893889d7714c43388365084e12bc33392b728d610c43a988a91d76101c18193db0cca0f549c782b49d772464a4784688a63109c25783651d762f242989397850e1eea298cebb06ca2f2433b866b0afa137c3c787750a6214bc21384ad28d632b42099397293611a400a846103a60d9c1b9813d01ae0d2c59e8b4d16ce2b3c6a18a94a72f117c5b88b7f15662de49148ae89d7715f426f877506ca109c2578ebb0cca0f545d9938ca6b7217c15a8db310b643462d280109d77109c0d3939727962e5c4168010884f0d942be84270bf619c495b8ebb1d9a434438e87712766515ca0350d1884e15f475d8ecd06ca136c3be92b708624ecc9c54ecd8f061e3c26d4ebb884e19c433392b706ca43449ef845708b2527c26a879b114e4d6c75d8ecd29194d6e5bf8b83169a2d9c9ad8b86a7bf434421392b70cce0d942be940f293e13543cd88a7293a4f7ca50c46928d7069ca3553df810601fc9ef86c11a4a01eaa4fc365084e4adc33890d10f2a5204a4ec2870e8e1edaa40d3932901503ea0784d511521e6aa07c8a90f29434621392b706ca10c4a07871d0ed643442038303056a0a1c9c550d1884e19c41b2940f0ed6135433392b720862464a47949d1156526c8688468a91f020ca088db2a81f109c95b85fb06ca15f421884db0eea527c22b8459080e0c0ca47938b050e3b34a07410382061852a4fc57d09b61dd42958a6f084e4adc33886672086) (ReplayFast.packedGroup 6 0x2ce419f8a90abaf1c742669503a596540c03455d585fa127aae9ce49093957463148a86ab9f186c30e8a82ab9b2c8c59a86291519529e59a8d29168943fe3e282f0829f11c487f834f0692053c1d380d6a1ff43fca534cf795b233dc54255cb915228baae4cf172a2b545447a436b8f061dac17e849f0932215c16e836b0471571e5028b4cab8b2afc0fa8aa2ab874b2c1eb55c187f2357aadfc27f07ad56f62039502ab7723e4ad88d312549540e13f950299ab1d4c66a557faafe2ba266ad46f096a3352adcc1f51a69095e13f8257056956de16483d6ab6b0a841eb55b38b2a168c43c55b19626327c57255af96ea2c9c5a495ada81e323aad5cb392b532b945a490bf1521569e450956cab4b05f484655a382fa02aaad0d3d707aa4e02790d4111e4155a69f2828307ae0f84ab4559f95ca10fc589559d82b60f7aacdc7750eee52caaccc37d19ed3eee3498fbb16fd565e14181e8ab2b0c3c706559396fa49ac5b1425784ae0b72a35d46b15694a969528ae6ab232c4421f8ae2ab1f0a341ef5567820a0d94ab3857d0bf64adc72fd1311cbe515aac6c4eb2b17203463253d795c22c3c21f93d6ab1310148c95587962e327c5745585961e1f145895583a8de1d4c66a558191f255fe21f8b16aacf04141b2857d197632fc898871d0f0a0f5c1ec834f02ba559aabec34f02620d22790c00f27ba3c841658878aaf72d1c5528b4924522b6aabccb372aef2a8c59c922915b155d656c889715d54f769ee800eaae72ba458b843f271555c689a807d2ad555be34986b32ad655b6a07939311e955ae3da94d5107d55a65bf8b831d022e1aab3c8392acb0a0c4d54105aa764f6c082556395f22a746c08afaaaab52a49eb4105820a2284aaa5561800a5444a898af9153a34bc55c5555820a5584aaa4f0581063c12ab0c57d084d54fe18b953eaabf525ca438e2b103a4de2aaad53b2aaa5292aacc07b00fa01e461d5555820a1e44aac953b230e0414aaa85fb2abb4adcaa3c8b72a8e0abc1a5555b80862be2aacd53b0a61555e2248bce9b9f5544aa78dceaaab54ec65d555395c211249eb553baaa619c4a9d5553820a1e143c3876d0efe1c743a9953b0bf6199caa388a51146367aaa8cb0316f62e147d58aeaaa9f4a7c936cacd15923eac55b4d9f9b3e2c0c5bd8b85295e4a840024d9fa86649b45778a9d15f62bfc6cf8ad2aa9b2b4caa5c8130e2d5526a078e2caa8f22dc1a6526d800a21fca19929f159a49b4564554595322f8455b5543918a38aaaa0c4492a7f0e145e7553d96262b945ba8a13155d54ee0828785197d54e65b58aad1622289c5644dcf95f2485457d8dcf15fd54de5098aeaaa6b2ac458a8a1315cd54c65558b0f14262b829f3d3e71599541e2e886191bf950267bd8b1d28122cba792caa3160e32265098ad8922f0d3c1a483af01ad0416082871d191219c465f876f0f121e0459e891717062de44098b010cd615f40038f25123932260828c890ed61dbc65f866716562e0c5b385b1114e2d9c9dc907f169932262be81050e3a32243c08783197e17ec3338b0116f22acc468950727ca50dc58b84392a6254ce45594e2aa632d9c62f8b4caa0f2e1c00294372a5950f65818b4f16322da4821c8d11a413226821857d020a1c741b284b50ea62c045bc8b831026541c65f879b165619cc2fd92b70cce2d9c2d8943d19124f9499e83f51c59322648a879b170e2c046188b1705fe32241f08ccaa87b2cac9dc943caa0f2de45c18813170e2c0438e84d50f124f1c9e48c31162e3c969d495049913541c24d83b103a23c940408c890a0e1852a97c8c511be522c55c8d9915d937a65bd8b4f170a2da46f48b2caa5b30c458b4e0b91be236c70587c315fe30c458a552b9bae2c5aa94ccad293d4c3e21c930eaa4f1d1c3da552596022de45c18b172a47204c6eb552191a240fc7f988f4aa3f47846eb8abaaa3b2dfc5598b792a373d44574551990de1282a8bd35f281b4ee4a06551591f2527440e950ea96b11c48d34f0d9e1a52d457e551395fe4784566551195fa4784565550f95f610e4588550da81e525a73fc3e11cfd542ea6788f4a96b34c457f5497a96a375c581949715ed5426a828b00aa0f2ebc131849eaa0b37b4574550385ea0ad20c4c55903113fce7f98b14aa030e4c1a4544fa6be513aa7fcb071a662c221dec045077a0992a7ecb4717962a3aa7dcb4917962a4214ec84d053a211aa7ccb3316862b146198a8aa9ef2d3459e861d152953d61e683c9058209eaa79c5b315e553c6275874292874aac5cd417382e6250aa77c3bb026953b65798adb161210cc6f854eb95ae338c57154e9966e2cbc599928b163543f60be90fca9cf3d8452e53c7a78e2e1aa72c49b093e0ec472454e394262ba2a6cd4d915b1538618b8ae8820b4f6c08254df913a0ce2a6ec22501d6427aa6dc693289d02960528036a9b310cc58341058a620412a46cb35291a2cfaa6bc377115953563da82d50f75534e57c8ded15c153466de8ae6a99f532c4098ae7299b36f457f54cb95f636f45714c3b801a47c48ec800f18755326140807b045207a2a63cb4f167e2b446198a96a98b2c0c5c28b4f16f62da4468926aa21307ec0f44ee3a21204ec1d881d28e2301fc41f4105820a1c4477184b50ea652229c4c15900f1483e3e789b69dc71df4a524711a712)) (q (ReplayFast.packedGroup 6 0x4b2caeb82ff00221694373914f8dd2127a437d393278e21ae5c3837191be236c90e914f07f24f7a098c77f0e3a109c149857d0f0215c426c8015095a19940ba815b00d204841b88413196621ac42b956510bd048638e913128ae520c89980d702620484a384371884e15f43c08571052619940ba869100d24e5c3c183650ea60dc4455886f288a48bc5888d7d159148be559951b16fd48b6551822115b1453e5658d7d162521be48983032596127c24d81cd077d0dc621387810ae215f414984d90cca05d403493970e3a1d4c5c38371101a2d345bc8b7f1b1a2caa1b8d393084e4f1c2be82930cca05d4348806902b612b443790d1002209fc1b850d18b7e519a437c86f05ee4342766c2070699109e7668293245e228c21386710ce612d43a99411020a005425784c70cca057c040956b1a0a4dcc916914f27395046766922f1146199c213867106ca57c49d1d39326f74deca5c522f9d9a199c2138671256e0a4c2be83650ea61e1426785cf020a559c790939321160574331815b11464dcc9da922f113209fcafb522f8d1614242d2800f23b24bfca07922e884f3b34149857d0efe228c21380150f161e3482786670ce24adc2fd867306ca12d43a98665292e4e4c9d1815f010201fca08884128fe2294aaf53a39cbe4e8aa4bcecd0efe1e2c82782930cca15f445184270cce19c495b8365172e2ecca6a9397101a20b442d82a500220654ab79496aad32ab4ac89110a8d312d43a9939728d948be4d08d8d13453b363388365096a1d4c766922f0f26131c08295f128d148be76686670ce24adc2fa829306ca12d43a984d5099e0414ab393e51e4255a4845815d0032268caf993b91b6e37a2790d5e7272d3b3633392b70ce617d4149857d06ca48bc7908a6f11563b3425784c70cca51d49cb879902b655cc18092cb29ca0f5c43588572acb09fc8684ecda45e0a4c2fa857d1e4222ac33892b706ca12d43a981052ace3b34894815d0cc657cc9cb828307ae4b2cad04f21a45e199c33892b70bea0a4c2be83650e3a1e0c267810511565594332815d02b657cc14181e92b9208ec48c80831e4157ce01d80370c2955963319128a45f19c4afc8667256e17ec3a995652c06131c3cc922f095e2ecc9cb82a32be60fd49af9543170d580e33895f906ca12d43a9810528da57c695b82872be15596afc8667256e0a4c1b287532aca12bc26386650f3248bc1818bb31dfe0a94a725565a56e15f41b2810525960f641eb815d2ac957ee96582871cae084cae455f98ce20d94ad7c4cf020a559c9f295af2be24e4c5c395f799d20f5aaf8d2b70f76579e331908aab930c0c96582b4ab5f133c95b857d0506516489446618efe1e2c26f42938526228c330558396762b3444f9512a9672ac45bb8ae704424db2a06cb85112a2dba62bd2cb07b51de65778af11a362bea330cc57052619842be8365281a2f2433586711e0a52cc26f87910ef252648459561115e001aab0d5612a2b35fc55f889b158d32ae4828caaa96750343358f0518ae0a4c349876d2932503ca5993f711e952cea0695f71791503662b82930d2615f4a0695151e0a52cc26f87792932569aa59c293114252caab7c49f117a1262a59d515256e52cc263940d18ae1d4c783956f1a0a4dccad791df273952ce3308365296555be32f8b970f720a1c0825515a81a315c149865f0d2615f429886672bca137ca6a87792ad9503662b82930cbe1a4c3b6940d1e0e1ed4ad354b3a1160412a06c2930eda315c32f956e98af0a4c45182930efe15f43c584df0ce24adc2fd878d0ee612d43a98c572a8e4e8a62bc2930efe15f43c584df0cce19c495b84270cbe0d945cb8bb303123bfc406885b050e0a94360819b093e525a5efcaef15422c9456b8a1316090dae5b48af718622c32149d4b3052657c41b5866b2bf21a4c25a875317ba13245b38b3d17061b566b68b2a87ab1984894436ba9660d943308293179257c41b595e707aa4fdcafc86930afa2f7c26f87750da92f7ea5983650cc20a4c5e495f106d6579c1ea93f70d261dac36accad2a290f562098bde86d70a4c3358bc92bf252cc3308365171212d41b595fd28c50dae3b58cad293e104c1ec4293abf252cc9b094b3096a560c36a83d5296657c4af3857d2bf21a440c0817b00c6005c330869306ca1dac1ec829306d657221eac57d2bf21b54a5995f10d2612d43a98b8718ae137c5b8877507a9315e264876b28191b56afc86d529664d8236ac57d0cda01a436986d52be25794a5982f710f220349c98c56abf352cc33895f1099e3352afbc66106ca422aa59d5f1002e197c349857d172e2ecc0c494d5101a5794af394b32bee4a048738063054a1a44afc956b2bf65806afe95ff971212d4a3155fda7f22cf2afdcc0d0ee2247493193a9145d57e677f88eeabef1a4c1438bc92beb48945c354b3abe2197c0c48b9729661d1cab554b3abe2197ca6a8189002219c45d992b705460a841528287098e133c2fd819b0d260d9477f94b3093e57cc5c383f52a8557ce5c3946f2a5d57c6330857d06ca44a408255ef85060f7aaf6cb03169e2bac6958b3eabd7035c51555df9a0a577aaf4c3a90691579e35d86bd0021579635986b50021578e59d8b4b15ce42fc54955e1880a0ea4aed55df8e1a4e72aeec8a52b75576e1eb82c9093557665938aaf1596) (q (ReplayFast.packedGroup 6 0x116422b8010a8d30a5489087830ea62de45bf8ab3103a23347a88ae911564d7c47a538d841a2f2273fc20f055e46f214ac105052a39fca389469271951d689883d8a8e344d414694470aa615643db820300d220fc0aa93cb2b1d4e36a31938d135551a60c4865f2ad54e360ae93d30cca4ecc9e585530ab201a49c6800ca8c7156c25987b50b4255aaa23d135051a07a42ac87b705b220fa73fce7f020a1c9c1069393052a2e0c5c38b7f0f862e1c95b93c711b5511627b84b29cff0a54a0793931d962de45bf86fb052a2e0c5c387c327ca503c9c992351cfe0f5a9e9c15d21160f6433292b7262a06042b98690973f2e7c03e5265820a1c9a1a0c4071cda565a14accd521be48443c1810524ca4d1c0ad81a7034a1af4ac78237052a0f641a08726852b069c3938a17052a083a1a0c34129ad4e3e1d3932ca4cb335486f92110f0604149a3815b271e1c9c10682050cca499495b85530ab644a434889ab271b068c9c6538fa422437c9a3872702b6285c3dd8553142e4e3c034818107b94e3e15783dca71b05fc05550df905e437a98ac66927a5498e31c9256a423156441687b4a41b115498a4cd58f021d4c66a9446a0df115caea4f8b9f162de280ec82712813aee10694569c17083439342ef928225a41774de5855e4ada66ac7830ea62de45598b7f17bb3d447eb4a6f8aaa0042330c067242114ae5548b631ea22b7a213c3d907ba0b4c14843d399ae01a21b2d1dd16fd0c36157842e852b0abc1ed4293a71a0f5a12bcb791a3a2dfa0a7c3a91455041609088a1020904c6008815b0cc9041609081310ce20414afe866b114e57fa082c1310ce219ac0908257020a0a4c2578665002a15f438e876b0ee2498c003814f1239095e0988671179204842be84b50ea6095c21484df272e1dd45ee425782622f2420986710cd619dc09082930afa1dac3b78cb30b9e15c426c891d0cca12b4aeb815b271d04c6090813119aa566ca378b871706434c5b8413186ca56bc090876b0ee21dbc149857d06ca12d49e3857109b20054332817500d204c40af8195114e2e1c9b08bb3054a0a8480e849927920e9ca7b946282430f4c12b8cab0526109c2be812109be13743c886610852199433586771792005c00a84b50ea614ac0af808100fe55ac18682952ac2427445282b503d65554537889b2af129beaaa8d050e2514ae12b83d31bca2f2212bc427024210a42be829307a619dc12b866b14de137c29794752c01095e2138121085215f426e829307a619945e493e914de0d94209939702b614ac3ca868b0b4a004417982568a57109c09084290afa137414983d30cca056c5e4841327d229bc1b288ef10ae14aa1e9cebb084e15f409084df1c161e44330935509ba005c00a852f27d210a414983650ea64804332866d241a057c040807f032a55ac11b86f127ee22f4488837707a6511275dc4270afa048426f8e0b0f2219849aa84dd27d210a4537829306ca12d43a992010cca19b40ad8069272e1a2c2d2801104fe1a2c9ec8d05281e41bc39f821705ba0b7c386884916dd382e2be84270242137414992010cda10a4332801509be14bc9f484b51c16057c04081950de23aec77f956a9d771d4c6828ebb1226527a705c4270afa04842148293240219b4a34806889072c5c1fc8ace8243382c21381212a76132414984830cee12bc332920d114615f43308cab0f0e00540af807f061a005c0ca808117921c74ab58295056a427406c804b116a229409b954927a1382e2be8293084e0484a9d84af0992120c3308787002a0d943a9866502ea057c034869101020654ab58e0b1222172c460849d05561282705d3f7114a5114705949b112e3c3c57853df916a22bc2e550fb991e2c6a6b5c4331ad5120e090953b090619ac26484272a2e15f438e81212a76005c25784c909062f2400a8677052619940af808100fe43ec0ca920d0cd612b421394751156196c70280d927bd43ee6568c210f3655ac17f90faa7bf4f7c3c19524a82333cc56953df809653ba702d09d2af921be5528b4716922b6c1108e0489070484a9d84af0526199400a817502be020421393c710de55ac241486f824254ec25782930cca00540ba815f032a109c2be8069278e1324256871d06ca21bc2d78b971766216c152849f245f2e1c80ed52d160121be332817502be01fc04093c7096a2104a3c857d02ea1a44034920d278e185437186e10c72335c43c9139170e0aac1a7952e8a5755941eb43718542126a098c069272e4d82090c1310e3a109c149857d06ca04843c38785209215c400a84ad114a19940ba815b00d24e5c2918371082622bc659437182ea005406c868b00961d4c34888a301520dc49659503002216942d386e10dd204dcab7949305be503c4264523a262245a1b8d44326e64e4c1b8412182621c7421382930afa0d940908bc90cee19ac2098cb3123a540c80e85230a563c84345922f09923494437501d8ae213642e79397095a1a2c33285a502b60042090c57d06ca0484034815522510486098829306ca0484291852b1e421a2c80e922fabce169280ec365026204842648f212726559c0318427278e1c74149857d1a4a2e1c1b8950310df40740ad95ef00f104861b28293084e15f403186910ae21364098879b272e1a2c845815b245e0054256812110dd48be25680630afa) (ReplayFast.packedGroup 6 0x2eba2f2c9d1159e2e1c462824128de04145b88b79156629c44f487990ea62cf42f28bb12bf22d9c0028b01245656bc4a1960b169a2e242e88d910c12402c81888f9031a427ab05d609135657ee0ae93d3185e0f7c35e828b001957e64e882410f322de42f28bb1159e2e1c462946f1566566e47c959b01262c02acdc669259623e49f9c4312bad2ec61208ab316e22b3c0fa8b8728de2de43a9848320a607cc5d788ab167a2e1c3798a71145a27a45a685d120722314379911d2062224c19a84bb062a2ec22f2cb3d170e51bc0828b710de62acc3a9869327e62d9c002935f20721a7c3508b012c1258342f2961327a626ac4a1d1351cae154c96545e5959e07d45388a2d13d22c5c24190531286179419a53f3959e2e1c462946f15662dc433495f92b364c5441695fb16020fbc9f955fbac2657eaafccb3d159e07d45c386f314e228b44f48753162e120c8298baf11562d3435586ad0ba240e44a1c1f5118a1bcc88e8893066a56bc25d83150176250a4e9c44113a52ebe58b8d8915d12746120810516e22de4559879913a219bcab286672bf22c04b058baeac2b2094277873c975f2e1c81f8b1708e2231447c8dbd08622ba41c88f2b175e0d2c0e88197277e01fc11b8376ac17199c349935f0c5e58242fe92b7019657cc14282011f9e07a441788ab047557e633796012bf22034416882f230a4d1c2308ae893a32e1c120946f020a2dc45bc86f315661e643a98b3d13a2582cb0a8b012c2e5862b0dcdbd1fad58664628c7503e61bcc81c88c514e228b44f495f711f1585e5bc824116e22acca378b87167a1e6437989d12c162d9c0f981052c2a2c043a9903914e228b44f4869f0d4256bc5cd9063176d58562029615245658045d383d70aa651640ad828b24220042915d22b170d5856349935f2c125834b099601174e154ca2c561388ae11649a3560d905a16f427d8eb4ac1719a423889130ea64c54acd8303101a20b44179347038a34045f08ae893a32acc58b960d13a257be81f8b0093a32e1c462960b2456580403385530b86274448c95eeac23118422f9346ac1f2e6c2da81b10d95582e334960aac1b2e1c08286932c1e154c334935f2c121994b069459a26a5162b07cb8703e62cf437987532c1e2d9c34f86a120725834765cb87118a58047658a71145a27a44138b9b176e0594348560fac1658366188b00ac1744c498a8287176645641ee89ab0cc644d2b04c55b2889581647c84312c09581e00e8250ac0b19bcb01d2cb2bad580689895d688ef022c0468476abf344c495b82872bf21ee2810c00d204157fe2c2873cabf3198c1ee534fabae4b949a747358e6a1822afbd0631ee157c64c585b4abdf4e1443c82c90f71579e41782fd08ae48e424f55d787b20f5c0aa8740abab231434f86a122e72e6c8b98bb6ab5f087c4139188ab37171c48993150fce335a3a0c28700d100c601980310e81559e3a984b51aee0482a4fc2a32341274e8ba89d2a5e7037430a503989821f6438644a98b1612a27dec91319b7073463f43f787ee11ca65ac0bb07ee0cd214ac4f700750a4e03392f284830904a8d8293052a32d43f4872716f22e0c40994711602336c802938d000a2b3c44f8fbc99b754ac5804cb5852a0a4c1208cdb207232d448593f7297251e6455935ea46b4d7ca5c5039852a2c04149940f2a55336e149940f052a542220acaff1bda2b9a14ac241052a30b420a815505261fa4a0787bf16f22dfc46686fb246a0f72149c2412a361fcc149938d0e4d335645593b8852709043f98295195a546ca4f87f30e4e51e465982af17910906a8d956719b6566c120839320710906acd8b792a3633545c3829316022e0c4098cdb27ca2b3cad78b4d14e228b44f493cf11ee401c4ab824107de3962120c7bf0fae1f543938bb703fe08240b28241250156be4559566ab43156ca31866502ea42aaacdd56719b633545c3829316024a7c56788ab16f22e0c40993cf2a36375c47a8b1726be0e4438d87272af3083498a4cdb99aa2e0c5c38b792ace204c14993cf19b64f1c3338b67115627c45a64cdb9706336c5bf556796f233545c1881305265422ab2c649171d40e610590390e4d557e07a80368e371c6c3f58bc29dc31bf439e4cd599aa1f843c087830526546c7708727041a081494085530ab601a495b8b3d16f22acc5958b011356054c06380ab01ba557c45580f5169a53dc27589baaabf03745bc8ae9115a0c5c11080f7152a0e141af4ee185264f3c66a87e10f06546c9f28ee0aa770884224837d18993b865678b011566024c47b880d1dc21edaa96c3ef06220f1aa92c6ad11fd38de2188e36aa371c640904293852a1c6c14990ab17ee546aa8ed2cb2619546e14a93e52a2f1efc4d38b86aa0721ac93f88c516f62bac58c8f8b90264532435c8f911ea4a944099590852721ac7c5829529ae103414954ef880e2eb2435cf8b052a21aca6bc581100d21ae4358295080e0a4e1538292a92f33d45b454699cde0f5a435cf8b27ca4e4c4354f8b852a1d4c3f087830f021fdc95b93152a3a22aca8b447ba7263e2a14ac105052a51a4393938d08f651e4790cbc927663c82a3cc78310ae285c3db5469852a0414393946928e308245e45469852a0414393938d28d21e6c50b866b17920abc1018cb322b224744d58a17041e0abc8ac8b9f1cfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10e42248b1704ae2ba2000c693179236fc58088d10cd62d9c350869f052e19d45388a2d0fc608fc421880d11e6209c7e7893b00e225544b3896d05da32b458b8dbf16020a5c3cf865d01322b3c18883e3078e09ec00083e31fb611d40da8148813336fc580865d213a324c1038cad2a02217c58b8ae904e20a0418b83cf078e05041f38c2f0cca05249a3855b013201e26dfc3010fc62f5c2098eca8d332bcc1888ac088f72c7434d8b2084af30841cc8c4a8367095c0d9847a8b5b36fc59341b384ae09042f2878f0ea62de45b88b2b170e407434c8b0120622d349dc84eb118a23e481f8dbd08622c5c5748fc90c1d028e95b829709d6231463a88f511f236f487588271276254c2d686c9014606cc7b850318d322c0412b961a8d332e1c462869904ae23d447c880d086240c40ae922aa06340c482bc7e7256d407633386989f93318406e82171f911ac682b8ab88a3b023c0448a5509d6147234cc257048217943c78b7916e22e1c4628699159e23d447c880d0d623f362d98b008d6310c459e8b2b0d622d9c312899d1a361efc5a695fb20611ac62188b3d16561ac468d8b4d2bf6583c81846b18862185c314861b152a2d3445595fb0d6255fc818886124ad1a6659e878f16561a64580901d1a363f3280ec78f1656186c7e6d61b16991a665c388c50f1e2cac34c88f511f2203421896010fca3f348188d1b2bf62d327e6c625262a2d9a302d6052bed098e18283a5122611c424d4257848217943c7875316e22cac5c3826316fe1f143028b3d1f9a2b3c12b89b71601095e4628b7f10762de440e86f314e228b41e182571a0623dc2c682c3032201c44b387c521061ea27e6cb79103a2cac80e8b011b1a37b47e6501d96f220745c388c511ee4adc033840d040e52d4a80957e8c0b2dfc5b88b87077b12fc6694263970e09045b88b790de651bc2f28263203a517c5678b87118a1a4c3c792b70fce0c0408295f917ae3b2c57483e1080e0abc1878b172afe5014a0188930c0a0ce48898b4d015a085c67683bca03b098c95b85e504c6446c5808b8704822dc45bc946f052e199c5b3901d22a71f644d3501d94e228b44f4901ca2371a6495b4263970e0904a37826322362b3c6738b00a237098c5808b3d170e17943c78b2b04822dc45bc8a71145a27a4a37875322a62d9cb0787530bca0904a3789e9145a29c45bc8b710f1e2cac5c38b3d04c62c048a98b6722364c528a9c6f3207226743ed901ca237098c5c3824128de19842f282070602018c58088c52235098e59e8b8704822dc45bc8a71145a27a4349946f0ea6098c567960d16ce454cb07c7e72629454e8a99314ac1b1bcc34f86a1207223147f48e95126a2504a2cc82723120b0c47b515397ae2b3c2f288c506023b2c2038d99162d33f62f585e9017633f2131cb3d0bca1e3c595824116e22de48a985e50f1e2cac1208b71167a2e1c5bc86f328de1d4c81c899d0fb6098a34cc7e70d314076462869f0d42418cafb8935203a23da765c28722b254a44d542638d262f5c1318b670d3e1a84765855328b2199288dcce91862446c58b560b881a530ab02c7db07e23962acdc20726ad467e0f5919ea60b005c98255339226309a88dc3a51226309ca8b83512236035aa94c1fb050a0ad288dc1c50dd2446c9e255178762073425154798ab6286aa30c0c323514e2e6188b10a70b154c89a534f8aa64c460bf8068a49b4f4c926800ca4c3215c2a987ba97af156c90890df02612ebe0aa866490af498403442638cd2215c12f826322651a6620683010d31215e89893150d330a1c10382b48bcb1a642f287fb17911a662f2824128de545a2f2c5e50d3254a45bc869916fe2074466885711e9274677b86c7176e16144c6960e90af09045bc869916fe20742f28b7115664614574912128f11a662f28cad04821e645bc85e50d322c5caf785e50cea215c5678baf13a24d3c0d3845f24224d1a5d7c5e50cea215c56789d117ae4d3a4e8cab3162e2de4574957f2389215e84e88ef1792215c1438fcf1766518234cccad0d2619ac9af81052c122acc58b86992a662c0234ccbc908260a1c8ac89ab1cae3f3c5eb83dd02b6275a2f2cab304822dc45c385e513a22ebc34c4bb1a3be2dfa5d7c9d116fe2de440e918515d222ac333935e93a32de45bf881d24491a6659e824116e22e1ca378ab30ea6274434c8b0113d228b45388b7916fe3d44574881d118a1bcc12b881f20a247747b48ff1032222ac5a6909f063e224a34ccb7915662dfc7a886f307862dfc5bc8a71145a095c40f91dd0b1a1a624e8cb7f16f220746eb8b0116f209045b88b7f103a4614574875307863d045bc8b7116fe20745c381f3118a1bcc5388a2d0d561ab49c584411736251c4e8905104f127463e287a88bcb2e1c462824128de2acc5b8879913a22b3c0fa85e517622ebc9888b012b360012988cbaf04821e64a3789d115662dc456781f50bca2ec45c388c52c092ebe120879928de27445598b71159e07d42f28b87162e120c5138baf1602199c45595f91e0a4e1436081a726214e1648c8559105a16f4ad987b905424e12afccbd727a640c4416882f268e4c460ad922ba1164ada818cf2f262226aa5ebc46108be4d1c2ac882d17ae1ee25d8c66f170e04143498667000a4d7c580960d11562ec496596131cae582a5d8cacf0906) (ReplayFast.packedGroup 6 0x734328813d2292068c24e44bd8de613acb3084bd0ba2597ab30c6f3233e2a8cb2fd09715b1467e25f8bfb233e17bab2ec1e30071596e2e88f24aca730c4582550798622c1cb2b8b08806300043c59653295a2ee4452803097732bcc5788aef2cae2bda018c78b006211ec6de8ad680631e343bf93550de627243a9803093932aa45a1909915bd00c68319605134e1f640188023139a541c4e444bd897a2a92018d0eb00622a6c73c8aa480631bcc01895af2cb613ac2748a551771596e01890970e7a29044128bb8aca700043bf878b16462cd45af8625295a4d643f854ad914600021dec001077a52b4aefc8a326f2554e45294caa95b00043bf8d050f161d4caa99415114652b2aa9c0010f160ef4aef8f17114616b4aa98afd13c228945348b4916c6187c051c69b0145554e000878b1e2e0ef445195530b5b11ec2d655538ea600043bf878d2aa6228c40e88a5216a21baaa9caf9114a554aaefc0010efe577c5b58b7523be2deaaefc3bd00021e2caef8b3f165a2da431288a326fa346c5a755df8ea600043bf83bd0f16228caef50d988924362aefd6532bbe2c9c8ef8b22abbf5024aef9659968a4d6468d55df897e577c5a48b632caf1a6c50255dfa6aa1f14aef565396662cbcb2589f099bb594c66e5399897e4e6287fcb39166a2a8c87f8abe99bb594443743bd80021e343bf878b0ea6228c33383bd19ba2294b29539fa73e2bc21decb1d169e2d2459783bd1689594e6829653191e59565508b271ea22b5ab29d64d103a13ac557909715c9594640e8b48ac9f3414647564d903a2c9ab25c81d167154de5818ab52a6e2c62a15d42b15a533769aa8d0516ea33745bd5649991e2f7ab23c2a9055e127a66ecb6b166e3374592564597b63182b21c37d159d4a469488664ac83082415a563f8622227cb1ecd29169958ee5e488e71c1558e62ce855eac6f54d45bb43f584160fd22aac081002a15540af8664ac6b2b1c3798ac8ac6716842ce84b300f958c61048fc0ac5f156450d562d8ab23b92b15c4ed17b510ae5e082a5085558a60cc81a30279509e1d29426ac4f2ddc5b591b395f61f3c8d94bbd8aa62ef2b12c2ff0931588e59f8b4f1a7a2b42a71d4e316f14e0e0ca816f2705588659b922d19ed587684b8aeaaa5b232ca9655738f6e439c393550997921fec88f54e59d424842a5ac8cb11bd3b2e532851d149931e6007801113292fb659187f196d62cd468d8b448f2b2bec5798aef274a338a168cb37165e42d458d42b987621282120c063256d063e0669412822f03dc01b4001a96a090400086712bf900061208b710ea6090400087950f26143ca5a8b832ae62b3c1688a951d96063c3f88b6716fe1f044668b79102608fc08b8b1717920a9c15688e711da23dc218960929ca0e641ed9508831f00045c18ecb296a09043ca8753031e19d45e48c2105fe2dfc3e08b790de61c3c5bf88cd16f2204c5f6418f8ea6090400087930f2a08fca5a82d1170655cc5678ecb0cd62d9c5bf87c1119a2de454a850f162e045e0db8389102629c45168671167a02e4313811702361b24719884914c6063c01682b918f13b2ea5a961b0fe204145bc80011706204ca5a82410f2a58747658b011bda2ba4455935f2a0958763f8800117062de4a5a891d162e30bcb0e561f8d022ea2b0bd2030b9a165c3da5293850e4562617c675259223ba168d4b5048200043ca9293076219ac5bc8b83102630bc5bf923526be0b444558ae923ba37b42188b01081658265e488e705fe126a91ac8cd29710b460008b83185e2dfc4668b7904821e543c994b5252619ac1d886751792308417f92350f82011c3a98bf903d60ad413288ab03cf0b440f3823c985f4a4ca5a8c2f2c3609040008795296a19ac9af8b791706204c082950516023b2e2058bc905fe518c765550591a223d2617d4b52c360904000879316f21e54a5a92932ae60414b04863d1706204c1d880470ce219d45e48c2105fe54a476589ab160203dc09d813d1cea0704617800d21c65412949c7f125262dfc5bc914523ba4d7c455957ea52752d40008b7917062c5cb0b92932c3b204cb0c5617800252d43f8891d2c2e586e33b8ba8ac2f23bca5a47f18cd652d2179c7f1009a0bcc94a87bb0b3a20faab9d4b5048200043ca960d00022e0cb0e9573296a2c5c5bc88132c36090400087952a0200045c18b7f0f821d4cb0b561d800252d493c866b1239586e20896199bae2c02b0bcb792c271bcc6d8560d874a106ca618bc8abf7081c034412181a2559409092b6abf3010c5b25327a63e4c9c8c9531384524c4aafbc08504c9571e14681e8a96b000412093eaa8072e1458c952316054e160bb8179069548e659d8043167d48ae5a58043169d446e205845729ca0f62090d299024140c63f29384a03b08440f292609f8f069c7e34fdb85a60f627e4c2a517813c0617e882f247136fe41787b694bf004452f485fa596115c24f45e58026035a0d9c3a5040e0992000c1b30ce2000213dc693228900062f2878f0366000459e8b7f16562de433591dd04f611d69af95c684f722ac656957e84af45145b64149964a451459340018366000412b81491e01095e2f2800103663c046df8bc882931f8c5e4865f272d026681f8b08800306cc000866b26bd00065bc81b30bca1a4c33a8bc91b7e2c0400091910862)) (q (ReplayFast.packedGroup 6 0x1e4445188db18cd155620a80310002228c78b92c12881084e021929f158d07ee20a803100021d4c109879111463b341d982132ce24e543a98031082a00043c888a31d9a19b42aa81faa2fb0b5c11e4ecda5824b3a686c81317091c464098b6e809b0214140804d22f90dc6040871083f719b4000879111464c54018891105fe0dc42ac866327be07140e68c3b0212036c055955903f653221b8c66d0cd24c543328ecd06e20acc686539580021e440188753114637a2967d52f18cf2e145b98b2d18ce2d3a94cc581101537a6b0e8b731bd22cfa109c001116e084a835d623152d3436a2d906b02bd1c6e9608b7328d62fe2109c0310f2e105496080012ce24f0c98a8d0d12221c6c109808505620aa415787b7297a126c2ce82db28a13436ac195510086555238dc66d262a0004018891111461c6c94c8d0d28c60ab4159849aa53300044888669262a00c43cb864d2ab23b342ac850d259e4a6415682b309454a66488929905ea4f2c25052cf839a1ba4967529992221e5ca288eed18761edc0e282a509453b363328ee502b20dc415682b309360b6c2354371aad61eeca3b82a506e11c6e14281e904760b2c16c82d71782126a2d6d64910dd1056000871b082a199c01888a302a616b41d4950c8b5b1054a8d871b05270a4c95b4415800210543c8871b00621d4c7668f170cce228c682939d281e16b4647922a9d9b00041d6879100623b34a5281050996202c2fd92989d9b00043c888a3075a00c412085551d9a55640fe92d50cde4adc2388bc3299252f49ca842a9d9b032c76692b68aab287c2aa850aaaab54c457c44158e36000401887972ce2564c40081050482199cab2866f256e10541d48471115e0d24154849b094606640e84415aaaa503c9b480430829564e01887970002564c08284d110160ac445b8bc2ab2700c4a5680010f2e191c33395650bfa012433792b7019622dcac9834917860a94b0b94630f7614e42ac850cab270ac410094632ab1502e007940a8e370004451871aa90b11c4533d38509391c6ea42800114ce1e140189373290a000453387852a3600c4452871b26df22dc14993148e373c5c9b7871b1b6e564c5a4536fa8122d2c9d7937726dd521600088a30062054c533542b95e64e94a15471b912e4e7ca424153800222943c387850096546c45b88b52b420a4c38d8727040a4a042ac85532cda01a403f807b270a031c0a99149021202aab36c83f2ae5299e00088a314cd55765be8ab11ea22b9a533d3552aba59b459f8b4f0ba22c0c00093cf2ce62e044528a66ace700c40009663280559c64528000acdb59b40188b6f0002204c45294d2acdf2bcc85a8aeeacdb00c4aad800126aa229402186f3275e59a657383172429598e48883a90cd24c54238834904020a8c15882a917661edc3dd849b0946556416d8559038a0032533ca6715d537a65b48b4f0c322cb425f8de8aabb55740189659970a4df49e78c7298f3003463c4cfb83d633eaaaec03100025574aadd55b15fd5876a04961d1646596459a561da45648e40218b2926ee2812aefc8a52a7d5576452953f210f4d64843553f80864ddca684031800200c4a9f86672bbd54e6a9c8afaaa7f00043bf803116d61e2c5928b37097e2dec44a88a3168e186c699521591a2224a7d9cafb062e2a3c1c29110806300043c6877f0f1600c45968b73156a1bcc4518b4f09d62294b0e4f5b9f662da21decaf315ee1a6c60340af96862a945848f5b150d028e06883af0c9602ba018c0010062228c333878d0efe028c57c8aab168a506c45283bd15c22a347f5c4492a7d028e000878b0062228c33380a316422bbc58e88a51cf22b5a051c6f300021e340518af309d62a74452909715a5028e00080310cce1e343bf941b114a0ef4b3180a3153639e455440a389d61bcc7f58623212e26e452089ff01462b7a7f5ca8b1cf229f21dec0d12ab900c6000803111461dfc1de8af90efe2cd45a285d10f162c8c275878d155622945708e23151a54645098b0e877b00043c5803111461dfc9aa93cf0f1a1d4c7f583bd2cd22a745788aef15da2ae490a84bf070e0fe488e56698f1a12f4a4586f31952599e2e89665914a596e6c9889299532a945848ac1070e0c446af44bd95462afc5138b06877b0004379878b11461e343a988a5077a2b4c5798a9d19522bba1dec0010efe1e341de80310f16228c45293551fd61d4c5ef84bd154a2c245098ada897b1bcc9aa93cf1e4a596c647861b101a12f428d8b991535146e28d8a81142629f225ec3af097a19b42154feb8de600043c588a30f1a012cb328af3153a2bc49d28aef09d6186c28d860d212e29fc06e8feb039a194409e519f875211c48cf566580021e2c45186690f1a1d4cae896650b662af2b32c78d2cca364ca8c96630de61e343a996672cd259ae5518ad9245a2afcacc8a84aa3324343c5878d00960ed40e68651027a1bc48a481a32a3159963c696652cd62a945978a8715820c441f7838b1abd59ae379878d0ea6599c0399669897e59a428d8c33153159a653d8ceb14f101ce5518abf2b8a2a141f7838b00e559961ce878b0f1a012c0e68651027a04fc07a866d01b15746486804b075211c445296612ba22a0c5508b1d15ae039c1109242aba35994b3395d1165d599e30d86231509599625e9663954a2b6c86c8a86acc3) (ReplayFast.packedGroup 6 0x1a442c085730af24a4433293bd010201fc0ca90e7027a1eec420887704ba0c1aa17d42f180f2bcc34d93cf180d50be45294b4a7170c4401550ad97aa0d2a7add45b15e1053e58c94a3285d02be018814f1eb6228c45294ad26aa4e2c85680af06d542b61db9353215902bea0d83af015d52d69aa945b0c2e52943298dc49eb7230c30b88a511463d6c85694ad95e6529e5818ad31a562bda856d35506d64d54a2d94a51cce37168568aeb169e4df46e28a96a15b42b46188e79161142b656d90ad15a952969aa938b279e4e0c5b986f32bd9516e59f8c31160d3d6e9aa8f5b27172bec9c58b7a9eb74d541b58f5b0ca602bc821caf316062b4c695d1b915d902be9aa9043015e2dcc5758b4f0de64f3c69540af918a3c3c62f80aea0872cbc8218b069eb72ee49aa93831eb62d3a9c1d5072ca5468656b965715b5053e9aa88a52342053c1d483b3076a51ac98288a327054c165af8aa916c648a456f414f8062053c1828f1799ba52943484cdd8b024c120a7c031114646846828f17114a4d540a78d9328d6516c66e8ca5294d053e01891a125421a442c085730af21994439887d059e210404093bd02be004c0a751a18062468418283b328a252960c0817b094551467508691260b15e443e51a1914646826afc3ef1abd468601891a1260a516c1da9450a8b7230c3299451a7064f4659993c3a47e2b129c1d38328364e9455c892114fd4e0ea0d8af0a60b468401888a500964c141da941b27a14c16452866111861954982869129ca4d142b9882f0cca4a449c18e7502694c160e3818102fe1274251813528ee0bf4a2651a1806219841d488a3118648048d0865300924a84750869129ca4c142e1850d0a754a8620c90c6a343185c45183a90cc2012c32a932d00ca1f942b994e5250253543dd86652522004c9c191a1122e04d41f080ad26aa4f0c95054398ebe2aaa4e4cb5f16421bcc4e453c39a2e2bcca5a8b4ea4374df490d52a199962cfa018c0310ce207ea922cac9157e4914563523f968634f4545520fac6e2bfa6acc6751792427415888ee83f700c43358031000207ec45194950efe1e1c3c28753241e560c6ac8b371592227ca354d59902648fc54e8aef15ee3564576523f800a48fc560889f165d48fe4688c730d364a8421c8b0ca41f22bc6595087ac7632ce6598675213907ee018866b0002228c0fd4293894651dc0cc8c5883f759c40fd803100021d4c14987910f1a4dbc6c98c4908f6421c57c447b88f64f0a624caff16ee2cec5b788d10de6226ca284293ace207ec0188001241e1e2ca1c945b189251ac91f9277052550e6a1c8b76a41f07ec0188797241e32b4a9c4185908632ac48281850f7e503c8f1447b908632ac48281850f7e503c23d91e3216a2d0a23dcaef08f65412a35c00515f5516e4218af9158e35fc8f0523f9892210c91f80052a2234bc54e54519a522d2aa1cc1fb00620004907878b15fe2dbc5668ab105e2289c3df8cab1629483e018866b03f6483c70fcaf9158e35fc70f520f989200145dc4c49913a226c55f41fb806200043a9866b2ce2483c0fd8791295a31249b7cafb16c22b8c73c8b4698934dbcb06943883f759c400080310cd6054c0fd8afb15c623442248c48a41f000401881530ea62ddc5b781fb0de61e44a56920f165150e69e1939ca6df4dbc93c927712064f0c57c93592857234463953c3902659bc4098e2ca6df054c5b78b290de6483e0a98b3b1696186c6478d1b281e4ddc481927883f7000401881530ea607ecb38955d236619ac4518292a367054c482918787524b72718caf315ee37cc57e4d9f8f8238c2637d40f1bad07ee000803102a652b493c9277120607ec452829385262be454e936715a50a4e149855596be2aa49b38ade8527548c5848ff31e1e31ba0fdcaff26ee54820a9c90119262f22018c0010aaa07ec5bd8afb1b3e1e1c33380311592226470f40319b3e00040fd85552a3600c45bd8afb1196054ca078ba515c60e5c14941539b3e000401888a302a5367e0fd8b7b16d6225401891b316ed15560fd8555159200c40fd8b7b15f600046cf8b6b0f0e4a7a6cfc1fb16f62bec018920f16ed15560fd803116ee15545ba8b7b0f8646dc59b45558002367c2aa951b26dd15560fd8b37000200c457d8b7b112e15546cf4ecd96ee232c6fd455596f62ddc5b587cf0aa9367e0fd8afb2ce22b8c224803116f6232c624cc4900011556b3191611621105680d8a7884270df41c58a7c83f752b400081fb0f0e1e1420a80310ea6084c33388a51b3d084e00081fb0f0e1054018944328721054a21800103f61e1c3c2804b00621d4c10996711d9a1de4ac194331026155494f8a9d15a62bbc886c22129e13b36766929f28562bba766d54f15711de64888651039a0ed42e58081229115562aa8ab88427510ca04800528662bdc34d877883f700044518031082a0004109879103f6199c8c34de98862406a109c03104262e145b98b2d221a2d3a109d6710062556c0fd86672a7e3b320fdc00111460004109879100621d4c6f4866909be07ea9cad2c1160627b45188a75170a2dcc59f8ab5169e51ac68686f3279e56bcb0a900f20e63dc449a88ff0d5a2502967c0431d9b1c44a694213882a00c496095832872084caad45559026547a0fdc415258200c4000875303f63c5c9ec96710aaa))) (q (q (ReplayFast.packedGroup 6 0x2b8c18b95688b5b31bc7178f5b2a7a2f7c4478a9b103a1d7c2d64c6f94fa284c53c451b8ca20ebc461415f914a057c4629443077a02bc6c98c6f0a362bec9d28aed15722b4c21f93c08a37409c018851b272a548c5a5451ba916364c59b8ac915c6146c94f837b151e32c432883b701ba362419c81eb015a1c8c09c81c921554e569ca952315994e569ca85d11b26231421c952327822b9a9f8ca7d2783224c39b9112a72b548c59d4c6f9b262314a21943f02be31bc813cad51fe637b2637cc6f02bf510c1de80af114a057a6b5c7e10e421c8c2b8902682bf00c48eb890d1b264e546b58afb166e2c445648ae32916296c1bd8cb1151e037419c80ad02be4b3a9cacd93165e2bcc56d8b091582522c2198a5b06f62a1c3288df125230edc4614d6b9b264a449678e750152057c6b58aed160e2a0456a8abb2916430e1bf90c282bf243432888c3076e012c09b81c90386200c0af8721002a32fa967c665262a15c43fb8720a5231f847e886690e421c8c26c8a17176535ae6c988c51ad62ae4569916b14fd35aea458d6b25222adc52d8a7ca52317447ad8e0d152135ae55f8ad91ad62a128ebc90d0c9a171c46186f11f66072498a918f97e2200c154887ca1b3428454b43bd877a50f2766cecd17dd431e1d692a6a15f1f8439087230ae208341029280a06b030c1a54fd18fc21c843918571041207fc9404f73841646a277acb0915022c140058ad49d9b07ac6c44e2f91261beca9e4d218ae20faea6a90e70f750ef646283bd1abe34841f583af114a431c0a08ecd161a2b7c1f48e2e87d72294690889707d63b345a18b0d1eb62b7a766c8971862373e5848e7915a934864628af116662cbc6908b069abf510ca9743eb98622a021cecf5b151502be451839d16e62cfc5bd80af26aa00c45a78d5f12220fac596875723f2319a1f5c91116e62c0c9aa92230c9a2e14461875506f20ea41d98ad1272a0fac55a4d5f873a2cfc5bd80af26aa00c4a018b4f16e62dec48683a123f22cb21d0c90d0c9a230c8c78fb2873b228c1ce83a116d622949678b6e87430e749e083a1166e0e747664d35922219447b943a1914a02bc1d08911073a00c469a8d5f11860ed496794929abf19446af4d35815e0e84488839d0062193446183a90766373a1d0c3a116d62be41ce88cb0e2252a447b43a1873a4f041ce93551a6a2294379839d26aa010c1d096689abf010ca494d3596ee475c5884cbd8dce42bc2a046379196224a28dc3e9088b0c4452d43a180864eba1cec0af26aa00c4486863706f20e8428d839d24460ea41d983b51146364c2228af9158e3f4454644459b26308c2228ab9153a29fc19f8aee888b11145608d5f154911163798ca50ba2573c94884bd2072305c77a8ecb20f6302c69a8445154240d455e4c23997a2b2228dc8a3114a02bc31b83a106f2146c57c93a515da2b4c61183af076e2ae46c995c11539308e5798afb006229fc8508aef0c9a3eca28dc63706f2146c5888ae3168e10cc18b8bcf151e0ebc1db95388a3718dc28d8b0f15c210cc18b8c23076e284c5554c2386f24fc228dd355015e18dc1d08c230a362c241f490d9075e0edc65450d995b60c5c58483e9150e296c86c8ac1075a2a9228dc3a1121a00c428d83b7231e2f7c8fcc61b1a69463e48685c718fe04cc85190af8a7e12b4298451b86f224340188fb32b9e146c9484fb3921a171c378817b262a073c040807f231e3a2643e887b0fce2102611d355015e18dc1d0890d0062185c32686512522308c5848adb07d20c5ca2d8a5b075a2b02611d355121a185c326865125220de428dcf0f097a364c18b83ad15ae146c54d44bd979e34d456b43a1966e0e841ce83a907660ed46c9966b1c990e864518af1166a0e8457890af166a2bc41d783b709790e861cb83a1097918de057890d0062230c31b8c2315f64e9448688c30c9a2bbc31b8af30ca229fc8508d51914a2b4a65eca8f164a2ab419fc38b067d308e6a888cb114a308a651c30504da09bc0f192b1042a128c1588e88984702bc018890d118618dc328864d008a1bb46118aad15c611247d94c23806202bc48688c30ca219343628c23197a2cd2611c031015e243446186510c9a011437686370c2e4d546518c232522516c8fc8d930cd25742a2dcadb21b22a92376c30504da09bc0f1823d05b20b5c43d86ed0941308e0228a8515b22cbc9cf831701ce0d8c10b8c232459354645280af0062243446186510c6e193436290af1aa22dac65eccbd15c22a340058b229aa302bc018890d118618dc32890af121a230c31b864d0c2e4d546188b091aa22c1294dc37b06fe2a02948ca831a6a2a1a857cb07150a536456c8b2f062e42ba863c6650cc215cc94d90c70d2102be0579291285f2da45af95f916c14a4605793552522589c5bd53bda6fa5412948c0af11465964057955b2bbe1c444f88b44a47348e459a52498eae334a821c1411c5d3d6e18b915c9b8b0abc0344d358de612fc3ab90b51d321c34406924886d74f3caf64195814e05c406b40af815e243c9aa836b11460652603c7591a69097644890ac832b02bc4878195114a410c9a993551b8a3d6a0cac0af121e50bc6038195075e0edca0d4195815e243c3308031114a48040ca941b294a011c851853d0b7a21c4286826f002e08520cac661253600c41a5834902fe) (ReplayFast.packedGroup 6 0x7b619181ec94b7227c52d4f018dbe3c02a88c8952c09543622b95e0aa0f1d64ad75039912a40e2a7ec89b1e8d53b603395c89cbf019c72f54318bc650c240fc6fb103d534e4678c28a51318849444f8599863e12807c89f201d06ce17f81b2a99f1caca0754658ff6519251dc63914754aa62c092a8949f187c527521f8b8e487a4f1c90b13c512a62b284a8a9930e4463e52678106499a89cc5fb22711b4648586d0a20f12bc8834f9f85663e7a8f5c3b123d5531e2b684c2a98b022c0468478a96b1fa439154a5815e529458054ad8882209c47e54a5815e2c5c9af903ea94712d46995493862258f2149c7e1242102be057866b11460a4a8c8c7e91a431c8446acd210e450a4e057829324ee2354a4988a523222bec57b8af315da2b4c4099470a9272bfc58a948ba6ee40faa38c69b22994646468919085e71fa49c68722809b01343f494710e4501361db8653114a011c73392770cea19dc5e488eb11ce0bcca949617009a150421487baa8b723a4754909ca8832b1453d86f7156d50fea7e8ae2a6df50fc5b24e3195f62bdc9b78af2852702bc1498903120a23544528e30a7b708343914e05951e29f454687552c564622624c75d1ea10a4e057866b114a0a4a23dc75d1a050a4e05780310cea19dc1498c2d12ed0a4e057867511aa00c49ed8293075e356470288c285274fdca8a847b11460a4ca20447baac2399c451940f1c5a364c6248afb15f2482c23d53db815e23549ed91b31c63228caa48e3115fd4f6e46a80af00624f6c14988a32a2a4fdca204293979232ac15682b10cea30841d996090526099aa1fcb3b16962a4c573937721614f6e9fb88d511464f6aa01c7c123c54f6ea0191919e1e4f3246ac0af0062240446a92d1114a049e3f1890111de2f241528bb30cd650f445182ab1d7a143443a882f055e4f6c8c88e670ca608ec461853d024e04bc3dd81e90cc602ac01a519192021f8c4778bc90cd6228c1558cad28063c3c43a880d23212356057866b114a02bc0a9890100622354a1e92d1114650b6a8a8d051b264fdca168af11a522bcaa1ec6750cee2f2462a88ef055647caa16d5151cce0012a08d30516c1235645188d4a3e721f475e85c891ab02bc0a98d93195a240401894031e1e4b446568153120219dc5e48c5511de0aac15791f310ea3af442082d904ce0de446a540395e22bdc57993a514fe2b4c34d8d46a3e754540024ef596662c1c55f8a6b15092356a8a88d515b22b5455b8a7d07c6296a46ad5151dea47cc46a8b0920362a028f9cac1179e29ea46acd0511aa0f8c52d8a8691ab47cc54888d51a513bd65978ef5157d4b4633a87f312ed398e7318b2e815f228c057494b92961d7c3ad8ab092972ca43ae8aa082bf44bc105826f04d60be411e411995fa504457d40af815e057c08c83a912964b449dbc66908e14b46abc83489c5f2bc459b8b2f150a2b6491680e72485252e71794c51c5e252c5a38b4b25a23d2a97ecdb716914b4640992d092972294717894b272a2bda4a5ce2f280638bc4a552f784165402936cb2f1d734d4c75c512f840a44ba7c4d39516c938be01880af02be04641d492a110061a44658c57d0e4104664528118986740044f84119a886057c05780311c5e34d408c8b03169e2b445758cb1152d04660188d351b2630cc08c80311a6a24449de8f8915f62ae45698a7f06fe039c0058aef0c9a230c1d98a9d236308848ca4f898b6649b208cc0311a6a364c08c8c33965e2bcc56d8ac1150e0fbc8d841419a6a1f8463792110e4219342e39093204e4bda08cc0311a6a364c0a08a4515f62bc450193a515722b4c53f861d01720dfc073811901c636548ca860d20fa250411084eb25f905060188d351b2605045648ae3151e11248f94141806234d448893bd0ba223146c98141156e29ec224861d01ce0d74306837909d6230c3268abc828300c469a83ef028229f430e80b9067a3e246194141806234d4488844923e64edc0a0942d0c9a4b3aa16c8c31bbe0de48888a78a77b2afc56c939f1deb406c5424e2f9c5e2c0c5bd8ef51a1a4ef277ace2f169e2cfc5b486192886057c0578031279e3bd43f08c6f0e423c9425a94c69deb2deca218b810df657b2717ce2f1dea4f0657b939515e53bd6a218ef51c5e4f04a01d39516c14f06717894b918a4e5456f894b16c94e5634d94cf13e1491e3299246a6df3c5c57e530f952238345474e2f82be02bc01890d91c5e4dba86cc7e10e4231bc792902721b229fc5788af7274a248455c50d9a8860012813c90f1bbe0c14294887c9fa32ccc73c8ad89e4b194c8d14e2f9c5e2bdc579808715f93c5e34d91449deb339c5604e2f8062057ca218445000932c6224901a888b243c18283bd87663c5a0afc0af00620ef40af8b0316f62cfc5a78b190ba211146588d0d1bad32c65a78b7b121a475c452851b165a4364575444582be1114a018b7a888b22941de890d02be2b44a218b3f16f600c42224c6f9fa235aa222cb1916060f8c2228a972a6e16b6328929082bf229405783bd02be16b44628c6f15f62bb4aa68afe98df02bc1de815f0b5a409c01880af077a057c2d690c718de2b8c5bb91af155931be6eb88132a6916b6018890d23ae2294857851b285a22948638c6f0b5a225c7928b3698df2c4477a8b068b5b229486388c51df653b498785d10b5a)) (q (ReplayFast.packedGroup 6 0x49c78295350fd232b4a4c498780e62c041888b3d169a174444f9214824f01cca2740998446427a039c1fb0d260c8c09386b50d660264443807315f6261c37986fb15f22bf46228d5f02831dfc0a04c4595f22bf41918d5f1c623f32039c881110e1acc35a8693188a50f40398b7b07de543c6378b7723c2237474087bf0f9e2dd4ab58b6b0ae21e1c3904c6f968e2cdc34983230c6e2a3c85f8f7e80e750f4440888706461bcc37d80732a1e31bc8b091e10f0e229469a8c732bc531be19186371fa222943bf8c6f2b513f467e88b44aa1f2444191864d277a4784a4ec3b30f22230a622c66b18894586379888718e62dba622c8870d263114a8788f8988b1a4c44383230de61bec62295211f9b3f343bf8c6f293a23e27e6d4a911f131163498fcd0d661ad4a90864d0df62204191890d0f16230c622825b0f7e1f845c091611625096e326890d0f16230c2e389e310fa1c8c00782a904b6083a622c3790de6223c5b98b0f27163114a6cc737193538c63f089e28133026471852918f1a4a4204cc127013219ac578889f15e60c8c9e79666a85b28145774099824e19ac04c50ff918622941dc4099862207ec09386b30d6a1a4c1919443013201cc87f942d169d4ef631b878b21b143fe35a86b30d26232c191809900e6510c1888d29114a43f66de8adaa1b319342e38ddf194701248a34637922234d40e683b50ca253cc3c6804b229204fc09e80f51a0e036417e845b21f901ce77a8b3f165e510c039923929221e1c452863680e72cbc0398b35114a1dfc31bcd35277901ce17e89110e0a18dc0398d35039a0ed4328878d0942012c22d914880e71c1402280730f1a30761d98ca31bbd18de17e878b0c9a38fc6ef882f21fd026619194431f9a02642e883110c6e53624f1c90d0f16171c60e479585f6278a093c1fb0d261e540938afb21b250f46a150d9824e2bec2d98b7a9c3f36645884127910e1a4c19186f30df6049ca1e8e1f15f22bf447a881315fe1dfc86c4e1f824e22043798e1f0d2616ccab4c8872707343447a4e8390262a4a70fc3231c3e1e2c7414e1f8d260c8c70f877f1d07053c0024e1fa8122fb20a7c90f07660c1475f86c1034e3a0a093c6f3110e1a4c191812715f2053c6afcc7315fd053e9688d5f1605049e78286fb0de6220419181271e0e00140a79493168a2d245a787870fd252d487387b6829f049c4438693114a3c3c0a78c7316c9053e4438c5e824f1bec37988810646053c9688d051c3e22943c68126829f0c8c002878d029e55349c18c6f0b662e029c1cb7327062d7a0a7c3231abe053aa1ed49524ee34127e8ca051645381e43d8e0710e91e563ca8e31966e2d1ca1e8afa9a8740fc588479583f61a4c6a187951c622bcca158b4a9c631e547e8956524ee38c2ab2caff15ee204c4f88b029fa33f44a1ec89f28793f463ca869315e250ac59d47958d263f4457993a515e22bdc30c892114fe1e54a79c3b50ca6277a7e8ccad1fa20c8ca21943d29e62d3aa1ec31128593f4659788a51fa13bd600680111de9350e0fd86931a8650f457f8aed114a5586409914d15a55576733920f914a483aa1ec1fb1a8650f2aa6c653008e1e4479986c1034a066c6c154a5801a004400789a0a87b1a4ca904ef5801e27f26bfc80f1671350e0fd94a50d260c8c6bf8af316062bc457b89010c32350c53f8ef50f29350e57b8af11a862bcaa16c8d11a513bd6968878b114a049ca164a5b87c6296a6bfc1fb1afe227ca528693064600143c68ef529b22404733943ca9b340fc58c4ef5913e0c8c0a792d1000a22943c6812727ee38aa0a7c14f16d132a61f18ca89aff529459f92d1165e35fc77a52d192021dfc9684d7f92020c8c6bf8b35000a1e3473388a51636049cb2590b69deb0c8c45294d91de955262bd85cca94b23641918d5ea92730c45844fcda07e2c1a4f1c78d10e925762ed889283f702bc5bc94a512ba07ec32e86f316e21bec4f18fcd170d07ee4ae94a5015e07ec5b88a092925474617f820923d5336e44f80b92006474419e41fb92ba529405781fb0cd61c145bc93eb167a2d3448991f91656336c69e8a9492bb5294335895c9d6f134c034495d815e2e1c5808b17167a227c61843398c9e171c75b4021913e24d449c891f12ba02cc19c833d070e0082910c53f24421502a49c0af167a227c5808b871196524aa9acb8707de221c44f88dea94b02bc5809535294931ae2e18c6aaa7b227ca9e553596f254d49af942aaa7f227ca7e9537176e54f605d85ecaa6f1f4c0fb8bf8aa6b16cc5c38cad17054eee5c3919116e13fd644f8ff493a300cc4e84fe1913e3f8283ac01f20e9181644a8604926f208c49b50678eda4eea830d06120cd3b8e0238ee291db23b476d52738f0249ca94bc419252d533e42194ce998719c4661552f920e324c70b55238cfe30829a4c35d01da03ac9a44ff587123fd24e8cf6113a13f8661b8fe0a0eb3d8483a50b58ec242d28cfc89b233d274e46289d299fb227c67e4e998c363a629ddc7852775419e4659066a3f3226c8fc4ca39226328a926c15d24993b8e3248ee284bb221412e511b85f2446aa7cd35329f150f6335943c997b1b8c65e5519aa3234d2a8fcf9f2c110bbe04682eea58f231c96352eb88ae576a61dc011187523b647692ea8f5b1ec43d652af80ce4aba88ec89d2239) (q (ReplayFast.packedGroup 6 0x1d54605823f20f61cf44528f610c323fd47024a69a99e1a6c6a08d3114d1350630c8d410de61d5439e84ed231217446058c1711ea2f6c4668f86a69325d491e8b6526ee4d245bb404d8f2201329a4c61914da27942e892db8c1213bc27692151fa548f64ba8b2f166e2ccc59d88130d3644945835215861e10fc1bd9348a24b45347ab4f7f950e4d4c7fa409992ea02647b1cac9158e48f45684e1f8ab604c24bac0771ec62404a844099813223147d288c52a2a3dfc96d85d100ee0f0c4ba8b610de648524bac8c51c3e1864462912512ea317a892c8c51afa401c5038a4918be27c416391ff08a53d8e7b18ac1158a2aec56891b91eb13d8e8928099969e2da45bd8b3f16324df47b18a7513da026221ec37b087a444c1ae94dd0c11026621f86190ba2402c21e91130c12089404c5125918a3e947bf88c5224a4b6e6cc8b0ea24b23148928e1ea42b45847a751b391f223d4218880d1e5d45864628d66a24b23146be91ff1a453dfe4528f7ea1fb2c24857cd7d169d2ebe2ac8baf29c942b69c98d989fc750549be88f49fa32cbc59b8b352c962c6c3ab964e9f9b0c3c6944fa59b322c227c5d1f123aa297c97f91b914853b4e03f815b0cca15cc76986610d220f740bf924d1f12157c00b82909f13156c14680789eff2cbc782cb33160e2cfc8dc8ad8939319343c288c28db702bc35a86b3114a0ea4488877f13b6230c85786db0db2272417e84a105b621ea4e4c84108d627220a0c0af114a1a4c0a094cb1b9e3c14783d22b16893c16740831724724d5446891611a513c0630d8b289d0353045754141815e229434994cb015e22940a080af0d6623441d489110d6a1a4c74092ff25b60bf478093b709453a0605786b313b61a4c6de8d5f940a2b5a5ccc6f31731050645286930281350e3289148828336f456c4127815e1a4c468812702822ee680088f482830464a4a9443157e2b0456488a50282364c9f68aca824f02bc4688ac11592046435986b50d262b1ca8a8127159a010c5689277114a4fba093cabf15822b2431b93bd2b9e346c55e4119815e1a4c0938afb15722bb45dc898b279e04646af4c458702326a08cc0af17721acc3bf89db114a42bc08c4bb9815e2bc435986930cd62bec5798b032ab650b44edc78b08e9262e4818cb28e6b1e1c8384475921a19342e388c3224e451a1b5c3ad0f0e4a9a093c8d1024d07eea5f8b0e824f02bc3498fa480ef01dc59e8b4d16f22c045c485d126be2344093873511e9049e03b8b4d1602049c56781fb26be00045b3847511a22cf45bc8dbd15d20e448978d91140a23d447c8f1701ba2cac409843116fe0ddc5c187e106d6276a23ac8d1167a2e245bc8b7108ea2e1c6568e3088eb2d342e888d1200e2d9c5168a71008611d447a90eb104e25044c5860920fe1cbc81c85b493630e94953436b8f124a9a0fdc077289d066e105912f029f09bc13582cb047901de05786932aa607ec093819b029e50f405786930de61bec1b58b73170255a41d4807686d7049c0fd814f06d622949e080af1e0e3c1437d888113622ee45a489a70f7e0624ab59573172e1edc2a990e720912ee60578693272a3112533c349041a4e3a4d8c0af0d2645821b5c12703f6053c0cd86f3110e02bc349836b114a26c21b5caf315ee0dac57c49b1824e07ec0a7819b14ce1bcc4468881110e26c448783a90efe230c30b8bb8988b36f456f4bb99efe0f8485649b1968a2b844d88b5e94cf1bcc1d480af275a2cd403bc7e105261dfc39086c1215e134c0d3847100ed066e0a7943d015e2ae45608ac5188a30cc568414f815e1a4caa98d431b9e053c0cd956515e5066e4528dcf029e02bc349819b1a1a54120cdc0af0d2643f4057814f0d26232c6398f88829f02bc0a7819b1aa10dae48783a90efe230c78b89f111f22bf440684310fc242bc4e485290e41066e5798af115ee18649d28693177253cc5e58a7e829f2294057869321fa373c057819b0d8216542d18f0508d627249aa814f06d527263bf890f075221cc3fa94851005053e0cd80af1e0a11ac36085a30b2a167c740890f075227243bf814f11863afc43983030fea4e3c53349c99d02225c46585d11f161e343c589c9173246827c5ce81033602bc782846b0d82168c2ca859f121e0ea40a788c31d7e21cc1818a670b024e3a533d1251efe15fc1f08a6700d1066e740890f1b9e0ea405781a70336229424e83e1083211c47c593551efe0daa7c5c77f100632c27bfc89719953a066e788a5167e232c0578693273e23e26e7d49524ee46ca6a1c0af0d262ae4622942b159931166569443000a1e340a741fb815e1a4c6a181fb110e02bc34981271b9e2ae46af88a51889373e0578693114a40fc6e78b0c83f702bc34981fb1a87350c57d41fb824e07ec55c88a515da02bc3498ad3188a3e2c57f4c45815e1a4c0a99543160507ee45281fa8d632a7c6248ad483f7049c05781fb0d621a4c468886a930f2a345e58ae08d6302bc349898702a61ac24c3c8a51e1e261c5a78fe316d1261e4658897292634a418b8c3115a907ee58380af0d2640fa093c1fb0d2601cc59e8b791602049c35a86b3268e00044688987188a1bcc37d8b7116fe31bc718cc73170531be48982fd0fc220bc43a4c4591a258fa4c3c07329b607ea093c07316022de459e81fb130e1bcc37d8b7116fe) (ReplayFast.packedGroup 6 0x4e4c34d95ba981701dc02687d1114a302c3bf82931b4e1f8486f8723040a08342be9601226201a423f84691d4601e4063924c9817013403b836b0fa222946058ca12c0210c465a8bbb1a822c1c59d8aa321ae2a125ddcbbb279935062e886191a824a1c5474d419a822c547358b189a8318642e8869b28e22f2c7414cb5875e326a650c7eb0aa65354ab594990a9a19940ae9570993744c4899834b041a03340344c378f0a39da60bc3af1ced302e56f8a698d36540a3e8ccb308221ccc45288e70cea19dc5e4938d122e44cc0ae9159117a30f413f94a10e511cce3f4938d01331c9c0828722809b01345608b09215e013404c8b09168e01dc96887d1087e1ccc8ee8b48918f4e5c9d9866307b51f460268f4a887b1d6c6a2404d813201345648b1100ee10f44638d7d16f510f65b094712079013604c8077009a231c21e880d10263eb440e8b6516c61f84149872321be1ed43db8a5f0546056c7c493451da63a8c0d295a2887b01dc04c804d118e1f445348b19103a3fcc589843d1b4d29a63e8861914d21a6c4628d7d193e3d62534c07701320134463880d0fa21744686937d0efe50547538da70fc20a4c86f8723172e1edc8f884d9142e22947698aeb2a9a47f2463d2d1281e1cce3f48f20887b12d48b741d5a6fa4532026c7d10ba2026403b804d15762c3444f8619087a075454f875d162a4b4458c94ff096a369c58988a50df6231c6b38ad483ab1d4c5869657161a18642e88b050e66194c1db954d0d363644304914501ba13845898c171b060a4c9688ed303a91cce58685d115021a6c6a38d22887b2c3430c8a4913822aec2e8869b1b224a2c30484e1087a2a7c82888a515aa0c3c1be80ed044203ac1ad844f213d10f65828b0d0c32227c21e8a810ca6344c25a94fe887b039c691404d8fa2174404c8a691086013456286190d363644945860901ba2af427087850e661d7421e8a988e67210c3998a99114a2adcaa2897b870208844478c9a8e671744562869b25162af43c286190c1213846c880dd087b305c4529440809b1f442e88077113e01345dd843d0dfa302a026ca69009a1d743e8889f0ba2186461b873314721a6c30484ef09da48547a147338fa2174430c8a69009a1d6c3a98843013225ec399869b1b22182406e84e11a82305e1db80470ca6360c689853f03aa134c04085cc92f71f4402687331a7a3ffa399c5d10c320c3c1bd869b19361ccc304404d809a276421eca5d13aa01dc5dd88a515be401c90a404d8fa229a404c804d2cae10f44bd49d989da3b824bdcf4320a225ea21ec5d10c32227c61b830f06f6396c650830f147210f2026c7d12cae229404c87d10ba229a4421889f0c3230dc65a89d9076e1e1c60b8ad7009a011c3298d9115ca03746818d8303aa085c03f830a887b1a6c21f843c982f396c4bdc5d10c3241ec44f8c370e0a17a48058c1712f5276648d89d91cce22945ed8ad6996b34f444f8619186e174451a869b0c1213bc27692151ffd25ee48f897b298d305e27684ab0e7929a604c8cb50fa2174404c889f182e1f4444f85d10132186461b8de714d227626f3c89f11b20fe48b784b51b12369c93f88de9b4f1dfc8164d8991b242b267ec15507bd32d65628acd25a249c260bcb6525a22da47a78bdb861e0deca6c916094d34b44536937725b5276653a937d0c12229427784ed242a2baa4dac8a526dd1f4604c8b370fa2204c5838b330d3644924bacaa3070e2b6491687d3861e326a3e8cabf160e2cec968944316764b4459f83f90efe1f44b2587e10e4607ac6c48f568fa32ccc59d92d1094f27c459f409992ea02645648ac1157e2b145638acd0ba2186434d860909da13bc4da8a3d1b2238cc5ed8f58813348f404c8b0f16be4d645a286190ba229844ec8b6b0c1213bc27692151e99094621888fc81d31d5430c869b0ba2182427684ef2a6e41cca9f953d1b22541c8288939173603a4493409981322c245888975162a48f458686190d36174430484ed09de29244e08d911c662f6c6914099a47a25d425389cd14aa28445a38b431696204c04c91e30fa21f4c31284bf0eaa1bcc5fd81ef19f902664ba84a7247a0264a8a82508ec71e440238653244109465a58b4710261d545088a55139a54dc3b18aa5070e07d4174907320a2408c12884bb196a2edc49a892f123e007418a8d708ec72d1c5a58e33042e2c7411f87910ec6011c1db826b04da0aa45e44763968628444e68f7e894f48f4a8a934914d22d8430c8c17155a129c0fa8fe6894f2ab434d8a370c32299451089dd0ec60ba40fa83870ba241cc7f082510c1202cc05c801d125a24bc86a92ab094e4f8260bcb610d36186451089dd2a2a08fc60b85b10ec212fc2e890030bde147c7dc80b3008224b486a891f03de2fea60bcb61164a1e4411f869b0c3228844ee85d11fea36443048a8f01ba138402383b70ca647b400a93b094d348f4a8a807714d22eec37985d11817224c1878f4e94d34d2491e951514d21a6c8fb8755182e302c51c83871f95302e30c85d10d36182427684ef242a3d0c1c382e903ea17443aa861920f641cc7f0953f04a202e48c54a69a47a4d24a8a8a690c321d5437985d1182e3b2c6058de71b22369c71984ed17b635064528ad694d348f49a489750132143c3aa9515182e29a4026869b1b22204c2e886190de6))))) (q (q (q (ReplayFast.packedGroup 6 0x32ac205867717920ab499b818916c22d7c5b28be3282242d41d9951f1642128c22c8e6703a106260268077029228ac4764149810e013493b942f291a03a4452814916d62ddc3e791b682932314a608e6b16de47fc56640e9810e5234a17951516f62b445b989ed26fa29d45188b851a1a47dc59688a51d0242fc54b80e9156a55349038762810f013403b9495010e3b5c20283a9040a08340a4877f114a243ca868189084e379c0ae87f5198e1c8443984cd00fa21020c4c77f1186083410282931b4e1f8423f934d10e620340c489f113e60d1c52f418993de0d1c8f84149809a021c1d48077080a0d2c76b820d1c7605240c48555166d0626026949500ee021c71d8ed7041a0ea4202834b02923c140568343141a2d945b18aa9114a4a8c23d414999424c42043c04d0312525403b8943088a129c452877f010e2d845628aa927562b7c1be91950a56039c3af8a8b1e4a2c82043d393114a510c4e8808713ba28845328ac916ea2b8c4f88e27126d021ea2188a513a2021c0a494f30c32174434d8f1729f505262e8869b25160522222c04d0efe52542224087914a021c57249d18ba24e4c5bd8ad11702565457549438efe52541498da70fc212d486f87230fa235ac50b8e8309924b2c8ac89d1148e45bc77a894313f9291e52f894313e527468f889ef128711644a147d1921e1dfc18290271f2221f2128ca9121622b920c4c189009a01dc1a182511c9e155659d8b3915461d7468188a524590d0e5b0937516ed0946026949503124e4ca218a69158a2d8c7a786fb1f990626026807719424b2ca4a818916f623149f993cc8313013403b8ca12596575c21893cd118a0134a4a937d1a1a23d40269495114a2bac6868b8504a2062455a4251910e08843ae873e83130134a4a937d00ee1e1c0c490ab0fd6102412895d683131c8c1048ca1259601a4aeb912d02aa11648f8855903121992026c343009a2d245a38b09114a1552399c20b26d515566798ada809b0d0c584804d00ee15545a78733114a2b6c5a38b45165e2d0c5088a55139a1f448db409f912617a418d8319013d1f4644b87d90fb610fc46288f7193e209caea4733868601dc0268555169e231458488a515b610fc9e6877f0526369c3f08bbb1ec2381439192ff02b611fc50083471eb20d147bf447f899a11fcb00455582a61ccc770873302a62ef21a1c04d0aaa054c1a187d1094f2cdc599964b094d1f463e8804d0aaa054c9aa834313a227865b58b75148e2dea4e8c04d0aaa054c1a19393114a1f4442189d1161a2d8c6788ade93a34e4c4e88df527262c646578aea93a318646cf89d116c61f145b449d19b3e174478287c50fb21f6c34d8b1313c22814a5689d10c113c169c98fe29b3f2d7c5b9938713e134fe18d89268aab0d0c3e88555285e29a69c9940f1a3115562aa8077009a104400986771792080448b4a2b886228aa2aac7d10aaa50bc4528a6894571a6c76948c796be2d945b18d9f1551155603b804d08220d0c2aa815d22b2109c84082a31e4223ba2aac077009a10441a187d1118e22949ea8d3f02aa245c10882b111de4f5c44d85550c3222cc515455596c215545b24ed3a81e23f269fc42707ba019c031949f0a45231e03b84111da64daa1a1c077009a231c1a18bbb851a3d849a1882d001e056c1ee9031226128ae69f8a2a8687013446381530fa201dc4528f6117763c140ae8f4b1e8602047ac8f7f018e3d344598343116e4a4c18394509e9b3d847a5808102ba3d647bf80c7015a4d4c9aa913300ce4d144068d171f0d3c165dd8077009a231c7b088a502a61f449aa8f4d0ab63d5c0408661026208441838ea317ee44c49a2857d101a287c285878b28a222cc51580ad1e0a3e1e59b8b3515b246145514f059a2e18645b08b5f15be46145544bbb80ee01344638f61114a054c3e89355177605747a580811eb24d4c7bf80ad1a2e3c127a5c15d08d200341ec8f9f24210d1e0ae80811eb23dfc1a391591d463d2a7bfc15d01563c549264f59818603cc0554bbb80ee01344638f61114a054c7a68f59111217445998bbb160d3d86417828b26853d662ad804d118e01dc7ab808102621a4c75191310afa287c270850b2a9a4d4c30441d5963207545754f57802211a4a7280652c013d3603d807d00f23e2a1a1c15d22620d0c2a980ab1e2a19927a1d49f04220abc8ac48c78fa201dc02688c7051a3d0ca2381e91e9a229411d82d705b238d27a6cf9f26d53d0e03b804d0fa2231c5de81fd04024a6480e4bbd851a004c208913f25aa0f740aa8ba9122e4ecc80e48c780ee01344528ee1118e3d341a4834f075e06541ee83d9050e0a2c2348f43010201e441f80c7177a01a27a6d131081a154c7a1955902ba4a6433281892ad5231e03b8f4d0422527c15882af118d3d3603b83ad040e3d0caac929924c23d2c0c486c12ad63a8c2a991309e9705749e9866507a2154c988834a9e874a642ad946329aa52649004ee1882249e47708f2191660d22770ced304220ac49d992e49da7081c5e44e838fea38e273bc06500c6201a605c2052b8d1f4603b804d18161f443bf8e77040a2fdc5f84e779c0a35046f34e0580c608345f84de7a26201a40aa84269a8b44c4899834b041a06542134d418fea32c25ddccaf15b11f466058077009a1f444528d41161a2b7c21f8bba9a83) (ReplayFast.packedGroup 6 0x387a39bc4df009a1cdc33588a50cd24c54783804b0ef2351478388a513ed3c1e1d9878705fe082469a804504dd3b8674987210aea01a26a2c3a9239635124fbd39328864dcc4fb93af11b636dca188b3893ef4e4ca2189f71da62d1c59b8aad15922c9454795cf042602e4073930a9da7503c29593b51da62cbc9d690fa9da70c3c7068b49164e002c54849f795b62b8c5738ad71b1e2b9226fc737009a19ac4fb8e1f0cd24b2c26f845908ae30ec218905d2c59137e98a92931cae137a500cf07168d27e65478a9300862a324fbc04d0e6e1eb6650866d262a42ac14393b3272e198c62b4737809a19ac76988a50e6e367c70f8f3b0cd24c54143899f13ae11a49d98ecf0f5a3b924cfd5d722523e7c33187ba8e6f2294769804d0cd61cdc4cf801502ba4f4c33284690cd2020c2af499f809a19ac76988a50e6e0134334866d262a267c4d0c20d0a45267e9b9939328863b84a404737809a1cdc23493cb132f1fb498a4737994201349e995d72c023d0c39b958f02aa42ac18690488e6f510c4cf89fd13de27dc4d08019132e28044fc875b102613ac2e891610e6e1d0a7a1c55b262a3e7c9cb4f3ba7263c96a408f05ab224a9421f8f0489bf55642ad866909be3b9450f96330a1507ee0fd8b109e0b010c5874ee1a54a36dcacf4ed9830e11ca769c04d0cd602040ad86650cd24c54894857103324f7c74993551c3e3b3c9c9945c9d9f4ecc1438f9f07b93a4e39282b10e413a06a0787169c3f2dec5b9920b18cd367e7408ae298cf319c5bd4d9599e6056c9e9958f00f133ce03f80811c3d33c6106834e998f422c98a4cb7a79e542a655d64b166d32167a889a2985f08f41364beb85f62f8e117826c91d32dec5b986f311d12ef60aa8a699fb60f72532cb7b15a22c6455a91c715d5291e2bc8a2b90fa21cc1678306941b2c8c592964d1542461456b49f3903a1bec3af8be093db2b545408a9f161e2aec4f0c30f23c9275659f8a9715a22dcc55a833f1659274664f8ade92872cfc5b98b2d097e4e0249bc7c5159523a63ab8bfa905320a4ac888f880570c3c0154829a28a56c23e8c8030e411eae29f853d0aee17323b1c787075a066a2b2c5651e762bb22b2d4cb0aca3cecab045659e762bfa2aacfc506150136451804c8a57252c5bb8aad0ece2c92253d2190cc911fe21891dc88f71efc4749302888b0dec1c08a98885f0dec3d540db82fa036a1deced32b223b4c8a2959e868f2b948a28ae286872364a814251856610ba0c2c57f09bd0526b0d8c2e81d310fc73040878d26540a026c087168e2cbc026807701d22d140a4890f195a2d3c0c28ac11dae10141d4950d069609445a483430f8a0f744ce819529e62c72128ced717760ef47a18a01293e08443f38bb2830b021c5a1804d029232b45a788c510862d1c0748b45142211b44528adb077a2a940fa875903e60df4110824b2312541c748882505dd052604380e9168a2d0c5a3804d00ee2d2c9158cb7120a49dc655840b030a2d2433a8bc9163a0ab499b8adb1ea22a941d990f31cce128c22c90f881d3021c0268077292a03a476b84050752081410681490efe2294487950d04a2109c6f3815d0fea2804266872084a3083410282931b4e1f8497f847f068e01e20a4c087009a01dc0749495169e2cbc44b8b4b25fa52545a788c5194251f4b0040e9810e0134a4a8b4f118a2cbc44b8b4700ee03a43bf81492ca2111446f83e111ee10c41eb83d9142e05545f841498efe0a4c6d387e10fa2437c3918d6b25fe285c741845902b6315a074d495169e225c5a592fd292a2d3c4628ca128fa580a05ad49f07ad021e05a804d075201dc202834b015a021c0748cad26aa052459b847b16c1052605a804d00ee101476b80e9195a021c0a48e4f16662cfca4f88c5190a0f5a0a4c0b5009a0ea403b8405069603a4487950d1dae021c0a48b5f0de609441a18b6307ba20740ca90b729e62c82128c08716be01dc2e8804d016a3b5c0748bbb077a09441088ca528122c84033919e829302d402683a900ee10141a580ad01d2021c656814888f7186468b43439db2527a128c3a9080a0d2c76b94f3032a0f741de949e816b021c02680e9195a4d5429589e10a5601340748cad010e01dc45280b51c9e55dc59a40b5a6aa17441288ac513aa29745af8b6316d2504456f881d1bbe0c3c85b8617164253cc5f594f9151615941bf80e71796430c5e780b51b2a18341ff8fd884a30d0c23d869b140a129ca7989f1103a0942295c04d01d232b4421879f114a14ac5108a65166e2d845648b7b15c61864462830f1b22298c4f88e9118be0d5c74988288a5703a44528087009a01dc2958e4f157e2cd45518ad906fa0c3c2aa94f32c41155656c86f321322c6a295c0e9114a021c0268cad108611b42958ac514322d7c5b48adf0de60c3c1de8aa9275607d43ac837d2a0e07cc125835b2c2a114417743bd995a243c182878d077914ae07488a5010e01346568077068611ec34d8a05121e129c3c5861913e220347c18303268a01947679602894f468455e88c523fd11ee30c8ae10d3642c454694f317d90d0e30c85d126fa4d8ca79921a83135234a1781498c320522074c087009a03a46e7948d285e18641d48077080a0d2c0568149a6aa345a074c087029206249ec948d01d24e4c6fa41898292021c0268077120a)) (q (ReplayFast.packedGroup 6 0x4c5492f8c849c1f2d1456385d122c12f96026890d0de221e432887bf2c1e28347e893d7133a308a42fc04d059e44841a384bd0b52002c3a98be5101a1e54452894310be20b4642ca0d1fa24e649eb4be5809a0b3c8908347097a16a40058753190a306c5f24d5f897e4e825f2c04d17ca169c2df8c7925fe529477a91d9097e3a625f2c04d121a21e4b0790a504a20f5c284ce9b17ca005c007850921a1321602686d982b6331a2d4c6930d661ad42d4400b897a0b3c026890d0db2229400584690102056c642884119e62eec03c8669262a44c49494c85a60e171489883dd24760a9c98a400b809a0b3c48686d90a36229425e834722424f4c60d8c850f2a002c75e882d214a4c5406b8e5e990b3a1c43a91312c02202485282b1122d1b6625e8347059e0134890890d190a43fc45286d908d202040ad8665262a1b849838e8910821ecc15583dc9a37266c8108c79294a3bd419f8a3e990b12f402582cf009a44841a3890d0ca222944a186d9086211a404081c3034604dc334866d262a036469292931d420aac82e88748a2f2b6c56c8ad70c36145a36cc6d918373cec18346d9a7a61b64406879510be3af498a8f9f1759217e8108c79296e47623cac0811b2a210236cd3071d0e21d42df912902b605548108011001e31e48ec8a431d421d6464244bd859e0134486878d0b5a011425e86930d661ad468d82fb0f2a0eb4461826d0db20b6443d4795859e0134890890d114a1e342d684bd0d261acc35a8d1b05f601141a3885f0862275c3ca887b0f7e169c60d8b07167e3b7455f4c1ba6aa383ca108d5f2b9e174460d8e2116222c148fc8b0e9c43174446290bf151e4fc453d4e0f95b6573c28b485fa242243442f4dcb8562085242fc2fb0f1a217c3ca8e871c1e42341ef828b2149346e97f94a51dea4764ae78d1a897b0134167890d0f1a16b402284bd05f638841d68dcb04dd388616784bd05f601fc026890d0f1a16b402288a51c42275c9a0879504d23c1e15893149c430b3c25e804d121a1e342d6804522420bec3c6885f0f2a3a1c8948e0f82aa01a412895be90bf01fc04182d523ce0f7c1eb826902aa0c3225ec04d059e24343c685ad114a448425e83ad1186217c23493d31c1e372e103931490bf020498a86e106023a2225ec04d059e24343c685ad114a448425e84691dda19b498a83011d7a0a9c12883d6897b0b3c0268081097a21040ad878d224224343369315060221d4153825107b912f602682cf2c1e12f228bcadb15b22b8c56b8ae109d612fc3ab8516897b0134167885f08620204486878d0b5a22941a39121262a0c0474488750dc220344618379097a3984a1044bd95b62b64ae784bc9abf2c24560802b150d306e1878a7b157a2b240738dca897b4d5456d8ad915c62b8453e8e210979217e0ad890d0f1a16b44529121037f4f4c08381a9037e42321a3c04d059e24343bf88a510be1acc35a83471e0e002c6af8c1b13ae0b341698c6910ea1fdc42b4c1b9e9a05540ca88031cbe01a42e28c1b18d13d361ec83df22620b246344d5f8d6a1dfc48690ff0db2357c4eb8f4b859a21ea783c347009a217c35a86b30d262294167877f121a146c2d48d5f13ae0b34369887a9abf44846af815517e20c348de4d5f8cda42322d4d2ff294a3bd430d83bc868f013442f86b50d662294167877f121a16b402287631dda0bec6348f0702aa0d1c1f08a68868f0b3c0269121114a217c35a86b3121a1dfc2d680450ec63bb44d094430d263d2c2d489d7068e1e522d4c2cf009a4484452885f0d2624343bf85ad008a1d8c35a86b31dda26847a582fb18d23c1c0aa94430b520d1e3df8347111e22446af8ad922c22afa6afcd5f061e2b248a28aca9abf2b6c6af8ae2868f4e4ca218f4b068e2c1c64f8ad8868f0d1c7a6910315813d362e890bf261d3d2e58c8aeb087e508a2d4c90d0b521e524d0c7e121bd217e45282cf0efe0134486885f1342020c234866d262a200c75e8f3b85420aac1eb4e1f86023af24d0c04d059e217c70f88a51e763d2c334866d262a34944d0400ba5fe529477a91d91486002c4cd4f4b9e961dfc890890d1dda43fc967815510062fc41868a1707ae1b846d94f4b80961dfc890890d0ca2146c9678155015239d45f88137061a285c1eb89d708d20b34374887a9e7701343bf890d0b5a01143b18eed05f631a43368f0785f61dfc40180690f2a08248f382689ddb475497f8a4313363b4e8b58a3e9c3f369c3f08bd7197d217e3bf804d02b64b3a1decef525fe529468d91d8859f01341de80730232049c45282cf0282373c26fcaf915f62bfc0218b02859f01340398119024e0ea448880af0d6a1acc3498d45008a472c3b18e2f059e4fdc26f8b4b1a622d2226fc5d12b9e42149b842cf89be217c16782cd2796128c0e590aa859f127424d81cb059e0b2485587b690bf11ac41f8eed0935137e23884170aa61fac9404127824e2ae21dec04d09be1acc35a83bd1222229436b86690cd619b498a82f5187600348f892ff1dea476452187ad1a8a3c1c4d088c50ba2225c76942f585ea217a6a2cd35076a073432891490f0e012a6a1c3b5039a350a4fbc17709451de648883b52cc11cde14390ab0f750ef626f86930e6e22941de4737914a013426f86932a060526481814889bf013433584df27261cdc9aa93d911b6) (ReplayFast.packedGroup 6 0x503c7308b7b16e647d456840db81b6229408381bf809a19ac5008d9f04a227e4782901b159a4d945644107820e01fc04188a501b6002c02681bf1b3e09fc9b48f05118a52041458669133d09fe3268791008e16b41db91470dde45220dfc66b0099041e02681070cd6229406d81bf1b3e503c1288f051cc1094658c843f284107a62dd84f514de519a0dfc04d020e19ac06d827f18761564026866b01b6545498a93970f7e269c8354107914a036c005804d0cd6367c083823b26d23c14462948104fe30ec35993d3037e395c14682cf03d106fe2dd86b3118a556427a8bbf1d69041e0268791008e32f42d640db809a002c3268785020e036c02490ff037e020c3739146837f036c083804d0cd6002c3c28251114a08ec0df8eed0d664f4c1684251820e013433588a50511036e083804d00161e14452825100fe0424185815d0156036c534430b80fe020c185807b045207fc9ee430b89923a4c98a42518016013445281070cd61e1414481bf1dda1acc9e9830b097a07fc73b82510e4a39b4269959700d112f66ff830a84a339dc128430b973e132403e41bf8cd61ad40ad81be851309fc1858eec84ff1ad46ca4107809a19ac0058785020e09fc144815d198d0a2625e828907ae0f7c167815504a21c8a25ecf93099201ea13fc785114a19ac36c823b04fe1acc9e982d10cd6328413f95d70d6615647a18f9f27a655c2185c5590cda1cdc98a42d1861612f428484c909a61c7c168807c8a1346f439244bda37a1c8a185c30b0e4a1c8473b830c86171324269807d059e1c8c168d597100d0b3e50b8cfd061909fe008800f23b247c40068a4323aa2314aa58018820f22943c2804d0c9a011c2d683b71206041c03f91490dbe4f4c08593b0820f0c2c11e81ff1cda4414137400b809a0b3c0058073015e046409386930db6050405acaf315f650b4578400b809a0b3c486800b020e3b5c20283a9069609fc22a82d1097a01140ca83dd293e1e3405a44bd9a6a1de43c6804a85a355e476b427f880a2e9c24e81cd0329041e00582cf009a4484083843108b2115422b827f10ae012c4a18a0d1a360b4425e882d2c1e2f5a25ec5a90a1249743ca8b4915ca406c548427f809a24343bf8d45008a02d425e827f0dda3af225ecef513364bfca528a3f14864084073861d01720dfc9854107859e0134890800b020e020c03f8637097a215c4ea88a505a2148c41785168b5332942d48b228a470b3c0058107097a013442b808300fe18dc89088a505a2275429185168f2b4e1c40e8c228a132f946829399168a323c5b544bd85fa0134486877f097a31a416a95c285a32b6455f830f1839041e167804d2242041c005850910ae22940258a0d10be1e5468d882d128620346828d5f194a0b4428bcd051abe329428b8be49abf2d145918b6b15c242645554d25abb22db2284c04d121a22943bf8d35008a02d46b5884104fe31a475e92cb1cba200a083c2cf009a448400584bd10ae012c4528861141a217c9e981071c8e346c5eb90a50a1219a4ae14c1d965e59ac59b4be5acaa2c925ebc5bf28fe4c52506d5190d6a350a430c6692c05217e35986b51a35215e486878d183a16b402244bd809a2434452877f1a6a011405a84bd0b8a4b2c37691bd1ef11bb63fb9314897b21ec13fc303262902d648683b30dda377a005c04d001602d413f82d505b60f5c1a3c669226109fe02682cf121a0d1c25e80b5114a002c13f82cd05a6217c3a98f6117ae1714430913110ae501c0f58d0527ae28345fd8fd097af0b3c0269121001602d41a384bd121a09fc7b08db3214a0b4c7cf91591e0e245a42fce8710ea44c442b915900c6321213fc04d109e44c42e2827e909f0f641eb815502ba527c48b45a9a8722daa05ac00b097a0b3c0269121068e4d5405a882f1a0a22944a18a0d1fa2145c6528e0f15c102d625e82cf068e02d42d48431009a4484a2a89428dc30a2c71a45a9816a1a4c00582cf009a44842919393114a20a2291c28b0f6e33f475040b5801612f4167804d22420d1c48680b50ea6148c22f82d312861b8443087b70b511b8622f8db32c1e16a2291c0b50ea6002c041850b097a0b3c0269121068e4f4c13f93e90a4622944a185a9941a3f4428bd399273909fe486931504fe0bdc43c8f9f07ad02d600584bd00960b3c0269121068e4d5448688a5128602d42d385a9059a21d428b960f141a3f446828e0f194a357a2d4c04d016a229403f9121121a4f4c085866d0dd21b8406c813721fd148e7978a1f00f502d6486887b05ee4c52005c4bd068e0b3c02691210b52002c42f88a517ae213c23493d30cd219b489880b50a45213e42781050102142c4208bbb0cd2287c898807925264c525ebc04d059e0d1c25e885f114a16a40058bd70b8a16fc5f28469001a4754008800f23b2290cb00843f23ba268a5f2d13102b60f743369315293e0a1c692891697af44844868bd717ca11a49e98c1b10f219a43369315190b0ac42914be5921a020436c81990de219a433693150ca223046928523040257aa5ebcbbb0cd2583c898960110f22f5c2348307252601e242fc04d059e16a4005890d10be2f9442c88a508d2066445a86f097cb217c02682cf068e12f42d488a508d2056c0cc8c8517ca4c5415582a107b9321625e8347059e013489085a9001622944a1875310c2))) (q (q (ReplayFast.packedGroup 6 0x18f43098657045e22b232bcfc50b6e195c29d85a11d0e4faa32bc4290afe4a0443e93608c27011c1d89427069a07f412981cd03820d2c2498125027618f420c8ee3254e399c20b84051fca08c43a5874f1f8a2f0474386570b6e3eec2d24125808e049430982310e9e3f142db853e8c270dd411e808305b23a1c3d586130a1a407600a810a97630ec41a58417080a3f9420c8c7d008e491c09a8375047a0b645e08bb09fff0ec402380372cba39c4247826c9feb03cc0e08e70886b13e499742e185c210d482a4fe78ede1c822cbc5970b461bc27f0c3a91e553f6e3c2864724e93f4606983af0c964ad409f4fcd860e0b2416683d69f9724040034d3ba99e34ea7d9c0ad0bd53eb620d890511dd3e2e48188ef1f0f19fc84e4f7f91220c6c18c860d0d3a427a7b0c34b2266034c15880689ab70fe46ad4f59a1561c9c106820525023d5e2b98068823f047c30a4f4f914e2e2a7a6c2170ea13d2e3b884a69e8739b459e438387062a52775c7e71dd621d279dc01128153c963b890709e0f08245f84f058f961f3449c49a38022003400789a28573070415c4ef58f021722776cb3f15e22b6459d91af1545245e5fb891697632ec45b84a118fee21da40bc81714213b468f58ecf83c608f275ac393254d3a661518290942308948c449bb806600bc4dd8a109d032e0c048c09115651d865c18761165539b659584bf16e1195e21492031c42195c29b4e4797e224a610480688d3b1a744944e21a4064c6a707c3e5176d01d601780749bcf1fa493294b482f3126c25092cb08e20acc0bc842c97632ec45c34ca999522b026e7cbcb152935ae21890d69abf13847be4d4596c22ccc9ff8b208257127c095849a9a6f43e424f4d1b9006111a67ecf9f255933de2868536998f08241334cbd8ede3a4a65cc3b11da123861f088e0994b56941ec4ca38ad21b1a650c4f90965322e024853a990b1234249914898470df45744c1d901a42da5f2cb2d169e318c5b94bd786824ada5dfc20d1f81257637e895c977b0c04103826e975b169c69b4b9f808a09a2537c04b02692836101872293b711c48c949d5860209bc15888768a47148c5ba44a787564a9a0acc159094d1d863b08b7084ab0bfc24c82550569267e38c8104932f442c0824943819620f2430c1c11971217e5bf8b710f8a2e1a427c4f90a6d20f6a2b840d05460f72407c71b22911eb684987aa8f2b22649634779901e1dea38dc17b03a51bbe37990968a472d242918b268ddb1bcc84c46df818a17f21cecadf073a2bda36ec89516891b6e7cf82b119151b661d6960a8c6f426457745cd96222c245828a9f21322b52291d099155d145e84c84eb111a388a284cbef1f26083c03384d889bf15e42e644bda93e0f72233cb19087e2baa1eac8a100e50e860998048868f33dc5974341850e1f9c3db425b8e9a21da0f4c28307b906fe16d883c829323343d341419022233489e4127ab3e398208ccac7061e2b82083c921150d036e3c883b723d102be486878d0b5901ce451800b809a002c06d8073015e046409386b312220ea46e789db1392050426f40db809a002c32680db0292277ca79878b0b8e0ea486c86b32446119c0834149809a036c488800b0c9a52740a48ed7080a0ea4a8685931392128c1a5949f039a06541ee4149809a036c488866b00161934452949d0292116422b81e918761acc2dd8467262a230c3a981bf0f7e4ecc9ec41e988ae116421889110c9a5274a4a89c903d21accaf2800f001a47648f88019118a314a0f4c45708b2119c2dd87ad0022003c006902123b200643ae944a8293013406d8911001623b40a481e90d661ad461d825b061622dc975866925950c2e488864d293a34d4651425b8b821b7496582f5177a01a20f4c0db009a002c476814904b6200434593d30cd24b2c89483d702b605540428069068256f4aac81e918750a2650090bf04ff27e454b425b809a218406d41bfa886269c38d8b7a8293013406d800b020f19344888785293a19a496591290a120f5c0aa84c9142e01a4a77904881b70134005864d01b624343c585c7118622940a4810708ea146c3598fb28293052435a81990de1041e026800b01b61e2c083878b23ae1acc35a86ed04b505264eb8f4b08d1041e1d0866907a9036e02680db020e10c40a4866b293505260268149051209fc33491311016018c9498c84820f041c06d804d037e0d1c42741bf820e036c026800b0c9a1e1433581bf097a145c2e084d30a820c2c0244517a2622eb440344bd8e461c84102820d09a6379a185c04d0cd232d2167c6fb0f5109469c98b191d022baa0dfcca12c01041e06d804d001619343c888a5075a230c1b58903020e10c4a4d827f037e0b6c16682d705a6099c3de82070aa6202a0dfc46902b63b3c98a410781b6013400588a5037e041c3c8864d075a230c481939306d63c946cf4107820e01320dfc64d06d61e441d688c31206367c58c843f2936041e334960081b7002c02680db0862229416781bf04a20c2c33581068617013400580db114a06fc12882cf2a2a10c40a48a65118a0c2c25e8e6120022e847f944bd8f7e4f2a185c469010220fc98a8287134e1efc3db41bf859e22940df42d187c23962167c04d0cd6036c218949b009a036c144c99704ff4ecc98a42518c9a011c1db962908d2020c13f4107a7b2) (ReplayFast.packedGroup 6 0x97e91a8b7e84a704b420d8617076255f412f8499015a11ac8188e4e83fb520c12f849908ba310c0084123824a106c09880db0c7a192432980f30762011c09182ff05f201a477180c30926025414a957d04a622b422e8376824704941d88c7d026247ac103806903fa0ec4023826d024a106c06d80c3025a59745d881230529057e09880db0c92193c3c78cad18aa44642bc8688824b0ec40af80ad008e0fd406d86490ca604943c780011e590a56262801109ea3eea092c15f015a04920afc0db0c7a19243298617169a4f1c68b8b3c8247094c091823c829f1e24253413181e60ec406681c71ce1048e22e886081fb0ec40238ed104d903d61d88047177a01a41d88047060a170c92d853b098a00e206dc0f30762011c09d8c8117c632e405680d10186070406d80f5026203f414a814f092e048c026800102bd125e0a7813101e632e40e08047076204ec068877d1e96408c00891ec8247048c0afd1470a7a1eac2bb8bbd00d1053e0798047076204ec06180f51972070409880fd052a036c06880ad17c6320401d84f9092e053c091c7910245053e0798cb9008e0ec409d80c319022f8c06880db01ea04c40e080fd052a00ec27c84970022438c0d59147029e057c2d3820700d2170c79c8a01285e523430c86cc892f01340009205228d0a5630a84f72be504c607a80f325e2125c06d8047076203cc09d80c301a22f8c6408295009a0004098856105fe01a42db854109a64faa2b0c49701e6011c64083b102760344026800101862f8c13691eb03c600e410384f5265e01a224bcbe3008e1df427e853f0b6e01a41b7c20705fe47aa14ac08301e632e40e083b1008e0a543c888a51cce321424b92d5185d0a5606d80f3008e0ec409d80d1015a320409141318762011c18285bd04da47ac29f81e309ea00e2091cb89278e41aa07ac0db008e03d4799859f0b2a1d4c3c4878f0efa1e4429c84b5291103de0218b5881eb03cc65c81c1008e0ec409d80c319021b0407e8295008e0ec40798cb9038203f464086c117c603d407b40fd83fa4c4c00740f7808e0ec4079813b0186034445388ab01ee1e444d540f782be47b207ac6c1002e004487188a711461afc000814f265e57ea06dc0f501e6011c1d8813b018603445f18493012a32e40e084f50022438c17c84f709f203dc62c80db115903de0798cb9008e0ec409d80c301a22f8c2498095038213d400890e305f213dc27c841b0256241445640f5808e0ec4079813b018603445f18493012a106c82e959b00d103ce1d88047024603cc1b787890f22000407a932701ee2f8c098841b092600dc27b8c7d06920474103825f00d2126426280fd0ac214e2132c5810d1103f607a80fb01ee03cc1b787910002048c5f1816101fa0ec40238c1505f20b5c13281b303fa01a401b84c50aa2511260acd0708d613ec20283dd050e0a340348037098a3b225f1c3b1019a2ed60e38eb28ac34fa4259856f0b2215821b9cb8316f22ed45bf4131a0f60dba07ac3b106de04c407a8c1517c6033408e837320f71e443c7878901e64faa1b9c41b2906097c1b98498a0e713d429c4be3982a03cc1b787910002048c06e83b117c63aca60ac123182904c60918131182b03442fe857d284d04c6079836f0f22000409180dd0762011c098914917c7073460a413186de1e443c495fd01521e3c07981230762011c040807f034607040d28eb3015a0334813806717c6143425881311c2e4faa098cb3d20e604c461e8686a0e72e240189030a0d740c459e4be38346409c5f180a520bb131482a4c15971230525f1c1a3204e1e245f190558af214e260acc1516cd40c632b85ec982b2d6c6dd8b4c97c7005c65d46578ba617445a0449383fa106c9ab436f81e6048c1d8804706de020407d80f90382057c8cc8493002e47ba249c12307620dbc0e08eb3019a03ec07980f9008e02048a3814f040e15e4034436f824a03cc09183b1008e034406180cd023a124c052836f0a7a13d427b8d0702160be45f14493802e07f48978c15001e124c27d91ec86df0294262847100d20bfc1b740f382460ec4023877d204603cc68384fd0cae030c45488a7021503ce3be83b1008e4cac09180f30346070403c8eb309f2033429f853d0aee409e238962500d1408e11882f904d93ffe27e8fbb8b6e14ea5e0d33d09a63762091cbc10efa048c0924f2d97062cf45ad8b8716e21f3c4648df49783011c1d8812307ea194c7968bc106a2106c9f543f587ea1e240af4f2d860a1e3c5e091ea9dc70ec463e4bc18416048c32983b118fa4fac3c7812486df2ec4136849906de08f25d8c08300fe0be41368c590931195e1d880471d6614fc29e81c70aee184e238932300d1124e01b810b086b07f4115826a824b0ec4023834b069a509c0fe812504da0be4248848f1cce04d4759863d086a124c68388ad01ea00dc27a932e892718f407c88ac886b0ec41a58047024a09b424781352332124473382f9060a0d340fe942718fa124c68380f3086a00da249c4fd0ea20dd641a9360824b0ec41a681fd06961014a138c7d254e011c1298125248e04d475983750c9e124c118874b0e9e4cbc7ff8ff508d63f1425085b7122a14ec2bf8f2c89270ec41a681fd176104961d8834d04a607f41a58419082e1014a138c7d254e011c0e681c10926399c092813b1dc6)) (q (ReplayFast.packedGroup 6 0xec01a88a1114633448ec92ff23e222643d594a50f16191c29e8fdb096a35ec4ca47ab914a290c48784eb0a2e266c1da864b11861bbc3bf8c788aab193484a4095a68e22942aa87ab1336025479d800d001e00449a388a325fe00d4a798d43294a187c52f455594864d1c2aa87ab13360ebc51f830f076e40841bc91d5087e22845e691d88aab475452187ab1336423430b8011001e003401a8d07027a04ec2aa817713de19ec0e947ab812a3cec006800f0022185c9a388a325fe00ec01a86230c42529484a8a5e8aab423430b8011001e003401a8d07027603440568a3f01d322641bd917a812b0254a529347211a0044007800d006a229445088a31486476497f88130c3e188c52f899b1a8619ec8ea80e923e102564218095211a4d1c30b800f0022003401d80351fb6228445b87ab0cf630ea04ac843268e4234008800f001a22847ed8995215e15543c891d5204230ec48280951e8a28fc69789a28aab0044007800d268e42347ed899511424764421846d0aaa40844529367148542be9a3908d1fb6228430b800f0022003401d803511861eac4818c3a8aab0044007800d006a1e442aa508da68e185c0078011001a00d468389fd211a4bfc30c861d14be266c85c813d039a229445091d5215e290a85cd347001e004400689fd211a4bfc30e899b0746290c1da91d5114242be03984f3215b1a8c61550958f164252846c8a3268d41ee2e38538a0d7228c97f4e43919e390a82ec063050e4a52762c9091d89409e3f6925e9ff32f045b448718c96011c73383b7101e020403f914710e2496c767cecf04dd30be3628c2f169d3fd60c0868e9f7702dc2f64e538862394a7a5c6971ad93cd620d87f323813cb62be834f17ee17ec3444f279146229469a81cd2a32350c04093de839f451c0408f330de205ec0e744759146228432687850b8e243423a89c901060ea489393071e1f168429f4ec98c563b22779c9110c9a5272771cf9f03021c9c2be84af261201a2768cddb15c53b262d890b89c871a8c6394e39834a04f2716c57d0d19388629788f69c1f20349124cc987ce383a642c69716b932066b98a84985f30bc54b4c43939e2d421cec39d161930be58c8aeb26fa30569448c9e97d30a545a74be395b233fc5984bc196322bac67f8b5c897b240420888ef18aa2fdc0ba84bc93af2d1444d8b2e93571a8c7be4865897e4cc23a6c3dd07ae067c4eb474b88620f5c36f465795b22cbc7318a4b1661149e2938657165d1b7e7878f348d833c9c575461396a62d743e28b568b2b3bcc5a045618dea12fc3b293348a5f2b7421f8b0a8a4f195c7214525950e2d0c6b98b0889d33c3c62644c581060c1a253d2852705125e56f869715b9124e96483d887eb0fd456f447d9c5a3cd447b43f5956e29f456a8ff915a50dd646688cf16ad0dbea618068852b039c3108dba84bf192c36f425b841a01a212ac7f3088d094e27284e9173908ce5b28b6116a2233c63942158a4e012a0fec6b725e106fe47784131c2d04c65798ad3157239a453f412da3a23ada01cc0470762408c09686490c7a193c01c412d8a7e58a427c9300807304c402383b1204603cc01c81231f8a070409682ff23d60abc251412d81e600e402383b12046048c7e28459051e067c0d382330262399c07a874f0e9638843de812c824709b413582ff042900e68e888a9008e0ec48118039257211640fe4039a3a222a402381b3026203d41d89023037e094c29d84b509a601a401c826d08fa07f460684591c9e47c452f916f25fd00e67e281230071094e45483b1008e1d345f4826d08b20bfc0fec04703660ec4811846b0382068c09a8079018201a426985811fcd04c607a80470762408c07984870912332413691eb1f8a58a40d18459034e067c329864f0c9218f409a90e7122a04c410a815f024659740d9c4f9099214ea0afc069185a38e2098c06700c6082406c8015251e14ec3a692950abe04b63328f3928f503d602383b1204603cc182933923d608b47e281c101ea04b403182b105460abc12a84a32c52242448986490d2104b602380f3060a0ec499c91eb045a03d40e08069042a048cb2e84f9099214ec09682b90946068c0be8134825b21947f34123876203047fa40f580ca019c2e1821509a6200c12d853a81e70ec402380f30262048c3be9023265604b4034815f060a4ce48f581b31f8a070409a80c301ea13e4b2e41b38b863ffc418857f10ed057e06d86490ca6057c098812d00d203cc091804707621df4811864f0366030c7fa800d178239c427e8fff1c4215fc0fe826d04a610147f2825f0f724d8212fc04702461df41d890230366030c7fa800d01b6194c0af864906e9094e1d89035036507f6247834a836704c4096806902460ec4023877d2656036c32981fd036613e44d541fd898a26aa0d9c1230762011c3be932b01b6194c4d580db008e048c3be86490c9e37647108ca082bf04c4096806902460ec4023877d265615e477180c3012a13e4262853a825b048c3be836e824704c406d863d0c92193c32983b1008e049420d815f02461e24297852503fa184c03480c3025a081c0d98493204e54048be41fd876231f4000841b076204b40fe82f909320b6c1698f39252a097a0fec0c30926025409695fd0002106c1d881fd04a6000479c8081107e097c5d485510f69) (q (ReplayFast.packedGroup 6 0x3ce479f508d950e2a9458e8b2f067e2d12835c2a1061140ae1cb8524a0432b646848af0806b193c02380349f8b078c11a4f3b855e3efa790c9cf16153b4e8db8b06858f23d416388f8987f0ec461f4ecd928e248c0a394f49b0f1e246364d7f8172349a683c1bf19471a046164c43875224444614a438a360344aa3928c930f1fa44a1c7210afa25da463cb291526399c55848bf8d023e3245ec6a314091eb644986f32aa91bde6bf8b3a8a4b261c5a240d78822290c48189051202035c00980150dee1cac4638c430a4a032c451834b21b60e5c89388bd117e019c2fe894309b6055c3d689a3810611a2292c8c7188610c452186f70e56318c4808905120627f4292491791fa245c47c4525914a228c6518524918f1bdc3958c6301ae00540098a431202241448189fd08221ccc4d180491146341c53483d9118e1fa445288af116211a439080810f5a32fa683ca430822035c053916c918f10442138063118d1bde45186f6918f019c34446f78dee22845a345259e724d4c29246f7918e268c37b4c798862273a4d1c0d70822361c1068e188def10444fe8a431206318c63c834b032a0f6421886f6918f290c4818c6301ae240448289fd0822268c6218431118d310e06b8013082230f40538e5f21b5231e79c88c70def229462189cf15122cc437b8adc918f005400980cb1b0e0d2c86d83ad072e019c15882a3107a1d340ab8469010615743dc88c71a0e37cc5ac8a9325d22b9a683ca9116ae4ba45724ca39e724d4c1198ca316622b647318a4a9947328c4e78adc99471bdc4e78a88984b30945474c799166290a612cb47166e2b8c37b8b60922f233c4098b5881af290c4fe841111ce318c87480d71c320a8c79040d7922e079415180d702fe45b206bc0d700d20d2c86d857d117a1c82521cc251486318e33883d4984b104447785811336004c52f8f8d00d2420405392ae94bf018c8704a43882223bc2c0899b21d20a9c70c8069122e05fc0f290da93fb10441d790a706920d2c1ea80cd018627bc151806913fa160447749fd88220ebc1a580c30692429c1ea80cd13de07944fe82a300d2240c48288a511463ce451f807f05222ea42a887b5101a23d447e88cf0a5d28fe0b08a6908d20f624fec07d00f601e400649ef882228fa4d1c901120a240c2088b0d13460ebc85383d516161a5c46789ee934724144d189fd161528fe966913e934710444828903161a240458a8a810ce2268a4fec90512062c3434b88cf120a24044f7c8f511423fca4d1cb0f07aa2c1c585889b0c4e1a5c2e98fa3160a1b1c2d385e90bda12d4056834b224e22f445f8540933710444778c0d185a1ffc0ba8bf7040a109a4c8cb1d15062c6c6a38ad6930b2254990497b8d2e40fa352c7cd07fe39622c6c7cb134d13ce65185e8877b31d4412858d0e8506b63f4902a8327587c0df4095801a4d1a01ac5c70f1e14fa008c3050f1e38fa007c145035a10dc35280e50325003645091d9012a297c45192ff001e0034008803500320ef4721866713090ef68ec88a325fe003c0068011006a00640398e4309e50256007800d002200d400c88a123b2204c45091d911464bfc34d872b11ea0044007800d118a233c4f78985007719c403940359146003c008800d007600d404a94a50aaa297c1de91d5114a290c97f897b1322261433891b923e12646008800f001a0254a5280350076155452f83bd23aa229467f8a4292f7003c008800d007600d404a94a50aaa297c1de91d5114a290c450807319fe13ca2bbc78b114221c204ac3bd114a0044007800d006a15dc45180951336192c4bd8991015e0edc407497b91464bfc45091d909d6229452183bd23aa25ec84b40959142476445192ff114a290c04a8517204102562bb88a514860254008800f001a039c4d189ef0ce2292c27949a38f1a15dc1de91d5114a290c8dc8a5f121a190c46183ad1da5265634a8bca8aef003c008800d13fa28fc3b9807309e615dc4ca85d3134528fe0078011001a0ef48ea88a5148630944868a5f19fe28fa612c011001e00342bb899513fa22848ec91f920d528fe1ea89849347226c25f80950bd115de28788a5148622843bf91d9184a28fc86390210aee369c4d186fb213241aa2bbc00f002200344fe88a100e613cc1de8c25147e1dfc863857723e2225c2e980951a9115de3bf89010fe61c8426c857700ce28aa612c00f002200344fe88a100e613cc2e9877f012a30944f787f3113e30ee8b185e8984b003c008800d13fa227c4528a430efe0ef48ea83f91d990ef67e28011001e003401a87ab2042229452188a1077a1e2c3bf94a5132a41ac8ec87530442318a1dec8a123b2228c97f83bd294a30941818c3b256e01ca61dd4a5012a3b1c27943bd9f8a0044007800d006a1eac1de8a3f11464bfc1d4890f118622844528a4300761554a79864714be266c4fe80730a4e3cdc6a34c259f8a0044007800d006a1eac45192ff121e22848ec9021114a290c3af84eb044231847a8874318f2268c40687e110e91eae3c68c24877b02543d583d509e630ec68392ff0d4622841de4d07987652940078011001a1eac4fe9021064600d46838f3b132a0cfc4cd83b50c7e4ec279dc00f00221dfc2844c3b8f560f540078011001a27f401d80350aaa53cc35f899b1a7a4bfc31d95f28f5740840078011001a) (ReplayFast.packedGroup 6 0x228c55188852a2a2afc3bf837d23460d1a37bcb0708ca2cdc37b8975157d1bde583846515462b641c08b37245a221406b8e0315e118ee45180731662185c5978b370c762c6c44184eb1bc518ee2328b370ca618ec4528a8524222a8a232c073166e0e5c43f846526aa545406b88a50dee592c451939f2a5e1cd679c88fe8def0e5c59b86f7114a2b6423293552a2a035c6f68af088cb22942324733921a2ccc32bc69722891196232836b28862b640398b3110fe195c58387330e6a399a399c36b28862afc2328657160e265485a8732932b2b641bd87871206341c2d68e628e670daca2184650cae2c1c56c8073166221fc39983b7186e1cd66c18c9e8e672ccc56c807316622a1472688831329195e03983b3120a38244518c3726a6195a232cb1b0e662a1458d8ad9166e228c2328b2e8e670daca218787166e0e5c1db88a3165e592c39988c3120247c43ad8b3a8e67228c597807316622cdc27586a31106185c30443979d72510c39a839708e22c1c8988af126aa0dac55188a1114a322459b4397872e3ae49aa87330f0a1934a2188a515b2310c58383d51662228c8568b2e9cc72b644518e6320411cce75c935528861ccc8ff5211a45a2b641c29210872f3ae49aa9443072e082c39a820d00d23de45428aa311422cdc452922d15b20e144519211910a0d1a7bcc3af10d93bb61c28da8872f3ae49aa83971ad71f847bc4397967635ac1cb8af09ad72ccc75c935528861cd476b8cb52266515c5838a85032a0eb41ec8d6b15450e5e75c944306920e5c1d48eeca403127425182cd06113bb658383c3075a3bb275cd2010e6a4124a8a909d24f23e3445f8eb8a4170eb41a54eb982fe3ae2903c3a925413ae64518b33166254544418b2f0d2a0d2c1cb83af1d722b62824c7e9181a060403482af1dc64122900c8a112022cec43f8073166e2cc44098d8311e91cd645080731662228c59786a324021cd403388831c2e53a2902c5730afa06b2900c7350fde2284039806700ca21fc0af951501ae3eb47c588a3114a3ce47154735a6aa1fac39a84d30f0a1c8239ad35528861fac39a91ff914247e658d8aa3166e220445188a5165e13acb2f51f19102323a882c697220905264408148a307167c0d280949dab441c2ce87b6908f20b44178094902b1d6449c8ed52165057e3c2815e8df31d5440a95ff108d089e37986f9044d268e4e78b4a90a302044d1419f8fc21f8c3df880d105e1ebc416882b10a2215404a819f03323e7c8f8945316e62dec8c191f915a22dec5b9819909460bc455a83b3170d460e3798aeb07ba118c6139183156947f662f8b5ea3f30f7423151f188c210c440693cf11ed47b694288f6a1e71edc2ce87ba8aeb1edc3de85750ab942d64519352a08315f42fe4f878d064b22768c64b075e034409d4d8392061a5c5994c819f0e22fa5f1d0b516a5245e5948b2d1646010c592410791460f543439041120243cc06b8f390a4e245c9a98be3020e2c1c6408b32820f3ce48f6923f020e3ac44e78d8306a610fc9004d83924247e454988a910262a3a5f1d35314f62b146b98aba93a30f741eb819f08d1137e26f9146922f22941ea90f317c60f543439041120243cc4e8891715ce2b744508ed0922f0f5487990410d0e240479c8d83161610fc48b88a116a9360e1ea90f320821a1c480852713a23ce48f886190c161b2406e81ab1b0633fc9ad8b14a3e333fc58449d19e722d4458688cf13a141061ea868701ae410445191fd23e24f0c73388a11a8947c68fe83d50d0e035c8799041114622948ff91f907aa1a1c06b920123e22d045608fa7150d47c61ea90b123e148065848ad521622a028ffd1fd07aa43cc82088a3114a399c450940923fe2c245828b0b1d8e2c428ffd1ff234240f28ffccff163e2d045028b54a3fb0f5482088a30a4e229456c926d1cce2284a744be3960e2f8c59951f995ba2adc7d38a7ca3e333fc5444e299c5223ba8f6cac316a22484544504187aa4102879c3d50d0e0ecc2058edb120a160487988a10d1210c40bd84a3060a47b48208916a3df233c44951ed96c2534c5aa51e98ce601ca8f2c3d929de47660ba80688193032403c51d7a5960f627c4cd3d166d129e2538b7a972739d465241d18a4e502481894e881634e140e8401b912e174c3148d270bd241a405b80b10035268614683dc85270a4c3f089a106821ed43db8095268a3e245e4817f2499136e26d8b9300f147565a68a950c462caa04bca95237a185c98c8b2b114e025a8e0c7230e42083426b8068a37b229ca7b51a78a9e02528cfc2b10421466654a8b3d0c522caa8c5c697164145ee5af869716a544f622c83d6906f20d441b809485a749ec169912588b202520c7d12522f644f40c78ba8a2f7106c4848c5502f6309a89ec8e7227945b65a68a4b16b544f61d2913d04164b7289ec41b234d449620d83a511ce449463e8349018e082c5d48c5525b9449620d83a5069601ec97c51059e7a23d2881c811170501ee2c0807c80f301e403d50fb81ce292a03ec3a51e5611c41b7407b80fa01ec04a50e996b62ba45808b4d21c71a8c6de418f80ca42740c750e18fca171443950d980fe0a3c868d2cb08b2127a863c1cd0c9e32e2767c78d0c9622940228ecf04d9430e4198831012942e63518b5ca15f255ca928b9aa12b242c610849c9e7f))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f1c14795fd02a61ff439383652bfa4f1c1f28347113e2b3c003841b051e275c4cf8f2c82a70d949e38347113e2b3c003841b051e275cafe943706920e9c0ca82e1086e054a170d0291bce3cb20a9c347113e0d94567828f278e57f45bf82e107ca0d1c44f8365159e4f1cafe81531022291c5ad8105210d0f961a383652bfa4f1c44f8acf051e0f9221bd0c513350f9639182e197ee30b2003c28f06ca0d1c4eb889f159e4f1cafe815305c2108c616800685c30d1c44f8365159e11ec4eb8153108657f49e38b17051e2d9c51689e92a020d245598379072a0ba454a94b1036e2f0458090d708f20b8421b83e507ce16ac3674bc1923a266a23dc15310860d94afe93c7068e227c56789d708f60a3c5e08c2d17d2305e796872697d30d1c1b28ae9162e227c56793c708222c0484e83e102a657f44eb828f178230b45b38727096a134c5958ec9152a2fa48648ab297d30d1c1b289d716ce189444f8acf051e3ecc8d4400790861c9c48e800697830d941a3889f159e0a3c5fb46d5962e33fc5b3447b923a32ca147c47b06ca57f41a3889f159e081410689d716ce4f1c0a98bc1101a204c4088b7916fe1fa49c683eb0f6e2d6c14786970106441c7f386d497830d941a389d716ce11ec44f8acf278e57f49c6910516b5291e1b289d716ce1974882447b86ca57f41a3889f159e081410689d7278e054c421888110fe266c2088a470fd21ff48408b7f10720d2c48e8485102211ea523c34706ca57f49e3889f159e275c1068bc916b62d9c43f8697148e320c61e4a4786ca275c5b393c717922d6c34b815310fe05d4034857311ea34c440689f78f6a2dfa4ebc347113e0d9456793c713ee2c04afe866b16b6266c48589d716fe054c4d28ddd1e8255fa4fbc365278e57f40a989d716fe2044504952a93af0d1c1b2889f159e4f1cafe81530fd2401458b866b1c2e083431d8fc113ae58649cb905d0b3a441a4ebc80d1026286c5bc876f0ae1099613288ee936b108c714498b920a106c9038f8c86cb0d949aa8347113626d45a9866b06ca4d541a3889b2a2a035c4c594a910fe228c8fe89d6936b0d1c44d83652a2a4d5406b898b2952228c4e789d693170d1c1b288a313ae226c9aa815313162d4c72188a116d5262e335927716be37cc5b6436591460d94450898a8b5b240c2d6498b868e227c560807315861a8c0a98ac910fe31ca431d20520911db6440909886cb054c4218347112e0d9445188a1169e2dec0398d0d1d622d721b2c8a306c916be7da8dec86cb22941b2439d8e4213340344365873a0d941d7841b069603346168fac86cb035c36f8364873b0bcc06b887f0b5e1db436f8c5f07391db617980d7120a52544ba8f3902a6210c78645af95b6035c579844906cb054c179884310fe22849e642f392063e2c39984231859054e1a3889b112e227c441815317062b345b78b8505e62d944c5890316b2228c5a586a306ca146c4528a931a8e2b9a1b2cb4b0eda1e14780937085e7054c5c182f307aa1a5c5ac42f382a62e0c17986c5114626d2179c153068e225c5c2889f159a2e0c06b8aff05e6241464a42f3868e227c0a98acd17060ebc362889b16de220c4518c37281222849b84153868e226c1798b7126aa5454480836516be16bc3c588a313ae054c60b8a8c82a7226c5b888a515c2054c14a8b528ec7106c62a886313ee0d2a2d7c34711360d945af8b230c4a4d54a8a8b7102a62284451917b0fe10d969aa952f2a290bce1a3889705e62e1ca2188a10efe0d942d7890d114627242e3864d0a360ea489381ce8b5f0d941a38897170e22840398b5d16d216bcaba8763114653cc5234b97852a2a5a523cbe9152d1d8e1a388970b5e2e1c45080731ff116be1a388971f010d961a38897170e22840398365121a243c5b488a5068e225c5e04365868e225c5969443170e22845bd80730efe2204452957506ca01143b18ab521323eda1b2c8a30a362d3c79c8a0485e70bcc1a3889f159e1dfc48087f311de0d946588c2086cb1fcc48088ef0efe0d9489084132592041c52343658fe624043bf8e1512ed0bce3f982f30efe3f2c39042f38fe60bcc1b28dc716f10d96395836504162acc17985af2a5e1fcc3908001172d16be79a83472a5e2d9c816876b00021e045bc8b5b165616bc3128ec71e810bce1b282f316f23cd41068b172a5e22a45748bc916ce311667f8b5a85e73cd41b2820d04162acca9785af05e62f245cbcb7f16ce195c5ad42f38e3a083410587f3172e20b462282f3220e0faa622c4112c220f642be91d8972f3cd43f98b970f6a32fc5e49107010616f44d7c30710ed16be58b888515d2088462243659e6a1fcc7df89af1f96001c5bc8ca32afe16bc1b24ca3868e26bc65187f31f96001c25a952f0f02516c1a4834f072a02b4a5885ea99471fcc4d785710e461fcc4d78fcb000e3efc5bc952f16ce000477f8b5b0cae2dfa644c0cd132b0e541a5497593361fa4606800703023d62399cca311dd1bde06380788c771ffc9ed45218a424d2a232c19506950e5e5e58ad8868f2cf44508b3d068e2cec2328aa3166e0e5c59c8e4b18922b621a3c07316622cdc1cb8b390e662cdc1cb887f0c76229456c834728864d543bf88c30752592c38b8b06868f18ec45284650dee0d1c1d489df23f10d1e31d88a50dee119459b922d15b2) (ReplayFast.packedGroup 6 0x278454c8697087e08845628c4d22422ae24f0c6f30bc6001c40a830f23dd271e5538add16aa2c2c8e38ac28ec70ea420d876311dd205629288151146149a4ddcb530ba62cd240ac8a519a22e7c292804d0f161dcc3c683b91146138e5848adb154a2d1c5098af2877322342ec8b1f154e2b7484c8b54830b2b6c2ec8adc81ff0164668804d0ee60c3c14880590a4a1e2c3c687530b1603fc0c290051a0a0ee489d8523072e2c945568ceb166d06162c5804d0ee61e2c292830f00b203fc0c2878d0ea6138a0c2cf3d08920612271c30f09c62a8c7b78b3689c750241878ecb1a8a20544dd837d179a37c41ad835d13ba2c9434e89bf0c12087410c80eb09c5219624781c1108e4ff207fc525009a1dcc2c58edb0fc603fa40acaa1154a338c556429180b201343c587730b162c8c5b588a319a22d145028b3483e301343b9852516aa448467f8b60816b174c25f86251bf90166451804d0f161dcc3c68059173e2f7c02c8b9f009a1dcc3c6858b117201645cf804d0f1a0a4402c8b9f009a1dcc3c6858b2a7201645cf804d0f1a02d456a8ab71536289c56940b5809a1e342928059173e13ac3799097154e2a7454c85d923f5016602687730a4a1e2c29380b5224253a4026878b0a4a001c02c810d0ee61e342c58865141627145918abd154229345828ad7164a0c3c1be8d81098207d40f889c7067602cc40a4865816a01343c5912128121dcc2c58bed016a01343c5912128121494367c00710c902d602687730f161e342c580b50d9e21a445c9539140a32a458448b995f254c45b5486991722c8a367c86916691496026877300750166026878d0ee61e2c2c58525173e1b7c33d8b9f1e7a240466788ff0d9e203402c45258a4e278457e8525224229bc5e089ed16362a145518517166d27b64f68cff2785149657e85252b9e38ba292c5251782364c57e8bcb14f62a1453f8a7915024a6c6964bc1956e2a6c56c8a7d067e2b5a4f0c9e115b92e7e4808f87199d27865a98aa715862a244f08b3090d32afc583886915452bf68468ac094df2d7c59a8b4515c242c45464991810201fc42048b9957a2bbc5508a27160921a65138af085232b041488aa4884b2c2c21c8af485232bcc5138b08815702ac03c418595722be488a8afa809b013462a817f0ff638645e4858b0fc633047cf88a3030a229408383b90a4e001c2c588a124163414b2d41858b1601343f187fb19822f244518f391c32149c0c2886918aa05fc0bd81751f3e1efc48088a1114a0a441a59127075222e41838083228e2642148cf39052210924ebc3b911251096682852706ea0b2a148cd931f9a29a41ec83dd0862120422c82911186004c408810b084a194c9bf95aa8ff313847a6452d95c6468456f452985e22a9a07fc3751a0a0b2a01bc0ff006d0ee69708afd11ae2d5a165c007112506160268c5502fe1fec70c8bc90b161f8c6608f9f0ff21efc45088a511463ce429381850596297c7bc834b2416264400b80491172137485142cb9202061443d804d0ff638645e488a30a4e162c3f18cc1114a228462a817b02ea3e7c3fc87bf05960ee44eb852d010616841ec83dd10a20a4425180171172137429b43b9914222941dc884105b60b54534849f0e964fdc36742cb8a4e162c68280070a51061602687fb1c322f2445185270b161f8c6608f3911423414452800718aa05fc0bd81751f3e1fe43df8901030a0b2c2e48991077214a60838528877322941dc84a314dd0ee645088a3248a3ce445283b9076a29be428912927ee1b7c36743b986f2228c45288a1211a0ee4692849f08624dfc523cf89151d2646a0480d71ef20d2c9058e2f205630944ce8990859701343fd8e191792228c293858b0fc633044508d05114a31540bf81751f3e16f416589d714be3de41a58017009222e4286853c93af228c29388a5114214b41ec8a690862025422c83750d9d20464508ac9061e40f2367c8a31e72229445088ff0d9e2074588903d16c233fc5aa46cf95ca2c4c5b18cff16ad14b668280070a534fdcb2d439788925072165c007020e4fdc905965a830b228c2938cc11e722284452817f02f605d47cf84b5030a32ec294852d002a005c4618a5f072e0b2c0838f3e872f001ca799353072d0b2e00383b9026e042c0d1912927ee1eb2026c90111de01340338cdd0cfe19d4341857910e60b2c4528fad01ae1b7c40688a30cea19fc36742cb920221cc40688a30a4e3ce42c582cb1db60c1479e88a1102240f49188afa902322944088ac715562be4a9d8ae0902322946c980071aad109653786548597060451581070849013645188a51142240447781810b1601a484e8c2125920a9415782ab10fa21d475e804d0cf619ac2e380070a4e3cf416588110f5925be5a386a316a9227e6778b528f5b364c3d69538902302bc5cf42cb859608f442080171bc101364808875101a229436f88a3009a1b3e79c8f3d11fd013645086710099162e3f9877f1202250a1cbc58b0bd20e5c597458b800e17a454242cb85b20b2c43a4171882201841ee80a702e227ba254c58b04f2259c4b780710d5212a22e5c17b0b9516ae0e68913094511ee3c08e8288f316041588ea11006202221bcaaf0f8a2aaa1f2c5811f3e47921b2c4992b6a0d1eadb83088667385c20e9250851f0bf499d415397f60ccc2f7400786ca)) (q (ReplayFast.packedGroup 6 0x2ddc5b786f301b62ca43ab890511463d14ad68b4a8063036c450879700622784ac48b5915fe048c5b288a50d2e5342091c911148500c65668fd311462d2c4508b7716de1bcc06d8b290eae048c6479115101a17645ac81690cde4adc5198ee528f200c43318079259607a214fc1051dd2442a0b4c015132e097a091d40d170a271c9ec8e6516b10486774910b0f69036e7e9812101b62d64450807302d22b3418786730246234493f877315fe2ea476d4169876a4adc06884170695048e1a98121076a228406d8b5900e63f6c5b7850f16ee04345368a29064605a455888c71de6011c3c888a3138e24145b29377279a2d2c5c289f12a1610c440691b30dc208f4091416984420df43ac8bc92a0e0ef4878907881b704841da846d0ca6143c4508b77021a28a44528ae701b60c3c4678169118e30dc461837d16de1d4c44e86f303ea303c177829f066d05a6090810d11422ddc4528ae701b6233c32e846d145224144888b8516ca226434b8bdf16de3f6c4518b3b13fa05a45a542ef8eb2088412590f12a0e0ef41774bdf91422ddc3798121120a2e144528ae701b62264467830f1146343c5a54bc984420df43ac8dac9317262c96e4a3f880a264ca8685930945036e09088a316961a8c46788a515ce197423688a116ee043451480db0f0a3f6c69a8007167627f45b281698c3203b480390310d920b1c0b440db82420ed432988a316961a8c4528ae711422ddc56680db156208845b7875926da262c5c28dbd2ab6101494b865d147e527c81a840507ba44f40b04a3f9f1e53324fecb651696364459d41219fa604845ac83530fa7228c5a592a5139d04860908e670fa6236445080730cce246a090cab111422ddc4528ae704422c544fe87d3254a04843c29113159a32d47ed84d3000e492c3904121914a1f4c46c927f156222845738b1513fa2dbca068b91159a0ebc5e4812111be0f841a583491ef2030ca4f8a3f00fe27425e4c7d3114a4a9446c88a10ca6230c48d88a31696273c5ac8bc18cce01ca5c8c381061e35724fec8a1241d048609080728fa73fdc5c28b150a1e22845bb810d13fa2b345c88e67118e22949098ae704421f4c5664b9191422e440398b590bfe240c9bb88cf114a21aa4fec5ff162a27f457f8bc11206522a5e0c8a113fa55725c8c8a517212e7e7c386851f192e4695289cf0ce22d6257ec423069513fe27f853c94df1b149bb8c15169528de7fe8b6093db1e341d98ddf121e0c143238ecf0106381a4f0c3ad01a2504c6f2834c8dbb1b745a749d7a81e27c24e3cc631142271445193a2938b199c1ea498fa1861d42499cc2f16d1240621f8aba82b32b7c34d8ada81ab0564332942901a9056600a808102b122e6251849b033243e2434c9a5290d20561d68b908fff57743b9c37518c64e4a3b1ce190ffe447a2e6c9031a0d162e55d830f194d0b5e16b823a8523001c36280052b060a445778f4b15e914b639585259576400438b41fb83f62c62260d29f14fd0a46003949083e305341ef40ff800e2ce47068b36809b22940264059913a29da026c1f1052201343c6858b0f16012c07f88a3014601643b98b9f0a4a138c35189c6884b1a8c5534291852210920f8c42503e201343c5878d0b16228c6688b3516362a8c56c86ed165d10960f8804d0ee62cdc66888a303e201343b98b3701fe14943c5878d0096162c051896f00b103fe0f8804d0ee6240407f842525a62cda212c0ff12024b4c148c1f1009a1e2c3c6858b166a2c6c5518ad90de6426472640ff83e201343c587730f1a1d4c14880ff173e2c6c5518b37150a2afcae2922d071636a207fc8150a4a01343b9842515922b8c451896f01fd10966c9829103e2205429286f3084a001c5988db915e1109614886f31b262054292842515ba2b4c2608ab6884b013414886f31b262054292878d084a2a9c54c8a9d098322746dc4425809a1e2c4518d930442109458e8abd2b322a0a212c8a305221bcc21284bda1322b02212c04d0ee61e2c45182910de61e343a981f506fa109453f8a2719a21732212c2211b510a46026878b0ee61e342c58aab16462dac5708a8d1146145c5a241f1902a149402687730b16178c00381f1114a10941489121200a364c68289d6852310940268773114a178c00388150a4a1e2c14888a31e72502429680ff1a710a4621288a50a4a162c8bd8290892f34144494425809a07c4480876285cb185c2f641f18bc61494026878b03e22c1458f82e51506109485a8b21231635ca212c04d0f1a1e2c0f8858b08490b96026878b03e21e342c582e5084b4484a97886885cb0434026878b0a4a07c458f88cf0ee62c942c58b23160a29343c68aa1138a178c40a875310862c848c58425097a2af445181f5163a50246fe9007146e130417285b5242d0b961c3898d131e2edc49982e52c0d1096582903f15dd07c629281f101ae125c2128f3d114654bc5a08c5f16a1125e0f884970a4a01343b988a32a5e3ce405a9400892f035c02687730f1a162c45288b883e322942c5804d0f1a1dcc29289c70bc6001c40a849715c62c440f889e0892f01343c6858b092e2c3c54f8abb097e360224bc58b009a1e343b98525138e01642f18007102a125c8bd912113c3233c3d64497809a1dcc292878d0b1612fc4f08a9b156e125c8908a272ac52786026878d088a) (ReplayFast.packedGroup 6 0x1e2062c0c500f1030e061807881b3057403c40a7814e01e200ac01501b1058600a81608027004c0b0410b8026042a1a3c047172906f644e87e90fc21efc0de88a317d20b3600389a6853f321425341bd914642ac33e889d0fc206f45b28b5116c2390c5a141bd8fc21fa444e8be9018e1efc0de829196b22d547358b40837b399444c8acd1592390c560416f81b62a4a006c8a50fc222743f49285001a228c018816f139e314c5a3416f98a62d52006c29f0fd2227406387ed21561fac3f084310a4a0b342e584c105224b2c72b83471f2614242b884ad001a23044598498801b173c00387bf02de06f462b828b0f5e00342d28693134e2e1459f8b2d1ada2da2260c5cb17be0b342928431053e031c85587e90fc2244445181cb098223063f687eb0fc24b2c72b849f1f260c2487682c90ae21ef22e5c2cd0a4a10c414f80c7113a1fb485587eb0fd21f842e592cb068e55bc0b783d88b9710c460e8ff50522072c900956f11820c2404185cb0d262df2148c00705212f7e3f082cd0a56012c292800708620a7c063889d0fda42ac3f587e90f7e036c0e383b517be305460e8179093a0b7c0be90f7219a51aa60ec00712220a46002829115ed30561da92cb115e48025efc29f0a4a1fa444e8d350d0d0b36218829f018e22743f487e10f0a0b3460a8d3511462f7a60ac7850a4a10c414f80c70fd21f8445182cd09834e7ca57954f098250cc69e8ab8859b42ac3f592cb1cae0f647c98151059914967ed87e1215619f4063889d0fd21efc2958525170a2dec68694971659149629592850a4a2b348008abd19ea2b12292c89911b50a7e3f487bf0fc22274063829f0a5614942338901113239942974525a50a2994607852516ee2b3455891c515cd14962928a9b219e2b8a292cedd0a49303e7f988f6853f1f843f480c70f7e3f6c015829f08ce303cac8490192022ada607ced3102610fc3bd8a9a853f1f843f480c71fb600ac44e92850f7e0a7a015cb8501b62b345498ae7162a00ac59d42dd85160b724f7cab5169e2a5c28b8b2c907350fca75860b19c6039c54141d19df62a0454f838515a9031e45280c7113a42ac3f487e10f7e228c0e8867d107214bc4f78c018d462b6c519c43f161127be942886a90734a144d1829f98a6001c4d38b7a83a31fac519913121563a9421887e911461f844f740c794660dac3f58cb5226222743f690ab0fc23f841d48ed7000e4e148e5834b0e3e0a7c05680c71072244403c83dd07b21ec416988a309663ce427a81d097d32e145a78b7b1c862d72519c7e9113a4a1485587e1114622947cf817f06960ea436f8031146623dc409896e97bf3ce45bed2852a150a7e251829f093928ce452950a9347268c5ac49fd902611f24f7c89d250a4f324e3c8a70cb1265e57b8e6b15e5252e89786f7069513062608a7a913b1fb444e88c7a56e0f5244ec7bf113a231c8db8b3c918f1fb495b489d8fd22e1a427c5fb19e24ada40ac64924e91f4e264884e83fb18d40fe479782fe386433880cb054627ba2c9c455081610ec47744db883623bc0bf8d59185a0ac45d4858119824aa4344443b8b02127424d817b055a01a20c7c41b031e23ba1dec6ff11250b362648078853f0b342c9425f8ee2063c83841238ee649f443140db9142048c0398b591676036c5948b77117a3fda018c03116b10486039812116b1048e4508b77077a2b3412f812316b20a7ca8d8b6f0de62274ab3429f8c96229457388a116ee0ef45668019162a048c5ac8667254a0a7c48d9113118608841db8ab0853f048c6318b5882470064090c8a50fa500c645189a2803322845bb80db1652228c5a580311a6a2d94091825f087649fc0188019099e135c4518d3526ee22841de8acd170a22643398069024242acab64121813228341578209054601e48ac95128063228c5a5843b04be036c59488a116ee00c45ac81052a362dbc4008c1d053d00c64518b4b0876097c4528ae711422ddc32580db165204843798b6f0f0e012c01884cb91460ed43cb41218ea62ca45bb88a3169613ac647880d281e048484b8787156110ee1da864b01b62ca44508b77120a228c7a288c316962df4a0787531b19097e06d8b2911422ddc12f8b850ce22d644518b4b09d617646f1867b0c3e2d9212fc64b04be02b42fe425f89960ef45668899114a2b9c558837d01b6012c12f830f0c96136c21d83b51029136e06784da902b432c58a4797839a350c71c8f2689b722944508b77077a2b3426584db1132036c4a58ae715622b34a5990ab0e4e07ac600443b99da10ea26dc8a515ce22845bb8ab101b62ca45b788a30dda2d2a265c8a515ce0ef4566864b11422ddc77884db16de228c3cb84cb17091e5e5a5867116b2176446791148997236493f84ca89b71e1c74992fb0e41132e1de8acd113200646708b14877b192c06885fd01b622940b483bd01a20ebc8d590a7102a081c03c84cb030201a21dec64b0026005412f9461041615f426d416981a20ebc0258fd102d2228c05184d7214e37141a641699da20ebc3258da1032e097c98f810a8247293c5ac4031949e2d9200cc1230062048ca068b8511422ddc5b786f301b62ca43ab864b1a6a228c5b288a51696323c57389d7101a048412f85fd0032034488a8acc803317645ac92b728f200646cd8fce8243413c09041239142))) (q (q (ReplayFast.packedGroup 6 0x171c02490a2964f194c03989bb11b218fc5498b6b1df2228c1d48a9d1e062bd42758e2315d92bce45183a9153a3c0c84c8af48ca7236431f8ef90c86377c0248437114a1b045498b6b121e1efc4518a9d0a2e2bd43c585c70aaa0c2c2d088728c7f3be446c863f114a1b045f28ddf015e2c3c5788b2700e633fc309463f8c2e194431f864b0ca601cc5794be596d62364360885f1a0a10dc77c938727ae53cc2d48be0964f3be445088a5164e18dc9eb4b2791462a74450938713e22bc2589c303251927ae48990c313d6430c04a82fd10e92c0e2bc85c895f7430c43b4af195e22d7a121c24310bd2bc63e28b6295df1ab48bc4a9d96921f145a2424395e2090c5778a9d06f24f643b994f31142228c0258d05114a1b040b48af915f62bfe32884ca95f72284039940915f60c5c03b840504b92bee29382ca95e3090c21b8af1126d2be659c87c516692bd659387c516452bce6ce8bec84872ad41218ad115e30df45694243956a2bbc54e93d91572217ca798169114216a459f88a3048523a622d845d0129090e5bd8b2d17ca090c4744aef95e22ad45778b1895e310dc5788aef161d2bc621b87c516262bbe1c08ad295db22943604937926e2b1a54eca9d15a71b0455cc8a510bd2a7654e8ab5070a2a5a54ec437070a2a4e54887c5151929fe4898471093a126c0e58a57860601a2522c7750b7a21ca4fec30124a9279e63a882513cd26f603b8b00912f209460c488f8eee0c148a0887712264092300c6a9088623e223ac1cd122630fa098c1e3041d01de4508076813f1d745e6888f17c101de098807700e62bd457d88a31c862bca03bc077026201cc57a8aff009a30949e7809f114a291204fc13100e62bd45788077184a174c53f809f15ee189c49088971571027e0988af1013e01dc3c2864d121a228c4618af31a7a2ae41d6847480ef229403b813100e62bd44518af30dbe273a03bc09f0c022bdc03b88a51379180604f88a5137a34d432887870c0126f65698afb15de228c57984eb02622bc40398af50ba6388c53f4131914a04c2472c78518d904c657d8131153a239457f875d15a6088404f8fdb15de228c579881329e123964728ab9013e2bec0988a9d15a6228c7ed8af315de05a428b8a7e91cb027c3bf8afb02622a74569822111ca228c579899714fe145c7ed8aee932f192c8d148e595a62bb436f9112826330744528131075a2ae41db83b315a629fc8b58aec8263229409888a315e62394026890f121a529a472c8a315e604c457d88a515fe239457b8bff122227f2472c5ff15fe265c57d4131813e3f6c4528ad30f0e2bec46188a306d6190c3258af315ee29fc0228a0302622bb410b89970f562bfa31bc6431bbe53cc300c04b0995027e4528ad311462bcc472809f0c022bdc321890d0c6e1e346ef80af11862bb453f83ad22d62ae231bca9d137a2bec57c88a515a6228c57986f30c6d26f6472860115ee027c32188a511462bcc57d89bd0dbe273c54949bd921a1e2c461837915a60884a798c43283e465455c4601914a2b4c4518af315f223940268b03112a4f3c57d809f0d36295c5778c85153a1d6411089bd18c218843008a7f185e38aa4decafb15a62bcc34d804d279e541c4de8a45a9e638aa4dec22115e626f45228a7f283e0e147bf835e990b191c5698af3009a2c0c6ef8d2a94af228c579869b114a2b4c472804d279e2bec57c89bd148a1d5c275861f18ea183c7dc964491cb2becaad8b0311ca2bd4338809e94074a2465748e595f6556c581809f11ca19ec57b48e5919e2bec7a98afe813f35446428a7f15e2027c30e8c1c813f2bec0398af51e7a321457c800715e229fc52b85d30de626f45228a03194e328c0268c9516062bb446d917511ca1f6404f893899470d4c57f955b10262c0c4818ca308f9329e1a98afb0ba61bccb2d4ca3a00a461a64ac8a307522bcc78188bd15dd295e57b86970c4e2bec2e986f3137a29145018e9114ae0b1c04f8944990b228c5798d5115f62bc40398af50d46001c6428aed1e7a327a642caf50ba63cf46178aef117a3072617caf90de60ed4a79955b1606241437c966480ef2bec3628c2f0efe53cc8d188a315de192c57980771e7228145784c2f95fe2bec45189978d8a2bcc4cb8b031c86318c57a4739911e1ce41af4c15839a0e6c2504bffa79e19ac79e497d8b1e0af44a048978bc622840398af50d8a228457d804d0f16305444b45b5898625f42da489795f22c0c44b85d30bd212d44648bff11b530560268b030ba62bdc69385e30a1e210c60a94fd15da239452b9074984b228c3518af2983b228c5794c1595e2001c450807315ea3bbc23685d3064626f452288df11b61f6495f816d0bd92f7e18285c70f1e21f45cac7e30fe61fec6604b7d8fe63efc1048e169527199c57a498b88863892465c81b088223da460d0ab2381145603d907082970834269938e806f00dc0a580aa8a23144428a85e891371a6caa9409f9136027a438c899212120e644c90ca902f53cc43847af9132458237cc04d13151a962ff88388b9f226419b45cb8c421b322d2c6f30df115de05785768a4b225c8304397919a0e5a284c5e321690e1e1c38d5a89d30d4c27444c191321a92253c8cb1bed057644b906481971d5440b4079819601e20a8c15100f1052e0a5807882af055c03c40c18182) (ReplayFast.packedGroup 6 0x69c0d08f93260e21043d689e30fca44a2667ccb30c9a1e2c48688c30b8e333c2fe812f2145333e486878b11462284659864d1186171c26384d1199e15540998667251a1bc46708ceb810601fc3614ce1a60e165c2ae8e891082215415087ba999f424c04185a1260d32ce2e3890d0f16193459fc0491142228c0e749e38b8e24344f18c1b10f91de61a98ac10ef22b0a3cac3d52509049e59f85e3024e32cc59f81270f2a178c3c288a11a6a01cc4518b511e6e55b23cac0db167e178c09388a50f2a22843b986b08f2b22841b5807315862d5c3ca8b0a99670f545ae4b3f81b63f6c1ea8007167e2cc459c87c31cc9049e09386972b4d049e2f1800701b6049c6db812718ea22943c28b691a6a119c6aa412798ea22943c28b63170234d40934cb1896a3c22654cf392515329e07280e11739328e1ee807696cb05bc5ac8b6516960a54573471b8c961c6c0628136992b2ca45bb8b5921762d2a63ac8a1281d30d63118a4a972334345bd4ae3912a2c445c88ae28327240c0c945af8b5e2b7a612c82b0f6d307637b80aa982f110441188f6974318044a08d151f392c563118ec694df0f543338b1502de2d944528ae7114629ba5c7c1eb06752be61a6820d186a0d2a2b2cd2306a62be402680d70ac92be60398b19118a2be2593c4eb0c463ca257cc8291c5623e4218866f2c012bce70c84211c320834579834e95eb133c3934af39c3208343428c2d0bf61c9a480c7631c3219c4473820d182d1de648089ce801322840044445919e14b2004ca99156e2b241108a7b15761114451890100122b02358c6b115aa2a6c5718ae527ea1de2358d4812b2210fc358959e8a5b2b242968ab695e30b6ca264a9388661cac18b9110897b2adc55e84bd1531296e0e280948d332b0434c8a5a90c725d44314213842629ec1c28ab6926f34f454146c1939e2b0a21bc43715c22b94360863f0c86377c54d88a115c61d6454946c195ca10dc49b86c10c7e2a4e02488a115c6228c56d881d1a3a3634270855515ad1b06360893715252bb6486864311852a4e4508ae51526407c5718ad715a74e6c5724a938f162b4a49bc9370ea62b945498ad38c8e228445188c315c62b6c486881d13e22b7a549cae115ae1d5c7af493795c2184c360c3ad156e2b541218edc8c272a6c3ac903c886f1dcc12188a515ca10dc3c594f315aa184c486863f95be228c56d8f172079184e325810d11860ebc5d08e72886f22945728ae10dea2b5c4508ae30eae228c68f8ada8487236442f8aed11b2217c3098c1d0d822a4c31f889504862bd408295851df20d4c5698937172210dc451857695a7236442f8613183a1b04549863f112a1dcc0688a9d875e33a41a54613820a561446c8c1d10be01cc3098ad3087e228c4e78a9c95a7236456946c191b2217c45188d910be3be4579890d15e20414ac286c115392bce46c885f1df2090c57a810d020a561460e87bf114626ec54e8af10d8322948dc86c095733c3c42049bb8f16171c326887d1186098613081ce886b110c7474339808e10d42e3864f0672150425680c32abe04ea3f8c5a11081090e46c824310bd18c62218ed884af0e5485342439376236445286c10486184c0829585183a01cc8dc866715e1090e46c88a50d822c9c2758c1d1a0a090c84b84368487090c57885d911b222943608b2709d63be40578e231525090e5278b26820b236442f8aed164e090c57a88d910be095c3f88631153a192c0228a93020a24dc77c85171cd210dc512c2170f551fc646c885f1376236442f8ef9114a1b046ef843704862bd45938c1d1a0a4262121c105126e236442f82571df22c9ca798647114622945498ddf153a1b0421b82430f8b039c8d8410584ae236442f8ef90752041457a86538c8e277a082cef911b2217c12b88a3153a143c19f8a930c46041219fc8a5132e1e340b441059df2236442f825711462a743e28b270f7e338c19f85d91526184c4cb864b020a2e3a19fcb2711b2217c4518a9d09d61f1419f8f290d810cfe46c8ab884af236442f88a30ca62bd419f825715e22be43128c1d0f8a1fc2329c25711b2217c57c8c1d00e6184c2e987c51df253cc45188a51526142454e8bcb0d810cfe12b8af111b2217c57c8c1d00e602d4309425791b2217c12b83a915f21f145938ef911463c0c54e8a0515e9095e57c88d910be307403986130ba61f145938ef9067e2bc4329878b15ea18946ea82568ca7236442f8c1d00e6184c57c87c51df2243c3b987bf11ea203443985a7237e185c31388c3076a2a4a19fc93711b2217c77c8653067e3bcc42b465391b2217c3298af9183a01cc30980071df253cc6128af4867f10dc46c885f0ca62be477c8a93067e488c57a47c591b2217c60e87c500e6184c35189ba8f8b236477c885f0ee611b45938c1d1a0a210c63a8af10ca6229432187c50fb61b046ef8a25086e090c5798c85861e07d41774c7591b2217c34d89ba98b3031409d4c3f92260c142e39254964f30745934c2f99ae4a32579caf3126d309625f94f3076a174c057804b1aa643da60ec8d91142217a60cc61f1d092fb68618c590ea127161ea89c513d92f9635e86bb01292dd643a8ebd10812c9e5b587c516e926ee4518a9c8ca7228477c88d90c7e2a4c329800715f201cc30989bb164e24dc05c8d270be2185cae684b51bbe)) (q (ReplayFast.packedGroup 6 0x211c9e24d23874e16aa68fc4592b39343614383dc8df3227437c8c6c99df0bfc0344ccf8e421c8c26b82090cfa01a24f0c3b701a2429c4f085fd030238b264ec7f72519303e09a81390c9e012a600c5ab17a33e7c75e4bc1922630525ceca2d13d22e725c2c78322812d5e26b91f2967f1dfc33e8bf084270c8c1098a9b06fe29e259dc777228129964858f4494bf0bf448981cd0b5612847cf8db2947f019c031868e93cb0c3c5e644df8f22011c07e808309bd268e1ca8194913f4adc3398f0690d303641ee48518bf617d457c480582b62f423ffc55b1942518a3d6c62f263e17f4778804900f201a427b90548f2b045c05547338e423a4c40346f98ede000237bc0c50bf91b6e00b80868a1b143403b9495114a553caa846b1855e05f4034450d813222944508671256e01dc104820d14ca4a7c887412191420482211c467169e273c5ae42518db623d2090c1230f2a03fc128812111ea001c5c8881307a9094607f948d024607ec0398795000e094451489e514da2ac45b78b59170a2ddc3ac81f30de61aa435390392a0e45ca128c0ff00e6228c12843d5a1a62daa128ca01113e25bc351804316b9048e07f83a90246228c48888a1114a01cc37c83a1140201dc12880f7913e25bc35180f716b909466de8d9e8313204c912412381fe048c4518795114222940398f39031202b4a4784052a1506260c48a0082470ea448286f881ff1e14128850d0ee603fc45183d51142048c093c64d188503fe1ea88a101fd048e79c94b881ff048c2868127000e22944518423243a03fc56c8a7d1a7a2b6a07fc5270ee6001c18780ff261e1ac45a38e0d16911ac61878773000e3e24073861d149638345ab45bb82de2cec69e8b4a8a1b0f5412885bb0f0a0ea489788a1001a1c8c390820d09a61324238850d00d116ee450878502bf00340af442396ba2e145a78ddd1701094645284230f0a0f54128815f114206f2128c123250a31d4450825088470f54451842284a3094435892a511ed108e452842318ea1dcc2dd86db91ee1706600852e8b771ffc211c8a51142108a2ccc5c109a6150226dceaf165d108e00687850e461c84106820509b6134c03484c910a2108c898815107b1108e091842289b701cc883956a884701dc0399285114a51cc36f8c0f05e7001c618415f8e461c8450b84d30992021a091c8a307aa0bcc79c878502be108c3b981232bb9108ea5a87e9142e1c8476a87ba8247108c17983d50f0a241447689870246228c2188c750e69108e179815f000e001403b42f38f0a240c704803a82bf318c3c2863b02be2fdc3c2863b02be108c26d88a505e61e1406b853d1146166226dc3a9120a136c1a5459980ee1b7c4688869134514f6a5a87e907d61c8488384d30992020c87380868a630ebc03992b701a23274853452d81a22be2286c6f7291d138e896883e88bf1c9c26780788747071486843a187523b5c2028a3f293e523c1ee913d039a06543339116839f07d48e441bf876a07342508f770939031e94f9550810f1edc3dd859d0ab900ee04385c1018e228445288a3039e06fc7c5803b12ee01dc33d88d108bd073e4508bc113c6228c45281cf254a268a0e7c8a3114a22840e7881305d32d54ac889cf168d073e94288a51c42228404385a7039e2c6455a8b7b05d21d7442641cfa50a278c45188a51142031c04385bb0b82073c2968eb11402138c39091310d62441c8968da2839f228c7588d7d1611031e4f180c70c9a230c1d1851b0f7e021c2e088a10742073c5328f631dba07ea0e7c03b039e064c9648773100a0a9c3a59480839f073c45f81811751117e00385270f59073e451867b000e149c0e743a193c63f6c00680070ee6049c29685cd23c201da1c3c3d70267118422f8094818f3e7c02480870b76170432689e3114243fc45288a3018e14f428684b102663a4c006873329ad04ce00b8f9f0f7e297c8cf8069069e0a9c89b867b1002286c3a6807728e6129c0fd40c791423e7c2e0838702661a2c06388bf09ba1b6c94c43879f3e005c26484c714be467c89b834e82672284099867b05e632ea099c5bb0b8204cc7ed800d00e639dc347413390024a64298855d1435021e3268b3f1142278c06d864d11860e8c28d8087026629941d081bd1b3e3d8c46281fb174610fc1c38aaa8743049c40041338c9a230c28d88a30746021c7cf8e170cd619ec3408f8d0e660a9c2938007039e2744041807f19661b0c09986f0839f1dcc3d640878c9a230c4f18cef010e1bc40bd80690742150429f84ad114232cc45185990b42073c50d851b01b61dcc667867b12ee32ea667c8a51a1a2992043ccef0c9a230c667912725ce228404388a3037e19ac33d8f3d000e149c4bb87ac810f278c0434d0d8f6a1ac2667c64d199d33be32688c313c615f42a08049224e4b9c09986f10cfe1a4c450834314c9333e7998cb38c9a2284451914693c71e2c48685c713c632cc033857f145532ce4f18ccf0c9a1e2c48688c319660e8c28d85c7009a228445180731fea1a3c03181c914561bc467787e119d64c1c2cb884099df018c515928509ba429467780171e32020c75f8851183533be00385270d863a8c3d64ce180ce160451549e3a43e24342e3864d0f16230c65990a302661bc42cf8ccf000e0e8c28d804d1142228c0398f0b250a149c361801700fe) (q (ReplayFast.packedGroup 6 0x274a093c8a514822b5c3c588a3114201cc56d8add0d462b6400394f3024e29f456f8509021d290645288a315b622840398add0d462b64502903c945b1d7c6474a21918a11f2429c90d0efe43fc0d288a31442165c361885294431ba40bd8ce1231e01a2429c90d0efe43fc0d288c3009a165c378809510a60b543908723144228fc8e98cbe944307ac086837911464a34157874d0e96364c03b87798ef2287655a8aeb179a2dea3bcc37918061de473941a58ca2012c265890d1146013440680811322070c5108a1d116e06943788853147a28b46b58721142e441c3dd4a3d8cce002a516c04d1462228c51c8a35101a28b251cd0fd158128d655e8b2d1afa2c12518cac7161e35f45b94a2da16e28a65648aad15c62dea0d2c8ad0ca2012c26581c30d261ad40d381a503424a1409b8ca50dbe23fa50ec1c3121a194409e8a1d118528860e1890d0ca20ebc28d813d143b21640d286f0942b2acc50a8b709433193c6454a1596fe301c5bc4a0b8c4643ea503d4e1160127fe3c785368adf18f42b749fb838203ec09c486d90da01a24fac0c311af045c09c488981860d2a432c2c920d50dd693e837481430f1c1e78167014118862388a668adf171c92b8a5f0ac71adc35c8094897f292c1ab89ce805f00bc51644919f8e1bc21e4d1f3060638621dbce05271d00be01788a114410dee4168f2e805f00bc51642618fea3aa2017c02f205d08b6461826110f500ce48681bd1b4e21cc2df91070f6900be1168a150bb200bc01986a30c210cf625a902c845b28b439580730cce286434d872b00e600bc01986110c1e222430f8621141627d445289ff045a53cc6318a291fb628c40218a1c845b327c50341d9863234fa0c4c7530e422e2a047c28d050e055c0a6855100d1023603f8081070e2742044c7e3009a24246028acf011e0624046808911dd06263f1890911de20ac3f187b50ae63082047c7e3121230140268b71181a261c61087832409023602687e312122cac477804d12123d1459e84bf16f21f8c6028acf000e023c04683051af62aca047c04d10863084656808512123d1459e85d3097e001c2e2923716cd0236027804d08162c044218c21195a021446b89091e8a2cf43f18c05159e0c442b183e116f21d5c25f86f30f3e27a451693fd101a225c39e873f27c213940ec81f71eca3b344ab83c88113308448487e3009a170c9398b7101122acc3c79118811307d4044804d12123d142058b0106220f84003808d169a0cdc6118c210b8601342058b0106220f844848f45167a001c3f19047067a2a54056863d10ca27ea046c04d160223441888b3d000e17fcb1e408b8f1e4502044c909009a333437986f516f22dfc3ba87e3228215ba042cb59009a2d6a037d0b9169d01b64db807680d71244136826f045a4ac2029c0851b961eda028c8951e8d013e0278a5914e2354c0398667011a37946fb8a54809f379452a808b011e013c52e869b0d95013e035806d00a201bc02780531aa63e646f28a5514e21a8c04486430c9a29445028a4c811329c41db8089147206245288de714da377c5768a49114a0eb41bd43b794e2022451c87530f1a37f20c4ca71202602346f28a5514e234f44e78a3d087e310c524408d9be229d4035806d00a201bc02780531aa63e646f28a5514e2022451c8a35011a01cc52c86a3076e2974057818914d90ede6f28a5514e2354c51a808d00e62964528808f242d0236538864b011228e46f883b7011a29b46ef890d149222944f0837b94820dec51e408d9be229d4035806d00a201bc02780531aa63e64538804314c202321dbca710c96022451c83b711864a443a98dfd811a29b21bdcdf114ea0fe41bd4df794ba1a6c31094e69be337c4538804d14da01ac036805100de013c0298d531f3202343aa8a618eb629847ed8a4c811b01ac036805100de013c0298d530119379e6f28a5500d601b4028806f009e014c6a98de69be329c46a9807314b237940268a6d14aa01ac036805100de013c0298de79c863e626f2c8a314e10dee1bd94c49b5b244c24f887b038a36b26f0cc2111dd36e6663928c9b5b16fc04a4d9f860a367a6d1c7831361368602383b1039a431c8a481a3251a0bfc15c4d9f8762496a6cec40b07ca23ba6c1c78924e936061ec8d5d82a201a260fc1cd0732193c3c480471d6647442cc93108b97082c07744778f0631a2044c08914e103be20d93a681130224536806b00da0144037804f00a6354c7cc875d00d601b4028806f009e014c046cc1f1f31022623b8a4901de28f4035806d00a201bc02780531aa63e644528a4106fa088404494f3114628d48cb8a54811301ac036805100de013c0298d531f3222945208221147a0df40468089149a14763af824e81df11dc524823f114a172c526804b0a3a185c07788a3099629543118a348a3b11dc52485cb149a01ac036805100de013c0298d531f321d7c28e45cb8116023c3c5812729e6228c52e8a3514aa1a6c2e5451d9146147223bc4770702404a23bc477114a10fc5204d5bac8e083a6acc41b2bd1309612188da8c771f84612453da96a4e3431d87e90e420fac29e8e190ae1354e4508a709aa31a5c365456f90561f8c3db87b510ea21cc77582c90ade0c1c69ccc211d8903be52e861f01dd34b61528e169a5744ac0fc4025804a1b22692c1c50dd2) (ReplayFast.packedGroup 6 0x228c0058fdb0152090c95b8773007622940ac83ad11c2530a0acc82926f24d640639305237255ea06acc631146228400580091fb64b0405482430ee6236a063cb0d0d362c22054cc630ee6228c4508fe281470ea44ef406d98c61dcc45188a1001600247ed937a8013228c450800b0146056463188c700121efc3fb82b3054e0ac49b9806d06920d3c45b85fb1d2501b645188a1276a01b463a94688013231c0ac8c630146228c4508099041a0a8c15780090e421dfc63a906728d24dca004c8c701460264104804b055e080c15182a9041a019c0ac8c631146228400588a5133e133c2fa85fb00120f740558077015247cc45980c71e2a035408440c7914622949208997101d02a606393b48013228c450800b0bf617d405184cf133e231c04c82090096080c154820d00ce318c45280a92712036403b800500121c6c1da813a801314348f9890f1266226400441599146228400592b70146227404c803b0546080c15787b71766203443482d28147228c450800b114a318c0ac8185051a20b428588c700ce1f9c2e481d5272e1eeca5e807707d6079c15282a106f6012ca0d80a3069e44e450f807886f71e3443e88b304cd07560ac8185051a211c4068c63114622943d9837b02b6347c1ef84311cc207521bdc28d101a00ec169cded00ed0a360c281591146228400592b70fce286c3db9025054221e4457887683e3228c4508bd70015061645081f1030a2d845908b5f146e42da0f8c15911462284005803b114a2d1c5a48b45163a59443ab886f1aaa07c4519418598c622840c28b7b16e62cb4a0a8b810eae36320c2c69b11421dcc0ac88a3001622940c2828d0b51061634d88a10ee60564451800b114a0614146c82903e31e346ef89c507660c144cb8ecf008a30e20c2c8a311424e740c280770d3622843b988a510522254121869b114234143b9803b114623d4387852303d63c5c76b8aad03ea49720c2ce790075056663188a311422804a17815913ae4dca0accc63114250bc4518a010d36228c450800b007622943378e7900ee540cb01843111fa23e44628b9080e7233c927403b914a00ec575804d15ce40f44518c6315b6390c56e403b914a228c56d903d118a00ec0398ae70c262b7c31f8ae1086e2254379837b07ea2b740c28159220e224c5278c5f13e2237c56b83c5101a191c03b83411de23d5a0acc8a50c262b7c451863f007601cc573843715b605646888f1a82b30dec452803b00e62b9c31f843702b201dc0cf828b012a0a341438ae1112a23140a688df07c20f641698ad507f22adc06990da833f1eec3de8ea1033e07c44234159914a184c31f8ae1112a00ec0398ae7086e228c0ac88a118622b54397889f93da377c1d98305105e191c767472f800a3f847078f1a87eb22943098adf11462b6c688872f114a18fc5708895007601cc57384370c26228c0ac88a10f6e1ed42a9855b113e01a47e782a3054a0a1c03b83f5069e00144f6954287eb01dc03c80c5000a27b41fa489f8ce600ea397c8a50c7e00ec0398ae720ae10da1bdc8a5007601cc573863f086e20b4570889506f6492c3da437b805e013c452861315be228c01d807315ce18fc21b882d0b062b8444a88c515b626e42ab854f11b61f6462f88df086218141f0807706820dec6c0463f914a01cc573803b1fb62b5c3098adf11462b6c81e872f0c7e19cc284472f8c3e3b1c56e463f914a2adc44c803b00e62b9c31f8ae51b4e133c45081bd1ad61dfc309889f256e001450b8a0d055e21a403b463f914a18fc309c8a500e62b9c01d8613193a184c452807315ce00ec96b84368c2722940398ae7121a00ec45188a10e5e184c47285c70c3a26ec21b8873105a0c2a309c72f114a184c01d88a315b640f456b8a270e421c8c66784d7099e285c54d875f14822b4a526c72109ae133c5208723121a4a34524c8a511420abc154874d07ae115c5ba4a419146228451e8086944f229456b872f00e62b9c486803b086e19f451390e11dd601a2513d03d114a2b843ab88a32b1a2b6a397c8a50c262adc0398ae70076228c56d903d0f1a1dfc3c5866715362b8421b8ad715ba0614397863715aa289c03b89d3034b229445081a5108d274e1a0928c8e5f1a8c8918a7c8c2722940398ae7121a00ec4518adb207a290c53e86130f16199c56b8b1515b9184e452807315ce00ec321867d0a1210dc7508ae1121a290c4518adb207a22845768c43075a26ec33c861315ae01a4275958b1dd514263bf812790064702039c8a511462b6c81e8e6b15be22840398a3d15b901ce45288a315b6390c81e403b914a228c56d903d114201cc56e803b1c862b9a01dc04f005e229445188a100e6290456b8adb15ba1a8c56c8527000e23144dc903d024e2adc3978ae10076401c2d988f9058e142457784528c3b02bca7989e280771e2c30c861d15be29f448680af29e600ea397c8a514822b5c3c588a100e62b6400388a511462b6c56e86a3207a22847589145101a2b946d38033096a384456f4127914a290456b878b114622840398adb15ba1a8c56c8007024e2b54618807713a61cbc570847b06d632d44f18a7d1aea2b7a4e9c6190c3a2b7c53e890d0a351cbe81e88a5024e2b5445188a100e62b6456e800715b626e4284c8c5200e1a8c75888f91efa013c01786f3118a1cbc81c88db0fb6))))) (q (q (q (ReplayFast.packedGroup 6 0x39c5888ddf060601242178297986a2c92128d28d052e037c321803b114a201c128846d1bbe0c0c28d80490d4617642178869115f2af48508a7a90d3084c4348a83151a1bb453c4869861e039c1af8b2704422a822cac517164510be3c585c70aaa38fc2d08cb284a3190c06f928d052e201c01d88a104a21bccb1a8b0f22d62a32128c8a501be01349608009250a00ec451842f0a36094455d442f809a10fc360843f085e273c2ca442f887e36642174807809a002494288a3168a2d3c5608a871f4a00ec1bf88a3009a0024942884308da377c4078aa48a37037c32180090076228c45288a116aa2c2c56186371bbe084c2ca91b1154d132e5a780e9158110be2178ad086c34b045bd8b7316ba37ac56842518bb2359a06fc0091146229445080df04a219ec07b950284a319ec06f800911462294450928506c21e1c66781bd18ea09421b0c0df00124a1445188a511420d845a384cb16950d8645080df00124a1432188a3114a146c1b087110996036a388cfdb11420024942803b1146229443788e5115d146e7ed88a101be002494286430076228c45288b3116e1c4433e851b118231d448f88e511e91c4645b88b31142002494288a3114a43fc06d83610997204c1284361ab22273c5aa40df801200ec45188a10cf6037c1bc88b707520ecc1da83611fb6247c45088a300123f6c437803b0996204c5a5816f0a2e2ca2265c8a1114600247ed886f007608842959285114a2fa447a88e5163a2a1ca19803f11ee10c470088a10e4a1c8c26b81bd29de201a1b0c0df076619ec4508361155a2aac558804315690e8655680431555037e43480df06c3132c45088a3001219ec07b823f250a2444236803b06c22e444098711281a05bc46d83851b7a1f6c03b880f07423d8a1b0c67b1142228c00480f706c1132e450867b16ee2dec5b587cf112a269a06fc869047e002433d92851222190c01d88a3114a22847ed804b0996037c48fcb25168e2d5448dca0b151d037e7ed823f11861d4c004803b114622944508221115e23944e68b4116962c7454386a910260e1448d873f1cb623dc227825301be1ce248dc05b007523961dc88e18d464b1458f88c79c462a22457cfdb047e00ec45188a5114223d44098b4b02de2ca49f380e7070a00fc31188bb15f121a600488a3114221a4437cab1154a2a9c7218aac90d3190c48888c30ea6002433d88a3114252743c38c6701ee21a45bb8b6b0f9e2254004928511b503de07b8a0090d322843218911293a19ec4618787122e228c500800910d2204c0b78623192921a633d800906c34a1447a41d981ce0e141b0402f805e0762027c04f173920a6017804f194d205e017804f1741203e0178c84900b013c017897c85df00bc1774453805e013c22944a9805e013c25447ff809e33223c8c04f005e42ba129c02f009e094a00dc02f009e006a397c02f009e42ca292c04f0a491c6e0278f0480eb013c03a4021805e013c01046dd809e2492302c04f005e1812201c04f08051abe027802f0d5d1b66027802f2ba91a6e017804f1ec918fe01790d48c2700bc0278d148bbf013c95f45a9809e4af22b2c02f0bbd14c60178f488a47013c7b4450d809e427a285c04f1fb1137e0178ff0886f00bc52943f5805e013c4ab43c5809e00bc7b8437b805e013c80c41b9805e06e2186c02f009e3d9a169c02f009e3d52146c02f124509fe0178926840700bc48f41f1805e013c5cd41d5805e013c4a2419f809e00bc4a04185805e013c4954159805e013c49d4071805e013c03840d5809e24f202bc04f00ad031e02789388153013c5db40a3809e24d2036c04f1f29002e0278bd88013228c4508a3d1142228c00480a30152031c01d800b1fb614c4036867102b2229406a8933030a2d1c5a286dd033e2a920c2c8a11146002405180a9018e00ec0058fdb0a6201b4338815901aa22944998185151a2a3c53c8895033f4614618880d03e201da063c0c70ac9061601d80e71142028c0548531114a03540e8843f14064eac1b04159a85e07ec0ac8a0081ab228c450800b0012191c03680a90ce2028c3c883ad1186246c8f492b729ca3a8436c94c3040e10ac152834d10ba2ecc2fd8cf68153318c05480a31146228400580091fb600ec06a942f123607ec5008e6702b3280c13f40d58076228445288a3001600247ed80a301520354960879100da205c4998159161a2c240638dbd00ee34440f8415987f2332a06ac79115822b147b18abb102e280c53d40a98146228c450800b00123f6c4528671146202a49b481fb1ec623145d18a6e8153228c450800b256e01b40048fdb0ce2506c03b828723d2028c4528ea10682067c86f8bb3101a211c3a6865f0cc608ec0ce830d1b2a565c21880ab018a398449940a380da228c450800b001219bc0518c631fb602a4a0d807725962014aeb8457012a156421891e9256e5394b1793971ec620343df8e6116f647d45b940a98146318c45188a100160024323866f00da3f6c01d88a5113e49bc500942f0d364adc17f84df04fe36f403b92cb1bd2575a051c8a31142002c337807d18c62284451800b00123f6c32383a913be2804a17869b00da229465b88a31142002c32383a913be3f6c2028ed7291e527c95b85fb07ba0ac410087ff01b101b645188a100160024323806d01aa028c00488a101aa) (ReplayFast.packedGroup 6 0x228406d802b021604841b58a011c8600c2085c64d121a1e2c4f183ad118500ae06d88cf001200ec45188a10056042c1b08b4e8217037c017864d0012228c4508e61101a204c018890d0f16171c30e822c8057036c06f802f001a228c45288a10056243430e89bb284606f4085881d1cc100ae46788a518a600aa0e8c2030145042e5c08d7d1595036e4518009001a149c01d804d01b62d2c0b786a31a8d036e4678c5301bd00be4518009001a00ec450802f01b62d1c4b78b37217e2a3a06dc02f1146003401d80db03a208840858b1d160a2a0c21f81d883a3228c01d80090a4e06945528aa714f2573c87d410b914600ec00680090a4e00bc06d81a5000e1d7c0e88a87161210fc0858b4b03da35845a241ed914600245a0803b161210fc46788a10efe23dc40680332ca107468508a81215a2a220d2ca85165e428458d40db805e228c004800d0a4e00ec06d81a5150a136c7888b1a834b00240d28a89117a2a0a0d2d5cf001a00ec45180090a4e43ec8508b1e83332dbc0268b7281b700bc4518009001a00ec5978a8716122c7431480db168a0dac56080b90996173434c807681b71b3c597402f9146002401d802f015e036c06f881303322d0458488cf0e2d066601780af01b6037c4098009001a06647588b30833300bc05780db01be204c00481991d622c7a0ccc02f01be002445188a50332170450241998c3613ac05780db102600240cc89ab17c5066605780db102600243c385ad23d9037e4518009114a2284174402f8ca20034004803b1146229445080df075e066448688c305d2002401d88a3114a00bc21f85c116122c145028b06805f228c004802f1e422c22017c03b114600240d282210efe1d4c02692850a4e001c47b8827104a07444e68b41163a2d143798c6109ca18040ea802f1125074601d88a3001206943bf89cf16a61bb458f419d833e028a0ccc0db0a560ba44098199087e042a0cccb09153e4434582410b82162d04467954a8217067440982210e864b148a640df801a001c004803b1146229445080df01b614ac14b810b03322c445568d7d03da2dec2e6807683330c3c0cc81d11ede2a7a0ccc43f0a5e390c584410b821610540cc824a882b2d544b78c2b1621092e379824a852f1114561424b902607445848c8f160907468e381a5954a06764e78aa682172dac5878aab238e2b1a06fc8a30012003401d88a51142013406f842302160664518819d0d822b020cec5270de61eba0ccc43f16122c3c54f86ed1609042e5148b6a81bf2434026804b0ca2003445288a10efe230c1bc80df17de2fc46b587230f7e042c36f819882170724328810b02fe04da085c0171146229480e807f1d36067206fc651121a1dfc4618379009a003445288a1142e037c3df87f502161ac473a874b07ba06666c982cd1439037e3bf890d001a1c8406f82a91456083c2e2801709b1042e50b81eb0ca224343bf88c306f20134025810d0012228c45288a110061fdc0e4820f026e042c0ce80771b261b7c3bc40df921a1dfc6348a170ca2230c1bc804d001a2294450872110ea136440681a5002e083c1578a490e96364c5108a1c801b002445288a10c86037c48681991fb61dfc0e8800d049602bc64e928d0e460aa44298874849700340e880df03321dfc486864321fe3274667400d849607440cc8fdb01be190c004803b1146229445086371bbe00345608a7b157a0ee4850400d914600ec0cc8fdb03a2092c45280df0c6e190c6ef804d13de003414b877f15da0de44f24297954a105454c400d914600ec00481991fb6074412588a501be18dc0068891061e2b045618a7b25862af2006c64301be377c01d844900ee0034452824b03a206647ed88a3052e2b2c37d84bc852f190c06f8ddf114a18dc12581990efe2bb41bc8fdb0076228c44c8297163a2a0c3e28aa0852f190c06f8ddf0076112403b800d114a18dc12581990efe2bb41bc8fdb0012013494288a3114209445438aa5007e08843af824d03d62cfa128c3b909d6094428b90970df62a42128ce0d155d00360e880df03321dfc00488a1006600346b58a171499092e06f81991fb6002402692850076228c45288a1168e2d544b78b25049618dc48d424b993e2c420e8c19901be19f428441998012228c45288a103322d1c5aa81d12b22273a0e8c8a101be09440cc803b121a290c54788a3168e039c0048b550c86310c3c582968333037c128851b121a290c00486430076074462183a90ea61e2c21282210dde523c1a481eb293e1654541838504960b7c24d84a30862066462691171945165606f82510a3607441d486ef069207ac01d84250442190c621878b0ea6243452188a30b2a3bb454346ef8cf211c22cac03b0442002445288a1077213ac8508c611519109606f82510c86146c0e88c430f1624345218009114622944508aa5084a29e455083b92245146e3c683ad15d90746004803b1146074454f851b1549074606f89e3121a0944521803b114607445a285951519074601d80df13c600240e886ed160a42b458f41d19142037c452890d04a2290c0e8803b11462c248c2957b101a274c549807684a3037c02688a3114a228412880af0c6e18745188a39146a28a4275800900761bbc54f851b954e10946154251a51a037c00486430076228c4508251168e2d545648a8f22d6)) (q (ReplayFast.packedGroup 6 0x1274a048fde805f176400488a3001a32a2015c5d90012228c0068f39007622845628ac9005e00aca79829514f500be006801b15a222846198ac48037228c004800d1e7200ec450804d0036222c187831700ee035c5dc401b809a228c004800d1e7200ec450801b0ee6233c5aa8b59005e4b64037402f809a002400d88cf16b23cf406b8ac3114622845aa800d0ee63ce401d806f120a3b6c01781070f7e14a45a9406f90264534585401b809a228c004800d1e722294450801b10d500ce5aa8ce3163d00c645288a30012003479c88a110d500ae9458abc803701344518009001a3ce40158033003600c42934033805601344518009001a3ce40038031a5b231d447f401b80562414026800d0012228c45288a10036203463a92d90062041c20580d711da417422b826520020c240bd8b650946204c1da8a47168d00c64498009001a2414026802b003631d496c802f11463ce445288a10062204ca654031809a23645bb86f3033100be7c2878710c500ae482803b086211246ce80768037228c0048735001b002445188a1001a001c293802b003640145048773092e006c026800d005600bc7798123200a31d4504803b114a0c3c408811915322b343aa8d6e805f2284015801b1412401468287731222228c004800d0a4e001c01d8e17083a23bc3df82b11ab2359c922401b9146002400685270076006c017806f047e00c4042804b01be027c18780af0ebe00ca057c9371639027e4578ac08067228445288a30076002400d802f00de021411f804b01be00349428031015e027c110800701b62a1c541886909d609443bf8743101a00ca06dc8a30012149c00380b91a7a358c58e409fa50a027a057c527000e238458e8ac11aca2a1a04fc23f18e64f9a042c02f007601bc110823f00360024942802b1222228c0068527000e22843268085021a0ed469a81cd29e630dc0b787531ec6204c1878e0d013e14d43788a3f19d6480418492991fea128499f857307a246243dd8b6c813f00ac04294f3039a0ed4326806f047e006c488800d114622946a190f72c5239d40df84a110ca0f7a042c031007601bc11f802b001a002445188a10092021407f80f70511021632689110f16171c7818555085e0c2c2cf84950de100c6037823f005e006c01589111146003401d88a511422cbc55f8031061e0df4b1083b529e630dc91c406f8056228c004800d007601bc26d8aa31c9e36f403b406f805e006c01588a300120034293803b00de2d045ae8aa71de62c7c27580850f0e34d446340859de62b0c5a98857008616ea037c01b0056244400688a3114201bc7798a99154a2ad469e8a79076a53cc61b83a10b7501be017801b114601bc56088bd157901be00d802b1222228c450806f169e2a941d980850f0e230c69a86171afe2a1a042c857140101be01588a100de2a8469e8a831a6a02bc3c3891680df1a8c502802f80360024942802b001a228c4508b47166e2dec5648d3d151e34d40178aad015e1e1c2dd8dfb16d500be59b8b471a7a2a3c69a83b516f6001c037861b164a3dd4781802e80df2cdc5a38d3d151e08fc69a83b516f62cdc5aa89110a4e001c69385e9015a12d487b82150096487c4e4802f87aa16ea00dc02b114600240068527114a2284017808501b6012c06f806f0036573c352401b813e0034015802f01b6012c06f80850012228c01d88a1139a2d045a38b1d150e2d3c5528629070a00fc3af822100365944700810a80371d7c00d406f801a00ac01780db0096037c04280091146149c01d88a112de01bc4708b1d150e2a94314875f11460024450896f0096037c01583a900762d0458e8a87154a0e1401f82211a4e33ec126410b9146002400685271ad637545a2401b8076088401f8385049a093c72d829b0035027e006802b005e036c02580df010a0024451852700762294450852b10de042c4b7806f044223944e68b41163a2d2c54388130c520e1401f8d2720d2093c04f8743016e0b9c171850a82172284451800901b60034015802f0096037c04292850326573c0854193968e31cc5a5410b9142228c00480db001a00ac017804b01be149c45286a481bf00ac4528afe81b70214006802b005e228c00388a106d6036c5a38b25178e2daa06dc36b010a0034015802f0012228c45080db1bbe280448b80f71409036e1b5800d005600bc00488a30a4e22944508617116a194402280db140203dc35240db8752244418287ab04de078c8be823d04c60b647434085801a00ac0178009250a228c29380070076228459b803106d6393c59a8b9900ed00c6450800d166e00ac45180090a4e00ec452804b15fe0692017c3a91de63c0c090402b801a00240158b31119e00ec58388a309b6327a015c0df005e002401d88a300562c2c5a0803112060214561830f238e2a9c733915d151102160048031010a037c4098903114a035c1ba847c8063002458580df005e228c0068527000e00ec5ae8bdb1586042c5ac812100860dac5a9402b81be00bc00680090076228c45288a1119e00ac21f85c10dbe2c2406d803108cd036e21f8527000e035c0c9858a8057233c45188a100562c2435180db009a3fcc47f40db914600ac58486a3005e22944508b19006300c455d8d3d150218741a14031805e0034450810b03f60dac090402b81be00bc00680091146) (ReplayFast.packedGroup 6 0xec45285e3015e2aec187809f00622c144218fdb0aee2c3c54f81f506fa00ba05fc02b237200ea057c0770c96006c0068009114a42a406889e1030217f40b484d10d1901de452800d0032228c00d893300ee229400680191146006c499802b00762a048dc8a8a80ef00ac01d8009001a0064057801b250a228c79c8076815f2d448dc8b0a80ef0a54037cc9f161900ae006801b0032002494288a31e7200ec64f8b08803300ac1da810d1146006c00c8b4f001a2d0c00488a1168e4a1479c803b1b7a23e48a288f500ee10c45a4880d102605bc48794f300de2b0444c8ce91c6a0a1c37083d9093a05cc0e08f1b234e01a2015c8a3003600640068009250a3ce401d802b15820ea4057890f1b7a23e403b8431080a574c1ec40af91462a1c00d800d168600244508f39169628047d1836b163a3f6c07f402b8032228c543803b06fe00ac45180090032003400d8b4f0b6601dc4508b47250a3ce445288f9228a23d42188b49101a204c8d986e1169608f4487878b015e377c3d583050a6621ea057c019114622845a3800900364a145a7800d1e7223d44098b4b007616cc03b880d11f210c48a28b491c6a0c3c191846d154a285c6b58b45006707d4017c5cf07fe0bba015c8a3001200640068b4300362d3c01d85b300ee2a1c19188a1168e4a1479c8b1d1f462d2c8a288f5169220348d983410056377c1078aa51ad600fc5e48b448057228c0048019001a2d0c00d803b250a3ce44508b47150e2c7447a880d228a2d247d18b4b0c560dfc45888b50caa227c7c18aa505be088401f851c8033003400d801916d200bc00488a100562cb40198a9729e60a7a019c00d00362da414a803a80572da45278b7a803300bc015800900364a14451800d1e7200ec01980af0032178c323864b15062a2c4d6809e8033002400d9285003200bc2ec9007007600ac18788a3001a3ce444c895d017e180c07680eb058e07541de827e817f00ac4518009001a3ce400c803b005e451401988a1017e0df406b8b631552227c11940d79132176401d830f0012006c94288930bb2228c004800d1e7246d430840bf8056228c004800d1e72006401d830f005e176405f835f0c221cec4f840bf8056003400c803b061e00bc019801b114a228405f8705285e377c9d5835e817f003445180091e7217645af8fdb164213ac30840af805600ec1bf80e7003200cc01780090036228c0068f39114a22848a2829516c637043118b211fb650bc44f93ab2329006601785d90012228c0068f39007622845b08a0f001a22845b0802f13ba00cc2f1802b1132002400d928511463ce401d8a8f013e2c947ed94f316d6434c00c409f861e226430f8d0f0bb23ee44df8dbb0d3a03ac44c830f18be0b1c1ab81d5129a09fc0ed903b0676100405f40338056226401785d900760c3c004801b250a228c0068f39114200cc7bd809f13ba2d8459b8b251a1e402ca9e8d3320d212ac62f8e27058e26fc6dd81d51f320d5c13f83ff03b60cda04fcf390bb253a47bd8085a016401c187889912ba343c63d86ff04fe389c021c2c703a900ce0068009003600ac44c802f00760c3c191928511463ce445080330f1653cc9e885b300ee291c8a28d0f0de6010c8588b351672393c0af4043801a228c9a98a8515222a3419e8d328067002400d802b11324a1445185bb1b4a003400d8009005622644518f39114200cc5b08b3716d618643c2956d037a458c69940338056228c2dd8e43005f00ec004801b250a228c0068f3911422d445aa802f166242c4544803329e631cc5ac403396aa281458f402f803600245ae88a116aa00345a8802b114600ec0178b1f052200cc5a9877f132e2a2402285171cd228945534033801222845aa802f163e00345a8801b16ba228c148802b250a00ec45286f30eae4454647880d13da0ee2017c02b003600245ae88a116aa11b4942803b114a191c7ed8b5300862d64a798ddf04262a9c7f4880e8057228c004800d1e7200ec450802b15860ea401780330ca62d545a88b1f067e187c2758f29151100ce004802b114200345a888a31e72149c598861900660034004802b1662228c0178f39007653cc85f8a88805f006c0048b5d114200345a888a3052100ae00d800d00762284015802f015e2e4404f8f9b052a05bc04288130c962a3a04fc02b005e006c450800d0bb200244518f390076027c5e588a11146003400d802b005e027c00380af0bb205bc4098b61166e17b4056948f080a226a057c00d0036002494288a31e7223d204fd40926a60494090408580360ea4450808513f22a3c1b58710810b56240689041253900be004801b250a228c0068f39005e027c47a402f801a006c01794f3010a00ea04fc009003600bc1d489df0c8e001c9428ce9013e203401783a913be191c48788a1069202bc06b91b70f7e022ca4f87b681af00bc1d489df0c8e53cc006803b16660a5454240af820a46dc655409f805e0ea43c5890f08f638142388069270a31e424e4085972e2da2017c00900364a14451800d1e7200bc47a80091146003479c803b114a228451b8b2116c22c9c6a28a8b113e05a2017c90f0752002400d92851146003479c88a5114200bc592861f0d92317ca6581ab1ca500be48783a90012006c94288a3001a3ce401d802f052a39e462f8a8300ee10c4037d589080a))) (q (q (ReplayFast.packedGroup 6 0x6949f2946f0ce64adc337820d013204144018f9f109e1cca082d1c1000d026644e809880330024082944900321dac00393e50cf6041c003887f0076066c47a410780120064082944927ca150c3f49526820b002445388a9169a074c08280070ce206f2082cb4d03a62a54083801928de1dbc3b88b2b156622a45748105070a039c01f861711750416a3781d3020e00643b78659169a07b445481d3020e001c08285f90217042c39341ed81ee001a0e9c107000e192c31986450c92074c00c946f0ed62e0c5b38b2b26be352c5a641d3820e001c322864b0c66192400c80d7000e03443418e19213a074c3ce8cd1162e07b412b8ae883a70eac9914107820e035c0e941bd95d22d6c54a80070cf606f2083c009003251bc3b78b2b0ee22acc0838a95007e025c45488a715d22d341c280e71176001c57c85fd078215f438e9436820f002400c946f0ed62e0c2a1800701a214b41d38b170bfa1d1c2be871d0e32515c3da8b0122be2dfa00cc0070012229c4548b4d15d200649f2946f03f6041c9af821523260e9c7cf88510e4108564418a95012e2f2a083c007251a19f474985fb020d07ee00488a915d2229c5a68007162e55fc0fd8a951406273c5b3866716b507ee00481ed000e0344946867d19fa47020f6cb4d10fe07b2082c105152907b66578b66803300240e980d7159e22a457488a7169a001c3428e190cf630b47498b670336413439185f50bf62cac1048d4b00962e0c668957f077642f400c41d3801222a457488a7000e512434186710cf642745ad8b6703a633fc58b41d395d22d340039193152a3b9c073916c820b2ba4442915d162d024604881d3020a30b4342800683a704143a98091128600240e98007020a19ec5b3867116b63864048875318da1c8c595820915661d9c5c18cd103f5074e00387530122041470c8a0d001223ac33d868503da2b3c63687230e422cac10482a3099e17d42fd8ab300960f741eb875f0ece055c2188b79170622a46688ae90776074c09f80188427135c39041fb962e076600481d883db024406b8104812302440edc009289106f614a8b6683330a5454a4091820a00240cc8b4d16e2001c0488b17037a2acc3ac8b790cf62d9c43f8caf11522ba20ecc97b160106f6082800725be00240488b170332001c0de8b4d020a2a54003867b16ce280c57481bf8726530c70c41bd81a2504a048c105001206640d2809116b5069633880068123001c004865d034a02446688b828357386418188b8834b001c00481a5169a03cc54a818f1212242c5c58ee7115245b40738ae8834b33443b04199801206640038105170621fca97819b11563344ac3419b9f2e2d9a0ccc00910863d3a082c10503270024a374105824a1d4c00493e3020a3ad400481051566064c595875f1e25064e0048ab3020a04949f18753000e064c0698c6d10062e0c3ae8f128327002400381250ea6037c3248a950c8218bc9af861709aa04143908b6727c63e7c8a1816f9ae62c5a085cf9f069d0416092800927c61d4c003810502d2042c32480de82d303447b9410b80122cac09293e3000e04143a98ab30ece1d7c5c18b791f423814946810b271e24640afca2b23e613142e4410b800e04143a9800916562acc3b38b83024a4f8c3af8b791c0a057c9468fa100d2012c574871f0fc2090498f8b7f16b62d342a4854702162c04ac48c9b06f255fc0b4410b800e4f8c98f8b4d01a205ec574816f0866042c58b416fa7c6001c068888502d20de4123813501ba0d8a0b4c88506b60d7410c821d01d603b4027415f96562acc3af8b79000e1d9c5c18fa127c60344574888528ae0d345808379074e2c5c21983e906b60914511410580122ba409293e30ea6001c54a8169156605bc59587670ebe2e0c5bc8fa11c0a01a4069815f020a0d320afd3e3000e08140af84cf1f42381403480d3256e05d405588a7021243a40d1947482bf001c7d08e0500d2057c33e89c682df1d4c003888301be18bc3208617169a4d7c5e54169824a00249f18753000e082c628812500124f8c1058a9515d21d4c00380450326376428a84d7162e229c5a6816902de515c7ad8b0082d300240928753169a2ba458b93e3000e55fc8dc816916ce199c874419380122cac092875316f21d6c9f1819b074a2c5c003820b170601bc0b7945716022ba421983791e620b7c8e6826882df001c0698bf080df135c0374169800e21fca2b80d3118200ec47b415f800e3bc4093412580122e1a091c06314220aa45f8412181a20e543198af88233096c9d44107820e001a085c06300ca001c2fe938f0cb1041e26b847119e201a2082d4370781040610584b681ff001c06988030e4e03de106928c81bf49d400340db81a6382c03440d795e6001a05fc4d51b0e06b2057c4e11ed5027e64192e4810b2334409858711e900ee63a803a80ef082c1c98261226501be3fa87288077440c5bf402f820202aa015c7cd0f96028a00dcab32c862ba200cca95114e4d42006c2051f1d002601d8009001a006c9428019005600bc5b48caf163100c644c8bda805f228c004800d1e72006c9428019007601bc03b802b001a006c00c8009250a228c79c803b114202fc5858b11005e001c5838619010a349c55d80ad153900be0048019003602fc4508b111616270403b810d0056003494288a31e72) (ReplayFast.packedGroup 6 0x151c2a2827704e606ec7dd80a8837723441fa88ff0d5207c20abc15707b105c60b881ba83a316240cf95f082e305644ac41498eaa319472d85a5051a40da094c1e3046d047e2578720823b251c0f840b3816602ec0e840018002052207fc35918c102fe7a286711c320a1c9728171090a1e5c63e4087a5b22994668867125062d9c5c18b791ea62d6a00ccf4525b218cc47380191c321a0c33888eb010e047407f93c8810f0a1c9cb905d010e155c45384e280333d1431988e714ca02fc2058e190d0619c410d82870032031408b83d70912121409c40198c66131c27b816319da585c00c811f0a7102fe31980bf25b22c0207fd2d92892027c3cd80fe823b0ec43388a651e8a4b643428e190d06086c47582ff025217ec0628163043a025435f93cb29aa5894934811d0c29087607d8861034e1854085c8a70215058e2808e4482530bfc1d88ced13f6058c3ca84cf095e22ac3dd83eb114e1e4c0f38266817f19c453280bf0762011c10a8ba90d06086cb0b812919da04ec26381168253031427b85f6817f4b647a28a65000a51243f480bf09aa4c643428e19043623ac39392030bfa1bdc08582a9142e155c29c9295025e04a441f93cb09310856067821481ff1fa4a5a872109ae133c33880ff010d086e3418e190ce20a1436d42198f1e170c2a0421587622ed20fdc23d03ce36fa0f6c047073e06f404a822f037e01a426885790a81074e07c8346837b011c1cf81bd00d2476c26381bf0456557c62c41bf84d60aa413641bd89a216dc2a041ad873e3aca0d2c78f067106662248bcc82df4f142df85c50746025209bc89522a5044e40c81f08223113c836410b89621404ab5410782fe2bf2080c1c3248204da04fc67b15e619c46618101120a2d9c5ad8697013d040633d800927ca330c48e8fef0c7603fe1518e1881bf095406f409fab9603fc54a800710fe22a4574809f27ca5624ac0409f800e21fc04f8e1881ff22a40868097114e2ba44418bcb169903961c28bcc81c330849ae40df8fe624247d0876b0cf60f2206bc08100fe141c00b823c8003002400040af901a28b204cd49f0f79024606a89990fb9006686e86be800300645bc80910a8602bc55980011656026406b91f1169a2acc00c8b79012222045f08fd681330264a2493e500322de404887e90fe62dfca0791f117ba2d32000c0af013251249f2800116b600645bc8543000e13540d68b7f000e19ec32b8b6681af203440e89f6815f0264a2493e500022d6c00c8b79000e1a1470c867b041202bc3c18bf0815f21fc5b386971c6102660008b5b000e0264a3780df170654bc5b3869719a22c5c05784112bdd02be0008b5b000e0264a3780df170654bc5b38cd1015e035c0df800681af035c58b40df813251bc003867b00322de4409800116b621fc6e18b6681af33fc57440af813251bc0008b5b000e02bc4558b4d0d461a0c33d909d16ce095c54a8ee702de22ac003809928de19ec341909d04ae3b9c0008b5b169a1a8c2a1888329924efc2fd8bab00f102be04c946f00022d6c0038ae9015e2e0ca978cd10da902be5598ae900322de411080991c662dc204cc0d7000200640038099015e03845fb81a50cf2037c393872510064b8c3cd40df815e03845fb80070032000406b8099034a19e408c8b17251a3f045bc809101fe190455980df0f021c9c5c187bf1a750386057809900022d6c00c8b79000e0834102928d16ce038459580e50bfa04043198a4f16990406455865881cb001c0008b5b0a86220c06880791dfa3dac45584e11bc62d32070c007040a0834946820b0132150c44187ad169a4d7c07080d100f23b9c6048f6a81c3001c106928d0416081404c87ad26be2d345b38ab300022d6c00c8b790bfa185c3248a950202086c10f8dbb00322de44f4888301ca038428686088203001c2fe8649152a185c0f5809102021b240898111049904060008dbb16b502be04c800116b600640038ae9015e2cac07f8101041a081494687ad16ce2d3408385fd0c920662083cb4d0a86001c44180d100f22a547738f6b01ce33e2080cb7901fe2acc1108091000e042c06987272156200c1b940ff8f122e32057cae900322de40038883015e13ac3b68ab302d2388c54a40af95d202645a680af0202006404c850f01fe001c98f8a951566035c0008b79020e07ac0d2cbf70d1a16043934107807e08841c28091049903fe07f80068203082c1d287270b022f0a057c007169a02bc33c8b6715d22c5c0008c44815f2c5c04c8007263e2a540578b7f177e4a345b3810104161c943c18ec91705040604c80af16fe2efc0348181000e034c98f83c1069502be58b8099000e4c7c2878ae9003202bc55983c1020203fe316928d0bfa03fc3cd8e92820300645bc879f01ae0004003868d00c6034c0ba818125ea109c5098b00815f035c000820b015e2fdc34640af841602640038b1701ae2e1c080862d251a2e0c2fe87c31d261c9c7cf82a7015e3d842538b00815f001c00c8b790122150c12c910900f202bc68e4099800e135426b84cf0bf62cac04c8bf728ae50dc1a7806916023e7c152800100322de4048808716fe041c57488ab169a20748f84107962e041621991dc8133001c4288379099e17ec26b801916f22214106820b040a01a45598175015603741b68dab15d1000600c80070002)) (q (ReplayFast.packedGroup 6 0x19ce1d884a302fa04e2338c3f9000e1074708847685d734ac175466f8d2a30621b2c45506c9023e8ce808e8cdb018c39b465d8cba1b0a335c65d0d1919a632e868e8ccf197434440138cba004a0b0c65d02c1157632e868684c319742ae40d981b2098232fc65f04c1199633782608cc719cc13046618cee098232dc66304c105560aa826082b7056c13046598ce2098232ac67504c1194e35e82608ca31ad4130464d8d660982325c66d04c1191e33582608c8719a413046378cce09822acc55904c118ae35d82608ab7156c13045538aa60982314c8990c4723641ba8e948c3f210c1b6448d8c923682035c48d00d51876466881686cb0e6c1b240398efa00e2302c1370c0909960768264837b19240de461192263002301c8d10f21180615991008b6b22ac20a45698f06391a070c5690b6902ce03380e0803f007c05940778f0201da046d13d011917e650c85368bef317441445cd919e18020d2c39503490cce4858332825b1e2409640f58efa03d2011c0230e5d1726033883c867b0e5419e42158c92085204fc09f000d17064188a4488773e7c21d45bb8ede1f4a2dbc90b17bd16b63c491d085eb019c17a45a58fda4f6a23ccc5508f1148625685208b3f1324689459d8cca09822cad31504c1162e22384d50c923bc44014589875e45142224587885e0ebc23e875d06e515de43b887305fa1092060c117018115d66de82568013002480a4557801252ea00dc009003515560048e808a9f00249af419b8012066a2a4c009140d013e004804e8a8f00245174189801206222a2c0091429150e0048f1e8a6b00249174533801257d2297c0090ec114ae00491d48a5300248de45278012466204bc009012d149600494b08a3b0024a0c451b80123d0a28bc0091cd91456004885e8a1700249dd45098012538a280c0092c7913f60048cd489cb0024abf44838012120a271c0092809136e00493ea89a30024a1a44cb80125092263c00927f1131600494f6897b0024a2f44b780123612258c00927c912be00493c8895700249dc44a78012414a24bc0091df912560048ee6891f002466643c180120f0223ec009156511de0048b6688df00244f4446b80122c5a233c009123911160048b7e877700241dd43bf80120efa217c0091705109e0048914884b002448c442380122caa20ec009169910560048b8887f7002432d43f980122cf21f5c009159d0f560048a948793002445643bd80121e6a1d9c00916e10df6004879886db00245c5429380120ecc5b38b8708da0dd400383bd0d261a5c1308293101a211c9178e6f1b290a4e1ba83b3077a00245b3869704c21a4c1d98b8713d20dd40038d991862237c56789bd07f62eec149866116e204dc36c82b706da02546ca815b19e60df21dec009193e3f5a1d9c00916ce2e1c1ba800717124d7c1d943b9886a0b1c0cf43b5858e01d21d9c8f908de237a1d7c00916f10eb63c780470c9e451a1d4c14301450e0e0048ae907062c5a1d1c00915d2373c5a6437380120dca1d0c00928d9023e3db808f0f69030606080aa870f211c1a0437d834e068c332934f01550dd6462812486db2f945d7436b882224021b4c145079509e60f28e98823b047413c43618ebe340a1afc5730f690d3674e8068868f44b43dd87b713a216741c343438152455a19fc7e10f6e111c3da90252665026e04e809a867b4274644836e867318bc82241dd87ae0a1c70c40a183ba0282161c2c308a50c2e3da902510ed0bbe202834f06960e9410842ed8c2637b2174c41b1d890106020828d125d009e1fc9113061e009a173c1a708d50b8e182847685af171c3c08872811f0a2c143808f012a153c9338d5c854b242c61090950936072c677429f88ae449214dc305074a126a0cbc7d9015104a64859005180a0ac466040b1872223a424c80b1032e01fc1bb88a902510a5e33c807c852319e44ed41ed8896067c29241d38c9208540f681c103a50a2618285aa84cb03ac286416d82da100a130c00916b509064b482ec8367123c24a8350826b0ec4060813482631dbc636813104821fa426a8dd924ea191c3df86f9250a06ca120c4d50ede32f463692a90ede31b43f99393026213546ec92750c8e1efc0d9d3e527f504c63b792750c8e4c9426a872518da04c43f98803036608140f294171f3e423a0d9c8a90ede31b409887e1100649d4323931704823e7c0ba908121d104c609884d5197a3862098c76f24ea192402481b30c8e4c9498b84d5197a1c946368131040a099446087eb122a034c7cf817b02ea0d2c055828904c222a443283c121b20422144c369263a4bb424f83c083674c9426a876f18da06cc65085912a9109963b784d5197a4aa463641318ede49d4324804909aa32f43928c6d02623e4c50b8017255209863b792750c8e4c9426a8c6d0df209843a884fd0ae9098641a95490e9214ea0ffc1ff0ee248ca12dc82b10ed0966062810084af0024574425590ca0f6a128cfef041a385a127c00711b9092e0e68395080a115424e891306c9091e18190d0848b01c44b6423987623b02119c3910b8a16fc4748a7e845f519470b422d860a545a115c49910ce1272026d40f009a405204dc09b06b9070e0e180f90279087e04a85bf0d6e498a10ec015022d086e11c823b05ae0b6479741d78d2e48920bbc17703ad06ee46887a70f52) (q (ReplayFast.packedGroup 6 0x49433b8447084a13c498f84c689e3135ca2b871d02bf08340af44c788ee32bc20e40e181c2178c20a88a7075e0614263844481c3061422280e1114e0ebc263c4e323b90fde4cd86bd13790ee64d2842e863722ac0cec4e51cc103860ce831b07d6015c0c281250a9e10744488885076611dc1da80e120fd0ed62a7846b207e26f2070c6090b0a266c23385e90a22210c5fe80e08637153c445830f04ae23d418cc8a9001106762a7841d030a11ac23b844508de3bdc015888b088a27c441083b8830b0c640c2819d137a15242da8477062e0c7c086888b21d6298c45582039122222c20e854f076a182a0cec31900ae0ecc34a8257061e0fac7c78405074e003464d888900ca06740f285670dbd067634a8257061e0fac02b83b306320e9c2028e3b0f7e00344448c9b099a1c8423e8445024a11a433b41858632015c1d987bf030a196433282032b120fac0ce830f04ad080e4de854925660c441f541858632224402b83b30f7e06144de854906220e6c1f58f2b0a5a2bcc09086170c9204948e0841d0a9e108c33b876b19c60eba0c2c31900ae0ecc222846f0f7e56241f5830f06260c5412b88ab083a153c18d8979024a19dc2238185084613f40158fb904050c6e18c958907d60c3c12b88ab083a111418d8ddd19a210ba18dc17500ae0ecc23b81250cd619dc7d0831a86331efc02b83b30d2a152412b830f07d60c6457981250cee13c41ea847707ee131a278c6650cc601a410694ed0506117ca2b44c7852a1072234c7530ed613c21fbc477114e0c6e00480a686331a5412b80570766152418783eb1c7611f42028477088a1efc18c8125238610bc18d88a7075737cc20e431b885e111462483ae86330fe402b830f07d60c6c18c83d5076611dc22288d90aba0cf445383af228a1a8434f91dd0862113c1ec804f032a12948b280d8867b10742a790be856f22a41d7825d9156081e2a791448363111c24b419d88aa199433192cb2a3a01a41eb82a305062bd406c4185824a22144458e94825f34c421740a79116370a02bc7bf0e0a14543428057137a029c4848e7a814f061402b81b1088a1c1428a87c90f8e11dc053812f064647740ce83ae825f11143e387c90e0a145434281b100ae0614053846b0bc622444de84c707d609741038061015a04bc29285ec825f018405684111122178c3828395075655f4097825708fa0c6418d82b7002e32ec38284c70bc617b42f884150a2e1c1c7a883af0eea13fa15bc47708de030c252828d119a3554411833c840f26f41f584110bc61c1422288cd068a079436f8207072a0d9c1fb42078dde05d4235847704ae081c0348cff0ca9081e2358e5f040e11a415b854a8ddf05d400982010d9f1954034454b84ae0c6c18c81750e0a178c23b846f0422019c333854b01b1097602b89bd0e0a145420884450f8e1f240d88185014e178c1a4834b020e079436f819504ba1b3c034865502c2004c06146df87ba29a413c46cf84ae0c6c18c834b069211ac466847708de0a8c10089d101860adc2a5c4a5051a0cf2278cf51075d0cf621a85f303e1097620885e30b6a09720f2c07f04f20232053c9bd0e0a111421884e509e2152c1f58411072a44fc61e817506920d2ca4f827903ca0cf403f80a70acf058432a454b88d6178c448847708de16d422184410a96067ca9e80a28a972334410869f11e913c621885e3112226f4382847707aa0fdc49083ea87ef104489f8c3d032a0d2c1a78393293d061638285150362131c22286850dea1efc5fa85670ba210741fb818489c722ac27241858362159c2e8841d030a137e4558256830b06c42b384e300120ebc22288cd08ee061434f88fe84eb2424182911b16e906164668477030a1a8447f41858dea1c142638bf508de16a42e885d5119a1f1c6278d030eae13c44c089831292137c0c2854b04ea2f9a2b3c7050362131c22288cd1eb9138e38281b1098e111446686f5114e14021fbc8ab0db613920cec46b07d6233423788f70be60fb4411819d0146138c1fb43ed919a10d41e2c61311ed09de361893f10622c0a02bc7050362131c22288cd0d0a14543e487c70dea11dc23787bf078a1bbc34b86a10d3e1be41f586df0e221b3c0f8827711261bd42ea83ed00ae26242b343ed87da0f1a367c0a90d9e403c0f784de8e231c1426388cd0dea208c4498fd50bae11bc0f8804f015207bc80746f9888a470c23584390d661bde453854e8ddf1624376c8a90ae9194e329862b01291b867d383d48dbf10e423586db92121b56477865518411b3e05d8705098e17c4385900e8d87242459d41e183de088c0f046c187160f521e2c31107d60f148e180090d7f375c23546bd88d60c441f5847711de42744bd8654878b0f0c454854883631c14342851507f233440d84143919a20843d183cd078e050c1e246bb919a23fa0d8c7050a2a0fe40d886588d6f10e435ac4450d6747741d746a598be107234ec4450d333c5c1d74695915611dc222841d0d1f3c5c0dac8a9075d06c634784770d2e111434a9145075d06760da81b103391a5634688fb08ed1a3e22288cd00121a3461484768d1b22a427244e387d622a42714369919a1e8c1b486128d130c4421c88cd11fa1e8c1e346878a92224a276c4ed1ef91a16222842f0f820eca33bc4450f8610ba33ac67d1a350e0612b838108f9) (ReplayFast.packedGroup 6 0xf5223fc00308fe132e33d851488ff000c33a86770cf604921a2c4771aea11aa18dc47b1c0a4cb2180cd0f08390bee2238783060a2d5c390427b88ee293c090425da63e133c98f857d0cd62fdc0ba8205018108c6453841c80c3229c20a4057875611da001c05700c2111400188a707f2001c466841d0a9e174447a87a1112504d60e3813483331a9423b411f89ca3552059c771106608c417d875110ee1484390405780c2000c02b87bf04ba06640598009088a0ebc10383b3098e047c18d8124823f09e4233827b0f06047c0aa87210afa15a208fc7830b3a198432a811f0abe58e4034859106022842059c7bf00ae0ecc001806104ba131c0cc8445075e0fe4003820709960d1434586610caa01a410495bd0166194c141847f09ff44a4391872702b6036432d8789095a50ec04a44cb80ae0ecc12e8445075e081c0cc8e3b07d611dc09284df119a11bc8ee91ad1d22113c0cf8edf005506660cc89bc898f11141d786fb092f0fe40038bf484bb00241d78445119a097410388ab09ca23da13cc8ef0caa4b2212ec445075e097423e8445075e095c1108d0303320ebc23e875f08461d74217875304ae000c35a844f08a210c403083f9000e1114466847708de1efc13c83eb068a049476f88cd005646b40cf43458df62fd436d427988da26f4222806107f2015c1d9846f0f7e0c8c2028497068a45941a7820d21de0f6479a82791c3604942bb87cb0b8601a40b281550bbe017a1a2c3450e45125e4de840500c2015c1d989930696125c26344c384ae11f41bc838500360f5424bc47b193506c68ee84448333111400488cd03322e9412b4199888a000c030800707f20ebc37d88cd01c322ac28040618006015c1d98477088a1efc03080e1024a19dc3e687cb036226f424383af03321d4c3c1869908fa10741facf5109bd06661d784770e42135c1fa847d09964704795837903320e4412b43f5875e2334237856902ca02a48ee91ad07e9121e4de8477114e107473c80b687ef37b412b41b181c2049433b806100ae0ecc00187bf0362229c1c6c76b06c23e8496581311152095c1b583050ad237fc70e815101920f64055843108b203744c7821706c50dae0988fa10ed60d8445492cb1f7e0dac22c845721863f144c785051c3a121c439436b8ed63efc74683611cfe0f640a891c083630384092867700c2015c1d98477088a0ebc004836b03620ebc3df83f708fa0e3409043f7875e1efc3c183611bfe03641f6d1dd08620f6433292ca871b1d7c37d8be109bd0476160811c86d70ebc32b847686c3133c39041e5875e10bc222847d1892137a0dbcd8f083906c678b841c81c301840708444830b195c32c41698ee23ab2070c4770cb21a5c668812e80c3111423b846b01c201840928057076611143df813102d21d8c45484671fde3e843b592c90e42133c70c88a705520a8c4e881e507ae38740418bec82d32bcc1f5846b08ee26f41f186590d2e1a220afc9cf08390486223842281c304841d740618cee11ac02b83b300061efc03083d501c235f41f54121a3ba451421f8ffa81c3111c21188d9084a11ac222816902be11f41d780090ebe1bec647841d0242095c04ec4e507022f32030c4450cee015c1d988cd0f7e027403088d9084a057c1d780e123b9057e0988f2502bd03862358477036e1b2405384e4813b04340d8406187d6120c6cb400380ae0ecc22287bf030a03841ea800300c2027424b8af3024a111c33b409d88d611dc0db8885076611bc1b08439088226f41b5809d024a1f340db86d90d910d862358477036e221444583b308de0d844de836b013a04943e688df07fa0fb40514361878615248ee81b482bf3efc7d0876b02bd0c86455841c85770c3c05bc8a904ad01862228477030a11ac07083d5036e000c0308885000a26f404e83eb061e095c024847d00ae0ecc05b85a7042604943b188a908ce0ebc42182bb0c2e304424b42bb871a06dc8ee84410d924634298895f0fbd084e1f581df9afa11aa05bc3d508d611dc0db84770d96029e455854e813b15ac3e581251aa21962001c0e107aa0fe400183eb08ee22444904003830a015c1d987bf000619dc23383f70249000e02b83b301c214941fc8891110a1efc001876b1875000e22283af23ba00241d780570766084c106832301c214941fc806108fa0614235847707aa11142378431087226f404e80030249027661e8175014e1b3a001c43f0872224444287cb0bd217b405b809d00561c6c190897f0006077c1b084c28427015c1d980e10a4a0fe444888850f7e17a425a872680c303840c2846b1122221402b83b30f7e018433b878304260fe42928d7d07d6082c6a487288427015c1d980610cee1efc64c80570766018433b8783030a08fc23580e107aa11143df83eb09060e2464b82090576084c03442bb8f961f343e1847707aa06dc237816501aa25b415d4061830a015c1d987bf024a018427f89bd06222bcc1f544ff8ec6119c3c1872304123862030c0e11122018427f45178cc21b3a27fc3eb07f20f54490847680c3038429283f900ae04940c2846b112222141d987bf1e4a082c004806109fb375c4de406197aa0182278c41106960d24263c1950dbd038607088ab083a11dc070868f0889038607083f9030a11ac445805707661efc12b8549061e0fac0b480d106d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49433b83b9080a0f3c207c6430c96295c17643cf879a11121dcc021000602ac01880291412049433b891304ae1efc1f5830f013a190c32592cb00d20c0c176876b0f060ebc23e82210a620d6a176c9131d7a21f414f914e854315c477041059b1a1072074c09502b60f6204ec3eb1226095c00d837f0f060c141ea8ebd053e11d2014c0310052000a010c03100060084014c6470a29008612b81050aae139422280ab013a0fe400380030e0a00840929121077100861f5830f08d6233423787cd0f96120c8d280e91faa00a405d8020820b00c427280030f7e191c28a81250cee190c3258069041a3efc0048e608063111408284cf015600c40928247a242000a0cec5d31acd060e15082f713a104160558031024a000c3df840b121623ba018c257000611143df82430cee00c423e8105122611a40c181cb038a27ac1d782211a06313c3af84e10846171c43e85f906063ada0c1c003048e0414222846f0cee095c04e80ab07f2090c018847d005611a43df816705da27ac0c188d3033a108c11885d30d46186c47f89bf089e067a0cec105000619dc22282570156090c018847d08d21efc17689130b8e21f418189eb033a11649658e5100d10bb6222825708fa11a448983af079e0884965906f1a06313c3af842309860b5c42085a30b2e3ef430b863507aa10743518606848f041433b8003006211f404e84450486236412b87bf02ca091c176806908d20f3e2e28445075e244c23e887d10e60bf44c880950b4215f42fc89f308450bb60b280670cd10b2e2e38dd0848f059433b8003020a244c12180ab0f7e1dac4f581c50596091c03442cb8cee090c3df819c84a3100405d90c0833b15f46e341678cee000c4898243088a11bc3df880d00121dac4f5887510e6060c18185c50c2601a40b2802a820b02741fc844511a611bc235819d020a45d4015410590461872018c243013a0fe42e98257088a1efc01880090f423c943d783ea806300c420e88a70cee090c3c180ab00061efc0ce8913060a30fc6348b75259641bc29081cb125100c633b8243013a0fe422288d30156095c00186a3020a059c1d7803107d638ec27288fe80631a8c2e980311a7a23fc23583d5086211d20b3c2570f7e3c941f5830f07f21f2c3e685d311a6001c3df8fd511261c0c00f82ec820b02741fc82430ba61114469800704ae1efc00487a11e4a04066b383ea8157111412881250f961f342a489bd27ee02741fc800704ae11bc224810104a2049428a8105015615244de93f7013a095c0018445081e10cc16587a50f7e1dac4f5818308de059a176c3f9000e17c425a8dc682cf11241e783c702ce0bb40154433937a095c22486b4879b1e0c1e640e581ca11f2207c003013a0fe42e8841d137a095c1288515020a02ac2a4840f114e10cc1d7443f81ca0f52219c4490c86192c0348569060611f45e680e506f216ac1ea440f888a190c0c08471085a0abc2b48bf1079b11a423e43c586fe0f52128c0ab00060414489854927ee02741fc80070f7e09442a18bf30da909460558a09000504160558685079a000a080c5d31faa224c38187a50d360f3a055c0ab0aae0fac12b89bd08d610cc04e8007088a040428a8705024a11ac12b91dd004d04060018647013a0fe42e9854927ee001c44989bd08d602ac1f583e304ae10cc2a493f7088a03de3d283c68157000c05585152a5e1a12055c257137a1efc05580f71f7e11ac2228105075d03de12b89bd08d610cc076c3b9088902ae12b89bd08d610cc22283b9041611f44de80ab0a1211aa055c44527ee26f4105820d00060944076846b024a0fa41c0820504ae03dc0618d0901ba410c05540ed824a1efc6e3846b0702095c219846f099a229c034841d02ca00ac68480ed078903de10583d508d60e0412b89bd086615241ae80e70461027600184cb0a9610fc04e876b1c0a4a3204ec43f0a96040426580030f7e02742a480f7193212dc206840f1e45027621f87bf099604042a583af08d6095c64c809d08f910fe2228003099604042a5867b024a11ac1f5855704ae0c3c3df843f10e207ac7df86b28a97040422284cf885e11fe27289a48203132c0018101079b19dc50481248203000c0808067251904061e687bf0996040423f8003099e1c9c157928c899f19ec6e38445075e244c2118257099e0f54148822d0e4e0fac258847d0036152c84d841c8a970c3c0f58bd319d9133e33d85fd015a036c1f584b1061e0dfc5c78726879b1efc26581011b8e11fc2118257000618b4322841d07aa0f342ec8636820317d408043cda1420eba0a1cd0b13790406265800308fe1efc0a18101075e108c12b8445099e14841e645318862127c24d81cd077d1486489822d0f060c145c2804516ea0b6413444cf89ae244c38e84cf060a2e142b48b7505b63972267c3af04ae11141e6c9f308f9040626b84cf12261dac4f581c50cfa4a342fd856923820c0c506804b094604041df4143888a000c26584d70cf604943e587cd06ea11fc23783e1259626f42a4863702861c0438187a50d360f320a1c4d70cf6049423892cb137a15241f089130846095c23787bf02861a4c351841d0a42037430a88a709c20ebc63b90970b422e1423e452184ae490c7b6821706f2006c3c183051b71050e22487cb0f9a050c35d44cb8996000a282c41d21f6) (ReplayFast.packedGroup 6 0x11dc2b38515215600ec61683750aae095c1f5837f07aa073400d83790ad6019c17f84cd11ed15ae8558c2d0a2a535a2b3c7bf00c6155c23b8a09024a4a341664239883e08e22aec521083a14de4e7864a8a43229c62983ae8a2b095c00d855706f20c143c187f310061fd43f0851507d611dc1bf861107a91456222801b0aae0c1412b837506f20fac1bf83d5038e133435288a70d651336218844909324b2c4de44438ab21ed2122c6a10d3e23c4479884d053a44ac12282ea843b466c10e42d99b3e1e3c18282d901fa20c407a44418f1e0c1404185bd15f603f2210c985076504d602384c9026a04b21f3c75d08f90f3e5e582568797111410383ae87731e2493a81730c82111402bc057085d0ea63c4881482e718bc6c14077853e0f62007c6a300ed000e007803b02e619dc0928003083a0da67588646835b493c20e4021917a108a007c0211152003a082cbc50839003e001800f0c8e19ec1fc85d3000e385c22288cd075e1bec89089bd020a108453b83ea820b1efc001800f120e23ba03bc8cd19b1003e01088a9001d00ae50283f8801f00840018009048e000c2228021015e003c28a83af00120da437186eb00ee108c1fc802b117a0c82015c445015e003c2c183af07f2002400385350a2a008400186c50c86165401583a911561d4c082402b824a11ac23783eb0a66398422084430d5e067c30d9009005501de2228009024a02bc28a8003001e16fc2c1846b00421b143df86750f02001c1fc853500ee190c2ca83a907d614cc730843108862e4c1dc84410d5e06b422d43b9919a160c041846b08de1efc60b8c1b0d5e067c43b85d10056168405d8fb10a6d0ea610688ab0e4a515c20e84b5015a17442f84077800e14d43c08083017a084c03b830710ee168429f85370092134c1cac3951935084e109812486d31bec09285bf01061efc123800707f214d4455841d06d2108c3c08ebd1d6216544fe8e6f18350da630d8a2d191e3b1c23e87531c3e1652123c63702cf22ac07bceb1083902f603380630cd1003e0b38173001e02f40928375083a001c057846b0042000c22280f70c8616546be8db518620fac1f089bd041a04cca2b83491346422a07bc46f0d4636d41fe802b058e187205ec3f9083a174400380af08d6000c22289070c8e341c46989bd087254bc1f583e3062203dc539400f82ce0fe40b9841d0ba2001c057846b0006111423785150766150c32387c70f92234c3518a73048e26f421c8311063e0c7447f87a31046208400783cb06d20ea2007c5d107ce1ffc063802303e225342f8800f01790c6621185271ba90b96373887482e722ac01041678042000c31b88ab083a0c6475840af804222ac00180af07f24a34181802102ce2f0433d85150cea19f431b87bf083a14ac2ec86a3077211a41578bf082cf02bc1fc80030cf6145433a8423004219f433c811909620fac2228125251a0c0c31b88d3122611bc3df843108aa23a44de84cd1d7a059c18883af0ea61e0c37d86bb08fa1cf4828881f11261aa42f08252815f05cc00180af05ca244c63842e5800602bc70b83030c8e174c01081730bc6001c1e78913093e340425188e907d60e6c2df83d50de202e41724469922621f475e86e908d102be01088a90a2a05cc00180210f7e148421188ab088a0ebc37d841d0c36159c2ae878308fa02bc4898cd71d8e16522b3c9130b8a16fc37488e9093e0c0c0348ec70c9515761d7841d088a1bec489887d10e60c144068a2d08f9148628a85e3079e000c48987bf0b8e1e0416b8fbd10fa0bf4290841d098a21043df8c3f0b8e178c00385a1294617e22a5c53f0b42451a290c7811226171c43e82fd187e3ef402482d70c6a2ae20b9c021115605ca216cc3f008a2fac5ba41738f7e000c0b9842d083a060426683af0012152c29095230a29152e2df89131d7a21cc18283030b4201a4321857d0d4617e4298ca05084514863c1878108fa133e5168422899b000c2df89130f7e20c411788730ed61452216c4450a861bec21683ae82e7008422281730df606d2216c1810ed63efc6a08dc482e7107421685d102e510b61fc87bf0006008420e88e90cf64a3428a8f3b0859132e0e290c2898719e4965442d80120ebc0108003088a145433a842309d6323c5168c4f0ea611f410b8399060a11d4022826c82e7178c20e83cf0042000c3df817307d6106c11984710a2a10b430b9257098910b648986430afa1a8c6e383b918d221cc17e884082e710741e78021000605cc4de92cb085a116e69e83d4885b244c45481cd18fe0ebc21188bd0c8505ce191841d07c2008447483cf0006244c3df83c30622548c28a845b07aa07341cd8c15051e0c0c04a842d01f205cc0d4445b99b6411c3c1847c879f000c0108445079e14541d98543119a3344a9783f907d6116c20e85d10986102c02c89bc8987244c70b86d70da608bc18185a308d323a424f445b9226158c22d82fd2a46494a1e7c0031412008409283cf0f021dac1d7878308fa22ac0b38423088a1bec516841c879f00843df8003122610cc45483cf012a0bf4369887c886716fc2d18872879f0ebc349891300fe1ae44c88b75083a0b5c1818423140a4a341fc43b98ed61e041d78ce308450b8e48982e28157108c018c52b1d8d00a689184228043000c3df8257015600c401080291412)) (q (ReplayFast.packedGroup 6 0x155c029825708463d2c32a866100d20dec12989bd030a37b2129c287272e0a7c32d8c56830b095c2118f4b0caa198403486c5101a41744de86f71b7901060fc8423085e155c1d78253121611dc0c2800700820fe2048c559053d010646c83eb08de05940868257003608fc2ab846d0932204c3ad85b1053a10f428c86250756402c72d80bb012215b425c80410a3d1466409914a8933204c3ad879f000633d20c2c3af0aae021c0c2844487571894409875b201617b44468d6d0d4208921aac3af01973eac12b40918dba032c0484253875e07e412b855704a6102c4de8fab085d094e02988ef03f1089672d873f0e7a089412941f9896210bc029801b075607e4406803b10260ebc1aa83b3024a10bc3e7858486ab1dc43da87210ae205a494641f9875604942588375084610bc0fc83551b4a0eca1aac4b1024a10bc1aa8845134d0d56217849904ae0fac258812519ce26f40b2855700a6006c1bc85370a2a4a341fc85190aba0d54730455d8ba614443a14537824a12c4297c4a9085d12661f584b1024a339c4de81650aae006c1bc8499095107e612b83eb096204940b2855707560dd4211842f00360de40fc875b0a5e12a428cc3af024a339c4de8375093223d4351823083f3339c4de823f08da236c00187cf0766126408888f50d521a9c0fc451585fe101c143964089330734220829f0b2a101cb1244418ab219b42ca41f991b61f5c038896d03f221321d5c375085e095c1f581650aae11dc1d584410d421a7c24c84cd822207c224cc3eb024a12c41ba842f08de1262254cdb70889126646d87d50fae123631480a888a336bc8ce87b50ab2156c2a9829f012a110e9658156888310bc21184770b621b2a089c81b02250f160888e91022623d21d5c1250c5211dc092842f021a11b41d586a10d3e45a40dc43ab88ee0dd4217810d08da0dfe0888e9111ea20640dc40c586c237fc06288d686f720d422141a383461ed20ffc1cd0c9e07fa07ac0f5010211021b1c90b2a2e0bfc70b42f98f6a0d040d1c55300d101ae8a481a30cf201a4246806b2c490b4616c808a81db23d45d686c680a7155c00d816500a608e409287bf059a155c00d816500a608e41688477024a0de4182825701da1f9475081c7099a45c4146c6970cc509be227845106f500f623b8423061e11bc1bc841d0a9e12ac34e877711261c547dc85dd03d607bc1379171051a00f422784510a3207c2076c0ed088a155c00d816500a608e409291df07650b462ab801b02ca014c1bc83051f3e16aa152c4cd11f108e61828c55121208e2115c0470f1e4604158826e844f229c1d7416584ae0f141f5405381da1efc00d8557085e014c211852f02ca00ec17c8cf508ed05962ab805302ca03b4115851b0032089a115c0ed076608ac37983af114e0592115c0ed00a614bc1d981db1aed089e45384da82cb095c07681db083a0b441d5842f044e31047138164844f0eac08841658aae006c12b80ed03b60ecc1f58053083a0b441d5852f061e11bc3df837903e208ac0b288930bb6177414681ef0e1d0596086823f03aa25840f8841d08de11b42a18437044e2ea43f780eb02ca06e41bf82a508620d8a1bfc4770a9e12ac366422b8aae014c211842f003616c4115847685a31efc2c24053803603b42ab837900a60be480282d109b50be6115880080a710bc1f580ed0766076c3df82570036155c029837f07560be4222803b0a8605020a4c50f08de17442eb85d5083a229c0a483ae82831c344248d311bda1c3c41d87a9028244ac0f784a885f3155c00d825701da014c2178ba90cc20eac23b869718e60ebc45382f90839107e73c841c86ff155c00d825701da014c217837f0757233446784450cc22ea21bfc01b01da187c453854f083a11dc12b855705f334c462f844506ae2ea46c8821507f1014e23b80470f7e0de41ba81251002136c3be88a7083a153c6fa83f90c9223d473c8c5f101a26f42188f2f00a609bc17f880b0af615fc2a042d1914e011c0e6864f229258a47cf9625253108ae48585151c2d07fe0238eb3197207fc05284f90b3d087640181c7081208aa0bec63d008e159c2bb813f012a08740be8bb081db0eac12b801b0aae0de41f5837f01da1fcc40184b1024a0f543df841f038e0c143df82d1093103b607682f9084e04941f583ab0aae0de42de843a85f303b41ba842f04ae0fac1bf83d50756006c2ab8379039a14dc04a82f90bc2126421889a50aba42ac22245e181da12c43df82d1024914de076812509621efc16885570036095c1d583eb06fe0f5407681250b7a07341bc96250a6e42aca6b45378aae0de412b83eb06fe0f541d580ed024a16f429b863902fe27ea29bc41d0a6e112472889bc8b7b1efc20fc29f136e26f2076c7e9083e10c4076441f8aae095c1f5837f07aa30b40e3841f06f2239c24e457781f6159e31e8cb88a2b0bfc1599516875714543df82570036155c2b3842f07d60dfc1ea857708461e2440a83f90b7a1fa4222803b0756170e0238083114e13ec31e80fd0a7e0b7c2d3884a8b7b1efc8db81248aef1efc2bb87e90b2312c42c2c9a70249160e63983ae8aef159c28a842f04ae0fac1bf855706f2111401d8577024a384c1d78d310ace1b1437b4577919a10bc2d883d5185a071c47b87fd0f7e133416f884a8ad7193c0bf8eb28acf) (ReplayFast.packedGroup 6 0x2c04e854f0036155c00c830500a6059401e80f50f1e367c07e82d1045224241ba88f503f6002201ec00b013a153c2ab8019007a203402180890a65010e01e880d001602742a78d79088900f62118145001602742a7841d0032014c12b801b0aae03fc222803d075e0024275812d0c1d00f646680af060a0fac18786c3096204946fa83f9007a0ecc1c68486807b107418788cd08ee11bc44985dd0a9e108c7dc803d028e183c27385130e1e07bc13f8e910085051e1ab8c5e81ff0064029801b0aae051c04e85570032108c005854f083a014c0b28257003613ac15c87530f060ecc07f860e828b002c04e854f0032014c0b2801b0aae05f4255814482fb03d416c8d9f075e079c8a287b70889051600c801b02fa1e0c0a2417d8032014c00d85570766150c379848f028f0ebc44787b4828b014c04e8557110e002c2a784770036006418280ec813b0274005841d0032014c0b2801b0aae0de461f82890846548c25885950c6e0abc1fc861b1a6612d4808851a825b0d643a2409d8036155c00c805302ca0de404e812512120b440969523051104b62ab801b003202740928089060a0de40968ec3072d04b62ab801b00a6006404e82770249035e91889bc813b002c00d855700320c1412b805302ca035c4de812d013a051407a878f1b3e03f41d782290df607ec2224145883a12ac25f409d8032014c0b2801b0aae0de41448475013a0f4414f90f30a8504b612b83eb061e002c44c88c90601035e0058015883a438c12b400b825a006c2ab8019060a095c029816506f205f40448375024a229c1d781c1051211d41f08015076603149e285c50b7e4b2c00585950c963f22005c4230eae1bcc1f589bd086217fc187810d01ae0fac4de889708de1344a96814504e208943dc882704c207542528951001603c492140d7828e321a062c63908ea0a241828847105a2bc435c845913f61854931933f0d62035c42c8266802b18e423a8913039a229c1828783170a03146378611108e2bc42b189fb0c2a19cc00a85068383155c00d816500a60064096817d114e0ebc044812506ea0fac237825708ee070415c8783076646b409b862903c23a440f88fe9015109f62ad87b483c3113c62d40d586ea04942378e950de604dc06a87db03ee1c3a06ac30f0de6224c2d980d5018e370c4b38565104e09f40f042b9860a0ae443b40c58f0603120e0c08908ee2034423882d1bda070407d89bd053e10840d4815b0d2e14ca210c6930a650ae61829025084201942dc82b9137a37b44068f1a85730c1414f8f1b108e217415c4421a04a47cc42e87b482fb229c12b800902fa0eaa1cbc1650036155c092829d137a11dc00c8557024a242422283af04ae014c15286d48663146c6b442a58d2e0e5a0bec0190aae006c182837902fa3b0c09241ff8b2e05ba0bec0190aae02bc1f58899134d04b600d85570032014c0b280f505b2367c04581e7121212c409287b700d702bc4d340418f1e16b42c58069038e05f201cc421085d006600c81250082059400d855706f204b401d81ff09b6229c20e803907f201ac4f8847680d7192410a88a70efa011c0e6806b218d00e6020801903fe04b42a183b30076000c258837504ae0fac1878039112507fe096844500320494217801b00820ee48aa83f88293170c0be412d8032049421784b102fe052400c804100a6059400d855706f204b445381ff0a9d04b63c48c6d0b5a049421784b106ea011c1f58379075e204c67389bd11ee10c41528477084e153c34b863d0662071c096806923b610f62a9956a866312742048518854b1e242d68047039a193c2cc856b00d1052600c842f06ea05244538582829301040b2814900360de42ab8019024a10bc1ba82a50f9e0ecc0ff8582854b00642c841498032049421784b102ca006c0208149075205fe86983b28293107400c812509620dd41f583f9082a17442f6833111bd00e60a4842e803315b40b2801b0082011c2ab83790072386417f80190546147c3be91ea8033155c00d816500820a7401c82150ada0ecc21e825706f205fc0e080190de6150c94a8837075d00662ab801b02ca0a7423b80390cb21a5c467856d03b6095c1f5830f060210bc4538019210905fe23b86590d2e233c70c82ff054900e62b68557087a308400d816500a6010414e8047085e095c1bc817f0cc201a417f8039114e14641d7851f102623bc24490f5075500e62ab801b087a198403482ff0ada30840b2805300820a74023842f06f2153c2ae95290072151c28f8567a1e6094a01cc0470efa408c1bd9617012a00e4430417f88ee233c34b866718e6071c0bf83af1d6639c445386170acd15b62ab843d00360594020829d08ee0de42d68069038e19840bf8eb31ce2185c31e856781ba36ec20e455d9a62111229bcdbd1379147e0f395f68a3318f402392090acd10f62ab801b02ca010414e8477085e1a0c32a85790afa233c34b858308ee1a5c1fc81650036011c3be88a70a7610f420e44b99cf226f221ec4151abd0eae6f689bc86c71114453805683f311dc6f9842e8083059400d855703f2010423b829daa460d8a0c2cfaf137901060fc804107f210bc21185b10d8a05942ab86590d2e34c42228019083a12ac83f4041885e01040fc842300a6006c7a586610caa01a40c284450076500c0b483b2830b))) (q (q (ReplayFast.packedGroup 6 0x55436742a3975201641bd865504a601a2142c0590816395c142429d80b2102c1ac86610caa01a414392e507ba1214232428580b22e9c972819505dd02864688fab239e3db418b84490141042e08584b2850301643308655175201a4143856684cf3c3434b85af15ed097e14e8058831f0164485818e845f097c02c4129825203ba112d00500b1004e3408059200a242c00982ae83b3282402c417783de0cda08fcd4d0845029e1d786fb0601029620882af18aa2fdc0ba86de80b3089402c822f023e0294053817708d616d423b83f9000e0a041d988cf0d2e25ec4de87e311ea23e4406843103b2099a140c477108602d446786970b9a0b1c363838103a1099e047849283b311ec7538783076905de0538059044a16d4052805908ee11ac0ec80a5044a0fe42e9805908ee1a5c0538007082217b41a280ad132a0f52053c0a500b211ac1338476814b047c1178059044a001c0528285014e05dc0d1c005137905de1428783232211ec3308568816718ec05990e6814f25d429e87811dfe154c2b88bbf03450296117811f014a11ac14289bd087201640538c12814b13940528177182626f20bbc655023e05dc11740a584ae02941f5830f00160ecc11283f900b211dc237811f045e001c2a7869f0d42195445383af0de605dc4de88d1054505de3f1801b0501029605283790382195484e866106dd0296117811f02ee26f446884e511f208bc08f8177137a23441d980a5075e1bcc2a48257044a0fe402c847708de001c34f86a10547224c2d484e8850b1f8c00d865505034b241ee82870347198403441778fc6006c20883dd0cc219543a040a5845e047c3f1805910560dec819827d0f6e154c84e86610cbe196c0d182f9050a0a8c1408463069e025406180a502ee06a208fc11f088a016415b411f84ae1114466805908ee11ac08f8caf04620022161cc930a2d08be11783cb1ba608bc161846a879708bc02c847708d61a5c161cdd7137a195433092c9058601642338f8c86c722a4005422f80b20b0c4068363079608ba1b1c8cf11a20d8c4de422f885e204c1d7822f08d50f2e21788130dee0eba1dac7e90f6e1ed450b857120510d8e82e866103450d663308655213a3e320b1c16301290b0e02c82c306b20f2a161c05906c50abe20888ee84f309e43308c2c80b3089400382c300b20fe41fa82af07660f441da88ab2a5e0fac4de831117fe0ebc379850087a354bc1f5846b07a226f421c831107c5016616184e507ea0164157c2af0c8d016612b952f07d60c3c11283f907660f8c1d786f3224226f45ff86470ba601621f1d52f07d61f8c235882b07a21edc4de8bff04e20f8c1e343f58586003c22242afaa5e1f8c4839121181a0fd470a82af1c2d0fd64838d2d117d0abe15790f30f763b8c13043d190560d0470b43b5a2420b0a1b4ce43075d0b0e1b488ab09ca10bc1b48647119e14820c8c19105850da620e83b506d10d5e1fc841d0ba213141ab43b5883a10bc4098647075e1a344e7439789c6355215dc8ab0015005e003844507f2150c20e83eb119a174415d88928027104470b864719fa004c00b80c306650e360aa80688703174c7a341a39752068a1acc445085e22ac23f4357a2ce0f52199c5e5032a420216ac0ad29bd0ae64558266856b1d7c1fa42a5840e1112144c4e12b1507765cf8659119e23e421888eb03b90a0e4bd8476844b196433d8477044a22ac235826799fe095a112c2250cf60ed2112c2670cb23864209867b044a10c40ee401b8036056c42342678cf611ac20e844508ee153c34e88cd045f327c05b41e99f56089a0b0c50504ad023687d841c80ff203475888f50d2e2d0a009c28303d202340094017802e42040b0807f1d360232112d4d3139e2d0a0f3c4450cae0eba0eacf5b083907061c0846a8377002485b83ae835b2c4c60a417d832245da0b4c1691c31035e06b825682cb0fe44ce8422820b000c2b0400f8f3e000c33d83f902ca0ebc0d683b3001e1ddc3ba847d0ac2108a007c1ad02fa191c33d83f90ba6001c00785c70846146c4558104801f05f489089bd1c2e1fec323890710fa21cc181880d08d622ac007841c835b05f489089bd02ca0ebc33d8e170ff6001c7f7876b02d207ac10682a9055e11f41f58469062211ac2538d8a82fb05941d78e170ff619fc483817d0ed625da0bed1210a92191c33d83f90ba6001c466879f0a86224a0b2c6fb0c8e19ec1fc85d3000e23344498e170ff6241c8908e17137a0c4464883ea828f0ebc40e879f00061bec237814707aa0594323867b000e0fe429385d3224206ec4de4165875e051c2db80490b8e241c40e879f0006191c33d8e172a4608bc00383030ff6264443e8a090ea60ecc0b286e502fa210416a9613056905f61d980070f3e000c2d08cb10a7105962e388cd093e10c46d980950b2e18d40d641478df6233466883f9000e073432383330ba60e6c1d3810104ad013633f8477009a1a5c32a404d919a1e7c02688f4828b0a941d7412d8006111421183b30ac20fe207fc6430b2a11c418187e71a4a128a074c08f174d027618287770af221da029c40506f600f66d7829f01d1006e0aa827d1e3a036200cc80d085e00ec4098451075d002e2ab801b02ca014c00c83050016107404e8477007a12ac07a878f1b3e03f41d7822903f6010e78b8444807b) (ReplayFast.packedGroup 6 0x13423e807f04ae0164053808906de10bc20e854f095e040433082a306e104062e8830f20160e02053c3f9000e0fac03f8257009a11142a180a7038e23340ce40a7888a11f41d980879a5e10ba03fc05900fe021c1c880a700b2242416191c3020e160433340a780b2106c48491930355021e03f805919a201fc04388ab0fe6029c6e384b50ce1029e03f8087038e001c45583eb00b224243f9809f137a0c44080844527ee029a080c0591212013460692051841027e73d8058810f0fac1d9807f00b20224057804d08fa22a417883ae80ff01fc043805901de0834a6480ad15e6145c00383f90ba622ac20a85ec80ff0c8403f81f9088901fe043804d085e0dbc20e80eb00fe12bc04f836880ff233c04387e900b225e403f808e81d7013413c865906f5021e043804d00b203bca4f8301137a234421788a9075e204c1908d1908ed021e1d9804d08fa10bc1f58087083a0dbc073408787d60ecc026847d085e021c073cd2f0889021e0ed804d095e11dc21781b5056e233c935404d80b201345048059010e01343f987832232242418283d118d63782026c059010e013420e8089076611142a188cd01ce001c1fc85d101d6095c094818f020104a609483af04ae013420e83f9010e0164484854f026a203459d8239028f42fc1ea4135809a153c09483af010e01640448445119a02bc48480d7014a08bc11c80f504ed04a6026841d010e01640448445119a02bc484872b103a42dc0a384230a9e1e3c06b8275014a08e411740eb876606d402c8399009a10740438089088a233418289090e56207485b81470846153c3c78c6b1842372462540e7876a021e043844501ce01340754087810e0fe40738705009a1074217805911b21b443f484770a9e04a41d78771115237346ff82571b2242fc06e83d5026a108c2858f4b050104a607380590da201342a784770fd2021c1fc841d0252095c6c890bf140a03741ea84230f1237fc09a87208253039c0268087083a10bc7218210810f039c0268087088a03ae0ec805681cf085422280e7009a107412f842e81cf03ac1d7804d042a111410383b301d60ebc10a844500b2039c1cc86f31216164c4de864700b2125c188812907d50856026841d085e03ac1d78813044a153c72182812a0a26f2073c42f042a1114026841d01ce097e33d8df308ed039e07583af042a1114026820704be095c026841d07aa13140738a4b0c8d08be12b83eb0016047210ac0eb075e013420e842f044a153c72182810a8d06fe23b854f23ed03ae454822f01d61114026805681d70b443be8257045e016407582990762011c3418649042a2ea40349617037e1d3c29f4299809a107424a83d501ce19640268a4b083903ae11782d104ae01342a784770766107402c800707f217446c890bf01d60f5407983eb061e0a641c0c46f085e233c44988cf086e0f12168c22f08ee10bc211804d0a9e352c20e4299850212e2117c8a904be095c0c7800b07d60ecc0268225000611142a1803b0cf60476466841d07aa039c18783f9098a02e42e88bcf0f5205f4224907d1fba537c14c811c8117146c801404d80b201344848305079608bc3f98783130e44641c083d105a2229c04543d180b224243f98ebd1f210e0602c89090f06261c3f98b8516fa0e021e5c0591212106c6388c26876b334402c422f80b2013466888a7079608bc02c804d121208e41f182d191560b42117c04d114e0ed41e883f501161fec117851681170164182878f121231ac610808b16ea264416d8d36845f0ed411743f580b20c143c7890918d634e21f1c1db0766108c28d80af088a0ebc3ab8f0887a30f2c453804d00b234141d9842307f202bc6fc83ae879701340448058876b229c0268225028d0e0602c830512122e545ba911905b61714610914e828f01640a3844486ab071422e84a0845f0fac1fc86e108ed071e02c89090daa1fec28b4103853e127a026c059085e013408185cb045e38ec0a0410386aa071c2228103033604ba1b6c6970cb10d560e38059009a00ec00183b3020611dc1d2842f23c6108c07984f1114e05220e3c10306dd0526455814186aa26f2081c18f009b01640268a0900b2013480288ab02060fe40268445119a150c0ed83eb04ae0c3c5f98646820719ec026c8ab02820dbc01d8445000611dc1f5842f00b20db445383af0d160e04211878902060ec402685ad00d2071c0a4410384ae10bc0c2847707f20f547d3842f244e040a1c0c445093210ba1b6c47706de19642178e7d0889050645583b303b60dbc2a18445119a00ec00183eb085e095c453836d02810dee00384ae86e34d9c1d7436f9156095c453842f075e11dc6ed8281068b3eac4de4317874e071c066813e85ff01641d386551935015653186c70d92074402a81b884f31fa402c85170caa05a2130c7e90ede40347f394b5106a134c2648a1704c21eea108c2b7115209e43c48211296909e63f485170cc21954b18857109b21ed4ab583710b4646ec2ce425380b2106c4cd84f1090a0f640ca8e5f0a2d05a612985590cd9021e3f4805902d2021a081c1030423082428b410380b209e4081878911ce145c32a8dff05fe56f411e84ff090a331a081c3fb11ce195439384d90ae212b4081859c8187527c061821100ce1eec333855a8603016422a90f4856f016422a897925ca)) (q (ReplayFast.packedGroup 6 0x1fc2e38017005a185c1d983af07f20fac0928193018612d42f38d7d067611ac0fa847d00220a244ff40c3801e171c00b802d0c2e0ecc1d786f307d6064c0618d7b08fa1e3c02380350a82138421484ad074213742bf873d101a1ed2073c101187d030e007807f002e0ecc1d783f907d604940c983d50172353c23e80c3107211aa061c00f0de6064c6bb8c3e80ff003c0268017075e0ecc0c9802d00fe1d6423e875307d60c3c12b85c70c2e049405d805d1156011c2a58011018502ee00783af0eb211f409287bf187e077a03fc3eb00fe013400783af017604945fc832b11c502ee0078313062a0fe42f381250fb61c2c0118401066901fe1f583af0de60c3c12b807f27c20ebc37981eb03ea11f43c78047006a0e7c13584e122a101fe187825700bb22ac262402d801e0ecc00b83af0de60fe41f58193005a108c28d875700ba01fc005810302a501fe00783af0eae1bcc0928dd500fe2fec0f780bb03ee039a05dc40129bd01fe007846f024a37542e8841d0baa175c4558257133a007e05c80bb0fb61f64054801f129e088c8ca835b031a03c202ec7570de60174193871280bb0fe444885ef0eae0cbc196911c805b003c00b83af07f20fac1d98193005a002c02e807f0207174419040ef809a224a02ec3f911220ca42f6402d801e017400b83b307f200b40c980ee82030c141d8822a81df0ebc052c75908fa003c02683eb024a0294241824f0e120cda052c04d1b3630fa02ec00f009a0ecc1f581251fd20fac1878257002e0ebc1d983f9005a1d64455800f024a18a400783150626224423e83b307f2064c01185ef083a0c3c12b889107f202b405c83d50c9e011c01a839f0276138402e402d801e0ebc1f583b30326013c052802c81d73f74073c5d7004617aa016c00f07d60494073800f024a1bcc81c83eb0c5211bc016848300fe175c2ea80c702ee09fa03fc04d1aad00b6007804d0a1e1bcc092846f13ce022c81c80a9125e07c40c390f104ae01fc1ea80b91ae2046c0fa802c81cf1f6c06fc3ff03ee4162052c00f0766064c1f5804f07d601d618784de809f013420e85d1075e1bcc8038aef011614042e8846f061e0c4c18a850d009e183425d900300e9022e026945880370554750801a802f229c1fc83eb0766022c20e85d1002e185c30d84230eea171c454800b04ae039c41580a5001e095c1fc841d0c36108c092847d01be003c23e882b0b8e1dd40928913013e38fc870887305fa19a47cf8175198a26f44d0823525760a7c89440e7801e04942a187ae8187120c1274017883a005c21183b307f217446ea4017801e005c1f583b30116064c45480e70016030c23e40e78b8e193c3ba882b0149030e0078257083a0fe4092846f0186037e0e7846a818707d418787750a1e20ac086809f1c7e402c16f80a70c7e24b400e82490ff23a2a053c04d1a51029602380350a8213e42148e3d09b9022e45388a900160ecc1f583f907aa107412b916b08d6029441580a708fa004404540bf8812040a053c30f0315029618783f9083a17441ea83b3098a000c2228543023a2f3c4798bca813f244c41587751dd6165202cc15b00af422c2ca404d86ea003e02c80571412003a009c5f71495003e02b867b00b2015c485800f1902191c22288d30a86001c00983f90ba61a1c02b800f013e001c02c890b190201342aa854300060ecc6d880ee813f015ca97800f80b2015c802800f07660fac02680e708f9003e02c8057200a003a044cd25093d003e222800f00ad021e14f8095038a127203fc39b0add015e043819b00ae021c02c8089017e26f403f85748113021c32c844508ee1a5c09783b5010f016402b841b010e027c0448517041a0b82044c00707f201fc12b847700ae021c02c809f011210bc7a584230d2e174c20d87e905c207ac102820d014a149420a83a7271e22242b9857d02150296026847d00b217a42f686c9096a02b47f3818918fa0ebc1bc83a704420f5408a824c813f01fc12b8445013e26f405281c71f5e10ba052c09f00fe099c04380591e6a015a04fc445010e11dc02b809f085e39f417f8252810f0fe403f80070766021c0528549137a23440538d57075e229c2a7807f014a151a053c059011210bc12b85d103d21072052c08700ae013402c80a506b20a7447385170cc20e9c7c78201018631f2052c05700b2021c1fc8477000e01342e980a5015a17b429292971f1e2ea433393290185029602c8697119e31f41d38c830509021e2a1844500060ecc03f825700ae021c2178185009a1554003805908361c3c0f58f8f06920d3c0ca8c3d090a26d419982ae810f23341fc807f000e015c0e380870ba61a1a043c05905d22424052405780ae11dc03f8257010e196434b81dd0a6d021e043805708ee01fc12b8445014e10bc1b68d30814f016404f81c701be05144de408780ae013402c81db010e02241b784af0a9e0772043c3eb009a11f41d98057088a0ed4043405780ae105402c80eb014e015c20a8007009a040408384ae8203015c1f5807f04ae0c3c0e38061098d039e073842e814f015c20a8059014e03ae044836e80af04041fc8477009a016402b808906de10bc20e80eb1e96108c7218261075d015e003804d03461114080809f00ae0404083c8a7009a079404fc05912121fcc04f410187660fe400383eb08ee) (q (ReplayFast.packedGroup 6 0x176411380ef061e095c22a8913251a0c0c203808881c7005c31b80188117038c1f583b3024a000c06f8543114e111400183af001247746818d1d0116451429189471156095c224908302ad038e0718237832609aa071c8a7002e006409283b30f9e10bc3ec87db0f7e0fac11388ab04ae244c07a83af0766049423781930c46332c1f080e307aa0404946837d06060bb2071c0a303c20c3c37980e2844f12f409240e381c609340cf4129835602da04dc665003644a200cc0190205015611b81250622375c21c903f0b1e29ac41c8ffb01360b4a01cc237049252b40ee81f0803301542a78129040e1bb44de854f0072063c0ce8431003100e601c812480330f9400c41dd83ba04dc2464129802e01541f581290a9e089a094c41d08ee0ecc0c983af00860a144de841d0a9e11dc092846f134e063c218862902510a162a78477024a11bc140c24904eb18140c742278dda26f40928193044e269a137d5b908f9089e09281930f7e000c415808f031e26a46654129908604a4527826e80ab0154453820680ab005c1d98055032609d411342798c26067c13bc44f033509d623b83eb04ea1114092846f03ba04dc31480a9049245148ee86a1115607c4227825684eb0fac092827501aa39940a942758eae04942d989bd02a6049423788430c5209be09d86970fb21f6c1248229068607c40c386ca81ab147409240558326005c1d980d5044d0136026805483c301340f040ed809a0dfa06bc04d01ad02f602680ec801f003c05e426b801e16120ccc04d03310976007825c818b003c0624267801e19a2130c00f0525074602681d0849f01341274111809a044212fc04d1849094e02682ea849b01344f34249809a46b211cc04d15dd08de0268434846b01344c5422f809a232a115c00f0a6908a602682c682f3003c0bc415d809a0572112c04d1b2d088e02682ce842b01348d94213809a1402108c00f0855064e0078192840f003c26d4205801e12c20fcc04d18e507be026912a83d301348784187809a061a0f2c04d20bd07760268fe883b7013462041d9801e42920e7c04d200d071e02685f2836b013474841af809a317a0d5c04d193d068e0268cae833b013447a419b809a23da0cbc04d11fd063e02688f8831b003c213418b801e1092092c00f024906260078690830b01341e34177801e20220abc04d0f510356007812501aa05168ef844481ab11dc1f5814502a6003c23b879f01aa137a0a9c12900360a7c315810a828b003c02686f307d6049423789bd07de279c04590eb03e22374314813b8fb6065a09ad2d7187d04a6332801b23ad0476332801b2a39046e349859c822b006c1ec8a69053e194c085c5590b39041e329859c8203244c261822c81fb0df4027c913108e21cc43a85bf009d03d694686790fce0c0c07a8d2521a2211a07ac5c7185d03ae7de81ad251a23a43f383032b6501fe32087750b8e01fc94682b3055a21ec86181c50921039e43980e1a04a1ed2061c7b71dd621d41648306805b1efc016824281771ddc3df82431056496205cc1570129029648995e70ac501fe48987750b8e405c946405d839602fa027c2fd0129007e2e3877510e5005e007801709b6005c21783f907d60ecc007804d024a11bc76f801f114e22a420e82571c4e31042664033809a18c200fc04d1fd205740544017820600cc1d7801708da007c005835307f20fac2da82bb001e0134092854f083a174480385b311f20b1c577845280670d8c00fc00f024a0fac00f81de804b003c02688df0249007e007801708ee0fe401284230c4a04941f583b308de064c01983af0eae267402785ff1156095c1878dd50bae175400f80a48067005c1fc80250a36229c007812508ee45bc20e4025801e01341f5801707f20094292841500ea11b409283b31086064c45383af0b6a095c019847d060a0b6408080470762147c3db8c24806701340194025801e01741d7850f08da049423b83eb076611bc421802508fa1e3c182807f04ae02e41ea82d90202011c6cf83b101fa47ac43b9181045245f495885a71d2e589205cc00f009a0ecc37981930172359c052c00f009a04946cb83ff0c5203ac1d9407f801e01340c9812507660fac02e807f115610742e88df50e0e17a203fc00f03260ecc455804e804b013437981f303ea1d6481c8629018e02a4498896b131a0b145319077004a07c40d7801c80bb0fac02e847d1152095c03f83d5114e0cf203fc8a9020203d202ec00f024a0ecc0fa88a904ae0c3c31485cf07fe229c007804d024a11dc237854f083a1744a7e826f11f100b64158450802f0fe4016807f0016005c211861b0641005e007804d00fe002c1d98017075e1bcc1fc819301c2003c2e3807f005a185c1d98017075e1bcc1f58193064e017423584a7071211f41ea878f008e150425a871501760ecc1d786f327c20faa02ec3eb00fe002c01683f9002e0294073805c814b003c18889bd08aa244c19483271122171c1bc8125032611f41c583d51f7a073452f843b093a17c496584b50ae6029489a8544814b08dc90691830966557a03fc00f005a0ecc00b819300fe146c08183f90846186c20e83af0a4e185c1f5891300ea35ec23e8475045a10c41f082d525de28ec06e835d04ad01fe03f80a50185040e0078212814b003c00b83af0766064c05240c3801e) (ReplayFast.packedGroup 6 0x95c22a878108f64b2c1f2840e80ef02a42228077020f0ad421140f18ebe1bec7a8889701bd03862e383ac81931f8400d864b0b2a0be4143880d07be0316218819a8177244c7de81cd0c9a19442ca82f5012902a63f0864302d2165202ac2e30f064b2c3258803081d00ce02a801d0d8a0224092846f07d60ebc1fc89bd062200cc03b8423017610742e8861b09d626fc12880c5088a02bc00486fb189e055c15f82730c0641a405440bd92261e0c18280bc818b02243f0820507d601dc48980c5033620345c287b70f6a285c2b88726818b244c224809304ae11f43c18305073202f61aa802e817704941f589bd07de0c441fc83af0112081405d8445017a031445582570b2a2f348e783cd060611f410b83b1198d02ee1fc820501120fac4de8077024a0fbc18880bd0176031666f83d4817702243f08913075e22ac05d8256817b112426f40bb979a11f43c1914107620312019c12507de11ac314938b0872375c0198473038e209c0b8406b92261f84035407780ee192c40140b38fc223548164077922601ae16583030b2901860018e5880ab18dc00e402f8fc2013a00ec12507d6077c00e8089040a00bc020c05500d500be017804108ee022400e876b040a0c1403587e100c202f2035c06b024900be020812507d6022400e81df024a0814017805500ed00be0988125040a0c140178077815e3992020c3eb024a077c092807707f2022400e804100aa046a020c12507f20224020811a80ef0fac0928089003a1dac03b846b1152095c187887103d6198c5f840778112007410280b3000a01dc4de40b381123e84331856880ef229c1b586631005015631d8a171f85010641587e108a202cc7e1402f8ed620ac129401d811208140178041000a04941f581df07f204944de801d023626f43f0846d08ee04941d782490172095c0da86290176015420e819900ee27c205dc69704521b247d381b880ab006c02a840925960be42a9882f020d015602a80ba81730924236835301721a5c0c7822908a6061c364401d87f211dc20a86270c4a186403a88ab04ae108c3c0812508fa0ebc08d81b5049208842368843179a4654227819f02b224b44b48953003a03c482d85d7044a0f840648697033a1cb407740c98192015602a82fd0ca50106017812507d6077c1fc812507d60224020822701c2046e05791b681c30c1423b81250f061f840418257061e02f4064854f0332067403bc431101a01da05ec697017903263f080bb07c24b2c2e781eb0afa1ca205dc01b00aa2684315865303f60a7c41782dc81071f8418284770f0622ac2a780bc80830c141fc84770f06185c20a86250a4a108c1d88d9f23d6011c2da81e3047a020c02084d3043102e63f08455003601dc1ef880d0f66046c0ce40778036563c3db87b505f209f41458559081202e202ac01b0b3a156403b402f811208141f58477075e00bc23e8005137a0154235818b238e095c455841d0086107423b87e1088e0cfc21184ab105a13ac09989c301350156102808907d600bc00289bd075e11dc02a841d0a9e00dc0214055937a0ebc23b8055088a11dc09283eb08de08140a884de80ab02240a98697006f1f840ce80c9031d00be1d78477017611ac0c58055137a00bc20e80430fc2361c01b83c8805f062c235812502e636243c187e1205a0d8426b802e80ab10e40d7805481770ebc23b80e1017610740218191079102ee07083af08ee11bc09281731156095c05d844502a309240da82790c5216340fa40e1860a1e0c1d78477024a054420e8f1713e2111440687e110ee361c0704151937a04940a880af136d05463c1902d09ae3ea4146856881cf198c03440c9842a10c44068341011e083c791840907b100de3c187e1205a1c8c0738dff06c2135c104884700d2032401b402f8f061f8407385691bfe211c0a880c9005d094e3f0830a849b198c332806883ef18cc77887d081770c143c187e1205a02ec6ff836109ae07ec965856902a203041ec8045090a09b20fac4c1014506463c187e1205a37fc1b084d70ad20544a8e40dfa3ba45140c88d0281771f8417d408983ee022400c83eb024a005c05d8483024a0ecc235884301be26f40fa8d88817700641d98125002e064c12680bb134d0936489847d00fe1d9421141f7875e02241f581f704ae093423584e5234a1cc40cd424d81120ebc00c83b30eae108c3ac847d032630fc3df826a83ef006400b808907660ebc3ab84230eb211f41f5819303ee26f41208125004b120c0124241922630fc182839908aa19e40bc41f7908604941f780df08d6244c0088c3f073220340cd8431087507d641589d283df36a41ea4089811204942418193199504061a0834c81c7107431b86a3251a06743f38287101a1eda06fc3110872304c4e5819b10e200cc40282bd03ea07dc120408b810620b40b7408988da0fac1d98125011610740448003088a037c071842f007634c40ed88490d5a07bc0cf89691a5e094a071c3eb0766049422280e30d463ac440680090dda26f4080826e82ef11541eb41018032244c1f5801702020c143bb88a916760f54743825702ee406c96582a7086243946d640898116022409283b3085e08de3e782368113107400c8017011220ac07186a30dda274c4de4089824a064c4d383b3075e1bcc20e801907d6005c0c987bf01c6))))) (q (q (q (ReplayFast.packedGroup 6 0x204c236819d048a066a018c1e502ba1232015c7ed0b290096356844d1825005e1c6951c802b1b041f54005802a0d8c00a800b06f200141f5802507aa0e2c1c4847d08d60c144898017017a0b8c3c1842d1226200c0bc81cb11d22f442514017800a009401883af07661bcc01584230a56107400b8ec70c6d00ae00b83eb002a0f541c4846b071611f420e800b040a04d41208445137a0c4431b85d914e50096018841d075e0fac0928005002a002c01284a708d611f40158035006636241fc84230f0622f402a80b28067011c3c187e1199d00ae1f58015004a129c23e8031083a00140058017076600cc21181bb006210740028025002e11ac01580e3137900ae21c89cf0c6d0096018841d002a0de400580050056009401b804b00720ebc23e84230ebe13ac0208d1d088901061fc85d10c3613ac00a800b06f2009448981cd051e11f41f582050fc23df430688bd0d2603740548c0f137a39d4049819b101a1ed42ac809511d206a201cc913039a0a3c3228679038604fc04a80cf0b7e165c40183d2806f00540058379000a00ac1f58125040a00dc4de83ef00c21e043278675039a00bc03580f9001e04e423d9310806f001401586750062015c05d402b800a07340128031083a00540058379002e0ecc322802b0846012c1be81bb038604fc02780cf1d4100ae48981ad1f7a00ac21886930012065a019c0e10f1e19f40de402b922603aa012c913060a00540058475045a07344748bd10b7e1e0c00b86450b2e3e7c9e240058062005410283eb08ee10742a7800507aa12541c5838908fa11ac012802b19ca0fe2015c783060a0ebc20e8477024a3c5c4f88445101a1f84223830a804b0fac00a83af0016081400b83b3071211ac237812505020102002c125040a009401980310a9e10741d780150016081401c84230956010c23e80050ebe00ac22280091b1900ae4de80370055010e23b80830d3900e6019803108ee0ebc00a800b06f2081401c8005137a115410e8447082a02e415240398a1e11b4382810d06a6210c11f83a91b3e0e3c20a821712e625943b48d0301061112019c10d0062153c20e8477075e0fac2378125002e0ecc019842309d61a7401c804308d619bc81f89bd031e10c404d404388ee00540058353040a11b41c7823f000a26f4527811c807307744b840338766153c20e847707d611bc0928033007211aa019c3b3002e11dc1f58125002a002c1028033000a01064de80430de604742ec8ccb064a03ba019c78f03a500c615d8014803b13dc7554015820600cc0a8801507d60f541fc8d3d0839005600a8031003a02241028077008100ce0a8808900620074019805d02a60eec0918131009603520a9c08900623e840ad801c82470fac23583d5083a45ac12b40d581aa3e843b590c30c8a45240e4880317e201a415482e50245017645480308067022400e80330062054402e88a90262054c295816082a7244c7d080d5045a06042b440d58c8a04c43b5804b193a4a341b08a0d04b1017600e80890062054402e8015193a0daa00ac031115205440198015137901760448031003a430c4898fa10ed60c142b48b3b10f61efc2df805d01a905464538031824a0fac01881de80eb20340ce40479b120492018c3af044e00cc00e8089008e1074351803107f214c402bc3f9083a0fac22d87810b8e244c1d78fbd039a01dc03a84590342054422280030012264437d88731f3e015a0a8c4590f021f84ac78d5b0e52134c264844280eb3ef43c0841d0d46244c1d7802f0cba1114001800908661bec4018f9f02ea065c218805787b609c40ab40318066011c20e83af044e00740448675084600c408d8152808f00741d783eb024a089c0198089016e011c1fc805707aa149c6bf4057816e108c03a88ab00ee095c23e8bcd0ebe3d44218844502a21f8486f821e808f022400e8033044e02dc489811b02d2111402b83cd09bd00d63c085c70c9e038401a8047073e16842cc89d500d207242b54169870e4a320adc67d0ad1054e4898645039a19e4965928d20de1fdc18181ff0129054635c81c501f6498c0d485c502ea099a08dc1c5122619e458990d0816f02043c08913016e046c024856f01924b2c2458cdc823718d433a87810b8e244c29f859909f6099c04a82fd00b903264898fbd039a41bc2b140b78c6a19d448982e3060a004413381cb0b2e0172057c8ab0a1102060e289130b8e1ae431a86f080af18b494683030cfa200c017887d10ea3af45ba80570dd2479c16d804511561284b238269077d015e94681f7141a0d8443e8ebd022e1b4c63b861480670074044803307d6015c45380c90102107423583d522d602da02bc3eb011200cc00e8205045604944de83ef00ae02bc72c408181921dac31b811b0ca2056c040859d0c960a82040c15b0ca202043b585c70c9e16ec32588030c861654845846102a2096c2af859c82371dac861811b012a192c2ca880305ee21d4373887682371dac2df811a82a30aac0c1411b82461652064c0c900b3116402c40c992261dac861864b100621cc43a85c514ad01de48982e3259608b202bc76b0c761f8463790e71f7d015600d84410266015a019c12500aa11ac1f58033003a02240648d8880ab0ebc1f58033003a022405484450012015437d847d00ee1074267847d00ee107405d83d51366) (ReplayFast.packedGroup 6 0x5340604113800a1f8486f85a5135d0446002847b072904361e48103800a101408a40ed88be0012075c005039a16948978639062e27d4855839c80c7001408c8063271d038e00287891361038600281cd14fe01a457880cd181d02763b58913013a17143fa8872813b00143b583b680fb01f440681d7014101f6002807b013a01f206fcc1d000903560c9825e81871ed43db80c30aa6156477a9332819f182c8c48e37032d01e600282330c824a3433c841714fe4ea48a188e9040217ec8398078817b07344898c7f051e0d542d580951f3e56ca05dc005052211c453f826711d20334879949f06a102e600286430b2a11c41818d228167001423882632a6651dc16d8a5a81630a5c0024035800a4a8401a40a9800a3cac23893a900d2527c18182b1016243cc12f40a1800a199403e409b8c420012049c7811ca9023e406819a80ff244c03f4089a71e0012042c005074e19142964083800a1dac4d84077800a185c18b809680e33e843b5806101cd01ae002876f1fce052c39140619c0a001202dc775218627ac71f81d905fa0c0c03480950afe3ffa02bc0050022132ca99405587e63962027c005039a0e9c31c813c8073001411983911b461e0401c8049009e019420c894b14fe132447484f50a75013e0028da3007201243c082331226200c08c82d70596134c17e853b205a1fc2023c00507223cac33c8118807b192c01e4041824e001201ec0050c86046201ac005006a046201cc00507221e0418d402f8f020204017403580ce42ac2a9928080670d240024031800a19f49468067041a200ca1b85fb01b500ae00283911e56199408c4027800a0e9c319852c804b002c02f816d1a4d00660028913074e03fa00ac0050466244c1c883550f7e090c423887880170c8c002c0050032002a002c01900721c1400a846b07d60494002872b040a095c2728026803322a4002c005002a10bc1d78813004a22ac00c83f9024a005423583af000a10bc20e881307d611bc018822f2112076c0f84019800a10bc1d78813048e001400a842f075e204c00c802589ca066a00cc3af115600142178813002f11dc01b8124802b005c00588a900560ebc00c8017000a10bc01983d5002a11f4012841d008e131401e84231c86013c4de80350081013e3ad81cf1026323c37e86ff1c82112c2fb403d8066006400b801508fa009402383f9098a10741d78005085e204c015800b06a600f44de80611d6200d201ec3af083a17440e7846f024a08e40f64033800a0ebc00c8017001610bc10281cd004a107401984af1c860d9432192ca80670094002842f021a006400b800b06a60fac237812508da08fc023838f07f200c44b8402b800a081a012c2bb002f001421783eb08de049400b8025009e1074351802b07f222a412b8033033900ae012804f083a3ac401c802b00320014406803b204e4a32019c30f03d200c4089402b804a005c4de88a7083a1a8c376402580660fe4027841d002e001421783eb004a1ab435588a90056095a012c005004a04bc222402b88de015409240258072005c00c80250c864b2c015844100790096027841d002e00142178205095e26f411f80250896076c038815912c6255445480a104ad013e453801680730814092800502fe10ba019c6370031005e002842f075e00cc20e8e43000a10bc01c83f90066013c4de841d075e081c00c80570846010420e8423085e13ac3ad8813006a11f4321801700b6095a02bc20507d60014217803907f200cc027841d075e081c00c846d00ae1114035806107ce076c06f406b875e1bec187821280c3111400281250cee107421783af102611b412b8c1f039e0d5c0cd84530582088a02bc20507d60014217803907f200cc02789bd083a17441d78813040e0064237803508fa0f9c321801704ae0c3c110811101de1bfc8ca82650e85005e9658017050e05da01ac0350b29013e20e846f024a00940ed81ec8067001421783af00ae0f9c23e803300720fe4103801907d6013c1e18005085e0494236805d0cee11140428c4901bd01762ca805d012219b202ec595080e3a7a02bc0330072001421783af040e00641f58125040a14bc1fc80350b2a013e409846f024a22ac12b81f90d4e1aa413b804e80ab0444027c03103e100e600c8039008f1074002842f075e010e72186368083363c2224039800a10bc1d7803907ce11f400c80330986204c455928d04ae08840cd84311d3e0dca01cc01900660014103842f024a0814254928d006b1fb428a4033800a0524217401988ee049400c83f90066001421783eb08da00d42a784151152095c19e862901da1b2201ac8a70065006600280190066229c2a78477083a04c42118d4b085d00ce23b8005085e04941d78813006e08140028033095e10bc1d78813031a0fac092803509be0d4c1df822503360f84218849d0936392412a4035840a001401984af085e0ebc4098019031a11dc1f5846f024a22ac12b819b086200e401a83f88073001401c83bd07ca1c8c3908a1709ae570a01cc3eb000a0494102833909aa08941f0812b10ca269c1ed87bf0cee023c39382a921d900ce002842f075e204c23b8125006600de4f8841c8067049423783eb000a10bc23b83af00660fe44558257006b00c40da8111049207c2019c005085e11dc1d7801902e6108c3ad85b1047e)) (q (ReplayFast.packedGroup 6 0x540288445004a043a028c41d0d460fe450284231226009412b8147005307940978913022a3ef4043800f0b46166c78d806503bd0096097814b08aa07d40bb930d09361274a4f81950365005600c802307f20ecc0058011002611f400a8423004a0414222402587f2174c1d980a1025e02940f28913022a498c2df8086802b0ebc1d9847d0eb204bc0648049002a18d404085c7025e244c0f280a5012a1bc400784fb039601a42be907a80470ecc00c800b0022004c011841d0bb21a8c01483c880470ebc1d9847d0eb203d400ac8ab021e1112009c12f12260ebc045818f045a07e40018009039610c414f80b102ca004c039841c8027047461f81fd08f20562008c00b00320ebc1d986f3032626f401283f9002211f400a841d0d4628142118023002601442a482128027107435183af07661d641fc85d307aa131427680130c1213bca838a4b20a217da009c3af083a1a8c1d9819309da1bcc412882704260c740094051829602f47de800f00a1008e09283af07661d641fc8193088a000c263831f063a07cc6698055004501460a58051108e20b442a80f908ba03841bb85731fca1eea028c14b12260144750843b1f3e0334474813d0b360262028c14b06be02ea00ac01108fa26f400583af1156095c2248221189a0de41c2924307aa03742b7804b009d00462378125003200941fc85d3137a002c48983af0766064c08e8305016a10743518a0500f2108c00a8355034a0044262884709da131c18f831d04fe014472c805507e2031a05ac3f9115601e2050c31907f101e62e9819307661bcc036c54901dd00964de800b003207b41ea8025083a1764351806d08fa00a412b85492a8100a61d781ed009210741ea814b00f200a2036c0b10015009600581ed07aa26f41d788ab04ae152422480b101c9002e092846f003211b41d983af108611dc34b806d01420f0c05a83f9014646dc09b805f0fb6002c012816b082a1b2c455825703c206d40e840b588ee1a5c0ce880d01fa1a5c75087e701a608540fb40a3816a0eca050c01908ee0ebc09281d7137a1a5c41283b3024a11bc13a406d828a049200cc3af076602840798019035e11140368257014648a423e40a3835e111409283af0766028c211851b2491028e08e8169187d01b6097814b261a02e40a74019814226f403682570a92033c23e83af07661d640518449003210fa067c0cf000601b407980a1075e0ecc379819301fe0cc421140ff8022190c05940cf8142244c08e80fe80db11bc4de80f307f202841d783b30de6064c0a580b902361114004819708fa1d64455841d098a174406786ad0d56340c4ec806d063e084a0cbc3b31156107485b8423187e052c0b4c1b90b29046e0a5891301fd043e7a8825681e718dc050c4770142035400d81030292046c20e40d581aa0492051cf51088902861d789bd0142095c23b844921d609240cd8827033e04941d98137024a11bc1d9819320c6544405140a9832e107a050c12508de26f423b83af07661bcc0c9835301420fe4054847d03e622ac20e84150a9e174407781cf21d608a418f831d061a3eec10140a981420fe41d780a9084622ac0df841c815311dc1fc819301e616d41ea88ab083a153c08740a1824a052c0c980a102d21994054416982d219940b6404181a601020c1c1230376060c855417f80ba165409a82870e9a409a06cc5530fd610f489a859d0a9a03620a8c15b07b20f5c0aa874081871f8486f81fb003606bc06186530b3a15cc0ad406f82461e0c0a8806f1006034c0bf41c3803606bc332818b067e44a4230884681db18b40e180ed024e4a32102c01b02064c341e441ff80560f220d7c595026a06ba045c91303ca04bc08e808a835f006c6868594823710c40d740fd868203a48ce829f03ee034c08040338cca006c0ad83dd07b2527c0bc83670065039e332801b02b60f7414380e681eb4b5c08d80fd122603d20a7c1950271022e0a78305010e072c750808a83cb115c14581e4822304440ff406781a24a34033812702fd06b6332866302fe049c0344053835a0932002c053000903fe07f800481b7036c00240e981d20012100d2f7000907fe12e800483f7323400241b3836600120fcc29b000907de177800483eb092c00241ed85220012006c00d000907a65df800483cb43bc00241e3a28600120efc86d0009077664d800483b7252c00241d99b4600120e9c889000907262d28004838f29fc00241c395f200120d2c1a5000906f6460800480f701ec00241bb9e4a0012079c0f3000906e63008004835b172400241a9977a00120d0d2a1000906666058004832f4c9c002400b8016100a0c8d60b0009063ea998004830f397c002418397ee00120c0d589000905fea2b800482f312dc0024171a75200120b6c471000905a68c9800482c3472c002415d8016177a0add131000905668ad800482af3cac00241539c7600120a8cc990009053e613800482970e4400240d381a60012068c0d100090336066800482932e9c002413f869e001209ec351000904e61a58004826b1034002412f880a0012095c4170009049e10680048247082c002411d874a001208cc393000904561d380048187062c00d90df01860d1c32987b30b39044600280d1263e4a3426b8eba818300140888781029e169410d811308f6024c605884700d2) (ReplayFast.packedGroup 6 0x4b2017c257070a050a016c0090eee04740d48594804b008c1ea801b083a004c00582570012027c012847d00920e1402d8059137a1524aab40258026002404f8057187e04ac66040238172004e00883f90016095c00983d500360cf2009c00900220fe423b8007022a229c20e84151a2e02b4009812f0271004e25c825680230044004876b00c24a340094021a15a095a009c01308ee11ac005825719fe002403880108027002400881310ed601047d0816d03c6095c03080690106012c03b807100260f5400d808c8027095c0c08027137a438c20e40118022002c12b8023004211aa008c01300220f54004807f0046006c20e852b0d46176400583ce804718dc009c01107aa002423b800b04ae004c2358a030461004e005825708ee00441ea801b083a0a5409280090026064c01689a68027008c00989bd00220f54012846b0016095c00d81d4804b00243bb8305115201ec489925910fa171405940138026008e23e89bd00220f540058257070a006c685841c8027049423b89bd00220f54009846b00160e0c6f74013824a002403e84768023004423580130c6e002c12b8021803642b420e401b914e002200ac8a702bd004e008847708d60024453841d11520092008c00b04ae06044de81ed015211da005c8a900130ebc0058011002600541fc80090036008c20e86a30b1200840fd87810b8e00cc0894023824a00541fc8023000646da011c01b00120054009800b0fc207ec86f88ab047613940cc8023005e023c3da402f875e11f4211875f04ae08840e0917f0ae21c9c0f581ef0ac618e430a80fb02c6045a011c00b00261f8445581fb003600243c085c708f6024c0e480c102b601a41e081da803700242358015002211dc13081e6801300541fc8011075e008c20e8021024a0044011841d0d46006c00481d708ee002c00a83f90072095c01787f50fee02240a3402f824a004400d800903ae11dc005803904ae008c20e86a3122600541fc82d70596264417e80950b463ef40a34023824a004400d800903ae11dc1d784450016076423e8013016e041a00dc00b0022004c00a801b12261f840978023108e11640e28149093e053442d8d4104cd008e48981e501d205bc14f84810342040200dc12508de11b41fc85d3000e0f0c23b801b0d2e108c31284f3236e017c364816b02b900560088023001203dc092800b0022008c00481d708ee0054009806f251a04d409388ab02f1008e009800b00de11f400883af0fc2111c211875f00461074351802f13a620347f6806707a900be3f0827a8047004c005806f0fc200542358011022222ac12b821b078206640768cff08ed0056092800b0022005400481d7006211da00ac01300161f842238011006211dc34b80750f6a03a4812829f2722055c08040138026001c115812500260fe4008800b075e008c20e80150012131c0eb854908ee00e401040158022008c20e801307f20ebc01083af001600440098023002a107435183f90ba61e0401c847b0392095c04483d5098a2f2a00ac01b0029008e008801307f2174c00383af0046111437d88ab00d9008e00581d908fa26f41d78023115600bc12b854900960884224843f009e03749214023802226f423b86971f51006e1fc80070f0211ec0e4902d011212d4292904a802726f400d86bf024a006c008800b075e004c20e81d708ee19d404280aa803726f40088009003611ac21c815f0012006c235800b03f620344de801105064a3433e8127115608440bc401b80161f842238011075e004c20e85d9002a1f842238423010a011c1ea90a104ad005620e86a30bb2108c9458476802726f400588ab004e095c00a83d48023004c008801b08d6008c015403582b60f640aa8195030e01a200dc0110056004c09782048023004c008841d00160ebc037847d003600d422286fb099e1e0402081ac806b002c009801103fe070c1e4401b801600440ff801a802704944de801308d60bcc4de801308d6375c009800b00372034004863703160cfa009c0130056006c40689bd0022005c08d83f68037004c00587e100221ed41e48553029600d403181608027002c0ff80118016004400980c300120e5c2224013802211ac4de86b7002211ac4de800b03f6004a008c0110036040c015401b8022006c015c003059a049200dc9bd1156095c6f6800b0fc2076423e880d0f6a154c4de88ab04ae11242a483af087e045404d40118016009c00883d4802b002c0ec847d070a0ebc11091ce8023002c01581d908fa0ebc008810d088a0f0c23683ed02aa03c440181208023002c0ec847d04ae0e141d78221239e26f2005c0150022002c1d7841d1d62064c1d9801b08d500ce4068eb0804b068c12b401b824a209441389a719960ff4092846f083a04ec11a81f08023002c00d846b00220354011c1af04c1006e008800b003600cc06a401b8c6e002c0088015083a006c1ea846b08ee280c12b81190322093200dc63701a211dc029801b0d39005600a800b075e11ac1d981931156095c0d586a90d4e0784092846f004607c409d89a6804704941fe8cca802b0054005846b08ee0ae4005846b002222ac27286b501ce098200cc26104bd0056008800b115613941d781af036100460058010802702bc23e4011832608aa005c3b3075e006400589130022004c23e87590046))) (q (q (ReplayFast.packedGroup 5 0x2c013928d07aa11dc34b8fa2802f002c12b81530689004e005801b0023002c1d7800d08461d6c0098445002211f4087800b002611140068423075e22ac0db401380260f2400480110026081c00683bd0392005c00c805d03ca0634329830901b206240bd8175021602fa00cc1410015005e33181bc80270494004800b040e003400883bd03920ebc455841d1cd6165423b40118012002c1d7820702a626f40658009024a002c1038123075e22ac0b8841d0c8639ac23b400d8012002c1d78207003e095c006844500320024092867707720b32006c00b00260ebc40980f7001600240088635075e081c071847d003e095c409801703ca158c00683d5070a002c23e822107ce2f843a184e125e61ce2006c12f022a00340ee81d30aa2007200fc00b0026006e1d7881302cd004e00483af040e0044009803d0791004e455825700261114071800b003311f41f38f508027002c455825702fe0d12008c00b024a0ebc409847703ae04940058477075e204c009802b006e002c0048207002600441d788130032006c0f2865301b206240ba80350122167200dc3ab04ad00660048207075e045400b81e503ba194c06c401780160d1412b401380160494008825708ee0ebc40980370012081c26a83af02e61994317833908fa036c77882212156161a008c00b075e204c4558016801710bc004c00b08d6002400d841d00321a8c094400f87c2093a005c00b04ae00441fc801b083a006435181470026002400780830ed6018408a809d10623504070401980260024007876b00c21652009c01107f211dc0038843003610742a784150ba208a411c8f7d20fe13cc28881d0801f003c005801309ca006c0af400f804a00441fc8013000e0064009801b083a1a8c012800b00220fe42e983a3003e150c01185c70012004c00d841d1226002c00883f9000e04540078a5f014e33042a485c1025e021a00fc0130036107435180230016095c00883f9028e244c004882b003e1f9c3ba90e101110096011891300361074005801107f2004c00485290c3604540e684230eea3ef40078693004a33044f5801f034e203424e812f01ad009600880090a520454011801b083a0fe430d84230b8e297c7de87751226002c009882b0052438417381c68047006c00884150a9e11dc005841d08da095c1fc80130ba6210c4e780a302fa113c85f804c8033146c8254013824a0064009846b0022001c004800b09ca008c41581af137a0094138895b0f6d0096092846b137a0fa42a4818480470494003825e80330494009846b0022001c00c40138022002c009801b083a008c1ea8025008a00b423e802f035e) (ReplayFast.packedGroup 4 0x3c0978017000a1efc3f590ab0fda05440aa808908b20a7c4d081090ab2037c2818f6b0599003e0058125137a003c23e801104ae00548d7846a802b26f400882570892006c00a800c8037003400d801104ae26f400b800f08fa229c20e801d0c6e3fac1ea801f0fd61fb4044401f803e003400b87470f6a154c2b881e90111007e6908016803b003400b800f08fa1dbc32181c901123fac1ea401b890e003200cc9d1050e165200bc00b024a08dc1d94013914e0032007c00d0306003a008c8a90019003e0c98125134e002c092800d0f7e1f3c0dd83b2801b002c006800f075e1394409819a801f002409280110032004c33b801708fa003c1004017824a002400580130cee0ebc409800d0ef611aa009c00b002611dc00d8011075e22ac20e8e43002d004e092800b00260eba00dc00b075e0034235881309f90066092800b075e22ac20e8e6b008611da00bc643088204cc0a84013902622ac01b40118012081a006c00900160ebc103800d08461d6c00982570022111400b81531ea211f200bc257295626f2008c00b00220ebc40980f70012002c103800d075e108c0088013002e0ef40e4825708fa0884025875b1026006c1fc80191e9604bc23b801d018a052200ec01d027203ac0ca401d88460de408a83d5032a00fc700813e8037)) (q (ReplayFast.packedGroup 2 0x55453483dd188e1ec42ce4007801a003c4548257002600142358daf000e190c0ad8018800f10740d18476800b00340078017025e004c20e801104ae00143518015000e0fe485f83d5022a077409c87eb015a01ac08f4015801a0014008825700261074007801703020f5404b90fa800b003409280110026) (q (ReplayFast.packedGroup 1 0xc003803b0002001c0928db70015001e00284448007000c002c00508d6004c20e800700220082003c00d000a003c00b88a9000e1fac855815b02a2) (ReplayFast.packedGroup 0 0x9000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2473151 : (runProg 6 (evenMask 217) (s2473151,get4 s2473151 0) p2473151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h60 h63 h64 h110 h122 h123 h173
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u127 := (R u63 Z3211 63)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u210 := (R u173 Z3737 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3462 u208 208)
  have u145 := (R Z3481 u209 209)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2473151 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2800,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z876,Z3950,Z876,Z876⟩,Z1500,Z2172⟩,⟨⟨(R u71 Z312 71),(R u57 Z2916 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1034,Z4019,Z1034,Z1034⟩,Z1618,(R u110 Z2371 110)⟩,⟨⟨Z513,Z3301,Z513,Z513⟩,⟨Z1202,(R Z4087 u60 60),Z1202,Z1202⟩,Z1783,(R u57 Z2505 57)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3644,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,⟨Z1380,Z4160,Z1380,Z1380⟩,(R u110 (R u70 Z1951 70) 110),Z2685⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u63 Z2820 63),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z907,Z3967,Z907,Z907⟩,Z1525,Z2230⟩,⟨⟨(R u1 Z379 1),(R u123 (R u121 Z3027 121) 123),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1086 70),Z4036,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1638,(R u63 Z2392 63)⟩,⟨⟨Z556,Z3318,Z556,Z556⟩,⟨Z1237,Z4105,Z1237,Z1237⟩,Z1826,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z727 71),Z3866,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1410,(R u71 Z2003 71),Z2701⟩⟩,⟨⟨⟨Z162,(R Z2858 u127 127),Z162,Z162⟩,⟨Z952,Z3985,Z952,Z952⟩,(R u63 Z1543 63),Z2260⟩,⟨⟨Z448,Z3098,Z448,Z448⟩,⟨(R u7 Z1124 7),Z4053,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1710,(R Z2433 u127 127)⟩,⟨⟨Z580,Z3382,Z580,Z580⟩,⟨Z1306,Z4123,Z1306,Z1306⟩,Z1851,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z771,Z3913,Z771,Z771⟩,Z1426,Z2048,Z2754⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2897,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z994,Z4001,Z994,Z994⟩,Z1572,(R u110 Z2306 110)⟩,⟨⟨Z478,(R (R (R Z3182 u46 46) u64 64) u190 190),Z478,Z478⟩,⟨Z1168,Z4070,Z1168,Z1168⟩,Z1746,(R u110 Z2472 110)⟩,⟨⟨(R Z628 u69 69),Z3501,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1347 u59 59) u155 155),Z4141,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,(R Z1902 u69 69),Z2659⟩,⟨⟨(R Z814 u145 145),Z3929,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1481,(R u57 Z2083 57),Z2780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2804,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,Z3954,Z884,Z884⟩,Z1510,(R (R Z2191 u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z2924 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1041,Z4023,Z1041,Z1041⟩,Z1623,(R u110 Z2377 110)⟩,⟨⟨Z525,Z3305,Z525,Z525⟩,⟨Z1212,Z4092,Z1212,Z1212⟩,Z1796,Z2554⟩,⟨⟨(R u7 Z695 7),Z3670,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1387,(R u7 Z1968 7),Z2689⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2829,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z925,Z3971,Z925,Z925⟩,Z1530,Z2238⟩,⟨⟨(R u65 Z405 65),(R u123 (R u121 Z3040 121) 123),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),Z4040,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1647 1),(R u63 Z2398 63)⟩,⟨⟨Z564,Z3327,Z564,Z564⟩,⟨Z1272,Z4109,Z1272,Z1272⟩,Z1836,(R Z2593 u122 122)⟩,⟨⟨Z735,Z3901,Z735,Z735⟩,Z1414,Z2016,(R Z2722 u181 181)⟩⟩,⟨⟨⟨Z188,(R (R Z2881 u64 64) u184 184),Z188,Z188⟩,⟨(R Z972 u148 148),Z3989,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u63 Z1547 63),Z2264⟩,⟨⟨Z454,(R u57 Z3111 57),Z454,Z454⟩,⟨(R u71 Z1139 71),Z4057,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1722,(R (R (R Z2458 u46 46) u64 64) u176 176)⟩,⟨⟨(R Z602 u5 5),Z3388,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4127,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1869,(R u123 Z2637 123)⟩,⟨⟨Z778,Z3917,Z778,Z778⟩,(R Z1451 u157 157),Z2059,Z2760⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2901,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1000,Z4005,Z1000,Z1000⟩,(R Z1585 u127 127),(R u110 Z2357 110)⟩,⟨⟨Z487,Z3199,Z487,Z487⟩,⟨Z1181,(R Z4074 u60 60),Z1181,Z1181⟩,Z1752,(R u110 Z2476 110)⟩,⟨⟨(R u6 Z644 6),Z3545,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1356,Z4145,Z1356,Z1356⟩,(R u6 Z1918 6),(R Z2673 u60 60)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z3933 u60 60),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1485,(R (R Z2138 u46 46) u170 170),Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 Z2808 63),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z3959,Z894,Z894⟩,Z1514,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z2928 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1053 u69 69),Z4027,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1628,(R u110 Z2381 110)⟩,⟨⟨Z532,Z3309,Z532,Z532⟩,⟨(R u57 Z1223 57),Z4096,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1800,(R Z2564 u178 178)⟩,⟨⟨(R u7 Z706 7),Z3756,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1402,(R u71 Z1988 71),Z2693⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2838,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z931,Z3975,Z931,Z931⟩,Z1534,Z2252⟩,⟨⟨Z425,(R u123 Z3084 123),Z425,Z425⟩,⟨(R u70 Z1102 70),Z4044,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1679 65),Z2409⟩,⟨⟨Z569,Z3353,Z569,Z569⟩,⟨Z1281,Z4114,Z1281,Z1281⟩,Z1841,Z2601⟩,⟨⟨Z749,Z3905,Z749,Z749⟩,Z1418,Z2028,Z2736⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2887,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z977 u148 148),Z3993,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u63 Z1553 63),Z2268⟩,⟨⟨Z463,(R u63 (R u57 Z3118 57) 63),Z463,Z463⟩,⟨(R u71 Z1148 71),Z4061,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1730,(R u110 Z2462 110)⟩,⟨⟨Z612,Z3425,Z612,Z612⟩,⟨(R Z1321 u122 122),Z4132,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1884,(R Z2643 u113 113)⟩,⟨⟨Z787,Z3921,Z787,Z787⟩,Z1456,(R u57 Z2067 57),Z2765⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2905,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,(R Z4009 u60 60),Z1004,Z1004⟩,(R (R Z1609 u64 64) u160 160),(R u110 Z2361 110)⟩,⟨⟨Z496,(R u63 Z3227 63),Z496,Z496⟩,⟨Z1189,Z4079,Z1189,Z1189⟩,Z1768,Z2486⟩,⟨⟨(R u70 Z664 70),Z3582,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u123 Z1366 123),(R Z4150 u60 60),(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u70 Z1938 70),Z2677⟩,⟨⟨Z856,Z3940,Z856,Z856⟩,Z1490,(R (R Z2142 u46 46) u170 170),Z2788⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u63 Z2814 63),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z900,Z3963,Z900,Z900⟩,Z1519,Z2224⟩,⟨⟨Z368,(R u57 Z2953 57),Z368,Z368⟩,⟨(R u6 Z1065 6),Z4032,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1634,Z2387⟩,⟨⟨(R Z551 u140 140),(R Z3313 u127 127),(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R u57 Z1231 57),Z4100,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1821 u164 164),Z2579⟩,⟨⟨(R u71 Z720 71),Z3816,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1406,(R u71 Z1997 71),Z2697⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2853 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z948,Z3981,Z948,Z948⟩,(R u63 Z1538 63),Z2256⟩,⟨⟨Z437,(R u123 Z3088 123),Z437,Z437⟩,⟨(R u7 Z1116 7),Z4049,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1698,Z2415⟩,⟨⟨Z576,Z3375,Z576,Z576⟩,⟨(R Z1292 u154 154),Z4118,(R Z1292 u154 154),(R Z1292 u154 154)⟩,Z1847,Z2610⟩,⟨⟨Z760,Z3909,Z760,Z760⟩,Z1422,Z2040,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2891,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z986,Z3997,Z986,Z986⟩,Z1563,Z2274⟩,⟨⟨Z472,Z3158,Z472,Z472⟩,⟨(R u71 Z1155 71),Z4066,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1741,Z2466⟩,⟨⟨Z619,Z3472,Z619,Z619⟩,⟨Z1330,Z4136,Z1330,Z1330⟩,Z1892,Z2651⟩,⟨⟨(R u1 Z795 1),Z3925,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R Z1477 u89 89) u125 125),(R u57 Z2076 57),Z2770⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2909,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1025 u5 5),Z4015,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1613 u64 64) u160 160),(R u110 Z2366 110)⟩,⟨⟨Z506,(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z506,Z506⟩,⟨Z1194,Z4083,Z1194,Z1194⟩,Z1775,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z673 70),Z3613,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1375,(R Z4155 u60 60),Z1375,Z1375⟩,(R u110 (R u70 Z1946 70) 110),Z2681⟩,⟨⟨Z868,Z3946,Z868,Z868⟩,Z1494,Z2158,Z2793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2801,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z878,Z3951,Z878,Z878⟩,Z1502,Z2177⟩,⟨⟨(R u71 Z313 71),(R u57 Z2917 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1035,Z4020,Z1035,Z1035⟩,Z1619,(R u110 Z2372 110)⟩,⟨⟨Z521,Z3302,Z521,Z521⟩,⟨Z1204,Z4088,Z1204,Z1204⟩,Z1784,(R u57 Z2506 57)⟩,⟨⟨Z686,Z3651,Z686,Z686⟩,⟨Z1381,(R Z4162 u60 60),Z1381,Z1381⟩,Z1958,Z2686⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u63 Z2821 63),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z913,Z3968,Z913,Z913⟩,Z1526,Z2232⟩,⟨⟨(R u1 Z383 1),(R u123 (R u121 Z3028 121) 123),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1089 70),Z4037,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1639,(R u63 Z2394 63)⟩,⟨⟨Z557,Z3319,Z557,Z557⟩,⟨Z1269,Z4106,Z1269,Z1269⟩,Z1828,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z729 71),Z3868,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1411,(R u71 Z2004 71),Z2704⟩⟩,⟨⟨⟨Z163,Z2859,Z163,Z163⟩,⟨Z953,Z3986,Z953,Z953⟩,(R u63 Z1544 63),Z2261⟩,⟨⟨Z450,(R Z3104 u122 122),Z450,Z450⟩,⟨(R u7 Z1127 7),Z4054,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1716,(R Z2434 u127 127)⟩,⟨⟨Z590,Z3384,Z590,Z590⟩,⟨Z1307,Z4124,Z1307,Z1307⟩,Z1852,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z772,Z3914,Z772,Z772⟩,Z1428,Z2049,Z2755⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2898,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z995,Z4002,Z995,Z995⟩,(R Z1582 u127 127),(R u110 Z2311 110)⟩,⟨⟨Z480,(R (R Z3183 u46 46) u190 190),Z480,Z480⟩,⟨Z1170,Z4071,Z1170,Z1170⟩,Z1748,(R u110 Z2473 110)⟩,⟨⟨(R Z630 u69 69),Z3505,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1348 u59 59) u155 155),Z4142,(R (R Z1348 u59 59) u155 155),(R (R Z1348 u59 59) u155 155)⟩,Z1905,Z2660⟩,⟨⟨(R u65 Z821 65),Z3930,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1482,Z2117,Z2781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2805,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z886,Z3955,Z886,Z886⟩,Z1511,(R (R Z2193 u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u57 Z2925 57),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1045,Z4024,Z1045,Z1045⟩,Z1624,(R u110 Z2378 110)⟩,⟨⟨Z526,Z3306,Z526,Z526⟩,⟨Z1213,Z4093,Z1213,Z1213⟩,Z1797,Z2560⟩,⟨⟨(R u7 Z697 7),Z3689,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1389,(R u7 Z1973 7),Z2690⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2833,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z926,Z3972,Z926,Z926⟩,Z1531,Z2241⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u123 (R u121 Z3041 121) 123),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1097 70),Z4041,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1650 1),(R u63 Z2399 63)⟩,⟨⟨Z565,Z3328,Z565,Z565⟩,⟨Z1274,(R Z4110 u60 60),Z1274,Z1274⟩,Z1837,Z2594⟩,⟨⟨Z739,Z3902,Z739,Z739⟩,Z1415,Z2019,(R Z2726 u181 181)⟩⟩,⟨⟨⟨Z189,(R (R Z2883 u64 64) u184 184),Z189,Z189⟩,⟨(R Z973 u148 148),Z3990,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u63 Z1549 63),Z2265⟩,⟨⟨Z457,(R u57 Z3112 57),Z457,Z457⟩,⟨(R u71 Z1142 71),Z4058,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1724,(R (R (R Z2459 u46 46) u64 64) u176 176)⟩,⟨⟨Z607,Z3390,Z607,Z607⟩,⟨(R (R Z1318 u89 89) u122 122),Z4128,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z1874 u5 5),(R u123 Z2638 123)⟩,⟨⟨Z781,Z3918,Z781,Z781⟩,(R Z1452 u157 157),Z2060,Z2761⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2902,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1001,Z4006,Z1001,Z1001⟩,(R Z1586 u127 127),(R u110 Z2358 110)⟩,⟨⟨Z490,(R u110 Z3200 110),Z490,Z490⟩,⟨Z1184,Z4075,Z1184,Z1184⟩,Z1754,(R u110 Z2477 110)⟩,⟨⟨(R u6 Z647 6),Z3546,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u123 Z1357 123),Z4147,(R u123 Z1357 123),(R u123 Z1357 123)⟩,(R u6 Z1921 6),Z2674⟩,⟨⟨Z845,(R Z3934 u60 60),Z845,Z845⟩,Z1486,(R (R Z2139 u46 46) u170 170),Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u63 Z2811 63),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,Z3960,Z895,Z895⟩,Z1516,(R u123 Z2216 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R u57 Z2929 57) u59 59) u185 185),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1055 u69 69),Z4028,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1629,Z2382⟩,⟨⟨Z533,Z3310,Z533,Z533⟩,⟨(R u57 Z1225 57),Z4097,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1802,(R Z2565 u178 178)⟩,⟨⟨(R Z709 u143 143),Z3757,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1403,(R u71 Z1991 71),Z2694⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2839,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z933,Z3976,Z933,Z933⟩,Z1535,Z2253⟩,⟨⟨Z431,(R u123 Z3085 123),Z431,Z431⟩,⟨(R u70 Z1103 70),(R Z4045 u60 60),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1687 u105 105) u113 113),Z2410⟩,⟨⟨Z570,Z3359,Z570,Z570⟩,⟨Z1283,Z4115,Z1283,Z1283⟩,Z1843,Z2604⟩,⟨⟨Z752,Z3906,Z752,Z752⟩,Z1419,Z2033,Z2742⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2888,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z978,Z3994,Z978,Z978⟩,Z1555,Z2269⟩,⟨⟨Z466,(R u57 Z3122 57),Z466,Z466⟩,⟨(R u71 Z1150 71),Z4063,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1731,(R u110 Z2463 110)⟩,⟨⟨Z613,Z3427,Z613,Z613⟩,⟨Z1322,Z4133,Z1322,Z1322⟩,Z1886,Z2647⟩,⟨⟨Z789,Z3922,Z789,Z789⟩,Z1457,(R u57 Z2070 57),Z2766⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2906,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1013,(R Z4010 u60 60),Z1013,Z1013⟩,(R (R Z1610 u64 64) u160 160),(R u110 Z2362 110)⟩,⟨⟨Z501,(R u63 Z3231 63),Z501,Z501⟩,⟨Z1190,Z4080,Z1190,Z1190⟩,Z1769,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z667 70),Z3585,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u123 Z1367 123),Z4151,(R u123 Z1367 123),(R u123 Z1367 123)⟩,(R u110 (R u70 Z1940 70) 110),Z2678⟩,⟨⟨Z858,Z3942,Z858,Z858⟩,Z1491,(R (R Z2143 u46 46) u170 170),Z2790⟩⟩⟩,⟨⟨⟨⟨Z35,(R u63 Z2815 63),Z35,Z35⟩,⟨Z902,Z3964,Z902,Z902⟩,Z1520,Z2225⟩,⟨⟨(R u1 Z370 1),(R u57 Z2954 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z4033,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1635,(R u63 Z2388 63)⟩,⟨⟨(R Z553 u140 140),(R Z3314 u127 127),(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R u57 Z1232 57),Z4102,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1823 u164 164),Z2580⟩,⟨⟨(R u71 Z721 71),Z3823,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1407,(R u71 Z1999 71),Z2698⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2854 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z949,Z3982,Z949,Z949⟩,Z1539,Z2257⟩,⟨⟨Z440,Z3095,Z440,Z440⟩,⟨(R u7 Z1118 7),Z4050,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1701,Z2419⟩,⟨⟨Z577,Z3376,Z577,Z577⟩,⟨(R Z1293 u154 154),Z4119,(R Z1293 u154 154),(R Z1293 u154 154)⟩,Z1848,Z2613⟩,⟨⟨Z761,Z3910,Z761,Z761⟩,Z1423,Z2042,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2892,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z988,Z3998,Z988,Z988⟩,Z1565,Z2275⟩,⟨⟨Z473,(R (R (R Z3179 u46 46) u64 64) u190 190),Z473,Z473⟩,⟨(R u71 Z1156 71),Z4067,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1742,Z2468⟩,⟨⟨Z622,Z3488,Z622,Z622⟩,⟨(R (R Z1344 u59 59) u155 155),(R Z4137 u60 60),(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,Z1895,Z2653⟩,⟨⟨(R u1 Z802 1),Z3926,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1478 u125 125),(R u57 Z2078 57),Z2771⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2910,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1027 u5 5),Z4016,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1614,(R u110 Z2367 110)⟩,⟨⟨Z507,(R (R (R u63 Z3235 63) u64 64) u191 191),Z507,Z507⟩,⟨Z1196,Z4084,Z1196,Z1196⟩,Z1777,(R u57 Z2499 57)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3632,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,⟨Z1376,Z4156,Z1376,Z1376⟩,(R u70 Z1947 70),Z2682⟩,⟨⟨Z872,Z3947,Z872,Z872⟩,Z1496,(R u110 Z2161 110),Z2794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2802,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z880,Z3952,Z880,Z880⟩,Z1508,Z2183⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z2918 57),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1037,Z4021,Z1037,Z1037⟩,Z1620,(R u110 Z2374 110)⟩,⟨⟨Z522,Z3303,Z522,Z522⟩,⟨Z1207,Z4090,Z1207,Z1207⟩,Z1794,Z2541⟩,⟨⟨(R u7 Z691 7),Z3663,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1383,Z4163,Z1383,Z1383⟩,(R u7 Z1965 7),Z2687⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u63 Z2823 63),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z916,Z3969,Z916,Z916⟩,Z1528,Z2234⟩,⟨⟨(R u65 Z396 65),(R u123 (R u121 Z3029 121) 123),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1091 70),Z4038,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1640,Z2395⟩,⟨⟨Z560,Z3320,Z560,Z560⟩,⟨Z1270,Z4107,Z1270,Z1270⟩,Z1833,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z730 71),Z3897,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1412,Z2005,Z2707⟩⟩,⟨⟨⟨Z164,Z2871,Z164,Z164⟩,⟨Z958,Z3987,Z958,Z958⟩,Z1545,Z2262⟩,⟨⟨Z451,(R u63 (R u57 Z3106 57) 63),Z451,Z451⟩,⟨(R u7 Z1129 7),Z4055,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1720,Z2435⟩,⟨⟨Z596,Z3385,Z596,Z596⟩,⟨Z1309,Z4125,Z1309,Z1309⟩,Z1860,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z775,Z3915,Z775,Z775⟩,Z1429,Z2051,Z2758⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2899,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z998,Z4003,Z998,Z998⟩,(R Z1583 u127 127),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z481,(R (R (R Z3184 u46 46) u64 64) u190 190),Z481,Z481⟩,⟨Z1174,Z4072,Z1174,Z1174⟩,Z1749,(R u110 Z2474 110)⟩,⟨⟨Z633,Z3519,Z633,Z633⟩,⟨Z1354,Z4143,Z1354,Z1354⟩,(R u6 Z1912 6),Z2663⟩,⟨⟨(R u65 Z824 65),Z3931,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1483,Z2126,Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2806,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,Z3956,Z889,Z889⟩,Z1512,(R (R Z2194 u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z2926 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1048,Z4025,Z1048,Z1048⟩,Z1626,(R u110 Z2379 110)⟩,⟨⟨Z527,Z3307,Z527,Z527⟩,⟨Z1214,Z4094,Z1214,Z1214⟩,Z1798,(R Z2562 u178 178)⟩,⟨⟨(R u7 Z703 7),Z3690,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1392,(R u7 Z1976 7),Z2691⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2835,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z928,(R Z3973 u60 60),Z928,Z928⟩,Z1532,Z2250⟩,⟨⟨Z421,(R (R u123 Z3050 123) u127 127),Z421,Z421⟩,⟨(R u70 Z1099 70),Z4042,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1670 65),(R u63 Z2401 63)⟩,⟨⟨Z566,Z3351,Z566,Z566⟩,⟨Z1275,Z4111,Z1275,Z1275⟩,Z1838,Z2595⟩,⟨⟨Z745,Z3903,Z745,Z745⟩,Z1416,Z2022,Z2729⟩⟩,⟨⟨⟨Z190,(R (R Z2884 u64 64) u184 184),Z190,Z190⟩,⟨(R Z975 u148 148),Z3991,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u63 Z1550 63),Z2266⟩,⟨⟨Z459,(R u63 (R u57 Z3116 57) 63),Z459,Z459⟩,⟨(R u71 Z1144 71),Z4059,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1725,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z609,Z3415,Z609,Z609⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4129 u60 60),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1879,Z2639⟩,⟨⟨Z784,Z3919,Z784,Z784⟩,(R Z1453 u157 157),Z2061,Z2762⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2903,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1002,Z4007,Z1002,Z1002⟩,Z1587,(R u110 Z2359 110)⟩,⟨⟨Z493,(R u110 Z3204 110),Z493,Z493⟩,⟨Z1186,Z4077,Z1186,Z1186⟩,Z1760,Z2479⟩,⟨⟨(R u6 Z650 6),Z3550,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u123 Z1358 123),Z4148,(R u123 Z1358 123),(R u123 Z1358 123)⟩,(R u6 Z1924 6),Z2675⟩,⟨⟨Z847,Z3935,Z847,Z847⟩,Z1487,(R (R Z2140 u46 46) u170 170),Z2786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2812,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z896,Z3961,Z896,Z896⟩,Z1517,(R Z2218 u105 105)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z2951 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1056 u69 69),(R Z4029 u60 60),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1630,Z2383⟩,⟨⟨Z538,(R Z3311 u127 127),Z538,Z538⟩,⟨(R u57 Z1226 57),Z4098,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1804,(R Z2566 u178 178)⟩,⟨⟨(R u71 Z714 71),Z3797,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1404,(R u71 Z1993 71),Z2695⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2844,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z945,Z3979,Z945,Z945⟩,Z1536,Z2254⟩,⟨⟨Z433,(R u123 Z3086 123),Z433,Z433⟩,⟨Z1105,Z4046,Z1105,Z1105⟩,Z1693,Z2412⟩,⟨⟨Z574,Z3372,Z574,Z574⟩,⟨(R Z1290 u154 154),Z4116,(R Z1290 u154 154),(R Z1290 u154 154)⟩,Z1844,Z2606⟩,⟨⟨Z755,Z3907,Z755,Z755⟩,Z1420,Z2034,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2889,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z979,Z3995,Z979,Z979⟩,Z1561,Z2271⟩,⟨⟨Z468,(R u57 Z3123 57),Z468,Z468⟩,⟨(R u71 Z1152 71),Z4064,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1733,(R u110 Z2464 110)⟩,⟨⟨Z616,Z3446,Z616,Z616⟩,⟨Z1327,Z4134,Z1327,Z1327⟩,Z1889,Z2648⟩,⟨⟨Z790,Z3923,Z790,Z790⟩,Z1468,(R u57 Z2072 57),Z2767⟩⟩,⟨⟨⟨(R u71 Z302 71),Z2907,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1017,Z4011,Z1017,Z1017⟩,(R (R Z1611 u64 64) u160 160),(R u110 Z2363 110)⟩,⟨⟨Z503,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z503,Z503⟩,⟨Z1191,Z4081,Z1191,Z1191⟩,Z1773,(R u57 Z2493 57)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3602,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,⟨(R u123 Z1368 123),Z4153,(R u123 Z1368 123),(R u123 Z1368 123)⟩,(R u70 Z1941 70),Z2679⟩,⟨⟨Z860,Z3943,Z860,Z860⟩,Z1492,(R u110 Z2154 110),Z2791⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u63 Z2817 63),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z903,Z3965,Z903,Z903⟩,Z1522,Z2227⟩,⟨⟨(R u1 Z376 1),(R u57 Z2955 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1073 6),Z4034,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1636,Z2389⟩,⟨⟨Z554,(R Z3315 u127 127),Z554,Z554⟩,⟨(R u57 Z1234 57),Z4103,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1824 u164 164),Z2583⟩,⟨⟨(R u71 Z723 71),Z3824,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1408,(R u71 Z2000 71),Z2699⟩⟩,⟨⟨⟨Z141,(R Z2856 u127 127),Z141,Z141⟩,⟨Z950,Z3983,Z950,Z950⟩,Z1540,Z2258⟩,⟨⟨Z442,Z3096,Z442,Z442⟩,⟨(R u7 Z1120 7),Z4051,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1704,Z2421⟩,⟨⟨Z578,Z3378,Z578,Z578⟩,⟨(R Z1294 u154 154),(R Z4120 u60 60),(R Z1294 u154 154),(R Z1294 u154 154)⟩,Z1849,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z768,Z3911,Z768,Z768⟩,Z1424,Z2043,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2893,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z989,Z3999,Z989,Z989⟩,Z1566,Z2276⟩,⟨⟨Z474,(R (R Z3180 u64 64) u190 190),Z474,Z474⟩,⟨Z1158,Z4068,Z1158,Z1158⟩,Z1744,Z2470⟩,⟨⟨Z625,Z3491,Z625,Z625⟩,⟨(R (R Z1345 u59 59) u155 155),Z4138,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,(R Z1900 u69 69),Z2654⟩,⟨⟨(R u1 Z804 1),Z3927,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1479 u89 89) u125 125),(R u57 Z2080 57),Z2778⟩⟩,⟨⟨⟨(R u71 Z310 71),Z2911,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1028 u5 5),Z4017,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1615,(R u110 Z2368 110)⟩,⟨⟨Z510,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z510,Z510⟩,⟨Z1198,Z4085,Z1198,Z1198⟩,Z1778,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z676 70),Z3633,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1377,Z4158,Z1377,Z1377⟩,(R u110 (R u70 Z1949 70) 110),Z2683⟩,⟨⟨Z873,Z3948,Z873,Z873⟩,Z1497,(R (R Z2167 u105 105) u122 122),Z2796⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2803,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z3953,Z882,Z882⟩,Z1509,Z2185⟩,⟨⟨Z315,(R u57 Z2923 57),Z315,Z315⟩,⟨Z1039,Z4022,Z1039,Z1039⟩,Z1622,(R u110 Z2376 110)⟩,⟨⟨Z524,Z3304,Z524,Z524⟩,⟨Z1210,Z4091,Z1210,Z1210⟩,Z1795,Z2553⟩,⟨⟨(R u7 Z694 7),Z3668,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1386,(R Z4165 u60 60),Z1386,Z1386⟩,(R u7 Z1967 7),Z2688⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u63 Z2824 63),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z921,Z3970,Z921,Z921⟩,Z1529,Z2236⟩,⟨⟨(R u65 Z399 65),(R u123 (R u121 Z3039 121) 123),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1093 70),Z4039,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1644 1),(R u63 Z2396 63)⟩,⟨⟨Z561,Z3321,Z561,Z561⟩,⟨Z1271,Z4108,Z1271,Z1271⟩,Z1835,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u71 Z732 71),Z3900,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1413,Z2011,(R Z2721 u181 181)⟩⟩,⟨⟨⟨Z187,(R (R Z2880 u64 64) u184 184),Z187,Z187⟩,⟨Z960,Z3988,Z960,Z960⟩,Z1546,Z2263⟩,⟨⟨Z453,(R u57 Z3110 57),Z453,Z453⟩,⟨(R u7 Z1130 7),Z4056,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1721,(R (R (R Z2456 u46 46) u64 64) u176 176)⟩,⟨⟨Z599,Z3386,Z599,Z599⟩,⟨Z1312,Z4126,Z1312,Z1312⟩,Z1866,(R u123 Z2625 123)⟩,⟨⟨Z777,Z3916,Z777,Z777⟩,(R Z1450 u157 157),Z2054,Z2759⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2900,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z999,Z4004,Z999,Z999⟩,(R Z1584 u127 127),(R u110 Z2356 110)⟩,⟨⟨Z484,(R u110 Z3198 110),Z484,Z484⟩,⟨Z1176,Z4073,Z1176,Z1176⟩,Z1751,(R u110 Z2475 110)⟩,⟨⟨(R u6 Z641 6),Z3524,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u123 Z1355 123),(R Z4144 u60 60),(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u6 Z1915 6),Z2666⟩,⟨⟨(R u65 Z830 65),Z3932,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1484,Z2132,Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2807,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,Z3958,Z892,Z892⟩,Z1513,(R (R Z2195 u59 59) u171 171)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z2927 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),Z4026,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1627,(R u110 Z2380 110)⟩,⟨⟨Z528,Z3308,Z528,Z528⟩,⟨(R u57 Z1220 57),Z4095,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1799,(R Z2563 u178 178)⟩,⟨⟨(R u7 Z704 7),Z3696,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1400 u60 60),(R u7 Z1978 7),Z2692⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2836,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z929,(R Z3974 u60 60),Z929,Z929⟩,Z1533,Z2251⟩,⟨⟨Z424,(R u123 Z3083 123),Z424,Z424⟩,⟨(R u70 Z1100 70),Z4043,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1673 65),Z2404⟩,⟨⟨Z567,Z3352,Z567,Z567⟩,⟨Z1277,Z4113,Z1277,Z1277⟩,Z1839,Z2600⟩,⟨⟨Z746,Z3904,Z746,Z746⟩,Z1417,Z2025,Z2730⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2886,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z976 u148 148),Z3992,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u63 Z1552 63),Z2267⟩,⟨⟨Z460,(R u63 (R u57 Z3117 57) 63),Z460,Z460⟩,⟨(R u71 Z1146 71),(R Z4060 u60 60),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1727,(R (R (R Z2461 u46 46) u64 64) u176 176)⟩,⟨⟨Z610,Z3424,Z610,Z610⟩,⟨(R (R Z1320 u89 89) u122 122),Z4130,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1881,(R u123 Z2640 123)⟩,⟨⟨Z786,Z3920,Z786,Z786⟩,(R Z1454 u157 157),Z2063,Z2764⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2904,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1003,Z4008,Z1003,Z1003⟩,Z1590,(R u110 Z2360 110)⟩,⟨⟨Z495,(R (R Z3206 u122 122) u125 125),Z495,Z495⟩,⟨Z1187,Z4078,Z1187,Z1187⟩,Z1763,Z2481⟩,⟨⟨(R u70 Z661 70),Z3553,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1365,Z4149,Z1365,Z1365⟩,(R u70 Z1935 70),Z2676⟩,⟨⟨Z854,Z3936,Z854,Z854⟩,Z1488,(R Z2141 u170 170),Z2787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2813,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z3962,Z898,Z898⟩,Z1518,Z2223⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z2952 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1057,Z4030,Z1057,Z1057⟩,Z1633,(R u63 Z2385 63)⟩,⟨⟨(R Z550 u140 140),(R Z3312 u127 127),(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R u57 Z1229 57),(R Z4099 u60 60),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1820 u164 164),(R Z2567 u178 178)⟩,⟨⟨(R u71 Z717 71),Z3811,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1405,(R u71 Z1994 71),Z2696⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2845,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z947,Z3980,Z947,Z947⟩,Z1537,Z2255⟩,⟨⟨Z434,(R u123 Z3087 123),Z434,Z434⟩,⟨Z1110,Z4048,Z1110,Z1110⟩,Z1695,Z2413⟩,⟨⟨Z575,Z3373,Z575,Z575⟩,⟨(R Z1291 u154 154),Z4117,(R Z1291 u154 154),(R Z1291 u154 154)⟩,Z1846,Z2607⟩,⟨⟨Z758,Z3908,Z758,Z758⟩,Z1421,Z2038,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2890,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z981,Z3996,Z981,Z981⟩,Z1562,Z2272⟩,⟨⟨Z469,(R u57 Z3124 57),Z469,Z469⟩,⟨(R u71 Z1153 71),Z4065,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1736,(R u110 Z2465 110)⟩,⟨⟨Z618,Z3469,Z618,Z618⟩,⟨Z1328,Z4135,Z1328,Z1328⟩,Z1890,Z2650⟩,⟨⟨Z791,Z3924,Z791,Z791⟩,(R (R Z1476 u89 89) u125 125),(R u57 Z2074 57),Z2768⟩⟩,⟨⟨⟨(R u71 Z303 71),Z2908,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1019,Z4012,Z1019,Z1019⟩,(R (R Z1612 u64 64) u160 160),(R u110 Z2365 110)⟩,⟨⟨Z504,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z504,Z504⟩,⟨Z1193,Z4082,Z1193,Z1193⟩,Z1774,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z670 70),Z3610,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1369 u89 89),Z4154,(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R u70 Z1944 70),Z2680⟩,⟨⟨Z863,Z3944,Z863,Z863⟩,Z1493,(R u110 Z2156 110),Z2792⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2819,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z905,Z3966,Z905,Z905⟩,Z1523,Z2228⟩,⟨⟨(R u1 Z377 1),(R u57 Z2956 57),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1077 6),Z4035,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1637,(R u63 Z2390 63)⟩,⟨⟨Z555,Z3317,Z555,Z555⟩,⟨(R u57 Z1235 57),Z4104,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1825 u164 164),Z2586⟩,⟨⟨(R u71 Z726 71),Z3854,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1409,(R u71 Z2002 71),Z2700⟩⟩,⟨⟨⟨Z161,(R Z2857 u127 127),Z161,Z161⟩,⟨Z951,Z3984,Z951,Z951⟩,(R u63 Z1541 63),Z2259⟩,⟨⟨Z443,Z3097,Z443,Z443⟩,⟨(R u7 Z1122 7),Z4052,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1707,(R Z2432 u127 127)⟩,⟨⟨Z579,Z3380,Z579,Z579⟩,⟨(R Z1295 u154 154),Z4121,(R Z1295 u154 154),(R Z1295 u154 154)⟩,Z1850,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z769,Z3912,Z769,Z769⟩,Z1425,Z2045,Z2753⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2896,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z990,Z4000,Z990,Z990⟩,Z1571,(R u110 Z2304 110)⟩,⟨⟨Z477,(R (R (R Z3181 u46 46) u64 64) u190 190),Z477,Z477⟩,⟨Z1163,Z4069,Z1163,Z1163⟩,Z1745,Z2471⟩,⟨⟨(R Z627 u69 69),Z3498,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1346 u59 59) u155 155),Z4140,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,(R Z1901 u69 69),Z2657⟩,⟨⟨(R u1 Z806 1),Z3928,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1480 u89 89) u125 125),(R u57 Z2081 57),Z2779⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u57 Z2915 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z4018,Z1032,Z1032⟩,Z1617,(R u110 Z2369 110)⟩,⟨⟨Z512,(R (R u63 (R Z3237 u59 59) 63) u191 191),Z512,Z512⟩,⟨Z1200,Z4086,Z1200,Z1200⟩,Z1780,(R u57 Z2503 57)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3635,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,⟨Z1378,(R Z4159 u60 60),Z1378,Z1378⟩,(R u70 Z1950 70),Z2684⟩,⟨⟨Z875,Z3949,Z875,Z875⟩,Z1499,Z2170,Z2797⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2473151 ok2473151)
