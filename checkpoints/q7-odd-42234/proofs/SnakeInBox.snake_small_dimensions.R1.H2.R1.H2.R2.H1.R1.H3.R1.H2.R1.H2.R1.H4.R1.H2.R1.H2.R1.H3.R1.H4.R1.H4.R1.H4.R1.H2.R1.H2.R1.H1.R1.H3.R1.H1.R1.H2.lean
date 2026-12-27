import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2437828 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132506789404873) (lf 155653) (lf 155653)) (node (lf 106113677910173) (lf 3309933) (lf 106113677910173) (lf 106113677910173)) (lf 35738221977645) (lf 132505178595529)) (node (node (lf 647185) (lf 62129856929839) (lf 647185) (lf 647185)) (node (lf 1035923583015338118) (lf 12483354682) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 106115691421881) (lf 6510288983)) (node (node (lf 7822122132367603810436) (lf 2089195) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11879702699) (lf 125354526933016) (lf 11879702699) (lf 11879702699)) (lf 8412670172895966150788) (lf 139103053717661)) (node (node (lf 3959644179) (lf 3244303) (lf 3959644179) (lf 3959644179)) (node (lf 105015777091735) (lf 138551351017536) (lf 105015777091735) (lf 105015777091735)) (lf 129206509461699) (lf 7181459523))) (node (node (node (lf 1597603) (lf 495455339820105770) (lf 1597603) (lf 1597603)) (node (lf 6644080675) (lf 1187845) (lf 6644080675) (lf 6644080675)) (lf 139100906021045) (lf 5839151171)) (node (node (lf 927837191354318982) (lf 140203907735759) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831861283) (lf 15704580202) (lf 58827831861283) (lf 58827831861283)) (lf 106115288670369) (lf 119311441764553)) (node (node (lf 100615582834835) (lf 16980353213) (lf 100615582834835) (lf 100615582834835)) (node (lf 62125695672361) (lf 15704342568) (lf 62125695672361) (lf 62125695672361)) (lf 118211393167559) (lf 123710025162911)) (node (node (lf 4093878293) (lf 3277083) (lf 4093878293) (lf 4093878293)) (node (lf 3825655849) (lf 131955623329876) (lf 3825655849) (lf 3825655849)) (lf 14027432139) (lf 130307497435301))) (node (node (node (lf 1122439) (lf 68726792478765) (lf 1122439) (lf 1122439)) (node (lf 55528357437477) (lf 13422862408) (lf 55528357437477) (lf 55528357437477)) (lf 35738356211743) (lf 121510599237781)) (node (node (lf 3422740499) (lf 508967238281003088) (lf 3422740499) (lf 3422740499)) (node (lf 3020251173) (lf 12483436602) (lf 3020251173) (lf 3020251173)) (lf 5570650179) (lf 6241804363)) (node (node (lf 13745439023113) (lf 141304224686305) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691405347) (lf 17047126068) (lf 3691405347) (lf 3691405347)) (lf 44535120453641) (lf 436900847076114464)) (node (node (lf 2214846487) (lf 3309867) (lf 2214846487) (lf 2214846487)) (node (lf 105565532897460) (lf 126459138850916) (lf 105565532897460) (lf 105565532897460)) (lf 5302214727) (lf 131407277777063))) (node (node (node (lf 368669) (lf 130307900350669) (lf 368669) (lf 368669)) (node (lf 56627600613411) (lf 16912523388) (lf 56627600613411) (lf 56627600613411)) (lf 105015911309487) (lf 423386199232135190)) (node (node (lf 46732801155093) (lf 132507057660081) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992677) (lf 15704662122) (lf 12684992677) (lf 12684992677)) (lf 55531042086981) (lf 6241820701)) (node (node (lf 119309428007063) (lf 3285391) (lf 119309428007063) (lf 119309428007063)) (node (lf 101716973625493) (lf 117660227125306) (lf 101716973625493) (lf 101716973625493)) (lf 128107668906181) (lf 141302345474209)) (node (node (lf 14966579351) (lf 3342661) (lf 14966579351) (lf 14966579351)) (lf 270248416591036442) (lf 16040845519) (lf 62129454243881)))) (node (node (node (node (lf 286739) (lf 131957033582792) (lf 286739) (lf 286739)) (node (lf 123708011454623) (lf 3244399) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311901) (lf 132506252353741)) (node (node (lf 647199) (lf 61030076833839) (lf 647199) (lf 647199)) (node (lf 22542605918217) (lf 13422878792) (lf 22542605918217) (lf 22542605918217)) (lf 106115691389105) (lf 5973401625)) (node (node (lf 30238247673875) (lf 2072701) (lf 30238247673875) (lf 30238247673875)) (node (lf 11745452199) (lf 138548666662936) (lf 11745452199) (lf 11745452199)) (lf 47834058006599) (lf 1135030266232406172)) (node (node (lf 102814874558611) (lf 3178773) (lf 102814874558611) (lf 102814874558611)) (node (lf 104465954168982) (lf 123158724870216) (lf 104465954168982) (lf 104465954168982)) (lf 128656552321218) (lf 59930162520133))) (node (node (node (lf 172037) (lf 16040960235) (lf 172037) (lf 172037)) (node (lf 6644129827) (lf 10201636888) (lf 6644129827) (lf 6644129827)) (lf 139101174472877) (lf 1744981)) (node (node (lf 401425) (lf 131407411994799) (lf 401425) (lf 401425)) (node (lf 96218878664867) (lf 16912539772) (lf 96218878664867) (lf 96218878664867)) (lf 9445602264933595545760) (lf 119311441666201)) (node (node (lf 118209782161559) (lf 17249067231) (lf 118209782161559) (lf 118209782161559)) (node (lf 91882494582086001678942224) (lf 100067638165556) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 127007486173379) (lf 140202699579551)) (node (node (lf 10537361557) (lf 3277089) (lf 10537361557) (lf 10537361557)) (node (lf 4362543157) (lf 125358687682646) (lf 4362543157) (lf 4362543157)) (lf 14027432133) (lf 127558718357668))) (node (node (node (lf 1122313) (lf 68727060930637) (lf 1122313) (lf 1122313)) (node (lf 88255274378863047984037892) (lf 14362386518) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 11732417495893935505438) (lf 990910679573102740)) (node (node (lf 10134659219) (lf 508966138500743216) (lf 10134659219) (lf 10134659219)) (node (lf 7315267629) (lf 13422960712) (lf 7315267629) (lf 7315267629)) (lf 13624713411) (lf 51683221192778)) (node (node (lf 48930482233365) (lf 1157564759124345056) (lf 48930482233365) (lf 48930482233365)) (node (lf 92484965266054652776169490) (lf 116560447045686) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 3246987285079943315464) (lf 123710025212113)) (node (node (lf 6375596059) (lf 3309873) (lf 6375596059) (lf 6375596059)) (node (lf 1531963) (lf 17047519332) (lf 1531963) (lf 1531963)) (lf 7449731143) (lf 130857454854310))) (node (node (node (lf 1286289) (lf 132507057823917) (lf 1286289) (lf 1286289)) (node (lf 30239724199971) (lf 1187847) (lf 30239724199971) (lf 30239724199971)) (lf 140200551833759) (lf 122609976533143)) (node (node (lf 83418980840616371454885892) (lf 9445818464107210014896) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1433647) (lf 16912621692) (lf 1433647) (lf 1433647)) (lf 112713432342723) (lf 68725987057749)) (node (node (lf 119309428072601) (lf 3178761) (lf 119309428072601) (lf 119309428072601)) (node (lf 101167217803412) (lf 128655343566906) (lf 101167217803412) (lf 101167217803412)) (lf 8560226109437932765320) (lf 8302034753247350751392)) (node (node (lf 35736342749213) (lf 3342663) (lf 35736342749213) (lf 35736342749213)) (lf 12819325083) (lf 53331750412361) (lf 7584161893)))) (node (node (node (node (lf 1204357) (lf 61030211084363) (lf 1204357) (lf 1204357)) (node (lf 123708011454617) (lf 3252619) (lf 123708011454617) (lf 123708011454617)) (lf 95509714830349899919622172) (lf 8855446076609906966672)) (node (node (lf 1433745) (lf 13503516619794991923246) (lf 1433745) (lf 1433745)) (node (lf 2066251531580122365960) (lf 14362402902) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 141300197744817) (lf 5973385289)) (node (node (lf 47832447000599) (lf 8389361724) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040452263) (lf 12482723880) (lf 16040452263) (lf 16040452263)) (lf 56630687883331) (lf 6510338127)) (node (node (lf 102265051635858) (lf 3326229) (lf 102265051635858) (lf 102265051635858)) (node (lf 1515577) (lf 131954818023496) (lf 1515577) (lf 1515577)) (lf 6241755211) (lf 486445941139456068))) (node (node (node (lf 1220741) (lf 62129722712165) (lf 1220741) (lf 1220741)) (node (lf 11476983971) (lf 12080685108) (lf 11476983971) (lf 11476983971)) (lf 7084401006900703232156) (lf 48933972254741)) (node (node (lf 1450129) (lf 140203773452463) (lf 1450129) (lf 1450129)) (node (lf 102816082649251) (lf 10201735192) (lf 102816082649251) (lf 102816082649251)) (lf 1597507) (lf 123709622395033)) (node (node (lf 118209782210711) (lf 17114587327) (lf 118209782210711) (lf 118209782210711)) (node (lf 132504104607917) (lf 116560312827956) (lf 132504104607917) (lf 132504104607917)) (lf 8486430125394151096454) (lf 1144037465621381278)) (node (node (lf 12684894365) (lf 3227941) (lf 12684894365) (lf 12684894365)) (node (lf 35737953443865) (lf 138552827412566) (lf 35737953443865) (lf 35737953443865)) (lf 15906480325) (lf 56631493189671))) (node (node (node (lf 79791760605864921497911300) (lf 110016382146554406048989228) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125905692565667) (lf 15301910628) (lf 125905692565667) (lf 125905692565667)) (lf 106115691405487) (lf 990910679573102740)) (node (node (lf 1220629) (lf 141303419363561) (lf 1220629) (lf 1220629)) (node (lf 3984766962290204688420) (lf 14362484822) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 46734143692867) (lf 51682550038554)) (node (node (lf 3246879176145877778440) (lf 1157563658807279808) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 29140480991253) (lf 126456051843126) (lf 29140480991253) (lf 29140480991253)) (lf 3837319128084159954952) (lf 123710025179297)) (node (node (lf 3468267126628559306774) (lf 3309885) (lf 3468267126628559306774) (lf 3468267126628559306774)) (node (lf 33539064487979) (lf 17047535718) (lf 33539064487979) (lf 33539064487979)) (lf 14027448519) (lf 130857387475110))) (node (node (node (lf 1417349) (lf 139104127590573) (lf 1417349) (lf 1417349)) (node (lf 88858040197222780681601030) (lf 10201653272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1581121) (lf 999917878962077846)) (node (node (lf 99516339626131) (lf 9445818463007429755056) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449485359) (lf 98966247473176) (lf 7449485359) (lf 7449485359)) (lf 125907840311491) (lf 68725718556749)) (node (node (lf 7969822186296669536392) (lf 3178765) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 34638307680295) (lf 109964048269376) (lf 34638307680295) (lf 34638307680295)) (lf 1663051) (lf 9445746396616225063072)) (node (node (lf 53330676293663) (lf 3178833) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026797) (lf 62127843418185) (lf 7047258153)))) (node (node (node (node (lf 1335431) (lf 61030076801099) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 1105925) (lf 1335331) (lf 1335331)) (lf 106115557187741) (lf 5704933443)) (node (node (lf 1695879) (lf 132507192090799) (lf 1695879) (lf 1695879)) (node (lf 3837174995301750325256) (lf 15301927012) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 141300197728441) (lf 53332287234073)) (node (node (lf 47832447049751) (lf 17249050861) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737416622121) (lf 14362001448) (lf 35737416622121) (lf 35737416622121)) (lf 98531217821735768159698950) (lf 6376054863)) (node (node (lf 6241361947) (lf 3277079) (lf 6241361947) (lf 6241361947)) (node (lf 35737953558569) (lf 123159530176596) (lf 35737953558569) (lf 35737953558569)) (lf 7315529805) (lf 486445941139210276))) (node (node (node (lf 73735) (lf 68726792478821) (lf 73735) (lf 73735)) (node (lf 55528088969251) (lf 12483338298) (lf 55528088969251) (lf 55528088969251)) (lf 35738356244535) (lf 396363501956268052)) (node (node (lf 1812111379) (lf 62129856946257) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064430763) (lf 12080783412) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6644342851) (lf 1008925627905540248)) (node (node (lf 7896026205551489900678) (lf 141304359002305) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3959857203) (lf 126455917625396) (lf 3959857203) (lf 3959857203)) (lf 1646665) (lf 53332690051105)) (node (node (lf 14832607389) (lf 3211559) (lf 14832607389) (lf 14832607389)) (node (lf 106115288719541) (lf 128657893703776) (lf 106115288719541) (lf 106115288719541)) (lf 5436465227) (lf 468430992672604198))) (node (node (node (lf 368657) (lf 139104396091627) (lf 368657) (lf 368657)) (node (lf 1026915284114751620) (lf 15704563818) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 106115691372703) (lf 423386749323591750)) (node (node (lf 46731190509587) (lf 141303419347177) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906218155) (lf 15302008932) (lf 15906218155) (lf 15906218155)) (lf 55531042021443) (lf 8389402717)) (node (node (lf 101715094462613) (lf 3219847) (lf 101715094462613) (lf 101715094462613)) (node (lf 252230719546621972) (lf 17047142454) (lf 252230719546621972) (lf 252230719546621972)) (lf 110514274869385) (lf 141302345474265)) (node (node (lf 10671579287) (lf 3350935) (lf 10671579287) (lf 10671579287)) (node (lf 34638576115739) (lf 138554572243056) (lf 34638576115739) (lf 34638576115739)) (lf 14966972619) (lf 57731273498697))) (node (node (node (lf 1679533) (lf 9298226494919463764140) (lf 1679533) (lf 1679533)) (node (lf 127005338427555) (lf 12080701492) (lf 127005338427555) (lf 127005338427555)) (lf 292768064666533936) (lf 48934106603593)) (node (node (lf 117108525703317) (lf 6577340466) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243495) (lf 109961363914776) (lf 4228243495) (lf 4228243495)) (lf 125908377215173) (lf 123709890928797)) (node (node (lf 32437539397651) (lf 3293453) (lf 32437539397651) (lf 32437539397651)) (node (lf 279253966913945622) (lf 125357211287616) (lf 279253966913945622) (lf 279253966913945622)) (lf 7181262915) (lf 6778806307)) (node (node (lf 53330676293657) (lf 3342673) (lf 53330676293657) (lf 53330676293657)) (lf 33539064504349) (lf 101553901283135817486237712) (lf 62129453998121))))) (node (node (node (node (node (lf 286725) (lf 132506789388489) (lf 286725) (lf 286725)) (node (lf 123705863954589) (lf 3342701) (lf 123705863954589) (lf 123705863954589)) (lf 35738221977629) (lf 132506252353743)) (node (node (lf 253959) (lf 62129856897103) (lf 253959) (lf 253959)) (node (lf 1035927981061849222) (lf 12885426183) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 106115691421873) (lf 53332287348761)) (node (node (lf 7822230220957683957892) (lf 2089147) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702695) (lf 126454038577176) (lf 11879702695) (lf 11879702695)) (lf 1630279) (lf 1135030266232471756)) (node (node (lf 10404224882845128286226) (lf 3260687) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 101717107859607) (lf 17047224384) (lf 101717107859607) (lf 101717107859607)) (lf 113263389532354) (lf 7181459491))) (node (node (node (lf 873787397950718084) (lf 495455339819909162) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2886000675) (lf 1089553) (lf 2886000675) (lf 2886000675)) (lf 106115557138605) (lf 5839151123)) (node (node (lf 1187857) (lf 140203907735727) (lf 1187857) (lf 1187857)) (node (lf 10994520702001000833058) (lf 16107044871) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197695665) (lf 119311441764505)) (node (node (lf 118207768879251) (lf 141304224653533) (lf 118207768879251) (lf 118207768879251)) (node (lf 62126769446957) (lf 16107044904) (lf 62126769446957) (lf 62126769446957)) (lf 127007486189767) (lf 140202833862863)) (node (node (lf 6241361941) (lf 3178785) (lf 6241361941) (lf 6241361941)) (node (lf 3825655833) (lf 138552693194836) (lf 3825655833) (lf 3825655833)) (lf 13758980293) (lf 129757943210180))) (node (node (node (lf 1237127) (lf 68727060930661) (lf 1237127) (lf 1237127)) (node (lf 55528894308389) (lf 14227767301) (lf 55528894308389) (lf 55528894308389)) (lf 34638576148527) (lf 119311307415701)) (node (node (lf 5570224147) (lf 508967238281003056) (lf 5570224147) (lf 5570224147)) (node (lf 7315234859) (lf 12885426193) (lf 7315234859) (lf 7315234859)) (lf 6644392003) (lf 6241804315)) (node (node (lf 18143619768329) (lf 141304224686273) (lf 18143619768329) (lf 18143619768329)) (node (lf 3691405331) (lf 102266795671606) (lf 3691405331) (lf 3691405331)) (lf 44535120437257) (lf 436900846807679008)) (node (node (lf 4228128799) (lf 3178801) (lf 4228128799) (lf 4228128799)) (node (lf 101717040857240) (lf 128658162139236) (lf 101717040857240) (lf 101717040857240)) (lf 6375989323) (lf 128108608413863))) (node (node (node (lf 630813) (lf 130307900350637) (lf 630813) (lf 630813)) (node (lf 30239724216359) (lf 2080773) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309471) (lf 122610110881991)) (node (node (lf 46732801187861) (lf 141303419314385) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906218149) (lf 16107044881) (lf 15906218149) (lf 15906218149)) (lf 97926090784102505085681668) (lf 8389369933)) (node (node (lf 88520954912905) (lf 3293443) (lf 88520954912905) (lf 88520954912905)) (node (lf 103915996881045) (lf 123157785346106) (lf 103915996881045) (lf 103915996881045)) (lf 128106595131529) (lf 141302345441489)) (node (node (lf 14966841503) (lf 3162439) (lf 14966841503) (lf 14966841503)) (lf 279255615845777434) (lf 8781650092566125297862) (lf 7047274569)))) (node (node (node (node (lf 548883) (lf 131957033566408) (lf 548883) (lf 548883)) (node (lf 106113677893785) (lf 3285391) (lf 106113677893785) (lf 106113677893785)) (lf 68723570810925) (lf 132506252353737)) (node (node (lf 647215) (lf 110620845065368920025317422) (lf 647215) (lf 647215)) (node (lf 26940786663433) (lf 14227767303) (lf 26940786663433) (lf 26940786663433)) (lf 106115691389089) (lf 53332287332425)) (node (node (lf 47830433718291) (lf 68726792364093) (lf 47830433718291) (lf 47830433718291)) (node (lf 12819226795) (lf 17046896664) (lf 12819226795) (lf 12819226795)) (lf 56630151028807) (lf 1135028616360984732)) (node (node (lf 102815008776339) (lf 3195157) (lf 102815008776339) (lf 102815008776339)) (node (lf 101167352037526) (lf 125357748158536) (lf 101167352037526) (lf 101167352037526)) (lf 128656686538946) (lf 59930162520101))) (node (node (node (lf 303109) (lf 15906726059) (lf 303109) (lf 303109)) (node (lf 3615787041520735256611) (lf 327685) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 139101174472861) (lf 48933972369429)) (node (node (lf 663569) (lf 140203773485263) (lf 663569) (lf 663569)) (node (lf 102816082665643) (lf 2080775) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933595480224) (lf 123709622493385)) (node (node (lf 100615985488019) (lf 17249067199) (lf 100615985488019) (lf 100615985488019)) (node (lf 91882494649641645491191824) (lf 102266661453876) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 127008023044291) (lf 1144037465621446862)) (node (node (lf 12684861595) (lf 3326241) (lf 12684861595) (lf 12684861595)) (node (lf 31339638497305) (lf 126458199326806) (lf 31339638497305) (lf 31339638497305)) (lf 14832771277) (lf 129757741613220))) (node (node (node (lf 40134926082057) (lf 68727060930605) (lf 40134926082057) (lf 40134926082057)) (node (lf 88255274414894044026257412) (lf 15033171973) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 11732417495893667069982) (lf 120960776315028)) (node (node (lf 10403094675) (lf 141303419363565) (lf 10403094675) (lf 10403094675)) (node (lf 4094009381) (lf 14227767313) (lf 4094009381) (lf 4094009381)) (lf 13624729795) (lf 51683221192730)) (node (node (lf 2066179465188917542920) (lf 1157564759124345024) (lf 2066179465188917542920) (lf 2066179465188917542920)) (node (lf 1482805) (lf 117659958689846) (lf 1482805) (lf 1482805)) (lf 3837283095438648967176) (lf 141302345490653)) (node (node (lf 4228112407) (lf 3162419) (lf 4228112407) (lf 4228112407)) (node (lf 34638710399027) (lf 128658296356966) (lf 34638710399027) (lf 34638710399027)) (lf 7449862223) (lf 1071984270166769830))) (node (node (node (lf 1417361) (lf 139104396091597) (lf 1417361) (lf 1417361)) (node (lf 56628003266595) (lf 1105937) (lf 56628003266595) (lf 56628003266595)) (lf 7084410014100092207262) (lf 122060287959238)) (node (node (lf 86321931657363) (lf 8892402629997261095088) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719403) (lf 2080785) (lf 3288719403) (lf 3288719403)) (lf 117111478853827) (lf 53332555767837)) (node (node (lf 6789122479188201341064) (lf 3211529) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103366241058964) (lf 131953878499386) (lf 103366241058964) (lf 103366241058964)) (lf 8560262138234951729288) (lf 9445746397716005191840)) (node (node (lf 53328528793629) (lf 3162443) (lf 53328528793629) (lf 53328528793629)) (lf 855787295844155546) (lf 62127843434569) (lf 62129454227529)))) (node (node (node (node (lf 1335429) (lf 59930565173323) (lf 1335429) (lf 1335429)) (node (lf 7084274890716363292816) (lf 3187075) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 95509714816837451367415836) (lf 8855446076609772716176)) (node (node (lf 1695889) (lf 132507192090855) (lf 1695889) (lf 1695889)) (node (lf 3837174995301750325284) (lf 15033171975) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 141300197744801) (lf 48933972287513)) (node (node (lf 30238650327059) (lf 68726725247036) (lf 30238650327059) (lf 30238650327059)) (node (lf 16040583343) (lf 12885426216) (lf 16040583343) (lf 16040583343)) (lf 56630687948871) (lf 6510338079)) (node (node (lf 1286173) (lf 3162391) (lf 1286173) (lf 1286173)) (node (lf 35737953558581) (lf 138551887888456) (lf 35737953558581) (lf 35737953558581)) (lf 7315497035) (lf 486445941139456036))) (node (node (node (lf 1351813) (lf 68727060930667) (lf 1351813) (lf 1351813)) (node (lf 93469629776035) (lf 12214255621) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808194401632412) (lf 51132995510293)) (node (node (lf 1712273) (lf 9372026984762365821102) (lf 1712273) (lf 1712273)) (node (lf 129204361715875) (lf 327697) (lf 129204361715875) (lf 129204361715875)) (lf 4765294659) (lf 1008925627905638600)) (node (node (lf 6715326495144419672198) (lf 140203773386943) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 864788446912544912) (lf 117659824472116) (lf 864788446912544912) (lf 864788446912544912)) (lf 8486466154191170060422) (lf 1144036915261587614)) (node (node (lf 14832378013) (lf 3309861) (lf 14832378013) (lf 14832378013)) (node (lf 4362543145) (lf 17047404630) (lf 4362543145) (lf 4362543145)) (lf 15906611405) (lf 61029808136231))) (node (node (node (lf 684626317392527492) (lf 110016824881924623630434348) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 125906229436579) (lf 15435874309) (lf 125906229436579) (lf 125906229436579)) (lf 106115691405471) (lf 1761367)) (node (node (lf 15944596496403) (lf 132507192074449) (lf 15944596496403) (lf 15944596496403)) (node (lf 11879686315) (lf 15033171985) (lf 11879686315) (lf 11879686315)) (lf 55530236715075) (lf 1810525)) (node (node (lf 3246879176145877762056) (lf 3162371) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 33538661720085) (lf 128655075131446) (lf 33538661720085) (lf 33538661720085)) (lf 114912455614661) (lf 141302345490641)) (node (node (lf 10805829783) (lf 3211583) (lf 10805829783) (lf 10805829783)) (node (lf 33539064487963) (lf 131957099724906) (lf 33539064487963) (lf 33539064487963)) (lf 14966989007) (lf 1908841))) (node (node (node (lf 1679493) (lf 9298240007368016167116) (lf 1679493) (lf 1679493)) (node (lf 88859811084653856798556166) (lf 327687) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 35738356162593) (lf 122060220711062)) (node (node (lf 117108525670547) (lf 811091) (lf 117108525670547) (lf 117108525670547)) (node (lf 3154468903) (lf 100065759117336) (lf 3154468903) (lf 3154468903)) (lf 125908377182403) (lf 68725718556701)) (node (node (lf 7969822190145161576584) (lf 3195149) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 30239992635415) (lf 116561118134336) (lf 30239992635415) (lf 30239992635415)) (lf 7181279307) (lf 6913040483)) (node (node (lf 35736342732825) (lf 3211601) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026781) (lf 62128917192781) (lf 57731139051561)))) (node (node (node (node (lf 1597575) (lf 61030076801067) (lf 1597575) (lf 1597575)) (node (lf 2617548835) (lf 1089543) (lf 2617548835) (lf 2617548835)) (lf 139101174472891) (lf 5704933395)) (node (node (lf 1433759) (lf 140203907735783) (lf 1433759) (lf 1433759)) (node (lf 3837174995301750308872) (lf 15435874311) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115557105825) (lf 6510288921)) (node (node (lf 84022336846697872777953286) (lf 17249050845) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695688745) (lf 15033172008) (lf 62125695688745) (lf 62125695688745)) (lf 113812943986883) (lf 6376054815)) (node (node (lf 2214830101) (lf 3326231) (lf 2214830101) (lf 2214830101)) (node (lf 35737953558553) (lf 125358553464916) (lf 35737953558553) (lf 35737953558553)) (lf 6241755205) (lf 130307766132933))) (node (node (node (lf 188423) (lf 59930565189709) (lf 188423) (lf 188423)) (node (lf 29140078338083) (lf 12885426181) (lf 29140078338083) (lf 29140078338083)) (lf 35738356244527) (lf 414377900465750036)) (node (node (lf 3422724115) (lf 62129856946225) (lf 3422724115) (lf 3422724115)) (node (lf 1053944578930204834) (lf 12214255633) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5033746499) (lf 1008925627771322520)) (node (node (lf 7896026205551422750854) (lf 141304358904033) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3557187619) (lf 128654940913716) (lf 3557187619) (lf 3557187619)) (lf 44535120453701) (lf 53332555735073)) (node (node (lf 8117414157133615939732) (lf 3227943) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101717107974297) (lf 131956428636256) (lf 101717107974297) (lf 101717107974297)) (lf 5436465223) (lf 495453140528185382))) (node (node (node (lf 630801) (lf 132507057873101) (lf 630801) (lf 630801)) (node (lf 1368103) (lf 16107044869) (lf 1368103) (lf 1368103)) (lf 140200686117047) (lf 423386749323591702)) (node (node (lf 46732801122323) (lf 132507057856721) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686309) (lf 15435874321) (lf 11879686309) (lf 11879686309)) (lf 46734412161093) (lf 6510321693)) (node (node (lf 119307280507029) (lf 3227907) (lf 119307280507029) (lf 119307280507029)) (node (lf 270245118056103956) (lf 105565599039546) (lf 270245118056103956) (lf 270245118056103956)) (lf 119311039013063) (lf 123709890961569)) (node (node (lf 12819095707) (lf 3178821) (lf 12819095707) (lf 12819095707)) (node (lf 279256166205636650) (lf 17047617648) (lf 279256166205636650) (lf 279256166205636650)) (lf 16040714443) (lf 57731273498665))) (node (node (node (lf 918828892453732484) (lf 1957999) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 127005875298467) (lf 12214255623) (lf 127005875298467) (lf 127005875298467)) (lf 292768064666533920) (lf 5973401685)) (node (node (lf 117110136316053) (lf 2089213) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468967) (lf 116558433779736) (lf 7449468967) (lf 7449468967)) (lf 125908377247941) (lf 139103322218701)) (node (node (lf 3959660571) (lf 3326221) (lf 3959660571) (lf 3959660571)) (node (lf 252231819058266134) (lf 126456722931776) (lf 252231819058266134) (lf 252231819058266134)) (lf 12175328513094859710530) (lf 7181492323)) (node (node (lf 87045020344130017658339344) (lf 3318163) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570860085) (lf 101553901350691461298487312) (lf 7047028777))))) (node (node (node (node (node (lf 548869) (lf 131957033582820) (lf 548869) (lf 548869)) (node (lf 106113677910169) (lf 3162479) (lf 106113677910169) (lf 106113677910169)) (lf 68723839311925) (lf 123709085556937)) (node (node (lf 385031) (lf 62129856897071) (lf 385031) (lf 385031)) (node (lf 8486322024707295297670) (lf 12886007872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691421857) (lf 5973401673)) (node (node (lf 1237015) (lf 1925307) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 128653061865496) (lf 12819243183) (lf 12819243183)) (lf 47833655337027) (lf 1008927826794610844)) (node (node (lf 87421711769747) (lf 3293455) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015642742935) (lf 116561655005256) (lf 105015642742935) (lf 105015642742935)) (lf 1053955576194228418) (lf 106993846205060452603936802))) (node (node (node (lf 1089541) (lf 486447590205374506) (lf 1089541) (lf 1089541)) (node (lf 3422871587) (lf 1187973) (lf 3422871587) (lf 3422871587)) (lf 106115557138589) (lf 680003)) (node (node (lf 139273) (lf 140203773485287) (lf 139273) (lf 139273)) (node (lf 10994736874783114616866) (lf 16107233392) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7121298999747529801888) (lf 123709622509769)) (node (node (lf 100615985504407) (lf 1153060608667254972) (lf 100615985504407) (lf 100615985504407)) (node (lf 62126769446953) (lf 16912449576) (lf 62126769446953) (lf 62126769446953)) (lf 127008023060679) (lf 140202833862815)) (node (node (lf 6241624093) (lf 3211553) (lf 6241624093) (lf 6241624093)) (node (lf 35737953542185) (lf 17047388244) (lf 35737953542185) (lf 35737953542185)) (lf 14832738507) (lf 129757943210148))) (node (node (node (lf 1368199) (lf 62129722662989) (lf 1368199) (lf 1368199)) (node (lf 55528894341157) (lf 14228168788) (lf 55528894341157) (lf 55528894341157)) (lf 34638576148511) (lf 121510330671253)) (node (node (lf 3422773267) (lf 508967238280806448) (lf 3422773267) (lf 3422773267)) (node (lf 3288703013) (lf 12886089792) (lf 3288703013) (lf 3288703013)) (lf 3615931174303144902723) (lf 6241738779)) (node (node (lf 48930482233367) (lf 141304224555201) (lf 48930482233367) (lf 48930482233367)) (node (lf 3959840803) (lf 105565330604086) (lf 3959840803) (lf 3959840803)) (lf 57729796874249) (lf 436899747296051232)) (node (node (lf 6375612447) (lf 3211569) (lf 6375612447) (lf 6375612447)) (node (lf 105565532897432) (lf 131956697071716) (lf 105565532897432) (lf 105565532897432)) (lf 7449731147) (lf 131407143297191))) (node (node (node (lf 630829) (lf 139104396091621) (lf 630829) (lf 630829)) (node (lf 56628003282983) (lf 2080901) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866551) (lf 122610110881943)) (node (node (lf 83417800140907063963435012) (lf 132506789224625) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 15906349229) (lf 16107315312) (lf 15906349229) (lf 15906349229)) (lf 97926681079912863791333380) (lf 8389369885)) (node (node (lf 101715631349909) (lf 3326211) (lf 101715631349909) (lf 101715631349909)) (node (lf 103366442524836) (lf 125356808634426) (lf 103366442524836) (lf 103366442524836)) (lf 8560262142083443769540) (lf 123709622460577)) (node (node (lf 8191210140627843104918) (lf 3211591) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12819341499) (lf 1712209) (lf 7047274537)))) (node (node (node (node (lf 548899) (lf 1925227) (lf 548899) (lf 548899)) (node (lf 123705863938201) (lf 3309935) (lf 123705863938201) (lf 123705863938201)) (lf 68723570810909) (lf 8265082710607389065360)) (node (node (lf 9961593105864873607174) (lf 13503521126143666798638) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 57727649128487) (lf 14228185172) (lf 57727649128487) (lf 57727649128487)) (lf 141300197744825) (lf 6510288981)) (node (node (lf 30238650343447) (lf 8389492828) (lf 30238650343447) (lf 30238650343447)) (node (lf 16040452267) (lf 12080021544) (lf 16040452267) (lf 16040452267)) (lf 56630687899719) (lf 1826911)) (node (node (lf 86871888846994) (lf 3227925) (lf 86871888846994) (lf 86871888846994)) (node (lf 855785096552431766) (lf 126457259802696) (lf 855785096552431766) (lf 855785096552431766)) (lf 1679437) (lf 55531981545509))) (node (node (node (lf 565253) (lf 1071986469458493610) (lf 565253) (lf 565253)) (node (lf 11208532131) (lf 1089576) (lf 11208532131) (lf 11208532131)) (lf 139100905971885) (lf 51132995624981)) (node (node (lf 1187977) (lf 140203773485231) (lf 1187977) (lf 1187977)) (node (lf 129204361732267) (lf 2080903) (lf 129204361732267) (lf 129204361732267)) (lf 9445602264933327044768) (lf 123709622493337)) (node (node (lf 118208171532435) (lf 17114718431) (lf 118208171532435) (lf 118208171532435)) (node (lf 106114751783085) (lf 105565196386356) (lf 106114751783085) (lf 106114751783085)) (lf 127008023109831) (lf 1008928926440472734)) (node (node (lf 14832345243) (lf 3178789) (lf 14832345243) (lf 14832345243)) (node (lf 3825639465) (lf 128657222615126) (lf 3825639465) (lf 3825639465)) (lf 15906513101) (lf 1892455))) (node (node (node (lf 79790579942186610048679940) (lf 68726792429645) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88255274414894044227608580) (lf 15033475168) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 11732412989545260630046) (lf 118761551593620)) (node (node (lf 10403111059) (lf 132507192107217) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 14228267092) (lf 7315234853) (lf 7315234853)) (lf 111063963566275) (lf 51683221127194)) (node (node (lf 3246879176145877778452) (lf 1157564759124213952) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 33538661834789) (lf 123157516910646) (lf 33538661834789) (lf 33538661834789)) (lf 3837319124235667931144) (lf 123710025212065)) (node (node (lf 6375596055) (lf 3227955) (lf 6375596055) (lf 6375596055)) (node (lf 34638710399019) (lf 131956831289446) (lf 34638710399019) (lf 34638710399019)) (lf 4058707078566841499718) (lf 127558852591782))) (node (node (node (lf 1679505) (lf 139104396091565) (lf 1679505) (lf 1679505)) (node (lf 56628540137507) (lf 1187975) (lf 56628540137507) (lf 56628540137507)) (lf 9371810785588751483038) (lf 122060287959190)) (node (node (lf 99516071190675) (lf 9445818464107209818288) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719399) (lf 2080913) (lf 3288719399) (lf 3288719399)) (lf 125907571876035) (lf 68725987057741)) (node (node (lf 7969714099905612644488) (lf 3227913) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 846777897163456660) (lf 138550948364346) (lf 846777897163456660) (lf 846777897163456660)) (lf 8560262142083443769480) (lf 9445746397716005126304)) (node (node (lf 35736342749209) (lf 3244363) (lf 35736342749209) (lf 35736342749209)) (lf 1548349) (lf 62128917192783) (lf 62129454227497)))) (node (node (node (node (lf 1597573) (lf 59930565173291) (lf 1597573) (lf 1597573)) (node (lf 8264866511433774596240) (lf 3219847) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557187765) (lf 5839167571)) (node (node (lf 1302663) (lf 140203907735787) (lf 1302663) (lf 1302663)) (node (lf 3837138962656239321096) (lf 15033491552) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 106115557171377) (lf 5973385241)) (node (node (lf 47830836371475) (lf 68726725247036) (lf 47830836371475) (lf 47830836371475)) (node (lf 8781505959783715651750) (lf 13422362664) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 98530627489893313900199942) (lf 53332690001999)) (node (node (lf 2214830107) (lf 3211543) (lf 2214830107) (lf 2214830107)) (node (lf 31339772813337) (lf 17047289928) (lf 31339772813337) (lf 31339772813337)) (lf 5436448837) (lf 468429893160960036))) (node (node (node (lf 1613957) (lf 62129722712141) (lf 1613957) (lf 1613957)) (node (lf 1351717) (lf 12214902838) (lf 1351717) (lf 1351717)) (lf 9298010295745849426076) (lf 414379549934633028)) (node (node (lf 1204243) (lf 9372022478413690945710) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 1187880) (lf 837765199746654370) (lf 837765199746654370)) (lf 5033730115) (lf 1008925627905638552)) (node (node (lf 7895918115861830975622) (lf 1153061708313116862) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1080961229026328720) (lf 123157382692916) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 8486466157489772093574) (lf 1843297)) (node (node (lf 12684861589) (lf 3326245) (lf 12684861589) (lf 12684861589)) (node (lf 4362543129) (lf 125359358771296) (lf 4362543129) (lf 4362543129)) (lf 8707854109071898132676) (lf 495453140528414790))) (node (node (node (lf 900799099506311300) (lf 110016824868412175078228012) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 125906229502117) (lf 15436128358) (lf 125906229502117) (lf 125906229502117)) (lf 140200686117051) (lf 47834326425623)) (node (node (lf 29138736029715) (lf 132507192074417) (lf 29138736029715) (lf 29138736029715)) (node (lf 11611234469) (lf 15033573472) (lf 11611234469) (lf 11611234469)) (lf 46734412128323) (lf 6510321749)) (node (node (lf 88520954929301) (lf 3187075) (lf 88520954929301) (lf 88520954929301)) (node (lf 270246767524986916) (lf 131953610063926) (lf 270246767524986916) (lf 270246767524986916)) (lf 119310502125765) (lf 123710025113761)) (node (node (lf 12819112095) (lf 3277119) (lf 12819112095) (lf 12819112095)) (node (lf 33539064422427) (lf 138554169589866) (lf 33539064422427) (lf 33539064422427)) (lf 16040730831) (lf 62129454243941))) (node (node (node (lf 1417373) (lf 9298240007368016167084) (lf 1417373) (lf 1417373)) (node (lf 88859811120685952352403462) (lf 1105960) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 35738222010417) (lf 1777753)) (node (node (lf 117110136283283) (lf 811059) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243499) (lf 102264782405656) (lf 4228243499) (lf 4228243499)) (lf 117111747322053) (lf 123709890928845)) (node (node (lf 7969822190145161560200) (lf 3244301) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 34638307581975) (lf 117660629778496) (lf 34638307581975) (lf 34638307581975)) (lf 5302214723) (lf 7181475939)) (node (node (lf 53328528777241) (lf 3244369) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311931) (lf 62128917192777) (lf 7584161865)))) (node (node (node (node (lf 1335443) (lf 58830516477995) (lf 1335443) (lf 1335443)) (node (lf 2885984291) (lf 1106053) (lf 2885984291) (lf 2885984291)) (lf 103916399665325) (lf 5839151171)) (node (node (lf 1695903) (lf 132507192058063) (lf 1695903) (lf 1695903)) (node (lf 58827831877675) (lf 15436144742) (lf 58827831877675) (lf 58827831877675)) (lf 141300197728433) (lf 5973286937)) (node (node (lf 84023517438318590189256710) (lf 17249050813) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62126769446959) (lf 15301640232) (lf 62126769446959) (lf 62126769446959)) (lf 118210990497987) (lf 123710025162959)) (node (node (lf 4093911069) (lf 3162395) (lf 4093911069) (lf 4093911069)) (node (lf 4362543159) (lf 126458065109076) (lf 4362543159) (lf 4362543159)) (lf 7315497029) (lf 130307766132901))) (node (node (node (lf 319495) (lf 59930565189677) (lf 319495) (lf 319495)) (node (lf 55528894275619) (lf 12885991488) (lf 55528894275619) (lf 55528894275619)) (lf 35738356244511) (lf 414379549934518292)) (node (node (lf 5570207763) (lf 62129722695761) (lf 5570207763) (lf 5570207763)) (node (lf 1417261) (lf 12215001142) (lf 1417261) (lf 1417261)) (lf 5570617411) (lf 6376104019)) (node (node (lf 1253401) (lf 141304358904001) (lf 1253401) (lf 1253401)) (node (lf 3557187603) (lf 131953475846196) (lf 3557187603) (lf 3557187603)) (lf 40136939708425) (lf 436900847076180048)) (node (node (lf 1302559) (lf 3309863) (lf 1302559) (lf 1302559)) (node (lf 106115288719513) (lf 138553498501216) (lf 106115288719513) (lf 106115288719513)) (lf 6376005711) (lf 495452590436827174))) (node (node (node (lf 237573) (lf 132507057873069) (lf 237573) (lf 237573)) (node (lf 25841275035683) (lf 16107217008) (lf 25841275035683) (lf 25841275035683)) (lf 140200686117039) (lf 396364601467912214)) (node (node (lf 29139004497941) (lf 132507057856689) (lf 29139004497941) (lf 29139004497941)) (node (lf 12685025453) (lf 15436226662) (lf 12685025453) (lf 12685025453)) (lf 55530505183301) (lf 6241820749)) (node (node (lf 88520954929289) (lf 3252619) (lf 88520954929289) (lf 88520954929289)) (node (lf 270246767524872212) (lf 109963645616186) (lf 270246767524872212) (lf 270246767524872212)) (lf 128106595147913) (lf 141302345474257)) (node (node (lf 14966579355) (lf 3195205) (lf 14966579355) (lf 14966579355)) (node (lf 279256166205636634) (lf 17047715964) (lf 279256166205636634) (lf 279256166205636634)) (lf 14966972615) (lf 7584161895))) (node (node (node (lf 253969) (lf 62129856929895) (lf 253969) (lf 253969)) (node (lf 127005875364007) (lf 12214919222) (lf 127005875364007) (lf 127005875364007)) (lf 292768064398032928) (lf 48934106603545)) (node (node (lf 117110136348821) (lf 2072811) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449600047) (lf 117657945423896) (lf 7449600047) (lf 7449600047)) (lf 7822338331541218279556) (lf 139103322218653)) (node (node (lf 2080595987) (lf 3162383) (lf 2080595987) (lf 2080595987)) (node (lf 279253966913847318) (lf 128655746220096) (lf 279253966913847318) (lf 279253966913847318)) (lf 113813212455107) (lf 6913024067)) (node (node (lf 87046200935750735069642768) (lf 3195235) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570860077) (lf 123709085573325) (lf 132506789404901))))) (node (node (node (node (node (lf 286727) (lf 128108541542600) (lf 286727) (lf 286727)) (node (lf 123705863954585) (lf 3211631) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311917) (lf 132505178579145)) (node (node (lf 385055) (lf 61030076833871) (lf 385055) (lf 385055)) (node (lf 26940786663461) (lf 13422362631) (lf 26940786663461) (lf 26940786663461)) (lf 141300197744829) (lf 48934106505241)) (node (node (lf 17044108140563) (lf 139654890078394) (lf 17044108140563) (lf 17044108140563)) (node (lf 16040468655) (lf 131951596797976) (lf 16040468655) (lf 16040468655)) (lf 56629748359235) (lf 1135030266232471708)) (node (node (lf 102815008792731) (lf 3326223) (lf 102815008792731) (lf 102815008792731)) (node (lf 104465954168998) (lf 117661166649416) (lf 104465954168998) (lf 104465954168998)) (lf 128656686547147) (lf 1876069))) (node (node (node (lf 73733) (lf 495454789460115498) (lf 73733) (lf 73733)) (node (lf 6644097059) (lf 10200743941) (lf 6644097059) (lf 6644097059)) (lf 139101174472885) (lf 679955)) (node (node (lf 270353) (lf 131407411994831) (lf 270353) (lf 270353)) (node (lf 10994736881380184383522) (lf 16912449543) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 9445602264933595545776) (lf 123709622509721)) (node (node (lf 118208171548823) (lf 17249067247) (lf 118208171548823) (lf 118208171548823)) (node (lf 91880723694654925561987088) (lf 2080808) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 118211393151171) (lf 140202699579599)) (node (node (lf 3394471143134332141588) (lf 3244321) (lf 3394471143134332141588) (lf 3394471143134332141588)) (node (lf 35737953542169) (lf 123159664394326) (lf 35737953542169) (lf 35737953542169)) (lf 15906480331) (lf 1062977070777794724))) (node (node (node (lf 1630343) (lf 62129722662957) (lf 1630343) (lf 1630343)) (node (lf 88253503491431971867082756) (lf 14362001413) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 11732417495893935570974) (lf 120960776315076)) (node (node (lf 3025491222364862709779) (lf 508967238012370992) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 4094042157) (lf 13422362641) (lf 4094042157) (lf 4094042157)) (lf 13356277955) (lf 6375956507)) (node (node (lf 18143619751945) (lf 141303419248833) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959840787) (lf 109963377180726) (lf 3959840787) (lf 3959840787)) (lf 3837319128084159971396) (lf 123710025212121)) (node (node (lf 2080595991) (lf 3244337) (lf 2080595991) (lf 2080595991)) (node (lf 105565532881048) (lf 138553766936676) (lf 105565532881048) (lf 105565532881048)) (lf 6375989319) (lf 130857454854342))) (node (node (node (lf 9887797121271134814212) (lf 132507057823949) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 56628540153895) (lf 139271) (lf 56628540153895) (lf 56628540153895)) (lf 140200551833775) (lf 119311441649815)) (node (node (lf 83418980732527781374738436) (lf 9445818464107210014928) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8707709976289488486564) (lf 16912449553) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 97926681115943859833552900) (lf 53332555767885)) (node (node (lf 119309428007061) (lf 3350935) (lf 119309428007061) (lf 119309428007061)) (node (lf 103366442524820) (lf 126456320278586) (lf 103366442524820) (lf 103366442524820)) (lf 7969930299079227113608) (lf 9445746397716005191888)) (node (node (lf 1318945) (lf 3227975) (lf 1318945) (lf 1318945)) (lf 12819325099) (lf 53331750412365) (lf 57731273269289)))) (node (node (node (node (lf 9518817198302440767492) (lf 61030211084387) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123708011454621) (lf 3342703) (lf 123708011454621) (lf 123708011454621)) (lf 95507501207548606221221916) (lf 8855378520966094717072)) (node (node (lf 1302673) (lf 13503521126143398363182) (lf 1302673) (lf 1302673)) (node (lf 26940786647049) (lf 14362001415) (lf 26940786647049) (lf 26940786647049)) (lf 106115691323553) (lf 53332287332377)) (node (node (lf 47830836387863) (lf 8389492796) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226791) (lf 12214255656) (lf 12819226791) (lf 12819226791)) (lf 56630151012419) (lf 6510338135)) (node (node (lf 102265185861787) (lf 3277077) (lf 102265185861787) (lf 102265185861787)) (node (lf 104465886920854) (lf 128656283091016) (lf 104465886920854) (lf 104465886920854)) (lf 5167996997) (lf 59930162274341))) (node (node (node (lf 1122437) (lf 1941613) (lf 1122437) (lf 1122437)) (node (lf 11476967587) (lf 12080021509) (lf 11476967587) (lf 11476967587)) (lf 139100905971869) (lf 46734814781461)) (node (node (lf 1319057) (lf 140203773452495) (lf 1319057) (lf 1319057)) (node (lf 129204227498147) (lf 10200743953) (lf 129204227498147) (lf 129204227498147)) (lf 9445602263833815416992) (lf 119311307448473)) (node (node (lf 118209782145171) (lf 17114718399) (lf 118209782145171) (lf 118209782145171)) (node (lf 132504104607919) (lf 109963242962996) (lf 132504104607919) (lf 132504104607919)) (lf 7896134315035445444742) (lf 1144037465621446814)) (node (node (lf 10805813397) (lf 3195173) (lf 10805813397) (lf 10805813397)) (node (lf 3825639449) (lf 131955757547606) (lf 3825639449) (lf 3825639449)) (lf 14832738501) (lf 61029808365639))) (node (node (node (lf 79791760533807327459983364) (lf 68726792429613) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 99517413499043) (lf 15301640197) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405495) (lf 120960574849172)) (node (node (lf 84672462880915) (lf 132507192107185) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315365933) (lf 14362001425) (lf 7315365933) (lf 7315365933)) (lf 1613893) (lf 50583038410778)) (node (node (lf 3246879172297385738248) (lf 1157564758318907584) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 33538661834773) (lf 125356540198966) (lf 33538661834773) (lf 33538661834773)) (lf 3837319128084159971336) (lf 123710025179345)) (node (node (lf 6375858207) (lf 3277117) (lf 6375858207) (lf 6375858207)) (node (lf 34638710399003) (lf 138553901154406) (lf 34638710399003) (lf 34638710399003)) (lf 14027448523) (lf 1071984270166769830))) (node (node (node (lf 1286277) (lf 139104127590605) (lf 1286277) (lf 1286277)) (node (lf 56628540203047) (lf 10200743943) (lf 56628540203047) (lf 56628540203047)) (lf 9371806279240076607646) (lf 118761685827734)) (node (node (lf 117108257235091) (lf 9445818464106941382832) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228259887) (lf 10200875032) (lf 4228259887) (lf 4228259887)) (lf 117111747289283) (lf 68725987057693)) (node (node (lf 7969822190145161576596) (lf 3326217) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1499191) (lf 17047175226) (lf 1499191) (lf 1499191)) (lf 8560262142083443753096) (lf 9445746397715736690848)) (node (node (lf 53328528793625) (lf 3342667) (lf 53328528793625) (lf 53328528793625)) (lf 35738222026805) (lf 53331750395977) (lf 7047258185)))) (node (node (node (node (lf 1204359) (lf 59930564976683) (lf 1204359) (lf 1204359)) (node (lf 8265006124671624773776) (lf 57349) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557187757) (lf 696403)) (node (node (lf 1433735) (lf 132507192090831) (lf 1433735) (lf 1433735)) (node (lf 3837174991453258285064) (lf 15301640199) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115557171361) (lf 6510288969)) (node (node (lf 47832446984211) (lf 68726725247036) (lf 47832446984211) (lf 47832446984211)) (node (lf 1450033) (lf 14227767336) (lf 1450033) (lf 1450033)) (lf 98531217785703672605851654) (lf 53332690001951)) (node (node (lf 1946378261) (lf 3227927) (lf 1946378261) (lf 1946378261)) (node (lf 3825655861) (lf 117661971955796) (lf 3825655861) (lf 3825655861)) (lf 6241787981) (lf 486444291670442020))) (node (node (node (lf 1105927) (lf 62129722712109) (lf 1105927) (lf 1105927)) (node (lf 29139809902627) (lf 12482723845) (lf 29139809902627) (lf 29139809902627)) (lf 1564735) (lf 414379549934632980)) (node (node (lf 1543675923) (lf 1974385) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 12080021521) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5570601027) (lf 977398781112287384)) (node (node (lf 7896026202252887867526) (lf 141304359002353) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3691421747) (lf 125356405981236) (lf 3691421747) (lf 3691421747)) (lf 8486466157489704943750) (lf 53332690051153)) (node (node (lf 14832345237) (lf 3162407) (lf 14832345237) (lf 14832345237)) (node (lf 3825541145) (lf 126458870415456) (lf 3825541145) (lf 3825541145)) (lf 1695823) (lf 495453140528414758))) (node (node (node (lf 237585) (lf 132507057873125) (lf 237585) (lf 237585)) (node (lf 810742502000967812) (lf 15704342533) (lf 810742502000967812) (lf 810742502000967812)) (lf 106115691372719) (lf 52232641372183)) (node (node (lf 46730922074131) (lf 132507191877809) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992683) (lf 15301640209) (lf 12684992683) (lf 12684992683)) (lf 55530505150531) (lf 6510321741)) (node (node (lf 84122774184073) (lf 3195139) (lf 84122774184073) (lf 84122774184073)) (node (lf 270246767524986900) (lf 138550679928886) (lf 270246767524986900) (lf 270246767524986900)) (lf 128106595147973) (lf 141302345490593)) (node (node (lf 14966595743) (lf 3309887) (lf 14966595743) (lf 14966595743)) (node (lf 34638576115755) (lf 17047568490) (lf 34638576115755) (lf 34638576115755)) (lf 13893198023) (lf 7047274597))) (node (node (node (lf 1679517) (lf 9298240007368015970476) (lf 1679517) (lf 1679517)) (node (lf 100617059360931) (lf 12080021511) (lf 100617059360931) (lf 100617059360931)) (lf 35738221944865) (lf 53332287348821)) (node (node (lf 99516339658901) (lf 679987) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449468971) (lf 105563317338136) (lf 7449468971) (lf 7449468971)) (lf 125907840344261) (lf 139103322218709)) (node (node (lf 1269787) (lf 3260685) (lf 1269787) (lf 1269787)) (node (lf 279253966913945638) (lf 123158187999296) (lf 279253966913945638) (lf 279253966913945638)) (lf 7181295691) (lf 6778806339)) (node (node (lf 53330676293661) (lf 3293521) (lf 53330676293661) (lf 53330676293661)) (lf 33539064504365) (lf 101553310987325458780586000) (lf 7584161833)))) (node (node (node (node (lf 1597587) (lf 495455339820105802) (lf 1597587) (lf 1597587)) (node (lf 3422855203) (lf 139269) (lf 3422855203) (lf 3422855203)) (lf 103916399665309) (lf 712787)) (node (node (lf 1695919) (lf 132507192058031) (lf 1695919) (lf 1695919)) (node (lf 58827831894059) (lf 15704342535) (lf 58827831894059) (lf 58827831894059)) (lf 141300197728417) (lf 123709622509781)) (node (node (lf 84023517546408279781031942) (lf 16980484285) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 35737416605737) (lf 15435874344) (lf 35737416605737) (lf 35737416605737)) (lf 127007083520195) (lf 140202833862871)) (node (node (lf 6241394717) (lf 3244315) (lf 6241394717) (lf 6241394717)) (node (lf 31339772715033) (lf 128657088397396) (lf 31339772715033) (lf 31339772715033)) (lf 7315628109) (lf 128108474179749))) (node (node (node (lf 581639) (lf 68726792478797) (lf 581639) (lf 581639)) (node (lf 29140078370853) (lf 13422362629) (lf 29140078370853) (lf 29140078370853)) (lf 35738356211759) (lf 121510599237829)) (node (node (lf 1812127763) (lf 62129722499121) (lf 1812127763) (lf 1812127763)) (node (lf 3288703019) (lf 12482723857) (lf 3288703019) (lf 3288703019)) (lf 6644359235) (lf 6376104011)) (node (node (lf 18143619768341) (lf 141304358772929) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959873587) (lf 138550545711156) (lf 3959873587) (lf 3959873587)) (lf 48933703852103) (lf 436900847076180000)) (node (node (lf 2214846491) (lf 3162411) (lf 2214846491) (lf 2214846491)) (node (lf 106115288703129) (lf 17047486560) (lf 106115288703129) (lf 106115288703129)) (lf 7449747535) (lf 131407277777095))) (node (node (node (lf 368645) (lf 139104127639781) (lf 368645) (lf 368645)) (node (lf 30239321546787) (lf 16912449541) (lf 30239321546787) (lf 30239321546787)) (lf 140200686117023) (lf 423386749323493398)) (node (node (lf 46731190542357) (lf 141303419347153) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906250925) (lf 15704342545) (lf 15906250925) (lf 15906250925)) (lf 55531042054213) (lf 8389369941)) (node (node (lf 119307817394327) (lf 3260675) (lf 119307817394327) (lf 119307817394327)) (node (lf 103916265447573) (lf 116560715481146) (lf 103916265447573) (lf 103916265447573)) (lf 119311039013061) (lf 123709890896033)) (node (node (lf 12819095703) (lf 3227973) (lf 12819095703) (lf 12819095703)) (lf 279256166205571098) (lf 16040714439) (lf 62129454243913))) (node (node (node (lf 385041) (lf 62129856929871) (lf 385041) (lf 385041)) (node (lf 819750800901554310) (lf 12482723847) (lf 819750800901554310) (lf 819750800901554310)) (lf 292766964886405152) (lf 53332287348809)) (node (node (lf 6641530511650192507012) (lf 2072763) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4058562945784431853606) (lf 123155503644696) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 8412634141899923931268) (lf 139103053717709)) (node (node (lf 3959676955) (lf 3211535) (lf 3959676955) (lf 3959676955)) (node (lf 105015777091751) (lf 131954281152576) (lf 105015777091751) (lf 105015777091751)) (lf 129206375243971) (lf 6913024035)) (node (node (lf 87046201075363972919820304) (lf 3309923) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 68723570860061) (lf 123709085573321) (lf 128108608659657))))))
set_option maxRecDepth 524288 in
private def p2437828 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5bc325866d03ce1b4c3a6870d0e7e292a4c3c7cf000a289c0828987148e1a0433d8a4b148603ec0b787610c95261e3e78a2b0ab2290c3468a4b19ea297c4a0894514b633ec51d4559800a289c0828a211432009407d81710c9a19bc2ac80548f9f0014513802d004e0eec1df8a33147628ac67d8a5b130e19d46558a5318e2320c5238cbb14861abc3e74c838cea001451386a919061fec51f4987800a289c1df8a3b14560eec5198cfb14b600b40138cc51956294c4c38a471976290c07d8c7118c61f3e51f87fb0a9a3284281825b0f9d318e67e8a4f0fe2328412d87c8930f04146418c6304b6261c3374c83820a328412d8c82998b001451383bf147628ac67d8a5b198a291c3408c93149533fe3f88a4f19fb13e43264cc5800a289c1df8a3b145633ec52d8cc514861a34525894119ea297a67dc02b004e1fdc6614cf58c2e00b401486df0c7533160028a27077628cc51581050056009c07d8c6d0c9619bc336874b14961a5c51f8cc5052d33ce12d838a999f075c10b4cc3864a0a6a4f3ccc314a500160828005022228cc66789e6998731f45274c479306282c4ea49e7800a04445198cc3020a279c51d8a6308b6328c517802b0052009c1ae815307da079c1c7825b14560a4414b83170fee311c2554cdd992228da4f3c005022228cc661810514c604f401480271976054c52181e703f2292c4f38a21143211a42328467146e33740504cf18ef61f745ff4cdd8e4623ec480892b14be295c1fa8911121e1b4c419876d0c06296a644c35d1922101451b88ff14bd279e5108a19004a0e3c12d8a2b00a632843fb87fb0fe21f4c52d8a3f149e1aac30589e6988f24f452d4005820a330c5238005188e28cc6448a3b075e00b4015802919220d6451b88f7089e18e41c78a431456096c6368ca099130ebc0158029004e0d640a988f71911311e1d78ca6800b00145198c471476041466e4c6d8fca1fec6364c47876a291c661810519e500160828cc3021a298c6238a47000a33c452540058746339c5218cf5148e294c6358a3f14561fec6228ca104c60012679c029004e054c0fc8cf3149515262f2854898db31b45294ce5805a009c3fa8ce499cf00b40148ce699f30fb41b24cf7882a0d9267ac3a3145632ae1338caa930f00ac0138cab052e294c3fd8525147d259e0468967130d33ce5318cf1990e33be6548a4299db17d43a14ceb8c3e1c3c3654ce9898e14c2673c6e90c7933962fa855099871a246614ce390ce01ea670c82f121d337e27c87a299bb31a45174cdb90ce23c2665c86b1995336622d8ca299af1dcc3da4cd58ee61ee2669c44f0711334629287c6999f0ebc1da8a2f147631a66348ca29987330c5234ccd861e0282665c86d00f5330e0828cc2999313d43234cc7867e0dda661ccc314c52676509899c998b14941338a5299871a5434d8a43190e292a660c4f30afa133265fc4fb0c9e32f61b187aa997700b40148cb299731f7465bc77b0f6d32d627d807a9967185431c4cb187ea2442277c4ef0c8d32be438807a995b08bc15b4cab8fca3282654c02d00523152653c02b0052329619b835899470ee41c44c878d3e321a650c02b004e0a5a644c1f9149600b4014863914861a7c6444c9f88ca298a64ec02b00520d7264dc721014132666388a5a992f10a403d4c958e3e298a649c93b14c5324619c8c8f805600a41ac4c8d89e6191a645c8650f4932265318c878e3e19b2642c4f90dee191a63ec77318f9320e016802718a228fc2a68c818a061f3263fc843149d31f6016802b0f2931ee52f8c798db2244263bc42706c931d628587b498e7180c3b64c719136298a4ddca111375318e3f28c6314a531be1c78a211432118c23080a098db28fc635c52518a5279e27c856e800b287c0168027000a285c046898112ba279c28c854c98a300b401580290a4a314c521863911e61e546284c6988b6298a633c5130cb2172c3da4c658a061962631c7d30ff628fc630c5250f99317e50889e698bb1dec47c4c5b8a1a153262cc4f90f55315e30f87190a261962625c3b91895315630b863898a71a843374c51949e1ffc3e64c4f913623ba626c93f0d4a1c7c3b74c45805a009c6224c4b884e12ba624ca63188f23ec52f4c458a9a16ec2a84c438a261dec44387b498830ce41fd8354987f137c3ca4c3d8ee61e4a61dc0f50c9530e627d864306d6109461bc42300f530d630b88f885d70bac1514c338f521e942d8886900f530c63d487a50b6213f2612c5df184930be45885df014130b63ba8831104130ae44e80a0985318e43ca80d1184f08d41b54c2586260282611c775104d308608c811717ed307e43e88c0983b034431b4c1b846a1eaa60cc0d106b1305e0888378982b099c1bb4c138cea19ac5ef4c1181b618da607c00f048a300a606c97f1817019c4b9c95912e5302643e87b6980f254c0074c05801e300e0338953142625c2600c7e90f252ffe28687b497fb210c5fdc405121d2fe6292866a97ef09b41378bf5801e02344ab8a1512fd2fce4bf808c97e30cfc47c4bef825219ba5f6c0fb0c992fae59c87dd16792fa65a283b3161d2f9e5ce87dd17412f965f28ba70d2e2e1a5f2c6810d0a2e225f1cbe3168a0ea45944be3872e0e745964be197c22f043ee8bc497c31f5c3f48bcc97bf2f7c5cb868117312f7e346867b174d) (q (ReplayFast.packedGroup 6 0x28ca2acc6b10edd127e213836680bf148c3e34003800628bc6158a3b000a15645134003800a289c24f8a4718a228ac6318a3f0ff61d845218105004a28645108055185628ec1df80fb02e21ab4525805f143e00ac0138003142e0a5c14d8c5b188a3394176832b138625544be89b7011a046413a4c63800a289c6158a3b093e291c637876114861abc1df810501f605bc1028171145631b4529802b004e0a5c12d8a6318c61f445108a19116222bc0504c6394422864617855d18c531be5158c51093e291c63e8c9e98a330ac51d8005144e0efc24f8a47020a19ec3408a43149608446814559994e320a24fcc6f093e30ac51d8a2b000a289c2ac8a2f075a31c46288c8394660ef46734559800a289c3548c2b147628ac0828a21143215641d08a331946116422b8ccf014131460828cab1942294c12d8c5098e3001451386a9145604143f28d0a98df28fc51587fb093e34122accc2b1476001451383bf1a25127e33a8c2b147628ac0028a27020a288450c8025093e28fc02a87fb0d221a5c5218a4b0422320c0b983bf18de28ba24fc675185628ec51581051442286424f83a1075a28cc5178ca308b2115c050852118a619c4521871d0d1a292a24fc675185628ec24f8005144e00b4014855914861a3452582110c2e18ec3698c950ed5156664d8a2b000a289c0828c6b18a6294c2908d070ab228cc51783bb1a1d30ae6158a2b147e1fec6448a470d0a0ecc015802705360c9452d802d0a9a140c62d8a53052e096c63887d0991332245158c2b147e1fec682c005144e041401680270a9a140c6778cff8d4619ba644c025143228846158055147e28ac1d98005144e041433a86910d2e290c525866f0cda17742ac8a2f01f6192c3a6816c985728ac6158a2f076600ac0148c8899f71c743b34c2b94560ecc0028a270056009c68a8a47185631b45298cbb14861abc07d8c7d05360c946864c7d800a289c35780fb19fd31b60028a270fca31f43b08a4f14862fb627c86af17d930ae68a8a4718da28ac1d9849f000a289c08286750cf61a045218a4b01f6340c67f82071a0a0ecc5108a190056009c67d8a5b1002182c14d831711de227c6154d059456041450c8a531a0a28cc1c4838b06d20c3c11682809a2b31b451583b3000a289c689c1050d52342c687ca2b0fca343a688c8010f91343e51581050056009c6838a331a1e0e2a636ca2b07660014513802b004e0eec5198c6d148e1d8452186af01f633fc14b829b04ce0c945298d0d94b620046388c6298db001451383bb146628ac1d981050056009c6868c6d1a0e294c6288d0f84b60a5a636ca2b020a31b46774d0d800a289c35483bb146628ac1d981051936341c685ca531a1314943374d0794563416015802704ce0a5a64dc005144e1aa45158105144228643e98c6d0fee1f945218a5b14a61a342928a4b0f8e19c444f889d1935340e07d86ad02dd34066538a3299cf04146538a3319a63372662c397194d327e65d8a4299231d84521449f800a289c0828a211432009424f8391193e32445218a2b07420eb41d98a33145e28ec65184931976291c6738a3f00aa33140b94ce79442286424f8a2b074228cc1d98a3b020a0eb45178ca308ae11640508005144e1aa4667c5210cdd33163538a4b19ce339452f894314b5327e24f81051442286433a8c9114861a3433d86911496291c51f8a2b07420eb41d98a33145e28ec651845908ae0284649c71d0a4219c2648c49f07220014513810514560e841d683b3146628bc51d8ca301f6121c1b34c8387220014513810502e605c410880fb14760ea45174987913a1f1a24fc987093e28bc6538a33020a324451b8c9f0711261e24f8a2f194e28cc0028a27005600a41de8a3b145633ec52d835d080a261c52f4c6f820a00ac014802706b2324414b8337146e096c5198c9f071d158e41787a28ab304140158029004e31b41ac8c91052e0cdc51b825b18de28ca24fc49f0fa60014513802d004e156433a85631976290c35686af149628fc62d854d19ca294c2818a5b11a228ac650825b0fa1158e64185598ab2290c2b187618cf632ea2b1c49f0ab2290c2b18c931989158e3468a4b0c2e00b4014863b0dbe297c4a289411476296c67d8a2a8ab3127c0028a27020a288450c802501f615645238761192605c4326856300a9324e3e98005144e00b401383bb077e28cc51d8a2b19f632ac6508a5b14a6096c4688801147e153428187d08ec3001451380fb020a1a043428a4b147e324c0b8816f0ac61d843284c93800a289c1df8a3b145633ec6498a5a8ab3001451380fb020a288450c80250cde19b4326864b0aae1d2c2ac8055077e05b40d98cce98f709543d247cf89f2194224fc49f0cea1f3c0028a27190632ec52180fb0d5a1abc5258a3f19ca31ec52d4cf584b60dda63dc36707da298c49b8c7a9933295c41c8a4e98b700b401387e318b5320e33a8005144e291c35486a70d4628fc5258a4319ce339452f8a5b130f24dc531449f8f9e00145138105093e28cc1c48437130e320c5238cbb148603ec0b7836703ce124c1f6847b1475127e3e78005144e04145108a19004a261c6628cbb148603ec0b880550f9e00145138105130e331465d8a4301f605bc5158cab14a6318c64c8a3b093e0d9a64cccfb193133165238c8399de0014513810501f6) (ReplayFast.packedGroup 6 0x30a46738ad50d562b24025836901a203d40a9814f026a07040888abd12261414284800f12ae0e2c4ac825b12fe0a6418c808c9227012c3f886750a9a153c2ca89129a8704446ab4ce7846a3552601c3ed046a2ad41218ab906be194c0b38cf915622b843ba86750da6300c2108ac11852339c6a08ae51a86355456a4d43816602bc049808f12821db468ec8fb0e6533e607d836899cf090c55c82350b360da406880fb12262ac2614c62318a9300e6b18ae092270edc1218ab90472090433a8a691442028c2138d53158a2b543558ac90096134c0a9800f03e6300a0b3c35f156a1fc41218ab90472090411a8ae10cea01a45128acd0c2a35444898ad502ce35241b4836509be03441f68ac90c6e1ac45588101076e02d467c8ae9084e3474562416795c22ad4120823904862ae41af87f1159a354448987750c2a08d433a8a691442028c0348a2519f22ba40b38ab11a86339c1b58c290202136405a800f12a625544b886e100cd350e6a88d4b0c6e13646a24ce795c208d455a82410472090c55c87f106be1dd456686151aa2244c1c88cf915d2108456088f9068e109c56283ed0ca6059c35b8ab10cea2b5405980b10126024468e8d410f222b94417894119ce23b447d88011169347611c824114d2288405184d90c66003c4a9895512e2019c0f98d4c99f319d456a8acd1aa218543ba8a691442028c0348a2510721e4468584d915921ac45588d450c6e1bcc033897112aa254c00780b502020dac1f68d6092271dd456686150ca608d433a87350d6a33e431a86370f1e03441b4836b02ce0fb44898ae899f31dd430a867514d2288405186e90dd62ba4033897112aa254c0b38d4906ca1364210800f158231561a388f882cf059c1dd836b1a862af21afcae10eea19d4568835f0d461a9c6ad8acd15aa1e3c68e495d8c2e18d21afcad118aa2ad411c8241048608d4570877512ba2b341af8ae91072342c56486a515aa1ba4486435f846a2ad4121824104722b4462a895d159a2ac43f88ab915c21dd433a8069144a33e4068835f020202d46b38ad50d4a2b2468584df105e20c46a58ae50da635ae4a089249acf35445348a210146359c26c800f12a625544b880670dd635a630b86369acf1b546a54cf9956a08d4121824104722b4462a895d159a2ae46b38cf915a9359e5588ab50fe22b843ba87870cea02cc05880af0122023c3528ac91a16137c41788311a962b9436989410eda0dac67388ed0cca1c7c2138421100e11b41e28d658f820e3a67ccae1156a1fc411a8243048208e45688c5512ba2b346a88ab107222ae433a8a691442028c1b583ed084e354c2108ac5078a035c06f8ac103f20dbc033847b08fe25c421e828f12aa05444c9811e92bb2ac45688ab5157219d431486a10d3e2b2456a895d19f20f126aec8fb15d133e633a87f10d3e2b543508ac900962b843ba8d6506d6190c3208cf915d235746a0879115ca20bc4a189249abb13742698d5c99f31dd441c890d0f22166c2698cf89acb0fb42138d6395d2358641c890e92bb012c1c88ab914d22884051836f07722b140fc815302a2034405b836b07da11ec23f81cb0632047c4c9899712aa25744c4898101d202340d185e90e89357e13387b89abb0e445348a210146193c06881531aba07d46024d5d8722054c0a781f902122b141dc8abc99f30e445348a210146243436986ef0c9e019c068897102a6053c4aa81f912a62b1400783b902122af262acab504862ae411a8ae118aa2ba441c8cf9121d356e35486a31592342c5664c55956a1fc41218ab90472090411a867515c229a451080a318aa2ac435486a30d4e2b245668ad509be35441b480d10c7a18e43758d598c32186c6024d5788720de262acab504862ae411a867518aa1a7c56a83651aab351c6a9c3ed084e353c5624c5584862ae411a8acd06ca0fb42138ac51a8e31526a8c775107613843c84c558cea353c56a86a51592137c62a4d4f876e07e46a6c47f051e054a6a5c7750f2218f431a883b0c3235126a4c6150c72351e068836899cf02cc058882f1062339a627cadd189e2b926a2ca691442028c06b80df1809350e2108bf1158135063ba88310fd21e4269fca1512ad34f65768d3b92062b0269cc1f7181b30340464d378e1e196a69ac5030cb934ce16288c89a63044432e4c4f816602c4036806b1136313c43c88ea9a5f0b2c162847e9a5b04441bd4d2b91f62bb2694c33706f1349e41c8d258db22432682c0b1015e0ea41cb8d051589348e06e8356996703846594d2187de11ea68fc3a906720fbc1aa4c4f816602c449b8c4e9a3b185c36a86349a3725c40334d1987da244268bc3fb1221345605880af095624f46538ae49a2711542554d0f8c2a340a686c3b71569342e3f78ca0980f25546034d078a1a1962682ccdb1579340e070863699cf23c45724cdb88b612b2667c339195703841ab4ca790662432650c4df0f2127ae50989ea993f08b41c183689937182466d4c978856325a64ac5ad0b521e8a644c89f04f21f22641c20f0dfa1daa4c3c52d130d31f62d9807b0dfa21e2638c5af09f931be44f88ee98db226c56e4c6980d601b4059887911e1318e3d48a5098b70eac628c04b02a5311619b83391686240c5ac4c2b8cda156c3394a1f83a6077c2554003820a30ac51d8a2b00060eb451783a118d2))) (q (q (ReplayFast.packedGroup 6 0x338e41788c890eb21a4671487390e601e443a49e39426278a732c7930f321ddc2714e638fda358a730c27b071d397e29187cc9cbb143432f4e5b8222197a72cc6ef1222067439f4e5782221a1c32e4e558a5e17442ef88ea9ca7118c6124e5187d6241418682b69c9f1c0437f807a9c9b1bec37e807a9c971c543a18e498b761962723c07700f210c2722c1e308d9390e2fa887d0fbe20cc4604e418cee354a71fc7d70f7138f61b48365036a040271dc459024a0e2271ccb6907ea2df2618cc311c6f00d43d44e358b5a1832719c773194138c619f8e2f88720dda666c045199938b601880350c991a2e34586171ab538ae19c8337168538a60ef86729c4f1dcc3ba8bca92fb284c4be458589921612712c031006a193a711c89b15c928165098a049c43023408d89831416266270fc8470646232270ec33906a9386e232838e9c330cdc60b4e179072243270ac325119136f605980ad0a0614346de4e138faa1e42708c3ed122936463b987db1b21383e3508bf89c1b02cc058882f11da23c444987fd15c220e456c4e0b886e36da704c36b1571381e19b839706f138166a286369c0721f45704e018c8a05b26ffc24306b1361633f8d849beb36c456047598eb2347405980af00d201b43698d2b15d21c246fa876e9bfb012c14b4dfb9a320d92243c48706c937e634e8df7809615326facaed127e37ce4818ac519622b026f8c405122137be30f8d069bdb187c38786810cb137ae295866a9bd31a4431a4de79006337a6e4c5030cd51d66034806d1b921d64568869f1a561c2a6f2c8090f45378e19c83568eb301a40368aed0eb223ec3854de1900623c26efcae11062059c6eec7750f250dd61ba87ba9b8b0de4610837693032604046475995da37243ac86d30d561bdc6e28ae898db1f4c6364dc5959202cc0588dd91ba637126edc50d0cb937665728dd7994e37564808ae09ba721ec44d8dc115ba37463f18bfe9b9f1ff43d14dcd8f0623e2636c8ef0fc631b26e5c45b12693726034806d1a561c226dfc61f0cb534de30f8d369b7b159c5644dbb878a0d9a6dbc10506f136be27987a30f7e13326cec2350f2534766de80b1015e37245628dbb1a3a2af422d83b9125212b268ecd1d1b3a2b446e48ac51b7636fc6d78ab10e1a187c6b34daf9b7637245628db715ca347438686d3015e02b407d83bf02ea1d1c3578dae9b7f02bc05686750d122ac407d83bf02e936ee55c8dcb1b922b146de86d31b7e2ba468b8ac108aa02c4057874b1b75372e6ce8093011e1cb26e4cdbf15d236f43698cb11a7536de6de89290da636745688dbd1b7e2ba405980b11b6e37166da88ec9b6f2ba443d889b112a370456e8ae11b6e1f4c3da890d0a1a37126dbcdb715d1371e570889511d9371641c8ac910062b626e1c33f1a75370644d889515ba1dec5704dbf9b3a3474049808f0dee1cb26decd9d0126023c3994daf9b5e2b526dbc0b3016236da6ddcd19095536e607d81749b6f23c46dac82f121936ce421890c9b3b36745764db1920a2b826d7cda7159136b605880af1272336a6d5c87d1b531dec3da4da78bea1a5c39e4da5866e0d526a7c5031a9d365e0688d969b47053c082866e9b4303d41b54d9f878a0da26cec06900da1c7c47d87089b3704a467f4d798d3635e26ccc3c101f60f126cbc4cf0c9936561218c3c9b27133c2b34d1d80da01a468e8aed0e3e1c126c8c2430f29363e14388c29b1b1a3c6bc4d8b81c20d626c4c2670f6d361e3458d858bea1cf26c1c24306a9360605780ad1aff04a41de81729afb1a546814c4b816202bc048808f189611bc2554c4b816202bc6254d7b8c2a341a68ec093011e01b40348d1d0e1535e60fc873e9aef099c6bac325053135ce28185669ae319ec6b7c6150cb535b633e8d0e9acf044432d4d63864a230a6adc4df0c693556369876c9aa7185431a4d4f90f61ed2627c77510621e4a4e5c1671396313a6a6c6150c6d352e0f78742989f2bb457087750f0e1e4c3e987e90fae313a6a4c61511f1345613d87d099cf09ec3e64c298c2e300e36a863693972b8441c873892ff0cfc1bc49718bea23024aac5f51191244e1dc84ae82cf2b840b383ed1ac21ce66958ae886bf10e41bb828708f1059e55a816704862ae411a835f1562104e07d836a86bf2ad41218ab9046a0dac33a835f156a1fc4489839102ce090c55c823904822b843ba8a691442028c06887390222042c55e83b9158a104c0a981f903e62b543558ac912ae003c4a9895512e2019c41d896189ba1e424abc4d30a0a1532209cab504862ae4489835f15c2059c33a87f10722034439c8111157a0ee4562810b047209043ba8a691442028c025828f02862b243558ad51a9e11f44bf841315d2255c47c89710c3b1884603441395c229a451080a312121c3c39f8743034a165c033897112ee25544b08953139e003c209861d079e15e4368497f95c2288405183cb15820d244e5895512e2255c4acc8ff15d1255e3ba883908121e44486859b00cd1ce61c88675016202bc0a7814d00960a2456486ab15aa07e456283b9157a0dec1be88f7086e196c255873915da24e468a8ae892272ad41218ab9046a0d940b3835f156a2b841f68c0312262ba441c8914922719d43f8823504862ae43298cf915620edc11c877514d22884051808f14da109c2108ac51582) (ReplayFast.packedGroup 6 0x19ba784c7270e52006a783c5d30bba15b2782c5f30bda3032781c65b160a04445a94f0181fa10941b34eff9cb62eca77ecefd161e0edc5794efd87460e845774efb96a620e45a74ef996361a5c58a4ef7876e012c14d4ef58db22efa779cbc91de31fc45934eef83ae0852776c87500f613ec3d54eeb861a0c441194ee984f21f42773c8010f8d3b962ee85d909993b8e039806f0e123892770c047008619ba76fcb071606390c57c4edd8bba14da76dc6d917713b4e7698ed997ae20e45e44ed797ae2f6c5e88ed590fa207a769cbd71da22f224e5c9cb15b13b463ba87909d833b045e98839178938de0198e369d9f2c2c5df8b27172a1a64766c5f50096153a765cbc9164e2f445ac87731abd1cbe019803106d11cae397809d0e553b260f081349d8f3b1c34b869d15fd3b1e5c4869b15f13b1627a85669d8713ac2b34055815a0152760c83310862f0a75fc6d917693ade75b8ba70d122bfa75ec64d036e191a75dc12f07113ae636c8b349d6f1a0434d8afc9bbf28743408a709b071b6450e4a9d803a2a72556cb350d022cca554c047008a1f42552c8f90f72195632a837a951308bc5444aa18486310254ec0f515330da41b382e104b12a06540890c952b0ce41d28d82952310e41cc8478951b07e41d8847e95130b5412b4a85867e10e41cc8c1495031b645b14a7d848230f253cc7e91bbd29d633c8d7a804729740114a71949229f2536ca4514f129ae51e8a7494c328d45384a2594c229b250eca4d14d528665328a18942b296450a4a139482284a508ca311421282e5148a0a93ff29544ff49fd94a227f24fdca2d13f527de51c89f68143289405049d9944a27624e6ca23139901060178040806f286c01b49bf804a26fa02ac02f00a9014e0178052809f0294027404d814a0132028c0a500a1013e01c804e809b00e4026405180720142050ca1d0141006e00d80a0803300640504017802e0282011caa5004529f6548802294f32a340114a75950a008a538ca7d004529b6554802294d72a540114a19955a008a50acaa10045284e5448022942329e40114a0b94e2008a4ffca9d004527f654c802293f729d401149f79502008a4ecca6d004527365358022812f025c0114095812a008a023c047004501160228022808301040114037806e008a4dfca190045026604c80228087010c011406793b2019a007c9d9001d26ae4ec89aa936b27644da499b93b2266a4b7c9d912dd26464ec8990811b27ec046496393f6258a4dbc9fb13ed25de505897692cb282c4b2495f9416257a1a4ca110691256e508895a936328444d849979422265a4c6ca11131925b6508896c8f0b28543c249af942a26ba4c5ca151315264e50989be930b284c4db49839426264a3c2c9fd0f0925ee4ff8784869327341a4408d930a02324bbc9830119019e4bd806692eb25d4033496592ee019a007c965001d258e4b1800e92bf257c007495b92b6003a75ac775186930e601a8c389cbb1a1472e4e338fb238ca610c03b18412fde01e8bf69cab011c72a49538056254a71fc7731c7d312e2138c4a98d302c46344cf190fa33c2729c0471ca5397e3ff8e5e9c770ef471d4d958fb63652641c945190534161c88d0499cb1a5c6724c2f808e30ba08ec03b02390cae054832a865302a419441fb814e07ea0ffc0a703fd07f605381fc81cf00a407340e9805203a2193c0a9064d092e015824a848f00ac123424d80560932124c02b0491047e01d811e823700ec08d4273807a09ca138c03d04e109d601e82748a2b00fc28a4519807e146228bc03f0a2d139601684e489c700b427144e7805a139a2fbc0ab0bed013e013804e809b009c02645fb815617ea2fcc0ab0bf10146013805081cb00a40724e35816638d2674c04719d131c601a8c708a6f011c29b452f808e14ba299c0470a6514d602385348a63011c298405580820152309c0b30c251836059860c8c2302cc308460f8166183a07fc03101fd04060188100820700c4081433581620cd2199c0b10665084e057821280a7010402942eb857e0baa10ac0af042930960238c248267010c0994135808604d209cc043027104de021813684ff011413f413b808604ea27ec03509f9085e0578216850701141414285808a0a12140c0450501140601a850089ff00d427f42598066096212bc03304ad16162d1858492a71dcc3be877f001e09244a98a1313593ace3448d669d6307e41d3847a9d5f14b43e84ead8eda1d9c10886b69d5723a42ea88f099eb33d43e44e8d9d1a2e82640c25b19013aa62e887c68f4f13dc3d34ea78c121db2752c85b10ba01ea4bec97d011939b62868e6c9d471c8c49a4da98a1a36a2750c54f0aa212cc2734e9f8dde3a7620689109d370bf417d83769d33037420683569d2f10344888e9583460d5a4bcc06713f625e2749c61f0cb13a4647987909d1f20bc3d54e8d973e3a2e419890e9d130cdc088839506f53a1e10784aa9d0b1dcc5cd4d3f9a7e003a741c6d9194d25ce193806712e627124efca1113bd3a0617782ed06ed39fe068835693bb28544ee4e7d8a061f1a73dc11115f539e6136877f0f6d311e4418885011a311c2244e778a3a19aa73ac6d91b6539b673687b49ce70fb44874e718e3a19aa2c0c581099939be4818ba49cdb23cc32e4e6b928e182c4774e6989ee1e8a733c4150949)) (q (ReplayFast.packedGroup 6 0x2a6c6064f938486365a71bc7fb171525ee71b897b17ba2d047c987110e263e5479e4f9b80963e660fc81509f2b2f243ba8339164e090c5758aab14c63bcc1d68d970f260d5435186a1107620f41fc8b0b172a346c0258ef712fa0bb414b4f9396823e4c5ee4d978f2a365c1ac4f9386722f24593824315d62aac53186291de60eb41ac83551e7a03441f683f907ee1dd47c4879311f21e54417883b0c4e133c49289751a36256c32686d3131a277c15086750e7a1cfc07384e3045617a40f7825d12f938de71b8bbe9edf1a8c776c1290cd938de776870d12f6298c5558aeb164e2f745a088fd0e221c4c5eb8e371c1e2f443f28f4e9c6f0ce45938aeb1556298c5ca87fb1e9e2f447c48f6517b61ff471b4f65964e2e543fd869715d62aac53187870c52194c2fa8f65110225f44b389a313b627a428c8f6f0a8e0c94273883512a93e263c08f778c4a23e27b7cb950bea2c9c3c386290ca614642a785471f32012c27386d300c607ec3a24f658ff60ce41d688c711820c8418d883512fa276c68d8ea107f20a3c1aa4f4f86721dec47c86270c4a3d043db88891302256c150823704553d06132826117e93bb64bd8a65177e2bb45938bdd168223f419c8bd71f122f443bd88f90c4e18947768f411f262e527a0cb41075a2bac34b8f4f1e822f6a7a7c3ad0fca1dec6d385f510fa1b5c46387b706423dba7a0c33915da299443287a5046a347c1aa8b8307da24943698e4f0e7a0cc42f288f09ddb2c9c1d6833915da299477684f90d4219347a780d11c9e0d644388c1a9ddb2c9c5e88809172a3d047768b829e831a5c19c83ad15d62aac531862907de347c7b28357046e2c2c60386a313123d3c07386d303ee1cfa776c697075a1f943bd833915d62aac53187870c523bb43da87b70a06142c132826104ce256c6038b5913023d046cd8b0a9e83262402581ef1eee316c39f81510bde03747a04eed8d2e21943f283ad15da2bac5558a6314ca21ec44488871dda2c2c3518f4f0da6393c39e83310bca23b2776c69710ca1e1c314804b1eee1794476831706623bdc7278235124a10ac7764f778e863ddc0f7897d13b53e2647e8bd7164e2efc7ca8f89177e2c9c5eb8f9515d62aac5318b950d2e1fec71b8bdb1b4e17d436986db0dae1d0c7cc85030f9a1f1c188887b1166231c2db85e106420c6c3358d1b0d4625f40f78b0a9f332efc5ca85f50a8e3b3c26786a30c8d38de57688651c6e1e945c18f97846a347a7cac339075a2bac53187870c521f4c3fe87ff17b62e546d385f50d2e1b4c36d86d71e9e1a8c585804b1eee278403383f7047e0c8414e883705a13e4e27c86a10c8e393c43887a29f231b5c7c7c5ef0e793e360f384aa9f1708d43d24f899c1e31ac66885e103c21cc271bce3710ca261c3d18f8509f623c464b83311c9e24927c3c7a90f460b8c12b4f85992a18327c1c32508f13d3e7a7864a9f030ef47bfc12907113df61fb8f7b847e0d527bcc29b0532086c13a4f778e7a1b5c7504f7593c6276a7b9c32515193dc6313862502fe2fd27b7c03d0672323c130828712b638741fc89749edb2f4c2fa8b8e9e9f191c068879b06ae3cde1f6892492f73d3c4bd87871e1e2f7c5df8a6315562ecc5d28f3716813dae2f2873c9ed3133c11a87a89ecf09fc010822d18613d960fc83ef1d622a3439f8743087610f418f86db0dae17a46064f63864a0e9423c4f598bbe14ba4bdcf4f17ba2d043c38f0f06722efc5318aab164e2ecc1d686810c3e23e432c865b097e3d641f78d1f06ae08d411b80b712c63d8c7ae8bd712f6217c28687ab09f22e527b1c7a50f5220bc43284f917b62e547b0c7f71ebf0c944aa4f598c3e0ce45938bbf0d0223e432c84bf0a06196c5c18f3d11fa1dec3c18bd11eba3d647aacbdb17a2140c5758aab14c618a43e387cd062222cc2db85db1eb63d5405a8117143209ec5ac4f55801e301c4f489890a2e361436d86d71e833d0411f8d1a903312fc2e488191eaa071c3684f5990ca1e943e387cd045a3d627aec77b17a212fc30f8aeb1556298c3e987fd0ffe2f6c5ca85091b0a17d436d86d70e8607047aa88c1118e20dc18d8c0c9eab1e0c40c88811ea93d6e27984cc9eb3219444e87a50f46095c27c84fb066218344784f578cb239f63fe8e7c9eab1b444c0818112b53d3e7a78bc89ea70c6c4634f4f97ba2ecc5a08f4f06723d4630f88f89e9f1dd479e4f4d87da0d527a5c77511f13d2617689c506553d1e073895f131d3cce12083f1063e0a747994f45820a0e227a1c18118093c561d5810b1e2a38727a0c3390db61b5c68d83f706b6387405b83ab01cd3cfe2cf8d1a9e7b23f45eb4f3b8bea153a79cc0ab014e1d0a79bc3390c2a1b5447c86590a761cf2797c4e5001e278229dc4bf0b7618dc31a80db0a7616547974f35867223e20cac1c1017e06540c14f33907a0b42798c7730ef23ca2797c4e513b6278c603877f0a2d3cb60fd8f2b92ca26a2794c03f0b82145c00789e89e4f0ce447c83591c3a1ddc3bc80e301b60fdc6038d1b0dce3c9627086349e4723ec59f4f2191f62ef278fc8fb178d3c7647d8b249e371dcc47c4f1991f62ec278bc70f16653c561fb8c049e273c4c1d983a916193c4e58983ad16593c4678883a1075a2ca2788cb0d072e2c3a54ac3ef15293c3e5df8f0d8e1e2eca785c64d098e) (ReplayFast.packedGroup 6 0x2f427d2cbbf0e1a2f6c787871113aa3cf27d0c4f90d423f1c3268eff846a30624eacb270fee2bac5558a63177e0ce47c489d49d9f0fe40e78b27075a0ce43698ecf16163bfc5e4824306b203447878f658d46192a77fcb0b0da6073c59387f717ba2bac5558a63177e0ce447e8bd70e223e247878f4f0d46403c7b24ecf964e0eb47da8aeb1556298c5df83391d9e2f2412183590dae1af406a897511f21ddc7d24ecf977e1c3459387f717ba2bac5558a63067223f45eb87111f123c3c4eacf4f1eca383c5e84353964e0eb45558a63177e0ce41a98fbf06ae2f2406889d51b4e2e5427c8ecf16161abc3264ecf9f6a1fdc1d6869b1a461cfc39e81ef028e3c1417c8c5985de0a624eacb27075a0ce41a98355046e3efc5e483571f6a18a45758a63177e3a544ea86d712ea25e44c689c101ce189c05c88f907c21b4417a881d0549275659383ad1d2a0ce41ab8355046a1fdc5ee8aeb1556298c5df813d01aa1b5c80686251f1223e45eb877d097e217c3d28bd10ffe3b3a1a9cb27075a1fdc2388bdd177e0ce42dc83cf13aa2c2c1a98da7172a1abc4138bc91236403a413c2431f410d4e23889d5164e0eb43fb8fb517ba2bac5558a63177e316479e83cd079e0fe419c86d7104e3e244ba86c112da26ec47c87830ef6204c4ad8fd71182021c22281cb0bea09d4063804f06a60a5a62cc47113aa0fe45938fb505fa2c2c21b8bdd15d62aac5318bbf11fa2f5c43f86d718162fcc22281cb16b20ef47bf8bb30d0236fa4eac3f9164e0eb43fb8fb515d62aac5318bbf0d36275439f8da70e7a07bc5ca8f0505fa0be41778fd7052620bc11a824318b22f224eacbbf0d360f341e783f9164e0eb43fb8fb517ba2bac53183390da61b5c4ba8965200e277c4ea90451792090c1ac80d11dfe30b479e4eff8c522c9c5758aab14c62efc17e8eff17e6070c80e8743009622e47324eff85fa04f404485c908963b3c77f906d8d42192a822caeb14c61b5c4ba8c5f155623f45eb8f89208a209c36088f90f06204c4ad8fd701aa072c06348278da223cc413504595d62aac43d82fd10fa21fc5e88bf3039640740258b950a2e40ec32f8bb2a02741140fe42298452404a632c61518c941ae1d58caaa0d3188432c50678642212c4614f0581563c12832c1051add418e30a8658a0c312fc28b50078756348c8034f6387de3d8a82fc5d10c2141762fa8fc4a0b7215c3d15059931a039a7d7c63d0c721b9c7d7505793260a92645c7fd1915415635183bd02523dfc2498172a09b1b6c8264f2b8e7e1cf40e081fb0be63caa829c67f0bea36140cf8742a0a31414262504f8be220d4460504d82f61b2a825c57b0da141260ee80cea08f07ec822c9771351410e3a185970e7d410613e87d0a07f09dc1c340cb8352032c07f4f9f8096153c7cf85509e7700fc01c8f3b150d40f61338cc69d2b0ce474a503b8ffe334274ac3f91d2940e611b8358a06f217c3d54d2386720fe469150358156029c3a25033875a3f4a2dcc5b9168140c61fe890f05860f6a817c5e90a12153a816c84f14f940ae082866ca0530fd4813c1f908f5409626d85509f972ae400b801b00322842445c68d0dd22fcc4be808d1f6e302c4e18a0d00120034424883f0b321674195888b0e8a18f43f28f411f9535667f284df109a08e46ac86348b7316e4811cef51a2d40863408bb294cf15ec4f7806714ce003a80fc6d91a2d40760e581c302a1406e3b987db0f29406600c89fa998b33145194f8f8dda3e3a80bc0b70c46196a80ac33111e1404e40a82a4a02300a40138005029d403e27c8646a01b38747be900b846e3012804c623017e196a803cf7d181539fe73f864aa00b136c5ca50038b921962800c6e91a2d3fe64be8ff917e53ffe3ba8b3a9ffb037c0a94ffb900233427dbc68d12fa2fcc7db8ffb1fee18da7fdc0df01ae3fe668d84d51a7d3fde30c861b1a7d3fd611882b49fe713f43d54ff1899e18d27f7c3ef1d613fb65c1843916b13fae0948d098d5234227f4c27b0a5a3e327f3c0a501520a6a7f2c4df0fe618d44798c3e9fc70bc417d82929fc312e447c4f278d1a0ce412187f11f663c9a608c61b1821135630c84d50c693f7e31a8fdd899e1eaa7edc4df0f313f663ba8bac9faf230c460831b1e093f561f781f108f53f4e19c83f91fa3038c1ab4fcf83ae12aa7c6c01b002e01123a0cf8d0e813f3602582989f97051c14c4fc990ae3f0a7e3c8630f553f1602585509f871ff43d24fc1908a17cc4604fbf848638727dec2430f3116e65a085b9177d3eee3bf8bf49f7323f45dc4d038a4a20044bdc8930f8d16e619c897b14c62aac5758b2717ba2e9430b86d5075a1a3447c8d030c6e18d47da80e301b612e42dc87110e263ee45e48fbb1a3e23f45eb878312be301c4d48d1b03f616543a24fbb899e2bac5558a63046a08dc3d487ab180e256c3e9882f10be219468d898117ae2f6c2ca888111813ee61218f268b7312e4364873d0b1e16e468d89eb180e1e0c2bd4fb78dd61b9c6054fb5875a3df619c8f7c9f670d647d8c8f30c5e1e527d7c237047e35627d6c6d50c2e340a7d5c6190c36301a7d4c7f3187d3e9e2fa86990e793e963bc895a9a071a3c681497b92f62efa7d1c62712b53e861ac80d10c96365c36988f30d95214e429806714053e7e25985189f3b0a841154f9595b6)))) (q (q (q (ReplayFast.packedGroup 6 0x75e0eb8212a2030eec75b50ff8b1e138a50ecad50032005c50e4c0f847a303a87ec40b109e243a87dc779067623e287cc03f181643d287bc3fb06ad33de1df8cf6a1eb171c879c1cf17e543c61bc82f906f543be31085050cb943b606a833d06ad32d6325864d037232d261bcf01186d30263bd8c08a1d71e743cf85b4a1d313d476750e78032006c02150e5867241aa871c8930f913efe1d68fbe8ca300c401a865099f7180c67d50e1899e191a86fc4fb1b9d437605580a50aa22b1a86dc2430fe2377286cc6090ee1435e30b86caa1ab032407f50d38d3a3f12868c33111d9433e10e82c1054943363f48b1ca197088412450c990862302863c67b20c5431601f803b0cc1430e18e8478a18308443b550bf874e32aa85ec615162d42ee2ab84c709fd42e61f68e1ca16f1dac3b885d30c1d42d61218c4ea1671c8438e8f8ca163133c0688638a15f00e401e8a9704860a5a856c0ab0152231a855c0af01661d643b64caf90de32ba854c4df1a81429e7f3824315ad429610883bd0951428e0a789a5214307040ff509f835e1dc284bc85f006600d43d54d1d9a3a425a84ec031006a291437b86509a3b02bc0598d1d0ee135fe10886a71afd426e30b833901b642660c080c6a12f02bc059876ea12b1aac849c6f70c95424601f803b0cb9423e4b4804e990b1aac642508d85360a5c176832aa11717dc844c06713f1421e36886c9030205ec36e8c04a10b0344325508389b6420636e8634a0ff1a9c776507d935207fa5fcc6a517f141ee33f850d20f31ed447986589f3f1a647cf5077a0ba41d468d86ed1092243283ac6ef20e70ffc488507186422322837ce591f1e346a82ec3fd20ab212c4875045935e1fec0258ef70212153412584d31a7d40ce17882fb0531408e166890ea00b0ff44874fdd85320a5c162832a9f5f0ec40fc847c9f4b012c35d8dc90a9d3e863bf82610f6d3d763238f478992168c27f4f2793ba302c1208e6486a70d4c5a04f158ffe337a1a9d02306a5112e4b6897486a72c9c5758aab14c62efc1d68353174a112c7938bc88b731cf40e2874488970d4c5df8ba5089616e24eac5f30b3a2302491c2351fb9112e5ee8b270d1a40cc7da83ad15d62aac5318339123223f45eb892301b6112c30b88f90c6a1e0c3c0877b099e256c5e887a312ea1ffc802492386b208d47ee8fae889718b46e6844a904f1e0447c444b8dce18b44ba88f906bf1e044ad4353964e0eb45ee83390b720d4c4a18b8307de347c225870d104e2c2c7878f6f06be2d62413cb8307de2c9c1d68d1f177e04f434d81f91d622a341e3843708720a3c5ac8f4502a1112e5df8b2717ba16e41a98943170618a45558a6308962c2c49188271765248e3518b27075a2e0c1f78fbf17920ce41ab80d10c96193436984f900aa2e5434b873f03ce05d40b681290781209e1f783ad06721a0430f88f91a3e0d5c8268659046e405c25f8f468caf1414834444b875a0fbc5758aab14c60ce434d8d7903f2347c1ab8d230e8611ec54680d50b2e10e421d843d051e403480381510c4a26545f98e4b023d0d4e5ee8b27075a2bac5558bbf067216e44a78bdb08e21fdc1a9870d08962f241218fbf0cae0fe43698f0f208a1c443898b950d2e17d43a28fa5208e0c6c7f188c688972f6c5df870d11fa2f5c78787110e2627521a9c353164e0eb45ed87f70b72253c5ee86291556298c5df833908962c2c4918bc904863efc1ac83f90cae1b4c6d38b950d5e209c6cb81810eee1de47a34923964e0eb45ed8bbf0b723c5436989231b4e2e5427c8b0b0d5e0ce432680d11eab306c1ac4f15977e2c9c5ed83ad0fee3c54340869717662e547a7c4f91d9d3c565858bdb164e2efc19c85b91e2a2ecc351864b0c8e403c06884cf00aa2e541ac90550bea15445ac828906ed3c5619c861f11f2196c32c88fd097e2f5c3c1877b1eba3d5240cc0d10c9d112e59383ad17b61fdc7da8bdd1556298c5df83390d36348c2258bc904860d6432b86d30e7e1cf40f781471e0a0c6c14d4657875a0ce4121835901a2193c26788fd1a822f5a225cbbf164e2f6c3fb83ad0d3641743c38aed027a014c69183531f6a2f743148aeb14c6195c5ca844b02fe07bc0e8873f021e1b4c7678bb28897298c57586291a461e1c32b8b9520ba2bb45558a650672112c3698e4f0e7a17942f685f300ce27bc40c8bb30d423e842b38bd70a4a3d3c5e848198e7a179430f865911f2196c3648503097e15a47ae857a8897298c57586290f0e195c5ca905d15560ce447e8bd71f123b3c5d9861f0cb2112c47c865b046a1e0c78a8819106a3f5a767c6a10c8d195e2fa8f91009625d44ef8ea08897187c32c88f90cb63d743d44353964e0eb45ed87f70b72253c2388bdd15d62aac5df833906a6073c7678fbf06aa0d5c5e4823501a241bc26784f9172a1a5c2fa85510a8e417414782890b8e231c17e808d12ee275c4cc844b06f6195c05b811ca0df193c49187aaa0bb133c27c905d17293b3e2dc894f17b60d4c0e7870d164e0eb47da847117ba2bac5558a63177e0ce41fc8ecf1f4a2c2c78786a31ede1c445ac84431e0a411c3a28697172a383c5e8826720560dea7d2c70d164e0eb45ed87f715d62aac5318bbf06721a6c7d28bc904863c3c3889045172a17d477b8fc5063613748038bf2a08b1a847078d970ee6) (ReplayFast.packedGroup 6 0x4c008814522e328d40509171147905160a2917d814228f41ce8a34a2f71b7c4884145946a0de4082823b1462028451e8031005e0054009801100660dac1f6847b03ce05140b68a0b027e38b4522917722f3185c36f8636a2af0c9489bc5f5118d3dee2008f7aa25f10041aa9025858a11e26dbc40303ee11ea6abc6a30c9908ee11d8a649a430cdc1c98d568897112c0264c638d4638b2520c9b1049108ee11d8a4d002a004c00888fb120628948ab8a388477299411d80a1147a28d400a8013002210e48b0423b946a0cdc0508a3d072600440098015224e289489b8a29047629c46db84050d4e00c4017912f02d9194636f8df0847719445228a350e6a44dc5148337014228f41c98d210d6229045328c6322d645e411d843f1d0211f40fe89a5134e25b48125179866e0e4c220811906f108ee3288a450cf644dc5148d210d62290430a8a23143608ec5f985090e321962805c23f201508ee0508a3d146a0e4c19b8651148a19ec89b8a291a421ac45328c6322d6290430a8a2314360094812896912da25f428486590cba16f408b854709b613444ba8d3f080208ec1aa516b88063f42812c0150026004481284051271318e520803500661f4c3f78c62a04b19ec1ab835501b6288c50d802522d634fc11b823b009a40928b5ca23004a13442828d530a8e15342cb916b00990a361468a2ca2eb45ec51250259816451c8124d21a26e28a4018802f22fa34848bc816c9a43028451e8a35002a004c00881e722ea0e4c21c8d20a2fb028451e8a35072644dc5148031005e00540098011144a10148bc816d03ce45c423d5179946a0cdc0508a3d072600540098011020a45c41bc47478a1a341c2a3870d0bca1d9a328d1371452028451e80150026004431486ad0e8e289432891538da637c289bca3522f2004400a8013014228f41c98337226e28948b69152a26f028451e8a3507260054009801122f21b4c89b917b87de45d289bc337002a004c0088cab226d45e65328015002600440508a3d11f637c45125177a24e28928bac8ff13ed45ce3878eb2a2e310e48b7c9f7120629928b6c405195545ae11f8c0aa2d30fb48b3c6d31221459601a80330fa61ea28b1c84d1f7a166c486515d8172060a8a8c905142944862059054a13b04341bc4e25802a004c00888ff144932860708695144600946be8639034a166c4e7c41112ca273a3a3c011002a004c53686ad21391206378890c82c3454452240a194ca058449880a083230da4240836a814305844948a35002a004c008816111f61c340188033120628e40508a3106d20efc50581910e3e292424cc61f1d6506460088013002a064451240a1920628e400a8013002223ec512915d120601c403788fb069610d40088013002a289451a890114b2058438687230e3e1c940508a490932291436f912114520844255832f22cd126601a80310c9e1d1c716416182c228d400a80130022126449cc8fb144912660098011002a1264508839712721b4c71286df148924e68b18a4d121224e449a845d08be028422a8a39086e004c0088015093228440378073120229648b28a290422328400a801300221db43019167994e008a8b2c33722ca22ac52251659c5a1a7c60b8a48a2c724e449a84551472004c00880150932455c50849398026004400a8499142224fc49c8a2522ba458648189f6a2bf046432d515d949a455e00a80130022400468b915394da1b4c7124499806200cc1b4836b0932120449a4ee3867e0dea207c965139e103a24cc03100660da424c836a915b1fb485a4161802a004c00888fb1206289451c8161032329347718d8303222912455c0e121ed06460188033200228c468c836a82c301bc0088903032224b449388fb1156117c04e807304120794456813702c2328638586ad1c5905863b6876b0d62058430788d7095922b600880150026240452c88fb144a24b4493806f006a01cc01988ad148a1c2c3b6876b0d4a2904307889b119a27fc3d5877b0fc6294441c8ca0915b1a7c71648ab946a22b445551518d2a282a456c0150022004c45889ff115a296404f88fb125a455c8a986170a6e29b48a88e2ca2b7109c1b551598e5e28c2455c0a11156296400a8013002222bc4ff8a350bbe17848a99157920628e48aac33f18b9454e00a8013002223ec30f861714e229b433591518d3e3b8a8a7c30706693f5621e8fd4a29b3a044634d858e1e36128a5c47d033a11e28a4c5430c79451e2ca85971aa545168a1847b033e066c6a65143834a06846a651418d5219b289fc0e30c6d44f630b8d7ca2770c7474d88c2a2730fec48751379c4a29b20a2c1e7020a00c40178675028a05b451451358f122432319c63306b11e2647c87890c6944ce0fa8744a2631fc41218792a25f079c23d512d8f8e44ae3e6889f04fd44a63bb8779180d449e47d8a64a24b0c94149512384ce0a4a548c3251521448630a867d1acd417e2b5905f0add447e27084d91809245e4278407122d447634f864a9bbb09146ee486390c6218403d511b84ce1df41bd811712b544661f6836aa22f143488ac7e70f71444e2868e56a22314442898bf4a21f10b4217807aa21b215c473510b84862c9a884c2f304460a8a883c3250fee231a793c5f71e4e27ca882c37921e211044be508b921e243420484070b2e422a881c8f506a9)) (q (ReplayFast.packedGroup 6 0x358450a807100de00c4019836b120a10ca012c02500e6294400a8013002227ec7da89f711fe43f45124025a336297400a8013002201cc52889fb0fe2090c6508a23004a38941ac80dd01aa286c47987930f2a167425b8c0b12ea27144ef84e300963bdc14b82ed065642d48174a1b943623e40088013002a28940398a510eea23f450a4a1b94ba0054009801100e629444fd87f10486288c50d802522a21e4c3bc877722c63012712ca5d002a004c008807314a227ec3f8824311ea0ce43c989f722a23892650c07314a2297400a8013002203848cd89fb0fe2090c1ac835d11ea23dc19c87930c6e0b3c4858ca0a33711c41a5813d078e1cba8b7c7f322dd4666200824506b9465e28691958c3e1c3c32c51938a6219ca8c7c105071d35be0878d6e83a305fc21e81d09adf1c6c6b7518d863e0904149518589be37da893c07314a2090c6ca901b06ba0d641678403224d3a3e0258e8ea30310243728910a24f01cc5288a23004a167426c91271a3545460398a51002a004c0088aa1107245444fb517782620e3a51cc33922c11cbe52e807314a20054009801122ee29944fd89030e5e28e45508a10a2ef0054009801122ed45f630b91718dbe18d28b7c2431bfe23d461f516583a612b28acc4d30eee1e52893ca1b004a0cf419d8c06a12f150c464502f9086285447e8a249f63041469b4cf3820a33ca79fc60311cd3a3e283854c945b0eb45164d9f87da1ba44884a5d94ba28b2670c6150cb9318e1de812919a52916109876e946b0c3c140414586220a02039d127002a004c0088a2500e600d40198ce10f5501ce0a28a55006600d43d48015002600443fe87ab00620fb41b58a1100e6285484b8a2507f624144fb407380e201cc406912710ed051601a80331d1e0054009801113f6459451a8a3d18c6008c1928a45118621f450a90970289291651a8a3d002a004c00889fb18c6008c1929165006200cc1f6836b1422101451290971489318e51a8a3d002a004c0088035006200cc3d5882f10ca28944878bfb07da0dac5184a35946a299400a80130022318c508803500661eac41791391271318e050803100660ee41b44a5d87220eb48ac4a598da62432524c2090ed1291652c887d118505867168160946b0054008801322dd1c564dc827084770be41768478814302845164145921e2892050c0150022004c38a89ff047628c40188033028a29441b583ed22e228d48be80a1147a288c50d802522ca11e423d831f0632099c1bb88f506fa1ee43db81c1230240bc2e4819f0b3e303238ac14514a2461452e803500660a363fe87a8828b028451e917d22e200540098011028a19d48c6847b18c6284c8c98a49231e11e414682c91446286c01289fb1b3e0c645228fb11e7e28a43588a4d03e246544c089750e2a16642cf873ca32b00540098011146a051433a917d014228f48b8918d08f60a3423c82c918c6284c8c79193149227ec18c8d9f148a3ec479f86150fe208ec50d802512da263402780e50c721e3c26c829704be256a79fc61522e228d40a2867522fa028451e8a231436009408881ed1d660df432e85c704be25f479f8ff8a32705140508a3d002a004c00886a90d4a282c0fc8a4ca31f45c451a8015002600440a2917d06860de4084811714521aa45384fb1802a004c00881450cea45f48b880a1147a07dc8a28a4d0d4a29c242cc3430c3623e2146c0150022004c6318a1322fa028451e9171146a05148c68479062e461452e902f04b60a344fd828704ce1e4c52a877510022854449890f0f9628942ad885911d5367e0a2823b1462028401880330d5e367a631d17d014228f48b8918d08f246143f7918f205e0bb47d88c6309ba1e643c8821b050e1dcc1398329138f26ec4e34fb1a31a45f40508a3d22e211e418f8a2c98c745f40508a3d22e2463423c918f205e0bb43f7847b230a288c0128fb1033e302c4e28c63065229141438fdaa05f28d400a8013002245f48b8823b1462331c4fb890f205d463e3f780a1147a45f48b88a35028a19d48c6847b08f208ec5118a1b004a0b248c7819f0b3e25d468d89b123260df41bb81c111ea0d0c1a0895b09a61e54123828f063215442a685bb12f9464e511918f0b3e00948be80a1147a45c40a28675231a11e4164847b033e302c4f989c50fde46141768c630652291414584df0aa2153439d91918b7617ea8c7d17d014228f48b881450cea463423c82c90fde46047d884dd0b3215441458a2c9f6300540098011231a46043f780a1147a45f48b8847b08f23ec46318a6ca30328d400a8013002245f48b8823b1462331c4fb8911205f46045124c63a05e00c4019823b14620da40a280a1147a0bb41e286ad18c607c4526502f828a028451e81f703e629343568a2898c700c4019823b14620da48c281450cea02845118a1b004a346c605897d134a2714194828b078a04f463181fd205e29227d8c7ef014228f48be9171146a051433a918d08f6288c50d802509be18f431a819b11ee186c30c8fb112ea0ddc10d895aa31b08ec5188031006644628c5c7450b7a17e28c4c4d11809461e26f8d0b11e618e28c2c0a1147a45c48be918507da11e41928a2ca30b08ec518803100660daa0a2ca650022004c00a8a35028a460e19f9160a30300c4019917f88420daa8b8c015002600448b84145802a) (ReplayFast.packedGroup 6 0x347434f80b3015e1d643b68093011e1ccc3568ab10cea2b4430f870d1ace2af432c85030d562b246838add0cb604143e88933071d42ae12d8ab5009635d2719cd0f159a347434f8ad1011e024c30f8d2b15d202cc05787590eda1ccc3558ac90d5a2ac4386867514d202c40518a2118da38cc32d8d070cb2195c562810b15ba140c1da889b1c1a23bc3e8890d121e1ff412d81a50dc62ad456c804b239538ce05880af00d601a46b3865b157a041422d8cd9120610d42554c6d816602c46364e098396196a6f9c4091bb31bcc4884dd7880e243c164847e9ba71bc426d86349a1f2bb46958ae90dbe343a4b7c31d12dd343e687893b15ca34ac6eb8ae89a8b1c7c3b44d0f9a562ba47048dd91c1247546878d1d0d622b2433a8d451ba62b743fe8ad909be354a6e9cd451c12343c68e86b11592475433a8d2b15d2374c6f94e099a561b7c5744df3816202cc476882f0c2a38cc56c88570f3a2b8462e8637122a03441a783ed1c11374e6878d1d0d622b248ea850d1a8a1f4c43d8dc10f6935168ea8d0f1a3a1ac456480b30162374c4774d0fa3f2343c38690aa9a1f351430a8ab10cfa359c32d8abd020a2bb45588d450cfa34ac57486df1a1e2ae466c8df2a417482c56251f99a562ba436f91f8a0ab101c82a520b927e2bb2904c84b121e0b1c46150038b96400a903c25306d547e68fc8ae512762bb2902c7f91987012c1d88cc2a3f3351430a8ab10cfa34ac57480a3144218dc31a8911121a037c267859d059e20bc421806715b227843d587a3046a1f4c55a8aed127e2b141d883251dee0a6c2728141096619726a2cab11a8a47e456c51fd908647628fccad123f21a543ac8ad11a562ba405980af0ed21a94564917d89be45f26a2c75915a202cc0578d450d4a1da48fcc71f15d935165648ab123fa47e46958ae90c2e1b7c34a86370c6a45ec48684cf09b6134416787a30f5635143e98235156a012c14b8227044a23e2901c3ed22f547e641791f8a4030fd448751ff920a2b028fecd0d156147ee2038478a3f334ac8ec8ae8a3ef16f42e588c0a3eb0c9423f51f38fee358a8f8c369019230ca8f7c0b513b147b61da847aa3d703b40b551e9859211e28f3cecf0a6d47960f6847aa3c703448bc51e190721e4a8edc61f23b5422684485f8a3bf27cc2fc51dd8dbe329a8edc6851a0d476636f890ca3af1ba46534dc7816602c441788391b8d344e05880af1a254756568871f2155474e36f8d7ca3a30fd46ae51cf8cf633828e6c3bb02e540e619d9038a39700cc14b51c9899e1e8a2b1c4cf0ac624328e3c17502e6032409d51c5876e012c0a751c3875a37fa8e0c2431ccd46fe2fc8742a37b0bf488851bb81f6192a733c79511ea0d62656c0b1015e399a0d4c44f077201d48dc81a9035e0fac2528905060232b41b251b987720d9a8dbc3f51685195647b8654a36b0e2c51a8388a36706dc63891b1803e04028d5c36906ca06d48d551af86ca107620e841f00f546b61b483650f4a1ea40da85b123570b9403d51a992ce283a8d3c90d122221241ff8d1aa34b16cc0dc807a9f4718947d151a3868a23e28d0c925233f193c3d0836aa33b182c3558766a3371a7c3355187909a25828b0cf8f0e7a1cfc2f4819d1819454655e8019002e006c530512783c204ca717cb8116da38bc5ab510f8d22461a879c0fb06cd439e30589470ee142ce016802b0f3141a63e487c70a3e09ec023502f90b20d044ad502780ce280c4284fe98f16440a505cab10032006c00b8a0a9f1b07dc375873e9dc321f459d4ea59c9e0ddc1bc826702222c0a727cbab207a2d822b0c56118e125be1918c0c80a3133c34d865303f204f4314873514d202cc05680a31442193c32380d10d7205340a98539021e042c30f870f0cb2392c6bc8c370a06166c36d84e30ad2276c4f087d313c625bc28b807300a130de25990688023004461b4e4d8022443a71ec011216538b600890e6995f004465748638022218a65ac011196938960088fe89b4b00447c640978022025a04ac0110129010e00880428133004404c404580220112665c0111dc1011e0088046955300445544ca18022393a43ac01110e9325e0088e4c98fb00447524c33802238f2607c01118f929960088cca94bb004464b4a55802230ca03dc01100f52946357816c949b0ed48134a3d908630f2518c2d5056928b63468636945306bc2554a2391f623fc2374a1b83660852508c3971b491cbe2de90f282c3138426c8c0e80e71dcc019803100de01ca050c65d0b8e196a018cc3d14fa00c2039cf4117e60a4c1648c0a80df09947f187b6806b043c32d81c5029900ce120803184723012017c8fb1431009611e833b06b10056088814c802703848b74011814200540098011004a19d40178a310e5e0eec0b0402f945a009433a80a1006a00c401780150026004401986910d2a1a3433d8a1314522934538812902da01bc52a85250ce21d542b3406f80e6294400a80130022009401986951452028433d8a7113f6090c017868d149a35fc51e91270c62406a019c011002a004c53680250cea38b2012ca6500220054009807314a20284397802514520eec50889fb04860ef451e8d1f22c1009653288fb004a28c40188033223201ba06ec9f300e3012c7e291910a9901be00a80130022289439780a1004a28c41dc807314a2))) (q (q (ReplayFast.packedGroup 6 0x29e45744e239c4634ac5748833237b48a45704e2394f21ce26e3c3f51521364e30f8d7386723172163c2cb058e0a4a32ac50300a22b644998ad514d202cc05680a3144219542868ac909f2159c3578ab11d66044438b837b06fa23d41a08343237a1eda028caed11f60142689c1050fd71a0469b415b816602b4082815b1ae619722f7c22f04b1014657689030126024404780511f961fac574884322722b02028c5ef12661fac45b895115d2210c0288ab1077e344a656c455195934b64998ad50da61ba45668c6981f6193a3f5cae515d22bb46348aed0bde24f456292011a7517be0288ab1016202bc6958ae90bde1fac69683bf1ce612ba696cd2d158935664998ad50cea1a343ac91bb159934b62f792012419344e0288ab112662b54487890d07da1ba48798acc8fd72ba42f78091011e024c7e587eb17f62b123f5caed012602440478fcb1a0a2ba455a85ef15da2a843f5890e820700740814d0d887225fa2f7caed1086371c57240518bde2b743b98aed1a562ba402887d70f2631a641c8dd4953b0fb48764937882a344a028caed120201420b3c47b08fe0bbc19440519a562ba4570816700a220e452c40519a562ba457088391a1a2a7457285ef15ba1dcc3c380b3015a024c49b8ac91ab2014463487d31a5a1e42028cd2b15d220e454e8ae50bde2b743b98aed127a2b143eb879100a2243249bcd2b15d22b8441c87871a1a17bc56e87730fb21e4426789369b1f1f5c61e4d2d899e479c2b34d0d95da23ec6868ae898d32bb43c380b3016223bc44a8c689a1b2b344998ad50dd2363c5764a9d9a562ba44218a799266349456a4051876a133c4998ad50da61ba45668ecf00a22b423f5cac107da344a2f7c93315aa1fac5648a9d159a1a3c686880114f214943e185ef15a2364c47b8abd0222489253ccae51c4629e22f7c7eb1592343455a83b70bde14943e18ad11b2634b455e4a79816602b42b3922914f146363748db2a16b00741168c329d233a4431a4e2395ca2bb42678d411ba9343654e87eb15922bb409e8787016602b4686889b114a2b945708a79244235026e1c0210a01343649980b3015a01b43e38cd10a3e1ad4280856e953b1fac56487590122023c049922915c234346c9827b156a1fc454e8fcb04861dd457680b3016242d43c98ae5105e226c40088ea953b2bb43c3808f00d235644ec8a9d01ea0e0c481818f019d356627589369a1b1fac56485ef15da2af41d1921f1b860dea4e5c33706f524de4e586468fd72bb447d87870a721fac405893315aa1a643f787eb15ca17d45748843118221ec3e385030a8e137c56684cf0eb248a453c86468fd72ad43f787eb15da24f456283b512662b540fc893715d21a642f7804b231a05440a98297016e090c6868d591b1f385c6ea4d5992662b540518a210dda1bbc4b2898f01d134364998ad50d3229a40518a2101be1ba46ac890c8fd702c40598aed113623b441787ef1a1a1e4c3c88d0b099e1fac5664d0d95da1dd46ea47eb8eb22bb4323890102cd17be576825b1b1e2b242f787d30fd6388c3e445ef9a1a2af41d1893315aa363c564869904b6489c3e88503156a097c131804b0a9e15342f485ef09a648b49158150a45b29a40518a21021a04245fa522b92662b5434c804b14d2028c51081f903de07d45f9808d181634fc4eb824102120d0c77b814f06f20b1c15f80b907c21122687c7791a1d46a68d48890a4532404576522795da363c564893315aa21ec44d88a515ca2b842fa91d190622302686cab50126024404791d1158a096c576845b070e0ee47e58d0d241a2bb45508d5ca3a3363c5648ab500962bb4686893315aa1a6412d81f902a204141c7843708ca11ec8e88ac09f6f03441f683669b1f096c6c78abd1b2734344998ad515da3444572869b1b263edc082838f086e116c56281f908fa0c9455a4d9395da344457280b3015a364a7dbc93315aa149469b8ad09b1f3edc576825b1a222b940888ad10a4a1f343e887d310f6229455a8ae11062363c6274fb795da0e8c12d8d1115ca24cc56a80b3015a3edc47b869b244a364e3e888a515c229e46c98d40a44b140c292865d15a14886267856e9f6f2bb412d8d1115ca1eb48789225159a48843f48fb715a214943e8887b114a2ad457082871062230a7dbc21b12662b543478a690146288430a8d7101421c5c4c08fb713760904139522595da344457289010eb22b8453c9223a1c23502910caed1a222b946ea8c4f8fd2313a688c89b1a21487e082811118d62b426cec7e91b3948761df90f2989723fc48c8c4aa437007c07f521985920b3c23f52178b3e16643a25215825e033a909c96b009d48369068ac0a4231dcc3db520d91fe4834574520f90721dd46b0879307da08d41b2520d92662b544828d2715c1482e1168258a157211c68d4d0f84361e4a60dc82f183524ce6958ae91a1e42ac56083f515da24cc48751f9833e11ea499cd2b15d224cc49d91d595ca472e4198dd4a157240c5764e338d5a36e268ec405066e0d5a40cc81906ad343e90589339a1e2b3468e869f15a21aac56486ad156202cc05787590eda1c3433a8a69014602440478a2101261ccc30f8e3315ca1fd46b3865b0cb2195c55e8105021e042c284893304b62ad41db804b052e42ac14c8ac5063633645f98fcb046e34fa499cd0f159a) (ReplayFast.packedGroup 6 0x4848f540a3811e01a456483a1076e2af455886a91b01023e0478ac50126014456c8069159202bc056815b0fa6200c3ff8ab515ca2b7457686550e722b3447d8ae901622af413380a315621aa41df8173195a04147718ac0814729e4425884912662b5437480a31f423624479877d1c09028e53c884b12662b543748a6901462884441888511721cf43a281c503ea222a32ac15b00a22b640348ac910062b9457687ff15ba2b4432a887d1ba919560478ac502b61f4c0288ad900d22b2457687ff15ba2ad453480a314423e8432a8acd01622af41338d890f7623d488d851306f60ddc0e5811113022ac422183bf195a2b02058c93315aa02c405783b908b636b42528d9f15d119560478ac502b61f4c0288ad900d22b2457687ff15ba2ad404884f911f62ba453c882f0f56094c1408655157a1d661dc845b070d195613386550f75056e576815b15a223ec5468ae88e731d640348ac900a23d3c56c415b811e2b140288ad900d22b2403587a302b6014456c808f158a01ac3d2825300d22b243d184ed13b2024439c8abd04fe312c56e8aed1202240c5708ac118c3185c8aa4c4b80d231845644739811e2b14097806d99b22bb2035c06b00da488469d887711f6312a059c0d106cd023e39c809300a22b640348ac914f220bc04787a3099e13e40598acc811f023c55e805115b201a45648803156a2b946e389371be935663748e409a7307e400a4d2d84b6331a546ca79105e01a4564805115b21e8c6e0815b89f22b32047c08f012724cc56a869b1ab22ac2047c05115b201a4564893315aa023c27c8d2b15d229e441787a310062ad45728325126e2b844828ac107ea32c45468d2d1561023e0478ae914f220bc566893315aa1ba40288ad901261e8c26780b392663f8c56a409380d22b240288ad910062b9449b8ae1196247fa047cacd00a22b640348ac901661f4c40187ff156a2b9456e832502b6185c04780931a7242c43d5415b905e34ec70188c281272b440288ad900d22b243ff8add156a200c572832501221e7c12982811b7a0eec8da815b012536f6568893315aa2ac435a8faf1b7a10dc8c7865c81270d9c1c383ed086e11e2047c617156a24cc56a847100a22b640348ac9012601b436a86370c6a03442678d3904a6023c28e84cd11fa161a69cc93315aa0da41b583bb07da2a34558408f8122023c4ec828111fe04bc1c788fb08d902ce566893315aa014456c8069159202cc0568d3915a2185c36a8635099e1e8c2b492211a76140c2928ab515ca2b8456e87f71b5534e6566893315aa38341dd8d389c1b2b3430a8069159202cc05780ad1c1a368c32c8d710a0604142b490b102d53836566893315aa34e655881f91a7137060288ad912662b5453c86e9105e47247204d5d803a094c6194d3992662b546d186d50e7d01a6576893315aa01a45628d2b15d2240c5608c6d8db232c255ccdd515ca24dc6ae4a9d83e234e249bc83314f101a65768d2b15d229e48ea8a9d1572014456c806920f213cc6958ae914f220bc4998ad515da29a405980b1014602440358a21127a23b44788c6d126e383443d8dc1112a1e7c56082b915ba2b8455a883f108241d43da921f1f42346c283825b180e08cc8f7507992662b546958ae90d2e01a42678acd1fc71ba44ae4d058db21cf254ec73912662b5453480b3016202bc0518a2114f220bc5768fe315ca24f46368d0511da383443d8dc1112a2b745708ab5108220fc7d087b5243e3a7c283850d04ce346c6038ad1157a116c7c084ab153a2ac27f1d1cb14f101a60288ad900d21e8c910806b00da34ec69588769c47012c1d8829a9b4724cc3878ad480d3014456c80690ffa388c5724d3b80a22b64417885f23cd01a60348ad115ba34ec5728cf1237934ee0348ad115ba14344998ad50cfe1f4c0288ad9116e488455a8d3b157a0e843d5823504ce29a451087b90f7623cc47a877b0efe400c7f1888d2236282269dd22100a22b64048808f0126368c57690791f961eac11a8d5d188234ea83cc7d300d22b4456e893315aa014456c922115da02443d5825305021c3c910850d12662b5433f80b3016241e432f887b020a23b4495838e9b472ad40288ad901220e441d683b315722b143d582531a7b0a0469e406980a22b647118ae50ffa2ad4910806907220eb41db83a115722ac455e8129244a1eac11691b480d3388c572922100a22b643fe8add156a1f4c048806915721eac12982811b46489455e826700a22b6491087ab04a6024c0369227020a048c4ec837b11ea0cfc3dc8ac10a0624142c384cca44f489c3bd91bca44f488405980b10f6e1ee443d850311da19cc4948aeca44b04a41dd838a9b47014456c92210f5608d4558804b052e099c55e8ab1009624cc56a86970eb214e46d18ac503f205440a9810501a20e3c32786bb244a19b26d1c3b91a7b0e1c22d8aec80d3388c572922100a22b643fe8d3d157a0d2c0348ab50a72014456c806b01261eac12b8021045a14c46d18129071e19cc912c93115d9368e566893315aa1a5c29c8ab10d7603840258da280d31d640288ad900d601a43d586470c9e095c3518eff803a03fa69ec05115b22b949108759066e34f456687ab1dfe193a69ec93315aa34ac57490011a7948860288ad9105e21948f3521f90f637043db520d986647c400e91b4a3cf)) (q (ReplayFast.packedGroup 6 0x4a4e29587d0a5231dc438e860ea51f0fbc1ee528d9c1e1a842e98ec2a5170c1447652899eb61e7c8f852879062398a50cc01700362862942d025063e0a6a7fec1f31ff94a0e0978672a503116404983b908ae34f41c5527f9152229c69e527d913a227c69e527b91de239c16f8332a4f326c44ba47c58e5204c43e28672a4ef0fb463c5275913624f449a52739066358a938c52b0a5a005c0234eaf84f600644578eaea4df06c41094a718036005c00c8a70a4db19cc29680a29d4709f404888af1d4549ae41988c2a4d309f47128672823f02dc08f526787e63c12932c57d0bc616a426652638fee2c7a8c8c54d2322154273bcd3d025e09dc73b8042a4c349840db90450201498692d810124bf01ec27d8646a4b701dc0d7925aa4bb10cc03b81b10372496e3078768986730cc080807504b137f61db8dfca4b31f2413e805ea4af32c45b0525585b60cd2929c5d10a5d39561998e54a4a31ab4822864aa49f094c1b4524d915e22c469e524b84aa46ac3d54f099e1219ca4c2c21b05e60b044c2524986060cd2923c3bd19a5491607b8366a4871ac491281291efe38ec6498092a4831b7c367523f884a108c03d498584e6261412441d78ee2075c3b3523d88ce48ee13e8386a4731fdc460523787c60f7c1a2834707fe0ff46025235864a3eba7acc7c91eb21f32919c8d50f4948c60298566833310e40cc522f87ea3a2a159c2b3003148b63e887c90ffe14ba915c27b1011238e471876aa453106420b807aa44f1ffc02f52218ae630326ccc3651b320daa90fcb1907662dd28f4c2cf23d140961659024a3ff47fc58e87e5178147fe3eb87f1163d46965e387f11649014602891a4a35701448d551af80a246ba8d6c051235939360288e4c9c7b014471e4caf80a232ba431c05110c532d60288cb49c4b0144712401980a2006200bc051002d006e028801a9e1301447844ca180a2328243ac05110e9394e0288e52992f014464b4c7d80a231f2607c051181d29960288a6494bb014452e4c3980a230e2617c051185d29560288a5480a701440294c2580a2309203dc05100f547be167840ea3d7200444e85230f95479e44d8d110f8e148c04951e18ee61f5c3c847038e961c0a6edc6851bb5004607d8010a3ab1dd48f043a7874e43b28e5c2e306d547260288ca110ed46f626588f506f545b65a68267176d06661ce8198a2bb1dac3b785ab0c1d1076028841c802301448798369002244561709111837210ca87fc0f721ef0efc1b350f58dd2385a86fc439033142c633586730d5204ca80cc05100364062576c05107161f3457687c8a10f19b483cc0c90265419628585e90a9d415e188827ea08f192c32786ab09fd411602886f50df201ea817c67f1a0d40b60288019002e006c4fb498b823603944c589948baf014427c900f0f461ea475e85b305c601ea265c267222905e62eb84cb0b0503666058d3f01b205e40635029825e0e3a7fac09b013e3f8e2978f95803e04d246fc76b11be1da27bdc1551e8306bc1094f3190662cea795c7fd0f913ca63ff87c89e4f14843354ef787462ca2770c3f522f526164c289ac9c5b0cfc61a4e1984ce09b41234e1384221dba0ccc3f5067e32c4900905d198e0f741ed859f033220cc68d823b0446415a706c6cf0d9207248ae4e0588be11747e54e03866212ba6fac25b242137763ba8d0a9bab3b4459d4dc780a223a447383310c12325c52e89249b8304b404a4dbd85a60cca6d8c0510eaa083c63e88ec818b03140c14dad84fa1f226d2c27904651f6628687d919ad368e595833f1651367e33b870f0e7936065b28243162135be5b5884316c935365968b2915e22cac1cd8439205134f602880171c5934ee3b98e129a572cf47708b3899f31b64666c6df173132b62e785a10c2132ae093866c9897014400c801b002e2892576c1df18492ba6188809095cb04c4336409180a20242570c0510e523c2400c801722a20114021838e95ab001456a453b91e614ea56ec3af19552b661ca8e18947b1f5451e4707907a3772381c70300ee1c1a56ac03b20892b460558f26959b185c8434ac99e723caa562c8f5205d00ce015803282c300ac0b04ac18fca362255ec03f22212ae619c90f6956b00f47a048ab867222aa558c0a7208d2a365298f9494fb0e9c8b6467d8cfa35ba53cc3a51ef529a643390de94631f6c53e4a2189763ca24ffc4c31e6127663fd8ef692b31f6c81649378cf63532397c0ab0e5d24ce01f90f4911722943e847398d3e424a161c4b521fd08a616182288cab0c247fa415b845e28c2058c56b0ba215ba057c0510032005c00d89fe815b014400c8017003629aa02fc05f0147014400b801b00322aa2049c0511999024600c8da4811f013c14d406b84ae1eaa034c6eb0c6d01460358d2b15d224cc56a8a79105e01a456686e90d1a014456c806d8f46133c4ae406980d22b240288cdf15b101ae03580691592014456c893310062b9403683531582256449b8db080db014456c80691592200c55c406b811e2ad403583b3158901ae0478ab5076e2ac41c8809300a22b640518ad11b4601ac1298cf9159a4194036406b815a023c55a83a1157a0e440348ac900a22b6404889d909da01ac3ff8d3c80db023c55a83a100da2af2035c05115b201ac3d140ad811e2ad41db8ab107422af41c880af015a) (ReplayFast.packedGroup 6 0x50961ce83a11625508e3428b74a843174c2f088eca83f0ccc476539b914624f49cd541d866e2b72a0dc5dd0bc21f42a0ccd4116f1505e19b8c5ca73b4e74592435f86be2602756c9471d5950562028e8aa8272f646048bd4a823105490e540f96f220e45be540d8c722e8aa05c6e9173d50265ce867b17554ca69948018a80f2df45a98bcb150a2c82a02cb6f17a22c9c5c18a8516b1500e5bd843916a14eee9dd8bcea29f453c2565401962e2a145a45389a7124edc6538b68a7ff329c50a53fd92222f729ead37927aa2caa9fdc1251a794fe6488890d1c7220cc9fbcb6b19622dfa9b2cbd717a22c9c5ca8b5926ca2eca9facb8107662c929f9cf7f241905661c38159071d4e8e9d1869d0d122e1a9f8c6ad23754fbe2ee8530a7db3d043b553eb960e20cc58240cd819a010a798cf3116794fa67f68b6ea7cf2db45b186e916bd33c66788b68a7cb1d5425553e381f2192a9f0c0f924a14f7e5a083a917054f7692883c499e32d745b38b6119e22daa9edcbab1ace2c0a982cb91160e2d549828e568593231c16488c0a7b34e045cb868915f54f5e1f083dd05ea0a929eac40516b5225644a8934a7a7323c51753d1878205aa9e7cb6116962dd421c8e4ea79b2d1c6838b50a7972e745cb8b99205e2e129e4cbb918122eda514c1b5145132ce5d18bb1167e32cc58453c79e722b4a9e2d279048d4efe9df8b48a65718e40d186349dd34cac58e4aa981463ba455453c3822e2af29a8d35116854f060648042a77f10e45b953bd878a2a629ddc6e9176d4ee61cb83af15e54ede5b58d1716794ed69bc890ea76744e459a53b1849e08cc16b836aa75f082487353ad87f60f829d5c66f0192332a9d4cbb1179e341c5c94e2b88722d5a6d1ce2b1b454e9e1c48387008609dc69e53a59a7a0e229d1cafd0d0a2be29d0c89f065e4c829cfcb4f16a63bec768539d84862cfa9cdc32f11d94dde5b68b2516ae2e041d0843926ed4e669ba89111c2e38e26a6cd4d16694e5e185830505cd4e565be883316fd4e4e5a3869716993f667ec8ba8a723077c69e538f96a620cc5aa45618c7e15829c6c3a118294e2e5d1861517614e2668b9387967a329c59d5385877e0d929bfc1b726fd4dce04e9372a7072d840888af4891b122c246876ea7031a5433d8afca6ff06e41b54e13927e384a9bec3bb06d14dee1fa8b7283b7076c0678094a6f30fec1fa8b2ca6ef2db45ab8bcf207a2c929bacb6519622de2945c31325154dce04f846ea6e32ef43408bb0a6730cc499c536f8c2a19ec31a536da64e24329b5c41d06d54da65eb8b9517b62f446788bb29b4348fc6d0536798ba2d9a9b2c77b222d4d8e33d8a6ca6c31a1433d8b848cf319e45d2535f8b46132427e4e4f9696393c58c535da47e0daa33ccb950cf22eca9adc83317594d668088a26a6af2da44198b6aa6ab2f5c4198bdaa6a72e7c5cb8b85173a33c45d05351a61a2d847598af4a51f0ce4947534f86a62dba53ecba516de2e0c5a08b0b067229f29a6c09f08d5445e1339116a697133c9924d819b022caa9a4c69f26854d1e1cb8356a68b0ee454c53438cda19ac69e812f0a4e011a9a0c3ed266d4cfe263852ea67b20e486d533b802e008a99cc94311d94cde760890ea66b2e3c3488b9ea6672a545925331846a1e52219c07700f210ca997c24f05cd4cb6331852ea6570c945bc53279d824c9c5e35329856208ca993cbd510622f62992cbc917ae35045ed532397924bf45eb5321928e23b298fd20117054c76234846700314c6e1b2836b07763d02939cb9f17422e7458b8ba316e621f49395319974218545d75317973e1dec5ce531597b22f545928b57179e4c4e43e877b158145b68b68b1aa62348fc987c3b906c94c365b0861516bd4bfe97f8b9aa617123424488eca61320e489853078f762e3c2868bac9dbf3b7c5825305979a14345c84e279c4e2f0c3bd8bc0a6072ecc5df8d59174940868108bbea6032f645ea8c4f178d4bfe3748bb4a5fb1dd43ca52fb97522ebc6a08baca5f32f645d88b93179e33c45ea4e43968e2d545a98b511c862d3297bc6e916ed4bd65ec8bd51a822f1a979c5a909f94bc65fb837682770764066813aa5df01dc03c8434a5db251c70952eb8fae4842974c443088a2fca973c1ef0e7e07340a852e584ca4b8e44487b6a5c31c8438e8a198032286286cc94721b14b7e2d485af0ee14b7622b84aca5b7129c25583bd04294b6627485690b42133296bc07b247e491296ac5af247d15663058558a5a71aac95e4a2183022882955c4cf25554b4613f87d0914b229466852cf8d4646ea966c66b0cda14b40938d3c889707dc0fc844aa59724d447d8950889b275c22652c981f6355a7a1c17b1e854b1e1d98f82a58b0c3c13f52bf8e524afa961ce0f18d61ca43938d3ca583055483c52bf8e4e024295ec7ff0bad4aee49a92a3071e1f149344ecd96122f647668bbca573012c27152b784fa0e3c81486691dd14ad61c287d0a567034488e52b1933a060a957c3bd07193c9e3508f26a55b119c234801a81ff193475e80fea5571b4c32352a9a53e40a4233892f24e21f42953c8ab16053c2600d85271e114a962958046a54704c49265029a53e0e3c814924d2526010a950c6950d222be294fc46922ed4a76202847aa53701540b6529983f22efa94bcae90f994a560988459071d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42cc0184ad1a1662b427ebd0ad1fad422e055908a954b1f945525289898e4a2229dc03f0a7539968598e64a4631d5491854f98faa53e2a28ca372a4d4ade05494508897009c225525b91624ada8dec1b724b52b863938ae09d1f099c8de4db18fce3a3a135c77f04d51d5e3ab8db0a51b148494652e58ef64b92921c3bb2485367e36a8d9e9b8f251c6e351e79002479aa16c77f28594ce64369338a75b0ce49d6557b8e3e41fa8e4c5b3239155e633f9196a0730eb481c4e2584fa3892a6ac94329a9547649e951caaef0ee424f532d8bba4cb2970c71f25c146ce32291b280a30b9402855759816346c5f9826b180d55ce4ea84e4aae3029c054847eaadf07c439f426b910a09ac3db556d91062fcaab5c88904de32daab4c0b927ad4f6e9ed8b50aacf23c4755860c9cf739ec5cb5565aaca1f9c3ef8b22aacb2e443f08b148c3b188c30e556384a646b2ab0c5af0f45557e1298c309a870cfc1cd8d4280270eac009555d8fb6475260ec8f7183a0d9aaadc5b30b5623c2a9bd53716d535b65d28bb31ada2c2aaacc87d17ad4cee00c933aaaaf4f0454c555589be2e52aa9c2db05ba0daaa87c0172a1d554619f8b449a8f08d46a3554f845a011285ed0bd163140f61cf903caa9b27c42fd554b803e04caaa4cb6d164a2e045428b56aa8f0b6c17084aaaa8b19ec5d05543867e3c6aaa0cd0b168d54fe088953d873e0deaa9dc77d12b553de07194f6aa7309543d55537979a2dfc5aa8a85164554d65d68c17160954ce5dc81f9160954c65d5887d175d4d3604e934ca05b3f2c0568d1f205952be2cd94aeaa5f0eec09a552d96424b1c5be45db8bbe176c2668098aa570b6415c5529934a07f276ac77b1da9549e55f840eaa4b0fbc1ab5523949e2b5c5e28b6516f206645a75375a6ea24344888d6f10860fd45bf552188ba117c625551f96d648045bf551d9146546e22e8934a77f4efca8ccb5f287e331c5a455179c9e2c641d08b4aaa2b3f2c1fd902caa27228c69e4aa58742099c19f8aa4aa232e8c33d8bb0aa1f006400d89fcaa1b20f4518550b8f720dcc47c530d96ce2d845ae930d1a0d542604e809f114211ac49a540b96f248045b250f5a7324f9c97f940b107248045b990f516ed541e58e8b79150a2d3aa82c20f0ed9540e1fd8fbea8db1174a36550196922e745b98a85162d53fe4fb8cb114d553f6091804288370fb420d835706722dbaa7dd34b0c8d53e6442921105da230a2dcc885117216e45f954f781b60582a7ac1c103f953ce47b916a9b8b0e742208dc4a9e31a6c34a8b98a9df2bec3468afea9db2cd434d8af0850b0c241188284a9d71b4ca6d54e9977a1a6c58454e786a21e5296ad2c929b64b5490e54e581ae031aa71cbcd17822f3c5ce93bb1b6553860d781b106cd537e57a8af719622c2205ec0bd01cd53766f886d30c91536e35791ba98ab3eac62a8c06a9b310f45f954d78a2213127e7c1e31f9d36c619788991b6148c63a882112461535643684298852249250ec01b1439534e914845109553ece7d988f8a9a3007408054cf87de0ea423c54cd96c20ce459954cb96c60ce459a54c9909e1e4ca63c2cb121d531605580a5159e14342a754c3a30e23cc6e954c186a218e2839c6f320e501360268550a97f2d9c6588b7aa97b2d746588b709a97019c60589f917e617e46a5532f855e4cbaa5dc0a7015211f280cc017203152e62dd87b4a96f181c2da54b584720a6aa59d1e90f2552c60fc869b242e1d142ca91e0a2d345a43b653a78772148428e92811d764e9aa57c59f0f2152b64178792a3f310248fc8910a95700fc01e87b8a9532adc1d690a6a3f70c7c8fd54a78b3a24326ecc40d1bb1512637694488bdf0b542f754a589c221343c854a383ee1d12a50c3b9070d527e4a3949d84221562a4dc60b0d4a1d9aa4cc9e109c5525e12191d4a92b2c746c48b4ea9271a7c3235491820a0542a47c10507154a869508afb0d3a2e12a46d2810711492e03c924aa9172d743488b5ea9130ecc1da8aeea90f2c845a98d89179552161d98b7ca9071bcc3788d1aa9030484021547f8efa1ed2a3ed139183631021bac6850a1a0dd4736547592ce27e4a3a547b87f60ce41ed54799302446e3bf911aa8ef0eb41db8af098b3099462c465f8d0a0edc025810f0cbe07140a854758a9a153c2ca85faa8e707cc606547196220e845a1546f9a2e2d02a36c8a3065e0c52a35cb930a1a2ec2a34c8a111d9519e4508934a8cb1474266546397aa36ac5ec5461877e4b5aa2fc6151bb5517600c801b002e29c43428a12a8b71a9c9765193803634f48c952af889e4abaa2cc4512861515e59283b716115156323864f01f61ae2a29c25526d551464be89c30655513e4dd8f78a85b08dc19d82610455509ea16868d284d5136868807aa897180c2465449909a24329e8c05527a14e9671d93a4a88f2c645d58bad169651161338cb6a887329c5d654418ebe12aaa1fcb1704ce2d22715ce2b16d950f63bd87b8a8770fd45b7543996ba2c545c68b47150a2dc2a1bcb6319622dda9c9cb8d0d222e7277ccef907424e4aa1ac5e1116550ce5a686e91691502ea058bb89bab37547688fbd164150c619784aa91c7238c3b4542f87422d22a16cb850d2e2e62a15cb591ace2c2aa14c1051ae1509e3488b889af72e3c5cf8bcb175a4cd46bd4be997d2) (ReplayFast.packedGroup 6 0x3ebab44c3af067a03541ac5687a3aa08f438387751c2e3584a57834d081a23e47d18974ad0b1ffc3d156838baa17843b74c0581760684602455fad021e8c04f83070abe239ab40c7a31d5623c42afc55f1f0956ce33681272b65395e3ef8e56938f086c17682c504e6271c193416182c218e28b9c61f22e51ef6281825b0f7959fe0e181c106f10a8e1518824acfb4b3c585567b96ea19ec5b95555974a55545e4533b80364ceab3cc323059a230a6e2d0550fba0e742408dc4acef133c9b75675907e21044ba4a158036005c00c8a14ace72c4c1db8af6ace30c6c4be4e49a3ee392446048c5906625bc4be888124d623143fa908a890321242404dc59be619ec30a89751b8a2b1447a85112c7d59be8458e14acdb2e7c33d8baca0270c94131901308f9362e6c58ba29b8b185433d8d490efa1dfc95680891b8959ae15083daacd321a4475566797462e846d98b9aaccb2e8c5cf8ca71741598e3fe87c6a9e3133c31e54efa9e253ba8a0c127228156c6ad88bb6acc32dac5b28b6d27ce36caad9c0172b65520e82e9483234d597e082945eacab2214b2a4895927a2252b27c23104fd32e65ea8cb917b14ffe00d93fea55b25d468d895b2c9e045c878404588d24ab400b8044acbb32c45a1565b896618e2b2cc2d5056d595e1918837118542b68568cbb118623048a3896eacab09bc9084f5391023d4ab08c1252c21338601f803b19c22a3ab29c8372ca30c84461564f92fa301c08b80a0ac9b133c9954985930a0f6ab25c33f1e9559263fa87f7162958be26d8c0ca19b4334b178bc4a19b1fdc8665605ac0a2f143f78b90a163007c858564796be1a345b1564596c62d3421c8b76ac0b1fa4b0250b18a3a42c2b21c33f226959065db87dd1775475e5db8bcd179e475c5e5563f8cba0dcc3dc515f8e2e457aa97c3872a5e0e3ab1ec3f11815023e192808ea7ff005c00c93fe8147226c0514e21807638826acc61511f21dfc8318d591ae110d625384ad245248fc17281b1086958ee3f78bc0ac73486418f8d2f05a158de99f8f8682cb12ac0b284a6ac6b09f4688563390ea379a853cab7214e2acab18d1e12a462f1ab17c7f1164558b60498c2521761f42b15cbc720362c92af9d5f316f5472e02891ca9d132ec45848b3f1d122d5a77bd3b91dee2bc2addc7ff2b7558a612987aa9a730e8c69c562783de3c12b12c59b0b2a1cf2b11cbd50eea2f1ab10c51f0999587e59e87e9166d5876402961b80a615a2b0ccb3b167a585e7458b3e8fb32d745b287d916c1585612a8fc695b72f345b38adb16a1584e47b83dcac230eec1c450c18d5a43026e8cbc1171637445d44e578a1a044472b90ef1cda23cc47b862311061ee460b844117ed524628185412921583e12887a4ac1b1f5c3f18b8aac1703ec1b65609875257eaadcd23f2b712b6e5298adb16f606645e74fef977a2db47f78b80ac0f2f1c59f9131164958163fa8b8aac072f643f48bc6ac0303ec0b555ff97b22c946b18b80a7674ecc5b155fd8fde1fc458a55fb880a0d5aafcc51f0ac957de0fc8b00842f085c0d781b30c9557d619f953d8222099ca9e4fef9fde2cfaaf9cb0317562d9c6a18b50abe314bcae74c3398662a62af7c82f0f464c9aaf6d4e1042d57ae45785290f8d57a66448018abcf20bc7e155e58bba17843e355e3860e0c0c3e455e1974a2f6c5eb8bc921522e52186c309061a1f2256ccbb316822d6456c8b0aabbf137c1218b14abbb2f6c5938e631791575e8ea95d6abb7154c3b455d98a5213327c1cb831f062c9a612d5cf012630943e455b380360064ad955d79fb62e3aaeacba5172a2d045938b0b00262f22ae9c7cd0f8e0c4445955d1a52e2aa2ae7c7cd15d21f1aae6c7c90bbe1f32ae5c5d10edd572691484a8ab8f1dec41055c58fc2358aae1c2dd11e157060108f86a9a70cb4a6955bf835e12baaded5bb0f46169c03d55bb8f520b8c3d155b984aa0daaad1c32f08ae568aadbca57153e2b7c60655b5949e2a5c56b8c0cab67011c02186729b172cfc5ab8337167e2d5c5848395872a362aad8cb6316ee2d345428b1aab5f23c44738307066556b65928013172556ae41c8b3aab5304c469e55a780ce278427255a58ada15ac2d486108c5718ac1ab5565aaca2f3458f87f917195246a48867287270e4c1cc8b0c9a530e4c6944045808601141c555a3895a129c0d88214ab43219c734487780ee01d443b559f80ea095452a559da6262bbaacdc41d235e0d9c12a80f700f544de3ef91369c37024469e8e1b22a1566621f831d08f9565e288947eab2b301c4ed9572ab272e3c3f38b20ab231bacac7c1f50e7d528ea518c0aab1b0c74461558b8a0615929e1c4af060a12a26acc1192785158e37485631ab1562619f8b4cab0f23e468c8c1ca5ef480497b890cab0b251c1978857113223a2ac1cbc910be2f5a71ace3511d1284e00b801b0032284aac0c87d173d55fe2d68610aafb1ac4103876a874b346c4ba8c071362036c1ab835b074a0922947c43d251d01a60718068a513211c1228c3c80631f6c01851a7a0ba469a1bac7e306e939de0988e7689931324944444b814e112a92dc46724b5471634e91c4aa4f1fec6fe50ff884a43fa920c617248106a620f81a8a5e30de408c811725e101ce3ed80729a973ce46a551619e72458256ac69d15a903667fb80d88063)) (q (ReplayFast.packedGroup 6 0x23ec6258903008b00bc80c801b0032005c4e689bf006e34f404889f7232629848e08c8714e2187c62b929d0dc61b9499d80ad07660fd451c952f086e011423c847b23f60eec18c8d1b141607b44be4a398036005c00c89f7015a0fd480c83b3139a26fc01b8fcb205a28e46ef8f7d046e317447c89930efa3d0c9eb533ba53a1b94371801b002e00644fb9019139a26fc01b8d3d012245d466c8a511f9654541de8a391efa31041ab8a0b11f225d411b80d52a754a7600d8017003227dc69e8d1729fe33647e551c19a7a006c00c8017143a360c63c94ff19b254528c9c01b002e00644fb802f0f5a406402389cd137e00dc69e83a104ce331c2228443211e29c46438c53232628746c18a130e1a31e41fe9160a11f0e841338cc70886111419f8c5728f22a921bac26707421f943db88f506f60ddc0e5877d0f763e841ba8111022e2af4603908f18b145d61c883a114a229828a9c90114293b1611e8fa311f138063868d788b271b3c2c9890c9bbf27344df8df1147210145fd86e50dc60d541668d1a9b23006c00c8017230533fe36a8936999707bc8b04c278032006c00b804701221f4c3ee87cd015d308662b87dd0c3e341c2868ddb0e363082528c45b071927ee07c820d02d901063028ec4805f006400b801b0cea332c4fd8019002e006c6138023267619d402380411a7a29c4a2e8ddf0cf61a245368a0b19fe3f2c0178211203205cc52883bd01a203e48a88d91066e15ac2b383590c0a08d4121807b2a1e1ffc7e380af2626285267fc01b0032005ca6d80fb0da61bdc3268c4b09f236cc4fe402f99fe45440568a710032006c00b867b14da377ca2e89fb184e008c33a8337005e27f4700909317fa312a700c0d106ae57ec8ba4cff815a29c43448a0b0032006c00b867b14da517461380230cea33fc1dd90191f9600bc4fe8243115a40b44828a14805f006c00c8017005e403c8a98c4a9b23133c27c91c113f933fe53886891416006400d80170cf629b44fd8675008234f4048817302e20e340f380fb086e3f2c23d929d22e927ee33a80190036005c02380411a7a0e444fd80ad07520ed47e58a0b0cde05c453880fb26c527ee00c801b002e27ec1c886750032006c00b8047008234f41db8a0b02e619bc1088dde984f19d400c801b002e309c536867b19fd309e33a80190036005c0238d3d184e19bcb7f4c27ae0219d400d8019002e309c6658dde984f19d400c801b002e011c0208c271b22332ca2e4d918c16159a613c6750032006c00b8c2714161a2467fcccb14e1309e0578cff099e19d400c801b002e011c0208d3d0da61bdc3228e01189605b4338901904225174056880313fa24441f684051f96309c80d4cff899e19d400d8019002e46ec7e58cff28ba200c4fe8d91203133fe00c801b002e011c69e8cfeae03006400d8017008e34f4b808a1328ba1a4434e8a6d19fe282a700c74d1c015c0633a80190036005c02380411a7a15b43058a1d1bbe1a346298a6ca67719d400c801b002e011c02087d32e0202bc3eb87e30fba4ceab80c0170122006400d80470fa61f3299dd33b2a1e284c2b5856d09f2182c536868d14395bfe00c801b002e011c020945d1bbe182c400856cadfb23ec50c48278c42209a61dc1e1187604d27ddc6a50a4a19c2610c11718421eec3dc88851f755bee0dc870aadf316a42d7876cadef1ab464656f594ca03f439c568fad1e2e92717ce2f16da0cfc5ab56f38a5619b4091c127024657a40214e3598de578c44f8e34ade319a40f095ceaddf5794ae781e10cdd41c641b9070addb037c31b56eba4aa129282bd0570f9949f66848ffb024e49f2b74c5af06d64dfc3228704adcf1d9c3b796e58366084ab71c0d101f618dc5d256e18aee221c40f56df89e6193c02887aaad3f1fc48ea569d8c2e45ec4868635059e06842ce8d1b12ca019c4c789e114065b7cb7080e5069e5a74b4f88f8adc3002c05d913509c95b7e30b86350b3a137c26888512d3a039405d80b911f2204c920569d8c6a1674608969d180d5b7600580b92482435cb6dc5c30af55b6614f83daac7b0fccb1e5533aa662df2b63cb77169a2bfc6a18b6298673bd45ee40c9953203246195433a8662d5aa1dd43b170544b6263912ca36f2d148db8b568a5f14bc929809f2d8d5b5e30f8617172d5b5677d8b56ada7331c9c1837cada33b645ee56cfa2f218e4b66cb9309be2f1ab65c6092b5d5b2626f87f30f215b1e44e927aa257147c89556c597021b7c5b942d1853a0b427f6cfed198d31beaf18c6ea25744acb3156c3813e0ccab60c41f07d5412609690490cd95afe38f8766ad7b172416456bb84ce142c44187baad7321f4b5bc90117a934765c18b4116b234745ee56b58cde19ac0f090790266192c00f86ff09fd42ae42290aaad67440c61f4e578d0e395ab58cb5917a2099c4e556af84aa01eab56c0212d5708b47ac56a990ca379ab53c5070a162fd2ac7c6db2b1d5a962598514acfb2efc34d967d20415a8e67c8bbd0daa2e8ab50c33718695a7e894878110a15a7687d833b1b9a2142b4dcd470c7151ce23c847b063251cab4cc1e10e595a5e28f84ed0ad139a603d8caf1cd15a565e4884317b55a4e51289fd0046360c6d95691890a0d9ab47c6e917b95a369e48bba9ad31b4c6b4568b977634dc5d752d98a3e4b627d7c3190876) (ReplayFast.packedGroup 6 0x321c33592a50a5a094c93087a900f2191430787690ece074c49f8212a9ff192c8e591c8a8f31e943d1825509f601eaa3ac0fd0df2192a775c67526764af47639239012a094cab187a909f63bac3e387c90a5a09ec13c80170c1e0f14390935d041219143b44eeb9dd650d445985df0cd548e601084f324715176583869517414ceea7793d9267619d4335871f284b2c2c34a8ba4a8335bbc33553ff8ffe4d8a9dac2e304b14d8eaf295cea6774f6429292a0a16742cc52752c1914e22a400b529d88a6005a91cd2a50f8e176cae952238ce619b429286ba9c53078c71451c191fe464e5e48b5916de2f5c5d980978c3e592a04ac095012d460e30f865c8133268c0ff40978132025c00b5175921a2f728a9cd4316dd45466928bbea18b5554981509f920a2dba84ed22908a612aa833c6df174940b644f889d002d40663b6876b0c161ada7e5ce3d0ce5398e2918ee69c2f0b4c19a4e0b91e6431269ecb61067e2d2a67ac3bb1efd2916b5f8c870e3e1be40988a4494c3191c32584f5139b03f403d4045808a2dfc4e68b7114c22d6c48288ff16fa2e044198ca71a4a33d436996c516ee2de4355922299eb2e044198ca71a4a1b4cb628b77184f1aac8074a61902624245a2833f079227345b8804516fe2b0c51d8b8320ba24045be93f91f121b4c36f96c50db21b943718b7700ce1aac4f0900f09c650624e6c04516fe27345a28ac3150628ec3fa8b8311f6240c4808b8116b62df419f883320ba4fe49da8d250da65b1437286e316ee4fc46058af714d621fc4408a6094d70cfc46088c30bd63a04530d2e9213a2fca022c04510272e0447d8b82808b01145be8901170501160228909184e2dd436996c50db22ddc88e8b830d3e24ec643871f0ed6074c9604045808a2d145618a8314762434420883f1706240c5ad833f11f23e243c188131e861b3a491c9872de619aa022c04516b604b64818b82808b23dc6138b75139a2d141e48b8311f624045c0861716e633d45b88045025a2ddc6438e0b1b2104b636c8d25273220bc6f34045984e2dd45c18cf516e2360c5bd892312022df447d8b8115862a0c51d892d1142228c493866b0cda0114530851d025a2ddc53582191a79360e44d8ffa99eb2e0c4808b7d11f62e046138b75168a2b0c5418a3b19ea10dc22284431b062dec44d8d9116ee1a5c36c8d2520ea31e4420883f22c2302c38892e89b2324ec38f89349b0733d421b8b830c2e2dcc4798c2716ea1f8c6c18d4f92761a7c38f866b1a9e24d26c1cb4519ea110c2228b8312022df447d8b8111e62b0c5418a3b16ee1a5c36c8d2520ea31e4420883f22c243e42658b1299eb2e0c47d8b810c2e2dcc4808b7d11ee309c5ba89cd168a2b0c5418a3b198e0de467a810516f6321c1368b771a7b3e8c36c891107fe59d46924cf59706226c30b8b7312022df447d8b8111ee309c5ba89cd168a331c1bc825b020a3cac6438b791a4e2dda613c9cd168a2b0c5418a3b0c3e2e0c481890116b62df419f88f91f1231743ba878316f62de444d87fd2cc6140c613865d022e34fc67a86590e324ba2613c6530cea1a14b3d92bd16e103fe2988ce9003e03fa554c8030bad29b63058a6c94e3427c0eb4a6d8e3e2984b5f876f01365b92530c60b12061a9438f95090cda1dbc0e9801694a308b413f4a259002226c637927a943304146434a1381f6282e3569092939b50945a24011a3764b242d78010937f34fc7fb965a9247187c30b8b750d422dca462c8130d91222e01d803d139629ea2d8c3bf084e12a2057c6810e7d02b63fc8d7519021532051c8bb08fd02462348016808f56045d040378b62191a01ac4df15f100be78395a48037388c4918fc4803307e434c8744802f006400d801700465bf45124023806a543c2e180af0036286400b8019008e57443ff8a13155221ec0518023184e02444458a15203200bc4e689bf006e34f441993ff2472243c0d28d830dbe165c2f58a6d20ce49ac6b18c8718160c6c0568a7117e6187c38d865b0232043c5308a0b077a294201aca190032005c00d80a30046309c02385c3015e02444458a1513ee406401789cd137e00dc69e87870eea20c445687931f9608d412082392dfa312cb498d271c2e35840d294af0dbe0fb468d897514da3e8c64388f914e20dac06880fb141600d446280ad19b236448a848c59ac2385c0d288311cc621fc46240a39432170c05180ae9c3703048e24ddf8de228e641f890c939f0d641aa81a1059e273a50ed6250c6927f602594748b872864022cd3d0036006400b85c313fa011430f861714e229b46438a1d11f6312c693915293ef406469e801b0032024400b83b322ea02b2022c01b0032005c2e189fd11f6312c80c80452aba454a022c01b0032005c2e189fd0ee623ec62588f9203225643f2802f139a26fc01b823913ee29b48c18e1b008927de36f9179294a18d426c878f180a245249cc87d2b89170e00c801b002e24e401790190032006c00b8a3914da185c4e689bf006e34f404886df22f245ec486863503420b3c2ce8c0b1bbe27dca7f929d22ea45441338cc7079e4ba492085c30d95377e00c801b002e28e4536802f20321f948bd917903421b7c48682cf137e273430b86350b3a25e45008d1b13d626744ba89df0f0e00dc1e48e1b1c1a12d456284e518ba2144b5d857a9473))) (q (q (ReplayFast.packedGroup 6 0x44457c574996962eac5b08b19150a2dd2ba3c25304651f863f08e14860b12bc18284a8a5ef4f9c90092f716e55a3eb478bbeae871e8461c864aae7f558c0788366ae1319b433986a50a6157e627695f8ad170844358876899271a946494a2d91ee28b298cd31908465c2298cc387094e0c0c92a83649357194cb4586af26322e8429c868108e204f4b9f8b5522be1c3c36a8d9f1bda24dc05791470b7617e40cd81fb135627e2ba0c3590c7230dc8054e418d02418c72080af0e7a30dc0fd85bb1346278c28b51bfa08646fa182c30524a95a2e2388b912e825d0cb458bd8ae8b0cdc11f8358ad171a0439a8653027a2b8c52d968b0e1e3e4436c8d250232396448880af059e3cb2ba1c8fb17b53a3e1d083751d1e132c08c88f311ea446c8018e9b13015d065aa973f877a1a0439a865317b6116c7a2968aae7b06740d280aeae771b64387861f0d023964488915f1f2202bc1fe8f2cae731dac3b887230c1d5cde07d937c850708b4141573588aa12a2b99cba117b22eec36c8ae31546296cb4e8c28a54b3aec95286691cc15cc60f18c2485d7276c4f0899312fa301c03382eb0e26189c826572f969a1c3c5a54a1b895e129c0ea8a1a9ebf2e0c5df8b271ebe2e52b96c52b0f8d10c60da82e106c610c2b17c31b2c5e3f12b95c09d04121c848ae57298a62174404e96e6a63b4c742968d14ae4f1b545d25291a5221daa910c57724413b261c483871d920074140475b8eb6380a1c6c6fb14b9057e0af838c9f3b09847ce57258c2e2e72b91c617162d5c8603c80750e0a5352b5ac66b0cde5ad4b8fc1e120f21932b8ec61f16955c6e30f8bb2ae33389c47c5717813a026c45a571596220ce458640cf819e02527ffcfff166d5a0622f84aa82572dbc19c8b40808704ac02152398c2e2e92453c311060623a22afd6810abe1e922edc131025204bc1c2827d04f6389400b80950bb61f1cb3184c924961334924857d247e01eca7084a48bb75c4c04a8017205a49343e088a70bb617848d6923909e219ac92a8255247e01ec35d820f09495c4e04a8017244e13b42ed57078422251c25755a38136568aad0c8032b41407e2d982e318fa21d443c4c3b88b60e1c61d95a5126a49d44508ae90502082411684ad2622483446b86f50ed930ee22d8cd9065e547496e903f094e1c7c3aa875103621d349cd8c3b10ea4ed48f84fb1865e11742564f1dae0e2c347d88b1106a62c6c80f8f1cae23244436583ed02ee0faa7d8d70716363c44789844f07222c341d78aef1efe2c643408fb1248d1276475849d11cd5c3e590883916395c2e47f8b24ae0f2c3478983911e220ebcb83893f164d0486252970900ea0b4c1f58e3b248e04840c6570795de0844b83970b095a12a4b85970d85ba5c269248386ae0f2bbc10892dd2e0e5c243569045066212bc256805108b2005c30194210edd5c2657782112e0e380c58b8aef04225c1c3698b0d164a5c24254844f1a2e2c42b85c45b164d5c261f6917b16495c1e10892dd1c76005c301876d0e462c9ab82c9250906508296ec32f25b9380e4908e03192d0c1e1838016ae0723ec59357018422250c1df8427095e43fc1988a65192e5bbab7fc2110d621dc2b7ec77f11f208943dc4035806a2beab79ce4508da1da404e860e9ad71bdc6b55267887610f41f89266a0af415c3e356278e7e589c39e56ef884e5b964a28924ab7f05ec1ee54f1a9e215a2aafc0212abd23762138a6511ba56fc1b3455f8abe5aee16d8332ad270ccc47555dd81ee5772b2dd4ef19ea2f7aafdc941192e56bc49286091c9938063698e00abbb0eec1b34e7b9cf61972078c0f1012931ee4388c7aaba723ec5d255d1992a56ba979c55325e5569639195a4ab9b5abc1b255c1895212bc1828334a80350045b955a58e4a005aac0c5dd03c2005a074c15102a602dc074554fab9a1f347ac933f2b812266010801d2a9e1f043d24897912e226400b5199a3320d64012835d067a100c88f5069803a339c83485df1165557635586a52dad54ee0ea81d3071d52e63ea8883297223023f6c787116e577459385bf0fda3852a97c0f90372192a8abd1571705545604e809f08d9006e19287f91c2a20bc00d550f8e52005aa82cbbf17062f6c2fa801881e703cc04a4395866e0e52a7fc5a7123253fc2c38589013e008414083871256113c48354ff9232169c2c38589013e008414083871256253210ad4e10429462630b869322f218d46e980df01ae4622930c9472a09497e0bc882c9eef1df47bb45c388be11742e15215890a49ba893c51f09d61592824cb070d122eba524c72114913f1e2958eeb8cd61c746d0c66f2de219aa118d33b0cea08c453487fd2b3e01ec95e94751d8d08c699d86751dd61ffc76393a328ea0b6403c8255046224147e384f3224e03d46d0904906d20f140c79214a24f0254157912685b3411492f423185b24cec77587ff27463b1c03c82550f5613cc118873926ba4dac1b4836b120e0f1416b8c87070608cc954423180f24cec763867501ea191404a912704620aa4930852d0c1e005c390866d286b074c3b452618cd61f4438f943485b319d499d8eeb0ffe4e8c3cd879d29fe191c07a91c90b660b648938095254a133433585d90b0d449e119827b0f8619bc893866a9dd74cec33a92bd1d8e4e8ca3a947910c653fc07a8eeb0e3e) (ReplayFast.packedGroup 6 0x56da4fbc841107256d2243d32727ea5e8c625970f07425b54a2b97a913ee33d4bd5932727ea121c71d83912476005c8168ca3070e09eca408e632f4a1a142949485084648fc905857d2da25e6cb9b96a30c3e5e9c7f884cc93ef312cb8783a12daa5ec49fa4487af52312cb8783a12daa4fd4a2b8391264e20bc4fb8cf5244a28d41168487244a33d451a822d250204a4bd9848306c95ece75594212eba201a4fbd45718965c3c1d096d527ea5ea41c88e3b1c4e4c9cbd597b32da224f422d8cd9070e187ca42842324165ed496e89f711425e6cb9b8cf92b0e5e9abdbc83917715ed666c815526f9521625484a702aa0cc4a4257b38722515c9fa8c4b2f525c3c1d096d50cf65e9cb9b90f30846482c1c397b188b65b42bd7c4f50c995eb635890e6af572eb441c8ba8af53312cb8783ad2b555e9e5cf883917355e965c788391715312e5928c4b075a2cfa625cb2518960e84b6a4c4ba7ea4c9c62597a3927a5b42625cc4b2da15a6622b8459002d4a069408cf498974c9c1c8945727ea20bc22d8cd91c760e1c67a81051762312c04f88a12f362ef49b88d3698972ba462589351f624e6c3aa9698a90b482c1b653f5a7ea5c3ca4283b316f15216b878839290956aead58b36a8af515cb8783b72f432c1441c8b00af3f251c91f84a9094e083cbcec33100f55e6ead289349d5324f444d8ea911cd5e66400860111cd5e5e44d87fd1f8624f4bcacf2b114e29420ecd79503b20072bcac0cd03b2007a66dc93f19b55e4e3a486470aa64cfabc8c69f0a5a19aab40c2092d015e3e976978da736569254ec73d0e7e166454e54a3910622e4a5185b8af1734dc5b057898b5e13fabc3caed070d4d1e5958b431b464d1abc2c6a717dd5e0e3428b60869b1dcc47c8a3d069a243a319c78d0c65579e11a95e6af030c141b6413583be04d2bbfce25071d5df62d48e70aef71fe470a4f69845a095a056c3b1009602b47b49204837f06fc5b6577996ba55e45b0577791ea1ec41bd53ed8c1e02742e993ec9f6708f47d990faaeeb08441de84acaee719ec5b05771a0063922bb6c5f512e223248fb82f112f95dae30b8de8837f28dc30b86d50c6e24440d08635121a167455f82cf1a36267436580b9030606fc39f57678c2e1b2c36496dd030602242bd57658d3e1daabb0c77518015d7e39081271f755c4e30f8f4aadc31bccb7654a78da635f2200c6f1294e4dba122c847080209148818c00adb339d45b54e9189be3a42b4ed69d22f1596e19e80db06b13ece47988f71f6559564de8272ac5f218ca3c53f381f232bc3d184fb09e64fcc03d5591a8f203f43258701120d55d635085d686bf208c412888110fe0d7aa7fc93f2dfd534e19f895b1a7e260497496d8a97b14943528eeaa973095427b9460a8e7424c37b80f9191a32bc16c93f3ac1e03ba9e6c04325ef061406752bf8d5a192c64680ee9ce3183c2e88e70a5131bd4822874b0e9a534a941cbbd0bea2f62809c6932c5d0e661cc9012a3af52acaba51d1876251ca6acc67b1ab130863428c20a25b242497b50f5921243d288dc8f52235176eab285daa257194c9e650838ee652e2602c02918093fb6010912a9d770dbc7f64e77804244b269cc7e923a1330e3489082995b1decb7047d58d2e33b2341c6831a711a3e3479590831b1f5494440f58faa595204ac0f5012906260c48094830b061404a418b83160252097c12f012903ae075809481df03bc04a40ed81da025205ac0b50129007e00f818c803b00740c64133803a04ca09ac01d026904de00e81368bb72c7c5818b8d179a330c5bd456b97b25db459241019fe6357412d81010e3e1ca439392bf042a024c91e830327e60e2475d8053046a1994334809511f624a44818901095a596c8eb84ed0ad6159c26688031959040612d8ff30bb64a0c11a9713071204c400b8ae9247a0c0c481893511f6240408092a11cee24f449d91d7ad46537ca0991d7163e549c5c65413964a549c5c951d7a3ae2c5cb918b210ef6561a8ebd527297939de7f98389120223ec0988e76a24b0ec48924e77aaca39dc49f82150d765a8c252866b2cca0fb428191d71222518a73bd76b2eca5d8458441018bb65c4c1c4813115d224d475d890111f6005c91e8ff31aba025412d851d1cee13b435284cd2d4653fc2c387a300ee56843e9810106ce0fb4b3291d71222504ab89c46901254a0e8f8920d071211a493445db9fe6357404e809f0bb6148494197130501176e04f809d04b63fcc6ae975f020a04bc8f88095046a2404293828111f6240c92695eb2cc61f4c2ed976701a20d9c1f6976baed65d96bb2976f97b22c945c0976d99862e4abb2d3f92d8a5da4a4482932a4e5d92bb5cafb22f62c22bb3d76327f25b14a44976905265d9c1928b06aed31b7c58b576785264714bb2c32517215d8e5848b25238a2e4abb0d3f92d8a0fd436f8b5eaebf3fcc04e8d5d24d246d27f9ccf50252489422d846908ce11947848093257e5d74934828104a6493cab1922b11f60d9407b887508663fcabaec5210d5219c2badcc5d17a55d662f281e70ed155be36a956ea107185c84152918df244740d79290aeaf185c36e85950c695d5642f890117b91f3e07c86f90f9d5d4e38d81191ae15d465de870f17615d3e10790b6ae9b23cc6c4574b977a2e040fc8b08a79b4f6c9e6865b1a0e)) (q (ReplayFast.packedGroup 6 0x4a0436c8ec1127a227c3868e3d0bca174c2e18e9d2f56382c197891107da1d0274ec70d0d021cf271ec70d00464a0436c8ec1032a389c64c8491105e4e6c70597ab0cff2444167867e9c171c9ca87467f8d02187c32d973d015e40d447c86cb0382030468d83d32561008e760882f0cfe008c305978d1db1008e33f97a500465e8434e89092da237be386889f0e3e37bcbd5467f9d82251c44f81951c4e20bc76c951d0cfe5e94b068e0b08ca005c2e182092d0224d41f6887b122245ec5ff86d32f4e5d94bd54e0b913e19fcb06890900465e84bd28ec11db254744a381951c4e0c5cb87848700960a6412d82672daa116c49a97b9071e21ec00b813117fe5eaa33fc9091db2008cbd08ec1128e11c444f81951c4e3264248882f0c1647fcb8784871d3a0c5c1988e0b2f4e1a548bd86df0c2e38f46be88f92b5619fcb6a8267067e0a6405291ee9d3b54744a38465002e08248b496809c7b3b0470597a701be45e2705d0452339260e3728e9c913f06544c140239d82251c1088e0b2f4e227ca4e89f721820cc43698023032a3b044178807122223a4bdb83ed062612aa011ce0b2f4e3b044a3889f21821ab497686030da627dc198951d00463464b40489f9d82251c0ca882f1db25694197889e9c5343448224e0b827a3b0441789091a0a182c358978f2da13416bd28691032a389c64c917b0dbe185c8bc88f90c6a068405d834f09be03945e18ad7131a59d24fbd0452181227e9cd88a30c16201c47448178d3e03fc33544658c0651a20cac90908ca5b540ca940f2da2240c5708439032a205c48496d108ca5b54a079281113e240c570839d19321244a5d91e9181626949cc890b0dbe343423d97a7020a53d40888c872f55227e1ce91f8902f5ecc0ca8e3c8eab5b44111c6d9269106564848ec11c52088c4848ec1032a4a04b6884c18e4a5ea20cac223032a3b04417890909825b4449e97a911ce1c3436c8f6a84470654760882f1212088cb6844c19d821a0434b97ab1ff65e92111c93d1d52515a0cac2231d82242440097a50eaa11c423296d50982005c40b96d1113624f493a89032f361ca457092812f562f9479c8194902f242411188171d81130648482231d82130440bc70d27e91306260928112123b0440097a50d2e1b6481a822308e21194b6a96d124ea240c3938ae12f56065624c81952e7620e452b44c19d82227448482230eaa251cbcd96d084472424bd884372e1e2424243875508ca5b54570833f102e088c66382632da22f0c42784370922117c01185b72b6e0ffcadf42239786213c52b8ae1086e2424b6a849102fe022419f83dd07c6331c1bc890b07fe088c08981cd0d9a1b2c2608a66902f2424b6a8ae1067e10dc24896d108be008c2db889f02fe0de41ee83e3039a242c40b86cc913f20e456b8a4f152e210419f8f89198e098c12f89f71e860ffc1ee475592121d5422e96d08eab2424b688ec1065e227c40097a51212121c3e984652daa20bc49e927512064e6c38685e51a0a36443aa86092f5612ac342861f07da48fcad58da311f2382c7f4910304424f4c1ab90a70cae196432d8bc316ca02dc284811929a5341694086971a092b865b4883916c9119648484652da11246426883f178511967c7845b281e24242338469002e124457097ab0d0a16dc23284370c3e5c3c2438f9b27321c6c485865b038211ea7c7c49115c25eac484868529e21c3430f948512065c3c24387fb0cae1964848865b0a06041400187d12082096cad29281278e1b6472c8f8f27321b2c39e8ca320121504ad5900b052d53c6a428ec1126a49d4481893b250238f636c939895c3521476089091c7a5b446c892810db22b8493a934992064e62570c36f24b62b827cdd40f273247e4485859f2f7538f671e852d12123e6ca7880229f37242423396d09c7b521471e92b52f7938f6a428f9b250238f433990410e3a1c840114e3da90a5c3c24889091f364a042438d152f0a5e8434e87fb2f46503c0258105026205443e8904104b638f414c934908ee45ecbd34f9baf46503c4849485090e5c3c248836f0d2e5b447cd867320822b827cdc10502523e6cbd057a3a90a34542488ec112125efc0828129025e5e84b9687d10fa65c3c243825b07060e14025869d0532054418b81e72f4612b2bdfd4852f7b19cc48490412f7a005c39496d0af7b19cc48487272da11ba644e8e6289235e9424886e8af7711e418c8c4aa9e311a4b6844918a065e9424897ab29e237b494054f19d82182c4848801105e5214473893b2da152164848ec11c53226cb6846e99d822004bdd87c689233b04400852519ce12440989484892324244178ec1092220042928feb00a65e8463586730cde5e9c38686750d4a4a043748d79281e328c39e95ab0bca0384a784491900214946738e29205a1f2c13e8385012649a47e597990c021c9c4a6849111d55eee44d8ed8af733b0448488a12da158eeb06963aa8d324f4a3457b791d23aac45a4983978220e45e5467f877230ea0cacbc310822b5c52786d90cfe34dc30f80af038241bc48886cb133a260c804819502360fd4b9d57b58662411279fc947205a3cfca2b57b392125ec648196d0af53117c93a5485a05a5cb40975457a05a008c19788e8a7eb49d4b684dcd86823732091c52b0a5a048a940d7b71769312e4fb8bc3109e) (ReplayFast.packedGroup 6 0x4fee91d93fb07115e8e0ce81a102a551bea378b6eaf430b840da807aaf1b2c1c5bf8b551a862ebabb2c6df173d5cf6302973b89ee15bab87cdc125ed5c362d58566ad370ccc03c925eac1b03ec65a4ced977e33b45ed55cb83f20ec40a855ab8c1256aaadfc209213956ae37a81d6aadb01e42d995ae97eb2f6c4b88bbe821f043c0858bf4aad32ec46d98ba8aa7f2ecca9f8b58aa1f185c62e55058ff20c844258954a9e35a6c3ca54c581de05b20e8c10f03a152165e08bc310fa2f12a2bd173168d503e0828cd8a7eb55645e853c7979e2f6443e8bd4a72308d49875349aa0a2e52982c9371765408e205902322054ac622d83bd04225dd4b8684a8a54f109c94bc30506c932d61b48255196a0d9a94ac0e7001255a2877c505097243bc0a0854ca4331c6438d8980a3db15ec3644dbd861a36f44754701994210b43804cf3a38a33cca93470199420954380836aa31313cc3d54701994209543808caf0c8a1eaa09fc69b0e1e34dc09f80aea2d3211c60045e78e221b5c2f3873c80d701e4437806a9a133424354852520761ffc093866b0bc24a5a844c90327a935364818b2a87272d045948b2d07262bc481a8b3f21122ccc4818b2b1a9a4f54686917b020a429e6438b30a113350c5958903168140d647d8b409f370ab44164f8fa4363bfc9d54f6b8e3e19acae5915c9ecf2214ab64f3980f641143b385a90c8d3b6e18993909db3210c9004ec18412005a64acc950c1d38f69828bae9ba32ce464cd2a71739312e2638f8695cb3d9caa7489f9b5a5e6a3aac3fd12291d0619f8eb4866b082425484ad08460cd2248cb8f160a444c5a941958dbe462200cc0190046503c44f81951c4e32642488ec1116e2424572970f090e47fca558e3d0eaa1d04bd386df0c2e1a548bd8cb10c6a18dc47c82cf1a36019c4ce8a0513c2383425a8c0509ca087c7d0883900de171444647418eaa04f448496d100325e940118ec10e8219d434d868925025eac305893b148a29b23a0c75512122b94b6880192f4a227c2488ec11ba24a04305893b0d561d0436987672d7e5694bd582e918ae312c609c61f0e36043c32d475595ca38f40ca8e27113e47fca5580192f4a326476088b72f42304c74e97a70d5e1d5274ec6df2d3938f6248807d00fe02046254c139212008cb68867518261d564848023281e121cb6880192f4a3b0441787552502182c49d8e9d2b5610146f886d30ece1dc4ad281e7114638f423f4e9d9d3a1b4c8dd4e9d81f62424b688ec10eaa4a0449d80192f4a182c0ca91ff090e5c3c44f8e27105e24441f6836b11ae08d4b6a8d8904ce21ec1498e3d862e23b23aac90900461d526f7ce0b1e4e450400b4dd18db2008ca078d790e261b645728023281e006464c84911d8222dc1da81f91af21c44625807f0e8a48648444c13af4e1b7c9a44ae580464604a074ae18dde24420b8c0ed290205c22efc71d1e4d17363908ae48447177c45a40199db2006429c81952c76008ca07889f1c4e12447608223250224ec2e697ab0d0a143447c94c517fe319c6828ddb1a0e37bc43d950b01821c6c49a8c4b1c4210dc20481f323d9173611192810032065471385cd027a23e438f8ec112762424011890315c24e6419f86d30dbe5b54bd3869f190e192c3b581311e81173611192810032065448497a12af65b544818ae1067e5c62111c0230445006629c81952c76008ca07889f1c4e124460985cd0cea185cbd3869f0d464a04bd086d9003235e438883b503f224443868713081252446258d058f720bec3da4c138c3e5eaa2e6c74112161b4c47b89090046503c2488ec12f662b84b6886e50d7a1b6436086c325020f7438f893b086e10ec21e866b0ece364462585030bca21ec2e648d7877643ca3a0c90900465ec49cc43a380ee18242d781d680473b0401192810e820e8cbd088d70e1a304c43d8ed9127a341449a86d92f4e11544888ae107da0fec90e95aa9827235c38683a3032a389c44f87412c1a5e945ff87b52f56140cbd08d052f4e1a8c33548d787465e8444f87412c1a06547138ec11db238f446b8d05107221ec45197a71ba21ed470586a31b91235e3a0802325025e9434b81951d8220bc49e86d90e7a179466543a392125b4401187412f4a227cb0692810d2e242446b88391826213c0ca8e2719321244760893d0cfe5eac71e870d0e26240c57090751d3a56dc4508935086e116cb6a83a31d5309bc6634e3d892232640ca8e2700464a0444f87412c1a5e9434b867f2f563b6c760893d105e1cf42f28e3d1d3a2284665c80711cd304e940889f032a389c28585e90f6a172c76d873c91af0654713889f0e82583401192812f4a1a5ca558c991786210436c89111826235c044871122c1304e5e1889f0e825834972970e91af2f0c44f87412c1a008c94097a50d2e1b644888841032a389ca558c9911ae332c39f48d79212008c94096d109221c4c4818c4b20ea2b823a0c9092da2008c94081951c4e326424887412f5619fe38786d90cfd1d064178ec1032a24f446b91ff0e82240c570802325021b647138d172b563a7445094691e4e148449a97a71826122430b95869d3b3b04a8e893d113e065471389090b86005c49a887b0f6e096c94a96d51b125c3a46bcec10e82547401192810db224f444f86010b86005c49a88d71856346450f47418046)))) (q (q (q (ReplayFast.packedGroup 6 0x1cf20f5cbdb0fd21e1c0fd801b177e30043c88235099e0b440f585e50bea2e5436d910b1682109c9c28b0b03ea1cfc1938f0f0d420bc2193cbdb0fd22efc00d81fb084e4e1458581f50e7e1c343c38ba501be18dcb6b832706ca0e440a6961d020a488a193c5030a4a0d941dc8eca85e3014c2b3856f0a4a20120f5cbdb0db61fa446088c905e20184600823508e22bac5318aab0e8a1cf40fa81eb23ee2c2c0468bf313920c9c89882391682109c1df836d01f65b8c7fb8ba485a32f6c3f48c01046a1e4400d8471177e2bac5318aab05a201942c6859b09ae16547e096250e8a23248fb81c505e22ac44c0808d13920c9c8988239076e0a1c5a0895b26222d641a1810906f50b465ed8c0122162f6c3f48c01046a1e443c381fb00362efc5a0842705a24c3c5ac8475096212dc26984b306d62e5490e809516163b2c3178d31176518be7078c6b03c204ca23ac235084e4c3c5ac86290fd22bac5318aab08ea0e441df8b27161609040198975068604244ef837b09c60a1c4aa4475846a31da168c1fb00362f6c60082d104822c9a168c7e90f222e9426c8b41084e300411a8aeb14c62aac4ba82d111f2186c0198b2685a3298c5558ac506ca0ee45ac41fb97ba2f6c0fd884322a107ee5ee8bdb179211d49aa81fb05a220bc6198f1517a213e43d58bdd0d1e1a847678ebd0e1201e4317825308ed1a3e6198bdd177e298c5d98f0f2e36408472c86cb109620cc424867f0efa1dfc8048a6688ef1a849648ecf0c9a3af4029809500f61474b8642d183f62f245ee847517b6212c424882f177e2bac5318aab174a5a3c34684771c021a3c3ff8bd124724ff48bc87130c6a06844ba8c0b13be3d9c168468f977e2e94346882f0f46133c4074477977e2f6c23a8ba52d1e2f749aa81fb0d1a212c424882f15d6298c39e873f117a22e40f38477168226d4585868f12ea277c40782d18a722f2426795732d0a12e425982d0936b006c23a8bbf174a1a34b478bc9105e25241df89b5099e1eac18283ed27f926d65d2880fa47218d223bc34b0c5d0b463da8bd083f72efc5ca869717b617d43fa801b08ea2f7423b84cf0aa2212c424847115d6298c9fe890b1b4e1d140e2819d12ca26a416881fa8c5f2414a37447797ba212c424882f18662efc5ca85f50d2e1fd45e48bdd08e22bac5318da70e8a0714488819d12ea25944ef89a903f611dc5d287f515d6298c55587ab046a2c9c02589d90a9e171c809447794c618a475082d180962c9a00dc01b05a211d68a88bdc85a30b445ca801b17ba2e0c5ed8bbf10862f2423a86750d361a348108b0b174a13e480792c90da637c45a0447597ba210c4258849172a2e0c23a968f174a2f745c18aeb14c648e4488863507ea102468d897522f226744ef8e0d096a139223acbdd10862f244258849105e2efc5758a63155613e478a8cdf0f562f4459387d3046a0ecc1928c331222102414994a304ca441c2f68f050e262a72168c01b17062f6c5df853905a22f2423a882f08ee2d0440787ab18664ff42678da726920fb43178f0f16162e94b7492ce901f2efc3fa8b83046a2c9c1d9832522ae0a4c17d8bdd109620cc4248bbf0d2e2bac5318aab1866369ca5187130e2246a223bcbdd080a4ff223acbbf003634945ee42d1977e1a5c00d8bdb0fea2f7429c8787170617d44218bf51ec2255418e832305a2555426e84cf15d6298c5558bfb121e36cc5a08475034a11dc3698d1b19da5154327976d259203440e6814d16150b4642187f51a82151c3c88d3b0f3217243bc889117f6091c4da8a0e80372efc1688b9517b6253c47f97a700361fd447e8bd710623d7a00dcb6f17062f2447e8bd7185a2f242fa869715d6298c5558b271ec220d441b91070036203c4088b0b18d22e94b9392390c5e23e436784d1068a3d0a634c70118d130b6267862f174a1c0427d8e4d127324948d080fd195d18be36a976a85a35e9c47f8b6f1706253c5ed8bbf14c62aac29c862f179223f45eb8c2d174a5c9c91c868d197a24e438281932ade3fc45e88bc905a220bcb42556f8d1a1f743bd95590c6a23e43da8345068e12ccaca42d18d1a2f245318aab17a22c9c3ff87f7064a1ea411a8d631c2a53644408f0507e20b4249cce4d179230b45d288fd17ae2e0c492882f127238063fb8b26927318dc068836706d60e4411a8b27064a24e46b1829317a221ec12d8f28997b1a345eb8bc90a72298c555858d10de13dcb428bd127ea1f743bd87b50c6a23e42598345068e3cba616c4f90e02193c07e8caf197a2492317d7a7170618bc47e8ba50f0e2efc99284cf185a1a6c81092c9161530b63c39325099e2f5c5d28bdb0fd214e45df87ed185a1eb47008bb31e1e37b4b128c371daf145c7ba84e29c034b247678e0f1c022c2a616cbd70eea2f6c4188aeb14c62aac5e893f51dae32dca7c8fc1185a595c46184b50586343c175462f97b623fc5b797a7177e1a3436a86170c6a18dc3178f3ca9b31c4cab74f838a2a17042e386c89a731de48d147ed8bda21fc69c462f89b220c43f487750f2608d45c18aeb14c62aac068862f1e960d141a3836b06d234fc1f683911f065e943f694d8af4f23fc9a757a5863a08ec21d888113a30a7c17f441192ca25d44d0895b096a3832047c97912ea27444b6808f0821299e39e85ed14ce1b229fecc3327f9) (ReplayFast.packedGroup 6 0x68c3169026991f31e45df4c778df22952533c4cf0c91225635590e690a338943e4456182d605bc358805486b70fec44a42f595420fec19c913912223a2c890859f10a218a437282f51c3a0d6c014896512f2263c4e0856085eb0fec0a48e8b2242244489c859f15421b94015897913820bd40c086c3136625944c788510c52210c19c834b11f2299c1a98aab064e2f243fb900d06ae12fc25b80d1252a28d46fc8b9490a30fec0a48819a2f62e922b0c3af252905261fd8561122205241d58e8b12025d921d5d17b1741052619c8561103231dc64783fb12223a5455091390b3e31041668067140625d40a48aa316fe18b465e885082930fec40c891119da31dc74a8aa10672323c89c859f18820b343148979138226cc4b2898f06ae03447458843252a0bd436183ab11f21a740a48a6723ea3b1217ac3fb06720f749d682f5219d0eae40c913918ee310416683fb12223a5419c8c8f0b3e2a844b2898f12f227041ab86291d164a5442189b300ce278436188f914ce088468b8f4309ce00e41d54d1787f633b440c8c772272310416689111d2a0ce4647859f154225944c7897913820d5c3148e8b252a43b468b89b314ce1fdc4218c0b137203443be84b71bee3b140cc83251ec611fc21d81471ef13b165bc8a3516e1345e40c913918ee310416683fb12223a542cf8aa10672323c4bc89b314ce00fc25f900c98ef0d2c7894a2d927e22c449688af002e08243b696f90c1d20664808ced145a56941fd83390ac220643a3835701a23104647893f15422f4c54f933722722444890859f0da63a54bb28d1712ea28d486090ed1d8a44745c793a311f22eb43fa822121de256a516c3fb067233b42b088190e8e0d5c0688c41191e2a84174890117a62a7c99b9139122244848bd859f0da63a54bb2896512f225d451a898f13823b1488e8b8f219e4a5447c8bad0d0a0f841108c771e86012c25f84b71459345e369976521822c1240cc56107f63a2c40c83ad164520662b083fb1d162a8c52d8c410c5b2a841fd913912221b9468b96748ac32a841fd833922722444417862d0ac21d1c6478c411d2a59d440c8d1722f62a2a40ccced227220bc31685610e8e44e442083fb1ac22444369859f15420ce46478c4106ae3a5440c80d12cea133c7c4864b136219d43568d17000e00e453783ab0491345e2cf8aa107f60ce468b8ec511f13dee7d895a48c5b3dec31683fb122244e42cf8ced127622dc55083390752347c47c8c8f06ae3a548118fe9044225d4813880d18ba1e0440a801907b60f8421b84390172256c54d8a7b11361ff444f4f7b8c5a0fec48891390b3e2a8419c8a3b150623e468b890116f9345e3c188411a2d18b61fd89110da633b449d8909067218b4b62861f0d862dd41ee871f0d3e321c21b96bf0ed6364430181d32a2518b61fd89112272167c55083391ef60ea468f8c8f06ae3a54166862d12ea2a2c7624f7b87f624443698ced1276432c38f869f190e1dac0e98f7b2239432e1fd89112272167c55083390752347c6478e95059a25d430f8a8f1d89236e49d88db0d3e2334b5f474f8e9e5e4a46dc93b0e3e364434f8c87233a5afc335864703be180c46d8c2519d141ae34f85cca0431a9c65548d39146569445088d3002d3fde3f18da89fc31c7c6c8846708d24c74936838525513dd649d89350b8611943018331091e41143b645618ac224045e19503164128562608f3e8ac30fec2b08235112b38743a3c34b1ebd1586676893b0e8e117c22e80172b4a119430188a10662123c473876d0ede411440187ab0ac24d7c26385e28e8f33b449d89090e8e547444a893511422854469c7ab0f4a24ec10496f911aa234cb40876d0ede18fcb7d47479f8633b449d871f2b4a228c9cd832f0c161d243a788e90fa61eac67684cf12022eb45e58b8f0c3e1a143a34ebf92022ee2700c3bd08b6547449a88a1274933b61fd891119da3afc48496a3069638047afc3ad1e3938061fd8c7914962a4c48886e50c5244e42cf8aa1067231041ab82cd12f225d44e0898d1d8a23e463b822128fa133c27c8b891a2e4a549eb869d009638047a14d179f12205468b4ec58d863e8c10e93ac9c0312fc5164d198bea3a8268bcf4307c133b63c391391202006265ec3fb06720ea468f8fe91d8931de166927914cd30ceaf29730985b4d6c5d74adf92022b7a550c05b00ae01fc040805900fa2a84ada950315652fd64808aea958b1b4c9594aa1a27220bc68b86d30db22b4c5628aa115960fec19c8c4106ae51f411a80d1099e13e43d2911d158e1f4c567868521b92b161d68ab295431b7c68b4a678f16432a51ac4f90d5619321d5c3ab07f60ce41ab80d120d643b45508d23200e40344d28a8b152e31e45498083007600fc1d58151145a2a1c27c81ff0d565372516c7fb0a9912de25b8fe093ff0a84a1649b5865e251c1089707095a01449454955974a2f7436f8aeb14c62aac0fd88b72d39163e03c80750e1512e625c86c920c6163c4ff85c1117b13947ba851691732f743698d19208a48e45d286d311722ecc1b386d3036e03b403d85af0b4a22f4a328b94917b1a44b7148b9816624da407d225146a3dfa347cc5d17ad17b63468c110c6a01a488f44d78fca1fec5ca8f1517a111d63f28b26864f0eb459342f196b20e8459342d1869e28b20fac5ed0e22)) (q (ReplayFast.packedGroup 6 0x29bc55395cb23eb456c54147c58a4a40ec3ff88af0f9a1f14ae7518b981a2a3c539814914ee462c60fcc1f0766116c541518b829229dc545910d14e6185c01e80390d221fec14b82350c6a18dc26784df01a22a5c3d588fb1c230dac4178e11154d052647d8903154e052453f4f258fea3c928abca9322331c7c5fc510d8dbe23ec5534c0d981a2a2a86ec93f00b24ac2848c03b1a6d3f9e1de845b1efd3e6601c803b0d363e627b5c72728cd3cee1db8a729e4b14e434b8f3a9e2f1c7483f4f158c16200c8864da18e4255f260fc3b70742307a6b3c3b7074229bc83f8a7a9a63343453f8cf792062aaa61dca730fca30ea671c0d114de1a740a74ce1876629ca668c6d91be130ee55594ab0ef6240454f4c1f94de33d453d4c0d8ca619ec6704bf58d1242422eac7ff0a4a33442b285d51b412bae4008c6e95cf2d2433d8b4a95c72d7c8bd8b6c95bf4d845c38691172d2b5e5d48b011a622d3a569d457170d2b3e78b8b3495971ea42638c30958f382c9664ac390862ed255fc6f11e490df6088837b06fa23dc0e78d66804f015c013803918192aee3ee8c1e956f219452e8d6a956720bc6924aaf8c06005a349c6f521b10a5649f8f6a82971ab4a3940a98e02193c27d8e4d06d5029e36f8d5280af015c55940a590de5bba040d1f511ad01fe70190e680fb463c0a8405b884e4c3a02bcaeb00ae23ec5734059877230ec70095a504224b7202bc14b15c62bac03e807f00b2020402b805b014e2a343f280a9014a2afc55b869307420ecc1db8abb15862abc66c893d0eb204a4700810504b62b3c38682951ae208d4b9b8aca8d272afc55b8aeb00fa01fc02c808100ae016c0538a8d0fca02a4052829904b6099c55d8759158655c41fa8692957f2bac316869392062afa0a5d2b315ce2bac0a58ade8b4703843498c5a852313cc63440ab89d6191a053c0590102016c03f805700fa2fd4adb80a7046a02acada877505222b8c4188c008523016402d807d00fe020402b80ab2b6a1fc4a54829115ce02ac053823500b2016c03e807f0102015cada87f11fce0e841d983b715762b0c55795772e02034407d8ce315a630a4565429180b2016c03e807f0102015c05595b50fe2029c11a8bf523aa56da055c0ab158e1fec05382351fce2bac0538391075a0e841d983b7156e2aec5618aaf04aa094c66c923d1c765184a4080170afa13c4aec40ab814e02ac1488ee711362baa1b8d54704ad0a4611a8ae30ffe1fdc05480a50f9a096c14a40ab814e08d429180ab15c61fdc05480a51fce0a541c883a10766096c55d8ac32d320e1a055c0ab1e2a21d427c8525159e147c28187ff014e2bac688861f045a3e1c078864d0c9e19d40d6865d020a033a055cacb0a4a2b3c30a867b014e568428f8503046a02a405280ab156e0954129807b01e2168c148865d04b604141b845a387220ecc1b3842515850dc628f8f2b25ee40b2055c0a7046a02a405283ad0522096c6888aea814f0164040805b00fe015c03e8bf52b6e029c55b92b315ce4cf456b80590102016c03f805700fa2fd4adb92b315ce052c57187fd1f861ea441780ab0ff60dc2055c4cf105e0164040805b00fe015c03e8bf52b6e4acc573814b15c602ac1b8cac709f2476456540ab814a02ac8698551155e1a4434b8acb15422b4a0a5c0a901561fdc86e40a780b2016c03e807f0102015c2d195b517ea0dc45738cf7029656dc6b083ed06ca034405280a70722054c55780fb22f22b2a2d1c37115ce33dc068814b00b2020402d807f00ae01f45fa95b7014a029c88c91ad0722168c5718a5502a603dc5575119815202ac3e987fd15c6437641988c886e3446467b80d102960164040805b00fe015c03e8bf52b6e02a405280a721ba56d43f887750532054c55780fb15964a541b283bf07762b0c55d94bb06e230d288cc39107660d942138ac2a1bb034405280a702a62abc07b8caf0f561e9426787d30ffe437267bccf7155e0edc93f4cf799ee2b0c1d991192ae133de1df83688297052c1c883a107660edc55d8ac3155e0da4671cce315a6462c8ab8acf24862b1a0a5c0590102016c03f805700fa2fd4adb80a9014a029c93f80d123162b3c8ab8ac7263a2b9c9a495b50fe21dd414c814b04b6462c56780a9014e03ec9128acb1576185c47c833f06e22afc23e8cf715854d2611887ff01ee31ec734531da4fe455c563918b159e03445fa931d01f62b2c3468ad32ebe1b7c93c903b0ffe40b42d18ae2a63b0294053814b955e4cec63581050295455e348869d22ad4ace47d8aeaa4ff2fd493f8ae706d64a561f684272ae22b0a93fc0590102016c03f805700fa56dc1b583ed1ac2243c7458ad7105e3f0c5715279803224326dcc3bf042236e28fad23f0dea13d43244ce38d1a1a5c34d868115962b1c8fa8aae8b4702a405587f724f208d467187a482f3215c82d8893105a168c0bc897aa4f31fdc7f351f5a5aa2b3a8d0c13124fd462e344867b22af2b2c07d8aaea19f1f4493f838a9c93230c7249670a1973e841308cd50b9214527f4d18b0e7d3b16104875f112e4c8274ac3bf2e0d37e65df868d1749345e5b7862d1681332666486e50dc625e2664c911121a10244268978997b01ec8228cc8954321d443493e08c5b05241fd8339064e0d5c1ad8b271f6a540c555802b05ea2a8489c89110b3e) (ReplayFast.packedGroup 6 0x182c97689b525c100f610883bf128a01fc953403b80460efc01d832b007a2c9424f836521fe0344127807b029200fc2d685b316362514b7f403d807a008c58e813d00ae001c58b8a2b06b50cae01d83bf06560d9a1add7691b663a72195c0d1007a00ec01183bf06ca4ed40a4d723162e00fc8bc863716362c94040c6d32ddd00fe58b9723180500f601d8023162e0efc1b2836704a60344076803d28e245e4b85403d964e2c3c19f9723007a2c7c4808c5d164100f63ff851f20ad00ee0118427164a0fb4bb4891080730844bd64023877e1abc07d921d093e0fb491f8b2509ea459c3244007804600e40408149007a001c6708a83007600fc96a9183151d020693f8022807b008c93f803d151e1a245378681152619d4011800719c22a0c0a480fb14e60e840408a7a807b008c0038ce1150605248fa8a7725aa00e679d8a6e804700f401c80071fc22a5c5478f99154e33845418c3b1536008c4218d03154500e67cc8aa700723494549403da12200e6003814918762a6c35592bd14e600f401c8a970fe20a6418b832b152e001c7cc8aa719c22a0c61d8a9b0046210c5518801112639aa195ca731a6229dc0038f99154e05241958a6f14b2536a195ca73152e00e401e87f1052e08d40a48d3114ee001c3558ce1150630ec54d813d00a62fd4547852518d6383c0208721247e4c4483c836a810b149477540839f9e1dba003ca8706b6338454181490a9629dc53987fb01062a8c7cc8aa7000e0e441db83a114de29ecb9b8f01046a21d463e8a9723aa2a7a003c057150e0d6c670854b14e61fec041882f1f322a9c042803d0072001c01d8a17052e0a6411a82c5065627144d7824b111629ec1bd88f5230e302c48681a5121d222e0a4854b14ee2a1c6708a83007200ec1dc973719c60da22a5ca730a9629bc1d68a870ff6020c551835b1f322a9c6708a83029230ec54d803d007218b453f8299215e222c18b8a6910ea113c1de9229041612922a5ca870ff6020c5518c3b153600f401f869d1bfa08d41218a9722ae37da041ca870a9629dc539808314de3c945498ce1150608443fa803d00720eb414c888b062e0ef466d8aaa8a972a1c7928a9319c22a0c0a48a7300aa020c53786ad1b71020e02b87f51e4a338401e8039010600ec50b803f0d3a0edc8e295270532153c0a882c50be2066c545435b950e00ec01f854b06b62aac5438f25152644340a4869f116e33845418c3b153624fc643871f2e56493449a8c4188ba005a1adcaa3150e00ec01f835b0a972a3c342918286b73384541835b18822a4c4a3814918762a6c34f854b04121c843b586930cda19ac82286f9024e077c2958331095613fc6e0923f1dfe19322a5c35b18822a4c886854b002d44360a48c3b1536359e38e97908a9730ec54d8f99154e2a1c1ad8c41152633845418f3f14e6052434f8a970fde00e401f93a10bca18246b387490c8e133c2a54d6782921a7c54b87ef1f322a9c01e8039007e19ac6b390bb0c8e1b4c48682970f1e152a67bd51d002d31067cc8aa7155618fe4808549803234921adca8718762a6c01c803f0ffa3f0c3d184cf18822a4c34b863f205a45fc2a4814918762a6c3fe87a309e63f0c5348ce115060d6c47388eb2316128c03d973f04ad18fe543863f029230ec54d87fd0f4613cc7e18ce115060d6c8bf910d14ee33dca3c510d846a443267bc20119ed0d6e61d8a9b02923f0c11a8a691f322a9c670835b1505310661d8a9b0ffa18fc0a487a309e63f0c11a8a69150e3e645538ce115063cfc1048c4100f645fc67b835ba47e48a453b835b14fd45fe11a825322fd33de0798185037531066708a83041202744a38c3b15361ff40a4833105c2567caa384af1f9e5a6486083c28c7f052461d8a9b0ffa1e8c322863f252a3f0c11a8a69150e3e645538ce1150600f467b8a7f188229dcacf946114e6549c537529582920e4465a927f94ee47d61d68a72a31708d461d8a9b0ffa567c8bfca77221b29cc1d6910ca0fb559c4928331194125c63fa89709fc305245478c3b15361ffcaba4f9991f62aaa698ca970fe242ba670cce114f60e7401d8d3099c333847f08a6f1f322a3c848861f18762a6c0a4803b007e1ab432e8685150e4af483e8a729fc33e645478bf58c3e2fd27cccaab1fc22a4c8bf8a6f076a3e628bfcc3b153605243518f6f24b62b1a7f0caab18762a6c0a48903190e29fc951890111f62a7c5538fe107ea3a2c551509195261a048485157899e0a32886c03d00721fec14b507d829200f401c8a970fe242bc14b8a77046a5cda7f8c331192d384671d8c1fa05a4962606d5a12b3e51820a4c14915552a2e4b2907c82932a2c01e80390076185c539814914ee443460f8a7b0742303454386910ff60a5c11a86350c6e0dec26784df01a20cfc54b8a7f0f5645fc7084c0d981a2a3c61d8a9b22ae30345478c3b1536149460f8a8b029229dc88686170d1a462c54b87ff20ae094c7f887a8a3172a2c3468a73183e29ec1d0814914ee443430b803d007200ec3f88297046a18d431b837b0f1e034419f8a7f22fe24345534c1f807a29cc01c8c0d151e052453b8c1f151630ec54d918b150e4464549868d0f8a2a5c3f88297046a443430b863701a249fc4008aa31cea35d48fa8aa6a4ff30ec54d87c5152e446454980390076229454f8feb1a4e))) (q (q (ReplayFast.packedGroup 6 0x3dc0b7836d0cd21594249956309da16c2249cdc304b1076635492d5077e19ac8a090b10cda1484a7e80172ac6547428086110ade055c1b3419d80c61aa41df855d0416081403d81d9092619ac0ce852119ed124e105807b077e382c196845d05ab24a425341d980fe07640fd419d833a14942ab924b100907661028063077e2004401833103b20b54398895503390b563548521033a127c171942083b3200c400806325aa081410586a90b5a0efc46c849311a226240ce87310bb2127c16a882d1c4e26bc0ec8b6e935f0cfc91c88f8893f127c1b641d987d607643374989900620044aac503037d157603f80630d520efc4aa851d0a4215742d8817302ea049c07b801700f60cb412784a5095e4e5c22e88d91291255603f806325aa1aa433583bf027a19c4705845d125212a2338cba5177e1a344aa45efa48a01ea25cc4b90b6303b4a7e816e8a97055c33744b9aac606fa24fc1550cdd0676354867102aa0d9a0b1c6a90cd501fe21380630d524b541df88fb00fe250cb90836728c221ac30389250b5e058c2d8928b1446078c65541638d5208140b181550ace19b4290873080ff067421380630d520efc24f836502c6055425c809f0a425d745288f070ba617842b3879f00fd12e60ce83bf093e0554102806311f61aa4398866c833b018c47d84270d520efc47f836706ca067425c809b195649540f184a489731aa439890b10cd603b4281852504a606fe8ff8eca833b027c9b996ea80ff1f44402406380fe23ec01185ad00fe29cc1df813d069611c429c84b917be5a8c2f78903135e152c21b845d08be005c0318b6316c21c3c0df4063800e015c2db88b717be5b5c29c833f198e0de412d91eb22da393c8af8117151e25f44f8898900c606747f4498980ae001c4be89891562039439f8637152d2a3e131826f163d152e02b800708e204f44d783ed127a22dcb518bdf0952129c0f38205065e005c45089350e1a06fc2a5873f1732292cb4e488b81da0d9a2f7cbdf08e25ccc2f7888b120606fa180c3011c2d222e02b8bdf2d465b5c1a584712ea2222c5238b97174e18dc8bd8d25034212048f7488bad460d2c2388a9712222434240888a8bdf015cb518bdf2dae0f2419f89af151e5d44486905d07fe21245498a970ec217ba54bc70f17312a4e02b8a92951f015c1e489af067e5a8c5ef96d70a96243482e83ff10922a3c549ca47172e17be03389e10bdd2a3e32d8c9100ae21240338ac913c217bc5cc49afad462b8c48897510a97015c00396a317be5b5c5928bb114be2e8c4d78bbc8973015c0038a732dae0efc29c82110d6224fc2a58a8f15260fb491f860515c6384ca7f833f0e1a1b4c47c8911164a2ec452f95111746423c365936f030212e2549d5c1060a0d6c254858f272e56943b54a8f882a5cd2545c80318192a1eaa28bae950723e448896228bdf18d489a84b70b3a139203fc07f0b5a04f42f78a732dae2f7c4aa972111fe23f4a308b6f17ae5684b258bc8837f2d7c0df8b6294e71abc50bc0fb243a5ebc91f45ef80fe16b429c85ef0846487450b45ef80fe16b429c85ef142f04f423881fb11fe015c0038bdf2dae3c3c5318b27177e5c9c5d28bb316de26be826915f211e39022f7c6af01f65ebca30407f8b5a14e401e8a830b1a01fc4a389af069611c453983c917ba419c2f748b996321fdc5d7488b80ae19ec3b0888a8bdf015c5318bdd174a2ecc8ba89110cf6222a03fc03d1506181403c82110b5a0efc29c96ff0dea01fcae0841514e501fe01e8a830c0a5bfc2d285b30dea1b4c358821125be1dbc03c83bf150e01fc1f689072b4222e4545882d0bde0da40688911142d22e61df803d0d6212742b288931dba008445c4a8b912e23540f184ac950f0efc01e8a830c0a5bfc37a86d3082a0d9c0688bb3126e2e92541c6b1247e487410885ad0a722a0c873858f28c12a0e1df8a7314ff566c53dcbdd14ef2e945ed91fd179129ce5d9805714c62f745d28bdb16de1b7c8bd848126de41746d9833f07fe12dcad34a17976224dc5d149b5962e1fdc5d0488ba28647ba2d6ca17136a222c5ab85ad16b1285e4da86b111162d5c1df8a1712220fb490e821114e6163c53b8e1316b129de305875d2b8129ce4da86b104221dac49f8b58942f26d44458b570dbe26bc5a449b5911626d436994db286526d64458b5712220fb45a683bf11162d5c90e8b490d1a02ca445c427077e127c90e80d1169229bc5a6803d8d6200f2011c3bf00460e8450b8b57093e03444458b4d136a48745a48a6f8d1a30a250bc0230742222c5a689b5243a2d2434683bf016702cc8bc49b580460e844458b4d07da109c63c8b5689d31ac410883bf06ca0d9c12a825301da5184274851d0c0a13342d287689117008c1d0888b16b126be07d921d08464942445c02307421ac401e8b5704220efc49f854b0b5a384c3b58605247e487401d45ad927e0efc10895a508ba12a41f6923f0c0a459ca7f454b927e08447bd949c86b712bc16f95c080ff1ac4108894721ce4bb44da84a9007e56949b981e30e6500ee2c795c08047008c58b803b0cea19ec3468b191636084403f8149164d0cae10883bf0ed63684b7f871d0c0a005c91f93c2829324fc38f876a80ff00ec33a8023162e1a3458d803d042219ec58c83bf007e2c9c626893f0b1e181491f95c0807f) (ReplayFast.packedGroup 6 0x63e295819103b6033c1f481ab0c9e06b40c741ab832214b429584fb03560b5a0edcdc103b506462968253249e0c2c1b580a90322026c0ef81e307ca10cc33682d70d3e1a8c15c974704f60f1215cc075057224044158fc300351efe04a86430616077c0f1866c8617005c049830b2e8d0b5e03d82550a560da41b5936b01524d7416b82e528f21f0c3df93b124be241c9548931078a1a8ca7e866c8357033c0d5818506d61e7c6124f2591ea0e841ba8a831d361f9a78dd50b0cb93c1e4a987e69e0b5b1c5d34e859d0a2e72775c29705323b2e1628abc9d3b23442ea4e498e96175202bc0d512a5001e00380571c91332602b8cc89d1f015c81345ed800e015c2f64e5780ae3cb2208c00700ae1042047c057011d393e00380572431390600380571d39043e0038057021d2a760038057153938de00380571ecd0bae003805705d53886003805729a50d7e02b800706bd385e02b80072441371602b80072025370e00380572e8126fe00389be9b73015cb1e4da1800e499a6acc0572155352e00396269a7f015c003900a9a63001c02b96a69a37015c003919894d7015c0038a6a832b001c02b819486eb001c02b83749843015c0038c20980b001c02b8c0499ef015c00391a899c7001c02b911e82c3015c003816099c3001c02b91d09957015c0039686939f015c4e749fd800e015c4fe4c5580ae3562623c057278930ee003805725590e6602b8007073130a600390ac981b015ca414c0b80ae59d2603c057000e3712601c0571cad2fde02b92f097eb015c710461d800e18721d2c00700ae0e925f9c05723ad25ce02b897290a7015c429496f800e015c4b74ae3800e3152566c057000e53da2dcc00700ae16e2207c057081d2af600392b6956b001c6a54ab180ae001c91b4aab80ae001c9744aa7800e015c7a14aa3800e44a20ccc05703312a7e02b90de81b3001c02b80d89537015c8f74a97800e3e8a549c057234d2a3e00391608067001c02b803280e7015c00380728e5f001c397403180ae001c0184a83800e446a53fc057000e4412499c057126529ee02b906e9447015c83b49cd800e015c56649af80ae2af24c4c05721f126060038faa92fb015c803497980ae001c8064977800e3f5a4bac0071561259e00380571ff125960038f0492c7001c4b1400f800e003a4afc00712bd256e0038d3e92ab001c02b8f7092a7001c4ad48d1800e301a445c00700ae2fca3f3c00700ae26023a5c057000e25f2381c00700ae259a354c00700ae25da046c00700ae0232338c05712c919a602b897880cf015c033460580ae25d22ecc0571815175602b8d1a8b63015c55a45ad800e254a2d0c00700ae311a2aec05717ed152e5bb870f16e914763f38bfe8a0344b448644e9abfa38dc58e44b9a3aa2f1c5d196232d9a1e5224fc82d0b4a497a1d1c09f1142180ca0f436d91463642196c80129790cae358961a826b0e2c09a838685ab41144e6904682c7058c32341eba08a1aac53041d980ae001c342850d1d1d0676822911c82c70e8c27f4157aaf22e4a03fcbd117921dcc0f54063a58a1f4201ed1b1278100be03186a9004600bc292803b0e3e19aa01dc063004600bc01e85252ebe0efc01f92d500764ffc53d403b8a4a058a017c3bf00c6008c01f803d005e105401d807f0da61d2c274890502ad01fe011803d00c60efc01f802f082a00ec49f821125aa1aa403f860514921da4386871d002e11442528bdd2472419c180971080ff008c01e8063077e00fc0178415007624fc96a8a7e807f0844354803f21cd00be0318023007a4b54017923f00fe0674274803b127e29ea01dc03d04221aa496a83bf00760caa0cec6a90e921d4c195407f8b5a018c96a8023007a08446268bdd005e48fc1df819d00fe1c34b45858f0bdd067640c8bdc805f008c01e806304224b5435485ad0c0a31345ee802f0ed21c3440c807f964e2dbc5e8923920ce1b2c19f83cf271900be03192d5004600f41088605189a2f7403c86a9077e1b4c2d7891107da570438184e9100a562c0df402380c61aa496a85ad004614e403f802f07da48fc20a858d03b21e1c27b85d5000e5a8c4888a5f17462ef45b68bcf14de185c346833f1eee23e431a819d0efe02dc79741d987da2b8c19f83ed2d4624445d18bbd178e185c3468a830f1224048ba415d867e05720cec91106f62c941338bce82bb185c78d4155927a3ec2017c3bf06ca055403c80630d520efc017825909ee222c28e84cd0b42159c2a58366805f08d403192d500fe5a8c01183bf04a608bc116819d02ba00bc28181bf1c1651b44808156805f00bc09e8670805f382c22e946d005d057635485250cde506c3e88127125a1cc2017c6a923fe20140ae802f094a012418b94e305362c8c5928a3d16390676129806325aa01fcb5186a9033a19ac8a085250a42240400b951d02ad067603186a90cd6140c29281be82af4db498a415582aa018c354866f05aa018c0ce81d90d52049c3988f0702ae43da16ac15502c6018a0aac063033a076403f86a9077e140c292851d0a420b54196820b00f619b40aa94fd049e0db2196c3bf09710b561df87310cd208140f1816f0952129407b979d129107661df81d91c16117424f820b00f60cb416a415d8d5219bc0ae802e893f382c22e87270d524b541df84a9094a24f4196861100f6)) (q (ReplayFast.packedGroup 6 0xd9c43c84890f3a23ba3adcb9d08ba117c00b8603127656943b786750eda228422a8b6711da4c2c241875b179e18b40598b38a72f18b459c5385866242729b0ce2726bf3d445d5535b866e43c29a4c80309f21aac30580530add4ce665780f90c994cb66928bb6a63b15cc36e86c8a62b0ee430486032d325e7a983d339192d4bde47993170c6a18dc25b84db23ae1e0c3bf8bca872f084437b86ad0d2653541cb52f1ae4a23e251cc6ed14714ba6064948ca5bf2cec0708b04a5ab02dc1bc52d180f25b2a966c0170e3a5b9a95ec1b70ee14ade00b86030e3a516a959c4df0fe63b4231dc02d005218ea956c57b1c19496e4c687e6997744342724c418a5a14ac996893508be310233bd25b1c1514ee33b9063197614ec6cf52a9804214c205cc0b9032e060a538ca710b524fb2953c8f9103e20841a285790ae60a7474e52a397462ef4b51868aa52b1c0c4fc528595461e5218cc5d90632222a940c5f700ce27e293fc5dd0716078c0495267a08a192292bc3092c9d49161168280a46f14a429752218096572a90cc0210a524b428fec8672ac147d603d923f036e0d9a857d0af177547be4198ed50d7e24328ebc0db01c63a724cbc74b0571258e4b19654823f012c7d78997023d4746ab589ae97ef3ddc5fb4fb9877e582a66bcb9517a22c2c5938b5904ce549a2c0c5270b01023e3df90491a822eb43448b048047023c3408023155b23ec5df4023811e1a040118aad26e218b45b18903177d2ff647a833b067a1e540079498917321ec66b4397a7c601ea122c62d16c506e64818b628047023c3408b1b17be3adc5f281b917be3adc5f294db1d6e2f7c07d86750c9a1b4c04786811d6e2f940118b7717be03ec26784f909ea2ed43f8824526e239341b582350f2a1dd47dc4245921a32c4940890516c5023e75b8bdf17ca19d40478397155a46ec01180fb0c9a1b4c5ba84cf09f213d445c8bb11632091411a936b24ad09165d48b750fe21e5465882451fb122e65d480fb0c9a133c726836b046a2c643f891d10f290e5e5a58337072e22e45d48b190fe2090c5fe8bb11b2e474647e8fd897fb2d2c19b839711722c645d4862d267a2ff2880c6691391265e4cb87e6a01f2eb44808bb29f83148c300856c9eab2ea45d78e75142f285c5d848b989f2403c3268ebd0da603442eb8803175e47447aa408f97be3adc5f2867503722ab40478aa9163222e450bc8fb176522e65d487f1176218b45b0949723ad0eb6202835d220603443ca84cf29b9023e5d78b19075a2dd45f28bdf1d6e06e455688b9148e19d450b864d1d7a191c04786d3175247447e091ee942f2c641d68b7517ca2f7c75b81b9155a133c27c92fb17522a5412241b98cea46ec880960d01f643cc9be8a990c9a06e412784f500f50eb65ef8eb717ca19d41d68a1715590eb68fa8ba9175e22e45ef867516320eb44568bad04860d2c2388a4723fa133c3ca879911ea2114421890106a6273a8fec34b0c9a03441ac8905299947d675b83bd175e2c645ef8be50cea13e4807960d0c9a3af43698aad01a20eb48e891ef0f5623fc11a94cd06b147be3698bb105ea329c5fe51d7920a2eb28e8ccaf10c6510c5d84fc18f5608d468f88ff16c12ff65d68245920a2d82047c3b31d6e04f45f2853917be034407d8aad17fa090c54a824506b20d7447a8403011e211489842eb90fa3b54ae38fc111860bac16151a9a642180c30495bf002d469e20485d8a333234415c518b813e026c3965187836e10bc1b342718fce26ec138517f91ee58fa8b3ccb7260d41f6b54907ca2c3027c458922ca2af5aac3d247658ffa05e23b1c7630eca0c121cfc39f1829051632a882d0f8205128a1c07709f601ac77fceff0c9d35160a7809982a21d2c0cd80989297075c1098d451295450652e96e4a26b3fec7078c6b10022274b78512dadea35aa83ec865128629a43fe8a5d156e41f2894c86d1ad50ec64019574823f07e41d895cb023e054a7cfcf9f223f317c3f3511baede2c22158c01708c2032c88d80f3036a0ac41f5511b9f1e4354bbf8530a21b019c4f05105825e46d210ec21d049528063348a0110a943fe609874aa1f3027c4509692a1ef4a1480980e8a1bf025432550b1813e026caf850af8e1e2eba856c6ff10d613d4a5b50ab94ca24946508331143542462958f5aa11f56bcab396c30c1941de6a18b86a0df20cc5c7504780ea59a416d8a54a04f226c7955013931a181265ac0fb07761a8c65a4e7d97262ef434b8bb12ea24ea46f6889b1cf94036b5793108123119c0484a458d3e2912805c9531c9d401e028864e9ff341143274fe181fa4d727ebc6850d3a2ec49648b089f63096c3ac4fab81fa54e403d4fa39bda2ef2218c64f08621eaa7ccc987205a36b400b4f7b92022cea7b8c8fb16153d9e07c81ba9e8745cc5a74f3b83e225ba171c2e300420962797c6af0c913cb65d8869f1779372e335852d22b908fe11f840b142120ae581868917551efe580868917510fa608891c487cf2f249758bd087cb2214ac6430ba7720d5216bc93d1b950ae6420883f0ba9076e36886cd152e1b6c30241ab84ea26ec3f34191835e03e41e195c0831f14b4295818f012a03f43df825306161ea43d5809b0f86218cba383e72a55063e296852b0322076c612818f025e53f43338cb50c9a0f1427d879f26b9) (ReplayFast.packedGroup 6 0x22ce4af89a890bf1dfc4a9482982320de4395c1cf1ae10dfe31c932b01c908065a08137174a2c2c070869516b23bdc53187ad0a7248e41008bb3022250ac609935b01421974727888b18be145c005800d137d08063ff8137174a0cdc81d85250f9a096c188837b020a35f436a8bbf25c23eea0d8d3d522f5064615b83ea827340b491341378ffe175c35792d32aea13e43d48cdf032221d4100813904a608bc1168137078634448f5934f116657a4395818707d606c40f24139840206443ff957525a6175c35784f91f0e337c43a80fd0c9e01441b383c5272e06b442b88652b760adc7f680cf120e04e422996c084031ffc66f819110ea13e48c8837f0402226cb1a8f872cc6398c00b80fd0a3e4f321bfc7ff19be064442b887510ca13e4add919104023e1c07e864f120e06b415b96c106fe118c2e7d02d1e550ade18682b684031ffc66f819110ea175c35784f90f52094c13d8c89078e3cac8f580172d32080446588cf1452401c25541918ffe175c357805309f256ec3d48cdf0b9e20a4437885f195e328432780fd01e65e840d788fb0322464483483c71232578c43bc457095506463ff85d719be20a465784f92b76328432780fd1e2221bc35787a9046a06441c988ff1b4630620c8c0fd2f4224640c848298ffe175c35780530b9e4b4c27c95bb0f52337c72f825310ee2404b178829129203f43278051036606b41b380cf0f920e0c962924909560f122e7d2d309f21ffc66f96972c42173cabf48778ffe13e43d482532b76337c8e488770c9e56f4b1080949cbf1ffc2eb86af09f256ec3d48cdf1ed23e1c72f91c910ee3bfa72fc7ff19be20a43e448b39cbe1ffc61281d51e520c4c3e6851f09f21ea466f882f0bae20a449786af1166219453488cb119e4a449a6864f2f4212bc0228bdd17f60e4a9a6c6d322e94a46ab180951ead46463ff978709f256ec3ff87a919be09ec7b485d70d5e014c7ab80fd012a4b6403d4f57a00e0d9a576c38515d93bee03b869f252137f644988ea9b530784a1a4ab18c8e192c27a80f300f5231605486430f550bde48082f70d561a84363c6c716a51136046844c8d8f4f845a68b4b2e5e5c7451986c58db21b242b988c485ef24045a9867514662d1c62087350d5a1a7c5798b4b2e3a4f8c45b86c7182623ec5ab8da911f209c417e82f71bfa5b544818825168615e42b98ab10d8a0f4c48a4271a0060234506888f0fc6143413887b89bfb21ec49d82e911125694bcd8b51120629a43fe96631b46567c822807b01fa193c279933f24a649849a64da996ae2d2cb8e900310f62d1c51988f50eea1e0c3c0877b10362d3c5a887fd1e56240c3e3825b1686140c32e810b021e234417e89ad07b651ec1fe93f3049637f4587427191f208944fe82708d8f31049f1893b0d3e5c745a586ad15e62d1c4808b530cea28cc60986c71df636a47fb8b511136240c5a193e102f61b941ff86cf0d9615e42bb870d126a10dc1ee8ab1068e0d1414f8f069df75c745a585731466240c5a188fb16ae1b8c41f86c90d9e208c40f871903020a8414f87811e0d1b1eb8e8b4b168e3fdc5a8889b12062d0c9f0829d10820ff4410882311ea1dd41f08b4f0d8e3d5a6d4c8fb1466019c9f1890118821a7c356867516ae24ecb8e8b4b15e61cd45a38b532322243c4178efb161e4c2c3fd8da916a14fce9f98b46a323240c5ab91b723224fce3fd8b0ea323240c5a188b716a628cc6d48b5123224fb441797971df546464fc89e10c521dd43c084e72322012c58753ed91f20d1c95353e398821a7cb8e8b4b0d5a2bcc5a3890116a619d45198b550fea23ec5ab8ca710661b8c3728c1312062d0c82e85d90baa4f0c0038b0ea787400c440888a988324045a98b4d18822d5474193e098834f8c35c8b4d168e240447d8b570db24f0c49e93ed16a2226c620966324f14fb633a8901169a23ec5ab86d916a6349448887e315e628cc5878efd00964b9483297a325cf4b9c4cb53c38db24f0c5a253e392022d4c33a86a32e5e5c745a58b4d168e3e4451993e1118b1b6469288c50cfd4f8647d8b56a78b1b646d353c3920659729dcc7731ea14ec63b98cd51a0a09c22c9c6e30b254eb62698790a74b4fcc32542eb9daa32b42bc82eaa72f226c79592c504fe462c93a536189f631a2265cd3109954d7e4328c8b0ffa0954afd530b8ffa3f0c44d9794a5e348f4af5801699775224b3940018016000465d512f8b3a3a3a850c4412cfe11ea45dc8bb1c6e070e23c81c308fd29065208604a0b342848e2475b8d4a1d6a0bcc179112636f280fc74b05f2236c2fb4fcd8bb254a2758c1fd08fd0526353821102910b1e42582c7121d236e1db8fcc90f308441dd8415089e12a44a381208eb714944008ce71f8e04bc3374489873a0cdc1ab912f1c0e3ac430280b720b102be38780ae890b24ec19788cf2f35120e22a845d08be116c2418b67002e2d44107848f0c060cfca34887518fa389c24292f111b64d7a242c483041e117422f80170c06123ca348a65179e122c242845516ce407c1b29396890711545b3845b16a20cfc22e845f002e180c45095a512761db43b784830912411437c869f21a221d463e93608907117422f801709060144a34448988ba117c00b8603127656943b688a1260e163c5e7845516ce1d6c31685b316721c2c9bf81b71202)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x240caee8b809b8718546e148dd91e6371229dc70f0a751fe619087f88fb71f6c46e44b9901a12e2343c68721dd4c661dc931894db1a9453640c591ee03120bcc7fd02f145fe47a917e945b226c516463391ea18ca090c44f02412916abd8a449a3b185cb674aeda7be34720e8c1ed03a10e061c08aeca1a722bc8695157804214ac82b4dc591ea557229dc6d50a75104601484108ff31fe46e250cb8dbe5d9a29fc53f292125e664e897891bb003486544b98f0e12e246cc8d911b929b649d8a6c921324249b64ecda9d23b320bcc85702f1270e01589c294e346cc5384ad78042455a3dfc7bf15ad234e47d88d2866b026c19a527397ce49ca090c3bd0241346e0168d1a9c6b1b7cb6e452f8a5e14ca030c09f1c69017602e806083a31c6c0e843a392760e8a708c8011c211d3e2e9874ea7b701dcad54e7180ee5d3a309ce710c254c7634a96e0a61b250cb8240118d460042491c6a312453fb64008fec905720ac9ed52bba9164c32936ce0b24d9486633b92ba9ab71a446ad4cbd8d5632f28ebc6172639236e3fd88da8fbf1f7ca204c51876e31421cdc39b2869434e04f92189daf00a48eb480f89663b5a2b2c7fb21a50cae1dd880e821f0cac2b24005800a043aab6c5ab2ad94ac649f92b09a7f00ac69f4e03928a380a671c02d19c5311e0158c46919b5a644664fc190023f02700c93d1c01016649d8058abfb24fcb40548d87725232afcc89d2f311f3e35787ceabef1ffcafc50e98ffe5a5a020c6ab008127ee35689fa8d171b5434542c18dfe43a210ec2c1043940863909020a5e714e4b1d5215898e4bca0eac1d5242941ee3868e5d820a36fa2a5cb770fc62dd42a58e5d20f6414c3ea8885110607044ba55dd8c5a2d6aaecc90319d957367fb8b2eab7f379c27c86af1d7a21d2615c6730ba230ac29855bd91d6239c197894caacf53f4ab341c98c8e133c8f040c58d921b3c0e480c49d733ae459f5009a0121b2aab9c5112ae6565a86fc09521bd56ee07881baa1bf437cbc4864cab6f09b473c8e3f0b922232adacbb7179e1b64a5f55a79af22c246588af4a6672db49998bc6ab2b11c46768b6d178e2c9454a8b3e99db4f5463c8b6319da2cd2ac6cc37006526664af8998ab174804540557f977a37b45d8557d979e2d5caa18bc6aae73414446555d8eee1de461d4f1b8d0a143478d52a79bb62d7281ecb6516022d3c81e8b1c82af2ec40ab8bbc9ebf55e49e74dd18c1654e43b786d30d5655746e88b6916762e7c5828f5f115537466e88a2f16722cac5788b3316621dec58687e518ba24dc1a3834501be4a9cacb91989ba3374457a8d7d16bd37467af833918ba3742ab8c70d1c16008c6df8bb08a93389c8ff87b7179e15245db43ab92220eac7459764aadf140ca1e556781d6033aab0c1cb0b4155164468703141d54e649d876ca37f2ef4ba591beaa5736447b588a3002d54a66098270aa271a5431a863701be338aa85c69f190e447432390792efa36a29c8c3ed27213d767ae882c938f109c49cc70112710a1e14389c69437286c4925503954e076aa7fd5f716f13cee0fb8f3a83b7076c36b86cca9ef0cfc086837aa9cf475411c8a96a9bb36145c754db845e5962a69d1572a9e531e858827ea97718140848952a443495c96283ea806f16cc01b46998d324882a5bc5790ae63a72504c775141218142f3883b0ae6223c40f54ab88e21cd41a9834b164e0cfc6868f8911f2041430b861f0c4e5c6c91c895b12be31ac4ca898f172a015434b94ab009607e452683f301d152ae0828b0b023a03ec351816d037a085aa54c8812b19528e1c590b52369477e2ec91dea5ab02ec96a549d87763934aee95cca93307e46bc87450e1a524267ec6a119f91c9e67a809102521c9cbae54898fee0a6a3c6c8f30f1a18e21bfc60519c626341bf54839a721364571547d8a42005aa3dc1051a1951cebbb865ca8df0cf44a9546992ca395c3a1477d8f6e1eec3be851481571abc05545b9910616e2a33c841298d40164209004851b094c1465465877233d465184a502620852a2bd5a31c15510e1ce810d1a19100e0828e6080c31a441d48061080645ac071835d11ee0cec19e86390c6e137c268819f11a211fc4d68325049151062f58883118150d60f6810d029950ce3f3942d868e254a395c1cb0e55056e0ad8fc2a83f0064900541b930223e419e8ce327ff539c31c53fd8c161a94b734cbf997e10729f9c69f05b14f9635683bb2c19314634e8c50a7bb012c0744ab1a7ba0d9a055c0ab15612896305893b1449297605590de8ea723a43a988ea919b0ef49fd4313919a233c4a3886b14ca297437e820f09561db418981e30bc2005a753c9471d4e45026e3c60b1006239a472c94711ca297437d860910d61db424d88ec91cb251c94e88e514ca238474348e58c12251c6e3914111ca510294ec947260e24949308a6488a3114494e53e1928e180c3048017247e547422e832f27c94e5e22c979ea69b21342ec52d3acfe07fa948ce73094d029603d8c97014947267078c6b223a1c8483c4ae18d365e8c5704cc18a3633028c8c3b92d32129410a81d3291913be27790dea00f08443568693247e487277fc0551afd398e970907e9cbf04343a54d0f8882222a66fcd0f06820dda60cd243005d28a60d0840e9387231c46182cd0b3217624dfc9c30651) (ReplayFast.packedGroup 6 0xfd41d985b723f232c423d86d303ce2fdc37191fb159e3a3a5fbca5b18e6292a4cdcb6b13362d8a5f5cb7f13362dda596cb2313362c6a567c3f5076647e423d86711352071467081fc93ab2f645de899b8c0619621d1c82f264e00645e395f917aa297c5b68bb1107a20ec5c9868512122ef41d1860311da554c16e82db01a24c6c68e876d0ede19045d149098d0a1c3c3ba861f11f234e41a3904d0cae52dca81446b812222bc33b852d08d5230657f87eb15f91f3e34c920517751ef65de8bb1172620f441d957f1ea2187c3878505068e0d14468904d0ba919663fe959f21f111ae95a867288bb504c584444b920204e418788fb0cb10c3e0b3889b061e00843de87fd1896598a187c16708962cd422e8b3d027228942258b3508ba2cf449d81671206226c09c87bd0ffa409cb31852f1b2214b4048830f08d640841c947bd92062cac4808139165a507c7914659967e4224b0c445d91f6117445b8b3f12023cc222ec13911f607a459f44558b76187c28b89e91336402408d444b82721cd447d95d9167d09ae28a89e513d2256c135870287bf1a5c2fa87d50d7a1d120f4d089121d059e480813902ce2cdc48188fb0895071621e817f07be0f7423c847b057e0a8447b834703d20714a5b86d088972cec59f93d51ac1059e59c8139165a28bc3c3844b116e240459d89031656115439a88fb167e3c4c9ea845d1662123c59787e312221b8c37292011082302c2ec89df138a27cc0b38af10d3a17fc2fd8ea10e4a012c32c80268e4b1dec11d92e28bff1dec4438c7482cf27144d2873502722cb409e85ff02ce07f404386598652070a2ffc7e30ef604e45968a8525ca2ca4abd8b330c3e14345ff8685110e196438d888a891f4d243e7963288bb04e40d88b3e88ab23ec09c8ced167d112e6a68139167a23ec59f93792c2e3dea126c4070bb101362fa8697220e2304463831d0896142c12687130fce25b422a8f3b03f2275402644558e8a485c36d896e889717d4463831d0592441c34b854f0a8e275422587d50e8a1c4c38886db004d09362fa87431f223cea09cc45d165204e459a8a2f08aa123c4808903167623ec5958da3167e3ae46928d2718f249e483a882f107e0b3c60585d9136217fc597979716721dec3f18c5d152e0a8473c826d0456221c1268aab271917fe4808b3b1b06379c59c950f1661123e09c95dc88ab04e44808b3b08aa3c8a22ec1392c162cf44808b3b288224f422d8b3511f62cfc75c8d2518f249e441783ed08aa3f9c90c8b390ef6117ca76870d08b9117e22d951d05ae005c43d813122ee1ef4339445d927a116c39e873f0bca079c9cd84ab1c16005c19882d722ee3da49194455966a28bc5998acf0d8904e6517893f0272116c4808b3b08aa2cf447d8b3f12063cc422e8b2b256248645788b33121a187cb0d95ab0dc61b948028fff0bb2304c9e193ec88bb04e44808b3b16721dec22a8d2b167a28bc47d8903167e2cac798845d1666187cad593ed0dca242222ec90108aa23ec59f8f31127e34ac5f58b3d121a230436986df0bca5afc34f8b3088ab04e422d944108aa026c39284c108ba04c48bb970900420a0222ec93f0272116c22a809b2f3621ec71d84c11672082439288fb167e240c4808b3b16663744ae64455927e04e422d944112062cac4808b3b145e54ac00b8b3305d25474451832f0c3e1c34bba8af10d12304c32d86590216140c8208b3918ba0d144d74139961a04e422e8f1108aa24fc3fd87e5165e2ce43058aeb2b4a49d222ec13929222cf209cc45d08be38142ff8ef708aa04e459e8beb2c3e1fd44579227165d04e63e9845d2b4a381422f893f1202228430188ef11ce123c198876d161a303c3fd87e5165e04e459c45ff88ba569470285ff165e3c4458687fb08a91d3e35382948bff17fc3588e1288ab1d3c85384548e9f2ca43a789031b451d3e4808b3b161a24fc5fb84371aaa2ccc30f88f918ba3ffc59c87fd1136130493a93632f3632246378f870e9e48526aac90116761c7c6c8927510f6511459c4bf792020ddc1bc8c1504b6041459c90271ffe23e430b861f1662321c599445596662ca449f8a2f167a23eca488b3f086e117422a8e052b4a2cac6d185b7198e305c5fb825b15e22ce41088901115e1f449c385d11aa9429e59e94911206368c5948437167a240459d88fb167e0de465381050dbe429ab0ec2672879586e34492b115e1582e45b95dd91f62cfc75c8901270d56ae45b88fb167e41745178e8b194e0ffc36986df0dc63ae42ea85d9166224fc61395ab2af6321c88e8efb21a956ae45b88fb167e329c75c8b2f0fea20cc599861f0d0a4ac45868af12abb304ca85d3c3000d524647d88b7167e5244599871f12024e1c36986df02922cc488e8c872a161a7c3358ecf20f2154c6d45491916e2cfc594893f145e2c343fb9491126a21ec1ba8b39120222c44578b3b2c32005c93583ed062e57f2a48cb0d0c3e194c45b8b3f165224fc38695a509322bc41089491167224044819619270e368c1f686d30dbe23e42558b311ffe0c0cb7b9160a9234c4c7bd4f2582323c92a20c45b127a240459d8a2f013e228493f8f6b2f361c3459988fb166a2cfc362c61f0d8949fe45082d68b9f024c2e74eed82522fbc93f8eeca86b09ecbc3536d9186166446350efa44a0c3c67a4dc591f6)) (q (ReplayFast.packedGroup 6 0x16dc41d883d0ca60dbc2648b93023e2c92264c5b714be14e479391df01be2e8a1c2d22516120ed41748467071e2c940828699029a2e4c06883851af20e8e3a28fe90b7a1c4c94a43858da61b548368ba286332e049128b09076a1c3438f8931177a53a4ba5838f2b4e041433286d30daa2e8c842814c843b3f9c16b83b9127a0164a2b402784b6240447d801917aa2f1c41d883d179e297c48188b7105e2e04013870d0e3e382c4948bbd05d2229c87795a70a92201c58494e90db6221c29c8ab4804f23ec5c0825b179e24045ea8bc7043a0c6467a8d91161253a45de974b076a4bac71f88871112140c33586730d4204145d18151029a536406f8026863302441c285210ce5087612d88fb179e2f1c10e8467125611a41c28f091856332a10ec8fb17262e044808bd519ea36445848ec7177a5d2c1da8e3f25d6140c28588890ce614fca4c81050e861b6c0a88713004d02b6225890111f6240c056867708d6486467a8927043a4c9c00c8bc7234a121c6c88d8324ea2c945c98b092e9653a40258151020a0e3c339825b0a0611743c7854c843b11ac33b882f207608746c890270ffa196493a827d2b3e3e14b49421da07611ac67a8677043a0c64a509029071e4a7c3e892cb2e8e094c3338017055249741b591bd05b2534218cc46b19ea19dc417825b04fa005c0988cd90ce61f0c3de421d88d633d433b809d013e14b475787d10f8e19cc1c1812f020213249328d67249601ec78092ca815b240c47d8901105e112c1d1821d013a027c2db88af0b0a1e1c91386590f9e02b468a87d10f8e1a0430f831917aa297c5b68bd9106e20d43e083bb0712520449782550f3e3b94932807b28c2064c5c0856b0bb210ec21e888a925f4df43d5973701a2133ca0647c191f62e4c592825b125e2c2218cc8fb0d02096c3e789030f822f4c52d8b231722210441f8957160e304ca9388db046a266c66c93f916fe1b9418c499b87063e549e0836892af296c09e83bb1c820e245d0810527ca1fac5dd47c1920620cc5908b8f125e2c141dd87c1071241ec49a492f905e549c46d8235117e1eac26785648f830eec1c481050fd62ee449f93e52eca4fe2340c681175d02b604e809f115e489c3e7882f0cb2177449a80ad0f8230b23e7c02327464f9456f47c18c3e140c417865d020a33641c7838904b61f0c1dd87bd9f162cb2056cbb117b22e4c342861f164a140c6f6865d177a041449f838f07122e043e183bb015a2c2232cc8af0cb2598a2c2c8af013e4c9c00c8bc72c461ba43078bd514be1ef45b6421d8896240447d83a3120608749938019178e588c8d2889b17aa2db45d88b25107a20ec2c28b930d0a3d441a383450f82005c13e923b20820e3c1dd8fe28f83187c52f809b2c222c24025895711a217543078bbd0e1e4132307c93b2f3516165d8889b10023444773963500be09ec281851f008633645128fa2843b20bc225821d1162005c2c287ff2d0a13b427b87a504a624ba2c2c44b0746087445880172c22249c496882f1336240447d890313aa1f04a508387071e54ec082858522364fe436986d90f9e1db48ae860f0d6e5be432783610f551f3e5bb8b1b17121f3c460458597ee112c1d1821d1162005cb088231120223ec417899b124e1f041c3839113aa52849ac838f020a06f443d8787046a0b3410d87ab049616144d689b317d626dc5ea8bb117022f645928b09106a187c05087eb064a441c80f914b0cd12fde225890111f60e8c417899b043a22c400b9611124e1f04a508b2d046a1eac2c28bf717d720bc166844b07465844118890111f6249c3e08387072252849ac838f0f0e240c9fc86e30dca242c33483ab136636bc125821900851f06b0888b1105e096c3e087a5046a495459683b922ca3362596c9d517d611724ead64916461fec5c8421d889620bc1d1899b120223ec48189d51a2a41043e887c7002e096c3e987ff2c2208c45968cd907120e449ac821d17ef2e045ec8b2517262c2419288da843b1e1c417844b27f21b8c372890b17d608d416687ab0cd216144d983ab049608747ad80950442087c06788f902ee187c1f08b60965b005cb0887d304b623ec4178383008607840e984c9099a24d43d58587046a49542d2845d165a0d8c2528beb97d62c8c5c89527160d2fae4198b7d164244945824b2d920623ec1b3864f07da10cc63c917b127e2e624eac9d5002e36b413e923b0ffe0e3c1dd8ff493ab20bc4cd961113aa4cfcaf787ab0fa61f0c11a94a1070e0d8488d93f90da61b7c485864f1d1927563ff96851e52147c27b87a504f624be12a892e9337226c81396630ffa36b413d87a32b3e005c263933f0086154c66c9692925f01ec07893cc8cb317742e892750cb10e8e04885b7126211a4497892b08ce116c21b890311f6240422583a30f0e489c4ea899b0ad61a065d68833176115ae340856b106638e4a96456b8c3e59245ea8a5f16da2e045928b93106e20d41d983250d0a4b1c8a5847d1b7219a44d289b30ad636fc32e871b0a0607f43e8825b11b515ae4d28b93164a0704a7a888b0ad6236c567c25d04951a0602a87350d021c3c5678b81164a2e4c91a8d371b4e2c2408286d507762e8caf69600959f4f14837499b920623ec4cd873517b22f4c52d8baf215e1b124ead6630ffa48da4cdc787105e27545968beb1336) (ReplayFast.packedGroup 6 0x3b1c9ac8b5917922c2c5ca8b6f17ae2f4471887ef067e510cab585ff04da31747f8ca970fcd3cbe49c894f10ca36ec6cc80fd046a51e43fe8cd690db03ec79744319c9a108443784fb08610b8e4a08d6b127221b416aca6510d603f416a82e306d53f8e47d8fa397060ecc5934f2f89ea3cba704c2110d5a1a4a63ac773110631d20e7c1cf1c1104d613d81349f3307cc4b74db791f62f5a687d2d501cd2a7654e84898e26222a21fc43f1a1d0ea61d48db709113e2e96f86389ef71eac8d9836a9eb713acb104f598b4a162279dc415003a0faa03ec47d086e01f2798c7ff0a4a415a793ca6f17793c8e03d946106ce1adc95e42a19f121b8c31386c30c0a254c15083e29e43538443a4f1fad0646a2698ce790f6e1ed41378d309e3339e469887ba9e131a9c77bd2e12b653b9637b86ad0c8e13ec8a04dcb8f221e643bc82cb188d184616c80f90339105e20b841905b1174e3538dca8b571a8476792c90a4a383c02985670b56174c308480f901a18a429c8bc9168207ec00d8bbf264a313c21387ed099e08d490e930f16162d647729625101e396c5d986a118d65c7c7074ee5977e1c347078f0c9d7304dc5e84eaf8d5e583217acbd305ea2da2755c3391cef240c5b64e55a7ea2f6a723c09528ea5d1c15482d893eb254c4fa406b80425bbc03591409c2748ecad483889c0b24ec04e809f0c062284a9c88ed042601d419942b1a0fe123c34f911d0b9a32343358f410a62180c3b442778e3a4b84390871f091e1a7c88e8647191a33a44ab93ab04ee241c9948253056137d63bd851c8e53182c401959f2b5d0c0e38e855682bf026c4a0892511f6182c945830311da0c440af43039282182c945809b124a23ec181815f82be1ccc352838f0ee204a493745579282249434f87390c8e06d43378ce9197a182c2ab95c28cdf1ce40da869f128219bcbc2872921a937868168dad002e180cb5d88ea9ba31ff481696631b5a017c99f85291ca936be3fe848f14d2228c7e182e12f4201ec0ce96ad21624f341998017205a180c4754d9b802e40b482041698d3e44d432385cd002e40b46708f9904fa41049498163217643bc723415f8eda1d9c937816902bd35561dd959a9a9b468c57147f38fe637da695c75d11d1344692287aa99c31ff47cc4ccb8a6233a48c4864d04aa486a1b6c09106d9326e49d8934916b251c4788eab0ebe22d2490c9470eda3ab424d8de0916b5a64255466591f6251c9708457065e24848a089250c1222d46168665070e125c86c49218e9a24842554c73928e182c40195a111e23fc48a04c698c06178447348b58c12251c1c4838f092a125c61688b50ed9312e880908c985b0cbc18888ec916b182464d88ed28421ff445a4c2b878612a2596c78116592fde27885b497d7182c6f04b2d8f063b5a533c4cf1b9d286e17097a124cd28564a38331065e411403d95a5041e1daa4dbc61f222524b63fe8a148e534f6c72641978c2e1b2486b857909ca065c886460dab42567c96b456b927a3dac4ce8e0b0e5224b49cd832f043a183403b92ef0ad52676a8e927f002e4a7c0988281255219ca4cdd2c909e61a8c96491bb0b5e1c249bf81ad04a6559a4abcd9b27de3dba498c3bb2ac60caa32cc7fd1f86409c44d87a304a64b1413f96630cb2578c47585531f0924be3fe8e770f4524ae82b95cf02625232035c4f100d524a627b84ed247e5cfc806418b9252062c7cc422f9f861ff4b07822f2bd201ec0c383ea9253415c494818b8136062ca6d83ea925340b4ade9270923704dc53487fd1146246c3fe87a31f8604dc494933f2d5a415a494c09f113a29443e4491ba4523f0c3fe844f21622b5ca6d83eb0316062481695f100f6598c2e89046914713cc3d14291826e03ec9b0829118d21c040548f65293a094c3cf8837a98e3d6223bc6a109f23b3cb148ebd0e0211dc03c87088f83267406247bd906e20d42ea47058c0e5cea375c05b04aa094cabb83b9084e246c380918723ea286c8d885af27821e8ca51838b0ffa4922230c46104fa0f1c1c346679286109c02d9577124a06dc382807904b2482c91294d08b6f0a84136822a8b0b1bacb76456bad324b6a264ca970c0907c60fb81f11c910ed6826817b2c250e1600c8f1900323c7c00c8e27070a0ed426488fb17aa240c5de856b17461b5400c8bbd0e1e240c5b68bd5107a20ec52f861f26de1364285456b91ae5cdc07d82e1046a15ac90587588ad744440ab92fd0d5e299a2a4c51120c5142e47c90d7068a2a9a1c2c019070a0ed63eb84c8870b008c00c89e7070a23ec58443859e4222dc3f58ded02160e1441d883d076a132647d8bce876b1c3cac785d50c3e55e4289851118ba2ad444488d1044a48421c2c8fb17a9009e01388fb12024c9a18cc0d719c5009e48088fb015a00645e78bc70fae009c43d88a31142005c6fa929e804f02b4417844b043a009c94f9225063224ec6c8809108ce180c96688e70d4a201a18cc44b015a23ec48080191206087401383191702489458483b5253e2f545e3883b107a297c45b8bbd29d25d2c1c2801709921b5436d8ba30ce23c9c4c78b9301d2012c59244c9843a009c94f88b711f6240400c8bc717aa20ec5c08bbd244a53a4ba58b09070a005c4818319076a2db46bc87450bca1324537814d17460414793838f1256201c93d44c98e26))) (q (q (ReplayFast.packedGroup 6 0xed65a08b8327be04ac1da428991fa01f447f93df05110b8e47d88ff00fa368c1718f1116822e0c5b783ef06ae034450541af8c16075c3b881af0c950b8e47f807d1b460b8c39c80d11e222d045c183b5aa4a2dba171c8ff065101f647d807c848f25d472b8e9b0591078e5da8b63169a592c5dc407d970623f47f1807d1c9a1bfc21881e310da4b3c1238be505c65cdc11a83bb0b1a10841da8437177e2ecc7a28d36876b298c5e48b6f172a2ecc5eb8bbf12121fbc3ba94b285c723f417142bf88f2298c5e48b5916de2ecc5df833f21420f6c30f8f0d076a23e415f88dc85c701f42108e4d0dfe078c96784312325091e50981e391f62e0c0f1807d1c9a0b8c37f843108420fb47f1824711fa0b045e48b6f17662f5c00d8bbf0eea187c8568f0d11f215c41ec86d085c70b8c5c14323907a407a171c07d05c60c8c47e8fe303c63b1c9ac865306de10841f68b0b16de2e545eb8bbf03f20714216811f164d10b62f487110e850c8e0f1807d1c9a1bfc21083ed1fc61ae42778b8304323b1c1238b0b16de2e545d98bbf08761c3c6f687eb0cae1424002424796164a6423d41e380fa10bc2168cbd0e6a0b8c03e8e4d0dfe10c421083ed1fc6091c47e894110d618249ed86750d3e4d640f18b83116e0dbc5858bc916de2e545d98bd7087a10ec30f877504e234e447c834707ae308c2bc85771e0d078e5c1847908f60c5c0f388f111da1db42f087332e2e078c0f08d64848f0b8c1b7807d1c9a1bfc218858d08420fb47f1834b0c821444144880d17064e8cb02935917b62c2c2758bc916de2e545d9843d0876187c3a5808d0fce34e44d689c108e611fc191832512de091c152817b22b250b41f044738e9611cc0f985d51ab2230c67b850d14624ec2320c07d1c9a1bfc21885a78d3e162e47e94fa8a2301f4726858d07da3f8c9d1935917b62c2c2758b8308f211ec0f68f9889d72e545d983a38a121c6474942e391f623f4171432986522e0a171c2e300fa10849f483ed177e2c2c5268b8285c701f42108e4d07460b8c4a093db008a1a7c19443a3885e10b465e42e380fa393437f82e30e721a7c323891d14e10b8e03e8e4d0dfe10c42108fe305134e8cb029359172a2e0c5858b6f176607442d3407d91fa01f20eecaf522e62d8203ec8fb00fa077407d86af212a104c2c582350c9a133c17141dd80fa0a2484a858b0746328428886a10c9a13ac1b588c5049e04bc629866d019e14840ee87308a230e8c369807d0512425432043a380fa0a2484a858b0c9e0dac267823505c72f5c5e48ef325f90a2603e853905c60b04288858b05121b4c32280530d0622dc89a88ff177e2e0c5e48b0b16de2f4459381f90d3635e4a588faf07451a0e35085ab100a417a144c07d0a22162c17180d11fc63b3c267801b226a47fc5df967d17062f5c5e48b0b164e2f4497e81f9029a054c08282892ade314a288c2e3225a01f464286f726963b3a171c07d05c6162c2884641977e2e0c5858f0d1af1162e49c96a9129d144617188ff0c8201f47f1801b116e3adc29c93590b162efc5c18bc916162ecc5b78bd11e1a07e430f87eb1bda34e462b87432086042c28889f50bf1162e75b88010dd2014c2c58f5b012a339c78785031d262eca2c5c58b25b2161a320c2e301a223fc782804516162ecc3418b5885c701f464286f700fa1aac530912900fa1bdc35594fa80fb23f447d807d0e021bdc7f182e311ae470496484cf11fe2efc9f484e914c62e0c5eb8bc916b22dbca0287751d7652ac10d92fc85c701f438086f70da619041b784e91c7e133c322836b046a0b8c7fa80af1e5d3fd6171953325fa53fa71fc07d0dee19041b786d31c7e193435c86531e5f23fc7638bbf164e2e545c18b0b16de35e43898711023d38fe068807d0dee3cba320c07d0e02328432088c586d6093c9de46419fc601f437b8701118a328432088ff1c7e3fd45c14e3fad6a14ac04a824f1b31337e2ae8e3e918b01f437b8b0b177e14fe5ac9173176501f647e807c85232e2c5d49579178101f647d807c8427337c54b40a98d824fb203ecfe30522235c47f807d04263b1c00d8bbf16162e545c18bd703f223144328b270ff61a64628810501a202a4903864f046a1e7c26784f32a4e51e47e28df72e1e096c29f838f2a2a1cc2462cb9511ae2c2c5df84e917921dd446280d10c9e0dac814c4cf2661407e120879285c72ee497e8bb4842701f447f829111ae0b8c39c869f01fa17343238213099e29c448c90090ed24b849928c8d2b22391c9158094a01316a4309407d8522235c03e86b90c960344797cbbf16162e545c188c583f23144593407d8522235c9d188ff1fc60b8c4ea935916162e545c18bb317b62dbc60985a712722c9c48c804b064a48146ba823504b602a48c487ab118a01f472380d109f6079c8e296f3231d169e30f8bdb17ae2f2499288311e9634e4bb884d3295250ca176c5a70b110a4602282ed052223fc9f8832885230bb4022829111fe51542678329082608d4274932286532d64585915317650a461768f2f05224d92176c2ed0d3e44b432384cf264a1a7c39c80fd05b209546cc42eda59e01147f18ec71e5e23fc9f48ff50f5a2d645df8bc91616298c5ca8b6f17ae1dd40fc87ef067e293447c83f307e23aec23e83df05da282454b8cdf04be20ec88083289feb) (ReplayFast.packedGroup 6 0x17dc21d929480bf221433d8c570fba0c943a184030e96268c4f8805f00ca0fc412e847f059a07f414d912502861ecc8e7405f8baa1cac39887e0804323fc5b7807d174a2ecc33d96d717b62e0c531873906de053429c873517ae008472a8bd10ef61f746048c5d18ce565cb2b8345068e0be44ad831d064a1c52010cbd711fe01f45d28bb30cf62f6c5c18a630e7213840a685390e6a1ffc4028c7b164e325c73487f7032610bc010887b220e594c2de872a80431ffc6d687c70042017c28f8203030a56ea402c7ad17ae2dbc5ed8b8314c60dbc29c812b1682352441383ef0f0642fc1ab854501b623444ad8b2712d226e43fb8325009e3de2395d14725010be633d936d118e11cc2fb914513e21cac17c874a8e732fa447e8b83029a14e439a807d11fe4fa45318bd7174a2f6cb6b8bb316b22dbc33d833f18ba23e44138dcd228a34347188d431052045c3cd895312b623444d389b90f7a1ce48f982728f37220480193c30fce256c62f811720c2197237fc6ff0f3622a4970479b8dfe46847dd46ff8a4a410437f45bd8b7616f4863474387e611fc0cd819f126d100e395840308f91ce618e9599229653d2239d36d08e51cc62ce859f1aa5138647e814d00fa23fc5d28b6f09c22e0c5e48bdb17ae4a1c59344e197b62f5c5c185390e6a21fc5938bc917b61fa45eb87751062298c9928c0109b2138411c8e150bee2b8c4f846ffa5c22fe237dc12b1e951b463868c648d5f23e4a608c3e829b23f40a6454392de35644614473a502231a194c61709c2420212ec5f712de23220a6cbd711fe01f45ed8a6317062dbc5d28b950d221fd419484732cae413c368825d17a21dec2ff87b5196e141c12d8543086e10f421d888b0bb201745a08cf5071e0e1c58581050722037c0f9814c8a872e945c18a631f462c9c1928fa122962b8c2ea425d80fa23fc3578bdb065211cc368836f172a2e943fa904f1706595c3488b6f14c61eb47d18055164e0c9488385eb04ba10f421d87e7111626ec6dc85d91ef211fc0cd819f2291097688385eb064a1fd4827965714c61e1c39a8f63258e11f48a585431b721814043829f05fe09744d289b103fa092c90246d1972a1fd48278b8316de298c9f48b59164e1aa61ce8e31067e0c948838a9104c611f42f58db92cfe222a239c329172a1cd447f8bdb00fa2e943fa8b6f170621ec9fa955910fe2204239836f1f46015459383250a8610dc21e86a90fce26a44dd8f7900962c2c67a86d08a870c945318f63258e11f45a081e7198636e444581ed16161a9c09491cc88e72dbc5c193e916b20e7419f8e311a1a096c3e88503164e0c945488f6304be11f48a583f12cfe0e6456a888a86532e5447f86af17b601f45d287f50d222dbc5c18a630f0e5b5c9b48bb30f5a0ca4b2b904f08e60dbc7d18b27064a441c2f586fb0e5610ec3f3888b137617647bc854326551bee88385eb0fea0c9482796570d221cd48a28f630bb2181423e89a51362100c44581fd053e0bfc56792048bfb3e5c5a0447396de2e0c53193e916b20e7419f8dcd105245144138c3a86531eb45d9807d2dae2e943fa869116de2e0c39a887b20062204194836f00423e8c593832508e610dc39586a90fce26a44dd8f7900962c2c2fe86d1968201741f78eb08bfb0eeca4e93fb07121bec43785fd290215f45fb4473864a1a4453192c708fa330c6dc93c308071c6c0e08d7086532ecc5b78b8314c64fa41948b59027a0e7419f8dcd228a38c44148d0d104e0e642394021804209ec68a922d0a06545420191ce8d5f01f4af041c7817e071c1af468389a215e4828466f968e2d545a990a9169119065a08f97191501f647d807c851f0ce41fc819b06ad0a1e143828f198e153c222911f0a3117a65b38b6916224c4c5a144efaef22d9a1d4c43907de13bc85083a90c4e18942f3966b1c4117864c985d48b5b55e45d9458b867651ba2bac17f251d155e28785750989151621d90c2801f08842d6800f12b60c945018e3711864db442a45118ee61a5c02688850bea056463a81f089df0fbc85083a91b9a3e242f383571a5202dc7104473822e258a0f8c1f10e8a1d0c36d85d909110bae11e82ea88db1b6c899442184d6337a0acc84512c102be0fb86db015d01f647f807d02b24d3a181cc6b1c1e14947f581311a2a1cc4097805325190b8e0fc81af2b1e477c3a141af8dae52c20b4d2f32759058e2a285431da1056647d82e30dee05644a084210e721a7c2e681af02d2058c7a0886519c20c0c3b541af8e721bdc3ad81af0bbe155c07c8a6482c71084171815902c605a634f86f70c8e1ce447f894117de3c5c07c84c70a6229940b48d6a82c701f437b84210d3e191c267815905c6250447e8163098e19bc6b5882f09d237545e4442182b223fc47e82e300fa10844328d6b1b5e10c65a08bb316de2f5c6c98bd0835f250437b86ab035d108603e83d991fe23f41dacbb3179204acb898bd68513576c335415982b20a2439c415982b21aac849828980fa23fc06883b484671e6c99c415985120b8c37b88ff07b21ab4b7b8a0b274a191c07780f90f3e13ec91582d904660aa40ac846d040e5bca1ecc8ff00fa4e8c5a08a6317064f7c5ed8bb3172a2c2c0958b6f0fea187c60983ef1a3e13ac47c90ed06ae0884343895b11160c7421d94ce85130a2435686f70b15)) (q (ReplayFast.packedGroup 6 0x2ecc5a08b9516162c9c1938f510f021e0c6918fb51826042c06880d50c9e254c26786050be21592085c04b18a2053c0ff810b116508ce47e86f704661a7ca7d423387b208cc01086f72dde016c417823517b63cf4bb08bc884671bdc010894504661a7c32385a7190a13ec77d8885995e45022d3c6f70b4e08ca437c82f1e6d08ce01088fd128a23fc43788811b46052c5b78bd72e362d0479a8f890f062d641d38bb315b22c2ca1584430222393c4a980d52131052e0108ee50d5a08cc0a54881938e0082437c8fd238121565ce8c5d173d135630b86370c6a304442a84d50821217e2ec8669087e222c4d9837704c6092242ac617182218dc4a994b7133e3832422d75b17990476389967f0e7d02e619b94d90daa3eb465486171f12373447c895b12a614ec4ca899f023a34848788489017113862fe8ca909c109a67bb885f11f101a636a81f50c6a1c3c6f68d85186e01a445e422b84d208aa3cbce9b19ed1e3676b878d06b11b9e62e8baa8c833a1447c44898e221222101cb9d162e4c5c0238ac0804323ec010405f99522ddc5d38bb716362eec5b18c5707660c9402f87430806080c614413f8e1e1fac057813f202e262a30ccbb9169a2edc8aa8b628a871b3c40e83e288ab1dec30c426b8c2e34e40fa863509b218dc65483291ab6536422a877315c623e41a3895b111638dc6828543015e09aa22acbab0e1e37b43f58d9f027e11522e5cb6b2a862f32195c58506310c1e4498f2a8237266408d41f78b96551203ec1f707e611ea010c8fd004101a63738a1c8043008403e8df90c820c1c0348865004201f447f8b83174a2f5c5df86d50c2e2dbc45b86370c6a53642678dcf17a21dec62e8f3502560d1c1a29629164e1f94972832b1af21b2482680e50aee496a195cb2729b21b54531836f1e1a1c3c388832b0fce1c0c585895313f207e408f84d51fd11d86a9380e48173185c05c4641804201f46fc830700d22194010807d11fe2e945eb8bbf16b22dbc30b86d5067e31745e885f994ce18d2034c07d174a00845df868d17922f5c3ba8b8314c60c1c30b86d50d160ca447c86350c6e13642fc8f13168201a477984e08bf302ec5df8b830d1a536436a8617116e0d2c3208f8d1b1a1b242fc873c8c8302ec5e48bbf170622dc78687110c822f447d18a6305de01cc593464197922e0c45b8ef31f461904177c1f703423fa423f847b13e20bbc3a54641972a298c45b864103f249f458546418eea1d148ef883d1a5e1e4a270c4e10e0e1dd47d9898111f20cf4671863906a24bf230cc8f922fe21646e691d086471dd419145f98aee17e4072899113f102e631b80b921ad165ea778feb284d13866a8861880d353cc0344029805a00a40158e67145d0e9e6628a2e863b1d8452343078042006a0b0c8f929821e5a010c8fd0041037607083a702c20d72010c31d0042250403e8ba501ba2194270867b0d221a543f08bb3172a0c1c58544e180fa2e9430b88ff17ae138409585970c3731745e845978042037447f8b6f17061904270c07d174a008406e88650c2e23fc5b78bd71706298c18e935f09c22f447d18b270fa6200c3bd8c5d172a0d1c0af8bb30b2e2c2c025842f1ffa0c7c71188db046a0b343d593ed099e1ecc2a645978d4e186a217c61700963ff431585650c6a36c42cb842e8c57136c268842f9a9a17520afc5ff0ef6185c286868314ea50f438d85b081bb2f5c03e8ba517060c745e4877501ba19d433d869517662c2c47f8b6f0c364f7c0958b4107de18ac47c40dd80fa2e940108bd7179203745e888ff108a185c5b787d70eea2e0c531831d128223e469c8347085e182c42a8b272a1a4b944358bb30d4a186c2e696e716164b3438e95130da6057a435d50d0fae354430b877510d61e5431c863503461dd401994b729ad21ae26c8ce312a62a9c3708e4f21ad21563ba88051e662c9a217c07d174a008430b8bc912822e54aaa8d0b0c6a20bc3698925085e3932422cb6f0fae1dd453193df02562d0447c8fb31aa21c1c7e989810ba920a619e8ce327fd03765eb8bc90eea01f45d28b8314c60c7401088b70e6a3bcc59387e11aa223fc5b78f33152a2d0430b8f4b1a720d1c4028829172a5554a78863507761b8458585d901b920a64a0860b100223c496895fb1c9a554c49280d11ad120164178a650f22064c67147e18cf61a445d9875b17291ce612186170eea3d2c19d833d0e0e1e542fe8ce2860f182c4018dc7025223c4b8b8c93060d138643284e08e634dbc36990b91249186e67a83bb1dd9186638385d48bfb185c370913e885f201c968431d91fa01f447f842f0639138663d95fa885f23fc010807d17062e945ac8bd716de185cb258bc919164d7c2fe414d8dba3b5a071cb9f0eea2e6a010c8fd029a1384010808511fe01f42178ba51e262f6c5c18bd717a22c9c5b78e5502562d046b987dd064a0fbc1ab86190c36038c9b68978885f0084217814d0d4a138429c873500fa02145ed873100a6298c5c18ba517ae2f445938e5516161dec3ee83250d2a1ed42819657220e17942dd86170ace59342394731a93a0cac43784f72c511c565d28bd717a204aca87442f91fa05342708021010a23fc03e831d974a2d645eb8bd118c22dba042c6a50ffe0212010cfa311fa008217cc32500be1d0c20195c50407441c9b6847323d2) (ReplayFast.packedGroup 6 0x2f5c5938b6f02562f445ca84d718ba3ed497285ff13fe076c6918b0b08371a8c20d41db8c4a189c4ad8955296e12240ed47ed8ef63e84a5b881e876b23ec47e88ff0e2a00844a18ce1191611640988e6104ae0dc471d80751dde488a052c8ff11f60d4c47e8073076a23ec45b802108e21d1c5e48a63177e2f5c5938ef316de04ac3ba80a504862e946cb879306461a84351883b172a2c2c4be89d91e92549a1a9c35316550ed647f88fd11f60ed23c4c20908b212b2380ca1f1f9e488a2f9c45109550e5630b8d7d0dc21b741ca941d05962902259cb492a262bca148c29117690c665d69531288d01ce47d8072850f1aac2b740a58d1a1ce203fcad315f101ce01080a5177e242403f8ba500e655dc0688a6e828f0efc10580f702e903d63fb85f5009615943fc84cf1192306ca444073964e2d641d0807f014a37e45ed87f7174a01cc3c38909177e008430b86d514de18d426780f517a2099c9898bd72b0640dc3d1823510120a5c149802f06422c2c2c2814101ae051c1bd8ee30e8a0d042f9841081eb00842138bbf174a2c9c3fb8a6f01a2481c6fc86d503ea185c5ac83a10f0e298c23887ad00d22ecc79888ff172a2dbc2fa8cc31b4e0cfc3a2870d0e26066c07a813d048d03d65ca8fa5161501fe0398021121202945df88810e02221447e891916162f5c593807f16b255dc02d83b901a203f411a825319e6403404a8b95058233045d98d13291901feb3e8bdb0fee2efc53193131d722e542fa804b08da3f14838854f099e12cc3d5864f046a03447d59527238a163412f94ba80e724245ed8bc900e6008402d8235189e3cf2039c0a5050e37e45d28bc916b22c9c1d08bdb0fd224245df8a6300421a2c30b86d514de0ca45ca863503ea00bc26c8b0b0b0a035c0198c4f06322f4403f80f500e6211c3898d4a86332d645858ba50c2e161436a81f5164e2f243d688ff16de0cfc3c48d39023a0c643cb9650850f2d645938bdb050e2f449898f3c850f00844848427050e487458542878f5a0294484834b177e2f6c34d8287101e3cf2143cb59014a2efc5e48b27074245cc34d87ad17b61fa40108471172a17d4025854f0aca12cc47f8b6f11fa2f5c4188c4f0fda3d4c14388c892130294bd348c5820a43c2442c021077e109c87946638d46198a438d6991c2521be582959d160520765a9917317591ef6877924524491e76b4c93fa8f1f041412d92ae8cc726ac5d745d3969a2bfc24c8ba68b8f2f0c5c792df221d150e5b28b5f1a162d7214fcbab0c3e20aa052c021014a19d42a188fd11fe0a7c5eb8ba50c2e1a5433d869116162ecc5ca8c191a1204ac30d454391fa02942a18ba50d2a2c2c3488b95164e19ec5d9802118322d045e48bdb115a2f5a2a1c6f711fa029433a94fa88370ef47768f80864f2e843488b90853f00844a286f7190a191c73884fb110908cea3b8f1c838f1dd46f1886f0f210296119878f11fa23fc0528ba517ae2dbc5e886170ef6071c4628f351681071e3bd8bf116b105fe5a98c5d16a102d69b38b68814b00843c788ff04661cd42388a63174a2dbc30b80b5014a2d040bf8085064e2c9c02a8b951afe2424585417f804225143c788ff014a04ac5a080b504662e9430b8b6f11fa2f5c5ed8a6316b202147888b950fea30d43c087830bfa2c9c7da829f038e05fc22285431c0e1b740898e9c853f2e545ed8a630aee17ac4e6870d0b8e153c0258b0b0422174a0e3c1c71272060414f844307c5029605a80210f1e08cc5d28617128a23fc5b788fd17ae298c39a8471164e23145ac8085067e0e845ca8dcd1f1221c464b80a500ee064c1078e7128c22c2c08a895f1352106c06892d318a1106e01096ef118a109c4a2915b240e1e7482b852d0cc632543b64115867e185c0c0810929c902d63c78233174a185c47f8b6f11fa2f5c5ed8a631766247459388c5168204ac193882711f217f47da8783022a106c5ca80b51c2e1ef205ac7ff05d20a7c834835f1f0e13b405a41158e36475c6df8b2d022a370a20dc61711f21e0c7da85fd104e298c20d881d053e1ef64e687191271106e30b88f90f063ed42fe882714c600844a2873508e20d7c06d81810836042c1f18b0b086e42921afc8d1296e1ef41af49398fce222c4a985d90dba304248ecbb311fe2dbc47e8bd717b608cc5d28a6316b224747888b4110470cfc30b88271b9a17f4ba9893911a2256c3de93c3038e1c642bb8823053a27320e3c8d10f7a256c4a9833f1c421f9c55583f726b60a7c1f194b7038d24e608b909a923b00843c788ff16de2d6419f8bb304662e9430b8b2710e224743ff803b16160444a9f8c810cb921c6010861710e20954b7786d31fbd24760108945192e029403b8e7128c21ada484c0e11afa012c36e86e112fa428c2d148c580422514213805b07720954182820f01491e3e47e878e91872bc45869185165d1e3e11988c3174a2f6c5e48bd70eea23145a086170f1d2316418802100b608d4bb048c397922f5c5ac8233174a23fc45ec74116dd22ce010842711f230741b286d3046a52b4b77478f9e6a23fc5b74455aea6115230ac4290f25169e5988615166510a6417878f1e9a24921ecd435276908ce01089450dee08cc64283d90d3e3bec16c8caf08510f660108233029625144408c850dee23fc39a847117b6298c79e8b6f0256)))) (q (q (q (ReplayFast.packedGroup 6 0x3a9a083c05b014a00844328c7300aa251447f88fd020e08441de8d7f1c764b7470196d715be005c753930d18d21c341c487fd020a40d46bd92bb1b7e0ce4373410780b60294010886518e6251447f82332542041c5958b5f16222bd45ae861701c235f436986e10dba249431c83ed09a20d748768d3e820f016c052802110ca08cc4a28107161a2c5c577861701c2378c1f694a71249041e02d80a50042219463992a111fa041c369838d192e0af419888b50ffa071c5cf92df1ad1071e47d9239254208cc9ac88fd206a0ce479a8c5d25ee2e32083c05b014a00844328c73254223f447d8945124a45041f686090102199475384970412075424d8ce1070e2394478825b0622491443d87d30f56133c08387b7196e4c5c30b8f8a820f2ce45ce90e51605020630486b712424364104849b28421cca02dc0a5020e01cc47d808100b62f22040c021084e1bdc6b594d505a9016e01080a5020e23f403988ff2e02071c0408efd00b62c8458b8b110e822c3a040c02104820b0418996ee80b702940838073038e0f6401088fd11fe5c0402d8b6916be28dc57a87750c2e1a54459832307722d0c6e688592a262014040405b814a041c039802111fa5c0447d805b0da6325c12082bd284a48e469c935906a62e7c5828b53022a544a1a9d3591e96592c1a384b280b70294083807300425c0447d96ef14ca083c1a9923900b50d4e33a90e72541016e052810700e6071c0108313058229940c9882f07b223f4b808d3900b65c647a588f9065a2e7c5828b530eee2e3c194811500663f6a160c021084e124c98a845725c24a720e3d703014a041c03988fb11fe23f40e3824116de5b5c1608f4b17ad0b0619f8b5884831bf40109701092655dc1dc93152d3253448d89557260e22748da41c7814a041c01080732e024f643f896d7128a23f447f96ef14ca083c80c870d038e2da45af93510eea0ee445941c780e6029408380212e022514b778a65041e40643868193105e4f643f896d711fa34e402d97191e962eb4781849307722364619405b804223d419f83470f261e4411a824119c6016c5a4410791f62f240838021014a01cc1cb823311fa251437b88ff206a0d4c88e869f058203443238da3099e37fc5908b11038e0f663e991ff297a13a21a9d035020e23f447f835316322c84b8a971286a700840528073072e08cc37b89450fe2090c1ec88f311ee0d4a1ecc8fb11fe1bec79e42c180421bdc4a2869f0582299448f820f19061dc497088e110ed0b0637b80210d3e191c88e94d5072e2514492914108560b043498f391f1e125c0ea871d254a33a2083c07311fa041a1a9c6150f29041e1a981072e050d4e47d8bc8820f40d40838db7066e3ad4ae94107a06a1d1cae98db70fe240d439c86951ee223fc083412b91f2090c3ba83230f2a38741ac84dd07f2404c05e4107814a00841088945020e19d4095835316920ef496e8e0300721dac9708ade86a73ad4348867b1b460ce45ae94cd077a00fa095c02104222ca459883bd0d22380c01c8b2e820f1dd43f880210422251408382430e721e543c98b4916be0ef419c8e030851041e3ba87f1004208445948b3116560ef430b8d511c063d2c01c834700aa2cbc6bf84df1f522ccc31a86830dc200ca000c33901c21a5430b8d7d0dc21b747c486391f6a0d644be8d3f134a426c000810703fe168a052c0a506a600840958881128601ca095c35300420294213812b08e201cc45b88fb11fe0f6490e83911792298c5df8b59164e3bcc79e8b6f16161a6cb25861f0c4e18945d983230dd617e45e8958f226a2e540258f910066312a375c353004223ec30f8bb3014a109c90e8b0b11fe2dbc7798b2702562d645df8a6317920f641c888b708e21c34388866700962e5489a86a11b9206fa333c6250c4e0cfc333837706f2098c12f810d1fe1199e222844315562af4a5a895a8bf30cfc1339211182a4b94a7b888715562af44ad84d784720a4a1a9c8fb004201cc4a180a5084e0d4c43289250256053447f88fd177e2d645d28bd716de185c19f8c5d17a2322c3fe892f1b9e094c63890571e62140c7869063176510c630b85f886a704ac47f88fd17922d645d288bd17ad0536a77803b284d02960958073014a008443288ff029a23ec83e96a91b463c441a98a6316b22c9c79e84d716de2f445ca83b598ba189c31289ff12b617fc10acaab182905360a688fb1bf1053647f83b511f601cc05288fd10ca23fc0958da30e2a373c2678b59164e2e945eb8b6f0c2e37347c486390c6a3ed40a6412b80e6008409583b907b2085447d957701a210c2249c0210772016c21389432942129c198920a88632efc5d98cff17490856039812b00420ee41ec805b084e250c10a8865124a1bac3de8e3b19c10f6601084271286487478090aa842b0084039812b11fa250c1dc88fb00b655dc21383d91c4e1ef402994a30262032410a94d1049e244c03b91870926249441788d911c22f245938ba52d922e549d3856887b300841dc805b0cce23641ec412b91fe04ac1dac8fb06a504ae03980a5025623f401088ff076a23ec83e8430876b1d1c03980a5025600844a1886511fe0ed46458dcf046a23ec2678bb316de1cc45d243b591fa23fc47d8714825723fc47d8353155a01cc47d8021014a219447f88fd0e8e0ed483e96a914c6) (ReplayFast.packedGroup 6 0x4bfc5da833b166d016e00980a5284e10ac02d89010c2e0d4c0108b932d9a588c16a405b80260294a13842b070e016c3f78b9480b743f4237802900b511be47a8492814b02941ecc747085502960528081966202044808ba4814b0084009842b014a2f1c97f8bb5067740045b280dd920a49e2052c021002610ac05280dd0d1a2ef45db87d70ee637e4480890300320f64b2340dd81ba240430b8e2711f22404481849681bb0e1c87e80dd27a6124c0ea805a82c3395c3a240dd8042376487e88f511ee0cec19e80dd19c61f5c9dd8634814b004c05294ef24fa2f7a052c013085611bc48089030c2e125c0b080a4892f008419c94cb16da29bc00c834f121d11be215846f070e43f461a849391e61de43bb8abf0f1911be2158ef3004223dc47a80dd17b910ae1878b408853251c10892dd1cc50b062068fd081bb3ecc47c90fd1bb220a2009c01305822e6c0108a4316622e8c5ce87d701b9109e3eb88f921f60cf403385d513f223442fd84d30a0e151a20cc90316c90f663c883fb0c62378a160c2c107b2100636f890124f10f6601082c11202004c713861708960e5e79a8e76871b008430b88f909c20cdc34a951116ae55ec58442c19792004c0ea801316820e1c3a38bd10ee6298c7d994a521fa37642ea898111f20cf4671910b0f29016e7d9805a83ab1f5c5e8414b8d4a182ca4d87710eae4b8202dd0fd1bb25294a0d85d48027008402d844b12060b04009805b0896240c4808617014a112c481814b0c5a2d920a5c44b029624041a941618c5a07520a5c93b1136240440086b10c162bac47788e72b4a0b7c607876680b7008402d802597462cc4040862d0049016e010801302c21d1c02d8691029649f45c98b8b147e01ac58a414b80b619ec5d9406b8fe2090c7d990fd1bb2458cb2d85d519c64a1202dc1610e8e01ac009814b24fa13a41cb862d00b605843a38013029649f403584e9072e18b41c6927d00aa24146bf8b5d1b024f54b59439780422f1c5c996cd1f660084592939d22de3ef461f8fe522b2440c2cf82cf1dad052e1c38013063a052a1c6c13d116e0c4a1c3c02117b90586009816100422cfc5178013029704f445b8e4080d700840098b4100d61a441c3927d02962e4a1c3c0210cf659b4a888ba91fb220e48988b1886270e9c720406b979201ac5a0831306a7006427495d72bbe3752189c0130032243c20292790da600e45be933d162501ae0108b4100d62f5216ac7ef0d5d01ae010806a82c319ec3488b3324fa2cba009c0210026240c225816105832e8c119c62d16bd0586481890102c2112a0eacf4b16d1058630b80a50032041c5808b0521b62bba083c6df2279029601096231e6a2db2009c0131749020601080a480b724145b2401380b6004c68192a1168222dc0408107144e3902083c0e122f102060108d03020d004e5a080130102052e00c91d8810300845ab96232d41004e010805b0eb64a84040801314862e6c5d18b850fde0376655862d173e00964828b5e80271d6c01289050042004c5b2862d178d004e06e862d16222bd40098b5c81bb0084ad68b08804b00843ad802501ba2c02012c14b003200945828ddd15f1009600c83af121e102c20685c71bbe49e49ac80250ba9052e0108107961203760708d1c8103008402d875b2542194c3d68735116e2cfc59b8b3115e22cbc3f784df298602044498b0d1186159403885030b7627c43e890411a2a278c7e58519096204ba040c021166e2cfc00c8fff1a1501ce20c85f2804b038401289810c7218cc040405b80b62e945a093d91e2601cc6ec8b8317925b5c585840501b901ce0108bc700424f64584939d170232cc0708d1a80b7016caea82331126251c400860b21c623bc473825b062e20bc039814b23b22e6c0838b16829700845e38b25020f1fc4121829280e7008459f91d91661016e010847100b601cc052cb9b162e2e7c0719309174501ce010807317aa2f0c59092df003244c447a91c280e7008403980a523b22f1a052c02127b21dd48988b25217a243c205816115de020647c931d06760cf4671407380424f6400c806b978e469439c8b2480b7008459f8b371ffe2cec5988b330b4e00640108b3f15e228bc586931d0802243cb4f87f128ce175420794831da10086039802100d6109c052805b10ca31ccb778c970662095474a8f7a80d70084052805b00d6020455b80728103029402d806b02961bdc8a1406b80e6020447f81071b4623ec0358b4100b60084052886518e60b044a288ff11f608441c68c97066212ac9b9843711fa07543538f0925161d2433681051c0e2d2430b817e858324bc6388dce80d7029401080810422016c47f81071b462194639806b2282436435381c703a909065909155163d075647e88fb17ae5b5c30d41c78ffa534a040c021014a251402d88ff020e368c4328c7311fa23ec1e18241124a450404081c703aa2d7c30b80b483ab0084052894500b6219408383c3048224941f68f1103aa2c3458b8ccf15dd090602d8865004202944a288ff11f60e3464b8e03066208243af84a7251611ba0eac021014a251402d88ff020e368c788886518e623f447d87870e6a11c4492914107da02040e38b4103aa2e7c96f835683ab2e9430b8c5d1606294c00041c7814a008402d8865228218244a289250ffa4e8447892e10936)) (q (ReplayFast.packedGroup 6 0x163e010858e831700840c5491f80423c9a48ec02113351176010845c920f0084483470980421c22385c0210e151a06010868082af00840ab4919804256d2489c0211c55242601094e891ff0084abf48fd804255f247dc0212ae123c601091be91df008495148e580423f5a46cc0212235230e0108e7c917b00844a548b5804251aa25cc0210971121e01084869167008488a48ad804255a2446c021278d2216010968e91030084a094877804249ca439c0212ec52196010928290a700846c5483d80425d2a008c021002120ee010917490730084b62483180423472414c0212d71203e0108aec900b0084b6647f980424e2a3f4c021236d1ede01094628f2b008465c478d80424dc221ac02108691de601096228eaf0084b184741804258aa39cc0212ccd1cc60108e888e2b0084b32470780422b6a37ec02126011bee0108fee8def0084aff46eb80425522373c0212c051b8601095ee8d5f008488846838042537a332c0212a2118e601095208c670084a71463180424ea230dc02125f1185601092f48be700849f345ed80424c9a2e3c02126ed16ee0108cb28867008421945a780423b322d1c021234914f60108e2e8a3b00845ea451980422522283c021129913860108b5689bf008459f44c98042254224dc0211611124e0108ba2884f00845ec43f980422f3a1c6c02117790bae0108b9285bf00845e3428f804221ca11ec0211649070e0108b6c831b213c9a6414b83863ac2024c021071a2f1a009c0210296004c0248b3682972f24009c0210052052c16f8013179e18fc5db401380420b7c225814b0052004c314828f047a2ef448080210fae2f640c689e70ee64c9c9e392f517aa53e4600897105d50f9e0108e76847b1f5c014814b051e279c16f844b07ce08f45dd43e78db239d41d6c903276d0a3e010801302960b7c22587d7120200a44f383ad0ee60e5c30f8bb1177a240c5b683e703261b6c1fc8d23051e05ec0d38b0901a2355c7b285af0e110f9e0a582df08961f5c480802913ce0eb445b8492875b00646928cab17710b7e0a5838716820b7c5df432991f2319cab9858a84df3a6c13783e685bf0084316909f2da234920f4c0211d55052e0a5890106520b7c00c81e8869b02443018a4485bf052c009802908960b7c01087730fae112c39a8b25069a23dc30f8f2d1f250d363b9839708950ca60a5802908960ca4480801905be18b46ca890316210ca6010814b0052112c9ce8021164a24045ea847105be1dcc3eb8d950e0e20ec0108bd514be0e5c47b8355139e0fe44ff84c885bf00845e782438c5a240c5b3423d8ee643f44218db3069a28f448794af047a069426441c998ba3a6426441a38da607220a5cb4106520e1c01491ff0e6a004c4f390fd17a22c9c3b9824322c628f40a58b83080a37c41d68355034619d434f86ab11ee2ecc5ca8c57084d052e5e88b27048628f45ed8d95105e406c8ff91630c5a2dbc87e89e7101a18a4238894713060b7c2ec8bb3138a1a7c0a5908d100e2e541a1853d0b9a06fa16fc243203628f43b9806f22c643f430f898311f217542ec860505be162c502896b138a134c446908d009e10663448c5686bb10043024343928e225c47388e90c0607ea1a0c343068226ba194c38700520ca45a042a38baa52dc4c982a28653006471391ff226228ac6558b208297052c82286f510ba0cc41728ec5213a225a172c60b1c52052a16fc7730a3a565c5fe412b92060fda041c6ab1002182c194812b208a0b9416f88ef205a0824041402980520d74225802100932f1c316841880530d7422580490fd200a426f862d0935137e02484df06b90e5e010839689bf00842258b25115a5ada259c71f1c1d0126259804906ba240400c8d2512064eca259c35d09664334274889b1276182c51284d995d613048f3860e896701241ae844b0c5a00a424dccab1202125e4818b68809300841ae89012c46112c0098b25273a581c02484931cee0fe47df44939206008452f890117aa588cb03883b107a18144ef8671131e19a44e491a508964e745928795002618a4aca8b6d211a0ce479a91c31f124ae405e404980422c944808bd5107a20ec8d28a5f12062db49998fbf07f20122237c84908571b8c4864401952e23e21fbc62d16d50f66a118b7086bb0d745e4438d9a4a2ed21aecb411de600845ee8b27292e2f5c1a9c62d213d04ae4a388010652182c80a9044809300845ec862910a619a4302877513921e5484684cf00920a1c5c991590096162c09589ce850f200430582868347068c0d2835c80e7083c039433b8c1620046de432990021aac01c93af00a640b47e08e6b03f70cbc00b40a58c16200447340818c2e09a202dc8431775009601081fa80270084012801300b6020459b8021178e4bfc5da900101ba5982040c0a50026016c04086df1b66296c5dd868d01c329bc0708e40814b004c02d80810e8e0084009805b2c062ef45ec8a5f01023ecc34686170daa29bc2fe84e1065207d460886350bda2b3426c91692206254c1fb899f13da4ab2040c021167e2cd48c68b3c80b7020402d80a5004210045e340a580b6112c3a3805b120624042258013014a0b5636f9388814b0084b019623071a2f52035c7471681016e5a0874717922d0400983870dbe36cc52d806b1645004e010802507b20084009805b178e) (ReplayFast.packedGroup 6 0x10ac229922918550ca6104809d128e04dc53487fd2a9e2554483827b213a246c7c388cf267e1f1a186c13b02b7056c4834257813604dc3fe805504ae2944aa742578d5a1ff452a830d03c227ea128d78316b906d60708947002600fc53480cb0ffa062c0da82512452246c43a86f9041e5164257801711c257949304251802600fc07087fd0316241a0dad02d0ffa1f1c0da85dd0e6506d63568211128e4bb44fb830d0c06173caa340cb8026038401f8435019606d41948251078e1c84328839317f24a8445b935904ad12565288c3084af0e1c41d8ba484a3004c070803f086a032c0da8329129106d600987fd130e40b400b95cf2bd240ecb9695e3036a1ff447592151b9d06d643384fd1f0d032e3fe898714d21a7c7e3825701361c84784866d03be074c6e08955061a536c1289045033a01ec48381b501950c363fe8fc318ee237a12bc7fd0d3e3f1c4c3902d002e3094af48955120e125412b887510d203cc0ce42578ffa0c34af187c9114e3f0c475825705c21d7406544958ffa261c00b95e3205a2a843a98922886b004c070803f03ca0ac4194838702ca2d02194c09b0ffa261c78442b183ca251c3fe8987002e573caf48c6f242a3e1a0f2c9470ffa261c53481e5205a005c6708c250f920cbc4538aa1078610d20f2c69f128e1ff410487210ed619b48228c7703be551a09dc48f03ca015409d403f802600fc1588495070e2d043c388b717a2298c5c18bb3172a101430f87e30a1a1a14488890f0dc61b9462b8d070e3615b43f3888b011a1d2c2ec8a0d0572408c194456d880a1c9468290231d1d125601f8494835b06b45c142b1807e038400986090e420e1c5a08b83080a244436986df174a1a7c158856c8ca304c423183888c1300fc0708013070e2d045c18405092a244436986df174a1a7c010856d8c9603444074495870e2d045c180e10026123c0d6c6511749040e3488e40807f10ac0708735002622dc4a38bd114c62d0401f8bb30c3e06b40de8b270fca12545ca80550a1a1a140ec8b5918ae376c08282ad1616225408144958c3e0e1c3058803091e2e9436f867b26de35f42678b0b021e1b44a4f41ad9766187c531838717a206b45ca87e30d0a315c6ed8d07020a1c6c24a8ba50dbe24dc6b680d10422158459383bd03b22d6224acbd117662e542868735116e07945858b27055b27f4025826520661eea0d6c387091e2e9436f8d6d070e123c5d286df1006182c5d9949f0e661774b3b810e807f2d041c3842b01c200fc2298693035a05965d28107161500fe00980e1085600fc5ca8b41070e251c0b28ba50dbe185c3488d7d1616318c10892b70bfa374c608863516b22c9ca2c84d1066e0fb469f835482cb2f445ca87e3128e1a7c0b284170df24114156887506622f5c24a877b095e1d343af90d110f615b43da413b8412251c44a8e09270a04ea0f2c9470d5a22541088e0900aa48a409d945910d20cc478f8016835b1c8410489470d4e049ca2d876b03ca18240d6870a8d271c8410489470d3e1a4c3b597b5213915b6281919a895f12bc255844f078512564a382112e0e5164255801725c2512a0b2c69f082e251c67d8c8d0c96005c2288531065e05940398f8e807f25c4401894702d615b4029803f12f248a424a955a8adb05ac352848f1006182c4a3856d2e7a14843858017065e01ca4bcc947293e0844a2c92e092e308244a3860b0e421a943b742ad8df221d4822869f128e225c86886030e92005c156849f0cd525ae7da823c92d32d9c3f18b5c92a3317428e40218d3e191c27d8c8d223a0ac438e802119d2160c4a849638c5a28dc5af948b1075254642b8897105a0acc9d5494994fa0e1a0d8c1c303622d7a0b5c6a50c16251c8738767041e4b8443a832f17d5056e3fe876510ae56140ad4103889e251c10883bd255e4b740b584a9050206d408147a9971e4714582442b9a2e0e1a168cd730a39082e3f287e31629062e42b834281c32efc0708949070d03860708bbe82db0ae421585d481c303841c340f9826e015411e82eb14d21ff44c38f2b2cc63e14281904700f63da43d484cf1bee126c351820b01f2048c0b640e185a2004c45b818b12a22e9453180e11681062e00982d10ffa29a409b8955269e48a4692882f1236228c7e1898708a23e14117818a92ab1d945448fc892a32f7ca138d0929dd20ee36f86171afa3902168c95100261e1c5e88ba5070e2efc5319727168237e46088dd91076244416782d112aa2f5c0408c0a92ab22dc4068e8f0b3a2572119c233092525464a88387177e25264a48b4092a3004c4a88bd1070e2efc5318bb312aa2f5c4b0c77b1472257e33f8d2492ab215c6f39579172925465a0801317a20e1c5df8a63164e4d3c3f283b1172a1a5c74f890517ae17fc972895116b20cdc4a0495194c62efc1c38c631616253e02586d925ce34924a6d5931abe2c824a5c0f3279925266688b82928b401451c85d8928755ac2ff89419a4a1b6408e899692731b4c6da492f8c5a2dba492c93b0d3e1c7c522919b1ede174407f4921955e4b3209dd04504223824914807b13f604ec7b34895889e084470483bd2b91032e1f580cb223909de355860b112a4ebc01c919d041e014c39985dd18fa3b0c4a386ab233a182c44a93af00723b74107889700a60104a264021804209da2b5c0210ad5))) (q (q (ReplayFast.packedGroup 6 0x71c02b8a1701d60fe4813825b2f2e21a47b480510e6103ae30f81e903c9015e0e380bd00e600fc009805711361ff4813892d098221d4434820f1ed201441e181552b4a005c913860315ca1be493040519136598c26087fd15422b2c8f3805080af071c05e8073007e0c3c48080572dae03ac09d8b9d23a62c0a09dd6d70276505c5a491d315e504ee5cf91d3160903aeb6b89010276294c2418bcb17562e745a8867b0dbe0cdc1608051171a30d431692f7108203aa028c211127a182c35880392f1e014424284aa82775b5c09d814f0416317419e833714662d2c11bcb49168e057c587414f842224f430586b10072527cbc780510e4656942e19430827724045cf8a57175a2d4c1388337293e1c34ad282e918a9015e0e38735017a01cc01f830f1202004c45b848f04e204ec9d1823714a62eac5a88b8d16062c7c19b811100963d443c1878121e20a7c0a780571c9d08de9d1877b041608dc30f8c6718ba44ac19b871b15e62d1c58782b18a1a0ab211bd3a304164d645c38b4b15fa2c642ff83372ad6099c62e839f00963e24a938627203a08dc783413b838e004c05e8073007e0c3c09d8da304661ab4550978f1c1228542328211127a170c25583ed2a5e01ecaa388d319361d2473f42719796295c5d68b53171e076459042338c5a2d9a0e3c0bd00e600fc18789010026008c11996d7038e285c24984e10a3a0e3419b870f18ba0fe444d8c652cc508ce05e803f0026071c50b861f04660fe409b88c2846700fc187807309c20cdc05e8a170c3e07964808950838f00fc480830f017a08cc481803e817b02f401f830f1202071c15881e504e10ac601f801309820ac20b5c60b02d65684626820f0e150b4638f951d019619d4950866b12e251f20f2c03f038e1c7ca8e80cb017a01cc1878c45120624040f282d119322d9a168c77b0c5a30d45af41e596d22e7c96f8ab8838f02f4039803f061e240400981e5038e09c6249851d07f2185c20541e5927a1ff48138d8322ae018424a41c7807e0c3c48180bd072600fc1878903017a01cc45b813d0c5a591c1898b5e81ff382c93a40f99ed624d400b887b037a34c205ec0ff017a0e34009803f07620bac34b89010a3a01cc2708903038631241878c45047a1fec0e383f9113603e20e3c7fb076903fe009803f076224f438f81e50d3e547433580cb01fe22847b58cfb09061be443a8f748197408495b40bd802600fc1d8893d017a1ff44c380611c165ea400b40bd802600fc1d88073061e31144818901017a3b1c1d3862d1622260c5b18b6716ba2d0c5b48af512d255ac2ff894e817b04f4316862916ce28dc5b480cb0ef63a5c47c8c0b131a2a5c58880bd207101ce21a8073007e116c481893d061e004c168889b0ffa409c93a9663113e579413d872d1f0e38ec267921504e2239c4179139038d0b4601f8073086a5b5c4808903061e0dc41fc82d103850dc6b6b890112060dc4229845f06721184455885488c32c0c62e8b0488bf2d7c8e98af488a738041de821102aa569221ac073007e240c1878fe7086a0e4c249849b1f5a0e3221ac93d08b6486438f952b12e226721c9c62d04e317cc5af913d15e901ce009803f061e01cc1c9890104e210ae1fc8a170a3a187c205c77b072d0e4e009803f08b6226c3fe902724ea04dcb3195e504f658da138c013007e0c3c039890112060dbc45b83930e6a123c20593a30c5a2d9c5ae8b6915ea2d844b48b111fee304c3bd861f25ca09c2205c45b127a1ab47048a152ee90e4e009803f061e01cc1b8c9010653240c119c62d19ba2d8c5b48b61035b1c3c36240f389de2d8a039c93d08b648640ad807310ea064c4178f6b1202240c0798c49071a0fe40e1851d0ef60e5c656845f1c160ba411e89ff1f6a076a0add06b2a5503ce4818073105e032e89c8a8080e70ec449e845b2432240c2b5403f870e2d0406580f32dae01cc5ac8337174a2ecc33d82c10dbe298c21583c9002600fc4aa8bd7186a1e0c075884109a903ae36f8dcd09aa102c48a407380e603cc1c381ad168103861198b3080e703cc0658013007e0384194815b128e03ac0da8459041202743fe954f04f60dc47e18a55159601cc46787c68653004c070803f019603cc4a380eb036a08240ad895508b202743fe95a1213a48a4198807b030e064413d822f119e3ca20adc0e10026056c01f41c7a7b216ea0dac7fd205a49646d696630d6e005c29485dd24a61d9c3b788e7036621d2075c94704220ef496e80eb013a2332075c7fd205a005c3e496630c0609ec29488e7290221d4075856081e7032c009803f01c204dc0da80f312aa0f0412b83290326071a194c393070e2e0c5d98b9516b22c9c5858bd71be210140888337238a1b8c7c4830b01aa34fa0e3c1370ffa21d445181c684af04dc02a8329040e095a194ca690ffa40b419443818c5a2d82194c6ad238e083443a8a5500f6583c16d90471a564afa079c1b50026032c01f87fd01c20c3419480f308c60f1ca1a83891f0e13cc02140f3836a004c01f80e101960c3419484610ffa2414534902d002e1f24b31860304f614a48238f87056e01ec6e8818901e620bc067838107d60fb448783868653004c01f8955120d0c363fe81370d5a2a844518fc315ae52046f080ef040e4a6a0dac03f002629a406580e1128e06d4104830d0652) (ReplayFast.packedGroup 6 0x9240f281c7022e0bfc652430fa2421f7423789831a0218145a583371cf22a5c62e900e85ff343c8788448854f095c17a8903061d099623887350792260c3ee846f22420dbc4818bb314c6187c2ec85d50c0a274c4c989eb164e0c3cacb8fa10b16254c62e82a702fa111c194871911160c6c13282fe8653187c53187dd23b60c4c62b85130d121eec330878f16150c4e445831b08e505f630f80890e3605f4825430f920a5562186cc91148d079633486051366162c6a4877f1dae09241ac408b8116072617a890317a1022e17a89030392194c1e4825708e21f74237912113062c9cb588a6316b2099c2ec833706ee274c4f281cb089216840458e8118b21eec0f2877c83930bd44818bd105ea318c48182570fba44844c1846f164e2c2c4828a63007e39549aa8bd71f421fb419e81c885eb0bd4185c16716810bd612b80b908e20c2c3168cdd16ce2c445b082f51b462d0c133938d06ea55844e542f58fba2d845889121007e24bc95889011306187c2378af505ea1754344883310fa304c003430b84ae02e4316912119ba2d9c4c1830b0bd224045b7430b8fba11bc2ea8993007e2dbc49f890108b61c7c49a82f510f620cc60491092b8d0b063568211082e048212bc03f167a0fdc121c90317b5085e08e871303de090a0e3c6690c0a26cc10b40b98276137c05c849b075e004c01f83f9084e24241c6823d00ae071c122c9010855071e1d7890303863df47d684930f0e0ebc3ee8c491a46091412b882912ee20d40e34257875e348c19c87dd189225f43028e371f4225dc54b8c5d1401091662480870e2607bc6a582438faa1b4c7a782ea847f240c012421784925a244a941b984da39e41bd810d1c6d04ee02b8139027618b40dc413b80ae04ec481803f02721b644868833041b240417a413b80ae00fc5dd86d9075902e605c813b09c200fc1fc8057047a109c98981c79202147209dc0b9071a0ef402b845b1f0204ec50b40b9807e11c40e38f1100ae04e405c8a4b176e2eecb208b4d163645b4237823f066e4e343168e971eee19a4033837b13ae27a40e585a108920dd43dd808b1d02316428a81e58a82231a05cc0570272090c23881c7027a015c09c81e50db23c44486891108de212c20683fb041a008c1d3866900ce17644eb89e90b7202e40fa87dd16962c6419b8267271a04743be84491d0244da106c1c708e2015c09c86d903ca24441fd840d121a212c237865312063c443ee8da3168628dc5888f770cd2019c133938d13ae27a41bd81cb0b4211243dd808b1d0244dc28a41e580ae04ae01f812a838f015c09c8903048a015c09c845b077a3f9c3168b610277344c1c440b98e1e2b243f5407396ca5b645b14057804a00fe02b803f0e8e0c3a02bcb410e8e00fa028cbd1177e16b45ca403f807e014402b8073017204ec4818013204e096c0e3853c827700fc44d80130ffa2894b318903061e4f5409d81e51b46243caf3830a83cb24ec44d889f078e14bc23492f0827700fc48193d5027603ba0e3c89b2cc61ff449d889f144a06c629795eb012104ee009830d0782095a05cc073007e0c3c48080b90855048e3f18f1a817302e4028803f12064f54077d17b01c103ae30f9528817b2dec5ba8b4516e2076458940b980ae004c2478073007e0144187890112064f5405c890f0c5a260c66e8b6716d22d745b08b1112d20ae42868c571d264b9438d874a817318b41284073807e015c0288013120601cc05c889b204e364412d846b0a7902e601f830f00e6240428e83f90ef6079403983f9007e015c480851d0e3e0144009848f0d3e249433582eb09c2140c3f1961d047901ce01f805712060144187801300e6226c3fe9027130e364404981df190e02f2039c03f00ae24ec481871f00a20c3c03980b92a1202f401f871f0026123c40b40b9807e240c18780b9017b18b40d840b9807e004c247892480e700fc02b893b120601449ea871f061e004cabd8da300e622dc4b18803293615642c7820d06aa08d40754073807e1c7c49d89032af6542435393d50026123c335853119d20114b7b8d570da60344658934680af014401f801300ae226cb31850300e6576447f4073802600fc02b902704b61ff444d8051061e360c4c3972d017201cc1c6849b1f5a124c5348f851206411c29e807b19c209ec4a540b98026015c01f8d831136598c3fe8051061e24043c38073102614741c682eb0d2e03bc27080bd092629bc06d80b881df240c33b81c31ede347c11a8aca817b004c01f889b2cc61ff4091972d1b061a8c563809b1912085c07793d080af00fc187890100ae0ca4215405780a200fc1878901002622dc02b80bd1892204c28e883d071a0fe4484849b0ef60e5c47b8617038e04ec27041c78a3a1dec1cb8617092623dc1c688130ca60dbc48181c30df60fbc7ea8d1f08760d5c23f8d2f01a233f417587e30bfe1d2c08f89be836f200c3508cfd09f23d3c0db856f0c0e1c2202bc05700a200fc1878901002602f440984e10a3a0e341fc877b038e07962498617072d071e19b89010a3a312431495bf05d61a5c09dc3a907cd03ae43a87a700f502f601f80512bb1015e01f8051061e24040098903025201cc409851d07f2070c1f7877b06720e5c1ab861701a2124c3518cfd00ad01ceaec803e80af3c2c4ab4051817a01cc01f830f0026)) (q (ReplayFast.packedGroup 6 0x3be051816701c210140a0890301dd050607080010146059c789801306de00fc481810b01ce0fe421381c3142e1f741f783390c3e0d5c21588f92eaa440c2ba8545046a1eac26784f905d622d43428ddb0a9a315c05b814117e9039e08580a302ce240c07080e70466028c0b3840500023c4c00987dd08de2444372862d19da243c8908c9d16c201ac302861f2b2e162cb04826901a202dc51a92a68217028c00081671e26004c48180e1007e041c1fc842703861f741f7833906ae034467e82eb021604ee38f81398d3e19ac28189010f6d042e1fc80e1014600fc21387dd18920e34026c901111a0132083c0e70146059c0708903007e505410640e7814604ac0b340e1814600046e28166814700fc00083871682028c5c140d5920a4d52051cbfb06a64d52035c0a31176067c2ec40578cd6140c3db4029977220cc5dd401d93264f5a004c9a325a5000600e81390e8e00240148787003a015c481813912021cd4238803f00d63124213851d0386038450b80d50926199441184e1256208f4000849a81ab01ac0708a17003a015c0048903038604e40f489010a3a00fc2138c4900521cd4238813705d61fd43428f510f021e0c11e8fb501ce126c6098d2302160354468835f0baa206c82740e7826e285c30f89030386240428e8c49127e084435680e725621b4c27081070e1a1b2c3648573154d041e3b7915d0ba2027c457979b0fa210dc69640e1803a015c004890300d6070c09c81e91202147401f8c4900521e1c39a84710e3e2fe417580cd092630d430b8cc30d2208f47da8001165a126c31b86d3029101ae00e8903120201ac01f82d501c101ae0048029003a015c4818139120200fc09b806b019a0e0430f89d508de18b48908983271233741288497162217642ea86d31066039caae8af481cf24fc86092bf2dee569413c9160819b24fc38f869f1ace19acb958017185e546a035c03f07ed00761c3806b01ce2d04585801d020e2e9200ec03f17b62d0400e8bb301ce2c2c8908b270fee1a2453180090052015c39a8471026e2e5406684eb1306304c2ec89a5111607fc18d8c5b13b203541a88d3f0d0e3d42073cb41003a00fc5ed8a631766187c316846f2242260c033867113de26840738ba50cf61b7c8bc917b194e4dbc706834f096e15ec38c90ca81cf298c01f8bdb164e44843fb846f130619c44d08605131a17644f285d50c5a2dbc00e8bb30c3e04f4004802900ae1eb43148137172a1a1427582c116b20cdc47c808911163a6c8788e8104c6001c08b8293030634fc07384c306ae242c367412f920a1a0200ec06b16820074097813b001200a402b873508e22c2c1008a63172a2d64083869d066e2e942378e970d3e18b48908b6f0bb226949698b270096316c0a880d1020a4474336928925c105964258321121e0b2c4ec40cd909217c4486859b0ac900765a0800900ae00a4684812f0276298c5ca8b59066e11bc74b862d22422dbc033867113de268400e8ba50c2e1b7c3488635194e18dc25b8e0d2db6432a00ec6a7042204dc6b38611082e01542288ef700ea0aac04d83eb003a007c06694c482772d040048057027605940048057005204ec09781370d3e359c2e69699002e09f43168b0b172a2dbc5938905071e2f5c0828ca7158a471209dcfeb1dfd04be01f8bda80af0024238803f0276137c1c68427025e3c442708029066e1e1c02b8023142e1c3c30f88f90a763a4c8b9915f092604dc17588650fea1f548298509048e25d202bc009025e3c4401487870276137c2708337007e109c1c68c490f5a194c02b890909363eb42498137042e0bac43287f508da091c11e85a70096092412bc5e71f3d092668c89db13c21d2cb5e8066848f3a6c8a6405780ae04ec26f812f09c20cdc0048f11005200fc213838d189211c409e8d0905d61a5c43287f50492124c36a8cc30bfa07d43a2811d048d092668482eb0fea1a5c3c38337189211c431486a3158e0ba411e82490e1a1224480866d0cd6277428e81050a063e244e585470a9e139c14588351191092634b813d066e3e446d387d50da61b6cb3f8f6528d20344ba2412f807e04ec213838d09be0024124890909360ebc01480571f5a124c09b82eb10ca1fd40978a170d721c3c69b8d850faa050c36990e10aa104be213813705d61fd422d849b121219dc11e92190b4e012c49385030fa23454339825b020a0e0c097888111b647140a88235062e03440f396df0949092601f813b084e0e3426f8c4908e204f412482eb0d2e015c7f38a170e1e34dc3ea8f9120a604140e08e57248e25ac0e142498276137c3a38009007e04ec213838d0f5a00a43c38feb026e008c50b84930ff201a2122cd25199a24320e9c1d3026502e6133837511f2220c792837a801302e400481e592060e1a05cc00909be070c19c81e5048a00fc004842707f21f7405c871f120214743db8c5d0a06185c335869f09250796004838683933ddc61041c792022112004c009061505f654986cb03022342004c7470011022e4808cf08013002418540898c3e022438d81191b7e198434290608013072404582f50792004c3c38257017211c43ee912108de260c1328d010baa181415389eb061e187cacb858b04d2317447c817d00122a0c5ac890116a500260048d010c0a162c338898f0cd226cc2ec89d3161e) (ReplayFast.packedGroup 6 0x51c43a900d0f4613c40b840b1900609bc35a80530e0a0004137805310060ee491f900d2e7e13b42b780b104421e8a137c0010772200c306420b84162e343fd8b1e84db00049218efe8317200c4b8818a84cb00041dc931508523574a51920d220a04c448388570316225c3cf93210b0207ea127c001077201d421294e12b8108ce3d48b20844323848c840ef800213e47a780ef19f90836000869f28ea0b6403c900d084609544a3887506624624173828526ba391c7d592e114aa191467d8ec111c508060008f4f0b6611da0a2c00107723c04806887500f213ecb1491051146241c2bf8581028a5a64a5041e9801e092c84641d596ce1f9458841a3812a4d720c1c001077e1a8cb0640ef92723eaa009c38701de004c5e88a6317662dbc5e48b830ee61f5c1fa8cb1295e3b649008d612992060cb6b8ba51a7219ec3798c67031a1754503957315c5060e5e480ef17a21f5c3b994c916de2e0c1fa8d611db232c4a5786d300262ecc53181831992187c62b86e5141a23e469c95730baa067e1a388d0830700045e887d70ee62ecc33a8689161603eca02864920524df2077c0ef070d059e19f8689022223e43118621182e3b8c878844504da15744d787b51cb6221c0fb40ef979203bc0098bd117662dbc5ac8773067e3d420a0c0010d562972077cbc917a2003c5b780130ee61f5c4f394c9176603bcb6b8ba51a7223e4a5290730cf60d1c083837e81df00040098bb30fae279c3b983b9241e2f5c05180ef17b604b64218a3d2722243a095c3ed261d03be00083b91e022ecc4a39315200e31f458586891826315c095878901dd04ae00090071616251c45b873517660cc4593904504ee0ac45ca40a3977e51244af40139792028c0098bd1174a2dbc0ae8b588227003c8bd8a2922f1028e1c380a30026042e5d28b6f1dc22e0a051cbc901462f42083c6950c2e1b7c8bc8d3901ae544a051c0010772028c00987730fae279ca648ba516de47644218bdb0852185c36f8b0b1a7223e41a3951281df225c47640a3870e028c00989e717a22e940128bbf16de2f246fc8885116e1dcca64861714de390469c832b0c69004e00983868187251c000869f28ea1734061969908ae1c7467d93431e721bd412793108187000498a83b90d3e51d4a50979f00f200dc79c8c2d25c1004e8ff80130d3e279c0778bd1280a2d645b78bc9164e06fc0738471067e1dcc1338959182a09bc1bd8d8911f211142e484bd01862af43f384d712a503be00091ff13ce004c34f94750e6a173402e8bd116de2f245938b0b01ce1dcc4ac8bdb01de2e0c6589201283e1b4c37286e3105e225c32586470c0a019c26789f9203608e454b88f9068e00cc25880950aae17ec2b28b95197a13d42ef82af0b0620b2077c00117921a7c2e694750772251c9078bd718fa225c1a182e5100d039e6d988430345004e009838680df1724555401380262dbc03780a383aa2f22037cbc913ce323c1fe83ff17a22d640128bbf0ee60cfc45b94491a4e09bc47c86050cd22a5c50695b680270e1c009800100ba47fc4f38b8307722dbc64783ed07fe0ff41b28367046a03445e48b0b164e01bc6798b9480df18a429c865317a22efc59387731b1e01bc36c94492036063430289e50912277c3ed82c3152e1b2202ec0010f7a5cda01fcb8300272dbc1fa8c8e801f0d2c000c00108962d02000c03f0146109c07780a301ce124c0008f13007e017450b86650ff2109c40980130f0e003c3d683870bfa01a411e832508060f9c1f783390a8a347c23f8add03fa268c4d2874b2006270a02ec0a3007e109c02e80ef8fee08f202ec0a301ce124c30b805d09c20cdc01f84270002204c6248f1300261e1c47c916b01de0bac661810714f2175408587811b9a2cb44688ca5022621fc2f591068227175442f811314fd042e62485d9140e00fc21380011026003c3d68a0122761bdc70a85bf1121041e051823c81df000478980a301ce124c409805d09c20cdc8b583870c2e23e40078c4900261e1c3ff85251a1222943e6849b10a6147412d8d7d04421e044e586dd072a042469f405d8146039c249803f084e00044098c49001e3c4c0098787070e1f1430b890112060bac28e839703860174661823d0f021e0c47a83ef1f6a0e92073c0e701460792073c0a301ce138419b80011e2600fc2138013001e204c3c387ad0386244c29e83ef1522261468f40e780023c4c01f80a3084e004c007813705d61fd44098c4901ce285c34283871206187c0e183ef0672151468f85751ea20884077851d104e041cbb8888b12b606041f0881b0ded041e1108835059a205455383e081df028c480838681cf003c000803f070e19dc2358f6f24320f1c2648d671c25038633d8b5e81b72f6c5318b5903322dba051c0a3080a00fc06d890301aa243a06dc0db014618b4a0a8b6f12022da206dc03f02562f6a051c0010c5a2d6c000812c801f028c00080ef17c6004c08383f9007e109c07384930c2e03840b3878709c20cdc62e8f7711f205043bf83370fba312450890a106ae036c4ad800f1c6e59e2073c00101de2f8c0518167007e039c62483f9084e138419b810b142e187c05c823c82830fbc1f3401d8dc61b942ea8aa7003903be051803f028203bc1fc842709261f7430b890107f2028c0b3803f111a1edc3ca87b1072d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9c43bd830b067e23e430f8a47174e0cdc5c3433d8026240445b942705aa509c19e8ca91c810cf65218b9f16922e645c28339867e0cde83a894285ab28dc7208b5e823700041df87591fce380413787cf0e1a462c1409245249e5cdc06896d722f24f2a05ec0131202006408d80bd066e1f5c16a433792020064a0540bd8236004c4808019017a0b5616a8b66865f4ff435285cc817b02f4009890102360064195c1d7064347645af431796be522c72041dfa5ca21aa0ebc90d01d7480441c40bd8002046c05e80eb078a004c4808321280e483ca8340eb817a004c480811b05861cd47138019116e0dbc0eb81df01d64e8c48792011c722bdc5898b7516e232b4158cc13056103ae9d18901116e2da45888af516c21f645ae92e501d5075e000893b0c161aaca3a8a5903ad02f6009890102360b0c1878e270032279c18b8329017a4804185432980020c3c356893b0e3e4b24335950919d10c5e009890102360b0c1878e2700320c5c9e7861f11f20c8419f920116890c86000801916ca2da461e8d61046a0fb46cc43178002182c07d893b259e37bc0ce8d4f23964a2a187c00101f65cdc46b82e124a10c2e5a18b6116ba0bfe30f812285eb48045bc41df92761c7c34f8c870cd6353cb9481df0a4e552c1b6892085ab48045bd42c38032243436c8b77283e2d8a08dd1ff0002046c00989011c4e00641618b67173a4cb430b805917e22d42161c0010026240400c811b0586016471382cd13ce08dc16a96d727b223e469e82e5067e2bcc5a48b0f12b2041a172cb4316d211545af42d58002004c4808e2713ce08dc02c82cd187a0b5417282f5067e5c6430b8627173e2c5ca8c8b852ad608e422284ca85eb55045a442e596d22c445af92b316b90b56000871f00b224f430586a512e23134843952b09165a4211bc00100260164480814f01965b5c13888f91a7a0b5419f8347046d0b565a1812316b9032e00083bf0422055406542cd96ca2d3c7168b9a8587046c00982c192020abe00c824482370004009890102362f2c5e08b6700324cb402c8b51067e0a9cb898baa854f1a7c15342ab95ea1a245b042a7800251d402c9007127a1c7c6438f3908460cc4afe93e12a56421c099848d1531004600083bf00210876000893d08b61d6466c821d02623dac574429b800224f41dc845b0eb25cdc12d95a3196e21ec16b821d1d910a2e17b90e1273d084e5a38b8702ce2be208dc001001e11c400989011c4e006408d91ff121a1b4c36c86e30dca279c487828507fa18144d8828b0426401c81e91e1187a133c323869f05ee0a4e70c96d285170f2c1e688f91eee189c360882517862c840198c3c8427279c5da861904262d32142c00f16ca062ea64840e823700044808019077201648ff890d0db22ed49078bb880270e1c000811b00260a145e88a6316de2e0c0128bdb03160fd40cc8cb108de2d6437286df174a41742a293e50baa2c2c0be874b04ca10645d942858236004c5e88b6f050a2d649f4833f271a2c9a142cb8307ea206400083f514c622dc3c38b270fca32c436c86e30dca2efc90093e5091e2c2c5ca804b02fa09f474785d90e4a17fc445427d863e0b3414d42239dc22e72049cc93012506063f287dd164505f621e91e482370e1c0098bd114c62dbc08d802517b611bc82e818b101a088c5d286df0c2e30348bd907313d60fb4302827916b20cfc7bb88f901021dfc0c0817d2db6490213cc0010dbe46e40689179126e1a545d9826d1615088e0c58bd117b600945318b2704462d6419f82651766187c05c426580021a7ca3a962f04f203bc404422380020ee478082792019062e5e88bdb26aa2f5c72a890d121e571c76a877b07a21b0447c411b96de298c5e880130f0e22dc593828b174a1b7c30b811b16b20cfc142894703162ecc1ba8c5d03b221ec5eb8f151729062e5938b5904ce0cfc5d2861703162e5402a869118ba2f5c31a8ee310ae133c3d58105046a05cca938b0a83172d6419f8ba50c2e062c347411b85162e9430b86df17a2004c59387e5116e2dbc531878706de09f439a826504462ecc5ca867926de24dc28684d12dfa315c749945f0e3602dc156811a8517004c5938b6f14c62f441498b59067e0a2c5d982a7091e07645ca42a79766187c5318bbf00460dd447c87af23290a2e5e88b2716b2099c19f88b708e2060c1068b0b00a62efc34d81b7271a110c222828b1dc50a4e5e8801303f605145df8bb304423c3430f902f172905ce0008211077e1a9c0b9428b972a2f445938b5904ce1f945318b0b19ae236c084804b058a2af478c85c90b7e153a142cba504ce0cfc3f28a63177e37e4442938d12222434221844507fe0ff40378e8f0b32167439e863503ee5d32037c945287a01bc65b427d80022e941dc8a631bf22214488890d07da0ffc1fe91b906ca307406882350c7a18dc2ce84b711e617547478f9d15c509e603c8861197a09de000880928f101de000807700ea083c2128f228447000498a83b9100609bc029822300ee1094b9f979f09da5a6428d856884470004137805310064c544a38875201a371c5f584f7065e15a482d822283f700044a383b9262a3c0443a900d09f61bd4b14864f0b6a02542be87ab2d320d8c25484a7041207ea110c00107723c04b1941a3800213ec279879f034505c600083b92ac6) (ReplayFast.packedGroup 6 0x3b1c9ac821304460a0ca1b8911196241d471c8b1306962dc2141c6d90dc61b945bb8bb916362e24ac583f510824b942ff817d1c91088e57f86d90d05084e763935916b62da45b18af516ba2c440d9cc7908120d2a0cbc919032e06cca1b8911196241d43f48e3905ee2dc20d9c6d90dca2ddc5dc9645169a1864ac58841067e0a820cbcb5b16862da45b18b5d2b1655ac51c88410db231e42ff91a7153903863c38901116e14e4401957529de14049ac82e501c205fc36f86170c6e4c748bd9437196218d41678e39162616744a292e50912065a070c50116b62da45b18b110be62d7c6f98d791472210497285d9091102ae0378013120204f405581b30e6a084c11182710506048c070428394a62d9c5bd8b512806401465883f5067e47e423d86e321423f32091c13d0ef60c2c14193cf2872187c2868c571a0e3d440918ddb1a0a1c6c1a38bf4850700041ec8cb10da64fc2111c213036602ac09e806f0026240445b832904460a0c5298b9d27263902141d40728021dec36f861711f232c4aa84223946e0c5a109c001002606cc055813d00de02f448088b727ca55ec56f830d062e084c7208b9c84272b7c1868e4103d1057e1a3815e83d30c345b98b9f172e32c41fa90050e4a071462b86e503ab1d2c0b641b3800202ac09e806f017a004c480891903660cf448e8337279e55e4a1c41b3827a22dc087802302d60c3416a8e4102ff2dcc6368b9882d700041dd973711ae03ec12988b3236a193c2799480821f00041dd891d1fe502ae03780bd0026240440180ab1276123c078810f01c2053e5b3811b84462dea070d6d701c205fca038c5d067e1fa48bd8b4881c35b5cb368ae718ba34f419f80e0821f1ac4305893b0e3e5afc2ac956d03661c2a078c0010d62182c40183bb0e525684acf8f21235617bc4598770815702f4401806f0026240445b891901e2008c05595b1279e1b6463c8d250c3e1c3c69b87e91c7231743648373102232da055c00110060eecad0959f2ac617bc1f686af22f631e40558b9881e3000448c813d123a24c4ad886d901e20b546588a3b1c822dca078c68d277e591a037c001017a004c480806f0fa6075410580f901e20164247860b02d65b5c9ec8343021e120c5ce86df0002123c0b596d7127a18d426795a12b3e1e8c91f807b090a3a1a087d6d70fa61f945878b1716321b7c08740f1817a01bc10580131202046c3f28a5317962edc0d680f11755046e05e806f0416004c4808b1b14562c840d68b1901e3349410e882f01e103e6545800080df000405e8471002624040378a5316ce2f2c58f80f91606046c39a805916a20cfc0a78b8d0d3a012c0aa8b9d041a2eac752829f0222304c22187191a89055636f86171b9a06544208754829f000402c8b5101f22c0c401848f0c162e740b596d70dbe4e045d5810f82224dbc2678d35021d046e0378013017a03e45818b1f12022f2c5b38a5308e21e1c45b932d176e20fc42086d9122206b41ff8bab1816176410e8283136227145a88b8d009607a4846821b198e110c7ee40f9800224f41df80f90422120c0aa84ad2f3e569430784852df223543d140f9800204f44808bcb14a622dc08d8bb7005e06b45c68bab0d2e39040c18b9c80df00042388013120222dc0a7806f0e6a01641a980f9274609c43bd830b26b2084c2ff835506b2059cab5951716321114133804b1dd50d6658782b116950d5e60982ac86ab2bbc5798aa515f903e60008353002601bc02c814f127a02f4480820d0e3e0b44a8e935906aa0d5c1ac833f058a1dec62e86170c4e2e14a8c843701f10b1619f8b21171e2e7c13386df0c2e18dc08a8dd30102549c46d80df058a18121accb4916a62d1c36f834f8c2e18d431b877b09a2037c6a6834f0c550d5e57d861706850d565a18b6915ea2d745888b5f0ef6099c36f86170c6a18dc42c8dd32a4e236c6e680df058a10421a9c001002601bc02c814f017a2404247816b2dae4f64186817f06860ce43bd8c5d1a7a0cfc1a2834718ce304c5a48b0f0dbe24dc97280df06a31d2c4b3834f85721d521a1caf3067e118219ccb53164257d45d642e59c822bea0bfc30d2dae0b945b0406f829e02f40098901046e05fc141802303ba01bc19bcba70c3e1862037d35920ea0cdc40e81ad2a2e2c645a5826700dd0cde58281ad15f907765a181dd16c505fe0a78ec726b2004c05e823708e2240445b82bb066e0d0c692801318f241d40a79359017a1e1c48088b706720b3c47988f50ef605fc5908e8f271a0f3c2c9434397722c6c8b68b89169a4014972804b198e236c2ff901d15790ce60a7935908e2004c48088b70db241d463c82cf06720d0c1a582f7161d0d2e2ff92e5129d0d0e83a8b15168e099c0378cc686732d4c5909487129a2e3c19f82671d36172408e8abd11b50cde7638aff15f22bcc19c8b0485ef0cfc4a142bb801e3b1c9ac8b6916c62bd45ae8b11147231e4692804b15c22a6a141c0bd00a6004c0db80f1105e0912078c0011006567cad0807b12021e8c3d284ed04a60a0c2c480f105765c3ca3680171c16228429086010bc508de000893d12020ee422d8759043a568c12d8ec905020b5cab1887b1006459a0a7c0010026240417b8059200e053c06582710ef60c3411b42f780020efc09e80bd0026240408d802f067a58340c1867505ee)) (q (ReplayFast.packedGroup 6 0x417436f9073239e35c4ac38c570bb21ebc38d83128123000463c8d3707da2e5c8f191b880e35e2c5b1406f9d5e000202dc00f027a00c400991ff00e603c40ad806500e2509c122863300b6009c048405b80ca0a44037805a80e30004009803101e2056c008807102bf1d640a78cd882b70004017875919b20b040a7c00101f6327c9a240f1a6ea01cc36c8bbb16ee3b645da4091812202de5618bba8123279c01886d918f241d439c83fd0c2e39046e9868b0c6a18ac6c385f50bb22d3c47a8247091101960328b8a80e30a440328071179a39d45db40718ee601bc5d382ff169901beabc8f5480cb2e4473a8b888063004c45b890100de0fe40e1851d00e2204c0188735047a02dc24d80f1029e0bac03286eb05d60fe4480851d02b6285c6fa887b1112221c50b861f07f222d424d82eb0d3a1f94480851d0ef61ee43188ddb04b609843868105000a0e3c25880910a66180c2f18f5905da3812032c04b0d3a1f943bd8c490926185c21785ff00ca0a7418f827d2b8e236c41287b30af2153c6a6954c829f126c11e87e51276204c480851d0ef6312445b860b0426200c2478a1727b25b5c08d8167068a0d1c27081d125ca26bc3dc87b50cba096c43d8105071e119c93d40f180de02dc24d83f9047a1f94018873500e2204c00989010a3a1dec0e18c49116e0b7c07882eb0d3a3ccc2ff842f0dd6124c0ad8a17116a074415640f185be126c1fc823d0fca24ec40989010a3a1dec62488b70c16084c50b861f0d12059cb8c84e1068a0d1c0e892e503be26bc2498cd50cba3a4c355825b020a1c341c784692dcd02de037823d002600c449d807107f2240428e81c3016e03c42e3800105d61f9462493e52af6124c50b815f023503c640981c301e22a1427040b780de0fe411e803100e2004c0e186eb05be1f94480851d18920c3cabd84930cca285c08d8345068e077a018c00f00de01c44098013120214740e183f918920e3411e87e5038a126c41e890925ca1bac5428031016e0bac02585ff2af21a6408f81cd29b210f47c8958f21ed02de484883d09360e3440988b70a72200c05b9575142e187c3878c131c964a5447840b79892124c30b86d50b0a35e43a2871109125d5c8ef8db9053a58e2018c00f047a0fe454289010a3a1f94972838d0ef6312445b82df029e54340d78653004e32b40f8817b0d3231440b4811f039a02dcac7803082f706bc17191df0e261cdc0bd83f305de069a0e2c06f071a01c41fc8013038a075c17586eb2af2043c50b41d7838a01c403788030b8e00040e2806f071a01c400983bb021e05acab18a17092646d43879428838b01c4037881300260b7c2e3814f00ba038447782ea829f000416f823d071a0fe44808a170f1a0e1430f870f1a6e02bc8f08d8f2e3230dcb1280c100650386393800080e3000403783f90026240428e877b038601c402c84e1067e08f4070814f05d6445c08d820d142d053e480851d091e046a070c001047a1f9402c84e1067e038424d89010a3a1dec62488b702ce285c153811a81c30004480851d200e046a038c47100de0fe400989010a3a070c45b838d00e20bac070823d029e126c0e284e104ce53dc02586970fc60a5c46d906525ca3b2a0e2c3f90fc608da0a7c2eb0d2e240428e814f09c20cfc08d8183232e285a0a7c00119b23f9c0828a17116a460a070c38d0fc6240428e877b0386312416f88ef0bfe55e450b821d0022138424d833f18ba3e2431380b51556256c2db8239047902d619f8cc706f204342ae4071871a240428e83f900e2126c05a805301c2138419f811b036e45cc50b411baa1e124a070c21d017b088405840b587f201c424d84711202147462488b705be1f5c11e8323016a1384b2586270c4a17e205ac001127a0ee43ac95a30502491414d90b480e300040178cd91fce3804082918b11f501be038820b016a01c403780bd091e037c3f2814e81bf2c5c5888ee1162502d6037807112321f9458d8b1118da2c4a055c67b1c8101c605580b502364e8c9ac8013120201bc0708735017a1e1c45b80df0c52075c0e28bcb163e2c0c5d58b8d297e401402586e30dca176430289f313be01c475084e70bf61c6432b41c5a7464d640f48cb107ea480437186e50446071439282b90e9617fc62b8b8684472c845828b8f1d1e012c13e41e9a7462df45898b7516e22bdc972850d18ae304c4fe41d7a7462d9c57a8b6116ba2c440eac50d18ae0d5a08dc013120201bc05580b501c202f424780df83aa046c9ec830d2dae07a436f863719622df45898b7515ee31749728c571826037c06b834506a107569ec830d2dae2d9c5b48af516c20c845888b5f1082315c60992e5263a0752070c0231232088c9ac80e103ae562c65883f50db21b940be8bb9174e0ae43928c570e95075e5be8b7712c22dd2070cb5b16d22d8c5b0958b14721dec33f40b5800202ac03780bd0026038449d871f042602d434f866b02b651d4a84887519960b6205ac01300de02ac0708213120222dc05a814f25424d6417281d7050632c41fa86e50dbe05f45cf8b850e4a0ae42ff874a85072df45b98839069e2dc205ad2a116b62bd45ae8b1116be37cc36f86170c6e330c8bd890d016a18d406b82cf0822089410f952682b724ec1a6815a84271c7c49d832f14d90386055806f017a004c480891901c2) (ReplayFast.packedGroup 6 0x2f0a09fc6ab00b62f8407389011c4e5214a4a40f381ce2c0205ac03117c211bc4f38b6716ca35bc3b98db3121e1b94142406580020134355802f00622f844f38013127e2f145e68b6b16aa2c1c3b98167175e1c7c2ef866b0b86140c45c893480b7000449f83b908b6240498c9341094d013602d804d002600c40e1849b12120194409838d07f2109c11e8c491ee648d46d08829220d01961fc8427071a312403284930c2e1b5448f81f501ae04b4270833f1eee09a408e80b508861f9a032c3f9084e1f741c6806501e60bac432846d025a138419f824712020cfc1fc84270fba3124446851d059239e462e85ff03b504b600083f90eb2240412d888d0f2903ce1c684f901e613848b98a171e9e1a841008ebd0e1103ce000838d077233647808105201a1fac1008a1680cb0fe421387dd071a312416f877300ca138447e9173067e189c31280f305d6219463a815907be11b40f78bf3108e34cc8b440f3942e138416f838d084e312429c86a10122191c36981f5023a1082048c4cf0103240430a40658002109c1fc875904b620a4975405b8062004c03286d900b60732032c03100b6004c5dd8b7716c60fd47458ebe80b7013401880651d8e4d64079805b176e2eec5b18aff17122e6482e86df0c2e4c746f4862b0efe065202dc03100ca559400980f3048a013435d8ec726b2016c3c384710db231e404882cf02f641d40968e8303ea11bc2ec81c5035e3e9c2fa8d850e1a020433585030a9e012c4808b2081e701340328ec7006255949ac8013027e2edc5dd8b6315fe2e2482e846f01e62d3419f8f7702ae24343ef86e50bb22aac1bc81090169055e5dd88331d7d04fe314804d00ca3b1c018956526b2016c3c380131a4a31e441783ed027e055c4808d2510923a0c36c8ec716d2390c5908b8f1eda3b7c83a833f0096091c08e817f8492153a0abc03100b60194ab28d25105e31e41f6813f059e013476393590f0e2f345b58b9116aa2c1c83a833f12863a3c2cc859d0aca2c8a09fc001261e46e4404825311460252032c00100b60134018801300ca53bc1229359027e2edc5dd8b6315fe2e6482e8c0d109220cc30b931d22f645e44f5860507da034471a91b92b1209a209fc5390f0e11c436c8c79059e05ec83a8091025a3a0c51181f51092278c4f585d90c0a277c0ab87dd0b7204fcacb861f0e1e47b20abcb51173a0cfc30b8635096e139209fc1f50b721df4a1f86170c6a5a94a3f84e4825b2f345d08b550c2e18d419f8c5d225d024600083b90eb2336408081050121019602d804d0062004c0328bb717762d8c57f964101e62d3419f812d174e54f458d412d840203ba079c0010eb2096c48093c880cb00c402d801300ca000436c804d0062349463c882f059e11dc01181dd26b241d4037884903ea1764040861f0e1e37b4675867f0d9220ac25d877f154d02065a58aab2a2d01be8578baf16aa1264583406580020ee466c8f01020a40341008d250fd6017e480868080b70134018801317c2279c039806f00b6017c763806501022edc5dd8bb515fe2d34237905d0ee636cc19f86e511f2176430281b9152d02060188be113ce1b6483a8d2518f20b3c040846f1cea07d49e285d917822d3c5558ea9091102060188be10db249e44068d2518f20b3c4f38bc5179a2d543b985cb067e189c08e8d311d3607dc547406f80e62f844f394ef0c66091400c880d016e1b6483a8c790e720b3c30b91790c6a16742ea860513d638d40408345180a0f4c25a924080bf004c018807300b618fc5db8bbb176a2d3442187731b660cfc8f086d31ea2133c7678ba680b7000466c810500b62edc5dd812d1769016e0078d250fd6009c7aa404d8062004c02d8c4907f2109c1c687dd00be204c03780f3009a0baa079c00f10260e3407884930b8e1a3436a891f06de043c50b94d9027d01be02d805f10260fe401884270fba0e34624801305be01bc17588651c3e1442037c2df10260fe43ee838d038601bc24986170d1a1b5447e836f01c209aa037c001071a03ec2e383bb01c25cdc54c8a170f1a08b4a478d3680bf000402d83f90062109c3ee838d038604f4009847100be124c30b868d0daa247c31a81f501e601bc270802f067e0bac08e88650e8a091c0cd897480df00041c68cd9021e01ba079c0010c2e201447e8cd901c201be0828d37142d017e018805f01e22024038405f80b60fe4009805f0022055a02fc00101f60efc017845b0eb24d14b9b903f2489016e09e80310026016c03781d72aca24640ef9427034e017ca1c95b119ca24040cb405f827a509c0d38919021e017c079854b1dc205fa0efc001123a05aca1c8f5f2b61075e018806f00b6004c29c80f11232017c0eb95b080bf043c0c0802303ae017c5cc41d78db2073648093f881e32fb4000406f80b604f4018801308e201bcab2880901e2509c122882f02d2069c237884b02f607145cc86df00d9071636c907503ea06bc67285f5278a1d143898e56835f2e345a38a3f162a0cfc2ec8214834f296c7208ba082f728dc5b58b5f0902044a0b4c00102b71d6466c810f04b6041448080912d1903c6018806f1012016c038c001077e03ec1b482551e025184a3c84fb1ead01be00083bf00b600c40098539005e33640878105004601bc18696d700e202445db8bbb2c822e6458d8ba70902))) (q (q (ReplayFast.packedGroup 6 0x8443a740e780620014a458b5f02f602d636f884b1219022e0098031009a4ac4002806596d62e845aa8617067e071a01ac005006200d49ba86df10722d7c5cd8ed9174100d6009890101ce004c018804d000a2f8402d806508e202d4045905d13ce11bc2f68e27266e49e4166879107fe1b7c33780350bb22e745c2804714d5039e045847100622f84002804d00264ac407380b513ce041c56f96d7027e1b7c6d98635115a2d3c5c584d118422f0209fcb49067e1902083c901029203be369927881cf2f145d08b91064e45f2045c47100622f84002804d0026017c02d806508de02d44f3905d01165b5c0738bc11606041c5ce40e7a0ba039c36f8db316022d3c1668ba90f7e0444bbb40e7a7b22e6c0ab8afa811724fc35289010bda49e436986df2d7e2e745cf85e5157501960188005178a2f345b58ba102ba2d5202fc00121ba00ba002c04d0062004c03280e701de559402f808b032e11bc09193a32be64d6409f905d02ea06bc658920107ea2a7c035854515e62d2c5ff8e6d2b2e315c3bf8004835f2d145ba8195867e07220bacaf916e241dc5a3413f96b62bd45ae8b4318062d82091c0010d3e321ca3a82d900f2184c48093f90da636a445e408b8002017c018806501de5594073804d10120154a1c808b027e5d2430f87070246376ca03810513f658ba09fc00101ce00c4032804d259e09940ba408b80620194077805f2a6e50e4073804d16ce28dc2f48b43162209940ec974880bf0004007803100ca03bcab280e70f0e013439a801327ca04fc23780f327464d64045905d032a1b9402f860516f62c0c5c685db163e26c4125804b043635d20cac03100ca0734009405fa0ba4e8c9ac86290dca17542ec8605134a26340ca920107ea01ac2a281af02fa1d2c62b805e835f2be45778afd258e441c39791da832b003c9d18af716e22c4c5ba804b182607fc07440f380024f94079890102eb1b4c9fc413f8002039c02693e5002600c403280ef2aca1cd45e68b6b16fe2c1c5c893f707ea1a74369817d01e62ebc2868c57055a2c8a079c0010d3e321c098864728ea402445e40ef81ce00c4032804d09f2309c00086d3208a58549fc40e780620194026801317c2279c9ba86d30dc61b9407980e72a46031c0cb8843121e1fa4077905d02ce3b6419f85d90c0a2dec0dc8773080103be018804d16ce1dcc3ab830b099e524a073c0f3002600c40328be126ea1b9437186d313ce013406380ef027e41742ea819502ce039c9d1817516f22ea41fa817d18ae15143a5417590863b6484194f921fe2dd2073c00f0d3e009c07382f4827f00045f089e716ce2d945ad8af516ba35bc3b99083147a0f9448794c9046a0fb42ea836b0e962c4406881ed18a103be007803100262f145e68b6b16fe03bc3b99201068a3d440138bae81e7004c018806517c24dd437286e30da6279c02687350a72050410c813f2a4605d40cb80f320ba3b643028b7b168a2a5caa1419796d62dfcbc68b5528f6321a0bac00129d64dd209fc04d006201945f093750da6050410c86ab0a72004c37286e313ce1cd406380ef01e641742ec813f02ce05d40cacbc11db22dea0bac17501ce2ea20bac9f30d12304c62b8e370bee231c8648ee882cf2bdc76c8b00827f1aac38f8c8702623b3c88e8f41051103ce0078be113ce2d9c5b28b5b1ade1dcc8418a3d299259bc62340ef801e4dd437286e317c2279c5e28bcd16d62dfc3b994c907ea48046b08cc90baa18140138a0d152e2ebc82488f918ae0d1cab988d0818f4fc400040a9800224fc127900d00f232f2032c065009a00c400980c701de0424079846f027e41740b393a326b202a45818b5117560a7c19f8c1302221c648788a8d0e961b9454940a98212031c0b380a9067e24040ba861f18ba12420bac681175a243476a86c118b902a648080a882cf0004084893f0e3e1a7c6438efb2e563ce483c825508460daa09fc0130062013407989010bd103ce08480f281df013403286ab01de1f4c2eb40ef8002004c0268065120200c4063802f01e611bc2f4905d027e03bc18c861f0d12304c0b3935916a22f2c19f8e8b1b9a209c1ff8c3a82cf02a419c91ef093103be00080ef00f207aa054ca3316a64e3c43e8e8b194e1dec76a83ff015104fe4378af281e72f345b58b55160e2c8c19f82672a7a3b8c50c8bae818f000449f83b908b6093c98c900d094e01e41f68cbd121e20bc13b4065801e004c018804d00b62f8423886290e6a279c03280c708de02d482e810901e62f045818b51171a210c6d9833f0d3a243c37285d90c0a2694535898d25a63a6c074804b1b9625cc84b40f38026013403281090062016c0638be108e202d482e846f13ce03cc09f93a302ae2d3c5d489b71715055e00788431b6628f484194f90dca17542ec86050e9626c46098b4b15560a4a09fc69f02ad03ce5808af301e61dcc19f869f1ea22bf2084c0010d5a03ec1df821100aa05d2063c001127e2f145e68b6b16aa0cfc9dc8baf0d3e321c14a972b0022074caa590de80cb00040188be113ce004c026805b08e218a429c802f00ca11bc05a905d027e2f045818b51108636cc19f890f0da61b941f681410baa181410c89df152e399447c82350eee2a8c1b58aa702120344063413f802600c4026805b027e01920abc71f120219ac07385031b56) (ReplayFast.packedGroup 6 0x251c0418e1107721d6c0da95a1272d00d64a38083006a006448783ed000220041dc94351c2203241b2948d276a57e202bc00116d22c445b287f1241d004e00080050026240402b806b048a20bc32c801880d701ac0098901000a04dc161406b80ae004c002806b048a022e480882f2f2e0062035c0010026240400281370032015c01791350d8e0124692890d03ba0cfc5dc85d30d7a3d2a02bc00f000a004c40080ad00620136ac58d2516ed00c6000889b0772336416b923d03c256049b14013800a004c0188057009a1404417808b00d501360268057802600c402b8005026e01ae0118b6f27d22efc5e48b8328920fd415f4057a26a0012018c0130a0e001401880570a0220bc03590f50117373c267930280d72004449897b1b5a23a447383330c0e0b4c92f4057806201360098507000a20042928d0321ea1404417855f283100c60098507000a04dc01880478032010e98f8b6e80630004400889321c625ec6d6827b0a3e49ec04a855b0aa61932009c001000a20040098031029a010c5b7804717662efc2b18ba4808f2efc5e48b59174a5c9cb6b9642808700040098005006200bc40085251a06010c81d89872b421f34ae79057247e226446588cf0e01010e4429278806300c405880011c2200c435a8801077250d40298fc125d100d60008801077250d44bd86e9183e147c021948c8063000440083b9286a1494013c001130e24aa009c001000a200409b8013005e44d4011935916de2c2c5d9802702220cfc60b90f1177e2f242229075006249e400c8bd70dda243c3ba9005079a176441088250b8a222a018d0751dc6096c4498ef10f962c9ca24850304be197430e88f329921752013c00516b2004e00081371002004c1f6923f121e181c417801911261272009c0011c2220041dc9435026e4c3c374825905b64642002c005004e00d450b80130062070c24d804710261a240e883f9084e1f7462b861f189208f4480888d0a3a565c3ca8c5d068e16c2023c49b0d12187c1fc812d09c2044419f947311f100d60028027093600c421383f90fba070c0268013006a011c4098057084e0bac34e83f90fba124c624823d1202223428e877b2cae10ba02bc71f02720fe2023c001084e0fe43ee8901111a147409d8046806b0014018804d0026109c1fc87dd0069011e08d833f09c23ec43ca403592021c7c352805707f1009e01880050026009c01a89010c3500d60028027142e00c4009804d07f2070c01a8813084e1f7462487350a72011c249866518ae0be411e4047800201343588031002600141fc81c3006a03c42e3973711ae08d42198741099e286a013c0310026013400283f9038600d440984270e3e1a9c023806b0926009c0ab84e120563432013c00f0c2e0fe416f880511fa009c69d406b80021a9c38f80fb190e4b24967866b033a131c37a94fd09fe472c404960e808f01340098031000a0fe40e1803501c2171a01ac4271892017c958810705d613840ca8a16800b00c4023801301ce00d40188047011600149509359016611bc5b98b9d16be2e1457d920120aa32c41fa806b0dca15140be80df220e17542f5874a806b00c40458035000a02e456f96d702ea0014018808b0172004c4809352817300c4023808b000a04f409f846f006a02e436f861722f618ec65394bf121a0b3c0ab87e9032e41cc6588c0d067e18145b889eb04d21a4471a8636832f003c8bd86df121a0b3c30b8b5b291637cc31b867100ce263c4f78e3501c9055e0008809126102e602686a700261c7c00280b9162d04fe19381a6811700c4023801301ce001409f8031008e022c9ec830d016614e4026873516e62e745af8be7172e2bec1fa81d120aa4804658846f18ae01ac372896f08e504fe02686a5009a004c38f8031008e001406f80e70173011c05c846f000a01345b98b9d14862d7c90083f5064a32c482e806b08fe1b4cbac91068173011c002803101672e8436f93f6811714e40188047000a004c09e813f2dae0c340ae80b32e92022ca8086df1dc252fc5898b45067e02e2059c0010776055c0cb8ee122f659ec1f680b2832f240443b415d861a2e845438e4082af00045af8b610dbe45ec7db8936827f04f429c8031008e001400980e101165404073c6df0399022e01880472a6e00145b38a3716b62d7c5a18b110fba37cc2408d7704ce0b1c032c5d92425011e01a8005009a00c4009847101160194950935902ba039c23780472dae055c09f81758dbe18d448684cf105e37920abc001127e0ee422d890126324d4c90184a6808f4174950956508e224040ab80470dbe329c5828bcb058a2d4a023cb9d16922e7c0238715262655ac93586e512e5055e0ab800082bb00045e68b6b17422c1c5c8861702ba2ebc71e940f28bd05760008ba112022f4c0aa8b5502af0ee4080875880cb004c4808065002600c40268005006a022c0a4815708de41740ae86df0c2e18ec8398ca70c0a2c145e58b53067e0454134415d84062d220abc00516be47745b44065802600c40268005006a022c0328149800224fc1dc845b0eb233641279319020247c48068cdb0f12491427b8f95013e0c4429b92311269022e0008013009a24fc238800500620efc108805f2562022c073810715be0c34b6b813f0dbe18dc8bd80d107da5e0209fcb9d170a2d240ca8b96820f)) (q (ReplayFast.packedGroup 6 0x402d8013101600141dc9435268a034407d8bdb008e243c1f6805706c901ce480805b14ee001402d8013101600440128bdb0d3e50642818bc9172a2c9c5858db30d3a4aac3f9405b9202016c41780b10002016c42d923f18fa03f48dc808480b7016c480801300e6026656f808f974a55540538bb280e701cc042c0010026016c4808471010a1cd480393a316de2e545938bb316b22c2c30f833f1d660444609804b0e3247148788098810b008c5df8bc91a4a1b647868e592892298c5b78bb316b2213c24c873f067e047472b4073800a016c02f805b0046004c4808bbf1a4a1b647868a6317922e545d9884f1b7e29ec0518ceb017e2a8a02fc00107723c044498947200e4c5409a93a121a24d1415a807b012a15fc416405b9202016c0098ba50c2e1b7c5e48d5b1729016e000890100b620bc63e885d01fa06748a8405b800a2404009805b00e6004427488b708e2244448683ed059e017c7638bc926b22dbc5ca8b2716b22c2c426833f07fe012c3028669139242343c582390801017e0008893128e1a7c02f90450662434499787491bd6437a039c013000a240436986d9177e017e00088930d3e359c88e86471e8e20b492b90e30fa24a4c85d80950b522924159405b8002004400983b901863bd448883ed06ce0d940688057846a2e545938cf3161501065c18bdb1db22f2201ac0db1705004e0028013006a010409b805712024fe436f8839173e2d7c9178ba080af00140208137006a015cb6b9067174a24344179685099e0494b3d8ee10235015e002804100260214012404180ae010402d8019002600d499b890d0fd21b7c41c8a4300bd015e000804100b6004c01a90cd2a464cdc1f68e3923aa08d46cc40418002016c0098035266e0fb402083bb11ae015a020c013006a016c00c8041219a547c859890d0dc600141619119266e069471c807324020ff40b38b1316ea05b42ec86891826187ca854073802600d402d801900824334a8f90b3000a0b0c88c87350a722d6c5b082ab162259bc30f977080bf2d7c0cc8ba080b72404020c0350086004cb4a4035800201040028013006a04dc3ff805b005e08c4480935900be5b5c039890f121a1b9436f86e316be2e8457d8b97173e2c5c1fe8c1302da1fdc2ec950a80e70004b6b8231105e1b84340938f0f4a133c12983ab20ae242c28186351cf5017e3ff81370a4a40ec79887cd113220bca5e824480b7003c00080ad0772116c91e91ad24aa243c12283ed127e129a020c005002600d4020805b00be5b5c48092790dbe2d2407188f9067e2d7a02fc90100324464122405b8002003c0028013006a010401784710f5a433402d805f0e6a1aac48081eb00324cdc93c82bd21661b4c37286e3081e050414586470c9618143388219067e133c0688c5f152e26a447c808f25f602240ff88dd002a2c0202fc02300e601bc9ac905d08de017c4868d250dca2d342e98aff174e176419f80a480bf02dc4218b011e862ea202dc0010d4218bc52e890101dd010600780ad0082016c1224041801e000405680410eb209ec1dc923d19b24b0c48095571eb63e5404e858700f2482c09593368083000466c875900be053c1224035800a00d409b80b3008100d6020882f0162000401a802f008220bc00980050276243436991c9029900d6002801300820a3c417890d0dbe2e9401a813081d70d1c7a54041920e03ac002813900824cec0b796d702ea5a142679171174905d6009814c82df0004009800514ee1ffc3d282531e61010609c80eb0026001409b8053027601040a6ca6316de2ecc5e48bdb16162d6430f8db308de1a24088833f0932197437290f106f241744c4404180021aac2928e0f18d6177c02092e10e4251d465e954b0b0622a47cd413b8026009209cc001000a03ac1dc813102721ffc49496848273004c53b41318002001402983b9002604dc09880250d5604d40a09345208a1bd404a864508464c4428f85670eba1d7c182413198d61bfc09892c1060503ae0008013000a00ec1df8e3b0f3a00d407580b900021ffcb4294b90f4903ae04f8005027a004c7f592c1244e0574058804790862f2201ac001077e1e742918e3b026e4874b9b83ed0846482c8679336802700140098035144a03ac4178047016103ae00280350026039c48340578032015c0759398825b567c00041258c6a24449bd8b5e82375dcc5af40e78c1620044498dfd12f60cecaf1969a81bf0004822886d00f5011e0028013006a011c48380010c16200406f8dfd03d60b7416d8d9881bf0004355947518f9011e00980050eb6039c08d933b008e5b5c833890d105e373c26780de808f00d40028013008e039c3058801112625ec6d69067121a20bc6fe833b2d35046e0008005006a004c30588010d620eec60f94350136081cb0881251c8a05bc3b480ed0da6147cafb897b24f1039e48380010c162004355912721c6307c13d8141012a4f348228c7d2aa637f201ac0130c1600144a3803511361362052c7191556305a01ac001000a004c01a802f065a251c041933b0c16029402990e901660004400959f2b4201ec91f973f041e251c0418f3f1b9e3f0c267825306c206140dd86d32dae037e31a8ba4814b001400989470106029405cd06724f102964a3808311260294059c82f0163419c48640358026001401a806b8002) (ReplayFast.packedGroup 6 0x1a049c7861f067e23e49f584990222304c60b87190cba3b8c8788aab011a1c0c25f82270fce1d2c4de89e90a2e254c3c282b904e6034c8e240bf803a0104009804526aa0004051806f09f602fc82291b32b7102fe00084fb099e028c05d935d17b608d45938b951616159445f89d88177000427d923f09e603f4321809500f6094c99783650946128485b406f800258a43d187ab2c2a41143278647012a3eac1b083630afe01ba051c001077e1ab4b06407f8002193c325879f187101be3b190ea80830004009801d08e20104417890d1a4a243c36986e50dc62c6c5b18a4b17120ff433889a900fe5d0c32740418002004c00e8471008201bc4868d25121e1b4c37286e316362d8c5258b8907da0ff433889a900fe481c0d1864e80ff000406880fb15fe4164628406f8002003c0538013008a007400289d508e21e1c0568901271e00a436c8c7907da0b3c064806f0432094cb1492071f72190c118935905760ffc19f86050bb204744d8824b01461c34244870f21e240ac340406f801e01140028013003a029c0568901019227540148c79059e4e3c020847103461eac11a806f0c9a19d403f935905761ae405d80be8193212441f8bd2817f1b6419f811d07fe0b3c2ec80a30e22122455590f1198e041417980cf02ee0f8a051c2cf0cd2272439f873d0146395c7b690f1028620cc8468b2280ff1b640c186630d023a0ca6e406f801e0004002801d0082068c3d582350026011405380ad120200a463c82cf0db24e3c23880fb1f56025411893590576163405d868100fe361403740bb8db20cfc08e83ff0bb212c4848852b0ae202ec3868489118a19ca05dc33f07fe1b6436680a30d92540c1ea88f30455029e0228024808300040098045003a00144ea805508e21e943d188a328f2095412984cf084a03f4020921d23724d64012890120ae0adc15d8503014e349458d8b891bee2bfa053c503003a00144808013271e00a463c82cf014e37b434040a780021b6419f890101fa064c0c7852d2e1e005c61782e92bc60c5412d8ee3198e072c051871112821d2c5118bd281472a3c39e89651721025e5c287fb162d022e59387fb172901b6417806c808b0004002801d00261ff4022955f007e015e00087fd127a409c018805680e70784a46406180020ee402a87fd02e21e744c386b280af09fc04d806127c231ba022c001003a0014534923f0ffa04b403d80fd240e46e4009803f011624f4813890d04fe4b143698061017e192a01fc005003a00fc4834041800219d40a38230807f1ff409687650caa0c1a00ec045002613a4020801d0032243437286e32166243c71c803f24020ff45b88b79162618148ea8ed10472134c54b80eb12a500fe000801d0082006400984e9121e38e41f690b3121a1b8c3728b5b16ba2d94588803f080e3b4411a82390c0a134c54b89531e9602ec0608413238a2bd2022c041003a004c0514041800200740208057008a0ee40008019266e24341f686df06ca038c5d08d9d1735015e000804100e6007400c8013000a13a41578059012e029c85980632dae032436f8831122a03441f6836b06ce08d41df95d700ae2e2c5808155169d03265cf8b9b2c962d22031c0010982016444d871f1b22032ca8e926d002e04cc2968062814f0b4456f4097803a0064009948b16ba2d7c5b286df1d21011600984e9003a006448680450dca1b7c37180e3173e290c5cd8b17169212e4a64833f04720d72024c3b908b61d6419a8ea28083003c00980492c0a007400c8073000a029c0668109274642cc39a862908e24cdc486804107da069436986e307fa011c14586050ce20cfc4c689a925a6025c7c480c901b62e2c9ee8b0081b74754b2586270065032658e97131631029e0098049003a006499b890d07da069436c86e31776292c5b18b1b17722ed402d905d2ec2181411c8a9703c5015e5a9833f160a2eb4a9a8499086e1c3493a40498002004c002807309d218a4238801d0032243436986e50db21b8c8598041121e0ff41f685d50c0a19c402d898d1352029c02b8049200e0a2c19f92d3012e3e2405b80bf086e0de41508dcd11f2234408b8fd8817f24f444d92752f361d44a1840b789d2192c32380d1099e3b445c58b1d18a22c0204bc00f171e2c149ee8b20809301245dc8b4d012e2e9a053c4e9003242cc153828b00922c6c5dc94e72c950296064800107720e2c651867308b23892051c019121e38e405183f516e22de46ee8b7281472d943ba854280e70074483405b8002235c02340578002008c80393a2808f000427483b9261e46e411a80d1008e47545c58b1d19e62c02023cb8f160a33cc5904041803242cc93c890f034a2da45b28775295e0a1201fcb6923aa2d9200ec901003a011c0208b6e803b00fc0238901101a004c5318b6f17062f245ca8bb319620fd4900861f0d0a213c69c801d0eee134c28286570d7e131200ec6e50dc617540cf801c807f011c4808013007e01145c18ee117490116a458b5d16be45f45b2403f808e2404406803f27d201145318b6f17922c9c5ac920107ea213c664833f198e27041ed823b04be0a9201fc0471202004c002803f0002224c34f8d6728ea173463e8d9b0a56437c159849f1eb9011e480807300260264480800100e6016c02b8bdb008e243c1f6921d0299021663f90b280af)))) (q (q (q (ReplayFast.packedGroup 6 0x3fec50b401b801e0b7c62487ad06de02b400d82eb0fde010c50b861f0d0a0114213977100de00dc409823d0dee4b1c192977b1ec20fcc1f8847d0be219c403386691352283c4de80811122058c7bc4081810e0bec46d81fc80df003c16f801b05d61fbc0568043142e1a1430f8045084e5dc41b787ad039e08f401b88130dee10ec192977b19ee1f9c0b1944e808b003c00082df00360bac3f78043142e187c69c8685015a31243d688b7120214743bc8ed11a163d443c984dd09a6124c1a3823512b6254cb9b8a07093601140378813204a18141f981f308f501be00083b908b6336493a8059247a041447d404587ae208417e9003111d010e007800105d602b416f867708d633d4480823d0936147400992190d3a4acc4938493003a24ec34f880b0cd61734428401d8002204c11e8cf50936012c329836f071a20f4ae5842d020a047c1c781bd24d1006e00780ad06de0b7c62487ad0a7208f42d1801b142e187c69c801d084e00dc40986f7064a38542df804308f211f48a583ed07e20114037872b15a21654040406f8c3e1c3c6f6873b0d96288436440458002285c332868911ae126a021c5bf064a10f421d808d0e061f9c67b89bd13f225b43ba8d411ef223e42ca804f07963dcc2fb40378002336402481050fd60e3200ec00f142e187c2d1823d015a0b7c48088010a3a1de40188ed111f21e4c4098a25068e0e343c6870f015e5894ac6401b85be08f42d18c490cee038488c8e0f1202126c1c684930a3a360c37e86d514de185c06b83230472544a00ac003070d004e00083b91946528467a810504b621cc6a3845c800f251c0414003800e00740098005002a010c001832b120200da001c001000601140218015000e0074009951f121a243c36986e50dc60fb404a87e9014e38e44ea80bb003600d41e2808926b20d9c03780d124022d745889383238900d601a8000817700049678122814f240400a40958002000c4878015121a1b8c37280070086547c022801d002600144ea93e501e608c49ac89011c7201bc900840716222bd45b085d923e6304c30f93c280df243437186e516b62c4c5ba8af720ba187c60985d92a161752001c00f0086001400a8007015a24049c780c926ae4e5421c833f07ea32c48fc903107b60f746868cc70d86000c11d88f90baa264c1144043800a0054003801d00860cac0008005003a0054021889b2cc61ff40968007002629a403d80fd008a24ec822819d0c9e13cc2974045800e0132021c00f000220bc056865912764c2a00ac007002a042a01fc5072ba2423a01ac0fb240e4afa00ac007002a010a00dc3d92402094200ac03f000e00d4003943b0002004c01f801d000a275400a801b27ca4d641b780070f5a24442cf86e517b62dbc585884b0c0a2c9c5ca8b831376012c19285451ef1006e01f800700350056000803f003a00140038675046258341dd8034800f000400a8735000e0114238801d002600140378901127e00dc487890d07da069436f86e3173e2e845c28a4316be2c5c4ea804920ba19c42ea85d9169226a419f92d3012a029c57d83bf04224a5a04ad2a1020e2b7a01bc00f105e02b40649357271e010419f80b312220b3c1ff803710662e3c52b8b21173e2a4c302861722f23f7c4f5898d11f218d471a823509a2025201bca5b006d02ce36f890b1d1901be00380b3000e0114238801300de2e9436f861722f6243431d82cf017602fc4068833271e010401bc037034d02fe0078013003a41cc36f890d22f60b3c30b863b17b6212454989eb0c0a2c9c5ca898d0d2237a48bc8fdf09a218ac71a8235012b02544a940bba91605ea053c04b14d60544819887f1cbd0256113876080df0054003802880830c9c419933480532e948bd83ed04f100560078007008a11c4002801d0026509c0538cf9048a244405682cf02f60ffc480802901924e3c19f811d002a404401b8e8303ea2e3c59080f5173d00de5c88bd302aa2e8200ac13f1d06295c7b68160800f0004037882f003a243448786d307da001c068919e800f00040098045003a001402080a3000e24040668049046201bc417890f121a1b9437180890da624fc9ac873508e2025401b80bb07fa0cfc33889a925a600540a98b8700962c6205dc00f16ba2c440b29450806f4f8c5878b47006e31440f397388113000400e800504624d643d68af515fa2c1457983fd0c3e0cfc3028dcd1ea2209c62f8089187502565c88b23160e2ebc1f48b54800f01bc00e80410146011404a89070002004c4ea801d000a08c4417890f121a1b8c37286d326b21eb4406886317b603f488e8b6f09d62c9c5858bb316b20ff4609861f067e17543cb8006812b00041dc8f0110c6241a037c001017e004c022801d000a0104486890f0da60fb403780cd00920254903807f114620da04ac001019a24fc07e9479012a13cc27d8a2d0c861e7c03d973906ca122c250979b05ce0c248b040958002012449f96290f56191c04a836121a60c141048751002e22c4a8d4049800224fc024406f920e000400780bf003a010405180050462004c02293590e6a18a4238890100de243448786d30dca1b8c1f680bb23722dbc1fe86050ce22c9c5ca8b0b16b226344d4804b067e4b4c07440bf8002003c00e8041014600141188013008a4d643c387ad017e240406680ad26ae) (ReplayFast.packedGroup 6 0x1ff4096806b00ee01ec43a91fd11ce3ab444e807320590146023800500060e4400d8045070e00445d28e110fc2023a023c001000a000c1c8801b008a001c0fd90071e02011c63e805e808f010c2438e73008d01160008429018621c404e889d0a5a1c746708d150149006e0028003008a0e1c5df80111c22006c03090c48037006c0004045800a22dc00180450b2e0e1c5318b27174a0edc720404588360042021c23d076e126a002c0051f46000a01cd21f0cf659ec01bc3b3162d007640983b30479006e93b88d6800b0e1c00182f1000600440008005262a006c4a380030722401c108801d013201dc43a900d17a22ecc5ca8ba5006e16bc3d5827906c6597c2b040378eda1c3453a401d8002006c00290072dae08444a380030722156407c80390e1a1b4c5e88a6316de2ecc5e48ba50ee619ec2a4801d006e163448a83fd0a1500de00082110e1603dc72e8560803b00e43698211128e1564386884f109a142a00dc00305e20014001826d0021001600182f1000a006c05e80508037008c8ff89e7177e3c3436c8d250e7a2f445d98bc90b321dcc4af400580060014178401596360e845a640058002001445b8003002a051467c801b001224441f691b901a229bc5d2401b8002000c1c887bd1bf500568ff89e7002204f402e80139c822e92008cb0b076e2c9a004cb1b076e2bfa002c0010006001477e803b1df100160018009000a2c2a004c3b70d362c6a002c05d1bf1000e00181c31892001400a80110026285c00d82eb0d0a0074213803709c20e8c00488130a7a244c6a18d0d023208f41928a9104c6452c1f8874b0732175436b8d84801300041758685084e0e8c01b84e1067e187c3c38c490f5a0024249890111f2330cba980690a3a1e0c3c0838d008624fc24d83bf042208f402293c311162aac18d826313a1011619f895b022e36fc1bc80d90e1a10dc15e914f12690026238803709c20cfc1758685084e1fd430f823d1202147402287350146126c60b81111826012c22180a110e605443a5819b00110116213861f18920e3443291730e1e414c8af824720e23e44a344037801e00041758685084e1fd430f8c490f5a0dbc0568037047a204c37b83251ec23854801838d0be2011409e93e509261d0c20189010a3a52a49e1874b1b72268c758404585d61a1430f9003047a109c40983250fea126c46c8c130096236c10d9033035500760018013003600540028011204e096c00e853d006300043fe80572f2e557c129887510ce3f8200ec89b2cc61ff450b861f006236b4461893b0362183a00dc001002a000c0098a170c3e00443c381c3189200143d68539120204dc28e84930cca006c2138069003a138419f97531b9a3524413879b0086126c0178813047a244c19291070fee594c8a285bd08e5010e19f8c1709320454221900a803b003c3c3861f0f5a109c0348c49015a00dc11e88130fee0c942018e1529525dc43a197570e9627c412e401b91361ba477385031d2637b4386838d144a18e464d401380221e1c00a800303863124002801b05d6004c270833f003a109c3fa823d008a124c6618043102614f448983251522098c354847d22960fc46dc967f111621fc2f58a011c29010e249861705d6109c3fa80430026138419f8c4908e2240428e8f891b9a018c083871f0936012c08a895b00de0ddc4bf8263020a0434339888b0a0617ac2a7406f88862aac43f85eb0aee594c2a789331399018e21387f518920e34432891f0daa091c08e874503ea066c07a8974808b0004001823d003600742138005002a00440e1801309c20cfc022881312260c94686847d020a321c48e883c808b18a417584270fea010c329878718921eb40668183071a219424d824708da012c10b825702fd010e000867504621a4434b8493071a23946438d671e12184427994fd04aa0aa46d2401d800a000c0e180150022006c00990270ffa096c4c3853d00ae18e464480fe8027003c00082eb18921eb41b780ad0cee11ac480823d19ea004c28e87fb093608c440992190096007449d842711b21bdc6ba94a91c2a086c43f82750be226e44de8db902fa023200dc001000a004400a8003038631244808d09026e1ffc292903b0f8a360c28e849b09261f3443d88af09c2109c30b825b067e37347c4811512b614f4663892b155608f444c85770fee594c41791f71399004600a80030386001400d84e1067e018c0008003008a0bac16f8011084e1b9c0e18005002a006c270833f189201bc11e804311e6185c313862502b2124c480851d0bda1bf430a8323047200cc267895b154e4b2424d804b14d65e8c43f8aab07b901be00082eb0d22124c04888e4808b005400181c3000a006c270833f008a018e50b861f0085011600180110386001400a801b0002000c00280450c2e124c25980910b5501160e184e1067e010e47c89010ef1004600181c3000a005400d84e1067e0b7c62487ad116e240428e877900860bac3f78f51142e3e2447c86170926011411e83230022204c29e89131a1a098c12f8105152e321c1c6807d1411004611e86170926189c17589010a3a22dc0e18c4908e2018c008838d0936012c33387110bce15dcac795030066097c44040458002226c33a869d0d2e239424d838d259e2b1c6c88d670dea026cb16404392021de447c889b0c3e)) (q (ReplayFast.packedGroup 6 0x4dfc000405fa6d6000202ecd5d000101660078a9a80af1074000405583520002028d1af00010136007834880930ee4000404381fa000201fc0fb000100ee007824a80730dac000403786ce0002018c00f01c900a620a8000804b0954000401b84a60002009c00101f629647b24009870e00040018013000a22dc09e800914c62c9c5ca802502062e949f2801d16b22ecc0ec801b17a10096002801300122efc01287fd025a2acc01f4025800200245ca8bbf0d2e004c5938a63116e04f45e8802516b207645d98e41123a2e92012c00117a200245ca8bbf0026009465a85ac804b00041dd8ba5110a24441f6836706ca03443de93048037000400d87fd2b3e03ec534841d1561006e00087fd077635548d688670036378200ec0010d4e03ec964861109f6514a004c013000a000c1e480f1003a0024358860b004a298c5938b83174a2d645e882670c2e1b7c3f28911121a10244828bd718ba32dc15c88110f810096000801d100604b4afb95a1083a01ec07b9207031248848f580251e523b6c0674025800210747288f288013004c07888b7027a002200ec0012b423552009c387116e04f401280130002008c001801d27e100960118005116e04f400183c90a7200a40188a6317922e0c5d28e410c2e1b7c33d8917121a37cc012884d031a2f440df867113ca1dcc4d08f8311f212ec06240318002008c35880fb000600743254029804622dc09e8003005200bc5d98a6301562e92017c001077648947bf81290ca2024a014c0012e6e235c170841f01bd009641780e70031008e0018ef501b9007636980dc8037118cb08401394c62e540818ba48013298c5d28df91c8100160018903070e00041df8003082a0d9c0689411000a45e45d240058002000c002800910f200eca088905008202c2004c025000b000400283bf000610541b380d1282204f445b80f900aa00240099179148500160018903070e00040028003282211c409e801d10f200ec09f8ba50dbe006a00fc08514b50076000800500065044238813d0a32007c01d801d001e000c1e48a43162e2e6c5c28b990e722e84a82884328921bbc207890e803f00041df8415089e06a409084a7040a0c041f58f3b06ce007c076401d8dbe000c1e49427048a04fc6d988491096293c089401b80361a446d98b8a80371b7c30b8003079236cc31a8a4f1716136c05a8112802b241400140058006240c1c380010006240ca08813d000a015400488b719de004a004c0010006504420a942715be08444a3817328b2049c95b40058002000c481941108e200ec708887923fe241400789e700060f2400c92791c4e243c97f94af034a062a001c003001232ec0018009002a01a400d8005003a00dc36f891123b220cc4808e38802b001445b80030012006c1c8801517d2008c01c921f003a00dc09e8c911c81008e7f980008037003c0008003001200745f48015000a05ac46b80ad1ce500560018009002a00dc0028901090e476400e401580060014480848700122fa400e830f00990026000800500060e4400a80431dfa116c3ac801b001224fc02c80492632093c25684a707da108c01188092ac60a0418889350ea20b648bd8062804702a40a440098002006c0028003002a3bf43ac845b00860e440048023005e3c048068079249231e401483ed28c900be00080030722001400a8efd00361d6408080298002000c00a8009000a3bf466c81050fd623041db8b18804700043ac893d043a568c05e80231aba015c140402380021d64780900d10ea29a427d8d10803700040028003002a3bf422d80430722006c49f890100b24c6424392908037000c00a8005008618fc004401580020014001806b002a006c66c90dd021e04140374015800201ac0028003072200c4011802f00ba017c30b86df002a24fc10880291bd2244426783ed06b60c143d540298002000c018802300ba00bc02f8691027a014200ac001000600c4011805d005e017c34886df0c2e51c409e8471002a01440148de9278a17d41228911198600b4389884b07fe0582028c6df0c2e22dc31a802d1c81008e000800f006201ac00290dd021e008c028806113aa0914056816880c3000403580051c763364001839100c248f4926922680c3014403080478302011c5e640618002001486e805100d6043c011803102b50146000800521ba01ac087803119f21d64001839104de0184700918b248a37ea018c00100d60014001839101f603c4b0680a30306493c0289471002a017c62083a11632187c38793c516462404018824080a300040c180f101f633643ac805100e2520427d807f0b4a13343e18281013e14d2035c001000a000c035801b19b24374082812900df0e343f58a1680d70004001806b000a01bc86e805d1202121c8ec406f800a01ac0018901090e0912035c001000a01ac0178109000a01ac001863f002901ae0af8000800b000c0028fa2806f00dc5b9406996fe0ecc5914063962e0edc57d400580060014178405f962a0e845a3405da85e2c5a014cb5507422c8a002c387000a00a2028c001201a01d4a3040478302498a002c0030022000c1c8804700aa001400082111c65011e5398000808b2e945ed91dd17ad00a60148005804a00141788002803708f41d084e0800b000c7d18001000a000c1c8801b128e4c54022804700a2) (ReplayFast.packedGroup 6 0x2c9c006821f2dfa0894a938f82801f0fb4068808880032e940008015000a003c5d98a6317a22c2c5938bd716b21a2497282672a7a50f41be8340801f0dbc0038001002a002c45b800514c62f445858b2717ae2ecc5c186891886003c5df848f05622e52007cc430d124b9400183c903f228e46eb800f00961434570865f1c91003e0078717089a00c2007ce591569000600a800b000e00140018001174a014c1e2801d004206dc0079359003d008634f806f27e5007603c802500a1000600a8ba50016001c0028003003a0084247869f00010086002935900a6002c00381b7003f2f445858b2717ae2efc5c181b3172900760028053000619d4007848f00031734037802110ea4fcc37a802500be46cc000400f800a06dc763400b916e11c4007800b0d2a0066002935900060f2400bc6df0c2e45ec720890d12ba4c74009c59d00b1003e00388b7001e2e940058017002614fc5df848f003a2f42009c007002a2e9400b800b001e07ec05e8013164d005e003801500162e94002800f00a6083459381b700272e545df804b000a4d645708bd106962f5a007c675174a002c34e8aa91729002e0028b0a800f000c48183870006240c00380150171001e00380030792005400c800b08e2243499b8bc914c62f5c37286e30eea5324031400b801e005400c8007000a000c1e4890d266e1b94371801f0026101c2ec8b2716162ecc5eb8bdb1ac6187c3448c132785001e00a80b9002a0064003800500060f2448690b3121e0694371800b001e004c2038b2717922c2c5ca8bb317ae3b4c30f91d509a63d2c11c8033180a386a009cb1316f2004c5be400f8046005400c890d0da61a7c01f86468017008c00a800500a6002c01f8286800f001c002800b2676000c238800f1cdd001e001802908e2002c00a802b000e005c02d92790da600bc068864f007f133c769402f8032243c00183c9216649e40d286e300c60b2c01791d51791005e0058007128e00640018029000a1a7c3498d67002e2434a2c86d303ce447405b80d1160a2c846288b8e805f00145828bad16a60444119402b802a006423880030792243c8599279034a34943718b2717922ee4009c32300c5002e0018903002a006405880151c4e00640028003079218a40098bc9005e243448787930dc61b941f68407046a00ac30280390f22277c0688b2717a22c2c5eb823925ca2a5c1519719001603048e284e2802711c400a8e270032000c1e4890f13ce49e437186e5002500d60029424805f2de44f38e270032000c1e4890d121e5324a57802d834a018a00ec005164e2c2c5d981d51729003e36f800f1219004e03194c91791003e30b86df00060f244888635059e00b42ce8112800b0014004c1e500050016004813d0026001401a800f02ba24343fb9768800b004c0478735000a04f4007801d006a5b5c027802f23b232445b98b49073a243423786e5121e101c33885d913522c5c8f983251c2a16fc845843f0d0a11f40fe81c10e36196a01ac00f011e243436980c6803b003c0018903003a02c2017c00f002647645cb400f8026023c0028009000620bc01a88331092212c007812f0c3e019c0178c91007e24045cf966d008100fe0018009002604bc30f884b109220cc5d2906700f900be01f802f00f2009402f402f81024114041400f805e0024001800f01a900d60048243000500c68fc8e48805f000c01a8e6f006200bc8ec4035806200bc0478003007e1ab4023890d0da600d432484fb00ad011e04786ad007e00c40178005001200744868be90da61924267890f07da021411a8799178a2f047748b4f22462c72018c009008d00be0098005027a00bc0438be9061a5b5c0278095106621244258091122202340188ae72cf650243488df300c902360028009010e2fa401780951222004c186804f012204f45a48b97173a076404c4087805e019c00180870b1a013c419884b1206004cb6b8ba50dbe2ecc531807d922219ec018404f8026002409e815c805f019c009808f000601f4078802f10662414138402f802600245918a5b179a2d545d781d917210076187808e8027000c0478013005e0074049890c805f000c481802e808302cc046402f805e023c0098d0900060074004813d027e212c424883320ce24445d286170c7600c44828040805f00240238003120604f40018009011e004c017801d013604fc4248833012a2444167804f174a185c348863b0061026e00185391206013e00180050012023c009802f027a00745f480951222026430b863b059e026c4248b59013a1024302896d009e2f446bb8b26813b00145c1409b80122f6a04cc2cf16e6290c5d08b49162e2e74204884900cb01946bb4095800a2fa40478735001204f436f86e30dca20e44858a4317422c5c42583250ce226a40a5402f805e055a009c067121a004c00180938dbe39ba046c0311221019e0018009011900c609e86370342019c30289ef131a38d4018409196262c5c5878b1f180e2c62047c009047e000a009c0090006004c046c9050bd900260018903001100067d58000811336ec00040879aaa0002007c00f015902162098000810732fc00040819562000203fc28d000101f69f2800080ef063c0004075a3720002039d207000101c6b9f800080df51d4000406b84620002034d6c10001018e007840e80c3))) (q (q (ReplayFast.packedGroup 4 0x2c4c5b8802116fd006609b800500061ff4534801d025a015c03d804300e600e411a8b0b164e2e54a93825b1e561f348168e53030e3942005c01508e2007c00c800b17ae47745d2400b80162e82011c00300520014024805500ea017401e8cd28033007c000800708e2001403588b700322e9200fc0010006001c2388015000a01ac9ac83c9026e2c2c5eb8b27172a007c5ed802188de3a2c65381650059007e5eb8003003e00840d68bb28043000c01487fd14d204b403d80430072007c48d8bbf0f423fe200fc0290ffa04b4534807b008601cc02a802722ae0adc03b818900d1007600280030ffa29a409683c500ae01ec0218036801b1ff4449817920b648543e34001802a000400183c914c62f449aa8bd717b63954486890f1812571c76a9209034a44242c885e080170014a2e8018800300540008005001a0c740058bd116162f5c5d98b831be6310c00e867d003d00769728b26801f45ec0079178801b0004314800b000a00545318bd1161600d45eb8b830ef637cc0068b592ad6216400e801f110e1ed473c85c10a1e466440f401f8e96222c15c890d121e1bc4126401d800a07b4220839b001e11ea006c001001600545c18005161637cc5eb8bd10c5200d4531865300060f241b786df0c2e45e44868c5d01ae0ae4605804d13c6) (ReplayFast.packedGroup 3 0xf241868ba50dbe18d4003917a802b0014009800b002201ac1228cf9105e10c45d2400d8002000c481808b0022002c00980230006003400087d3025a568460f86e900ae01ec23181870322006c673807f045e398403085530aaa20bc6d482448027000c0058011000204dc481808a8023000c4818ef30001002e0018903000211d45e8400780262432000c00312060e1c00080050021000600a800b008a002c0028007000201ac5d286df121a25744178a668017002c00a8005000e000403593590f0e04dc00c801d23022c2c5938bdb172a0c94902846f20aa012c14c821b0c0a26c401d401d800a000c1e48b7d15ee)) (q (ReplayFast.packedGroup 2 0x14006800b002201ac0074003800e0054002800d1dfa22dc005801100d6000c1e4847126b2005a00ac013012e0002003c003002a240c003401580021f4c008800b025a568403d800300ae003400283c51fda01c2003c0010fa60044005812d2b4201ec0c98471002a0cb400996d7000a002c008806b0006) (ReplayFast.packedGroup 1 0x2400580010fa60014008806b00061b7c036890c8007000c00989b50001000e0018007002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437828 : (runProg 6 (evenMask 217) (s2437828,get4 s2437828 0) p2437828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2075 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h45 h58 h59 h60 h63 h64 h84 h125 h188
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u109 := (R u45 Z2276 45)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2437828 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2679,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z768,Z3816,Z768,Z768⟩,Z1492,Z2043⟩,⟨⟨(R u7 Z287 7),Z2810,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z947 u84 84),Z3952,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1614,(R u60 Z2229 60)⟩,⟨⟨Z469,(R u125 (R u121 Z3142 121) 125),Z469,Z469⟩,⟨(R u71 Z1139 71),Z4025,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1744,Z2374⟩,⟨⟨(R u45 Z599 45),Z3385,(R u45 Z599 45),(R u45 Z599 45)⟩,⟨Z1354,Z4100,Z1354,Z1354⟩,Z1890,(R u57 Z2505 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z2722 u61 61) u181 181),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z802 1),Z3900,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1514,(R u57 Z2078 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2840,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1022,Z3970,Z1022,Z1022⟩,Z1630,Z2251⟩,⟨⟨Z503,(R u125 Z3194 125),Z503,Z503⟩,⟨Z1176,(R Z4043 u84 84),Z1176,Z1176⟩,Z1777,Z2415⟩,⟨⟨(R u6 Z650 6),Z3446,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u60 Z1384 60),Z4119,(R u60 Z1384 60),(R u60 Z1384 60)⟩,(R u70 Z1935 70),Z2586⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2762,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z858,Z3916,Z858,Z858⟩,Z1540,Z2156⟩,⟨⟨(R u1 Z382 1),(R (R Z2880 u64 64) u184 184),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1063 6),Z3988,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1658 1),(R u45 Z2281 45)⟩,⟨⟨Z529,Z3304,Z529,Z529⟩,⟨(R u57 Z1231 57),(R Z4062 u63 63),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1806,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u7 Z691 7),Z3524,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R Z1423 u84 84) u124 124),Z4147,(R (R Z1423 u84 84) u124 124),(R (R Z1423 u84 84) u124 124)⟩,(R u7 Z1971 7),Z2627⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2785,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z902,Z3936,Z902,Z902⟩,Z1571,(R (R Z2196 u59 59) u171 171)⟩,⟨⟨Z437,Z2901,Z437,Z437⟩,⟨(R u70 Z1100 70),Z4006,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1710,(R u45 Z2336 45)⟩,⟨⟨Z563,Z3324,Z563,Z563⟩,⟨Z1309,Z4080,Z1309,Z1309⟩,Z1839,Z2477⟩,⟨⟨(R u71 Z730 71),Z3641,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1453 u61 61) u157 157),(R u71 Z2004 71),Z2654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z2698 u84 84) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z775,Z3821,Z775,Z775⟩,Z1497,Z2051⟩,⟨⟨(R u7 Z296 7),Z2819,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z954,Z3956,Z954,Z954⟩,Z1618,(R u60 Z2233 60)⟩,⟨⟨Z477,Z3158,Z477,Z477⟩,⟨(R u71 Z1148 71),Z4030,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1751,(R Z2379 u109 109)⟩,⟨⟨Z612,Z3412,Z612,Z612⟩,⟨(R (R Z1371 u89 89) u123 123),Z4105,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R (R Z1903 u69 69) u109 109),Z2547⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u125 Z2728 125),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u1 Z811 1),Z3904,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1522,Z2117⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2845,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1031,Z3976,Z1031,Z1031⟩,Z1636,Z2258⟩,⟨⟨Z510,(R u125 Z3240 125),Z510,Z510⟩,⟨Z1186,Z4048,Z1186,Z1186⟩,Z1784,Z2427⟩,⟨⟨(R u70 Z664 70),Z3472,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u60 Z1388 60),Z4125,(R u60 Z1388 60),(R u60 Z1388 60)⟩,(R u70 Z1944 70),(R (R Z2591 u113 113) u122 122)⟩⟩,⟨⟨⟨Z141,Z2767,Z141,Z141⟩,⟨Z868,Z3920,Z868,Z868⟩,(R Z1558 u63 63),(R Z2165 u105 105)⟩,⟨⟨(R u65 Z396 65),(R (R Z2885 u64 64) u184 184),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1073 6),Z3992,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1673 65),(R (R (R u45 Z2297 45) u61 61) u173 173)⟩,⟨⟨Z540,(R Z3311 u124 124),Z540,Z540⟩,⟨Z1237,Z4066,Z1237,Z1237⟩,(R Z1821 u164 164),Z2463⟩,⟨⟨(R u7 Z701 7),Z3550,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1428,(R Z4152 u63 63),Z1428,Z1428⟩,(R u7 Z1977 7),(R (R Z2642 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2792,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z909,Z3940,Z909,Z909⟩,Z1579,Z2214⟩,⟨⟨Z446,Z2907,Z446,Z446⟩,⟨Z1110,Z4012,Z1110,Z1110⟩,Z1720,Z2341⟩,⟨⟨Z572,Z3351,Z572,Z572⟩,⟨(R (R Z1319 u89 89) u122 122),Z4085,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1848,Z2483⟩,⟨⟨Z742,Z3651,Z742,Z742⟩,(R u125 Z1470 125),Z2016,(R u60 Z2658 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2703,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z784,Z3854,Z784,Z784⟩,Z1505,Z2061⟩,⟨⟨(R u71 Z302 71),(R Z2832 u63 63),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z972 u148 148),Z3960,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1622,(R u60 Z2237 60)⟩,⟨⟨Z484,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z484,Z484⟩,⟨(R u71 Z1155 71),(R Z4034 u84 84),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1760,(R u45 Z2384 45)⟩,⟨⟨(R (R Z631 u69 69) u109 109),Z3420,(R (R Z631 u69 69) u109 109),(R (R Z631 u69 69) u109 109)⟩,⟨Z1375,Z4109,Z1375,Z1375⟩,(R u6 Z1914 6),(R (R Z2562 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2754,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u65 Z830 65),Z3908,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1528,Z2132⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2850,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1041,Z3980,Z1041,Z1041⟩,Z1640,Z2267⟩,⟨⟨Z519,(R u125 Z3253 125),Z519,Z519⟩,⟨Z1204,Z4052,Z1204,Z1204⟩,Z1795,(R Z2432 u109 109)⟩,⟨⟨(R u70 Z673 70),Z3491,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1392,Z4130,Z1392,Z1392⟩,(R u70 Z1950 70),Z2610⟩⟩,⟨⟨⟨Z164,Z2776,Z164,Z164⟩,⟨Z878,Z3926,Z878,Z878⟩,Z1562,(R Z2169 u122 122)⟩,⟨⟨Z421,Z2890,Z421,Z421⟩,⟨(R Z1079 u150 150),Z3996,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1695,(R (R (R u45 Z2302 45) u61 61) u173 173)⟩,⟨⟨(R Z552 u140 140),(R Z3316 u124 124),(R Z552 u140 140),(R Z552 u140 140)⟩,⟨Z1277,Z4071,Z1277,Z1277⟩,(R Z1825 u164 164),Z2468⟩,⟨⟨(R Z709 u143 143),Z3603,(R Z709 u143 143),(R Z709 u143 143)⟩,⟨Z1433,(R Z4157 u63 63),Z1433,Z1433⟩,(R u71 Z1991 71),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2797,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z919,Z3944,Z919,Z919⟩,Z1587,(R Z2221 u123 123)⟩,⟨⟨Z453,Z2911,Z453,Z453⟩,⟨(R u7 Z1120 7),Z4016,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1725,Z2346⟩,⟨⟨Z577,Z3372,Z577,Z577⟩,⟨Z1333,Z4090,Z1333,Z1333⟩,Z1852,Z2487⟩,⟨⟨Z749,Z3689,Z749,Z749⟩,Z1483,Z2023,(R u60 Z2662 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2712,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z792,Z3896,Z792,Z792⟩,Z1510,(R u57 Z2072 57)⟩,⟨⟨(R u71 Z310 71),Z2836,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z976 u148 148),Z3966,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1626,Z2241⟩,⟨⟨Z493,(R u125 Z3186 125),Z493,Z493⟩,⟨Z1168,(R Z4038 u84 84),Z1168,Z1168⟩,Z1772,(R u45 Z2393 45)⟩,⟨⟨(R u6 Z642 6),Z3427,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1380,Z4115,Z1380,Z1380⟩,(R u6 Z1921 6),(R (R Z2567 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2758,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z849,Z3912,Z849,Z849⟩,Z1535,(R (R Z2141 u58 58) u170 170)⟩,⟨⟨(R u1 Z373 1),Z2862,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1054 u69 69),Z3984,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1650 1),(R Z2274 u124 124)⟩,⟨⟨Z525,Z3294,Z525,Z525⟩,⟨(R u57 Z1223 57),Z4057,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1799,Z2439⟩,⟨⟨(R u70 Z679 70),Z3500,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1402,Z4142,Z1402,Z1402⟩,(R u7 Z1962 7),(R (R Z2618 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2781,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z894 u84 84),Z3930,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1566,(R (R Z2191 u59 59) u171 171)⟩,⟨⟨Z428,Z2896,Z428,Z428⟩,⟨(R u70 Z1093 70),Z4002,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1701,(R u45 Z2332 45)⟩,⟨⟨Z556,Z3320,Z556,Z556⟩,⟨(R (R Z1293 u58 58) u154 154),(R Z4076 u63 63),(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,Z1829,Z2473⟩,⟨⟨(R u71 Z723 71),Z3613,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1440,Z4163,Z1440,Z1440⟩,(R u71 Z1999 71),Z2650⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2804,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z937,Z3948,Z937,Z937⟩,(R (R Z1609 u64 64) u160 160),Z2225⟩,⟨⟨Z460,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z460,Z460⟩,⟨(R u7 Z1127 7),Z4020,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1733,Z2368⟩,⟨⟨Z586,Z3378,Z586,Z586⟩,⟨(R (R Z1345 u59 59) u155 155),Z4095,(R (R Z1345 u59 59) u155 155),(R (R Z1345 u59 59) u155 155)⟩,(R u45 Z1869 45),(R u57 Z2497 57)⟩,⟨⟨Z758,Z3696,Z758,Z758⟩,Z1487,Z2034,Z2666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2685,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z769,Z3817,Z769,Z769⟩,Z1493,Z2045⟩,⟨⟨(R u7 Z292 7),Z2812,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z948 u84 84),Z3953,(R Z948 u84 84),(R Z948 u84 84)⟩,Z1615,Z2230⟩,⟨⟨Z472,(R u125 (R u121 Z3144 121) 125),Z472,Z472⟩,⟨(R u71 Z1142 71),Z4026,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1746,(R Z2376 u109 109)⟩,⟨⟨(R Z601 u5 5),Z3386,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1356,(R Z4101 u63 63),Z1356,Z1356⟩,(R (R Z1900 u69 69) u109 109),(R u57 Z2506 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z2724 u61 61) u181 181),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z804 1),Z3901,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1518,(R u57 Z2080 57)⟩,⟨⟨Z315,Z2841,Z315,Z315⟩,⟨(R Z1025 u5 5),Z3971,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1631,Z2253⟩,⟨⟨Z504,Z3198,Z504,Z504⟩,⟨Z1178,(R Z4044 u84 84),Z1178,Z1178⟩,Z1778,Z2416⟩,⟨⟨(R u6 Z651 6),Z3469,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u60 Z1385 60),Z4121,(R u60 Z1385 60),(R u60 Z1385 60)⟩,(R u70 Z1938 70),(R (R Z2588 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2764,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z860,Z3917,Z860,Z860⟩,Z1545,Z2158⟩,⟨⟨(R u1 Z383 1),(R (R Z2881 u64 64) u184 184),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1067 6),Z3989,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1659 1),(R u45 Z2283 45)⟩,⟨⟨Z532,Z3305,Z532,Z532⟩,⟨(R u57 Z1232 57),Z4063,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1812,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u7 Z694 7),Z3545,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R (R Z1425 u84 84) u124 124),Z4148,(R (R Z1425 u84 84) u124 124),(R (R Z1425 u84 84) u124 124)⟩,(R u7 Z1973 7),Z2630⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2786,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z903,(R Z3937 u63 63),Z903,Z903⟩,Z1572,Z2201⟩,⟨⟨Z440,Z2902,Z440,Z440⟩,⟨(R u70 Z1102 70),Z4007,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1715,(R u45 Z2337 45)⟩,⟨⟨Z564,Z3325,Z564,Z564⟩,⟨Z1312,Z4082,Z1312,Z1312⟩,Z1841,Z2478⟩,⟨⟨(R u71 Z732 71),Z3642,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1454 u61 61) u157 157),Z2005,(R u60 Z2655 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z2699 u84 84) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z777,Z3823,Z777,Z777⟩,Z1499,Z2054⟩,⟨⟨(R u7 Z297 7),Z2829,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z957,Z3957,Z957,Z957⟩,Z1619,Z2234⟩,⟨⟨Z478,Z3178,Z478,Z478⟩,⟨(R u71 Z1150 71),(R Z4031 u63 63),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1752,(R Z2380 u109 109)⟩,⟨⟨Z618,Z3413,Z618,Z618⟩,⟨(R (R Z1372 u89 89) u123 123),Z4106,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R (R Z1904 u69 69) u109 109),Z2548⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u125 Z2735 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z814 u145 145),(R Z3905 u84 84),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1523,Z2121⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2846,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1032,(R Z3977 u63 63),Z1032,Z1032⟩,Z1637,Z2260⟩,⟨⟨Z512,(R u125 Z3241 125),Z512,Z512⟩,⟨Z1187,Z4049,Z1187,Z1187⟩,Z1786,(R Z2429 u109 109)⟩,⟨⟨(R u70 Z667 70),Z3475,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1389,Z4126,Z1389,Z1389⟩,(R u70 Z1946 70),(R (R Z2592 u113 113) u122 122)⟩⟩,⟨⟨⟨Z161,Z2768,Z161,Z161⟩,⟨Z870,Z3923,Z870,Z870⟩,(R Z1559 u63 63),(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u65 Z399 65),Z2887,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1074 6),Z3993,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1679 65),(R (R (R u45 Z2299 45) u61 61) u173 173)⟩,⟨⟨(R Z548 u140 140),(R Z3312 u124 124),(R Z548 u140 140),(R Z548 u140 140)⟩,⟨Z1269,Z4067,Z1269,Z1269⟩,(R Z1822 u164 164),Z2464⟩,⟨⟨(R u7 Z703 7),Z3553,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1429,Z4153,Z1429,Z1429⟩,(R u7 Z1978 7),(R Z2643 u113 113)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2793,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z911,Z3941,Z911,Z911⟩,Z1581,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z448,Z2908,Z448,Z448⟩,⟨(R u7 Z1113 7),(R Z4013 u63 63),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1721,Z2342⟩,⟨⟨Z574,Z3352,Z574,Z574⟩,⟨(R (R Z1320 u89 89) u122 122),Z4086,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1849,Z2484⟩,⟨⟨Z743,Z3661,Z743,Z743⟩,(R Z1475 u89 89),Z2017,Z2659⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2706,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z786,Z3866,Z786,Z786⟩,Z1506,Z2063⟩,⟨⟨(R u71 Z303 71),Z2833,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z973 u148 148),Z3963,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1623,Z2238⟩,⟨⟨Z486,(R (R (R Z3182 u61 61) u64 64) u190 190),Z486,Z486⟩,⟨(R u71 Z1156 71),(R Z4035 u84 84),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1763,(R u45 Z2386 45)⟩,⟨⟨Z633,Z3422,Z633,Z633⟩,⟨Z1376,Z4111,Z1376,Z1376⟩,(R u6 Z1915 6),(R (R Z2563 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2755,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z840 u89 89) u113 113),Z3909,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1531,Z2135⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2856,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1043,(R Z3981 u84 84),Z1043,Z1043⟩,(R u1 Z1644 1),(R Z2270 u124 124)⟩,⟨⟨Z521,Z3257,Z521,Z521⟩,⟨(R Z1210 u84 84),Z4053,(R Z1210 u84 84),(R Z1210 u84 84)⟩,Z1796,(R Z2434 u109 109)⟩,⟨⟨(R u70 Z674 70),Z3495,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u60 Z1393 60),(R Z4131 u63 63),(R u60 Z1393 60),(R u60 Z1393 60)⟩,(R u70 Z1951 70),Z2613⟩⟩,⟨⟨⟨(R Z188 u84 84),Z2777,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z880,Z3927,Z880,Z880⟩,Z1563,Z2170⟩,⟨⟨Z422,Z2891,Z422,Z422⟩,⟨(R u70 Z1086 70),Z3999,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1696,Z2329⟩,⟨⟨(R Z553 u140 140),Z3317,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨Z1286,Z4072,Z1286,Z1286⟩,Z1826,Z2469⟩,⟨⟨(R u71 Z717 71),Z3608,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1434,Z4158,Z1434,Z1434⟩,(R u71 Z1993 71),Z2647⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2800,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z921,(R Z3945 u84 84),Z921,Z921⟩,Z1595,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z454,(R u57 Z2926 57),Z454,Z454⟩,⟨(R u7 Z1122 7),Z4017,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1727,Z2348⟩,⟨⟨Z578,Z3373,Z578,Z578⟩,⟨Z1336,Z4091,Z1336,Z1336⟩,(R u45 Z1860 45),(R u57 Z2490 57)⟩,⟨⟨Z751,Z3690,Z751,Z751⟩,Z1484,Z2025,Z2663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z795 1),Z3897,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1511,(R u57 Z2074 57)⟩,⟨⟨(R u71 Z311 71),Z2837,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z977 u148 148),Z3967,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1627,(R u60 Z2242 60)⟩,⟨⟨Z495,(R u125 Z3187 125),Z495,Z495⟩,⟨Z1170,(R Z4040 u84 84),Z1170,Z1170⟩,Z1773,(R u45 Z2395 45)⟩,⟨⟨(R u6 Z644 6),Z3430,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1381,Z4116,Z1381,Z1381⟩,(R u6 Z1923 6),Z2579⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2759,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z850,Z3913,Z850,Z850⟩,Z1536,(R (R Z2142 u58 58) u170 170)⟩,⟨⟨(R u1 Z376 1),Z2863,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1055 u69 69),Z3985,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1653 1),(R Z2275 u124 124)⟩,⟨⟨Z526,Z3298,Z526,Z526⟩,⟨(R u57 Z1225 57),Z4058,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1800,Z2450⟩,⟨⟨Z682,Z3501,Z682,Z682⟩,⟨Z1404,Z4143,Z1404,Z1404⟩,(R u7 Z1965 7),(R (R Z2619 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2782,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z898,Z3931,Z898,Z898⟩,Z1567,(R (R Z2193 u59 59) u171 171)⟩,⟨⟨Z431,Z2897,Z431,Z431⟩,⟨(R u70 Z1095 70),Z4003,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1704,(R u45 Z2333 45)⟩,⟨⟨Z557,Z3321,Z557,Z557⟩,⟨(R (R Z1294 u58 58) u154 154),Z4077,(R (R Z1294 u58 58) u154 154),(R (R Z1294 u58 58) u154 154)⟩,Z1830,Z2474⟩,⟨⟨(R u71 Z726 71),Z3632,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R (R Z1450 u61 61) u157 157),(R Z4164 u63 63),(R (R Z1450 u61 61) u157 157),(R (R Z1450 u61 61) u157 157)⟩,(R u71 Z2000 71),Z2651⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2806,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z939,Z3949,Z939,Z939⟩,(R (R Z1610 u64 64) u160 160),(R u60 Z2226 60)⟩,⟨⟨Z463,(R u125 (R u121 Z3132 121) 125),Z463,Z463⟩,⟨(R u7 Z1129 7),Z4021,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1736,Z2369⟩,⟨⟨(R u45 Z590 45),Z3380,(R u45 Z590 45),(R u45 Z590 45)⟩,⟨(R (R Z1346 u59 59) u155 155),Z4096,(R (R Z1346 u59 59) u155 155),(R (R Z1346 u59 59) u155 155)⟩,(R Z1875 u5 5),(R u57 Z2499 57)⟩,⟨⟨Z760,Z3756,Z760,Z760⟩,Z1488,Z2035,(R u60 Z2667 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z2695 u84 84) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z771,Z3818,Z771,Z771⟩,Z1494,Z2048⟩,⟨⟨(R u7 Z293 7),Z2813,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z950,Z3954,Z950,Z950⟩,Z1616,(R u60 Z2231 60)⟩,⟨⟨Z474,(R u125 (R u121 Z3149 121) 125),Z474,Z474⟩,⟨(R u71 Z1144 71),Z4027,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1748,(R Z2377 u109 109)⟩,⟨⟨Z607,Z3388,Z607,Z607⟩,⟨Z1365,Z4102,Z1365,Z1365⟩,(R Z1901 u69 69),Z2511⟩⟩,⟨⟨⟨Z35,(R (R Z2725 u61 61) u181 181),Z35,Z35⟩,⟨(R u1 Z806 1),Z3902,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1519,(R u57 (R u45 Z2081 45) 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2843,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1027 u5 5),Z3972,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1634,Z2254⟩,⟨⟨Z506,(R Z3210 u122 122),Z506,Z506⟩,⟨Z1181,(R Z4046 u84 84),Z1181,Z1181⟩,Z1780,Z2418⟩,⟨⟨(R u6 Z653 6),Z3470,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1386,(R Z4122 u63 63),Z1386,Z1386⟩,(R u70 Z1940 70),(R (R Z2589 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2765,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z863,Z3918,Z863,Z863⟩,Z1546,Z2161⟩,⟨⟨(R u1 Z385 1),(R (R Z2883 u64 64) u184 184),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1069 6),Z3990,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1661 u161 161),(R u45 Z2285 45)⟩,⟨⟨Z534,Z3306,Z534,Z534⟩,⟨(R u57 Z1234 57),Z4064,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1818,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u7 Z695 7),Z3546,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R (R Z1426 u84 84) u124 124),Z4149,(R (R Z1426 u84 84) u124 124),(R (R Z1426 u84 84) u124 124)⟩,(R u7 Z1974 7),Z2639⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2790,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z905,(R Z3938 u63 63),Z905,Z905⟩,Z1573,Z2203⟩,⟨⟨Z442,Z2904,Z442,Z442⟩,⟨(R u70 Z1103 70),Z4008,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1716,(R u45 Z2339 45)⟩,⟨⟨Z565,Z3327,Z565,Z565⟩,⟨(R (R Z1317 u89 89) u122 122),Z4083,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1846,Z2479⟩,⟨⟨Z735,Z3644,Z735,Z735⟩,(R u125 Z1458 125),Z2011,(R u60 Z2656 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2700,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z778,Z3824,Z778,Z778⟩,Z1500,Z2059⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z2830 u63 63),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z958,Z3958,Z958,Z958⟩,Z1620,(R u60 Z2235 60)⟩,⟨⟨Z480,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z480,Z480⟩,⟨(R u71 Z1152 71),(R Z4032 u84 84),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1754,Z2382⟩,⟨⟨(R (R Z628 u69 69) u109 109),Z3415,(R (R Z628 u69 69) u109 109),(R (R Z628 u69 69) u109 109)⟩,⟨(R Z1373 u123 123),Z4107,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1905,Z2551⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2749 u113 113),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u65 Z821 65),(R Z3906 u84 84),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1525,Z2124⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2847,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1034,(R Z3978 u63 63),Z1034,Z1034⟩,Z1638,Z2262⟩,⟨⟨Z513,(R u125 Z3251 125),Z513,Z513⟩,⟨Z1191,Z4050,Z1191,Z1191⟩,Z1789,(R Z2430 u109 109)⟩,⟨⟨(R u70 Z668 70),Z3488,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u60 Z1390 60),Z4127,(R u60 Z1390 60),(R u60 Z1390 60)⟩,(R u70 Z1947 70),Z2594⟩⟩,⟨⟨⟨Z162,Z2770,Z162,Z162⟩,⟨Z871,Z3924,Z871,Z871⟩,(R Z1560 u63 63),(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u65 Z405 65),Z2888,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1076 6),Z3994,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1687 u105 105) u113 113),(R (R (R u45 Z2300 45) u61 61) u173 173)⟩,⟨⟨(R Z550 u140 140),(R Z3313 u124 124),(R Z550 u140 140),(R Z550 u140 140)⟩,⟨Z1274,Z4069,Z1274,Z1274⟩,(R Z1823 u164 164),Z2465⟩,⟨⟨(R u7 Z704 7),Z3557,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1430,Z4154,Z1430,Z1430⟩,(R Z1979 u167 167),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2794,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z913,Z3942,Z913,Z913⟩,Z1584,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z450,Z2909,Z450,Z450⟩,⟨(R u7 Z1116 7),(R Z4014 u63 63),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1722,Z2343⟩,⟨⟨Z575,Z3353,Z575,Z575⟩,⟨(R Z1321 u122 122),Z4088,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1850,Z2485⟩,⟨⟨Z745,Z3665,Z745,Z745⟩,Z1481,Z2019,Z2660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2707,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z787,Z3868,Z787,Z787⟩,Z1508,(R u57 Z2067 57)⟩,⟨⟨(R u71 Z308 71),Z2834,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z974 u148 148),Z3964,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1624,(R u60 Z2239 60)⟩,⟨⟨Z487,(R (R (R Z3183 u58 58) u61 61) u190 190),Z487,Z487⟩,⟨Z1158,(R Z4036 u84 84),Z1158,Z1158⟩,Z1768,Z2387⟩,⟨⟨(R u6 Z635 6),Z3424,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1378,(R Z4112 u63 63),Z1378,Z1378⟩,(R u6 Z1918 6),(R (R Z2565 u58 58) u178 178)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2756,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z845,Z3910,Z845,Z845⟩,Z1532,(R (R Z2138 u58 58) u170 170)⟩,⟨⟨Z368,Z2858,Z368,Z368⟩,⟨(R Z1051 u69 69),(R Z3982 u84 84),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1647 1),(R Z2272 u124 124)⟩,⟨⟨Z522,(R Z3262 u123 123),Z522,Z522⟩,⟨(R Z1212 u84 84),Z4055,(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z1797,Z2435⟩,⟨⟨(R u70 Z676 70),Z3496,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u60 Z1394 60),Z4140,(R u60 Z1394 60),(R u60 Z1394 60)⟩,Z1952,(R (R Z2615 u59 59) u179 179)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z2778,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z889,Z3928,Z889,Z889⟩,Z1564,Z2185⟩,⟨⟨Z424,Z2892,Z424,Z424⟩,⟨(R u70 Z1089 70),Z4000,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1698,(R u45 Z2330 45)⟩,⟨⟨Z554,Z3318,Z554,Z554⟩,⟨(R (R Z1291 u58 58) u154 154),Z4073,(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,Z1827,Z2470⟩,⟨⟨(R u71 Z720 71),Z3610,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1436,Z4160,Z1436,Z1436⟩,(R u71 Z1994 71),Z2648⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2801,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z924,(R Z3946 u84 84),Z924,Z924⟩,Z1598,Z2223⟩,⟨⟨Z457,(R u57 Z2927 57),Z457,Z457⟩,⟨(R u7 Z1124 7),Z4018,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1730,Z2366⟩,⟨⟨Z579,Z3375,Z579,Z579⟩,⟨Z1339,Z4092,Z1339,Z1339⟩,(R u45 Z1863 45),(R u57 Z2493 57)⟩,⟨⟨Z752,Z3691,Z752,Z752⟩,Z1485,Z2028,(R u60 Z2664 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2719,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z798 1),Z3898,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1512,(R u45 Z2075 45)⟩,⟨⟨(R u71 Z312 71),Z2838,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1013,Z3968,Z1013,Z1013⟩,Z1628,(R u60 Z2243 60)⟩,⟨⟨Z496,(R u125 Z3188 125),Z496,Z496⟩,⟨Z1172,(R Z4041 u84 84),Z1172,Z1172⟩,Z1774,Z2413⟩,⟨⟨(R u6 Z647 6),Z3441,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u60 Z1382 60),Z4117,(R u60 Z1382 60),(R u60 Z1382 60)⟩,(R u6 Z1924 6),Z2580⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2760,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z854,Z3914,Z854,Z854⟩,Z1537,(R (R Z2143 u58 58) u170 170)⟩,⟨⟨(R u1 Z377 1),Z2871,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1057,Z3986,Z1057,Z1057⟩,(R u1 Z1655 1),(R u45 Z2277 45)⟩,⟨⟨Z527,Z3299,Z527,Z527⟩,⟨(R u57 Z1226 57),Z4059,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1803,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z686,Z3505,Z686,Z686⟩,⟨Z1407,Z4145,Z1407,Z1407⟩,(R u7 Z1967 7),(R (R Z2620 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2783,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z899,Z3932,Z899,Z899⟩,Z1569,(R (R Z2194 u59 59) u171 171)⟩,⟨⟨Z433,Z2898,Z433,Z433⟩,⟨(R u70 Z1097 70),Z4004,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1705,(R u45 Z2334 45)⟩,⟨⟨Z558,Z3322,Z558,Z558⟩,⟨(R (R Z1295 u58 58) u154 154),Z4078,(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,Z1835,Z2475⟩,⟨⟨(R u71 Z727 71),Z3633,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R (R Z1451 u61 61) u157 157),(R Z4167 u63 63),(R (R Z1451 u61 61) u157 157),(R (R Z1451 u61 61) u157 157)⟩,(R u71 Z2002 71),(R u60 Z2652 60)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2807,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z942,Z3950,Z942,Z942⟩,(R (R Z1612 u64 64) u160 160),Z2227⟩,⟨⟨Z466,(R u125 (R u121 Z3136 121) 125),Z466,Z466⟩,⟨(R u7 Z1130 7),Z4022,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1741,Z2371⟩,⟨⟨(R u45 Z593 45),Z3382,(R u45 Z593 45),(R u45 Z593 45)⟩,⟨(R (R Z1347 u59 59) u155 155),Z4097,(R (R Z1347 u59 59) u155 155),(R (R Z1347 u59 59) u155 155)⟩,Z1879,(R u57 Z2502 57)⟩,⟨⟨Z761,Z3767,Z761,Z761⟩,Z1490,Z2039,Z2674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z2697 u84 84) u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z772,Z3820,Z772,Z772⟩,Z1496,Z2049⟩,⟨⟨(R u7 Z295 7),Z2818,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z952,Z3955,Z952,Z952⟩,Z1617,Z2232⟩,⟨⟨Z475,(R u125 (R Z3155 u109 109) 125),Z475,Z475⟩,⟨(R u71 Z1146 71),Z4028,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1749,(R Z2378 u109 109)⟩,⟨⟨Z609,Z3390,Z609,Z609⟩,⟨(R (R Z1370 u89 89) u123 123),Z4103,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R (R Z1902 u69 69) u109 109),Z2541⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z2726 u61 61) u181 181),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u1 Z808 1),Z3903,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1520,(R u57 (R u45 Z2083 45) 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2844,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1029 u5 5),Z3975,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1635,Z2256⟩,⟨⟨Z507,(R u125 Z3239 125),Z507,Z507⟩,⟨Z1184,(R (R Z4047 u63 63) u84 84),Z1184,Z1184⟩,Z1783,Z2425⟩,⟨⟨(R Z656 u142 142),Z3471,(R Z656 u142 142),(R Z656 u142 142)⟩,⟨Z1387,Z4124,Z1387,Z1387⟩,(R u70 Z1941 70),(R Z2590 u113 113)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2766,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z866,Z3919,Z866,Z866⟩,(R Z1557 u63 63),(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R Z391 u137 137),(R (R Z2884 u64 64) u184 184),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1071 6),Z3991,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1670 65),(R u45 Z2291 45)⟩,⟨⟨Z538,Z3310,Z538,Z538⟩,⟨(R u57 Z1235 57),Z4065,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1820 u164 164),Z2462⟩,⟨⟨(R u7 Z697 7),Z3547,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R (R Z1427 u84 84) u124 124),Z4151,(R (R Z1427 u84 84) u124 124),(R (R Z1427 u84 84) u124 124)⟩,(R u7 Z1976 7),(R (R Z2641 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2791,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z907,Z3939,Z907,Z907⟩,Z1578,Z2205⟩,⟨⟨Z443,Z2906,Z443,Z443⟩,⟨Z1105,Z4011,Z1105,Z1105⟩,Z1718,Z2340⟩,⟨⟨Z569,Z3328,Z569,Z569⟩,⟨(R (R Z1318 u89 89) u122 122),Z4084,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1847,Z2482⟩,⟨⟨Z739,Z3645,Z739,Z739⟩,(R u125 Z1469 125),Z2013,Z2657⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2701,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z781,Z3825,Z781,Z781⟩,Z1502,Z2060⟩,⟨⟨(R u71 Z301 71),(R Z2831 u63 63),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z963,Z3959,Z963,Z963⟩,Z1621,Z2236⟩,⟨⟨Z481,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z481,Z481⟩,⟨(R u71 Z1153 71),(R Z4033 u84 84),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1758,(R u45 Z2383 45)⟩,⟨⟨(R (R Z630 u69 69) u109 109),Z3417,(R (R Z630 u69 69) u109 109),(R (R Z630 u69 69) u109 109)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4108,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u6 Z1912 6),Z2560⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2753,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u65 Z824 65),Z3907,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1526,Z2126⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2849,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1037,Z3979,Z1037,Z1037⟩,Z1639,Z2264⟩,⟨⟨Z516,(R u125 Z3252 125),Z516,Z516⟩,⟨Z1198,Z4051,Z1198,Z1198⟩,Z1794,(R Z2431 u109 109)⟩,⟨⟨(R u70 Z670 70),Z3489,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u60 Z1391 60),Z4128,(R u60 Z1391 60),(R u60 Z1391 60)⟩,(R u70 Z1949 70),Z2606⟩⟩,⟨⟨⟨Z163,Z2771,Z163,Z163⟩,⟨Z876,Z3925,Z876,Z876⟩,Z1561,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z2889,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1077 6),Z3995,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1693,(R (R (R u45 Z2301 45) u61 61) u173 173)⟩,⟨⟨(R Z551 u140 140),(R Z3315 u124 124),(R Z551 u140 140),(R Z551 u140 140)⟩,⟨Z1275,Z4070,Z1275,Z1275⟩,(R Z1824 u164 164),Z2466⟩,⟨⟨(R u7 Z706 7),Z3602,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1431,Z4156,Z1431,Z1431⟩,(R u71 Z1988 71),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2796,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z916,Z3943,Z916,Z916⟩,Z1586,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z451,Z2910,Z451,Z451⟩,⟨(R u7 Z1118 7),(R Z4015 u84 84),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1724,Z2345⟩,⟨⟨Z576,Z3359,Z576,Z576⟩,⟨Z1322,(R Z4089 u63 63),Z1322,Z1322⟩,Z1851,Z2486⟩,⟨⟨Z746,Z3670,Z746,Z746⟩,Z1482,Z2022,(R u60 Z2661 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2710,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z789,Z3895,Z789,Z789⟩,Z1509,(R u57 (R u45 Z2070 45) 57)⟩,⟨⟨(R u71 Z309 71),Z2835,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z975 u148 148),Z3965,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1625,(R u60 Z2240 60)⟩,⟨⟨Z490,(R (R (R Z3184 u58 58) u64 64) u190 190),Z490,Z490⟩,⟨Z1163,(R Z4037 u84 84),Z1163,Z1163⟩,Z1769,Z2389⟩,⟨⟨(R u6 Z638 6),Z3425,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u60 Z1379 60),Z4113,(R u60 Z1379 60),(R u60 Z1379 60)⟩,(R u6 Z1920 6),(R (R Z2566 u58 58) u178 178)⟩⟩,⟨⟨⟨Z88,Z2757,Z88,Z88⟩,⟨Z847,Z3911,Z847,Z847⟩,Z1534,(R (R Z2140 u58 58) u170 170)⟩,⟨⟨(R u1 Z370 1),Z2859,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1053 u69 69),Z3983,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1649 1),(R Z2273 u124 124)⟩,⟨⟨Z524,Z3292,Z524,Z524⟩,⟨(R u57 Z1220 57),Z4056,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1798,Z2437⟩,⟨⟨(R u70 Z677 70),Z3498,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u60 Z1395 60),Z4141,(R u60 Z1395 60),(R u60 Z1395 60)⟩,Z1958,(R (R Z2616 u59 59) u179 179)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2780,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z892 u84 84),Z3929,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1565,Z2188⟩,⟨⟨Z425,Z2895,Z425,Z425⟩,⟨(R u70 Z1091 70),Z4001,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1699,(R u45 Z2331 45)⟩,⟨⟨Z555,Z3319,Z555,Z555⟩,⟨(R (R Z1292 u58 58) u154 154),Z4075,(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,Z1828,Z2471⟩,⟨⟨(R u71 Z721 71),Z3611,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1439,(R Z4161 u63 63),Z1439,Z1439⟩,(R u71 Z1997 71),(R u60 Z2649 60)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2803,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z935,Z3947,Z935,Z935⟩,Z1601,Z2224⟩,⟨⟨Z459,(R u57 Z2928 57),Z459,Z459⟩,⟨(R u7 Z1126 7),Z4019,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1731,Z2367⟩,⟨⟨Z580,Z3376,Z580,Z580⟩,⟨(R (R Z1344 u59 59) u155 155),Z4094,(R (R Z1344 u59 59) u155 155),(R (R Z1344 u59 59) u155 155)⟩,(R u45 Z1866 45),(R u57 Z2496 57)⟩,⟨⟨Z755,Z3694,Z755,Z755⟩,Z1486,Z2033,(R u60 Z2665 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z2721 u61 61) u181 181),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z800 1),Z3899,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1513,(R u57 (R u45 Z2076 45) 57)⟩,⟨⟨(R u71 Z313 71),Z2839,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1019,Z3969,Z1019,Z1019⟩,Z1629,Z2250⟩,⟨⟨Z500,(R u125 Z3193 125),Z500,Z500⟩,⟨Z1174,(R Z4042 u84 84),Z1174,Z1174⟩,Z1775,Z2414⟩,⟨⟨(R u6 Z648 6),Z3445,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1383,Z4118,Z1383,Z1383⟩,(R u6 Z1925 6),Z2583⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2761,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z856,Z3915,Z856,Z856⟩,Z1539,Z2154⟩,⟨⟨(R u1 Z379 1),Z2875,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1060 6),Z3987,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1656 1),(R u45 Z2278 45)⟩,⟨⟨Z528,Z3300,Z528,Z528⟩,⟨(R u57 Z1229 57),Z4061,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1804,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u7 Z688 7),Z3517,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1413,(R Z4146 u63 63),Z1413,Z1413⟩,(R u7 Z1968 7),Z2626⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2784,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z900,Z3935,Z900,Z900⟩,Z1570,(R (R Z2195 u59 59) u171 171)⟩,⟨⟨Z434,Z2899,Z434,Z434⟩,⟨(R u70 Z1099 70),Z4005,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1707,(R u45 Z2335 45)⟩,⟨⟨Z560,Z3323,Z560,Z560⟩,⟨Z1307,Z4079,Z1307,Z1307⟩,Z1836,Z2476⟩,⟨⟨(R u71 Z729 71),Z3635,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1452 u61 61) u157 157),(R u71 Z2003 71),Z2653⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2809,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z945 u84 84),Z3951,(R Z945 u84 84),(R Z945 u84 84)⟩,(R (R Z1613 u64 64) u160 160),Z2228⟩,⟨⟨Z468,(R u125 (R u121 Z3138 121) 125),Z468,Z468⟩,⟨(R Z1132 u151 151),Z4024,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1742,Z2372⟩,⟨⟨(R u45 Z596 45),Z3384,(R u45 Z596 45),(R u45 Z596 45)⟩,⟨Z1353,Z4098,Z1353,Z1353⟩,Z1884,(R u57 Z2503 57)⟩,⟨⟨Z763,Z3773,Z763,Z763⟩,Z1491,Z2042,Z2676⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437828 ok2437828)
