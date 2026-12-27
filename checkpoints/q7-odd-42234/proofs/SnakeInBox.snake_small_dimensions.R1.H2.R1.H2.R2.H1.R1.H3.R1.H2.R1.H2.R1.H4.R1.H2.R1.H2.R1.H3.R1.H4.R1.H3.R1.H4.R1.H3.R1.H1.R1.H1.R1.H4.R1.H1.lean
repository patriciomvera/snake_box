import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s2439571 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140203706269886) (lf 155653) (lf 155653)) (node (lf 96218610196643) (lf 14362001415) (lf 96218610196643) (lf 96218610196643)) (lf 106115691421857) (lf 69825498701911)) (node (node (lf 1302673) (lf 3490073) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 119856968712216) (lf 3288719399) (lf 3288719399)) (lf 99135754527527676485877768) (lf 128108474179749)) (node (node (lf 1253401) (lf 3490121) (lf 1253401) (lf 1253401)) (node (lf 104465954168998) (lf 136351925076026) (lf 104465954168998) (lf 104465954168998)) (lf 1712209) (lf 62129722712165)) (node (node (lf 10805829787) (lf 3244417) (lf 10805829787) (lf 10805829787)) (node (lf 68723839311931) (lf 138553766936676) (lf 68723839311931) (lf 68723839311931)) (lf 136904298930389) (lf 132507057856689))) (node (node (node (lf 73733) (lf 8389533761) (lf 73733) (lf 73733)) (node (lf 128104984289445) (lf 16912449543) (lf 128104984289445) (lf 128104984289445)) (lf 5570601027) (lf 123710025162911)) (node (node (lf 1319057) (lf 3162411) (lf 1319057) (lf 1319057)) (node (lf 16040452263) (lf 119858042454056) (lf 16040452263) (lf 16040452263)) (lf 1663051) (lf 66527500755045)) (node (node (lf 119307817394325) (lf 3391845) (lf 119307817394325) (lf 119307817394325)) (node (lf 35737953542185) (lf 117661166649416) (lf 35737953542185) (lf 35737953542185)) (lf 5839151171) (lf 139104127639757)) (node (node (lf 106113677910169) (lf 12214255621) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557138605) (lf 139654889193596) (lf 106115557138605) (lf 106115557138605)) (lf 104576584825608357357895706) (lf 2040021))) (node (node (node (lf 1630343) (lf 3416479) (lf 1630343) (lf 1630343)) (node (lf 129204361732267) (lf 13422362641) (lf 129204361732267) (lf 129204361732267)) (lf 125908377182403) (lf 123710025212113)) (node (node (lf 29139004465171) (lf 3522869) (lf 29139004465171) (lf 29139004465171)) (node (lf 8855234388183685070992) (lf 123157382692916) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1053962173398221003) (lf 66527500509225)) (node (node (lf 10404368998033204142098) (lf 3285391) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115288719513) (lf 16107864176) (lf 106115288719513) (lf 106115288719513)) (lf 12617996333166656897094) (lf 69826572574823)) (node (node (lf 3422871587) (lf 15301910628) (lf 3422871587) (lf 3422871587)) (lf 69823216705583) (lf 53332555816989) (lf 136904835801273))) (node (node (node (lf 1417361) (lf 3162383) (lf 1417361) (lf 1417361)) (node (lf 4094009381) (lf 16107044881) (lf 4094009381) (lf 4094009381)) (lf 56630687948871) (lf 7181475939)) (node (node (lf 47832447000599) (lf 3277119) (lf 47832447000599) (lf 47832447000599)) (node (lf 11363464596172608667668) (lf 12214648886) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8707854109071898132676) (lf 61030076604459)) (node (node (lf 12684861595) (lf 3506553) (lf 12684861595) (lf 12684861595)) (node (lf 1531963) (lf 128657491050586) (lf 1531963) (lf 1531963)) (lf 66526426882121) (lf 1144046262788374734)) (node (node (lf 95119098552483) (lf 10200743943) (lf 95119098552483) (lf 95119098552483)) (lf 105015911309471) (lf 139103322218701) (lf 8389369917)))) (node (node (node (node (lf 9518817198302440767492) (lf 8523849825) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 783718705347707014) (lf 15033171975) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115557171361) (lf 69825364451407)) (node (node (lf 1433735) (lf 3178785) (lf 1433735) (lf 1433735)) (node (lf 4228243499) (lf 128653061865496) (lf 4228243499) (lf 4228243499)) (lf 128107668906183) (lf 1062977070777794724)) (node (node (lf 84628054252196339615170568) (lf 3473751) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 104465886920854) (lf 14228652096) (lf 104465886920854) (lf 104465886920854)) (lf 114912858317001) (lf 59930565189677)) (node (node (lf 10671579287) (lf 1105925) (lf 10671579287) (lf 10671579287)) (node (lf 68723570860077) (lf 16643981414) (lf 68723570860077) (lf 68723570860077)) (lf 123709622395033) (lf 8892402629997261095088))) (node (node (node (lf 1122437) (lf 8120967233) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034123428) (lf 10200743953) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624713411) (lf 140202699612375)) (node (node (lf 1543675923) (lf 3326251) (lf 1543675923) (lf 1543675923)) (node (lf 91882494649641645491191824) (lf 128654135607336) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 58829979607107) (lf 62129454243913)) (node (node (lf 7969714099905612644488) (lf 3539301) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 66524279119913) (lf 13422608456) (lf 66524279119913) (lf 66524279119913)) (lf 14832836821) (lf 132507057823917)) (node (node (lf 123705863938201) (lf 12885426181) (lf 123705863938201) (lf 123705863938201)) (lf 139101174472861) (lf 122610379350171) (lf 2072757))) (node (node (node (lf 79791760533807327459983364) (lf 3547567) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102816082649251) (lf 14362001425) (lf 102816082649251) (lf 102816082649251)) (lf 7822338331541218279556) (lf 123710025113761)) (node (node (lf 117108257235091) (lf 3473719) (lf 117108257235091) (lf 117108257235091)) (node (lf 3959857203) (lf 131953475846196) (lf 3959857203) (lf 3959857203)) (lf 6241755205) (lf 136904835899593)) (node (node (lf 120409073885339) (lf 3359091) (lf 120409073885339) (lf 120409073885339)) (node (lf 136901614297241) (lf 119861129461846) (lf 136901614297241) (lf 136901614297241)) (lf 12617996332616565440534) (lf 61030076833871)) (node (node (lf 11476983971) (lf 15704563818) (lf 11476983971) (lf 11476983971)) (lf 96111964126363120197550110) (lf 123709890978005) (lf 8389615707))) (node (node (node (lf 1679493) (lf 3326223) (lf 1679493) (lf 1679493)) (node (lf 11611234469) (lf 16912449553) (lf 11611234469) (lf 11611234469)) (lf 118211393167559) (lf 6913024067)) (node (node (lf 84023517438318590189256710) (lf 3359043) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 138550679928886) (lf 1499191) (lf 1499191)) (lf 7449862223) (lf 109412288167125515646877738)) (node (node (lf 14832378013) (lf 3375485) (lf 14832378013) (lf 14832378013)) (node (lf 94905178115550791936065562) (lf 139652607492186) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 66526963769369) (lf 1144046262788145326)) (node (node (lf 125905692598437) (lf 12080021511) (lf 125905692598437) (lf 125905692598437)) (lf 140200551833775) (lf 9298167940976811344076) (lf 16980353213)))) (node (node (node (node (lf 1204359) (lf 8523817025) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 835591) (lf 22542605918217) (lf 22542605918217)) (lf 869299194305118384) (lf 105784551419033653416149022)) (node (node (lf 1695919) (lf 3178789) (lf 1695919) (lf 1695919)) (node (lf 11879702699) (lf 139648178307096) (lf 11879702699) (lf 11879702699)) (lf 128106595131529) (lf 61029808136231)) (node (node (lf 84122774184073) (lf 3391835) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772813337) (lf 125357211287616) (lf 31339772813337) (lf 31339772813337)) (lf 123709085556937) (lf 68726792429645)) (node (node (lf 14966579351) (lf 1187845) (lf 14966579351) (lf 14966579351)) (node (lf 95509714830349899919622172) (lf 136355146301546) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1794139) (lf 1007715))) (node (node (node (lf 1105927) (lf 3162371) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034107016) (lf 12080021521) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55530236715075) (lf 140202699579599)) (node (node (lf 5570256915) (lf 3260721) (lf 5570256915) (lf 5570256915)) (node (lf 106114751783081) (lf 139649252048936) (lf 106114751783081) (lf 106114751783081)) (lf 129206375243971) (lf 57731273269289)) (node (node (lf 7969822190145161560200) (lf 3457383) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 66524816023577) (lf 138551887888456) (lf 66524816023577) (lf 66524816023577)) (lf 14832803989) (lf 139104127590573)) (node (node (lf 8264866511433774596240) (lf 1736709) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1564735) (lf 999920078253801626) (lf 1135043460841767092))) (node (node (node (lf 7379382255801213173892) (lf 3260681) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 837765199746654370) (lf 15033171985) (lf 837765199746654370) (lf 837765199746654370)) (lf 8412670172896167501956) (lf 123709622460577)) (node (node (lf 6641530511650192507012) (lf 3359035) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691405347) (lf 102266795671606) (lf 3691405347) (lf 3691405347)) (lf 14832738507) (lf 136905372803241)) (node (node (lf 837756402579759250) (lf 3506547) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101716973658265) (lf 128657222615126) (lf 101716973658265) (lf 101716973658265)) (lf 122060287959190) (lf 69826438291503)) (node (node (lf 55528088969251) (lf 16644087928) (lf 55528088969251) (lf 55528088969251)) (lf 106115691405471) (lf 121510733455565) (lf 8523833403))) (node (node (node (lf 918828892453732484) (lf 3195157) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12685025453) (lf 92369177608216) (lf 12685025453) (lf 12685025453)) (lf 1646665) (lf 59930162520101)) (node (node (lf 100615985504407) (lf 3227973) (lf 100615985504407) (lf 100615985504407)) (node (lf 34638307581975) (lf 14228602938) (lf 34638307581975) (lf 34638307581975)) (lf 16040730831) (lf 130307900137643)) (node (node (lf 1302559) (lf 3473789) (lf 1302559) (lf 1302559)) (node (lf 105015911211163) (lf 131956428636256) (lf 105015911211163) (lf 105015911211163)) (lf 119311441764505) (lf 111225344864161882050265136)) (node (node (lf 8412526040113757855876) (lf 12482723847) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9371810785588483047582) (lf 9298154428528259072156) (lf 8523735103)))) (node (node (node (node (lf 1597587) (lf 8389599345) (lf 1597587) (lf 1597587)) (node (lf 89464347826477860678565896) (lf 16107044871) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 869298094524989600) (lf 140202833862875)) (node (node (lf 270353) (lf 3375401) (lf 270353) (lf 270353)) (node (lf 11745452199) (lf 105564391079976) (lf 11745452199) (lf 11745452199)) (lf 8560226109437932765320) (lf 13208364209916567142438)) (node (node (lf 119307817394327) (lf 3318163) (lf 119307817394327) (lf 119307817394327)) (node (lf 66524816023607) (lf 136352327729216) (lf 66524816023607) (lf 66524816023607)) (lf 8265082710607389065360) (lf 132507057873125)) (node (node (lf 53330676293657) (lf 11274616837) (lf 53330676293657) (lf 53330676293657)) (node (lf 139101174472891) (lf 138554572243056) (lf 139101174472891) (lf 139101174472891)) (lf 52232909905995) (lf 679987))) (node (node (node (lf 581639) (lf 3227907) (lf 581639) (lf 581639)) (node (lf 58827831861283) (lf 12482723857) (lf 58827831861283) (lf 58827831861283)) (lf 117111478853827) (lf 9371954918370892693662)) (node (node (lf 10403111059) (lf 3391797) (lf 10403111059) (lf 10403111059)) (node (lf 132503030833321) (lf 109963242962996) (lf 132503030833321) (lf 132503030833321)) (lf 129207314800843) (lf 66527500738633)) (node (node (lf 50031738724379) (lf 3391851) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107974313) (lf 15034122336) (lf 101717107974313) (lf 101717107974313)) (lf 48934106488855) (lf 9298226494919463764140)) (node (node (lf 2617548835) (lf 14630821978) (lf 2617548835) (lf 2617548835)) (lf 69823350956087) (lf 122060489179290) (lf 8120901689))) (node (node (node (lf 630801) (lf 3244301) (lf 630801) (lf 630801)) (node (lf 3020251173) (lf 835601) (lf 3020251173) (lf 3020251173)) (lf 47834058006599) (lf 1013431976714698912)) (node (node (lf 30238247673875) (lf 3178813) (lf 30238247673875) (lf 30238247673875)) (node (lf 11363464596172608782372) (lf 117659958689846) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 15906513101) (lf 1117024664621449384)) (node (node (lf 4093878293) (lf 3408249) (lf 4093878293) (lf 4093878293)) (node (lf 136902151184537) (lf 139652339056726) (lf 136902151184537) (lf 136902151184537)) (lf 1777753) (lf 140203907735759)) (node (node (lf 55528894308389) (lf 17046741118) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117047) (lf 139103053766813) (lf 2072701))) (node (node (node (lf 253959) (lf 3211543) (lf 253959) (lf 253959)) (node (lf 15906349229) (lf 105563317338136) (lf 15906349229) (lf 15906349229)) (lf 48933703852101) (lf 13134550210374361710628)) (node (node (lf 118209782210711) (lf 3342663) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437260579666835849238) (lf 125356808634426) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14966972615) (lf 1071986469458493610)) (node (node (lf 4228112411) (lf 3441023) (lf 4228112411) (lf 4228112411)) (node (lf 103366643761306) (lf 15301656676) (lf 103366643761306) (lf 103366643761306)) (lf 136903762043081) (lf 132507192074449)) (node (node (lf 56628540153895) (lf 13422362631) (lf 56628540153895) (lf 56628540153895)) (lf 4362592313) (lf 53332690034767) (lf 140203773386943))))) (node (node (node (node (node (lf 286725) (lf 140203706269886) (lf 286725) (lf 286725)) (node (lf 100616656707747) (lf 14362402902) (lf 100616656707747) (lf 100616656707747)) (lf 106115691389105) (lf 52232909938767)) (node (node (lf 1433745) (lf 3162395) (lf 1433745) (lf 1433745)) (node (lf 4228259887) (lf 123155503644696) (lf 4228259887) (lf 4228259887)) (lf 128106595147973) (lf 15906676901)) (node (node (lf 13745439023113) (lf 3342673) (lf 13745439023113) (lf 13745439023113)) (node (lf 104465954168982) (lf 138550948364346) (lf 104465954168982) (lf 104465954168982)) (lf 53331750412361) (lf 68727060930667)) (node (node (lf 10805829783) (lf 3309953) (lf 10805829783) (lf 10805829783)) (node (lf 33539064504365) (lf 139653278580836) (lf 33539064504365) (lf 33539064504365)) (lf 123709622493337) (lf 132506789224625))) (node (node (node (lf 172037) (lf 8389402689) (lf 172037) (lf 172037)) (node (lf 128105521160357) (lf 16912539772) (lf 128105521160357) (lf 128105521160357)) (lf 5033746499) (lf 140202833862863)) (node (node (lf 1450129) (lf 3195179) (lf 1450129) (lf 1450129)) (node (lf 16040583343) (lf 123156577386536) (lf 16040583343) (lf 16040583343)) (lf 58829979623499) (lf 57731273498697)) (node (node (lf 101715094446217) (lf 3424613) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953542169) (lf 119860189937736) (lf 35737953542169) (lf 35737953542169)) (lf 5839151123) (lf 139104127639725)) (node (node (lf 123705863954585) (lf 12214902838) (lf 123705863954585) (lf 123705863954585)) (lf 106115557138589) (lf 104576584816600607743361050) (lf 2039989))) (node (node (node (lf 1122313) (lf 3449251) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 13422960712) (lf 102815948431523) (lf 102815948431523)) (lf 117111747322053) (lf 123710025212065)) (node (node (lf 29139004497941) (lf 3359031) (lf 29139004497941) (lf 29139004497941)) (node (lf 8855301943827497320592) (lf 125356405981236) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1679437) (lf 136905372803301)) (node (node (lf 102815008792731) (lf 3375473) (lf 102815008792731) (lf 102815008792731)) (node (lf 136902151184567) (lf 16644735096) (lf 136902151184567) (lf 136902151184567)) (lf 12617996333166656897046) (lf 62129856897103)) (node (node (lf 87650737709102135901454371) (lf 835589) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69823216705567) (lf 68725718605901) (lf 136904768684216))) (node (node (node (lf 1679505) (lf 3211535) (lf 1679505) (lf 1679505)) (node (lf 7315234853) (lf 16107315312) (lf 7315234853) (lf 7315234853)) (lf 98530627489893313900199942) (lf 6778806339)) (node (node (lf 47832446984211) (lf 3350935) (lf 47832446984211) (lf 47832446984211)) (node (lf 103915996881045) (lf 128655075131446) (lf 103915996881045) (lf 103915996881045)) (lf 1695823) (lf 58830516477995)) (node (node (lf 14832345243) (lf 3539321) (lf 14832345243) (lf 14832345243)) (node (lf 34638576115755) (lf 131956025983066) (lf 34638576115755) (lf 34638576115755)) (lf 48934106505241) (lf 1144046262788374702)) (node (node (lf 99517145063587) (lf 10201653272) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866551) (lf 139103322218653) (lf 14020088513050138345532)))) (node (node (node (node (lf 1204357) (lf 8523849793) (lf 1204357) (lf 1204357)) (node (lf 819750800968704134) (lf 15033491552) (lf 819750800968704134) (lf 819750800968704134)) (lf 106115557105825) (lf 69825364451359)) (node (node (lf 1695879) (lf 3359011) (lf 1695879) (lf 1695879)) (node (lf 4228243495) (lf 131951596797976) (lf 4228243495) (lf 4228243495)) (lf 128106595147913) (lf 57731273482311)) (node (node (lf 84628054252200188107210760) (lf 3490135) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1515577) (lf 117660629778496) (lf 1515577) (lf 1515577)) (lf 123709085573321) (lf 68726792478797)) (node (node (lf 12819095707) (lf 1089543) (lf 12819095707) (lf 12819095707)) (node (lf 68723839311925) (lf 16912449638) (lf 68723839311925) (lf 68723839311925)) (lf 136904298930329) (lf 1085498367919390896))) (node (node (node (lf 1220741) (lf 7584096321) (lf 1220741) (lf 1220741)) (node (lf 8560081976655523119240) (lf 10201735192) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13624729795) (lf 122610245099679)) (node (node (lf 1812111379) (lf 3178801) (lf 1812111379) (lf 1812111379)) (node (lf 97318524526761) (lf 131952670539816) (lf 97318524526761) (lf 97318524526761)) (lf 120410416455883) (lf 62129454243881)) (node (node (lf 7969822190145161576596) (lf 3359079) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524279119897) (lf 128656283091016) (lf 66524279119897) (lf 66524279119897)) (lf 14564368581) (lf 139104396091597)) (node (node (lf 123708011454621) (lf 12885991488) (lf 123708011454621) (lf 123708011454621)) (lf 7084401006900703232156) (lf 121510733373595) (lf 1876181))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129204361715875) (lf 14362484822) (lf 129204361715875) (lf 129204361715875)) (lf 8412634141899923931268) (lf 123709890961617)) (node (node (lf 99516339658901) (lf 3506487) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187619) (lf 136351522422836) (lf 3557187619) (lf 3557187619)) (lf 7315497029) (lf 136904835899561)) (node (node (lf 120407194820755) (lf 3391859) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115288703145) (lf 123159664394326) (lf 106115288703145) (lf 106115288703145)) (lf 122610110881943) (lf 61030076833839)) (node (node (lf 93469629776035) (lf 16107044869) (lf 93469629776035) (lf 93469629776035)) (lf 96114251527134608856825886) (lf 123709890977997) (lf 8389615675))) (node (node (node (lf 1417373) (lf 3391763) (lf 1417373) (lf 1417373)) (node (lf 12684992683) (lf 16912621692) (lf 12684992683) (lf 12684992683)) (lf 118211393151171) (lf 6913024035)) (node (node (lf 84023517546408279781031942) (lf 3457347) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638441930775) (lf 139650191573046) (lf 34638441930775) (lf 34638441930775)) (lf 14027448523) (lf 109412288176132714901618730)) (node (node (lf 12684861589) (lf 3391869) (lf 12684861589) (lf 12684861589)) (node (lf 105016045559979) (lf 125359358771296) (lf 105016045559979) (lf 105016045559979)) (lf 66526426767385) (lf 1144045712696787118)) (node (node (lf 8412490009117514285188) (lf 12080701492) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551833759) (lf 8265136760400524181660) (lf 139104060407996)))) (node (node (node (node (lf 1335431) (lf 8523751521) (lf 1335431) (lf 1335431)) (node (lf 89464347826477860678582308) (lf 1106022) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 869299194305118368) (lf 105785658228184424664121374)) (node (node (lf 927837191354318982) (lf 3227941) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879702695) (lf 98967321215016) (lf 11879702695) (lf 11879702695)) (lf 128107668971721) (lf 13208364209916567371846)) (node (node (lf 101715094462613) (lf 3440987) (lf 101715094462613) (lf 101715094462613)) (node (lf 66524279136309) (lf 12885737536) (lf 66524279136309) (lf 66524279136309)) (lf 132505178579145) (lf 68726792429613)) (node (node (lf 14966841503) (lf 1089553) (lf 14966841503) (lf 14966841503)) (node (lf 106115557187765) (lf 138554169589866) (lf 106115557187765) (lf 106115557187765)) (lf 51133398278219) (lf 1007667))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (node (lf 1400875) (lf 12080783412) (lf 1400875) (lf 1400875)) (lf 55530505183301) (lf 140202699579551)) (node (node (lf 82814444134824463330082835) (lf 3309873) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 132503030849705) (lf 100067638165556) (lf 132503030849705) (lf 132503030849705)) (lf 129207314784459) (lf 66528037642341)) (node (node (lf 1269787) (lf 3506535) (lf 1269787) (lf 1269787)) (node (lf 66524279021593) (lf 139651399532616) (lf 66524279021593) (lf 66524279021593)) (lf 990910679573102740) (lf 9298240007368016167116)) (node (node (lf 8265006124671624773776) (lf 1736837) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356244535) (lf 122060556427418) (lf 2039929))) (node (node (node (lf 7379454313395251101828) (lf 3293449) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1053937981860438178) (lf 15033573472) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1630279) (lf 1013431976714764496)) (node (node (lf 7822122132367603810436) (lf 3391803) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3691405331) (lf 105565330604086) (lf 3691405331) (lf 3691405331)) (lf 15906480331) (lf 132506789159081)) (node (node (lf 981871590655615122) (lf 3539315) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 136901614280857) (lf 131955757547606) (lf 136901614280857) (lf 136901614280857)) (lf 118761685827734) (lf 140203907735787)) (node (node (lf 55528894275619) (lf 16912449541) (lf 55528894275619) (lf 55528894275619)) (lf 140200686117051) (lf 139103053766869) (lf 8255266907))) (node (node (node (lf 253969) (lf 3227925) (lf 253969) (lf 253969)) (node (lf 15906250925) (lf 98966247473176) (lf 15906250925) (lf 15906250925)) (lf 44535120453701) (lf 59930162274341)) (node (node (lf 118208171548823) (lf 3342661) (lf 118208171548823) (lf 118208171548823)) (node (lf 11437260579666835947558) (lf 117660227125306) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 13893198023) (lf 131407411765419)) (node (node (lf 2214846487) (lf 3359103) (lf 2214846487) (lf 2214846487)) (node (lf 104466222637226) (lf 136354475212896) (lf 104466222637226) (lf 104466222637226)) (lf 123709622509769) (lf 132507192107241)) (node (node (lf 1368103) (lf 12483354682) (lf 1368103) (lf 1368103)) (lf 9371806279240076607646) (lf 9298167940976408625308) (lf 8523604031)))) (node (node (node (node (lf 1597603) (lf 8389599329) (lf 1597603) (lf 1597603)) (node (lf 128104447402149) (lf 16107233392) (lf 128104447402149) (lf 128104447402149)) (lf 1597507) (lf 123710025195679)) (node (node (lf 401425) (lf 3408169) (lf 401425) (lf 401425)) (node (lf 12819226795) (lf 109962437656616) (lf 12819226795) (lf 12819226795)) (lf 8560262138234951729288) (lf 13208364209366475784230)) (node (node (lf 101715094462601) (lf 3342687) (lf 101715094462601) (lf 101715094462601)) (node (lf 31339772715033) (lf 138551351017536) (lf 31339772715033) (lf 31339772715033)) (lf 8855378520966094717072) (lf 139104396091627)) (node (node (lf 87046200935750735069642768) (lf 11275378728) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 139100906021045) (lf 139654083887216) (lf 139100906021045) (lf 139100906021045)) (lf 52232909905947) (lf 1666398938913718322))) (node (node (node (lf 1122439) (lf 3293443) (lf 1122439) (lf 1122439)) (node (lf 10994520702001000833058) (lf 12483436602) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125907571876035) (lf 9371950412022486253726)) (node (node (lf 84672462880915) (lf 3424565) (lf 84672462880915) (lf 84672462880915)) (node (lf 132504104607917) (lf 14228553780) (lf 132504104607917) (lf 132504104607917)) (lf 129207314768067) (lf 66527500738601)) (node (node (lf 50031738740763) (lf 3441003) (lf 50031738740763) (lf 50031738740763)) (node (lf 101717107974297) (lf 15302557796) (lf 101717107974297) (lf 101717107974297)) (lf 52232641470487) (lf 9298240007367613317292)) (node (node (lf 2885984291) (lf 15033171973) (lf 2885984291) (lf 2885984291)) (lf 34638576148527) (lf 1810525) (lf 1693419987324829752))) (node (node (node (lf 237573) (lf 3260685) (lf 237573) (lf 237573)) (node (lf 3288703013) (lf 1187942) (lf 3288703013) (lf 3288703013)) (lf 56630151028807) (lf 1013431976446263456)) (node (node (lf 47830433718291) (lf 3277117) (lf 47830433718291) (lf 47830433718291)) (node (lf 11363464596172608782356) (lf 119858981978166) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14832738501) (lf 1080992018976014504)) (node (node (lf 6241361941) (lf 3424633) (lf 6241361941) (lf 6241361941)) (node (lf 136901614182553) (lf 123159932829786) (lf 136901614182553) (lf 136901614182553)) (lf 53332287348809) (lf 140203907735727)) (node (node (lf 55528894341157) (lf 139271) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117039) (lf 123709890928845) (lf 8389615725))) (node (node (node (lf 385031) (lf 3227927) (lf 385031) (lf 385031)) (node (lf 8707709976289488486564) (lf 109961363914776) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 99135754527527676485877828) (lf 13134568224772871192612)) (node (node (lf 6715326495144419672198) (lf 3375433) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437260579116744491030) (lf 12483084346) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 16040714439) (lf 129758144315562)) (node (node (lf 6375596059) (lf 3473791) (lf 6375596059) (lf 6375596059)) (node (lf 104466155389082) (lf 128658162139236) (lf 104466155389082) (lf 104466155389082)) (lf 119311441666201) (lf 132507192074417)) (node (node (lf 56628540137507) (lf 13422878792) (lf 56628540137507) (lf 56628540137507)) (lf 96716463925156082222497824) (lf 69825498701915) (lf 17114710238))))) (node (node (node (node (node (lf 286739) (lf 8523849849) (lf 286739) (lf 286739)) (node (lf 100617059377319) (lf 14630469639) (lf 100617059377319) (lf 100617059377319)) (lf 106115691389089) (lf 69825364451415)) (node (node (lf 1695889) (lf 3244315) (lf 1695889) (lf 1695889)) (node (lf 7449485359) (lf 125354526933016) (lf 7449485359) (lf 7449485359)) (lf 119311039013063) (lf 130307497435301)) (node (node (lf 48929945329673) (lf 3359063) (lf 48929945329673) (lf 48929945329673)) (node (lf 101167352037526) (lf 139650460008506) (lf 101167352037526) (lf 101167352037526)) (lf 62128917192777) (lf 68726792478821)) (node (node (lf 12819112095) (lf 3342721) (lf 12819112095) (lf 12819112095)) (node (lf 33539064504349) (lf 15704342630) (lf 33539064504349) (lf 33539064504349)) (lf 119311307448473) (lf 1085498367919587536))) (node (node (node (lf 303109) (lf 8121098337) (lf 303109) (lf 303109)) (node (lf 128104984289417) (lf 17046683655) (lf 128104984289417) (lf 128104984289417)) (lf 97322144410151951708749891) (lf 140202833862815)) (node (node (lf 1712273) (lf 3244331) (lf 1712273) (lf 1712273)) (node (lf 8781505959783715651750) (lf 125355600674856) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 50033081278531) (lf 57731273498665)) (node (node (lf 101715631349897) (lf 3457381) (lf 101715631349897) (lf 101715631349897)) (node (lf 66524816023605) (lf 123158724870216) (lf 66524816023605) (lf 66524816023605)) (lf 6107586627) (lf 139104396091621)) (node (node (lf 123708011454623) (lf 12482723845) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472885) (lf 104576584825607806998102042) (lf 2072805))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 40134926082057) (lf 40134926082057)) (node (lf 129204227498147) (lf 1736721) (lf 129204227498147) (lf 129204227498147)) (lf 125908377215173) (lf 123710025179345)) (node (node (lf 10182728842672787832836) (lf 3408183) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 8855301943827497287824) (lf 12080431156) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 5167996997) (lf 132506789388489)) (node (node (lf 120407194837147) (lf 3441009) (lf 120407194837147) (lf 120407194837147)) (node (lf 101717107875993) (lf 16913170556) (lf 101717107875993) (lf 101717107875993)) (lf 12617969311018801217558) (lf 62129856897071)) (node (node (lf 11208532131) (lf 1089638) (lf 11208532131) (lf 11208532131)) (lf 69823216672815) (lf 68725718605853) (lf 8523849851))) (node (node (node (lf 1286277) (lf 3244303) (lf 1286277) (lf 1286277)) (node (lf 7315365933) (lf 16643981329) (lf 7315365933) (lf 7315365933)) (lf 113812943986883) (lf 6778806307)) (node (node (lf 47832447049751) (lf 3408193) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058197) (lf 131953610063926) (lf 12685058197) (lf 12685058197)) (lf 6375989323) (lf 109412288176133265261609034)) (node (node (lf 10805813397) (lf 3187075) (lf 10805813397) (lf 10805813397)) (node (lf 94905178124558541550665770) (lf 136354072559706) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 66526426882073) (lf 1080995317913600174)) (node (node (lf 125905424130211) (lf 11274616839) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866543) (lf 139103053717709) (lf 16980484317)))) (node (node (node (node (lf 1335429) (lf 8523817073) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 15301640199) (lf 819750800901554310) (lf 819750800901554310)) (lf 106115288670369) (lf 69825364418639)) (node (node (lf 1433759) (lf 3391779) (lf 1433759) (lf 1433759)) (node (lf 7449468967) (lf 136349643374616) (lf 7449468967) (lf 7449468967)) (lf 128107132035269) (lf 57731273252903)) (node (node (lf 84628054252200188107194376) (lf 3539287) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 35737953558581) (lf 119859653066816) (lf 35737953558581) (lf 35737953558581)) (lf 132505178595529) (lf 68726792478765)) (node (node (lf 14966579355) (lf 1106053) (lf 14966579355) (lf 14966579355)) (node (lf 68723570810925) (lf 17046683750) (lf 68723570810925) (lf 68723570810925)) (lf 136903761928345) (lf 1085498367650955440))) (node (node (node (lf 1351813) (lf 14167666970339222224960) (lf 1351813) (lf 1351813)) (node (lf 8560118005452542083208) (lf 11274616849) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 111063963566275) (lf 140202699612367)) (node (node (lf 3422724115) (lf 3211569) (lf 3422724115) (lf 3422724115)) (node (lf 106114751783085) (lf 136350717116456) (lf 106114751783085) (lf 106114751783085)) (lf 129206509478091) (lf 66527500755017)) (node (node (lf 7969822186296669536392) (lf 3408231) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35737953443865) (lf 131954818023496) (lf 35737953443865) (lf 35737953443865)) (lf 14832804037) (lf 139104396091565)) (node (node (lf 123708011454617) (lf 13422362629) (lf 123708011454617) (lf 123708011454617)) (lf 9298010295745849426076) (lf 122610245001371) (lf 1876149))) (node (node (node (lf 110512261243017) (lf 3178761) (lf 110512261243017) (lf 110512261243017)) (node (lf 129205167055019) (lf 14630469649) (lf 129205167055019) (lf 129205167055019)) (lf 8412670170696942895236) (lf 123709890961569)) (node (node (lf 117108525703317) (lf 3522871) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557187603) (lf 138550545711156) (lf 3557187603) (lf 3557187603)) (lf 14027432139) (lf 128108474212521)) (node (node (lf 120409073901723) (lf 3424627) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115288703129) (lf 125358687682646) (lf 106115288703129) (lf 106115288703129)) (lf 122609976533143) (lf 69826438324303)) (node (node (lf 1351717) (lf 16107217008) (lf 1351717) (lf 1351717)) (lf 106115691405495) (lf 139103322218715) (lf 8523833451))) (node (node (node (lf 1679517) (lf 3490067) (lf 1679517) (lf 1679517)) (node (lf 15906218155) (lf 17046683665) (lf 15906218155) (lf 15906218155)) (lf 927851487757353094) (lf 7181459523)) (node (node (lf 100615582834835) (lf 3178821) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772698647) (lf 105565599039546) (lf 31339772698647) (lf 31339772698647)) (lf 14027448519) (lf 131407546245323)) (node (node (lf 14832345237) (lf 3416479) (lf 14832345237) (lf 14832345237)) (node (lf 105016045559963) (lf 15033221216) (lf 105016045559963) (lf 105016045559963)) (lf 123709622509781) (lf 1974385)) (node (node (lf 8412526037914533249156) (lf 12214255623) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 7084410014100092207262) (lf 9298167940976811344028) (lf 2089087)))) (node (node (node (node (lf 1597575) (lf 8523751489) (lf 1597575) (lf 1597575)) (node (lf 89464347826474012186542088) (lf 15704342535) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 869299194305052832) (lf 123710025195735)) (node (node (lf 1187857) (lf 3309861) (lf 1187857) (lf 1187857)) (node (lf 12819243183) (lf 100066832859176) (lf 12819243183) (lf 12819243183)) (lf 8560262142083443769540) (lf 13208364209916567371814)) (node (node (lf 88520954929289) (lf 3490139) (lf 88520954929289) (lf 88520954929289)) (node (lf 35737953558569) (lf 128655746220096) (lf 35737953558569) (lf 35737953558569)) (lf 132506252353741) (lf 110016382146554406048989228)) (node (node (lf 8191210140627843104918) (lf 1187973) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557187757) (lf 139653681234026) (lf 106115557187757) (lf 106115557187757)) (lf 51133398278171) (lf 811091))) (node (node (node (lf 188423) (lf 3195139) (lf 188423) (lf 188423)) (node (lf 58827831877675) (lf 12214255633) (lf 58827831877675) (lf 58827831877675)) (lf 11953832472922519257092) (lf 8265145767599913156766)) (node (node (lf 10134659219) (lf 3326257) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607919) (lf 102266661453876) (lf 132504104607919) (lf 132504104607919)) (lf 120410416439491) (lf 62129454227529)) (node (node (lf 32437673631771) (lf 3539303) (lf 32437673631771) (lf 32437673631771)) (node (lf 94300641436780481776779288) (lf 14363033686) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 1761367) (lf 9298240007368016167084)) (node (node (lf 8265006124671624741008) (lf 14362001413) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738356244511) (lf 999920078253801626) (lf 8121032793))) (node (node (node (lf 237585) (lf 3178765) (lf 237585) (lf 237585)) (node (lf 1417261) (lf 15301640209) (lf 1417261) (lf 1417261)) (lf 47833655337027) (lf 8302034753247350751392)) (node (node (lf 7822230220957683957892) (lf 3440955) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1482805) (lf 109963377180726) (lf 1482805) (lf 1482805)) (lf 14027432133) (lf 136904835670185)) (node (node (lf 1286173) (lf 3252619) (lf 1286173) (lf 1286173)) (node (lf 106115288604825) (lf 136353804124246) (lf 106115288604825) (lf 106115288604825)) (lf 999917878962077846) (lf 132507192090831)) (node (node (lf 29140078370853) (lf 16912523388) (lf 29140078370853) (lf 29140078370853)) (lf 106115691372719) (lf 121510733455517) (lf 8255266875))) (node (node (node (lf 385041) (lf 3277077) (lf 385041) (lf 385041)) (node (lf 12684992677) (lf 100065759117336) (lf 12684992677) (lf 12684992677)) (lf 48933166964805) (lf 13134568226422340206660)) (node (node (lf 118209782161559) (lf 3211591) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437260579666835947542) (lf 119859250413626) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14966972619) (lf 130857723322570)) (node (node (lf 4228128799) (lf 3383707) (lf 4228128799) (lf 4228128799)) (node (lf 104466222637210) (lf 138553498501216) (lf 104466222637210) (lf 104466222637210)) (lf 136904298930391) (lf 132507192107217)) (node (node (lf 56627600613411) (lf 12885426183) (lf 56627600613411) (lf 56627600613411)) (lf 1581121) (lf 1826911) (lf 69826438225983)))) (node (node (node (node (lf 873787397950718084) (lf 8389599297) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128105521160359) (lf 16643981319) (lf 128105521160359) (lf 128105521160359)) (lf 4765294659) (lf 123710025162959)) (node (node (lf 663569) (lf 3457321) (lf 663569) (lf 663569)) (node (lf 16040452267) (lf 14228455464) (lf 16040452267) (lf 16040452267)) (lf 8560262142083443769480) (lf 1908841)) (node (node (lf 88520954912905) (lf 3514795) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524279136297) (lf 139650862661696) (lf 66524279136297) (lf 66524279136297)) (lf 8855446076609906966672) (lf 132507057873101)) (node (node (lf 87046201075363972919820304) (lf 12080021509) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 139100906021037) (lf 138555109113976) (lf 139100906021037) (lf 139100906021037)) (lf 104576584825608357357961290) (lf 2072825))) (node (node (node (lf 1237127) (lf 3326211) (lf 1237127) (lf 1237127)) (node (lf 10994736874783114616866) (lf 12885426193) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117111747289283) (lf 1843297)) (node (node (lf 1220629) (lf 3473717) (lf 1220629) (lf 1220629)) (node (lf 132504104607913) (lf 117659824472116) (lf 132504104607913) (lf 132504104607913)) (lf 981897982156300482) (lf 57731139051561)) (node (node (lf 50031738707987) (lf 3457387) (lf 50031738707987) (lf 50031738707987)) (node (lf 136901614297269) (lf 1736806) (lf 136901614297269) (lf 136901614297269)) (lf 47834326425623) (lf 1957999)) (node (node (lf 6644080675) (lf 15033475168) (lf 6644080675) (lf 6644080675)) (lf 34638576148511) (lf 53332555817037) (lf 16712016089))) (node (node (node (lf 9887797121271134814212) (lf 3293453) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 4094042157) (lf 15704342545) (lf 4094042157) (lf 4094042157)) (lf 56630687899719) (lf 1013430876934635680)) (node (node (lf 30238650343447) (lf 3162431) (lf 30238650343447) (lf 30238650343447)) (node (lf 11363446580124630417428) (lf 123157516910646) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15906480325) (lf 1117020815994978472)) (node (node (lf 10805813403) (lf 3449251) (lf 10805813403) (lf 10805813403)) (node (lf 9150418326558640242840) (lf 125358956118106) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 66526963769431) (lf 140203773485263)) (node (node (lf 88253503491431971867082756) (lf 1187847) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200686117023) (lf 139103322218709) (lf 8389501021))) (node (node (node (lf 385055) (lf 3277079) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 14228324376) (lf 1433647) (lf 1433647)) (lf 99135754491495030974873608) (lf 13134568226422339960868)) (node (node (lf 7895918115861830975622) (lf 3408201) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015777091735) (lf 128655343566906) (lf 105015777091735) (lf 105015777091735)) (lf 16040845519) (lf 130857655943338)) (node (node (lf 4228112407) (lf 3178881) (lf 4228112407) (lf 4228112407)) (node (lf 1548349) (lf 131956697071716) (lf 1548349) (lf 1548349)) (lf 136903762043033) (lf 132507191877809)) (node (node (lf 56628540203047) (lf 1736711) (lf 56628540203047) (lf 56628540203047)) (lf 106115691421881) (lf 53332690034719) (lf 17114710206))))) (node (node (node (node (node (lf 548899) (lf 8523849841) (lf 548899) (lf 548899)) (node (lf 100617059360931) (lf 14630838362) (lf 100617059360931) (lf 100617059360931)) (lf 106115691323553) (lf 52232909938719)) (node (node (lf 1302663) (lf 3277083) (lf 1302663) (lf 1302663)) (node (lf 3154468903) (lf 10201382936) (lf 3154468903) (lf 3154468903)) (lf 128107132035271) (lf 15369543845)) (node (node (lf 84628054252200188107210772) (lf 3408215) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 855785096552431766) (lf 109964048269376) (lf 855785096552431766) (lf 855785096552431766)) (lf 101553901350691461298487312) (lf 59930565189709)) (node (node (lf 14966595743) (lf 57349) (lf 14966595743) (lf 14966595743)) (node (lf 68723570860085) (lf 16107044966) (lf 68723570860085) (lf 68723570860085)) (lf 136904298930377) (lf 1085498367919587504))) (node (node (node (lf 565253) (lf 8121098305) (lf 565253) (lf 565253)) (node (lf 6789194545579406164104) (lf 17046757502) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277955) (lf 122610245099727)) (node (node (lf 1204243) (lf 3309867) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 11275124776) (lf 1450033) (lf 1450033)) (lf 58829979639883) (lf 66528037642343)) (node (node (lf 6789122479188201341064) (lf 3506533) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 31339638497305) (lf 125357748158536) (lf 31339638497305) (lf 31339638497305)) (lf 6107586579) (lf 132507057823949)) (node (node (lf 106113677893785) (lf 12483338298) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472877) (lf 122610379350219) (lf 2072789))) (node (node (node (lf 79790579942186610048679940) (lf 3514795) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 129205167038635) (lf 1736849) (lf 129205167038635) (lf 129205167038635)) (lf 125908377247941) (lf 123710025179297)) (node (node (lf 99516071190675) (lf 3424567) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691421747) (lf 128654940913716) (lf 3691421747) (lf 3691421747)) (lf 5436448837) (lf 132506789388457)) (node (node (lf 102814874558611) (lf 3482023) (lf 102814874558611) (lf 102814874558611)) (node (lf 136901614297257) (lf 17047388286) (lf 136901614297257) (lf 136901614297257)) (lf 12617996333166656798742) (lf 69826438324327)) (node (node (lf 11476967587) (lf 15704342533) (lf 11476967587) (lf 11476967587)) (lf 69823216672799) (lf 12839366271999406604316) (lf 8389615723))) (node (node (node (lf 1417349) (lf 3260687) (lf 1417349) (lf 1417349)) (node (lf 11879686315) (lf 16644186232) (lf 11879686315) (lf 11879686315)) (lf 118210990497987) (lf 7181492323)) (node (node (lf 84022336846697872777953286) (lf 3547567) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 846777897163456660) (lf 136351656640566) (lf 846777897163456660) (lf 846777897163456660)) (lf 7449731143) (lf 109412288176133265261609002)) (node (node (lf 12684894365) (lf 3219847) (lf 12684894365) (lf 12684894365)) (node (lf 94905178124558541550665754) (lf 138553095848026) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 66526963769417) (lf 9372026984762365821102)) (node (node (lf 99517413531813) (lf 11275395112) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866527) (lf 139103053717661) (lf 16980484285)))) (node (node (node (node (lf 1597573) (lf 8523817057) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 15301927012) (lf 1384489) (lf 1384489)) (lf 7121298999747529801888) (lf 69825364418591)) (node (node (lf 1695903) (lf 3522851) (lf 1695903) (lf 1695903)) (node (lf 7449600047) (lf 138548666662936) (lf 7449600047) (lf 7449600047)) (lf 128107668906181) (lf 56631493189671)) (node (node (lf 88520954929301) (lf 3359067) (lf 88520954929301) (lf 88520954929301)) (node (lf 31339772813353) (lf 123158187999296) (lf 31339772813353) (lf 31339772813353)) (lf 132506252353743) (lf 68727060930661)) (node (node (lf 12819095703) (lf 139269) (lf 12819095703) (lf 12819095703)) (node (lf 68723570810909) (lf 131957099724906) (lf 68723570810909) (lf 68723570810909)) (lf 9150562459341049888920) (lf 1085497268139327664))) (node (node (node (lf 1613957) (lf 14167666968140198969408) (lf 1613957) (lf 1613957)) (node (lf 8560118009301034123400) (lf 11275477032) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1613893) (lf 140202699612319)) (node (node (lf 5570207763) (lf 3244337) (lf 5570207763) (lf 5570207763)) (node (lf 132503030849709) (lf 138549740404776) (lf 132503030849709) (lf 132503030849709)) (lf 120410282221763) (lf 66527500754985)) (node (node (lf 7969822190145161576584) (lf 3424615) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 66524816023593) (lf 136352864600136) (lf 66524816023593) (lf 66524816023593)) (lf 121510330671253) (lf 139104127590605)) (node (node (lf 7084274890716363292816) (lf 13422862408) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9298023808193998979228) (lf 122060556427466) (lf 1745077))) (node (node (node (lf 6198790635083801870468) (lf 3211529) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129205167022243) (lf 14630920282) (lf 129205167022243) (lf 129205167022243)) (lf 8412670172895966150788) (lf 123709890896033)) (node (node (lf 117110136316053) (lf 3211577) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959873587) (lf 139650057355316) (lf 3959873587) (lf 3959873587)) (lf 13758980293) (lf 136905372803273)) (node (node (lf 120409073868947) (lf 3473779) (lf 120409073868947) (lf 120409073868947)) (node (lf 136902151184565) (lf 14362132566) (lf 136902151184565) (lf 136902151184565)) (lf 122060287959238) (lf 69826438291535)) (node (node (lf 29139809902627) (lf 16643981317) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405487) (lf 123709890977949) (lf 8523833435))) (node (node (node (lf 1679533) (lf 3178773) (lf 1679533) (lf 1679533)) (node (lf 11879686309) (lf 17046839422) (lf 11879686309) (lf 11879686309)) (lf 963883583311200390) (lf 1876069)) (node (node (lf 118207768879251) (lf 3195205) (lf 118207768879251) (lf 118207768879251)) (node (lf 30239992635415) (lf 109963645616186) (lf 30239992635415) (lf 30239992635415)) (lf 14966989007) (lf 131407546245291)) (node (node (lf 14832607389) (lf 3441021) (lf 14832607389) (lf 14832607389)) (node (lf 103916399583387) (lf 128657893703776) (lf 103916399583387) (lf 103916399583387)) (lf 119311441764553) (lf 7584210993)) (node (node (lf 8412526040113556504708) (lf 12214919222) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9371810785588751483038) (lf 9298167940976811278492) (lf 8523735135)))) (node (node (node (node (lf 1335443) (lf 8523620417) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678582280) (lf 15704580202) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 869299194036617376) (lf 123710025195727)) (node (node (lf 139273) (lf 3227943) (lf 139273) (lf 139273)) (node (lf 16040468655) (lf 102265856147496) (lf 16040468655) (lf 16040468655)) (lf 7969930299079227113608) (lf 13208337187768711561254)) (node (node (lf 101715631349911) (lf 3277149) (lf 101715631349911) (lf 101715631349911)) (node (lf 35737953558553) (lf 131954281152576) (lf 35737953558553) (lf 35737953558553)) (lf 132506252353737) (lf 110016824881924623630434348)) (node (node (lf 1318945) (lf 10201636888) (lf 1318945) (lf 1318945)) (node (lf 106115557187741) (lf 136355548954736) (lf 106115557187741) (lf 106115557187741)) (lf 51133398212635) (lf 811059))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 58827831894059) (lf 12215001142) (lf 58827831894059) (lf 58827831894059)) (lf 112713432342723) (lf 9371954918371161129118)) (node (node (lf 10403094675) (lf 3375413) (lf 10403094675) (lf 10403094675)) (node (lf 106114751766697) (lf 105565196386356) (lf 106114751766697) (lf 106114751766697)) (lf 129206509461699) (lf 62129454227497)) (node (node (lf 32437539397651) (lf 3359083) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115288719541) (lf 14631469146) (lf 106115288719541) (lf 106115288719541)) (lf 52232775721031) (lf 8855504637150434525356)) (node (node (lf 1335331) (lf 14362386518) (lf 1335331) (lf 1335331)) (lf 69823350956091) (lf 120960977551514) (lf 8121032761))) (node (node (node (lf 368657) (lf 3195149) (lf 368657) (lf 368657)) (node (lf 3288703019) (lf 15302008932) (lf 3288703019) (lf 3288703019)) (lf 56629748359235) (lf 1013431976714764448)) (node (node (lf 1237015) (lf 3522875) (lf 1237015) (lf 1237015)) (node (lf 33538661834789) (lf 14228570166) (lf 33538661834789) (lf 33538661834789)) (lf 14832771277) (lf 1117024664621449416)) (node (node (lf 1946378261) (lf 3375481) (lf 1946378261) (lf 1946378261)) (node (lf 136902151184553) (lf 138552827412566) (lf 136902151184553) (lf 136902151184553)) (lf 122060220711062) (lf 132507192090799)) (node (node (lf 55528357437477) (lf 17046683653) (lf 55528357437477) (lf 55528357437477)) (lf 106115691372703) (lf 139103053766861) (lf 8255135803))) (node (node (node (lf 647185) (lf 3162391) (lf 647185) (lf 647185)) (node (lf 15906218149) (lf 102264782405656) (lf 15906218149) (lf 15906218149)) (lf 48933166964745) (lf 13134568226422340206628)) (node (node (lf 118209782145171) (lf 3227975) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437233557518980268054) (lf 123157785346106) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 16040714443) (lf 130857723322538)) (node (node (lf 2080595991) (lf 3408255) (lf 2080595991) (lf 2080595991)) (node (lf 855787295844155546) (lf 139653010145376) (lf 855787295844155546) (lf 855787295844155546)) (lf 123709622509721) (lf 132507192107185)) (node (node (lf 56628003282983) (lf 12886007872) (lf 56628003282983) (lf 56628003282983)) (lf 35738356260913) (lf 53332690034775) (lf 14093884496544365527102)))) (node (node (node (node (lf 1089541) (lf 8389533793) (lf 1089541) (lf 1089541)) (node (lf 128104447402121) (lf 16644104312) (lf 128104447402121) (lf 128104447402121)) (lf 5033730115) (lf 140202833862871)) (node (node (lf 1187977) (lf 3522857) (lf 1187977) (lf 1187977)) (node (lf 12819226791) (lf 117659019165736) (lf 12819226791) (lf 12819226791)) (lf 8560262142083443753096) (lf 62129454243941)) (node (node (lf 101715631349909) (lf 3375461) (lf 101715631349909) (lf 101715631349909)) (node (lf 66524279136281) (lf 14228717640) (lf 66524279136281) (lf 66524279136281)) (lf 6107619411) (lf 132507057873069)) (node (node (lf 123705863954589) (lf 12080685108) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100906021021) (lf 139654620758136) (lf 139100906021021) (lf 139100906021021)) (lf 104576584825608357357961242) (lf 2040037))) (node (node (node (lf 1368199) (lf 3350935) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 12886089792) (lf 102816082665643) (lf 102816082665643)) (lf 125907840311491) (lf 123710025212121)) (node (node (lf 29138736029715) (lf 3506485) (lf 29138736029715) (lf 29138736029715)) (node (lf 7084346957107568115856) (lf 119858847760436) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1053955576194228418) (lf 66528037642281)) (node (node (lf 10404224882845128286226) (lf 3342701) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115288719529) (lf 15705210986) (lf 106115288719529) (lf 106115288719529)) (lf 52232641372183) (lf 62129856929895)) (node (node (lf 2886000675) (lf 15301640197) (lf 2886000675) (lf 2886000675)) (lf 69823216705591) (lf 68725987057755) (lf 16712016057))) (node (node (node (lf 1286289) (lf 3326221) (lf 1286289) (lf 1286289)) (node (lf 7315267629) (lf 15704662122) (lf 7315267629) (lf 7315267629)) (lf 56630687883331) (lf 6913040483)) (node (node (lf 47830836387863) (lf 3244351) (lf 47830836387863) (lf 47830836387863)) (node (lf 11363464594523139899412) (lf 125356540198966) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 15906611405) (lf 1925227)) (node (node (lf 10537361557) (lf 3473785) (lf 10537361557) (lf 10537361557)) (node (lf 9150449853405299277976) (lf 14630568026) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 53332287348761) (lf 140203773485231)) (node (node (lf 88255274378863047984037892) (lf 1105937) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105015911309487) (lf 123709890928797) (lf 8389500989))) (node (node (node (lf 9961593105864873607174) (lf 3408153) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288719403) (lf 117657945423896) (lf 3288719403) (lf 3288719403)) (lf 99135754527523827993837576) (lf 15638241477)) (node (node (lf 7896026205551422750854) (lf 3457353) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642742935) (lf 131953878499386) (lf 105015642742935) (lf 105015642742935)) (lf 8781650092566125297862) (lf 1941613)) (node (node (lf 6375858207) (lf 3211649) (lf 6375858207) (lf 6375858207)) (node (lf 35738222026805) (lf 136354743648356) (lf 35738222026805) (lf 35738222026805)) (lf 123709622493385) (lf 132507057856721)) (node (node (lf 88858040197222780681601030) (lf 1736839) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691421873) (lf 53332690001999) (lf 17114579134))))))
set_option maxRecDepth 524288 in
private def p2439571 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f3c45b4bc787a62f1a62bc8411259315619b830298a715b430f8550989b1abc6264c5187b20c0a627c2bd082d309e6138c4d804a008460ecc1d0429312e15e841883331ab44d686a70332272a624c37f06c9311e25d85b8988b17242d948c190922302621c75b012530fe4cc8c3f13853106392878e987f1a740cb86a70d421ab44e589bf135a06644d482bd187226ec40d87a513a530f61d38070987326444c4801f0ae6145c3c6865b0cba1e3c30e86210e4e1ca40498071054605bc20a4199832e06644dd8573187130ee49288bc9873145c408865b0c3e275a61bc97512e530ce32f8c32986b30244ab4c33804e009433c8bfd0f7530c63148556985f116c3494c2d8cbe19e2615c9cf18531e844d8489792aa225a613c6af1385309642588d09847212c610c9570f75307e164802500460b7260ec89d108a24064af87ba908f211c48044e988c21504274869291ef21944aa88f69837199c3cd4c198a3e180c2308540982f15bc2a94c158ae6187c32d4c138f762fee5fd88b898230e9420c4c0f83f2270a606c2c9070e0b62605c2c7061e07e416e8697116e30264ba892a980f197c33b427f84fe08ea5e1c4fb1785300e12786fc97e3198438286e497db25d449b4bc38546024a375c6610dd5051e0a38b6f0f9a2ddc5e187fb028e2dbc3e68b771416294c3e98b5b17e20f943fe8bc3828e2dbc3e38b750f9a2ddc5e187f91416294c3e98b5b17e20a741b98399161e1d6c5f64bc39786051c5b787cd16ee1f4c5ad8a531416300c5ff8c0589ee16ba601c14716de1f343ff8b7697ff0f9c1f280929787051c5b787c716ea1f4c5ad85d714a626f42ec8071073a282c5ff837306ea08fc0a68bc301252ffe0a38b6f0fa62d6c52987cd16ee282c1e983e707ca2c3c0498bf117fd30063ac87fa97ff1f1c5ba87cd16ee1fec3ac8bec97fb24845fdc96d12b12fe607280e317812fde179869517e723245f2c94712612f6e27b87fa828f051c5f28b7690c70f9c3198802828f2fcc5ba8863028e0934127824714a6282c4de87cf17b62d6c25d84b9096600740498071029e17645fa4be5828e218c379824d14a6282c5f2814710c61bcc3fe4bf390c6051c126824f048e294c50589bd0f8a1f245bb8b5b097612e4259801d012601c45f9814f07ce05bc1ba4be58ff60f9c5f24bf586ea064c2d94bf390c6051c126824f14a6282c4de87c50f922ddc5ad84bb17e200745f4c14f0b652f9627a8092924b21144924be181c20bd25efc1f905e5218e0a3824d048e294c50589bd17be218c5bb87c50f9e2dd45ad814d0292024c39080710dea175c27e85ae90c72f7c0a3824d048e294c50589bd17c22dd43e48b5b029a05245f8886300e216bc26f86f497c3051c5ef83710ffa2f840a38be50dde1faa5f0c14717be0dc45298a0b17d22f844314be994a626f40b187210de92f7e5ef85b916b61f3c5bb87fb1416294c5f28bdf0b722d6c3e78b7710c60f9c1ba4bdf97ca051c126824717be2d6c3e787c916ee2dd45f786f50e362dc45f983d317d22c3a5f9cbe506e92fbe3fc837497bf294c50589bd0b6e2fc45bb87c516ea2f7c2ec807097cb051c1268a5314160dbc5f28b7717de2dd43e48b5b0b722fc6317862d01252fbe5f28b77028e0dac1cc8b0f17d62fb65b88be98f3a2fa25f5c7530ff92fa64138b7297cb051c1b7824714a626f43e287cf16ea2d6c1cf807117bf175c2db44ad8bae01c20a3c14706f2282c52984ad16ee2f7c43186fd0dee051c4de8bdd16ea1f245ad84b901262f8e1f2837a97bf12b45bb814707ce0dea5eec39f0e4112b60a38a53137a1f145ba84ad06f22f6e3e28b75073e2f72256c6fb0e420e7c1bc414794a6282c4de814702c212b40a684b710c62ddc3e28bdd16ea1c8437d44b78dee1bf413c84d300e112b60a3816114a626f45ad84ad0f922f6a0a3ca53137a12dc0a7814716b60dcc3e48bdf16ea1c8437b44b794a6282c4de84b7029a05241b98bdf0dee1bf439084b916ea024c3e28be2896f12dc5b98b5b0f9e1f245bb8b7506e62f7c1e986f7161e1c6c4138b70896f26f45058a5306e6062c5ef86f70dfa134c25b801d17ca052425c8071012609dc5f3c29f03952f965ad87c90f3a2dd225bca53141612ec25b8b5b01261f3c5f1c3e516ed2f7e0c58a53141626f415180930eba13dc5bb86fb0f8a1f3c5ba8b5b02921c82256cb5b0f922dd43e78b770df6294c4de836d02c20e7403884ad17be2f860c687fe97bf2d6c3e78b7714a6282c049875f0ded2f7652989bd0f8a1f3c5ba8b5b073a12cc03848638ebe1d74049485790c620de02e883710ad2f6e3908b7497b31cfc34a4bd7906200225eac4bb0df52f4e4138b0e97a3002402e883112ca21525e7c97511852f36425845d12561a4a390c7230e4201c25e5c4b9179318b42d74bc787260dd25e2c807101a2dd43ce8b7297871f343e98b7716b618b43fd84f70b720dc43ff4bc183f607f45dfc00900fe20d44b38862977b218c03f4bbb908625ba5dcc94912ea255a5dbc4290de92ed61a2812e97670c945694bb195a60cbc54a4baf967a1a9c5a04bad975a2d2c2b38b20975b15742b08b2497572ea4569832515652ea61898319156d2e9e5d38b7f17121a7c5cb4ba7974e2de43538b7c974f1a843598b86974b2d342ae8b6a97472d0c59a855d1671) (ReplayFast.packedGroup 6 0x1e3c3c5869d0ea61eec52f85610e0a290c3628a56945f0c2c1a6834b145628bc2b287bb0d82343452148d1921e25242cf879b02660b1c1678a33178e28ea420c30b014a028c4b5878d10821a7446889051486212c2b08c2092d71d4c52d866714bd210618580a501461e343c5869d0dfe234452185610f7633744ac8a2b10820d344b58c87146523463628a5b0cbe295a371c7c90bea029405180a1082e10641d887f907a60f641be878b147628dc37f82cf0fc625a442588d1121e25241b2859d0f3608cc37184a10dfa297a65bc65f196d344646082d89a1b029404f869d0d76127c2228a569a033404676ca6f1a1a29ac4c88cec9a1f212410c4d0d948e021404085d30bba18da685c0a30142325a684c73f1a0f199c3494d0587621ff266bc45319ad340e07a89ac9a03017c031861f0c5232142f74cff83b2301a67ec1d90cf133ee3b486f499f31bfc33a48f791ee01fa67bc1f90d29315e0fc879b0d2a315c4a54cf592f233ce4ae88c6925f25e44ae892e9883310452b4cf181ea0d040974c11814602841858319182228fa677c0f5025d33b64028a6699d7242c48e88ca99d3241c4b6894a996b32d45214ce78f1e1c9452d86a114ad33964028a6a9947028c050830b063e328a671c1d905c1337e1998cde99c30f244ab4cdf8d821eea66ec0e10a85336e1be82d899b3186432c4cd78e7a1a4a66ac73d0ff5334e02d8a5a99a325643dd4bb98f362ee43dd4ccf897e16e2666c7470d25332e0708cc9859e0bd25ddcbbb1245331e22e8696998b1d1c34a4cc3866e1062654c51f195133062198674997f14844194cbd8e0a1f8a65dc0e119730ecc17a4cb783f21a5a65ac45d14b532ce3ea82cf0f3532c633087010d6619d241ac9671069215e42b807e995f038417b4cad858e0bd2655c0a301420c941898ca3147d329606182da812b0254642c7a7148d30e639e87fc90ab215402e4bd78bea1fda4eec7a117ad025604a8a5314d627743cf8bd79036299a4eec09514a629ac05280a300c6018439c89dd14ce1ef43c7881f14c5277653580951036294a04ac09514ce26463d08a46812b025461c87ab148d248664c8a42812b329405280a10cb217d452f8a6b0f8e15644ee8991012a291c3d5856d0f5e160c2bf8a57149628cc5158a430cc21c1419587bb12ae25644258841120a24844b586750cee321c21881d303b620145378619149e147c642854310aa036c419c83317ad32a652d8ca788ba1502652c529148d328e64b8a3698731a740518a5718721acc5314c998d5a296a64bc3d9082d321e05180a1103a28fc3f1880506fa0e1c537841507a628ea642c5c30b8a017263cc2350472167c2ce8139027a12a42518bd098db10a4267844e98d7197c5c44c698a2a326261ec3a91879319e19f8300989b06ac2f1865698971fec3ff83dd1785310e26f80710bc61ce261fc4db089d30e60308063014a1ce43c746bd985a2ca435e8aa6985b1a8c3528a9a895b17642564c2989ee13ac3c649378fc625a4425893712921b942cc879a984f1d64286878c983f0f643ff4c0f86aa06b409749b58b12196a4d6c5710aa526a630e8652934b06b462549a1819e160c0954999857a10424c3c78f052e1e124b9c201045923fe4a388fe91c3247c3a0887f909625cc3fb48778ea61fea1e4c97512090676604891e81d706744e1400181ae30a44e7800101c2268464380ea833b30b44df419980fe0f240b9c86712822382075c00101c2268461489cf18da035c07589a918f2275c1ec819d060503ae6148c97139d016e22e8692800326d461489cf01ae31a40cc89a118ce26a400089d707b2310a000c0d718da30a44e789b518d206644d08c6713520cac02d898f00460084000898710ee210443f810d02e6203c07548779172307c4d28c8f079a067619f8309133207cc61341999852273c1958c6d004a008c01082c705ba22dc45c884b1082230c43f8959021a1eec6368c29139e06640ce89d718860ec41798c0f187d06764d48197101a203c4e589bb13861a7462686a10d5a26644df89ad057a30e20ccc199138503ae075819d10ee25944444c6981ae30a44e7899d190a275c6358c69136932861a58c4e98d3206c6344c859852273c642899c993f0d2c6254c4d83f23132434c91b107f01fc41f8868993b0e1c1b34c9b8a3e17dc2cf4c8b884e11b2636cc8b18d9227e39380709093212444f4c6d936a035c6364c2d804e00946164c998e4e1e3a63ac72b18e931561ec8c54992f207463bcc77136132565dd88ba9927197c3494c918cbe1a5a647c3cd060532361f18374991715946154c8998f6226a643c32b066226744d48c5507b2275c642c80518d71ea44e94c67902231ac4eb474d853e024a304c6090e9a1fda621cc671322262441289cb0ffe1ff431986311885236646c8390990725b445c4c818d5a1eea63fc6150aa131b66368c29139e31e663c89b098fb145c36982bd0f1931ee4b6892098f3201463bc7a713a531d6396807098e72f3c44c4c7192c231be48e888098db275c4d88c6d0f42273a421c84312b5220e4b2888298db15a46344c6b905231a64dd8c531361319e62e89ba87370e6c1ba4c658eb2318e287878a913b257c5f28694908b211444e4c618f3622dc4ba894898bf0e641ba4c5d8c3e1ffa398c73100e1316e4b6896a98b3)) (q (ReplayFast.packedGroup 6 0x22e4185835716860d5453e834b1576012c5a38a47136605cc5a082bd0da620144078b4516723504440c39918ea06ac20a41758cbe2cea0b9c20f07ea348456b847111720c2c1ab8b4306aa29f41a58abb009620345a34107901e2ce2025c2c706c229144d889fd0fda30e45ff856501c21eec4af895712c2251c4ba891d1262230c482888105ee0bd41458b3d1a9a347c230845f009605d40b9404b8216041c02580bf109e20d641a80089a4b352420a48f192aa23c245ccd250f3e2d0c45c82bd16822064638c7a5168922e66908ad71a4a1eb455d88b914fa0c4469c80e10d9a104420b837d032e3164638879f168531c62b287bb18e23552693c397034e104a45cc9b31a4e2ce40268d2115ae34943d68abb058e1b3469c85350f3e2d0c69883130f7625644b688b91a660af44128b409a770df405e82da9a67104469e823091df259c4774d27809a349c6994d31809a26cc5d18d271a61349669282bd05622d0469d8b4313fe291c6b1889f168e1ff43ff86251a8934ee15e8b410daa1f0c3ce8587168a207c59c4d259a422b5c69c8d2514fa0384208841706fa0e4c0cb8abb058e0c446958b430aca1eec4ac895712c225b44ba891d1172230c44082d905ee35540e68d3a9a57348456b8a7d08220e4c55d8311058e105c0cb839506fa038452389b30daa34ac3e18c590b0e010c69a810b06f622046ae891d0452232c6a74d259a860af41588b411ac234946998d63968634de4128b389a4b35845a189ff148e349469b4d278b1206b40988d270825358636a8d518b1a1f0a6a1c9b30822105c1cc81ad168a2ce46a186d51aa1357e05b815f01a935760e381ee9ab701340934d5983920dca62cc2c7046208bc0e681f305b2316417b4d5781c229f26aac043009a29f4070831f0215354e026849e9a4f02d46934d51809a08c411787a31aa134ae4d98d2b0f4629f40268231045e35460e281ef04ea09a41b94d4f83e60bda6a6c1fb0cd61a526a5c7430e8a05ce03f81730795352669a83749a8f093c1b94d4589fa024a6a1c81b168534f61be81cd05b134e669c8b431a7a34da6a0c5170f1d34fe0e281ee9a7b34e45a18bff966a27fc52387fd0ffe187c3188b3917fe20943ad8b409a7707cc1134d399a5a2cd269bc89f168d34d60c0815d036134ce02681ad0b1204ba698cb43166a15645d1856514fa01346074d1f9a3e1a4a690cd33067e323c6908b43148e27fc1808203136634c43cf8d3516821b4415e87c3082204643d18167072a06c40f7858700a208c269ac33f191e0c046908b43148e27fc1028d25168e1e746974d33867e323c0c18d31867e323c52389ff060208146928b47082e104c15e8b41073234be4038b449a5b1b542bc87c29a5715642b18b1f1a531b543e14d2787260e5c06a4d21867e0c041028c8f13fe291c6908b471a4b1ff43ff84fd0322024a691c51f166d348619f889e9a3f1e542a24d1d8a2e1e3244fc80d100a2d045a282bd0732104225bc37b06e6058425b453f8a7e0bda39ac729113d1cce399806f0e69346e52389b3101e1fac6898b389a330b3c1df83669a2f03842b185449a2b0a741294bfb97f60b622f2c5e70bca01c2689c5e10bc601c21d5c06d00de0eaa686c3d701e20c0a04ac7530eb602540494315862a0b3c1d982f29a17252c3cd4bf78cce2fda3a6c03f0e9934063ad83e50ff933b61598ce98eb61e32673c2c9058e2b425ffc09317fe339631987fe99a707646438cfe9997287c0494cb5831e155a659c65f0cc22e12655ccb319d23372430c96510c1321e61d82d8988310a425f487d8d26067433a48678f3633a42a040e780fe039c433894110f9308e16482d898430f8c1844a5b92de1f8a491c95d12452336333874719ed1b8e47388cc8a53035c2ab405f80be1724523406386aa103a02fc061014a028402f80630a52296c3714c1188ba298e2a0869314bf2f944844a5b8f4e14a403080a50142017c031865b0bdd1b8e32d85ea8a5314a43718a4b0ada291a52bc70114751b8e294806300be1b8c53385810f3a17c2371c6e3148d28ee330867685e30bc434c496b85ea2fe4179486590ca01fa371ca4f0dc6181453785290ab201842bf85830bba290c5158a6b1846206440e8a63147e32643dd895f12ae251c4ba8931118628ec400873d12d6334a51dc3b107b20f4c51b8ccb1475248622e85448dc71b8c537852914be3392371c52900be018c52d8c210dc617c42bf89208dc7295c3718a6294b7293c28f85290ab201841858cab1466308c6088a371a161fec51f8331104e28ac531858914b6290a611c52900be018c53585f1103a160c51f8ca3145530862948a4f0a3e156402f80630f76255c4ba89050a82297c2f8857f1969297e2ee8a468a53017c03185290bd5296e39e80a5014625ac52d845d0a8224244a389310d261a743518c4094af0294051869d19cd28be61188c2932310e436b484b81ae151a420c51f19b91b8e3538a5a8c7f0f8c3fe4061990a29ac6768d011496291c2fa85bb01460284030805f1322299c40e881b103228fc5298a630b9218fc527851f0f921b8c517884b120a243c2cf8133108228dc1a083d9145610542b2854301ae295c19b83ac94af020c03087fd06f61d4c18488d18392094a420c7c90a3e21044684a2f86160294051895712d228bc5198c870dfe) (q (ReplayFast.packedGroup 6 0x250445848519282214241cc9551071224e4aa889290f7255443d487392aa21ca451c967114521c64b3887091bb259446e48a192ca2282447c95d111d24464b68d0a838725b40e140b392da02ca487c96d1221234e4b688d2911b25d4446486d92ea21b242fc97510bd239e4ba890e90d7239c43548d791ce235a42dc91d10b5242e48e891491d724744854425928e10923cdc9530f3523a64a8879a911f25343cd488d92921e6a445c94f0f351096475842490db23a421241c3911a070a435c88f0385217e44581c2816721ac059485b90da02ca02ec85f00b9216642c805c907b216c02e4009907a002241dc83b001120e641c8008926f1f1c49b4c798faa31e23a0c7411a9521f632f887c97f300d45fc4bc1806e2f02625c041189520c6012883099170d6c6b0450786823432231c6a519fd03a601a80e88553026c154419b8132066a062c0230189077601281dc83bf00940ef41ff806e07fa21ac03908c5012601384348043008402440478042011a04ec09d0a0d2fc63e38bf0987f09a46ae451d8082322a017c02f187d11be020846e88db0104236444d805e1132029c03b00a5146605285188a37029428e42c1814a146a068c02b01a1034e01580d281ab00ac06a40a381460b0215fc0a3057d0b1605182c4978b204c5e241af814206ba0dac0a10369013e01d804e80a300ec028427f84ae09fa0d8c0a103612f0e0208bc281f700f407d40fd807a03f2105c03f041503fe01e80fe889300bc22442c381460b0a0f8c02d03e106ce05081b2841b00fc1064209807e0822227c02f089d112e017844a88a300bc22841ef805a07ba0f5c02d03d507b601681ec9a6b028469a4d258056357a620c4cf188131b60178c6c9063197c334866b0012077c41889651121346e2b28cdc875f05bc2f9806f075d341e026812e98e312e42d74c1b89721bea4adc509092d231e0d6865c8b33196432981ad0b1d012e02583cd15ae0f4c5a389ff148e0f3c1e8809307622cf468382bd18e20c2c1ab8355080a0d2c1fe8b4314fa2aec402880f058e2d1459c850f0b322574463895b05ea038459a861d0cb2196c2f185591a861eea2ccc805168a34f44078b39148e26cc4bc859918ea1c6c2f18b3f0cb21f345eb459992f224ec4028b451a7a203c59c82c7061627fc5238d1b0f1e1e2c3f5869d0da61b1c1118d250b9a2c7c59d827b167e2cdc2b582330f9a1eec37587f712b216644a5c96d1296306a69ec73d0e8e1e2c38d8b3e98e3341c15e8b3d00960f4c5a389ff148e0f3c1e88093136631c459c850f1a7a34fc5a18d411a8620145a2839918ea10643c7878b0fd606b436986c7178613f42e6864d14fa2c7c59d8b370a9e15ac32f8b3508ba181428f8a6298e3203c4048c709a87291c4d9869d0d4234ac39a8b3a9a83291c4d9873d0e8e1e2c61c8b3e9a7f0e5c0d584189a7b0af41ab879f0da21f0c69587a30b16161c0288231045e09dc69f4d39834e1062696c4fd09de1e32695c78709e21e3a683c04b07a62d1c5a0880d100e31c65a18baf8f3a2d12498c31117c1012e49882bd1682012c59e8baf0d3e34aa498cb3d009624c43cf8b43175e341c5a3880518e1341e3cf8b4313fe291c3fe875b0eb21ffc04986251672341c40d8399168924c669c8b1f00962cec3508b4306ae34b44984d3980961ab43518d2b968634863cf8b3a927b251c49e4939809a04c2498cd611a562cd2482c6f10b6d22ee4ae88ba913f25b449c488182ba104a04ac18d06e9012e6908ad7148e26cc0258b1f012a2d0c482889f101a2014407830b06aa0d2c5a08b45167229f455d82bd073222042b582c7082a1fac3dd81ab034a1e942e686430c9a2564498837516762cdc0a9896d167e1f3c05c894b0cc215443cd8d338a3e2cd2698c5150cb134963ab8755012530e638e871f00e124c639087eb1a262186123837280ff218403f49059a422b5c04a8b4300962c7c5a38d251672317459a856112620c2c1aa890514f924c604a8b4300962c7c5a38d251672317459a85611a422b5c4ff8a471a622d1440c8b41057a104420b8393035a2aec53e8313120b1eec0708c3912be255c4a38975167a24c44828bfe9a630e6420884130562069404986230ffd349604a8b43148e18f4412881b16822d1415e83991a0f10441aa8d2498b309b41294bff88ba347a4a1c45d1a0d0a3e147828d05e522e6061838f05b5056e0ad82da90bb017448c885c8a0b181428f854088f316fc59b40958096348456b89ff148e26cc1ab88b9166a1e745a28505012a2d1c23c8b41057a104420b837d07262aec4048b39035a29f402880e106223162328c6510f1d24ae3c384d90f1911e63ce8b451186025628288b9166a0d5c0258b1f1a422b5c4ff87fd0ffe1e7c3e184fd167611e45a082bd012a1b2e0c3841688f311e459e450586ae1e745a28d2115ae22e459a804b163e1b2c3688b3b167a2d04461847988ba197c3ce8b450e1e1ff43ff873d10fa1a4c495893112ea251c4a1890908f21dc440f82a71672105c30c81ad166e29f428f8d1688f317d422e850508f22ce453186191a4522e61ab804b13fe291c4d9879f11722d0436882bd0f86104420b85750afa1e8c1ca8d3500a20dec6ae823091731e745a288b91187201c5a348b98ffe187c59c879d02e7207c5a2404b841e0fd46908ad708e2) (ReplayFast.packedGroup 6 0x391628b865c8bff157c2ff8d689c230dd4135837a8e830b1c34f865f08c6277c0fc891f071630245e7869505ee0bcc0be8740850f0a1c0df823a94af19847088a569c87061c0d74e4187c60dca262c4c50091051e0a387d715ed38fe70886749c7b1f2c0a38af69c77294c009801112c938e62d985b902de13440384e378cca0b2c4884e359896153a719c18901f50a2e17a828b05ed38c605f82cd05b538be026849a97b3199c5ec4e2d8026005401e4e2b835a04c24d4c50f135138a62b5856316a9271632f89c49c4f0b7461d89169c4b145432e4e23835a0d040984e2185761e2a70fc1ad082538760dd825904791ace3598aa4837b06f40ef4e1b8f42348270cc1bf042536de0d683411b6d385e0d686569c2b120c213844a90d31adc52b461190d21842709c6570cba13bc1604a5783b2295a708c9251115383e0ec82148e631cbc3984e0d835a0d042094e0b835a160c2ee865680c3382c05080a500c21972678c1ad0aee33c2705c0a1014a196a704c039006a1512703c84d0041381610c821505020aa2701c7010ce938061948321163137fe34987950a8137f633581f50d2937ee21484cf089536be22e847a88ab11546d742838506085a478c8f1009136be29085409387270c6d74df9825a04bc0b281b29bef13cc25f4def9bde16ba6f8c5c11be137d65c8866116fd37ce0fc8b6c9be304e42cf4def831a16da6f6c207060137ae0af80b701a1056e164838502b537a621584f308d9329616483851949140e1e183c11779116628184590901379e0c386389bcb1c4c4f34d99859e36626f1c4cd0a3128ce5198011002a004c4a74de18aba2d6248bc65f0d4a19e22e3c5c7107a245a6efc01312813776009895c9b17362c0624cb78dbe32da6edc0a90a46150a6ecc7131a4136466c88b909baf1e844fe48bf8f562dfa084c8bf18de04226eac1cf17a1374e5f2888a9ba307241284dcf804208526e6cb1d07662baa6e5c88d123e19da6e4c9250ced371e6358910850b0a1414682129b8b15e424f4dc3848a1bda6e0c187082936fe00a8011007d36f63a38b8a9b67076432f84630ea236ca33ec1d90cf936ee27a8c409b7319ac5df438386520b241c14db781ea04aa6dac527107136ce33c8bbd099620da6d8c71700ba24fa0e1c239038536be52c8a1110ad36b63578b789b5715c46d4c0f50aa1369e3368da58a4a24426d1c1f703ea2efa6d0c0f506050e0e1c181d505b1367e293852502762efa6cec8d5122631e41b24d9b9672156c58f4d99877e0bd26cbc667171136565bd866716f1364e1e183c110ad36463a38b889b1f197c5c64d8d827a2f426c5c87310b136265b58b4d0bee2d72527ca4f002a004400989189b0f0b244884d858fa21f5c5b44d838cbe2db26c0c65f122135fe59c8b370bee2cd26bec51f0a8535ee6bd832f064a2a4a6bdca9906522ada6bccd79063a0ca45594d7995260c4c54a49ef86fe27ba6bbc7d10f9e2bd26bacd751aee2d6c3028b4a9aef17ec3008b489aeb2ddc5ac85f716d135ce16782f29ae32dcc2df8b649adf18c431980149adb13bc27c849c9ad7093c25b4d6981c2151a6b3cd67152a0ccc53a4d67863e0c745384d6595c61c1456f4d638666011410c4d6197061aec5584d5f830e06c26aec29d0542072a6aac24f18721bda6a7cc390de9352e04884f50dfa27ac1284d498f961f1c57e4d4589f213d42164d43808200f42a94d4189f211ba69fc7c90f8e2d82662c667198934f65b785bf16c10ede1db83bf15a5334e6698d0d972a1c145c14d0b8e7e1b9267fc18d02a1334e5ca8c3f170532de65987050ce9317e4a98947187f198433a4a17942e2e3c3828b7c98672e0c5588b8d196e2baa513c08b010e18e2511c7cb0f8a2c1250fc19101f9286e2218496941710e424b49ff941627fa35fc19101fd027e35b86bf16fd014e04f8052942f1c0c3878b7a9417282c5a585651505284e07b8302941f1f243e58af4941715742b48a7e940f25942ae89b8940724642df896493ff2dcc5aa855f151927ee5608abd0aba2b2a4fbc06d02a114f648886970a7a0bda4f9c1d9181927be164832103b20b624f5c6f504da1bf24f3c1d7180d277e3528cd293ab1a84619401d939a00724dcc9b713bd26264d9898892eb26ac4ba496d934625b24b3c9d512cd25964de896492bb27444ae495593b225524a9c9c912a525464d78950929f267c4a7494d932e25324a4c9c51291251e4e089469283266c4a0491d934e247248cc9b91231278e1e68c5e8127265404949159326245201dc029007500c64c5803091c7007c471498d805a30fa029c02900a5013e014804e80a300a40284021812e0082023c097008d00860198020808f00cc0234093931a024a00ac0150125004e009809280230044049401d943600724efca03003926264ff801c92eb27dc00e496d93de00724b3ca2300392596505801c92bb287c00e4955944e00724a9ca17003925464fd801c929f27ac00e494d93c600724a4ca130039251e507801c9283279c00e491d93e6007248cca07003924564ef801c8113022400e4087810e0072020c041003900fe01f801c807700ec00e403180620072471c9890039022e045801c807b00f400e405d91c60172004c8e3001122d647188b49153238c454483b923220ea429c91910a520f64a0883c9163)))) (q (q (ReplayFast.packedGroup 6 0x350a020c00b0081179600585e48e6b002c39a49bd8016344a25bc00b096d26ae0058c38934f002c62149a3801631d24cdc00b187912b600584ac80e3002c038472180161c824c9c00b17b9246605280a119b11d061878740850b1374225409382c20542033c165082901960fb82850d2900b6005803f007a0b1c164896d18422472014c1d305960b7200fc3d9001f0cfc183400b9d22002a006ce8f0605002e006800b001e259c00f89ab103a246200fc00b001a003c4b38993003e003c006800b005a007474b89d106861e8c014402d805a26f473c801e805300b44de801f07b200a429a806700ca002c1818e2b075a104c706818301f900b600f83d90016003400789671036207c4e889cd0686270474083008053007c007800d001626e401489bd005a273404989671036208c40489d112ea27641a183d914ae39c43fe40938016003c00689b9005226f40498be31355024e005800f001a26e401689cd005226f400f879d12ba203c4ec8c1f0c6639c4734402d805226f400f800f001a002c412882b102627444ba89d90686024a014c01f001e00340058029003a3a5c4e8879d12ce20844038e9e8053007c007800d0016296c4ba89a713360cfc4e0895d00520f644d189d880530034007800b14b625d400f89a713360cfc52b8029005a0af41138205138225747488967100a27647388e6e94af007c1eb80f90605269e007800b001a083c52b895d1d5e269c4ec4eaf801a003c0058a5b12ea007c30f83d91d5e39c44004a5b801e00340058a5b12ce207452b89d09d331b443e14a5b94b6317473d8e989d3f3a7c4ba4eb3831203f2758c7750cb13abe00f800d011a03e473b4ead871e030c1704e819d021ff2049c01f07b2307c04981910605024e00f83d9183e0c043fe82a101253aae21886630cf13a6674c801e9d5321340234e2b803e0f8c3fe83010ffe0a847154ea78eba1fea752c51f0bee150a740c00d1d01024e27e80929d4716bc27e86f49d431d7431688029cf30f6473c4e9f93b23a761ec8c5c9d370d0407a8c8e9d330fa41f580929d2f007c007800d0016209c406882512ea27644de8c1f07b238ac312861f0ffa0a841808309068203f274ac1af0cb53a3e14f82089d030a841044e7784120c2273ac1a50ca939ce1ec87fc838307040dc82d89cdf38ac4004e6d8f8e252a715c6231ced3756126837a97c720a43ce89d094b72764005800f001a1e7473a4a0385460fc24d9c24d17c507560ea8dd4803f26cc007800d0016295c4ae801f13561e9c7404919923227424e4c6cf1cb9271636787c293831b4473949a7801e003400589a3900a268a09fc0ab027d236e1e380dd05e90e461c8883d11b5007e00f89a6936f1e9c4c449a7801e003400589a39d22259a4cfc65f10cd007e00f899393b2003c006800b14ae262e402895c92331e844c4402b8b1638aa00fc9a3001e0034005802b133e3a444b38e6d07620f4c1ed83dd012618c431686231232280c00f494f911e296a00fc9b70a3e002c006800f12ce269c3e582cf0bea264c4c5801f1a9627244e289d10f461e7c4a789c1070e19844478d9c9cdb00ac3fe4ce58dc60bda4e2c00b001a003c737499f80561fea4cbc819003911ce2028656805711cc1ee802b00d2267c007800d0016295c4ae89bd0f52206c4b3402b801e0034005847307ba00ac67289b8928318bc2d745718c5e1ffa015c9a308e615c401540698c4a1ffa015c535001e00340058a5712ba0c4c16383dd00ca00ac01480691d1e265c0d087ff0c4a18bc0c88a07024e0d544a08e6d12ce1e943d389c10bd6271435d81d90f762564749cc7b190619dc16c86ff06fa1faa747c00f001a002c52b895d07ba1ffc2b28313001e003400585f50c4a346c4de88eb12c21eec40d89670f4a252435089c094af1e844d946b78d6e295a2b8c4730ae23a1e1ee87fe8ae3003c006800b0c5e18cc2b846ab8d563a3a3b8c88d12ad11ce239875b001e002c00689890f421e9c4ae800f001a002c743801c88e7024c3ac8473001e00340058771003926be1e9899587320dca3b8c00f001a002c3b889458f4a259a3b8c8190f3e27422b8c9190a3e26da239c0930eba2724006820d001e002c4a48759003a13dc27d84fd0e7a268c03289c1132a274423987ff0ae20f4c0a844738ffe0f4c4d382cf0faa1c0434f8667005200b4747888f122238fc4cd8945125a0d5c349822d0daa089c4d782a708e61dc271ac39306e526560498759001e0034005801d1d223a1a2b8c995001e003400585b91232147c4dc89891c6a155c2b880fa9d231e9c4d94e8f8e7e199c62b4e8d852e028a745c57b0aa13a261aa8d5e9d0f20644b34e858c321ffa741c20507aa0c1a740c81d12cd39fe0d684169ce700a40168e729cfb064c0c683769cf7188c6004e798ffa1ffc3ad87591cef18940494e7590222572739c2bd046139c63ad8759012539be4b38e6d903626f2735c6630cca20ca713c1d91c4d39a63fe86330c620f6c049410982120b72733c45d1a113996098812d030606ca731c71b0de939861e987fe9cbf1a5c06f8da29cbb201c00e4e5b903e007272cc4f50b6d395e23685569477076c51d4e5583f219a417b80e31071394e036806b0e7139462a28a5f0d2d393e367849e9c9b117c2308bbe9c971b8c3cd4e498a2e1272723c42708dd) (ReplayFast.packedGroup 6 0x14602f80509787017c5e1407180be01c2390c05f0e41264e02f89929ecb1a840ed8c0704ca0b627b1c65f0d4219d2677c34519dd3d8602f85d50ba201c2490c561124138e63308e389ebf09d40f74f5d868a36826eec05f002a3772665c05f0c5a18bc6654d6f80be35bc319863100213d6e2fa87fe9adf017c3198631002635bc4ae4f598ffa3abc1844f5798122f3c799879705ed37ce6f98adc9eab195c32d84d705813d4e6848bf305e93d46243865a9e9f153c2ab857b01f516d602f839f073a0db403884ad096616d26efc05f002a377a7a6c4f70b7230c42d78f4b82c63b8246cc8d91032206c5b848d996e6207c5cb43f79032207458b40958326025212ec30f03f21a9432f81d90cf2247c4948c09179e212446080a10d2e0bcc17b806504260b6416e84e702fa09741fb815900fe23627a4c019002e113c03781ee9e8f017c2ed85df00e13d1631686171e872e844098b749e83205458d4f3f8ba216da79ecf3d17421f245b44f3d8f8a1f3c5b34f3b8df61bd414e82509e73017c0098011002a247279bc29b04a130e661c8b9c9e6b2bb44088b009e6707e435886969d330d5c74c4f3188ba158c7338a5f94be151a797c4f3085612f2796c05f096601c42e781450b653b860c48ee09e57064c794c18b0b653c9e0a483789d671b4c7594895863e2aca0eec1dd10762252792c1ad0cb504fe2d1859d02f604fa77bcef315963c745678f17159a207440c881b156e2b245608ef707ba0f6c73d8a329e471b4c3c74f21855e1e2a77bcf1d159e1ffc77b87fc9e3f19845dc4f1d9de62b2c4028f1b9e2e2b3278cc2bb08313c5e3d38aba9e2b064c32c4f1380be1f9471089bc9e23063c05d4de389d6378a787c3bf059e0bea786c19103260c0a785c7bf082d3c2602f8649035626ac3c54f07840a319a782c2330dcd3c0e2ba854e9e0324444bb87f69dff13e43a64efd88ba3bee3a3887c97cf017c25d84b30292053c0388be701113be61a183009def13f4312875b14653bd602f85871016201c55b8ac90d9e271468e835906ae0ad40278d6d14653bce3d187a115753bc602f86cf0a2e161c4e2865306b20d5c0278e4f093a109c0174eef8d9e161c24a4eed956a0b3c5594eeb89a212fa65cc30d19713ba657c81d9152d3b9e2dc85af02c60542772c54f1d6e1542771c06b0be53b8605c81509d6f017c3ff8eb70ff53b7e351869f16593b7602f801114b53b6e5b68823162511e623c8b389db303bc06a81309daf31b42dc85af02c6136c2f94ed58fa63b4e6e98d08836b08141804165836606d40b2804d02593b4602f824d096d3b3e1f48eca9d9b18c47534ecb8ebe1ff2764c2a30ec93b1e3188ec588d2153a761c79d1d831e845a24ebf80be004c00a801112cd3af62378ebb8936127426a844e9d73317402f85750c3e15443fd854f1d6f063c5e14eb5809a08c2759c04d045d3abe1508a569d3f03e42a84a5780be295a51dc05f0c6635bc0098011146e00fc01e83088ec71c2451d476180be057c03845ed8ec202443b145e98bd201b42f64e4d807239326d1c0371b4530463568c109be31f5c6f844598ab611624f3c6a513cd369e3e98da69a9713f46a54d638d82358a666c667199937963528de49ccf1aa47334d198fa23462741c33f1d05131620f84c49ba30a646e84e33817238ca74bc49b09da127a748c05f0026004400a89489d1f20845a04e8180be004c008801512e939e605c8eb28e9b017c3a64a578026295a738ca7d0f4e2a3a737c33707b20c02664c3bf1ae532a605f82dc99470f8c1804c9980320542130c26104ba084a642cce5126919f618781d90cfa30ec6114c73838e07aa537c0f518a929ae12786f694cf080c1804a53802e0352523c3b3199127761a88585019e24e23a0c70f0e81017e6428a6b148e017c4ee8a5294971d4c521c3d30ff9199616382f6837319940dc8676947f0f646334a2b885e127a498c2f718e6085248cc2c71261034600c80d0814b03f400640a18cbe1a52042c1f10395020e118822f038a07ba040cceb1ad1018628f8605194d017e02f8a47190a29ac05280a10106020404280610ab216042c1856d0afe299c5158a4b1486201440e8a6f147e328c64c87bb12ae0f2448c8659149e17d46544e6982fa150a48dc31905f1184e41f891b0c25397e25d85ae9cb30c2410e83029c8f053c1bc4e398e0a19da608c561182138b60a785b69c570c3c4ef4e0d85920c9c4ef4dff922223145f04dcf826204bc05a80fe9b7f19e43cb82dc9b6b1274723849e9ad70af43c3479187521c820e8c957179e1e4c17b80e301c20bcc0be879112be2f94422869508ba0a3c726807f03a221346e74d5595a22c144668afc801b00341824d4f849e1bea5f3c6ed04ee2f9c25b479598120f246a185410a8e1d3c3ca85210a46397a6a1cc09079237fa689c5631821336626f816f00e133062928db498eb145c2bf865298871c446604a37946e004c008801512d930f615e878e9873308458d881117413086402881d16391c5602e893f0e292f8e72c85b2929b28ac0098015002225324cfc2c7133d2f763eb89108017002c71c4a5b801638b2398c00b0e61295e0058dbe944f002c6aa49d9801635aa044c00b011127460058a26939b002c6a740878016021a01ec00b0079022e005808a807f002c01f49c18016)) (q (ReplayFast.packedGroup 6 0x2cc45c98b8b16ae2e645478f3115d141068208fa3900a3e8a798c0e11e6141065d0880d173140f68138fe30f4240f2810d02107aa40aa81ecfe3011a0a7c14d81cb002e40f414a8fc302a205840ae806b0f4e1ebc0f88223083230e281fc1ab00e11c0650b8701170140f681384ab052a0a8c0468fe30036005c6208fc30b5e054430c806d0f4e112c24690318f161e847ec4fe38956006c7f190310d0240dc81d8013029a064c2d88c410966093c22486f70d8a1da281dc29f207309240e5503787ca0f9c00950319fc612ac00d842f0d3a113c636844d00de353c2d7819300261d3412483cf07ca0f7c81886d50d9e40d43d48084a06b40ac819cff51e833d045cc4ff5900e3fd2380cb930e022e62818c19300260f941e78c39205f16dc816c36d0fd540ae5588ba1171a2e545cd8aeb19a607e448f8c0917b140267f990089fc719fc7f1502994461f4458150278546409614d86f6a04718647ec4fe38036113c636806d1fc540865d0901b963a20845cd5009a0122e82807c78b0db13f8e7f1900d8326062c2d84fe3802e40325f1c3eb07d2004a255c4ab201e3f8c80d848f091a023c00b8be302a205743d387a120161954800501f960a201c57f501d82be054280dc67f2035156e5d68b2f16aa156c5b9501b811e12ac00d8017089601b40a88be2a0332d645c68cc7166536566698d9510122daa80bc2c9193919f65c78aff16fa2e645558ae50e0a0e1c33e500f8cfe403a80ac6670d29404e59f8667167937ce6f98aa29e873fec7a15011891e120c2a7500f8956023c63680170036113c036900d82a216da7ffcc6d0b6d12ae7ff87a109553d5e5998ab1172a2e845c18b59171a2bac548845d196e07e4070831b1eae247a6caccb30cf232dc56381d9155112ae7ff87a71b2a401c255900b8c2e4002804c7c50f9a2e4a201c4030f1512ae6ca8fff17c6401c0a485af095613dc27580710f4e388461c50078c5a30027ffcd9500363ffc36786c308993ffe33f8ffe9873308461c4fff9b2a006c2278c6d089a01bc26a86d31ffd40165ce8b7510522c6a7ffc0910b6e16bc1b886170c5a13f47ff81cb03e2400e3d49001a0023ff67fe8b9d101e2dd2800cb77173e206c5d04fff84160f347fb4feb9fd63ff6402880916e53fe65c88cb716fd3fde15f878a9fd72ddc40d8b9e9b2b3fac3d08d949df73d0c7fb8a1717362e1c5c78b7d16a63d1477d4fed970228845348b8b155e2ba4566825d858e09726cacfeb0f3e36527a2cb8708ba2cb26cacfeb1fc6006c2278c6d089a01bc26a84830daa3d147f64cb3996636527a2c6170b6e0dc47fc81f10f523fec7a28b989ff302447fc4ffb9fee2e6c4048b709ff3072c10583cd0f3a3fe47a1cf4317313fe67fa8ff7978a207c5bb4ff59736202c58b4ff38f8a1f1c5ca4feb8cfe3faa7f6cd4f0bda13fa7f5c01b17c63fb425585ad09d6112c24786531fd63fc63d38fd89fdf2d543008b729fdb3fac3d385af0c2e3f626f0cb771bc22e7a7f5cc6d0b5e16dc30b836d0fd63f627f4cb99174220345ce4fe7968e2d044068b429fcb21a454e4fe38c5a2f6c2d74fe198da16ba7efcb99163620ac5ba4fdd9042207c587455f966a29f42af8b389fb70b1c1794fd991b22e645ce882516e93f5e3d3867f089d3f561858313060a28da7e9cbc105e5273603884b313993f460c7818906f53f3e0c480b901fd3f36036806f07593f2e1dd83bd17793f2644f892c99030cac6404fc783ee1d2c34a4f9f80263e7a7e2c4d509b61972769c6671da523de15884e787aa105a147c4ad074e17642e689e3079a05342088415068206c20e8c1f912be2f9405084e712ae2f3c3c981d105ee0bcc147843502fa23da7e1cbe3188216da7e0c78b0f0a0a4413386c7057d30866108b1910162e7a7dfc08d011e1d927decc350f7526d628b89b49f77079c1734d8d827236327dcc6330c62295a7dbc0f50aee155462e87fb07d62f0a7dac0f506820c1a7d9c75b0ff93ec62b78ec49f5f01441134fad87d20fac00a4fab8c461fea7d4c2b1044d3e9e1e683749f4b266c3f54fa390322e6a7d0c2950f153e7e008801512a93e7627e81930546004a7cdc42f19613e6658e882717353e5e3c6878504e60afa7cac89310b13e4e00a8011002626e27c8c8291d013e3e71d801100263e36412801c9f172c2c4148b4a874720745c54339874606c2161c22f045a09bc16141b5867206d27c4c26f01453e1e1f188029e5b186c7964f8586aa06b40954f838d420c4c3dd4f818526028a7bfc3dd0ff930463a3866718213df61d183a100e13dee2d985af029212cc0384861873a21827bccf7914f20c6453a4f7986620c7c5694e438cba390c3294f778faa1f4c57a419583460fac07881949eeb177c4d54c6193de197c630406987ba01a27b9cb571ee320745854f6f809e125a125c24b00253db620087f90cb13dae1cb839500e13da625188569ecf0f341804dad8eaa1d5c00847918f2236b455247918d421aec553405f80be1e4266cc05f19b1002e02f800a94b7017c52d473180be1cc2513c05f144d276602f89d8939b017c4e6401380be004a008c05f0021005602f80148bcb017c2f2473580be1cd24dec05f137912de02f84b69357017c4d549a780be269a4d1c05f1345312e02f8c4a9337017c4cd44ad80be12b2027c05f009d) (q (ReplayFast.packedGroup 6 0x1e947ff4c7198e200427ffc967132e25727e1cfc320ca1122798c3fd095640343d3906909560ff48068f2b1e621e8483685af09723ffa836d06909560ff48068f2b1e6241ae3d090489e6341a425583fd201a3cac1d88bcb0e9a3ce400a80111dba3afc3e5804118621ebc3d0852b1dee37740168fd5070e3cc434e8ee70b6637ec0998151091a0d9c0ae88d50caa210c50387ba9df7005477d5069a04e0ff2833c29505461e2c7f45047973e411c5ce500d98da403482c90671a9616ba833cc6d20a941960378f3aa0b30a8c37a46bf97d21afc2d75057802213d4716502f903a3afa807ce2100e13fe65c98ae917162334557457d8aae153c2be8e329feb20145a24d5595f6355454b4fdd8ac22c7a7e1c4cf08521122798c6191df7206c71d4ee996022b2c164836687fb19fc1fe4cb7967e2cd456b8b1f167a29f47988b4093a32c2c5838b131cce2c5a43fc2c906fe0d9a201c2c10cb10bf609482fd02610ff625583b1085e1a741fe8f2b08063f0c0a781490f4e1afc2d785f51dd20f3c1e990091fba274430b8f9f002a3afc4a98947196e3a4448f874710fd2746217869d0c72274427e84ef087210f40388e211df53f7630a86271f3e005475f880912c93ba61fe840309563f0c0a786bf06da1e9c0a483711e563ba47ee83f1052a022421e807104f630e47a086d10f5e07b27f0c7470fed3f762d783e51792186400a8ebf1d02208c4b24ee987c61e8461c46bf988210a4045440387fa1e9c1fe84030d7e1e847f44c9d9dd22ad2493c56d201d1afe1fe87a107fa3cac201905707e60a8c7ee902f052a191430a8fe10f16123426a844b00321afc32485010bea35241d8842f0d3a1b7464e80bd124e10641be8ff520b23fe4831cb7f17222e745978b5517123bf63828efc9ff320145818b9315d22b345ab8b8b16620b3c18987470ac211747fc82daa0b32e7c82e9058924f0c2c1a5835520b233d44028daf165e2a34714892699eb2e4c5748acd16ae2e2c5478747123233d43fb505d95d60c4c5674c9d9e560fcc14a8d49076210bc7c287af1dee3f0c673813302a2058420c830b20b232745748e7116ae2e745988be10ac628ba82ccb5916662e7c81e8561124d415e8178fe108060ff479583d50f42415c30b8ffea0af0ff48178c751bf616ba64ec8051b5e2c04565891f0592309464e505397062e845ac8b331a1a2e3481dc45d10f940be201902f07f940d63138015206300444e0502f8f424002807c5510a9e3b7407b846b00813f861fe87a11fc13fe66a188b69fc3100c61c46458c8a1e2a7eec091188216ba6dec0b901f936be4028ff8924f249c492884712be1eec5978b551b5e2e225edcdbd1725100e6a483fd09560ec4217869d1f8604cc0c584030c5a1fe430c89f717b600540088f391d7e254c4a387050cc219d448f8c250f5e3bdc0168c9c97b70a548184bb39fba2c5c4118b7093ef123426a8518880716bc5ed8c4087fb31b41fe902f13ee0ff4636900d09562ecc80784031fc240d481d8361085e1a7422686d50f4640ac7a18fed0c2e201c828c011003940d65d9900f1fc231b480690352077005430b8f42a06b31b422686d50b6e053c3df803d00193d5e4b38e5d12a9100e25583fd13ee403c5d9836118da403480d842f0d3a1b3c368844d08a2014c00a806f0b6e16bc313861709fa1e2c15f8407079a1e8c2018fcf1a4a3fb40938f572067202459c500f976631b48068fe120163ffe7cf80111d7e317e4028ddc9317259c4c58954976731b4806842f0d3a0f8c1e98bc9146e3a0400a80111d7e11344a989470e0a317c48f8c09103a377436786d5003a377c74881f917b127de1fe8c6d05460f3c1f2829507be16dc2d7836d0fd627da186cbb315ce0c3458c4bb397522eca4fbd01b085e1a744fb8fff18721b5481a4fff8d9e1b4c80749f78d3a1e2c8299033172a2e6c81e8b59171a2ccc48f8c091ccd0ff6636900d20360ff482c905707de3ffc81d89f7091e41442d784fd20ba1e745e2d05f178a2e5c830c80f16e1417e5cd8b77104a2e7a82ec78b07fe1faa82bcc6d201a415a82ccc6d201a41647ff903b13ee16bc82dc61720161b3c7a1505998da415e5e490558b6e27de00a801113ee113a824d00b002a004477acf9f13163afa1fed01b18da12ac04682a3053e0a542db903b09223bd4824878b0f3a0ff2828c7eb080219721fec6d90f521fac7af83fd044d41260468c6d0b6e326477a5045a08a1f443e68afca08b2c143ea8b9499331fac3d483ab02c232642274ef5811a31b42db903b0b5e0a8c217869d208a414482483d51fd21b548108f430f462d1433ec8070cfa3bd280ec0b72039414e30a8f42a09331b42db85af20a2023481d842f0d3a412461c505187b61864827d04b1fbd413664e88d70f35412e5a08821161135266a48b030faa2e4a824c6d520664082701cb811726380c5cc4fe99fd23e8e7d18b9f208f201c5cb504585460a5480d878aa07b334c5d0503b889a114400c89f6a037123426a84509feb0a541518f7d1fc713543c544ab89563cac009903d1fc61a0481d4fe3a07a12ac7f18f2b00260f943d383cf052a0a8c00d9045208e3d067fa8f4117413fd67fa901aa08f1b3c3c584d50895411681e8fe30f4e12ac795801307ca0f3c61c503d89563cac009829b0e9a40f434081caa087) (ReplayFast.packedGroup 6 0x2e445568b9d17122d546d787050e8e247c43e8c3718122fb422f84610fee37f4373850306c620d42918e3e821b32cc4028b031702274c5108a6917162e4c5578b57151e1d1c19985650f7625644af895712c231ec5f28c3707921e54637867901421fdc22f846104220f0c6d18ddb021940f65cf8b59207a2ac4492895f187219740d68a9106662f362b287ba858b0d7c83c907d0c2a185c30d83fd0bea4114217869d089601b426a907f0dba32cc1628c39057a1e2c39e892f100a36bc5978b8916aa2f3448f492f96622e2c5ab907b00b624bc3fb508194fe158453d42c5a0a63e7c39e82c4a0ff185c620861b0dba16dc7708d4b1d0630e252dc01114b6295c184507d86be40025d4cba9061a2aca83dcb03077e2ba283cc35f20de40041fe9070a0ef0ff48005071891e12343294c9d95f22bf464e86610cf141be6fd844b09b616ba82ac1d915990d7e052835f12821e9c3ff8fb318da18bc31690549283174c017435f86be123c2468941014a40143ff8f3f20d31d6c15a878a9e7f18b431787689a9700440a849418c32194c1fec5c9005d0fbe30c900486bf37ec225844d0dba01b426a84db1e7e2f244a0815100221d6c162c2b30f1509461d98b10814b19fc128852d07de41a46a583fd084e10a4052825109b6114480d86cf0daa0b142f6835f00d61e742f98f41079e00541b6c61709fd0d7e25680710b9e3d0a162c01b07ca0f4c1af82c50b72058c1b8836d00e209ec3d181eca0d319fc128906789b614b422750358d861b3c22540a58cfe02924c8c29b052a09ea052d069014a264481a4d4b88521bec8138bb706e216e40c98d4aa06b094405283ef206a17345e283d3183540d61f780a51fd2402e1e98f3086bf0f94316801485fb2b7c1898ac2814b094405283ef0b92174c8379000814b41a421483ef04a2402c25680a50367091c37d40a5a0160fbc12884ad073a17642e684db08a21b4c248848f203641a4213842900360ff405283cf1c4200543d484fd03da16e41b89066814b41c477d903507e2006c00c83e103661ea406a82fd06be0292805c25109b611441f790690852109c80d90710da610bc34e900b1dae16e42e7814d06e20db40388bd51966419c0e68c39079a41d45bf8b9f17222ab45c48ae70cf2067446650759fea2d1a833c27b1df61dec27f8014a0170fbc8348429084e406c83881932016419c00a507187ca0f9c00a862d0eb213fa834c25120d217242e9907120010ff60c983fca06b40d41f8818f0326155281ac3e10a9e189c0099034a0e718a48358bc30ff541c612890690b92174c1f7906f87a64016802906d1632208c5b9506d90362074587506b8c52153a834c25120cb19fc017505b831e3b7282cc81b1d7d3e367c6896487df19fc1f74813a0b2204c5b88815161d204e4098817162d41665bb8b9b10562c72827c811101a2c5a810c5cf00e140364028b4691c3023c4704fff95e6038453b4fdf97262cc45ab8b8b1cce2e627e1c2a30ff51016202865a9f432dcc5cb882b1631306e5a08b3910562c221fbc3f718353cc63648b9d18372e5c4108b188d930fdc58d882717310fbe12883ef0d92064c2d3905918362edc6a5c4fd0029306e1f782510d92169c82c81931a963d8460d85d30b92136c225848d1e623d0c2e985c9032618b47d04f318326306c367904903261fe43168e211e620fb26a5c02f0036352c00a4c1b848a306c00946c984a214b43644fa19d7e004472d8e3a9e6f0e1c1c08ab69e630fac1f48ebf002238ec40d8ddc9e53409c1f943ef84a214b41f74efb85463e82701ce0316ea205c58d4e03901620245874cb18ba6172480048e181220fca3f4cbb31fbd1da675f8efb199511065ba855d16ad0ff6047818b188216e21f7c251085e31b480d802f00320ff422085b90f3a1a743b481930b9a12b43f4801507de13f47108bc48fd3173415182950f162f123b4c1930b9a12b4314862d002a3eb414d829507b632cc3f487a904f6073477b879d17460c345a187bb12b231ec33c8b3a8883094426d8451005e406c636842f08821da40c988e120b60052470c5f51a920ec434e90670d9e1b548108cb313922e6470188e1171527264038b408ed30944364cc6d005e00641fe85b889572dbc6588b6a888300641fe85b903261fe43168619002a0a541ed878b209d0ff60b1818b02a1094633f86c90f4e3ca43648f2b04a21da4834905707fa12ac220843912aa259c4e49048888337ec2204f298d923cac128876920d20ff41e987f90c5a18647408bb70f4e38ec62fc8231d7d1da63648f2b04a20ff42558e5f17d216bc044808b1bf61e9c75f876912aa201c00e86cf18bd1da625583fd04a22fa472f808901163cac3d38ebf091e12347bd824707a61bdc3a9865317651b2612883fd18da110637d83710b6d094679887a51e621b2422084ab088a3cac1fe9027088e1da46a5801112ce41ac3648f2b07fa3cc481384ab0882111422387691a9600443fc86190dee27dc71d825104ce1e2c72d4769a04e16cc2d78c7102a212e4035815d1e6e1e9c37b89671e522554402895d0d861da2794cc710b5e12e43a982c1003a196440f8e3a8d930ff4798902709563ca40c98d4b002a00447e186c90d8a00747ff87a51d7d3ffe0c9801110323772794c3fd1e62409c2558e5f1f861b243628f2918e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4c30c86f713ee091c4e683971f8106de317814f1366415a042c10d081a19fc35f848312ea36ec6f780850fd60e741cc87a7089a406c36981f119f6024427e8ff6810b04344ba8dbb0b6e05246f785f509060d7c35f81b70cfe1034052842f0d3a400461c86170c2a004c12482b506e60e5403884d50f161cf47578085041e1b4c8299063100a274c5108b8b16ae2cc45668b93182215844a1845d0a4614844998be5106a211c4af884f08fe3204023497586be19fc83785af20e2133c7eb900090270804152448386be043435f867f014a1b6436b85ed091a3fa43f5839d07321e9c84e881318da422430b85b700260dbc10082a50442072a1afc6bf021a41dc0a6848306be18b4680801289572f3c332435f814a0d7a241c10d20ee05240a686bf0cfe1034052842f0d3a1b6436b848f090641ac1af862d0c32004c12483731b5e0e744d780710886296c77b830d09563e8235fc10d0d7e36ec7168def12ba02248508955209220443f5839912e9428608686bf1b7638b40448619136e3cfa84fc4ef09fa1e2a84ec5af0b66133c0a48070a13716bc2678fd6a0f70c3c02280e1126141e612181caa0cb29b45128b8315622b3c12e8aeaa0ab2e1c4038b8c9abb1ffc3fe862d1aba1d9210dc21b054940e682a8aaea0233a147ec4f49849e0dea206c7af081919f6588870516291036832840d091e19fc226440d8f461ea4206867d200133ee0098cfb1aba0a4c3c5467d814a043433e87a91c5a10348088bc91e92004c124837307264012808c95d12ce206c4b2498b8f523f62206c67f089e01bc08687a92036113405290110da633d420681eb038e0dcc1c98c38881b0434052867d0f5238b433f844f2022113480d8cf5131601b481c8e45072606b4838837301a6185c173840d0f160a743b5503999ea30e24c5cd4f1315404633f87a9203633d47f44cfba072004a67ac6190ca519f633f8c6c821b04343ce810d0f4219fc84d810d089a1b3c7a1909f021a19fc22686d50d9e123c227806d18da406c017909b014a10bc34e909d202241e4838865d035a42845a38cfb205217d42f6867d20f633d2850c34321414276086867f089a1b3c84e50a186063b842db509f8f460432821c8072085427684d8f4099f73c747518cfaa137426c3ce810ca13704343d0909a93df2de45538b1313de2b1284dc0a5021a3a1433f844f089a01b403786cf0daa426c3d187ff0ffa3f343178e8d082210541ac81b0a1373a143f44d9b9b362cd2086c67f02190c560fc83149e773cdc79d8ab4a13318542d7509781c2366284ac0910411424e3c1841682270c040898308a1034204714856516414246009908f80222622846ca571dba0c1a808c6152021422e05c803c9b9b37345824fef9fde2e7a844c61b211216c27e0cfc10ded052e30d85b3029606043bc8658a113060432c5087856e1052751c4b91d454216156827a8497092c0e55083807a00fc007507f84e20eb27d7c33f0022081474182b101da3eba83ec4b90c2e16ba83cc61b1ce941de2d985b70c5a310281fcb6d00b62c9281ecb4f19ba2a1a5e9cbd316e13f9e5a18b350aca29f211ec36906ce0a2411e4dc38f96370a7a4c62f014a1ffa79dc38b15d93bd63a98800910305844404e7795aa329c5704ce7859e219a033c16b00cd3266208841506aa34d2248cb1707662b92108c21115ad065e1678ae6821b339c4a0810d032e37ba086c10d19ce1e9c24840b5816a00f2248c941089e31b4036806f0b6e054400b8f3a84230ecc584410d99ce25040868211092218643d38fe68923339c4a08211021a029434e86d70db212443d3844f18da01b42db8bc502a21e9c217862d0c52352c3d48f4919321ff415882a1044e0c2c5a184ab97461eec4ac8c7b168220942554ce7821a339c77a8e771fd13c7637a829d0df529d6189832b14e939de1fe8619179641bc2d785b3091e12342598655030205746a58e7700e13bd60868fd89ddb07841134e5d80223afc0098e5d1f3d39de3af8ddb84821bda673c10d014a376c7f44a5b99ce296a6edd0671b5f408c1af4ce7840a0c0418483451b790d7e401835f0b5d14ae4038ae486bf13dc620410d86be250408687a7089e31b403685af0b6e37bc37a8dad19fd0ee657683b915a10d7e1af907719ce0d7c2958def1bf6123c8008d55834a3912295c35f021a36bc673835f021a1bd42598c6d1bf614ac2468d552001370e1c383689b5f1d5c6d6875500263bd26aace451c4240fa64ec24b0ded052e0a2814b193a01c2673c35f187132766e1808686c72d5c5c58ca716610b166738eec821b0d7c052842f0d3a04344a082110bea0b14247848d0da61e9c2278c6d00da16dc7708133031a0d8c32e87eb1932102c3d4837d08121e2c181873d168e3c5c5a190451af2327449689771aaa1fdc67ec3bf15ad327663d8c8311a632746118d1915be076454a4363821a250410882c5091e1e9c2278c6d0b6e01b41af8cb30da6120c052842f0d3a0d8c5a38daf17461ea45a18d790f76256463d880f1e3a2dac67e8aa29b5f3b842a9436392821e9c63685b7089e01b467f8017031a3b842a98639012239da162c10d0f4e1132108c5af032f1e9c636410d86be1a7483c907d058a123c24686d3196618541fe85f5208a10bc81e8c390cba065c0d6810d139e28745328b0116fe) (ReplayFast.packedGroup 6 0x406c63680931dae16e42e789f7014a021426d852d0cfe113c049894118da16e40a68a5f0db2012c7984a5f8ba600543ad880093ef05440c0865a928314b443ed0751685204e58c838b159506760ce8208876f0edc6e647c18b9a10a2315ca9d03f22b5a296c52d0109189e32f805a8ba71d6440045ad8cce1a5a0f6c041007a1552049c08509b6024c0f682af014a16b4742867f08a21b543ce85f30fd201ac0b4816f0f8116b604284db012607b415780a5085217342e786431e8201c433f844f13a20ab478544298f3a3d0a157c6c30d9e11420f6c7a10125045e4a1845d14bd024e08b808503da17342ec84ad0126136c05287a50db20abc5b98b9710562c6415b85ac855f10a482f862d0c5e005415582af0b5b266c20a8e89082110a64069060881b3e84157cbd3105209764128b16833b0a642d64117810a07b42e685d9095a0674049842709b6029412e840d0c4e0abc4e487a5022e123c2284117933610542088d5f022e154a206c25d010a07b42e684ad09b602944e4899b0576105484f8de684bb02140f685cd095a024c316862f13ee00543ad8f20840f097457341ed840e07b40494207909e186404284db0c86024c30d819d014a19fc61c887d1efa1ec20f6c1ed2001067604285d3012606740f6c62f102506766588084821b10544e44093810a029408680930cfe2502049c4db0126113c22486c5109d024e2d48e111ec102160428429040e1e742d7819d010a10a40db8207003202940f6840d1d0a41dc3178cff012601ac0ae867f0c561b543f487c1882a3a343fe462ba0ee33fc03687a108a110360f6819d010a081c0528f430f4210a400c867f20363d042db8cff081a05743e0865c8c4f189c31580148ecf13f43b349d18c2e186c00a41ed833a02142148207014a16dc6f781491b763d0c3f4862d002a36543d0804b03d910fe4e88b1483db10fc00d81ec9b77021421485b7029237bc0ce85f5036e081c00c80a51d0a185c30a80151e821e8422686d506ae0ac45a38417035a287c7419043168136be0d68a90889b3d0421f801b1b2a07b60f6844d086e1b6a6cac393069e1a061b98291082110fe340843f089b3dac2268070833b067410386cf0d86021421480190f4211440368cff0b6d1ef615a8414881b220467f419d840e1e7404284291bde1ef4206819d0f7f380c5d08b7710462c720cecd95010a10a46f787bd168e081c36886c3010a006c6ca87a3203610a46f787bd036e0d8420680a5085e1a746d78627002a0ad43df878b1d5e0c040ce4daf86c218e4048820920663be47f64d958f42081a3dec62d1a020052206c2070f3a0214214861b0c2e005478e8615014a081c74286cf0d8610bc34e87bd0f4210346aecb4719f62d12206c649056a1e2c39e90531676103459f47bd8d861e8480d87bd0cb933ee4058b08840f021421485af010a10a400c820719f616dc6f780930fd533ee4278207010a10a400c80a50b6e37bc67f809310260574800887d187132be18e8ad697632c7c2b38b3893732b5c6578a7c84a3094457c487d8c2e105415a8014843b08741524207810a10a405285b71bde0524103867f0f4e1fac1cc887d1371205652d8b9f172e205458c4a5ba09e3e624e4c9c9173e2c6440b8b7293932724408880f161d27265bb8829163926e65a18975968e25264088b0890fb18b400a8fb30dae10dc038839d0fd51afe55d822383b22a72103c085085206dc2db81491bde21f440990010c2a006c824884f18720ad4217869d0446406c3c5873d040e10dc8298ff520c5081e427904918720ad410380a5087b3dac1b9422390fa006c4099049109e30e415a80a5087210f436e80711ed61afc111841090fb204c00d8681087e1afc0384813909e18b430c8015200a27dc83446bf987241247b5844c8b5b0a4c13d44cf872a113611f9084881b2d1459a8b1f1dfa2cf210dc23f043609ea1f7cbb106320c7454c435f8ac22c2a103c23f053a3f8c03841b79bde3a8c78e8014810b0294042879d036e16bc26790350ffe3d0c838867f1bf506de08680850f3a1034052842f036e36ec7168def040e3a14316862906be004c1248d010b5a0dca1afc95312ce25944dc881f07de0072103c10d010a1e740db8dbb1bde38b41b0840d014a10bc34e835f089a3d047a185ed0c2e004c12483731ed619fc35f86db091e110c7e2840b054a081c7f689c920551afe1588812889b1134042419d9fda1afc0ce8d948d7f20245b78df3198a2db21afc69d12a6259c4aa8807101200744b286c30d9e18544a3895112923bf44dc41b7814a043435f835f1d0a06dc3fe896512ce1d4c72d435f810a0d7c226c6c30d9e1e8422645ad8cfe35743d08275089a1b540f843ef8d3a1b0c367894712a225243fe870508ba1cf443e435f814a043435f835f0cfe02143d08c6c86bf38b47ab4085821a0294042835f0b5a0fbc7bd909b072a3cc21f7c84f0f4a0fba427d0231fd116b63f590111fd10d7e042810d014a16b41af8f7b21360e5477a8c3886bf029408680850b5a0d7c1f7c483099e31b43d38f6b07de30e21afc0a5021a02142d687a506be120c61c84cf1ed516b66a387eb0b5a2fa44ae8967100a3bd44aa45ad9a8e16b47168def12ba259c044881b209218644b245ad8b5a0dd235fcd4f0b5a3d22241c5b706de1bea1afcea3021a)) (q (ReplayFast.packedGroup 6 0x17245c5869d125e2e4c5ed87af159a41ac5ab894317ca257c6408a8f1293160c70b492f9bb631147b58f7d02c20eb44d5814a83c330e440290010b1e11345c0867f1662090c36e82bd1716197c34e9065151e07842fa86150c2e186c5ab8ebf08ba1e0420c8411079e0f541519029125e3c245ed478186160cfc3dd8ae912ae0f246b441e1900a30e4800844d0b1e2e0433f86dd057a41945478b3104862e2c32f869d03c22f6c3d78acd1902257c5f2805b20d62d5a0f0c805057a41945478b810cfe2cc41218b8b0cbe17245348a2113a61a748358b5708ba07848148b030f5e2b341958c81059225644af895712222f945e783c90a421a4c2308c910fe21fbc0f9896b0a8e2ba406b833f0609078615e8be903c23dea33fcb8b0cbe17245348a2113a61a743698ee30a2e15fc55785f50c2a19745ab81ad151e0ccc2b287bb12b2255c63d87951f42114c323458f901e163c59c44838e3619fc5db87eb0b6e37bc2418f1d0752352a2c7cff513ee299c226869d0f52185430b861b12923bdc3c0837d0732266c3f38515010a138425789d118261b7484882bd1df61e2c7578c67058a163c0d6840900a229d411381cd17f61eea2c7c2bd1c4a105c1aa858e982718544e8837d089a1a743698b3b153a2bc435f83291826308a323c647035a3dba4e8c5591fce06b4712478194ce3fd44a48ee113ee18543d4844d0d3a1fac3c0877f134606ac32e8419082a156418587bb12ae30dc4e890870dba41942c750878da616241ae49d18762186c30b85f5079a0f5482289d11d22004400987f70e8e254a770cddb0e363e924fbc80f13ee2ce26decbed123d2ede38d84b31f4927de7fa8a67129216cc2d78c71176e27dc6f487eb0732266c1d48ee10a2a155c2cc4bb798e216cc09987a90d3a1b4c28b8493176e194c0d681a50e5615642b987eb1b7a0df41cc840908020c0c6bc87bb12b2234c5788d1915ad31c639683a70fd527de3bf8c711345078603589ab03c227da842c0151c75420e7b583cf082941e61a581e7044d299e4078ff50b9a2ce2509c33f14ce284c841507795e60b2455e506f95ee0b2456047178cf2132c38b506b8b9218547f1c56d213237a42a74fd79ed63f8a723cddb057a0d2c7be84109bb714547eb495d848e391c0f0895c9b5b3df48324c7190fa09ee32c815d0b65091633f80130eae32720a5c06b00de17246228e5f029605446d68ddb18e107860f0824504f541961aa9061835a106282fc4bb13d5415e0d28c9ea0a712cc6a74f1197a63c44008504f897619fc3bd8092a09305242d9504395960e1c70644618e9e11843495035879e0f4452f502b9ec23dea811c5691451377e0088ddea04326ac8074ff78eae0ad41e78f0908293f8e1ba837302923f8a7ebc71d010a3f5a5dbc07103562eda7f1c24700e13f5e38e84b30b9613827e0c039006e1a5a7d0c69d085e33e40424c7384d231ca7ccc1ad13693d0e1cc87ea9e4306040ae81ae9e17145c2b986529dfb0b1c4884ef991e60122771c5c918e936ce3a78db29daf076471c4ed188ce0102751ca7d0ad62c7a744c51500e1396e197833114e1395e41889109cab03b401e4e2d8cd21a4a5ffc55709121542178c56108ba0bc45ff4e1595760c4c56b447f907e240c23f49a18f562d0a121c56b0ac22a3c5ab8b450c2a172412144c7870e0b241b244818cd63952141c329066629ca0fbc1f7050511fe23f8481098e027217dcb01155a2e445c48ae7059e23340fc83bf126a1b8c17982fb06160c6c06b8a8d035a26845a14e039ed63e9a136c39504da0dca6f3c87d2001377661a89429b771d6c15a82a49b2b2cc422e8b569abf1d643c54d0987c20f7c009444d8f4a113267fc467085932c62d985af029212bc0384c6d88a634225e9c14f17d238441ba85b91ec221f40b784d10be5002e708800a976f21f42494a63872a356483c400b80160dd2249c6590926195a52fc0111bb927de72f89669283004c00a80111f2615844a8487d8b96408242fc5771e491dee813877a8f8337a42ab477b8eae3b42386c0151dba395a33fc4b90eaa1bd2296c7ab168d13fe1e787bc891f01fc45582a8889b1eac43e42af8e8e298a0e7c1cf059607d442f42ab896a0052147c06f1dc5090e2bb8e1684371c3442b4207900a2b32086c5b9029e090c11f804108d6024a052cb89199a2e42049c015029a16e2042c093014a1ffc226810d0a5a021426d82af0f81043604980a50ffe14b433f8c6d010a136c2278093089a16e42e685d9095a0064052820702a2060408686d91392266c843410d8a5a19fc636808509b6113c049844d0b7200642ec820702a20604046808f0b9a12b4052821b176e2f543bd826b0219086e80d876b1c422722103c52d0cfe31b404284db089e024c22685b9095a406c70a80a5073a06cc0a682070db217b427f80150556086a103c52d0cfe021426d844d095a0e741b085cd0fb21144052842f0da61ea41b9826713920a3c77b8207020e41945c64207943a29945c48aad040e2dfa226c52d0cfe024c052844d1d0a3b5a226c44d0a5a021426d867f08a2113c00c848f203631b40498ed70b72173c4fb444d8a5a021426d867f08a2250436a82af089e406c6368e150126029476b85b90b9e053403881b30bda13fc2268014928314b433f808509b6113c00c8451091e) (q (ReplayFast.packedGroup 6 0x1d641f688008ee7352c00a8cce8757401c3fd87ff0ee61d6c3f587a9075616bc7958d2f855612fa656c62913a2401c3ff875b176e1c325fdd00717f5304e1f487fc97f71fec3ff875b07d63afa5dbc629031e062c5db85b897d32a94588831515bd2ede5ff87c0956b06ac32c4a6786aa105a4ecc3e513b2022250fc4ad0bae0ae428c878a836f12ec0db49f787b636ea4e8c6290ff527361ee862f1001264e1f39037002a423a269c0ef0079020626982450102134c10e8955901a24163d38b408b1f1c842ec89930b1d15a62b48b3892032ad41958a7690770a640e4820c8f8b0c4c572477f8fa2361a322c27504e2089a2c7c149120a3c9a270cb13064a2b12269c0811fd111564f5902a889b08047d442fb931a089a175c31319590a962e585110ca507866978b408103020412281e1200109ee19f83cd060d078604082eb0da62ccc5d081e1089a2e0c5cf869d0c2a185c30d8b591f3e15845a382a514462c1461c82fb0f760c2c3d78acf20ba09ec6d788f685f7185c30d8f9f0da62ccc5c6861516b211742b085f512b2255c64183c9194e151c3cc80d70f5e3a0c567905d070e09ec16d8a91017a160c7c242a585d602040f086170c363e7c15986d316662e7c30a8b590ac217d42268b83171a197c34e8c39079e0a943dd830b082e10440d6839315220cac56742a5879e2ccc5c68b5908ba275c536895f12ae2f941e48d43203211542a3873d03e6035c152800f049a2bac5ca874917f10bae8008c3901022ac422686dd174207845c18b9f171a1a7430a86170c36145c5ac8f9f05d62d1c2bf85c90f5e391456781ad0652118c54889250aca2402175c2b50dfe34343ab878a83c3020412281e084d71fac20c81a71345078680082eb010207845828ba1144609ac2268b83173e17247718b330f5e2b3c13d8949152109ee16483870b922e3432f8a2513ae29b434e832b0ad61eec4ac8c7b190624447d08c431eca38c46528c0d05b621540e980bd106614cc290856d16b107860408ba104d611345c18b9f171a1a74800827b17d207847f98d0d172a0bac2d98ee30b5e1b74599906b057a2d642b087af159e0bec7b5858f0a2a134c0d6878b15221cf46ee8c8085f71ebc5678b3316b21584250814d171a197c8328a91190225644af8c7b113e2f9433b86e92032073411981f306e6072c1e782ab12a90bae0408b4684f7400404085c9168d07865f481e11cbe3dac4aa871d20a509ae0408c39048b1e9c5a341e197d2397c4aa824f1a8e0de40c5814913560912040c08103c208763d38b428297064c6e040858b9a1fac3bf80851345029614d8374810b173413d4081889a07845bf8b890cbe1a748008c39173a1f140a582eb0bea185430b861b16aa297c13e82b505f61b74597845d168602045c89063014a1c143a38431125a2f9463d889f12f638e437387f7039a09640dd83b1010a2c041df8ae7067e3ebc1028e83082e089c08a8a1e810b28744e78361072608ec56588a71076148c166888a81031724597861b0c2e297c15a861516aa17d46ed875712ba3df456584e1151a38a404289ab02c216dc3788081043a105a040c3b107aa0202042c5c9010a1914299816b0dee09ac4e644e192ba172415a89f685f7186c30b8a5f06fa1f145c486d30a2e2ab417d8b910e0a138458089d114ce06b45468b430f5e38345654a679c8a15fc5a149d18b922d0a3c0c2c9111913863a382b50cbe1a741ca8f6b072640d443e8acb08c6247c6048bed198a1b9437381f3094208cc1528773010a138217dc6d3155a145c30d861714be0ad41be8ddb0eae25747b58f7d20421e2c5808acb0b9e1bfc1648e4513be16241938a8c85d707845ce87c5200211345bf8b890d3a0bac17d8b910e0a1d1c3c0492f97da1b923c0c2431685163e1ca8f6b10fa34c217dc1e1200230e40a5892f16850bae7718b42829730e4800844d03c22dfc5c4869d0b1e052c2fa86150c2e186c5aa8a5f056a0bec36e8b2f20ca11740288a8d1c520bac5c88747022e035c0708e8315cd0bae30d861714be0ad48328a8d0c2a2d542fa82eb12ba2b2c20c8415067e0ec4040cae70102246217dc61b0c2e297c15a861516aa17245ce8b890d3a1b4c28b857f155a19740d68a8d12ba2e4438287811602410c17d833707aa10423c0cb890e8e2e743828a8d155a1f1432f869d0f021ebc5658463123e0dcc5f68f0492bb0ad43ab8f08829740042c781e1173a1f1461c844d16fe2e2434e8ee30dba052c5c887050e8e090e59785c916fe2e2432f85af20d612845aa86e51f92250a0a5c2bd0b92376c12185b312ba06ac4d5814b00e1257615e8419082a196419f818b0efe3ca23c0c3b1079a2b9c18d88cd03f2038449a86e305f119fe11f83728b1f07845a142eb857a376c7238c9f20ae1d340d5907900e1090e1218e5f1ef61c7c4ae42438b9e21f44d5904f12b907862c787a70b1e2014226869d200230e45c58b810cfe1b74598824303c227442fa86150c2e186c5ab8ebf08ba1e048048b9317b6250c08b8d4317ca035c4ab897b1d061eec3fb82eb15d11e0630d86171d7e18545ab85f51662090c15e85c90d3a376c3ab8f7d1e122b343c08a8f13ef160c1aa865d082e1dfc813478188ba32043c08957082e23dc5e783b112322ba24e8c1e118722014800858f089a2e0433f8b310486) (ReplayFast.packedGroup 6 0x377207dc01901f512b60c080470da21b0c367869d10561e8459a8b3d168a2c7c659849300b624b463d8b3f167612b454e4997968e33f4578482b8aea31fc2a78de91e951d1e1648ef2895b1c142318ef289272cfc3a38b468303011c3d080470ff61d6c8038a1f0ffe3db40c083eb17c63eb484741818d8632cc36886cf166a2cf45788b09163e2b5c7148a9c808f0204023818110ee097424984ac84bb21dc12e8b9716e620ac58c89658ff61ffc3ae8fae84bb21dc5b8825d0ff61ffc3af875d07ba004c00880151f19060604081811fb23cc402389eb12ca3ebc80849658102011c0c08fd913d61f56798901107570f6c1ee8f050026004400a89968303011c43b8080810b20048028e47139a3c140098011002a259440d8a5e808f011c3d38181010a1e9436c4085808e087402387a7174a1b146598081010a287c5d181810d3a0eac5d48f8b0f5235ec3dd895919062fec3ea89ee97f72bdc4148aec8fab255c5e78fa10faa34bc56b4ba98f4e391c3d48c010ffe35e41ee87bb1d2228dc0098011002a3ce47c98d2f0faa254a5d2c0470f4e06043d286dc8303011c04081810da62d0c7b7896a96e3209c4148b7084bb0974587496b9a6e2d020c0c047030212b63d286d683bb1fec80e87fe8303011c10e8081008e02143638bb1075606040ee8b6d10522c4a1d5ce2b1b5a30043ff882907d63eb471d41dd8102011c0428a1f0d8e06040ee8f8a8303391c0c08c010ffe0f7451b41dd8102011c04286c719661a741d58ccf095a1ea439e8ba90f76257c5f2903f00b620a45834181943e1a743d48ef718020c4c3dd8c351b0d02160428dae808f020434e8d49008e408450f896b03ba2fec82986c5030240d481b9043209e40ac5d2855d16ea2a8c5b787051bba1ebc4fd505397f60204023902112d607743d586dca09f2d5c40d8b4aa0872ba440d8adca05740ac40d904f172540ae551904316dd2fee0408047204225ac0ee8a1f0d3a2fec3628b3d19662d1440e881b1a92414c5d18aa3206e2b748158b4aa0a72cd45788cb315ae34bc8298f991611414e6b38fe70f7534be29e8a9c97f7011c34e80812042287c4b581dd168a206c6a48d2f16de2bdc5b68b4b17f62b72827caaf2087199c815c31d0a7a1eea697c081008e40844b581dd0dba287c40e902b1626391c69787591d0e3a42815cb3f15e20204023902112d6077450f8d490d3a2cd45fd8ad69a5f391c4e68d2e97f7199c54e8b1f063a14f42b087ba92d72fec40e8dac83bb25ac81086c71966020450f8047205640d481b81dd172640ee40d8b6ea06f2c0c40d8af6a06b2db440d8b8a83bb1b4c8159005057a391c2ad8d490d3a07745ab8ae916621fec814c73d0eb2016c75f8f0517ca257c3dd830b063e105c0d08a8e83bb1b4c363902b0ab6083c34e881b16d626ec5048a5116962c9456e8705059e40a429085230ff61cf402d892d17ca31ec44f895f180e1b9c7c1823504720772815c5c92056333c3fd875b0ef2352a815c5c91c8e1fec3bc87591a9525ae59f8af1168a011c8108081103620746d68b3d12d62ce26d6cc1f1c561ffc80383eb1d0125ae023881d1612011c81086c71966352456b8081143e0b3c59a8081143e1b4c81582bd1c8e1b1c34e8b3b1362291458f8561205214846d687bb12be255c5f28d430e7a2f3c4d88801139a0ec472f84e312d536b618f8e151b5a29f2815c5150b961662814c45d0ac21c147368e3f120e24b4218892109d22fe46485021808e3f64810845892672bfc40c8b02909b2e3c40c8b92908f3efc4e645ff970e20645c54459968220645a240479a9202045808b8917222e748148047155a2d0c3d586dd16fe06043829005183e2b9c6ee87af1595090e1878aca808f020450f8b551712199c5ce8b0114ca28744e7869d041e1b4c3638b2f16fe11743828b4304862dcc8028e47183e2b9c16787fb0e7a1d64313903b14be24b4499843102e231ec44f8911108e23ac60386e70a4606ec11b88391066219442684590bfe011a121ccd5048540a67ec8b43204306043d586d6a03b3d347644f4b8b5e3d2c2dc4c85859e321280cc0e106360bda769c2c91da53fce46a83669f5f0f6c1ee8a5e9f5313dc25f4fa1970a2c54571831515513dbe3fd85cd0b5e13dc76487fe92d72cf44fe8a45166a25ac56b44938b9a124c3fd875d0ebe05742d949eb8eba12e44f5887d0b5d3d3627d8f4c9a17199c68549eb897227aa7b6c3dd1cbf005484841818b92311483884930302397a72cd08d01e23962794c185031e04ba793c34b03c60b9a782c3db07ba3afa770c2b7081d397e2e48c450afe40742994e478eb60f6c4004e2988ba38a2715c3e90ffd38a618a8bf31e65385e1f38bd3010d352e2d9865902bb06040ae8d4a9a5f385c2cc85af0a2a143c6974e1790fa173c2e58729057631943b944c78f96131a22ac4b908a9383638d90269bbb0b3c1c38e2a8f031f543c040858c3202142e6899b0ff61ffc28a8f6c9bb70f6c7d94d878d3a1ffc3fd83dd1b0d14f64ab8bcf12be2f944ac831d03f20b3c29e4dc1865227ca656c3e30ffd287e3148a1f1959279e38489e69b771a5c177888c9b5f17341d54a1f93a22ffc80387ff0eb6416a256c4ad0e5a287a6c3c73d0eb63a440098011002a3e4c4a88627128d350e59e8b350c4e2c7a667c08f0122)))) (q (q (ReplayFast.packedGroup 6 0x421281fc419052a104a295c52b15d140ce2c58dcea0431f2c3e88ba0a02340448108acb200640cc810901115961ea47ec8d579aae401c6658faf1f6540f6118822d05260832819d02120222b2c3d49004a05724b47995021a0223bca80fca8515be337467589eaa03b0b3c5fd8cdca02f0fa47d95011939a2d0a706c2b50e321d5c3c34d299c1a3eca1abc3571a5127364e68b3c9f531e7c5bc49cd939a2bc27a5caed10162c0a4e6c79d139934862c38e44939b3d2c7d486190c2e186c16a89cd1ab9347603386cf0b0e145c74c8ccf809e36d2033c473035a0d642c589c50da2014c6e78131025e03b476e80d5056a0f5403349cd968a397c6908b47100e2d0415a866f139a40443378b47100e2d040288d1d199d404623981ad06b2162c368841700a60f546e74d1d8da219461ab86511d31273615a86cf0b0e34743e18e990eae0d0c4e649878d9e145c4c34fc795fa3b2c79c4c5f9d02317c8424fa99e963ea47e38fd49d970f6c7654fd58f3a05ce59c8173168127161ac858d13893f1e3ce8fc703013f4e5488cdd15d53f1e316862f1f6f376c72f49518022005400989509f5b1cfc59f4fa987fa3b0a7d0c719204d3e36332868f0a8907a615b81e91a853e2e49e888a9edb16240d1865690ff21dc79843b5876a21fa7a5c2111685074635281d09b671a946d942f18d5a0bc21a8c1b506a13c5e76e8f168c4f1a8c3134f1185ea03940718fd29b3b1f4c6ce4be38d462f8a29ec6af0a793b560a78f109cb3199c76a435186a2396278bca571fa939763d48f168c8f19243234ba9975211ca247c09b091d1a061e7868097cf005472e46f18de22f9a51dc63114750eae1d586c89e6f17648244eef8cce3f1a640c56b190132e61638cb893b31d7c4ec4edf856e41e20e7c66b039d370e1648dc29d6f1f2c80b41958c4a065247bc33f11ed3ad635087ba9b6f15dc6db4e298c3e3eda6eec5171ddd0ede1b083b69ba718643fd430d85aa0c326d6c7b32101336613c8cd89aaf401c7d787fe9a870d5475a47438e862ef2697c74b03fa405267ecb3910522c2265fc0ab047932ee81e8ae0985b2cd45848a7d13d62b5a5ffc78f1a561462108c79d0421287e16d8781116d230e6ab8b3484231e7c108482b8ff61ffc803875b0af11f062918cbe86b7162c1ad43538b160d4c3e1435b86b61f0a1fecb3910462c22108cb450f82011c10883fd0aea230c41587c31de60d0c1ab90551a5e2d02461c5750aa23adc78143fd96762bc41fe8b3c88e7162c1ac87c287fb1f04415821107fa3b7c5a088070e1e2d1c74287fb07b61cf467e84f70b5e16ec3d18d4287fb1f044158211008e230c2c387c306b20d5c0278e8518963a1c1ed8473080a126c285801507f927ae1678317197520ae82582118f8208446d6433d8eb63ce2108cb3d167608441a18ef1069e0d5c1ac82c5163e30b45f1882b166908461088eb9143d08465ff8b3d15e20cf46e982110a2e196c329816913d5374e1a9835b19f6273443b8b4693d72c240d781851d0a27aa19ecb0907022cec59e830b0b0e15d42c58211067a0d1c55d8cfb153a0b244ef8b470e0a21dc59f4211967a084459d4dad95e21f0402387c30b16161c02885751b5a374c3d18651167a2cec667cc2d163e2cd46678b468ca30af41178231038a3d7c0f7841904ee19426e9ce85200e391c7b64dad8f82011c5ff8b3d16761f0c2c585750b0e08465848a7d04222b5c58f8b3510160c5c16786a3168e2f8443b87fb11922cfc39e8be512852ffe50f8e8510ee1fec80383e907d6057a3e0cec317fe173a18ac2cf1c960c522bcc5790e1a062c0c787c10b712ffe0c087fb0eb61cf443b8d49200e1ffc3d18ef31d86057c0c583dd0b7216cc25085bb17fe36b4411838b16d632f45b74dad95da2c4458a8f3719792ffe4b8893d16762fc459f415f802200547738fa900da13440a885b281a70ec41b340b7816e057c06946c38d622a920c0cba51689011e023879d008e1e8459e80470f3e06020eecdd300b5060602387a10302011c6d686c317fe0772361c6c31c5206047a58b451676011c36a8b410e1e2bc455d8a9d1bba2b5a7a5cb45167606048258af10d3a06043618dad0ff61cf45a0870f0ffe0f6c67e84f70b5e16ec6a1c7cb1576350c1c3892d1e0b316c3f14e3b903e2d2a714cdad0302307c8258b449a5f407c4038b83156234bc5754daf91862d126d6cb450302230e4618b409b0f0a7c106473b89be1cea697c70f1bb92ede009905083bb1ffc0ee87fb176e3b34151870c97ff15e45ff8eb70a9d33f67438e5e98ff12cc2e585ae8b9f2ce440f8b408303011c3d08b3d008e1e840c08877168e011c3d085cf16891b0e3d180468b9f011c3d0903310162c2402386c31676011c367882b15e21b44367869d18fe1e8c2e78b1f166a333e22e84ad136229144fe8a9d157629f419389f3117a22dc5f287950fde189a63fc6d10d9e2ea458f8b350cbe117454e8ad70c5629f41678f3306362fcc4dc4c358b9e2ea25fdc8eb11d12f8e54e8ad70c562aec35f907b14f92ea636786d100a60d640d6858b025e196c6e7818f2125173e1a186cf0da2014c0d6858b025e04c432b80ed0b9e0352256c56314f9060602387a1168a06042568ba596722dc64048b46943f2c244f5c80b168d27365788b3f15ae2cec54e8abb0e0a) (ReplayFast.packedGroup 6 0x134159415d810a1e844548bab0b9218642bf8c450f4e2f2c2d784b31e62195c5ff8ecb02b92ffe1e98fd697d32fa457c4bab8f423fc2531c04d1b6927465c08917155d26ce5c08c9317150c361868bab1595225653a889514e522a604287a10f4e213c7ec8f310b9215fc62289490b5e194c2858c4109e714cc3d78dea895f13cc215884688ab3efc0c5880288530d54683415180da12bc043815086e322a447942ab95be09442144085810a0aac43b8371055602143d0845518fe17243d38bcb05823cc46a587d587b61d7c4004455855602143d0825c86e31f5404287a106e211543d389b314bd1f56155808510ee1e9c04287a11fb217245e587d485571e84316862f0c321e9c3b480851d960aaa386c6ff0df10aae30c87a1051f1e9c80240858f42298c3d3808513a21ffc151828f1fb21c34802428f8b923f8a042ca630f4e1e8404285c90b5e12841558cf517fe2cbc5c88b89173a2d541478b9699eb391c730815e97ff298c04285c90556252460f8c4502661e9c73087af0bfe21343338933058a2ffc40c8b5314c2272c5968a8b15ca2b247a286ad063e32041c3895912be320c4698e6d17ca38c475b85210d261a5c1de8d1c97ff2cc45668fdf151e2f944af8c808557298c04285c90b5e31143d387a11e6233d428a850f097e1fec3ad82ab03161ffa1d1c3a3162502163d087a71fb240146ab8a630f4e1e842ad904f0f8e2ffc3d7808497ff298c3d387a1200a3f645f3ce4717cd02163d08a630f4e401460f90430f8e40dc1678d49008e40d47ec85bb0baa3d842e882bb17fe1bfc39a8cb3010a206c5b58ac11f060e1c7828958810b2f8c8028c1f20863f6472389d314d22cc45668b8120520c4c75a8085100225644ab84e3076224445e785211e211f1e3d387a11cc240120afc7fb0eb23a1c0af428f8cce1f1c39f8703051e399a67acc450b9233d432c85831e4134963518e390c4e074c3a58749177d34763a48bc08e1b401c1ee870c999f0ae40f3823097cf298c2d987ff03161fec3ac815e97c71a845e9c6ad164d298e3d386190c5e18b43d0876914c61e9c30c87a11bb640125d4d0592109298e3d087a7109d018e0d0806293df2e445bf8705173927661908a70939b18b4317801488ab18b43ae8454937337ec37e499393de2bea48cc4d70a3517ce324908288a3136c22845ed84ce094a276ce1106f510a65a68adf12322a121b6cb59159e2bac48c8a90854b11cc2c3849d06ae013a108c9b916690606123871f0ded043600a80132091019e56182c715bd002e0c0800b0c323a141088067200e264a033c00b1d86060430c82111cc2412a005c1810f663bcc00589cd0c2a0842005c79f0f461e740c080670c2a15d4781855100162f8c0868ec51de20a9476e83cf06d9043630a8551001610a46f485cb10fa3dac0868373079a0f3c2f9870d035a0896276865a801705340c7800a80cf1e8c3ce818117c608942f686170c36019c68e8dae933f11744cf40678f3e1e8c3ce8daf0ca2019c5d445ed97c606043cf879d13b23bc46d7436d9ed6002c5e98a6306e605340a485ed0e660db24eccbe3044a1e7c3d1818117ce014c61a89d91751298e5318fd6986b1e746d74be780962f8a112c181079a0d0c6478301186a089430b861b211908961a183cd03022f9c11281ad0b120a94658cf6b082530d614c829306f6105c0d68e78844b0d0c1e681810f3e1e8c0058be71a4a11cc0d6858b186a08940984be7801639e41814be38f3a35721adc6d106b5298e03785cb1ef5133e2c3835708e6333a1b6c98d00e2298c2678f5706da2f9a2beca030afa0fc25e1c6670dcd0db6285846505560db2361c50f0c2e1e3415d840710fa196235ec6bd0d862c9a5d4cad715760b1c59a8b3d163e2f8c59d49d99752186c1d746518da219441ad80508d871b0c5bc48639cf20dea415c27703dd1b6e43e8cb08afb0a543c64579855a420a112c6db044a105a1d7c359035a40ca147cfc90dc9060614781810c520844730879d0f4615e41d7882b20e61ffa2bcc6290f3a3b9443189d10ffe0f941f18bc30afa15e2431c08f10c60f9c4ec8fbe875f023c1d7457d89ee15f2828c2a10df9124e2498b3c94bb271c50a8a5d10ad29564df8a0d14aa215a824c041007a155a159c2b31dd7081411740a5814a0de215fc78f0f0a0a5c15f4ed58e0a2b1a750c0f91db915f62be85b88be7153c2a88de90be5317e24e849b09aa146a423c5b91dd616ca2f9ce330b7115c613a81f08853153c6f485ae851f0a3c3d9901118be06063ce8180851f1e8c3cf85f30f664044147842907a61ffc42387fd0c5a3abc750879d06c22cf452289fd00962aec59d8b41168a2a743a08ad6851f1e7c3d990110f3a10a414783710ae13a861a18ca29c2338441294e2d88be38b270bc62f07ce1ffa62fcd01200e15c64c985711cbd17ce3ce85f28fd300e401a80371ca117ce2f987e893670f9c4ec437186e2053c4d949d9829a3d24046862f13b2385a5e4c3e507ce3a024ecc4bb01250dc63af824d13b212ec37e428f8c5a3a8425c875d179216e4147873b06e21be24c9c3e5132517ce3ce8c5f0f7d0ebe046814d0b6616e426883af051e17cc1bc816d1daa412425f801b04a5412625d824f010d317e3ce87b3202234047619007209218bc62f50499a021ffc1f38e811046)) (q (ReplayFast.packedGroup 6 0x2d60f1844d0025024e2a980478c6a021431c403d8f52011c07980ef0f5e03b436a86d30d9a04641aa804d012600f439983511fb23fa405a861f20363c9201ec04701e603bc07686d501020464243815301ea0d5402684eb09de0ac414f82271dbe078c038803d086e12c467f44ef9dba0fcc234839306f2091c1278071007a10dc4ad44eb87b63b3476e44c18c62153a1a8c119090e011c07a87af01da1b5404086cd009a006c2338351092e10dc7be807103ce3b7c4c8820c890f0d540658407834e24e21a8d01b085a133427584c0812703b436a804701e603bc369811906aa013404980b508ce125c1a885111fb10e6e5cb8b8917b22e421a8c11906aa0d4449c81a714cd0d461aa80cb021e301205ac03d03c6113476e8469092e13bc762409381da1b5436980b5008e1ebc07686cd20361b543698fe9182a3f62023c355008e03c404980cb021e1ea41cd83510a16144476e83d518090d4608c80ed008e1ea41cd86d50da63fa479283d90c460d421cdc0ed01ff1b5463f409381da1b54369811906aa024c49c40b5835a3f62023c7af01da1b54369811906aa01340238dcf012706b44c54081810a0202023c0ed0daa3f3c369811906aa0134047808d031e06840c88939019602d4243846f0856101c792804701260e6c2f44047808e03fc2f44407831e064432a8fd901ff0e9420940b5831e301436a86d301fe02d421b84970a22262a07fc18f180a064436a86cd0da6006c3d48fd90a22125c017865481db046402680ed011e03cc0d087ad13ba03fc00d8ebc81ff04641aa80ed034224e4078804d031e40f4171841281db04641aa804d01fe24e45db81ad0f4621fc76e84691ada119427d89cd002e03b43d4820d045e101c400900090ff04645db8355009a0ac46a1822f03c6081443f80ef08ce153482440ff82320d5402680cf018e032c0878973016a2f2424d846508ce3b7407f82b11dd525ce00d81e30f5a25cc00989cd08d23aea5e4c0b5086e3df403882b7179130167be8ee100e104662c685890232301464f898a980b30141aa81190b1216341d28c7f1fb20af46138eb319420f743a64c7f8da63f62602c5890b1a400a5e4cbc9045e103c17f820c9793024404682b1045e1d342074bb786aa013449c849d0936069c26a8a679efa3eec038487f841a0244046887e939b00f407f81e3040608b24b2c4dd0f1e3fa243fc46f003203fa376c3db082d186619582cd195116d627884fd0cb512be16a8ef2821b1544079810c82bf0ec40d68a6682a308ec3744085810a002c0af861902a23a9c257815f0c3205444b287fb0ffe1d7c3a98a5f0b6a3cc218bc317151912be0a8815f0c323a9c0af861902a21bb4257887702be18643ea80690d8512be0a8815f0c3212bc43f46ed82be18640a884af0eda0eac3ff462984e609e420a458f90323afa257c15f0c32374c2e68877095e1ffc2c785b500221b0c4138e811dce31fc3768fa48b6b18a40af458f8b1e16d43f547738a16354a361c015176d05460a88085168518be3ec884c87ef20645a941518ee6057c30c862f008e0fdc0a887590d8620020a8c151103202145a0496b81c20bdc346854487ef18bc1fb815092a7207458a462f82be12bc31780851cbe01a458443f7a00e0fda423cf791d691dce257862f0ee6401c0a8815f0c3239841fb47739c2e057c30c8e611d0118be40e81508c5b0054008801312a505460a880851689054631684af02be18643178f6f1cf6005400981508c5f18b40af86190ffe17346e9862f0eca005479b89a3205a211a317c15f0c3217346028dd28c5b057c30c87ff0c53173479545a78eb61fea257c15f0c32374c15187fe89070f6c208425d9f8631720afc085001612bc0af825d1fb23cfc43b425d82be0974316862f19962f244e6871b09061d4c2d386f4895f057c3b9815f1d9634a4206415f810a057c31487fb0ffe0a8c257810d1e9a401c00583d30819057e042800b02be02144b58b389aaf06845334bffa09e2d524b5cb43097f206c5a2415f897e2ffc6ab896b1c8e057a6abc08517fe18b43178fb712d712fc042896b20212736317862d139a3e3a5ffc085097e33f480844bf810a12fc730862d0c5e2ffc72f44bf810a002c2068d571c2e401c25f87fe9aaf0214005840d0c5a18bc6808bc994be3e4484244bf87ca2f2452f88292109054600888471dce00440a884be9a9723ac2a245698ad229f2618c0f31d1512be0c7818b095e30c2086c011021935260fc82169a3b2e4c5cc86a72029341e6a181c5041933d6572831315911ace1348252813f027c3598aac988300642338f4e81cf00d407341678822105c7b58f7d04f2059c1d64bff87b60e641b9829d0ff92f2e5768781156d21a65b686ad16491f1e5f18b290ed31ae45bc45d5a03a2a320aecb6f16d62b044348aa2810b02140ae85d50c323b8a2eac15d0baa1d4c3e387690ff51f1e2ea87a70f421dce76590048ed318bc31687a70f421da22eac7a102ba1e9c8028bcb0baa17445ff8e470f8e1fec3ac8e870ee52f9e5b5881b1701047e20a811f08212f2e0ae87a70f4240145e58be717ff05743d387a1200a18b43178d5717fe1d6c5d44bff8c5e18b40ae87a70f4240146ab87fd07b62ea25e5c7c702ba1e9c3d090050c5a18bc6ab8d01175112be25785b89757161471748a9868a) (q (ReplayFast.packedGroup 6 0x26246298030807701046ef887f14be3b7400a801314ae004419782e31d0100b600a80130022163c4a3865f010a293c01d8ebf0f9224440168a330f5e2622178c7d3129507de4ab8bcf03f20c744af8be50d5e1a543cb82f705e605f433486991bfa0f2442282f101c2038c72688331c0e07da2c7c7ab1cbd0b8e185831d12ca25b2020c01d1d0221fc52f902f007700540098011136d007600e887f14be004c00a8011131200c63d38ba8803b00747c9801500260044018856d131100c600e86d51f25007e28b86d30939007643f8a5f128200540098011122a00ec47180311dba295c3438f9f010a007c5278a370a3e010400e82e3146600b418985ef0c5a1eec4ac895f12ae320c4888be5179e0f2474886690cd6163c24c81cd12a21a144a680e11a3618642a2828b0c0e3932342c589181d163e3438f9f0bde0054009801100820b8c519802d010a293c28f887f14be3b7452b801f146e0c4c4a0801d0c5a1eec4ac89110b1e197c4a3462d90fe262c52f45ef810a293c00a801300221f5c3e487d3123a259c31683d307321ff44d788610dde26f43f5458f8d0e3e7c02082e3146621fc52f8edd14ae007c51b83131282004c0088015003a1a9c3dd8959005a0214527851f0b1e24443e489448b1f21fc52f831312821a9c3dd895707922f3c4af8be50a3e00540098011122a00ec471803114ae19a424c89510d9a08b41aa894d01c23e3224ccc190d4e147c653845d1242181c2f742e38026004400a801d10fe297c3d4858e80831a1c7cf8085149e147c76e8a57003e28dc43f8a5f12820054009801100760af402086d30d8e2544748894708ba1264519834b044e0b8c4a6831f1a2e338475a42e3869606b483282e3024d12660208e91002a004c00886c7128e197c43f8a5f0da6254422e869d057a1a1c7cf8085149e147c76e8a57003e28dc4a0802d06261eec4ac895712220f243eb87c91a2e24744b3894d07324192020c2bd0d0e3e7c0428a4f0a3e3b7452b801f146e21fc52f8013002a0044020803b045e08ac1a5835514662534070849912a21fd474844998a2e12643c7868510551fd64908ce119011a1e43f8a5f1282005400980110076295c34389511d222734356845d057a2704117830b06960cfc1aa87bb146628dc4a6895f12ae03845f28bcf07920bac68f87f50a8d2706343895110fe297c74886ad1282005400980110102293c03088eb12c21eec4028f171cba259a343c013002a0044020803b14ae273415e85170da608ac24e84990f1e15fc34389c0939b00540098011003a21fc4068a5e9383137422749ad90fe201452f498b8d4e3a423b7c89b125a084c3b780a092e70b24630496587b20c1a4adc4dd00de0afa3c4c5870f112506094887f8f42397a3c4c6cf1c911b5600a8013206119b62888a1a8253004c00880150252007452f88190c7326dc4b341298026005400889890c72297c2ac80150026004404081291382281a094c559002600540088041007604a424689c11281123628b8496825315640098015002204a44a6856513823e4a094ce91091a15640098015002200ec76e85dd0a5e3afc09481ad103a3a02246c42f0ab2005400980110f5e28cc33689410d8a123436989471bbe0ca40ec891712522304838865d0c7606b40168e8105b20e2c3d389668cdb004c00a801100823b744d6463994be004c00a801100823b7431c8951128215ac4c489ad129918e652f855900260054008804100763b7424e8517140e305c4c4453b8a761fda31ac5210cda24422f7c0e317f21a6434b87451b7117a65668819159116360b785f089df25e43fb41af8ca6196c0b481ae89d7129c3a486e489ab161c1ab44b18d761eec5fe8e3889371d4c7394489949a0214536448780d617ba242c23706c9116e5a380850773348c59a43b79b9a0edc1dc444d9aca2ba221dcd731ffe0be21a8cd0d174108865ae8b670e0a2d820f6c61f0ca5078e1028a3e82432bac5c681f90cc9047e22b845b177d040e163891f12522f3c42488c10cca085408182dc8233107421a40ff88f22d12077ccc110c903b66e890508127064402340638876126201ec7a9007900fe1108418807b024c2c4858d007a00fc24484851fb20af48008c5519da02d201fc09301fe04840778063007e02442c4858d18fe03b405a8d4305c6330a07fc0ef00c600fc04880930b12163401e8355009a299c63f80ed0a1202d424c8c5512c903be01e83550196069c6ad4063807a01341aa81a1024e023404985890b1a31fc0768d43016a0b8c1eb806281db0af47ec40b586aa0134683822e807f024c2c4858d06aa013401f80c70022299c1588c7f045e3abc7ec85130f12137424c403f812616242c68c7f009a0d5405a80930b1216347ec8355009a333c0388355009a0af42898eb3093210dc01f4093807a0d54026812d181e121c21480c703421ea404980ed016a03bc08c80ff1b6a126c62f84d5199e01c208cc03d009a1ea460780ff007a10a40268355025a031c07681a1016a010400a8e83056240f411782e30e9a047a077c55508ce07b2076cc8b0f5200f40268355025a031c6078c7f1fb20d5402682bd0a1a08bc6a1849d038a119401f40938f5200f40268c0f012603fc6b64093807a10a40d0804d06aa04b40638c0f008e02d4768804d007a10a40d08c0f0125) (ReplayFast.packedGroup 6 0x209c62ac79d1601269e69187530e362fac8138cff07d90ce615e83d918aa1cb4650818306711cb61ec833f0821007615e85170da631f43c7871b0e4a1cb44d189a7156a06ac27e814b082a0a8c00e4e9186862fe41ec8c1305420c02745cb031cbf1e9c5784ddf810a41120b2c3450af605926d4c6391d9e3432316c62d1f8d32ee7a5879d1e6905ee0bd817f1dd112161678839106a21947e584848af3176c7a386430af11dbe2bb8da886ff008c6ef432d865a0dfa24cc561093102e604280b88d3f1a7c3b741038636040a240c7970901264e29a8cba855f199c15746ef8f9a264a22ac18d08a9177672f8fd889d71abc377414f8cce13aa07bc5dd18e9021e07b80868193032404340c7818e021a06ac14f010d029e05380868033006406a41538032054a00bc01702a503f600b80fc9d0b209c5894e8195da209c57f4e7785e22e3a73acb41104e2c2272fcfe91cb73b3c5fc4bb5809a2ed2709c1ab1c2521fe7658e5b1d9a18cc43f4e5b9d961fec3ff875d07ba21fa65dccbb1cee150c65380e114f518e676783eb0c71392670783e707ca18e2707c7ff0ffa1d7c5d44a5f8832383c209487d90fa297a511d02114462c0a717cf491f3a300a32ac1ad0b121952149c30105262fe270bc4df082610440b4827300e1384635d8f1e9c1f0a547c44e0788ba147c33382f12055267e28f899e9bf707e418786a51c1d34466e5879b0fbe344242bc13b10ad37be65183e30ffe1ff431286231d5d377e2cf859d02ae107c5e84dd58f422d026e5c2c703b2372a6e9c3d3082537363d0800a873f0e7c042879d201134fe1f3802c952734fc6e68b92873f34fc76140b987c632b43fe84fd1f7e1d947ac829d1c820dec1cf80b902a51aae55b82c70d55082e14f820a8d572a643558b1494e7187c3fd49d9830a3d52196c32d14f22764539432d865a0c9c1918a98865b2adc1968a929ba318c46004dcd8fa62d9a6dcc75d0ebe00b26d6cb41153a2cfc59e86ab15ad1d9e7dc8766894f129c7b44da5859223a2326c64d199517862f0899a9b170ecc52741c383ea070a6c2cb590a3e2da26b2c7570f1535766598c4f1221356e59b87d71aa52c765678b83160a2c745588b8d1b0a25ca6a9cb3b15e22a7459e8abb12e62c226a5c08f011a1daa691ce7b1a46405c2f74d29952e0b2454940bb8176021a691cfb31a1b2ea43ff4cff8ffa064c3fd45a7805a011c2d3437f95862be4164837e999f0f7420a4c5f960a0b245674c4f9eee2bf43eb8b6093270efc7f0458f858a22ec2c7899295530f740164a3b89be09dc4d587350e7126d618589b514e2359c72d831f15322aa45518c4f101e20945588aab183e376c1ec8a3a9553259455489b51cb62a646b3896506160f646548aab10322abc1d28c5f082132a680b8bf8936b25944da8a99103a333a4dac965136a2aa65588805199d26d64b28cff15461edc1858ca9152a26d45558819199d26d60d68d1f175226d41ee802d0a1e1d6432c8aa90f16336420c4aa987fe34324dac1ad1a3e2ea44da8a9b010a2a843d48aaf0f92104c20b8ef510020e4c554873d0efa2a9c54b86671e4a0b3c3428577153d347e15a86ec9a1b06b42098d0787b60f7473d802c99ff206c667c7a9155d25961858a931af235ec1958a71199e2a8c627880f104a03d45588aab12ca307c6ed8fb8954b2aa43828aa4939b137c66c89cc99df2edc3fe4ceb9f020c02665cccb1379333e549832b14e235ec6bc830b19522ac44028cc399862aba665c3a71e31330e3d38a9c996b1fac1ff909e89cf0ad42734ca9835a31861ec8c5f082d2fe660f806917f1317e1ec8c1f00d21ff431182970059313e551880f104a2ac45558c1f07b239cc3ac8093060530160d685890cb92fe6311802c97e7038418d8cdd19d636625f4c193008d2ea63118ba897931ffc3fe8fbf176f13f402340a38826106414a80a2975318940164a679a9623a23abc7550eae00b252fcf2d1bdd293e1678e4b1ae513de37b84f70df529360c9802c946f0cfc6474a3387be375248cc9191b69286e3338b6e940f0f9c1f2802c93bb18cc01649cd86ea09b40b180709383093c1bc49b78cd23692008c3dd07b600422cbc7031a16165c3f149af887212524d6ca8b0aca2d4a4c5c6211ce926266d68b55151a158c59745698ad22d0a4b6cea31685259e0c88dce92a30f44016408b832632d2044c1a51e2a104a043c08701160224016494d9ed60f4420a494b835a162421449478f422d1a4a2c99b0825250657d8b1315c227ac543491d8826105c440907e84cf099c05148418aca210248acaf3059e2b6219dc33b1b4103e60f68c530c3e177c07c8e94803f1624026801e91c739b458947f58f664012377c8cd17e6010236ac1d3000a00a416c81591b15061e58e8085161905960268da901ea33bc0c381648d3300d401b866513d91a1e1aa8c4e8d0b147c0ee466b80d23b2c31cc02d0c5b188c75342af8c0a0aba2f7c3eb00590dfe22d888d116e2c2416a837f05b21afc59d458f99e6223c32f8be887233eb45a042e3969a2c4480f8af884bb187c12e42658d763b5a016c0111d21004e16e82d902b209941c84011802200540098639005a26b47cf4041863a07e466440318afe3922016c0411bbe21fc52f86af12823b7400a801300220214527803b0f762564016851f1f26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x416a1a3c7a3068d0f9628f8dfe868f0f9470d83470b021e847798eb91d861ff43fd85f517520f6c35486b50cbe2cf235ac3db010a283c6bb87ed08b624444628d5b191630b2354c0850fda116c70d8b3d163e2cd46bb8a0f0cbe36944758ca7095a356c584835b1d1d0d1e1f2834705890f963fe87fb07ca2ea21a3c3470e8e35da2c0cfab19fe304c016443f834a00b21c8c3db1e310d1e1f18def195a1ff462e83490c4a2ea4311829d068d0cb62ba8581166a1e7419686d107d20fac0168ba91b520f6435485750b02161c3f6845b010a1e7c60083911aee1d1c6ae4391925a10fc7ef8b3d0d6a218c1c8862690c72dec7338b7c8da31e7c2ba86a91aee1fb42c0845b0b0e162c04286d1164e2de456f8a8508ba0b3c68b8907121a357437189eb0cd62c42368c581167a02142ba85810fda116c3548d770cbe2b5c16786d112221f5c59b46d18ab215d42c0858b0b0e1fb422d86d1132617d44968b1f19aa189a368c65f0b022b5c48686e3120e1aa46bb87ed0aea160422d858b010a0b3c4888d5d0fae19ac54089eb16191aa63548581175d1aa619683e707ca00b45d487fb0eb20f4c2c0904a865b15d42c085870b16383c19687fd1dca1ffc7df8ba90c460a741a386a88d6b208459646a98ffe17d465b434790c63d62196cf051c1e1fb42ba858108b6161c6bb832d0f462cf458f839f068e117459f8ed315750d1e35a86a91f510cb6196858116810cb67078581167e160459e8f050cce15d42c0858b0b0e383c1cf8f15068e083c6bb87ed0aea160422d858b0f461e7c7798e91161225cc19643478b0e162c0288581068e2a7436882b31a190d1e1a38a9c9e2b199c3f6845b0ab23c543d182c49e2b23a44758f5b132514fe0fc853f0d353c162ba85811669362e0fc8d8a9dcb3404686409389fa024a76acc7b1dad3a7e6808f2117521d6469fcd3f0ffd390e28f860701be150a57ec6491f6230c401649af88ce26ba561c61d1f611dae3108e9e8cfb13ec3b5403b807619f43ec8f17103a27ba146c697051a1a4a552c06d0a2a136c7214a17975232b24eec0c902591f6e23384391755192631889dc86a30af41a8444d9e8e31d21a8c5171e4508867108f468077285c3ec8f1713de201479f835104420aec15a8ba900763b9478a82a79e8e252201dc6491e0a1f6478b89ef100a0d4479f8a1704420a9c226879100762a9479c8ac30ad601143dd895f108a358c10b81d916f207e476a46498fb23c5c4f7880506a23cfc50b8221056a2ea415d85170fb6194c7a38f1484431f6478b89ef089a20141a88f3f142e1bfc6328649175200b40d282210cb61e3c36e87db8afe3c52110c7d91e2e27bc79f86ff142e20141a8844d0c92319401683dd1dc21e4401d8f391586021411087db19661df428b8afd1e0a0b247a58c3d8a3e15845dc4649a0d21d6c28b86dd0f0d11363ec8f1713de20141a8808504423cfc3ed8cb3142e1bfc15e8c3d07b641a472385150a2e17d430f864921063c1478e88f70d0e2bf42b0851f089a40747724c3d8dfe285c3ec8f1713de3cfc4028351057a319479c8ac3010a08843ed8cb3005a06941ee8d57082e3b94185833f089a0b1c61e85171e0a15ac3b487bb12b2244428f8f4b98ba3c7261ecf3915861f6450b82bd1e2e27bc79f86ff100a0d44632802d034a0f7420b833f089a0b1c1858ba9010a08843ed8cb3187a196c2ac87bb12b2244478a851f0ada3c727a2cc6500593ce63d78f149e6f1a9416381d905b222f445b8be5179e3cb667b87f117bd3c866808f1997521fea3bec1a50efa14544a64afd95fa1c1457c476997c61da2773c7871a561daa76acca9089930f634e8c3d0f2112be15d8f4686770ad43c343219e722daa01dcf191dce2a9425789ef063a11341908ed500760cec1ec8f2080773b547738aa5095e27bc18e844d06420c2c28387011e5a0f6479b84e700761d647708f3f97ce206c79cc70516dd3cde1ec81ad1e6b1ff45db8c1e9e5b3b9c25789ef1e4320141a84f1f8b12391278ecb510e0a2d32257c4af1e333b9c5528ac3065227bc78bc7a11e2b2cfc3828b3a9e0b2cac3828b269dcf2abc7738acd06523b044f74f0387aa0f5c0164eeb8eb21ff2773c7af16890c867758aaf16360cbc1908ee69dd72a947818eeb16213c0e5528705162a3bae197832113de1e8c5614ed59e063b947758aa495873b545614f03955e2a3c775c32706663b9e77989ee9dcb2a243828a849dc32ea440041899dc2062400b4ee1a11606240a94ccf834a333a76fcf2520d22ea2768c74f185d3afe5788d7716021e9c81b4ebd8ea61ff43fd86f509ea004275dc81d15d90cf66bb8b0115f63aec5828e5f160640dc499881d15da01a419e87fd0ff6188c008433d8eb20cf275dcd7716022014745401d8fce0072753c1e317f13a8e0d686869d2b187c7724e818e2621625f4c4f517d1343e68789289bbf158c22e851f11fa241c2a28c1901be11fa6bbc7a115e11a3e3cb868f05ed32ee28b8c4e994306b41a0841698ab00443ff4c4f8da633b21d3c62d074e21f66ef8c4e8c5b2c0c5118085141d0e9e62a862d160a0e9c4d38e808c5b32ec1d3cca10c5a2c146bb85cd20fa1fac4cd83a7096621f478e8f388c5b1b7c3164ca18dbe1c6c650879d16023a54582862d80d218b274ac80d15fd3286576871b15fe) (ReplayFast.packedGroup 6 0x215e50e89cf177d20865b2881d16191c2e40e89f4890b227c46987cb143a273c5b28ae71712369c09d813d1b1a1214385814e8ff320745aa47b7868e086c07f82c914e61edc1c8c3910ff91ede04287b7103a2c34585851f11c51ede04287898f122d921a3c0ff070e0b243db87c30ea61f2c46983468f87254c5c847b78436021407f825d11a6320c62d87cb070e0b241b087b70ff200ec5b08a15138e2dec3e187e3181a170c2e281db10b21ba46ae47f98ce2086a3e1cb910f860cac0d68a888f870b545c8832906260cac4b28ae315120f6434347b784361eac3388b3e868f1bdc1198d0506c9086e10d834716d61eac59c45198a322ce23a3c6c71ad5164e07f89cf143a097446984c71d6e08dc09c88568437316c1c387cb01fe02142e785bf0fc6206c4e78a1d0fb2401446c825d11a60b242c98b910e161d1c27187b70762131c75b8237027204ec10d47b78eb22004318878996aa1e245c447479f5e1ffc5c487fd0eb635bc3c48b548b27316c1c387cb01fe02142e785bf0fc61bfc40d87d9200a164c46c45198d8e0af43448d2b0f1e111c22285188dd3165466081bb1b850d1e04280ff068e173e5b2881b16b50d1e3e1866f01fe316c3e583870fb240141a3881b0b7e1f8c37f803b0b271d4c3fe88d30ea603fc7d78dd10b9d0d1e3ec80ff190631ec1c38b730ff20d1c0ed8c230f6e301c81a434798b60e1c3e587f90fc6170c2e289bb1412021412e889f059221641a38d3d0cc224442c98cc104721ba21a3c9bb18b60e1c3e587f90fc6170c2e2825d10b221cc42e88a710aa03fc5b98a090fb240143e188d319060b2436f87531ce6410c1898c0d05b6074c1a38cc11c621d1a3fcc7d901fe40143e18c8316e6370455182bd13762824337825d11a61f2c1c382c90dfe00ec38987110ea639cc6b5878b20861b4c6f1831316da1be460689b70466074c6c683688f8703fc46c47898a3e39b23a3ce6b122106f61318f950379173e3c487fa81ff1e846e6879f0e8e316c3e583870fb22d1c0c280ff0fc61bfc01d85cf07fa21dc3a9887f1efe011c27a86f48f131ff41d88193098e011c11984f50df11d7e71d8b528e8f1e840058746844729f411183271539088e1118c0c8e8f386c59e880b0fda1f2c16488070cbe244458483b919060e1c16482d516822e942ba8e990d7e2a7461182df061e0c9c05e8ad71b6e29f212eca4504ba1e84532425d80b2015403a807700ae01cc2c68a55148a1f2c164807700ea01cc02c805500ae201440e881b103229b42448a3d14a22984034867114ba1984488851f149209746e88edd18a519c603487571d963c622c7c65f14b116363d58a448b0f0ca4189832b145a28d451482bd07b232820dec6710379132626584c90fc5073e11c81ce8afb0ad40d69061082e336477d44ef80de01ac2f8442785ce07ae3d681ea87c3021480043dfa10600b21dbc79f0f4a3fa21a9c7b320010d264a38ab106522e7a15fc3850479092e2dd853283e3363c488413f907a21644438839083e04fa0d4c27502d601c2092c45d117a320c5f2828d1bbd048e0d2894c8237062c00b40ed86e60f841ef802c8177161c24f849d084e1d1a04ac6cf0a2e02ec4ad80bb0f421d7c2c386cf0f86145c04a8d210ca604940d181a91ada1e240168427130e1cd4227409581761e842c386cf0f861d7c1a483530a2e1e740c2879f20ce109c00587891e7a163408d81250aa6196c04a80910b6a3e5a05dc6cf0a2e161c3e1875f1c9e049432e84ef0f3e377432d84f90236048c3d0834906a61e740c2800b1e7a3cbc2c685f100d6058c15f81f11ca602542338621017600b42be8f4901da092a04ac5f5077218ec04680951f2e2c7439e83b689df01bc26f82be876f0edc2c784ee8ebf145c3678587009e1e2424f8427154a1d1e3cf87a1089d037e06f80db177d1d165c58b990e7e2e4a3a1c6a117191b4636880a50b6616dc27a802c8da305345fa46c381ea1dac6d58e830d6b187401646018d5e0bc4668427187b20d040d68ca1082609c4675435786ae3cc21f5c3330ad6011460e41878bee18040c343578fb23d040c28bb2868f03140028cbe865b11742b18d68852f2b044148ab6830b1e7c0c242258c3e153c1128f54835f1d143a141858f4606bc75c83470f423b0c0c285f517521fe43af875b052e412c748832d082e0d6465b432d868e2ea43af875b0bea3ae43d081af1d2206b465b41858fda3ae43d0845b1d863bcc0d78347065a1ffc151818506ae00b43ae84f1073e32cc01d86530b762d044108b091cc2307c6bb82c5070e253a1abc08f13b106161a382a3065a1d6443b8d07005a0e7c659803b030a0fac1f38657058a3cec2dd894e835f0d5c1a381af17521d6c355c7a10d690d5e1a381af17521d7c659839f0eb63ae470d832d0fda0d5c3d0879d1de63a4422d8701167a2a743528dcb15ad06be1a381af065a0d5c04287a10f3a1ffc0348c4b054600b428585b50ca63c940d5804f0be2136c24b41af9d720d1c19687ed0ffe0a8c3d087a308b61b0c72483e307ce3b0c1cf802d0a161d640d78c8b1baa208458986ab15a51b0e368839f1de635dc16487ed1d721e8422d87a3068e1ffc151832d1d8632cc01d8f3b111a25a43f185bb1612195c3298821030a142c28b86c28da31e841a387530d6b412c76146a98546)) (q (ReplayFast.packedGroup 6 0x198c4888c450a4218545aa4241955a0af450e81cd0dfe35ac1a8805104563abc0b881bd0e2222fa0dec025107a21640de8887107224442928140847b201434e8127004a03fc12e88d318b631ec3e58387059228740408b6504822ab436386d316fe2cbc5c481db03a626dc32f8911188633046c688a510b208f42e28cbc848303fc09380ef9686076445f403181fe316c3e5838709c600c440280ef0fc609040408b64848303fc50e8127004a097446987cb070e0b242e285c303aa0d9c6e182591b2507562e185c501fe2874093825d0f960b242ca813d03aa2ab43638b7f1712076c72b41d5943a00940ea81f1936e2e22077c50f0062201407f8a1d09c6023c3ee808116ca03bc09c81f10e2226845bf40ef824e009412e890f11a61f2c1c382c906ce370c3f983c3078206ec077859e83e3049c13186ff01fe2874012821b04ba364c2c98b910e2a1d5c0ec878b057a2ab2018c80501fe2d0c07f8a8d0a1e049c0e6825d11a6320c62d87cb070e0b240f88ae71a320efc1888133098e06ec12c803104822dfc4f98aad057a30a43c7878d0dfe1d543f18b910b7616c42424031951a17d430b84f90c3a34b45b28b55057a147c556804f17e600c44c441f18a1e07340f88aad03b22dfc120861709fa18745b2878516aa147c3db42418a1e0a1469586890576111c7a38ab500e107c628782bd067e08c4696878d00a21d545618ee30f122e42093c0d301fe320c3e583870fb20b2416a836118460b7c18580bd0b2e308480081f10482049c5468311064e2b9c5a18aad057a1b1c37b8d2b1a5a143c142c7290e6a3d1c55a41278482034c07f82c90f960e1c6418c2305be02f42cb81f10fb24004610830b035a0a145568127061e2b9c27380f1005a2d0c28785831c463c9402984f9088a1b1424a42858fb2034c07f9001184206b412082c90f960e1c6418c2305be02f42cb81f106160af43638687066a0a14016874d054608a43418786850b06b443886868483034c07f82c90f960e1c6418c2305be02f42cb81f1173e1f648008c21061609744698c7b05aa0d841208ae71a320c3c188815701562ab454682bd035a105c470828510e3063c33d8f84850b2a340d682bd082e41845bf802d0e9a0a8c6358a8d1d662cbc5bf80bd00462d0c2c180c510e60a1434e867718863a02142c2290f0e20ac66c801b050a14ca120c2c90f9603fc06983871906308c16f80bd0b2e07c45bf87d9200230841858c5b18f609045568327151a06b4273812701e200b4287891d10e21a742dd8e390fc62e4437f87571c42233a093c12702561624029491d81fe034c64182c9070e0b7c05e87d9200230843e58c230b2e07c45bf8241155a0c9c546830b0a1e0cd415d8871119f3d1c5a14871835a197433dc58316850cd60d6887f20c1090606980ff05921f2c1c38c8318460b7c05e859703e21f64800863d1842008c185825d11a6316c63d82d506c20af419a8a8d01862d0c12086f70a1e34ac3c686ff12b61d5463587e30cf60ec45c889110992131c75b82350b2a171a37bc2bd1e06105c4ad81a506a200b402882b284830af463d869d010238e45b28b891722301c32f86ff122219e428f842f16aa15b43b585330eae3d1c3c586f70a1e0904016433581fe034c6108597041e0ba416487cb070e320c61182df017a07c41fa87d92002234c08087d5066a0ec44678eb710e2055c05580c483e31f648008c2106160b54194832b100a259482e8a91057a36dc3ea81ad20c23c0c43f80810d8e36140f88b8290ff143c695878d1a5a3364758486385aa0ca44b2831315ba2b4c7518a748fab0af4650459781a603fc7d1421b81a603fc3ec876d1fd1034e07f87d9033e3cc40cf821b010a03fc44f88d318b61f2c1c382c90c5e2d945cb8b890cd62e443c4859701a63172374c61f0faa1ba2317c21b10c618bc1c880690eba00b2374cecd00d200b2317c19f0dd218ba431c19f0dd21f64765884c8dd3086c0cf87d905aa0d8440c86e906160ca4189832b15562b9454583d9035a328448e841311ee0adc0ca83ad175200b477087f982de13c432c46e9810a067c1c38c5b10322d8c4e5825d11a6320c3e587d9059230343fc87e30b861714374885904b20da42ca8e6d0bfd1ba60cf808516c62d044e58a190592234c3e586e9122219843d58b7c8ff3067c40c86df0fb21c041a3c7ab168107b668f8ba8833f086c04280ff18b61f2c1c383470dfe1f8c2dd819f10fe254c410851f03da1fe443141ed94e615b43ba81ec8e171c2c50e49538436254c6ed8ba892b710447e6816692a7316c1c387cb068e1bfc3f185bb04361fec471ce4711c521fe0cf8c5b070e1f2c1a386ff0fc616ec10d87ed01fe116c5a1861f103a2c24723887f11c71d6421f8eb090ff086c3f6819f14e6116a0cfc7cb05920d1c43f8911103a0d8407f821b18b60e1c37f87e3033e0e44471494f8cbe2d32471cb130cce197c3e18719162121fe1b082c901fe086c62d83870f961bfc3f1819f010a29cc3dbcb890f122e4448887190cbe2dfa0cfc5bb010a1d4c3ac875b0eea2ea40168659033e1cd46ae43478436021407f82c9068e1edc43f87890eb22d0c62986a918b921fe3db87590eb600b41a3821b010a03fc164881d10fe1aa41ee8b13161239b4629886290ff1edc10d875b1a19218e410851f1615) (q (ReplayFast.packedGroup 6 0x3a8c0588f7d074a29a40cf880514d9067e28a8d1f07ba2ea4016865909be357a0afca61103207520a0c30b03be28a41958331146228f40af8a61013628b40cf8a6d07b20504149872c82bf32a43d4815e84571b1c63441df8616077c5188325147a06b404d8a2d04b2298415e8ea320c2161c7818a6d0a1e2014534899b0e56332c65a865883bf077c51e81ad0456298412cc80d18c229b2115c1df147a026c5168c9f19520e940af421b856e080c776409b8136087c53281578456055a0cfc80d14c104a64148a508137026c067c22b14d1026e12c8a6114da01cc03a805700ee015402c89c3043e2994357881d103628f4528809b14620ca409487bb04ba033c5144129813628c410f8a651036294440e8a3d04b22984536807300ea015c03b805500b2270c357895f108a086c6548a34819f087c532809b14620ca440d8a51103a28f412c8a6114da01cc03a805700ee015402c89c30d5e276c4c780cf068228d40fc82c70436226c44c819f18122f3c51c866505e60f4c1e58c5d11be292424085390d2d033e2ac821f14ca206c528881d147a06b412c8a6114da083c68f8ba91f323c9452080530a1e1584097812901e6292204dc21f14ca206c528881d147a09645308a6d00e601d402b807700aa01644e186af0136025c6548a35063a07e410b884512be1eec12e8a29069a033a12eca650ad615945208a49148a145c629861f1f62305472381830251033e10f8a65041e29b412c8a61103a28f440d8a51195228d418e807300ea015c03b805500b2270c357809b03f2025c10b884512be1eec2ac81ad1a3e2ea47cc8a4100a6033c0984259843e299409bc13704571e9c522421f8f42291210dc07300ea015c03b805500b2270c04d8097061e35220f8c6bb0f75077e40e81d58f5229a2067c56b019d06f62ed84430a6506ee440818882bf29b40abc80514d105061d28137903229a2067ca45019e28a2093cba117b626ca07fc7431705034e0d2864f1ac902c61a6906081570adc038403181a600c464180ff173e02ac5588dc1026d02ae06980ff016202ac61040b181a603fc7f540ab81a6086c0188b9b057a02c407f8b9f024e097446987cb05920b54055830b0656417454887d51e060ec419a84c71d6e02040dd825916d204f40a040ab81a600c405581378a5a2e0a055c0d300620e1c3e58c7b18b6049c0e680ff173e086c5cd8c8305920b6c0af8b33026e02ac05e82bd016209740ed81d30d7205040ab8a91035a0d54751833504520ec43a68f0303e6063c575812b05e61564517415785921f2c12e80ff01a6049c018821b173602c40e98c83070e0b6c09b80ab03b6050463d8c5b039a2e7c0af8b330d720af401281010ad601443dd82310456255c19f81f3179e2bac33282f301ba0eec0ab415f817a0d4437f87e30b762d1c3d5857f170614cc2178f63171904de641838705920b6c05e80b101a6086c0188b9b01fe2e7c093825d11a6316c63d87cb06ce370c1d881bb051209647518a911c622d1c0a0813706a21eac2bf86ff17061f8c5c685bb1ec610bc299413787623a8c54882bd004a073459980510ad608c4115833f15d60ef409b815783e6289435c87bb12be2f945c6811f192105061078a25004a31ec34e80810d8e1b4c5b48b8316662e3441889b718862f4209bc7ab170503be2bf8e448163034c10d8031173603fc4698c830f960e1c3ec82c91842400415e80b105b632940ab8a9102be0d9a058c0d3043600c45cd80ff18420af43ec9001173e234c16a830b0656417454887d507623c0c75b8335027202045b4403181a603fc6108127004a073410d80d301fe234c3e587d905920b541b08031100a2e5c80081ad01de2ab415e83550d0e41841d88fcd098e3adc0dd825901622dfc0ef86c711220cd41148d430e9a064c09b8141027a2d945a185c9129105060d68687057a0d543638229066a1d340b88883143a20cc0f88140826f28740aa813702721cd44198b650d12106c22485c91e5502c646980ff04362e5c0d68aad0d0e0ec475b813306aa0af48308127039a1f6416a8361016206f40aa8139075a2d9413c8081066a08a43c3867b1e061d343548f850326361c6228a528163234c1d88eb701fe1f2c16480b11b8d06f609388d301fe086c5cb81ad155a1a1c1d884c704b206ec75b80d3143a097462d87cb070e0b241b081d5043e05c40c981bd0fc616ec4a48b42837b1c440de421f835a2ab4343829f06aa0af450e874d07e60cd45c482ff0102087c418812f19e224442c183b883ab03fc5568355024e073410d8b97057a287412e8c5b18f61f2c1c382c91d6608a4597869d01022e245b288310276075462181bd0fc503be07f8127100a03ba120c50f1e4908f6310802c8063034c07f87d91fd203fc3ec8ffd024e03fc40280ef01fe2014546823d00621f6416a8361155a098c57383110481098e19f86f68483201407f8a8d19060e1c1648b431c6222e450e823d006218f4093802504ba234c62d87cb15ce34641df84c70376096412087e304c621642e38893107216540ef86631221098e62d83870f960b2412e80ff024e00c411e880519062a3445c8e311686234c5738d19077e131c0dd825904821f8c09982d506c2170c5b28263110a22940a0807d02f6236c70e8cf312f21bbc5c44263943a0094449883903be) (ReplayFast.packedGroup 6 0x96c2bd834d052211a4245812f026203cc065802d00e20ab420c42918f52096c2bd834d0f6640047ec854f1a3e1922133c7a90f660f8212ec0c709a604aa12dc7a9016108f6042834d07262f1c1e982f9110210440d082bb02a6005c0638426842f0a4413341d1966e17dc59c40b1842e021412d825d0f5e0ee401e834d05be07440d6858903da0be40588933059e244411e8f7d074214447928c050c46336426883ab082e3a3437a884d0cce17fa11ec0850146297c11e841309de26445d4865685f30e4c6e941d18f5e00f4238904f05f21eb44d8903500aa00cc1398be70d76257c5f2865f03f207dc34b873d08be074429e8a43206d0be63d98ba3007a0be216fc25b0f5e00f43d9895905be2e8c17cc7bb206a1abc139c273155d0b7e1a682170f5e07b422c429f90322d0204fc7b30f76027c55581f116f909ce40d8aa2842f085c131c7b32005085e3d482170a2230142ed9074842f16247be87af04c606b401e834d2082145c72282170be21eb4065827284c71ecc1318f990f523fa2139c2e7025631cc7e7837884c70d343d986170c3600b413187a9109d098e2c481ad0a2e15f4722425d869a1ea4574825d2085096e12d831d04c61ea4821426384b60c743d48ae9069a09720f6c1ad03d909760d6880510322bac57281ed83da3e6212dc03d136908f620c82730145085e2c481ad1c8a3c942be841301ee2ea447081930c75077e37f84a10df1055e0d6834d0cae077c602861d0a2200b47be903e8217187c32b40f78a2e3c942be807b8c3a08f203cc1ad1e3d00e6723802c806f32a413840338066284201ac7fd0ff6409c32440339bae287407b8a01006e00e40ab8a2504ba1db416f89e106620fd41318a150cce042c14f89ed006627941aa82bd006a23245f2869b0d2e1cf434e86ad0d4235ac3c6892b13f22834392850d0022059a01ac9ed01ee280401b80350d320bdc4f482cf04b227c2019c07b006e00cc03c80350d5e3f0449a88490dc6085c10a825b055222ac46e82f905ee0b3c1e5429f86820f646d0410b81ee280408589e5063a0ca44f68a6f13d1042e07b8a01053e27b4189810b13d10a7e07a829f183d0cc64fa8a1d078627d416f89e1143a097407b8a0102ae289401b80350072187c7148e9f13da27c41d9891b0e1623245108be507750b7e50e825d02ae289419889f51052282474f83e713e227b41d982de87cf28740ab8a251a46097216fca1d066227d416f83c39052282216fc035143a055c512825d05be00dc17c88c917ca0cc407b8a010072187c74f870b14420eee3fd89a70e7a2854333869a866303dc5008157144a097419883bb0783376c32443bb82ae1ffc51243a58c62174a198c25d01ee28040ab8a251ba20042131c75304c50b7e080831f06560cc419989ed13d227d44f2828599520ce212ec157144a03dc5008a19050a278441389f504ba1a9c07b8a01006a00e41d883d900220f4c4f68ecd13e20c7c50a82cf1ea50a7e7418648850b28640ab8a2501ee28044128a090c3e20644138a2113ea382c4fe42639d9a00443fe425d904a3174504425987263984340864883bf18847b6415784ba27f207bcdd7143a03dc3508157141903de0ef8a050a3e00dc01a803901ee287412c854912122f94648879f1419096630285f7128e061450440f793fa03dc504881b04b103de07b8a2504bb201412c40f781ee09663d38a2081ef1ecc0ef8a050a3e20643858a1904ba27e40ea825913ca27842b2833301ed097640c8a190f661c2c0ef8a050a3e15843f486670ce2285212cc1ad0b063e6428b80ef17523b7c7a3821f87b618a20efc1df14421e9c4fe41df9b9a287404288051449055e3d589fc82171ebc4fe40f78f76338470440b1874e026650787d716cd025e7ee8b3480ef1e7410e40758da635aa039c1850fb239843ff87fb06ae0f9c3ac85a680ab015410f8a6480b30a8405a405580aa291202bc1ad06aa3a8c8328d1f10fe2aa202ac7ab00aa298440c810a80ab0264520805700b201cc03a807700aa295435c8097146a02c407b8a510f4e29a44028a6d09123a7c3e48a39059e163c61e8a490ada03dc528880514da207451e861f1896153a09bc50f1a5a194a07bc81b0215026e2ed8e2481330264528809b026e298204dc15714da026c51686d30a2e33b45d481d5147a207453480f714890756369851719da2ea463e8351057a1d6401681a5199e336432c4141857a05020afc04d06aa06b44a58dcf0322063c15382b71aad055e04d8a2d101e2044402880d14a228f45348a61003b00741a8414186aa3aca067c3551c3d025e0678097147a20444138a6d1a462982085c7a714d1033e5288097105228f204cc81b019d025e2c6805700b201cc03a807700aa295404b815714d9025e04b8a5101363a9c51640978162050404b8eb514b1025e0a080b1012e02644ab8961079231bc0af80d7021628a407a8a491d4a203c244415f813628b419f880f18a229b20a0c09b145a15742b38a491482291481180f51eba305c6d584f91e0504a630e8ec48163050451e80b1025105060588a510282209453041418162294404d8a2d057a0504518832b062628a451a880f14da307c1ec8ddb0ffa355c3248bb6828302c452887a9103629a2058c30b013628b40a08a3506260c7c18c8a31145228f40d6815f057a)))) (q (q (ReplayFast.packedGroup 6 0x22dc8008b6d010a197c0f4400d8f6614244fd834f0aba27fc5d1800d058e41bc56e87a701274014800834107b2307c64780930ff9003603787b30a1227ec1a7855d174600343d58b6b03b21ed405e832905ba22f445b8925179e09d45b7828f15ba1e9c802849b200109d603787b30a1227ec5d18ed704e90a3e17481d9041e2db46f9865f181614e417b400d8f660d3c2ae8ba3175a1564299844516d6360c03787b30a1227ec1a7855d17462eb42ac85330886083c4ff8321058e41bc56e828f06821e9c7b583cd200232340428ca3110206246ac800c864301bc3d9850913f60d3c2ae8ba3175a1564299844516d610bc0ec86bb0cf2247c3d38441200238f404281e9911a147c5ad406f8f660d3c2ae89ff17462eb42ac8aa303d201bc2218071019a09a414742f98a3e051c488406f869e15742ac8bad0f662e8c551806f13fe01340f48533019a01c417c808181023f6217cc6d30a26127a13ac7a7088109a61aa840684370bdc29c8c9083d30d3c2ae8aa3010211045d687b313fe07a43d98b6d05f20ae4836900106aa350c6138275002210420f4caa30f6631fa040c7b30f4e2e8a037c7b313fe2e8c03783550f4e1fd2037c7b313fe2eb40268ba30ab217bc03785e500e2110c26b8c7f093d01be2988559175a1ecc5d189ff0bde0adc0f4821b01021e9c037421b809a24640488259016907a61a7855d0a622eb43d989ff0da607a45b5804d0c2209dc13481cd028207140f983f50ab22e8c2f7850913f62db432f86a10f4e11040378321085e10e42978679043604b448f8add1b0e218c06b84aa86432db45b5804d17563a5c229846f192224b463d8c0717aa0c82298c559175a1ecc5d189ff0bde01342988e648c231b4c15c82308bdf03340b489388a131ecc3d78ba2869f1ecc5d187a7209d0a56221807084370d140968e6504363952089c04d068a09640168205045e0ac414a81131cc909be0788bb484b301341a2825900e23a5c21c826f040639544ee426f845a09bc11742598886142424f4115869e06145e38e6104b2045452145d393e630ec76b45c78cbe17061878f3682471e2c2878515024600b20ddc343191e0f340dd8fa68b631e8459b408d8ffa2fa437a40478122023402345a7862a225c0ff45a589ce00b2157c45d055d165e11b82350929165647984c4841b2a042fb8a828307060c181401b811e0234236801b0419121e0c98efe80df01bc2434593847211222c7c3e90bdd03e62b680f88b1b2a142b28b4c8b0f2e44563831315c515f606a85b68ac70f644004551821e223229ecb7316aa3fbc2fb808516c914b62d285a1086e170413342439af22ab41218ae68a37255c1e4895f17ca36ec2a2450392822d3a0bac175167913464a78b4e894f202c4a3449986a6097218dca9d14fa2cd458f86b108ba07e407085630636345c728890d0f2e339209fcf6b0821015602a8856806700cc02a813e824b0154019812481bf00cc02a80de835f00cc02a81ae892b015401984a6833300cc02a819886ff00cc02a837e891f015436a411f8066015408f41f7806601540fb448b80aa00cc24c401380aa004a244c03300aa184a242c05500663492241c0551e21039e02a80e6890300cc3e0447f80aa36c222fc033091d116602a80330c21113e02a803308fd112601980551b19111e0198e6a886f00cc660442780aa00cc3ca440180aa39321f3c03300aa1d021f0c055006636ca1e5c03300aa140a1e1c0550066364a004c03300110eee0198834875701540198d9c874300cc02a8d9e86b700cc41c4353806620ca198c03300aa2ef218ac03300aa219203fc055006601fa172c03300aa20fa16fc05510790a4602a885c80bb015402e426780aa2162131c055106d097602a885484b701546d141eb8066015463c419780aa2f020c3cb0f030e2c2a0abc807128d02561ad89c50129016e358805a822304445c4411d8ea63b3c31c8ee0822b06345db411196022c64556831515cd043e0cb8b0081e71b4c24a40a3869a096c07980f70f521ecc05180851fd1028e12d80f30f66028a07bc1ad0af603dc72240a38f5206b42bd87af007a0d340ab84ef01ee3fa40518c150a223df204cc0990c5903ce0798f7d04b61ea4133857b069a1ecc17282ad05f2043c0988111080200b47d99000821f15ec2898111005a043c15a81150aa615442458ce90c6d04463d98ec72001043e3d9802d1a3e4002079c2670f52096c2bd834d0f6607ac173810f08d203cc08e81110aa20be412e8633200109760168d1f0c6d03ce3d98fd901e6154409781a10c6e00b415a848281e71ecc079854d005a391c800410f869a07ac173829104b61ea42bd803d0f66043c2a785530222098c12e84130416072c14d86492001098e21b8497099a10b20f5c29100de00f40f581c7038a098c3d4825b06a60b7c32442f98f663f6216fc7b313ee3f62156c1a101e604aa131c25b0f5215ec3d982630a9e30c4234802d1c8e3f6201ccdd100710a4612d829104c60d3416f864907b60be40d38071055a104217cc64907b60d3420942df8af61ebc01e834d0a9e30c4620855108d200b43d68e4707b6113c28d849f022a103c1568e8d10050a4612d857b007a1ecc14881a104c60be42a782df08d200e217cc1a700e20d3432482ad09050b7e3d686d8821f0b9c08785528523) (ReplayFast.packedGroup 6 0x2da2289c7af166d13d628d87ba84df1c44131411389de044c18585b116ca2064402882116c62da46548adb063e0c745408aa1035a3a8c15e8c9f033f067c7be411389ea2afa037c58500de09bc08942598b0a1b4c12c426f834209ba284c5830d8513d627785b116ca0cac540831315b60ca45508325161a06b42d88b65100a23dc5fc8b6889df16c42e744e385a22da2200c0e30801137e3568b5e89ab1ffc600858e89a71e945b344cf96ba02145c144ab849a00b2253c21d093710e457344798d5a250a228c6611879110632f8c3c88732074569442d8cbe324414685a6851f1c641474407843a2b9c1ffc81915d10ebe3d38109843a410c57340db859a036c05f8108871310c433a421d8f422b5a0efc7d3075d058e10e838b07122e445c48faf0eba01dc0ef865f16fe1c6437a84f502c5077e0428b9d1ae22d941c58faf07122e447668b550a3e0f6429e875d07a62c0408783b107ba1f5c3cd88e9111e235c485896f06ca16743f1823303bd0f761c38acb07571ebc5a14389810a2d941c583d316021f5c1ec810f1f5e138c1d88b73139e08746e88b550a7a147c6cb8b430f4e2e746b883dd122624ec1d58df103d616742cf83890fbe1b9c251813b04ba01fc3a58b8887bb02145b2851f07a62c043eb83d9021e223a10ec21d1fb10ebe44783aa871708748024357936210da085c577035a042a07ac0f51d850d3e1ed83dd005a0ffc66c8d5e85170b1c145433991823032190c5170afe41a45d4844d0cb60aec0d28f4484b30964454802c85bf0d5469c42d3857a4192152c7a11611082e3d080ba81eb061425340bb830a33ec4a3402b8b16002c0298359005606b4097820b032203d405d86b4815302a417a420b8262195c32d84ef02da3a220e5c1a301e204ba07ac58b08e606b41ac812f01ea072c7948191082e1e0c79241cb86b206b42d283ae81eb162c0d68359025e00ac047850f075e3c9432e84f509f211440b6842d14a6395205dc1ad01ea0ad483084170ae205ac105829b0396006426940958d9e145c04a84d51de20a94027861d0c4202ec6e241bb83760b4a152c6cf0a2e3bc415284f9099d02ee05d802d09ba261a0ddc343079a06ec1818301072e06247a48a3304110b4e1a183cd03760c0c1808395072e06241bd829911a1055e0c2815685a334046e886491a7d0a3e3a9803484eb1ffc7868cee84e71f641ab42698952128c11a8498841b2f940fbc453192507464518330814f05840c440738fb217d404980a7030e0d5c3df882310ee01cc5b78d7707023b6c3338b6f010a2d6c2fa87a10f461e7c3fd847920de00ec39e8936814f024c0538dcd1ae9029e2fa80a70ebe2d3c0b1c7ff0ff61d6400840a7812602143d081d081271f642fa853d11b22ffc8029001001a206c0428b5b1c7a024c10685f5183e410c0428b5b0a3e391c006903502c6029c189831d158226d405887ad057a2c946c481e908ba197c016875910020f4c81b82cf05f204b6533892d05da3242053c5f51c8e058c81a8c1f208602145ad86030c0e147c4dd87bb12be2f940fb8ef5014e04b45b7851b05a60b44697840083ef0ec41e98147059e40da0f4c3dd1aad058e81a86af02c609cc008802d057a355a0b1d0350d3a21a43578c27057a09ca0a3c95912ae26dc5e78482825b17d460f90431c8e200405390350e7a1d64488802d118a24b40d0868704e60c7429f40938a3e206c0a387d90126410c1ec85631cc23bd4053873d206e40d45b7812d158241bc317878106560e1c3008959116e0b641398eb5039a0af419f8b6b12b61462096c101067239bc13981f30d5e0ccc44e87ba812704044dd831f01260b3c163903715822f1c1e983931a6a200481a8c9f0e7a09cc08dc6af03ee1eea049c0e1063e024c05383b117c2232c37188eb12c615143dd868b16d9029e77a8a1b2069024e070831f1222299c462895905ee1eec346903481030324269812c80df0334134400d801a1ecc040400d8f662e8c3d3800c80131e5c16582cd0cf2002477c400d80de1ecc28489fb069e15745d68ba313fe00343d584710882024c80290011d7a2db2049ce3d16d61db44dd81010f66024c5b7400d8f662e8c0068bad0872029c3d587a71ca640148008ecb0ea61fec7bf8d450059029e3b6806f0f6614244fd834f0aba26ec4ff8101175a11c439a89ab13462dac5b784411c7a024e0498274801b1db403787b30a1227ec1a7855d137627fc0808bad08e22e8c006811b051e110416f8e3d014e1cd44d58b6b04ea2dba053ce3d051e137c66c86ff0b760ca40358163014e2bdc1c387e312de22ec4f981e8814f1eac5b587391382029a16fc7b31746003408d828f0a1227ec1a7855d13fe024e163906f01262b72147c5e71345046e3d9850913f60d3c2ae8ba302360b1c8378add0f4e1ecc04989fe82371db403787b30a1227ec1a7855d137627fc0808bad08e22e8c08d8b6f0f4e110471e81e904eb1984132891f12522234460852304e9046e3d98ba30f4e003403787b30a1227ec1a7855d13fe2e8c5d684410236029c0f4c7ab16d5029e0538e3d0eda26ec080847103d209d60ec86bb06520b7416c8159071a0e2c062886f10ea111c458885105be00843888e05191219da08dce3d06521eac5b581d903d20b644f9837d15ee27046a38d4f02c616ac08d41e98f66)) (q (ReplayFast.packedGroup 6 0x42541f18f58808f01ac05382d11d3e0f8c184816104120a840238f8682c30f8c1bd808500d2063465640a780163a7c04cca37200901ae1f1808500d6029c1b9406b81320f8c042806b053a18fa035c4ed04a601ac0c4409987c602140b08249013105867e880688133285c65681910c922edc31f406986e605841bd4015802a2a4c0429008802b002c00a8f3d01321d4c6dc80690016005479e80990ea63cc2034c0691fb106ce7b5837482e7002c8024099802a05cc04c87fd1e790616770818180163f6204cc00b002a02648058f3c82e7005404c8f3d00163c845259004802b02145118015029a060406a824f02e61bf425b8a6b0de212e42988d0907e105ce0058085144605cc00a4181810a288c00a814d030a002c04290011fd21b6c3ab8180830b002c0428a23002a05242d481b713563fa200ac085144606140d98c47097600520d9c00b010a061425d8de70b6d06160058085144606141bc82471bce1b420c2c00b010a288c0c28c39001602147b584b32002300c2e5857c830b002c0428a23030a12e4379837b0a6230e20c2c5b90016021451181851c5e379c2be4185848e0de413c86fa802b417c27e8247036609e41bb8e7d054600520b9c14d0eae3fa20b4c75b0059055e30f833f057a0f6464b8e47074a10fa07ac04d0da60d1404285170b122ea40e5865b0ca6127c0b484db04b217c206ec00b139e2c045c8813d027202b205dc00b163229e47bc85651d6902561678e4b148d002e3d1800a80572b242e98b8e80173734015863d0f422aec00580f50f3a3b0404a881f00722d0204ac7a11d822dc4015400b801635dc1648b3d012a11c418783b9166a366c6bf8ca7120e24443cf8174805702ec15285711d861f642ba80f5012a11c43d0815716821e7c74c802b0d7a03720abc1571d85037653e800b1aee3b0c55d803111360e1c16480f5022602541fa830f16821e7c74c817516762a7411186bf008a0c9c45b821513be22340fa8dd906ae037205dc2a50f3a3bcc2b88113030a251c05d86050a3e002c6bb8ec30062241c04a847101ea117403085590a92035c3d084ad035a0d64097879f00a619440f040958f422c7c07a8095030a05cc10e834306030f6413ac2750ffe0c6c18082a10c9105ce04a87a102e61b3c0c28fd482e703d40c283e7073e1e7401c817287cf03d41ac8d50873f1fb422d87a3030a3b0c2af800b1aee01cc59a8a7d15760e7c66e40958f3e1e8407a8c350f3a02542c543e1877a065a1cfc031120d0c3e0058d770f661f5c3e8830e86371fec6098648861f044c04284988423117428f88668417021408941bb8a5a16f42d041158dce165c372400b822a002c05dc7a11669002e18d800b0f422a72005c5711de606ec10e830f041603d4163811501760e7c0fc87a100160ee40898b3f2026244470388c5163e271410842a58f422ce2105c20b0f3a3b0407a83e11ff503d607a82a4863703d41f382a484173b0c105831b07cf1e84025431b8f420f9c7618ef3041606ec10e82c7022a02ec1cf800b07722cf418d8dad0f3e02521f3cef31d86082c0c281bb043a0b1c08a80bb073e1e84239800b00960ee48098493167a2a7434e8c56838f071c359403f807e297a1f0c11501760f4c5e440f587ea03d41fe41d183a208ea08ac3e10f3e1e8459e8a9d16761a9408a879d1d820b444a383e1017606ec10e87a1167e2cf454e88cd0f4624b476a8aba822b1aac3ce83e10f3e06ec10e83611d821e845a08daf167a2a7459d811507ce2aea1f0c7a1009614fc0258b091672306c1688817128d040e0e980ac81bb22bc70240bb8f3e169476187a101ba012c05d40dd8f422cf42d28ec30f4206144a38cfb0b4a3b0c3ce8185128e1e840f08b3b153a1a940dd862b136208743d18095157600ac35f8b1f058e0c3c2e38a7d071e0e3402281031bf624c444c80dd18120f8405045a58f4206ec10e83610f3a3b041fe804b153a15c43cf8b3b0f462aec1f38b4114962e922b8c7a116790ff63ce8ec10f420ff22a1c51f17f6150a2a2cdb9140506ee3d0879d1d8215142b8800b0375162e5d28ec08ae31e74760804b0a8b0ff429fc0f5161114a6164813b111e3fca28dcd77160112664a38b9e815b12a42518498815302b405445198d1e1512277c2cd06b5138e4ab8bcf0a520baa1e0c39907a639843fe8bb7031a2fba089c4e3022613ba01cc3c11d0e00e20b0c161002d134e31c87fe8227044c2d8853f09a5113e03f8ea9089d029e053837a8a271e9c1dc44d390422d9a089c1130b622d945b1881909c5044e28d81130a26134c5b345138eea1ddc39589a31336178c0d584150cb20a8c0c984fd0059134e28d81130eee16c45b2880516d21d6c3ac8ba9005a238c66c8cce822714fc5b385b116ca044c591880516d20c8459b411389a6044c271c53f16cd137e6988fa4822716c45b28b5d0d72146428d87530225134e2d88b6509be138c269422b857a08aa06ccd9911b603640cb44e38ae2044e5b08b5f0226146c2d88b6509c61eec402856116d22d2430f875918a9138e28d873d0b622d942898abf12b2257c0188be515ea250c5a4880509c515c628d85b116ca1e943a9851916cd157678987eb156a268a055c99b128a10440d580aa8a3716c45b2839116d2146c29fc7a7166d14c61e789508a3720145b34519900a) (q (ReplayFast.packedGroup 6 0xcac53c80631af60c3418587b90d92296c6d48085022638a42c08b15017221f472f851316161cf433382c91cb207745e5888b11d2114c583891f17ca23ac026858917b207cc03583e91c560c1c2fa80d71af901ae58b802d0586142c36684971f362c42031c297064a2c4c14b8325161e0c340318b070ace0e041d79017010a044c03584d50c922c542fa8b0b0fa6199c22e851f0606219c5db82c90c7e2bb2078c06b008d018e6bd80630da60eba031cd7b061a0a5c192832b14f2018c102816501e23b7417f83811dd60eba0b2c297064a35ec1958a79009a0c2c0b2808f08e637e20b2cd7b061a018c10282970606295a031c297064a0cac53c830b061a35ec18283af1152013411681cd02ca00340788edd0a1a061c4838c7b00c62c44350865f0cee0e0437f87590f09018e02681e51caa11940314187830e2c2c22084738b0a2c22181c30d064a0cac53c80f1011e0c2c1c0858f0605110602686d3032212740478453109637e221fcab7103a10ea07ac6d3115203d221dcacd04120c9458d400b801636420b1c00b02c50e2e005838a881b002c2c3430d80160c32121c00b04850ff6005853c80ab002c02a43fb80161f0a1f8c00b10290fbe0058df482f7002c0bd43e7801617721f1c00b13110f76005896c8773002c2b4439b80160e6a1d7c00b08190eae00589ee874b002c7d743a38016204a1cfc00b1e610e0600589c886f3002c2cc436f80163fa21aec00b208d0d660059000868b002c774434380162f1218bc00b1fcd0c3e0058de085f3002c7fe42ef8016156a171c00b11b10a960058c388533002c700428f80162ab212cc00b16e5095e0058b18849f002c5c8424980160d72111c00b15cd08760058b968437002c3d8420980162e720f0c00b165d06de0058b54833b002c5d1419b80162d0a0b0c00b159504760058a8c8223002c5c4410f80161b5a058c00b16fd025600586dc8127002c5d3408d885e3d8a01ac00b012a00d403583f5200901ae005806b006a005404a8753010a044c0498b19173a2dfc739803916aa2e2428f865f011a1bfc525800b1ae22c042a8896907ba1f8a046c08d001600d40498a4b16310236005806b006a024c5bf8b191712197c042811300722d5428f87531ce6005404a810f11d2242c03484a10de900d638d80950ea61fec01a808c8127002c04a90051496024a053c00d002a413c81a904317ce147c32f8f83058e1dc2049c00b00d6005404a8753010a044c0538e73007200340888b7516da2b745a58b6b15ee197c35082cf0a3e0be4071890712b22c940498d1b1f062a0c0588ac08223029c04a9037012a00e400687531ce601ac00a8085022612fc1d7904f206a206c5f382cf0a3e17dc32f901d19ce24445478d9512b202c47c18acc814f05cc04ac00b00d61d4c0428113023a29cc3388161002a029c74f8ee1025a025458c8aed16222b4c58582cf0cbe1a8428f891101c623144968959160e145c62783ef15323ad40fc821a812b1d4c035811d14e619c40b080a71d3e04b47708015010a044c088819b16062d5c5748b810766147c18c865f012a362c28b8c4f155d066e40e811180161d4c035811d14e619c40b080a71d3e04b47708015010a044c5738b5516022dfc28f83b30cbe025465d8110825b002c09641618ce23a7c4d340a78016029c338812d87462e22053c00b076219c43a98a73023a01ac042811302c2281c4d38015012a145c0538ae7021e2d5458c8b0116fe147c32f8911022223144f5812d1519063640e8b10814f19c40b08a07134e029c75d8b02814f1d4c3388161140e269c5398f730ea601ac08e86710762058450389a7012a29cc04281130a3e145c00a80a7059e0634588865f122223144ac80bb0b1206441f78bdf153106463698a62831b0b3c28b8015063220745c0865f1b1637fc5578a8f025b1b4c02685891b69025653986df0129038e32f851f187a158422e812c812b002c0428113031a040400a863d033a06440db89cf021e2d545978b1916022e745bf851f0d460e0432f8a4f012a2444446888f03fa07ec07280e311ca247c46a8c4306ca0d9c09c81c7111209740cd825707f5071e45083531c3a3aaa0dbc191002a2f8c0db8aed16222c1c58582cf088106de5f181e1036e147c0e341e18cbe20745c041b7802a071c0db881d1661071e40e8b56836f158422e84f4833b002c0ce849b15d1067600a8085022606745f1831915da2c445838b0b059e197c22e851f0ac204b6488812c833b002c1d5830c831b06340058f7915ce0c5c58c418d833a00540c68191894e2ba20c6c00b031a06445e98b7e833b002c28f8f7316a906460058989031a2dfc4df82e315f22d343dd8603059e051a0c6c00b1312197c0c68957108e043c5aa8dff151906360058bcf079222342a8843b122a0b3c177892115dd06260058ae716aa175458041618ea63eaa053c43915d102660058b55165e2b2c4cf8b7e80d701ac3a98beb1f423c62035c7530ff60a3c3a98719011901a6005808502262d5428f853d002a2e746b8859c808f002c0238e4107c601ac18482991ab201a474f8099041101a600580471c820f8c03583091ab20a6412981c718b2029c0ce404787c601ac184804703920a641b784ec808f002c023806b00d2029e51b8f3080d3011c1f1837b00d60c24042845500d2) (ReplayFast.packedGroup 6 0x1cd43938719002a0af408e81a701be1a1c298851b006225dc00587f6831f17d41db4089869e0dbc00f8161062204740558243061a0c2c398872f07520ffc20385e320ca0ac40168089031e252c1604407869e0d0a1ffc30d003e0584188811d0e62069c1d4830b08250f6e2bd8428869f1e9418680ab074a090c185834f057a1c9c0b3434f861a02ac1d2801f02c20c4408e8243061606040d68417095a0ac40168ba91eda196426c82c08157007c121830d01560d3c77b8313062204743d281810c4609e41dbc2a7045909e615b827920c90d3e1db80ab803e090c186830b057a1b1c392872701560d3c1ed816104b20c4419a811c87b7090c18682bd003e0c2c44a8313066a2b021a7c1e50c7a0be206fc3b1077e103c7b5851a81570c2c77b87590626059c3c6850f02c5007e18682430616088c44a801f07fe2b9415e86c701be2bac0f481690e4a1c9c0b383db005a02ac19a8adc82d30af46b58d2b02d1037e111834f0fda090c1ff8ae5061a0af41118ab3112a0c2c2038add01be06b40ca9060880f203c11143ff803e1e94203426b896604be29f8570803f007c0e28ae8803f088c00f8cf50fb2101a00fc01f04462254121830d06160af4830812f15d607a416f841107b600b43ac81090416418413589a30f4e1e2c26b8574825f088c44a830b003e0c3412182bd20c2203c56e410f880215c200fc22315662254186801f15ca2b840878add01be06b409781e5032a0d3e4028ae8845f2014111419593360ea41cc89a30bc214544708efb149a137a097c895061a06b40ca8ba90022143c1a78658821f0714055401f825e007c3b6810e825f088c0978cf507fe1e9c56b412f95c204bc0e2c7a7045904be121830d057a088c559889515d202ac56e80df035a21fc008880503c902ae574881b044500be09789670cad007e1118895003e2b74017880f03c901660a086d3057a0162017c223112a090c026830d061600bc15e86d3028207a461382311d5e24ac3a681c51ad6059c392882a805f088c44a801f0ba62b7200fc243061a088c117830b003e00bc28880ab07fe33d2117c895003e00bc121830d0b120c2c243822f03c9121e44a830d032a2ea4792422f8b1206b420b82b70a5600fe4de865c805f16241858243009a0c340d68131181e063c6e78487045e125c017861d00f61d341588fc5007d08be121830d06161444285802d05621d3401fc22f044e06a401f402f8b12013432a849d092e05b429786cd003200ba243c243009a1624185830d035a303c0c78dcf08d21534016874d05623d44117401f912a090c18685871f32007c24381408bab1cac4d1899b05bd174e77b88250f89174616a83290109173e57480471605173629883748b031ffc2c087590b1d172e24e84fb1b690ace1a8805105663b9a2e4c7eb137a190c3208f13057613f478184148b7b156446383e285430ad4150878a8a973dac28a83cd1ece0c242048e250a9619622dcc2b5053a1e2a2dbc14d0aa215a22d9c50f0a7e19622d8c1610446090c18886c7057a047469585311d4516be1e2807e8b570c4408e42f58a9e155c2bb80d7023a0c4417a442b885637da2cbc66708ba299a253c1ab0bbe105432b83b117ad0c6e60f83d90636129c7da42ef8b2e16aa108c3fd03c206dc17782108b5702c42d4c7ab0335157e3d28358851307e480c41d1851207420a9c55f02a5169e163851b008e088a2d2c3cd06e63d9c34084111ab217b20a9c55b00e1031e0a98017018d1686330823903a607ec4354369864e04721b2c36906ca04e41e145938f9a1fdc78089770a4a234c1b3859306c9166621b82668b2f19bc1d5c0770755164612787030439163626a90170c91162e3338749185d161e44a8ea30485134e2bb82248917255c33483c91812122a10fc21f175111560fc8c850b59065612183db056206521f8c8f717f106561858e7f112905ae1ec8eea82570d5420c816b0255039e1648a1e80d704a4016406380c60c340358d23054a1e9c58440058d2e0a342d3800501cd01ae55b832b14f20c3403183f100d61894269845503290cde03d876e85270cdc14940038596000a07cce2901f10f0601c83c08b0b164431d457d8b2217c22bac5910bd5005e2c8801682a716440a944bd8b2212f2089c5b7022515c62d781128ad316cc08940d581aa044a25ac4b50225159e2e881128abf17640894145828a044a0a4c149022505360a681128ab7175c08945518c36044a29fc617022514f630a81128a5b173408944bb8b96044a25cc5c9022512ce25c8112891f12ec08944018966044a019c0230065038e35180e2822b1f4c08a40038006123a08dc31d0235057e2c2815e81cb0394200451387b23cd2157c51f055d01b60368e128a1b34741044187830e30ca06fc32510c5000600080de87d71b041f544f58b121dca270c07b124d136e1ea8f0687833a7c1e044bf8ade26ba25bc56b19bd12b666c8e16894f0a843b3414f8fa6053a250c57f0cd904a62b98128893f1634058449b88e21da21f3c3e7073d11ce4d18a3a88cb17a40b0444190d209621f4cbe701610ebe27081108703240428d4305a06e146a181d03502210bfe499851a85fb17fc08842c3a09e06da14bc2fd016108b670a819a83cb417424c41879ac212620b2c9d5185502164b2828e80d7138458b86a7156e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f5c1d34269858e30f2125c49115fd090e3c987990b4508de2fb85fb16b108b635c8b32825f12d409742118d4a0442104c00b0c4e044204dc1ad0b06026a0dec57f07263dac6f581bc83cb0f340d68ca10b06388c04d82bb0ec2380a0cac079095e32820c5c7050cc2126448f89570cee09943dd81cd156215842b282bd16662a443698d4282f71f4c330849905aa2c1462f83870f02039c71f8c3d12d202f42178b330fc615fc125411f82fe39a206fc5fd066103263e986df05de30ac37282690dcd01b62598570805f089c11486d300a1007e0a4817b144e035200cc019023e082c11b4019823e006425c822c8033037c186802f0616090c16089a5035a047c1058ea3032a08240b082111ed6146c018892d120e23f4470806d06a2078431e81e5003206dc3b68101003e083c0c58d6b0e8e044434e829708ba324432f8627051a0bb4768800b02f6112c13c85590cae066c2a88533193a032213cc44f0c1e151a0c5c0df061a00bc1858243058226940d6811f04163a8c0ca820902c208447b5851b006225dc47080150762079439e82a30fee00b42fa818b0ad1084625d8fcd0b6614c208fc0df023e05b603b8208823f0064121830d005e007c06f8161058e01b416087c90216047c28d816d04221f641ac4211805e037c03682c104860c3418589a51d4616c41b5853109ee0fba0b6c0df0222037c08f851b061a090c160806d003e0584163802f00321f24085816d0b62157a0b6c0df02c2007c16380190f92047c28d830d04860b04036802f021607943ec830b02da0d441ac416d836e05841638605042202640d689a50ab2066c04d8f6a823f037c00c81b7061a090c160806d003e0584163802f0f92042c0f286050a3e00c4483892d12ee0efc40487f704b21cf463e8d6b0e8e0784088869d052e117432f869705da1522085c2bd006a07a40b486c70da60fbc088821118ca0e947514019861a00bc01c810b04860c3401782bd003e037c0b082c700da0b0418581e502da01dc00a8209022208dc4d28ea306fa0ec400c829700361e2c28a850f1ed6146c01888c500fa05ec29e846d05e901f60f086a30cbe058428d8031125a3b4446283b10a6a0b1c6158101035209e446a888f055a01f43a8811e855b149429a8101055a05c4812802c855b065c18a8f0f10f603a213cc1610a3600c44968ed1118a30ac1a284c7027608cc08f86f90ea212f418a841b10f6065c0748f0e8353149c09e904c803715dc75189a5057a1d5c3aa86a90c420f44156855510be3f340d4801b0ef208a200cc5771d4606b415e86c70e8e1eac70683350eae1aa403d82ad0aaa04ac00c846c846f037c03b835882f7123c37a416f8e26076c33b416d83ca10343e680df061a0bbc29a801f02c20b1c16081110016199c0b6851b02de1f64018838705f220244bb81ad0aee1bbc2fa86570b761f8c49b897112d224f461286e50dce05ec272823708b107160ca8ea282df037c0b7416d81be05b40b7c1c5041105b60f28243061a00bc15e806d05821f6417c81ad1d4615dc29883cf0b6a048a085c243061a00bc0368059058100be06f82c104860c34185816f038a0bec24c82b10302082c02681ad0b1224e4085802f1b9e05b42be86250a223c92085c589035a24e413c810a8563037c17d849902de0b04121830d06160c440d6815f15fa0ac43764311838a060213cc16d04f10bee06f81c50412201c10e42e390760bea13cc57b009a3b641ed423184621784602851113350896259853082df071406f81e1043a007c0b082c7061a08241b7820b05c60c44206816f07a60a9c62e892d022206dc28f82f082df0c4420682c1061a037c10482e3035a0dbc0f0821d02c2090c185851b006224b41128413082e3f3415b82b100e206145d4816f0806188c2788312844b037c10482e306de0c34188840d0582078410e834306de037c10482e3061a0584018892d0622103416081ad03c20874112810b04f108960b08031125a078410e864b044a09e21a1c3a50c4608240b08031125a0c4e42f827886230c3406f820905c619ac1b742a787a6317413cc1111cce06da08fcd4d0d2a1a4c0fe811e821b15dc0864207840e1bd2118d0650fd60adc4de4207880201c2086c07b0219016602c8074815714b43f5406d803e02ac0364089840e2b3a036c30d04860b04036830b0112007c0b082c704f208c40cd4279861a090c160806d05be0c2c04482bd01063a8c8308279045a0a6e66c81ad0b06026c153865d00e21ce47b581930eea033433883f30a660a6c4dc42df857a1752118c2bd010608c42ea83588463082c01a87a707de005401c82110221020e02686d3010609dc11842c1803e22542d5816080db0b7c16080df04860c341ae834304f206b4036858304590156615807f00aa030412e42df8112037c186822d0f4e1ccc16f866b04b10b7e3d3863d03010b060e2830b061a090c04482c1030201340d6858904f200fc374805f0e7600ba160c243009a037c044830d06160d0c2c4803f06ba017e0d6872100be0b7c3f28c4d056201ec017403f835a1ccc13c873709b200fa036c9bd007e01b426c8070831f349c39a40df8156007a044c01f011202ae1898ef68113007c1868161062204741a781e501121c9439482f9031e02243928209069e0794185830d048602ac0b0801f0622) (ReplayFast.packedGroup 6 0x2e415e808f067e07145ac805f011e02e404582bd067e071424c8b83171a1a840558b77046e0c3c0c18cb30f52081e05c822710fa147c5c6849901160af462f8acf1222150c433895901ae11743dd8e8316660cac3698a9105be3b9a0e2c08b09aa0f64365851283071e9c01a8b468157017c105824480bf022c103805e80eb022c1cc83110155017e03a80b90306022c00e87ed038a1ea400c808f07c601dc02f8b4d15b22bcc59086b90f76255c5e78d990f4e230a02fc05f10fa02e403a81830116007403b808f0f521e9c00c82c504960cf20e2c1c50115092e04b87ed19661f1c3dd895912ae244461b8bcf15ae36641df84930a75081e3d3804a80bf01d404580b90f5200643d3871b00ee023c0c1801d00be1f1c3dd8025040e050e0a18f430a1e1d5478942079a660e244ac402581161c6c29680ab18e200941d48757040d01d603b808b0172023c3d3807503060074192824781160af419f80fb003a023c29684db005a143c29f8378830701dc3d3810680eb02e4045833f057a01d43ab83d70306105a03ac1750e36022c15e878b00ea378c731422781160cfc1cc83cd133107160d681c505a5027e04f819a811f1ea43d287a7017208345a38077020e02e411387a7011d089e04581ad05be0d542bb8ccb1c4a3e92047c0b9041a023c5a3420d8072022a047c20d0496022c19f80b9003a023c03b87c7196601441ee82bd1576012c59d8b3f167a0c4c5788eb5059225644af8c7b19062f946668cc508a607cc2a782270c9a073433c8145180d08c604583990b49083605c808b003a023c03b87c707ba0cd400c87bb12b2255c63d8c37179e03ac3e780190fda012c59f899715ae2cf453e8af1058a369c179860901b1023e05c808b003a0af43388175066a023c5a3417581161c6c15e833f09b603ec3ab815d98c600b207dc1a507ae105a047c08b00ee1f1c38d83dd00321eec4ac8c7b01d605d404787570f161bd428a850f097a37a47d280fb0c96154a047c3dd011601dc00c87bb12ae2f3c4af8be512b2091c38d808f034a18840a184df058a0cf42f08911082a14941d88b1f15ae2cf453e8d731da2036205cc077013f1ea401fc7a5041a022c77b87ed007e17441188343196602e443e815d1d3a09c472f82c90f4e116c18b891112b2027a0aec3430116083411883d90ffa3efc60f803f1dee2edc18d87a7168217441dc815c8687022c10682311cb60d0a118c905041a0d0c1b5803f1dee082c3f682310f4e116c56b82c7167e1f4c6d64231841a0d0c1b5808b18ba0a5c30f8a730462312c764855909810d0e48287a71a6d057604f895918f620940ae403f8116083401f8ea701160cfc180403f920a08343d38d3706d608c42ac8e95007d08c61068d3706d6024c00c808b04161fb43dd89590686116c63d823107130b14155434381163bdc62e861f0762312c1a1436b8cd6022a1a7c08b079a2652189ca7d06562aea17dcadd150621045a542f99bd215c2035c559062e0f743b5806a8497022c26d807a810b0a0c042423184962cea0a1c08b0a6221844ca89bd0285017e04587a70ab2025c18b804d04620d5402f428b8a5a0be429e830d0ca61334215403f8ab2022c04b803f062d050e0a184aa84f32b945648b87058e3602123c7cf048e0bea128c34906562a440d688f7066d092e59f8abb00963f92106c7a712aa2d1a01fc03f04610096012808a828b1bfc3398cdb0fd5050e045839907a21fac1ba81430e4100962a880250ad23e940a2872083ef147c708408b8f4a022a0a3cf8b0dcd03a61dd80e8821f39dc5c340e990f20cc4074828a8117022c1c5810f01171e9c0cd83130116348c3d38e7481170c4c3d3808b006a39d2045c08b0ab20c4c74a808b028e21f43d4855906261fb43d3809708b60c5c73a851703ee06446a941f79cf60c4a0a3c3130f4e3a7c73a408b8f520c4c77b806304161fb43d3820d006a024c3dd895f17ca39241628279028e317453985450e7a022c59d81f71679051e04987bb12b231ec075895707922f3c22d824b12ae0f244ac891109a20d3c56f8b7904a230640a3434f8cbe3a12155c17517ba2bc2106c7a906263bdc3d382ab0c3e317453983b10e7a2b5c59d8b3d0d423e0c4af820d0687138c56b42ab99661ea41898ef700c61fb43d3845b1cea3a7c162887d1222256415587bb0d3a1e443e3804d0b12145c67685cb03223b8404783ec81bf17e406f41b58c462ea42c781b483af343c33b410f8f4e33f2013c6610e12075c33b40258ab6043a011c027004600946df899c864b025c59f8b3b167a2cd458f86a1055d090e254824286230c9429689a30fce052405283110ad10c4e1898076866b14b429e82f90ad23c2c6f4830d0aae15dc71943258a5a16da189c7a712e90c3629e854e848f0c343918246862314fc01642478a5a0be4186853d0ad201b4247839d048e053401680d506e60a8c64e430d937a14f417c85690802052403842fb8fa20e9a103c721040d0be629e852d0ae10aae462895905563ad428142f5859613ba176cc2b05de093c39f811482771f5c09d83b4857f0b2421b8449114a0afc133424b95fe2d4c5c38ae504961f5c60c89b709050b5624d838885831004089801f803e05343ab42b1958e2ae455e8ac50a3e181460842ad8d721142031c32500c50a5e2b68e9484f3)) (q (ReplayFast.packedGroup 6 0xb240238af881172e044028b82803f05244d5801e811314f47854085835a139c19b4077800a086a03ac805171901ae2b985171e1619744ae807a80bf0014044403f900a2b3a012c2bd067e03ec0178757040a0572011c781116e27ca00ec00517422e0c5588b9503b212c200ac015000b1e943d487a7013e001454e8077007e2cec0458023003a19c45a3808b00ee0074042833d004a1c6c33880051dee07644d8805f0bc226f415d80d3083210541d8902700d62b5c47083f3049204340a581011f3234cc03a809703e101d6164895912ae320c5e78c2305ba0e1405480c510de111c3bf406b811626f415d85e10e36034c20a80750b920f5c32587570ab9017e042833d0592076403b871b0fd601ac1be855900be0b62042c08b0e36050a03ac08b0b92196c2878f0280d71c6c04587eb1f4a14547128653034a2574205909f0059009e0698414804701dc0028a9d004600fc0138b3a807f00142e88e5c804f2cfc00e802703e2256435d8075067a14b4002866115761afc1648e92804f14b4045855905160c5c03c80968047001459d8a9d00463bdc0138b3f058e1aec00285d101161f4c3308b47136208341e0845b166a397c59e82ab0f3607e42d08c57118a24b433286970e960392013c01d01162d1c6548ad68047001454e8b3b00460ba400c87cf0116007401f81ad004e0d841cc84ff1dee01ac6998b3f058e076435d808b07ea1f6433089b11b96223438388b7002501ae04581ad0aee043403d850f0b6a1572013c023004e2cfa01fc2e900321f3c3f6876d011600740028249167e009c1cc8e5d0d020b1c4d88a7d007e145c0358317025201ec0168d4b0ab901ae238808b073238440558d33026604a42e6405f990625640f8402795e213ac59e4023800a2a7459d808b0046009c1cc8ad706821692013cb3f003a022c01181ad000a009c18580190ba2332c03c805319e20ac2013c01d011606b4013855915ae0d042738ccb00f2195c03d809680b30d0407b40278cc21aec04581ad03e2256463d8c831576076433c867715ae2bc41a082c919960512011c005153a2cfc53e801d00b22cec0028085009e1db400e808b07ea1aec01f80230ab226c455d8af10d7e2cf416480270a4e149402f891f1252073c42488c106ae0e0c16e88af020a381202fc2c908e2198433c8677085e1c1c246804908a623b46668353126a08e40fa886a804f2bc41648b3d0cc21f3c155888d125a247c666867908a610bc246402388e21aec0f8895918f6320c0118ef70d7607c44ac8c7b004e320c33081d90cf219dc5788707059232946d388f104cd00fe35d8005010a0f740f8895918f6320c0118abb0d7607c44ac8c7b004e257c4228c830cc2022c1fa81d9007e19e458f8ca50866017a02ccb3f14fa2b5c59d834f01160e6400280850eda016428b80b900d613fc2dc81ab134502e623886bb0116278c09981f112b231ec64180231dee02ae0f88959121e320c63d86610d76022c1cc836107ea1f640ec86770dfe1c1c3f580130b76090c00440598d760d84002808507ba07c44ac8c7b1906008c55d803f8d7607c44ac8c7b004e257c4228c830cc2022c1fa87d903b219e458f867707d6358c219843105020aa400982f5115d00763d487a703361e943d3801d0416016200ec03f003a0064002808b015600346998059078200d4162887d0f2232cc5dc40ab807e083402c401d8f521e9400e408f8a4a149c1dd83a1015a037c0dd405f852201144598e04803b02e43d3801d0b1a017a00ec08b0172023c00e8399079a278c1a78231068239e469a830909fe10540e482bb04a5007600e808f00ee0034045800510fa02ac3d38e731dee144c699873d0ba205c465987910f762cec59e895912be255c0b2891117ca0f2483b8d29059a38b405084e904b502ae00280ab10fa00344078b8316b22e5456783491562317c0fb40ab90fa00345b58aa316de2d2c560906f065207da00ec08f00ee003405c8005041600743d3833d10fa3bdc2e882c91672203c5c18b9508b63844558408f817200d43d3805f80ee01660838b46803b022c1cc83cd13c608c40a4814d0682268c0d88f43082a0aec0a940058f4a02e4047808b00be016400e80050f52006408581b716b22b6455e83c10ce21e9c163887d08b602aa085c0050172022c02c801d00be023c00c810b0a3e05d40c183c10f4e21f4162819b0157025c0554183803212645c18aeb172a2ccc56782c70fa60ab20bac08b0f4e19c45a3410b800a006405c808b00b2007402f808f0416133c012807509322ccc56787a70ac2116c12240058172022c02c801d00be348c0ba8b8d196612645c18b330d42042c3d4808f16b2147c05c8b8d08ba12642b08b95044e21f4174820f18be2b3c1788c3d0d0a081c2cb892d06561d24303800482171e9c1234059811e1ea402c87a7166902ae65987c71771016605c805f038a02ac0c1808b00b20f0443e82c50f4e023c085800d0032147c59d8cb31222256475a8b3c80b3023c085800d038a006405c805f0156060c28f808b17062ddc5758b95159e08dc16387d30cc223a448888eb12b23f4c3dd82df00b208b2085c0b900be071405581830a3e023c045849907fa093c1f7816104460f043d387d3058e06740c482df021509165ca866109322c143c089571d6a2e320e2c05f0116) (q (ReplayFast.packedGroup 6 0x34c054808912f225dc491884300b21d8c75a860b011a2cc46408475151e19d428482d301363a8c3838ae906fa3dac1d882c70b262c0a046c51706a203cc37f808c815315b413e814a81131a8405081f300d6114c2b680d3011223144ac80a881a70014350858b1662145c1a880f30dfe10bc7b18dbd029d02a600285350d42028432f89d305ca0c5447c803f1662320422b8a8f0a120b4c04d8ea315d20df47b583b11a9a065c58184370152039a01fc01508e20d4401f84350dfe247c254892e815b15b41864089800a227c29a80a103e601ac02c814f0b161bfc1a88b3080d70054002860b0fee0ec41e38c6715d10166002801518f61d8c641865f13a60b9418a833111f200fc598845705ea244421b802903720704383815904c500fe2388351023233e2019c00508a62e2c32f86a100ee2d5c6ca857f0a2e0d4404180f30dfe2a3c21785650cea2ff475a401d80d63dd41a840178afe31f46aa87568013001403b87910012005c01f836f054a20145c68ab10cbe007444d892d12b23ad42ac803316b201640b28053166632045488cf115d6061c23b8dfa80b31cf43ab8cf70ed62baa019c5610aca2ccc54885171f3201e47a3871f1c421cf43ab8cf703260654575401d800a00544028ab103b22e34152836f18f6320c487803108c6379448b8b050dfe1f743ef8711003a0b646718799058e0b2c1668aeb00660dfc75685f515223e6402981e4803b12e400e85b7012a01063ab87850f0e143c094403f807e002200ec4b90b6e31d4077853f12ba00b200bc00500121e4403b8cb3007600fc1b782a5100a207440c8b951562007413281d9123e24a44928c09179e2124460895f1b822c1400b8b5900b23a6c0208a91096e2cca02ccb8d00ca2bac09082c703f22f7c67b817d05b2084c130874908bd010600a8b05171a30240328bed0ab2275c02c8a911d5a186402082d905ba2234082821503ea02241c68e05086e22ba044c4b9011101063b58ac3005a0ad41e682cb0082130c7b590830356016e33f80708083016c25c8f4704aa010202dcc751c8a14f40d5804104aa0e3417080bd052a14ca020c01504ba02b44508150802f00542b0856516662a440d68079013612e47a38f6b0a3e0aec20c8dcb06822baa004c0050f2201dc5668b8b155e40e45d0865f06de0a94408880d0012005c581804100b624b44ac8eb5015e2cc40aa8ae91fda11d479940af80d63d1c2ed871f057603b4036c0d3129a1d5a02dc0050ada2c0c5578b8b13a631ec6418463122e1bfc2658013058e2ba43b5875714d603b42708095067501060028b8b0cbe2abc5ab8041118a24b44ac8eb5015e2ba41638f2c808300145ab8b8b101a005c5818811155e274c63d8c8308c6245c26580130f320b1c57483cd015e3ad44af895717ca0f2402d806d0fde0d8a00bc0050dbe2abc00b88c512b2010475a8ae90ab202bc5ab876b0eae05540b2c06b1eea03b20aac00500a62cc4678814599022a3a076c517044201aa057c0050ac215945988a8f010f3e6403c81951e8e3c0c38f82bb213d005e00289d318f6320c23189170706308c265838508fd002600280151742203440882a506de40e45578b8b159a1e4403b8bdb015e2c0c0b2856d001224b44ac8977024e3fe405084531d3607cc2a7804f151e01ec30e8579096e0ad42a58b31094e1284038823f01d900260028015015e05942b68b0317262e845ed8aaf1716274c3c88c7b1906227c231891713ce1bfc383842f00260b1c1658ae9079a3a6c3b5804f151e05144af84b71662002428b8ac3091a106c20f802d0dd609f415085b904760c24453854d010e0a4463a844d02aa12e41ca801706ed05160028b931716118c383891713a621145f28127083a05140044165800a2c0c5c98ba117b62abc5c5879116ae05c44968959024e3fe475a8d95079a15940b24171800a2c0c4e98c7b1906118c3838013058e2ba41e6805b17ca257c75a85610aca2cc40b2c195151d016e32f805b1c5a0022057c00517262e845ed8b8b0cbe2abc4e98791059213ac57481710ada02bc44d892d12b201940938dfd1d6a114c681830d009e2a3c25b8b31091a10bc4e88e27123e24a408287811182086421b8383115e0aa2057c2c90cbe31ec641877f08c6245c4f38c2305ba10843838385015e05920b8c005002a2e4c5d08b8b09d62ba45ed89d316ae05c4496895912ee049c75a8d950aca14dc54787f7076206520b8c0150592197c63d8c830c6a1dfc23189e71846148c383838502cb099c0e1835a80db00145ab82c715d210bc4e984710afe0654004804f151e106c20e848d0aca14142378d41097201b20aeca9f15e62d444f98c3b04c9008e28f856115362cac57786610045054e00a82c91891053600a8005172625644ab89110f020b1c2e7414b80f6153a0a4c35f160d051600289d307ea0b1c17a8ae9115e3a6c54780451ac6097c70241439fee01ea094c2b50059043600a83ef01562232085c81916f9041e3fc8764820300141ac40f78da602e2072c0050549037e00a82db192a1f8a062c2bd18fa0cfc07d802f040a3abc03d8ec48107020c1a840b9879a0d4463e82bd067e319c25680fb026e3aba055c0050592169a041c2bd06aa020a04ec50f0021017602e825d12060d4c04e843108ae11ea04fc0051fe9019e0028ef700ce) (ReplayFast.packedGroup 6 0x15842b28b3100422a3c702807904aa3d1a001c005155e00d45c989d307ea1db4003865f0d42082c3f6863d18f6320c23187630dfe1c1c1908b311d56004c75a8c810ac220b40018b5712fa25fc4c08c5305a20d4c13182f5086e035c581813d018202ca009c0051726274c1058957029a1e6416c8013070a073c2cc4007800a0bf4002812d1a0e001c4ac802503aa3a8c59487c7150e15ac3dd4025800a00541fa8035170a2e2c01d8cb304161e445538265125223046e08afb007203c45a78ae10013147c6e54007800a00541fa8035170a32cc5c5820b18f600c41328afb154e00e407881d5169e2b8459487c704d10006002836f000a0a94003800900ee0af40008075024e2b3c01284b9002e2ccc0358b590ac23ad44ac895f00622f9458286270b6e007c39e806c804b00540938acf13ae01d432f86a100021b7c00482bd000e01dc01288c512b23ad42ac80a116b200745998c811522142416981ad01363a8c0468aeb058a0df41d88b0505d60bcc06b81fb1f0a04ac05e807105b6095445e88b7124a30944468c430a4a0afa012c9d70cbe1a8415e8c7b190600c4582808d152204a45ac856d003a00fc5998c81188615ac4af895711fe00940b78028804b2a4445c8ead058e07340128aea8053005432f876d0c7a099c0148e3712220b3417a805d0862115c252886c825315940948eb48053320c63d8028825300544ab83c912be2f9432f86a1057a083c28f8565111a38dc2748e43058e2bac216833f08ba03ec599875718f9049e402800682430cfc7818645082103b63c581230a2a093421e407580ea001a036c56902263c2429f840107bd00fe2b689ab0bbe06ac1cb81430cad00a621b81d3005219e405e842f0ef614cc09185db00d9000603b8001007e12e429e80ad18ea0be201fc077000215b40038805171a1a845ca8acf13ae00ec6598009057a03b4462892d12b200fc5998c811522142416981ad01363a8c0468aeb06fa0ec45828c5f05d60bcc06b81fb1f0a04ac05e807101ce037c12a84370b861714133403f800a01dc2b68535172a2b3c4eb803b18fa0d44041800f0e7a2a4421784430d26334c39c891f1252095413b8bed118203140a78bf115d600fc25182c711ea22e413140ed8ada1a844eb876d0c7a31ec44f8031180e1d8c58281cd03a602345488119166631f4062873d15d62fc416384a301d9046600a86a118f6301c0e9889f029e1d8c62d8c430ad63204076895f059a0b5c47f805d0b8a1f8a076cc831cda22e42cc40d38ada136c0a5400f8a2e31f466b80f28003001c4028b8d0d422e54567803b1966002403b8b59031630245e783c9001e00044ac8eb5014315942b08a9101062cca000c07709722d645c686a1172a2b3c01d8cb30c7a31ec0188f63180e2c1421781cd03a60164599847908ba158416a858b0e9632440f98001011b0b4c04d8f6a80032d6415e8a91005e000419f854706da05fc2444059800a01dc2bf851718fa0d4404180f30a6613ec72980d108dd003e00a86a103160f245f68c09041e147c0a7888d02f60b1c1658aeb079a3a8c54885651c863ad4216895908a6117463d8b330afe0232003c005001201dc5668b8b17420dbc1528059001e15b400e8b31000e24b449a8be519061b8c4af8c81151e14241698ea315d20df41d882c705d60b6c06b80bd1f09001e0028077001e00740358b8b0cbe1a840038751051a028422981fd01522ba2035c4b90a7a0be40564007800a01dc007801d16622e2c350865f1da21b7c4068acd041e03b4469806b12f233cc42180d31902028454780070a120b4c04d8ea315d20df47b583b105d62c0c0bb8d1881db001400a856d0cbe274c462895919022a3c28482d301363a8c574837d1ed60ec416382eb16060bcc06b81fb1f0a02f416d88b7184a03b4446406b800a005403b800f003a2cc45c586a10cbe3b4436f880d159a274c64188d300d6034c371896319022a3c28482d301362ba41be8f6b058e0b64581891103a603b61d08d1880d71a8410780a103e601ac00340d3800a320c63d8077001e00745988b8b0d42197c768856d0dbe2034566820f0e7a1fc40698c9103e6001c0198ae9058e236c1758a8f01ae0b4c69d8f84806701dc00e82bd067e1424054802f1bd207344c6870d180d001e00a83150066225c00389b7058e07fa069c00508a61a440548fdb15d102a62b6854f00f6257447b4033800a00546418c7b0cbe1a844e982e5062a24fc17a89111eca10dc0e98717180d003e0028b8b0cbe1a844e9807716ae00cc0448eb512be255c5f28bcf079226cc2308c910a0a1fbc3f881f30972151c2a080d70f3214842418ae9001e09ac7814059800a0a941b78b8b0d422e84566800900ee2f6c5c98059125a2f9463d895f12f63ad42ac808916ae034c054827d01da2cc46408a8f0a123a8c57483b1058e07f45fb40ed98fa19f404640d3800a12e429e8c751292051459840a9800a005444f88d318f62e845ed8b8b0cbe02a45988c81151e1424169809b1d462ba41be8f6b07620b1c58187f706ce166c48840a9800a00545c98ba117b62e2c32f847118fa0d440468d4b09f63abc37f806b1ec6053c37282e50b29022600285650ac22a3c0418b3080b300145c98ba117b60a941b78b8b0cbe1a8456689d3001201dc09380a108a600cc29a856d015a)))) (q (q (ReplayFast.packedGroup 6 0x145c0778d5500f235040d58757009e128480740038002058403b8101021600d405583ef05de058c089825902da082c2df80b100d2000c0db851f01a2043448589690312008c099837d070e0dd475f40038d3a00d4055824f05de09640b6820b0b7e30ac168851b02220e1c10886a300460a3c0f0896f12e225a400188bb018224f4473811d181a149c0a788b9002901a601a80ab07de093c177825902da082c2df80b1007206dc28f80eb01a20434492890b12d219dc3b180690312008c0e9813301ba0df41ba401583b6074c00a874b0191065e5098222832728dc26d8ea0811f248c62186770cea099c0e98431086e0bd40604015802a023a0a3c015028d0016002829a832300541b2418b802a06a203ec01500f9062600a8c9a8037001400d40f5800a03d20c3c00508750616002843e81c700540714099802a0262034c00500d1011e0028046830700140c24181802a14a20bfc01507c905ee00a84c882ef005461e4175800a1d120b9c0151b9505c600a8da482df00141f34167802a3c020afc01514cd0576002846482b300142864157800a059a096c0050259055600a8bc282a300540ee4109800a04220a5c0050605052600282fc828b00141614143802a342a0a0c005073d04a6002836e824f00141ae4119802a0d12089c00502e5042e002818081e3005471f40eb802a222a068c01511d1030600a888e817700543cd40b3802a2232056c0151221029e00a8866814300542cf409d802a1672045c0051725022600a87f6810300145744075800a2c6a037c005168901b60028b9880d700145c54067800a2cc2026c00516ad00ee00283ac8057001439c4029800a2e02012c0150dc9008e00a87e280431c4c1374001800a00045c0810b000a00045c0818d0002008401a8cb300ce2de403b8025004600a43c881d517c500a600a8005041600d45a6851f004624444ac8c3d0f762c9c24f8321035a026c7cc821f0e71009601c8020804700141f44021800a0004045401f86a23dd400b4007803e001c1128112801312e42b680ad0a7a195c329894918ea06ac287851d08da03442994007800e007c0d940038ade0af40268355028201bc3ed8002800300140008303000a00040c08005001200040b98023002a00140048ef70002008418282c902e6197c10589110a3e00e4161402392b23ad401c800c804300140b983f5041600e407880a6801300140008358800f159c38e82c0800702d4100808080030014001839f000601dc0008ef7000e1a8400480230042187c2b68c530a9e398406b8453004a23144968c91192607cc39e8819147e200457283b105d50096018881915fd008601180090002000c03b8ef7000e00944ac8eb510322d4c4d68561035a0084596402580120004001820b10322d4c28f80251b52001477b8031004a011c17f4023800a002400080031dee001c35080230c3e1ba473082ff103200ac5554023802a002400180011dee001c32f86a10416008c4ac8eb510322aac5a989ad03b2147c1388ae5058e3442011c0090002000c77b8007041631ec0118da9004a147c1fb4025802a206413c4023800a1c04231881915550026000800300ee3bdc003801300120a5c00a80050cbe1a841058b570a3e30f44888b3112b23ad42b28a8f035a00861f8815e8013001477b80131732082c557903900420022009c00505920b1c5818ae91b52011a004c015000a197c35b8911172636a457481f90d3d000e03b80011dee001c32f86a1006a000c009803b00120a5c0028015006a197c3508ef70416008c023802512b23ad42ac881d16160524569851f0176145c36982c71c7e01345154025802a197c01289110a3e3dc2012c2c70871008e00a865f0d42008c4ac8eb50ab22074585814915da147c2b285170da60b2471f8a79032210bc27a402380623aea004c005002a00d401d820b103a0fec54c8265125223046e08aed01e20b4456980091615004e001800100ee3bdc0038013052e001401a865f04162d5c28f814d1d6a15642b0856516622a3c28b86d3009a313c2e5878d17520ae42264013800a082c00980218a3e0a5c5ab4013800a00545578b1b1dee25cc74f8b028007000403b8ef7000600e400981d5000e00844ac8eb50ab20f8c0d683551d46347c0088ba90481008600a801303aa00d401d83f50eda001c32f86a1041618f463d8c5b006203ac6038f630042244428f8b5116422bcc08c808d14fd008600a800503a6076c01a803b04160b1c16682d70fc613242e2825d06a60b5457780f115a9004e01a803b000e00e401a80131d3e0572009ce9f002a004c4ac8eb50aca082c28f80350cbe1a840118021152e29dc6e581ed06822b42010c0150cbe0b241c3888f13be25bc53887e30b7601e2009c005002a0fd432f820b18f600c42318a97007203c454f8a950a3e3bf2001c005000201dc77b80070cbe1a8400181d51662004c75a8c810ab202245478b57035a3a8c30f809d0cb5004e00281d5166200d45c989d30416257c4ab814d17ca2f3c3cc851f0a4e14942c58b5718a60b440ab80d716062ba417583e105ed000e0028001006a2e4c1fa876d00ee3bdc00386a10fda18f455790390006226c49689591d6a15644168983130a214c45a801316ae187c62982d10a9e035c581845308aa26cc574873d0ac5004e00283f50eda) (q (ReplayFast.packedGroup 6 0x239c4608cc5199a23347778dfd029e05540128c0d03e6114c11182330952146c1e6801b036e181428f8209011204cc0f0819905ea065408f8179114a0474050827f0fc2075c08282e080370f342b6854f00f615e42a58372801f000424c80050016093c17780b10222197c09480070006058403b800f036e181428f802f0a36006c0468223023a344c0f0857f01ed00be00081b70a3e1814005824f05de02c4088865f02c230ac164804902e2051c2dd890b03d5003e0008499000a002c12782ef0162044432f8129000e000c0b0816d185601dc2b6800f0a36023408e802704460b1c01785bb1e8e177c12a803f03c2011449d896f029e0554012802309460e3c12e88a1050e2fdc1e385ae808b22ec45c808e807f0af428b83510da611cc13683b10a622fdc30e81f3080a08a2017c077000615b44d48531000601dc2b6808d004201440008161004e088c16382bd049e02c40b6803f00f6011432e802f009e09b401584dd09e60292027c0771ed6102426e82e309e60dea022c5150be500be2b6808d007e01ec32e85b905420dcc15e837d081200bc0e68c871c7100fe4d486570ca606ac0d28515005a3dac02d402781a60f340c9846b14250086046856d057a31f43698f0b026e01ec298829d06e606f41bd401b858e197c0998167028e03ac0ed81d3078e074449e814e801f01dc001856d000202c432f816102da00c41c3892d12ee006c0078015085e16ec61f8bbb0045006e000816d02c200c44968ccd08a633140f98977118a0b2429a80b10cbe000c61581e10b16115c00b8223077e00846a686ef0316182c074401780ee15b415e8509067e01442a7802f00f618741ea8ded024207ba00acf0b0a2e31f436985f500f612fc37782a3032d001600080b10222197c24c8129000e05b4403800302c201dc002828f002e06dc28f801b0a36011411183cd007e00544e68026807f05b432f828f036e147c00d851b0c7a014c0f2803e808b197c2e387df02e500fe0db81e108ba147c30281d90cbe05b4615811d07c601146898427014e049406d874f123e23ec1658ead1bca310c02e40158afe145c0778d5500f231d40d5804f0b0a13e44d58a0b0029006e16489f3118202ea00bc56d002e146c01f80af012a01040d2862107a2009c32b40178ada0a3c05881110cbe05b416483870b82277c11186ff0ed61d5c0208165012900160008111093204a4003800302da01dc15e801b036e1814002808d00d226ac2ef81ab072e005c20c83e3067e02641174005800e00040db851f0c0a1b7c058865f000605840b68c2b00ee146c1648031070e05c405980c1125a242c48f8969116e23542308c0d03b6074c00285bb1e8e008c050809d0e3e1c4409c813d0892108c1a8819104ba0a340e381e0800b00040b681610a3600c448381b7000e000c03b8017000a078428785bd00c1006e09482bd000601dc2b6801b007e01c429880ed0eae1df4013898a80e302443aa81228037000403b8003025200740f082bd022212640038161016205b4615851b070e01c41118021023a026c1aa90651d46035400d88e119b201f2010c031118a33240fe865f125a3b4416488db01b20cc42928431016603c445b88b900410356000851b02da058401888c50446366406b838700ee000c00e856d057a044405881ad01360d544a48ea30256006c30e89ab00f901c6000816d02c200c44968077000615b415e80b10222197c28480a9067e1dac22987570d2e07cc0178033039a0ce449440078002000c02181b7000e093c177807709720584058816d0222002c038828f03b2118c48f892918122fb44608209199a23340aa8c0d03c2114c11182330a3603bc63a864708863dac0b14071800e000400581110006010c0db824f00ee12e40b080b11856012428d808d023a019411182c701c20354290805903c20f8c1048117126a1fcc30686e3090501660218077097203bc63a835100b206ac29f844300e214c413640d5800204440db83ef05de000c05880f102a210bc02c81e080cb01dc04684b90b6e0af402183cd067e1044032827b01fa00ba032c5b7040a080c01684ed025e0352024c2bd000204440db824f00060584058816d00ee00c4462892d041233140f081f30afe01e43698137023a062484b82228087002403b400780ee000c25c80010012001c1358111000b00040b681610a3600c44968907070e0b240db8003016201dc32f804913be0a3c15e80170086078438f845d0c4e1a5c3f781f30312088c196811d20ca00147514049800202c432f816d02c2146c018892d036e118444d82c9100e0fd461586ff0e22010c14781d913e6019445e88b7124a309405989170a42148c0ce813511de0eec02481f5198d04d60b681610a360e1c1e58331026a04620cec9f3116e30940ec87110e2600c444d80210786097445684c709020aa470c4043800202c432f816d02c200c449681b708c2241c47e88c50592000c6158077057a005c0f0845d0c4e1a5c39e87f10fde07cc3c585010312088c6cc832d0906035c08e84310b06303c021847c83130af419f8f03194200bc183841101f603f607e8f5e82c70f341b941339b9203aa003c4b9000d009e7a382bb072a009a034c001036e147c058865f000601dc04682bd06a204741f181e11a26026439e8223079a03b200ac57f18ea) (ReplayFast.packedGroup 6 0xc408e892d01ea38a40f081b708ba147c3c080c101d6247c4b488d51276066c011813b07f21eac2e2818b02a602c408a84850dc210c4212400b8012001c0028ca9003100260898007000a00641858300800f001400c830b020200840b08007023a0c9c191828f04ae0af4005800904561b1c159873502ae06ac781887f0831002e080802102c20014003811d0646095c193828f001a06dc088849902da0064058865f001607841f186a3001e093c10482af125a01940188380801f02c4002830b00320af407d81b702c205b43ab800f0062146c1e6801d0e3a03b2007c45d0d4601dc0028019120e24b40308c91097207cc1358188801701dc0b08005023a0c8c12b8327051e0af40db8c2b02da0064185801f18fa0d442bf86d3001e093c1c082c9070e002c09b85bb097212b428f86050762077a005c0050616006415e80fb0035001e0728007004216a2003c101035a005c0068021036e12640b0816d000a006418580770162160c003851b006224b44bb800b03c2014c04a8209039604c402080cd1355002e0ca8f99010e0ec42fa800b0111008602f8101000a0cac2e88063002e2a44002832b0ba2018c00b802e803b0f3409f4017857a001400c8ea305a606b4781887f0a1e1b1c03b85830b6a197466c878a801b040400e849901ca16a40b0800506160064042811d064e0a3c088816d00ee02c4013800d0702078401886a3125a00841278ccd198a114c0f980168043001400c830b010a058408e8327051e01dc00681e1022202c4351865f02da009c1c08031125a3b441c382c900860af407d8c2b0eae02a4229828d192632443f881f30066247c61280b30232131c0df83a0803b008402f400d8ada145c00e8351001a031407984dd04ee00aa010c005061604040108019010a0cac128802f900a39c2010c0630309003623384691e06284a002c04f000a0124010800d002b2074584401384160134045806b0a3e199c0a6400d800a16a402a805b005e3bdc0068015009a0204035820b0a3e004c01a808b0cce0bc4462802500ce07540088cc3007e39c2012c6ad02ed0056006805500b600bc77b80350416008400a8025167a0c5c6998b3f15ae0b1c3008a9c804b2cf41058d3300a2004404b80250f76256417882c715ad00460d685170b1201e47cc8edf19b2188c5d480110f79014601a8b3e802b0084006805500b600bc77b80350416001436381d51d3e014459f80151679014615e8056802b0b1400a851f16422bcc0288a7e802b0f8c17888c5120e25643dd86ad16422b544b58a7a801b0084037802f041600d477b80552076008402d8015029634cc006881b15ba2a8c1638600802b0014017820b006a3bdc81d80150096017200ac01507a61b1c15e835503d2063c0b4405d801a206c0a581451d7e04240398a830cce147c65540158d8e0af41aa81e902d21cd40d38d1f016a2ec440d8ebf0882005202dc021033600bc010806f1952016640d8b3880ab00e4017405180622564640404f8042066a024c7ab00dd011604f8b46807f0b1c144402f80422d1c010802f0335002636382bd01f60022017c021013d009635786ad153500863d58004802b00c466840098e320102002c00102da00541d18005006a0eac1f7824f02c202ac001820b016230ac03b811100120a3c010869d0d46078428b857f189e2ea4329865b089a16ec12a82b90f1a309c39e802d004a068c08e40218002001400180211d3e146a010c00102da00541d18257000a00d41d583ef049e0584055820b0162000c03b8031118a00841118cb90766035c62981b702fe147c08e810d01e2039c2c18969085e02f429985bb00450086000816d02c200c449680b1000a000c01a83ef07560444004828f002a0e8c12b824f0156082c03b802103c2162c14b81b70a3e117408680f101ce02ec099828d12d205ec21888d703b6074c09d8054804300d41d5820b02da1b4c28b857f19da03e45d481b70ca6147c2dd810d12d2008a00ac00102220fd40008005006a0eac1f7824f02c202ac001820b0fda02c4615816d0c7a01dc3b68009051e075465481e1044620bc351897d1302005428d808d05a204741f181b701c2147c22e815e802b0e1c01888c5125a162c697807f077a060417981fb086d002601a80ab041605b40ec89df0d4a04cc1c3851f0a360b440db4005800a1a74000849900060584058816d185601dc088865f0d461a940f0828f01ca31f41a880830e7a1bfc08e801504460b1c004851b003e093c02c8d4b004216ec7a38255004a0e3c01781b70c0a147c0bf80c1078e0f144898495013900be7a3826d158614c2012c02301be25bc4b880bf018622ec49e82d902062fc2010c2bd0a2e15fc0108653026e1612004c161058e0d4437f8c7d0e7a05b40188387077e23144bb808917c217d40db8c75001200742dd8937049d005600183510dfe31f439e82bd000202c432f816102da01dc19f800f01f6146c3ab82c900620e1c1278977002a16ec25c84ad126e0ec40444015800205b40b080770006003c28d803112ee31f419f82bd01f61d5c127857f002a04dc00dceaf0311003e2bf80b8800b00140724007879a06b404d83411961001600084990252001c1fa800302c202c40b68c2b00ee044432f800505de093c005800f051e076476b891f125230dc6048bed0792))) (q (ReplayFast.packedGroup 5 0x4036806b0d4e39bc72d81f302ea3ef40ac401b803a005c002829700dd0066005801d00d63a2c00b8005028201b463b820b0036007c0118067010200640264025979e0f2428c4023835a134a010c003053d007e00081ad069a0f641498c96803b206400580031681006e00080a3007a00da00cc2cf003d005e085800b800e00240054015831a1a84096401380060052005c00300160052008c1b50b01002e002800b0f221f1c0ea814b00161e4400287c703aa1a8440d8b6a8017000c59e8003000a002c00987bb00720c5c00880968027001401a8003001632a4659820b12ae005c69980b300262bc200bc0390009004e1678ad6801f000415e834b035a3a8c0cf89a48017000c02c40098f5a0002003c00300dd001602280038f5e000600281410012000c00c8005000208740b0816d0222001c005820b1cb6003c2c8824f0156146c333873f00620e1c4968013036e147c733878101760304068814703c225a446b893b046a08e4011814301ba16ec2e28eb703360bb4064857f088a14cc0be80bd10b5004e001801b0031001e0018019000200140938013000e0a3c0b681610012003c28d8031125a396c127821d0222024c5ec81f3147d004e0008003003200240028127061606b400b8270800700042d480010222002c1058005043a05840b68077000602c4049865f0e1e004c28d800f001a088c0db82c70a3e02b409980eb01e224b40ed893d003a093c1cd82a70e7e051c0a1828706e2131200ec66b0015004e0b6870f0cbe082c61582c900620e1c483892d003a06dc28f8133018203c405d81db12de10bc0bd88c100460b6c2dd815b017a098c299857f0b06078400981af0c4d007630f86e90ada153c636824e802706dc08e83e31c85002e00281288003002c78d80130ba20002009c00b0026007200fc6a70ac2009424587ba8027002c00f804d000a04a4036806b0d4e3c6c004816f067e004c00b81ad1ce20cac5e6401f8016006c00ec01900030124000401b800a002474e81288017002c002815d10322a2c195801a8017001440c8129041605240ae800900162d4c28f801d0ba22aac1388ae5058e007c335810e803f07e4002815d0d5e20645a98129118a24b44ac86650f7614e42d6866b171d00760028819001206b41aa80170032006e1a38000802f0014094816f07b2003c64b88f708260adc0c18ba9002d002e0028009025238a400c80011032002a00bc1070075003e72d8046801b0f4c62e400b800a0d1a004c0050215001e141836902c100160028019000e082c01a8ef7008e0024005818700c60ebc14c8257074630ac055824f05de146c14783230cce) (q (ReplayFast.packedGroup 4 0x3e00780130281000671a800080432f1c000401f9e4e000200ec2e70001006e1c980008033079c000401786960002009c01300163a7c007811280270394007c0010f5a002c0078013025200041a6839304162f1c1e98e3518e6085c173840f0196068406340138002002c007839300260f4c067810a802704a4007c0010f5e01bc000800b001e08f400e401180020af41c98bc707a63262005c00b002e004400180248023002c00880170026009a008c0170282000400c8011000900660898017800a006c00580191ace00ac00b8ca9003d005e005801b003200ac40d8016803f20640174019800e002c00d8003000a006401b80308033006c0058019000a0f64005830b04e9006640d80188037002c010801f0006006a010c0090002003c01e801f000a082c0108e8b0052020403382cf0216008c02680e300d50086010800f80060014007805900dd007e0008005003e0a141ec810b036a1ffa00fc005005a007c085402d83c6141c0b5802c806332bc54e402f95160ccc555402b99860ccc738402780ea0c64040402596120cbc54e401d8f5e403200dcad7063e29f200ccaa3063a2b7200bcaa306662a0a005c01d0032006c026800500163a2c00b81411ce21594105851f00da01ac35380270102038416787bb12b2255c01280ac804f) (ReplayFast.packedGroup 3 0x2000c0cd400180120004002801500021f1c3c880930016001c0ea8010800f001440280ff0001001600080290d4201aa000c0070016005c002800d001e09cc08583d300020e443ff84fd053a1d92007c003001e005c0058005001a011c6b3820b05a20c5c3dd895707923a7c40d800f00e60bea006c819001e002c01a827302de042c0a48aab13960f4c009800d15ca3b844d68b530e7a046a00bc0030046005c0a080030046005c0058e9f0225005e005800f0036005c01083d3016e000400f801d0032009468a87fc804b00d4335810a80470394001804b0015004e1e7824d0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2439571 : (runProg 6 (evenMask 217) (s2439571,get4 s2439571 0) p2439571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1594 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h42 h58 h59 h64 h115 h122
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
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
  have good : Claims4 f s2439571 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3261 u125 125) u128 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z925,Z3959,Z925,Z925⟩,Z1616,Z2388⟩,⟨⟨(R u71 Z301 71),Z3437,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1116 7),Z4023,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1824,Z2583⟩,⟨⟨Z527,Z3658,Z527,Z527⟩,⟨(R (R Z1370 u89 89) u123 123),Z4087,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,Z2011,Z2754⟩,⟨⟨(R u71 Z714 71),Z3889,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1485,Z4151,Z1485,Z1485⟩,Z2261,Z2898⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u64 Z3279 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z990,Z3975,Z990,Z990⟩,(R u1 Z1649 1),Z2415⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3517,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1155 71),Z4039,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1852,Z2649⟩,⟨⟨Z566,Z3776,Z566,Z566⟩,⟨Z1386,Z4103,Z1386,Z1386⟩,(R u57 Z2078 57),Z2787⟩,⟨⟨Z771,Z3909,Z771,Z771⟩,⟨Z1518,Z4167,Z1518,Z1518⟩,Z2300,(R u122 (R u121 Z2975 121) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3331,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1034,Z3991,Z1034,Z1034⟩,Z1727,Z2463⟩,⟨⟨Z427,Z3570,Z427,Z427⟩,⟨Z1212,Z4055,Z1212,Z1212⟩,(R Z1902 u69 69),Z2667⟩,⟨⟨(R Z602 u5 5),Z3823,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1407,(R Z4119 u42 42),Z1407,Z1407⟩,(R Z2191 u59 59),Z2811⟩,⟨⟨(R u1 Z806 1),Z3926,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1549,Z2333,Z3098⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3382,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u6 Z1074 6),Z4007,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1763,(R u57 Z2493 57)⟩,⟨⟨Z484,Z3610,Z484,Z484⟩,⟨(R Z1295 u58 58),(R Z4071 u115 115),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1952,Z2716⟩,⟨⟨(R u70 Z667 70),Z3863,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1428,Z4135,Z1428,Z1428⟩,Z2231,(R Z2853 u115 115)⟩,⟨⟨Z872,Z3943,Z872,Z872⟩,Z1572,Z2369,(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u64 Z3267 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z947 u115 115),Z3963,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1625,Z2396⟩,⟨⟨(R u71 Z309 71),Z3469,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1124 7),Z4027,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1833,(R Z2590 u113 113)⟩,⟨⟨Z551,Z3721,Z551,Z551⟩,⟨(R (R Z1374 u89 89) u123 123),(R Z4091 u42 42),(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,Z2038,Z2760⟩,⟨⟨(R u71 Z723 71),Z3896,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1490,(R Z4155 u115 115),Z1490,Z1490⟩,Z2267,Z2908⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u64 Z3283 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z999,Z3979,Z999,Z999⟩,(R u65 Z1673 65),Z2420⟩,⟨⟨(R u1 Z370 1),Z3525,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1187,Z4043,Z1187,Z1187⟩,Z1869,Z2653⟩,⟨⟨Z575,Z3783,Z575,Z575⟩,⟨Z1390,(R Z4107 u115 115),Z1390,Z1390⟩,(R u122 Z2155 122),Z2792⟩,⟨⟨Z778,Z3913,Z778,Z778⟩,Z1523,Z2306,(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨Z163,Z3339,Z163,Z163⟩,⟨Z1041,Z3995,Z1041,Z1041⟩,Z1741,Z2470⟩,⟨⟨Z451,Z3577,Z451,Z451⟩,⟨(R u57 Z1223 57),Z4059,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1923 6),Z2687⟩,⟨⟨Z616,Z3833,Z616,Z616⟩,⟨Z1411,Z4123,Z1411,Z1411⟩,(R Z2196 u59 59),Z2818⟩,⟨⟨(R u65 Z830 65),Z3930,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1555,Z2356,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3390,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1089 70),Z4011,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1777,(R u57 Z2502 57)⟩,⟨⟨Z496,Z3621,Z496,Z496⟩,⟨Z1322,Z4075,Z1322,Z1322⟩,(R u7 Z1978 7),Z2725⟩,⟨⟨(R u70 Z674 70),Z3873,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1453,Z4139,Z1453,Z1453⟩,Z2242,(R Z2857 u115 115)⟩,⟨⟨Z884,Z3947,Z884,Z884⟩,Z1578,Z2376,(R u122 Z3203 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u64 Z3271 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z954,(R Z3967 u115 115),Z954,Z954⟩,(R Z1635 u128 128),Z2404⟩,⟨⟨(R u71 Z313 71),Z3488,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1139 71),Z4031,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1841,Z2613⟩,⟨⟨Z555,Z3735,Z555,Z555⟩,⟨Z1378,Z4095,Z1378,Z1378⟩,Z2048,Z2770⟩,⟨⟨(R u71 Z730 71),Z3900,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1505,Z4159,Z1505,Z1505⟩,Z2276,(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z88,Z3317,Z88,Z88⟩,⟨Z1003,Z3983,Z1003,Z1003⟩,Z1696,Z2425⟩,⟨⟨(R u1 Z386 1),Z3548,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1194,Z4047,Z1194,Z1194⟩,Z1884,Z2657⟩,⟨⟨Z579,Z3789,Z579,Z579⟩,⟨Z1394,Z4111,Z1394,Z1394⟩,(R u122 Z2162 122),Z2797⟩,⟨⟨Z787,(R Z3917 u42 42),Z787,Z787⟩,Z1534,(R Z2324 u105 105),(R u122 Z2998 122)⟩⟩,⟨⟨⟨Z189,Z3355,Z189,Z189⟩,⟨(R Z1051 u69 69),Z3999,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1745,Z2479⟩,⟨⟨Z468,Z3589,Z468,Z468⟩,⟨(R u57 Z1231 57),Z4063,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1940 70),Z2691⟩,⟨⟨(R Z627 u69 69),Z3840,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1415,Z4127,Z1415,Z1415⟩,(R (R Z2219 u105 105) u123 123),Z2824⟩,⟨⟨Z849,Z3934,Z849,Z849⟩,Z1563,Z2360,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3413,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1097 70),Z4015,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1799,Z2548⟩,⟨⟨Z506,Z3635,Z506,Z506⟩,⟨Z1339,(R Z4079 u42 42),Z1339,Z1339⟩,(R u71 Z1994 71),Z2736⟩,⟨⟨Z686,Z3877,Z686,Z686⟩,⟨Z1468,Z4143,Z1468,Z1468⟩,Z2253,Z2882⟩,⟨⟨Z897,Z3951,Z897,Z897⟩,Z1585,Z2380,(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u64 Z3275 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z977,Z3971,Z977,Z977⟩,(R Z1639 u128 128),Z2411⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3508,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1148 71),Z4035,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1848,(R Z2619 u59 59)⟩,⟨⟨Z560,Z3756,Z560,Z560⟩,⟨Z1382,Z4099,Z1382,Z1382⟩,Z2059,Z2780⟩,⟨⟨Z758,Z3905,Z758,Z758⟩,⟨Z1511,Z4163,Z1511,Z1511⟩,Z2287,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3321,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1022,Z3987,Z1022,Z1022⟩,Z1721,Z2433⟩,⟨⟨(R u65 Z405 65),Z3564,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1202,Z4051,Z1202,Z1202⟩,Z1892,Z2661⟩,⟨⟨Z590,Z3803,Z590,Z590⟩,⟨Z1403,(R Z4115 u42 42),Z1403,Z1403⟩,Z2179,Z2804⟩,⟨⟨(R u1 Z795 1),Z3922,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1541,(R (R Z2328 u105 105) u125 125),(R u64 Z3071 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3375,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1063 6),(R Z4003 u115 115),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1751,(R Z2485 u128 128)⟩,⟨⟨Z477,Z3598,Z477,Z477⟩,⟨(R Z1291 u58 58),Z4067,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1947 70),(R Z2695 u115 115)⟩,⟨⟨(R u6 Z650 6),Z3859,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1420,Z4131,Z1420,Z1420⟩,Z2223,Z2840⟩,⟨⟨Z860,Z3938,Z860,Z860⟩,Z1567,Z2365,Z3158⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3424,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u70 Z1103 70),Z4019,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1810,(R Z2565 u58 58)⟩,⟨⟨Z519,Z3651,Z519,Z519⟩,⟨(R Z1347 u59 59),Z4083,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z2002 71),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z700 7),Z3883,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z4147 u115 115),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2257,Z2891⟩,⟨⟨Z907,Z3955,Z907,Z907⟩,(R u64 Z1594 64),Z2384,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3263 u123 123) u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z926,Z3960,Z926,Z926⟩,Z1618,Z2393⟩,⟨⟨(R u71 Z302 71),Z3441,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1118 7),Z4024,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1828,(R u122 Z2585 122)⟩,⟨⟨Z529,Z3696,Z529,Z529⟩,⟨(R (R Z1371 u89 89) u123 123),Z4088,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z2016,Z2755⟩,⟨⟨(R u71 Z717 71),Z3891,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1486,Z4152,Z1486,Z1486⟩,Z2262,Z2904⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u64 Z3280 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z992,Z3976,Z992,Z992⟩,(R u1 Z1653 1),Z2416⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3519,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1156 71),Z4040,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1860,Z2650⟩,⟨⟨Z567,Z3778,Z567,Z567⟩,⟨Z1387,Z4104,Z1387,Z1387⟩,(R u57 Z2080 57),Z2788⟩,⟨⟨Z772,Z3910,Z772,Z772⟩,Z1519,Z2301,(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨Z141,Z3333,Z141,Z141⟩,⟨Z1035,Z3992,Z1035,Z1035⟩,Z1730,Z2465⟩,⟨⟨Z433,Z3572,Z433,Z433⟩,⟨Z1213,Z4056,Z1213,Z1213⟩,Z1905,Z2684⟩,⟨⟨Z609,Z3826,Z609,Z609⟩,⟨Z1408,(R Z4120 u42 42),Z1408,Z1408⟩,(R Z2193 u59 59),Z2812⟩,⟨⟨Z814,(R Z3927 u115 115),Z814,Z814⟩,Z1550,Z2337,(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3384,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1076 6),Z4008,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1768,(R u57 Z2496 57)⟩,⟨⟨Z490,Z3613,Z490,Z490⟩,⟨Z1312,Z4072,Z1312,Z1312⟩,Z1958,Z2719⟩,⟨⟨(R u70 Z668 70),Z3864,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1439,Z4136,Z1439,Z1439⟩,Z2232,(R Z2854 u115 115)⟩,⟨⟨Z873,Z3944,Z873,Z873⟩,Z1573,Z2371,(R Z3183 u58 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3268 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z949 u115 115),Z3964,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1627,Z2398⟩,⟨⟨(R u71 Z310 71),Z3477,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1127 7),Z4028,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1835,Z2597⟩,⟨⟨Z552,Z3722,Z552,Z552⟩,⟨Z1375,Z4092,Z1375,Z1375⟩,Z2042,Z2761⟩,⟨⟨(R u71 Z726 71),Z3897,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1494,(R Z4156 u115 115),Z1494,Z1494⟩,Z2268,(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u64 Z3284 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1000,Z3980,Z1000,Z1000⟩,(R u65 Z1679 65),Z2421⟩,⟨⟨(R u1 Z373 1),Z3545,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1190,Z4044,Z1190,Z1190⟩,Z1880,Z2654⟩,⟨⟨Z576,Z3784,Z576,Z576⟩,⟨Z1391,Z4108,Z1391,Z1391⟩,(R u122 Z2157 122),Z2793⟩,⟨⟨Z781,Z3914,Z781,Z781⟩,Z1528,Z2311,(R u122 (R u121 Z2980 121) 122)⟩⟩,⟨⟨⟨Z164,Z3341,Z164,Z164⟩,⟨Z1043,Z3996,Z1043,Z1043⟩,Z1742,Z2472⟩,⟨⟨Z459,Z3578,Z459,Z459⟩,⟨(R u57 Z1225 57),Z4060,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1924 6),Z2688⟩,⟨⟨Z619,Z3835,Z619,Z619⟩,⟨Z1412,Z4124,Z1412,Z1412⟩,Z2203,Z2819⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3931,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1558,Z2357,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3403,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1091 70),Z4012,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1783,(R u57 Z2503 57)⟩,⟨⟨Z500,Z3627,Z500,Z500⟩,⟨Z1328,Z4076,Z1328,Z1328⟩,(R u71 Z1988 71),Z2726⟩,⟨⟨(R u70 Z676 70),Z3874,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1456,Z4140,Z1456,Z1456⟩,Z2243,(R Z2858 u115 115)⟩,⟨⟨Z894,Z3948,Z894,Z894⟩,Z1579,Z2377,(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u64 Z3272 64),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z973,(R Z3968 u115 115),Z973,Z973⟩,(R Z1636 u128 128),Z2406⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3491,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1142 71),Z4032,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1842,(R Z2615 u59 59)⟩,⟨⟨Z556,Z3737,Z556,Z556⟩,⟨Z1379,(R Z4096 u115 115),Z1379,Z1379⟩,Z2049,Z2771⟩,⟨⟨(R u71 Z732 71),Z3901,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1508,Z4160,Z1508,Z1508⟩,Z2281,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3318,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1004,Z3984,Z1004,Z1004⟩,Z1705,Z2427⟩,⟨⟨Z391,Z3550,Z391,Z391⟩,⟨Z1196,Z4048,Z1196,Z1196⟩,Z1886,Z2658⟩,⟨⟨Z580,Z3791,Z580,Z580⟩,⟨Z1395,Z4112,Z1395,Z1395⟩,(R Z2165 u105 105),Z2800⟩,⟨⟨Z789,(R Z3918 u42 42),Z789,Z789⟩,Z1535,(R (R Z2325 u105 105) u125 125),Z3052⟩⟩,⟨⟨⟨Z190,Z3357,Z190,Z190⟩,⟨(R Z1053 u69 69),Z4000,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1746,(R Z2482 u128 128)⟩,⟨⟨Z469,Z3591,Z469,Z469⟩,⟨(R u57 Z1232 57),Z4064,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1941 70),Z2692⟩,⟨⟨(R Z628 u69 69),Z3841,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1417,Z4128,Z1417,Z1417⟩,(R (R Z2220 u105 105) u123 123),Z2834⟩,⟨⟨Z854,Z3935,Z854,Z854⟩,Z1564,Z2361,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3415,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1099 70),Z4016,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1800,Z2560⟩,⟨⟨Z507,Z3641,Z507,Z507⟩,⟨(R Z1344 u59 59),Z4080,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z1997 71),Z2742⟩,⟨⟨(R u7 Z691 7),Z3880,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4144,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2254,Z2886⟩,⟨⟨Z898,Z3952,Z898,Z898⟩,Z1586,Z2381,(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u64 Z3276 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z981,Z3972,Z981,Z981⟩,Z1640,Z2412⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3509,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1150 71),Z4036,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1849,(R Z2620 u59 59)⟩,⟨⟨Z561,Z3757,Z561,Z561⟩,⟨Z1383,Z4100,Z1383,Z1383⟩,Z2060,Z2781⟩,⟨⟨Z761,Z3906,Z761,Z761⟩,⟨Z1514,Z4164,Z1514,Z1514⟩,Z2289,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3325,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1025 u5 5),Z3988,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1722,Z2434⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3566,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1204,(R Z4052 u42 42),Z1204,Z1204⟩,Z1895,Z2662⟩,⟨⟨Z596,Z3805,Z596,Z596⟩,⟨Z1404,(R Z4116 u42 42),Z1404,Z1404⟩,Z2183,Z2805⟩,⟨⟨(R u1 Z798 1),Z3923,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1545,Z2329,(R (R Z3076 u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3376,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u6 Z1069 6),(R Z4004 u115 115),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1752,(R Z2486 u128 128)⟩,⟨⟨Z478,Z3602,Z478,Z478⟩,⟨(R Z1292 u58 58),Z4068,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1949 70),(R Z2696 u115 115)⟩,⟨⟨(R u6 Z651 6),Z3860,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1421,Z4132,Z1421,Z1421⟩,Z2228,Z2841⟩,⟨⟨Z863,Z3939,Z863,Z863⟩,Z1569,Z2366,(R u64 Z3160 64)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3425,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1105,Z4020,Z1105,Z1105⟩,Z1820,(R Z2566 u58 58)⟩,⟨⟨Z521,Z3652,Z521,Z521⟩,⟨(R Z1348 u59 59),(R Z4084 u115 115),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z2003 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 Z701 7),Z3884,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4148,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2258,Z2892⟩,⟨⟨Z913,Z3956,Z913,Z913⟩,Z1608,Z2385,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u64 Z3265 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z929,Z3961,Z929,Z929⟩,Z1619,Z2394⟩,⟨⟨(R u71 Z303 71),Z3445,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1120 7),Z4025,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1830,Z2586⟩,⟨⟨Z542,Z3716,Z542,Z542⟩,⟨(R (R Z1372 u89 89) u123 123),Z4089,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z2028,Z2758⟩,⟨⟨(R u71 Z720 71),Z3892,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1487,(R Z4153 u115 115),Z1487,Z1487⟩,Z2264,(R Z2906 u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u64 Z3281 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z996,Z3977,Z996,Z996⟩,Z1661,Z2418⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3521,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1158,Z4041,Z1158,Z1158⟩,Z1863,Z2651⟩,⟨⟨Z570,Z3780,Z570,Z570⟩,⟨Z1388,Z4105,Z1388,Z1388⟩,(R u57 Z2081 57),Z2790⟩,⟨⟨Z775,Z3911,Z775,Z775⟩,Z1520,Z2302,(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨Z161,Z3335,Z161,Z161⟩,⟨Z1037,(R Z3993 u42 42),Z1037,Z1037⟩,Z1733,Z2466⟩,⟨⟨(R Z443 u42 42),Z3574,(R Z443 u42 42),(R Z443 u42 42)⟩,⟨Z1214,(R Z4057 u115 115),Z1214,Z1214⟩,(R u6 Z1912 6),Z2685⟩,⟨⟨Z610,Z3828,Z610,Z610⟩,⟨Z1409,(R Z4121 u42 42),Z1409,Z1409⟩,(R Z2194 u59 59),Z2813⟩,⟨⟨(R u65 Z821 65),(R Z3928 u115 115),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1552,Z2339,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3385,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1077 6),Z4009,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1773,(R u57 Z2497 57)⟩,⟨⟨Z493,Z3615,Z493,Z493⟩,⟨(R u122 Z1314 122),Z4073,(R u122 Z1314 122),(R u122 Z1314 122)⟩,(R u7 Z1973 7),Z2721⟩,⟨⟨(R u70 Z670 70),Z3866,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1450,Z4137,Z1450,Z1450⟩,Z2233,(R Z2855 u115 115)⟩,⟨⟨Z875,Z3945,Z875,Z875⟩,Z1575,Z2372,(R u122 Z3201 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3269 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z950 u115 115),Z3965,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1630,Z2399⟩,⟨⟨(R u71 Z311 71),Z3479,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1129 7),Z4029,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1837,Z2604⟩,⟨⟨Z553,Z3724,Z553,Z553⟩,⟨Z1376,Z4093,Z1376,Z1376⟩,Z2043,Z2762⟩,⟨⟨(R u71 Z727 71),Z3898,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1499,(R Z4157 u115 115),Z1499,Z1499⟩,Z2269,(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u64 Z3288 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1001,Z3981,Z1001,Z1001⟩,(R (R Z1687 u105 105) u113 113),Z2422⟩,⟨⟨(R u1 Z376 1),Z3546,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1191,Z4045,Z1191,Z1191⟩,Z1881,Z2655⟩,⟨⟨Z577,Z3786,Z577,Z577⟩,⟨Z1392,Z4109,Z1392,Z1392⟩,(R u122 Z2160 122),Z2794⟩,⟨⟨Z784,Z3915,Z784,Z784⟩,Z1532,Z2317,(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨Z187,Z3351,Z187,Z187⟩,⟨Z1045,Z3997,Z1045,Z1045⟩,Z1743,Z2474⟩,⟨⟨Z460,Z3579,Z460,Z460⟩,⟨(R u57 Z1226 57),Z4061,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1935 70),Z2689⟩,⟨⟨Z622,Z3837,Z622,Z622⟩,⟨Z1413,Z4125,Z1413,Z1413⟩,Z2214,Z2820⟩,⟨⟨Z845,Z3932,Z845,Z845⟩,Z1561,Z2358,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3408,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1093 70),Z4013,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1795 u115 115),(R u57 Z2505 57)⟩,⟨⟨Z503,Z3632,Z503,Z503⟩,⟨Z1330,Z4077,Z1330,Z1330⟩,(R u71 Z1991 71),Z2729⟩,⟨⟨(R u70 Z677 70),Z3875,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1457,(R Z4141 u115 115),Z1457,Z1457⟩,Z2250,Z2859⟩,⟨⟨Z895,Z3949,Z895,Z895⟩,Z1581,Z2378,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u64 Z3273 64),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z975,Z3969,Z975,Z975⟩,(R Z1637 u128 128),Z2409⟩,⟨⟨Z315,Z3495,Z315,Z315⟩,⟨(R u71 Z1144 71),Z4033,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1846,(R Z2616 u59 59)⟩,⟨⟨Z558,Z3739,Z558,Z558⟩,⟨Z1380,Z4097,Z1380,Z1380⟩,Z2051,Z2776⟩,⟨⟨Z735,Z3902,Z735,Z735⟩,⟨Z1509,Z4161,Z1509,Z1509⟩,Z2283,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3319,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1013,Z3985,Z1013,Z1013⟩,(R Z1715 u42 42),Z2430⟩,⟨⟨(R u65 Z396 65),Z3551,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1198,Z4049,Z1198,Z1198⟩,Z1889,Z2659⟩,⟨⟨Z583,Z3792,Z583,Z583⟩,⟨Z1400,(R Z4113 u42 42),Z1400,Z1400⟩,Z2170,Z2801⟩,⟨⟨Z790,Z3919,Z790,Z790⟩,Z1537,(R Z2326 u125 125),(R u64 Z3069 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3372,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1057,Z4001,Z1057,Z1057⟩,Z1748,Z2483⟩,⟨⟨Z472,Z3593,Z472,Z472⟩,⟨Z1269,Z4065,Z1269,Z1269⟩,(R u70 Z1944 70),Z2693⟩,⟨⟨Z633,Z3854,Z633,Z633⟩,⟨Z1418,Z4129,Z1418,Z1418⟩,(R Z2221 u123 123),Z2835⟩,⟨⟨Z856,Z3936,Z856,Z856⟩,Z1565,Z2362,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3417,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1100 70),Z4017,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1801,(R Z2562 u58 58)⟩,⟨⟨Z510,Z3644,Z510,Z510⟩,⟨(R Z1345 u59 59),Z4081,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z1999 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u7 Z694 7),Z3881,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4145,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2255,Z2888⟩,⟨⟨Z902,Z3953,Z902,Z902⟩,Z1587,Z2382,Z3231⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u64 Z3277 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z986,Z3973,Z986,Z986⟩,(R u1 Z1644 1),Z2413⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3512,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1152 71),(R Z4037 u42 42),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1850,Z2647⟩,⟨⟨Z564,Z3763,Z564,Z564⟩,⟨Z1384,Z4101,Z1384,Z1384⟩,Z2061,Z2782⟩,⟨⟨Z763,Z3907,Z763,Z763⟩,⟨Z1516,Z4165,Z1516,Z1516⟩,Z2297,(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3327,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1027 u5 5),Z3989,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1724,Z2435⟩,⟨⟨Z421,Z3568,Z421,Z421⟩,⟨Z1207,Z4053,Z1207,Z1207⟩,(R Z1900 u69 69),Z2663⟩,⟨⟨Z599,Z3806,Z599,Z599⟩,⟨Z1405,(R (R Z4117 u42 42) u115 115),Z1405,Z1405⟩,Z2185,Z2806⟩,⟨⟨(R u1 Z802 1),Z3924,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1546,Z2331,(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3378,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1071 6),Z4005,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1754,(R Z2487 u128 128)⟩,⟨⟨Z480,Z3606,Z480,Z480⟩,⟨(R Z1293 u58 58),Z4069,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1950 70),(R Z2697 u115 115)⟩,⟨⟨(R u70 Z661 70),Z3861,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1425,Z4133,Z1425,Z1425⟩,Z2229,Z2846⟩,⟨⟨Z866,Z3940,Z866,Z866⟩,Z1570,Z2367,(R u64 Z3172 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3427,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1110,(R Z4021 u42 42),Z1110,Z1110⟩,Z1822,(R Z2567 u58 58)⟩,⟨⟨Z522,Z3653,Z522,Z522⟩,⟨Z1354,Z4085,Z1354,Z1354⟩,(R u71 Z2004 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z703 7),Z3887,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1481,Z4149,Z1481,Z1481⟩,Z2259,Z2895⟩,⟨⟨Z916,(R Z3957 u42 42),Z916,Z916⟩,Z1614,Z2386,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u64 Z3266 64),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z935,Z3962,Z935,Z935⟩,Z1621,Z2395⟩,⟨⟨(R u71 Z308 71),Z3446,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1122 7),(R Z4026 u115 115),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1831,(R u122 Z2587 122)⟩,⟨⟨Z550,Z3718,Z550,Z550⟩,⟨(R Z1373 u123 123),Z4090,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z2035,Z2759⟩,⟨⟨(R u71 Z721 71),Z3895,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1488,(R Z4154 u115 115),Z1488,Z1488⟩,Z2266,(R Z2907 u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u64 Z3282 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z998,Z3978,Z998,Z998⟩,(R u65 Z1670 65),Z2419⟩,⟨⟨Z368,Z3524,Z368,Z368⟩,⟨Z1163,(R Z4042 u115 115),Z1163,Z1163⟩,Z1866,Z2652⟩,⟨⟨Z574,Z3782,Z574,Z574⟩,⟨Z1389,Z4106,Z1389,Z1389⟩,(R u57 Z2083 57),Z2791⟩,⟨⟨Z777,Z3912,Z777,Z777⟩,Z1522,Z2304,(R u122 (R u121 Z2978 121) 122)⟩⟩,⟨⟨⟨Z162,Z3337,Z162,Z162⟩,⟨Z1039,(R Z3994 u42 42),Z1039,Z1039⟩,Z1736,Z2468⟩,⟨⟨Z450,Z3575,Z450,Z450⟩,⟨(R u57 Z1220 57),Z4058,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u6 Z1918 6),Z2686⟩,⟨⟨Z612,Z3830,Z612,Z612⟩,⟨Z1410,(R Z4122 u42 42),Z1410,Z1410⟩,(R Z2195 u59 59),Z2817⟩,⟨⟨(R u65 Z824 65),Z3929,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1553,(R Z2351 u42 42),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3386,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1086 70),Z4010,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1774,(R u57 Z2499 57)⟩,⟨⟨Z495,Z3620,Z495,Z495⟩,⟨(R Z1316 u89 89),Z4074,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u7 Z1977 7),Z2722⟩,⟨⟨(R u70 Z673 70),Z3868,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1451,Z4138,Z1451,Z1451⟩,Z2240,Z2856⟩,⟨⟨Z882,Z3946,Z882,Z882⟩,Z1576,Z2374,(R u122 Z3202 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3270 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z951,Z3966,Z951,Z951⟩,Z1634,Z2401⟩,⟨⟨(R u71 Z312 71),Z3486,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1130 7),Z4030,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1839,Z2610⟩,⟨⟨Z554,Z3733,Z554,Z554⟩,⟨Z1377,Z4094,Z1377,Z1377⟩,Z2045,Z2764⟩,⟨⟨(R u71 Z729 71),Z3899,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1500,Z4158,Z1500,Z1500⟩,Z2273,(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u64 Z3289 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1002,Z3982,Z1002,Z1002⟩,Z1693,Z2424⟩,⟨⟨(R u1 Z377 1),Z3547,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1193,Z4046,Z1193,Z1193⟩,Z1883,Z2656⟩,⟨⟨Z578,Z3787,Z578,Z578⟩,⟨Z1393,Z4110,Z1393,Z1393⟩,Z2161,Z2796⟩,⟨⟨Z786,Z3916,Z786,Z786⟩,Z1533,(R (R Z2323 u105 105) u125 125),(R u122 (R u121 Z2982 121) 122)⟩⟩,⟨⟨⟨Z188,Z3352,Z188,Z188⟩,⟨Z1048,Z3998,Z1048,Z1048⟩,Z1744,Z2476⟩,⟨⟨Z463,Z3582,Z463,Z463⟩,⟨(R u57 Z1229 57),Z4062,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1938 70),Z2690⟩,⟨⟨Z625,Z3839,Z625,Z625⟩,⟨Z1414,(R Z4126 u115 115),Z1414,Z1414⟩,(R (R Z2217 u105 105) u123 123),Z2823⟩,⟨⟨Z847,Z3933,Z847,Z847⟩,Z1562,Z2359,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3412,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1095 70),Z4014,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1798 u115 115),Z2541⟩,⟨⟨Z504,Z3633,Z504,Z504⟩,⟨Z1336,Z4078,Z1336,Z1336⟩,(R u71 Z1993 71),Z2730⟩,⟨⟨(R u70 Z679 70),Z3876,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1462,Z4142,Z1462,Z1462⟩,Z2251,(R u64 Z2868 64)⟩,⟨⟨Z896,Z3950,Z896,Z896⟩,Z1584,Z2379,(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u64 Z3274 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,Z3970,Z976,Z976⟩,(R Z1638 u128 128),Z2410⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3501,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1146 71),Z4034,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1847,(R Z2618 u59 59)⟩,⟨⟨Z559,Z3746,Z559,Z559⟩,⟨Z1381,Z4098,Z1381,Z1381⟩,Z2054,Z2777⟩,⟨⟨Z739,Z3904,Z739,Z739⟩,⟨Z1510,Z4162,Z1510,Z1510⟩,Z2285,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3320,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1019,Z3986,Z1019,Z1019⟩,Z1720,Z2432⟩,⟨⟨(R u65 Z399 65),Z3563,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1200,Z4050,Z1200,Z1200⟩,Z1890,Z2660⟩,⟨⟨Z586,Z3801,Z586,Z586⟩,⟨Z1402,(R Z4114 u42 42),Z1402,Z1402⟩,Z2175,Z2802⟩,⟨⟨Z792,Z3920,Z792,Z792⟩,Z1538,(R (R Z2327 u105 105) u125 125),(R u64 Z3070 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3373,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1060 6),Z4002,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1749,(R Z2484 u128 128)⟩,⟨⟨Z474,Z3596,Z474,Z474⟩,⟨Z1274,(R Z4066 u42 42),Z1274,Z1274⟩,(R u70 Z1946 70),(R Z2694 u115 115)⟩,⟨⟨(R u6 Z638 6),Z3858,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1419,Z4130,Z1419,Z1419⟩,(R (R Z2222 u105 105) u123 123),Z2836⟩,⟨⟨Z858,Z3937,Z858,Z858⟩,Z1566,Z2363,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3422,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1102 70),Z4018,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1808,(R Z2563 u58 58)⟩,⟨⟨Z516,Z3645,Z516,Z516⟩,⟨(R Z1346 u59 59),Z4082,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z2000 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u7 Z697 7),Z3882,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1478 u125 125),Z4146,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2256,Z2889⟩,⟨⟨Z905,Z3954,Z905,Z905⟩,Z1589,Z2383,(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u64 Z3278 64),Z35,Z35⟩,⟨Z987,Z3974,Z987,Z987⟩,(R u1 Z1647 1),Z2414⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3515,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1153 71),Z4038,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1851,Z2648⟩,⟨⟨Z565,Z3775,Z565,Z565⟩,⟨Z1385,(R Z4102 u42 42),Z1385,Z1385⟩,(R u57 Z2076 57),Z2783⟩,⟨⟨Z769,Z3908,Z769,Z769⟩,⟨Z1517,Z4166,Z1517,Z1517⟩,Z2299,(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3328,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,Z3990,Z1032,Z1032⟩,Z1725,Z2462⟩,⟨⟨Z424,Z3569,Z424,Z424⟩,⟨Z1210,Z4054,Z1210,Z1210⟩,(R Z1901 u69 69),Z2665⟩,⟨⟨(R Z601 u5 5),Z3817,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1406,(R Z4118 u42 42),Z1406,Z1406⟩,Z2188,Z2807⟩,⟨⟨(R u1 Z804 1),Z3925,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1547,Z2332,(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3380,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1073 6),Z4006,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1760,(R u57 Z2490 57)⟩,⟨⟨Z481,Z3609,Z481,Z481⟩,⟨(R Z1294 u58 58),Z4070,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1951 70),Z2700⟩,⟨⟨(R u70 Z664 70),Z3862,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1427,(R Z4134 u115 115),Z1427,Z1427⟩,Z2230,Z2847⟩,⟨⟨Z868,Z3941,Z868,Z868⟩,Z1571,Z2368,(R u64 Z3173 64)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3433,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1113 7),Z4022,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1823,(R u122 Z2581 122)⟩,⟨⟨Z526,Z3656,Z526,Z526⟩,⟨Z1365,Z4086,Z1365,Z1365⟩,Z2005,Z2753⟩,⟨⟨(R u7 Z706 7),Z3888,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1482,Z4150,Z1482,Z1482⟩,Z2260,Z2897⟩,⟨⟨Z919,(R Z3958 u42 42),Z919,Z919⟩,Z1615,Z2387,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2439571 ok2439571)
