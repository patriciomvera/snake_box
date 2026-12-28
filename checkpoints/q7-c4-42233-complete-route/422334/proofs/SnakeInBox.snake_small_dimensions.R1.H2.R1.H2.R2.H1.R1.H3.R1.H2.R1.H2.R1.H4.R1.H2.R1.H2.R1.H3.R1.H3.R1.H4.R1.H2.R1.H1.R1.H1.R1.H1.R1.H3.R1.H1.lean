import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2398691 : Store4 := (node (node (node (node (node (lf 286739) (lf 35738222026805) (lf 16040648871) (lf 3375473)) (node (lf 981871590655615122) (lf 9445602264933595545776) (lf 111225898279995991999184944) (lf 117659824472116)) (node (lf 96218610196643) (lf 62127843434569) (lf 14093889002893308837950) (lf 123159932829786)) (node (lf 132503030849705) (lf 68725987057749) (lf 3162383) (lf 132503030849705))) (node (node (lf 385055) (lf 106115557187757) (lf 13355938164705535279146) (lf 3219847)) (node (lf 14832607389) (lf 13490512067) (lf 958515) (lf 131953610063926)) (node (lf 828755251310133384) (lf 6107619411) (lf 70927023743073) (lf 138554572243056)) (node (lf 103916265447589) (lf 139103053717709) (lf 3178789) (lf 103916265447589))) (node (node (lf 84672462880915) (lf 9298023808194401697948) (lf 15906726061) (lf 1490998)) (node (lf 14966841503) (lf 58829979607107) (lf 7986667575) (lf 116561118134336)) (node (lf 90673421238059478307651620) (lf 14899929286) (lf 141304358904033) (lf 90673421238059478307651620)) (node (lf 104465954168982) (lf 140202833862871) (lf 3522869) (lf 104465954168982))) (node (node (lf 118209782145171) (lf 69823216672799) (lf 132507192090831) (lf 105564391079976)) (node (lf 11476967587) (lf 1695823) (lf 1794235) (lf 139651399532616)) (node (lf 7449600047) (lf 52233044189259) (lf 3162371) (lf 7449600047)) (node (lf 136902151184565) (lf 141302345474257) (lf 3342661) (lf 136902151184565)))) (node (node (node (lf 1597587) (lf 33539064504365) (lf 1622182) (lf 3359091)) (node (lf 2214830101) (lf 6644392003) (lf 141303419363565) (lf 131953475846196)) (node (lf 12282306727) (lf 12396716465226540220488) (lf 141304358887647) (lf 138553095848026)) (node (lf 864788446912544936) (lf 68725718556701) (lf 3293455) (lf 864788446912544936))) (node (node (lf 1433759) (lf 139100906021045) (lf 68727060930667) (lf 3441021)) (node (lf 6375612447) (lf 14430036163) (lf 8389599349) (lf 105565599039546)) (node (lf 58827831861283) (lf 5704933397) (lf 70926889590881) (lf 139654889193596)) (node (lf 101167217803412) (lf 1826911) (lf 3227943) (lf 101167217803412))) (node (node (lf 46732801187861) (lf 35738356244535) (lf 16980484301) (lf 1736788)) (node (lf 1297071879269629980) (lf 7315497035) (lf 17181909176) (lf 128655746220096)) (node (lf 15906250925) (lf 122060220711062) (lf 141304224751841) (lf 15906250925)) (node (lf 35737953558581) (lf 122610245099727) (lf 3473719) (lf 35737953558581))) (node (node (lf 1269787) (lf 140200686117039) (lf 16175194287) (lf 119858042454056)) (node (lf 29139809902627) (lf 7449862223) (lf 14020102025498824900668) (lf 128657088397396)) (node (lf 11745452199) (lf 12765570287955625001034) (lf 3227907) (lf 11745452199)) (node (lf 1116998273120780468) (lf 1153045214564941984) (lf 3359067) (lf 1116998273120780468)))) (node (node (node (lf 1638537) (lf 68723570860061) (lf 62129453998121) (lf 3252619)) (node (lf 10805813403) (lf 111063963566275) (lf 1153054011731837104) (lf 102266795671606)) (node (lf 819750800968704162) (lf 132506252353737) (lf 2105473) (lf 136354475212896)) (node (lf 3557187619) (lf 123709890977949) (lf 3277077) (lf 3557187619))) (node (node (lf 1543675923) (lf 106115557138589) (lf 68726792478765) (lf 3359103)) (node (lf 10805829787) (lf 114912455614661) (lf 8389566517) (lf 119859250413626)) (node (lf 837765199746654370) (lf 14765695172) (lf 70926889394241) (lf 837765199746654370)) (node (lf 93696104730989123407855654) (lf 69825498701903) (lf 3244331) (lf 93696104730989123407855654))) (node (node (lf 117110136283283) (lf 69823350956079) (lf 69826572574827) (lf 1917034)) (node (lf 105563922088092) (lf 13758980293) (lf 2072811) (lf 139650862661696)) (node (lf 1433647) (lf 6510272585) (lf 141304224555201) (lf 1433647)) (node (lf 66524816023607) (lf 9371954918371161129118) (lf 3522875) (lf 66524816023607))) (node (node (lf 10404368998033204142098) (lf 140200551833775) (lf 16040943791) (lf 136350717116456)) (node (lf 11611185315) (lf 16040730831) (lf 17249050861) (lf 139652204838996)) (node (lf 16040452263) (lf 999920078253801626) (lf 3547567) (lf 16040452263)) (node (lf 1531963) (lf 7181459523) (lf 3318163) (lf 1531963)))) (node (node (node (lf 1417373) (lf 68723839311901) (lf 61030076801067) (lf 3449251)) (node (lf 12684894365) (lf 13758963909) (lf 1153054011597390000) (lf 117659958689846)) (node (lf 89464347826477860678582308) (lf 1080987069898653896) (lf 70927023841345) (lf 136355146301546)) (node (lf 93091568025198314593337380) (lf 139103322218709) (lf 3195163) (lf 93091568025198314593337380))) (node (node (lf 5570256915) (lf 139100905971885) (lf 16175177963) (lf 3473791)) (node (lf 12819095707) (lf 1663051) (lf 8121147479) (lf 136351925076026)) (node (lf 7315234859) (lf 120960574849172) (lf 141304359002361) (lf 7315234859)) (node (lf 105015777091751) (lf 69825364451359) (lf 3375413) (lf 105015777091751))) (node (node (lf 1237015) (lf 69823216705591) (lf 69826572574767) (lf 2080894)) (node (lf 2886000675) (lf 15906513101) (lf 2089179) (lf 123158724870216)) (node (lf 4228243499) (lf 8120967253) (lf 141303419248833) (lf 4228243499)) (node (lf 66524816023593) (lf 6510338129) (lf 3408193) (lf 66524816023593))) (node (node (lf 120407060603027) (lf 96718788228421268288241696) (lf 1974385) (lf 102266661453876)) (node (lf 12148121765) (lf 16040714439) (lf 2089087) (lf 131955757547606)) (node (lf 62126769446959) (lf 51133398294605) (lf 3244301) (lf 62126769446959)) (node (lf 11584834533905444192282) (lf 1933476) (lf 3391851) (lf 11584834533905444192282))))) (node (node (node (node (lf 548883) (lf 35738222026797) (lf 1949894) (lf 3408241)) (node (lf 2214830107) (lf 9445602264933595480224) (lf 111225898279995991998988336) (lf 119858847760436)) (node (lf 11342766243) (lf 62127843418185) (lf 14093889002892771967038) (lf 128657491050586)) (node (lf 132504104607919) (lf 68725987057741) (lf 3211535) (lf 132504104607919))) (node (node (lf 647199) (lf 106115557187741) (lf 16040960235) (lf 3375485)) (node (lf 8117414157133615939732) (lf 13893181639) (lf 974899) (lf 136351656640566)) (node (lf 828759099802173576) (lf 6107586627) (lf 70927023743041) (lf 139654083887216)) (node (lf 101716973625493) (lf 139103053717661) (lf 3227941) (lf 101716973625493))) (node (node (lf 1220629) (lf 9298010295745849426076) (lf 16980517101) (lf 1523770)) (node (lf 1318945) (lf 981897982156300482) (lf 2039929) (lf 117660629778496)) (node (lf 11611234469) (lf 14899929238) (lf 141304358904001) (lf 11611234469)) (node (lf 101167352037526) (lf 123710025162911) (lf 3359031) (lf 101167352037526))) (node (node (lf 118209782210711) (lf 106115691372719) (lf 132507192090799) (lf 109962437656616)) (node (lf 11476983971) (lf 6376005711) (lf 1144052859522465978) (lf 117661971955796)) (node (lf 11879702699) (lf 52233044189211) (lf 3187075) (lf 11879702699)) (node (lf 136901614280873) (lf 123709890896033) (lf 3457357) (lf 136901614280873)))) (node (node (node (lf 1597603) (lf 33539064504349) (lf 15973531814) (lf 3391859)) (node (lf 4093911069) (lf 13356277955) (lf 141303419347153) (lf 136351522422836)) (node (lf 11745419427) (lf 132506252353743) (lf 17114718431) (lf 139652607492186)) (node (lf 1080969475564880044) (lf 105180088500219139439820828) (lf 3326223) (lf 1080969475564880044))) (node (node (lf 1695903) (lf 139100906021037) (lf 62129722712141) (lf 3473789)) (node (lf 4228112411) (lf 14430101703) (lf 8121131093) (lf 109963645616186)) (node (lf 10994736874783114616866) (lf 51132995624981) (lf 70926889590849) (lf 10994736874783114616866)) (node (lf 103366241058964) (lf 53332690034775) (lf 3457321) (lf 103366241058964))) (node (node (lf 1243039678521843730) (lf 69823350956091) (lf 16980484269) (lf 1753174)) (node (lf 123705863954589) (lf 6241787981) (lf 17181909176) (lf 131954281152576)) (node (lf 12684992677) (lf 6510272597) (lf 141304224751809) (lf 12684992677)) (node (lf 31339772813353) (lf 122610245099679) (lf 3359035) (lf 31339772813353))) (node (node (lf 50031738724379) (lf 140200686117023) (lf 140203907735759) (lf 123156577386536)) (node (lf 29140078370853) (lf 14027448523) (lf 14020102025498824769596) (lf 131955623329876)) (node (lf 12819226795) (lf 12765570287955625000986) (lf 3350935) (lf 12819226795)) (node (lf 1116994424628740264) (lf 9445746397716005126304) (lf 3391835) (lf 1116994424628740264)))) (node (node (node (lf 368669) (lf 35738221977645) (lf 66527500509225) (lf 3375481)) (node (lf 10537361557) (lf 1459212463588810818) (lf 1085498367919390896) (lf 105565330604086)) (node (lf 1384489) (lf 1008921229322191048) (lf 70927023841401) (lf 138553498501216)) (node (lf 3959873587) (lf 121510733455565) (lf 3162391) (lf 3959873587))) (node (node (lf 1812111379) (lf 139101174472885) (lf 68727060930637) (lf 3383707)) (node (lf 10805829783) (lf 110514207752328) (lf 7852433461) (lf 123157785346106)) (node (lf 1053937981860438178) (lf 14765695124) (lf 70926621089857) (lf 1053937981860438178)) (node (lf 93696104730989123407855638) (lf 69825498701855) (lf 3260715) (lf 93696104730989123407855638))) (node (node (lf 117110136348821) (lf 69823350956063) (lf 62129856929871) (lf 1966192)) (node (lf 2617548835) (lf 15906480331) (lf 2072795) (lf 116561655005256)) (node (lf 3288719399) (lf 8120967255) (lf 141303956250849) (lf 3288719399)) (node (lf 35737953542185) (lf 9371950412022486253726) (lf 3277117) (lf 35737953542185))) (node (node (lf 87421711769747) (lf 140200551833759) (lf 17114718415) (lf 138549740404776)) (node (lf 12148056227) (lf 13893198023) (lf 17249050845) (lf 119861129461846)) (node (lf 16040583343) (lf 1810525) (lf 3383707) (lf 16040583343)) (node (lf 11584834534455804051498) (lf 7181459491) (lf 3490145) (lf 11584834534455804051498)))) (node (node (node (lf 1679517) (lf 68723570810925) (lf 58830516477995) (lf 3473785)) (node (lf 14832378013) (lf 14295834821) (lf 974965) (lf 119858981978166)) (node (lf 97318121824421) (lf 6107603027) (lf 70927023808625) (lf 138554169589866)) (node (lf 93091568025198314593337364) (lf 123709890928797) (lf 3244315) (lf 93091568025198314593337364))) (node (node (lf 10134659219) (lf 139100905971869) (lf 132507057873101) (lf 3539327)) (node (lf 14966579355) (lf 50032947060803) (lf 8121147447) (lf 138550948364346)) (node (lf 3288703013) (lf 1761367) (lf 141304358969585) (lf 3288703013)) (node (lf 101717107859607) (lf 69825364418639) (lf 3391797) (lf 101717107859607))) (node (node (lf 1252047977422446610) (lf 69823216705583) (lf 69826438324303) (lf 98967321215016)) (node (lf 3422871587) (lf 14832738501) (lf 2089147) (lf 128656283091016)) (node (lf 7449468971) (lf 8120868937) (lf 9482770506747171700928) (lf 7449468971)) (node (lf 136901614297269) (lf 106390194929471084095471648) (lf 3440961) (lf 136901614297269))) (node (node (lf 102815008776339) (lf 96718788228421268019740704) (lf 62129856946281) (lf 105565196386356)) (node (lf 810742502202319010) (lf 16040845519) (lf 69826438225983) (lf 136353804124246)) (node (lf 62125695672361) (lf 68725718605909) (lf 3260685) (lf 62125695672361)) (node (lf 12550758555) (lf 15839297700) (lf 3457387) (lf 12550758555))))) (node (node (node (node (lf 141841429446674) (lf 35738222026781) (lf 1949862) (lf 3457393)) (node (lf 1946378261) (lf 9445602264933327044768) (lf 111225898279995991730552880) (lf 123157382692916)) (node (lf 100617059377319) (lf 62128917192777) (lf 17249067247) (lf 131956025983066)) (node (lf 132504104607917) (lf 68725987057693) (lf 3244303) (lf 132504104607917))) (node (node (lf 647215) (lf 103916399665325) (lf 1071986469458493610) (lf 3391869)) (node (lf 2214846491) (lf 14430052551) (lf 811059) (lf 138550679928886)) (node (lf 58827831877675) (lf 6107586579) (lf 70927023611969) (lf 138555109113976)) (node (lf 103915996881045) (lf 9298167940976811278492) (lf 3309861) (lf 103915996881045))) (node (node (lf 29139004465171) (lf 9298023808193998979228) (lf 16175177933) (lf 1572928)) (node (lf 53330676293663) (lf 1053955576194228418) (lf 113643749955258445950943288) (lf 119859653066816)) (node (lf 15906218155) (lf 14430027926) (lf 141304358772929) (lf 15906218155)) (node (lf 104465886920854) (lf 140202833862863) (lf 3408183) (lf 104465886920854))) (node (node (lf 100066162565266) (lf 106115691372703) (lf 17114734831) (lf 116559507521576)) (node (lf 93469629776035) (lf 7449747535) (lf 2072701) (lf 119860995244116)) (node (lf 11879702695) (lf 51133398278171) (lf 3195139) (lf 11879702695)) (node (lf 136902151184553) (lf 1153045214564942032) (lf 3178833) (lf 136902151184553)))) (node (node (node (lf 13020446866) (lf 68723570860085) (lf 66528037642313) (lf 3424627)) (node (lf 6241394717) (lf 13624713411) (lf 132507057660081) (lf 138550545711156)) (node (lf 12282290339) (lf 123709085556937) (lf 17114587327) (lf 128657893703776)) (node (lf 3691421747) (lf 123709890978005) (lf 3178773) (lf 3691421747))) (node (node (lf 1695919) (lf 139100906021021) (lf 62129722712109) (lf 3506557)) (node (lf 6375596059) (lf 963883583378350274) (lf 8121131061) (lf 116560715481146)) (node (lf 102815948431523) (lf 6241820693) (lf 70926889525345) (lf 102815948431523)) (node (lf 1499191) (lf 69825498701915) (lf 3162411) (lf 1499191))) (node (node (lf 99516339626131) (lf 35738356211743) (lf 9298240007368015970476) (lf 1785946)) (node (lf 123708011454623) (lf 7315628109) (lf 2039992) (lf 136352327729216)) (node (lf 15906218149) (lf 5839167561) (lf 141304224686305) (lf 15906218149)) (node (lf 66524279136309) (lf 140202699579599) (lf 3391803) (lf 66524279136309))) (node (node (lf 50031738740763) (lf 105015911309487) (lf 140203907735727) (lf 128654135607336)) (node (lf 1315075283132653602) (lf 14027448519) (lf 14020102025498287898684) (lf 136353669906516)) (node (lf 16040452267) (lf 12765561280206010400794) (lf 3449251) (lf 16040452267)) (node (lf 1116998273120780456) (lf 1153045214564843680) (lf 3490139) (lf 1116998273120780456)))) (node (node (node (lf 630813) (lf 68723839311925) (lf 59930565173291) (lf 3408249)) (node (lf 14832345243) (lf 13490495683) (lf 9445818464107209818288) (lf 109963377180726)) (node (lf 26940786663461) (lf 1080978823360118984) (lf 70927023841393) (lf 139653010145376)) (node (lf 1482805) (lf 121510733455517) (lf 3227927) (lf 1482805))) (node (node (lf 3422724115) (lf 139101174472877) (lf 68727060930605) (lf 3408255)) (node (lf 14966595743) (lf 114362699792520) (lf 13724936103172250435636) (lf 128655343566906)) (node (lf 1417261) (lf 14295793812) (lf 70926620958785) (lf 1417261)) (node (lf 93696104703966975552176150) (lf 69825364451415) (lf 3309867) (lf 93696104703966975552176150))) (node (node (lf 98966516703378) (lf 34638576148527) (lf 62129856929839) (lf 2031736)) (node (lf 2885984291) (lf 14027432133) (lf 2072763) (lf 117661166649416)) (node (lf 7449485359) (lf 8120885321) (lf 141303956250817) (lf 7449485359)) (node (lf 66524816023605) (lf 1843297) (lf 3350935) (lf 66524816023605))) (node (node (lf 120407194837147) (lf 1581121) (lf 17114718383) (lf 139649252048936)) (node (lf 11611218085) (lf 16040714443) (lf 141304224653533) (lf 123159664394326)) (node (lf 1450033) (lf 53332555817045) (lf 3178765) (lf 1450033)) (node (lf 11584834534455804051482) (lf 15906414757) (lf 3514795) (lf 11584834534455804051482)))) (node (node (node (lf 1679533) (lf 68723570810909) (lf 13355938164705535475786) (lf 3539321)) (node (lf 12684861589) (lf 14295867589) (lf 958563) (lf 123157516910646)) (node (lf 101716168335525) (lf 5704933443) (lf 70927023808609) (lf 139653681234026)) (node (lf 93091568025196665124454420) (lf 139103322218701) (lf 3277083) (lf 93091568025196665124454420))) (node (node (lf 10403094675) (lf 7084401006900703232156) (lf 132507057873069) (lf 1376296)) (node (lf 12819095703) (lf 58829979623499) (lf 8523800663) (lf 139650460008506)) (node (lf 7315267629) (lf 6376054807) (lf 141304358969569) (lf 7315267629)) (node (lf 105015642742935) (lf 123710025195735) (lf 3424565) (lf 105015642742935))) (node (node (lf 100615985488019) (lf 69823216705567) (lf 69826438324271) (lf 100066832859176)) (node (lf 6644129827) (lf 15906480325) (lf 1925339) (lf 131954818023496)) (node (lf 4228243495) (lf 8120967241) (lf 9482770506746634698944) (lf 4228243495)) (node (lf 136902151184567) (lf 123710025212113) (lf 3522881) (lf 136902151184567))) (node (node (lf 120407194820755) (lf 106115557105825) (lf 62129856946225) (lf 109963242962996)) (node (lf 1368103) (lf 1712209) (lf 14093889002893308969054) (lf 138552827412566)) (node (lf 62126769446957) (lf 68725718605901) (lf 3293453) (lf 62126769446957)) (node (lf 855787295844155546) (lf 1605796) (lf 3342701) (lf 855787295844155546))))) (node (node (node (node (lf 1335443) (lf 68723839311931) (lf 15973531814) (lf 3482023)) (node (lf 6241361947) (lf 5570650179) (lf 111225898279994892218925104) (lf 128654940913716)) (node (lf 11745435815) (lf 12396644407632502292552) (lf 17249067231) (lf 136354072559706)) (node (lf 132504104607913) (lf 68725718556749) (lf 3260687) (lf 132504104607913))) (node (node (lf 148439304618014) (lf 103916399665309) (lf 1941613) (lf 3416479)) (node (lf 4228128799) (lf 13893165251) (lf 13651122103079349665842) (lf 139650191573046)) (node (lf 58827831894059) (lf 1744981) (lf 70926889590897) (lf 139654620758136)) (node (lf 103366442524836) (lf 9298154428528259072156) (lf 3162407) (lf 103366442524836))) (node (node (lf 46732801122323) (lf 1564735) (lf 16175177901) (lf 1638472)) (node (lf 53330676293661) (lf 1053962173398221003) (lf 2097401) (lf 123158187999296)) (node (lf 11879686309) (lf 122060220711062) (lf 141304224751857) (lf 11879686309)) (node (lf 1515577) (lf 140202833862815) (lf 3424567) (lf 1515577))) (node (node (lf 117659959279767) (lf 140200686117047) (lf 16175194319) (lf 117659019165736)) (node (lf 1351717) (lf 7449731147) (lf 14020102025498824900700) (lf 123159530176596)) (node (lf 16040468655) (lf 52232909905995) (lf 3219847) (lf 16040468655)) (node (lf 864792845495992488) (lf 1013431976714698912) (lf 3342673) (lf 864792845495992488)))) (node (node (node (lf 1376393) (lf 68723570860077) (lf 66528037642281) (lf 3342709)) (node (lf 6241361941) (lf 13624729795) (lf 1153054011731837136) (lf 139650057355316)) (node (lf 12282355879) (lf 132506252353741) (lf 1153061708313116862) (lf 131956428636256)) (node (lf 3959857203) (lf 123709890977997) (lf 3227925) (lf 3959857203))) (node (node (lf 13825851550) (lf 106115557138605) (lf 68726792478797) (lf 3539325)) (node (lf 6375596055) (lf 1646665) (lf 8389566549) (lf 117660227125306)) (node (lf 102816082649251) (lf 121510330671253) (lf 70926889525313) (lf 102816082649251)) (node (lf 93694038668630720082395158) (lf 69825498701911) (lf 3195179) (lf 93694038668630720082395158))) (node (node (lf 117108525670547) (lf 69823350956087) (lf 1957999) (lf 1835104)) (node (lf 123708011454621) (lf 100344827939109294114947140) (lf 2089213) (lf 138551351017536)) (node (lf 15906349229) (lf 8120885333) (lf 141304224686273) (lf 15906349229)) (node (lf 35737953558569) (lf 140202699579551) (lf 3440955) (lf 35737953558569))) (node (node (lf 50031738707987) (lf 105015911309471) (lf 16040943823) (lf 131952670539816)) (node (lf 11342749859) (lf 14966989007) (lf 14020088509751603462204) (lf 138552693194836)) (node (lf 12819226791) (lf 12765570287405265141786) (lf 3482023) (lf 12819226791)) (node (lf 1116998273120764072) (lf 1153045214430625952) (lf 3277149) (lf 1116998273120764072)))) (node (node (node (lf 147339658756124) (lf 68723839311917) (lf 59930564976683) (lf 3424633)) (node (lf 10805813397) (lf 14295802051) (lf 1153054011731607728) (lf 116560447045686)) (node (lf 57727649128487) (lf 1080987069898670284) (lf 70927023841377) (lf 131957099724906)) (node (lf 93089501971846011145191444) (lf 123709890928845) (lf 3162395) (lf 93089501971846011145191444))) (node (node (lf 5570207763) (lf 139101174472861) (lf 13429734148749316948012) (lf 3441023)) (node (lf 10671579287) (lf 114362699776136) (lf 8523817079) (lf 131953878499386)) (node (lf 3020251173) (lf 120960574849172) (lf 70926084087873) (lf 3020251173)) (node (lf 93696104730989123407757334) (lf 69825364451407) (lf 3522861) (lf 93696104730989123407757334))) (node (node (lf 116558702747794) (lf 34638576148511) (lf 69826572574799) (lf 2064508)) (node (lf 6644080675) (lf 14832771277) (lf 2089195) (lf 119860189937736)) (node (lf 3154468903) (lf 6510256201) (lf 141303956119745) (lf 3154468903)) (node (lf 66524279119913) (lf 6510338141) (lf 3375425) (lf 66524279119913))) (node (node (lf 102814874558611) (lf 96718788228421268288241712) (lf 9372026984762365821102) (lf 100067638165556)) (node (lf 12148088997) (lf 14966972615) (lf 1153060608667254972) (lf 128657222615126)) (node (lf 35737416622121) (lf 68725987057755) (lf 3195149) (lf 35737416622121)) (node (lf 11584825526706189451290) (lf 1933508) (lf 3359083) (lf 11584825526706189451290)))) (node (node (node (lf 13691617436) (lf 95507501207548606221221916) (lf 13355938164705535475754) (lf 3187075)) (node (lf 14832345237) (lf 954875284611965122) (lf 958547) (lf 128655075131446)) (node (lf 792726454291169416) (lf 5704933395) (lf 70927023808577) (lf 136355548954736)) (node (lf 93091568025198314593222676) (lf 139103322218653) (lf 3211553) (lf 93091568025198314593222676))) (node (node (lf 10403111059) (lf 9298023808194401697964) (lf 15906726093) (lf 1474612)) (node (lf 14966579351) (lf 58829979639883) (lf 8523800631) (lf 109964048269376)) (node (lf 7315234853) (lf 122609976533143) (lf 141304358969537) (lf 7315234853)) (node (lf 104465954168998) (lf 123710025162959) (lf 3473717) (lf 104465954168998))) (node (node (lf 118208171532435) (lf 69823216672815) (lf 16175194347) (lf 102265856147496)) (node (lf 11208532131) (lf 15906611405) (lf 1925307) (lf 136352864600136)) (node (lf 7449468967) (lf 1794139) (lf 9482770504547611443392) (lf 7449468967)) (node (lf 136901614297257) (lf 141302345490653) (lf 3547567) (lf 136901614297257))) (node (node (lf 837756402579759250) (lf 141300197695649) (lf 111225898279995991999184976) (lf 116560312827956)) (node (lf 1324083581899038754) (lf 53331750412365) (lf 14093889002893308969022) (lf 139652339056726)) (node (lf 62126769446953) (lf 68725718605853) (lf 3326221) (lf 62126769446953)) (node (lf 1548349) (lf 15839297700) (lf 3285391) (lf 1548349))))))
set_option maxRecDepth 524288 in
private def p2398691 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc4a425c671014a1c7a424c17f04ed211e19884f7053a08d2422c20901d61cf2421c325064601b42c148418e2e0c1436d483f8222002c06f8750907b20f4373834d0db120f61a583510da520ee26385f48b3715c431d40a582fe074c13b4083833607d413c8083006602942c7c0710096163c2cd483984b206ca41bc63509f920d617c82ac90670a5c148483184ba096c2bb482f89960774322482d80de1d02415c6f1097a1b8a2cac5950b0920a634183ab0d011c2e2cf80c88dff1bfc3858701076a1bd2385c3ad075e1bca37fc7150dfe0eac3854827832606c2306c60f0c191fe61e683cf005d1d5617782f7056918ce124820704ed189e335835d0cc518860b6817101c9187e085840a8c331c341bb87028c23092c12c86928c1f140430587f88c1b1aa43d186908c1712fc12c85008c0f19542ffc64706ba193a2fac5eb0ca9073e31e81cf0c8117ae2f5864e8be317b41d283308bdb0cd404f83308bd70d4c32545e381c2178a2f4c249039e09da2f1c14301f5177e28b88268bab12a43aa40178baa005a013c5f1004d15ee2ff857a8ad317fc2b440058c2200122d1c6110b45165630885948b1f18442c745af8c4216ba2d6c61f0b59169e30f85a68b27187c2c944a78c32129a2e8c6270c15173631385ea8b6f189c2e645898c6617a20a0c5df0281161e2ef85d08aff17d42f642cf8c0e0b3a25ac60f0969129e30684a6859f178c16741418b6e0502013c589004d15ee2c38026802f15fc00b45798af2005a2b4c57b002d00162b480048f8312fc3e0481589622052413c4bd0f711d5625b87548f9712c43e547a98aa21ea23abc4b10ead1f8616887e0904b0aac20548238c6213fa410c49105e2126240fc0fd103b06c43df84fe9037136c37845fb8c0e17ea40cc1990b7b18642de45f9876a1b9221ec6270bf110ee21d843d003d16062c08026902f05140994815870a058610e84ea82bf05840af81b09027023c0cd457d802e17c42be4811885213a2407c3770dc920360f284cc90171eec3d287d090130ef41a045658aca0012403c44f0f1d17961bb84e686130c242f28026900b156418884969007120427488018c4a180a3ffc29907ed1e7e223879e8ffb04240df47fb8e7613fc3fcc24b0d251fde3fb84bf09821bfa3fbc699097a1a9a3fac10d03891e2e05e878a8fe70ab417682f909251fc613787448fdf0e8c1d0801e873f0e741cf801e8fdb1ad410386c88fd70b6418947e983261f9e12481b08c17182c25347e58a76131a3f1c18f031a1a422c0c61f0b011f8614682c48fbf063c0cc47dd83460ff23edc555098d1db63b684fc8fab1f5428047d9838e13323b9c0fd0ee51f5e10a84b109d51f563b684c48c0b181c30240f781ee0ff23e9c24b09fd16162c280268be717d42f947d18852139a3e7c29707ed1f3621383f88f97083427546318c6218cc30047c98f4a13aa3e3c7a509f91f160c681988a7314e426347c38a8e131a3e0c523049e1e8c0d887bf8c6e171e30c85c68f7b05fc24047bb88a213f2264c1e309911dde08684088bbb092c3bb45718ae217723dcc3af09f91ede0c981b28f6b0c1423f44878a6e0c1424345658c4215922bbc577004d1ece0c681b28f630314126827a8aeb07540c782010e79158e2ba80168ac3158c2b04503824a04a41b5836900d601bc16082bd0e810906291824b0a0508fe1208019047d1e5e1878796846b08dc11a47af85b20b541fb47ad88d2042c20247a9819e0e7c1f4460985561ea203ac07506e117de23484968ae702cc05e828286cf13bc31185730bee182420e8367094d1eae15184028e9b11a43a647a988ce100a3d3c2590f251e963b586228f4712fc127850085cb03dc1fc42e385c60b922c5c2a5056915ae013856b0b151e8610681f48f3f111400f479d83b613323cdc73109d51e6614d83f68f2f111424c47318e6216f23cac10908091e4e1d784bd0a011e4617c84968f1f0a94201478d82de00ba3c5c0c106850b9617284fc8b77189c2dd4617877a0d0a1a3c2a5068d15b62b686168b2f187c2cb478985360cc2174c50105d213fa2ccc6210b311e1e14e801e8383076c0e045ab840e13aa2b7c56f0b551e160f284c88f0713ac30a86258c4e18923c0c557098d1dfe3b585b88efb0f0c1a1477b83c213223bcc5c30b711dde1d685008eeb0f041a14773889e10122e0c5710b8108d611a801e8ee3078c266476f85360e64198476d8c261dae31986308b530ddc275419f8c2216a20cbc1970942067a3b4c1f30b9715cc2e547678a961d960ee84ca8ec70a941a2476185360ada3afc1e10ebb155426447358e6a16ea3adc553098d1d6615284088b6717fc2d94757831e08340cc47558a2613123a9c3fd07f20b74223801e8ea30ff41fc82dd053d1d1617c87448e9f11d417c802e8e9b119c017474b8a261d2625b84fe8e8f18cc2fb474582e600ba3a1c4b1042a146427447358c4e18522c1c735000915de2c18567802e159c2bb45618ac200123a0c005002e158430f85748b8718cc2e145e58b02187c2f2473f8896007a39ec4ad03311cee25f825909fd1ce610a84e88e6f0a941a04735804e159431085828e67160c01347318ada18a2397c10908111cb639686f506ba1b52396c35306aa1b62395c72b0e5a1b8c1a986e68e5b0d641a786f48e571bb437d834b0e21) (q (ReplayFast.packedGroup 6 0x13321edc19b0f960dd602183da818f18f40018089018e195c0c7854b0a8e134c1ba8645049608040e9817f04ee176c2ec85d70b7a16dc3b5819b0fbe21b40fa850109fe0ba404280e9015a0eb422c84510b321cca1bac18f0dd61c1436585dd075a0c6c1ba824b040218d42db85cd03e6140c268871686a7092c32240c790ce195c19380030112152c2a386270c6e18d431d85bd0ae2031c1a981778496029610080a4818f16dc0c787050d96092c10081d304f209dc0cd87df03ea07cc43680c702ee00cc074804b0b1a16b42b088530255189e313824b0a020eb4326462781120d4c00145dd8e0a177436543838496140216cc29b056e0fdc15982d906b30bb418b4083810619121a9c54b0c890a1e0c78209050d000e0018654819310e41fb40038c9e000c0eb863c80071cb41068359019218dc31a85bd0c4a1d5c27480e7084e000c33282cf0c4d000e1ac86490e5a032431a86250f960ddc0018352819318f41ac86490e5a03241d6864d00070c9c00182e3064e000c1c140c9864e08340c7850100060322396c8670e591da62d6812a8ec7110c1fc472d801e17d430387630e6e02fc3aa83d08107074c0414303860610ac23f472b89a21c62385c0bb008117fe26886f68be7024c01e80548b3f063c2f9456b8b3e193a27dc56b09f60b2c2b345f38416204a27dc4fb0ad611fc2f7c2cd0acd17862d7812a8b9f0d6434b459f90e219222c1c20f09d204e40f9456b84ba096c39944cb832620e2044c63f0112196215dc2bb06d1022631e8089038e132c4398088870b0e044074089811218f2144c31b008e129c1b480d705110226044864e86bb185430985b70ed607d41b1850085cf16dc1c2408981120b9c41d435386a60d7437988510dad0b9e26382e7031e0834064c64d06ee1f2c31485bd0336010c06442e7831e0834173845b0dca0e043e586230b961dac0f984ff0a020ba40ad83b30b65116e1bb83ad0f9610663d2850085cf220417386e50dda0ddc1d687cb0c461dac27e835d0e56113c3c786d285cf096c12e818f041a0e043e583590c52188c38385bd0b121dac1d6831b0fbe066c27e8369094e03a4023828985ce0a242c143db86e60cca044c0890cb10f66055887e8717063c42e4385806600dc0fb85d102b20052044c0890c9d0a4e0c7820d0f9613a416682930652021c04781f5033616f42e74329871615a42f74089865220ec044863d10ea0b8c1c142ff831e08343e5837305fe217c28042e3831e0834171438386be063c10683830c52188c2de85cb0ed6066c0fa850100660ecc2c74383831e08343e584e907060a4c17f85010c6e18d42de85b7033607d42b480330613164402542ff87ae1f2a171c8150c52188c2de85cb10c50a4e0c78768811318f4194883b0112071c265883b065221cc044428781d60672044c4c7000501160ee84cc802b10540954003841a063c44486290b7a066c02187df01d2039c436862d0be6188c3b585cb0c5617ec2b6825b04ba0d7c14985d50006103c00a8385008a022404281f706ba0a1c1ed82e306110a1e1d483b109f6009c2c285b5000a04ac1f884a7050e1074213864905fe1cdc2ff42ff8e5a0b3e14d83fa85271bb4064c3350536181a001c20d0c5216f43ef80e9031e066c436862d0be6188c3b585cb0c56096c12e800307060f5c43f85670ac613f40fb87330b5a116c09540038496096c12e80030ace167c39980c907620b8c1ed40038496096c12e818f041a000c27e829305fe116c1ed85990e150a4e2bd87330b22166402580370066129c20c81f680070d7412d825d031e08341d883d90af615ac39985910bc21664025842f000600dc0198293094e07dc20d82ce91170ccc37648898f960dcc32a86490f1217fa443c297066121fe0c7886d033615a4019859d00e10ca632c883b10fe0ca4327488581ce1f32441c18f0c52188c2de84a70b9607d40f980dd083204ac00980eb00e2011c0ce4793831e08342d982e90c6e18d42de86250b6e21ac43687cb03ea0e1c44185970ac516ce0c7820d0af616042ce85b30f9613a41c383890ac61da643681390ed216e22d9c18f0c52188c2de85cb110607d2194c18f041a0e043e586230b961dac0fa81f309fe14043c983a9076621c41ab83290cce1cdc33143298c520d7c10683290396074c417432982b616f40c787df10da066c44180e90652167425385b3083204aa024c0490339220e0c7886b0336011c038487f90fe22061258259105f20bc320487f90e2193a43ec12b03ed0c7618e831f0ac921ee20182a90ea121e62e2863503661f5428048778da209243534875898e21ce0eb86548b2b0aac017415f8366057c2ca805a90e30d6432a486f83ba1902436c20901d61f7a435c18f041601240cd48698b4603b241dc83b10cf134c32b4865816a0a0a431c19b010a07d2419c2a9106516662cc85af025607dc019807090c310e41fc485f8c6e16f442ec19b00860cca041c63b0ae218d42db86370b7a063c12582010105216e019858e88bb0ee41db885307e61594399825b08ba1d2242cc45f0805215e228873a908b075c0c788448fab0ea402c8342864b0c9400241d9849607643ea485387e20c8c2e8476d8eda131241dc4c710a620ea42ac0e707f1214e30388518e6e1d8c3c782fb017e0f42427c3fd07ee053407d484d8f5e) (ReplayFast.packedGroup 6 0x156418882b507de126424782f9019a060c017420b853a0fda0fcc0c705c607e432b81f10886082c1ce80a1046a08f40a583f88417092c322854d041608d20fcc1f90cad03a62ac879f019e03a20fcc24b048e110c0fc864484170c3c1f7827d0f2d07e62a684f7073e061414183e30931046600783110ec103a6141848d07dd031e011863c815b1cd40cd404981aa04dc095402781ae03b2011c0c705c607e401386530576008c0e981cb0231008e056820d031e008c02480ad041616e4074420b8f960dec1b740e9815a1f2c106818f004b0cb40cd4023804600941db8792815b08340c783d505ce0a4c024c6290c4616f42e5876b0eae21b40f981f5041613fc07480ad00910a4e1b1829285cf0edc17487a505250aee1258259023319142ab882e810b0d7434b408380760152013c20d004e140431b86350c4a13a421387d90b7a0372013c6530fb2096c12e820d031e009c31486230b7a172c2c4876b0eae066c43684fd0f7603a422b87330b5e04ac0fb80850066159c2cc856506fa210c15d4027841a13a421484330f96083c12d818f004e20c42b4857d08ae16442da84fd0c6e18d42de85b70eae066c04180e905ce0dec025402784b609740c7859f010e16fc2dc856f0b961dac0fb84fd08ae11f423d81190256009c2da411981d2036408c435d8aae1d920fcc0c706ba07e21b1c3b9076e08340c787cb041e0d8c1be837f03ea159c2c387330c76082a1b7c20d031e172c3b581f504160ba405685b286bb194c32a820d031e075c1d986150c2618942dd85b70ed61f2c274820f0e7a082c2cf8433085203a41b781f506ba02b443f436f8b3e063c1068563010616b41b1887c83f3031c106865303f2140431b86350b7a1894274842710e603720fcc87304b608340c781f9033621b4021836f0c6e18d42b686250b6e0ecc3e584e906e6167c219842901060dec445436f83f213f432a845710da08341d986150c4a1f2c274859f086620c21b6c5870c5d07e610685b90b821dac317861d0a0213f43dd87cb09d2083c1d984570e3210cc418837f09ba1c1a075c18f041a0f6a063c2e301d6031c1818672818f03ac0c782e303f21e0418187210d9e092c10081d3018d0c061c6833283f303ac17181f906061c8418086ce86a70fa41f782ef06290c0e2a484c68603074c1eb41f981d61e0417140eb81d618f20ecc3c3077e00ba0adc3bf068103ae0ec80eb0bc2063c0ad40c7818e116a075c1d90762194c32b82e301d619540fc82bd8c8e0d6c32441f9875207e2105c25b0413116427f41f9857a1ea40a0c4490e7d03ae17182090dbe104426887190f7618ec07584d10e3211443dd86390c0a0c0c2698707031e18d442985cd0b6e18dc18083530dda0c6c25383f3041605042b188310836158403781f886a70e641bc82bd084e1124225847f003e0bf4183c09707dd0c06269870709a21c6418082bf08fe109c15e86ed063605041f984a6857b0e64423420b831e082c03581f708360dba104c4d103ae0ecc309876b0f7619420ecc1d90752082415e8725060e1cdc37d4307876a134c38342bd8cae0b8c18382e30752063c20781d70766185430d86050c261dac2dd884506a621ac21a831b0e6e17441db85cd09a21bdc228845d09fe01bc27d8831057a0db221ac73709a61bca1bcc39906650d4e1d4876f0e6e1b8a183c3b5069e1dbc26986e484130ea43908435076a134c38241d98ca6195c0ec865482f70c1c00b85e682830dbc1b4806f00d60de43a040eb841203ac0bd8125085a05020ecc1d70766184c3b584fd0f76113c0ec8649069e1e3c2ff41d985360ff442780df0809056e0ec815b06a61b34125850286a70ecc30e857106a617720adc5e1031e1c7c36586dd0496080420984c50c2a184c2dd85b70ed621b42ba819b03ea07cc17484ff01d202b4019808502b6009c2bd87330aca16d42ce812b10a601c20ecc5e103b219141ebc24b08b6166c28041d98e3e1b2c36e841303b10ec617183b10ab60f5c2f0c1d703a61b321ebc65306a6178427f86370c7615b42b883b307ad178622885e107661caa2f0c61d0ae2177622d86448a070f5c10080c78bb617642eb85bd0b6e1dac43687df03ea031c0f9445b8402212221ac7370df10f661c6878887af1b34100884a8767103c26243b18aa2195a107c20f063f10d4274431d827e13a2171c2e30c7d0bfe1f8800480b700c402d42e38006196206ec8550ead000e001864e802b037400a42878b7a066a041c57d0b6a08340c78082818f0ba427f80e9015a056c024c73308a21782001c0030c79004e31285c48007031c1068003031e004c143845b0c920e043e586230b961dac0fa850105d213fc056818f0c46172c0f9815b03ea18a42de80270af61ccc2da859d11060c7c18e807101d20122143c24b0a061912044c7310335020e3ab83d90c15004e063820d031e0c9c0098083075a0ecc1a9808905c60bfc31486230b7a172c0cd885b03e902260e9864481070c9c1a9845b01061402009c003018e02242ee85550a06194c1d883b3075a08340c783d70f9618a431185bd0b961dac0fa81f309fe116422880270af616d42ce828700e2004c042812b01d20672143c00100660a1c095450384b2140a2eec003018e177431a8625099a071c437825905fd182e0fb80e902551776305850390de))) (q (q (ReplayFast.packedGroup 6 0x1c7a03fc03d00fd222639086cf0a6e1c4a441c86d0e521c84290871291031ca439085230d9d12de28984b690fb21f443fc4a909621a2a43ec725095a1a3243dc4290b8121d628a886a83a307442624093818202e41b8407f812601fa439c8710e4e21cc39447a1831e1e82439c5290e2921c643988710e4921ce289851d0e2521c628b871090df1c8c37c83af0e1d21b643687230a2e1c3a436c5150a5a1c52435c7230a321b2a433c6fb075e1c42431c52f0a5a1b1a42fc64b0c920d2c327485d82ae1a8c26086fa90b70b5414f4395872a0cca12bc01b003a090a12ac25504ae1cca428c2d505b60fba22dc45b0d9a1464393483580be0d22416c0ef0ea1187e035882c82df05bc08844bb8ff21cda0abc15709761902286c2f70805142e214839c879f057405241538a1e054c0e2862f03150f361e783cd0a1a142c017810f038a20d419f861e909706f4205484786da07d2422c48907f11d66084875890870aa4006415380c6054a41ac8430f56054c41a800c908709cc1eb48358552102a25bc5270e45055e25b81570cb11cf636885330e45085e24b848f029206220abc2170e7a055a2d1c5a30af11cf61e786de8c5f0f3c0318401069117be3cf849289f711942a1850e897313ec317435b821a00bc2398824846310a439e418b821e16541a44121824604840a3818a842f054c10b840480af08c404f87c700ad08c604b8057045f007c14e8330812f006c04b831507cd085e0ab810f005e16541e6834082af12e4325415585da0ab20a9c47308ea00ba07fc0d302ae04dc07f413d846208bc00f413b86660cc404e82dd003d045610a815304ee12c40cc813b022a03fe07f821701d9023610a85190bb618a431b835b04f21d0c3eb813d02aa02342f741df83be13320e8c64503a2190205ac3ef016a0f92116c271021e06fa111c405106a102206cc24901b108861118221003d08ae116822b003d0e4e1ca8393003d20ee0a681aa90731fbc22648318e46093c365482f8962031a06cc1d101b10b5e1f483ed05ae0c5206cc52f095212ec06c84c4870312bc28b8380902b200423f48139026149c294870e90271c44296871e901f149c29586ca8fcf05c408847c7872e0e6c00f47c585361e241fb83fd0bda0b7c0a6801e8ebb07943ae47b785e60a3c16147ab80c207123d4c0ef0c41122e1f4848b07cd1e4e04b80d08ed310a4343476186f6139a2d3c0bd0685085e2d385a082fb085c0be827681b318742b886130b8618542db8625040e064c2d5856f041e209c0fa81f3059a021c214856302a603643b4473f80be003239ec60509011ce627384bf0f8d1cd608181208e63043c202472d8ade1cae3d283828cef19e40c98676870b0e14373837b0e011c5e0b8802e8dbf018c1a14025832a0092011c1130045031e27c80c68007065400146278126007a012c1130049008e27c8022873b14bc1ce40c7832a031a001c4f900050d8e25e83628c371e3c43d45d38a5e174a15dc4bf05750b9e25882e684171114105460b88d211ea054c4bd015117fe28c87d6802b04e400a413181c204c2075c03f01d517a63d5802e8bcf11cc3a7878d0811178607d83fe8bbb12c410a81c90f89175629f877a80ab001c02a45d3840e09f22e0c4b1041a13a22dfc24f036116e612487b68b67002c15645af88ca10122ccc00900a90e061c084e68b0f14941d687a28b0312c410a818d033510d61c484ea82f305e421a457b81fa06c22b7c20709d1156e0ae82788a07061c24844fb8ae209da0d4c225044e007a0d3c1a9034e0fe41fe809d05ba053c00f421189ce13ac21982110ac512960f1800e864b0b7c050801e86470c8c192448d89ee11f619b83f5035511ee083840488bb153c0c3849882ab13fc17480a702aa1cca22dc5130a561b42225c6cf0d761f9c3524441802e17f421b41b1831a07240d84119893a046221ac17d0aed106e1da84fc88330b441614131828604c21f1c05306650f6e1da87ba87af018c0e243b3819a0a121d8c30b091d02a61da8500814f029c0548500873b12c40bf82151005057631285d882a705740a940db81b6034c0cc415382a609da109c4af06f613aa09dc213033204ec13b436f8bb218943eb419f833e03fa1b1c51906f60ed420c87d686b7085428c8276863f12c404484e884c312fc13081b3015e1402173c21b063d0b2e2a584c6843f15a42e9821e811709ec04582768577093c0d8428988061024234811084fb05fc2f4424d8aae1dea11fc441087e007a10cc4b10e7107e611c823b003d03a60d980e9049a16020bdc4e909ce086410b82cb02f504662528198816b02d406840eb816e0192074c1b302ba06d2012c655004a026c06382e306220d3c007858b0c9500960eb81f9004a03a407586290ada0462075c1d701d6170430e81198576191a075c20d09d2109c0eb80dc81d3031c17181f109ca08fc106818f023218a42de87570336039c021864905360ce41fd839b0f3d00960758655004a026e1ad8646804b092c32281d703f2083412d825d048e031c0c782e3023218a431185bd0b121dac3ab819b004a039c2ac831107f203a43cf809b07220fb41d484fd0512193208cc2e3018e08343e584e906e6109c007827c81d7031c17181f90c92046432388730caa0aec30a86250b7603aa15dc4130ba90a4e18583e484fb) (ReplayFast.packedGroup 6 0xa94234816711ad1c2e02f870b06851de61e083e48c1b18341d4834300b2237445a83730666010c474877911dd237647686288c1b1834021833306e613d446e460d8c8212fc30686370b7a195c477c6770c7e066c10a820d0d51219e2eb876b0bb6171c25f860d0faa219a476c5c711d323a427ac4bf0c810fee26383fb053a0a5c27a833311da03d4077801f009f013c00648ed89e20fe227ac7ef09ea22f21fdc4c706621fbc27a83fa91d319dc47448eb8ff61a4427f48e990ce1902473c0df0445211e2218798886f0d5c3274191832210dc1f985d0850f085414346af8d321abc42386c280eb0dc403a8079005e042c00648e585e60b123a2c7950e5e09943a247ff803e05043ff48e3853617b2470c511098d237e3e1888091bb18343d288b486df08540bf852f06de09da46dc5c70119173e2e7869c8a7b14f426348d980320fe2399c42f086215e21c3c2070ba605742764211849207240d7408b81161cca107c20f070e0842071c0e3022105e603881f68287050c099408b811605e22b3c40d081e198a101c75301ea007a0bcc1790ace080c13b413d85020a14110813d029e0264121483b83ce13321a5c34b0d5d0c96192883a8d1b22bc31f41638d0e1a24408868c8263058c09848d7909a124a46ac29702991f8644287568c0303c41fc447f860a1074300847e83030bcc3f083f700320602469c107080d23460e9863c82470854091489f805e1c5c44f408989620222467c2ad11850a7e3a8884f01f6007414f428f85e60a3c46142a788e60a9c20147ad8f5a00ba3e4c7c909f90bde17b82fb0805059e0b38165080905b60b4816d08092336461878d0e8a1012465c17308ed23261558340918f1024201817108ed231608384089187102438b840285eb157426342f385ea0bcc20148c1880a0be4204487d803221f2169c5010f4a13a213cc00b109d06060a683f705a6007a053c0a704f105361fe814d07ed048e0c681c9011104160c08105024522fe031802e86af191c1ab8648862f0ad415982d5062d219e0d984cb10cd1ece0e487b287f703d41fd48bd81ea0fe244fc167024521f60a7824481130224275487984de01740e040198036006422647eb803203e43a945df892e1fac2484211841e0842118c45104610f2e44f85de85df14bc17743c987960f220bbc52302ed21ce23a873082770c9409d47bb897e21e2118c52f04611cae27c87ba8bbf13e42ef402589f200920e8c15703a102b60ab80ac8a3321f4439409f8a321caa04bc09f012d1cb628c872c804706540114435896210d2416c00b105905f6297817c8ec312bc3b048ad831e22b209dc14f027520e616f8838899712fc2654875821e1652262c157098914d60f885348e7b150c39e441989f221d2146c28d08310c960a78324825700cc09543138932208418946e78dce145c37841a781e6069a455c8ab0c7d22ee0798750917319141248640915707243224287850e023203fc07f1155205640a84e6916f037c006474780120192141c14702960a0a300c7470c012236134826b005d211e0c982070ade0924423486585f20bd4148800c8e7b11b4393c2690a1d19e6236802e87d7033c1f54563818221921c1c679070619ea21ac21d086902c62a684f6812302c404880d084631f4c0bf82310c710e2635b873b0d410e1e1c483870ac51c76106818f03e51c560eb863e892b11ac24a439184de09b4017438f871e0e42308c38d066117fe0a582448a6b184443b45318e3a1a1c2ff86c88a4b0bec23b451f913e1ca438a85310da10d36325834d0c8d146e28d87270e3e148c366451b8a361cf228ec51d0e4e1b3429287108a3b14d428f851d0d8d14d638a85350da11eee280869f0f7620c234fc6c90f461a7a444c12d01c920c641886a085df0854408407f862a00ac177807e90c7218c444483d907a1b5444686e28e571cac2d548b589d6228435e86790bfe1aa2458c8a1116219e23f6c4eb09ce1fb421486b70b561b2a240c429090100fe01f800c8ed31da4344487790ee1af2433c24f0d511ee643387268bbf1ee43e986bb0bbe1aca459c1f3015601c21a7c655069e1922095c1f703ea056409548b1842a1aa2056c4ad015a1312457c1cd0c81040608080e48edb055c3b646918d52093c348487390e60b8a456c20d03ed1f8e1a2803b807600323dcc6d10d861ee436346778fc619da1aac64b06aa191a455c37107ce02c403f48a98d6a092c36448a7914e1c4c39285350d9d229e45386cd0a621c42453c5290a561b1a452c69f08521a822efc5df0d5d220644085210e1e148c36345218a42149436548818e2a1c8c29b86d08a37147c28d86ca87230e4400f486b90d62202451c6ad0de2031c33f480f8d121f44343440b8f1a102a390c09f014206aa1a7c34f0c9514ce299880f0e3e14bc36645338d9e1c94299872091430834103867a913f227c38985250d9d227e28c85170d8d21ee0d481aa8d73036c08a468b8d721c64392871f10f61a2a44ec89d0dde12cc346489d896212bc33f44b7896e1ca4392851b0e41226e35d8729018e1a3244cc13d035521ae43588750a5e1b4244bc6af105e1a0244ac04d0081224e38e84290e4501fe03f837091231a9c0e6868e80ff01fc19943c9879200ba447c28b0559218e43186cb0a621c3a446c3570de912de25b87270a2a)) (q (ReplayFast.packedGroup 6 0x202032c00700c9210e139878c8fdb192432682130cad1996334837b0cc91ac625587ed0312081c358837b0d5906260c486c4814b194c322863d014a190a41ec3b50d350d4e06783528f6b1ed43de86be90730e6c38541cf839e191241ac0f301c920a62e9863c904f0ed434c824f0d851d163a283808e531ca444d84bd0df904060778100904b18fc417864288df00bc23785e8903f0cec1ea83ab10de1364382479b80da15da0d8c8db036106663cd81989033023410a8818902b002c1548394837b0a94263878f08121444227881e8317233446082f7037a062a060c0c111991fe600784c88fbb0fec26384cd03ca1572203c74d080d1a76455864085cb1a74172869887970f2c3c742ad855a231a11ec2a90805069604e814b034a08f23d8c0e70ea10b5e01580cd07860b5a368c5d902ed197e32288d10c7d149632f8403118a1344292465f854a0fec3ee45258f860d043fc852482e31b4425e86c280830104006405d80ba00320b2c17102ca12421e5c2a50e6e0bec1e54269830609a414244878c4a1734275836b03fe01a40fe442b818e197a058c3990161022e12485c90b8e18142ed84870f6210ac04544b38aa213da255c0bf09561924259863e900f1a0441483af09b21a3a3f5c80709fd1f9e0758181071e0dc2255c649095612bc32b44ab8fba1e642558479099a0c0c252c4a509911f7618184368f83002c45d47878a461f4a255c6530c9212bc255842d0f0e1c92216c7c3017d107e24e842d024a107a3d5c4c300ad0136026800c8f530ac442d4783878a1e0a3ccc30310bd1e4629f84c68f0f017c44e4783878e00ba3aac1e10999055615681550f210a3600582228263123c248830b051a04c4212427991821024111888f04f1118e0058007116e0fe2230c46108c600ba38fc6290ada131238bc46f10491c4e15582f70681025604a801e8e17069c1998887009d0fae2ac83ea8deb13743db84248ddb1b44360c4d70d911886085862108091aee15481a986820efc1e5412d803a04b40d481fc87970d141e5834086ab0d5432a4057817e015c10587eb003e1f140f6860680af015c32a469183da069c07c822f847e0fe20d3c7c7045d03461e1834301660f9a02bc0bf0f8a181c1aa81ed08ee08fc1928051034e0f043ba834110860aac079805707fa0074197831507ce0f94059854501a10c961998325107111de1fc83f701f21e1a0f6c05307360cca0d3c0bf0f8a181c348800d01e6069c1fe829d08ee100c20282ab021a040c085802f062a07b41e18899019a0cbc1f344778c42149423b82f906811a4600582970d211ace32c845188a2194205fc34f0d660d141a080bf0d750b4e32c82d30cad1aee17b88c28d670d3c15282bd857a1952357c471005d1a46421840310ca231a30dc405118211da2b7c4510e3d004e03e80130add046e08d83f88bef1bb41bd87068bdf11943c745df8a820f04287430787320de418883070169162e36884d90d8914b62568024860b0c1429683771029154e266829b098e129415b83e10fba0ce22a3c273005d14d616e833089930a9418bc7370eaa0c5a234c15703aa0232143c4b1049e07240c6828688cf0ed43e04445888a1332225c33505b60cca222c05f0fb6079a1d3c0a1074d0f8e22586bb03261a921e5c33f017e230a178c2a50b161e3c17888c6872b100c3f3840887031cbc154810911821e543d5800d0fea1ea445f434b8f061312172c3af07561a9c26c869a85870ccc19a829d07490a7e20182a90f1e186c06f811d053d0a2609381f2844f1bd437e83770de5085e145828881ef0ab40aa802d01ed070643b85350d2106de34d824f0d89017e263855300bd03de233821680bf017c07983f90ea61c8424480f707c6186a07bc72107c6217a02fc79d00be0704154805f098e03dc0db85531079070620182e5051103de14a82a101ee0a220dbc05f0fd6082c14b85ed003d0626367837b0d81024e37e86e3095e1aba03ec535104d017e02f84c680eb059c2fb405f8aa614ec2a3805f001a1dc43f5875f00ea00ac014807d00e6132402c80bd00ba04443fb84050812113c22f8489055a04cc3cc82270c92235c26681c70c8219641e586370b8e132c1a5407d80ea00a4015853b0a8e017c00687710fd61e7c00f83f705320b4415688590812044443c807d09c501d602f87710fd61d7c03c809300ea1e7c00f83f70532223c3f9802d0311024e20288c108d200ba03cc40308ce230a03ac00d009a006c29d854700be1dc420084cd03b60444033802d02da010403b80790586138c21c842480bf003430481c100be230c01788cd0e2e0a940b3816d0126109c221879f08721114472875b0bbe144429d875b009a0a9443a80fd0ebe13340e385ef00b203ac19f822709c60e5403a83730c8219640db86cf0d8e1aa436084cb00260e020dbc4bf049e06dc2e286250e161acc35683810d751c2e38583570e251c2e10384ec844f089c0fe45ef80820d0c03c83d08127124c24885531099017e30487710fd61d7c014805f0312024c3be84c90f1e21342f741c1801a101420484690b2a017c3be84c90f3e0702264c0731129070638584cc8127017c2008111106a03040e0407d80ba01f40e080410126013416d801e85cb132424482e491af131c2a9864e8e170fe430480f30346003438588c3005e) (ReplayFast.packedGroup 6 0x31e258820d0b82109c2dd809387f2039c04940bb8f021914051c6250e86109c2dd80dd04ea065432f81c9013f077c32040938fb21f7a040c04310aa0672039c71f09cd019e27b848d00a60502026c14b013a007a009c4fd009a13fa005c013001e0bc4005878110bd004e00587550016004c3b283cb0aae217a009c00b09560c5c3fb845305b6131a005c3cb0016197c28f886b09561964033834500e6138403e865700261a2433f86810d061da434382ef0f4a1d82009c4ab0c96004c3758705047a1b2a009c645042a020437486e500260bba040c0930c461dac040864c8127085402882130e0501f625e864a80e719641a2886b0c861ca432984fb0496228414f84bd0d02199c1e786f680cf1374005851f10d612ac32c84df0c861ca432984fb0496019c1b78897018e1a0c1bd83b5013d019e25e882b0d021bcc333837b03a5004e31a86250fd9002e007851f10d612ac32c879d039e002c1a2801309c20bc432181c10fee1fec31a863b0c4a15c432986450cae081c408827702fe19b2009c00b001e0bc428f86570a3e21ac3ce86530fee196400582f507aa0d1415784ab0026149c02684ff0c6a18e4312860500ce19a43798703077610a4362817f02f6120a033c3b506f61f4437b404d904e06da009c00b0cb2147c435879d0fee1cac31a86250c8a004c026866506e618ec2b886390c0a003c17a8345039e12ac0bf842910220ac424181ff0d62093c17e827b056a030c15183e707a6030405d802903fa038c30d404d8e060dec37440138956194c3e886508017147c17a851f0f3a073c435865909be004c07983f90c4208fc23787210196118c07983f909ba109c1fe800b0c860a943d487f707ce108c1d484050c1e03f431b86350b8e18941f1807d0561004e28f879d09be0704321800f053213340e7886b0cb213741ca82a1054a0a8c3fb865305a601340d5806701f201a400f8073005e11c40b684050dea03f4213809300261c2435286cf0326119a009c1cf10d612ac0518189002620f439640a3839e21ac25584e70c52171c03e8640809b068c026822e80cf003c14c81cf095606ac07c801f0082016403380b30052028c0888373080a113c47586370c6a171c3128657099616ac34942d38fee12ac0ff81a1074e0ff41fc87a9084e08fc04c83e707520b4a14cc30d05320ada293c5f90dc5118e1ca84090806108c231451f8f320c0c3fc42ed8e7e0bb222ac8df0a3d0e5e0f0855c816b0c3c1cb80b488a7137c32143a5898e155c41d42db8a22155c171429f8a46092c3e980c70c76196c2b88848847b08541bd83b50f9107962ab8784835f131c266855d03ca08f201dc03b068a14f432c403b835e1f1401d885e847b003c16c41e38c96076e32383510c9d06be323864f00760d44325408b87fa037c427403b80760d14263853f0cb100ee266803b089e022c14f84048117149c29e858b10c6194c328845308aa113c0458507098d022e20280fd09b6190c3c781e303b614f40e3834300b2022a01dc4c70a4e00ec28383428077149c227823d09b6190c20280fd0f1e162c29e88630ca619442298455038e01640dd82db0076040c045c64f0c8a191c320863d1172064c0bf8411011606ba16dc527089e136c32184050b1614f443184d90ca2194c199833506e60b6c1d2801907f2047432b86450c8218f430cc429070d162e29c8527868a1962228c7d700a218621a2c4510ca50cbe197800d01a21884017431d8d8a0ddc367421b86820d141e187468233086c18e811888fb149c408445787560ebc2c5412b8096000409543b788ae0edc3b643a3909e0ff41fb80df0912101211cc7ef04720e8a11dc053047611f21d1c7ef01f206ac3f780f90746050419783fe8bc3007422485e08f9703d408f45998b3201543f143ef86620ccc3c983ef10a2056a0aec15d0ba51b7e0a281fc8a5f0dfc2bc43cf8a5e0f3c02843158f5e0c5234dc37b0a5e16aa34bc2790ab600b4014810b119e230c318c28b109d156e41f82788a031cc400444fb89f219ec0b880c685130a243e544998f7a18c4040449589c2190a129c3c30dbd029e12980a687bb156c27543c78ab2061c188849882c30dfc0b0426586160992131c3c704c50ec603d81fc84cb150c24a40b78ab21d341d880b684c709ac27d40b78e9a00bc0c18490807f098c132802e80131e0c2874007801202dc0034009807e02dc00442b18d2e1d8434d426187ba0cc4158888e839b07340c6826088d3093c23443f58772094c2804317898e0a942ab8317101a003a19cc1a301f20fd43e383388f2f0fe423b80f901e620e23aec87503891836152880888b31f0c3b8875d0d3a18321cfc797088608d41fc84f701ea0e7a128c45904a213fa2b2c23f08ed0e4e1fc847701f2014c19983a30726138a1b6c7c706610a261b6871c84ab064c00285650b0a09541444819854a06a2176c0730081056e18a82ed02b514b62588818835b06b443341b1839206c20dec4bf037906662588198850f12fc143420f895e083a20dc4bf10390dbe25588a2869712a41a541d383a60dba1edc4c30a5901f60d6807c842f002c10b41238962048a177c4bd07b508460c78210810312f420d405189620bba006c051001901de03b800c80e701cc006407b80f60032030c061001900f601e800c801300240404007800e)))) (q (q (q (ReplayFast.packedGroup 6 0x63c2e88025082a1c7200ac5bb031e0834258819d0c4a13ac19685bb031e0834258819d0b6e18942e0813903ee00cc0348583015610c4275808f084e005402187df01ae075c2ba863d009616342cb807106be16a4457864903e20fe41fb80ef052e010402e864f0ca2191423085590261008e2dd818f041a12c40ce862509d6023c2e085b7065600dc01181390b0607dc05583650b1d008e01b832b011e0b342b483088043084c02540158ca6000600280a30b6e16ec312820d096213940c78479096e1704275881105ce0b340008327002a0dfc010819d0ad215f42c885b50255008631280a3000a139423c84b7110a170200ac001064e1894258820d014600142728479096e13ac2e082cd05ce16ec0ca81f1004600e400a811303ae14642cf83d50651005601c801503e2065427286250146001423c84b709620834275802305ce20442db80208073139431280a3000a11e425b85c1084e12c410684eb06e6000419385bb031e02044454023896e055c01140018c4a028c00284e508f212dc0ca81f1018e0004011c70709ba1a2a000c0c70c4a028c00284e508f212dc17384b1041a204427585b702ae005400086f1004600860108087115a012406a88690b61008631280a3000a139423c84b70b8212c410684eb059a0b9c40885b7031e15a42be80270b3a16942da85d101da012401c80ca800300540ab8625014600142728479096e1704258820d09d60b3417388110b6e16ec0c78435041e15f42cb85ad0b4a0124010819b03ae03b400080cb81aa22ca010c625086a12c410684eb0b8216dc0c7832b008e174403880ab004100560ab862509620834051800509ca11e425b84eb0b820b3417388110b6e16ec0c781950fbe06740e381d7011e18f42b4857d0b3a16442da812b0656011c2e88021048e00543fe8890802b096c12e801502f1008638e87a100420052063c62509620834051800509ca11e425b84eb0b820b3417388110b6e16ec0c7835f04260dfc2fb86f10ad215f42bc81570b2216d4011806b02560672035c62509620834275837f0b820b342db818f019601aa024c20d031e07d44568159009102660ea864480d7009c2e840058146195406e800509620834312847d0ca5001604c84d90b76189410684b1031e11e403585c109d6109c166800501ba10c406b8157024a1d5c0cd859f0e66005c2fe8119024e12c40c780c70dca0cac02382ff0ba1049e21882cd09620644063832b0dc9046604c862500d61704213800501ae0464092c541038e075c31e818704ca1244236802f04d60eca08cc625041a12c427583730b760e2a063c2cd0b6e0834258818f018e032c2e840d781461952002c0a30caa049c09286250962083403584eb0b820b3423c85b70b76063c0ab81d50aea17440cd859f0232035c2bc844107e210540fb80330009049e09286250962083403584eb0b820b3426c80a3031e1b3436281570ba21b04063c3f30862031a092c6250962083403584eb06e602642a084d90b6e063c09286c506420d9436181f507821dd4123877907d2177c18580b30cf1049631284b1041a01ac27585c1059a02641ea84d9014616dc2dd818f024a17dc0ea85750336167c09f832b024d049631284b1041a01ac275837301321504193812507821dd41f480b30f260cca092c09907aa136405181250c4a12c410684eb0b820b342db85bb03aa15d42cf813f024f0ca40658578824b1c1c19086fa82370a0412b813c80d7189410684b10236109c2778373013211940bd84b1023601ac29580990c4a083421384ef08ca0dcc2a084d909ca06540948189024a1014201879f024e0f143c187ad0c16060c087884f100a085c0aa41278a82143c09383ea825312c408d806b0a560264312820d084e13bc23283730a82049409483c50f0606dc03a4129813212c408d8625041a109c277806b0a5604941b985410c8a1cf4149802e824b098c322406b831e12c405180990c4a083421384ef08ca0dcc2a084d90b6e1c1c2fb837d06fe05ec03580290012091c13984d70e3a1e8442e87190252049403788530e8101ae26c80a30e0e02642a085b703a600b4170800909ae091c38c871d024a01aa0e9c0990a8200bc03a88cd0806098428741b782f60984461417b8a82177c3ba8779017a049e18588cc8237119408d80990a82123c20285010616210a08dc11b01320f042ef8541092218240b385a7005d046e04c85410236123c248840508060c2c18881670b66044208dc5af0236124205bc263016d037626b86508133193c05180dd0a52026426b8718813306dc0e981c70c4a083425880a309b203740bd837709de14a427288a7102614440ca81f1085e10c4093888d045e0a1414080990296090a117c1c7032a061c0c2867101f6072c06f81bf0d45049e05184d901ba05ec409851105c211ac03582470a1a143a035c5b70e3a1e84093806b0f35074e2dd875701ce06de10684b10c4a028c26c80dd02f60ddc3e684ee82f71c1c294870081bb0374079c4d90c99037631284b1041a16a432740c78b6e214c20a80c681970d9419180d51159031e30f81f6804f04fc2d1802681770bdc06040a38b76189426384cd0a22071c3f085c0812702ec04980a3018e1f6c36340c78c4a145c0634021804201c2049c20d096216ec31284e509f2220c2e084270125) (ReplayFast.packedGroup 6 0xfe0ef82e50982192a001c4c70192037427284d90aba1964270864300060b943fb805f0092028c2e286350b7e1dcc01f400383be136432c84e10c86131c272855d01ba017c02484b100fa000a0c8c66b028e199a0bcc70d0dee051e1d783ab01e6196206ec8e10bd60372097c25f0411049e0a683f7056e049c3d7844c824f0fdc15b82b3087e0d62063c4bf036101e63e2805f07f2178c01184e300f201fc086871302320e441eb407980be0fe42f180fb0296051c03c826f076101e603c81190fe50076423801c80ff239c1fc405580360a742f08055066d01c611a84b2803b110c2a7820b046a00cc0384017802e049c32a401789561f1400b8659099e05ac00b865909b6190c26b84cf0a7a136400e85d50f3a1dc43f281890ca6076c34c86c30dfa199c37b82270c31005e03f879d00fe077c31e807f02d6134426a83030c861f0c01d84e509f21d9c0c88455002d01fe00e864b0c8201fc06384ab0936193c097816b0cae07b412687710eb6069c322863d039e194c0bc84dd09c21944118864282f3007425584a10c9a119c07e88d5044504be181864e80ff191c1a8801d0c9501661a88646803b00740b5801d025e05ec255401d895601fc0bc801d0a221dec0c4401d825e065c00e86590baa073c26d864302f2135c01d853d018e128424d84c70a0a141c202834301fa01643278641036a17242e386050bb6194c32081a51052195a0d2c6610d9e1bb421487b4833b13341cb84c6803b13e40bc875505ea05e425582b903da069c00e80f902b620cc38987970aca05341978324832f1dc40cb41078e26040c08381d9005e1cfc1a1419789560fec0b541798f8605e4222812f8f3a065c0b54083805e09b42f98083009e027409781fc81071664041875c83371c6c2588686832f12ac3e18767032e0e642a4825307dd065e267865909aa190c3e184d100761d9c27281df1102064431e80178c8a031c09384ab064e126c3c3817f0c7218ec30285710f7a12140bb84b5002e210438640178592126c3c38635087a16dc12584a1083e105c0f98205002d06463e18652831f19ec24c86808097238c0a0804a801b0034199418990d614f4431402d805a00a446741858ce612c432d417b898e0fec266854b03cd035e40f86f8818f049c32a80c70956035c03fc07f09aa1344267839281af031c06b83fb0955035e06382cb0956031c18187c3001e0b6409f80d7022d0296321824b0149035e3e184d10076197c2558303093614e4263865908aa135427884f30c860fe419980e700861f4c10080d6822f045c33040c78cae031c02b887e818f031c0bcc77102d7195c0aac4b10c7d025e1a180970105053e36a84110df1049632984110c8d045e35f84110d95031e25587c502aa14f432c875b09561e0426681c7098e144432b84b1024e1284063813f053a0a5c3ce87970672191c08b86610cba093c09280f5089a106c0a7814501fa06ac41a800c824b1a442554117895613343cb83390f3a14f432c875b0f02071c2638511024e104441886cb0d42049432181170d2203d208bc6a109420e2420d863b022e15c431941258956128443d8053001a159400f80f5024a22220aac4cd098e144432b84b10252055409f879d03c2157426c81590ca605ac33186d70d2a1afc1bb84db0c86135c1c384290db505ae208863c82b31b6433584110e1d055632b84b100be18fa0a4c5870f7e0aea063c4cd098e05241d184ab0bda031a0a4c4ab07fa04fc0d18334827f196c33e84110d1104e60a487ca826306ec020412b84e2151a094c7c5095501fe255823900fd049e25687ab0c7d049607e841a823706941ff41198c121d34398802e820b0e0c347407f828208ec255402b871a01fc16282eb00560f941f3827f0f2501fe1c6807e81eb00ec2b7871881bb1c4437d87b90756136438340d78efe065a05cc2ab0552037415582a901ae233439f80b90081035e15580d681bb003406bc78b005e1e340b58834819706bc00540c98d8e115c36140c78f3e11da058c7c7066502ae38b86ae810f150c1344081877e2322038c31309ee06143f7406b830e0e7a02ec2a50f1e11cc204862f1185012e16780f50fdd01264038684807f1cec17284fc8073004c27088ea806f0ff414587508067110c11a80b0804f0c2c01740258552086a011c4390192117c26e842505a21edc42c402187ee0fe414e80ef01ea20e400f401581de03d4385400587361d4a000c0050cb2028c31280050002116c00a40018002194c31280a309ca008443880158b82221400a40218146195401083d50b76189410684b109ca07c428984eb004a008c2cf8026804715640ca81c7115e008c31e402782ae12c40c780150c4a083427585c1059a009c2e8813f07aa16ec0cd832b006e0ca2012c0150c4a144c2e0813f0962083427582cd02ae00042db85bb031e0f6c0eb87a10336167c2208025065600ca01bc0150c4a170409f84b1041a13ac166806b0a5d008618585590c4a083425880d70a261704275842706e6123c17d83e4802b0014051801500421952019c3650651008e0c3803f050a046c06683c7005e004408240218a26196200ac5bb031e0834258819d000216dc31285c109d60b340478023002a15a4220859d0b22035c0ab85d1082a07cc0fb80ab0066008403840258c4a170405185b70962)) (q (ReplayFast.packedGroup 6 0x1dc440684d501ca136c1e5811d09be01ec00880ef0eb6009408380210182040e09c844c81df0474263855d04161824270860b0be200bc14b8203021a040c07788450809043602782ec81cb131c26a811d00f61a7426f86410a22039429e875b0cb21fdc01d84e1002618dc2e387c50042004400c81a7027203f4064818d0c7d0396270864d023a01ec32087c501ca14ec32c810d01fa193c34e86470c7e06340a483510d8504363e28405044612243e740e589aa136c2ae40dd809205bc0fe40c985761912060c2df0a6901ee270807a81430284122407b89b601ec26a8656811718942e683770bca020e24f801706d101ee04184e5023a1f140ef804501ca017c03d8279021a022c14b80790f3e013c03b8131099901ee08e84df041603240ef80dd023220cc1eb8079021a111c09d807b0181039627282f481bb1334137826d0372039401740838c9a04741ae84e50eb606240ef86590f8a13343ce84df0076020c13c810f021a06e40458297026e0ccc1b986530266037409f8411029e12c409386da826f17cc0a2804f026e0fe20a2c81710fa07f209bc5e30bfe07f206ec13301ba1b2436181710cf60ed4258880a81bb139406e84290ed21bdc0cd8215076a12f43e4413389ca19b43338185024f0ed425e880a81bb0e740c74083823a1e7412980810d7606a40c5808310ea02c40e280dd00c1047626a80f98cae00d601b8648806300d401840e58556101a063c215018e063435c40cb833e161205dc7c5017603942f380bd068e032c3e2885e81cb1f143c7885f019714f41a740c1818207f2064c2f3058d03060b6813281470a940318061052a0a3c148409181de1cd2037c6670cb612f4417406d8c52188c2e5858906d60da4036806f002e0b0415f84a707e60952034c22d054e00ba020c0a30da100e612780c6806f238404880e5049a00da018c031036500de01b80cb0ca500de0488039023a0c9c27280cb0ee21f041ca803701f203940e7853d0cb212bc06484cd102a02040d181a1024e193418d837b0082137c32181c10c82064c3dd86250d361912020c4e509c604a41a180410752030403481fb06d6121c2bf86350c5a1f4434f412981d61cfc2ca88cd02da07f2093c4dd0c2e0ef43f3411d8f3a0242065c05f01230394093875b0a7a032c193812903ca194c2668039105a024432686590d7606a408e844f080204dc055873f0ef904de1bd84af028a1904311876b097e04dc27f41458fa214c2094c0e501960e92093c0cb0122193401c83270d2e039429e865903ca049a065c0910c9a0dec01c80e50a7a1964257835d01921d6c26681df038e032c32d867b0d1204fc0bf812909be190c45a88b1049612e2094c68901ca14f432c84af068a1a1c40788010901032e072875b06ba14f40ef80390cb2032c417864309be0d1431e86450c8e194c32884110a15032e072835d099a071c1bd8039064e128c32282150d761ec40cc40c980720d32048c0e50122032c270853d0cb21d6c4124091819603941d280e506ba1d6c19384e5007213740c084e101ca14f432c80cb0ca6190c45880c90bb204a430b83bd06821aec464803700c20c54078838f06e202441f34129897a05c434081770ccd032e06581df01ca14f4092c4f50cb1032e072875b019504762028403023a00da065c4e101ca0794458864309ba14f432c803b019218d40ef88ea819312bc27286250146058a01cc4e5064e039429e86590eb6002c06481df024a1064065864d09c2183432187f7025200e431a80a30c7d04a626e834481971394072853d01921d6c19381250ca6196420c84af06f6032c45a87d109be14c2065c0e50a7a196427283270eb6002c06481df024a106409384f5019604a409bc24f0c8904a6072853d0eb60c9c04f800a8197032c31141278c7e192c3228641049e0d8a092c7710015042e0c6824f03921eea072c32701ca217a074c6bf022e03a436441018556212c1a440e988520c12072c64f064e0f2c1ab40e38606195a042c53d0cb212fc04240dd81e218040a280e481af13341df83c3005e05b408588350202079a065c76b0fd503263c087db101a032a024c16901c500fe25284cc801f0a9429d853d068212ec264850911a6003a001c03f0eaa000a01fc003007e1e4437f403f8006203426c8495009212c400180dd05c601143fb400380061bfc26b84c700061bfc29d803f01ae1c3a01fc0030c9a04941c2837706c2139406e80c9098e000c37f853b007e064401d8179085204a400780e9024e0562074c03f032203240018179085205fc26386ff0a7600ec06e80e9100504a624e841d025210f40ac86030f7904960bc8429019200fc0c8817f098e000c37f853b0076037409b849d002e107421e81290c060494240413782f2032401f819102fe131c00186ff0a7600ec06e87d10c5618142408137028e192a09bc03f0006131c37f853b02b2000c01f84c70dfe14ec272800f10be049e14d812681d3081c26d8642807f1dc426380030dfe077c17284d702f214ec01d8113019203743298049085212c410a84510c5218ac2de85c70bf607242ee8581031a00fc074841d084203fc1f883f3026e06d407680310ac21682074c0e702f2131c00186ff0a7600ec32680c909ca0afc1b082c106ce0fcc1fe83f900320b7400f813501da16842b0803101d1) (ReplayFast.packedGroup 6 0x190401080030a4200ec0038643002e003c00987a70c6a000432b885f00b2012c3c4400f801e005e00b80151075003e007852501f1003e00b8007002a19dc0018021002600f433d800f07f6195c0c487dd0d3a22c426c84d7063a02240cc804301ce2364161400f807a000c00b867b001e00fc26c864d0082195c258806e808314e401fc0150c82005c01e867b000e190c00180130cb2115425f882f008100f601d833b002a005c2638511007a193401f804182f6195a01fc0070c86005432081c90402092400b867700060084258800106ee0f742e285d9024606641448653018a09f40be80d501fe03b410885a10b26016a01ec00300261364269855c8077005c31f400f8076003c263403b802a005c00386410cb21a740e08677037900560208015079a0d041a182a900c60184439835a802b0054009800305ea000c0ef801709a6134401d863f0042196432683ad0c8a004c22a86590006001c32180a50b36090200ac65300071f9400b87c3002611540038643000600543e18657006e192432c84bf0c82000c00b807d098e1f0c00383a3023200f414b802900c60d0c3fa83c9021a01e421d84e28007196400184bf013d000e3e18657006e19240ef801308aa196400387c30cae005c001815508b1000e00b8013000e190c001863f004a183a00bc041002e1f0c0108013007e0d5c00384d1098e133c27883928083010432540178082192c3ce877100be012432b806509b21934036801700df135c3658021007603a200bc0490d7e017c08b86cb0312195c010849d002e135c01d86c9085211fa036c1cf0cae00841bb8641000e190c036849b093e005c037863d0ba6194a037c0070c86176c2ec85c70b9a16e43ea836880db195c01083770c82062400386430ca618f40ae85aa80cb004c17a40498026012402f803e8093195c01b80410f8a1b8a020c33b0082004c42f404180420d4401ac7c50c8d00b60c9820708520ddc03684ec8057133c32b4025800218d2010c0130c9d00560b582e28027038c27280130eb60622009c013006a038a009c75b000e190c071853d0cb2004c015877103be19040e086770d3a192c0d687bb012619ec31981750f8a00440128021020e04e408f87c7002900ae0098771002614f432c80e3000e190c0ef81c10cee1a74015864d015218d4049863e8057077c32080e309ca14f432c861107b20a7400884dd0076106c07e81030041004e071853d0cb2001c32187c50c8a004c19d84bd105e00ac329806f027e08c434384dd02fe14f432c80070c86038c103824b0c9a02a431d85710fb209da015c0130c8a18f4329879d000e190c07182070a7a1964125864104fa175c3b588570152194400cc4dd0c99004e3e2801900261934015879d0cce00b437c40198c8a1f14003864301c614f432c86530082199c32d80190126042c320401981c6139429e80070cce00ac00c4041800e190c07186450a7a1964020863e80271e741af80070a7a196407184e5002500b600386430a7a196432084bf03da038c3228207098609f42eb876b0f0e159407a402b899a184414e838d110e0c0400383bd09ba00aa009c641097e004c271401984a606a443a84e301561012009c75b0d22001c29e8659104a038a006c0e10285001e03d811d01820034009842700321f141fb83f9053a0a5c2f1802d007a07f400386010c4e02541994007803203040068013084e04741fc85e300f61f141fb8297005a00f40fe84d5098e138403b8006807b1c4c3c588cc800f001c01e834305860f7c199402d80fe09e401681108033004c213800d023a0fdc1fc829d009a052c110822b01420cca009c00d0182047426f807b0c82004c3e284e10c9a020c01d84d509b6195c32c886d097e022c342866b01de06340e5801903fe088418f80430895006600680c100f600641ca8631009201ec0608019072a047426f84db0026138404187c5001a09e430d88c1005204a41e883428093006408e807b0182004c26a84e1001a03742f980770585006603d864109be030426d86590026135432b84e1010621b401d864d097e022c00686850cd6072c0c6804901fa106c12380188093047403d84df09b6004c27080830f8a0a3430d88c100520f4403283428033047403d84df0182004c26a84e10106003402480df03fa0fe42f980190585020e060807b0889004e03d800d01820e92006c11d01ca004c00681268027109c3cb400d80f61904072853d0cb212fc060811d049a073c26a875b0312137c01d8657032a07c4009872b0c6e18d431c863b0b8e18942e686050ae204b4041837306fa0dfc00680b9099a221c3cb8223067203f41fe80c9053a128422684e9026a087c29e8659049e194c31e817f0185003608e80e5049a1d6c29e807b09be221c00682f701ae0ab2041c0830e7104b608e855301c9030e241827b05fa030c1f3401386be039429e8659023a0ea41da80130c7218142a984d501ca09343ad818909be00ec06080b90d86199c37c814f0f7902e608e80e500f60d0c1a081ed01d6069c05c8797044a1b7a009c07b0c82039429e8659097e135408e824d0eb6062426f803b002613fc012834311920d0412381ed01d6069c112812d0251022e1d6808b106d049e270864c81df12fc386870f0d8e19ac0ac8429049e208c3de40e589aa136c02f819c8183))) (q (q (ReplayFast.packedGroup 6 0xdbc3ac86d2803f002c031812701e6005c10a81570006012c03984c50c2a15b4000806b0d6e1af4214808d003222a200ec0f30006006401d40178016191200ac469050e16f42e3804700a61ecc007c0550bad002e010800f0026003c005801707820252007c00b002e1f14001805f0a8a0f04040834105ae00bc3a78726801701c4030800b01521d14032400b8c7e002c006800f0006011432c801700e6190440c801b031a055c26280330c2a184c312876b0b860b9c09781cd000d003e31f800d00060114039800f0e8a18f432c840f002a0162007c00b002e00343a28003008a01cc3e280810112094c262802f0c2a0544312800105ce058432c8643000e137c1dc86b30ed9002e00b800b00b201f4001807b001e0cca00ac78f002a113c1d4876c802b0a943bb80a30691003600186528013063400082590f75001e1db805b0aed000e001800d00c60082001c00302ae0082001c0030c7e003400e802b007a11942d7840301fa007c00a84db0012190c00085c50fd2001c016401f800611942f786090082177c00f88cc803b007401180030012017a003c54108ca001c280803f01ee09cc034400988ca150418880bb00ea0022002c62504260012011c003003a11942d786090bbe1e3400fc0bd0ee900762f580030bde0102006c021003a01dc00680030a86119401380b704c61e7c0678035010e1e0c01785e90616156c1cd83ea803b01dc2f5400d8042003400182670a86119428085ea801b000c133854300d90016037867e8007000c00987c500be000e00e801700ee013410587c50d76013c01483c304a60d0c0088037017a02cc39f80910046001400680f10f8e02c400f8003013a01e2002c3f9000a122a027c6bb0c121d3401788cd0f5a182c011800300fe1e7c223804f016101fe0b681670c1610140b283f9092603ec0a583e100f101de00b807700fe020c02c40778ab218243a6802f0232233420280750306182c0b2830f00ed020e2ac86090416020c3a6802f0232233420281830c16059403bc03500ed020e2ac80cd07860fa41a187c7000a02f4141407f819a156418883c307d9007600e80618106017a00ec01700fa002c04c80590d760074105807b01d6018400c88e48047008c2f18860802f022c00b406f80de0004356407983fa17cc1994003800601fa03bc0030279012e001804a808b000c0224073800605aa015c003005501c6001865680df000c377406b8c4a0004274852b0d51009e2328263030e125c305802680b710cc1be807280ab1dac12781570f461d2417480af067a057a029c24f018d00ce10e834b011e02b200ec07d0685002e03e87368007000c00e85510066002c02d40338006007403780550066014a02ac01d00de0e64035805480df10b4037401d800601bc00e801680d701ac009804300d701bc0358443000611742a781871042140c3a688bd109a0284038406b8006153c03540718ae6158c1a1406f80de005c045806f80a601340094053800615441cc876f066201dc14e805280cb1c5431e4053828201c2007c0810e6e025a005c00f0007002c0018016809b206402c400b809a2064005404d8006004a024c76b0b860ba403383f50196019201dc795070205cc049401b881a191a005c0590007133c005800300360122005c7c50082133c01d800b0132002c02f854d060d002e021837907320cc401d825300161e4c3b7806f07ce13440ec83bf021e027c01f81c3037e0cfc05540438f8a017a01dc4cf0f8a00ec00dc54d07320de400d844309ee01343b1403b804213441cc805f0662002c1bc8043002200dc09280a909aa19dc322806f01a21e4c1f383a903b20efc05a80790c261dac029803b020902d6044889f08f501e60e884ad0c7d00ee01d86bc80a701e404083a9012d00ee10080ac8017002c0fc83a10169002e26780b900a6002c423803a80df0b5403740b98082014e1bc8053028211da05ac1f90452112414e811b066d02ae465840a81531a3401040a588ea11ea050c2370ffd027e3ca88cb070102661298118812b1cdc02c40938212186a045c7c5008102262b3866f08261b72042c12b08e60f3408040838f8a004a03fc35f09c501f61de864c80f70e34326407989ea1caa039c4a900e5006e00d80b480ef006c1a9406f82b60c62036c3cd02a5019e291825080cb12fc2df4063813218fa030c3710c99000e001851a80bf000c1aa405b800602fa02cc0030579015e00180568097000c299404980061472022c003096d01060018606807f000c0f7403d80061b3201dc0030abd00de00181e8806b000c0f5402d80061a8a015c0030e4900860018654802f000c2b54015800617d2009c003069d001e23287948007000c3aa8006801f08cc005c23900cd001e00a80070016038c00780370a7a196400986eb0a2a000c0f2836e802b003c00580e3006e0214001400b801e002c157843680271f6c001400f8006001c3c084c70a22152c2aa853f0cae196426687dd03ba190425f88248017002c01a86d3006e038c21b400b80061e4401a84ab0006001c32186590f02004c32084bf002a002c3e1875f001d0056406800280270114001400f8cae0b8c01b86e68007191400780130cb2135c0038643002a190426084d90c9a0c8401081470006194c29b8651005a00aa009c013001f003c3254013802a) (ReplayFast.packedGroup 4 0x34c2de80490bae014a007c4f9003a005c10a800b00c6055c001804b00e620c4350808d031a0a1c01c85bd0b8e036c08a87b30062003a00fc4f9003a005c005806302ae000c0258073098a001c2b688310119002600e800b00c6000c025801f0046103434a80090d55008e00e800b09f2070400b806302ae000c0258073098a15b4046401f8006002c02586a100121ada00ec01d00261f1402f801d803a005c10a800b00c6000c00f800d005200ac2078023004a022402e8674804700340058063002e085400e801f005200ac206840f0046017402c402b8006002c0258073098a0d2c30a837b10360012014c00d003e007427c8007081e1034011863d004b1e5439787f10701007e00b800b00c6000c02580730f8a007c00680250c2a1314044840d0702021437040258006002c025862500020864028802509b6009e26f8892804b1af426b86b4803f1f1400e8003001a001c044840d0f2a1cbc1c0844f048e1fc43a580250d55001e00b82150016018c0ab8003009601cc262834b0c2a184c30e837f0c4a1dac2b882e7014e019c003401d803e0074009401f803a000c3e2801f01121e5439782f9111e05341b681e2803b007c006840f003a18f2011c157004600a4013867480531d6404d40278006002c02580730855008e001800b0096)) (q (ReplayFast.packedGroup 3 0x5c00580630006012c03984c5000e185430e86250b7615c410c805300322292004c001003a005c00580630006012c3c782a5089e102407e80091032173a004c18d049e106a000c0430002136c00880090016018c3e2801d002e0854001804b0dc21a9c206818d003d004600080090006136c39140018012002c3e2801d002e055c001800f001a008c044840d014a1a543558001049200dc00885c50af60482011c003002e007400580630cee0854025801f86960dd4056400f8e461b8435386bd081a0362004c00b00c61f1400e801702ae000c02580730012049c00f80890226003c2068695031a093c01c808d0a5a) (ReplayFast.packedGroup 2 0x57004218fc0388001002600341e5801b0796001c000801d002e085400580630006012c03984c50c2a189410c800901e6136c00240098006009c0074007801a000400e80170016018c0ab8003009601cc0048007081a1b4c34a818d049e0052003c00d003a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398691 : (runProg 6 (evenMask 217) (s2398691,get4 s2398691 0) p2398691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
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
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h12 h44 h76 h114 h115 h116 h122 h123 h125
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3903 u12 12) u76 76)
  have u66 := (R (R Z3904 u12 12) u76 76)
  have u3 := (R (R Z3943 u12 12) u76 76)
  have u67 := (R (R Z3944 u12 12) u76 76)
  have u8 := (R (R Z3979 u12 12) u76 76)
  have u72 := (R (R Z3980 u12 12) u76 76)
  have good : Claims4 f s2398691 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1482,(R u115 Z2639 115),Z3826⟩,⟨(R Z628 u69 69),Z1635,Z2881,Z4053⟩,⟨Z925,Z2017,(R Z3234 u61 61),Z4132⟩,⟨Z1196,Z2341,Z3382,Z1196⟩⟩,⟨⟨(R u7 Z295 7),Z1509,(R Z2724 u61 61),Z3868⟩,⟨(R u70 Z679 70),(R u115 Z1775 115),(R u57 Z2918 57),Z4073⟩,⟨(R Z1001 u116 116),(R u57 Z2076 57),Z3272,Z4163⟩,⟨Z1306,Z2372,Z3488,Z1306⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1530,(R u114 Z2786 114),(R (R Z4017 u12 12) u76 76)⟩,⟨(R u71 Z732 71),Z1869,(R u57 Z3015 57),Z4091⟩,⟨Z1079,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3298,Z1079⟩,⟨(R (R Z1371 u89 89) u123 123),Z2414,Z3570,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨Z516,Z1553,Z2835,Z4035⟩,⟨(R u65 Z824 65),Z1958,(R u125 (R u121 Z3150 121) 125),Z4112⟩,⟨(R u7 Z1130 7),Z2278,Z3317,(R u7 Z1130 7)⟩,⟨Z1414,Z2475,Z3641,Z1414⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1486,(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123),Z3833⟩,⟨(R u6 Z644 6),(R u1 Z1659 1),Z2887,Z4059⟩,⟨(R u115 Z933 115),(R Z2034 u8 8),Z3245,Z4138⟩,⟨(R Z1210 u72 72),Z2348,Z3388,(R Z1210 u72 72)⟩⟩,⟨⟨(R u71 Z311 71),Z1514,Z2755,Z3876⟩,⟨(R u7 Z695 7),(R u115 Z1786 115),(R u57 Z2947 57),Z4077⟩,⟨Z1022,(R u44 Z2121 44),Z3276,Z4167⟩,⟨(R (R Z1319 u89 89) u122 122),Z2382,Z3501,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨Z440,Z1535,(R u114 Z2796 114),(R (R Z4021 u12 12) u76 76)⟩,⟨(R (R Z760 u8 8) u12 12),(R u6 Z1915 6),(R (R (R Z3100 u116 116) u122 122) u123 123),Z4097⟩,⟨(R u70 Z1099 70),(R (R Z2222 u105 105) u123 123),Z3302,(R u70 Z1099 70)⟩,⟨Z1376,Z2419,Z3577,Z1376⟩⟩,⟨⟨Z580,Z1569,(R u115 Z2839 115),Z4039⟩,⟨Z847,(R u7 Z1978 7),(R Z3180 u61 61),Z4118⟩,⟨(R u71 Z1148 71),(R Z2297 u61 61),Z3321,(R u71 Z1148 71)⟩,⟨(R Z1424 u76 76),(R Z2484 u108 108),Z3733,(R Z1424 u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z1491,Z2666,Z3854⟩,⟨(R u70 Z661 70),(R (R Z1687 u105 105) u113 113),(R Z2907 u116 116),Z4063⟩,⟨(R Z945 u67 67),Z2054,Z3264,Z4144⟩,⟨(R u57 Z1225 57),Z2359,Z3417,(R u57 Z1225 57)⟩⟩,⟨⟨(R u1 Z370 1),Z1519,Z2762,Z3880⟩,⟨(R u71 Z714 71),Z1826,(R u57 Z2953 57),Z4081⟩,⟨(R Z1051 u69 69),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3280,(R Z1051 u69 69)⟩,⟨Z1344,Z2390,Z3521,Z1344⟩⟩,⟨⟨Z457,Z1543,Z2808,(R (R Z4027 u12 12) u76 76)⟩,⟨(R (R Z786 u72 72) u76 76),(R u70 Z1938 70),(R u125 (R u121 Z3136 121) 125),Z4101⟩,⟨Z1110,(R u44 Z2228 44),Z3306,Z1110⟩,⟨Z1382,Z2432,Z3596,Z1382⟩⟩,⟨⟨(R Z602 u5 5),Z1578,(R u115 Z2845 115),Z4045⟩,⟨(R u114 Z878 114),(R u71 Z1994 71),(R u125 Z3186 125),Z4122⟩,⟨(R u71 Z1155 71),(R Z2324 u105 105),Z3339,(R u71 Z1155 71)⟩,⟨Z1428,(R u57 Z2505 57),Z3756,Z1428⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1497,Z2713,Z3861⟩,⟨(R u70 Z673 70),(R u114 Z1731 114),(R Z2911 u116 116),Z4067⟩,⟨Z973,(R Z2063 u72 72),Z3268,Z4159⟩,⟨Z1291,Z2367,Z3443,Z1291⟩⟩,⟨⟨(R u1 Z386 1),Z1525,(R u114 Z2780 114),Z3884⟩,⟨(R u71 Z726 71),Z1852,(R u57 Z3002 57),Z4087⟩,⟨(R u6 Z1067 6),(R (R Z2169 u108 108) u122 122),Z3291,(R u6 Z1067 6)⟩,⟨Z1353,Z2398,Z3563,Z1353⟩⟩,⟨⟨Z474,Z1547,Z2815,(R (R Z4031 u12 12) u76 76)⟩,⟨(R u1 Z804 1),(R u70 Z1947 70),(R u125 (R u121 Z3143 121) 125),Z4105⟩,⟨(R u7 Z1124 7),(R u44 Z2235 44),Z3310,(R u7 Z1124 7)⟩,⟨Z1393,(R u44 Z2440 44),Z3615,Z1393⟩⟩,⟨⟨Z613,Z1610,Z2859,Z4049⟩,⟨(R u114 Z889 114),(R u71 Z2003 71),Z3211,Z4128⟩,⟨Z1172,Z2334,Z3375,Z1172⟩,⟨(R Z1454 u61 61),(R (R (R u114 (R Z2589 u113 113) 114) u116 116) u122 122),Z3803,(R Z1454 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1483,(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123),Z3827⟩,⟨(R u6 Z635 6),Z1637,Z2883,Z4054⟩,⟨(R u115 Z928 115),Z2023,(R Z3235 u61 61),Z4135⟩,⟨Z1198,Z2343,Z3384,Z1198⟩⟩,⟨⟨(R u7 Z296 7),Z1510,(R u125 Z2728 125),Z3873⟩,⟨Z682,(R u115 Z1778 115),(R u57 Z2922 57),Z4074⟩,⟨(R Z1002 u116 116),(R u57 Z2081 57),Z3273,Z4164⟩,⟨Z1309,Z2374,Z3491,Z1309⟩⟩,⟨⟨Z421,Z1532,(R u114 Z2790 114),(R (R Z4018 u12 12) u76 76)⟩,⟨Z739,(R Z1900 u69 69),Z3052,Z4092⟩,⟨(R u70 Z1089 70),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3299,(R u70 Z1089 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z2415,Z3572,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨Z519,Z1565,Z2836,Z4036⟩,⟨(R u65 Z830 65),(R u7 Z1967 7),(R u125 Z3155 125),Z4113⟩,⟨(R u71 Z1139 71),Z2280,Z3318,(R u71 Z1139 71)⟩,⟨Z1416,Z2476,Z3675,Z1416⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1487,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3835⟩,⟨(R u6 Z647 6),(R u65 Z1670 65),Z2899,Z4060⟩,⟨(R u115 Z937 115),Z2045,(R u125 Z3251 125),Z4139⟩,⟨(R Z1213 u72 72),Z2351,Z3390,(R Z1213 u72 72)⟩⟩,⟨⟨(R u71 Z312 71),Z1516,Z2756,Z3877⟩,⟨(R u7 Z700 7),(R u115 Z1789 115),(R u57 Z2949 57),Z4078⟩,⟨(R Z1027 u5 5),Z2124,Z3277,(R Z1027 u5 5)⟩,⟨(R (R Z1320 u89 89) u122 122),Z2383,Z3512,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨(R (R Z443 u2 2) u12 12),Z1538,(R u114 Z2797 114),(R (R Z4022 u12 12) u76 76)⟩,⟨Z769,(R u6 Z1920 6),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4098⟩,⟨(R u70 Z1100 70),(R u44 Z2224 44),Z3303,(R u70 Z1100 70)⟩,⟨Z1377,Z2421,Z3589,Z1377⟩⟩,⟨⟨Z590,Z1570,Z2840,Z4040⟩,⟨Z856,(R u71 Z1988 71),(R Z3181 u61 61),Z4119⟩,⟨(R u71 Z1150 71),(R Z2299 u61 61),Z3328,(R u71 Z1150 71)⟩,⟨(R Z1425 u76 76),Z2485,Z3735,(R Z1425 u76 76)⟩⟩⟩,⟨⟨⟨(R u6 Z261 6),Z1492,Z2667,Z3858⟩,⟨(R u70 Z664 70),(R (R Z1717 u2 2) u50 50),(R Z2908 u116 116),Z4064⟩,⟨Z951,(R Z2059 u72 72),Z3265,Z4145⟩,⟨(R u57 Z1229 57),Z2360,Z3422,(R u57 Z1229 57)⟩⟩,⟨⟨(R u1 Z373 1),Z1520,Z2767,Z3881⟩,⟨(R u71 Z717 71),(R (R Z1849 u108 108) u116 116),(R u57 Z2956 57),Z4082⟩,⟨(R Z1053 u69 69),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3282,(R Z1053 u69 69)⟩,⟨Z1345,Z2392,Z3522,Z1345⟩⟩,⟨⟨Z466,Z1544,Z2809,(R (R Z4028 u12 12) u76 76)⟩,⟨(R u1 Z795 1),(R u70 Z1941 70),(R u125 (R u121 Z3137 121) 125),Z4102⟩,⟨(R u7 Z1116 7),(R u44 Z2229 44),Z3307,(R u7 Z1116 7)⟩,⟨Z1386,Z2434,Z3602,Z1386⟩⟩,⟨⟨Z607,Z1579,(R u115 Z2849 115),Z4046⟩,⟨(R u114 Z880 114),(R u71 Z1997 71),(R u125 Z3187 125),Z4123⟩,⟨(R u71 Z1156 71),Z2329,Z3341,(R u71 Z1156 71)⟩,⟨(R Z1450 u61 61),(R u57 Z2506 57),Z3762,(R Z1450 u61 61)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1499,Z2719,Z3862⟩,⟨(R u70 Z674 70),(R u114 Z1733 114),(R u57 Z2914 57),Z4068⟩,⟨Z978,(R u57 Z2070 57),Z3269,Z4160⟩,⟨Z1292,Z2368,Z3445,Z1292⟩⟩,⟨⟨(R u65 Z396 65),Z1526,Z2782,Z3886⟩,⟨(R u71 Z727 71),Z1857,(R u57 Z3003 57),Z4088⟩,⟨(R u6 Z1069 6),Z2170,Z3295,(R u6 Z1069 6)⟩,⟨Z1356,Z2399,Z3564,Z1356⟩⟩,⟨⟨(R (R Z496 u3 3) u12 12),Z1549,Z2820,Z4032⟩,⟨(R u1 Z806 1),(R u70 Z1949 70),(R u125 (R u121 Z3144 121) 125),Z4108⟩,⟨(R u7 Z1126 7),(R u44 Z2237 44),Z3312,(R u7 Z1126 7)⟩,⟨Z1405,Z2459,Z3616,Z1405⟩⟩,⟨⟨Z618,Z1612,Z2860,Z4050⟩,⟨(R Z892 u66 66),(R u71 Z2004 71),Z3231,Z4129⟩,⟨Z1176,Z2335,Z3376,Z1176⟩,⟨(R u125 Z1474 125),(R (R u114 (R Z2590 u113 113) 114) u116 116),Z3806,(R u125 Z1474 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1484,(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123),Z3829⟩,⟨(R u6 Z638 6),Z1638,Z2884,Z4055⟩,⟨Z929,Z2028,(R u125 Z3239 125),Z4136⟩,⟨Z1204,Z2345,Z3385,Z1204⟩⟩,⟨⟨(R u7 Z297 7),Z1512,(R Z2749 u113 113),Z3874⟩,⟨(R u7 Z688 7),(R u115 Z1780 115),(R u57 Z2927 57),Z4075⟩,⟨Z1013,(R u57 Z2083 57),Z3274,Z4165⟩,⟨Z1312,Z2379,Z3495,Z1312⟩⟩,⟨⟨Z427,Z1533,(R u114 Z2791 114),(R (R Z4019 u12 12) u76 76)⟩,⟨Z749,(R Z1901 u69 69),Z3074,Z4093⟩,⟨(R u70 Z1093 70),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3300,(R u70 Z1093 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z2416,Z3574,(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R (R Z521 u67 67) u76 76),Z1566,(R u115 Z2837 115),Z4037⟩,⟨(R (R Z840 u89 89) u113 113),(R u7 Z1968 7),Z3158,Z4114⟩,⟨(R u71 Z1142 71),Z2283,Z3319,(R u71 Z1142 71)⟩,⟨Z1419,(R Z2482 u108 108),Z3689,Z1419⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1488,Z2664,Z3837⟩,⟨(R u6 Z648 6),(R u65 Z1673 65),Z2901,Z4061⟩,⟨(R u115 Z939 115),Z2048,(R u125 Z3253 125),Z4142⟩,⟨(R u57 Z1220 57),Z2356,Z3412,(R u57 Z1220 57)⟩⟩,⟨⟨(R u71 Z313 71),Z1517,Z2757,Z3878⟩,⟨(R u7 Z701 7),(R Z1794 u67 67),(R u57 Z2950 57),Z4079⟩,⟨Z1035,(R u44 Z2130 44),Z3278,Z1035⟩,⟨Z1322,Z2385,Z3517,Z1322⟩⟩,⟨⟨Z453,Z1540,Z2803,(R (R Z4023 u12 12) u76 76)⟩,⟨Z775,(R u6 Z1925 6),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123),Z4099⟩,⟨(R u70 Z1102 70),(R u44 Z2225 44),Z3304,(R u70 Z1102 70)⟩,⟨Z1379,Z2425,Z3591,Z1379⟩⟩,⟨⟨Z596,Z1571,Z2841,Z4043⟩,⟨(R (R Z868 u2 2) u50 50),(R u71 Z1991 71),(R Z3182 u61 61),Z4120⟩,⟨(R u71 Z1152 71),(R Z2301 u61 61),Z3333,(R u71 Z1152 71)⟩,⟨(R Z1426 u76 76),(R Z2486 u108 108),Z3739,(R Z1426 u76 76)⟩⟩⟩,⟨⟨⟨(R u6 Z262 6),Z1494,Z2707,Z3859⟩,⟨(R u70 Z668 70),(R u114 Z1722 114),Z2909,Z4065⟩,⟨Z952,(R Z2060 u72 72),Z3266,Z4146⟩,⟨Z1269,Z2362,Z3425,Z1269⟩⟩,⟨⟨(R u1 Z376 1),Z1522,Z2768,Z3882⟩,⟨(R u71 Z721 71),(R (R Z1850 u108 108) u116 116),(R Z2972 u50 50),Z4085⟩,⟨Z1057,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3283,Z1057⟩,⟨Z1346,Z2394,Z3524,Z1346⟩⟩,⟨⟨(R (R Z468 u66 66) u76 76),Z1545,Z2810,(R (R Z4029 u12 12) u76 76)⟩,⟨(R u1 Z798 1),(R u70 Z1944 70),(R u125 (R u121 Z3138 121) 125),Z4103⟩,⟨(R u7 Z1120 7),(R u44 Z2231 44),Z3308,(R u7 Z1120 7)⟩,⟨Z1388,Z2435,Z3613,Z1388⟩⟩,⟨⟨Z610,Z1587,(R u115 Z2850 115),Z4047⟩,⟨(R u114 Z884 114),(R u71 Z2000 71),Z3198,Z4124⟩,⟨Z1163,Z2330,Z3372,Z1163⟩,⟨(R Z1451 u61 61),(R u114 Z2586 114),Z3763,(R Z1451 u61 61)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1500,(R Z2721 u61 61),Z3864⟩,⟨(R u70 Z676 70),(R u114 Z1736 114),(R u57 Z2916 57),Z4069⟩,⟨Z979,(R u57 Z2072 57),Z3270,Z4161⟩,⟨Z1294,Z2369,Z3446,Z1294⟩⟩,⟨⟨(R u65 Z399 65),Z1528,Z2783,(R (R Z4015 u12 12) u76 76)⟩,⟨(R u71 Z729 71),Z1860,(R u57 Z3011 57),Z4089⟩,⟨(R u6 Z1073 6),(R u44 Z2177 44),Z3296,(R u6 Z1073 6)⟩,⟨Z1365,Z2409,Z3566,Z1365⟩⟩,⟨⟨Z512,Z1550,Z2821,Z4033⟩,⟨(R u1 Z811 1),(R u70 Z1950 70),(R u125 (R u121 Z3148 121) 125),Z4109⟩,⟨(R u7 Z1127 7),(R u44 Z2240 44),Z3314,(R u7 Z1127 7)⟩,⟨Z1408,Z2463,Z3619,Z1408⟩⟩,⟨⟨Z619,Z1627,Z2863,Z4051⟩,⟨Z898,Z2011,(R Z3232 u61 61),Z4130⟩,⟨Z1178,Z2337,Z3378,Z1178⟩,⟨(R Z1475 u89 89),(R (R (R u114 (R Z2591 u113 113) 114) u116 116) u122 122),Z3817,(R Z1475 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1485,(R (R u115 (R Z2643 u113 113) 115) u116 116),Z3830⟩,⟨(R u6 Z642 6),(R u1 Z1658 1),Z2885,Z4058⟩,⟨(R u115 Z931 115),(R Z2033 u8 8),(R u125 Z3240 125),Z4137⟩,⟨Z1207,Z2346,Z3386,Z1207⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1513,Z2753,Z3875⟩,⟨(R u7 Z694 7),(R u115 Z1784 115),(R (R u57 Z2929 57) u61 61),Z4076⟩,⟨Z1019,Z2117,Z3275,Z4166⟩,⟨(R (R Z1317 u89 89) u122 122),Z2380,Z3498,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨Z431,Z1534,(R u114 Z2792 114),(R (R Z4020 u12 12) u76 76)⟩,⟨Z755,(R Z1902 u69 69),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),Z4094⟩,⟨(R u70 Z1095 70),(R (R Z2221 u108 108) u123 123),Z3301,(R u70 Z1095 70)⟩,⟨Z1375,Z2418,Z3575,Z1375⟩⟩,⟨⟨(R (R Z525 u67 67) u76 76),Z1567,(R u115 Z2838 115),Z4038⟩,⟨Z845,(R u7 Z1974 7),(R Z3179 u61 61),Z4115⟩,⟨(R u71 Z1146 71),Z2287,Z3320,(R u71 Z1146 71)⟩,⟨(R Z1422 u76 76),(R Z2483 u108 108),Z3696,(R Z1422 u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z1490,Z2665,Z3849⟩,⟨(R u6 Z651 6),(R u65 Z1679 65),(R Z2906 u116 116),Z4062⟩,⟨(R u115 Z942 115),Z2051,(R Z3262 u123 123),Z4143⟩,⟨(R u57 Z1223 57),Z2357,Z3415,(R u57 Z1223 57)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1518,Z2761,Z3879⟩,⟨(R u7 Z704 7),Z1799,(R u57 Z2952 57),Z4080⟩,⟨Z1041,Z2161,Z3279,Z1041⟩,⟨Z1343,Z2388,Z3519,Z1343⟩⟩,⟨⟨Z454,Z1541,Z2806,(R (R Z4024 u12 12) u76 76)⟩,⟨Z781,Z1926,(R u125 (R u121 Z3132 121) 125),Z4100⟩,⟨(R u70 Z1103 70),(R u44 Z2226 44),Z3305,(R u70 Z1103 70)⟩,⟨Z1380,Z2427,Z3593,Z1380⟩⟩,⟨⟨Z599,Z1572,(R u115 Z2844 115),Z4044⟩,⟨(R u114 Z875 114),(R u71 Z1993 71),(R Z3183 u61 61),Z4121⟩,⟨(R u71 Z1153 71),(R Z2302 u61 61),Z3335,(R u71 Z1153 71)⟩,⟨(R Z1427 u76 76),(R Z2487 u108 108),Z3746,(R Z1427 u76 76)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1496,Z2710,Z3860⟩,⟨(R u70 Z670 70),(R u114 Z1727 114),(R Z2910 u116 116),Z4066⟩,⟨Z958,(R Z2061 u72 72),Z3267,Z4158⟩,⟨Z1290,Z2366,Z3441,Z1290⟩⟩,⟨⟨(R u1 Z377 1),Z1523,(R Z2776 u50 50),Z3883⟩,⟨(R u71 Z723 71),(R (R Z1851 u108 108) u116 116),(R u57 Z3000 57),Z4086⟩,⟨(R u6 Z1063 6),(R (R Z2168 u105 105) u122 122),Z3284,(R u6 Z1063 6)⟩,⟨Z1347,Z2396,Z3534,Z1347⟩⟩,⟨⟨(R (R Z469 u66 66) u76 76),Z1546,Z2814,(R (R Z4030 u12 12) u76 76)⟩,⟨(R u1 Z802 1),(R u70 Z1946 70),(R u125 (R u121 Z3142 121) 125),Z4104⟩,⟨(R u7 Z1122 7),(R u44 Z2234 44),Z3309,(R u7 Z1122 7)⟩,⟨Z1390,(R u44 Z2436 44),Z3614,Z1390⟩⟩,⟨⟨Z612,Z1609,Z2856,Z4048⟩,⟨(R u114 Z886 114),(R u71 Z2002 71),(R Z3210 u122 122),Z4127⟩,⟨Z1168,Z2332,Z3373,Z1168⟩,⟨(R Z1453 u61 61),(R (R (R u114 (R Z2588 u113 113) 114) u116 116) u122 122),Z3801,(R Z1453 u61 61)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1502,(R Z2722 u61 61),Z3866⟩,⟨(R u70 Z677 70),(R Z1741 u66 66),(R u57 Z2917 57),Z4072⟩,⟨(R Z1000 u116 116),(R u57 Z2074 57),Z3271,Z4162⟩,⟨Z1295,Z2371,Z3470,Z1295⟩⟩,⟨⟨(R u65 Z405 65),Z1529,(R u114 Z2785 114),(R (R Z4016 u12 12) u76 76)⟩,⟨(R u71 Z730 71),Z1866,(R u57 Z3012 57),Z4090⟩,⟨(R u6 Z1076 6),Z2214,Z3297,(R u6 Z1076 6)⟩,⟨(R (R Z1370 u89 89) u123 123),Z2413,Z3568,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨Z513,Z1552,(R u115 Z2833 115),Z4034⟩,⟨(R u65 Z821 65),(R u70 Z1951 70),(R u125 (R u121 Z3149 121) 125),Z4110⟩,⟨(R u7 Z1129 7),Z2276,Z3315,(R u7 Z1129 7)⟩,⟨Z1410,Z2464,Z3620,Z1410⟩⟩,⟨⟨(R Z627 u69 69),Z1632,Z2880,Z4052⟩,⟨(R (R Z921 u3 3) u51 51),Z2013,(R Z3233 u61 61),Z4131⟩,⟨Z1181,Z2339,Z3380,Z1181⟩,⟨Z1481,(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3823,Z1481⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398691 ok2398691)
