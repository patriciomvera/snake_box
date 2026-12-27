import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1866923 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3309867) (lf 286727) (lf 286727)) (node (lf 15906218149) (lf 15302393956) (lf 15906218149) (lf 15906218149)) (lf 129207314784459) (lf 1080992019110461608)) (node (node (lf 12013707411) (lf 3441009) (lf 12013707411) (lf 12013707411)) (lf 103916265447573) (lf 14698569875) (lf 69826572574799)) (node (node (lf 14832607389) (lf 1105944) (lf 14832607389) (lf 14832607389)) (lf 33539064504349) (lf 14832853197) (lf 13651122103079349665842)) (node (node (lf 88859811120685952352403462) (lf 15435874328) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691323553) (lf 15772442787) (lf 70927023841393))) (node (node (node (lf 303109) (lf 3440955) (lf 303109) (lf 303109)) (node (lf 11745452199) (lf 17046683720) (lf 11745452199) (lf 11745452199)) (lf 14832738507) (lf 131407411765419)) (node (node (lf 117108525670547) (lf 3219847) (lf 117108525670547) (lf 117108525670547)) (lf 828762948696850582) (lf 5839052823) (lf 131407411994831)) (node (node (lf 14966841503) (lf 15301640199) (lf 14966841503) (lf 14966841503)) (lf 106115557138605) (lf 1826911) (lf 8121147495)) (node (node (lf 1384489) (lf 128654135607336) (lf 1384489) (lf 1384489)) (lf 13356277955) (lf 130307497435301) (lf 141303956250817))) (node (node (node (lf 630829) (lf 3342673) (lf 630829) (lf 630829)) (node (lf 132504104607919) (lf 16912449622) (lf 132504104607919) (lf 132504104607919)) (lf 100949364644900102929465414) (lf 62129722662989)) (node (node (lf 1677893641) (lf 1187973) (lf 1677893641) (lf 1677893641)) (lf 136902151184567) (lf 1794139) (lf 62129722695761)) (node (node (lf 15235080355) (lf 12080783412) (lf 15235080355) (lf 15235080355)) (lf 69823216705567) (lf 17248805085) (lf 140754200363192)) (node (node (lf 8560118005452542083208) (lf 136351522422836) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125908377247941) (lf 1071984270166999206) (lf 3178765))) (node (node (node (lf 1695879) (lf 3424613) (lf 1695879) (lf 1695879)) (node (lf 12148170899) (lf 131956831289446) (lf 12148170899) (lf 12148170899)) (lf 132505178595533) (lf 132507057823949)) (node (node (lf 837756402579759250) (lf 14630821978) (lf 837756402579759250) (lf 837756402579759250)) (lf 105016045559979) (lf 122610245066907) (lf 141303419314385)) (node (node (lf 99517413531813) (lf 15704342545) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866543) (lf 6778806339) (lf 69826438225983)) (node (node (lf 837765199746654370) (lf 12886425658) (lf 837765199746654370) (lf 837765199746654370)) (lf 126457663250566) (lf 57731139051561) (lf 3277083)))) (node (node (node (node (lf 1204357) (lf 3375413) (lf 1204357) (lf 1204357)) (node (lf 3288719399) (lf 16644571256) (lf 3288719399) (lf 3288719399)) (lf 129207314768067) (lf 61030211084331)) (node (node (lf 12013756563) (lf 3391859) (lf 12013756563) (lf 12013756563)) (lf 828761849185206420) (lf 6241820741) (lf 69826438291535)) (node (node (lf 4228112407) (lf 12214255623) (lf 4228112407) (lf 4228112407)) (lf 68723570810925) (lf 139103053766869) (lf 15168323762)) (node (node (lf 100617059377319) (lf 16912449560) (lf 100617059377319) (lf 100617059377319)) (lf 106115288670369) (lf 107598678076773038304280644) (lf 17249067261))) (node (node (node (lf 1351813) (lf 3309887) (lf 1351813) (lf 1351813)) (node (lf 16040452263) (lf 126458065109076) (lf 16040452263) (lf 16040452263)) (lf 15906513101) (lf 1071986469458493610)) (node (node (lf 954848892909928580) (lf 3441021) (lf 954848892909928580) (lf 954848892909928580)) (lf 31339772813353) (lf 8120885333) (lf 140203773452495)) (node (node (lf 864779649745649808) (lf 15704580202) (lf 864779649745649808) (lf 864779649745649808)) (lf 139101174472861) (lf 69825364418639) (lf 8523800663)) (node (node (lf 57727649128485) (lf 139649252048936) (lf 57727649128485) (lf 57727649128485)) (lf 14161600707) (lf 1062975421309026468) (lf 3162371))) (node (node (node (lf 1679533) (lf 3293529) (lf 1679533) (lf 1679533)) (node (lf 8855234388183685070992) (lf 128657491050586) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 13893198023) (lf 68726792429613)) (node (node (lf 50031738740763) (lf 11275378728) (lf 50031738740763) (lf 50031738740763)) (lf 136901614280873) (lf 51133398278171) (lf 111225898279995991998988336)) (node (node (lf 29139809902627) (lf 1572881) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405495) (lf 17248805025) (lf 14020102025498824900668)) (node (node (lf 58827831877675) (lf 12886392886) (lf 58827831877675) (lf 58827831877675)) (lf 8412670172895966150788) (lf 1908841) (lf 3293453))) (node (node (node (lf 927837191354318982) (lf 3408231) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12550824099) (lf 131957099724906) (lf 12550824099) (lf 12550824099)) (lf 1728595) (lf 139104127590605)) (node (node (lf 4093878293) (lf 15436128358) (lf 4093878293) (lf 4093878293)) (lf 103916399583387) (lf 999920078253867162) (lf 9445818464107209818288)) (node (node (lf 6641602578041397330052) (lf 16644186232) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 7084410014100092207262) (lf 6913024035) (lf 14093884494345342271550)) (node (node (lf 3020251173) (lf 119859250413626) (lf 3020251173) (lf 3020251173)) (lf 44535120437257) (lf 66527500509225) (lf 3309861)))) (node (node (node (node (lf 1335431) (lf 3522869) (lf 1335431) (lf 1335431)) (node (lf 4228243499) (lf 704584) (lf 4228243499) (lf 4228243499)) (lf 7315497035) (lf 13355938164705535475786)) (node (node (lf 29138736029715) (lf 3252619) (lf 29138736029715) (lf 29138736029715)) (lf 93696104730989123407855654) (lf 121510330671253) (lf 132507192090831)) (node (node (lf 10805829783) (lf 1572999) (lf 10805829783) (lf 10805829783)) (lf 106115557187757) (lf 14832804045) (lf 8121131061)) (node (node (lf 127005338427555) (lf 102265856147496) (lf 127005338427555) (lf 127005338427555)) (lf 9445602264933595480224) (lf 107598678076773038304034852) (lf 17249067201))) (node (node (node (lf 319495) (lf 3211591) (lf 319495) (lf 319495)) (node (lf 62125695688745) (lf 138552693194836) (lf 62125695688745) (lf 62125695688745)) (lf 8707854109071898132676) (lf 62129722712165)) (node (node (lf 30238650343447) (lf 3383707) (lf 30238650343447) (lf 30238650343447)) (lf 66524279136297) (lf 8120885273) (lf 8855513644349823500462)) (node (node (lf 6644129827) (lf 16644104312) (lf 6644129827) (lf 6644129827)) (lf 9298023808194401697964) (lf 17114587355) (lf 7986667575)) (node (node (lf 89464347826474012186542088) (lf 12080185396) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1613893) (lf 108203214782563847118798918) (lf 3227907))) (node (node (node (lf 647185) (lf 3277149) (lf 647185) (lf 647185)) (node (lf 3691421747) (lf 139652607492186) (lf 3691421747) (lf 3691421747)) (lf 16040714439) (lf 132507057873101)) (node (node (lf 120407194837147) (lf 12483338298) (lf 120407194837147) (lf 120407194837147)) (lf 34638710399019) (lf 12765570287955625000986) (lf 141303419363565)) (node (node (lf 55528894341157) (lf 14227767313) (lf 55528894341157) (lf 55528894341157)) (lf 106115691372719) (lf 122060556337312) (lf 139104127525053)) (node (node (lf 129204361732267) (lf 119858981978166) (lf 129204361732267) (lf 129204361732267)) (lf 56629748359235) (lf 62129454243913) (lf 3244303))) (node (node (node (lf 663569) (lf 3359083) (lf 663569) (lf 663569)) (node (lf 33538661834789) (lf 136355548954736) (lf 33538661834789) (lf 33538661834789)) (lf 5704933395) (lf 8855504637150434525356)) (node (node (lf 10537361557) (lf 16643981317) (lf 10537361557) (lf 10537361557)) (lf 102816351084699) (lf 1810525) (lf 958563)) (node (node (lf 1368103) (lf 12214255640) (lf 1368103) (lf 1368103)) (lf 9371810785588483047582) (lf 15504023779) (lf 140203773386943)) (node (node (lf 90673421238059478307651620) (lf 131953878499386) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 50033081278531) (lf 136905372803303) (lf 3408169)))) (node (node (node (node (lf 1597603) (lf 3473719) (lf 1597603) (lf 1597603)) (node (lf 11879702699) (lf 15704342600) (lf 11879702699) (lf 11879702699)) (lf 7315628109) (lf 131407546245291)) (node (node (lf 46732801155093) (lf 3449251) (lf 46732801155093) (lf 46732801155093)) (lf 101717107957927) (lf 990909030104334484) (lf 132507192058031)) (node (node (lf 12819095707) (lf 14228185172) (lf 12819095707) (lf 12819095707)) (lf 103916399665309) (lf 16980353181) (lf 7852564565)) (node (node (lf 8486285992611741450374) (lf 11274993704) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 6644342851) (lf 130307497681093) (lf 17249050865))) (node (node (node (lf 1368199) (lf 3457357) (lf 1368199) (lf 1368199)) (node (lf 97318524526761) (lf 15435874390) (lf 97318524526761) (lf 97318524526761)) (lf 7449731147) (lf 68726792478821)) (node (node (lf 100615985488019) (lf 3539327) (lf 100615985488019) (lf 100615985488019)) (lf 66524279119897) (lf 8120770585) (lf 1974385)) (node (node (lf 12013838499) (lf 196625) (lf 12013838499) (lf 12013838499)) (lf 9298023808193998979228) (lf 140202699612367) (lf 17181909224)) (node (node (lf 128104447402149) (lf 125356405981236) (lf 128104447402149) (lf 128104447402149)) (lf 97926090784102505085681668) (lf 128108608643239) (lf 3482023))) (node (node (node (lf 647215) (lf 3162467) (lf 647215) (lf 647215)) (node (lf 3959873587) (lf 136354743648356) (lf 3959873587) (lf 3959873587)) (lf 62127843434569) (lf 130307900350637)) (node (node (lf 102815008776339) (lf 1089608) (lf 102815008776339) (lf 102815008776339)) (lf 11584834534455804051482) (lf 122610379350171) (lf 132507192074417)) (node (node (lf 125905424130211) (lf 14630920282) (lf 125905424130211) (lf 125905424130211)) (lf 140200686117023) (lf 140752254009504) (lf 1153060608667254972)) (node (node (lf 102816082649251) (lf 131953610063926) (lf 102816082649251) (lf 102816082649251)) (lf 98530627489893313900199942) (lf 66528037642341) (lf 3195157))) (node (node (node (lf 1812111379) (lf 3309933) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025196665124454420) (lf 139654620758136) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 14698586323) (lf 1957999)) (node (node (lf 12684894365) (lf 17046741118) (lf 12684894365) (lf 12684894365)) (lf 846779546229620890) (lf 68725718556749) (lf 974899)) (node (node (lf 56628003282983) (lf 14227767320) (lf 56628003282983) (lf 56628003282983)) (lf 141300197744829) (lf 15772475619) (lf 1153061708313116862)) (node (node (lf 15906218155) (lf 1572936) (lf 15906218155) (lf 15906218155)) (lf 113813212455107) (lf 132506789388457) (lf 3522857))))) (node (node (node (node (node (lf 286739) (lf 3522861) (lf 286739) (lf 286739)) (node (lf 15906349229) (lf 15436611686) (lf 15906349229) (lf 15906349229)) (lf 120410416439491) (lf 1117020816129425576)) (node (node (lf 14161191059) (lf 3457393) (lf 14161191059) (lf 14161191059)) (lf 103915996881045) (lf 1744981) (lf 69826572574767)) (node (node (lf 8117414157133615939732) (lf 11274616839) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860085) (lf 16980353243) (lf 1859795)) (node (node (lf 96218610196643) (lf 15704342552) (lf 96218610196643) (lf 96218610196643)) (lf 106115557171361) (lf 8634112179769926238370) (lf 70927023808625))) (node (node (node (lf 565253) (lf 3506491) (lf 565253) (lf 565253)) (node (lf 12819226795) (lf 14227783764) (lf 12819226795) (lf 12819226795)) (lf 15906480331) (lf 129207851638955)) (node (node (lf 117110136283283) (lf 3375485) (lf 117110136283283) (lf 117110136283283)) (lf 855785096552431766) (lf 52232641470487) (lf 131407411994799)) (node (node (lf 8191210140627843104918) (lf 15301927012) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557138589) (lf 69825364451415) (lf 8121147479)) (node (node (lf 26940786663461) (lf 131952670539816) (lf 26940786663461) (lf 26940786663461)) (lf 13624713411) (lf 1062977070778040516) (lf 17249018049))) (node (node (node (lf 9887797121271134814212) (lf 3359063) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 106114751766697) (lf 17046683734) (lf 106114751766697) (lf 106114751766697)) (lf 14027448523) (lf 68727060930637)) (node (node (lf 3825410069) (lf 196613) (lf 3825410069) (lf 3825410069)) (lf 136901614297257) (lf 52233044189259) (lf 62129722499121)) (node (node (lf 12013887651) (lf 12214255633) (lf 12013887651) (lf 12013887651)) (lf 69823216672815) (lf 14967087265) (lf 2072701)) (node (node (lf 8560118009301034123400) (lf 138550545711156) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 954875284410613892) (lf 1044962122311188646) (lf 3195149))) (node (node (node (lf 1433759) (lf 3457381) (lf 1433759) (lf 1433759)) (node (lf 12550856883) (lf 136354877866086) (lf 12550856883) (lf 12550856883)) (lf 16174948559) (lf 132507057823917)) (node (node (lf 981871590655615122) (lf 15301640197) (lf 981871590655615122) (lf 981871590655615122)) (lf 105016045559963) (lf 122610245001371) (lf 132506789224625)) (node (node (lf 125905692598437) (lf 16107044881) (lf 125905692598437) (lf 125905692598437)) (lf 140200551866527) (lf 6778806307) (lf 14093889002893308969054)) (node (node (lf 1053937981860438178) (lf 12482838586) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 44535120453701) (lf 66528037642313) (lf 3457315)))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 1335429) (lf 1335429)) (node (lf 4228259887) (lf 16913006716) (lf 4228259887) (lf 4228259887)) (lf 981897982156300482) (lf 59930565173291)) (node (node (lf 14161240211) (lf 3424627) (lf 14161240211) (lf 14161240211)) (lf 846776247694688404) (lf 6241820693) (lf 69826438291503)) (node (node (lf 6375596055) (lf 12214919222) (lf 6375596055) (lf 6375596055)) (lf 68723570810909) (lf 121510733455517) (lf 8389599349)) (node (node (lf 127005338443943) (lf 17046683672) (lf 127005338443943) (lf 127005338443943)) (lf 7121298999747529801888) (lf 107598678076773038304280612) (lf 141304358969585))) (node (node (node (lf 1613957) (lf 3350935) (lf 1613957) (lf 1613957)) (node (lf 16040583343) (lf 128657088397396) (lf 16040583343) (lf 16040583343)) (lf 14832738501) (lf 1062978719843958954)) (node (node (lf 954862087049461892) (lf 3473789) (lf 954862087049461892) (lf 954862087049461892)) (lf 31339772813337) (lf 5839167513) (lf 140203773452463)) (node (node (lf 2617548835) (lf 16107044871) (lf 2617548835) (lf 2617548835)) (lf 139100905971885) (lf 69825364418591) (lf 8523800631)) (node (node (lf 57728185999397) (lf 100067638165556) (lf 57728185999397) (lf 57728185999397)) (lf 14161633475) (lf 1062977070777794724) (lf 3187075))) (node (node (node (lf 918828892453732484) (lf 3359067) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8855301943827497287824) (lf 131956025983066) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14966972619) (lf 110016382146554406048989228)) (node (node (lf 50031738707987) (lf 12080685108) (lf 50031738707987) (lf 50031738707987)) (lf 136902151184553) (lf 52232909905995) (lf 111225898279995991730552880)) (node (node (lf 55528894275619) (lf 1573009) (lf 55528894275619) (lf 55528894275619)) (lf 106115691405487) (lf 17248788689) (lf 14020102025498824769596)) (node (node (lf 58827831861283) (lf 12214403126) (lf 58827831861283) (lf 58827831861283)) (lf 1026937276964839556) (lf 62129454243941) (lf 3326221))) (node (node (node (lf 1187857) (lf 3424615) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 136355146301546) (lf 12550824083) (lf 12550824083)) (lf 5839167571) (lf 139104127590573)) (node (node (lf 6241361941) (lf 15704563818) (lf 6241361941) (lf 6241361941)) (lf 105015911276715) (lf 999920078253801626) (lf 9445818464106941382832)) (node (node (lf 8412490009117514285188) (lf 16912449553) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9371810785588751548590) (lf 7181459523) (lf 141304358887647)) (node (node (lf 7315234859) (lf 125356808634426) (lf 7315234859) (lf 7315234859)) (lf 99135754491495030974873608) (lf 132506789404901) (lf 3211559)))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 1597575) (lf 1597575)) (node (lf 7449468971) (lf 14630469704) (lf 7449468971) (lf 7449468971)) (lf 5436448837) (lf 13355938164705535475754)) (node (node (lf 29139004465171) (lf 3375481) (lf 29139004465171) (lf 29139004465171)) (lf 93696104730989123407855638) (lf 120960574963908) (lf 132507192090799)) (node (node (lf 12819112095) (lf 589831) (lf 12819112095) (lf 12819112095)) (lf 106115557187741) (lf 16980353237) (lf 8389566565)) (node (node (lf 127005875298467) (lf 12886278184) (lf 127005875298467) (lf 127005875298467)) (lf 9445602264933327044768) (lf 130307766132963) (lf 141304224751857))) (node (node (node (lf 581639) (lf 3490121) (lf 581639) (lf 581639)) (node (lf 62125695672361) (lf 139652204838996) (lf 62125695672361) (lf 62125695672361)) (lf 5436465223) (lf 68727060930667)) (node (node (lf 47832447000599) (lf 3408255) (lf 47832447000599) (lf 47832447000599)) (lf 66524279136281) (lf 8120868937) (lf 9372026984762365821102)) (node (node (lf 87650737709102135901454371) (lf 16912449543) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9298023808194401697948) (lf 14967070879) (lf 2039929)) (node (node (lf 89464347826477860678582280) (lf 116560312827956) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 55530505183301) (lf 108203214782563847118798886) (lf 3350935))) (node (node (node (lf 647175) (lf 3318163) (lf 647175) (lf 647175)) (node (lf 3959857203) (lf 126459138850916) (lf 3959857203) (lf 3959857203)) (lf 16040845519) (lf 132507057873069)) (node (node (lf 102814874558611) (lf 1572869) (lf 102814874558611) (lf 102814874558611)) (lf 33539064487979) (lf 12765570287405265141786) (lf 132507192107217)) (node (node (lf 88255274378863047984037892) (lf 704529) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691372703) (lf 140752388325536) (lf 140754468831452)) (node (node (lf 102815948431523) (lf 125356540198966) (lf 102815948431523) (lf 102815948431523)) (lf 47834058006599) (lf 62129454243881) (lf 3260687))) (node (node (node (lf 1319057) (lf 3391851) (lf 1319057) (lf 1319057)) (node (lf 93091568025198314593337380) (lf 138554572243056) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 6107619411) (lf 9298240007368015970476)) (node (node (lf 12684861595) (lf 16644087928) (lf 12684861595) (lf 12684861595)) (lf 855787295844221098) (lf 68725718605909) (lf 958547)) (node (node (lf 30239321546787) (lf 12482723864) (lf 30239321546787) (lf 30239321546787)) (lf 9371806279240076607646) (lf 15772459235) (lf 140754603065566)) (node (node (lf 11879686315) (lf 136351925076026) (lf 11879686315) (lf 11879686315)) (lf 58829979639883) (lf 132506789404841) (lf 3424553)))) (node (node (node (node (lf 873787397950718084) (lf 3522871) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879702695) (lf 16107044936) (lf 11879702695) (lf 11879702695)) (lf 100344827939109294114947140) (lf 130307900137643)) (node (node (lf 46732801187861) (lf 3473785) (lf 46732801187861) (lf 46732801187861)) (lf 105015777091751) (lf 120960574849172) (lf 140203907735759)) (node (node (lf 14966579355) (lf 704519) (lf 14966579355) (lf 14966579355)) (lf 139100906021045) (lf 139103053717709) (lf 7852564533)) (node (node (lf 8486322021408760414342) (lf 119858042454056) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 5570617411) (lf 130307766132933) (lf 141304224686273))) (node (node (node (lf 1630343) (lf 3457359) (lf 1630343) (lf 1630343)) (node (lf 106114751783085) (lf 15704342614) (lf 106114751783085) (lf 106114751783085)) (lf 6375989319) (lf 59930565189677)) (node (node (lf 86871553228934) (lf 1105925) (lf 86871553228934) (lf 86871553228934)) (lf 106115288719541) (lf 1549304248285167688) (lf 62129856946281)) (node (node (lf 15235063971) (lf 1187864) (lf 15235063971) (lf 15235063971)) (lf 1564735) (lf 140202699612319) (lf 140754200363192)) (node (node (lf 128105521160357) (lf 126455917625396) (lf 128105521160357) (lf 128105521160357)) (lf 117111747289283) (lf 131407277777063) (lf 3514795))) (node (node (node (lf 9961593105864873607174) (lf 3195235) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 12282405043) (lf 138553766936676) (lf 12282405043) (lf 12282405043)) (lf 62127843418185) (lf 139104127639757)) (node (node (lf 120407194820755) (lf 14228168788) (lf 120407194820755) (lf 120407194820755)) (lf 11584825526706189451290) (lf 121510733439131) (lf 132507057856721)) (node (node (lf 99517413499043) (lf 15301640209) (lf 99517413499043) (lf 99517413499043)) (lf 105015911309487) (lf 1859683) (lf 139104060407996)) (node (node (lf 129204361715875) (lf 136351656640566) (lf 129204361715875) (lf 129204361715875)) (lf 127007486173379) (lf 62129454227529) (lf 3277077))) (node (node (node (lf 5570207763) (lf 3285391) (lf 5570207763) (lf 5570207763)) (node (lf 101716973740197) (lf 139654889193596) (lf 101716973740197) (lf 101716973740197)) (lf 14295916739) (lf 62129856929895)) (node (node (lf 14832378013) (lf 1105937) (lf 14832378013) (lf 14832378013)) (lf 855786745484361882) (lf 68725718556701) (lf 811091)) (node (node (lf 56628540153895) (lf 704536) (lf 56628540153895) (lf 56628540153895)) (lf 106115691389105) (lf 15504007363) (lf 140203706269886)) (node (node (lf 11879686309) (lf 14228652116) (lf 11879686309) (lf 11879686309)) (lf 120410416455883) (lf 136904835899561) (lf 3162411))))) (node (node (node (node (node (lf 548883) (lf 3178801) (lf 548883) (lf 548883)) (node (lf 8707709976289488486564) (lf 15705047146) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129206509461699) (lf 1117024664621465768)) (node (node (lf 10403111059) (lf 3482023) (lf 10403111059) (lf 10403111059)) (lf 846777897163571364) (lf 51132995624981) (lf 69826438324327)) (node (node (lf 4228112411) (lf 11275395112) (lf 4228112411) (lf 4228112411)) (lf 68723570860077) (lf 14832853149) (lf 1859763)) (node (node (lf 100616656707747) (lf 16107044888) (lf 100616656707747) (lf 100616656707747)) (lf 141300197728441) (lf 1876069) (lf 70926889590897))) (node (node (node (lf 1122437) (lf 3522875) (lf 1122437) (lf 1122437)) (node (lf 16040452267) (lf 119860995244116) (lf 16040452267) (lf 16040452267)) (lf 14027432133) (lf 1071986469458690250)) (node (node (lf 117110136348821) (lf 3391869) (lf 117110136348821) (lf 117110136348821)) (lf 855784546461073558) (lf 103367511432038389123694614) (lf 140203773485263)) (node (node (lf 12953329823) (lf 15435874311) (lf 12953329823) (lf 12953329823)) (lf 139101174472885) (lf 69825364451407) (lf 8121147447)) (node (node (lf 31338833174565) (lf 136350717116456) (lf 31338833174565) (lf 31338833174565)) (lf 15235326147) (lf 1062977070778040484) (lf 17248952513))) (node (node (node (lf 1417373) (lf 3424599) (lf 1417373) (lf 1417373)) (node (lf 132504104607917) (lf 125358956118106) (lf 132504104607917) (lf 132504104607917)) (lf 14966989007) (lf 68727060930605)) (node (node (lf 1269787) (lf 1089560) (lf 1269787) (lf 1269787)) (lf 106115288703145) (lf 52233044189211) (lf 111225898279995991999184976)) (node (node (lf 8338730055520019054755) (lf 12215001142) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216672799) (lf 17248805073) (lf 70926889492541)) (node (node (lf 8560118009301034107016) (lf 139650057355316) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 1026932878448541828) (lf 1071984270166769830) (lf 3244301))) (node (node (node (lf 1695903) (lf 3539301) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 138553901154406) (lf 12282388643) (lf 12282388643)) (lf 16174948557) (lf 139104396091597)) (node (node (lf 1946378261) (lf 15301910628) (lf 1946378261) (lf 1946378261)) (lf 103916399648939) (lf 120410684874907) (lf 9445818464107210014928)) (node (node (lf 125906229469349) (lf 16107315312) (lf 125906229469349) (lf 125906229469349)) (lf 140200551833775) (lf 7181492323) (lf 14093889002893308969022)) (node (node (lf 1053944578930204834) (lf 116560715481146) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5436416071) (lf 66528037642281) (lf 3178789)))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 1597573) (lf 1597573)) (node (lf 7449485359) (lf 17047224446) (lf 7449485359) (lf 7449485359)) (lf 1053955576194228418) (lf 61030076801067)) (node (node (lf 7748434236364146507923) (lf 3473779) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846777897163456660) (lf 121510330785989) (lf 132507192090855)) (node (node (lf 6375858207) (lf 12483354682) (lf 6375858207) (lf 6375858207)) (lf 11658900734477227884572) (lf 139103053766861) (lf 8121131109)) (node (node (lf 127005875314855) (lf 98967321215016) (lf 127005875314855) (lf 127005875314855)) (lf 9445602264933595545776) (lf 107598382910851810972958756) (lf 17249067257))) (node (node (node (lf 73735) (lf 3547567) (lf 73735) (lf 73735)) (node (lf 8781505959783715651750) (lf 131955623329876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15906480325) (lf 1071985919098699946)) (node (node (lf 954862087519248516) (lf 3539325) (lf 954862087519248516) (lf 954862087519248516)) (lf 66524279136309) (lf 8120885321) (lf 9372026984762366017742)) (node (node (lf 2885984291) (lf 16107233392) (lf 2885984291) (lf 2885984291)) (lf 139100905971869) (lf 12913148743045081579550) (lf 7986798679)) (node (node (lf 89464347826477860678582308) (lf 102266661453876) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 15235375299) (lf 1892455) (lf 3195139))) (node (node (node (lf 253969) (lf 3391835) (lf 253969) (lf 253969)) (node (lf 8855301943827363070096) (lf 136354072559706) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 16040714443) (lf 132507057873125)) (node (node (lf 10404368998033204142098) (lf 12214255621) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 864792845495992488) (lf 52232909905947) (lf 111225898279994892218925104)) (node (node (lf 29140078370853) (lf 589841) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405471) (lf 14832771233) (lf 14020088509751603462204)) (node (node (lf 10994736874783114616866) (lf 116560447045686) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1630279) (lf 57731273498697) (lf 3162383))) (node (node (node (lf 139273) (lf 3457383) (lf 139273) (lf 139273)) (node (lf 6863008549520194945170) (lf 138554169589866) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 6107603027) (lf 9298240007368016167116)) (node (node (lf 6241624093) (lf 16107044869) (lf 6241624093) (lf 6241624093)) (lf 105015911276699) (lf 990912328639266970) (lf 9445818463007429755056)) (node (node (lf 8412526037914533249156) (lf 11274616856) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9371810785588751548574) (lf 7181459491) (lf 141304358887615)) (node (node (lf 4094042157) (lf 126456320278586) (lf 4094042157) (lf 4094042157)) (lf 1663051) (lf 136904835916005) (lf 3227943)))) (node (node (node (node (lf 1335443) (lf 3408183) (lf 1335443) (lf 1335443)) (node (lf 4228243495) (lf 15301640264) (lf 4228243495) (lf 4228243495)) (lf 6241787981) (lf 13355938164155175485482)) (node (node (lf 46732801122323) (lf 3408249) (lf 46732801122323) (lf 46732801122323)) (lf 93696104703966975552176150) (lf 120960574963860) (lf 140203907735783)) (node (node (lf 14966595743) (lf 1105992) (lf 14966595743) (lf 14966595743)) (lf 139101174472891) (lf 14832803997) (lf 8389566549)) (node (node (lf 127005875364007) (lf 11274879016) (lf 127005875364007) (lf 127005875364007)) (lf 9445602263833815416992) (lf 128108474425541) (lf 17249050873))) (node (node (node (lf 1122439) (lf 3195211) (lf 1122439) (lf 1122439)) (node (lf 11215841098488869093392) (lf 14630469718) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6376005711) (lf 62129722712141)) (node (node (lf 47832446984211) (lf 3441023) (lf 47832446984211) (lf 47832446984211)) (lf 31339638497305) (lf 5704851481) (lf 9372026984762097385646)) (node (node (lf 11208532131) (lf 16912539772) (lf 11208532131) (lf 11208532131)) (lf 9298023808194401632412) (lf 17114587343) (lf 113643749955258445950943288)) (node (node (lf 89464347826477860678565896) (lf 12080300084) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 55531042054213) (lf 108203214755541699262988326) (lf 3416479))) (node (node (node (lf 385055) (lf 3342687) (lf 385055) (lf 385055)) (node (lf 3557187619) (lf 128658162139236) (lf 3557187619) (lf 3557187619)) (lf 8781650092566125297862) (lf 139104127639781)) (node (node (lf 120407060603027) (lf 1572997) (lf 120407060603027) (lf 120407060603027)) (lf 34638576115739) (lf 122610379350227) (lf 141303419363561)) (node (node (lf 95119098552483) (lf 1187926) (lf 95119098552483) (lf 95119098552483)) (lf 140200686117047) (lf 1153043565163184288) (lf 140754468831420)) (node (node (lf 129204227498147) (lf 126456051843126) (lf 129204227498147) (lf 129204227498147)) (lf 56630151028807) (lf 66527500754985) (lf 3293455))) (node (node (node (lf 1450129) (lf 3441003) (lf 1450129) (lf 1450129)) (node (lf 93091568025198314593337364) (lf 139654083887216) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6107586627) (lf 9298226494919463764140)) (node (node (lf 14832345243) (lf 16912449541) (lf 14832345243) (lf 14832345243)) (lf 855787295844221082) (lf 68725718605901) (lf 958515)) (node (node (lf 56627600613411) (lf 1572888) (lf 56627600613411) (lf 56627600613411)) (lf 106115691421881) (lf 15369789635) (lf 140754603065534)) (node (node (lf 11611234469) (lf 138550948364346) (lf 11611234469) (lf 11611234469)) (lf 12175256455500821782594) (lf 136904835915945) (lf 3457321)))) (node (node (node (node (lf 1089541) (lf 3359035) (lf 1089541) (lf 1089541)) (node (lf 12819243183) (lf 16643981384) (lf 12819243183) (lf 12819243183)) (lf 14027432139) (lf 131407411962059)) (node (node (lf 83418980732527781374738436) (lf 3539321) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 855785096552530086) (lf 6376054867) (lf 140203907735727)) (node (node (lf 12819095703) (lf 1106006) (lf 12819095703) (lf 12819095703)) (lf 139100906021037) (lf 139103053717661) (lf 7852433461)) (node (node (lf 8486322024707362447494) (lf 125355600674856) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 6644359235) (lf 130307766132901) (lf 17249050817))) (node (node (node (lf 40134926082057) (lf 3178833) (lf 40134926082057) (lf 40134926082057)) (node (lf 106114751783081) (lf 16107044950) (lf 106114751783081) (lf 106114751783081)) (lf 7449731143) (lf 68726792478797)) (node (node (lf 100065692762246) (lf 1089543) (lf 100065692762246) (lf 100065692762246)) (lf 101717107974313) (lf 1549304248285069336) (lf 62129856946257)) (node (node (lf 11476983971) (lf 11274616849) (lf 11476983971) (lf 11476983971)) (lf 69823216705591) (lf 1144036915530023070) (lf 17181909176)) (node (node (lf 6789194545579406164104) (lf 128654940913716) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907840311491) (lf 128108608413863) (lf 3547567))) (node (node (node (lf 1302663) (lf 3375461) (lf 1302663) (lf 1302663)) (node (lf 12550840499) (lf 139653278580836) (lf 12550840499) (lf 12550840499)) (lf 12396576851988690042896) (lf 139104127639725)) (node (node (lf 120409073901723) (lf 704517) (lf 120409073901723) (lf 120409073901723)) (lf 11584834533905444192282) (lf 121510733373595) (lf 132507057856689)) (node (node (lf 125905692565667) (lf 15302008932) (lf 125905692565667) (lf 125905692565667)) (lf 105015911309471) (lf 6913040483) (lf 2089087)) (node (node (lf 129205167055019) (lf 138550679928886) (lf 129205167055019) (lf 129205167055019)) (lf 113263053914246) (lf 62129454227497) (lf 3162395))) (node (node (node (lf 10134659219) (lf 3375473) (lf 10134659219) (lf 10134659219)) (lf 101716973740181) (lf 14295916691) (lf 69826572574827)) (node (node (lf 12684861589) (lf 1187975) (lf 12684861589) (lf 12684861589)) (lf 1548349) (lf 12839352759550854397980) (lf 811059)) (node (node (lf 56628540137507) (lf 14630469656) (lf 56628540137507) (lf 56628540137507)) (lf 106115691389089) (lf 15504007331) (lf 2105473)) (node (node (lf 15906250925) (lf 1572950) (lf 15906250925) (lf 15906250925)) (lf 120410282221763) (lf 136905372803241) (lf 3195179))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211569) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3288719403) (lf 16107700336) (lf 3288719403) (lf 3288719403)) (lf 129207314800843) (lf 1925227)) (node (node (lf 14161207443) (lf 3359091) (lf 14161207443) (lf 14161207443)) (lf 846777897163571348) (lf 46734814781461) (lf 61030076833839)) (node (node (lf 6375596059) (lf 12080701492) (lf 6375596059) (lf 6375596059)) (lf 68723570860061) (lf 121510733455565) (lf 1728691)) (node (node (lf 127004935774371) (lf 16643981336) (lf 127004935774371) (lf 127004935774371)) (lf 141300197728417) (lf 59930162520101) (lf 141304359002361))) (node (node (node (lf 1220741) (lf 3178813) (lf 1220741) (lf 1220741)) (node (lf 12819226791) (lf 125358553464916) (lf 12819226791) (lf 12819226791)) (lf 14832771277) (lf 1071986469458690218)) (node (node (lf 810733704834072708) (lf 3416479) (lf 810733704834072708) (lf 810733704834072708)) (lf 1515577) (lf 5839167561) (lf 140203773485231)) (node (node (lf 12953329821) (lf 15436144742) (lf 12953329821) (lf 12953329821)) (lf 139101174472877) (lf 69825364451359) (lf 8523800679)) (node (node (lf 31339370061861) (lf 138549740404776) (lf 31339370061861) (lf 31339370061861)) (lf 13624729795) (lf 1044961022799544484) (lf 9482770506747171700928))) (node (node (node (lf 1679517) (lf 3178841) (lf 1679517) (lf 1679517)) (node (lf 132504104607913) (lf 126458467762266) (lf 132504104607913) (lf 132504104607913)) (lf 16040730831) (lf 68726792429645)) (node (node (lf 50031738724379) (lf 11274616837) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184565) (lf 51133398278219) (lf 111225898279995991999184944)) (node (node (lf 1351717) (lf 12483436602) (lf 1351717) (lf 1351717)) (lf 11732412989545260630046) (lf 14966988961) (lf 14020102025498824900700)) (node (node (lf 1400875) (lf 102266795671606) (lf 1400875) (lf 1400875)) (lf 1026937276495052932) (lf 1071983720075411622) (lf 3260685))) (node (node (node (lf 1695919) (lf 3359079) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 139653412798566) (lf 12282388627) (lf 12282388627)) (lf 1080978823360118928) (lf 139104396091565)) (node (node (lf 6241361947) (lf 15435874309) (lf 6241361947) (lf 6241361947)) (lf 103916399648923) (lf 999920078253867210) (lf 9445818464107210014896)) (node (node (lf 125906229502117) (lf 16643981329) (lf 125906229502117) (lf 125906229502117)) (lf 140200551833759) (lf 6913024067) (lf 14093889002893308837950)) (node (node (lf 1053944579064422562) (lf 12482953274) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5436416069) (lf 62129453998121) (lf 3227941)))) (node (node (node (node (lf 1204359) (lf 3473717) (lf 1204359) (lf 1204359)) (node (lf 3154468903) (lf 14227767368) (lf 3154468903) (lf 3154468903)) (lf 1679437) (lf 58830516477995)) (node (node (lf 1220629) (lf 3539315) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 117112149942421) (lf 140203907735787)) (node (node (lf 10805829787) (lf 1572871) (lf 10805829787) (lf 10805829787)) (lf 106115557187765) (lf 139103053766813) (lf 8121131093)) (node (node (lf 100617059360931) (lf 100066832859176) (lf 100617059360931) (lf 100617059360931)) (lf 9445602264933595545760) (lf 107598678058756990325784612) (lf 141304358969537))) (node (node (node (lf 188423) (lf 3195205) (lf 188423) (lf 188423)) (node (lf 1450033) (lf 136353669906516) (lf 1450033) (lf 1450033)) (lf 15906611405) (lf 1941613)) (node (node (lf 30238247673875) (lf 3359103) (lf 30238247673875) (lf 30238247673875)) (lf 31339772715033) (lf 5839069209) (lf 9372026984762366017710)) (node (node (lf 2886000675) (lf 16643981319) (lf 2886000675) (lf 2886000675)) (lf 7084401006900703232156) (lf 14967070927) (lf 7986798647)) (node (node (lf 89464347790445215167578120) (lf 12886376500) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 8338874188302428700867) (lf 56631493189671) (lf 3219847))) (node (node (node (lf 385041) (lf 3490139) (lf 385041) (lf 385041)) (node (lf 1466419) (lf 138553095848026) (lf 1466419) (lf 1466419)) (lf 14966972615) (lf 139104396091627)) (node (node (lf 102815008792731) (lf 12214902838) (lf 102815008792731) (lf 102815008792731)) (lf 1531963) (lf 12765570287955625001034) (lf 132507192107241)) (node (node (lf 55528894308389) (lf 1187912) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117051) (lf 140752388325584) (lf 141304224653501)) (node (node (lf 102816082665643) (lf 12214517814) (lf 102816082665643) (lf 102816082665643)) (lf 43435608825923) (lf 57731273498665) (lf 3211535))) (node (node (node (lf 401425) (lf 3539303) (lf 401425) (lf 401425)) (node (lf 1482805) (lf 139653681234026) (lf 1482805) (lf 1482805)) (lf 5704933443) (lf 9298240007368016167084)) (node (node (lf 10805813403) (lf 16107217008) (lf 10805813403) (lf 10805813403)) (lf 105015911211163) (lf 999919527894007962) (lf 974965)) (node (node (lf 8412526040113757855876) (lf 12080021528) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9371810785588751483038) (lf 106993846205060452603936802) (lf 141304358756543)) (node (node (lf 4094009381) (lf 128655343566906) (lf 4094009381) (lf 4094009381)) (lf 50032947060803) (lf 128108608659625) (lf 3375401)))) (node (node (node (node (lf 1597587) (lf 3424567) (lf 1597587) (lf 1597587)) (node (lf 7449468967) (lf 15435874376) (lf 7449468967) (lf 7449468967)) (lf 6241755205) (lf 131407546245323)) (node (node (lf 29139004497941) (lf 3424633) (lf 29139004497941) (lf 29139004497941)) (lf 93696104730988573316399126) (lf 117112082825364) (lf 132507192058063)) (node (node (lf 10671579287) (lf 14227767303) (lf 10671579287) (lf 10671579287)) (lf 103916399665325) (lf 16980353229) (lf 8389566517)) (node (node (lf 6715398561535624495238) (lf 116559507521576) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 4765294659) (lf 128108474425509) (lf 141304224751809))) (node (node (node (lf 1237127) (lf 3244363) (lf 1237127) (lf 1237127)) (node (lf 11216124826914795126800) (lf 15301640278) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 7449747535) (lf 62129722712109)) (node (node (lf 47832447049751) (lf 3473791) (lf 47832447049751) (lf 47832447049751)) (lf 66524279119913) (lf 8120868889) (lf 9372022478413690945710)) (node (node (lf 11476967587) (lf 17046757502) (lf 11476967587) (lf 11476967587)) (lf 9298010295745849426076) (lf 17114587295) (lf 141303956185273)) (node (node (lf 101716168335525) (lf 119858847760436) (lf 101716168335525) (lf 101716168335525)) (lf 55531042086981) (lf 108203214782563847118569510) (lf 3449251))) (node (node (node (lf 647199) (lf 3514795) (lf 647199) (lf 647199)) (node (lf 3557187603) (lf 131956697071716) (lf 3557187603) (lf 3557187603)) (lf 1712209) (lf 130307900350669)) (node (node (lf 120409073885339) (lf 589829) (lf 120409073885339) (lf 120409073885339)) (lf 11584834534455804051498) (lf 122610379350219) (lf 132507192074449)) (node (node (lf 99517145063587) (lf 14630469649) (lf 99517145063587) (lf 99517145063587)) (lf 140200686117039) (lf 140752388227232) (lf 140754468700348)) (node (node (lf 129205167038635) (lf 128655075131446) (lf 129205167038635) (lf 129205167038635)) (lf 56630687899719) (lf 57731273269289) (lf 3326223))) (node (node (node (lf 1712273) (lf 3457387) (lf 1712273) (lf 1712273)) (node (lf 93091568007182266614972436) (lf 138555109113976) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 6107586579) (lf 9298240007367613317292)) (node (node (lf 10805813397) (lf 16912523388) (lf 10805813397) (lf 10805813397)) (lf 855787295844155546) (lf 68725718605853) (lf 974947)) (node (node (lf 30239724216359) (lf 589848) (lf 30239724216359) (lf 30239724216359)) (lf 106115691421857) (lf 15369789603) (lf 140754602934462)) (node (node (lf 12684992683) (lf 139650460008506) (lf 12684992683) (lf 12684992683)) (lf 12175328513094859710530) (lf 136905372803301) (lf 3506473)))) (node (node (node (node (lf 172037) (lf 3391803) (lf 172037) (lf 172037)) (node (lf 16040468655) (lf 16912449608) (lf 16040468655) (lf 16040468655)) (lf 13758980293) (lf 131407411962027)) (node (node (lf 99516339626131) (lf 3187075) (lf 99516339626131) (lf 99516339626131)) (lf 855785096552530070) (lf 6376054855) (lf 140203773485287)) (node (node (lf 14966579351) (lf 14630469639) (lf 14966579351) (lf 14966579351)) (lf 139100906021021) (lf 9298154428528259072156) (lf 8523817079)) (node (node (lf 8486322024707295297670) (lf 126455112319016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 6644392003) (lf 128108474179749) (lf 17249018097))) (node (node (node (lf 79174032212100) (lf 3211601) (lf 79174032212100) (lf 79174032212100)) (node (lf 132503030849705) (lf 16643981398) (lf 132503030849705) (lf 132503030849705)) (lf 7449862223) (lf 68727060930661)) (node (node (lf 100066162565254) (lf 1089553) (lf 100066162565254) (lf 100066162565254)) (lf 136901614297269) (lf 1549304248150851608) (lf 62129856946225)) (node (node (lf 12013854883) (lf 11275477032) (lf 12013854883) (lf 12013854883)) (lf 69823216705583) (lf 14967087313) (lf 16712007864)) (node (node (lf 8560081976655523119240) (lf 131953475846196) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125908377182403) (lf 1071984270166999238) (lf 3383707))) (node (node (node (lf 1433735) (lf 3391845) (lf 1433735) (lf 1433735)) (node (lf 12148170915) (lf 128658296356966) (lf 12148170915) (lf 12148170915)) (lf 14027448525) (lf 139104396091621)) (node (node (lf 120409073868947) (lf 1089622) (lf 120409073868947) (lf 120409073868947)) (lf 105016045559987) (lf 122610245066955) (lf 132507057660081)) (node (node (lf 125906229436579) (lf 15435874321) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866551) (lf 7181475939) (lf 70927023726655)) (node (node (lf 129205167022243) (lf 139650191573046) (lf 129205167022243) (lf 129205167022243)) (lf 126457193447558) (lf 66527500738601) (lf 3195163))) (node (node (node (lf 10403094675) (lf 3408241) (lf 10403094675) (lf 10403094675)) (lf 99517816152213) (lf 14698569923) (lf 69826572574823)) (node (node (lf 14832345237) (lf 196615) (lf 14832345237) (lf 14832345237)) (lf 33539064504365) (lf 14832853205) (lf 679987)) (node (node (lf 56628540203047) (lf 15301640216) (lf 56628540203047) (lf 56628540203047)) (lf 141300197744825) (lf 15772442819) (lf 70927023841401)) (node (node (lf 12684992677) (lf 14631305306) (lf 12684992677) (lf 12684992677)) (lf 129206375243971) (lf 1117024664621465828) (lf 3244331))))))
set_option maxRecDepth 524288 in
private def p1866923 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12a1b5c36d00c60daa5d2cba5151d2fee5e5876497f32acc5484bf78a3a146c0254bf58a2e14640254bf3808e01241974bf185120a1407e80a895a32b4401585a697df093c384488991121c025eac72f02f62f542d84b2580722c925f6c69d06c21dd25f5c5f70b552fa61298251138d2f9e38e871b144d2b4e1da8ad30b12218c4464be3829e2f8c5a143ab89d213ac1d5840c97cb15742af8a5e8f9b227c3e64be395e209ca5f0c3a308192f7e2d88b410b112f7601380fd16352f6e013802b09312f66129827297af0d7c1524bd595620a425e9c30311521d325e8c25115552f3e31c874690c322644304bcb979622da5e6c7a116412cae31f8b2b174e1d1a40dc82d10352f2e43685b09793188c17d4bc782ca06f25e2c08901c12f0e2b88bc184b61c225dfc55d0c7e1eaa5bdc14f04ed2bbe5778762928f01d4039833b128e2dec1c9494780ea01cc4a34bbd970e1d8a5ddc5ed0b812ee62cb8708976f22dc3658883910a220a5dac2610e112ece3188bb18abe162a0bfc29302fe0a423e8c7d100b52ebe319874696e7005c06f8b72975b0c0c3a54bab8bfa1ce24aac955127612bc4a74abd8e0206c455e888697532e1c2db4ba795b2228a5d2c6c5115f22bc5d1c8b110f92e8635a8624973f097417a4b9d968e1d2a5cdcb470ec52e6633d8b978aca16c25cac08f0762125a5a1c71b029e2b52409cb4310252e4e30f82fa8347068c3634b918bda1ad25c7c09904ed2e360bd85b28f6b05ec38085b30f6a22225c5c291171322d440bc899102d2e1e45a886b913221aa5c2c719029e09cc5788ad6970715e431248439086224a5c0c67d0ec52dfe24080e096fb2cc42c54b7b858225125bcc2c90e752dde0c985c696eb140c3ab4b73881a13ba5b8c6850b612dbe3a68a85950a21825b6c3d70b692dae3be8772928f0cec19e8391062a251a5b4c6850b652d9e31c874896cb05ec2da45d98e1a157c31885d90b111eb645087ac8f871f0c02d4b6381660a525b0c09704e91f063e080428f570ed42c447a98f561ea237cc09904e91bde37b86ef029e1be4578858a8df31be43778099029e0ad413b43338746107c1e44331866601141984b5f88f213a2583c79b16ba2bd43328b0696bb1d5c3aa851d16352cbe2328b2e95eb0ca457a4b5b8d3206442e04b5796ae2d6628b86690ea52d5e5868b558ea61d5428c8af496a710ac1e14aa395462d4c4ca85dd14292d4e2f385db13392d4651b85cb14712a8e5518a56969b2ca4334866b16992d3e2b885a68ccf2ca43338665169b20440258b4b86521d5a594c7530eaa0c9c4084aa3943617844d1487190e2285c2f0899e90e317342e789949023143c55147bf8f7e21c4443861109961c023dec8110f7a1cd2461cb2911852d263a38b4795da228a5a2c68f15852d0e458885c908b226442248439162210a5a0cad910b92cfe22f8430967b0f5c2d848558ae61c2221bc435086d1ef63de889c8faf097418782848f67215402d87b30fad2cee382862696731c9c3448762966f0afc39f4b299652237259ac0df05f51986330804a96670c943ab47f98f7a1fe23f9c8990fe52cc6576885c95d7008c0108aea965f19843764b1b8cca2c6a596ca8510192cae33f85918aba16c22c6c58d0de21642589c34916252ca625788d6964f1aa43b94b25844e01a2591c5f70e712c862f88738904f0afc39e4437886e1d8a186c82706192c7e163873c9017229c4054b1d95da1d9242fc8a710bd2c6e333804a8fdf2a543f748978cfe1d923dbc7b7112d1f7644f87dc96331d9c21f87648fbf22843ef4b1795de1d9a58ac7bf115e1d9a589c263053d2c461e0804a8feb096c15f829e8f731ee43fa4b0f8e0220244588886961b19ac0254b0b8bea2c26165873a960f146c3a94b05912a229645388a496071e8c39c4b018ed22bfe576880895fb2a5440447b58f6a21a2574cae90fe92be623c8af895f710242774af989fe13a257bc7bd10212bd6193804a95e70b2439f4af190c6203a577c89315db22c44574aeb8aba163a574c88511351fb644887ec95cf0b0439d483385ae20763df881c8fef0b0439e47bb8fee1eec4194ae58caa1d52571c2c70f421cea559cab310152b8612d82bf05412b7e3cf873895bb094c181827295b71dfc39a4ad99162219a56bc719076a163a56ac55d0b152b4e23687009577108455d4ad18b4e169421683c2958b11445624acf83be18b2566c55f0c62184a565c1870bea170a564c55f0c721842563c8b110e12b16115806895871e2c3b94ac1884607e40254abf884613b255ec8b10fdd2aee211875295731c1c17384e8956f073c17b4ab58aee1c22559c8a7112905fe05b80b502fd2ac640c886d910a21b20bfc17d02fe2a265448006955f0bd409084e8955b037c27448638f72218a555c0b305252aa60bd8290954f15e43844aa58b52168c2fd8168954714340254aa1863e196a3e7c6270c5a080c211804a8f871f3c3d7c0430f5e1f0a54fc67b0b652a763d580950f531ea40034a9b8afe10243154a99800e010c3d4889f0f812a5e1488893152b22c44094a938746124a32dc65d0cb6012a548c71104e52a3e395833d0ec92a3639685b09517100c1d74a8980b61eb445087ce950f1f3c02d4a858f6e22a2541c3a507461892540c70d0bb21cd253fc3bf092d29f64e584ad139d) (q (ReplayFast.packedGroup 6 0xaa40bd8c939712319a648c5f70b49323e2f68738991b31ec4e74c8b8aca1a1441d88b30ec5322622883dc929f286446c894f18ed321e2b885ed0b7d321623d83bf075d320e2b885a299030d0419f87c298ff23cc4b48c7714d531f62f8873a98f71cf4160897498f3032c54c4c7798de147428d8b558cb62d5263ac253107531ce5198729144531c652e8729146d31be3a987570652196a636cb6518d720ec4594c698ac2158c54442b198d20ac415b89aa98d32634156898e98cf09641484c6583a218a2631c9930bba281a630c1df0cdd317e0528323050d31764eb863913a5316e1128229028931660c885c698af30d43124c5580ce112c629c62d11a207825b4c5650e4e2da2627cc4f13c1314619e89c8989f2d944e44c3998723136537863914b9312e5b289d91702275a624c67b0c21311e08d80e0987329bc5b98a5c97c72f945efc6390b112e1643d884f16e7157c2c44931926229a431c8a5696cb1cac19e876696af29744d48a6713be15743978b649657160412f870895b711ec2bf870895a7047c05d49378af616fa49ac25f0e1204ec14249318c6618fc52a492d934a27cc4e0891514b124a64e988fd1355249e01583bf1221248e24b80ff09252476130847d0e1123ee4aa850711f507ce03a81fd03e6189a48cc3a30776241a48ac3030c7e23f45968748922309b401b80390545243602380e0921700ec01c85c6920f18944688676920b16a4465c137119524062b986270b4a050c46548fd829e2b7247dc4d70a16234402548f985120a1c0ff816a91ef11e4204840109ae0f1424948e988120eba468c62503f218b2465c1f502d1230654185730782102c31248bb8f022caa458c71915a5229e2e78bde91431e745ab489f8e2a2dca44cc70b15b5006e477801a9123237c44f488f91b62262446c8d51121222e467888e911323dc446488791e6222a442c8f9111121ee475888690b723644424859919621ea42bc8c510b5214e4748858909f239442b484d9192214a425c8d1109d20ae460884c80d322fc4254035803a20aa012c0250069004e009806880230044034400f801e01a200dc92d0035227e48e801a9133246400d48919222006a447c90b0035223649a801a911724c400d4889926e006a443c9290035221648a801a90f7241c00d485b9202006a42cc9270035215e491801a90a7241400d484f921a006a426c8fd0035212e47d801a80bf017c00d405d80ba006a01dc03b003500e601c801a905722ec00d406180c2006a01bc0370035010e415804280b7214c02d484990a621223e3c87b0f8d1ec643d87b0800f224400347e791221f9a2b7c8a10add20d645088348ffb22843fe47d991421f623e5c89f0f951fee44f87fa8fc722643f1483b914e222241cc8a71099207e453881e8fab22c43ea482d9162212a0f8c82d03e1209641688249007215c4274441910a110220dc885083504ce44281328e03223c38047e391161c023eac8870e011f4e44687008adf216c2b747cb90b215ba220c83b0881106e41c841a83e3200c0f841338fc604ca02dc7d500b51f1e3e9805a80871f2c02147c58f8a010a3d8c7c70085001e3d88006959f1604567417f8e5e05fa595c5cb16552b4e2af8ad28bc317845c24bdf8e362f8a5dfc55d17bd2dce2e88bbe8f3712045b946678f36199a04bc717012d308e2b98c3896cf1c4c5b34adb8e3e2b6a605c5cb1815305e2fd8b08980309946004bad8e2e2eb25a1c5cf16852d6e2be8b5a95bb1c5c56e423780de08da04ec01f013908d6037823482a700840a94181806206021ecc03307b10ee601183b888bb01c422e4acb8afa2b2a5a9c79718451f5e16387d688cf0b1460b43e180562d4a1eec03b07b90f7e01d83de878f00ec1f0424d80560f1a124c07708cd029e01380a68157009c05540a9804e02a203ac0750491092e03a824a825301d4126403f80e604a201ac035007d2b1601d8ac4817700dc05d40bf806e02fa05ec0370179067601c819c832f00e40cb43c380560f0a056c027015905be014816e833700e40cd419f8072067a0ccc03903310f2601583c8878b00ac1e243cb80560f2a0b5c02902d505b6014816c82d300a40b44be1883e2f82199c02b066531160248338915f22bc3b246ed8dce111c37643e387c61b12621c4070af21a843124c418bf61cfa43bc88510ed30fe5768b80901b22644064873914e21ca61ec0ef071d30ee0e7822c9873195c312841f0b4530de08d82f4986b1944329804a9867075c17947cd8f9a016a618c1f903c52e5e1eb8b96812f025c1858274985f03ac13a47c98086214c3e44c2d8c661d22615c6e708521baa614c4af12f1309e5c08b47175d309609383908f5b1eb40034b3b96760bca417c8a1105d308e18a8754984304fc09e82f2983f22bc3634c1d816625e260dc1f505e505f6397817d0ad216ca60cc1df05e5305e0b287d6824b0ab44d94123824a03740914ba38bf61cea433cba310cd30565118979095e283a609ca23182312b45074c0f88e62892606c6c70e92229443f466f85f60bcc07987ce8cc3198c330466d8cda01243374c0b8aba1c9c33f85b29813096419e82d8980f2a3c4e44c05980a1cac3988a42980b273c39489de9807299c3948a389803064c1524bff808e01143384bfd88f214243ab8b5f06db139c10180f31576) (ReplayFast.packedGroup 6 0x2e042af863116f90fce4a78a1d18fe129c51742dd8bce259c497896911e623c41298329169a29ac5268b810cfa11cc45a88b3116e22e43f1881f10721a1c44181c90ada18d41e9860f19021f043d480cb07e60b72307c2530602031c16d83f38c1e134a1e9c45907a60fcc220494f856e354444a889b1126217c40587b915da1d9c3b18681129e2a744aa8029182231de241802718ed304664f82b704a632642f28a230fbe30440a78d4f076e085c47f8c80982312cc50a4029865215cc32a8029005616a254ec2b71aa2224c5768b811475253e15b8d5111262bb45c0894f095230424a7c4ad129d009e013802b11b6144c24d46418ac2158c3204637947a286c2568a70864f31bc65b832717e90bfe289875680d701ac4ab41f18aca20ea0e4c2ff029a08cc0e4863703e1026e12983010135190612986c90fbe09dc54e87c0876f0edc3208cb89abb22cc5c0432995ca0ca44504d5b8c6216226a7c2b516c2094c64c86c9029e085c13b8099122e10e46a78c8092bb2954472895d18ed3566477896508d611cc5168cb5149535566aa8d57941225d425c89f89aab1e746a9ca1f14ee12e44c44d518bca1cd26a7c14f0c8209dc2c5809119d535362f8873e976f1a0c1188bb68c8b0c1432287488347302c31f81a315a92ede5db87648ad305ec63341758ad205d42d94d4b8746352620f83c49a8f348c24c4d098ad6001a54dc7e1100215cc54d862b080235040a38279012a121406687e300aa04c46844cfb829e33ec6754d0b89f213ec640848b1a1504163e488010606094c0824d458606202457b8aed115a1d8c5d687490d0213e427d864519010f3e19f83410606094c15a8d39012e2b7413a843909fa1f140a4809108b2001c1e78d2c98d32a1c33e8c689a87229440a4d41878616a269fc2b50df12cb659682749a7717b439f410595ba041469d4bcb811e11a424b49278d120f545e58b388007000c03c8d0b0399241623c89cf147628dc2b9870904ce09944488927120a2a6a00fc01f004209e269ec5c90e7d335e0e386790d06073440087c912c2335c4af4d3b85b605240e64d39856a2d8436487ae9a6f02cc5204d0b84a60bfc6854d279a4e139a582cb05175934d6465862a9a67232c2d24d31890234be13387089a5b1ebc3e08a870f521a041f8844096f7023c5bd463588b618d43624d2b84ca34a62c0870887ef0fdc2694d27823613b2692c1950b8d348e078807f014d34860788498985f094c6174d1f8caa1d6a617c301185d34765438c698ffa07325b0c25306022d82268c2db038e189a0f5c3050e9207ac16b443986820cfc54342d59152228c41684d1099e032c16a843918d21f8a4a0c941001e004c0088858920324043844d1b87de133a03dc81f00f534662e485a49a2f15742e7858e820b041467f407b80f201ec16d883b04223422428c25306062eb43a48419106613f407380eb05b209d4406882089fb13f43d888509a2b00444264d138022221a419c2531065344615c896c9a1f0ad44b84d0d8bee2b9a306c7c70c1a1f6c001809c9a17053413c4d098c160732306c7c7150e1f6c3de809d00f601e43f1860d05b5341e5178d0588f21252681cbd90d922a660a48a989a030efc2494cff84a61b2413a87b100f21f840664cfb812a09e23eec253060633f458c88b511662034452881f0fbe1b245d682d909f233ec3ee87c099fb094c18187c70f9a1f8467e8bad0e9213e427d87c110671b240f58833101133f612988a91146203440e8cfb05b1026e04d827899f7094c3ef8275012a033267cc86d0fa533de653827499eb31ec4b84cf3839a0b6a65ac5090ea61d5c23c8cb506d933c64df867f137533be4de867d137d33b63ab87550cd62042675c5630ac21eb2649c67f02f6324c3b24ce9827a0782673c46b148533963ea885d0b15338e13282671109338615b8cdf856a261a10bc06d00de06d2106c20d042e06b2035c8bf00d62d344ad4cdd91e625a45a68a5899b733140e64cd98fee233a66bc5790c4d33561da858c99a7235458d865b1999334633f8a02999f295c33e8a54999b281433e8a069997157c51d4cc982e22da25a5c50f16951b2617f814d17b106a636281a90d91331e4e988cf169933162378cc38ad61f8a660c58103aa189a65fc0b312d932f6153873c8fbf094c180809b04e91856009800f0071104630984110c291ef63ef87fd039a0b6c03c80cc8bbf053c2ef87bd17b132ee07e84949973053c2c64cb586522bd455d842d09da32d424c436d8eae1d4c1b684e896ab31bc286850f16a932de32d875497fb112c5f04bdb8a121d5c3a9820308f22f6c5fe8cb301fa012c55d84ed196b01fc6234cb388f2142424a4c9f856e094c64f4cb184ee121e37d84870b1d32be23784710f5132b639c8c7b12fe25c42f68c95130132ae6548c95139132a650085ed1405329e04c896c994b1a1c41d8ca388ee001a4a5c8d5129628143aa87570a3a196a3e1c95f124a1f0a5cac85f1016163c5ca82768d0f15ac0e5c475107504ce43682530aca20ec23b8475194616cc34387d1000e072c0a48132994705e40ba8a8895df2bbc39a4ca18b4e168c1008168993f0bfc0a68a90825706d40d9812b030132760bd8b68819311dc23a80c91511326e4fc82c11395326600f802104ed325e0cb8019026a2b4264acb65067a))) (q (q (ReplayFast.packedGroup 6 0x24545d6874909e213d431786bb0d7e1af424a849b0f861c0c23e847b0056242c1f5892112b632021f5c3b10d920cfc1a0825319321f0c19e833b07e634e464087eb006600b4489812b0f760faa1f9c96112862304600806501750bfe19f8341149a247c4ab8d510872225440f87bc80e72bdc44e88990bd2286a00ec073003a269c4d183f30a421e54167852d05fe266c2ecc523133114b63ca88c9127e094c19387f71342263c33e833d0eca22d440b852d052615ae155896c8a5b1e543fb898f197e26621f9c9a307e6264a295c7950a26126c2ac8553088a109412443f38f2a094c3fb898f067a26643ca87f7131e232449f832713422e0445a881707e632f414943f38f2a1fdc65f898e805311ac4cb401d80e600740148a0b0f2a148416782ff07a727f429189fe85ff140c2a987530eae03e4035c203065d00a60148a7300d629020bbc1771461085e5438439176d05de255898880d7148c52785290a561e8c0358a5b11ea25ac49982530fee277419e82a902ee202454a8aed052623ac1f94177829e094c13b808f016a28c404c8988816b11e427f849480d71fdc64789dd14ca0cf41548c9280530bfc3d182530fee00a403582a90f461fdc01480b5042e22d44308177146e0ca62ee81c8842f094c3d187f7005201ac05a8a8f0cfa05de3d189551476237c19341738f6614b2035c9550a42233c4e9806b064e17744eb867d0abe18c40e487bf10b902d64aa852104a614ac294852300d60cf44618217116a203440b829318ce00bc25180b502ee05cc3f183290abe15ac4ad8a8886530ca41e9814f05fa2f6210bc33d0a4614a4295825311d62a3c33e8329029e17741e982fd17b2203c40487b9152a085c4ae829307e72a1c25180b519d61f521e9c3d316ea29221e9c3270eae140c470432991ca0c9c52a406b92aa233c4e8850316521d5c2a7842915e900a63d187f712aa161401482b505523234291832880531e8c64787f712aa094c01488b5101a205c64c806b076e0cf4633817b14710ede3d187f7139d01ae40b85850a5614a4291806b07e60ca419e829318ce00bc25180b502ee05cc3e88d090fc500a601487a30fee25541db8523147619f454789ce876f16141f9867d151e0ca666389d085ff1e8c4778965064e29a43fb89d905520ca452b814f0abe1e8c12982cf130a0bfc40487d51ab228f217fc25304ee2f6404c82fd05fe28b2194c7a311de25945a681b5949602de2918a3c803b01cc00e8a0b140e23543ca82cf12aa02dc500814f0bba06d463d8c4f139222d41548861101a07245ec8a0505fa32dc180c5190ead06d650380b7140217740a7879504a60b3c15a81b5116a218440681c917b209dc17e8099129627ea0dac2b50bba053c3ca8763170227e401e830113f602641da8277101e218c3dc8cb90d7e06d2180c9550a26252c3a98bf319a603e4099c5530ab2111412440b78f2a161405b8cab0e7102de3ca8027851e1cf463d8c9b095e27f200ec073065200743d182530fee277419e82a916ca22d440b82931a6e262200ec0b71546007401388b510c2205c00e87a3026628ec0e48a3682671fdc12981330392274c19e82a9052602cc65641c9829e2eca099c7f704a6275c19e82a9052602cc4c140278f46176200ec7a3026622d400e8955064d007646c88e5029e22fc45e801d101a21843d187f7004e233c1db8ad705521902099c7a30ece2d944a38cd9064d02de3d1802912b2255445a880d0f46094c16780b70a062d345ed875711b60bf469f88c4816f22d443588b9116e22cc01487a312d202dc441881f04a61fdc4a7867d039228e464a85d3191615945b481751212272c466894313a2249c65281790c6a04cc3e280c906820c0416c40b7916a22cc45b896910d6205c01487a30fee094c4a7867d153a0cf41548c950526319c4618a1712be249452380b5016e0f4a54ec9cb13aa179c5cb49698f46323a1e9c17702e61a1c1e98a8892b3312c47985ed15cd00a63d189550051253e52f8c9513ad23ce3b18b810cfe297a194ca73147a1e8c4778965064e29a412982cf1ab20ca452b855f107622cc2ecc7f718950ca616787a31ab223bc4b2832914d2322c6478a6080e701cc4cc89a5095a2652193cc6f0a320c9a243c5d905bb2cc45c040739aae355431b8d5304a60b3c16e8073143a179c2438a3e8bbf0b443b2456d90c61f4a243c96911e614842918a4d0a06337465a8a2f08d6153c22b8c6f14d619f42af86310fa6220c3624073856e35444498aed0ada01cc243867d0eca28dc15b8d51112a21cc2ef82d11599121e15b85e51aa2226c3dc8073129e22544ac8a9d090d257601680311242053c0d8448784a6202c64c885f12262854507814f076e09dc24386411075256615b851312ba177c17e875680e7255415b8d5111262bb444a880b193e226c44185e500e619f44ac8764961b01c403786ca953b12cc511495991be19f44aa825319322d344a9891b142228d431a852519022d844bd40738a4201cc0148077943212cc51540738a26256403980770aa925660148a3a91d70cfc34187648c1f19a4586456d8c1e1484291856d095a23aa4a7c217029e256a475c523059e284c65a84a9141d183e25688d88adb01cc03b89590a0615521f9c029149223ac5a642dd929e28fc4a78a1d0bce0b7452c814f07e6) (ReplayFast.packedGroup 6 0x32e4406825304f2007c3f98a870fa220bc67587ed01260604306804104660ee436683e9035d01b601682a7067e0cf41818253175a1d2432286430c7e18cc09783eb00f6030427b806d0f921f0434088010ec634f404e88b5116621ac40f8175039a0b6c064c0cb09921ea42b387e281830cf418187490c7e01ec1f5812f0c66190c3228bad005a0cfc1a080c109f60e7c6a287b10f921f8440086810ec622dc44188b3103e22d443582a704a634f404e8175039a0b6c066809504f206940d385b708661b2a060c07b07d604bc153825309fa03ac0738d3d013a19fc3b188b511662034435881f04f205d416d80c11a39027615a82a7013a32b2060c1a7029206ac15a873304a61a043b188b3116e207c44182db0d96073422c8801109212fa04ec73f0f4632a2016c33f067a0d041818253025e0fac03d802d1152228c406881d105a2bb456e82750d921d8c5c081490d022a1c3fe81cd05b6039403c87af0f7a1eb427a80c91a3501ee4a4812b128500b618187490c66190c5d68645067a0fac097833f04a600b464087b10f8a1f2434087db0fda20043b188b5116622dc3f9880d103e2b7413a8105029201ec2798007013a11d41f887e3073a159c22081810d821b0c06081b287d7233409588d2825f243c0958908805b0cfc19e834104a630bc073880f10121ee440e8aed05b61d8c33f86810d7e1aec09781cd10021ffc016805a825f052409781ac83d70c0c129892b11da258c0da8767116a22cc452881f175a1d240f582d705b201cc07384190f9221e43e2880d0606094c47e8add04ea192c0a480790c16001c6528cc509f906d619e89d9140e04ae3d187f680e70ad44c2402b803a00ac039812b19be06d4039812b12ce24bc478830304a60fac2928527098a22a4451880d103a2bb456e86c905ae23ac3b2814918d1131629385250606094c5d68645098a13d427b82d90f5e209454388b911d50fae039812b12ce24bc478830304a629341f588a9114620341f98275145e023c05a43eb80e604ac4b3892f11e20c0c129885107e620241f543f38606094c40e8aed05b223ac58c810719f906d6039812b19be01cc0958967125e23c41f98af7115a2eb432281b5149a149403641b589e2259c49788f10a4213440da839e89a328bc6838d2316bd0fce095830307e6148c51f43f384a609d40478a4d016a28bc1f5cd3f130d06d62948a3e82570c0c12982b70bca354444a889b11262294405881f11062bb45d687490c8a007c54888eb185e18bc3218633029204ac16b87650cfe335a095cc2f04a60c0c00f8761161a1f0408287fb098a33ca04bc2d70c121d92039ca71056e01cc1818253012e28b469f8984812f0adc129830304ea023c05a81b48057007418182530c6e00ac04b8767116a22cc3f9880d0f6e229440f8bad0e92191416b82d90c5e190c319812b01ce094c181801f059e2b7413a8d51028e05244b3892d14d61ebc3e087b10ae620fc3fd87db0b4a07342e4805500b208c45db820f19fe11740d984f3007a0bfa04bc09702570adc51f4097812e22d43db8d51147d025e04b876312a628fc340867f0d92094c64c833f067a0c0c2f28d51112a226c45287b9175a1d2461786430d7e1f14640802d8fda00b4095402b803a18dc670802a879f2eb4322839f89f613e4640406d89ea13dc640402b8606094c04b8275005601b43b388b511661edc4528d51175a122c517406d873e01b423983eb079e22d445987b7114a35445d684f3145d0fae4b389511aa213cc58243cf8ec61a0456e81490d92094c18182751932245421c83cf1aa228bc3ef809509e632043d68bad07de228c41684ce879f1d8c34084390ffa19fc5c0833f0682094c18182751932225444d88a510762eb43a4856f073a30bc27a86bd00f634b2036c33f0d92094c64c830300da22d445987b7114a207c6a88bad0e92259c51784fb09f218cc082406d867e0cf41a0839f0ec62e041e7867f00d90e7e49784a9122d01b656e81490d92259c0368d51030222541cf87ea879f1d8c3408b81067e0d0456e81490d92094c1818275193210e41cf88951aa228bc3ef8d0b0f7a2eb441288ac873f094c1818275114a207c5d68c2f0f79025e1818253059e202457b881d15da22b444e87670ec62e045d687490c8a354433c868114d618bc32188f1125e259c49685731902039c268402b8606094c1678c9904ea023c05a802b0ece22d445987b7114a207c6a88bad0e920b5c16c892f12ce24b452684f1185e13d43178633038e032c2648495093629ac68187e30e0611ec1e085670c56189c53186a1081500ae129830304ea2b740a486c91932120c01588b5116622dc3db88a51aa22eb43a4892f12ce293461784f50f821ec43fd87db143a01ec1e7809c80570cfc19e8add02921b24129830304ea120c48a8763170219fc340802b012e11cc1cf87eb030201b421c8033005e24bc25288431aa101b6036806f12ce17946a88ae903650e7e3ec87fd039a0bfc16d882110461f8c401856f073e134a17fc0cb018e027204bcadd02921b24129830304ea293417f8d51185e2c12015c7630d022e0419f834115ba05243648253060609d464c809701220bfc239802b1152228c3db882d1aa224bc4b387d11902001c27a8d1a8057094c04b86810cfe19e419f8341060609d404786c91932)) (q (ReplayFast.packedGroup 6 0x148c51b402b949e148c520401f931212e450f401d848a1ba2002c51309fe293a001c01d0002268c0018903127a0c0c1298005003e2694015876711d61d9458c86790cfa19fc4d0899f005a22a4451880d103a0b5c16c81070f8e016c3f08801009e09e404d80950bb20332016c57906061d24317863f133a189c2f68d328057120c463893d0606094c45a88b3101a229440f8bad0e92191416b82d909e613e427d862f0c7e18cc0e3899b0f621f244ce8a9b1341007e0028903127a0c0c129801f005622a4451880d0f6e207457682d705b223ac58c802c8057240c463893d0606094c5d6864509f213ec3d7802b101a3444029402b904222d416c88eb1632041c543401f800a231c49e830304a61d9c45a88b3101a1edc452881f175a191416b84f909f61f243f4802a800b240c463893d0606094c4cb8005134a007c01788b311d61d9458c86790cfa19fc4d0899f009a22a4451880d103a0b5c16c810700b620040278add054e1cf43d18992809f04b40f481cc809b15e448188c7127a0c0c3a484c50c5e18fc4cd899d08f217b4480401f918e24f418182530ece22d4459880d114a207c5d687490c8a0b5c16c80e70c8618fc27e87b10f9213243ed87e90fc604c40a98add04f2030c17f40059206231c49e830304a600143b388eb0eca2c640178895003e22a4451880d103a0b5c16c802d820e1f443f3802b9a222a04548812d03d2054a00fc3030e921aec6888898800b0c0c12988b511662034452881f175a1d2432282d705b2190c31f80e70f621f2427e87db0fd213243f1813102a62a4413c82b905fd000e19e898f132604ac4d28003134634441818253000a007c454880d19ed007e48188c7127a0f3c2948998800b00ac48188c7127a0c0c5d687490c8a190c00f8c2f15ee22740024003934a268c6888003005722a43db80059132178c4ca40039206231c49e830304a62eb43a486450c5e18fc319899d134215cc0018763116a20343db8a911132051c68c40038c861a0435d8c8111322acc6174001803a00ac0018005005a0002020cb1d1145000600082a9008100be1818253114a207c5d687490c8a131416c864301ce13f2000c04f009a230c181825300a200bc02688c30002202402a4001975a13ec32284f90f92200418187490c6613cc129881d15da0fcc16b88eb0002073202ac04d175a0c0c1298053891609d2028c05700a6016429287dc809b230c026804f922a256c027895f191e1e8c4a4404f8ba619fc4578b0c809b0c0c129804d009e00be45488a3101a205c40e8aed15ba1b2416b82d911d61d940a481070cfa0734400805b005e0a4c097404f90a2148c48d84c4809b149458c8b4710a100b60018005005a01343b0833f067a1ccc181825307d604bc03d804f115222ac451880d110620745768d3f0fbe2b7413a86c90292025402881a90c8618cc64085250209014619f8341086e10e43e68c810f5a211c22d8cc5097a148c3de404f867a01ec09783eb079e14a41db89fc805b00b4026c33d00830ad4026402d80060cfc19e8341000a1ccc1818253122a0fac097807b008200b445488ab101a220c56e82750292023c05a804f00a2149429184390f9a211c0268d390c8602443d683ef08ea1f8c25d839908b6106a028c9ff02562742027c6c915ba1d84617801f0c8610540d4402d867a010403d812f07d60cfc1818253175a1d24322862f0c8618cc00f84f7185e039c404881d05b600b429484390ffa0734098849d0fa901364ba87a319e901064fd812b139900b619e833b059e27f451a89cf0582241200fc4fd0a4a3202002c003036a258c476892b000a01cc1818253003e22a4451880d103a2bb456e82750d920b5c16c87651632052404a810704261f4402d80071002336a00fc30304a62eb43a484f909f620cc3e487af10f2007c32588fd1012207457682d705b21d9458c810704262a1a00fc253003e20346628275012a340a00fc821116a025a002c073145a258c476892b0606094c00288a91146203440e8aed15ba09d436482d705b21d9458c8149011e01e408382130fa2016c00380b51002292c0e684cd198500164b188ed016e2142001c30304a607ac0168767116a22cc45b880d10d6229440f8883003e2eb43a4864505ae0b6431786430c7e18cc073804d0f621f243d787c100821f84400883f055204bc02784f3000601440e68caf00aa1a0c10787e3019a00143e585d30b6e085c1f2845c80a320340a4813104f212143f1400380ae016400180cc809f0aa409780e7009a1f044358253013a13f42e9867f02ea0322026c04d009e01444a4807b12b61e8c64a8c8f0f8501064068253060609d456e8149028e039c00f87f30f621f243d787db100220fc0e6805500b21a0c118820f19fe13cc26482ff0fc6156c02085c90d9606cc01e845c8083169439c87a3140100b619e807b03d600b415a88ff00da01044518aed0ec61a0412983031152203400f8861067e0d045438093029e177431f8cfb0b15024e03688a315da1d8c33f809d005901064518aed0ec61a0433f8b811156220c01682b5067e0cf41a08303013a177431f88ff008201c403786cc808322a443085dd029e162c2b086fb197220341298279003e228c416881d1156220c54380410fb220d416a82ff082e0fda020c8610bba053c2c585610ac6) (ReplayFast.packedGroup 6 0x229a428c3a50cbd212612c8cf8908f20ec40a8aaa908711cc63584c8908330840cb483f8cae0ef43128451075d20f62fe82c30e7520ce318861090632a0c6a444bd854212f414f482f8e4e1d92416c1df0c552076144828501fa2072415c25d050a209618b83190095208e12f857705120a142d285a701fa10b440ec20300952046134826b1115201e2fa8af28f5718c43d548038aee16a2400c48108fe222a3fec42f0202012a3f9c47519451fb63f585190f621d8418e87548fd71d5c3a9831f0ec11fa63d0824507191f9e1ac87768fc31aac1ab87748fbf2514008800f0026222a3eec5750aee222a2c6ca0b00471dfc5064021804600842c6425588f209545af4087810e2b4a3edc93b0022004c00788568fb31c1c14e82a1023a02ea3e8c0fd014d1ece4aa87b28ad307bc3988291052605ec059898083df28e44f3872f0ad1002600481ee8413002410442158012085204bc009012d183e004860e8467002411947cf801232da060c0090181041e004810686db00241b647cb801233b23e4c00916a91f1e0048b288c2b002430a47c38012318202fc00900bd1efe0048c568f7b002447d405d8012017201bc009006d018600480608073002401c403b801200ea3ddc00912151ece0048bf68cc3002433047b180122fd2337c0090cdd1ebe0048c348f5b00245f8478980122d723b0c00916351c960048b068d9300245a646c380122282360c00915e9199e00486668d7f002440846bd80122b0235dc0091549012e004804a8d0700243e7465b8012196a340c0091541192e08080f505ed0e163258513070a1c1c249865f885a0f12325c0090a260e1438380611056197c30786690492125432580f70aa1192e0048061070a1954334840d1056183c289870700ba125407880fd09da1d5c3c4853c8c8b148c3b143858a261d6c3a983851119190e20f840a87c707dc1f1438580120c941bc8385062a2442320c0f301c118de0fa81e08bb300242ec460d81ee0e42305c0f501c51826156872504a22fe439a45e9858a2f1a2f1c5790b8d176633c867f1216214a2b7c28705160b240b5456d90b622442578856864f0024193420d82f208342d943278f3a0c9a2b1c5fd0e81104e2098886876f15e435183b68a5b1a7c3ba452b822e02ea294c6d30aa9149e2948b388a4b010c00d449d833208a424e44d38d0a1d92268c78d0e7913262918766898b139c2298624897f1dec36a8776897b089c0cc44bb8f162c82209c41310ad12de38a84f30e9512ce3cf8b20896317cc2e0449f83ba0bea24ec2210c4d12261158370890b07741b082fa88bb053454c44418bea1cfa21bc5fd0599003639e87390bf60b32005c85709562242004c00d0016002442b88df095e23620d7c17b035d10ce38b8b2d0e910d160cb85c682171cac1a2829302161d9a20dc4b910ad02c6395834501620a4a209c4b111210fde23c849887e72bf413a43f190360a521f7c37d0aa5068e2ee81a287d72ac463343e98cf615943da43e7843e01d21f2c7890ee50f8e17281e087b308f411643cf8a621dda1dcc79d0ead0ede0ee8626876712cc42d439f8cfe30321cec7a3163d08d61eb856504690e662558856872f1cc4555433f87ba171a17fc78f11190b561a7878f0eed0ae63ea88a284ab112c27642358cf62a320a8c151176108ce32c86570095085e02380450ce90856195832d0095082618e831f0411082e40d870084132fdc025842d0ea507be5ed85090eae1d4c18e831f085a012a0f5c0d709d9072652181b5931612bc51041af90d216ca0d5c4a7144106a617a81f705f5069e5cf82f9044630c20d2c1650b4901562ad870300aa16220d1c71b0abe15b40e4418190c220342c586fd04e504c623c80b509fe348c27488f709d9041e28987530eae080c083804b0852153c2ac8383025f045401f410781f203f42954105857e2b8414e807d06ba02ea073c56d0b11033638983090c921d22064c56304aa20ea021c7810c7e1c4c2ae85cb0e4e19fc07380c90b622efc45d886910d6008c20b885f114a220456a8749161a1b1407681ef008610dc42083e708b903263c0867f0e4e039c3b185cb0aba18fc38980c908760334440887f10c222942c48747072e0414418849f07b1041620b882f09120ee2075c2bf053903363c0867f0e4e039c3b1843b019200cc3b280cd021a172c2ae863f0e262c3436287cd107a03ac2c4886311561d1c20a845c81d710ec209845c81cf19fc2e5855d0f0218fc38988b5116622dc430886b114a220c56a858915d6302c0d187470e922c3436381ef082e082407687af100e08d2064c67f0e4e172c2ae87810c7e1c4c0648763116a22dc430888307c61622064c3d712a619fc2e587810c7e03241f286c4819300cc33f87270b9615743c0863f0e26220443f887d10c222945768ad50b122bac3a387490eca07bc1d980ed019a1ebc06440cd8cfe172c3c0863f042a082c60588670d8d032e2bd857d10f5032621d810d150d030e3d08d0c8183125424b8101162102de2b28a9e813b1c1462940978022004c01b40958a4a2ce2039c07312ee261c256897a80e701cc03dc4b900f5024e50e807b895e28fa039ca1d00db12c450840599462015e4c484b5143d01561d8849280a709dc5788d1680a3287425a8986809b12cc2548a10805f12dc4c4402d948a)))) (q (q (q (ReplayFast.packedGroup 6 0x10bc3cb864f072203ec02581f905ee0bcc087826b0a06038a327c42f03fa012c07a864b05ea086413480750c9e078a630c2cb071a0e3c12180fb00950c8e19183210095315e62b84e898b311e45af8c5789ce035c200804a82ff205c3f1856702fd2146381862d11a2214262ac47f0902214a619c31d1865314e161873e856725d415989c8825f1564097854e989f1f640c280388ccb1e2433287550ea6146c10a4af186522bc447e4c4b8d0a2ef45b44ac58f2e2b1261bc6570bda321c2e08b21027a18b261ac157050919963328214985f1e8c39e47338e6601ca169c8b5116621cc3f182d30c25304601f855683b7076c008432b8e0e056c195828a97f71aac3ba46e18aa21b842a94bf98e0e02941454bf786260c440254bf5863e0c740254bf18e062b3c31386810406108c33b47ed863a1eca3ccc7990fd92f8e2e08c890b852f7e1eb852314252f760e982f297b71c4c38b89b892ab25542bf858110992556312862b044a1a4421e47fd92aa1ff240ec955103920ae4aa882a8fdb25543f647eb92aa1faa411c95510450c9e4aa832680132554004420992aa082210ac9550429183e4aa860e8467255411947cf92aa1f3a562c95518ed03064aa80c0820f2554083436d92aa0db23e5c9550f951f264aa87c88f8f25543e347c392aa1f0a3dfc9550f7d00464aa8010801f2554007401392aa004a330c9550cc11ec64aa87b08cdf255433747af92aa1eba54bc95517b91e264aa87888ec325543b0472592aa1c92364c9550d911b0e4aa86c28d832554360466792aa199a35fc9550d7d1af64aa86bc804b2554012472192aa2b12025c95500951a0e4aa86828cb7255432d468192aa1a02305c2f905e6046430545d58e4217540bd8a970e692f464aa8615001e004c008803b0b892f3e4aa850b0a0e012a38fc55f0e3d2f1e4aa82150eaa08041454bb792aa004c6894bb38e2e024413a4bb18eea250c1524b9b8e0610b42178498834b25540b281a50b4e10b440e4b998e5e2b6454a8b250dfa0a525cbc6f10dde19fc2e88bfa972b1c5c00144278aa6155c213824885271cbc5cc8ab1052520964aa882495ef080c100828c8b6b255432d86268a531b44294443d92aa004c68a430d81ea293213bc785140d08360908c3682130cf450587d713e903a6154817b0e5e173c2ae871b029e163c42e886515b22a543fc8af7118e16d41488295041a06b41398277087a04240f680e90f9a0c325c7c7050b8624dc5bec229032d14464aa85110a2a012a5b8c267002a2b8415f807d11f12d8628384ec96bb255400780130ad92d563158625044a07825a6c9550022003c009884a965b189431485811653088c0f0458d8b1a29da592c17b0bae16d22b1c2cb0f42158a590c449074e102a58ec9550802012c28280d109d12c6e2fa85c0963309ac134885896231aac3bd4a4d822e2932583c0f7007d2c1627987468ff7035c17c47c18ff61f0257ec69b0ee52b0656089b295eb148c4da4aeb823a0232574c33d04b20a5a571c3dd0b7d2b56124854e95832a6c4da4ab38e8e1cac5cd4aad808626fa555c9550a8e049c3d786e8951b0ed45464aa5907622cc3b44aa187ae1a145df45b18b620f5c4d84a9f8abe2f7a54ec9b31537129c4d84a998c722efa548c3b507ae2a362e68bbe950f26b412c89aa9503108420642b985721d1a494c929131d293604280e08b9717342e58a1a949326fc4d989bb113e26c204bc955001e025a4b3ccf9173125960c4829c92c303f419c495f8586257617d813d0331256e1b2895692b31a943b949578d4e1dd24a8c22b0d61253e31d898887e70fcc1cb494b92aa0044009800f111125265208947931212bc50f49458f1a1dca4a1c2290c2b255430a43e98ba60fa2000c1a1000124f63938c8a87f315fc1fc46078c0e250a31dc2ab1279054631d815086531c6c194492d8e4e24b2357c95501e2012a356c6ad00ce1aba41fc71b17290fa639783e8873f1e041cf400384de000a1fcc3f9107d060638d8180820b098c08248c1874a23024a1c71317c5245638d8914890f1e0c24348338abe20ca49fc71d171d24f63988bd08c131c4430441518e360542064c71b019124ee38e8d3e925f114c62a492d8aca2dc2493c713179d08d62e882348f57157c3d5482f8d0a20ba264c7290991247e2be8c58905b160441645e38d3e178a48cc575190921461108ce88b33166442843e382860f8a31bc1370c6d032e2bc80ca922f2554008800f0026214a488c4a713f1242e4aa8011001e004c446452b810a14aa484c955001e004c00887ba920b2554592461580221852480c3150ead1eb600a815f0f5923ee134870891ef005405348f584b61eb444e8015097923c62fb8ae288670c0c21948ef81320aac13a48e587ba170a470c71706061d2246fc13f032d0fc61f8886e91b704dc0b548d986361d6a46ac1df0c4d233e1a787748fdf0b2439e41b1852a1fbc0d848cd963e029a464c017014d231e2ae85b2918b04d40b548c38c9e1d4a460c3bf123122fe35a862689f713ec3a548bd86aa1dda45dc5ed0e7522e61b8813d05f522be23f8708915b1204556443f81520a2a21ac435087e1b12450c40909cd2276144807d0f59226606f82f88e3f18e42c544878e3e121a43ec3a507911eae38c85db0f5521e606f84ec90cf0e941e248578552) (ReplayFast.packedGroup 6 0x35d46c6cd5509d9362e52184a914f1362625c8d8914f129c625c8a630e4e29e23c2c78514f21e045384d3980fe34e26c4c729147d361e4fd846b13f9361612c8d8388d60fa26bdc085017535d623f848100bd35ce39e837d0ab135ae165873c9ad328cc6b1ca21094e290a6adca5b14da356c539493192621d22017c02f1461357e61c8a7a9aab09341e580171219341e21283ca99ff0874115832306f21094374470d913a0a822c6c04700920cd2159c58d19fe35f40088d550e1a35d4159470d8aee167c6b942b39aaa163467f8d7d00220d8466182e30eb611e45f084e70a4209a4167835b06960874115801906760ec41598d130e1a2c5c3be893519f7282c67bcd6f14192c5e58a8be50b922c5c2fe8cf714b629ec5368a7313861d9c318871b1a0d33de4988bdb141a1d9c45a88610b12280258bcb1501d228343b38d69116a21846854b159ac2277c3978a668e1b344c00c870d126a30d430049358dd210941e2470d8e6e24d2159cd5519fe330c171875b08f216345f084e70a4235f4008835b06c20d2c19d83b10b92008c67d8cf70972008c1598a5b14f61c3458b42b3856612e43858d6b1abe224c58a8c389aa722d43db8d6299f735542c68cff1afa00442be8d7306c2330c171875b08f22f84273835b0696051c290833b0b9233ec598cd5300462cc43858a0d162f2c5c6b54b3194b229e4535876716621c7a6aac58d19fe35f40088223045635542bb86271af51e163bf87849b03287451f84af130d35fe6bf870b0e2e27026bfca770e22270a6bec12102322d7a6bdc479002a330c69c84948b1f1c6c2c74d79944212b45214d7787ba247a6b6c9311ada296a38fc7130e3d276e25c872b13b535566aa8d758b02359a6aac06319fe006400a8cc301c2011c1e24cff8b1a00646aa8cff0aee167c6b9801101ba04842758be108020f0a6b9c269044e35c60ec81449adf1e045034d6d94da18c45394d6b85661cd26b4c99d14a629544e9882f170e32726aac58d1aa9359e11582230c4d359600089c09ac70ac439a45d5935229e44e282b71352299c53c85d513bd3586393872b13a91e963d286e8998f2bb43b38cc7146533de67b8a789abf21744318aed11361d9c39a8a7899fb33f452d87191461355600c824d078615dc2cf8047083e35546acc121023213aa6aac01500222414070822309da1c1c0a24d5186ce0d940084d3981e203825b6cc031486299c5b68a209a0b29ec5368c4b14c9163669c858d00ca005412a80e101e234126a7c9bb136a26f411a89b09a93171c09f87089a73006469c83fb078535162b285b29a7f28b42358a3c9a7b28ac2b28a289a7333fc2cf85770b1a019400c80151a82011c0708d378a5e13aa15dc32305760a12699c9e708d627922dec0e1008e0f0a2c6c2690b7a11e455a858c9a5b2f94430886b1a361c4c2c74b99944226a45378a7b14ba290c53389df13160f5c303817b01660abc5cc885c9a3b14bc2734d0b97ca2f6c6854d1b94aa28dc5298a151a330f5c4964d0b8b1e181c4de814f1341300e6858c03148524ce38589328b1b14bc2c649338e1a296a1bdc37f06f61ba22c6c9330b79008e011858c99ef29ac52c8a6314ee20bc59886068edb29543428a528b7b14bc3b68cff00320f0c21285bd0daa153a4b5c53919ed1db6134876d08f22ad4297896a9a2b05ec6254c35859230d2679c93114ea29845348a57147a343460186850e262efa4b5c76d126711e400c8cf309cd03a652d893312d629944d389dd138609440744d138afa1c223b6ccff0a5e1db2688ca7514c2312c5344d0d94c20f5c50d419d833a0512601c72718052f965f28a550aca294a685c72d18051db62cf85770eda09a400c83c30b7a107c41684eb0d5a0bbc2dd81449a131d9c683cb310b1133fe00c824c99fb1c4c38a8a2699eb33d4398872f147133d64e7872d13a933b627582e30eb51db61348cf50aee1db423c87088edb33d429c876d164e00641e1842519da1dca3b6c5390eda16f62cf857704d200641e1841f084a13ac22a82ef07be16f40a24cfb8972276c3988a3e99eb14e400c8cf519ef139c23c824c99eb0064679c3fb078933b61158c8b0aa2153c089876d00221ab4203882c8bb310941e140cb8bb219fc33e80cb10a533ae15382ad05421f7a20dc06108362eda674c25d1a45116e36386c50e921d1c22d80ed03da13f2670c0d701fa0be2292c525109d1efe02584010f7d1fee41287fa99bf047408b82fa99bb089c1b84ae98e562ba266dc55f01cd336653284f3148d335e0238049066d334e13582fa998f12a452148a188fe2282361c87310d10c063ce83010d8532360088c8c998b1094215855892cf15944b34cc388f209545f084ec997f0bf4191874b0047008c5044cb78d3e1dea63cc15915a1031e0638c78996b00e41524caf86ca0d9c0094cad892e248c05343e58a6a0f92655c025037912c634a84b09927322c6494ca59286170a651c34905e9327e12485588f0b1e1453a46f78c621bda64ac21d0dd1324e09084530456323600780131109322e229812104560042644c353120a096c15d8351012e0a82642c013001e00444484c7f80960f042494723849215420fdc1fb00e912e63918a110e4612e44bd4c7782be0a22637c19506ca0a72634c167103a16a2633c35f0ef52c762998b1c8c9f)) (q (ReplayFast.packedGroup 6 0x330c025841f077a0dec6768039006e1dbc1b882a10e6e16f21aacb17003e16541aa84791b2e330a1aac2b3162e167c00f88791b52165419d85c906aa17dc2f685fb1ba60dec1d98cf71a1211fc009852f19dd342658a888b1112221443d801b109a214c3c08d9319ff2e1c4174cf784c60d24384847f11190ece1a78d8e86ab0acc58b859f003e21e46d483550f6e17641d94cef915a3704273487980ce088c10e8d7517c20dec276805f05c6035c1de8cf68f6f003c225837a8b7b374c209837b890221e21aac8ad1b82139c23f83b2803f16f400f875306f21d6a00fcda91b6a0d542de8b170b3e0acc2e4837b003e17dc2f685fb162a0cec67785d5145e1edc0924cef9b520dcc0338be11aea0b1c6ca8379163d2f5669f846b1a112cc653689dd14ca32744d347b794fa1e044fa8a6d13ba28c45208a65134e1edc4e14a7d94d227c451e89d914c2268c4df8d0d04a615943428a6385522f52517c9f714de28cc53a89a9138a299c52189df0f6f094c6c145d58baa28c438e89c28bab1c5c38a89b2824b0494017c02f136904965f4800313de34cc4e389ed13220fa44f8402f937e26b44d589bd136626346c289ba803f0d541bd89db1b520dcc113822b00ce2c5c159833b0b922cc4290802f1afe007c3c18cef143a35a43b388b50f6e1cd453e804d0249007e6bf85210b9217e42f5801f0ba917a60288a2e8bab276c2ea8d8b1aa61d9a017c2b3162e16f41aa837b166236a41b98067044e08ac677802f043a089c30280250bd100be1aa8da906f60dcc0338be1056635d42de8b170b3e0cec2e48cff1b2a0a9c017801f9b02007c3bf8d68805f2874531802e9b2b0a3469c84ec99df16546d74b319b520dcc6ba8595166117564fb89df04b217524edc4b913b629e2609c52f191a004c0078d9512950dee2de812b0b7a0d441aa8da9162e1654159833b0b92304c1bd878319de28746b2c52f0026003c254cc850952223a677c52f13e71acc48449a593e629e46b289a486f72c5c2de835518260acc1a885f90bd606641bd847f0902104a1bdcdd306a236a41bd826709da038402383c30bb314bc009437b86a214bc00985d906f5304e1598c1308fe12041d9c8870766223a609cb170b2a0acc5984785809a304a21ec43d13e91e0e3c28a7b14ee1e0c5394a3f93ea29ec21ec00313850fbe67789c486ff0dfc1f7400193ea29ec53b89a7138612e400043558b7a36a458b82b31b6a0d5c1aa8da90b2a10f451f4dd3883e0e8c1e141ef939e07bc4cc4d2f86460a2a21ec46908fe12046aa8801111221ec425888f04b21c5469785f70bda17ec00d891707d210f2697cc8509522eda51fc531166116f66d48b170b2a0acc2de836b06de019c6ba8be1147e1d6c27680f31a5e038251fcda90b7a0dbc1598d75043a088c58b859f147e0efc1e0805f092a373e05180a1066233de102804a947f36a42de836f044e0dac58b859f147e17dc2f685fb1b9e282c67b89fb1806358c4888dd193ce2e544da4dcf857e1c326e6ca191b97129c51d4d098c6628ea51fcda90b7a0dbc113822b00ce2c5c2ca833b004628fc6bf8dad1b12171c6848d8b198f01344fd4a3f8b7a28fc6638b168e171c3c3858a30998f16546d4836f0456089c0338dad0b8e0dac011859f0676172438682a71416298e6c48521143a1c2c39a8cc711251c3612d870c947f36a42de836f00ce2f841598d7509cd287653c8a6b143a28fc531882f07ae2e1c4964dc994de18cc53a45bd962e165415985bd077e11e46618709011222322dec5310b79371e4f38dc593c6370e25789729b6727f44fc8a03046a281a6d4c06517c235626c5ca2f13e629ac51f8a631382094c235856518d620ba696ca7b0e4e2992684cd8b146516f615985bd1a1211fc2408d7500ba0da2684c4e909ce04645f08cdd80ce0da22decb170b2a0acc1b38b3108fe12046e085bd09d52cc638484e909ce02246e04b1785660cec2e48d3708f235f46d48cc301be0b8c06b875b1b82139c58b834b06920d3c6028b310f462e664668494966314841d8852f191a004c4a58bb710f6213c4998d08962f34dc23c8da90566330c06f8dc109ce1484171875b01ae0bbc1678d7d06760ec46e18dc506e2122466e821d00be0e841dd83a50096081459885c7173218040b08cfb162d2e6660281470b9217f45cc89491a5a22d46d94b31980a14842e48147166137161b08d8f9b1e242a6e1c35b0a5e242a6e0cbe1074601826dfc25b051136de5ed8db69b7b36f452c8a6b14ee287451f8a63154318e45504dbd8efe007a5c4ca6d13ba270c5208a6513121a1431d8b890ed136d623c8db49a131dfc2af86391a1136ee52e8a7b148628846268a671b730f5c5df4db794b61c6c4e14db5892a34e46614db38ed228143428a029b632f842734daf8b8e36b61d083dc9b5729b43428a649b5334dc23c8cc30232369e69c84949b4b28546d1ca371b4312bc4bf4d9f88f2352c2734d9d82da08121a2c5f50689366e13187089b3300dc25e4d379a6e0ccc126847f074a13b46cbc2ed0e1136563bf88869b2705ec05b4d5f94de29d46af8a4314ce288442e8ad90469363e29c84e71aab11fc24080609a6f34dc08c8d54921b004c007890d07910dee04b86b706f60a8269bcd8f066613ac090824d1a6e004a6c8c7a10fed363e19982b300c6) (ReplayFast.packedGroup 6 0x14cc5f484e89097338c132826710962e5442c4d1d880e34726a9c6271286354c35a4df781760b6a3c2c4e909da14e45f042db8e0e0a9430a8df700710b6653e8a1a84231e142f441cd85b60b6410881cc987b03cc61e4df78e0e063c1524df58e0e316c6ba460d81fa1832418c539106137ce484891f0f7537c603e80369bdf14cc6ef4ded81c2076c22984ea83c337ac2008da70c4e07440f04deb8c4a08943154de993d62a3c4e94de79bce19fc4ec8b6513e1379e4f68b6513a91496007894b122e00442928c8c9bcb074402f8183028905560aa814497d3018c35a8be89bc7018c35a4de18c7e2382296ccb70af2310c296853b0ed6178c31382211211377e2758551021e03826bdc1891af60a926eac77b1baa139a6eec9d3008627626edc043140d376611e838c9baf11ac0734d8f9b3e330c6c784949bab11345f049c194b21c6c4e04daf9a96349a6d4cb830929369e2c081db0c4d33062c081d50c552fa606880db17d2012a0f0c04b03c2028402f4b8389ce363c276468d9a96180c3468b8297d3330402e4a8797d22a1a6cbc29f053a00dc0c780969b2b0cf44e64d8f823634e2256c97b095a25da6c5c1950549360e4fa833d13b92a7e6c1833d153d36164fa8a6514da27743428a8e953f2a7c4f54d839b06274a54fca9f13dd360e4eb8c5d16e535e66a583c50856139a6acc14f138534de00780e099972e5c3c08058972f286c51e8a7d895e2612531ca630cfe19f452f4a6394c21a14534470b9afa2e9c38545d98bb22712486c2c7050d21f629784548bb3299c5108a7513be290c53789a90aca0f5c33d825114c50b7e12e8a7c803f17dc1e240019ab221f42cf800108fe2e5c48683a50746007c215850500961c2417682df09de176465fc223043a081264ac633140d2e5e1d283a308fe18ac6b38a8305de13bc0908d369723075c3154b898bf20f12486c12112192cb66658a3694fb09a40b6494f9482270c4a789dc947f09745964a1d9ace075c4d2c6270c5624be20386b48003007c43e85950002359c6ac8019056624bc09080128d933744521453f89ae189422986b489ab165462185ef154e1a7c6d688df0b8d0ace23f82b286d71c24595826100b90ace00b84090565000643e859f003e10ac19d85c9143a14840908d59077e28fc00085f70bda17ec601852f0a0a150428180130096088c10e820506d626942ea833106a228bc53e878117110dae413832306d501de3cb86c8809b26a44e2893b1315000651f887d1ab20efc50e801f0b3e10ac0008503002e0484278833b0b921354302804d00ee0dac1b982c5064608742a0854307291356090852f0a8214fc64a801280ef13c412d8d8100ed000651f887d1ab20efc00f8a1d0b3e10ac2f585ef09aa140c00044d5824213545e1836b06e60c8c111821d040a2a76282804a947f14c450e483180be20c250ec01f1ab2005c23f8b90934b300c2ea8a3f180622546b48dd1094e278c00189b0912b27945198003136520be5078a2d144628cc51483d7172d01362ea8783143a01342698059175a1c2e4df8baf137900062ea80010f0636244d28d7909a637440018a9c80031e0c00044d393ca278c25389e680ef0aec0118a1d0e1602a4269404d91462bb46b48077009a20bc51444d38576008c6df828b054e29c439a8895112622945768cbf14da29942698a7a9b0303fc080828a9ab3007c27f8d5898cb019463242bd857a36fa6becd4f137d35965368a1f1482299411a8a72852702cc1494d5987c2007a15dc25b0575354e0a2805e84ef282c13b8a089a6f114c0094cf7860626ba649c42b19260f2a676c323050d32561158c94992711e46a58c93078921f600f84ff10f9324e00b82b2803b1e8400e4c6580ce0dca5c8c3a3056524ce4998a590e2629da159c2b309dd2436032811917c213ba43ec01f10f310ac1e545bd84b2039a1aac55706fa1cf2159c0f50232038200fc2b3003e0d5448685951ace16f41df84791afa2e4443c87b700c2216c58b85f70bda1ad443e4b9188f221e43b8887d8c4e0bac384487988f22d7c17688548b7b16f40908355003e24342ca8d670f6e2e441598dd310fa114c009885b10f22c5a5c8c90d0b2a0d5400f85bd0ee221f431384df05d621522dec355003e374c2de4b2d904a0a2a486cb2d1a6e0d544868b91003e0acc2e48d7d0f6e148423c833b1a9621f4276867908a6324c17780130c56216c2ad8579122e1c9c3b488b510d62cf46424b2d86aa243400f877116592e461aa801f04562cb66a5887c921b367c69b487d8c4a18a438182ef09d916f627384eb0e060bbc315435586aa16f41df82b31afa007c2ca8d6710fa24bc007885b121a0dbc1b9812b162f003c20d490d8b7a35f4298887d88f2369c5af48798bee2e422dec01f06aa16546b382b30b7a04844978013076520c60078d65176d16f600f83550b2a0acc45083b28793046402e848109d10ece6e983b307850d561aa82b3003e0f246be8d9f1062005c00784530b7920c6159801f079235f423c8d4b09da0384023804510ce2d522dec8310b7a0f121aac01f045620c41aa43c9866635641aa83c91aaa139c497845310fa16f60248b2c87930ccc486801309da0f2438183b380922d521aac22b18ca2cb200fc2b3162e167c6d4801f10f20d543a9875b05c60c7418f82df062a))) (q (q (ReplayFast.packedGroup 6 0xecc0008e2b1986037c6ea8e2d090d307e5c0867d183d38be22784530b8d38b62be88fa890f0ec46778521090d38ae418824c9c5309a4671c57d1ae206440084487910e213c00d887b090e2212418c283076600042ca85eb1062330c06f8dd519c5388e18e875a9bab14c46ea483187660a0c2ca85eb1ba60dec69384e71062338e3848c5584d22362418c70904d220c2141c479049a11e424083b31ba60a0c416800a85070a0c0da8703050611e42cf8d41084a01240238c1b07be374c2fb83b3010e00042e48c551c0e338a70aca751352277c12883e89ab329843c08a6699c71ab43838703021221f40088d7103b2308417d833909c21e8c2a74c5588f21754240870708d2216401c885b006e3154448801b10f60a941eb872d100209444b34c1b8bda09320dcc1b9045930366ac89a6879f1df41e748d980be018402e89f2850711e4108400b8016223a0dec1df05f5021e1d9800104ba021c0de842b09222f3c4128c1b147d0a0612e8708837b0ecc043847919c6097405a80a3037a344c1ce888c837b021c67180b5014602940008e0708f20ecc70a88d90762352c1e28d791a4e0124212852f037a271c2fe879f02d61f5c09741bd804a236412e85c9105a00440ec82f305fa0c3c1418281025e1df43cf87090c0225246b68141037a33cc1178da50e26357c5318c0c9c4319e45774ce3810e11e424a80a3076600047108e231a9635e469384130a5e338a711c479092a38840518e231a96180c0128d791a4e14bc209825d02ae00440ec8183047e0bcc14081bc9c4717fc710c4791c2b09741f0c5950e11021e1f080869b2f14c425f4087810e0932671c25d0afa38525f4c607150a2d9a084c0dd0a6613aa043c3b300022fa41bd825d0b0a16542cf8ce30bee17b46a080470092109421f82fd0fae0dec46c825d1c0e37bc67d80871b3613b41748e211c3e0424713408787be381c356887d0fae33ec1bd825d010e387c7138d970213388c0848dfd8e2a27ea6cbc7f5057e37f46cb4e279c3e298c601882f0eca1c5445a886b1ac9388e4e6871513b9387e53d87151465021e1ef8e070d5a21f417e87d706f60974711853309c2021c17d8e1f02e235c4712cd7503c5388e3eb82fd1c0e0f7c356887d06f60974275854f01ba0ba439b8d971c43387c0b881451119387e2e48a0d14c6300c67d8a05174e38743b28a07021230b465488a910d602da70ec8b5116621ac4528d6516d230b45304ba793aa27644ee80b7174e30b26b8cd710021338e1d9825d00022fa41bd859f0786011c212859519c614bc29984131c2b00440ec82fb09c21c22671c37b19c60974187843e9bef1a3c3df4def905a01846e2c6251bd61ad2671c4eb0aa2037401f4be984ba107c19988250b3e0bcc5cf8a3f01be1abc0eb81d31b810ece1d981251c29271e02f806100ba14924c8c04313d5212e6f884bc87670934092c595024a0ecc23c85090eb60f043848215092a03f404080a68767049403983e1036b1e543a94125824a13fc0da41e1950e27d45328a73134e270c4ee8d8302f619fc54782a9171507465ca89bf137626344b789ab02f619fc157833d17162a3a0dac125078201cc2fd85ed0bee167c2ca8e090766212c0e8812b08f2125404785fb0bda17dc2e487a31a4607244c88521172e07846e381c914c62c5425686c9036a0c0c6e2499189d6153c2218be083a311e4095849503a207245cb81e18f0225220e8c479098a2fa45af8521011e09243d18ce30ab2049c02580a7001e07840e8867905fa25240daca87162a1b240da8763116a20346e28717172a09d44c882a9138d371670689b090970ecc09280730bf617b42fb85951c12212a6dac4791706330c5f080651a71212e23c8cfb1096282c58a86c9141a37145ca89ae90971c2413282671112300c42543b380e60e74092847900e617b42fb85951c120ecc5d084791a4e36d25d0cdeb098a2e821d9c595024a0ecc5f080651b690ece23c891d16562232092c0730bda17dc2cf85951c1200046a083e1076604926efcdef145928be25589848b1b0c0c49d4125884a011c6e983e10b3e16545e2858d1bbe1c242ea85f70bda1ab42fd8481024a0f7c3be887d1bf637dc6658a2e9c37305470cc7811bdf286c2538a3c9bbf374c5e2859f058e0a245c18481015116360238bc50bee33ec2c68e190e1204962ea85f70bda1ab42fd85c909020f7c43e81251bbe37bc04341259806049403d4087810e0b6a70ccbc5087e0a2c2408b829b5311e46d44e178c3a1c2270ac4791a960f142158da89c27096c15f8dbf0e1204ec47c4e119362383e4da8e0d895e25ba6e1cdc313cd382e4fc89fd095e25d2704c0011c0e01ca5e2c70709da349c5e24e078f1a0f3a702c74b1b0b33dc4f04c959aca313e3a38c9514092db62408c4e966333443b144ad96622e1c6c2407b93ee29bc53389a913be339c12c817b0aca2db43e9406d895a01ec0364e038c2a025c1514e0193de2da44f64dff93e2000c4df4085810a00da5b6c86d16d937f608f811709d5339e6738a329bf714cc6fd84ea9bcf379c3b14b17962e216a20dc41b10b537ee0878554898b101c26241d183a237b611d82049aa7076c6a94cd199a2281a5f4cbe91a7100c601885b68767374c1e183b30c4a18ac6f58047002a37b403286b49bf303cc5e24ce39a3a) (ReplayFast.packedGroup 6 0x22142e485950bda17ec6cd8853109a2c54065427797fa349c290823f048f09a4346423f8be217f42fb837b0b92160c43d888510a621346cd872701973454445406d80460a0c1d98001019601b445684e709d2315c2f58ab901ba0ba40ff823f1c2e1dea11fc41f003e101c1d982090b02338c6a94209883e007c203805f0412189c2ca824680db008c0da80010766109403680cb0046381c08fc00107661094141811f047e0dec24382478af2271a11fcd4b023f00041d9842500460a0c2ca85ed098a0adc42a406d8196008c14183b30bee352c12684ed05d218a434786d5001201b2065c02305060ecc00082b101961d6c08f88ad09ce315c02f806103ae2cec70382098d6a17b46a5411f8002008c70380cb00020ecc1588283023e352c1bd84ed138e15e431582f10e11047e065800107660ac401182830b2a17b42fd84c51742374c20f84e305ea0bdc13581d703ba01740258075121602d43d1860c819700041d982b100461d6c036878b0d1e1dd2036c0230bee0ecc6a5837b109e17f442685f110a60ec40438db710b2053c68b88650ff22174576806100be00dc01c82831af21484693801f0092011c00085c9110a1c9c17287630e0a19e4152888b121605ec15487a1035a08bc49a402385060ecc000806d0196008c08f820918ae17ac188827684131df43a985310f05047e3be8759079e1e0a011c0cb00da0a0c1d98001023e082462b85eb0622104c011420980020ecc141806d0196047c3be8425047e08241bd84ed1a4e017c17486290ea61a3c60942098efa107c199820917ee14c4011423f80020ecc141806d0196047c3be85950ea60f8c2438023083e2fda08fc77d05621d6408f88ad110e22243bf84131109047e158811f06f6349c02f85311825047e158877d09c60bd417b826b03ba188402e87751825032e1c280cb0bfe00041d9806d047e10942908283010e1724123811f1712107c1bd84ed110e216417484b9055a1c4431486790d1e2bbc4424425905a138c0de441b8e0a138c5e44247847e148403682830766021c00085c90562047c5c480470092107c212837b1a4e1d6c443885900be01846bf84b9055a1cd44498aed05ca1c14179861f111a091c3d242e59bee1efc64686790ec50ac61348c18823f0e1430180cb847e01b41c28283010e0ecc00085c90b2a167c26282b10bf2032c243841f17ea14c424384e3037a131429082b705f6075c0ee804b01fa0b9408f87b685cb29c46bf888710b2214c00d8885055a19fc57742b784d60b9402f88be8197347c20d85311afe14845388dc509c60bd41358b19110e006c44282ad01950ac62cf8595047e01b41c282830766021c00085c90562347c29682b7083709a40ef8c2102890ade2988a710a420adc27182f505ee09ac0ee805d08350ade6bf837b1a4e18944aa888710b2221433c82b68563165411f806d070a0a0c1d980870002172429683e314e2121c20f84e31ba606f45fa852112d635fc135826305ca221c44282b11c42189a4b5c48709c60bec0eb88319976012a243c4ed05d218aa1f1c2830b2a13141d9868f0a76121c3138da700be0f8c42a452d870a18120dec2690379047e08f808c890f14ec13580df090a1eda11fc283047e35e2209c68f0ef508fe03683b30506315c0eb88ad000216542cf823f090e0bcc1348412890f139c20384e901ba315c0eb8627128622b455c8de502aa2c5a11fc3b300da0a0c62b81d70b2a189c2cf8385047e081436c8604847f01b41d9828315722152036c3b30a5a01b43be823f0eb20824126423f87660a0c4b58bfd09da035c693806d0efa20c41c2823f14e2121c134852d010e00041d885c91b6e008c297801103b2090417983110096109437486791b7a36ea036c83107661e640364183830608b2036c283076625ac5fe8d27090e09a4000806d0d1b0bcc0ec852f002101b629683850762172417e806d0d19276e52e8a6f17d229ea4b5c52d050635e23c2ca630ec508fe243852d070a0a0c1d980010f0a037441886031a9625ac008869d03b2060c11f822c906314b41c285fe8d1b29ac53b8be914b114b61d982830b2a23ec24344d589ce13a420f80d70095121e1c282830766021c00085c919de14845fe837b1a4e221c42c805f10a621ec38882ad097214c4442868515de1df43a98c12855b00dc01c82a7055a0a8c4454385876600042438c43076e1354296838504d2077c00885f381ba0bea296c5f30d190e1624384d50af20a0c1d9852d0bde09341c287088bdf09ac38445eb85060ecc7118c568a5b121c29684d507660edc2bc8c430506021c2e48db70f0609346a583c51af22d841bd8d270c4a18ac290888710b200e401b88850cf20bc425c8ceb15dd0ade15b8aee8a5b310c00083dd0a591356243828307661354134885489ab0a0c24383b3076e310c26a8d1f063a0c7c62b804b0a660f043db858f990a0e661cc888e89ab0a0c24383b3076e15e46cd84d50bde17ac04385c90b1e14843c18d7f13b6215413588870036221415880cb81962bba2c7c3b3115a104a243c28310620ecc2438d791a96349c2e480870be609341bd80011b2e163c1e2804902de09a42978ce291370aa401e80b30361163e1d8888710b2017c427887b109a12e4388855f029e0adc2c7886311361cd43be8c1304121d62243c8310506)) (q (ReplayFast.packedGroup 6 0x28fc12e81f50305160e2ae8b3c806b13bc01a81a904d63702296c24517ee0812094c01f085601cc2628129090f17b41e541299c12007c21584c5079601cc094801f0856131426a80010b2a167c2fd8d4100321df426b85030a0a14bc2a1828319f6012c6e286ad090d13562fb83ca898b13fc00f44b997ee0bda094c0730002381c094445b8f2e1f1a094c01f0a0604a2212c71314010e2e1c88737071504a62128129003d109603985fb0bda1654212801f09ae148421584f1000213fc282852f0a6615042a183c30096371400980191ad21ab422d88b5116621ac4528d65090e37f464a448784761fdc1c8819b03ee08b2212c01f00e617dc094c42b09fe0f2a034c31d156d00d613481d305f5007e00f801708fe0e8c1d28069006a139a034c75b09da349c38482e70c8100d603980011c0e00d4034801f07460e9401180730002121c14183a308fe04a40318d8c877b2f942124129890e0a0c1d283a308fe006400b83bd1ad2332c03382490bf614842e485ed1ad2116c45a886b1aca12e4290845b116a21ac60186ad09da311c02281e5025208b40b8819b1a2238045e08b951a9d12e627687a3188e03bc2ac448788fe0efc6c743cf88a61aca141c52f0a66004a104cdb3140900d600f83a308fe13b406b806900e60004703803519f608246b48cfb0412332a13bc25d061e0b1c1e74035803e11fc1d18d270a5e004c1d28023000201cc70384ed01ae01a429083b10b920a0c01a82770bf617d46b68cfd17ca300c6b48785116a1096430886b0b12346a13bc47f0746349c29780131c0e13b406b8521074a0ec42e482770849116e6018784884b33f42908d9b180a1c2412e83e3010e28321f1cd6d116a218450082df87c62dcc4de4277874a00642e485ed077a366c3568c031ad2066c025808714c6073c45a88b7045a21ac441822f1aca281c3638633140900d61d283a1076217241df83bb00960b7c2fa82390d5a00d417e882504ed0b7e0e786010e120b9c16f82050827087c10d85c68507082411e8cfd074a0ec42e4828319ce29ec61c886314ba29bc2af8d9b180a2fbc3e9428384120a0a1f1cb73197226821e7c2f304320e32141c3a51b36301411e8cfd1ada14842e48709049e0ec4156823f0abe2dcc073885d187e34fa11fca3b066628aa11ec59f077a01b65fb806d009508263d18017173101a6039879f0ea6007c03980690f3e14cc2fb83a308fe08246c6847f002e125407b823e84131e7c2fb8da9047901a600f83a3074a14cc29780131bd600040398e070be217dc23f83b10b9213b406b8209050601a41d9c9fb070b24444fe406999fa151c601879f04821ba433c8dbb19fa369403482e585ca0cce25382ff895625da172ca11056f12d44bd406980d228aa156ca15144e12d44bf42838f3e005c24a823f919a00fa104c3a308fe13b406b85330a5e004c3cf85f7041208f6683855884131e7c2f885fd074a00641dd8d9b0ab2012c0cd86e30dae30ea0dcc9cd16c625e20cec9b3029e265a0c1c82505e5047e16f82f281970c440364087940a2e04503406d839e37b2034ca311446283c5508a28806b073c0dc8204804711fc69384c51bd6004a00fc00107660a0c01180350efa1d4c03488ad09ce13543bb801f19de2f846a582691a26074c033859f0195007e1d981d7083e007c0008cfb04120c4415840698046000470383b30506008c01a877d0ea601a45fe8d2706f6021c00083b100da09a4689811f19f61ab4297801103b20bcc5fb819d0c0208f40c1419d87822e5c4a481318f0235a208fc3b30506008c04380350efa1d4c034819c80db172443d8859111222143c08717003617dc2f8884f10b6300c4298aa1112101a600080231c0e00041d98425006a008c0438069023e33ec0368d4b06f622244428781003501b61418d1d006a1df401183b3000216542f68dc51ba6107c27180b504920bd42ac826b01ee2332034c5f70262093201ac02305060ecc0368069006a139c2748cef09aa2ae45f082e91a2607fc0338d79019716542fd80ca806b01a403682830766021c5fe837b09da0b9c01a83e1049a1f446594035876601a4141806d17fa13b417380d71a4e0bf40118087000200d4689823f0a7200441f087090276050412383c50c02012419c823d059632aa123c78b17d908fe1d98283004601a40368bfd09da0b9c000808705fa00d468982e90a420ec42e4823f048e09de6db8be513b6298c13b87631a5a1c9c52f8be914a509de45a88b310c222944988d5a848f148417e85c90b2a167c2f685fb1b36051458a81711a2209dc6828717048e2fdc1e08c151b9a2e9c61682511152228c4068aed11e6013213bc9c51376312c4de4247962a344450688f31c3a281211fc06d0766021c1418023033b2ff427680d706f617dc13b824c8197366c0ce403597fa0dec1d885c910f6216403088890e2e00d444880cb0036091c4988633150a2e1201acbfd0a4208fc01a406980da008c14183b3010e00043ad806919de13541348bdc80d3381c0344277814e1252123c05f0bda1ac417f8774819717242fb85f10f16213c42d88530eea18e41eb872d0cf22efa034cbfd1a4e09dc123803597fa0dec29083b10b92130443d8859006a01a4444801b110a19f438b86330196271c5c28c1b10c6217c42d8483115621fc22d40cb86f6) (ReplayFast.packedGroup 6 0x283a632c0730256319254cca190d0a28823b6c76d14b921665158685146512fe5028ac914010e666428011001e004c1cc43f780e61e2c3b986cf003e0fdc039878b0ee61a7433c88590eee17dc2e48cfd18d2341425f83671aa232bc48b8c85001e1cb442d884f10f6223c1eb83b51531341636b869d0f160da4665c1130aad331e67a8cfd17ca27b452f8d0514c931a667e8ccb06b231a467a8917190a0044007801310b6213c43d888f07ae18e454646698cd214343a943f7998e1b5c1fb4cc7998e1de2682ca53145228e450b89d50c720ed412c8dd69a07096467c8b24861b139c18684ee99ef0abc14a4ced902e0e5a49fc9fb135e24fc4ba4ceb889a103215ec165057901b6240847f1aaa01b266ec46b146d106651b8a3d106628e433d8a3c8807019466e40e180ca005c20180e109dd105e20b841899c7114422683af00c1332e3c888bc998f13fc6214cbb8f221f9a65cc80b1a0532ae11986170a0a32aa658c6cb163a139a655c0d109d530ee2b98c3b0c4d328e0af805c989315946244c95880e2342649c22b06b22d3448b80130022321400787df111e213c12c846b0aba1f52640c407120d07de34181f706690b161628cec984334fc61089d898d30d5c1ac894a987f367c61f4c59808e10bc55b4c5189d2155408780ef1a6d0fde27f8af907ee1554627c10f1a71311e21084ee98872d7c1fb81191a7130fe5af8d3907ed30ee31b85a8918f101c463485784b20c0c42b4c399926367a358c7af0d61308612c883a98330044009884e895b13642564aeb941e28444d8846b15d5304e5148a230b06283a25fc859097d2fbe1b28774897f1dcc25f869d06ce252a5f6c5310a0a049c2aa4be986c21f0c02f4be199ee1d22011c57f0812008a5eec6270e0a0bea183c045060d1a2e23f868a97932e0c1fb450f8cb6143c5dfc6810ead131624a84c5176f348c6614ba783ae1efa5cfc0df00c12e66204805e971310045fa48c791a2231a5c2c3511af52db623f8b6c9703077c0a24b7f81ee03e41434b73945a010c5184b63947a010c520413b82d604ec09b8910963309a417c4955876a28823b0c6db12aa1d8258bc2510aba053c1548c9d14d621a2577c22305e92bae12987d495430fec5508430955709043498aaa956f139c5bf84ea95431b3c22a4a978a121e2446187530ec22a5c0798a9d99860fda542c1270ab129de23589cc94e32fdc1a5839094d7217c4058cb11075296628484c493b7098c1a4889397ee224a448c465112110e621c83f4934b0184206496b8d96153a43fc0d70d9621fc4aac0f90aa924d6200882c8e6b09ac39a8aeb001d24463fd84010c5523a606b84ee8ff709743fd804a8f87160413487c291b720b4158840117ed23361358734918f2f3c62c48bf842a1d6a44ccb3919021d9a449c2f505e6035c44948918ca2007c448468b8afe23a20bcc1790d16231a20cc4190b11224e0eb804a91231944200888b8a0210c227dc30b09f507d60fa88da910303bc01f4711829e1c7a169c8b305a61c42425c04918d120d64f6868513dd200605183f68eff019429983aa85a3229443982d1185905ce4a9891b02e5127612d85a9051215d42bb884a886b167432b881c860b10d421d888110d624b20c7c49d060a063c4d2459b90ca2f3c6a3430788f20c1a208c801176a222a183c0a50efd0c1609e849c85af0c0c12982d685a30c1418382d10822320221cc835087100062cd8000910f2fdc43c487f98ae13ac383861b05f121e61318ca290cb2f3c5af48598a722bf2408c85b1122201625787da8ff3287c1eb8a408fa30c7435f47cd86ba0d6c00847bf84d622623dbc47f08120ebc31284511b891e865a487648eff2f3c24c475988fe13a427380d707fa012a39ac0df115a06a43654711914a30b2374c54f070e1542094c8cb025205a2371c70705f51b3613188108d97140454e46b1880e1a44312460389fe131623c8492895b06a45e742378f9a201411b44a98806004a243cb9f05f2088c0f1419983fe0ce2094c1ff05ed04962ba8577006d007e00f842b0002180c27f8486806b11fc00980dd09dd0006262800110f2007a000c01f0a06180c0008e07003e10ac09484c50b3e00d4092847f0746180c26a85fb0032005c2ca84f10b9213bc07a8a4d01c2012c0328063021e37140cc81e709521e8c21344a999f6092c102833115c2283425684a9189e389c38a8c5113c91a3e6288a0c8d1b266451c8a3b139e05ec6a24035800200d470386028a971c1c26d81a880db017c35840358d1a167c2ca84c50252007c2158001006a17ec6a08dd3002e11fc1d08d9b09de03d406e804b1722190428180f50d5a13c42e485d50a962fdc036801308aa115c2a6838b172e08bc02c868f0f02356453789c519ce3852347c68f0d961b345318dc88d1f21fc4528baf047d181651d85e9894e28aa2a5c5d509e2016467d8c4f095322a411ec86b041100d62628129003e10ac00080350096035c080864b05ea1c1c134826b09de3704204840703ba01745db8011095100d6262801f08561a342ca81290002374c1e18605172211fc356803501ba08f466385e8847b0e84022842b17ee08f4121801308aa152c2a683908d1b17dc3014641815228fa310c99702f62732301c4c5042117fe6a285b707ae28622fcc46310f917ae0b082888307))))) (q (q (q (ReplayFast.packedGroup 6 0x20d41618c2e846b29244dc41f7885e19da03dc23b045901b6036807b02af0004301407b906a01ec03982c909a101ee41a806d02ee01ec03982c908f205dc0ab8d4b1af2007c27383bb0cee124457b415780e60b2423c8177060e06bc11a89c70b02097c0ab8c350926141c5e78323103a3794660892f03ed08d64008261014617ac5e741af8d1603841e3417f9bd229720b9ca630cf629ba075c5970b26127204fc25b0e1203841d68caf061a1fd203dc66d00e3007c301406d80e201cc0bb806d00f6381c3c6877312a20e74201407b80da01c4039809f000215cc703878d0ee61a9c35283c70d1601ec1b48cab06d616a42408ca280f732ec008800f102101b60388073013e17ec0bb82bf04b601ec3c6877311ea1eb40368bb880f7096c0008573086a2f0424e848108fe057c6cc407180b2300c0388073013e17ec0bb85c9098203ac0b98e1f00f505ce6018a6302ea1e044178173142228642b2884882e7300c6e18a6302ea1e040d7817f14761a345c3817282ff063c0bf41af8c6628ec0bfc4af130505d64f88a69145a159438a81ae81d735a412d8c0314c6377c3c0817511ae244c4a68a0f13c6284450c871508d6159431982d30eca149c19d82d101d621a466441759806377c531817f02ea1c541ce89fa82eb1e0411a89e711ba246c5118999147615940b988b5116622dc169886b10e6220c238846f125a05d46248635000e0f5441b83f482e71d8c3b288eb060a0d040b94235846a129c4f242358bd2063e3c08565046a21a443688a510e622dc61685df0c2505fe3198604816f2b843fa8171067633fc05b4071929205dc04f81c9172e1e04039818f162a00043db8233172e19fc32c86cb114218bc2b985c9105e01c44f189cb174a27e422b81270aa101c66e1867f0bf61724208833d04b22e94547807108ae116445a8551024e27f44c989fb11a6243c4ba846b055e05fa208c9c90822250616388c584be1eb2417c71506a620ba3f7c0bf01191ede2b985a90f6e059c0af8b55080e1fbc6ba8bb500bd1fbe35a8c3a831f15cc2fd8001057e096c5e08435090211fc2d4818f02be00dc570409f80b205dc3f7809f05591fbe039878d0fde180204fc09f02ee172445e804316e6286c1da8cf2917b33f45198a21076a357a04fc09f055916366d08a148577163451b409f99fa01cc0bb85c9013e381c3c687730cf21a9c35282bb19ea0b145cb89fb0b7b27e431f83b51b7227f2162ccf51976324c0098011001e217400d885b113e223a15dc3671286025c570409f82ee027c6ef81618086283204fc17703e2300c039883519fa172404f855d1bbe18fc0218a3319ce28844ef83b50b79027e164825b16da2cac384857f138e227415d82c502c2027c025489d808e0124200850119622ada0f8c1f113ed06be4d189d9184206ba44dc78f0eee1dcc1ab83590d4a003c60c483582ee18023ecc78f117907c64c889f082ef07c40bb470d98d228e20bbc1770417285c51484a7147105de0f8807302ee2d146b481f1041628c403985f719fa296c2ae8a1f13ea05dc39385fd0b922244520846b0fb21c3450547d99386303412987d8841707c410544a3895e25b2105c07302ee17dc67e83b300e6082c251458d895625fa251c5f71b49082e03984d30aba224439385fd0bee082c25182b7132a283c57589b112ee2024129858c856f157441a420b8aba1c9c2fe820b056e157439383d7094e265c4e6862112f2096459282af156206e2437c997139a18844d9819d113625e241ac6e11332288c4bd89b504a60c0c3f4c2b50bc11f663ea885d15ad1c362ae872709461c34105c977132a283c50889cb016611ac12c817b04162ba2386c6e1056f0adc51146e1894e30a2251c2c709460aec240847f0fb21b6e09a80388c0f129c4f1402980522662251c2bf1656096c7098709097a15fc6f8417782ee1e7c039417782ee11e427f854f09261b6c00f417782ee0eca1fbc8a90e910d462518350877b0ed46854351962a28445208a3b144628dc68383b50d1a2d04303417787ee01cc2fe85f70b92300c1a881f119fa05dc5218a391422290451d8a23146e341c31c83b50c0e0ef442e887515b22b243468b6907da0b040b882a3053a1c1c186417782ee34120f8c47909fe2be43708c4f092905de6018cfd094605dc1608be5106a265450c8a21141e278c50a846b03e2093c129829f053a26c444e88c506421fa20f8c63905821f540f8885d10d21c7c5a18b69028e26c40b8870c906b2f9441a8b3d10d2217c25382c11456289c38f814711ea067241ac4a710b1128e67e8c0317ca0a5c03d88351092360c59e886910da217c54f835308d60ed425187d286a736544f243518b9201cc2fb85fd07ee21bc6328cfd18062f944a08a391422290451d8a23146e341c31c83b50b12217456c868d06a20d4c642494186762f946018941052e331a4a0ccfd06a20d4c6448b4d1296004400780131282223c42d884f10f6094c23583b50c72039a437c5f709fe30e4621429798062f9467e807b106a0a5c424c9951432283c4f189cb08d6212464e4297967a21bc436881b116e1da425382968947274c12c89ea852f27944e6862104b20a5c25187d2906b300c42c8a99106a1a1423583d71342340c4eb4d0794861a1451d4d05945231a62538a1698cb0fdc63242ff85fe) (q (ReplayFast.packedGroup 6 0x3ae2b880ea80df01bc11b45ff8e5a17fa3f4c70518a9121e12e84868a4b004c29247db8afa35223a8c1df17e11bde3938c4a8bbb177437b464f8ea2193a3ecc71915191f260248bc6834f09740d3418f8e32063a2a4c549155509de1a582768b071cb42c147b78e5e2e320bcc5cf02f113ee38b84fa8a5b012429641838092060a248c4911b691eb62418bd4879304841e4477b84d235c23b0c72d16791c2e3978b248c871c54582463780322e3a12bc257176510ce129843281371c7404d46358d4e2fa230ec537197505ce2d6817285670acc45046078afa2dda302c47916c117ae3818df48bd3097c63b45e185ce37e22efc3a30c85175e10187fc8b7b1e5439c43ab875616922cbc70308fe2b422c9c71d18e906ae211867080db140c0368b750ea6080c0ab8bf303560cba293cc1d144510f653d8d2d0879127624e85d70ba2268a24eca1b0ba62652238c2c708df1e8c3a0445982be208a000ce0b00022c0a1f9c09905560fca1f5c3eb07e910462aa888109d5100e3c6873887eb15cc32685a30b4a374c69a43eb8ae619342d185a51ba6058c0ac8b54875b374c2d143ab9ba60dae6f586370c550da6201877a868323f44d1430d9a7e010c67341ef8aba0ccc50889b503de2662183c0010e710c163cf874085a31fa44cc42ad855625d2149cb73144d07c60ff804a81e301fc07880a883df0c0c2f041af8bae267205cc017090233ac277400180e6000405c87950a062dd433487530caa183c0d5c0f301f20eac27584430aa905de507871d136105d63e58669042902e6039800101721e542818b750ea61d84101815717e60cbc33880f301f213ac2aa84070491055e5ba850316961b0455d84291bf62ada098c7970f9102e6000807300db1e542818b750ea6085421184291bf63162017c45b0f2e0b1c5a5832516661afc1008af7005e0a12000c00102ae000427f8d9f0c0500be04080a88003082c05c80010c0605dc03980b9026217ec000806d0b92381c3c6833b0ee619e40f88cf5005e27d450f89a71482270c4ee83d7055205ec1f585b6805f05dc03980b9026201b400085fb03e233d45438e070f1a1dcc33c833b0baa17240d58175047200bc16281af19ea1a3455881ee835f0b142e481af09560ab44bb41af941e25e44e68a2b07ae0a4a0d5c0730f1a1dcc00086a5078e1a2c703878d0ee61a9411581ab035d0b161548d0e835732ec6428011035507c63ec85d51bbe07c44d789fd0e5a278416289fa847300a44ca899904722682162c25313fa27e4156c5c908d612ac1eb8967130507c63c687731c0e0d9c390822b0d4a1a2c6428d510357003c3ed84ab111d04c605c80010c06252403685d500e602e42fd817703e2300c6ef82ad1b8e04c444a81ab0d910ab654389ad138a1e040e841f182ee01b403980b9025607c211cc56502a907c62fd85d5180633ec44a86c91536181c67d8c030bf606ae5ca81aa82ab33e459e40b982aa02e20c2c3df08a9055623c84ff0c0636bc61f40b980b205dc0c28cf500da2a1c05c80731b6e17240aa8a57144e285451b83d708d6259c52a889b1c0e1e3420187730d4e06be1b481618226109a0aac18519ea02e4039806d1b6e05dc2e481af02c218fc0aa89e713ca278c1da81f11b7105564fd85bd02aa19e45b541619b6e05840f8c679128906be0c28cf5017201cc0368db702ee17243c787730cf2058431f81af13ce279454889e2835f17240bb806d1b6e02e4039878f0ee619e40b0863f0eee0d641ab818519ea2a1c162844d088e2fb455b84f1035e07c44da8a1106062dbc44f41f18aba11ac25387e317a626c20d7c9b318260c0c43488a50e99061605c807300da05dc2e487d91c0e1e343b98db700b20d9c1b2818514ae289c4f58a15137228dc1eb82530e5a11ac4b38a550d4a32bc6a8800f109d061633c89fb030a05820c7c72d1521061633c85bd0e5a27f20b0c55d13e228f469f8a1b137e1cb42c1825319f1055631f855d17c222a44518861113e2baa05cc18500da36dc0bb85c9017201640c781f0817320d40bb816101720554365418f980635b415c8a63035e295452b8a15031e28da0d7cb6300862dcc50d8d0d151902e641a8161113a0f2c05c418580da36dc0bb8059162a2a1c2e48ddf055a1574021863f1466288467383b501cd0586450807302ee06140d780591bbe058415641af85861e8c5b6889d09d234741248c5100c62e1205cc06d1b6e05dc2e484f1017235b40d78a870572377c02c878104710ae645e8a5c84732c545f287470572228c69f8ce715da05cc0218de8835f13c40bb8d6d17ca01b46db8073180604ac67d89fb00ae07c43858253057208e466e417f972a26e205cc4f100da05dc0398835017205fc16580b902ee01b427881af02ff05fc16882d302c2281a169ca730cfe29ea168ca570cfe29720bfccfb1b6e01640f88e0511462bb40bf8c0702c229d211cc55d02c234fc15c41d580ca378a0d7cc2f00e5036e3d1838c817301cc41a84f100da36dc0bb82c305a233ec365850502aa06bc0c287090ab616044e380ad01b6101c26e861d0c46023405c8525031208e4116833b00b2300c0f88e051152228c4308aed046a094c3f18d3f112e339a06dc30d09de0a7c15080db03120dba0c2c26504ce271a0aac7030e0e120423f89c7030a07540aa42d180e6) (ReplayFast.packedGroup 6 0x1ba23e3c2510f8d1dfe4c08985008625fa366ce0b0f4614fc26e86cd080e2b52366c8a1115a15cc6f786cd09d5137629f85730a0a1b2c11981d7143a2e4426e84b88c83059c32045d18d96315a22fc9c70afe102445085010796241c3458ce3078d0e6e5338a431442063c52e41c18382280a16dca411462287c23585d102a908f611e88b482bb13ac0d482fb1ba6076409b801110060fec339403788fe0f7c38388ad0736035c272803705b621f422f804b0786074c0ae82f30406200a16dc52b05b500de23f8d55006d0e6e38388ad03520bec71281d901760e6a092c8c304c6366c2ba81251969172e2e587cd1119172e0de8037806e0b6a100c5a70402168a15cca670572172c52e410981ba1dfc08442d193be0b444ea48eb91d2037446681bd00b923a6031806507b11dfe2a8841d0efd103e3ca850316ea103c5fa84290a9d235e4dd89c513862ab44dc4677808e011433b4823962a26a44ef8a5d16ae0aa40a78251104621a2327c7970c9e2402461c57711f522f657782f881d328c452d8a1f076a03a2457c2691a51227e5a08b6882cb17ec1648164913b2b8448287f4893b1274530899f0bce285a44dc2c3174522662778a8109d11bde50186f71409225e131835b12c9223e128896e910303f4056487f86b60d74292416f83fe05ba437c20102dd216658a8b9d16610ce6101833883ef080c0fb450f8a1e103a415c03700720a823e8c57317421b34276478b97161d92358c4071aaa13b229fc6b10a7d1b3606b82328a7f15cc32b84010a7e35546e246b18cae24d2333c52b05f505ae0fa816b03fe1efa149c293145107de33b81f7157d18d602380450ce5185612e882510560a1c0b380f1090d17361eb870a8a7f15cc32b84011bd637145d0853f07f213bc06f8dee8a9317ec16481a489f7195c3fd40978c2a004c04b87df0d9a2f5a0f1c1a903c513e6131829c89170b0c62044858a760d8c3bb44398f0e1f2c20cc66917e9103e3a987d10ea90eb61d6826b01be12121f5c36106c6242a1ecc40900690eb635381dd0c6a15fc204862c8737098c14f895f05490d462bf88ae852f101c47486b0833f000409585310a420a5c105802f1ad2067c182cb63146d067e168833d04b20a4c67e8c0308d60c1413c819f0f0228ba182ca5b05a6157455242d19bba2772149c29314650a5e01780010a6614bc09582c70f460a5c48b82d1198e1724182429782563054000852f005e14c416387a30a660a5c51b8c851422173416883510bfa0c12168c2410d2615241ca8323112230aa14bc0010a6235a4253802f058e1e8c00085310a5e14cc4e58849067a0c1412085c90bfa0a5c2a4889106460e52108c2c90bf600940b241c19bb628020cfc25918d905960b28459038a070410d819e82e70b2462040cd86ca1e2a026c211009a134c298852f0a4205cc105886f0de2156c2ae8565182a35a4066827900ae0b443c0832f945e0ada186c9a312762612168c3031806000c2fd8ddf1b9a19fc3b188b3114a1d2431783ad1b8909e62ae82ba819b09bc06641738a5e09bc0b985030f2a2dd43a9820317e60cbc07c82790f2a327a13cc83711862f920b9ca030a4214c460189fb0dfa1bc42ad826f0aba15940668cfb1ad2000c15d85fb00ae300c59888b3114a22d4406826f06062eb45f0862f0b4a051c2458278819b0aec2fb83eb1b99013610584d3042214c4601852f0a6614842608253009a140c3ca87530eae18bc1d980770262199c3608be70d5a103c066817312a6290c48d8a11147a28dc5a88d0714761eac1da87d910ba039c1cd83d515da2b1c3b48439083105ce2358a2f0fa620ec0b9886d10ee22cc2538a191442212450a81a3159a1da46058995038e0cec0b883d8819b300c5118a3310b204ac4e683530ed225e445a82ab19d901361088c1500ae14c42908c15009a03340f7c2b7094e07bc50d42b794861e0451e41ef8f022882066c26f076630542ea8c03019a17dc2fe82bb0606094c13781ef056e28420f7c46b094e1f544bb8995101224ea066c30304a6300c13780cd0666290c4bd8a3701860fac4e78d07067a2c043e340cd8f46094c13785630e820a9c0f7404d84de14c429083b3182a1754168830d1806033402685fb05750c363d18c0316120136181825304de000c6738b0f00990336129830d0faa20ec45188b3175a13ec47080cd09f218fc49588ed12c6226453a42d1860609bc1d98c150baa300c168833304a6290c4bd8a370186273c5b28aff0f8d0b46181825310fe25ec508856305a121fe129846b094e1f5441d88a311662eb427d80cd09f228844a688d712262262437c07702622f9242dca3b190a213e1ab89569087003c00988428f171e2c34e87749093003c009801110b5210e008888e906f1e4c591482f804a07123e3c71d11dd055e0ab87c68423000410848118e5a20ba3f4c71d1021041e3ca8106846f094411b40eb8b2a03aa3cec26b0fd1193e3278b528b0717342c141798e4e05e20b9c6b902e50c063ce830116b21b0241ac69f0f1a1dcc29885790a6a1dd409089050b8e2424111862d1ace108c590482f8b9a21ba1f1cdb707c5208e38d8a6a83a335840e841558e5a0552408c72f162d02de39380b68e6b037c39a41e19ac20782400c57d186d1a3667a868c8ffb011443f43f38e52210a11bc71d07e5))) (q (q (ReplayFast.packedGroup 6 0xc865f28c5d0c7228dc52989b908d60a5e1288154842f2f94435821710e210440b44217946e285452989d30b9a26720b4c4d51361048e3cf85f70ac60fd435b84630a5e02f459786ed17ee309433040bd8f3e0914365855507121cea017c01b0f321754705802f0ac605a42e48467052e2f9416d88cd017a048c1cc801d0c5e085c1cd837317ee0bcc127826900c212a42fc8ac1079a135c190882289af288c5148a0f1022289a190cbe51806135426b8a3714a61db419044d78e1a08fc34287d889ab285c4e58a19142a1fa44ca4373809214041b9401d88c61e7c00e801f0d961d642aa83df024e2a8402542979122224c382870705b60a5c475839888cf098c1608b13053a14ac4ae4169805e1e643cf8ae705b623340b480bd02460e6423186eb0dca0914365867506e71d641fd837282d30b6c475839908c60ccc372402f8f3e17dc2b1846708ca2fdc26a86e7005e0914465816904d20bca26ac46517ee198c33086df0d96049c06b860d020500be2fb8beb005e1692233c6eb0dca091433086cb1509117e41282e30bae108c27541af835e294a20cc767168e1d221e1c1dd1122106426a8bdd01be0f0a20cc6510f5e0f2c06b8cd307851046430886b077a346a1e1c7c30d16017a1cfc4110a0a30421cdcc310d7a0064008837387be17e2199c7fd0f5d0c86235815485b714bc299839885a32b7c00d42b980ca23ac35b42438d961d6211ec0b312e908ee626839a8473036c37184e8846b018c033822512860bec17981bf01ae06620f9c9cf066627320f2c79f1755066e00c8ca081b722b40ec81cf0eb2017a03dc5f715bd00be1d283c28037006c02683b3158204ac03d819f005e27ac4f689f713e2010c4fa407b809a0ecc56082c70f460004299852f0a42300c03b8025118a059424e8c1500f635a453182b91292066c0f2822f046a036a0f2cd6918060ccc51e8a3b056e18cc60f419b982a35a453186ad093a066c60182fd064207940f9822f045a08d619d84190ed107ce38a8d69066628e451e8a3b0c660e7a03dc57300f607cc11a821d1ace0e540938232846b15cc1c7838d024e087c10c82330c4d07ce1b986b503e60e3203dc57306460c84200865716a9006e601801b0a5e14cc03d87a3025608d42a185010a061414365823b0a4a003c4a58c851086245c64687df09ba0104320846b0e2a08e211dc23b14e108d603d87a3120208f403d87a31202006c0958521046a0ae413b834b182a35a453187a31806175416d824305a212745cb878111e6106645a886b08bd0b461658dd8857314cc2978293990a201442442439ad2300c17e8c151c361e1445988a5083108d603d87a30a7e2fdc11a825d0fae0b1c233827702ce07ec143804b01ee0e5211ac07b0ae6006c11a84df08121c24461826b001508d629f8bf70ae614bc1bd87d11b8a02ac2708233024e040a03dc01b0a6614bc290807b09e2136428186cb19f6090c2928cfd0526015c6b182b910b208d417e825d11790ae6131887f0351090e03d85030d96006c28284d70a420ae42b981d7046618aa03dc07b1ad2090c149887d1415090e1218d6900f61e543a9862f14c609e660a8da513f227f40c78a02848701ec0ae823d8526015c43e8d62846b0b441498cfd19f6300c5988305116a11ac430823504a21f8c13c8a02825f10a4097415d8f2a143a03dc243003614cc290807b02ba08f222fc3330d1908f667d8c03047a072220ccddf185a373203dc01b048601ec29082b999f6300c6b4823d847a1e1203dc57300f5090e3ca84190ead05760ae8855115e1f4413584091119057623f848109c2137c4468acf091206f203dc01b0a6614bc1318d9b1a620d4427085ca8037006c207829308be0ae4199830480830b2c2fd824302c620ba00dc45f1c161e8c2078c17003613c4280815d06760d2402082c7118a1852020c49d1806175416d85d90d9a298c69f8781008201ea0aec01b0d96141428084f11c161e8c60b849d081e117c466854b0c8204942ea82db0d9a1bec6738d3f0052298c3c0803700f622a443587b70d1a11ac514407b9a7e1d1c5d787ad145500de53b89ce8037382c3d18c17093a117c20788ad00360cec1a68349069600dc23484f912821b3201bc8ad1186139c2548d08803722b470587a3182e127422f86ad081e00dc0ae88c309ce01ec1f6855b0aea1f7443d88890036214c442884d0cf618cc64e86c30c21057645680bd024611a438384f902ba03c436682c70bd11b362ea86cd14ce29bc70a89c48d9b300c35d820b0473298c24e8e1104a208e45118d3d02aa283a11cc25104721b3451e8a69143615940aa46cd84a20fa46e646bb939e272c257897085b717544ee89c304a20b6a27cc47f001501ee45688c30e1213a42738cef0336097406e80d705e213e402589a500f612a227cc04908461aea16dca6514f629cc5368dab0aca0b6a01bc8ad04c60b04092803709f22c4c23f805d027a337a22fce0b081e1b34374829300ae13c428086cb17ee2e9c46d834d0696149447a87030b02117a47ac33b052633f46018a1d190218bc33c8ddf073623be3c087a091b71b2c5d382b10a96117a374c40f0d9a0a4c02b8e0b115a22844e385810dd20d341a58525080e37bc567862f0cf20e6c43ec77f09560c161828a388dd322b445089c704d2224c46d82b10852) (ReplayFast.packedGroup 6 0x1e7438441b98e5227f20c6c40f0002036c6aa828100ce08ec12084e709de140436580df00c20f6c1d7818d1b36065a0c6c4f102e233ec2ea818d180a1c241278059004a0f2c0b185a50c5e07f43a381c511520a9c40b83850372288a09dc4d5080e1a8464a8d550d96139a06dc0010966036a084c1d70ca6189a06dc0010276070c00c80db0f462c2c39c85ed07ba07d40088e2904ee05bc08441f584d2006400a8063069a1acc15c40db838609a400c813b00020f7406d81091c52018c06e86b305f204f42e3410984d204d409b82430b8d036e0e18019000208dc1ee813b081e17b46b68cfd0bea172467d8269002a0bf406d8e2900c61acc15c8607067630144fd8a0b0e9222a443081f5104a140408441f58a5a07d4666895505bd036e17e81c30032000411b83dd081e04ec2f6866d1ada33f42e48cfb002a04d40ff85c70d9619e41de80db08ae282c3a488ab11061b145034243877a0bca11bc0010386006409d8332839f1c7c12641c382760004208840f027600040e185ed0cda17d4140845102da236411b82430092032c18889f301ba221c0e74237881e33ec000813b08a223640e185f50bda0a040b6866d1ada33f42e483170e12098c50581cf01ba0bc44f982d109e21b2c102822f140e1d1c45588831152218436381f505be27ec1da823714410b463ac84e7040a0e9c20941cf88a223642fa85ed050205b4207866d09de13a41d386cb05a2073c65f82f6862f103c67d8001050204ec2f68d6d19fa17d42e482fd0e120b9c55c84ef09e20fb4505874b115222ac4308877097e07d416f831713f5070e09d840f00020fd40f8828108a200ec1c083a1074e1404365803509de018c1e3850f040219b40e187a301962fdc630816c8387103c3368d6d0002170410f86cb039e13c41fa82810baa33ec22f82f3040a093c0a3816d004a070c15380590e8e22a4292c80d127d117e031845e846b087c01282348a1f073c03182810436062c650866d02da081422fc5e10e110c5e1da8a21143608de33e8a1883eb333c52e413b800207d400a801907ba04ec00886a31be504ee00081f50a4a23ec2f685f5081e143c3e681df04d203741a682f905fa1d4433c85bb046e051422f831702751496000840f03ea143c0ef8269078e0d741a680dd05f20bf429286790a5208dc22f8935104914b65008a0d0eca22cc50388a50c7e1d2211bc33b19fa33ec6028059141a1d944598a07114a1d2431f8a27146e26e44e9823712fd14a60008019002a08b2292c01915c5143e47582e88a1b09a4689800083eb07d423f8481001513e623f848100ba08e66ba839883eb000411c85ed081e07d42e884f90a1e143435183988a1f22b45d3800f0bae0eda286c7bb0812241a27cc5d1008a0a0427c4239881e00041fa81f50ba20a04022823909f3018c474805d015a1cd211cc3c7119a08e41c486590812004c351890688a3037c22888ac89bb011c62244d78b8a0a6c39f44d5880e1a8456744d3889a112430344a984d2143435f8bf508cf074c17c446588920d12228cc470f35104623f848111b10fd623f848107110f1e14b89050e4217021e1c8bd0e690ef611586b2873f12042f7439b85f604f44724389807200ec2e1438189ce13a406e8297074e00ea1b9c3db15150cce1ee81f08643193c3cb8b0a85ab1e5c480424d99aa286211cc8cd11d60edc009801100760b520f8c5c30b7e08a435940db80021e7446c824d0e120ae4359823901b617ac06b84e505e610c40f842e98f861a8c00842d5994a37ca168c6b306890ae62e38df3027a17ca14bc5c3128616fa00dc5f507ba2b2c00d422d8ae20f741168ad08483113422485be8477170422885c2845b1b6c2e1401b87ba00e42e14001803614c4000878d1c0e0b54298877306c60fac2268447073d03a627780df05da03a438442178586225a0fac0490a02315a0d7c77f1311067e0bd878a821314cc089810882d322f43df826900bd048e6ed8a02823f094463540f1910222f2074c5750aee018205ec63506710136365840d024500be1358b34803b19fc3c5401b8036007402683b3158223c40cf84d2803b006c705801d04ba1f5c18782c7050e23c407882f90ac607d200ece0b00361e64167879f0baa00bc1a68349069602f42b180e907320b6c190846302d21a44199801d023d05a60c78be505720a5c0b440bd8f3e17dc1cc84630a5e047c05e86ed0cc6198436581270a51047e231852f0dd609141c086cb0aa900be00d87990baa382c017807b0ac601640958321023e19e43498be5031e05a415c418f90e206bc50a416997ca05a411d870d077a217456c87610d19047e00d8e0b005e01ec2b180670f3204ac1908059078e09042ea879f15be17241e18be5023e18bc15c823f05a2063c10b8171038e08b2168c6850e19063e0b48be5031e08ec386889f077908ee51b846b04750ae65338a43144227141eb8822852f1c343428dcc847728dc52989b9052e274a0c7ca5f1476063c52a412383b20ba471284ec823f09043d2846517ee29c409385470a9a012c06d811e805f006c3cc85d51c160b3c01786790246158c23380e905b60ae41cc8463089a1a4416885c90d9e1b6400f888b17ee0e2c093804b047e047c0e38321042e08ea190c9cd1366094426b421797ca085c0b488750642184a08fc11f0a59)) (q (ReplayFast.packedGroup 6 0xae623c82b880ab217c452805509e2249a15cc5390d4a101c46384ef0afe2e7a13bc9811472090e2578a16847f260c51d84af143107b63c681ec84731c4c51b41ed847207b423c88af075a121429887730d4a2d7211cc531060d08de3538292846b352c31482219a96166431641ed88f207b429c8773089a13fc273421b842e1ddc29d8292842f0d9c14941f7940625d44fe89f91326062c4e441f58b32007a0f6c47909fe180c2988db083c7002452c41d3877e32b20e7c539164d070e27f85311c0e0dfc268418d8cda007a0c5c3d70e5a05ec15780b307e21c2a0b5c78f0a761f9a0aec3dd052d01b63ca806c82b709041d38296827717d4629412593ca34cc4f189eb13de0ed466d40f18d4618b2070c4ef09ce03d4070402f805e002c1a78e068197006400883dd0d56247a02cc36117f501361b08b1080771aa41ed85be805f002c000878d0a62381c59383ea80170004020803b0af615f42bc800b01ba0484065400b800212cc0178001007615c42be87050e06010429787a302562c2c05f800b01be05ac007808d0fae03c2005c57d0af6002a017c001007601642dc85f50ae215e42bd8705008214bc092813b01be003c45e80df001e2dc40ad835b09ba00bc0d4804c824b0104297800100761c1409d80df001e22f40208c05000200ec2b885790a420bf40ad8cfd1ada282c67d812482b71e542818bf515760dea09dc57d0af6223202cc001007615e42be857b008214bc1ee8059120a0ef42e2405980b22f442e2805f044200ba02cc3cf044a00bc02f403b800200ec5e680588197018c02e826b01b502b61658c4080b30104299804100b2138423f8707000214bc09d823880b300ec02c8041000204c429780ad0bda070c1cc40ad8a5e0f1c14b82e90a5e073c0c6405980760104000805906420b541a4834b09b227cc1e784a9089e0d1404340598082000402c870708fe120427088d90a5e04ea02cc0011c5a000405685f50bda0a040b6866d0076010429789f30696032c02c88d907ba03a401740598d9600ec00080410a5e27cc1a587a3015a17b4336801f1ada1724290815b074e13b406b804b0862151c38482630bc230141c88ddf00b208bc11f8d690f02307a0adc34b01d20ebc27183fd097102b6581803b8082000401d85f1010e02b400c826916b6004406e8121073502b6000803b008214cc2f88087078e02b41c4800f01da00ba056c5f1010e004c34c818b0f3e056c3754087889e114c2df403b80820004056839f007600641348d1309c204ec0318121037a1acc1ee82b88077000401d839f010e11fc0ae88d8810f00ec020853302ba00041cf870911b21e542818b7517ea17841fe84ec807702b4020800100761c1c23f84e1010e04ec031812105f606f409e86b3067d04ee00881d905f608ac6bb4087807602b427c403b800238b4000803b0bda02b402080870276070e1db86a303ba18b4271840903ee05a209dc5331215021e0208001007617b42fa85c9050214846cd8c0519f628044fd8a0d0386021a092c13b0e9103a611082250b8d036e0f182fa807700041408cfb015a01042998297078e06340e780ed01b600bc092803b0e120e841278ca10b4e051c2908c0518820a9c07441cf8d460774316802f081200ea0c6c5330506003c1c440db800202b40208533078e0a5c14085d513e603b4017803b07420e9c0c580db02da366c3368d6d008233ec2908c050276282c3a3893109e20bf4276820501ae012c0ad843081b700040208533015a27cc10b80da8317087c10d85c082b7151439c413b9152228c4308aed010e28cc53a8a6f14ba1eac51040ed844208942e040db8082301433680010a6602b44f983c7052e0a0467d852103162c6c10f8225005e00ec1d083a7046a093c06d84ed01ae0b9c09d873b054e009407681be8277301467d85210a8a1cfc44582a700960814076c14701d335a404385251169036e2a08738815b010400080671c5e113c22985bf0bea02b43848d9b11bd02b603380650e0e355427081931171010600084b3000201042bc85710afa15ec382870301b61e8c58580ad08a2017c02e858e815b019403080df119a22b40b583490a0a1f5c05687ee81b7000402085790afa15ec38180db08a2223206dc40f000201042bc85710afa15ec381806500ce018406f88cd09de0cec1b8844d0892135c2e485f50b722dc40fa40418002036c02085f10f3e1a5c23186eb0dca07f44b540418002036c09d840f0982010400c80e907662c0c2f68c1b0cda063419d8349048608dc07687d7026e056c3fd40ed980a19b46b68cfd00b2377c6b4878101da19f411f40ed97ee17244778765116a22cc45b8861102e229444189310d8a1b1c58680ed08ae105411781ed0aa2049c02581d3040a051c0e7824d849a26e20e7c021039e13f2126ca3713a618ec4bf424384d2140436584db17ee119a0c6c243046e2fdc0c642438a961b2a11bc3fb167d07d650689fb199a27f467d8a0d0e521d9450081c387c60ed44fc418d84d20bcc17a81d301ae139459f804a81d31434020c00101b604ec033840f1aaa063402085ed0cda007c1b988d901be23342778349089a1192020cd5500ce000411d824109ce13bc28086cb01be2fdc03083db075e0f2c07480411b3621020c6c00101b6355409d840f031a17b4336801f06e6) (ReplayFast.packedGroup 6 0x15f45f143f78ae622bc42a8ca104d60efc2b6419b8476170c5f18dad0335045636b86d50ab204542a743f18d221a4c149431b80ca0c6a1f5c2a904a22d0c4098aa887c7097417c43dd8d261a4414986d102260484369855687b71c0c313844d0c550f66313862d0846102a1eac42b092d0f461ad849e879f2fd43c9851b0fd50f2e50d8a1f142a010c50b43c585f20bcc08c8370877b142c00043af874e125468080a1814215b203ec07d19590eb645088ad0ad90ea623f8afa8397077c58c41118ace072a081c11102050e9e2888c7e873f02941cdc5150929008601088e287330d34149438d8b8208ec3594389890211fc2b643858e0a097c13088d8870325ec50884b514450bfe37082fe86ff1e443f0437b93ce09644e74373802e32b215cc2b90a9d0da630e878d109e0c1e149853512b1014e0a7871b0a260c1c249808f0762014a18fc1c50c1e146418f87568637019c1b841f9876a25da0d3c5a1093504de2498495085a1aba066c79506361d5c09b80cd00121424005413786361d543ab842f06d2097400a81370f9e012c0d3807f0f9104de02280ff0add033618d87550eae10bc1b4825d0c1607e43d9804b019a03fc09b856e86d3097418d87550eae2b94307866b01ea36040af8486868b0b1c1d9433f97c60ea42e1433785fe2842199ca150c622862190cb390d1210ec2db41ed83da071218bc65b0eb507b634081ec8617053c41f43078a26125216ac1010a3d069612d81a485a315c46438b7d0b850ae607d803e848311ec1df84990bae16a20c0c71703020fda030c0b9001e0904571400f8afa003c01c806117a10ace0c98be2853328dc38c8a2284970be41798119091106261258189144509c634789e084db148c4fe424b8312303a110c9230095086e505821589e627ea100c43313c107fe0d4896105e907b63ab865d0f61079e09a8be283a70f441ea8a88839f1e540e2c7550ea60c743d841c38bea1cea0dbc241081906363828707075d0626236846b146905461828a428297217c38f814b02a222942af892716ce105c138830b10761f143f984fc82db111c229855682d7029415f8b371b7e0a1c2cf8101093504fe1638c5e82731e543aa87530a2e0852044c5710bda08ec044409f8e0e3402008c13f0e0e1c1411d85c10d46185c6938010812f10840254009801214c403980010f1a03840e7821b001201cc000878d191e002429880730002025c09c8a07001201cc0178531000220d40368cfd027227ec6c389e1140a27f44e48a010e6209642af87d510ba027a09cc0730a621e340048001039e03840b5839881d30d7c3bb40e18d561dca06dc5f516f103366c0843e819715f447c40a782be0fd204fca0513f21eac50040898ae20cfa040c5ed0ae20a5a035c38d07262fdc191820301f20cda02fc24f04a20a944ea40138eae004c3a9405d80c6019c65b8579078d013652d859114c900ee4c089711b2625b201cc57b0afa017a004c00900e500d6307804b0eb607fc2d2401b94be28ec50c85cd1341004e5ff806a801f15ec2be805c801307b40e18479001e00242bc869f002600d429c853b003624246d680e9190e088431340358d3e15e465b809f05660f742f185bf0fb6089c1a2401b8012004c0f68479154e1a7c2bc85390a761ef4065890909322e0c0408b98802707b423c8aa70d3e15e445783ad04d60ae43dd801307b1002600781ed038611e426880090ae217b4384803500720efc01d809f113236b40ae80890b86018c00d88de807714e429d815c807311e410085a7179e09ec09c8499010209b201ac47903da15c438485ed1c5a10e4140826b07120efc10085a70b4632845e781b7093212c431a80a6801307b425d80350c06134400781ed08f2002401c82d11af2005c00c857b0e1218dc164826c8073180c01a8d4b03da14e429d8dad019a36a201ac1ed0976180c6a584d103da11e40048039009a35e42bd803b006900e62688603001211e40f68e2d1a9614e429d8dad019a0dec01c40098e6e007c004866c80731ce414b876b0af600e42e240cd8a0e1424433866d003e0a5a05cc3a7126d027e3548368813b15ec38440978d2a2b0a007c1ed08f20ba400785790d3e2a9c6988d9b0f76102404e88d112b603345e7878711822f22007c47903da0ba404f82bf001e15c42f68d3103a60e22007c09f03da11e40078d4b012e02e429c8dad01b6141c6d440db878a219c00986ab1a4902e66a582d11af215ec0708caf0e121ddc14c87370b85025e6a5847903da0ba41478d9b0af6219c6bc85070a7214ec1bd805f012d003e15f82c301b611e40f682e902da29642498497195a141c691826700fa02e429c853b001e0d946c540b9802e070c23c88990172019c56181e7049619b46e740db857e0d7c1318479092632b425688cc813f11e40f682e9004a027c2b885ed178634c41c4873b077e32840c481c4813f11e40f680db013e12446a6873f1966063204fc47903da036c0f684790e7e125c04f82d50a7214ec569889d19590ba61328d12813f07b423c873f1246125c16a8cad04b6027c689882a85ab099c698807d053f16e415040db86be366c131857d053e31bc29580da838b0b540b181c503fa16aa16ac4790b350a8e1328ab4831314e429d876f1c060624151829d04ce2b4a009c5390a76004a168c3a11af1)))) (q (q (q (ReplayFast.packedGroup 6 0x5400b848101aa13a468e83af0a6600042f6815c802319643658573002215b423f88a108120a0c1d780010bda03b4078401184660044020802f0002029405a402f82be097c2b987090bda11e42cb40118cb21b2c01782330cae15cc35780d1016a00042f680110e12139404486a110a208ea020c6590d9615cc0208479000217b405584eb0c2e0182055c5330a5e137c044c29303b603c2020c6590d9613b42748d1d163a185c29082930546022400080410169022600c81910111010611980f7011e19643658d1d005e002432b86550c9a18bc0558603049236b42ac8c870efa1e8c0e489af1806379c1388035116a080440b894e805f0104062802e80830104065823301ae002432c86550c9a15cc3c186cb0a6614bc14981dd0216137c20486170172050c33783d119c20bf448280db14ea29e44e289df024a04be3f7856c824b1dec0a381590c1217944d440db808214cc297823301ae196436582930216102432b814317ee00246c480cb0caa35fc32687830a42036c505410b820235d42764101837a322c56740db8c5e102430d80b905f60be419d82fd0831031611980d70cb211e45e784ed0812186c05c82f919c20302020c23301ae03140e5810100121954326865910ca010432b8bf70f4e03e42a940c58466035c1d480b90cb20eb4062856d0bae03fc24083c2819708cc06b86590cae209406d81cb0c36032c27783a9090215b2065c23301ae195c41281cb04ba22f410680cb0525036e2b984fb1221032e12e8d5510a903161d68d55080e13bc07a80df00960fe42b640b984d209aa054c21d03f5029e2a985590a6a092204ecd4b1182197c312408784a2157415485cf061501be2e7817b0fe2205443488b3035a042c0bc832100dd01de3ab851d0f9d01c6128814f19c901b62258ace807329d43948a3c806f08e4520400f801e002c3368071001e1cfc1648012806b0ab44e44029801e201c009c0b50c0613fc5db400f87661e8c16581c30001002e28187950052003c00b843b00021d4c00585ed0ae205d4334860f0e7634c40db80a90599002e029843b0002002400780170052002c009838501b612043a98757040606ac5c18bb5068a032a014c00f0902014c21d80010012002c03b845b0f2e18bc5ff875716660db417e86c1157613b45e280c5149a1c2401a8521180a2c2c6b48aa3006a2a1c0288029024900d6160829f15cd00a62ad8b0b006a2b9c5518028806b156c2e485b900520b04150402980a200d401b8029067a3024410881f10c2205c459824d0ed2162c0a783ee806b01443f18821181207ca007c05308760004004800b001e027401a807708b61e5c5858bff0eae2ccc5e2816f0e1211fc2b6870908fe055c16d852f18b635da01ac43b000202740078009001600e42f6806d0c1e2f1401a875b0b4a1c240538bf280db10ec00080390bda0274004800b0172021c03640b98876003c01c80010172006400085ed045902e62f6809d017102a621d80010bda02a405cc3f509da03cc3ca87ca815317b400c83808073014c21d8009001600e43ca8012813b15ec2be856c8073014c01c804717fe22fa01cc00f08760004004800b178a00e42b6847f013900e621d80a90002003c004800b178a344c195804b02721e54097400f836a014c21d80010012108c00785ed0ce2080c3ca8756801f00e405c800f036d00e622686b319d6018c01c815a887710ec52c8491196510ee066850908f213120f1c1e3005d03863bb8b2701c20d8c14944378f0e041a18fc795063d10ae6ac8a64884f335c1c182d5193d10560e08a0a857305b422382b8807f058401f41af835e262a01fc42701f600fa208c051146628a43938894879f1ce421b873c846f1a9411b43818aee31e2156c2ad135d06c60dc8a0c820f014c083873c80a71e4c02987f713f227f43c98053095e31ea029c4150be209dc02987930cca014c06682e5082a17f441b8a27141e265c4e6897913ca157412c841080a70b9420a85f10bfa17242158053079e283c4cb8a29139a25e44d9819d0c421cbc15a803d04a2149c0d8405385ca10542f8805314521c941c04053950e10ac1728053082a17f42e4855d087e01445078997139a25e44d9819d0c421cbc15a843a8893265425189988317062c4da443f882a17c4215855d150e17f439281f6887700f455e442b906e3692029c42b00a60622218ca4708da28a2029c7930876209c3c9842b082a17c42fe88370e7a0a9c21886ff08d228dc4cc8a3900a626d221dc725085610542f885fd13fa10e637f86fb08e6284c4cd897d13a2062c523443188e610b650984af12f90d4e1a98a32885710542f88793152e00021c0c4150bfa0b343c9873c85ff0bfc1c043cf8f260f3c3c44417942625f425a8a24882b1e4c39c44139342265468c8998811b02342b6432d8eea04843b942999472148c52341f98f1e233a07dc427008e03ec56a417783f225e202bc2af033d014660a870f00a2305438c8057142a015c60a84a70531015e0bb8c15065a1c5402b432d8f2a04e4209832d0c1d05de60a871d12de305425a817684c3097c130856c88271d543ab866b0f610ff629a83fc85a30e8416844118316288a207c5730c9a3242206c38f072a087403a43fd8a6e0a4a0b4c6f10dde1d845c38644828705a445e814304d709ac2b643fb8032) (ReplayFast.packedGroup 6 0xa9c2598da503f601646e389af140e2bc4505420b8f1a045c39e82a7096636940fd80591b8e20d44d589d713b22bc44ee843703e507ee3c684030bea263c3fb8992822f36943c681fb08061cf42fa898d054e20d420185f51342157c004899b0f1a1c6c4cc847304160cec5fd8116841707bc4b641fb83420a3c3c687730e7a0ff41bf82cc83b70d5c1ac829307fa1e3457e40e98f1a0d7c07487750a6e0ff429a822503b507be398884683b7098c3338bb083230b144b782af135502060cd81db00ce018c0c8815d01020e8465041db992e066a0dac78d036906de4be8099144906b63c68247035906d65fd81ad87fa1dda070c37b07d2273a02cc78d01c201641fe41ab9b6e371c09581a482ff1d74638817e834f1d7401c8dfe834b1d744d781b10005067e2bc82631b360edc03a882d03be134c3e6829319be30020bccd910d7505d63938251029e01bc41d8469010d05ce2e78251029e09cc407880910da2a543db875f01dd05be0b78175095e05ca0baca3b0c7228da0b9ca190c7228520b7c9830c7225fa08bc3fd0ef102160428117002902160428117002d01862bc806082d71e54083415b859611020a5c2bf04b6064c0a5415784b60ba4384857b0145052e14e8ae10287047402b413f9656028a09cc1a5057a1164099c575014504c639786fd0b5e0a52092c0750e11043638d814a80e31c6c03840558e260152085c72b0f1503ee03a83ae81ab01d406a40f98e5e0faa077c72f1551038e1c48cee81a3097c06840df8e52191206cc26307a1034e23d8d00819f04c4005407588f601d2035c26500d5028e051856c8177034c2b6409581b215b2045c0df0ad9020e045856c80ff020c2b6407588fa15b2036c07f0ad901ae133856c802f005c0714015802a038a02bc0150175010610d89fe8067007417f40319496293c3c08a50805f02e442a401d8466195c32681391c15004602b8655141615cc326865704660044006802f006201ac02b86550066010400e862f18061b240368523136e2e544f4406d9b0a127460186c9166222d4459886b114a1d243788717137633c42d8406b8a2a098c6cd8adb08fa15b402d806b0aa209242218447159d01ae0ef826300d603cc06782f30a7a322c036406b837a040422587cc80b703e407781ca80af04ac0174033827233ea018c02f001a195432680310efa1fdc67d403180a200bc32a800d003a196411986570c9a00c421e8033141500c60288041005e1954008801d0cae19343178031137e26dc4dd8cf1131a26cc27986430e4e1e842e988ab0676220c36389af045e0b043d1806a806300bc006801d0cb208cc32b864d006210444fd803385821e8c0938bf7081900c6326849d00a2010401780110c5e015c4be84f30c8622a445588a310d6220c57689810e4e261433f80310c8a2662018c67f051e2c34363823113021c9c04a8b950f421d8c08683471052016c019803080af00bc25a812b13f1010600681c8805f00bc092800d162a1954008801d0466195c326862f093a04e4020842b00ae29ec4e189dd134e0b4c12882a902f62aa440c881710da22d42db876917be290202bce1b1ad1010609c8051162a010402b8a67138a29444d489df146613cc12882a90e8e350c55440578272082c020813900ae19fc6ef4057827201443d18b150f4213c40994041962a29ec4e18a6513ba269c169810a805f03ec09f833b024a003400e82330caa193431787a3024e01d41a9815b162a015c017804080eb196432b864d0ae62fdc1588391194201d41f382191ba618b207dc13f06760494006801d0022196411986570caa193431780fb17ee049c1c5807504321e8c325813281f70cec1a987a30286049c1c5807500ce092407d85590a4213c40ab815b82b607bc53d415b9c32360a0abc051162a015c0208b491bcd050e3d182d501f2050c1c984270ab211142a9414380ea019c64f402f805e12ac6e8413f824a08cc32b864d02731e8c28a8133824e04ca092c00d141a1954006864d002212745038cfb162a280c4ff867f132627244fc817b13fa19141eb8ba882170944154819e81e327fc23689fa81b71e3c3fb400d8f1a032c006895b06ce0c1a006c01d06d21e34006401d803a0da470540d58a2a0eba068c15f0289032e3c687770eea1a9c1fe4089923a2b6c2b6401d8112007432b82330766029428a81a7147d02a612e8854811315cc00e825d0a92195c41282330c9a0b1c3eb8b7f011100761198657003a0294054813f058e0c8c383828d0b42248a054c01d002208cc32a864d0152096c0b540a984e233ec0e480a50c5e14540b9849b073e282c2d08bf905fa02a437886f503ed0316121898081531d244518aed13fe13244fe401d8caa0044326862f00a2007412d8b15018a33ec1388a0d141602a410a89fe818b195c19182c70cb208cc32684710bf6167414680f70f46103200ec6550022193431785730a92007421a873e80af2c5453d89f514ca269c4c48d8313ba09641698056803b014415382c7057e33ec1388a0d162a282c05480ab003a13cc4ff401d962a188400e40ab99b228a2054ccd10f4102263d1839501520e3a030cd311a5615b2020c9f71466262c4d489c5056a02642194011802201ca00ec9e5145a28cc1a989cd1452096400e402f92de2e544b940118cb21b2c11985730022)) (q (ReplayFast.packedGroup 6 0x25fa020c0390002202c45283030e2e094c4fd805901c20104503405993f600042d6880b114a0c0c38b8253059e28046548571008202fc50388e1185a18bc50283ab01b501063cf8c7d054e1be44ba4039914a0c0c38b8743015600e4078804113fe27ec3a68bad017e0164064857114010166469890f0372026a01cc0ab10160c0c12980c300720a9c16582c115ba051c0ce8059036f17b42b88b4f15a20064168419d86061c5c129827515ba09bc47e8ca7033900e645280ab01861e8c1818253117601640708c7d007103863c08de080731d7445283030e2e28b40c488ed125600e4279809b0e9901664528a27096e073402c40c38f46202c51283030e2e094c4be81b7127609d44cd82a7038502ae405830304a602ac0618a25148a27fc3d1897d01c224ec4e8889b1335030e0558c150eba2294181846d096e1e0406185930ab60cbc064c303114a12dc3be84f304a6032450081cd9016158c4ce893b12fd032645283030e2e1d34317880b0bee16940a38bd9054e1d02061c75d0e4e00e458a8a530186280a055c75d114a0c0c38b87430436239c5148925148e02ac218874d1806026e31c86470c92085440f880b0606094c2c980c90ac2161c06381cd01361f0210dc71704a61c9c2ae818910750866394897a842b25344a984af12710836602800284170e240718bfd09d90816130870880ef08143f68076840b2efc3a940dd89fe03742998b5e83c300642c081c483a307440f041fb80d61c220fcc389011613b45c480ca83df0f4c3b1404382a200b414c85230086293a0f6c0b90e11021e04388688377366c1318adb00ea077c0e283db0375076e08c80148113097404481df0d06072a0e2c6270c56113420541bb89ba06ea0dfc2f304960f1411385c083770bcc1ae835b052506d6381847b056601d20d6c5a7026a32820bcca1b142628644ca8a1514220ccc4e589b108e6157c398807082db11cc155825103dd058611f803b039219f45cb415780760722034c06902ab165424b414582ae384a093c26306a2049a099c2d314c9049e23c8d9b1a560eb404580d909da095414983c9083503a63ca81ec81c30c0c3e340db8bda320a065c0cb117a13a4276844b0525032e06e8aae818b19f441940c19a4607fa041c08302ce030424b8287077e0982041c28901060a3205fc743014f00ec67d40838e0a090413040698aee04ca02fc163037d01663c08a56807f21cc2638c488077382c3c6873d0012187406283fd017e0d840fc82250076049c1c182f3038a0bda01dce0b018a0ff405f81f9044a087c33c8361007e036c3c68c8f19ea0e7403d84030bf62e5c1808369129214d430e85c900120e4417e8311062601640348633014e017c37a824f0e9a0bec4548015002e21ac041868d0bfe00ec1d384ab0c41029e3c68e0b018a0ff405f81f9043e29c4662836107220c4c188803f0602252400484f1014e382c1ce803f01f623dc24d40c586d21e3401f873d191e01ec3b9877712a20df40b640bf807e382c06d839d0c3a0da4180878d0e7a100c2fd85c9191e01ec1fe853512922e5c1ab87750cf209dc5438dc7054e0024034856503160c0c38b805f017e28d44a988dd1236266434684f709ea0384434847508ee32e205fc565087205544ca83e9193501a650c8983095e216a02fccf50aca18cc0c587170e9a22a443587e308721a3202cc78d007e323c13b403f8f1a016402f839d00d212cc35586a907fa00fc3bb406980be1e3439e82c90806209c1ce80591b4a180434e869b0dae0ff41498557022606b435d80cb04ed017e02c878d00be1a5435586a9036a0ff40348292814f3054279841680d301940b0405f80b21e34201805f0eee08ac034869b0dae332c14940698f1a1cf420180590c020b2c01f80650571017e3c6873d0806016429b83fd0ee21a9c34e8229044a180416182cb017e01a40538e110f1a1cf4201860105862f942e480590cf236940628c1502f2371c074814500bd03a61da817709562842062c78d0e7a100c30081bb05862f942e480590cf2369421b8d6d00be0ec424987030e0e031202fc71b19ea1624073885d15b2017a053c00908d2062424a8493160e3314053406980b20ff434e85370f1a1cf42018601058602fc67a81bb05961a9c5f28225043e08a43b882a70b9219e46d284f100d235b43368db7129209e4288820505fa1d344548861101a21ac2c48d7d0762017c3f18bcb04e9017e128805f1396160c4e7406980b21a9c112869d1b4a00243a184370a321ec407481791b8e0c7403482f3038b005c05c4179982a014467a8be5059e2a1c5cb87d310c60cdc3d58dcc828b18bc0e28d6c80b3016408bc39d1c1503a60048189086e29042398a4e8197371c12c85ad0aba07da062c14500e9016602c80cb1472016406280cb8f1a1cf41538403022e03a402c81fb1b8e3694004855d1c160b2c300805303b636dc065818b02f233d41058999148205bc42b420b8aba10e43e987d510da2024105899511fa287a105c3d7095e1c2c4b6418b935626c44b7818b1319045e3c6811681d31e340fd80e9150d07ee3ba877306c20ff2074c78d01d2371c12981fa822f1dcc5f783fc80b31e3402c8dc7022e094c54381fb8fee26ba08bc8350f1a082c3fb81fb022e28120fdc3e5065a2fbc1494117822e1e3410587f70e7a) (ReplayFast.packedGroup 6 0x18cc43a88a91892130c3a3403d88f2142418b80d703d600f405740698e4e15740a7871304a20aa413988a702e6202c324806e8083012412281d703c2367201bc2c116260d2403c8878806315cc2fd801d0b4a168c0ac8092802315cc00881ba805715c40f385a4801f0afc0b38825050900160188131010a296c50f803700d2020c0a18db700e601041f680510dde00ec1ce806b039204cc59b80a716c605a4300802b000a003c23c80b5024e2e0a042c13100620392035c79f104d01a64e9871313b900c601b86bb026201cc04183ed00a200c42bb82a304ca01a4019882d198218946f5862b06d604f420785a90782123c246804b00d601f41608331010a0a94295810300ad021604286a501dd01f613280aa80d70afc2f4406980a201cc01882a304ca15dc098894900d601a415f815f0bd20a142478803109620742148073057e1cf43be8051014a006404183df04ca04c402083ed00760e740e486ad066a04140b8813d00fa1f3422a85210ded01f633387f480d304ac034406b80e617dc0988b37028900c6098807300620afc0a240698e2e26ba018c0730916020c039805100ea1cfc061806b03f60f8425e806900fa00c2061c0510aea0efc5e08372806f00dc0618148806f051c0988036828f01cc0a3828f010600940b28448828f04c44a481a1051e020c37a86f103ee1c5c0398083028e1c5c0d0828f00e61e8c37a86f1163e062a0a4c1311291051e1ce89ba828b051c708414394a61c4c532413584ba077c092413180e605ac02841118e061252042c1d506dd020e03980830bda021401bc0370b1a1c4c4a34085810a1e5439e410d828a052c03a408581061cdc042810700a1021604185ed010a0396389897f021a2852042c9890106287c2f6810c8107020c0988143010a1cfc16380e4821b12bc01b40e5806e10944a3408580a2020c0a18571022212cc09883ed0dea1ce439f8b370efa0a9c16381490e0e01d404280e5026a05c41e0848f147e0a2c101867310a219e434f81c904e204320a4c0510e12098413e8a7e828704c40a181478e2e25220a1c083160626ba09cc06700c60572098c5bd010504b64ce871b1319043608589c881071ccc5048733010627041808d7e8107020c0288513021a355a041c733141224cc2b88051025a1c1c13083bf0b4e09ec13f8082825b0144384807501ca123c0af83c11a5d044602885a50b46057c1df80750409043619283b881270efc03a81ec80830104049807281e325dc2ed8984812717242de40418b9201044998db715e62a8c49984b3031d010602087330126261a056c0f100e9024e39980930083014408680ad100e0b240208210815b04344a48717015a26ba086c5c9160627e44c985c900f62c0c2f38a0680bf07f402f40f1830e0fea077c365042d0396028870300ea057c2d340a381461252070c08b0415032e0b78746819311e41df802f198502be23c80ca800f25240e480070342127405740b1885a28d2003c007039102be026867f172d01360bd8763116a205c43585b302fa16dc37e804d11ba28444bd82af021602c40988343015e0322026c17b07ae25dc2508cf6808705442918043149500ae532802b02661fe45de804c81ab268c3c089a6813302640ba406f813201ba064c099042a074a063c21501320432061c7171c2102fe416842103c102ae15081430539026e316844b07b1026648d88ff095e244a048c3cb03910216381833e80f330f404240598f2a1cea027c5a30b4a0f040ac816301aa012a020c5fb027100f620480b88003000403940318e060552000c00102ad001e3c082d9056d0006000807902561e8c04c8c8f1ac2202c181871704a6024413a808f016a2b7464c80590eba085440f88a50e8609bc1678739182e17240e880410f0200c4215814d0292261449589d91436044412b8c09067a05ec01e80c7000e0b5c07784f50ffe20643a687b90c7a06cc103804e8133024403c87a302560164405826f0e7a0b2c494872b172a1e041a08a56812301e4040c7a3197901e602c880b114a0c0c38b826f017e281c4708c2d0c7e18bc5028a010ae601e41538d3b14061c9c001848b006901e605f871704de2b740a385a50bf6069202cc05900f201ec5004079800212cc02c8a030e4e1e7c40583030e2e094c2ae883b00f2264c47e82b5055231ec4e440798f3e09bc41e803513fa09d4239808f016a27fa02cc0010966085440f880b06061c5c129826f0256158c6b0803915ba09d40a3808f016a010447e807b148a01e4490892918120cf402c82d680f304443438a53081e297a02cc80b0e2e04ac2b1803904ea01e40728149011e051c64c84b31ac2229422e800709ea1ffc3a6862f0c7a013c10782130522205c45a8769099a20ec2ad8c91016a00b2020c80b06061c5c129803904ea2b7464c8d61042a207c452898f12da240c4cf899b18120cf4048811105ae07a409680c70f5213d43f2874d0c8e054a01cc26f032215ac4c74001808200e4000826f0f46016404c8a27161617b42b88ae70101026602c8041101622940708a2d0ac625e40ce82b5132d016602087a30072000440588a50606094c02c809901c21d042f885f50619026602087a3007200044058059117609bc23785f10bea295c3c0817e80b30c0c38b8253054e0b2c1608add04ea06740a38099036e))) (q (q (ReplayFast.packedGroup 6 0x2600282ef115e11e41768adb0b02076c02381c50232002c01183d901360c6c5a28049001900160048005115e16040ef81cb007a00440f0882d013e359c1ed841d19160a4c08985508023002400281cb007a077c2c0801106260de45fb83770d0610a46458554801b19dc006803100b9004600281cb0d02004419c805b09ba002401e81df0b020064005803b0636102c1ec810107ba1c8a01ec1df0bae02fa002c16b007e2b6c175857f007a01d4008800901620cec005894900c218b43158679004618bc1ee8065022604841b180a7039230140f788b310720014278849307761c8a002c7a10de6001438b8af5099d018601f807500220e8c1b940579192125a02ac36306c20a4a01fc16b007600fa024c78700ed00fe01e800b00ea07b42bc802f0022003e0078948807b00fc01e837906ea1cf201fc06f15b615fc20282eb0c5a021422387a306a900f600586bb069e0024562834d00de01d400880b9005e07b417c855b0af2075c311861f025e02c419d80a1009600f422285110f4635ca01ec94917b600f446b81af02da054201ec4610309004612e8adb00220c3c48681cb00fe04fa008c009001600443818075026a072c41283190112322c0118113007a02fc416841d0aa100f621784290aa1004612e8adb001622bc14080a9027e023408e8011004600f40eb82e10add00f61f1862917362092011c2370911004631183e3104a108420f84988013002c004847901ba22bc01183710022088c1f1882508021812011c47900de1ac42038507179e13bc5fb81d7010a0be43828c94802311e445780231292002400584ff09da102401781ed0af2003e001805911ad002e13182ff001e002423c81c900162b6c093806110aa142428380111292276c0e0400b801e0bfc131800b007a0afc160803f018201240d48bcf15390126007800b04c60bfc23c8709007a0b0415f803f018214ac152814101160e9424b403f807a0afc007803f04c60bfc23c870901ba0d6c14980491a46125423c850710ce125a024c4ff04a900fe00780a505fd00f617f800f04c611e4384860303ea1cfa00ec3390155003e01d8037016204ac01f800f14020bfc09587430966029c09d81c90bda15c469d8b37036a0fdc0cd819503260a6c0d683bf007a1254278801d140d00f66918049014200f42d24049986202f417b403d9196066417b401d940a27f40d889af0a461c5c613400f82561d0c0018055135e0bfc245807b0256127405380b103920afc59b80eb003a003c28880fb0bd2041401e81710a461bda01ec03d1479003e1318049001d00f617f82bf04c6049403e8a39147604f405b8cdf00ad007617f8263003a04d4092803d01a101560958003007e1d0c4dc806b039202444bf84af060900fe09581c9016202bc3be879f140e048c09d8c6305fe04ec2c2812b039227f40d8852300aa1c0c03a803f021a26ba01fc1931326161417f826f014628140cf886f007d02be2c282ff02561d0c05881c90e7a209c39c82a7058626bc2e489930006053c25980a7140e27f431f81b10a46060417e805500ea028c502819f0562072c33b81da81470b7438840558c7e098c6cd8aa7140a01546ae409f8b02235204cc10f0721023e15881bd023603cc00a408584560484229829280df0d2c1cc403f84d22e0201ec62b0c4e07542268942804f01d4051402380ee142401180b903f1008e284803d0e9e008a008c26301ba11e445783f1024e2b6c1de8085179d000e38b826f0e8600ec0e482ff14061c9c01f80271ade281c20a848b0006371c05280b10022281410480698e4e21b443588b700de1e12013c03f0f3e009a01fc03b0392280c39382ff0e2e27240478993055200fc35c807b1402063c2ae8069061202643a280f900e21d7c2348082807f272404789930552280c0bd82510076072439382ff0e2e09bc3a18d6f082a3344001810b1b8e0cec05280b1007e00742b980ab00ea0494017809f077e145428885a903ae04a431381d5002d02ae0ef82b109ba0782047c9c904a20bfc01d81c90e2e09bc3a181e51ade281c20a80ab006a2814319803f016202d4052808f040100fe5028cd1140e35bc501826d0c661c9c3c2893d156600fc45940ab8bf600742b9804e814b13fc30184790192034c461808a81270f1c07682f680b31e7c1e740539b8e07240d5820c806f25243ca80a502d6014c1d981e3062a00da029c16b019a07cc02982511581014e3ca81e302d6062401d81c90e561e540f180b1039e18bc074816b063e0334029809300b226fc4d889bd1372176c4584059819a0c7c0b580e9012600ec0e4872b0f2a078c05881cf0c5e014c0578059143628644fc81a31ad6265202cc0530156172455185db00b20b2c50340af863e0aea055c8b11b95024e51389fb012626ca052c9491c1601441808da480a30e743ca8107019e371c02889b304a60624049c093064e28ac0298a2d0f2a068c6b58996812700ec639405180a200ec06780b1064e0724029846d012625bc4c1898502ee03c4129855f0c6208640734093819e02c42368053064e1e5425a8a1b136228641298d6b132a17740d14087958e1f5426580c4810b1ebc0eb808b0c52036420382928107157404387b680f3102c314405d8ae617b434f8cb700ba321c5dd8c2316421894468862d10022ca4633819680df) (ReplayFast.packedGroup 6 0xa9c165833d0ad21122002ca111c16000c6e3803b006e04ac3d1839d03921aec39e8977150e26c419e82a7000220541cb4003801e002401b80030f4635ac007826f000a0bfc0098009006e003c0018b030b92002c67a80050d7602c40038a39133e11cc0068be502de01c4529400d807607240048007053200dc007800316061d0c002800b0d7617dc0b0842b0019001e0588009006e003c00182ff1606172438b803b0392001400586bb000e11a42398a3b1332341c0418c9d146e17dc51e82b700d1001e0048037001e000c58185c90e2e00ec0e4800b0d76094467a8005000e2f943e9886d0036327420940078162002401b800f00062c0c2e487170e8600ec0e4800b0d76094467a80050bee058422480070f6a148c2b28a3a801f382c1ce8e10801b33d42248277093a0132004c00b05fe003408b80090c5e003c2f680db077e15c4015819b0272065a007c009000a05bc01b40098016045c006800912d20b3469d4009801e02c400282ff0966058401d81c902d600dc08b800d00161aec00885c902f2005400480170322263200bc039001100563958781056e035453489bf14ae11cc2af80708013383c5ed80b10e56094400a876301be00b45968a3b133228f40048328802b09445ed872b090622d44598861101a2294010874709e2368c16f80c7076226845bd849a8023002c08b800d0e7e2c0c166400f85fe12cc0b5803b000a11e427f8603014a38b407180e10cda14bc2bd83a1003e07c2006c80702b617d439c800d05fe002c01a85f5000a1aec3be803b096607246028161002a07bc45a8817002215c40278025015a18d41d3805f02e2003a008c77d001600ec0e4800505fe12cc0b08c05002a07bc4598873114a02c400689490d762f6c0b780cb0e9213c417e80170ab61c140888d2303fe27f417c833b038e004430989bc802f1df4005803b0392001417f84b302c2301400a81ef11662294006894902de2f6c3a482fd0bea005c3838075037e061c0ec838c802f1df4005803b0392001417f84b302c2301400a81ef11662294006894902de2f6c3a482fd019613c445a8845102e02c401a85f50d7612542498d2313fa11cc2918019160e005c1d0893700620a5a00cc06500c607c41c683cd02e2129401f80b3111d005e2fa801700ce024a00bc0b90076002c1b882f4802b0014014400f807e09444d7400d82d60bfa004c08710b900161728c15000a002403a81bd08f20ac40798015021e00f4047816b0aa2154c3d1800d104a10a420e882c801b06f415880f3003900260048005001622bc0118017017200bc0f6806d012a15e430f823705e600340b585110622060c007400d915e008c00b800d03d9005e011800515b615fc17880170c560e8c00c864b1a4100660118adb05e215fc00b862b0746097402b401780462b6c17382f104ba002433c8005001618bc00c864b085e196c3d78233009636dc0fe8027006602d43d18099002d00ce4a484f10d76029c01d80b503920f4c5594027800a008c56d82f10032192c021401995b6097400c88c90929006601182f1000a0062011c009000a009c011861905ee080c2eb8493077620c2011c0050012009c56d8033008a125c1dd8023009501160028009004e00cc56d804384ba2322019c0050012009c56d825d0016011c1cd80fd01fe03dc17b81dd00620a4c01982490ab201063d18e0a807f0a5411e89fc8067045458180588063114c2238550804f02e45c981ec80471c1405c83a317210066022864b026d0026004801901721c1400287c303ae01d4011862515060ffc1104023803202e401383a1000a1f0c03a80230925009e004861b004e006405c825d0e0a002c48c818d006e1d0c02c809c804f002400c80b904ba00143e181d700ea2b142888b030f46124c24a88c911822a0c36e860c803300143e1807515b6049442a801905ea008c013849310ce05ac26e80310f463312018c383070e1cf2011c00903ae144200cc009000a1f0c03a8adb03ae02ec036804b07aa00143e1812515b600360368110801300143e18009001a2b6c03682fa801b003400287c300ea1c1405c8a930c59003600480050c960034025801904060bcc67482f680331f0c59d8627104a2fd45fb87050afe01b40ff400980320024006c42f084218a2004c0050032192c3e1807500122b145fb82f3167602e43d7800c803300143e180750929002600287c300ea012c00481ed0b6a0424006c8c1092d0026002804b0306002c38285790ae630cc01d800e800b002c00282ed05de046456d8009011601b409280bb001a008c08880190092196c28d831b00f10066005800d003200ec18d4019801a002c00282ef05da2b6c0048075011601b405d8119004600644a481250af2215402a81c1039100663d786290032102c2ef84210931006618d844b1585003600282ed001204942bc855b15b6022c058807510aa02ec03682ef05c60cec00586bb158a01bc1a7890d162a003400c85630f5e08d40208629012e126200cc1c91b6e252446b81510023094423983f30e021e0440d863b1309003656281c91b6e02c419d86790d22010c0a888d70ed211cc08f4009800a0bb456d82ef115e160423c81db008e07140048ac5001a0f740198676801b22bc0048479000a076c176806f01ea016c2c08adb05de2b3c04d84430aa1)) (q (ReplayFast.packedGroup 2 0x12cc0038003001226fc52b871b034e055a004ce0b0102001c7058003001226344ce812d0076014402940099c16000c00480510012000c6e38949122a26d470680048013001c4dc8003006e1d0c5ed803b00a5001e00089691c15000600280411c1e00ec0e480031b8e00dc000881504a6382c095873d0d76) (ReplayFast.packedGroup 1 0x398e0b073a00047058bcd0006001401d803703920adc3c08a7c80070004705815b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1866923 : (runProg 6 (evenMask 217) (s1866923,get4 s1866923 0) p1866923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h32 h44 h61 h76 h100 h107 h112 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1866923 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3524,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u70 Z1102 70),(R Z4095 u32 32),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1886,(R Z2696 u100 100)⟩,⟨⟨(R u65 Z402 65),Z3828,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1307,(R u121 Z2109 121),Z2814⟩,⟨⟨(R u70 Z679 70),(R Z3944 u76 76),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1487,(R u112 Z2357 112),(R (R u57 Z2929 57) u61 61)⟩,⟨⟨Z924,(R Z4026 u76 76),Z924,Z924⟩,Z1621,(R u121 Z2532 121),Z3266⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3593,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u71 Z1148 71),(R Z4112 u100 100),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1940 70),Z2742⟩,⟨⟨Z454,Z3868,Z454,Z454⟩,(R Z1372 u123 123),(R u44 Z2179 44),Z2844⟩,⟨⟨(R u71 Z732 71),Z3965,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1518,Z2382,(R u57 Z3001 57)⟩,⟨⟨Z951,Z4043,Z951,Z951⟩,(R u65 Z1670 65),Z2586,Z3308⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3696,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1198,(R Z4130 u107 107),Z1198,Z1198⟩,Z1979,Z2765⟩,⟨⟨(R u44 Z542 44),Z3902,(R u44 Z542 44),(R u44 Z542 44)⟩,Z1408,Z2276,Z2871⟩,⟨⟨(R u65 Z834 65),Z3984,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1550,(R u112 Z2464 112),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z1001,Z4060,Z1001,Z1001⟩,Z1736,(R Z2642 u123 123),Z3372⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3778,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u121 Z1252 121),Z4154,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z2040,Z2791⟩,⟨⟨(R Z627 u69 69),Z3922,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1456,Z2315,Z2902⟩,⟨⟨Z882,Z4005,Z882,Z882⟩,Z1575,(R u57 Z2496 57),Z3231⟩,⟨⟨(R Z1051 u69 69),(R Z4077 u32 32),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1797 u100 100) u107 107),Z2663,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3563,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1116 7),(R Z4099 u32 32),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1895,Z2704⟩,⟨⟨(R u65 Z411 65),Z3835,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1319 u122 122),(R u44 Z2128 44),Z2823⟩,⟨⟨(R u7 Z703 7),Z3949,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1499,Z2361,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z929,(R Z4030 u76 76),Z929,Z929⟩,Z1630,Z2562,(R u112 Z3293 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3611,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u71 Z1155 71),Z4117,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1947 70),(R Z2750 u125 125)⟩,⟨⟨(R Z469 u76 76),Z3876,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1377,(R u44 Z2226 44),Z2849⟩,⟨⟨(R Z786 u76 76),Z3970,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1523,Z2399,(R u57 Z3011 57)⟩,⟨⟨Z964,Z4047,Z964,Z964⟩,(R u65 Z1681 65),(R Z2592 u122 122),Z3317⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3730,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1212,Z4135,Z1212,Z1212⟩,(R u71 Z1997 71),Z2771⟩,⟨⟨Z596,Z3906,Z596,Z596⟩,Z1416,Z2283,Z2883⟩,⟨⟨Z847,(R Z3989 u32 32),Z847,Z847⟩,Z1561,(R u112 Z2471 112),(R Z3180 u61 61)⟩,⟨⟨Z1013,(R Z4064 u32 32),Z1013,Z1013⟩,Z1744,Z2647,Z3378⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3786,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u121 Z1260 121),Z4158,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z2064,Z2796⟩,⟨⟨(R u6 Z650 6),Z3928,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1462,(R Z2325 u125 125),Z2909⟩,⟨⟨Z892,Z4010,Z892,Z892⟩,Z1581,(R u57 Z2503 57),(R Z3237 u61 61)⟩,⟨⟨(R u6 Z1063 6),Z4081,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1812,Z2667,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1124 7),(R (R Z4103 u100 100) u107 107),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1915 6),(R Z2721 u61 61)⟩,⟨⟨Z424,Z3854,Z424,Z424⟩,Z1344,Z2161,Z2835⟩,⟨⟨(R u71 Z717 71),(R Z3954 u32 32),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1509,(R u112 Z2366 112),(R u57 Z2950 57)⟩,⟨⟨Z937,Z4034,Z937,Z937⟩,Z1637,Z2567,(R u112 Z3300 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3644,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1170,Z4121,Z1170,Z1170⟩,Z1952,Z2754⟩,⟨⟨Z480,Z3881,Z480,Z480⟩,Z1384,(R u44 Z2233 44),Z2855⟩,⟨⟨(R u1 Z811 1),Z3974,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1529,(R u112 Z2411 112),(R u57 Z3015 57)⟩,⟨⟨Z975,(R Z4051 u100 100),Z975,Z975⟩,Z1693,Z2615,Z3321⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3746,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u57 Z1220 57),Z4139,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u71 Z2003 71),Z2782⟩,⟨⟨Z610,Z3912,Z610,Z610⟩,Z1430,(R Z2299 u61 61),Z2887⟩,⟨⟨Z863,Z3993,Z863,Z863⟩,Z1565,(R u112 (R Z2483 u108 108) 112),Z3204⟩,⟨⟨Z1034,Z4068,Z1034,Z1034⟩,Z1749,Z2653,Z3385⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3801,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1274,Z4162,Z1274,Z1274⟩,(R u57 Z2074 57),Z2802⟩,⟨⟨(R u70 Z664 70),Z3933,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1471,Z2329,(R u57 Z2916 57)⟩,⟨⟨Z898,(R Z4017 u76 76),Z898,Z898⟩,Z1585,(R u121 Z2516 121),Z3257⟩,⟨⟨Z1079,Z4086,Z1079,Z1079⟩,Z1863,Z2678,Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3577,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1139 71),(R Z4108 u100 100),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1925 6),Z2730⟩,⟨⟨Z437,Z3861,Z437,Z437⟩,Z1350,(R Z2168 u122 122),Z2839⟩,⟨⟨(R u71 Z726 71),Z3958,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1513,(R u112 Z2371 112),(R u57 Z2954 57)⟩,⟨⟨Z947,(R Z4038 u107 107),Z947,Z947⟩,(R u1 Z1650 1),Z2573,(R u112 Z3304 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3675,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1190,(R Z4126 u107 107),Z1190,Z1190⟩,(R u7 Z1974 7),Z2758⟩,⟨⟨Z512,Z3886,Z512,Z512⟩,Z1391,(R u44 Z2243 44),Z2859⟩,⟨⟨(R u65 Z826 65),(R Z3979 u76 76),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1533,Z2422,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z981,Z4056,Z981,Z981⟩,Z1715,Z2624,Z3335⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3765,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u57 Z1229 57),Z4150,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z2017,Z2786⟩,⟨⟨Z618,(R Z3916 u100 100),Z618,Z618⟩,(R Z1451 u61 61),Z2306,Z2892⟩,⟨⟨Z875,Z3998,Z875,Z875⟩,Z1570,(R u112 (R Z2487 u108 108) 112),(R Z3208 u125 125)⟩,⟨⟨Z1041,Z4073,Z1041,Z1041⟩,Z1768,Z2658,Z3413⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3816,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1294,Z4166,Z1294,Z1294⟩,(R u121 Z2096 121),Z2806⟩,⟨⟨(R u70 Z673 70),Z3938,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1479 u125 125),Z2346,(R u57 Z2922 57)⟩,⟨⟨Z905,(R Z4021 u76 76),Z905,Z905⟩,Z1617,(R u121 Z2525 121),(R Z3261 u125 125)⟩,⟨⟨(R u70 Z1093 70),(R (R Z4090 u32 32) u100 100),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1879,Z2686,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3534,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u70 Z1103 70),(R Z4096 u32 32),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1889,(R Z2697 u100 100)⟩,⟨⟨(R u65 Z403 65),Z3829,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1312,Z2117,Z2815⟩,⟨⟨Z682,Z3945,Z682,Z682⟩,Z1488,(R u112 Z2358 112),(R u121 Z2942 121)⟩,⟨⟨Z925,(R Z4027 u76 76),Z925,Z925⟩,Z1625,Z2537,Z3269⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3595,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u71 Z1150 71),(R Z4113 u107 107),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1941 70),Z2745⟩,⟨⟨Z457,Z3873,Z457,Z457⟩,(R Z1373 u123 123),Z2183,Z2845⟩,⟨⟨Z735,Z3966,Z735,Z735⟩,Z1519,Z2394,(R u57 Z3002 57)⟩,⟨⟨Z952,Z4044,Z952,Z952⟩,(R u65 Z1673 65),(R Z2588 u122 122),(R u112 Z3309 112)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3716,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1200,(R Z4131 u107 107),Z1200,Z1200⟩,(R u71 Z1988 71),Z2767⟩,⟨⟨(R u44 Z543 44),(R Z3903 u76 76),(R u44 Z543 44),(R u44 Z543 44)⟩,Z1410,Z2278,Z2875⟩,⟨⟨(R u65 Z835 65),Z3985,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1552,(R u112 Z2465 112),Z3158⟩,⟨⟨Z1002,Z4061,Z1002,Z1002⟩,(R Z1741 u100 100),(R Z2644 u123 123),Z3373⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3780,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u121 Z1255 121),Z4155,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u112 Z2045 112),Z2792⟩,⟨⟨(R Z628 u69 69),Z3925,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1457,Z2317,Z2904⟩,⟨⟨Z884,Z4007,Z884,Z884⟩,Z1576,(R u57 Z2497 57),(R Z3232 u61 61)⟩,⟨⟨(R Z1053 u69 69),(R Z4078 u100 100),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1800,Z2664,Z3483⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1118 7),(R Z4100 u32 32),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1900 u69 69),Z2707⟩,⟨⟨(R u65 Z412 65),Z3837,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1320 u122 122),(R u44 Z2130 44),Z2824⟩,⟨⟨(R u7 Z704 7),Z3950,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1500,Z2362,(R u57 Z2947 57)⟩,⟨⟨Z931,(R Z4031 u76 76),Z931,Z931⟩,Z1634,Z2563,Z3295⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3613,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u71 Z1156 71),Z4118,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1949 70),(R Z2751 u125 125)⟩,⟨⟨(R Z471 u76 76),Z3877,(R Z471 u76 76),(R Z471 u76 76)⟩,Z1378,(R u44 Z2227 44),Z2850⟩,⟨⟨(R u1 Z795 1),Z3971,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1525,Z2401,(R u57 Z3012 57)⟩,⟨⟨Z966,Z4048,Z966,Z966⟩,(R u65 Z1684 65),(R Z2593 u122 122),Z3318⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3733,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1214,Z4136,Z1214,Z1214⟩,(R u71 Z1999 71),Z2776⟩,⟨⟨Z599,Z3908,Z599,Z599⟩,Z1419,Z2287,Z2884⟩,⟨⟨Z854,(R Z3990 u32 32),Z854,Z854⟩,Z1562,(R u112 Z2475 112),(R Z3181 u61 61)⟩,⟨⟨Z1022,(R Z4065 u100 100),Z1022,Z1022⟩,(R Z1745 u100 100),Z2648,Z3380⟩⟩,⟨⟨⟨Z315,Z3787,Z315,Z315⟩,⟨(R u121 Z1261 121),Z4159,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u57 Z2067 57),Z2797⟩,⟨⟨(R u6 Z651 6),Z3930,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1465,(R Z2326 u125 125),Z2910⟩,⟨⟨Z894,Z4011,Z894,Z894⟩,Z1582,(R u57 Z2505 57),Z3245⟩,⟨⟨(R u6 Z1067 6),Z4083,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1822,Z2674,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1126 7),(R Z4104 u100 100),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1918 6),(R Z2722 u61 61)⟩,⟨⟨Z427,Z3858,Z427,Z427⟩,Z1345,(R (R Z2164 u108 108) u122 122),Z2836⟩,⟨⟨(R u71 Z720 71),(R Z3955 u100 100),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1510,(R u112 Z2367 112),(R u57 Z2951 57)⟩,⟨⟨Z939,(R Z4035 u32 32),Z939,Z939⟩,Z1638,Z2568,Z3301⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3658,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1176,Z4122,Z1176,Z1176⟩,(R u7 Z1965 7),Z2755⟩,⟨⟨Z484,Z3882,Z484,Z484⟩,Z1385,(R u44 Z2237 44),Z2856⟩,⟨⟨Z814,Z3975,Z814,Z814⟩,Z1530,(R u112 Z2412 112),Z3052⟩,⟨⟨Z976,Z4052,Z976,Z976⟩,Z1705,Z2616,Z3328⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3756,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u57 Z1223 57),Z4147,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z2004 71),Z2783⟩,⟨⟨Z612,(R Z3913 u32 32),Z612,Z612⟩,Z1433,(R Z2302 u61 61),Z2888⟩,⟨⟨Z868,(R Z3995 u107 107),Z868,Z868⟩,Z1566,(R u112 (R Z2484 u108 108) 112),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z1035,Z4070,Z1035,Z1035⟩,Z1751,Z2654,Z3386⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3803,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1291,Z4163,Z1291,Z1291⟩,(R u57 Z2076 57),Z2803⟩,⟨⟨(R u70 Z667 70),Z3934,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1476 u125 125),Z2335,(R u57 Z2917 57)⟩,⟨⟨Z900,(R Z4018 u76 76),Z900,Z900⟩,Z1586,(R u121 Z2519 121),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u70 Z1086 70),Z4087,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1866,Z2680,Z3510⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3579,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u71 Z1142 71),(R Z4109 u100 100),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1926,Z2736⟩,⟨⟨Z440,Z3862,Z440,Z440⟩,Z1353,(R (R Z2169 u108 108) u122 122),Z2840⟩,⟨⟨(R u71 Z727 71),(R Z3959 u107 107),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1514,Z2372,(R u57 Z2955 57)⟩,⟨⟨Z948,Z4039,Z948,Z948⟩,(R u1 Z1655 1),Z2579,Z3305⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3684,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1191,(R Z4127 u107 107),Z1191,Z1191⟩,(R u7 Z1976 7),Z2760⟩,⟨⟨(R (R Z522 u76 76) u107 107),Z3896,(R (R Z522 u76 76) u107 107),(R (R Z522 u76 76) u107 107)⟩,Z1402,(R (R u44 Z2244 44) u48 48),Z2860⟩,⟨⟨(R u65 Z828 65),(R Z3980 u76 76),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1534,Z2424,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z992,Z4057,Z992,Z992⟩,Z1724,Z2627,Z3337⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3767,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u121 Z1246 121),Z4151,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z2023,Z2787⟩,⟨⟨Z619,Z3918,Z619,Z619⟩,(R Z1453 u61 61),Z2309,Z2897⟩,⟨⟨Z876,Z4001,Z876,Z876⟩,Z1571,Z2488,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z1043,Z4074,Z1043,Z1043⟩,Z1784,Z2659,Z3417⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3823,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1297,Z4167,Z1297,Z1297⟩,(R u121 Z2098 121),Z2807⟩,⟨⟨(R u70 Z674 70),Z3941,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1480 u125 125),Z2348,(R u57 Z2926 57)⟩,⟨⟨Z907,(R (R Z4022 u76 76) u107 107),Z907,Z907⟩,Z1618,(R u121 Z2528 121),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u70 Z1095 70),(R Z4091 u32 32),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1880,Z2688,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3545,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1105,(R Z4097 u32 32),Z1105,Z1105⟩,Z1890,(R Z2698 u100 100)⟩,⟨⟨(R u65 Z405 65),Z3830,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1317 u122 122),Z2124,Z2817⟩,⟨⟨(R u7 Z700 7),Z3946,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1490,(R u112 Z2359 112),(R u121 Z2943 121)⟩,⟨⟨Z926,(R Z4028 u76 76),Z926,Z926⟩,Z1626,Z2541,Z3275⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3596,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u71 Z1152 71),Z4114,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1944 70),(R Z2747 u125 125)⟩,⟨⟨Z466,Z3874,Z466,Z466⟩,(R Z1374 u123 123),Z2196,Z2846⟩,⟨⟨(R u112 Z775 112),Z3967,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1520,Z2396,(R u57 Z3003 57)⟩,⟨⟨Z953,Z4045,Z953,Z953⟩,(R u65 Z1676 65),(R Z2589 u122 122),(R u112 Z3310 112)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3719,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1204,Z4133,Z1204,Z1204⟩,(R u71 Z1993 71),Z2768⟩,⟨⟨Z580,(R Z3904 u76 76),Z580,Z580⟩,Z1412,Z2280,Z2880⟩,⟨⟨Z840,Z3986,Z840,Z840⟩,Z1553,(R u112 Z2469 112),Z3173⟩,⟨⟨Z1003,Z4062,Z1003,Z1003⟩,(R Z1742 u100 100),(R Z2645 u123 123),Z3375⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3783,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u121 Z1257 121),Z4156,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u112 Z2051 112),Z2793⟩,⟨⟨(R u6 Z638 6),Z3926,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1459,Z2320,Z2906⟩,⟨⟨Z886,Z4008,Z886,Z886⟩,Z1578,(R u57 Z2499 57),(R Z3233 u61 61)⟩,⟨⟨(R Z1055 u69 69),Z4079,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u44 Z1804 44),Z2665,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1120 7),(R Z4101 u32 32),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1901 u69 69),Z2713⟩,⟨⟨Z417,Z3839,Z417,Z417⟩,(R Z1321 u122 122),Z2148,Z2833⟩,⟨⟨(R u7 Z706 7),Z3952,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1505 u32 32),Z2363,(R u57 Z2948 57)⟩,⟨⟨Z933,Z4032,Z933,Z933⟩,Z1635,Z2564,(R u112 Z3296 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3620,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1158,Z4119,Z1158,Z1158⟩,(R u70 Z1950 70),(R Z2752 u125 125)⟩,⟨⟨(R Z473 u76 76),Z3879,(R Z473 u76 76),(R Z473 u76 76)⟩,Z1379,(R u44 Z2231 44),Z2853⟩,⟨⟨(R u1 Z798 1),Z3972,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1526,(R Z2404 u48 48),(R u57 Z3013 57)⟩,⟨⟨Z973,Z4049,Z973,Z973⟩,(R u65 Z1685 65),Z2594,Z3319⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3735,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1215,Z4137,Z1215,Z1215⟩,(R u71 Z2000 71),Z2780⟩,⟨⟨(R Z602 u5 5),Z3909,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1422 u76 76),Z2289,Z2885⟩,⟨⟨Z856,(R Z3991 u100 100),Z856,Z856⟩,Z1563,(R u112 Z2476 112),(R Z3183 u61 61)⟩,⟨⟨(R Z1027 u5 5),Z4066,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1746,Z2650,Z3382⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3789,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1263,Z4160,Z1263,Z1263⟩,(R u57 Z2070 57),Z2800⟩,⟨⟨(R u6 Z653 6),Z3931,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1466,(R Z2327 u125 125),Z2911⟩,⟨⟨Z895,(R Z4015 u76 76),Z895,Z895⟩,Z1583,(R u57 Z2506 57),Z3246⟩,⟨⟨(R u6 Z1071 6),Z4084,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1852,Z2675,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3574,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1127 7),(R Z4106 u100 100),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1920 6),(R Z2726 u61 61)⟩,⟨⟨Z431,Z3859,Z431,Z431⟩,Z1346,(R (R Z2166 u108 108) u122 122),Z2837⟩,⟨⟨(R u71 Z721 71),(R Z3956 u100 100),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1511,(R u112 Z2368 112),(R u57 Z2952 57)⟩,⟨⟨Z942,(R Z4036 u100 100),Z942,Z942⟩,Z1639,Z2570,(R u112 Z3302 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3663,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1184 u32 32),(R Z4123 u107 107),(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u7 Z1967 7),Z2756⟩,⟨⟨Z490,Z3883,Z490,Z490⟩,Z1389,(R u44 Z2238 44),Z2857⟩,⟨⟨(R u65 Z821 65),Z3976,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1531,(R u112 Z2416 112),Z3074⟩,⟨⟨Z977,(R Z4053 u107 107),Z977,Z977⟩,Z1707,Z2618,Z3331⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3757,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u57 Z1225 57),Z4148,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z2005,Z2784⟩,⟨⟨Z613,(R Z3914 u32 32),Z613,Z613⟩,Z1440,Z2303,Z2890⟩,⟨⟨Z872,(R Z3996 u107 107),Z872,Z872⟩,Z1567,(R u112 Z2485 112),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z1037,Z4071,Z1037,Z1037⟩,Z1752,Z2656,Z3388⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3805,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1292,Z4164,Z1292,Z1292⟩,(R u57 Z2081 57),Z2804⟩,⟨⟨(R u70 Z668 70),Z3935,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1477 u125 125),Z2337,(R u57 Z2918 57)⟩,⟨⟨Z902,(R (R Z4019 u32 32) u76 76),Z902,Z902⟩,Z1614,(R u121 Z2522 121),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u70 Z1089 70),Z4088,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1874 u5 5),Z2682,Z3512⟩⟩⟩,⟨⟨⟨⟨Z35,Z3589,Z35,Z35⟩,⟨(R u71 Z1144 71),(R Z4110 u100 100),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1935 70),Z2738⟩,⟨⟨Z443,Z3864,Z443,Z443⟩,(R Z1370 u123 123),(R u44 Z2171 44),Z2841⟩,⟨⟨(R u71 Z729 71),(R Z3960 u107 107),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1516,Z2374,(R u57 Z2956 57)⟩,⟨⟨Z949,Z4041,Z949,Z949⟩,(R u1 Z1656 1),Z2580,(R u112 Z3306 112)⟩⟩,⟨⟨⟨Z161,Z3689,Z161,Z161⟩,⟨Z1194,(R Z4128 u107 107),Z1194,Z1194⟩,(R u7 Z1977 7),Z2761⟩,⟨⟨(R (R Z524 u76 76) u107 107),Z3897,(R (R Z524 u76 76) u107 107),(R (R Z524 u76 76) u107 107)⟩,Z1403,(R (R u44 Z2248 44) u48 48),Z2862⟩,⟨⟨(R u65 Z830 65),Z3981,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1547,(R Z2434 u107 107),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z998,Z4058,Z998,Z998⟩,Z1725,Z2630,Z3339⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3775,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u121 Z1249 121),Z4152,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R Z2033 u48 48),Z2788⟩,⟨⟨Z622,(R Z3919 u107 107),Z622,Z622⟩,(R Z1454 u61 61),Z2311,Z2898⟩,⟨⟨Z878,Z4002,Z878,Z878⟩,Z1572,(R u57 Z2490 57),Z3211⟩,⟨⟨Z1045,Z4075,Z1045,Z1045⟩,(R (R Z1794 u100 100) u107 107),Z2660,Z3441⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3826,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1298,(R u121 Z2100 121),Z2808⟩,⟨⟨(R u70 Z676 70),Z3942,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1481,(R Z2351 u48 48),(R u57 Z2927 57)⟩,⟨⟨Z913,(R Z4023 u76 76),Z913,Z913⟩,Z1619,(R u121 Z2529 121),Z3264⟩,⟨⟨(R u70 Z1099 70),(R (R Z4092 u32 32) u107 107),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1883,Z2691,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3546,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u7 Z1113 7),(R Z4098 u32 32),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1892,Z2700⟩,⟨⟨(R u65 Z409 65),Z3833,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1318 u122 122),Z2126,Z2819⟩,⟨⟨(R u7 Z701 7),Z3948,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1491,Z2360,(R u121 Z2944 121)⟩,⟨⟨Z928,(R Z4029 u76 76),Z928,Z928⟩,Z1629,Z2548,Z3291⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3598,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u71 Z1153 71),Z4116,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1946 70),(R Z2748 u125 125)⟩,⟨⟨(R Z468 u76 76),Z3875,(R Z468 u76 76),(R Z468 u76 76)⟩,Z1375,(R u44 Z2225 44),Z2847⟩,⟨⟨(R u112 Z781 112),Z3968,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1522,Z2398,(R u57 Z3010 57)⟩,⟨⟨Z962,Z4046,Z962,Z962⟩,(R u65 Z1679 65),(R Z2591 u122 122),Z3312⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3725,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1207,Z4134,Z1207,Z1207⟩,(R u71 Z1994 71),Z2770⟩,⟨⟨Z590,Z3905,Z590,Z590⟩,Z1414,Z2281,Z2881⟩,⟨⟨Z845,Z3988,Z845,Z845⟩,(R Z1555 u32 32),(R u112 Z2470 112),(R Z3179 u61 61)⟩,⟨⟨Z1004,Z4063,Z1004,Z1004⟩,(R Z1743 u100 100),(R Z2646 u123 123),Z3376⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3784,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u121 Z1258 121),Z4157,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R Z2060 u100 100),Z2794⟩,⟨⟨(R u6 Z642 6),Z3927,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1460,(R Z2323 u125 125),Z2907⟩,⟨⟨Z889,Z4009,Z889,Z889⟩,Z1579,(R u57 Z2502 57),(R Z3234 u61 61)⟩,⟨⟨(R Z1056 u69 69),(R Z4080 u107 107),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u44 Z1810 44),Z2666,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3568,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1122 7),(R Z4102 u100 100),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1905,Z2719⟩,⟨⟨Z421,Z3841,Z421,Z421⟩,Z1322,Z2152,Z2834⟩,⟨⟨(R u71 Z714 71),(R Z3953 u32 32),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1508,Z2365,(R u57 Z2949 57)⟩,⟨⟨Z935,Z4033,Z935,Z935⟩,Z1636,Z2565,Z3297⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3633,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1163,Z4120,Z1163,Z1163⟩,(R u70 Z1951 70),Z2753⟩,⟨⟨Z477,Z3880,Z477,Z477⟩,Z1383,(R u44 Z2232 44),Z2854⟩,⟨⟨(R u1 Z804 1),Z3973,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1528,(R u112 Z2410 112),(R u57 Z3014 57)⟩,⟨⟨Z974,(R Z4050 u32 32),Z974,Z974⟩,Z1687,Z2610,Z3320⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3739,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1216,Z4138,Z1216,Z1216⟩,(R u71 Z2002 71),Z2781⟩,⟨⟨Z609,Z3910,Z609,Z609⟩,Z1428,(R Z2297 u61 61),Z2886⟩,⟨⟨Z860,(R Z3992 u100 100),Z860,Z860⟩,Z1564,(R u112 (R Z2482 u108 108) 112),Z3199⟩,⟨⟨Z1032,(R Z4067 u107 107),Z1032,Z1032⟩,Z1747,Z2651,Z3384⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3792,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1269,Z4161,Z1269,Z1269⟩,(R u57 Z2072 57),Z2801⟩,⟨⟨(R u70 Z661 70),Z3932,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1468,(R Z2328 u125 125),(R u57 Z2914 57)⟩,⟨⟨Z897,(R Z4016 u76 76),Z897,Z897⟩,Z1584,Z2511,Z3247⟩,⟨⟨(R u6 Z1074 6),Z4085,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1857,Z2677,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3575,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1129 7),(R Z4107 u100 100),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1923 6),Z2729⟩,⟨⟨Z433,Z3860,Z433,Z433⟩,Z1348,(R (R Z2167 u108 108) u122 122),Z2838⟩,⟨⟨(R u71 Z723 71),Z3957,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1512,(R u112 Z2369 112),(R u57 Z2953 57)⟩,⟨⟨Z945,Z4037,Z945,Z945⟩,(R u1 Z1644 1),Z2571,Z3303⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3665,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1187 u32 32),(R Z4125 u107 107),(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u7 Z1968 7),Z2757⟩,⟨⟨Z493,Z3884,Z493,Z493⟩,Z1390,(R u44 Z2239 44),Z2858⟩,⟨⟨(R u65 Z824 65),Z3978,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1532,(R u112 Z2418 112),Z3096⟩,⟨⟨Z979,Z4054,Z979,Z979⟩,Z1710,Z2619,Z3333⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3763,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u57 Z1226 57),Z4149,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z2011,Z2785⟩,⟨⟨Z616,(R Z3915 u100 100),Z616,Z616⟩,(R Z1450 u61 61),Z2304,Z2891⟩,⟨⟨Z873,Z3997,Z873,Z873⟩,Z1569,(R u112 (R Z2486 u108 108) 112),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z1039,Z4072,Z1039,Z1039⟩,Z1754,Z2657,Z3390⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3806,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1293,Z4165,Z1293,Z1293⟩,(R u57 Z2083 57),Z2805⟩,⟨⟨(R u70 Z670 70),Z3936,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1478 u125 125),Z2339,(R u57 Z2920 57)⟩,⟨⟨Z903,(R (R Z4020 u76 76) u100 100),Z903,Z903⟩,Z1616,(R u121 Z2523 121),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u70 Z1091 70),Z4089,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1875 u5 5),Z2684,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3591,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u71 Z1146 71),(R Z4111 u100 100),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1938 70),Z2739⟩,⟨⟨Z453,Z3866,Z453,Z453⟩,(R Z1371 u123 123),(R u44 Z2175 44),Z2843⟩,⟨⟨(R u71 Z730 71),Z3961,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1517,Z2380,(R u57 Z3000 57)⟩,⟨⟨Z950,Z4042,Z950,Z950⟩,(R u1 Z1659 1),Z2583,(R u112 Z3307 112)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3690,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1196,(R Z4129 u107 107),Z1196,Z1196⟩,(R u7 Z1978 7),Z2764⟩,⟨⟨(R (R Z525 u76 76) u107 107),Z3901,(R (R Z525 u76 76) u107 107),(R (R Z525 u76 76) u107 107)⟩,Z1405,(R (R u44 Z2249 44) u48 48),Z2863⟩,⟨⟨(R u65 Z832 65),Z3982,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1549,(R u112 Z2463 112),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z1000,Z4059,Z1000,Z1000⟩,Z1727,(R Z2641 u123 123),Z3341⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3776,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u121 Z1251 121),Z4153,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u112 Z2039 112),Z2790⟩,⟨⟨Z625,(R Z3920 u107 107),Z625,Z625⟩,Z1455,Z2313,Z2901⟩,⟨⟨Z880,Z4003,Z880,Z880⟩,Z1573,(R u57 Z2493 57),Z3220⟩,⟨⟨Z1048,Z4076,Z1048,Z1048⟩,(R (R Z1796 u100 100) u107 107),Z2662,Z3443⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3827,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1303,(R u121 Z2107 121),Z2811⟩,⟨⟨(R u70 Z677 70),(R Z3943 u76 76),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1486,(R u112 Z2356 112),(R u57 Z2928 57)⟩,⟨⟨Z916,(R Z4025 u76 76),Z916,Z916⟩,Z1620,(R u121 Z2531 121),Z3265⟩,⟨⟨(R u70 Z1100 70),(R Z4093 u32 32),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1884,(R Z2694 u100 100),Z3521⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1866923 ok1866923)
