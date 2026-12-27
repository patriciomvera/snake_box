import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s1831781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3375485) (lf 286739) (lf 286739)) (lf 16040452263) (lf 53331750395977) (lf 110620845065368920025317422)) (node (node (lf 18143619768341) (lf 126456051843126) (lf 18143619768341) (lf 18143619768341)) (lf 1384601) (lf 14967070875) (lf 1925307)) (node (node (lf 1318945) (lf 128658296356966) (lf 1318945) (lf 1318945)) (lf 1441187619047702576) (lf 9445746397716005191888) (lf 3490073)) (node (lf 1384489) (lf 128106595147973) (lf 132506789388489) (lf 3490121))) (node (node (node (lf 13691617436) (lf 100065759117336) (lf 13691617436) (lf 13691617436)) (lf 132503030833321) (lf 6107603027) (lf 13577312605488242360368)) (node (node (lf 87421711769747) (lf 116561118134336) (lf 87421711769747) (lf 87421711769747)) (lf 33539064504365) (lf 68725718556749) (lf 210014640521278)) (node (lf 6644097059) (lf 13624713411) (lf 59930162520101) (lf 3457321)) (node (lf 58827831877675) (lf 12175328513094859710530) (lf 13355938164705535475786) (lf 3490139))) (node (node (node (lf 84672462880915) (lf 105564391079976) (lf 84672462880915) (lf 84672462880915)) (lf 29140480991253) (lf 120960776315076) (lf 9445818464106941382832)) (node (node (lf 4093878293) (lf 131954818023496) (lf 4093878293) (lf 4093878293)) (lf 106115557138605) (lf 9298167940976811344028) (lf 3219847)) (node (lf 10773348923201055662114) (lf 117111747289283) (lf 56631493189671) (lf 3506485)) (node (lf 4094009381) (lf 13758980293) (lf 68726792429645) (lf 3457381))) (node (node (node (lf 117108525703317) (lf 1474612) (lf 117108525703317) (lf 117108525703317)) (lf 11437512784544503480342) (lf 14564270233) (lf 7852564565)) (node (node (lf 6375612447) (lf 2064508) (lf 6375612447) (lf 6375612447)) (lf 4362592287) (lf 53332555735073) (lf 3326221)) (node (lf 25841275035683) (lf 1468229558850871362) (lf 62129454243913) (lf 3375425)) (node (lf 3288719399) (lf 7449862223) (lf 9298226494919463764140) (lf 3408241)))) (node (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (lf 26941189365801) (lf 12396644407632502292552) (lf 131407411994831)) (node (node (lf 48930482233365) (lf 105565599039546) (lf 48930482233365) (lf 48930482233365)) (lf 34638710399003) (lf 53332555817037) (lf 68726792364093)) (node (node (lf 35736342732825) (lf 138554169589866) (lf 35736342732825) (lf 35736342732825)) (lf 12953575613) (lf 9445746396616225063072) (lf 3244315)) (node (lf 10920940892388331929636) (lf 119311039013061) (lf 16175145161) (lf 3178833))) (node (node (node (lf 148439304618014) (lf 116558433779736) (lf 148439304618014) (lf 148439304618014)) (lf 1080969475564880044) (lf 6107586579) (lf 132507192074449)) (node (node (lf 120407060603027) (lf 125357211287616) (lf 120407060603027) (lf 120407060603027)) (lf 68723570860061) (lf 123709890977949) (lf 17249050865)) (node (lf 11476983971) (lf 46734143692867) (lf 107598678058756990325784612) (lf 3195179)) (node (lf 10994736874783114616866) (lf 1053962173398221003) (lf 1941613) (lf 3318163))) (node (node (node (lf 46732801122323) (lf 119858042454056) (lf 46732801122323) (lf 46732801122323)) (lf 11363716796102272647188) (lf 990910679573102740) (lf 958547)) (node (node (lf 10537361557) (lf 123159530176596) (lf 10537361557) (lf 10537361557)) (lf 139100905971885) (lf 53332690034719) (lf 3350935)) (node (lf 125905692565667) (lf 125907840344261) (lf 131407277777095) (lf 3424567)) (node (lf 11879686315) (lf 15906480325) (lf 132507057873101) (lf 3424615))) (node (node (node (lf 954848893111279762) (lf 126455917625396) (lf 954848893111279762) (lf 954848893111279762)) (lf 12953510069) (lf 52233044189211) (lf 974951)) (node (node (lf 6375596055) (lf 128657491050586) (lf 6375596055) (lf 6375596055)) (lf 4228341807) (lf 12986944728738332016672) (lf 3260687)) (node (lf 56628003282983) (lf 113263121064130) (lf 62129454227497) (lf 3506497)) (node (lf 7449468971) (lf 14966989007) (lf 7584211047) (lf 3506545)))) (node (node (node (node (lf 11275534473) (lf 3383707) (lf 11275534473) (lf 11275534473)) (lf 35737416605737) (lf 132506252353743) (lf 1080995317913600174)) (node (node (lf 10805780629) (lf 119859250413626) (lf 10805780629) (lf 10805780629)) (lf 11584825526706189451290) (lf 68725718605909) (lf 14020088509751603462204)) (node (lf 123705863954589) (lf 12953460897) (lf 6778806307) (lf 3277089)) (node (lf 97318121824421) (lf 8560262138234951729288) (lf 1925227) (lf 3424597))) (node (node (node (lf 13825851550) (lf 125354526933016) (lf 13825851550) (lf 13825851550)) (lf 3557187619) (lf 46734814781461) (lf 141303419347177)) (node (node (lf 1286173) (lf 138551351017536) (lf 1286173) (lf 1286173)) (lf 68723570810925) (lf 123709890928845) (lf 17248952545)) (node (lf 55528088969251) (lf 55530505183301) (lf 128108474179749) (lf 3522861)) (node (lf 1053944578930204834) (lf 7315497035) (lf 62129722712109) (lf 3440993))) (node (node (node (lf 46732801187861) (lf 128654135607336) (lf 46732801187861) (lf 46732801187861)) (lf 12685058197) (lf 48933972287513) (lf 974899)) (node (node (lf 12684894365) (lf 131955623329876) (lf 12684894365) (lf 12684894365)) (lf 9298023808194401697948) (lf 6376087583) (lf 3514795)) (node (lf 125906229469349) (lf 1026932878649893058) (lf 130857454854310) (lf 3359035)) (node (lf 12685025453) (lf 5436465223) (lf 139104396091621) (lf 3441003))) (node (node (node (lf 30238650343447) (lf 102266795671606) (lf 30238650343447) (lf 30238650343447)) (lf 1499305) (lf 52232909840411) (lf 2105577)) (node (node (lf 10805829783) (lf 126458870415456) (lf 10805829783) (lf 10805829783)) (lf 96111964126363120197550110) (lf 123710025179297) (lf 3195157)) (node (lf 127004935774371) (lf 48933166964805) (lf 15638257893) (lf 3227973)) (node (lf 11879702699) (lf 14966972615) (lf 7584210991) (lf 3473779)))) (node (node (node (node (lf 147339658756124) (lf 3506559) (lf 147339658756124) (lf 147339658756124)) (lf 11215908654132681343016) (lf 1008921229322191048) (lf 62129856946225)) (node (node (lf 50031738707987) (lf 128655343566906) (lf 50031738707987) (lf 50031738707987)) (lf 35738222026805) (lf 53332555767885) (lf 1153060608667254972)) (node (lf 1335331) (lf 5033730115) (lf 7181459523) (lf 3309861)) (node (lf 11879653541) (lf 58829040083011) (lf 59930565173291) (lf 3178841))) (node (node (node (lf 3422773267) (lf 138548666662936) (lf 3422773267) (lf 3422773267)) (lf 3691405331) (lf 102762974726246480931749908) (lf 9445818464107210014928)) (node (node (lf 6241361947) (lf 123158724870216) (lf 6241361947) (lf 6241361947)) (lf 106115557187757) (lf 139103322218653) (lf 1157563658807279808)) (node (lf 55528357437477) (lf 11953940561512800755778) (lf 127558718357668) (lf 3375413)) (node (lf 3020251173) (lf 6241755205) (lf 68727060930661) (lf 3539297))) (node (node (node (lf 117108257235091) (lf 102266661453876) (lf 117108257235091) (lf 117108257235091)) (lf 1499191) (lf 14564368585) (lf 13651122103079349665842)) (node (node (lf 8117414157133615939732) (lf 1867876) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4362592315) (lf 123160269275294) (lf 3195149)) (node (lf 1026919682362613922) (lf 1630279) (lf 1908841) (lf 3277117)) (node (lf 15906349229) (lf 6375989323) (lf 139104396091565) (lf 3285391))) (node (node (node (lf 86871620378770) (lf 1490998) (lf 86871620378770) (lf 86871620378770)) (lf 1482921) (lf 12765561280206010400794) (lf 2072811)) (node (node (lf 12819095703) (lf 126459138850916) (lf 12819095703) (lf 12819095703)) (lf 864796144299327646) (lf 123709890961569) (lf 3227927)) (node (lf 127005875298467) (lf 99135754527527676485877768) (lf 132506789404873) (lf 3375433)) (node (lf 11745452199) (lf 1712209) (lf 7449960527) (lf 3252619))))) (node (node (node (node (node (lf 548883) (lf 3391869) (lf 548883) (lf 548883)) (lf 16040583343) (lf 62127843418185) (lf 132507192090855)) (node (node (lf 48929945346069) (lf 128655075131446) (lf 48929945346069) (lf 48929945346069)) (lf 864791196094234776) (lf 999920078253801626) (lf 1794235)) (node (node (lf 35736342749209) (lf 131956831289446) (lf 35736342749209) (lf 35736342749209)) (lf 1441187619047702560) (lf 8302034753247350751392) (lf 3522841)) (node (lf 26940786663461) (lf 110514274869385) (lf 132506789388457) (lf 3162443))) (node (node (node (lf 385055) (lf 102264782405656) (lf 385055) (lf 385055)) (lf 132504104607917) (lf 5704933443) (lf 13577312604388730732592)) (node (node (lf 102815008792731) (lf 1572928) (lf 102815008792731) (lf 102815008792731)) (lf 33539064504349) (lf 68725718556701) (lf 210014103650366)) (node (lf 87650737709102135901454371) (lf 13624729795) (lf 107598678076773038304280644) (lf 3506473)) (node (lf 58827831894059) (lf 120410282221763) (lf 13355938164705535475754) (lf 3277149))) (node (node (node (lf 1220629) (lf 109962437656616) (lf 1220629) (lf 1220629)) (lf 11363464594523139899412) (lf 120960776315028) (lf 9445818463007429755056)) (node (node (lf 6241361941) (lf 138551887888456) (lf 6241361941) (lf 6241361941)) (lf 106115557138589) (lf 9298154428528259072156) (lf 3227907)) (node (lf 10773348927599370608674) (lf 125907840311491) (lf 108203214782563847118798918) (lf 3522869)) (node (lf 7315234853) (lf 14027432133) (lf 68726792429613) (lf 3539301))) (node (node (node (lf 117110136316053) (lf 119858847760436) (lf 117110136316053) (lf 117110136316053)) (lf 12819292327) (lf 1008925627771322520) (lf 7852564533)) (node (node (lf 2080595991) (lf 123159932829786) (lf 2080595991) (lf 2080595991)) (lf 34638576148527) (lf 12986944728738600517712) (lf 3162383)) (node (lf 30239321546787) (lf 127007083520195) (lf 62129454243881) (lf 3408193)) (node (lf 4228259887) (lf 100949364644900102929465414) (lf 1957999) (lf 3441009)))) (node (node (node (node (lf 1597603) (lf 3506557) (lf 1597603) (lf 1597603)) (lf 35737416622121) (lf 12396716465226540220488) (lf 131407411994799)) (node (node (lf 10330573011789929414664) (lf 109963645616186) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 33539064422427) (lf 68725987057755) (lf 1711436585663037532)) (node (node (lf 53330676293661) (lf 138554572243056) (lf 53330676293661) (lf 53330676293661)) (lf 12953575585) (lf 6913040483) (lf 3277083)) (node (lf 10920940888539839889416) (lf 128107132035269) (lf 16175145129) (lf 3211601))) (node (node (node (lf 1433759) (lf 1245208) (lf 1433759) (lf 1433759)) (lf 1080969475564863656) (lf 1744981) (lf 141303419363537)) (node (node (lf 102815008776339) (lf 126456722931776) (lf 102815008776339) (lf 102815008776339)) (lf 68723839311925) (lf 121510733455565) (lf 17249050849)) (node (lf 93469629776035) (lf 46734412128323) (lf 107598678076771388835266596) (lf 3260715)) (node (lf 102815948431523) (lf 1679437) (lf 62129722712165) (lf 3342687))) (node (node (node (lf 29139004497941) (lf 123156577386536) (lf 29139004497941) (lf 29139004497941)) (lf 93091568025196665124454420) (lf 1777753) (lf 958515)) (node (node (lf 12684861595) (lf 125358553464916) (lf 12684861595) (lf 12684861595)) (lf 139100905971869) (lf 6510338127) (lf 3416479)) (node (lf 125906229436579) (lf 125908377215173) (lf 131407277777063) (lf 3473719)) (node (lf 11611234469) (lf 15906611405) (lf 139104127639781) (lf 3457383))) (node (node (node (lf 1237015) (lf 128654940913716) (lf 1237015) (lf 1237015)) (lf 12282405017) (lf 51133398278171) (lf 974903)) (node (node (lf 6375858207) (lf 131956025983066) (lf 6375858207) (lf 6375858207)) (lf 4228341791) (lf 12986944727638820388896) (lf 3293455)) (node (lf 56628540153895) (lf 126457663250626) (lf 57731139051561) (lf 3522881)) (node (lf 4228243495) (lf 16040730831) (lf 62129856897103) (lf 3359091)))) (node (node (node (node (lf 13423018121) (lf 3408255) (lf 13423018121) (lf 13423018121)) (lf 62125695672361) (lf 123709085556937) (lf 1076488969238724782)) (node (node (lf 1269787) (lf 123157785346106) (lf 1269787) (lf 1269787)) (lf 11584834533905444192282) (lf 51133398294557) (lf 17249050845)) (node (lf 123708011454621) (lf 9445602264933595480224) (lf 7181492323) (lf 3457315)) (node (lf 11342766245) (lf 8560262142083443769480) (lf 61030211084363) (lf 3473749))) (node (node (node (lf 1812111379) (lf 126454038577176) (lf 1812111379) (lf 1812111379)) (lf 3557187603) (lf 102762974726248130400632900) (lf 132507057856721)) (node (node (lf 2214830107) (lf 116561655005256) (lf 2214830107) (lf 2214830107)) (lf 68723570810909) (lf 139103322218709) (lf 17248952513)) (node (lf 29140078338083) (lf 55531042054213) (lf 130307497435301) (lf 3178801)) (node (lf 1053944579064422562) (lf 5436448837) (lf 68726792478821) (lf 3473761))) (node (node (node (lf 10182836931263069331474) (lf 131952670539816) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12148056213) (lf 53332287234073) (lf 811091)) (node (node (lf 12684861589) (lf 138552693194836) (lf 12684861589) (lf 12684861589)) (lf 9298023808194401632412) (lf 12913153249393756454942) (lf 3547567)) (node (lf 125906229502117) (lf 1026937276696404162) (lf 127558852591782) (lf 3391803)) (node (lf 15906250925) (lf 6376005711) (lf 132507057823949) (lf 3457387))) (node (node (node (lf 1252017190694215698) (lf 105565330604086) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 1499289) (lf 12765570287955625001034) (lf 2105561)) (node (node (lf 14966595743) (lf 128657893703776) (lf 14966595743) (lf 14966595743)) (lf 106115691372719) (lf 141302345490641) (lf 3227925)) (node (lf 127005338443943) (lf 48933703852101) (lf 128108608659657) (lf 3342661)) (node (lf 11879702695) (lf 16040714439) (lf 7449960551) (lf 3506547)))) (node (node (node (node (lf 1417373) (lf 3539327) (lf 1417373) (lf 1417373)) (lf 11216124826914795126824) (lf 1080978823360118984) (lf 13577312605488510992464)) (node (node (lf 10404224882845128286226) (lf 131953878499386) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35738222026797) (lf 68725987057749) (lf 7449862207)) (node (lf 2617548835) (lf 5033746499) (lf 7181459491) (lf 3375401)) (node (lf 128104984289445) (lf 58829979623499) (lf 59930564976683) (lf 3277145))) (node (node (node (lf 10134659219) (lf 98967321215016) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 121510599237829) (lf 9445818464107210014896)) (node (node (lf 2214830101) (lf 125357748158536) (lf 2214830101) (lf 2214830101)) (lf 106115557187741) (lf 139103053717709) (lf 3162371)) (node (lf 55528894308389) (lf 11953940565911115702338) (lf 129757741613220) (lf 3391797)) (node (lf 7315234859) (lf 7315497029) (lf 62129722662989) (lf 3375461))) (node (node (node (lf 99516339626131) (lf 105565196386356) (lf 99516339626131) (lf 99516339626131)) (lf 11437512784544503578662) (lf 14564368537) (lf 8389566565)) (node (node (lf 1302559) (lf 1884262) (lf 1302559) (lf 1302559)) (lf 35738356211743) (lf 1843297) (lf 3244301)) (node (lf 1026919682631049378) (lf 56629748359235) (lf 62129454243941) (lf 3309885)) (node (lf 8707709976289488486564) (lf 7449731147) (lf 139104127590605) (lf 3309935))) (node (node (node (lf 100065759912082) (lf 119858981978166) (lf 100065759912082) (lf 100065759912082)) (lf 1482905) (lf 12765570287405265141786) (lf 2072795)) (node (node (lf 14966579351) (lf 128658162139236) (lf 14966579351) (lf 14966579351)) (lf 864796144299262110) (lf 141302345474257) (lf 3375385)) (node (lf 819750800968704162) (lf 99135754527527676485861384) (lf 15638257865) (lf 3408201)) (node (lf 12819226795) (lf 53331750412361) (lf 7449960495) (lf 3449251))))) (node (node (node (node (node (lf 141841429446674) (lf 3416479) (lf 141841429446674) (lf 141841429446674)) (lf 8781505959783715651750) (lf 62128917192781) (lf 132507192058063)) (node (node (lf 18143619768329) (lf 131953610063926) (lf 18143619768329) (lf 18143619768329)) (lf 1531963) (lf 1810525) (lf 138554170359994)) (node (node (lf 53328528793625) (lf 138553901154406) (lf 53328528793625) (lf 53328528793625)) (lf 1441187619047604256) (lf 9445746397716005191840) (lf 3162395)) (node (lf 57727649128487) (lf 119311039013063) (lf 15638241481) (lf 3195211))) (node (node (node (lf 647199) (lf 105563317338136) (lf 647199) (lf 647199)) (lf 132504104607913) (lf 5704933395) (lf 141303419363565)) (node (node (lf 120407194837147) (lf 119859653066816) (lf 120407194837147) (lf 120407194837147)) (lf 68723570860085) (lf 105180088500219139439820828) (lf 1720439936224313406)) (node (lf 11208532131) (lf 111063963566275) (lf 107598678076773038304280612) (lf 3522857)) (node (lf 58827831861283) (lf 981897982156300482) (lf 16040960235) (lf 3342685))) (node (node (node (lf 29138736029715) (lf 116559507521576) (lf 29138736029715) (lf 29138736029715)) (lf 11363716799950764785700) (lf 118761551593620) (lf 974965)) (node (node (lf 6241624093) (lf 1736788) (lf 6241624093) (lf 6241624093)) (lf 139101174472877) (lf 1826911) (lf 3260675)) (node (lf 95119098552483) (lf 125908377182403) (lf 108203214782563847118798886) (lf 3359031)) (node (lf 7315365933) (lf 15906513101) (lf 110016382146554406048989228) (lf 3359079))) (node (node (node (lf 117110136348821) (lf 123157382692916) (lf 117110136348821) (lf 117110136348821)) (lf 12282290327) (lf 1794139) (lf 7852433461)) (node (node (lf 4228112411) (lf 125358956118106) (lf 4228112411) (lf 4228112411)) (lf 34638576148511) (lf 12986944728738600517664) (lf 3211535)) (node (lf 56627600613411) (lf 127007486189767) (lf 57731273269289) (lf 3440961)) (node (lf 7449485359) (lf 14027448523) (lf 62129856929895) (lf 3457393)))) (node (node (node (node (lf 13020446866) (lf 3539325) (lf 13020446866) (lf 13020446866)) (lf 62125695688745) (lf 123709085573321) (lf 1080995317913796814)) (node (node (lf 10330573015638421454856) (lf 116560715481146) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 11584834534455804051498) (lf 53332555816989) (lf 1711436585663037500)) (node (lf 53330676293657) (lf 17248559295) (lf 7181475939) (lf 3522847)) (node (lf 10920940892388331929608) (lf 128107668906181) (lf 15638012073) (lf 3375445))) (node (node (node (lf 1695903) (lf 119856968712216) (lf 1695903) (lf 1695903)) (lf 3691421747) (lf 48933972369429) (lf 141303419363505)) (node (node (lf 120407194820755) (lf 128655746220096) (lf 120407194820755) (lf 120407194820755)) (lf 68723839311917) (lf 139103053766869) (lf 17249050817)) (node (lf 1351717) (lf 55531042021443) (lf 107598678076773038304034852) (lf 3309867)) (node (lf 837765199746654370) (lf 5436448843) (lf 68727060930667) (lf 3375457))) (node (node (node (lf 46731190542357) (lf 125355600674856) (lf 46731190542357) (lf 46731190542357)) (lf 11363716799950764670996) (lf 53332287332425) (lf 974947)) (node (node (lf 14832345243) (lf 126458065109076) (lf 14832345243) (lf 14832345243)) (lf 7084401006900703232156) (lf 6510338079) (lf 3449251)) (node (lf 99517413531813) (lf 125908377247941) (lf 131407143297191) (lf 3506487)) (node (lf 15906218155) (lf 8707854109071898132676) (lf 130307900350669) (lf 3359083))) (node (node (node (lf 17044108140563) (lf 131953475846196) (lf 17044108140563) (lf 17044108140563)) (lf 1499317) (lf 51133398212635) (lf 7986798647)) (node (node (lf 86441664369572614550798358) (lf 138553095848026) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4228309039) (lf 123710025179345) (lf 3326223)) (node (lf 56628540137507) (lf 1646665) (lf 62129453998121) (lf 3547567)) (node (lf 7449468967) (lf 13893198023) (lf 62129856897071) (lf 3391859)))) (node (node (node (node (lf 368669) (lf 3441023) (lf 368669) (lf 368669)) (lf 62126769446957) (lf 132506252353741) (lf 1974385)) (node (node (lf 50031738724379) (lf 125356808634426) (lf 50031738724379) (lf 50031738724379)) (lf 855787295844155546) (lf 68725718605901) (lf 16980484285)) (node (lf 864779649745649816) (lf 1597507) (lf 6913024067) (lf 3178789)) (node (lf 11879653543) (lf 8560262142083443753096) (lf 61030211084331) (lf 3490133))) (node (node (node (lf 3422724115) (lf 128653061865496) (lf 3422724115) (lf 3422724115)) (lf 3959873587) (lf 102762974726248130400632852) (lf 141303419314385)) (node (node (lf 1946378261) (lf 1638472) (lf 1946378261) (lf 1946378261)) (lf 95507501207548606221221916) (lf 123709890928797) (lf 17248821441)) (node (lf 55528894275619) (lf 55531042086981) (lf 129757943210180) (lf 3211569)) (node (lf 1417261) (lf 6241787981) (lf 59930565189677) (lf 3490145))) (node (node (node (lf 10182981046451145187346) (lf 138549740404776) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 103915996881045) (lf 1549287205720621080) (lf 811059)) (node (node (lf 14832345237) (lf 1785946) (lf 14832345237) (lf 14832345237)) (lf 1564735) (lf 123710025195727) (lf 3383707)) (node (lf 810742502202319010) (lf 1026937276964839618) (lf 1071984270166769830) (lf 3440955)) (node (lf 12684992677) (lf 7449747535) (lf 132507057823917) (lf 3309933))) (node (node (node (lf 87421443301523) (lf 109963377180726) (lf 87421443301523) (lf 87421443301523)) (lf 12953493657) (lf 12765570287955625000986) (lf 1908953)) (node (node (lf 10671579287) (lf 131956428636256) (lf 10671579287) (lf 10671579287)) (lf 105015911309471) (lf 123710025113761) (lf 3277077)) (node (lf 127005875314855) (lf 57729796874309) (lf 128108608659625) (lf 3162439)) (node (lf 12819243183) (lf 16040845519) (lf 61030076833871) (lf 3539315)))) (node (node (node (node (lf 1679517) (lf 92369177608216) (lf 1679517) (lf 1679517)) (lf 11216124835161333678124) (lf 1080987069898670284) (lf 13577312605488510992432)) (node (node (lf 10404368998033204142098) (lf 138550948364346) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738222026781) (lf 68725987057741) (lf 210014640652382)) (node (lf 2885984291) (lf 6644392003) (lf 1876069) (lf 3408169)) (node (lf 8560081976655523119240) (lf 58829979639883) (lf 61030076801099) (lf 3359067))) (node (node (node (lf 10403094675) (lf 100066832859176) (lf 10403094675) (lf 10403094675)) (lf 33538661834789) (lf 119311307415701) (lf 8892402629997261095088)) (node (node (lf 4093911069) (lf 126457259802696) (lf 4093911069) (lf 4093911069)) (lf 103916399665325) (lf 139103053717661) (lf 3187075)) (node (lf 55528894341157) (lf 117111478853827) (lf 1892455) (lf 3424565)) (node (lf 4094042157) (lf 7315628109) (lf 68727060930637) (lf 3391845))) (node (node (node (lf 117108525670547) (lf 109963242962996) (lf 117108525670547) (lf 117108525670547)) (lf 11437512784544503578646) (lf 15101272265) (lf 8389566549)) (node (node (lf 2214846491) (lf 1917034) (lf 2214846491) (lf 2214846491)) (lf 4362592311) (lf 53332690051153) (lf 3260685)) (node (lf 1026919682631073957) (lf 56630151028807) (lf 57731273498697) (lf 3277119)) (node (lf 1433647) (lf 6375989319) (lf 139104127590573) (lf 3342703))) (node (node (node (lf 100066162573463) (lf 123157516910646) (lf 100066162573463) (lf 100066162573463)) (lf 1581225) (lf 14967087323) (lf 2072763)) (node (node (lf 14966841503) (lf 131956697071716) (lf 14966841503) (lf 14966841503)) (lf 860289795624386718) (lf 141302345441489) (lf 3408153)) (node (lf 1035923583082487970) (lf 114912455614661) (lf 15638257833) (lf 3424585)) (node (lf 16040452267) (lf 62127843434569) (lf 7449927759) (lf 3187075))))) (node (node (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 62128917192777) (lf 132507192058031)) (node (node (lf 48930482233367) (lf 138550679928886) (lf 48930482233367) (lf 48930482233367)) (lf 34638710399019) (lf 53332555817045) (lf 2072701)) (node (node (lf 53330676293663) (lf 131957099724906) (lf 53330676293663) (lf 53330676293663)) (lf 1441187618913386528) (lf 9445746397716005126304) (lf 3195163)) (node (lf 57727649128485) (lf 128107132035271) (lf 15638241449) (lf 3457359))) (node (node (node (lf 647215) (lf 109961363914776) (lf 647215) (lf 647215)) (lf 864788446912544936) (lf 6107586627) (lf 132507192107217)) (node (node (lf 102814874558611) (lf 123158187999296) (lf 102814874558611) (lf 102814874558611)) (lf 68723570860077) (lf 123709890978005) (lf 1720439936224313406)) (node (lf 11476967587) (lf 1613893) (lf 107598382910851810972958756) (lf 3162411)) (node (lf 10994520702001000833058) (lf 1053955576194228418) (lf 1071986469458493610) (lf 3277151))) (node (node (node (lf 46730922074131) (lf 1376296) (lf 46730922074131) (lf 46730922074131)) (lf 11363716799950764785684) (lf 120960574849172) (lf 958563)) (node (node (lf 10805813403) (lf 119860995244116) (lf 10805813403) (lf 10805813403)) (lf 139101174472861) (lf 6510338139) (lf 3326211)) (node (lf 125905424130211) (lf 117111747322053) (lf 108203214782563847118569510) (lf 3408183)) (node (lf 90673421238059478307651620) (lf 14832738501) (lf 132507057873125) (lf 3408231))) (node (node (node (lf 810733705035423890) (lf 125356405981236) (lf 810733705035423890) (lf 810733705035423890)) (lf 104465886920854) (lf 52233044189259) (lf 13724936101521842143284)) (node (node (lf 6375596059) (lf 126458467762266) (lf 6375596059) (lf 6375596059)) (lf 4228341815) (lf 12986944728738600452128) (lf 3244303)) (node (lf 30239724216359) (lf 127007486173379) (lf 62129454227529) (lf 3473729)) (node (lf 3154468903) (lf 14027448519) (lf 7584211051) (lf 3482023)))) (node (node (node (node (lf 40134926082057) (lf 3359103) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446959) (lf 132505178595529) (lf 1080995317913796782)) (node (node (lf 10330573015638421438472) (lf 1523770) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 11584834534455804051482) (lf 51133398294605) (lf 1711436585662906428)) (node (lf 10625612834976808796184) (lf 12953559217) (lf 6778806339) (lf 3178785)) (node (lf 10920940892388331913224) (lf 8560262142083443769540) (lf 8855486620552901755048) (lf 3391829))) (node (node (node (lf 1695919) (lf 123155503644696) (lf 1695919) (lf 1695919)) (lf 3959857203) (lf 51132995624981) (lf 132507191877809)) (node (node (lf 837756402579759250) (lf 131954281152576) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723839311901) (lf 121510733455517) (lf 141304224686305)) (node (lf 29139809902627) (lf 46734412161093) (lf 130307766132933) (lf 3457325)) (node (lf 1053937981860438178) (lf 5167996997) (lf 62129722712141) (lf 3408225))) (node (node (node (lf 46732801155093) (lf 126455112319016) (lf 46732801155093) (lf 46732801155093)) (lf 12685058213) (lf 53332287332377) (lf 974931)) (node (node (lf 10805813397) (lf 128657088397396) (lf 10805813397) (lf 10805813397)) (lf 9298023808194401697964) (lf 6376087631) (lf 3482023)) (node (lf 125905692598437) (lf 954875284611965122) (lf 130857454854342) (lf 3522871)) (node (lf 11879686309) (lf 5436465227) (lf 130307900350637) (lf 3391851))) (node (node (node (lf 30238247673875) (lf 138550545711156) (lf 30238247673875) (lf 30238247673875)) (lf 1581239) (lf 52232909905995) (lf 17248887001)) (node (node (lf 10805829787) (lf 125359358771296) (lf 10805829787) (lf 10805829787)) (lf 4228309023) (lf 141302345490649) (lf 3178773)) (node (lf 56628540203047) (lf 44535120453701) (lf 132506789404901) (lf 3178821)) (node (lf 7449600047) (lf 16040714443) (lf 7584211023) (lf 3424627)))) (node (node (node (node (lf 630813) (lf 3473791) (lf 630813) (lf 630813)) (lf 62126769446953) (lf 132506252353737) (lf 62129856946281)) (node (node (lf 50031738740763) (lf 126456320278586) (lf 50031738740763) (lf 50031738740763)) (lf 1548349) (lf 68725718605853) (lf 141304224653533)) (node (lf 1008911880453062808) (lf 4765294659) (lf 6913024035) (lf 3227941)) (node (lf 11342766217) (lf 1663051) (lf 59930565173323) (lf 3539285))) (node (node (node (lf 1812127763) (lf 131951596797976) (lf 1812127763) (lf 1812127763)) (lf 3691405347) (lf 102762974708232082422267924) (lf 132506789224625)) (node (node (lf 4093878299) (lf 119860189937736) (lf 4093878299) (lf 4093878299)) (lf 95509714830349899516968988) (lf 139103322218701) (lf 141303419248833)) (node (lf 29140078370853) (lf 11953868503918762827842) (lf 129757943210148) (lf 3309873)) (node (lf 3288703019) (lf 7315529805) (lf 68726792478797) (lf 3514795))) (node (node (node (lf 99516071190675) (lf 100067638165556) (lf 99516071190675) (lf 99516071190675)) (lf 103366241058964) (lf 15101272277) (lf 679987)) (node (node (lf 14832607389) (lf 1835104) (lf 14832607389) (lf 14832607389)) (lf 35738356244535) (lf 123710025195679) (lf 3178765)) (node (lf 1026915284316102818) (lf 1026937276964864197) (lf 130857387475110) (lf 3522875)) (node (lf 15906218149) (lf 5302214727) (lf 139104396091597) (lf 3342701))) (node (node (node (lf 100615985488019) (lf 116560447045686) (lf 100615985488019) (lf 100615985488019)) (lf 1581237) (lf 12765570287955624935450) (lf 17181769944)) (node (node (lf 12819095707) (lf 138553498501216) (lf 12819095707) (lf 12819095707)) (lf 864796144299327662) (lf 123709890961617) (lf 3211543)) (node (lf 127005338427555) (lf 99135754527523827993837576) (lf 16175145191) (lf 3342663)) (node (lf 16040468655) (lf 8781650092566125297862) (lf 61030076833839) (lf 3342709)))) (node (node (node (node (lf 1679533) (lf 98966247473176) (lf 1679533) (lf 1679533)) (lf 97318524526761) (lf 1080987069898670280) (lf 13577312605488510795824)) (node (node (lf 10404369013426501156891) (lf 109964048269376) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 68723839311931) (lf 68725987057693) (lf 210014640652350)) (node (lf 2886000675) (lf 13356277955) (lf 59930162520133) (lf 3424553)) (node (lf 1400875) (lf 58829979607107) (lf 61030076801067) (lf 3391835))) (node (node (node (lf 10403111059) (lf 102265856147496) (lf 10403111059) (lf 10403111059)) (lf 33538661834773) (lf 121510330671253) (lf 9445818464107209818288)) (node (node (lf 6241394717) (lf 128656283091016) (lf 6241394717) (lf 6241394717)) (lf 103916399665309) (lf 9298167940976811344076) (lf 3195139)) (node (lf 10773132750418941878306) (lf 125907571876035) (lf 61029808365607) (lf 3473717)) (node (lf 7315267629) (lf 14027432139) (lf 68727060930605) (lf 3424613))) (node (node (node (lf 117110136283283) (lf 116560312827956) (lf 117110136283283) (lf 117110136283283)) (lf 11437512780695877238806) (lf 15101272217) (lf 8389566517)) (node (node (lf 4228128799) (lf 1966192) (lf 4228128799) (lf 4228128799)) (lf 4362592303) (lf 53332690018337) (lf 3293453)) (node (lf 1368103) (lf 1468216364308684866) (lf 57731273498665) (lf 3350935)) (node (lf 3288719403) (lf 7449731143) (lf 9298240007368015970476) (lf 3375473))) (node (node (node (lf 1253401) (lf 125356540198966) (lf 1253401) (lf 1253401)) (lf 1581209) (lf 14967070923) (lf 1925339)) (node (node (lf 8191210140627843104918) (lf 138553766936676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1581121) (lf 123709622460577) (lf 3424537)) (node (lf 1035927981128999074) (lf 119310502125765) (lf 16175145189) (lf 3457353)) (node (lf 12819226791) (lf 62128917192783) (lf 7449927727) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p1831781 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29ee17784cd0d4129e602582b3048d1ea606182468dbf00643d486de815702ac0064a778b5a1a3253ac48b118d1f9631d83c50c811ece3f287e70f65299e533861a94e7142c46546bf8d7e00123b8c7f90ee129c60f181e104b529be407861c94db122c345403f800e00fc14a8681035d29ae336816d0a2e1512505c5f30d391f1650587c494d31874533c68d14cb200c3f04a63869214d24c9c5d513251dd63fe877494c3142c3348a5f8bd2151252ec56913c1296e11a82e7051d296648c869f14af0b6443942f98cd621e217bc2f900560bda3d8c8070f62127c34780bd09c92836506891894ab0da41f383f30c79294e14a868103fa06ba528c4bd0976008225bc4b709720082166c01d003e0b32527c4070bca15842d6861a949b226414f88ac9387142c4e14a4b846a292616b825a8fb7108422687da8fdb1fb432c492d8a2624b2523c44d0842277a522c22f045a21c2521c6650cc6232a366c3330d9a148c49387f0947f04ec51f89f89483142c28689008dc71ff43714a3f92ae091251ec321074d28ee2a183d50a4528e61178244946f10cc3e08528946b24ac12d4a338b661a2a518c65d0b720ccc517c68b131210ca3c8c7fb0f211efe3fd87be8dff1fec37f4a2d945a205a507c6b312fd261e2dc8987141e1a2a3bec7fb0ef91d3e3b6874e945b1f2c2a14a2b88a61392514c9e50d39289e2b88550944b0aac32f868e94471884510c7e70fc9287e16c869e943b16ac50dc50d0a491b9e3738028943315bc29a4a17930613923dac7b70f6928562d6868a94271d8c1814549868a14d42a4832494230a943474a0f92862002506c61b101f203c505c8110fbd28264cf868e940f267c34e4a0589ca1a3c501c8030f5d28062f285130a8527fe049847493f7010c4fd46d18da21ed24fec05f04ad27ee193844493f3198c09d893e93ef178c34e49f5830618724f9c44f13e3043427249ef809e09224f6c16b0a8927ae226840709c51b2e0b586590a8a1b2c3f649e984b6279e40a87498ff61d224f2c8150f931fec3e447e985ce1a9a368c6230da21fa24f1c2170319278610b861c93bf0ccc21949dd8bce1a724cbc10d132d1dae16c89668da71b4c3b549db8be6150a4ecc23504b9243e48787be93af101c30d4623880e188a4eac5f30a89274e198852293a30b5c12e49cf890a0c9c22347458b661a3237dc74510221bea35fc7ff0d7d1b6636c8028939b08b412e49cb8096091a36bc6d7003127260278434938f0ccc29146bd92c2148a35dc6bd0d752716027824693870ccc3edc5230f8210ca375c0290c021bac3d487da938306840d2847508e6025404c839f073624724dfc9570a4926f616c86a28f0704ec12442d18ffa1e0a167c32107820d52163c2d100360b3a162c2c7058926ee1e283c30a6926e630381770aa126de0528482936b0f1c1a749b3916a117446b49b1878e0d524d5c9ab1362210c2b488ba936315b42b3884c935f181c32049ab935623f24d6c00f011d26ae460856b10a51f363e688bd0ad6213a3e6c55d0abe210a36ac6d50f9a1fac2d0846f0cb126a61b2854e926f181c49b477f8fce1dfa4d3c5a90a69269616e869e9347057c2a849a18d16267e4aa8800933b17a44bd499b8cd624be16e86a08ebb24bc0c546ed842e063a1eac9430f750bc601482f10dd21f643ae43d387a60f52364c0290d921bb24ccc2a5051d265e20384e88ef71dec1bd478f8f1e20143d749958cd217f434e49938ba60082392c6d30e491c7e3fd871e932325543dd498f93161a3a4c6c34b0a6925e62eb89789317243c39e4989921e1e424c3c5e90a5b142c2a145278a4e191c29649858d3a260e4aa87ac930307fc018497f8aee19da4bec73b0ec50f561ea869c8e77201439d497b92aa1a7a3bdc77b0f7b20143de49798bb20082380c7b70e0125de2c4867692eb0d2c29c49738e8a20443b047058ffa1c121f0c6a107c21a7a372c029013a1b94383c7ff0e0d25c61a6802092df0a7c34747218e7e062c367c6cf0e4125b632c873910221faa2eec5dd00411bde38387ff0ded200e402880292d71ad433b496992aa1ce238dc71b101d1b2e36587c692cf131c35049658bc615424b1c29905191d0e3698742858b0b1401047958da21e524b0c4370f831f043f3879292bf09244aec7950f6e1d024adc77b12b320143c7477992aa1de24abc9270e7d2556408880e92a7122c347495186ba150a126c4570ced090e121864b0499253e14687518daa1d424a6c5710ced1e0636887809297116433b49498d6219da4a3c70b0e571f643954945845e0a94122494390221f124a0c661066614a249fc50b0a490b0616080208d9b108432c41df845a203c40a86d50d9a1ce43b08749048e0c0c040825c834f077c0d3493d8a7214dc1e485d5004124ee29c853707920d3a49cc50d0b56168a49bc605006124d628685b30b4124ce40887cc922b197c48a49318bca23c2497c7c50e37204438d492d84b61514495c74b0f971f9c3e5416f82da05bc489c913000924a60218248924f1b3c3e0492582d6096a491c6cb0f1e10d2490c739048d1b6637286c180321b0436c491f8bca151235dc6bb0009247600280190d761ff436b491b90221d1248cc66b05ce1a7a48bc5b9122b0aac346491380521afc3ff86e492231b94014490f8d9a201a486c0630889) (q (ReplayFast.packedGroup 6 0x19ec47046e583d21b9256bc03315ad2c3e584828e961b145428b89129617180c2a74b098e62206a218c2490ca610c4294495f92ae0922144c487084208bc0278b030f1a1e5c3ab874308ea0a24123431d809e257c5814209863a204c3b6881b1382146c1cd839d0b2e1afc35d86d712220a8409b8209038d2b1e33b8ac7161209fc41888210ae22b744194b09960e2b744394b07915215c44554b05880e114c2714b03889e2722580c04f10392bfe579878715fb10a43614afb8a5224441dd86c095f30c5c1b04af788a6003c086808c86e30dc41b784e295eb1ef439d852913f60922579c51915e3109c3c341238f9608bc28987870852109c57885450bee1b9c36181a5025e048a578c16902ca244a200c40109c52bbe29c853503ae0552576c9bb08311f9e10b87e695d705ac4ea4ae78852109c04b89128e23227c13788748dbb241c20388be8d8b1c34239847515a614541d683cf012a0d661d082d10dad020e041835911c22a9c462884711aa218446b8421045e121c573867911ba19dc2258aeb102a204c40b88190f221c343b687b5086a10cc28c851b138211cc23a84e500a2013c02483270d8a1aec1cd8597012e14e438886d7025a043c15082110db92bae3508ab315d30b644514ae78afe15c42c288df11b622d42f4898513d52b96193812d0a712b8e0bd8ae18016049449d435981060d644704adf8da6206a56ec81105ce05ac56e435986b2218256ec9e715450d661ac88d695b715fc29b4ad9958e21e2564c21706010f8e2b8858511790d66553884711aa2b2440a881710361b4c1ac88a305b20a6454683011056085c22d88df0afe19da1acc749045e19e446e83e30852109c56c88db0ae209bc33b827f10f2116441582e704ba096c45a807102be058c1ac4ad9845e09bc43c82e712490f8e3a48ad30e1a236c28c851b0ae219dc13f845904de20ac45a887905ce097412d807100de057c1acc1670d8615442a986e70bc60d641ce83fb07c52b5e04e80550de61c2256ac2e704b92b4e28985f30f0e2b46409869c959f0fcc1b44acd8ae2153a564c69d0bc619e446e89dd0be6237c56488da9597174429a4325868a0c92564c5d10ade14d431c854f06960d3424cc3e70831020e46c828501061262244c2eb05d21b62041c42b154e238442388d510c2235c555813b045e228c33c88dd0a1a2acc40a88190e7a1d2438687b50852109c560887905ce096c12e8a390492058c15182a10d861aec36d86ef09120154040808309c92b1e1378ac584e62092561c09912392afe2bd86768f6f085c3db44998932223a554caa90135126624c88d911aa23144308abf0896235c334844d11b619dc2bd88b4957f0be4327884711ae121c55f87970e861fb4560c26f11452afe21a804f157b09cc415449990c2231424c88d88df31be4373449991aa211c553849911ae2aac22788a304fe20aa55dc81115731e1c4094499954e126255bc10f0d8e1c4255ac0050eed126609d842111ae2aac451849910262ace4088ab184de21e224cc22f12b21cec3c382491472143c288805100920a8435d86d709320cd42194aaf8a161e1a556c70f021d2aae16c87ed12d21a82554c70712211fb614c87ec954f235c552c4c711a92a8e11a825a9387295c4e14aa185ae0a7c18043ff880a0ffc36c4a9f910616cc43f4a9d83fa08040954a9b82ee155a54cc8371066293c4134a97821a139a4eac5130cd2275254ac9c314ae2044334888095270b64173887294af1a844088a569523204444289dd11052a3e2f285a094ff290451fc5b30a45270e444899b10e124c628685228fff1ffc48385b311f9204633582e70d41201649888f28fff16b42dc88fa8ffb21fc3f888568ff3235424588d68f431e843fc868a8ff7111406a84408ff31a3415288650916218a3fbc2a50b721fc44c5868c8feb007405747d9824e1f623f9c81f04e6215a3f8c13b036d1fbe2ad884e8f431e8434547ed845e04ec12247eb85ae0c023dbc66d0f6d1f9e08683068fb3072c0aa47b7846a0b5c0b5825b12e60c023d0c893091622423cfc139127d1e762af8a3e8ebf19844e140198ebe0062002c75f000900a63ec80288d8f1f6436346c58fb21b12361c7f90d851c5e3fc87168df31fe437c46f38ff21bca3c2c7ff0f091ca63ff87288de31ffc37847278ffa1c9a386c7fb0e191e1e40287ec8edb20143cf4753900a1d4a374c8110dd11d5e408879c838f1db40e340ed8eda03b2398c76d0ead1c0e3b687028e5f1edc3d043e38fce0f8a36ec7e70db9048e3f381228ccf1fdc33346598fea1962389c7f30cb11c363f786588dd31fac32c46e18fe219621f1c78707c5071e39881c68dbb1cbc0e341238e26048a076c70d01d900a6374802880331b8400c46db8db60062363c6dd0031001636380048d8b1b1400246c38d8600121e5c3cb0041261e2ad8986947f198c51f4a378cc228da51dc50b1475270e2ae89c2922f196c48b4a798cbe29e253dc66b14f5298632f8a7e8e8b196c3a24a118ab629824fcc65f142125162af89f8836f197c4a241a7836e069a51ec3c114792a3608683029517203c34f4a898c760fac3214a8786de186a3e9c7e70fa52a160af83590aa52a0e122873d8ff61cf23e7c8050f9d1b8e371802895030de41bd8317067529fe24f82b30d1d29f60f781ed04b5) (ReplayFast.packedGroup 6 0x1b5c1488727035216b446f42098d1a1b8c24e85bf0dad020e42380510106238411786ad0d52251c4e0820905b20a6410b83010eca1d8c3b0873d0ea625541238a39164e0a3c350869f07c202d409780e7098e17c42f38b171221082611788a1114a131c210848705122054409870d0eda123423984750132025c1048b808513131c14286a113860a2456249c1845e234447588af170a131c210848705b20a6440987530eda0a344e08b1d8cf2241a4a3c465128e2054409881b0ea61b4c58e8b239716228a58ec73d045e234445782d905322c74180824714720a3c1468b27041600cc0978b2316a1251e232822f11be2cd426688a305b20a6410b869f060217c42f387650ec61cf43a98b27048e28e4147828d006602d4097894681072c4404188e08ddf272c59386c0810710ac02886ad0d522dcc04188151026206c39e86d30dde2e1c5c5c2d917130a6456446ef8ea608bc47588af05b20a641818301048e28e4147828d164e042c1058033025e015437787270d762bcc0d4408397120b640414b8980a22e1e35688a2970b23ac3b588ae97070b643504b7380a21ab45b9881b0da62df44514b738d521ab45c1822f0d421a7c1f084c7099a2294475829916fa2dcc2f8876500521cf438589cb048e011404e4b838d521ab416c88a5115e131c4ee8b818cf222b25afc22f05422d7a5bfc45916a92dde2e38534891b12345bb478380861e0a5bec2d916f70a645464b79880616bc30d4b77812a11d25bac0c9007a019a5b9c22f05322a341478af98ea61d8a1bdc00f06f22be41bd47a9845e0a8c3d44b71877a1b025b7c91116d71ca40d449cb845e0a8c4e54b1f845e2c7a0ddc2a70d1a06ec1464ad585d60ba4488405180a221821efc3d307be0de2556c23515a929d616c85b68d8b0efc20c45b7853e2a32044c49b14e90146423805111ad020e55386a080a30144041808916ce2352044c0890e8620344fc80e389162352044c2d905d20b9c175822f054a28e45938247025e2dbc24584c713f2201c400880b0eae25543da80e314f201145b5844b0112139c1e983ff122216dc35f84270d89038e4fc880b0f6a20044aa87f101c62ce427286e301762ab25b7c2d905ce21ec5b6c26f11492dae2638b3909c6244436086bf075a109c2394b69893627e4400875112aa0a3434f86a107c207a4266842c96cf122c26389f916cb267c3504ac790ee1c3e13788a0821f043c371870e81c7112c563403781c600dc04e494f82d6151a3d1c50b0abe14a2384c0e51681014602888d6818708bc15289f90d1a0ef44a786f30172030c14782470e7a1d52379c4a50d8e1e8a028c05101062d7442388c508ca08bc1528b1909d2201c400873d0ea22554123828f0d4200cc266809d0e121bcc372805489d32c6411782a513f21a34242849d129e2d8c35088151026206437f873d0ea61ed451c8247051e0a3409780430066110c22586c10db61b7c5a0878b0de61cb4011802501c6037402a81a90b5a13a25b1cb63163308bc1528b1889d313a4046800f08152c66530880710021cf43a88b1894f329844c58a788dcb132c266822f054a2d8c40388010e7a1d444aa8247051e0a3434f80450dc92d8e26584cd045e0a944fc868d093a253c36086df12221f545b1869f102a204c39e875316820a3a5b1c22f054a17ec0f485f1051a17143aa873d0fe1253e117894e96c3202c3da84e4880312742004b5f826e092a2dbcac1110a25fc440439985d20bac11782a509961a6c37389110d861b0458b83990b6e14642d04b5d85b22d6e1738ac110f12d6622d882a96af19fc46e4b55869611025a9c12f12392d2e1a28440968308bc59382470d8e00cc385809c80a3020c5a5805111ad1c1611782a5085a0f8440a88130e7a200c3a98b1b164e27e414784a116a21c1436b442d845e0a9401486e30e1610b44fc868d0942128c36b894f964e06ec4a78738885b08bc40388010e7a1d445a8828e80a308bc152849b13f220043a88955051e0a3434f86a1099a0144423880708ca0a940f4873d045e28e4593824716a204bc216870b0e1a1cac2cf81a880a3126c4fc880112aa1a8426584cd0d3e0a941178751051a07a414788070e7a1e442328b4f00522444385809d00a2092c21a811d16812d461178b1b048e012404e4b4f884a012421a4b4b81062d2c46b4b4d8f961b825a5c49b13f2201c39e82d905ce08bc1528247009e2b6259cc4cb16710cae371832b12212d2643685e910d12d1e026808e86571b5c19586be968b144428786be968717cc47947ab8d921eac2694b418846109435f44e18e821c043ca873f0efe249c027844f001e0ccc59d89ad09c20dea59fc12903592c7e14c8b1e967b11845954b3b866615ac2198653128107b60f281ed03110cae211832b08651be612e8a7d0df201ca59cc3d309c52cde2b488de966b2ba43504b3391be179c46e4b318bd222aa4a3c09d128e06a2597c50d11b92cb613f826f10412cae2c2867696532ba434f4b27854204dc51c4b2588c22afa591c7090e161cac0d486c3084614643864b2194421e4a58fc04f151a25f41234b1d8532041c1814b1b845e0a8c02882469633091c05a828e962f1c1c39481a9052200cc04e4b15801e0dea2ddc56f0a6d10162dd84050c352bee09d850b128a17fc57d4b138276149a041c0831623))) (q (ReplayFast.packedGroup 6 0x8bc4fc89f508d2125424b828f0d821cc4488881b0bb9288e152822f0e0a2d0458785dc885b0a94117875112aa0a3c2ee83e101ce10b22cac28d0b2a1a7a4cec4a30942122236ac8010eae11ca2cfc7311019026604c809500a9020e041884682471e543894083845e25d409186d50b3e242c45882d90532020a2cfc22f11be167c22f8457114623144158299171625f44e2459f91be19ec2cf873b0ec62c8a2cfc6ab133a167c45187ed11b1167e26884cf164e1aac262822f129a288c53c842111460b6414c8b8914721d943b18761025e1c343a98955051a177434f859f16dd29e645088cd12f70b645c485e912f61d82511c6ab129a12cc28083f91146236c16c82171712158c2f48a230ecd26764528a7905b22e244a68761133a239a36ac6d511c128761c0831f06a1257625384428dab1b5446f46ef8f760a1c49989388dab1b5422b845f09b619e44158ab105ce26cc4628ad711ba133c26885e71232205439e87490dde059c55146d592ba1b5440a87bf135623644e5c5690e511b56117826f12ba1b5448c85e7135719e446e46d590fe26ac33c85691106179c28685ab0e521b543dd49ab8cf621ea4aec6b5129a257440a874915620b9c551816b11b5257633c826f11ba179c0c3c91910f1048e4ba8123030e242c54688b0830f061c54688a28547141428483e90835061e355822f115e0b6414c8aab0d4223f440a881b0e7a1f243698a39048e0c040c381830546117c22b8b04854719dc2b8890313aa2c72091c97511be238458d8123135619e415188150f7e19e446e88d90e5304ec50e42a393ba23720e3c95d086d048e33c8b2b0cf620543e4881b102e204c33c8b1b139628843a9822f04de2cd42f381c711b62b742b18ad30a262754394887510f6027457f816916f2048c36d8ae705d60a8c14749cb94421d2439e86790d6a08bc26d857104de19dc22f8b2713662b5c46e8879105615b457985e705ce097455189cb16f201bc0b1891c965709bc5484b1b8d6a117455f8b1b04de2cac09d85690cf22c8452088150f7e14942d58b3592022b744414b2b91f22b7443f4b218d3a27742f4890096371ad422e8b2a8107020c5c44b19924e1b82377c451122215b45938b1b0dde134c5908b788bbb0ba42f8869e8bb7176c2ee4b17819e1422582c837009e2342574c7e10c352b5e33d88d4958b063c0c581e10439123e2898786854311ec2398099012a123c48e41c7854204dc10981a10b62071a559c50d0f4f16ac29144d3805224443d384d308421b04197848f08652a3616c8b8915be1a82041c7650ec61d8439e875312aa2c9c51c828f01060a3253cc8a50fda23921bdc45306f528b63b886da93eb0a9c2df868c938328442dc89f5127d25d601b88608f3715c429b4799821a0c12395c16b15451ca628b81650a891c2619083c106a11bde16c8a8c8dcb15cc4c644e98f6a139a0f4c73d048d01ce36f872d054a08bc039410f854a1ce43a18955101a1a744fc868d0bde12842518ac4806f00dc46b408387c21a7c09780e703d2014648885e716d500de4238083054a08bc0288037021e2d9c5b488c488ab14dc29d8585069d08264c589f8821f0b6445182e70d66043c1048b2c8513262c1234209845e29e426382a5051227e4403880910021cf43e98751036e091c5938208851308bc53c869b0996127424d84dd05122342087c2e7021e2cb21ccc49b1189043e17382a5045e043c403873d048e013c1378876821f08bc53c82e9054a27e4346849d0936122c46885ad0b7e122436f85ef0e5a1a7440a88130e7a1d4c039c1b70e12270201bc083054a08bc215803700e6131c2668ae9021e2c64274880710021cf43a8824715ae0a3a087c22f14f2131c372409d8bfa0d74516899480e710ac5748b670d42204c40184e8806f020c028810f099a131c152822f013a0e645968b631632201c400873d0e921d44123825d051e00cc03986f7006d0e661738b2c813b133426386b3054a08bc53c88df07322d8c40388010e7a1d4412381b7164e0a3c1468045025e0274385872b12aa1a7c2f885e703510e661178a79054a11544fc88071012200439e87d30ea2091c0db8b27008a04bc263839888ab1a6c1178a790996127426e828995aa122437782130b7e1cfc510861e841301140978398821f020c10489750f321a742f786a105d20bac4ee80830412014414482ff08560a9458288071002202c39e87510f6a1fe40148ad50f361ca422a8ab3021d2c1614289f914c21e8424e8ac58b7e12223ccc0510d66237a144c6b305121fdc3cc49759026200c3fc89f8928f27e450184e28f330bfc152822f0ce619c41378799102a204c39e8803048e27e4021848508851e66408887b10fe122c4fc880710161cf43da81b7160a04b44ba8710851323ac5b382e704de2212104c0510106119414482091026200c2158b2d05ce13a2104c6a105d20bac34e86b305fe237c4ee85ef16b20824403880110161cf43a887b505d20bac21582a515aa1b8c3948799128e127c22a8ab3802a08bc05d80b304962706148812f0351251e37187990856043c4a3845589ce13942038454928f121424e844300862d7c3604209854a27e453082088513119402886b30856020c152822f14f22acc40a88130e7a200c3a981b7164e27e4274868d025e127417582e91682) (q (ReplayFast.packedGroup 6 0x266a5c7c65d055e2bfe251868e865f1974250832f0865083e1078afe971b013c1214b878296095a376c56d001e1bb25c2c3270a692e0632e881510261e444018433134f1a2c19389a696e70a7c3464b6f855a0c025b5c5b30a490dbe2dc836e945f16b432e8a2e96d32b1c1814b63893628525afc6610ace271a5aec65d149e126c3f088031429086620383330c3608642914b5b93ca1a7a5a9c49b16a30ccc32d836f8a46249c404868a831b19b41b74161841a05840c6406380c6110a1b5c39306d60e525a0c29f10e126fe2b5813b137e1fb259ac5ab0b412cae4388aeb11312c9e40d86d306012c76334869e95f30b5c11a87eb15f20a3258dc2bd057e008258cc27904f60042587c20305fa00b43084afd8cb629a24e3c5ab138d2aa62138afc8fef196c3fb40c789061a0c07780c7015d11ee23d847301ca02e455449d38c8e16bc1cd85a0880305cc2a843fb8cb617044e941e58802138c27283fb017a1b6206fc69f07c2037c0f28910949322c444e8a49110d2c1600c87d70b891cae46d888f0cda1caa57fc2150db10f261e48350927f0f041d241cb819602ba0d6c1cb03590c4e06783128f3f095c13c8156826324fc3cf813083db05a40f68544923b04e4098c13112392b9e2c4891e92c3117455f4705809e1c12104c209036d1c16331856b066625843824add8d56247e22e86768e0b04ec38286551281038624d891f0cae2c0a06fc0df01c21a8256cc65f042e0aac5344ad386021a34563c8030ec52ac611c84250f0d2a1e194891c94f31974248868e94bf1aa44bf4a3b8842124421a4a238d6225fa50dc217080e188250cc49b13f128463b18803144927d615582dd045a205440d873d0e921b4c122825b0307060c4e0c2ab060104de09b8b52933b179c34f4987865a1b0a48fc2ab0cbe013c24d82470e7a201c51247e38b160a0a37dc6770b0e0a0a270c04f0cca1382045c08b0df6097a382c13b0ad61c123e2c65f05121a323d4c17b0aad03a633582ef04ba03a435047a38cd60bbc038c07104b91de6250868a8eb30c2412b47558d8e1d6415a41eb8ad207aa365c5e50a261b2a39ac2dd04b51cc6401868b12b21e1c28f84328e5b153c394c5530c0e05ea287c50f0a221aea270c13b09c20922382c3330cca25041248653038d1b36283866f0a05186610b87ea8c2f1e3c27245cf866a0cb448e45958dd220021e5c1d7079504f609e8a1a892f173c2e68020885b007400d85e0881316241ca440385920b2c010436b863e0daa1dac5e30c750dbe2ad850b128a05ac3dd894314bd05460a88536866f196c155813b03cd0ba62b4850d0bce148c148ca5d04331ef43f041eb8cc6143458c872883cf1efc39e85250caa0912079c0f3022907061d78336837b1984366412f9632148a08dc51104621e1a062c5b90cb6142c2ad86690bd2046c34f869d01d6079c09785431476261c3e387c907721ef440187e3127e1a3430d80c503821b5c1e986e2825f17a4334811b0d3e079c34e855b0a1616e432d81bd0fc61f843df8803127e148c345868d077203140e0812e837b17a4334811b0d3a0f740de869f03ce03ac2ad850b0b72196c30d86e30d921e243bb81eb0a46249c404868b076a137420441eb87ba0c5c1af411b8bd2156c28585b90cb6205440988170f7e1f244018a21127e148c50889c10d161a3430e81c102360ee40f080c50d821b7c39a87190432245409f41bd8bd219a42ad850b0b72196c0de869d102a205c3df8a21150e148a0dec1bd0bd219a42ad850b0b72196c3f187e10fbe1efc4018955127e148c345868d0d3e070419880c503ce04be360812e837b17a4334855b0a1616e432d861b0c3a100c1b785230f76249c4aa88090d3e1a2c34681e7025e03140de86c083cf17a42ad85b903d6078c50887c50c3906a6336891b0dd2097412d851500de01c40b7412f87ba03ac488411f808a08cc123410f8a26247a073c4cf1329030e3018550813309244ab87a281070d3450c4051844618fa012c8470047020c4ba802311be2d74012402781721bca012c099054a08bc01280510132030c3b087391716009a061c9f9092210b2013c09913f2128c25082a5092208bc4e28a2301ce03a414787550e92097456c4025804a009c267870481330a9411784db0132030c028c80710021cf43a88955036e2c9c146828f0bba1a7c09780e700a1030e24b80c28133133c1f0899f018501ce3aa88150b29008e152822f0132112c22f845708ba237c03986a1102a204c39e88030ea627e434689f5051a0a3c2de85ad054a02e436f872d036e04bc0d4802316821244462407385ce08bc1528a8d00e6201c39e8ac7138a20aa039c2a50d1a16b42de89f513f21fdc08f810f13f21244039410f905222cc36d84890ada003c3b885ef07fa1a743bc8a8081330a9411788df151a043c35088151026205c4018753144227e434689f5051a0a3c2d485bd0b7216b439e822f054a091c0db812f025a02e438f84db0d8e1b7c36086f50e5a1e2c0d48023004e17c410681e71682124404c82910ab218840c6800f08110a4629b86770d6a22a2087c8df151a2d6a039c2a513f21a344fa85ad023e16f4174899d021e17bc0398b090d39047e17482eb045e1ea405c873f0e721b3c3a8895505221a742f786190c2e2dbc097811f0311125e26884cf054a) (ReplayFast.packedGroup 6 0x205440987bf1006148c346898191520aac433415d986a30c401881fb13020574298812a986303f407b84830cfe28f20aec67f03f607fc015815d186a001c1938559147a317c618838d188604ac096858d0b1219ec2628a4105aa307c3508815102e1efc5108c4511fe309c47e884d18aa1ffc30e82f318af085c4544c458a52149c32d8c569887310c2414c3198be30d451e802b0016001c1938351003a02bc2418c311889319622b84d8986304b4262867b05aa156460f86a1102a30c44704c638cc614a2630cadf14e9317e1018c5f07022a6a62fcc350406002c1b48a9a98bb1ffc62b88fe8ef7114c3bd4b6b8cb62daa0aec68302b9316e2628c1b05f231665208c550d4220543df85230ffe315e48485ab1215315642688f911f621fc58e89e515d5314e481890105d222aa624c8cf10ee228446588d1119a21142f38b5a82bb30d4624858502b92fc65f8869e82bb30d4624800b06aa0b3c622801f0b1a0574628c277189f09b417b4c4d8d6e18fa625c7bb12aa1a8260dcc1b11fe19844694c4980160d4c1a78531078231166228c4781fa03dc2414c45806226040fd812a988730fc2214b979882227447f8b9710dd31065f28975112a225c062889a987f03240574c3d983e161c47088610cbe30da4ccc22f13312766483889b11fa242c42985b3054a276261dc5130a8930e64678513119930de4ba888e986b1a0c017802d18670bf413782fa983b148c3458c1d119530c652087bf11b2196c2944c2f902a1a82616c7bf11b230ae5208be5185314a42da886b02762142613c8fb0be623e2612c16b1451308e29188d89843031446c4c1f8cd2236a520ca4111f6144c47c4c1d893623ba60dc65b0cba232a60cc8d7118a113c4154c1790f219b446d4a4f90ea22144418881149e21f260ac38918270f0c1a74b0d97aa140a0d4c1a90dd20bb45864c11920a124447342e58276062a171c2e305ca24422fbc1690bee1512607c3c3078e1422500c51314011af633086bc981b10cc605c42111a92b0e2ba8550812b025456149df8c9e19144ef4c098c9a191409d8524980f16b456c4c058ae60f2a148c60f0b560a42601cac7171130062cf828e97ff121c5814bfd888a1fec0334bfb8b5a1f125fcc32905412fde1558302968f04245a34bf58c0e00c25f9c6410c72074c11347178e2e1b6a5b8c9930c79270614f85b70ec6200c4a9498580420d3422042c387ce0da2160c98509cd06fe248847881bf0b0c16040bf85561d94403881513820c0c48a8a25037e037c05f8b7094cb09cc138801081e71424079850092af183c4ab87f08c47188c5328b72945317cc51489d497e3237c5f7c5e911b52fb610b879892db1fb4331850b12d92b3e2a88acf0aa52fae31a8504857717cc46d42b985760ae40104be98ae61e5a5f3c39b0db1058e11b81630e692f9632d865f10cd2f8e0e28754895712bc255802096d714345b54be185ba22ba5efc64b0c8a0b7412e4bdd8cbe00925edca75158e2dca5cec65d17392d56100817a896312c425a802087970d2c5aa85350a721fec1e54bd987da0c8c1d24bd78afa15425eac0cf02292f4e2b7855097a312443454bcf8ae615425e6c5f310d50ab6156821506012f2e31d86390446105425b82c50d31280e320863b07f216a450184e28d8b0f943624bc98d1619ac5034bc78d16267c4cd4bc5818a21b25e1ca1f133e2dca5e0ca0714652efe2bb8550977b13540184bbb96e62ee64cf8b82975317cc5ad46eb92aa1d5c350869d08e607bc1ed86ea947f143451f44098b12105c22e850104fe09f4008840907260c7c4d84b5f90b208d442b45958b2a1a2a0c6c89b112a20fc44b818d10e12d4644a813b107d1ff63fe883c969b226c2dc88949557216c42b881f10b2238e16b85b681130224464849111c528065a68a008c2f113c0868617160529fe1008030831b16e40c64a398aba2d4210cc66104311b2e2b186ca8047060401149f58cc62aaa4edc55d14710ba62d582e8806f08ec01b49cb8cd627d2070c66501c116d62c88a7e827b16d409e460f8cc6272a306c66913b51306306802f0c1d12fe25f801d09810a8621082a095eb198c57a47318cc21cc25a8c50b16a108662b382188d9719b436549d98cc6276257ec5b915f90dbe32d836e969f159c5d444e18ad61382012c23b00490c76332831c9677198459d41e78cc6079a58fc665163d29fe32d8a7e966b143459a49ef8cca27ba39ac66b0e69020e2e98082827b198c09e411b8cc6046a581c6651605271633289c493b7144c4ed4a338cb628ca59fc50d16bd2c762f98b1c9477197451d49a98cca2d3a3f6c6630fd9070618c81c0835b07e459f4127824e06b23cbc9a900611c0e38187968b070b9c55141518b0605424fac65f13e92ede263848b09c5063e007818e976b04942a94bb3800e019a390c665001e1c844f74bb1854a1f125d7c29f0c312eb615582dd03be266a5d5c4cb13292d4e32f82a50d1925960af89649473142c5a949d982762c4c4ab8a3884370b5c4ec41e386060c1c0f1821a9753196c199849b06dd2e9e156868c974b002c1b44ba384fe09dc0334ba18012019a5cfca090d3d2e7624d868a9407280c3454b9b8a1615125ccc12502ad2e5e331897496b719ac16e850b0abe05ac5ad8544972b179c5458a5c9727122c4d08b91898e)))) (q (q (ReplayFast.packedGroup 6 0x1a2452d88989557227416c88b0943b226416c88ac8f5304ec4374759894e26c231fc1590d1e28cc526459f95562192028c68300a1155e2ab85e90bce24022abc9030be6241a185c57f0b120d42135cb2f11b1098e44185ad110907fe2f28ad880a319fc02841f590c2197c47040cb83b607d44fc405180a214c406581ff00120d1433d82630ae2161c13582fd983e31ea179c88d004a217a135c48505aa09a417982f704d60a5c17e8309918a197447042fd85fa1a3c47042fd983e20044aa869f05f70aec46e42c7858e233a135c25704d601a2179c75904eb09d403442c7963a2332134c0d501ae095a0ffc0510a62032c0ff84a7087e12b42b8826905ee1d6461e42698ae230f41348c4e84c715fc02841ff80a214c406583c708a9014633f805083f725d4620889c83eb167c14641db854a0a7c42d41b3808200320acc89512de22a2028c0cb061612b4253848505aa0c9c2ac80510b1a15ec60f8c510299014602880cb078e287418584ad0956129c24283270ab20d4400581590366076c52088e111be0dbc46c41db84de2c3c24041b385f60bdc016861104c609c42ab858e82b306cc2ac858b0aee307c0ed822304ee0c240ac41db85aa0bdc136814d96a225d444c8895113a16cc17e405181960f1c50e830b095a12ac21f84a7090a0b541938559005e080c0ff81f50f52076c19e8557183e07ec0288c5d0b1e238417e8be5029a1d62028c6b300a107ee17b81fb04e2163a0fdc6710c7d076e065830b094e0f1c25584ad064e15641a885890b1a15ec0ed82f704ee307c5cb41db983e29040fa81fb05aa0bcc1368bf1058e310440a81db11fe1efc0968c44988f196c46c415d98ba1a2c0ae88070ec61efc291889510fe22a447e8baf1099057662e815c861719ec1854b1b846a04ba4fec84f18a623e2185c32701960f1c1ab8c1b090a15642c4857b183e238462e82d505fb2904345880710021efc4aa8523184e1a7a0aec7bd10061a2c3d340cb8cfe032a07bcb1b04ad032e341867b0196311c07b853102ba321c1a2834b069a15fc13782fd005e003451e841b13fa324426c8457061532462b88579191f115c61e49fd81be27f2643c0cb01ee321c2bf85710b0e305c13b8c8b191127d6645897513ea2272646c909110e241457588549917322c469866510dd322e32f865d10bd32264308025111d2cae44b8b2b107d321e13780ca990b2274012886e99070f04190834e9903225c2f4889a8e5721e4395884698ff23d447888f310fa03f44254c6581be095a065c67b0196311c17d802f02ba07d40fd80f70a6231fc1a2834d001a320463284429903017c02e82c703b6008263fc2f701ee15fc2b8858718fb307c1368c7b98f22274469886f0cca009263ccc1f18df223c5ee886098db16b446e4c4b80b60102065cc4705f600bc51e84830cf630fc62c80ca988f00b451e8c4681970bdc07b853102ba0bec017820303fe032c00483810aae11541368c3d0cea19c41e18500986308bc14c828e81970bec0178a3d090630fc0ff82030a62003406380af063e0cfc1a180cb0aae095c2bf8c3d08361b324fac9f517ba2d7644688991116225c44d8b5d112527d6436886910ba21944358b5d10bd13be334890481ef1a0c33d80f7186227d4277826f05fa2c3c01781ff18de312c1c084570aae09f4185838b0b1d312e618826f18da0bf2615c97516a32f9462547ff96a221623bdc645116a236442388e111be237446b882b001e1ffc49884070ef515e663e848289df27d407b8c3105aa0c9c2ac8c7b18f20bf4017820303fe07d463784ef098a0be42bc858b0886010c13b88e1185a2f9440a86a7184e30ac3e18743179a29141248247054a2d425e6cbcd10d131f661f844298f730c463c82fd005e13646374c7984de27d2625c8ff0cc621ba4facc3105aa0c9c2ac82fb05ee00bc10181ff18de13144fa83810aae290460f826d186b30d447f886f0cc6312c3d34c7780be00321c0c381186527d661882fb18de131417b82d5064e15642c5857704da307c63a889d11fe22c443789f510a931d63508c2d102913be27684ef0c7d15e62bc8c7498c331845c14c31805a30c2637c0f7005e00ac6374c759866155a637ca3d18d7120c61f8c598cea110a619c31f06d1271e48485f312091ea61c583c3083105660ac81da890315f43d4430d916a043e22688d681fb05ac08740f78d06271c6348c43059e03f407b84810fea00c41fb85890af6130207ec9c7059e120c07e8c3286170c341854c3f807a30fa4e3c1ff040600ac62182d50cf6155c63589c705e63162185c30b0a11316660b8c1b064e156463784c504fa3162639ca4118361a8440a88130f7e200c3d387ff183931be167855909061fd42c68c5511c2237c06288da938f0bdc62181ff0406155c520867b183631a416a83270ab2271c1c6858d18de131460f8c4b0f4e09b461a47a791fe24243d3890a98e31ffc3464c6f983e31bc338850098df23841368c40938f1564193867b1836310c0ff82030aae290401582cf05aa1fd424184c5183e312c46c85230ffe2424469890b138e230a636c02f09b131ae10181f5005600bc63482cf0b1218fc3fa86b109b2120a3fac35306ae00243fa4c6987160f0c1ab4c67818e140a62fc01d003e0b4a621c381063e0d4a0aec68302b930d63ff8be50d42) (q (ReplayFast.packedGroup 6 0x22ac16e8880945f0aac53b415d8d060572487c87f11520b7462a48058b6a243c3a244c191b6211c45188dd175221e21a9c903119a24046298a2e83f721dc32e888682bb19ec0ae417f965e31520aec455064e15640ae817f098215ec2bb857d0e120d441e388050cea110c33f895704de09fc1a98c5d16a22dd424184c503f619ac41e888710fe215c3fb887092af19fc5a88a9b0cd62aac1a9883d110e21fc42b887112ae220a555c2730ef52a6e4ba8c9f1942225441f88591112179c14848058af60d441e385770afa0c9c2ac86750cfe018c3bd8277040b3174136880511fe242c42a88b1040a2e544844805988e237c46c884711460ba446e44c182fe1154260858b100a276660f89b196a230da402c58b04ee0c9c33f827b0ab21d6613684d5983e063417d8c94898311541c6c8e10703236c61088de8457241447f890b10aa22c444385e916b50636167881510361efc3e486d31656329c2da822a82ff057422a83270ab21d6422b817f0af615dc2be870906a200741e1867f172e317426284d5070206345a8830b04de0d5617c81fa86a7276443641fb83f6325a185cb510aee19fc62e857d0ab22a6417c89c303f7327c40a87bf0ffe24c40128866831b115c4ae867f172e135426b8031098a3174136805f04ee0be454d800d0bc62a7409689c3102a205c3df8a210a4e31ec47e417f82ba115c4ae84550eb20c9c2ac817f0b160c2c358801d0786140428484c50cfe307c04880f304ee09bc1888b51189a178c4708c2d102a1a9c0d887bb0f86250c3a18b2b05ce1ff20bfc15d08ae11543ac83270ab205fc38483510b1e0f0c5cb84c504f209f433f8c1f148230d45978aab1936031446f417f88aa16340fd818d0716057422b895d08aa1d640bf80cf161905fe22a858d03f60e2c0ae84570eb219fc0bf41fb84ee057422b895d00ca11543ac8063071632fa0aec455064e156460d83530b1216342bd815d06aa07ec32684ef0cd2240c47c88cd18a60dba1aac15d08aa0d4c2bd858d0b120d540c6cc1f04de0fdc65e8cc703190d560ae845506a615ec2c68589071a0d5400e8c6913622a64603417f8ab22a64662415d88aa0d4c2bd858d0b1215640bf832704ee0572115c87f05ce31520aecc1b04da19fc52082cf189205744028c9c82ff11541a9857b0b1a16241c68c4318d201442ac8277064e0d541368c17003e306c115867f09820b3c0bf84c518b6310464b417f936205fc28144558cf611524eac55714b2205440d86d308fe240c42788ab0c32220223fc7c911ba275443c816b108d11562c385710afe14c422a834d08fe10fc6328cba997b0fdc44e890512162154443820502d617a465e4cc797ba21b4434883b10ae05ac2f482e7197b27a448c4cbb894e15c461e4c6598ca09b465d447f997a11fc33f826f0b0e15c42bf8559182e31bc1674cc1890614041f28a3c980f3304470447f997a11542c385710afe156433f8c0708fe33161678c1717aa2f740ed886d191f21a441d885b0f6e215a603c571191d11fe22a8cbd0cfe09cc23f4bd5907e225c44d8859111222642f48c0688ff15c461e8443069a16142bf8b7508fe15e424184d717aa2c36338850888ff28f423f802d07ca2c32661c65f12e9330660b8c6e997b09dc65e4579883600b41f48578997f19c40794cbd8afe15c41368587197719fc641cc170aae325440a8a4f8e921c5a22ac53108aa19fc5278c88953319c413980f2949f0f0c2c28c83136a161c2b8857f0a62147413b801d0ab2317c65a825700ae00f4338826d0cea03cc2418c17098a0b3c54a8815102e206c3e48a210da631fc5958a4f194e2a6453a8b0715d62102644cc8b0afe15c42c38c1f191106360c68858996f23e442788ab0fda21a257ec90f0a4520165208c5d18a632dc402849b10aa22c448487a7042e17943de87e10c39201647b88ef1096229c402829f042e2bf2087c8b5021e231265cc39911c132de485849b11e9314e6298904996b095c13d806897732ee44b74cb392de267c50f4cb18bd2287a657c16b149532b634781db10b228944444cab83b6321c42c4ca98d1e1a2c52685ad113625bc45749e597062cc434e42cf991a27941674ca79132242447988ad14ea20d2652c6a1143b28742f98c9a992f2a4464b88989947010c12b450597aa1412650c89b004a21b264fc899004a21aa64ec89d1126126c4464c9b912e0b6445540f581f603d264cc2dd111103d607a848281df135c077848298a3314434e4c9793ba226a64ac8a3143e223a077c0ef0a0d324e152891910ad2cc659888ae9923223c1cc89f8990f0aac4444717911e21e445182d70e550c4e069831287330e6446b413f8e2e04fa633cc6710ed31ee293861d18af315c426403b80760032633c2d71141314e24d88f098a331442f488851022226a628c89710222202627c1450255311643f80c5110931064c881b097e30fbc51e4a9b801a2a6c6338bbd89ae2ef25afc88905ba21c202ec05d001928fe61f825687ef29145af4205913a0b9c44341b183620b9c10242cf913a241448488870be62462102c205112906c60d8887e840b28fc44c41b191062a7c498417f86aa0b3c00f8483018e0fdc0778007006205fc0d882048fff225444c87ff0a1a14a25cbc4830a0603bc2bc4b2f912a0b644544b0f9482148c54f863f0b6a) (ReplayFast.packedGroup 6 0x127c157868e82d305a42ff8b9a85fb0ef429142cf84222dba143c2b315fd09d62fe8afa843b04ec5b542199136246444242058fa6205a0e5c5e9110103d603280f483630a94117828c8213042436c418d890a04564d0869e81eb12ac22340ef8dc61ccc10e40df817e2422028c559064e01441e380df0ae215ec2bb857d01ea12b4253867f0d0603bc13b8b0e81df1a0c33f8b0f04f61dec10240df8cf6045402883c701be03bc1c640df8cf6161c02883c7022a03bc3418455067e002429883270cfe06340d881cb01be32d20e5c58705f906362548269031906c62ac848518fa0b3c0d88309195106c62ab8c1f100e20043e489551146287c595417d908e236c46e887902d630ea0aeca1511b90536422816b10ed045602884ad022a0e341a2815c822b014425384ad090a0c9c2ac857f0b1619fc341817d022a09ec3ac4115983e2d4408a84f10d3605320becc1f04ee26c208acc1f16a213bc656899f192904062d988a881eb15c42bd835681df15fc2c48356818f199446240a59116210c45e8875195e227a031c337100d0146028815d0012002c190831f0cfe19ec08084830d06018c07780c7014a03d42bd838c81eb0c9c3fa802d005606c430886370ab2163c54d826d0901029600483270ab214c419f85710b0e0d0c0c68a3f04ea029465a826d052e238460f89d516b9031e3418483018e1b341c583c3083631a401685310ae2161c51f82fc81df018c190800b0d060024063831f064e0d1419e834101de18dc2ac858f18d600b40158611090209b4137895681df115c2bc850280c70c840058683090600242bf85890b1615dc03187f506ae31a4052801f02ae02bc0778c5f196a2762077c57f0b12162c2bb8559062502be35880ee80c715dc2c5857f0642002c34184830012031c1938559022a0864057802b01ea05f413384d513b2116c03140af8aee162c2bf8483015e30fc0e5801b0f3e276210cc27f04ee2dd462c411588ae2faa080c683022a057433f8287005e00ac08084d88363317410c890a831b15c42c389f5191613bc327866907c623c4466844d06a5040623f84c5001600241938101061616342bd8c1b098a15641aa818d045609b40d8430b983631a462e83270ab20d5c185857d09ea205411544f5948213d2185c01f0b1e055c00e850918be32d433a830a8a1315641aac26f04ee0d52080c47f050e0cfc1a1802f0836161c26285590ae208ac40a881b0f921b4c47087a711461ea413686750ab22cac549829f0ce2142408083028f53238460f8c8b10c200945ea47a784ee322223fc287005600bc23f84d886ab2d4462e835488ff0a1c017833d0682106c015867108ae1ea42844287898a0c9c2ac8bbd13b61ffc5898c1b08fe15f42ab8c1f0456237c3d3888f11ba31cc40982870f9e24e446c447f8ab22c4c23f832711c209b454d4b138b0e15c423f826d18791ffe5de84c5063e002c1938559068a0cf458987ff0afa238411588dd102a1efc2da88d88fff276c2ac858f090209cc3bd826d0ffd2c4e31b89db0b1e09bc2404b0f91c22a6e5a88c5d18de193446c8523124e202444789fd96a621824edc3f50c211ffe5a88a9a8433242446188d311fe086447b46378afa0e3223fc31f0016120417c83270ab208ac40a881310321efc3e488030f6a323423f8c5d1836290460e447f8ab21f2463f847f12060f8c4668c5313d513d63df8c228457307c61041b198ba205440987bf100605fc47f81b111f905fe0bf893110d506c647d8867145e22a20c6cc1b13fa316c487822b018a2c320bfc9311626214208ac67b02ba19fc34181150b12162c2bb857f098a002c00483270ab206c40bf8357003a007c62f8157196a0632278cc5512ea20543df87fe82ff19fc08a8683036215dc2c5857f098a0c9c2ac817f08b613c426a417f8cfe045434181b10aee162c2bf84c5064e15640bf84f184da0632277c89d09de25d20c6cc1f11c230b440a8c5482ff29040bf8a95059e20540c6865b0f7e018c61441b18aee162c2bf81b08627306c1378277182e0b3c4ba88991116225c449889513b622320d8c4c50ab209bc13b8c170cfe2d444ba8899112e20fc6128870822b19ec0ae867f00a21a0c2bb8c1f09ae162c2c4857f098a00241938559062613d427887a918360d5c00e863718ca045454c87bb04f60b3c0d88c748c6f09dc13786368f53002422180cf1746024408a43138d6215fc262831318d219d4284463798e20b3a189c577183e1ac426d832708ca10ac22b84430a1218dc18985770b1615fc2ac8c55102a204c401875311b21ea432d8b5104da0b3a3d4c5590aee15fc3e488d90f7e29042c585230a52070c3d4826d191a2c3c31f85c1004d1ea646c8c2d0f510c4e1898ba2992f22d4228882a98f722ec4658451106131c660d8a4111b230a43dd894311ba211c46d8aeb10f109d606f8a3f04ae029413a4a3f839628fa57ec50d15fa1d125f5cbeb0a0531964aa8c55994a1a7210cc50d0bce0862626c85f02762112624c6a1188227745864c439152266c43f49db8b66276a620c8ad1336220a3d3ca410aae1e9c34e84ef0cd2240440288f88f4f205440987bf100631c43d34c378b66237261ac5f311b930862ab869c97c3220c16e88ac975327742f38a6e835706ac0954b97845a21823d4c7a910a92c365f088849557))) (q (q (ReplayFast.packedGroup 6 0x15862b08903109e15b445e4ac790fe220c2d5888480eb01d4555807513b22f82112c683044927a64f4869e85130a24347412382462c0a4c3c27f08c51a963c8870d086608e411b898680eb155c352405780ae01d402043e387c62332531c5d314c52aee00e801b0bbd2ab600d8153127925a62038968813f1c2c04f49f784e6221a4b4c20f0c41255e2bf8b76876b311444341e9911e21844ab867b03d2307c26283b513ca204c40188c51146238446f865d053e29dc5ab43b58d6215fc1da88e092af19ec0f48c1f098a306c45188e111b22eec2d98b5691c708d455d4225804e0894250c27710c1108e1c48534844b223c11288c4883b210407e887286d7238c415422583d219ec60f84c511c219745564027883a223c33d81e9044a238426282a5004e231413f822f105609bc43c881112d22712125c01106d5009e11d8c8b045e307c26d8465004e228c4708bb905b20a6425084a317062054409873d0e1a200c3a98425084610bc0dd828d04961b6c08e86c28a13271441840278476322c11788a111a60a645dc82d917762e0c1de881310061d4c013441d91b6144c5ab422591b607a4262823b083a089460f88df0bd21a7440988030a122c424a3cb610d15089660f888f04fe08ec33d8c8b0d66131460c88d711c232e4648894712ea20041fc82250b1625544fb8640883b307c4ab8b10878b0f1420e4aad8d0e32e454dcbb91145255e33f865f0d0e255a13ac55f04e904c62af81308fff19ac3ff43c78cca0f1a51fc5ab1729032e11d80ca8ceb19d451f41698cd205a207ec56301f906fe21081be835319b40d442758cc609d23ffc2dd0ffd2a6660b8cc6878f19b41e34a8f982e32f2247c669091d10c6334843082fb305c0be40cb845e032a51fc26f15310276334809c83c3156c0f04a298cd228a2204c6b30811008e11d802286a7196c1a9430b8cb60c2a4f6c66d13d905a62af8168850f197c14340fd8cda03f2382c4510e0917de28985f6941719745e846b78d6e2f2a4fac22f176127663348a0a93ab19b465749d188422ffa49fc66b15590c86190893e937f22e444f885d16fa209a49ac2d9143e2c2461847a991460b643d4491b8c862a2420c41e98cf607a2319c96f158e29d22b0c6330aca158442946339182158c42141e983d209dc0f4826f191607a4470827f07ee2314447887910c220ac17382a5009e091c39c891b0b6b09f4395448f8be6123c409869e87ab236c46f88470ac60f520f4c8e1111e228c2da81e9137e18cc33f8c1f126926fe1e886b1111e0ed6451863304da09e460f8a4f05b20a7c3b28807102a0c045b9869f040e16a41da4935937e237c61a893511b926fe48089030aae24d62d68bc283d3322c60f81e904e6231444788a310c224d441541e987ee307c462888f10f2228c43081db05ae07a405f882b0e920a04395493585b224d22dac8e10b6a236a4d0c14b127516d644788c511ae307c33f88a3093619742da896e92af16d425647ff846a1ffa49ac29f045e07a2486c279108d009e0dd8027051d242628588d8900b232c49a88ce87c70f8c46547ff817e1d244e841e9809e03260f480be807b00f406480688feb2ab441e40e1931203823e6c7cd11b10f4633d83d08f53218444788c511ae228c58f882a8f4f236443088a3108e0a4446e40c7818e21823c5ca59111d1e2656f8b7c8eb3048c21943d187a2236a1eacc1702fa24ac39543d191c20f543ac83d10b0e31e23bdc5e912151d6613683d10b0e0f5433f827719051b362538457088119be4cf8b9c8c67197446241d1839e074412b463186662c6a1e8c3d507a223621eac67f07a913d6092800c87ab162c2bf85890ab229041ea866f0d6618c4358805109ea225c42788f911e2240445e89051156196c2d9829f137e2dcc4028869101a0ccc36988cd14ea243441944f591c20f5431880510d621acc337857f09ea1104242866911b2196c31f85b59002255446e85f319290f5646d88e111ba15fc46c86690cb616cc2f9888f07aa14065e188a287ab15fc2c583d5111e19a413b8c2a89eb15fc2c48559118a22d446c833311ba306c2d984f5100e32e434543d587aa129c22b8501088218cc02843d587aa15fc2c485590b6a225c47c8901119a22f448288ab06660a7c40245b58afe0f5447088d91836237460f85b31146223c61a8bc287ab236c137857f0d9a162c2c48559182e22d447088dd118a236461a833302fa0f542da46cd894e115c13f844304ee11045ba8cc08d3717cc45f46718be6233a31bc235053e2dcc16b8c008bff0fbc1d345ed920622bc4428caf10a515e648088ad110632bc428454391e6043441a43b990fa21dc42b8b0310410bf61dc82fc8a63219c28588688a13324443044f18a262a3a0acc1590d161a3c5a685b9053e22ba0a6c88d029a2a8c43b44ef846a1e1a26cc235051d13560ed868c81eb006c07a44ad91c232e4451896f111d120646b88e1111e16dc451447f914e25bc44941e18f9628842f68b9b03c2187222acab506bd10c648588b119622272205c823104a25bc41c43e391a2031446943d191be031447043c7845a142c09d8aeb0f8e1ef439d84310f0d0d5e447822f10c10d5624e85c10d150d4e2e182a70d190d0e3c589110816041c273433f87a2150a189c78908150c2e2e18ba6855f132c26689110d82) (ReplayFast.packedGroup 6 0xfc0a585bb0ba216a42bb827b04da24f44dc800b04ee19cc3128bd302be04a413480a300ca110a051c93b17d2235c03bcc1905f201dc34180a30a1e2a9c15f82d509521a8203bc2f9118a223c549807715460c24439888717b6208203bc74710062e74470403f84da00fc03b831f015215dc29a862517a6057c2d486a9015e1ac413b827b01ea1a0c26981fb11c1134e65780a883f7231424d8b9d03f603ec40340f591c2231446b88a310f2235432e8b9280ef15dc13c8076815f02a401f8577155a020c1a280210ce61fea054c03f0aee09dc13682790cee09ec03b844b063e0d8c1b385390a6a094c4c980af08ae111c07a8aed090a02a45f985e305f22a9c34e84a9903207763da818d9056235c4f888a2815f00fc2bb827904da01dc18f85390a6a264c2e885a9049e094c4ab836706460d8c33b844b04f62ab413b846303ba154430386270062044405782f90bc6134c0c640af895202ba0c6c68510f623b446388a50146197416e818d01b1134e2f184650d0a028c52980d905aa121447088c518162e0434f41dd807e15dc13c826d00ee0d8c13d867708c6136c18f85390a6a264c05885d10b52093c129844b04ee05ec0ee80a909ee13fc06c82f9012606bc34188e1118a228c4238879116a2354605865d09220b745c08a0b178e0f84403880d09a21e4436982cf09a517fe4588491114106be47088c50cba08f207dc2f90e9203e6447805795262a8a01fc57704f2015c136867700ee03e422c845d06fe2b2c01f40f985860da4054817b184500fe2bb800d04f2015c13680770cee09ec556827708c6298c010805b06fe0d941c28539049e02a40188bf30142178c17c8c4b00d603e4078803f196e0362054c4f3135d01de3948c8a80af1ac43548577001a09e45568277015200b40158bf5003a0284625805700d603e407d807702f60be42a885530bc6180c31285ff06d206bc4c682bf0d0a26dc65bc48503f6325440a8749127e223a5fac0a9005600b42bb8279155a264c010853506920da42a9826d02f502a62bb8279155a09dc1d28bf50152264c0108535069230cc52a802f044d2fd62a88c2317e90e96645860518e902a62bb800d00b6007435482790a9a09b413d817b00fa00bc0fe8041014e02a41d286850b8e169a0fdc87d10e6221c0fd88210c6621c215fc2bf0529312e0508c4a8e071c0c0474cb18cee32be35888d6990f154431e84f302f51f164fa8c870f8932a643e84c710f527364e6866b194931266248c410cd6221443988710bce26f2652cca510f927361fb89cd15fe329642b882110e62df443849cd90ca229c43e82dd13992dee331824692ef2b7c5bd48f7809e114421b46f388ae316a31bc6a9193a246c34c81cf03320c3c113435d824a2b3a0f3c13b0ad216e40f3435b86b60d7448945198d6625da287c08911da23dc24388d2874f143c28c85c48237046c11885c50a361e1a064c2ab01910c0e32d8b7285fb27844078a58847b21e44478637114506461f683a682130c04181820b021104f60c88552826b1ef45b58135027a200c2868a330e8a0bf411e82b30f0e1b6c55486f28ae715cc29a4c9d994214d401781f7193a18e2650c5351512190c64ec38915d9326e4e1899f19592846155821714220c020c1c2ab0cbe0b7451280bf101a1cf43a486d3048a060c39a4c9990e22d4c42b47798b7a1de24d1c9a304b532462258abf021d323626a888e8bab175431e4c8b8ade153a50dc8ab117a286c4274b2b965623c2644c12902f5085610a85b10c3931f62d882130c3925a65bc896885370a6c3604c758ae20fba437c10507fd07c6435886d14ee21ba093c1f1024d05260a485369217242c42a89e1116131ce2978050972b0aac5ca436f8ad20dba2dbc5b7105531c62dc88de98df25144234897996e225a635c4590b1a19da574c7bd080e2ba24a5c58512950a2632f828898d30da41f74c6592762bbc0aa801f069d316e355867698af315c1804b4f969e21fa504ca090d3930ee46c85b90d152f0646e88d918762f0262cc8b105ba221a62ac99b11450fd61f883f50a9d260634785b91301314e17c8a0689e707dc0f9855089db13b4279867683fb07e40fe8550988b09fc22e839304fa004261fc5b911b130f64e5869e9877179c46f42058b42081434f482f974620ba616c867045a21fa614c2dd13d130963d388de87df154c53f854e87db0fbc1f6854e984715441f985528d371a6c45e424b88ba09f413f824a97372e6c41c4c1d8a26168a600c56313c10e8e1d183cc97d72414443886f10aa1dec116816b13d12ae61168ab897ab16cc46c4bd18d42267c34643c79156210442d88ad078e21ca5e5c4f70ced040654f8be105ba0402589cb13113d2f1615588609777075c0ad4bb18b1625220f4c00b15dd009e1128683004e12840f44a2991ba28a446d4ba78d9623725d1c22d13892e6e4198837018a20c22abc5570d3d0ed61da8880972b08b41444b6f90d221bc5e2886696c31f244f646718ce223325aecbc907692d360b588409657224c453887d13aa212a58fc89d116221544ea88869637190c31c81f7044d2c4e45d88bd0d36210c5ad887481c3126c0708a249137226c55586a0961f0aac0ef4b09961222cc22788269613113422988289137276462045ed8bda226a57fc25d127e326257dc6f7103d)) (q (ReplayFast.packedGroup 6 0x35401f8441067a0d1c33f81910d06134c46c80db0126120c26288a3111e0a7c12840db91b2196c11e88dc80bf15dc46a84430882036c02f81d10019036e13d80d5007a00fc2bb8277001626e4567815f11b20be422083c906a2007c1e182270c7a178c301868309a61e2c40a881310361d2440186d300d2036c25c874481b7329c34188e8813f15dc658408d84ee00f4242807701aa00fc07d809f11c2235c17c88a30a7a21e424e845908960b7446c884716b222d432d856b001e036c26e84cb011a1d9440382cf0f32082c157408d801e043437f87490efa02340b18379162a0dec03783171569036e08686a1102a1bfc651808e813f01dc22c857704ee00f424280d5007e0c0c005872d02ae0c8c1b381b5003e075c20c8c870bc6181c301803101b6238446b848b11aa116c46b848b093a127c17c84850d06236418a80930906131415e8689149a325428688130f9e168c14586c7013d0c5632d82f9192a206c3698ca7047b16cc11e4303959e2e6409281cf03ae295439640fb8ce603ea161c00b159d0af617c845b11aa1a0c33f84d311b2094632d86a117a2206c2d986d3194d03ee03b8459007a00fc2bb827704a20af407d83c90016074618f872c81f703ec00f81d112350af603b8485088d038e46b80e311c103ee58d83c3123613cc11340d5807e15dc13b8a5f0d52116406a82c904a21a542018b1b0786111a06ac6a90d3217644bc85d700ca111c3cf800b06a1028e2638a17172101ee23f8a330d0223ca03bc07704f620aa03bc0770d0619f401e850f04ee2a9c05188a300fe306417c810d09ca1eb44aa892f10f101de01e803f0aee09dc03d80770cf602a6269888f015202be46c8661118902a64518aa705f221e411a88e3133609ac40a86030e92268a03bc277007e00f413d8077014700f446b407b89a60be432481fb111e19ec47088d700f6231424d8633114501ee43c88c511c2223c32b8649084a126c45184ad19662ee440384cb099a1d2437c4077983623841cc882b114618cc447403d807e15dc13b86b104f609b413c86770896117422b803d0012002c05482f900ee19f433d867903f6028c46285a90bb21a543cf8043015e23644238879116a09ac330856b0c6101de2bb86b104da09e401e800b007e09dc03b86030aa2057c0bd84f30c7616a4340887911c203ec447880711b20c0c4514077807e15dc358867708ae117413c826d04ee0c54341807b097201da03dc5770d6219dc22b827704da09e401e800b0e5a0c54341827b007e238417b8c1b06ce0c8c004807b0586178c3038031057a024c15f80d4858715440af817b01f6223c2798807058618ec2d4868c862b00fc135803f0d6215dc13682790cee112c22e8457007a002c0fd80a9062a002413b84d90946178c2a8817b09e61f9431d85e1085a076465a44d990ee21fc41e8875019e01dc2b583330d7a0a5c65144a3889607ec47082f91836231446c84a3113e22dc45f82dd092216cc08a44a38946204c4d288a289470ccc3de895915620cbc60684a30922212421e891d0a5502a601e85770d6209b413c800b0e5a0d9c13d800900f619dc22b845d007e09dc096824f04a6055c0e881d70c76190c2f186070c0613b427b84ff00621a64054868304d623840fd844b118a236446a8491116a0ccc51b856b108d02a617b80ff012602a215fc2c3111d02a615f80a8897321cc5a0888685870a7c45140a981aa01da01ec5770d6219dc22e827904ee02a401e8bb50aee1ac4136827904ee19dc22e872d01530da4161802f015100f62bb827904da00f439642bf911e228c14f88e081ab0be406a88130f150356401875314b612e203bcc1b10ee21fc441883d10ea221c067856b06662bf201ec57716161ac433b845704f209b413d803f04ee001c03d854f0aa6178c3028a7f02be04a403b80a31836035426b868305ee00f412b829718be064415e8093057e134e5498b5e857f0be415f84d310e6221c5e1887089a701a43a388030ea6136425cc895113a1d1444c42bf85f2033c0348749102a1e2a15ec4d7090613e407f40cf953e221a034caa3111d00f601e8069019e03fa06ac03f0aee1ac433b845704ee09ec13c80070146306c13682f908ba112c34280d5008600f403482bf05aa1a7c40a8791057a231221ec8e511da16cc47442bd981610dc21a82bd05a7124446a42bd91860ccc47f41fb9816231207ac3330d79035612b80f7057a0352051c0a304ae0b2420180d5882a2c6a051c25100d2035434c40778bc615dc358867708ae1174225827904da00fc13b85a90c4e01dc33e867b12f2175c20184b90222095c2838043098a231417c8c0b015e2a4c35388150e92015c43f8883107a028c43a40af912a222c41f889901471434199856b0d7901de2d48007085a32d414b81d905a61a0c17c8c1b11c21a34403880910021e443e989550d3e1a7403b80a311b2231445a83331819028e2488467100901de43d82dd114900fe2bb803f0016052c2dd80a31916189433b807708ba115c49d40778aee09dc0518c8b007e052c2dd85d10c4a19dc2a9812902be178c1d285d30b5214e413d826d127a235c03b82f9029610f412b80f70f160a5c40d86d31056228c37b888e814702bc35880a2815f15dc01f814b0a7209e44dc800b04ee19dc1bf82c306d202a63028bf28147) (ReplayFast.packedGroup 6 0x77401586070406080433d85350a6e26ec193812d0cfa054433b844b1942115c22f84f7183e02bc0fd8c150d32002414b82c500f2099c26983f710c2091439c874112aa1d443748795187210cc21b86a7009e2094416882308d230c20eec5d10d5215fc544863b0c8619e429a81510cee184c1c48ca108ae13dc0ee43d9840207cc31d42e99942105429b423d8b5615a44f08a3f0c8a1f843e78b3505d20ebc32887df12aa1a8c1ec89390ea6200c268846708e228cc2c081a3051e08f4488458191c215ce33e888e89c70a44430448990ba2cfc42f440b8b02298a15ec2bd10510d3e16c876b15be1e6215bc6d10515031e272886f09c502be05780c7118a197415b88e08613002c4d04303965624ac63f42b784da0ada166c48711a90ade13d83030cfa0b34462865d0cca192432288d7111e21e418482ff0cf619e456b8aa711ba121c4ee85e710261d4c3b687cf091a11cc2d189d3073a0ada184c2cd0606235c41588a30cfa223c17389ab0c8a267440d86d317da2432181c2790d5619e433e82cd0c8a211c44788dd0bce0c0c2b88961129a09ec1368277116a112c41588a30ada003c50f82fd102e16a45c2837686070b3433c88dd0bce19f44478279108e191446d856304da21e40be82e70f96205c4ce42cd91be02bc1848151018d04f62bf85bb0ae625fc4b0838906fe328431c8553027a073c27a815483bb102c354857f0cee174429a85370cfa1a641668637069e0c0c18f819303b9102e354840b0ae9105664e81cf044d05460a885d104ee1aa42bf8677155a10546508c9d044d0ade3608ad50dbe1d6c32582b7051e025c24445a38c8e16c40d085a28913192c36b86df09121b8c3ad81a3056e0a3220ac6af096e2c6c34c84150805016e02d800c8baf0df4609440b8aee174429b86a904de09dc13e86b712c2181c20581e8860715dc2e885370a6a0e9c3548961007a0a0c0f4817918ca055418f81d5039e322c34c83030c85174e5778283164a014c63283671865172618f80528b43171c56d42058c8a191c1024597888228f4241454b88b20f2a093c6390c76104419081270b4d07a66118553159e30cc0f444f58016001c27a854b0a6d15d64c3894c867f1b5434542ad8ab617ac19f861a84a31d9440382ad171e09422a1c69f133e135228ac80112aa1a9a27fcab9133513ee1558b8c89f327cc40f42418cca1efc3c8870d1282090421c44ed9182291c47e44eb8c2e20aa26ec7b309c50a2e203828a89b3131c5e444af895e009a261c4570902110c5a5805c897308b44f744ad9416128e4c48a3a865f19742108451147610cc197804d008e2a1a24fc48b0daa29b21c7c67f17b2169a0e4c51515e105160a281c9189d0cf61b1833d071d12760bb8a9d0aa11206258898488ff14dc29a815312e111ee03284b508850fbe1fa83ee833723bc26388e4827b066c09e443d8aa2308c30843bf8c06007c2e4863d077e1a042d381ad01850e9e22f8a22815307ec55388d9148629144e188150e1a223c28588db074e02a2171c82b108e22d4462870511b101c611a861b0c3a0ff453882e300e224420f2c1ef03c908e611b82390d860e7c23d442580122ff220ccb1701e505462e88150881704940bd41ef8d3a07bc35043a78aee15f401240998276198c25980f90882010c193809886ef15b4367877f13c62a141bb437b90e612e42698b270f150d462c2834b12962c641ca84fb16fd0ca6428827111050c5645288490fda2392181c6ab0c522f2a15ec333104d0abe3c789ea8537196c2dc8a6c8517043422984ea84a31de4360423f932a17f41ee854683bb15d42a941c9839206720ebc48708420c720e8c16b0d3e27a40dfc8150caa2d820c8c22f12d9046e09d8af481f7116428c40c98cbe0b7411680c881f312cc22140d781ae130a060ca49113a08d4443407784da01da029cacd16aa154a01ac39d0bea1682001c80312b2108453c868b0866071406083bb0dae1b1c00c86f50ee61f5c07d800300a608fc07c83a70f0d000e00180350e620ce207dc959084210cc1dd876d06660ca42e280f900a600d401987870b2e06fa07cc95908660eec4d4811b0d75036e63986cc8147115c4ae409f83ba202a03dc0db007e09dc03d80a3013e2362051c27b098e228c46a81911055027e136887904da0be406d857704ee027c51980a3102a1d2446e86030aa2057c0e880f88147270c3408c40813f20044aa8c5480f709b403b807b08b2027a03dc26d01b600f401f827704a21a0c05188a711de21f403d880112aa2a9c4cd40a384ee00fc06d826d04a21a0c13d803d0d02028c07d8825105a2084145883481f703ec4398ca910ea2a7c0868453128d03ee051868701f6229421e8aa7178d03ee26381d71722227c22980fa83af204c40c88030f6a28cc0eb8a2b117d028e45488311176239443f810d08a6028a145c5b317250946136827b007a09dc128828b01b600fc13b867f0c7d0a2e40686d31056134c343848084a309b413b827b01b600f42698687154e0be44e188131036200c3698481081508f614e829a84171a0c55341d78a8622b20e8c68111b9064631981578d06223a07dc8a310f206344c1899a81b709b413c805e81ab122c046c68311a9017e242807701aa2384046809f091623542428077011a027c245805f05f209ec2bb8277007a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d1c3a4880316a20aac34682dd17aa037a020c22d0e6900ee16e885a800f03fc2f180730afa19dc138827d04f20a0433d80a311c21ae430280070076154c2128ace80770be45a8815f00761314629868309a60fdc4f480cf193100ee0af803b090a1a0c0348cac8077110c5ba8596800f03fc2be86770cf609f405186b90c56001c0cb854d0725001e2be807301fe19dc33d827d01461ae4315833d0c5a24dc138828111c2178c13c8b510aa605cc3418007001a00ec0568117090a10fc6568041100e203403587490da62732003c00717fa2fc41a38383028a12ac4db802082e715f403980ff0cee19ec13e86b90c5a09c414088e10bc609e423e811682e30be426985151959045e17c8b510882110c1c180430d0606740968c9507ee205440d873d0da609242cf40a381fe01cc2be867704e209f433d827916a20a0405186cd094e1ac40218b7517e2120c34184c507ea276c26b83ef07ee05cc0fb8c33070606740968c49102a1cf4124886081ff01cc138827d0cf609e42be867705020d9c2ec8369006215442a7815f02e206541b1800d015a03fc25384d70b2d03fe33b867b16a2238435c803b06fa18f42d48683191a01a626982f9100e20343a486d300d100ee00680ad088211143fd803b022e1a0c23e82f701fd0da61b28555032e0e4c206840f0d710d9e2be840100e615f433b827104fa19ec13c82810bd6238435c85510a9e06541b3802d06d21096619842486cf00c41b38a550d0616a41e483f7088a010c3e288608bd7028c36684a716ea1c245de848280e70a0403945d98afa1002039c27d04f21a0c33d827110c2134c17c88e1118a0fdc451882b0556013c4e287c50e7a2374039888e8ba3117451145818aa2065432045438a86223a294c99d11b91496327866b015221fa286c04b11bd13fe326866b10ea22145a7888689ef19b42f48c2883a319b429e885b10762d2416e81d089c308b433581828977245c15581e7100d128e04484a3144912de1738b6689132c240578b0308660af441844718862241221dc86b10b621b4431823d10cd10563b18b8a87132d1c24989230df90bce05788cd0cd20bca198c7e30ced05460a888f285cb21b4244886682a30544467418b815e234442288cf119a1b2c43b4151906a23a44e8886a80f320cc47388f117fe21a202fc39d17cd012e03c826f0cfa017c2bb8c1f02a2012c02f857703150546136807982a219f413b805f0aee01e433c8a4107110b8e40e833311ed084621582668323121c46b418f91f2063c45e4151809621e40a88860831f21a442787051065012e33d804b03f5059647384211199026645b84211165012e025826f0321012e0c8826d032209cc33e86530cf6017c2c485770b16156403c80990896115c45188d911aa22d442388db111e20ac43088d7001e04ec3f6810d0e7e1d0449386cf0e02318c172818f011e0cc40b2821100960b8a04cc19104e619f402f85890aee162c2ac80790cae194c45188d9116a211c46d888f1056218404c813b0fda235c57a873f08a6043437e8927135a27ec6314191832219f4329805f0aee0e262c58559114621e442388db111e27543a587cb13da19e461a4191894209fc33c887900be16242bb858b0ab2064445a884711b62374415813b001e05ac3ae8aea82a3017c2bb867d02a20e242c5872a87130644331805f0e8e15dc60b822d00f219e45208786832301e446c418b8b1601e446c888f10c2228c423819111b502a642b883d10ee2084382887480bf1aa433d867d0cee02a422b845b154e017c13e827104f204f6269888f11ae20ac43088a310f225dc4cd405f8cf61aa433b80a908ae2a9c22d844b0cf201e409e826d04ee236445188790982266c02f84a8827b01e443088d900f219e413586630d5219dc054845b0cf6115c09e826f0cfa116443c888f05f20fdc55382e7105622d4423856b001e04ec1c4874703161caa1c4c7bd0e7614a42928249064e16a4021844714a212ec111891a83171c74409818b12ca1a9a09ec6a90cee02a422d845700f219f446c888f11ae20ac43088a3058a211a054c6a90cee19e433e867b00f202bc054845f04f609fc139828111b207ec18e885910e204f4444431d85f225d2171caa90db50b163f6897d16f904f6335889311222264263850d09fd02a609e867b03f602bc33c867d00f202a413e827107ee0be443088a310562314447826b009e0a643748920815304f433d81fb015201e4133c2e310c104f633d81fb01521aa433b8463015e19e433e807904da00f413c887904ee0be4520888f046a04f2054c67900f202a4136827904ee01dc26088d881531aa4573867d0cf601e41338ae704fa09c4054426791b2223c430822f108e231409d88d511ae075c415420390ca216457d885a84032364331886081530be4054886083bb215c43f883d10fa2cb443a84e110ed0546173888e827b19643a7871680d301a465240798afe1aa433b81dd089601e42bf85d10a6e073c0968535064e1aa433d86790cfa05440cc815505d2002c137827f061e0fdc34c8485087602bc4da813d05f207ec10088c50eb2080c435851310d1080e18e88d6840302bc41488351066144c3ac41dd80f215fc2e88537039e14d43548457096e1a640a88199061e055458d800b182901e62e8857f0d5219e4321863b0bc6) (q (ReplayFast.packedGroup 6 0x13b6170810317ed121e24384ec822f196c4558c1711022aac08b45338ae214d21e2c5e716690e461a5858508b20e541c883e7078912f657785390a6a04943128a26887f08d423e42c994a20b2421f42cb80ca0b2c223853304ad10fe528815304ae29440a984bd0bb610fc29d45eb88960dda2eec92b07451766434883b10da158c0e845d3846608c4489419d829e06722e6c0c50976213a2e5c0af173e29e4178821f175e21ea0e8c86903a2215a2d9cc5917d5167e60b888f190a00940ed8c8e8987130c5d9844883ff16b40ff45978276211a234c65b0b722dca21bcc03014d06864308357009e0a644e287390e821d443ab879518620a3421a843708d211b40d081a517f113be277887482ef07a42cb802f005605dc6348c75063e2bba2cbcae303d10cbe248832e8aab0ccc2d98c0d0f8224c22a6c68310be282c431454b96a2237c44788e111b221842dc802516a6201c42387bf0ad23022001c4910005150e5b4868e8a83116c4bf40ab81560a5228ac02700ee1a0c03989b08a0f30dc46c450590ee282c43d45038bfa254226cc4d105c21a8226bc2ab14f113263558960896f115c51144b588ae25aa0a2c48308b60512258c45704a6054c29984b1089112ae29b847f02a6052c16142db85b6040c182448388b22afa1bbc00f0d9e0ddc57286ec883715fc4a443c5878a26321f4c66d0caa150412f40d38d32034c33a802d883600b41f4850488fb05ac206406380c6245216fc5f105be1a7a001c959000628ea030c49708fd016603085db0a6a0d341a280590041052629b847f02a6019422184bd09561a1202cc14900b111c63818434826b198c09a443d8cc21a9205fc65f017d10c63438b5c871301341c441238cca048a07fc65f01fd0ab628582ac819319ac0644425982e314203acc1700e9103e60b889a881b19ac4f440df8cc2037a11ec5e7047910063358afe80af096402b43f58cbe2e520ffc56303fd0fbe33588e2876719ac25b40358a2600d21d1c66d12490e0e3308a4686fb19743bc43478cba2d8a053c65f145d0036053800c81430284006405980b2003219ec829105a29e441c42f190921244422421f8bfe2292107c837104a20745c48822841b172c2e385a9043e039c4708c1f04fa09c4106411391aa20ac256804f10c103ae07380eb043e125c2e685cb0b8e16a4178811304e2083a178c0e704e20bc2179c65f10c10bc660b821f0cfe172c2e385a910c22a9c47086810cbe314440988030f41083e4708c17041b218443c88df11460b7419e40eb8b0e152a073c0e705ee03ac2e385cb0b521584340820d120a1dec218880f121508362e38681043e31e208ac69d13ca3202075c26f068d039e2e588e1068e19fc10f85c70b52039c436886310d22d2441d885f141620245108c0104de216a073c0af068e19fc2e585c70b5203ac1398585022a0bc433480e717ba20dc475820d009e124450588070f221cf421c826f064e22bc107853885e302bc0b288e7033220cc505804f100e1e4439e8439064e09bc29c88ab041f04b427d40e78b0a09cc057867f092e02c42e585c70b5219a45ee820d04de039c2b18849044220744208491100e013c15587910e7a090c572843881cf17a43348273015e2b0448a82ab15b2201c4008a6914ce212440e879112aa1244027843901ce1a7c1d982e1041d083621086811121045610f85c70d020bca075c3470b8e16a42b080eb11a2233442285e915b21c3a075c5c70ac202bc1a3867f0b520df42488a0b10122004510895511b6237c42385e904b22b6430e820d01d609bc45540eb8cd2039c5ee81150d3a03ac178437d91d6212447385e915b22db21b4c6b5123d0d9e33f8aa6868f171c2e5821f0d02301a1a0c0791199044e35a84b508ae044c151433d922a20044aa8bef0d3d00ee01d88568647236c2b1884685ef16142a542c3896a130a15dc2d7138104ae0a5812a849302bc46988c7111a20a445089c1119108fe43c82dd114508a628186730a0d088642a88451416212210fc68104ee171c136827911b6134c60b8a4f102a1a7c0fbc5e911bd069e42584c71091066660888cc832f241458f89e708e10626642866b110d05d6592817384fe1ae20b8c5dd041a29ba0b4c0310c121e5a0adc48b09b1046e116850b0abe046a077c55f02d61c743a387c7102606240748169047e03ba08bc22d022d0516372834b0d2e176c0308448822f04ec05f410184e625341408571167a116c13d85d315c207a207fc98f048902fe05f82ab1505037e24383330ad61f6a067c76f0ee61c9c37186bb0032069c2648429091902b6004858e81472d0c478406980e6115c5d88008800f001c15d4067938e196c6134041988e2382004c67b071a001e13c827d00e60a04003845908ae15f433d8041058609c4339800900ce0024009819d044212ac4708b51014616a4034810109560be40108551159e154c2f1893706461a7c4db88130d061314401817111b22374344874481472d442a885e30d06134c17c854280d31544567862f06820e8a033c1991776056c00f891a80130b0c0098069033a04b40ad801b11c22d442a88acf0aa6178c004831f00ce111c2428c5d0d16201c3df82f9022a22d45868be111b2159c5b5406980d213cc1144069843e10f2020c15f02ea218433d88e110f20be4451867b0082) (ReplayFast.packedGroup 6 0xbfc39d8803054a08bc21589c514f219fc39d8803054a1a1c18a8281067902e60118615100628943a982d9133202e448a83bd0b52197c11781bb0e760a9434381b7048e1b7c09687d50b8a164428385bb022210ac2178027091e0662088c803122a008c30a865f045e1d4c16c81bb144a0ef44cc80b90e761b7c3ea85c50b22141c2d481b7025a16ec0d885990e3204740a0818100321e9460f8803144a1d4c16c8999017224541de865f045e00dc3c384db08d61292011c803122a28941de875305b2266405c865f045e06ec39d81b10dbe1c642d481b7025a047408887ed004623643cd8c1e822331c40a040f188d61e1a073c35f07ae0f7423940d1943e1c6c37640c195322a3a044c67f1665021646f80c1166619fc06085ef0be2178c044807d04f609dc2bd826d05f2228c47088c50aa2057c05788d9108e20ac46a88790b72085c2b482dd1416021412840c180fa09dc13682f911c2030406b80d11145035e11f869e81a3204c40b8803144223642dc8a5d0441030647082f90d06223c269878b1026206c40186d3114611a414f8c56814316e4345880112aa201c3c8869d0d4207bc2f780e512221e1405083af065a0e82050c36f087200cc5a2408980fa0e3202bc8131006015a03ec07d04ee00c203ec18d00fa05d401880af0142009c341888f0112238446f8651118a218441588dd054a013c5fd40a1918a063403e8175014200c40608c1911c2237c46e85ad0225030635a8960814301f4018826f10c2237c43c81fb015e08b44238ba711b501f603e818d11c101f60188277006201f41378031015e0be402d808992ea16cc4b0407d8d02223c13783f7153100c60c48031031a161404480a10d06238443081fb015e231445188d510560aac53c88070e7a01f457284fa8143223c47088df11460b644308847086e2372044c67f00620634340888f11c2237c45182d9118a218446a88470922284203ec791009e0b4c21c4031831a02bc1368031166601f4341888f09a60be452c88131036200c36988df1146238414f8a770602085c428407d831a238413688df05f200c459980af118a08fc34f881310062354248815c80af057446f40318b0a06341368189006219fc02b805b8d02223a02bcc1911c2231417c850f154e07ec5c08a56806316140c6826d01121a04018814b0a6e127424b816904d2044427a8585029614dc33f85a90a72002c44785d705f208a42d284c5144e295c0af881510261d2440180c100ae1412018c585031a09b434084d3111e0624008845d01ce022433f805306c60d9417c80d100b6095c03e81530126008405080310c1607f41c785a9035d016e129805b092e14da03ec01101ce02bc12b8153004206cc035807d01e200ac06c817b090a2f3c2f1878b102a204c3a4880311c224fc4b7887281a30be40578297049e035c29c85370bae16a424b80d1045213145e888e081cf104c1a4839481131a0460b8189031a039c2c28535029a0d240138011015e223c0e5819709a6076c13085a7071e0f941c9845d01122a9c5dc4261815e178c1f983eb19660e4c22e8088829b009c05783210d02223c0e585a70bc609b460b819709a61e2c0ed88151026206c14f8cb30e92200c36981990bda172c0a641cb911e009c0cf826d182e065c26981db053e072c2f688d111d609843a341db908221cc4558b31087d072e60b80af053e072c42782f10bd232ca0e5cc17042e2be40e5837a831309ec2758273031a0be40ba88df015e14a4513815f0d02223c0c480251146076c41d8857042e1fac4b98a4a8a5309cc0c6817511be02bc2f1868105f2223c0c488a303b6153227ac0530aa62b342d284f489d706340ba88df04e602bc340859e859b13ac430418d8cfa14a40c680af111e0b34308c26f06390b36057818d111e0b343d485298b0a2b72166c585059a2b744ba42cd84e60be20c6c67b0cfa161433c827b04ee09b456e84d311be306417c852911ae20643da88c5059a2a9c0c6460992b62c522ecc88f054a0a2208dc11b0f8d16ce35a89748a9b0b6450f8025103620ec3698ac88a032ccc3d344618d622b9a131c9e7074505d60ba842b0c1211840ba842b015e1824599827304fe1404131887b10e61a0c44782f91785140633588df02ea10ac0578609166609cc140827b0c4e16b42a686830a02223a2a6c8a50c262182230c0af13ee23b4335868304f60a04642417584e611840ba861104fe15344fb88d30cd60d441408c050b6515360ba861104fe2ccc13984610a9a0d4414085d90c4f220c4568be110d621443358c3c8bb30a0423088df04fe09cc43c8b330bb2228c309c66b05ba029c4cf869e8bb30d4460285d88a9b237c5998273015e21dc46788a10cd616b416e8bc30d3e223c4098803122a09ec2a6461182e623220bac8df166609cc26d817302ea02bc43b88d3118e233c2d6815a8c1309ec470849104e609fc140860790c221e442384e1114505d60ba80268c0b0c8c0be4173929605cc30240cf819e0702302c94b0d7209f40088390811f023c3b440f588a203d22ffc45918090a2e45a88e1118a28c446c408f801e15b40868453080e1c043c087b5011e2c541458043139d049629c812515dd03d602780f48beb1e243b54261900629e2128c2170eca094416d8910810b203438f87490da6278c13080850609))) (q (q (ReplayFast.packedGroup 6 0x215a00fc1a700d615641cb80af028a007c0a9867d069a19e420181490ce607f20a2c0af00d61564379814504fa0a0433d82710cfa2a9c09e41b384fa228a0a2c0af00d6156402581a70c8a051417f826f0d5a19e44a58b330ac207a40af867d111e237c0c388150e92160c388856d10790516057806b0ab21bcc02581a70c8a05140088391019a089c33c8b330cf6052c553869d10361b4c33e8185911e0b645be820e82970614420414580d6012c46f814b015e01ac0d3804b11be0c8c0a288b4834f08040d3806a835706ac2b487ee8357214c2af8902834f23640258279166e211a035c04100d609e40fa410d821a2a5c27283ad079e114c360834282570664423406b80d6238409580af0cbe11644238861007e066645a856511b504ae0958846830b227c2b688ae825702bc22c80f7916a15b446f406b8ab207dc035841b015e156425a88e10cbe192c0cc8227069a0d1413684ab096222d407b8841107a0b740c28b330bbe10340ec81cd02be095c0958c76830b069c05740f7815e156425584b104da106c25a856d161a22bc44280f7111e061459981a788f601820c2c8850c960864206881b030a1b4c55040f7815e192c07b806518ee01840108b33041a06aa035c1d300d6237c45a814b8ada211a066c8b9109615b447a406b91c2074c32f8861007e01ac45c884b0aca23c2035c0af11c2197c0e98199068a21842ac86770d6609b413d803f015e19140cf8065088609a425780cd029606cc035824f102a069c555896711cd069e136827b049e2054325824d0e9a1c041298251034e266c42042518aca05ac45b8229113d0936136824d04a21a04654840e849f1bfc3a4824f04a2094e410887510e62bdc41e42518c96191412f8bdf1699093e325864515560974440424d8c96191444780a508021fd42b2888084532e444f387348333156433b8229033220ec42e84bd0aca21a20ccc0af0ff60662114c559015e14e411382530889089e41d885d0ada21b20e9c55903ed06760e9819c844309940d9401b803617540e7893c843f0f5c1e7837883ef0f2c057415382a6007e05782c903ed0076057834d003e0074261420d82be10320fec0af05921a640fbc5db059602ba0a9c0af05921104223806508fe14ec0a9814b04aa008463b8699079a0c9431a838709fa0f9c20f41f3875e0cea0edc5070d1506c60d888a283971db440180af0a1e2854345868f08ea11cc2df85bd016e0c6c1eb8358839305cc03e41bf94e623320d4c90911b5030630288de811705ac0fd80af0182235445a886110561244268822d08a2013c007808b086a01bc0d4878c835f06042b081ae8143028447c40bd817a013423841bb835e236a0dcc8fd009623fa0c1c2dd0bd2211c0b584f7037e1a7a022c0450305045e08b88f8836323840648860818b213c062884c835f07dc0b5869d102a1d243e4854514d6151c32a88b5105610343d183e905da01bc1ad419f8afe06664c9847e832f12140cac861108e228c47084e110f1064642e88c31086227c27088748307219c43f8c2d115221340c188fe822f21a442781171209037e43d887f10fa20f406f88748143124421085b9067e1a2c40089550eae27740508474824f1ac410689570b421a04093418d891629b4347847308ea07141d880b7160906260c888c482eb002c409416989220a2a0aec28b11bd053e06b88131006002c0ab814d043e245c022414d93021a2a0a3c539063e24ea09bc29b117503d62d580f4823b171c5bb86030cfe169c1e08bd91615030626788d4817314d429b834d028e053c1618020808b232c24888e4804718e431d85510a9e104420b84f3174a05ea005c00b0172053413786b508ae01144a6822f00461a1c11d828504fa0302022c14d04de008c39d823b04fa1ff43358bdc8047008c45180b9001612dc22b87530e760a9432f822f047609bc13e8c1704fe06dc123812d0086257402287f10282239409b87fd023a296a0a0c457083504de0e48af311f21684480411d8e76197c1238033016a04b44018137092a1a442d48adb11b1011639d82a50cbe08bc12381b7182e1d4c401883d103a213c4248a5b05ce01140e481b10372047404a86bb092a1c5434885c1028102e646b80b910062d4c2d4815d0afe05a4096853682bb200c32f82a50d1e2d4c1de8a61017218540118753045e141c2c8815d11522c140dd82e704de21fa0aec8030cbe0a944a9802302ba22940b4813b04fa21220b4c73b036d05764018b530cfe141a05cc8d711be0a9432f880312a629dc5ab88d480171cec40182a5029a002c4628a1904de21f413f882e8017053405c800b004d053601188a280171cec35a827f04fa09bc0db812d022223642b8853912c224ec00585c882230a9432f822f048e06dc11d87f11602313205cc0230e760a9411780b9118e229413f89c5105902e605c88c481e304b42d040b990060a9453c40238ea6200c32f822f122a0b6451285a9036226640cf8023017214742838111029a057446680270cd2142c07888c682bb200c48a80b90a3a141c33f8803144a24542d4875305b206c40cf802301721474283814d13320bfc0ae851d0e76197c117823b050a0c5444b846b0cd22aba0aec0230b160574358824c82bb200c3fc8a24829b0bfc2bb860301862c2c1c7801f077e07cc0ca82268223) (ReplayFast.packedGroup 6 0x118c34f85e319160e142c04007954e0be4451820b111e0b6400482790b2201046358281019e1a7c58e85e3000e236c0418c8b09321602067c87905e6228c16e8861161e20aa004c0ab0b222ccc451820b111e0a7c067800905b2034c5b98bc3101a307c17c86d311ae04041368271030a080a069c01f0409002646f8aa701561644599820b111e033c45188d90012196c5e182f904da1e9a067c8df0b5a02ae1b388dc8083131446b8aa70156237c02085ad0b72237446c85710d020f42020c8df154e15644518687098a082c44783d10afa15ec2b88847116a010410b862281572a9c26285770d060f42052c5e509e2307420280cf0c39025e32d85b9042e2b4a036c65b06a901662bf85ff007e16ec3ec80590d0a017c01f85bb0fb205540ea81cf00da0bd4055406d8afe29541d2406b8ada16ac574860e80bf0d7429b40598ade047200fc0a50096237c02c80af05ee029433c867d111e01ac02f801f1159017e052867d111e0b64083401f81a6029402c80af05ee19e433e888f00d6025c025867b040209ec599801f0c92191441288a51152229c1cf839b0b56131c03681710d3a2ea417588130426093402f4097815e116417b86790cfa223c035820104f612cc37980f307161102036c5ab0c921914453869f02e2131c409881710362ea43b687cf1442084c24689390c361b6c1ff81a50d86041404b806d01d9041e06980af00b2116417b80a50cf219f4447806b009619ec100827b1666007c3228a1f042e205c510862107f203cc0838a3f106223941a788ee820f23a410c883481e71aac259847b01e5034e02c80af05ee029433c867b0cfa080413c823b111e01ac0258b3306da007c215864b0c8a21344248851108216ac1cf839b143e0b6440a88130f7e1d4c3e785a31272069404a828f053a04fc00c85270ee60702035c04b0d0e02bc22c864b04de1ab413b8abf18d601ac0e981d9039a0b9c11340a5815e016417b8040810f16b40a4405980b209b40434091920a23c44198c611155021e02c808703ea02440528107003b012c057845704de1aac25980f9088209c42c7801d0a5e034a083c0a5012207d4025867d0cf6021c02c8aa710c209bc331888f0c8a279440d86d311ae228c46c85870309029604881f50cfa223c0258679166619ec0438059003e02bc32286f304de2a9c43089e5102a205c40d87c914421b4c46b88a3137e237c0838b7d126a11b4416409180b209c402c81f50cf219ec33e8091111e021c32280a5103a20ec42588490bea09bc42040a580b207d433c867b0cfa0244447804b16661a1c04382010a3a09bc128850c812314f4447804b16661a1c057864508ae09bc35586f304e225340fe81d3039a07dc21d8a1f15be2e2a043c27300b1019e107886080b319140338091009619e4599827f04f6035c40b8a2110261d4c40a87c90e920244025808700ce09fc33e888f0cf22ccc46f8167014a0804057845b129a15c434980590885059e140806681230244033408780ce021c048c27b03e9021e057845b009612cc35580f90882024460782a280cf007c057864503e6235c043867b0cfe1a0c366804103ea019c4478c7304f2050413b84ab108e237c45185a905f9021e05781f311ae115c43c882b003e191446a808702ce012c33c867d0d5605bc599888f0e96287c3e588a304ee09f4100894d02f9059e46a8087015e07cc46b84570c8a01040fa814108f609dc46f80d700ce17a4030857111b5021e05781f311ae115c45a88791056007c325881510361c7c3a4877d0da605bc470804103ea196c32f8279028211ec13b884711be1204451800f042e1e8c0da82dd0dda0c145ef81630e6a050c04381670e2a087c371416f815e115c3258645009619e433e86ab0de6237c46e888f073a0e7c173825b04ba1e8c037816f11b625342be820104ee069a033c0af08ae2ccc0a08a2300cd07ce26d8645105621e445a845304a607d4100804b0cf219ec33e851d11be2374553840713ba04f440a827d03e6211a129c8b510f2136c00f80af08561924322823b04a6238402586790cf619f446f88dd16662a9c46a888f080e0e6c4ee8a0d102616ac2d8876d0cce123400c4253916a21e441580af0d0e094c02088a304f20b74423825711b600fc46f808f17d9095e45182dd0c9611f41068c3504ab19fc46a425384ee07d20f9c00f003e02bc215864b0c8a1d243be87c90f462c541bc821f06320ebc0f9876f0eea0b4437183610bee0e820e8c2e701f90296269801f0c9619140e883030af202944eb8a1b0b36258c20e4251803e02bc21586490c8a0944412889f115a2294453800f08a6131c1cd840713ba2054409877d0eda1f3c540848d0b4628b2128c01f015e10ac3228a1f042e205c40d8a210da627843108b8b0cce094436e88f284a30ec43228a1f10261f3c3a982d90c96168c2cd828d053a00620fbc88f165e0b640fb424f88a60512113c22701fb177407e424d8eda1232113c8f90cc621a210cc34f11e5041e3238645080e0b0446d88dd0a06041a107cb23108d041e085810712d108360b5822883fb2c1c0fbc66310b50766435866311f500be63b8442805700bc0158c6883a721b433181b8839b2134331883a834f23644518847147e23720a9c217056d052620384dd13ad051641588a3132e22d2035c87f0cc6)) (q (ReplayFast.packedGroup 6 0x1c4343842b01760be40638099010a1a042a540c785f2034406380710856197403b827f12ea3064447868302260386340850681a3031c2bd807111ae1a1c215849b0cba01f413f80f300ee306405d82f90196223c34181fb17021a742f1854f0aa20dfc09240c780e2235c343842b0936031c0428194818f1a1c215849b00ee065204cc8d709362f0204ac8df10f2236440885b90cdd00fe013803f10c101c614088d704fa09e443088a301c220aa037c1ef018d00b641588b5108e15b40a9401d91c2012c35580f901fa055c17f8167003a05bc03784b308ae11042218419078600b2037c88f05b202bc037885d0cf219ec45f809900e222f43348513163a204c13684ee80e31aac33c867b11aa22fc44782d909b609e4421823d117626cc4a6406f90c209b433c867b11aa012c59980af111e0b6417f80fd04f201bc4418877104220f421084510ada085c11e800f07120be450f82fd102e206c2d885af14421b4c36f86c10c420c1438c80d10d9e0ff4081814302c22442037c2790cf2223c16c82ff0cd6069c335888f009619e45998919102a205c51088130eda1d4c16c8235081a09e433d88d5015e0bfc07e80f50e1a0484037883510522074579856d05fa31f45bc809480df223c02586791666246440a8749102e19ac13c82ff00e215c4037857880e3012c599888f05b2316c1ea85eb108d01be335888f009619e45998919102a1d2410d806f0cf623544098235015e2bcc13c80f50e1a146c35f881714421db43a982ff0ab215c4038821516f202540c540f58cf607ea00ec16702ae238407c80f50cf62354447823b05fe03f4025801d015e07ec0d1867918b6112c05782d9118a237445a81a11055068e2c385710345007611d80fd0d56012c37984570b0e15c437d801d0347307c01240f582ae059c4478299045e238407c816f01ea1bcc25984570ab219e42208443064e010c46c866316f61cfc4938ab311b903d646c8679118a19ec46a80fd084222d42b388dd116a20ac13580f482e30b8c421416f8a1a23820b3c67d11c1059643582e513221a7a0abc8e10cfa238407c888f114604bc13b8ac107ee2364025867904fa04fc0a4c8dd11be21e442381d111b504fe13e8571096a05da097c2770cf204bc259845704de0fdc221827d00862184025866311ba237c423813b12be183a097c8c504fa19ec46a80fd0a3a10841334095911e0254097859b03460a8423c84d1099e124c36c412f911e0a4c13684d281fb012c46f80fd04fe0a0413d86790a0103f6355845f04fe09cc02582810cfa253409740f991c2117462d858d0b0a1324025803504da03e441d884f039a19a4012857281f3238402588df009619e422e803504da316c2c68585099203e448081d90cd219f464f40f988ba09bc1368c5b0b0a03e42f3886709c6216a07cc5e708ba09bc62d8585099203e4455829111f103e622e826d18b616342c2804b0cd219f44478201004900d622e8c5b0b1a1614264867b0096305c09f82770cf22ccc07c80350cfa223c1fb82e7110a220c563885710fe20f44a286ef0f3900d602584c908ba19ec62d85850b1a305c09f82770cf203e42ac8035120e214c442886d15d605ac1168a34806b012c264845d0cf6316c2c2858d182e04fc13b867901f22ccc01a8851110621ac0b5822d081900d609f803508ba316c2c6884681cf24cc374846f078900d602584c908ba19ec62d85850b1a305c13b867901f200d461680fd10fd00d602584c908ba19ec62d85850b1a305c13b867901f22ccc520855911aa0db42d5814910ae183c09d87bb0f8625544a189330eae1c94353852d03da0f1401a84d10d9211bc233839f0eee039a0a4c04b0992117433d8c5b0b0a163460b82770cf203e407e867d07ed03e644088f9109e240c4348901045a04ec331860f03d61f0c0b28743125203e209fc4c908ba316c2c6804b0cfa04be33c8c82823b204c3b688150f22124c21a80b508e9046e26c81ef1221041e33f8072820b0f4c37183128203142c08d89ec81b7036c25a40f38b0a0da428c827d039103b6336855b0f8e1f842968a6b055a1152052c66d0ab6142c3c386e114021c4c09787c70fc21f4c0f083170e5e29ac15682150149033e0fc8c88819709bc13e831c8177001c13b8aa7000e09f40ab88610cbe184400340ab84fa25d2004c5ad0fa2201c27884670d15001e5538007001221e4341888f11460a04055886100161d8c1b588d6815709e4003c683111e002443c823505f2228c16c80070d0e1ae4423804900f6236c13d816b13aa10343a487650cfe17cc653404999862182020c26d10c100264518683111e0b641368861001609cc3b185b711ad001e0558aa7017621e400388470012010445182dd0092218433b807b11b62c7440a87c9004e2bac22c8565116901ee01f8c4700f5012605d887911460b740038847001208ec4e58049163a236c2a082828177001c423859100120104451826d017619dc22c88610cbe2a9c45a80cb11ae2d6417485a917b6055a065c8d90a0e15ac03140bb84da001c5538049815e211c4518683111e32ac16c89750ca2231446b88610732286426684cb001617642a180cb100e1d8c16780bb0092137c0d181a50f220caa003c27111462a9c105888f05b2002413c859100821a1c17c8007044a14544a68281019e) (ReplayFast.packedGroup 6 0x55460c85bb0b52044a01cc0210cba10ac013868300ee223c08389748043000c46b842b003200840138057102a204c01c87911006237c1a382730d02054202bc8d7000602ec00c80210856009c0fd8c1f04561a745a480571432016a02bc42b004e201c3c888df0bd209cc03c40399026200c0108c1f0032235c24d865d111e02ac65640218042235c2bd85710856000c343849b003209c42a5868303f6043c0ae40218856235c24d80030176006413886870cba008435c867704e63244231807d11be027c0a6402184de000a00cc26d00070be421588d700062354341888f004e126c32e801900ee25d413e80071935006605d88d70006235433f8683111e126c32e80571521000e010800311ae10ac24d8421007200642b8810f1701006646b849b0cba00e440988030d16131c210876d08e60ec434781c508ea02dc40c87b5102a1f24010851d012a026418c80190ee60ce422689eb06e22edc481818d06ea183204ccc17012a00e440a87c90f22204c46b84c70842119400186870856126c32e8433089a2c241408875117a230442185610bd2072c4a74095807220543c888130842008400188d70936197421580990afe126c32e8803134d00e646b84c70842119401080030856126c32e8039012a0c342198327013a255c207827704fe0d044ec8150813b305c61086810849025646b8003004200e4210851d0856126c32e82f9012a16a429983270133043c2194095898e07bc34e86a10842126c32e8a6d093e20041ed875708ea039437189110ede1c1c43c8811006610e421a806f86320ebc2268338806700cc05a809a8073131c210851d0856126c32e878d12b21e443ab87af100e11cc23a868b0d1e024c2d48297007219ac60b88750ae227ac29b8885031a01dc2c980a119261a8c13e888f05aa1f6414a4039838a11d405b847307621a8434e81ef01ca0f6c36c40218006235c24d865d004201bc46a8421098e025460b803910ea21fc44080c3089a142c51c855d0f1a1e443d8809d0b82170c4aa87570d821a840f7847501ca244201cc8d7098e108417f849b0cba026440a881310321e44401876d0f6a1a2c0ed868f08e611d41d88591016e071401c8383117a1b7c285875b0e1a0fbc11682b48133235c263849b0cba204444780990f22201c062409991ae131c408888f0d3a126c340869b0706309a04ac8d700de235426384210042000c24d865d0a7a09dc04a86150132201c400879112aa1d5c23983970166141c061866b14f620440ad86a103de1bac1ed859d0dce08e438640c390ea0e0c43f40b38d6615dc13e8603018602cc2d48681111e20444ba864d01bd02ce31d85a704461a040d640998d6615dc34581db0b5209f430180c30c720f64362817b0252169a04ac2770a7a131c21086870936197427f809500e21a740f78591013202cc24388850f1a29ec37540b389361974347868b038a17bc14d837d10fe219c53d8a610db10266263842b0cba126c13b8421100e202c3c887b5090e27ac42e827f0911025624d865d102a204c40c879110061ed424389eb026d01c65998a0703b501be215802700de01dc341888f11ae02ec04a406f804210ac001865d0d060fdc447827d12ea19ac0ee4021800622d446c88d70936000c03888d500de201c3c8844d13be235c001807111aa1a0c2698021000e1a82038c0210936197421084c71886026422683830f1a25643c887570f5e201c23a84e50d161a3c03880dd038a305c0f2409990ea2e4444f40718a7a10ac24d829b1466026403888848133131c210866b14f62e44375889f0f1a0e0a010c49b1026200c037802111a901c603b80a080df1974215868f004e1a0c655807702b1008624d865d1026200c0ed85910d1e1a2c0e288190f6a1db421084c708e611d41d880b7004200e645d89eb1609008624d88150f220e0c45a400391ae126c32e842b0132009c60b88d5098e000c54d80030042235c038809900de1854215802711aa131c2108c1706da126c32e888f018e201c400880b12aa1d5c3da869d0d4207bc621847308ea2aac1ed80e50a16244438687070072026c00b80b3020a139a063c02111ae126c32e80c4800700842158099004e235c038806f0c2a235460b849b0cba0bfc13b827f12ea30644478003018a131c0f7842b18321084403880b0f221ed41a083b911b22ce42858a7b087a1b9a062c68103b5000e26384210936197440a8813023a1e44401843511b21a2c53c806d0005008646b8071013201bc2c486150856009c46a84c708421a1c25f8c170936197406282ff01e609dc35980cb0896008440a8813023a1e444018c0d086a1a2c53c83bb00072f8c02780028043112c26384210936197434e85e31406088c188830f0816008406385a914da12b440080430eae27fc06c40c7884618e2062c8d700e2026424d80c50856306401388d5098e12a454a8681081d0316343849b04f60652050c857144a21ca03fc50b05560ac44398841045a04ec3c380ee80df10ac01388d5098e305c343849b0cba01f404283b516de08b4037807f11be031405085e902d608342188a090d3a10342df85bd0566206417682ef156e0ffc27440a18cba0282037c687076a08b42638421182e126c5cd844f009e2c0c09181d7095a0a243c689590a42070c15989550f5e01bc47e409981a2)))) (q (q (ReplayFast.packedGroup 6 0x15544804019809e2354210801904e2008c02b8044809f0064138802300ae00a432e8683111e09bc33f8cab0a0e237426a88070f7e1cf4027886710762174199856b1261013e215822f02221422011c2730033006413f801904fa008c02b8029085614944308bdd111e1a0c03c404580520842011c04f11aa1244210802900ae10ac00c827d0a4a197401188070f7e1e4439e8063008a01b44188c7b139101b6210842b015205c409d84b910550116248886710ba207c41d851108a2011459d40638cba10843c887bf08561c3461680a9045a08dc42e881f107615ac4a0804582720cba011c05700320bfc014800304fa013c022828511aa124421086150d6a19740ed8a0b14f216a40e28063004601b4433885d103e20ec2e08451001e02f43aa406d8cba076c2c8842b0a4a0a1c03680a9045a1c3437486e10cb220543dd878d0f961d3c07481710f9a063c13a89ec80db10ac6168c7b160a0eec3ac40638006013c46a8a0b14f207142d4842b00ae124432e81db0b22108400c802904fa185435a80230a621f340c782870a16145c45d883118f62134582832f07760edc30440238aee180c011404591aa124421080290856149430a865d111e0fdc02289f90d1e282c433885d103e20ec15482a70b820ccc00784510ad61b7c3ac87310e6e148438e8ac4808b0fdc44780290856149432e8807008a1cf43a4870d0bc61ff42c1815f0a7e2efc0c7404f80ae000c00c827d09b61194341888f07ee19fc46e804f100e2004022873d0e9225542fc85fb0ffa204407487aa809f141c4fe4045900e200439e895512321ff200cc019008a01dc12a40458006013c30a886100ae00a4343842b0cba0e9c1408027182e1f3408b804511aa142c210849100fe1a3c0c8880706660902027c86100ae013c031868311aa0a04036406380ae218402786870502152a027c42b11be01cc0138683111e0fdc269800b0e8e204c027866b04b624640318bdc809f21fc41085b9009e1f12039c07711a9018e2f1815f17ad006602b800300e60064433885710b600ec3358063074e0a044348bcd16b620ea031c02908562ccc0b2401980ae1a1c215865d0032237c59982f9029d0066001807300ae141c014868708560e9c1408027182e290458987cd008a23541e38063003206f2039c42b00ee2354039828280fb1ac419840578112000c20d845f085600a403e805711aa021404f82f910c221e445a884711b620ac116816b0332022c39080f114510226215802900fa015c46a8085013e1584044408584fa0212044c8d5092200a43438847032a09fc43c88db05f210ac04581ba80fb09bc139805710c2235401488a30922108432e84d7100e1e44415804f086a114445a4057805210ac00180270d0615c4447808900ae019c05081e902f20494632831f159a178c430800b00f90286014842b004e022404fc57102ed019e137813e80af0be400186510c9e022421580270ae21a0c014865d04e609bc65580570836112c0f488611056049402789c5064e071a02bc67f0d06022446f888f1956015c3b180668113022404cc27105f1022613e842b0d06223c013802904e202242f1809e811315c45618acd0326051a03ec8131651015e32e86871006002c0f840298d0e10ac001845d0052106c03e80f304e2015c04c88d50d06223c17c8089013f035c04ec8130016218204cc6870006117401480f3083610ac02b807d04e20216140807790c220ac248804f11460fd443c402980061184343842b00ae2184343842b00ae00a4447854b050220ac46f804f187e27d2014c00308561a1c341846100ae00a435a827d00ee02141378078810b25845b7407991aa124432e88df00f2201c61d40798e7a2364415884710f204ec25c407784fe00a6343842b0006118402b868311aa124432e802911be0534403873d10c20a0445182ab105609c45d188788053000c343842b08c2015c34188d5092201dc037886d005222ba037c06f10c101de00186870856118402b868311aa09cc036406f91b2211c25d88a280db1244303405784f20212014ca250556201c39e802909f600e62cb88d88053237c40e81e7106100862c484170ba2102462283f10495006e40e82bb10810066116883c8007006446b849b0006006c137864f0176228c43086171579006e001826f000609b446b849b0cba228c01c88d5098e2ee421080030856006c010851d00ae28941558807100228243c889550eae07bc26c847308ea0f6c37380290ee21c2c01984a300de10e202bc49b0cba131c5dc888f04b2015c40c87b513e61fca02bc69d0d022f32010c01b11ae228c01c88d5098e000c24d802110ce21a402b8b8f00da0c2c36084c700ee01e42fe811a80af015c40540218036000c46b849b0cba228c01c88d5098e2ee44478421144a185c400868112aa09cc41989d91069006e00188d709361974451803911aa131c5dc888f0842008430a853d003601dc03c81ef09b2218451288010d021d5c375850708e616741cf839d0ba6165204ac2310d7d01e6263849b1026206440187b504e6289427c4077898e126c32e869d1412206415580578f6a09cc27c401b804215dc00188d70936197401c88d5098e108412c82710036178c34e8a0917020aac22787f2803700842bb80030856322c5e98179024a0c7c2eb801b04e6) (q (ReplayFast.packedGroup 6 0x1c2016c681006612dc599801d003e004c01685ff00ce013a016c6830d0200cc25b8b33003a115c26d801f0026000443c802d0ab221845f288d50cd608b4021869d11b209ac46e884711be014c3074043845a2f94335842b102a204c3df873d10061a2c24288d902fe04d419388510f061122016c681006612dc599801f002612d4612401f80661a0433e88e1003e010c016808c808716a42838571095500b600f803304ee12dc22b800100261a0401688171442010c1a888a311b208fc46e8847047a237a021c033003e09dc25b86811666004c451884711be03dc4f0402d800221e400f866b006609dc25b86811666035a00fc277003d00a646b84c7001a2b4200fc67d11c2000400980330d0221e403d8b330d72120c014801f011900a633588f311ea229c42580cd0b5a0b7454589e0803f00cc33e88e100f61ae4241801304f6122c3408b330176007c46f8c6d11be122c016401f8296227c45688af104a114c043401384f209f40198281000221e433e88e10afa004c33b845705e6001c17c886111462eb441540138cfa00cc14080010afa1a0443c802908ae12dc17c8b3301ae20543a480430bfe02e40098abb090206740af8b97003d010e00080290d0200cc25b8b3305f2035c40988030cfa23845f281db090a115c43c8443008606c2014c68300521a0400088790cfa238417988d50a0e235c5c988a28077201c3a4800110f20be45b2801f045a00ea014c8d50066000443c857d0d020154041802900ae057c46b8861045a08a445140578bfe2f4c56786250a91015633e86b880a7039c3dd4041801e007200fc73511450006341800102cd0056470804b035606e447c8563109900061378000801b200c3b6848b14da192400f847280031a0402088d704da003460f88d5098e122c43088a30002267c512400d8d0e00cc00a85ff0ae209c4340826f00a609b40f48179024a0d1402c899300ba00341104053966609b4027401584de235402080e104da2f94026880104e2001c46b875712aa228c5f28861091600e400a404d94da1a3443282ab114d0106026804111b200cc13784b704e217fc13686811666013e46f884701ee211c4518c6d15b22182026c033009a01061378025008101361378271096e147446f826d00dd011e46f88d711b223140c488b5055e0e0a019c0331189011600788e08067000c0b3402987da0ea2011c687003a012c1c84017896e012c17c8c2b00b50056512898b055603fc10482430cae1944118847508e6282405a83db00510006350869d05fe287401180a301aa1a7417f802301462e0c00a800111a9005617f86a10d3a1a0c50e4001944a2034369880b0f6a201c3df869d0bc61a8417081ef0556197c001822b164200cc37187330002005400b80b10216078c50284e7060e0fe40828373040e01142bf8b70808b197c6138507148204ec295400182361bc43838a2510161ed44008757100e1cf435082e103de0aac32f8029000208c404d8247048a11dc02a8133021900ce5d585f9120100a651288010eae1a8417081ef0556046c3738707155211d401982890466026a004c6690f961f2440b800918410096451802391b600a40118669004a016c16c822f11b2211c09d80be8053008c00784570d0e00a45d8838c805300a40118507122a201c3df8c6f11b100a60118507122a201c47c80250b9a213c481833708c21f32012c023001e115c11d8381050209c403e40238556003c32f8141004606041408271182e01145998029004a240c3098880808b161c07580b8804b003c0118271182e0a040a082ab0cbe011441b8885161a0092022c65f0556003c0a0802303020a041388c170052144c59985ad014e184c5e18807101220044068821111e1cf43e989550da6047c276868309e201d416f88d5073e0e742378467122202542ca402986522f8441a802583be155a011c00f0282197c0118669004a223c3408029001e050446f4029908e07fc46e40238046003c0a084571206213c10b803d111e00a42428681144a2ccc48088090b5a288456c861f0ab215841fc834b14ca0e52014c00f0282240c427803d111e1a04014403d80161052014c84f12062ccc48085ad15b22dfc2b0402391b6003c0a08c1708ae08ec34381970cbe00944478019110a20f40ff86811105006606480430885003e4628003803209dc00c826d003209ec011800f00521a1c2158c97000623540fd81688007008c00182f9001e1a0c269867f00d2069a011c02311bd003e01188df0052011401e8571003210ac01182790612014c0a3812d000609ec26d8c9705f2228c43c88b51056211c16e86ed06ee03dc10b800f0e461e4c3a58767102e1e040b182db059e035c4cd82df07be0cbc3d5403d803200a401182790ac200f2022c26d003100f600c802304f2305c46f88a311b6060c43c4023803210ac001803d004e235421084910046106c13b857f089609b460f8b8101ae178c09382fa8047006413b8019000600f41368c170856009c46a8491084209ec13c8029192e008c0228047100e1a0415f8a78808f23542488421005210ac32e8791086a10cc46c82bd0a3e0ccc2e18047009a1c3443a82370b9d011624884210cba10ac50584ad100e1efc3c8843311b20af419683350666011c0268843026222f2011c7cd0cba141c589890f0ebe) (ReplayFast.packedGroup 6 0x3cc1c6400d80020d5c002888f0cf209bc13e81488013197c01b400784de00160038011000a0004004800d050204f2004c8a3000a218400980090cbe238433d88d511be0004447801105f200a42638a8d108d004e0088005001a000418e888e8023004400988d5118a000c5884013802200340c48011118a09cc008800d08ca07ec0028029154e0b34451401184e2004400480050002223c46d88611146211c01588de802300240028029000200441398861105622d4451884711be023c0c24011800a00a4000888f04e617fc430882b1146211c16288d88013012c4708001111e00140068009009219ac43c804b11c200140148001111e09cc45188611056002c3b18a7480130264138804b11c200140068001111e02ec430817514ad001613d82790009001e014800d000e2c445524005807a00bc33d8005005a012c5998029001a000444788a3183e2a9c50f881b11be1b4c0208847003e209a002c27904da001411d800900960bdc01f8032801300440028009004600c2004c00d02e600c2002c02d11b609b4017800911aa001400188e100962ccc21580af084200b45208001111e21e411a866d0e1a20540c34009805a19ec13c803a800b09b413c8001111e21e411a8465005a00bc520836d00520054420884d10a20b5c0098b3310a606ac2d5800902da006c05284270852001407687730f7a1f3c29181c11669006e2d5802f166621e4000888f05ae034a009c04b0025005600084d30002223c43c8235005e00b41d1874b0f96006c520868700962ccc00a89ec8037238400680bb0049004e60b800109a60034470888f10f208d401488d50026131c32d8091152a098c00d4041822a20643da824f105500be33c802e807b00b401dc8e1001a02ec1368024805f00bc470402580020092017c001005a003413c826d0176009601289e7152900b613c8847114600a4016804b11be0034000888f05b209ec415867b17da2a9c3b08955137a19e4599402d80520034000888f11c200bc45a88a3017609ec016829f1056237c22981450f721b4c3f3890c80672384001800d0002223c6338248805f2384001800d118a120c35c802d809601ec470402b8cd225ea014c00d11ad007e000888f05b22fb2009c8a911de20c40cd8c60801b0104000888f003a115c00984b702821ac4006867715ce156400f826d04f6134c60b80250e8e1d243de88030eca205452b83e1098a0f4446a88d911b613441a9850b108e228c45a882b07f60a7c084402580021c5a00fc01d002612dc01288608027004c13c800104e20a0443c84d3003a00046558687111e228c430882b0362002c3ff80811425004e00988df108e0004447801d114600f4430401384da237c42384570002223c43c866b08f6004c00e88a3053e18643db876111b625542b88a1f00c22cca009c8a311be0004447801d05b20a7c423809711b1003622b8bb0801319b44964001800221e4340801300120034014867d11c2000c05d801f118a236c42380fb02d60664514401f801219f447080bb001a004c0008681166608ac40a87c90181003600681b28013007c009801d004a09f4341801311b62354009801d003e009402084b50ab2115c32f8681000221e446e8847186a040457588d90afe002446f4029801a228a00fc00d0942228a006c033001a0bfc00986810002130400f804b11c200a405d8681001a1474283865b0026000460b887905ba2f4413c8bc48053007c00682ff00261a0400084571762130200fc67d001a1474009838c8033012c022400d82ce000443c82dd05fe004c60b80291026200c007800d10c2197c51282ab090a077c5ac8018801b003400786810a0e0bdc13c88b505fe000443c82dd0052205400988db0f921a0400f8c350055007e2b28846801b0bfc000887905ba00a44098803122a003400f88150f922184015c01300021a0413c817c801b000c0098681166619c461381410176028c006808c8053000c0098001182e1a042ab869f058e103c61381410175007e000887905ba004c340801f11ba236c61a80d2803f000c462881310061a343458297090a2454430801f08b2004c13c812a803f004c13c88d916fe2d2c2b0802f170e01940cf4013800200cc009801f005216a401685ff0ae214cc1a2805f03d200ac0bd402d80521a0428381668053000443c8681005a19f4470868300762ccc46a866b005100ee01980430ae2004c00f804f11aa012c47085ff005a07a40af80bb05e600ec026404f91aa012c47080430066020c2b885ff005a007c0098001141e0ae4553844b03d2033c0928345005605ec08c8861000221e4335822d0cbe235c2458a6d001a056c4008b650e8e1ebc4098a7d0eae0b541778b39052a1b9c0498aa908e9010e00088790cd60234340801f0086012c5a888e1009e1a2c40387bf005a004c019805705fe014c02a4057803e004c000819480ab012c47088f310ca212c47788a7043a03ec2b588b880a71a0400f804300962d44470804f0d16202c3da880112aa201c3df85770c2a004c29e800110f2131c0ad8a7b03de178c02986b3141e112c46c8847176e2ce450183f90d92088c31c87dd0bc218041d581050ad6087443040538002007c021804b009e004c0ca404f88ca00b4021804b01c5010e33e8683005a238405d801f16a21a0400082f901c6))) (q (q (ReplayFast.packedGroup 4 0x2054470804b0cf22ccc3f44009800a001c2b8826f04fa000c1b681e902be21e40338001111e19ec17c88e105ce160c05d8749185d001e0028001111e001c33d802711c2003413e8c1f0022050400484a08023003400286b30022004c33b4011800a001c33d8c1f004e09f4000888f002600442538c2a80270014003802704fa19ec60f8001111e115c6154011800e009c002827f0cf6000c1b68443088201441e4867f085a2e82006c0070cfe001c006802700060db400280db015a12d2006c007183e003433d88e10002223c43280bb0016204c610400d800e19ec4708001111e003404e822a801b001c33d88e109b602ea003c00d11aa0004447800710f2004447083b310c100460038879183e235400684c700060db4002804b04fe236c0d7827d108d003646b88610002223c00e800b0e8e0014137887905ce16d2001c8b5001a02bc0028001111e000c2c28369000e21e433580108007001c006800300262384006800e80270be400680af000a000444784c9002309f413b8974800721e40018011006a06a40138aa703f600044478879015e0fba001c02703f602bc0028001111e012c01088e1154e000c0df83ee8023238400183e2801b22d400280fb000200342ff84830d5a09f413b854a801b116400280fb002209dc0064011800a) (ReplayFast.packedGroup 2 0x1cf401c81b68017237c423800306da0014000800b001a19e40978b3311ae218403588dc801b002c000888f11c21fdc430400b91b20026002826f05f2000c1b68007000a019c1378879001221840068aa700150036001836d000e00142b8826f10f2000413e81e902be160c447400b8002223c3a387490016)) (q (ReplayFast.packedGroup 1 0x1c000800306da15d433d8aa711aa0024023400b80020112004c0190003001413e88610016012c4708009000e001413780170a0e00044478b53100e) (ReplayFast.packedGroup 0 0x504ee000c00e8001001d000e002800b0d5a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1831781 : (runProg 6 (evenMask 217) (s1831781,get4 s1831781 0) p1831781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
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
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h43 h60 h64 h92 h107 h122 h123 h125 h127
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u28 := (R u92 Z1375 92)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u124 := (R (R (R Z4129 u43 43) u60 60) u107 107)
  have u63 := (R (R (R Z4131 u43 43) u107 107) u127 127)
  have good : Claims4 f s1831781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3873,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1155 71),Z2022,Z2829⟩,⟨⟨Z528,Z4071,Z528,Z528⟩,(R u124 (R u92 Z1421 92) 124),(R u125 Z2318 125),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z739,Z4153,Z739,Z739⟩,(R (R Z1609 u28 28) u64 64),Z2482,Z3437⟩,⟨Z951,Z1828,Z2685,Z3658⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4017,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1202,(R u57 Z2070 57),(R Z2884 u64 64)⟩,⟨⟨Z607,Z4091,Z607,Z607⟩,Z1486,Z2346,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨(R u1 Z808 1),(R u65 Z1673 65),Z2548,Z3512⟩,⟨Z1013,(R Z1875 u5 5),(R Z2721 u61 61),Z3739⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4035,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1277,(R (R Z2164 u105 105) u122 122),Z2910⟩,⟨⟨(R u6 Z650 6),Z4109,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1518,Z2378,Z3320⟩,⟨(R Z868 u2 2),Z1724,Z2610,Z3569⟩,⟨(R u6 Z1074 6),(R u70 Z1938 70),Z2770,Z3780⟩⟩,⟨⟨⟨Z460,(R (R Z4053 u43 43) u107 107),Z460,Z460⟩,(R Z1347 u28 28),(R u124 Z2269 124),(R u57 Z2954 57)⟩,⟨⟨(R u7 Z695 7),(R (R Z4130 u43 43) u107 107),(R u7 Z695 7),(R u7 Z695 7)⟩,(R u63 Z1544 63),Z2450,Z3380⟩,⟨Z899,(R (R Z1772 u3 3) u43 43),Z2653,Z3614⟩,⟨(R u7 Z1116 7),(R u7 Z1978 7),Z2804,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1164,(R Z2033 u8 8),Z2844⟩,⟨⟨Z540,Z4077,Z540,Z540⟩,Z1431,Z2331,Z3178⟩,⟨⟨Z751,Z4160,Z751,Z751⟩,(R u92 Z1614 92),Z2487,Z3445⟩,⟨(R Z973 u28 28),Z1836,(R u124 Z2690 124),Z3689⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4021,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1213 u72 72),(R u57 Z2083 57),Z2891⟩,⟨⟨Z613,Z4095,Z613,Z613⟩,Z1491,Z2359,(R u124 Z3301 124)⟩,⟨(R u65 Z830 65),Z1695,Z2565,Z3519⟩,⟨(R Z1027 u5 5),(R Z1902 u69 69),Z2753,Z3756⟩⟩,⟨⟨⟨Z431,Z4039,Z431,Z431⟩,(R Z1293 u28 28),(R Z2169 u122 122),(R u57 Z2917 57)⟩,⟨⟨(R u70 Z664 70),Z4115,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1525,Z2386,Z3328⟩,⟨Z878,Z1731,Z2626,Z3575⟩,⟨(R u70 Z1086 70),(R u70 Z1950 70),Z2782,Z3787⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4057,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u92 Z1402 92),Z2280,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R u7 Z704 7),Z4135,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u63 Z1549 63),(R Z2460 u64 64),Z3386⟩,⟨Z905,(R (R Z1794 u67 67) u107 107),Z2660,Z3618⟩,⟨(R u7 Z1126 7),(R u71 Z1993 71),(R u63 Z2811 63),Z3831⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3881,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1174,Z2045,(R Z2856 u127 127)⟩,⟨⟨(R u92 Z565 92),Z4081,(R u92 Z565 92),(R u92 Z565 92)⟩,(R Z1453 u61 61),Z2335,(R Z3183 u61 61)⟩,⟨Z769,(R u92 Z1630 92),(R u57 Z2497 57),Z3472⟩,⟨Z978,Z1849,Z2700,Z3710⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4025,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u57 Z1225 57),Z2126,Z2896⟩,⟨⟨Z633,Z4100,Z633,Z633⟩,Z1499,Z2366,(R u124 Z3307 124)⟩,⟨Z849,Z1705,Z2583,Z3534⟩,⟨(R Z1055 u69 69),(R u6 Z1915 6),Z2757,Z3760⟩⟩,⟨⟨⟨Z440,Z4043,Z440,Z440⟩,(R u92 Z1307 92),Z2238,(R u57 Z2922 57)⟩,⟨⟨(R u70 Z673 70),Z4119,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1530,(R u63 Z2398 63),Z3337⟩,⟨Z886,(R Z1742 u66 66),(R (R Z2642 u113 113) u123 123),Z3589⟩,⟨(R u70 Z1097 70),(R u7 Z1965 7),Z2790,Z3805⟩⟩,⟨⟨⟨Z480,Z4063,Z480,Z480⟩,(R u124 (R u92 Z1410 92) 124),Z2291,(R u124 (R u92 Z3096 92) 124)⟩,⟨⟨(R u71 Z717 71),Z4141,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1555,Z2468,Z3413⟩,⟨Z928,Z1801,(R u124 Z2675 124),Z3635⟩,⟨(R u71 Z1139 71),(R u71 Z2002 71),(R u63 Z2815 63),Z3839⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3885,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1184 u8 8),(R Z2059 u72 72),Z2863⟩,⟨⟨Z599,Z4085,Z599,Z599⟩,Z1482,Z2340,(R Z3210 u122 122)⟩,⟨Z792,(R u1 Z1647 1),(R u57 Z2505 57),Z3495⟩,⟨(R u92 Z988 92),Z1858,Z2707,Z3725⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4030,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u57 Z1232 57),Z2142,Z2906⟩,⟨⟨(R u6 Z642 6),Z4105,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1509,Z2371,(R Z3314 u127 127)⟩,⟨Z858,(R Z1716 u2 2),(R (R Z2591 u113 113) u122 122),Z3563⟩,⟨(R u6 Z1063 6),(R u6 Z1923 6),Z2764,Z3764⟩⟩,⟨⟨⟨Z451,Z4049,Z451,Z451⟩,Z1322,(R u124 Z2263 124),(R (R u57 Z2929 57) u61 61)⟩,⟨⟨Z682,(R (R Z4125 u43 43) u107 107),Z682,Z682⟩,(R u63 Z1538 63),(R (R Z2433 u107 107) u127 127),Z3373⟩,⟨(R Z895 u66 66),Z1746,Z2647,Z3602⟩,⟨(R u70 Z1103 70),(R u7 Z1973 7),Z2794,Z3823⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u107 107),(R (R Z4067 u43 43) u107 107),(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R u124 (R u92 Z1416 92) 124),(R Z2301 u61 61),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u71 Z729 71),Z4147,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1583 u127 127),Z2474,Z3425⟩,⟨Z939,Z1824,Z2679,Z3652⟩,⟨(R u71 Z1148 71),Z2011,(R u63 Z2820 63),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3874,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1156 71),Z2023,Z2833⟩,⟨⟨Z531,Z4072,Z531,Z531⟩,(R u92 Z1422 92),(R Z2324 u105 105),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z745,Z4154,Z745,Z745⟩,(R (R Z1610 u28 28) u64 64),Z2483,Z3439⟩,⟨Z952,Z1829,Z2686,Z3661⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4018,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1204,(R u57 Z2072 57),(R Z2885 u64 64)⟩,⟨⟨Z609,(R (R Z4092 u43 43) u107 107),Z609,Z609⟩,Z1487,Z2348,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨Z814,(R u65 Z1679 65),Z2562,Z3514⟩,⟨Z1019,Z1883,(R Z2722 u61 61),Z3746⟩⟩,⟨⟨⟨Z421,Z4036,Z421,Z421⟩,(R Z1290 u28 28),(R (R Z2166 u105 105) u122 122),Z2911⟩,⟨⟨(R u6 Z651 6),Z4111,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1519,Z2380,Z3321⟩,⟨(R Z870 u2 2),Z1725,Z2615,Z3570⟩,⟨(R u6 Z1076 6),(R u70 Z1944 70),Z2771,Z3783⟩⟩,⟨⟨⟨Z463,Z4054,Z463,Z463⟩,(R u92 Z1353 92),(R Z2271 u107 107),(R u57 Z2955 57)⟩,⟨⟨(R u7 Z697 7),Z4132,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1545,(R Z2456 u64 64),Z3382⟩,⟨Z900,Z1775,Z2654,Z3615⟩,⟨(R u7 Z1118 7),Z1979,Z2806,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3878,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1168,(R Z2034 u8 8),Z2845⟩,⟨⟨(R Z551 u28 28),Z4078,(R Z551 u28 28),(R Z551 u28 28)⟩,Z1436,Z2332,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨Z755,Z4163,Z755,Z755⟩,(R u92 Z1619 92),(R u57 Z2490 57),Z3446⟩,⟨(R Z975 u28 28),Z1837,(R u124 Z2691 124),Z3690⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z4022 u43 43) u107 107),(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1215 u72 72),Z2117,Z2893⟩,⟨⟨Z618,Z4096,Z618,Z618⟩,Z1494,Z2360,(R u124 Z3302 124)⟩,⟨(R (R Z840 u89 89) u113 113),Z1698,Z2566,Z3522⟩,⟨Z1035,Z1905,Z2754,Z3757⟩⟩,⟨⟨⟨Z433,Z4040,Z433,Z433⟩,Z1294,Z2223,(R u57 Z2918 57)⟩,⟨⟨(R u70 Z667 70),Z4116,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1526,(R u63 Z2390 63),Z3331⟩,⟨Z880,Z1733,Z2627,Z3577⟩,⟨(R u70 Z1089 70),(R u70 Z1951 70),Z2784,Z3789⟩⟩,⟨⟨⟨Z474,Z4058,Z474,Z474⟩,(R u92 Z1404 92),Z2283,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨(R u7 Z706 7),Z4136,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u63 Z1550 63),(R Z2461 u64 64),Z3388⟩,⟨Z907,(R (R Z1798 u67 67) u107 107),Z2663,Z3619⟩,⟨(R u7 Z1127 7),(R u71 Z1994 71),Z2812,Z3833⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3882,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1176,Z2048,(R Z2858 u127 127)⟩,⟨⟨Z580,Z4082,Z580,Z580⟩,(R Z1454 u61 61),Z2336,(R u125 Z3187 125)⟩,⟨Z781,Z1637,(R u57 Z2499 57),Z3483⟩,⟨(R u92 Z979 92),Z1850,Z2703,Z3712⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4026,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1226 57),Z2138,Z2897⟩,⟨⟨(R u6 Z635 6),Z4102,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1500,Z2367,(R u124 Z3308 124)⟩,⟨Z850,Z1707,Z2586,Z3545⟩,⟨(R Z1056 u69 69),(R u6 Z1918 6),Z2758,Z3761⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4044,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u92 Z1309 92),Z2241,(R u57 Z2926 57)⟩,⟨⟨(R u70 Z676 70),Z4121,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1531,(R Z2404 u43 43),Z3339⟩,⟨Z889,(R Z1743 u66 66),(R (R Z2644 u113 113) u123 123),Z3591⟩,⟨(R u70 Z1099 70),(R u7 Z1967 7),Z2791,Z3806⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u43 43),Z4064,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R u124 (R u92 Z1411 92) 124),(R Z2297 u61 61),(R u124 (R u92 Z3097 92) 124)⟩,⟨⟨(R u71 Z721 71),Z4142,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1565,Z2469,Z3415⟩,⟨Z931,Z1810,Z2676,Z3641⟩,⟨(R u71 Z1142 71),(R u71 Z2003 71),(R u63 Z2817 63),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3886,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1186 u8 8),(R Z2060 u72 72),(R Z2880 u64 64)⟩,⟨⟨(R Z601 u5 5),Z4086,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1483,Z2341,(R u63 Z3231 63)⟩,⟨(R u1 Z795 1),(R u1 Z1653 1),(R u57 Z2506 57),Z3508⟩,⟨Z990,Z1860,Z2710,Z3729⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4032,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1269,Z2154,Z2907⟩,⟨⟨(R u6 Z644 6),Z4106,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1510,Z2372,Z3317⟩,⟨Z860,(R Z1718 u2 2),(R (R Z2592 u113 113) u122 122),Z3564⟩,⟨(R u6 Z1067 6),(R u6 Z1924 6),Z2765,Z3775⟩⟩,⟨⟨⟨Z453,Z4050,Z453,Z453⟩,(R Z1344 u28 28),(R u124 Z2265 124),(R u57 Z2951 57)⟩,⟨⟨Z686,(R (R Z4126 u43 43) u107 107),Z686,Z686⟩,Z1540,Z2435,Z3375⟩,⟨(R Z896 u66 66),Z1749,Z2648,Z3603⟩,⟨Z1105,(R u7 Z1974 7),Z2796,Z3824⟩⟩,⟨⟨⟨(R (R Z524 u67 67) u107 107),Z4068,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R u124 (R u92 Z1417 92) 124),(R Z2302 u61 61),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u71 Z730 71),Z4148,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1584 u127 127),Z2475,Z3432⟩,⟨(R Z945 u67 67),Z1825,(R u124 Z2681 124),Z3653⟩,⟨(R u71 Z1150 71),Z2016,(R u63 Z2821 63),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3875,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1158,Z2025,Z2838⟩,⟨⟨Z532,Z4073,Z532,Z532⟩,Z1428,Z2329,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨Z746,Z4156,Z746,Z746⟩,(R (R Z1612 u28 28) u64 64),Z2484,Z3441⟩,⟨Z958,Z1830,(R u124 Z2687 124),Z3663⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4019,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1207,(R u57 Z2074 57),Z2887⟩,⟨⟨Z610,Z4093,Z610,Z610⟩,Z1488,Z2351,(R (R u63 Z3236 63) u64 64)⟩,⟨(R u65 Z821 65),(R (R Z1687 u105 105) u113 113),Z2563,Z3515⟩,⟨Z1022,(R Z1900 u69 69),(R u125 Z2728 125),Z3749⟩⟩,⟨⟨⟨Z424,Z4037,Z424,Z424⟩,(R Z1291 u28 28),(R (R Z2167 u105 105) u122 122),(R u57 Z2914 57)⟩,⟨⟨(R u6 Z653 6),(R (R Z4113 u43 43) u107 107),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1522,Z2382,Z3323⟩,⟨Z872,Z1727,Z2616,Z3572⟩,⟨(R u6 Z1077 6),(R u70 Z1947 70),Z2776,Z3784⟩⟩,⟨⟨⟨Z466,Z4055,Z466,Z466⟩,(R u92 Z1356 92),Z2276,(R u57 Z2956 57)⟩,⟨⟨(R u7 Z700 7),Z4133,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1546,(R Z2458 u64 64),Z3384⟩,⟨Z902,Z1778,Z2657,Z3616⟩,⟨(R u7 Z1120 7),(R u71 Z1988 71),Z2807,Z3829⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3879,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1170,Z2042,(R Z2853 u127 127)⟩,⟨⟨(R Z552 u28 28),Z4079,(R Z552 u28 28),(R Z552 u28 28)⟩,(R Z1450 u61 61),Z2333,(R (R Z3180 u61 61) u64 64)⟩,⟨Z758,(R u92 Z1620 92),(R u57 Z2493 57),Z3467⟩,⟨(R Z976 u28 28),Z1839,(R u124 Z2693 124),Z3707⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4023,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1220 57),Z2121,Z2894⟩,⟨⟨Z619,Z4097,Z619,Z619⟩,Z1496,Z2361,(R u124 Z3303 124)⟩,⟨Z845,Z1701,Z2567,Z3524⟩,⟨(R Z1051 u69 69),(R u6 Z1909 6),Z2755,Z3758⟩⟩,⟨⟨⟨Z434,Z4041,Z434,Z434⟩,(R Z1295 u28 28),Z2234,(R u57 Z2920 57)⟩,⟨⟨(R u70 Z668 70),Z4117,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1528,(R u63 Z2392 63),Z3333⟩,⟨Z882,Z1736,Z2639,Z3578⟩,⟨(R u70 Z1093 70),Z1952,Z2785,Z3801⟩⟩,⟨⟨⟨Z475,Z4059,Z475,Z475⟩,(R u124 (R u92 Z1405 92) 124),Z2285,(R u57 Z3014 57)⟩,⟨⟨Z709,Z4138,Z709,Z709⟩,(R u63 Z1552 63),Z2466,Z3390⟩,⟨Z913,Z1799,Z2666,Z3620⟩,⟨(R u7 Z1129 7),(R u71 Z1997 71),Z2813,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3883,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1178,Z2051,Z2859⟩,⟨⟨Z590,Z4083,Z590,Z590⟩,(R Z1475 u89 89),Z2337,(R u125 Z3193 125)⟩,⟨(R Z786 u72 72),Z1640,(R u57 Z2502 57),Z3488⟩,⟨(R u92 Z982 92),Z1851,Z2704,Z3713⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4027,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1229 57),Z2140,Z2902⟩,⟨⟨(R u6 Z638 6),(R (R Z4103 u43 43) u107 107),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1502,Z2368,(R u124 Z3309 124)⟩,⟨Z854,Z1710,(R (R Z2588 u113 113) u122 122),Z3546⟩,⟨Z1057,(R u6 Z1920 6),Z2760,Z3762⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4046,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1312,(R (R Z2247 u43 43) u60 60),(R u57 Z2927 57)⟩,⟨⟨(R u70 Z677 70),(R (R Z4123 u43 43) u107 107),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1534,Z2410,Z3341⟩,⟨(R Z892 u66 66),(R Z1744 u66 66),(R Z2645 u123 123),Z3593⟩,⟨(R u70 Z1100 70),(R u7 Z1968 7),Z2792,Z3816⟩⟩,⟨⟨⟨Z501,Z4065,Z501,Z501⟩,(R u92 Z1413 92),(R Z2299 u61 61),(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨(R u71 Z723 71),Z4143,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1572,Z2470,Z3417⟩,⟨Z933,Z1811,Z2677,Z3642⟩,⟨(R u71 Z1144 71),(R u71 Z2004 71),Z2818,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4015,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1187 u8 8),(R Z2061 u72 72),(R Z2881 u64 64)⟩,⟨⟨(R Z602 u5 5),Z4088,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1484,Z2343,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨(R u1 Z798 1),(R u1 Z1659 1),Z2541,Z3509⟩,⟨Z1000,Z1866,Z2712,Z3733⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4033,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1274,Z2158,Z2908⟩,⟨⟨(R u6 Z647 6),Z4107,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1512,Z2374,Z3318⟩,⟨Z863,Z1721,Z2594,Z3566⟩,⟨(R u6 Z1071 6),(R u6 Z1925 6),Z2767,Z3776⟩⟩,⟨⟨⟨Z454,Z4051,Z454,Z454⟩,(R Z1345 u28 28),(R u124 Z2266 124),(R u57 Z2952 57)⟩,⟨⟨(R u7 Z688 7),(R (R Z4127 u43 43) u107 107),(R u7 Z688 7),(R u7 Z688 7)⟩,(R u63 Z1541 63),Z2437,Z3376⟩,⟨(R Z897 u66 66),Z1752,Z2650,Z3610⟩,⟨Z1110,(R u7 Z1976 7),Z2797,Z3825⟩⟩,⟨⟨⟨(R (R Z525 u67 67) u107 107),Z4069,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R u124 (R u92 Z1419 92) 124),(R u125 Z2305 125),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u71 Z732 71),Z4149,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1586 u127 127),Z2478,Z3433⟩,⟨(R Z947 u67 67),Z1826,(R u124 Z2682 124),Z3654⟩,⟨(R u71 Z1152 71),Z2017,(R u63 Z2823 63),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1163,Z2028,Z2839⟩,⟨⟨Z534,Z4075,Z534,Z534⟩,Z1430,Z2330,Z3158⟩,⟨⟨Z749,Z4158,Z749,Z749⟩,(R (R Z1613 u28 28) u64 64),Z2485,Z3443⟩,⟨Z964,Z1831,(R u124 Z2688 124),Z3684⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4020,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1210 u72 72),(R u57 Z2081 57),Z2888⟩,⟨⟨Z612,Z4094,Z612,Z612⟩,Z1490,Z2356,(R u63 (R Z3237 u61 61) 63)⟩,⟨(R u65 Z824 65),Z1693,Z2564,Z3517⟩,⟨(R Z1025 u5 5),(R Z1901 u69 69),(R Z2749 u113 113),Z3754⟩⟩,⟨⟨⟨Z425,(R (R Z4038 u43 43) u107 107),Z425,Z425⟩,(R Z1292 u28 28),(R (R Z2168 u105 105) u122 122),(R u57 Z2916 57)⟩,⟨⟨(R u70 Z661 70),Z4114,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1523,(R u63 Z2385 63),Z3327⟩,⟨Z875,Z1730,Z2619,Z3574⟩,⟨Z1079,(R u70 Z1949 70),Z2780,Z3786⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4056,(R Z468 u66 66),(R Z468 u66 66)⟩,(R (R Z1374 u89 89) u123 123),Z2278,(R Z2972 u60 60)⟩,⟨⟨(R u7 Z701 7),Z4134,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u63 Z1547 63),(R Z2459 u64 64),Z3385⟩,⟨Z903,Z1784,Z2659,Z3617⟩,⟨(R u7 Z1122 7),(R u71 Z1991 71),(R u63 Z2808 63),Z3830⟩⟩⟩,⟨⟨⟨⟨Z161,Z3880,Z161,Z161⟩,Z1172,Z2043,(R Z2854 u127 127)⟩,⟨⟨(R Z553 u28 28),(R (R Z4080 u43 43) u107 107),(R Z553 u28 28),(R Z553 u28 28)⟩,(R Z1451 u61 61),Z2334,(R (R Z3181 u61 61) u64 64)⟩,⟨(R Z760 u8 8),(R u92 Z1624 92),(R u57 Z2496 57),Z3469⟩,⟨(R Z977 u28 28),Z1846,Z2696,Z3708⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4024,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1223 57),Z2124,Z2895⟩,⟨⟨(R Z627 u69 69),Z4098,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1497,Z2362,Z3304⟩,⟨Z847,Z1704,Z2579,Z3531⟩,⟨(R Z1053 u69 69),(R u6 Z1912 6),Z2756,Z3759⟩⟩,⟨⟨⟨Z437,Z4042,Z437,Z437⟩,(R u92 Z1306 92),Z2236,(R u57 Z2921 57)⟩,⟨⟨(R u70 Z670 70),Z4118,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1529,(R u63 Z2396 63),Z3335⟩,⟨Z884,(R Z1741 u66 66),(R (R Z2641 u113 113) u123 123),Z3579⟩,⟨(R u70 Z1095 70),(R u7 Z1962 7),Z2786,Z3803⟩⟩,⟨⟨⟨Z477,Z4061,Z477,Z477⟩,(R u124 (R u92 Z1408 92) 124),Z2287,(R u124 Z3095 124)⟩,⟨⟨(R u71 Z714 71),Z4140,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u63 Z1553 63),Z2467,Z3412⟩,⟨Z916,Z1800,Z2674,Z3632⟩,⟨(R u7 Z1130 7),(R u71 Z2000 71),(R u63 Z2814 63),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3884,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1181,Z2054,Z2860⟩,⟨⟨Z596,Z4084,Z596,Z596⟩,Z1481,Z2339,Z3198⟩,⟨(R Z791 u72 72),(R u1 Z1644 1),(R u57 Z2503 57),Z3491⟩,⟨(R u92 Z985 92),Z1852,Z2706,Z3715⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4028,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1231 57),Z2141,Z2904⟩,⟨⟨(R u6 Z641 6),Z4104,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1507,Z2369,Z3310⟩,⟨Z856,(R Z1715 u2 2),(R (R Z2589 u113 113) u122 122),Z3550⟩,⟨(R u6 Z1060 6),(R u6 Z1921 6),Z2761,Z3763⟩⟩,⟨⟨⟨Z450,Z4048,Z450,Z450⟩,(R (R Z1320 u89 89) u122 122),(R u124 Z2261 124),(R u57 Z2928 57)⟩,⟨⟨(R u70 Z679 70),(R (R Z4124 u43 43) u107 107),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1535,Z2412,Z3372⟩,⟨(R Z894 u66 66),(R Z1745 u66 66),(R (R Z2646 u113 113) u123 123),Z3596⟩,⟨(R u70 Z1102 70),(R u7 Z1971 7),Z2793,Z3817⟩⟩,⟨⟨⟨Z512,Z4066,Z512,Z512⟩,(R u124 (R u92 Z1414 92) 124),(R Z2300 u61 61),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨(R u71 Z726 71),Z4145,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1582 u127 127),Z2472,Z3424⟩,⟨Z937,Z1823,(R u124 Z2678 124),Z3651⟩,⟨(R u71 Z1146 71),Z2005,Z2819,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4016,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1190,(R Z2062 u72 72),(R Z2883 u64 64)⟩,⟨⟨(R Z604 u5 5),Z4090,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1485,Z2345,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨(R u1 Z804 1),(R u65 Z1670 65),Z2547,Z3510⟩,⟨Z1004,Z1869,Z2713,Z3735⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4034,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1275,Z2161,Z2909⟩,⟨⟨(R u6 Z648 6),Z4108,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1513,Z2376,Z3319⟩,⟨(R Z866 u2 2),Z1722,Z2607,Z3568⟩,⟨(R u6 Z1073 6),(R u70 Z1935 70),Z2768,Z3778⟩⟩,⟨⟨⟨Z457,Z4052,Z457,Z457⟩,(R Z1346 u28 28),(R u124 Z2268 124),(R u57 Z2953 57)⟩,⟨⟨(R u7 Z694 7),(R (R Z4128 u43 43) u107 107),(R u7 Z694 7),(R u7 Z694 7)⟩,(R u63 Z1543 63),Z2442,Z3378⟩,⟨Z898,(R (R Z1768 u3 3) u43 43),Z2651,Z3613⟩,⟨(R u7 Z1113 7),(R u7 Z1977 7),Z2803,Z3826⟩⟩,⟨⟨⟨Z527,Z4070,Z527,Z527⟩,(R u124 (R u92 Z1420 92) 124),(R u125 Z2316 125),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z735,Z4151,Z735,Z735⟩,Z1587,Z2479,Z3434⟩,⟨(R Z948 u67 67),Z1827,(R u124 Z2684 124),Z3656⟩,⟨(R u71 Z1153 71),Z2019,(R u63 Z2824 63),Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1831781 ok1831781)
