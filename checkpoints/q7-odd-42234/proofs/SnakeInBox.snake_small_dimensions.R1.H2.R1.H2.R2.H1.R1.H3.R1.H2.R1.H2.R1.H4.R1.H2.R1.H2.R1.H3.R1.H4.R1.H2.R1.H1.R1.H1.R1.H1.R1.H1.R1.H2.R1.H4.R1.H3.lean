import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2444241 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1153061708313116862) (lf 155653) (lf 155653)) (node (lf 125905692565667) (lf 136351925076026) (lf 125905692565667) (lf 125905692565667)) (lf 106115691405471) (lf 139103322218653)) (node (node (lf 647175) (lf 3326241) (lf 647175) (lf 647175)) (lf 4094042157) (lf 12027664488512300269574) (lf 9445746397716005191888)) (node (node (lf 14429708439) (lf 11275378728) (lf 14429708439) (lf 14429708439)) (lf 3557187619) (lf 1695823) (lf 7449976907)) (node (node (lf 14832345237) (lf 12483436602) (lf 14832345237) (lf 14832345237)) (lf 33539064487979) (lf 122060287959190) (lf 132507192107217))) (node (node (node (lf 1597603) (lf 141303956250817) (lf 1597603) (lf 1597603)) (node (lf 11342766243) (lf 131955757547606) (lf 11342766243) (lf 11342766243)) (lf 35738356260913) (lf 52232909938719)) (node (node (lf 270353) (lf 3309873) (lf 270353) (lf 270353)) (lf 1433647) (lf 13356277897) (lf 15906676933)) (node (node (lf 101715094462601) (lf 15436128358) (lf 101715094462601) (lf 101715094462601)) (lf 12685090997) (lf 16040714443) (lf 68727060930637)) (node (node (lf 10671579287) (lf 16644186232) (lf 10671579287) (lf 10671579287)) (lf 103366643761306) (lf 136904298930391) (lf 679987))) (node (node (node (lf 1122439) (lf 3285391) (lf 1122439) (lf 1122439)) (node (lf 3837174991453258285064) (lf 139653010145376) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115557105825) (lf 122610245099727)) (node (node (lf 10134659219) (lf 3227975) (lf 10134659219) (lf 10134659219)) (lf 16040452267) (lf 6107537483) (lf 130857454854342)) (node (node (lf 10404224882845128286226) (lf 11275395112) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524816023605) (lf 132506252353741) (lf 7584210991)) (node (node (lf 87046200935750735069642768) (lf 138548666662936) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570810909) (lf 423388948615217178) (lf 141303956185273))) (node (node (node (lf 9887797121271134814212) (lf 3260687) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8560118009301034123400) (lf 6644392003) (lf 53332690051105)) (node (node (lf 702645114753925252) (lf 3342687) (lf 702645114753925252) (lf 702645114753925252)) (lf 97318524526761) (lf 6241787981) (lf 16175145191)) (node (node (lf 4093878299) (lf 15436144742) (lf 4093878299) (lf 4093878299)) (lf 12416524441) (lf 48384015106068) (lf 140203907735727)) (node (node (lf 2885984291) (lf 117659824472116) (lf 2885984291) (lf 2885984291)) (lf 9298023808194401697964) (lf 68725718605901) (lf 1153060608667254972)))) (node (node (node (node (lf 286739) (lf 141304359002337) (lf 286739) (lf 286739)) (node (lf 6641602578041397330052) (lf 119859653066816) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17114341567) (lf 1826911)) (node (node (lf 1302673) (lf 3309861) (lf 1302673) (lf 1302673)) (lf 7315365933) (lf 15503777987) (lf 9445746397715736690848)) (node (node (lf 31338296188951) (lf 12483338298) (lf 31338296188951) (lf 31338296188951)) (lf 11289668610479358230546) (lf 7449747535) (lf 7449894987)) (node (node (lf 4228128799) (lf 14362484822) (lf 4228128799) (lf 4228128799)) (lf 34638576050203) (lf 1777753) (lf 132507057660081))) (node (node (node (lf 172037) (lf 9482770506747171700928) (lf 172037) (lf 172037)) (node (lf 15503532199) (lf 123159932829786) (lf 15503532199) (lf 15503532199)) (lf 292768064666533936) (lf 69825364418591)) (node (node (lf 1319057) (lf 3162431) (lf 1319057) (lf 1319057)) (lf 3154468903) (lf 14564253833) (lf 1892455)) (node (node (lf 119309428007061) (lf 16644087928) (lf 119309428007061) (lf 119309428007061)) (lf 12819308711) (lf 8781650092566125297862) (lf 132507057823917)) (node (node (lf 14966579351) (lf 17046839422) (lf 14966579351) (lf 14966579351)) (lf 68723839311931) (lf 136903762043033) (lf 2039989))) (node (node (node (lf 1122313) (lf 3211529) (lf 1122313) (lf 1122313)) (node (lf 101716168335525) (lf 16913301628) (lf 101716168335525) (lf 101716168335525)) (lf 9445602264933595545760) (lf 140202699612319)) (node (node (lf 1220629) (lf 3195211) (lf 1220629) (lf 1220629)) (lf 8781505959783715651750) (lf 120410416455883) (lf 1071984270166769830)) (node (node (lf 102815008792731) (lf 12483354682) (lf 102815008792731) (lf 102815008792731)) (lf 35737953443865) (lf 745555) (lf 69826572574767)) (node (node (lf 123708011454623) (lf 105564391079976) (lf 123708011454623) (lf 123708011454623)) (lf 106115557187741) (lf 122610245001371) (lf 8389492828))) (node (node (node (lf 1286277) (lf 3162391) (lf 1286277) (lf 1286277)) (lf 3959808043) (lf 111063963566275) (lf 436900847076180000)) (node (node (lf 47830433718291) (lf 3219847) (lf 47830433718291) (lf 47830433718291)) (lf 132503030849705) (lf 7315628109) (lf 15638257833)) (node (node (lf 4093878293) (lf 16644104312) (lf 4093878293) (lf 4093878293)) (lf 106115288703129) (lf 52232641470535) (lf 1144046262788341934)) (node (node (lf 6644097059) (lf 126455917625396) (lf 6644097059) (lf 6644097059)) (lf 9298023808193998979228) (lf 6510321693) (lf 8523726910)))) (node (node (node (node (lf 1204357) (lf 141304358969537) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855876) (lf 131954281152576) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12819325087) (lf 53332690034719)) (node (node (lf 1433735) (lf 3260711) (lf 1433735) (lf 1433735)) (lf 15906218155) (lf 118211393151171) (lf 6913024035)) (node (node (lf 3246879172297385738248) (lf 14362386518) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 33538661834773) (lf 7449731143) (lf 60480387891242)) (node (node (lf 6375596059) (lf 15033573472) (lf 6375596059) (lf 6375596059)) (lf 270248416591036442) (lf 66526963769431) (lf 9445818464107210014928))) (node (node (node (lf 1220741) (lf 9482761497348356702400) (lf 1220741) (lf 1220741)) (node (lf 15503581351) (lf 136354072559706) (lf 15503581351) (lf 15503581351)) (lf 106115691421873) (lf 123710025195727)) (node (node (lf 1812111379) (lf 3350935) (lf 1812111379) (lf 1812111379)) (lf 7449468967) (lf 15638143185) (lf 495453140528414790)) (node (node (lf 7969822190145161576596) (lf 17046741118) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12752191654) (lf 12396644407632502292496) (lf 1135039063399366828)) (node (node (lf 35736342749209) (lf 105563317338136) (lf 35736342749209) (lf 35736342749209)) (lf 68723570860077) (lf 16711884953) (lf 138555109966004))) (node (node (node (lf 6198790635083801870468) (lf 3195149) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121808009) (lf 138553901154406) (lf 97318121808009) (lf 97318121808009)) (lf 1597507) (lf 8265145767599913156766)) (node (node (lf 29139004497941) (lf 3211601) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446959) (lf 119860593524939) (lf 62129454243881)) (node (node (lf 120409073901723) (lf 14362402902) (lf 120409073901723) (lf 120409073901723)) (lf 11511308769138242289688) (lf 5839151171) (lf 8523735119)) (node (node (lf 123708011454617) (lf 15302197288) (lf 123708011454617) (lf 123708011454617)) (lf 139100906021037) (lf 120960977551514) (lf 17249050861))) (node (node (node (lf 1679517) (lf 3326231) (lf 1679517) (lf 1679517)) (lf 102815948431523) (lf 13758931139) (lf 123710025212121)) (node (node (lf 87421443301523) (lf 1106053) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607917) (lf 15906480331) (lf 136904835899561)) (node (node (lf 10805813403) (lf 17046757502) (lf 10805813403) (lf 10805813403)) (lf 136902151184553) (lf 3468384250458863616022) (lf 1974385)) (node (node (lf 11476983971) (lf 139650057355316) (lf 11476983971) (lf 11476983971)) (lf 69823350956091) (lf 8389369885) (lf 141304358887647)))) (node (node (node (node (lf 1335431) (lf 141304224686305) (lf 1335431) (lf 1335431)) (node (lf 56628003266595) (lf 119861129461846) (lf 56628003266595) (lf 56628003266595)) (lf 17114325167) (lf 69825498701903)) (node (node (lf 1695919) (lf 3260715) (lf 1695919) (lf 1695919)) (lf 12684992677) (lf 8486466157489704943750) (lf 130307766132933)) (node (node (lf 119307280507029) (lf 15033475168) (lf 119307280507029) (lf 119307280507029)) (lf 270246767524986900) (lf 14966989007) (lf 7584194637)) (node (node (lf 10805829787) (lf 15436226662) (lf 10805829787) (lf 10805829787)) (lf 855787295844155546) (lf 6510288921) (lf 9445818464106941382832))) (node (node (node (lf 73735) (lf 3219847) (lf 73735) (lf 73735)) (node (lf 57727649128487) (lf 126458870415456) (lf 57727649128487) (lf 57727649128487)) (lf 141300197744817) (lf 140202833862871)) (node (node (lf 5570224147) (lf 3260741) (lf 5570224147) (lf 5570224147)) (lf 12819243183) (lf 1044953874094915720) (lf 495452590436827174)) (node (node (lf 1269787) (lf 1187975) (lf 1269787) (lf 1269787)) (lf 12752044182) (lf 16174948559) (lf 1957999)) (node (node (lf 53328528777241) (lf 15302066200) (lf 53328528777241) (lf 53328528777241)) (lf 68723839311925) (lf 52233044189211) (lf 17249018041))) (node (node (node (lf 237573) (lf 3326221) (lf 237573) (lf 237573)) (node (lf 6789194545579406164104) (lf 139654083887216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644342851) (lf 9371950412022486253726)) (node (node (lf 83417800140907063963435012) (lf 3162463) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 91880723694654925561987088) (lf 5167996997) (lf 136904835916005)) (node (node (lf 981886983952629915) (lf 15033491552) (lf 981886983952629915) (lf 981886983952629915)) (lf 16711622837) (lf 6241804309) (lf 140203907735783)) (node (node (lf 8265006124671624741008) (lf 138549740404776) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 139101174472885) (lf 68725987057755) (lf 141304224522429))) (node (node (node (lf 385041) (lf 3277083) (lf 385041) (lf 385041)) (lf 102266125508770) (lf 1026932878448541828) (lf 141302345474265)) (node (node (lf 118208171548823) (lf 1187973) (lf 118208171548823) (lf 118208171548823)) (lf 8855301943827497320592) (lf 14832738501) (lf 16175145129)) (node (node (lf 10805813397) (lf 11275477032) (lf 10805813397) (lf 10805813397)) (lf 1531963) (lf 423386199232135190) (lf 508967238012370992)) (node (node (lf 29140078370853) (lf 123157785346106) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705567) (lf 123709890977949) (lf 140754603065566))))) (node (node (node (node (node (lf 286725) (lf 140203706269886) (lf 286725) (lf 286725)) (node (lf 99517413531813) (lf 138550948364346) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117051) (lf 1008927827197264028)) (node (node (lf 647199) (lf 3178789) (lf 647199) (lf 647199)) (lf 7315267629) (lf 12027736546106338197510) (lf 8302034753247350751392)) (node (node (lf 7895918115861830975622) (lf 12080021509) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3557187603) (lf 5436465227) (lf 7449976875)) (node (node (lf 14832607389) (lf 12885426193) (lf 14832607389) (lf 14832607389)) (lf 33539064487963) (lf 118761685827734) (lf 132507192107185))) (node (node (node (lf 873787397950718084) (lf 141303956119745) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127004935774371) (lf 136353804124246) (lf 127004935774371) (lf 127004935774371)) (lf 35738356260897) (lf 69825364451407)) (node (node (lf 401425) (lf 3195187) (lf 401425) (lf 401425)) (lf 3288719399) (lf 15638077639) (lf 130307497435301)) (node (node (lf 119309428007063) (lf 16107044869) (lf 119309428007063) (lf 119309428007063)) (lf 103915996881045) (lf 14966972615) (lf 68727060930605)) (node (node (lf 12819095707) (lf 16912449553) (lf 12819095707) (lf 12819095707)) (lf 104466155389082) (lf 123709622509721) (lf 6577340466))) (node (node (node (lf 1237127) (lf 3326211) (lf 1237127) (lf 1237127)) (node (lf 3837174995301750325256) (lf 15436906598) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115288670369) (lf 140202699612375)) (node (node (lf 10403094675) (lf 3293511) (lf 10403094675) (lf 10403094675)) (lf 12819226791) (lf 6107553867) (lf 130857454854310)) (node (node (lf 10404368998033204142098) (lf 12080021511) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339638497305) (lf 16175079633) (lf 69826572574823)) (node (node (lf 87046201075363972919820304) (lf 139648178307096) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 95507501207548606221221916) (lf 414381199000682522) (lf 1153058409375531192))) (node (node (node (lf 1286289) (lf 3293455) (lf 1286289) (lf 1286289)) (lf 8560118009301034107016) (lf 13356277955) (lf 53332690018385)) (node (node (lf 810733704834072708) (lf 3285391) (lf 810733704834072708) (lf 810733704834072708)) (lf 106114751783085) (lf 7315529805) (lf 132506789404841)) (node (node (lf 6241361947) (lf 16107044871) (lf 6241361947) (lf 6241361947)) (lf 16711622825) (lf 50583038361620) (lf 140203773452495)) (node (node (lf 6644080675) (lf 119858847760436) (lf 6644080675) (lf 6644080675)) (lf 9298023808194401697948) (lf 68725718605853) (lf 2089087)))) (node (node (node (node (lf 548883) (lf 141304359002305) (lf 548883) (lf 548883)) (node (lf 8412490009117514285188) (lf 123158187999296) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200686117039) (lf 53332690034775)) (node (node (lf 1433745) (lf 3162407) (lf 1433745) (lf 1433745)) (lf 11879686315) (lf 14430101703) (lf 9445746396616225063072)) (node (node (lf 48930482233367) (lf 12885426181) (lf 48930482233367) (lf 48930482233367)) (lf 1482805) (lf 6375989323) (lf 6644391979)) (node (node (lf 6375612447) (lf 14630469649) (lf 6375612447) (lf 6375612447)) (lf 32439015923739) (lf 6510288983) (lf 141303419314353))) (node (node (node (lf 303109) (lf 9482770506747171569856) (lf 303109) (lf 303109)) (node (lf 11745419427) (lf 15302606938) (lf 11745419427) (lf 11745419427)) (lf 292768064666533920) (lf 105784551419033653416149022)) (node (node (lf 1450129) (lf 3211583) (lf 1450129) (lf 1450129)) (lf 4228243499) (lf 15638077637) (lf 61029808365639)) (node (node (lf 101715631349897) (lf 16912449541) (lf 101715631349897) (lf 101715631349897)) (lf 12819308695) (lf 1712209) (lf 139104396091597)) (node (node (lf 14966841503) (lf 92369177608216) (lf 14966841503) (lf 14966841503)) (lf 33539064504365) (lf 16711950553) (lf 2072805))) (node (node (node (lf 9739988966106397196292) (lf 3227913) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 128104447402149) (lf 17047519358) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933595480224) (lf 140202699579599)) (node (node (lf 29138736029715) (lf 3244363) (lf 29138736029715) (lf 29138736029715)) (lf 1450033) (lf 120410282221763) (lf 130857387475110)) (node (node (lf 120409073885339) (lf 12885426183) (lf 120409073885339) (lf 120409073885339)) (lf 66524816023593) (lf 680003) (lf 8523735143)) (node (node (lf 106113677893785) (lf 117659019165736) (lf 106113677893785) (lf 106113677893785)) (lf 139101174472891) (lf 122060556427466) (lf 8389492796))) (node (node (node (lf 1417349) (lf 3211543) (lf 1417349) (lf 1417349)) (lf 3959775267) (lf 1613893) (lf 436900847076114464)) (node (node (lf 47830836387863) (lf 57349) (lf 47830836387863) (lf 47830836387863)) (lf 132504104607919) (lf 14027432139) (lf 16175145189)) (node (node (lf 6241361941) (lf 16912449543) (lf 6241361941) (lf 6241361941)) (lf 136902151184565) (lf 52232641470487) (lf 1080995317645164718)) (node (node (lf 3615787041520735256611) (lf 131953475846196) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 1564735) (lf 68725987057741) (lf 8523595838)))) (node (node (node (node (lf 1335429) (lf 141304358904033) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 136352327729216) (lf 1368103) (lf 1368103)) (lf 17114325179) (lf 53332690001999)) (node (node (lf 1695879) (lf 3309863) (lf 1695879) (lf 1695879)) (lf 11879686309) (lf 127007486173379) (lf 811075)) (node (node (lf 3246879176145877778440) (lf 14630469637) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 33538930286613) (lf 7449862223) (lf 60479716802602)) (node (node (lf 4228112407) (lf 1867793) (lf 4228112407) (lf 4228112407)) (lf 279255615845777434) (lf 53332287348761) (lf 9445818464107210014896))) (node (node (node (lf 1351813) (lf 3162371) (lf 1351813) (lf 1351813)) (node (lf 8486285992611741450374) (lf 138553095848026) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 141300197744829) (lf 140202833862875)) (node (node (lf 3422724115) (lf 3178821) (lf 3422724115) (lf 3422724115)) (lf 7449600047) (lf 1044953874766020804) (lf 495453140528414758)) (node (node (lf 7969822186296669536392) (lf 139271) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12752191638) (lf 12396716465226540220432) (lf 1080994217999302828)) (node (node (lf 53328528793625) (lf 117657945423896) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860061) (lf 1117015867454570648) (lf 2039929))) (node (node (node (lf 237585) (lf 3244301) (lf 237585) (lf 237585)) (node (lf 128104984289445) (lf 139653412798566) (lf 128104984289445) (lf 128104984289445)) (lf 4765294659) (lf 9371954918371161194654)) (node (node (lf 1946361877) (lf 3342673) (lf 1946361877) (lf 1946361877)) (lf 62125695672361) (lf 119860593516738) (lf 66527500754985)) (node (node (lf 120409073868947) (lf 14630469639) (lf 120409073868947) (lf 120409073868947)) (lf 12953526453) (lf 5839151123) (lf 8523735087)) (node (node (lf 7084274890716363292816) (lf 126455112319016) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139100906021021) (lf 122060489179290) (lf 17249050845))) (node (node (node (lf 1679533) (lf 3162395) (lf 1679533) (lf 1679533)) (lf 102816082649251) (lf 15369543875) (lf 141302345490649)) (node (node (lf 10268893331) (lf 139269) (lf 10268893331) (lf 10268893331)) (lf 132504104607913) (lf 14027432133) (lf 15638241449)) (node (node (lf 10537361557) (lf 10200743953) (lf 10537361557) (lf 10537361557)) (lf 136902151184537) (lf 423386749323591702) (lf 508967238281003088)) (node (node (lf 93469629776035) (lf 105565599039546) (lf 93469629776035) (lf 93469629776035)) (lf 69823350956079) (lf 105181121531399715726917660) (lf 141304358887615)))) (node (node (node (node (lf 1597575) (lf 141304224686273) (lf 1597575) (lf 1597575)) (node (lf 10846892702916925472774) (lf 123159664394326) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 17114325151) (lf 69825498701855)) (node (node (lf 927837191354318982) (lf 3309867) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906218149) (lf 14027382981) (lf 15638241477)) (node (node (lf 88520954929289) (lf 1867781) (lf 88520954929289) (lf 88520954929289)) (lf 252230719546621972) (lf 16040730831) (lf 7584194605)) (node (node (lf 10805829783) (lf 16107044881) (lf 10805829783) (lf 10805829783)) (lf 104466222637226) (lf 8120901657) (lf 9445818463007429755056))) (node (node (node (lf 188423) (lf 3227907) (lf 188423) (lf 188423)) (node (lf 57727649128485) (lf 131956428636256) (lf 57727649128485) (lf 57727649128485)) (lf 106115557171377) (lf 123710025162911)) (node (node (lf 3422773267) (lf 3342661) (lf 3422773267) (lf 3422773267)) (lf 16040468655) (lf 1044953874766020744) (lf 131407277777063)) (node (node (lf 50031738724379) (lf 10200743943) (lf 50031738724379) (lf 50031738724379)) (lf 1515577) (lf 132506252353743) (lf 7584211047)) (node (node (lf 53330676293661) (lf 126454038577176) (lf 53330676293661) (lf 53330676293661)) (lf 68723839311917) (lf 51133398278171) (lf 16712016089))) (node (node (node (lf 368645) (lf 3162383) (lf 368645) (lf 368645)) (node (lf 8560118009301034123428) (lf 138555109113976) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5033746499) (lf 1843297)) (node (node (lf 86321931657363) (lf 3211615) (lf 86321931657363) (lf 86321931657363)) (lf 91882494582086001678942224) (lf 6241755211) (lf 15638257893)) (node (node (lf 1286173) (lf 1867783) (lf 1286173) (lf 1286173)) (lf 12953526441) (lf 5570600981) (lf 132507192058063)) (node (node (lf 8265006124671490523280) (lf 139649252048936) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 139101174472877) (lf 6241869901) (lf 16980484317))) (node (node (node (lf 647185) (lf 3178785) (lf 647185) (lf 647185)) (lf 1417261) (lf 1630279) (lf 123709890961569)) (node (node (lf 14429659287) (lf 10200743941) (lf 14429659287) (lf 14429659287)) (lf 8855301943827497287824) (lf 15906480325) (lf 16712016041)) (node (node (lf 12684894365) (lf 12080021521) (lf 12684894365) (lf 12684894365)) (lf 34638710399027) (lf 122610110881943) (lf 508966138500743216)) (node (node (lf 10773096719422698307588) (lf 15302344762) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 11732417495893935505438) (lf 139103053766861) (lf 140754603065534))))) (node (node (node (node (node (lf 548869) (lf 141304359002361) (lf 548869) (lf 548869)) (node (lf 125905692598437) (lf 139650460008506) (lf 125905692598437) (lf 125905692598437)) (lf 12953575599) (lf 1135028616763637916)) (node (node (lf 647215) (lf 3195173) (lf 647215) (lf 647215)) (lf 4094009381) (lf 13893165251) (lf 9445746397716005191840)) (node (node (lf 1253401) (lf 12080685108) (lf 1253401) (lf 1253401)) (lf 3959840803) (lf 5436465223) (lf 7315677259)) (node (node (lf 1302559) (lf 12886089792) (lf 1302559) (lf 1302559)) (lf 34638576115755) (lf 999917878962077846) (lf 141303419363561))) (node (node (node (lf 1089541) (lf 141303419248833) (lf 1089541) (lf 1089541)) (node (lf 11745435815) (lf 138552827412566) (lf 11745435815) (lf 11745435815)) (lf 35738356162593) (lf 69825364451359)) (node (node (lf 663569) (lf 3277113) (lf 663569) (lf 663569)) (lf 4228259887) (lf 14027382921) (lf 15369543845)) (node (node (lf 119307817394325) (lf 16107217008) (lf 119307817394325) (lf 119307817394325)) (lf 12685058213) (lf 16040714439) (lf 139104396091621)) (node (node (lf 14966579355) (lf 16912621692) (lf 14966579355) (lf 14966579355)) (lf 1548349) (lf 16711885015) (lf 2072825))) (node (node (node (lf 1368199) (lf 3350935) (lf 1368199) (lf 1368199)) (node (lf 3837174995301750308872) (lf 16107995248) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 7121298999747529801888) (lf 122610245099679)) (node (node (lf 10403111059) (lf 3342663) (lf 10403111059) (lf 10403111059)) (lf 16040452263) (lf 6107521091) (lf 1071984270166769830)) (node (node (lf 10404369013426501156891) (lf 12080701492) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 66524279119913) (lf 8855446076609906966672) (lf 62129856897071)) (node (node (lf 106113677910169) (lf 98967321215016) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187765) (lf 423388398255423514) (lf 2072701))) (node (node (node (lf 1417361) (lf 3326223) (lf 1417361) (lf 1417361)) (lf 1400875) (lf 13624713411) (lf 53332689952801)) (node (node (lf 810733705035423876) (lf 3252619) (lf 810733705035423876) (lf 810733705035423876)) (lf 132503030849709) (lf 6241755205) (lf 16712016103)) (node (node (lf 4093911069) (lf 16107233392) (lf 4093911069) (lf 4093911069)) (lf 16711622809) (lf 50583441014804) (lf 140203773452463)) (node (node (lf 2886000675) (lf 123157382692916) (lf 2886000675) (lf 2886000675)) (lf 9298023808194401632412) (lf 6510321741) (lf 69826438225983)))) (node (node (node (node (lf 548899) (lf 141304358969585) (lf 548899) (lf 548899)) (node (lf 8412526037914533249156) (lf 15302393920) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200686117023) (lf 53332690034767)) (node (node (lf 1695889) (lf 3211559) (lf 1695889) (lf 1695889)) (lf 11611234469) (lf 15503843527) (lf 843875)) (node (node (lf 48932092846103) (lf 12885991488) (lf 48932092846103) (lf 48932092846103)) (lf 31339638579221) (lf 7449731147) (lf 60480388087882)) (node (node (lf 2080595991) (lf 14630920282) (lf 2080595991) (lf 2080595991)) (lf 279256166205636650) (lf 8120901719) (lf 132506789224625))) (node (node (node (lf 565253) (lf 9482770506746634698944) (lf 565253) (lf 565253)) (node (lf 127005338427555) (lf 126458467762266) (lf 127005338427555) (lf 127005338427555)) (lf 292768064398032928) (lf 105785658228184424664121374)) (node (node (lf 1712273) (lf 3277119) (lf 1712273) (lf 1712273)) (lf 7449468971) (lf 15638143173) (lf 56631493189671)) (node (node (lf 6789122479188201341064) (lf 16912523388) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12416508055) (lf 62128917192783) (lf 139104396091565)) (node (node (lf 8191210140627843104918) (lf 98966247473176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504349) (lf 15101272217) (lf 2072757))) (node (node (node (lf 9740061023700435124228) (lf 3326217) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 101716705222823) (lf 131956831289446) (lf 101716705222823) (lf 101716705222823)) (lf 9445602264933327044768) (lf 140202699579551)) (node (node (lf 1677893651) (lf 3342667) (lf 1677893651) (lf 1677893651)) (lf 35737416622121) (lf 120410416439491) (lf 1908841)) (node (node (lf 102815008776339) (lf 12886007872) (lf 102815008776339) (lf 102815008776339)) (lf 66524816023577) (lf 679955) (lf 7449927759)) (node (node (lf 123705863938201) (lf 119858042454056) (lf 123705863938201) (lf 123705863938201)) (lf 103916399665325) (lf 999920078253801626) (lf 8389361724))) (node (node (node (lf 1679493) (lf 3227927) (lf 1679493) (lf 1679493)) (lf 10994520702001000833058) (lf 5167947843) (lf 436900846807679008)) (node (node (lf 10256524826167014998022) (lf 1105925) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 106114751766697) (lf 13758980293) (lf 132506789388457)) (node (node (lf 6241624093) (lf 16912539772) (lf 6241624093) (lf 6241624093)) (lf 101716973658265) (lf 52232641372183) (lf 1144046262788145326)) (node (node (lf 11208532131) (lf 136351522422836) (lf 11208532131) (lf 11208532131)) (lf 35738356244527) (lf 68725987057693) (lf 69826371108926)))) (node (node (node (node (lf 1597573) (lf 141304358904001) (lf 1597573) (lf 1597573)) (node (lf 56627600613411) (lf 138551351017536) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866543) (lf 69825498701911)) (node (node (lf 1433759) (lf 3162411) (lf 1433759) (lf 1433759)) (lf 12685025453) (lf 127008023044291) (lf 811043)) (node (node (lf 3246879176145877762056) (lf 14630821978) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 33538661720085) (lf 14027448523) (lf 1941613)) (node (node (lf 6375596055) (lf 1867921) (lf 6375596055) (lf 6375596055)) (lf 105016045559963) (lf 66526426882073) (lf 8892402629997261095088))) (node (node (node (lf 1613957) (lf 3187075) (lf 1613957) (lf 1613957)) (node (lf 1384489) (lf 139652607492186) (lf 1384489) (lf 1384489)) (lf 106115691389105) (lf 123710025195679)) (node (node (lf 1812127763) (lf 3195205) (lf 1812127763) (lf 1812127763)) (lf 11879702699) (lf 972891882010476680) (lf 468430992672604198)) (node (node (lf 7969822190145161576584) (lf 1187847) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12349390998) (lf 14027448525) (lf 1135039063399170220)) (node (node (lf 53330676293663) (lf 119856968712216) (lf 53330676293663) (lf 53330676293663)) (lf 35738221977645) (lf 1794139) (lf 17249018089))) (node (node (node (lf 368657) (lf 3260685) (lf 368657) (lf 368657)) (node (lf 101716705222793) (lf 136355548954736) (lf 101716705222793) (lf 101716705222793)) (lf 5033730115) (lf 9371954918371161129118)) (node (node (lf 3556974613) (lf 3277149) (lf 3556974613) (lf 3556974613)) (lf 62126769446957) (lf 1679437) (lf 66528037642281)) (node (node (lf 837756402579759250) (lf 14630838362) (lf 837756402579759250) (lf 837756402579759250)) (lf 12416622761) (lf 6107586627) (lf 69826438291535)) (node (node (lf 8264866511433774596240) (lf 131952670539816) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557138605) (lf 1810525) (lf 17249050813))) (node (node (node (lf 918828892453732484) (lf 3195163) (lf 918828892453732484) (lf 918828892453732484)) (lf 95669055742114) (lf 125907840311491) (lf 123710025179297)) (node (node (lf 118207768879251) (lf 1187845) (lf 118207768879251) (lf 118207768879251)) (lf 7084346957107568115856) (lf 14832771277) (lf 16712081641)) (node (node (lf 12684861595) (lf 10201735192) (lf 12684861595) (lf 12684861595)) (lf 136901614182553) (lf 396364601467912214) (lf 508967238281003056)) (node (node (lf 1351717) (lf 117660227125306) (lf 1351717) (lf 1351717)) (lf 69823350956063) (lf 123709890977997) (lf 141304358756543)))) (node (node (node (node (lf 1335443) (lf 141304224555201) (lf 1335443) (lf 1335443)) (node (lf 10847144907794593103878) (lf 15302574166) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 9371810785588751483038) (lf 52232909938767)) (node (node (lf 1187857) (lf 3178801) (lf 1187857) (lf 1187857)) (lf 15906349229) (lf 14564253893) (lf 15638241445)) (node (node (lf 101715631349911) (lf 1867909) (lf 101715631349911) (lf 101715631349911)) (lf 270245118056103956) (lf 13893198023) (lf 8389501005)) (node (node (lf 12819112095) (lf 16107315312) (lf 12819112095) (lf 12819112095)) (lf 104466222637210) (lf 66526963769369) (lf 811091))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (node (lf 2066251531580122365960) (lf 136354475212896) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 106115557171361) (lf 140202833862863)) (node (node (lf 5570256915) (lf 3162439) (lf 5570256915) (lf 5570256915)) (lf 11745452199) (lf 1044953874766004360) (lf 128108608413863)) (node (node (lf 50031738740763) (lf 10201653272) (lf 50031738740763) (lf 50031738740763)) (lf 35737953542185) (lf 15101206733) (lf 8523751535)) (node (node (lf 53330676293657) (lf 131951596797976) (lf 53330676293657) (lf 53330676293657)) (lf 68723839311901) (lf 423388948615282762) (lf 16712016057))) (node (node (node (lf 368669) (lf 3211535) (lf 368669) (lf 368669)) (node (lf 8560081976655523119240) (lf 139654620758136) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5570617411) (lf 53332690051161)) (node (node (lf 99516071190675) (lf 3277151) (lf 99516071190675) (lf 99516071190675)) (lf 91882494649641645491191824) (lf 7315497035) (lf 128108608659625)) (node (node (lf 2214830107) (lf 1867911) (lf 2214830107) (lf 2214830107)) (lf 12953526425) (lf 50583441129540) (lf 132507192058031)) (node (node (lf 1335331) (lf 102266661453876) (lf 1335331) (lf 1335331)) (lf 139101174472861) (lf 8389369947) (lf 16980484285))) (node (node (node (lf 253959) (lf 3211553) (lf 253959) (lf 253959)) (lf 4094009387) (lf 56630687883331) (lf 123709890896033)) (node (node (lf 10671546515) (lf 10201636888) (lf 10671546515) (lf 10671546515)) (lf 8855301943827363070096) (lf 15906611405) (lf 9150666052579048063144)) (node (node (lf 14832378013) (lf 12080783412) (lf 14832378013) (lf 14832378013)) (lf 34638710399019) (lf 122609976533143) (lf 132507192107241)) (node (node (lf 99517145063587) (lf 126456320278586) (lf 99517145063587) (lf 99517145063587)) (lf 12953575611) (lf 139103053766813) (lf 140754602934462))))) (node (node (node (node (node (lf 286727) (lf 141304359002353) (lf 286727) (lf 286727)) (node (lf 125906229469349) (lf 117660629778496) (lf 125906229469349) (lf 125906229469349)) (lf 12953575583) (lf 1135030266232406172)) (node (node (lf 9961593105864873607174) (lf 3227941) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7315234853) (lf 14430036163) (lf 9445746397716005126304)) (node (node (lf 18143619768341) (lf 12482723845) (lf 18143619768341) (lf 18143619768341)) (lf 3959840787) (lf 6376005711) (lf 7315677227)) (node (node (lf 2214846487) (lf 14362001425) (lf 2214846487) (lf 2214846487)) (lf 34638576115739) (lf 122060220711062) (lf 132507057856689))) (node (node (node (lf 73733) (lf 9482770506747171700960) (lf 73733) (lf 73733)) (node (lf 127005338443943) (lf 139652339056726) (lf 127005338443943) (lf 127005338443943)) (lf 35738221944865) (lf 69825364418639)) (node (node (lf 1187977) (lf 3277117) (lf 1187977) (lf 1187977)) (lf 7449485359) (lf 15638143175) (lf 1062977070777794724)) (node (node (lf 101715094446217) (lf 16643981317) (lf 101715094446217) (lf 101715094446217)) (lf 846777897163456660) (lf 16040845519) (lf 132507057823949)) (node (node (lf 12819095703) (lf 17046683665) (lf 12819095703) (lf 12819095703)) (lf 35738222026805) (lf 14564384921) (lf 2040037))) (node (node (node (lf 1630343) (lf 3178761) (lf 1630343) (lf 1630343)) (node (lf 97318121824421) (lf 16644866168) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933595545776) (lf 140202699612367)) (node (node (lf 84672462880915) (lf 3162443) (lf 84672462880915) (lf 84672462880915)) (lf 16040583343) (lf 12175256455500821782594) (lf 127558852591782)) (node (node (lf 10404369013426501148690) (lf 12482723847) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 66524279119897) (lf 712787) (lf 69826572574799)) (node (node (lf 123705863954585) (lf 102265856147496) (lf 123705863954585) (lf 123705863954585)) (lf 106115557187757) (lf 122610379350171) (lf 68726792364093))) (node (node (node (lf 1679505) (lf 3277077) (lf 1679505) (lf 1679505)) (lf 3959791659) (lf 13624729795) (lf 436900847076180048)) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (lf 106114751783081) (lf 7315497029) (lf 136904835915945)) (node (node (lf 6241394717) (lf 16643981319) (lf 6241394717) (lf 6241394717)) (lf 106115288703145) (lf 1761367) (lf 1144046262788341966)) (node (node (lf 3422871587) (lf 15302295604) (lf 3422871587) (lf 3422871587)) (lf 9298010295745849426076) (lf 8389402717) (lf 8523726942)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304358969569) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113556504708) (lf 126456722931776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12819325103) (lf 69825498701915)) (node (node (lf 1302663) (lf 3227943) (lf 1302663) (lf 1302663)) (lf 12684992683) (lf 15503909063) (lf 6913024067)) (node (node (lf 3246879176145877778452) (lf 14362001413) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 33538661834789) (lf 6375989319) (lf 60480388087850)) (node (node (lf 4228112411) (lf 15033171985) (lf 4228112411) (lf 4228112411)) (lf 279256166205636634) (lf 5973401625) (lf 141303419117745))) (node (node (node (lf 1122437) (lf 9482770504547611443392) (lf 1122437) (lf 1122437)) (node (lf 15503515811) (lf 131956025983066) (lf 15503515811) (lf 15503515811)) (lf 292766964886405152) (lf 123710025195735)) (node (node (lf 1543675923) (lf 3309887) (lf 1543675923) (lf 1543675923)) (lf 4228243495) (lf 15637979273) (lf 61029808136231)) (node (node (lf 7969714099905612644488) (lf 17046683653) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819161239) (lf 62128917192781) (lf 1135039063399366860)) (node (node (lf 1318945) (lf 102264782405656) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 136904298930329) (lf 1876149))) (node (node (node (lf 11342651529) (lf 3178765) (lf 11342651529) (lf 11342651529)) (node (lf 128105521160359) (lf 136354877866086) (lf 128105521160359) (lf 128105521160359)) (lf 9445602263833815416992) (lf 9371954918371161194702)) (node (node (lf 3556941843) (lf 3178833) (lf 3556941843) (lf 3556941843)) (lf 62125695688745) (lf 113263389532354) (lf 66528037642343)) (node (node (lf 120407194820755) (lf 14362001415) (lf 120407194820755) (lf 120407194820755)) (lf 66524279021593) (lf 6107619411) (lf 7449927727)) (node (node (lf 123708011454621) (lf 123156577386536) (lf 123708011454621) (lf 123708011454621)) (lf 103916399665309) (lf 122060556427418) (lf 68726725247036))) (node (node (node (lf 1417373) (lf 3277079) (lf 1417373) (lf 1417373)) (lf 102816082665643) (lf 1459208065340948484) (lf 436899747296051232)) (node (node (lf 10256777031044682629126) (lf 1089543) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 132503030833321) (lf 14832738507) (lf 16712016101)) (node (node (lf 3394471143134332141588) (lf 17046683655) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 106115288604825) (lf 423386749323591750) (lf 1144045712428351662)) (node (node (lf 11476967587) (lf 138550545711156) (lf 11476967587) (lf 11476967587)) (lf 35738356244511) (lf 8389369933) (lf 69826371108926)))) (node (node (node (node (lf 1204359) (lf 141304358772929) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 139650862661696) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866527) (lf 53332690001951)) (node (node (lf 1695903) (lf 3195179) (lf 1695903) (lf 1695903)) (lf 15906250925) (lf 127008023109831) (lf 15906709733)) (node (node (lf 88520954929301) (lf 15033171973) (lf 88520954929301) (lf 88520954929301)) (lf 270246767524986916) (lf 14027448519) (lf 8389533805)) (node (node (lf 6375858207) (lf 15435874321) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 8120967257) (lf 9445818464107209818288))) (node (node (node (lf 1105927) (lf 3195139) (lf 1105927) (lf 1105927)) (node (lf 26940786663461) (lf 15302656096) (lf 26940786663461) (lf 26940786663461)) (lf 106115691323553) (lf 123710025162959)) (node (node (lf 3422740499) (lf 3227973) (lf 3422740499) (lf 3422740499)) (lf 11879702695) (lf 1044949476048404616) (lf 495453140528185382)) (node (node (lf 7969822190145161560200) (lf 1105937) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104465954029718) (lf 15101206735) (lf 1135037413527748780)) (node (node (lf 35736342732825) (lf 123155503644696) (lf 35736342732825) (lf 35736342732825)) (lf 35738221977629) (lf 52233044189259) (lf 17249018073))) (node (node (node (lf 630801) (lf 3293453) (lf 630801) (lf 630801)) (node (lf 128105521225897) (lf 138554572243056) (lf 128105521225897) (lf 128105521225897)) (lf 5570601027) (lf 9371954918370892693662)) (node (node (lf 3557007381) (lf 3342685) (lf 3557007381) (lf 3557007381)) (lf 62126769446953) (lf 5436448843) (lf 132506789404901)) (node (node (lf 981871590655615122) (lf 15033171975) (lf 981871590655615122) (lf 981871590655615122)) (lf 12416622745) (lf 6107586579) (lf 69826438291503)) (node (node (lf 8265006124671624773776) (lf 136350717116456) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557138589) (lf 6510321755) (lf 141304224653533))) (node (node (node (lf 253969) (lf 3244315) (lf 253969) (lf 253969)) (lf 102266259734699) (lf 15369609413) (lf 123710025113761)) (node (node (lf 10671562903) (lf 1089553) (lf 10671562903) (lf 10671562903)) (lf 8855234388183685070992) (lf 15906513101) (lf 136905372803241)) (node (node (lf 14832345243) (lf 11274616849) (lf 14832345243) (lf 14832345243)) (lf 9150449853405299277976) (lf 423386749323493398) (lf 508967238280806448)) (node (node (lf 29139809902627) (lf 119859250413626) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705583) (lf 139103322218715) (lf 140203773386943)))) (node (node (node (node (lf 1597587) (lf 141303956250849) (lf 1597587) (lf 1597587)) (node (lf 96218610196643) (lf 126458199326806) (lf 96218610196643) (lf 96218610196643)) (lf 1581121) (lf 69825364451415)) (node (node (lf 139273) (lf 3211569) (lf 139273) (lf 139273)) (lf 8707709976289488486564) (lf 15637995717) (lf 128108474179749)) (node (node (lf 119307817394327) (lf 15435874309) (lf 119307817394327) (lf 119307817394327)) (lf 270246767524872212) (lf 14966972619) (lf 8389500973)) (node (node (lf 14966595743) (lf 16643981329) (lf 14966595743) (lf 14966595743)) (lf 855787295844155546) (lf 15101272279) (lf 811059))) (node (node (node (lf 581639) (lf 3260675) (lf 581639) (lf 581639)) (node (lf 3837174995301750325284) (lf 138553498501216) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 141300197728441) (lf 140202833862815)) (node (node (lf 3025491222364862709779) (lf 3211591) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12819226795) (lf 1663051) (lf 131407143297191)) (node (node (lf 50031738707987) (lf 11274616839) (lf 50031738707987) (lf 50031738707987)) (lf 35737953542169) (lf 16174948557) (lf 7584211023)) (node (node (lf 87045020344130017658339344) (lf 136349643374616) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570810925) (lf 423388948615282714) (lf 16711884985))) (node (node (node (lf 630829) (lf 3244303) (lf 630829) (lf 630829)) (node (lf 8560118005452542083208) (lf 139654889193596) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 6644359235) (lf 53332690051153)) (node (node (lf 99516339658901) (lf 3318163) (lf 99516339658901) (lf 99516339658901)) (lf 91882494649641645356941328) (lf 5436448837) (lf 136905372803303)) (node (node (lf 1946378261) (lf 15435874311) (lf 1946378261) (lf 1946378261)) (lf 16711688377) (lf 50583441129492) (lf 140203907735759)) (node (node (lf 2617548835) (lf 105565196386356) (lf 2617548835) (lf 2617548835)) (lf 7084401006900703232156) (lf 6241869853) (lf 16980353213))) (node (node (node (lf 385031) (lf 3277089) (lf 385031) (lf 385031)) (lf 3288703013) (lf 56630687948871) (lf 141302345441489)) (node (node (lf 14429642899) (lf 11274616837) (lf 14429642899) (lf 14429642899)) (lf 3959857203) (lf 8707854109071898132676) (lf 7449976931)) (node (node (lf 12684861589) (lf 12482723857) (lf 12684861589) (lf 12684861589)) (lf 34638710399003) (lf 122060287959238) (lf 141303419363565)) (node (node (lf 125905424130211) (lf 131953878499386) (lf 125905424130211) (lf 125905424130211)) (lf 106115691405487) (lf 139103322218701) (lf 1153061708313116862))))))
set_option maxRecDepth 524288 in
private def p2444241 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe0c680e70212000c56e810b121606bc572891715e60fac204892f15fb18543f54af3921600ac014802715e62b64481831f074a1124225835b05962bf2579c90b122e2bcc09c8b0d120e0ccc58ac43f07392c36586892a96271854583c74b0fcd2bce09c8af3160e240c55f82ff120e2c3e1e5839c95e70164479802b00520004475880b103624bc49186150fd61f9c1598747010e217456c8af295cb242c0d7805911e6000432d81c310f620d4439814102862b94204892f0c3e2c3a573cae7124d2c3e204892f07d61faa572cae5161e24aa588c56f0a221f9a587c90b161b00ac56c8aa912052c2e3a387e69613187c3f54ae5921600ac014881d15ca2c1e1ec835308912bae179844c8217000c08480e715d6042a57ec23d11fd042e084802b0052042c49387a512561ea457e8902960b1ea44814ae9805a00a457d410b95d206f448b8003021223d4476810b125e104c20c841b120e026c582892b07521f2c214871505961c5c49188130ebe14ec3cb4b058c7a202454b87f912461ce43b1891f16071b3c580c68d0d652ba60738139021206f448b8ae9021624ba57fc7a512562bf61dc831e95f7151c2b0456b86b20cca085cadd021600b401487eb0ad6158257cc3a90f992ba657488f511da1ff43fd863d0c7e026c162833895d300ac01488131012248c4958ae9120e0ccc1ce83a5063e10a448182d706aa23fa574c02b07522aa4214890305ae2ba257bc5e70ac92bd637d8ad495e7240c41c887502820e1c18d4af18eb21fea577c4950b0d2bb628e84ce95d70fac0158029004e1094211831f047a240c574c8ff06aa0cca573c02b00521ea4572c90305fe0c6a571c22906692b8630487ea95bf100c53e4add8216063402c800111d603bc435883910ea2b3c0a14adb8c1e1faa56cc35306652b3e2a48aab805a00a42b0438985e6113a001c109031a039c1c48aab11fe084c02c8003000223ac157821b111a20e443a8141070e0dfc0158ad1062e240a555c0e7031a0e2447f8ad904260164479800111d62b4419c890305fe241c0a08aab082621d4280892f107221745674ad982120e2447f821301ce00ac0148ad115712b5e1b1833495ab16943e14ad387b601d2568c35506692b2e39d8778958b1d0c3f44ab78c86161a44cc5d90f990e26109810b02120634073838911322adc4938acb0a02084c02c88f3000223ac5628907028221d419c883907d6104c42e892f159f021c15887e8959b14ec3434acb95562b144834ac787d60ce255bc6cd04261b543698923123e1b0c39c8759125e2adc5638ac9855e1fa2563c8f3000623ac043821d10be223e472888e956f1b4c48f86d512461b3410986c30eb224bc02c8003000223ac0428627043a223441c88750286153c55b48998712084c084818d01ce016400088eb121e226449380ef155e21ac481883910ea2b0c0a04ab98636240a44cc6d31132247a555caab06710e26084802b004e0e241224aab91ea23b4208840f01350e2615183890216063402c88f3005a00a400088eb1556021c42e883910ea050c2a78560955706340738ac70546063402c80011572050c43a883910d622345554ac78546084c02c8003000223ac48f821d111a20e443a81430a9e18742b7847b0a221f9c4978ac705ae248c364c6e10eb21b22563c90b1083102419c43898712042c084818d00b2000447580ef10d221ac4368835107220f443a885f028221040a14ac5955e240c561c2ff157f00ac014831a908323cc015802711d6210410b8087048a227443d8ac3084a2afa561c05b00b223cc0e182dd0c1a14b42eb8666957f00b40148427071a2ad63d085609083243c109891f091e2ad21c4c38910822afc3698ac192361e9c4934abf82122302448c47f0ade144c35848418712063415482130216042402c88f300060004475891f043a22344478891107220f4420887510be21bc0a1808701de18742a788c1156f1b343638ab188f615ba460c02b004e091244cc6cd0e9b123c363438b91ca23021c4c18d055222641c5838901ce01640008ab102861d34487854f156e2af634687a295771d2c3f44ab98a9e187423f856e956f0aa410988f3000623ac10e888f107a217c04385010c3a23d447683390fd62ada3a6c2a90426039c4798003000223ac2b380ef10da21bc41e884110be2244043821d0a021d3447a88ed06721fa455bc92f0836106404d4ab592362ace36d86c6956308e415488f311d621d441c885d10d622345558086955f0d6419a4aad8dca1b1a555c003000223ac077821d08fe1a343a686b09133016c02c800300020504136887911c62262554c2ff075e0c5a553c5490f452a9622a84d9098e11bc46388e711652a7e2928a9e95471d94292809a9543088c37386c6953f0b1c04d4a9d901a1fe254dc73b14712a66137839e952f1d7c54ac8070ff12a4e4db80d513c929ce539800e9523054c2e74a8f8bf601d2546c85d15170184544c83910a12a1e39d86b2950b20cc0074a8381ae2a0600780611066239c4274a7f90b6239c4674a7d878a0e7253dc3b90f9529e6247857e94ef121453ac4cd08d129ce043883711d22172538c85d010d29be1b0813494db03ec2c14a6b84521b1a534c9e90d9e27aa533ca4714861b3c5224a65943a164451b4a6194c2298e2cb858d14352986511858b1479) (ReplayFast.packedGroup 6 0x169425d4be18b322f225efc0d506352f7607d835d02692f6e2cd8b7297b316f43d187090fcd2f5e07d813497ab018c47c80fb01fe03825e6c67100ce018c303862f0c092f1e1ce89808ce319c45428bc696e30e9c1c74939901602ac0548b708ce326242a386090baa02b40538671127226842c6856f179a15725e9c79b0e4a26525e3c989127226842c68bc70c12175404680891322195c5ea898517a625d45db80d5165e25f25e9c58d0152029c5e94bd58b1a02a40538bc912ea2f4e09780c9176d24e65e389890baa02a4053806311f21ea45e98975025e038c00f8939015a029c03388f90f4e11e425e4939815a029c046893900ce23e437784790dca126425a4bd38f5225f45e8c58f17052f3e16b8242979b11ac5e04bc9837a19a25e3c0e71312151c3048bc7179226825e3c609178e039c4c48547179a25d42c78572979b02a4053806311f203cc1b280e3026d2f2e3d489a0979316342b94bc781ce26243d489a1178b16345e1c5470ae52f0623d84b4977f0b5c3ba4bbd8a8e15725ddc7390fcd2ee63b78796976f151c2af4bb5845e1b2a5d9c22f0d8d2ec626785d2975f0fc456d4bad8ede1e625d5c74b0d612ea639e8ba78c2a1f9a5d2c74b0d652e8e1a9844e9743154441a4b9f8c12172a5cec54b0a9a2a020dbc1b701a2043a41bc8e9106d2a36546808697371c4c38784dd098d2e6638a8b978df21e6a5cac0d106312bee06a8afa950b2a145c9c7ab13292e461a082ff074e0c5a5c7c5470c2a15ba427c84f00c12e3620487fa971718243434b8792f22dac4cc4b7d87fa1112542ca8513222df44d285e7132a1ebc4be8b6f130a2e1c4d487af12fa02b4055808d0116019c03287c90f9a1c5438b83a5075e26744c086eb0f2a1ce43f487e707d61824307839b131a09d42e58021099d2e1e4d28a851322179c2048b8717130e943e64b87815602a42258815133a2e1638b87c89707151c5b94b7f93222dee2f387c8950b2dfc5bd87b70ce62df42c485ad12ea151c5bb89a1134a0c2c1a380d50f62157c2b08a850f8e11ac38a8717063e26740fa8b818dd61a9a542c7af12fa0234045806700ca1f243e585dd074a0ee41d7898d130a26042e58817104a133c4d4899d00421cf413a87e907d60e6a41ac83515092dee5be80ad01521a1c30489a50156019c0328b7b0bba263431989a90fce1ce439e899d0f2e1e6434b873696f72dec5bfc59f13112dee2c48b7b0b5a25d25bec58900ce018c2ea86070b3e16b44c4897516f7151c5bccb7316ef25f45bac7af13292dce06a855e96e310242264b6f87721f325b6c0d50631231e47388c687c71194276847887c30f8c03783e0966315045984b6b86b62da6114826095a70f745694b678eba08b43614b6586b60cc25b1c1cf0c021a1259fc497167d2d8627e80750c021cda5afc4950d82161c3ae875b0202026a5aec4f908f12d6e3ae8798951f17f45474b598a4214543cc480188161d844004b5788121ff25aac36f03a204d25a9c5ad0d112d4624686c0969f1b843614b4d85e6111a5a5c79b05761e425a4c48b0b052d1e1108334968b18dc5a1c48b0b092d062468b3f8eb61b0259ec04f02692cd62c68ae8962f182c3344ae7809e04ca55cc2130d852aae103825e915b021c1fd886111c622b2434c2130d6d01661d480038e2e1f2a000c00115ce2ba2000cae70006249c0008347005600a418d87a1155500060018927162e242c073890315b210244978353066a0fac000834f11fe08a459a4001962e242c073890315b2102449783eb15ce01644798029004e000447587eb022a065455c80ef038621a4473887a962f000c493834d121e2b9c0738029004e04540de8b17122d2c662838b1896770d9c575438986ce0e2259cc48f0b0d236647388d8962f167c58b4b0585ce111255cc02d005219842b2486591c22116043884510c9000e073800315720cec582890b163e241c3d489030f4a0bfc199892b07d62bfe1d7838e9573039c3d4890315fe242c1af8b1f120e0bfc55c4aff8f52240c015802915fd2cde39e87e6965b0e941ce4af7805a00a457b4b2b82a60e8a573cb2b0b36249a393c72700e904363aa87e68007000c073810d0b1e2cac4938b2d07d62b9c1a3834d12062b644854b2d965a242c573834f068e23fc4818ad915a21024114892f166b2aec48f4b338e561e6a598c7270f352bce3958af2965f102456c4b2d8052009c1a6811496571e9c48d4b1f87fa0cca43ac85d0ea6021a41ec2290d850636209839c821b000c0c680e7000223ac077886d107a217c0868b1f10ea23d447688f311d62b9c1a78347069a23fc481890b15a208a41128ad9123e1024203892f013614040438b298eae1fa2593c64b164b1d8c3fc487587d621d40018ae69647123c3604b2184522b4258fc59b021921d619d83329073084c19c410d924e01640c6800111d603bc435883910ea050c487800301ce00b4014810d15ce0cec58f85a1122e175c2b24b1f91ea23b42c08583066a0ccc0d58523163b0b0c04d4b05867e2c12573c029004e0452086c059031a000447580ef10d620e443a8141021a2b9a58dc6190cda2c6628487e6962f2b3c4898b0d8c5e160255cc02b00521ea455c4af38e5a01d235cc74b0d7121ce473887295cb123c2c14add8ea21fa2085c08702862174084c8e910e9)) (q (ReplayFast.packedGroup 6 0x8e4928022925324444a24921921a250248ac92d1279241648c893691db24a447648e9926223a2473c90511cd239647e88e491c7248447148df923a237a464c9011191230e48488c29173245445c48f987fa2c3a04dc8f9013522c647b88b0808300bc020403791de00da454c025115123c60198c5e80a300bc028404b813e012a026c09f0099012e01c804a809b00e4026409b91e2026a00dc01b0135006600c809a802f005c04d402392ca008a4a2c951004525064a68022927b25b4011493792b2008a476c969004523a64b8802291cf251401148e5927a008a471c9610045237e4ae80229193250401148c39292008a45cc955004522c649b802281230244011408f811e008a023c047004501160228022808301040114037806e008a454c8ed0045024e04980228087010c011406191620182007c8b1001d2206458888090e322c4438484d91622132043c8df010d228e46f88c290ab238c42a484391c6210a41fc8e3107d225e47188b89077239441d488791ca221a436c8e510d9212e472884a861323a4184489591d22322445c8e9112d2216474888490c7239c454486191ce225242cc8e711150c264518308810f218c043485590c2021a030c85900c1214e429806090872154030400f9086003a41fc83f001d20ee41d800e96bf006c5af4833805620ca0dbc33f036d1ae634686b898c70dd46314c39808e30e2630c35d1859200640a880096c720745b14aa3808e2a8a16ec0a305b90b6e05182da85bf028c16f41bf814206fa0e1c0a10385070605081c085b3028c16c41fb805607ea077c03b01dd03b601d80ec843700f410d421d807a0872240c03f0901120e01f848288df00b42374aa5805a2a92298c0a50a61012e013804a8a670294299404d804e013206cc02901b1317e1468c5e96bb00d45ae4499808e12622a2c0ad0a89038601880e081c700c407142f781560bda17ac0ab05e90bee05582fa85fb02ac17e41d38152074a0ecc0a903b10146020805083b702a40ed41d58152075254fc047153d040e021810281cb00c407242f981560be2108c0330421075e05481d6846701141194479806a11e2107c033041d082e019820a841b00cc106420980660822625c0a9189530860188c60910713b461043e3806a0f8a419c68f0d22003c0fd883311ce220a64dc1bd067e10aa64cc1830c0e325e03983e8992b1cf43ec4c93892e1b2a648c1cb089d323e29385190f3132363c9851b0f35322e02784ba991314943b64c878b3e15fa63ac04f026d21760b8844890a331e43a8808710ba23a44288c750e3e1c740304c8584de0b22641c47308d132060d2839c98ff05ac3e6485b90b6021a63ec29104e931ee31c87fc98f317b463bc3c10f9931d63e587c907820efc2f5806098e7186c3f540d181a20f0418c4c7182d60c6242bc06111be215a637c61f0a9e15ba636c1810d0531ae3c984f70f3131a60cf844c98cf073c2254837906e003a632c5d917092a2616c80611512227a45bc8e5116d314e0fa8c52916b23a445a4c638df616c43e14c61818605cc0714c5f83de083a62ec04f0259316e146827498b307c41cd4c578bb21f2262ac5a50b05314e38a86a694ff29fc0434c518c1e1f9a627c5430f3531363218802989706640b881d4989305c41ce4c47874a1f2a622c6fb0f851cc641285430f311c9e39487268e5f1cbc0398730917b239c45e4c4384520cc2620c22f067130fe24686c6987b17b43e681650cd130ee31487ea9873104454f4c37858209d261ac5ff0c0201d2619c6130cda14142b74433887e10cc19843df80e201cc1ef4c3183561072617c58b177930b620380f706652c760228b1c98571d8420a87fa98530ba43b08798984f106c3fe4c2592d2026a611c1a70b0d216e473885a984311942674c1f8e722e9a60ec47b182d306e04380ed10c2238c4374c1985fe0c5a60bc0e70ae930562098338982320143fc4c058e2a1f225f6c2d70ef52f0605680a717812f4e3d3899497730b5c216406793122e4c4d28bb900c6019c30385d5180a2674412898516de2dda5dccbd3134a30144ce80ad0156022c04685d50f921c545dc80ad01561c543cd86d713292f4e602899d0ce230444038bd318161fe44cc873917da1ac423d8a850afd30466088c05133a19c405680a91026304e2cf86889823018c0338606981f261457c8413130130361ad844e980b17545c98b8513492f1e1b784448fb30fac3f44603803e03145d843878ce202b4054806300ce17544c68a850c0618143448819180a20743ec899d135226141c38989178e2f62605c8070eb21fe2604c60f160d2dae3748b6a980f1ce43f44bd98e7a1fa21c3c61f0a9e0e1a5e3c3eb0112018c1f88981073a055c0628580870f2f642df87eb02720fac1c38bc6980b20243444c0387e21fa2600c6eb0f35217e42f808697a702b405586cd17a52ffe4058b5697fb007413a4bfb803e054c5d84bf981ce15da5fbc7170ee92fd62ea87cc97e70ebc3e64bf188261fea5f7c1f104e92fb63ac868d13312fae375899497d31d0c3f34be78e2e26725e6c3a913012f2639d868d0d61108e21186688faf16745e4467180ce018c33887d70c72190c30147d7979a18245f3899d13521f9c39c874b13321b8405680ab0f321f5c3ca4be793522f963048b3697c702b4053848f0dca) (q (ReplayFast.packedGroup 6 0x1e8c22381e90596012c11e4d5999be349c0fb88751ab20fe41fb87e5163535de2a38a250f3a107c66f8d27020a24ac4d1896b05fe0ac41f583f907ee0df458d861906ba03ec6ab8337042607aa687c15d1a1e135a64dc3a7193534f62a38a269a1f1e946878d3d13ae35dc6be87ea9aff03ec5724d7d868e35ee4d58d798c1218546a489ca9aef0d1c4d5859706760fac19980e701f6272c6b9c615178534f6687833b0f4a0d141a18d3d137e35cc3f54d759ade08bc2c386411a412b962d38ae49ae7182430a8d4a9ae31d2c5274d6f845e125c6904d3d937e0fac69e8d430666039c07d8bc3144535a639e8a549a8733845304d3d8c2a33845114d0f8f4a0bfc2da8d3d083e35746b48d5f157e349c66f8c190636033c06a8d651ab60ac41fc83f706fa2c6c30c87e510b6343c4274b1b8b2e350c0df8b1a85630bfc2cb831b01aa033c66f8d27157e1fa43f5861b0c320ac46ab885b14e2211c43d889d109e042468881bf028619bc1c9852f03ca012c16e823c85630a9c15682b1047a0e4c0a188771096012a6b6c1390b9d35ae6a489be9ad316d401581f703f2357c6938d651ab6359e6ac887507f20fdc3a88d578b2e355a6adc7ab12b521d62cb87eb0c32186c3f48d2703ee00ac17f8d5b03f200ac68888749acb1eac4c94d5b9a8e356c2a58d638aba358622c87a29ab720fc41d887910be050c6ad4d5f8f56291a6aec7ab13a1356e15683929ab3165c69387e70fd2186c30c83f71aaf216c42f8a71109e34442368d47107534f669e8d3e9aab165c66f8d271216252c4c182ff0fd20fdc42d885f14e2213c688846d1a8e20ec0fb831b01aa35244d84d478a9a033c2af446d8a9611b42ae4d3d8b6a0fc43f483a71a8e186430d82ff0f56256c4c98d3c9aa716245308d518b2e33d44df4d4f92e624ec1c7810b0719353637587929a97288c6a4c0fb0b4e16026a3c7eb1a8b0fc469f4d4390f621f442d8d111a832c643334d3f8f56283269ecd2706320e3c1c680cf021534ee03088bb08dd34e63a18a0e9a6f2cdc5084d358e7a2912699c3311a63084c4b84d2f8b4a12f2167c7750ee60b3c6514d2d8a3a119c2674d2b874e34a60da842a9a4f0bfc1d68d2581ae0c62691c19f0895348600d80170089343e68f86931a1d347e38784dd0e25347659b8a5482170ab40854d1b8a3e220a0aec15d1a3327bc68bc7ab13cd05760ae8d15947e344e3d58a369a1f1a5441b8d0f14e1341e51c874314753406235856082bb0574658ca5f09af1eac525415d85fe05746808d071962183c30d86191226254c4c58a330b2e28ac6878a7110be216c43d889d09ae1e8c67f8d1116e615742af845901ae033c545883b09be078c3378b91037d34462f485e5151533fe1a28cdf85fe337a26bc84b0b2e262c4a98913068a0bfc3ce854b0a9a20ec0fb8b910636306406b80d50ab20eac0df8a8b0cde14ac26b852f009628bc16e86eb047a339c0f287390e2532c63f38cb114561ce459b874b145e33fc5164cb18fce0bfc2a48cb09a0f341c5198a5b0c1e1fac1f583f11a0a28544e0835f19c134263d38a489a0f341c3078d089a1f0fdc686c7530fd1342e0fb81f91739341e6838d098f4a28c2683c7eb07e20fac3d28a131a0a338c4df4d058bae15245b94d038a96153441a4d0185fe27342a4860f0fce1ce44e88abd166e274c4ea8cff8dae2c8a67ec0fb02612dce2cc8b728aaf155c41d4cfb87e21faa67cc3f90fd533de4cb895f151933d607d858099e71a4c2aa87a299e306fc3374cef85fe1a343d185570aaa33b4359874f10be20ec13581f703d533b610b821514e533ae0d7844a99d307d43534ce78e4a1e42672c2d70851338e1ae8ce181f60cca66fc3ab03f20c5a10ec2450486077c10e48b3917a22ca66ec8c7109d336e3f38b37196f1d2c526415d995632dc3d58a33147e27bc4b589a3144a297c2a385d70b161fac1fc83f707e2157c06a815c99b30b5c19e842899af23142414cd5859e1de2669c3f907ee2a32668c13f1501333e59b89d4999b20dc43580ec99970294050866c996f32dc664ca37198b28743058a2a931b263400d8017003222e265bccb714c2331265bccb7198b28dc4f38a1d1456175c17f85470f46157c2ae85bd08c2033c26c8cc4998f1a345214cc592b6246c34a8cc388de003c45d4cbf88be14142af855d019e137c65f4cc185fe1e8a659ccb3028132fe23788b3117a20d465ec691090532ee1fb8c1a996f32dc2c587a5147d32e60df884310fd32de3d28a24996b278c30589e082bb15242eb86670cd22c6442a887f037e05742df4cb3821229c2658c5d70f461c242de4caf8a9215ca58dc669163617945464cad995a0d2c1a089c4995b27241a289de995732ac6568a290c3e286a656c60f0c2a2862655ca41144e182c51a4ca98c96193400d4ca78a32148c25d4ca5924e28f44b3899f14aa26fc3348667037206cc651c52f0a5a2a32650c19f03a9327e16082c503e5327611686ca98bf1b843604ba5808e010c2c14b0f8a4612624b8c68d174925b652c8a5312d31cec3864965834a05524b0c7171489194e04a86568c9f194c04b864e92bb06a408149598daa291a4aaca370b3a26e24a8c0ff066525365f989e6929327944f0859113d9251603881549283011c02286ca926f07bc49b493d86ca26e249bc28d0411) (ReplayFast.packedGroup 6 0x8ee6ed8d5109c22a2a03fc3f707f232ec236885f10aa00341c588dd0c56151c2ba8cbd0f45016e0ae805b00fe1fac1f88b1b0476341443a8a3084771fac11d85d70bd217944898953131628c41a285971b5508ee3f583f11a3a165c665823a80ff183c30d86191226254c4c589cd146628c42cb807f19fe253411e83f707e2376c42a8a091a2221fc40d81bf145e328c337405b82ba016c15687eb07e20ac458dcd4313b10ac615887eb07e2347443ac5990fd60fdc1fc87e719961d446a7465d875a31c2158c7eb07e217a468e87eb07e20fdc1fc83eb068a165c67f8ac319962c6c6d882b0855b175417f86090c36186432e897711fe24fc4eb85cf027235e44d5834701aa0c641d58d111bb61fa41c9838f04fa0ab46888a708cbb197443a4d518fca376c3b98cf189d22a2a32ec3430cba198406a8cf1013e0452678c3430c32186c2da807f14b6249c4b38d510fd2326c509881b14aa1d246788a709aa301fc4b38927068618646ed8cf199be344243ac6150c1233c443a8973194b35244c348758c2a186430485b5068a33fc5618d1110ea08f449d8d49129d21d61f583f11bb60ac64a5893b19c6253a03fc6190c36353c1fb807e847b0d14561823d0561016e17f815d00b621d43f583f907ee0fc465289d912ee23fc49f89d713920d1c2cb80d51036275469383190cce0eac6514ca586861fac1f883f707f2354452d8a131036337c2cc81051949354e0fb831a9aa316646a58d411a9d21d617f887513b225dc47f893f13ae0d1c2cb80d50aca349c18c83a70756272440d89d517b2186430d83f70fca376c42d8ca31516227427382d90eed2e5617f83ad172921d62da85991a9635443f4807f14b6326c509881b1ad101fe06a83430c32186c17f8d4f00fe21d418d4d518686349c30d861907ee353c493896701aa16641a182ff1a8e337c18d81f71b19353e06a859906860bfc67f8ac3063607dc687803b0072044202dc15d00b627646bd87eb07e2350e4e4881b199d016e0ae805b0fd60fc41f58d4319961fac1f8823b1a3b296c509881b1a3908ee3f583f107ee0fe41a28cff129a2b0c58d86690cce25ac4a581bf103621f44b1852f1515016e304815d1aa6016c3f48d4b0475016e3048d5300b6352e05280a10cdd08ee30a860904762534678cd4b137d08ee30c861b0b6a0bfc11d89bf11f624ec6a382b1074e353a11dc6150c32186c17f8cf1074e0cf4214838f059a16d46a3814310f2215460c803d129e08ec4b88db299e318542da8d851446243c4a782b1868a3564158405b99e2016a6a1c5971426350c4df4cf18c2a25344df8d85144525361a28d2680b718544a6805b00be33c45118a63129e0d146d54cf18c1233fc6b5494d87e20fdc30a86190c3625345128a2314c6243c4a78a071036216c6788a20929b18244a685891aa125364a6802d005215924a6c3f107ee186430d8d99067635541ae893b129a216c678cca310f633c26aac7e507e2186430d86091aaa284a6ccc3eb1b32338449d4d9987e20fdc30c861b0c12216c43d81bf0cde328c6a4894d938226c440d89bc82bb05746cc894d13e133563a48cd49bb70fe41fb8a709bb31fac1fb83f90f9a1f243338d410762138c5464dd78762375638f87ca9ba733844a44dd187621f326e6c97d002e006c00c88e6929b37344f689e50bce1e9c4a64dcf8f4e279a6e6c9e50bce25ec4a189030b2e1f343e48d4107620ecc6e787e90fd6186c3a98dcc9b9f25ec4a1890307f20fdc6e6ca710e3a2a2a2dcc38f0b721faa6e5c5dd17e537264dc8a1d1afe290a6e3c5d917e537163d38a2a9b871c1c3d14dc1803223226dfc853110e07ea6dec01911d915de299866c817315dc2b780b901d936ee67089ca815f02bc2a9857299732a2c65c8a709b730bc43cd4db78ea2216a65cc6191a822c642f58cb90cd936d60148027000204426d9cd7f12bd36ae1f883f707f236aa6d8c03f0076259c2c885769b5f306466f8dad83ee2a0205ac553016a15ca6d5ccdf151629c430c887d14e22c640df866c9b53363c520470385fe0ebc3e5838d0e061fa26ccc15d1b32369e6c78da09b4b1b943e14da38dea1f0a6d0c7a7146d2c463138b108a2314442b74d9f8c4e04326cec7a71419366e3d389b89b3336646c789ce9b33363c4ab8917131e28f46cbc34505fe0ebc5f987cb19fe3064693831909d207dc0678d958ab2214c6c9c83b1b231a4c3d14d8f8bce2fca6a1c35d1a8536362368d418c323502236c85b08da29c20aec15d1a31362e4f5874313d136260de89ac9b0f1b845914d858c1235226b3c7510fcd343e2cb885b14e234446878d830abd343e06980cd08db213c236883682bb057468a41e989ca15820aec15d1a1e276452f81e91ace27026c1c54b0a9a20da6b3cd671b0135f62d285809acf03541a1892b134625ac17f85b51a4e337c18d81f71acd32ee1fc8cba83d327640f4834514b60cf450a833b134a35f45128afd0a8e162c30a83eb0666039c2b945a98b5233d20f4c5b513b207a46c0cd0914b535f61b985a90f86318407d85810b060ccc19a86410d7a101400c82329aef0fac67041e9934625ac0f48a1507e208f643a8b9083d3041449589a312d6107c6ac8c191256268c66f841f12d604146ac82b107ee0fe46938b1b0c32216c4238d5706ba0fac17f83a51aee)))) (q (q (ReplayFast.packedGroup 6 0x1a2a018cad3005e00c447e81d106ba04da496c34507e20fac17f892d16da383440c87ab199f283411d89b8925b0d141f883f907d60bfc32d83ad0756384c4b589a3125a24ac4d28a1514923834412859b01aa0c6c0fb88ff0baa333c70b8e0f1c2b1f9c08687391c2a294270bccd31bb613946c185609c2b1b5c2a1879091ff03542cd8d471706157c6c188fe9c1f18247074ccf904a333c3934e1387e20fac40c81e90f56283448e8e130baa17dc61a8a2b05e21524223835d17b626e2709c81903d21f845798ccf839e333a708c5490b7d383e2a186809c1b28544e08825047537de1788796999f112c3c4868a85bb0b7411f48ff90d621f407781c3021d01fe02e807f1bf227545ec88ff0f4e274247fc9d513ae333c7078e0d127e23fc4bb83af05fe37dc18c862701aa272c2d189aa9c1f18244ea893f11fe25dc7078347135633d44e586271bed383e32d860907e20fe449f88ff12ee2fcc05c8df70bde17c43138a8b139621f467a8581038626ac073859b01aa043a706c3470b5a26aa704c1e303f537e603f8e091bf1382e06a81109c1336147004e07819e20ea702c5d517e5380e3d389929c031e9c5224dff88920adc6fec29505ed37e603f8d851bf137ee2d689be9bf329544cd892312c6365a6fbcbf3017217c42f78cd29beb17842f18cd299fb07441ae8cfc9b930b442144da9867e2db203fcd0900fd2196432862a9abb1a5441d407f80fe35126adc8cf0a6135166ae89d896c718ec31b8d2091ab029405187788ce30fdc6f9423b83a20d7422441e991aa02a405686710d1505760e885a317b901fe03f8d4f1a8a295c6d48a1480ff05740f48cef00fe08de6af8a5a80ff017411b805d00fe1eac1a28d2719fe0bfc55f86d50c120de44ad8993143a167c5b18a2b0c4615243d1873d0d1a1fa411d8bdb1b912d8e5b185f71bea173c0e48155018a2c3246ac0a9015a1a2203fc65b00fd225e01f803b0ae901fe1a282ff0a8e1e8c693858d0c3e225c6b28d5b068a33fc17f8abf0daa01fc5ec48978a8e03545c1856108b2139423785f3112e2352677ccef14ad07a60ae805d166e07a26fac5f70c5e1a126f8c531124b0184469413f8b8a16f409f813b0bb62a020f4ca5514ae1fac492899d07d607a44de81d10b5a0d7422483db15a630d429e868a83d31f9c1a28b9519be266c491896305fe1d446ed8cd301aa166c18d81f71b0607a42af4da987e234da53cc87f0385057602e815d14f235144144d4f868a0cf45094d4599de35145ec4d37874e3392677c7ab148929e640e8a5b14ae08de11b8bd88fcb03542b042378c1208dc4e085ad0fca33d451247e599fe1b541a2892b134625ac32d807f8c3e189c17f8d270b1a08ec6a3807e846f1f941fb83f919fe1b541a2892b134625ac17f865b172a29e45288237047621144708d3719de18aa69bc595170508de58c850f0ef21adc11b8bde94f30d145ca87e519fe1b5449589a312d6182469b823b19a629e42ca8d4f0ee6139c5de4d4f89be2ef269bc6090c4e29e651289498b3e29e20aec7eb07e234dc40e8d4e80bb05746d489f113ca01744a48df10c1218544f0882113be0fc42d287e90afe123c6f24df190422c8e67d89de929301746f887c51b5227c44f2815d105a27ac4a486090c2a2c8c4f04df38e921fa26e9c5eb0e421f226e8c5ed1a1f0ecc3e64b238b4a15fc2c0848f0916121c4f487430fd20fac1af810101fe373423688e6929336a44f58b3713e102e61d8805f8e461f2a02ecdf10f8a36a44f889e502ba20ac413805d0172182430a89e10fd2017c6f240b98fd601764f689e507f20fdc02e86090c3218543f289e11be602e44d646af850e1f2a05cc9c5017225ec4a1890300be27a46f785e71ba2343a02fc97d0dc2017a05cc97d138a1b3436989e900bf123c5af8bb30b0e03fc473405d938a2c8c3f383eb13da25ec4a1890313ca017419d834f135a374c6fa405d87ee0fe41f58771083e27b44bd894313ca37e44d6835d00ba1d5442d885f108e2274436804b00be090c120827f05b9017e4d682130d5e0cdc07d89490172278202ec3f707f21dc420f897b1286240c3a8885b10be211c44e888f0096087416e805d00be37da6fcc90312f6250c2ce8c3d1bb217ac3a88df79bae334a591cbbb138a27b436989e90d9a25ec4a1890313ca2c8c4a48df5987a179c6ec4df387d6338a434c47b10d137c66d48d189bdf1a4410a86b29bdb0b4c6f5c71b0ee937963a589e89b53016c6d48de48cd706bc3354de99096214a6f3c3ed07de29ca6f2c05b1496016c6f1c7ab14bd378629784e70ee5377e1d78d7985fe36c202dc05b1af236826eec5310eed36ce39087729563151c5584d799b1e35e26d8c34316d936ae2a8856e9b330b4c39187749b1b00a4015831c9b0b0ebc0014ca3814a328a6bdc133026a05e40eb4d7980b634263d28d089ad7151c2b74d6981fa0cca66cc3a719b1356628b854495db01c45764d4f966e295a58dcb1b0b95016e02d8d4f1aab363c51e4d4f80b6353c4ab8917131e365c4e74d518e96274a6a7cd8f00b5350e2a48abc9a3b12544764cbd8a8e2af265dc74b14a12c6e0d285d091bb06fc42a887e90eb08c4365465d81ce0442236c22b06610ac617f865c855b1cf4517405b80b6345211ec6db1645042e17f8319071e0e3406781910215) (q (ReplayFast.packedGroup 6 0x24543d788e71c7603ec47280d50b363a4445c86430ffa38fc40b890d07722fd4036c7031006005403685cb1d5714842674e3f802a004c00887ab122a2e040118e67123138ee00a801300221e9c4768b8100461c0c198833901ce00d401789110a8e16342ba8bc308f6182440187391c72040c1ae812306c2243425a88c90a56388271cc015002600443d388ed0b1a1eac48a87af11ce03dc0d088e501aa2e0c74885d51c751c0e1f58015002600443d388ed0f5624545c080230f5e239c71f8703121a0d041dc8e3919ca232271cc06b1cda00bc0198e3906520972736c2b905f138fe1f58015002600445c087af11ce2404490840907fa24c448486f300fd240600a801300221e9c47687ab122a2e0401187af11ce0d041dc842905ae24025c0c03500662e04757890c9c7b200c3c287fc9703005400980110f4e23b45c089111d5a151c3d589150f5e239c71f87031cda24642f38b7311fa0d7419983311c7a08cc3048615100224c2381c015002600443d589150f5e239c1f5840907fa24c438189089cdb0054009801117023ab43d5891500d600d401780330a861bac25b86a709321c5404c8eaa97032e047364eb791ca22e406a8e909703005400980110f56245401a80330bce1f2438a8b809d6b0d74759c0fb163d3abe7578b809d6303ec2d18b0c9d5f004400980150f5624543d788e70e2a29ea756c015002600443d589150f5e239c01a80330dae1a9c38a8ead14f62432578c81515e13ab60098011002a1ebc47387ab122a00cc01a86d70d4e1c5475683fd1c8e2422756c013002200543d58915006600d436b86a70e2a01ac756875d1d553ab60088013002a1eac48a8033006a1a9c38a806b0d8608c4755c2751d531f2c753c011002600543d589150f5e239c1d283af0736230a752c33906ba040a751c09502053a8616182329d3f0d740e884449cdb24643758e6c9d3b08cc19c4e9b86620ce407d83769d3320545c64e3f86b61bb471f4e97855e3a5a0efc1e703be0c5a74bc2a308513a5633785070a652e2e0d78b8a9d2717743e64e918a9217742af4e8f882a0e6a746c3b5062e09fc21440bf819e02fa745c5e716dd3a2628786b09d0f17543424e858bba2dba741c3b908513a0613a83a09b5b07e46d64d25876e349273fc5470f4539f61dc8b6c9b4720846d14e7b904639e62d587c29cef12343654e75963214c2739c51d0d9539c605881409cdf0efc02f4e6d806a00bc2a1859f097939ae299866e9cd3183c3f585bf07d604e41ce4b4d90362d32453c5ef0f910f0e42188a70785399e2f38b849ccb01340884e0d81aa3832718c0951c61398e1e5839a92031bcc4804e61878a0e6a72fc2bb05ed34ae1f78d2a9c7b039c07d8e3c9cbb0fe46394e5b868e2db272cc58d176d395e21681650851395640487f89ca7137c2708bbc9ca305b40b48bb69c9f1de4212866e9c9b15245ed4e4b8e8e18643f34e498c661ff2723c3af0f9539161128405066d06e629981b90cdd2bc62048af09c7f00bc0198e3e9c8718f454b4e418c122f1271fc2f304c538f65e289109c77173c45c4e3980d600bc019825f04c60adc17c4e378e861dd271ac5ef1501356625c8d59097938ce2c58b829c63025c3b54e2f880620443fe467585662a320edc1db03a619d40ce87fc9c5b01c403787369c571bd425e4e2988fa11fc53947e58a8e163c3f24e278a8612ea712c4630931388e1ce828f07450aa615481e504d9388616b86d50ef137c63e587c9077a0eec2708df09c3f1e7c18b4e1d833e074a70dc413073538664c88019002e241270bc5cf0ba6060c27780749c2b0d641984e13807e2a2c6cb4e0d875e0c62702c64b0ec6200a6fdc81718f5365e2878d8d832e29c25cac0cb06060c62543c6f3009e12e211dc68d150d00c6018805d04762e546ef8dfa999f006400d8042972b2e541d782ff068a2db211dcccf00fe01741bc80310f8a08ec1f0882507d6381470989b8999f3814018823b06f21f1470683e08d43188c086423b80620ebc03f82ff00ba08ec6d883f107d61a845cac5ad05fe0ebc6c6893b12e6365a11dc03107e20fac03f805d0476377c5068825199d08ee1f883eb00fe0174702823b0d43284c4128b94847700c41f8823b1216252c4c18d96847700c41f5807f00ba209411d882503d21a82706c05d00fe20940f4854317e6175434581d10d4323f43504e059bbe00c2350c051104a07a42a186eb097a1a8423b879b05e201d40e78e050d152e5611d89be806301fc02e8b95006124b62d5881f12592e563d2881f07e228542d5892d86be368a11bc43b166100c603f82ff00ba00c411b83a5125a296c1a28b6d0b5a2702496c3a505fe24b46d88dfa929b1b843c8492d874a0bfc1a2831901aa1eac2d689b891ff188c3f342378b120fc41fc83eb05fe196c496896b134624ac50a8a5b1c1a20941a28cff172a03545b6831b06fa29240fb88ff1c2e08dc70a86270b3e2892496cd5f103216241f883f907d60bfc32d834519fe2afc4a687ab12b6264c66780d516da0c6c1be81f711fe175470b87e1046f1c543a887e70a161c42018c07f00ba08dc1f883eb05fe0de41a2892d074a2db40188a1513822094709c1d106ba113414a83e70306150c345403185fe0d141d28b6d07e21eac40c81e9141a24744dc83db0062074461a8e0f8a82) (ReplayFast.packedGroup 6 0x24d404e88f5104a205c4ce89a916222e1c78f87491e4629c442d8a8b119e1c8c73a87cb05021dea791c0eb0c5215ca78fc387134a196c3f386291e3e3c8639187cb05021dd278fc935013a23d478ec0611516234c5388e751be61de278dc35b18852e1e05580a70d9a1b3c36a8b869df711fc28289991c422c844bc45118a2614425f1c935013a0fcc1fa8a7096f31364594c54712ea163c5bc467587e62ca226cc0ad0152262403384d91342168477d8683101e207c30489a9133a2f8c5f4899889b325d42cd806713120e1c4d28935015a02a404e808b011223d4046859f0d06182431c862f135226342ee85490abe034c2ae8e930f9238442de87e70fd6136433a4f1980c2238233ac289031e143433a4f1787521f2a5b6c5070a261dca1c3c0a9070e02b4788880910322db43048a850d053c5636e8a6a9e270b5c2174f11950a07a2787c87b03812db65b689a8870f17dc1c34f0d8daa2efa5b6cb3713392ad61a38b6d01aa2ad2785c2830851093e19c824f06653c260a983a098ff0f0463f831e9e0f16f438087e69e0b261457c8980924b24942994f038116022404685e70bba2644319898c9e0317745c24eff8bba1f2277ec1530ba13bee2d081e89df30ff41cd4ef78b1a004a564c58d1591354e1808d52959326545648999015a029c36d84bb097a11ec2358547015a02a42b786090c2a264434185d50ab92b2605680a7159216344ca85470ade11ec25d86eb17d22672564c56715921aa405680a7011a1b347794ac98c2a2644044808b011a187c4c680a90c1202b434185470b1a17dc4d285d50c4e18a449a809d11ea15742358bc10abe1f243e6816909ce0a245458a710eae2b2435b45779c7e15da77ac609160d3bce25d8e2509793bc604388930435091e1fe824702e629f2123c7af00de0ff41a9832706620e6c1ce81f102e2082c12384449ddf0bcc3c94ea1866a3a841994eed803e03821e6c3cd079e01d26f9c2a51be53bae3e487cd0e420ecc4274ee980a212da2abc4fd030601d22aac5550aad3b9e0b88156996717142de818f02c632ca772c6e31dc7089c3614ee1875e0efc1fd8863109d3b7e3268edd881a1ff276dc80b1db31d9476bc40b0ff51986330842a9dab1fa456e8e3f054e29c2769c543104a1a2a767c6c31d9e1b02768c489008d3b3e244822f008d3b362c58eca91cb25d400c801b002e2392765c1bb0bd219a270bc2d5151936ae2298daa8023004470b4b6380222d8a667c011199d35be0088d6e9a4300446904d75802235d2048c0110121023e008808e8087004402140938022024a022c01100892e960088ba4808f0044023494180222502393c0110e4d30d60088c3496c300445b04af380222bca569c01115a52a3e0088a8e80eb004403a4ec9830605dc1cf4ec78dd21b1a17cc29505f13b160ba81549d8713d425b4ec18c3e1f9a75fc17d03a936362838d8c9d7b0cec19b47ed8c520fd43f64ebb8a861b8425b4eb98aea143c2b9418b81d615cc0c5810e971715cc5c5810e9d6f0d6c1fe8c429d5f0044022804305fe30544614ea988123a9e1ad83369d3704041994e878dee1f0a71dc4091bf5142628485309c73201c3fd4c378342040a5fac61f166d2e063c0868692631b8c41e491d81ce0ce248cc0eb0c422f0a488c6090fcd243661b8e1a92131d2c6014901877a178c3e648fd82020ce247bc0d5063d23be0e4844c91cf179c5e8478b889211143c588268e07153c38148b988f614ac25b47038c3e15ca04dc53b0f2101b60de810e80d7039c08740698bce39f43d08b72806b0fd45464033900e1ff2017c54f0c1615ca008c011123900961d280158bce1f32009c5470ae9004600a801300221e9c476802f004a166c2cb858d11fa2464494815d00662432012c02501321c0c00a801300221eac48a8b81004601ac13a87171d51009600a801300221e9c47687ab122a2e0401187af11ce00d44988e6f00662484488821311ee23bc01280690be217bc545806d01360a8411888e30d9e1d0c56286b71b2e1f9a036c011002a004c3d589150bba22e42f389190baa24c43818b810f5e239c31a85cf02a20684484833306b601fa034c013002a0044019892112221c0c3d589150f5e239c5f987cd11860e94753839d057a026c63081511d6d00d6008801500261eac48a8b81006a008a019c015002600443d589151702008c0198931006b2e140088013002a1eac48a85d50bce177448c88b90c6601b2019c06b00d21ebc3d5841f07d2244438180150026004448a8b810046239c47b88ef006a00940198a7b16de39bc38a87210be21774353884f117224041fa83f107e6230c42d839d073614040a882bd013524463818015002600443d388ed0f5624545c087af11ce0ce419880e717ea24c471d89110b1a2f0c30486151c722464081835d0246047448688291d0e2dba71dc011002600543d5891517ea24c4381833106760ce407387a711da2e0401187af11ce23dc01280fb11ca03542cd8e6f021e38ec2f885e70bde214c545888710fa38fc0e1841f077239f474d8ead863e0c0411a81fa9c7f06240c587ea9c77005400980110f4e23b43d589151702008c38183310676166c3d788e701aa23dc477802516de157c3e687c912421e841e0872116ca0c6c68588c897eb1c0c19c8015002600443d388ed0f56))) (q (ReplayFast.packedGroup 6 0x119c28e88110f521fcc77080950ed53b8666782c1099e01c403984ef07d2173c1cd8e7d818a0552722c0630ffa2e1c3fc44d39a1215fc3d384d312c23912269c57f0a3a119c2694ccf80c6005c6674e459a12363470687c89c531dac401406993d228e450780691375385e4f5873b13d138362f385dd145137e607a80e3026d36be25084a509fd363603185810f6a20443d387a50f5233dc69085d30b96068406281771932055425e848b090e36346674d9789de133a6c6c041082a09cc1cd4d219a16174c2e5817709ea181a685c51509d6151267bc3e30ba6172c0bb8ae789f2181a0ecc225066101b606a833f00d9075e0eb81d902f22b9a676c363074607c41194cbf858e1daa61bc0630032006c00b891497a712e425d84f308f12e4e4078b9318f52eae245857e9727018c2d086390b021fe42bf8b87834e2a7a3dfc0630836106404680190036005c5d28ccf0f7e0cd25bfc04f04c52df6027826096eb0b140454b6b82021602045c06301152d46031864d1952006400b804500860ce258ec79d197d2a161dc8b1c80630c2c0184769846a2a1203fc7e300fd016e185805a8ecf1d9c04c8768827f152409f4b1d87823b82018c23500612ad62cd8ab4950b1f8c6fc49a9807e38a203fc30b00fd26960158d0a80b71f8c02d49a1807a33b24cec2ff1c1926661a68e7c91bb028446e4995923e33da4c8c33f1cf924662c7891893131a345d549858eba3b924c0c0a51b1925e601f8d9692eb0d6c72245178972145c25e48e380c6006400b801b11c524e629186e50d8124d60318019002e006c49048f596a202a2055c0c5186d02a60318017003600644a0409d93ae08a4527408d80c62c72045c0191a41022652f83991449018e04680890116018c4c8899516ea373404e87ab1d16269204ec09d17a62682053c5e716e502764c2809d12f2265437980a9134a24d44ce80ab014e2dac1ad8b87133224e41308d31135102a603189910bce02a2056c46b0d4d02a6046808b01122dd46e68bf313022e245be409d811a022c0448b751b9a26140318991068a23d45c989a50b2e018c4c88b7f0e2a179c046808b01122dd46e689950152029c05686a708d6027461780d5131225d42d38bdc815b265405680a70d4a2a1425e4c0f8d2636ba49ac0ad0156303c40d879a91eb2654375899d1c2e1eac4d2409d811a022c0448b751b9a018c4c88935013a23d42b085650f4217942f48d0b06353bee1a98409066139d62f38c2e9c4b1d6411e4e178e2e2dfa1c3cdf3070d35ce2098330984303ec1ab8334981f265438a872516fe26925fec01f02a92fae30c810c85030a14140823e97cf1b6c3614be38b2200ba5eac1ef04152dfe0318b7e979b08841984bcb803a038a5e0c42b085e0a9416d4bb988061fea5c1c40916c92d3e3ac8b4e96d702ac0538b6a96fb02ac054835b16f92dde7158e2509752b261418289085d136627484e30cdd01a619f80688733162c6b943878e921de20f4c167085506c62f185e11515018e0d885ad00c505763f5812f832615ca031c063130a13644d481b1014e07a441189a1159205744c44063836216b40314067877a01962f887cc80c713644d48b7713420e1c20f81b1015a02a4053808b00ca018c564898900ce1a0c3048b830fd60fac1f880fb06ae260409783e91842038c5fe839897072b244c480a9014e04dc5ea813496ef06c42d787a906ca02a40538063026e04d406080e289b306c41c389a5015a02a426c85d51e062ca62d6868292fb0b4470b44d99e2206c44be8547101e2684594846b09b216b40d8497d9312168c4be4b29977a3c4440789a10b1216344bec0ad0152262403386390d05136605480a70b1a2f045db85750192039c09741b1870e26940d88b291352136430480ad01521a1c2ea87fd0812303a26ccb29135206c426c854712ea163c1c389a5015a02a42b980e716ee1a1c2ea8b8312fa1ff45978c0e96ef2ca44d4897509b2163c1c389a50116022404686331e0626345c18e111d2625f409c83a5165e06347824b29836202b405580a916ee267459486870c121f9c39c8beb0f312ca626c85d516512dde5bb897509b2163c2a38387134a3c8c58881b1126a02b4054809d11ea2e0c73785d50be217bc545868714e218243a487e696f307c41d141b18362268441189850112022c0468387134a2de46e68a7b070e269440f8be696f306c45e54a6b8e2e2efa0d8c97503620d3473a898491c32114470862c836313641c389a512ea163c5bc85ef0be2151c04e88f51cea26140d88eb91622039c4d48813133a017c545884914d6000c75c80e70a220ee43e3897d0eee3bec283856e94d70b5c4bc804d00061084213858f022a10ac06a83a912fa26041aa8413066506c626c8387134a25d42c78e75130a2de42ee85ef0be2151c04e88f517c6204c4ce805f1516212453580eb036215cc08981971772013202fc3bb00bd29ae044808b011a263431987e3070e269432d8935013a234446d8a710a6218b4168856f08f62f34710877912f21b343678a6b13312f3639c82b3100610a42098bcc97c713644ba858f1cea26142a38935013a26a47918f2517c634345384f25870e269473a898516f217bc2f8809d11ea2a2c6eac3bb1ba93c7e237883b0166158273ac387134a2de42f785f109b2151c4ba858f0cb6) (q (ReplayFast.packedGroup 6 0x40ee30a8a36a073179c51b5037a06e162c2c789b6a06f286c2cc89b2a06b29ec819c7c90bce282a818c1a703420e8a817c07100e60f9a7a5c8251e9540b61038367064d40ae39d868d0d9e1ac23a7c2170e9e1aca16ec21505b923a600c88e89c1f2094707502989e613e4345502785ce4096202844ca0472a3c1ed85fd0bee23e41fe8151088e112c1ae81d4a0432ef42ae85491431407e23884b709d611a279bc1fd1e6d2d4e2a18b52a03b150c343501b8a9e182c2c8856ea0330c1c3d14fed84463fb280bc203064d405636e86c299a304ec6684ce5869633927e1c48f1f8540061f184b69fa31934325808a9a6f20543fd4b5181e60dda593c41b0c7e200a535ca6b140d0b3e63c8e6f059d0a3e0d283a319020a3c13a48c99192192c59387f50fe22d44649c23106723fac2be8c9c964f2324325864d164e1fec20c80a8964f232432587650fee2d42464cc93164e1fe43ac88c8992700747f18c930832106c7e84c939fc6200c35f8f68964f2c9c4018ff718823fe42c34b278832106c3f98c931fa202a40498f63200123265938b570ffa402c65683eb0826106420d8f2b1eda324c00b8935119234dc011501381f6168c2c28c7b0ff2106c54f501190e60502807c0fb06ba0cda71cc7611c7140361128338a017106420d801aa0130d847fe50078dd23e0a802c63d1ca9096617382589feb3f8c3268ff4a00708847f950018036124465440fd883603f419c4f838ec63e0a7ffc2290e993ff620d8ffb81ee0cda7fcc495008d3fde0808fbe9feb3f8c32580169fd73fcc19c8f691f7e3fac0214ff3883623f27f8c4971872103c20880a89fdf2dd43634fed8dba1b1a7f5c4950d953fa61fe839c9fcf08a41ad86e3170e3c6a7f2c2b90f2d23a600b801b11d13f8e07f85869fc3101c0468353080a3f7e66783349fbb1d6c3ae8cce9fb71e643c8829705e93f6644388529faf193408086bf0b0d3f563ac88150ffd3f4e1aa8c429fa3125424b8017008d324e11780190ec6324a494c01b002e00644944fcf846235bc2c34fcd851609d21ebc3d703a93f2e423804c9f9320c43fe4d6d8baa35b27e3c35503b13f16361823111e93f0e37486c49f8308c420c83309f7f1d8c3b28cce9f7b20c43fc4ca99952161a7ddc41310053ee615b82f69b6f1d4c6db4fb786ba2c7a7dacc2b0ff61d7c66744238b2218542f387cd08462bf2741c5ad184203ec6708c61168a02321eac3d707aa01d2678c3b91d0610ac53d8b6f05063b540b38cf09f670d941b180509c3b1a2c70e86809f6310647b24faf8daa1dca2dcc3af05fe16e45f94add87021c3a0d8c67103622b746fac74711fd2b761fc80b91bea216c77541b18ce202e43f58add0c4a216c53881b11dd51c1638285bc9f5b06a40d58c409f57106400c4fa98dd22e1a7d3c7650ff53e963468cc09f47103c00c4fa187920f1c03a4f9f83420ce27cec6db11e93e6e1e983d100e93e661fe83309f2f272c1a58a069e170a247854f9584e20e6a7c9c7fb0ffa0b0429380168aaf27443698a4280c7018c2ab4ee980c63ba2008c06300212d8e0318b629adf018c6b74d7580c635d200cc0630031005e03180168037018c00d4ca980c632a2393c0630e4d30e60318c38986b018c61a4b5f80c62d7a5b0c06316c12bce0318af295a7018c5694a8f80c62a3a551c063154501460318050953f018c54f407580c601d27c8c28907853e3e7c68a490f4a291a7c6c7ab0f4e296a7c5cdcf1f1327b47c3c7af148d3e16370875b1f0712343624f8180c6022c00b801b0032011c3624b4f8eb22d3c360848d01192f5e1b08bd69eff0d846704f7d867e2e527bdc81318f536f6031801b1b79309603186470c9230927bcc7fb16ea0ce21e6c06307990f960c183e49eef18542a385910bce2e9c63c866917b635043f58e3f056623727bac0630dca12dc25985b100a12e063bf8b809b83018c00d8dc0970f018c19a86c7170e1b0a7b9c5211ee3174c55b85cb1edf05dc73e4c81835632027b6c0630032005c00d88c29d0f0dc44108e869ed7008413a474d8dd21d327b4c0ff06713d9e0ff8c9e9ecb1d944014e7d834239f27b1c32f0d953d8638b89ea9ebf1b5c3614f5d87d62b827adc14b07413d6615c8794969303ec5a44f578c6e2eaa5bec6f916f93d260d581a30b9d3c0e20489df1e923c0c795864713c6279c3d589ef1eab0ea47494f538bae1f5a795c41b1e553c0e68b89ef1e0627ac209840913ba01644ef4f51970a27aa7a7c3bb05aa10a27a5c1d10d113c0e7818f4a9e9b179c57c4f4b8ff220544ef881313ca27bc2f38af91e93104c4ee4e718b8616f40c88e709e8f1d7c3fc4f4585ca1e5a7a1c2f1089d2dde03187930f220bc42a08c3515a61f8212acb7700c609540284f41829e31040474f3f86be3cf60d481ab06653cee1128b64817702ec0a04f3984ca1c3a79bc22304bd373e3d48dce9e6b079410d4f3383561b0c360852301193cc64f5873d13e13cbe14c839a9e5b08c43614f2b88323732794cb0713d13c9e11681f29e4b018c37a85430b56368c340837306e20144788ce2b0976118c5ae4f058dea16ac2594f038ec21d7c20d8dcc9dc3162c30586669b1b0b0c20d808a8f7f174c2e5817702a9134e2bf85811c8a134c6c6851d1dc21efc4014ee580de181a770c7a50afe160472284d31b1a) (ReplayFast.packedGroup 6 0x3e944f251378ef20a0c3b951359436279457d89b6a19b4334511858f137d3c4e5078f1313a544ce4fa912517e544c61dc89f290bb05d442e512f84560ce2896c23b147144ae665898ea24b179c50d51018ac205ac2ae508b8eea421684289d0928302a464e894097fb2d745fe809711062c6a060c0c100852ff65ae8bfd041a422c88086310c5e220c2e89125225341d437e512588f225140388e7d221944065ae908b0c122ff410691010dfa0f8c2e89125224f336c52551258c8e190c83a5101a24a440437487ad20e544968808b5d21162ff410686471106174424f8479128a01cc3748edb0eca0bf464e827904620b22891c5e71471448651289ef15f6270288fc9ff17e627aa88ec14f011d44065fe820d16ba447c880911d0c6a18c431788830ba241d684a9074a23b2d74235847907c6127c3d88071095a174473e858322394256112833106720d8484a511f97fa127c25686fd041a11ac23c83e30f6201c42e585d1163639f42c1911d0c62443485c511d9492420c53089fb21ea3c5c2f38ad91415446e3b28874a22b200c88a85ca8a5311ac2945119a186445e81c8a48a22b1484441511383923b4a887c3af07212d4619c833116a2010a828ca17140e2e9c5054e9d8b96443c2e84cb786660cc4021822b199d2ff6106905116ba422c25684ab08f20f8c03885d11cfa069465b88190d161f845fe843d066532de5ae908b095a1b8465b86f9093e08345ae83e30ba211e40388965003a069473e85830cae026474e510f834a41c2828ccb7220241442558b5d0c6a18c4525888308f2443c2e8511183a23b4a887c0710c1242e482a882505d62eec3cb5055a1fe4152886c231067141468808cb7041a12b424f84ab0dc21be4828510b9cfa1742828cb5d08f20f8c2e8807100e6259473e81a5003a160c32b80990a4e08cc828833722130d4c83951078ac2151c50e5105947a16644df5103895a12ac340510196ba422a87fc9fb07e2283287eca0307e2285282fca0114260fc482f50f185d61e5a874c6470c92431285cc01702a942265ae8680996f083471e86490c8e32dc71c9075811641766678338996f12b424f90eb08d62d74294c3e30b9618cc1cbca49148e287481c90bc841b43a4239820c85f71cf465b420da11243a485c846308ca008482e907509f212ac37a86fb0dca08343b382fb00de1e94303840f00360e56318852885f701d40a581831d0108360108415080643c417d85d302ee0e5c1ca8075053e1ea4106505da1d211cc82e50ef8e2e2842740c40f1d01417683a84ad21d2118c84485d508d641742fb840f21de43ee53090f4a0bb41d482e90f98baa430a87bca1d217a291a87acbbd143943c620a864700354176370908921d2119423184ab21e20fac82e50f38a52006a878c415082e006c323875f0a5142e60d590b8a1df10442bf86412133006484c50ed8c8643ac54f87f8a1d7190c2bf50e9a0ea439e34d8b5ca1cb419c52d50e3834e333a833c9d7149e29548338a12a1c31cec5df50dfa152289a86ecba713e9436e5008bf313d936c64ed89f11b62270a86cc05d140943562fc8074a14b435485287c8a1af151c51250d597e63d42869c7390d95434616387f8a1131a6c84450cf80ba418c2ae50cd8b3616344d950cb834e068c063808ea1930ebc1d489dea18f27ec57c8a0c9fcb0b1c7f250c58036424600c9090a17728fc2c88a24a173025c0d188830ba5423e178908ea11341d45ae83e307d642ec84490b8a187430452450b9a0ea0f8c5ae801f2172174a860d0830f9142fe5128a5b217b151c2c6855ca177007c85c85d30c8e402a85cc1770346055283ac69b20e942de23b8074a1372a4484d85ca8a3f005c28f8efca15728148558a5ea16b163449450b38eda02a283dca0114ba41ec4eb50afa15e280a858ca0314be42be4ec876913dd42b63f48a05215729646c289f0a15327d403f89e0a14f36d447d50a58e2e27fa851c71714b12dc617f8b70a1430bfc65e4ac39586241a84fcabb141d427617f8998a137220c2328092a133190484bc01b002e2e9284ac0c50205423600b80228f7b17440a987bd00863a8283ad07508260f8c84650938036424600b88dea1170f8c2e55075a11641d2846d08d0b9541d61f1907507d6424484485caa1230f8c82b85d1128b006c00b894508f1423e40d8796a11b18241f5905497fb1f843d683df02ea2ff423c5071818641c2845c41905860b1c24f83eb0d964172820d04114b542263049054a10f25843e5508585ae2832841c9611491420613981f2a0ff105420b8018a0fb1fac3f490470e86412283dc76913d941e64128796a0bf417c52e50779e2e285a82ed05d149541d60d581a30b993eae20d8faaa0e701744fd507182e60552837c05d140541b617f8afea0d7280c4f78fa514a141a652789d71426296c833c2d70e762fda0bcc133026a05e407150658a8e28827dec4091f79418e2a389f4a0c312b424f857ea0bf2aec527505d8fd2416e3a58a42a0b3204c340504fa09e294282bc6470b9541563f58a4aa0a7292c4b88a42a0a30bd44158796a09f257c51c8a4f13d2287c7bbc4231eed413652f8a250c2a28fa825d03b1439412651c8615143d411e52c8a210c2a28ea822ca5f208725c4528504194aa399c51e503f8ece14a281eca230c2a28f2532ca65148d))))) (q (q (q (ReplayFast.packedGroup 6 0x2a3c19286470c92201c255801b0ec23d123c5ca6108d61be471187ad219d1a7e192824b0baa1a7c23990c28d3f092c27c869f0c0e060c0be83250b8e182410689650c8619142328a4b073a1e2c82a49658d3e43a4192469f84961754235862f21ee11962398325a1ce092e192846504961e9434f85ca928b0d948b9469f928a0c94125801f041a11ac34f91151c9244f4324864312ca3b14037817108e61bec89487a9222e45ba894c8110896397c3fd51158d3e0c94125911508e61bec88dc7a920e54456232801f095612b42e8896502e21ed434551098c82191400d4f958a4e1db258dc6310c6a006a34fc69f064a251423991188d3f0c942328b1b0c62006c106824b1c9217440a589450d3e119458d8631003639242e8814b0c1211cc25587bb149645ac66d469f8c121a7a74ec39b056a111a34fc6e5224e1a7c23a8bfd9f422ff403a4b9f85d6112a4a2c6f504970c94232824b0b95095e179911484970c942318465003e083412582570ba22c6c76287e10d361eb474e8b9f0c8e190c3f8894510ea44a25cfcb1b0ba23a747ca91030dd22e7a881c609224d3e5630486310c5e292c89486e91f293a7630488070dc2460212bc2570c660c9432190e884af0c9423285d104963a7458d8609041a11cc8849103003e25940b8806f1d8a182401082570416292c7ca8353064d095e88d882704ad446e318801b05ce44561ad8444a2130834192824b08ca11cc2e8801f12ca05c458d8ec50c121e2c881d05514951e2e881878b0df24422881c8250c62112c175801a9f2b2cdc8a642e1a29e1f9a125c32508ca17440a58f950d362c6c231820d2206191c00d911b1c721bf4238807507a20b843f087f10495440e1928471064a11942e8814b1f2a1a6c3d68b1b0c121144106846b00ea09ec1e887e1073609bc00d85010c8218c4530910321ea20bc5258a4719b61aa450e912b166a2f142a380e70ade3edc24191351a2222fa881c6e10d36460a874c473213711ac1cb5053856e0a7a7cac32508ca17440a58b1b08e211ac23991030036083403a826f0f620f341cd4d1b878e2ff613791428de30894164424b84de092c14f46d985160e6a276c5190a4e1e5a192c32522ea172a192cbfd09da346c58d9053064a083436c86f10c8e00643de869b0dca1ed48c682990df608423dec80d18551bc682986e50c121bc437791268de31bd482944eda0a62ff410687a50de2426c7ca84ec8de3346c58d86f50db20e6c13980190c621bbc88c46d99a363bf446f86d90de21ef2829d0530c12464c874869b2301414e8c990e917fa465c34d820d0d9a13b4138839b0532414c109918ea20719043188396a1d346645fe913d02a2465c34d8325041a12ac88a864721d238e400c50e9a27a052c874876104e60e6c87883e905ca440a878c761102a43c288ac20d222946665fe913d02a21a6c8c9820d0dfa12b424f90eb222a191c83a519797fa1a6c84d8d1b1dfa237a276c5cb0b9e13b40a580749d7b010c0228ebca32b05441d151938db62ff4192847907c6127c03986e91dfa2c6c2e5821111be46442938bb4a32342041168018a31f09c40f9518d8ffa1fec3238c9f0ed5092e12582c8a3170244049808f216546265078a4d230f0ee4001518584e201d28bcc00316022932192d0e7095a1ea4192510384560b22192c69b0f5a45e43708325223114a65bd8a36864b1a6c8bc847900e62ff43d6820d22ea3bf48bd8529064a0f141cd9103012209d2881c3c5073645ec62c81ef210218c42e543258dc220a4881863111be0064116827321020c941cd4529a2aa14a28bcc69b22ea45e42e591838c124606525917da0b61f9a8bcc69b08d61eb48bc849f21d60e5a8bcc46b17fa45d434d91790df212ac82c91551dfa1b348be517f803208ac840517d998e246c4c98a4313a2292c46f8a1d220e416c0ee87e71cfe18a4059874f135226228bccbfd22ea45ec34d849f09563bf437e917711be07f43b3839522f145ee0a886350b9945e6840821f212145de31985caa20f291c50e858d220d42068408018a0b318cc82c51758d360f8a8b9d0dd0205194e04c8652a2db01fc4f3516ba2e6442e118833097fb45ac8b68bfd0df645d48398bfd22d611e403883e316ba08348bb835f221545de5fe916b095a11e403883e309562d7410691732217442c19951758f522ff28b9c7c106ca38728b6d16d0f4a2ff28b6c20d17fa3924235916b08f2127c0388073095a1bd437d90eb22da20443d487fd0ff640bc3248e5f088e112c1b981d4a2db39248b691718f5245be51b915d185e28928b6ce49222d45ae3778bfca2d34494512516794ae179c51d5123a2462942724c80f1c912ff634d8bfca2cb11ec4c451638e86300a8b0d0bd13e9457e85e8a06a2bb1f3486489dd16de27ca8add0c9226344c44ee515981ee333a8abc7c90e2e27fc57c8a10973f43648a6873d173e1f9a8aac62f0b95454e60189de82cf059c217514fa29e1faa8a8c08b199e0cda8a7c74b228945364ff807f13d5452e0628042a29301744fc51479406179c4fc514593fa0fc450750dd8352437281ed03d14b943760d085cca0a3414460190dd13f1095e3c582570895450e171829e9d4f010c0228ea6a28327c41a08a169a7334e4508513f852a0f9a89ec5cf0ba2191c441513b831e050a89cc9f91472) (ReplayFast.packedGroup 6 0x45be4678532a25744ac2cb898e8373233c0dc510786a6122c2438fe112a232da6c1c6190c3629c454585ed077a1f320f4c3bd03d21f3235ac03f007a1ad25eac4e70f9101961e08064851b0a345ea403580ce00d24bcc5f11ca21f32059c4650166290a22ecd1f08b612042638895117d0e2e287856908ba1202059d16f0f5a11944e8916f0d9a16d418580b2861320940e88b52816729244ad899312361d2c66387e713121d3c6f78abb0a1e25e40cb88b51b06217c3d1838b01660c244d4837b002a2192059ca49001602cc24085671cb2441c2f7846ea31b0f2c3f0516f88ca45bc52151818b5a45e60cc817103a545d62a191718b3e1a028b7c465198e1b348b7841f0e96264c4ad89d122e2279a8b7c4650d9a45ba8b9c2a90e2545be55d83eb131211ec4b882130e961f9c3048cc722de15fc19885a706ed45c63f389890e9e2aec2878197006222b28b7c74b1236264c4e889e7143a39fc2a3858d0fce0c0c588862912e2262423e89a0a2d703fc2438046a2c33f84199515386960d344d5514f8e9627f2855d15313b911963d58464950b18d42e74465950a119437590aaa28739042e750ab8f5e42aa89ec5f10bde213a542c6f30dd62a142328a0100fe3e2a89ac0f300852a163d78a84a15b1a3c35844a78b0e129c2c04a8588ca1bac37982fb0d9a45348588a8500fe01744f490ad0b3e18bc2bf847b205542b685890df0a8e42b455e837b00052a168a6871705f6241c4bf89fd138e277434687730fce42b40cb8003170a1d3c2708a84a253023c490809106a64542893c3af05fe0e3288dc345069e26b288bc197134143ee1d883b306fa347c66950f99f423fa2232c69708c943de17d87e8a1e70f1c148839a88c31c4438784610d1a131c4cb8cdca1df133c77e50e588d2024234dc69b20ad43563238f46a1870e742e38e3ca17f1d7c3cb4fa38ebe1ffa4b6c4111f4511963d586eb06f2119452f896d21031ebc4f8496d94a6296439d868d214624bc4d386cd170a000c737896d0e1e05b426d885711360aa411d44658f5e1bcc232505da0ba1c32833c5cf0b96052c2658074a0bf2f2452b505d8baa12fc2e5504f82a62a44711839d0ba63b940c184ef0c0d119637584650c12336a476c2650735119636686eb08ca23b4821c151171f388c85f446588ca0ff487248ed8d3a1bac10686cd2086293c52a8a5b20ce0ff44768bfd217e052c03a8b8f210240fe109823a971f14d426485cb207e3b9423d848b171d2ff61e38c59231d23b65fe90bf02a6052c47680750996172c2348ee508f6121c5c7ca61147a2e3c5114bfd80e601bc7118bfd02a629dc6de5043841a1b342329043217e052c03a905d22fe14d426484ff207e3b9423d848b209d417623290bf20be417285fc0110739417e0a9814b012201d426585cb08d23b9423d8487209f2624827505da0ba09d459550438d9a0bec2328767041a417c137839b074a0a54164821320861b348bc50618d0e12c4342505f85f61194711815320ba09c40f9839b04260e948bc9042a0bb08cc82e8a7794ee024a232c3eb07fa11926dec0171b793b962fa90d484133cbc1044b9f87fe2e7a642c71f150107ae0fb8301042a07aa34dc4cd012512be266801a895b01cc7724465995a1192255ce810739119684f87e91bca2aec4cb895f123e33c4528424b85320fa2106c20d0dca092a192c01b02a2174a125c24b095e17dc19285d508d6119424f84ad095512be232824b093e083419285d508d612b4370857f218242fa106c4af0f4a0832257c69b04960c9410685f7095a127c2ea846b095715fc87d420d84961a6c10686f521f1083634d824b09f211e400f84ad09560f8c24f83250baa08342358cf70ba617e425790e7190a05540cc8689102e42fc8778a46895f092c27c869b08f20c9467b85f907c6174c00f84af095a12ac24f85d508d6321473e81550afe0664344905f0dfa43d44148b552199417e525882521e6417a642c24b0d361754861906104961a6c1928cf7095a12ac2ea846b190a3d2c86690f4990b092c27c869b0df241841f18479064a33dc2fc80750ba6054401084ad0956127c2ea820d08d643dc1e6839b051a259464287850d12074c88ac357066143de85f90f7148d442650983b913d943de8af8b6f13cd4186192906092cb259411950f3a17e43be8b08af922bd43a640b8b56a1cf31ec33c90ea8cfb19f422550558f9a1f247a883b921dd32162e9815120aa433c642801aa19f14ec1ca50558f1a0b948794f45808e010c2c24325864a092c2e384f9041a3d1431786430c821914256849f0dde1bec2c18ccf2236415454c8a8ea0ab181c0c1839ca0a73e841cf4f45864a1e94829820d064a39247a2824b0b8e13e42ea846b0c0e01bc0be818308ca1bec894839d22e1414e2328f45064a182437291269e8b1bd4192478b947e1a7e4fc8af914150c9634f8643064a44243c5846308e6440c3048a4b0fce1ce443a4ca185820af4365469f84961a7c2fb8a610baa11ac23290f492cb0af4829478b92ca083412585c70d3e2a3c192878b22122a6417285f70bfa118c30484f90baa119425686e119423d141708a5c9e8b18248be86091482285c3eb8a6d1385328640d8ad30896111c650811d0b052a661e88a988f172594125869f0bee2a3c2e385d5041a1e2a4b2c24b0d3e)) (q (ReplayFast.packedGroup 6 0x46a63d58f03853e291a253c40b081a36f214fc0af01660a7c2ad87ab094d2e864fc89dd13e601b44d7455b9caa17dc4048f02894f0a7c05991fb094e202c5d0855a9e07172c2908cbf0ff9156e40587ad198e27ec3fe91a91e05129e05791fb1c621bf4059855b0b9e172c2908cbf0ed63f1c84a85cb0b9e129c07d80e71cfa01c4267848721d61624900455ba3f60a7c05985d52406298487a87ad13f6279c66382ff198228341a083a70ab60c62901c7d31741480651b89e7137201b450651ff947628444f5806d137947ee059829f0ff21f4c2e585cf10063d243d68f031016331c8f984af23f647f68d489faa3f73c0c25380ff065e39f4021806f04ee07cc0fa89fb172228328fbca1f0e7628828f9c4191005395e23f8bc89adb106c4014aff9b9a24d45c88f6c8a5328441d389ea853f02bc05986cd053e196c8fb852914ae24ac4b589a314a2280c4ec873b0d1a43a450a834b05ae38843ba8bc90e9e138c38d85050a62233c468885b15160fbc72b45298a520a7c05791f701661b343d78d6d15fe43a485291d70baa172c2908cbf0ed647cc38b91f9949a41947d289eaa3eb0d5c08151f38b3e129c75890eb01fe0ddc243846d008d2bfe3fc8803102e0fac8648aff000627aa6b6c9fd13fe271c874873b0e2e2efc4f94aff85fe42946b68afe993f1494290846901251a7638b89688d2f205c76e429f8a5202bc05991f50d2e1a743d791f723f632fc3b587fd012a0b0416282bb193e20c48fc87fd094e180c02187bf090e12fc26590eb0b4e0cc4219833b053e01d48f9815b14ae25ac4d18a51140627644f789c112d20bfc55e8bdf0e3226928fdc7af1ee647e68fc906b944a151c83551f3a3e642927b9c5251ee547e68f987af214947ce2ea91672246172c38b91f28c07031430185d309de173a8fbc6f30a5147d60578fbd016547ce25f8968a3db122c87549698d1a25a2294ca49016602bc29491ed23e647d282ed05d0f9147d63fe82c72016106c84851f38a42420c8f987c8a3db02cc29487f897432e843fe51e58ffa0b1c8f24ba1858e2e842538a9f1ee6333a294ca49016614a440b80af23d947ce2ea85caa3e30404667419d833a069c09a4529949202bc8418528a3df0bb422251eda106331c8f685cb097e47bc3e58a0f075227f28f7c70d0e7627fc78b8a10a3db17548634fbd9f7a200a8f3c4fd0b9547865128bd113dd02be37580aea18713bc2e950619b9a0ebc7b64e6b86962e4467f8d2b1a4e07dc6ab4aa9882a38e2057c0af148d1df63b087fa872f106c20c90d51b7902be0598cc7072e20547358a1d0a8e1df45248aa9015d1df640a87ad13ce33044fd84030ef92aa63198b568efb0f2c86187fb0efa1f82057ca1d102a28dc53280af20c227ea057c95b1326246c40a8dd10df227445ab86090c8e192405789e706a610248719150815f0d1472383af05fe33fc554871d015e0c62830d06116ad438e40a8ed78ec23b5a5d8c5c909fd1e162c68a24872f02cc1cb8bb10f0a4186323864920b3104c7da8f789cd7190c830478581662ec42098e3c872f331c3b880b30d9a201c40987850c12190c89586f91492298448d895b148627445068a37072e287481c874f0a8e019c33387cd0f92224426f82891cd51e1605987851f762ec605990591762191c3248643198e1eb44fd90e323530bfc73f8a1ca1c7373485cc4191c712ec605991e117624162830d1a9094e435471e876121c52ec683090d50ff238f43b085fd0bf6106c85c801b1761418686a87f91c7a1df43b087e10f5a0f7c2e58f49095e133a82cd1e10166477c31990590baa431c86a91e6a0b3150c319906120b216b40ed81710b9d47ae3b091e988321fea8f3c7f91c7a1d848f2c41b186d478e5068f1713f52e8632181a7094d02be0fb884f0f4602bc5d051e18166201c40991df9492477681c90c6a3b7073c34351d986de11328ebd0c90f9546a632187f89de3103432487fe924328948b48a0715f227d2232c8c315f2248207ac0f5008502ce2328a4b08ca02cc37e82350d9a264c4ad8a4514861d0c7788a37198e262411d8b071576392c30d82af235147568258b069de3290c522874312b6264c11a86cd0b6a196c66387e7131208ec55d850f032e0abc778856910c9474e3d08d24a3a3151c660484d909a22ea8e7c62f190d473617f8e5aa35346a477851cb93ca16744d651c993ba0d1c4d751c782a6024a8e2c7a10abd470e507834113d1470626484cb093146fe6f98bf6a37b25845bd48d78afe121c1ad8951179a237a12cc59b1371087e10f82588be7018446b85f29de31fa43d182af03ce3bc28ddc5eb0f9146e61a089aca2c7295c50a9163140546de4d789b115f227028dac5f50a7a1a028d9c35b07fa0cda80ccd03203220d2059c0b308ca292a735c84f1516216c46881b51cd5348e0d58d229eb73d6c0a582bf857e0e728d8c26f0735386600d8e18a35f3e841ff844a81671be405951ad86b62f344a88ea6a3570e9c1a08428a3532114462838a96472c8c4ee4b9d8aca157406b8b9ca34f024c26751a58f92391c8a351a393f22fcc4f251a186de0744227519f93fa467657c8a0e920b179c482519b8f5a27b2811ca8f05e2408a059c0b308ca291a8ccccf1006b0fcc01a51978822103c6de5193860e26a28c7c0a1014610b26e0c0171b81) (q (ReplayFast.packedGroup 6 0x36c47c444a7902a451486a8c25094e1df28a2c8150ffa435425351338f5a3d3452d50339b62373a788ce5319853a1e78b90329b6316bc527868d242216be78891330b5e36c434689fc9b6318cc3188db10d1a294c41185ab1d0e01fc622c371188936c631986090d1a294c8a287ea98c71c1c89345af8b5e1bbe3d389fa8b5f1e9417f8f11226616bc73f8a248b5f18c4319860923a2208c91885af1b62318c37791de9b631bec6d845af9046074c2d78db1875e0bfc185807f1b6148c68e88e879b461bd42d585431d0e48be0288ef2a3a347445138cfb140d2d2e40f86f50a862d2a6d4ca0d1b5226e2899d1330f4e331a4c8c93511ca264461b51339e2244cc917923113fe1e945019147170948c63d291d1144a45a45f9522f8f4a48bc83189f9228e2dcc4d78da386e616c46d1522f861648bc410805d05e61bdc6478f3f0cad48be3238649245a0d7c2049150a45b102c915c80d0ef948a60558332a26734243e2913313e6451c5b751339982151c8994a838baa3b942af8d4704f62a0a913c2ed040a2dfa912c5130a0e1dda645c5ad0a86322a910c84f10a620d444380cf06320c7419e81fa872f0e5c3fe5211a4222802599c53f1665487e06b85e90abd48468e88a22a0fb035c2af4f1181c228041858f1090a31d4c4284eeb81723baa649c7e320f90f3e20c8c92851f06ac14740bf860602fa123c3cf048d37666658dd88217144c0854df1814a37c2828c7e320a13b560518ed4963b00fc58e520b8f5a345a018c7e30061480e1a992029d3b0ffc74e5095812a4252649c76519250a3e04a828e9e4b208479244d39726134a3b4c30b0ed108663488218a253024c894474f8d1a1d3a741c3571d0501b62cc806c9dc3175c7704f718c863dc25bbc82516ed2d3e3708b4e817f153405f4d75846235d234bc63f0d2d07ae34881eaa11f1cb4847510f85fe443a28fc51f1521409e1ad902699fb168c67e50138c72404a5a4c5a716913c162a18f049aa70d146a94d6f846235ba72ac6331ca93b9e0cc8ee680c70a7403152019516213c538821910692dfe1b78b7e837f151c5b986670cde185c0df51a39bc211ba694c3ef1a5142461a08d2b05fe1b3c1d38319019e253c4c3890f212233045e4823b0a9615640ef8837117e29c41c5852d0ccd467606b85e91cb145ae05080a3085d428630b8745836a19a210cc74504321aca848c7451d2e1aca839c7e70d5639fa795ca971e5600ca788c0e1149e288c85089ec9d5747445034e7989e21cca5d6c5a50b0245ac2bf40e18f4a1e9c07045af86e239e21bac5af06e92b5623e86b886eb0dd43e1493d874e0bfc6d4425588363db2095c81f0b561f0c095825481c3038468441d3904616bc1b987c281c303840e98823053e0d7c73c41d381c216ac52189fb141a074c070893d101e292c90a8c02927b27ec50683a9053e1f0c3d48363127a279c6bc89d083a7038440f8f251d56038440f829f15aa16842c0854302561a24340817d0336074a56aceab06ca038414f907315aa09525a9ccc70f4504ae40f854316a61a040958f1084ab207c2a186890d0205f40e98097012a09545d650738b560382755c0e1103e0a7c73c4ad5903e392454e90d508322b52070c0e1241634243d487b7146d2bb620d892895ab106c46bc01700361efc755807109de05542e740e181c2235c1ac83632435235e46b8e33053e038446b882d0f8616940708ad486d70dac1b8907291af290c07087a920e62b542d285810afe235c080848b090e10148484ad5949648543c5d04b0fcd0386070878b147e245c4ab898f13f2290450583f115aa1ea44f28aed0b5226da576c33f19e12b563c58a4114720384900478b95aa1e2c2d285810afe173c2e58e7d08ce2bb2719d12323392b560708ad51406297c8268cfb14292b563d480e10f6f179c8ae478f942e3a2c4f840e186be28dc3c780e114851e3e14f882115a9038614f87a90f6603842f38f8e81c320843e185b12422373c0708173944e2f444e140e181c22c4c4fa40e197e6373a061c0c302e603823c5d1a3104217543c591a30f1e1edc2bf85811756121c6cb8f6e8f1f468c41084ad0baa0a7c3db87a90f7233dc9118e3300ba013c71584b90a721e3c24c82630042083a719ce3313de2be44ef51a3a43e1ea48d1829f0f8617549109223a2ba280a910c36300b9468e2ea919d0b4a373c3d485d52442488c8d18a3ea447318c719d15d144a38cc4e0521f853e0d7c3d487c3243e0bcc90692218b4a48844fa8a05162627e2910c7a900b946764fe919d14a1487e90e921f0c0d487627e921ca43f060c0be844ea43b13d43cd520d80ba27f28efc07f14950a7e14f87a5053e1bbc8ef4179999e005c0bc520980ba27728efd20d053e482490591df101e1fe437d8a490e721b3452289d1141a25845df520d853e1bec904920d243727ec8b68a4aa433453452c521794ae1d0c52f5215948a1d0c52552139406297c51f89c1142a27bc87e8c9aa42347844e0520f80324232906c7a9053d482e4088b56a4131bd414f520783da0112902c5471395480e7f08cb6a4031d2c82851fb8e96289a8d4cde513e141a682d8a4a9e071fe483487fc9de338c4778429f9e061bcc14f50699ee632fa14fc0af053e46a405986cd20d13dbe2e58f6f0ba541a652a8a5b0e2e41a48748b7b1479) (ReplayFast.packedGroup 6 0x2ed60108b5d18b2088c7d084f5091a3dd253ac0e1231633dc4a2c49314e916a63d2904f128a16a4070494581c21e94827918b0dca12243b3494181c22a444a0896d231612344a249918a4214745da494184962a4407085cb0b9e054485989412316133c3d49191045a01cc3d38b65042125067b59067078e0e6a125c0e10f4e264412587a5209e33dc4a084970afe2ff43dd8bb297fb12b48c58ff908d213bc3038ec9194209d25d6c01b003232da125ca910b96092c24b896d0a422ed465b424b9522173c3d487a5029605448598f6b0736092c8c88ad79ff215fc3dd87669543092c8c849919282026404b87a701c21b9424688f50a3626443d2904f15ae00845508b5d1ee92b5e67b8a7693232504070848d152225b44a2809292db026404b84af0b9525161178bb518820cc42908944928303843d287a9209e36c4372894119320e6c859876704e63b424a0c0e10dca2e3c0a587a50f5236c482790b30ece3dac24480470736092c79347678d8e1b04162876c8def3fbc4a045af8d8608b40f891951f0116a63728ecf045e3104198876d06ca3a8a2d0ca1d1496412c6b544d38d8e2dd4360412b8a42147436040e18256134c31980e1072b104c724412b89a61ecc6e7812b0b5e18bc070412b8f4e1ea43d284d3025618bc2d085810dee0e544118bab1e4a46d466783ff0b510e5609584d30b4218bc5d583950b011bde0a881a7171d0e563d487a5175a2b5c080896d22fe24dc8a4839a82570e5409545a99f422e3c827839b02a2052c3b3872f17f90e56269882307fa0d7c58f8331072a16a4318863522a116a61af83fd09a6208c2d481d10b5a46d47d08448872b0af415b83a3089a0744055412b89a604ac3188395103e16ac37a85430f863ecc779412b872a1e9c26986f5025516a69148b8e86eb207c37b8374872b1e9c88187a7072a0fac87b8a4a872b134c3d289910f4e1d9c5c7904f072a1e9c3d285a8872b0d8c83a9095179a0e5446f4d1b904616ac62281d3245d2ff6478807517fa346c46f8395218948c691d839aa42729348eac68d0e1d46263688bbe872b14dc24284af0729460e8c489e88e6b1cd491d5149926e43b68ea824aa1c314ec318879905e210dc7728686a1330ce405583a2a0df0bd414582950735414e8d880749fbf3b948334f6b952209cc137906701210b8e17191ae950b38fc215499182a210447118ee5150916a684190e11489134e4c880e50c86038471787a50f52134c1b5880d0b4a43b43fe459988061ff2269c6430b4a134a1b5c0971b6103964c880e50b32038432086451ed61e9c1b590c50b4a16a42028333066215f411282b700a215143da92309ed720841af85a91ed6022c7ef4f6b85d610149184f2f9236256c4c98a8c996f011c021858695eb025c04a8151011e0c9413a84ef20a5166607283fd13220d7c58f810112a20cc42cc86410afa454465b82bd07360e8c7d085c908e211a22ccc0e507fa0d7c4c88b1f020216945d68bab08da0062072c7a50f52373c072859920de460c74591488b5303ec1b2923919c116663d287a70f52264407280e10c8a19041b18599044a0cd407d91dd2425166620e915087430ba417ec22504c103963d287a70f52373c17e86f51322169457a85a900a20e843049099081e03947978487097614ac7b58a3f142a27042cc92409e5f2f4c5d2857d225d0e863d387a90f4a16945d68bab1b6225b48bf88f11e5e084215fc2bf0741486e3cd879105760bd257ac99115af16941b18ad715ea07645d591f09afb40e43e64af59afa2b5e1b181d921320d8c0ec8ad6905b035408a4545897612e4279854485fb0bf44168aaf8f521e9c90d482d8f4a20b457a89908ad72abc046856aa30701744f942fd9322169417e4d978ba6365c2e742fd8f4a20b43b389910f4e2bd48c1857f0b022eb4245810112da0064139822b07360bf41644af586c62bd2920c1bd0cd92b5e32086450af6022c56b42fd852a0bf284cc6410c8a42620ecc40f03b103960a985a901fe103c063839d02fe039291fc299042148f6207841101160cd291dc29d07d12d1e07d8b468b5316a407d836519c219044b68ea0a473023419a52378086011419a5231889a111c0bd81d49de30e2c35c499193223bc441087b30efa48c44c88ef10f661df41fe835f06660cc46d180ab171e0e8c711865317dd448e51b858b22462eda91aca4b242a2e9a778c9910f661df477887a70f4a420c51b8b7b0f4e28dc4c887b30efa0d7c58f80e7011148ce30a8cdaa46348b49184ef19022100c77887fd0ff6191c5ba835f1ae526463d48990a46343548e88c14a1c3290c50689d10da2438239ac07100de1cd2908d0d5186d30560458ccf1829477e7118274a15b11f48564245908e213c02581f904892136026884d08dd47560a583a2a3a319248a2c4170ff926463d387a51321424e16887749323264484989e513de179c7a850939ed63422819c0ed0ae93dae506903916dd20fe007883f118a21bc07685751d72120a676c33319da0ce24c8c7a51322373c7b59033197641343f35033a3aa283c8918b6e9ed7290450b8e8b14bd36c604a81510b9e174c2778c99095a0e847b584ce9323373c3d287b30efa1ef440690d51b62192400b801b003201047578991161e1bd42d88bd29b6320343de87fd20fe105c849477da066)))) (q (q (ReplayFast.packedGroup 6 0x128c0a980c68947327446f86cb08a2084c41a81f7047d0a4620a87650ff611ac20a87d505223dac25185c88fa316bc65b8a748b8f1d9420a87fb1062190c53090f508d6182451b86670a560a462e387d10faa2ec47ad4279852209e22e3ca8f0b8e2a627adcf9b1eb546be08989729d7f3afc22551958a721e52782d1b7218e3c127c1c2291f0543be87785d2a3231d848f9518b89361e528a4c6e1015d44be20c912ea2770d8402783a08de30ba43785103809e3bca751cea31005403620c900ca1df14742338d96a1db38c40d18802967b0dbc59e50e580e2132c04781549ed710548d84e8f9ed63a3a793cf2713f9430e20c8338a167139426f86669dc71ba4771507f940633044f750678dfa3ba2829ca450e76290a7adcf5b20a53fbe4f58fe3800627ba7efd13b07213f061ab83329f67205c2cc4fad90623c0a131c2ef0406098a70ace1513dd3cfe2198e1a8b93191c3248f3f082a0afc0a9839d0736172487282749f270bbc131829b0f293cfe00c827320fe0e6a793c9e9075e2942784c449227e11325d8cbb107393c1651f8a03142a326c4f744af8c86026424b8fe3095d3b4652b89d9177e285234cc69904193b263b28f651d471fe420588309d03420c8f18a489c93205476c4e2fa18e292270aca0316e22852054c6470c9202a24a2c94500352f1e0e28bc69b631d8c7dd4daf891212ca6b4cf6f099e365c0388e7c9a6b089c3624c9f837a26e264cc4192219264620c8fa6895f1efc2578991234d31ae055833897fb35a40474b418c8e192400d4b1b802e006c0204aa18c8e2c921cac6df07292a4611483630f832e1c62143598256119c269421184220d64324841702a247447178e49100a1db41ce83a317fa07c470a476d82a219de20b8652872b1d647c0435984220384548839508261f0433b801f02a61db4595839d0c8e3e4c60a88051f820d6411647c1882631041178fbf1ae61b0c3e087fa8cef2a8410880e10cee191c53a8c14952308440708811080638bc7d38647182916be00c907f0eca16ba53ac76501221224360476d81c208443b3801d02a62a4400b85d30ec613246088a748ecf10547b24677842203844a0867715ea3d9400d46778ec6124c3604395872a0842125c2310d8908b65fd8c9921dd0846125822d1e7e0842329c095192d0dc65b38018845b092c070822d0dbe20841088ca109a60dc4247865686e332841b8801916350dc63ae82eb16b631ac33b91ae845b084411681ab01c2194c04a80970eda327a116c7a501c21b94070821119422bd485985a91272134c12587a90ece464411683a307361e9c2e385c91f421cbc91f83711b5e09823b3c0e1042232845a0424b8422038412586df19421d9c5b38fad00311d9e070821104960a3c36f87a919421e9457a87671282005c65bc5a916551d9e36f8ca115ea007c00d87670eba16a449c881f0f4e1e4c71692309943148c29386c084971e941254c9f8dca16ba254ca2120ca15ba125c24b042203843d486530dca12a404a81ab0eda16ba254caf50032464413990ed0951194e07086e50ca52ed62e484688ecf195c7fc84d28ca72ed4125821101c21d9c64f80950ca616a457a8b2b1ff1327e070824b042242cc0a881ab192f477c1d14b1b8c6a2c6c00b8940976b038412582110c6a2d0657a84d3216616a45958ed092730aec15b86c28b530af416086c28497038410885271271084612580e1042216a436f881f0eb614ec09587990f220a5c77285ca83a7074c41185ab0976311402845a98b522a8637280e08b531e9407082110f6604ac2e585d50f4e43047c7421181c2084436f85a900422d9c00c87bb82a2365a2d4c24b01c2084436f836b12823f7c2d487bb064a220c2338f048f771b7c04a826f15ea0e6a2d4c0e104221b7c125836b0f7625047ef881f052a018c62744a983da07bc36185a9073508465a0824b01c21b940108d9702a20064116827323221e9c3d487a50ece2bd42d782bb07362a8414c882304220dc413084a90f852a860108bfb099e172c2e985f902a22a825a0c0e10dca03843b3836b1da12b5e69a8a4a86d7054c5a08a90849703841b586df176a2d9c125809715ad2ff664c85ce97f701c464b4bb581c20dac36f824b0eb604ac36085d30926471a125c36b0496038436f841115e929d6256860704ea060c784436b94ea03841b5822f17f929d612583fd04960dac3d287a90f4e29d40a98a91095a32647404b41a1862fea1b5c24b01c20dac20083ff21650dae07086e50f4a092c0708af50f520daa57ac4d3011a2a7c36145a9858e1db2125c24b01c21b7c5a085a895af1d6c47a45a981c21b7c2d48ad716ce410c00c4ad78f4a413c07086df12821eec2568af50912134a2d4c7a501c21b7c2d48b6700320544711839d074607c456b81830b9d2b5e70a83e88b531e9482780e10dbe25043dd85a908ce0c942e9875d02961b0c30382b709fa13d43ca4941808a011c36347bb8b96173c0a884d308ce011a2d4c7a5095a038436f86c70d821d745ba827502a21ea464c839e8497038412587a5209e16a44a084970afe0d7c19887a70f7608bc67b8c9f0d812506070824b0b521ea43d38941171e0544859919104e608b41cd83c70e9a08424a0c0e10f4a16a48278ad68b53038412587a5209e25042d487a714ea2ed45fec6e5187d) (q (ReplayFast.packedGroup 6 0x197c89b8d1094eb2efc710871b194524163d584150ace16bc04a809914ce331c482873916ea0b045958a430d6211ec6b983390746040c83a812302421bf42a24905815247ca478c761152921065ba860386720cc41ab860302051b2e39d8bc9215a15a45cd87a304d6464a323cd0b2001190e7478f6b151d16be0548fb0872b007c36580af88ce1efa054c6470c9202bc5a08017003202a40708395004616bc61b8905170916be3d280a98c92191c0578b41002e38640548c37182a3db47a689352406363c6e640a9815e191c32480a911c6309400c8b41002e22c445480371c32333c04586431252182460a8f6d0f5a37342d78841126916be17f858b1d9a0d041d38d291cb60c645e28d6b019e11fc60d80ed07da21ac74685ae8fe337345688dc0815302bc054429b802e0064023808b15664312054c6490c8e333c05487f10fee3de2116c03b1835083e2f38547187a2edc6b58bc5112e199c3348505150102be10780af01c2204476c40af841e190c11680af0efa0a6c2e3c4a7208102be116864314c2083c20586090b8e286c53a8e390ec2205417580af144a1e4c3cc87150a5623c253ac6430b8e28845d887ab1439171e10790e30b8d05ee223844d1f420f5414e817b07cd23c63e5866d074a33aa2e3c643045a2984107840b083e0a8430485c711e2258c51d916714ae29343468a7514ce1b4c4ea8a7f8a8e2af45db87cd01920e94188902d14d129d62a38c3d176e22445e28a810cd123c641c86cf0fa228e241cc6f117891f467338a508de3039c3e88e67107229422e3c609041e2f14073880b081619243238f788537202c20583cb07360b043fd422d8c86083c7248edb045a0a465d88a20845b083c76d8e490b8e4102107c2910ec2083c070922b0dbe3cca107c2910c8608b410790b91241083e1078643045a1df453086090de20a6c478469f8f5e477214dc29b1c662f14895847d08fe2ba401f854705421a343d180b70d3e29d42f38e750cd21f348598a7f187a2edc540c187020e237253fc5e71d96428442d83bb109d29d605b80e70542280c182841913520ccc075835713811a7e50589f9147e1a7c743830500ce17bc64248f18de2083c11685470feb38cc346907f0f6e0f32378d0b9052113c64f98cc113bd0f364f28cc113f10b2617f87ab16a508b61488aa9045a28f45098a5b1d163e22116c2911552190c1168a0722d228945b7827993c21ebc50e422d85222aa4321820f14c2182411687af054235ac5248a4308fe283451b903900ce39d43e690a121660eec797422d8c120a443b8864314c2083c554854705422ba46b58bc5112e44ac13c822d0bce39d4333866921661414299818714fd08b63218291155218245308d6b178a039c23d8a490c8e1054897822d0672024415e8473176a0e8a13cc547147227945058a3f08fa29ec55e80650e3e1c7418183011501083e1488761041e1b5c796420f8c860a44304820f0f5a45245b38a7504f2298411886c908f60a6e6b5892084f31d8420a815316560e7415a83cd0a7e1e5403184f11df9083e148864722922d9c53a801f045a083c118841916a1083e5b3876105d2089c251820f04ba129420c86f104f21e52107c76111e2083c164829b0fea1e4a116c01f082a054c71c822d057d117e1d38e5a85230a4407087650dca3cb2148c45f1f0e0a4222fc2910f5e117a5d8d169170a2892142c5470ae6039c150841906660ce4806833b06ae084c11d912d141e26ec4e98ecb0fae06f407582d7047e17946198f13050a265222fc643143a291422f8a670c122f140738c991485117e5d8829108be2804509913314792ec6148845f0c86171c3d689208b8f18242e3445f8eca10543fd87ad10610a4614889ed1426295452391871f190a46321829114c218242e4845f144228444f58a4d1ad62ec451d892313360a841818301135242843d591669763190c34690650f4516be6888a8b1ca6199a22fc643052229842d7845f143e286c4fa89e1140e2a66346909088bf0a442d786090a8e44e422f8a690d9e247c4af8a0f238627f41d38d2905fe24f43d186930d2a0c6454c8bc488bf16bc14886430a8e44e43048a6115d235ac5e2889701ce117c70b89e917622c0222fc609178a039c22f8c9984762ec610990c288bf151c50791c313fa0e9c69482ff198224f418c845f0d2a2a660678ccc8b5f182432182910b9216bc3679183153116be20a8643052218245d88e1713d2278458085af17892ec63048643052217245d88a07230e1eac5124bb18c860a443048bb10b9120e641c823a976318245e280e7082a192432387ab10623de254cc7ab14a11f4607388392259172653385c913ce331c8fe45c9882a291450e8a43178a08ec2d7c0e710710a463b282910b92291a148c2910eca190c2d785c984622f9a2d7ca450c1244ac3b28a370b5e27842e3cbc501ce32622d7c2a11dc632b448d895b143a27ec50689d11d9a34ac66f8e6b19461cfc71042918eca10543fd88310f56291c20a86490c8e0a4436687d085232914304864314c244ac20a87650ff620c42e38291146d128e3748d348523182432184150eca192432382910b5e29d459582bd0d8a11ec6b58a1c8523182432185e90bca1d943748291195a287459a8547178615bc4ad89e713a242142b080e708f61f9412280c9019e) (ReplayFast.packedGroup 6 0x1eb44ac84131602084c6b9833901ce47fc1b08121024612ec25a86990df90c1613c868d015202bc2a382c9060a1eb47958033083633047b64305907e38a2164cfbb082600cc3b54279815e02a449e82c8828b0b445308145060a286c5038a1f13ea2a6413c430585a202a40a2829f14c202bc2da82c90d9e14a428083850a8e23c4574888d130627cc346873b215a1e8c18383051076003c41a88cb11762e6c8d1826722be44042f2884e911b29841688145059202a4057829f0a521eb42da85010a8e1b3c4788ae90d1a1cec11d88d5215a0e0444689dc87031e8c18383051bce0e02446c5471f4a1df63d589fa87030c1c1828837001e22344668b9b04d20e043be43858d9e245c4ab89f91536282c2a3868d0f460c1c182823b215a20dc007888d119a2e6c1348381070a1df6672821a8a531dc43b5880308363eac8058f6d002e2c6c02385471f4a37342a2923706ae16ca164c54713fa0b243d689e8828b1dc416880af01523eec20987390ed6149428d87ad028a278450d8a07143e1b3c58082131ae60ce4073806d136604840918b411439051605481450f561df20a2ca6105a202bc209877101523eec3d68d1316561ce4367876b0a0214841bc85b50476084c19c80e7166a2b7468b86cf0d1a1ad437890ad11aa467429487192402213c4398144968312ec34c84b495bb42842ea905692b31eac5334145a33a051405f493d949a201c8e88a9711c51bc616a8dea8a53235457487750ee6394c4be42d181522ffc0548c0b14c21bc41688a3b144229544ff90650f5a14a241fc41b1f56402c84645299422248c4b186a90a5227ac1a082ff1a5239fc72d86930d2a0c64067883e85a3357c1688d3e872b3c54114837b20122a8a168c7ab05a10dee114901485a302bc05482d1069a0d041a5837b08361eb465689591b990dee19d88030ec645441bd8fd3066603dc4d5437b995a0e544d642d18de202a453080af05a243144fd837b12792a0607b8fc0927b24f43d689e6927b0bfc1d38cd91b520e544e8437b883606141bd4395845240221bdca7f10061ce451b893d1fa60e5450e88d507da2ba44e88e211bda0dec2968ca31cfe3b2c3498a8094ff00fc01d8013129d24f650e83ed0a8e2ba44c989e705fe0e9c49e8cc106321a4c34a80cf107620dc42f886b01da3ae2168c6f101521d8c40183eb13f61eb41684a75860a4062168ca61146e2874280854715d2225c16889e692b308a480342d1a31e0bfc1d38d2b16e246ac660831901620b44349869514e50dee16b86d507d60fb41bd8803085e1ce40dd8a7491e300fc01d88419dee253a378c0a9015e3eec20987630c87410c60a45af948a0e564ac89d0850b1d8c60a40af815e16bc07040af815e28f41428a5b072a129c233ce6714a90e5614280a908321ff4401876110610a16054828508162102142c0af0c86280405488f1050a288c04a8099142647cc20c876516ea0a7c7b487bf14fe342c4418467156e03ec4df84b700a23f1c49e89ec84d7165c4fc40af8152464405480990de20a141358395012a3b24751829f1f5a32fc5ba900f1ed21efc44180af14ff02646b4912f012102be69080af096e2e0c02848a393f2280c73389fe872b4644148426b815223c43788095013202a453f83951e06202c56e91f308322dd47b487bf1a16220c1358a4d0d1a1eac52691f30e72106453386b108f62adc07380fb23fe3f1c833426b8132025405486f114fe10648f98b751ed21efc4418d0b097e1ce456e83951e06202c14f828505422cac34686cf0d661ac446a847b156e039c6b480fb08a212dc02882351f8e2e844b487130e3609ac10d888d1126216444288a3113a07ec24085050a1e1de416c8b9113ca240c688866696571eac5214add8b1243ac2c08ab3890e35a21caca7f0de2025404c80a91eca1d9416183951ad2123c55b4a7f8de20a1404a80990152298450d8a2113ea3ec450f86cf0476084c20c8bff140e2a6430189e08de302a48c88643082a0a1404a809901520a4462687fd16ea0b0479f88308c87105405487fd0faa190a142c0a9050a1bc48c890408de302a48c880a9050a16bc37885670fa20a8404c91f30e7232fc30986cb0a8e20e63468e670e2e2af40018add13f1184e52b89a3125625ac51f86cf1072184c8568a808de31bc405491908de30a142b385af14c2446437887d10d9e1b4c52b916713aa2acc53f8a1095670a142d791190de21f443678a5722ce2aa65b78a958f5e27aa547ca390d9e28ea378c2850b5e10542b38a6105421f4454a88ed0fa22ba42a383790de2266c52b9167157a1f345db87c91ca20c4438e8f908de3151c34688910e7642b437848ed947e28ec38b8a9b151e47541d288ec952b0a140548415083e3f22378c547112e2ba446a8a810de215ca547ca3f000628ea3e8ca390fa22932482ca451cce2922142c7ab05091b2e36589fe850b02a4478828501521df2420c80b0ff91df65ff8a0c8d97025404c86cb23f10a163d582848d9747cc20c8840850b159c2d78905050a27fc30bc7ad23f1172619891f506710a162a3856714c216bc482877d14ce331c2da8a431122225c57482a10e76235451b85c90c2e107c14245c98ace2984533873b11aa151c6638891112e2ba415085c90c2f185c42288cd0d9627ea540c617108a29c445d91a3217a))) (q (ReplayFast.packedGroup 6 0x35cc1d2833b05220b244cd8a11124626f41288a450e3a1c7c03387af10a627ac1bb8887053d0b260548813101202fc31984191eca47cc39c827705210a7e72d80d51d590a46054863314ae294434686cf0d6211ec64340fda192277205fc0a91012205c40980fd017e0a44835829f015218cc365429f8e2e475c8988002852302a431991f3058a106404a80990c0502fe054863323e60b141608739083203f44048817102602548278e1b06720e8c2e483a501ce04e40a5909507d209ec05f8a4f14b6295450989d70e2e462205fc291017e288450f89cb0d9e29aa05fc58d0a8e15d401f8b351fde460c05f847d04ee2af43e6806513360c0471a4291934628944958a51142a295c3c289ef13b21a3436786b1017e11fc23e82d11786445c6724251815218cc3e582510f9109de0548633170a000c128c5d5074a3a3a0a2c7731cae37c207ec0a90c663ec2066c1c523b102be3248c26815303343d380af0152309c0a287f301fa033440680af042203840548cf71a42025c1288d691e82365a128c6e509122a447ba4145815e02a46b640af828a033410880e1015e02a4592801b003207ca0a2c145019a038405787f30dca23d20f9c0171b2e1efc00b90e5099d051606680e1015e02a44018763002e006c00c86e5128103f605480cd100a1ff420d80fd019a03840548805164a02bc0458aac81fb033405488050ffa0384608841b154503360668a3d01fa296c2f381f31402399c52a84a715f2284a07ec0cd03e6280451e8145015203f47b98c4d0ff20fac4058a1309162adc07d89bf1936466a07ec0cd028a02bc0548dbd0c263134019876b02023f5c55b8c4101fa34720f9c0cd147a051405780a91f7607cc52d83050ebe119a0f9c4130ffa3eec3b68fbb1b7a0b240aacfd71fe503360a280af01520c1c14880cd1ee631347de829b053e05542458ab71ee23fd407d832f0992145426691a704a207cc13b828b06571ca43ca42518d4a07fc7744155819a02a40a283071ee6313420482911f7a0a6c14f83eb012e02bc67b848b156e3dc47fa80fb0656132428a84b700a205542e785d5095a0f94303873703021e5412883271e090556028813920e23b140aa8e2d0f2a094419391dd1c290a6e04b8497095e13247b840cd85220c1c0a280a908263eec82787fd1c0a1d7c29085250a3620c42e585d3156e15fc2ea81390296039c07d85890c0e135427c829b0f5e29dc0ee80cd12c6248c4de89eb01aa157c6a387d2819b07740548fbb0e721f4434c80cd007e399c49589c113de2f6c06a80bf0fa7152c661856485373eec39c90670536084c5c14699970a28fa321c6d70d810a463d58307028a02a454b864317fe1f4c78186990a3a2adc07380fb0f5a279c1488a368fa702a418384131f761ff43b6c5210d331f4c2e54643860e051470284970ec63d8c55b461788d61592066c6cf0d621adc3ce868f0d2200f42ae855f005a378466180cd1a8e26b22e3c59b0b2e26da183c0a9015e05141b583050c2631343fe8307053e1dac3bf8101156e16042e38487093a365c353814f240e0ce22e3c145015202bc1b58101156e11ec30987fd189a0c1c3b588150b8e1ce41828cc7090e365c0a780472006155c3588e32860f02a40a280af06d6184c2e38c4d060e3fdc7eb8b2f1d522322309c1a7034643bc55b45c7815202bc0a2836b189a00cc3b58ff71fae2adc6208f691ff10dae00b8bac860b051405780a906d62eb40a8876d0042365a148ca0d00da26e2133c14303c20e420dfc0b9227a3baa0a2c1bf060a05142e341bf860a051405780a9037e10245ab8803102a1ce43b585210522099c3e8861701522d5c40a88a30a8e102440187390c2620e43d791f88c2702a45ab88150812200c39c8a5705a2184c36782130e9e2d944ec46178536084c7b7833884cf0c140df80a916ae205420488031c620514827826704261ce414d87d10152200c2a382130e7223b416885e71cb22af43e687c906221ebc7b042d19606295a14dccc714ce1acc3e8426788123a946b941bf860a051405780a90c2e06fc5ab8fbd0ec60b441338a3b13fe363c4f587af1209099e0a280af060a02a45ab86171f7a1d8c16881bf0c86179c14d90a50c2e3ef43b1840904cd190e05780a916ae0b4432187af146d190e38b89f91c8e2792168c2d118290a6e00d829a837f02a41828617083e051453080af0b6a289451f840916ae3ef43b18c37030a0b4450181bf13de099e1a98fd315020cc42d980510d761afc2a241bf92d624ac4d18a49037e0d1c1a289c1072a27620dfc2ff0a8e39fc3498695037e46742f28267019e158418c83ab1a750b46204815105a2325c117843284cf20d441d884f10ee099c1d58143072106fe8ce8d47177a20d443d8f11037d185e3ac88150ff10e160a88417171d0c1e40187fd0eb220c2182c145060a24842a38385060a0c1c0a2869f0fe914a63d789ee870b05141838a25060a151c3fa87af14910c1e0a280af01520c1c3ac80a91006106c5a7430790622c943fe900b08360a6a182c145015e02a47dd84130ffa20c43af864285a3054420b839c850b37c43b94279a3a20a120a2c0a917fe357c05780a9028a09e45108033152e2bb213cc2d1028a0c1413c80a9152e05144ff82d10c2d09e60a280a905a20c1454b827914c23eec39c85250a36) (q (ReplayFast.packedGroup 6 0x744530820681670164059429f94c228dc06083e50abd03062a485471431010e07b811906de013c060829f05fa333c24280f300850bf61b7804f05f9030608c836f009e037406f8117095203041cb84b9090a333c17ec2e705f912a60108042872f030423883d500ea0bb41cb40f182320dbc02786e9044e03c4667848d0976146c41e40f18dd20dbc0278f37023203c40d381c5011e31d424480df097612e4279846787aa47bc03a4227844e0b9c13043d9891a0e2629a84b684a728bc51d802f1441081e5158a37005e287208cc20706de16c42d681190b4e047c02787af07b2119c4058389064e0164204844504a612a470690c08953296c5128a3f1466129e2eb82798c1609e2233c40908910e2640a838887b3081c02c85a70b5a162407383a507b2117c5128a3f005e28ca22fce0d0f99081e1b781190f5e169c2d680e7040e0c9c1d283d9146e00540444207840e169c2d680e7143a28dc1cc8a4a87cb38342eb8a32872f0984197844486d7026404a82e704c20234222429f86de013c63a84bb0972072c279829b87aa405c03a4291948e3bdc50e404380860a160fe822104bd032e1a3830301960c6a13cc58d185e406c333846b117109de28d85270d1107ce20f830b22b9053e4fb8e4713c502a62c68a0680b301640548633101e03845508277042207ca05fc01b241d02be667808b0fe10166054863300b202fc057839714a902be02c80af017e1dc413c8a5b1542053a13ccaa1015218cc2ad40bf80b202a44098a551012296c05f814f829e293a136c89b04d9053e39d868d0e2e053a05fc0590152202452d881314aa1c5c40b8a13015e18cc3b1880308260a7a057c059017e36f405780590152205c509880914b6204c52a871705220a7a02cc0a90c6643a414280a90c66016414d82790ff243541b585d522ad0dae290917701510a6e05f8059050a07ce05486330ffa02bc8058fab03e50a1602c80a90c6603f2128c71d0e3e214a0a7c0a90c66417207ec4130ff9016602c80bf01fa094405488130c66053c876836b0b3e47b20a7c251015218cc14d836b0c2606840a78ab718823fe207ec05904a202a405f863302a20f941b54059850a02a440b881304f203f44fa8a0700b2288207ec279050a03f422f446193920d3c4d8445f8152205c4098a110e2e27cc3e590c90f5e284438b91e281fb09e414280a9102602fc07e89ff0752117c1a089eb0f5e421a22fc0a9102616344ff83a920ca248c4b1899b0f8a196c3f185b50f96420c38e871f00ce213c46c845f0a02129c2308a4d0d1a2af423e8a7488c302a4409892312c6266c4ff87630f5e0dec4f5846113a9117e1d490651246258c4cd80a90c6620fc401876b08be275454a846185fe330418c80cf181d117e1ca8fd3137a42744f540fd84f20a1405488170e2e1f2c1d483b901fa0e163d789fa87031c844534285870a0a4428080a9102e204c13c865b07021634142438184f20e1414885010152205c409865b07020a164878a1f23ee281c51086cf0e2e0a121c0c279070a0a4428080a9102e204c2da83811422283c4c1890b0e2e1a34367873b0d6211f45c2800312d247542f885ef098e09f466e4381870a02a4409845f149a1a3449189631336196c13c8817052214042a38097017e18cc3f185b51cfe019c1c0851f0d36077423085ef1f761ce4233871f10a6213c45b88d9094e11f478f44a7895215d40ca862c88cf1f2c90983a504ca386a1c0c5d5070111863e28aa92181117e13c8717052214041c285b500be1f2c1d283bd166a2e142f7845f0e721fcc1cd826508c1117e05486331f750e1614880a90c6636c21c0c7c5170a1f243e68a1121060ee454a43079be22fb2148c0bf182a02a4319838484f302fc0548633052209e463d87f90c260dac2098f7284f302fc1488279060e02a431990e9015e48441c04307815218cc55091e50ff109e618380bf015218cc13c855b1c861eac8624279860e02a472a80bf0c662a8413c88d6860f02a431987fd0bee3d2213cc0a91caa02fc13c4291817e02a440988171012295c1838a510e760a441c043e5815218cc2098fbb0a42149487391548703295c528873b0d9e1a344b5892b134628542da8a250a8e1ac423f847d0d660f941c08a0287cb295c528873b0d1a1b3c3598213144a1e14358847d0a8e25ac49589a3015218cc2098fbb1ae6413c3b58e310672146c2e4810313de0d842d6811d13b23b443418def0e322a0a183c0a90c660c1c4a480a91012280c4098a57102e28541f287390fe6117c17f89ef1fa6276436a8bbf0f5e420a22fca2514ae292422f89d906961b544b5892b134639fc3498695177e37b438c84670a51117e1ca8fd31382117c4f74467874e349c91043e594ae285452480a90c66200c1f58a0306f6276466c8528860f02fc05488090c66104c7dd8763208630da05fc0a90c6602fc182c4190ff90b268688c7a84ef1d943fc40bf8152204c40b8809017e296c52a8a130e2e09dc14fcf17140109de0548809017e296c409827714a9094605486330b9e43bc33c857e817f02fc0548809102e204c04a86331d6210648f98f650e720b147b482510f7e12fc148829f13fe28444de8a4507521ebc8e689ea853f0a4474087af0d3a460a128c419017e02a431991f3058a0b0439c8f651d62202440b88131c36) (ReplayFast.packedGroup 6 0x36f46e68065004637041a2801b0032005c45880371186418401885b90fd2042c3f54699808223a420f8abb0036006400b83eb225119260208abb11d1184e3cf8301060620ec4d0885f0eae1aca232c3fd067102be0118dc10aa236f4667808b069602bc49a40418036006400b88df0032006c00b80410f562452020c059131a177423280190036005c02c898d00823a4c74881690bba1f2414488a9116215242ae84e7109e21cc42988b706f215ae738845508dd119600d80170032230c6678bf308ca2cbc6e640af867615aa011c02311d201644c685490aa236f432485c9126a08d400d8019002e00dc667808b182a230c0578ad106823abc1d387a315fe0c647468613019e20cc471467989d2213c14388f68caf0d046784649999e022c5634023999e022c5638019002e006c3248bd900451926667808b158e192400c801b002e011c04586e30ca3301c36246499576238a323cd4111ba19a2319c5430df212ea2e4cccf0116172475488e88c27006400d8017008e022c36386dd11bd172600c801b002e011c0458ec711c6006c00c80170b922aea301c2f30df21cc22e4c3eb1d4d163e3ec83388ab716942ad456b88120cda2adc019212d05e62d586028083156c2c480190036005c0208ccf0b9224a42c788e50c2615ac0bc46138ab61724494858f06ca2392301c6f51c4d172600d8589002e00645d2455b8032005c00d8589174a42d46de45518f4e43122a2c5511b2114fe2f38a5e8a6b15f40d484d28a53169424786e50afe328426981a90b05147e069855e89e70e9474944b995ca361c07c8fdc896b1e841a38318895f3c5424a82290dba30fc1bd8f69128231047b391f0895b149425d44a9904616ac62244998a3225b2238c98b00b2269a06cc5491d261f242ae828902d2139c427884300c2219c45d849901b20c446c884708933002c23744719a8e119e0e5883487cb292c02c8a2a872f3e146674389943628942ec8a188647151c50d42fd9a7a016406042e78a82486a14fc5dd14290a4649c8b5a84c718e43404227844a2e0a10fc4530901080e7068a330bae28fa0f6ccf5066a0ccc31d86370119072e18086950f4505663738a90825704ac267412d8352081a08cc845118a151c5e1856f1836002c24140f19a7a1582072c83d1e2a101c54f4045891211cc25b404380862c843d680e50b62169c0e585ad0b12010c1b7804f01e203243d7829b18ba06bc0e28045025a046417980c7149207b458f815883db14fc00f81ed0c1233dc25b8499238214948f3879483db28dc81c866882331ebc52487af01ca16b42d3811900b2287451b9235148504661b780f101921ebc07285ad008616242d38c5d035e046451b404580860dbc07880c918ba06bc3d780e50b62169c2d68589008a04b60598a370232289451985d7162d04667068cc50cd10116021836f01e2032462e81c503960a6c02787af023207f4022826105ce237c092c471025a006a022c04306de03c40648c5d038a072c14d804f008a11c4092808d025b12141c4412580862b6208cc04306de3174193844116fd03c607285a70b5a16c42c480f108f61ebc14f8059143a28dc2a3855f1ad6179c82640f18f5e039408c812501ba072c2d385ad0b621624021836f009e080c10f826116fe07b4597832301e2209c5d14119839604b408c80e50b4e16b42d8836f009e1ebc14d82030a6a426c25b41cb80860dbc06f81cb18b904b63d78043009e0dbc0e2812d01ca169c2d685b10b12080c10f8b7f0646101c5e3421f84060b2c179829f14ce016450e8a370a8e448c2b0846b0abe12dc8b385e70a56485c3bc4119808604644ba8016840702cc14f4119809e0dbc07285b10232080c059821f01162aac862421f8086013c1b7812d05ce0dac1918b7e840703942d385ad0b620bf2078c36f009e098c07880748233013c1b7821f01ca169c2d685b1024a1ebc14d829f0b5a169c10385b1009e02cc078864711be11c476185ca81e30dbc02782f30a7e2df425b847100890396021836f009e04cc5aa80f1167a032406e81c50f5a0a44101821f072e046411383e500b203940598466844f04641018043167a0714027836f0dd21ebc113801b17a50f961f284679de612e42a284f304c601d21f2c6f30df60a7a08cc043167a013c1b7813301ba080c0e2821f0232011a1cbc585090e3d12101c29100862d0c1f28291009e010c0788b55072e016407280b304060bb403a8535099212f427c85ca84070f94021804f16aa0dbc099805901ca02cc06e80f104c22dfc0f680450406121480f807487cb03c402786e9091a12ec29a807504060bb45bf43978616373c3d68043009e0dbc09980c916aa0bf63d7829e8523010c027836f026603245aa8291194e148c28c86f30dd21bec05984b508d6291c51b85970ac215245154291809e0dbc0218b3d038a087c5aa820702320a4210fc1fd043e0062148c04f06de010c09980dd008a3082103c65100b2195a08cc9750035010e07d8042822f192c2bf40f186de037c0e58c74808703c402186fb01661bcc1b780f7040e032406f81170f5a0bf4148811908d6291c50e858d01821582148c5370a7a333c20284668233013c08c80430df61bcc07384b508f60a4217ec207019203c402186fb01661bcc14f420781e2010c37d80b30de60464073836f18ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33d2085cd270215031602c80c48ca706948764153867e22e20a6c653011f053404740ff81fe023a06dc0db011d037606e808e81c7054c047401f803e038a0abc01f02ad007600e8156820700740814bb1936a3a4c4e04bad8bba27325d2c29f14112e8e367823a974307fc379825a8e8b175c3a244df8a92176c26f855c94df013c5374b8f946628fc3058a2497070324073813296cf28fc50a81bd13812d6e29f8a4092a325445e6808e96ab151c2c6856e969f151c2c68b10968b17bc1dc919910b62b2443d867903812d0e1a38a7b18a622e25a0c4731b5d2ca60e88b289657167c5a24b218f422c6e2cb855e962f0ff473183cb1d3a111c365828b09fb2f3413a429789fa1124223817d052e01d2546c5670cb6182c5469046841f1644232820e82cb05940b681ee83db03ec0f64a8d80b228ba09ec13d15192c0e7498a2e8b630d942d84aff880611222d8c5b11b492bb60d58af495d728e43a58a4095bb1f4c362415982b20382568c2290d89105e24a86c087a7105c00b40c5882603f43fd85271c621dac7bc82c11c360e8c1e980c502ad2b1e3918e36956f192c7a34aad82920e8a3a6c2230e992aae4fb89af1a0a2772554cfd11f292a56721804715292576199833112ba0074119467b8cf60f6a551c5ff15a52a866168016953f06a47da4a9d812e02543b74a999c862a548f58046818f031c0474a959c72237c0194a918ff606ac3fc4a83802e081c3b08a9c94eb1034225417782ee0e72535ca0505fe27c24b6c811177125664bf8947010d25163fe840d002d12660e88825089d10c661080fb18c235d217bd1eb11ed03ce17b89c5068e26ac656833b086203cc4e68499138e01742048dbb0812273c2b38dc713b224a45ff449985ee273c65683fd067627141a389ab19c2272c2c880f3139a3edc106c0e7005d03ce17b89c5068e26ac656833b00b201744e383fd01e60bdc4e7805913b632b44e2805d138e0ff419d8347135633844e58615086225644b68fe90736052c0a88a751506442c53582f104e2005c3e98ebd128a083424c8794950701644ed8a77960e274a53ac72713a129ae8858331045e09d24b6c2f7139e0164656805d138e0e941e5801513b1256665682f7138a016402e89c707fa10c44ac89d906760d1c4d58ce11396276c4e7893f1eed256640d902288630bdc4e789c5068e26ac656833b0862256467089cb00b2276c5d489d492b327142188ce1139e27344e5860b0b222714218895913b229ac02e89c7079625b2535c80b17fe31844c6c8e30ff525b647c86d91dce03ce079833292b3176433487cd17e606bc1d286d9138d0bde4e28cad06760d1c17b881d13b220944ea881713b601fc4e384311356074436c83a5000524e615e8c968db3111436c83e79f720cc217bc9ab03a227141f38431089a11241658431052a0bdc72f89390ff6276a49cc43113aa01fc4e383cb221627644e986cf0e862fda218c40907fa276c03f89c687cf26ac0e8893d07b624d449c80170a760f9c07d89cb086201cc03782f10c0a113c226805900c60fac4ed8c071bed10c61ed89d91dca273421884f3089125063af8fba88630fac2048b0913b50f6e1ed8c3487cf26ac0e8893d0baa27144ec83e708920ff45f989c687cf26ac0e889351272005c29d893d00c60f9c1f584090862276c603907887cf060c4d581d107ce113249cc9ab127a074420380f712721124226818307cf0a547db83e6927b16b488843db87b63d0a49cc1d1080e1cdc2ff85411e7a1a1a49ac2eb204923de5ab869711ed24a674c875f025a0cca490c1d1122b16b43454905903a1f8247bc63d002d23b630b84b691d3278465a861500b227c2472c29305e9237e31e88de91c7149c10348df8c7e005a46ec5230352005a3e0c2290dc61f0246bc2290dc60d545c38fd291970d847fd48c3803a2ecc6448ece91730ee447b48b186b62c7a20ec09701321072326c64d002d22a63ab83f70fd1229e41291da8047103420580229147125429ac57f0c6e160c29a857e9137066c341488d8b3626f241fc5c7219a20fc2c485830afe18240d488670c6e18e400b88750e72291c2cd87e71385171e2e3910490cf1b6c65084d2907f123c86648398f92297a419c5dd143120362008016812706ac61140918dc60bcc12d408f811e024c0488016900b3e84200844a8feb07442d68b3c8fe7177451a47f18bba28c23e9c75d0eb6005a3e8cb630b0d1efe1ae87d906651db61148fd306aa3ea239bc81d15a61122394c48d18bd13862708bec8df71124226885d227d1bde40b8ed88d970a2c17b46c986ae3382352c8130c721ffa319c5ad009e18ca34eca1700b2282234dc41908363e0c00b41d7809e33d407d8bd7033e075a34cc37b095e08a478a8a9f034e0cd2232c7e705661faa164c36f15d507be2c88668808f106c00b401b83de316a00cc6390591005e862846511c6006c00b8019008e1b6c37b40bf817e23a400c801b002e011c23288e301161b2205fc0170116006400d8ccf08ca02fc47146498e3e0efc3e545b98bde154638e87c8817f011c2c787390e7a1b1437080be88cb333c0458ac70c9100de859855c8047006c00b80190046119446140238aa2008c6e080170036006401b89150f5a373402088e90062192201bc04111d21a6401b8465999e022c23240378aa2) (ReplayFast.packedGroup 6 0xd4c1fe8b1f14fa22be45781a1003922be8a581a102ad1d560e48a748dfb3d2c37dd0f111bd043608687551d110e165c3833084ab38fc0e141ed8dba02ca0edc5a314d9004600881ed03b627f20f6cc15002207b44e386f313f507ce31283f50fd507b600881ed0dd627ea0f6c0110dde08d418586a9016627dc37e87ab1565004660a8c1106161bbc3e287b103e609544fe81ed0cb61bec58689f5070a27cc4128a050f8a22bc00887ea915f09544fe81ed13ea07cc37d8a050f8a196c5868b43070a367c3148959115e0fec55d43858dde28041a0838496871d5c3f4801107e620944f94b0d940a27d43778a01120e25fc4a389ff0d9e1d0c6cf8be90c5239bc03283811e391bee0f9805913ee27ec3d787ab0df62ace5018aab8bba429247bc817044e23da37dc813155507b60f681f283ff074441282c883db27ec2cf81ff03da26bc3778a010f5e1eac4ee8a030b36035474889f7239e18bc586848b156507b61ae81ec83ff167c12a89fd0df62f1c0ff89fe84570d840f641ff84aa27f437d8a0513e63bd42cf825513fa1bec50286ef14022eac2bf858119ea11ec2438101135e03fc7b6822b13121b4c4fd89c70f5e1eac0ff82e913ba280c12e84a116852f1e50286ef13e627f450086cf0e861f9c304857f19ea11ec4d789fb0d621ebc3d5879f13ba266450146fb8dde280437d81f30c7215fc2c0847b1c8a204c81589fe8df7167c0f9425584aa07cc339c48f178d095660889f504aa27cc3398a0500b227dc2ee8b6f182919ce4f981f30dde28046118bd5169e306c33980670cb6241c4bf894707e600d41dd89fb0f961f343d78b4513b919ce483897f128e33c460a425583e61f144fa867304aa281437d8543104a19fc00881c90fd6182434446fb8dde28040f989f518ba271c12a8a05169e196c483897f128e27fc1c086d5182a01947378061109e234c2988cd510b618a45e281930fd5095640b82548cff150c41282910fa623d2339c1f313ea16242d6906318b631743be8a03135e1bec3d789dd01aa157c2ee89f700b228143f2846b0baa014461283eb002219cc33f85cf096e02ac620910d185930963f487eb0e72182479686c30d823e742e7822f18491bee4fa877d14061bbc50089af083e241c4bf87b106161bec72c80d30f921f345ea8f908df727d43778a010baa17744fb86fb15b2039c05591428df70164502835303e60fac7f08b87065e1fa431886fa98bb08a478d835b170d316e0f985ad135e30443778a0113e627ec3d789dd0fca11ac5a14c4d8bba431a622c1a702052c2e3138b0a987f17748ae4c3b83a20d742264c3790122a624c8c6f9185109564c888df164a09543fe4b3b84520ce2289c513054e216a1ebcc21117208945b1419b85e620542048b2f18662cec0cd83d6986710241ad84468b930bcc2a186f90c061e6c392872d15e62d8445381cf0a4e348c22582c70b9130be3e98d868a3f17c428f46fb8df61ce40f9910d188230b40ed86c0985b12347b681c9035a3096244911c8df71ce420284071eda309437d83291ced30961978e731edd1bee20284071eda0164502873903e60cd437d873d13fe209486786bd21c11bee7b68059140a1ce428e873d18be27fa0edc6db13f5004600886271acd004637d8a0303b6107c4bf8947115a00444fd87af00ca277237dc6ef1402064c3148bc480230fac3778a0103b607cc23282ab0566182430f89f7184a0cec4fd87af23920744224844d0df60a540084c2588ca187c4fb860913f61ebc4ee86ef1402280c5ea8547120e25fc4a38c2510a630b42ea85cb097e1c443e381cb0e261e7c3498e07063130b62c685470f9a157c6a383110396151441d4bd58bde2f5485e4c258c9227720edc6ef140207cc32d890712fe251c4f981db140a308c4fd87ab0f5e280c4ee83b90f962dbc2f88b4f184a195a613c0670b72213c01a8db70fd10e161c289dd0f562814483897f128e280c5b7865714f6019c6cf8c2598360fcc5a24c238682305260dc3f518750c163a483f30fd1076e3778a0103b6026404a8419060a3de4304891981ce2f120edc6ef140227cc55589ff00b227dc0f9890712fe251c46f87fd0ff20fac20d8f6d0a02146c60d85d50d0e1a040d785ad03b626bc0ad834d0bb610b448c897c9837455c6084aab83e647ac46f87fd0ff2106c3af8f6c83e707cc25ac6ef1401119e304857d21a61f9a22cc61b1c7e19a20f9cc1113f211640f98467070a04142cb85e70f661f144ee87b1239203542af87a1155615943e48bdf016611ac629446783e6165c2f387b30f8a1db44ee87b101aa1b742af8c1b22b612d20f9cc150bce1ecc3e2830b0f6207cc4f984670f7f1b7460d44678b2e26bc2f381f313e6119c50289471eee27d407d914f0f7d306e0728f1a88b3271c22c83451829116660884591829036606c8e90982b0e144ee445993f2165c3e289c70bce25fc4a381f313e611643d0854920c6469463c89f7182a26bc06a8bdf0aca139c4d24c1580b228141ae8c6101f61efc19a8d75229d11662cb85e71a8e157c2ae8b7b09ce1162233c35d00b210244fb8ce1066608344fa44598bce157490f890712fe251c3e683bf0622213c3d1845908cd30463be8a02981f0d84605c5a703ad2f5e18180cf06352f4e46f87fc978f167c29a4bb592d216dc3e448b98b46)) (q (ReplayFast.packedGroup 6 0xca62a18b96851725842a1828a864b178c63b42cd8026290a145c96105e620945cc424b849618244b08715051628ac2a185ad0dfa292c0b0c5490bba1c743f387eb08ca38442de818f0a1a05845c3428b8c12258441287b300261c5402c80b30c6a18c4525801705d62eec3c9424b861225820fec53b184906ce9168ab71dbe156a0d3c8131856237c3fc41a39e3218aa0b0c5e30f9a058438085c0824f1b8c568401392c2004c049c75b0e51004e0498a1d034e2584370812709121b0439c87591496004c20b817909460142009c96109121b84360875914961ce42698093143a291c00989b9174e28dc2a185ad034612cc2358883217a17542ee917b1455068e4b084890dc2024c50e85430b5a12cc23590bd059a1754889401392c2122437086c10eb2292c0498a1d0eba1ce42698013034e0414760805114562e9c3f487e7146e0fac3048ebb08d6220c19287e5059a2b644f3412792c21b8414581270fa6092c00b4127834e049c02889b9012628744b081a313ce0ca41978a470b2a06cc75d846b15f506ce0498a37143a16540fe81b2865f25840bc86ef02b228da194c9610dc22ecc208814c834725843708bb303460d4c194814d059b06140498a1d0f8a069c05789d112c20b34525875918bd0b3686384e90f8e28344fd8cfb07e2189c0f48429059a2e1a194c3eb08360ca43288a4a8347004c0498a1d06660fac0d5841b0346292c5848d971455049e4b086e11766004c09380dd06ae0ccc86583e2824f2584009832f0dc22ecc252833306720d74118801723ba150c2d681c70976049c3e28e2f0baa1a0c0d280c6894b024c50e89610dc20fac611856f146e0f8c20d8afd14950f8e3e9808d0d890cbe197923d06650cbe3708bb3065e0ce4118814d002d0cbe194841115b90a2e00987c5034e02bc4b086e10e2a11ec19783e30a8612941ab835d13ce15bc620833904621afc00b87910f2a204c17a8a4b05160a542b8808f073d15c6506895b1236264c87f8cf08adf25842d685430dc21c542b884110add15c63e98f59002d15be0e381ab0d0617548ae44a592c211ec1f185ad0a86004c3708333066a308c117808d15da071c20886830262175406e915c8947207c2d843e38026024c50e89610dc228dc1f187a906ca279c199815915ea104437743e3894628da197c47b012628744dc832f146e0f8c251ca47203628ac02c8a4b20762d521f1c093143a28dc3d488e713cd0cbe0d380511372258438a8543065e0f8c5238b4b0b56207c00b8e2b033e40a423c43e38c1225842a1847b0026024c50e86e10e2a16541f187911026292c3f5856f07d6153c19c8a2b046218d400b432f92c2150c0d38051137211ec0498a1d0f8a02bc3708715065e291c1f187910f2a209440982cb141a292c2ca85470aea2d5428f80eb0c4e2f545c383f3085a10a408387c70abd0f8e00989610e721d6435f858f14950cbe2a185ab103e1292009c093143a069c4b086e10e2a0cbc23d848d09120f8c4dc80510156004c52384a3169616ac2a1881f11ba12968448e2a8947039c50e8a37025a164c6cb8a2b0c16153c2b8401381ce165400943e381ee0dc489a432f8126069c4b086e1065e03dc02886c10e721d6452580e7143a258425181791d76291c86683e308d642f438185d521ba28aa251ca4b082f40ec3f3432f92c21f4c62f409392c21b842478bb30126040420b40938f8a1c544b08093034e1b842478d7f00a226e42c385830c1216242cf85a5146e291c2f387d7141a2b6433389e70a56035447640938dc2123c5d980930fa61b14118832f011a31547e787d114ea14e4325882b08721e520d3c1a71ffe28720d3c961094a1d643e28a4b0e721c542518185034e0d6c5068363148e0d544f38361137216545b784e90fd21f9c1f583f30c4e2cec5c380e7036d129649889608947069c1ad836304523e1437080170fa60ba43ca87931f86150c41582071f61069e1148f850dc2310c57181a7002e1f4c15c83a1094612943ca4c25902a42fa5e3c6450c82005a496c793191a1dba0acc3af125a0564185865b00b201720accdc702b228aa496c899145514ce4968960836706cc51b41fd8c2a332402c8a4a83671c7438f8993123625843b88c3d00c2213c46981b30a66141458c901b07c906ce4c9895b0cce19b42ec81b3145601645258db7174d026e41287d3013607f220bc7d3082e03fa0fec7d3002e0bac3c9409183fa02425dcc36101f62b8a5c3c71f1e5d02be841833b170e2ee40578c610fa62f1c8858c158e52005a5e3d083015e2e1c5dc8c2518c21f4c38a8fe114ea2ee461280af1fc2420c5c38c610fa61c5421c86e1232902be6128bb9170e02bc5a4cb49182902be5c38bb9067631848418c2d102a102462d8935178e02ba62dc409102a074469b88e316ad30b65248a1d18b630b45238cc7184a0c2c5dc841f170e292c59a88f1169e31ec3e38e51217a139c4c98a4320d23e4487d8aba98f7420c3e68d7d0baa24f262dcc2d0b1a291a0aec62902b930b65dc8b871b46420a612cb871772420c4e889e7068a368c5234c23880a101c00b4c159fc21b225e3c75f1a6d2ee64e88a0d06960cf47c54b87937227441a1834f1687373c5234b0d904a0f542248447039e2ace178807494fb237c3ff4a758dc214e43c84a01902a1d645dc4959848e) (q (ReplayFast.packedGroup 6 0x177472d89731c8e1c543d9898b0bce263c40880cf063a07d44c98eb103da261c353858d1a01204617f87a31c8e01dc029881110ee050c383910e90230bfc3d18977126623cc02a88871c122e444c18d5d0d1e203e4c987bf132d1f462ee84711c8e1ecc1d782ff068a00c418c91270ab2370a22bc4571ac11ef6175882503a2126422680631fc91ee623788b309051ed6738856284170c9c3d7820a8e8b2be450b47298cde276c1a28a5c8e071b5c059470186222c82306c6e3016514b6296860d0ccd1bee52f90a30df5135e50b84d70e02292c52f8a7b21011c0626b90a314bd184630887448d5f03ec19c82310d5e005a372d10b22b20cca357c5a30705105e38e84168cff14f423b84bc8cd706f41a481128ca3072440244798dca16ac0bc85431b461e9c0e980510cfe122425e8b5d22250d961cd8411081e005a0d9c5ab097a12ec231847882f316ac37a881f0f860d942a1881f0dea16ac0288179097a118c0d984798f4e11e2075c0eb01d229ca2c9c5930c9a12b433745939a12164c38b86508b27164c326866b1a121f1439c86af0df72d6c41c46c5916a11ba357c69d1e5a23d43dc841b1e7a200a34dc69b1fa51a763fd8f330ff119be3d38a4a8cd73424328873b0c9a16c402c8a2d095a2a6c63286518c9a1ce452c8059095a28bc51d87a514ae17643d489eb0ca22dbc508465190222e32326c73d1c01170658f80ab1fd1164e3d285928b631cec52945938dca0bec2c945a594a21cec52b45938b2612b402c87390f521ed410187fb0812104c8ae8d088b27296439d86e514a5163e90b8a508ae30efc3578e1e8adf1ba45b443e788120d740e88c3b08920a541f3456b83e6216c6db88fe83df182c30a869c820f1674305802f020e07ba2adcae50b4e03e4433857e8a67237c14244ad8f4e12b2286c5e310a512b6256850d11be0b043b087f70f4a373c68490830f960e941d7839b0ddd14362868413095a143416385330ec6011a299cdcf0dde0bfc3f18b9305fa2d4a286c80f0ff912b6407845c882b1fec3fc841511bd11763fc91e911bd0f8e8028a9123d2005a1e9cf2d14f90db606a89b4859b3e9c5e9428587a61ff20b0c4ad0edd004e00c8a470026038451585dd02c228345b78b4300330584506891b0e3a1174525805914560f8c1b680190bba15242cd8e9315f215742af8289109e018443988bb0ad500661f1836d0026331c16682850aae1ad422e8a4b00b228ac48d801901b3177406c436d8e3a01dc03c807b170d006622e8a4b12c2165c2c68a37143a204c31c8019156e143400b42858a6628dc2cb845d149601645158533146e17640b08a0d12c22dbc4f3855b137215bc142816108ba292c02c8a2b0a6628dc2ec8413218d0a161b6804f0df244ec1428a81002e0ccc29c9135090a12ea2b7c45d149601645158533146e17642ad89b9009e258437c85a704f228722adc45d1496016451585d902c228343eb861108ba292c02c8a2b0bb20f8c0b08a0d12361c744b08771069a06f43eb860d170e01e43378ac9124914ce4b086f908ba292c02c8a2b02c21c542a1881318521e4446f875f002e17748a290c68a1b117452589611026150c2c4859b0d12071c4dc44a587ea31ca22ec2cd02c2283433a8013198e246c38e899320b61c7c55d8b0718060fd41f1884f170e384c430850b22e61ae21f1c16100ce2832099c04f050a150c2d68c8b097a118c06e913502650e0e31d8b6a83730fd454241b380e2150427c8e1c82c3008c52387a90046291c0dc8023148e058452589e700262584410865b1b1e1bbc4b687bd080616643af81b3150604b40d28cec82c30b34583815992c2008c52380130c12056452580e11456183c0b041b98a6628da0acc60912c2008c52388210b321bbc0dc8159146d06e60118533148d05867928a3682b305646e7402382c228dc1668013198e008c525838312b6264c8348beb160e2aec307861b07c626e44aa81b9055e0aac35c845d0e2506e638e89610ee22e1c42d85ed03710f8e1f180130aae1b341c18a1d12c2128e2d3804f22762f740e28cf5194e005a1f1c0231496058451b841f059a004c663891b0e3a1ad45f589930e3e2c1c4b88abb1312186c1578e131ba222b21c1c1610046292c81d8b070599008e0b08a370026331c48d871d00b228ac0118a1d02cb182c2ec81648047258440a8383156e258440a82cd00461ff21c1c161146e016451585d912c220541668609070614ac28c802307c6287412582eb0f9a0e94335844a87c718242c88666870718240b08a3700b228ac2ec89610026331c48d871d0e2a43c41258a1d02cb1f3414481648497192c32641658b22153c2b9816503de352c3d185bf030e02dc4278383202105864b087150496150c37d871512c2004c4128543049618243d981611495092e1258961065f209417b428b904a0bcc194424b92c220943d9841f059a004c663871514960a2c4e885570d6a04342a1824b05e237dc3cd873901661f9c3f486b31456129410b83e300a6178c68788ac8497258414585430026155c6638a4b059a04344e8824b137220943d987150b360cbc1f184a502c31f9c0b084a2894b1ecc38a81970c4a1fa4251ca2b0e7202cc3c844178e3e2c1c55d8e1313110f8e166871d0e9e2e1a197c15b00ea034c28f85471d222874515859f2369) (ReplayFast.packedGroup 6 0x265436980a3014a2b2a1a8c98305b30ee48b542b184ce25ec158899f1aca268c16c899b13261b5c0f6897f06a2317c39c87d30eb2269c3f487e707d618241c6904313150e36304861f0c1e261c4a4898e86a307b44bf847b091a122424789870b1a35ac304838d06a2262a1c6c7bb21de0dc407143519ad6151c74985dd1d2231bc30583b90f920c444d3898f13061c543e8431d8fa608f216cc0a3014a1b5438b877a85931eac79742b185621e944d142b18a52261c15882c9131d0ac615882350146029423c899b0b261dda164c58b0bce352a158c07b00f201dc02b80530f4e2e1a133c7af132507f600987c883c3217445741cb8b1a261a0b5cdf305b1058e74a866882870da424c413b85da01d205ec1cb017a04ec3948d2706e6072c05e8a5d02760ebc17f8729063205ac4ed81f719fe25bc0f687cd019e20e209dc1cb06e602f452e830b046a050c09d8163228221ca09dc143046a072c05e816b005607b41d782ff1482226472387cd050e13a4421887902760b2400481e11fbd058e0e58d85017a2964179837314ba20940b1833b068e270c0ff8c230df215c20b1c1cb1b0a02f452c816b03ea0ebc17f831905e61be45bf80d51385050e0e58d85017a29641b98a5d075e0bfc18587cd1ba2058c1588a41071e0d1c8a083eb03fe270a05ec0bd046a01940a140bd817a0ebc01887cd061632b428688b4828700c472383af0f9a13a40b58287005607b417f884310f204ec1fc83f1129607f4164800904cd04ee0b5912703c20b2205ec3730062391c1d787cd09d205ac143802b03da0bfc4b38a1307e2449c83681e102c6213c383814280630dcc0038967027605ac1d78e470f9a02f4018912703c21c1c0b5802b1c8e0ebc3e684e9050e07b442782ff0287340c3d1403182d600ac72383af0f9a13a414381ed0276001c05e8843114a0dcc082841f05fe00c440883510e0502f61b98d8514aa0ebc3e282ff06160de40ad85ed02c60ac451e838f067620940e883eb1e11001e09d816b03ea0dcc1d782ff06161f3418e80070bda178c0b182b10a1a0e3c07983eb05e61fc4514860d16fd001e72383af0f9a13a40b58287005607b417f884310a621e444380bd00b608d400381fd059200240f0838d07220fe40a142c982d6391c14383af0f9a13a40f6802b1b7d001e00381fa817b05ac0158e47075e1f34274828703da210c43c884f063a04ec17f830b104a0744286881110e61e8c07982c907d6449c83681e1017a16ec0a1807d1a050c7672383af0f9a13a409d816b005636140f682ff12c61da40fe8a2f063a28ec03288110f463ac4832431d9b0a1f141d787cd0cb6459a09dcd8506e60ebc17f813b14aa396c4de413b875e04ec18e805b046a1b7c459889912ae07f2459c3af0f9a016c11a8e4709d205ac143802b03da0bfc4da8a29068e03445ca884310a621e444388dc8dbf04ec1b9831d00b60ebc3e68e470e2a05ac0fa860d0dbe1a9c23588b291bb07ec72e82669167179c55a89b6863b0dcc6aa813b86e622cc4df8ddf06e622cc09d87c506160de44eb882506b60c72459c13b075e1f141bc87cd0a1a22cc45ac2b110e522ce412830b06760c74079487385fe07b40b5802b075e1f3472384e910221c0e45a87a28a1b0ebc3e682ff068a0c642ac887283fb05ac7238287075e1f34274802b03da07f4286413b916623741b989670a0205ac01581ed075e391c3e684e9050e1c0c51885e319a604ea46ec3731c8e1c0c1d787c505fe396c5d847038e06004a459c53b104a05ac0fa83af1c8e1f3438a85d5191a1e4417885270026229c85b86a6907300a42f78d948f3316b4098457183a2063c24c431d85e6308c459828a831f14ec6468799191e018c5c0416b85fe0ebc18e802903da391c3e684e902d615c441c884310f21e8c383838d0722063c0588e93028521ce723837305fe1e8c0188c6290731c7c72347f1904a30ea2b8c2ff075e0c742ac87cc83fb0ebc3e685e31c8e13a40f682ff10e607f20e5c3af00b2072c1e9c003160507f640887a28397208402c81ed075e0bfc72387cd0e2a0f4c009857103fa2afc18c82b104a2072c3f88e9312a51fc617f8559019e364a0e5c559039507f6409830b06760d1407982f30dda07f43c98761002e10344774571875e1f3402c83730fe10f4e1d787cd00b20dcc3f8883911ba0ebc3e68e4709d2208440981ed05fe0d045c887a3157e0c64158857103c6214c55e86930e0e004c1c6839107d602c441d895f0eb21b5c1e9483991ba0ebc3e68e4709d201640f682ff1216252c50487a30d2a1c7c41c48dd875e1f3402c87c5174a0ebc3e6805906e60bfc3f88341116b156418c48b3888e40bc0bd440b8bba28aa09ec7fb0ff2102c46f413b86e6249c4b381ed224e41b4134813b0279208602c8820907333cc383883890e716ec2aa81e1221d20e6668839090230a1c7ec8e0886e720e41b980590cdd1b9e6508aec8dbf004c72343739b4e204441c80e106e61e9c1858e7b0dbe1b9c8b64373875e0bfc19d8373063203546cd481190223672433c003142120e66e58dc490431f141018bf2902329ec3d3801283db07b45f947d180f601e403b805700a6015434b809b157a26520f6c1ed0f67380c4cf41ed8bba262c2f3898f075e0bfc72d897303da151c758898683db1f444bb82ff075e)))) (q (q (ReplayFast.packedGroup 6 0xac6133896f071a0ac416482f685630ac41c7893e8723192c7d1438f84ce25bc20489570b3a0b241c6819b007200ec1ad82f3089a06bc089419b820a0d1c1a6834f1286252c49f82f703350e364b186cf007e2f221bfc63711710d461b08b4686270e0c00b42c992b60b2411342d9927e0ac636982b08593075c4b3826712de01644a982b10d9e258c4098815100e255c4a5896b0bb22dba158c68d0d6908ae2cf822a84cf00f401f86b883af1e9c4ad40e1807600fc07089530a9e099c0eb857884cf03844a9854f12ce163444b42278f5e250a0f6c3130f99075e30f860b0cde12b44ab40e181c2259c2b381cb8b1a29fa070c6a901c106062df837f0fd503363708290814b23a44f240a38df23bba013c007004e37a40264007800e1eca050c7590d3901ee247855a80f31b3c39d877280ef1be42a18c2911be180c14582f30ebe005c0e4875500c61a1a02bc813034e30ac3af853280a70bcc0294055851617243958ad280a70dbc5be400780ee01e402a807b00a6015c003898304ce25ec05182d90591027e24e8586800f001c4c380a5013e03344c7409f814a099c4bd80a3013e02840eb8227056225dc0acc1d106b616b437987f5009e31d491380f70cfe01d40bf818106d6005c29b8ca7165102960e58007800e263c1c782b112ee0d6c133897b0146027c05080a5134607b44bf8b1f1d66039c8d740a5800e263c0ac80a51335001e158897706b635944d18007056225dc5e68333066203fc080822516c6005c2488c86800f099c4bd83fd081225fc00389a6844f015402b807700f201ec0298f2e83af20b44b940a5814202941c8866d0a52269a0acc0a1014a05644b985e30b3219b20acc26712f6028c04f80a10b3a20b2066cccb0c16185423840a3856225dc19d80a3131e03344c1834d12e605642c4859103ae261a0acc0cd13060d444d38059044e266c1a0897b069a25cc051838d130e1b2461084191b1a3f4454b820302b10e361a884710146263c05080a50c1619b21a8c0a3131e0284052838d06a2261a1c6c0cd13060d344b980a306760ac46058976844f028c4c78d4b044e175c23842278146263c066898301420294336834d12e60ac44bb85bb0c2a1b3c4c38bb9132d0336113899b071a268c066880b134e0e461c885ba871f0ac44bb85890b3a16444b98987009e2f7407d8cf514da07144ba8523002d0e36113899b0146263c1c88597071a16ec23840cd871e0334051898f056225dc1a389730bc6332c2c48591130e03ec7bf843714dd03360668973068e0e3a066c0a3131e028405285e3019a261c2c8866c8b771cf446a40cd9a920ac44bb80a3019a269c19d8ce1056225dc07d8975178e262c4c7857187d62b6a066c40917fe1fec066852711c62dd480742278146263c113897b068e25cc2b889a30b76178e3048bff134e18546524571844e25ec1a389730146263c19d8571134e178c30a89871d66179c5f9897e8bc7028c4c7822712f60d1c4b985bb9996166615889770df20ac44bb85910946261a2b8c2b112ee0bcc3f18815186611c41d28898871b17646a5422781461eb44d1898f0b2e179c0acc0a31a96263a051c33b014602941c68973068e0d344bd8983044e05644cd83910ef1056611382b112ee209417b87ad134e268c41282f30fd21f9c1f58b0d088e0e943e581590adb1bb45984227856225dc39c82270c06266a113c2b112ee1ce4113873d134d089e40b8409044e29f21c6c2b112ee099c4bd8341130607441c6899b0722235439c873d134e205c204902714f90e4615889770d9e203a1c6c33b04ce25ec1a08983056225dc03d807900ee015c029805505e620940ff8c230ae21bb479742b19c06267c2b689870b1a15b44c3839101420294158898f06a3185433642b19c06267c1a8834f12e60d2c4c1839100ee01e402a807b00a6015c1588995071a2c1c4cd85938c120c222b6ce03133e0d441a78973068a25ec1c8807700f2015403d805300ae0ac44ca86d31a6230821a8c39100ee01e402a807b00a6015c15889950e9601dc03c805500f6014c02b82b1132a028c04f8e03133e1b4c1c885931aca268c12182130fd21f9c3048351174e263c2b689730b320c244c1459987d60b6488a897a8adb01dc03c805500f6014c02b82b1132a380c4cf86d307220d443f3809f01421654089856d13110d461c8807700f2015403d805300ae0ac44ca8e03133e1b4c6b289a30fd20fac051809f0486084c4c3835112e6166c2cc43519842403c1a8897a8b3301dc03c805500f6014c02b82b1132a028c04f8e03133e1b4c1218213014224740894593872201dc03c805500f6014c02b82b1132a380c4cf86d313361d0c46a439180ee01e402a807b00a6015c1c882c98592268a294c60917fd14365ab88df03a224d21c8c38d1336269c701899f072225ec286834b069e260c4b98b2f102a03ec5ab80e71c82261a286c39112f60e344cd89a700ee01e402a807b00a6015c15889951c06267c36980a3013e028412182131df6260c8b5842d074a0ea41f5897f06620ce40c6835701ce02ac4b98f7b022616744c74391871a266c4d3807700f2015403d805300ae0ac44ca8e03133e1b4c051809f068a02f4121897f0426104c19c82d91306205454f8598871f1eb44bd438d9c06267c03b807900aa01ec02980570562) (q (ReplayFast.packedGroup 6 0xdcc377421182be12b40f084a9155d074e37a854306c63c940e985231a3506ce0d9801709f62d2a0f0cdcf042237142ee81e116de28320f0c15f104608441af83fd03c20ccc19883c7079222bc1d182bd17dd0a166158ab704960a1242dc85b08dd0f3e1e7824a82ab055448e880282ab1d8c3b28155002d24760238497892e3d8c2c3458b8b1635ac5748b1d1dc124163fe8f3d1319057e6d087a7120902c6058815f028124162f381fc91ff035401846ff8dfe1f9a23cc537002d0d8e254847882f30d8c0bc48f5811e0e72479c1f311e3119423848ed91da0702477cb19084e45ba476c38f10fd23ae298806111a523a64888cf491cf148c19a81ab011923866fe844891bb296c0018a548ccb1994217485390a628ea46ac717176922d60ba88ae891b033c06b88008527123429c84ba84c306640d0813484bf097c1498260833f329c0968207033e04d2459c3bb15921f2a3f8cc1b00ce151c2c68b1116de195c53d83f30fe122b63d789e2914b306c3de41338df204ca066c6e10eb203347ed4651a0f214ec2a08651002d07861af8b1f07fa07847f447478e8e11c2104c9370411225e04c8095040d21ce2188865911e086a42fcad31209217639587e090b7018445d485781fe3a82236c40f08d91dee46382b485470a8c3bd4855882631ac0c64853951a2882196c73906f5031e19680c6808f10640234851884e356a427cb3f0fa63cb400b4845964627c2002c6cf000a1d0c5b687e6800b2cdc3678843158a065c21288cd08e21d0c4b491d50f961f240b6827d09b616dc16c8005098d210e3a18df30ee9210604c835b18462c1241bc837002d20ee4dd8595143d20e604a88378822325a41ac71f0e3a0ad2408ca3d144640f430580591461203e4f0854f13c5200625c82b48feb109c15a40d99f42111a003c007102100c6018800701b103ae018800701d5105e00384168ad700c4003856a8fe3001c0188b448a27001c01885128fa300c400388ac8f7b00c40038c268f77001c0188dac8c27001c01886128caf001c0188656823300c400381188cf3001c33c47b38062001c47041bf800e06fa128c00704a108b6003822c8f4b00c4661477b800e2a22122c00704891dde018800712f917ce00385f28787001c1e147558062001c8cc4729800e00c443240358062001c01a4707800e00c46c14703800e00c45ce46df8062001c66846cb800e00c467842cf8062001c16746b58062001c6db41b1800e00c40d8469d800e3e4234cc0311eed19ae01880071965155601885548cd300c476a464b8062260209fc031000e04fa323c007135118360038e128bdb00c468145e3800e3442085c0070062042a2e4c031000e355a2ddc031000e376a2ccc031000e26922c8c0070062334a2bcc031000e32e22adc031194514ce0188dd8801f00c40074529806220da286c031107512e6018883488e300c40038a70886300c4003885e884f001c018885a884b00c40038844871f00c40038854810f00c40038086871b001c4214375800e215a030c00700c10bde003885285b3001c54542b5800e213a158c007134109fe003803110a107be50581ef140d099e1ba8da302f1090e3cb8fe505e909062d68ee8844f0cd4622833084171be425940d383a2169c0698ed2807b205455b803c8347205402c8369078a2b7c20181a310ba111c0e282f102ae007406e820a83af0ad436541a3878a2bfa0cdc58d144106060188465187a191a089c5dd145d0446003858d166a39447c840e58a92175c58d40e1902e1432069c5431e961ef401fc6370c76005a01ec801002d006600c8c568063075c4b38031127e03844af8fff11e100ee1ad869880731b8c114893101ca232c3e94031806224ec4ad803d0f5e00e44a140318062075c4b386d512c603844af803b007e12e4420408198c201f63e98fc4807b075c4b38345044d00c60eb896711e2075c4b380e112be00c41a78d7f127500c601e894312b600e449d803112961eac4b58e8b1d0a255c758895280633ad44a3819b12de00c43d5896a8073075c4b380390076166c705403d800e00e401e824103ea090c13f81d701c2257c03e803b11d602044a381a312960d4c3d6896b0302254c218883f1276044408980d301920c9c1d283d50f9a13542f3884314f106060cd896f03ae03844af85490bba3a4c1d28181064e182430780c912ae22e441f855e8347066c4b78081128e00e401e80e112be2f3c1f889630fd21ce46c34081800e00e401e824103ea090c13f8567033625bc0eb80e112be020403e803b11d60ac4364883f1276044408980d30f5a25ac133894b0cd6109421387eb0f961f3474984e90345099e1e28266856303844af803d00720fac1fe840f0822252c00b8bcf092e258c3e98f6315c2161a133c3531d663e6412383fd064e0ccc1178eed01fd066e0cd894f01c2257c4ad81cb891e08f436d87630d8e3f5c269419b8ace075c0e5896681c3256c3d380e1129e099c4b7819b12760ac4164c35d08123382158c19b1276259c15882d901c2303c4a742b1833624ec070894f04ce25bc16490128337259c1c6826712de0b240cd82b112960e3c17b8956871f00e401d859d037a044a17bc0e1129e259c133896f071a3dec4b382b11296099c4b7838d00b2254c070894f0836104c20c89470496005c54b8f5512d5) (ReplayFast.packedGroup 6 0x136e09e860909b628d43b088de89b72eec09e41ab8f021e0c412872b15e62b4c30081cf08961a1c16381ab0a4e005a263cc05019510e63938a2a81d31ce448840cb81961754145886b13c603a42a1813d0e720c242d686fd0c121f9c51a40e99b8a28c42a189b500a20db45ed859b0aca0304235859f087212f2065c4db145a15b42a188251242131c519828b139a21ac4f180bd13ee03a44da886b13c60db406540e98a86209409e87390b3e208c488868081973714518859b10d6278c1a2813d0e72244c50c80c1215a39645c585ef0be203a43dd80ca89b7150c412813d0e72136a2b6c543104a0a2c4e6813d0e72371451886d3145a136e3ac87d3146a07244888686898f21ac4f1828b139a150c41284c70fc224841d283cb136a35e44fb44c78a86209461a82f108721e6a23cc10d0e51053e179856c827b053c5178a2b104a04f421ac5430dd61e421b1c6d30e9e1a340868abb160e065c3e8413d886a28cc09e814f145e209423c8a2b0e4e073c2258363146a1e24175871510d6278c3e485d50d161a1c32485890c1200fc2328921123a26d223cc14f145e150c1d284790e2a10d43e58a3288f3053c51788250f2210e63758a2a886b053c5178a2b0e4a1bac5bb4211904a084456985ff0a821cac34384410f2d08464128211086a2bcc3c48c66886b15044128b7710be1e3433e4211904a08443f088a715e5053e515814f0e7d0ffe6a985ec855b371451889130fce1fa42f782d907fe23440428df31bb9053e6e28a310ee221ac4f1841f12261c5c0a782ad1cde000c5c28bd9166e0f041b982ab0bde0ffe0cb82b505b2109c44f864b244a3ebc0b543738e1e1c4434984db0a161dec263414f827a28d440b87fa827720745698737088e073c09d413d827a10e41ff413d881210d451a813d145e28cc435891306e6249209ec435146604f443590790e2a053a21ac409146a04f41f58435087228bc83c821115e62b8445344398812325451a44358a6e308a206c53d15a50ffe2a18a2e85730ffc406413d857204f421a840d08f110d651a813d0a860fac37b413d88720fac21a813c829f0ff40a7413d8dee04f451a4435886a0ae421bc8df1eba28d221ac437086a10e443589e30d121a1c33d889b146524961fe89f6923b371451889131432030479189790e09228e1798367088d1bde15687e88d2f205c37b8697027a1d8c00b41bf8ce2109c0df41ed83da21ae3d78a2a82c7234c0b148499896095a0f6c9e31b8a28c41a389b50682282419d81ed1d6621aa165c03f117107b66e28a31068a27341a08a0903da21245168eb710d507b619d8dc514620d045048345139a0d1c4da8a19114628bc05e81ed13ee0ff46218a2d0006371451886cf03a20e943e384491d3e205c1658e37146907b60f68e58914707fc44dc3fd10d702f44fb449985e61262424ca191b8a28c41a289cd068228243e28a2904062e143e68b13145e0e9451a82f3102a30ca411ca3510260a1240fc8df106105a60b483c28fe722d41cd44159012105406287fd0eca237a3e1c0bd0f5328cc2acc7ab1455042e601810b19f514263bc8775050e138c16c44578f5a278a019c033152e011a056cdc5146228244da81f5115a0ee453d8ab50e2a1bac056430f817a27dc6e28a31146a01941d283b9062a28241fe85591c1a17bc2a887c710920c3c4da835d03a23acc2248a19018220945a7815d145e11c43678842861f244c6e28a3100ca0bdc45b83b914120c5418787a90ac2115c28447a9817a27dc2cc89cd009a1974458455980ca244c3e4855f0aca152c273885a81931ea405e89f717ae03243e385591d6a0db48e2831a8ab33714518806512262864060902117aa2edc17b83110f46115c348850c81932f5c3d48a3500ca244c3e6831f062e38342f785510192156406a836d060221ac67e848d143211f40ae90328f530efc73787cb0f9a28bc14385d51c1a0c7c49e836c8f4f378c02c873f8f5628ca391ca5300b228b2382cb1117aa1fd237ac7d31ebd1bbe2d482748d3b1b6c247810101fe11cc1ac84688c9b06a444d463788b235043e8418188b206020b2c5d918ae1c140b24533987a199c3e487cd0a66138c34e45ab931a2d5a2c1c109016111868a984608aa3177448985ef05b106262148189085d14262cd80d50abe17bc237856081970d1c06a8bdf01960c7c18084b9077e0ad2256c4ad084e0a8438f85dd12261c5c08987c70f8a080c2ea87bd0fe6204c46f84e108560a9421744e1835e4072256c5dd0be2244c41a43078b3e12b20b3c34b0bce1b5416b88c109c2059c18384291e9e1f1c16c8bbf17da2344284430786960b5c36a8167060e2fda0b3c3bd02cd0c1e36a834b09c20b5c46085e70aa2020c0c4842f0f8e0c1a270c72109c11546159873f084e017c15a42818e460a043e5453583a20d5c1e283fd0892209436c44ad891e1b8429a44a9914603fc2c143739b0a06c44f1436390260bac3c18a7c86bf13042ed85bc85cf0dbc648426786a6150429d8c23161908468478c3483c30bcc8d041d38bd615420d9c1f30d42109a0bcc2d5158d04d603982e681eb071c07b8134803f007c07a415f8f4e057c2d581e1103e1bd43e181790dea150c13384a91e4a074c02886370c7606cc69741e182be12b43d481e10dde19bc108835f13be1934601435f83c2))) (q (ReplayFast.packedGroup 6 0x1043538463195109360af8333067208cc458824f049a1e54418441b82be1fec40f88028083057c52d89c1142a01640118041147e2e3c7a940419026150c20d845d13221d7c020441b9026106c31f87fc87231a941c88761002d05f602786f900b2150c2d688df0d121a0425e817d09f21812327c7591261115e470844c861f115c187463d881224143fe860106620b1412546018ff247a412545eb80b2008a2bbcc9f141905561e781548adb175c505451b8a4e146c341455992720e8a2a9c18307d115460f882ad18b1140e62b87cb13ca0ee450544e183ee14a226dc6a111e5057e0af8d0889b306d41fa842a898f00a4015831e898319bc52e44ad898a130440044678e82424a011c86b13c615640118a3286db191c18184da859f086c0f2800d173504a611a86d306ee34ca063c06d0bc603bc1da8f7c811f03ec67a8587092a3fc46708339188204a4063808f1add09b626c91ba828b0fc43308cfa81831b1423840798916005a024c3030a19008e3e2807900460b3c504402380f228a40608a2d0ab228cc0248023028a28d2011c079018228b402487e306da28bc0118465195628ac041c6d7109e040459c402380f228a42ac8a3304da008c4f18c791226074c324806111a61f8c1b682d908ce020c30d857688cf09fc30c847086db156451980791452374c0608a2d00f2119c6558a29146a186c2ac8a330046278c6e28a311cde392c63c80bd13ee244c16c84711d6e3ad44e686d519aa197c1b644678ab201e41368a29146a119c101845888cf01e42ac8a3304da28d4232802313c639bc5148c791226119c2ad82d90bd6199a233c079145228d472588f08093119c0248a3488cf01e42ac8467030a1824519802313c628a4489827f84fe1f9a233ca2b00f2012432a8527018228b404c8f9c80930304516804904961d9411e8a2a809301e406080491459115e76d824a80930124327431587d63c6a187c80b1db62c944a2426d80f228a46e285971461085635986b70d1e1202060ca2b0e7e008c4f18079145203046c789f683db0abc3e840c988ca18da060c3151b8a28c403c8a290046278c0f685e704da165c10a8a2f12261f243e683bf08ae030401e830f01910c566e28a3100f228a42f38597042a28bc01189e30f921f34273856520420c5401e80c99b8a28c40f680791452165c01180c913c5115e3d1855f0d221a3c246426d8e021f3210ac215046a09b221bc52f1b6509b66e28a310046278c03c86cf083e28a4489823b0e76074c5fb8e6f18f20a8a10acdc51462008c4f180790d9e0de45148913139a10dc10a82170e76074c38b8ded23aa31e41ba826c886f37145d18a30807b205401e8ed7049500f640a8edd0079008e3d68dc5146201e45198e0d0f5e008c3e4426984d20dca1f7c1750039032e0d28676809301e42ac8203019627dc0248a01145e15645c28a3280931564504804913c601e451982cf84062dba024ca09019627dc2098dc5146201e402483cf0ab228643048a2904062f143eb80e71f8226d2065c0790ab228cc41089e30196371402483cf14321824518840912322b62024c04913ee0b3c3e18456859f01e4519804913ee28a4065814588123f547338a2e819701e45198a0904062be2024c0791b8a1d9c20980fd1f761d8c3ac8017009235cc19c81a1031a10fc3ea883080933eec3b38763002e1d6451784130e72084c114822f0d76273464b814d03420ccc19d80cb13c62b6450480491455032e6e28a311f761d645178229139a1b5403c87670ec6005c209822f192e0684199833b029a1aec10981850e7228a44898a2b009228245ff8a330e2e0b3a024cdc514621b547108bcf0a56012402240ad8326065c5e240798f52032c5048079077221ac4f140798006371451880790196282451787a903da051451a881300ae27dc1d480ad143203042c687cb0e3e019c57c8551113e10dc5e0842b07d60fbc3ff84ad0eb228b434686d3112110de51787a9019628240a28a3500ae27dc57c88130baa01e4270414594561ea40f680cb1b8a282432d8a31122602b450c87f1115902b651587a9019628bc03c8a09117226d405687af02a6278a09ecb4f114903a61b087c0819b150c40980cc80f337145188145143218245aa847b00f210dc51a860901d2317c09e443780f2204c31f863d01d2032c5048a9920b228cc4fb83a90f961c5421a801280f310dc51a88df145e03a42338a2d098e20245198dc51462032c504865b12261c5c03c89690a0637c2263d1e91469119e21b8a3511be03a41188be7145510de5f28a2e88330d94156c8b50745051631c8a35007e051430487e70e9628b4886823108cd051621b8419086e182451a80cb1412103c67d89f6827b2c1c51640e98e72032c504865b1b8a28c448980e9146a18e446f8a190ec21d945178a2d0d9e156451987170289032e06582ad1469032e26380cb145e04f443589e30fc61fdc31c88df0eca0b04516868d0aa60e6c0608cc113ed154e1d280030f4e28aa263c4c71455136e2a987a2898f21ac4f187ab146602f44fb82ad1f6628d2156c0cb145e15645198717055910e61ae86e486db26d46e28a3112260db42cd855f0a961594032885a855b032c517813d0e7221ac4f1841f0cb61f2473787cb07820ab2065c13d01961e040d58a33098e175426d88a70871) (q (ReplayFast.packedGroup 6 0x2992147c15f219909ce0af90da84e3057c5a8426582be41ea04ec15f013909760af8d4e84a7057c1bb424f82be20a2126c15f13ad09260af8a3c8467057c509420d82be20ba101c15f0b6507760af8a54836f057c41341a782be20aa0ccc15f0f6106460af8a22831b057c4f6417582be26fa0b3c15f149d04860af8a46822f057c533411392ea101456c805c817716f42e18191017503f64f785d913c902d605a85be8197057c60785c6813f0164011915b113227e441089e480df1be488140418df2013c2d68ef28033057c01787b102be01642098019008201bc2a88d73019625641ab83210836063442a81a10496005c07e8525022e167c41840418032104c02c809908320af46b9809f00820d5c1908854813f016400c84130132106415e82c11f7609cc132802f0196420c0118feb0c722924522809f0f92176454d40cb82be0064017805900ae010410181130ec23eec304889701f6032c52341138826016403785511ae60d5c190818d10aa06841258941002d01060af802f0f61006620983390032310411880410eb23eec1478c148083057c00c8413067208a40178059210616bc0898fbb01fa1ce402088171da2102c3e44041805e420c02c80410045044e017801908260ce4118908300b2008c46f8041946e315c524401982be104c19c8213005e0164011804103e208841d18249034a194c7dd80570e7200645234041822600bc66384130672325c11988b10082420c329841b0e72097484383a51e72386a089c15f005e104c1998339057a0e6c19087b0819725640fe8a1513821f5c51f409f998e1c3a037cc9700de1fca020c8b100ae104c1998355005e01640118a490026140a00cccc70aae1acc5288019147100be0af81131c36104c0178339057a006c62c8c7d0666010402c87e30196015c0b38e0d049e0d8435385c708d6027c17e855c81971ebc0898e1b082600bc19c8c59057a09d400d8c7d0082032c4b288b10241032e089818d0272104c01783391c360af4020805900461f8c06580171c0a1d8c17e8fbb0c12237c70685be8197104c01783390226386c62c82bd04ea01cc02c809711ea032c2688fbb0d7e320a089c113074a010402c83d28227044c020416784661d6432186d71f76148c1478f808227015c1d2805908bd027e125809f0b0100be2098059005e0ab41cd402f805e104c02c806f01320b0415e8fbb17e2044c1ce843302ce069c44b80ff0f5e15f45fd84d11905059e0af8059082600bc03782c117e20af4089839d08660e946b98fbb0c12039c02087e3106218e40b3836105fa43343e685731065059e0af805911ba1f340b38b0282270164209802f00de0b047dd8099229622bc03884d10226225c2be8c82822700bc02c8139082601bc15e8d7305822fc47dd86090082008c3f180570c72205c84a80ab05fa0d5c0ba85bf0226059e5d68167174905d60af8a552212000a037cc9704ea01bc457402f882601640ba8273005d05d68188248805f1ebc132802f00ae237c87480410243016401185dd20a900be0af8059082615446b9833b03ba01040908fbb01fa05d4017810101f6005c3af883112b210fc0c68139115e056c0af85c700b2383401190a71ea21f341df87c9170a09445268555157a06642e1402f808204847dd8123005d05d60af87591f7e20c40d08b14805f0164017838902e900be39c80e700b2008c657802f02ea16dc38987110d1a1c5c51c875904a505d607380590f9a2e141d28253031a1d7c0d080168247057c530412180b2104c2a88d730352092c00b88e302060d74090812308361bac653404182be104c02c802314b601040db8fbb02ea092413981f111be092c19c8a3f217608345124175882609c419c855902be104c1388339042606dc7dd8a5b027205d4806823113b22944369824d00ae08ec52b424d8c12016401182031c2105d62098271066606dc5f88fbb0082005c46f85230a320be41cd8175087e106c321872704990be60db8fbb11be010400b8519082609c45f88c7d1f3a0932138c15f01ce06dc7dd860914b609c40af8a5b00b2008c31c87af01f628fc4f789c101aa0392138cbc5144906de0208413036e09741388c9705820e8a138c059115e01bc0ba890c84bb057c39c8a5b08260ce41098b750ebe1d8c1688a50836f01042098059049207c40db833884930e6c1f783a2836f057c02c84130aa235cc0208fbf14a21ce413282710582005c3af852701fa06dc124810306ba0d5c091811d1062146c2a98177003a0632124c059082615446b9802301f62704124881712b228fc68289ee836f057c52d8a570d9e016420985511ae61a3407381dd1256008c1aa836106b627bc4e08a150a92166c38986f1036e2af40ccc303095901062098059012e02540cc81a90342106407b81011f76479441b839d003615446b98433008238c417c82491fda1b747e9825d0e6a1284353424982be0922020c15f008209263d783768333104c19c81991f760a3c0d28b788333057c20983390426296c39c8199029a088462089d914a21b4c580419982be104c1998339012a025c01080cb0cee47940a4819904921d6435f86bb1e2a11cc1048c7d0736018c14e843f00ea20c427b82410d05082635387af0411092604b8021019647942098333067202543b582330efe205471e83610492) (ReplayFast.packedGroup 6 0x3f8a26fc5eb09c613e44f584df13de00f44f2818d12062784052816489bf138c27c89eb13ca06342f58bff007a048c4f084df0bae2edc1ae81071359138e19784e313d513e63b885eb1a2e27bc07e8f5089c7345c4f78f010bd5137e204892882cb153c0b2871d18ad12161858347066e02f44e04385811a1bd2161c5970a8e185472c8b1102ba11942f1847083b708bc1c241ad8a0e394c26f872881eb1dd42718778817f10fc00b405998420b0c364400f93be022c65683471362003c02c8a0700df0b8c1654059811632b405f89df068e26c400780590676159c37c804f0c6616b42a18ef30a4a1214587806f1f2605f450b80f50ace02a46b540f59362150c2d6804f0df212f430f80f500ea11dc50640f5839a147c341405988f618ca007c9df068e26c4656808b0676003c02c80f50596281a07ac5ad009e03d400b8567035a11ac0ed80a91dee2e0c2b041db8ace1e740ed41ad8a6e06b425e41db8f4213e2007c0bf141e32b404589df068e26c423d81db140e11f42d6804f14221b3c0548547001e1aac3488a0d0de62a1c25d846b0a5615742b08773226e13a4014400f8116277c1a389b1001e11ec0ed84f8801f02fc507808b13be0d1c4d8847b03b602a4503854708fa242c1818301061a003c2af85611176139423744f99cfe281a16fc60b0a1105ae0b582de81771e8405d420f8c2a083a209c3fd09f1001638b800480af104c02b45a18b6a19622c5c5b50c0900762da801c82af16d40ab40238ba2008a2bec5cb004515ce2e7802281c7038c01144cd899a008a2b7c5fd0045052e0a5802282a3054401144cb8996008a2b4c5fb0045156632280228aa718d401145518c62008a29cc62f0045147e2fc80228a3b17dc011451b8bea008a28cc6410045132626480228a13175c2c54503898e19e2122c8c1048900ae015850889f30d7436c42ad855a1682246c4090b550206370808086bf0d7455041838b36147a0bbc18302ed0b461688d808197032c09142418a920d7a014c029091903ae12084b28003000407543e7902e0f9a099c3570265128e37c84a287b720741ed4439805a1e92202c4051e751056611843880af015c20a42938dc20a4a278c6e90d3513463748c5c800f00ac0034077902a01da1ebc35322c10a5e031829686a30d441eb44a18db62d02231c2c51551015640e805488bf1bcc913429b86ce0a6a022c6db00890b8e37c913a80e701cc171443f8b3e3d5a219c83b02cd0f8e40483e2883722340ee4419951e0922054c0a9046509ae13584b4872f470c0b34337a39212d219ac7851b0109e68e5818c84c329a40c640f381e6093212fcb3515810166508805908f602fc81591c280b302fc8e186cf179232b404589df068e26c40ed8a07017e470c346822505420cec12f8a1700b2008c6b9854f09e1097e23f868d160e2aec314856919821f4205fc9df068e26c40458cad0676013c2d680f5017d067e3e98930817f08a40278396811732b419d819f06820d1c4d8808b141e02fc115c04f0dd208aa05fccad033e0d040458a0f068e26c44988bb9017e1f4a0f7c5cd0045022e0cf8341195a022c0d6c6f31419022e0cf8341195a0d1c4d88c0f03de281c0278a0b0116098450b8059004615b413c408b8116067c656853906820d1c4d88c0f140e013c0f78a630a8e35ac23d84b708d615841868abc811706b4656822504be022a130cbe91421097e656819f06820d1c4d88c0f017f02fc50341ad833e0d041a389b1067632b419a8c0f14c6039c0f78bc3140d067e656833b13be0d344d68261014a06b40cf804f066e45041cb91c304be0e865f489ea872f1ba4571822b07420e5a19bc26100b2203c4f081ad014a298c19d857301ce0cd2130c9df069a26b46078cac835b32b411489df069a26b412f8a6913d640fc8e1419f86820d344d680f706763ff419b8341082221120cec5d3004502fe656833b06820d1c4d880f7017e2b8c50740bf86820d1c4d880f7012e0cec05f8047066502fe1a08a0b16264502037c6f92276013c05f8a0b181e298c503819f03de01bc29585390cda005c0d780f7033a09840d6406f809e1be403784bb012e11ec5fc8d7a817f1be489d804f01ea150c6458819083602fa12fccad0df244ec02791c3067602cc12f841901ea150c64588191b9a106e29285230f22339c7c98b610d01106619d8cad0166470c12f8419228227946078b1313c1106637c913b009e2a54607819f0065097e656804f0df216b42d389e513c2097c4f88059094e008a12fc5a70b5a0294583422b845215bc12f8e6d188502ce4ef834d135a32b420c822b016510664ef840b069a26b465684192282303c20d44198032027a059c0b313be0d344d68cad083246a40be8e168167102c8e18059016605c48a0441993c2277c2058cad00463b044f8801922b60d344d68ec113e23fbc0bec6f92276204c0be417193d63d8400240b393be102c1a689ad195a0cec02c91410832106c059804f1916150c2d68ef3097a18c428e85251f263b942e6868302e201d423b89e68837278421189e488333ac4607440b93de36041a08a1487df1b3c35941a794ae2fa4528415f8f2a1e4417581a68253057c09443d382be35c21c4c15f0b5d0dde0af881086ab057c41f432182be171a17cc15f232d02ce0af80b2857b057c88442ad82be))))) (q (q (q (ReplayFast.packedGroup 6 0x1ebc35383e10032130417a809508220e8c1d78bb3092a325c0c881a102a10ebe24d86bf0672127432643a38dae24c4321906f23150a6609082f5003a17440908299012a006c3d783a2834317740d043a3812e0f841f482f915590bd636b807c852b005c3e988748133026429d875b0f2e1e4414a86e305e90e7e58381668343007411981a11b0109ce036871511be04843b0843482c304843d5816083432b0430f87cd077a20d4232856a82c300742ea82731b01055e2cf8382803b0684036882502c240740ab871500da05840e8801d096a3e2c0e88175104a1f846c083af051635e4126426f8a9233020b0c5d502ae01b441287150242058413786d70136308c0e4844906ba0d4c0ba818d060e2f440c8432f8a36147c03a41618242068403688250e2a150c375843506121e6c175816103220a3c1cf832f0edd0e7e38a828b0a86175429280eb08d62ef20b0c6eb104a150c3cd82eb05160c240288435065e167c0b04157834201b4412871502ae04842a186eb0b3e1e6c220868885833a6c00b426f80da14ec41287150eb61e4436b812082af0684036871504de048434686930d2a059c16085d51f163e3c36b81910e2a1c7c38e809b02ae00a45db42c18dae2094318809a84df06442a38f8b032206840368cc1096a0c240ba801d0baa2f420d0c1210f561bac38a806d104a0b046c081a104de005c1758c4e858314ec293879084df209431f81a9953a10d20d0c09b0dce02540d281a915b231040c68f3d192e318419d86050969055e630828e803b01b4412871507fa048400e81570b863fa41cd814b034201d4178826f0ca2005c29385210af906861fe81570736170c41285410342005c2a88227899215f20abc5bf00320ff44128fa10a82055c1d18151044e02ac29c839f0afa0f1c2648016844f15044128333067210ec21e83c7044e1a1a0a7c825029d007638a812100da00742df8019104a0b043df86ed05e6101449642c19f42150441282c1073e0f1c01f9170878f0bac1628796873f3e842a083fd104a3e6419c843d1c1e15ec34342c19f42209416082eb0dd62cc2160cfa10a8216fc00c882505821a1c0e484410c890b067d083fd104a089c21d8b1f12ba06a436b809a844f1504598879709da1b5c3b741579f4215041e383fd104a068413a815703e2089c19c843d020606a434341a185d60b043cb4157878e09d401f81f10d0e10f47cc401d80da1c5409083fd104a3fa41cd801d05e20bac13a8c590b9e0ce422181a10156005c01f8acc803b0ff4412844b039e072400e83fd104a112c0e481cf0c8a353404c8b7505820ce41cf81572295191641280170dd63232320c51b0a3e2acc4128c8d0f360ae433e4635904a154c318c1c9203918be29d85510d0d18065cf80168bf3150c60045558dda209417981c916622012231c739086902864058bff08121804231900e80db02840b3868d00da13042f58555154d14ae742823289a70af474940a180da13042f5812104923e3c7c585050bb21b5c050881516de08ca036c06d1f150ac6269810107ad0766190807b024501b62fe81d902421b5c2aa806d096a18bc59f82490c6215242db82b105720dc40a88559025706742b984ef02550dc600b83710b5217e20afc6090ab216cc33387d30a56057a2dbc5b716bd18c6090862f04923e3c053807b02e918be0c883770a8e1bfc3d1406d80da016a302c99d02e901b603685fd8a0a3e3a036c12103b21efc0364495829a325c24a81a1034a161a036c1d9126204843d7818d0fa61d6c1198249045217f425a82f911960ce40ba80e700d917f61f88c9b15fa05d45dc819083b30764158824884e71ebc2fe41eb8dda24b43c982c705820e6a0ecc1210f5615540f5852902ce18bc13983fd06b60ccc0ec8bcd020203fc2d98c97002e13340a584910afa2b9c2344273824209243d58d810bce1ebc13945299a86059a0f5c24903d60ac609087af1f1e0af400a41eb8c0a09340b383d30aaa048455e8b07083e092430d861903d61f4455d41eb8a9a2b0412486190a96186c15881eb05561fa20f5c6b90a961534560838b117e1ebc29481eb031918be65e81908c0b1f8c09087af00b917f615e87cc8bf7179c3838be08adf00d455d45698ade15a22fcc0e30745174e00c84b48aab3e3c2aa823304923a2c7c545558aaa12d417f8f8a8aab174c124835d07fa17e42f584c10aaa0cca2fcc1210f56174c75a8123020a2b040188d808bef183c29945d382421ebc2e945f5897e15f22e9c5d1031a36040ba87a1014e09222e8c7ab0241173e1fe839b1f323a742238c591f9915a62b480748b9b055c00e80dc8b97162467a8122811f023c07d910d0b65171e4c2840f0462094c19845c382a20e722dfc81b231916de2d9875d1e5916d66bf83208b67156428c80168b5f0d0c0ba455581ce03ec1cc81908377155417b41b5837606d43fa4497831a0974498824c879f011c3b183cf092d0b3640482cc8b57138c3d684e30f5e004c52445058e2e077227cca2516aa3602241c64f019912067ff89c4816b14142a78483118a21c405a80ec8433120445f88c50a52086421244e389c6279a125c807006647ac12544e389c600bc27c84df13de14268ad8e930bd513e661b87ab09be027c4f7402f8f5600ba271c7ab09c600bc4ee44e38f5627bc26f89eb2192) (q (ReplayFast.packedGroup 6 0x182430781b51e5e15cc2f480d7027205ba1b5c11d0e2a0b8626b8fff08cd04763d5800b09ae28dc5228ba91439002e2e887ab0016292a006c0fb0251002e3d5800d0016047214accc113f50476521806da1fe2aea006c00d00da167c1c188190a8610fc00b840f052a1a2c08e8af30fba312214acc350fbe46c2036c06d0016090e50e90691d8104d62a485df20f902664f091a91d8101b600688190a3a15ac3d6800b198e01b404c89df1d5627ca04cc06d001614743d682e10c1215cc008813907e2300c5b891a880db003428e881906da1f847cd85410a4215342a8811d002d002e0068307001a01b400590ff048501b650687ad1032002c28e83df00da32b400883f113ce0e9c4f3810b13f501b628e86e3045224c436387d31a5a0daa005ca0d01321eb440c829507d6002c09a837f04a6171c198806d007e41bc117853b0eb6325c3cb91790fb61a1a1bfc37f0d5d002e3d68099052a0fcc1fa83eb0a920de44f3891b143a187c5aa8bc501ce2d3c620910d00163b042188c97009204e473f87090b890a56183824284e30cec0078cad15c603dc0cf42439612287209ac6e3045223f442740998f5a206428e85210fa624c41b687e107a23e6c04c923f0a8204d48bf829504861af424f8271099613fa1b6c5210a3a2bcc3ee814b057e0db42b943df87be21722b5c53922e915363408687230215ca290c51d09ef05442a9857289db27f403f89e8899314e445c44b993d2396c4dd42cb9efe103c16544a99ca623aa006c7ab001912562a4861f17d22d545a78c1b0fd60c1424a449d8862126e0248abc83db065c0f6442d8a7215fa0c3c0ad030e10b2221c0f50885086e2a387e902ba07b20f3c1e704351256212800b19ad0db62a88016801b00340efca4b141a2b5c60189fa801b292c0ef85670cb61eb41b68cc7022e0bec24d8a0d13ce291448d87e70fd212541828a4307ea08d4359810d0e5210c44398549157a0034024449b83be0db41bc8a4505f6045c6638a0d14861dcc3f38ac51086192c445870f0de20aa4359436d8cb60db41c48467141a291424ac73d0e322f64182908507ea1de458c885088cf0e24522873d21150db6247859f0e9a1ba425441df943a292c3d6865b03be006c4f38341141a291400d858d15ae1c6c38c87ed169e0c147978471084e394469280d7110a233c18f83010a6238840fd41df892a04845258a1d05f6045c663825f148a1dd45068a4313ce119c3f68bd90d621acc1a0836d0842077a24ac121149628745068a4515ae279c2c68341169e1fb45ec830508620fac42584950712422a24ac235045626e459d804d01aa197222ec6091561116e2a98016888723ac3bc41878c42061c5e241618a720582024c30100910fb61f68dc88017002c22d866a888336244ef44298852282a21ec9e10c3e2112007c00f069a46e2115c36104550d061a0800e886b27844f88bf513d510a652083f113f102d66d580b4881b3b043f3860f14350fa6305860f144d0d96266836487c3285c1a589da825f065c09743dd85fe12d21edc93d03a20d741ed43c787fa398a1d7cbd910a5040e1fe822f06620ce41ae810284b71be412d40f9838a03e21cec5a7009e37e41ce42e7903a0b9c551840d12410ea62f28de10ac90dae2a9857c868b021431542ed8e921d1a173c81d23421f841768c34853b207428e87e0803f0e4400f417f85e62bcc40d82e6826f0744397881d053a1ccc27b8344803f169c027839d01f204dc00b801f02fe0daa07cc0f9073b169c59e429d85da0a748d04391809e1bcc29b85ad18ea329c63642e787ba0b9a1b2c5510af9060630785d9030108663a186cf0d621e8c5f4854b0a8e1534287861b0431007e5e5801e86931b3c71b4345903a30d434543298da21b3c12642e9949a412459b42c586160d1407942c1814a2fa215dd049000a214a15bc1dd06ee2cda139c0191405098e2d88a588037006c2fe41a188fa12e20b0c51d0af901b688582c0803701b40b081a10036167c409838304c60e4429d80468037006c26083d3003a04843d58d8102ce09cc1194239810a1a34287850b13121ae438982a903ca0ea41f8821b069208e421442738e3a1c7c3468ac10ade019c60187e90fce021428588350c1a1c4c43082a90d7106860d082b7098106860d0806d102609ca15bc01b034218241cf41a1803601b400e81210f5608cc0d088131582059c6c0871f0e3a0644260856f1b3e13020f7cc030969068600d871500da00740b0812103de12d415b81a109810ade11983d3180507be0c887ab003213041e985430dd610d434386810f362a742d682bb22f2005c2908ec103dd0a66071857283431ff422e875f008d047640c85431fca06841948797058a04720d0c8190a863f9417482b7023b150c40c87ad06720cc4129811d1229006e38a85d1024201b400e8d8105321b5c0d0839d012a006c04b8f8b06ca0e8a1cec7d312623cb400b853b11ca1e520d0c12105ea174409087151b021ebc0c686d70d4e01b404b8883073a2c9c7af84c1045e06821cec5d102421ebc0c682991b020ebc35f80bd096a10447cf839c875f17443ac84c10e2a048436b86a7012e220c3d7818d1b022ecc0d0c1a1074702f425a41a1812a174414c8d8102c2320420884950afa06840c842998ba2048436b8d8102c2007403687150532) (ReplayFast.packedGroup 6 0x279a051c7ad0f56002c03c80a10496292c050824b1ffe02d4051872d00160bcc37c881b16662b4c121856906b6101422785b3189615ca051c00b05e61be440d8b3315a6028c49687e1153a0b1c75f42438142002c17986f910362ccc5698fff198e02d4050800b0a920d6c1218b4d07d62b6c1e642ad80160f2c2e7413b8392101c22640c58572112a05ac59f027502863d5808f82421eb43d5808f0016138c40587e3016a331c06280a11c761df417f82fd0f450286005808f101602d420487fb1c622ffc27185eb11c602842a48219946e26e42eb8bda816b023c0058697061e298c5ff880b08121fec2938edb002e061435485eb146e28742a780b4811f1eac52587ab011d078e15682ff04320d1c72d90f707560eb41be83f907ee2f7c5618e4b0b9216440f18d1e843323ec10c89ba86270d1c70542ad920e27f4367868d055a2c0210cc68d04310b9e4db8e4d13c90b362ea8616811f29143d6808e8587308c372426f878e002a047c08f001609bc1618ad705ce27ec02e82cd022e290c189904b17d10c4e07d897518a216cc8b2858685cf3ad48258b36859b2ee418a83af0fd50b0e0478a3681f3169c474407981f60b0c07c897500f10b0e2d38a6c855b1d0c1b587e684df023c005841f0642246c51b89b913ce035413789fb15ae2cdc5ec8e4b0c361f446f98243071227441d487791bda354c32f8d4716e61c0c2a5843884df0d1c06a891b0ed219c472e82ff1c9611c421384311cb62f7c442884710da0eac0fd82c3001203bc732424380160d6c1e583fd11f2312c731884123de13f20dac5490bae39a209bc9bd0b3a28ea047c7ab14961eac005881d026e06d404781d106ba03ec5958c23187637fc807408f811e106c2c48137036a0584005841f04de0bec3d6824321ee37d43f38379032e1f4421f82a1062509be1aa808e848727ec2cd807f135906d6047800b103a0a3c1ae87ad162e16348544137811e162409b813b8486002c1ad881d036a1a042ff813b1756308a121c00b080a00fa0dac00b06b614dc29e81b48483446c07941b5984604ea0b0c00b103a14740b08539085a1a042758d2c826f16240058137051d023e3d5808e827f05644e1410785fe187c6608545026a33fc1208695027e0b6436f84c30e1616ec1c9408f9496041c2b3865b0016107c5228ad70f5a279c0478117198e290c3588be90a1e08ec5ec82af032e1f441378728811f041c0478fff0711023e3d689e7148a2b5c005865b17b22cdc0da83eb0c4604d40478b3717b2065c48d841f06f23adc3e889d11be637b422141bd8a722522083ca4b037a1eb452289e7198e002c40e8a1d0486151c660851d020e27ea09bc13705cd06f60de8a4a845b107c30f815d161211941f587d11e3601fa0dec1bd143a2b5c76041bd8f5a06d652289e70a3a002c40e8ad70fd20fac083808f9e36023a083c00b0796041a0b7c54713c1041e3f08b3717b218241f5857d21e639e2047c07f13f5002e3d5800a808f0f746a1400b8242011c0058597146d002e506800b0bd6011c3d6808b020e2b3c2a484e3146e290c2eb861102de00cc66386091982023c55e416f8bd628dc30885d7148a14b408b8a450a92175c2ae8a43026a2b3c8298cc719822af411d808f1bc21c0474b81b4820f1eb4023800b09c617ac3548107141a28dc07280d51372184405a8a1d17722322083c7e302aa0bf202bc5d70a5a1574305901b1b5600dc3dc404780161eb427180570efa0bfc0238cc7154e17aa05ac5d70aba157c305901b17c63b8408380b4808f0f8c1668763008d00de2f28036811f15242de808f098a012443b411d8bae183c26d81f30212023e2a4808e801b11c42188895111e0032005c7ab001502c62da8122801704840058a4a811f157c0588e108017023c1db811d0ee2002c232816f141615b412085970cce1164477416f811e002c1db87e703e633ec51b85d70b2e15243a8816f0abd023e04783b722f902de25280b70f45049e5838a38811f283400583b706fe246c08e8cfb0fd61f9c23284a513f60fac39c8751071e1eb4238886f13ce049c2b381bd011e26e2093c9e701160e3c43784710b2e3b2c48d8a1d07be0ab41cc810508f608b4093800917ae27440fc85c887bf051c1ef89e1037a26ca1efc3991ad6039c23d8333024e094a0dec0c717c102de05b822d037a23bc33643b780160edc3078a36876f28341ef8cc7076e0dfc30d86190c12002c3d6808b0b2e41a452189e70fd219d41f58087084a10c444988cd109600342ab86d31efe01344dc8577105900363588b0108f60b3c006858687bf0edc304811d07a32ce40808c2e876f0dfc30a8a1c86ff002c51b436b8c3618643f48219055e0bfc3e842e1a3a6487a106c5e50a5e393a0dacf2f0eee44dc1da866482df38442c188f2828f097c487411d8f5604843d5811c8273165c505411d941a002c26b811d148a28dc09c856705f6045c48d8597166e1bc425283051c9611c421285e3118a290c5e4838b043e157209cc00b09ae047417d878a823b1eac0ef87ab023a0de400584d70f5a0b8451b8a0d13ce165c09c85d51a8e246c522871b166e1c6418284a51c96183c1c781b51e5e21e41db80d7028e05ba09cc00b023a08341b587ad05c2283426b808b146e279c3f083a51f36136426384d5148a1c6c59b83051c96))) (q (ReplayFast.packedGroup 6 0x1a3432488350f7a183442c850b0d723cd4389406b8ee200240358379046a032c0b183931a320dac1bf8beb023a19d42528471010e10941c788951126231443780370ace0f1c3468abb160e0b3c1f586b9043e3dfc1c5855d018e0db201bcbeb06be0f3422480891ad61f9c01b86ab016d058e2f38b7b15ee11643e68d410512058c3de89de82c7179c3e68d4108b22bdc1bc8e8b0e02283c84f868d0e96302410c406b80d6279468a891708521b2c505406b846a05143db82a68013107c004837900d6048c0a381631472279468a8a1b064601945ea8b4f15d6192455e821b05ee2b5402441af8bba2f440184163801201ac0918147083e1dc41fe84d90bce2dec10787cd051227841d283c103a6095c03081af02c501ae00483ab15d6245c68a89e5083e049c3f4819709aa01942dc8649071a21fc0e183791d6a22c41088a9300d513561bc859b04210eae06283ab06d6302455d83eb08eb057c07791ad1f421334248847508d10eae2f387cd074a03ba10ccabd09aa1f442a588c705562e6a077c3fd1d6a0862004c41f01de002418983ab1a3213f610789e08757048c17f80bd06d60d7c1e690731ad50c4e608820f13e903be4f28d15009b02f44fc4009883e00244818d1913d227742f3859716f614cc6eb871d0c3237442c88aba8013013405e836b0b2e2fac72e88a9010e0e3c218888910de212c004404d876e3044135890713fa1164346827f0c3213543e68abb117a109c38082af1de21e8a004c235009a0bfc2b3823509460db472d831317be0eac077800903f5135663c81d309a913e633a841689b728e41b189ce8193183c2ec80c915b513661b583cd160d05164ef89e51a3227748ad814522b9135632482b489972fac0f6cabb160e07b44b8444b87fa3ad47f4839b1896075c225415f916210148f8400b8016057a0bec00b02f91316005858a8987002c27c448580161212205c00b0815069e00581a68167002c05940fd801603f225bc00b244512b600586fa815f002c05744a98016163a24fc00b0b4912360058b5a88cf002c5b3429f80160a7a224c00b21ad110e005853e881b002c82f42d180160b421f4c00b1e4d05ee005817a87c7002c82243df801642ba19ac00b06690f7600591e087b7002c8b143cd801641321e5c00b22cd0f1e0058cba876f002c8a343af801644821d6c00b21f90ea600590b08113002c0444399801638b21c9c00b1255093e005824e836f002c0db437f801628521b6c00b13810dae0058a5086bf002c51243198016181a0ddc00b14a20434218888f084a233465d8c09059e25c2070c35d01c1034655e80d1037506ce0d98901056909ce0058272862f002c8414273998209ca18ac00b14910c3e75b89f485b71c842f087c8854f002c50a8a0321fa0bfc1d38c0319f646ac0dc82a70a26227474682da861b153c30f8f06858f0fac63342ad839e023a14ec54312990066005801884df0abc10a425b8fce065c455824b87f602160428df30885090e2a38b4f095233540b0422589a20b1200ac00b049200546c0421990923fa2108c9b71d6a27e20fbc5e7061a2c820f8c15d0fa104ee1798603104a0d6c09d825b044a2dd401f8baa836b002c17f85d2835717542ee85391a9205fa0cfc98912e22aec157864683330f0463887cc82ff14e42cf854322ea1a0c2b9882522f105860ae8704818b002c0cc40b58a721602047c3c90189015641282f306b604ec0cf403382a218d4711832e80171eac3d6808f0ba200cc4e88055016a05fc0b0891b13ce06ac02a830f0022196c00587c5074a2b4c26a82ff19fe349c18b831903ee17cc01485991ac506ae28e800b103a0a740d58af3039e18bc611844b04220bac22d417f80660b1490541618a3a002c2c48161127a0a3a05ac0b500aa30dc52541498392112205ac0b500aa0f6c00540b5806627444dc8055016a246c4f389fb0a92166c17f8b53060e041c50e40b5937200cc028800b07fa23e44f385490a86166c06a800b079620745ed85d50b7e06ac57985610422073c0a4846b173e112c00b87870a4612da051c60f08ca2b6c2eb863680ab1eb43d5805481431a346f784ad0e19015600580a1016a092c05183cb00aa28dc0da8a4a8147028405a824b0066028a097c5890642172c53680fb06ba239c67140b58016028440d80b507960ff447c826f055a0d740558c4b06722e7c22581f105e209d205ac0b50242002c050812f081238e474c84e30a921d7c1af8218825f28dc5258a630066002c20f83e900ba27d42a7840d0fd61d4c3a8812f0fa102d605080330bd60154051c05d00210156005881b07960ff447c82ad029605441ae8af303aa16fc22582f10ad100ce3d580a10016015405a800b01420bcc051835b0066289c05a80a30142002c179835b00660b1c0bf8cc70f5a0284121854f14d61e8a019c00b103600cc2048c69091905fe05082c70bd605fa187c00b07960db414e42958c2a2d5423d8bbb0d8102d600580a100aa0284163800b06b60bcc40d8295016a28e437c8b3315a615c45a642c79fce002a14ac7e300163f9c0bf40b581420a54050824301461eb435480b4852b1aa43f1817f801610141ad82f310361be4599892d15a605fc5a6844f1846312c6478b590339090e005835b07960ff45a640b58fc602d450d91fb18a102d6663854f052a) (q (ReplayFast.packedGroup 6 0x32c449789f1002a285c1dc8087144e0bf42c68b6f0f9617c4346871f04a220d455e886d110e23641808303009211f45aa8575032a03b4316815311221b4c0fd4087801232c44f880e5142d005652980150d1a276c3698021144e0bf42c68abd06020c0c3a7889105fa289c658865b00e6270c0b980d50fca17bc0c584390f6636aa01cc06b0012031404389031a3227a401c89e102de16344bc815d0196277c33a8dd50e09032e4f48379083e00540774039810e27a400480391bca1a344ef85390ace3464481865b00ce19d43f487e707d60fd445c87290252142c287870d0e261ae412881e510c9021e03583790012032c06b8087123e0dac5078a1f0772040e5ea87cb0e3e2d3c01a8656810f040c1c9837f06be367c3468e7f06020c0c33a8c1b033e191c04386d30d72224c0f341038cb61dc408183b9028e019453d8b6f0cea06e4274874b0c922c1c20b8251106a15bc1ba838d0da6223c43088a110fe08e40e08bc08207242c50380a917aa1a343a58d9f1cfe0c0418180650c92086c15a81a10d7103960d58b6e81af0024062806b0a72167c6a48383085a02d40bf843f090e0cbc07f820122fd01062a18040819701ac00480c50196247c1b58021143e151c5ea858d169e0194324815d056a018438286b511761fa4155807313761f94552846f0d261c4a065c0c5001201ac00a807300720a3c1bc841f01960d8c53b8d511396481431486270fd2158434687d1154a0aac3894073904a0c240e8893d0aa2154c1978073002d00560a786ed002a3e8428f87270c8101ae03580cf996227c4063c0bd140901ae03580b1831a028e25a8083817a3e3a035c06b0012020c0518d1906fe30441d683a70215028e8ad80a3120627a44ef89dd13c205bc1f8858d03d21f2c4548f0b02c1028e32d80bd22b627cc4fe890713ea2f5425b8d9f0f9617c43aa8287050622cc0a981890cea23b2041c0831a320dac224808f9f4a3042041c0c50106240c4f489dd13c205bc2c6808992f205744548dd70e09020e05e8825083e453c01887e9029e0bcc145835b07d605ea035c009007201ac29c8d1906fe304417f83a71cb622e41b6406b807201ac4f489df12122772035c03922b601ac01880bd0f96019456189fd138e19d4369841680d700242cf853900de05fc21685810a36147c6968e7d033900e60048021018900c605e89fd06c6271a010c8250a7245d4010851f0e4d0086412853922ea17e4178832e802b0bcc0a788251f4207ac39381cf0c5e023a005c8250c5e308c226400980123e3c005800d857a0052005c0890013002c00689e51a2a282c742800d1a2a27940058a0b0772290448b8009018a02c45b787cb0be202f436589f903720fcc0108a1b06462d3c3828427116621ec28181c0801b002c00480c50072020c307800d1a320dfc2cb80e50bae116406b80cf1c222ebc6a08141021223ca006c60f0bb2028c006806b16de1f5c48180308147176453180c718ae2dbc18689e08073002c04180090072031436b80a3023a01740108c108147002400580c50f6e008405180b78bce2dbc1078a0680431b5c18e8559004100e6005803901071e3c65840398016031400486d70106047401c80088147277c21189e081071edc06286d7107a3c542f387d318721f340a88b2c807326142d983d080170024062800b13ca345448b8a410072020c09181af1435020e2a48d150bba3bfc7838609010501ee2ee854911fe157a01cc00b1482245c68a89e5018a002436b80b1017a01944fc807b14360c8c324815d0e0a0a84232860907fa00843e98103002e190c05b8c968043054441c80210255002e20f8009018a002c6588d19024e165c07280d506da028c01c805a824f002c658841f018a002436b80b10f7e0174608807b06be0f342248b4f15fa11940f8411d852a0d7a005c41f0012031400581d900d7031c497806b13e1002e062800900161b5c03d80c50dae0ff42f387cd074a3fa41cd81510b521f4c08180170c8602de24980e280f72cfc2db82b906e202542ac807a801702dc02e841f018a002436b90d904d60edc5bd8313018e1c540058082818f1764307818108b236d413f8532816f0024053c7bf018901ee59f82b9002e05440ce857302ee13bc18c400d80f60c82004c0b7014e0024658878f148100260538009001a28e44f28d15122e282c4e783b90da61f342f884f9206900363b88009014e01742cb80c706d60dfc6a28beb023a19d425286d3006e0f1c3468abb160e0fac304800c818f165c2f38163096d029e0048771083e029c5298cb1148224bc22189f113b61b4c03287c90f9a0a2438081d3157a1d3c41a82d90bda166444f82dc814f107c004805d09b6002402e841f014e0dac6a28beb0da607b2053c00900ba107c0628b7b018e029c4f480ef86c62712053c41f041e165c57b8c7901de287c4e98eb5106a26ec06a83ff014d03be2f387cd074a165c6a0841f1df224dc077855d0aca032c75a8363240903be38a846b0d4e1b340f640cb81aa0d8c4d540c780ba271c1b1920c8013002405bcf8f031a09240448e8b046502261248f8f003a2dea035cd05006100260048a531962290422189f11b1e2dbc5028a170f9a0e943808abd01de0bf2004c235001201ac51c89e51a2a245c50583b916de1f2c2f785f10cae19d40dc8aeb024e) (ReplayFast.packedGroup 6 0x5421e812922b603942954033818a002400e803f104a01bc17a840700aa014436b8543008a00cc0a68c4103b602ac7f4823721f100ce00480c5003a0154037803f002a02c40ad80331962049c4f84033802200cc0638f8e80670a3c2a48033072634641af81071a8900ce1478549006602f401689e11bae2c2476082b302c100ce01989e10bba42f2058c015018a002400e803f104a01bc17a805500a2101c14786d70e4e0a742fc82f100ea11dc75d86a7002211ec35f81f50672039c05880c0818f18140c640c19a320db417f8bde81631524019857513c101be41281d106ba24d40378097082901be36b87d3002e1b0c321853b045e124c3c891350e4e036c3cc403f803a002401f863b129100fe18e80c4806702f4483807a803b00fc0c6801d004308cc0108f8e803b00fc01980150012031400e801b831a006c0ba828f00c70354031401b8dd6150c412818d127a006c2008a9d01621e4200dc3090b5a1bac2a181910a9e059c2d0801b0a4612cc235806e81630d7414b406f9f1e17746a1856306221f3a031ce911f1d00fe037803f002a02c44f88d1913d2277c4f085dd0c3e2f5458490bd16aa0fcc1fa8062816302c46588e85142d02c6058839306d60dfc1af861f1612367c26187e707e60fd423e86ab0862012473f40b19d0a02c2020c6eb0a8616b40208633009e0d84292867f1f2601d40e683908163242c054807a815b07e418f406f8012055c037409982021044199406f807e01bc65889f1142e0ee4749801480df00fc0198379002a01bc4818d1913d2277c2ee85490f9a1f241dd83bd0cea1a840f981b308e2139c26e81090f6901be004859f018a1bac2a1803f006600540378099015a094c02884bb0916121c00b846d10ad02b611a80ad06fe0db42a4859b01aa1a345ed87a30bb60c0418185610cea1a840f9843910e6114c35c40ad8bba15245ed8e85136101be01f801500de02661b58e85141d01be004806f006602646a286d301f62cac00b840f0672084c1f140998012005401f806f006617741bc8b6f06c6272201fc033002a0024062803f13e2007451380990aaa153c65885430dd617742c690bd17b611ac4e180eb08ba0c2204cca270a9e32c42ee809917b6270a04cccb10bba1bac2a18a270612040c2d0852301d611ac85e401d8066007400a403f8066005400480c5013234644f480c1007d0076004801d018902660048033002a0264062801d06be187c19a854906d60e4c1e380b11a8a1b4c55e8c6f08fe11f430980ad0fdd02c6412814f05160bcc7d080b10e4d0076035801c813300240628033002a0264060c009018a209477f87150351026600e803f123e026450f403f803a209420f8379007e3bfc38a84631d820d8c4e5403f904a053c14582f30c063e843938739058e1fa200ec6eb104a007406080c700a2034c01f8fa108764872063c01d0b3e1bac2a18825097619fc24584c5002e0bac156403f904a0c240e88b9f007d030600e859f104a053c1798603098a073c13b82ac80d70724412854300d502662c681ae80d718ec6094033806612d400a818d05fe14a2031cd9f08fa0302019c015006632c44f88dcb140900ce00a8033023a3462019c00900d6175400a803313d2457406289dd1206175441280990da627140a782f30516131403180b1839e303204cc7c90f9a0ecc4548416806702f4019841f00623014145406b816202644f8806b13b9026604c80b1002a03b4063412986be0eb458440c7818e32c2076c0ed023b042c60840998162002400a893d023a02644f8411d823a32c4093ca05133a270a08ec11d05fe02f41b58cbd06bd04764fa914f1d8102c600480c5002a00740588d1913ba3d544ef40b1818a002400e8015006602c4085c2ff01df350c1b540b180120054062801d017a00ce61f8c10803b167c2a188251da61a040e7803f0e4e0bac2fc40158012031400a801d016200cc04b815105f2388c19784f6816302c400ec0c5002a002400e810b006605442a98097018a150c27b851b0a3e0cbc393819d01de014402284ce81df1b5c10288830d4d00ce08587d300661b5c2a180ef065e0cac17282ef20de024c1c240ef8a860474028804501dd047608e8985002d04767c2855106ca088c14c410b8216071c0a88553012e150c2d684a10d06146c267819c8217150c2d684a101df024c077403382161004019410b904a1b5c3e9810b039e0472085c8250dae1f4c085811d8e4e1e443c985411565042e412851f079218bc3004103904a053c7d081e081df1b5c1c28370803b033c00a8009003a27740de806b93c2163468c8dd713c2240c0b78bd5169e25e40ae87050b22343200ec01500121dc400e806b01de0e4c1bf835f18220eb415383a719f6300c60d82ff235610ac289866910f6040c1b6854518322e5427041038cb6041469281c081df01ac0048015003a03b68ad80e5817a241c4fa810313e5035e5a7875480d700240de8014803b031441286d70a86024c14880170392154c343851f065e1c9c6dc4015802a3e3c0c6801d0466008600d8a7a803b00540b384c1031a01ac00480c507a600840c8801d00e6021e0438174819711dc2398fa121f23be40a5918501c5021e2a3868d157a1f945e8870d06020c0c2728455087100e63e4870d0baa17d200ac06b0012196c062803914a6)))) (q (q (ReplayFast.packedGroup 6 0x132012c033008a0024256804f0ace00cc022800f00ba00240db84ad083e013427680250895013612083290e862b143f3861b0c3201347378c79086e429c037404580ba0024256841f149a0d8c4ea4033801212b40078033068e26f400289ba80670024256800f083e00cc0229037017a39bc64990a7011e341c51c841914361f9c313809d8c521f4415780850d661e7c0cc408f801e40dc00490a7192639bc20f80bd18f20ba403bce4b0d9e1d0c5f48437174e186c037c2d90fa222fc1374045801212b40198045009f001451c404580660314007841f000a26ec2ce80bd019200544fe4033818a003c004841f147604dc05e80c913fe013c00ac3fd02be00cc8d6400f8012003c00a8d1919de01bc204804506d60ca481f900e80df003c0048015095a12a41d487e71d6a0f32026c6190c36198c1c387d0802b013400c800f009a137c16285eb0592005202dc0bd13fd0136007800900ba12b402682c513d227ac4ee8eb50581013600484ad001e0174082841f009a279448b8d07147228ec20c8211139e1f9c5628a1b0c52189c3e88e6f215a184c029c1990109013600484ad009a3ad40298055814a0e844f4405380123ad45318c79020a107c00780531cde0ba472583290e862fa45d384370c36243c4e5857900c2085c462821480a70024027c85319b5013600484ad001e45349068743158a2e9c1f58ce321bd003e00785eb09be01e400c804d1a2a30441af82ff0a9e0b7c3d1404d80a60134379804f017a129c4fa4053817a27ea007c009095a003c4f489eb00f20b02020c3cd034d00769198a1c801f0024256800f1d6a136415d8cda801f08d4004800f1a2a0dac6088cef0d1a2b1436783f707f206ea00dc00914c6051c0328d07143628ec20c83231cde02140b0400f883e01e401040098012003c354801b003a0634119849704ba0cfc39c87590fa6093404e81750982232c20881ee803b002400d8271001d006e00d800f00120154079801d223616bc0c6401d801e006c03780c48037003c35480090036022c1198497031a0cf419f87590fa6093404e81750982232c5dc83eb06ee1faa00dc00f15e2006c004800f09a203cc0c6834302ea0cec06286d7003a12d420a8fb703b61d6c89a84930c85007600d800f09a2063402d84c08037002400784d101020902007c009001e138c00d801d06820974119824d067e05f40ba401d8036003c271800900ee038407982c50b5d006e004800f09c617ac00d808b072e06d46a1401b8012003c40a833b0c79003e004833b00a6003c0c6801b02ea0d0c19f824d04660bcc062814f0dda0a2c412872702f6073c611818f089d006e00e800f031a014c004801b04ba0104126401b803a003c0c88167031a151c00d80739f4a12d200dc053018a003c00e801b00e5003e02980090676023c4f889e9013e090400782f3104a03140a780b2813f00740298009013e32b4020c0410189027e0298593011e3ca44f8408f80a600241628341011e2094179833b018a053c04f848481672aec1f5817b0515027e1fe80d8811f209417981ff03c20744611818f0dda0312029c01d00a60ddc1cf84c080a7002400e805313e227844f28d190116107c1074053803a00241a38053136626dc4e18b131375014e004801d00a632c45298a4105fa023a029c01d09b2002416282e30116014c11080c508be007413a804f0dda298c04f83fd00c602c61cd8c971f42054409280e2813f007404f80a3817a27f204fc009017a27e4831808f83ee2af2031c14700f5008605e831313f1007600e808f031a00840c680090676034c0ba834300c60932047c01d00120cec01e80d30482018e06285430b3e0a2c01f813b0d46082a01ec34101650076004801d031a031401e8175067e08cc047812f00c5023e004818d02ea0d0c126833f046609247c7808f1b1e0cda019c4cd006500f600e800909820cec1e98d770fd10076004808b083e00f400e809f120627c468c89e504f203f42fb409f803a002401e834706da23ec190807a803b031401e800901160904047833b05e6027c01f801d020203fc01984cd080a005a04fc2211741007600e85b30b0d023e1fe8474807f121c2458c23235900f6004808b1d6a00f42519208807b002404584a305890076045897502260b144ee4009801217ac00e803d09a63e3a01ec01d001200f4241803f0012138c022801d001217ac00c8c3e807f002401e803f0eb20f3c352403f8012138c01f803d10260a14608810b0bd500fe01e801d0012204c1428508807b007400485eb018a00f43ac864308f6023c01f835f20363452047c0c50012389401e40458bd60d7c1b5854f0d1a09ca01fc02f013d00f6004801d09c617ac01e836b0d1a1524139403d8012006404f401d8012138c00c80a300122bc400485eb007a152400c84e3003a023c1b5401d8bd6152400c801d01c200fc17f899d157a26ea01fc0cf135d00f601e80088067121c641401d803217ac00ac0bd158627e44fa860b02c9002601f801d002a002406280330162031c14780db01d6094c02886d703b6150c03e804508222ff2075c5490dae20f4072c2291e2a30e460e833881b715240c8835f13c226cc067c5dd17b5031e058801d018a002436b85430b5a128403e80f7082231040a640c1907a3c541b08c39188502c601980cf007e) (q (ReplayFast.packedGroup 6 0xa4010805300b627c202ec00913d62c2c481801f000601144ee8025037d016e00489eb138a1b544f089030006007c32d858d12f2090c05c804513b9014e00f80290006002402980bd008a2812024c0090091014e00480290006008400f865b008a01268548009229a01fc4e38e6f0daa241c2c68065048501161ae81d1163e10542098f991f4208bc28d8365226900fe4bc8160804300847808003037a007a01dc87d04aa1f9c3f5810f03260bb2010c003018a00ec004801f13d6486475a89bd014206f200fc0211a2a346401f836d00de00240108d1519de12b400f8ba906bd00fe0018009004233bc68a86a9018a35fc36d8a6306be112414a8cb100ae17aa010c03f14c6008426f80630bd500fe0108155000500c611280028043007c00484ad083e008427e89e48047000c004854f045900860018009095a007c06280bd0062008c01f8051008a0082011c03f00060024256801f018a298c05e803100a2107c0648021883e1b6c01082030196356425e85171a1613d42be8023034a081a01fc009000612b40db801f018a00a41ae841f0db600841fe8b1f082a442c0ed913508ae11cc08f811b07b23562018ceb706f60c3c60f89f88053029c001401f8006031400484ad001f08f439c87e70c12123c36d8bb30d3a161a002ce6f18f2392c2388dd305b1000e0028019000632c400484a90fce0014677836b0d9e007c0184005800600140048d1918220ea417f8028800b001400c8003001e0d7c002800919de32c4585803199620de4677836b0d9e107c0f6400f800a0024001800f00f612a465880310fcd00160018d1918220bfc00280298bd6000c0774005800600a41b6800919de0dac60882350d9e003c32d841f095232c43f387e91152065c018835f0b2a2c2c213889d119e00140d68530806318242cf803f0afd00a6014801900520de4004800319de0dac367841f19623ad41af802f961607b2014c0090006023c00783e70751007e287840c8007007c007800313d20b141a380531375007e00f805b00060d1c162800f016600a447b813e8053003c00180b3058a23dc5254005a26e05ac3bc4003803e01dc01880c5000a000c0178a528007000c02e8005143e187c3f3800905f5000e00287230062017450f8379003e107c00482fb0006274c36a87e716161fa431487d1054a2fda001c009001e0314002872305f6017450f801f0fce18a45ea8e6f00520f040014029846a247c32d841f071a21fc0e18159004e26ec219882c800b0174018801f0052031400283250d9e0b6c737802f144e24bc2a782f70e7642b424d40298bd602cc497805d144e01244ed801f1cde1b3c03283810b1a018445d873b1bde42b4014846f01e102ce002801e814b39bc051c09f0e86096a024c5eb003e0174002892f144e08d473786cf0702163439d90ad12f20dd417b8889009239fc348802903f60c6a03dc4031bf5017601880c5003e003c75a805d137601ec050c549019d01ee75a89bb005e294c48f865b083e166c06a8065013e21f412a810f01ce167c05a405d80623ad400780c5005e0de400f865b083e1b3c737807b01460c9416d805d13b6270c497800904c6428c6f780a10606034202ec743158a1a843f386250fa20abc1f7879f157e0ad4431805c8147003c00f803100f639bc75a80c5005e002429c8005125e276c4e180d5070201946a982b50bda2f6c2ea857d097e428c4b4409f9cde0e0403282d8813b065c45588db068a0fea03dc6cf07fa40fc5b240318062007c03bc9e900b7138c00289f0806300c40048aaa806300c400f800f0bd6196c20f80a30d9e02f47378ac313ea28145858743158a02743f34031803e003c20f805b017a39bc56189fd00620c9436782db056a218416c88ab0cb6107c02e8a05102e102431c87ff0e721c5c11d82a923a901763678743158a1f9c312824a806317ac05e80311409016e02d80c5003e003c02e89fd07d20bfc0ac84b880bb08d420f86cf05b602f47378325158600145028817081218e43ff873917ee0a8c11d405b801e14e445c805b13fa0fa417f84b880b717ac00f80bd000a281200fc009149a27ac00f89d5018a016c1bc841f005e01da00fc00913d6003c02e8235003e002449189eb149a003c32d841f017a27fc04789bd01aa01ec03285eb14b2027c510906517a22f543f285d5014a11bc42688bb022a220412a40a588a211f46d585750c12039c14c82212365027e1ad83fd12a2057c266836509220b34234408f818a0564007401f8012007c20d407786c6296200fc009003e003c03b83e714b101de0048a4d13d6007c02d837913aa107c1b1405d868e26f4029c159018900963148cf8803f003c00480c50336002420d836f03a21bcc00f839c801f009468c800f06da34540378053001200941b58cef0d9e345420f84ad00ba132a029c0251a32003c1b68d1500a601be68285ea80a7009468c800f018a0024677836b1a2a107c25684a917d231441e6801503c5013e03b8ac4808b17741734025804a137c02280bd003227e2022c025008a31942f54045804a17ac0048a3b0bb2006488f4025801212b4012803382e227a2012c009095a003c20f8033048201740228025206e39bc64990a7009e341c51c8419139e286c3f38627215a18a430980530fa1013e0078009083e0ba4026c743174e) (ReplayFast.packedGroup 6 0x3600284e3001a3a142f5400d800a000c271837f017a00644f94005800a001e0018233031a3e3c004850514f500160048003000a32c44f88a17214629ea002c0050012000c00383931a320dfc1b58cef09521b3c56287e7032e0fcc006844906be367c856849c801b00246778ac50c120fac367865b0ace00341b680fb0b460ce44348584801b000c1bf8d19001233bc2058ac507e6065c367859b01aa005400f800d05aa0ed41a48287063d007e2cd8197035a03d43b9842109ce2ad200acd25026a1e7c23c400d872618345e44007800600f400a800d002a007c002865b000639bc003891f141e287c1c080d6800f39bc3a186cf158a1f9c01083b916de29ec33a84c709d2019c04f87550c96001a010cac50d9e02f4001890b140e02a44bc80a4803f001432d8009000629344918a1114420ee46cf8bd516de1f2c2f88755183619d400dc8b3050e109c0a98f0e802b0024019400d800a000c006801b1cde005448f8a0f13a61b2c1dc81b90702027c16b86d5006a0bb458c8778802b39bc3a186cf158a00541dc8b6f14f6131c274803500ce2c64003c10d1c42001a00ac65b0029006e11a800d000a000c05e8e6f0036247c50789fd07720e0403382cb09720bdc4dd8301110e07ec0a9401b9cde08d432d86cf158a00541dc8b6f14f6131c274803500ce0434003c0071c3d005656286cf000639bc05e890b00ca028a006c009000628441dc8a4d000a019c7428b6f14f619d40dc84c9137a0bec0a985030fce0a1c42c88610472109a002c0051f1e000c00640058036000c0458009095a0c848538005002a34641bf8d1508ce33bc25484a5060a388478682e11592156a00ac2350006022c0048321002a0de485380690da6007c4f289df13d611041368beb02f200d4562401f8006094c190808b214e008481a8e6f0e862b145f4872107d60cc410983ef0d6e1e7c0cc860d060a013450540058642000c0458009095a001468c837f1a2a0dac2338cef06da12941828beb105a109c7e540058006022c0048321002a0de48538069000a09844f289df13d6362c4d68f21086e0c142fd40058642000c04590a7004240d473786cf0e42001450589b713321d543cf810c800b2b145f481971cde31e402783050009006e00484ad003e006c00480410959007e00f81050006022c00484ad00460e4c68c837f1a2a0dac67784a91a8a1b3c56287e70b2e08341f983f50c3211c421382e1004d008e00480231b1603e2011c0230006022c0049035004239bc3908029122e282c6838e210fce141c3aa402981f2000c0048e8b1a71008e00189c91d16273a00fc009095a007c020801b8012015400180b700350086001800914763a2c508401f8006303a00ac003001200541ed836a802b000c0458145017a1edc4fc4003802a000c34b801e8007005400c80150bd6000c0b3801f004206442a78073031900862f58003031a01ec023401f800600542f58f8f049217647c780090a0a1f2200ac009000613040ee8021002a2fd40c84015818a007c00a86db0ce500860108029002a007c062800900461b6c1fe804500a200bc11885a9213100be06583fd0db6230c0588c7d041100a600a81bd003d008e00480030f7e0992010c4d1003f000c0c6800903ba130400f80830322059c0908015083e0084194802e8043000c0048f8f0a0a06440ee81670e8606340ac8086803f002400181dd02ce13043a180151f1e007c46a87e6803f002400181dd0e863e3c29c85050d1a00e200ac0090006130415b8009000600840018015031a3e3c75b83a2802b000c1248009098207740b38743003e00240018015004309941248f8f0bce06dc5c4844a802b000c260800903ba059c3a18249002a007e5d38190802b000c0628249031a3e3c2f3807902ea2fcc25a8d050029000e00180210d2e007a010c003004234641128022804f091416982d8804700240108cef196200a46a2802706be2c2c68c807f0752000c062801f083e0cd4224802302ba01141d7846b0daa1b6c03787491be61fa43ba82af0e2a33a411f402780060084658800f801e0312010c003004e008411289f08043009c0108009083e00c448189eb13c200a4120838100ba3bfc74981b1022101262a88537165100c601880278042002400f865b0006107c029802713e229644e1892f144e165405e8a051cde0bf40b980a1013e1f9406a80650702175443e818b00c2070c45d810f08de039c2288dab07fa310401dc6090531009e0298029000603140108009003e196c013890313d627844d689c50b2a1b5436d89790486366414087391571009e0298021004e0a3c06d85491622008a013c01f0cb6008401480530092002402d807f0006031400f865b083e00ec737828f214e107c36d80cb011e018c36a89ab013e2f5443e802704aa20b2031c06300ed023e1e08c7f18a61f2a03bcb0b00ee1d240424077883e01be3e88bd880c706143148bbb1f8900ee1478009214e01fc4d9809f01aa019443e803b04aa027408787e9032a0bb202dc28f0012429c001801f0cb6107c51089bd13aa41945ed87e501aa2f540c185d507fa016c0b082d900c2119443e88bb0c12095408780e7188211bc228829880b70efc056405380420024029843500a6002402d8f0114b1016e004802900a6007c0e880210cb60124279841280a7))) (q (ReplayFast.packedGroup 6 0x1c2568a37003a001c2568a37123627ec202803f0a020c5472e8011837e2912005c00104460242003c00f0016001c01e801108c20f84000833b0dc216b4049807d03b61b940e380f707d604c406e8489180e1b02008c011001e002c003803d00663e5c1f080270696083c50540118002002c003800f067600f42308ce100b2107461880fb15de0042021cd45069e0db2003c00b000e00043d7800f007728341a589d0800f002c00380010f5e00240074007800204cc003400993720d3450640078016003c004800700670dfc1a58d44800f003c005800907c200cc00340279392108c4e74007804e001a019c001001e118402c86c918623522004c00b001232c41d68033079a1faa019c009001e002c1bf834d181e0db2004c0330016001c01380088067002c0078033004228341a689af1e9a26da019cc0f001700cc01d800b0042003c0578efe8077003c005833b0076010c010804593a20d3c4dc40438002099c41281d1126a008c343851b065e0f5417881428047154422d400b80021ebc0098eff000200ec00587af1495002e000800f06761ebc00988250c060a2c39c800b0fb20a5a005c0010016209462388a318461544011400b80020bcc0e884990016146c1ea40238046089c000829b018615ca020c043000100fe00091f107ad00e65a48000801f00043d7800f0629004600086c9184208bc04680dd2195003e00087af002217ac0078c4c803f1db400040118072077c007c00f000617ac2d58efe801f000400785dd0f5e07f2007c0010f5e003c01c801f06aa429c00981fd210e00445228a4b076205b439e8b3717b20df41b9403b8042001200fc02100263bfc000800f06d20b0c01d80390026421c3e485d50022246c1d88049095a0f2c89286711752007a01dc5191a9100e6000800f007200ec01f84f1019900fe00087af0076003c01c803f06aa0c1c00990c70bba010483b8a0480831f2c0b6814713f63c5c1d88a07004a151c38284650ea609a201fc001001e00ec01c85430dc216b41ab807d03b602540e38a8101ee30c4098868301ba175425081fc807b235c00040178dc21f4c04d873107320bac1788075002e13ec1ec403b8072003c0108001104a0d4c37080130f960e9403e8407029100e6000869f001e008401ac001010200d410186e103fa004c2ea8eff18ba014414983d7015604b42b940358dc2123c0008b3f056100ce0108314806304cc000400f80420c54010800f005f004c77f85ea80572cac0464029a2f21a1a013c74b20a1008e000882506a601c40e7851f161a18bc611400f801e00863d78000801f0c540078a43149627ec50e891b0b1a151c044401f9436048c191803e8037000c74981691d21003e18a800f148601b4525400f801a004c77f800e802b045c2ab840500d602fa007c0010b3e0e0c883842c801b001418a4009940a12343a240079472179c8cf4005a07207f2001c30b0003001c00084e313e200244f5800313be3464481800513c205bc2c6805f00ce0c140b040058002001400489eb001a1b54240400d800200344e28009000227ac00189df09c634647b08f311e19003600080c5001a27840048003000227ac27189f11616277c68c8903000a0dec39c87e91e420e0401a400d818a000427189f1000a000c1bd801b0e7242aa000c00900060d04062800d19de003c01086d51a8a00540008cb0802b00340048cef00421b546a2800f06be0cd422480c5000a007c00a4021801a000c1a08009001e0d7c19a844919de0dfc06280050d52008465885eb026a015c0008d4505ae061c01180191821008e1d382ff07da2e442178e5b038221ec43e84270a2200aa000c5eb066a0d7c224800919de000c1bf80051e2a0e5400f847b06da304413984c30aea0e9c1f686930d2a18740004021801a000c1a08009001e0d7c19a844919de0dfc06280050d52306c5858305002a10c4447801f1a8a0b5c10e800500060314006800f08920d7c19a8009002a007c677837f060a306c5858431116e212c1bc849500961b6c08283dd0fca094c2ea84e503b611bc228803b1b55007e072837a801f003400280c5001e072c658401580060dfc002800918220f7c1968c02801b00341dc8e930029006e1bd8f15187212ba00ac0150bd600348c38009000600341dc83410f9a29ec27484c714b2288434c8b4f0d9606e42f8875507e6006a00ac00d230e00242f5800f14b1003600180c5000a002450880150daa2724006837b1e2a3ffc115847b140e02a44d885470aea396c073915b18722cea00ac0030012284400a829f17090056001834100122844485809f1cde00340cc85eb142e005450380a90a8e05740b082ed237d005600185eb142e003e0078004801b00240018a11000a03143d082ff13e6003436686d513920dec1148f1501823ffc61c833908f60a3c60b8a06801b000c17f830306021e844858009142239bc1c0806505ee0e342868879001a0a7c74980bb062211542b1400d8006242c0048065142239bc04f87a10bd6285c0068a0701521a640ae816105da0212006c0030f420034188801517b6157c4d884c902710056001800d000a1f1c0de9034801b00240018866800b00147c78003002a08ca002c0050bd60024006836b19de1b3c2a4836b000a138c004849f081a0b443568272802b00142f58e8509c5) (q (ReplayFast.packedGroup 5 0xbc00e8003000a000418a8117001e292c853800d002607f477f87cb0baa05fc50e8547169e057450683bb0f79000e00180010aae009c003802b022e003c01983fd013200540ea8256800b003c004400180420c5400881fd0bba00640fe8001210e0e94005800700061754007903909ee005c0558005004608c42078338800b45e4127857d000a1a14275851509620d642674017857e008c2b9400b837a40e2002c24f0051000e003802b001e00c42e0400183fa17740018001141a292c00987cb0776246c09e8a1c800700640de800480030064007841f06aa006c007800100a200640fe85d5000618d400b4003806a0062000c00f00320d5400987cb03fa05b448d80070056107c1bc86e3004e002c00d85ef000609ec255815101c61f4c36086ef0d86124c0468000803b003c12c4019800e0064009801d0f96246c0fe85ef004a292a00ec41f0026001c1bc87cb123607f42f885ef0039006e2ee801b0f910076001827d1486292c82d91d4803715242ee800706f21f342ae8289005a139c00d40118032001a007c021062a008400780371dfd003e008801d143a097c00e8a1d07ca00dc007858d0f9639442a38039141900460088021148900de010803a803b00dc00e80068077004418b4039860a0eec0b04037804200448de8a3680033984000400380060f0a019c247000100c61a9800080570f14000402786ce0002008c007003200840088314803b00041ab8c2119c203ec04c802a8023001c008800f003a292c0fe85571236004c3e585ef004b331c5068a43077604342b7401d80021b8403e84111501004600880311a2a003c2cb8cb106fe1dc40748c0f06d60f343f583f3006d004600081330009003e00087af0002001c0078041002200041b483c50bd62b7c2018e61051a075c193844501be07142e640118a6a003c0208007036e00041b483c507fa111c0eb8ef8801f01040078001000e068c658841f06f23ad4040853506be0f341b58d9f178a1f9c3f581930eae1f42007c001000e010429a8004800f00043d78315005e00840078011007600043d7800f002200240088007045600043d78001000e27ec00e83510049007600389fb0022135c50683f1004e324a008c0010f5e00740078045000200cc00389fb00223a0c50e4033803a003c0198005008500ce00389fb095a107c007833b020a00e453180330d520b0c28080051a2a33bc1e6835f1cba19c408c4033895a28dc50e8615041e069a013c007095a003c19d8ce107d61fa490a8a42803b00043d7801d000e27ec0138025943a004618a8a4b12362d3c0128010804f101401f8097017d007626880010f5e) (ReplayFast.packedGroup 1 0x420484010831500420014000838900262dec0fe8a370baa177400180010d9a001c27b807c800b007c001c021062a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444241 : (runProg 6 (evenMask 217) (s2444241,get4 s2444241 0) p2444241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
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
  intro h42 h50 h53 h58 h59 h61 h64 h91 h100 h122 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u106 := (R u42 Z2117 42)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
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
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2444241 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3262 u123 123),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z878,Z4087,Z878,Z878⟩,Z1563,Z2371⟩,⟨⟨(R u7 Z294 7),Z3475,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u6 Z1071 6),(R Z1768 u36 36),Z2482⟩,⟨⟨(R u91 Z519 91),Z3906,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u57 Z1225 57),Z1958,(R u53 Z2703 53)⟩,⟨⟨(R u70 Z677 70),Z3988,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1433,(R (R Z2219 u105 105) u123 123),Z2888⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3308,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z926 91),Z4128,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1589,Z2395⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3550,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1110,(R u100 Z1829 100),(R u122 Z2584 122)⟩,⟨⟨Z561,Z3928,Z561,Z561⟩,(R u122 Z1308 122),(R u71 Z2000 71),Z2767⟩,⟨⟨(R u71 Z723 71),Z4010,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1479 u89 89) u125 125),Z2255,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3324,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z975 u148 148),Z4146,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1627,Z2419⟩,⟨⟨(R u65 Z396 65),Z3645,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1152 71),(R u53 Z1860 53),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z601 u5 5),Z3946,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1388,Z2051,(R u53 Z2810 53)⟩,⟨⟨Z761,Z4030,Z761,Z761⟩,Z1500,(R (R Z2300 u61 61) u173 173),Z3096⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3386,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1002,(R u1 Z1659 1),Z2439⟩,⟨⟨(R Z469 u106 106),Z3757,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1190,(R u6 Z1920 6),(R u100 Z2679 100)⟩,⟨⟨(R u6 Z641 6),Z3968,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1409 91),(R (R (R u42 Z2141 42) u58 58) u170 170),Z2841⟩,⟨⟨(R u1 Z798 1),Z4053,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1529,Z2337,(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3293,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z892,Z4093,Z892,Z892⟩,(R u91 Z1567 91),Z2382⟩,⟨⟨(R u71 Z301 71),Z3495,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1077 6),(R u100 Z1775 100),Z2486⟩,⟨⟨Z533,Z3912,Z533,Z533⟩,(R Z1237 u27 27),(R u7 Z1968 7),(R u53 Z2712 53)⟩,⟨⟨(R u7 Z694 7),Z3996,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1442,Z2223,Z2901⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3312,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z933 91),Z4132,(R u91 Z933 91),(R u91 Z933 91)⟩,(R (R Z1609 u64 64) u160 160),Z2401⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3606,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1122 7),(R u100 Z1834 100),Z2594⟩,⟨⟨Z569,Z3934,Z569,Z569⟩,(R u91 Z1353 91),Z2005,Z2792⟩,⟨⟨(R u71 Z730 71),Z4014,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1485,Z2259,(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨Z141,Z3352,Z141,Z141⟩,⟨Z979,(R Z4151 u50 50),Z979,Z979⟩,Z1636,Z2424⟩,⟨⟨Z421,Z3663,Z421,Z421⟩,Z1158,Z1880,(R Z2645 u123 123)⟩,⟨⟨Z609,Z3952,Z609,Z609⟩,Z1392,(R u57 (R u42 Z2070 42) 57),Z2815⟩,⟨⟨Z775,Z4035,Z775,Z775⟩,Z1510,Z2317,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3422,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u53 Z1019 53),(R (R Z1687 u105 105) u113 113),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z478,Z3868,Z478,Z478⟩,Z1196,(R u6 Z1925 6),(R u100 Z2683 100)⟩,⟨⟨(R u6 Z650 6),Z3974,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1413,Z2181,(R Z2854 u117 117)⟩,⟨⟨(R u1 Z808 1),Z4057,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1533,(R u42 Z2342 42),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3297,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,Z4098,Z897,Z897⟩,(R u91 Z1572 91),Z2386⟩,⟨⟨(R u71 Z309 71),Z3503,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1093 70),Z1783,(R u57 Z2503 57)⟩,⟨⟨(R Z551 u140 140),Z3920,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1275,(R u7 Z1977 7),(R (R (R u53 Z2724 53) u61 61) u181 181)⟩,⟨⟨(R u7 Z701 7),Z4000,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1453 u61 61) u157 157),Z2229,Z2906⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3316,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u91 Z942 91),Z4137,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1615,Z2410⟩,⟨⟨(R u1 Z373 1),Z3613,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1129 7),(R u100 Z1842 100),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z576,Z3938,Z576,Z576⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R Z2033 u36 36),(R Z2801 u117 117)⟩,⟨⟨Z745,Z4019,Z745,Z745⟩,Z1490,(R u100 Z2269 100),(R u122 (R Z2998 u106 106) 122)⟩⟩,⟨⟨⟨Z188,Z3373,Z188,Z188⟩,⟨Z989,Z4156,Z989,Z989⟩,Z1640,Z2430⟩,⟨⟨Z433,Z3690,Z433,Z433⟩,Z1172,(R (R Z1902 u69 69) u117 117),Z2654⟩,⟨⟨Z622,Z3960,Z622,Z622⟩,(R Z1400 u27 27),(R u57 Z2078 57),(R u53 Z2820 53)⟩,⟨⟨Z784,(R Z4041 u50 50),Z784,Z784⟩,Z1516,(R (R Z2327 u105 105) u125 125),(R u122 Z3195 122)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3430,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1035,(R u100 Z1720 100),Z2462⟩,⟨⟨Z501,Z3898,Z501,Z501⟩,Z1204,(R u70 Z1941 70),Z2688⟩,⟨⟨(R u70 Z661 70),Z3978,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1419,(R Z2192 u171 171),Z2859⟩,⟨⟨(R u65 Z830 65),Z4062,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1538,(R u42 Z2348 42),Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3304,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z911,Z4123,Z911,Z911⟩,(R u91 Z1578 91),Z2390⟩,⟨⟨(R u71 Z313 71),Z3522,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1100 70),Z1798,Z2579⟩,⟨⟨Z557,Z3924,Z557,Z557⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z1993 71),(R u53 Z2756 53)⟩,⟨⟨(R u71 Z714 71),Z4004,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1475 u89 89),(R u42 Z2236 42),Z2910⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3320,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,Z4141,Z958,Z958⟩,Z1622,Z2414⟩,⟨⟨(R u1 Z383 1),Z3637,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1144 71),(R u100 Z1849 100),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z580,Z3942,Z580,Z580⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R u100 Z2043 100),Z2806⟩,⟨⟨Z752,(R Z4025 u50 50),Z752,Z752⟩,Z1494,Z2280,(R u122 Z3091 122)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3380,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z998,Z4164,Z998,Z998⟩,(R u1 Z1650 1),Z2434⟩,⟨⟨Z442,Z3750,Z442,Z442⟩,Z1184,(R u6 Z1912 6),Z2675⟩,⟨⟨(R Z630 u69 69),Z3964,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u91 Z1405 91),(R u42 Z2124 42),Z2837⟩,⟨⟨Z790,Z4046,Z790,Z790⟩,Z1520,Z2332,Z3200⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3446,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1055 u69 69) u117 117),(R Z1744 u106 106),Z2473⟩,⟨⟨Z507,Z3902,Z507,Z507⟩,Z1213,(R u70 Z1949 70),(R u100 Z2692 100)⟩,⟨⟨(R u70 Z670 70),Z3982,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1428,(R (R Z2196 u59 59) u171 171),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z856,Z4082,Z856,Z856⟩,Z1550,Z2359,(R (R Z3258 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3263 u123 123) u125 125),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z882,Z4088,Z882,Z882⟩,Z1564,(R Z2377 u106 106)⟩,⟨⟨(R u7 Z296 7),Z3488,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1073 6),(R Z1769 u36 36),Z2483⟩,⟨⟨Z522,Z3907,Z522,Z522⟩,(R u57 Z1226 57),(R u7 Z1962 7),(R u53 Z2704 53)⟩,⟨⟨(R u70 Z679 70),Z3989,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1434,(R (R Z2220 u105 105) u123 123),Z2889⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3309,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z928,Z4129,Z928,Z928⟩,Z1590,Z2396⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3555,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1116 7),(R u100 Z1831 100),Z2586⟩,⟨⟨Z563,Z3931,Z563,Z563⟩,Z1312,(R u71 Z2002 71),Z2768⟩,⟨⟨(R u71 Z726 71),Z4011,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1480 u89 89) u125 125),Z2256,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3327,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z976 u148 148),(R Z4147 u50 50),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1630,Z2420⟩,⟨⟨(R u65 Z399 65),Z3649,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1153 71),(R u53 Z1866 53),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z602 u5 5),Z3947,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1389,(R u100 Z2054 100),Z2811⟩,⟨⟨Z763,Z4031,Z763,Z763⟩,Z1502,(R (R Z2301 u61 61) u173 173),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3388,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1003,(R u65 Z1670 65),Z2440⟩,⟨⟨(R Z472 u106 106),Z3823,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1191,(R u6 Z1921 6),Z2680⟩,⟨⟨(R u6 Z642 6),Z3971,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1410 91),(R (R (R u42 Z2142 42) u58 58) u170 170),Z2849⟩,⟨⟨(R u1 Z802 1),Z4054,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1530,Z2339,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3294,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z894,Z4094,Z894,Z894⟩,Z1569,Z2383⟩,⟨⟨(R u71 Z302 71),Z3498,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1086 70),(R u100 Z1777 100),Z2487⟩,⟨⟨Z534,Z3913,Z534,Z534⟩,Z1269,(R u7 Z1973 7),(R u53 Z2719 53)⟩,⟨⟨(R u7 Z695 7),Z3997,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1445,(R u42 Z2224 42),Z2903⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3313,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z935 91),(R Z4133 u50 50),(R u91 Z935 91),(R u91 Z935 91)⟩,(R (R Z1610 u64 64) u160 160),Z2404⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3608,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1124 7),(R u100 Z1837 100),Z2606⟩,⟨⟨Z570,Z3935,Z570,Z570⟩,(R u91 Z1354 91),Z2011,Z2793⟩,⟨⟨(R u71 Z732 71),Z4015,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1486,(R u100 Z2266 100),(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3353,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z981,(R Z4152 u50 50),Z981,Z981⟩,Z1637,Z2425⟩,⟨⟨Z424,Z3665,Z424,Z424⟩,Z1163,Z1883,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z616,Z3953,Z616,Z616⟩,Z1393,(R u57 (R u42 Z2072 42) 57),(R u53 Z2817 53)⟩,⟨⟨Z777,Z4038,Z777,Z777⟩,Z1511,(R (R Z2323 u105 105) u125 125),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3424,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u53 Z1022 53),Z1693,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z481,Z3895,Z481,Z481⟩,Z1198,(R u70 Z1935 70),(R u100 Z2685 100)⟩,⟨⟨(R u6 Z651 6),Z3975,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1414,Z2183,(R Z2855 u117 117)⟩,⟨⟨(R Z814 u145 145),Z4059,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1534,Z2343,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3298,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z898,Z4099,Z898,Z898⟩,(R u91 Z1573 91),Z2387⟩,⟨⟨(R u71 Z310 71),Z3505,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1095 70),Z1784,(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R Z552 u140 140),Z3921,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1281,(R u7 Z1978 7),(R (R (R u53 Z2726 53) u61 61) u181 181)⟩,⟨⟨(R u7 Z703 7),(R Z4001 u50 50),(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1454 u61 61) u157 157),Z2230,Z2907⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3317,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z947,Z4138,Z947,Z947⟩,Z1617,Z2411⟩,⟨⟨(R u1 Z376 1),Z3632,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1130 7),(R u100 Z1846 100),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z577,Z3939,Z577,Z577⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R Z2034 u36 36),(R Z2802 u117 117)⟩,⟨⟨Z746,Z4022,Z746,Z746⟩,Z1491,(R Z2272 u106 106),Z3052⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3375,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z990,Z4157,Z990,Z990⟩,(R u1 Z1644 1),Z2431⟩,⟨⟨(R u42 Z434 42),Z3696,(R u42 Z434 42),(R u42 Z434 42)⟩,Z1176,(R (R Z1904 u69 69) u117 117),Z2656⟩,⟨⟨Z625,Z3961,Z625,Z625⟩,(R u91 Z1402 91),(R u57 Z2080 57),(R u53 Z2821 53)⟩,⟨⟨Z786,Z4042,Z786,Z786⟩,Z1517,(R (R Z2328 u105 105) u125 125),(R u122 Z3196 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3441,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1041,(R u100 Z1722 100),Z2467⟩,⟨⟨(R u91 Z503 91),Z3899,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1207,(R u70 Z1944 70),(R u100 Z2689 100)⟩,⟨⟨(R u70 Z664 70),Z3979,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1420,(R (R Z2193 u59 59) u171 171),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4077,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1543,Z2353,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3305,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z919 u27 27),Z4124,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u91 Z1579 91),Z2392⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3524,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1102 70),(R u100 Z1826 100),(R u122 Z2581 122)⟩,⟨⟨Z558,(R Z3925 u50 50),Z558,Z558⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z1994 71),(R u53 Z2757 53)⟩,⟨⟨(R u71 Z717 71),Z4007,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1476 u89 89) u125 125),(R u42 Z2239 42),Z2911⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3321,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z964,Z4143,Z964,Z964⟩,Z1624,Z2415⟩,⟨⟨(R u1 Z385 1),Z3641,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1146 71),(R u100 Z1850 100),Z2627⟩,⟨⟨Z590,Z3943,Z590,Z590⟩,Z1375,Z2045,(R u53 Z2807 53)⟩,⟨⟨Z755,Z4026,Z755,Z755⟩,Z1496,Z2283,(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3382,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z999,Z4165,Z999,Z999⟩,(R u1 Z1653 1),Z2435⟩,⟨⟨Z448,Z3752,Z448,Z448⟩,Z1186,(R u6 Z1914 6),(R u100 Z2676 100)⟩,⟨⟨Z633,(R Z3965 u50 50),Z633,Z633⟩,(R u91 Z1406 91),(R u42 Z2126 42),Z2838⟩,⟨⟨Z791,Z4047,Z791,Z791⟩,Z1522,(R u42 Z2334 42),(R u122 Z3201 122)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3469,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1057,Z1746,Z2474⟩,⟨⟨(R u91 Z510 91),Z3903,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1214,(R u70 Z1950 70),(R u100 Z2693 100)⟩,⟨⟨(R u70 Z673 70),Z3983,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1429,Z2203,(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R Z868 u50 50),(R Z4083 u50 50),(R Z868 u50 50),(R Z868 u50 50)⟩,(R Z1555 u27 27),Z2363,(R (R Z3259 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3291,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z884,Z4089,Z884,Z884⟩,(R u91 Z1565 91),(R Z2380 u106 106)⟩,⟨⟨(R u7 Z297 7),Z3489,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1074 6),(R u100 Z1773 100),Z2484⟩,⟨⟨Z527,Z3908,Z527,Z527⟩,(R u57 Z1234 57),(R u7 Z1965 7),(R u53 Z2706 53)⟩,⟨⟨Z686,Z3990,Z686,Z686⟩,Z1439,(R Z2221 u123 123),Z2890⟩⟩,⟨⟨⟨Z35,Z3310,Z35,Z35⟩,⟨(R u91 Z929 91),Z4130,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1595,Z2398⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3585,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1118 7),(R u100 Z1832 100),(R u122 Z2587 122)⟩,⟨⟨Z566,Z3932,Z566,Z566⟩,(R u122 Z1313 122),(R u71 Z2003 71),Z2790⟩,⟨⟨(R u71 Z727 71),Z4012,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1481,(R u100 Z2257 100),(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3328,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z977 u148 148),(R Z4149 u50 50),(R Z977 u148 148),(R Z977 u148 148)⟩,Z1634,Z2421⟩,⟨⟨(R u65 Z405 65),Z3651,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1155 71),(R u53 Z1869 53),(R Z2643 u113 113)⟩,⟨⟨(R Z604 u5 5),Z3948,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1390,Z2061,Z2813⟩,⟨⟨Z771,Z4032,Z771,Z771⟩,Z1508,(R (R Z2302 u61 61) u173 173),Z3158⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3390,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1004,(R u65 Z1673 65),Z2444⟩,⟨⟨(R Z473 u106 106),Z3854,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1193,(R u6 Z1923 6),(R u100 Z2681 100)⟩,⟨⟨(R u6 Z647 6),Z3972,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1411 91),(R (R (R u42 Z2143 42) u58 58) u170 170),Z2850⟩,⟨⟨(R u1 Z804 1),Z4055,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1531,(R u42 Z2340 42),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3295,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z895,(R Z4095 u50 50),Z895,Z895⟩,Z1570,Z2384⟩,⟨⟨(R u71 Z303 71),Z3500,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1089 70),(R u100 Z1778 100),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨Z537,Z3914,Z537,Z537⟩,Z1272,(R u7 Z1974 7),(R (R (R u53 Z2721 53) u61 61) u181 181)⟩,⟨⟨(R u7 Z697 7),Z3998,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R Z1450 u61 61) u157 157),(R u42 Z2226 42),Z2904⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3314,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z937,Z4134,Z937,Z937⟩,(R (R Z1612 u64 64) u160 160),Z2406⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3610,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1126 7),(R u100 Z1839 100),Z2610⟩,⟨⟨Z574,Z3936,Z574,Z574⟩,(R u91 Z1356 91),Z2019,Z2794⟩,⟨⟨Z735,Z4016,Z735,Z735⟩,Z1487,(R u100 Z2267 100),(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3359,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z982,Z4154,Z982,Z982⟩,Z1638,Z2427⟩,⟨⟨(R u42 Z425 42),Z3670,(R u42 Z425 42),(R u42 Z425 42)⟩,Z1168,Z1889,Z2647⟩,⟨⟨Z618,Z3954,Z618,Z618⟩,Z1394,(R u57 (R u42 Z2074 42) 57),(R u53 Z2818 53)⟩,⟨⟨Z778,Z4039,Z778,Z778⟩,Z1512,(R Z2324 u105 105),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3425,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1025 u5 5),(R u42 Z1698 42),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R Z495 u27 27),Z3896,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1200,(R u70 Z1938 70),Z2686⟩,⟨⟨(R u6 Z653 6),Z3976,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1415,Z2188,(R Z2856 u117 117)⟩,⟨⟨(R u65 Z821 65),Z4060,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1536,Z2345,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3299,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z902,Z4100,Z902,Z902⟩,Z1575,Z2388⟩,⟨⟨(R u71 Z311 71),Z3517,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1097 70),Z1786,(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R Z553 u140 140),Z3922,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1286,(R u71 Z1988 71),Z2753⟩,⟨⟨(R u7 Z704 7),(R Z4002 u50 50),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1457,Z2233,Z2908⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3318,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z951,Z4139,Z951,Z951⟩,Z1618,Z2412⟩,⟨⟨(R u1 Z379 1),Z3633,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1139 71),(R u100 Z1847 100),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z578,Z3940,Z578,Z578⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R u100 Z2038 100),(R Z2803 u117 117)⟩,⟨⟨Z749,Z4023,Z749,Z749⟩,Z1492,Z2276,(R u122 Z3089 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3376,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z994,Z4162,Z994,Z994⟩,(R u1 Z1647 1),Z2432⟩,⟨⟨(R u42 Z437 42),Z3746,(R u42 Z437 42),(R u42 Z437 42)⟩,Z1178,Z1905,Z2665⟩,⟨⟨(R Z627 u69 69),Z3962,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1403 91),(R u57 Z2081 57),Z2823⟩,⟨⟨Z787,Z4044,Z787,Z787⟩,Z1518,Z2329,(R u122 Z3197 122)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3443,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1053 u69 69) u117 117),Z1725,Z2468⟩,⟨⟨Z504,Z3900,Z504,Z504⟩,Z1210,(R u70 Z1946 70),(R u100 Z2690 100)⟩,⟨⟨(R u70 Z667 70),Z3980,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1421,(R (R Z2194 u59 59) u171 171),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z845,Z4080,Z845,Z845⟩,Z1544,Z2357,Z3247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3306,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z924 u27 27),(R Z4125 u50 50),(R Z924 u27 27),(R Z924 u27 27)⟩,Z1584,Z2393⟩,⟨⟨Z315,Z3545,Z315,Z315⟩,(R u70 Z1103 70),(R u100 Z1827 100),(R u122 Z2582 122)⟩,⟨⟨Z559,(R Z3926 u50 50),Z559,Z559⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z1997 71),(R u53 Z2761 53)⟩,⟨⟨(R u71 Z720 71),Z4008,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1477 u89 89) u125 125),Z2242,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3322,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z972 u148 148),Z4144,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1625,Z2416⟩,⟨⟨(R u1 Z386 1),Z3642,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1148 71),(R u100 Z1851 100),Z2630⟩,⟨⟨Z596,Z3944,Z596,Z596⟩,Z1386,(R u100 Z2048 100),(R u53 Z2808 53)⟩,⟨⟨Z758,Z4028,Z758,Z758⟩,Z1497,(R (R Z2297 u61 61) u173 173),(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3384,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1000,Z4166,Z1000,Z1000⟩,(R u1 Z1655 1),Z2436⟩,⟨⟨Z450,Z3754,Z450,Z450⟩,Z1187,(R u6 Z1915 6),Z2677⟩,⟨⟨(R u6 Z635 6),(R Z3966 u50 50),(R u6 Z635 6),(R u6 Z635 6)⟩,(R u91 Z1407 91),(R (R (R u42 Z2138 42) u58 58) u170 170),Z2839⟩,⟨⟨Z792,Z4049,Z792,Z792⟩,Z1523,(R u42 Z2335 42),(R u122 Z3202 122)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3470,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u6 Z1065 6),Z1760,Z2476⟩,⟨⟨(R u91 Z512 91),Z3904,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1215,(R u70 Z1951 70),Z2695⟩,⟨⟨(R u70 Z674 70),Z3984,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1430,Z2214,Z2886⟩,⟨⟨Z873,Z4084,Z873,Z873⟩,(R u91 Z1561 91),Z2365,(R (R Z3260 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3292,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z886,Z4092,Z886,Z886⟩,(R u91 Z1566 91),(R Z2381 u106 106)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3491,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1076 6),(R u100 Z1774 100),Z2485⟩,⟨⟨Z528,Z3911,Z528,Z528⟩,(R u57 Z1235 57),(R u7 Z1967 7),(R u53 Z2707 53)⟩,⟨⟨(R u7 Z691 7),Z3995,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1440,(R (R Z2222 u105 105) u123 123),Z2898⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3311,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z931,Z4131,Z931,Z931⟩,Z1601,Z2399⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3602,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1120 7),(R u100 Z1833 100),(R Z2590 u113 113)⟩,⟨⟨Z567,Z3933,Z567,Z567⟩,(R Z1316 u89 89),(R u71 Z2004 71),Z2791⟩,⟨⟨(R u71 Z729 71),Z4013,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1482,(R u100 Z2258 100),(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3351,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z978,(R Z4150 u50 50),Z978,Z978⟩,Z1635,Z2422⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3661,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1156 71),(R Z1874 u5 5),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z606 u5 5),Z3951,(R Z606 u5 5),(R Z606 u5 5)⟩,Z1391,(R u57 (R u42 Z2067 42) 57),Z2814⟩,⟨⟨Z772,Z4034,Z772,Z772⟩,Z1509,Z2306,Z3178⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3417,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u53 Z1013 53),(R u65 Z1679 65),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z474,Z3866,Z474,Z474⟩,Z1194,(R u6 Z1924 6),Z2682⟩,⟨⟨(R u6 Z648 6),Z3973,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1412,Z2170,(R Z2853 u117 117)⟩,⟨⟨(R u1 Z806 1),(R Z4056 u50 50),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1532,(R u42 Z2341 42),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3296,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z896,Z4096,Z896,Z896⟩,(R u91 Z1571 91),Z2385⟩,⟨⟨(R u71 Z308 71),Z3501,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1091 70),(R u100 Z1780 100),(R u57 Z2502 57)⟩,⟨⟨(R Z550 u140 140),Z3919,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1274,(R u7 Z1976 7),(R (R (R u53 Z2722 53) u61 61) u181 181)⟩,⟨⟨(R u7 Z700 7),Z3999,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1451 u61 61) u157 157),(R u42 Z2227 42),Z2905⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3315,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u91 Z939 91),Z4136,(R u91 Z939 91),(R u91 Z939 91)⟩,(R (R Z1613 u64 64) u160 160),Z2409⟩,⟨⟨(R u1 Z370 1),Z3611,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1127 7),(R u100 Z1841 100),Z2613⟩,⟨⟨Z575,Z3937,Z575,Z575⟩,(R u91 Z1365 91),Z2025,(R Z2800 u117 117)⟩,⟨⟨Z739,Z4018,Z739,Z739⟩,Z1488,Z2268,(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3372,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z986,Z4155,Z986,Z986⟩,Z1639,Z2429⟩,⟨⟨(R u42 Z431 42),Z3689,(R u42 Z431 42),(R u42 Z431 42)⟩,Z1170,(R (R Z1901 u69 69) u117 117),Z2652⟩,⟨⟨Z619,Z3959,Z619,Z619⟩,Z1395,(R u57 Z2076 57),(R u53 Z2819 53)⟩,⟨⟨Z781,Z4040,Z781,Z781⟩,Z1513,(R (R Z2325 u105 105) u125 125),(R (R (R Z3182 u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3427,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1032,(R (R Z1716 u36 36) u50 50),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R Z500 u27 27),Z3897,(R Z500 u27 27),(R Z500 u27 27)⟩,Z1202,(R u70 Z1940 70),(R u100 Z2687 100)⟩,⟨⟨(R Z656 u142 142),Z3977,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1418,(R (R Z2191 u59 59) u171 171),(R Z2858 u117 117)⟩,⟨⟨(R u65 Z824 65),Z4061,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1537,(R u42 Z2346 42),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3300,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,Z4101,Z905,Z905⟩,Z1576,Z2389⟩,⟨⟨(R u71 Z312 71),Z3519,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1099 70),Z1789,(R u122 Z2578 122)⟩,⟨⟨Z554,Z3923,Z554,Z554⟩,(R (R Z1291 u58 58) u154 154),(R u71 Z1991 71),(R u53 Z2755 53)⟩,⟨⟨(R u7 Z706 7),Z4003,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1468,(R u42 Z2235 42),Z2909⟩⟩,⟨⟨⟨Z88,Z3319,Z88,Z88⟩,⟨Z952,(R Z4140 u50 50),Z952,Z952⟩,Z1621,Z2413⟩,⟨⟨(R u1 Z382 1),Z3635,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1142 71),(R u100 Z1848 100),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z579,Z3941,Z579,Z579⟩,(R (R u91 Z1373 91) u123 123),(R u100 Z2042 100),(R Z2804 u117 117)⟩,⟨⟨Z751,Z4024,Z751,Z751⟩,Z1493,Z2278,(R u122 Z3090 122)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3378,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z995,Z4163,Z995,Z995⟩,(R u1 Z1649 1),Z2433⟩,⟨⟨(R u42 Z440 42),Z3749,(R u42 Z440 42),(R u42 Z440 42)⟩,Z1181,(R u6 Z1909 6),Z2674⟩,⟨⟨(R Z628 u69 69),Z3963,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u91 Z1404 91),(R u57 Z2083 57),Z2824⟩,⟨⟨Z789,Z4045,Z789,Z789⟩,Z1519,(R u42 Z2330 42),Z3198⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3445,(R u7 Z285 7),(R u7 Z285 7)⟩,(R (R Z1054 u69 69) u117 117),(R u100 Z1731 100),Z2470⟩,⟨⟨(R u91 Z506 91),Z3901,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1212,(R u70 Z1947 70),Z2691⟩,⟨⟨(R u70 Z668 70),Z3981,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1427,(R (R Z2195 u59 59) u171 171),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z847,Z4081,Z847,Z847⟩,Z1549,Z2358,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3307,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,Z4126,Z925,Z925⟩,Z1587,Z2394⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3546,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1105,(R u100 Z1828 100),Z2583⟩,⟨⟨Z560,Z3927,Z560,Z560⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z1999 71),(R u53 Z2762 53)⟩,⟨⟨(R u71 Z721 71),Z4009,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1478 u125 125),(R u100 Z2254 100),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3323,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z973 u148 148),Z4145,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1626,Z2418⟩,⟨⟨(R Z391 u137 137),Z3644,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u71 Z1150 71),Z1852,Z2639⟩,⟨⟨Z599,Z3945,Z599,Z599⟩,Z1387,(R u100 Z2049 100),(R u53 Z2809 53)⟩,⟨⟨Z760,Z4029,Z760,Z760⟩,Z1499,(R (R Z2299 u61 61) u173 173),(R u122 Z3094 122)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3385,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1001,Z4167,Z1001,Z1001⟩,(R u1 Z1656 1),Z2437⟩,⟨⟨Z459,Z3756,Z459,Z459⟩,Z1189,(R u6 Z1918 6),Z2678⟩,⟨⟨(R u6 Z638 6),Z3967,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1408 91),(R (R (R u42 Z2140 42) u58 58) u170 170),Z2840⟩,⟨⟨(R u1 Z795 1),Z4050,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1528,(R u42 Z2336 42),(R u122 Z3203 122)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3472,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u6 Z1069 6),Z1763,Z2478⟩,⟨⟨(R u91 Z516 91),Z3905,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u57 Z1223 57),Z1952,(R u53 Z2701 53)⟩,⟨⟨(R u70 Z676 70),Z3987,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1431,(R (R Z2217 u105 105) u123 123),Z2887⟩,⟨⟨Z875,Z4086,Z875,Z875⟩,Z1562,Z2369,(R Z3261 u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444241 ok2444241)
